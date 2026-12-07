module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2505.09353,
   https://arxiv.org/abs/2505.09353. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09353.StrongDSA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Quotient

/-!
# Sharp Repaired Positive Theorem for Minimal sDSAs (Section 6)

In `StrongDSA.lean` we refuted the unguarded Section 6 Theorem (line 2303) of Keerthan,
Srivathsan, Venkatesh, and Verma, *"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`),
showing that copy states `q_{copy}` in the tracking DFA can be equivalent to DSA states (on
`Σ* a`, `sigStarADSA` cannot be derived from any minimal DFA).

This module formalizes the **sharp repaired positive theorem**: whenever a minimal sDSA `A`
satisfies the exact hypothesis that Lemma `lem:sdsa-equivalent-states` aimed for — no reachable
copy state `.copy q` in `A.trackingDFA` is equivalent to any DSA state `.dsa p` — the paper's
Steps 1–3 proof goes through completely, and `A` IS derived from the canonical minimal DFA
`M_can` of `L(A)`:

- `IsCanonicalDFA`, `IsCanonicalDFA.card_le`: canonical (reachable, pairwise non-equivalent)
  complete DFAs and their minimality among all finite complete DFAs for the same language.
- `DSA.IsMinimalStrong.reachable_trackingDFA`: every state of a minimal sDSA is reachable in its
  tracking DFA.
- `DSA.minimal_strong_dsa_no_prefix_equiv` (**Step 1**): under the no-copy-equivalence hypothesis,
  two equivalent reachable prefix states `.pref q u₁` and `.pref q u₂` cannot satisfy `u₁ <+: u₂`
  with `u₁ ≠ u₂`.
- `minimal_strong_dsa_derivable_from_canonical_dfa_of_no_copy_equiv` (**Steps 2–3**): `A` is
  derived from the canonical minimal DFA `M_can` of `L(A)` via the image `S_can` of its DSA states.
- `strongDSARepaired_nonvacuity_witness`: concrete non-degenerate 2-state minimal sDSA for
  `Σ⁺ a Σ*` over `Bool` (size `12`) satisfying all hypotheses with zero reachable copy states and
  non-trivial tracking-DFA minimization (`4` reachable states quotienting to `3`).
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

private theorem dfa_eval_append {α : Type u} {Q : Type v} (M : DFA α Q) (w₁ w₂ : List α) :
    M.eval (w₁ ++ w₂) = M.evalFrom (M.eval w₁) w₂ :=
  DFA.evalFrom_of_append M M.start w₁ w₂

private theorem exists_longestSuffix_of_nonempty {α : Type u} (S : Set (List α)) (w : List α)
    (hne : ∃ u ∈ S, u <:+ w) : ∃ u, IsLongestSuffixIn S u w := by
  classical
  let T : Finset (List α) := w.tails.toFinset.filter (· ∈ S)
  obtain ⟨u₀, hu₀S, hu₀w⟩ := hne
  have hTne : T.Nonempty :=
    ⟨u₀, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ((List.mem_tails u₀ w).2 hu₀w), hu₀S⟩⟩
  obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T List.length hTne
  obtain ⟨hutails, huS⟩ := Finset.mem_filter.1 huT
  exact ⟨u, huS, (List.mem_tails u w).1 (List.mem_toFinset.1 hutails), fun l hl hlw =>
    humax l (Finset.mem_filter.2 ⟨List.mem_toFinset.2 ((List.mem_tails l w).2 hlw), hl⟩)⟩

/-! ### Canonical Minimal Complete DFAs -/

/-- A complete DFA `M` is *canonical* (Myhill–Nerode minimal) if every state is reachable from
`M.start` and no two distinct states accept the same residual language. -/
public structure IsCanonicalDFA {α : Type u} {Q : Type v} (M : DFA α Q) : Prop where
  reachable : ∀ q : Q, ∃ w : List α, M.eval w = q
  minimal_equiv : ∀ p q : Q, M.acceptsFrom p = M.acceptsFrom q → p = q

/-- Every finite canonical DFA has minimum state count among all finite complete DFAs recognizing
the same language. -/
public theorem IsCanonicalDFA.card_le {α : Type u} {Q : Type v} [Fintype Q] {M : DFA α Q}
    (hcan : IsCanonicalDFA M) {Q' : Type*} [Fintype Q'] (M' : DFA α Q')
    (hlang : M'.accepts = M.accepts) : Fintype.card Q ≤ Fintype.card Q' := by
  classical
  let witness : Q → List α := fun q => Classical.choose (hcan.reachable q)
  have hw : ∀ q : Q, M.eval (witness q) = q := fun q => Classical.choose_spec (hcan.reachable q)
  let f : Q → Q' := fun q => M'.eval (witness q)
  have hinj : Function.Injective f := by
    intro p q hpq
    apply hcan.minimal_equiv
    ext v
    have h1 : v ∈ M.acceptsFrom p ↔ witness p ++ v ∈ M.accepts := by
      rw [DFA.mem_accepts, dfa_eval_append, hw p, ← DFA.mem_acceptsFrom]
    have h2 : v ∈ M.acceptsFrom q ↔ witness q ++ v ∈ M.accepts := by
      rw [DFA.mem_accepts, dfa_eval_append, hw q, ← DFA.mem_acceptsFrom]
    have h3 : witness p ++ v ∈ M'.accepts ↔ v ∈ M'.acceptsFrom (f p) := by
      rw [DFA.mem_accepts, dfa_eval_append, ← DFA.mem_acceptsFrom]
    have h4 : witness q ++ v ∈ M'.accepts ↔ v ∈ M'.acceptsFrom (f q) := by
      rw [DFA.mem_accepts, dfa_eval_append, ← DFA.mem_acceptsFrom]
    rw [h1, h2, ← hlang, h3, h4, hpq]
  exact Fintype.card_le_of_injective f hinj

/-! ### Reachability and Well-Formed Moves -/

namespace DSA

variable {α : Type u} {Q : Type v}

/-- In a well-formed DSA, every transition `t` fires on its own label `t.label`. -/
private theorem isMove_self_of_isWellFormed {A : DSA α Q} (hwf : A.IsWellFormed)
    {t : Transition α Q} (ht : t ∈ A.transitions) : A.IsMove t t.label := by
  refine ⟨ht, ⟨mem_out.2 ⟨t.dst, ht⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩, ?_⟩
  intro u hu hne l hl hlu
  exact (isWellFormed_iff.1 hwf) t.src l hl t.label (mem_out.2 ⟨t.dst, ht⟩) u hu hne hlu

/-- Appending a single move onto a complete run (`rem = []`) yields a complete run. -/
private theorem runFrom_nil_append_move {A : DSA α Q} {p q : Q} {w w' : List α}
    {t : Transition α Q} (hrun : A.RunFrom p w q []) (hsrc : t.src = q) (hm : A.IsMove t w') :
    A.RunFrom p (w ++ w') t.dst [] := by
  generalize hrem : ([] : List α) = rem at hrun
  induction hrun with
  | stop _ =>
    subst hrem; rw [List.nil_append, ← List.append_nil w']
    exact RunFrom.step hsrc rfl hm (RunFrom.stop (A.hasNoMovePrefix_nil _))
  | step hsrc₁ hdst₁ hm₁ _ ih =>
    rw [List.append_assoc]
    exact RunFrom.step hsrc₁ hdst₁ hm₁ (ih hsrc hrem)

/-- A complete run `A.RunFrom p w q []` sends `.dsa p` to `.dsa q` in `A.trackingDFA`. -/
private theorem trackingDFA_evalFrom_of_runFrom_nil {A : DSA α Q} {p q : Q} {w : List α}
    (hrun : A.RunFrom p w q []) : A.trackingDFA.evalFrom (.dsa p) w = .dsa q := by
  generalize hrem : ([] : List α) = rem at hrun
  induction hrun with
  | stop _ => subst hrem; exact DFA.evalFrom_nil _ _
  | step hsrc hdst hm _ ih =>
    rw [DFA.evalFrom_of_append, ← hsrc, (trackingDFA_evalFrom_of_isMove hm).1, hdst, ih hrem]

/-- A complete run `A.RunFrom p w q []` shifts acceptance of `w ++ v` from `p` to `v` from `q`. -/
private theorem mem_acceptsFrom_of_runFrom_nil {A : DSA α Q} {p q : Q} {w : List α}
    (hrun : A.RunFrom p w q []) (v : List α) :
    w ++ v ∈ A.AcceptsFrom p ↔ v ∈ A.AcceptsFrom q := by
  generalize hrem : ([] : List α) = rem at hrun
  induction hrun with
  | stop _ => subst hrem; rfl
  | step hsrc hdst hm _ ih =>
    rw [List.append_assoc, mem_acceptsFrom_of_isMove hsrc hm, hdst, ih hrem]

/-- Every state of a minimal sDSA is reachable from `A.init` in `A.trackingDFA`. -/
public theorem IsMinimalStrong.reachable_trackingDFA [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimalStrong) (q : Q) : ∃ w : List α, A.trackingDFA.eval w = .dsa q := by
  classical
  let R : Set Q := { r | ∃ w, A.RunFrom A.init w r [] }
  have hclosed : ∀ t ∈ A.transitions, t.src ∈ R → t.dst ∈ R := by
    intro t ht ⟨w, hw⟩
    exact ⟨w ++ t.label, runFrom_nil_append_move hw rfl
      (isMove_self_of_isWellFormed hmin.isWellFormed ht)⟩
  have hmemR : q ∈ R := by
    by_contra hqnot
    let AR : DSA α { r : Q // r ∈ R } :=
      { init := ⟨A.init, ⟨[], RunFrom.stop (A.hasNoMovePrefix_nil _)⟩⟩
        accept := { r | r.1 ∈ A.accept }
        transitions :=
          (A.transitions.filter fun t => t.src ∈ R).attach.image fun ⟨t, ht⟩ =>
            ⟨⟨t.src, (Finset.mem_filter.1 ht).2⟩, t.label,
              ⟨t.dst, hclosed t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2⟩⟩
        nonempty_label := by
          intro s hs
          obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.1 hs
          exact A.nonempty_label t (Finset.mem_filter.1 ht).1
        deterministic := by
          intro s₁ hs₁ s₂ hs₂ hsrc hlbl
          obtain ⟨⟨t₁, ht₁⟩, _, rfl⟩ := Finset.mem_image.1 hs₁
          obtain ⟨⟨t₂, ht₂⟩, _, rfl⟩ := Finset.mem_image.1 hs₂
          have hdst := A.deterministic t₁ (Finset.mem_filter.1 ht₁).1 t₂
            (Finset.mem_filter.1 ht₂).1 (congrArg Subtype.val hsrc) hlbl
          exact Subtype.ext hdst }
    have hout : ∀ r : { r : Q // r ∈ R }, AR.out r = A.out r.1 := by
      intro r; ext l; rw [mem_out, mem_out]
      constructor
      · rintro ⟨d, hd⟩
        obtain ⟨⟨t, ht⟩, _, heq⟩ := Finset.mem_image.1 hd
        refine ⟨t.dst, ?_⟩
        convert (Finset.mem_filter.1 ht).1 using 1
        exact Transition.ext (congrArg Subtype.val (congrArg Transition.src heq)).symm
          (congrArg Transition.label heq).symm rfl
      · rintro ⟨d, hd⟩
        refine ⟨⟨d, hclosed ⟨r.1, l, d⟩ hd r.2⟩, ?_⟩
        exact Finset.mem_image.2 ⟨⟨⟨r.1, l, d⟩, Finset.mem_filter.2 ⟨hd, r.2⟩⟩,
          Finset.mem_attach _ _, rfl⟩
    have hacc : ∀ (r : { r : Q // r ∈ R }) (w : List α),
        w ∈ AR.AcceptsFrom r ↔ w ∈ A.AcceptsFrom r.1 := by
      intro r w
      induction hlen : w.length using Nat.strong_induction_on generalizing r w with
      | ind n ih =>
        by_cases hno : A.HasNoMovePrefix r.1 w
        · have hno' : AR.HasNoMovePrefix r w := by
            rw [hasNoMovePrefix_iff] at hno ⊢
            intro u hu l hl hlu; rw [hout] at hl; exact hno u hu l hl hlu
          rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
          rfl
        · rw [hasNoMovePrefix_iff_no_move] at hno; push Not at hno
          obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
          obtain ⟨w₂, rfl⟩ := hw₁p
          let d' : { r : Q // r ∈ R } := ⟨t.dst, hclosed t hm.mem_transitions (hsrc ▸ r.2)⟩
          let t' : Transition α { r : Q // r ∈ R } := ⟨r, t.label, d'⟩
          have ht'_mem : t' ∈ AR.transitions :=
            Finset.mem_image.2 ⟨⟨t, Finset.mem_filter.2 ⟨hm.mem_transitions, hsrc ▸ r.2⟩⟩,
              Finset.mem_attach _ _, Transition.ext (Subtype.ext hsrc) rfl rfl⟩
          have hm' : AR.IsMove t' w₁ := by
            refine ⟨ht'_mem, ?_, ?_⟩
            · rw [show t'.src = r from rfl, hout, ← hsrc]; exact hm.longest
            · intro u hu hne l hl hlu
              rw [show t'.src = r from rfl, hout, ← hsrc] at hl
              exact hm.no_proper_prefix u hu hne l hl hlu
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < w₁.length := List.length_pos_iff.2 hm.ne_nil
            rw [List.length_append] at hlen; omega
          rw [mem_acceptsFrom_of_isMove (t := t') rfl hm', mem_acceptsFrom_of_isMove hsrc hm]
          exact ih w₂.length hw₂lt d' w₂ rfl
    have hlang : AR.language = A.language := by
      ext w; rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init]; exact hacc AR.init w
    have hstr : AR.IsStronglyDeterministic := by
      rw [isStronglyDeterministic_iff]
      intro r u hu v hv huv u' hu' hu'p v' hv' hv'p hv'ne
      rw [hout] at hu hv
      exact (isStronglyDeterministic_iff.1 hmin.isStronglyDeterministic) r.1 u hu v hv huv
        u' hu' hu'p v' hv' hv'p hv'ne
    have hsize : AR.totalSize < A.totalSize := by
      rw [totalSize_eq, totalSize_eq]
      have hcardQ : Fintype.card { r : Q // r ∈ R } < Fintype.card Q := by
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
            have : q ∈ Finset.univ.filter (· ∈ R) := heq.symm ▸ Finset.mem_univ q
            exact hqnot (Finset.mem_filter.1 this).2⟩)
      let F := A.transitions.filter fun t => t.src ∈ R
      let imgFn : { t : Transition α Q // t ∈ F } → Transition α { r : Q // r ∈ R } :=
        fun ⟨t, ht⟩ => ⟨⟨t.src, (Finset.mem_filter.1 ht).2⟩, t.label,
          ⟨t.dst, hclosed t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2⟩⟩
      have hcardT : AR.transitions.card ≤ A.transitions.card :=
        le_trans Finset.card_image_le (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
      have hsumT : ∑ s ∈ AR.transitions, s.label.length ≤ ∑ t ∈ A.transitions, t.label.length := by
        calc ∑ s ∈ AR.transitions, s.label.length
            ≤ ∑ x ∈ F.attach, (imgFn x).label.length :=
              Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
          _ = ∑ t ∈ F, t.label.length := Finset.sum_attach F (fun t => t.label.length)
          _ ≤ ∑ t ∈ A.transitions, t.label.length :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    have hle := hmin.le_totalSize AR hstr hlang
    omega
  obtain ⟨w, hw⟩ := hmemR
  exact ⟨w, by
    change A.trackingDFA.evalFrom A.trackingDFA.start w = .dsa q
    rw [trackingDFA_start]
    exact trackingDFA_evalFrom_of_runFrom_nil hw⟩

/-! ### Step 1: No Equivalent Prefix States on the Same Transition Path -/

/-- Helper: in a well-formed DSA `A`, reading a nonempty `β ∈ A.outProperPrefixes q` from `.dsa q`
in `A.trackingDFA` lands in `.pref q β`. -/
private theorem trackingDFA_evalFrom_outProperPrefix {A : DSA α Q} (hwf : A.IsWellFormed)
    {q : Q} {β : List α} (hβ : β ∈ A.outProperPrefixes q) (hβne : β ≠ []) :
    A.trackingDFA.evalFrom (.dsa q) β = .pref q β hβ hβne := by
  have hno : A.HasNoMovePrefix q β := by
    rw [hasNoMovePrefix_iff]
    intro x hx l hl hlx
    rcases mem_outProperPrefixes_iff.1 hβ with rfl | ⟨u, hu, hβu, hβne_u⟩
    · exact hβne rfl
    · have hxne : x ≠ u := fun heq => by
        have h1 := hx.length_le
        have h2 : β.length < u.length :=
          Nat.lt_of_le_of_ne hβu.length_le
            (fun h => hβne_u (eq_of_isPrefix_of_length_eq hβu (List.prefix_refl u) h))
        rw [heq] at h1; omega
      exact (isWellFormed_iff.1 hwf) q l hl u hu x (hx.trans hβu) hxne hlx
  obtain ⟨hst, hnd, hlong⟩ := trackingDFA_evalFrom_of_hasNoMovePrefix hno
  have hlong_β : IsLongestSuffixIn (A.outProperPrefixes q) β β :=
    ⟨hβ, List.suffix_refl β, fun _ _ h => h.length_le⟩
  exact TrackingState.eq_of_isDSA_false (hnd hβne) (TrackingState.isDSA_pref q β hβ hβne)
    (hst.trans (TrackingState.state_pref q β hβ hβne).symm)
    ((hlong.unique hlong_β).trans (TrackingState.word_pref q β hβ hβne).symm)

/-- Under the no-copy-equivalence hypothesis, no reachable state of `A.trackingDFA` distinct from
`.dsa p` has the same residual language as `.dsa p`. -/
private theorem no_reachable_equiv_dsa_of_no_copy [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimalStrong)
    (hno_copy : ∀ q : Q, (∃ w, A.trackingDFA.eval w = .copy q) →
      ∀ p : Q, A.trackingDFA.acceptsFrom (.copy q) ≠ A.trackingDFA.acceptsFrom (.dsa p))
    {p : Q} {s : TrackingState A} (hs_reach : ∃ w, A.trackingDFA.eval w = s)
    (heqv : A.trackingDFA.acceptsFrom s = A.trackingDFA.acceptsFrom (.dsa p)) :
    s = .dsa p := by
  cases s with
  | dsa r =>
    rw [trackingDFA_acceptsFrom, trackingDFA_acceptsFrom] at heqv
    exact congrArg TrackingState.dsa (minimal_strong_dsa_no_equivalent_states hmin heqv)
  | pref q β hβ hβne =>
    exact False.elim (minimal_strong_dsa_no_dsa_equiv_pref hmin p q hβ hβne heqv.symm)
  | copy q =>
    exact False.elim (hno_copy q hs_reach p heqv)

/-- **Section 6, Step 1**: Under the no-copy-equivalence hypothesis, if two reachable prefix states
`.pref q α` and `.pref q β` of a minimal sDSA `A` are equivalent in `A.trackingDFA`, then `α`
cannot be a proper prefix of `β`. -/
public theorem minimal_strong_dsa_no_prefix_equiv [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimalStrong)
    (hno_copy : ∀ q : Q, (∃ w, A.trackingDFA.eval w = .copy q) →
      ∀ p : Q, A.trackingDFA.acceptsFrom (.copy q) ≠ A.trackingDFA.acceptsFrom (.dsa p))
    {q : Q} {u₁ u₂ : List α}
    (hu₁ : u₁ ∈ A.outProperPrefixes q) (hu₁ne : u₁ ≠ [])
    (hu₂ : u₂ ∈ A.outProperPrefixes q) (hu₂ne : u₂ ≠ [])
    (hreach₁ : ∃ w, A.trackingDFA.eval w = .pref q u₁ hu₁ hu₁ne)
    (heqv : A.trackingDFA.acceptsFrom (.pref q u₁ hu₁ hu₁ne) =
      A.trackingDFA.acceptsFrom (.pref q u₂ hu₂ hu₂ne)) :
    ¬ (u₁ <+: u₂ ∧ u₁ ≠ u₂) := by
  classical
  rintro ⟨hpref, hne⟩
  have hwf := hmin.isWellFormed
  have hstr := hmin.isStronglyDeterministic
  -- Pick `t = ⟨q, u, q'⟩ ∈ A.transitions` with `u₂` a proper prefix of `u`, so `u = u₂ ++ γ`.
  rcases mem_outProperPrefixes_iff.1 hu₂ with rfl | ⟨u, hu_out, hu₂u, hu₂ne_u⟩
  · exact hu₂ne rfl
  obtain ⟨q', ht⟩ := mem_out.1 hu_out
  have ⟨γ, hγ⟩ := hu₂u
  have hγne : γ ≠ [] := fun hnil => by rw [hnil, List.append_nil] at hγ; exact hu₂ne_u hγ
  -- Reading `γ` from `.pref q u₂` lands at `.dsa q'`.
  have heval₂ : A.trackingDFA.evalFrom (.pref q u₂ hu₂ hu₂ne) γ = .dsa q' := by
    rw [← trackingDFA_evalFrom_outProperPrefix hwf hu₂ hu₂ne, ← DFA.evalFrom_of_append, hγ]
    exact (trackingDFA_evalFrom_of_isMove (isMove_self_of_isWellFormed hwf ht)).1
  -- Reading `γ` from `.pref q u₁` reaches a state equivalent to `.dsa q'`, hence `.dsa q'`.
  let s := A.trackingDFA.evalFrom (.pref q u₁ hu₁ hu₁ne) γ
  have hs_reach : ∃ w, A.trackingDFA.eval w = s := by
    obtain ⟨w, hw⟩ := hreach₁
    exact ⟨w ++ γ, by rw [dfa_eval_append, hw]⟩
  have hs_eqv : A.trackingDFA.acceptsFrom s = A.trackingDFA.acceptsFrom (.dsa q') := by
    ext x
    rw [DFA.mem_acceptsFrom, ← DFA.evalFrom_of_append, ← DFA.mem_acceptsFrom, heqv,
      DFA.mem_acceptsFrom, DFA.evalFrom_of_append, heval₂, ← DFA.mem_acceptsFrom]
  have hs_dsa : s = .dsa q' := no_reachable_equiv_dsa_of_no_copy hmin hno_copy hs_reach hs_eqv
  -- Hence reading `u₁ ++ γ` from `.dsa q` lands at `.dsa q'`.
  have heval₁ : A.trackingDFA.evalFrom (.dsa q) (u₁ ++ γ) = .dsa q' := by
    rw [DFA.evalFrom_of_append, trackingDFA_evalFrom_outProperPrefix hwf hu₁ hu₁ne]; exact hs_dsa
  -- Find the shortest nonempty prefix `p` of `u₁ ++ γ` landing in a DSA state.
  have hex : ∃ k, 0 < k ∧ k ≤ (u₁ ++ γ).length ∧
      (A.trackingDFA.evalFrom (.dsa q) ((u₁ ++ γ).take k)).isDSA = true :=
    ⟨(u₁ ++ γ).length, by rw [List.length_append]; have := List.length_pos_iff.2 hγne; omega,
      le_refl _, by rw [List.take_length, heval₁, TrackingState.isDSA_dsa]⟩
  let k := Nat.find hex
  obtain ⟨hk0, hkle, hkdsa⟩ := Nat.find_spec hex
  let p := (u₁ ++ γ).take k
  have hp_ne : p ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [List.length_take_of_le hkle, List.length_nil] at this; omega
  have hmin_k : ∀ pre, pre <+: p → pre ≠ [] → pre ≠ p →
      (A.trackingDFA.evalFrom (.dsa q) pre).isDSA = false := by
    intro pre hpre hpne hne'
    have hlt : pre.length < k := by
      have h1 := Nat.lt_of_le_of_ne hpre.length_le
        (fun h => hne' (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl _) h))
      rw [List.length_take_of_le hkle] at h1; exact h1
    have hpre_eq : (u₁ ++ γ).take pre.length = pre := by
      obtain ⟨r, hr⟩ := hpre.trans (List.take_prefix k (u₁ ++ γ))
      rw [← hr]; simp
    cases hb : (A.trackingDFA.evalFrom (.dsa q) pre).isDSA with
    | false => rfl
    | true =>
      exact False.elim (Nat.find_min hex hlt
        ⟨List.length_pos_iff.2 hpne, le_trans hlt.le hkle, hpre_eq.symm ▸ hb⟩)
  cases hps : A.trackingDFA.evalFrom (.dsa q) p with
  | pref _ _ _ _ => rw [hps, TrackingState.isDSA_pref] at hkdsa; cases hkdsa
  | copy _ => rw [hps, TrackingState.isDSA_copy] at hkdsa; cases hkdsa
  | dsa r =>
    obtain ⟨v, hmv⟩ := trackingDFA_exists_move_of_first_dsa hp_ne hps hmin_k
    have hv_out : v ∈ A.out q := hmv.longest.mem
    have hlen_u₁ : u₁.length < u₂.length :=
      Nat.lt_of_le_of_ne hpref.length_le
        (fun h => hne (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl _) h))
    have hkle' : k ≤ u₁.length + γ.length := by
      have h : k ≤ (u₁ ++ γ).length := hkle
      rwa [List.length_append] at h
    have hp_len_lt_u : p.length < u.length := by
      have hplen : p.length = k := List.length_take_of_le hkle
      have hulen : u.length = u₂.length + γ.length := by rw [← hγ, List.length_append]
      omega
    have hv_ne_u : v ≠ u := fun heq => by
      have hlen_v : v.length ≤ p.length := hmv.longest.isSuffix.length_le
      rw [heq] at hlen_v; omega
    -- `p` must strictly extend `u₁`, because `u₁` is a proper prefix of `u`.
    have hk_gt : u₁.length < k := by
      by_contra hle; push Not at hle
      have hp_pref_u₁ : p <+: u₁ := by
        dsimp only [p]; rw [List.take_append_of_le_length hle]; exact List.take_prefix k u₁
      have hp_ne_u : p ≠ u := fun heq => by rw [heq] at hp_len_lt_u; omega
      exact (isWellFormed_iff.1 hwf) q v hv_out u hu_out p
        (hp_pref_u₁.trans (hpref.trans hu₂u)) hp_ne_u hmv.longest.isSuffix
    let γ₁ := γ.take (k - u₁.length)
    have hp_eq : p = u₁ ++ γ₁ := by
      dsimp only [p, γ₁]; rw [List.take_append]
      have htake1 : u₁.take k = u₁ := List.take_of_length_le hk_gt.le
      rw [htake1]
    have hγ₁_pref : γ₁ <+: γ := List.take_prefix _ γ
    have hγ₁_len : γ₁.length = k - u₁.length := by
      dsimp only [γ₁]; rw [List.length_take_of_le (by omega)]
    -- If `v.length > γ₁.length`, `v` overlaps `u₁` with a nonempty prefix that is a suffix of `u₁`,
    -- contradicting `A.IsStronglyDeterministic`!
    have hv_le_γ₁ : v.length ≤ γ₁.length := by
      by_contra hgt; push Not at hgt
      have hγ₁_suf_v : γ₁ <:+ v :=
        isSuffix_of_isSuffix_of_length_le (hp_eq ▸ List.suffix_append u₁ γ₁) hmv.longest.isSuffix
          (by omega)
      obtain ⟨x, hx⟩ := hγ₁_suf_v
      have hxne : x ≠ [] := fun hnil => by rw [hnil, List.nil_append] at hx; rw [← hx] at hgt; omega
      have hxu₁ : x <:+ u₁ := by
        obtain ⟨pre, hpre⟩ := hmv.longest.isSuffix
        rw [hp_eq, ← hx, ← List.append_assoc] at hpre
        exact ⟨pre, List.append_cancel_right hpre⟩
      have hu₁ne_u : u₁ ≠ u := fun heq => by
        have := hu₂u.length_le; rw [heq] at hlen_u₁; omega
      exact (isStronglyDeterministic_iff.1 hstr) q v hv_out u hu_out hv_ne_u
        x hxne ⟨γ₁, hx⟩ u₁ hu₁ne (hpref.trans hu₂u) hu₁ne_u hxu₁
    have hv_suf_γ₁ : v <:+ γ₁ :=
      isSuffix_of_isSuffix_of_length_le hmv.longest.isSuffix (hp_eq ▸ List.suffix_append u₁ γ₁)
        hv_le_γ₁
    -- Now `γ₁` MUST equal `γ`, else `u₂ ++ γ₁` is a proper prefix of `u` ending in `v`!
    have hγ₁_eq : γ₁ = γ := by
      by_contra hγ₁_ne
      have hpref_u : u₂ ++ γ₁ <+: u := by
        rw [← hγ]; exact List.prefix_append_right_inj u₂ |>.2 hγ₁_pref
      have hne_u : u₂ ++ γ₁ ≠ u := fun heq => hγ₁_ne (List.append_cancel_left (heq.trans hγ.symm))
      exact (isWellFormed_iff.1 hwf) q v hv_out u hu_out (u₂ ++ γ₁) hpref_u hne_u
        (hv_suf_γ₁.trans (List.suffix_append u₂ γ₁))
    -- Thus `p = u₁ ++ γ`, so `r = q'`, and `⟨q, u, q'⟩` is a useless bigger-suffix transition!
    have hp_all : p = u₁ ++ γ := by rw [hp_eq, hγ₁_eq]
    have hr_eq : r = q' := by
      have := hps.symm.trans (hp_all ▸ heval₁)
      injection this
    rw [hr_eq] at hps hmv
    have hv_suf_u : v <:+ u := by
      rw [← hγ]; exact (hγ₁_eq ▸ hv_suf_γ₁).trans (List.suffix_append u₂ γ)
    -- Any `s ∈ A.transitions` at `q` with `v <:+ s.label <:+ u` and `s.label ≠ u` must satisfy
    -- `s.label.length ≤ γ.length` (by `IsStronglyDeterministic`), hence `s.label <:+ u₁ ++ γ`,
    -- hence `s.label = v` (by `hmv.longest`), hence `s.dst = q'`!
    have huseless : A.IsUselessBiggerSuffixTrans ⟨q, u, q'⟩ := by
      refine (isUselessBiggerSuffixTrans_iff).2
        ⟨ht, ⟨q, v, q'⟩, hmv.mem_transitions, rfl, rfl, hv_ne_u, hv_suf_u, ?_⟩
      intro s hs hssrc hvs hsu
      by_cases hslu : s.label = u
      · exact A.deterministic s hs ⟨q, u, q'⟩ ht hssrc hslu
      · have hs_le_γ : s.label.length ≤ γ.length := by
          by_contra hgt; push Not at hgt
          have hγ_suf_s : γ <:+ s.label :=
            isSuffix_of_isSuffix_of_length_le (hγ ▸ List.suffix_append u₂ γ) hsu (by omega)
          obtain ⟨x, hx⟩ := hγ_suf_s
          have hxne : x ≠ [] := fun hnil => by
            rw [hnil, List.nil_append] at hx; rw [← hx] at hgt; omega
          have hxu₂ : x <:+ u₂ := by
            obtain ⟨pre, hpre⟩ := hsu
            rw [← hγ, ← hx, ← List.append_assoc] at hpre
            exact ⟨pre, List.append_cancel_right hpre⟩
          have hs_out : s.label ∈ A.out q :=
            mem_out.2 ⟨s.dst, by convert hs using 1; exact Transition.ext hssrc.symm rfl rfl⟩
          exact (isStronglyDeterministic_iff.1 hstr) q s.label hs_out
            u hu_out hslu x hxne ⟨γ, hx⟩ u₂ hu₂ne hu₂u hu₂ne_u hxu₂
        have hs_suf_γ : s.label <:+ γ :=
          isSuffix_of_isSuffix_of_length_le hsu (hγ ▸ List.suffix_append u₂ γ) hs_le_γ
        have hs_suf_p : s.label <:+ p :=
          hp_all.symm ▸ hs_suf_γ.trans (List.suffix_append u₁ γ)
        have hs_le_v : s.label.length ≤ v.length :=
          hmv.longest.le_length s.label
            (mem_out.2 ⟨s.dst, by convert hs using 1; exact Transition.ext hssrc.symm rfl rfl⟩)
            hs_suf_p
        have hslv : s.label = v :=
          eq_of_isSuffix_of_length_eq hvs (List.suffix_refl _)
            (Nat.le_antisymm hvs.length_le hs_le_v) |> Eq.symm
        exact A.deterministic s hs ⟨q, v, q'⟩ hmv.mem_transitions hssrc hslv
    exact (hasNoUselessTransitions_iff.1 hmin.hasNoUselessTransitions).1 ⟨q, u, q'⟩ huseless

end DSA

/-! ### Steps 2–3: Canonical Quotient DFA and Repaired Section 6 Theorem -/

/-- **Repaired Section 6 Theorem**: Let `A` be a minimal sDSA over a finite alphabet `α` such that
no reachable copy state `.copy q` in `A.trackingDFA` is equivalent to any DSA state `.dsa p` (the
exact condition Lemma `lem:sdsa-equivalent-states` aimed to establish). Then there exists a finite
canonical minimal complete DFA `M_can` for `A.language` and a suffix-tracking subset `S_can` from
which `A` is derived. -/
public theorem minimal_strong_dsa_derivable_from_canonical_dfa_of_no_copy_equiv
    {α : Type u} {Q : Type v} [Fintype α] [Fintype Q] (A : DSA α Q)
    (hmin : A.IsMinimalStrong)
    (hno_copy : ∀ q : Q, (∃ w, A.trackingDFA.eval w = .copy q) →
      ∀ p : Q, A.trackingDFA.acceptsFrom (.copy q) ≠ A.trackingDFA.acceptsFrom (.dsa p)) :
    ∃ (Q_can : Type (max u v)) (_ : Fintype Q_can) (M_can : DFA α Q_can) (S_can : Set Q_can),
      IsCanonicalDFA M_can ∧ M_can.accepts = A.language ∧ IsDerivedFrom M_can S_can A := by
  classical
  have hwf := hmin.isWellFormed
  have hreach_dsa : ∀ q : Q, ∃ w, A.trackingDFA.eval w = .dsa q :=
    fun q => hmin.reachable_trackingDFA q
  -- Build the reachable sub-type `Reach` of `A.trackingDFA` and its Myhill–Nerode quotient `Q_can`.
  let Reach := { s : DSA.TrackingState A // ∃ w : List α, A.trackingDFA.eval w = s }
  let eqSetoid : Setoid Reach :=
    { r := fun s₁ s₂ => A.trackingDFA.acceptsFrom s₁.1 = A.trackingDFA.acceptsFrom s₂.1
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  let _ : Setoid Reach := eqSetoid
  let Q_can : Type (max u v) := Quotient eqSetoid
  let π : Reach → Q_can := Quotient.mk eqSetoid
  have hstep_reach : ∀ (s : Reach) (a : α),
      ∃ w : List α, A.trackingDFA.eval w = A.trackingDFA.step s.1 a := by
    intro ⟨s, w, hw⟩ a
    exact ⟨w ++ [a], by rw [dfa_eval_append, hw]; rfl⟩
  have hstep_compat : ∀ (s₁ s₂ : Reach), eqSetoid.r s₁ s₂ → ∀ a : α,
      eqSetoid.r ⟨A.trackingDFA.step s₁.1 a, hstep_reach s₁ a⟩
        ⟨A.trackingDFA.step s₂.1 a, hstep_reach s₂ a⟩ := by
    intro s₁ s₂ h a
    change A.trackingDFA.acceptsFrom (A.trackingDFA.step s₁.1 a) =
      A.trackingDFA.acceptsFrom (A.trackingDFA.step s₂.1 a)
    ext w
    have h1 : w ∈ A.trackingDFA.acceptsFrom (A.trackingDFA.step s₁.1 a) ↔
        a :: w ∈ A.trackingDFA.acceptsFrom s₁.1 := by
      simp [DFA.mem_acceptsFrom, DFA.evalFrom_cons]
    have h2 : w ∈ A.trackingDFA.acceptsFrom (A.trackingDFA.step s₂.1 a) ↔
        a :: w ∈ A.trackingDFA.acceptsFrom s₂.1 := by
      simp [DFA.mem_acceptsFrom, DFA.evalFrom_cons]
    rw [h1, h2, h]
  have hacc_compat : ∀ (s₁ s₂ : Reach), eqSetoid.r s₁ s₂ →
      (s₁.1 ∈ A.trackingDFA.accept) = (s₂.1 ∈ A.trackingDFA.accept) := by
    intro s₁ s₂ h
    apply propext
    have h1 : s₁.1 ∈ A.trackingDFA.accept ↔ ([] : List α) ∈ A.trackingDFA.acceptsFrom s₁.1 := by
      simp [DFA.mem_acceptsFrom]
    have h2 : s₂.1 ∈ A.trackingDFA.accept ↔ ([] : List α) ∈ A.trackingDFA.acceptsFrom s₂.1 := by
      simp [DFA.mem_acceptsFrom]
    rw [h1, h2, h]
  let M_can : DFA α Q_can :=
    { start := π ⟨.dsa A.init, ⟨[], by rw [DFA.eval_nil, DSA.trackingDFA_start]⟩⟩
      accept := { x : Q_can | Quotient.liftOn x (fun s => s.1 ∈ A.trackingDFA.accept)
        (fun s₁ s₂ h => hacc_compat s₁ s₂ h) }
      step := fun x a => Quotient.liftOn x
        (fun s => π ⟨A.trackingDFA.step s.1 a, hstep_reach s a⟩)
        (fun s₁ s₂ h => Quotient.sound (hstep_compat s₁ s₂ h a)) }
  have heval_reach : ∀ (s : Reach) (w : List α),
      ∃ u, A.trackingDFA.eval u = A.trackingDFA.evalFrom s.1 w := by
    intro ⟨s, u, hu⟩ w
    exact ⟨u ++ w, by rw [dfa_eval_append, hu]⟩
  have hM_evalFrom : ∀ (s : Reach) (w : List α),
      M_can.evalFrom (π s) w = π ⟨A.trackingDFA.evalFrom s.1 w, heval_reach s w⟩ := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a ws ih =>
      rw [DFA.evalFrom_cons]
      change M_can.evalFrom (π ⟨A.trackingDFA.step s.1 a, hstep_reach s a⟩) ws = _
      rw [ih ⟨A.trackingDFA.step s.1 a, hstep_reach s a⟩]; rfl
  have hM_eval : ∀ (w : List α),
      M_can.eval w = π ⟨A.trackingDFA.eval w, ⟨w, rfl⟩⟩ := by
    intro w
    change M_can.evalFrom (π ⟨.dsa A.init, _⟩) w = _
    rw [hM_evalFrom]
    congr 1
    exact Subtype.ext (by
      change A.trackingDFA.evalFrom (.dsa A.init) w = A.trackingDFA.evalFrom A.trackingDFA.start w
      rw [DSA.trackingDFA_start])
  have hM_acceptsFrom : ∀ (s : Reach), M_can.acceptsFrom (π s) = A.trackingDFA.acceptsFrom s.1 := by
    intro s; ext w
    rw [DFA.mem_acceptsFrom, hM_evalFrom, DFA.mem_acceptsFrom]; rfl
  have hM_can : IsCanonicalDFA M_can := by
    refine ⟨?_, ?_⟩
    · intro x
      refine Quotient.inductionOn x fun ⟨s, w, hw⟩ => ⟨w, ?_⟩
      rw [hM_eval]; congr 1; exact Subtype.ext hw
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun s₁ s₂ h => ?_) hxy
      rw [hM_acceptsFrom, hM_acceptsFrom] at h
      exact Quotient.sound h
  have hM_accepts : M_can.accepts = A.language := by
    change M_can.acceptsFrom M_can.start = A.language
    rw [show M_can.start = π ⟨.dsa A.init, ⟨[], by rw [DFA.eval_nil, DSA.trackingDFA_start]⟩⟩
        from rfl,
      hM_acceptsFrom, DSA.trackingDFA_acceptsFrom, DSA.language_eq_acceptsFrom_init]
  -- Define `S_can` as the image of DSA states under `π`.
  let dsaReach : Q → Reach := fun q => ⟨.dsa q, hreach_dsa q⟩
  let S_can : Set Q_can := { x | ∃ q : Q, π (dsaReach q) = x }
  have hno_equiv : ∀ (p : Q) (s : Reach), π s = π (dsaReach p) → s.1 = .dsa p := by
    intro p s h
    have heqv : A.trackingDFA.acceptsFrom s.1 = A.trackingDFA.acceptsFrom (.dsa p) :=
      Quotient.exact h
    cases hs : s.1 with
    | dsa r =>
      rw [hs, DSA.trackingDFA_acceptsFrom, DSA.trackingDFA_acceptsFrom] at heqv
      exact congrArg DSA.TrackingState.dsa (DSA.minimal_strong_dsa_no_equivalent_states hmin heqv)
    | pref q β hβ hβne =>
      rw [hs] at heqv
      exact False.elim (DSA.minimal_strong_dsa_no_dsa_equiv_pref hmin p q hβ hβne heqv.symm)
    | copy q =>
      rw [hs] at heqv
      exact False.elim (hno_copy q (hs ▸ s.2) p heqv)
  have hmem_S_iff : ∀ s : Reach, π s ∈ S_can ↔ ∃ q : Q, s.1 = .dsa q := by
    intro s; constructor
    · rintro ⟨q, hq⟩; exact ⟨q, hno_equiv q s hq.symm⟩
    · rintro ⟨q, hq⟩; exact ⟨q, congrArg π (Subtype.ext hq.symm)⟩
  have hπ_dsa_inj : Function.Injective (fun q : Q => π (dsaReach q)) := by
    intro p q hpq
    have := hno_equiv q (dsaReach p) hpq
    injection this
  -- Step 2: Every `β ∈ outProperPrefixes q` (`β ≠ []`) and every `u ∈ out q` is a simple word in
  -- `(M_can, S_can)`.
  have hpref_reach : ∀ (q : Q) {β : List α} (hβ : β ∈ A.outProperPrefixes q) (hβne : β ≠ []),
      ∃ w, A.trackingDFA.eval w = .pref q β hβ hβne := by
    intro q β hβ hβne
    obtain ⟨w, hw⟩ := hreach_dsa q
    exact ⟨w ++ β, by
      rw [dfa_eval_append, hw]; exact DSA.trackingDFA_evalFrom_outProperPrefix hwf hβ hβne⟩
  have hpref_simple : ∀ (q : Q) {β : List α} (hβ : β ∈ A.outProperPrefixes q) (hβne : β ≠ []),
      IsSimpleWord M_can S_can (π (dsaReach q))
        (π ⟨.pref q β hβ hβne, hpref_reach q hβ hβne⟩) β := by
    intro q β hβ hβne
    have htake_pref : ∀ i, 0 < i → i ≤ β.length →
        ∃ (h : β.take i ∈ A.outProperPrefixes q) (hne : β.take i ≠ []),
          A.trackingDFA.evalFrom (.dsa q) (β.take i) = .pref q (β.take i) h hne := by
      intro i hi hle
      have hmem : β.take i ∈ A.outProperPrefixes q := by
        obtain ⟨r, hr⟩ := List.take_prefix i β
        exact A.outProperPrefixes_prefixClosed q (hr.symm ▸ hβ)
      have hne : β.take i ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take_of_le hle, List.length_nil] at this; omega
      exact ⟨hmem, hne, DSA.trackingDFA_evalFrom_outProperPrefix hwf hmem hne⟩
    refine ⟨hβne, ?_, ?_, ?_⟩
    · rw [hM_evalFrom]; congr 1
      exact Subtype.ext (DSA.trackingDFA_evalFrom_outProperPrefix hwf hβ hβne)
    · intro i hi hlt hmemS
      rw [hM_evalFrom, hmem_S_iff] at hmemS
      obtain ⟨r, hr⟩ := hmemS
      obtain ⟨_, _, hp⟩ := htake_pref i hi hlt.le
      dsimp only [dsaReach] at hr
      rw [hp] at hr; cases hr
    · intro i j hij hj heq
      rw [hM_evalFrom, hM_evalFrom] at heq
      obtain ⟨hj_mem, hj_ne, hj_ev⟩ := htake_pref j (by omega) hj
      by_cases hi0 : i = 0
      · subst hi0
        have heq' : A.trackingDFA.acceptsFrom (.dsa q) =
            A.trackingDFA.acceptsFrom (.pref q (β.take j) hj_mem hj_ne) := by
          have h := Quotient.exact heq
          change A.trackingDFA.acceptsFrom _ = A.trackingDFA.acceptsFrom _ at h
          simpa only [dsaReach, List.take_zero, DFA.evalFrom_nil, hj_ev] using h
        exact False.elim (DSA.minimal_strong_dsa_no_dsa_equiv_pref hmin q q hj_mem hj_ne heq')
      · obtain ⟨hi_mem, hi_ne, hi_ev⟩ := htake_pref i (by omega) (le_trans hij.le hj)
        have heq' : A.trackingDFA.acceptsFrom (.pref q (β.take i) hi_mem hi_ne) =
            A.trackingDFA.acceptsFrom (.pref q (β.take j) hj_mem hj_ne) := by
          have h := Quotient.exact heq
          change A.trackingDFA.acceptsFrom _ = A.trackingDFA.acceptsFrom _ at h
          simpa only [dsaReach, hi_ev, hj_ev] using h
        have hreach_i : ∃ w, A.trackingDFA.eval w = .pref q (β.take i) hi_mem hi_ne := by
          obtain ⟨w, hw⟩ := hreach_dsa q
          exact ⟨w ++ β.take i, by rw [dfa_eval_append, hw, hi_ev]⟩
        have hpref_ij : β.take i <+: β.take j :=
          isPrefix_of_isPrefix_of_length_le (List.take_prefix i β) (List.take_prefix j β)
            (by rw [List.length_take_of_le (le_trans hij.le hj), List.length_take_of_le hj]
                exact hij.le)
        have hne_ij : β.take i ≠ β.take j := fun h => by
          have := congrArg List.length h
          rw [List.length_take_of_le (le_trans hij.le hj), List.length_take_of_le hj] at this
          omega
        exact False.elim (DSA.minimal_strong_dsa_no_prefix_equiv hmin hno_copy
          hi_mem hi_ne hj_mem hj_ne hreach_i heq' ⟨hpref_ij, hne_ij⟩)
  have hout_simple : ∀ t ∈ A.transitions,
      IsSimpleWord M_can S_can (π (dsaReach t.src)) (π (dsaReach t.dst)) t.label := by
    intro t ht
    have hne : t.label ≠ [] := A.nonempty_label t ht
    have htake_pref : ∀ i, 0 < i → i < t.label.length →
        ∃ (h : t.label.take i ∈ A.outProperPrefixes t.src) (hne' : t.label.take i ≠ []),
          A.trackingDFA.evalFrom (.dsa t.src) (t.label.take i) =
            .pref t.src (t.label.take i) h hne' := by
      intro i hi hlt
      have hmem : t.label.take i ∈ A.outProperPrefixes t.src := by
        refine DSA.mem_outProperPrefixes_iff.2 (Or.inr ⟨t.label, DSA.mem_out.2 ⟨t.dst, ht⟩,
          List.take_prefix i t.label, fun h => by
            have := congrArg List.length h; rw [List.length_take_of_le hlt.le] at this; omega⟩)
      have hne' : t.label.take i ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take_of_le hlt.le, List.length_nil] at this; omega
      exact ⟨hmem, hne', DSA.trackingDFA_evalFrom_outProperPrefix hwf hmem hne'⟩
    have heval_t : A.trackingDFA.evalFrom (.dsa t.src) t.label = .dsa t.dst :=
      (DSA.trackingDFA_evalFrom_of_isMove (DSA.isMove_self_of_isWellFormed hwf ht)).1
    refine ⟨hne, ?_, ?_, ?_⟩
    · rw [hM_evalFrom]; congr 1; exact Subtype.ext heval_t
    · intro i hi hlt hmemS
      rw [hM_evalFrom, hmem_S_iff] at hmemS
      obtain ⟨r, hr⟩ := hmemS
      obtain ⟨_, _, hp⟩ := htake_pref i hi hlt
      dsimp only [dsaReach] at hr
      rw [hp] at hr; cases hr
    · intro i j hij hj heq
      rw [hM_evalFrom, hM_evalFrom] at heq
      by_cases hjeq : j = t.label.length
      · subst hjeq
        by_cases hi0 : i = 0
        · exact ⟨hi0, rfl⟩
        · obtain ⟨hi_mem, hi_ne, hi_ev⟩ := htake_pref i (by omega) hij
          have heq' : A.trackingDFA.acceptsFrom (.pref t.src (t.label.take i) hi_mem hi_ne) =
              A.trackingDFA.acceptsFrom (.dsa t.dst) := by
            have h := Quotient.exact heq
            change A.trackingDFA.acceptsFrom _ = A.trackingDFA.acceptsFrom _ at h
            simpa only [dsaReach, List.take_length, hi_ev, heval_t] using h
          exact False.elim
            (DSA.minimal_strong_dsa_no_dsa_equiv_pref hmin t.dst t.src hi_mem hi_ne heq'.symm)
      · have hjlt : j < t.label.length := Nat.lt_of_le_of_ne hj hjeq
        obtain ⟨hj_mem, hj_ne, hj_ev⟩ := htake_pref j (by omega) hjlt
        by_cases hi0 : i = 0
        · subst hi0
          have heq' : A.trackingDFA.acceptsFrom (.dsa t.src) =
              A.trackingDFA.acceptsFrom (.pref t.src (t.label.take j) hj_mem hj_ne) := by
            have h := Quotient.exact heq
            change A.trackingDFA.acceptsFrom _ = A.trackingDFA.acceptsFrom _ at h
            simpa only [dsaReach, List.take_zero, DFA.evalFrom_nil, hj_ev] using h
          exact False.elim
            (DSA.minimal_strong_dsa_no_dsa_equiv_pref hmin t.src t.src hj_mem hj_ne heq')
        · obtain ⟨hi_mem, hi_ne, hi_ev⟩ := htake_pref i (by omega) (lt_trans hij hjlt)
          have heq' : A.trackingDFA.acceptsFrom (.pref t.src (t.label.take i) hi_mem hi_ne) =
              A.trackingDFA.acceptsFrom (.pref t.src (t.label.take j) hj_mem hj_ne) := by
            have h := Quotient.exact heq
            change A.trackingDFA.acceptsFrom _ = A.trackingDFA.acceptsFrom _ at h
            simpa only [dsaReach, hi_ev, hj_ev] using h
          have hreach_i := hpref_reach t.src hi_mem hi_ne
          have hpref_ij : t.label.take i <+: t.label.take j :=
            isPrefix_of_isPrefix_of_length_le (List.take_prefix i t.label)
              (List.take_prefix j t.label)
              (by rw [List.length_take_of_le (le_trans hij.le hjlt.le),
                    List.length_take_of_le hjlt.le]
                  exact hij.le)
          have hne_ij : t.label.take i ≠ t.label.take j := fun h => by
            have := congrArg List.length h
            rw [List.length_take_of_le (le_trans hij.le hjlt.le),
              List.length_take_of_le hjlt.le] at this
            omega
          exact False.elim (DSA.minimal_strong_dsa_no_prefix_equiv hmin hno_copy
            hi_mem hi_ne hj_mem hj_ne hreach_i heq' ⟨hpref_ij, hne_ij⟩)
  -- Helper: any simple word in `(M_can, S_can)` from `π (dsaReach q)` stays non-DSA on proper
  -- nonempty prefixes in `A.trackingDFA`.
  have hsimple_inter_nonDSA : ∀ {q : Q} {m : Q_can} {w : List α},
      IsSimpleWord M_can S_can (π (dsaReach q)) m w →
      ∀ pre, pre <+: w → pre ≠ [] → pre ≠ w →
        (A.trackingDFA.evalFrom (.dsa q) pre).isDSA = false := by
    intro q m w hw pre hpre hpne hpneW
    have hlt : pre.length < w.length :=
      Nat.lt_of_le_of_ne hpre.length_le
        (fun h => hpneW (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl w) h))
    have hpre_eq : w.take pre.length = pre := by obtain ⟨r, rfl⟩ := hpre; simp
    have hnotS : M_can.evalFrom (π (dsaReach q)) (w.take pre.length) ∉ S_can :=
      hw.inter_not_mem pre.length (List.length_pos_iff.2 hpne) hlt
    rw [hpre_eq, hM_evalFrom, hmem_S_iff] at hnotS
    cases hs : A.trackingDFA.evalFrom (.dsa q) pre with
    | dsa r => exact False.elim (hnotS ⟨r, hs⟩)
    | pref _ _ _ _ => exact DSA.TrackingState.isDSA_pref ..
    | copy _ => exact DSA.TrackingState.isDSA_copy ..
  -- Helper: if `w` is a simple word in `(M_can, S_can)` from `π (dsaReach q)` to `m ∉ S_can`, then
  -- `A.HasNoMovePrefix q w`.
  have hsimple_nonS_noMove : ∀ {q : Q} {m : Q_can} {w : List α},
      IsSimpleWord M_can S_can (π (dsaReach q)) m w → m ∉ S_can → A.HasNoMovePrefix q w := by
    intro q m w hw hmS
    have hstay : ∀ pre, pre <+: w → pre ≠ [] →
        (A.trackingDFA.evalFrom (.dsa q) pre).isDSA = false := by
      intro pre hpre hpne
      by_cases hpW : pre = w
      · subst hpW
        have hnotS : M_can.evalFrom (π (dsaReach q)) pre ∉ S_can := hw.eval_eq.symm ▸ hmS
        rw [hM_evalFrom, hmem_S_iff] at hnotS
        cases hs : A.trackingDFA.evalFrom (.dsa q) pre with
        | dsa r => exact False.elim (hnotS ⟨r, hs⟩)
        | pref _ _ _ _ => exact DSA.TrackingState.isDSA_pref ..
        | copy _ => exact DSA.TrackingState.isDSA_copy ..
      · exact hsimple_inter_nonDSA hw pre hpre hpne hpW
    exact (DSA.trackingDFA_hasNoMovePrefix_of_stays_nonDSA hstay).1
  -- Helper: if `w` is a simple word in `(M_can, S_can)` from `π (dsaReach q)` to `π (dsaReach r)`,
  -- then there is a transition `t = ⟨q, u, r⟩ ∈ A.transitions` with `A.IsMove t w`.
  have hsimple_S_move : ∀ {q r : Q} {w : List α},
      IsSimpleWord M_can S_can (π (dsaReach q)) (π (dsaReach r)) w →
      ∃ u, A.IsMove ⟨q, u, r⟩ w := by
    intro q r w hw
    have heval_eq : A.trackingDFA.evalFrom (.dsa q) w = .dsa r := by
      have h := hw.eval_eq
      rw [hM_evalFrom] at h
      exact hno_equiv r _ h
    exact DSA.trackingDFA_exists_move_of_first_dsa hw.ne_nil heval_eq (hsimple_inter_nonDSA hw)
  -- Step 3a: Prove `IsSuffixTrackingSet M_can S_can`.
  have hst : IsSuffixTrackingSet M_can S_can := by
    refine ⟨⟨A.init, rfl⟩, ?_, ?_, ?_⟩
    · -- `M_can.accept ⊆ S_can`
      intro x hx
      refine Quotient.inductionOn x (fun s hs => ?_) hx
      have hsacc : s.1 ∈ A.trackingDFA.accept := hs
      obtain ⟨q, _, hsq⟩ := DSA.mem_trackingDFA_accept.1 hsacc
      exact (hmem_S_iff s).2 ⟨q, hsq⟩
    · -- `AllTransitionsSuffixCompatible M_can S_can`
      rw [allTransitionsSuffixCompatible_iff]
      intro m a
      rw [isSuffixCompatibleTrans_iff]
      by_cases hmS : m ∈ S_can
      · exact Or.inl hmS
      by_cases hmaS : M_can.step m a ∈ S_can
      · exact Or.inr (Or.inl hmaS)
      right; right
      intro p hpS σ hσ
      rw [mem_simpleWords] at hσ
      obtain ⟨q, rfl⟩ := hpS
      -- Lift `σ ++ [a]` to `A.trackingDFA` starting at `.dsa q`.
      have hno_σa : A.HasNoMovePrefix q (σ ++ [a]) := by
        have hstay : ∀ pre, pre <+: σ ++ [a] → pre ≠ [] →
            (A.trackingDFA.evalFrom (.dsa q) pre).isDSA = false := by
          intro pre hpre hpne
          by_cases hpre_all : pre = σ ++ [a]
          · subst hpre_all
            have hnotS : M_can.evalFrom (π (dsaReach q)) (σ ++ [a]) ∉ S_can := by
              rw [DFA.evalFrom_append_singleton, hσ.eval_eq]; exact hmaS
            rw [hM_evalFrom, hmem_S_iff] at hnotS
            cases hs : A.trackingDFA.evalFrom (.dsa q) (σ ++ [a]) with
            | dsa r => exact False.elim (hnotS ⟨r, hs⟩)
            | pref _ _ _ _ => exact DSA.TrackingState.isDSA_pref ..
            | copy _ => exact DSA.TrackingState.isDSA_copy ..
          · have hlt : pre.length ≤ σ.length := by
              have hle := hpre.length_le
              have hne_len : pre.length ≠ (σ ++ [a]).length := fun h =>
                hpre_all (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl _) h)
              simp only [List.length_append, List.length_singleton] at hle hne_len; omega
            have hpre_σ : pre <+: σ := isPrefix_of_isPrefix_of_length_le hpre ⟨[a], rfl⟩ hlt
            have hno_σ := hsimple_nonS_noMove hσ hmS
            have hno_pre : A.HasNoMovePrefix q pre :=
              DSA.hasNoMovePrefix_iff.2 fun x hx =>
                (DSA.hasNoMovePrefix_iff.1 hno_σ) x (hx.trans hpre_σ)
            exact (DSA.trackingDFA_evalFrom_of_hasNoMovePrefix hno_pre).2.1 hpne
        exact (DSA.trackingDFA_hasNoMovePrefix_of_stays_nonDSA hstay).1
      -- Let `s' := A.trackingDFA.evalFrom (.dsa q) (σ ++ [a])` (maps to `M_can.step m a`).
      set s' := A.trackingDFA.evalFrom (.dsa q) (σ ++ [a])
      obtain ⟨hs'_st, hs'_nd_fn, hs'_long⟩ := DSA.trackingDFA_evalFrom_of_hasNoMovePrefix hno_σa
      have hs'_nd : s'.isDSA = false := hs'_nd_fn (by simp)
      have hs'_π : π ⟨s', heval_reach (dsaReach q) (σ ++ [a])⟩ = M_can.step m a := by
        change π ⟨A.trackingDFA.evalFrom (dsaReach q).1 (σ ++ [a]),
          heval_reach (dsaReach q) (σ ++ [a])⟩ = M_can.step m a
        rw [← hM_evalFrom, DFA.evalFrom_append_singleton, hσ.eval_eq]
      -- Pick longest suffix `w` of `σ ++ [a]` in `simpleWordsFrom M_can S_can (π (dsaReach q))`.
      obtain ⟨w, hlong_w⟩ := exists_longestSuffix_of_nonempty
        (simpleWordsFrom M_can S_can (π (dsaReach q))) (σ ++ [a])
        ⟨[a], mem_simpleWordsFrom.2
          ⟨M_can.step (π (dsaReach q)) a, isSimpleWord_singleton M_can S_can _ a⟩,
          List.suffix_append σ [a]⟩
      have hw_mem : w ∈ simpleWordsFrom M_can S_can (π (dsaReach q)) ∧ w <:+ σ ++ [a] :=
        ⟨hlong_w.mem, hlong_w.isSuffix⟩
      -- Show `w` ends at `M_can.step m a`!
      obtain ⟨m_w, hm_w⟩ := mem_simpleWordsFrom.1 hw_mem.1
      have hno_w : A.HasNoMovePrefix q w := by
        rw [DSA.hasNoMovePrefix_iff]
        intro x hx l hl hlx
        obtain ⟨pre, hpre⟩ := hw_mem.2
        exact (DSA.hasNoMovePrefix_iff.1 hno_σa) (pre ++ x)
          (by rw [← hpre]; exact List.prefix_append_right_inj pre |>.2 hx)
          l hl (hlx.trans (List.suffix_append pre x))
      obtain ⟨htw_st, htw_nd_fn, htw_long⟩ := DSA.trackingDFA_evalFrom_of_hasNoMovePrefix hno_w
      have htw_nd : (A.trackingDFA.evalFrom (.dsa q) w).isDSA = false := htw_nd_fn hm_w.ne_nil
      have htw_word : (A.trackingDFA.evalFrom (.dsa q) w).word = s'.word := by
        by_cases hβnil : s'.word = []
        · have hle : (A.trackingDFA.evalFrom (.dsa q) w).word.length ≤ s'.word.length :=
            hs'_long.le_length _ htw_long.mem (htw_long.isSuffix.trans hw_mem.2)
          rw [hβnil, List.length_nil] at hle
          rw [hβnil]; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hle)
        · have hβ_simple : s'.word ∈ simpleWordsFrom M_can S_can (π (dsaReach q)) :=
            mem_simpleWordsFrom.2 ⟨_, hpref_simple q hs'_long.mem hβnil⟩
          have hβ_le_w : s'.word.length ≤ w.length :=
            hlong_w.le_length s'.word hβ_simple hs'_long.isSuffix
          have hβ_suf_w : s'.word <:+ w :=
            isSuffix_of_isSuffix_of_length_le hs'_long.isSuffix hw_mem.2 hβ_le_w
          exact htw_long.unique ⟨hs'_long.mem, hβ_suf_w, fun γ hγ hγw =>
            hs'_long.le_length γ hγ (hγw.trans hw_mem.2)⟩
      have htw_eq : A.trackingDFA.evalFrom (.dsa q) w = s' :=
        DSA.TrackingState.eq_of_isDSA_false htw_nd hs'_nd (htw_st.trans hs'_st.symm) htw_word
      have hmw_eq : m_w = M_can.step m a := by
        rw [← hm_w.eval_eq, hM_evalFrom, ← hs'_π]
        congr 1; exact Subtype.ext htw_eq
      exact ⟨w, mem_simpleWords.2 (hmw_eq ▸ hm_w), hlong_w⟩
    · -- `IsWellFormedSet M_can S_can`
      rw [isWellFormedSet_iff]
      intro p hpS p' hp'S m' hm'S w₁ hw₁ w₂ hw₂ h12
      rw [mem_simpleWords] at hw₁ hw₂
      obtain ⟨q, rfl⟩ := hpS
      obtain ⟨r, rfl⟩ := hp'S
      obtain ⟨u, hmv⟩ := hsimple_S_move hw₁
      have hno₂ := hsimple_nonS_noMove hw₂ hm'S
      exact (DSA.hasNoMovePrefix_iff.1 hno₂) w₂ (List.prefix_refl _) u hmv.longest.mem
        (hmv.longest.isSuffix.trans h12)
  -- Step 3b: Show `A` is isomorphic to `derivedDSA M_can S_can hst`.
  refine ⟨Q_can, inferInstance, M_can, S_can, hM_can, hM_accepts, ?_⟩
  rw [isDerivedFrom_iff]
  refine ⟨hst, ?_⟩
  let A_ind := inducedDSA M_can S_can hst.start_mem hst.accept_sub
  let A_der := derivedDSA M_can S_can hst
  let e : Q ≃ S_can := Equiv.ofBijective (fun q : Q => ⟨π (dsaReach q), ⟨q, rfl⟩⟩)
    ⟨fun p q h => hπ_dsa_inj (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  have htr_after_bs : ∀ t : Transition α S_can,
      t ∈ A_ind.removeAllUselessBiggerSuffix.transitions ↔
        ⟨e.symm t.src, t.label, e.symm t.dst⟩ ∈ A.transitions := by
    intro t
    have he_src : t.src = e (e.symm t.src) := (e.apply_symm_apply t.src).symm
    have he_dst : t.dst = e (e.symm t.dst) := (e.apply_symm_apply t.dst).symm
    set q := e.symm t.src
    set r := e.symm t.dst
    have ht_eq : t = ⟨e q, t.label, e r⟩ := Transition.ext he_src rfl he_dst
    rw [DSA.mem_removeAllUselessBiggerSuffix_transitions]
    constructor
    · rintro ⟨ht_ind, hnot_ubs⟩
      have hsw : IsSimpleWord M_can S_can (π (dsaReach q)) (π (dsaReach r)) t.label := by
        have := (mem_inducedDSA_transitions M_can S_can hst.start_mem hst.accept_sub).1 ht_ind
        rwa [he_src, he_dst] at this
      obtain ⟨u, hmv⟩ := hsimple_S_move hsw
      by_cases hlu : t.label = u
      · rw [hlu]; exact hmv.mem_transitions
      · -- Show `t` is a useless bigger-suffix transition of `⟨e q, u, e r⟩`, contradiction!
        exfalso
        refine hnot_ubs ((DSA.isUselessBiggerSuffixTrans_iff).2
          ⟨ht_ind, ⟨e q, u, e r⟩,
            (mem_inducedDSA_transitions M_can S_can hst.start_mem hst.accept_sub).2
              (hout_simple ⟨q, u, r⟩ hmv.mem_transitions),
            he_src.symm, he_dst.symm, fun h => hlu h.symm, hmv.longest.isSuffix, ?_⟩)
        intro s hs hssrc hus hst_lbl
        have hs_sw : IsSimpleWord M_can S_can (π (dsaReach q)) (π (dsaReach (e.symm s.dst)))
            s.label := by
          have := (mem_inducedDSA_transitions M_can S_can hst.start_mem hst.accept_sub).1 hs
          rw [hssrc, he_src, (e.apply_symm_apply s.dst).symm] at this; exact this
        obtain ⟨u', hmv'⟩ := hsimple_S_move hs_sw
        have h1 : u'.length ≤ u.length :=
          hmv.longest.le_length u' hmv'.longest.mem (hmv'.longest.isSuffix.trans hst_lbl)
        have h2 : u.length ≤ u'.length :=
          hmv'.longest.le_length u hmv.longest.mem hus
        have hu'u : u' = u :=
          eq_of_isSuffix_of_length_eq (hmv'.longest.isSuffix.trans hst_lbl) hmv.longest.isSuffix
            (Nat.le_antisymm h1 h2)
        have hdst_eq : e.symm s.dst = r :=
          A.deterministic ⟨q, u', e.symm s.dst⟩ hmv'.mem_transitions ⟨q, u, r⟩
            hmv.mem_transitions rfl hu'u
        rw [← e.apply_symm_apply s.dst, hdst_eq, ← he_dst]
    · intro htA
      have ht_ind : t ∈ A_ind.transitions := by
        rw [ht_eq]
        exact (mem_inducedDSA_transitions M_can S_can hst.start_mem hst.accept_sub).2
          (hout_simple ⟨q, t.label, r⟩ htA)
      refine ⟨ht_ind, fun hubs => ?_⟩
      obtain ⟨t_max, htmax_ind, htmax_src, htmax_dst, htmax_ne, htmax_suf, htmax_max⟩ :=
        (DSA.isUselessBiggerSuffixTrans_iff_longest_proper_suffix ht_ind).1 hubs
      have htmax_sw : IsSimpleWord M_can S_can (π (dsaReach q)) (π (dsaReach r)) t_max.label := by
        have := (mem_inducedDSA_transitions M_can S_can hst.start_mem hst.accept_sub).1 htmax_ind
        rw [htmax_src, htmax_dst, he_src, he_dst] at this; exact this
      obtain ⟨u₀, hmv₀⟩ := hsimple_S_move htmax_sw
      have hu₀_suf : u₀ <:+ t.label := hmv₀.longest.isSuffix.trans htmax_suf
      have hu₀_ne : u₀ ≠ t.label := fun heq => by
        have h1 : u₀.length ≤ t_max.label.length := hmv₀.longest.isSuffix.length_le
        have h2 : t_max.label.length < t.label.length :=
          Nat.lt_of_le_of_ne htmax_suf.length_le
            (fun h => htmax_ne (eq_of_isSuffix_of_length_eq htmax_suf (List.suffix_refl _) h))
        rw [heq] at h1; omega
      have hA_ubs : A.IsUselessBiggerSuffixTrans ⟨q, t.label, r⟩ := by
        refine (DSA.isUselessBiggerSuffixTrans_iff).2
          ⟨htA, ⟨q, u₀, r⟩, hmv₀.mem_transitions, rfl, rfl, hu₀_ne, hu₀_suf, ?_⟩
        intro s hs hssrc hu₀s hst_lbl
        by_cases hsl : s.label = t.label
        · exact A.deterministic s hs ⟨q, t.label, r⟩ htA hssrc hsl
        · have hs_q : (⟨q, s.label, s.dst⟩ : Transition α Q) ∈ A.transitions := by
            convert hs using 1; exact Transition.ext hssrc.symm rfl rfl
          let s' : Transition α S_can := ⟨t.src, s.label, e s.dst⟩
          have hs'_ind : s' ∈ A_ind.transitions := by
            rw [mem_inducedDSA_transitions]
            change IsSimpleWord M_can S_can t.src.1 (e s.dst).1 s.label
            rw [he_src]; exact hout_simple ⟨q, s.label, s.dst⟩ hs_q
          have hle_max : s.label.length ≤ t_max.label.length :=
            htmax_max s' hs'_ind rfl hsl hst_lbl
          have hs_suf_max : s.label <:+ t_max.label :=
            isSuffix_of_isSuffix_of_length_le hst_lbl htmax_suf hle_max
          have hle_u₀ : s.label.length ≤ u₀.length :=
            hmv₀.longest.le_length s.label (DSA.mem_out.2 ⟨s.dst, hs_q⟩) hs_suf_max
          have hs_eq_u₀ : s.label = u₀ :=
            (eq_of_isSuffix_of_length_eq hu₀s (List.suffix_refl _)
              (Nat.le_antisymm hu₀s.length_le hle_u₀)).symm
          exact A.deterministic s hs ⟨q, u₀, r⟩ hmv₀.mem_transitions hssrc hs_eq_u₀
      exact (DSA.hasNoUselessTransitions_iff.1 hmin.hasNoUselessTransitions).1
        ⟨q, t.label, r⟩ hA_ubs
  -- Since `A` has no useless transitions, `A_ind.removeAllUselessBiggerSuffix` has no useless
  -- transitions either, so `A_der = A_ind.removeAllUselessBiggerSuffix`.
  have hno_useless_bs : A_ind.removeAllUselessBiggerSuffix.HasNoUselessTransitions := by
    rw [DSA.hasNoUselessTransitions_iff]
    refine ⟨DSA.removeAllUselessBiggerSuffix_no_useless A_ind, fun t hsl => ?_⟩
    obtain ⟨ht_mem, hself, hna, hnosuf⟩ := DSA.isUselessSelfLoop_iff.1 hsl
    have htA : ⟨e.symm t.src, t.label, e.symm t.dst⟩ ∈ A.transitions := (htr_after_bs t).1 ht_mem
    have hnaA : e.symm t.src ∉ A.accept := by
      intro hacc; apply hna
      rw [DSA.removeAllUselessBiggerSuffix_accept, mem_inducedDSA_accept]
      have : t.src = e (e.symm t.src) := (e.apply_symm_apply t.src).symm
      rw [this]
      exact DSA.mem_trackingDFA_accept.2 ⟨e.symm t.src, hacc, rfl⟩
    have hslA : A.IsUselessSelfLoop ⟨e.symm t.src, t.label, e.symm t.dst⟩ := by
      refine (DSA.isUselessSelfLoop_iff).2 ⟨htA, congrArg e.symm hself, hnaA, ?_⟩
      intro v hv hvne s hsne hst' hsv
      obtain ⟨d, hd⟩ := DSA.mem_out.1 hv
      have hv_bs : v ∈ A_ind.removeAllUselessBiggerSuffix.out t.src :=
        DSA.mem_out.2 ⟨e d, (htr_after_bs ⟨t.src, v, e d⟩).2 (by simpa using hd)⟩
      exact hnosuf v hv_bs hvne s hsne hst' hsv
    exact (DSA.hasNoUselessTransitions_iff.1 hmin.hasNoUselessTransitions).2 _ hslA
  have hA_der_eq : derivedDSA M_can S_can hst = A_ind.removeAllUselessBiggerSuffix := by
    rw [derivedDSA_eq]
    exact DSA.removeAllUselessTransitions_eq_of_eq_after_biggerSuffix rfl hno_useless_bs
  refine ⟨⟨e, ?_, ?_, ?_⟩⟩
  · rw [hA_der_eq, DSA.removeAllUselessBiggerSuffix_init, inducedDSA_init]; rfl
  · intro q
    rw [hA_der_eq, DSA.removeAllUselessBiggerSuffix_accept, mem_inducedDSA_accept]
    change q ∈ A.accept ↔ DSA.TrackingState.dsa q ∈ A.trackingDFA.accept
    rw [DSA.mem_trackingDFA_accept]
    exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨r, hr, hqr⟩ => by injection hqr with h; exact h ▸ hr⟩
  · intro p l r
    rw [hA_der_eq, htr_after_bs]; simp

/-! ### Non-Vacuity Witness for the Repaired Section 6 Theorem -/

/-- The language `Σ⁺ a Σ*` over `Bool` (`false = a`, `true = b`): all words of length `≥ 2`
having `false` at some index `≥ 1` (containing `[false, false]` or `[true, false]`). -/
public def sigPlusASigStarLang : Language Bool :=
  { w | ∃ pre suf : List Bool, ∃ c : Bool, w = pre ++ [c, false] ++ suf }

/-- A concrete 2-state minimal sDSA of size `12` recognizing `Σ⁺ a Σ*` over `Bool`:
`q₀ --[false, false], [true, false]--> q₁`, `q₁ --[false], [true]--> q₁`.
Its tracking DFA has `4` reachable states, zero reachable copy states, and non-trivial
Myhill–Nerode minimization to `3` states. -/
public def sigPlusASigStarDSA : DSA Bool Bool where
  init := false
  accept := {true}
  transitions :=
    { ⟨false, [false, false], true⟩, ⟨false, [true, false], true⟩,
      ⟨true, [false], true⟩, ⟨true, [true], true⟩ }
  nonempty_label := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl <;> rfl

private theorem sigPlusASigStarDSA_totalSize : sigPlusASigStarDSA.totalSize = 12 := by
  rw [DSA.totalSize_eq]; dsimp only [sigPlusASigStarDSA]
  have h1 : (⟨false, [false, false], true⟩ : Transition Bool Bool) ≠ ⟨false, [true, false], true⟩ :=
    fun h => by cases congrArg Transition.label h
  have h2 : (⟨false, [false, false], true⟩ : Transition Bool Bool) ≠ ⟨true, [false], true⟩ :=
    fun h => by cases congrArg Transition.src h
  have h3 : (⟨false, [false, false], true⟩ : Transition Bool Bool) ≠ ⟨true, [true], true⟩ :=
    fun h => by cases congrArg Transition.src h
  have h4 : (⟨false, [true, false], true⟩ : Transition Bool Bool) ≠ ⟨true, [false], true⟩ :=
    fun h => by cases congrArg Transition.src h
  have h5 : (⟨false, [true, false], true⟩ : Transition Bool Bool) ≠ ⟨true, [true], true⟩ :=
    fun h => by cases congrArg Transition.src h
  have h6 : (⟨true, [false], true⟩ : Transition Bool Bool) ≠ ⟨true, [true], true⟩ :=
    fun h => by cases congrArg Transition.label h
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_insert_of_notMem (by simp [h4, h5]), Finset.card_pair h6,
    Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_pair h6]
  decide

private theorem sigPlusASigStarDSA_out_false (l : List Bool) :
    l ∈ sigPlusASigStarDSA.out false ↔ l = [false, false] ∨ l = [true, false] := by
  rw [DSA.mem_out]
  simp only [sigPlusASigStarDSA, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq]
  constructor
  · rintro ⟨_, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
    · cases h
  · rintro (rfl | rfl)
    · exact ⟨true, Or.inl ⟨trivial, rfl, rfl⟩⟩
    · exact ⟨true, Or.inr (Or.inl ⟨trivial, rfl, rfl⟩)⟩

private theorem sigPlusASigStarDSA_out_true (l : List Bool) :
    l ∈ sigPlusASigStarDSA.out true ↔ l = [false] ∨ l = [true] := by
  rw [DSA.mem_out]
  simp only [sigPlusASigStarDSA, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩
    · cases h
    · cases h
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨true, Or.inr (Or.inr (Or.inl ⟨trivial, rfl, rfl⟩))⟩
    · exact ⟨true, Or.inr (Or.inr (Or.inr ⟨trivial, rfl, rfl⟩))⟩

private theorem sigPlusASigStarDSA_isStrong : sigPlusASigStarDSA.IsStronglyDeterministic := by
  rw [DSA.isStronglyDeterministic_iff]
  intro q u hu v hv huv u' hu' hu'p v' hv' hv'p hv'ne hsuf
  have htwo : ∀ c₁ c₂ : Bool, c₁ ≠ c₂ → u = [c₁, false] → v = [c₂, false] → False := by
    intro c₁ c₂ hc h1 h2; subst h1; subst h2
    have hv'_len : v'.length = 1 := by
      have := List.length_pos_iff.2 hv'
      have : v'.length < 2 := Nat.lt_of_le_of_ne hv'p.length_le
        (fun h => hv'ne (eq_of_isPrefix_of_length_eq hv'p (List.prefix_refl _) h))
      omega
    have hv'_eq : v' = [c₂] :=
      eq_of_isPrefix_of_length_eq hv'p (⟨[false], rfl⟩ : [c₂] <+: [c₂, false]) hv'_len
    have hu'_len : u'.length = 1 := by
      have := List.length_pos_iff.2 hu'; have := hsuf.length_le; omega
    have hu'_eq : u' = [c₁] :=
      eq_of_isPrefix_of_length_eq hu'p (⟨[false], rfl⟩ : [c₁] <+: [c₁, false]) hu'_len
    rw [hu'_eq, hv'_eq] at hsuf; obtain ⟨p, hp⟩ := hsuf
    have hrev : c₁ :: p.reverse = [c₂] := by
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append] using congrArg List.reverse hp
    injection hrev with h; exact hc h
  cases q
  · rcases (sigPlusASigStarDSA_out_false u).1 hu with rfl | rfl <;>
      rcases (sigPlusASigStarDSA_out_false v).1 hv with rfl | rfl
    · exact huv rfl
    · exact htwo false true (by decide) rfl rfl
    · exact htwo true false (by decide) rfl rfl
    · exact huv rfl
  · rcases (sigPlusASigStarDSA_out_true v).1 hv with rfl | rfl <;>
    · have hlt : v'.length < 1 := Nat.lt_of_le_of_ne hv'p.length_le
        (fun h => hv'ne (eq_of_isPrefix_of_length_eq hv'p (List.prefix_refl _) h))
      have hpos : 0 < v'.length := List.length_pos_iff.2 hv'; omega

private theorem sigPlusASigStarDSA_acceptsFrom_true (w : List Bool) :
    w ∈ sigPlusASigStarDSA.AcceptsFrom true := by
  induction w with
  | nil => rw [DSA.mem_acceptsFrom_nil]; rfl
  | cons a ws ih =>
    let t : Transition Bool Bool := ⟨true, [a], true⟩
    have ht : t ∈ sigPlusASigStarDSA.transitions := by cases a <;> simp [t, sigPlusASigStarDSA]
    have hm : sigPlusASigStarDSA.IsMove t [a] := by
      refine ⟨ht, ⟨DSA.mem_out.2 ⟨true, ht⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩, ?_⟩
      intro u hu hne l hl hlu
      have hlt : u.length < 1 := Nat.lt_of_le_of_ne hu.length_le
        (fun h => hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) h))
      have hpos : 0 < l.length := List.length_pos_iff.2 (sigPlusASigStarDSA.ne_nil_of_mem_out hl)
      have := hlu.length_le; omega
    rw [show a :: ws = [a] ++ ws from rfl, DSA.mem_acceptsFrom_of_isMove (t := t) rfl hm]
    exact ih

private theorem sigPlusASigStarDSA_language :
    sigPlusASigStarDSA.language = sigPlusASigStarLang := by
  ext w
  rw [DSA.language_eq_acceptsFrom_init]
  change w ∈ sigPlusASigStarDSA.AcceptsFrom false ↔ w ∈ sigPlusASigStarLang
  constructor
  · intro hw
    by_cases hno : sigPlusASigStarDSA.HasNoMovePrefix false w
    · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hw; cases hw.2
    · rw [DSA.hasNoMovePrefix_iff_no_move] at hno; push Not at hno
      obtain ⟨w₁, ⟨w₂, rfl⟩, t, hsrc, hm⟩ := hno
      rcases (sigPlusASigStarDSA_out_false _).1 (hsrc ▸ hm.longest.mem) with h | h
      · obtain ⟨pre, hpre⟩ := h ▸ hm.longest.isSuffix; exact ⟨pre, w₂, false, by rw [← hpre]⟩
      · obtain ⟨pre, hpre⟩ := h ▸ hm.longest.isSuffix; exact ⟨pre, w₂, true, by rw [← hpre]⟩
  · rintro ⟨pre, suf, c, rfl⟩
    have hnotno : ¬ sigPlusASigStarDSA.HasNoMovePrefix false (pre ++ [c, false] ++ suf) :=
      fun hno => (DSA.hasNoMovePrefix_iff.1 hno) (pre ++ [c, false]) ⟨suf, rfl⟩ [c, false]
        ((sigPlusASigStarDSA_out_false _).2 (by cases c <;> simp))
        (List.suffix_append pre [c, false])
    rw [DSA.hasNoMovePrefix_iff_no_move] at hnotno; push Not at hnotno
    obtain ⟨w₁, ⟨w₂, hw₁₂⟩, t, hsrc, hm⟩ := hnotno
    have hdst : t.dst = true := by
      have := hm.mem_transitions
      simp only [sigPlusASigStarDSA, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [← hw₁₂, DSA.mem_acceptsFrom_of_isMove hsrc hm, hdst]
    exact sigPlusASigStarDSA_acceptsFrom_true w₂

private theorem isMove_singleton_of_label {α Q : Type*} {B : DSA α Q} {t : Transition α Q}
    {a : α} (ht : t ∈ B.transitions) (hlbl : t.label = [a]) : B.IsMove t [a] := by
  refine ⟨ht, ⟨DSA.mem_out.2 ⟨t.dst, ht⟩, hlbl ▸ List.suffix_refl _,
    fun _ _ hl => by rw [hlbl]; exact hl.length_le⟩, ?_⟩
  intro u hu hne l hl hlu
  have hlt : u.length < 1 := Nat.lt_of_le_of_ne hu.length_le
    (fun h => hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) h))
  have hpos : 0 < l.length := List.length_pos_iff.2 (B.ne_nil_of_mem_out hl)
  have := hlu.length_le; omega

private theorem sigPlusASigStarDSA_isMinimal : sigPlusASigStarDSA.IsMinimal := by
  classical
  rw [DSA.isMinimal_iff]
  intro Q' _ B hB
  rw [sigPlusASigStarDSA_totalSize]; rw [sigPlusASigStarDSA_language] at hB
  have hnil : ([] : List Bool) ∉ sigPlusASigStarLang := by
    rintro ⟨pre, suf, c, h⟩; have := congrArg List.length h; simp at this
  have hlen1 : ∀ a : Bool, ([a] : List Bool) ∉ sigPlusASigStarLang := by
    rintro a ⟨pre, suf, c, h⟩; have := congrArg List.length h; simp at this; omega
  have hinit_na : B.init ∉ B.accept := fun h =>
    hnil (hB ▸ (DSA.language_eq_acceptsFrom_init B ▸ DSA.mem_acceptsFrom_nil.2 h))
  have hmove_2 : ∀ c : Bool, ∃ (w₁ w₂ : List Bool) (t : Transition Bool Q'),
      w₁ ++ w₂ = [c, false] ∧ t.src = B.init ∧ B.IsMove t w₁ := by
    intro c
    have hmem : ([c, false] : List Bool) ∈ B.AcceptsFrom B.init := by
      rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [], c, rfl⟩
    have hno : ¬ B.HasNoMovePrefix B.init [c, false] := fun h => by
      rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix h] at hmem; exact hinit_na hmem.2
    rw [DSA.hasNoMovePrefix_iff_no_move] at hno; push Not at hno
    obtain ⟨w₁, ⟨w₂, h12⟩, t, hsrc, hm⟩ := hno
    exact ⟨w₁, w₂, t, h12, hsrc, hm⟩
  have hstep1 : ∀ (q : Q') (b : Bool), ([b] : List Bool) ∈ B.AcceptsFrom q →
      ∃ t : Transition Bool Q', t ∈ B.transitions ∧ t.src = q ∧ t.label = [b] := by
    intro q b hb
    have hno : ¬ B.HasNoMovePrefix q [b] := fun h => by
      rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix h] at hb; cases hb.1
    rw [DSA.hasNoMovePrefix_iff_no_move] at hno; push Not at hno
    obtain ⟨w₁, ⟨w₂, h12⟩, t, hsrc, hm⟩ := hno
    have hw₁ : w₁ = [b] := by
      have hpos := List.length_pos_iff.2 hm.ne_nil
      have hlen := congrArg List.length h12; simp at hlen
      exact eq_of_isPrefix_of_length_eq ⟨w₂, h12⟩ (List.prefix_refl [b])
        (by simp only [List.length_singleton]; omega)
    have hsuf := hw₁ ▸ hm.longest.isSuffix
    have hpos := List.length_pos_iff.2 (B.nonempty_label t hm.mem_transitions)
    have hle := hsuf.length_le
    exact ⟨t, hm.mem_transitions, hsrc,
      eq_of_isSuffix_of_length_eq hsuf (List.suffix_refl [b])
        (by simp only [List.length_singleton] at hle ⊢; omega)⟩
  -- `[false, false]` reaches an accepting state `q_acc ≠ B.init` accepting `[false]` and `[true]`.
  have hmem_ff : ([false, false] : List Bool) ∈ B.AcceptsFrom B.init := by
    rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [], false, rfl⟩
  obtain ⟨q_acc, hq_acc, hrun_acc⟩ := DSA.mem_acceptsFrom_iff.1 hmem_ff
  have hq_ne_init : q_acc ≠ B.init := fun h => hinit_na (h ▸ hq_acc)
  have hqf : ([false] : List Bool) ∈ B.AcceptsFrom q_acc :=
    (DSA.mem_acceptsFrom_of_runFrom_nil hrun_acc [false]).1
      (by rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [false], false, rfl⟩)
  have hqt : ([true] : List Bool) ∈ B.AcceptsFrom q_acc :=
    (DSA.mem_acceptsFrom_of_runFrom_nil hrun_acc [true]).1
      (by rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [true], false, rfl⟩)
  obtain ⟨tf, htf, hsf, hlf⟩ := hstep1 q_acc false hqf
  obtain ⟨tt, htt, hst, hlt⟩ := hstep1 q_acc true hqt
  obtain ⟨w₁, w₂, t₁, h12, hsrc₁, hm₁⟩ := hmove_2 false
  obtain ⟨u₁, u₂, t₂, hu12, hsrc₂, hm₂⟩ := hmove_2 true
  -- `t₁ ≠ t₂`: if equal, `t₁.label = [false]`, forcing `t₁.dst ∈ B.accept` (from `[true, false]`)
  -- and `t₁.dst ∉ B.accept` (from `[false]`).
  have ht12_ne : t₁ ≠ t₂ := by
    intro heq; subst heq
    have h1 : t₁.label <:+ [false, false] := by
      rcases (show w₁ = [false] ∨ w₁ = [false, false] by
        have hpos := List.length_pos_iff.2 hm₁.ne_nil
        have hlen := congrArg List.length h12; simp at hlen
        by_cases hw : w₁.length = 1
        · exact Or.inl (eq_of_isPrefix_of_length_eq ⟨w₂, h12⟩ (⟨[false], rfl⟩ : [false] <+: _) hw)
        · exact Or.inr (eq_of_isPrefix_of_length_eq ⟨w₂, h12⟩ (List.prefix_refl _)
            (by simp only [List.length_cons, List.length_nil]; omega)))
        with rfl | rfl
      · exact hm₁.longest.isSuffix.trans ⟨[false], rfl⟩
      · exact hm₁.longest.isSuffix
    have h2 : t₁.label <:+ [true, false] ∧ u₁ = [true, false] ∧ u₂ = [] := by
      have hpos := List.length_pos_iff.2 hm₂.ne_nil
      have hlen := congrArg List.length hu12; simp at hlen
      by_cases hu : u₁.length = 1
      · exfalso
        have hu1 : u₁ = [true] :=
          eq_of_isPrefix_of_length_eq ⟨u₂, hu12⟩ (⟨[false], rfl⟩ : [true] <+: _) hu
        have hle := (hu1 ▸ hm₂.longest.isSuffix).length_le
        have htpos := List.length_pos_iff.2 (B.nonempty_label t₁ hm₁.mem_transitions)
        have htl : t₁.label = [true] := eq_of_isSuffix_of_length_eq (hu1 ▸ hm₂.longest.isSuffix)
          (List.suffix_refl _) (by simp only [List.length_singleton] at hle ⊢; omega)
        rw [htl] at h1; obtain ⟨p, hp⟩ := h1; have := congrArg List.reverse hp; simp at this
      · have hu1 : u₁ = [true, false] :=
          eq_of_isPrefix_of_length_eq ⟨u₂, hu12⟩ (List.prefix_refl _)
            (by simp only [List.length_cons, List.length_nil]; omega)
        have hu2 : u₂ = [] := by
          subst hu1; exact List.append_cancel_left (hu12.trans (List.append_nil _).symm)
        exact ⟨hu1 ▸ hm₂.longest.isSuffix, hu1, hu2⟩
    have hlbl_f : t₁.label = [false] := by
      rcases hl : t₁.label with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact False.elim (B.nonempty_label t₁ hm₁.mem_transitions hl)
      · rw [hl] at h1; obtain ⟨p, hp⟩ := h1
        have hrev : x :: p.reverse = [false, false] := by
          simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append] using congrArg List.reverse hp
        injection hrev with hx; rw [hx]
      · rw [hl] at h1; obtain ⟨p₁, hp₁⟩ := h1
        have h21 := h2.1; rw [hl] at h21; obtain ⟨p₂, hp₂⟩ := h21
        have hlen1 := congrArg List.length hp₁; have hlen2 := congrArg List.length hp₂
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 hlen2
        have hp10 : p₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hp20 : p₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp10; subst hp20
        rw [List.nil_append] at hp₁ hp₂
        rw [hp₁] at hp₂; cases hp₂
    have hacc_dst : t₁.dst ∈ B.accept := by
      have htf_mem : ([true, false] : List Bool) ∈ B.AcceptsFrom B.init := by
        rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [], true, rfl⟩
      rw [← hu12, h2.2.2, DSA.mem_acceptsFrom_of_isMove hsrc₂ hm₂, DSA.mem_acceptsFrom_nil]
        at htf_mem
      exact htf_mem
    have hf_mem : ([false] : List Bool) ∈ B.AcceptsFrom B.init := by
      rw [show ([false] : List Bool) = [false] ++ [] from rfl,
        DSA.mem_acceptsFrom_of_isMove hsrc₁ (isMove_singleton_of_label hm₁.mem_transitions hlbl_f),
        DSA.mem_acceptsFrom_nil]
      exact hacc_dst
    rw [← DSA.language_eq_acceptsFrom_init, hB] at hf_mem
    exact hlen1 false hf_mem
  have ht1_ne_tf : t₁ ≠ tf := fun h =>
    hq_ne_init (hsf.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
  have ht1_ne_tt : t₁ ≠ tt := fun h =>
    hq_ne_init (hst.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
  have ht2_ne_tf : t₂ ≠ tf := fun h =>
    hq_ne_init (hsf.symm.trans ((congrArg Transition.src h).symm.trans hsrc₂))
  have ht2_ne_tt : t₂ ≠ tt := fun h =>
    hq_ne_init (hst.symm.trans ((congrArg Transition.src h).symm.trans hsrc₂))
  have htf_ne_tt : tf ≠ tt := fun h => by
    have := congrArg Transition.label h; rw [hlf, hlt] at this; cases this
  let T4 : Finset (Transition Bool Q') := {t₁, t₂, tf, tt}
  have hT4_sub : T4 ⊆ B.transitions := by
    intro t ht; simp only [T4, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hm₁.mem_transitions
    · exact hm₂.mem_transitions
    · exact htf
    · exact htt
  have hT4_card : T4.card = 4 := by
    simp [T4, ht12_ne, ht1_ne_tf, ht1_ne_tt, ht2_ne_tf, ht2_ne_tt, htf_ne_tt]
  have hcardQ_ge2 : 2 ≤ Fintype.card Q' := by
    let U : Finset Q' := {B.init, q_acc}
    have := Finset.card_le_univ U; rw [Finset.card_pair hq_ne_init.symm] at this; exact this
  by_cases hboth2 : 2 ≤ t₁.label.length ∧ 2 ≤ t₂.label.length
  · have hsum4 : 6 ≤ ∑ t ∈ T4, t.label.length := by
      rw [Finset.sum_insert (by simp [ht12_ne, ht1_ne_tf, ht1_ne_tt]),
        Finset.sum_insert (by simp [ht2_ne_tf, ht2_ne_tt]),
        Finset.sum_pair htf_ne_tt, hlf, hlt]
      simp only [List.length_singleton]; omega
    have hcardT := hT4_card ▸ Finset.card_le_card hT4_sub
    have hsumT := le_trans hsum4 (Finset.sum_le_sum_of_subset
      (f := fun t : Transition Bool Q' => t.label.length) hT4_sub)
    rw [DSA.totalSize_eq]; omega
  · have hlen_one_case : ∀ {c : Bool} {w₁' w₂' : List Bool} {t' : Transition Bool Q'},
        w₁' ++ w₂' = [c, false] → t'.src = B.init → B.IsMove t' w₁' → t'.label.length = 1 →
        ∃ (q_mid : Q') (t_mid : Transition Bool Q'),
          q_mid ≠ B.init ∧ q_mid ≠ q_acc ∧ t_mid ∈ B.transitions ∧ t_mid.src = q_mid := by
      intro c w₁' w₂' t' h12' hsrc' hm' hlen1'
      have hpos := List.length_pos_iff.2 hm'.ne_nil
      have hlen := congrArg List.length h12'; simp at hlen
      have hw₁'_eq : w₁' = [c] ∧ w₂' = [false] := by
        by_cases hw : w₁'.length = 1
        · have hw1 : w₁' = [c] :=
            eq_of_isPrefix_of_length_eq ⟨w₂', h12'⟩ (⟨[false], rfl⟩ : [c] <+: _) hw
          exact ⟨hw1, by subst hw1; exact List.append_cancel_left h12'⟩
        · exfalso
          have hw1 : w₁' = [c, false] :=
            eq_of_isPrefix_of_length_eq ⟨w₂', h12'⟩ (List.prefix_refl _)
              (by simp only [List.length_cons, List.length_nil]; omega)
          have hw2 : w₂' = [] := by
            subst hw1; exact List.append_cancel_left (h12'.trans (List.append_nil _).symm)
          have ht'_suf : t'.label <:+ [c, false] := hw1 ▸ hm'.longest.isSuffix
          have ht'_lbl : t'.label = [false] :=
            eq_of_isSuffix_of_length_eq ht'_suf (⟨[c], rfl⟩ : [false] <:+ [c, false])
              (by simp [hlen1'])
          have hacc_dst : t'.dst ∈ B.accept := by
            have hmem : ([c, false] : List Bool) ∈ B.AcceptsFrom B.init := by
              rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [], c, rfl⟩
            rw [← h12', hw2, DSA.mem_acceptsFrom_of_isMove hsrc' hm', DSA.mem_acceptsFrom_nil]
              at hmem
            exact hmem
          have hf_mem : ([false] : List Bool) ∈ B.AcceptsFrom B.init := by
            rw [show ([false] : List Bool) = [false] ++ [] from rfl,
              DSA.mem_acceptsFrom_of_isMove hsrc'
                (isMove_singleton_of_label hm'.mem_transitions ht'_lbl),
              DSA.mem_acceptsFrom_nil]
            exact hacc_dst
          rw [← DSA.language_eq_acceptsFrom_init, hB] at hf_mem
          exact hlen1 false hf_mem
      have hcf_mem : ([c, false] : List Bool) ∈ B.AcceptsFrom B.init := by
        rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[], [], c, rfl⟩
      rw [← h12', hw₁'_eq.2, DSA.mem_acceptsFrom_of_isMove hsrc' hm'] at hcf_mem
      have hna_mid : t'.dst ∉ B.accept := fun hacc => by
        have hc_mem : ([c] : List Bool) ∈ B.AcceptsFrom B.init := by
          rw [← hw₁'_eq.1, show w₁' = w₁' ++ [] from (List.append_nil _).symm,
            DSA.mem_acceptsFrom_of_isMove hsrc' hm', DSA.mem_acceptsFrom_nil]
          exact hacc
        rw [← DSA.language_eq_acceptsFrom_init, hB] at hc_mem
        exact hlen1 c hc_mem
      have hne_init : t'.dst ≠ B.init := fun heq => by
        rw [heq, ← DSA.language_eq_acceptsFrom_init, hB] at hcf_mem
        exact hlen1 false hcf_mem
      obtain ⟨t_mid, htmid, hsrc_mid, _⟩ := hstep1 t'.dst false hcf_mem
      exact ⟨t'.dst, t_mid, hne_init, fun h => hna_mid (h ▸ hq_acc), htmid, hsrc_mid⟩
    have hpos1 := List.length_pos_iff.2 (B.nonempty_label t₁ hm₁.mem_transitions)
    have hpos2 := List.length_pos_iff.2 (B.nonempty_label t₂ hm₂.mem_transitions)
    obtain ⟨q_mid, t_mid, hmid_init, hmid_acc, htmid_mem, htmid_src⟩ :=
      if h1 : 2 ≤ t₁.label.length then hlen_one_case hu12 hsrc₂ hm₂ (by omega)
      else hlen_one_case h12 hsrc₁ hm₁ (by omega)
    have hcardQ_ge3 : 3 ≤ Fintype.card Q' := by
      let U : Finset Q' := {B.init, q_acc, q_mid}
      have hU : U.card = 3 := by simp [U, hq_ne_init.symm, hmid_init.symm, hmid_acc.symm]
      exact hU ▸ Finset.card_le_univ U
    have htmid_not_T4 : t_mid ∉ T4 := by
      intro hmem; simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hmid_init (htmid_src.symm.trans hsrc₁)
      · exact hmid_init (htmid_src.symm.trans hsrc₂)
      · exact hmid_acc (htmid_src.symm.trans hsf)
      · exact hmid_acc (htmid_src.symm.trans hst)
    have hcardT : 5 ≤ B.transitions.card := by
      have := Finset.card_le_card (Finset.insert_subset htmid_mem hT4_sub)
      rwa [Finset.card_insert_of_notMem htmid_not_T4, hT4_card] at this
    have hsumT : 5 ≤ ∑ t ∈ B.transitions, t.label.length := by
      calc 5 ≤ B.transitions.card := hcardT
        _ = ∑ _t ∈ B.transitions, 1 := by simp
        _ ≤ ∑ t ∈ B.transitions, t.label.length :=
            Finset.sum_le_sum fun t ht => List.length_pos_iff.2 (B.nonempty_label t ht)
    rw [DSA.totalSize_eq]; omega

/-- **Non-vacuity witness** for `minimal_strong_dsa_derivable_from_canonical_dfa_of_no_copy_equiv`:
`sigPlusASigStarDSA` is a genuine 2-state minimal sDSA (size `12`) over `Bool` recognizing
`Σ⁺ a Σ*` with **zero reachable copy states** (so the no-copy-equivalence hypothesis holds) and
non-trivial tracking-DFA minimization (two distinct reachable prefix states with identical residual
languages). -/
public theorem strongDSARepaired_nonvacuity_witness :
    sigPlusASigStarDSA.IsMinimalStrong ∧
    (∀ q : Bool, ¬ ∃ w, sigPlusASigStarDSA.trackingDFA.eval w = .copy q) ∧
    (∃ (h₁ : [false] ∈ sigPlusASigStarDSA.outProperPrefixes false)
       (h₂ : [true] ∈ sigPlusASigStarDSA.outProperPrefixes false),
      (∃ w, sigPlusASigStarDSA.trackingDFA.eval w = .pref false [false] h₁ (by decide)) ∧
      (∃ w, sigPlusASigStarDSA.trackingDFA.eval w = .pref false [true] h₂ (by decide)) ∧
      sigPlusASigStarDSA.trackingDFA.acceptsFrom (.pref false [false] h₁ (by decide)) =
        sigPlusASigStarDSA.trackingDFA.acceptsFrom (.pref false [true] h₂ (by decide))) := by
  have hmin : sigPlusASigStarDSA.IsMinimalStrong :=
    DSA.IsMinimalStrong.of_isMinimal sigPlusASigStarDSA_isStrong sigPlusASigStarDSA_isMinimal
  have hwf := hmin.isWellFormed
  have hpf : ([false] : List Bool) ∈ sigPlusASigStarDSA.outProperPrefixes false :=
    DSA.mem_outProperPrefixes_iff.2 (Or.inr ⟨[false, false],
      (sigPlusASigStarDSA_out_false _).2 (Or.inl rfl), ⟨[false], rfl⟩, by decide⟩)
  have hpt : ([true] : List Bool) ∈ sigPlusASigStarDSA.outProperPrefixes false :=
    DSA.mem_outProperPrefixes_iff.2 (Or.inr ⟨[true, false],
      (sigPlusASigStarDSA_out_false _).2 (Or.inr rfl), ⟨[false], rfl⟩, by decide⟩)
  have hnever_copy : ∀ (s : DSA.TrackingState sigPlusASigStarDSA) (a q : Bool),
      sigPlusASigStarDSA.trackingDFA.step s a ≠ .copy q := by
    intro s a q hstep
    cases hst : s.state
    · have ha_pp : [a] ∈ sigPlusASigStarDSA.outProperPrefixes false := by cases a <;> assumption
      by_cases hex : ∃ u ∈ sigPlusASigStarDSA.out s.state, u <:+ s.word ++ [a]
      · obtain ⟨u₀, hu₀⟩ := exists_longestSuffix_of_nonempty (sigPlusASigStarDSA.out s.state)
          (s.word ++ [a]) hex
        obtain ⟨d, hd⟩ := DSA.mem_out.1 hu₀.mem
        rw [DSA.trackingDFA_step_of_mem_out (s := s) (a := a) hu₀ hd] at hstep; cases hstep
      · push Not at hex
        obtain ⟨γ₀, hγ₀⟩ := exists_longestSuffix_of_nonempty
          (sigPlusASigStarDSA.outProperPrefixes s.state) (s.word ++ [a])
          ⟨[], sigPlusASigStarDSA.nil_mem_outProperPrefixes s.state, List.nil_suffix⟩
        have hne : γ₀ ≠ [] := fun hnil => by
          have := hγ₀.le_length [a] (hst.symm ▸ ha_pp) (List.suffix_append s.word [a])
          rw [hnil] at this; simp at this
        rw [DSA.trackingDFA_step_of_no_out_ne_nil (s := s) (a := a) hex hγ₀ hne] at hstep
        cases hstep
    · have ht : (⟨true, [a], true⟩ : Transition Bool Bool) ∈ sigPlusASigStarDSA.transitions := by
        cases a <;> simp [sigPlusASigStarDSA]
      have hlong : IsLongestSuffixIn (sigPlusASigStarDSA.out s.state) [a] (s.word ++ [a]) := by
        rw [hst]
        refine ⟨DSA.mem_out.2 ⟨true, ht⟩, List.suffix_append s.word [a], fun l hl _ => ?_⟩
        rcases (sigPlusASigStarDSA_out_true l).1 hl with rfl | rfl <;> exact le_refl 1
      rw [DSA.trackingDFA_step_of_mem_out (s := s) (a := a) hlong (hst.symm ▸ ht)] at hstep
      cases hstep
  have hno_copy : ∀ q : Bool, ¬ ∃ w, sigPlusASigStarDSA.trackingDFA.eval w = .copy q := by
    rintro q ⟨w, hw⟩
    cases w using List.reverseRecOn with
    | nil => rw [DFA.eval_nil, DSA.trackingDFA_start] at hw; cases hw
    | append_singleton w' a =>
      rw [dfa_eval_append] at hw
      exact hnever_copy (sigPlusASigStarDSA.trackingDFA.eval w') a q hw
  refine ⟨hmin, hno_copy, hpf, hpt, ?_, ?_, ?_⟩
  · refine ⟨[false], ?_⟩
    change sigPlusASigStarDSA.trackingDFA.evalFrom sigPlusASigStarDSA.trackingDFA.start [false] = _
    rw [DSA.trackingDFA_start]
    exact DSA.trackingDFA_evalFrom_outProperPrefix hwf hpf (by decide)
  · refine ⟨[true], ?_⟩
    change sigPlusASigStarDSA.trackingDFA.evalFrom sigPlusASigStarDSA.trackingDFA.start [true] = _
    rw [DSA.trackingDFA_start]
    exact DSA.trackingDFA_evalFrom_outProperPrefix hwf hpt (by decide)
  · ext w
    have hinit : sigPlusASigStarDSA.init = false := rfl
    have h1 : w ∈ sigPlusASigStarDSA.trackingDFA.acceptsFrom (.pref false [false] hpf (by decide)) ↔
        false :: w ∈ sigPlusASigStarDSA.language := by
      rw [← DSA.trackingDFA_accepts, DFA.mem_accepts, DFA.eval, DSA.trackingDFA_start, hinit,
        show false :: w = [false] ++ w from rfl, DFA.evalFrom_of_append,
        DSA.trackingDFA_evalFrom_outProperPrefix hwf hpf (by decide), ← DFA.mem_acceptsFrom]
    have h2 : w ∈ sigPlusASigStarDSA.trackingDFA.acceptsFrom (.pref false [true] hpt (by decide)) ↔
        true :: w ∈ sigPlusASigStarDSA.language := by
      rw [← DSA.trackingDFA_accepts, DFA.mem_accepts, DFA.eval, DSA.trackingDFA_start, hinit,
        show true :: w = [true] ++ w from rfl, DFA.evalFrom_of_append,
        DSA.trackingDFA_evalFrom_outProperPrefix hwf hpt (by decide), ← DFA.mem_acceptsFrom]
    rw [h1, h2, sigPlusASigStarDSA_language]
    have hiff : ∀ b : Bool, (b :: w) ∈ sigPlusASigStarLang ↔ false ∈ w := by
      intro b; constructor
      · rintro ⟨pre, suf, c, h⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          rw [h.2]; exact List.mem_cons_self
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at h
          rw [h.2]; simp
      · intro hmem
        obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hmem
        cases pre using List.reverseRecOn with
        | nil => exact ⟨[], suf, b, rfl⟩
        | append_singleton p c => exact ⟨b :: p, suf, c, by simp [List.append_assoc]⟩
    rw [hiff false, hiff true]

end Papers.arxiv_2505_09353
