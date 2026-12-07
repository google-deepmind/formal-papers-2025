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

public import Papers.arxiv_2505_09353.Minimality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Quotient

/-!
# Strongly Deterministic Suffix-Reading Automata (Section 6)

This module formalizes Section 6 of Keerthan, Srivathsan, Venkatesh, and Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- **Definition `def:str-suff-reading-aut`** (`DSA.IsStronglyDeterministic`,
  `DSA.IsMinimalStrong`): strongly deterministic DSAs (sDSAs), using distinct outgoing labels
  `u ≠ v` as required by the paper's examples (`A₂`, `A₃`, `A₄`, Figures `fig:if-else-no-nest`
  and `fig:automotive-eg`). We also record `isStronglyDeterministicLiteral_iff_length_one` showing
  that omitting `u ≠ v` collapses the class to length-1 labels.
- **Lemma `lem:minimal-dsa-no-equivalent-states`**: proved for both minimal DSAs
  (`minimal_dsa_no_equivalent_states`) and minimal sDSAs
  (`minimal_strong_dsa_no_equivalent_states`).
- **Lemma `lem:sdsa-equivalent-states`**:
  - The prefix-state clause holds unconditionally (`minimal_strong_dsa_no_dsa_equiv_pref`): in the
    tracking DFA of a minimal sDSA, no DSA state `.dsa p` is equivalent to any proper-prefix state
    `.pref q β`.
  - The full claim ("no DSA state equivalent to any other state") is refuted by reachable copy
    states `q_{copy}` (`sdsa_trackingDFA_dsa_equiv_copy_counterexample`, on `Σ* a` over `Bool`).
- **Refutation of Section 6 Theorem (line 2303)**
  (`not_every_minimal_sdsa_derivable_from_canonical_dfa`): the 2-state minimal sDSA `sigStarADSA`
  for `Σ* a` over `Bool` (size `6`, minimal even among all DSAs and satisfying the literal sDSA
  syntax) cannot be derived from ANY minimal complete DFA for `Σ* a` using ANY suffix-tracking set.
  The sharp repaired positive theorem is formalized in `StrongDSARepaired.lean`.
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

/-! ### Strongly Deterministic DSAs (Definition `def:str-suff-reading-aut`) -/

namespace DSA

variable {α : Type u} {Q : Type v}

/-- **Definition `def:str-suff-reading-aut`**: A DSA `A` is *strongly deterministic* (an sDSA) if
for every state `q` and every pair of distinct outgoing labels `u, v ∈ Out(q)`, no nonempty prefix
`u'` of `u` is a suffix of any nonempty proper prefix `v'` of `v`. -/
public def IsStronglyDeterministic (A : DSA α Q) : Prop :=
  ∀ q : Q, ∀ u ∈ A.out q, ∀ v ∈ A.out q, u ≠ v →
    ∀ u', u' ≠ [] → u' <+: u → ∀ v', v' ≠ [] → v' <+: v → v' ≠ v → ¬ (u' <:+ v')

public theorem isStronglyDeterministic_iff {A : DSA α Q} :
    A.IsStronglyDeterministic ↔
      ∀ q : Q, ∀ u ∈ A.out q, ∀ v ∈ A.out q, u ≠ v →
        ∀ u', u' ≠ [] → u' <+: u → ∀ v', v' ≠ [] → v' <+: v → v' ≠ v → ¬ (u' <:+ v') :=
  Iff.rfl

/-- The literal wording of Definition `def:str-suff-reading-aut` without `u ≠ v`. -/
public def IsStronglyDeterministicLiteral (A : DSA α Q) : Prop :=
  ∀ q : Q, ∀ u ∈ A.out q, ∀ v ∈ A.out q,
    ∀ u', u' ≠ [] → u' <+: u → ∀ v', v' ≠ [] → v' <+: v → v' ≠ v → ¬ (u' <:+ v')

/-- Omitting `u ≠ v` in Definition `def:str-suff-reading-aut` forces every outgoing transition
label to have length `1`. -/
public theorem isStronglyDeterministicLiteral_iff_length_one {A : DSA α Q} :
    A.IsStronglyDeterministicLiteral ↔ ∀ t ∈ A.transitions, t.label.length = 1 := by
  constructor
  · intro hlit t ht
    have hpos : 0 < t.label.length := List.length_pos_iff.2 (A.nonempty_label t ht)
    by_contra hne1
    have hge2 : 2 ≤ t.label.length := by omega
    let v' := t.label.take 1
    have hv'ne : v' ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_take_of_le (by omega), List.length_nil] at this; omega
    have hv'ne_lbl : v' ≠ t.label := by
      intro heq; have := congrArg List.length heq
      rw [List.length_take_of_le (by omega)] at this; omega
    have hout : t.label ∈ A.out t.src := mem_out.2 ⟨t.dst, ht⟩
    exact hlit t.src t.label hout t.label hout v' hv'ne (List.take_prefix 1 t.label)
      v' hv'ne (List.take_prefix 1 t.label) hv'ne_lbl (List.suffix_refl _)
  · intro hlen q u hu v hv u' _ _ v' hv'ne hv'pref hv'neV _
    obtain ⟨r, hr⟩ := mem_out.1 hv
    have hv1 : v.length = 1 := hlen ⟨q, v, r⟩ hr
    have hlt : v'.length < v.length :=
      Nat.lt_of_le_of_ne hv'pref.length_le
        (fun h => hv'neV (eq_of_isPrefix_of_length_eq hv'pref (List.prefix_refl v) h))
    have hpos : 0 < v'.length := List.length_pos_iff.2 hv'ne
    omega

/-- Every strongly deterministic DSA is well-formed. -/
public theorem IsStronglyDeterministic.isWellFormed {A : DSA α Q}
    (hs : A.IsStronglyDeterministic) : A.IsWellFormed := by
  rw [isWellFormed_iff]
  intro q u hu v hv v' hv' hv'ne huv'
  have hune : u ≠ [] := A.ne_nil_of_mem_out hu
  have hv'ne_nil : v' ≠ [] := fun hnil => hune (List.suffix_nil.1 (hnil ▸ huv'))
  have huv_ne : u ≠ v := by
    intro heq; subst heq
    have h1 := huv'.length_le
    have h2 : v'.length < u.length :=
      Nat.lt_of_le_of_ne hv'.length_le
        (fun h => hv'ne (eq_of_isPrefix_of_length_eq hv' (List.prefix_refl u) h))
    omega
  exact (isStronglyDeterministic_iff.1 hs) q u hu v hv huv_ne u hune (List.prefix_refl u)
    v' hv'ne_nil hv' hv'ne huv'

/-- Removing any transition from an sDSA yields an sDSA. -/
public theorem IsStronglyDeterministic.removeTransition {A : DSA α Q}
    (hs : A.IsStronglyDeterministic) (t : Transition α Q) :
    (A.removeTransition t).IsStronglyDeterministic := by
  rw [isStronglyDeterministic_iff] at hs ⊢
  intro q u hu v hv huv u' hu' hu'p v' hv' hv'p hv'ne
  exact hs q u (removeTransition_out_subset A t q hu) v (removeTransition_out_subset A t q hv)
    huv u' hu' hu'p v' hv' hv'p hv'ne

/-- A strongly deterministic DSA `A` is a *minimal sDSA* if no finite sDSA accepting the same
language has strictly smaller total size. -/
public def IsMinimalStrong [Fintype Q] (A : DSA α Q) : Prop :=
  A.IsStronglyDeterministic ∧
    ∀ {Q' : Type} [Fintype Q'] (B : DSA α Q'),
      B.IsStronglyDeterministic → B.language = A.language → A.totalSize ≤ B.totalSize

public theorem isMinimalStrong_iff [Fintype Q] {A : DSA α Q} :
    A.IsMinimalStrong ↔
      A.IsStronglyDeterministic ∧
        ∀ {Q' : Type} [Fintype Q'] (B : DSA α Q'),
          B.IsStronglyDeterministic → B.language = A.language → A.totalSize ≤ B.totalSize :=
  Iff.rfl

public theorem IsMinimalStrong.isStronglyDeterministic [Fintype Q] {A : DSA α Q}
    (h : A.IsMinimalStrong) : A.IsStronglyDeterministic :=
  h.1

public theorem IsMinimalStrong.isWellFormed [Fintype Q] {A : DSA α Q}
    (h : A.IsMinimalStrong) : A.IsWellFormed :=
  h.1.isWellFormed

public theorem IsMinimalStrong.le_totalSize [Fintype Q] {A : DSA α Q} (h : A.IsMinimalStrong)
    {Q' : Type*} [Fintype Q'] (B : DSA α Q') (hBs : B.IsStronglyDeterministic)
    (hlang : B.language = A.language) : A.totalSize ≤ B.totalSize := by
  classical
  let e : Q' ≃ Fin (Fintype.card Q') := Fintype.equivFin Q'
  have hBs' : (B.reindex e).IsStronglyDeterministic := by
    obtain ⟨e', _, _, htr⟩ := (B.isomorphic_reindex e).exists_equiv
    rw [isStronglyDeterministic_iff] at hBs ⊢
    intro q u hu v hv huv u' hu' hu'p v' hv' hv'p hv'ne
    have hout : ∀ l, l ∈ (B.reindex e).out q → l ∈ B.out (e'.symm q) := by
      intro l hl
      obtain ⟨r, hr⟩ := mem_out.1 hl
      refine mem_out.2 ⟨e'.symm r, (htr (e'.symm q) l (e'.symm r)).2 ?_⟩
      simpa using hr
    exact hBs (e'.symm q) u (hout u hu) v (hout v hv) huv u' hu' hu'p v' hv' hv'p hv'ne
  have := h.2 (B.reindex e) hBs' (by rw [B.reindex_language e, hlang])
  rwa [B.reindex_totalSize e] at this

public theorem IsMinimalStrong.of_isMinimal [Fintype Q] {A : DSA α Q}
    (hs : A.IsStronglyDeterministic) (hmin : A.IsMinimal) : A.IsMinimalStrong :=
  ⟨hs, fun B _ hlang => hmin.le_totalSize B hlang⟩

public theorem IsMinimalStrong.hasNoUselessTransitions [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimalStrong) : A.HasNoUselessTransitions := by
  rw [hasNoUselessTransitions_iff]
  refine ⟨?_, ?_⟩
  · intro t ht
    have hle := hmin.le_totalSize (A.removeTransition t)
      (hmin.isStronglyDeterministic.removeTransition t)
      (removeUselessBiggerSuffix_language_eq ht)
    have hlt := removeTransition_totalSize_lt (isUselessBiggerSuffixTrans_iff.1 ht).1
    omega
  · intro t ht
    have hle := hmin.le_totalSize (A.removeTransition t)
      (hmin.isStronglyDeterministic.removeTransition t)
      (removeUselessSelfLoop_language_eq hmin.isWellFormed ht)
    have hlt := removeTransition_totalSize_lt (isUselessSelfLoop_iff.1 ht).1
    omega

/-! ### Lemma `lem:minimal-dsa-no-equivalent-states` -/

/-- Redirect all transitions targeting `q` to `p` (`p ≠ q`, `q ≠ A.init`) and delete state `q`. -/
private def mergeState [DecidableEq α] [DecidableEq Q] (A : DSA α Q) {p q : Q} (hpq : p ≠ q)
    (hqinit : q ≠ A.init) : DSA α { r : Q // r ≠ q } where
  init := ⟨A.init, hqinit.symm⟩
  accept := { r | r.1 ∈ A.accept }
  transitions :=
    let redirect : Q → { r : Q // r ≠ q } := fun r =>
      if h : r = q then ⟨p, hpq⟩ else ⟨r, h⟩
    (A.transitions.filter fun t => t.src ≠ q).attach.image fun ⟨t, ht⟩ =>
      ⟨⟨t.src, (Finset.mem_filter.1 ht).2⟩, t.label, redirect t.dst⟩
  nonempty_label := by
    intro s hs
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.1 hs
    exact A.nonempty_label t (Finset.mem_filter.1 ht).1
  deterministic := by
    intro s₁ hs₁ s₂ hs₂ hsrc hlbl
    obtain ⟨⟨t₁, ht₁⟩, _, rfl⟩ := Finset.mem_image.1 hs₁
    obtain ⟨⟨t₂, ht₂⟩, _, rfl⟩ := Finset.mem_image.1 hs₂
    have hsrc' : t₁.src = t₂.src := congrArg Subtype.val hsrc
    have hdst := A.deterministic t₁ (Finset.mem_filter.1 ht₁).1 t₂
      (Finset.mem_filter.1 ht₂).1 hsrc' hlbl
    dsimp only at hdst ⊢
    rw [hdst]

private theorem mergeState_spec [DecidableEq α] [DecidableEq Q] [Fintype Q] (A : DSA α Q)
    {p q : Q} (hpq : p ≠ q) (hqinit : q ≠ A.init) (heqv : A.AcceptsFrom p = A.AcceptsFrom q) :
    (A.mergeState hpq hqinit).language = A.language ∧
    (A.mergeState hpq hqinit).totalSize < A.totalSize ∧
    (A.IsStronglyDeterministic → (A.mergeState hpq hqinit).IsStronglyDeterministic) := by
  classical
  let A' := A.mergeState hpq hqinit
  let redirect : Q → { r : Q // r ≠ q } := fun r =>
    if h : r = q then ⟨p, hpq⟩ else ⟨r, h⟩
  have hredir_acc : ∀ r : Q, A.AcceptsFrom (redirect r).1 = A.AcceptsFrom r := by
    intro r
    dsimp only [redirect]
    split_ifs with hr
    · subst hr; exact heqv
    · rfl
  have hout : ∀ r : { r : Q // r ≠ q }, A'.out r = A.out r.1 := by
    intro r; ext l
    rw [mem_out, mem_out]
    constructor
    · rintro ⟨d, hd⟩
      dsimp only [A', mergeState] at hd
      obtain ⟨⟨t, ht⟩, _, heq⟩ := Finset.mem_image.1 hd
      have hsrc : t.src = r.1 := congrArg Subtype.val (congrArg Transition.src heq)
      have hlbl : t.label = l := congrArg Transition.label heq
      refine ⟨t.dst, ?_⟩
      convert (Finset.mem_filter.1 ht).1 using 1
      exact Transition.ext hsrc.symm hlbl.symm rfl
    · rintro ⟨d, hd⟩
      refine ⟨redirect d, ?_⟩
      dsimp only [A', mergeState]
      refine Finset.mem_image.2 ⟨⟨⟨r.1, l, d⟩, Finset.mem_filter.2 ⟨hd, r.2⟩⟩,
        Finset.mem_attach _ _, rfl⟩
  have hacc : ∀ (r : { r : Q // r ≠ q }) (w : List α),
      w ∈ A'.AcceptsFrom r ↔ w ∈ A.AcceptsFrom r.1 := by
    intro r w
    induction hlen : w.length using Nat.strong_induction_on generalizing r w with
    | ind n ih =>
      by_cases hno : A.HasNoMovePrefix r.1 w
      · have hno' : A'.HasNoMovePrefix r w := by
          rw [hasNoMovePrefix_iff] at hno ⊢
          intro u hu l hl hlu; rw [hout] at hl; exact hno u hu l hl hlu
        rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
        rfl
      · rw [hasNoMovePrefix_iff_no_move] at hno
        push Not at hno
        obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
        obtain ⟨w₂, rfl⟩ := hw₁p
        let t' : Transition α { r : Q // r ≠ q } := ⟨r, t.label, redirect t.dst⟩
        have ht'_mem : t' ∈ A'.transitions := by
          dsimp only [A', mergeState]
          refine Finset.mem_image.2 ⟨⟨t, Finset.mem_filter.2 ⟨hm.mem_transitions, hsrc ▸ r.2⟩⟩,
            Finset.mem_attach _ _, ?_⟩
          exact Transition.ext (Subtype.ext hsrc) rfl rfl
        have hm' : A'.IsMove t' w₁ := by
          refine ⟨ht'_mem, ?_, ?_⟩
          · rw [show t'.src = r from rfl, hout, ← hsrc]; exact hm.longest
          · intro u hu hne l hl hlu
            rw [show t'.src = r from rfl, hout, ← hsrc] at hl
            exact hm.no_proper_prefix u hu hne l hl hlu
        have hw₂lt : w₂.length < n := by
          have hpos : 0 < w₁.length := List.length_pos_iff.2 hm.ne_nil
          rw [List.length_append] at hlen; omega
        rw [mem_acceptsFrom_of_isMove (t := t') rfl hm', mem_acceptsFrom_of_isMove hsrc hm,
          ih w₂.length hw₂lt (redirect t.dst) w₂ rfl, hredir_acc]
  have hlang : A'.language = A.language := by
    ext w
    rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init]
    exact hacc ⟨A.init, hqinit.symm⟩ w
  have hsize : A'.totalSize < A.totalSize := by
    rw [totalSize_eq, totalSize_eq]
    have hcardQ : Fintype.card { r : Q // r ≠ q } < Fintype.card Q := by
      have h1 := Fintype.card_subtype_compl (fun r : Q => r = q)
      have h2 : Fintype.card { r : Q // r = q } = 1 := Fintype.card_unique
      have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨q⟩
      simpa only [h2] using (show Fintype.card Q - 1 < Fintype.card Q by omega) |> fun h =>
        (by rw [Fintype.card_subtype_compl (fun r : Q => r = q), h2]; exact h)
    let F := A.transitions.filter fun t => t.src ≠ q
    let imgFn : { t : Transition α Q // t ∈ F } → Transition α { r : Q // r ≠ q } :=
      fun ⟨t, ht⟩ => ⟨⟨t.src, (Finset.mem_filter.1 ht).2⟩, t.label, redirect t.dst⟩
    have hcardT : A'.transitions.card ≤ A.transitions.card := by
      calc A'.transitions.card
          = (F.attach.image imgFn).card := rfl
        _ ≤ F.attach.card := Finset.card_image_le
        _ = F.card := Finset.card_attach
        _ ≤ A.transitions.card := Finset.card_filter_le _ _
    have hsumT : ∑ s ∈ A'.transitions, s.label.length ≤ ∑ t ∈ A.transitions, t.label.length := by
      calc ∑ s ∈ A'.transitions, s.label.length
          = ∑ s ∈ F.attach.image imgFn, s.label.length := rfl
        _ ≤ ∑ x ∈ F.attach, (imgFn x).label.length :=
            Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
        _ = ∑ t ∈ F, t.label.length := Finset.sum_attach F (fun t => t.label.length)
        _ ≤ ∑ t ∈ A.transitions, t.label.length :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hstrong : A.IsStronglyDeterministic → A'.IsStronglyDeterministic := by
    intro hs
    rw [isStronglyDeterministic_iff] at hs ⊢
    intro r u hu v hv huv u' hu' hu'p v' hv' hv'p hv'ne
    rw [hout] at hu hv
    exact hs r.1 u hu v hv huv u' hu' hu'p v' hv' hv'p hv'ne
  exact ⟨hlang, hsize, hstrong⟩

/-- **Lemma `lem:minimal-dsa-no-equivalent-states`** (general minimal DSAs): no two distinct states
of a minimal DSA have the same residual language. -/
public theorem minimal_dsa_no_equivalent_states [Fintype Q] {A : DSA α Q} (hmin : A.IsMinimal)
    {p q : Q} (heqv : A.AcceptsFrom p = A.AcceptsFrom q) : p = q := by
  classical
  by_contra hne
  by_cases hq : q = A.init
  · have hp : p ≠ A.init := fun h => hne (h.trans hq.symm)
    obtain ⟨hlang, hlt, _⟩ := mergeState_spec A (Ne.symm hne) hp heqv.symm
    have hle := hmin.le_totalSize (A.mergeState (Ne.symm hne) hp) hlang
    omega
  · obtain ⟨hlang, hlt, _⟩ := mergeState_spec A hne hq heqv
    have hle := hmin.le_totalSize (A.mergeState hne hq) hlang
    omega

/-- **Lemma `lem:minimal-dsa-no-equivalent-states`** (minimal sDSAs): no two distinct states of a
minimal sDSA have the same residual language. -/
public theorem minimal_strong_dsa_no_equivalent_states [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimalStrong) {p q : Q} (heqv : A.AcceptsFrom p = A.AcceptsFrom q) : p = q := by
  classical
  by_contra hne
  by_cases hq : q = A.init
  · have hp : p ≠ A.init := fun h => hne (h.trans hq.symm)
    obtain ⟨hlang, hlt, hstr⟩ := mergeState_spec A (Ne.symm hne) hp heqv.symm
    have hle := hmin.le_totalSize (A.mergeState (Ne.symm hne) hp)
      (hstr hmin.isStronglyDeterministic) hlang
    omega
  · obtain ⟨hlang, hlt, hstr⟩ := mergeState_spec A hne hq heqv
    have hle := hmin.le_totalSize (A.mergeState hne hq)
      (hstr hmin.isStronglyDeterministic) hlang
    omega

/-! ### Lemma `lem:sdsa-equivalent-states` (True Prefix-State Clause) -/

/-- Helper: if `w ≠ []` has `A.HasNoMovePrefix q w`, then running `A.trackingDFA` on `w` from
`dsa q` lands in `pref q β` whenever `β ≠ []` is the longest suffix of `w` in
`outProperPrefixes q`. -/
private theorem trackingDFA_evalFrom_eq_pref_of_hasNoMovePrefix {A : DSA α Q} {q : Q}
    {w β : List α} (hne : w ≠ []) (hno : A.HasNoMovePrefix q w)
    (hβ : β ∈ A.outProperPrefixes q) (hβne : β ≠ [])
    (hlong : IsLongestSuffixIn (A.outProperPrefixes q) β w) :
    A.trackingDFA.evalFrom (.dsa q) w = .pref q β hβ hβne := by
  have hstay : ∀ p, p <+: w → p ≠ [] → (A.trackingDFA.evalFrom (.dsa q) p).isDSA = false := by
    intro p hp hpne
    cases hs : A.trackingDFA.evalFrom (.dsa q) p with
    | pref q' β' hβ' hne' => exact TrackingState.isDSA_pref q' β' hβ' hne'
    | copy q' => exact TrackingState.isDSA_copy q'
    | dsa r =>
      exfalso
      -- Find shortest nonempty prefix of `p` landing in a DSA state!
      classical
      have hex : ∃ k, 0 < k ∧ k ≤ p.length ∧
          (A.trackingDFA.evalFrom (.dsa q) (p.take k)).isDSA = true :=
        ⟨p.length, List.length_pos_iff.2 hpne, le_refl _,
          by rw [List.take_length, hs, TrackingState.isDSA_dsa]⟩
      let k := Nat.find hex
      obtain ⟨hk0, hkle, hkdsa⟩ := Nat.find_spec hex
      cases hk_s : A.trackingDFA.evalFrom (.dsa q) (p.take k) with
      | pref q' β' hβ' hne' => rw [hk_s, TrackingState.isDSA_pref] at hkdsa; cases hkdsa
      | copy q' => rw [hk_s, TrackingState.isDSA_copy] at hkdsa; cases hkdsa
      | dsa r' =>
        have htk_ne : p.take k ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [List.length_take_of_le hkle, List.length_nil] at this; omega
        have hmin_k : ∀ pre, pre <+: p.take k → pre ≠ [] → pre ≠ p.take k →
            (A.trackingDFA.evalFrom (.dsa q) pre).isDSA = false := by
          intro pre hpre hpne' hne'
          have hlt : pre.length < k := by
            have h1 := Nat.lt_of_le_of_ne hpre.length_le
              (fun h => hne' (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl _) h))
            rw [List.length_take_of_le hkle] at h1; exact h1
          have hpre_eq : p.take pre.length = pre := by
            have : pre <+: p := hpre.trans (List.take_prefix k p)
            obtain ⟨s, hs'⟩ := this; rw [← hs']; simp
          cases hb : (A.trackingDFA.evalFrom (.dsa q) pre).isDSA with
          | false => rfl
          | true =>
            exact False.elim (Nat.find_min hex hlt
              ⟨List.length_pos_iff.2 hpne', le_trans hlt.le hkle, hpre_eq.symm ▸ hb⟩)
        obtain ⟨u, hmv⟩ := trackingDFA_exists_move_of_first_dsa htk_ne hk_s hmin_k
        exact (hasNoMovePrefix_iff.1 hno) (p.take k) ((List.take_prefix k p).trans hp) u
          hmv.longest.mem hmv.longest.isSuffix
  obtain ⟨_, hst, hlong_s⟩ := trackingDFA_hasNoMovePrefix_of_stays_nonDSA hstay
  have hweq : (A.trackingDFA.evalFrom (.dsa q) w).word = β :=
    hlong_s.unique hlong
  have hnotdsa : (A.trackingDFA.evalFrom (.dsa q) w).isDSA = false :=
    hstay w (List.prefix_refl w) hne
  exact TrackingState.eq_of_isDSA_false hnotdsa (TrackingState.isDSA_pref q β hβ hβne)
    (hst.trans (TrackingState.state_pref q β hβ hβne).symm)
    (hweq.trans (TrackingState.word_pref q β hβ hβne).symm)

/-- **Lemma `lem:sdsa-equivalent-states` (prefix-state clause)**: For any minimal sDSA `A`, no DSA
state `.dsa p` is equivalent in `A.trackingDFA` to any proper-prefix state `.pref q β hβ hβne`. -/
public theorem minimal_strong_dsa_no_dsa_equiv_pref [Fintype Q] {A : DSA α Q}
    (hmin : A.IsMinimalStrong) (p q : Q) {β : List α}
    (hβ : β ∈ A.outProperPrefixes q) (hβne : β ≠ []) :
    A.trackingDFA.acceptsFrom (.dsa p) ≠ A.trackingDFA.acceptsFrom (.pref q β hβ hβne) := by
  classical
  intro heqv
  have hs := hmin.isStronglyDeterministic
  have hwf := hmin.isWellFormed
  -- Pick the transition `t₀ = ⟨q, u, r⟩ ∈ A.transitions` of which `β` is a proper prefix.
  rcases mem_outProperPrefixes_iff.1 hβ with hnil | ⟨u, hu_out, hβu, hβne_u⟩
  · exact hβne hnil
  obtain ⟨r, ht₀⟩ := mem_out.1 hu_out
  let t₀ : Transition α Q := ⟨q, u, r⟩
  let t_new : Transition α Q := ⟨q, β, p⟩
  have hβ_not_out : β ∉ A.out q := fun hβout =>
    (isWellFormed_iff.1 hwf) q β hβout u hu_out β hβu hβne_u (List.suffix_refl β)
  -- Build the strictly smaller sDSA `A'` by replacing `t₀` with `t_new = ⟨q, β, p⟩`.
  let A' : DSA α Q :=
    { init := A.init
      accept := A.accept
      transitions := insert t_new (A.transitions.erase t₀)
      nonempty_label := by
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact hβne
        · exact A.nonempty_label t (Finset.mem_of_mem_erase ht')
      deterministic := by
        intro t₁ ht₁ t₂ ht₂ hsrc hlbl
        rcases Finset.mem_insert.1 ht₁ with rfl | ht₁' <;>
          rcases Finset.mem_insert.1 ht₂ with rfl | ht₂'
        · rfl
        · exfalso
          have hmem := Finset.mem_of_mem_erase ht₂'
          exact hβ_not_out (mem_out.2 ⟨t₂.dst, by
            convert hmem using 1; exact Transition.ext hsrc hlbl rfl⟩)
        · exfalso
          have hmem := Finset.mem_of_mem_erase ht₁'
          exact hβ_not_out (mem_out.2 ⟨t₁.dst, by
            convert hmem using 1; exact Transition.ext hsrc.symm hlbl.symm rfl⟩)
        · exact A.deterministic t₁ (Finset.mem_of_mem_erase ht₁') t₂
            (Finset.mem_of_mem_erase ht₂') hsrc hlbl }
  have hout_other : ∀ s, s ≠ q → A'.out s = A.out s := by
    intro s hsne; ext l; rw [mem_out, mem_out]
    constructor
    · rintro ⟨d, hd⟩
      rcases Finset.mem_insert.1 hd with heq | hd'
      · exact False.elim (hsne (congrArg Transition.src heq))
      · exact ⟨d, Finset.mem_of_mem_erase hd'⟩
    · rintro ⟨d, hd⟩
      refine ⟨d, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hd⟩)⟩
      intro heq; exact hsne (congrArg Transition.src heq)
  have hout_q : ∀ l, l ∈ A'.out q ↔ l = β ∨ (l ∈ A.out q ∧ l ≠ u) := by
    intro l; rw [mem_out]
    constructor
    · rintro ⟨d, hd⟩
      rcases Finset.mem_insert.1 hd with heq | hd'
      · exact Or.inl (congrArg Transition.label heq)
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hd'
        refine Or.inr ⟨mem_out.2 ⟨d, hmem⟩, fun hlu => hne ?_⟩
        exact Transition.ext rfl hlu (A.deterministic ⟨q, l, d⟩ hmem t₀ ht₀ rfl hlu)
    · rintro (rfl | ⟨hl, hlu⟩)
      · exact ⟨p, Finset.mem_insert_self _ _⟩
      · obtain ⟨d, hd⟩ := mem_out.1 hl
        exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_erase.2
          ⟨fun heq => hlu (congrArg Transition.label heq), hd⟩)⟩
  -- `A'` is strongly deterministic.
  have hA'_strong : A'.IsStronglyDeterministic := by
    rw [isStronglyDeterministic_iff]
    intro s x hx y hy hxy x' hx' hx'p y' hy' hy'p hy'ne
    by_cases hsq : s = q
    · rw [hsq] at hx hy
      rcases (hout_q x).1 hx with rfl | ⟨hxA, hxu⟩ <;>
        rcases (hout_q y).1 hy with rfl | ⟨hyA, hyu⟩
      · exact False.elim (hxy rfl)
      · exact (isStronglyDeterministic_iff.1 hs) q u hu_out y hyA (Ne.symm hyu)
          x' hx' (hx'p.trans hβu) y' hy' hy'p hy'ne
      · have hy'ne_u : y' ≠ u := fun heq => by
          have h1 := hy'p.length_le
          have h2 : y.length < u.length :=
            Nat.lt_of_le_of_ne hβu.length_le
              (fun h => hβne_u (eq_of_isPrefix_of_length_eq hβu (List.prefix_refl u) h))
          rw [heq] at h1; omega
        exact (isStronglyDeterministic_iff.1 hs) q x hxA u hu_out hxu
          x' hx' hx'p y' hy' (hy'p.trans hβu) hy'ne_u
      · exact (isStronglyDeterministic_iff.1 hs) q x hxA y hyA hxy x' hx' hx'p y' hy' hy'p hy'ne
    · rw [hout_other s hsq] at hx hy
      exact (isStronglyDeterministic_iff.1 hs) s x hx y hy hxy x' hx' hx'p y' hy' hy'p hy'ne
  -- `A'.totalSize < A.totalSize` (replaces `u` with strictly shorter `β`).
  have hA'_size : A'.totalSize < A.totalSize := by
    have ht_not_mem : t_new ∉ A.transitions.erase t₀ := fun h =>
      hβ_not_out (mem_out.2 ⟨p, Finset.mem_of_mem_erase h⟩)
    have hlt_len : β.length < u.length :=
      Nat.lt_of_le_of_ne hβu.length_le
        (fun h => hβne_u (eq_of_isPrefix_of_length_eq hβu (List.prefix_refl u) h))
    rw [totalSize_eq, totalSize_eq]
    have hcard : A'.transitions.card = A.transitions.card := by
      dsimp only [A']
      rw [Finset.card_insert_of_notMem ht_not_mem, Finset.card_erase_add_one ht₀]
    have hsum : ∑ t ∈ A'.transitions, t.label.length + u.length =
        ∑ t ∈ A.transitions, t.label.length + β.length := by
      dsimp only [A']
      rw [Finset.sum_insert ht_not_mem]
      have h1 := Finset.add_sum_erase A.transitions (fun t => t.label.length) ht₀
      dsimp only [t₀, t_new] at h1 ⊢
      omega
    omega
  -- Key helper: `u = β ++ γ` with `γ ≠ []`, so any word ending in `u` has a proper prefix ending
  -- in `β`.
  have ⟨γ, hγ⟩ := hβu
  have hγne : γ ≠ [] := fun hnil => by rw [hnil, List.append_nil] at hγ; exact hβne_u hγ
  have hproper_β_of_u : ∀ {x : List α}, u <:+ x → ∃ pre, pre <+: x ∧ pre ≠ x ∧ β <:+ pre := by
    intro x hux
    obtain ⟨pre, hpre⟩ := hux
    refine ⟨pre ++ β, ⟨γ, by rw [List.append_assoc, hγ, hpre]⟩, ?_, List.suffix_append pre β⟩
    intro heq
    have := congrArg List.length (heq.trans hpre.symm)
    rw [← hγ, List.length_append, List.length_append, List.length_append] at this
    have hpos : 0 < γ.length := List.length_pos_iff.2 hγne
    omega
  -- Prove `A'.AcceptsFrom s = A.AcceptsFrom s` for all `s, w` by strong induction on `w.length`.
  have hacc_iff : ∀ (s : Q) (w : List α), w ∈ A'.AcceptsFrom s ↔ w ∈ A.AcceptsFrom s := by
    intro s w
    induction hlen : w.length using Nat.strong_induction_on generalizing s w with
    | ind n ih =>
      by_cases hsq : s = q
      · rw [hsq]
        by_cases hno' : A'.HasNoMovePrefix q w
        · have hno : A.HasNoMovePrefix q w := by
            rw [hasNoMovePrefix_iff] at hno' ⊢
            intro x hx l hl hlx
            by_cases hlu : l = u
            · subst hlu
              obtain ⟨pre, hpre, _, hβpre⟩ := hproper_β_of_u hlx
              exact hno' pre (hpre.trans hx) β ((hout_q β).2 (Or.inl rfl)) hβpre
            · exact hno' x hx l ((hout_q l).2 (Or.inr ⟨hl, hlu⟩)) hlx
          rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
        · rw [hasNoMovePrefix_iff_no_move] at hno'
          push Not at hno'
          obtain ⟨w₁, hw₁p, t₁, hsrc₁, hm₁⟩ := hno'
          obtain ⟨w₂, rfl⟩ := hw₁p
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < w₁.length := List.length_pos_iff.2 hm₁.ne_nil
            rw [List.length_append] at hlen; omega
          by_cases ht₁_new : t₁ = t_new
          · -- First move in `A'` is `t_new = ⟨q, β, p⟩` on `w₁`!
            rw [ht₁_new] at hm₁ hsrc₁
            -- Show `A.HasNoMovePrefix q w₁` and `IsLongestSuffixIn (A.outProperPrefixes q) β w₁`.
            have hno_w₁ : A.HasNoMovePrefix q w₁ := by
              rw [hasNoMovePrefix_iff]
              intro x hx l hl hlx
              by_cases hlu : l = u
              · subst hlu
                obtain ⟨pre, hpre, hpre_ne, hβpre⟩ := hproper_β_of_u hlx
                have hne_w₁ : pre ≠ w₁ := fun heq => by
                  have h1 := hpre.length_le; have h2 := hx.length_le
                  have hlt : pre.length < x.length :=
                    Nat.lt_of_le_of_ne h1
                      (fun h => hpre_ne (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl x) h))
                  rw [heq] at hlt; omega
                exact hm₁.no_proper_prefix pre (hpre.trans hx) hne_w₁ β
                  ((hout_q β).2 (Or.inl rfl)) hβpre
              · by_cases hxw₁ : x = w₁
                · subst hxw₁
                  have hle := hm₁.longest.le_length l ((hout_q l).2 (Or.inr ⟨hl, hlu⟩)) hlx
                  exact (isWellFormed_iff.1 hwf) q l hl u hu_out β hβu hβne_u
                    (isSuffix_of_isSuffix_of_length_le hlx hm₁.longest.isSuffix hle)
                · exact hm₁.no_proper_prefix x hx hxw₁ l ((hout_q l).2 (Or.inr ⟨hl, hlu⟩)) hlx
            have hlong_β : IsLongestSuffixIn (A.outProperPrefixes q) β w₁ := by
              refine ⟨hβ, hm₁.longest.isSuffix, ?_⟩
              intro δ hδ hδw₁
              by_contra hlt
              push Not at hlt
              have hβδ : β <:+ δ :=
                isSuffix_of_isSuffix_of_length_le hm₁.longest.isSuffix hδw₁ hlt.le
              rcases mem_outProperPrefixes_iff.1 hδ with rfl | ⟨v, hv, hδv, hδne_v⟩
              · simp at hlt
              · have hδne : δ ≠ [] := fun hnil => by rw [hnil] at hlt; simp at hlt
                by_cases hvu : v = u
                · subst hvu
                  -- `β` and `δ` are both prefixes of `u` with `β.length < δ.length`, so `β` is a
                  -- proper prefix of `δ`, hence occurs on a proper prefix of `w₁`!
                  have hβpδ : β <+: δ := isPrefix_of_isPrefix_of_length_le hβu hδv hlt.le
                  obtain ⟨pre, hpre⟩ := hδw₁
                  obtain ⟨suf, hsuf⟩ := hβpδ
                  have hsufne : suf ≠ [] := fun hnil => by
                    rw [hnil, List.append_nil] at hsuf; rw [hsuf] at hlt; omega
                  have hne_w₁ : pre ++ β ≠ w₁ := fun heq => by
                    have := congrArg List.length (heq.trans hpre.symm)
                    rw [← hsuf, List.length_append, List.length_append, List.length_append] at this
                    have hpos : 0 < suf.length := List.length_pos_iff.2 hsufne; omega
                  exact hm₁.no_proper_prefix (pre ++ β)
                    ⟨suf, by rw [List.append_assoc, hsuf, hpre]⟩ hne_w₁ β
                    ((hout_q β).2 (Or.inl rfl)) (List.suffix_append pre β)
                · exact (isStronglyDeterministic_iff.1 hs) q u hu_out v hv (Ne.symm hvu)
                    β hβne hβu δ hδne hδv hδne_v hβδ
            have heval_w₁ : A.trackingDFA.evalFrom (.dsa q) w₁ = .pref q β hβ hβne :=
              trackingDFA_evalFrom_eq_pref_of_hasNoMovePrefix hm₁.ne_nil hno_w₁ hβ hβne hlong_β
            rw [mem_acceptsFrom_of_isMove (t := t_new) rfl hm₁,
              ih w₂.length hw₂lt p w₂ rfl,
              ← trackingDFA_acceptsFrom A p,
              show w₂ ∈ A.trackingDFA.acceptsFrom (.dsa p) ↔
                  w₂ ∈ A.trackingDFA.acceptsFrom (.pref q β hβ hβne) by rw [heqv],
              DFA.mem_acceptsFrom, ← heval_w₁, ← DFA.evalFrom_of_append,
              ← DFA.mem_acceptsFrom, trackingDFA_acceptsFrom]
          · -- First move `t₁ ≠ t_new` in `A'` is ALSO a move in `A`!
            have ht₁_mem : t₁ ∈ A.transitions := by
              rcases Finset.mem_insert.1 hm₁.mem_transitions with h | h
              · exact False.elim (ht₁_new h)
              · exact Finset.mem_of_mem_erase h
            have hno_u_all : ∀ x, x <+: w₁ → ¬ (u <:+ x) := by
              intro x hx hux
              obtain ⟨pre, hpre, hpre_ne, hβpre⟩ := hproper_β_of_u hux
              have hne_w₁ : pre ≠ w₁ := fun heq => by
                have hlt : pre.length < x.length :=
                  Nat.lt_of_le_of_ne hpre.length_le
                    (fun h => hpre_ne (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl x) h))
                have hle := hx.length_le
                rw [heq] at hlt; omega
              exact hm₁.no_proper_prefix pre (hpre.trans hx) hne_w₁ β
                (hsrc₁.symm ▸ (hout_q β).2 (Or.inl rfl)) hβpre
            have hm₁A : A.IsMove t₁ w₁ := by
              refine ⟨ht₁_mem, ⟨mem_out.2 ⟨t₁.dst, ht₁_mem⟩, hm₁.longest.isSuffix, ?_⟩, ?_⟩
              · intro l hl hlw₁
                by_cases hlu : l = u
                · exact False.elim (hno_u_all w₁ (List.prefix_refl _) (hlu ▸ hlw₁))
                · exact hm₁.longest.le_length l
                    (hsrc₁.symm ▸ (hout_q l).2 (Or.inr ⟨hsrc₁ ▸ hl, hlu⟩)) hlw₁
              · intro x hx hxne l hl hlx
                by_cases hlu : l = u
                · exact hno_u_all x hx (hlu ▸ hlx)
                · exact hm₁.no_proper_prefix x hx hxne l
                    (hsrc₁.symm ▸ (hout_q l).2 (Or.inr ⟨hsrc₁ ▸ hl, hlu⟩)) hlx
            rw [mem_acceptsFrom_of_isMove hsrc₁ hm₁, mem_acceptsFrom_of_isMove hsrc₁ hm₁A]
            exact ih w₂.length hw₂lt t₁.dst w₂ rfl
      · -- `s ≠ q`: moves out of `s` are identical in `A` and `A'`.
        by_cases hno : A.HasNoMovePrefix s w
        · have hno' : A'.HasNoMovePrefix s w := by
            rw [hasNoMovePrefix_iff] at hno ⊢
            intro x hx l hl hlx; rw [hout_other s hsq] at hl; exact hno x hx l hl hlx
          rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
        · rw [hasNoMovePrefix_iff_no_move] at hno
          push Not at hno
          obtain ⟨w₁, hw₁p, t₁, hsrc₁, hm₁⟩ := hno
          obtain ⟨w₂, rfl⟩ := hw₁p
          have ht₁' : t₁ ∈ A'.transitions :=
            Finset.mem_insert_of_mem (Finset.mem_erase.2
              ⟨fun heq => hsq (hsrc₁.symm.trans (congrArg Transition.src heq)),
                hm₁.mem_transitions⟩)
          have hm₁' : A'.IsMove t₁ w₁ := by
            refine ⟨ht₁', ?_, ?_⟩
            · rw [hout_other t₁.src (hsrc₁.symm ▸ hsq)]; exact hm₁.longest
            · intro x hx hxne l hl hlx
              rw [hout_other t₁.src (hsrc₁.symm ▸ hsq)] at hl
              exact hm₁.no_proper_prefix x hx hxne l hl hlx
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < w₁.length := List.length_pos_iff.2 hm₁.ne_nil
            rw [List.length_append] at hlen; omega
          rw [mem_acceptsFrom_of_isMove hsrc₁ hm₁', mem_acceptsFrom_of_isMove hsrc₁ hm₁]
          exact ih w₂.length hw₂lt t₁.dst w₂ rfl
  have hlang : A'.language = A.language := by
    ext w
    rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init]
    exact hacc_iff A.init w
  have hle := hmin.le_totalSize A' hA'_strong hlang
  omega

end DSA

/-! ### Refutation of Lemma `lem:sdsa-equivalent-states` (Copy-State Clause) and
Section 6 Theorem (Line 2303) -/

/-- The regular language `Σ* a` over `Bool` (`false = a`, `true = b`). -/
public def sigStarALang : Language Bool :=
  { w | [false] <:+ w }

/-- The 2-state minimal sDSA of size `6` recognizing `Σ* a` over `Bool`. -/
public def sigStarADSA : DSA Bool Bool where
  init := false
  accept := {true}
  transitions := { ⟨false, [false], true⟩, ⟨true, [false], true⟩ }
  nonempty_label := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rfl

/-- The 2-state canonical complete DFA recognizing `Σ* a` over `Bool`. -/
public def sigStarACanonicalDFA : DFA Bool Bool where
  start := false
  accept := {true}
  step
    | _, false => true
    | _, true => false

public theorem sigStarADSA_totalSize : sigStarADSA.totalSize = 6 := by
  rw [DSA.totalSize_eq]
  dsimp only [sigStarADSA]
  have hne : (⟨false, [false], true⟩ : Transition Bool Bool) ≠ ⟨true, [false], true⟩ := fun h => by
    have := congrArg Transition.src h; cases this
  rw [Finset.card_pair hne, Finset.sum_pair hne]
  decide

public theorem sigStarADSA_isStronglyDeterministicLiteral :
    sigStarADSA.IsStronglyDeterministicLiteral := by
  rw [DSA.isStronglyDeterministicLiteral_iff_length_one]
  intro t ht
  simp only [sigStarADSA, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> rfl

public theorem sigStarADSA_isStronglyDeterministic : sigStarADSA.IsStronglyDeterministic := by
  rw [DSA.isStronglyDeterministic_iff]
  intro q u hu v hv _
  exact sigStarADSA_isStronglyDeterministicLiteral q u hu v hv

public theorem sigStarADSA_language : sigStarADSA.language = sigStarALang := by
  have hout : ∀ q l, l ∈ sigStarADSA.out q ↔ l = [false] := by
    intro q l; rw [DSA.mem_out]
    simp only [sigStarADSA, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq]
    cases q
    · constructor
      · rintro ⟨_, ⟨_, rfl, _⟩ | ⟨h, _, _⟩⟩
        · rfl
        · cases h
      · rintro rfl; exact ⟨true, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · constructor
      · rintro ⟨_, ⟨h, _, _⟩ | ⟨_, rfl, _⟩⟩
        · cases h
        · rfl
      · rintro rfl; exact ⟨true, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hacc : ∀ (w : List Bool) (q : Bool),
      w ∈ sigStarADSA.AcceptsFrom q ↔ (q = true ∧ w = []) ∨ [false] <:+ w := by
    intro w
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      intro q
      by_cases hno : sigStarADSA.HasNoMovePrefix q w
      · rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno]
        constructor
        · rintro ⟨rfl, hq⟩; exact Or.inl ⟨hq, rfl⟩
        · rintro (⟨rfl, rfl⟩ | hsuf)
          · exact ⟨rfl, rfl⟩
          · exact False.elim ((DSA.hasNoMovePrefix_iff.1 hno) w (List.prefix_refl _) [false]
              ((hout q _).2 rfl) hsuf)
      · rw [DSA.hasNoMovePrefix_iff_no_move] at hno
        push Not at hno
        obtain ⟨w₁, hw₁p, t, hsrc, hm⟩ := hno
        obtain ⟨w₂, rfl⟩ := hw₁p
        have htlbl : t.label = [false] := (hout q t.label).1 (hsrc ▸ hm.longest.mem)
        have htdst : t.dst = true := by
          have := hm.mem_transitions
          simp only [sigStarADSA, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> rfl
        have hw₂lt : w₂.length < n := by
          have hpos : 0 < w₁.length := List.length_pos_iff.2 hm.ne_nil
          rw [List.length_append] at hlen; omega
        rw [DSA.mem_acceptsFrom_of_isMove hsrc hm, htdst, ih w₂.length hw₂lt w₂ rfl true]
        constructor
        · rintro (⟨_, rfl⟩ | hsuf)
          · rw [List.append_nil]; exact Or.inr (htlbl ▸ hm.longest.isSuffix)
          · exact Or.inr (hsuf.trans (List.suffix_append w₁ w₂))
        · rintro (⟨_, hnil⟩ | hsuf)
          · exact False.elim (hm.ne_nil (List.append_eq_nil_iff.1 hnil).1)
          · cases w₂ with
            | nil => exact Or.inl ⟨rfl, rfl⟩
            | cons b bs =>
              exact Or.inr (isSuffix_of_isSuffix_of_length_le hsuf
                (List.suffix_append w₁ (b :: bs)) (by simp))
  ext w
  rw [DSA.language_eq_acceptsFrom_init]
  change w ∈ sigStarADSA.AcceptsFrom false ↔ [false] <:+ w
  rw [hacc w false]
  simp

public theorem sigStarADSA_isMinimal : sigStarADSA.IsMinimal := by
  classical
  rw [DSA.isMinimal_iff]
  intro Q' _ B hB
  rw [sigStarADSA_totalSize]
  rw [sigStarADSA_language] at hB
  have hnil : ([] : List Bool) ∉ sigStarALang := by
    rintro ⟨p, hp⟩; have := congrArg List.length hp; simp at this
  have hinit_na : B.init ∉ B.accept := fun h => by
    have : ([] : List Bool) ∈ B.language := by
      rw [DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_nil]; exact h
    rw [hB] at this; exact hnil this
  have hf_mem : ([false] : List Bool) ∈ B.AcceptsFrom B.init := by
    rw [← DSA.language_eq_acceptsFrom_init, hB]; exact List.suffix_refl _
  have hno1 : ¬ B.HasNoMovePrefix B.init [false] := fun hno => by
    rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hf_mem
    exact hinit_na hf_mem.2
  rw [DSA.hasNoMovePrefix_iff_no_move] at hno1; push Not at hno1
  obtain ⟨w₁, hw₁p, t₁, hsrc₁, hm₁⟩ := hno1
  obtain ⟨w₂, hw₁₂⟩ := hw₁p
  have hw1_eq : w₁ = [false] ∧ w₂ = [] := by
    rcases w₁ with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact False.elim (hm₁.ne_nil rfl)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw₁₂
      exact ⟨congrArg (fun c => [c]) hw₁₂.1, hw₁₂.2⟩
    · have := congrArg List.length hw₁₂; simp at this
  obtain ⟨rfl, rfl⟩ := hw1_eq
  rw [show ([false] : List Bool) = [false] ++ [] from rfl,
    DSA.mem_acceptsFrom_of_isMove hsrc₁ hm₁, DSA.mem_acceptsFrom_nil] at hf_mem
  have hq₁_ne : t₁.dst ≠ B.init := fun h => hinit_na (h ▸ hf_mem)
  have hcardQ : 2 ≤ Fintype.card Q' := by
    let S : Finset Q' := {B.init, t₁.dst}
    have := Finset.card_le_univ S; rw [Finset.card_pair hq₁_ne.symm] at this; exact this
  -- Also `[false, false] ∈ B.language` forces at least one outgoing transition `t₂` from `t₁.dst`!
  have hff_mem : ([false, false] : List Bool) ∈ B.AcceptsFrom B.init := by
    rw [← DSA.language_eq_acceptsFrom_init, hB]; exact ⟨[false], rfl⟩
  rw [show ([false, false] : List Bool) = [false] ++ [false] from rfl,
    DSA.mem_acceptsFrom_of_isMove hsrc₁ hm₁] at hff_mem
  have hno2 : ¬ B.HasNoMovePrefix t₁.dst [false] := fun hno => by
    rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hno] at hff_mem
    cases hff_mem.1
  rw [DSA.hasNoMovePrefix_iff_no_move] at hno2; push Not at hno2
  obtain ⟨_, _, t₂, hsrc₂, hm₂⟩ := hno2
  have ht₁₂ : t₁ ≠ t₂ := fun h =>
    hq₁_ne (hsrc₂.symm.trans ((congrArg Transition.src h).symm.trans hsrc₁))
  let T : Finset (Transition Bool Q') := {t₁, t₂}
  have hTsub : T ⊆ B.transitions := by
    intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hm₁.mem_transitions
    · exact hm₂.mem_transitions
  have hTcard : T.card = 2 := Finset.card_pair ht₁₂
  have hTsum : 2 ≤ ∑ t ∈ T, t.label.length := by
    calc 2 = ∑ _t ∈ T, 1 := by simp [hTcard]
      _ ≤ ∑ t ∈ T, t.label.length := Finset.sum_le_sum fun t ht =>
          List.length_pos_iff.2 (B.nonempty_label t (hTsub ht))
  have hcardT := Finset.card_le_card hTsub
  have hsumT := Finset.sum_le_sum_of_subset
    (f := fun t : Transition Bool Q' => t.label.length) hTsub
  rw [DSA.totalSize_eq]; omega

public theorem sigStarADSA_isMinimalStrong : sigStarADSA.IsMinimalStrong :=
  DSA.IsMinimalStrong.of_isMinimal sigStarADSA_isStronglyDeterministic sigStarADSA_isMinimal

public theorem sigStarACanonicalDFA_accepts : sigStarACanonicalDFA.accepts = sigStarALang := by
  ext w
  rw [DFA.mem_accepts]
  change sigStarACanonicalDFA.evalFrom false w = true ↔ [false] <:+ w
  induction w using List.reverseRecOn with
  | nil =>
    rw [DFA.evalFrom_nil]
    constructor
    · intro h; cases h
    · rintro ⟨p, hp⟩; have := congrArg List.length hp; simp at this
  | append_singleton w' a _ =>
    rw [DFA.evalFrom_append_singleton]
    cases a
    · simp [sigStarACanonicalDFA]
    · simp only [sigStarACanonicalDFA, Bool.false_eq_true, false_iff]
      rintro ⟨p, hp⟩
      have := List.append_inj_right' hp rfl
      cases this

/-- **Refutation of Lemma `lem:sdsa-equivalent-states` (copy-state clause)**:
For the minimal sDSA `sigStarADSA` (`Σ* a`), `.copy true` is reachable from `start` in
`sigStarADSA.trackingDFA`, `.copy true ≠ .dsa false`, and yet `.copy true` and `.dsa false` have
the exact same residual language `Σ* a`. -/
public theorem sdsa_trackingDFA_dsa_equiv_copy_counterexample :
    sigStarADSA.IsMinimalStrong ∧
    (∃ w : List Bool, sigStarADSA.trackingDFA.eval w = .copy true) ∧
    (DSA.TrackingState.copy true : DSA.TrackingState sigStarADSA) ≠ .dsa false ∧
    sigStarADSA.trackingDFA.acceptsFrom (.copy true) =
      sigStarADSA.trackingDFA.acceptsFrom (.dsa false) := by
  have hno_true : ∀ u ∈ sigStarADSA.out true, ¬ (u <:+ [true]) := by
    intro u hu hsu
    obtain ⟨d, hd⟩ := DSA.mem_out.1 hu
    simp only [sigStarADSA, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq] at hd
    rcases hd with ⟨h, _, _⟩ | ⟨_, rfl, _⟩
    · cases h
    · obtain ⟨p, hp⟩ := hsu
      have := congrArg List.reverse hp
      simp at this
  have hlong_true : IsLongestSuffixIn (sigStarADSA.outProperPrefixes true) [] [true] := by
    refine ⟨sigStarADSA.nil_mem_outProperPrefixes true, List.nil_suffix, ?_⟩
    intro γ hγ _
    rcases DSA.mem_outProperPrefixes_iff.1 hγ with rfl | ⟨u, hu, hpref, hne⟩
    · exact le_refl 0
    · obtain ⟨d, hd⟩ := DSA.mem_out.1 hu
      simp only [sigStarADSA, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq] at hd
      rcases hd with ⟨h, _, _⟩ | ⟨_, rfl, _⟩
      · cases h
      · have hlt : γ.length < 1 :=
          Nat.lt_of_le_of_ne hpref.length_le
            (fun h => hne (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl _) h))
        omega
  have hstep_dsa_true : sigStarADSA.trackingDFA.step (.dsa true) true = .copy true := by
    have h := DSA.trackingDFA_step_of_no_out_nil (s := .dsa true) (a := true)
      (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa,
        List.nil_append] using hno_true)
      (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa,
        List.nil_append] using hlong_true)
    simpa only [DSA.TrackingState.state_dsa] using h
  have hstep_copy_true : sigStarADSA.trackingDFA.step (.copy true) true = .copy true := by
    have h := DSA.trackingDFA_step_of_no_out_nil (s := .copy true) (a := true)
      (by simpa only [DSA.TrackingState.state_copy, DSA.TrackingState.word_copy,
        List.nil_append] using hno_true)
      (by simpa only [DSA.TrackingState.state_copy, DSA.TrackingState.word_copy,
        List.nil_append] using hlong_true)
    simpa only [DSA.TrackingState.state_copy] using h
  refine ⟨sigStarADSA_isMinimalStrong, ?_, (fun h => by cases h), ?_⟩
  · -- Witness `w = [false, true]`: `dsa false --false--> dsa true --true--> copy true`!
    refine ⟨[false, true], ?_⟩
    change sigStarADSA.trackingDFA.evalFrom sigStarADSA.trackingDFA.start [false, true] = .copy true
    rw [DSA.trackingDFA_start, DFA.evalFrom_cons, DFA.evalFrom_singleton]
    have h1 : sigStarADSA.trackingDFA.step (.dsa false) false = .dsa true := by
      have ht : (⟨false, [false], true⟩ : Transition Bool Bool) ∈ sigStarADSA.transitions :=
        Finset.mem_insert_self _ _
      have hlong : IsLongestSuffixIn (sigStarADSA.out false) [false] [false] :=
        ⟨DSA.mem_out.2 ⟨true, ht⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩
      exact DSA.trackingDFA_step_of_mem_out (s := .dsa false) (a := false)
        (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa,
          List.nil_append] using hlong)
        (by simpa only [DSA.TrackingState.state_dsa] using ht)
    change sigStarADSA.trackingDFA.step (sigStarADSA.trackingDFA.step (.dsa false) false) true = _
    rw [h1, hstep_dsa_true]
  · -- Show both `.copy true` and `.dsa false` have identical residual language `Σ* a`.
    have hstep_copy_false : sigStarADSA.trackingDFA.step (.copy true) false = .dsa true := by
      have ht1 : (⟨true, [false], true⟩ : Transition Bool Bool) ∈ sigStarADSA.transitions :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact DSA.trackingDFA_step_of_mem_out (s := .copy true) (a := false)
        (by simpa only [DSA.TrackingState.state_copy, DSA.TrackingState.word_copy,
          List.nil_append] using (⟨DSA.mem_out.2 ⟨true, ht1⟩, List.suffix_refl _,
          fun _ _ hl => hl.length_le⟩ : IsLongestSuffixIn (sigStarADSA.out true) [false] [false]))
        (by simpa only [DSA.TrackingState.state_copy] using ht1)
    have hstep_dsa_false : sigStarADSA.trackingDFA.step (.dsa true) false = .dsa true := by
      have ht1 : (⟨true, [false], true⟩ : Transition Bool Bool) ∈ sigStarADSA.transitions :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact DSA.trackingDFA_step_of_mem_out (s := .dsa true) (a := false)
        (by simpa only [DSA.TrackingState.state_dsa, DSA.TrackingState.word_dsa,
          List.nil_append] using (⟨DSA.mem_out.2 ⟨true, ht1⟩, List.suffix_refl _,
          fun _ _ hl => hl.length_le⟩ : IsLongestSuffixIn (sigStarADSA.out true) [false] [false]))
        (by simpa only [DSA.TrackingState.state_dsa] using ht1)
    have heval_copy : ∀ w : List Bool,
        sigStarADSA.trackingDFA.evalFrom (.copy true) w =
          if [false] <:+ w then .dsa true else .copy true := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        rw [DFA.evalFrom_nil]
        have hnot : ¬ ([false] <:+ ([] : List Bool)) := by
          rintro ⟨p, hp⟩; have := congrArg List.length hp; simp at this
        simp [hnot]
      | append_singleton w' a ih =>
        rw [DFA.evalFrom_append_singleton, ih]
        cases a
        · have hsuf : [false] <:+ w' ++ [false] := ⟨w', rfl⟩
          simp only [hsuf, ↓reduceIte]
          split_ifs
          · exact hstep_dsa_false
          · exact hstep_copy_false
        · have hnot : ¬ ([false] <:+ w' ++ [true]) := by
            rintro ⟨p, hp⟩; have := List.append_inj_right' hp rfl; cases this
          simp only [hnot, ↓reduceIte]
          split_ifs
          · exact hstep_dsa_true
          · exact hstep_copy_true
    ext w
    rw [DFA.mem_acceptsFrom, heval_copy, DSA.mem_trackingDFA_accept, DSA.trackingDFA_acceptsFrom]
    have hinit : sigStarADSA.AcceptsFrom false = sigStarALang := by
      rw [show (false : Bool) = sigStarADSA.init from rfl, ← DSA.language_eq_acceptsFrom_init,
        sigStarADSA_language]
    rw [hinit]
    change (∃ q ∈ sigStarADSA.accept,
      (if [false] <:+ w then DSA.TrackingState.dsa true else DSA.TrackingState.copy true) =
        DSA.TrackingState.dsa q) ↔ [false] <:+ w
    split_ifs with hsuf
    · exact ⟨fun _ => hsuf, fun _ => ⟨true, rfl, rfl⟩⟩
    · constructor
      · rintro ⟨_, _, h⟩; cases h
      · intro h; exact False.elim (hsuf h)

private theorem sigStarALang_dfa_card_ge_two {Q' : Type*} [Fintype Q'] (M : DFA Bool Q')
    (hM : M.accepts = sigStarADSA.language) : 2 ≤ Fintype.card Q' := by
  classical
  rw [sigStarADSA_language] at hM
  have h0 : ([] : List Bool) ∉ M.accepts := by
    rw [hM]; rintro ⟨p, hp⟩; have := congrArg List.length hp; simp at this
  have h1 : ([false] : List Bool) ∈ M.accepts := by rw [hM]; exact List.suffix_refl _
  have hne : M.start ≠ M.eval [false] := fun heq => by
    rw [DFA.mem_accepts] at h0 h1
    exact h0 (by simpa only [DFA.eval_nil, heq] using h1)
  let T : Finset Q' := {M.start, M.eval [false]}
  have := Finset.card_le_univ T
  rw [Finset.card_pair hne] at this
  exact this

/-- **Refutation of Section 6 Theorem (line 2303)** (*"Every minimal sDSA for a language `L`
can be derived from the canonical DFA for `L`"*):
For `L = Σ* a` over `Bool`, `sigStarADSA` is a minimal sDSA (and minimal DSA, satisfying even the
literal sDSA syntax), `sigStarACanonicalDFA` is a 2-state minimal complete DFA for `L`, and yet for
EVERY minimal complete DFA `M` recognizing `L` and EVERY state subset `S`, `sigStarADSA` CANNOT be
derived from `M` using `S`. -/
public theorem not_every_minimal_sdsa_derivable_from_canonical_dfa :
    sigStarADSA.IsMinimalStrong ∧
    sigStarADSA.IsMinimal ∧
    sigStarACanonicalDFA.accepts = sigStarADSA.language ∧
    (∀ {Q' : Type*} [Fintype Q'] (M : DFA Bool Q'),
      M.accepts = sigStarADSA.language → 2 ≤ Fintype.card Q') ∧
    ∀ {Q' : Type*} [Fintype Q'] (M : DFA Bool Q'),
      M.accepts = sigStarADSA.language →
      (∀ {Q'' : Type} [Fintype Q''] (M' : DFA Bool Q''),
        M'.accepts = sigStarADSA.language → Fintype.card Q' ≤ Fintype.card Q'') →
      ∀ (S : Set Q'), ¬ IsDerivedFrom M S sigStarADSA := by
  classical
  refine ⟨sigStarADSA_isMinimalStrong, sigStarADSA_isMinimal,
    sigStarACanonicalDFA_accepts.trans sigStarADSA_language.symm,
    fun M hM => sigStarALang_dfa_card_ge_two M hM, ?_⟩
  intro Q' _ M hM hMmin S hder
  rw [isDerivedFrom_iff] at hder
  obtain ⟨hst, ⟨iso⟩⟩ := hder
  have hcard_le2 : Fintype.card Q' ≤ 2 := by
    have := hMmin sigStarACanonicalDFA
      (sigStarACanonicalDFA_accepts.trans sigStarADSA_language.symm)
    simpa [Fintype.card_bool] using this
  have hcard2 : Fintype.card Q' = 2 :=
    Nat.le_antisymm hcard_le2 (sigStarALang_dfa_card_ge_two M hM)
  rw [sigStarADSA_language] at hM
  let q₀ := M.start
  let q₁ := M.eval [false]
  have hq0_na : q₀ ∉ M.accept := fun h => by
    have : ([] : List Bool) ∈ M.accepts := h
    rw [hM] at this; obtain ⟨p, hp⟩ := this; have := congrArg List.length hp; simp at this
  have hq1_acc : q₁ ∈ M.accept := by
    have : ([false] : List Bool) ∈ M.accepts := by rw [hM]; exact List.suffix_refl _
    exact this
  have hq01 : q₀ ≠ q₁ := fun h => hq0_na (h ▸ hq1_acc)
  -- Since `|Q'| = 2`, `Q' = {q₀, q₁}`, so `S = Set.univ`!
  have hQ_eq : ∀ q : Q', q = q₀ ∨ q = q₁ := by
    intro q
    by_contra hnot; push Not at hnot
    let T : Finset Q' := {q, q₀, q₁}
    have hcardT : T.card = 3 := by simp [T, hnot.1, hnot.2, hq01]
    have := Finset.card_le_univ T; omega
  have hstep_q0_a : M.step q₀ false = q₁ := by
    change M.evalFrom M.start [false] = M.eval [false]; rfl
  have hstep_q1_a : M.step q₁ false = q₁ := by
    have hacc : ([false, false] : List Bool) ∈ M.accepts := by rw [hM]; exact ⟨[false], rfl⟩
    rw [DFA.mem_accepts] at hacc
    change M.step q₁ false ∈ M.accept at hacc
    rcases hQ_eq (M.step q₁ false) with h | h
    · exact False.elim (hq0_na (h ▸ hacc))
    · exact h
  have hstep_q1_b : M.step q₁ true = q₀ := by
    have hna : ([false, true] : List Bool) ∉ M.accepts := by
      rw [hM]; rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
    rw [DFA.mem_accepts] at hna
    change M.step q₁ true ∉ M.accept at hna
    rcases hQ_eq (M.step q₁ true) with h | h
    · exact h
    · exact False.elim (hna (by rw [h]; exact hq1_acc))
  -- Three distinct length-1 edges survive in `derivedDSA M S hst`!
  let s₀ : S := ⟨q₀, hst.start_mem⟩
  let s₁ : S := ⟨q₁, hst.accept_sub hq1_acc⟩
  have hs01 : s₀ ≠ s₁ := fun h => hq01 (congrArg Subtype.val h)
  let t1 : Transition Bool S := ⟨s₀, [false], s₁⟩
  let t2 : Transition Bool S := ⟨s₁, [false], s₁⟩
  let t3 : Transition Bool S := ⟨s₁, [true], s₀⟩
  have ht1 : t1 ∈ (derivedDSA M S hst).transitions := by
    rw [derivedDSA_eq]
    exact DSA.mem_removeAllUselessTransitions_of_length_one
      ((mem_inducedDSA_transitions _ _ _ _).2
        (by
          change IsSimpleWord M S q₀ q₁ [false]
          rw [← hstep_q0_a]; exact isSimpleWord_singleton M S q₀ false)) rfl (Or.inl hs01)
  have ht2 : t2 ∈ (derivedDSA M S hst).transitions := by
    rw [derivedDSA_eq]
    exact DSA.mem_removeAllUselessTransitions_of_length_one
      ((mem_inducedDSA_transitions _ _ _ _).2
        (by
          change IsSimpleWord M S q₁ q₁ [false]
          exact Eq.subst (motive := fun x => IsSimpleWord M S q₁ x [false]) hstep_q1_a
            (isSimpleWord_singleton M S q₁ false))) rfl
      (Or.inr ((mem_inducedDSA_accept ..).2 hq1_acc))
  have ht3 : t3 ∈ (derivedDSA M S hst).transitions := by
    rw [derivedDSA_eq]
    exact DSA.mem_removeAllUselessTransitions_of_length_one
      ((mem_inducedDSA_transitions _ _ _ _).2
        (by
          change IsSimpleWord M S q₁ q₀ [true]
          rw [← hstep_q1_b]; exact isSimpleWord_singleton M S q₁ true)) rfl (Or.inl hs01.symm)
  have h12 : t1 ≠ t2 := fun h => hs01 (congrArg Transition.src h)
  have h13 : t1 ≠ t3 := fun h => hs01 (congrArg Transition.src h)
  have h23 : t2 ≠ t3 := fun h => hs01 (congrArg Transition.dst h).symm
  let T : Finset (Transition Bool S) := {t1, t2, t3}
  have hTsub : T ⊆ (derivedDSA M S hst).transitions := by
    intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hcard_ge3 : 3 ≤ (derivedDSA M S hst).transitions.card := by
    have hTcard : T.card = 3 := by simp [T, h12, h13, h23]
    exact hTcard ▸ Finset.card_le_card hTsub
  -- Yet `sigStarADSA` is isomorphic to `derivedDSA M S hst` and has only `2` transitions!
  have htotal_eq := iso.totalSize_eq
  rw [sigStarADSA_totalSize, DSA.totalSize_eq] at htotal_eq
  have hcardS : 2 ≤ Fintype.card S := by
    let U : Finset S := {s₀, s₁}
    have := Finset.card_le_univ U; rw [Finset.card_pair hs01] at this; exact this
  have hsum_ge3 : 3 ≤ ∑ t ∈ (derivedDSA M S hst).transitions, t.label.length := by
    calc 3 ≤ (derivedDSA M S hst).transitions.card := hcard_ge3
      _ = ∑ _t ∈ (derivedDSA M S hst).transitions, 1 := by simp
      _ ≤ ∑ t ∈ (derivedDSA M S hst).transitions, t.label.length :=
          Finset.sum_le_sum fun t ht =>
            List.length_pos_iff.2 ((derivedDSA M S hst).nonempty_label t ht)
  omega

end Papers.arxiv_2505_09353
