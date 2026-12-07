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

public import Papers.arxiv_2505_09353.SuffixTracking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Useless Transitions and Derived DSAs

This module formalizes Section 4.2 of Keerthan, Srivathsan, Venkatesh, and Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- **Definition `def:useless-transitions`**:
  - `DSA.IsBiggerSuffixTrans` and `DSA.IsUselessBiggerSuffixTrans`,
  - `DSA.IsUselessSelfLoop`,
  - `DSA.HasNoUselessTransitions`.
- **Lemma `lem:bigger-suffix-transitions-useless`** (`removeUselessBiggerSuffix_language_eq`):
  removing a useless bigger-suffix-transition preserves the language (and is order-independent:
  `isUselessBiggerSuffixTrans_removeTransition_iff` and `removeAllUselessBiggerSuffix_language_eq`).
- **Lemma `lem:removable-self-loop-useless`** (`removeUselessSelfLoop_language_eq`): removing a
  useless self-loop from a well-formed DSA preserves the language, well-formedness, and absence of
  useless bigger-suffix-transitions.
- **Definition `def:derived-dsa`** (`derivedDSA`, `IsDerivedFrom`) and the **Section 4.2 Theorem**
  (`derivedDSA_language_eq`, `isDerivedFrom_language_eq`): every DSA derived from a complete DFA
  `M` using a suffix-tracking set `S` is language-equivalent to `M`.
-/

public section

namespace Papers.arxiv_2505_09353

universe u v w

namespace DSA

variable {α : Type u} {Q : Type v}

/-! ### Removing a Single Transition -/

/-- Remove a single transition `t` from a DSA `A`. -/
public noncomputable def removeTransition (A : DSA α Q) (t : Transition α Q) : DSA α Q where
  init := A.init
  accept := A.accept
  transitions := by
    classical
    exact A.transitions.erase t
  nonempty_label := by
    classical
    intro s hs
    exact A.nonempty_label s (Finset.mem_of_mem_erase hs)
  deterministic := by
    classical
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    exact A.deterministic t₁ (Finset.mem_of_mem_erase ht₁) t₂
      (Finset.mem_of_mem_erase ht₂) hsrc hlbl

public theorem removeTransition_init (A : DSA α Q) (t : Transition α Q) :
    (A.removeTransition t).init = A.init := by
  rfl

public theorem removeTransition_accept (A : DSA α Q) (t : Transition α Q) :
    (A.removeTransition t).accept = A.accept := by
  rfl

public theorem mem_removeTransition_transitions {A : DSA α Q} {t s : Transition α Q} :
    s ∈ (A.removeTransition t).transitions ↔ s ≠ t ∧ s ∈ A.transitions := by
  classical
  dsimp only [removeTransition]
  exact Finset.mem_erase

public theorem removeTransition_transitions_subset (A : DSA α Q) (t : Transition α Q) :
    (A.removeTransition t).transitions ⊆ A.transitions := by
  intro s hs
  exact (mem_removeTransition_transitions.1 hs).2

public theorem removeTransition_out_subset (A : DSA α Q) (t : Transition α Q) (q : Q) :
    (A.removeTransition t).out q ⊆ A.out q := by
  intro l hl
  obtain ⟨r, hr⟩ := DSA.mem_out.1 hl
  exact DSA.mem_out.2 ⟨r, removeTransition_transitions_subset A t hr⟩

public theorem mem_removeTransition_out_iff {A : DSA α Q} {t : Transition α Q}
    (ht : t ∈ A.transitions) {q : Q} {l : List α} :
    l ∈ (A.removeTransition t).out q ↔ l ∈ A.out q ∧ ¬ (q = t.src ∧ l = t.label) := by
  constructor
  · intro hl
    obtain ⟨r, hr⟩ := DSA.mem_out.1 hl
    obtain ⟨hne, hmem⟩ := mem_removeTransition_transitions.1 hr
    refine ⟨DSA.mem_out.2 ⟨r, hmem⟩, ?_⟩
    rintro ⟨hq, hlbl⟩
    have hdst : r = t.dst := A.deterministic ⟨q, l, r⟩ hmem t ht hq hlbl
    exact hne (Transition.ext hq hlbl hdst)
  · rintro ⟨hl, hnot⟩
    obtain ⟨r, hr⟩ := DSA.mem_out.1 hl
    refine DSA.mem_out.2 ⟨r, mem_removeTransition_transitions.2 ⟨?_, hr⟩⟩
    intro heq
    exact hnot ⟨congrArg Transition.src heq, congrArg Transition.label heq⟩

public theorem removeTransition_isWellFormed {A : DSA α Q} (hwf : A.IsWellFormed)
    (t : Transition α Q) : (A.removeTransition t).IsWellFormed := by
  rw [isWellFormed_iff] at hwf ⊢
  intro q u hu v hv v' hpref hne
  exact hwf q u (removeTransition_out_subset A t q hu)
    v (removeTransition_out_subset A t q hv) v' hpref hne

public theorem removeTransition_totalSize_lt [Fintype Q] {A : DSA α Q} {t : Transition α Q}
    (ht : t ∈ A.transitions) : (A.removeTransition t).totalSize < A.totalSize := by
  classical
  rw [totalSize_eq, totalSize_eq]
  have hcard : (A.removeTransition t).transitions.card < A.transitions.card := by
    dsimp only [removeTransition]
    exact Finset.card_erase_lt_of_mem ht
  have hsum : ∑ s ∈ (A.removeTransition t).transitions, s.label.length ≤
      ∑ s ∈ A.transitions, s.label.length :=
    Finset.sum_le_sum_of_subset (removeTransition_transitions_subset A t)
  omega

/-- Helper: removing a transition at another state preserves moves from `q`. -/
private theorem isMove_removeTransition_iff_of_src_ne {A : DSA α Q} {t s : Transition α Q}
    {w : List α} (hne : s.src ≠ t.src) :
    (A.removeTransition t).IsMove s w ↔ A.IsMove s w := by
  have hout : (A.removeTransition t).out s.src = A.out s.src := by
    ext l
    constructor
    · exact fun h => removeTransition_out_subset A t s.src h
    · intro h
      obtain ⟨r, hr⟩ := DSA.mem_out.1 h
      refine DSA.mem_out.2 ⟨r, mem_removeTransition_transitions.2 ⟨?_, hr⟩⟩
      intro heq
      cases heq
      exact hne rfl
  constructor
  · intro hm
    refine ⟨removeTransition_transitions_subset A t hm.mem_transitions, ?_, ?_⟩
    · simpa only [hout] using hm.longest
    · simpa only [hout] using hm.no_proper_prefix
  · intro hm
    refine ⟨mem_removeTransition_transitions.2 ⟨fun heq => hne (congrArg Transition.src heq),
      hm.mem_transitions⟩, ?_, ?_⟩
    · simpa only [hout] using hm.longest
    · simpa only [hout] using hm.no_proper_prefix

/-! ### Useless Bigger-Suffix-Transitions (Definition `def:useless-transitions`) -/

/-- **Definition `def:useless-transitions` (bigger-suffix-transition)**: `t = (q, u, q')` is a
bigger-suffix-transition if there is another transition `(q, v, q')` with `v <:+ u`. -/
public def IsBiggerSuffixTrans (A : DSA α Q) (t : Transition α Q) : Prop :=
  t ∈ A.transitions ∧
    ∃ t' ∈ A.transitions, t'.src = t.src ∧ t'.dst = t.dst ∧
      t'.label ≠ t.label ∧ t'.label <:+ t.label

/-- **Definition `def:useless-transitions` (useless bigger-suffix-transition)**: `t = (q, u, q')`
is a useless bigger-suffix-transition if there exists another transition `t' = (q, v, q')` with
`v <:+ u` and no intervening transition `(q, γ, q'')` with `q'' ≠ q'` and `v <:+ γ <:+ u`. -/
public def IsUselessBiggerSuffixTrans (A : DSA α Q) (t : Transition α Q) : Prop :=
  t ∈ A.transitions ∧
    ∃ t' ∈ A.transitions, t'.src = t.src ∧ t'.dst = t.dst ∧
      t'.label ≠ t.label ∧ t'.label <:+ t.label ∧
      ∀ t'' ∈ A.transitions, t''.src = t.src →
        t'.label <:+ t''.label → t''.label <:+ t.label → t''.dst = t.dst

public theorem isUselessBiggerSuffixTrans_iff {A : DSA α Q} {t : Transition α Q} :
    A.IsUselessBiggerSuffixTrans t ↔
      t ∈ A.transitions ∧
      ∃ t' ∈ A.transitions, t'.src = t.src ∧ t'.dst = t.dst ∧
        t'.label ≠ t.label ∧ t'.label <:+ t.label ∧
        ∀ t'' ∈ A.transitions, t''.src = t.src →
          t'.label <:+ t''.label → t''.label <:+ t.label → t''.dst = t.dst :=
  Iff.rfl

/-- Characterization: `t` is a useless bigger-suffix-transition iff among all proper suffixes of
`t.label` in `A.out t.src`, there is a longest one `t_max` and it has the same target `t.dst`. -/
public theorem isUselessBiggerSuffixTrans_iff_longest_proper_suffix {A : DSA α Q}
    {t : Transition α Q} (ht : t ∈ A.transitions) :
    A.IsUselessBiggerSuffixTrans t ↔
      ∃ t_max ∈ A.transitions, t_max.src = t.src ∧ t_max.dst = t.dst ∧
        t_max.label ≠ t.label ∧ t_max.label <:+ t.label ∧
        ∀ s ∈ A.transitions, s.src = t.src → s.label ≠ t.label → s.label <:+ t.label →
          s.label.length ≤ t_max.label.length := by
  classical
  constructor
  · rintro ⟨_, t', ht', hsrc', hdst', hne', hsuf', hno⟩
    let S : Finset (Transition α Q) :=
      A.transitions.filter fun s => s.src = t.src ∧ s.label ≠ t.label ∧ s.label <:+ t.label
    have hSne : S.Nonempty := ⟨t', Finset.mem_filter.2 ⟨ht', hsrc', hne', hsuf'⟩⟩
    obtain ⟨t_max, ht_max, hmax⟩ := S.exists_max_image (fun s => s.label.length) hSne
    obtain ⟨htmax_mem, htmax_src, htmax_ne, htmax_suf⟩ := Finset.mem_filter.1 ht_max
    have hle : t'.label.length ≤ t_max.label.length :=
      hmax t' (Finset.mem_filter.2 ⟨ht', hsrc', hne', hsuf'⟩)
    have ht'_suf_max : t'.label <:+ t_max.label :=
      isSuffix_of_isSuffix_of_length_le hsuf' htmax_suf hle
    have hdst_max : t_max.dst = t.dst :=
      hno t_max htmax_mem htmax_src ht'_suf_max htmax_suf
    refine ⟨t_max, htmax_mem, htmax_src, hdst_max, htmax_ne, htmax_suf, ?_⟩
    intro s hs hsrc hne hsuf
    exact hmax s (Finset.mem_filter.2 ⟨hs, hsrc, hne, hsuf⟩)
  · rintro ⟨t_max, htmax, hsrc, hdst, hne, hsuf, hmax⟩
    refine ⟨ht, t_max, htmax, hsrc, hdst, hne, hsuf, ?_⟩
    intro t'' ht'' hsrc'' h1 h2
    by_cases heq : t''.label = t.label
    · exact A.deterministic t'' ht'' t ht hsrc'' heq
    · have hle := hmax t'' ht'' hsrc'' heq h2
      have hge := h1.length_le
      have heql : t''.label = t_max.label :=
        eq_of_isSuffix_of_length_eq h2 hsuf (Nat.le_antisymm hle hge)
      exact (A.deterministic t'' ht'' t_max htmax (hsrc''.trans hsrc.symm) heql).trans hdst

/-- **Lemma `lem:bigger-suffix-transitions-useless`**: Removing a useless bigger-suffix-transition
preserves acceptance from every state, hence preserves the language of `A`. -/
public theorem removeUselessBiggerSuffix_acceptsFrom_eq {A : DSA α Q} {t : Transition α Q}
    (hu : A.IsUselessBiggerSuffixTrans t) (p : Q) (w : List α) :
    w ∈ (A.removeTransition t).AcceptsFrom p ↔ w ∈ A.AcceptsFrom p := by
  have ht : t ∈ A.transitions := hu.1
  obtain ⟨t_max, htmax, hsrc_m, hdst_m, hne_m, hsuf_m, hmax_m⟩ :=
    (isUselessBiggerSuffixTrans_iff_longest_proper_suffix ht).1 hu
  let A' := A.removeTransition t
  have htmax' : t_max ∈ A'.transitions :=
    mem_removeTransition_transitions.2
      ⟨fun heq => hne_m (congrArg Transition.label heq), htmax⟩
  -- Key move correspondence: moves in `A` and `A'` consume the exact same prefix and land in the
  -- exact same target state!
  have hmove_fwd : ∀ {s : Transition α Q} {u : List α}, A.IsMove s u →
      ∃ s', s'.src = s.src ∧ s'.dst = s.dst ∧ A'.IsMove s' u := by
    intro s u hm
    by_cases hst : s = t
    · rw [hst] at hm ⊢
      refine ⟨t_max, hsrc_m, hdst_m, htmax', ⟨DSA.mem_out.2 ⟨t_max.dst, htmax'⟩,
        hsuf_m.trans hm.longest.isSuffix, ?_⟩, ?_⟩
      · intro l hl hlu
        obtain ⟨hlin, hnot⟩ := (mem_removeTransition_out_iff ht).1 hl
        have hlen := hm.longest.le_length l (hsrc_m ▸ hlin) hlu
        have hlsuf : l <:+ t.label :=
          isSuffix_of_isSuffix_of_length_le hlu hm.longest.isSuffix hlen
        have hlne : l ≠ t.label := fun heq => hnot ⟨hsrc_m, heq⟩
        obtain ⟨r, hr⟩ := DSA.mem_out.1 hlin
        exact hmax_m ⟨t_max.src, l, r⟩ hr hsrc_m hlne hlsuf
      · intro pre hpre hne l hl hlp
        exact hm.no_proper_prefix pre hpre hne l
          (hsrc_m ▸ removeTransition_out_subset A t t_max.src hl) hlp
    · refine ⟨s, rfl, rfl, mem_removeTransition_transitions.2 ⟨hst, hm.mem_transitions⟩,
        ⟨DSA.mem_out.2 ⟨s.dst, mem_removeTransition_transitions.2 ⟨hst, hm.mem_transitions⟩⟩,
          hm.longest.isSuffix, fun l hl hlu =>
            hm.longest.le_length l (removeTransition_out_subset A t s.src hl) hlu⟩,
        fun pre hpre hne l hl hlp =>
          hm.no_proper_prefix pre hpre hne l (removeTransition_out_subset A t s.src hl) hlp⟩
  have hmove_bwd : ∀ {s : Transition α Q} {u : List α}, A'.IsMove s u →
      ∃ s', s'.src = s.src ∧ s'.dst = s.dst ∧ A.IsMove s' u := by
    intro s u hm
    have hs_mem : s ∈ A.transitions := removeTransition_transitions_subset A t hm.mem_transitions
    have hnopref : ∀ pre, pre <+: u → pre ≠ u → ∀ l ∈ A.out s.src, ¬ (l <:+ pre) := by
      intro pre hpre hne l hl hlp
      by_cases hmatch : s.src = t.src ∧ l = t.label
      · obtain ⟨hsrc_eq, hlbl_eq⟩ := hmatch
        have hm_out : t_max.label ∈ A'.out s.src := by
          rw [hsrc_eq, ← hsrc_m]
          exact DSA.mem_out.2 ⟨t_max.dst, htmax'⟩
        exact hm.no_proper_prefix pre hpre hne t_max.label hm_out
          (hsuf_m.trans (hlbl_eq ▸ hlp))
      · exact hm.no_proper_prefix pre hpre hne l
          ((mem_removeTransition_out_iff ht).2 ⟨hl, hmatch⟩) hlp
    by_cases hcase : s.src = t.src ∧ t.label <:+ u
    · obtain ⟨hsrc_eq, htu⟩ := hcase
      -- Since `t.label <:+ u`, also `t_max.label <:+ u`, so `s.label` has length `≥ t_max.label`.
      -- Could `s.label` be strictly longer than `t.label`?
      by_cases hgt : t.label.length < s.label.length
      · -- `s` beats `t` as longest suffix of `u`!
        refine ⟨s, rfl, rfl, hs_mem, ⟨DSA.mem_out.2 ⟨s.dst, hs_mem⟩, hm.longest.isSuffix, ?_⟩,
          hnopref⟩
        intro l hl hlu
        by_cases hlt : l = t.label
        · rw [hlt]; omega
        · exact hm.longest.le_length l
            ((mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩) hlu
      · -- `s.label.length ≤ t.label.length`, so `s.label <:+ t.label` with `s.label ≠ t.label`.
        -- Also `t_max.label <:+ u` gives `t_max.label.length ≤ s.label.length`, hence `s = t_max`!
        have hsne : s.label ≠ t.label := by
          intro hlbl
          have hdst := A.deterministic s hs_mem t ht hsrc_eq hlbl
          exact (mem_removeTransition_transitions.1 hm.mem_transitions).1
            (Transition.ext hsrc_eq hlbl hdst)
        have hssuf : s.label <:+ t.label :=
          isSuffix_of_isSuffix_of_length_le hm.longest.isSuffix htu (by omega)
        have hle1 : s.label.length ≤ t_max.label.length := hmax_m s hs_mem hsrc_eq hsne hssuf
        have hle2 : t_max.label.length ≤ s.label.length := by
          have hm_out : t_max.label ∈ A'.out s.src := by
            rw [hsrc_eq, ← hsrc_m]
            exact DSA.mem_out.2 ⟨t_max.dst, htmax'⟩
          exact hm.longest.le_length t_max.label hm_out (hsuf_m.trans htu)
        have hlbl_eq : s.label = t_max.label :=
          eq_of_isSuffix_of_length_eq hssuf hsuf_m (Nat.le_antisymm hle1 hle2)
        have hdst_eq : s.dst = t.dst :=
          (A.deterministic s hs_mem t_max htmax (hsrc_eq.trans hsrc_m.symm) hlbl_eq).trans hdst_m
        refine ⟨t, hsrc_eq.symm, hdst_eq.symm, ht, ⟨DSA.mem_out.2 ⟨t.dst, ht⟩, htu, ?_⟩, ?_⟩
        · intro l hl hlu
          by_cases hlt : l = t.label
          · rw [hlt]
          · have hlin' : l ∈ A'.out s.src :=
              (mem_removeTransition_out_iff ht).2 ⟨hsrc_eq.symm ▸ hl, fun h => hlt h.2⟩
            have hle_s := hm.longest.le_length l hlin' hlu
            omega
        · exact hsrc_eq ▸ hnopref
    · -- Either `s.src ≠ t.src` or `¬ t.label <:+ u`: `s` itself stays a move in `A`!
      refine ⟨s, rfl, rfl, hs_mem, ⟨DSA.mem_out.2 ⟨s.dst, hs_mem⟩, hm.longest.isSuffix, ?_⟩,
        hnopref⟩
      intro l hl hlu
      by_cases hmatch : s.src = t.src ∧ l = t.label
      · exact False.elim (hcase ⟨hmatch.1, hmatch.2 ▸ hlu⟩)
      · exact hm.longest.le_length l ((mem_removeTransition_out_iff ht).2 ⟨hl, hmatch⟩) hlu
  -- Now prove `AcceptsFrom` equivalence by strong induction on `w.length`.
  induction hlen : w.length using Nat.strong_induction_on generalizing p w with
  | ind n ih =>
    by_cases hno : A.HasNoMovePrefix p w
    · have hno' : A'.HasNoMovePrefix p w := by
        rw [hasNoMovePrefix_iff] at hno ⊢
        intro u hu l hl hlu
        exact hno u hu l (removeTransition_out_subset A t p hl) hlu
      rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
      rfl
    · rw [hasNoMovePrefix_iff_no_move] at hno
      push Not at hno
      obtain ⟨w₁, hw₁p, s, hsrc, hm⟩ := hno
      obtain ⟨w₂, rfl⟩ := hw₁p
      obtain ⟨s', hsrc', hdst', hm'⟩ := hmove_fwd hm
      have hw₂lt : w₂.length < n := by
        have hpos : 0 < w₁.length := List.length_pos_iff.2 hm.ne_nil
        rw [List.length_append] at hlen; omega
      rw [mem_acceptsFrom_of_isMove (hsrc'.trans hsrc) hm',
        mem_acceptsFrom_of_isMove hsrc hm, hdst']
      exact ih w₂.length hw₂lt s.dst w₂ rfl

/-- **Lemma `lem:bigger-suffix-transitions-useless`**: Removing a useless bigger-suffix-transition
preserves `A.language`. -/
public theorem removeUselessBiggerSuffix_language_eq {A : DSA α Q} {t : Transition α Q}
    (hu : A.IsUselessBiggerSuffixTrans t) :
    (A.removeTransition t).language = A.language := by
  ext w
  rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init, removeTransition_init]
  exact removeUselessBiggerSuffix_acceptsFrom_eq hu A.init w

/-- **Order-independence / invariance**: Removing one useless bigger-suffix-transition `r` does
not change whether any other transition `t ≠ r` is a useless bigger-suffix-transition! -/
public theorem isUselessBiggerSuffixTrans_removeTransition_iff {A : DSA α Q}
    {r t : Transition α Q} (hr : A.IsUselessBiggerSuffixTrans r) (hne : t ≠ r) :
    (A.removeTransition r).IsUselessBiggerSuffixTrans t ↔ A.IsUselessBiggerSuffixTrans t := by
  let A' := A.removeTransition r
  have hr_mem : r ∈ A.transitions := hr.1
  obtain ⟨r_max, hrmax, hrsrc, hrdst, hrne, hrsuf, hrmax_len⟩ :=
    (isUselessBiggerSuffixTrans_iff_longest_proper_suffix hr_mem).1 hr
  have hrmax_ne : r_max ≠ r := fun heq => hrne (congrArg Transition.label heq)
  have hrmax' : r_max ∈ A'.transitions := mem_removeTransition_transitions.2 ⟨hrmax_ne, hrmax⟩
  constructor
  · intro ht'
    obtain ⟨ht'_mem, t', ht'm, hsrc', hdst', hne', hsuf', hno'⟩ :=
      isUselessBiggerSuffixTrans_iff.1 ht'
    have ht_mem : t ∈ A.transitions := removeTransition_transitions_subset A r ht'_mem
    refine ⟨ht_mem, t', removeTransition_transitions_subset A r ht'm, hsrc', hdst', hne', hsuf',
      ?_⟩
    intro s hs hs_src h1 h2
    by_cases hsr : s = r
    · rw [hsr] at hs_src h1 h2 ⊢
      -- `t'.label <:+ r.label <:+ t.label`, and `t' ≠ r` (since `t' ∈ A'`).
      have ht'ne : t'.label ≠ r.label := fun hlbl =>
        (mem_removeTransition_transitions.1 ht'm).1
          (Transition.ext (hsrc'.trans hs_src.symm) hlbl
            (A.deterministic t' (removeTransition_transitions_subset A r ht'm) r hr_mem
              (hsrc'.trans hs_src.symm) hlbl))
      have hle := hrmax_len t' (removeTransition_transitions_subset A r ht'm)
        (hsrc'.trans hs_src.symm) ht'ne h1
      have ht'_suf_rmax : t'.label <:+ r_max.label :=
        isSuffix_of_isSuffix_of_length_le h1 hrsuf hle
      exact hrdst.symm.trans (hno' r_max hrmax' (hrsrc.trans hs_src) ht'_suf_rmax
        (hrsuf.trans h2))
    · exact hno' s (mem_removeTransition_transitions.2 ⟨hsr, hs⟩) hs_src h1 h2
  · intro ht
    have ht_mem : t ∈ A.transitions := ht.1
    have ht'_mem : t ∈ A'.transitions := mem_removeTransition_transitions.2 ⟨hne, ht_mem⟩
    obtain ⟨t_max, htmax, htsrc, htdst, htne, htsuf, htmax_len⟩ :=
      (isUselessBiggerSuffixTrans_iff_longest_proper_suffix ht_mem).1 ht
    by_cases htr : t_max = r
    · rw [htr] at htsrc htdst htne htsuf htmax_len
      -- Replace `t_max = r` with `r_max`!
      have hrne_t : r_max.label ≠ t.label := fun hlbl => by
        have := hrsuf.length_le
        have := htsuf.length_le
        have heq : r.label = t.label :=
          eq_of_isSuffix_of_length_eq htsuf (List.suffix_refl _)
            (Nat.le_antisymm htsuf.length_le (hlbl ▸ hrsuf.length_le))
        exact htne heq
      refine ⟨ht'_mem, r_max, hrmax', hrsrc.trans htsrc, hrdst.trans htdst, hrne_t,
        hrsuf.trans htsuf, ?_⟩
      intro s hs hs_src h1 h2
      obtain ⟨hsne, hsmem⟩ := mem_removeTransition_transitions.1 hs
      by_cases hsl : s.label = t.label
      · exact A.deterministic s hsmem t ht_mem hs_src hsl
      · have hle_r : s.label.length ≤ r.label.length := htmax_len s hsmem hs_src hsl h2
        have hsr_suf : s.label <:+ r.label := isSuffix_of_isSuffix_of_length_le h2 htsuf hle_r
        have hsl_ne_r : s.label ≠ r.label := fun heq =>
          hsne (Transition.ext (hs_src.trans htsrc.symm) heq
            (A.deterministic s hsmem r hr_mem (hs_src.trans htsrc.symm) heq))
        have hle_rmax := hrmax_len s hsmem (hs_src.trans htsrc.symm) hsl_ne_r hsr_suf
        have heq_l : s.label = r_max.label :=
          eq_of_isSuffix_of_length_eq hsr_suf hrsuf (Nat.le_antisymm hle_rmax h1.length_le)
        exact (A.deterministic s hsmem r_max hrmax
          (hs_src.trans (hrsrc.trans htsrc).symm) heq_l).trans (hrdst.trans htdst)
    · refine ⟨ht'_mem, t_max, mem_removeTransition_transitions.2 ⟨htr, htmax⟩,
        htsrc, htdst, htne, htsuf, ?_⟩
      intro s hs hs_src h1 h2
      have hsmem := removeTransition_transitions_subset A r hs
      by_cases hsl : s.label = t.label
      · exact A.deterministic s hsmem t ht_mem hs_src hsl
      · have hle := htmax_len s hsmem hs_src hsl h2
        have heq_l : s.label = t_max.label :=
          eq_of_isSuffix_of_length_eq h2 htsuf (Nat.le_antisymm hle h1.length_le)
        exact (A.deterministic s hsmem t_max htmax (hs_src.trans htsrc.symm) heq_l).trans htdst

/-- Remove ALL useless bigger-suffix-transitions from `A` simultaneously. -/
public noncomputable def removeAllUselessBiggerSuffix (A : DSA α Q) : DSA α Q where
  init := A.init
  accept := A.accept
  transitions := by
    classical
    exact A.transitions.filter fun t => ¬ A.IsUselessBiggerSuffixTrans t
  nonempty_label := by
    classical
    intro t ht
    exact A.nonempty_label t (Finset.mem_filter.1 ht).1
  deterministic := by
    classical
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    exact A.deterministic t₁ (Finset.mem_filter.1 ht₁).1 t₂ (Finset.mem_filter.1 ht₂).1 hsrc hlbl

public theorem removeAllUselessBiggerSuffix_init (A : DSA α Q) :
    (A.removeAllUselessBiggerSuffix).init = A.init := by
  rfl

public theorem removeAllUselessBiggerSuffix_accept (A : DSA α Q) :
    (A.removeAllUselessBiggerSuffix).accept = A.accept := by
  rfl

public theorem mem_removeAllUselessBiggerSuffix_transitions {A : DSA α Q} {t : Transition α Q} :
    t ∈ A.removeAllUselessBiggerSuffix.transitions ↔
      t ∈ A.transitions ∧ ¬ A.IsUselessBiggerSuffixTrans t := by
  classical
  dsimp only [removeAllUselessBiggerSuffix]
  exact Finset.mem_filter

/-- Removing one useless bigger-suffix-transition does not change the result of
`removeAllUselessBiggerSuffix`. -/
private theorem removeAllUselessBiggerSuffix_removeTransition {A : DSA α Q} {r : Transition α Q}
    (hr : A.IsUselessBiggerSuffixTrans r) :
    (A.removeTransition r).removeAllUselessBiggerSuffix = A.removeAllUselessBiggerSuffix := by
  cases A with
  | mk init transitions accept nonempty_label deterministic =>
  dsimp only [removeAllUselessBiggerSuffix, removeTransition]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hmem⟩, hnu⟩
    exact ⟨hmem, (isUselessBiggerSuffixTrans_removeTransition_iff hr hne).not.1 hnu⟩
  · rintro ⟨hmem, hnu⟩
    have hne : t ≠ r := fun heq => hnu (heq ▸ hr)
    exact ⟨⟨hne, hmem⟩, (isUselessBiggerSuffixTrans_removeTransition_iff hr hne).not.2 hnu⟩

public theorem removeAllUselessBiggerSuffix_acceptsFrom_eq (A : DSA α Q) (p : Q) (w : List α) :
    w ∈ A.removeAllUselessBiggerSuffix.AcceptsFrom p ↔ w ∈ A.AcceptsFrom p := by
  classical
  induction hcard : A.transitions.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hex : ∃ r, A.IsUselessBiggerSuffixTrans r
    · obtain ⟨r, hr⟩ := hex
      have hlt : (A.removeTransition r).transitions.card < n := by
        rw [← hcard]
        dsimp only [removeTransition]
        exact Finset.card_erase_lt_of_mem hr.1
      rw [← removeAllUselessBiggerSuffix_removeTransition hr,
        ih _ hlt (A.removeTransition r) rfl,
        removeUselessBiggerSuffix_acceptsFrom_eq hr]
    · push Not at hex
      have heq : A.removeAllUselessBiggerSuffix = A := by
        cases A with
        | mk init transitions accept nonempty_label deterministic =>
        dsimp only [removeAllUselessBiggerSuffix]
        congr 1
        ext t
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        exact hex t
      rw [heq]

public theorem removeAllUselessBiggerSuffix_language_eq (A : DSA α Q) :
    A.removeAllUselessBiggerSuffix.language = A.language := by
  ext w
  rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init,
    removeAllUselessBiggerSuffix_init]
  exact removeAllUselessBiggerSuffix_acceptsFrom_eq A A.init w

public theorem removeAllUselessBiggerSuffix_isWellFormed {A : DSA α Q} (hwf : A.IsWellFormed) :
    A.removeAllUselessBiggerSuffix.IsWellFormed := by
  rw [isWellFormed_iff] at hwf ⊢
  intro q u hu v hv v' hpref hne
  have hsub : A.removeAllUselessBiggerSuffix.out q ⊆ A.out q := by
    intro l hl
    obtain ⟨r, hr⟩ := DSA.mem_out.1 hl
    exact DSA.mem_out.2 ⟨r, (mem_removeAllUselessBiggerSuffix_transitions.1 hr).1⟩
  exact hwf q u (hsub hu) v (hsub hv) v' hpref hne

public theorem removeAllUselessBiggerSuffix_no_useless (A : DSA α Q) (t : Transition α Q) :
    ¬ A.removeAllUselessBiggerSuffix.IsUselessBiggerSuffixTrans t := by
  classical
  induction hcard : A.transitions.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hex : ∃ r, A.IsUselessBiggerSuffixTrans r
    · obtain ⟨r, hr⟩ := hex
      have hlt : (A.removeTransition r).transitions.card < n := by
        rw [← hcard]
        dsimp only [removeTransition]
        exact Finset.card_erase_lt_of_mem hr.1
      rw [← removeAllUselessBiggerSuffix_removeTransition hr]
      exact ih _ hlt (A.removeTransition r) rfl
    · push Not at hex
      have heq : A.removeAllUselessBiggerSuffix = A := by
        cases A with
        | mk init transitions accept nonempty_label deterministic =>
        dsimp only [removeAllUselessBiggerSuffix]
        congr 1
        ext s
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        exact hex s
      rw [heq]
      exact hex t

/-! ### Useless Self-Loops (Definition `def:useless-transitions` &
Lemma `lem:removable-self-loop-useless`) -/

/-- **Definition `def:useless-transitions` (useless self-loop)**: `t = (q, u, q)` is a useless
self-loop if `q ∉ A.accept` and no nonempty suffix of `u` is a prefix of any other outgoing label
`v ∈ A.out q \ {u}`. -/
public def IsUselessSelfLoop (A : DSA α Q) (t : Transition α Q) : Prop :=
  t ∈ A.transitions ∧ t.src = t.dst ∧ t.src ∉ A.accept ∧
    ∀ v ∈ A.out t.src, v ≠ t.label → ∀ s, s ≠ [] → s <:+ t.label → ¬ (s <+: v)

public theorem isUselessSelfLoop_iff {A : DSA α Q} {t : Transition α Q} :
    A.IsUselessSelfLoop t ↔
      t ∈ A.transitions ∧ t.src = t.dst ∧ t.src ∉ A.accept ∧
        ∀ v ∈ A.out t.src, v ≠ t.label → ∀ s, s ≠ [] → s <:+ t.label → ¬ (s <+: v) :=
  Iff.rfl

/-- Removing any transition `r` preserves uselessness of every other useless self-loop `t ≠ r`. -/
public theorem isUselessSelfLoop_removeTransition {A : DSA α Q} {r t : Transition α Q}
    (ht : A.IsUselessSelfLoop t) (hne : t ≠ r) :
    (A.removeTransition r).IsUselessSelfLoop t := by
  obtain ⟨ht_mem, hself, hna, hnosuf⟩ := isUselessSelfLoop_iff.1 ht
  refine ⟨mem_removeTransition_transitions.2 ⟨hne, ht_mem⟩, hself, hna, ?_⟩
  intro v hv hvne s hsne hst
  exact hnosuf v (removeTransition_out_subset A r t.src hv) hvne s hsne hst

/-- Removing a useless self-loop `r` never creates a new useless bigger-suffix-transition. -/
public theorem not_isUselessBiggerSuffixTrans_removeUselessSelfLoop {A : DSA α Q}
    {r t : Transition α Q} (hr : A.IsUselessSelfLoop r)
    (hno : ∀ s, ¬ A.IsUselessBiggerSuffixTrans s) :
    ¬ (A.removeTransition r).IsUselessBiggerSuffixTrans t := by
  intro ht'
  obtain ⟨hr_mem, _, _, hnosuf⟩ := isUselessSelfLoop_iff.1 hr
  obtain ⟨ht'_mem, t', ht'm, hsrc', hdst', hne', hsuf', hno'⟩ :=
    isUselessBiggerSuffixTrans_iff.1 ht'
  have ht_mem := removeTransition_transitions_subset A r ht'_mem
  have ht'_memA := removeTransition_transitions_subset A r ht'm
  refine hno t ⟨ht_mem, t', ht'_memA, hsrc', hdst', hne', hsuf', ?_⟩
  intro s hs hssrc h1 h2
  by_cases hsr : s = r
  · rw [hsr] at hssrc h1
    have ht'ne : t'.label ≠ r.label := fun hlbl =>
      (mem_removeTransition_transitions.1 ht'm).1
        (Transition.ext (hsrc'.trans hssrc.symm) hlbl
          (A.deterministic t' ht'_memA r hr_mem (hsrc'.trans hssrc.symm) hlbl))
    exact False.elim (hnosuf t'.label (DSA.mem_out.2 ⟨t'.dst, (hsrc'.trans hssrc.symm) ▸ ht'_memA⟩)
      ht'ne t'.label (A.nonempty_label t' ht'_memA) h1 (List.prefix_refl _))
  · exact hno' s (mem_removeTransition_transitions.2 ⟨hsr, hs⟩) hssrc h1 h2

/-- **Lemma `lem:removable-self-loop-useless`**: Removing a useless self-loop `t` from a
well-formed DSA `A` preserves acceptance from every state, hence preserves `A.language`. -/
public theorem removeUselessSelfLoop_acceptsFrom_eq {A : DSA α Q} (hwf : A.IsWellFormed)
    {t : Transition α Q} (hsl : A.IsUselessSelfLoop t) (p : Q) (w : List α) :
    w ∈ (A.removeTransition t).AcceptsFrom p ↔ w ∈ A.AcceptsFrom p := by
  obtain ⟨ht, hself, hna, hnosuf⟩ := isUselessSelfLoop_iff.1 hsl
  let A' := A.removeTransition t
  -- Note: no other outgoing label at `t.src` can be a suffix of `t.label`.
  have hno_sub : ∀ l ∈ A'.out t.src, ¬ (l <:+ t.label) := by
    intro l hl hlt
    obtain ⟨hlin, hnot⟩ := (mem_removeTransition_out_iff ht).1 hl
    have hlne : l ≠ t.label := fun heq => hnot ⟨rfl, heq⟩
    exact hnosuf l hlin hlne l (A.ne_nil_of_mem_out hlin) hlt (List.prefix_refl l)
  -- Helper: if `A.IsMove t w₁` and `A'.IsMove t₂ u₁` (with `t₂.src = t.src`), then
  -- `A'.IsMove t₂ (w₁ ++ u₁)`.
  have hmerge : ∀ {w₁ u₁ : List α} {t₂ : Transition α Q},
      A.IsMove t w₁ → t₂.src = t.src → A'.IsMove t₂ u₁ → A'.IsMove t₂ (w₁ ++ u₁) := by
    intro w₁ u₁ t₂ hm₁ hsrc₂ hm₂
    -- Unified helper: for any `γ ∈ A'.out t.src` and any prefix `x` of `w₁ ++ u₁` with `γ <:+ x`:
    -- we must have `x = w₁ ++ y` with `y ≠ []`, `y <+: u₁`, and `γ <:+ y`.
    have hrestrict : ∀ {x γ : List α}, x <+: w₁ ++ u₁ → γ ∈ A'.out t.src → γ <:+ x →
        ∃ y, y ≠ [] ∧ x = w₁ ++ y ∧ y <+: u₁ ∧ γ <:+ y := by
      intro x γ hx hγ hγx
      have hγin : γ ∈ A.out t.src := removeTransition_out_subset A t t.src hγ
      have hγne_t : γ ≠ t.label := fun heq => ((mem_removeTransition_out_iff ht).1 hγ).2 ⟨rfl, heq⟩
      by_cases hxlt : x.length < w₁.length
      · have hxpref : x <+: w₁ := isPrefix_of_isPrefix_of_length_le hx ⟨u₁, rfl⟩ hxlt.le
        have hxne : x ≠ w₁ := fun heq => by rw [heq] at hxlt; omega
        exact False.elim (hm₁.no_proper_prefix x hxpref hxne γ hγin hγx)
      · by_cases hxeq : x.length = w₁.length
        · have hx_eq : x = w₁ := eq_of_isPrefix_of_length_eq hx ⟨u₁, rfl⟩ hxeq
          subst hx_eq
          have hle := hm₁.longest.le_length γ hγin hγx
          exact False.elim (hno_sub γ hγ
            (isSuffix_of_isSuffix_of_length_le hγx hm₁.longest.isSuffix hle))
        · -- `w₁.length < x.length`: write `x = w₁ ++ y` with `y ≠ []` and `y <+: u₁`.
          obtain ⟨s, hs⟩ := hx
          have hw₁x : w₁ <+: x := isPrefix_of_isPrefix_of_length_le ⟨u₁, rfl⟩ ⟨s, hs⟩ (by omega)
          obtain ⟨y, rfl⟩ := hw₁x
          have hyne : y ≠ [] := by
            intro hnil; subst hnil; simp at hxeq
          have hypref : y <+: u₁ :=
            ⟨s, by rw [List.append_assoc] at hs; exact List.append_cancel_left hs⟩
          by_cases hγy : γ.length ≤ y.length
          · exact ⟨y, hyne, rfl, hypref,
              isSuffix_of_isSuffix_of_length_le hγx (List.suffix_append w₁ y) hγy⟩
          · -- `y.length < γ.length`: `γ` straddles `w₁` and `y`, so `γ = v ++ y` with `v ≠ []`.
            push Not at hγy
            have hyγ : y <:+ γ :=
              isSuffix_of_isSuffix_of_length_le (List.suffix_append w₁ y) hγx hγy.le
            obtain ⟨v, hv⟩ := hyγ
            obtain ⟨pre, hpre⟩ := hγx
            rw [← hv, ← List.append_assoc] at hpre
            have hvw₁ : v <:+ w₁ := ⟨pre, List.append_cancel_right hpre⟩
            have hvne : v ≠ [] := by
              intro hnil; subst hnil; rw [List.nil_append] at hv; rw [← hv] at hγy; omega
            have hvneγ : v ≠ γ := by
              intro heq; rw [heq] at hv
              have := congrArg List.length hv; rw [List.length_append] at this
              have hpos : 0 < y.length := List.length_pos_iff.2 hyne; omega
            by_cases htv : t.label.length ≤ v.length
            · have htvs : t.label <:+ v :=
                isSuffix_of_isSuffix_of_length_le hm₁.longest.isSuffix hvw₁ htv
              exact False.elim ((isWellFormed_iff.1 hwf) t.src t.label hm₁.longest.mem γ hγin v
                ⟨y, hv⟩ hvneγ htvs)
            · have hvt : v <:+ t.label :=
                isSuffix_of_isSuffix_of_length_le hvw₁ hm₁.longest.isSuffix (by omega)
              exact False.elim (hnosuf γ hγin hγne_t v hvne hvt ⟨y, hv⟩)
    refine ⟨hm₂.mem_transitions, ⟨hm₂.longest.mem,
      hm₂.longest.isSuffix.trans (List.suffix_append w₁ u₁), ?_⟩, ?_⟩
    · intro γ hγ hγw
      obtain ⟨y, _, heq, _, hγy⟩ := hrestrict (List.prefix_refl _) (hsrc₂ ▸ hγ) hγw
      have hy_eq : y = u₁ := List.append_cancel_left heq.symm
      subst hy_eq
      exact hm₂.longest.le_length γ hγ hγy
    · intro x hx hxne γ hγ hγx
      obtain ⟨y, _, rfl, hypref, hγy⟩ := hrestrict hx (hsrc₂ ▸ hγ) hγx
      have hyne : y ≠ u₁ := fun heq => hxne (heq ▸ rfl)
      exact hm₂.no_proper_prefix y hypref hyne γ hγ hγy
  -- Now prove `AcceptsFrom` equivalence by strong induction on `w.length`.
  induction hlen : w.length using Nat.strong_induction_on generalizing p w with
  | ind n ih =>
    by_cases hp : p = t.src
    · subst hp
      constructor
      · -- Direction `(→)`: `A'.AcceptsFrom t.src w → A.AcceptsFrom t.src w`.
        intro hacc'
        by_cases hno' : A'.HasNoMovePrefix t.src w
        · rw [mem_acceptsFrom_of_hasNoMovePrefix hno'] at hacc'
          exact False.elim (hna hacc'.2)
        · rw [hasNoMovePrefix_iff_no_move] at hno'
          push Not at hno'
          obtain ⟨w₁, hw₁p, t₂, hsrc₂, hm₂⟩ := hno'
          obtain ⟨w₂, rfl⟩ := hw₁p
          rw [mem_acceptsFrom_of_isMove hsrc₂ hm₂] at hacc'
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < w₁.length := List.length_pos_iff.2 hm₂.ne_nil
            rw [List.length_append] at hlen; omega
          -- Check whether any prefix of `w₁` ends with `t.label`.
          by_cases hhit : ∃ k, k ≤ w₁.length ∧ t.label <:+ w₁.take k
          · classical
            let k := Nat.find hhit
            obtain ⟨hkle, hksuf⟩ := Nat.find_spec hhit
            let v := w₁.take k
            let u := w₁.drop k
            have hvu : v ++ u = w₁ := List.take_append_drop k w₁
            have hvne : v ≠ [] := fun hnil =>
              A.nonempty_label t ht (List.suffix_nil.1 (hnil ▸ hksuf))
            have hno_t_proper : ∀ x, x <+: v → x ≠ v → ¬ (t.label <:+ x) := by
              intro x hx hxne htx
              have hxlt : x.length < k := by
                have hlt := Nat.lt_of_le_of_ne hx.length_le
                  (fun h => hxne (eq_of_isPrefix_of_length_eq hx (List.prefix_refl v) h))
                have hvlen : v.length = k := List.length_take_of_le hkle
                omega
              have hxe : w₁.take x.length = x := by
                have : x <+: w₁ := hx.trans (List.take_prefix k w₁)
                obtain ⟨s, hs⟩ := this; rw [← hs]; simp
              exact Nat.find_min hhit hxlt ⟨le_trans hxlt.le hkle, by rwa [hxe]⟩
            by_cases hkeq : k = w₁.length
            · -- `v = w₁` (`u = []`): no proper prefix of `w₁` matches `t.label`, and `t₂.label`
              -- MUST be strictly longer than `t.label` (else `t₂.label <:+ t.label`), so `t₂`
              -- itself STILL fires on `w₁` in `A`!
              have hvw₁ : v = w₁ := by dsimp only [v]; rw [hkeq, List.take_length]
              have hksuf' : t.label <:+ w₁ := by rw [← hvw₁]; exact hksuf
              rw [hvw₁] at hno_t_proper
              have ht₂_lt : t.label.length < t₂.label.length := by
                by_contra hle
                push Not at hle
                exact hno_sub t₂.label (hsrc₂ ▸ hm₂.longest.mem)
                  (isSuffix_of_isSuffix_of_length_le hm₂.longest.isSuffix hksuf' hle)
              have hm₂A : A.IsMove t₂ w₁ := by
                refine ⟨removeTransition_transitions_subset A t hm₂.mem_transitions,
                  ⟨removeTransition_out_subset A t t₂.src hm₂.longest.mem, hm₂.longest.isSuffix,
                    ?_⟩, ?_⟩
                · intro l hl hlw
                  by_cases hlt : l = t.label
                  · rw [hlt]; omega
                  · exact hm₂.longest.le_length l
                      ((mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩) hlw
                · intro x hx hxne l hl hlx
                  by_cases hlt : l = t.label
                  · exact hno_t_proper x hx hxne (hlt ▸ hlx)
                  · exact hm₂.no_proper_prefix x hx hxne l
                      ((mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩) hlx
              rw [mem_acceptsFrom_of_isMove hsrc₂ hm₂A]
              exact (ih w₂.length hw₂lt t₂.dst w₂ rfl).1 hacc'
            · -- `k < w₁.length` (`u ≠ []`): `A.IsMove t v` and `A'.IsMove t₂ u`!
              have hklt : k < w₁.length := Nat.lt_of_le_of_ne hkle hkeq
              have hvne_w₁ : v ≠ w₁ := fun heq => by
                have := congrArg List.length heq
                rw [List.length_take_of_le hkle] at this; omega
              have hune : u ≠ [] := fun hnil => by
                rw [hnil, List.append_nil] at hvu; exact hvne_w₁ hvu
              have hmv_t : A.IsMove t v := by
                refine ⟨ht, ⟨DSA.mem_out.2 ⟨t.dst, ht⟩, hksuf, ?_⟩, ?_⟩
                · intro l hl hlv
                  by_cases hlt : l = t.label
                  · rw [hlt]
                  · have hlin' : l ∈ A'.out t₂.src := by
                      rw [hsrc₂]
                      exact (mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩
                    exact False.elim (hm₂.no_proper_prefix v (List.take_prefix k w₁) hvne_w₁ l
                      hlin' hlv)
                · intro x hx hxne l hl hlx
                  by_cases hlt : l = t.label
                  · exact hno_t_proper x hx hxne (hlt ▸ hlx)
                  · have hlin' : l ∈ A'.out t₂.src := by
                      rw [hsrc₂]
                      exact (mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩
                    have hxw₁ : x <+: w₁ := hx.trans (List.take_prefix k w₁)
                    have hxne_w₁ : x ≠ w₁ := fun heq => by
                      have h1 := hx.length_le
                      have h2 : v.length < w₁.length := by
                        rw [List.length_take_of_le hkle]; exact hklt
                      rw [heq] at h1; omega
                    exact hm₂.no_proper_prefix x hxw₁ hxne_w₁ l hlin' hlx
              -- Show `t₂.label <:+ u` (cannot straddle `v` and `u`).
              have ht₂u : t₂.label <:+ u := by
                by_cases hle : t₂.label.length ≤ u.length
                · exact isSuffix_of_isSuffix_of_length_le (hvu ▸ hm₂.longest.isSuffix)
                    (List.suffix_append v u) hle
                · exfalso
                  push Not at hle
                  have hut₂ : u <:+ t₂.label :=
                    isSuffix_of_isSuffix_of_length_le (List.suffix_append v u)
                      (hvu ▸ hm₂.longest.isSuffix) hle.le
                  obtain ⟨β', hβ'⟩ := hut₂
                  obtain ⟨pre, hpre⟩ := hvu ▸ hm₂.longest.isSuffix
                  rw [← hβ', ← List.append_assoc] at hpre
                  have hβ'v : β' <:+ v := ⟨pre, List.append_cancel_right hpre⟩
                  have hβ'ne : β' ≠ [] := by
                    intro hnil; subst hnil; rw [List.nil_append] at hβ'; rw [← hβ'] at hle; omega
                  have hβ'ne_t₂ : β' ≠ t₂.label := by
                    intro heq; rw [heq] at hβ'
                    have := congrArg List.length hβ'; rw [List.length_append] at this
                    have hpos : 0 < u.length := List.length_pos_iff.2 hune; omega
                  have ht₂in : t₂.label ∈ A.out t.src :=
                    hsrc₂ ▸ removeTransition_out_subset A t t₂.src hm₂.longest.mem
                  have ht₂ne_t : t₂.label ≠ t.label :=
                    fun heq => ((mem_removeTransition_out_iff ht).1 (hsrc₂ ▸ hm₂.longest.mem)).2
                      ⟨rfl, heq⟩
                  by_cases htv : t.label.length ≤ β'.length
                  · exact (isWellFormed_iff.1 hwf) t.src t.label (DSA.mem_out.2 ⟨t.dst, ht⟩)
                      t₂.label ht₂in β' ⟨u, hβ'⟩ hβ'ne_t₂
                      (isSuffix_of_isSuffix_of_length_le hksuf hβ'v htv)
                  · exact hnosuf t₂.label ht₂in ht₂ne_t β' hβ'ne
                      (isSuffix_of_isSuffix_of_length_le hβ'v hksuf (by omega)) ⟨u, hβ'⟩
              have hm₂u : A'.IsMove t₂ u := by
                refine ⟨hm₂.mem_transitions, ⟨hm₂.longest.mem, ht₂u, ?_⟩, ?_⟩
                · intro l hl hlu
                  exact hm₂.longest.le_length l hl (hlu.trans (hvu ▸ List.suffix_append v u))
                · intro y hy hyne l hl hly
                  have hvy : v ++ y <+: w₁ := by
                    obtain ⟨s, hs⟩ := hy
                    exact ⟨s, by rw [List.append_assoc, hs, hvu]⟩
                  have hvyne : v ++ y ≠ w₁ := fun heq =>
                    hyne (List.append_cancel_left (heq.trans hvu.symm))
                  exact hm₂.no_proper_prefix (v ++ y) hvy hvyne l hl
                    (hly.trans (List.suffix_append v y))
              have huw₂_acc' : u ++ w₂ ∈ A'.AcceptsFrom t.src := by
                rw [mem_acceptsFrom_of_isMove hsrc₂ hm₂u]
                exact hacc'
              have huw₂_lt : (u ++ w₂).length < n := by
                have hpos : 0 < v.length := List.length_pos_iff.2 hvne
                rw [← hvu, List.append_assoc, List.length_append] at hlen
                omega
              have huw₂_acc : u ++ w₂ ∈ A.AcceptsFrom t.src :=
                (ih (u ++ w₂).length huw₂_lt t.src (u ++ w₂) rfl).1 huw₂_acc'
              rw [← hvu, List.append_assoc, mem_acceptsFrom_of_isMove rfl hmv_t, ← hself]
              exact huw₂_acc
          · -- No prefix of `w₁` ends with `t.label`: `t₂` stays a move on `w₁` in `A`!
            push Not at hhit
            have hno_t_all : ∀ x, x <+: w₁ → ¬ (t.label <:+ x) := by
              intro x hx
              have hxe : w₁.take x.length = x := by obtain ⟨s, rfl⟩ := hx; simp
              rw [← hxe]
              exact hhit x.length hx.length_le
            have hm₂A : A.IsMove t₂ w₁ := by
              refine ⟨removeTransition_transitions_subset A t hm₂.mem_transitions,
                ⟨removeTransition_out_subset A t t₂.src hm₂.longest.mem, hm₂.longest.isSuffix,
                  ?_⟩, ?_⟩
              · intro l hl hlw
                by_cases hlt : l = t.label
                · exact False.elim (hno_t_all w₁ (List.prefix_refl _) (hlt ▸ hlw))
                · exact hm₂.longest.le_length l
                    ((mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩) hlw
              · intro x hx hxne l hl hlx
                by_cases hlt : l = t.label
                · exact hno_t_all x hx (hlt ▸ hlx)
                · exact hm₂.no_proper_prefix x hx hxne l
                    ((mem_removeTransition_out_iff ht).2 ⟨hl, fun h => hlt h.2⟩) hlx
            rw [mem_acceptsFrom_of_isMove hsrc₂ hm₂A]
            exact (ih w₂.length hw₂lt t₂.dst w₂ rfl).1 hacc'
      · -- Direction `(←)`: `A.AcceptsFrom t.src w → A'.AcceptsFrom t.src w`.
        intro hacc
        by_cases hno : A.HasNoMovePrefix t.src w
        · rw [mem_acceptsFrom_of_hasNoMovePrefix hno] at hacc
          exact False.elim (hna hacc.2)
        · rw [hasNoMovePrefix_iff_no_move] at hno
          push Not at hno
          obtain ⟨w₁, hw₁p, t₁, hsrc₁, hm₁⟩ := hno
          obtain ⟨w₂, rfl⟩ := hw₁p
          rw [mem_acceptsFrom_of_isMove hsrc₁ hm₁] at hacc
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < w₁.length := List.length_pos_iff.2 hm₁.ne_nil
            rw [List.length_append] at hlen; omega
          have hw₂_acc' : w₂ ∈ A'.AcceptsFrom t₁.dst :=
            (ih w₂.length hw₂lt t₁.dst w₂ rfl).2 hacc
          by_cases ht₁t : t₁ = t
          · rw [ht₁t] at hsrc₁ hm₁ hw₂_acc'
            rw [← hself] at hw₂_acc'
            by_cases hno₂' : A'.HasNoMovePrefix t.src w₂
            · rw [mem_acceptsFrom_of_hasNoMovePrefix hno₂'] at hw₂_acc'
              exact False.elim (hna hw₂_acc'.2)
            · rw [hasNoMovePrefix_iff_no_move] at hno₂'
              push Not at hno₂'
              obtain ⟨u₁, hu₁p, t₂, hsrc₂, hm₂⟩ := hno₂'
              obtain ⟨u₂, rfl⟩ := hu₁p
              rw [mem_acceptsFrom_of_isMove hsrc₂ hm₂] at hw₂_acc'
              rw [← List.append_assoc,
                mem_acceptsFrom_of_isMove hsrc₂ (hmerge hm₁ hsrc₂ hm₂)]
              exact hw₂_acc'
          · -- `t₁ ≠ t`: `t₁` stays a move in `A'`!
            have hm₁' : A'.IsMove t₁ w₁ :=
              ⟨mem_removeTransition_transitions.2 ⟨ht₁t, hm₁.mem_transitions⟩,
                ⟨DSA.mem_out.2 ⟨t₁.dst, mem_removeTransition_transitions.2
                  ⟨ht₁t, hm₁.mem_transitions⟩⟩,
                  hm₁.longest.isSuffix,
                  fun l hl hlw => hm₁.longest.le_length l
                    (removeTransition_out_subset A t t₁.src hl) hlw⟩,
                fun x hx hxne l hl hlx => hm₁.no_proper_prefix x hx hxne l
                  (removeTransition_out_subset A t t₁.src hl) hlx⟩
            rw [mem_acceptsFrom_of_isMove hsrc₁ hm₁']
            exact hw₂_acc'
    · -- `p ≠ t.src`: moves out of `p` are identical in `A` and `A'`.
      by_cases hno : A.HasNoMovePrefix p w
      · have hno' : A'.HasNoMovePrefix p w := by
          rw [hasNoMovePrefix_iff] at hno ⊢
          intro u hu l hl hlu
          exact hno u hu l (removeTransition_out_subset A t p hl) hlu
        rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
        rfl
      · rw [hasNoMovePrefix_iff_no_move] at hno
        push Not at hno
        obtain ⟨w₁, hw₁p, s, hsrc, hm⟩ := hno
        obtain ⟨w₂, rfl⟩ := hw₁p
        have hm' : A'.IsMove s w₁ :=
          (isMove_removeTransition_iff_of_src_ne (hsrc.symm ▸ hp)).2 hm
        have hw₂lt : w₂.length < n := by
          have hpos : 0 < w₁.length := List.length_pos_iff.2 hm.ne_nil
          rw [List.length_append] at hlen; omega
        rw [mem_acceptsFrom_of_isMove hsrc hm', mem_acceptsFrom_of_isMove hsrc hm]
        exact ih w₂.length hw₂lt s.dst w₂ rfl

/-- **Lemma `lem:removable-self-loop-useless`**: Removing a useless self-loop from a well-formed
DSA preserves `A.language`. -/
public theorem removeUselessSelfLoop_language_eq {A : DSA α Q} (hwf : A.IsWellFormed)
    {t : Transition α Q} (hsl : A.IsUselessSelfLoop t) :
    (A.removeTransition t).language = A.language := by
  ext w
  rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init, removeTransition_init]
  exact removeUselessSelfLoop_acceptsFrom_eq hwf hsl A.init w

/-! ### Complete Useless-Transition Removal & Derived DSAs (Definition `def:derived-dsa`) -/

/-- `A.HasNoUselessTransitions` asserts that `A` has neither useless bigger-suffix-transitions nor
useless self-loops. -/
public def HasNoUselessTransitions (A : DSA α Q) : Prop :=
  (∀ t, ¬ A.IsUselessBiggerSuffixTrans t) ∧ (∀ t, ¬ A.IsUselessSelfLoop t)

public theorem hasNoUselessTransitions_iff {A : DSA α Q} :
    A.HasNoUselessTransitions ↔
      (∀ t, ¬ A.IsUselessBiggerSuffixTrans t) ∧ (∀ t, ¬ A.IsUselessSelfLoop t) :=
  Iff.rfl

/-- Remove one useless self-loop from `A` if one exists; otherwise return `A` unchanged. -/
private noncomputable def removeOneUselessSelfLoop (A : DSA α Q) : DSA α Q := by
  classical
  exact if h : ∃ t, A.IsUselessSelfLoop t then A.removeTransition h.choose else A

/-- Remove all useless transitions from `A`: first remove all useless bigger-suffix-transitions,
then repeatedly remove useless self-loops until a fixpoint is reached. -/
public noncomputable def removeAllUselessTransitions (A : DSA α Q) : DSA α Q :=
  let A₁ := A.removeAllUselessBiggerSuffix
  Nat.iterate removeOneUselessSelfLoop A₁.transitions.card A₁

private theorem removeOneUselessSelfLoop_spec {A : DSA α Q} :
    (removeOneUselessSelfLoop A).transitions ⊆ A.transitions ∧
    ((∃ t, A.IsUselessSelfLoop t) →
      (removeOneUselessSelfLoop A).transitions.card < A.transitions.card) ∧
    (A.IsWellFormed → (removeOneUselessSelfLoop A).IsWellFormed) ∧
    ((∀ s, ¬ A.IsUselessBiggerSuffixTrans s) →
      ∀ s, ¬ (removeOneUselessSelfLoop A).IsUselessBiggerSuffixTrans s) ∧
    (A.IsWellFormed → (removeOneUselessSelfLoop A).language = A.language) := by
  classical
  dsimp only [removeOneUselessSelfLoop]
  split_ifs with h
  · refine ⟨removeTransition_transitions_subset A h.choose, fun _ => ?_,
      fun hwf => removeTransition_isWellFormed hwf h.choose,
      fun hno s => not_isUselessBiggerSuffixTrans_removeUselessSelfLoop h.choose_spec hno,
      fun hwf => removeUselessSelfLoop_language_eq hwf h.choose_spec⟩
    dsimp only [removeTransition]
    exact Finset.card_erase_lt_of_mem h.choose_spec.1
  · exact ⟨Finset.Subset.refl _, fun h' => False.elim (h h'), id, id, fun _ => rfl⟩

private theorem iterate_removeOneUselessSelfLoop_spec (A : DSA α Q) (k : ℕ) :
    (Nat.iterate removeOneUselessSelfLoop k A).transitions ⊆ A.transitions ∧
    (A.IsWellFormed → (Nat.iterate removeOneUselessSelfLoop k A).IsWellFormed) ∧
    ((∀ s, ¬ A.IsUselessBiggerSuffixTrans s) →
      ∀ s, ¬ (Nat.iterate removeOneUselessSelfLoop k A).IsUselessBiggerSuffixTrans s) ∧
    (A.IsWellFormed → (Nat.iterate removeOneUselessSelfLoop k A).language = A.language) ∧
    (A.transitions.card ≤ k →
      ∀ t, ¬ (Nat.iterate removeOneUselessSelfLoop k A).IsUselessSelfLoop t) := by
  induction k generalizing A with
  | zero =>
    refine ⟨Finset.Subset.refl _, id, id, fun _ => rfl, ?_⟩
    intro hle t ht
    have hpos : 0 < A.transitions.card := Finset.card_pos.2 ⟨t, ht.1⟩
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep := removeOneUselessSelfLoop_spec (A := A)
    have hih := ih (removeOneUselessSelfLoop A)
    refine ⟨hih.1.trans hstep.1, fun hwf => hih.2.1 (hstep.2.2.1 hwf),
      fun hno => hih.2.2.1 (hstep.2.2.2.1 hno),
      fun hwf => (hih.2.2.2.1 (hstep.2.2.1 hwf)).trans (hstep.2.2.2.2 hwf), ?_⟩
    intro hle
    by_cases hex : ∃ t, A.IsUselessSelfLoop t
    · have hlt := hstep.2.1 hex
      exact hih.2.2.2.2 (by omega)
    · have heq : removeOneUselessSelfLoop A = A := by
        classical
        dsimp only [removeOneUselessSelfLoop]
        simp only [hex, ↓reduceDIte]
      have hfix : ∀ m, Nat.iterate removeOneUselessSelfLoop m A = A := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, heq, ihm]
      rw [heq, hfix k]
      intro t ht
      exact hex ⟨t, ht⟩

private theorem removeOneUselessSelfLoop_init_accept (A : DSA α Q) :
    (removeOneUselessSelfLoop A).init = A.init ∧
    (removeOneUselessSelfLoop A).accept = A.accept := by
  classical
  dsimp only [removeOneUselessSelfLoop]
  split_ifs with h
  · exact ⟨removeTransition_init A h.choose, removeTransition_accept A h.choose⟩
  · exact ⟨rfl, rfl⟩

private theorem iterate_removeOneUselessSelfLoop_init_accept (A : DSA α Q) (k : ℕ) :
    (Nat.iterate removeOneUselessSelfLoop k A).init = A.init ∧
    (Nat.iterate removeOneUselessSelfLoop k A).accept = A.accept := by
  induction k generalizing A with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := removeOneUselessSelfLoop_init_accept A
    have h2 := ih (removeOneUselessSelfLoop A)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

public theorem removeAllUselessTransitions_init (A : DSA α Q) :
    A.removeAllUselessTransitions.init = A.init := by
  dsimp only [removeAllUselessTransitions]
  exact (iterate_removeOneUselessSelfLoop_init_accept _ _).1.trans
    (removeAllUselessBiggerSuffix_init A)

public theorem removeAllUselessTransitions_accept (A : DSA α Q) :
    A.removeAllUselessTransitions.accept = A.accept := by
  dsimp only [removeAllUselessTransitions]
  exact (iterate_removeOneUselessSelfLoop_init_accept _ _).2.trans
    (removeAllUselessBiggerSuffix_accept A)

public theorem removeAllUselessTransitions_language_eq {A : DSA α Q} (hwf : A.IsWellFormed) :
    A.removeAllUselessTransitions.language = A.language := by
  dsimp only [removeAllUselessTransitions]
  have h1 := removeAllUselessBiggerSuffix_isWellFormed hwf
  have h2 := (iterate_removeOneUselessSelfLoop_spec A.removeAllUselessBiggerSuffix
    A.removeAllUselessBiggerSuffix.transitions.card).2.2.2.1 h1
  exact h2.trans (removeAllUselessBiggerSuffix_language_eq A)

public theorem removeAllUselessTransitions_isWellFormed {A : DSA α Q} (hwf : A.IsWellFormed) :
    A.removeAllUselessTransitions.IsWellFormed := by
  dsimp only [removeAllUselessTransitions]
  exact (iterate_removeOneUselessSelfLoop_spec _ _).2.1
    (removeAllUselessBiggerSuffix_isWellFormed hwf)

public theorem removeAllUselessTransitions_hasNoUselessTransitions (A : DSA α Q) :
    A.removeAllUselessTransitions.HasNoUselessTransitions := by
  dsimp only [removeAllUselessTransitions]
  have h := iterate_removeOneUselessSelfLoop_spec A.removeAllUselessBiggerSuffix
    A.removeAllUselessBiggerSuffix.transitions.card
  exact ⟨h.2.2.1 (removeAllUselessBiggerSuffix_no_useless A), h.2.2.2.2 (le_refl _)⟩

public theorem removeAllUselessTransitions_eq_self {A : DSA α Q}
    (hno : A.HasNoUselessTransitions) :
    A.removeAllUselessTransitions = A := by
  have h1 : A.removeAllUselessBiggerSuffix = A := by
    cases A with
    | mk init transitions accept nonempty_label deterministic =>
    dsimp only [removeAllUselessBiggerSuffix]
    congr 1
    ext t
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact hno.1 t
  dsimp only [removeAllUselessTransitions]
  rw [h1]
  have hstep : removeOneUselessSelfLoop A = A := by
    classical
    dsimp only [removeOneUselessSelfLoop]
    have hno2 : ¬ ∃ t, A.IsUselessSelfLoop t := fun ⟨t, ht⟩ => hno.2 t ht
    simp only [hno2, ↓reduceDIte]
  have hfix : ∀ m, Nat.iterate removeOneUselessSelfLoop m A = A := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply, hstep, ihm]
  exact hfix _

/-- **Confluence of useless self-loop removal**: If `A` has no useless bigger-suffix-transitions,
then ANY DSA `B` obtained from `A` by removing a subset of transitions such that every step was a
useless self-loop and `B` has no remaining useless self-loops equals
`A.removeAllUselessTransitions`. -/
public theorem removeAllUselessTransitions_eq_of_eq_after_biggerSuffix {A B : DSA α Q}
    (hA : A.removeAllUselessBiggerSuffix = B) (hB : B.HasNoUselessTransitions) :
    A.removeAllUselessTransitions = B := by
  dsimp only [removeAllUselessTransitions]
  rw [hA]
  have hstep : removeOneUselessSelfLoop B = B := by
    classical
    dsimp only [removeOneUselessSelfLoop]
    have hno2 : ¬ ∃ t, B.IsUselessSelfLoop t := fun ⟨t, ht⟩ => hB.2 t ht
    simp only [hno2, ↓reduceDIte]
  have hfix : ∀ m, Nat.iterate removeOneUselessSelfLoop m B = B := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply, hstep, ihm]
  exact hfix _

public theorem removeAllUselessTransitions_transitions_subset (A : DSA α Q) :
    A.removeAllUselessTransitions.transitions ⊆ A.transitions := by
  dsimp only [removeAllUselessTransitions]
  refine (iterate_removeOneUselessSelfLoop_spec _ _).1.trans ?_
  intro t ht
  exact (mem_removeAllUselessBiggerSuffix_transitions.1 ht).1

public theorem removeAllUselessTransitions_transitions_subset_biggerSuffix (A : DSA α Q) :
    A.removeAllUselessTransitions.transitions ⊆ A.removeAllUselessBiggerSuffix.transitions := by
  dsimp only [removeAllUselessTransitions]
  exact (iterate_removeOneUselessSelfLoop_spec _ _).1

/-- A length-1 transition that is not a non-accepting self-loop is never removed by
`removeAllUselessTransitions`. -/
public theorem mem_removeAllUselessTransitions_of_length_one {A : DSA α Q} {t : Transition α Q}
    (ht : t ∈ A.transitions) (hlen : t.label.length = 1) (hne : t.src ≠ t.dst ∨ t.src ∈ A.accept) :
    t ∈ A.removeAllUselessTransitions.transitions := by
  have ht1 : t ∈ A.removeAllUselessBiggerSuffix.transitions := by
    refine mem_removeAllUselessBiggerSuffix_transitions.2 ⟨ht, ?_⟩
    rintro ⟨_, t', ht', _, _, hne', hsuf', _⟩
    have hlt : t'.label.length < t.label.length :=
      Nat.lt_of_le_of_ne hsuf'.length_le
        (fun h => hne' (eq_of_isSuffix_of_length_eq hsuf' (List.suffix_refl _) h))
    have hpos : 0 < t'.label.length := List.length_pos_iff.2 (A.nonempty_label t' ht')
    omega
  have hkeep : ∀ (B : DSA α Q) (k : ℕ), t ∈ B.transitions → B.accept = A.accept →
      t ∈ (Nat.iterate removeOneUselessSelfLoop k B).transitions := by
    intro B k
    induction k generalizing B with
    | zero => intro h _; exact h
    | succ k ih =>
      intro hB haccB
      rw [Function.iterate_succ_apply]
      have hstep : t ∈ (removeOneUselessSelfLoop B).transitions ∧
          (removeOneUselessSelfLoop B).accept = A.accept := by
        classical
        dsimp only [removeOneUselessSelfLoop]
        split_ifs with h
        · refine ⟨mem_removeTransition_transitions.2 ⟨?_, hB⟩, haccB⟩
          intro heq
          have hsl := h.choose_spec
          rw [← heq] at hsl
          rcases hne with hneq | hacc
          · exact hneq hsl.2.1
          · exact hsl.2.2.1 (haccB.symm ▸ hacc)
        · exact ⟨hB, haccB⟩
      exact ih (removeOneUselessSelfLoop B) hstep.1 hstep.2
  dsimp only [removeAllUselessTransitions]
  exact hkeep A.removeAllUselessBiggerSuffix _ ht1 (removeAllUselessBiggerSuffix_accept A)

/-- Any minimal DSA is well-formed (any label `v` having a proper prefix ending in another label
`u` can never be triggered, so deleting it yields a strictly smaller equivalent DSA). -/
public theorem removeNonWellFormed_acceptsFrom_eq {A : DSA α Q} {t : Transition α Q}
    (ht : t ∈ A.transitions) {u v' : List α} (hu : u ∈ A.out t.src)
    (hv' : v' <+: t.label) (hv'ne : v' ≠ t.label) (huv' : u <:+ v') (p : Q) (w : List α) :
    w ∈ (A.removeTransition t).AcceptsFrom p ↔ w ∈ A.AcceptsFrom p := by
  have hv'lt : v'.length < t.label.length :=
    Nat.lt_of_le_of_ne hv'.length_le
      (fun h => hv'ne (eq_of_isPrefix_of_length_eq hv' (List.prefix_refl _) h))
  -- First show `t` can NEVER be used in any move of `A`.
  have hnever : ∀ x, ¬ A.IsMove t x := by
    intro x hm
    obtain ⟨pre, hpre⟩ := hm.longest.isSuffix
    have ⟨suf, hsuf⟩ := hv'
    have hpre_v' : pre ++ v' <+: x := ⟨suf, by rw [List.append_assoc, hsuf, hpre]⟩
    have hpre_ne : pre ++ v' ≠ x := by
      intro heq
      have h2 := congrArg List.length (heq.trans hpre.symm)
      simp only [List.length_append] at h2
      omega
    exact hm.no_proper_prefix (pre ++ v') hpre_v' hpre_ne u hu
      (huv'.trans (List.suffix_append pre v'))
  let A' := A.removeTransition t
  -- Every move in `A` is a move in `A'`, and vice versa!
  have hmove_iff : ∀ s x, A'.IsMove s x ↔ A.IsMove s x := by
    intro s x
    constructor
    · intro hm
      have hsmem := removeTransition_transitions_subset A t hm.mem_transitions
      have hnopref : ∀ y, y <+: x → y ≠ x → ∀ l ∈ A.out s.src, ¬ (l <:+ y) := by
        intro y hy hyne l hl hly
        by_cases hmatch : s.src = t.src ∧ l = t.label
        · obtain ⟨hsrc, hlbl⟩ := hmatch
          obtain ⟨pre, hpre⟩ := hlbl ▸ hly
          have ⟨suf, hsuf⟩ := hv'
          have hsub_y : pre ++ v' <+: y := ⟨suf, by rw [List.append_assoc, hsuf, hpre]⟩
          have hsub : pre ++ v' <+: x := hsub_y.trans hy
          have hsub_ne : pre ++ v' ≠ x := by
            intro heq
            have h2 := congrArg List.length hpre
            have h3 := hy.length_le
            have h4 := congrArg List.length heq
            simp only [List.length_append] at h2 h4
            omega
          have hu' : u ∈ A'.out s.src := by
            rw [hsrc]
            refine (mem_removeTransition_out_iff ht).2 ⟨hu, fun ⟨_, heq⟩ => ?_⟩
            have h1 := huv'.length_le
            rw [heq] at h1; omega
          exact hm.no_proper_prefix (pre ++ v') hsub hsub_ne u hu'
            (huv'.trans (List.suffix_append pre v'))
        · exact hm.no_proper_prefix y hy hyne l
            ((mem_removeTransition_out_iff ht).2 ⟨hl, hmatch⟩) hly
      refine ⟨hsmem, ⟨DSA.mem_out.2 ⟨s.dst, hsmem⟩, hm.longest.isSuffix, ?_⟩, hnopref⟩
      intro l hl hlx
      by_cases hmatch : s.src = t.src ∧ l = t.label
      · obtain ⟨hsrc, hlbl⟩ := hmatch
        obtain ⟨pre, hpre⟩ := hlbl ▸ hlx
        have ⟨suf, hsuf⟩ := hv'
        have hsub : pre ++ v' <+: x := ⟨suf, by rw [List.append_assoc, hsuf, hpre]⟩
        have hsub_ne : pre ++ v' ≠ x := by
          intro heq
          have h2 := congrArg List.length (heq.trans hpre.symm)
          simp only [List.length_append] at h2; omega
        exact False.elim (hnopref (pre ++ v') hsub hsub_ne u (hsrc.symm ▸ hu)
          (huv'.trans (List.suffix_append pre v')))
      · exact hm.longest.le_length l ((mem_removeTransition_out_iff ht).2 ⟨hl, hmatch⟩) hlx
    · intro hm
      have hsne : s ≠ t := fun heq => hnever x (heq ▸ hm)
      refine ⟨mem_removeTransition_transitions.2 ⟨hsne, hm.mem_transitions⟩,
        ⟨DSA.mem_out.2 ⟨s.dst, mem_removeTransition_transitions.2 ⟨hsne, hm.mem_transitions⟩⟩,
          hm.longest.isSuffix,
          fun l hl hlx => hm.longest.le_length l (removeTransition_out_subset A t s.src hl) hlx⟩,
        fun y hy hyne l hl hly => hm.no_proper_prefix y hy hyne l
          (removeTransition_out_subset A t s.src hl) hly⟩
  induction hlen : w.length using Nat.strong_induction_on generalizing p w with
  | ind n ih =>
    by_cases hno : A.HasNoMovePrefix p w
    · have hno' : A'.HasNoMovePrefix p w := by
        rw [hasNoMovePrefix_iff] at hno ⊢
        intro x hx l hl hlx
        exact hno x hx l (removeTransition_out_subset A t p hl) hlx
      rw [mem_acceptsFrom_of_hasNoMovePrefix hno', mem_acceptsFrom_of_hasNoMovePrefix hno]
      rfl
    · rw [hasNoMovePrefix_iff_no_move] at hno
      push Not at hno
      obtain ⟨w₁, hw₁p, s, hsrc, hm⟩ := hno
      obtain ⟨w₂, rfl⟩ := hw₁p
      have hw₂lt : w₂.length < n := by
        have hpos : 0 < w₁.length := List.length_pos_iff.2 hm.ne_nil
        rw [List.length_append] at hlen; omega
      rw [mem_acceptsFrom_of_isMove hsrc ((hmove_iff s w₁).2 hm),
        mem_acceptsFrom_of_isMove hsrc hm]
      exact ih w₂.length hw₂lt s.dst w₂ rfl

/-- Every minimal DSA is well-formed (Section 5 observation, line 1898). -/
public theorem IsMinimal.isWellFormed [Fintype Q] {A : DSA α Q} (hmin : A.IsMinimal) :
    A.IsWellFormed := by
  rw [isWellFormed_iff]
  intro q u hu v hv v' hv' hv'ne huv'
  obtain ⟨r, hr⟩ := DSA.mem_out.1 hv
  have hlang : (A.removeTransition ⟨q, v, r⟩).language = A.language := by
    ext w
    rw [language_eq_acceptsFrom_init, language_eq_acceptsFrom_init, removeTransition_init]
    exact removeNonWellFormed_acceptsFrom_eq hr hu hv' hv'ne huv' A.init w
  have hle := hmin.le_totalSize (A.removeTransition ⟨q, v, r⟩) hlang
  have hlt := removeTransition_totalSize_lt hr
  omega

/-- Every minimal DSA has no useless transitions (Section 5 observation, line 1855). -/
public theorem IsMinimal.hasNoUselessTransitions [Fintype Q] {A : DSA α Q} (hmin : A.IsMinimal) :
    A.HasNoUselessTransitions := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have hle := hmin.le_totalSize (A.removeTransition t) (removeUselessBiggerSuffix_language_eq ht)
    have hlt := removeTransition_totalSize_lt ht.1
    omega
  · intro t ht
    have hle := hmin.le_totalSize (A.removeTransition t)
      (removeUselessSelfLoop_language_eq hmin.isWellFormed ht)
    have hlt := removeTransition_totalSize_lt ht.1
    omega

end DSA

/-! ### Derived DSAs (Definition `def:derived-dsa` & Section 4.2 Theorem) -/

/-- **Definition `def:derived-dsa`**: The DSA derived from a complete DFA `M` using a
suffix-tracking set `S`, obtained by forming `inducedDSA M S` and removing all useless
transitions. -/
public noncomputable def derivedDSA {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hst : IsSuffixTrackingSet M S) : DSA α S :=
  (inducedDSA M S hst.start_mem hst.accept_sub).removeAllUselessTransitions

public theorem derivedDSA_eq {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hst : IsSuffixTrackingSet M S) :
    derivedDSA M S hst =
      (inducedDSA M S hst.start_mem hst.accept_sub).removeAllUselessTransitions := by
  rfl

/-- A DSA `A` is **derived from** a complete DFA `M` using `S` if `S` is suffix-tracking for `M`
and `A` is isomorphic to `derivedDSA M S hst` (Definition `def:derived-dsa`). -/
public def IsDerivedFrom {α : Type u} {Q : Type v} {Q' : Type w} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (A : DSA α Q') : Prop :=
  ∃ hst : IsSuffixTrackingSet M S, Nonempty (A.Isomorphic (derivedDSA M S hst))

public theorem isDerivedFrom_iff {α : Type u} {Q : Type v} {Q' : Type w} [Fintype α] [Fintype Q]
    {M : DFA α Q} {S : Set Q} {A : DSA α Q'} :
    IsDerivedFrom M S A ↔
      ∃ hst : IsSuffixTrackingSet M S, Nonempty (A.Isomorphic (derivedDSA M S hst)) :=
  Iff.rfl

/-- **Section 4.2 Theorem**: Every DSA derived from a complete DFA `M` using a suffix-tracking set
`S` is language-equivalent to `M`. -/
public theorem derivedDSA_language_eq {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    {M : DFA α Q} {S : Set Q} (hst : IsSuffixTrackingSet M S) :
    (derivedDSA M S hst).language = M.accepts := by
  dsimp only [derivedDSA]
  rw [DSA.removeAllUselessTransitions_language_eq
    (inducedDSA_isWellFormed M S hst.start_mem hst.accept_sub hst.well_formed)]
  exact inducedDSA_language_eq hst

/-- Language equivalence for any DSA isomorphic to `derivedDSA M S hst`. -/
public theorem isDerivedFrom_language_eq {α : Type u} {Q : Type v} {Q' : Type w}
    [Fintype α] [Fintype Q] {M : DFA α Q} {S : Set Q} {A : DSA α Q'}
    (hd : IsDerivedFrom M S A) :
    A.language = M.accepts := by
  obtain ⟨hst, ⟨iso⟩⟩ := hd
  exact iso.language_eq.trans (derivedDSA_language_eq hst)

end Papers.arxiv_2505_09353
