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

public import Papers.arxiv_2505_09353.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracking DFA Construction and Equivalence with DSAs

This module formalizes Section 4 (Definition `def:tracking-dfa` and Lemma
`lem:tracking-dfa-language-equivalent`) of Keerthan, Srivathsan, Venkatesh, and Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- Well-formed DSAs (`DSA.IsWellFormed`, Definition `def:well-formed-dsa`).
- Prefix sets `DSA.outPrefixes` and `DSA.outProperPrefixes`, with state-count bound
  `TrackingState.card_le_two_mul_totalSize`.
- The tracking DFA `trackingDFA` (which checks `A.out q` before `A.outProperPrefixes q` and is
  language-equivalent to `A` for *every* DSA `A`) and the literal Definition `def:tracking-dfa`
  automaton `literalTrackingDFA`.
- Proof that `trackingDFA A = literalTrackingDFA A` whenever `A.IsWellFormed`, together with a
  concrete 3-state counterexample (`literalTrackingDFA_not_language_equiv_general`) showing that
  literal Definition `def:tracking-dfa` does not preserve language on non-well-formed DSAs.
- Embedding of complete DFAs into DSAs (`ofCompleteDFA`) and the characterization that DSAs
  recognize exactly the regular languages (`isRegular_iff_exists_dsa`).
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

namespace DSA

variable {α : Type u} {Q : Type v}

/-! ### Well-formed DSAs and Outgoing Prefix Sets -/

/-- A DSA is **well-formed** if for every state `q`, no outgoing label `u ∈ Out(q)` is a suffix
of some proper prefix `v'` of an outgoing label `v ∈ Out(q)` (Definition `def:well-formed-dsa`).
-/
public def IsWellFormed (A : DSA α Q) : Prop :=
  ∀ q : Q, ∀ u ∈ A.out q, ∀ v ∈ A.out q, ∀ v', v' <+: v → v' ≠ v → ¬ (u <:+ v')

public theorem isWellFormed_iff {A : DSA α Q} :
    A.IsWellFormed ↔
      ∀ q : Q, ∀ u ∈ A.out q, ∀ v ∈ A.out q, ∀ v', v' <+: v → v' ≠ v → ¬ (u <:+ v') :=
  Iff.rfl

/-- The set `Out̄(q)` of all prefixes of words in `Out(q)`, always including the empty word `[]`
(Definition `def:tracking-dfa`). -/
public def outPrefixes (A : DSA α Q) (q : Q) : Set (List α) :=
  { β | β = [] ∨ ∃ u ∈ A.out q, β <+: u }

/-- The set of proper prefixes of words in `Out(q)`, together with `[]` (Section 4, line 761). -/
public def outProperPrefixes (A : DSA α Q) (q : Q) : Set (List α) :=
  { β | β = [] ∨ ∃ u ∈ A.out q, β <+: u ∧ β ≠ u }

public theorem mem_outPrefixes_iff {A : DSA α Q} {q : Q} {β : List α} :
    β ∈ A.outPrefixes q ↔ β = [] ∨ ∃ u ∈ A.out q, β <+: u :=
  Iff.rfl

public theorem mem_outProperPrefixes_iff {A : DSA α Q} {q : Q} {β : List α} :
    β ∈ A.outProperPrefixes q ↔ β = [] ∨ ∃ u ∈ A.out q, β <+: u ∧ β ≠ u :=
  Iff.rfl

public theorem nil_mem_outPrefixes (A : DSA α Q) (q : Q) : [] ∈ A.outPrefixes q :=
  Or.inl rfl

public theorem nil_mem_outProperPrefixes (A : DSA α Q) (q : Q) : [] ∈ A.outProperPrefixes q :=
  Or.inl rfl

public theorem outProperPrefixes_subset_outPrefixes (A : DSA α Q) (q : Q) :
    A.outProperPrefixes q ⊆ A.outPrefixes q := by
  intro β hβ
  rcases hβ with rfl | ⟨u, hu, hpref, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨u, hu, hpref⟩

public theorem out_subset_outPrefixes (A : DSA α Q) (q : Q) :
    A.out q ⊆ A.outPrefixes q :=
  fun u hu => Or.inr ⟨u, hu, List.prefix_refl u⟩

public theorem outPrefixes_prefixClosed (A : DSA α Q) (q : Q) {u v : List α}
    (h : u ++ v ∈ A.outPrefixes q) : u ∈ A.outPrefixes q := by
  rcases h with hnil | ⟨w, hw, hpref⟩
  · exact Or.inl (List.append_eq_nil_iff.1 hnil).1
  · exact Or.inr ⟨w, hw, (List.prefix_append u v).trans hpref⟩

public theorem outProperPrefixes_prefixClosed (A : DSA α Q) (q : Q) {u v : List α}
    (h : u ++ v ∈ A.outProperPrefixes q) : u ∈ A.outProperPrefixes q := by
  rcases h with hnil | ⟨w, hw, hpref, hne⟩
  · exact Or.inl (List.append_eq_nil_iff.1 hnil).1
  · refine Or.inr ⟨w, hw, (List.prefix_append u v).trans hpref, ?_⟩
    intro huw
    have hle : w.length ≤ (u ++ v).length := by rw [← huw, List.length_append]; omega
    exact hne (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl w)
      (le_antisymm hpref.length_le hle))

/-- Every nonempty prefix of a word in `Out(q)` that is not itself in `Out(q)` is a proper prefix
of some word in `Out(q)`. -/
public theorem mem_outProperPrefixes_of_mem_outPrefixes_not_out {A : DSA α Q} {q : Q} {β : List α}
    (hpref : β ∈ A.outPrefixes q) (hnot : β ∉ A.out q) : β ∈ A.outProperPrefixes q := by
  rcases hpref with rfl | ⟨u, hu, hp⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨u, hu, hp, ?_⟩
    rintro rfl
    exact hnot hu

/-- For a well-formed DSA, no word in `Out(q)` is a suffix of any word in `outProperPrefixes q`. -/
public theorem IsWellFormed.not_isSuffix_of_mem_outProperPrefixes {A : DSA α Q}
    (hwf : A.IsWellFormed) {q : Q} {u β : List α} (hu : u ∈ A.out q)
    (hβ : β ∈ A.outProperPrefixes q) : ¬ (u <:+ β) := by
  rcases hβ with rfl | ⟨v, hv, hpref, hne⟩
  · intro hsuf
    exact A.ne_nil_of_mem_out hu (List.suffix_nil.1 hsuf)
  · exact hwf q u hu v hv β hpref hne

/-- Finite set of all nonempty proper prefixes of a word `u`. -/
private def nonemptyProperPrefixes (u : List α) : List (List α) :=
  (List.range (u.length - 1)).map (fun i => u.take (i + 1))

private theorem mem_nonemptyProperPrefixes_iff {u β : List α} :
    β ∈ nonemptyProperPrefixes u ↔ β ≠ [] ∧ β <+: u ∧ β ≠ u := by
  simp only [nonemptyProperPrefixes, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlt : i + 1 < u.length := by omega
    refine ⟨?_, List.take_prefix _ _, ?_⟩
    · intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this
      omega
    · intro heq
      have := congrArg List.length heq
      simp only [List.length_take] at this
      omega
  · rintro ⟨hne, hpref, hneu⟩
    have hpos : 0 < β.length := List.length_pos_iff.2 hne
    have hlt : β.length < u.length :=
      Nat.lt_of_le_of_ne hpref.length_le
        (fun hlen => hneu (eq_of_isPrefix_of_length_eq hpref (List.prefix_refl u) hlen))
    refine ⟨β.length - 1, by omega, ?_⟩
    have hlen : β.length - 1 + 1 = β.length := by omega
    rw [hlen]
    obtain ⟨s, rfl⟩ := hpref
    simp

private theorem length_nonemptyProperPrefixes (u : List α) :
    (nonemptyProperPrefixes u).length = u.length - 1 := by
  simp [nonemptyProperPrefixes]

/-- Finite set of all prefixes of words in `Out(q)` (including `[]`). -/
public def outPrefixesFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) :
    Finset (List α) :=
  insert [] ((A.outFinset q).biUnion (fun u => u.inits.toFinset))

public theorem mem_outPrefixesFinset [DecidableEq α] [DecidableEq Q] {A : DSA α Q} {q : Q}
    {β : List α} : β ∈ A.outPrefixesFinset q ↔ β ∈ A.outPrefixes q := by
  simp only [outPrefixesFinset, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_inits, mem_outFinset, outPrefixes, Set.mem_ofPred_eq]

public theorem coe_outPrefixesFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) :
    (A.outPrefixesFinset q : Set (List α)) = A.outPrefixes q := by
  ext β; exact mem_outPrefixesFinset

/-- Finite set of nonempty proper prefixes of words in `Out(q)`. -/
public def outNonemptyProperPrefixesFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) :
    Finset (List α) :=
  (A.outFinset q).biUnion (fun u => (nonemptyProperPrefixes u).toFinset)

public theorem mem_outNonemptyProperPrefixesFinset [DecidableEq α] [DecidableEq Q] {A : DSA α Q}
    {q : Q} {β : List α} :
    β ∈ A.outNonemptyProperPrefixesFinset q ↔ β ∈ A.outProperPrefixes q ∧ β ≠ [] := by
  simp only [outNonemptyProperPrefixesFinset, Finset.mem_biUnion, List.mem_toFinset,
    mem_nonemptyProperPrefixes_iff, mem_outFinset, outProperPrefixes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, hne, hp, hneu⟩
    exact ⟨Or.inr ⟨u, hu, hp, hneu⟩, hne⟩
  · rintro ⟨rfl | ⟨u, hu, hp, hneu⟩, hne⟩
    · exact False.elim (hne rfl)
    · exact ⟨u, hu, hne, hp, hneu⟩

public theorem card_outNonemptyProperPrefixesFinset_le [DecidableEq α] [DecidableEq Q]
    (A : DSA α Q) (q : Q) :
    (A.outNonemptyProperPrefixesFinset q).card ≤ ∑ u ∈ A.outFinset q, u.length := by
  calc
    (A.outNonemptyProperPrefixesFinset q).card
      ≤ ∑ u ∈ A.outFinset q, (nonemptyProperPrefixes u).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ A.outFinset q, (nonemptyProperPrefixes u).length :=
        Finset.sum_le_sum fun u _ => List.toFinset_card_le _
    _ ≤ ∑ u ∈ A.outFinset q, u.length :=
        Finset.sum_le_sum fun u _ => by rw [length_nonemptyProperPrefixes]; omega

/-- Finite set of proper prefixes of words in `Out(q)` (including `[]`). -/
public def outProperPrefixesFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) :
    Finset (List α) :=
  insert [] (A.outNonemptyProperPrefixesFinset q)

public theorem mem_outProperPrefixesFinset [DecidableEq α] [DecidableEq Q] {A : DSA α Q} {q : Q}
    {β : List α} : β ∈ A.outProperPrefixesFinset q ↔ β ∈ A.outProperPrefixes q := by
  rw [outProperPrefixesFinset, Finset.mem_insert, mem_outNonemptyProperPrefixesFinset]
  by_cases h : β = []
  · subst h; simp [nil_mem_outProperPrefixes]
  · simp [h]

public theorem coe_outProperPrefixesFinset [DecidableEq α] [DecidableEq Q] (A : DSA α Q) (q : Q) :
    (A.outProperPrefixesFinset q : Set (List α)) = A.outProperPrefixes q := by
  ext β; exact mem_outProperPrefixesFinset

/-! ### Tracking DFA States and Size Bound -/

/-- States of the tracking DFA `M_A` for a DSA `A` (Definition `def:tracking-dfa`):
- `dsa q` represents `(q, ε)` (a "DSA state"),
- `pref q β hβ hne` represents `(q, β)` for a nonempty proper prefix `β` of some `u ∈ Out(q)`,
- `copy q` represents `q_{copy}`. -/
public inductive TrackingState (A : DSA α Q) : Type (max u v)
  /-- The DSA state `(q, ε)`. -/
  | dsa (q : Q) : TrackingState A
  /-- A proper-prefix tracking state `(q, β)` with `β ≠ []`. -/
  | pref (q : Q) (β : List α) (hβ : β ∈ A.outProperPrefixes q) (hne : β ≠ []) : TrackingState A
  /-- The non-accepting copy `q_{copy}` of `(q, ε)`. -/
  | copy (q : Q) : TrackingState A

namespace TrackingState

/-- The underlying DSA state `q` tracked by `s`. -/
public def state {A : DSA α Q} : TrackingState A → Q
  | dsa q => q
  | pref q _ _ _ => q
  | copy q => q

/-- The suffix word `β` tracked by `s` (`[]` for `dsa q` and `copy q`). -/
public def word {A : DSA α Q} : TrackingState A → List α
  | dsa _ => []
  | pref _ β _ _ => β
  | copy _ => []

/-- Whether `s` is a DSA state of the form `(q, ε)`. -/
public def isDSA {A : DSA α Q} : TrackingState A → Bool
  | dsa _ => true
  | pref _ _ _ _ => false
  | copy _ => false

@[simp] public theorem state_dsa {A : DSA α Q} (q : Q) : (dsa q : TrackingState A).state = q :=
  by rfl
@[simp] public theorem state_pref {A : DSA α Q} (q : Q) (β : List α)
    (hβ : β ∈ A.outProperPrefixes q) (hne : β ≠ []) :
    (pref q β hβ hne : TrackingState A).state = q := by rfl
@[simp] public theorem state_copy {A : DSA α Q} (q : Q) : (copy q : TrackingState A).state = q :=
  by rfl

@[simp] public theorem word_dsa {A : DSA α Q} (q : Q) : (dsa q : TrackingState A).word = [] :=
  by rfl
@[simp] public theorem word_pref {A : DSA α Q} (q : Q) (β : List α)
    (hβ : β ∈ A.outProperPrefixes q) (hne : β ≠ []) :
    (pref q β hβ hne : TrackingState A).word = β := by rfl
@[simp] public theorem word_copy {A : DSA α Q} (q : Q) : (copy q : TrackingState A).word = [] :=
  by rfl

@[simp] public theorem isDSA_dsa {A : DSA α Q} (q : Q) :
    (dsa q : TrackingState A).isDSA = true := by rfl
@[simp] public theorem isDSA_pref {A : DSA α Q} (q : Q) (β : List α)
    (hβ : β ∈ A.outProperPrefixes q) (hne : β ≠ []) :
    (pref q β hβ hne : TrackingState A).isDSA = false := by rfl
@[simp] public theorem isDSA_copy {A : DSA α Q} (q : Q) :
    (copy q : TrackingState A).isDSA = false := by rfl

public theorem word_mem_outProperPrefixes {A : DSA α Q} (s : TrackingState A) :
    s.word ∈ A.outProperPrefixes s.state := by
  cases s with
  | dsa q => exact A.nil_mem_outProperPrefixes q
  | pref q β hβ _ => exact hβ
  | copy q => exact A.nil_mem_outProperPrefixes q

/-- Two non-DSA tracking states in the same component with equal tracked words are equal. -/
public theorem eq_of_isDSA_false {A : DSA α Q} {s₁ s₂ : TrackingState A}
    (h₁ : s₁.isDSA = false) (h₂ : s₂.isDSA = false)
    (hq : s₁.state = s₂.state) (hw : s₁.word = s₂.word) : s₁ = s₂ := by
  cases s₁ with
  | dsa _ => simp at h₁
  | copy q₁ =>
    cases s₂ with
    | dsa _ => simp at h₂
    | copy q₂ => cases hq; rfl
    | pref q₂ β₂ _ hne₂ => exact False.elim (hne₂ hw.symm)
  | pref q₁ β₁ _ hne₁ =>
    cases s₂ with
    | dsa _ => simp at h₂
    | copy q₂ => exact False.elim (hne₁ hw)
    | pref q₂ β₂ _ _ =>
      simp only [state_pref, word_pref] at hq hw
      subst hq; subst hw; rfl

/-- Explicit equivalence between `TrackingState A` and a finite sum/sigma type, yielding `Fintype`
and an exact cardinality formula. -/
public def equivSum [DecidableEq α] [DecidableEq Q] (A : DSA α Q) :
    TrackingState A ≃
      (Q ⊕ Q) ⊕ Σ q : Q, { β : List α // β ∈ A.outNonemptyProperPrefixesFinset q } where
  toFun
    | dsa q => Sum.inl (Sum.inl q)
    | copy q => Sum.inl (Sum.inr q)
    | pref q β hβ hne =>
        Sum.inr ⟨q, ⟨β, (mem_outNonemptyProperPrefixesFinset).2 ⟨hβ, hne⟩⟩⟩
  invFun
    | Sum.inl (Sum.inl q) => dsa q
    | Sum.inl (Sum.inr q) => copy q
    | Sum.inr ⟨q, ⟨β, hβ⟩⟩ =>
        pref q β ((mem_outNonemptyProperPrefixesFinset).1 hβ).1
          ((mem_outNonemptyProperPrefixesFinset).1 hβ).2
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with (q | q) | ⟨q, ⟨β, hβ⟩⟩ <;> rfl

public noncomputable instance instFintype [Fintype Q] (A : DSA α Q) :
    Fintype (TrackingState A) := by
  classical
  exact Fintype.ofEquiv _ (equivSum A).symm

/-- Exact cardinality bound `|Q^{M_A}| ≤ 2 |Q| + ∑_{t ∈ Δ} |t.label|`. -/
public theorem card_le_two_card_add_sum [Fintype Q] (A : DSA α Q) :
    Fintype.card (TrackingState A) ≤
      2 * Fintype.card Q + ∑ t ∈ A.transitions, t.label.length := by
  classical
  rw [Fintype.card_congr (equivSum A)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
  rw [A.sum_label_length_eq_sum_out]
  have hsum : ∑ q : Q, (A.outNonemptyProperPrefixesFinset q).card ≤
      ∑ q : Q, ∑ u ∈ A.outFinset q, u.length :=
    Finset.sum_le_sum fun q _ => A.card_outNonemptyProperPrefixesFinset_le q
  omega

/-- State-count bound `|Q^{M_A}| ≤ 2 |A|` used in Section 4 (lines 949 and 977). -/
public theorem card_le_two_mul_totalSize [Fintype Q] (A : DSA α Q) :
    Fintype.card (TrackingState A) ≤ 2 * A.totalSize := by
  have h := card_le_two_card_add_sum A
  rw [DSA.totalSize_eq]
  omega

end TrackingState

/-! ### Longest-Suffix Selectors and Tracking DFA Definitions -/

/-- Select the unique longest suffix of `w` in `A.out q`, if one exists. -/
private noncomputable def longestOutSuffix (A : DSA α Q) (q : Q) (w : List α) : Option (List α) :=
  by
    classical
    exact if h : ∃ u ∈ A.outFinset q, u <:+ w then
      some (exists_isLongestSuffixIn_of_finset h).choose
    else none

private theorem longestOutSuffix_eq_some_iff {A : DSA α Q} {q : Q} {w u : List α} :
    A.longestOutSuffix q w = some u ↔ IsLongestSuffixIn (A.out q) u w := by
  classical
  unfold longestOutSuffix
  split_ifs with h
  · constructor
    · intro hEq
      have hEq' : (exists_isLongestSuffixIn_of_finset h).choose = u := Option.some.inj hEq
      rw [← hEq']
      exact (exists_isLongestSuffixIn_of_finset h).choose_spec.of_set_eq (A.coe_outFinset q)
    · intro hlong
      have hspec : IsLongestSuffixIn (A.out q) (exists_isLongestSuffixIn_of_finset h).choose w :=
        (exists_isLongestSuffixIn_of_finset h).choose_spec.of_set_eq (A.coe_outFinset q)
      exact congrArg some (hspec.unique hlong)
  · constructor
    · intro hEq; cases hEq
    · intro hlong
      exact False.elim (h ⟨u, mem_outFinset.2 hlong.mem, hlong.isSuffix⟩)

private theorem longestOutSuffix_eq_none_iff {A : DSA α Q} {q : Q} {w : List α} :
    A.longestOutSuffix q w = none ↔ ∀ u ∈ A.out q, ¬ (u <:+ w) := by
  classical
  unfold longestOutSuffix
  split_ifs with h
  · constructor
    · intro hEq; cases hEq
    · intro hall
      obtain ⟨u, hu, hsuf⟩ := h
      exact False.elim (hall u (mem_outFinset.1 hu) hsuf)
  · simp only [true_iff]
    intro u hu hsuf
    exact h ⟨u, mem_outFinset.2 hu, hsuf⟩

/-- Unique target state for an outgoing label `u ∈ A.out q`. -/
private noncomputable def targetOfOut (A : DSA α Q) (q : Q) (u : List α) (hu : u ∈ A.out q) : Q :=
  (DSA.mem_out.1 hu).choose

private theorem targetOfOut_mem (A : DSA α Q) (q : Q) (u : List α) (hu : u ∈ A.out q) :
    (⟨q, u, A.targetOfOut q u hu⟩ : Transition α Q) ∈ A.transitions :=
  (DSA.mem_out.1 hu).choose_spec

private theorem targetOfOut_eq {A : DSA α Q} {q q' : Q} {u : List α} (hu : u ∈ A.out q)
    (ht : (⟨q, u, q'⟩ : Transition α Q) ∈ A.transitions) : A.targetOfOut q u hu = q' :=
  A.deterministic _ (A.targetOfOut_mem q u hu) _ ht rfl rfl

/-- Select the unique longest suffix of `w` in `A.outProperPrefixes q` (always exists since `[]`
belongs to `A.outProperPrefixes q`). -/
private noncomputable def longestProperPrefixSuffix (A : DSA α Q) (q : Q) (w : List α) : List α :=
  by
    classical
    have h : ∃ γ ∈ A.outProperPrefixesFinset q, γ <:+ w :=
      ⟨[], mem_outProperPrefixesFinset.2 (A.nil_mem_outProperPrefixes q), List.nil_suffix⟩
    exact (exists_isLongestSuffixIn_of_finset h).choose

private theorem longestProperPrefixSuffix_spec (A : DSA α Q) (q : Q) (w : List α) :
    IsLongestSuffixIn (A.outProperPrefixes q) (A.longestProperPrefixSuffix q w) w := by
  classical
  unfold longestProperPrefixSuffix
  have h : ∃ γ ∈ A.outProperPrefixesFinset q, γ <:+ w :=
    ⟨[], mem_outProperPrefixesFinset.2 (A.nil_mem_outProperPrefixes q), List.nil_suffix⟩
  exact (exists_isLongestSuffixIn_of_finset h).choose_spec.of_set_eq
    (A.coe_outProperPrefixesFinset q)

/-- Select the unique longest suffix of `w` in `A.outPrefixes q` (used for literal Definition 4).
-/
private noncomputable def longestPrefixSuffix (A : DSA α Q) (q : Q) (w : List α) : List α :=
  by
    classical
    have h : ∃ γ ∈ A.outPrefixesFinset q, γ <:+ w :=
      ⟨[], mem_outPrefixesFinset.2 (A.nil_mem_outPrefixes q), List.nil_suffix⟩
    exact (exists_isLongestSuffixIn_of_finset h).choose

private theorem longestPrefixSuffix_spec (A : DSA α Q) (q : Q) (w : List α) :
    IsLongestSuffixIn (A.outPrefixes q) (A.longestPrefixSuffix q w) w := by
  classical
  unfold longestPrefixSuffix
  have h : ∃ γ ∈ A.outPrefixesFinset q, γ <:+ w :=
    ⟨[], mem_outPrefixesFinset.2 (A.nil_mem_outPrefixes q), List.nil_suffix⟩
  exact (exists_isLongestSuffixIn_of_finset h).choose_spec.of_set_eq (A.coe_outPrefixesFinset q)

/-- The **tracking DFA** `M_A` of a DSA `A` (Definition `def:tracking-dfa`, repaired so that
matching labels in `Out(q)` take priority over non-matching proper prefixes in `Out̄(q)`).
This coincides identically with `literalTrackingDFA` on all well-formed DSAs and is
language-equivalent to `A` for *every* DSA `A`. -/
public noncomputable def trackingDFA (A : DSA α Q) : DFA α (TrackingState A) where
  start := .dsa A.init
  accept := { s | ∃ q ∈ A.accept, s = .dsa q }
  step s a :=
    let q := s.state
    let w := s.word ++ [a]
    match h : A.longestOutSuffix q w with
    | some u =>
        let hu : u ∈ A.out q := (longestOutSuffix_eq_some_iff.1 h).mem
        .dsa (A.targetOfOut q u hu)
    | none =>
        let β' := A.longestProperPrefixSuffix q w
        if hnil : β' = [] then .copy q
        else .pref q β' (A.longestProperPrefixSuffix_spec q w).mem hnil

/-- The literal Definition `def:tracking-dfa` automaton `M_A^{lit}`, which takes the longest
suffix `β'` of `β a` in `Out̄(q)` before testing membership `β' ∈ Out(q)`. -/
public noncomputable def literalTrackingDFA (A : DSA α Q) : DFA α (TrackingState A) where
  start := .dsa A.init
  accept := { s | ∃ q ∈ A.accept, s = .dsa q }
  step s a := by
    classical
    let q := s.state
    let w := s.word ++ [a]
    let β' := A.longestPrefixSuffix q w
    exact if hout : β' ∈ A.out q then
      .dsa (A.targetOfOut q β' hout)
    else if hnil : β' = [] then
      .copy q
    else
      .pref q β' (mem_outProperPrefixes_of_mem_outPrefixes_not_out
        (A.longestPrefixSuffix_spec q w).mem hout) hnil

/-- Start state of `trackingDFA A`. -/
public theorem trackingDFA_start (A : DSA α Q) : (trackingDFA A).start = .dsa A.init := by
  rfl

/-- Acceptance predicate of `trackingDFA A`. -/
public theorem mem_trackingDFA_accept {A : DSA α Q} {s : TrackingState A} :
    s ∈ (trackingDFA A).accept ↔ ∃ q ∈ A.accept, s = .dsa q :=
  Iff.rfl

/-- Transition characterization of `trackingDFA` when `s.word ++ [a]` has a suffix in `Out(q)`. -/
public theorem trackingDFA_step_of_mem_out {A : DSA α Q} {s : TrackingState A} {a : α}
    {u : List α} {q' : Q}
    (hlong : IsLongestSuffixIn (A.out s.state) u (s.word ++ [a]))
    (ht : (⟨s.state, u, q'⟩ : Transition α Q) ∈ A.transitions) :
    (trackingDFA A).step s a = .dsa q' := by
  have hsome : A.longestOutSuffix s.state (s.word ++ [a]) = some u :=
    longestOutSuffix_eq_some_iff.2 hlong
  simp only [trackingDFA]
  split
  · rename_i u₀ heq
    have hu : u₀ = u := Option.some.inj (heq.symm.trans hsome)
    subst hu
    exact congrArg TrackingState.dsa (A.targetOfOut_eq _ ht)
  · rename_i heq
    rw [hsome] at heq
    cases heq

/-- Transition characterization of `trackingDFA` when `s.word ++ [a]` has no suffix in `Out(q)`
and its longest suffix in `outProperPrefixes q` is empty. -/
public theorem trackingDFA_step_of_no_out_nil {A : DSA α Q} {s : TrackingState A} {a : α}
    (hno : ∀ u ∈ A.out s.state, ¬ (u <:+ s.word ++ [a]))
    (hlong : IsLongestSuffixIn (A.outProperPrefixes s.state) [] (s.word ++ [a])) :
    (trackingDFA A).step s a = .copy s.state := by
  have hnone : A.longestOutSuffix s.state (s.word ++ [a]) = none :=
    longestOutSuffix_eq_none_iff.2 hno
  have hβ : A.longestProperPrefixSuffix s.state (s.word ++ [a]) = [] :=
    (A.longestProperPrefixSuffix_spec s.state (s.word ++ [a])).unique hlong
  simp only [trackingDFA]
  split
  · rename_i u heq
    rw [hnone] at heq; cases heq
  · simp [hβ]

/-- Transition characterization of `trackingDFA` when `s.word ++ [a]` has no suffix in `Out(q)`
and its longest suffix in `outProperPrefixes q` is nonempty `β'`. -/
public theorem trackingDFA_step_of_no_out_ne_nil {A : DSA α Q} {s : TrackingState A} {a : α}
    {β' : List α} (hno : ∀ u ∈ A.out s.state, ¬ (u <:+ s.word ++ [a]))
    (hlong : IsLongestSuffixIn (A.outProperPrefixes s.state) β' (s.word ++ [a]))
    (hne : β' ≠ []) :
    (trackingDFA A).step s a = .pref s.state β' hlong.mem hne := by
  have hnone : A.longestOutSuffix s.state (s.word ++ [a]) = none :=
    longestOutSuffix_eq_none_iff.2 hno
  have hβ : A.longestProperPrefixSuffix s.state (s.word ++ [a]) = β' :=
    (A.longestProperPrefixSuffix_spec s.state (s.word ++ [a])).unique hlong
  simp only [trackingDFA]
  split
  · rename_i u heq
    rw [hnone] at heq; cases heq
  · simp [hβ, hne]

/-- For every `q` and `a`, `copy q` and `dsa q` have identical outgoing transitions in
`trackingDFA A`. -/
public theorem trackingDFA_step_copy (A : DSA α Q) (q : Q) (a : α) :
    (trackingDFA A).step (.copy q) a = (trackingDFA A).step (.dsa q) a := by
  rfl

/-- Transition characterization of `literalTrackingDFA` when the longest prefix-suffix `β'`
belongs to `Out(s.state)`. -/
private theorem literalTrackingDFA_step_of_mem_out {A : DSA α Q} {s : TrackingState A} {a : α}
    {β' : List α} {q' : Q}
    (hlong : IsLongestSuffixIn (A.outPrefixes s.state) β' (s.word ++ [a]))
    (ht : (⟨s.state, β', q'⟩ : Transition α Q) ∈ A.transitions) :
    (literalTrackingDFA A).step s a = .dsa q' := by
  classical
  have hβ : A.longestPrefixSuffix s.state (s.word ++ [a]) = β' :=
    (A.longestPrefixSuffix_spec s.state (s.word ++ [a])).unique hlong
  have hout : β' ∈ A.out s.state := DSA.mem_out.2 ⟨q', ht⟩
  change (if h1 : A.longestPrefixSuffix s.state (s.word ++ [a]) ∈ A.out s.state then _ else _) = _
  split_ifs with h1
  · exact congrArg TrackingState.dsa (A.targetOfOut_eq h1 (hβ ▸ ht))
  · exact False.elim (h1 (hβ ▸ hout))
  · exact False.elim (h1 (hβ ▸ hout))

/-- Transition characterization of `literalTrackingDFA` when the longest prefix-suffix is `[]`. -/
private theorem literalTrackingDFA_step_of_nil {A : DSA α Q} {s : TrackingState A} {a : α}
    (hlong : IsLongestSuffixIn (A.outPrefixes s.state) [] (s.word ++ [a])) :
    (literalTrackingDFA A).step s a = .copy s.state := by
  classical
  have hβ : A.longestPrefixSuffix s.state (s.word ++ [a]) = [] :=
    (A.longestPrefixSuffix_spec s.state (s.word ++ [a])).unique hlong
  change (if h1 : A.longestPrefixSuffix s.state (s.word ++ [a]) ∈ A.out s.state then _
    else if h2 : A.longestPrefixSuffix s.state (s.word ++ [a]) = [] then _ else _) = _
  split_ifs with h1
  · exact False.elim (A.ne_nil_of_mem_out h1 hβ)
  · rfl

/-- Transition characterization of `literalTrackingDFA` when the longest prefix-suffix `β'` is
nonempty and not in `Out(s.state)`. -/
private theorem literalTrackingDFA_step_of_not_out_ne_nil {A : DSA α Q} {s : TrackingState A}
    {a : α} {β' : List α}
    (hlong : IsLongestSuffixIn (A.outPrefixes s.state) β' (s.word ++ [a]))
    (hnot : β' ∉ A.out s.state) (hne : β' ≠ []) :
    (literalTrackingDFA A).step s a =
      .pref s.state β' (mem_outProperPrefixes_of_mem_outPrefixes_not_out hlong.mem hnot) hne := by
  classical
  have hβ : A.longestPrefixSuffix s.state (s.word ++ [a]) = β' :=
    (A.longestPrefixSuffix_spec s.state (s.word ++ [a])).unique hlong
  change (if h1 : A.longestPrefixSuffix s.state (s.word ++ [a]) ∈ A.out s.state then _
    else if h2 : A.longestPrefixSuffix s.state (s.word ++ [a]) = [] then _ else _) = _
  split_ifs with h1 h2
  · exact False.elim (hnot (hβ ▸ h1))
  · exact False.elim (hne (hβ ▸ h2))
  · simp [hβ]

/-- On any well-formed DSA, `trackingDFA A` and `literalTrackingDFA A` are identical. -/
public theorem trackingDFA_eq_literalTrackingDFA_of_wellFormed {A : DSA α Q}
    (hwf : A.IsWellFormed) : trackingDFA A = literalTrackingDFA A := by
  classical
  have hstep : (trackingDFA A).step = (literalTrackingDFA A).step := by
    funext s a
    set q := s.state
    set w := s.word ++ [a]
    set β' := A.longestPrefixSuffix q w
    have hβ'spec : IsLongestSuffixIn (A.outPrefixes q) β' w := A.longestPrefixSuffix_spec q w
    by_cases hout : ∃ u ∈ A.out q, u <:+ w
    · obtain ⟨u₀, hu₀, hu₀w⟩ := hout
      obtain ⟨u, hulong_fin⟩ := exists_isLongestSuffixIn_of_finset
        (U := A.outFinset q) ⟨u₀, mem_outFinset.2 hu₀, hu₀w⟩
      have hulong : IsLongestSuffixIn (A.out q) u w := hulong_fin.of_set_eq (A.coe_outFinset q)
      have hβ'out : β' ∈ A.out q := by
        by_contra hnot
        have hprop : β' ∈ A.outProperPrefixes q :=
          mem_outProperPrefixes_of_mem_outPrefixes_not_out hβ'spec.mem hnot
        have huβ : u <:+ β' :=
          hβ'spec.isSuffix_of_mem (A.out_subset_outPrefixes q hulong.mem) hulong.isSuffix
        exact hwf.not_isSuffix_of_mem_outProperPrefixes hulong.mem hprop huβ
      have hβ'eq : β' = u :=
        (hulong.unique ⟨hβ'out, hβ'spec.isSuffix, fun γ hγ hγw =>
          hβ'spec.le_length γ (A.out_subset_outPrefixes q hγ) hγw⟩).symm
      obtain ⟨q', ht⟩ := DSA.mem_out.1 hulong.mem
      rw [trackingDFA_step_of_mem_out hulong ht,
        literalTrackingDFA_step_of_mem_out hβ'spec (hβ'eq ▸ ht)]
    · push Not at hout
      have hβ'not : β' ∉ A.out q := fun hmem => hout β' hmem hβ'spec.isSuffix
      have hβ'prop : β' ∈ A.outProperPrefixes q :=
        mem_outProperPrefixes_of_mem_outPrefixes_not_out hβ'spec.mem hβ'not
      have hβ'long : IsLongestSuffixIn (A.outProperPrefixes q) β' w :=
        ⟨hβ'prop, hβ'spec.isSuffix, fun γ hγ hγw =>
          hβ'spec.le_length γ (A.outProperPrefixes_subset_outPrefixes q hγ) hγw⟩
      by_cases hnil : β' = []
      · have hβ'long0 : IsLongestSuffixIn (A.outProperPrefixes q) [] w := by rwa [hnil] at hβ'long
        have hβ'spec0 : IsLongestSuffixIn (A.outPrefixes q) [] w := by rwa [hnil] at hβ'spec
        rw [trackingDFA_step_of_no_out_nil hout hβ'long0, literalTrackingDFA_step_of_nil hβ'spec0]
      · rw [trackingDFA_step_of_no_out_ne_nil hout hβ'long hnil,
          literalTrackingDFA_step_of_not_out_ne_nil hβ'spec hβ'not hnil]
  cases h1 : trackingDFA A with | mk st₁ start₁ acc₁ =>
  cases h2 : literalTrackingDFA A with | mk st₂ start₂ acc₂ =>
  have hst : st₁ = st₂ := by
    have := hstep
    rw [h1, h2] at this
    exact this
  have hstart : start₁ = start₂ := by
    have h1' : (trackingDFA A).start = .dsa A.init := rfl
    have h2' : (literalTrackingDFA A).start = .dsa A.init := rfl
    rw [h1] at h1'; rw [h2] at h2'
    exact h1'.trans h2'.symm
  have hacc : acc₁ = acc₂ := by
    have h1' : (trackingDFA A).accept = { s | ∃ q ∈ A.accept, s = .dsa q } := rfl
    have h2' : (literalTrackingDFA A).accept = { s | ∃ q ∈ A.accept, s = .dsa q } := rfl
    rw [h1] at h1'; rw [h2] at h2'
    exact h1'.trans h2'.symm
  subst hst; subst hstart; subst hacc; rfl

/-! ### The Four Tracking-DFA Invariants and Lemma `lem:tracking-dfa-language-equivalent` -/

/-- Invariant 1 (Lemma `lem:tracking-dfa-language-equivalent`): if no prefix of `w` has a suffix
in `Out(q)`, then the run of `trackingDFA A` from `(q, ε)` on `w` stays in component `q`, never
re-enters a DSA state on nonempty prefixes, and ends at a state whose tracked word is the longest
suffix of `w` in `outProperPrefixes q`. -/
public theorem trackingDFA_evalFrom_of_hasNoMovePrefix {A : DSA α Q} {q : Q} {w : List α}
    (hno : A.HasNoMovePrefix q w) :
    ((trackingDFA A).evalFrom (.dsa q) w).state = q ∧
    (w ≠ [] → ((trackingDFA A).evalFrom (.dsa q) w).isDSA = false) ∧
    IsLongestSuffixIn (A.outProperPrefixes q) ((trackingDFA A).evalFrom (.dsa q) w).word w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun h => False.elim (h rfl),
      ⟨A.nil_mem_outProperPrefixes q, List.nil_suffix, ?_⟩⟩
    intro γ _ hγ
    simp [List.suffix_nil.1 hγ]
  | append_singleton w' a ih =>
    have hnow' : A.HasNoMovePrefix q w' := hasNoMovePrefix_iff.2 fun u hu =>
      (hasNoMovePrefix_iff.1 hno) u (hu.trans (List.prefix_append w' [a]))
    obtain ⟨hstate', _, hlong'⟩ := ih hnow'
    set s := (trackingDFA A).evalFrom (.dsa q) w'
    have hstep_eq : (trackingDFA A).evalFrom (.dsa q) (w' ++ [a]) = (trackingDFA A).step s a :=
      DFA.evalFrom_append_singleton _ _ _ _
    rw [hstep_eq]
    have hno_step : ∀ u ∈ A.out s.state, ¬ (u <:+ s.word ++ [a]) := by
      rw [hstate']
      intro u hu hsuf
      have huw : u <:+ w' ++ [a] := by
        obtain ⟨p, hp⟩ := hlong'.isSuffix
        exact hsuf.trans ⟨p, by rw [← List.append_assoc, hp]⟩
      exact (hasNoMovePrefix_iff.1 hno) (w' ++ [a]) (List.prefix_refl _) u hu huw
    have hiff : ∀ γ ∈ A.outProperPrefixes q, γ <:+ w' ++ [a] ↔ γ <:+ s.word ++ [a] :=
      fun γ hγ => isSuffix_append_singleton_iff_of_prefixClosed'
        (fun _ _ h => A.outProperPrefixes_prefixClosed q h) hlong' a hγ
    let β' := A.longestProperPrefixSuffix q (s.word ++ [a])
    have hβ's : IsLongestSuffixIn (A.outProperPrefixes q) β' (s.word ++ [a]) :=
      A.longestProperPrefixSuffix_spec q (s.word ++ [a])
    have hβ'w : IsLongestSuffixIn (A.outProperPrefixes q) β' (w' ++ [a]) :=
      ⟨hβ's.mem, (hiff β' hβ's.mem).2 hβ's.isSuffix,
        fun γ hγ hγw => hβ's.le_length γ hγ ((hiff γ hγ).1 hγw)⟩
    by_cases hnil : β' = []
    · have hst : (trackingDFA A).step s a = .copy q := by
        have hβ's0 : IsLongestSuffixIn (A.outProperPrefixes q) [] (s.word ++ [a]) := by
          rwa [hnil] at hβ's
        have := trackingDFA_step_of_no_out_nil (s := s) (a := a) hno_step (hstate'.symm ▸ hβ's0)
        rwa [hstate'] at this
      rw [hst]
      have hβ'w0 : IsLongestSuffixIn (A.outProperPrefixes q) [] (w' ++ [a]) := by
        rwa [hnil] at hβ'w
      exact ⟨rfl, fun _ => rfl, hβ'w0⟩
    · have hst : (trackingDFA A).step s a = .pref q β' hβ's.mem hnil := by
        have := trackingDFA_step_of_no_out_ne_nil (s := s) (a := a) hno_step
          (hstate'.symm ▸ hβ's) hnil
        simpa [hstate'] using this
      rw [hst]
      exact ⟨rfl, fun _ => rfl, hβ'w⟩

/-- Invariant 2 (Lemma `lem:tracking-dfa-language-equivalent`): if `q --[u / w]--> q'` is a move
of `A`, then the run of `trackingDFA A` from `(q, ε)` on `w` stays in non-DSA states of component
`q` on all nonempty proper prefixes of `w`, and ends at `(q', ε)`. -/
public theorem trackingDFA_evalFrom_of_isMove {A : DSA α Q} {t : Transition α Q} {w : List α}
    (hmv : A.IsMove t w) :
    (trackingDFA A).evalFrom (.dsa t.src) w = .dsa t.dst ∧
    ∀ p, p <+: w → p ≠ [] → p ≠ w →
      ((trackingDFA A).evalFrom (.dsa t.src) p).state = t.src ∧
      ((trackingDFA A).evalFrom (.dsa t.src) p).isDSA = false := by
  have hne : w ≠ [] := hmv.ne_nil
  have hdecomp : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  set w' := w.dropLast
  set a := w.getLast hne
  have hnow' : A.HasNoMovePrefix t.src w' := by
    rw [hasNoMovePrefix_iff]
    intro p hp l hl hsuf
    have hp_w : p <+: w := hp.trans (by rw [← hdecomp]; exact List.prefix_append w' [a])
    have hp_ne : p ≠ w := by
      intro heq
      have hle : p.length ≤ w'.length := hp.length_le
      have hlen : w'.length + 1 = w.length := by
        have := congrArg List.length hdecomp
        simp only [List.length_append, List.length_singleton] at this
        exact this
      rw [heq] at hle
      omega
    exact hmv.no_proper_prefix p hp_w hp_ne l hl hsuf
  obtain ⟨hstate', _, hlong'⟩ := trackingDFA_evalFrom_of_hasNoMovePrefix hnow'
  set s := (trackingDFA A).evalFrom (.dsa t.src) w'
  have htlbl_long : IsLongestSuffixIn (A.out t.src) t.label (s.word ++ [a]) := by
    refine ⟨hmv.longest.mem, ?_, ?_⟩
    · obtain ⟨γ, hγeq, hγw'⟩ :=
        exists_prefix_of_isSuffix_append_singleton (A.nonempty_label t hmv.mem_transitions)
          (hdecomp.symm ▸ hmv.longest.isSuffix)
      have hγprop : γ ∈ A.outProperPrefixes t.src := by
        refine Or.inr ⟨t.label, hmv.longest.mem, ?_, ?_⟩
        · rw [hγeq]; exact List.prefix_append γ [a]
        · intro heq
          rw [heq] at hγeq
          have := congrArg List.length hγeq
          simp only [List.length_append, List.length_singleton] at this
          omega
      have hγs : γ <:+ s.word := hlong'.isSuffix_of_mem hγprop hγw'
      obtain ⟨p, hp⟩ := hγs
      exact ⟨p, by rw [hγeq, ← List.append_assoc, hp]⟩
    · intro l hl hls
      have hlw : l <:+ w := by
        obtain ⟨p, hp⟩ := hlong'.isSuffix
        rw [← hdecomp]
        exact hls.trans ⟨p, by rw [← List.append_assoc, hp]⟩
      exact hmv.longest.le_length l hl hlw
  refine ⟨?_, ?_⟩
  · rw [← hdecomp, DFA.evalFrom_append_singleton]
    have ht' : (⟨s.state, t.label, t.dst⟩ : Transition α Q) ∈ A.transitions := by
      rw [hstate']
      exact hmv.mem_transitions
    exact trackingDFA_step_of_mem_out (hstate'.symm ▸ htlbl_long) ht'
  · intro p hpw hpne hpnew
    have hpw' : p <+: w' := by
      have hlt : p.length < w.length :=
        Nat.lt_of_le_of_ne hpw.length_le
          (fun hlen => hpnew (eq_of_isPrefix_of_length_eq hpw (List.prefix_refl w) hlen))
      have hlen : w'.length + 1 = w.length := by
        have := congrArg List.length hdecomp
        simp only [List.length_append, List.length_singleton] at this
        exact this
      have hle : p.length ≤ w'.length := by omega
      exact isPrefix_of_isPrefix_of_length_le hpw
        (by rw [← hdecomp]; exact List.prefix_append w' [a]) hle
    have hnop : A.HasNoMovePrefix t.src p :=
      hasNoMovePrefix_iff.2 fun u hu => (hasNoMovePrefix_iff.1 hnow') u (hu.trans hpw')
    obtain ⟨hst, hnd, _⟩ := trackingDFA_evalFrom_of_hasNoMovePrefix hnop
    exact ⟨hst, hnd hpne⟩

/-- Invariant 3 (Lemma `lem:tracking-dfa-language-equivalent`): if the run of `trackingDFA A` from
`(q, ε)` on `w` visits no DSA state on any nonempty prefix of `w`, then `A.HasNoMovePrefix q w`,
the final state lies in component `q`, and its word is the longest suffix of `w` in
`outProperPrefixes q`. -/
public theorem trackingDFA_hasNoMovePrefix_of_stays_nonDSA {A : DSA α Q} {q : Q} {w : List α}
    (hstay : ∀ p, p <+: w → p ≠ [] → ((trackingDFA A).evalFrom (.dsa q) p).isDSA = false) :
    A.HasNoMovePrefix q w ∧
    ((trackingDFA A).evalFrom (.dsa q) w).state = q ∧
    IsLongestSuffixIn (A.outProperPrefixes q) ((trackingDFA A).evalFrom (.dsa q) w).word w := by
  have hno : A.HasNoMovePrefix q w := by
    rw [hasNoMovePrefix_iff_no_move]
    intro p hpw t hsrc hmv
    have hev := (trackingDFA_evalFrom_of_isMove hmv).1
    rw [hsrc] at hev
    have := hstay p hpw hmv.ne_nil
    rw [hev] at this
    simp at this
  obtain ⟨hst, _, hlong⟩ := trackingDFA_evalFrom_of_hasNoMovePrefix hno
  exact ⟨hno, hst, hlong⟩

/-- Invariant 4 (Lemma `lem:tracking-dfa-language-equivalent`): if `w ≠ []`, the run of
`trackingDFA A` from `(q, ε)` on `w` ends at `(q', ε)`, and no nonempty proper prefix of `w` lands
in a DSA state, then there is a move `q --[u / w]--> q'` in `A`. -/
public theorem trackingDFA_exists_move_of_first_dsa {A : DSA α Q} {q q' : Q} {w : List α}
    (hne : w ≠ [])
    (hend : (trackingDFA A).evalFrom (.dsa q) w = .dsa q')
    (hinter : ∀ p, p <+: w → p ≠ [] → p ≠ w →
      ((trackingDFA A).evalFrom (.dsa q) p).isDSA = false) :
    ∃ u, A.IsMove ⟨q, u, q'⟩ w := by
  have hdecomp : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  set w' := w.dropLast
  set a := w.getLast hne
  have hstay' : ∀ p, p <+: w' → p ≠ [] → ((trackingDFA A).evalFrom (.dsa q) p).isDSA = false := by
    intro p hpw' hpne
    have hpw : p <+: w := hpw'.trans (by rw [← hdecomp]; exact List.prefix_append w' [a])
    have hpnew : p ≠ w := by
      intro heq
      have hlen : w'.length + 1 = w.length := by
        have := congrArg List.length hdecomp
        simp only [List.length_append, List.length_singleton] at this
        exact this
      have := hpw'.length_le
      rw [heq] at this; omega
    exact hinter p hpw hpne hpnew
  obtain ⟨hnow', hst', hlong'⟩ := trackingDFA_hasNoMovePrefix_of_stays_nonDSA hstay'
  set s := (trackingDFA A).evalFrom (.dsa q) w'
  rw [← hdecomp, DFA.evalFrom_append_singleton] at hend
  cases hlos : A.longestOutSuffix s.state (s.word ++ [a]) with
  | none =>
    have hno_step : ∀ u ∈ A.out s.state, ¬ (u <:+ s.word ++ [a]) :=
      longestOutSuffix_eq_none_iff.1 hlos
    set β' := A.longestProperPrefixSuffix s.state (s.word ++ [a])
    have hβ' := A.longestProperPrefixSuffix_spec s.state (s.word ++ [a])
    by_cases hβnil : β' = []
    · have hβ'0 : IsLongestSuffixIn (A.outProperPrefixes s.state) [] (s.word ++ [a]) :=
        Eq.subst (motive := fun x =>
          IsLongestSuffixIn (A.outProperPrefixes s.state) x (s.word ++ [a])) hβnil hβ'
      rw [trackingDFA_step_of_no_out_nil hno_step hβ'0] at hend
      cases hend
    · rw [trackingDFA_step_of_no_out_ne_nil hno_step hβ' hβnil] at hend
      cases hend
  | some u =>
    have hlong_s : IsLongestSuffixIn (A.out s.state) u (s.word ++ [a]) :=
      longestOutSuffix_eq_some_iff.1 hlos
    have htarget : (trackingDFA A).step s a = .dsa (A.targetOfOut s.state u hlong_s.mem) :=
      trackingDFA_step_of_mem_out hlong_s (A.targetOfOut_mem s.state u hlong_s.mem)
    rw [htarget] at hend
    have hq'eq : A.targetOfOut s.state u hlong_s.mem = q' := TrackingState.dsa.inj hend
    have htmem : (⟨q, u, q'⟩ : Transition α Q) ∈ A.transitions := by
      have h0 := A.targetOfOut_mem s.state u hlong_s.mem
      have hteq : (⟨s.state, u, A.targetOfOut s.state u hlong_s.mem⟩ : Transition α Q) =
          ⟨q, u, q'⟩ := Transition.ext hst' rfl hq'eq
      rwa [hteq] at h0
    rw [hst'] at hlong_s
    refine ⟨u, ⟨htmem, ?_, ?_⟩⟩
    · refine ⟨hlong_s.mem, ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hlong'.isSuffix
        rw [← hdecomp]
        exact hlong_s.isSuffix.trans ⟨p, by rw [← List.append_assoc, hp]⟩
      · intro l hl hlw
        obtain ⟨γ, hγeq, hγw'⟩ :=
          exists_prefix_of_isSuffix_append_singleton (A.ne_nil_of_mem_out hl)
            (hdecomp.symm ▸ hlw)
        have hγprop : γ ∈ A.outProperPrefixes q := by
          refine Or.inr ⟨l, hl, ?_, ?_⟩
          · rw [hγeq]; exact List.prefix_append γ [a]
          · intro heq
            rw [heq] at hγeq
            have := congrArg List.length hγeq
            simp only [List.length_append, List.length_singleton] at this
            omega
        have hγs : γ <:+ s.word := hlong'.isSuffix_of_mem hγprop hγw'
        obtain ⟨p, hp⟩ := hγs
        exact hlong_s.le_length l hl ⟨p, by rw [hγeq, ← List.append_assoc, hp]⟩
    · intro p hpw hpnew l hl hlp
      have hpw' : p <+: w' := by
        have hlt : p.length < w.length :=
          Nat.lt_of_le_of_ne hpw.length_le
            (fun hlen => hpnew (eq_of_isPrefix_of_length_eq hpw (List.prefix_refl w) hlen))
        have hlen : w'.length + 1 = w.length := by
          have := congrArg List.length hdecomp
          simp only [List.length_append, List.length_singleton] at this
          exact this
        exact isPrefix_of_isPrefix_of_length_le hpw
          (by rw [← hdecomp]; exact List.prefix_append w' [a]) (by omega)
      exact (hasNoMovePrefix_iff.1 hnow') p hpw' l hl hlp

/-- Residual-language equivalence: for every state `q` of a DSA `A`, `(q, ε)` in `trackingDFA A`
has the exact same residual language as `q` in `A`. -/
public theorem trackingDFA_acceptsFrom (A : DSA α Q) (q : Q) :
    (trackingDFA A).acceptsFrom (.dsa q) = A.AcceptsFrom q := by
  ext w
  constructor
  · induction hlen : w.length using Nat.strong_induction_on generalizing q w with
    | ind n ih =>
      intro hw
      rw [DFA.mem_acceptsFrom, mem_trackingDFA_accept] at hw
      obtain ⟨qEnd, hqEndAcc, hev⟩ := hw
      by_cases hwnil : w = []
      · subst hwnil
        rw [DFA.evalFrom_nil] at hev
        cases hev
        exact mem_acceptsFrom_nil.2 hqEndAcc
      · classical
        have hex : ∃ m, ∃ p, p.length = m ∧ p <+: w ∧ p ≠ [] ∧
            ((trackingDFA A).evalFrom (.dsa q) p).isDSA = true :=
          ⟨w.length, w, rfl, List.prefix_refl w, hwnil, by rw [hev]; rfl⟩
        obtain ⟨p, hplen, hpw, hpne, hpdsa⟩ := Nat.find_spec hex
        have hinter : ∀ p', p' <+: p → p' ≠ [] → p' ≠ p →
            ((trackingDFA A).evalFrom (.dsa q) p').isDSA = false := by
          intro p' hp'p hp'ne hp'nep
          by_contra hnot
          have htrue : ((trackingDFA A).evalFrom (.dsa q) p').isDSA = true := by
            cases h : ((trackingDFA A).evalFrom (.dsa q) p').isDSA
            · exact False.elim (hnot h)
            · rfl
          have hlt : p'.length < Nat.find hex := by
            rw [← hplen]
            exact Nat.lt_of_le_of_ne hp'p.length_le
              (fun hEq => hp'nep (eq_of_isPrefix_of_length_eq hp'p (List.prefix_refl p) hEq))
          exact Nat.find_min hex hlt ⟨p', rfl, hp'p.trans hpw, hp'ne, htrue⟩
        cases hps : (trackingDFA A).evalFrom (.dsa q) p with
        | copy _ => rw [hps] at hpdsa; simp at hpdsa
        | pref _ _ _ _ => rw [hps] at hpdsa; simp at hpdsa
        | dsa q' =>
          obtain ⟨u, hmv⟩ := trackingDFA_exists_move_of_first_dsa hpne hps hinter
          obtain ⟨w₂, rfl⟩ := hpw
          rw [mem_acceptsFrom_of_isMove (t := ⟨q, u, q'⟩) rfl hmv]
          have hw₂lt : w₂.length < n := by
            have hpos : 0 < p.length := List.length_pos_iff.2 hpne
            rw [List.length_append] at hlen
            omega
          refine ih w₂.length hw₂lt q' w₂ rfl ?_
          rw [DFA.mem_acceptsFrom, mem_trackingDFA_accept]
          refine ⟨qEnd, hqEndAcc, ?_⟩
          rw [DFA.evalFrom_of_append, hps] at hev
          exact hev
  · intro hw
    obtain ⟨qEnd, hqEndAcc, hrun⟩ := mem_acceptsFrom_iff.1 hw
    clear hw
    rw [DFA.mem_acceptsFrom, mem_trackingDFA_accept]
    refine ⟨qEnd, hqEndAcc, ?_⟩
    generalize hrem : ([] : List α) = rem at hrun
    induction hrun with
    | stop _ =>
      subst hrem
      rfl
    | @step _ q' _ w₁ w₂ _ t hsrc hdst hmv _ ih =>
      rw [DFA.evalFrom_of_append, ← hsrc, (trackingDFA_evalFrom_of_isMove hmv).1, hdst]
      exact ih hqEndAcc hrem

/-- **Lemma `lem:tracking-dfa-language-equivalent`** (Section 4): For every DSA `A`, the language
of `A` equals the language of its tracking DFA `trackingDFA A`. -/
public theorem trackingDFA_accepts (A : DSA α Q) :
    (trackingDFA A).accepts = A.language := by
  rw [language_eq_acceptsFrom_init]
  exact A.trackingDFA_acceptsFrom A.init

/-- For every **well-formed** DSA `A`, the literal Definition `def:tracking-dfa` tracking DFA
`literalTrackingDFA A` is language-equivalent to `A`. -/
public theorem literalTrackingDFA_accepts_of_wellFormed {A : DSA α Q} (hwf : A.IsWellFormed) :
    (literalTrackingDFA A).accepts = A.language := by
  rw [← trackingDFA_eq_literalTrackingDFA_of_wellFormed hwf]
  exact trackingDFA_accepts A

/-- **Disproof of literal Definition `def:tracking-dfa` without well-formedness**: There exists a
valid 3-state DSA `A` over `{0, 1, 2}` (`Out(0) = {[0], [2, 0, 1]}`) for which
`(literalTrackingDFA A).accepts ≠ A.language`. Specifically, `[2, 0, 1]` is accepted by
`literalTrackingDFA A` (because `[2, 0] ∈ Out̄(0) \ Out(0)` is longer than `[0] ∈ Out(0)`) but
rejected by `A` (which fires `[0]` on the proper prefix `[2, 0]`). -/
public theorem literalTrackingDFA_not_language_equiv_general :
    ∃ (A : DSA (Fin 3) (Fin 3)), (literalTrackingDFA A).accepts ≠ A.language := by
  classical
  let t₁ : Transition (Fin 3) (Fin 3) := ⟨0, [0], 1⟩
  let t₂ : Transition (Fin 3) (Fin 3) := ⟨0, [2, 0, 1], 2⟩
  let A : DSA (Fin 3) (Fin 3) :=
    { init := 0
      transitions := {t₁, t₂}
      accept := {2}
      nonempty_label := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> decide
      deterministic := by
        intro s₁ hs₁ s₂ hs₂ _ hlbl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp_all [t₁, t₂] }
  refine ⟨A, ?_⟩
  intro heq
  have hmem_out : ∀ l, l ∈ A.out 0 ↔ l = [0] ∨ l = [2, 0, 1] := by
    intro l
    simp only [DSA.mem_out, A, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq,
      t₁, t₂]
    constructor
    · rintro ⟨q', ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl ⟨trivial, rfl, rfl⟩⟩
      · exact ⟨2, Or.inr ⟨trivial, rfl, rfl⟩⟩
  have hmem_pref : ∀ β, β ∈ A.outPrefixes 0 ↔
      β = [] ∨ β = [0] ∨ β = [2] ∨ β = [2, 0] ∨ β = [2, 0, 1] := by
    intro β
    simp only [outPrefixes, Set.mem_ofPred_eq, hmem_out]
    constructor
    · rintro (rfl | ⟨u, rfl | rfl, hp⟩)
      · exact Or.inl rfl
      · rcases β with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact Or.inl rfl
        · obtain ⟨s, hs⟩ := hp
          simp only [List.cons_append, List.cons.injEq] at hs
          exact Or.inr (Or.inl (by simp [hs.1]))
        · have := hp.length_le; simp at this
      · rcases β with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩
        · exact Or.inl rfl
        · obtain ⟨s, hs⟩ := hp
          simp only [List.cons_append, List.cons.injEq] at hs
          exact Or.inr (Or.inr (Or.inl (by simp [hs.1])))
        · obtain ⟨s, hs⟩ := hp
          simp only [List.cons_append, List.cons.injEq] at hs
          exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hs.1, hs.2.1]))))
        · obtain ⟨s, hs⟩ := hp
          simp only [List.cons_append, List.cons.injEq] at hs
          exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [hs.1, hs.2.1, hs.2.2.1]))))
        · have := hp.length_le; simp at this
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨[0], Or.inl rfl, List.prefix_refl _⟩
      · exact Or.inr ⟨[2, 0, 1], Or.inr rfl, ⟨[0, 1], rfl⟩⟩
      · exact Or.inr ⟨[2, 0, 1], Or.inr rfl, ⟨[1], rfl⟩⟩
      · exact Or.inr ⟨[2, 0, 1], Or.inr rfl, List.prefix_refl _⟩
  have hnotA : ([2, 0, 1] : List (Fin 3)) ∉ A.language := by
    have hmv : A.IsMove t₁ [2, 0] := by
      refine ⟨Finset.mem_insert_self _ _,
        ⟨(hmem_out _).2 (Or.inl rfl), ⟨[2], rfl⟩, ?_⟩, ?_⟩
      · intro γ hγ hγs
        rw [hmem_out] at hγ
        rcases hγ with rfl | rfl
        · decide
        · have := hγs.length_le; simp at this
      · intro u hu hne l hl hlu
        rw [hmem_out] at hl
        rcases u with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · rcases hl with rfl | rfl <;> exact absurd (List.suffix_nil.1 hlu) (by decide)
        · obtain ⟨s, hs⟩ := hu; simp only [List.cons_append, List.cons.injEq] at hs
          obtain ⟨rfl, _⟩ := hs
          rcases hl with rfl | rfl
          · obtain ⟨p, hp⟩ := hlu
            rcases p with _ | ⟨p0, ps⟩
            · simp at hp
            · have := congrArg List.length hp; simp at this
          · have := hlu.length_le; simp at this
        · have hle := hu.length_le
          have hlen : (x :: y :: ys).length = 2 := by
            simp only [List.length_cons, List.length_nil] at hle ⊢; omega
          exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen)
    have hno1 : A.HasNoMovePrefix 1 [1] := by
      rw [hasNoMovePrefix_iff]
      intro u _ l hl _
      obtain ⟨q', hmem⟩ := DSA.mem_out.1 hl
      simp only [A, Finset.mem_insert, Finset.mem_singleton, Transition.mk.injEq, t₁, t₂] at hmem
      rcases hmem with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
    have hmem_iff := A.mem_acceptsFrom_of_isMove (q := 0) (w₁ := [2, 0]) (w₂ := [1]) rfl hmv
    rw [language_eq_acceptsFrom_init]
    change ([2, 0] ++ [1] : List (Fin 3)) ∉ A.AcceptsFrom 0
    rw [hmem_iff, A.mem_acceptsFrom_of_hasNoMovePrefix hno1]
    simp
  have hmemLit : ([2, 0, 1] : List (Fin 3)) ∈ (literalTrackingDFA A).accepts := by
    have hlong1 : IsLongestSuffixIn (A.outPrefixes 0) [2] [2] :=
      ⟨(hmem_pref _).2 (Or.inr (Or.inr (Or.inl rfl))), List.suffix_refl _,
        fun _ _ hγs => hγs.length_le⟩
    have hnotout1 : ([2] : List (Fin 3)) ∉ A.out 0 := by rw [hmem_out]; decide
    set s₁ : TrackingState A := TrackingState.pref 0 [2]
      (mem_outProperPrefixes_of_mem_outPrefixes_not_out hlong1.mem hnotout1) (by decide)
    have hstep1 : (literalTrackingDFA A).step (.dsa 0) 2 = s₁ :=
      literalTrackingDFA_step_of_not_out_ne_nil (s := .dsa 0) (a := 2)
        hlong1 hnotout1 (by decide)
    have hlong2 : IsLongestSuffixIn (A.outPrefixes 0) [2, 0] [2, 0] :=
      ⟨(hmem_pref _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), List.suffix_refl _,
        fun _ _ hγs => hγs.length_le⟩
    have hnotout2 : ([2, 0] : List (Fin 3)) ∉ A.out 0 := by rw [hmem_out]; decide
    set s₂ : TrackingState A := TrackingState.pref 0 [2, 0]
      (mem_outProperPrefixes_of_mem_outPrefixes_not_out hlong2.mem hnotout2) (by decide)
    have hstep2 : (literalTrackingDFA A).step s₁ 0 = s₂ :=
      literalTrackingDFA_step_of_not_out_ne_nil (s := s₁) (a := 0)
        hlong2 hnotout2 (by decide)
    have hlong3 : IsLongestSuffixIn (A.outPrefixes 0) [2, 0, 1] [2, 0, 1] :=
      ⟨(hmem_pref _).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), List.suffix_refl _,
        fun _ _ hγs => hγs.length_le⟩
    have ht2 : (⟨0, [2, 0, 1], 2⟩ : Transition (Fin 3) (Fin 3)) ∈ A.transitions :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hstep3 : (literalTrackingDFA A).step s₂ 1 = .dsa 2 :=
      literalTrackingDFA_step_of_mem_out (s := s₂) (a := 1) hlong3 ht2
    rw [DFA.mem_accepts, DFA.eval]
    change ∃ q ∈ A.accept, (literalTrackingDFA A).evalFrom (.dsa 0) [2, 0, 1] = .dsa q
    refine ⟨2, Set.mem_singleton 2, ?_⟩
    rw [DFA.evalFrom_cons, hstep1, DFA.evalFrom_cons, hstep2, DFA.evalFrom_cons, hstep3,
      DFA.evalFrom_nil]
  rw [heq] at hmemLit
  exact hnotA hmemLit

/-! ### Embedding Complete DFAs as DSAs and Regularity Equivalence -/

/-- View a complete DFA `M : DFA α Q` as an equivalent DSA with single-letter transitions
(Section 4, lines 754–757). -/
public def ofCompleteDFA [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : DFA α Q) : DSA α Q where
  init := M.start
  transitions := Finset.univ.image (fun p : Q × α => ⟨p.1, [p.2], M.step p.1 p.2⟩)
  accept := M.accept
  nonempty_label := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨p, _, rfl⟩ := ht
    simp
  deterministic := by
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    rw [Finset.mem_image] at ht₁ ht₂
    obtain ⟨⟨q₁, a₁⟩, _, rfl⟩ := ht₁
    obtain ⟨⟨q₂, a₂⟩, _, rfl⟩ := ht₂
    simp only [List.cons.injEq, and_true] at hsrc hlbl ⊢
    subst hsrc; subst hlbl; rfl

public theorem mem_transitions_ofCompleteDFA [DecidableEq α] [DecidableEq Q]
    [Fintype α] [Fintype Q] (M : DFA α Q) (q : Q) (u : List α) (q' : Q) :
    (⟨q, u, q'⟩ : Transition α Q) ∈ (ofCompleteDFA M).transitions ↔
      ∃ a, u = [a] ∧ M.step q a = q' := by
  simp only [ofCompleteDFA, Finset.mem_image, Finset.mem_univ, true_and, Transition.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨q₀, a, rfl, rfl, rfl⟩
    exact ⟨a, rfl, rfl⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨q, a, rfl, rfl, rfl⟩

public theorem ofCompleteDFA_acceptsFrom [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : DFA α Q) (q : Q) : (ofCompleteDFA M).AcceptsFrom q = M.acceptsFrom q := by
  have hout : ∀ s u, u ∈ (ofCompleteDFA M).out s ↔ ∃ a, u = [a] := by
    intro s u
    simp only [DSA.mem_out, mem_transitions_ofCompleteDFA]
    exact ⟨fun ⟨_, a, hu, _⟩ => ⟨a, hu⟩, fun ⟨a, hu⟩ => ⟨M.step s a, a, hu, rfl⟩⟩
  ext w
  induction w generalizing q with
  | nil =>
    rw [mem_acceptsFrom_nil, DFA.mem_acceptsFrom, DFA.evalFrom_nil]
    rfl
  | cons a w ih =>
    have hmv : (ofCompleteDFA M).IsMove ⟨q, [a], M.step q a⟩ [a] := by
      refine ⟨(mem_transitions_ofCompleteDFA M q [a] (M.step q a)).2 ⟨a, rfl, rfl⟩,
        ⟨(hout q [a]).2 ⟨a, rfl⟩, List.suffix_refl _, ?_⟩, ?_⟩
      · intro l hl _
        obtain ⟨b, rfl⟩ := (hout q l).1 hl
        simp
      · intro u hu hne l hl hlu
        rcases u with _ | ⟨x, xs⟩
        · obtain ⟨b, rfl⟩ := (hout q l).1 hl
          exact absurd (List.suffix_nil.1 hlu) (by simp)
        · have hle := hu.length_le
          have hlen : (x :: xs).length = 1 := by
            simp only [List.length_cons, List.length_nil] at hle ⊢; omega
          exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) hlen)
    have hstep := mem_acceptsFrom_of_isMove (A := ofCompleteDFA M) (q := q)
      (t := ⟨q, [a], M.step q a⟩) (w₁ := [a]) (w₂ := w) rfl hmv
    change a :: w ∈ (ofCompleteDFA M).AcceptsFrom q ↔ a :: w ∈ M.acceptsFrom q
    rw [show a :: w = [a] ++ w from rfl, hstep, ih, DFA.mem_acceptsFrom, DFA.mem_acceptsFrom]
    rfl

public theorem ofCompleteDFA_language [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : DFA α Q) : (ofCompleteDFA M).language = M.accepts := by
  rw [language_eq_acceptsFrom_init]
  exact ofCompleteDFA_acceptsFrom M M.start

public theorem ofCompleteDFA_totalSize [DecidableEq α] [DecidableEq Q] [Fintype α] [Fintype Q]
    (M : DFA α Q) : (ofCompleteDFA M).totalSize = completeDFATotalSize M := by
  have hcard : (ofCompleteDFA M).transitions.card = Fintype.card Q * Fintype.card α := by
    rw [ofCompleteDFA, Finset.card_image_of_injective]
    · simp
    · intro p₁ p₂ h
      simp only [Transition.mk.injEq, List.cons.injEq, and_true] at h
      exact Prod.ext h.1 h.2.1
  have hsum : ∑ t ∈ (ofCompleteDFA M).transitions, t.label.length =
      (ofCompleteDFA M).transitions.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro t ht
      rw [ofCompleteDFA, Finset.mem_image] at ht
      obtain ⟨p, _, rfl⟩ := ht
      rfl
  rw [DSA.totalSize_eq, completeDFATotalSize_eq, hsum, hcard]
  ring

/-- Every DSA recognizes a regular language (Section 4, line 894). -/
public theorem dsa_language_isRegular [Finite Q] (A : DSA α Q) : A.language.IsRegular := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [← trackingDFA_accepts A]
  exact Language.isRegular_iff.2 ⟨TrackingState A, inferInstance, trackingDFA A, rfl⟩

/-- DSAs recognize exactly the regular languages over a finite alphabet (Section 4, lines 894–896).
-/
public theorem isRegular_iff_exists_dsa [Finite α] {L : Language α} :
    L.IsRegular ↔ ∃ (Q : Type u) (_ : Fintype Q) (A : DSA α Q), A.language = L := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  constructor
  · intro hreg
    rw [Language.isRegular_iff] at hreg
    obtain ⟨Q, hfin, M, rfl⟩ := hreg
    exact ⟨Q, hfin, ofCompleteDFA M, ofCompleteDFA_language M⟩
  · rintro ⟨Q, _, A, rfl⟩
    exact dsa_language_isRegular A

end DSA

end Papers.arxiv_2505_09353
