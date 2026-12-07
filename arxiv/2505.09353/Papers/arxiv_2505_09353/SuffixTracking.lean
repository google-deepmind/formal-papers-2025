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

public import Papers.arxiv_2505_09353.TrackingDFA
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Suffix-Tracking Sets and Induced DSAs

This module formalizes Section 4.1 of Keerthan, Srivathsan, Venkatesh, and Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- **Definition `def:simple-words`** (`IsSimpleWord`, `simpleWords`, `simpleWordsFrom`,
  `outSimpleWords`): simple words `SP(p ⇝ q, S)` modulo `S` in a complete DFA `M`, their
  length bound `|w| ≤ |Q|`, disjointness (`simpleWords_disjoint`, unnamed Lemma), and
  extension/back-edge dichotomy (`simpleWords_step_or_prefix`, Lemma `lem:spaths-property`).
- **Definition `def:induced-dsa`** (`inducedDSA`): the DSA `A_S` induced from `M` using a subset
  `S` containing `M.start` and `M.accept`.
- **Definition `def:suffix-compatibility`** (`IsSuffixCompatibleTrans`,
  `AllTransitionsSuffixCompatible`), **Definition `def:well-formed-set`** (`IsWellFormedSet`),
  and **Definition `def:suffix-tracking-set`** (`IsSuffixTrackingSet`).
- **Lemma `lem:sfx-compatibility-dfa-paths-to-words`**:
  - Bullet (2) holds unconditionally under suffix-compatibility
    (`sfxCompatible_dfa_path_longest_suffix`).
  - Bullet (1) fails without well-formedness
    (`sfxCompatible_dfa_path_no_proper_prefix_counterexample`, witnessed by Figure
    `fig:well-formed-set`).
  - Both bullets hold under suffix-compatibility plus well-formedness
    (`sfxCompatible_wellFormed_dfa_path_to_words`).
- **Lemma `lem:sfx-compatibility-words-to-paths`** (`sfxCompatible_words_to_dfa_path`): holds
  unconditionally under suffix-compatibility.
- **Theorem `thm:suffix-tracking-is-correct`** (`inducedDSA_language_eq`): if `S` is a
  suffix-tracking set of `M`, then `L(A_S) = L(M)` and `A_S` is a well-formed DSA
  (`inducedDSA_isWellFormed`).
-/

public section

namespace Papers.arxiv_2505_09353

universe u v

/-! ### Simple Words Modulo `S` (Definition `def:simple-words`) -/

/-- `IsSimpleWord M S p q w` asserts that `w ∈ Σ⁺` labels a path `p = p₀ → ⋯ → pₙ = q` in `M`
with all intermediate states `p₁, …, pₙ₋₁ ∉ S` and no intermediate cycle (if `pᵢ = pⱼ` with
`i < j ≤ n`, then `i = 0` and `j = n`). -/
public structure IsSimpleWord {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) (p q : Q)
    (w : List α) : Prop where
  ne_nil : w ≠ []
  eval_eq : M.evalFrom p w = q
  inter_not_mem : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S
  no_cycle : ∀ i j, i < j → j ≤ w.length →
    M.evalFrom p (w.take i) = M.evalFrom p (w.take j) → i = 0 ∧ j = w.length

/-- The set `SP(p ⇝ q, S)` of simple words from `p` to `q` modulo `S`. -/
public def simpleWords {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) (p q : Q) :
    Set (List α) :=
  { w | IsSimpleWord M S p q w }

/-- The set `SP(p, S) = ⋃_{q ∈ Q} SP(p ⇝ q, S)` of all simple words emanating from `p`. -/
public def simpleWordsFrom {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) (p : Q) :
    Set (List α) :=
  { w | ∃ q, IsSimpleWord M S p q w }

/-- The set `Out(p, S) = ⋃_{r ∈ S} SP(p ⇝ r, S)` of simple words from `p` ending in `S`. -/
public def outSimpleWords {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) (p : Q) :
    Set (List α) :=
  { w | ∃ r ∈ S, IsSimpleWord M S p r w }

public theorem mem_simpleWords {α : Type u} {Q : Type v} {M : DFA α Q} {S : Set Q} {p q : Q}
    {w : List α} : w ∈ simpleWords M S p q ↔ IsSimpleWord M S p q w :=
  Iff.rfl

public theorem mem_simpleWordsFrom {α : Type u} {Q : Type v} {M : DFA α Q} {S : Set Q} {p : Q}
    {w : List α} : w ∈ simpleWordsFrom M S p ↔ ∃ q, IsSimpleWord M S p q w :=
  Iff.rfl

public theorem mem_outSimpleWords {α : Type u} {Q : Type v} {M : DFA α Q} {S : Set Q} {p : Q}
    {w : List α} : w ∈ outSimpleWords M S p ↔ ∃ r ∈ S, IsSimpleWord M S p r w :=
  Iff.rfl

public theorem outSimpleWords_subset_simpleWordsFrom {α : Type u} {Q : Type v}
    (M : DFA α Q) (S : Set Q) (p : Q) :
    outSimpleWords M S p ⊆ simpleWordsFrom M S p :=
  fun _ ⟨r, _, h⟩ => ⟨r, h⟩

/-- Every single letter `a` forms a simple word from `p` to `M.step p a`. -/
public theorem isSimpleWord_singleton {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q)
    (p : Q) (a : α) : IsSimpleWord M S p (M.step p a) [a] where
  ne_nil := List.cons_ne_nil a []
  eval_eq := by simp
  inter_not_mem := by intro i hi hlt; simp only [List.length_singleton] at hlt; omega
  no_cycle := by intro i j hij hj _; simp only [List.length_singleton] at hj ⊢; omega

/-- Any nonempty proper prefix of a simple word is a simple word to its endpoint. -/
public theorem IsSimpleWord.take {α : Type u} {Q : Type v} {M : DFA α Q} {S : Set Q} {p q : Q}
    {w : List α} (hw : IsSimpleWord M S p q w) {k : ℕ} (hk0 : 0 < k) (hkl : k < w.length) :
    IsSimpleWord M S p (M.evalFrom p (w.take k)) (w.take k) where
  ne_nil := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at this
    omega
  eval_eq := rfl
  inter_not_mem := by
    intro i hi hik
    have hlt : i < k := by rw [List.length_take] at hik; omega
    have htake : (w.take k).take i = w.take i := by
      rw [List.take_take, Nat.min_eq_left hlt.le]
    rw [htake]
    exact hw.inter_not_mem i hi (lt_trans hlt hkl)
  no_cycle := by
    intro i j hij hjk heq
    have hjk' : j ≤ k := by rw [List.length_take] at hjk; omega
    have hti : (w.take k).take i = w.take i := by
      rw [List.take_take, Nat.min_eq_left (le_trans hij.le hjk')]
    have htj : (w.take k).take j = w.take j := by
      rw [List.take_take, Nat.min_eq_left hjk']
    rw [hti, htj] at heq
    have ⟨_, hjw⟩ := hw.no_cycle i j hij (le_trans hjk' hkl.le) heq
    omega

/-- Any nonempty proper prefix of a word in `SP(p, S)` lies in `SP(p, S)`. -/
public theorem isSimpleWord_of_prefix_mem_simpleWordsFrom {α : Type u} {Q : Type v}
    {M : DFA α Q} {S : Set Q} {p : Q} {u w : List α}
    (hw : w ∈ simpleWordsFrom M S p) (hu : u <+: w) (hune : u ≠ []) (huneW : u ≠ w) :
    u ∈ simpleWordsFrom M S p := by
  obtain ⟨q, hq⟩ := hw
  have hlt : u.length < w.length :=
    Nat.lt_of_le_of_ne hu.length_le
      (fun hlen => huneW (eq_of_isPrefix_of_length_eq hu (List.prefix_refl w) hlen))
  have hpos : 0 < u.length := List.length_pos_iff.2 hune
  have hu_eq : w.take u.length = u := by
    obtain ⟨s, rfl⟩ := hu
    simp
  exact ⟨M.evalFrom p u, hu_eq ▸ hq.take hpos hlt⟩

/-- Length bound: every simple word in a finite DFA `M` has length at most `|Q|`. -/
public theorem IsSimpleWord.length_le_card {α : Type u} {Q : Type v} [Fintype Q]
    {M : DFA α Q} {S : Set Q} {p q : Q} {w : List α} (hw : IsSimpleWord M S p q w) :
    w.length ≤ Fintype.card Q := by
  let f : Fin w.length → Q := fun i => M.evalFrom p (w.take i.val)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have ⟨_, hj⟩ := hw.no_cycle i.val j.val hlt j.isLt.le hij
    omega
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- **Unnamed Lemma (Section 4.1)**: Due to determinism of `M`, `SP(p ⇝ q, S)` and
`SP(p ⇝ r, S)` are disjoint whenever `q ≠ r`. -/
public theorem simpleWords_disjoint {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q)
    {p q r : Q} (hqr : q ≠ r) : Disjoint (simpleWords M S p q) (simpleWords M S p r) := by
  rw [Set.disjoint_left]
  intro w hwq hwr
  exact hqr (hwq.eval_eq.symm.trans hwr.eval_eq)

/-- **Lemma `lem:spaths-property`**: If `q ∉ S`, `p ≠ q`, and `q --a--> u`, then for every
`σ ∈ SP(p ⇝ q, S)`, either `σ a ∈ SP(p ⇝ u, S)` or some proper prefix of `σ a` lies in
`SP(p ⇝ u, S)`. -/
public theorem simpleWords_step_or_prefix {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q)
    {p q u : Q} (hqS : q ∉ S) (hpq : p ≠ q) {a : α} (hstep : M.step q a = u)
    {σ : List α} (hσ : σ ∈ simpleWords M S p q) :
    (σ ++ [a]) ∈ simpleWords M S p u ∨
      ∃ v, v <+: σ ++ [a] ∧ v ≠ σ ++ [a] ∧ v ∈ simpleWords M S p u := by
  by_cases hhit : ∃ k, 0 < k ∧ k ≤ σ.length ∧ M.evalFrom p (σ.take k) = u
  · right
    obtain ⟨k, hk0, hkl, hku⟩ := hhit
    by_cases hkeq : k = σ.length
    · subst hkeq
      rw [List.take_length, hσ.eval_eq] at hku
      subst hku
      refine ⟨σ, ⟨[a], rfl⟩, ?_, hσ⟩
      intro heq
      have := congrArg List.length heq
      simp at this
    · have hklt : k < σ.length := Nat.lt_of_le_of_ne hkl hkeq
      refine ⟨σ.take k, (List.take_prefix k σ).trans ⟨[a], rfl⟩, ?_, ?_⟩
      · intro heq
        have := congrArg List.length heq
        simp only [List.length_take, List.length_append, List.length_singleton] at this
        omega
      · rw [← hku]
        exact hσ.take hk0 hklt
  · left
    push Not at hhit
    refine ⟨by simp, by rw [DFA.evalFrom_append_singleton, hσ.eval_eq, hstep], ?_, ?_⟩
    · intro i hi hlt
      simp only [List.length_append, List.length_singleton] at hlt
      have hle : i ≤ σ.length := by omega
      rw [List.take_append_of_le_length hle]
      by_cases heq : i = σ.length
      · subst heq
        rw [List.take_length, hσ.eval_eq]
        exact hqS
      · exact hσ.inter_not_mem i hi (Nat.lt_of_le_of_ne hle heq)
    · intro i j hij hj heq
      simp only [List.length_append, List.length_singleton] at hj ⊢
      by_cases hjσ : j ≤ σ.length
      · rw [List.take_append_of_le_length (le_trans hij.le hjσ),
          List.take_append_of_le_length hjσ] at heq
        have ⟨hi0, hjlen⟩ := hσ.no_cycle i j hij hjσ heq
        subst hi0; subst hjlen
        rw [List.take_zero, List.take_length, DFA.evalFrom_nil, hσ.eval_eq] at heq
        exact False.elim (hpq heq)
      · have hjeq : j = σ.length + 1 := by omega
        subst hjeq
        have htakej : (σ ++ [a]).take (σ.length + 1) = σ ++ [a] := by
          rw [List.take_of_length_le (by simp)]
        rw [htakej, DFA.evalFrom_append_singleton, hσ.eval_eq, hstep,
          List.take_append_of_le_length (by omega)] at heq
        by_cases hi0 : i = 0
        · exact ⟨hi0, rfl⟩
        · exact False.elim (hhit i (by omega) (by omega) heq)

/-- Finiteness of `SP(p ⇝ q, S)` for finite `α` and `Q`. -/
public theorem simpleWords_finite {α : Type u} {Q : Type v} [Finite α] [Finite Q]
    (M : DFA α Q) (S : Set Q) (p q : Q) : (simpleWords M S p q).Finite := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype α := Fintype.ofFinite α
  have hfin : (⋃ k : Fin (Fintype.card Q + 1),
      Set.range (fun f : Fin k.val → α => List.ofFn f)).Finite :=
    Set.finite_iUnion fun _ => Set.finite_range _
  refine hfin.subset fun w hw => ?_
  refine Set.mem_iUnion.2 ⟨⟨w.length, Nat.lt_succ_of_le hw.length_le_card⟩, ?_⟩
  exact ⟨fun i => w.get i, List.ofFn_get w⟩

/-! ### Induced DSA (Definition `def:induced-dsa`) -/

/-- **Definition `def:induced-dsa`**: The DSA `A_S` induced from a complete DFA `M` using a subset
`S` containing `M.start` and `M.accept`. States are `S`, initial/final states are inherited from
`M`, and transitions are `p --σ--> q` for `p, q ∈ S` and `σ ∈ SP(p ⇝ q, S)`. -/
public noncomputable def inducedDSA {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hstart : M.start ∈ S) (_hacc : M.accept ⊆ S) :
    DSA α S where
  init := ⟨M.start, hstart⟩
  accept := { p : S | p.1 ∈ M.accept }
  transitions := by
    classical
    let _ : Fintype S := Subtype.fintype (· ∈ S)
    exact (Finset.univ : Finset (S × S)).biUnion fun pq =>
      (simpleWords_finite M S pq.1.1 pq.2.1).toFinset.image fun w => ⟨pq.1, w, pq.2⟩
  nonempty_label := by
    classical
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Set.Finite.mem_toFinset] at ht
    obtain ⟨pq, w, hw, rfl⟩ := ht
    exact hw.ne_nil
  deterministic := by
    classical
    intro t₁ ht₁ t₂ ht₂ hsrc hlbl
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Set.Finite.mem_toFinset] at ht₁ ht₂
    obtain ⟨⟨p₁, q₁⟩, w₁, hw₁, rfl⟩ := ht₁
    obtain ⟨⟨p₂, q₂⟩, w₂, hw₂, rfl⟩ := ht₂
    dsimp only at hsrc hlbl
    subst hsrc; subst hlbl
    exact Subtype.ext (hw₁.eval_eq.symm.trans hw₂.eval_eq)

public theorem mem_inducedDSA_transitions {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hstart : M.start ∈ S) (hacc : M.accept ⊆ S)
    {t : Transition α S} :
    t ∈ (inducedDSA M S hstart hacc).transitions ↔ IsSimpleWord M S t.src.1 t.dst.1 t.label := by
  classical
  dsimp only [inducedDSA]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨p, q⟩, w, hw, rfl⟩
    exact hw
  · intro hw
    exact ⟨⟨t.src, t.dst⟩, t.label, hw, by cases t; rfl⟩

public theorem inducedDSA_init {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hstart : M.start ∈ S) (hacc : M.accept ⊆ S) :
    (inducedDSA M S hstart hacc).init = ⟨M.start, hstart⟩ := by
  rfl

public theorem mem_inducedDSA_accept {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hstart : M.start ∈ S) (hacc : M.accept ⊆ S) {p : S} :
    p ∈ (inducedDSA M S hstart hacc).accept ↔ p.1 ∈ M.accept := by
  exact Iff.rfl

public theorem inducedDSA_out_eq {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hstart : M.start ∈ S) (hacc : M.accept ⊆ S) (p : S) :
    (inducedDSA M S hstart hacc).out p = outSimpleWords M S p.1 := by
  ext w
  rw [DSA.mem_out, mem_outSimpleWords]
  constructor
  · rintro ⟨q, hmem⟩
    exact ⟨q.1, q.2, (mem_inducedDSA_transitions M S hstart hacc).1 hmem⟩
  · rintro ⟨r, hr, hw⟩
    exact ⟨⟨r, hr⟩, (mem_inducedDSA_transitions M S hstart hacc).2 hw⟩

/-! ### Suffix-Compatibility, Well-Formed Sets, and Suffix-Tracking Sets -/

/-- **Definition `def:suffix-compatibility`**: A transition `q --a--> u` of `M` is
suffix-compatible w.r.t. `S` if either `q ∈ S ∨ u ∈ S`, or for every `p ∈ S` and every
`σ ∈ SP(p ⇝ q, S)`, there is `α ∈ SP(p ⇝ u, S)` that is the longest suffix of `σ a` among
`SP(p, S)`. -/
public def IsSuffixCompatibleTrans {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q)
    (q : Q) (a : α) : Prop :=
  q ∈ S ∨ M.step q a ∈ S ∨
    ∀ p ∈ S, ∀ σ ∈ simpleWords M S p q,
      ∃ w ∈ simpleWords M S p (M.step q a),
        IsLongestSuffixIn (simpleWordsFrom M S p) w (σ ++ [a])

/-- Every transition `q --a--> M.step q a` of `M` is suffix-compatible w.r.t. `S`. -/
public def AllTransitionsSuffixCompatible {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) :
    Prop :=
  ∀ q a, IsSuffixCompatibleTrans M S q a

public theorem isSuffixCompatibleTrans_iff {α : Type u} {Q : Type v} {M : DFA α Q} {S : Set Q}
    {q : Q} {a : α} :
    IsSuffixCompatibleTrans M S q a ↔
      q ∈ S ∨ M.step q a ∈ S ∨
        ∀ p ∈ S, ∀ σ ∈ simpleWords M S p q,
          ∃ w ∈ simpleWords M S p (M.step q a),
            IsLongestSuffixIn (simpleWordsFrom M S p) w (σ ++ [a]) :=
  Iff.rfl

public theorem allTransitionsSuffixCompatible_iff {α : Type u} {Q : Type v}
    {M : DFA α Q} {S : Set Q} :
    AllTransitionsSuffixCompatible M S ↔ ∀ q a, IsSuffixCompatibleTrans M S q a :=
  Iff.rfl

/-- **Definition `def:well-formed-set`**: `S ⊆ Q` is well-formed if there is no `p, q ∈ S`,
`q' ∉ S`, `α ∈ SP(p ⇝ q, S)`, `β ∈ SP(p ⇝ q', S)` such that `α <:+ β`. -/
public def IsWellFormedSet {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ q', q' ∉ S →
    ∀ w₁ ∈ simpleWords M S p q, ∀ w₂ ∈ simpleWords M S p q', ¬ (w₁ <:+ w₂)

public theorem isWellFormedSet_iff {α : Type u} {Q : Type v} {M : DFA α Q} {S : Set Q} :
    IsWellFormedSet M S ↔
      ∀ p ∈ S, ∀ q ∈ S, ∀ q', q' ∉ S →
        ∀ w₁ ∈ simpleWords M S p q, ∀ w₂ ∈ simpleWords M S p q', ¬ (w₁ <:+ w₂) :=
  Iff.rfl

/-- **Definition `def:suffix-tracking-set`**: `S ⊆ Q` is suffix-tracking if it contains `M.start`
and `M.accept`, every transition of `M` is suffix-compatible w.r.t. `S`, and `S` is well-formed. -/
public structure IsSuffixTrackingSet {α : Type u} {Q : Type v} (M : DFA α Q) (S : Set Q) :
    Prop where
  start_mem : M.start ∈ S
  accept_sub : M.accept ⊆ S
  suffix_compatible : AllTransitionsSuffixCompatible M S
  well_formed : IsWellFormedSet M S

/-! ### Lemmas `lem:sfx-compatibility-dfa-paths-to-words` and
`lem:sfx-compatibility-words-to-paths` -/

/-- Key suffix-transfer helper: if `σ'` is the longest suffix of `w'` in `SP(p, S)`, then a word
`γ ∈ SP(p, S)` is a suffix of `w' ++ [a]` iff `γ` is a suffix of `σ' ++ [a]`. -/
private theorem simpleWordsFrom_suffix_append_singleton_iff {α : Type u} {Q : Type v}
    {M : DFA α Q} {S : Set Q} {p : Q} {σ' w' : List α} {a : α}
    (hσ' : IsLongestSuffixIn (simpleWordsFrom M S p) σ' w')
    {γ : List α} (hγ : γ ∈ simpleWordsFrom M S p) :
    γ <:+ w' ++ [a] ↔ γ <:+ σ' ++ [a] := by
  constructor
  · intro hγw
    obtain ⟨qγ, hqγ⟩ := hγ
    obtain ⟨u, b, hub⟩ : ∃ u b, γ = u ++ [b] :=
      ⟨γ.dropLast, γ.getLast hqγ.ne_nil, (List.dropLast_append_getLast hqγ.ne_nil).symm⟩
    subst hub
    have hlast : b = a ∧ u <:+ w' := by
      obtain ⟨pre, hpre⟩ := hγw
      rw [← List.append_assoc] at hpre
      have hpair := List.append_inj_right' hpre rfl
      exact ⟨List.singleton_injective hpair, ⟨pre, List.append_inj_left' hpre rfl⟩⟩
    obtain ⟨hba, huw'⟩ := hlast
    rw [hba] at hqγ ⊢
    by_cases hunil : u = []
    · subst hunil; exact ⟨σ', rfl⟩
    · have hu_mem : u ∈ simpleWordsFrom M S p := by
        refine isSimpleWord_of_prefix_mem_simpleWordsFrom ⟨qγ, hqγ⟩ ⟨[a], rfl⟩ hunil ?_
        intro heq; have := congrArg List.length heq; simp at this
      have hule : u.length ≤ σ'.length := hσ'.le_length u hu_mem huw'
      have huσ' : u <:+ σ' := isSuffix_of_isSuffix_of_length_le huw' hσ'.isSuffix hule
      obtain ⟨r, hr⟩ := huσ'
      exact ⟨r, by rw [← List.append_assoc, hr]⟩
  · intro hγσ
    obtain ⟨r, hr⟩ := hσ'.isSuffix
    exact hγσ.trans ⟨r, by rw [← List.append_assoc, hr]⟩

/-- **Bullet (2) of Lemma `lem:sfx-compatibility-dfa-paths-to-words`** (holds unconditionally
under suffix-compatibility): if `p ∈ S` and `w ∈ Σ⁺` has all intermediate states outside `S`, then
the longest suffix of `w` in `SP(p, S)` lies in `SP(p ⇝ M.evalFrom p w, S)`. -/
public theorem sfxCompatible_dfa_path_longest_suffix {α : Type u} {Q : Type v}
    {M : DFA α Q} {S : Set Q} (hsc : AllTransitionsSuffixCompatible M S)
    {p : Q} (hp : p ∈ S) {w : List α} (hw : w ≠ [])
    (hinter : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) :
    ∃ u ∈ simpleWords M S p (M.evalFrom p w),
      IsLongestSuffixIn (simpleWordsFrom M S p) u w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    obtain ⟨w', a, hwa⟩ : ∃ w' a, w = w' ++ [a] :=
      ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩
    subst hwa
    by_cases hw' : w' = []
    · subst hw'
      refine ⟨[a], ?_, ?_⟩
      · rw [List.nil_append, DFA.evalFrom_singleton]
        exact isSimpleWord_singleton M S p a
      · refine ⟨⟨M.step p a, isSimpleWord_singleton M S p a⟩, List.suffix_refl _, ?_⟩
        intro l _ hl
        exact hl.length_le
    · have hw'lt : w'.length < n := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hinter' : ∀ i, 0 < i → i < w'.length → M.evalFrom p (w'.take i) ∉ S := by
        intro i hi hlt
        have hlt' : i < (w' ++ [a]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have := hinter i hi hlt'
        rwa [List.take_append_of_le_length hlt.le] at this
      have hp'S : M.evalFrom p w' ∉ S := by
        have hpos : 0 < w'.length := List.length_pos_iff.2 hw'
        have hlt' : w'.length < (w' ++ [a]).length := by simp
        have := hinter w'.length hpos hlt'
        rwa [List.take_append_of_le_length (le_refl _), List.take_length] at this
      obtain ⟨σ', hσ'mem, hσ'long⟩ := ih w'.length hw'lt hw' hinter' rfl
      set p' := M.evalFrom p w'
      set pn := M.step p' a
      have heval : M.evalFrom p (w' ++ [a]) = pn := by
        rw [DFA.evalFrom_append_singleton]
      rw [heval]
      by_cases hpnS : pn ∈ S
      · -- `pn ∈ S`: `σ' ++ [a]` itself is a simple word from `p` to `pn`!
        have hσ'a_simple : IsSimpleWord M S p pn (σ' ++ [a]) := by
          refine ⟨by simp, by rw [DFA.evalFrom_append_singleton, hσ'mem.eval_eq], ?_, ?_⟩
          · intro i hi hlt
            simp only [List.length_append, List.length_singleton] at hlt
            have hle : i ≤ σ'.length := by omega
            rw [List.take_append_of_le_length hle]
            by_cases heq : i = σ'.length
            · subst heq; rw [List.take_length, hσ'mem.eval_eq]; exact hp'S
            · exact hσ'mem.inter_not_mem i hi (Nat.lt_of_le_of_ne hle heq)
          · intro i j hij hj heq
            simp only [List.length_append, List.length_singleton] at hj ⊢
            by_cases hjσ : j ≤ σ'.length
            · rw [List.take_append_of_le_length (le_trans hij.le hjσ),
                List.take_append_of_le_length hjσ] at heq
              have ⟨hi0, hjlen⟩ := hσ'mem.no_cycle i j hij hjσ heq
              subst hi0; subst hjlen
              rw [List.take_zero, List.take_length, DFA.evalFrom_nil, hσ'mem.eval_eq] at heq
              exact False.elim (hp'S (heq ▸ hp))
            · have hjeq : j = σ'.length + 1 := by omega
              subst hjeq
              have htakej : (σ' ++ [a]).take (σ'.length + 1) = σ' ++ [a] :=
                List.take_of_length_le (by simp)
              rw [htakej, DFA.evalFrom_append_singleton, hσ'mem.eval_eq,
                List.take_append_of_le_length (by omega)] at heq
              by_cases hi0 : i = 0
              · exact ⟨hi0, rfl⟩
              · exfalso
                by_cases hiσ : i = σ'.length
                · subst hiσ
                  rw [List.take_length, hσ'mem.eval_eq] at heq
                  exact hp'S (heq.symm ▸ hpnS)
                · exact hσ'mem.inter_not_mem i (by omega) (by omega) (heq.symm ▸ hpnS)
        refine ⟨σ' ++ [a], hσ'a_simple, ⟨⟨pn, hσ'a_simple⟩, ?_, ?_⟩⟩
        · exact (simpleWordsFrom_suffix_append_singleton_iff hσ'long
            ⟨pn, hσ'a_simple⟩).2 (List.suffix_refl _)
        · intro γ hγ hγw
          exact ((simpleWordsFrom_suffix_append_singleton_iff hσ'long hγ).1 hγw).length_le
      · -- `pn ∉ S`: apply suffix-compatibility of `(p', a, pn)`.
        rcases hsc p' a with h1 | h2 | h3
        · exact False.elim (hp'S h1)
        · exact False.elim (hpnS h2)
        · obtain ⟨u, hu_mem, hu_long⟩ := h3 p hp σ' hσ'mem
          refine ⟨u, hu_mem, ⟨hu_long.mem, ?_, ?_⟩⟩
          · exact (simpleWordsFrom_suffix_append_singleton_iff hσ'long hu_long.mem).2
              hu_long.isSuffix
          · intro γ hγ hγw
            exact hu_long.le_length γ hγ
              ((simpleWordsFrom_suffix_append_singleton_iff hσ'long hγ).1 hγw)

/-- **Repaired Lemma `lem:sfx-compatibility-dfa-paths-to-words`**: Under suffix-compatibility AND
well-formedness of `S`, both conclusions hold for every path `p --w--> p_n` (`p ∈ S`, `w ≠ []`)
whose intermediate states lie outside `S`. -/
public theorem sfxCompatible_wellFormed_dfa_path_to_words {α : Type u} {Q : Type v}
    {M : DFA α Q} {S : Set Q}
    (hsc : AllTransitionsSuffixCompatible M S) (hwf : IsWellFormedSet M S)
    {p : Q} (hp : p ∈ S) {w : List α} (hw : w ≠ [])
    (hinter : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) :
    (∀ u, u <+: w → u ≠ w → ∀ l ∈ outSimpleWords M S p, ¬ (l <:+ u)) ∧
    ∃ u ∈ simpleWords M S p (M.evalFrom p w),
      IsLongestSuffixIn (simpleWordsFrom M S p) u w := by
  refine ⟨?_, sfxCompatible_dfa_path_longest_suffix hsc hp hw hinter⟩
  intro u hu hune l hl hlu
  obtain ⟨r, hrS, hlr⟩ := hl
  have hune_nil : u ≠ [] := fun hnil => by
    subst hnil; exact hlr.ne_nil (List.suffix_nil.1 hlu)
  have hult : u.length < w.length :=
    Nat.lt_of_le_of_ne hu.length_le
      (fun hlen => hune (eq_of_isPrefix_of_length_eq hu (List.prefix_refl w) hlen))
  have hupos : 0 < u.length := List.length_pos_iff.2 hune_nil
  have hu_eq : w.take u.length = u := by obtain ⟨s, rfl⟩ := hu; simp
  have hu_end_not_mem : M.evalFrom p u ∉ S := by
    rw [← hu_eq]; exact hinter u.length hupos hult
  have hinter_u : ∀ i, 0 < i → i < u.length → M.evalFrom p (u.take i) ∉ S := by
    intro i hi hiu
    have htake : u.take i = w.take i := by
      rw [← hu_eq, List.take_take, Nat.min_eq_left hiu.le]
    rw [htake]
    exact hinter i hi (lt_trans hiu hult)
  obtain ⟨β, hβmem, hβlong⟩ := sfxCompatible_dfa_path_longest_suffix hsc hp hune_nil hinter_u
  have hle : l.length ≤ β.length := hβlong.le_length l ⟨r, hlr⟩ hlu
  have hlβ : l <:+ β := isSuffix_of_isSuffix_of_length_le hlu hβlong.isSuffix hle
  exact hwf p hp r hrS (M.evalFrom p u) hu_end_not_mem l hlr β hβmem hlβ

/-- **Lemma `lem:sfx-compatibility-words-to-paths`** (holds unconditionally under
suffix-compatibility): if `p ∈ S` and `w ∈ Σ⁺` has no proper prefix ending in a word of
`Out(p, S)`, then all intermediate states of `M`'s run on `w` from `p` lie outside `S`, and the
longest suffix of `w` in `SP(p, S)` lies in `SP(p ⇝ M.evalFrom p w, S)`. -/
public theorem sfxCompatible_words_to_dfa_path {α : Type u} {Q : Type v}
    {M : DFA α Q} {S : Set Q} (hsc : AllTransitionsSuffixCompatible M S)
    {p : Q} (hp : p ∈ S) {w : List α} (hw : w ≠ [])
    (hnopref : ∀ u, u <+: w → u ≠ w → ∀ l ∈ outSimpleWords M S p, ¬ (l <:+ u)) :
    (∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) ∧
    ∃ u ∈ simpleWords M S p (M.evalFrom p w),
      IsLongestSuffixIn (simpleWordsFrom M S p) u w := by
  have hinter : ∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind k ih =>
      intro hk0 hkl hmem
      have htake_ne : w.take k ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        omega
      have hinter_k : ∀ j, 0 < j → j < (w.take k).length →
          M.evalFrom p ((w.take k).take j) ∉ S := by
        intro j hj0 hjk
        have hjk' : j < k := by rw [List.length_take] at hjk; omega
        rw [List.take_take, Nat.min_eq_left hjk'.le]
        exact ih j hjk' hj0 (lt_trans hjk' hkl)
      obtain ⟨σ, hσmem, hσlong⟩ :=
        sfxCompatible_dfa_path_longest_suffix hsc hp htake_ne hinter_k
      have htake_ne_w : w.take k ≠ w := by
        intro heq
        have := congrArg List.length heq
        rw [List.length_take] at this
        omega
      exact hnopref (w.take k) (List.take_prefix k w) htake_ne_w σ
        ⟨M.evalFrom p (w.take k), hmem, hσmem⟩ hσlong.isSuffix
  exact ⟨hinter, sfxCompatible_dfa_path_longest_suffix hsc hp hw hinter⟩

/-! ### Counterexample to Bullet (1) of Lemma `lem:sfx-compatibility-dfa-paths-to-words`
without Well-Formedness (Figure `fig:well-formed-set`) -/

/-- The 5-state DFA from Figure `fig:well-formed-set` (`0 = red`, `1 = blue`, `2 = yellow`,
`3 = green` (accept), `4 = white`; `false = a`, `true = b`). -/
private def figWellFormedDFA : DFA Bool (Fin 5) where
  start := 0
  accept := {3}
  step
    | 0, false => 1
    | 0, true => 4
    | 1, false => 1
    | 1, true => 2
    | 2, false => 3
    | 2, true => 0
    | 3, _ => 3
    | 4, _ => 4

/-- **Counterexample to Lemma `lem:sfx-compatibility-dfa-paths-to-words` Bullet (1)
without well-formedness**: In Figure `fig:well-formed-set` with `S = {0, 3, 4}`, every transition
of `M` is suffix-compatible w.r.t. `S`, the word `aba` from `0` visits only intermediate states
`1, 2 ∉ S`, yet its proper prefix `ab` ends with `b ∈ Out(0, S)`. -/
public theorem sfxCompatible_dfa_path_no_proper_prefix_counterexample :
    ∃ (M : DFA Bool (Fin 5)) (S : Set (Fin 5)) (p : Fin 5) (w : List Bool),
      M.start ∈ S ∧ M.accept ⊆ S ∧ AllTransitionsSuffixCompatible M S ∧
      p ∈ S ∧ w ≠ [] ∧
      (∀ i, 0 < i → i < w.length → M.evalFrom p (w.take i) ∉ S) ∧
      ∃ u, u <+: w ∧ u ≠ w ∧ ∃ l ∈ outSimpleWords M S p, l <:+ u := by
  let M := figWellFormedDFA
  let S : Set (Fin 5) := {0, 3, 4}
  -- Characterize `simpleWords M S 0 1` and `simpleWordsFrom M S 0`.
  have h01 : ∀ σ, σ ∈ simpleWords M S 0 1 → σ = [false] := by
    intro σ hσ
    rcases σ with _ | ⟨a, rest⟩
    · exact False.elim (hσ.ne_nil rfl)
    · cases a
      · rcases rest with _ | ⟨b, rest'⟩
        · rfl
        · cases b
          · -- `take 1 = [false]` -> 1, `take 2 = [false, false]` -> 1: cycle!
            have hcyc := hσ.no_cycle 1 2 (by omega) (by simp)
              (by simp [M, figWellFormedDFA])
            omega
          · -- `take 2` -> 2, must continue; check next letter or endpoint:
            rcases rest' with _ | ⟨c, rest''⟩
            · have := hσ.eval_eq; simp [M, figWellFormedDFA] at this
            · cases c
              · -- `take 3` -> 3 ∈ S
                have h3 : 3 < (false :: true :: false :: rest'').length := by
                  rcases rest'' with _ | ⟨d, ds⟩
                  · have := hσ.eval_eq; simp [M, figWellFormedDFA] at this
                  · simp
                exact False.elim (hσ.inter_not_mem 3 (by omega) h3
                  (by simp [M, figWellFormedDFA, S]))
              · -- `take 3` -> 0 ∈ S
                have h3 : 3 < (false :: true :: true :: rest'').length := by
                  rcases rest'' with _ | ⟨d, ds⟩
                  · have := hσ.eval_eq; simp [M, figWellFormedDFA] at this
                  · simp
                exact False.elim (hσ.inter_not_mem 3 (by omega) h3
                  (by simp [M, figWellFormedDFA, S]))
      · rcases rest with _ | ⟨b, rest'⟩
        · have := hσ.eval_eq; simp [M, figWellFormedDFA] at this
        · exact False.elim (hσ.inter_not_mem 1 (by omega) (by simp)
            (by simp [M, figWellFormedDFA, S]))
  have h31 : ∀ q ∈ ({3, 4} : Set (Fin 5)), ∀ σ, ¬ IsSimpleWord M S q 1 σ := by
    intro q hq σ hσ
    rcases σ with _ | ⟨a, rest⟩
    · exact hσ.ne_nil rfl
    · rcases hq with rfl | rfl
      · rcases rest with _ | ⟨b, rest'⟩
        · have := hσ.eval_eq; cases a <;> simp [M, figWellFormedDFA] at this
        · have h1 : M.evalFrom 3 ([a, b].take 1) = 3 := by cases a <;> rfl
          exact hσ.inter_not_mem 1 (by omega) (by simp) (by
            change M.evalFrom 3 [a] ∈ S; cases a <;> simp [M, figWellFormedDFA, S])
      · rcases rest with _ | ⟨b, rest'⟩
        · have := hσ.eval_eq; cases a <;> simp [M, figWellFormedDFA] at this
        · exact hσ.inter_not_mem 1 (by omega) (by simp) (by
            change M.evalFrom 4 [a] ∈ S; cases a <;> simp [M, figWellFormedDFA, S])
  have hsc : AllTransitionsSuffixCompatible M S := by
    intro q a
    fin_cases q
    · exact Or.inl (by simp [S])
    · cases a
      · -- `1 -a-> 1`: check `p ∈ S = {0, 3, 4}`
        right; right
        intro p hp σ hσ
        rcases hp with rfl | rfl | rfl
        · have hσeq : σ = [false] := h01 σ hσ
          subst hσeq
          refine ⟨[false], isSimpleWord_singleton M S 0 false,
            ⟨⟨1, isSimpleWord_singleton M S 0 false⟩, ⟨[false], rfl⟩, ?_⟩⟩
          intro γ ⟨qγ, hqγ⟩ hγs
          have hlen := hγs.length_le
          rcases γ with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
          · exact False.elim (hqγ.ne_nil rfl)
          · simp
          · rcases cs with _ | ⟨c₃, cs'⟩
            · have heq : [c₁, c₂] = [false, false] :=
                eq_of_isSuffix_of_length_eq hγs (List.suffix_refl _) rfl
              rw [heq] at hqγ
              have hcyc := hqγ.no_cycle 1 2 (by omega) (by simp) (by decide)
              omega
            · simp at hlen
        · exact False.elim (h31 3 (Or.inl rfl) σ hσ)
        · exact False.elim (h31 4 (Or.inr rfl) σ hσ)
      · -- `1 -b-> 2`: check `p ∈ S = {0, 3, 4}`
        right; right
        intro p hp σ hσ
        rcases hp with rfl | rfl | rfl
        · have hσeq : σ = [false] := h01 σ hσ
          subst hσeq
          have hab : IsSimpleWord M S 0 2 [false, true] := by
            refine ⟨by decide, by decide, ?_, ?_⟩
            · intro i hi hlt
              have hi1 : i = 1 := by simp at hlt; omega
              subst hi1; simp [M, figWellFormedDFA, S]
            · intro i j hij hj heq
              have hj' : j ≤ 2 := by simpa using hj
              have hi' : i < 2 := lt_of_lt_of_le hij hj'
              interval_cases i <;> interval_cases j <;> simp [M, figWellFormedDFA] at heq
          refine ⟨[false, true], hab, ⟨⟨2, hab⟩, List.suffix_refl _, fun _ _ hl => hl.length_le⟩⟩
        · exact False.elim (h31 3 (Or.inl rfl) σ hσ)
        · exact False.elim (h31 4 (Or.inr rfl) σ hσ)
    · -- `q = 2`: both `2 -a-> 3` and `2 -b-> 0` land in `S`!
      right; left
      cases a <;> simp [M, figWellFormedDFA, S]
    · exact Or.inl (by simp [S])
    · exact Or.inl (by simp [S])
  refine ⟨M, S, 0, [false, true, false], by simp [M, figWellFormedDFA, S], ?_, hsc,
    by simp [S], by decide, ?_, ?_⟩
  · intro x hx
    have hx3 : x = 3 := hx
    subst hx3; simp [S]
  · intro i hi hlt
    have hlt' : i < 3 := by simpa using hlt
    interval_cases i <;> simp [M, figWellFormedDFA, S]
  · refine ⟨[false, true], ⟨[false], rfl⟩, by decide, [true], ?_, ⟨[false], rfl⟩⟩
    exact ⟨4, by simp [S], isSimpleWord_singleton M S 0 true⟩

/-! ### Theorem `thm:suffix-tracking-is-correct` & Well-Formedness of Induced DSAs -/

/-- Every DSA induced from a well-formed set `S` is a well-formed DSA. -/
public theorem inducedDSA_isWellFormed {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    (M : DFA α Q) (S : Set Q) (hstart : M.start ∈ S) (hacc : M.accept ⊆ S)
    (hwf : IsWellFormedSet M S) :
    (inducedDSA M S hstart hacc).IsWellFormed := by
  rw [DSA.isWellFormed_iff]
  intro p u hu v hv γ hγpref hγneV hsu
  have hγne : γ ≠ [] := fun hnil => by
    subst hnil
    exact (inducedDSA M S hstart hacc).ne_nil_of_mem_out hu (List.suffix_nil.1 hsu)
  rw [inducedDSA_out_eq] at hu hv
  obtain ⟨r, hrS, hur⟩ := hu
  obtain ⟨q, _, hvq⟩ := hv
  have hlt : γ.length < v.length :=
    Nat.lt_of_le_of_ne hγpref.length_le
      (fun hlen => hγneV (eq_of_isPrefix_of_length_eq hγpref (List.prefix_refl v) hlen))
  have hpos : 0 < γ.length := List.length_pos_iff.2 hγne
  have htake : v.take γ.length = γ := by obtain ⟨s, rfl⟩ := hγpref; simp
  have hq'S : M.evalFrom p.1 γ ∉ S := by
    rw [← htake]; exact hvq.inter_not_mem γ.length hpos hlt
  have hγsimple : IsSimpleWord M S p.1 (M.evalFrom p.1 γ) γ := htake ▸ hvq.take hpos hlt
  exact hwf p.1 p.2 r hrS (M.evalFrom p.1 γ) hq'S u hur γ hγsimple hsu

/-- Acceptance equivalence from every state `p ∈ S` of the induced DSA of a suffix-tracking set. -/
public theorem inducedDSA_acceptsFrom_iff {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    {M : DFA α Q} {S : Set Q} (hst : IsSuffixTrackingSet M S) (p : S) (w : List α) :
    w ∈ (inducedDSA M S hst.start_mem hst.accept_sub).AcceptsFrom p ↔
      M.evalFrom p.1 w ∈ M.accept := by
  set A := inducedDSA M S hst.start_mem hst.accept_sub
  induction hlen : w.length using Nat.strong_induction_on generalizing p w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw
      rw [DSA.mem_acceptsFrom_nil, DFA.evalFrom_nil]
      exact mem_inducedDSA_accept M S hst.start_mem hst.accept_sub
    · by_cases hhit : ∃ i, 0 < i ∧ i ≤ w.length ∧ M.evalFrom p.1 (w.take i) ∈ S
      · -- Find the smallest `1 ≤ i ≤ w.length` where `M.evalFrom p.1 (w.take i) ∈ S`.
        classical
        let i := Nat.find hhit
        obtain ⟨hi0, hile, hiS⟩ := Nat.find_spec hhit
        have hinter : ∀ j, 0 < j → j < (w.take i).length →
            M.evalFrom p.1 ((w.take i).take j) ∉ S := by
          intro j hj0 hji
          have hji' : j < i := by rw [List.length_take] at hji; omega
          rw [List.take_take, Nat.min_eq_left hji'.le]
          intro hmem
          exact Nat.find_min hhit hji' ⟨hj0, le_trans hji'.le hile, hmem⟩
        have hw₁ne : w.take i ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at this
          omega
        obtain ⟨hnopref, u, husimple, hulong⟩ :=
          sfxCompatible_wellFormed_dfa_path_to_words hst.suffix_compatible hst.well_formed
            p.2 hw₁ne hinter
        let q : S := ⟨M.evalFrom p.1 (w.take i), hiS⟩
        let t : Transition α S := ⟨p, u, q⟩
        have htmem : t ∈ A.transitions :=
          (mem_inducedDSA_transitions M S hst.start_mem hst.accept_sub).2 husimple
        have hmv : A.IsMove t (w.take i) := by
          refine ⟨htmem, ⟨DSA.mem_out.2 ⟨q, htmem⟩, hulong.isSuffix, ?_⟩, ?_⟩
          · intro l hl hls
            rw [inducedDSA_out_eq] at hl
            exact hulong.le_length l (outSimpleWords_subset_simpleWordsFrom M S p.1 hl) hls
          · intro pre hpre hne l hl hls
            rw [inducedDSA_out_eq] at hl
            exact hnopref pre hpre hne l hl hls
        have hdecomp : w.take i ++ w.drop i = w := List.take_append_drop i w
        have hdroplt : (w.drop i).length < n := by
          rw [List.length_drop]; omega
        rw [← hdecomp, DSA.mem_acceptsFrom_of_isMove (t := t) rfl hmv,
          ih (w.drop i).length hdroplt q (w.drop i) rfl, DFA.evalFrom_of_append]
      · -- No nonempty prefix of `w` reaches `S`: `M.evalFrom p.1 w ∉ S` (hence `∉ M.accept`)
        -- and `A` has no move on any prefix of `w` (hence `w ∉ A.AcceptsFrom p`).
        push Not at hhit
        have hnotacc : M.evalFrom p.1 w ∉ M.accept := by
          intro hacc
          have hpos : 0 < w.length := List.length_pos_iff.2 hw
          have := hhit w.length hpos (le_refl _)
          rw [List.take_length] at this
          exact this (hst.accept_sub hacc)
        have hnomove : A.HasNoMovePrefix p w := by
          rw [DSA.hasNoMovePrefix_iff]
          intro pre hpre l hl hls
          rw [inducedDSA_out_eq] at hl
          obtain ⟨r, hrS, hlr⟩ := hl
          have hpre_ne : pre ≠ [] := fun hnil => by
            subst hnil; exact hlr.ne_nil (List.suffix_nil.1 hls)
          have hpre_pos : 0 < pre.length := List.length_pos_iff.2 hpre_ne
          have hpre_eq : w.take pre.length = pre := by obtain ⟨s, rfl⟩ := hpre; simp
          have hpre_end : M.evalFrom p.1 pre ∉ S := by
            rw [← hpre_eq]; exact hhit pre.length hpre_pos hpre.length_le
          have hinter_pre : ∀ j, 0 < j → j < pre.length → M.evalFrom p.1 (pre.take j) ∉ S := by
            intro j hj0 hjlt
            have htake : pre.take j = w.take j := by
              rw [← hpre_eq, List.take_take, Nat.min_eq_left hjlt.le]
            rw [htake]
            exact hhit j hj0 (le_trans hjlt.le hpre.length_le)
          obtain ⟨β, hβsimple, hβlong⟩ :=
            sfxCompatible_dfa_path_longest_suffix hst.suffix_compatible p.2 hpre_ne hinter_pre
          have hle : l.length ≤ β.length := hβlong.le_length l ⟨r, hlr⟩ hls
          have hlβ : l <:+ β := isSuffix_of_isSuffix_of_length_le hls hβlong.isSuffix hle
          exact hst.well_formed p.1 p.2 r hrS (M.evalFrom p.1 pre) hpre_end l hlr β hβsimple hlβ
        rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hnomove]
        constructor
        · rintro ⟨hnil, _⟩; exact False.elim (hw hnil)
        · intro hacc; exact False.elim (hnotacc hacc)

/-- **Theorem `thm:suffix-tracking-is-correct`**: If `S` is a suffix-tracking set of a complete
DFA `M`, then the induced DSA `A_S` recognizes the same language as `M`. -/
public theorem inducedDSA_language_eq {α : Type u} {Q : Type v} [Fintype α] [Fintype Q]
    {M : DFA α Q} {S : Set Q} (hst : IsSuffixTrackingSet M S) :
    (inducedDSA M S hst.start_mem hst.accept_sub).language = M.accepts := by
  ext w
  rw [DSA.language_eq_acceptsFrom_init, inducedDSA_init,
    inducedDSA_acceptsFrom_iff hst ⟨M.start, hst.start_mem⟩ w, DFA.mem_accepts, DFA.eval]

end Papers.arxiv_2505_09353
