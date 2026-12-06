module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.CircuitMetropolis

/-!
# Multi-Gate Post-Selection Metropolis Markov Chain

Formalizes Section 3.2 (`circuits.tex:83-113`)
of Mayer et al., *Rare Event Simulation of Quantum Error-Correcting Circuits*
(`arXiv:2509.13678v4`):

1. **Multi-gate candidate sets and proposal step** (`circuits.tex:88`): `multiStepCandidates`,
   `mem_multiStepCandidates_iff`, `multiStepCandidates_nonempty`, `singletonCircuitEvent`,
   `multiCircuitStep`, `circuitEventToOption_multiCircuitStep`, `multiCircuitStep_singleton`,
   `multiCircuitStep_ne_self`, and `multiCircuitStep_injective`.
2. **Addition/deletion/alteration partition and move reversal** (`circuits.tex:88, 100`):
   `multiAddPairs`, `multiDelPairs`, `multiAltPairs`, `card_multiStep_partition`,
   `multiReverseDelta`, and `multiCircuitStep_reverse`.
3. **Multi-gate acceptance probability and detailed balance ratio** (`circuits.tex:90-104`):
`gateAcceptWeight`, `multiCircuitAccept`, and
   `circuitProb_multiCircuitStep_ratio`.
4. **Multi-gate transition matrix, stochasticity, reversibility, and TV mixing**:
   `multiCircuitMatrix`, `multiCircuitMatrix_detailedBalance_ratio`,
   `isStochasticMatrix_multiCircuitMatrix`, `isReversibleMeasure_multiCircuitMatrix`,
   `isStationaryMeasure_multiCircuitMatrix`, `isReversible_multiCircuitKernel`,
   `isAperiodic_multiCircuitMatrix_of_pos_self`, and
   `tendsto_maxTvDist_multiCircuitMatrix_of_pos_self`.
5. **Post-selection island vs. multi-step mixing witness** (`circuits.tex:84-104`):
   `postSelection_island_and_multiStep_mixing`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_13678

open scoped Papers.arxiv_2509_13678 BigOperators ENNReal Matrix NNReal Topology
open Finset Filter MeasureTheory ProbabilityTheory

/-! ### 1. Multi-gate candidate sets and proposal step (`circuits.tex:88`) -/

section MultiStepProposal

/-- Candidate set `S` of nonempty physically viable `(gate, fault)` sets of cardinality at most
`k` (`circuits.tex:88`). -/
noncomputable def multiStepCandidates (G : Type*) (F : G → Type*)
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] (k : ℕ) :
    Finset (CircuitEvent G F) :=
  Finset.univ.filter fun Δ : CircuitEvent G F ↦ 1 ≤ Δ.pairs.card ∧ Δ.pairs.card ≤ k

/-- Membership characterization for `multiStepCandidates`. -/
@[simp]
theorem mem_multiStepCandidates_iff {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] (k : ℕ) (Δ : CircuitEvent G F) :
    Δ ∈ multiStepCandidates G F k ↔ 1 ≤ Δ.pairs.card ∧ Δ.pairs.card ≤ k := by
  simp [multiStepCandidates]

/-- Single-pair `CircuitEvent` containing only the `(gate, fault)` pair `e`. -/
@[expose] def singletonCircuitEvent {G : Type*} {F : G → Type*}
    (e : Σ g : G, F g) : CircuitEvent G F where
  pairs := {e}
  unique_fault := fun _ _ _ h₁ h₂ ↦ by
    simp only [Finset.mem_singleton] at h₁ h₂
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h₁.trans h₂.symm)).2

/-- Pair set of `singletonCircuitEvent e` is `{e}`. -/
@[simp]
theorem singletonCircuitEvent_pairs {G : Type*} {F : G → Type*} (e : Σ g : G, F g) :
    (singletonCircuitEvent e).pairs = {e} := rfl

/-- `multiStepCandidates G F k` is nonempty whenever `G` and every `F g` are nonempty and
`1 ≤ k`. -/
theorem multiStepCandidates_nonempty {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)]
    [Nonempty G] [∀ g, Nonempty (F g)] {k : ℕ} (hk : 1 ≤ k) :
    (multiStepCandidates G F k).Nonempty := by
  let e : Σ g : G, F g := ⟨Classical.arbitrary G, Classical.arbitrary _⟩
  exact ⟨singletonCircuitEvent e,
    (mem_multiStepCandidates_iff k _).mpr ⟨by simp, by simpa using hk⟩⟩

/-- Multi-gate proposal `E'` modifying `E` by a candidate configuration `Δ`
(`circuits.tex:88`): gates inactive in `Δ` keep their `E` status, pairs in `Δ \ E` are added
(replacing any existing fault at that gate), and pairs in `Δ ∩ E` are dropped. -/
@[expose] def multiCircuitStep {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) : CircuitEvent G F where
  pairs := (E.pairs.filter fun e ↦ e.1 ∉ Δ.activeGates) ∪ (Δ.pairs \ E.pairs)
  unique_fault := by
    intro g f₁ f₂ h1 h2
    rcases Finset.mem_union.mp h1 with h1E | h1D <;>
      rcases Finset.mem_union.mp h2 with h2E | h2D
    · exact E.unique_fault g f₁ f₂ (Finset.mem_filter.mp h1E).1 (Finset.mem_filter.mp h2E).1
    · exact absurd (mem_activeGates.mpr ⟨f₂, (Finset.mem_sdiff.mp h2D).1⟩)
        (Finset.mem_filter.mp h1E).2
    · exact absurd (mem_activeGates.mpr ⟨f₁, (Finset.mem_sdiff.mp h1D).1⟩)
        (Finset.mem_filter.mp h2E).2
    · exact Δ.unique_fault g f₁ f₂ (Finset.mem_sdiff.mp h1D).1 (Finset.mem_sdiff.mp h2D).1

/-- Per-gate `Option` characterization of `multiCircuitStep E Δ`. -/
theorem circuitEventToOption_multiCircuitStep {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) (g : G) :
    circuitEventToOption (multiCircuitStep E Δ) g =
      match circuitEventToOption Δ g with
      | none => circuitEventToOption E g
      | some f => if circuitEventToOption E g = some f then none else some f := by
  cases hΔ : circuitEventToOption Δ g with
  | none =>
    have hgΔ : g ∉ Δ.activeGates := (circuitEventToOption_eq_none_iff Δ g).mp hΔ
    cases hE : circuitEventToOption E g with
    | none =>
      have hgE : g ∉ E.activeGates := (circuitEventToOption_eq_none_iff E g).mp hE
      rw [circuitEventToOption_eq_none_iff, mem_activeGates]
      rintro ⟨f, hf⟩
      rcases Finset.mem_union.mp hf with h1 | h2
      · exact hgE (mem_activeGates.mpr ⟨f, (Finset.mem_filter.mp h1).1⟩)
      · exact hgΔ (mem_activeGates.mpr ⟨f, (Finset.mem_sdiff.mp h2).1⟩)
    | some f =>
      have hfE : (⟨g, f⟩ : Σ x, F x) ∈ E.pairs := (circuitEventToOption_eq_some_iff E g f).mp hE
      rw [circuitEventToOption_eq_some_iff]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfE, hgΔ⟩)
  | some f =>
    have hfΔ : (⟨g, f⟩ : Σ x, F x) ∈ Δ.pairs := (circuitEventToOption_eq_some_iff Δ g f).mp hΔ
    have hgΔ : g ∈ Δ.activeGates := mem_activeGates.mpr ⟨f, hfΔ⟩
    by_cases hEf : circuitEventToOption E g = some f
    · have hfE : (⟨g, f⟩ : Σ x, F x) ∈ E.pairs :=
        (circuitEventToOption_eq_some_iff E g f).mp hEf
      simp only [hEf, ↓reduceIte]
      rw [circuitEventToOption_eq_none_iff, mem_activeGates]
      rintro ⟨f', hf'⟩
      rcases Finset.mem_union.mp hf' with h1 | h2
      · exact (Finset.mem_filter.mp h1).2 hgΔ
      · obtain ⟨hf'Δ, hf'nE⟩ := Finset.mem_sdiff.mp h2
        have heq := Δ.unique_fault g f' f hf'Δ hfΔ
        rw [heq] at hf'nE
        exact hf'nE hfE
    · simp only [hEf, ↓reduceIte]
      have hfnE : (⟨g, f⟩ : Σ x, F x) ∉ E.pairs :=
        fun hm ↦ hEf ((circuitEventToOption_eq_some_iff E g f).mpr hm)
      rw [circuitEventToOption_eq_some_iff]
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hfΔ, hfnE⟩)

/-- Specializing `multiCircuitStep` to a singleton `singletonCircuitEvent e` recovers the
single-gate `circuitStep E e`. -/
theorem multiCircuitStep_singleton {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E : CircuitEvent G F) (e : Σ g : G, F g) :
    multiCircuitStep E (singletonCircuitEvent e) = circuitStep E e := by
  ext ⟨g, f⟩
  rw [← circuitEventToOption_eq_some_iff, ← circuitEventToOption_eq_some_iff,
    circuitEventToOption_multiCircuitStep, circuitEventToOption_circuitStep]
  by_cases hg : g = e.1
  · subst hg
    have hsing : circuitEventToOption (singletonCircuitEvent e) e.1 = some e.2 :=
      (circuitEventToOption_eq_some_iff (singletonCircuitEvent e) e.1 e.2).mpr (by simp)
    rw [hsing, Function.update_self]
  · have hsing : circuitEventToOption (singletonCircuitEvent e) g = none := by
      rw [circuitEventToOption_eq_none_iff, mem_activeGates]
      rintro ⟨f', hf'⟩
      simp only [singletonCircuitEvent_pairs, Finset.mem_singleton] at hf'
      exact hg (congrArg Sigma.fst hf')
    rw [hsing, Function.update_of_ne hg]

/-- Any nonempty alteration `Δ` produces a strictly distinct configuration
`multiCircuitStep E Δ ≠ E`. -/
theorem multiCircuitStep_ne_self {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) (hΔ : Δ.pairs.Nonempty) :
    multiCircuitStep E Δ ≠ E := by
  obtain ⟨⟨g, f⟩, hgf⟩ := hΔ
  have hoptΔ : circuitEventToOption Δ g = some f :=
    (circuitEventToOption_eq_some_iff Δ g f).mpr hgf
  intro hEq
  have hg := congrFun (congrArg circuitEventToOption hEq) g
  rw [circuitEventToOption_multiCircuitStep, hoptΔ] at hg
  dsimp only at hg
  split_ifs at hg with hEf
  · exact nomatch hg.trans hEf
  · exact hEf hg.symm

/-- For fixed `E`, `multiCircuitStep E` is injective on `CircuitEvent G F`. -/
theorem multiCircuitStep_injective {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E : CircuitEvent G F) :
    Function.Injective (multiCircuitStep E) := by
  intro Δ₁ Δ₂ h
  ext ⟨g, f⟩
  rw [← circuitEventToOption_eq_some_iff, ← circuitEventToOption_eq_some_iff]
  have hopt : circuitEventToOption Δ₁ g = circuitEventToOption Δ₂ g := by
    have hg := congrFun (congrArg circuitEventToOption h) g
    rw [circuitEventToOption_multiCircuitStep, circuitEventToOption_multiCircuitStep] at hg
    cases h1 : circuitEventToOption Δ₁ g with
    | none =>
      cases h2 : circuitEventToOption Δ₂ g with
      | none => rfl
      | some f₂ =>
        rw [h1, h2] at hg
        dsimp only at hg
        split_ifs at hg with hE
        · exact absurd (hE.symm.trans hg) (by simp)
        · exact absurd hg hE
    | some f₁ =>
      cases h2 : circuitEventToOption Δ₂ g with
      | none =>
        rw [h1, h2] at hg
        dsimp only at hg
        split_ifs at hg with hE
        · exact absurd (hg.trans hE) (by simp)
        · exact absurd hg.symm hE
      | some f₂ =>
        rw [h1, h2] at hg
        dsimp only at hg
        by_cases hE1 : circuitEventToOption E g = some f₁ <;>
          by_cases hE2 : circuitEventToOption E g = some f₂
        · rw [hE1] at hE2; exact hE2
        · rw [hE1, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd (hE1.trans hp) hE2)] at hg
          cases hg
        · rw [hE2, ite_eq_right_iff.mpr (fun hp ↦ absurd (hE2.trans hp) hE1),
            ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)] at hg
          cases hg
        · simp only [hE1, hE2, ↓reduceIte] at hg; exact hg
  rw [hopt]

end MultiStepProposal

/-! ### 2. Addition/deletion/alteration partition and reversal (`circuits.tex:88, 100`) -/

section MultiStepPartition

/-- Gate-fault pairs added by `Δ` to `E`: `(g, f) ∈ Δ` with `g ∉ E.activeGates` (`k₁` in
`circuits.tex:88`). -/
@[expose] def multiAddPairs {G : Type*} {F : G → Type*} [DecidableEq G]
    (E Δ : CircuitEvent G F) : Finset (Σ g : G, F g) :=
  Δ.pairs.filter fun e ↦ e.1 ∉ E.activeGates

/-- Membership characterization for `multiAddPairs`. -/
theorem mem_multiAddPairs {G : Type*} {F : G → Type*} [DecidableEq G]
    (E Δ : CircuitEvent G F) (e : Σ g : G, F g) :
    e ∈ multiAddPairs E Δ ↔ e ∈ Δ.pairs ∧ e.1 ∉ E.activeGates := by
  simp [multiAddPairs]

/-- Gate-fault pairs deleted by `Δ` from `E`: `(g, f) ∈ Δ ∩ E` (`k₂` in
`circuits.tex:88`). -/
@[expose] def multiDelPairs {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) : Finset (Σ g : G, F g) :=
  Δ.pairs.filter fun e ↦ e ∈ E.pairs

/-- Membership characterization for `multiDelPairs`. -/
theorem mem_multiDelPairs {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) (e : Σ g : G, F g) :
    e ∈ multiDelPairs E Δ ↔ e ∈ Δ.pairs ∧ e ∈ E.pairs := by
  simp [multiDelPairs]

/-- Gate-fault pairs in `Δ` that alter an existing fault at the same gate in `E`:
`(g, f) ∈ Δ` with `g ∈ E.activeGates` and `(g, f) ∉ E` (`k₃` in `circuits.tex:88`). -/
@[expose] def multiAltPairs {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) : Finset (Σ g : G, F g) :=
  Δ.pairs.filter fun e ↦ e.1 ∈ E.activeGates ∧ e ∉ E.pairs

/-- Membership characterization for `multiAltPairs`. -/
theorem mem_multiAltPairs {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) (e : Σ g : G, F g) :
    e ∈ multiAltPairs E Δ ↔ e ∈ Δ.pairs ∧ e.1 ∈ E.activeGates ∧ e ∉ E.pairs := by
  simp [multiAltPairs]

/-- Cardinality partition `|Δ| = k₁ + k₂ + k₃` (`circuits.tex:88`). -/
theorem card_multiStep_partition {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) :
    Δ.pairs.card =
      (multiAddPairs E Δ).card + (multiDelPairs E Δ).card + (multiAltPairs E Δ).card := by
  have hunion : Δ.pairs = (multiAddPairs E Δ ∪ multiDelPairs E Δ) ∪ multiAltPairs E Δ := by
    ext e
    simp only [Finset.mem_union, mem_multiAddPairs, mem_multiDelPairs, mem_multiAltPairs]
    constructor
    · intro he
      by_cases hg : e.1 ∈ E.activeGates
      · by_cases hm : e ∈ E.pairs
        · exact Or.inl (Or.inr ⟨he, hm⟩)
        · exact Or.inr ⟨he, hg, hm⟩
      · exact Or.inl (Or.inl ⟨he, hg⟩)
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hdisj12 : Disjoint (multiAddPairs E Δ) (multiDelPairs E Δ) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (mem_multiAddPairs E Δ e).mp h1 |>.2
        (mem_activeGates.mpr ⟨e.2, ((mem_multiDelPairs E Δ e).mp h2).2⟩)
  have hdisj123 : Disjoint (multiAddPairs E Δ ∪ multiDelPairs E Δ) (multiAltPairs E Δ) :=
    Finset.disjoint_left.mpr fun e h12 h3 ↦ by
      obtain ⟨_, hg, hm⟩ := (mem_multiAltPairs E Δ e).mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact ((mem_multiAddPairs E Δ e).mp h1).2 hg
      · exact hm ((mem_multiDelPairs E Δ e).mp h2).2
  rw [hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]

/-- Reverse alteration `Δ'` mapping `E' = multiCircuitStep E Δ` back to `E`: additions and
deletions are retained (with roles swapped), while each altered pair `(g, f) ∈ Δ` with
`(g, h) ∈ E` is replaced by `(g, h)` (`circuits.tex:100`). -/
@[expose] def multiReverseDelta {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) : CircuitEvent G F where
  pairs :=
    (Δ.pairs.filter fun e ↦ e.1 ∉ E.activeGates ∨ e ∈ E.pairs) ∪
      (E.pairs.filter fun e ↦ e.1 ∈ Δ.activeGates ∧ e ∉ Δ.pairs)
  unique_fault := by
    intro g x₁ x₂ h1 h2
    rcases Finset.mem_union.mp h1 with h1D | h1E <;>
      rcases Finset.mem_union.mp h2 with h2D | h2E
    · exact Δ.unique_fault g x₁ x₂ (Finset.mem_filter.mp h1D).1 (Finset.mem_filter.mp h2D).1
    · obtain ⟨hx1D, hcond⟩ := Finset.mem_filter.mp h1D
      obtain ⟨hx2E, _, hx2nD⟩ := Finset.mem_filter.mp h2E
      rcases hcond with hg | hx1E
      · exact absurd (mem_activeGates.mpr ⟨x₂, hx2E⟩) hg
      · have heq := E.unique_fault g x₁ x₂ hx1E hx2E
        rw [heq] at hx1D
        exact absurd hx1D hx2nD
    · obtain ⟨hx1E, _, hx1nD⟩ := Finset.mem_filter.mp h1E
      obtain ⟨hx2D, hcond⟩ := Finset.mem_filter.mp h2D
      rcases hcond with hg | hx2E
      · exact absurd (mem_activeGates.mpr ⟨x₁, hx1E⟩) hg
      · have heq := E.unique_fault g x₁ x₂ hx1E hx2E
        rw [← heq] at hx2D
        exact absurd hx2D hx1nD
    · exact E.unique_fault g x₁ x₂ (Finset.mem_filter.mp h1E).1 (Finset.mem_filter.mp h2E).1

/-- Per-gate `Option` characterization of `multiReverseDelta E Δ`. -/
theorem circuitEventToOption_multiReverseDelta {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) (g : G) :
    circuitEventToOption (multiReverseDelta E Δ) g =
      match circuitEventToOption Δ g with
      | none => none
      | some f => match circuitEventToOption E g with
        | none => some f
        | some h => some h := by
  cases hΔ : circuitEventToOption Δ g with
  | none =>
    have hgΔ : g ∉ Δ.activeGates := (circuitEventToOption_eq_none_iff Δ g).mp hΔ
    rw [circuitEventToOption_eq_none_iff, mem_activeGates]
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hgΔ (mem_activeGates.mpr ⟨x, (Finset.mem_filter.mp h1).1⟩)
    · exact hgΔ (Finset.mem_filter.mp h2).2.1
  | some f =>
    have hfΔ : (⟨g, f⟩ : Σ x, F x) ∈ Δ.pairs := (circuitEventToOption_eq_some_iff Δ g f).mp hΔ
    have hgΔ : g ∈ Δ.activeGates := mem_activeGates.mpr ⟨f, hfΔ⟩
    cases hE : circuitEventToOption E g with
    | none =>
      have hgE : g ∉ E.activeGates := (circuitEventToOption_eq_none_iff E g).mp hE
      rw [circuitEventToOption_eq_some_iff]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfΔ, Or.inl hgE⟩)
    | some h =>
      have hhE : (⟨g, h⟩ : Σ x, F x) ∈ E.pairs := (circuitEventToOption_eq_some_iff E g h).mp hE
      rw [circuitEventToOption_eq_some_iff]
      by_cases hfh : f = h
      · subst hfh
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfΔ, Or.inr hhE⟩)
      · have hhnD : (⟨g, h⟩ : Σ x, F x) ∉ Δ.pairs :=
          fun hm ↦ hfh (Δ.unique_fault g f h hfΔ hm)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhE, hgΔ, hhnD⟩)

/-- Reversal properties of `multiReverseDelta E Δ` (`circuits.tex:100`):
1. `Δ' = multiReverseDelta E Δ` preserves cardinality (`Δ'.pairs.card = Δ.pairs.card`);
2. applying `Δ'` to `E' = multiCircuitStep E Δ` returns `E`;
3. additions and deletions swap (`multiAddPairs E' Δ' = multiDelPairs E Δ` and
   `multiDelPairs E' Δ' = multiAddPairs E Δ`);
4. altered-gate count is preserved (`(multiAltPairs E' Δ').card = (multiAltPairs E Δ).card`);
5. altered faults swap `(f ↔ h)` at each altered gate. -/
theorem multiCircuitStep_reverse {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E Δ : CircuitEvent G F) :
    let E' := multiCircuitStep E Δ
    let Δ' := multiReverseDelta E Δ
    Δ'.pairs.card = Δ.pairs.card ∧
      multiCircuitStep E' Δ' = E ∧
      multiAddPairs E' Δ' = multiDelPairs E Δ ∧
      multiDelPairs E' Δ' = multiAddPairs E Δ ∧
      (multiAltPairs E' Δ').card = (multiAltPairs E Δ).card ∧
      (∀ g (f h : F g),
        (⟨g, f⟩ ∈ multiAltPairs E Δ ∧ ⟨g, h⟩ ∈ E.pairs) ↔
          (⟨g, h⟩ ∈ multiAltPairs E' Δ' ∧ ⟨g, f⟩ ∈ E'.pairs)) := by
  intro E' Δ'
  have hact : Δ'.activeGates = Δ.activeGates := by
    ext g
    rw [mem_activeGates_iff_isSome, mem_activeGates_iff_isSome,
      circuitEventToOption_multiReverseDelta]
    cases circuitEventToOption Δ g with
    | none => simp
    | some f => cases circuitEventToOption E g <;> simp
  have hcard : Δ'.pairs.card = Δ.pairs.card := by
    rw [← activeGates_card Δ', ← activeGates_card Δ, hact]
  have hstep_back : multiCircuitStep E' Δ' = E := by
    ext ⟨g, x⟩
    rw [← circuitEventToOption_eq_some_iff, ← circuitEventToOption_eq_some_iff,
      circuitEventToOption_multiCircuitStep, circuitEventToOption_multiReverseDelta,
      circuitEventToOption_multiCircuitStep]
    cases circuitEventToOption Δ g with
    | none => simp
    | some f =>
      cases circuitEventToOption E g with
      | none => simp
      | some h =>
        by_cases hfh : f = h
        · subst hfh; simp
        · simp [hfh, Ne.symm hfh]
  have hadd_del : multiAddPairs E' Δ' = multiDelPairs E Δ := by
    ext ⟨g, x⟩
    dsimp only [E', Δ']
    simp only [mem_multiAddPairs, mem_multiDelPairs, mem_activeGates_iff_isSome,
      ← circuitEventToOption_eq_some_iff, circuitEventToOption_multiReverseDelta,
      circuitEventToOption_multiCircuitStep]
    cases circuitEventToOption Δ g with
    | none => simp
    | some f =>
      cases circuitEventToOption E g with
      | none => simp
      | some h =>
        by_cases hfh : f = h
        · subst hfh; simp
        · dsimp only
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd (Option.some.inj hp).symm hfh]
          simp only [Option.isSome_some, not_true_eq_false, and_false, false_iff,
            Option.some.injEq]
          rintro ⟨rfl, hh⟩; exact hfh hh.symm
  have hdel_add : multiDelPairs E' Δ' = multiAddPairs E Δ := by
    ext ⟨g, x⟩
    dsimp only [E', Δ']
    simp only [mem_multiDelPairs, mem_multiAddPairs, mem_activeGates_iff_isSome,
      ← circuitEventToOption_eq_some_iff, circuitEventToOption_multiReverseDelta,
      circuitEventToOption_multiCircuitStep]
    cases circuitEventToOption Δ g with
    | none => simp
    | some f =>
      cases circuitEventToOption E g with
      | none => simp
      | some h =>
        by_cases hfh : f = h
        · subst hfh; simp
        · dsimp only
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd (Option.some.inj hp).symm hfh]
          simp only [Option.isSome_some, not_true_eq_false, and_false, iff_false,
            Option.some.injEq]
          rintro ⟨hh, rfl⟩; exact hfh hh.symm
  have halt_card : (multiAltPairs E' Δ').card = (multiAltPairs E Δ).card := by
    have h1 := card_multiStep_partition E Δ
    have h2 := card_multiStep_partition E' Δ'
    rw [hcard, hadd_del, hdel_add] at h2
    omega
  have halt_swap : ∀ g (f h : F g),
      (⟨g, f⟩ ∈ multiAltPairs E Δ ∧ ⟨g, h⟩ ∈ E.pairs) ↔
        (⟨g, h⟩ ∈ multiAltPairs E' Δ' ∧ ⟨g, f⟩ ∈ E'.pairs) := by
    intro g f h
    dsimp only [E', Δ']
    simp only [mem_multiAltPairs, mem_activeGates_iff_isSome,
      ← circuitEventToOption_eq_some_iff, circuitEventToOption_multiReverseDelta,
      circuitEventToOption_multiCircuitStep]
    cases circuitEventToOption Δ g with
    | none => simp
    | some f₀ =>
      cases circuitEventToOption E g with
      | none => simp
      | some h₀ =>
        by_cases hfh : f₀ = h₀
        · subst hfh; simp
        · dsimp only
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd (Option.some.inj hp).symm hfh]
          simp only [Option.some.injEq, Option.isSome_some, true_and]
          exact ⟨fun ⟨⟨rfl, hne⟩, rfl⟩ ↦ ⟨⟨rfl, Ne.symm hne⟩, rfl⟩,
            fun ⟨⟨rfl, hne⟩, rfl⟩ ↦ ⟨⟨rfl, Ne.symm hne⟩, rfl⟩⟩
  exact ⟨hcard, hstep_back, hadd_del, hdel_add, halt_card, halt_swap⟩

end MultiStepPartition

/-! ### 3. Multi-gate acceptance probability and detailed balance (`circuits.tex:90-104`) -/

section MultiAccept

/-- Per-gate acceptance factor for a multi-gate move `(oE, oΔ)` at gate `g`. -/
@[expose] noncomputable def gateAcceptWeight {G : Type*} {F : G → Type*}
    [∀ g, DecidableEq (F g)] (p : G → ℝ) (q : (g : G) → F g → ℝ) (g : G) :
    Option (F g) → Option (F g) → ℝ
  | _, none => 1
  | none, some f => (p g / (1 - p g)) * q g f
  | some h, some f => if f = h then 1 else q g f

/-- Multi-gate Metropolis acceptance parameter `p = p₁ * 1 * p₃` (`circuits.tex:90-95`). -/
@[expose] noncomputable def multiCircuitAccept {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E Δ : CircuitEvent G F) : ℝ :=
  (∏ e ∈ multiAddPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2) *
    1 *
    (∏ e ∈ multiAltPairs E Δ, q e.1 e.2)

/-- Product factorization of `multiCircuitAccept` over gates via `gateAcceptWeight`. -/
theorem multiCircuitAccept_eq_prod_gateAcceptWeight {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E Δ : CircuitEvent G F) :
    multiCircuitAccept p q E Δ =
      ∏ g : G, gateAcceptWeight p q g (circuitEventToOption E g) (circuitEventToOption Δ g) := by
  rw [← Finset.prod_mul_prod_compl Δ.activeGates
    (fun g ↦ gateAcceptWeight p q g (circuitEventToOption E g) (circuitEventToOption Δ g))]
  have hcompl :
      ∏ g ∈ Δ.activeGatesᶜ,
        gateAcceptWeight p q g (circuitEventToOption E g) (circuitEventToOption Δ g) = 1 :=
    Finset.prod_eq_one fun g hg ↦ by
      rw [(circuitEventToOption_eq_none_iff Δ g).mpr (Finset.mem_compl.mp hg)]
      rfl
  have hact :
      ∏ g ∈ Δ.activeGates,
          gateAcceptWeight p q g (circuitEventToOption E g) (circuitEventToOption Δ g) =
        ∏ e ∈ Δ.pairs, gateAcceptWeight p q e.1 (circuitEventToOption E e.1) (some e.2) := by
    refine (Finset.prod_bij (fun e _ ↦ e.1) (fun e he ↦ mem_activeGates.mpr ⟨e.2, he⟩)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun g hg ↦ let ⟨f, hf⟩ := mem_activeGates.mp hg; ⟨⟨g, f⟩, hf, rfl⟩)
      (fun e he ↦ by rw [(circuitEventToOption_eq_some_iff Δ e.1 e.2).mpr he])).symm
    cases e₁; cases e₂; dsimp at heq; subst heq
    exact congrArg (Sigma.mk _) (Δ.unique_fault _ _ _ he₁ he₂)
  have hunion : Δ.pairs = (multiAddPairs E Δ ∪ multiDelPairs E Δ) ∪ multiAltPairs E Δ := by
    ext e
    simp only [Finset.mem_union, mem_multiAddPairs, mem_multiDelPairs, mem_multiAltPairs]
    constructor
    · intro he
      by_cases hg : e.1 ∈ E.activeGates
      · by_cases hm : e ∈ E.pairs
        · exact Or.inl (Or.inr ⟨he, hm⟩)
        · exact Or.inr ⟨he, hg, hm⟩
      · exact Or.inl (Or.inl ⟨he, hg⟩)
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hdisj12 : Disjoint (multiAddPairs E Δ) (multiDelPairs E Δ) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      ((mem_multiAddPairs E Δ e).mp h1).2
        (mem_activeGates.mpr ⟨e.2, ((mem_multiDelPairs E Δ e).mp h2).2⟩)
  have hdisj123 : Disjoint (multiAddPairs E Δ ∪ multiDelPairs E Δ) (multiAltPairs E Δ) :=
    Finset.disjoint_left.mpr fun e h12 h3 ↦ by
      obtain ⟨_, hg, hm⟩ := (mem_multiAltPairs E Δ e).mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact ((mem_multiAddPairs E Δ e).mp h1).2 hg
      · exact hm ((mem_multiDelPairs E Δ e).mp h2).2
  rw [hcompl, mul_one, hact, hunion, Finset.prod_union hdisj123, Finset.prod_union hdisj12]
  have hp1 :
      ∏ e ∈ multiAddPairs E Δ,
          gateAcceptWeight p q e.1 (circuitEventToOption E e.1) (some e.2) =
        ∏ e ∈ multiAddPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2 :=
    Finset.prod_congr rfl fun e he ↦ by
      rw [(circuitEventToOption_eq_none_iff E e.1).mpr ((mem_multiAddPairs E Δ e).mp he).2]
      rfl
  have hp2 :
      ∏ e ∈ multiDelPairs E Δ,
          gateAcceptWeight p q e.1 (circuitEventToOption E e.1) (some e.2) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      rw [(circuitEventToOption_eq_some_iff E e.1 e.2).mpr ((mem_multiDelPairs E Δ e).mp he).2]
      simp [gateAcceptWeight]
  have hp3 :
      ∏ e ∈ multiAltPairs E Δ,
          gateAcceptWeight p q e.1 (circuitEventToOption E e.1) (some e.2) =
        ∏ e ∈ multiAltPairs E Δ, q e.1 e.2 :=
    Finset.prod_congr rfl fun e he ↦ by
      obtain ⟨_, hg, hm⟩ := (mem_multiAltPairs E Δ e).mp he
      obtain ⟨h, hh⟩ := mem_activeGates.mp hg
      have hne : e.2 ≠ h := fun heq ↦ hm (by cases e; dsimp at heq; subst heq; exact hh)
      rw [(circuitEventToOption_eq_some_iff E e.1 h).mpr hh]
      simp [gateAcceptWeight, hne]
  rw [hp1, hp2, hp3, multiCircuitAccept]

/-- Nonnegativity of `multiCircuitAccept` under `0 ≤ p g < 1` and `0 ≤ q g f`. -/
theorem multiCircuitAccept_nonneg {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 ≤ q g f)
    (E Δ : CircuitEvent G F) :
    0 ≤ multiCircuitAccept p q E Δ :=
  mul_nonneg
    (mul_nonneg
      (Finset.prod_nonneg fun e _ ↦
        mul_nonneg (div_nonneg (hp0 e.1) (sub_nonneg.mpr (hp1 e.1).le)) (hq0 e.1 e.2))
      zero_le_one)
    (Finset.prod_nonneg fun e _ ↦ hq0 e.1 e.2)

/-- Upper bound `multiCircuitAccept p q E Δ ≤ 1` when `0 ≤ p g < 1`, `0 ≤ q g f ≤ 1`, and
`(p g / (1 - p g)) * q g f ≤ 1`. -/
theorem multiCircuitAccept_le_one {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (E Δ : CircuitEvent G F) :
    multiCircuitAccept p q E Δ ≤ 1 := by
  have hp1_0 : 0 ≤ ∏ e ∈ multiAddPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2 :=
    Finset.prod_nonneg fun e _ ↦
      mul_nonneg (div_nonneg (hp0 e.1) (sub_nonneg.mpr (hp1 e.1).le)) (hq0 e.1 e.2)
  have hp1_1 : ∏ e ∈ multiAddPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2 ≤ 1 :=
    Finset.prod_le_one₀
      (fun e _ ↦
        mul_nonneg (div_nonneg (hp0 e.1) (sub_nonneg.mpr (hp1 e.1).le)) (hq0 e.1 e.2))
      fun e _ ↦ hcase1 e.1 e.2
  have hp3_0 : 0 ≤ ∏ e ∈ multiAltPairs E Δ, q e.1 e.2 :=
    Finset.prod_nonneg fun e _ ↦ hq0 e.1 e.2
  have hp3_1 : ∏ e ∈ multiAltPairs E Δ, q e.1 e.2 ≤ 1 :=
    Finset.prod_le_one₀ (fun e _ ↦ hq0 e.1 e.2) fun e _ ↦ hq1 e.1 e.2
  dsimp only [multiCircuitAccept]
  rw [mul_one]
  exact (mul_le_mul hp1_1 hp3_1 hp3_0 zero_le_one).trans_eq (one_mul 1)

/-- Strict positivity of `multiCircuitAccept` under `0 < p g < 1` and `0 < q g f`. -/
theorem multiCircuitAccept_pos {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    (E Δ : CircuitEvent G F) :
    0 < multiCircuitAccept p q E Δ :=
  mul_pos
    (mul_pos
      (Finset.prod_pos fun e _ ↦
        mul_pos (div_pos (hp0 e.1) (sub_pos.mpr (hp1 e.1))) (hq0 e.1 e.2))
      zero_lt_one)
    (Finset.prod_pos fun e _ ↦ hq0 e.1 e.2)

private lemma multiCircuitAccept_reverse_bal {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (hp1 : ∀ g, p g < 1) (E Δ : CircuitEvent G F) :
    circuitProb p q E * multiCircuitAccept p q E Δ =
      circuitProb p q (multiCircuitStep E Δ) *
        multiCircuitAccept p q (multiCircuitStep E Δ) (multiReverseDelta E Δ) := by
  rw [circuitProb_eq_prod_option, circuitProb_eq_prod_option,
    multiCircuitAccept_eq_prod_gateAcceptWeight, multiCircuitAccept_eq_prod_gateAcceptWeight,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  rw [circuitEventToOption_multiCircuitStep, circuitEventToOption_multiReverseDelta]
  have h1pg : 1 - p g ≠ 0 := (sub_pos.mpr (hp1 g)).ne'
  cases circuitEventToOption Δ g with
  | none => rfl
  | some f =>
    cases circuitEventToOption E g with
    | none =>
      simp only [gateOptionWeight_none, gateOptionWeight_some, gateAcceptWeight, reduceCtorEq,
        eq_self, ↓reduceIte]
      field_simp [h1pg]
    | some h =>
      by_cases hfh : f = h
      · subst hfh
        simp only [gateOptionWeight_some, gateOptionWeight_none, gateAcceptWeight, eq_self,
          ↓reduceIte]
        field_simp [h1pg]
      · simp only [gateOptionWeight_some, gateAcceptWeight, Option.some.injEq, hfh,
          Ne.symm hfh, ↓reduceIte]
        ring

/-- **Multi-gate detailed balance probability ratio (`circuits.tex:101-104`)**:
under independent gate failure probabilities `0 < p g < 1` and conditional fault probabilities
`0 < q g f`,
`\Pr(E') / \Pr(E) = (p₁(E, Δ) / p₁(E', Δ')) * (p₃(E, Δ) / p₃(E', Δ')) = p(E, Δ) / p(E', Δ')`.
-/
theorem circuitProb_multiCircuitStep_ratio {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    (E Δ : CircuitEvent G F) :
    let E' := multiCircuitStep E Δ
    let Δ' := multiReverseDelta E Δ
    circuitProb p q E' / circuitProb p q E =
      ((∏ e ∈ multiAddPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2) /
        (∏ e ∈ multiDelPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2)) *
        ((∏ e ∈ multiAltPairs E Δ, q e.1 e.2) /
          (∏ e ∈ multiAltPairs E' Δ', q e.1 e.2)) ∧
      circuitProb p q E' / circuitProb p q E =
        multiCircuitAccept p q E Δ / multiCircuitAccept p q E' Δ' := by
  intro E' Δ'
  have hprobE : circuitProb p q E ≠ 0 := (circuitProb_pos hp0 hp1 hq0 E).ne'
  have haccE' : multiCircuitAccept p q E' Δ' ≠ 0 :=
    (multiCircuitAccept_pos hp0 hp1 hq0 E' Δ').ne'
  have hratio : circuitProb p q E' / circuitProb p q E =
      multiCircuitAccept p q E Δ / multiCircuitAccept p q E' Δ' := by
    rw [div_eq_div_iff hprobE haccE', mul_comm (multiCircuitAccept p q E Δ) _,
      ← multiCircuitAccept_reverse_bal p q hp1 E Δ]
  refine ⟨?_, hratio⟩
  rw [hratio]
  have hadd_del : multiAddPairs E' Δ' = multiDelPairs E Δ :=
    (multiCircuitStep_reverse E Δ).2.2.1
  change ((∏ e ∈ multiAddPairs E Δ, (p e.1 / (1 - p e.1)) * q e.1 e.2) * 1 *
      (∏ e ∈ multiAltPairs E Δ, q e.1 e.2)) /
    ((∏ e ∈ multiAddPairs E' Δ', (p e.1 / (1 - p e.1)) * q e.1 e.2) * 1 *
      (∏ e ∈ multiAltPairs E' Δ', q e.1 e.2)) = _
  rw [hadd_del]
  ring

end MultiAccept

/-! ### 4. Multi-gate transition matrix, detailed balance, and TV mixing (`circuits.tex:86-104`) -/

section MultiCircuitMatrix

/-- Multi-gate post-selection Metropolis transition matrix on `↥ℱ` with step cardinality bound
`k` (`circuits.tex:86-96`). -/
noncomputable def multiCircuitMatrix {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (k : ℕ)
    (ℱ : Finset (CircuitEvent G F)) : Matrix ℱ ℱ ℝ :=
  fun E E' ↦
    if E = E' then
      1 - ((multiStepCandidates G F k).card : ℝ)⁻¹ *
        ∑ Δ ∈ multiStepCandidates G F k,
          if multiCircuitStep E.1 Δ ∈ ℱ then multiCircuitAccept p q E.1 Δ else 0
    else if hex : ∃ Δ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ = E'.1 then
      ((multiStepCandidates G F k).card : ℝ)⁻¹ *
        multiCircuitAccept p q E.1 (Classical.choose hex)
    else 0

/-- Diagonal holding probability of `multiCircuitMatrix`. -/
theorem multiCircuitMatrix_apply_self {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (k : ℕ)
    (ℱ : Finset (CircuitEvent G F)) (E : ℱ) :
    multiCircuitMatrix p q k ℱ E E =
      1 - ((multiStepCandidates G F k).card : ℝ)⁻¹ *
        ∑ Δ ∈ multiStepCandidates G F k,
          if multiCircuitStep E.1 Δ ∈ ℱ then multiCircuitAccept p q E.1 Δ else 0 := by
  simp [multiCircuitMatrix]

/-- Off-diagonal entry of `multiCircuitMatrix` along a candidate move
`Δ ∈ multiStepCandidates G F k`. -/
theorem multiCircuitMatrix_apply_step {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} {ℱ : Finset (CircuitEvent G F)}
    {E E' : ℱ} {Δ : CircuitEvent G F}
    (hΔ : Δ ∈ multiStepCandidates G F k) (hstep : multiCircuitStep E.1 Δ = E'.1) :
    multiCircuitMatrix p q k ℱ E E' =
      ((multiStepCandidates G F k).card : ℝ)⁻¹ * multiCircuitAccept p q E.1 Δ := by
  have hΔne : Δ.pairs.Nonempty := Finset.card_pos.mp ((mem_multiStepCandidates_iff k Δ).mp hΔ).1
  have hne : E ≠ E' := fun h ↦ multiCircuitStep_ne_self E.1 Δ hΔne (by simpa [h] using hstep)
  have hex : ∃ Δ₀ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ₀ = E'.1 := ⟨Δ, hΔ, hstep⟩
  simp only [multiCircuitMatrix, hne, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 2
  exact multiCircuitStep_injective E.1 ((Classical.choose_spec hex).2.trans hstep.symm)

/-- Off-diagonal entry of `multiCircuitMatrix` vanishes when no candidate move in
`multiStepCandidates G F k` connects `E` to `E'`. -/
theorem multiCircuitMatrix_apply_of_no_step {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} {ℱ : Finset (CircuitEvent G F)}
    {E E' : ℱ} (hne : E ≠ E')
    (hno : ¬ ∃ Δ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ = E'.1) :
    multiCircuitMatrix p q k ℱ E E' = 0 := by
  simp only [multiCircuitMatrix, hne, ↓reduceIte]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hno

/-- Row-stochasticity of `multiCircuitMatrix` for `1 ≤ k` under `0 ≤ p g < 1`, `0 ≤ q g f ≤ 1`,
and `(p g / (1 - p g)) * q g f ≤ 1`. -/
theorem isStochasticMatrix_multiCircuitMatrix {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    IsStochasticMatrix (multiCircuitMatrix p q k ℱ) := by
  have hSpos : (0 : ℝ) < (multiStepCandidates G F k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (multiStepCandidates_nonempty hk))
  have hsum_off (E : ℱ) :
      ∑ E' ∈ Finset.univ.erase E, multiCircuitMatrix p q k ℱ E E' =
        ((multiStepCandidates G F k).card : ℝ)⁻¹ *
          ∑ Δ ∈ multiStepCandidates G F k,
            if multiCircuitStep E.1 Δ ∈ ℱ then multiCircuitAccept p q E.1 Δ else 0 := by
    have hLHS : ∑ E' ∈ Finset.univ.erase E, multiCircuitMatrix p q k ℱ E E' =
        ∑ E' ∈ Finset.univ.filter
            (fun E' : ℱ ↦ ∃ Δ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ = E'.1),
          multiCircuitMatrix p q k ℱ E E' := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase E)
          (fun E' : ℱ ↦ ∃ Δ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ = E'.1),
        Finset.sum_eq_zero (fun E' hE' ↦ multiCircuitMatrix_apply_of_no_step
          (Finset.ne_of_mem_erase (Finset.mem_filter.mp hE').1).symm
          (Finset.mem_filter.mp hE').2), add_zero]
      refine Finset.sum_congr (Finset.ext fun E' ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨And.right, fun ⟨Δ, hΔ, he⟩ ↦
        ⟨fun hEq ↦ multiCircuitStep_ne_self E.1 Δ
          (Finset.card_pos.mp ((mem_multiStepCandidates_iff k Δ).mp hΔ).1)
          (by simpa [hEq] using he), ⟨Δ, hΔ, he⟩⟩⟩
    rw [hLHS, Finset.mul_sum]
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun Δ hΔ ↦ (⟨multiCircuitStep E.1 Δ, (Finset.mem_filter.mp hΔ).2⟩ : ℱ))
      (fun Δ hΔ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨Δ, (Finset.mem_filter.mp hΔ).1, rfl⟩⟩)
      (fun Δ₁ _ Δ₂ _ h ↦ multiCircuitStep_injective E.1 (congrArg Subtype.val h))
      (fun E' hE' ↦ let ⟨Δ, hΔ, he⟩ := (Finset.mem_filter.mp hE').2
        ⟨Δ, Finset.mem_filter.mpr ⟨hΔ, he ▸ E'.2⟩, Subtype.ext he⟩)
      (fun Δ hΔ ↦ (multiCircuitMatrix_apply_step (Finset.mem_filter.mp hΔ).1 rfl).symm)
  refine ⟨fun E E' ↦ ?_, fun E ↦ ?_⟩
  · by_cases hEq : E = E'
    · subst hEq
      rw [multiCircuitMatrix_apply_self]
      have hle : ∑ Δ ∈ multiStepCandidates G F k,
          (if multiCircuitStep E.1 Δ ∈ ℱ then multiCircuitAccept p q E.1 Δ else 0) ≤
          ((multiStepCandidates G F k).card : ℝ) := by
        calc
          _ ≤ ∑ _Δ ∈ multiStepCandidates G F k, (1 : ℝ) := Finset.sum_le_sum fun Δ _ ↦ by
            split_ifs
            · exact multiCircuitAccept_le_one hp0 hp1 hq0 hq1 hcase1 E.1 Δ
            · exact zero_le_one
          _ = ((multiStepCandidates G F k).card : ℝ) := by simp
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hSpos.le)
      rw [inv_mul_cancel₀ hSpos.ne'] at hmul
      linarith
    · by_cases hex : ∃ Δ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ = E'.1
      · obtain ⟨Δ, hΔ, hstep⟩ := hex
        rw [multiCircuitMatrix_apply_step hΔ hstep]
        exact mul_nonneg (inv_nonneg.mpr hSpos.le) (multiCircuitAccept_nonneg hp0 hp1 hq0 E.1 Δ)
      · rw [multiCircuitMatrix_apply_of_no_step hEq hex]
  · rw [← Finset.add_sum_erase Finset.univ (multiCircuitMatrix p q k ℱ E) (Finset.mem_univ E),
      multiCircuitMatrix_apply_self, hsum_off]
    ring

/-- Detailed balance (`IsReversibleMeasure`) for `multiCircuitMatrix p q k ℱ` with respect to
`condSubDist ℱ (circuitProb p q)` (`circuits.tex:99-104`). -/
theorem isReversibleMeasure_multiCircuitMatrix {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (k : ℕ)
    (ℱ : Finset (CircuitEvent G F)) (hp1 : ∀ g, p g < 1) :
    IsReversibleMeasure (multiCircuitMatrix p q k ℱ) (condSubDist ℱ (circuitProb p q)) := by
  intro E E'
  by_cases hEq : E = E'
  · subst hEq; rfl
  · by_cases hex : ∃ Δ ∈ multiStepCandidates G F k, multiCircuitStep E.1 Δ = E'.1
    · obtain ⟨Δ, hΔ, hstep⟩ := hex
      obtain ⟨hcard, hrev, _, _, _, _⟩ := multiCircuitStep_reverse E.1 Δ
      have hΔ' : multiReverseDelta E.1 Δ ∈ multiStepCandidates G F k := by
        rw [mem_multiStepCandidates_iff, hcard]
        exact (mem_multiStepCandidates_iff k Δ).mp hΔ
      have hbal := multiCircuitAccept_reverse_bal p q hp1 E.1 Δ
      rw [hstep] at hrev hbal
      rw [multiCircuitMatrix_apply_step hΔ hstep, multiCircuitMatrix_apply_step hΔ' hrev]
      simp only [condSubDist_apply]
      have h1 : (circuitProb p q E.1 / ∑ E'' ∈ ℱ, circuitProb p q E'') *
          (((multiStepCandidates G F k).card : ℝ)⁻¹ * multiCircuitAccept p q E.1 Δ) =
          ((multiStepCandidates G F k).card : ℝ)⁻¹ *
            (circuitProb p q E.1 * multiCircuitAccept p q E.1 Δ) /
              ∑ E'' ∈ ℱ, circuitProb p q E'' := by ring
      rw [h1, hbal]
      ring
    · have hex' : ¬ ∃ Δ' ∈ multiStepCandidates G F k, multiCircuitStep E'.1 Δ' = E.1 := by
        rintro ⟨Δ', hΔ', hstep'⟩
        obtain ⟨hcard', hrev', _, _, _, _⟩ := multiCircuitStep_reverse E'.1 Δ'
        have hΔ : multiReverseDelta E'.1 Δ' ∈ multiStepCandidates G F k := by
          rw [mem_multiStepCandidates_iff, hcard']
          exact (mem_multiStepCandidates_iff k Δ').mp hΔ'
        exact hex ⟨multiReverseDelta E'.1 Δ', hΔ, hstep' ▸ hrev'⟩
      rw [multiCircuitMatrix_apply_of_no_step hEq hex,
        multiCircuitMatrix_apply_of_no_step (Ne.symm hEq) hex']
      ring

/-- Explicit detailed-balance transition ratio (`circuits.tex:101-104`):
`\Pr(E') / \Pr(E) = P(E, E') / P(E', E)` for any candidate transition
`multiCircuitStep E.1 Δ = E'.1` in `ℱ`. -/
theorem multiCircuitMatrix_detailedBalance_ratio {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    {E E' : ℱ} {Δ : CircuitEvent G F}
    (hΔ : Δ ∈ multiStepCandidates G F k) (hstep : multiCircuitStep E.1 Δ = E'.1) :
    circuitProb p q E'.1 / circuitProb p q E.1 =
      multiCircuitMatrix p q k ℱ E E' / multiCircuitMatrix p q k ℱ E' E := by
  obtain ⟨hcard, hrev, _, _, _, _⟩ := multiCircuitStep_reverse E.1 Δ
  have hΔ' : multiReverseDelta E.1 Δ ∈ multiStepCandidates G F k := by
    rw [mem_multiStepCandidates_iff, hcard]
    exact (mem_multiStepCandidates_iff k Δ).mp hΔ
  have hbal := multiCircuitAccept_reverse_bal p q hp1 E.1 Δ
  rw [hstep] at hrev hbal
  rw [multiCircuitMatrix_apply_step hΔ hstep, multiCircuitMatrix_apply_step hΔ' hrev]
  have hSpos : (0 : ℝ) < (multiStepCandidates G F k).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨Δ, hΔ⟩)
  have hprob_pos : 0 < circuitProb p q E.1 := circuitProb_pos hp0 hp1 hq0 E.1
  have hacc_pos : 0 < multiCircuitAccept p q E'.1 (multiReverseDelta E.1 Δ) :=
    multiCircuitAccept_pos hp0 hp1 hq0 E'.1 (multiReverseDelta E.1 Δ)
  have hden_ne : ((multiStepCandidates G F k).card : ℝ)⁻¹ *
      multiCircuitAccept p q E'.1 (multiReverseDelta E.1 Δ) ≠ 0 :=
    (mul_pos (inv_pos.mpr hSpos) hacc_pos).ne'
  rw [div_eq_div_iff hprob_pos.ne' hden_ne, mul_left_comm, ← hbal]
  ring

/-- Stationarity of `condSubDist ℱ (circuitProb p q)` for `multiCircuitMatrix p q k ℱ`. -/
theorem isStationaryMeasure_multiCircuitMatrix {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    IsStationaryMeasure (multiCircuitMatrix p q k ℱ) (condSubDist ℱ (circuitProb p q)) :=
  (isReversibleMeasure_multiCircuitMatrix p q k ℱ hp1).isStationaryMeasure
    (isStochasticMatrix_multiCircuitMatrix hk ℱ hp0 hp1 hq0 hq1 hcase1)

/-- Kernel reversibility and invariance for `multiCircuitMatrix p q k ℱ`
(`circuits.tex:83-104`). -/
theorem isReversible_multiCircuitKernel {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (CircuitEvent G F)) (hℱ : ℱ.Nonempty)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    let hS := isStochasticMatrix_multiCircuitMatrix hk ℱ (fun g ↦ (hp0 g).le) hp1
      (fun g f ↦ (hq0 g f).le) hq1 hcase1
    let hπ : ∀ E ∈ ℱ, 0 < circuitProb p q E :=
      fun E _ ↦ circuitProb_pos hp0 hp1 hq0 E
    let hsum : 0 < ∑ E ∈ ℱ, circuitProb p q E := Finset.sum_pos (fun E hE ↦ hπ E hE) hℱ
    let μ := (isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum).toPMF.toMeasure
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ ∧
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).Invariant μ := by
  intro hS hπ hsum μ
  have hrev :
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ := by
    rw [Matrix.rowStochastic.isReversible_toKernel_iff_isSymm_diagonal_mul,
      ← isReversibleMeasure_iff_isSymm_diagonal_mul]
    intro E E'
    have hprob := isProbDist_condSubDist (fun X hX ↦ (hπ X hX).le) hsum
    have hval (X : ℱ) : ((μ {X}).toNNReal : ℝ) = condSubDist ℱ (circuitProb p q) X := by
      simp only [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply]
      rw [show (ENNReal.ofReal (condSubDist ℱ (circuitProb p q) X)).toNNReal =
          Real.toNNReal (condSubDist ℱ (circuitProb p q) X) from rfl,
        Real.coe_toNNReal _ (hprob.nonneg X)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply, hval]
    exact isReversibleMeasure_multiCircuitMatrix p q k ℱ hp1 E E'
  exact ⟨hrev, hrev.invariant⟩

/-- **Aperiodicity via positive self-loop holding probability**: if `multiCircuitMatrix p q k ℱ`
is irreducible and at least one state `E₀ : ℱ` has positive holding probability
`0 < multiCircuitMatrix p q k ℱ E₀ E₀`, then the chain is aperiodic and primitive. -/
theorem isAperiodic_multiCircuitMatrix_of_pos_self {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hirr : (multiCircuitMatrix p q k ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < multiCircuitMatrix p q k ℱ E₀ E₀) :
    (multiCircuitMatrix p q k ℱ).IsAperiodic ∧ (multiCircuitMatrix p q k ℱ).IsPrimitive := by
  let P := multiCircuitMatrix p q k ℱ
  have hS := isStochasticMatrix_multiCircuitMatrix hk ℱ hp0 hp1 hq0 hq1 hcase1
  have hdiag : ∀ m : ℕ, 0 < (P ^ m) E₀ E₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow m).nonneg E₀ D) (hS.nonneg D E₀))
        ⟨E₀, Finset.mem_univ E₀, mul_pos ih hself⟩
  have hap : P.IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro E
    obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E E₀
    obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E₀ E
    refine ⟨m + n, fun t ht ↦ ?_⟩
    rw [show t = m + (t - m - n + n) by omega, pow_add, Matrix.mul_apply]
    refine Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow m).nonneg E D) ((hS.pow (t - m - n + n)).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos hm ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow (t - m - n)).nonneg E₀ D) ((hS.pow n).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos (hdiag (t - m - n)) hn⟩
  exact ⟨hap, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hirr, hap⟩⟩

/-- **Convergence of `multiCircuitMatrix` in total variation**: if `multiCircuitMatrix p q k ℱ`
is irreducible and some state `E₀ : ℱ` has positive holding probability, then
`multiCircuitMatrix p q k ℱ` converges in total variation distance to
`condSubDist ℱ (circuitProb p q)`. -/
theorem tendsto_maxTvDist_multiCircuitMatrix_of_pos_self {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hirr : (multiCircuitMatrix p q k ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < multiCircuitMatrix p q k ℱ E₀ E₀) :
    Tendsto ((multiCircuitMatrix p q k ℱ).maxTvDist (condSubDist ℱ (circuitProb p q)))
      atTop (𝓝 0) := by
  have hS := isStochasticMatrix_multiCircuitMatrix hk ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  have hprim := (isAperiodic_multiCircuitMatrix_of_pos_self hk ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1 hirr E₀ hself).2
  have hstat := isStationaryMeasure_multiCircuitMatrix hk ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  have hsum : 0 < ∑ E ∈ ℱ, circuitProb p q E :=
    Finset.sum_pos (fun E _ ↦ circuitProb_pos hp0 hp1 hq0 E) ⟨E₀.1, E₀.2⟩
  have hprob := isProbDist_condSubDist (fun E _ ↦ (circuitProb_pos hp0 hp1 hq0 E).le) hsum
  exact hprim.tendsto_maxTvDist hS hstat hprob

end MultiCircuitMatrix

/-! ### 5. Post-selection island vs. multi-step mixing witness (`circuits.tex:84-104`) -/

section PostSelectionWitness

/-- **Post-selection island and multi-step mixing witness (`circuits.tex:84-104`)**:
on `G = Fin 2`, `F _ = Unit`, for any `0 < p ≤ 1 / 2` (`pVec _ = p`, `q _ _ = 1`) and the
non-monotone post-selected failing set `ℱ = {emptyCircuitEvent, fullEvent}`:
1. the single-gate chain `circuitMatrix pVec q ℱ` equals `1` (trapped in islands) and is not
   irreducible;
2. the `k = 2` multi-gate chain `multiCircuitMatrix pVec q 2 ℱ` is row-stochastic, reversible
   with respect to `condSubDist ℱ (circuitProb pVec q)`, irreducible, aperiodic, primitive, and
   converges in total variation distance to `condSubDist ℱ (circuitProb pVec q)`. -/
theorem postSelection_island_and_multiStep_mixing {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    let G := Fin 2
    let F : G → Type := fun _ ↦ Unit
    let pVec : G → ℝ := fun _ ↦ p
    let q : (g : G) → F g → ℝ := fun _ _ ↦ 1
    let fullEvent : CircuitEvent G F := optionToCircuitEvent (fun _ ↦ some ())
    let ℱ : Finset (CircuitEvent G F) := {emptyCircuitEvent, fullEvent}
    let P1 := circuitMatrix pVec q ℱ
    let P2 := multiCircuitMatrix pVec q 2 ℱ
    P1 = 1 ∧
      ¬ P1.IsIrreducible ∧
      IsStochasticMatrix P2 ∧
      IsReversibleMeasure P2 (condSubDist ℱ (circuitProb pVec q)) ∧
      P2.IsIrreducible ∧
      P2.IsAperiodic ∧
      P2.IsPrimitive ∧
      Tendsto (P2.maxTvDist (condSubDist ℱ (circuitProb pVec q))) atTop (𝓝 0) := by
  intro G F pVec q fullEvent ℱ P1 P2
  have hp1 : ∀ g : G, pVec g < 1 := fun _ ↦ by dsimp [pVec]; linarith
  have hq0 : ∀ g (f : F g), 0 < q g f := fun _ _ ↦ zero_lt_one
  have hq1 : ∀ g (f : F g), q g f ≤ 1 := fun _ _ ↦ le_rfl
  have hcase1 : ∀ g (f : F g), pVec g / (1 - pVec g) * q g f ≤ 1 := fun _ _ ↦ by
    dsimp [pVec, q]; rw [mul_one, div_le_one (by linarith)]; linarith
  have hfull_univ : fullEvent.pairs = Finset.univ := by
    ext ⟨g, u⟩; cases u; simp [fullEvent]
  have hfull_card : fullEvent.pairs.card = 2 := by
    rw [hfull_univ, Finset.card_univ, Fintype.card_sigma]
    simp [G, F]
  have hempty_card : (emptyCircuitEvent : CircuitEvent G F).pairs.card = 0 := by simp
  have hmem_ℱ_card : ∀ X ∈ ℱ, X.pairs.card = 0 ∨ X.pairs.card = 2 := by
    intro X hX
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Or.inl hempty_card
    · exact Or.inr hfull_card
  let E₀ : ℱ := ⟨emptyCircuitEvent, Finset.mem_insert_self _ _⟩
  let E₁ : ℱ := ⟨fullEvent, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hE01 : E₀ ≠ E₁ := fun h ↦ by
    have hc := congrArg (fun X : ℱ ↦ X.1.pairs.card) h
    dsimp [E₀, E₁] at hc
    omega
  have hstep1_not : ∀ (E : ℱ) (e : Σ g : G, F g), circuitStep E.1 e ∉ ℱ := by
    rintro E ⟨g, f⟩ hmem
    rcases hmem_ℱ_card _ hmem with h0 | h2
    · have hE := E.2
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with hEq | hEq <;> rw [hEq] at h0
      · have hg : g ∉ (emptyCircuitEvent : CircuitEvent G F).activeGates := by
          simp [CircuitEvent.activeGates_def]
        rw [circuitStep_case1 hg, emptyCircuitEvent_pairs] at h0
        simp at h0
      · have he_mem : (⟨g, f⟩ : Σ x, F x) ∈ fullEvent.pairs := by
          rw [hfull_univ]; exact Finset.mem_univ _
        rw [card_circuitStep_case2_1 he_mem, hfull_card] at h0
        omega
    · have hE := E.2
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with hEq | hEq <;> rw [hEq] at h2
      · have hg : g ∉ (emptyCircuitEvent : CircuitEvent G F).activeGates := by
          simp [CircuitEvent.activeGates_def]
        rw [circuitStep_case1 hg, emptyCircuitEvent_pairs] at h2
        simp at h2
      · have he_mem : (⟨g, f⟩ : Σ x, F x) ∈ fullEvent.pairs := by
          rw [hfull_univ]; exact Finset.mem_univ _
        rw [card_circuitStep_case2_1 he_mem, hfull_card] at h2
        omega
  have hP1_one : P1 = 1 := by
    ext A B
    by_cases hAB : A = B
    · subst hAB
      rw [Matrix.one_apply_eq]
      dsimp only [P1]
      rw [circuitMatrix_apply_self,
        Finset.sum_eq_zero fun e _ ↦ by simp [hstep1_not A e], mul_zero, sub_zero]
    · rw [Matrix.one_apply_ne hAB]
      refine circuitMatrix_apply_of_no_step hAB fun ⟨e, he⟩ ↦ ?_
      have hB := B.2
      rw [← he] at hB
      exact hstep1_not A e hB
  have hS1 : IsStochasticMatrix P1 :=
    isStochasticMatrix_circuitMatrix ℱ (fun _ ↦ hp0.le) hp1 (fun _ _ ↦ zero_le_one) hq1 hcase1
  have hnot_irr1 : ¬ P1.IsIrreducible := by
    intro hirr
    obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS1.nonneg).mp hirr E₀ E₁
    rw [hP1_one, one_pow, Matrix.one_apply_ne hE01] at hk
    exact lt_irrefl 0 hk
  have hS2 : IsStochasticMatrix P2 :=
    isStochasticMatrix_multiCircuitMatrix (by norm_num : 1 ≤ 2) ℱ
      (fun _ ↦ hp0.le) hp1 (fun _ _ ↦ zero_le_one) hq1 hcase1
  have hrev2 : IsReversibleMeasure P2 (condSubDist ℱ (circuitProb pVec q)) :=
    isReversibleMeasure_multiCircuitMatrix pVec q 2 ℱ hp1
  have hfull_cand : fullEvent ∈ multiStepCandidates G F 2 :=
    (mem_multiStepCandidates_iff 2 fullEvent).mpr (by rw [hfull_card]; decide)
  have hstep_01 : multiCircuitStep E₀.1 fullEvent = E₁.1 := by
    ext e
    simp [E₀, E₁, multiCircuitStep]
  have hstep_10 : multiCircuitStep E₁.1 fullEvent = E₀.1 := by
    ext e
    simp only [E₀, E₁, multiCircuitStep, emptyCircuitEvent_pairs, Finset.notMem_empty,
      iff_false]
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨he, hg⟩ := Finset.mem_filter.mp h1
      exact hg (mem_activeGates.mpr ⟨e.2, he⟩)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h2).1
  have hpos_01 : 0 < P2 E₀ E₁ := by
    dsimp only [P2]
    rw [multiCircuitMatrix_apply_step hfull_cand hstep_01]
    have hSpos : (0 : ℝ) < (multiStepCandidates G F 2).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fullEvent, hfull_cand⟩)
    exact mul_pos (inv_pos.mpr hSpos)
      (multiCircuitAccept_pos (fun _ ↦ hp0) hp1 hq0 E₀.1 fullEvent)
  have hpos_10 : 0 < P2 E₁ E₀ := by
    dsimp only [P2]
    rw [multiCircuitMatrix_apply_step hfull_cand hstep_10]
    have hSpos : (0 : ℝ) < (multiStepCandidates G F 2).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fullEvent, hfull_cand⟩)
    exact mul_pos (inv_pos.mpr hSpos)
      (multiCircuitAccept_pos (fun _ ↦ hp0) hp1 hq0 E₁.1 fullEvent)
  have hself_0 : 0 < P2 E₀ E₀ := by
    let Δ₀ : CircuitEvent G F := singletonCircuitEvent ⟨0, ()⟩
    have hΔ₀_cand : Δ₀ ∈ multiStepCandidates G F 2 :=
      (mem_multiStepCandidates_iff 2 Δ₀).mpr ⟨by simp [Δ₀], by simp [Δ₀]⟩
    have hΔ₀_not : multiCircuitStep E₀.1 Δ₀ ∉ ℱ := by
      intro hmem
      have hcard1 : (multiCircuitStep E₀.1 Δ₀).pairs.card = 1 := by
        have hstep_eq : multiCircuitStep E₀.1 Δ₀ = Δ₀ := by
          ext e; simp [E₀, multiCircuitStep]
        rw [hstep_eq]
        simp [Δ₀]
      rcases hmem_ℱ_card _ hmem with h0 | h2 <;> omega
    dsimp only [P2]
    rw [multiCircuitMatrix_apply_self]
    have hSpos : (0 : ℝ) < (multiStepCandidates G F 2).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fullEvent, hfull_cand⟩)
    have hsum_lt : ∑ Δ ∈ multiStepCandidates G F 2,
        (if multiCircuitStep E₀.1 Δ ∈ ℱ then multiCircuitAccept pVec q E₀.1 Δ else 0) <
        ((multiStepCandidates G F 2).card : ℝ) := by
      rw [← Finset.add_sum_erase (multiStepCandidates G F 2)
          (fun Δ ↦ if multiCircuitStep E₀.1 Δ ∈ ℱ then multiCircuitAccept pVec q E₀.1 Δ else 0)
          hΔ₀_cand]
      have hzero : (if multiCircuitStep E₀.1 Δ₀ ∈ ℱ then
          multiCircuitAccept pVec q E₀.1 Δ₀ else 0) = 0 :=
        ite_eq_right_iff.mpr fun hm ↦ absurd hm hΔ₀_not
      rw [hzero, zero_add]
      have hle : ∑ Δ ∈ (multiStepCandidates G F 2).erase Δ₀,
          (if multiCircuitStep E₀.1 Δ ∈ ℱ then multiCircuitAccept pVec q E₀.1 Δ else 0) ≤
          (((multiStepCandidates G F 2).erase Δ₀).card : ℝ) := by
        calc
          _ ≤ ∑ _Δ ∈ (multiStepCandidates G F 2).erase Δ₀, (1 : ℝ) :=
            Finset.sum_le_sum fun Δ _ ↦ by
              split_ifs
              · exact multiCircuitAccept_le_one (fun _ ↦ hp0.le) hp1
                  (fun _ _ ↦ zero_le_one) hq1 hcase1 E₀.1 Δ
              · exact zero_le_one
          _ = (((multiStepCandidates G F 2).erase Δ₀).card : ℝ) := by simp
      have hcard_lt : (((multiStepCandidates G F 2).erase Δ₀).card : ℝ) <
          ((multiStepCandidates G F 2).card : ℝ) := by
        rw [Finset.card_erase_of_mem hΔ₀_cand]
        exact_mod_cast Nat.sub_lt (Finset.card_pos.mpr ⟨Δ₀, hΔ₀_cand⟩) zero_lt_one
      exact hle.trans_lt hcard_lt
    have hmul : ((multiStepCandidates G F 2).card : ℝ)⁻¹ *
        ∑ Δ ∈ multiStepCandidates G F 2,
          (if multiCircuitStep E₀.1 Δ ∈ ℱ then multiCircuitAccept pVec q E₀.1 Δ else 0) < 1 := by
      calc
        _ < ((multiStepCandidates G F 2).card : ℝ)⁻¹ * ((multiStepCandidates G F 2).card : ℝ) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSpos)
        _ = 1 := inv_mul_cancel₀ hSpos.ne'
    linarith
  have hirr2 : P2.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hS2.nonneg]
    intro A B
    have hcases : ∀ X : ℱ, X = E₀ ∨ X = E₁ := fun ⟨X, hX⟩ ↦ by
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases A with rfl | rfl <;> rcases hcases B with rfl | rfl
    · exact ⟨1, zero_lt_one, by simpa only [pow_one] using hself_0⟩
    · exact ⟨1, zero_lt_one, by simpa only [pow_one] using hpos_01⟩
    · exact ⟨1, zero_lt_one, by simpa only [pow_one] using hpos_10⟩
    · refine ⟨2, by decide, ?_⟩
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg (hS2.nonneg E₁ D) (hS2.nonneg D E₁))
        ⟨E₀, Finset.mem_univ E₀, mul_pos hpos_10 hpos_01⟩
  have hap2 := isAperiodic_multiCircuitMatrix_of_pos_self (by norm_num : 1 ≤ 2) ℱ
    (fun _ ↦ hp0.le) hp1 (fun _ _ ↦ zero_le_one) hq1 hcase1 hirr2 E₀ hself_0
  have htv2 := tendsto_maxTvDist_multiCircuitMatrix_of_pos_self (by norm_num : 1 ≤ 2) ℱ
    (fun _ ↦ hp0) hp1 hq0 hq1 hcase1 hirr2 E₀ hself_0
  exact ⟨hP1_one, hnot_irr1, hS2, hrev2, hirr2, hap2.1, hap2.2, htv2⟩

end PostSelectionWitness

attribute [nolint defsWithUnderscore]
  multiStepCandidates singletonCircuitEvent multiCircuitStep multiAddPairs multiDelPairs
  multiAltPairs multiReverseDelta gateAcceptWeight multiCircuitAccept multiCircuitMatrix

end Papers.arxiv_2509_13678
