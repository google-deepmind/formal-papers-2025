module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Deterministic Underlying States are incompatible with a Counterfactual account of
   Lüders' rule", arXiv:2502.00546 (v3), https://arxiv.org/abs/2502.00546, DOI:
   https://doi.org/10.1103/mrqr-sdyf. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2502_00546.BornAndLuders
public import Papers.arxiv_2502_00546.CompatibilityLemma
public import Papers.arxiv_2502_00546.SpectralTheory

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import Mathlib.Data.Finset.NoncommProd

/-!
# State-Updating Deterministic Underlying-State Models and Equivalence with Compatibility

This module formalizes the central impossibility and equivalence theorem of `arXiv:2502.00546v3`:
1. Pairwise compatibility `PairwiseCompatible` of an observable set `O : Set (H →ₗ[ℂ] H)`.
2. State-updating deterministic underlying-state representations
   `IsStateUpdatingHiddenVariableRep` and existential realizability
   `AdmitsStateUpdatingHiddenVariableRep`.
3. Multi-observable joint probability representation (`listSeqProbPure_eq_measureReal_iInter`)
   in any state-updating model and forward obstruction (`pairwiseCompatible_of_isStateUpdating`)
   via Bayes' rule and `lemma_compatibility`.
4. Explicit Kolmogorov projective extension on the canonical product space
   `CanonicalOnticSpace O` (`isStateUpdating_canonical`), yielding the equivalence
   `prop_impossibility : AdmitsStateUpdatingHiddenVariableRep O ↔ PairwiseCompatible O`.

## Main declarations

- `Papers.arxiv_2502_00546.PairwiseCompatible`: pairwise commutativity of an observable set `O`.
- `Papers.arxiv_2502_00546.IsStateUpdatingHiddenVariableRep`: predicate asserting that a
  measurable space `Λ`, observable maps `Φ`, and pure-state probability measures `Ψ` reproduce
  Born probabilities and translate Lüders updates into Bayesian conditionalization.
- `Papers.arxiv_2502_00546.AdmitsStateUpdatingHiddenVariableRep`: existence of a state-updating
  deterministic underlying-state representation for `O`.
- `Papers.arxiv_2502_00546.listSeqProbPure_eq_measureReal_iInter`: multi-observable sequential
  probabilities equal the underlying-state intersection measure (`eq:jointDistributionModelM`).
- `Papers.arxiv_2502_00546.pairwiseCompatible_of_isStateUpdating`: every state-updating
  representation in any universe forces pairwise commutativity of `O`.
- `Papers.arxiv_2502_00546.CanonicalOnticSpace`,
  `Papers.arxiv_2502_00546.canonicalObservableFun`,
  `Papers.arxiv_2502_00546.canonicalStateMeasure`,
  `Papers.arxiv_2502_00546.isStateUpdating_canonical`: explicit Kolmogorov extension construction
  for pairwise compatible symmetric observables.
- `Papers.arxiv_2502_00546.prop_impossibility`: main equivalence between admitting a
  state-updating deterministic underlying-state representation and pairwise compatibility
  (`prop:impossibility`).

## Source correspondence

- Compiled source `ImpossibilityTheorem.tex` (`arXiv:2502.00546v3`):
  - State-updating deterministic underlying-state models & Eqs. `eq:probabilityModel`–
    `eq:preLudersBayes` (lines 164–206): `IsStateUpdatingHiddenVariableRep`,
    `AdmitsStateUpdatingHiddenVariableRep`.
  - Forward impossibility argument & Eqs. (15) (lines 207–218):
    `pairwiseCompatible_of_isStateUpdating`, `pairwiseCompatible_of_admitsStateUpdating`,
    `not_admitsStateUpdating_of_exists_not_commute`,
    `not_admitsStateUpdating_of_ne_commutatorOp_zero`.
  - Proposition `prop:impossibility` (lines 220–225) & Appendix Kolmogorov proof (lines 339–395):
    `CanonicalOnticSpace`, `canonicalObservableFun`, `finJointProjOp`, `finJointWeight`,
    `finJointMeasure`, `isProjectiveMeasureFamily_finJointMeasure`, `canonicalStateMeasure`,
    `isStateUpdating_canonical`, `prop_impossibility`.
  - Eq. `eq:jointDistributionModelM` (lines 231–234): `listSeqProbPure_eq_measureReal_iInter`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2502_00546

section CompatibilityDef

universe u

variable {H : Type u} [AddCommGroup H] [Module ℂ H]

/-- An observable set `O : Set (H →ₗ[ℂ] H)` is pairwise compatible if any two observables in
`O` commute. -/
def PairwiseCompatible (O : Set (H →ₗ[ℂ] H)) : Prop :=
  O.Pairwise Commute

/-- Unfolding characterization of `PairwiseCompatible`. -/
@[simp, grind =]
lemma pairwiseCompatible_iff (O : Set (H →ₗ[ℂ] H)) :
    PairwiseCompatible O ↔ O.Pairwise Commute := by
  rfl

/-- `PairwiseCompatible O` holds if and only if every pair `A, B ∈ O` commutes. -/
lemma pairwiseCompatible_iff_forall_commute (O : Set (H →ₗ[ℂ] H)) :
    PairwiseCompatible O ↔ ∀ A ∈ O, ∀ B ∈ O, Commute A B := by
  rw [pairwiseCompatible_iff]
  constructor
  · intro h A hA B hB
    by_cases hne : A = B
    · subst hne; exact Commute.refl A
    · exact h hA hB hne
  · intro h A hA B hB _
    exact h A hA B hB

end CompatibilityDef

section UnderlyingStateDefinitions

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Predicate asserting that `(Λ, Φ, Ψ)` is a state-updating deterministic underlying-state
representation of the observable set `O`: each `Φ A` is measurable, `Ψ ψ` reproduces Born
probabilities on `Φ A ⁻¹' {α}` for `α ∈ realSpectrum A.1`, and Lüders state updates with nonzero
probability map to Bayesian conditionalization `ProbabilityTheory.cond`. -/
def IsStateUpdatingHiddenVariableRep (O : Set (H →ₗ[ℂ] H)) {Λ : Type v} [MeasurableSpace Λ]
    (Φ : O → Λ → ℝ)
    (Ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ } →
      MeasureTheory.ProbabilityMeasure Λ) : Prop :=
  (∀ A : O, Measurable (Φ A)) ∧
  (∀ (A : O) (α : ℝ), α ∈ realSpectrum A.1 →
    ∀ ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ },
      (Ψ ψ : MeasureTheory.Measure Λ).real (Φ A ⁻¹' {α}) = probPure ψ.1 A.1 α) ∧
  (∀ (A : O) (α : ℝ), α ∈ realSpectrum A.1 →
    ∀ (ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ })
      (hpos : 0 < probPure ψ.1 A.1 α),
      (Ψ ⟨ludersPure A.1 α ψ.1, isNormalizedState_ludersPure hpos⟩ :
          MeasureTheory.Measure Λ) =
        (Ψ ψ : MeasureTheory.Measure Λ)[|(Φ A ⁻¹' {α})])

/-- Unfolding characterization of `IsStateUpdatingHiddenVariableRep`. -/
@[simp, grind =]
lemma isStateUpdatingHiddenVariableRep_iff (O : Set (H →ₗ[ℂ] H)) {Λ : Type v} [MeasurableSpace Λ]
    (Φ : O → Λ → ℝ)
    (Ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ } →
      MeasureTheory.ProbabilityMeasure Λ) :
    IsStateUpdatingHiddenVariableRep O Φ Ψ ↔
      (∀ A : O, Measurable (Φ A)) ∧
      (∀ (A : O) (α : ℝ), α ∈ realSpectrum A.1 →
        ∀ ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ },
          (Ψ ψ : MeasureTheory.Measure Λ).real (Φ A ⁻¹' {α}) = probPure ψ.1 A.1 α) ∧
      (∀ (A : O) (α : ℝ), α ∈ realSpectrum A.1 →
        ∀ (ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ })
          (hpos : 0 < probPure ψ.1 A.1 α),
          (Ψ ⟨ludersPure A.1 α ψ.1, isNormalizedState_ludersPure hpos⟩ :
              MeasureTheory.Measure Λ) =
            (Ψ ψ : MeasureTheory.Measure Λ)[|(Φ A ⁻¹' {α})]) := by
  rfl

/-- An observable set `O : Set (H →ₗ[ℂ] H)` admits a state-updating deterministic underlying-state
model if there exist a measurable space `Λ`, observable maps `Φ`, and state probability measures
`Ψ` satisfying `IsStateUpdatingHiddenVariableRep O Φ Ψ`. -/
def AdmitsStateUpdatingHiddenVariableRep (O : Set (H →ₗ[ℂ] H)) : Prop :=
  ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (Φ : O → Λ → ℝ)
    (Ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ } →
      MeasureTheory.ProbabilityMeasure Λ),
      IsStateUpdatingHiddenVariableRep O Φ Ψ

/-- Unfolding characterization of `AdmitsStateUpdatingHiddenVariableRep`. -/
lemma admitsStateUpdatingHiddenVariableRep_iff (O : Set (H →ₗ[ℂ] H)) :
    AdmitsStateUpdatingHiddenVariableRep O ↔
      ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (Φ : O → Λ → ℝ)
        (Ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ } →
          MeasureTheory.ProbabilityMeasure Λ),
          IsStateUpdatingHiddenVariableRep O Φ Ψ := by
  rfl

end UnderlyingStateDefinitions

section ForwardImpossibility

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- In any state-updating deterministic underlying-state model of `O`, the sequential probability
along a list of observables in `O` with spectral outcomes equals the underlying-state probability
of the intersection of the corresponding outcome fibers. -/
theorem listSeqProbPure_eq_measureReal_iInter (O : Set (H →ₗ[ℂ] H)) {Λ : Type v}
    [MeasurableSpace Λ] {Φ : O → Λ → ℝ}
    {Ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ } →
      MeasureTheory.ProbabilityMeasure Λ}
    (hrep : IsStateUpdatingHiddenVariableRep O Φ Ψ)
    (ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ })
    (L : List (O × ℝ)) (hspec : ∀ p ∈ L, p.2 ∈ realSpectrum p.1.1) :
    listSeqProbPure ψ.1 (L.map (fun p ↦ (p.1.1, p.2))) =
      (Ψ ψ : MeasureTheory.Measure Λ).real (⋂ p ∈ L, Φ p.1 ⁻¹' {p.2}) := by
  induction L generalizing ψ with
  | nil =>
    simp only [List.map_nil, listSeqProbPure_nil, List.not_mem_nil, Set.iInter_of_empty,
      Set.iInter_univ]
    rw [ψ.2.inner_self_eq_one, Complex.one_re, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one]
  | cons hd rest ih =>
    rcases hd with ⟨A, α⟩
    have hα : α ∈ realSpectrum A.1 := hspec (A, α) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.2 ∈ realSpectrum p.1.1 :=
      fun p hp ↦ hspec p (List.mem_cons_of_mem _ hp)
    have hS : MeasurableSet (Φ A ⁻¹' {α}) := hrep.1 A (MeasurableSet.singleton α)
    have hInter : (⋂ p ∈ ((A, α) :: rest), Φ p.1 ⁻¹' {p.2}) =
        (Φ A ⁻¹' {α}) ∩ (⋂ p ∈ rest, Φ p.1 ⁻¹' {p.2}) := by
      ext ω
      simp [Set.mem_iInter]
    rw [List.map_cons, listSeqProbPure_cons, hInter]
    by_cases h0 : probPure ψ.1 A.1 α = 0
    · rw [h0, zero_mul]
      have hμreal : (Ψ ψ : MeasureTheory.Measure Λ).real (Φ A ⁻¹' {α}) = 0 := by
        rw [hrep.2.1 A α hα ψ, h0]
      have hμ0 : (Ψ ψ : MeasureTheory.Measure Λ) (Φ A ⁻¹' {α}) = 0 :=
        (MeasureTheory.measureReal_eq_zero_iff
          (MeasureTheory.measure_ne_top _ _)).mp hμreal
      have hsub0 : (Ψ ψ : MeasureTheory.Measure Λ)
          ((Φ A ⁻¹' {α}) ∩ (⋂ p ∈ rest, Φ p.1 ⁻¹' {p.2})) = 0 :=
        MeasureTheory.measure_mono_null Set.inter_subset_left hμ0
      rw [MeasureTheory.measureReal_def, hsub0, ENNReal.toReal_zero]
    · have hpos : 0 < probPure ψ.1 A.1 α :=
        lt_of_le_of_ne (probPure_nonneg ψ.1 A.1 α) (Ne.symm h0)
      let ψ' : { φ : H // QuantumInformation.IsNormalizedState φ } :=
        ⟨ludersPure A.1 α ψ.1, isNormalizedState_ludersPure hpos⟩
      rw [ih ψ' hrest, hrep.2.2 A α hα ψ hpos]
      set μ : MeasureTheory.Measure Λ := (Ψ ψ : MeasureTheory.Measure Λ)
      set S : Set Λ := Φ A ⁻¹' {α}
      set T : Set Λ := ⋂ p ∈ rest, Φ p.1 ⁻¹' {p.2}
      have hcond : μ[|S].real T = (μ.real S)⁻¹ * μ.real (S ∩ T) := by
        rw [MeasureTheory.measureReal_def, ProbabilityTheory.cond_apply hS μ T,
          ENNReal.toReal_mul, ENNReal.toReal_inv, MeasureTheory.measureReal_def,
          MeasureTheory.measureReal_def]
      rw [hcond, hrep.2.1 A α hα ψ]
      field_simp [h0]

/-- Forward direction in any universe: if a symmetric observable set `O` admits a state-updating
deterministic underlying-state representation on some measurable space `Λ : Type v`, then the
observables in `O` are pairwise compatible. -/
theorem pairwiseCompatible_of_isStateUpdating (O : Set (H →ₗ[ℂ] H))
    (hOsym : ∀ A ∈ O, A.IsSymmetric) {Λ : Type v} [MeasurableSpace Λ]
    {Φ : O → Λ → ℝ}
    {Ψ : { ψ : H // QuantumInformation.IsNormalizedState ψ } →
      MeasureTheory.ProbabilityMeasure Λ}
    (hrep : IsStateUpdatingHiddenVariableRep O Φ Ψ) :
    PairwiseCompatible O := by
  rw [pairwiseCompatible_iff]
  intro A hA B hB _
  rw [lemma_compatibility (hOsym A hA) (hOsym B hB)]
  intro ψ hψ α hα β hβ
  let ψn : { φ : H // QuantumInformation.IsNormalizedState φ } := ⟨ψ, hψ⟩
  let A' : O := ⟨A, hA⟩
  let B' : O := ⟨B, hB⟩
  have hspec1 : ∀ p ∈ ([(A', α), (B', β)] : List (O × ℝ)), p.2 ∈ realSpectrum p.1.1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  have hspec2 : ∀ p ∈ ([(B', β), (A', α)] : List (O × ℝ)), p.2 ∈ realSpectrum p.1.1 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  have h1 := listSeqProbPure_eq_measureReal_iInter O hrep ψn [(A', α), (B', β)] hspec1
  have h2 := listSeqProbPure_eq_measureReal_iInter O hrep ψn [(B', β), (A', α)] hspec2
  rw [List.map_cons, List.map_cons, List.map_nil, listSeqProbPure_pair] at h1 h2
  have hinter : (⋂ p ∈ ([(A', α), (B', β)] : List (O × ℝ)), Φ p.1 ⁻¹' {p.2}) =
      (⋂ p ∈ ([(B', β), (A', α)] : List (O × ℝ)), Φ p.1 ⁻¹' {p.2}) := by
    ext ω
    simp [and_comm]
  rw [h1, h2, hinter]

/-- Forward implication from existential realizability: if a symmetric observable set `O` admits
a state-updating deterministic underlying-state model, then `O` is pairwise compatible. -/
theorem pairwiseCompatible_of_admitsStateUpdating {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) :
    AdmitsStateUpdatingHiddenVariableRep O → PairwiseCompatible O := by
  rintro ⟨_, _, _, _, hrep⟩
  exact pairwiseCompatible_of_isStateUpdating O hOsym hrep

/-- If a symmetric observable set `O` is not pairwise compatible, it admits no state-updating
deterministic underlying-state model. -/
theorem not_admitsStateUpdating_of_not_pairwiseCompatible {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hnot : ¬ PairwiseCompatible O) :
    ¬ AdmitsStateUpdatingHiddenVariableRep O :=
  fun hadm ↦ hnot (pairwiseCompatible_of_admitsStateUpdating hOsym hadm)

/-- A single pair of non-commuting observables in `O` suffices to obstruct any state-updating
deterministic underlying-state model for `O`. -/
theorem not_admitsStateUpdating_of_exists_not_commute {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hne : ∃ A ∈ O, ∃ B ∈ O, ¬ Commute A B) :
    ¬ AdmitsStateUpdatingHiddenVariableRep O := by
  refine not_admitsStateUpdating_of_not_pairwiseCompatible hOsym fun hcomp ↦ ?_
  rcases hne with ⟨A, hA, B, hB, hnc⟩
  exact hnc ((pairwiseCompatible_iff_forall_commute O).mp hcomp A hA B hB)

/-- A single pair of observables in `O` with nonvanishing commutator `[A, B] ≠ 0` obstructs any
state-updating deterministic underlying-state model for `O`. -/
theorem not_admitsStateUpdating_of_ne_commutatorOp_zero {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric)
    (hne : ∃ A ∈ O, ∃ B ∈ O, QuantumInformation.commutatorOp A B ≠ 0) :
    ¬ AdmitsStateUpdatingHiddenVariableRep O := by
  refine not_admitsStateUpdating_of_exists_not_commute hOsym ?_
  rcases hne with ⟨A, hA, B, hB, hnc⟩
  exact ⟨A, hA, B, hB, fun hc ↦
    hnc ((QuantumInformation.commutatorOp_eq_zero_iff_commute A B).mpr hc)⟩

end ForwardImpossibility

section KolmogorovConstruction

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The canonical ontic state space $\Lambda = \prod_{A \in O} \sigma(A)$ attached to a set of
observables `O : Set (H →ₗ[ℂ] H)`. -/
abbrev CanonicalOnticSpace (O : Set (H →ₗ[ℂ] H)) : Type u :=
  ∀ A : O, ↥(realSpectrum A.1 : Set ℝ)

/-- Canonical observable coordinate map `Φ A : CanonicalOnticSpace O → ℝ`, sending `ω` to
`(ω A).1`. -/
def canonicalObservableFun (O : Set (H →ₗ[ℂ] H)) (A : O) (ω : CanonicalOnticSpace O) : ℝ :=
  (ω A).1

/-- Evaluation formula for `canonicalObservableFun`. -/
@[simp, grind =]
lemma canonicalObservableFun_apply (O : Set (H →ₗ[ℂ] H)) (A : O)
    (ω : CanonicalOnticSpace O) :
    canonicalObservableFun O A ω = (ω A).1 := by
  rfl

/-- Every canonical observable coordinate map `canonicalObservableFun O A` is measurable. -/
lemma measurable_canonicalObservableFun (O : Set (H →ₗ[ℂ] H)) (A : O) :
    Measurable (canonicalObservableFun O A) :=
  continuous_subtype_val.measurable.comp (measurable_pi_apply A)

/-- Finite-dimensional joint spectral projection $\prod_{j \in J} \hat{\Pi}(j = x_j)$ for a finite
subset `J : Finset O` of pairwise compatible symmetric observables and outcomes
`x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)`. -/
noncomputable def finJointProjOp {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) : H →ₗ[ℂ] H :=
  J.attach.noncommProd (fun j ↦ spectralProj j.1.1 (x j).1)
    (fun j _ k _ _ ↦
      (commute_iff_forall_spectralProj (hOsym _ j.1.2) (hOsym _ k.1.2)).mp
        ((pairwiseCompatible_iff_forall_commute O).mp hcomm _ j.1.2 _ k.1.2)
        (x j).1 (x j).2 (x k).1 (x k).2)

private lemma noncommProd_map {α γ β : Type*} [Monoid β] (s : Finset α) (e : α ↪ γ)
    (f : γ → β) (comm : (↑(s.map e) : Set γ).Pairwise (Function.onFun Commute f)) :
    (s.map e).noncommProd f comm =
      s.noncommProd (f ∘ e) (fun _ hx _ hy hxy ↦
        comm (Finset.mem_map_of_mem e hx) (Finset.mem_map_of_mem e hy) (e.injective.ne hxy)) := by
  rcases s with ⟨⟨l⟩, hl⟩
  simp [Finset.noncommProd, List.map_map]

private lemma finJointProjOp_empty {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (x : ∀ j : (∅ : Finset O), ↥(realSpectrum j.1.1 : Set ℝ)) :
    finJointProjOp hOsym hcomm ∅ x = 1 := by
  simp [finJointProjOp]

private lemma finJointProjOp_singleton {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (A : O) (x : ∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ)) :
    finJointProjOp hOsym hcomm {A} x = spectralProj A.1 (x ⟨A, Finset.mem_singleton_self A⟩).1 := by
  let a0 : ({A} : Finset O) := ⟨A, Finset.mem_singleton_self A⟩
  have hatt : ({A} : Finset O).attach = {a0} := by
    ext j
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp j.2)
  rw [finJointProjOp]
  refine (Finset.noncommProd_congr hatt (fun _ _ ↦ rfl) _).trans ?_
  rw [Finset.noncommProd_singleton]

private lemma finJointProjOp_commute {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    {A : O} {α : ℝ} (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) :
    Commute (spectralProj A.1 α) (finJointProjOp hOsym hcomm J x) := by
  refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
  by_cases hα : α ∈ realSpectrum A.1
  · exact (commute_iff_forall_spectralProj (hOsym _ A.2) (hOsym _ j.1.2)).mp
      ((pairwiseCompatible_iff_forall_commute O).mp hcomm _ A.2 _ j.1.2)
      α hα (x j).1 (x j).2
  · rw [spectralProj_eq_zero_of_notMem hα]
    exact Commute.zero_left _

private lemma finJointProjOp_erase {O : Set (H →ₗ[ℂ] H)} [DecidableEq O]
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (a : O) {I : Finset O} (ha : a ∈ I)
    (y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ)) :
    finJointProjOp hOsym hcomm I y =
      spectralProj a.1 (y ⟨a, ha⟩).1 *
        finJointProjOp hOsym hcomm (I.erase a)
          (Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ))
            (Finset.erase_subset a I) y) := by
  let a0 : I := ⟨a, ha⟩
  let e : (I.erase a : Finset O) ↪ I :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_of_mem_erase j.2⟩, fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : I → O) h)⟩
  have herase : I.attach.erase a0 = (I.erase a).attach.map e := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_attach, Finset.mem_map, and_true, true_and]
    constructor
    · intro hne
      have hi_ne : i.1 ≠ a := fun heq ↦ hne (Subtype.ext heq)
      exact ⟨⟨i.1, Finset.mem_erase.mpr ⟨hi_ne, i.2⟩⟩, rfl⟩
    · rintro ⟨j, rfl⟩ h
      have : j.1 = a := congrArg (Subtype.val : I → O) h
      exact (Finset.mem_erase.mp j.2).1 this
  have hmul := Finset.mul_noncommProd_erase I.attach (Finset.mem_attach I a0)
    (fun j ↦ spectralProj j.1.1 (y j).1) (fun j _ k _ _ ↦
      (commute_iff_forall_spectralProj (hOsym _ j.1.2) (hOsym _ k.1.2)).mp
        ((pairwiseCompatible_iff_forall_commute O).mp hcomm _ j.1.2 _ k.1.2)
        (y j).1 (y j).2 (y k).1 (y k).2)
  rw [finJointProjOp, ← hmul]
  congr 1
  refine (Finset.noncommProd_congr herase (fun _ _ ↦ rfl) _).trans ?_
  refine (noncommProd_map (I.erase a).attach e (fun j ↦ spectralProj j.1.1 (y j).1) _).trans ?_
  rfl

private lemma spectralProj_mul_finJointProjOp_of_mem {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    {a : O} {I : Finset O} (ha : a ∈ I) (α : ℝ)
    (x : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ)) :
    spectralProj a.1 α * finJointProjOp hOsym hcomm I x =
      if (x ⟨a, ha⟩).1 = α then finJointProjOp hOsym hcomm I x else 0 := by
  classical
  let _ := Classical.decEq O
  rw [finJointProjOp_erase hOsym hcomm a ha x, ← mul_assoc,
    spectralProj_mul (hOsym _ a.2) α (x ⟨a, ha⟩).1]
  by_cases heq : (x ⟨a, ha⟩).1 = α
  · simp [heq]
  · simp [heq, Ne.symm heq]

private lemma isStarProjection_mul_of_commute {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : Commute P Q) :
    IsStarProjection (P * Q) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    calc
      P * Q * (P * Q) = P * (Q * P) * Q := by noncomm_ring
      _ = P * (P * Q) * Q := by rw [hPQ.eq]
      _ = (P * P) * (Q * Q) := by noncomm_ring
      _ = P * Q := by rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, hPQ.eq]

private lemma finJointProjOp_isStarProjection {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O) :
    ∀ (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)),
      IsStarProjection (finJointProjOp hOsym hcomm J x) := by
  intro J
  classical
  let _ : DecidableEq O := Classical.decEq O
  induction J using Finset.induction with
  | empty =>
    intro x
    rw [finJointProjOp_empty]
    exact ⟨IsIdempotentElem.one, by rw [IsSelfAdjoint, star_one]⟩
  | @insert a s ha ih =>
    intro x
    rw [finJointProjOp_erase hOsym hcomm a (Finset.mem_insert_self a s) x]
    have herase : (insert a s).erase a = s := Finset.erase_insert ha
    have hstar : IsStarProjection (finJointProjOp hOsym hcomm ((insert a s).erase a)
        (Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ))
          (Finset.erase_subset a _) x)) := by
      have hcongr : ∀ (K : Finset O) (hKs : K = s)
          (y : ∀ k : K, ↥(realSpectrum k.1.1 : Set ℝ)),
          IsStarProjection (finJointProjOp hOsym hcomm K y) := by
        rintro K rfl y
        exact ih y
      exact hcongr _ herase _
    exact isStarProjection_mul_of_commute (spectralProj_isStarProjection _ _) hstar
      (finJointProjOp_commute hOsym hcomm _ _)

private lemma finJointProjOp_isPositive {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) :
    (finJointProjOp hOsym hcomm J x).IsPositive :=
  (LinearMap.isStarProjection_iff_isSymmetricProjection.mp
    (finJointProjOp_isStarProjection hOsym hcomm J x)).isPositive

/-- Nonnegative joint Born weight $\langle \psi \mid \prod_{j \in J} \hat{\Pi}(j = x_j)
\mid \psi \rangle$ for a finite outcome vector `x` on `J : Finset O`. -/
noncomputable def finJointWeight {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (ψ : H) (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) : ℝ :=
  (⟪ψ, finJointProjOp hOsym hcomm J x ψ⟫_ℂ).re

/-- `finJointWeight` is always nonnegative. -/
lemma finJointWeight_nonneg {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (ψ : H) (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) :
    0 ≤ finJointWeight hOsym hcomm ψ J x := by
  rw [finJointWeight]
  simpa using (finJointProjOp_isPositive hOsym hcomm J x).re_inner_nonneg_right ψ

private def piEraseEquiv {O : Set (H →ₗ[ℂ] H)} [DecidableEq O] (a : O) {I : Finset O}
    (ha : a ∈ I) :
    (∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ)) ≃
      ↥(realSpectrum a.1 : Set ℝ) × (∀ i : I.erase a, ↥(realSpectrum i.1.1 : Set ℝ)) where
  toFun y := (y ⟨a, ha⟩,
    Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) (Finset.erase_subset a I) y)
  invFun p i :=
    if hi : i.1 = a then ⟨p.1.1, by rw [hi]; exact p.1.2⟩
    else p.2 ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
  left_inv y := by
    ext i
    by_cases hi : i.1 = a
    · simp only [hi, ↓reduceDIte]
      have hieq : i = ⟨a, ha⟩ := Subtype.ext hi
      rw [hieq]
    · simp only [hi, ↓reduceDIte]
      rfl
  right_inv p := by
    rcases p with ⟨α, y'⟩
    ext
    · simp
    · rename_i i
      have hi : i.1 ≠ a := (Finset.mem_erase.mp i.2).1
      simp [hi]

private lemma sum_ite_restrict₂_finJointProjOp {O : Set (H →ₗ[ℂ] H)} [DecidableEq O]
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O) :
    ∀ (n : ℕ) {J I : Finset O} [Fintype (∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ))]
      [DecidableEq (∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ))]
      (hJI : J ⊆ I), (I \ J).card = n →
      ∀ (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)),
        ∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
          (if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x
            then finJointProjOp hOsym hcomm I y else 0) =
          finJointProjOp hOsym hcomm J x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J I _ _ hJI hcard x
    classical
    by_cases hne : (I \ J).Nonempty
    · obtain ⟨a, ha_sdiff⟩ := hne
      have haI : a ∈ I := Finset.sdiff_subset ha_sdiff
      have haJ : a ∉ J := (Finset.mem_sdiff.mp ha_sdiff).2
      have hJI' : J ⊆ I.erase a := Finset.subset_erase.mpr ⟨hJI, haJ⟩
      have hcard' : ((I.erase a) \ J).card < n := by
        rw [← hcard, Finset.erase_sdiff_comm]
        exact Finset.card_erase_lt_of_mem ha_sdiff
      let _ : Fintype (∀ i : I.erase a, ↥(realSpectrum i.1.1 : Set ℝ)) := Fintype.ofFinite _
      let e := piEraseEquiv a haI
      have hrestrict : ∀ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
          Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y =
            Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI' (e y).2 :=
        fun y ↦ by
          ext j
          simp [Finset.restrict₂_def, e, piEraseEquiv]
      have hprod_eq : ∀ α : ↥(realSpectrum a.1 : Set ℝ),
          ∀ y' : ∀ i : I.erase a, ↥(realSpectrum i.1.1 : Set ℝ),
          finJointProjOp hOsym hcomm I (e.symm (α, y')) =
            spectralProj a.1 α.1 * finJointProjOp hOsym hcomm (I.erase a) y' := by
        intro α y'
        rw [finJointProjOp_erase hOsym hcomm a haI (e.symm (α, y'))]
        have heq1 : (e.symm (α, y')) ⟨a, haI⟩ = α :=
          congrArg Prod.fst (e.apply_symm_apply (α, y'))
        have heq2 : Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ))
            (Finset.erase_subset a I) (e.symm (α, y')) = y' :=
          congrArg Prod.snd (e.apply_symm_apply (α, y'))
        rw [heq1, heq2]
      calc
        ∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
            (if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x
              then finJointProjOp hOsym hcomm I y else 0)
            = ∑ p : ↥(realSpectrum a.1 : Set ℝ) ×
                (∀ i : I.erase a, ↥(realSpectrum i.1.1 : Set ℝ)),
              if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI' p.2 = x
              then finJointProjOp hOsym hcomm I (e.symm p) else 0 := by
              refine Fintype.sum_equiv e _ _ fun y ↦ ?_
              rw [e.symm_apply_apply, hrestrict y]
        _ = ∑ y' : ∀ i : I.erase a, ↥(realSpectrum i.1.1 : Set ℝ),
              ∑ α : ↥(realSpectrum a.1 : Set ℝ),
                if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI' y' = x
                then spectralProj a.1 α.1 * finJointProjOp hOsym hcomm (I.erase a) y' else 0 := by
              rw [Fintype.sum_prod_type_right]
              refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
              rw [hprod_eq α y']
        _ = ∑ y' : ∀ i : I.erase a, ↥(realSpectrum i.1.1 : Set ℝ),
              if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI' y' = x
              then finJointProjOp hOsym hcomm (I.erase a) y' else 0 := by
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              by_cases hy' :
                  Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI' y' = x
              · simp only [hy', ite_true, ← Finset.sum_mul]
                have hsum1 : ∑ α : ↥(realSpectrum a.1 : Set ℝ), spectralProj a.1 α.1 = 1 := by
                  have hsum : ∑ α : ↥(realSpectrum a.1 : Set ℝ), spectralProj a.1 α.1 =
                      ∑ α ∈ realSpectrum a.1, spectralProj a.1 α :=
                    Finset.sum_bij (fun α _ ↦ α.1) (fun α _ ↦ α.2)
                      (fun _ _ _ _ h ↦ Subtype.ext h)
                      (fun α hα ↦ ⟨⟨α, hα⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
                  rw [hsum]
                  exact sum_spectralProj_eq_one (hOsym _ a.2)
                rw [hsum1, one_mul]
              · simp [hy']
        _ = finJointProjOp hOsym hcomm J x := ih _ hcard' hJI' rfl x
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hIJ : I = J := Finset.Subset.antisymm hne hJI
      subst hIJ
      have hres_id : ∀ y : ∀ j : I, ↥(realSpectrum j.1.1 : Set ℝ),
          Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = y :=
        fun _ ↦ rfl
      simp only [hres_id, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_finJointWeight {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) (I : Finset O) :
    ∑' x : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
      finJointWeight hOsym hcomm ψ I x = 1 := by
  classical
  let _ : DecidableEq O := Classical.decEq O
  let _ : Fintype (∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ)) := Fintype.ofFinite _
  rw [tsum_fintype]
  let x0 : ∀ j : (∅ : Finset O), ↥(realSpectrum j.1.1 : Set ℝ) :=
    fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)
  have hsum_op := sum_ite_restrict₂_finJointProjOp hOsym hcomm (I \ ∅).card
    (Finset.empty_subset I) rfl x0
  have htriv : ∀ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
      Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ))
        (Finset.empty_subset I) y = x0 := fun _ ↦ by
    ext j
    exact False.elim (Finset.notMem_empty j.1 j.2)
  simp only [htriv, ↓reduceIte, finJointProjOp_empty] at hsum_op
  calc
    ∑ x : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ), finJointWeight hOsym hcomm ψ I x
        = (⟪ψ, (∑ x : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
            finJointProjOp hOsym hcomm I x) ψ⟫_ℂ).re := by
          simp_rw [finJointWeight, ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply]
    _ = (⟪ψ, (1 : H →ₗ[ℂ] H) ψ⟫_ℂ).re := by rw [hsum_op]
    _ = 1 := by rw [one_apply_eq_self, hψ.inner_self_eq_one, Complex.one_re]

/-- Finite-dimensional joint probability measure `finJointMeasure hOsym hcomm ψ J` on
`∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)` built from `finJointWeight`. -/
noncomputable def finJointMeasure {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (ψ : H) (J : Finset O) :
    MeasureTheory.Measure (∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) :=
  MeasureTheory.Measure.sum fun x ↦
    ENNReal.ofReal (finJointWeight hOsym hcomm ψ J x) • MeasureTheory.Measure.dirac x

private lemma finJointMeasure_singleton {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (ψ : H) (J : Finset O) (x : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) :
    finJointMeasure hOsym hcomm ψ J {x} =
      ENNReal.ofReal (finJointWeight hOsym hcomm ψ J x) := by
  rw [finJointMeasure, MeasureTheory.Measure.sum_smul_dirac_singleton]

private lemma finJointMeasure_univ {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) (J : Finset O) :
    finJointMeasure hOsym hcomm ψ J Set.univ = 1 := by
  classical
  let _ : Fintype (∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) := Fintype.ofFinite _
  rw [finJointMeasure, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.measure_univ,
    smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ finJointWeight_nonneg hOsym hcomm ψ J x)]
  have hs := sum_finJointWeight hOsym hcomm hψ J
  rw [tsum_fintype] at hs
  rw [hs, ENNReal.ofReal_one]

/-- Projectivity (`IsProjectiveMeasureFamily`, i.e., non-disturbance under marginalization) of the
finite-dimensional joint measures `finJointMeasure`. -/
theorem isProjectiveMeasureFamily_finJointMeasure {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O) (ψ : H) :
    MeasureTheory.IsProjectiveMeasureFamily
      (α := fun j : O ↦ ↥(realSpectrum j.1 : Set ℝ)) (finJointMeasure hOsym hcomm ψ) := by
  intro I J hJI
  refine MeasureTheory.Measure.ext_of_singleton fun x ↦ ?_
  classical
  let _ : DecidableEq O := Classical.decEq O
  let _ : Fintype (∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ)) := Fintype.ofFinite _
  rw [MeasureTheory.Measure.map_apply
      (Finset.measurable_restrict₂ (X := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI)
      (MeasurableSet.singleton x),
    finJointMeasure_singleton, finJointMeasure, MeasureTheory.Measure.sum_apply _
      (Finset.measurable_restrict₂ (X := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI
        (MeasurableSet.singleton x))]
  simp only [FunLike.coe_smul, Pi.smul_apply, MeasureTheory.Measure.dirac_apply' _
      (Finset.measurable_restrict₂ (X := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI
        (MeasurableSet.singleton x)),
    Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, tsum_fintype]
  have hsum_ite : (∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
      if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x then
        ENNReal.ofReal (finJointWeight hOsym hcomm ψ I y) else 0) =
      ENNReal.ofReal (∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
        if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x then
          finJointWeight hOsym hcomm ψ I y else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
      split_ifs
      · exact finJointWeight_nonneg hOsym hcomm ψ I y
      · exact le_rfl)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_ite]
  have hweight : (∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
        if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x then
          finJointWeight hOsym hcomm ψ I y else 0) = finJointWeight hOsym hcomm ψ J x := by
    have hop := sum_ite_restrict₂_finJointProjOp hOsym hcomm (I \ J).card hJI rfl x
    have hsplit : (∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
        if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x then
          finJointWeight hOsym hcomm ψ I y else 0) =
        ∑ y : ∀ i : I, ↥(realSpectrum i.1.1 : Set ℝ),
          (⟪ψ, (if Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ)) hJI y = x
            then finJointProjOp hOsym hcomm I y else 0) ψ⟫_ℂ).re := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp [finJointWeight]
    rw [hsplit, ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, hop, finJointWeight]
  rw [hweight]

/-- Canonical Kolmogorov-extension probability measure representing a normalized pure state `ψ`
on `CanonicalOnticSpace O` for any pairwise compatible symmetric observable set `O`. -/
noncomputable def canonicalStateMeasure {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (ψ : { φ : H // QuantumInformation.IsNormalizedState φ }) :
    MeasureTheory.ProbabilityMeasure (CanonicalOnticSpace O) :=
  let hSB : ∀ A : O, StandardBorelSpace ↥(realSpectrum A.1 : Set ℝ) := fun A ↦
    (realSpectrum A.1).finite_toSet.measurableSet.standardBorel
  let _ : ∀ J : Finset O,
      MeasureTheory.IsProbabilityMeasure (finJointMeasure hOsym hcomm ψ.1 J) := fun J ↦
    ⟨finJointMeasure_univ hOsym hcomm ψ.2 J⟩
  ⟨@MeasureTheory.projectiveLimitExtension O (fun A ↦ ↥(realSpectrum A.1 : Set ℝ)) _ hSB
      (finJointMeasure hOsym hcomm ψ.1) _
      (isProjectiveMeasureFamily_finJointMeasure hOsym hcomm ψ.1),
    @MeasureTheory.instIsProbabilityMeasureProjectiveLimit O
      (fun A ↦ ↥(realSpectrum A.1 : Set ℝ)) _ hSB
      (finJointMeasure hOsym hcomm ψ.1) _
      (isProjectiveMeasureFamily_finJointMeasure hOsym hcomm ψ.1)⟩

private lemma canonicalStateMeasure_cylinder {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O)
    (ψ : { φ : H // QuantumInformation.IsNormalizedState φ })
    (J : Finset O) {S : Set (∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ))}
    (hS : MeasurableSet S) :
    (canonicalStateMeasure hOsym hcomm ψ : MeasureTheory.Measure (CanonicalOnticSpace O))
        (@MeasureTheory.cylinder O (fun A ↦ ↥(realSpectrum A.1 : Set ℝ)) J S) =
      finJointMeasure hOsym hcomm ψ.1 J S := by
  let hSB : ∀ A : O, StandardBorelSpace ↥(realSpectrum A.1 : Set ℝ) := fun A ↦
    (realSpectrum A.1).finite_toSet.measurableSet.standardBorel
  let _ : ∀ J : Finset O,
      MeasureTheory.IsProbabilityMeasure (finJointMeasure hOsym hcomm ψ.1 J) := fun J ↦
    ⟨finJointMeasure_univ hOsym hcomm ψ.2 J⟩
  exact @MeasureTheory.projectiveLimit_cylinder O (fun A ↦ ↥(realSpectrum A.1 : Set ℝ)) _ hSB
    (finJointMeasure hOsym hcomm ψ.1) _
    (isProjectiveMeasureFamily_finJointMeasure hOsym hcomm ψ.1) J S hS

private lemma probPure_mul_re_inner_ludersPure (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ)
    (T : H →ₗ[ℂ] H) :
    probPure ψ A α * (⟪ludersPure A α ψ, T (ludersPure A α ψ)⟫_ℂ).re =
      (⟪ψ, (spectralProj A α * T * spectralProj A α) ψ⟫_ℂ).re := by
  by_cases h0 : spectralProj A α ψ = 0
  · have hp0 : probPure ψ A α = 0 := by rw [probPure_eq_norm_sq, h0, norm_zero, sq, mul_zero]
    rw [hp0, zero_mul, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero, map_zero,
      inner_zero_right, Complex.zero_re]
  · have hnorm : ‖spectralProj A α ψ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hsym := spectralProj_isSymmetric A α
    rw [ludersPure_def, map_smul, inner_smul_left, inner_smul_right, map_inv₀,
      Complex.conj_ofReal]
    have hconj : ⟪spectralProj A α ψ, T (spectralProj A α ψ)⟫_ℂ =
        ⟪ψ, (spectralProj A α * T * spectralProj A α) ψ⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym]
    rw [hconj, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      probPure_eq_norm_sq, ← sq, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnorm),
      one_mul]

/-- The canonical Kolmogorov-extension construction satisfies every axiom of
`IsStateUpdatingHiddenVariableRep`. -/
theorem isStateUpdating_canonical {O : Set (H →ₗ[ℂ] H)}
    (hOsym : ∀ A ∈ O, A.IsSymmetric) (hcomm : PairwiseCompatible O) :
    IsStateUpdatingHiddenVariableRep O (canonicalObservableFun O)
      (canonicalStateMeasure hOsym hcomm) := by
  refine ⟨measurable_canonicalObservableFun O, ?_, ?_⟩
  · intro A α hα ψ
    let x0 : ∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ) :=
      fun j ↦ ⟨α, by rw [Finset.mem_singleton.mp j.2]; exact hα⟩
    let s0 : Set (∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ)) := {x0}
    have hpre : canonicalObservableFun O A ⁻¹' {α} =
        @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) {A} s0 := by
      ext ω
      simp only [Set.mem_preimage, canonicalObservableFun_apply, Set.mem_singleton_iff,
        MeasureTheory.mem_cylinder, Finset.restrict_def]
      constructor
      · intro h
        ext j
        have hj : j = ⟨A, Finset.mem_singleton_self A⟩ :=
          Subtype.ext (Finset.mem_singleton.mp j.2)
        subst hj
        exact h
      · intro h
        exact congrArg (fun f : ∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ) ↦
          (f ⟨A, Finset.mem_singleton_self A⟩).1) h
    have hx0_val : (x0 ⟨A, Finset.mem_singleton_self A⟩).1 = α := rfl
    rw [MeasureTheory.measureReal_def, hpre,
      canonicalStateMeasure_cylinder hOsym hcomm ψ {A} (MeasurableSet.singleton x0),
      finJointMeasure_singleton, finJointWeight, finJointProjOp_singleton, hx0_val,
      ← probPure_def, ENNReal.toReal_ofReal (probPure_nonneg _ _ _)]
  · intro A α hα ψ hpos
    classical
    let _ : DecidableEq O := Classical.decEq O
    let ψ' : { φ : H // QuantumInformation.IsNormalizedState φ } :=
      ⟨ludersPure A.1 α ψ.1, isNormalizedState_ludersPure hpos⟩
    let hSB : ∀ B : O, StandardBorelSpace ↥(realSpectrum B.1 : Set ℝ) := fun B ↦
      (realSpectrum B.1).finite_toSet.measurableSet.standardBorel
    let _ : ∀ J : Finset O,
        MeasureTheory.IsProbabilityMeasure (finJointMeasure hOsym hcomm ψ'.1 J) := fun J ↦
      ⟨finJointMeasure_univ hOsym hcomm ψ'.2 J⟩
    let μ := (canonicalStateMeasure hOsym hcomm ψ : MeasureTheory.Measure (CanonicalOnticSpace O))
    let S := canonicalObservableFun O A ⁻¹' {α}
    have hS : MeasurableSet S := (measurable_canonicalObservableFun O A) (MeasurableSet.singleton α)
    have hμS : μ S = ENNReal.ofReal (probPure ψ.1 A.1 α) := by
      let x0 : ∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ) :=
        fun j ↦ ⟨α, by rw [Finset.mem_singleton.mp j.2]; exact hα⟩
      let s0 : Set (∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ)) := {x0}
      have hpre : S =
          @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) {A} s0 := by
        ext ω
        simp only [S, Set.mem_preimage, canonicalObservableFun_apply, Set.mem_singleton_iff,
          MeasureTheory.mem_cylinder, Finset.restrict_def]
        constructor
        · intro h
          ext j
          have hj : j = ⟨A, Finset.mem_singleton_self A⟩ :=
            Subtype.ext (Finset.mem_singleton.mp j.2)
          subst hj
          exact h
        · intro h
          exact congrArg (fun f : ∀ j : ({A} : Finset O), ↥(realSpectrum j.1.1 : Set ℝ) ↦
            (f ⟨A, Finset.mem_singleton_self A⟩).1) h
      have hx0_val : (x0 ⟨A, Finset.mem_singleton_self A⟩).1 = α := rfl
      rw [hpre, canonicalStateMeasure_cylinder hOsym hcomm ψ {A} (MeasurableSet.singleton x0),
        finJointMeasure_singleton, finJointWeight, finJointProjOp_singleton, hx0_val,
        ← probPure_def]
    change (canonicalStateMeasure hOsym hcomm ψ' :
        MeasureTheory.Measure (CanonicalOnticSpace O)) = μ[|S]
    refine (@MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit O
      (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) _ hSB μ[|S]
      (finJointMeasure hOsym hcomm ψ'.1) _
      (isProjectiveMeasureFamily_finJointMeasure hOsym hcomm ψ'.1) ?_).symm
    intro J
    refine MeasureTheory.Measure.ext_of_singleton fun x ↦ ?_
    rw [MeasureTheory.Measure.map_apply
      (Finset.measurable_restrict (X := fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J)
      (MeasurableSet.singleton x)]
    let sx : Set (∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ)) := {x}
    change μ[|S] (@MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J sx) =
      finJointMeasure hOsym hcomm ψ'.1 J {x}
    rw [ProbabilityTheory.cond_apply hS μ
        (@MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J sx),
      hμS, finJointMeasure_singleton]
    by_cases hAJ : A ∈ J
    · by_cases hx : (x ⟨A, hAJ⟩).1 = α
      · have hinter :
            S ∩ @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J sx =
              @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J sx := by
          refine Set.inter_eq_right.mpr fun ω hω ↦ ?_
          rw [MeasureTheory.mem_cylinder, Set.mem_singleton_iff] at hω
          have hval : (ω A).1 = (x ⟨A, hAJ⟩).1 :=
            congrArg (fun f : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ) ↦ (f ⟨A, hAJ⟩).1) hω
          exact hval.trans hx
        rw [hinter, canonicalStateMeasure_cylinder hOsym hcomm ψ J (MeasurableSet.singleton x),
          finJointMeasure_singleton]
        have hPQP : spectralProj A.1 α * finJointProjOp hOsym hcomm J x * spectralProj A.1 α =
            finJointProjOp hOsym hcomm J x := by
          have hmul := spectralProj_mul_finJointProjOp_of_mem hOsym hcomm hAJ α x
          simp only [hx, ite_true] at hmul
          rw [hmul, (finJointProjOp_commute hOsym hcomm J x).symm.eq, hmul]
        have hw : finJointWeight hOsym hcomm ψ.1 J x =
            probPure ψ.1 A.1 α * finJointWeight hOsym hcomm ψ'.1 J x := by
          rw [finJointWeight, finJointWeight, probPure_mul_re_inner_ludersPure, hPQP]
        rw [hw, ENNReal.ofReal_mul (le_of_lt hpos), ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
          one_mul]
      · have hinter :
            S ∩ @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J sx = ∅ := by
          ext ω
          simp only [S, sx, Set.mem_inter_iff, Set.mem_preimage, canonicalObservableFun_apply,
            Set.mem_singleton_iff, MeasureTheory.mem_cylinder, Finset.restrict_def,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hωA hωx
          have hval : (ω A).1 = (x ⟨A, hAJ⟩).1 :=
            congrArg (fun f : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ) ↦ (f ⟨A, hAJ⟩).1) hωx
          exact hx (hval.symm.trans hωA)
        rw [hinter, MeasureTheory.measure_empty, mul_zero]
        have hPQ :
            spectralProj A.1 α * finJointProjOp hOsym hcomm J x * spectralProj A.1 α = 0 := by
          have hmul := spectralProj_mul_finJointProjOp_of_mem hOsym hcomm hAJ α x
          simp only [hx, ite_false] at hmul
          rw [hmul, zero_mul]
        have hmul0 : probPure ψ.1 A.1 α * finJointWeight hOsym hcomm ψ'.1 J x = 0 := by
          rw [finJointWeight, probPure_mul_re_inner_ludersPure, hPQ, LinearMap.zero_apply,
            inner_zero_right, Complex.zero_re]
        have hw0 : finJointWeight hOsym hcomm ψ'.1 J x = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
        rw [hw0, ENNReal.ofReal_zero]
    · let x' : ∀ i : (insert A J : Finset O), ↥(realSpectrum i.1.1 : Set ℝ) := fun i ↦
        if hi : i.1 = A then ⟨α, by rw [hi]; exact hα⟩
        else x ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
      let sx' : Set (∀ i : (insert A J : Finset O), ↥(realSpectrum i.1.1 : Set ℝ)) := {x'}
      have hinter : S ∩ @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) J sx =
          @MeasureTheory.cylinder O (fun B ↦ ↥(realSpectrum B.1 : Set ℝ)) (insert A J) sx' := by
        ext ω
        simp only [S, sx, sx', Set.mem_inter_iff, Set.mem_preimage, canonicalObservableFun_apply,
          Set.mem_singleton_iff, MeasureTheory.mem_cylinder, Finset.restrict_def]
        constructor
        · rintro ⟨hωA, hωx⟩
          ext i
          by_cases hi : i.1 = A
          · simp only [x', hi, ↓reduceDIte]
            rw [hi]
            exact hωA
          · simp only [x', hi, ↓reduceDIte]
            exact congrArg (fun f : ∀ j : J, ↥(realSpectrum j.1.1 : Set ℝ) ↦
              (f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩).1) hωx
        · intro hω
          constructor
          · have hval := congrArg (fun f : ∀ i : (insert A J : Finset O),
                ↥(realSpectrum i.1.1 : Set ℝ) ↦
              (f ⟨A, Finset.mem_insert_self A J⟩).1) hω
            simpa [x'] using hval
          · ext j
            have hj_ne : j.1 ≠ A := fun heq ↦ hAJ (heq ▸ j.2)
            have hval := congrArg (fun f : ∀ i : (insert A J : Finset O),
                ↥(realSpectrum i.1.1 : Set ℝ) ↦
              (f ⟨j.1, Finset.mem_insert_of_mem j.2⟩).1) hω
            simpa [x', hj_ne] using hval
      rw [hinter, canonicalStateMeasure_cylinder hOsym hcomm ψ (insert A J)
          (MeasurableSet.singleton x'),
        finJointMeasure_singleton]
      have hproj_x' : finJointProjOp hOsym hcomm (insert A J) x' =
          spectralProj A.1 α * finJointProjOp hOsym hcomm J x := by
        rw [finJointProjOp_erase hOsym hcomm A (Finset.mem_insert_self A J) x']
        have hx'A : (x' ⟨A, Finset.mem_insert_self A J⟩).1 = α := by simp [x']
        rw [hx'A]
        congr 1
        have herase : (insert A J).erase A = J := Finset.erase_insert hAJ
        have hres : Finset.restrict₂ (π := fun i : O ↦ ↥(realSpectrum i.1 : Set ℝ))
              (Finset.erase_subset A (insert A J)) x' =
            fun i : (insert A J).erase A ↦ x ⟨i.1, (Finset.mem_erase.mp i.2 |> fun h ↦
              (Finset.mem_insert.mp h.2).resolve_left h.1)⟩ := by
          ext i
          simp [x', (Finset.mem_erase.mp i.2).1]
        rw [hres]
        have h_eq : ∀ (K : Finset O) (hKJ : K = J)
            (f : ∀ k : K, ↥(realSpectrum k.1.1 : Set ℝ)),
            (∀ k : K, (f k).1 = (x ⟨k.1, hKJ ▸ k.2⟩).1) →
            finJointProjOp hOsym hcomm K f = finJointProjOp hOsym hcomm J x := by
          rintro K rfl f hf
          congr 1
          ext k
          exact hf k
        exact h_eq ((insert A J).erase A) herase _ (fun _ ↦ rfl)
      have hPQP : spectralProj A.1 α * finJointProjOp hOsym hcomm J x * spectralProj A.1 α =
          finJointProjOp hOsym hcomm (insert A J) x' := by
        calc
          spectralProj A.1 α * finJointProjOp hOsym hcomm J x * spectralProj A.1 α
              = spectralProj A.1 α * (finJointProjOp hOsym hcomm J x * spectralProj A.1 α) :=
                mul_assoc _ _ _
          _ = spectralProj A.1 α * (spectralProj A.1 α * finJointProjOp hOsym hcomm J x) := by
                rw [(finJointProjOp_commute hOsym hcomm J x).symm.eq]
          _ = (spectralProj A.1 α * spectralProj A.1 α) * finJointProjOp hOsym hcomm J x :=
                (mul_assoc _ _ _).symm
          _ = spectralProj A.1 α * finJointProjOp hOsym hcomm J x := by
                rw [(spectralProj_isIdempotentElem A.1 α).eq]
          _ = finJointProjOp hOsym hcomm (insert A J) x' := hproj_x'.symm
      have hw : finJointWeight hOsym hcomm ψ.1 (insert A J) x' =
          probPure ψ.1 A.1 α * finJointWeight hOsym hcomm ψ'.1 J x := by
        rw [finJointWeight, finJointWeight, probPure_mul_re_inner_ludersPure, hPQP]
      rw [hw, ENNReal.ofReal_mul (le_of_lt hpos), ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
        one_mul]

/-- **Compatibility and underlying states**: a set of symmetric observables `O : Set (H →ₗ[ℂ] H)`
admits a state-updating deterministic underlying-state model if and only if the observables in `O`
are pairwise compatible. -/
theorem prop_impossibility {O : Set (H →ₗ[ℂ] H)} (hOsym : ∀ A ∈ O, A.IsSymmetric) :
    AdmitsStateUpdatingHiddenVariableRep O ↔ PairwiseCompatible O := by
  constructor
  · exact pairwiseCompatible_of_admitsStateUpdating hOsym
  · intro hcomm
    exact ⟨CanonicalOnticSpace O, inferInstance, canonicalObservableFun O,
      canonicalStateMeasure hOsym hcomm, isStateUpdating_canonical hOsym hcomm⟩

end KolmogorovConstruction

end Papers.arxiv_2502_00546
