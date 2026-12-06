/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2505_00834.DiscreteReconstruction
public import Papers.arxiv_2505_00834.SolutionOperator

import PaperLib.Analysis.IntegralEquation.PartialIntegral.Operators
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Zero-or-Infinite Solutions, Hydrostatic Counterexample, and Tikhonov Regularization

Formalizes the main continuous results of Section 2 (`\label{sec:problem_formulation}`, lines
98–133) of Cocke et al. (`arXiv:2505.00834v1`), under standard Lean axioms:

1. **Infinite-Dimensionality of Kernel Fields (`\label{th:0inf}`, lines 116–119)**: proves
   atomlessness of the surface measure on `∂_t Ω` for `1 < d`, infinite-dimensionality of
   `TractionL2 Ω Γt`, and infinite-dimensionality of `𝒯₀ ∩ ker ℒ = ker ℒ̃` via
   `zeroForceKernelCombinedOp`.
2. **Theorem 1 (`\label{th:0inf}`, lines 98–121)**: proves `continuous_zero_or_infinite_solutions`
   for both admissible tractions and displacements satisfying `(\ref{eq:elas})`, and constructs a
   non-vacuous infinite-solution witness on the open unit ball (`witness_unitBall_infinite`).
3. **Hydrostatic Non-Existence Counterexample (line 120)**: constructs the homogeneous isotropic
   stiffness field `isotropicCrystalField` from `crystalAxisStiffness Y ν 0`, proves the exact
   axial-load compatibility law `isotropic_axial_compatibility`, deduces non-existence when
   compatibility fails (`not_exists_isotropic_hydrostatic_of_ne`, `F = 0` specialization
   `not_exists_isotropic_hydrostatic_zero_force`), and proves non-existence for all `F` under
   zero transverse end tractions (`not_exists_isotropic_hydrostatic_of_zero_transverse`).
4. **Remark 2 (`\label{eq:regularized_continuous_lsq}`, lines 123–133)**: proves that the
   unregularized continuous least-squares problem has zero or infinitely many minimizers (always
   infinitely many when `𝒯_F` is nonempty), while the Tikhonov-regularized problem
   `min_{t ∈ 𝒯_F} ‖ℒ t - E‖₂² + λ² ‖t‖₂²` (`0 < λ`) admits a unique minimizer
   (`existsUnique_regularizedContinuousLsq`).

## Main declarations

* `Papers.arxiv_2505_00834.isAtomless_euclideanSurfaceMeasure_restrict`,
  `Papers.arxiv_2505_00834.not_finiteDimensional_tractionL2`,
  `Papers.arxiv_2505_00834.tractionConstraintOp`,
  `Papers.arxiv_2505_00834.zeroForceKernelCombinedOp`,
  `Papers.arxiv_2505_00834.not_finiteDimensional_zeroForce_ker_forwardStrainOp`,
  `Papers.arxiv_2505_00834.continuousAdmissibleTractionsFor`,
  `Papers.arxiv_2505_00834.continuousAdmissibleDisplacements`,
  `Papers.arxiv_2505_00834.continuous_zero_or_infinite_solutions`,
  `Papers.arxiv_2505_00834.witness_unitBall_infinite`,
  `Papers.arxiv_2505_00834.isotropicCrystalField`,
  `Papers.arxiv_2505_00834.isotropic_axial_compatibility`,
  `Papers.arxiv_2505_00834.not_exists_isotropic_hydrostatic_of_ne`,
  `Papers.arxiv_2505_00834.not_exists_isotropic_hydrostatic_zero_force`,
  `Papers.arxiv_2505_00834.not_exists_isotropic_hydrostatic_of_zero_transverse`,
  `Papers.arxiv_2505_00834.unregularizedContinuousLsqObj`,
  `Papers.arxiv_2505_00834.unregularizedContinuousLsqMinimizers`,
  `Papers.arxiv_2505_00834.unregularized_continuous_lsq_zero_or_infinite`,
  `Papers.arxiv_2505_00834.unregularized_continuous_lsq_infinite_of_nonempty`,
  `Papers.arxiv_2505_00834.regularizedContinuousLsqObj`,
  `Papers.arxiv_2505_00834.existsUnique_regularizedContinuousLsq`.

## Source correspondence

* `\label{th:0inf}` (`hedm_strain_recovery.tex:98-121`): `tractionConstraintOp`,
  `zeroForceKernelCombinedOp`, `not_finiteDimensional_zeroForce_ker_forwardStrainOp`,
  `continuous_zero_or_infinite_solutions`, `isotropic_axial_compatibility`,
  `not_exists_isotropic_hydrostatic_of_ne`, `not_exists_isotropic_hydrostatic_zero_force`,
  `not_exists_isotropic_hydrostatic_of_zero_transverse`.
* Remark 2, `\label{eq:regularized_continuous_lsq}` (`hedm_strain_recovery.tex:123-133`):
  `unregularized_continuous_lsq_zero_or_infinite`,
  `unregularized_continuous_lsq_infinite_of_nonempty`,
  `existsUnique_regularizedContinuousLsq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00834

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Infinite-Dimensionality of Traction Spaces and Kernel Fields -/

section KernelFields

private lemma bdryRestrictMeasure_lt_top' {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ univ < ⊤ := by
  rw [Measure.restrict_apply_univ]
  calc euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ
      ≤ euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ :=
        measure_mono (subset_univ Γ)
    _ = euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        rw [euclideanSurfaceMeasure_univ,
          euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    _ < ⊤ := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

/-- For `1 < d`, the surface measure restricted to any boundary subset `Γt` of a bounded
Lipschitz domain `Ω ⊆ ℝ^d` is atomless. -/
theorem isAtomless_euclideanSurfaceMeasure_restrict {d : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    IsAtomless ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) := by
  let μΓ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt
  have _ : IsFiniteMeasure μΓ := ⟨bdryRestrictMeasure_lt_top' hΩ Γt⟩
  have hdim_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  have _ : NullSingletonClass (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) :=
    Measure.nullSingletonClass_hausdorff (X := EuclideanSpace ℝ (Fin d)) (hd := hdim_pos)
  have _ : NullSingletonClass μΓ := ⟨fun x ↦ le_zero_iff.mp <| calc
    μΓ {x} ≤ euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) {x} :=
        Measure.restrict_apply_le Γt {x}
    _ = μHE[d - 1] ({x} ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        euclideanSurfaceMeasure_apply _ (measurableSet_singleton x)
    _ ≤ μHE[d - 1] {x} := measure_mono inter_subset_left
    _ = 0 := by rw [Measure.euclideanHausdorffMeasure_eq_zero_iff]; exact measure_singleton x⟩
  exact isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- When `1 < d` and `Γt` has positive surface measure, `TractionL2 Ω Γt` is
infinite-dimensional. -/
theorem not_finiteDimensional_tractionL2 {d : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γt : Set (EuclideanSpace ℝ (Fin d))}
    (hΓpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γt) :
    ¬ FiniteDimensional ℝ (TractionL2 Ω Γt) := by
  let μΓ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt
  have _ : IsAtomless μΓ := isAtomless_euclideanSurfaceMeasure_restrict hd hΩ Γt
  have _ : NeZero μΓ := ⟨fun h0 ↦ hΓpos.ne' (by
    rw [← Measure.restrict_apply_univ (μ := euclideanSurfaceMeasure _) Γt]
    change μΓ univ = 0
    simp [h0])⟩
  have hinf : ¬ FiniteDimensional ℝ (Lp ℝ 2 μΓ) :=
    PaperLib.MeasureTheory.not_finiteDimensional_lp_two_of_isAtomless ℝ
  intro hfd
  have _ : FiniteDimensional ℝ (PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μΓ)) := hfd
  let i₀ : Fin d := ⟨0, by omega⟩
  let P : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μΓ) →L[ℝ] Lp ℝ 2 μΓ := PiLp.proj 2 _ i₀
  have hsurj : Function.Surjective P.toLinearMap := fun y ↦
    ⟨WithLp.toLp 2 (fun _ : Fin d ↦ y), rfl⟩
  exact hinf (FiniteDimensional.of_surjective _ hsurj)

/-- Finite-dimensional constraint operator `𝒞 : TractionL2 →L[ℝ] ℝ^d × ℝ^{d(d-1)/2} × ℝ × ℝ`
evaluating total force, total moment, and axial forces on `Γt_top` and `Γt_bot`, so that
`ker 𝒞 = 𝒯₀` (`hedm_strain_recovery.tex:118`). -/
def tractionConstraintOp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    TractionL2 Ω (Γt_top ∪ Γt_bot) →L[ℝ]
      ((Fin d → ℝ) × ({p : Fin d × Fin d // p.1 < p.2} → ℝ) × ℝ × ℝ) :=
  let Γt := Γt_top ∪ Γt_bot
  (ContinuousLinearMap.pi fun i : Fin d ↦ tractionForceFunctionalL hΩ Γt i).prod
    ((ContinuousLinearMap.pi fun p : {p : Fin d × Fin d // p.1 < p.2} ↦
        tractionMomentFunctionalL hΩ Γt p.1.1 p.1.2).prod
      ((axialForceFunctionalL hΩ Γt Γt_top hTop e).prod
        (axialForceFunctionalL hΩ Γt Γt_bot hBot e)))

/-- Definitional evaluation of `tractionConstraintOp`. -/
theorem tractionConstraintOp_apply {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    tractionConstraintOp hΩ Γt_top Γt_bot hTop hBot e t =
      ((fun i : Fin d ↦ tractionForceFunctionalL hΩ (Γt_top ∪ Γt_bot) i t),
       (fun p : {p : Fin d × Fin d // p.1 < p.2} ↦
         tractionMomentFunctionalL hΩ (Γt_top ∪ Γt_bot) p.1.1 p.1.2 t),
       axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e t,
       axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e t) := by
  dsimp only [tractionConstraintOp]
  rfl

/-- The kernel of `tractionConstraintOp` equals `zeroForceTractionSubmodule` (`𝒯₀ = ker 𝒞`). -/
theorem ker_tractionConstraintOp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (tractionConstraintOp hΩ Γt_top Γt_bot hTop hBot e).toLinearMap =
      zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e := by
  ext t
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, tractionConstraintOp_apply,
    mem_zeroForceTractionSubmodule_iff, mem_equilibratedTractionSubmodule_iff]
  simp only [Prod.mk_eq_zero, funext_iff, Pi.zero_apply, Prod.forall, Subtype.forall,
    tractionForceFunctionalL_apply, tractionMomentFunctionalL_apply, and_assoc]

/-- Combined forward and constraint operator `ℒ̃ t = (ℒ t, 𝒞 t)` mapping `L^2(∂_t Ω; ℝ^d)` into
a finite-dimensional Euclidean product (`hedm_strain_recovery.tex:118`). -/
def zeroForceKernelCombinedOp {d Ng : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) :
    TractionL2 Ω (Γt_top ∪ Γt_bot) →L[ℝ]
      ((Fin Ng → Matrix (Fin d) (Fin d) ℝ) ×
        ((Fin d → ℝ) × ({p : Fin d × Fin d // p.1 < p.2} → ℝ) × ℝ × ℝ)) :=
  (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains).prod
    (tractionConstraintOp hΩ Γt_top Γt_bot hTop hBot e)

/-- Definitional evaluation of `zeroForceKernelCombinedOp`. -/
theorem zeroForceKernelCombinedOp_apply {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    zeroForceKernelCombinedOp hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains t =
      (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t,
       tractionConstraintOp hΩ Γt_top Γt_bot hTop hBot e t) := by
  dsimp only [zeroForceKernelCombinedOp]; rfl

/-- The kernel of `zeroForceKernelCombinedOp` equals `𝒯₀ ∩ ker ℒ`. -/
theorem ker_zeroForceKernelCombinedOp {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) :
    LinearMap.ker
        (zeroForceKernelCombinedOp hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains
          hgrains).toLinearMap =
      zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓
        LinearMap.ker
          (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains).toLinearMap := by
  ext t
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, zeroForceKernelCombinedOp_apply,
    Prod.mk_eq_zero, Submodule.mem_inf, ← ker_tractionConstraintOp hΩ Γt_top Γt_bot hTop hBot e,
    LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, and_comm]

private lemma not_finiteDimensional_ker_of_finiteDimensional_codomain
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (hE : ¬ FiniteDimensional ℝ E) [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) :
    ¬ FiniteDimensional ℝ (LinearMap.ker T) := by
  intro _
  have _ : FiniteDimensional ℝ (LinearMap.range T) := inferInstance
  have _ : FiniteDimensional ℝ (E ⧸ LinearMap.ker T) :=
    Module.Finite.equiv T.quotKerEquivRange.symm
  exact hE (Module.Finite.of_submodule_quotient (LinearMap.ker T))

/-- When `1 < d` and `∂_t Ω = Γt_top ∪ Γt_bot` has positive surface measure, the space of
kernel fields `𝒯₀ ∩ ker ℒ` is infinite-dimensional (`hedm_strain_recovery.tex:116-119`). -/
theorem not_finiteDimensional_zeroForce_ker_forwardStrainOp {d Ng : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (hΓpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γt_top ∪ Γt_bot))
    (e : EuclideanSpace ℝ (Fin d)) (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) :
    ¬ FiniteDimensional ℝ
      ↥(zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓
        LinearMap.ker
          (forwardStrainOp (Nat.zero_lt_of_lt hd) hΩ hconn C (Γt_top ∪ Γt_bot) grains
            hgrains).toLinearMap) := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  rw [← ker_zeroForceKernelCombinedOp hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains]
  exact not_finiteDimensional_ker_of_finiteDimensional_codomain
    (not_finiteDimensional_tractionL2 hd hΩ hΓpos)
    (zeroForceKernelCombinedOp hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e grains
      hgrains).toLinearMap

/-- Existence of a nonzero kernel field `k ∈ 𝒯₀ ∩ ker ℒ`. -/
theorem exists_ne_zero_mem_zeroForce_ker_forwardStrainOp {d Ng : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (hΓpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γt_top ∪ Γt_bot))
    (e : EuclideanSpace ℝ (Fin d)) (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) :
    ∃ k ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓
        LinearMap.ker
          (forwardStrainOp (Nat.zero_lt_of_lt hd) hΩ hconn C (Γt_top ∪ Γt_bot) grains
            hgrains).toLinearMap,
      k ≠ 0 := by
  by_contra hall
  push Not at hall
  let K := zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓
    LinearMap.ker
      (forwardStrainOp (Nat.zero_lt_of_lt hd) hΩ hconn C (Γt_top ∪ Γt_bot) grains
        hgrains).toLinearMap
  have _ : Subsingleton ↥K :=
    ⟨fun a b ↦ Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
  have hfd : FiniteDimensional ℝ ↥K :=
    FiniteDimensional.of_surjective (0 : ℝ →ₗ[ℝ] ↥K) fun x ↦ ⟨0, Subsingleton.elim _ _⟩
  exact not_finiteDimensional_zeroForce_ker_forwardStrainOp hd hΩ hconn C Γt_top Γt_bot
    hTop hBot hΓpos e grains hgrains hfd

end KernelFields

/-! ### 2. Theorem 1: Zero or Infinite Solutions -/

section ZeroOrInfiniteTheorem

/-- The set of admissible boundary tractions `t ∈ 𝒯_F` inducing grain-averaged strains `E`
(`ℒ t = E`, `hedm_strain_recovery.tex:116`). -/
def continuousAdmissibleTractionsFor {d Ng : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) : Set (TractionL2 Ω (Γt_top ∪ Γt_bot)) :=
  {t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F |
    forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t = E}

@[simp]
theorem mem_continuousAdmissibleTractionsFor_iff {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    {hTop : MeasurableSet Γt_top} {hBot : MeasurableSet Γt_bot} {e : EuclideanSpace ℝ (Fin d)}
    {grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d))}
    {hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)}
    {F : ℝ} {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ} (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    t ∈ continuousAdmissibleTractionsFor hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains F
        E ↔
      t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F ∧
        forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t = E := by
  rfl

/-- The set of displacement fields `u ∈ H¹(Ω; ℝ^d)` consistent with axial load `F`,
grain-averaged strains `E`, and the elasticity equations `(\ref{eq:elas})`
(`hedm_strain_recovery.tex:98-114`). -/
def continuousAdmissibleDisplacements {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) : Set (SobolevH1Vec Ω) :=
  {u : SobolevH1Vec Ω |
    ∃ t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F,
      u = elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t ∧
      grainAvgOp (isBounded_of_isBoundedLipschitzDomain hΩ) grains hgrains u = E}

@[simp]
theorem mem_continuousAdmissibleDisplacements_iff {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    {hTop : MeasurableSet Γt_top} {hBot : MeasurableSet Γt_bot} {e : EuclideanSpace ℝ (Fin d)}
    {grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d))}
    {hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)}
    {F : ℝ} {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ} (u : SobolevH1Vec Ω) :
    u ∈ continuousAdmissibleDisplacements hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains
        F E ↔
      ∃ t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F,
        u = elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t ∧
        grainAvgOp (isBounded_of_isBoundedLipschitzDomain hΩ) grains hgrains u = E := by
  rfl

/-- Membership in `continuousAdmissibleDisplacements` is equivalent to satisfying the rigid-body
constraint `(\ref{eq:elas_constraint})`, the full weak Neumann elasticity equations
`(\ref{eq:elas})` for some `t ∈ 𝒯_F`, and the grain-averaging equation `(\ref{eq:ave})`. -/
theorem mem_continuousAdmissibleDisplacements_iff_weak {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) (u : SobolevH1Vec Ω) :
    u ∈ continuousAdmissibleDisplacements hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains
        F E ↔
      u ∈ rigidBodyFreeSubmodule (isBounded_of_isBoundedLipschitzDomain hΩ) ∧
      (∃ t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F,
        ∀ v : SobolevH1Vec Ω,
          heteroElasticBilin C u v = tractionPairingL hd hΩ (Γt_top ∪ Γt_bot) t v) ∧
      grainAvgOp (isBounded_of_isBoundedLipschitzDomain hΩ) grains hgrains u = E := by
  constructor
  · rintro ⟨t, ht, rfl, havg⟩
    have hte := admissibleTractionSet_subset_equilibrated hΩ Γt_top Γt_bot hTop hBot e F ht
    refine ⟨elasticSolutionOp_mem_rigidBodyFreeSubmodule hd hΩ hconn C _ t,
      ⟨t, ht, fun v ↦ elasticSolutionOp_weak_full hd hΩ hconn C _ hte v⟩, havg⟩
  · rintro ⟨hu_rig, ⟨t, ht, hweak⟩, havg⟩
    have hte := admissibleTractionSet_subset_equilibrated hΩ Γt_top Γt_bot hTop hBot e F ht
    refine ⟨t, ht, ?_, havg⟩
    let uRig : RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) := ⟨u, hu_rig⟩
    let sRig : RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) :=
      ⟨elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t,
        elasticSolutionOp_mem_rigidBodyFreeSubmodule hd hΩ hconn C _ t⟩
    obtain ⟨c, hc, hle⟩ := isCoercive_rigidElasticBilin hd hΩ hconn C
    have hdiff_zero :
        rigidElasticBilin (isBounded_of_isBoundedLipschitzDomain hΩ) C (uRig - sRig)
          (uRig - sRig) = 0 := by
      rw [rigidElasticBilin_apply, Submodule.coe_sub]
      have hsweak : ∀ v : SobolevH1Vec Ω,
          heteroElasticBilin C sRig.1 v = tractionPairingL hd hΩ (Γt_top ∪ Γt_bot) t v :=
        fun v ↦ elasticSolutionOp_weak_full hd hΩ hconn C _ hte v
      have h1 : heteroElasticBilin C (uRig.1 - sRig.1) (uRig.1 - sRig.1) =
          heteroElasticBilin C uRig.1 (uRig.1 - sRig.1) -
            heteroElasticBilin C sRig.1 (uRig.1 - sRig.1) :=
        map_sub ((heteroElasticBilin C).flip (uRig.1 - sRig.1)) uRig.1 sRig.1
      rw [h1, hweak (uRig.1 - sRig.1), hsweak (uRig.1 - sRig.1), sub_self]
    have hnorm_sq_le : c * ‖uRig - sRig‖ ^ 2 ≤ 0 := by
      calc c * ‖uRig - sRig‖ ^ 2 = c * ‖uRig - sRig‖ * ‖uRig - sRig‖ := by ring
        _ ≤ rigidElasticBilin (isBounded_of_isBoundedLipschitzDomain hΩ) C
              (uRig - sRig) (uRig - sRig) := hle (uRig - sRig)
        _ = 0 := hdiff_zero
    have hnorm_zero : ‖uRig - sRig‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hnorm_sq_le hc) (sq_nonneg _))
    exact congrArg Subtype.val (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero))

/-- Perturbing a solution in `continuousAdmissibleTractionsFor` by any scalar multiple of a
kernel field `k ∈ 𝒯₀ ∩ ker ℒ` remains a solution. -/
theorem add_smul_mem_continuousAdmissibleTractionsFor {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    {hTop : MeasurableSet Γt_top} {hBot : MeasurableSet Γt_bot}
    {e : EuclideanSpace ℝ (Fin d)}
    {grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d))}
    {hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)}
    {F : ℝ} {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ}
    {t₀ k : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht₀ : t₀ ∈ continuousAdmissibleTractionsFor hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains
      hgrains F E)
    (hk : k ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓
      LinearMap.ker (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains).toLinearMap)
    (r : ℝ) :
    t₀ + r • k ∈ continuousAdmissibleTractionsFor hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains
      hgrains F E := by
  refine ⟨add_mem_admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F ht₀.1
    (Submodule.smul_mem _ r hk.1), ?_⟩
  have hk_ker : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains k = 0 := hk.2
  rw [map_add, map_smul, hk_ker, smul_zero, add_zero]
  exact ht₀.2

/-- **Theorem 1 (`\label{th:0inf}`, `hedm_strain_recovery.tex:98-121`)**: When `1 < d` and
`∂_t Ω = Γt_top ∪ Γt_bot` has positive surface measure, both the admissible traction solution set
and the admissible displacement solution set for any `(F, E)` are either empty or infinite. -/
theorem continuous_zero_or_infinite_solutions {d Ng : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (hΓpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γt_top ∪ Γt_bot))
    (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) :
    (continuousAdmissibleTractionsFor (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop hBot
        e grains hgrains F E = ∅ ∨
      (continuousAdmissibleTractionsFor (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop hBot
        e grains hgrains F E).Infinite) ∧
    (continuousAdmissibleDisplacements (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop hBot
        e grains hgrains F E = ∅ ∨
      (continuousAdmissibleDisplacements (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop hBot
        e grains hgrains F E).Infinite) := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  by_cases hne : (continuousAdmissibleTractionsFor hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e
      grains hgrains F E).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨k, hk, hk0⟩ := exists_ne_zero_mem_zeroForce_ker_forwardStrainOp hd hΩ hconn C
      Γt_top Γt_bot hTop hBot hΓpos e grains hgrains
    have htr_inj : Function.Injective (fun r : ℝ ↦ t₀ + r • k) := fun r₁ r₂ hr ↦
      smul_left_injective ℝ hk0 (add_left_cancel hr)
    have htr_sub : Set.range (fun r : ℝ ↦ t₀ + r • k) ⊆
        continuousAdmissibleTractionsFor hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e grains
          hgrains F E := by
      rintro _ ⟨r, rfl⟩
      exact add_smul_mem_continuousAdmissibleTractionsFor hd0 hΩ hconn C ht₀ hk r
    have htr_inf : (continuousAdmissibleTractionsFor hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e
        grains hgrains F E).Infinite :=
      (Set.infinite_range_of_injective htr_inj).mono htr_sub
    let φ : ℝ → SobolevH1Vec Ω :=
      fun r ↦ elasticSolutionOp hd0 hΩ hconn C (Γt_top ∪ Γt_bot) (t₀ + r • k)
    have hS_inj : Function.Injective φ := fun r₁ r₂ hr ↦ by
      have hm₁ := admissibleTractionSet_subset_equilibrated hΩ Γt_top Γt_bot hTop hBot e F
        (add_smul_mem_continuousAdmissibleTractionsFor hd0 hΩ hconn C ht₀ hk r₁).1
      have hm₂ := admissibleTractionSet_subset_equilibrated hΩ Γt_top Γt_bot hTop hBot e F
        (add_smul_mem_continuousAdmissibleTractionsFor hd0 hΩ hconn C ht₀ hk r₂).1
      have heq := injective_elasticSolutionOp hd0 hΩ hconn C (Γt_top ∪ Γt_bot)
        (a₁ := ⟨t₀ + r₁ • k, hm₁⟩) (a₂ := ⟨t₀ + r₂ • k, hm₂⟩) hr
      exact htr_inj (congrArg Subtype.val heq)
    have hdisp_sub : Set.range φ ⊆
        continuousAdmissibleDisplacements hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e grains
          hgrains F E := by
      rintro _ ⟨r, rfl⟩
      have hm := add_smul_mem_continuousAdmissibleTractionsFor hd0 hΩ hconn C ht₀ hk r
      exact ⟨t₀ + r • k, hm.1, rfl, by rw [← forwardStrainOp_apply]; exact hm.2⟩
    exact ⟨Or.inr htr_inf, Or.inr ((Set.infinite_range_of_injective hS_inj).mono hdisp_sub)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨Or.inl hne, Or.inl ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨t, ht, rfl, havg⟩
    have hmem : t ∈ continuousAdmissibleTractionsFor hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e
        grains hgrains F E := ⟨ht, by rw [forwardStrainOp_apply]; exact havg⟩
    rw [hne] at hmem
    exact hmem

end ZeroOrInfiniteTheorem

/-! ### 3. Hydrostatic Non-Existence Counterexample (`hedm_strain_recovery.tex:120`) -/

section HydrostaticCounterexample

private lemma crystalAxisStiffness_eq_walpole_lame {d : ℕ} (Y ν : ℝ) :
    crystalAxisStiffness (d := d) Y ν 0 =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) • Elasticity.outerProd 1 1 +
        (Y / (1 + ν)) • Elasticity.symmIdentity := by
  funext i j k l
  simp only [crystalAxisStiffness_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Elasticity.outerProd_apply, Elasticity.symmIdentity_apply, zero_mul, add_zero,
    div_eq_mul_inv, mul_inv]
  ring

private lemma frobenius_one_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪(1 : Matrix (Fin d) (Fin d) ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma mat_inner_smul_right {ι : Type*} [Fintype ι] (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma quad_crystalAxis_iso {d : ℕ} (Y ν : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      crystalAxisStiffness Y ν 0 i j k l * A i j * B k l =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * A.trace * B.trace +
        (Y / (1 + ν)) * ⟪A, Matrix.infinitesimalStrain B⟫_ℝ := by
  have h1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        crystalAxisStiffness Y ν 0 i j k l * A i j * B k l =
      ⟪A, Elasticity.applyMatrix (crystalAxisStiffness (d := d) Y ν 0) B⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Elasticity.applyMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, crystalAxisStiffness_eq_walpole_lame, Elasticity.applyMatrix_add_left,
    Elasticity.applyMatrix_smul_left, Elasticity.applyMatrix_smul_left,
    Elasticity.applyMatrix_outerProd, Elasticity.applyMatrix_symmIdentity, frobenius_one_left,
    inner_add_right, mat_inner_smul_right, mat_inner_smul_right, mat_inner_smul_right,
    real_inner_comm, frobenius_one_left]
  ring

/-- Homogeneous isotropic elasticity tensor field built directly from `crystalAxisStiffness Y ν 0`
for Young's modulus `Y > 0` and Poisson's ratio `0 ≤ ν < 1/2` (`hedm_strain_recovery.tex:120`). -/
def isotropicCrystalField (d : ℕ) (Y ν : ℝ) (hY : 0 < Y) (hν0 : 0 ≤ ν)
    (hνhalf : ν < 1 / 2) : ElasticityTensorField d where
  tensor _ := crystalAxisStiffness Y ν 0
  measurable _ _ _ _ := measurable_const
  symm _ := Elasticity.isHookeTensor_iff.mp (isHookeTensor_crystalAxisStiffness Y ν 0)
  upperBound := |((Y * ν) / ((1 + ν) * (1 - 2 * ν)))| + Y / (1 + ν) + 1
  upperBound_pos := by
    have h1p : 0 < 1 + ν := by linarith
    have hmu : 0 < Y / (1 + ν) := div_pos hY h1p
    positivity
  bound_le _ i j k l := by
    let lam := (Y * ν) / ((1 + ν) * (1 - 2 * ν))
    let G := Y / (2 * (1 + ν))
    have hG_pos : 0 < G := div_pos hY (by linarith)
    have hmul_one (a b c e : Fin d) :
        |(1 : Matrix (Fin d) (Fin d) ℝ) a b * (1 : Matrix (Fin d) (Fin d) ℝ) c e| ≤ 1 := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> norm_num
    have h2G : 2 * G = Y / (1 + ν) := by
      have h1p : 1 + ν ≠ 0 := by linarith
      dsimp only [G]; field_simp [h1p]
    rw [crystalAxisStiffness_apply, zero_mul, add_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul G, abs_of_pos hG_pos]
    have h1 := hmul_one i j k l
    have h2 : |(1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
        (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hmul_one i k j l, hmul_one i l j k])
    nlinarith [abs_nonneg lam, h1, h2]
  coerciveConst := Y / (1 + ν)
  coerciveConst_pos := div_pos hY (by linarith)
  coercive_le _ ε hε := by
    rw [quad_crystalAxis_iso, Matrix.infinitesimalStrain_eq_self_of_isSymm hε,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hsq : ∑ i : Fin d, ∑ j : Fin d, ε i j * ε i j =
        ∑ i : Fin d, ∑ j : Fin d, (ε i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hlam : 0 ≤ (Y * ν) / ((1 + ν) * (1 - 2 * ν)) :=
      div_nonneg (mul_nonneg hY.le hν0) (mul_pos (by linarith) (by linarith)).le
    rw [hsq]
    nlinarith [sq_nonneg ε.trace]

@[simp]
theorem isotropicCrystalField_tensor (d : ℕ) (Y ν : ℝ) (hY : 0 < Y) (hν0 : 0 ≤ ν)
    (hνhalf : ν < 1 / 2) (x : EuclideanSpace ℝ (Fin d)) :
    (isotropicCrystalField d Y ν hY hν0 hνhalf).tensor x = crystalAxisStiffness Y ν 0 := by
  rfl

private def axialCoordW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : Fin d) : W1p volume Ω 2 :=
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x k
  let gVec : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  let hmem : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine MemLp.mono' (memLp_const (max R 0))
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have h1 := hR hx; rw [mem_closedBall_zero_iff] at h1
    rw [Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x k).trans (h1.trans (le_max_left R 0))
  W1p.mk (hmem.toLp f) (Lp.const 2 _ gVec) <| by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
    have hfderiv : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt f L x :=
      fun x ↦ L.hasFDerivAt
    have hL_eq : L = innerSL ℝ gVec := by
      ext v
      simp [L, gVec, EuclideanSpace.inner_single_left]
    have hloc : LocallyIntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ f x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
      rw [show (fun x ↦ fderiv ℝ f x) = fun _ ↦ L from funext fun x ↦ (hfderiv x).fderiv]
      exact locallyIntegrableOn_const L
    refine ((hasWeakFDerivOn_of_differentiableOn hloc
        fun x _ ↦ (hfderiv x).differentiableAt).congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) gVec] with x hx
    rw [(hfderiv x).fderiv, hL_eq, hx]
    rfl

private def axialExtH1Vec {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : Fin d) : SobolevH1Vec Ω :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ W1p volume Ω 2) k (axialCoordW1p hb k))

private lemma axialExtH1Vec_coord {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k i : Fin d) :
    axialExtH1Vec hb k i = if i = k then axialCoordW1p hb k else 0 := by
  change Pi.single (M := fun _ : Fin d ↦ W1p volume Ω 2) k (axialCoordW1p hb k) i = _
  rw [Pi.single_apply]

private lemma sobolevSymmStrainL_axialExtH1Vec_ae {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k i j : Fin d) :
    (sobolevSymmStrainL (axialExtH1Vec hb k) i j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ if i = k ∧ j = k then 1 else 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hderiv (p q : Fin d) :
      (w1pPartialDerivL q (axialExtH1Vec hb k p) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun _ ↦ if p = k ∧ q = k then 1 else 0 := by
    rw [axialExtH1Vec_coord hb k p]
    by_cases hpk : p = k
    · subst hpk
      simp only [↓reduceIte, true_and]
      have hg_ae :
          (W1p.gradient (axialCoordW1p hb p) :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun _ ↦ EuclideanSpace.single p (1 : ℝ) := by
        dsimp only [axialCoordW1p]
        rw [W1p.gradient_mk]
        exact Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) _
      filter_upwards [w1pPartialDerivL_apply_ae q (axialCoordW1p hb p), hg_ae] with x hx1 hx2
      rw [hx1, hx2, EuclideanSpace.inner_single_right, PiLp.single_apply]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    · simp only [hpk, ↓reduceIte, false_and, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  rw [sobolevSymmStrainL_apply]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (w1pPartialDerivL j (axialExtH1Vec hb k i) + w1pPartialDerivL i (axialExtH1Vec hb k j)),
    Lp.coeFn_add (w1pPartialDerivL j (axialExtH1Vec hb k i))
      (w1pPartialDerivL i (axialExtH1Vec hb k j)),
    hderiv i j, hderiv j i] with x h1 h2 hij hji
  change ((1 / 2 : ℝ) •
    (w1pPartialDerivL j (axialExtH1Vec hb k i) + w1pPartialDerivL i (axialExtH1Vec hb k j))) x = _
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, hij, hji, smul_eq_mul]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]; ring

private lemma quad_crystalAxis_single {d : ℕ} (Y ν : ℝ) (A : Fin d → Fin d → ℝ) (k : Fin d) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
      crystalAxisStiffness Y ν 0 i j a b * A i j * (if a = k ∧ b = k then 1 else 0) =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * (∑ i : Fin d, A i i) +
        (Y / (1 + ν)) * A k k := by
  have hsum_ab (i j : Fin d) :
      (∑ a : Fin d, ∑ b : Fin d,
        crystalAxisStiffness Y ν 0 i j a b * A i j * (if a = k ∧ b = k then 1 else 0)) =
      crystalAxisStiffness Y ν 0 i j k k * A i j := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro a _ hak; exact Finset.sum_eq_zero fun b _ ↦ by simp [hak]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hterm (i j : Fin d) :
      crystalAxisStiffness Y ν 0 i j k k * A i j =
        ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * (if i = j then A i j else 0) +
          (Y / (1 + ν)) * (if i = k ∧ j = k then A i j else 0) := by
    simp only [crystalAxisStiffness_apply, zero_mul, add_zero, Matrix.one_apply]
    by_cases hik : i = k
    · subst i
      by_cases hjk : j = k
      · subst j; simp [div_eq_mul_inv]; ring
      · simp [Ne.symm hjk, hjk]
    · by_cases hij : i = j
      · subst j; simp [hik]
      · simp [hij, hik]
  simp_rw [hsum_ab, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · congr 1
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma heteroElasticBilin_iso_axialExtH1Vec {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Y ν : ℝ} (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2)
    (u : SobolevH1Vec Ω) (k : Fin d) :
    heteroElasticBilin (isotropicCrystalField d Y ν hY hν0 hνhalf) u (axialExtH1Vec hb k) =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) *
          (∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevSymmStrainL u i i x) +
        (Y / (1 + ν)) *
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevSymmStrainL u k k x := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let v := axialExtH1Vec hb k
  rw [heteroElasticBilin_apply]
  have hv_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ a b : Fin d,
        (sobolevSymmStrainL v a b : EuclideanSpace ℝ (Fin d) → ℝ) x =
          if a = k ∧ b = k then 1 else 0 := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b
    exact sobolevSymmStrainL_axialExtH1Vec_ae hb k a b
  have hint_ae :
      (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        (isotropicCrystalField d Y ν hY hν0 hνhalf).tensor x i j a b *
          (sobolevSymmStrainL u i j x) * (sobolevSymmStrainL v a b x)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦
        ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * (∑ i : Fin d, sobolevSymmStrainL u i i x) +
        (Y / (1 + ν)) * sobolevSymmStrainL u k k x := by
    filter_upwards [hv_ae] with x hx
    simp only [isotropicCrystalField_tensor, hx]
    exact quad_crystalAxis_single Y ν (fun i j ↦ sobolevSymmStrainL u i j x) k
  rw [integral_congr_ae hint_ae]
  have hint_ii (i : Fin d) :
      IntegrableOn (fun x ↦ (sobolevSymmStrainL u i i : EuclideanSpace ℝ (Fin d) → ℝ) x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (Lp.memLp (sobolevSymmStrainL u i i)).integrable one_le_two
  have hint_sum :
      IntegrableOn (fun x ↦ ∑ i : Fin d,
          (sobolevSymmStrainL u i i : EuclideanSpace ℝ (Fin d) → ℝ) x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrable_finset_sum_aux Finset.univ _ fun i _ ↦ hint_ii i
  rw [integral_add (hint_sum.const_mul _) ((hint_ii k).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finset_sum_aux Finset.univ _ fun i _ ↦ hint_ii i]

/-- **Axial-load compatibility identity (`hedm_strain_recovery.tex:120`)**: for a single-grain
homogeneous isotropic body (`Ng = 1`, `Ω ⊆ grains 0`, Young's modulus `Y > 0`, Poisson's ratio
`0 ≤ ν < 1/2`) loaded on disjoint boundary patches `Γt_top ⊆ {x k = zTop}` and
`Γt_bot ⊆ {x k = zBot}` along coordinate axis `e = EuclideanSpace.single k 1`, every admissible
solution `t ∈ continuousAdmissibleTractionsFor` satisfies
`(zTop - zBot) * F = λ tr(E 0) + (Y / (1 + ν)) E 0 k k`. -/
theorem isotropic_axial_compatibility {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Y ν : ℝ} (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    (hDisj : Disjoint Γt_top Γt_bot)
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (k : Fin d) {zTop zBot : ℝ}
    (hTop_plane : Γt_top ⊆ {x | x k = zTop})
    (hBot_plane : Γt_bot ⊆ {x | x k = zBot})
    (grains : Fin 1 → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin 1, MeasurableSet (grains g))
    (hsub_grain : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ grains 0)
    (F : ℝ) (E : Fin 1 → Matrix (Fin d) (Fin d) ℝ)
    {t : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht : t ∈ continuousAdmissibleTractionsFor hd hΩ hconn
      (isotropicCrystalField d Y ν hY hν0 hνhalf)
      Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains F E) :
    (zTop - zBot) * F =
      ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) * (E 0).trace + (Y / (1 + ν)) * E 0 k k := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  let C := isotropicCrystalField d Y ν hY hν0 hνhalf
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let v := axialExtH1Vec hb k
  have hweak := elasticSolutionOp_weak_full hd hΩ hconn C (Γt_top ∪ Γt_bot)
    (admissibleTractionSet_subset_equilibrated hΩ Γt_top Γt_bot hTop hBot e F ht.1) v
  have hlhs := heteroElasticBilin_iso_axialExtH1Vec hb hY hν0 hνhalf
    (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t) k
  have hint_eq (i j : Fin d) :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevSymmStrainL (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t) i j x) =
        E 0 i j := by
    have hE := congrFun (congrFun (congrFun ht.2 0) i) j
    rw [forwardStrainOp_apply, grainAvgOp_apply, grainAvgEntryL_apply,
      inter_eq_left.mpr hsub_grain] at hE
    exact hE
  simp_rw [hint_eq] at hlhs
  have htr_eq : (∑ i : Fin d, E 0 i i) = (E 0).trace := rfl
  rw [htr_eq] at hlhs
  have hrhs : tractionPairingL hd hΩ (Γt_top ∪ Γt_bot) t v = (zTop - zBot) * F := by
    rw [tractionPairingL_apply]
    have hsingle (i : Fin d) :
        ⟪t i, partialBoundaryTraceL hd hΩ (Γt_top ∪ Γt_bot) (v i)⟫_ℝ =
          if i = k then ⟪t k, partialBoundaryTraceL hd hΩ (Γt_top ∪ Γt_bot) (axialCoordW1p hb k)⟫_ℝ
          else 0 := by
      change ⟪t i, partialBoundaryTraceL hd hΩ (Γt_top ∪ Γt_bot) (axialExtH1Vec hb k i)⟫_ℝ = _
      rw [axialExtH1Vec_coord hb k i]
      split_ifs with hik
      · subst hik; rfl
      · rw [map_zero, inner_zero_right]
    simp_rw [hsingle]
    simp only [Finset.sum_ite_eq' Finset.univ k, Finset.mem_univ, ↓reduceIte, L2.inner_def]
    have hval_ae : W1p.value (axialCoordW1p hb k) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x : EuclideanSpace ℝ (Fin d) ↦ x k := by
      dsimp only [axialCoordW1p]; rw [W1p.value_mk]; exact MemLp.coeFn_toLp _
    have hfr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).continuousOn hval_ae
    have htr_ae :
        (partialBoundaryTraceL hd hΩ (Γt_top ∪ Γt_bot) (axialCoordW1p hb k) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[σ.restrict (Γt_top ∪ Γt_bot)]
          fun x ↦ x k := by
      filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ (Γt_top ∪ Γt_bot) (axialCoordW1p hb k),
        ae_restrict_of_ae hfr] with x h1 h2
      exact h1.trans h2
    have hcongr :
        (∫ x in Γt_top ∪ Γt_bot,
          ⟪(t k : EuclideanSpace ℝ (Fin d) → ℝ) x,
            (partialBoundaryTraceL hd hΩ (Γt_top ∪ Γt_bot) (axialCoordW1p hb k) :
              EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ ∂σ) =
        ∫ x in Γt_top ∪ Γt_bot, (t k : EuclideanSpace ℝ (Fin d) → ℝ) x * x k ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [htr_ae] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hint_k : IntegrableOn (fun x ↦ (t k : EuclideanSpace ℝ (Fin d) → ℝ) x * x k)
        (Γt_top ∪ Γt_bot) σ := by
      have hmem_k : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) 2
          (σ.restrict (Γt_top ∪ Γt_bot)) :=
        (Lp.memLp (partialBoundaryTraceL hd hΩ (Γt_top ∪ Γt_bot) (axialCoordW1p hb k))).ae_eq
          htr_ae
      exact (Lp.memLp (t k)).integrable_mul hmem_k
    rw [hcongr, setIntegral_union hDisj hBot (hint_k.mono_set subset_union_left)
      (hint_k.mono_set subset_union_right)]
    have htop_ae :
        (fun x ↦ (t k : EuclideanSpace ℝ (Fin d) → ℝ) x * x k) =ᵐ[σ.restrict Γt_top]
          fun x ↦ zTop * (t k : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      filter_upwards [ae_restrict_mem hTop] with x hx
      rw [hTop_plane hx, mul_comm]
    have hbot_ae :
        (fun x ↦ (t k : EuclideanSpace ℝ (Fin d) → ℝ) x * x k) =ᵐ[σ.restrict Γt_bot]
          fun x ↦ zBot * (t k : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      filter_upwards [ae_restrict_mem hBot] with x hx
      rw [hBot_plane hx, mul_comm]
    rw [integral_congr_ae htop_ae, integral_congr_ae hbot_ae, integral_const_mul,
      integral_const_mul]
    obtain ⟨_, htop_F, hbot_F⟩ :=
      (mem_admissibleTractionSet_iff hΩ Γt_top Γt_bot hTop hBot e F t).mp ht.1
    have hax_eq (Γ : Set (EuclideanSpace ℝ (Fin d))) (hΓ : MeasurableSet Γ) :
        axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γ hΓ e t =
          ∫ x in (Γt_top ∪ Γt_bot) ∩ Γ, (t k : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ := by
      rw [axialForceFunctionalL_apply, Finset.sum_eq_single k]
      · simp [e]; rfl
      · intro j _ hjk; simp [e, hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have htop_int : ∫ x in Γt_top, (t k : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ = F := by
      have h1 := hax_eq Γt_top hTop
      rw [Set.union_inter_cancel_left] at h1
      linarith [htop_F]
    have hbot_int : ∫ x in Γt_bot, (t k : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ = -F := by
      have h1 := hax_eq Γt_bot hBot
      rw [Set.union_inter_cancel_right] at h1
      linarith [hbot_F]
    rw [htop_int, hbot_int]; ring
  exact hrhs.symm.trans (hweak.symm.trans hlhs)

/-- **Hydrostatic non-existence under incompatible axial load (`hedm_strain_recovery.tex:120`)**:
when `E 0 = c • 1` and `(zTop - zBot) * F ≠ ((d : ℝ) * λ + Y / (1 + ν)) * c`, there are zero
admissible tractions and zero admissible displacements. -/
theorem not_exists_isotropic_hydrostatic_of_ne {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Y ν : ℝ} (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    (hDisj : Disjoint Γt_top Γt_bot)
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (k : Fin d) {zTop zBot : ℝ}
    (hTop_plane : Γt_top ⊆ {x | x k = zTop})
    (hBot_plane : Γt_bot ⊆ {x | x k = zBot})
    (grains : Fin 1 → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin 1, MeasurableSet (grains g))
    (hsub_grain : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ grains 0)
    (F c : ℝ) (E : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (hE : E 0 = c • 1)
    (hne : (zTop - zBot) * F ≠
      ((d : ℝ) * ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) + Y / (1 + ν)) * c) :
    continuousAdmissibleTractionsFor hd hΩ hconn
        (isotropicCrystalField d Y ν hY hν0 hνhalf)
        Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains F E = ∅ ∧
      continuousAdmissibleDisplacements hd hΩ hconn
        (isotropicCrystalField d Y ν hY hν0 hνhalf)
        Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains F E = ∅ := by
  have htr : continuousAdmissibleTractionsFor hd hΩ hconn
      (isotropicCrystalField d Y ν hY hν0 hνhalf)
      Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains F E = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    have hcomp := isotropic_axial_compatibility hd hΩ hconn hY hν0 hνhalf hDisj hTop hBot k
      hTop_plane hBot_plane grains hgrains hsub_grain F E ht
    rw [hE, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcomp
    exact hne (hcomp.trans (by ring))
  refine ⟨htr, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro u ⟨t, ht, rfl, havg⟩
  have hmem : t ∈ continuousAdmissibleTractionsFor hd hΩ hconn
      (isotropicCrystalField d Y ν hY hν0 hνhalf)
      Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains F E :=
    ⟨ht, by rw [forwardStrainOp_apply]; exact havg⟩
  rw [htr] at hmem
  exact hmem

private lemma iso_bulk_pos (d : ℕ) {Y ν : ℝ}
    (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2) :
    0 < (d : ℝ) * ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) + Y / (1 + ν) := by
  have h1p : 0 < 1 + ν := by linarith
  have hlam : 0 ≤ (Y * ν) / ((1 + ν) * (1 - 2 * ν)) :=
    div_nonneg (mul_nonneg hY.le hν0) (mul_pos h1p (by linarith)).le
  linarith [div_pos hY h1p, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hlam]

/-- Specialization of `not_exists_isotropic_hydrostatic_of_ne` at `F = 0` and `c ≠ 0`. -/
theorem not_exists_isotropic_hydrostatic_zero_force {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Y ν : ℝ} (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    (hDisj : Disjoint Γt_top Γt_bot)
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (k : Fin d) {zTop zBot : ℝ}
    (hTop_plane : Γt_top ⊆ {x | x k = zTop})
    (hBot_plane : Γt_bot ⊆ {x | x k = zBot})
    (grains : Fin 1 → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin 1, MeasurableSet (grains g))
    (hsub_grain : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ grains 0)
    {c : ℝ} (hc : c ≠ 0) (E : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (hE : E 0 = c • 1) :
    continuousAdmissibleTractionsFor hd hΩ hconn
        (isotropicCrystalField d Y ν hY hν0 hνhalf)
        Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains 0 E = ∅ ∧
      continuousAdmissibleDisplacements hd hΩ hconn
        (isotropicCrystalField d Y ν hY hν0 hνhalf)
        Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) grains hgrains 0 E = ∅ := by
  refine not_exists_isotropic_hydrostatic_of_ne hd hΩ hconn hY hν0 hνhalf hDisj hTop hBot k
    hTop_plane hBot_plane grains hgrains hsub_grain 0 c E hE ?_
  rw [mul_zero]
  exact (mul_ne_zero (iso_bulk_pos d hY hν0 hνhalf).ne' hc).symm

/-- For `1 < d` and any axial load `F`, no admissible traction with zero transverse components
(`∀ j ≠ k, t j = 0`) in a single-grain homogeneous isotropic body can yield a nonzero hydrostatic
grain-averaged strain `E 0 = c • 1` (`c ≠ 0`). -/
theorem not_exists_isotropic_hydrostatic_of_zero_transverse {d : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Y ν : ℝ} (hY : 0 < Y) (hν0 : 0 ≤ ν) (hνhalf : ν < 1 / 2)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (k : Fin d)
    (grains : Fin 1 → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin 1, MeasurableSet (grains g))
    (hsub_grain : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ grains 0)
    (F : ℝ) {c : ℝ} (hc : c ≠ 0)
    {t : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht : t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot (EuclideanSpace.single k 1) F)
    (htrans : ∀ j : Fin d, j ≠ k → t j = 0) :
    forwardStrainOp (Nat.zero_lt_of_lt hd) hΩ hconn
        (isotropicCrystalField d Y ν hY hν0 hνhalf)
        (Γt_top ∪ Γt_bot) grains hgrains t 0 ≠ c • 1 := by
  intro hE
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  obtain ⟨j, hjk⟩ : ∃ j : Fin d, j ≠ k := by
    by_cases hk0 : (k : ℕ) = 0
    · exact ⟨⟨1, hd⟩, fun h ↦
        Nat.one_ne_zero (by simpa [hk0] using congrArg Fin.val h)⟩
    · exact ⟨⟨0, hd0⟩, fun h ↦ hk0 (congrArg Fin.val h).symm⟩
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  let C := isotropicCrystalField d Y ν hY hν0 hνhalf
  let v := axialExtH1Vec hb j
  have hweak := elasticSolutionOp_weak_full hd0 hΩ hconn C (Γt_top ∪ Γt_bot)
    (admissibleTractionSet_subset_equilibrated hΩ Γt_top Γt_bot hTop hBot _ F ht) v
  have hpair_zero : tractionPairingL hd0 hΩ (Γt_top ∪ Γt_bot) t v = 0 := by
    rw [tractionPairingL_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ⟪t i, partialBoundaryTraceL hd0 hΩ (Γt_top ∪ Γt_bot) (axialExtH1Vec hb j i)⟫_ℝ = 0
    rw [axialExtH1Vec_coord hb j i]
    split_ifs with hij
    · subst hij; rw [htrans i hjk, inner_zero_left]
    · rw [map_zero, inner_zero_right]
  have hlhs := heteroElasticBilin_iso_axialExtH1Vec hb hY hν0 hνhalf
    (elasticSolutionOp hd0 hΩ hconn C (Γt_top ∪ Γt_bot) t) j
  have hint_eq (a b : Fin d) :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevSymmStrainL (elasticSolutionOp hd0 hΩ hconn C (Γt_top ∪ Γt_bot) t) a b x) =
        (c • (1 : Matrix (Fin d) (Fin d) ℝ)) a b := by
    have h1 := congrFun (congrFun hE a) b
    rw [forwardStrainOp_apply, grainAvgOp_apply, grainAvgEntryL_apply,
      inter_eq_left.mpr hsub_grain] at h1
    exact h1
  simp_rw [hint_eq] at hlhs
  have htr : (∑ i : Fin d, (c • (1 : Matrix (Fin d) (Fin d) ℝ)) i i) = (d : ℝ) * c := by
    simp [Matrix.smul_apply, smul_eq_mul]
  have hjj : (c • (1 : Matrix (Fin d) (Fin d) ℝ)) j j = c := by simp
  rw [htr, hjj] at hlhs
  have hzero : ((d : ℝ) * ((Y * ν) / ((1 + ν) * (1 - 2 * ν))) + Y / (1 + ν)) * c = 0 := by
    linarith [hweak.trans hpair_zero]
  exact mul_ne_zero (iso_bulk_pos d hY hν0 hνhalf).ne' hc hzero

end HydrostaticCounterexample

/-! ### 4. Remark 2: Least-Squares & Tikhonov -/

section RegularizedLeastSquares

/-- Squared `ℓ²` (Frobenius) norm on the grain-averaged strain array space
`Fin Ng → Matrix (Fin d) (Fin d) ℝ`. -/
def strainArrayNormSq {d Ng : ℕ} (A : Fin Ng → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ g : Fin Ng, ∑ i : Fin d, ∑ j : Fin d, (A g i j) ^ 2

theorem strainArrayNormSq_def {d Ng : ℕ} (A : Fin Ng → Matrix (Fin d) (Fin d) ℝ) :
    strainArrayNormSq A = ∑ g : Fin Ng, ∑ i : Fin d, ∑ j : Fin d, (A g i j) ^ 2 := by rfl

/-- Unregularized continuous least-squares misfit `‖ℒ t - E‖₂²` (`hedm_strain_recovery.tex:126`). -/
def unregularizedContinuousLsqObj {d Ng : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) : ℝ :=
  strainArrayNormSq (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t - E)

theorem unregularizedContinuousLsqObj_apply {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E t =
      strainArrayNormSq
        (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t - E) := by rfl

/-- Set of minimizers of the unregularized continuous least-squares problem over `t ∈ 𝒯_F`
(`hedm_strain_recovery.tex:125-128`). -/
def unregularizedContinuousLsqMinimizers {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot) (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) : Set (TractionL2 Ω (Γt_top ∪ Γt_bot)) :=
  {t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F |
    ∀ s ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F,
      unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E t ≤
        unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E s}

@[simp]
theorem mem_unregularizedContinuousLsqMinimizers_iff {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    {Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d))}
    {hTop : MeasurableSet Γt_top} {hBot : MeasurableSet Γt_bot} {e : EuclideanSpace ℝ (Fin d)}
    {grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d))}
    {hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)}
    {F : ℝ} {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ} (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    t ∈ unregularizedContinuousLsqMinimizers hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains
        hgrains F E ↔
      t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F ∧
        ∀ s ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F,
          unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E t ≤
            unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E s := by
  rfl

/-- Regularized continuous Tikhonov least-squares objective `‖ℒ t - E‖₂² + λ² ‖t‖₂²`
(`\ref{eq:regularized_continuous_lsq}`, `hedm_strain_recovery.tex:130`). -/
def regularizedContinuousLsqObj {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) : ℝ :=
  unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E t +
    lam ^ 2 * ‖t‖ ^ 2

theorem regularizedContinuousLsqObj_apply {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    regularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E lam t =
      unregularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E t +
        lam ^ 2 * ‖t‖ ^ 2 := by rfl

private def toStrainEucCLM (d Ng : ℕ) :
    (Fin Ng → Matrix (Fin d) (Fin d) ℝ) →L[ℝ] EuclideanSpace ℝ (Fin Ng × Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 fun q : Fin Ng × Fin d × Fin d ↦ A q.1 q.2.1 q.2.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma norm_sq_toStrainEucCLM (d Ng : ℕ) (A : Fin Ng → Matrix (Fin d) (Fin d) ℝ) :
    ‖toStrainEucCLM d Ng A‖ ^ 2 = strainArrayNormSq A := by
  dsimp only [toStrainEucCLM, strainArrayNormSq]
  change ‖WithLp.toLp 2 (fun q : Fin Ng × Fin d × Fin d ↦ A q.1 q.2.1 q.2.2)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Remark 2 (unregularized dichotomy, `hedm_strain_recovery.tex:125-128`)**: the unregularized
continuous least-squares problem has either zero or infinitely many minimizers when `1 < d` and
`∂_t Ω` has positive surface measure. -/
theorem unregularized_continuous_lsq_zero_or_infinite {d Ng : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (hΓpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γt_top ∪ Γt_bot))
    (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ) :
    unregularizedContinuousLsqMinimizers (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop
        hBot e grains hgrains F E = ∅ ∨
      (unregularizedContinuousLsqMinimizers (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop
        hBot e grains hgrains F E).Infinite := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  by_cases hne : (unregularizedContinuousLsqMinimizers hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e
      grains hgrains F E).Nonempty
  · right
    obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨k, hk, hk0⟩ := exists_ne_zero_mem_zeroForce_ker_forwardStrainOp hd hΩ hconn C
      Γt_top Γt_bot hTop hBot hΓpos e grains hgrains
    have hinj : Function.Injective (fun r : ℝ ↦ t₀ + r • k) := fun r₁ r₂ hr ↦
      smul_left_injective ℝ hk0 (add_left_cancel hr)
    have hsub : Set.range (fun r : ℝ ↦ t₀ + r • k) ⊆
        unregularizedContinuousLsqMinimizers hd0 hΩ hconn C Γt_top Γt_bot hTop hBot e grains
          hgrains F E := by
      rintro _ ⟨r, rfl⟩
      refine ⟨add_mem_admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F ht₀.1
        (Submodule.smul_mem _ r hk.1), fun s hs ↦ ?_⟩
      have hk_ker : forwardStrainOp hd0 hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains k = 0 := hk.2
      dsimp only [unregularizedContinuousLsqObj]
      rw [map_add, map_smul, hk_ker, smul_zero, add_zero]
      exact ht₀.2 s hs
    exact (Set.infinite_range_of_injective hinj).mono hsub
  · left; exact Set.not_nonempty_iff_eq_empty.mp hne

/-- Whenever `𝒯_F` is nonempty, the unregularized continuous least-squares problem attains its
minimum and admits infinitely many minimizers (`hedm_strain_recovery.tex:125-128`). -/
theorem unregularized_continuous_lsq_infinite_of_nonempty {d Ng : ℕ} (hd : 1 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (hΓpos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γt_top ∪ Γt_bot))
    (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ)
    (htF : (admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F).Nonempty) :
    (unregularizedContinuousLsqMinimizers (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop
      hBot e grains hgrains F E).Infinite := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  rcases unregularized_continuous_lsq_zero_or_infinite hd hΩ hconn C Γt_top Γt_bot hTop hBot
      hΓpos e grains hgrains F E with hemp | hinf
  · exfalso
    obtain ⟨tF, htF_mem⟩ := htF
    let L_euc := (toStrainEucCLM d Ng).comp
      (forwardStrainOp hd0 hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains)
    let E_euc := toStrainEucCLM d Ng E
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin Ng × Fin d × Fin d)) :=
      Submodule.map L_euc.toLinearMap (zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e)
    let y : EuclideanSpace ℝ (Fin Ng × Fin d × Fin d) := V.starProjection (E_euc - L_euc tF)
    obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ := Submodule.starProjection_apply_mem V (E_euc - L_euc tF)
    let tStar := tF + sStar
    have htStar_mem : tStar ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F :=
      add_mem_admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F htF_mem hsStar_mem
    have hmin : tStar ∈ unregularizedContinuousLsqMinimizers hd0 hΩ hconn C Γt_top Γt_bot hTop
        hBot e grains hgrains F E := by
      refine ⟨htStar_mem, fun s hs ↦ ?_⟩
      have hLdiff_mem : L_euc (s - tStar) ∈ V :=
        ⟨s - tStar, sub_mem_zeroForceTractionSubmodule_of_mem_admissibleTractionSet hΩ Γt_top
          Γt_bot hTop hBot e F hs htStar_mem, rfl⟩
      have horth : ⟪E_euc - L_euc tF - y, L_euc (s - tStar)⟫_ℝ = 0 :=
        Submodule.starProjection_inner_eq_zero (E_euc - L_euc tF) (L_euc (s - tStar)) hLdiff_mem
      have hres_orth : ⟪L_euc tStar - E_euc, L_euc (s - tStar)⟫_ℝ = 0 := by
        have hres_eq : L_euc tStar - E_euc = -(E_euc - L_euc tF - y) := by
          have : L_euc sStar = y := hsStar_eq
          dsimp only [tStar]; rw [map_add, this]; abel
        rw [hres_eq, inner_neg_left, horth, neg_zero]
      have hsplit : L_euc s - E_euc = (L_euc tStar - E_euc) + L_euc (s - tStar) := by
        rw [map_sub]; abel
      have hsq : ‖L_euc tStar - E_euc‖ ^ 2 ≤ ‖L_euc s - E_euc‖ ^ 2 := by
        rw [hsplit, norm_add_sq_real, hres_orth, mul_zero, add_zero]
        linarith [sq_nonneg ‖L_euc (s - tStar)‖]
      dsimp only [unregularizedContinuousLsqObj]
      rw [← norm_sq_toStrainEucCLM d Ng, ← norm_sq_toStrainEucCLM d Ng]
      simpa only [L_euc, E_euc, ContinuousLinearMap.comp_apply, map_sub] using hsq
    rw [hemp] at hmin
    exact hmin
  · exact hinf

/-- **Remark 2 (unique regularized Tikhonov reconstruction, `\ref{eq:regularized_continuous_lsq}`,
`hedm_strain_recovery.tex:128-133`)**: for any penalty `0 < λ` and nonempty admissible traction set
`𝒯_F`, `min_{t ∈ 𝒯_F} ‖ℒ t - E‖₂² + λ² ‖t‖₂²` admits a unique minimizer `t* ∈ 𝒯_F`. -/
theorem existsUnique_regularizedContinuousLsq {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (F : ℝ) (E : Fin Ng → Matrix (Fin d) (Fin d) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (htF : (admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F).Nonempty) :
    ∃! t : TractionL2 Ω (Γt_top ∪ Γt_bot),
      t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F ∧
        ∀ s ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F,
          regularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E lam t ≤
            regularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E lam s := by
  obtain ⟨tF, htF_mem⟩ := htF
  let Z := zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e
  let _ : CompleteSpace Z := completeSpace_zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e
  let L_euc : TractionL2 Ω (Γt_top ∪ Γt_bot) →L[ℝ] EuclideanSpace ℝ (Fin Ng × Fin d × Fin d) :=
    (toStrainEucCLM d Ng).comp
      (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains)
  let L_sub : Z →L[ℝ] EuclideanSpace ℝ (Fin Ng × Fin d × Fin d) := L_euc.comp Z.subtypeL
  let E_euc : EuclideanSpace ℝ (Fin Ng × Fin d × Fin d) := toStrainEucCLM d Ng E
  let a : Z →L[ℝ] Z →L[ℝ] ℝ :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin Ng × Fin d × Fin d))).bilinearComp L_sub L_sub +
      (lam ^ 2) • (innerSL ℝ (E := Z))
  have ha_apply (u v : Z) : a u v = ⟪L_euc u.1, L_euc v.1⟫_ℝ + lam ^ 2 * ⟪u.1, v.1⟫_ℝ := by
    dsimp only [a]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
    rfl
  have ha_coerc : IsCoercive a := by
    refine ⟨lam ^ 2, sq_pos_of_pos hlam, fun u ↦ ?_⟩
    rw [ha_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Submodule.norm_coe]
    nlinarith [sq_nonneg ‖L_euc u.1‖]
  let ℓ : StrongDual ℝ Z :=
    ((innerSL ℝ (E_euc - L_euc tF)).comp L_sub) - (lam ^ 2) • ((innerSL ℝ tF).comp Z.subtypeL)
  have hℓ_apply (w : Z) : ℓ w = ⟪E_euc - L_euc tF, L_euc w.1⟫_ℝ - lam ^ 2 * ⟪tF, w.1⟫_ℝ := by
    dsimp only [ℓ]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    rfl
  let sStar : Z := ha_coerc.solutionOfFunctional ℓ
  let tStar : TractionL2 Ω (Γt_top ∪ Γt_bot) := tF + sStar.1
  have htStar_mem : tStar ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F :=
    add_mem_admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F htF_mem sStar.2
  have hquad_exp (s : TractionL2 Ω (Γt_top ∪ Γt_bot))
      (hs : s ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F) :
      regularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E lam s =
        regularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E lam tStar +
          (‖L_euc (s - tStar)‖ ^ 2 + lam ^ 2 * ‖s - tStar‖ ^ 2) := by
    let w : Z := ⟨s - tStar,
      sub_mem_zeroForceTractionSubmodule_of_mem_admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e
        F hs htStar_mem⟩
    have hvar := ha_coerc.apply_solutionOfFunctional_eq ℓ w
    change a sStar w = ℓ w at hvar
    rw [ha_apply, hℓ_apply] at hvar
    have hcross : ⟪L_euc tStar - E_euc, L_euc w.1⟫_ℝ + lam ^ 2 * ⟪tStar, w.1⟫_ℝ = 0 := by
      have ht_eq : L_euc tStar - E_euc = L_euc sStar.1 - (E_euc - L_euc tF) := by
        dsimp only [tStar]; rw [map_add]; abel
      rw [ht_eq, inner_sub_left]
      have hts_eq : ⟪tStar, w.1⟫_ℝ = ⟪tF, w.1⟫_ℝ + ⟪sStar.1, w.1⟫_ℝ := by
        dsimp only [tStar]; exact inner_add_left tF sStar.1 w.1
      rw [hts_eq]; linarith
    have hobj_eq (x : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
        regularizedContinuousLsqObj hd hΩ hconn C Γt_top Γt_bot grains hgrains E lam x =
          ‖L_euc x - E_euc‖ ^ 2 + lam ^ 2 * ‖x‖ ^ 2 := by
      dsimp only [regularizedContinuousLsqObj, unregularizedContinuousLsqObj]
      rw [← norm_sq_toStrainEucCLM d Ng]; rfl
    rw [hobj_eq s, hobj_eq tStar]
    have hs_split : L_euc s - E_euc = (L_euc tStar - E_euc) + L_euc (s - tStar) := by
      rw [map_sub]; abel
    have htr_split : s = tStar + (s - tStar) := by abel
    rw [hs_split, norm_add_sq_real]
    conv_lhs => rhs; rhs; rw [htr_split, norm_add_sq_real]
    change (‖L_euc tStar - E_euc‖ ^ 2 + 2 * ⟪L_euc tStar - E_euc, L_euc w.1⟫_ℝ +
          ‖L_euc (s - tStar)‖ ^ 2) +
        lam ^ 2 * (‖tStar‖ ^ 2 + 2 * ⟪tStar, w.1⟫_ℝ + ‖s - tStar‖ ^ 2) = _
    linarith
  refine ⟨tStar, ⟨htStar_mem, fun s hs ↦ ?_⟩, fun s ⟨hs_mem, hs_min⟩ ↦ ?_⟩
  · rw [hquad_exp s hs]; exact le_add_of_nonneg_right (by positivity)
  · have hle := hs_min tStar htStar_mem
    rw [hquad_exp s hs_mem] at hle
    have hlam_sq : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hnorm_sq : ‖s - tStar‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖L_euc (s - tStar)‖, sq_nonneg ‖s - tStar‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

end RegularizedLeastSquares

/-! ### 5. Non-Vacuous Unit-Ball Witness -/

section UnitBallWitness

/-- Non-vacuous intended-domain witness of `continuous_zero_or_infinite_solutions` on the open
unit ball `B(0, 1) ⊆ ℝ^d` (`1 < d`) with hemispherical traction patches and zero axial load. -/
theorem witness_unitBall_infinite {d : ℕ} (hd : 1 < d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball (k := 1) (γ := 0) (by omega) le_rfl le_rfl zero_le_one
        one_pos 0).isBoundedLipschitzDomain
    let hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).isConnected ⟨0, mem_ball_self one_pos⟩
    let k0 : Fin d := ⟨0, Nat.zero_lt_of_lt hd⟩
    let Γt_top : Set (EuclideanSpace ℝ (Fin d)) :=
      frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∩ {x | 0 ≤ x k0}
    let Γt_bot : Set (EuclideanSpace ℝ (Fin d)) :=
      frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∩ {x | x k0 < 0}
    let hTop : MeasurableSet Γt_top :=
      isClosed_frontier.measurableSet.inter
        (measurableSet_le measurable_const (PiLp.continuous_apply 2 _ k0).measurable)
    let hBot : MeasurableSet Γt_bot :=
      isClosed_frontier.measurableSet.inter
        (measurableSet_lt (PiLp.continuous_apply 2 _ k0).measurable measurable_const)
    let C := isotropicCrystalField d 1 0 one_pos le_rfl (by norm_num)
    let grains : Fin 1 → Set (EuclideanSpace ℝ (Fin d)) := fun _ ↦ Set.univ
    let hgrains : ∀ g : Fin 1, MeasurableSet (grains g) := fun _ ↦ MeasurableSet.univ
    (continuousAdmissibleTractionsFor (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop hBot
        (EuclideanSpace.single k0 1) grains hgrains 0 0).Infinite ∧
      (continuousAdmissibleDisplacements (Nat.zero_lt_of_lt hd) hΩ hconn C Γt_top Γt_bot hTop hBot
        (EuclideanSpace.single k0 1) grains hgrains 0 0).Infinite := by
  intro Ω hΩ hconn k0 Γt_top Γt_bot hTop hBot hC_def grains hgrains
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hunion : Γt_top ∪ Γt_bot = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [Γt_top, Γt_bot, Ω, Opens.coe_mk, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (le_or_gt 0 (x k0)).imp (fun h ↦ ⟨hx, h⟩)
      fun h ↦ ⟨hx, h⟩⟩
  have hΓpos :
      0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (Γt_top ∪ Γt_bot) := by
    rw [hunion]
    exact euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ
      ⟨0, mem_ball_self one_pos⟩
  have h0_tr : (0 : TractionL2 Ω (Γt_top ∪ Γt_bot)) ∈
      continuousAdmissibleTractionsFor hd0 hΩ hconn hC_def Γt_top Γt_bot hTop hBot
        (EuclideanSpace.single k0 1) grains hgrains 0 0 := by
    refine ⟨?_, map_zero _⟩
    rw [admissibleTractionSet_zero_eq]
    exact Submodule.zero_mem _
  have h0_disp : (0 : SobolevH1Vec Ω) ∈
      continuousAdmissibleDisplacements hd0 hΩ hconn hC_def Γt_top Γt_bot hTop hBot
        (EuclideanSpace.single k0 1) grains hgrains 0 0 := by
    refine ⟨0, ?_, (map_zero _).symm, map_zero _⟩
    rw [admissibleTractionSet_zero_eq]
    exact Submodule.zero_mem _
  have hthm := continuous_zero_or_infinite_solutions hd hΩ hconn hC_def Γt_top Γt_bot hTop hBot
    hΓpos (EuclideanSpace.single k0 1) grains hgrains 0 0
  exact ⟨hthm.1.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_tr⟩),
    hthm.2.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_disp⟩)⟩

end UnitBallWitness

end Papers.arxiv_2505_00834
