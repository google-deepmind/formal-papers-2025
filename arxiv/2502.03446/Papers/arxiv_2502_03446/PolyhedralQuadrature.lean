module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "Cheap
   and stable quadrature on polyhedral elements", arXiv:2502.03446 (v1),
   https://arxiv.org/abs/2502.03446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03446.ChebyshevDivergence
public import Papers.arxiv_2502_03446.HyperinterpolationQuadrature
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.Approximation.CubeJackson.Multivariate
import PaperLib.Analysis.Approximation.SimplexBernstein.MultivariateJackson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Bounding-Box Polyhedral Quadrature, Error Estimates, and End-to-End `CheapQ`

Formalization of Section 2 Part 2, Remark 2.1, and the end-to-end `CheapQ` realization of Sommariva
and Vianello, *"Cheap and stable quadrature on polyhedral elements"* (`arXiv:2502.03446v1`), proved
under standard Lean axioms. Main declarations: `weightedBoxMeasure`, `polyhedronDensityRatio`,
`dim_restrictTotalDegree_three`, `polyhedronLebesgueMoment`, `polyhedronQuadWeight`,
`integral_polyhedron_eval_eq_sum_polyhedronQuadWeight`, `tendsto_sum_abs_polyhedronQuadWeight`,
`bestUniformPolyApproxError`, `abs_integral_polyhedron_sub_quad_le`,
`exists_jackson_bound_of_contDiffOn_cartBox`,
`exists_polyhedronQuad_error_rate_of_contDiffOn_cartBox`,
`exists_jackson_bound_of_contDiffOn_convex`,
`exists_polyhedronQuad_error_rate_of_contDiffOn_convex`, `chebyshevCubeDensity`,
`chebyshevCubeMeasure_eq_weightedBoxMeasure`, `cheapQFacetWeight`,
`cheapQ_convexPolyhedron_exact`, `cheapQ_closedPolyhedron_exact`, `cheapQ_biUnion_polyhedra_exact`,
`cheapQPolyhedralDomainWeight`, `cheapQ_polyhedralDomain_exact`, `cheapQ_cartBox_exact`, and
`cheapQ_cartBox_error_rate` (3D witnesses in `PolyhedralWitnesses.lean`).
Source: `main.tex` Section 2 Part 2 (122–147), Remark 2.1 (157–167), Section 3 (170–217).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2502_03446

/-! ### 1. Bounding-Box Weighted Measures and Polyhedral Quadrature -/
section BoundingBoxSpecialization

/-- The bounding-box measure `dμ = σ(P) dP` restricted to `B ⊆ Fin 3 → ℝ`. -/
def weightedBoxMeasure (B : Set (Fin 3 → ℝ)) (σ : (Fin 3 → ℝ) → ℝ) : Measure (Fin 3 → ℝ) :=
  (volume.restrict B).withDensity (fun x ↦ ENNReal.ofReal (σ x))

theorem weightedBoxMeasure_def (B : Set (Fin 3 → ℝ)) (σ : (Fin 3 → ℝ) → ℝ) :
    weightedBoxMeasure B σ =
      (volume.restrict B).withDensity (fun x ↦ ENNReal.ofReal (σ x)) := by rfl

theorem weightedBoxMeasure_compl_eq_zero {B : Set (Fin 3 → ℝ)} (hB : MeasurableSet B)
    (σ : (Fin 3 → ℝ) → ℝ) : weightedBoxMeasure B σ Bᶜ = 0 := by
  rw [weightedBoxMeasure_def, withDensity_apply _ hB.compl, Measure.restrict_restrict hB.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

theorem weightedBoxMeasure_absolutelyContinuous_volume (B : Set (Fin 3 → ℝ))
    (σ : (Fin 3 → ℝ) → ℝ) : weightedBoxMeasure B σ ≪ volume := weightedBoxMeasure_def B σ ▸
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- The density ratio `h = I_Ω / σ`. -/
def polyhedronDensityRatio (Ω : Set (Fin 3 → ℝ)) (σ : (Fin 3 → ℝ) → ℝ) : (Fin 3 → ℝ) → ℝ :=
  Ω.indicator (fun x ↦ (σ x)⁻¹)

theorem polyhedronDensityRatio_def (Ω : Set (Fin 3 → ℝ)) (σ : (Fin 3 → ℝ) → ℝ) :
    polyhedronDensityRatio Ω σ = Ω.indicator (fun x ↦ (σ x)⁻¹) := by rfl

@[simp, grind =] theorem polyhedronDensityRatio_apply (Ω : Set (Fin 3 → ℝ))
    (σ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    polyhedronDensityRatio Ω σ x = Ω.indicator (fun y ↦ (σ y)⁻¹) x := by rfl

private lemma ae_pos_on_subset_of_ae_restrict (B : Set (Fin 3 → ℝ)) {Ω : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) {σ : (Fin 3 → ℝ) → ℝ} (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) :
    ∀ᵐ x ∂(volume.restrict B), x ∈ Ω → 0 < σ x :=
  ae_mono Measure.restrict_le_self ((ae_restrict_iff' hΩ).mp hσ_pos)

private lemma ae_toReal_mul_ratio {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    {σ : (Fin 3 → ℝ) → ℝ} (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (g : (Fin 3 → ℝ) → ℝ) :
    (fun x ↦ (ENNReal.ofReal (σ x)).toReal • (polyhedronDensityRatio Ω σ x * g x))
      =ᵐ[volume.restrict B] Ω.indicator g := by
  filter_upwards [hσ_nonneg, ae_pos_on_subset_of_ae_restrict B hΩ hσ_pos] with x hx_nn hx_pos
  by_cases hxΩ : x ∈ Ω
  · simp only [smul_eq_mul, ENNReal.toReal_ofReal hx_nn, polyhedronDensityRatio_apply,
      Set.indicator_of_mem hxΩ, ← mul_assoc, mul_inv_cancel₀ (hx_pos hxΩ).ne', one_mul]
  · simp [polyhedronDensityRatio_apply, hxΩ]

/-- Representation of Lebesgue integration over `Ω ⊆ B` via `weightedBoxMeasure B σ`. -/
theorem integral_polyhedron_eq_weightedBox_mul_densityRatio {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (f : (Fin 3 → ℝ) → ℝ) :
    ∫ x in Ω, f x = ∫ x, polyhedronDensityRatio Ω σ x * f x ∂(weightedBoxMeasure B σ) := by
  rw [weightedBoxMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hσ_meas.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (ae_toReal_mul_ratio hΩ hσ_nonneg hσ_pos f), setIntegral_indicator hΩ,
    Set.inter_eq_right.mpr hΩB]

/-- Equivalence between `polyhedronDensityRatio Ω σ ∈ L²(weightedBoxMeasure B σ)` and
`(σ ·)⁻¹ ∈ L¹(Ω)`. -/
theorem memLp_polyhedronDensityRatio_iff_integrableOn_inv {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) :
    MemLp (polyhedronDensityRatio Ω σ) 2 (weightedBoxMeasure B σ) ↔
      IntegrableOn (fun x ↦ (σ x)⁻¹) Ω := by
  have hratio_meas : AEStronglyMeasurable (polyhedronDensityRatio Ω σ) (weightedBoxMeasure B σ) :=
    weightedBoxMeasure_def B σ ▸ ((hσ_meas.aemeasurable.inv.indicator hΩ).mono_ac
      (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  have hsq : (fun x ↦ (ENNReal.ofReal (σ x)).toReal • (polyhedronDensityRatio Ω σ x ^ 2)) =
      fun x ↦ (ENNReal.ofReal (σ x)).toReal • (polyhedronDensityRatio Ω σ x * (σ x)⁻¹) :=
    funext fun x ↦ by by_cases hx : x ∈ Ω <;> simp [polyhedronDensityRatio_apply, hx, sq]
  rw [memLp_two_iff_integrable_sq hratio_meas, weightedBoxMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hσ_meas.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    hsq, integrable_congr (ae_toReal_mul_ratio hΩ hσ_nonneg hσ_pos fun x ↦ (σ x)⁻¹),
    integrable_indicator_iff hΩ, IntegrableOn, Measure.restrict_restrict hΩ,
    Set.inter_eq_left.mpr hΩB]; rfl

/-- The `L¹(weightedBoxMeasure B σ)` norm of `polyhedronDensityRatio Ω σ` equals `volume.real Ω`. -/
theorem integral_abs_polyhedronDensityRatio_eq_volume {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) :
    ∫ x, |polyhedronDensityRatio Ω σ x| ∂(weightedBoxMeasure B σ) = volume.real Ω := by
  rw [weightedBoxMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hσ_meas.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : (fun x ↦ (ENNReal.ofReal (σ x)).toReal • |polyhedronDensityRatio Ω σ x|)
      =ᵐ[volume.restrict B] Ω.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hσ_nonneg, ae_pos_on_subset_of_ae_restrict B hΩ hσ_pos] with x hx_nn hx_pos
    by_cases hxΩ : x ∈ Ω
    · simp only [smul_eq_mul, ENNReal.toReal_ofReal hx_nn, polyhedronDensityRatio_apply,
        Set.indicator_of_mem hxΩ, abs_of_pos (inv_pos.mpr (hx_pos hxΩ)), mul_inv_cancel₀
          (hx_pos hxΩ).ne']
    · simp [polyhedronDensityRatio_apply, hxΩ]
  rw [integral_congr_ae hae, setIntegral_indicator hΩ, Set.inter_eq_right.mpr hΩB,
    setIntegral_const, smul_eq_mul, mul_one]

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
    induction m with | zero => simp | succ k ih => cases k with
      | zero => simp
      | succ j => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; simp; ring
  induction n with | zero => decide | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ (k + 3) 2, mul_add, ih,
      show 6 * (k + 3).choose 2 = 3 * (2 * (k + 3).choose 2) by ring, h2]; simp; ring

/-- Dimension formula `dim(ℙ_n^3) = (n + 1) * (n + 2) * (n + 3) / 6`. -/
theorem dim_restrictTotalDegree_three (n : ℕ) : Module.finrank ℝ
    (MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  rw [TauCeti.finrank_restrictTotalDegree (Fin 3) ℝ n, Fintype.card_fin,
    ← Nat.mul_div_cancel_left ((n + 3).choose 3) (by decide : 0 < 6), six_mul_choose_three]

/-- The Lebesgue moment `m_j = ∫_Ω φ_j(x) dx` of `φ j` on `Ω`. -/
def polyhedronLebesgueMoment {ι : Type*} (Ω : Set (Fin 3 → ℝ)) (φ : ι → MvPolynomial (Fin 3) ℝ)
    (j : ι) : ℝ := ∫ x in Ω, MvPolynomial.eval x (φ j)

theorem polyhedronLebesgueMoment_def {ι : Type*} (Ω : Set (Fin 3 → ℝ))
    (φ : ι → MvPolynomial (Fin 3) ℝ) (j : ι) :
    polyhedronLebesgueMoment Ω φ j = ∫ x in Ω, MvPolynomial.eval x (φ j) := by rfl

@[simp, grind =] theorem polyhedronLebesgueMoment_apply {ι : Type*} (Ω : Set (Fin 3 → ℝ))
    (φ : ι → MvPolynomial (Fin 3) ℝ) (j : ι) :
    polyhedronLebesgueMoment Ω φ j = ∫ x in Ω, MvPolynomial.eval x (φ j) := by rfl

/-- Polyhedral hyperinterpolation weight `w_i = u_i * ∑ j, φ_j(P_i) * ∫_Ω φ_j`. -/
def polyhedronQuadWeight {ι κ : Type*} [Fintype ι] (Ω : Set (Fin 3 → ℝ))
    (φ : ι → MvPolynomial (Fin 3) ℝ) (P : κ → Fin 3 → ℝ) (u : κ → ℝ) (i : κ) : ℝ :=
  u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * polyhedronLebesgueMoment Ω φ j

theorem polyhedronQuadWeight_def {ι κ : Type*} [Fintype ι] (Ω : Set (Fin 3 → ℝ))
    (φ : ι → MvPolynomial (Fin 3) ℝ) (P : κ → Fin 3 → ℝ) (u : κ → ℝ) (i : κ) :
    polyhedronQuadWeight Ω φ P u i =
      u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * polyhedronLebesgueMoment Ω φ j := by rfl

@[simp, grind =] theorem polyhedronQuadWeight_apply {ι κ : Type*} [Fintype ι]
    (Ω : Set (Fin 3 → ℝ)) (φ : ι → MvPolynomial (Fin 3) ℝ) (P : κ → Fin 3 → ℝ) (u : κ → ℝ)
    (i : κ) : polyhedronQuadWeight Ω φ P u i =
      u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * polyhedronLebesgueMoment Ω φ j := by rfl

/-- Matrix-vector representation `w = diag(u) * (V * m)` of polyhedral quadrature weights. -/
theorem polyhedronQuadWeightVec_eq_diagonal_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (Ω : Set (Fin 3 → ℝ)) (φ : ι → MvPolynomial (Fin 3) ℝ) (P : κ → Fin 3 → ℝ)
    (u : κ → ℝ) : (fun i ↦ polyhedronQuadWeight Ω φ P u i) = Matrix.diagonal u *ᵥ
      (vandermondeEvalMatrix φ P *ᵥ (fun j ↦ polyhedronLebesgueMoment Ω φ j)) := by
  ext i; rw [polyhedronQuadWeight_apply, diagonal_mulVec_vandermondeEvalMatrix]

theorem polyhedronLebesgueMoment_eq_hyperinterpMoment {ι : Type*} {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (φ : ι → MvPolynomial (Fin 3) ℝ) (j : ι) :
    polyhedronLebesgueMoment Ω φ j =
      hyperinterpMoment (weightedBoxMeasure B σ) φ (polyhedronDensityRatio Ω σ) j := by
  rw [polyhedronLebesgueMoment_apply, hyperinterpMoment_apply,
    integral_polyhedron_eq_weightedBox_mul_densityRatio hΩ hΩB hσ_meas hσ_nonneg hσ_pos]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

theorem polyhedronQuadWeight_eq_hyperinterpWeight {ι κ : Type*} [Fintype ι] {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (φ : ι → MvPolynomial (Fin 3) ℝ)
    (P : κ → Fin 3 → ℝ) (u : κ → ℝ) (i : κ) : polyhedronQuadWeight Ω φ P u i =
      hyperinterpWeight (weightedBoxMeasure B σ) φ P u (polyhedronDensityRatio Ω σ) i := by
  rw [polyhedronQuadWeight_apply, hyperinterpWeight_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [polyhedronLebesgueMoment_eq_hyperinterpMoment hΩ hΩB hσ_meas hσ_nonneg hσ_pos]

/-- **Polynomial exactness on `Ω`**: `polyhedronQuadWeight` integrates every `f ∈ ℙ_n^3` exactly. -/
theorem integral_polyhedron_eval_eq_sum_polyhedronQuadWeight {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B)
    {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {φ : ι → MvPolynomial (Fin 3) ℝ} (hφ : IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) φ)
    {P : κ → Fin 3 → ℝ} {u : κ → ℝ}
    (hQ : IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) P u)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in Ω, MvPolynomial.eval x f =
      ∑ i : κ, polyhedronQuadWeight Ω φ P u i * MvPolynomial.eval (P i) f := by
  have hex := (integral_mul_eval_eq_sum_hyperinterpWeight hφ hQ
    ((memLp_polyhedronDensityRatio_iff_integrableOn_inv hΩ hΩB hσ_meas hσ_nonneg
      hσ_pos).mpr hinv) hf).2
  rw [← integral_polyhedron_eq_weightedBox_mul_densityRatio hΩ hΩB hσ_meas hσ_nonneg hσ_pos]
    at hex
  rw [hex]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [polyhedronQuadWeight_eq_hyperinterpWeight hΩ hΩB hσ_meas hσ_nonneg hσ_pos]

/-- Exact sum of polyhedral quadrature weights equals `volume.real Ω` at every degree `n`. -/
theorem sum_polyhedronQuadWeight_eq_volume {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B)
    {σ : (Fin 3 → ℝ) → ℝ} (hσ_meas : AEStronglyMeasurable σ (volume.restrict B))
    (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ) (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x)
    (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω) {φ : ι → MvPolynomial (Fin 3) ℝ}
    (hφ : IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) φ) {P : κ → Fin 3 → ℝ} {u : κ → ℝ}
    (hQ : IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) P u) :
    ∑ i : κ, polyhedronQuadWeight Ω φ P u i = volume.real Ω := by
  have hone : (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]; exact Nat.zero_le n
  simpa only [map_one, mul_one, setIntegral_const, smul_eq_mul] using
    (integral_polyhedron_eval_eq_sum_polyhedronQuadWeight hΩ hΩB hσ_meas hσ_nonneg
      hσ_pos hinv hφ hQ hone).symm

/-- **Asymptotic stability on `Ω`**: `lim_{n → ∞} ∑ i, |w_i| = volume.real Ω`. -/
theorem tendsto_sum_abs_polyhedronQuadWeight {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ B) (hB : IsCompact B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) (P n) (u n)) :
    Filter.Tendsto (fun n ↦ ∑ i : κ n, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|)
      Filter.atTop (nhds (volume.real Ω)) := by
  have hlim := tendsto_sum_abs_hyperinterpWeight hB
    (weightedBoxMeasure_compl_eq_zero hB.measurableSet σ)
    ((memLp_polyhedronDensityRatio_iff_integrableOn_inv hΩ hΩB hσ_meas
      hσ_nonneg hσ_pos).mpr hinv) hφ hQ
  rw [integral_abs_polyhedronDensityRatio_eq_volume hΩ hΩB hσ_meas hσ_nonneg
    hσ_pos] at hlim
  exact hlim.congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [polyhedronQuadWeight_eq_hyperinterpWeight hΩ hΩB hσ_meas hσ_nonneg hσ_pos]

/-- Uniform boundedness of `∑ i, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|` in `n`. -/
theorem exists_bound_sum_abs_polyhedronQuadWeight {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ B) (hB : IsCompact B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) (P n) (u n)) :
    ∃ M ≥ 0, ∀ n : ℕ, ∑ i : κ n, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i| ≤ M := by
  obtain ⟨M, hM, hbd⟩ := exists_bound_sum_abs_hyperinterpWeight hB
    (weightedBoxMeasure_compl_eq_zero hB.measurableSet σ)
    ((memLp_polyhedronDensityRatio_iff_integrableOn_inv hΩ hΩB hσ_meas
      hσ_nonneg hσ_pos).mpr hinv) hφ hQ
  exact ⟨M, hM, fun n ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [polyhedronQuadWeight_eq_hyperinterpWeight hΩ hΩB hσ_meas hσ_nonneg
      hσ_pos])) (hbd n)⟩

/-- When `0 < volume.real Ω`, `(∑ i, |w_i|) / volume.real Ω → 1`. -/
theorem tendsto_sum_abs_polyhedronQuadWeight_div_volume {Ω B : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) (hB : IsCompact B) (hvol : 0 < volume.real Ω)
    {σ : (Fin 3 → ℝ) → ℝ} (hσ_meas : AEStronglyMeasurable σ (volume.restrict B))
    (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ) (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x)
    (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω) {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, Fintype (κ n)] {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) (P n) (u n)) :
    Filter.Tendsto (fun n ↦ (∑ i : κ n, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|) /
      volume.real Ω) Filter.atTop (nhds 1) := by
  simpa only [div_self hvol.ne'] using (tendsto_sum_abs_polyhedronQuadWeight hΩ hΩB hB hσ_meas
    hσ_nonneg hσ_pos hinv hφ hQ).div_const (volume.real Ω)

/-- When `0 < volume.real Ω`, `(∑ i, |w_i|) / |∑ i, w_i| → 1`. -/
theorem tendsto_polyhedronStabilityRatio {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ B) (hB : IsCompact B) (hvol : 0 < volume.real Ω) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) (P n) (u n)) :
    Filter.Tendsto (fun n ↦ (∑ i : κ n, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|) /
      |∑ i : κ n, polyhedronQuadWeight Ω (φ n) (P n) (u n) i|) Filter.atTop (nhds 1) := by
  refine (tendsto_sum_abs_polyhedronQuadWeight_div_volume hΩ hΩB hB hvol hσ_meas hσ_nonneg hσ_pos
    hinv hφ hQ).congr fun n ↦ ?_
  rw [sum_polyhedronQuadWeight_eq_volume hΩ hΩB hσ_meas hσ_nonneg hσ_pos hinv
    (hφ n) (hQ n), abs_of_pos hvol]

end BoundingBoxSpecialization
/-! ### 2. Best Uniform Polynomial Approximation Error and Multivariate Jackson Rate -/
section ApproximationErrorEstimate

/-- Best uniform polynomial approximation error `E_n(f; B)` over `B ⊆ Fin 3 → ℝ` in `ℙ_n^3`. -/
def bestUniformPolyApproxError (n : ℕ) (B : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n,
    ∀ x ∈ B, |f x - MvPolynomial.eval x p| ≤ r}

theorem bestUniformPolyApproxError_def (n : ℕ) (B : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    bestUniformPolyApproxError n B f = sInf {r : ℝ | 0 ≤ r ∧ ∃ p ∈
      MvPolynomial.restrictTotalDegree (Fin 3) ℝ n, ∀ x ∈ B, |f x - MvPolynomial.eval x p| ≤ r} :=
  by rfl

theorem bestUniformPolyApproxError_nonneg (n : ℕ) (B : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    0 ≤ bestUniformPolyApproxError n B f := Real.sInf_nonneg fun _ hr ↦ hr.1

theorem bestUniformPolyApproxError_le {n : ℕ} {B : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → ℝ}
    {r : ℝ} (hr : 0 ≤ r) {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n)
    (hbd : ∀ x ∈ B, |f x - MvPolynomial.eval x p| ≤ r) : bestUniformPolyApproxError n B f ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, p, hp, hbd⟩

/-- When `B` is nonempty and compact and `f ∈ C(B)`, `bestUniformPolyApproxError` equals
`inf_{φ ∈ ℙ_n^3} sup_{P ∈ B} |f(P) - φ(P)|`. -/
theorem bestUniformPolyApproxError_eq_sInf_sSup {n : ℕ} {B : Set (Fin 3 → ℝ)} (hB_ne : B.Nonempty)
    (hB : IsCompact B) {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f B) :
    bestUniformPolyApproxError n B f = sInf ((fun p : MvPolynomial.restrictTotalDegree (Fin 3) ℝ n ↦
      sSup ((fun x ↦ |f x - MvPolynomial.eval x p.1|) '' B)) '' Set.univ) := by
  let S₁ : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n,
    ∀ x ∈ B, |f x - MvPolynomial.eval x p| ≤ r}
  let M : MvPolynomial.restrictTotalDegree (Fin 3) ℝ n → ℝ :=
    fun p ↦ sSup ((fun x ↦ |f x - MvPolynomial.eval x p.1|) '' B)
  have hM_mem : ∀ p, M p ∈ S₁ := fun p ↦ by
    have hbdd := (hB.image_of_continuousOn
      (hf.sub (MvPolynomial.continuous_eval p.1).continuousOn).abs).bddAbove
    obtain ⟨x₀, hx₀⟩ := hB_ne; exact ⟨(abs_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩),
      p.1, p.2, fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩⟩
  have hS₂_bdd : BddBelow (M '' Set.univ) := ⟨0, fun _ ⟨p, _, hp⟩ ↦ hp ▸ (hM_mem p).1⟩
  rw [bestUniformPolyApproxError_def]
  refine le_antisymm (csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ⟨M 0, 0, Set.mem_univ _, rfl⟩
    (by rintro _ ⟨p, _, rfl⟩; exact hM_mem p)) (le_csInf ⟨M 0, hM_mem 0⟩ fun _ ⟨_, p, hp, hbd⟩ ↦ ?_)
  exact (csInf_le hS₂_bdd ⟨⟨p, hp⟩, Set.mem_univ _, rfl⟩).trans
    (csSup_le (hB_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hbd x hx))

/-- **General quadrature error bound**:
`|∫_Ω f - ∑ i, w_i f(P_i)| ≤ (vol(Ω) + ∑ i, |w_i|) E_n(f; B)`. -/
theorem abs_integral_polyhedron_sub_quad_le {n : ℕ} {κ : Type*} [Fintype κ]
    {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) (hB : IsCompact B)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f B) {P : κ → Fin 3 → ℝ} {w : κ → ℝ}
    (hP : ∀ i : κ, P i ∈ B) (hexact : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n,
      ∫ x in Ω, MvPolynomial.eval x p = ∑ i : κ, w i * MvPolynomial.eval (P i) p) :
    |(∫ x in Ω, f x) - ∑ i : κ, w i * f (P i)| ≤
      (volume.real Ω + ∑ i : κ, |w i|) * bestUniformPolyApproxError n B f := by
  have hf_int : IntegrableOn f Ω := (hf.integrableOn_compact hB).mono_set hΩB
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n,
    ∀ x ∈ B, |f x - MvPolynomial.eval x p| ≤ r}
  have hS_ne : S.Nonempty := by
    obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hf
    exact ⟨max C 0, le_max_right _ _, 0, zero_mem _, fun x hx ↦
      by rw [map_zero, sub_zero]; exact (hC x hx).trans (le_max_left _ _)⟩
  let pref : ℝ := volume.real Ω + ∑ i : κ, |w i|
  have hpref_nn : 0 ≤ pref :=
    add_nonneg MeasureTheory.measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hbound : ∀ r ∈ S, |(∫ x in Ω, f x) - ∑ i : κ, w i * f (P i)| ≤ pref * r := by
    rintro r ⟨_, p, hp, hbd⟩
    have hp_int : IntegrableOn (fun x ↦ MvPolynomial.eval x p) Ω :=
      ((MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact hB).mono_set hΩB
    have h1 : |∫ x in Ω, (f x - MvPolynomial.eval x p)| ≤ volume.real Ω * r :=
      abs_integral_le_integral_abs.trans (by
        simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on (hf_int.sub hp_int).abs
          (integrableOn_const ((measure_mono hΩB).trans_lt hB.measure_lt_top).ne) hΩ
          fun x hx ↦ hbd x (hΩB hx))
    have h2 : |∑ i : κ, w i * (MvPolynomial.eval (P i) p - f (P i))| ≤ (∑ i : κ, |w i|) * r :=
      (Finset.abs_sum_le_sum_abs _ _).trans (by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hbd (P i) (hP i))
            (abs_nonneg _))
    rw [show (∫ x in Ω, f x) - ∑ i : κ, w i * f (P i) = (∫ x in Ω, (f x - MvPolynomial.eval x p))
        + ∑ i : κ, w i * (MvPolynomial.eval (P i) p - f (P i)) by
      rw [integral_sub hf_int hp_int, hexact p hp]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  rw [bestUniformPolyApproxError_def]
  rcases hpref_nn.eq_or_lt with h0 | hpos
  · obtain ⟨r₀, hr₀⟩ := hS_ne
    exact ((hbound r₀ hr₀).trans (le_of_eq (by rw [← h0, zero_mul]))).trans
      (mul_nonneg (by linarith) (Real.sInf_nonneg fun _ h ↦ h.1))
  · exact (div_le_iff₀' hpos).mp (le_csInf hS_ne fun r hr ↦ (div_le_iff₀' hpos).mpr (hbound r hr))

/-- Specialization of the quadrature error bound to polyhedral hyperinterpolation weights. -/
theorem abs_integral_polyhedron_sub_hyperinterpQuad_le {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B)
    (hB : IsCompact B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {φ : ι → MvPolynomial (Fin 3) ℝ} (hφ : IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) φ)
    {P : κ → Fin 3 → ℝ} {u : κ → ℝ}
    (hQ : IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) P u)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f B) :
    |(∫ x in Ω, f x) - ∑ i : κ, polyhedronQuadWeight Ω φ P u i * f (P i)| ≤
      (volume.real Ω + ∑ i : κ, |polyhedronQuadWeight Ω φ P u i|) *
        bestUniformPolyApproxError n B f :=
  abs_integral_polyhedron_sub_quad_le hΩ hΩB hB hf hQ.mem_set fun _ hp ↦
    integral_polyhedron_eval_eq_sum_polyhedronQuadWeight hΩ hΩB
      hσ_meas hσ_nonneg hσ_pos hinv hφ hQ hp

/-- Asymptotic convergence `vol(Ω) + ∑ i, |w_i| → 2 * vol(Ω)` of the error prefactor. -/
theorem tendsto_errorPrefactor_polyhedronQuad {Ω B : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ B) (hB : IsCompact B) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) (P n) (u n)) :
    Filter.Tendsto (fun n ↦ volume.real Ω + ∑ i : κ n,
        |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|) Filter.atTop (nhds (2 * volume.real Ω)) := by
  simpa only [two_mul] using tendsto_const_nhds.add
    (tendsto_sum_abs_polyhedronQuadWeight hΩ hΩB hB hσ_meas hσ_nonneg hσ_pos hinv hφ hQ)

theorem convex_refCube (d : ℕ) : Convex ℝ (refCube d) :=
  (refCube_def d).symm ▸ convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1

theorem convex_cartBox {d : ℕ} (a b : Fin d → ℝ) : Convex ℝ (cartBox a b) :=
  (cartBox_def a b).symm ▸ convex_pi fun k _ ↦ convex_Icc (a k) (b k)

/-- **Multivariate Jackson rate (`O(n^{-(k+1)})`)**: for compact convex `B ⊆ U` (open) and
`f ∈ C^{k+1}(U)`, `bestUniformPolyApproxError n B f ≤ C * n ^ (-((k + 1 : ℕ) : ℝ))`. -/
theorem exists_jackson_bound_succ_of_contDiffOn_convex {B U : Set (Fin 3 → ℝ)}
    (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B) (hU_open : IsOpen U) (hBU : B ⊆ U)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) : ∃ C > 0, ∀ n : ℕ,
      1 ≤ n → bestUniformPolyApproxError n B f ≤ C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let Ke := e ⁻¹' B; let Ue := e ⁻¹' U; let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ f (e x)
  have hKe_cpt : IsCompact Ke := e.toHomeomorph.isClosedEmbedding.isCompact_preimage hB_cpt
  have hUe_open : IsOpen Ue := hU_open.preimage e.continuous
  have hg : ContDiffOn ℝ (k + 1 : ℕ) g Ue := hf.comp e.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  obtain ⟨δ₁, hδ₁, hct1⟩ := hKe_cpt.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂, hct2⟩ := hKe_cpt.exists_cthickening_subset_open hUe_open (Set.preimage_mono hBU)
  let δ := min δ₁ δ₂; let Ce := Metric.cthickening δ Ke; let Ve := Metric.thickening δ Ke
  have hCe_Ue : Ce ⊆ Ue := (Metric.cthickening_mono (min_le_right _ _) _).trans hct2
  have hVe_Ce : Ve ⊆ Ce := Metric.thickening_subset_cthickening δ _
  obtain ⟨L₀, hL₀⟩ := (hct1.of_isClosed_subset Metric.isClosed_cthickening
    (Metric.cthickening_mono (min_le_left _ _) _)).exists_bound_of_continuousOn
      (((hg.continuousOn_iteratedFDerivWithin le_rfl hUe_open.uniqueDiffOn).congr
        fun x hx ↦ (iteratedFDerivWithin_of_isOpen (k + 1) hUe_open hx).symm).mono hCe_Ue).norm
  have hholder : ∀ x ∈ Ve, ∀ y ∈ Ve,
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ max L₀ 0 * ‖x - y‖ ^ (1 : ℝ) := by
    intro x hx y hy
    have hdiff : ∀ z ∈ Ve, DifferentiableAt ℝ (iteratedFDeriv ℝ k g) z := fun z hz ↦
      (hg.contDiffAt (hUe_open.mem_nhds (hCe_Ue (hVe_Ce hz)))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    have hnorm : ∀ z ∈ Ve, ‖fderiv ℝ (iteratedFDeriv ℝ k g) z‖ ≤ max L₀ 0 := fun z hz ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [Real.norm_eq_abs, abs_norm] using (hL₀ z (hVe_Ce hz)).trans (le_max_left _ _)
    simpa [Real.rpow_one] using ((hB_conv.linear_preimage e.toLinearMap).thickening
      δ).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm hy hx
  obtain ⟨C, hC_pos, hC⟩ := MvPolynomial.exists_poly_approx_of_contDiffOn_holder zero_lt_one le_rfl
    hKe_cpt (hg.of_le (by exact_mod_cast Nat.le_succ k)) ⟨Ve, Metric.isOpen_thickening,
      Metric.self_subset_thickening (lt_min hδ₁ hδ₂) _, hVe_Ce.trans hCe_Ue,
      max L₀ 0, le_max_right _ _, hholder⟩
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩; obtain ⟨p, hp_deg, hp_err⟩ := hC n hn
  refine bestUniformPolyApproxError_le (by positivity)
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp_deg) fun y hy ↦ ?_
  have hpt := hp_err (e.symm y) (by change e (e.symm y) ∈ B; simpa using hy)
  change |f (e (e.symm y)) - MvPolynomial.eval y p| ≤ _ at hpt
  simpa [Nat.cast_add, Nat.cast_one] using hpt

/-- **Multivariate Jackson rate**: for compact convex `B ⊆ U` (open) and `f ∈ C^{k+1}(U)`,
`E_n(f; B) ≤ C * n ^ (-k)` for all `n ≥ 1`. -/
theorem exists_jackson_bound_of_contDiffOn_convex {B U : Set (Fin 3 → ℝ)} (hB_cpt : IsCompact B)
    (hB_conv : Convex ℝ B) (hU_open : IsOpen U) (hBU : B ⊆ U)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → bestUniformPolyApproxError n B f ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_jackson_bound_succ_of_contDiffOn_convex hB_cpt hB_conv hU_open
    hBU hf
  exact ⟨C, hC_pos, fun n hn ↦ (hC n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast; linarith)) hC_pos.le)⟩

/-- End-to-end `O(n^{-k})` polyhedral quadrature convergence rate for `f ∈ C^{k+1}(U)`. -/
theorem exists_polyhedronQuad_error_rate_of_contDiffOn_convex {Ω B U : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ B) (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hU_open : IsOpen U) (hBU : B ⊆ U) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict B)) (hσ_nonneg : 0 ≤ᵐ[volume.restrict B] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure B σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) B (weightedBoxMeasure B σ) (P n) (u n))
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) : ∃ C > 0, ∀ n : ℕ,
      1 ≤ n → |(∫ x in Ω, f x) - ∑ i : κ n, polyhedronQuadWeight Ω (φ n) (P n) (u n) i *
        f (P n i)| ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨M, _, hbd⟩ := exists_bound_sum_abs_polyhedronQuadWeight hΩ hΩB hB_cpt hσ_meas hσ_nonneg
    hσ_pos hinv hφ hQ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_jackson_bound_of_contDiffOn_convex hB_cpt hB_conv hU_open hBU
    hf
  let pref : ℝ := volume.real Ω + M + 1
  have hpref_pos : 0 < pref := by linarith [MeasureTheory.measureReal_nonneg (μ := volume) (s := Ω)]
  refine ⟨pref * C₀, mul_pos hpref_pos hC₀_pos, fun n hn ↦ ?_⟩
  calc |(∫ x in Ω, f x) - ∑ i : κ n, polyhedronQuadWeight Ω (φ n) (P n) (u n) i * f (P n i)|
      ≤ (volume.real Ω + ∑ i : κ n, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|) *
          bestUniformPolyApproxError n B f := abs_integral_polyhedron_sub_hyperinterpQuad_le hΩ hΩB
            hB_cpt hσ_meas hσ_nonneg hσ_pos hinv (hφ n) (hQ n) (hf.continuousOn.mono hBU)
    _ ≤ pref * bestUniformPolyApproxError n B f := mul_le_mul_of_nonneg_right
        (by dsimp only [pref]; linarith [hbd n]) (bestUniformPolyApproxError_nonneg n B f)
    _ ≤ pref * (C₀ * (n : ℝ) ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left (hC₀ n hn) hpref_pos.le
    _ = (pref * C₀) * (n : ℝ) ^ (-(k : ℝ)) := by ring

/-- **Intrinsic multivariate Jackson rate (`O(n^{-(k+1)})`) on a bounding box `B = cartBox a b`**:
for any nondegenerate box `cartBox a b` (`∀ j, a j < b j`) and `f ∈ C^{k+1}(B)` intrinsically (no
open neighborhood `U ⊇ B` required), `E_n(f; B) ≤ C * n ^ (-(k + 1))`. -/
theorem exists_jackson_bound_succ_of_contDiffOn_cartBox {a b : Fin 3 → ℝ} (hab : ∀ j, a j < b j)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (cartBox a b)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyApproxError n (cartBox a b) f ≤ C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  have hbox : cartBox a b = MvPolynomial.boxIcc a b := by
    ext x; simp [mem_cartBox_iff, MvPolynomial.mem_boxIcc]
  have hf_box : ContDiffOn ℝ (k + 1 : ℕ) f (MvPolynomial.boxIcc a b) := hbox ▸ hf
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    MvPolynomial.exists_totalDegree_le_cube_jackson (d := 3) (r := k + 1) (Nat.succ_pos k) hab
  obtain ⟨M₀, hM₀⟩ := (MvPolynomial.isCompact_boxIcc a b).exists_bound_of_continuousOn
    (hf_box.continuousOn_iteratedFDerivWithin le_rfl (MvPolynomial.uniqueDiffOn_boxIcc hab)).norm
  let M : ℝ := max M₀ 0 + 1
  have hM_bd : ∀ x ∈ MvPolynomial.boxIcc a b,
      ‖iteratedFDerivWithin ℝ (k + 1) f (MvPolynomial.boxIcc a b) x‖ ≤ M := fun x hx ↦ by
    have := hM₀ x hx; rw [Real.norm_eq_abs, abs_norm] at this
    exact this.trans (by dsimp [M]; linarith [le_max_left M₀ 0])
  obtain ⟨F₀, hF₀⟩ := (isCompact_cartBox a b).exists_bound_of_continuousOn hf.continuousOn
  let B₀ : ℝ := max F₀ 0 + 1
  let C : ℝ := max (C₀ * M) (B₀ * ((k + 1 : ℕ) : ℝ) ^ (k + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hC₀_pos (by positivity)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnk : k + 1 ≤ n
  · obtain ⟨p, hp_deg, hp_err⟩ := hC₀ f hf_box M hM_bd n hnk
    refine bestUniformPolyApproxError_le (mul_nonneg hC_pos.le (Real.rpow_nonneg hn_pos.le _))
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp_deg) fun x hx ↦
      (hp_err x (hbox ▸ hx)).trans ((le_of_eq (by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]; ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)))
  · refine bestUniformPolyApproxError_le (mul_nonneg hC_pos.le (Real.rpow_nonneg hn_pos.le _))
      (zero_mem _) fun x hx ↦ ?_
    have hnk_le : (n : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
      gcongr; exact_mod_cast (show n ≤ k + 1 by omega)
    have hnpow_pos : (0 : ℝ) < (n : ℝ) ^ (k + 1) := pow_pos hn_pos _
    calc |f x - MvPolynomial.eval x (0 : MvPolynomial (Fin 3) ℝ)|
        = ‖f x‖ := by simp [Real.norm_eq_abs]
      _ ≤ B₀ := (hF₀ x hx).trans (by dsimp [B₀]; linarith [le_max_left F₀ 0])
      _ = B₀ * ((n : ℝ) ^ (k + 1)) * ((n : ℝ) ^ (k + 1))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hnpow_pos.ne', mul_one]
      _ ≤ B₀ * (((k + 1 : ℕ) : ℝ) ^ (k + 1)) * ((n : ℝ) ^ (k + 1))⁻¹ := by gcongr
      _ = (B₀ * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      _ ≤ C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)

/-- **Intrinsic multivariate Jackson rate (`O(n^{-k})`) on a bounding box `B = cartBox a b`**:
for any nondegenerate box `cartBox a b` and intrinsic `f ∈ C^{k+1}(B)`,
`E_n(f; B) ≤ C * n ^ (-k)` for all `n ≥ 1`. -/
theorem exists_jackson_bound_of_contDiffOn_cartBox {a b : Fin 3 → ℝ} (hab : ∀ j, a j < b j)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (cartBox a b)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyApproxError n (cartBox a b) f ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_jackson_bound_succ_of_contDiffOn_cartBox hab hf
  exact ⟨C, hC_pos, fun n hn ↦ (hC n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast; linarith)) hC_pos.le)⟩

/-- **Remark 2.1 end-to-end `O(n^{-k})` polyhedral quadrature convergence rate** for intrinsic
`f ∈ C^{k+1}(B)` on any bounding box `B = cartBox a b` (matching `main.tex`, lines 163–165). -/
theorem exists_polyhedronQuad_error_rate_of_contDiffOn_cartBox {a b : Fin 3 → ℝ}
    (hab : ∀ j, a j < b j) {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ cartBox a b) {σ : (Fin 3 → ℝ) → ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (cartBox a b)))
    (hσ_nonneg : 0 ≤ᵐ[volume.restrict (cartBox a b)] σ)
    (hσ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < σ x) (hinv : IntegrableOn (fun x ↦ (σ x)⁻¹) Ω)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin 3) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure (cartBox a b) σ) (φ n))
    {P : ∀ n, κ n → Fin 3 → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule 3 (2 * n) (cartBox a b) (weightedBoxMeasure (cartBox a b) σ)
      (P n) (u n))
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (cartBox a b)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(∫ x in Ω, f x) - ∑ i : κ n, polyhedronQuadWeight Ω (φ n) (P n) (u n) i * f (P n i)| ≤
        C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨M, _, hbd⟩ := exists_bound_sum_abs_polyhedronQuadWeight hΩ hΩB (isCompact_cartBox a b)
    hσ_meas hσ_nonneg hσ_pos hinv hφ hQ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_jackson_bound_of_contDiffOn_cartBox hab hf
  let pref : ℝ := volume.real Ω + M + 1
  have hpref_pos : 0 < pref := by linarith [MeasureTheory.measureReal_nonneg (μ := volume) (s := Ω)]
  refine ⟨pref * C₀, mul_pos hpref_pos hC₀_pos, fun n hn ↦ ?_⟩
  calc |(∫ x in Ω, f x) - ∑ i : κ n, polyhedronQuadWeight Ω (φ n) (P n) (u n) i * f (P n i)|
      ≤ (volume.real Ω + ∑ i : κ n, |polyhedronQuadWeight Ω (φ n) (P n) (u n) i|) *
          bestUniformPolyApproxError n (cartBox a b) f :=
        abs_integral_polyhedron_sub_hyperinterpQuad_le hΩ hΩB (isCompact_cartBox a b)
          hσ_meas hσ_nonneg hσ_pos hinv (hφ n) (hQ n) hf.continuousOn
    _ ≤ pref * bestUniformPolyApproxError n (cartBox a b) f := mul_le_mul_of_nonneg_right
        (by dsimp only [pref]; linarith [hbd n]) (bestUniformPolyApproxError_nonneg n _ f)
    _ ≤ pref * (C₀ * (n : ℝ) ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left (hC₀ n hn) hpref_pos.le
    _ = (pref * C₀) * (n : ℝ) ^ (-(k : ℝ)) := by ring

end ApproximationErrorEstimate
/-! ### 3. Chebyshev Basis, Gauss Cube Rules, and End-to-End `CheapQ` -/
section CheapQRealization

/-- Paper-scoped `Fintype` instance on `{α : Fin d → ℕ // ∑ k, α k ≤ n}`. -/
scoped instance fintypeBoundedMultiIndex (d n : ℕ) :
    Fintype {α : Fin d → ℕ // ∑ k, α k ≤ n} :=
  Fintype.ofEquiv (↥(Polynomial.Chebyshev.boundedDegreeMultiIndices d n))
    { toFun := fun α ↦ ⟨α.1, Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff.mp α.2⟩
      invFun := fun α ↦ ⟨α.1, Polynomial.Chebyshev.mem_boundedDegreeMultiIndices_iff.mpr α.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- `orthonormalMvChebyshev d n` is an orthonormal basis for `chebyshevCubeMeasure d`. -/
theorem isOrthonormalMvPolyBasis_orthonormalMvChebyshev (d n : ℕ) :
    IsOrthonormalMvPolyBasis d n (chebyshevCubeMeasure d) (orthonormalMvChebyshev d n) := by
  rw [isOrthonormalMvPolyBasis_iff]
  refine ⟨fun α ↦ orthonormalMvChebyshev_mem_restrictTotalDegree d n α, ?_, ?_,
    integral_eval_orthonormalMvChebyshev_mul d n⟩
  · intro p hp
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
      (top_le_span_orthonormalMvChebyshev d n (x := (⟨p, hp⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) ℝ n)) Submodule.mem_top)
    rw [show p = c.sum fun α a ↦ a • orthonormalMvChebyshev d n α by
      simpa only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul] using
        (congrArg Subtype.val hc).symm]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  · intro α β
    rw [show (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (orthonormalMvChebyshev d n α) *
        MvPolynomial.eval x (orthonormalMvChebyshev d n β)) = fun x ↦ MvPolynomial.eval x
        (orthonormalMvChebyshev d n α * orthonormalMvChebyshev d n β) from funext fun x ↦ by simp]
    exact integrable_eval_mvPolynomial_chebyshevCubeMeasure _

/-- The `(n + 1)^d`-point Gauss–Chebyshev rule is positive and exact on `ℙ_{2n}^d`. -/
theorem isPosMvPolyQuadRule_gaussChebyshevCube (d n : ℕ) : IsPosMvPolyQuadRule d (2 * n)
    (refCube d) (chebyshevCubeMeasure d) (gaussChebyshevCubeNode d n)
    (gaussChebyshevCubeWeight d n) :=
  (isPosMvPolyQuadRule_iff _ _ _ _ _ _).mpr ⟨gaussChebyshevCubeNode_mem_refCube d n,
    gaussChebyshevCubeWeight_pos d n, fun p hp ↦ ⟨integrable_eval_mvPolynomial_chebyshevCubeMeasure
      p, sum_gaussChebyshevCubeWeight_mul_eval d n hp⟩⟩

/-- The `(n + 1)^d`-point Gauss–Legendre rule is positive and exact on `ℙ_{2n}^d`. -/
theorem isPosMvPolyQuadRule_gaussLegendreCube (d n : ℕ) : IsPosMvPolyQuadRule d (2 * n)
    (refCube d) ((volume : Measure (Fin d → ℝ)).restrict (refCube d))
    (gaussLegendreCubeNode d n) (gaussLegendreCubeWeight d n) :=
  (isPosMvPolyQuadRule_iff _ _ _ _ _ _).mpr ⟨gaussLegendreCubeNode_mem_refCube d n,
    gaussLegendreCubeWeight_pos d n, fun p hp ↦
    ⟨(MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact (isCompact_refCube d),
      sum_gaussLegendreCubeWeight_mul_eval d n ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp).trans (by omega)))⟩⟩

/-- Product Chebyshev weight density `∏ k, (1 - x_k^2)^{-1/2}` on `Fin d → ℝ`. -/
def chebyshevCubeDensity (d : ℕ) (x : Fin d → ℝ) : ℝ := ∏ k : Fin d, Real.sqrt (1 - x k ^ 2)⁻¹

theorem chebyshevCubeDensity_def (d : ℕ) (x : Fin d → ℝ) :
    chebyshevCubeDensity d x = ∏ k : Fin d, Real.sqrt (1 - x k ^ 2)⁻¹ := by rfl

@[simp, grind =] theorem chebyshevCubeDensity_apply (d : ℕ) (x : Fin d → ℝ) :
    chebyshevCubeDensity d x = ∏ k : Fin d, Real.sqrt (1 - x k ^ 2)⁻¹ := by rfl

theorem measurable_chebyshevCubeDensity (d : ℕ) : Measurable (chebyshevCubeDensity d) :=
  Finset.measurable_prod Finset.univ fun k _ ↦
    ((measurable_const.sub ((measurable_pi_apply k).pow_const 2)).inv).sqrt

theorem chebyshevCubeDensity_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ chebyshevCubeDensity d x :=
  chebyshevCubeDensity_apply d x ▸ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem chebyshevCubeDensity_inv_eq_prod_sqrt (d : ℕ) (x : Fin d → ℝ) :
    (chebyshevCubeDensity d x)⁻¹ = ∏ k : Fin d, Real.sqrt (1 - x k ^ 2) := by
  rw [chebyshevCubeDensity_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Real.sqrt_inv, inv_inv]

private lemma lintegral_fin_nat_prod_eq_prod (d : ℕ) :
    ∀ (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)] (f : Fin d → ℝ → ℝ≥0∞),
      (∀ i, Measurable (f i)) → ∫⁻ x : Fin d → ℝ, (∏ i : Fin d, f i (x i)) ∂(Measure.pi μ) =
        ∏ i : Fin d, ∫⁻ t, f i t ∂(μ i) := by
  induction d with
  | zero => intro _ _ _ _; simp
  | succ d ih =>
    intro μ _ f hf
    rw [← (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.measurableEmbedding]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin d → ℝ ↦ ∏ j : Fin d, f j.succ (y j))
      (hf 0).aemeasurable (Finset.measurable_prod _ fun j _ ↦
        (hf j.succ).comp (measurable_pi_apply j)).aemeasurable, ih _ _ fun j ↦ hf j.succ]

/-- Identification of `chebyshevCubeMeasure d` with weighted Lebesgue measure on `refCube d`. -/
theorem chebyshevCubeMeasure_eq_withDensity (d : ℕ) : chebyshevCubeMeasure d =
    (volume.restrict (refCube d)).withDensity
      (fun x ↦ ENNReal.ofReal (chebyshevCubeDensity d x)) := by
  rw [chebyshevCubeMeasure_def]; apply Measure.pi_eq; intro s hs; symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x ↦ ENNReal.ofReal (chebyshevCubeDensity d x)) =
      fun x ↦ ∏ k : Fin d, (s k).indicator (fun t ↦ ENNReal.ofReal (Real.sqrt (1 - t ^ 2)⁻¹))
        (x k) := by
    ext x; by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, chebyshevCubeDensity_apply,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ Real.sqrt_nonneg _]
      exact Finset.prod_congr rfl fun k _ ↦ (Set.indicator_of_mem (hx k (Set.mem_univ k))
        (fun t ↦ ENNReal.ofReal (Real.sqrt (1 - t ^ 2)⁻¹))).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨k, hk⟩ := not_forall.mp (Set.mem_univ_pi.not.mp hx)
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)).symm
  rw [hind, show (volume : Measure (Fin d → ℝ)).restrict (refCube d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) by
    rw [refCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]]
  rw [lintegral_fin_nat_prod_eq_prod d _
    (fun k t ↦ (s k).indicator (fun u ↦ ENNReal.ofReal (Real.sqrt (1 - u ^ 2)⁻¹)) t) fun k ↦
      (((measurable_const.sub (measurable_id.pow_const 2)).inv).sqrt.ennreal_ofReal).indicator
        (hs k)]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [lintegral_indicator (hs k), ← withDensity_apply _ (hs k),
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← TauCeti.chebyshevMeasureT_eq_withDensity]

/-- `chebyshevCubeMeasure 3` equals `weightedBoxMeasure (refCube 3) (chebyshevCubeDensity 3)`. -/
theorem chebyshevCubeMeasure_eq_weightedBoxMeasure :
    chebyshevCubeMeasure 3 = weightedBoxMeasure (refCube 3) (chebyshevCubeDensity 3) :=
  weightedBoxMeasure_def (refCube 3) (chebyshevCubeDensity 3) ▸
    chebyshevCubeMeasure_eq_withDensity 3

theorem ae_pos_chebyshevCubeDensity_refCube :
    ∀ᵐ x ∂(volume.restrict (refCube 3)), 0 < chebyshevCubeDensity 3 x := by
  have hae_eq : (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1) =ᵐ[(volume : Measure (Fin 3 → ℝ))]
      refCube 3 := by
    rw [refCube_def, Set.pi_univ_Icc, MeasureTheory.volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc (α := fun _ : Fin 3 ↦ ℝ) (μ := fun _ ↦ (volume : Measure ℝ))
  rw [← Measure.restrict_congr_set hae_eq]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with x hx
  rw [chebyshevCubeDensity_apply]
  refine Finset.prod_pos fun k _ ↦ Real.sqrt_pos.mpr (inv_pos.mpr ?_)
  have hk := hx k (Set.mem_univ k); nlinarith [hk.1, hk.2]

/-- On any measurable `Ω ⊆ refCube 3`, `(chebyshevCubeDensity 3 x)⁻¹` is bounded by `1`. -/
theorem integrableOn_inv_chebyshevCubeDensity_of_subset {Ω : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ refCube 3) :
    IntegrableOn (fun x ↦ (chebyshevCubeDensity 3 x)⁻¹) Ω := by
  refine Measure.integrableOn_of_bounded
    ((measure_mono hΩB).trans_lt (isCompact_refCube 3).measure_lt_top).ne
    ((measurable_chebyshevCubeDensity 3).inv.aestronglyMeasurable) (M := 1) ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  have hxB := hΩB hx; rw [mem_refCube_iff] at hxB
  rw [Real.norm_eq_abs, chebyshevCubeDensity_inv_eq_prod_sqrt,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun k _ ↦ by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg (x k)]

private lemma chebyshevRefCube_hypotheses {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (hΩB : Ω ⊆ refCube 3) :
    AEStronglyMeasurable (chebyshevCubeDensity 3) (volume.restrict (refCube 3)) ∧
      (0 ≤ᵐ[volume.restrict (refCube 3)] chebyshevCubeDensity 3) ∧
      (∀ᵐ x ∂(volume.restrict Ω), 0 < chebyshevCubeDensity 3 x) ∧
      IntegrableOn (fun x ↦ (chebyshevCubeDensity 3 x)⁻¹) Ω ∧
      (∀ n, IsOrthonormalMvPolyBasis 3 n (weightedBoxMeasure (refCube 3)
        (chebyshevCubeDensity 3)) (orthonormalMvChebyshev 3 n)) ∧
      (∀ n, IsPosMvPolyQuadRule 3 (2 * n) (refCube 3) (weightedBoxMeasure (refCube 3)
        (chebyshevCubeDensity 3)) (gaussChebyshevCubeNode 3 n) (gaussChebyshevCubeWeight 3 n)) :=
  ⟨(measurable_chebyshevCubeDensity 3).aestronglyMeasurable,
    Filter.Eventually.of_forall (chebyshevCubeDensity_nonneg 3),
    ae_restrict_of_ae_restrict_of_subset hΩB ae_pos_chebyshevCubeDensity_refCube,
    integrableOn_inv_chebyshevCubeDensity_of_subset hΩ hΩB,
    fun n ↦ chebyshevCubeMeasure_eq_weightedBoxMeasure ▸
      isOrthonormalMvPolyBasis_orthonormalMvChebyshev 3 n,
    fun n ↦ chebyshevCubeMeasure_eq_weightedBoxMeasure ▸
      isPosMvPolyQuadRule_gaussChebyshevCube 3 n⟩

/-- Facet divergence-theorem moment of `orthonormalMvChebyshev 3 n α` on `(ν, c)`. -/
def polyhedronFacetChebyshevMoment {ι : Type*} [Fintype ι] (ν : ι → EuclideanSpace ℝ (Fin 3))
    (c : ι → ℝ) (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) : ℝ := ∑ i : ι, (ν i 0) *
  ∫ p in TauCeti.polyhedronFacet ν c i,
    MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2]

theorem polyhedronFacetChebyshevMoment_def {ι : Type*} [Fintype ι]
    (ν : ι → EuclideanSpace ℝ (Fin 3)) (c : ι → ℝ) (n : ℕ)
    (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) : polyhedronFacetChebyshevMoment ν c n α =
      ∑ i : ι, (ν i 0) * ∫ p in TauCeti.polyhedronFacet ν c i,
        MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2] := by rfl

/-- End-to-end `CheapQ` quadrature weight on `[-1, 1]^3`. -/
def cheapQFacetWeight {ι : Type*} [Fintype ι] (ν : ι → EuclideanSpace ℝ (Fin 3)) (c : ι → ℝ)
    (n : ℕ) (idx : Fin 3 → Fin (n + 1)) : ℝ := gaussChebyshevCubeWeight 3 n idx *
  ∑ α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n},
    MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) (orthonormalMvChebyshev 3 n α) *
      polyhedronFacetChebyshevMoment ν c n α

theorem cheapQFacetWeight_def {ι : Type*} [Fintype ι] (ν : ι → EuclideanSpace ℝ (Fin 3))
    (c : ι → ℝ) (n : ℕ) (idx : Fin 3 → Fin (n + 1)) : cheapQFacetWeight ν c n idx =
      gaussChebyshevCubeWeight 3 n idx * ∑ α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n},
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) (orthonormalMvChebyshev 3 n α) *
          polyhedronFacetChebyshevMoment ν c n α := by rfl

/-- Matrix-vector formula `w = diag(u) * (V * m)` for `cheapQFacetWeight`. -/
theorem cheapQFacetWeightVec_eq_diagonal_mulVec {ι : Type*} [Fintype ι]
    (ν : ι → EuclideanSpace ℝ (Fin 3)) (c : ι → ℝ) (n : ℕ) :
    (fun idx ↦ cheapQFacetWeight ν c n idx) = Matrix.diagonal (gaussChebyshevCubeWeight 3 n) *ᵥ
      (vandermondeEvalMatrix (orthonormalMvChebyshev 3 n) (gaussChebyshevCubeNode 3 n) *ᵥ
        polyhedronFacetChebyshevMoment ν c n) := by
  ext idx; rw [cheapQFacetWeight_def, diagonal_mulVec_vandermondeEvalMatrix]

/-- Equivalence between divergence-moment weights `cheapQFacetWeight` and `polyhedronQuadWeight`
for a bounded open convex polyhedron. -/
theorem cheapQFacetWeight_eq_polyhedronQuadWeight {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c)) (n : ℕ)
    (idx : Fin 3 → Fin (n + 1)) : cheapQFacetWeight ν c n idx =
      polyhedronQuadWeight (WithLp.ofLp '' TauCeti.openPolyhedron ν c)
        (orthonormalMvChebyshev 3 n) (gaussChebyshevCubeNode 3 n)
        (gaussChebyshevCubeWeight 3 n) idx := by
  rw [cheapQFacetWeight_def, polyhedronQuadWeight_apply]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ by
    rw [polyhedronLebesgueMoment_apply, polyhedronFacetChebyshevMoment_def,
      setIntegral_openPolyhedron_orthonormalMvChebyshev hν hdist c hbdd n α]

private lemma measurableSet_ofLp_image_isOpen {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsOpen S) : MeasurableSet (WithLp.ofLp '' S) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  rw [show WithLp.ofLp '' S = e.symm ⁻¹' S from Set.ext fun _ ↦
    ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hx ↦ ⟨e.symm _, hx, rfl⟩⟩]
  exact (hS.preimage e.symm.continuous).measurableSet

/-- **End-to-end `CheapQ` exactness (open convex polyhedron)** inside `[-1, 1]^3`. -/
theorem cheapQ_convexPolyhedron_exact {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hsub : WithLp.ofLp '' TauCeti.openPolyhedron ν c ⊆ refCube 3) (n : ℕ)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in WithLp.ofLp '' TauCeti.openPolyhedron ν c, MvPolynomial.eval x f =
      ∑ idx : Fin 3 → Fin (n + 1),
        cheapQFacetWeight ν c n idx * MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f := by
  have hΩ := measurableSet_ofLp_image_isOpen (TauCeti.isOpen_openPolyhedron ν c)
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ hsub
  rw [integral_polyhedron_eval_eq_sum_polyhedronQuadWeight hΩ hsub
    hσ_meas hσ_nn hσ_pos hinv (hφ n) (hQ n) hf]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [cheapQFacetWeight_eq_polyhedronQuadWeight hν hdist c hbdd n idx]

/-- **End-to-end `CheapQ` exactness (closed convex polyhedron)** inside `[-1, 1]^3`. -/
theorem cheapQ_closedPolyhedron_exact {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hne : (TauCeti.openPolyhedron ν c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hsub : WithLp.ofLp '' TauCeti.closedPolyhedron ν c ⊆ refCube 3) (n : ℕ)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in WithLp.ofLp '' TauCeti.closedPolyhedron ν c, MvPolynomial.eval x f =
      ∑ idx : Fin 3 → Fin (n + 1),
        cheapQFacetWeight ν c n idx * MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f := by
  have hsub_op : WithLp.ofLp '' TauCeti.openPolyhedron ν c ⊆ refCube 3 := (Set.image_mono
    (subset_closure.trans (TauCeti.closure_openPolyhedron_subset_closedPolyhedron ν c))).trans hsub
  rw [← cheapQ_convexPolyhedron_exact hν hdist c hbdd hsub_op n hf]
  have hfront_null : volume (WithLp.ofLp '' frontier (TauCeti.openPolyhedron ν c)) = 0 := by
    refine measure_mono_null (t := ⋃ i : ι, {x : Fin 3 → ℝ | ∑ k : Fin 3, x k * ν i k = c i})
      ?_ (measure_iUnion_null fun i ↦ ?_)
    · rintro x ⟨p, hp, rfl⟩; rw [TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet] at hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simpa [TauCeti.mem_polyhedronHyperplane_iff, PiLp.inner_apply, Fin.sum_univ_three,
        mul_comm] using hi.2
    · let A : AffineSubspace ℝ (Fin 3 → ℝ) :=
        { carrier := {x : Fin 3 → ℝ | ∑ k : Fin 3, x k * ν i k = c i}
          smul_vsub_vadd_mem' := fun t x y z hx hy hz ↦ by
            simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul] at hx hy hz ⊢
            calc ∑ k : Fin 3, (t * (x k - y k) + z k) * ν i k = t * (∑ k : Fin 3, x k * ν i k -
                    ∑ k : Fin 3, y k * ν i k) + ∑ k : Fin 3, z k * ν i k := by
                  simp [Fin.sum_univ_three]; ring
              _ = c i := by rw [hx, hy, hz]; ring }
      by_cases hAne : (A : Set (Fin 3 → ℝ)).Nonempty
      · refine Measure.addHaar_affineSubspace volume A fun htop ↦ ?_; obtain ⟨x₀, hx₀⟩ := hAne
        have h1 : ∑ k : Fin 3, (x₀ k + ν i k) * ν i k = c i := by
          change x₀ + WithLp.ofLp (ν i) ∈ (A : Set (Fin 3 → ℝ)); rw [htop]; trivial
        have hnorm : ∑ k : Fin 3, ν i k * ν i k = 1 := by
          have hsq : ‖ν i‖ ^ 2 = 1 := by rw [hν i, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
          simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, sq] using hsq
        rw [show ∑ k : Fin 3, (x₀ k + ν i k) * ν i k = (∑ k : Fin 3, x₀ k * ν i k) +
            ∑ k : Fin 3, ν i k * ν i k by simp [Fin.sum_univ_three]; ring,
          show ∑ k : Fin 3, x₀ k * ν i k = c i from hx₀, hnorm] at h1; linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hAne
        change volume (A : Set (Fin 3 → ℝ)) = 0; rw [hAne, measure_empty]
  have hcl_fr : TauCeti.closedPolyhedron ν c =
      TauCeti.openPolyhedron ν c ∪ frontier (TauCeti.openPolyhedron ν c) := by
    rw [← TauCeti.closure_openPolyhedron_eq_closedPolyhedron hne,
      (TauCeti.isOpen_openPolyhedron ν c).frontier_eq, Set.union_sdiff_cancel subset_closure]
  refine setIntegral_congr_set ?_; symm; rw [hcl_fr, Set.image_union, ae_eq_set]
  exact ⟨measure_mono_null (fun _ hx ↦ False.elim (hx.2 (Or.inl hx.1))) measure_empty,
    measure_mono_null (fun _ hx ↦ hx.1.resolve_left hx.2) hfront_null⟩

/-- **End-to-end `CheapQ` asymptotic stability (convex polyhedron)**. -/
theorem cheapQ_convexPolyhedron_tendsto_volume {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hsub : WithLp.ofLp '' TauCeti.openPolyhedron ν c ⊆ refCube 3) :
    Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1), |cheapQFacetWeight ν c n idx|)
      Filter.atTop (nhds (volume.real (WithLp.ofLp '' TauCeti.openPolyhedron ν c))) := by
  have hΩ := measurableSet_ofLp_image_isOpen (TauCeti.isOpen_openPolyhedron ν c)
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ hsub
  exact (tendsto_sum_abs_polyhedronQuadWeight hΩ hsub (isCompact_refCube 3)
    hσ_meas hσ_nn hσ_pos hinv hφ hQ).congr fun n ↦ Finset.sum_congr rfl fun idx _ ↦ by
      rw [← cheapQFacetWeight_eq_polyhedronQuadWeight hν hdist c hbdd n idx]

/-- **End-to-end `CheapQ` quadrature error bound (convex polyhedron)** for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_convexPolyhedron_error_bound {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hsub : WithLp.ofLp '' TauCeti.openPolyhedron ν c ⊆ refCube 3) (n : ℕ)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f (refCube 3)) :
    |(∫ x in WithLp.ofLp '' TauCeti.openPolyhedron ν c, f x) - ∑ idx : Fin 3 → Fin (n + 1),
        cheapQFacetWeight ν c n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤
      (volume.real (WithLp.ofLp '' TauCeti.openPolyhedron ν c) + ∑ idx : Fin 3 → Fin (n + 1),
        |cheapQFacetWeight ν c n idx|) * bestUniformPolyApproxError n (refCube 3) f :=
  abs_integral_polyhedron_sub_quad_le
    (measurableSet_ofLp_image_isOpen (TauCeti.isOpen_openPolyhedron ν c)) hsub
    (isCompact_refCube 3) hf (gaussChebyshevCubeNode_mem_refCube 3 n)
    fun _ hp ↦ cheapQ_convexPolyhedron_exact hν hdist c hbdd hsub n hp

/-- **End-to-end `CheapQ` Jackson convergence rate (convex polyhedron)** for intrinsic
`f ∈ C^{k+1}([-1, 1]^3)` (no open neighborhood `U` required). -/
theorem cheapQ_convexPolyhedron_error_rate {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hsub : WithLp.ofLp '' TauCeti.openPolyhedron ν c ⊆ refCube 3)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(∫ x in WithLp.ofLp '' TauCeti.openPolyhedron ν c, f x) -
      ∑ idx : Fin 3 → Fin (n + 1), cheapQFacetWeight ν c n idx *
        f (gaussChebyshevCubeNode 3 n idx)| ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  have hΩ := measurableSet_ofLp_image_isOpen (TauCeti.isOpen_openPolyhedron ν c)
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ hsub
  have hab : ∀ j : Fin 3, (-1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hbox : refCube 3 = cartBox (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    rw [refCube_def, cartBox_def]
  obtain ⟨C, hC_pos, hC⟩ := exists_polyhedronQuad_error_rate_of_contDiffOn_cartBox hab hΩ
    (hbox ▸ hsub) (hbox ▸ hσ_meas) (hbox ▸ hσ_nn) hσ_pos hinv
    (fun n ↦ hbox ▸ hφ n) (fun n ↦ hbox ▸ hQ n) (hbox ▸ hf)
  exact ⟨C, hC_pos, fun n hn ↦ by
    rw [Finset.sum_congr rfl fun idx _ ↦ by
      rw [cheapQFacetWeight_eq_polyhedronQuadWeight hν hdist c hbdd n idx]]; exact hC n hn⟩

/-- Facet divergence-theorem moment summed across a finite disjoint decomposition `K`. -/
def biUnionPolyhedraFacetChebyshevMoment {α_idx : Type*} {ι : α_idx → Type*} [∀ a, Fintype (ι a)]
    (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ) (n : ℕ)
    (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) : ℝ :=
  ∑ a ∈ K, polyhedronFacetChebyshevMoment (ν a) (c a) n α

theorem biUnionPolyhedraFacetChebyshevMoment_def {α_idx : Type*} {ι : α_idx → Type*}
    [∀ a, Fintype (ι a)] (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3))
    (c : ∀ a, ι a → ℝ) (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) :
    biUnionPolyhedraFacetChebyshevMoment K ν c n α =
      ∑ a ∈ K, polyhedronFacetChebyshevMoment (ν a) (c a) n α := by rfl

/-- End-to-end `CheapQ` quadrature weight for a finite disjoint union of convex polyhedra. -/
def cheapQBiUnionFacetWeight {α_idx : Type*} {ι : α_idx → Type*} [∀ a, Fintype (ι a)]
    (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ) (n : ℕ)
    (idx : Fin 3 → Fin (n + 1)) : ℝ := gaussChebyshevCubeWeight 3 n idx *
  ∑ α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n},
    MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) (orthonormalMvChebyshev 3 n α) *
      biUnionPolyhedraFacetChebyshevMoment K ν c n α

theorem cheapQBiUnionFacetWeight_def {α_idx : Type*} {ι : α_idx → Type*} [∀ a, Fintype (ι a)]
    (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ) (n : ℕ)
    (idx : Fin 3 → Fin (n + 1)) : cheapQBiUnionFacetWeight K ν c n idx =
      gaussChebyshevCubeWeight 3 n idx * ∑ α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n},
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) (orthonormalMvChebyshev 3 n α) *
          biUnionPolyhedraFacetChebyshevMoment K ν c n α := by rfl

/-- Equivalence between `cheapQBiUnionFacetWeight` and `polyhedronQuadWeight` over a finite
disjoint polyhedral union. -/
theorem cheapQBiUnionFacetWeight_eq_polyhedronQuadWeight {α_idx : Type*} {ι : α_idx → Type*}
    [∀ a, Fintype (ι a)] (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3))
    (c : ∀ a, ι a → ℝ) (hν : ∀ a ∈ K, ∀ i, ‖ν a i‖ = 1)
    (hdist : ∀ a ∈ K, Pairwise fun i j ↦ ν a i ≠ ν a j)
    (hbdd : ∀ a ∈ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν a) (c a)))
    (hdisj : (K : Set α_idx).Pairwise (fun a b ↦ Disjoint
      (TauCeti.openPolyhedron (ν a) (c a)) (TauCeti.openPolyhedron (ν b) (c b))))
    (n : ℕ) (idx : Fin 3 → Fin (n + 1)) : cheapQBiUnionFacetWeight K ν c n idx =
      polyhedronQuadWeight (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a))
        (orthonormalMvChebyshev 3 n) (gaussChebyshevCubeNode 3 n)
        (gaussChebyshevCubeWeight 3 n) idx := by
  rw [cheapQBiUnionFacetWeight_def, polyhedronQuadWeight_apply]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [polyhedronLebesgueMoment_apply, biUnionPolyhedraFacetChebyshevMoment_def,
    setIntegral_biUnion_polyhedra_orthonormalMvChebyshev K ν c hν hdist hbdd hdisj n α]; rfl

private lemma measurableSet_biUnion_polyhedra {α_idx : Type*} {ι : α_idx → Type*}
    (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ)
    [∀ a, Finite (ι a)] :
    MeasurableSet (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)) :=
  MeasurableSet.biUnion (Finset.countable_toSet K) fun a _ ↦
    measurableSet_ofLp_image_isOpen (TauCeti.isOpen_openPolyhedron (ν a) (c a))

/-- **End-to-end `CheapQ` exactness (finite disjoint union)** inside `[-1, 1]^3`. -/
theorem cheapQ_biUnion_polyhedra_exact {α_idx : Type*} {ι : α_idx → Type*} [∀ a, Fintype (ι a)]
    (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ)
    (hν : ∀ a ∈ K, ∀ i, ‖ν a i‖ = 1) (hdist : ∀ a ∈ K, Pairwise fun i j ↦ ν a i ≠ ν a j)
    (hbdd : ∀ a ∈ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν a) (c a)))
    (hdisj : (K : Set α_idx).Pairwise (fun a b ↦ Disjoint
      (TauCeti.openPolyhedron (ν a) (c a)) (TauCeti.openPolyhedron (ν b) (c b))))
    (hsub : (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)) ⊆ refCube 3) (n : ℕ)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in ⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a), MvPolynomial.eval x f =
      ∑ idx : Fin 3 → Fin (n + 1), cheapQBiUnionFacetWeight K ν c n idx *
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f := by
  have hΩ := measurableSet_biUnion_polyhedra K ν c
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ hsub
  rw [integral_polyhedron_eval_eq_sum_polyhedronQuadWeight hΩ hsub
    hσ_meas hσ_nn hσ_pos hinv (hφ n) (hQ n) hf]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [cheapQBiUnionFacetWeight_eq_polyhedronQuadWeight K ν c hν hdist hbdd hdisj n idx]

/-- **End-to-end `CheapQ` asymptotic stability (finite disjoint union)**. -/
theorem cheapQ_biUnion_polyhedra_tendsto_volume {α_idx : Type*} {ι : α_idx → Type*}
    [∀ a, Fintype (ι a)] (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3))
    (c : ∀ a, ι a → ℝ) (hν : ∀ a ∈ K, ∀ i, ‖ν a i‖ = 1)
    (hdist : ∀ a ∈ K, Pairwise fun i j ↦ ν a i ≠ ν a j)
    (hbdd : ∀ a ∈ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν a) (c a)))
    (hdisj : (K : Set α_idx).Pairwise (fun a b ↦ Disjoint
      (TauCeti.openPolyhedron (ν a) (c a)) (TauCeti.openPolyhedron (ν b) (c b))))
    (hsub : (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)) ⊆ refCube 3) :
    Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1), |cheapQBiUnionFacetWeight K ν c n idx|)
      Filter.atTop (nhds (volume.real
        (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)))) := by
  have hΩ := measurableSet_biUnion_polyhedra K ν c
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ hsub
  exact (tendsto_sum_abs_polyhedronQuadWeight hΩ hsub (isCompact_refCube 3)
    hσ_meas hσ_nn hσ_pos hinv hφ hQ).congr fun n ↦ Finset.sum_congr rfl fun idx _ ↦ by
      rw [← cheapQBiUnionFacetWeight_eq_polyhedronQuadWeight K ν c hν hdist hbdd hdisj n idx]

/-- **End-to-end `CheapQ` error bound (finite disjoint union)** for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_biUnion_polyhedra_error_bound {α_idx : Type*} {ι : α_idx → Type*}
    [∀ a, Fintype (ι a)] (K : Finset α_idx) (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3))
    (c : ∀ a, ι a → ℝ) (hν : ∀ a ∈ K, ∀ i, ‖ν a i‖ = 1)
    (hdist : ∀ a ∈ K, Pairwise fun i j ↦ ν a i ≠ ν a j)
    (hbdd : ∀ a ∈ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν a) (c a)))
    (hdisj : (K : Set α_idx).Pairwise (fun a b ↦ Disjoint
      (TauCeti.openPolyhedron (ν a) (c a)) (TauCeti.openPolyhedron (ν b) (c b))))
    (hsub : (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)) ⊆ refCube 3) (n : ℕ)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f (refCube 3)) :
    |(∫ x in ⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a), f x) -
        ∑ idx : Fin 3 → Fin (n + 1), cheapQBiUnionFacetWeight K ν c n idx *
          f (gaussChebyshevCubeNode 3 n idx)| ≤
      (volume.real (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)) +
          ∑ idx : Fin 3 → Fin (n + 1), |cheapQBiUnionFacetWeight K ν c n idx|) *
        bestUniformPolyApproxError n (refCube 3) f :=
  abs_integral_polyhedron_sub_quad_le (measurableSet_biUnion_polyhedra K ν c) hsub
    (isCompact_refCube 3) hf (gaussChebyshevCubeNode_mem_refCube 3 n)
    fun _ hp ↦ cheapQ_biUnion_polyhedra_exact K ν c hν hdist hbdd hdisj hsub n hp

/-- Intrinsic exterior-face Chebyshev moment `∑ i, (ν i 0) * ∫_{F i} Φ_α ∂μHE[2]` for an
un-decomposed polyhedral domain (no convex decomposition required). -/
def polyhedralDomainChebyshevMoment {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) : ℝ :=
  ∑ i : ι, (ν i 0) *
    ∫ p in F i, MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2]

theorem polyhedralDomainChebyshevMoment_def {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) : polyhedralDomainChebyshevMoment F ν n α =
      ∑ i : ι, (ν i 0) * ∫ p in F i,
        MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2] := by rfl

/-- End-to-end `CheapQ` quadrature weight computed directly from exterior faces `(F, ν)` of an
un-decomposed bounded Lipschitz polyhedral domain inside `[-1, 1]^3`. -/
def cheapQPolyhedralDomainWeight {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (n : ℕ) (idx : Fin 3 → Fin (n + 1)) : ℝ := gaussChebyshevCubeWeight 3 n idx *
  ∑ α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}, MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx)
    (orthonormalMvChebyshev 3 n α) * polyhedralDomainChebyshevMoment F ν n α

theorem cheapQPolyhedralDomainWeight_def {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (n : ℕ) (idx : Fin 3 → Fin (n + 1)) : cheapQPolyhedralDomainWeight F ν n idx =
      gaussChebyshevCubeWeight 3 n idx * ∑ α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n},
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) (orthonormalMvChebyshev 3 n α) *
          polyhedralDomainChebyshevMoment F ν n α := by rfl

/-- Matrix-vector formula `w = diag(u) * (V * m)` for `cheapQPolyhedralDomainWeight`. -/
theorem cheapQPolyhedralDomainWeightVec_eq_diagonal_mulVec {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    (fun idx ↦ cheapQPolyhedralDomainWeight F ν n idx) = Matrix.diagonal (gaussChebyshevCubeWeight
      3 n) *ᵥ (vandermondeEvalMatrix (orthonormalMvChebyshev 3 n)
        (gaussChebyshevCubeNode 3 n) *ᵥ polyhedralDomainChebyshevMoment F ν n) := by
  ext idx; rw [cheapQPolyhedralDomainWeight_def, diagonal_mulVec_vandermondeEvalMatrix]

/-- Equivalence between exterior-face weights `cheapQPolyhedralDomainWeight` and
`polyhedronQuadWeight` on any un-decomposed bounded Lipschitz polyhedral domain `Ω`. -/
theorem cheapQPolyhedralDomainWeight_eq_polyhedronQuadWeight {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (hFm : ∀ i, MeasurableSet (F i)) (hν : ∀ i, ‖ν i‖ = 1)
    (hcov : μHE[2] (frontier Ω \ ⋃ i : ι, F i) = 0) (hF_sub : ∀ i, F i ⊆ frontier Ω)
    (hF_disj : Pairwise fun i j ↦ μHE[2] (F i ∩ F j) = 0)
    (hF_half : ∀ i, ∀ᵐ p ∂(μHE[2].restrict (F i)),
      ∃ δ > 0, Ω =ᵐ[volume.restrict (Metric.ball p δ)] {z | ⟪z, ν i⟫_ℝ < ⟪p, ν i⟫_ℝ})
    (n : ℕ) (idx : Fin 3 → Fin (n + 1)) :
    cheapQPolyhedralDomainWeight F ν n idx = polyhedronQuadWeight (WithLp.ofLp '' Ω)
      (orthonormalMvChebyshev 3 n) (gaussChebyshevCubeNode 3 n)
      (gaussChebyshevCubeWeight 3 n) idx := by
  rw [cheapQPolyhedralDomainWeight_def, polyhedronQuadWeight_apply]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ by
    rw [polyhedronLebesgueMoment_apply, polyhedralDomainChebyshevMoment_def,
      setIntegral_polyhedralDomain_orthonormalMvChebyshev hΩ F ν hFm hν hcov hF_sub hF_disj
        hF_half n α]

/-- **End-to-end `CheapQ` exactness on an un-decomposed bounded Lipschitz polyhedral domain**
`Ω` inside `[-1, 1]^3` (`main.tex`, Section 3 Step `(ii)`). -/
theorem cheapQ_polyhedralDomain_exact {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (hFm : ∀ i, MeasurableSet (F i)) (hν : ∀ i, ‖ν i‖ = 1)
    (hcov : μHE[2] (frontier Ω \ ⋃ i : ι, F i) = 0) (hF_sub : ∀ i, F i ⊆ frontier Ω)
    (hF_disj : Pairwise fun i j ↦ μHE[2] (F i ∩ F j) = 0)
    (hF_half : ∀ i, ∀ᵐ p ∂(μHE[2].restrict (F i)),
      ∃ δ > 0, Ω =ᵐ[volume.restrict (Metric.ball p δ)] {z | ⟪z, ν i⟫_ℝ < ⟪p, ν i⟫_ℝ})
    (hsub : WithLp.ofLp '' Ω ⊆ refCube 3) (n : ℕ)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ x in WithLp.ofLp '' Ω, MvPolynomial.eval x f = ∑ idx : Fin 3 → Fin (n + 1),
      cheapQPolyhedralDomainWeight F ν n idx *
        MvPolynomial.eval (gaussChebyshevCubeNode 3 n idx) f := by
  have hΩm := measurableSet_ofLp_image_isOpen hΩ.isOpen
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩm hsub
  rw [integral_polyhedron_eval_eq_sum_polyhedronQuadWeight hΩm hsub hσ_meas hσ_nn hσ_pos hinv
    (hφ n) (hQ n) hf]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [cheapQPolyhedralDomainWeight_eq_polyhedronQuadWeight hΩ F ν hFm hν hcov hF_sub hF_disj
      hF_half n idx]

/-- **End-to-end `CheapQ` asymptotic stability on an un-decomposed polyhedral domain** `Ω`. -/
theorem cheapQ_polyhedralDomain_tendsto_volume {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (hFm : ∀ i, MeasurableSet (F i)) (hν : ∀ i, ‖ν i‖ = 1)
    (hcov : μHE[2] (frontier Ω \ ⋃ i : ι, F i) = 0) (hF_sub : ∀ i, F i ⊆ frontier Ω)
    (hF_disj : Pairwise fun i j ↦ μHE[2] (F i ∩ F j) = 0)
    (hF_half : ∀ i, ∀ᵐ p ∂(μHE[2].restrict (F i)),
      ∃ δ > 0, Ω =ᵐ[volume.restrict (Metric.ball p δ)] {z | ⟪z, ν i⟫_ℝ < ⟪p, ν i⟫_ℝ})
    (hsub : WithLp.ofLp '' Ω ⊆ refCube 3) :
    Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1), |cheapQPolyhedralDomainWeight F ν n idx|)
      Filter.atTop (nhds (volume.real (WithLp.ofLp '' Ω))) := by
  have hΩm := measurableSet_ofLp_image_isOpen hΩ.isOpen
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩm hsub
  exact (tendsto_sum_abs_polyhedronQuadWeight hΩm hsub (isCompact_refCube 3)
    hσ_meas hσ_nn hσ_pos hinv hφ hQ).congr fun n ↦ Finset.sum_congr rfl fun idx _ ↦ by
      rw [← cheapQPolyhedralDomainWeight_eq_polyhedronQuadWeight hΩ F ν hFm hν hcov hF_sub
        hF_disj hF_half n idx]

/-- **End-to-end `CheapQ` quadrature error bound on an un-decomposed polyhedral domain** `Ω`
for `f ∈ C([-1, 1]^3)`. -/
theorem cheapQ_polyhedralDomain_error_bound {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (hFm : ∀ i, MeasurableSet (F i)) (hν : ∀ i, ‖ν i‖ = 1)
    (hcov : μHE[2] (frontier Ω \ ⋃ i : ι, F i) = 0) (hF_sub : ∀ i, F i ⊆ frontier Ω)
    (hF_disj : Pairwise fun i j ↦ μHE[2] (F i ∩ F j) = 0)
    (hF_half : ∀ i, ∀ᵐ p ∂(μHE[2].restrict (F i)),
      ∃ δ > 0, Ω =ᵐ[volume.restrict (Metric.ball p δ)] {z | ⟪z, ν i⟫_ℝ < ⟪p, ν i⟫_ℝ})
    (hsub : WithLp.ofLp '' Ω ⊆ refCube 3) (n : ℕ)
    {f : (Fin 3 → ℝ) → ℝ} (hf : ContinuousOn f (refCube 3)) :
    |(∫ x in WithLp.ofLp '' Ω, f x) - ∑ idx : Fin 3 → Fin (n + 1),
        cheapQPolyhedralDomainWeight F ν n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤
      (volume.real (WithLp.ofLp '' Ω) + ∑ idx : Fin 3 → Fin (n + 1),
        |cheapQPolyhedralDomainWeight F ν n idx|) * bestUniformPolyApproxError n (refCube 3) f :=
  abs_integral_polyhedron_sub_quad_le (measurableSet_ofLp_image_isOpen hΩ.isOpen) hsub
    (isCompact_refCube 3) hf (gaussChebyshevCubeNode_mem_refCube 3 n)
    fun _ hp ↦ cheapQ_polyhedralDomain_exact hΩ F ν hFm hν hcov hF_sub hF_disj hF_half hsub n hp

/-- **End-to-end `CheapQ` Jackson convergence rate on an un-decomposed polyhedral domain** `Ω`
for intrinsic `f ∈ C^{k+1}([-1, 1]^3)`. -/
theorem cheapQ_polyhedralDomain_error_rate {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (hFm : ∀ i, MeasurableSet (F i)) (hν : ∀ i, ‖ν i‖ = 1)
    (hcov : μHE[2] (frontier Ω \ ⋃ i : ι, F i) = 0) (hF_sub : ∀ i, F i ⊆ frontier Ω)
    (hF_disj : Pairwise fun i j ↦ μHE[2] (F i ∩ F j) = 0)
    (hF_half : ∀ i, ∀ᵐ p ∂(μHE[2].restrict (F i)),
      ∃ δ > 0, Ω =ᵐ[volume.restrict (Metric.ball p δ)] {z | ⟪z, ν i⟫_ℝ < ⟪p, ν i⟫_ℝ})
    (hsub : WithLp.ofLp '' Ω ⊆ refCube 3)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (refCube 3)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(∫ x in WithLp.ofLp '' Ω, f x) - ∑ idx : Fin 3 → Fin (n + 1),
      cheapQPolyhedralDomainWeight F ν n idx * f (gaussChebyshevCubeNode 3 n idx)| ≤
        C * (n : ℝ) ^ (-(k : ℝ)) := by
  have hΩm := measurableSet_ofLp_image_isOpen hΩ.isOpen
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩm hsub
  have hab : ∀ j : Fin 3, (-1 : ℝ) < 1 := fun _ ↦ by norm_num
  have hbox : refCube 3 = cartBox (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    rw [refCube_def, cartBox_def]
  obtain ⟨C, hC_pos, hC⟩ := exists_polyhedronQuad_error_rate_of_contDiffOn_cartBox hab hΩm
    (hbox ▸ hsub) (hbox ▸ hσ_meas) (hbox ▸ hσ_nn) hσ_pos hinv
    (fun n ↦ hbox ▸ hφ n) (fun n ↦ hbox ▸ hQ n) (hbox ▸ hf)
  exact ⟨C, hC_pos, fun n hn ↦ by
    rw [Finset.sum_congr rfl fun idx _ ↦ by
      rw [cheapQPolyhedralDomainWeight_eq_polyhedronQuadWeight hΩ F ν hFm hν hcov hF_sub
        hF_disj hF_half n idx]]; exact hC n hn⟩

end CheapQRealization
/-! ### 4. Affine Transfer onto Arbitrary Cartesian Bounding Boxes -/
section BoxAffineTransfer

/-- Transformed density `(boxJacobian a b)⁻¹ * σ (boxToRef a b y)` on `cartBox a b`. -/
def boxWeightedDensity (a b : Fin 3 → ℝ) (σ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (boxJacobian a b)⁻¹ * σ (boxToRef a b y)

theorem boxWeightedDensity_def (a b : Fin 3 → ℝ) (σ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    boxWeightedDensity a b σ y = (boxJacobian a b)⁻¹ * σ (boxToRef a b y) := by rfl

@[simp, grind =] theorem boxWeightedDensity_apply (a b : Fin 3 → ℝ) (σ : (Fin 3 → ℝ) → ℝ)
    (y : Fin 3 → ℝ) :
    boxWeightedDensity a b σ y = (boxJacobian a b)⁻¹ * σ (boxToRef a b y) := by rfl

/-- Pushforward of `weightedBoxMeasure (refCube 3) σ` along `boxFromRef a b` equals
`weightedBoxMeasure (cartBox a b) (boxWeightedDensity a b σ)`. -/
theorem map_boxFromRef_weightedBoxMeasure {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k)
    (σ : (Fin 3 → ℝ) → ℝ) : Measure.map (boxFromRef a b) (weightedBoxMeasure (refCube 3) σ) =
      weightedBoxMeasure (cartBox a b) (boxWeightedDensity a b σ) := by
  have hmap_wd := (boxMeasurableEquiv hab).map_withDensity (volume.restrict (refCube 3))
    (fun x ↦ ENNReal.ofReal (σ x))
  simp_rw [boxMeasurableEquiv_symm_apply] at hmap_wd
  rw [funext (boxMeasurableEquiv_apply hab)] at hmap_wd
  rw [weightedBoxMeasure_def, weightedBoxMeasure_def, hmap_wd,
    show Measure.map (boxFromRef a b) (volume.restrict (refCube 3)) =
      ENNReal.ofReal (boxJacobian a b)⁻¹ • (volume.restrict (cartBox a b)) by
    rw [← preimage_boxFromRef_cartBox hab, ← Measure.restrict_map
      (continuous_boxFromRef a b).measurable (measurableSet_cartBox a b),
      map_boxFromRef_volume hab, Measure.restrict_smul]]
  ext s hs; rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun hs fun y _ ↦ by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (boxJacobian_pos hab).le), boxWeightedDensity_def]

private def boxPushforwardPoly {d : ℕ} (a b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ := MvPolynomial.aeval (fun k ↦ MvPolynomial.C ((a k + b k) / 2) +
  MvPolynomial.C ((b k - a k) / 2) * MvPolynomial.X k) p

private lemma boxPullbackPoly_boxPushforwardPoly {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) (p : MvPolynomial (Fin d) ℝ) :
    boxPullbackPoly a b (boxPushforwardPoly a b p) = p := by
  have hcomp : (MvPolynomial.aeval fun k : Fin d ↦ MvPolynomial.C (2 / (b k - a k)) *
      MvPolynomial.X k - MvPolynomial.C ((a k + b k) / (b k - a k))).comp
      (MvPolynomial.aeval fun k ↦ MvPolynomial.C ((a k + b k) / 2) +
        MvPolynomial.C ((b k - a k) / 2) * MvPolynomial.X k) =
      AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := MvPolynomial.algHom_ext fun k ↦ by
    have hne : b k - a k ≠ 0 := sub_ne_zero.mpr (hab k).ne'
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, MvPolynomial.aeval_X,
      map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul,
      show (b k - a k) / 2 * (2 / (b k - a k)) = 1 by field_simp [hne],
      show (b k - a k) / 2 * ((a k + b k) / (b k - a k)) = (a k + b k) / 2 by field_simp [hne],
      map_one, one_mul]; ring
  rw [boxPullbackPoly_def]; exact AlgHom.congr_fun hcomp p

private lemma totalDegree_boxPushforwardPoly_le {d n : ℕ} (a b : Fin d → ℝ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    boxPushforwardPoly a b p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
  classical
  rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
  let fFrom : Fin d → MvPolynomial (Fin d) ℝ := fun k ↦
    MvPolynomial.C ((a k + b k) / 2) + MvPolynomial.C ((b k - a k) / 2) * MvPolynomial.X k
  have hlin : ∀ k : Fin d, (fFrom k).totalDegree ≤ 1 := fun k ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp [MvPolynomial.X])))
  change (MvPolynomial.aeval fFrom p).totalDegree ≤ n
  conv_lhs => rw [show p = ∑ s ∈ p.support, p.coeff s • MvPolynomial.monomial s (1 : ℝ) by
    conv_lhs => rw [MvPolynomial.as_sum p]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [MvPolynomial.smul_monomial], map_sum]
  refine (MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_).trans hp
  rw [map_smul]; refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [show MvPolynomial.aeval fFrom (MvPolynomial.monomial s (1 : ℝ)) = ∏ k : Fin d, fFrom k ^ s k
    by rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
      map_prod]; exact Finset.prod_congr rfl fun k _ ↦ by simp]
  exact (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
    (((Finset.sum_le_sum fun k _ ↦ MvPolynomial.totalDegree_pow _ _).trans
      (Finset.sum_le_sum fun k _ ↦ by simpa using Nat.mul_le_mul_left (s k) (hlin k))).trans
      (by simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs))

/-- Affine transfer of an orthonormal basis `φ` to `Measure.map (boxFromRef a b) μ_ref`. -/
theorem isOrthonormalMvPolyBasis_boxPullback {d n : ℕ} {ι : Type*} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) {μ_ref : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ_ref φ) : IsOrthonormalMvPolyBasis d n
      (Measure.map (boxFromRef a b) μ_ref) (fun j ↦ boxPullbackPoly a b (φ j)) := by
  classical
  rw [isOrthonormalMvPolyBasis_iff] at hφ ⊢
  refine ⟨fun j ↦ boxPullbackPoly_mem_restrictTotalDegree a b (hφ.1 j), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
      (hφ.2.1 (totalDegree_boxPushforwardPoly_le a b hp))
    rw [show p = c.sum fun j r ↦ r • boxPullbackPoly a b (φ j) by
      have hback := congrArg (boxPullbackPoly a b) hc
      rw [boxPullbackPoly_boxPushforwardPoly hab] at hback
      rw [← hback, Finsupp.sum, Finsupp.sum, boxPullbackPoly_def, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, ← boxPullbackPoly_def]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro j k
    rw [integrable_map_measure (g := fun y ↦ MvPolynomial.eval y (boxPullbackPoly a b (φ j)) *
        MvPolynomial.eval y (boxPullbackPoly a b (φ k)))
      ((MvPolynomial.continuous_eval _).mul (MvPolynomial.continuous_eval _)).aestronglyMeasurable
      (continuous_boxFromRef a b).measurable.aemeasurable]
    simpa [Function.comp_def, eval_boxPullbackPoly hab, boxToRef_boxFromRef hab] using hφ.2.2.1 j k
  · intro j k; rw [integral_map_boxFromRef hab]
    simpa [eval_boxPullbackPoly hab, boxToRef_boxFromRef hab] using hφ.2.2.2 j k

/-- Affine transfer of a positive quadrature rule `(P, u)` on `refCube d` to `cartBox a b`. -/
theorem isPosMvPolyQuadRule_boxFromRef {d m : ℕ} {κ : Type*} [Fintype κ] {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) {μ_ref : Measure (Fin d → ℝ)} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    (hQ : IsPosMvPolyQuadRule d m (refCube d) μ_ref P u) : IsPosMvPolyQuadRule d m (cartBox a b)
      (Measure.map (boxFromRef a b) μ_ref) (fun i ↦ boxFromRef a b (P i)) u := by
  rw [isPosMvPolyQuadRule_iff] at hQ ⊢
  refine ⟨fun i ↦ (boxFromRef_mem_cartBox_iff hab (P i)).mpr (hQ.1 i), hQ.2.1, fun p hp ↦ ?_⟩
  let q := boxPushforwardPoly a b p
  have hq_eval : ∀ x : Fin d → ℝ, MvPolynomial.eval x q = MvPolynomial.eval (boxFromRef a b x) p :=
    fun x ↦ (boxToRef_boxFromRef hab x ▸ boxPullbackPoly_boxPushforwardPoly hab p ▸
      eval_boxPullbackPoly hab q (boxFromRef a b x)).symm
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (MvPolynomial.continuous_eval p).aestronglyMeasurable
      (continuous_boxFromRef a b).measurable.aemeasurable]
    simpa [Function.comp_def, ← hq_eval] using
      (hQ.2.2 q (totalDegree_boxPushforwardPoly_le a b hp)).1
  · rw [integral_map_boxFromRef hab]
    simpa [← hq_eval] using (hQ.2.2 q (totalDegree_boxPushforwardPoly_le a b hp)).2

/-- Affine transfer of Lebesgue integration from `Ω ⊆ cartBox a b` to `boxToRef a b '' Ω`. -/
theorem setIntegral_polyhedron_boxTransfer {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k)
    {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (f : (Fin 3 → ℝ) → ℝ) :
    ∫ y in Ω, f y = boxJacobian a b * ∫ x in boxToRef a b '' Ω, f (boxFromRef a b x) := by
  have hJ_pos : 0 < boxJacobian a b := boxJacobian_pos hab
  have hpre : boxFromRef a b ⁻¹' Ω = boxToRef a b '' Ω := Set.ext fun x ↦
    ⟨fun hx ↦ ⟨boxFromRef a b x, hx, boxToRef_boxFromRef hab x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa [boxFromRef_boxToRef hab y] using hy⟩
  rw [show (volume : Measure (Fin 3 → ℝ)).restrict Ω = ENNReal.ofReal (boxJacobian a b) •
      Measure.map (boxFromRef a b) (volume.restrict (boxToRef a b '' Ω)) by
    rw [← hpre, ← Measure.restrict_map (continuous_boxFromRef a b).measurable hΩ,
      map_boxFromRef_volume hab, Measure.restrict_smul, smul_smul,
      ← ENNReal.ofReal_mul hJ_pos.le, mul_inv_cancel₀ hJ_pos.ne', ENNReal.ofReal_one, one_smul],
    integral_smul_measure, ENNReal.toReal_ofReal hJ_pos.le, smul_eq_mul,
    integral_map_boxFromRef hab]

/-- Affine transfer of polyhedral quadrature weights: `w_box = boxJacobian a b * w_ref`. -/
theorem polyhedronQuadWeight_boxTransfer {ι κ : Type*} [Fintype ι] {a b : Fin 3 → ℝ}
    (hab : ∀ k, a k < b k) {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (φ : ι → MvPolynomial (Fin 3) ℝ) (P : κ → Fin 3 → ℝ) (u : κ → ℝ) (i : κ) :
    polyhedronQuadWeight Ω (fun j ↦ boxPullbackPoly a b (φ j))
        (fun k ↦ boxFromRef a b (P k)) u i =
      boxJacobian a b * polyhedronQuadWeight (boxToRef a b '' Ω) φ P u i := by
  rw [polyhedronQuadWeight_apply, polyhedronQuadWeight_apply]
  have hm : ∀ j : ι, polyhedronLebesgueMoment Ω (fun j ↦ boxPullbackPoly a b (φ j)) j =
      boxJacobian a b * polyhedronLebesgueMoment (boxToRef a b '' Ω) φ j := fun j ↦ by
    rw [polyhedronLebesgueMoment_apply, polyhedronLebesgueMoment_apply,
      setIntegral_polyhedron_boxTransfer hab hΩ]
    exact congrArg (boxJacobian a b * ·) (setIntegral_congr_fun
      (funext (boxMeasurableEquiv_symm_apply hab) ▸
        (boxMeasurableEquiv hab).symm.measurableEmbedding.measurableSet_image.mpr hΩ)
      fun x _ ↦ by rw [eval_boxPullbackPoly hab, boxToRef_boxFromRef hab])
  simp_rw [hm, eval_boxPullbackPoly hab, boxToRef_boxFromRef hab, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma boxToRef_image_subset_refCube {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k)
    {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ cartBox a b) :
    MeasurableSet (boxToRef a b '' Ω) ∧ boxToRef a b '' Ω ⊆ refCube 3 :=
  ⟨funext (boxMeasurableEquiv_symm_apply hab) ▸
      (boxMeasurableEquiv hab).symm.measurableEmbedding.measurableSet_image.mpr hΩ,
    by rintro _ ⟨y, hy, rfl⟩; exact (boxToRef_mem_refCube_iff hab y).mpr (hΩB hy)⟩

/-- **End-to-end `CheapQ` exactness on any Cartesian bounding box `cartBox a b`**. -/
theorem cheapQ_cartBox_exact {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k) {Ω : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ cartBox a b) (n : ℕ) {f : MvPolynomial (Fin 3) ℝ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ n) :
    ∫ y in Ω, MvPolynomial.eval y f = ∑ idx : Fin 3 → Fin (n + 1),
      polyhedronQuadWeight Ω (fun α ↦ boxPullbackPoly a b (orthonormalMvChebyshev 3 n α))
        (fun idx ↦ boxFromRef a b (gaussChebyshevCubeNode 3 n idx))
        (gaussChebyshevCubeWeight 3 n) idx *
        MvPolynomial.eval (boxFromRef a b (gaussChebyshevCubeNode 3 n idx)) f := by
  obtain ⟨hΩ_ref, hsub_ref⟩ := boxToRef_image_subset_refCube hab hΩ hΩB
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ_ref hsub_ref
  let q := boxPushforwardPoly a b f
  have hq_eval : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x q = MvPolynomial.eval (boxFromRef a b x) f :=
    fun x ↦ (boxPullbackPoly_boxPushforwardPoly hab f ▸ boxToRef_boxFromRef hab x ▸
      eval_boxPullbackPoly hab q (boxFromRef a b x)).symm
  rw [setIntegral_polyhedron_boxTransfer hab hΩ]; simp_rw [← hq_eval]
  rw [integral_polyhedron_eval_eq_sum_polyhedronQuadWeight hΩ_ref hsub_ref
    hσ_meas hσ_nn hσ_pos hinv (hφ n) (hQ n) (totalDegree_boxPushforwardPoly_le a b hf),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [polyhedronQuadWeight_boxTransfer hab hΩ, hq_eval]; ring

/-- **End-to-end `CheapQ` asymptotic stability on any Cartesian bounding box `cartBox a b`**. -/
theorem cheapQ_cartBox_tendsto_volume {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k)
    {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ cartBox a b) :
    Filter.Tendsto (fun n ↦ ∑ idx : Fin 3 → Fin (n + 1), |polyhedronQuadWeight Ω
        (fun α ↦ boxPullbackPoly a b (orthonormalMvChebyshev 3 n α))
        (fun idx ↦ boxFromRef a b (gaussChebyshevCubeNode 3 n idx))
        (gaussChebyshevCubeWeight 3 n) idx|) Filter.atTop (nhds (volume.real Ω)) := by
  obtain ⟨hΩ_ref, hsub_ref⟩ := boxToRef_image_subset_refCube hab hΩ hΩB
  obtain ⟨hσ_meas, hσ_nn, hσ_pos, hinv, hφ, hQ⟩ := chebyshevRefCube_hypotheses hΩ_ref hsub_ref
  have hvol_eq : boxJacobian a b * volume.real (boxToRef a b '' Ω) = volume.real Ω := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      (setIntegral_polyhedron_boxTransfer hab hΩ (fun _ ↦ (1 : ℝ))).symm
  have hlim := (tendsto_sum_abs_polyhedronQuadWeight hΩ_ref hsub_ref (isCompact_refCube 3)
    hσ_meas hσ_nn hσ_pos hinv hφ hQ).const_mul (boxJacobian a b)
  rw [hvol_eq] at hlim; refine hlim.congr fun n ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [polyhedronQuadWeight_boxTransfer hab hΩ, abs_mul, abs_of_pos (boxJacobian_pos hab)]

/-- **End-to-end `CheapQ` error bound on any Cartesian bounding box `cartBox a b`**. -/
theorem cheapQ_cartBox_error_bound {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k) {Ω : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ cartBox a b) (n : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContinuousOn f (cartBox a b)) : |(∫ y in Ω, f y) - ∑ idx : Fin 3 → Fin (n + 1),
        polyhedronQuadWeight Ω (fun α ↦ boxPullbackPoly a b (orthonormalMvChebyshev 3 n α))
          (fun idx ↦ boxFromRef a b (gaussChebyshevCubeNode 3 n idx)) (gaussChebyshevCubeWeight
            3 n) idx * f (boxFromRef a b (gaussChebyshevCubeNode 3 n idx))| ≤
      (volume.real Ω + ∑ idx : Fin 3 → Fin (n + 1), |polyhedronQuadWeight Ω
        (fun α ↦ boxPullbackPoly a b (orthonormalMvChebyshev 3 n α))
        (fun idx ↦ boxFromRef a b (gaussChebyshevCubeNode 3 n idx)) (gaussChebyshevCubeWeight
          3 n) idx|) * bestUniformPolyApproxError n (cartBox a b) f :=
  abs_integral_polyhedron_sub_quad_le hΩ hΩB (isCompact_cartBox a b) hf
    (fun idx ↦ (boxFromRef_mem_cartBox_iff hab _).mpr (gaussChebyshevCubeNode_mem_refCube 3 n idx))
    fun _ hp ↦ cheapQ_cartBox_exact hab hΩ hΩB n hp

/-- **End-to-end `CheapQ` Jackson convergence rate on any Cartesian bounding box `cartBox a b`**
for intrinsic `f ∈ C^{k+1}(cartBox a b)`. -/
theorem cheapQ_cartBox_error_rate {a b : Fin 3 → ℝ} (hab : ∀ k, a k < b k) {Ω : Set (Fin 3 → ℝ)}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ cartBox a b)
    {k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f (cartBox a b)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |(∫ y in Ω, f y) - ∑ idx : Fin 3 → Fin (n + 1),
        polyhedronQuadWeight Ω (fun α ↦ boxPullbackPoly a b (orthonormalMvChebyshev 3 n α))
          (fun idx ↦ boxFromRef a b (gaussChebyshevCubeNode 3 n idx)) (gaussChebyshevCubeWeight
            3 n) idx * f (boxFromRef a b (gaussChebyshevCubeNode 3 n idx))| ≤
        C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (cheapQ_cartBox_tendsto_volume hab hΩ hΩB)) 1
    zero_lt_one
  let S : ℕ → ℝ := fun m ↦ ∑ idx : Fin 3 → Fin (m + 1), |polyhedronQuadWeight Ω
    (fun α ↦ boxPullbackPoly a b (orthonormalMvChebyshev 3 m α))
    (fun idx ↦ boxFromRef a b (gaussChebyshevCubeNode 3 m idx)) (gaussChebyshevCubeWeight 3 m) idx|
  let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ S
  let pref : ℝ := volume.real Ω + max (volume.real Ω + 1) M₀ + 1
  have hpref_pos : 0 < pref := by
    have := MeasureTheory.measureReal_nonneg (μ := volume) (s := Ω)
    linarith [le_max_left (volume.real Ω + 1) M₀]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_jackson_bound_of_contDiffOn_cartBox hab hf
  refine ⟨pref * C₀, mul_pos hpref_pos hC₀_pos, fun n hn ↦ ?_⟩
  have hSn : S n ≤ max (volume.real Ω + 1) M₀ := by
    by_cases hnN : N ≤ n
    · have hnd := (Real.dist_eq (S n) (volume.real Ω)) ▸ (hN n hnN)
      exact (le_of_lt (by linarith [(abs_lt.mp hnd).2])).trans (le_max_left _ _)
    · exact (Finset.le_sup' S (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  exact (cheapQ_cartBox_error_bound hab hΩ hΩB n hf.continuousOn).trans ((mul_le_mul_of_nonneg_right
    (by dsimp [pref]; linarith) (bestUniformPolyApproxError_nonneg n (cartBox a b) f)).trans
    ((mul_le_mul_of_nonneg_left (hC₀ n hn) hpref_pos.le).trans (le_of_eq (by ring))))

end BoxAffineTransfer
end Papers.arxiv_2502_03446
end
