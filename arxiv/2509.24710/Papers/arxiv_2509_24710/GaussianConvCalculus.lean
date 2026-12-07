module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24710.GaussianConv

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Parametric Calculus and Continuity for Gaussian Convolutions and Regularized Extended Score

This module formalizes spatial and variance-parameter differentiability and continuity for
measure-Gaussian convolutions `p * g_γ` and the regularized extended score `H_γ(p)` on
`EuclideanSpace ℝ (Fin d)`:

1. **Parametric Differentiation of `p * g_γ`**:
   - `Papers.«arxiv-2509.24710».hasGradientAt_measureGaussianConv`,
     `Papers.«arxiv-2509.24710».differentiable_measureGaussianConv`,
     `Papers.«arxiv-2509.24710».gradient_measureGaussianConv`: spatial differentiation.
   - `Papers.«arxiv-2509.24710».hasDerivAt_measureGaussianConv_gamma`,
     `Papers.«arxiv-2509.24710».hasDerivAt_gradient_measureGaussianConv_gamma`,
     `Papers.«arxiv-2509.24710».differentiableAt_score_measureGaussianConv_gamma`: variance
     differentiation in `γ > 0`.
2. **Smoothness, `P(ℝ^d)` Membership, and Continuity of `H_γ(p)`**:
   - `Papers.«arxiv-2509.24710».continuous_gradient_measureGaussianConv`,
     `Papers.«arxiv-2509.24710».continuous_measureGaussianConv`,
     `Papers.«arxiv-2509.24710».isPositiveDensity_measureGaussianConv`: `p * g_γ ∈ P(ℝ^d)` for
     any probability measure `p` and `γ > 0`.
   - `Papers.«arxiv-2509.24710».continuous_deriv_measureGaussianConv_gamma`,
     `Papers.«arxiv-2509.24710».continuous_deriv_gradient_measureGaussianConv_gamma`,
     `Papers.«arxiv-2509.24710».continuous_deriv_score_measureGaussianConv_gamma`,
     `Papers.«arxiv-2509.24710».continuous_regularizedExtendedScore`: spatial continuity of
     `x ↦ H_γ(p)(x)` for any probability measure `p` and `γ > 0`.

## Source correspondence

- `sec:background` (line 124): `isPositiveDensity_measureGaussianConv`.
- `sec:concept`, `def:exScore` (line 142): `continuous_regularizedExtendedScore`.
- `sec:proofs` (lines 483–516): `hasGradientAt_measureGaussianConv`,
  `hasDerivAt_measureGaussianConv_gamma`, `hasDerivAt_gradient_measureGaussianConv_gamma`,
  `differentiableAt_score_measureGaussianConv_gamma`.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

public section

noncomputable section

/-! ### 1. Uniform Gaussian kernel derivative bounds and spatial/variance differentiation -/

private lemma abs_mul_exp_neg_sq_le (u : ℝ) : |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
  have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
  have h1 : |u| ≤ 1 + u ^ 2 / 2 := by
    have habs : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith
  have h2 : |u| ≤ Real.exp (u ^ 2 / 2) :=
    h1.trans (by simpa [add_comm] using Real.add_one_le_exp (u ^ 2 / 2))
  calc
    |u| * Real.exp (-u ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by
      gcongr
    _ = 1 := by
      rw [← Real.exp_add]
      ring_nf
      rw [Real.exp_zero]

private lemma sq_mul_exp_neg_sq_le (u : ℝ) : u ^ 2 * Real.exp (-u ^ 2 / 2) ≤ 2 := by
  have h1 : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 2)]
  calc
    u ^ 2 * Real.exp (-u ^ 2 / 2) = 2 * ((u ^ 2 / 2) * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2)) := by gcongr
    _ = 2 := by
      rw [← Real.exp_add]
      ring_nf
      rw [Real.exp_zero]
      ring

private lemma pow_four_mul_exp_neg_sq_le (u : ℝ) : u ^ 4 * Real.exp (-u ^ 2 / 2) ≤ 16 := by
  have h1 : 0 ≤ u ^ 2 / 4 := by positivity
  have h2 : u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 4)]
  have h3 : (u ^ 2 / 4) ^ 2 ≤ (Real.exp (u ^ 2 / 4)) ^ 2 := by gcongr
  have h4 : (Real.exp (u ^ 2 / 4)) ^ 2 = Real.exp (u ^ 2 / 2) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [h4] at h3
  calc
    u ^ 4 * Real.exp (-u ^ 2 / 2) = 16 * ((u ^ 2 / 4) ^ 2 * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ 16 * (Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2)) := by gcongr
    _ = 16 := by
      rw [← Real.exp_add]
      ring_nf
      rw [Real.exp_zero]
      ring

private lemma pow_three_mul_exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 * Real.exp (-u ^ 2 / 2) ≤ 17 := by
  have hu3_le : u ^ 3 ≤ 1 + u ^ 4 := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have : u ^ 3 ≤ 1 := pow_le_one₀ hu hu1
      linarith [pow_nonneg hu 4]
    · have hpow : u ^ 3 ≤ u ^ 4 := by
        calc
          u ^ 3 = u ^ 3 * 1 := (mul_one _).symm
          _ ≤ u ^ 3 * u := mul_le_mul_of_nonneg_left hu1.le (pow_nonneg hu 3)
          _ = u ^ 4 := by ring
      linarith
  calc
    u ^ 3 * Real.exp (-u ^ 2 / 2) ≤ (1 + u ^ 4) * Real.exp (-u ^ 2 / 2) := by gcongr
    _ = Real.exp (-u ^ 2 / 2) + u ^ 4 * Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ 1 + 16 := by
      gcongr
      · rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) two_pos.le
      · exact pow_four_mul_exp_neg_sq_le u
    _ = 17 := by norm_num

private lemma gaussianDensity_mul_norm_le {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d t z * ‖z‖ ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t := by
  set u : ℝ := ‖z‖ / Real.sqrt t
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hz_norm : ‖z‖ = Real.sqrt t * |u| := by
    rw [abs_of_nonneg (by positivity), mul_div_cancel₀ _ hsqrt_pos.ne']
  have hexp_eq : -‖z‖ ^ 2 / (2 * t) = -u ^ 2 / 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp
  rw [gaussianDensity_def, hexp_eq, hz_norm]
  have hpi : 0 ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by positivity
  calc
    (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u ^ 2 / 2) * (Real.sqrt t * |u|)
      = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t * (|u| * Real.exp (-u ^ 2 / 2)) := by
        ring
    _ ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t * 1 := by
        gcongr
        exact abs_mul_exp_neg_sq_le u
    _ = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t := mul_one _

private lemma weightedGaussianDensity_le_two_mul_peak {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) :
    weightedGaussianDensity d t z ≤ 2 * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  set u : ℝ := ‖z‖ / Real.sqrt t
  have hu_sq : ‖z‖ ^ 2 / t = u ^ 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt ht.le]
  have hexp_eq : -‖z‖ ^ 2 / (2 * t) = -u ^ 2 / 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp
  rw [weightedGaussianDensity_def, gaussianDensity_def, hu_sq, hexp_eq]
  have hpi : 0 ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by positivity
  calc
    u ^ 2 * ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u ^ 2 / 2))
      = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (u ^ 2 * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * 2 := by
        gcongr
        exact sq_mul_exp_neg_sq_le u
    _ = 2 * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by ring

private lemma weightedGaussianDensity_mul_norm_le {d : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) :
    weightedGaussianDensity d t z * ‖z‖ ≤
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t * 17 := by
  set u : ℝ := ‖z‖ / Real.sqrt t
  have hu_nonneg : 0 ≤ u := by positivity
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hz_norm : ‖z‖ = Real.sqrt t * u := (mul_div_cancel₀ _ hsqrt_pos.ne').symm
  have hu_sq : ‖z‖ ^ 2 / t = u ^ 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt ht.le]
  have hexp_eq : -‖z‖ ^ 2 / (2 * t) = -u ^ 2 / 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp
  rw [weightedGaussianDensity_def, gaussianDensity_def, hu_sq, hexp_eq, hz_norm]
  have hpi : 0 ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by positivity
  calc
    u ^ 2 * ((2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u ^ 2 / 2)) * (Real.sqrt t * u)
      = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t *
          (u ^ 3 * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.sqrt t * 17 := by
        gcongr
        exact pow_three_mul_exp_neg_sq_le hu_nonneg

private lemma norm_dual_gaussianGrad_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(γ⁻¹ * gaussianDensity d γ z) • z)‖ ≤
      γ⁻¹ * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.sqrt γ := by
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_neg, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hγ.le),
    Real.norm_of_nonneg (gaussianDensity_nonneg hγ z), mul_assoc]
  calc
    γ⁻¹ * (gaussianDensity d γ z * ‖z‖)
      ≤ γ⁻¹ * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.sqrt γ) :=
        mul_le_mul_of_nonneg_left (gaussianDensity_mul_norm_le hγ z) (inv_nonneg.mpr hγ.le)
    _ = γ⁻¹ * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.sqrt γ := by ring

/-- Spatial gradient of `measureGaussianConv p γ` for any finite measure `p` and `γ > 0`. -/
theorem hasGradientAt_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (measureGaussianConv p γ)
      (∫ y, -(γ⁻¹ * gaussianDensity d γ (x₀ - y)) • (x₀ - y) ∂p) x₀ := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ gaussianDensity d γ (x - y)
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x y ↦ -(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x y ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (G x y)
  let C : ℝ := γ⁻¹ * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.sqrt γ
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) p := fun x ↦
    ((continuous_gaussianDensity hγ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hG_cont : ∀ x, Continuous (G x) := fun x ↦ by
    have h1 : Continuous (fun y ↦ -(γ⁻¹ * gaussianDensity d γ (x - y))) :=
      (continuous_const.mul
        ((continuous_gaussianDensity hγ).comp (continuous_const.sub continuous_id))).neg
    exact h1.smul (continuous_const.sub continuous_id)
  have hF'_meas : AEStronglyMeasurable (F' x₀) p :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
      (hG_cont x₀).aestronglyMeasurable
  have h_diff : ∀ y, ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (F · y) (F' x y) x := by
    intro y x _
    have hg : HasFDerivAt (gaussianDensity d γ) (F' x y) (x - y) :=
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_gaussianDensity hγ (x - y))
    refine (hg.comp x ((hasFDerivAt_id x).sub_const y)).congr_fderiv ?_
    ext v
    simp
  have h_bound : ∀ y, ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), ‖F' x y‖ ≤ C := by
    intro y x _
    exact norm_dual_gaussianGrad_le hγ (x - y)
  have h_int := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hF_meas) (integrable_gaussianDensity_sub p hγ x₀) hF'_meas
    (Eventually.of_forall h_bound) (integrable_const C) (Eventually.of_forall h_diff)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h_int.congr_fderiv ?_
  let eDual : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv
  exact eDual.integral_comp_comm (G x₀) (μ := p)

/-- For any finite measure `p` and `γ > 0`, `measureGaussianConv p γ` is differentiable on `ℝ^d`. -/
theorem differentiable_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Differentiable ℝ (measureGaussianConv p γ) :=
  fun x ↦ (hasGradientAt_measureGaussianConv p hγ x).differentiableAt

/-- Continuity of `x ↦ (p * g_γ)(x)` for any finite measure `p` and `γ > 0`. -/
theorem continuous_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (measureGaussianConv p γ) :=
  (differentiable_measureGaussianConv p hγ).continuous

/-- Explicit integral formula for `∇ (p * g_γ)(x)` for any finite measure `p` and `γ > 0`. -/
theorem gradient_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (measureGaussianConv p γ) x =
      ∫ y, -(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y) ∂p :=
  (hasGradientAt_measureGaussianConv p hγ x).gradient

/-- Derivative of `t ↦ (p * g_t)(x)` with respect to `t` at `γ > 0` for any finite measure
`p`. -/
theorem hasDerivAt_measureGaussianConv_gamma {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ measureGaussianConv p t x)
      (∫ y, (1 / (2 * γ)) *
        (weightedGaussianDensity d γ (x - y) - (d : ℝ) * gaussianDensity d γ (x - y)) ∂p) γ := by
  let s : Set ℝ := Set.Ioo (γ / 2) (2 * γ)
  have hs : s ∈ nhds γ := Ioo_mem_nhds (by linarith) (by linarith)
  have hhalf : 0 < γ / 2 := half_pos hγ
  let K : ℝ := (2 * Real.pi * (γ / 2)) ^ (-(d : ℝ) / 2)
  have hK_nonneg : 0 ≤ K := by positivity
  let F₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ gaussianDensity d t (x - y)
  let F₁' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦
    (1 / (2 * t)) * (weightedGaussianDensity d t (x - y) - (d : ℝ) * gaussianDensity d t (x - y))
  let C₁ : ℝ := (1 / γ) * (2 * K + (d : ℝ) * K)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F₁) (F' := F₁')
    (bound := fun _ ↦ C₁) hs ?_ (integrable_gaussianDensity_sub p hγ x) ?_ ?_
    (integrable_const C₁) ?_).2
  · filter_upwards [hs] with t ht
    have ht0 : 0 < t := lt_trans hhalf ht.1
    exact ((continuous_gaussianDensity ht0).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · have hcont : Continuous (F₁' γ) := by
      dsimp only [F₁']
      simp_rw [weightedGaussianDensity_def]
      have hsub : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
        continuous_const.sub continuous_id
      have hg : Continuous (fun y ↦ gaussianDensity d γ (x - y)) :=
        (continuous_gaussianDensity hγ).comp hsub
      exact continuous_const.mul
        (((hsub.norm.pow 2).div_const γ).mul hg |>.sub (continuous_const.mul hg))
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun y t ht ↦ ?_
    have ht0 : 0 < t := lt_trans hhalf ht.1
    have hK_t : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ K :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left ht.1.le (by positivity))
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) two_pos.le)
    have hw_nonneg : 0 ≤ weightedGaussianDensity d t (x - y) :=
      mul_nonneg (div_nonneg (sq_nonneg _) ht0.le) (gaussianDensity_nonneg ht0 _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos two_pos ht0))]
    have habs_sub : |weightedGaussianDensity d t (x - y) -
        (d : ℝ) * gaussianDensity d t (x - y)| ≤ 2 * K + (d : ℝ) * K := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hw_nonneg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d)
        (gaussianDensity_nonneg ht0 _))]
      calc
        weightedGaussianDensity d t (x - y) + (d : ℝ) * gaussianDensity d t (x - y)
          ≤ 2 * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) +
              (d : ℝ) * (2 * Real.pi * t) ^ (-(d : ℝ) / 2) :=
            add_le_add (weightedGaussianDensity_le_two_mul_peak ht0 (x - y))
              (mul_le_mul_of_nonneg_left (gaussianDensity_le_peak ht0 (x - y)) (Nat.cast_nonneg d))
        _ ≤ 2 * K + (d : ℝ) * K := by gcongr
    have hinv_le : 1 / (2 * t) ≤ 1 / γ := by
      rw [one_div_le_one_div (mul_pos two_pos ht0) hγ]
      linarith [ht.1]
    exact mul_le_mul hinv_le habs_sub (abs_nonneg _) (by positivity)
  · refine Eventually.of_forall fun y t ht ↦ ?_
    exact hasDerivAt_gaussianDensity_gamma (lt_trans hhalf ht.1) (x - y)

/-- Derivative of `t ↦ ∇ (p * g_t)(x)` with respect to `t` at `γ > 0` for any finite measure
`p`. -/
theorem hasDerivAt_gradient_measureGaussianConv_gamma {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ gradient (measureGaussianConv p t) x)
      (∫ y, ((γ ^ 2)⁻¹ * gaussianDensity d γ (x - y) -
        γ⁻¹ * ((1 / (2 * γ)) * (weightedGaussianDensity d γ (x - y) -
          (d : ℝ) * gaussianDensity d γ (x - y)))) • (x - y) ∂p) γ := by
  let s : Set ℝ := Set.Ioo (γ / 2) (2 * γ)
  have hs : s ∈ nhds γ := Ioo_mem_nhds (by linarith) (by linarith)
  have hhalf : 0 < γ / 2 := half_pos hγ
  let K : ℝ := (2 * Real.pi * (γ / 2)) ^ (-(d : ℝ) / 2)
  have hK_nonneg : 0 ≤ K := by positivity
  let F₁' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦
    (1 / (2 * t)) * (weightedGaussianDensity d t (x - y) - (d : ℝ) * gaussianDensity d t (x - y))
  let F₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t y ↦ -(t⁻¹ * gaussianDensity d t (x - y)) • (x - y)
  let F₂' : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t y ↦ ((t ^ 2)⁻¹ * gaussianDensity d t (x - y) - t⁻¹ * F₁' t y) • (x - y)
  let C₂ : ℝ := ((γ / 2) ^ 2)⁻¹ * K * Real.sqrt (2 * γ) +
    (γ / 2)⁻¹ * (1 / γ) * (K * Real.sqrt (2 * γ) * 17 + (d : ℝ) * K * Real.sqrt (2 * γ))
  have hgrad_eq : (fun t ↦ ∫ y, F₂ t y ∂p) =ᶠ[nhds γ]
      (fun t ↦ gradient (measureGaussianConv p t) x) := by
    filter_upwards [hs] with t ht
    exact (gradient_measureGaussianConv p (lt_trans hhalf ht.1) x).symm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F₂) (F' := F₂')
    (bound := fun _ ↦ C₂) hs ?_ ?_ ?_ ?_ (integrable_const C₂) ?_).2.congr_of_eventuallyEq
    hgrad_eq.symm
  · filter_upwards [hs] with t ht
    have ht0 : 0 < t := lt_trans hhalf ht.1
    have hcont : Continuous (F₂ t) :=
      ((continuous_const.mul ((continuous_gaussianDensity ht0).comp
        (continuous_const.sub continuous_id))).neg).smul (continuous_const.sub continuous_id)
    exact hcont.aestronglyMeasurable
  · have hcont : Continuous (F₂ γ) :=
      ((continuous_const.mul ((continuous_gaussianDensity hγ).comp
        (continuous_const.sub continuous_id))).neg).smul (continuous_const.sub continuous_id)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (γ⁻¹ * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.sqrt γ)
      (Eventually.of_forall fun y ↦ ?_)
    have hnorm : ‖F₂ γ y‖ =
        ‖toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y))‖ :=
      ((toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _).symm
    rw [hnorm]
    exact norm_dual_gaussianGrad_le hγ (x - y)
  · have hcont : Continuous (F₂' γ) := by
      dsimp only [F₂', F₁']
      simp_rw [weightedGaussianDensity_def]
      have hsub : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
        continuous_const.sub continuous_id
      have hg : Continuous (fun y ↦ gaussianDensity d γ (x - y)) :=
        (continuous_gaussianDensity hγ).comp hsub
      have hw : Continuous (fun y ↦ (‖x - y‖ ^ 2 / γ) * gaussianDensity d γ (x - y)) :=
        ((hsub.norm.pow 2).div_const γ).mul hg
      exact ((continuous_const.mul hg).sub
        (continuous_const.mul
          (continuous_const.mul (hw.sub (continuous_const.mul hg))))).smul hsub
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun y t ht ↦ ?_
    have ht0 : 0 < t := lt_trans hhalf ht.1
    have hsqrt_le : Real.sqrt t ≤ Real.sqrt (2 * γ) := Real.sqrt_le_sqrt ht.2.le
    have hK_t : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ K :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left ht.1.le (by positivity))
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) two_pos.le)
    have hg_norm : gaussianDensity d t (x - y) * ‖x - y‖ ≤ K * Real.sqrt (2 * γ) :=
      (gaussianDensity_mul_norm_le ht0 (x - y)).trans (mul_le_mul hK_t hsqrt_le (by positivity)
        hK_nonneg)
    have hw_norm : weightedGaussianDensity d t (x - y) * ‖x - y‖ ≤
        K * Real.sqrt (2 * γ) * 17 :=
      (weightedGaussianDensity_mul_norm_le ht0 (x - y)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hK_t hsqrt_le (by positivity) hK_nonneg)
          (by norm_num))
    have hF1_norm : |F₁' t y| * ‖x - y‖ ≤
        (1 / γ) * (K * Real.sqrt (2 * γ) * 17 + (d : ℝ) * K * Real.sqrt (2 * γ)) := by
      dsimp only [F₁']
      have hw_nonneg : 0 ≤ weightedGaussianDensity d t (x - y) :=
        mul_nonneg (div_nonneg (sq_nonneg _) ht0.le) (gaussianDensity_nonneg ht0 _)
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos two_pos ht0)), mul_assoc]
      have hinv_le : 1 / (2 * t) ≤ 1 / γ := by
        rw [one_div_le_one_div (mul_pos two_pos ht0) hγ]
        linarith [ht.1]
      have habs_sub : |weightedGaussianDensity d t (x - y) -
          (d : ℝ) * gaussianDensity d t (x - y)| * ‖x - y‖ ≤
          K * Real.sqrt (2 * γ) * 17 + (d : ℝ) * K * Real.sqrt (2 * γ) := by
        calc
          |weightedGaussianDensity d t (x - y) - (d : ℝ) * gaussianDensity d t (x - y)| *
              ‖x - y‖
            ≤ (weightedGaussianDensity d t (x - y) + (d : ℝ) * gaussianDensity d t (x - y)) *
                ‖x - y‖ := by
              gcongr
              refine (abs_sub _ _).trans ?_
              rw [abs_of_nonneg hw_nonneg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d)
                (gaussianDensity_nonneg ht0 _))]
          _ = weightedGaussianDensity d t (x - y) * ‖x - y‖ +
                (d : ℝ) * (gaussianDensity d t (x - y) * ‖x - y‖) := by ring
          _ ≤ K * Real.sqrt (2 * γ) * 17 + (d : ℝ) * (K * Real.sqrt (2 * γ)) := by gcongr
          _ = K * Real.sqrt (2 * γ) * 17 + (d : ℝ) * K * Real.sqrt (2 * γ) := by ring
      exact mul_le_mul hinv_le habs_sub (by positivity) (by positivity)
    dsimp only [F₂']
    rw [norm_smul, Real.norm_eq_abs]
    have ht_inv_le : t⁻¹ ≤ (γ / 2)⁻¹ := inv_anti₀ hhalf ht.1.le
    have ht_sq_inv_le : (t ^ 2)⁻¹ ≤ ((γ / 2) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hhalf) (sq_le_sq.mpr (by
        rw [abs_of_pos hhalf, abs_of_pos ht0]
        exact ht.1.le))
    have hterm1 : (t ^ 2)⁻¹ * (gaussianDensity d t (x - y) * ‖x - y‖) ≤
        ((γ / 2) ^ 2)⁻¹ * (K * Real.sqrt (2 * γ)) :=
      mul_le_mul ht_sq_inv_le hg_norm
        (mul_nonneg (gaussianDensity_nonneg ht0 _) (norm_nonneg _))
        (inv_nonneg.mpr (sq_nonneg _))
    have hterm2 : t⁻¹ * (|F₁' t y| * ‖x - y‖) ≤
        (γ / 2)⁻¹ * ((1 / γ) * (K * Real.sqrt (2 * γ) * 17 +
          (d : ℝ) * K * Real.sqrt (2 * γ))) :=
      mul_le_mul ht_inv_le hF1_norm
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (inv_nonneg.mpr hhalf.le)
    calc
      |(t ^ 2)⁻¹ * gaussianDensity d t (x - y) - t⁻¹ * F₁' t y| * ‖x - y‖
        ≤ ((t ^ 2)⁻¹ * gaussianDensity d t (x - y) + t⁻¹ * |F₁' t y|) * ‖x - y‖ := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
            abs_of_nonneg (gaussianDensity_nonneg ht0 _), abs_mul,
            abs_of_nonneg (inv_nonneg.mpr ht0.le)]
      _ = (t ^ 2)⁻¹ * (gaussianDensity d t (x - y) * ‖x - y‖) +
            t⁻¹ * (|F₁' t y| * ‖x - y‖) := by ring
      _ ≤ ((γ / 2) ^ 2)⁻¹ * (K * Real.sqrt (2 * γ)) +
            (γ / 2)⁻¹ * ((1 / γ) * (K * Real.sqrt (2 * γ) * 17 +
              (d : ℝ) * K * Real.sqrt (2 * γ))) := add_le_add hterm1 hterm2
      _ = C₂ := by
        dsimp only [C₂]
        ring
  · refine Eventually.of_forall fun y t ht ↦ ?_
    have ht0 : 0 < t := lt_trans hhalf ht.1
    have h1 : HasDerivAt (fun r : ℝ ↦ r⁻¹ * gaussianDensity d r (x - y))
        (-(t ^ 2)⁻¹ * gaussianDensity d t (x - y) + t⁻¹ * F₁' t y) t :=
      (hasDerivAt_inv ht0.ne').mul (hasDerivAt_gaussianDensity_gamma ht0 (x - y))
    have h2 := h1.neg.smul_const (x - y)
    refine h2.congr_deriv ?_
    dsimp only [F₂']
    congr 1
    ring

/-- Differentiability of `t ↦ S(p * g_t)(x)` at `γ > 0` for any probability measure `p`. -/
theorem differentiableAt_score_measureGaussianConv_gamma {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p] {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun t ↦ score (measureGaussianConv p t) x) γ := by
  have hd₁ : DifferentiableAt ℝ (fun t ↦ measureGaussianConv p t x) γ :=
    (hasDerivAt_measureGaussianConv_gamma p hγ x).differentiableAt
  have hd₂ : DifferentiableAt ℝ (fun t ↦ gradient (measureGaussianConv p t) x) γ :=
    (hasDerivAt_gradient_measureGaussianConv_gamma p hγ x).differentiableAt
  have hscore_eq : (fun t ↦ score (measureGaussianConv p t) x) =ᶠ[nhds γ]
      (fun t ↦ (measureGaussianConv p t x)⁻¹ • gradient (measureGaussianConv p t) x) := by
    filter_upwards [lt_mem_nhds hγ] with t ht
    exact score_eq_inv_smul_gradient (differentiable_measureGaussianConv p ht x)
      (measureGaussianConv_pos p ht x).ne'
  rw [hscore_eq.differentiableAt_iff]
  exact (hd₁.inv (measureGaussianConv_pos p hγ x).ne').smul hd₂

/-! ### 2. Spatial continuity, `P(ℝ^d)` membership, and continuity of `H_γ` -/

/-- Continuity of the spatial gradient `x ↦ ∇ (p * g_γ)(x)` for any finite measure `p` and
`γ > 0`. -/
theorem continuous_gradient_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (gradient (measureGaussianConv p γ)) := by
  have hEq : gradient (measureGaussianConv p γ) =
      fun x ↦ ∫ y, -(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y) ∂p :=
    funext (gradient_measureGaussianConv p hγ)
  rw [hEq]
  refine continuous_of_dominated (bound := fun _ ↦
      γ⁻¹ * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.sqrt γ) ?_ ?_ (integrable_const _) ?_
  · intro x
    have hcont : Continuous (fun y ↦ -(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y)) :=
      ((continuous_const.mul
        ((continuous_gaussianDensity hγ).comp (continuous_const.sub continuous_id))).neg).smul
        (continuous_const.sub continuous_id)
    exact hcont.aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    have hnorm : ‖-(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y)‖ =
        ‖toDual ℝ (EuclideanSpace ℝ (Fin d))
          (-(γ⁻¹ * gaussianDensity d γ (x - y)) • (x - y))‖ :=
      ((toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map _).symm
    rw [hnorm]
    exact norm_dual_gaussianGrad_le hγ (x - y)
  · refine Eventually.of_forall fun y ↦ ?_
    exact ((continuous_const.mul
      ((continuous_gaussianDensity hγ).comp (continuous_id.sub continuous_const))).neg).smul
      (continuous_id.sub continuous_const)

/-- For any probability measure `p` and `γ > 0`, the Gaussian convolution `p * g_γ` belongs to
`P(ℝ^d)`. -/
theorem isPositiveDensity_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    IsPositiveDensity (measureGaussianConv p γ) := by
  refine ⟨?_, ?_, measureGaussianConv_pos p hγ⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨differentiable_measureGaussianConv p hγ, ?_⟩
    have hfderiv : fderiv ℝ (measureGaussianConv p γ) =
        fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (measureGaussianConv p γ) x) := by
      ext x v
      rw [(hasGradientAt_measureGaussianConv p hγ x).hasFDerivAt.fderiv,
        gradient_measureGaussianConv p hγ x]
    rw [hfderiv]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
      (continuous_gradient_measureGaussianConv p hγ)
  · have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianDensity d γ (q.1 - q.2)) :=
      (continuous_gaussianDensity hγ).comp (continuous_fst.sub continuous_snd)
    have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianDensity d γ (q.1 - q.2)) (volume.prod p) := by
      rw [integrable_prod_iff' hcont.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
      · exact (integrable_gaussianDensity d hγ).comp_sub_right z
      · have heval : (fun z : EuclideanSpace ℝ (Fin d) ↦
            ∫ y, ‖gaussianDensity d γ (y - z)‖) = fun _ ↦ (1 : ℝ) := by
          ext z
          simp_rw [Real.norm_of_nonneg (gaussianDensity_nonneg hγ _)]
          have hshift : ∫ y, gaussianDensity d γ (y - z) = ∫ y, gaussianDensity d γ y := by
            simpa [sub_eq_add_neg] using
              integral_add_right_eq_self (μ := volume) (fun y ↦ gaussianDensity d γ y) (-z)
          rw [hshift, integral_gaussianDensity d hγ]
        rw [heval]
        exact integrable_const (1 : ℝ)
    calc
      ∫ x, measureGaussianConv p γ x
        = ∫ x, (∫ y, gaussianDensity d γ (x - y) ∂p) := rfl
      _ = ∫ y, (∫ x, gaussianDensity d γ (x - y)) ∂p := integral_integral_swap hprod
      _ = ∫ _y : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂p := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hshift : ∫ x, gaussianDensity d γ (x - y) = ∫ x, gaussianDensity d γ x := by
            simpa [sub_eq_add_neg] using
              integral_add_right_eq_self (μ := volume) (fun x ↦ gaussianDensity d γ x) (-y)
          rw [hshift, integral_gaussianDensity d hγ]
      _ = 1 := by simp

/-- Continuity of `x ↦ (d/dγ)(p * g_γ)(x)` at `γ > 0` for any finite measure `p`. -/
theorem continuous_deriv_measureGaussianConv_gamma {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun x ↦ deriv (fun t ↦ measureGaussianConv p t x) γ) := by
  have hEq : (fun x ↦ deriv (fun t ↦ measureGaussianConv p t x) γ) =
      fun x ↦ ∫ y, (1 / (2 * γ)) *
        (weightedGaussianDensity d γ (x - y) - (d : ℝ) * gaussianDensity d γ (x - y)) ∂p :=
    funext fun x ↦ (hasDerivAt_measureGaussianConv_gamma p hγ x).deriv
  rw [hEq]
  let K : ℝ := (2 * Real.pi * γ) ^ (-(d : ℝ) / 2)
  let C : ℝ := (1 / (2 * γ)) * (2 * K + (d : ℝ) * K)
  refine continuous_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · intro x
    have hsub : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      continuous_const.sub continuous_id
    have hg : Continuous (fun y ↦ gaussianDensity d γ (x - y)) :=
      (continuous_gaussianDensity hγ).comp hsub
    have hw : Continuous (fun y ↦ weightedGaussianDensity d γ (x - y)) := by
      simp_rw [weightedGaussianDensity_def]
      exact ((hsub.norm.pow 2).div_const γ).mul hg
    exact (continuous_const.mul (hw.sub (continuous_const.mul hg))).aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    have hw_nonneg : 0 ≤ weightedGaussianDensity d γ (x - y) :=
      mul_nonneg (div_nonneg (sq_nonneg _) hγ.le) (gaussianDensity_nonneg hγ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos two_pos hγ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hw_nonneg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (gaussianDensity_nonneg hγ _))]
    exact add_le_add (weightedGaussianDensity_le_two_mul_peak hγ (x - y))
      (mul_le_mul_of_nonneg_left (gaussianDensity_le_peak hγ (x - y)) (Nat.cast_nonneg d))
  · refine Eventually.of_forall fun y ↦ ?_
    have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      continuous_id.sub continuous_const
    have hg : Continuous (fun x ↦ gaussianDensity d γ (x - y)) :=
      (continuous_gaussianDensity hγ).comp hsub
    have hw : Continuous (fun x ↦ weightedGaussianDensity d γ (x - y)) := by
      simp_rw [weightedGaussianDensity_def]
      exact ((hsub.norm.pow 2).div_const γ).mul hg
    exact continuous_const.mul (hw.sub (continuous_const.mul hg))

/-- Continuity of `x ↦ (d/dγ) ∇ (p * g_γ)(x)` at `γ > 0` for any finite measure `p`. -/
theorem continuous_deriv_gradient_measureGaussianConv_gamma {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun x ↦ deriv (fun t ↦ gradient (measureGaussianConv p t) x) γ) := by
  have hEq : (fun x ↦ deriv (fun t ↦ gradient (measureGaussianConv p t) x) γ) =
      fun x ↦ ∫ y, ((γ ^ 2)⁻¹ * gaussianDensity d γ (x - y) -
        γ⁻¹ * ((1 / (2 * γ)) * (weightedGaussianDensity d γ (x - y) -
          (d : ℝ) * gaussianDensity d γ (x - y)))) • (x - y) ∂p :=
    funext fun x ↦ (hasDerivAt_gradient_measureGaussianConv_gamma p hγ x).deriv
  rw [hEq]
  let K : ℝ := (2 * Real.pi * γ) ^ (-(d : ℝ) / 2)
  let C : ℝ := (γ ^ 2)⁻¹ * (K * Real.sqrt γ) +
    γ⁻¹ * ((1 / (2 * γ)) * (K * Real.sqrt γ * 17 + (d : ℝ) * K * Real.sqrt γ))
  refine continuous_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · intro x
    have hsub : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      continuous_const.sub continuous_id
    have hg : Continuous (fun y ↦ gaussianDensity d γ (x - y)) :=
      (continuous_gaussianDensity hγ).comp hsub
    have hw : Continuous (fun y ↦ weightedGaussianDensity d γ (x - y)) := by
      simp_rw [weightedGaussianDensity_def]
      exact ((hsub.norm.pow 2).div_const γ).mul hg
    exact (((continuous_const.mul hg).sub
      (continuous_const.mul
        (continuous_const.mul (hw.sub (continuous_const.mul hg))))).smul hsub).aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    have hw_nonneg : 0 ≤ weightedGaussianDensity d γ (x - y) :=
      mul_nonneg (div_nonneg (sq_nonneg _) hγ.le) (gaussianDensity_nonneg hγ _)
    have hg_norm : gaussianDensity d γ (x - y) * ‖x - y‖ ≤ K * Real.sqrt γ :=
      gaussianDensity_mul_norm_le hγ (x - y)
    have hw_norm : weightedGaussianDensity d γ (x - y) * ‖x - y‖ ≤ K * Real.sqrt γ * 17 :=
      weightedGaussianDensity_mul_norm_le hγ (x - y)
    have hdiff_norm : |(1 / (2 * γ)) * (weightedGaussianDensity d γ (x - y) -
        (d : ℝ) * gaussianDensity d γ (x - y))| * ‖x - y‖ ≤
        (1 / (2 * γ)) * (K * Real.sqrt γ * 17 + (d : ℝ) * K * Real.sqrt γ) := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos two_pos hγ)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        |weightedGaussianDensity d γ (x - y) - (d : ℝ) * gaussianDensity d γ (x - y)| * ‖x - y‖
          ≤ (weightedGaussianDensity d γ (x - y) + (d : ℝ) * gaussianDensity d γ (x - y)) *
              ‖x - y‖ := by
            gcongr
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg hw_nonneg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d)
              (gaussianDensity_nonneg hγ _))]
        _ = weightedGaussianDensity d γ (x - y) * ‖x - y‖ +
              (d : ℝ) * (gaussianDensity d γ (x - y) * ‖x - y‖) := by ring
        _ ≤ K * Real.sqrt γ * 17 + (d : ℝ) * (K * Real.sqrt γ) := by gcongr
        _ = K * Real.sqrt γ * 17 + (d : ℝ) * K * Real.sqrt γ := by ring
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |(γ ^ 2)⁻¹ * gaussianDensity d γ (x - y) -
          γ⁻¹ * ((1 / (2 * γ)) * (weightedGaussianDensity d γ (x - y) -
            (d : ℝ) * gaussianDensity d γ (x - y)))| * ‖x - y‖
        ≤ ((γ ^ 2)⁻¹ * gaussianDensity d γ (x - y) +
            γ⁻¹ * |(1 / (2 * γ)) * (weightedGaussianDensity d γ (x - y) -
              (d : ℝ) * gaussianDensity d γ (x - y))|) * ‖x - y‖ := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg γ)),
            abs_of_nonneg (gaussianDensity_nonneg hγ _), abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hγ.le)]
      _ = (γ ^ 2)⁻¹ * (gaussianDensity d γ (x - y) * ‖x - y‖) +
            γ⁻¹ * (|(1 / (2 * γ)) * (weightedGaussianDensity d γ (x - y) -
              (d : ℝ) * gaussianDensity d γ (x - y))| * ‖x - y‖) := by ring
      _ ≤ (γ ^ 2)⁻¹ * (K * Real.sqrt γ) +
            γ⁻¹ * ((1 / (2 * γ)) * (K * Real.sqrt γ * 17 + (d : ℝ) * K * Real.sqrt γ)) := by
          gcongr
  · refine Eventually.of_forall fun y ↦ ?_
    have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      continuous_id.sub continuous_const
    have hg : Continuous (fun x ↦ gaussianDensity d γ (x - y)) :=
      (continuous_gaussianDensity hγ).comp hsub
    have hw : Continuous (fun x ↦ weightedGaussianDensity d γ (x - y)) := by
      simp_rw [weightedGaussianDensity_def]
      exact ((hsub.norm.pow 2).div_const γ).mul hg
    exact ((continuous_const.mul hg).sub
      (continuous_const.mul
        (continuous_const.mul (hw.sub (continuous_const.mul hg))))).smul hsub

/-- Continuity of `x ↦ (d/dγ) S(p * g_γ)(x)` at `γ > 0` for any probability measure `p`. -/
theorem continuous_deriv_score_measureGaussianConv_gamma {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun x ↦ deriv (fun t ↦ score (measureGaussianConv p t) x) γ) := by
  have hderiv_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun t ↦ score (measureGaussianConv p t) x) γ =
        (measureGaussianConv p γ x)⁻¹ • deriv (fun t ↦ gradient (measureGaussianConv p t) x) γ +
          (-deriv (fun t ↦ measureGaussianConv p t x) γ /
            (measureGaussianConv p γ x) ^ 2) • gradient (measureGaussianConv p γ) x := by
    intro x
    have hu := (hasDerivAt_measureGaussianConv_gamma p hγ x).differentiableAt.hasDerivAt
    have hV := (hasDerivAt_gradient_measureGaussianConv_gamma p hγ x).differentiableAt.hasDerivAt
    have hpos : measureGaussianConv p γ x ≠ 0 := (measureGaussianConv_pos p hγ x).ne'
    have hinv : HasDerivAt (fun t ↦ (measureGaussianConv p t x)⁻¹)
        (-deriv (fun t ↦ measureGaussianConv p t x) γ / (measureGaussianConv p γ x) ^ 2) γ :=
      hu.inv hpos
    have hsmul : HasDerivAt
        (fun t ↦ (measureGaussianConv p t x)⁻¹ • gradient (measureGaussianConv p t) x)
        ((measureGaussianConv p γ x)⁻¹ • deriv (fun t ↦ gradient (measureGaussianConv p t) x) γ +
          (-deriv (fun t ↦ measureGaussianConv p t x) γ /
            (measureGaussianConv p γ x) ^ 2) • gradient (measureGaussianConv p γ) x) γ :=
      hinv.smul hV
    have hscore_eq : (fun t ↦ score (measureGaussianConv p t) x) =ᶠ[nhds γ]
        (fun t ↦ (measureGaussianConv p t x)⁻¹ • gradient (measureGaussianConv p t) x) := by
      filter_upwards [lt_mem_nhds hγ] with t ht
      exact score_eq_inv_smul_gradient (differentiable_measureGaussianConv p ht x)
        (measureGaussianConv_pos p ht x).ne'
    exact (hsmul.congr_of_eventuallyEq hscore_eq).deriv
  simp_rw [hderiv_eq]
  have hu_cont : Continuous (measureGaussianConv p γ) := continuous_measureGaussianConv p hγ
  have hu_ne : ∀ x, measureGaussianConv p γ x ≠ 0 := fun x ↦ (measureGaussianConv_pos p hγ x).ne'
  have hdu_cont : Continuous (fun x ↦ deriv (fun t ↦ measureGaussianConv p t x) γ) :=
    continuous_deriv_measureGaussianConv_gamma p hγ
  have hV_cont : Continuous (gradient (measureGaussianConv p γ)) :=
    continuous_gradient_measureGaussianConv p hγ
  have hdV_cont : Continuous (fun x ↦ deriv (fun t ↦ gradient (measureGaussianConv p t) x) γ) :=
    continuous_deriv_gradient_measureGaussianConv_gamma p hγ
  exact ((hu_cont.inv₀ hu_ne).smul hdV_cont).add
    (((hdu_cont.neg).div (hu_cont.pow 2) (fun x ↦ pow_ne_zero 2 (hu_ne x))).smul hV_cont)

/-- Continuity of `x ↦ H_γ(p)(x)` for any probability measure `p` and `γ > 0`, verifying the
`C(ℝ^d, ℝ^d)` codomain of `H_γ` in Definition 3.1 (`def:exScore`). -/
theorem continuous_regularizedExtendedScore {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Continuous (regularizedExtendedScore p γ) := by
  have hEq : regularizedExtendedScore p γ =
      fun x ↦ (1 + γ) • score (measureGaussianConv p γ) x +
        γ • deriv (fun t ↦ score (measureGaussianConv p t) x) γ :=
    funext (regularizedExtendedScore_def p γ)
  rw [hEq]
  exact ((isPositiveDensity_measureGaussianConv p hγ).continuous_score.const_smul (1 + γ)).add
    ((continuous_deriv_score_measureGaussianConv_gamma p hγ).const_smul γ)

end

end

end Papers.arxiv_2509_24710
