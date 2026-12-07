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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2509_24710.ExtendedScore

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Isotropic Gaussian Normalization, Second Moment, and Weak Convergence to `δ_0`

This module formalizes core measure-theoretic and weak-topology properties of the isotropic
centered Gaussian kernel `g_γ` and weighted density `h_γ(x) = (‖x‖² / γ) g_γ(x)` on
`EuclideanSpace ℝ (Fin d)`:

1. **Normalization, Second Moment, and `P(ℝ^d)` Membership**:
   - `Papers.«arxiv-2509.24710».integral_gaussianDensity`: `∫ g_γ(x) dx = 1` for `γ > 0`.
   - `Papers.«arxiv-2509.24710».integrable_gaussianDensity`: Bochner integrability of `g_γ`.
   - `Papers.«arxiv-2509.24710».isPositiveDensity_gaussianDensity`: `g_γ ∈ P(ℝ^d)` for `γ > 0`.
   - `Papers.«arxiv-2509.24710».integrable_weightedGaussianDensity` and
     `Papers.«arxiv-2509.24710».integral_weightedGaussianDensity`: `∫ h_γ(x) dx = d` for `γ > 0`.
2. **Weak Convergence of Isotropic Gaussians to `δ_0`**:
   - `Papers.«arxiv-2509.24710».gaussianDensity_sqrt_smul` and
     `Papers.«arxiv-2509.24710».weightedGaussianDensity_sqrt_smul`: scaling identities under
     `z ↦ √γ • z`.
   - `Papers.«arxiv-2509.24710».gaussianProbabilityMeasure`: `g_γ` as a `ProbabilityMeasure`.
   - `Papers.«arxiv-2509.24710».tendsto_gaussianProbabilityMeasure_dirac_zero`: `g_γ → δ_0` weakly
     as `γ → 0⁺`.
   - `Papers.«arxiv-2509.24710».not_continuousAt_extension_weakTopology` and
     `Papers.«arxiv-2509.24710».not_continuousAt_extension_weakTopology_of_isPositiveDensity`:
     discontinuity at `δ_0` in the weak topology on probability measures.

## Source correspondence

- `sec:background` (line 124): `isPositiveDensity_gaussianDensity`.
- `sec:concept` (lines 189–194): `tendsto_gaussianProbabilityMeasure_dirac_zero`,
  `not_continuousAt_extension_weakTopology`,
  `not_continuousAt_extension_weakTopology_of_isPositiveDensity`.
- `sec:proofs`: `integral_gaussianDensity`, `integral_weightedGaussianDensity`.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology

@[expose] public section

noncomputable section

/-! ### 1. Normalization, second moment, and `P(ℝ^d)` membership of `g_γ` -/

private lemma gaussianDensity_toLp_eq_prod (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (v : Fin d → ℝ) :
    gaussianDensity d γ (WithLp.toLp 2 v) =
      ∏ i : Fin d, ((2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * γ)⁻¹ * v i ^ 2)) := by
  have hpi : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hrpow : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) =
      ∏ _i : Fin d, (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hpi.le]
    congr 1
    ring
  have hexp : Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * γ)) =
      ∏ i : Fin d, Real.exp (-(2 * γ)⁻¹ * v i ^ 2) := by
    rw [hnorm, ← Real.exp_sum]
    congr 1
    rw [neg_div, div_eq_inv_mul, ← neg_mul,
      Finset.mul_sum (s := Finset.univ) (f := fun i ↦ v i ^ 2) (a := -(2 * γ)⁻¹)]
  rw [gaussianDensity_def, hrpow, hexp, ← Finset.prod_mul_distrib]

private lemma integral_one_dim_gaussian {γ : ℝ} (hγ : 0 < γ) :
    ∫ t : ℝ, (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * γ)⁻¹ * t ^ 2) = 1 := by
  have hpi : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  rw [integral_const_mul, integral_gaussian, div_inv_eq_mul, mul_comm Real.pi (2 * γ),
    mul_assoc 2 γ Real.pi, mul_comm γ Real.pi, ← mul_assoc 2 Real.pi γ,
    Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
  norm_num

/-- For `γ > 0`, the isotropic Gaussian density `g_γ` integrates to `1` on `ℝ^d`. -/
theorem integral_gaussianDensity (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianDensity d γ x = 1 := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integral_comp'
    (gaussianDensity d γ)]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  simp_rw [gaussianDensity_toLp_eq_prod d hγ]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin d) (t : ℝ) ↦ (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * γ)⁻¹ * t ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    integral_one_dim_gaussian hγ, one_pow]

/-- For `γ > 0`, the isotropic Gaussian density `g_γ` is Bochner integrable on `ℝ^d`. -/
theorem integrable_gaussianDensity (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (gaussianDensity d γ) volume := by
  by_contra hnot
  have hzero : ∫ x : EuclideanSpace ℝ (Fin d), gaussianDensity d γ x = 0 := integral_undef hnot
  linarith [integral_gaussianDensity d hγ]

/-- For `γ > 0`, the isotropic Gaussian density `g_γ` belongs to `P(ℝ^d)`. -/
theorem isPositiveDensity_gaussianDensity (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    IsPositiveDensity (gaussianDensity d γ) := by
  refine ⟨?_, integral_gaussianDensity d hγ, gaussianDensity_pos hγ⟩
  have hfun : gaussianDensity d γ =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * γ)) :=
    funext (gaussianDensity_def d γ)
  rw [hfun]
  have hnorm : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  exact contDiff_const.mul ((hnorm.neg.div_const (2 * γ)).exp)

private lemma sq_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    t ^ 2 * Real.exp (-a * t ^ 2) ≤ (2 / a) * Real.exp (-(a / 2) * t ^ 2) := by
  have hu : (a / 2) * t ^ 2 ≤ Real.exp ((a / 2) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * t ^ 2)]
  have ht2 : t ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * t ^ 2) := by
    calc
      t ^ 2 = (2 / a) * ((a / 2) * t ^ 2) := by field_simp
      _ ≤ (2 / a) * Real.exp ((a / 2) * t ^ 2) := by gcongr
  calc
    t ^ 2 * Real.exp (-a * t ^ 2) ≤
        ((2 / a) * Real.exp ((a / 2) * t ^ 2)) * Real.exp (-a * t ^ 2) := by gcongr
    _ = (2 / a) * (Real.exp ((a / 2) * t ^ 2) * Real.exp (-a * t ^ 2)) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 2
      ring

private lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (2 / a)).mono'
    (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_exp_neg_mul_sq_le ha t

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) = √(Real.pi / b) / (2 * b) := by
  have hs : Set.Ioi (b / 2) ∈ 𝓝 b := Ioi_mem_nhds (half_lt_self hb)
  have hF_meas : ∀ᶠ c in 𝓝 b, AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) volume :=
    Eventually.of_forall fun c ↦ by fun_prop
  have hF_int : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ -t ^ 2 * Real.exp (-b * t ^ 2)) volume := by
    fun_prop
  have h_bound : ∀ᵐ t : ℝ ∂volume, ∀ c ∈ Set.Ioi (b / 2),
      ‖-t ^ 2 * Real.exp (-c * t ^ 2)‖ ≤ t ^ 2 * Real.exp (-(b / 2) * t ^ 2) := by
    refine Eventually.of_forall fun t c (hc : b / 2 < c) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (Real.exp_pos _)]
    gcongr
  have h_diff : ∀ᵐ t : ℝ ∂volume, ∀ c ∈ Set.Ioi (b / 2),
      HasDerivAt (fun u : ℝ ↦ Real.exp (-u * t ^ 2)) (-t ^ 2 * Real.exp (-c * t ^ 2)) c := by
    refine Eventually.of_forall fun t c _ ↦ ?_
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * t ^ 2) (-t ^ 2) c := by
      simpa using ((hasDerivAt_id c).neg.mul_const (t ^ 2))
    refine h1.exp.congr_deriv ?_
    ring
  have hderiv1 : HasDerivAt (fun c : ℝ ↦ ∫ t : ℝ, Real.exp (-c * t ^ 2))
      (∫ t : ℝ, -t ^ 2 * Real.exp (-b * t ^ 2)) b :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
      (integrable_sq_mul_exp_neg_mul_sq (half_pos hb)) h_diff).2
  have heq : (fun c : ℝ ↦ √(Real.pi / c)) =ᶠ[𝓝 b]
      (fun c : ℝ ↦ ∫ t : ℝ, Real.exp (-c * t ^ 2)) := by
    filter_upwards with c
    exact (integral_gaussian c).symm
  have hquot : HasDerivAt (fun c : ℝ ↦ Real.pi / c) (-Real.pi / b ^ 2) b := by
    simpa [div_eq_mul_inv] using (hasDerivAt_const b Real.pi).fun_div (hasDerivAt_id b) hb.ne'
  have hderiv2 : HasDerivAt (fun c : ℝ ↦ √(Real.pi / c))
      ((-Real.pi / b ^ 2) / (2 * √(Real.pi / b))) b :=
    hquot.sqrt (div_pos Real.pi_pos hb).ne'
  have huniq : ∫ t : ℝ, -t ^ 2 * Real.exp (-b * t ^ 2) =
      (-Real.pi / b ^ 2) / (2 * √(Real.pi / b)) :=
    (hderiv1.congr_of_eventuallyEq heq).unique hderiv2
  have hneg : ∫ t : ℝ, -t ^ 2 * Real.exp (-b * t ^ 2) =
      -(∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2)) := by
    simp_rw [neg_mul]
    exact integral_neg _
  rw [hneg] at huniq
  have hsq : √(Real.pi / b) * √(Real.pi / b) = Real.pi / b :=
    Real.mul_self_sqrt (div_pos Real.pi_pos hb).le
  have hsqrt_ne : √(Real.pi / b) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)).ne'
  have hb_ne : b ≠ 0 := hb.ne'
  linarith [show (-Real.pi / b ^ 2) / (2 * √(Real.pi / b)) = -(√(Real.pi / b) / (2 * b)) by
    calc
      (-Real.pi / b ^ 2) / (2 * √(Real.pi / b))
        = (-(√(Real.pi / b) * √(Real.pi / b) * b) / b ^ 2) / (2 * √(Real.pi / b)) := by
          rw [hsq]
          field_simp
      _ = -(√(Real.pi / b) / (2 * b)) := by
          field_simp]

private lemma weightedGaussianDensity_le_gaussianDensity_two_mul {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedGaussianDensity d γ x ≤ 4 * (2 : ℝ) ^ ((d : ℝ) / 2) * gaussianDensity d (2 * γ) x := by
  have hpi : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  have hu : ‖x‖ ^ 2 / (4 * γ) ≤ Real.exp (‖x‖ ^ 2 / (4 * γ)) := by
    linarith [Real.add_one_le_exp (‖x‖ ^ 2 / (4 * γ))]
  have hquad : (‖x‖ ^ 2 / γ) * Real.exp (-‖x‖ ^ 2 / (2 * γ)) ≤
      4 * Real.exp (-‖x‖ ^ 2 / (2 * (2 * γ))) := by
    calc
      (‖x‖ ^ 2 / γ) * Real.exp (-‖x‖ ^ 2 / (2 * γ))
        = (4 * (‖x‖ ^ 2 / (4 * γ))) * Real.exp (-‖x‖ ^ 2 / (2 * γ)) := by
          congr 1
          field_simp
      _ ≤ (4 * Real.exp (‖x‖ ^ 2 / (4 * γ))) * Real.exp (-‖x‖ ^ 2 / (2 * γ)) := by gcongr
      _ = 4 * (Real.exp (‖x‖ ^ 2 / (4 * γ)) * Real.exp (-‖x‖ ^ 2 / (2 * γ))) := by ring
      _ = 4 * Real.exp (-‖x‖ ^ 2 / (2 * (2 * γ))) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hrpow : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * γ)) ^ (-(d : ℝ) / 2) := by
    have hmul_eq : 2 * Real.pi * (2 * γ) = (2 * Real.pi * γ) * 2 := by ring
    have hzero : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [hmul_eq, Real.mul_rpow hpi.le zero_le_two, ← mul_assoc, mul_comm ((2 : ℝ) ^ ((d : ℝ) / 2)),
      mul_assoc ((2 * Real.pi * γ) ^ _), ← Real.rpow_add two_pos, hzero, Real.rpow_zero, mul_one]
  rw [weightedGaussianDensity_def, gaussianDensity_def, gaussianDensity_def]
  calc
    (‖x‖ ^ 2 / γ) * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * γ)))
      = (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
          ((‖x‖ ^ 2 / γ) * Real.exp (-‖x‖ ^ 2 / (2 * γ))) := by ring
    _ ≤ (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * (4 * Real.exp (-‖x‖ ^ 2 / (2 * (2 * γ)))) := by
        gcongr
    _ = 4 * (2 : ℝ) ^ ((d : ℝ) / 2) *
          ((2 * Real.pi * (2 * γ)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * (2 * γ)))) := by
        rw [hrpow]
        ring

/-- For `γ > 0`, the weighted Gaussian density `h_γ` is Bochner integrable on `ℝ^d`. -/
theorem integrable_weightedGaussianDensity (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (weightedGaussianDensity d γ) volume := by
  have hcont : Continuous (weightedGaussianDensity d γ) :=
    ((continuous_norm.pow 2).div_const γ).mul (continuous_gaussianDensity hγ)
  refine ((integrable_gaussianDensity d (mul_pos two_pos hγ)).const_mul
    (4 * (2 : ℝ) ^ ((d : ℝ) / 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ weightedGaussianDensity d γ x :=
    mul_nonneg (div_nonneg (sq_nonneg _) hγ.le) (gaussianDensity_nonneg hγ x)
  rw [Real.norm_of_nonneg hnonneg]
  exact weightedGaussianDensity_le_gaussianDensity_two_mul hγ x

private lemma integral_one_dim_weighted_gaussian {γ : ℝ} (hγ : 0 < γ) :
    ∫ t : ℝ, (t ^ 2 / γ) *
      ((2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * γ)⁻¹ * t ^ 2)) = 1 := by
  have hb : 0 < (2 * γ)⁻¹ := inv_pos.mpr (mul_pos two_pos hγ)
  have hrew : (fun t : ℝ ↦ (t ^ 2 / γ) *
      ((2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * γ)⁻¹ * t ^ 2))) =
      fun t : ℝ ↦ (γ⁻¹ * (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2)) *
        (t ^ 2 * Real.exp (-(2 * γ)⁻¹ * t ^ 2)) := by
    ext t
    ring
  rw [hrew, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb, div_inv_eq_mul,
    mul_comm Real.pi (2 * γ), mul_assoc 2 γ Real.pi, mul_comm γ Real.pi,
    ← mul_assoc 2 Real.pi γ, Real.sqrt_eq_rpow]
  have hpi : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  have hpi_ne : (2 * Real.pi * γ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
  have hpow_mul : (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * γ) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpi]
    norm_num
  have hγ_ne : γ ≠ 0 := hγ.ne'
  calc
    γ⁻¹ * (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) *
        ((2 * Real.pi * γ) ^ ((1 : ℝ) / 2) / (2 * (2 * γ)⁻¹))
      = γ⁻¹ * ((2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * γ) ^ ((1 : ℝ) / 2)) /
          (2 * (2 * γ)⁻¹) := by ring
    _ = γ⁻¹ * 1 / (2 * (2 * γ)⁻¹) := by rw [hpow_mul]
    _ = 1 := by field_simp

/-- For `γ > 0`, the weighted Gaussian density `h_γ(x) = (‖x‖² / γ) g_γ(x)` integrates to `d` on
`ℝ^d`. -/
theorem integral_weightedGaussianDensity (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : EuclideanSpace ℝ (Fin d), weightedGaussianDensity d γ x = (d : ℝ) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integral_comp'
    (weightedGaussianDensity d γ)]
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  let g1 : ℝ → ℝ := fun t ↦ (2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * γ)⁻¹ * t ^ 2)
  have hterm : ∀ v : Fin d → ℝ,
      weightedGaussianDensity d γ (WithLp.toLp 2 v) =
        ∑ i : Fin d, ∏ j : Fin d, if j = i then (v j ^ 2 / γ) * g1 (v j) else g1 (v j) := by
    intro v
    have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [weightedGaussianDensity_def, hnorm, Finset.sum_div, Finset.sum_mul,
      gaussianDensity_toLp_eq_prod d hγ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, g1]
    rw [← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hint_prod : ∀ i : Fin d,
      Integrable (fun v : Fin d → ℝ ↦
        ∏ j : Fin d, if j = i then (v j ^ 2 / γ) * g1 (v j) else g1 (v j)) volume := by
    intro i
    have hmeas : AEStronglyMeasurable (fun v : Fin d → ℝ ↦
        ∏ j : Fin d, if j = i then (v j ^ 2 / γ) * g1 (v j) else g1 (v j)) volume := by
      refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦ ?_
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte]
        dsimp [g1]
        fun_prop
      · simp only [hji, ↓reduceIte]
        dsimp [g1]
        exact Continuous.aestronglyMeasurable (by fun_prop)
    have hdom : Integrable (fun v : Fin d → ℝ ↦
        weightedGaussianDensity d γ (WithLp.toLp 2 v)) volume :=
      (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        |>.mpr (integrable_weightedGaussianDensity d hγ)
    refine hdom.mono' hmeas (Eventually.of_forall fun v ↦ ?_)
    have hnonneg : ∀ j : Fin d,
        0 ≤ if j = i then (v j ^ 2 / γ) * g1 (v j) else g1 (v j) := by
      intro j
      split_ifs <;> positivity
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hnonneg j), hterm v]
    exact Finset.single_le_sum
      (f := fun k : Fin d ↦ ∏ j : Fin d, if j = k then (v j ^ 2 / γ) * g1 (v j) else g1 (v j))
      (fun k _ ↦ Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity)
      (Finset.mem_univ i)
  simp_rw [hterm]
  rw [integral_finsetSum _ fun i _ ↦ hint_prod i]
  have heach : ∀ i : Fin d,
      (∫ v : Fin d → ℝ,
        ∏ j : Fin d, if j = i then (v j ^ 2 / γ) * g1 (v j) else g1 (v j)) = 1 := by
    intro i
    rw [integral_fintype_prod_volume_eq_prod
      (fun (j : Fin d) (t : ℝ) ↦ if j = i then (t ^ 2 / γ) * g1 t else g1 t)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    rw [integral_one_dim_weighted_gaussian hγ, one_mul]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
    exact integral_one_dim_gaussian hγ
  simp [heach]

/-! ### 2. Weak convergence of isotropic Gaussians to `δ_0` -/

/-- Scaling identity for the isotropic Gaussian density: `g_γ(√γ z) = (√γ)^(-d) g_1(z)`. -/
theorem gaussianDensity_sqrt_smul {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ (√γ • z) = ((√γ) ^ d)⁻¹ * gaussianDensity d 1 z := by
  have hr : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hnorm : ‖√γ • z‖ ^ 2 = γ * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, Real.sq_sqrt hγ.le]
  have hrpow : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) =
      ((√γ) ^ d)⁻¹ * (2 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
    rw [mul_one, Real.mul_rpow hpi.le hγ.le, mul_comm ((2 * Real.pi) ^ _)]
    congr 1
    calc
      γ ^ (-(d : ℝ) / 2) = ((√γ) ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) := by
        rw [Real.rpow_two, Real.sq_sqrt hγ.le]
      _ = (√γ) ^ ((2 : ℝ) * (-(d : ℝ) / 2)) := by rw [← Real.rpow_mul hr.le]
      _ = (√γ) ^ (-(d : ℝ)) := by
        congr 1
        ring
      _ = ((√γ) ^ d)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [gaussianDensity_def, gaussianDensity_def, hnorm, hrpow, mul_assoc]
  congr 2
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

/-- Scaling identity for the weighted Gaussian density: `h_γ(√γ z) = (√γ)^(-d) h_1(z)`. -/
theorem weightedGaussianDensity_sqrt_smul {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin d)) :
    weightedGaussianDensity d γ (√γ • z) = ((√γ) ^ d)⁻¹ * weightedGaussianDensity d 1 z := by
  have hr : 0 ≤ √γ := Real.sqrt_nonneg γ
  have hnorm : ‖√γ • z‖ ^ 2 = γ * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr, mul_pow, Real.sq_sqrt hγ.le]
  rw [weightedGaussianDensity_def, weightedGaussianDensity_def, hnorm,
    gaussianDensity_sqrt_smul hγ z]
  have hγ0 : γ ≠ 0 := hγ.ne'
  rw [div_one, mul_div_cancel_left₀ _ hγ0]
  ring

/-- The isotropic Gaussian density `g_γ` (`γ > 0`) packaged as a `ProbabilityMeasure` on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianProbabilityMeasure (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨densityMeasure (gaussianDensity d γ),
    (isPositiveDensity_gaussianDensity d hγ).isProbabilityMeasure_densityMeasure⟩

theorem gaussianProbabilityMeasure_def (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (gaussianProbabilityMeasure d hγ : Measure (EuclideanSpace ℝ (Fin d))) =
      densityMeasure (gaussianDensity d γ) :=
  rfl

/-- As `γ → 0⁺`, the isotropic Gaussian probability measures `g_γ` converge weakly to `δ_0` on
`ProbabilityMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_gaussianProbabilityMeasure_dirac_zero (d : ℕ) :
    Filter.Tendsto
      (fun γ : ℝ ↦ if h : 0 < γ then gaussianProbabilityMeasure d h
        else ⟨Measure.dirac 0, inferInstance⟩)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟨Measure.dirac 0, inferInstance⟩) := by
  let μs : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun γ ↦ if h : 0 < γ then gaussianProbabilityMeasure d h else ⟨Measure.dirac 0, inferInstance⟩
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨Measure.dirac 0, inferInstance⟩
  change Filter.Tendsto μs (nhdsWithin 0 (Set.Ioi 0)) (nhds μ₀)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hdirac : ∫ y, f y ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d))) = f 0 := by
    change ∫ y, f y ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) = f 0
    simp
  rw [hdirac]
  have hcongr : (fun γ : ℝ ↦ ∫ y, f y ∂(μs γ : Measure (EuclideanSpace ℝ (Fin d)))) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun γ : ℝ ↦ ∫ z, gaussianDensity d 1 z * f (√γ • z)) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hμ : (μs γ : Measure (EuclideanSpace ℝ (Fin d))) =
        densityMeasure (gaussianDensity d γ) := by
      simp [μs, hγ, gaussianProbabilityMeasure_def]
    rw [hμ, densityMeasure_def]
    have hmeas : AEMeasurable (fun y ↦ ENNReal.ofReal (gaussianDensity d γ y)) volume :=
      (integrable_gaussianDensity d hγ).1.aemeasurable.ennreal_ofReal
    have hlt : ∀ᵐ y ∂volume, ENNReal.ofReal (gaussianDensity d γ y) < ⊤ :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
    have htoReal : (∫ y, (ENNReal.ofReal (gaussianDensity d γ y)).toReal • f y) =
        ∫ y, gaussianDensity d γ y * f y := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianDensity_nonneg hγ y), smul_eq_mul]
    rw [htoReal]
    have hr_ne : (√γ) ^ d ≠ 0 := pow_ne_zero d (Real.sqrt_pos.mpr hγ).ne'
    calc
      (∫ y, gaussianDensity d γ y * f y)
        = ((√γ) ^ d) • ∫ z, gaussianDensity d γ (√γ • z) * f (√γ • z) := by
          rw [Measure.integral_comp_smul_of_nonneg volume
            (fun y ↦ gaussianDensity d γ y * f y) (√γ),
            finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
          exact Real.sqrt_nonneg γ
      _ = ((√γ) ^ d) • ∫ z, (((√γ) ^ d)⁻¹ * gaussianDensity d 1 z) * f (√γ • z) := by
          simp_rw [gaussianDensity_sqrt_smul hγ]
      _ = ∫ z, gaussianDensity d 1 z * f (√γ • z) := by
          simp_rw [mul_assoc, ← smul_eq_mul (a := ((√γ) ^ d)⁻¹), integral_smul, smul_smul,
            mul_inv_cancel₀ hr_ne, one_smul]
  rw [tendsto_congr' hcongr]
  have hlim : Filter.Tendsto (fun γ : ℝ ↦ ∫ z, gaussianDensity d 1 z * f (√γ • z))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ z, gaussianDensity d 1 z * f 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ ‖f‖ * gaussianDensity d 1 z)
      (Eventually.of_forall fun γ ↦ ?_)
      (Eventually.of_forall fun γ ↦ Eventually.of_forall fun z ↦ ?_)
      ((integrable_gaussianDensity d one_pos).const_mul ‖f‖)
      (Eventually.of_forall fun z ↦ ?_)
    · exact ((continuous_gaussianDensity one_pos).mul
        (f.continuous.comp ((continuous_const (y := √γ)).smul continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianDensity_nonneg one_pos z), mul_comm]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (√γ • z))
        (gaussianDensity_nonneg one_pos z)
    · have hsqrt : Filter.Tendsto (fun γ : ℝ ↦ √γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      have harg : Filter.Tendsto (fun γ : ℝ ↦ √γ • z)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using hsqrt.smul_const z
      exact tendsto_const_nhds.mul (f.continuous.continuousAt.tendsto.comp harg)
  have hconst : ∫ z, gaussianDensity d 1 z * f 0 = f 0 := by
    rw [integral_mul_const, integral_gaussianDensity d one_pos, one_mul]
  rwa [hconst] at hlim

/-- Any extension `F` of the score operator to `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))`
is discontinuous at `δ_0` (at every `x ≠ 0`) with respect to the weak topology. -/
theorem not_continuousAt_extension_weakTopology {d : ℕ}
    (F : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF : ∀ γ (hγ : 0 < γ),
      F (gaussianProbabilityMeasure d hγ) = score (gaussianDensity d γ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ¬ ContinuousAt (fun μ ↦ F μ x) ⟨Measure.dirac 0, inferInstance⟩ := by
  intro hcont
  let γPath : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun γ ↦ if h : 0 < γ then gaussianProbabilityMeasure d h else ⟨Measure.dirac 0, inferInstance⟩
  have h1 : Filter.Tendsto (fun γ : ℝ ↦ ‖F (γPath γ) x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖F ⟨Measure.dirac 0, inferInstance⟩ x‖) :=
    (hcont.tendsto.comp (tendsto_gaussianProbabilityMeasure_dirac_zero d)).norm
  have hcongr : (fun γ : ℝ ↦ ‖F (γPath γ) x‖) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun γ : ℝ ↦ ‖score (gaussianDensity d γ) x‖) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hpath : γPath γ = gaussianProbabilityMeasure d hγ := dite_eq_left hγ
    rw [hpath, hF γ hγ]
  have h2 : Filter.Tendsto (fun γ : ℝ ↦ ‖score (gaussianDensity d γ) x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖F ⟨Measure.dirac 0, inferInstance⟩ x‖) :=
    h1.congr' hcongr
  have htop := tendsto_norm_score_gaussianDensity_atTop hx
  have hev1 : ∀ᶠ γ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖score (gaussianDensity d γ) x‖ < ‖F ⟨Measure.dirac 0, inferInstance⟩ x‖ + 1 :=
    h2.eventually (gt_mem_nhds (lt_add_one _))
  have hev2 : ∀ᶠ γ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖F ⟨Measure.dirac 0, inferInstance⟩ x‖ + 1 ≤ ‖score (gaussianDensity d γ) x‖ :=
    htop.eventually_ge_atTop (‖F ⟨Measure.dirac 0, inferInstance⟩ x‖ + 1)
  obtain ⟨γ, hlt, hge⟩ := (hev1.and hev2).exists
  linarith

/-- Any extension `F` of the score operator from `P(ℝ^d)` to `ProbabilityMeasure (ℝ^d)` is
discontinuous at `δ_0` (at every `x ≠ 0`) with respect to the weak topology. -/
theorem not_continuousAt_extension_weakTopology_of_isPositiveDensity {d : ℕ}
    (F : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF : ∀ (p : EuclideanSpace ℝ (Fin d) → ℝ) (hp : IsPositiveDensity p),
      F ⟨densityMeasure p, hp.isProbabilityMeasure_densityMeasure⟩ = score p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ¬ ContinuousAt (fun μ ↦ F μ x) ⟨Measure.dirac 0, inferInstance⟩ :=
  not_continuousAt_extension_weakTopology F
    (fun γ hγ ↦ hF (gaussianDensity d γ) (isPositiveDensity_gaussianDensity d hγ)) hx

end

end

end Papers.arxiv_2509_24710
