module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gaussian-Fourier Identities and Ball-Correlation Bounds for Finite Euclidean Measures

This file establishes the exact Gaussian-Fourier energy identity, uniform near-zero frequency
lower bounds, the uniform two-sided comparison between spatial ball-correlation integrals
`∫ x, (μ (Metric.closedBall x r)).toReal ∂μ` and frequency-ball `L²` integrals
`∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2`, and the exact Riesz-Fourier energy identity
for finite Borel measures on `EuclideanSpace ℝ (Fin d)`.

Rather than passing through singular measure-function convolutions, the proofs evaluate inner
Gaussian Fourier integrals directly via Fubini's theorem (`MeasureTheory.integral_integral_swap`),
Tonelli's theorem (`MeasureTheory.lintegral_lintegral_swap`), and
`GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace`.

## Main declarations

* `integrable_exp_mul_norm_charFun_sq`,
  `integral_exp_mul_norm_charFun_sq`,
  `integral_exp_mul_norm_charFun_sq_prod`: integrability and exact Gaussian-Fourier
  energy identity for finite Borel measures on `EuclideanSpace ℝ (Fin d)`.
* `integrableOn_norm_charFun_sq_closedBall`,
  `norm_charFun_sub_one_le_of_measure_compl_closedBall_eq_zero`,
  `one_half_le_norm_charFun_of_measure_compl_closedBall_eq_zero`,
  `one_fourth_mul_volume_le_setIntegral_norm_charFun_sq`,
  `setIntegral_norm_charFun_sq_pos_of_measure_compl_closedBall_eq_zero`,
  `exists_pos_forall_le_setIntegral_norm_charFun_sq`: uniform near-zero frequency
  lower bounds for compactly supported probability measures and single-measure lower bounds for
  arbitrary probability measures.
* `integrable_measure_closedBall_toReal`,
  `exists_measure_closedBall_fourier_bounds`,
  `exists_measure_closedBall_fourier_bounds_of_support_subset`,
  `exists_measure_closedBall_fourier_bounds_of_isProbabilityMeasure`: uniform and
  single-measure two-sided ball-correlation vs Fourier-ball estimates.
* `lintegral_rpow_norm_charFun_sq`,
  `lintegral_rpow_norm_charFun_sq_eq`,
  `lintegral_rpow_norm_charFun_sq_lt_top_iff`: exact Riesz-Fourier energy identity
  for `0 < s < d` via Gamma-mixture Tonelli integration.
* `setIntegral_norm_charFun_dirac_zero_sq_fin_one`,
  `lintegral_rpow_norm_charFun_dirac_zero_sq_eq_top`,
  `exists_isProbabilityMeasure_withDensity_bounded_charFun_sq_fin_one`,
  `not_exists_uniform_lower_bound_setIntegral_norm_charFun_sq_fin_one`: non-vacuity
  and bounded-support sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, Section 4
(`\label{FourierSec}`):

* `\label{fourier1}`, `\label{double}`, `\label{boundint}`, `\label{nearzero}`:
  `integral_exp_mul_norm_charFun_sq`,
  `one_fourth_mul_volume_le_setIntegral_norm_charFun_sq`,
  `exists_measure_closedBall_fourier_bounds`,
  `exists_measure_closedBall_fourier_bounds_of_support_subset`,
  `exists_measure_closedBall_fourier_bounds_of_isProbabilityMeasure`.
* `\label{haudim}`, `\label{hauf2}` (Riesz-Fourier identity underlying Eq. (4.6)):
  `lintegral_rpow_norm_charFun_sq`,
  `lintegral_rpow_norm_charFun_sq_eq`,
  `lintegral_rpow_norm_charFun_sq_lt_top_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21217


open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ComplexConjugate Topology

/-! ### 1. Exact Finite-Measure Gaussian-Fourier Identity -/

section GaussianFourierIdentity

private lemma sq_rpow_eq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast (x ^ p) 2, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

private lemma rpow_sq_half {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2) ^ (q / 2) = x ^ q := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

private lemma integrable_rexp_neg_mul_sq_norm_euclideanSpace {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (show 0 < (b : ℂ).re by simpa using hb) 0 (0 : EuclideanSpace ℝ (Fin d))
  refine hc.norm.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [zero_mul, add_zero, show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp, Complex.ofReal_re]

private lemma integrable_spatial_gaussian_prod {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖p.1 - p.2‖ ^ 2 / c)) (μ.prod μ) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc.le))

private lemma integrable_spatial_gaussian_right {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x - y‖ ^ 2 / c)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun _ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc.le))

/-- For any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` and `σ > 0`, the
Gaussian-weighted squared modulus of the characteristic function
`z ↦ Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2` is integrable with respect to Lebesgue
measure. -/
theorem integrable_exp_mul_norm_charFun_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2) volume := by
  have hg := integrable_rexp_neg_mul_sq_norm_euclideanSpace (d := d)
    (b := σ ^ 2 / 2) (by positivity)
  have hcont : Continuous (charFun μ) := continuous_charFun
  refine (hg.mul_const ((μ.real Set.univ) ^ 2)).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  gcongr
  exact norm_charFun_le z

private lemma charFun_mul_conj_eq_integral_prod {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (z : EuclideanSpace ℝ (Fin d)) :
    ((‖charFun μ z‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪p.1 - p.2, z⟫ : ℂ) * Complex.I) ∂(μ.prod μ) := by
  rw [Complex.ofReal_pow, (Complex.mul_conj' (charFun μ z)).symm, charFun_apply, ← integral_conj,
    ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    inner_sub_left, Complex.ofReal_sub]
  congr 1; ring

private lemma inner_gaussian_cexp_integral {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (∫ z : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * ‖z‖ ^ 2 + Complex.I * ⟪w, z⟫)) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
        Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
  let b : ℂ := ((σ ^ 2 / 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by change 0 < ((σ ^ 2 / 2 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb Complex.I w
  rw [Fintype.card_fin] at h
  rw [h]
  have hdiv : (Real.pi : ℂ) / b = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
    simp only [b]; push_cast; field_simp [hσ.ne']
  have hcpow : ((Real.pi : ℂ) / b) ^ ((d : ℂ) / 2) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) : ℝ) : ℂ) := by
    rw [hdiv, show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [Real.div_rpow (by positivity) (by positivity), rpow_sq_half hσ.le, div_eq_mul_inv,
      ← Real.rpow_neg hσ.le]
  have hexp_arg : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * b) =
      ((-‖w‖ ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    simp only [b, Complex.I_sq]; push_cast; field_simp [hσ.ne']; ring
  rw [hcpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_assoc]

/-- Exact Gaussian-Fourier energy identity over `μ.prod μ`: for any finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)` and `σ > 0`, the Gaussian-weighted `L²` integral of `charFun μ` equals
`(2π)^(d/2) σ^(-d)` times the product-measure integral of the spatial Gaussian kernel
`(x, y) ↦ exp(-‖x - y‖² / (2σ²))`. -/
theorem integral_exp_mul_norm_charFun_sq_prod {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)) ∂(μ.prod μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg : Integrable (fun z : E ↦ Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_euclideanSpace (by positivity)
  let F : (E × E) → E → ℂ := fun p z ↦
    Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * ‖z‖ ^ 2 + Complex.I * ⟪p.1 - p.2, z⟫)
  have hF_int : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hg).mono'
      (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [one_mul, Complex.exp_add, show -((σ ^ 2 / 2 : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 =
      ((-(σ ^ 2 / 2) * ‖q.2‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, mul_comm Complex.I, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, Complex.ofReal_re]
  rw [← Complex.ofReal_inj]
  calc
    ((∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 : ℝ) : ℂ)
      = ∫ z : E, ((Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) : ℝ) : ℂ) *
          ((‖charFun μ z‖ ^ 2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (.of_forall fun _ ↦ by push_cast; rfl)
    _ = ∫ z : E, ∫ p : E × E, F p z ∂(μ.prod μ) := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [charFun_mul_conj_eq_integral_prod μ z, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [F]; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    _ = ∫ p : E × E, (∫ z : E, F p z) ∂(μ.prod μ) := (integral_integral_swap hF_int).symm
    _ = ∫ p : E × E,
          (((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
            Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) ∂(μ.prod μ) :=
        integral_congr_ae (.of_forall fun p ↦ inner_gaussian_cexp_integral hσ (p.1 - p.2))
    _ = (((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
          ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)) ∂(μ.prod μ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ ↦ by push_cast; rfl)

/-- Exact Gaussian-Fourier energy identity for finite Borel measures on `EuclideanSpace ℝ (Fin d)`:
for any `σ > 0`, `∫ z, exp(-(σ²/2) ‖z‖²) ‖charFun μ z‖²` equals `(2π)^(d/2) σ^(-d)` times the
iterated spatial integral `∫ x, ∫ y, exp(-‖x - y‖² / (2σ²)) ∂μ ∂μ`. -/
theorem integral_exp_mul_norm_charFun_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
        ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ := by
  rw [integral_exp_mul_norm_charFun_sq_prod μ hσ]
  congr 1
  exact integral_prod _ (integrable_spatial_gaussian_prod μ (by positivity))

end GaussianFourierIdentity

/-! ### 2. Near-Zero Frequency Lower Bounds for Probability Measures -/

section NearZeroBounds

/-- For any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` and any radius `R : ℝ`, the
squared modulus `z ↦ ‖charFun μ z‖ ^ 2` is integrable on `Metric.closedBall 0 R`. -/
theorem integrableOn_norm_charFun_sq_closedBall {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (R : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖charFun μ z‖ ^ 2)
      (Metric.closedBall 0 R) volume := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖charFun μ z‖ ^ 2) :=
    (continuous_charFun (μ := μ)).norm.pow 2
  refine (integrableOn_const (C := (μ.real Set.univ) ^ 2)
    (hs := measure_closedBall_lt_top.ne)).mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  gcongr
  exact norm_charFun_le z

private lemma norm_cexp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
    (by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring)

/-- For a probability measure `μ` on `EuclideanSpace ℝ (Fin d)` concentrated on
`Metric.closedBall 0 ρ`, its characteristic function satisfies `‖charFun μ z - 1‖ ≤ ρ * ‖z‖`
for every frequency `z`. -/
theorem norm_charFun_sub_one_le_of_measure_compl_closedBall_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {ρ : ℝ}
    (hμ : μ (Metric.closedBall 0 ρ)ᶜ = 0) (z : EuclideanSpace ℝ (Fin d)) :
    ‖charFun μ z - 1‖ ≤ ρ * ‖z‖ := by
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun _ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hsub : charFun μ z - 1 =
      ∫ x : EuclideanSpace ℝ (Fin d), (Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - 1) ∂μ := by
    rw [integral_sub hint1 (integrable_const (1 : ℂ)), ← charFun_apply]; simp
  calc
    ‖charFun μ z - 1‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          ‖Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - 1‖ ∂μ :=
        hsub ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), ρ * ‖z‖ ∂μ := by
        refine integral_mono_ae (hint1.sub (integrable_const 1)).norm (integrable_const _) ?_
        filter_upwards [mem_ae_iff.mpr hμ] with x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact (norm_cexp_ofReal_mul_I_sub_one_le _).trans
          ((abs_real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg z)))
    _ = ρ * ‖z‖ := by simp

/-- For a probability measure `μ` on `EuclideanSpace ℝ (Fin d)` concentrated on
`Metric.closedBall 0 ρ` with `ρ > 0`, we have `1 / 2 ≤ ‖charFun μ z‖` whenever
`‖z‖ ≤ (2 * ρ)⁻¹`. -/
theorem one_half_le_norm_charFun_of_measure_compl_closedBall_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 < ρ)
    (hμ : μ (Metric.closedBall 0 ρ)ᶜ = 0) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z‖ ≤ (2 * ρ)⁻¹) :
    1 / 2 ≤ ‖charFun μ z‖ := by
  have hdiff : ‖charFun μ z - 1‖ ≤ 1 / 2 :=
    (norm_charFun_sub_one_le_of_measure_compl_closedBall_eq_zero hμ z).trans
      ((mul_le_mul_of_nonneg_left hz hρ.le).trans_eq (by field_simp [hρ.ne']))
  have htri : 1 - ‖charFun μ z‖ ≤ ‖charFun μ z - 1‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (charFun μ z)
  linarith

private lemma volume_closedBall_toReal_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal :=
  ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    measure_closedBall_lt_top.ne

private lemma one_fourth_mul_volume_le_of_ball_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {R₀ R : ℝ} (hR : R₀ ≤ R)
    (hlo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀, 1 / 2 ≤ ‖charFun μ z‖) :
    (1 / 4) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)).toReal ≤
      ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 := by
  calc
    (1 / 4) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)).toReal
      = ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀, (1 / 4 : ℝ) := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in Metric.closedBall 0 R₀, ‖charFun μ z‖ ^ 2 :=
        setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          (integrableOn_norm_charFun_sq_closedBall μ R₀) measurableSet_closedBall fun z hz ↦ by
          nlinarith [hlo z hz]
    _ ≤ ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 :=
        setIntegral_mono_set (integrableOn_norm_charFun_sq_closedBall μ R)
          (.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Metric.closedBall_subset_closedBall hR))

/-- Uniform near-zero `L²` lower bound: for any probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` concentrated on `Metric.closedBall 0 ρ` (`ρ > 0`) and any
`R ≥ (2 * ρ)⁻¹`, the frequency-ball integral `∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2` is
at least `(1 / 4) * (volume (Metric.closedBall 0 (2 * ρ)⁻¹)).toReal`. -/
theorem one_fourth_mul_volume_le_setIntegral_norm_charFun_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 < ρ)
    (hμ : μ (Metric.closedBall 0 ρ)ᶜ = 0) {R : ℝ} (hR : (2 * ρ)⁻¹ ≤ R) :
    (1 / 4) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ)⁻¹)).toReal ≤
      ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 :=
  one_fourth_mul_volume_le_of_ball_bound μ hR fun _ hz ↦
    one_half_le_norm_charFun_of_measure_compl_closedBall_eq_zero hρ hμ
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)

/-- Strict positivity of the uniform lower bound for compactly supported probability measures: for
`ρ > 0`, `μ (Metric.closedBall 0 ρ)ᶜ = 0`, and `R ≥ (2 * ρ)⁻¹`, the integral
`∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2` is strictly positive. -/
theorem setIntegral_norm_charFun_sq_pos_of_measure_compl_closedBall_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 < ρ)
    (hμ : μ (Metric.closedBall 0 ρ)ᶜ = 0) {R : ℝ} (hR : (2 * ρ)⁻¹ ≤ R) :
    0 < ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 :=
  (mul_pos (by norm_num) (volume_closedBall_toReal_pos (by positivity))).trans_le
    (one_fourth_mul_volume_le_setIntegral_norm_charFun_sq hρ hμ hR)

/-- Single-measure near-zero `L²` lower bound without bounded support: for every Borel probability
measure `μ` on `EuclideanSpace ℝ (Fin d)`, continuity of `charFun μ` at `0` yields `R₀ > 0` and
`c₀ > 0` such that `c₀ ≤ ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2` for all `R ≥ R₀`. -/
theorem exists_pos_forall_le_setIntegral_norm_charFun_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ R₀ : ℝ, ∃ c₀ : ℝ, 0 < R₀ ∧ 0 < c₀ ∧
      ∀ R : ℝ, R₀ ≤ R → c₀ ≤ ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_charFun (μ := μ)).norm.continuousAt (x := 0)) (1 / 2) (by norm_num)
  refine ⟨δ / 2, (1 / 4) *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2))).toReal,
    half_pos hδ, mul_pos (by norm_num) (volume_closedBall_toReal_pos (half_pos hδ)),
    fun R hR ↦ one_fourth_mul_volume_le_of_ball_bound μ hR fun z hz ↦ ?_⟩
  have hdist := hball ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδ))
  rw [charFun_zero, probReal_univ, Complex.ofReal_one, norm_one, Real.dist_eq] at hdist
  linarith [abs_lt.mp hdist]

end NearZeroBounds

/-! ### 3. Two-Sided Ball-Correlation vs Fourier-Ball Estimates -/

section BallCorrelationFourierBounds

/-- For any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` and any radius `r : ℝ`, the
ball-mass function `x ↦ (μ (Metric.closedBall x r)).toReal` is `μ`-integrable. -/
theorem integrable_measure_closedBall_toReal {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (μ (Metric.closedBall x r)).toReal) μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (E × E) := {p : E × E | dist p.1 p.2 ≤ r}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_dist continuous_const).measurableSet
  have hS_int : Integrable (S.indicator (fun _ : E × E ↦ (1 : ℝ))) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_const.indicator hS_meas).aestronglyMeasurable
      (.of_forall fun p ↦ by by_cases hp : p ∈ S <;> simp [hp])
  refine hS_int.integral_prod_left.congr (.of_forall fun x ↦ ?_)
  have hslice : (fun y : E ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
      (Metric.closedBall x r).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases hy : y ∈ Metric.closedBall x r
    · have hxy : (x, y) ∈ S := by simpa [S, Metric.mem_closedBall, dist_comm] using hy
      simp [hy, hxy]
    · have hxy : (x, y) ∉ S := by simpa [S, Metric.mem_closedBall, dist_comm] using hy
      simp [hy, hxy]
  dsimp only
  rw [hslice, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
    Measure.real_def]

private lemma exists_pos_rpow_mul_exp_neg_rpow_le (A : ℝ) {B α η : ℝ}
    (hB : 0 < B) (hα : 0 < α) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → r ≤ δ →
      r ^ (-A) * Real.exp (-B * r ^ (-α)) ≤ η := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A / α) B hB).eventually (gt_mem_nhds hη))
  let M' : ℝ := max 1 M
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_left 1 M)
  refine ⟨M' ^ (-α⁻¹), Real.rpow_pos_of_pos hM' _, fun {r} hr hrδ ↦ ?_⟩
  have huM' : M' ≤ r ^ (-α) := by
    calc
      M' = (M' ^ (-α⁻¹)) ^ (-α) := by
        rw [← Real.rpow_mul hM'.le, show -α⁻¹ * -α = 1 by field_simp [hα.ne'], Real.rpow_one]
      _ ≤ r ^ (-α) := Real.rpow_le_rpow_of_nonpos hr hrδ (neg_nonpos.mpr hα.le)
  have hu_lt := hM (r ^ (-α)) ((le_max_right 1 M).trans huM')
  have hu_eq : (r ^ (-α)) ^ (A / α) = r ^ (-A) := by
    rw [← Real.rpow_mul hr.le]; congr 1; field_simp [hα.ne']
  exact hu_eq ▸ hu_lt.le

private lemma integral_measure_closedBall_le_aux {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {ε r : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr₀ : 0 < r) (hr₁ : r < 1) :
    (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) ≤
      Real.exp (1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 - ε)) *
        ((∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) +
          (4 * Real.pi) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (1 - ε)) *
            Real.exp (-(1 / 4) * r ^ (-2 * ε))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : ℝ := r ^ (1 - ε)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hr₀ _
  have hrσ : r ≤ σ :=
    (Real.rpow_one r).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁.le (by linarith))
  have hspatial_pt : ∀ x : E,
      (μ (Metric.closedBall x r)).toReal ≤
        Real.exp (1 / 2) * ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ := fun x ↦ by
    rw [← Measure.real_def, ← mul_one (μ.real _), ← smul_eq_mul,
      ← integral_indicator_const _ measurableSet_closedBall, ← integral_const_mul]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_closedBall)
      ((integrable_spatial_gaussian_right μ x (by positivity)).const_mul _) fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall x r
    · rw [Set.indicator_of_mem hy, ← Real.exp_add, neg_div]
      have hnorm : ‖x - y‖ ≤ σ := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy; exact hy.trans hrσ
      have hsq : ‖x - y‖ ^ 2 ≤ σ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - y)]) hnorm
      have hdiv : ‖x - y‖ ^ 2 / (2 * σ ^ 2) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (by field_simp [hσ.ne'])
      exact Real.one_le_exp (by linarith)
    · rw [Set.indicator_of_notMem hy]; positivity
  have hspatial : (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) ≤
      Real.exp (1 / 2) * ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_measure_closedBall_toReal μ r)
      ((integrable_spatial_gaussian_prod μ (by positivity)).integral_prod_left.const_mul _)
      hspatial_pt
  have hgauss_eq : ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 - ε)) *
        ∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 := by
    rw [integral_exp_mul_norm_charFun_sq μ hσ]
    have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have hσpow : r ^ ((d : ℝ) * (1 - ε)) * σ ^ (-(d : ℝ)) = 1 := by
      dsimp only [σ]
      rw [← Real.rpow_mul hr₀.le, ← Real.rpow_add hr₀,
        show (d : ℝ) * (1 - ε) + (1 - ε) * -(d : ℝ) = 0 by ring, Real.rpow_zero]
    calc
      ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ
        = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
            (r ^ ((d : ℝ) * (1 - ε)) * σ ^ (-(d : ℝ))) *
            ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ := by
          rw [hpi, hσpow, one_mul, one_mul]
      _ = _ := by ring
  have hfreq_split : (∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2) ≤
      (∫ z in Metric.closedBall (0 : E) r⁻¹, ‖charFun μ z‖ ^ 2) +
        (4 * Real.pi) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (1 - ε)) *
          Real.exp (-(1 / 4) * r ^ (-2 * ε)) := by
    have hquarter_int : Integrable (fun z : E ↦ Real.exp (-(σ ^ 2 / 4) * ‖z‖ ^ 2)) volume :=
      integrable_rexp_neg_mul_sq_norm_euclideanSpace (by positivity)
    have hball_int : Integrable ((Metric.closedBall (0 : E) r⁻¹).indicator
        (fun z : E ↦ ‖charFun μ z‖ ^ 2)) volume :=
      (integrableOn_norm_charFun_sq_closedBall μ r⁻¹).integrable_indicator measurableSet_closedBall
    have hint_le : (∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2) ≤
        ∫ z : E, ((Metric.closedBall (0 : E) r⁻¹).indicator (fun z : E ↦ ‖charFun μ z‖ ^ 2) z +
          Real.exp (-(1 / 4) * r ^ (-2 * ε)) * Real.exp (-(σ ^ 2 / 4) * ‖z‖ ^ 2)) := by
      refine integral_mono (integrable_exp_mul_norm_charFun_sq μ hσ)
        (hball_int.add (hquarter_int.const_mul _)) fun z ↦ ?_
      by_cases hz : z ∈ Metric.closedBall (0 : E) r⁻¹
      · rw [Set.indicator_of_mem hz]
        have hexp_le : Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg σ, sq_nonneg ‖z‖])
        have h1 := (mul_le_mul_of_nonneg_right hexp_le (sq_nonneg ‖charFun μ z‖)).trans_eq
          (one_mul _)
        linarith [mul_pos (Real.exp_pos (-(1 / 4) * r ^ (-2 * ε)))
          (Real.exp_pos (-(σ ^ 2 / 4) * ‖z‖ ^ 2))]
      · rw [Set.indicator_of_notMem hz, zero_add]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hchar : ‖charFun μ z‖ ^ 2 ≤ 1 := by
          nlinarith [norm_charFun_le_one (μ := μ) z, norm_nonneg (charFun μ z)]
        have hσr : σ * r⁻¹ = r ^ (-ε) := by
          dsimp only [σ]; rw [← Real.rpow_neg_one r, ← Real.rpow_add hr₀]; congr 1; ring
        have hsq : r ^ (-2 * ε) ≤ σ ^ 2 * ‖z‖ ^ 2 := by
          have h1 : (σ * r⁻¹) ^ 2 ≤ (σ * ‖z‖) ^ 2 := by gcongr
          rw [hσr, sq_rpow_eq hr₀.le, show 2 * -ε = -2 * ε by ring] at h1
          linarith [show (σ * ‖z‖) ^ 2 = σ ^ 2 * ‖z‖ ^ 2 by ring]
        calc
          Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2
            ≤ Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * 1 := by gcongr
          _ = Real.exp (-(σ ^ 2 / 4) * ‖z‖ ^ 2) * Real.exp (-(σ ^ 2 / 4) * ‖z‖ ^ 2) := by
            rw [mul_one, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(1 / 4) * r ^ (-2 * ε)) * Real.exp (-(σ ^ 2 / 4) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    rw [integral_add hball_int (hquarter_int.const_mul _),
      integral_indicator measurableSet_closedBall, integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < σ ^ 2 / 4),
      finrank_euclideanSpace_fin] at hint_le
    have hval : (Real.pi / (σ ^ 2 / 4)) ^ ((d : ℝ) / 2) =
        (4 * Real.pi) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (1 - ε)) := by
      rw [show Real.pi / (σ ^ 2 / 4) = 4 * Real.pi / σ ^ 2 by field_simp [hσ.ne'],
        Real.div_rpow (by positivity) (by positivity), rpow_sq_half hσ.le, div_eq_mul_inv,
        ← Real.rpow_neg hσ.le]
      dsimp only [σ]; rw [← Real.rpow_mul hr₀.le]; congr 2; ring
    rw [hval] at hint_le
    linarith
  rw [hgauss_eq] at hspatial
  calc
    (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ)
      ≤ Real.exp (1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 - ε)) *
          ∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 := by linarith
    _ ≤ _ := by gcongr

private lemma le_integral_measure_closedBall_aux {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {ε r : ℝ} (hε₀ : 0 < ε) (hr₀ : 0 < r) (hr₁ : r < 1) :
    Real.exp (-(1 / 2)) * (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) ≤
      (2 * Real.pi) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (1 + ε)) *
        ((∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) +
          Real.exp (-(1 / 2) * r ^ (-2 * ε))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : ℝ := r ^ (1 + ε)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hr₀ _
  have hfreq_lo : Real.exp (-(1 / 2)) * (∫ z in Metric.closedBall (0 : E) r⁻¹, ‖charFun μ z‖ ^ 2) ≤
      ∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on ((integrableOn_norm_charFun_sq_closedBall μ r⁻¹).const_mul _)
      (integrable_exp_mul_norm_charFun_sq μ hσ).integrableOn measurableSet_closedBall
      fun z hz ↦ ?_).trans (setIntegral_le_integral (integrable_exp_mul_norm_charFun_sq μ hσ)
      (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hσz : σ * ‖z‖ ≤ 1 := by
      calc
        σ * ‖z‖ ≤ r ^ (1 + ε) * r ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; exact mul_le_mul_of_nonneg_left hz hσ.le
        _ = r ^ ε := by rw [← Real.rpow_add hr₀]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one hr₀.le hr₁.le hε₀.le
    have h1 := sq_le_sq' (by linarith [mul_nonneg hσ.le (norm_nonneg z)]) hσz
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  have hgauss_eq : ∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2 =
      (2 * Real.pi) ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) * (1 + ε)) *
        ∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ := by
    rw [integral_exp_mul_norm_charFun_sq μ hσ]
    have hσpow : σ ^ (-(d : ℝ)) = r ^ (-(d : ℝ) * (1 + ε)) := by
      dsimp only [σ]; rw [← Real.rpow_mul hr₀.le]; congr 1; ring
    rw [hσpow]
  have hspatial_hi : (∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ) ≤
      (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) + Real.exp (-(1 / 2) * r ^ (-2 * ε)) := by
    have hpt_y : ∀ x : E,
        (∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) ≤
          (μ (Metric.closedBall x r)).toReal + Real.exp (-(1 / 2) * r ^ (-2 * ε)) := fun x ↦ by
      have hind_int : Integrable ((Metric.closedBall x r).indicator (fun _ : E ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
      have hle : (∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ) ≤
          ∫ y : E, ((Metric.closedBall x r).indicator (fun _ : E ↦ (1 : ℝ)) y +
            Real.exp (-(1 / 2) * r ^ (-2 * ε))) ∂μ := by
        refine integral_mono (integrable_spatial_gaussian_right μ x (by positivity))
          (hind_int.add (integrable_const _)) fun y ↦ ?_
        by_cases hy : y ∈ Metric.closedBall x r
        · rw [Set.indicator_of_mem hy]
          have h1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x - y‖))
              (by positivity : 0 ≤ 2 * σ ^ 2))
          linarith [Real.exp_pos (-(1 / 2) * r ^ (-2 * ε))]
        · rw [Set.indicator_of_notMem hy, zero_add]
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
          have hrσ : r / σ = r ^ (-ε) := by
            calc
              r / σ = r ^ (1 : ℝ) * r ^ (-(1 + ε)) := by
                dsimp only [σ]; rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hr₀.le]
              _ = r ^ (-ε) := by rw [← Real.rpow_add hr₀]; congr 1; ring
          have h1 : (r / σ) ^ 2 ≤ (‖x - y‖ / σ) ^ 2 := by gcongr
          rw [hrσ, sq_rpow_eq hr₀.le, show 2 * -ε = -2 * ε by ring] at h1
          have hdiv : (1 / 2) * r ^ (-2 * ε) ≤ ‖x - y‖ ^ 2 / (2 * σ ^ 2) := by
            calc
              (1 / 2) * r ^ (-2 * ε) ≤ (‖x - y‖ / σ) ^ 2 / 2 := by linarith
              _ = ‖x - y‖ ^ 2 / (2 * σ ^ 2) := by ring
          rw [neg_div]; exact Real.exp_le_exp.mpr (by linarith)
      rwa [integral_add hind_int (integrable_const _),
        integral_indicator_const _ measurableSet_closedBall, integral_const, probReal_univ,
        smul_eq_mul, mul_one, one_smul, Measure.real_def] at hle
    have hle : (∫ x : E, ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ) ≤
        ∫ x : E, ((μ (Metric.closedBall x r)).toReal +
          Real.exp (-(1 / 2) * r ^ (-2 * ε))) ∂μ :=
      integral_mono (integrable_spatial_gaussian_prod μ (by positivity)).integral_prod_left
        ((integrable_measure_closedBall_toReal μ r).add (integrable_const _)) hpt_y
    rwa [integral_add (integrable_measure_closedBall_toReal μ r) (integrable_const _),
      integral_const, probReal_univ, one_smul] at hle
  exact hfreq_lo.trans (hgauss_eq.trans_le (by gcongr))

private lemma exists_fourier_bounds_of_lower_bound (d : ℕ) {ε R₀ c₀ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hR₀ : 0 < R₀) (hc₀ : 0 < c₀) :
    ∃ b₁ b₂ r₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < r₀ ∧ r₀ < 1 ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        (∀ R : ℝ, R₀ ≤ R → c₀ ≤ ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2) →
        ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
          b₁ * r ^ ((d : ℝ) * (1 + ε)) *
              (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) ≤
            ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ ∧
          (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) ≤
            b₂ * r ^ ((d : ℝ) * (1 - ε)) *
              (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) := by
  let C₁ : ℝ := (4 * Real.pi) ^ ((d : ℝ) / 2)
  have hC₁ : 0 < C₁ := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_pos_rpow_mul_exp_neg_rpow_le ((d : ℝ) * (1 - ε))
    (B := 1 / 4) (α := 2 * ε) (η := c₀ / C₁) (by norm_num) (by positivity) (div_pos hc₀ hC₁)
  let C₂ : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2)
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_pos_rpow_mul_exp_neg_rpow_le ((d : ℝ) * (1 + ε))
    (B := 1 / 2) (α := 2 * ε) (η := (1 / 2) * Real.exp (-(1 / 2)) * c₀ / C₂)
    (by norm_num) (by positivity) (by positivity)
  let b₁ : ℝ := (1 / 2) * Real.exp (-(1 / 2)) * (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let b₂ : ℝ := 2 * Real.exp (1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let r₀ : ℝ := min (1 / 2) (min R₀⁻¹ (min r₁ r₂))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by norm_num) (lt_min (inv_pos.mpr hR₀) (lt_min hr₁_pos hr₂_pos))
  have hr₀_lt_one : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨b₁, b₂, r₀, by positivity, by positivity, hr₀_pos, hr₀_lt_one,
    fun μ _ hμ_lo {r} hr hr_le ↦ ?_⟩
  have hr_lt_one : r < 1 := hr_le.trans_lt hr₀_lt_one
  have hJ_lo : c₀ ≤ ∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2 :=
    hμ_lo r⁻¹ ((le_inv_comm₀ hR₀ hr).mpr
      (hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))))
  refine ⟨?_, ?_⟩
  · have hr_le_r₂ : r ≤ r₂ :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have htail : C₂ * r ^ (-(d : ℝ) * (1 + ε)) * Real.exp (-(1 / 2) * r ^ (-2 * ε)) ≤
        (1 / 2) * Real.exp (-(1 / 2)) * ∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2 := by
      have h1 := (mul_le_mul_of_nonneg_left (hr₂ hr hr_le_r₂) hC₂.le).trans_eq
        (mul_div_cancel₀ _ hC₂.ne')
      rw [show -((d : ℝ) * (1 + ε)) = -(d : ℝ) * (1 + ε) by ring,
        show -(2 * ε) = -2 * ε by ring, ← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hJ_lo (by positivity))
    have hlo_aux := le_integral_measure_closedBall_aux μ hε₀ hr hr_lt_one
    have hsub : (1 / 2) * Real.exp (-(1 / 2)) *
          (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) ≤
        C₂ * r ^ (-(d : ℝ) * (1 + ε)) * ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ := by
      dsimp only [C₂] at htail ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub
      (by positivity : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 + ε)))
    have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 2) * C₂ = 1 := by
      dsimp only [C₂]
      rw [← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have hrpow : r ^ ((d : ℝ) * (1 + ε)) * r ^ (-(d : ℝ) * (1 + ε)) = 1 := by
      rw [← Real.rpow_add hr, show (d : ℝ) * (1 + ε) + -(d : ℝ) * (1 + ε) = 0 by ring,
        Real.rpow_zero]
    have hrhs : (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 + ε)) *
          (C₂ * r ^ (-(d : ℝ) * (1 + ε)) * ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) =
        ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ := by
      calc
        _ = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * C₂) *
              (r ^ ((d : ℝ) * (1 + ε)) * r ^ (-(d : ℝ) * (1 + ε))) *
              ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ := by ring
        _ = ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ := by rw [hpi, hrpow, one_mul, one_mul]
    rw [hrhs] at hmul
    exact (by dsimp only [b₁]; ring : b₁ * r ^ ((d : ℝ) * (1 + ε)) *
      (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) = _).trans_le hmul
  · have hr_le_r₁ : r ≤ r₁ :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have htail : C₁ * r ^ (-(d : ℝ) * (1 - ε)) * Real.exp (-(1 / 4) * r ^ (-2 * ε)) ≤
        ∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2 := by
      have h1 := (mul_le_mul_of_nonneg_left (hr₁ hr hr_le_r₁) hC₁.le).trans_eq
        (mul_div_cancel₀ _ hC₁.ne')
      rw [show -((d : ℝ) * (1 - ε)) = -(d : ℝ) * (1 - ε) by ring,
        show -(2 * ε) = -2 * ε by ring, ← mul_assoc] at h1
      exact h1.trans hJ_lo
    calc
      (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ)
        ≤ Real.exp (1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 - ε)) *
            ((∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) +
              C₁ * r ^ (-(d : ℝ) * (1 - ε)) * Real.exp (-(1 / 4) * r ^ (-2 * ε))) :=
          integral_measure_closedBall_le_aux μ hε₀ hε₁ hr hr_lt_one
      _ ≤ Real.exp (1 / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) * (1 - ε)) *
            ((∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) +
              ∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) := by gcongr
      _ = b₂ * r ^ ((d : ℝ) * (1 - ε)) *
            (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) := by dsimp only [b₂]; ring

/-- Uniform two-sided comparison between spatial ball-correlation integrals and frequency-ball `L²`
integrals for probability measures concentrated on `Metric.closedBall 0 ρ`: given `d : ℕ`,
`0 < ε < 1`, and `ρ > 0`, there exist constants `b₁, b₂ > 0` and `0 < r₀ < 1` (depending only on
`d`, `ε`, and `ρ`) such that for every Borel probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` with `μ (Metric.closedBall 0 ρ)ᶜ = 0` and every `0 < r ≤ r₀`,
`b₁ * r ^ (d * (1 + ε)) * ∫_{‖z‖ ≤ r⁻¹} ‖charFun μ z‖² ≤ ∫ x, μ(B(x, r)) ∂μ ≤
  b₂ * r ^ (d * (1 - ε)) * ∫_{‖z‖ ≤ r⁻¹} ‖charFun μ z‖²`. -/
theorem exists_measure_closedBall_fourier_bounds (d : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b₁ b₂ r₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < r₀ ∧ r₀ < 1 ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        μ (Metric.closedBall 0 ρ)ᶜ = 0 →
        ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
          b₁ * r ^ ((d : ℝ) * (1 + ε)) *
              (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) ≤
            ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ ∧
          (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) ≤
            b₂ * r ^ ((d : ℝ) * (1 - ε)) *
              (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) := by
  let R₀ : ℝ := (2 * ρ)⁻¹
  have hR₀ : 0 < R₀ := by positivity
  let c₀ : ℝ := (1 / 4) * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)).toReal
  obtain ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, hr₀_lt, hmain⟩ :=
    exists_fourier_bounds_of_lower_bound d hε₀ hε₁ hR₀ (c₀ := c₀)
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (volume_closedBall_toReal_pos hR₀))
  exact ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, hr₀_lt, fun μ _ hμ {r} hr hr_le ↦
    hmain μ (fun _ hR ↦ one_fourth_mul_volume_le_setIntegral_norm_charFun_sq hρ hμ hR) hr hr_le⟩

/-- Uniform two-sided ball-correlation vs Fourier-ball estimate stated in terms of topological
measure support `μ.support ⊆ Metric.closedBall 0 ρ`. -/
theorem exists_measure_closedBall_fourier_bounds_of_support_subset (d : ℕ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b₁ b₂ r₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < r₀ ∧ r₀ < 1 ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        μ.support ⊆ Metric.closedBall 0 ρ →
        ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
          b₁ * r ^ ((d : ℝ) * (1 + ε)) *
              (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) ≤
            ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ ∧
          (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) ≤
            b₂ * r ^ ((d : ℝ) * (1 - ε)) *
              (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) := by
  obtain ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, hr₀_lt, hmain⟩ :=
    exists_measure_closedBall_fourier_bounds d hε₀ hε₁ hρ
  exact ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, hr₀_lt, fun μ _ hsupp {r} hr hr_le ↦
    hmain μ (measure_mono_null (Set.compl_subset_compl.mpr hsupp) μ.measure_compl_support)
      hr hr_le⟩

/-- Single-measure two-sided ball-correlation vs Fourier-ball estimate without bounded-support
assumptions: for any Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)` and `0 < ε < 1`,
there exist `b₁, b₂ > 0` and `0 < r₀ < 1` (depending on `μ` and `ε`) such that the two-sided
inequality holds for all `0 < r ≤ r₀`. -/
theorem exists_measure_closedBall_fourier_bounds_of_isProbabilityMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ b₁ b₂ r₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < r₀ ∧ r₀ < 1 ∧
      ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
        b₁ * r ^ ((d : ℝ) * (1 + ε)) *
            (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) ≤
          ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ ∧
        (∫ x, (μ (Metric.closedBall x r)).toReal ∂μ) ≤
          b₂ * r ^ ((d : ℝ) * (1 - ε)) *
            (∫ z in Metric.closedBall 0 r⁻¹, ‖charFun μ z‖ ^ 2) := by
  obtain ⟨R₀, c₀, hR₀, hc₀, hlo⟩ := exists_pos_forall_le_setIntegral_norm_charFun_sq μ
  obtain ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, hr₀_lt, hmain⟩ :=
    exists_fourier_bounds_of_lower_bound d hε₀ hε₁ hR₀ hc₀
  exact ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, hr₀_lt, fun {r} hr hr_le ↦ hmain μ hlo hr hr_le⟩

end BallCorrelationFourierBounds

/-! ### 4. Exact Riesz-Fourier Identity for `0 < s < d` -/

section RieszFourierIdentity

private lemma lintegral_Ioi_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) ↦ by positivity),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]

private lemma lintegral_Ioi_rpow_mul_exp_neg_div {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(a + 1)) * Real.exp (-(r / t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) ↦ by positivity),
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr]

private lemma lintegral_Ioi_rpow_eq_top (q : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ q) = ⊤ := by
  by_contra hne
  have hfin : HasFiniteIntegral (fun t : ℝ ↦ t ^ q) (volume.restrict (Ioi 0)) := by
    refine (lintegral_congr_ae ?_).trans_lt (lt_top_iff_ne_top.mpr hne)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact Real.eNorm_eq_ofReal (Real.rpow_nonneg ht.le q)
  exact not_integrableOn_Ioi_rpow q
    ⟨(by fun_prop : Measurable fun t : ℝ ↦ t ^ q).aestronglyMeasurable, hfin⟩

private lemma lintegral_gaussian_at_time_t {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2) =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
        ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.exp (-dist p.1 p.2 ^ 2 / (4 * t))) ∂(μ.prod μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : ℝ := Real.sqrt (2 * t)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hlhs : ∫⁻ z : E, ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2) =
      ENNReal.ofReal (∫ z : E, Real.exp (-(σ ^ 2 / 2) * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2) := by
    simp_rw [show -t = -(σ ^ 2 / 2) by rw [hσ_sq]; ring]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_norm_charFun_sq μ hσ)
      (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).symm
  have hp_int : Integrable (fun p : E × E ↦ Real.exp (-dist p.1 p.2 ^ 2 / (4 * t))) (μ.prod μ) := by
    simp_rw [dist_eq_norm]; exact integrable_spatial_gaussian_prod μ (by positivity)
  have hrhs_int : ∫⁻ p : E × E, ENNReal.ofReal (Real.exp (-dist p.1 p.2 ^ 2 / (4 * t)))
        ∂(μ.prod μ) =
      ENNReal.ofReal (∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ ^ 2)) ∂(μ.prod μ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; rw [dist_eq_norm, hσ_sq]; ring_nf
  have hconst : (2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ (-(d : ℝ)) =
      Real.pi ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
    rw [show σ = (2 * t) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow (2 * t),
      ← Real.rpow_mul (by positivity), show ((1 : ℝ) / 2) * -(d : ℝ) = -((d : ℝ) / 2) by ring,
      Real.mul_rpow zero_le_two Real.pi_nonneg, Real.mul_rpow zero_le_two ht.le]
    have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-((d : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    calc
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2)) *
          ((2 : ℝ) ^ (-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2)))
        = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-((d : ℝ) / 2))) *
            (Real.pi ^ ((d : ℝ) / 2) * t ^ (-((d : ℝ) / 2))) := by ring
      _ = Real.pi ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
          rw [h2, one_mul, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
  rw [hlhs, hrhs_int, integral_exp_mul_norm_charFun_sq_prod μ hσ, hconst,
    ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_Ioi_spatial_riesz_kernel {d : ℕ} {s : ℝ} (hs₀ : 0 < s)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * t))) =
      ENNReal.ofReal (2 ^ s * Real.Gamma (s / 2)) * edist p.1 p.2 ^ (-s) := by
  have hgam_pos : 0 < (2 : ℝ) ^ s * Real.Gamma (s / 2) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (half_pos hs₀))
  by_cases hp : p.1 = p.2
  · rw [hp, dist_self, edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs₀),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hgam_pos).ne']
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-0 ^ 2 / (4 * t))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-s / 2 - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    rw [hcongr, lintegral_Ioi_rpow_eq_top]
  · have hdist : 0 < dist p.1 p.2 := dist_pos.mpr hp
    let r : ℝ := dist p.1 p.2 ^ 2 / 4
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * t))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(s / 2 + 1)) * Real.exp (-(r / t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      congr 2
      · congr 1; ring
      · congr 1; dsimp only [r]; ring
    rw [hcongr, lintegral_Ioi_rpow_mul_exp_neg_div (half_pos hs₀) (by positivity), edist_dist,
      ENNReal.ofReal_rpow_of_pos hdist, ← ENNReal.ofReal_mul hgam_pos.le]
    congr 1
    rw [show 1 / r = (2 / dist p.1 p.2) ^ 2 by dsimp only [r]; field_simp [hdist.ne']; ring,
      rpow_sq_half (by positivity), Real.div_rpow zero_le_two hdist.le, div_eq_mul_inv,
      ← Real.rpow_neg hdist.le]
    ring

/-- Exact closed-form Riesz-Fourier energy identity: for `0 < s < d` and any finite Borel measure
`μ` on `EuclideanSpace ℝ (Fin d)`,
`∫⁻ z, ‖z‖ ^ (s - d) * ‖charFun μ z‖ ^ 2 =
  (2 ^ s * π ^ (d / 2) * Γ(s / 2) / Γ((d - s) / 2)) * ∫⁻ (x, y), edist x y ^ (-s) ∂(μ.prod μ)`
as an equality in `ℝ≥0∞` (holding both when the energy is finite and when both sides equal `⊤`). -/
theorem lintegral_rpow_norm_charFun_sq {d : ℕ} {s : ℝ} (hs₀ : 0 < s) (hsd : s < (d : ℝ))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2) =
      ENNReal.ofReal
          (2 ^ s * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (s / 2) /
            Real.Gamma (((d : ℝ) - s) / 2)) *
        ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := ((d : ℝ) - s) / 2
  have ha : 0 < a := div_pos (sub_pos.mpr hsd) zero_lt_two
  have hgam_a : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hd_pos : 0 < d := Nat.cast_pos.mp (hs₀.trans hsd)
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hd_pos)
  have hcont_char : Continuous (charFun μ) := continuous_charFun
  have hlhs_tonelli :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, ENNReal.ofReal (t ^ (a - 1)) *
          ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2)) =
        ENNReal.ofReal (Real.Gamma a) *
          ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2) := by
    rw [lintegral_lintegral_swap (by fun_prop : Measurable _).aemeasurable]
    have hae_ne : ∀ᵐ z : E ∂volume, z ≠ 0 := by
      rw [ae_iff, show ({x : E | ¬ x ≠ 0} : Set E) = Metric.closedBall (0 : E) 0 by ext; simp,
        InnerProductSpace.volume_closedBall, ENNReal.ofReal_zero, finrank_euclideanSpace_fin,
        zero_pow hd_pos.ne', zero_mul]
    have hcongr : (∫⁻ z : E, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1)) *
          ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2)) =
        ∫⁻ z : E, ENNReal.ofReal (Real.Gamma a) *
          ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_ne] with z hz
      have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hinner : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1)) *
            ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2)) =
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(‖z‖ ^ 2 * t)))) *
            ENNReal.ofReal (‖charFun μ z‖ ^ 2) := by
        rw [← lintegral_mul_const _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [neg_mul, mul_comm t, mul_assoc]
      rw [hinner, lintegral_Ioi_rpow_mul_exp_neg_mul ha (sq_pos_of_pos hznorm),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hgam_a.le]
      congr 1
      have hpow : (1 / ‖z‖ ^ 2) ^ a = ‖z‖ ^ (s - (d : ℝ)) := by
        rw [one_div, Real.inv_rpow (sq_nonneg ‖z‖), rpow_sq_half hznorm.le,
          ← Real.rpow_neg hznorm.le]
        congr 1; ring
      rw [hpow]; ring
    rw [hcongr, lintegral_const_mul _ (by fun_prop)]
  have hrhs_tonelli :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, ENNReal.ofReal (t ^ (a - 1)) *
          ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2)) =
        ENNReal.ofReal (2 ^ s * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (s / 2)) *
          ∫⁻ p : E × E, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
    have hstep1 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, ENNReal.ofReal (t ^ (a - 1)) *
          ENNReal.ofReal (Real.exp (-t * ‖z‖ ^ 2) * ‖charFun μ z‖ ^ 2)) =
        ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2)) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p : E × E,
            ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * t)))
            ∂(μ.prod μ) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussian_at_time_t μ ht, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
      have ht_pow : t ^ (a - 1) * (Real.pi ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) =
          Real.pi ^ ((d : ℝ) / 2) * t ^ (-s / 2 - 1) := by
        rw [mul_left_comm, ← Real.rpow_add ht]; congr 2; dsimp only [a]; ring
      rw [ht_pow, ENNReal.ofReal_mul (by positivity), mul_assoc,
        ← lintegral_const_mul _ (by fun_prop)]
      congr 1
      exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)).symm
    rw [hstep1, lintegral_lintegral_swap (by fun_prop : Measurable _).aemeasurable]
    have hinner2 : (∫⁻ p : E × E, (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (-s / 2 - 1) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * t))))
          ∂(μ.prod μ)) =
        ENNReal.ofReal (2 ^ s * Real.Gamma (s / 2)) *
          ∫⁻ p : E × E, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
      rw [lintegral_congr fun p ↦ lintegral_Ioi_spatial_riesz_kernel hs₀ p]
      exact lintegral_const_mul _ (by fun_prop)
    rw [hinner2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have heq := hlhs_tonelli.symm.trans hrhs_tonelli
  calc
    (∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2))
      = (ENNReal.ofReal (Real.Gamma a))⁻¹ *
          (ENNReal.ofReal (Real.Gamma a) *
            ∫⁻ z : E, ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hgam_a).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ = ((ENNReal.ofReal (Real.Gamma a))⁻¹ *
          ENNReal.ofReal (2 ^ s * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (s / 2))) *
          ∫⁻ p : E × E, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by rw [heq, ← mul_assoc]
    _ = _ := by
        congr 1
        rw [← ENNReal.ofReal_inv_of_pos hgam_a,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hgam_a.le), inv_mul_eq_div]

/-- Exact Riesz-Fourier identity with positive constant depending only on `d` and `s`: for every
`d : ℕ` and `0 < s < d`, there exists `c > 0` such that for every finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin d)`,
`∫⁻ z, ‖z‖ ^ (s - d) * ‖charFun μ z‖ ^ 2 = c * ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ)`. -/
theorem lintegral_rpow_norm_charFun_sq_eq {d : ℕ} {s : ℝ} (hs₀ : 0 < s) (hsd : s < (d : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
      ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2) =
        ENNReal.ofReal c *
          ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
  have h1 : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs₀)
  have h2 : 0 < Real.Gamma (((d : ℝ) - s) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (sub_pos.mpr hsd) zero_lt_two)
  exact ⟨2 ^ s * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (s / 2) / Real.Gamma (((d : ℝ) - s) / 2),
    by positivity, fun μ _ ↦ lintegral_rpow_norm_charFun_sq hs₀ hsd μ⟩

/-- Finiteness equivalence between the `s`-Riesz Fourier integral and the `s`-Riesz mutual energy
for `0 < s < d` and any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_rpow_norm_charFun_sq_lt_top_iff {d : ℕ} {s : ℝ} (hs₀ : 0 < s)
    (hsd : s < (d : ℝ)) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    (∫⁻ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) < ⊤ ↔
      (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        edist p.1 p.2 ^ (-s) ∂(μ.prod μ)) < ⊤ := by
  obtain ⟨c, hc, heq⟩ := lintegral_rpow_norm_charFun_sq_eq hs₀ hsd
  rw [heq μ]
  refine ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦ ?_,
    fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at h
  exact lt_irrefl _ h

end RieszFourierIdentity

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: for the point mass `Measure.dirac 0` and any
`R ≥ 0`, `charFun (Measure.dirac 0) = 1` and the frequency-ball `L²` integral equals `2 * R`. -/
theorem setIntegral_norm_charFun_dirac_zero_sq_fin_one {R : ℝ} (hR : 0 ≤ R) :
    ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
      ‖charFun (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) z‖ ^ 2 = 2 * R := by
  simp_rw [show ∀ z : EuclideanSpace ℝ (Fin 1),
    ‖charFun (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) z‖ ^ 2 = 1 from fun _ ↦ by simp]
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one,
    EuclideanSpace.volume_closedBall (Fin 1) 0 R, Fintype.card_fin, pow_one, pow_one, Nat.cast_one]
  have hgam : √Real.pi / Real.Gamma (1 / 2 + 1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hgam, ← ENNReal.ofReal_mul hR, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- For `Measure.dirac 0` on `EuclideanSpace ℝ (Fin 1)` and `0 < s < 1`, the Riesz-Fourier
integral diverges to `⊤`, matching the infinite `s`-energy of an atom. -/
theorem lintegral_rpow_norm_charFun_dirac_zero_sq_eq_top {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 1),
      ENNReal.ofReal
        (‖z‖ ^ (s - 1) *
          ‖charFun (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) z‖ ^ 2) = ⊤ := by
  obtain ⟨c, hc, heq⟩ := lintegral_rpow_norm_charFun_sq_eq (d := 1) hs₀ (by simpa using hs₁)
  have h := heq (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
  rw [Nat.cast_one] at h
  rw [h, Measure.dirac_prod_dirac,
    lintegral_dirac' _ (by fun_prop : Measurable fun p :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ edist p.1 p.2 ^ (-s)),
    edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs₀),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

private noncomputable def gaussDensityFinOne (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (√(2 * Real.pi) * t)⁻¹ * Real.exp (-(1 / (2 * t ^ 2)) * ‖x‖ ^ 2)

private lemma measurable_gaussDensityFinOne (t : ℝ) : Measurable (gaussDensityFinOne t) := by
  unfold gaussDensityFinOne; fun_prop

private lemma integral_gaussDensityFinOne {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin 1), gaussDensityFinOne t x = 1 := by
  dsimp only [gaussDensityFinOne]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin, Nat.cast_one, ← Real.sqrt_eq_rpow,
    show Real.pi / (1 / (2 * t ^ 2)) = (2 * Real.pi) * t ^ 2 by field_simp [ht.ne'],
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (t ^ 2), Real.sqrt_sq ht.le]
  exact inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) ht).ne'

private lemma integrable_gaussDensityFinOne {t : ℝ} (ht : 0 < t) :
    Integrable (gaussDensityFinOne t) volume :=
  (integrable_rexp_neg_mul_sq_norm_euclideanSpace (d := 1)
    (b := 1 / (2 * t ^ 2)) (by positivity)).const_mul _

private noncomputable def gaussProbFinOne (t : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (gaussDensityFinOne t x))

private lemma isProbabilityMeasure_gaussProbFinOne {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (gaussProbFinOne t) :=
  ⟨by rw [gaussProbFinOne, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussDensityFinOne ht)
          (.of_forall fun _ ↦ by dsimp only [gaussDensityFinOne]; positivity),
        integral_gaussDensityFinOne ht, ENNReal.ofReal_one]⟩

private lemma norm_charFun_gaussProbFinOne_sq {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ‖charFun (gaussProbFinOne t) z‖ ^ 2 = Real.exp (-t ^ 2 * ‖z‖ ^ 2) := by
  have hchar : charFun (gaussProbFinOne t) z =
      ((Real.exp (-(t ^ 2 / 2) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (gaussDensityFinOne t x)) volume :=
      ((measurable_gaussDensityFinOne t).ennreal_ofReal).aemeasurable
    rw [charFun_apply, gaussProbFinOne, integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul : (∫ x : EuclideanSpace ℝ (Fin 1),
          (ENNReal.ofReal (gaussDensityFinOne t x)).toReal •
            Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)) =
        (((√(2 * Real.pi) * t)⁻¹ : ℝ) : ℂ) *
          ∫ x : EuclideanSpace ℝ (Fin 1),
            Complex.exp (-(((t⁻¹) ^ 2 / 2 : ℝ) : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪z, x⟫) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hnn : 0 ≤ gaussDensityFinOne t x := by dsimp only [gaussDensityFinOne]; positivity
      dsimp only
      rw [ENNReal.toReal_ofReal hnn, Complex.real_smul]
      dsimp only [gaussDensityFinOne]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, real_inner_comm z x]
      congr 2; push_cast; field_simp [ht.ne']
    rw [hsmul, inner_gaussian_cexp_integral (inv_pos.mpr ht) z, Nat.cast_one, ← Real.sqrt_eq_rpow,
      Real.rpow_neg_one, inv_inv, ← Complex.ofReal_mul]
    congr 1
    field_simp [ht.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  rw [hchar, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.rpow_natCast,
    ← Real.exp_mul]
  congr 1; push_cast; ring

private lemma integral_norm_charFun_gaussProbFinOne_sq {t : ℝ} (ht : 0 < t) :
    (∫ z : EuclideanSpace ℝ (Fin 1), ‖charFun (gaussProbFinOne t) z‖ ^ 2) = √Real.pi / t := by
  simp_rw [norm_charFun_gaussProbFinOne_sq ht]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (sq_pos_of_pos ht),
    finrank_euclideanSpace_fin, Nat.cast_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq ht.le]

/-- Smooth `L²`-density witness on `EuclideanSpace ℝ (Fin 1)`: there exists a probability density
`f : EuclideanSpace ℝ (Fin 1) → ℝ` with `f ∈ L¹ ∩ L²` whose induced probability measure `ν` has
globally integrable squared Fourier transform `∫ z, ‖charFun ν z‖ ^ 2 = √π`, uniformly bounded
Fourier-ball integrals `∫ z in Metric.closedBall 0 R, ‖charFun ν z‖ ^ 2 ≤ √π` for all `R : ℝ`
(contrasting with the unbounded linear growth `2 * R` of `Measure.dirac 0`), and finite `s`-Riesz
Fourier energy for every `0 < s < 1`. -/
theorem exists_isProbabilityMeasure_withDensity_bounded_charFun_sq_fin_one :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ x, 0 ≤ f x) ∧
      Integrable f volume ∧
      Integrable (fun x ↦ (f x) ^ 2) volume ∧
      IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
      (∫ z : EuclideanSpace ℝ (Fin 1),
        ‖charFun (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) z‖ ^ 2) = √Real.pi ∧
      ∀ R : ℝ,
        (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          ‖charFun (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) z‖ ^ 2) ≤ √Real.pi := by
  let f := gaussDensityFinOne 1
  have hf_sq_int : Integrable (fun x ↦ (f x) ^ 2) volume := by
    refine ((integrable_rexp_neg_mul_sq_norm_euclideanSpace (d := 1) (b := 1) one_pos).const_mul
      (((√(2 * Real.pi))⁻¹) ^ 2)).congr (.of_forall fun x ↦ ?_)
    dsimp only [f, gaussDensityFinOne]
    rw [mul_one, mul_pow, ← Real.rpow_natCast (Real.exp _) 2, ← Real.exp_mul]
    congr 2; push_cast; ring
  have hglob_int : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      ‖charFun (gaussProbFinOne 1) z‖ ^ 2) volume := by
    simp_rw [norm_charFun_gaussProbFinOne_sq one_pos]
    exact integrable_rexp_neg_mul_sq_norm_euclideanSpace (sq_pos_of_pos one_pos)
  have hglob_eq : (∫ z : EuclideanSpace ℝ (Fin 1), ‖charFun (gaussProbFinOne 1) z‖ ^ 2) =
      √Real.pi := by simpa using integral_norm_charFun_gaussProbFinOne_sq one_pos
  refine ⟨f, fun _ ↦ by dsimp only [f, gaussDensityFinOne]; positivity,
    integrable_gaussDensityFinOne one_pos, hf_sq_int, isProbabilityMeasure_gaussProbFinOne one_pos,
    hglob_eq, fun R ↦ ?_⟩
  exact (setIntegral_le_integral hglob_int (.of_forall fun _ ↦ sq_nonneg _)).trans_eq hglob_eq

/-- Hypothesis sharpness of uniform bounded support in
`one_fourth_mul_volume_le_setIntegral_norm_charFun_sq`: without restricting probability measures to
a common ball `Metric.closedBall 0 ρ`, there are no constants `R₀ > 0` and `c₀ > 0` such that
`c₀ ≤ ∫ z in Metric.closedBall 0 R₀, ‖charFun μ z‖ ^ 2` holds simultaneously for all probability
measures `μ` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_exists_uniform_lower_bound_setIntegral_norm_charFun_sq_fin_one :
    ¬ ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ],
        c₀ ≤ ∫ z in Metric.closedBall 0 R₀, ‖charFun μ z‖ ^ 2 := by
  rintro ⟨R₀, _, c₀, hc₀, hunif⟩
  let t : ℝ := 2 * √Real.pi / c₀
  have ht : 0 < t := div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos)) hc₀
  let _ : IsProbabilityMeasure (gaussProbFinOne t) := isProbabilityMeasure_gaussProbFinOne ht
  have hlo := hunif (gaussProbFinOne t)
  have hglob_int : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      ‖charFun (gaussProbFinOne t) z‖ ^ 2) volume := by
    simp_rw [norm_charFun_gaussProbFinOne_sq ht]
    exact integrable_rexp_neg_mul_sq_norm_euclideanSpace (sq_pos_of_pos ht)
  have hhi : (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R₀,
      ‖charFun (gaussProbFinOne t) z‖ ^ 2) ≤ c₀ / 2 :=
    (setIntegral_le_integral hglob_int (.of_forall fun _ ↦ sq_nonneg _)).trans_eq <|
      (integral_norm_charFun_gaussProbFinOne_sq ht).trans <| by
        dsimp only [t]; field_simp [hc₀.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linarith

end Witnesses


end Papers.arxiv_2505_21217
