module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2503_05334.SobolevFeature
public import Papers.arxiv_2503_05334.ThetaKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Density, Exponential Weights, Fourier Decay, and Sobolev Embedding

This module instantiates the weighted unanchored Sobolev space framework of
`Papers.«arxiv-2503.05334».SobolevSpace` and `Papers.«arxiv-2503.05334».SobolevFeature` for the
standard normal density $\phi(x) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$ and exponential weight
functions $\psi_j(t) = c_j e^{-\alpha_j |t|}$.

## Main declarations

- `Papers.«arxiv-2503.05334».stdGaussianDensity`,
  `Papers.«arxiv-2503.05334».isProbDensity_stdGaussianDensity`,
  `Papers.«arxiv-2503.05334».densityMeasure_stdGaussianDensity`,
  `Papers.«arxiv-2503.05334».prodDensityMeasure_stdGaussianDensity`,
  `Papers.«arxiv-2503.05334».expWeight`,
  `Papers.«arxiv-2503.05334».isPositiveWeight_expWeight`: standard normal density, identification
  of its induced measures with `gaussianReal 0 1`, and exponential weights.
- `Papers.«arxiv-2503.05334».one_sub_cdf_stdGaussian_le`,
  `Papers.«arxiv-2503.05334».cdf_stdGaussian_le`,
  `Papers.«arxiv-2503.05334».abs_cdf_sub_indicator_stdGaussian_le`,
  `Papers.«arxiv-2503.05334».integrable_exp_neg_mul_sq_add_mul_abs`,
  `Papers.«arxiv-2503.05334».strongerCondition_stdGaussian_exp`: Gaussian tail bounds,
  integrability of $e^{-a t^2 + b|t|}$, and verification of `StrongerCondition`.
- `Papers.«arxiv-2503.05334».gaussianExpFourierConst`,
  `Papers.«arxiv-2503.05334».thetaFourierCoeff_stdGaussian_exp_le`: explicit Fourier decay bound
  for `thetaFourierCoeff stdGaussianDensity (expWeight c α)` (Kuo--Sloan--Wasilkowski--Waterhouse
  2010, Example 5).
- `Papers.«arxiv-2503.05334».integrable_exp_mul_abs_gaussianReal`,
  `Papers.«arxiv-2503.05334».exists_weightedSobolevSpace_of_exp_bound`,
  `Papers.«arxiv-2503.05334».exists_weightedSobolevSpace_of_bounded_mixedDeriv`: automatic
  membership in `WeightedSobolevSpace` for mixed-$C^1$ functions whose mixed partial derivatives
  grow at most exponentially at rate $b_j < \alpha_j$ (or are bounded).

## References

- Z. Ye, J. Dick, X. Wang, *A median QMC method for unbounded integrands over `ℝ^s` in weighted
  unanchored Sobolev spaces*, arXiv:2503.05334.
- F. Y. Kuo, I. H. Sloan, G. W. Wasilkowski, B. J. Waterhouse, *Randomly shifted lattice rules with
  the optimal rate of convergence for unbounded integrands*, J. Complexity 26 (2010).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Standard Gaussian Density and Exponential Weights -/

/-- The univariate standard normal probability density function
`φ(x) = (√(2π))⁻¹ exp(-x^2 / 2)`. -/
@[nolint defsWithUnderscore]
def stdGaussianDensity : ℝ → ℝ := gaussianPDFReal 0 1

/-- Definitional equation for `stdGaussianDensity`. -/
lemma stdGaussianDensity_def : stdGaussianDensity = gaussianPDFReal 0 1 := by rfl

/-- `stdGaussianDensity` is a valid univariate probability density. -/
instance isProbDensity_stdGaussianDensity : IsProbDensity stdGaussianDensity where
  nonneg := gaussianPDFReal_nonneg 0 1
  measurable := measurable_gaussianPDFReal 0 1
  integral_eq_one := integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The measure on `ℝ` with density `stdGaussianDensity` equals `gaussianReal 0 1`. -/
lemma densityMeasure_stdGaussianDensity :
    densityMeasure stdGaussianDensity = gaussianReal 0 1 := by
  rw [densityMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  rfl

/-- The `s`-fold product measure induced by `stdGaussianDensity` equals the `s`-fold product of
`gaussianReal 0 1`. -/
lemma prodDensityMeasure_stdGaussianDensity (s : ℕ) :
    prodDensityMeasure s stdGaussianDensity = Measure.pi fun _ : Fin s ↦ gaussianReal 0 1 := by
  rw [prodDensityMeasure_def, densityMeasure_stdGaussianDensity]

/-- Exponential coordinate weight function `ψ(t) = c * exp(-α * |t|)`. -/
@[nolint defsWithUnderscore]
def expWeight (c α : ℝ) (t : ℝ) : ℝ := c * Real.exp (-α * |t|)

/-- Definitional equation for `expWeight`. -/
lemma expWeight_def (c α t : ℝ) : expWeight c α t = c * Real.exp (-α * |t|) := by rfl

/-- Pointwise evaluation of `expWeight`. -/
@[simp]
lemma expWeight_apply (c α t : ℝ) : expWeight c α t = c * Real.exp (-α * |t|) := by rfl

/-- `expWeight c α t` is strictly positive whenever `0 < c`. -/
lemma expWeight_pos {c : ℝ} (hc : 0 < c) (α t : ℝ) : 0 < expWeight c α t :=
  mul_pos hc (Real.exp_pos _)

/-- `expWeight c α` is continuous on `ℝ`. -/
lemma continuous_expWeight (c α : ℝ) : Continuous (expWeight c α) := by
  unfold expWeight
  fun_prop

/-- `expWeight c α` is measurable on `ℝ`. -/
lemma measurable_expWeight (c α : ℝ) : Measurable (expWeight c α) :=
  (continuous_expWeight c α).measurable

/-- Exponential coordinate weights satisfy `IsPositiveWeight` whenever `0 < c j` for all `j`. -/
lemma isPositiveWeight_expWeight {s : ℕ} {c α : Fin s → ℝ} (hc : ∀ j, 0 < c j) :
    IsPositiveWeight (fun j t ↦ expWeight (c j) (α j) t) where
  pos j t := expWeight_pos (hc j) (α j) t
  measurable j := measurable_expWeight (c j) (α j)

/-! ### Part 2: Gaussian Tail Bounds and `StrongerCondition` -/

/-- Upper tail bound for the standard Gaussian CDF: for `0 ≤ t`,
`1 - Φ(t) ≤ (1 / 2) * exp(-t^2 / 2)`. -/
theorem one_sub_cdf_stdGaussian_le {t : ℝ} (ht : 0 ≤ t) :
    1 - cdf (gaussianReal 0 1) t ≤ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by
  have h_eq : 1 - cdf (gaussianReal 0 1) t = ∫ s in Ioi t, gaussianPDFReal 0 1 s := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero t]
    simp [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have h_half : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 0]
    simp
  have h_shift : ∫ s in Ioi t, gaussianPDFReal 0 1 s =
      ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + t) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ t]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · have hut : t < u + t := lt_add_of_pos_left t hu
      simp [hu, hut]
    · have hut : ¬ t < u + t := fun h ↦ hu (by linarith)
      simp [hu, hut]
  have h_mono : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + t) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * gaussianPDFReal 0 1 u := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u hu ↦ ?_
    · exact ((integrable_gaussianPDFReal 0 1).comp_add_right t).integrableOn
    · exact ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
    · have hu_pos : 0 < u := mem_Ioi.mp hu
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have htu : 0 ≤ t * u := mul_nonneg ht hu_pos.le
      linarith [show -(u + t) ^ 2 / 2 = -t ^ 2 / 2 + (-u ^ 2 / 2) - t * u by ring]
  rw [h_eq, h_shift]
  refine h_mono.trans_eq ?_
  rw [integral_const_mul, h_half, mul_comm]

/-- Lower tail bound for the standard Gaussian CDF: for `t ≤ 0`,
`Φ(t) ≤ (1 / 2) * exp(-t^2 / 2)`. -/
theorem cdf_stdGaussian_le {t : ℝ} (ht : t ≤ 0) :
    cdf (gaussianReal 0 1) t ≤ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by
  have hneg : cdf (gaussianReal 0 1) t = 1 - cdf (gaussianReal 0 1) (-t) := by
    have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-t)
    simpa [neg_neg] using h
  rw [hneg]
  simpa [neg_sq] using one_sub_cdf_stdGaussian_le (neg_nonneg.mpr ht)

/-- Pointwise Gaussian-tail bound on the 1D kernel feature `|Φ(t) - 1_{y ≤ t}|`:
`|Φ(t) - 1_{y ≤ t}| ≤ exp(y^2 / 2) * exp(-t^2 / 2)` for all `y, t : ℝ`. -/
theorem abs_cdf_sub_indicator_stdGaussian_le (y t : ℝ) :
    |cdf (gaussianReal 0 1) t - if y ≤ t then 1 else 0| ≤
      Real.exp (y ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
  have hexp_ge : ∀ {a b : ℝ}, a ^ 2 ≤ b ^ 2 → 1 ≤ Real.exp (b ^ 2 / 2) * Real.exp (-a ^ 2 / 2) :=
    fun hab ↦ by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
  by_cases hyt : y ≤ t
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyt h), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) t))]
    rcases le_or_gt 0 t with ht | ht
    · calc
        1 - cdf (gaussianReal 0 1) t ≤ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) :=
          one_sub_cdf_stdGaussian_le ht
        _ ≤ 1 * Real.exp (-t ^ 2 / 2) := by gcongr; norm_num
        _ ≤ Real.exp (y ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
          gcongr
          exact Real.one_le_exp (by positivity)
    · have hsq : t ^ 2 ≤ y ^ 2 := by nlinarith
      calc
        1 - cdf (gaussianReal 0 1) t ≤ 1 := by
          linarith [cdf_nonneg (gaussianReal 0 1) t]
        _ ≤ Real.exp (y ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := hexp_ge hsq
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyt), sub_zero,
      abs_of_nonneg (cdf_nonneg (gaussianReal 0 1) t)]
    rcases le_or_gt t 0 with ht | ht
    · calc
        cdf (gaussianReal 0 1) t ≤ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) := cdf_stdGaussian_le ht
        _ ≤ 1 * Real.exp (-t ^ 2 / 2) := by gcongr; norm_num
        _ ≤ Real.exp (y ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
          gcongr
          exact Real.one_le_exp (by positivity)
    · have hty : t < y := lt_of_not_ge hyt
      have hsq : t ^ 2 ≤ y ^ 2 := by nlinarith
      calc
        cdf (gaussianReal 0 1) t ≤ 1 := cdf_le_one (gaussianReal 0 1) t
        _ ≤ Real.exp (y ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := hexp_ge hsq

/-- Integrability of `t ↦ exp(-a * t^2 + b * |t|)` on `ℝ` for every `a > 0` and `b : ℝ`. -/
theorem integrable_exp_neg_mul_sq_add_mul_abs {a b : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * t ^ 2 + b * |t|)) volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-a * t ^ 2 + b * |t|)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2))
      volume :=
    (integrable_exp_neg_mul_sq (half_pos ha)).const_mul _
  refine hdom.mono' hm (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (a * |t| - b) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
  have hquad : (a * |t| - b) ^ 2 / (2 * a) =
      (b ^ 2 / (2 * a) - (a / 2) * t ^ 2) - (-a * t ^ 2 + b * |t|) := by
    have ha_ne : a ≠ 0 := ha.ne'
    have htabs : |t| ^ 2 = t ^ 2 := sq_abs t
    field_simp [ha_ne]
    nlinarith [htabs]
  linarith

/-- Every exponential weight `expWeight (c j) (α j)` with `c j ≠ 0` satisfies the
Gilbert--Kuo--Sloan stronger condition with respect to `stdGaussianDensity`. -/
theorem strongerCondition_stdGaussian_exp {s : ℕ} {c α : Fin s → ℝ} (hc : ∀ j, c j ≠ 0) :
    StrongerCondition stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) where
  integrableOn_Iic j d := by
    have hcont : Continuous (fun y : ℝ ↦
        cdf (densityMeasure stdGaussianDensity) y / (expWeight (c j) (α j) y) ^ 2) := by
      refine (continuous_cdf_densityMeasure stdGaussianDensity).div
        ((continuous_expWeight (c j) (α j)).pow 2) fun y ↦ ?_
      exact pow_ne_zero 2 (mul_ne_zero (hc j) (Real.exp_ne_zero _))
    have hdom : Integrable (fun y : ℝ ↦
        ((c j) ^ 2)⁻¹ * Real.exp (max d 0 ^ 2 / 2) *
          Real.exp (-(1 / 2 : ℝ) * y ^ 2 + (2 * α j) * |y|)) volume :=
      (integrable_exp_neg_mul_sq_add_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hdom.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun y hy ↦ ?_)
    have hy_le : y ≤ d := mem_Iic.mp hy
    have hψ_pos : 0 < (expWeight (c j) (α j) y) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (hc j) (Real.exp_ne_zero _))
    rw [densityMeasure_stdGaussianDensity,
      Real.norm_of_nonneg (div_nonneg (cdf_nonneg _ _) hψ_pos.le)]
    have hcdf_bd : cdf (gaussianReal 0 1) y ≤ Real.exp (max d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2) :=
      by
        rcases le_or_gt y 0 with hy0 | hy0
        · calc
            cdf (gaussianReal 0 1) y ≤ (1 / 2 : ℝ) * Real.exp (-y ^ 2 / 2) :=
              cdf_stdGaussian_le hy0
            _ ≤ 1 * Real.exp (-y ^ 2 / 2) := by gcongr; norm_num
            _ ≤ Real.exp (max d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
              gcongr
              exact Real.one_le_exp (by positivity)
        · have hym : y ≤ max d 0 := hy_le.trans (le_max_left d 0)
          have hsq : y ^ 2 ≤ max d 0 ^ 2 := by nlinarith
          calc
            cdf (gaussianReal 0 1) y ≤ 1 := cdf_le_one (gaussianReal 0 1) y
            _ ≤ Real.exp (max d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
              rw [← Real.exp_add, Real.one_le_exp_iff]
              linarith
    have hinv : ((expWeight (c j) (α j) y) ^ 2)⁻¹ = ((c j) ^ 2)⁻¹ * Real.exp (2 * α j * |y|) := by
      simp only [expWeight_apply, mul_pow, mul_inv]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2
      push_cast
      ring
    have hexp_e : Real.exp (-y ^ 2 / 2) * Real.exp (2 * α j * |y|) =
        Real.exp (-(1 / 2 : ℝ) * y ^ 2 + (2 * α j) * |y|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_eq_mul_inv, hinv]
    calc
      cdf (gaussianReal 0 1) y * (((c j) ^ 2)⁻¹ * Real.exp (2 * α j * |y|))
          ≤ (Real.exp (max d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) *
              (((c j) ^ 2)⁻¹ * Real.exp (2 * α j * |y|)) := by
            gcongr
      _ = ((c j) ^ 2)⁻¹ * Real.exp (max d 0 ^ 2 / 2) *
            (Real.exp (-y ^ 2 / 2) * Real.exp (2 * α j * |y|)) := by ring
      _ = ((c j) ^ 2)⁻¹ * Real.exp (max d 0 ^ 2 / 2) *
            Real.exp (-(1 / 2 : ℝ) * y ^ 2 + (2 * α j) * |y|) := by rw [hexp_e]
  integrableOn_Ici j d := by
    have hcont : Continuous (fun y : ℝ ↦
        (1 - cdf (densityMeasure stdGaussianDensity) y) / (expWeight (c j) (α j) y) ^ 2) := by
      refine (continuous_const.sub (continuous_cdf_densityMeasure stdGaussianDensity)).div
        ((continuous_expWeight (c j) (α j)).pow 2) fun y ↦ ?_
      exact pow_ne_zero 2 (mul_ne_zero (hc j) (Real.exp_ne_zero _))
    have hdom : Integrable (fun y : ℝ ↦
        ((c j) ^ 2)⁻¹ * Real.exp (min d 0 ^ 2 / 2) *
          Real.exp (-(1 / 2 : ℝ) * y ^ 2 + (2 * α j) * |y|)) volume :=
      (integrable_exp_neg_mul_sq_add_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hdom.integrableOn.mono' hcont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun y hy ↦ ?_)
    have hdy : d ≤ y := mem_Ici.mp hy
    have hψ_pos : 0 < (expWeight (c j) (α j) y) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (hc j) (Real.exp_ne_zero _))
    rw [densityMeasure_stdGaussianDensity,
      Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) hψ_pos.le)]
    have htail_bd : 1 - cdf (gaussianReal 0 1) y ≤
        Real.exp (min d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
      rcases le_or_gt 0 y with hy0 | hy0
      · calc
          1 - cdf (gaussianReal 0 1) y ≤ (1 / 2 : ℝ) * Real.exp (-y ^ 2 / 2) :=
            one_sub_cdf_stdGaussian_le hy0
          _ ≤ 1 * Real.exp (-y ^ 2 / 2) := by gcongr; norm_num
          _ ≤ Real.exp (min d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
            gcongr
            exact Real.one_le_exp (by positivity)
      · have hmy : min d 0 ≤ y := (min_le_left d 0).trans hdy
        have hsq : y ^ 2 ≤ min d 0 ^ 2 := by nlinarith
        calc
          1 - cdf (gaussianReal 0 1) y ≤ 1 := by
            linarith [cdf_nonneg (gaussianReal 0 1) y]
          _ ≤ Real.exp (min d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            linarith
    have hinv : ((expWeight (c j) (α j) y) ^ 2)⁻¹ = ((c j) ^ 2)⁻¹ * Real.exp (2 * α j * |y|) := by
      simp only [expWeight_apply, mul_pow, mul_inv]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 2
      push_cast
      ring
    have hexp_e : Real.exp (-y ^ 2 / 2) * Real.exp (2 * α j * |y|) =
        Real.exp (-(1 / 2 : ℝ) * y ^ 2 + (2 * α j) * |y|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_eq_mul_inv, hinv]
    calc
      (1 - cdf (gaussianReal 0 1) y) * (((c j) ^ 2)⁻¹ * Real.exp (2 * α j * |y|))
          ≤ (Real.exp (min d 0 ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) *
              (((c j) ^ 2)⁻¹ * Real.exp (2 * α j * |y|)) := by
            gcongr
      _ = ((c j) ^ 2)⁻¹ * Real.exp (min d 0 ^ 2 / 2) *
            (Real.exp (-y ^ 2 / 2) * Real.exp (2 * α j * |y|)) := by ring
      _ = ((c j) ^ 2)⁻¹ * Real.exp (min d 0 ^ 2 / 2) *
            Real.exp (-(1 / 2 : ℝ) * y ^ 2 + (2 * α j) * |y|) := by rw [hexp_e]

/-! ### Part 3: Exact Fourier Decay Constant for Gaussian-Exponential Weights -/

/-- Exact Fourier decay prefactor
`√(2π) * exp(α^2 / η) / (c^2 * π^(2 - 2η) * (1 - η) * η)` for standard Gaussian density with
exponential weight `c * exp(-α * |t|)`. -/
@[nolint defsWithUnderscore]
def gaussianExpFourierConst (c α η : ℝ) : ℝ :=
  √(2 * Real.pi) * Real.exp (α ^ 2 / η) / (c ^ 2 * Real.pi ^ (2 - 2 * η) * (1 - η) * η)

/-- Definitional equation for `gaussianExpFourierConst`. -/
lemma gaussianExpFourierConst_def (c α η : ℝ) :
    gaussianExpFourierConst c α η =
      √(2 * Real.pi) * Real.exp (α ^ 2 / η) /
        (c ^ 2 * Real.pi ^ (2 - 2 * η) * (1 - η) * η) := by rfl

private lemma sin_sq_pi_int_mul_one_sub (h : ℤ) (p : ℝ) :
    (Real.sin (Real.pi * (h : ℝ) * (1 - p))) ^ 2 = (Real.sin (Real.pi * (h : ℝ) * p)) ^ 2 := by
  have harg : Real.pi * (h : ℝ) * (1 - p) = (h : ℝ) * Real.pi - Real.pi * (h : ℝ) * p := by ring
  rw [harg, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow]
  have hcos : (Real.cos ((h : ℝ) * Real.pi)) ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq ((h : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, zero_add] at h1
    exact h1
  rw [hcos, one_mul]

/-- Exact Fourier coefficient decay bound for `stdGaussianDensity` and `expWeight c α`:
for `c > 0`, `α ≥ 0`, `η ∈ (0, 1 / 2)`, and `h ≠ 0`,
`thetaFourierCoeff stdGaussianDensity (expWeight c α) h ≤`
`gaussianExpFourierConst c α η / |(h : ℝ)| ^ (2 * (1 - η))`. -/
theorem thetaFourierCoeff_stdGaussian_exp_le {c α η : ℝ} (hc : 0 < c) (_hα : 0 ≤ α)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) {h : ℤ} (hh : h ≠ 0) :
    thetaFourierCoeff stdGaussianDensity (expWeight c α) h ≤
      gaussianExpFourierConst c α η / |(h : ℝ)| ^ (2 * (1 - η)) := by
  have hh_real : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
  have hh_abs_pos : 0 < |(h : ℝ)| := abs_pos.mpr hh_real
  have hη_exp : 0 ≤ 2 * η := by linarith
  have hη_le : 2 * η ≤ 2 := by linarith
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne'
  have h1η_pos : 0 < 1 - η := by linarith
  let _ : IsPositiveWeight (fun (_ : Fin 1) t ↦ expWeight c α t) :=
    isPositiveWeight_expWeight (c := fun _ ↦ c) (α := fun _ ↦ α) (fun _ ↦ hc)
  let _ : StrongerCondition stdGaussianDensity (fun (_ : Fin 1) t ↦ expWeight c α t) :=
    strongerCondition_stdGaussian_exp (c := fun _ ↦ c) (α := fun _ ↦ α) (fun _ ↦ hc.ne')
  have hint_lhs : Integrable (fun t ↦
      (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure stdGaussianDensity) t)) ^ 2 /
        (expWeight c α t) ^ 2) :=
    integrable_thetaFourierCoeff (φ := stdGaussianDensity)
      (ψ := fun (_ : Fin 1) t ↦ expWeight c α t) 0 h
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-η * t ^ 2 + (2 * α) * |t|)) volume :=
    integrable_exp_neg_mul_sq_add_mul_abs hη0
  have hpt : ∀ t : ℝ,
      (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure stdGaussianDensity) t)) ^ 2 /
        (expWeight c α t) ^ 2 ≤
      ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) / c ^ 2) *
        Real.exp (-η * t ^ 2 + (2 * α) * |t|) := by
    intro t
    rw [densityMeasure_stdGaussianDensity]
    set p := cdf (gaussianReal 0 1) t
    have hp0 : 0 ≤ p := cdf_nonneg (gaussianReal 0 1) t
    have hp1 : p ≤ 1 := cdf_le_one (gaussianReal 0 1) t
    have hsin_pow : ∀ x : ℝ, (Real.sin x) ^ 2 ≤ |Real.sin x| ^ (2 * η) := fun x ↦ by
      rw [← sq_abs (Real.sin x), ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (Real.abs_sin_le_one x)
        (by linarith) hη_le
    have hsin_bd : (Real.sin (Real.pi * (h : ℝ) * p)) ^ 2 ≤
        (Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * Real.exp (-η * t ^ 2) := by
      have hexp_eq : ((1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) ^ (2 * η) =
          (1 / 2 : ℝ) ^ (2 * η) * Real.exp (-η * t ^ 2) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        ring
      have h_core : ∀ q : ℝ, 0 ≤ q → q ≤ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) →
          (Real.sin (Real.pi * (h : ℝ) * q)) ^ 2 ≤
            (Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * Real.exp (-η * t ^ 2) := by
        intro q hq0 hq_bd
        calc
          (Real.sin (Real.pi * (h : ℝ) * q)) ^ 2 ≤ |Real.sin (Real.pi * (h : ℝ) * q)| ^ (2 * η) :=
            hsin_pow _
          _ ≤ |Real.pi * (h : ℝ) * q| ^ (2 * η) :=
            Real.rpow_le_rpow (abs_nonneg _) Real.abs_sin_le_abs hη_exp
          _ = (Real.pi * |(h : ℝ)| * q) ^ (2 * η) := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hq0]
          _ ≤ (Real.pi * |(h : ℝ)| * ((1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2))) ^ (2 * η) := by
            gcongr
          _ = (Real.pi * |(h : ℝ)|) ^ (2 * η) * ((1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) ^ (2 * η) :=
            Real.mul_rpow (mul_nonneg Real.pi_pos.le hh_abs_pos.le) (by positivity)
          _ = (Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * Real.exp (-η * t ^ 2) := by
            rw [hexp_eq, mul_assoc]
      rcases le_or_gt t 0 with ht | ht
      · exact h_core p hp0 (cdf_stdGaussian_le ht)
      · rw [← sin_sq_pi_int_mul_one_sub h p]
        exact h_core (1 - p) (sub_nonneg.mpr hp1) (one_sub_cdf_stdGaussian_le ht.le)
    have hψ_sq : (expWeight c α t) ^ 2 = c ^ 2 * Real.exp (-2 * α * |t|) := by
      simp only [expWeight_apply, mul_pow]
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [hψ_sq, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
    calc
      (Real.sin (Real.pi * (h : ℝ) * p)) ^ 2 * ((c ^ 2)⁻¹ * Real.exp (-(-2 * α * |t|)))
          ≤ ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * Real.exp (-η * t ^ 2)) *
              ((c ^ 2)⁻¹ * Real.exp (-(-2 * α * |t|))) := by
            gcongr
      _ = ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) / c ^ 2) *
            Real.exp (-η * t ^ 2 + (2 * α) * |t|) := by
          rw [div_eq_mul_inv]
          have hexp_sum : Real.exp (-η * t ^ 2) * Real.exp (-(-2 * α * |t|)) =
              Real.exp (-η * t ^ 2 + (2 * α) * |t|) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * Real.exp (-η * t ^ 2)) *
                ((c ^ 2)⁻¹ * Real.exp (-(-2 * α * |t|)))
                = ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * (c ^ 2)⁻¹) *
                    (Real.exp (-η * t ^ 2) * Real.exp (-(-2 * α * |t|))) := by ring
            _ = ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) * (c ^ 2)⁻¹) *
                  Real.exp (-η * t ^ 2 + (2 * α) * |t|) := by rw [hexp_sum]
  have hint_exp_val : ∫ t : ℝ, Real.exp (-η * t ^ 2 + (2 * α) * |t|) ≤
      2 * Real.exp (α ^ 2 / η) * √(Real.pi / η) := by
    have heven : (fun t : ℝ ↦ Real.exp (-η * t ^ 2 + (2 * α) * |t|)) =
        fun t ↦ (fun y : ℝ ↦ Real.exp (-η * y ^ 2 + (2 * α) * y)) |t| := by
      ext t
      rw [← sq_abs t]
    rw [heven, integral_comp_abs (f := fun y : ℝ ↦ Real.exp (-η * y ^ 2 + (2 * α) * y))]
    have hcomp_sq : ∀ y : ℝ,
        Real.exp (-η * y ^ 2 + (2 * α) * y) =
          Real.exp (α ^ 2 / η) * Real.exp (-η * (y - α / η) ^ 2) := fun y ↦ by
      rw [← Real.exp_add]
      congr 1
      field_simp [hη0.ne']
      ring
    simp_rw [hcomp_sq, integral_const_mul]
    have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-η * (y - α / η) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hη0).comp_sub_right (α / η)
    have hset_le : ∫ y in Ioi (0 : ℝ), Real.exp (-η * (y - α / η) ^ 2) ≤
        ∫ y : ℝ, Real.exp (-η * (y - α / η) ^ 2) :=
      setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hgauss : ∫ y : ℝ, Real.exp (-η * (y - α / η) ^ 2) = √(Real.pi / η) := by
      rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-η * y ^ 2)) (α / η),
        integral_gaussian η]
    rw [hgauss] at hset_le
    nlinarith [Real.exp_pos (α ^ 2 / η)]
  have h_int_mono : ∫ t,
        (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure stdGaussianDensity) t)) ^ 2 /
          (expWeight c α t) ^ 2 ≤
      ((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) / c ^ 2) *
        (2 * Real.exp (α ^ 2 / η) * √(Real.pi / η)) := by
    have h1 := integral_mono hint_lhs (hint_exp.const_mul _) hpt
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left hint_exp_val (by positivity))
  have hnum_bd : (1 / 2 : ℝ) ^ (2 * η) * 2 * √(Real.pi / η) ≤
      √(2 * Real.pi) / ((1 - η) * η) := by
    have hrpow_le : (1 / 2 : ℝ) ^ (2 * η) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hη_exp
    have hstep1 : (1 / 2 : ℝ) ^ (2 * η) * 2 * √(Real.pi / η) ≤ 2 * √(Real.pi / η) := by
      have hsqrt_nn : 0 ≤ √(Real.pi / η) := Real.sqrt_nonneg _
      nlinarith
    have hstep2 : 2 * √(Real.pi / η) ≤ √(2 * Real.pi) / ((1 - η) * η) := by
      rw [le_div_iff₀ (mul_pos h1η_pos hη0)]
      have h_div_sqrt : η / √η = √η := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hη0).ne', Real.mul_self_sqrt hη0.le]
      have h_lhs : 2 * √(Real.pi / η) * ((1 - η) * η) = 2 * (1 - η) * √η * √Real.pi := by
        rw [Real.sqrt_div Real.pi_pos.le η]
        calc
          2 * (√Real.pi / √η) * ((1 - η) * η)
              = 2 * (1 - η) * (η / √η) * √Real.pi := by ring
          _ = 2 * (1 - η) * √η * √Real.pi := by rw [h_div_sqrt]
      have h_sqrt_2 : 2 * (1 - η) * √η ≤ √2 := by
        have h1 : 1 - η ≤ 1 := by linarith
        have h2 : √η ≤ √(1 / 2 : ℝ) := Real.sqrt_le_sqrt hη1.le
        have h3 : 2 * √(1 / 2 : ℝ) = √2 := by
          calc
            2 * √(1 / 2 : ℝ) = √(2 ^ 2) * √(1 / 2 : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
            _ = √(2 ^ 2 * (1 / 2 : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
            _ = √2 := by norm_num
        calc
          2 * (1 - η) * √η ≤ 2 * 1 * √(1 / 2 : ℝ) := by gcongr
          _ = √2 := by rw [mul_one, h3]
      rw [h_lhs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
      exact mul_le_mul_of_nonneg_right h_sqrt_2 (Real.sqrt_nonneg _)
    exact hstep1.trans hstep2
  have hpi_pow : Real.pi ^ (2 * η) / Real.pi ^ 2 = (Real.pi ^ (2 - 2 * η))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Real.rpow_two Real.pi, div_mul_eq_mul_div, ← Real.rpow_add Real.pi_pos,
      show 2 * η + (2 - 2 * η) = (2 : ℝ) by ring, Real.rpow_two,
      div_self (sq_pos_of_pos Real.pi_pos).ne']
  have hh_pow : |(h : ℝ)| ^ (2 * η) / (h : ℝ) ^ 2 = (|(h : ℝ)| ^ (2 * (1 - η)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← sq_abs (h : ℝ), ← Real.rpow_two |(h : ℝ)|, div_mul_eq_mul_div, ← Real.rpow_add hh_abs_pos,
      show 2 * η + 2 * (1 - η) = (2 : ℝ) by ring, Real.rpow_two, sq_abs,
      div_self (sq_pos_of_ne_zero hh_real).ne']
  rw [thetaFourierCoeff_ne_zero stdGaussianDensity (expWeight c α) hh]
  calc
    ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
        ∫ t, (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure stdGaussianDensity) t)) ^ 2 /
          (expWeight c α t) ^ 2
        ≤ ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
            (((Real.pi * |(h : ℝ)|) ^ (2 * η) * (1 / 2 : ℝ) ^ (2 * η) / c ^ 2) *
              (2 * Real.exp (α ^ 2 / η) * √(Real.pi / η))) := by
          gcongr
    _ = (Real.pi ^ (2 * η) / Real.pi ^ 2) * (|(h : ℝ)| ^ (2 * η) / (h : ℝ) ^ 2) *
          (c ^ 2)⁻¹ * Real.exp (α ^ 2 / η) * ((1 / 2 : ℝ) ^ (2 * η) * 2 * √(Real.pi / η)) := by
        rw [Real.mul_rpow Real.pi_pos.le hh_abs_pos.le, mul_pow]
        ring
    _ ≤ (Real.pi ^ (2 * η) / Real.pi ^ 2) * (|(h : ℝ)| ^ (2 * η) / (h : ℝ) ^ 2) *
          (c ^ 2)⁻¹ * Real.exp (α ^ 2 / η) * (√(2 * Real.pi) / ((1 - η) * η)) := by
        gcongr
    _ = gaussianExpFourierConst c α η / |(h : ℝ)| ^ (2 * (1 - η)) := by
        rw [hpi_pow, hh_pow, gaussianExpFourierConst_def]
        have hpi_ne : Real.pi ^ (2 - 2 * η) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        have hh_pow_ne : |(h : ℝ)| ^ (2 * (1 - η)) ≠ 0 := (Real.rpow_pos_of_pos hh_abs_pos _).ne'
        field_simp [hc.ne', hpi_ne, hh_pow_ne, h1η_pos.ne', hη0.ne']

/-! ### Part 4: Automatic `WeightedSobolevSpace` Membership Under Exponential Bounds -/

/-- Every exponential function `y ↦ exp(b * |y|)` is integrable against `gaussianReal 0 1`. -/
theorem integrable_exp_mul_abs_gaussianReal (b : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (b * |y|)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1))]
  have hfun : (fun y : ℝ ↦ gaussianPDFReal 0 1 y • Real.exp (b * |y|)) =
      fun y : ℝ ↦ (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2 + b * |y|) := by
    ext y
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq_add_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- Exact half-normal exponential moment identity for `densityMeasure stdGaussianDensity`:
`∫ y, exp(b * |y|) d(densityMeasure stdGaussianDensity) = 2 * exp(b^2 / 2) * Φ(b)`. -/
theorem integral_exp_mul_abs_stdGaussian (b : ℝ) :
    ∫ y : ℝ, Real.exp (b * |y|) ∂(densityMeasure stdGaussianDensity) =
      2 * Real.exp (b ^ 2 / 2) * cdf (gaussianReal 0 1) b := by
  rw [densityMeasure_stdGaussianDensity]
  exact TauCeti.Probability.integral_exp_mul_abs_gaussianReal b

private lemma mixedPartialDeriv_map_succ' {s : ℕ} (u' : Finset (Fin s))
    (f : (Fin (s + 1) → ℝ) → ℝ) (r : ℝ) (z : Fin s → ℝ) :
    QMC.mixedPartialDeriv (mixedSubsetIndicator (u'.map (Fin.succEmb s))) f (Fin.cons r z) =
      QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z' ↦ f (Fin.cons r z')) z := by
  have h0 : mixedSubsetIndicator (u'.map (Fin.succEmb s)) 0 = 0 := by simp
  have ht : Fin.tail (mixedSubsetIndicator (u'.map (Fin.succEmb s))) = mixedSubsetIndicator u' := by
    ext j
    simp [Fin.tail]
  rw [QMC.mixedPartialDeriv_succ, h0, ht]
  simp

private lemma continuous_mixedPartialDeriv_of_isMixedSmoothReal :
    ∀ {s : ℕ} {f : (Fin s → ℝ) → ℝ}, IsMixedSmoothReal f → ∀ u : Finset (Fin s),
      Continuous (QMC.mixedPartialDeriv (mixedSubsetIndicator u) f)
  | 0, _, _, _ => continuous_of_discreteTopology
  | _ + 1, _, hf, u => hf.1 u

private lemma continuous_mergeSubsetCoords {s : ℕ} (u : Finset (Fin s)) :
    Continuous (fun p : (u → ℝ) × ({j : Fin s // j ∉ u} → ℝ) ↦
      mergeSubsetCoords u p.1 p.2) :=
  continuous_pi fun j ↦ by
    by_cases hj : j ∈ u
    · simp only [mergeSubsetCoords_mem _ _ hj]
      exact (continuous_apply (⟨j, hj⟩ : u)).comp continuous_fst
    · simp only [mergeSubsetCoords_notMem _ _ hj]
      exact (continuous_apply (⟨j, hj⟩ : {j : Fin s // j ∉ u})).comp continuous_snd

private lemma prod_mergeSubsetCoords {s : ℕ} (u : Finset (Fin s))
    (tu : u → ℝ) (zc : {j : Fin s // j ∉ u} → ℝ) (g : Fin s → ℝ → ℝ) :
    (∏ j : Fin s, g j (mergeSubsetCoords u tu zc j)) =
      (∏ j : u, g j.1 (tu j)) * ∏ j : {j : Fin s // j ∉ u}, g j.1 (zc j) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin s ↦ j ∈ u)]
  congr 1
  · have hflt : Finset.univ.filter (fun j : Fin s ↦ j ∈ u) = u := by ext j; simp
    rw [hflt, ← Finset.prod_coe_sort u (fun j ↦ g j (mergeSubsetCoords u tu zc j))]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (g j.1) (mergeSubsetCoords_mem tu zc j.2)
  · refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      fun j hj ↦ ?_
    exact congrArg (g j) (mergeSubsetCoords_notMem tu zc (Finset.mem_filter.mp hj).2)

private lemma nonneg_const_of_exp_bound {s : ℕ} {f : (Fin s → ℝ) → ℝ} {b : Fin s → ℝ}
    {K : Finset (Fin s) → ℝ}
    (hK : ∀ u y, |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤
      K u * ∏ j : Fin s, Real.exp (b j * |y j|)) (u : Finset (Fin s)) :
    0 ≤ K u := by
  have h0 := hK u 0
  simp only [Pi.zero_apply, abs_zero, mul_zero, Real.exp_zero, Finset.prod_const_one, mul_one] at h0
  exact (abs_nonneg _).trans h0

private lemma isAnovaIntegrable_stdGaussian_of_exp_bound :
    ∀ {s : ℕ} {f : (Fin s → ℝ) → ℝ}, IsMixedSmoothReal f →
      ∀ (b : Fin s → ℝ) (K : Finset (Fin s) → ℝ),
        (∀ u y, |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤
          K u * ∏ j : Fin s, Real.exp (b j * |y j|)) →
        IsAnovaIntegrable stdGaussianDensity f
  | 0, _, _, _, _, _ => trivial
  | s + 1, f, hf_smooth, b, K, hK => by
    have hK_nn : ∀ u, 0 ≤ K u := nonneg_const_of_exp_bound hK
    refine ⟨?_, ?_, ?_⟩
    · intro u y
      let μw : Measure (Fin (s + 1) → ℝ) :=
        Measure.pi fun j ↦ if j ∈ u then volume else densityMeasure stdGaussianDensity
      let _ : ∀ j : Fin (s + 1), SigmaFinite
          (if j ∈ u then (volume : Measure ℝ) else densityMeasure stdGaussianDensity) :=
        fun j ↦ by split_ifs <;> infer_instance
      have hm : AEStronglyMeasurable (fun w : Fin (s + 1) → ℝ ↦
          QMC.mixedPartialDeriv (mixedSubsetIndicator u) f w *
            ∏ j ∈ u, (cdf (densityMeasure stdGaussianDensity) (w j) - if y j ≤ w j then 1 else 0))
          μw := by
        refine (hf_smooth.1 u).measurable.aestronglyMeasurable.mul ?_
        refine (Finset.measurable_prod u fun j _ ↦ ?_).aestronglyMeasurable
        have hind : Measurable (fun t : ℝ ↦ if y j ≤ t then (1 : ℝ) else 0) :=
          measurable_const.ite measurableSet_Ici measurable_const
        exact ((continuous_cdf_densityMeasure stdGaussianDensity).measurable.sub hind).comp
          (measurable_pi_apply j)
      let g : Fin (s + 1) → ℝ → ℝ := fun j t ↦
        if j ∈ u then Real.exp (-(1 / 2 : ℝ) * t ^ 2 + b j * |t|) else Real.exp (b j * |t|)
      have hg_int : ∀ j : Fin (s + 1),
          Integrable (g j) (if j ∈ u then volume else densityMeasure stdGaussianDensity) :=
        fun j ↦ by
          by_cases hj : j ∈ u
          · simp only [g, hj, ↓reduceIte]
            exact integrable_exp_neg_mul_sq_add_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)
          · simp only [g, hj, ↓reduceIte, densityMeasure_stdGaussianDensity]
            exact integrable_exp_mul_abs_gaussianReal (b j)
      have hdom : Integrable (fun w : Fin (s + 1) → ℝ ↦
          (K u * ∏ j ∈ u, Real.exp (y j ^ 2 / 2)) * ∏ j : Fin (s + 1), g j (w j)) μw :=
        (Integrable.fintype_prod_dep hg_int).const_mul _
      refine hdom.mono' hm (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, densityMeasure_stdGaussianDensity]
      have hprod_ker : |∏ j ∈ u, (cdf (gaussianReal 0 1) (w j) - if y j ≤ w j then 1 else 0)| ≤
          (∏ j ∈ u, Real.exp (y j ^ 2 / 2)) * ∏ j ∈ u, Real.exp (-(w j) ^ 2 / 2) := by
        rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        exact abs_cdf_sub_indicator_stdGaussian_le (y j) (w j)
      have hexp_split :
          (∏ j : Fin (s + 1), Real.exp (b j * |w j|)) * (∏ j ∈ u, Real.exp (-(w j) ^ 2 / 2)) =
            ∏ j : Fin (s + 1), g j (w j) := by
        have hpad : (∏ j ∈ u, Real.exp (-(w j) ^ 2 / 2)) =
            ∏ j : Fin (s + 1), (if j ∈ u then Real.exp (-(w j) ^ 2 / 2) else 1) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
        rw [hpad, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ u
        · simp only [g, hj, ↓reduceIte, ← Real.exp_add]
          congr 1
          ring
        · simp only [g, hj, ↓reduceIte, mul_one]
      calc
        |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f w| *
            |∏ j ∈ u, (cdf (gaussianReal 0 1) (w j) - if y j ≤ w j then 1 else 0)|
            ≤ (K u * ∏ j : Fin (s + 1), Real.exp (b j * |w j|)) *
                ((∏ j ∈ u, Real.exp (y j ^ 2 / 2)) * ∏ j ∈ u, Real.exp (-(w j) ^ 2 / 2)) :=
              mul_le_mul (hK u w) hprod_ker (abs_nonneg _) (mul_nonneg (hK_nn u)
                (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
        _ = (K u * ∏ j ∈ u, Real.exp (y j ^ 2 / 2)) * ∏ j : Fin (s + 1), g j (w j) := by
            rw [← hexp_split]
            ring
    · intro u' tu'
      let v₀ : Finset (Fin (s + 1)) := u'.map (Fin.succEmb s)
      let v₁ : Finset (Fin (s + 1)) := insert 0 v₀
      let μc : Measure ({j : Fin s // j ∉ u'} → ℝ) :=
        Measure.pi fun _ ↦ densityMeasure stdGaussianDensity
      have h_prod_int : Integrable (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦
          ∏ j : {j : Fin s // j ∉ u'}, Real.exp (b j.1.succ * |zc j|)) μc := by
        have hg_int : ∀ j : {j : Fin s // j ∉ u'},
            Integrable (fun t : ℝ ↦ Real.exp (b j.1.succ * |t|))
              (densityMeasure stdGaussianDensity) := fun j ↦ by
          rw [densityMeasure_stdGaussianDensity]
          exact integrable_exp_mul_abs_gaussianReal (b j.1.succ)
        exact Integrable.fintype_prod_dep hg_int
      refine ⟨fun r ↦ ?_, fun r₀ ↦ ?_⟩
      · have hcont : Continuous (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦
            QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z ↦ f (Fin.cons r z))
              (mergeSubsetCoords u' tu' zc)) := by
          have heq : (fun zc ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator u')
              (fun z ↦ f (Fin.cons r z)) (mergeSubsetCoords u' tu' zc)) =
              fun zc ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
                (Fin.cons r (mergeSubsetCoords u' tu' zc)) := by
            ext zc
            exact (mixedPartialDeriv_map_succ' u' f r _).symm
          rw [heq]
          exact (hf_smooth.1 v₀).comp (QMC.continuous_finCons continuous_const
            ((continuous_mergeSubsetCoords u').comp (continuous_const.prodMk continuous_id)))
        have hdom : Integrable (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦
            (K v₀ * Real.exp (b 0 * |r|) * ∏ j : u', Real.exp (b j.1.succ * |tu' j|)) *
              ∏ j : {j : Fin s // j ∉ u'}, Real.exp (b j.1.succ * |zc j|)) μc :=
          h_prod_int.const_mul _
        refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun zc ↦ ?_)
        rw [Real.norm_eq_abs, ← mixedPartialDeriv_map_succ']
        refine (hK v₀ (Fin.cons r (mergeSubsetCoords u' tu' zc))).trans_eq ?_
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, prod_mergeSubsetCoords u' tu' zc
          (fun j t ↦ Real.exp (b j.succ * |t|))]
        ring
      · refine ⟨fun zc ↦
            (K v₁ * Real.exp (|b 0| * (|r₀| + 1)) * ∏ j : u', Real.exp (b j.1.succ * |tu' j|)) *
              ∏ j : {j : Fin s // j ∉ u'}, Real.exp (b j.1.succ * |zc j|),
            h_prod_int.const_mul _, fun r hr zc ↦ ?_⟩
        have hr_abs : |r| ≤ |r₀| + 1 := by
          rcases mem_Ioo.mp hr with ⟨hr1, hr2⟩
          exact abs_le.mpr ⟨by linarith [neg_abs_le r₀], by linarith [le_abs_self r₀]⟩
        have hb_r : b 0 * |r| ≤ |b 0| * (|r₀| + 1) :=
          (mul_le_mul_of_nonneg_right (le_abs_self (b 0)) (abs_nonneg r)).trans
            (mul_le_mul_of_nonneg_left hr_abs (abs_nonneg (b 0)))
        have hexp_r : Real.exp (b 0 * |r|) ≤ Real.exp (|b 0| * (|r₀| + 1)) :=
          Real.exp_le_exp.mpr hb_r
        refine (hK v₁ (Fin.cons r (mergeSubsetCoords u' tu' zc))).trans ?_
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, prod_mergeSubsetCoords u' tu' zc
          (fun j t ↦ Real.exp (b j.succ * |t|))]
        calc
          K v₁ * (Real.exp (b 0 * |r|) *
              ((∏ j : u', Real.exp (b j.1.succ * |tu' j|)) *
                ∏ j : {j : Fin s // j ∉ u'}, Real.exp (b j.1.succ * |zc j|)))
              ≤ K v₁ * (Real.exp (|b 0| * (|r₀| + 1)) *
                  ((∏ j : u', Real.exp (b j.1.succ * |tu' j|)) *
                    ∏ j : {j : Fin s // j ∉ u'}, Real.exp (b j.1.succ * |zc j|))) := by
                gcongr
                exact hK_nn v₁
          _ = (K v₁ * Real.exp (|b 0| * (|r₀| + 1)) *
                  ∏ j : u', Real.exp (b j.1.succ * |tu' j|)) *
                ∏ j : {j : Fin s // j ∉ u'}, Real.exp (b j.1.succ * |zc j|) := by
              ring
    · intro r
      refine isAnovaIntegrable_stdGaussian_of_exp_bound (hf_smooth.2.2 r) (Fin.tail b)
        (fun u' ↦ K (u'.map (Fin.succEmb s)) * Real.exp (b 0 * |r|)) fun u' y' ↦ ?_
      rw [← mixedPartialDeriv_map_succ']
      refine (hK (u'.map (Fin.succEmb s)) (Fin.cons r y')).trans_eq ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring

private lemma continuous_sobolevMixedMean_of_exp_bound {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf_smooth : IsMixedSmoothReal f) (b : Fin s → ℝ) (K : Finset (Fin s) → ℝ)
    (hK : ∀ u y, |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤
      K u * ∏ j : Fin s, Real.exp (b j * |y j|))
    (u : Finset (Fin s)) :
    Continuous (sobolevMixedMean stdGaussianDensity u f) := by
  have hK_nn : 0 ≤ K u := nonneg_const_of_exp_bound hK u
  let μc : Measure ({j : Fin s // j ∉ u} → ℝ) :=
    Measure.pi fun _ ↦ densityMeasure stdGaussianDensity
  have hcont_deriv := continuous_mixedPartialDeriv_of_isMixedSmoothReal hf_smooth u
  have h_prod_int : Integrable (fun yc : {j : Fin s // j ∉ u} → ℝ ↦
      ∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|)) μc := by
    have hg_int : ∀ j : {j : Fin s // j ∉ u},
        Integrable (fun t : ℝ ↦ Real.exp (b j.1 * |t|)) (densityMeasure stdGaussianDensity) :=
      fun j ↦ by
        rw [densityMeasure_stdGaussianDensity]
        exact integrable_exp_mul_abs_gaussianReal (b j.1)
    exact Integrable.fintype_prod_dep hg_int
  rw [continuous_iff_continuousAt]
  intro tu₀
  change ContinuousAt (fun tu ↦ sobolevMixedMean stdGaussianDensity u f tu) tu₀
  simp_rw [sobolevMixedMean_def]
  let N : Set (u → ℝ) := Set.univ.pi fun j : u ↦ Ioo (tu₀ j - 1) (tu₀ j + 1)
  have hN_open : IsOpen N := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hN_mem : N ∈ nhds tu₀ := hN_open.mem_nhds fun j _ ↦ ⟨by linarith, by linarith⟩
  refine continuousAt_of_dominated (Filter.Eventually.of_forall fun tu ↦ ?_) ?_
    (h_prod_int.const_mul (K u * ∏ j : u, Real.exp (|b j.1| * (|tu₀ j| + 1)))) ?_
  · exact (hcont_deriv.comp ((continuous_mergeSubsetCoords u).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [hN_mem] with tu htu
    refine ae_of_all _ fun yc ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hK u (mergeSubsetCoords u tu yc)).trans ?_
    rw [prod_mergeSubsetCoords u tu yc (fun j t ↦ Real.exp (b j * |t|))]
    have htu_bd : ∀ j : u, Real.exp (b j.1 * |tu j|) ≤ Real.exp (|b j.1| * (|tu₀ j| + 1)) :=
      fun j ↦ by
        have hj_mem : tu j ∈ Ioo (tu₀ j - 1) (tu₀ j + 1) := htu j (mem_univ j)
        have habs : |tu j| ≤ |tu₀ j| + 1 := abs_le.mpr
          ⟨by linarith [hj_mem.1, neg_abs_le (tu₀ j)], by linarith [hj_mem.2, le_abs_self (tu₀ j)]⟩
        exact Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right (le_abs_self (b j.1)) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left habs (abs_nonneg (b j.1))))
    have hprod_tu : ∏ j : u, Real.exp (b j.1 * |tu j|) ≤
        ∏ j : u, Real.exp (|b j.1| * (|tu₀ j| + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ htu_bd j
    calc
      K u * ((∏ j : u, Real.exp (b j.1 * |tu j|)) *
          ∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|))
          ≤ K u * ((∏ j : u, Real.exp (|b j.1| * (|tu₀ j| + 1))) *
              ∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|)) := by
            gcongr
      _ = (K u * ∏ j : u, Real.exp (|b j.1| * (|tu₀ j| + 1))) *
            ∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|) := by
          ring
  · refine ae_of_all _ fun yc ↦ ?_
    exact (hcont_deriv.comp ((continuous_mergeSubsetCoords u).comp
      (continuous_id.prodMk continuous_const))).continuousAt

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine integrableOn_union.mpr ⟨?_, ?_⟩
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp ht)]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp ht)]

/-- Automatic membership in `WeightedSobolevSpace` with standard Gaussian density and exponential
weights: if `f` is `IsMixedSmoothReal` and each mixed partial derivative `∂^u f(y)` is bounded
by `K u * ∏ j, exp(b j * |y j|)` with `b j < α j`, then `f` belongs to
`WeightedSobolevSpace stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) γ` with exact norm
`‖F‖^2 = sobolevDerivNormSq stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) γ f`. -/
theorem exists_weightedSobolevSpace_of_exp_bound {s : ℕ} {c α : Fin s → ℝ}
    (hc : ∀ j, 0 < c j) (hα : ∀ j, 0 < α j) (γ : Finset (Fin s) → ℝ) [IsPositiveWeights γ]
    {f : (Fin s → ℝ) → ℝ} (hf_smooth : IsMixedSmoothReal f) {b : Fin s → ℝ}
    (hb : ∀ j, b j < α j) (K : Finset (Fin s) → ℝ)
    (hK : ∀ u y, |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤
      K u * ∏ j : Fin s, Real.exp (b j * |y j|)) :
    let _ := isPositiveWeight_expWeight (α := α) hc
    let _ := strongerCondition_stdGaussian_exp (α := α) (fun j ↦ (hc j).ne')
    ∃ F : WeightedSobolevSpace stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) γ,
      (∀ y : Fin s → ℝ, F y = f y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) γ f := by
  let b' : Fin s → ℝ := fun j ↦ max (b j) 0
  have hb' : ∀ j, b' j < α j := fun j ↦ max_lt (hb j) (hα j)
  have hK' : ∀ u y, |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤
      K u * ∏ j : Fin s, Real.exp (b' j * |y j|) := fun u y ↦ by
    refine (hK u y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (nonneg_const_of_exp_bound hK u)
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  let _ : IsPositiveWeight (fun j t ↦ expWeight (c j) (α j) t) := isPositiveWeight_expWeight hc
  let _ : StrongerCondition stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) :=
    strongerCondition_stdGaussian_exp fun j ↦ (hc j).ne'
  have hf_int : IsAnovaIntegrable stdGaussianDensity f :=
    isAnovaIntegrable_stdGaussian_of_exp_bound hf_smooth b' K hK'
  have hf_cont : ∀ u : Finset (Fin s), Continuous (sobolevMixedMean stdGaussianDensity u f) :=
    continuous_sobolevMixedMean_of_exp_bound hf_smooth b' K hK'
  have hf_meas : ∀ u : Finset (Fin s),
      AEStronglyMeasurable (sobolevMixedMean stdGaussianDensity u f) volume :=
    fun u ↦ (hf_cont u).aestronglyMeasurable
  have hf_norm_int : ∀ u : Finset (Fin s),
      Integrable (fun tu : u → ℝ ↦
        (sobolevMixedMean stdGaussianDensity u f tu) ^ 2 *
          ∏ j : u, (expWeight (c j.1) (α j.1) (tu j)) ^ 2) := by
    intro u
    have hK_nn : 0 ≤ K u := nonneg_const_of_exp_bound hK u
    let μc : Measure ({j : Fin s // j ∉ u} → ℝ) :=
      Measure.pi fun _ ↦ densityMeasure stdGaussianDensity
    have hcont_deriv := continuous_mixedPartialDeriv_of_isMixedSmoothReal hf_smooth u
    have h_prod_int : Integrable (fun yc : {j : Fin s // j ∉ u} → ℝ ↦
        ∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|)) μc := by
      have hg_int : ∀ j : {j : Fin s // j ∉ u},
          Integrable (fun t : ℝ ↦ Real.exp (b j.1 * |t|)) (densityMeasure stdGaussianDensity) :=
        fun j ↦ by
          rw [densityMeasure_stdGaussianDensity]
          exact integrable_exp_mul_abs_gaussianReal (b j.1)
      exact Integrable.fintype_prod_dep hg_int
    let C : ℝ := K u * ∫ yc : {j : Fin s // j ∉ u} → ℝ,
      (∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|)) ∂μc
    have hmean_bd : ∀ tu : u → ℝ,
        |sobolevMixedMean stdGaussianDensity u f tu| ≤ C * ∏ j : u, Real.exp (b j.1 * |tu j|) :=
      fun tu ↦ by
        have hint_yc : Integrable (fun yc : {j : Fin s // j ∉ u} → ℝ ↦
            |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f (mergeSubsetCoords u tu yc)|) μc :=
          by
            have hmeas : AEStronglyMeasurable (fun yc : {j : Fin s // j ∉ u} → ℝ ↦
                |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f (mergeSubsetCoords u tu yc)|)
                μc :=
              (continuous_abs.comp (hcont_deriv.comp ((continuous_mergeSubsetCoords u).comp
                (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
            refine (h_prod_int.const_mul (K u * ∏ j : u, Real.exp (b j.1 * |tu j|))).mono'
              hmeas (ae_of_all _ fun yc ↦ ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            refine (hK u (mergeSubsetCoords u tu yc)).trans_eq ?_
            rw [prod_mergeSubsetCoords u tu yc (fun j t ↦ Real.exp (b j * |t|)), mul_assoc]
        calc
          |sobolevMixedMean stdGaussianDensity u f tu|
              = ‖sobolevMixedMean stdGaussianDensity u f tu‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ yc : {j : Fin s // j ∉ u} → ℝ,
                ‖QMC.mixedPartialDeriv (mixedSubsetIndicator u) f
                  (mergeSubsetCoords u tu yc)‖ ∂μc := by
              rw [sobolevMixedMean_def]
              exact norm_integral_le_integral_norm _
          _ ≤ ∫ yc : {j : Fin s // j ∉ u} → ℝ,
                (K u * ∏ j : u, Real.exp (b j.1 * |tu j|)) *
                  ∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|) ∂μc := by
              refine integral_mono hint_yc (h_prod_int.const_mul _) fun yc ↦ ?_
              rw [Real.norm_eq_abs]
              refine (hK u (mergeSubsetCoords u tu yc)).trans_eq ?_
              rw [prod_mergeSubsetCoords u tu yc (fun j t ↦ Real.exp (b j * |t|)), mul_assoc]
          _ = (K u * ∏ j : u, Real.exp (b j.1 * |tu j|)) *
                ∫ yc : {j : Fin s // j ∉ u} → ℝ,
                  (∏ j : {j : Fin s // j ∉ u}, Real.exp (b j.1 * |yc j|)) ∂μc :=
              integral_const_mul _ _
          _ = C * ∏ j : u, Real.exp (b j.1 * |tu j|) := by
              dsimp [C]
              ring
    have hm : AEStronglyMeasurable (fun tu : u → ℝ ↦
        (sobolevMixedMean stdGaussianDensity u f tu) ^ 2 *
          ∏ j : u, (expWeight (c j.1) (α j.1) (tu j)) ^ 2) volume := by
      refine ((hf_cont u).pow 2).aestronglyMeasurable.mul ?_
      refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).aestronglyMeasurable
      exact ((measurable_expWeight (c j.1) (α j.1)).comp (measurable_pi_apply j)).pow_const 2
    have h_diff_int : ∀ j : u,
        Integrable (fun t : ℝ ↦ Real.exp (-(2 * (α j.1 - b j.1)) * |t|)) volume := fun j ↦
      integrable_exp_neg_mul_abs (by linarith [hb j.1])
    have hdom : Integrable (fun tu : u → ℝ ↦
        (C ^ 2 * ∏ j : u, (c j.1) ^ 2) *
          ∏ j : u, Real.exp (-(2 * (α j.1 - b j.1)) * |tu j|)) volume := by
      change Integrable _ (Measure.pi fun _ : u ↦ (volume : Measure ℝ))
      exact (Integrable.fintype_prod_dep h_diff_int).const_mul _
    refine hdom.mono' hm (ae_of_all _ fun tu ↦ ?_)
    have hsq : (sobolevMixedMean stdGaussianDensity u f tu) ^ 2 ≤
        C ^ 2 * ∏ j : u, Real.exp (2 * b j.1 * |tu j|) := by
      rw [← sq_abs (sobolevMixedMean stdGaussianDensity u f tu)]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hmean_bd tu) 2).trans_eq ?_
      rw [mul_pow, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hwt : ∏ j : u, (expWeight (c j.1) (α j.1) (tu j)) ^ 2 =
        (∏ j : u, (c j.1) ^ 2) * ∏ j : u, Real.exp (-2 * α j.1 * |tu j|) := by
      simp_rw [expWeight_apply, mul_pow, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)),
      hwt]
    calc
      (sobolevMixedMean stdGaussianDensity u f tu) ^ 2 *
          ((∏ j : u, (c j.1) ^ 2) * ∏ j : u, Real.exp (-2 * α j.1 * |tu j|))
          ≤ (C ^ 2 * ∏ j : u, Real.exp (2 * b j.1 * |tu j|)) *
              ((∏ j : u, (c j.1) ^ 2) * ∏ j : u, Real.exp (-2 * α j.1 * |tu j|)) := by
            gcongr
      _ = (C ^ 2 * ∏ j : u, (c j.1) ^ 2) *
            ∏ j : u, Real.exp (-(2 * (α j.1 - b j.1)) * |tu j|) := by
          have hexp_mul :
              (∏ j : u, Real.exp (2 * b j.1 * |tu j|)) *
                (∏ j : u, Real.exp (-2 * α j.1 * |tu j|)) =
                ∏ j : u, Real.exp (-(2 * (α j.1 - b j.1)) * |tu j|) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            (C ^ 2 * ∏ j : u, Real.exp (2 * b j.1 * |tu j|)) *
                ((∏ j : u, (c j.1) ^ 2) * ∏ j : u, Real.exp (-2 * α j.1 * |tu j|))
                = (C ^ 2 * ∏ j : u, (c j.1) ^ 2) *
                    ((∏ j : u, Real.exp (2 * b j.1 * |tu j|)) *
                      (∏ j : u, Real.exp (-2 * α j.1 * |tu j|))) := by ring
            _ = (C ^ 2 * ∏ j : u, (c j.1) ^ 2) *
                  ∏ j : u, Real.exp (-(2 * (α j.1 - b j.1)) * |tu j|) := by rw [hexp_mul]
  exact exists_weightedSobolevSpace_of_anova_reproducing stdGaussianDensity
    (fun j t ↦ expWeight (c j) (α j) t) γ hf_smooth hf_int hf_meas hf_norm_int

/-- Automatic membership in `WeightedSobolevSpace` with standard Gaussian density and exponential
weights for mixed-`C^1` functions with uniformly bounded mixed partial derivatives. -/
theorem exists_weightedSobolevSpace_of_bounded_mixedDeriv {s : ℕ} {c α : Fin s → ℝ}
    (hc : ∀ j, 0 < c j) (hα : ∀ j, 0 < α j) (γ : Finset (Fin s) → ℝ) [IsPositiveWeights γ]
    {f : (Fin s → ℝ) → ℝ} (hf_smooth : IsMixedSmoothReal f) (K : Finset (Fin s) → ℝ)
    (hK : ∀ u y, |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤ K u) :
    let _ := isPositiveWeight_expWeight (α := α) hc
    let _ := strongerCondition_stdGaussian_exp (α := α) (fun j ↦ (hc j).ne')
    ∃ F : WeightedSobolevSpace stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) γ,
      (∀ y : Fin s → ℝ, F y = f y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity (fun j t ↦ expWeight (c j) (α j) t) γ f :=
  exists_weightedSobolevSpace_of_exp_bound hc hα γ hf_smooth hα K fun u y ↦ by
    simpa only [zero_mul, Real.exp_zero, Finset.prod_const_one, mul_one] using hK u y

end Papers.arxiv_2503_05334
