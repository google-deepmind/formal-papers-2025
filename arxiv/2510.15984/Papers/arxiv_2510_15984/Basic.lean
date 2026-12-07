module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. E. Feldman, "Berms without Calibration",
   arXiv:2510.15984 (v2), https://arxiv.org/abs/2510.15984, DOI:
   https://doi.org/10.21314/JOR.2025.015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Core Definitions, Swap Decompositions, and Annuity Numeraire Measure Changes

This module establishes the foundational mathematical objects and identities used throughout the
formalization of K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`):

1. **Swaption payoffs, Bachelier pricing, and Gaussian densities**: `swaptionPayoff` for
   `(\omega(R - K))^+` (`\omega \in \{1, -1\}`), standard normal CDF/PDF wrappers `stdNormalCDF`
   and `stdNormalPDF`, the undiscounted Bachelier option formula `bachelierPrice`
   (`\Omega(F, K, \sigma, \omega)`), and the general bivariate normal density
   `bivariateGaussianPDF`.
2. **Swap and annuity algebraic decompositions**: annuity additivity and normalized ratio identity
   `annuity_ratio_sub_eq_one`, forward-starting swap rate decomposition `forwardSwapRate_eq`, and
   struck swap payoff decomposition `midcurvePayoff_eq`.
3. **Numeraire change and deterministic annuity ratio theorem**: `numeraireMeasure` via
   `MeasureTheory.Measure.withDensity`, Radon-Nikodym derivative `rnDeriv_numeraireMeasure`,
   conditional expectation numeraire-change rule `condExp_numeraireMeasure`, and the invariance of
   swap rate laws when annuity ratios are deterministic.

## Main declarations

- `Papers.arxiv_2510_15984.swaptionPayoff`: Payer/receiver swaption payoff
  `max (\omega * (R - K)) 0`.
- `Papers.arxiv_2510_15984.bachelierPrice`: Undiscounted Bachelier option price formula.
- `Papers.arxiv_2510_15984.bivariateGaussianPDF`: Bivariate Gaussian probability density.
- `Papers.arxiv_2510_15984.annuity_ratio_sub_eq_one`: Normalized annuity ratio identity.
- `Papers.arxiv_2510_15984.forwardSwapRate_eq`: Forward-starting swap rate decomposition.
- `Papers.arxiv_2510_15984.midcurvePayoff_eq`: Midcurve swaption payoff decomposition.
- `Papers.arxiv_2510_15984.numeraireMeasure`: Probability measure induced by a numeraire ratio.
- `Papers.arxiv_2510_15984.rnDeriv_eq_one_of_deterministic_ratio`: Radon-Nikodym derivative
  equals `1` under deterministic annuity ratios.
- `Papers.arxiv_2510_15984.condExp_numeraireMeasure`: Conditional expectation under numeraire
  change.

## Source correspondence

- K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`), Section 1, Eqs. (1)–(3),
  Eq. (6), and Theorem 1 (Eq. (9)).
- Section 2, Theorem 4, Eq. (19).
-/

namespace Papers.arxiv_2510_15984

open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Swaption Payoffs, Bachelier Formula, and Gaussian Densities -/

/-- Payer (`\omega = 1`) or receiver (`\omega = -1`) swaption intrinsic payoff
`(\omega (R - K))^+ = \max(\omega (R - K), 0)`. -/
@[nolint defsWithUnderscore]
def swaptionPayoff (ω K R : ℝ) : ℝ :=
  max (ω * (R - K)) 0

/-- Definitional unfolding of `swaptionPayoff`. -/
theorem swaptionPayoff_def (ω K R : ℝ) :
    swaptionPayoff ω K R = max (ω * (R - K)) 0 := by
  with_unfolding_all rfl

/-- Evaluation of `swaptionPayoff`. -/
@[simp, grind =]
theorem swaptionPayoff_apply (ω K R : ℝ) :
    swaptionPayoff ω K R = max (ω * (R - K)) 0 := by
  with_unfolding_all rfl

/-- `swaptionPayoff` is always nonnegative. -/
theorem swaptionPayoff_nonneg (ω K R : ℝ) : 0 ≤ swaptionPayoff ω K R := by
  rw [swaptionPayoff_def]
  exact le_max_right _ _

/-- For `ω = 1`, `swaptionPayoff 1 K R` coincides with `ProbabilityTheory.callPayoff K R`. -/
theorem swaptionPayoff_one_eq_callPayoff (K R : ℝ) :
    swaptionPayoff 1 K R = ProbabilityTheory.callPayoff K R := by
  simp [swaptionPayoff_apply, ProbabilityTheory.callPayoff_apply]

/-- For `ω = -1`, `swaptionPayoff (-1) K R` is the put payoff `max (K - R) 0`. -/
theorem swaptionPayoff_neg_one (K R : ℝ) :
    swaptionPayoff (-1) K R = max (K - R) 0 := by
  simp [swaptionPayoff_apply]

/-- Standard normal cumulative distribution function `\Phi(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `stdNormalCDF`. -/
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
  with_unfolding_all rfl

/-- Standard normal probability density function `\phi(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Definitional unfolding of `stdNormalPDF`. -/
theorem stdNormalPDF_def (x : ℝ) :
    stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  with_unfolding_all rfl

/-- Symmetry `\Phi(-x) = 1 - \Phi(x)` of the standard normal CDF. -/
theorem stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  simp only [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Evenness `\phi(-x) = \phi(x)` of the standard normal PDF. -/
theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [stdNormalPDF_def, ProbabilityTheory.gaussianPDFReal]

/-- Strict positivity of the standard normal PDF. -/
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := by
  rw [stdNormalPDF_def]
  exact ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- Nonnegativity of the standard normal CDF. -/
theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := by
  rw [stdNormalCDF_def]
  exact ProbabilityTheory.cdf_nonneg _ x

/-- Upper bound `stdNormalCDF x ≤ 1`. -/
theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := by
  rw [stdNormalCDF_def]
  exact ProbabilityTheory.cdf_le_one _ x

/-- Undiscounted Bachelier option price
`\Omega(F, K, \sigma, \omega) =
  \omega(F - K)\Phi(\omega(F - K)/\sigma) + \sigma\phi((F - K)/\sigma)`. -/
@[nolint defsWithUnderscore]
noncomputable def bachelierPrice (F K σ ω : ℝ) : ℝ :=
  ω * (F - K) * stdNormalCDF (ω * (F - K) / σ) + σ * stdNormalPDF ((F - K) / σ)

/-- Definitional unfolding of `bachelierPrice`. -/
theorem bachelierPrice_def (F K σ ω : ℝ) :
    bachelierPrice F K σ ω =
      ω * (F - K) * stdNormalCDF (ω * (F - K) / σ) + σ * stdNormalPDF ((F - K) / σ) := by
  with_unfolding_all rfl

/-- Translation invariance `\Omega(F, K, \sigma, \omega) = \Omega(0, K - F, \sigma, \omega)`. -/
theorem bachelierPrice_shift (F K σ ω : ℝ) :
    bachelierPrice F K σ ω = bachelierPrice 0 (K - F) σ ω := by
  simp only [bachelierPrice_def, zero_sub]
  have h1 : -(K - F) = F - K := by ring
  rw [h1]

/-- Bachelier put-call parity `\Omega(F, K, \sigma, 1) - \Omega(F, K, \sigma, -1) = F - K`. -/
theorem bachelierPrice_put_call_parity (F K σ : ℝ) :
    bachelierPrice F K σ 1 - bachelierPrice F K σ (-1) = F - K := by
  simp only [bachelierPrice_def, one_mul, neg_mul, neg_div, stdNormalCDF_neg]
  ring

/-- Bivariate Gaussian probability density with means `\mu_1, \mu_2`, standard deviations
`\sigma_1, \sigma_2 > 0`, and correlation `\rho \in (-1, 1)`, expressed via
`ProbabilityTheory.bivariateStdGaussianPDF`. -/
@[nolint defsWithUnderscore]
noncomputable def bivariateGaussianPDF (μ₁ μ₂ σ₁ σ₂ ρ x y : ℝ) : ℝ :=
  ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) ((y - μ₂) / σ₂) ρ / (σ₁ * σ₂)

/-- Definitional unfolding of `bivariateGaussianPDF`. -/
theorem bivariateGaussianPDF_def (μ₁ μ₂ σ₁ σ₂ ρ x y : ℝ) :
    bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ x y =
      ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) ((y - μ₂) / σ₂) ρ /
        (σ₁ * σ₂) := by
  with_unfolding_all rfl

/-- Explicit exponential formula for `bivariateGaussianPDF` when `0 < σ₁`, `0 < σ₂`, and
`|ρ| < 1`. -/
theorem bivariateGaussianPDF_of_abs_lt_one (μ₁ μ₂ : ℝ) {σ₁ σ₂ ρ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ x y =
      (2 * Real.pi * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-((x - μ₁) ^ 2 - 2 * ρ * (σ₁ / σ₂) * (x - μ₁) * (y - μ₂) +
          (σ₁ ^ 2 / σ₂ ^ 2) * (y - μ₂) ^ 2) / (2 * (1 - ρ ^ 2) * σ₁ ^ 2)) := by
  rw [bivariateGaussianPDF_def, ProbabilityTheory.bivariateStdGaussianPDF_of_abs_lt_one hρ]
  have hσ₁_ne : σ₁ ≠ 0 := hσ₁.ne'
  have hσ₂_ne : σ₂ ≠ 0 := hσ₂.ne'
  have hρ1 : 1 - ρ ^ 2 ≠ 0 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  rw [div_eq_mul_inv]
  have hpref :
      (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
          Real.exp
            (-(((x - μ₁) / σ₁) ^ 2 - 2 * ρ * ((x - μ₁) / σ₁) * ((y - μ₂) / σ₂) +
              ((y - μ₂) / σ₂) ^ 2) / (2 * (1 - ρ ^ 2))) * (σ₁ * σ₂)⁻¹ =
        ((2 * Real.pi * √(1 - ρ ^ 2))⁻¹ * (σ₁ * σ₂)⁻¹) *
          Real.exp
            (-(((x - μ₁) / σ₁) ^ 2 - 2 * ρ * ((x - μ₁) / σ₁) * ((y - μ₂) / σ₂) +
              ((y - μ₂) / σ₂) ^ 2) / (2 * (1 - ρ ^ 2))) := by
    ring
  rw [hpref]
  congr 1
  · rw [← mul_inv]
    congr 1
    ring
  · congr 1
    field_simp

/-- Nonnegativity of `bivariateGaussianPDF` for `0 ≤ σ₁` and `0 ≤ σ₂`. -/
theorem bivariateGaussianPDF_nonneg (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (ρ x y : ℝ) :
    0 ≤ bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ x y := by
  rw [bivariateGaussianPDF_def]
  exact div_nonneg (ProbabilityTheory.bivariateStdGaussianPDF_nonneg _ _ ρ) (mul_nonneg hσ₁ hσ₂)

/-- `bivariateGaussianPDF` integrates to `1` over `ℝ × ℝ` when `0 < σ₁`, `0 < σ₂`, and
`|ρ| < 1`. -/
theorem integral_bivariateGaussianPDF_eq_one (μ₁ μ₂ : ℝ) {σ₁ σ₂ ρ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (∫ p : ℝ × ℝ, bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ p.1 p.2) = 1 := by
  have hσ₁_ne : σ₁ ≠ 0 := hσ₁.ne'
  have hσ₂_ne : σ₂ ≠ 0 := hσ₂.ne'
  have hint := ProbabilityTheory.integrable_bivariateStdGaussianPDF ρ
  have hmeas : Measurable
      (fun p : ℝ × ℝ ↦ bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ p.1 p.2) := by
    simp only [bivariateGaussianPDF_def]
    fun_prop
  have h1Sub : 0 < 1 - ρ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  let vρ : NNReal := ⟨1 - ρ ^ 2, h1Sub.le⟩
  have hvρ : vρ ≠ 0 := by
    intro h
    have : (vρ : ℝ) = 0 := congrArg NNReal.toReal h
    exact h1Sub.ne' this
  have hsub : ∀ a y : ℝ,
      ProbabilityTheory.gaussianPDFReal (ρ * a)
        (⟨1 - ρ ^ 2, h1Sub.le⟩ : NNReal) y =
        ProbabilityTheory.gaussianPDFReal (ρ * a) vρ y := fun _ _ ↦ rfl
  have hscale :
      Integrable (fun p : ℝ × ℝ ↦ bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ p.1 p.2) volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · simp only [bivariateGaussianPDF_def, div_eq_mul_inv]
      have h1 :
          Integrable
            (fun y : ℝ ↦
              ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) * σ₁⁻¹) ((y - μ₂) * σ₂⁻¹) ρ)
            volume := by
        have hy :
            Integrable (fun v : ℝ ↦
              ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) * σ₁⁻¹) v ρ) volume := by
          simp_rw [ProbabilityTheory.bivariateStdGaussianPDF_eq_conditional_mul
            ((x - μ₁) * σ₁⁻¹) _ hρ]
          exact (ProbabilityTheory.integrable_gaussianPDFReal _ _).const_mul _
        have hmul :
            Integrable (fun y : ℝ ↦
              ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) * σ₁⁻¹) (σ₂⁻¹ * y) ρ) volume :=
          MeasureTheory.Integrable.comp_mul_left' hy (inv_ne_zero hσ₂_ne)
        have hsuby := hmul.comp_sub_right μ₂
        simpa [mul_comm _ σ₂⁻¹] using hsuby
      exact h1.mul_const (σ₁ * σ₂)⁻¹
    · have hrow :
          (fun x : ℝ ↦ ∫ y : ℝ, ‖bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ x y‖) =
            fun x : ℝ ↦
              (σ₁ * σ₂)⁻¹ * (σ₂ * ∫ v : ℝ,
                ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) v ρ) := by
        ext x
        simp_rw [Real.norm_of_nonneg (bivariateGaussianPDF_nonneg μ₁ μ₂ hσ₁.le hσ₂.le ρ x _),
          bivariateGaussianPDF_def, div_eq_mul_inv, mul_comm _ (σ₁ * σ₂)⁻¹,
          MeasureTheory.integral_const_mul]
        congr 1
        simp_rw [mul_comm _ σ₂⁻¹]
        have htr := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun y ↦ ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) * σ₁⁻¹) (σ₂⁻¹ * y) ρ) μ₂
        have hsc := MeasureTheory.Measure.integral_comp_mul_left
          (fun v ↦ ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) * σ₁⁻¹) v ρ) σ₂⁻¹
        rw [htr, hsc]
        simp [inv_inv, abs_of_pos hσ₂]
      rw [hrow]
      have hint_v :
          ∀ x : ℝ,
            (∫ v : ℝ, ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) v ρ) =
              ProbabilityTheory.gaussianPDFReal 0 1 ((x - μ₁) / σ₁) := by
        intro x
        simp_rw [ProbabilityTheory.bivariateStdGaussianPDF_eq_conditional_mul
          ((x - μ₁) / σ₁) _ hρ, hsub ((x - μ₁) / σ₁), MeasureTheory.integral_const_mul]
        rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hvρ, mul_one]
      have hrow_eq :
          (fun x : ℝ ↦ (σ₁ * σ₂)⁻¹ * (σ₂ * ∫ v : ℝ,
            ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) v ρ)) =
            fun x : ℝ ↦
              (σ₁ * σ₂)⁻¹ * (σ₂ * ProbabilityTheory.gaussianPDFReal 0 1 ((x - μ₁) / σ₁)) := by
        ext x
        rw [hint_v x]
      rw [hrow_eq]
      have hg :
          Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 ((x - μ₁) / σ₁))
            volume := by
        have hmul :
            Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (σ₁⁻¹ * x)) volume :=
          MeasureTheory.Integrable.comp_mul_left'
            (ProbabilityTheory.integrable_gaussianPDFReal 0 1) (inv_ne_zero hσ₁_ne)
        simpa [div_eq_mul_inv, mul_comm _ σ₁⁻¹] using hmul.comp_sub_right μ₁
      exact (hg.const_mul σ₂).const_mul (σ₁ * σ₂)⁻¹
  calc
    (∫ p : ℝ × ℝ, bivariateGaussianPDF μ₁ μ₂ σ₁ σ₂ ρ p.1 p.2)
      = ∫ x : ℝ, ∫ y : ℝ,
          ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) ((y - μ₂) / σ₂) ρ /
            (σ₁ * σ₂) := by
          rw [Measure.volume_eq_prod, integral_prod _ (by
            rw [← Measure.volume_eq_prod]
            exact hscale)]
          simp [bivariateGaussianPDF_def]
    _ = (σ₁ * σ₂)⁻¹ *
          ∫ x : ℝ, ∫ y : ℝ,
            ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) ((y - μ₂) / σ₂) ρ := by
          simp_rw [div_eq_mul_inv, mul_comm _ (σ₁ * σ₂)⁻¹, MeasureTheory.integral_const_mul]
    _ = (σ₁ * σ₂)⁻¹ *
          (σ₁ * (σ₂ * ∫ u : ℝ, ∫ v : ℝ,
            ProbabilityTheory.bivariateStdGaussianPDF u v ρ)) := by
          congr 1
          have hx :
              (∫ x : ℝ, ∫ y : ℝ,
                ProbabilityTheory.bivariateStdGaussianPDF ((x - μ₁) / σ₁) ((y - μ₂) / σ₂) ρ) =
                σ₁ * ∫ u : ℝ, ∫ y : ℝ,
                  ProbabilityTheory.bivariateStdGaussianPDF u ((y - μ₂) / σ₂) ρ := by
            simp_rw [div_eq_mul_inv, mul_comm (_ - μ₁) σ₁⁻¹]
            have htr := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
              (fun x ↦ ∫ y : ℝ,
                ProbabilityTheory.bivariateStdGaussianPDF (σ₁⁻¹ * x) ((y - μ₂) * σ₂⁻¹) ρ) μ₁
            have hsc := MeasureTheory.Measure.integral_comp_mul_left
              (fun u ↦ ∫ y : ℝ,
                ProbabilityTheory.bivariateStdGaussianPDF u ((y - μ₂) * σ₂⁻¹) ρ) σ₁⁻¹
            rw [htr, hsc]
            simp [inv_inv, abs_of_pos hσ₁]
          rw [hx]
          congr 1
          have hy_int :
              (∫ u : ℝ, ∫ y : ℝ,
                ProbabilityTheory.bivariateStdGaussianPDF u ((y - μ₂) / σ₂) ρ) =
                ∫ u : ℝ, σ₂ * ∫ v : ℝ,
                  ProbabilityTheory.bivariateStdGaussianPDF u v ρ := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
            have htr := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
              (fun y ↦ ProbabilityTheory.bivariateStdGaussianPDF u (σ₂⁻¹ * y) ρ) μ₂
            have hsc := MeasureTheory.Measure.integral_comp_mul_left
              (fun v ↦ ProbabilityTheory.bivariateStdGaussianPDF u v ρ) σ₂⁻¹
            have hdiv : ∀ y : ℝ, (y - μ₂) / σ₂ = σ₂⁻¹ * (y - μ₂) := fun y ↦ by
              rw [div_eq_mul_inv, mul_comm]
            simp_rw [hdiv]
            rw [htr, hsc]
            simp [inv_inv, abs_of_pos hσ₂]
          rw [hy_int, MeasureTheory.integral_const_mul]
    _ = ∫ p : ℝ × ℝ, ProbabilityTheory.bivariateStdGaussianPDF p.1 p.2 ρ := by
          rw [Measure.volume_eq_prod, integral_prod _ (by
            rw [← Measure.volume_eq_prod]
            exact hint)]
          field_simp
    _ = 1 := ProbabilityTheory.integral_bivariateStdGaussianPDF_eq_one hρ

/-! ### 2. Swap and Annuity Algebraic Decompositions -/

/-- Normalized annuity ratio identity (Section 1, Eq. (6)): if `A_{ex,e} = A_{ex,s} + A_{s,e}` and
`A_{s,e} ≠ 0`, then `A_{ex,e} / A_{s,e} - A_{ex,s} / A_{s,e} = 1`. -/
theorem annuity_ratio_sub_eq_one {A_ex_e A_ex_s A_s_e : ℝ}
    (hadd : A_ex_e = A_ex_s + A_s_e) (hne : A_s_e ≠ 0) :
    A_ex_e / A_s_e - A_ex_s / A_s_e = 1 := by
  rw [hadd]
  field_simp
  ring

/-- Forward-starting swap par rate decomposition (Section 3, Eq. (26) and Section 4, Eq. (34)): if
`A_{s,e} * R_{s,e} = A_{ex,e} * R_{ex,e} - A_{ex,s} * R_{ex,s}` and `A_{s,e} ≠ 0`, then
`R_{s,e} = (A_{ex,e} / A_{s,e}) * R_{ex,e} - (A_{ex,s} / A_{s,e}) * R_{ex,s}`. -/
theorem forwardSwapRate_eq {A_ex_e A_ex_s A_s_e R_ex_e R_ex_s R_s_e : ℝ}
    (hswap : A_s_e * R_s_e = A_ex_e * R_ex_e - A_ex_s * R_ex_s) (hne : A_s_e ≠ 0) :
    R_s_e = (A_ex_e / A_s_e) * R_ex_e - (A_ex_s / A_s_e) * R_ex_s := by
  have h1 : R_s_e = (A_ex_e * R_ex_e - A_ex_s * R_ex_s) / A_s_e := by
    rw [← hswap]
    field_simp
  rw [h1]
  ring

/-- Struck forward swap excess rate identity (Section 1, Eq. (1)):
`R_{s,e} - K = (A_{ex,e} / A_{s,e}) * (R_{ex,e} - K) - (A_{ex,s} / A_{s,e}) * (R_{ex,s} - K)`. -/
theorem forwardSwapRate_sub_strike_eq {A_ex_e A_ex_s A_s_e R_ex_e R_ex_s R_s_e K : ℝ}
    (hadd : A_ex_e = A_ex_s + A_s_e)
    (hswap : A_s_e * R_s_e = A_ex_e * R_ex_e - A_ex_s * R_ex_s)
    (hne : A_s_e ≠ 0) :
    R_s_e - K = (A_ex_e / A_s_e) * (R_ex_e - K) - (A_ex_s / A_s_e) * (R_ex_s - K) := by
  rw [forwardSwapRate_eq hswap hne, hadd]
  field_simp
  ring

/-- Midcurve swaption payoff identity (Section 1, Eq. (1)): decomposing the forward-starting swap
into long minus short swaps expresses `swaptionPayoff ω K R_{s,e}` as a basket payoff in
`R_{ex,e}` and `R_{ex,s}`. -/
theorem midcurvePayoff_eq {A_ex_e A_ex_s A_s_e R_ex_e R_ex_s R_s_e K ω : ℝ}
    (hadd : A_ex_e = A_ex_s + A_s_e)
    (hswap : A_s_e * R_s_e = A_ex_e * R_ex_e - A_ex_s * R_ex_s)
    (hne : A_s_e ≠ 0) :
    swaptionPayoff ω K R_s_e =
      max (ω * ((A_ex_e / A_s_e) * (R_ex_e - K) - (A_ex_s / A_s_e) * (R_ex_s - K))) 0 := by
  simp only [swaptionPayoff_apply, forwardSwapRate_sub_strike_eq hadd hswap hne]

/-! ### 3. Annuity Numeraire Change and Theorem 1 -/

/-- Probability measure induced by a nonnegative unit-expectation Radon-Nikodym density `Z`
(such as the normalized numeraire ratio `(A_1(T) / A_1(t)) / (A_0(T) / A_0(t))`). -/
@[nolint defsWithUnderscore]
noncomputable def numeraireMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))

/-- Definitional unfolding of `numeraireMeasure`. -/
theorem numeraireMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) :
    numeraireMeasure P Z = P.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) := by
  with_unfolding_all rfl

/-- When `Z ≥ 0` a.e. and `∫ ω, Z ω ∂P = 1`, `numeraireMeasure P Z` is a probability measure. -/
theorem isProbabilityMeasure_numeraireMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Z : Ω → ℝ}
    (hZ_nonneg : 0 ≤ᵐ[P] Z) (hZ_int : Integrable Z P) (hZ_one : ∫ ω, Z ω ∂P = 1) :
    IsProbabilityMeasure (numeraireMeasure P Z) := by
  refine ⟨?_⟩
  rw [numeraireMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nonneg, hZ_one, ENNReal.ofReal_one]

/-- The Radon-Nikodym derivative of `numeraireMeasure P Z` with respect to `P` equals
`ENNReal.ofReal ∘ Z` almost everywhere when `Z` is measurable. -/
theorem rnDeriv_numeraireMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SigmaFinite P] {Z : Ω → ℝ} (hZ_meas : Measurable Z) :
    (numeraireMeasure P Z).rnDeriv P =ᵐ[P] fun ω ↦ ENNReal.ofReal (Z ω) :=
  Measure.rnDeriv_withDensity P (ENNReal.measurable_ofReal.comp hZ_meas)

/-- **Theorem 1 (Section 1)**:
Under the assumption of deterministic annuity ratios `A_{ex,e} / A_{s,e} = a` and
`A_{ex,s} / A_{s,e} = b` almost surely, where `a = A_{ex,e}(t) / A_{s,e}(t)` and
`b = A_{ex,s}(t) / A_{s,e}(t)` are the initial ratios (Section 1, Eq. (2)), the numeraire-change
Radon-Nikodym densities `(A_{ex,e}/A_{ex,e}(t)) / (A_{s,e}/A_{s,e}(t))` and
`(A_{ex,s}/A_{ex,s}(t)) / (A_{s,e}/A_{s,e}(t))` equal `1` almost surely, so the swap annuity
measures coincide with the forward-starting swap annuity measure `P` and preserve all swap rate
distributions. -/
theorem rnDeriv_eq_one_of_deterministic_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    {A_ex_e A_ex_s A_s_e : Ω → ℝ} {a₀_ex_e a₀_ex_s a₀_s_e : ℝ}
    (ha₀_ex_e : a₀_ex_e ≠ 0) (ha₀_ex_s : a₀_ex_s ≠ 0) (ha₀_s_e : a₀_s_e ≠ 0)
    (hdet_e : ∀ᵐ ω ∂P, A_ex_e ω / A_s_e ω = a₀_ex_e / a₀_s_e)
    (hdet_s : ∀ᵐ ω ∂P, A_ex_s ω / A_s_e ω = a₀_ex_s / a₀_s_e) :
    let Z_e := fun ω ↦ (A_ex_e ω / a₀_ex_e) / (A_s_e ω / a₀_s_e)
    let Z_s := fun ω ↦ (A_ex_s ω / a₀_ex_s) / (A_s_e ω / a₀_s_e)
    (∀ᵐ ω ∂P, Z_e ω = 1) ∧
    (∀ᵐ ω ∂P, Z_s ω = 1) ∧
    numeraireMeasure P Z_e = P ∧
    numeraireMeasure P Z_s = P := by
  intro Z_e Z_s
  have hZe : ∀ᵐ ω ∂P, Z_e ω = 1 := by
    filter_upwards [hdet_e] with ω hω
    dsimp [Z_e]
    have h1 : (A_ex_e ω / a₀_ex_e) / (A_s_e ω / a₀_s_e) =
        (A_ex_e ω / A_s_e ω) / (a₀_ex_e / a₀_s_e) := by
      field_simp
    rw [h1, hω, div_self (div_ne_zero ha₀_ex_e ha₀_s_e)]
  have hZs : ∀ᵐ ω ∂P, Z_s ω = 1 := by
    filter_upwards [hdet_s] with ω hω
    dsimp [Z_s]
    have h1 : (A_ex_s ω / a₀_ex_s) / (A_s_e ω / a₀_s_e) =
        (A_ex_s ω / A_s_e ω) / (a₀_ex_s / a₀_s_e) := by
      field_simp
    rw [h1, hω, div_self (div_ne_zero ha₀_ex_s ha₀_s_e)]
  have hme : numeraireMeasure P Z_e = P := by
    rw [numeraireMeasure_def]
    have hae : (fun ω ↦ ENNReal.ofReal (Z_e ω)) =ᵐ[P] 1 := by
      filter_upwards [hZe] with ω hω
      simp [hω]
    rw [withDensity_congr_ae hae, withDensity_one]
  have hms : numeraireMeasure P Z_s = P := by
    rw [numeraireMeasure_def]
    have hae : (fun ω ↦ ENNReal.ofReal (Z_s ω)) =ᵐ[P] 1 := by
      filter_upwards [hZs] with ω hω
      simp [hω]
    rw [withDensity_congr_ae hae, withDensity_one]
  exact ⟨hZe, hZs, hme, hms⟩

/-- Bayes' conditional expectation formula under numeraire change (Section 4, proof of Theorem 8,
Eq. (44)): if `Q = numeraireMeasure P Z` where `Z = (N_1 / n_1) / (N_0 / n_0)` is positive and
integrable, then for any integrable `Y / N_0` (under `P`) and `Y / N_1` (under `Q`),
`Z * Q[Y / N_1 | m] =ᵐ[P] (n_0 / n_1) • P[Y / N_0 | m]`. -/
theorem condExp_numeraireMeasure {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [SigmaFinite (P.trim hm)]
    {N₀ N₁ Y : Ω → ℝ} {n₀ n₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hN₀_meas : Measurable[m] N₀) (hN₁_meas : Measurable[m] N₁)
    (hN₀_pos : ∀ ω, 0 < N₀ ω) (hN₁_pos : ∀ ω, 0 < N₁ ω)
    (hZ_int : Integrable (fun ω ↦ (N₁ ω / n₁) / (N₀ ω / n₀)) P)
    (hY₀_int : Integrable (fun ω ↦ Y ω / N₀ ω) P)
    (hY₁_int : Integrable (fun ω ↦ Y ω / N₁ ω)
      (numeraireMeasure P (fun ω ↦ (N₁ ω / n₁) / (N₀ ω / n₀))))
    (hZce_int : Integrable
      (fun ω ↦ ((N₁ ω / n₁) / (N₀ ω / n₀)) *
        (numeraireMeasure P (fun x ↦ (N₁ x / n₁) / (N₀ x / n₀)))[fun x ↦ Y x / N₁ x | m] ω)
      P) :
    let Z := fun ω ↦ (N₁ ω / n₁) / (N₀ ω / n₀)
    (fun ω ↦ Z ω * (numeraireMeasure P Z)[fun x ↦ Y x / N₁ x | m] ω) =ᵐ[P]
      (n₀ / n₁) • P[fun x ↦ Y x / N₀ x | m] := by
  intro Z
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦
    div_nonneg (div_nonneg (hN₁_pos ω).le hn₁.le) (div_nonneg (hN₀_pos ω).le hn₀.le)
  have hZ_meas_m : Measurable[m] Z :=
    (hN₁_meas.div_const n₁).div (hN₀_meas.div_const n₀)
  have hZ_meas : Measurable Z := hZ_meas_m.mono hm le_rfl
  have hZ_top : ∀ᵐ ω ∂P, ENNReal.ofReal (Z ω) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (numeraireMeasure P Z) := by
    refine ⟨?_⟩
    rw [numeraireMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (Filter.Eventually.of_forall hZ_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hce_meas : StronglyMeasurable[m]
      ((numeraireMeasure P Z)[fun x ↦ Y x / N₁ x | m]) :=
    stronglyMeasurable_condExp
  have hLHS_meas : StronglyMeasurable[m]
      (fun ω ↦ Z ω * (numeraireMeasure P Z)[fun x ↦ Y x / N₁ x | m] ω) :=
    hZ_meas_m.stronglyMeasurable.mul hce_meas
  have hpoint : ∀ ω, Z ω * (Y ω / N₁ ω) = (n₀ / n₁) * (Y ω / N₀ ω) := by
    intro ω
    dsimp [Z]
    have hN₀_ne : N₀ ω ≠ 0 := (hN₀_pos ω).ne'
    have hN₁_ne : N₁ ω ≠ 0 := (hN₁_pos ω).ne'
    have hn₀_ne : n₀ ≠ 0 := hn₀.ne'
    have hn₁_ne : n₁ ≠ 0 := hn₁.ne'
    field_simp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hY₀_int.const_mul (n₀ / n₁))
    (fun s _ _ ↦ hZce_int.integrableOn)
    (fun s hs _ ↦ ?_) hLHS_meas.aestronglyMeasurable).trans ?_
  · have hm' : MeasurableSet s := hm s hs
    have hZ_top_s : ∀ᵐ ω ∂P.restrict s, ENNReal.ofReal (Z ω) < ⊤ :=
      ae_restrict_of_ae hZ_top
    have hLHS_eq :
        ∫ ω in s, Z ω * (numeraireMeasure P Z)[fun x ↦ Y x / N₁ x | m] ω ∂P =
          ∫ ω in s, (numeraireMeasure P Z)[fun x ↦ Y x / N₁ x | m] ω
            ∂(numeraireMeasure P Z) := by
      rw [numeraireMeasure_def,
        setIntegral_withDensity_eq_setIntegral_toReal_smul
          (f := fun ω ↦ ENNReal.ofReal (Z ω))
          (ENNReal.measurable_ofReal.comp hZ_meas) hZ_top_s _ hm']
      refine setIntegral_congr_fun hm' fun ω _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hZ_nonneg ω)]
    rw [hLHS_eq, setIntegral_condExp hm hY₁_int hs, numeraireMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul
        (f := fun ω ↦ ENNReal.ofReal (Z ω))
        (ENNReal.measurable_ofReal.comp hZ_meas) hZ_top_s _ hm']
    have hRHS_eq :
        ∫ ω in s, (ENNReal.ofReal (Z ω)).toReal • (Y ω / N₁ ω) ∂P =
          ∫ ω in s, (n₀ / n₁) * (Y ω / N₀ ω) ∂P := by
      refine setIntegral_congr_fun hm' fun ω _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hZ_nonneg ω), hpoint ω]
    rw [hRHS_eq]
  · have hsmul : (fun x ↦ (n₀ / n₁) * (Y x / N₀ x)) = (n₀ / n₁) • fun x ↦ Y x / N₀ x := by
      ext x
      simp [smul_eq_mul]
    rw [hsmul]
    exact condExp_smul (n₀ / n₁) (fun x ↦ Y x / N₀ x) m

/-- Direct `m`-measurable numeraire-change identity (Section 4, proof of Theorem 8, Eq. (44)):
when `Y` is `m`-measurable, `P[Y / N_0 | m] =ᵐ[P] (n_1 / n_0) * Z * (Y / N_1)` where
`Z = (N_1 / n_1) / (N_0 / n_0)`. -/
theorem condExp_div_numeraire_of_measurable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure[mΩ] Ω) [SigmaFinite (P.trim hm)]
    {N₀ N₁ Y : Ω → ℝ} {n₀ n₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (hN₀_meas : Measurable[m] N₀) (hY_meas : Measurable[m] Y)
    (hN₀_pos : ∀ ω, 0 < N₀ ω) (hN₁_pos : ∀ ω, 0 < N₁ ω)
    (hY₀_int : Integrable (fun ω ↦ Y ω / N₀ ω) P) :
    P[fun ω ↦ Y ω / N₀ ω | m] =ᵐ[P]
      fun ω ↦ (n₁ / n₀) * (((N₁ ω / n₁) / (N₀ ω / n₀)) * (Y ω / N₁ ω)) := by
  have hmeas : StronglyMeasurable[m] (fun ω ↦ Y ω / N₀ ω) :=
    (hY_meas.div hN₀_meas).stronglyMeasurable
  refine Filter.EventuallyEq.trans
    (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hmeas hY₀_int))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hN₀_ne : N₀ ω ≠ 0 := (hN₀_pos ω).ne'
  have hN₁_ne : N₁ ω ≠ 0 := (hN₁_pos ω).ne'
  have hn₀_ne : n₀ ≠ 0 := hn₀.ne'
  have hn₁_ne : n₁ ≠ 0 := hn₁.ne'
  field_simp

end

end Papers.arxiv_2510_15984
