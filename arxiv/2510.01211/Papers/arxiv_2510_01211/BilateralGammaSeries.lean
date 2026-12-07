module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.BilateralGamma

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.WhittakerConnection
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Bilateral Gamma Option Pricing: Series Expansions and ATM Formulas

Formalization of Section 5.3 (`sections/6_particular_cases.tex`, lines 180–372) of Agazzotti and
Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms:

- **Coefficients and hypergeometric tail** (`bgCoeffOne`, `bgCoeffTwo`, `bgCoeff`, `bgHyperH`):
  `\eqref{eq:bg-series-coefficients}` (line 185) and `\eqref{eq:h_function}` (line 194), including
  the corrected maturity factor $T$ in $x_2^{-n - 2 \underline{\alpha} T}$, together with the
  half-line BG density integrals `integral_Iio_bgDensity_eq_bgHyperH` and
  `integral_Ioi_bgDensity_eq_one_sub_bgHyperH`.
- **Proposition 5.2** (`\label{prop:series-digital-BG}`, `\eqref{eq:bg-series-digital}`):
  `hasSum_bgCNPrice_series`, `bgCNPrice_eq_tsum`, `hasSum_bgANPrice_series`, and
  `bgANPrice_eq_tsum` under Standing Assumption 2 ($\lambda_+ > 1$) and the exact non-resonance
  hypotheses $\alpha_+ T \notin \mathbb{N}_{\ge 1}$ and
  $2 \underline{\alpha} T \notin \mathbb{N}_{\ge 1}$.
- **Remark 8**: `bgCNPrice_atm`, `bgANPrice_atm`, and `bgEURPrice_atm`
  with $e^{-\zeta_{\mathrm{BG}} T}$.

Appendix C, compiled source discrepancy witnesses, and the joint
domain witness live in `Papers/arxiv_2510_01211/BilateralGammaATM.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Part 1: `\eqref{eq:bg-series-coefficients}`, `\eqref{eq:h_function}`, and Esscher Tilting -/

/-- First series coefficient $c_n^{\mathrm{BG},(1)}(x_1; x_2)$
(`\eqref{eq:bg-series-coefficients}`, line 185 of `sections/6_particular_cases.tex`, restoring the
missing maturity factor $T$ in $x_2^{-n - 2\underline{\alpha} T}$). -/
def bgCoeffOne (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (1 - 2 * bgAlphaUnder αPos αNeg * T - n) * Real.Gamma (αNeg * T + n) *
    bgLamUnder lamPos lamNeg ^ ((n : ℝ) + bgAlphaUnder αPos αNeg * T) *
    x₂ ^ (-(n : ℝ) - 2 * bgAlphaUnder αPos αNeg * T) *
    Real.analyticLowerGamma ((n : ℝ) + 2 * bgAlphaUnder αPos αNeg * T) (-x₁ * x₂)

theorem bgCoeffOne_def (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) :
    bgCoeffOne αPos αNeg lamPos lamNeg T x₁ x₂ n =
      Real.Gamma (1 - 2 * bgAlphaUnder αPos αNeg * T - n) * Real.Gamma (αNeg * T + n) *
        bgLamUnder lamPos lamNeg ^ ((n : ℝ) + bgAlphaUnder αPos αNeg * T) *
        x₂ ^ (-(n : ℝ) - 2 * bgAlphaUnder αPos αNeg * T) *
        Real.analyticLowerGamma ((n : ℝ) + 2 * bgAlphaUnder αPos αNeg * T) (-x₁ * x₂) := by
  delta bgCoeffOne; rfl

/-- Second series coefficient $c_n^{\mathrm{BG},(2)}(x_1; x_2)$
(`\eqref{eq:bg-series-coefficients}`, line 185 of `sections/6_particular_cases.tex`). -/
def bgCoeffTwo (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (-αPos * T + 1 + n) * Real.Gamma (2 * bgAlphaUnder αPos αNeg * T - 1 - n) *
    bgLamUnder lamPos lamNeg ^ (-bgAlphaUnder αPos αNeg * T + 1 + n) *
    x₂ ^ (-1 - (n : ℝ)) * Real.analyticLowerGamma ((n : ℝ) + 1) (-x₁ * x₂)

theorem bgCoeffTwo_def (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) :
    bgCoeffTwo αPos αNeg lamPos lamNeg T x₁ x₂ n =
      Real.Gamma (-αPos * T + 1 + n) * Real.Gamma (2 * bgAlphaUnder αPos αNeg * T - 1 - n) *
        bgLamUnder lamPos lamNeg ^ (-bgAlphaUnder αPos αNeg * T + 1 + n) *
        x₂ ^ (-1 - (n : ℝ)) * Real.analyticLowerGamma ((n : ℝ) + 1) (-x₁ * x₂) := by
  delta bgCoeffTwo; rfl

/-- Combined Bilateral Gamma series coefficient
$c_n^{\mathrm{BG}}(x_1; x_2) = c_n^{\mathrm{BG},(1)}(x_1; x_2) + c_n^{\mathrm{BG},(2)}(x_1; x_2)$
(`\eqref{eq:bg-series-coefficients}`, line 185 of `sections/6_particular_cases.tex`). -/
def bgCoeff (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) : ℝ :=
  bgCoeffOne αPos αNeg lamPos lamNeg T x₁ x₂ n +
    bgCoeffTwo αPos αNeg lamPos lamNeg T x₁ x₂ n

theorem bgCoeff_def (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) :
    bgCoeff αPos αNeg lamPos lamNeg T x₁ x₂ n =
      bgCoeffOne αPos αNeg lamPos lamNeg T x₁ x₂ n +
        bgCoeffTwo αPos αNeg lamPos lamNeg T x₁ x₂ n := by
  delta bgCoeff; rfl

@[simp, grind =] theorem bgCoeffOne_zero_left (αPos αNeg lamPos lamNeg T x₂ : ℝ) (n : ℕ) :
    bgCoeffOne αPos αNeg lamPos lamNeg T 0 x₂ n = 0 := by
  simp [bgCoeffOne_def]

@[simp, grind =] theorem bgCoeffTwo_zero_left (αPos αNeg lamPos lamNeg T x₂ : ℝ) (n : ℕ) :
    bgCoeffTwo αPos αNeg lamPos lamNeg T 0 x₂ n = 0 := by
  simp [bgCoeffTwo_def]

@[simp, grind =] theorem bgCoeff_zero_left (αPos αNeg lamPos lamNeg T x₂ : ℝ) (n : ℕ) :
    bgCoeff αPos αNeg lamPos lamNeg T 0 x₂ n = 0 := by
  simp [bgCoeff_def]

/-- Hypergeometric tail function $h(x)$ (`\eqref{eq:h_function}`, line 194 of
`sections/6_particular_cases.tex`). -/
def bgHyperH (αPos lamPos αNeg lamNeg T x : ℝ) : ℝ :=
  (lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T) *
      Real.Gamma (2 * bgAlphaUnder αPos αNeg * T) /
      (bgLamUnder lamPos lamNeg ^ (2 * bgAlphaUnder αPos αNeg * T) *
        Real.Gamma (1 + αPos * T) * Real.Gamma (αNeg * T))) *
    ordinaryHypergeometric (2 * bgAlphaUnder αPos αNeg * T) 1 (1 + αPos * T)
      (x / bgLamUnder lamPos lamNeg)

theorem bgHyperH_def (αPos lamPos αNeg lamNeg T x : ℝ) :
    bgHyperH αPos lamPos αNeg lamNeg T x =
      (lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T) *
          Real.Gamma (2 * bgAlphaUnder αPos αNeg * T) /
          (bgLamUnder lamPos lamNeg ^ (2 * bgAlphaUnder αPos αNeg * T) *
            Real.Gamma (1 + αPos * T) * Real.Gamma (αNeg * T))) *
        ordinaryHypergeometric (2 * bgAlphaUnder αPos αNeg * T) 1 (1 + αPos * T)
          (x / bgLamUnder lamPos lamNeg) := by
  delta bgHyperH; rfl

private lemma bgCoeff_shift_lam (αPos αNeg lamPos lamNeg T x₁ x₂ : ℝ) (n : ℕ) :
    bgCoeff αPos αNeg (lamPos - 1) (lamNeg + 1) T x₁ x₂ n =
      bgCoeff αPos αNeg lamPos lamNeg T x₁ x₂ n := by
  simp only [bgCoeff_def, bgCoeffOne_def, bgCoeffTwo_def, bgLamUnder_def]
  rw [show lamPos - 1 + (lamNeg + 1) = lamPos + lamNeg by ring]

theorem bgHyperH_mul_time (αPos lamPos αNeg lamNeg T x : ℝ) :
    bgHyperH (αPos * T) lamPos (αNeg * T) lamNeg 1 x =
      bgHyperH αPos lamPos αNeg lamNeg T x := by
  simp only [bgHyperH_def, mul_one, bgAlphaUnder_mul_time, mul_assoc]

private lemma exp_neg_bgCompensator_mul_rpow {αPos lamPos αNeg lamNeg T : ℝ}
    (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) :
    Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) *
        ((lamPos - 1) ^ (αPos * T) * (lamNeg + 1) ^ (αNeg * T)) =
      lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T) := by
  have hp0 : 0 < lamPos := zero_lt_one.trans hlamPos
  have hpm1 : 0 < lamPos - 1 := sub_pos.mpr hlamPos
  have hln1 : 0 < lamNeg + 1 := by linarith
  have hp : 0 < lamPos / (lamPos - 1) := div_pos hp0 hpm1
  have hn : 0 < lamNeg / (lamNeg + 1) := div_pos hlamNeg hln1
  rw [show -bgCompensator αPos lamPos αNeg lamNeg * T =
      -(bgCompensator αPos lamPos αNeg lamNeg * T) by ring,
    ← bgCompensator_mul_time hlamPos hlamNeg, bgCompensator_def, neg_neg,
    Real.exp_log (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hn _)),
    Real.div_rpow hp0.le hpm1.le, Real.div_rpow hlamNeg.le hln1.le]
  field_simp [(Real.rpow_pos_of_pos hpm1 _).ne', (Real.rpow_pos_of_pos hln1 _).ne']

private lemma exp_neg_bgCompensator_mul_bgMultiplier {αPos lamPos αNeg lamNeg T : ℝ}
    (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) :
    Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) *
        bgMultiplier αPos (lamPos - 1) αNeg (lamNeg + 1) T =
      bgMultiplier αPos lamPos αNeg lamNeg T := by
  simp only [bgMultiplier_def, bgLamUnder_def]
  rw [show lamPos - 1 + (lamNeg + 1) = lamPos + lamNeg by ring, mul_div_assoc',
    exp_neg_bgCompensator_mul_rpow hlamPos hlamNeg]

private lemma exp_neg_bgCompensator_mul_bgHyperH {αPos lamPos αNeg lamNeg T x : ℝ}
    (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) :
    Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) *
        bgHyperH αPos (lamPos - 1) αNeg (lamNeg + 1) T x =
      bgHyperH αPos lamPos αNeg lamNeg T x := by
  simp only [bgHyperH_def, bgLamUnder_def]
  rw [show lamPos - 1 + (lamNeg + 1) = lamPos + lamNeg by ring]
  have hpow := exp_neg_bgCompensator_mul_rpow (αPos := αPos) (αNeg := αNeg) (T := T)
    hlamPos hlamNeg
  linear_combination (Real.Gamma (2 * bgAlphaUnder αPos αNeg * T) /
    ((lamPos + lamNeg) ^ (2 * bgAlphaUnder αPos αNeg * T) *
      Real.Gamma (1 + αPos * T) * Real.Gamma (αNeg * T)) *
    ordinaryHypergeometric (2 * bgAlphaUnder αPos αNeg * T) 1 (1 + αPos * T)
      (x / (lamPos + lamNeg))) * hpow

/-- Esscher exponential tilting for the Bilateral Gamma density across all $x \in \mathbb{R}$. -/
theorem exp_mul_bgDensity_eq {αPos lamPos αNeg lamNeg T : ℝ} (hαPos : 0 < αPos)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T) (x : ℝ) :
    Real.exp x * tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x =
      Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) *
        tsDensity (αPos * T) 0 (lamPos - 1) (αNeg * T) 0 (lamNeg + 1) x := by
  have hA : 0 < αPos * T := mul_pos hαPos hT
  have hB : 0 < αNeg * T := mul_pos hαNeg hT
  have hp0 : 0 < lamPos := zero_lt_one.trans hlamPos
  have hpm1 : 0 < lamPos - 1 := sub_pos.mpr hlamPos
  have hln1 : 0 < lamNeg + 1 := by linarith
  rw [tsDensity_eq_integral_Ioi hA le_rfl zero_lt_one hp0 hB le_rfl zero_lt_one hlamNeg x,
    tsDensity_eq_integral_Ioi hA le_rfl zero_lt_one hpm1 hB le_rfl zero_lt_one hln1 x,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  simp only [tsPlusDensity_zero_beta]
  rcases lt_or_ge (x + y) 0 with hxy | hxy
  · have h0a : gammaPDFReal (αPos * T) lamPos (x + y) = 0 := by
      rw [← tsPlusDensity_zero_beta]
      exact tsPlusDensity_eq_zero_of_neg hA le_rfl zero_lt_one hp0 hxy
    have h0b : gammaPDFReal (αPos * T) (lamPos - 1) (x + y) = 0 := by
      rw [← tsPlusDensity_zero_beta]
      exact tsPlusDensity_eq_zero_of_neg hA le_rfl zero_lt_one hpm1 hxy
    rw [h0a, h0b]; ring
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hxy,
      TauCeti.Probability.gammaPDFReal_of_nonneg hy.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hxy,
      TauCeti.Probability.gammaPDFReal_of_nonneg hy.le]
    have hfac := exp_neg_bgCompensator_mul_rpow (αPos := αPos) (αNeg := αNeg) (T := T)
      hlamPos hlamNeg
    have hexp : Real.exp x * Real.exp (-(lamPos * (x + y))) * Real.exp (-(lamNeg * y)) =
        Real.exp (-((lamPos - 1) * (x + y))) * Real.exp (-((lamNeg + 1) * y)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = (lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T)) /
            (Real.Gamma (αPos * T) * Real.Gamma (αNeg * T)) *
            ((x + y) ^ (αPos * T - 1) * y ^ (αNeg * T - 1)) *
            (Real.exp x * Real.exp (-(lamPos * (x + y))) * Real.exp (-(lamNeg * y))) := by ring
      _ = _ := by rw [← hfac, hexp]; ring

/-! ### Part 2: Half-Line BG Density Integrals (`bgHyperH`) -/

private lemma bg_unit_Ioo_scaling {A lamPos y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo 0 y, x ^ (A - 1) * Real.exp (-(lamPos * x)) =
      y ^ A * ∫ u in Ioo 0 1, u ^ (A - 1) * Real.exp (-(lamPos * u * y)) := by
  have him : (fun u : ℝ ↦ y * u) '' Ioo (0 : ℝ) 1 = Ioo 0 y := by
    ext x; constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨mul_pos hy hu0, by nlinarith⟩
    · intro ⟨hx0, hxy⟩
      exact ⟨x / y, ⟨div_pos hx0 hy, (div_lt_one hy).mpr hxy⟩, mul_div_cancel₀ x hy.ne'⟩
  have hinj : InjOn (fun u : ℝ ↦ y * u) (Ioo 0 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hy.ne' h
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ y * t) y (Ioo 0 1) u := by
    intro u _
    have hd := (hasDerivAt_id u).const_mul y
    rw [mul_one] at hd; exact hd.hasDerivWithinAt
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, abs_of_pos hy, Real.mul_rpow hy.le hu.1.le,
    show y ^ (A - 1) = y ^ A * y⁻¹ by
      rw [show A - 1 = A + (-1) by ring, Real.rpow_add hy, Real.rpow_neg_one]]
  linear_combination (u ^ (A - 1) * Real.exp (-(lamPos * (y * u))) * y ^ A) *
      (mul_inv_cancel₀ hy.ne') +
    (y ^ A * u ^ (A - 1)) * congrArg Real.exp (by ring : -(lamPos * (y * u)) = -(lamPos * u * y))

private lemma integral_Iio_tsDensity_zero_beta_one {A lamPos B lamNeg : ℝ}
    (hA : 0 < A) (hlamPos : 0 < lamPos) (hB : 0 < B) (hlamNeg : 0 < lamNeg) :
    ∫ x in Iio (0 : ℝ), tsDensity A 0 lamPos B 0 lamNeg x =
      bgHyperH A lamPos B lamNeg 1 lamPos := by
  have hlu : 0 < lamPos + lamNeg := add_pos hlamPos hlamNeg
  let μ₁ := ProbabilityTheory.gammaMeasure A lamPos
  let μ₂ := ProbabilityTheory.gammaMeasure B lamNeg
  have hdens : ∫ x in Iio (0 : ℝ), tsDensity A 0 lamPos B 0 lamNeg x =
      (bgMeasure A lamPos B lamNeg).real (Iio 0) := by
    have hwd :=
      tsMeasure_eq_withDensity hA le_rfl zero_lt_one hlamPos hB le_rfl zero_lt_one hlamNeg
    rw [bgMeasure_def, Measure.real_def, hwd, withDensity_apply _ measurableSet_Iio,
      ← integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Iio).mpr (ae_of_all _ fun x _ ↦
          tsDensity_nonneg hA le_rfl zero_lt_one hlamPos hB le_rfl zero_lt_one hlamNeg x))
        (measurable_tsDensity A 0 lamPos B 0 lamNeg).aestronglyMeasurable.restrict]
  have hprob_eq : (bgMeasure A lamPos B lamNeg).real (Iio 0) =
      (lamPos ^ A * lamNeg ^ B / (Real.Gamma A * Real.Gamma B)) *
        ∫ y in Ioi (0 : ℝ), y ^ (B - 1) * Real.exp (-(lamNeg * y)) *
          ∫ x in Ioo 0 y, x ^ (A - 1) * Real.exp (-(lamPos * x)) := by
    have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure hA hlamPos
    have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_gammaMeasure hB hlamNeg
    have : IsProbabilityMeasure (μ₂.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hind_int : Integrable (fun p : ℝ × ℝ ↦ (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ)
        (p.1 + p.2)) (μ₁.prod (μ₂.map Neg.neg)) :=
      Integrable.of_bound ((measurable_const.indicator measurableSet_Iio).comp
        measurable_add).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; unfold Set.indicator; split_ifs <;> norm_num)
    have hmap0 : ∫ x, (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) x
          ∂((μ₁.prod (μ₂.map Neg.neg)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) =
        ∫ p : ℝ × ℝ, (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) (p.1 + p.2)
          ∂(μ₁.prod (μ₂.map Neg.neg)) :=
      integral_map measurable_add.aemeasurable
        (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
    rw [← integral_indicator_one measurableSet_Iio, bgMeasure_eq_gamma_conv hA hlamPos hB hlamNeg,
      Measure.conv, hmap0, integral_prod_symm _ hind_int]
    have hsm : StronglyMeasurable (uncurry fun x y : ℝ ↦
        (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) (x + y)) :=
      ((measurable_const.indicator measurableSet_Iio).comp
        (measurable_fst.add measurable_snd)).stronglyMeasurable
    have hmap : ∫ y, (∫ x, (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) (x + y) ∂μ₁)
          ∂(μ₂.map Neg.neg) =
        ∫ y, (∫ x, (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - y) ∂μ₁) ∂μ₂ :=
      integral_map measurable_neg.aemeasurable
        (hsm.integral_prod_left (μ := μ₁)).aestronglyMeasurable
    rw [hmap, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hB hlamNeg,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hae : (fun x : ℝ ↦ gammaPDFReal A lamPos x *
          (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) (x - y))
        =ᵐ[volume] (Ioo 0 y).indicator (fun x ↦ gammaPDFReal A lamPos x) := by
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 0} = 0)] with x hx0
      rcases lt_or_gt_of_ne hx0 with hx | hx
      · have h0 : gammaPDFReal A lamPos x = 0 := by
          rw [← tsPlusDensity_zero_beta]
          exact tsPlusDensity_eq_zero_of_neg hA le_rfl zero_lt_one hlamPos hx
        rw [h0, zero_mul,
          indicator_of_notMem (show x ∉ Ioo 0 y from fun h ↦ not_lt.mpr hx.le h.1)]
      · by_cases hxy : x < y
        · rw [indicator_of_mem (show x - y ∈ Iio 0 by simp [hxy]), Pi.one_apply, mul_one,
            indicator_of_mem (show x ∈ Ioo 0 y from ⟨hx, hxy⟩)]
        · rw [indicator_of_notMem (show x - y ∉ Iio 0 by simp; linarith), mul_zero,
            indicator_of_notMem (show x ∉ Ioo 0 y from fun h ↦ hxy h.2)]
    rw [TauCeti.Probability.integral_gammaMeasure_eq hA hlamPos]
    simp_rw [smul_eq_mul]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.1.le]]
    simp_rw [mul_assoc (lamPos ^ A / Real.Gamma A), integral_const_mul]; ring
  have hswap : (∫ y in Ioi (0 : ℝ), y ^ (B - 1) * Real.exp (-(lamNeg * y)) *
        ∫ x in Ioo 0 y, x ^ (A - 1) * Real.exp (-(lamPos * x))) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (A - 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (A + B - 1) * Real.exp (-((lamNeg + lamPos * u) * y)) := by
    have hcongr1 : (∫ y in Ioi (0 : ℝ), y ^ (B - 1) * Real.exp (-(lamNeg * y)) *
          ∫ x in Ioo 0 y, x ^ (A - 1) * Real.exp (-(lamPos * x))) =
        ∫ y in Ioi (0 : ℝ), ∫ u in Ioo (0 : ℝ) 1,
          u ^ (A - 1) * (y ^ (A + B - 1) * Real.exp (-((lamNeg + lamPos * u) * y))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [bg_unit_Ioo_scaling hy, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [show y ^ (B - 1) * Real.exp (-(lamNeg * y)) * y ^ A *
          (u ^ (A - 1) * Real.exp (-(lamPos * u * y))) =
          u ^ (A - 1) * (y ^ (A + B - 1) * (Real.exp (-(lamNeg * y)) *
            Real.exp (-(lamPos * u * y)))) by
        rw [show A + B - 1 = (B - 1) + A by ring, Real.rpow_add hy]; ring, ← Real.exp_add]
      congr 3; ring
    have hdom_y : Integrable (fun y : ℝ ↦ y ^ (A + B - 1) * Real.exp (-(lamNeg * y)))
        (volume.restrict (Ioi 0)) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (add_pos hA hB) hlamNeg le_rfl
    have hdom_u : Integrable (fun u : ℝ ↦ u ^ (A - 1)) (volume.restrict (Ioo 0 1)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
    have hfub : Integrable (uncurry fun y u : ℝ ↦
        u ^ (A - 1) * (y ^ (A + B - 1) * Real.exp (-((lamNeg + lamPos * u) * y))))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
      refine (hdom_y.mul_prod hdom_u).mono' (by fun_prop : Measurable (uncurry fun y u : ℝ ↦
        u ^ (A - 1) * (y ^ (A + B - 1) *
          Real.exp (-((lamNeg + lamPos * u) * y))))).aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
        with ⟨y, u⟩ ⟨hy, hu⟩
      rw [uncurry_apply_pair, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
        (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _))), mul_comm _ (u ^ (A - 1))]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy.le _))
        (Real.rpow_nonneg hu.1.le _)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hlamPos (mul_pos hu.1 hy)])
    rw [hcongr1, integral_integral_swap hfub]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ integral_const_mul _ _
  have heuler : (∫ u in Ioo (0 : ℝ) 1, u ^ (A - 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (A + B - 1) * Real.exp (-((lamNeg + lamPos * u) * y))) =
      Real.Gamma (A + B) * (lamPos + lamNeg) ^ (-(A + B)) * (Real.Gamma A / Real.Gamma (1 + A)) *
        ordinaryHypergeometric (A + B) 1 (1 + A) (lamPos / (lamPos + lamNeg)) := by
    have hinner : ∫ u in Ioo (0 : ℝ) 1, u ^ (A - 1) *
          ∫ y in Ioi (0 : ℝ), y ^ (A + B - 1) * Real.exp (-((lamNeg + lamPos * u) * y)) =
        Real.Gamma (A + B) * (lamPos + lamNeg) ^ (-(A + B)) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (A - 1) *
            (1 - (lamPos / (lamPos + lamNeg)) * t) ^ (-(A + B)) := by
      have hcongr2 : (∫ u in Ioo (0 : ℝ) 1, u ^ (A - 1) *
            ∫ y in Ioi (0 : ℝ), y ^ (A + B - 1) * Real.exp (-((lamNeg + lamPos * u) * y))) =
          Real.Gamma (A + B) * (lamPos + lamNeg) ^ (-(A + B)) *
            ∫ u in (0 : ℝ)..1, u ^ (A - 1) *
              (1 - (lamPos / (lamPos + lamNeg)) * (1 - u)) ^ (-(A + B)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u (hu : u ∈ Ioo 0 1) ↦ ?_
        have hrate : 0 < lamNeg + lamPos * u := by nlinarith [hu.1]
        have hbase : 0 < 1 - (lamPos / (lamPos + lamNeg)) * (1 - u) := by
          rw [show 1 - (lamPos / (lamPos + lamNeg)) * (1 - u) =
              (lamNeg + lamPos * u) / (lamPos + lamNeg) by field_simp [hlu.ne']; ring]
          exact div_pos hrate hlu
        rw [Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (add_pos hA hB) hrate,
          show (lamNeg + lamPos * u) ^ (-(A + B)) =
            (lamPos + lamNeg) ^ (-(A + B)) *
              (1 - (lamPos / (lamPos + lamNeg)) * (1 - u)) ^ (-(A + B)) by
            rw [← Real.mul_rpow hlu.le hbase.le]; congr 1; field_simp [hlu.ne']; ring]
        ring
      have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun t ↦ (1 - t) ^ (A - 1) * (1 - (lamPos / (lamPos + lamNeg)) * t) ^ (-(A + B))) 1
      simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
      rw [hcongr2, hsub]
    have hhg := Real.ordinaryHypergeometric_eq_euler_integral (a := 1) (A + B) (c := 1 + A)
      (x := lamPos / (lamPos + lamNeg)) one_pos (by linarith) (by
        rw [abs_of_pos (div_pos hlamPos hlu), div_lt_one hlu]; linarith)
    simp only [sub_self, Real.rpow_zero, one_mul, show 1 + A - 1 = A by ring,
      Real.Gamma_one] at hhg
    rw [ordinaryHypergeometric_symm 1 (A + B) (1 + A) (lamPos / (lamPos + lamNeg))] at hhg
    have hGa : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
    have hG1a : Real.Gamma (1 + A) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hint_eq : ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (A - 1) * (1 - (lamPos / (lamPos + lamNeg)) * t) ^ (-(A + B)) =
        (Real.Gamma A / Real.Gamma (1 + A)) *
          ordinaryHypergeometric (A + B) 1 (1 + A) (lamPos / (lamPos + lamNeg)) := by
      rw [hhg, ← mul_assoc, div_mul_div_cancel₀ hG1a, div_self hGa, one_mul]
    rw [hinner, hint_eq]; ring
  rw [hdens, hprob_eq, hswap, heuler, bgHyperH_def]
  simp only [mul_one, bgAlphaUnder_def, bgLamUnder_def]
  rw [show 2 * ((A + B) / 2) = A + B by ring, Real.rpow_neg hlu.le]
  have hGa : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  have hGb : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
  have hG1a : Real.Gamma (1 + A) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hGa, hGb, hG1a]

/-- Half-line tail integral $\int_{-\infty}^0 f_{\mathrm{BG}}(x)\,\mathrm{d}x = h(\lambda_+)$
(via the Gamma convolution representation and Euler's hypergeometric integral) for all
$\alpha_\pm, \lambda_\pm, T > 0$. -/
theorem integral_Iio_bgDensity_eq_bgHyperH {αPos lamPos αNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    ∫ x in Iio (0 : ℝ), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x =
      bgHyperH αPos lamPos αNeg lamNeg T lamPos := by
  rw [integral_Iio_tsDensity_zero_beta_one (mul_pos hαPos hT) hlamPos (mul_pos hαNeg hT) hlamNeg,
    bgHyperH_mul_time]

/-- Positive-half-line integral $\int_0^\infty f_{\mathrm{BG}}(x)\,\mathrm{d}x = 1 - h(\lambda_+)$
for all $\alpha_\pm, \lambda_\pm, T > 0$. -/
theorem integral_Ioi_bgDensity_eq_one_sub_bgHyperH {αPos lamPos αNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    ∫ x in Ioi (0 : ℝ), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x =
      1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos := by
  have hA : 0 < αPos * T := mul_pos hαPos hT
  have hB : 0 < αNeg * T := mul_pos hαNeg hT
  have : IsProbabilityMeasure (tsMeasure (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg) :=
    isProbabilityMeasure_tsMeasure hA le_rfl zero_lt_one hlamPos hB le_rfl zero_lt_one hlamNeg
  have hint := integrable_tsDensity hA le_rfl zero_lt_one hlamPos hB le_rfl zero_lt_one hlamNeg
  have htot : ∫ x : ℝ, tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x = 1 := by
    simpa using (integral_withDensity_tsDensity hA le_rfl zero_lt_one hlamPos hB le_rfl
      zero_lt_one hlamNeg (fun _ : ℝ ↦ (1 : ℝ))).symm
  have hsplit := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hint
  rw [compl_Ioi, ← setIntegral_congr_set Iio_ae_eq_Iic,
    integral_Iio_bgDensity_eq_bgHyperH hαPos hlamPos hαNeg hlamNeg hT, htot] at hsplit
  linarith

/-! ### Part 3: Proposition 5.2 -/

private lemma Gamma_div_ascPochhammer_eq {z : ℝ} (hz : ∀ k : ℕ, 1 - z + k ≠ 0) (n : ℕ) :
    Real.Gamma z / (ascPochhammer ℝ n).eval (1 - z) = (-1 : ℝ) ^ n * Real.Gamma (z - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 1 - z + (n : ℝ) ≠ 0 := hz n
    have hzn : z - ((n + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦ hstep (by push_cast at h ⊢; linarith)
    have hrec := Real.Gamma_add_one hzn
    rw [show z - ((n + 1 : ℕ) : ℝ) + 1 = z - (n : ℝ) by push_cast; ring] at hrec
    rw [ascPochhammer_succ_eval, ← div_div, ih, pow_succ, hrec]
    field_simp [hstep]; push_cast; ring

private lemma ofReal_ascPochhammer (a : ℝ) (n : ℕ) :
    Complex.ofReal ((ascPochhammer ℝ n).eval a) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma summable_norm_kummerM_mul {a c R : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (hR : 0 ≤ R) :
    Summable (fun n : ℕ ↦
      ‖(ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ))‖ * R ^ n) := by
  let M : ℝ := 2 * (R + 1)
  have hM : 0 < M := by positivity
  have hRM : R ≤ (1 / 2 : ℝ) * M := by dsimp [M]; linarith
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hlim := (Complex.hasSum_kummerM (a : ℂ) hcC (M : ℂ)).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds one_pos))
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
  have hbd := (hN (m + N) (Nat.le_add_left N m)).le
  dsimp only at hbd
  have hcast : (ascPochhammer ℂ (m + N)).eval (a : ℂ) /
        ((ascPochhammer ℂ (m + N)).eval (c : ℂ) * ((m + N).factorial : ℂ)) * (M : ℂ) ^ (m + N) =
      Complex.ofReal ((ascPochhammer ℝ (m + N)).eval a /
        ((ascPochhammer ℝ (m + N)).eval c * ((m + N).factorial : ℝ)) * M ^ (m + N)) := by
    simp [ofReal_ascPochhammer]
  rw [hcast, Complex.norm_real, norm_mul, Real.norm_of_nonneg (pow_nonneg hM.le _)] at hbd
  calc ‖(ascPochhammer ℝ (m + N)).eval a / ((ascPochhammer ℝ (m + N)).eval c *
          ((m + N).factorial : ℝ))‖ * R ^ (m + N)
      ≤ ‖(ascPochhammer ℝ (m + N)).eval a / ((ascPochhammer ℝ (m + N)).eval c *
          ((m + N).factorial : ℝ))‖ * ((1 / 2 : ℝ) * M) ^ (m + N) := by gcongr
    _ = (1 / 2 : ℝ) ^ (m + N) * (‖(ascPochhammer ℝ (m + N)).eval a /
          ((ascPochhammer ℝ (m + N)).eval c * ((m + N).factorial : ℝ))‖ * M ^ (m + N)) := by
        rw [mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) ^ (m + N) * 1 := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ m := by
        rw [mul_one, pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma hasSum_integral_Ioc_rpow_exp_mul_kummerM {s lam b a c zLam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hb : 0 < b) (hc : ∀ n : ℕ, c + n ≠ 0) :
    HasSum (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ)) *
            zLam ^ n) *
          (lam ^ (-(s + n)) * Real.analyticLowerGamma (s + n) (lam * b)))
      (∫ x in Ioc 0 b,
        x ^ (s - 1) * Real.exp (-(lam * x)) * Real.kummerM a c (zLam * x)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 b)
  let kTerm (n : ℕ) : ℝ :=
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ)) * zLam ^ n
  let F (n : ℕ) (x : ℝ) : ℝ := kTerm n * (x ^ (s + n - 1) * Real.exp (-(lam * x)))
  let bound (n : ℕ) (x : ℝ) : ℝ :=
    (‖kTerm n‖ * b ^ n) * (x ^ (s - 1) * Real.exp (-(lam * x)))
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by fun_prop
  have hle : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound n x := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxpow : x ^ (s + n - 1) = x ^ (s - 1) * x ^ n := by
      rw [show s + n - 1 = (s - 1) + n by ring, Real.rpow_add hx.1, Real.rpow_natCast]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul (x ^ (s + n - 1)), Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
      Real.norm_of_nonneg (Real.exp_nonneg _), hxpow,
      show ‖kTerm n‖ * (x ^ (s - 1) * x ^ n * Real.exp (-(lam * x))) =
        (‖kTerm n‖ * x ^ n) * (x ^ (s - 1) * Real.exp (-(lam * x))) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 n) (norm_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_nonneg _))
  have hs_k : Summable (fun n : ℕ ↦ ‖kTerm n‖ * b ^ n) := by
    refine (summable_norm_kummerM_mul (a := a) hc (R := |zLam| * b) (by positivity)).congr
      fun n ↦ ?_
    dsimp only [kTerm]; simp_rw [norm_mul, Real.norm_eq_abs, abs_pow, mul_pow]; ring
  have hint_bound : Integrable (fun x ↦ ∑' n : ℕ, bound n x) μ := by
    simp_rw [show ∀ x, (∑' n : ℕ, bound n x) =
      (∑' n : ℕ, ‖kTerm n‖ * b ^ n) * (x ^ (s - 1) * Real.exp (-(lam * x))) from
        fun x ↦ tsum_mul_right]
    exact (Real.integrableOn_rpow_mul_exp_neg_mul_Ioc hs hlam b).const_mul _
  have hsum_f : ∀ᵐ x ∂μ, HasSum (fun n : ℕ ↦ F n x)
      (x ^ (s - 1) * Real.exp (-(lam * x)) * Real.kummerM a c (zLam * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hre := (Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hcC
      ((zLam * x : ℝ) : ℂ))).mul_left (x ^ (s - 1) * Real.exp (-(lam * x)))
    rw [Complex.reCLM_apply, ← Real.kummerM_def] at hre
    refine hre.congr_fun fun n ↦ ?_
    have hC : (ascPochhammer ℂ n).eval (a : ℂ) /
          ((ascPochhammer ℂ n).eval (c : ℂ) * (n.factorial : ℂ)) * ((zLam * x : ℝ) : ℂ) ^ n =
        Complex.ofReal ((ascPochhammer ℝ n).eval a /
          ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ)) * (zLam * x) ^ n) := by
      simp [ofReal_ascPochhammer]
    dsimp only [F, kTerm]
    rw [Complex.reCLM_apply, hC, Complex.ofReal_re, mul_pow,
      show s + n - 1 = (s - 1) + n by ring, Real.rpow_add hx.1, Real.rpow_natCast]
    ring
  have hint_sum := hasSum_integral_of_dominated_convergence bound hmeas hle
    (ae_of_all _ fun x ↦ hs_k.mul_right _) hint_bound hsum_f
  refine hint_sum.congr_fun fun n ↦ ?_
  dsimp only [μ, F, kTerm]
  rw [integral_const_mul, Real.integral_Ioc_rpow_mul_exp_neg_mul (by positivity) hlam hb.le]

theorem integrableOn_rpow_exp_mul_kummerM {s lam b a c zLam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hc : ∀ n : ℕ, c + n ≠ 0) :
    IntegrableOn (fun x : ℝ ↦
      x ^ (s - 1) * Real.exp (-(lam * x)) * Real.kummerM a c (zLam * x)) (Ioc 0 b) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ |Real.kummerM a c (zLam * x)|) (Icc 0 b) :=
    ((Real.continuous_kummerM a hc).comp (continuous_const.mul continuous_id)).abs.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  have hmeas : Measurable (fun x : ℝ ↦
      x ^ (s - 1) * Real.exp (-(lam * x)) * Real.kummerM a c (zLam * x)) :=
    ((measurable_id.pow_const _).mul (measurable_const.mul measurable_id).neg.exp).mul
      ((Real.continuous_kummerM a hc).comp (continuous_const.mul continuous_id)).measurable
  refine ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioc hs hlam b).const_mul (max M 1)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hMx : |Real.kummerM a c (zLam * x)| ≤ max M 1 :=
    (hM ⟨x, Ioc_subset_Icc_self hx, rfl⟩).trans (le_max_left M 1)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
    (Real.exp_nonneg _)), mul_comm (max M 1)]
  exact mul_le_mul_of_nonneg_left hMx
    (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_nonneg _))

theorem hasSum_integral_Ioc_bgCoeffOne {αPos lamPos αNeg lamNeg T k : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hk : k < 0) :
    let uA := bgAlphaUnder αPos αNeg * T
    let C₁ := bgMultiplier αPos lamPos αNeg lamNeg T *
      Real.Gamma (1 - 2 * uA) * Real.Gamma (αNeg * T) * bgLamUnder lamPos lamNeg ^ uA
    HasSum (fun n : ℕ ↦
        bgMultiplier αPos lamPos αNeg lamNeg T *
          ((-1 : ℝ) ^ n / (n.factorial : ℝ) * bgCoeffOne αPos αNeg lamPos lamNeg T k lamPos n))
      (C₁ * ∫ x in Ioc 0 (-k),
        x ^ (2 * uA - 1) * Real.exp (-(lamPos * x)) *
          Real.kummerM (αNeg * T) (2 * uA) (bgLamUnder lamPos lamNeg * x)) := by
  intro uA C₁
  have h2uA : 0 < 2 * uA := by
    dsimp [uA]; rw [bgAlphaUnder_def]; nlinarith [mul_pos hαPos hT, mul_pos hαNeg hT]
  have hB : 0 < αNeg * T := mul_pos hαNeg hT
  have hc : ∀ n : ℕ, 2 * uA + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB_ne : ∀ n : ℕ, αNeg * T ≠ -(n : ℝ) := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1_ne : ∀ n : ℕ, 1 - (1 - 2 * uA) + n ≠ 0 := fun n h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGB : Real.Gamma (αNeg * T) ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
  refine ((hasSum_integral_Ioc_rpow_exp_mul_kummerM h2uA hlamPos (neg_pos.mpr hk) hc).mul_left
    C₁).congr_fun fun n ↦ ?_
  have hGBn : (ascPochhammer ℝ n).eval (αNeg * T) =
      Real.Gamma (αNeg * T + n) / Real.Gamma (αNeg * T) :=
    (Real.Gamma_add_nat_div_Gamma_eq (αNeg * T) hB_ne).symm
  have hG2A : Real.Gamma (1 - 2 * uA) / (ascPochhammer ℝ n).eval (2 * uA) =
      (-1 : ℝ) ^ n * Real.Gamma (1 - 2 * uA - n) := by
    simpa [sub_sub_cancel] using Gamma_div_ascPochhammer_eq (z := 1 - 2 * uA) h1_ne n
  have huLam_pos : 0 < bgLamUnder lamPos lamNeg := by
    rw [bgLamUnder_def]; exact add_pos hlamPos hlamNeg
  let m := bgMultiplier αPos lamPos αNeg lamNeg T
  let uLam := bgLamUnder lamPos lamNeg
  dsimp only [C₁]
  rw [bgCoeffOne_def, show bgMultiplier αPos lamPos αNeg lamNeg T = m from rfl,
    show bgLamUnder lamPos lamNeg = uLam from rfl,
    show 1 - 2 * bgAlphaUnder αPos αNeg * T - n = 1 - 2 * uA - n by dsimp [uA]; ring,
    show (n : ℝ) + bgAlphaUnder αPos αNeg * T = uA + n by dsimp [uA]; ring,
    show -(n : ℝ) - 2 * bgAlphaUnder αPos αNeg * T = -(2 * uA + n) by dsimp [uA]; ring,
    show (n : ℝ) + 2 * bgAlphaUnder αPos αNeg * T = 2 * uA + n by dsimp [uA]; ring,
    ← mul_assoc _ _ (Real.analyticLowerGamma _ _),
    Real.rpow_add huLam_pos, Real.rpow_natCast uLam n, mul_comm lamPos (-k)]
  rw [show m * Real.Gamma (1 - 2 * uA) * Real.Gamma (αNeg * T) * uLam ^ uA *
        ((ascPochhammer ℝ n).eval (αNeg * T) /
          ((ascPochhammer ℝ n).eval (2 * uA) * (n.factorial : ℝ)) * uLam ^ n *
          (lamPos ^ (-(2 * uA + n)) * Real.analyticLowerGamma (2 * uA + n) (-k * lamPos))) =
      m * ((Real.Gamma (1 - 2 * uA) / (ascPochhammer ℝ n).eval (2 * uA)) *
        (Real.Gamma (αNeg * T) * (ascPochhammer ℝ n).eval (αNeg * T)) / (n.factorial : ℝ) *
        (uLam ^ uA * uLam ^ n) * lamPos ^ (-(2 * uA + n)) *
        Real.analyticLowerGamma (2 * uA + n) (-k * lamPos)) by ring,
    hG2A, hGBn, mul_div_cancel₀ _ hGB]
  ring

theorem hasSum_integral_Ioc_bgCoeffTwo {αPos lamPos αNeg lamNeg T k : ℝ}
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hk : k < 0)
    (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    let uA := bgAlphaUnder αPos αNeg * T
    let C₂ := bgMultiplier αPos lamPos αNeg lamNeg T *
      Real.Gamma (2 * uA - 1) * Real.Gamma (1 - αPos * T) * bgLamUnder lamPos lamNeg ^ (1 - uA)
    HasSum (fun n : ℕ ↦
        bgMultiplier αPos lamPos αNeg lamNeg T *
          ((-1 : ℝ) ^ n / (n.factorial : ℝ) * bgCoeffTwo αPos αNeg lamPos lamNeg T k lamPos n))
      (C₂ * ∫ x in Ioc 0 (-k),
        x ^ ((1 : ℝ) - 1) * Real.exp (-(lamPos * x)) *
          Real.kummerM (1 - αPos * T) (2 - 2 * uA) (bgLamUnder lamPos lamNeg * x)) := by
  intro uA C₂
  have h1mA_ne : ∀ n : ℕ, 1 - αPos * T ≠ -(n : ℝ) := fun n h ↦
    hα_nr (n + 1) (by omega) (by push_cast; linarith)
  have hc : ∀ n : ℕ, 2 - 2 * uA + n ≠ 0 := fun n h ↦
    h2α_nr (n + 2) (by omega) (by dsimp [uA] at h ⊢; push_cast; linarith)
  have hG1mA : Real.Gamma (1 - αPos * T) ≠ 0 := by
    rw [ne_eq, Real.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
    exact hα_nr (m + 1) (by omega) (by push_cast; linarith)
  have h1_ne : ∀ n : ℕ, 1 - (2 * uA - 1) + n ≠ 0 := fun n h ↦ hc n (by linear_combination h)
  have huLam_pos : 0 < bgLamUnder lamPos lamNeg := by
    rw [bgLamUnder_def]; exact add_pos hlamPos hlamNeg
  refine ((hasSum_integral_Ioc_rpow_exp_mul_kummerM one_pos hlamPos (neg_pos.mpr hk) hc).mul_left
    C₂).congr_fun fun n ↦ ?_
  have hG1mAn : (ascPochhammer ℝ n).eval (1 - αPos * T) =
      Real.Gamma (-αPos * T + 1 + n) / Real.Gamma (1 - αPos * T) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (1 - αPos * T) h1mA_ne,
      show -αPos * T + 1 + n = 1 - αPos * T + n by ring]
  have hG2A : Real.Gamma (2 * uA - 1) / (ascPochhammer ℝ n).eval (2 - 2 * uA) =
      (-1 : ℝ) ^ n * Real.Gamma (2 * uA - 1 - n) := by
    simpa [show 1 - (2 * uA - 1) = 2 - 2 * uA by ring] using
      Gamma_div_ascPochhammer_eq (z := 2 * uA - 1) h1_ne n
  let m := bgMultiplier αPos lamPos αNeg lamNeg T
  let uLam := bgLamUnder lamPos lamNeg
  dsimp only [C₂]
  rw [bgCoeffTwo_def, show bgMultiplier αPos lamPos αNeg lamNeg T = m from rfl,
    show bgLamUnder lamPos lamNeg = uLam from rfl,
    show 2 * bgAlphaUnder αPos αNeg * T - 1 - n = 2 * uA - 1 - n by dsimp [uA]; ring,
    show -bgAlphaUnder αPos αNeg * T + 1 + n = (1 - uA) + n by dsimp [uA]; ring,
    show -1 - (n : ℝ) = -(1 + (n : ℝ)) by ring, show (n : ℝ) + 1 = 1 + (n : ℝ) by ring,
    Real.rpow_add huLam_pos, Real.rpow_natCast uLam n, mul_comm lamPos (-k)]
  rw [show m * Real.Gamma (2 * uA - 1) * Real.Gamma (1 - αPos * T) * uLam ^ (1 - uA) *
        ((ascPochhammer ℝ n).eval (1 - αPos * T) /
          ((ascPochhammer ℝ n).eval (2 - 2 * uA) * (n.factorial : ℝ)) * uLam ^ n *
          (lamPos ^ (-(1 + (n : ℝ))) * Real.analyticLowerGamma (1 + (n : ℝ)) (-k * lamPos))) =
      m * ((Real.Gamma (2 * uA - 1) / (ascPochhammer ℝ n).eval (2 - 2 * uA)) *
        (Real.Gamma (1 - αPos * T) * (ascPochhammer ℝ n).eval (1 - αPos * T)) /
          (n.factorial : ℝ) *
        (uLam ^ (1 - uA) * uLam ^ n) * lamPos ^ (-(1 + (n : ℝ))) *
        Real.analyticLowerGamma (1 + (n : ℝ)) (-k * lamPos)) by ring,
    hG2A, hG1mAn, mul_div_cancel₀ _ hG1mA]
  ring

private lemma bgDensity_eq_kummerM_add {αPos lamPos αNeg lamNeg T x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hx : 0 < x) (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    let uA := bgAlphaUnder αPos αNeg * T
    let uLam := bgLamUnder lamPos lamNeg
    tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x =
      (bgMultiplier αPos lamPos αNeg lamNeg T * Real.Gamma (1 - 2 * uA) *
          Real.Gamma (αNeg * T) * uLam ^ uA) *
        (x ^ (2 * uA - 1) * Real.exp (-(lamPos * x)) * Real.kummerM (αNeg * T) (2 * uA)
          (uLam * x)) +
      (bgMultiplier αPos lamPos αNeg lamNeg T * Real.Gamma (2 * uA - 1) *
          Real.Gamma (1 - αPos * T) * uLam ^ (1 - uA)) *
        (x ^ ((1 : ℝ) - 1) * Real.exp (-(lamPos * x)) *
          Real.kummerM (1 - αPos * T) (2 - 2 * uA) (uLam * x)) := by
  intro uA uLam
  let A := αPos * T
  let B := αNeg * T
  have hA : 0 < A := mul_pos hαPos hT
  have hB : 0 < B := mul_pos hαNeg hT
  have huLam : 0 < uLam := by dsimp [uLam]; rw [bgLamUnder_def]; exact add_pos hlamPos hlamNeg
  have hm_eq : bgMultiplier A lamPos B lamNeg 1 = bgMultiplier αPos lamPos αNeg lamNeg T := by
    dsimp only [A, B]; simp only [bgMultiplier_def, bgAlphaUnder_def, mul_one]
    rw [show (αPos * T + αNeg * T) / 2 = (αPos + αNeg) / 2 * T by ring]
  have hG1mA : Real.Gamma (1 - A) ≠ 0 := by
    rw [ne_eq, Real.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
    exact hα_nr (m + 1) (by omega) (by push_cast; linarith)
  have hGB : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
  have hwh := tsDensity_zero_beta_eq_whittakerW_multiplier hA hα_nr hlamPos hB hlamNeg hx
  have hconn := Real.whittakerW_eq_whittakerM_add (κ := bgAlphaOver A B)
    (μ := bgAlphaUnder A B - 1 / 2) (x := uLam * x)
    (by simp [bgAlphaUnder_def, bgAlphaOver_def]; linarith)
    (fun m hm ↦ by
      have hm' : 2 * bgAlphaUnder αPos αNeg * T = ((m + 1 : ℤ) : ℝ) := by
        simp only [bgAlphaUnder_def, Int.cast_add, Int.cast_one] at hm ⊢
        dsimp [A, B] at hm; linarith
      rcases le_or_gt (m + 1) 0 with hle | hgt
      · have hleR : ((m + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith [mul_pos (by simp [bgAlphaUnder_def]; linarith : 0 < bgAlphaUnder αPos αNeg) hT]
      · lift m + 1 to ℕ using hgt.le with n hn
        exact h2α_nr n (by omega) (by simpa [← hn] using hm'))
    (mul_pos huLam hx)
  have hw1 := Real.whittakerM_of_nonneg (bgAlphaOver A B) (bgAlphaUnder A B - 1 / 2)
    (mul_pos huLam hx).le
  have hw2 := Real.whittakerM_of_nonneg (bgAlphaOver A B) (-(bgAlphaUnder A B - 1 / 2))
    (mul_pos huLam hx).le
  have hu_eq : bgAlphaUnder A B = uA := by dsimp [uA, A, B]; rw [bgAlphaUnder_mul_time]
  have hdiff : bgAlphaUnder A B - bgAlphaOver A B = B := by
    simp [bgAlphaUnder_def, bgAlphaOver_def]; ring
  have hsum : bgAlphaUnder A B + bgAlphaOver A B = A := by
    simp [bgAlphaUnder_def, bgAlphaOver_def]; ring
  have hexp : Real.exp (-(lamPos - lamNeg) * x / 2) * Real.exp (-(uLam * x) / 2) =
      Real.exp (-(lamPos * x)) := by
    rw [← Real.exp_add]; congr 1; dsimp [uLam]; rw [bgLamUnder_def]; ring
  have hx1 : x ^ (uA - 1) * (uLam * x) ^ uA = uLam ^ uA * x ^ (2 * uA - 1) := by
    rw [Real.mul_rpow huLam.le hx.le, mul_left_comm, ← Real.rpow_add hx]; congr 2; ring
  have hx2 : x ^ (uA - 1) * (uLam * x) ^ (1 - uA) = uLam ^ (1 - uA) * x ^ ((1 : ℝ) - 1) := by
    rw [Real.mul_rpow huLam.le hx.le, mul_left_comm, ← Real.rpow_add hx]; congr 2; ring
  rw [hwh, hconn, hw1, hw2, hm_eq, hu_eq,
    show uA - 1 / 2 + 1 / 2 = uA by ring, show -(uA - 1 / 2) + 1 / 2 = 1 - uA by ring,
    show uA - 1 / 2 - bgAlphaOver A B + 1 / 2 = B by linarith [hu_eq, hdiff],
    show -(uA - 1 / 2) - bgAlphaOver A B + 1 / 2 = 1 - A by linarith [hu_eq, hsum],
    show 1 + 2 * (uA - 1 / 2) = 2 * uA by ring,
    show 1 + 2 * -(uA - 1 / 2) = 2 - 2 * uA by ring,
    show -2 * (uA - 1 / 2) = 1 - 2 * uA by ring,
    show 1 / 2 - (uA - 1 / 2) - bgAlphaOver A B = 1 - A by linarith [hu_eq, hsum],
    show 2 * (uA - 1 / 2) = 2 * uA - 1 by ring,
    show 1 / 2 + (uA - 1 / 2) - bgAlphaOver A B = B by linarith [hu_eq, hdiff], mul_add]
  congr 1
  · calc _ = (bgMultiplier αPos lamPos αNeg lamNeg T * Real.Gamma (1 - 2 * uA) * Real.Gamma B) *
            (Real.Gamma (1 - A) / Real.Gamma (1 - A)) * (x ^ (uA - 1) * (uLam * x) ^ uA) *
            (Real.exp (-(lamPos - lamNeg) * x / 2) * Real.exp (-(uLam * x) / 2)) *
            Real.kummerM B (2 * uA) (uLam * x) := by ring
      _ = _ := by rw [div_self hG1mA, mul_one, hx1, hexp]; ring
  · calc _ = (bgMultiplier αPos lamPos αNeg lamNeg T * Real.Gamma (2 * uA - 1) *
              Real.Gamma (1 - A)) * (Real.Gamma B / Real.Gamma B) *
            (x ^ (uA - 1) * (uLam * x) ^ (1 - uA)) *
            (Real.exp (-(lamPos - lamNeg) * x / 2) * Real.exp (-(uLam * x) / 2)) *
            Real.kummerM (1 - A) (2 - 2 * uA) (uLam * x) := by ring
      _ = _ := by rw [div_self hGB, mul_one, hx2, hexp]; ring

private lemma hasSum_integral_Ioc_bgDensity {αPos lamPos αNeg lamNeg T k : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hk : k < 0) (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    HasSum (fun n : ℕ ↦
        bgMultiplier αPos lamPos αNeg lamNeg T *
          ((-1 : ℝ) ^ n / (n.factorial : ℝ) * bgCoeff αPos αNeg lamPos lamNeg T k lamPos n))
      (∫ x in Ioc 0 (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x) := by
  let uA := bgAlphaUnder αPos αNeg * T
  let uLam := bgLamUnder lamPos lamNeg
  let C₁ := bgMultiplier αPos lamPos αNeg lamNeg T *
    Real.Gamma (1 - 2 * uA) * Real.Gamma (αNeg * T) * uLam ^ uA
  let C₂ := bgMultiplier αPos lamPos αNeg lamNeg T *
    Real.Gamma (2 * uA - 1) * Real.Gamma (1 - αPos * T) * uLam ^ (1 - uA)
  have h2uA : 0 < 2 * uA := by
    dsimp [uA]; rw [bgAlphaUnder_def]; nlinarith [mul_pos hαPos hT, mul_pos hαNeg hT]
  have hc1 : ∀ n : ℕ, 2 * uA + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2 : ∀ n : ℕ, 2 - 2 * uA + n ≠ 0 := fun n h ↦
    h2α_nr (n + 2) (by omega) (by dsimp [uA] at h ⊢; push_cast; linarith)
  have hint1 := (integrableOn_rpow_exp_mul_kummerM (a := αNeg * T) (zLam := uLam) (b := -k)
    h2uA hlamPos hc1).const_mul C₁
  have hint2 := (integrableOn_rpow_exp_mul_kummerM (a := 1 - αPos * T) (zLam := uLam) (b := -k)
    one_pos hlamPos hc2).const_mul C₂
  have hcongr : ∫ x in Ioc 0 (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x =
      (∫ x in Ioc 0 (-k), C₁ * (x ^ (2 * uA - 1) * Real.exp (-(lamPos * x)) *
          Real.kummerM (αNeg * T) (2 * uA) (uLam * x))) +
      (∫ x in Ioc 0 (-k), C₂ * (x ^ ((1 : ℝ) - 1) * Real.exp (-(lamPos * x)) *
          Real.kummerM (1 - αPos * T) (2 - 2 * uA) (uLam * x))) := by
    rw [← integral_add hint1 hint2]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      bgDensity_eq_kummerM_add hαPos hlamPos hαNeg hlamNeg hT hx.1 hα_nr h2α_nr
  rw [hcongr, integral_const_mul, integral_const_mul]
  have hs := (hasSum_integral_Ioc_bgCoeffOne (k := k) hαPos hlamPos hαNeg hlamNeg hT hk).add
    (hasSum_integral_Ioc_bgCoeffTwo (k := k) hlamPos hlamNeg hk hα_nr h2α_nr)
  refine hs.congr_fun fun n ↦ ?_
  rw [bgCoeff_def]; ring

theorem integral_Iio_bgDensity_split {αPos lamPos αNeg lamNeg T k : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hk : k < 0) :
    (∫ x in Ioc 0 (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x) +
        (∫ x in Ioi (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x) =
      1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos := by
  have hint : IntegrableOn (tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg) (Ioi 0) :=
    (integrable_tsDensity (mul_pos hαPos hT) le_rfl zero_lt_one hlamPos
      (mul_pos hαNeg hT) le_rfl zero_lt_one hlamNeg).integrableOn
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (neg_pos.mpr hk).le)),
    Ioc_union_Ioi_eq_Ioi (neg_pos.mpr hk).le,
    integral_Ioi_bgDensity_eq_one_sub_bgHyperH hαPos hlamPos hαNeg hlamNeg hT]

private lemma hasSum_integral_Ioi_bgDensity_series {αPos lamPos αNeg lamNeg T k : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) (hk : k < 0) (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    HasSum (fun n : ℕ ↦
        bgMultiplier αPos lamPos αNeg lamNeg T *
          ((-1 : ℝ) ^ n / (n.factorial : ℝ) * bgCoeff αPos αNeg lamPos lamNeg T k lamPos n))
      ((1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos) -
        ∫ x in Ioi (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x) := by
  have hsplit := integral_Iio_bgDensity_split hαPos hlamPos hαNeg hlamNeg hT hk
  rw [show (1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos) -
      ∫ x in Ioi (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x =
      ∫ x in Ioc 0 (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x by linarith]
  exact hasSum_integral_Ioc_bgDensity hαPos hlamPos hαNeg hlamNeg hT hk hα_nr h2α_nr

/-- **Proposition 5.2**, cash-or-nothing `HasSum` form
(`\label{prop:series-digital-BG}`, `\eqref{eq:bg-series-digital}`) under the non-resonance
conditions $\alpha_+ T \notin \mathbb{N}_{\ge 1}$ and
$2 \underline{\alpha} T \notin \mathbb{N}_{\ge 1}$. -/
theorem hasSum_bgCNPrice_series {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    HasSum (fun n : ℕ ↦
        Real.exp (-r * T) * bgMultiplier αPos lamPos αNeg lamNeg T *
          ((-1 : ℝ) ^ n / (n.factorial : ℝ) * bgCoeff αPos αNeg lamPos lamNeg T k lamPos n))
      (Real.exp (-r * T) * (1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos) -
        bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T) := by
  intro k
  have hhs := (hasSum_integral_Ioi_bgDensity_series hαPos (zero_lt_one.trans hlamPos) hαNeg
    hlamNeg hT hk hα_nr h2α_nr).mul_left (Real.exp (-r * T))
  rw [bgCNPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT,
    ← mul_sub]
  exact hhs.congr_fun fun n ↦ by ring

/-- **Proposition 5.2**, cash-or-nothing `tsum` form
(`\label{prop:series-digital-BG}`, `\eqref{eq:bg-series-digital}`):
$C_{\mathrm{CN}}^{\mathrm{BG}} = e^{-r T}\left(1 - h(\lambda_+) - m_T \sum_{n=0}^\infty
\frac{(-1)^n}{n!} c_n^{\mathrm{BG}}(k; \lambda_+)\right)$ for $k < 0$ when
$\alpha_+ T \notin \mathbb{N}_{\ge 1}$ and $2 \underline{\alpha} T \notin \mathbb{N}_{\ge 1}$. -/
theorem bgCNPrice_eq_tsum {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      Real.exp (-r * T) * (1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos -
        bgMultiplier αPos lamPos αNeg lamNeg T *
          ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
            bgCoeff αPos αNeg lamPos lamNeg T k lamPos n) := by
  intro k
  have hts := (hasSum_bgCNPrice_series (r := r) (q := q) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hk
    hα_nr h2α_nr).tsum_eq
  simp_rw [mul_assoc, tsum_mul_left] at hts
  linarith

/-- **Proposition 5.2**, asset-or-nothing `HasSum` form
(`\label{prop:series-digital-BG}`, `\eqref{eq:bg-series-digital}`) with the required factor $T$
in $e^{-\zeta_{\mathrm{BG}} T}$ and non-resonance conditions $\alpha_+ T,
2 \underline{\alpha} T \notin \mathbb{N}_{\ge 1}$. -/
theorem hasSum_bgANPrice_series {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    let ζ := bgCompensator αPos lamPos αNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    HasSum (fun n : ℕ ↦
        K * Real.exp (k - r * T) * bgMultiplier αPos lamPos αNeg lamNeg T *
          ((-1 : ℝ) ^ n / (n.factorial : ℝ) *
            bgCoeff αPos αNeg lamPos lamNeg T k (lamPos - 1) n))
      (K * Real.exp (k - r * T) *
          (Real.exp (-ζ * T) - bgHyperH αPos lamPos αNeg lamNeg T (lamPos - 1)) -
        bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T) := by
  intro ζ k
  have hpm1 : 0 < lamPos - 1 := sub_pos.mpr hlamPos
  have hln1 : 0 < lamNeg + 1 := by linarith
  have hhs := (hasSum_integral_Ioi_bgDensity_series (k := k) hαPos hpm1 hαNeg hln1 hT hk hα_nr
    h2α_nr).mul_left (K * Real.exp (k - r * T) * Real.exp (-ζ * T))
  have han : bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      K * Real.exp (k - r * T) * Real.exp (-ζ * T) *
        ∫ x in Ioi (-k), tsDensity (αPos * T) 0 (lamPos - 1) (αNeg * T) 0 (lamNeg + 1) x := by
    rw [bgANPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK hαPos hlamPos
      hαNeg hlamNeg hT, setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      exp_mul_bgDensity_eq hαPos hlamPos hαNeg hlamNeg hT x, integral_const_mul]
    ring
  have hH := exp_neg_bgCompensator_mul_bgHyperH (αPos := αPos) (αNeg := αNeg) (T := T)
    (x := lamPos - 1) hlamPos hlamNeg
  have hres : K * Real.exp (k - r * T) * Real.exp (-ζ * T) *
      ((1 - bgHyperH αPos (lamPos - 1) αNeg (lamNeg + 1) T (lamPos - 1)) -
        ∫ x in Ioi (-k), tsDensity (αPos * T) 0 (lamPos - 1) (αNeg * T) 0 (lamNeg + 1) x) =
      K * Real.exp (k - r * T) *
        (Real.exp (-ζ * T) - bgHyperH αPos lamPos αNeg lamNeg T (lamPos - 1)) -
        bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T := by
    rw [han]
    change Real.exp (-ζ * T) * _ = _ at hH
    linear_combination -(K * Real.exp (k - r * T)) * hH
  rw [hres] at hhs
  refine hhs.congr_fun fun n ↦ ?_
  rw [show K * Real.exp (k - r * T) * bgMultiplier αPos lamPos αNeg lamNeg T *
        ((-1 : ℝ) ^ n / (n.factorial : ℝ) * bgCoeff αPos αNeg lamPos lamNeg T k (lamPos - 1) n) =
      K * Real.exp (k - r * T) * (bgMultiplier αPos lamPos αNeg lamNeg T *
        ((-1 : ℝ) ^ n / (n.factorial : ℝ) *
          bgCoeff αPos αNeg lamPos lamNeg T k (lamPos - 1) n)) by ring,
    ← exp_neg_bgCompensator_mul_bgMultiplier hlamPos hlamNeg, bgCoeff_shift_lam]
  ring

/-- **Proposition 5.2**, asset-or-nothing `tsum` form
(`\label{prop:series-digital-BG}`, `\eqref{eq:bg-series-digital}`):
$C_{\mathrm{AN}}^{\mathrm{BG}} = K e^{k - r T}\left(e^{-\zeta_{\mathrm{BG}} T} -
h(\lambda_+ - 1) - m_T \sum_{n=0}^\infty \frac{(-1)^n}{n!} c_n^{\mathrm{BG}}(k; \lambda_+ - 1)
\right)$ for $k < 0$ when $\alpha_+ T, 2 \underline{\alpha} T \notin \mathbb{N}_{\ge 1}$. -/
theorem bgANPrice_eq_tsum {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hα_nr : ∀ m : ℕ, 1 ≤ m → αPos * T ≠ m)
    (h2α_nr : ∀ m : ℕ, 1 ≤ m → 2 * bgAlphaUnder αPos αNeg * T ≠ m) :
    let ζ := bgCompensator αPos lamPos αNeg lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      K * Real.exp (k - r * T) * (Real.exp (-ζ * T) -
        bgHyperH αPos lamPos αNeg lamNeg T (lamPos - 1) -
        bgMultiplier αPos lamPos αNeg lamNeg T *
          ∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
            bgCoeff αPos αNeg lamPos lamNeg T k (lamPos - 1) n) := by
  intro ζ k
  have hts := (hasSum_bgANPrice_series (r := r) (q := q) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hk
    hα_nr h2α_nr).tsum_eq
  simp_rw [mul_assoc, tsum_mul_left] at hts
  linarith

/-! ### Part 4: Remark 8 (At-the-Money Formulas) -/

/-- At-the-money ($k = 0$) cash-or-nothing BG call price
$C_{\mathrm{CN}}^{\mathrm{BG}} = e^{-r T}(1 - h(\lambda_+))$. -/
theorem bgCNPrice_atm {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T = 0) :
    bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      Real.exp (-r * T) * (1 - bgHyperH αPos lamPos αNeg lamNeg T lamPos) := by
  rw [bgCNPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK hαPos hlamPos hαNeg hlamNeg hT, hk,
    neg_zero, integral_Ioi_bgDensity_eq_one_sub_bgHyperH hαPos (zero_lt_one.trans hlamPos) hαNeg
      hlamNeg hT]

/-- At-the-money ($k = 0$) asset-or-nothing BG call price
$C_{\mathrm{AN}}^{\mathrm{BG}} = K e^{-r T}(e^{-\zeta_{\mathrm{BG}} T} - h(\lambda_+ - 1))$. -/
theorem bgANPrice_atm {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T = 0) :
    bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      K * Real.exp (-r * T) * (Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) -
        bgHyperH αPos lamPos αNeg lamNeg T (lamPos - 1)) := by
  rw [bgANPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK hαPos hlamPos
      hαNeg hlamNeg hT, hk, zero_sub, neg_zero, setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      exp_mul_bgDensity_eq hαPos hlamPos hαNeg hlamNeg hT x,
    integral_const_mul, integral_Ioi_bgDensity_eq_one_sub_bgHyperH hαPos (sub_pos.mpr hlamPos)
      hαNeg (by linarith) hT,
    mul_assoc, mul_sub, mul_one, exp_neg_bgCompensator_mul_bgHyperH hlamPos hlamNeg,
    show -(r * T) = -r * T by ring]
  ring

/-- **Remark 8**: at-the-money ($k = 0$) European BG call price
$C_{\mathrm{Eur}}^{\mathrm{BG}} = K e^{-r T}(e^{-\zeta_{\mathrm{BG}} T} + h(\lambda_+) -
h(\lambda_+ - 1) - 1)$ (restoring the missing $T$ in $e^{-\zeta_{\mathrm{BG}} T}$). -/
theorem bgEURPrice_atm {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T = 0) :
    bgEURPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      K * Real.exp (-r * T) * (Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) +
        bgHyperH αPos lamPos αNeg lamNeg T lamPos -
        bgHyperH αPos lamPos αNeg lamNeg T (lamPos - 1) - 1) := by
  rw [bgEURPrice_eq_bgANPrice_sub hαPos hlamPos hαNeg hlamNeg hT,
    bgANPrice_atm hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hk,
    bgCNPrice_atm hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hk]
  ring

end Papers.arxiv_2510_01211

end
end
