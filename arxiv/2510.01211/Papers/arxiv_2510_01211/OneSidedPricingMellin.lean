module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v1), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.PricingFramework
public import Papers.arxiv_2510_01211.OneSidedMellin
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# One-Sided Negative Tempered Stable Option Pricing: Mellin–Barnes Representation

Formalization of Section 6.1 (`sections/5_option_pricing_one_sided_ts.tex`, lines 1–82) of
Agazzotti and Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:
- **Framework**: `tsMinusGammaParam`, `tsMinusCompensator`, `complexMGF_tsMinusMeasure`,
  `neg_log_integral_exp_tsMinusMeasure`, `tsMinus{CN,AN,EUR}Price`, payoff decomposition, and
  survival tail-integral representations (`tsMinus{CN,AN}Price_eq_*_integral_Ioi`).
- **Proposition 6.1**: `tsMinusMatrix{U,D}`,
  `complex_upperIncompleteGamma_eq_mellinBarnes` (Mellin–Barnes representation of
  `Complex.upperIncompleteGamma`), 1D upper incomplete Gamma and 2D Mellin–Barnes forms
  (`tsMinus{CN,AN}Price_eq_{verticalIntegral_upperGamma,mellinBarnes,multiVerticalIntegral}`,
  `tsMinus{CN,AN}Price_eq_mellinBarnesIntegral`).
- **Formalization notes**: line 13 (`tsMinusCompensator_ne_source_typo`,
  `neg_log_integral_exp_tsMinusMeasure_ne_source_typo`), line 38
  (`tsMinusCNPrice_source_denom_typo_ne`, `not_integrable_tsMinusCNPrice_source_denom_typo`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ProbabilityTheory Real Topology

/-! ### Part 1: One-sided negative TS (`TS_-`) pricing framework and tail integrals -/

@[simp, grind =] theorem tsOneSidedScale_mul_left (α t β : ℝ) :
    tsOneSidedScale (α * t) β = t * tsOneSidedScale α β := by
  simp only [tsOneSidedScale_def]; ring

/-- Tempering shift parameter $\gamma = a \lambda^\beta$ for the $\mathrm{TS}_-$ model. -/
def tsMinusGammaParam (α β lam : ℝ) : ℝ := tsOneSidedScale α β * lam ^ β

theorem tsMinusGammaParam_def (α β lam : ℝ) :
    tsMinusGammaParam α β lam = tsOneSidedScale α β * lam ^ β := by delta tsMinusGammaParam; rfl

theorem tsMinusGammaParam_pos {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) : 0 < tsMinusGammaParam α β lam := by
  rw [tsMinusGammaParam_def]
  exact mul_pos (tsOneSidedScale_pos hα hβ0 hβ1) (Real.rpow_pos_of_pos hlam _)

@[simp, grind =] theorem tsMinusGammaParam_mul_time (α t β lam : ℝ) :
    tsMinusGammaParam (α * t) β lam = t * tsMinusGammaParam α β lam := by
  simp only [tsMinusGammaParam_def, tsOneSidedScale_mul_left]; ring

/-- Martingale drift compensator
$\zeta_{\mathrm{TS}_-} = -\ln \varphi_{\mathrm{TS}_-}(-\mathrm{i})
= a((\lambda + 1)^\beta - \lambda^\beta)$ for $\lambda > 0$. -/
def tsMinusCompensator (α β lam : ℝ) : ℝ :=
  tsOneSidedScale α β * ((lam + 1) ^ β - lam ^ β)

theorem tsMinusCompensator_def (α β lam : ℝ) :
    tsMinusCompensator α β lam = tsOneSidedScale α β * ((lam + 1) ^ β - lam ^ β) := by
  delta tsMinusCompensator; rfl

theorem tsMinusCompensator_pos {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) : 0 < tsMinusCompensator α β lam := by
  rw [tsMinusCompensator_def]
  exact mul_pos (tsOneSidedScale_pos hα hβ0 hβ1)
    (sub_pos.mpr (Real.rpow_lt_rpow hlam.le (by linarith) hβ0))

@[simp, grind =] theorem tsMinusCompensator_mul_time (α t β lam : ℝ) :
    tsMinusCompensator (α * t) β lam = t * tsMinusCompensator α β lam := by
  simp only [tsMinusCompensator_def, tsOneSidedScale_mul_left]; ring

private lemma measurable_tsMinusDensity (α β lam : ℝ) : Measurable (tsMinusDensity α β lam) := by
  rw [tsMinusDensity_def]; exact (measurable_tsPlusDensity α β lam).comp measurable_neg

private lemma tsMinusDensity_nonneg {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) (x : ℝ) : 0 ≤ tsMinusDensity α β lam x := by
  rw [tsMinusDensity_eq_tsPlusDensity_neg]; exact tsPlusDensity_nonneg hα hβ0 hβ1 hlam (-x)

private lemma integrable_tsMinusDensity {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hlam : 0 < lam) : Integrable (tsMinusDensity α β lam) := by
  rw [tsMinusDensity_def]; exact (integrable_tsPlusDensity hα hβ0 hβ1 hlam).comp_neg

private lemma exp_mul_tsMinusDensity_eq {α β lam θ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hθ : -lam < θ) (x : ℝ) :
    Real.exp (θ * x) * tsMinusDensity α β lam x =
      Real.exp (-(tsOneSidedScale α β * ((lam + θ) ^ β - lam ^ β))) *
        tsMinusDensity α β (lam + θ) x := by
  have h1 := exp_neg_mul_tsPlusDensity_eq hα hβ0 hβ1 hlam hθ (-x)
  rw [show -(θ * (-x)) = θ * x by ring] at h1
  rw [tsMinusDensity_eq_tsPlusDensity_neg, tsMinusDensity_eq_tsPlusDensity_neg, h1]
  congr 2; simp only [tsOneSidedScale_def]; ring

/-- Exponential integrability of `x ↦ Real.exp (θ * x)` under `tsMinusMeasure α β lam`
for all $\theta > -\lambda$. -/
theorem integrable_exp_mul_tsMinusMeasure {α β lam θ : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) (hθ : -lam < θ) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (tsMinusMeasure α β lam) := by
  have hlθ : 0 < lam + θ := by linarith
  rw [tsMinusMeasure_eq_withDensity hα hβ0.le hβ1 hlam,
    integrable_withDensity_iff (measurable_tsMinusDensity α β lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_tsMinusDensity hα hβ0.le hβ1 hlθ).const_mul
    (Real.exp (-(tsOneSidedScale α β * ((lam + θ) ^ β - lam ^ β))))).congr
      (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (tsMinusDensity_nonneg hα hβ0.le hβ1 hlam x),
    exp_mul_tsMinusDensity_eq hα hβ0 hβ1 hlam hθ x]

private lemma integral_Ioi_tsPlusDensity_one {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) : ∫ y, tsPlusDensity α β lam y = 1 := by
  have := isProbabilityMeasure_tsPlusMeasure hα hβ0 hβ1 hlam
  rw [← ENNReal.toReal_one, ← measure_univ (μ := tsPlusMeasure α β lam),
    tsPlusMeasure_eq_withDensity hα hβ0 hβ1 hlam, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_tsPlusDensity hα hβ0 hβ1 hlam)
      (ae_of_all _ (tsPlusDensity_nonneg hα hβ0 hβ1 hlam)),
    ENNReal.toReal_ofReal (integral_nonneg (tsPlusDensity_nonneg hα hβ0 hβ1 hlam))]

private lemma integral_tsMinusMeasure_eq {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hlam : 0 < lam) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂tsMinusMeasure α β lam = ∫ y, tsPlusDensity α β lam y * f (-y) := by
  rw [tsMinusMeasure_def, integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    tsPlusMeasure_eq_withDensity hα hβ0 hβ1 hlam, integral_withDensity_eq_integral_toReal_smul
      (measurable_tsPlusDensity α β lam).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (tsPlusDensity_nonneg hα hβ0 hβ1 hlam y), smul_eq_mul]

/-- Real moment-generating function of `tsMinusMeasure α β lam` on $(-\lambda, \infty)$. -/
theorem mgf_tsMinusMeasure {α β lam θ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hθ : -lam < θ) :
    mgf id (tsMinusMeasure α β lam) θ =
      Real.exp (-(tsOneSidedScale α β * ((lam + θ) ^ β - lam ^ β))) := by
  have hlθ : 0 < lam + θ := by linarith
  rw [mgf, integral_tsMinusMeasure_eq hα hβ0.le hβ1 hlam (by fun_prop)]
  simp_rw [id_eq, mul_comm (tsPlusDensity _ _ _ _),
    show ∀ y : ℝ, θ * -y = -(θ * y) from fun y ↦ by ring,
    exp_neg_mul_tsPlusDensity_eq hα hβ0 hβ1 hlam hθ]
  rw [integral_const_mul, integral_Ioi_tsPlusDensity_one hα hβ0.le hβ1 hlθ, mul_one]
  congr 2; simp only [tsOneSidedScale_def]; ring

/-- Closed-form `complexMGF` of `tsMinusMeasure α β lam` on the right half-plane
$\mathrm{Re}\,z > -\lambda$. -/
theorem complexMGF_tsMinusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) {z : ℂ} (hz : -lam < z.re) :
    complexMGF id (tsMinusMeasure α β lam) z =
      Complex.exp ((α : ℂ) * Complex.Gamma (-(β : ℂ)) *
        (((lam : ℂ) + z) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))) := by
  let θ := z.re; let u := z.im
  have hz_eq : (θ : ℂ) + Complex.I * (u : ℂ) = z := by
    simpa [θ, u, mul_comm] using Complex.re_add_im z
  have hlθ : 0 < lam + θ := by dsimp [θ]; linarith
  have hrew : complexMGF id (tsMinusMeasure α β lam) z =
      (Real.exp (-(tsOneSidedScale α β * ((lam + θ) ^ β - lam ^ β))) : ℂ) *
        charFun (tsMinusMeasure α β (lam + θ)) u := by
    rw [complexMGF, charFun_apply_real, tsMinusMeasure_eq_withDensity hα hβ0.le hβ1 hlam,
      tsMinusMeasure_eq_withDensity hα hβ0.le hβ1 hlθ,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_tsMinusDensity α β lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul
        (measurable_tsMinusDensity α β (lam + θ)).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have ht := congrArg Complex.ofReal (exp_mul_tsMinusDensity_eq hα hβ0 hβ1 hlam hz x)
    simp only [id_eq, ENNReal.toReal_ofReal (tsMinusDensity_nonneg hα hβ0.le hβ1 hlam x),
      ENNReal.toReal_ofReal (tsMinusDensity_nonneg hα hβ0.le hβ1 hlθ x), Complex.real_smul,
      Complex.ofReal_mul] at ht ⊢
    rw [show Complex.exp (z * (x : ℂ)) = (Real.exp (θ * x) : ℂ) *
        Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← hz_eq]; congr 1; push_cast; ring,
      ← mul_assoc, mul_comm (tsMinusDensity _ _ _ x : ℂ), ht]; ring
  rw [hrew, charFun_tsMinusMeasure hα hβ0 hβ1 hlθ u, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; rw [show ((lam + θ : ℝ) : ℂ) + Complex.I * (u : ℂ) = (lam : ℂ) + z by
    rw [← hz_eq]; push_cast; ring]
  simp only [tsOneSidedScale_def, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub,
    ← Complex.ofReal_cpow hlθ.le, ← Complex.ofReal_cpow hlam.le, ← Complex.Gamma_ofReal (-β)]
  ring

/-- Evaluation of `complexMGF` of `tsMinusMeasure` at $z = 1$ for all $\lambda > 0$. -/
theorem complexMGF_tsMinusMeasure_one {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    complexMGF id (tsMinusMeasure α β lam) 1 =
      Complex.exp (-((tsMinusCompensator α β lam : ℝ) : ℂ)) := by
  rw [complexMGF_tsMinusMeasure hα hβ0 hβ1 hlam (z := 1) (by simpa using by linarith)]
  congr 1; rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow (by linarith),
    ← Complex.ofReal_cpow hlam.le, ← Complex.ofReal_neg, Complex.Gamma_ofReal]
  simp only [tsMinusCompensator_def, tsOneSidedScale_def]; push_cast; ring

/-- Exponential integrability and exact integral $\int_{\mathbb{R}} e^x\,\mathrm{d}
\mu_{\mathrm{TS}_-}(x) = e^{-\zeta_{\mathrm{TS}_-}}$ for all $\lambda > 0$. -/
theorem integrable_and_integral_exp_tsMinusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) :
    Integrable Real.exp (tsMinusMeasure α β lam) ∧
      ∫ x, Real.exp x ∂tsMinusMeasure α β lam = Real.exp (-tsMinusCompensator α β lam) :=
  ⟨by simpa [one_mul] using
      integrable_exp_mul_tsMinusMeasure hα hβ0 hβ1 hlam (θ := 1) (by linarith),
   by simpa [mgf, one_mul, tsMinusCompensator_def] using
      mgf_tsMinusMeasure hα hβ0 hβ1 hlam (θ := 1) (by linarith)⟩

/-- Compensator identity $-\ln \int_{\mathbb{R}} e^x\,\mathrm{d}\mu_{\mathrm{TS}_-}(x) =
\zeta_{\mathrm{TS}_-}$ for all $\alpha > 0$, $0 < \beta < 1$, and $\lambda > 0$. -/
theorem neg_log_integral_exp_tsMinusMeasure {α β lam : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hlam : 0 < lam) :
    -Real.log (∫ x, Real.exp x ∂tsMinusMeasure α β lam) = tsMinusCompensator α β lam := by
  rw [(integrable_and_integral_exp_tsMinusMeasure hα hβ0 hβ1 hlam).2, Real.log_exp, neg_neg]

/-- Counterexample refuting the source typo on line 13 of
`sections/5_option_pricing_one_sided_ts.tex` (`arXiv:2510.01211v1`), which prints
$-a((\lambda - 1)^\beta - \lambda^\beta)$ instead of $+a((\lambda + 1)^\beta - \lambda^\beta)$
for $\zeta_{\mathrm{TS}_-}$. -/
theorem tsMinusCompensator_ne_source_typo :
    tsMinusCompensator 1 (1 / 2) 2 ≠
      -tsOneSidedScale 1 (1 / 2) *
        (((2 : ℝ) - 1) ^ (1 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ)) := by
  have ha := tsOneSidedScale_pos one_pos (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [tsMinusCompensator_def]; intro heq
  have hcancel : (2 + 1 : ℝ) ^ (1 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ) =
      -(((2 : ℝ) - 1) ^ (1 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ)) :=
    mul_left_cancel₀ ha.ne' (by linarith)
  rw [show (2 + 1 : ℝ) = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcancel
  have hlt : Real.sqrt 3 + 1 < 2 * Real.sqrt 2 := lt_of_pow_lt_pow_left₀ (2 : ℕ) (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show Real.sqrt 3 < 2 by rw [Real.sqrt_lt' two_pos]; norm_num])
  linarith

/-- Direct measure-level counterexample showing $-\ln \mathbb{E}_{\mathrm{TS}_-}[e^X]$
at $(\alpha, \beta, \lambda) = (1, 1/2, 2)$ disagrees with the line 13 source typo. -/
theorem neg_log_integral_exp_tsMinusMeasure_ne_source_typo :
    -Real.log (∫ x, Real.exp x ∂tsMinusMeasure 1 (1 / 2) 2) ≠
      -tsOneSidedScale 1 (1 / 2) *
        (((2 : ℝ) - 1) ^ (1 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [neg_log_integral_exp_tsMinusMeasure one_pos (by norm_num) (by norm_num) two_pos]
  exact tsMinusCompensator_ne_source_typo

/-- Time-$0$ cash-or-nothing call price $C_{\mathrm{CN}}^-$
under `tsMinusMeasure (α * T) β lam`. -/
def tsMinusCNPrice (S₀ K r q α β lam T : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ x, cnCallPayoff K
    (S₀ * Real.exp ((r - q + tsMinusCompensator α β lam) * T + x))
    ∂tsMinusMeasure (α * T) β lam

theorem tsMinusCNPrice_def (S₀ K r q α β lam T : ℝ) :
    tsMinusCNPrice S₀ K r q α β lam T =
      Real.exp (-r * T) * ∫ x, cnCallPayoff K
        (S₀ * Real.exp ((r - q + tsMinusCompensator α β lam) * T + x))
        ∂tsMinusMeasure (α * T) β lam := by delta tsMinusCNPrice; rfl

/-- Time-$0$ asset-or-nothing call price $C_{\mathrm{AN}}^-$ under `tsMinusMeasure (α * T) β lam`.
-/
def tsMinusANPrice (S₀ K r q α β lam T : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ x, anCallPayoff K
    (S₀ * Real.exp ((r - q + tsMinusCompensator α β lam) * T + x))
    ∂tsMinusMeasure (α * T) β lam

theorem tsMinusANPrice_def (S₀ K r q α β lam T : ℝ) :
    tsMinusANPrice S₀ K r q α β lam T =
      Real.exp (-r * T) * ∫ x, anCallPayoff K
        (S₀ * Real.exp ((r - q + tsMinusCompensator α β lam) * T + x))
        ∂tsMinusMeasure (α * T) β lam := by delta tsMinusANPrice; rfl

/-- Time-$0$ European call price $C_{\mathrm{EUR}}^-$ under `tsMinusMeasure (α * T) β lam`. -/
def tsMinusEURPrice (S₀ K r q α β lam T : ℝ) : ℝ :=
  Real.exp (-r * T) * ∫ x, eurCallPayoff K
    (S₀ * Real.exp ((r - q + tsMinusCompensator α β lam) * T + x))
    ∂tsMinusMeasure (α * T) β lam

theorem tsMinusEURPrice_def (S₀ K r q α β lam T : ℝ) :
    tsMinusEURPrice S₀ K r q α β lam T =
      Real.exp (-r * T) * ∫ x, eurCallPayoff K
        (S₀ * Real.exp ((r - q + tsMinusCompensator α β lam) * T + x))
        ∂tsMinusMeasure (α * T) β lam := by delta tsMinusEURPrice; rfl

private lemma measurable_cnCallPayoff (K : ℝ) : Measurable (cnCallPayoff K) := by
  rw [show cnCallPayoff K = fun S ↦ if K < S then 1 else 0 from funext (cnCallPayoff_def K)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private lemma measurable_anCallPayoff (K : ℝ) : Measurable (anCallPayoff K) := by
  rw [show anCallPayoff K = fun S ↦ if K < S then S else 0 from funext (anCallPayoff_def K)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_id measurable_const

/-- Payoff decomposition $C_{\mathrm{EUR}}^- = C_{\mathrm{AN}}^- - K\,C_{\mathrm{CN}}^-$
for the one-sided negative TS model. -/
theorem tsMinusEURPrice_eq_tsMinusANPrice_sub {S₀ K r q α β lam T : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T) :
    tsMinusEURPrice S₀ K r q α β lam T =
      tsMinusANPrice S₀ K r q α β lam T - K * tsMinusCNPrice S₀ K r q α β lam T := by
  let ζ := tsMinusCompensator α β lam; let μ := tsMinusMeasure (α * T) β lam
  have := isProbabilityMeasure_tsMinusMeasure (mul_pos hα hT) hβ0.le hβ1 hlam
  let S : ℝ → ℝ := fun x ↦ S₀ * Real.exp ((r - q + ζ) * T + x)
  have hmeas_S : Measurable S := measurable_const.mul ((measurable_const.add measurable_id).exp)
  have hcn_int : Integrable (fun x ↦ cnCallPayoff K (S x)) μ :=
    Integrable.of_bound ((measurable_cnCallPayoff K).comp hmeas_S).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        simp only [cnCallPayoff_def, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have han_int : Integrable (fun x ↦ anCallPayoff K (S x)) μ := by
    refine ((integrable_and_integral_exp_tsMinusMeasure (mul_pos hα hT) hβ0 hβ1 hlam).1.const_mul
      (|S₀| * Real.exp ((r - q + ζ) * T))).mono'
      ((measurable_anCallPayoff K).comp hmeas_S).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [anCallPayoff_def, Real.norm_eq_abs]; split_ifs
    · simp only [S, Real.exp_add, abs_mul, abs_of_pos (Real.exp_pos _)]; ring_nf; rfl
    · rw [abs_zero]; positivity
  rw [tsMinusEURPrice_def, tsMinusANPrice_def, tsMinusCNPrice_def,
    show (fun x ↦ eurCallPayoff K (S x)) = fun x ↦ anCallPayoff K (S x) - K * cnCallPayoff K (S x)
      from funext fun x ↦ eurCallPayoff_eq_an_sub_cn K _,
    integral_sub han_int (hcn_int.const_mul K), integral_const_mul]; ring

private lemma spot_exp_gt_strike_neg_iff {S₀ K r q ζ T y : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) :
    K < S₀ * Real.exp ((r - q + ζ) * T + -y) ↔ y < logForwardMoneyness S₀ K r q ζ T := by
  rw [← div_lt_iff₀' hS₀, ← Real.log_lt_log_iff (div_pos hK hS₀) (Real.exp_pos _), Real.log_exp,
    Real.log_div hK.ne' hS₀.ne', logForwardMoneyness_def, Real.log_div hS₀.ne' hK.ne']
  constructor <;> intro h <;> linarith

private lemma integral_Iio_sub_eq_univ_sub_Ioi {f : ℝ → ℝ} (hf : Integrable f) (k : ℝ) :
    ∫ y in Set.Iio k, f y = (∫ y, f y) - ∫ y in Set.Ioi k, f y := by
  have hsplit := integral_add_compl (s := Set.Iio k) measurableSet_Iio hf
  rw [Set.compl_Iio, setIntegral_congr_set Ioi_ae_eq_Ici.symm] at hsplit; linarith

/-- Survival tail-integral representation of $C_{\mathrm{CN}}^-$ in terms of
$f_{\mathrm{TS}_+}(y; \alpha T, \beta, \lambda)$:
$C_{\mathrm{CN}}^- = e^{-r T}\left(1 - \int_k^\infty f_{\mathrm{TS}_+}(y; \alpha T, \beta,
\lambda)\,\mathrm{d}y\right)$. -/
theorem tsMinusCNPrice_eq_one_sub_integral_Ioi {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀)
    (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T) :
    let k := logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T
    tsMinusCNPrice S₀ K r q α β lam T =
      Real.exp (-r * T) * (1 - ∫ y in Set.Ioi k, tsPlusDensity (α * T) β lam y) := by
  intro k; let ζ := tsMinusCompensator α β lam
  have hm : Measurable (fun x : ℝ ↦ cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) :=
    (measurable_cnCallPayoff K).comp
      (measurable_const.mul (measurable_const.add measurable_id).exp)
  rw [tsMinusCNPrice_def, integral_tsMinusMeasure_eq (mul_pos hα hT) hβ0 hβ1 hlam hm,
    show (∫ y, tsPlusDensity (α * T) β lam y *
        cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + -y))) =
        ∫ y in Set.Iio k, tsPlusDensity (α * T) β lam y from by
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [cnCallPayoff_def]
      by_cases hy : y < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((spot_exp_gt_strike_neg_iff hS₀ hK).mpr hy) h,
          mul_one, indicator_of_mem hy]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((spot_exp_gt_strike_neg_iff hS₀ hK).not.mpr hy),
          mul_zero, indicator_of_notMem hy],
    integral_Iio_sub_eq_univ_sub_Ioi (integrable_tsPlusDensity (mul_pos hα hT) hβ0 hβ1 hlam) k,
    integral_Ioi_tsPlusDensity_one (mul_pos hα hT) hβ0 hβ1 hlam]

/-- Survival tail-integral representation of $C_{\mathrm{AN}}^-$ in terms of
$f_{\mathrm{TS}_+}(y; \alpha T, \beta, \lambda)$:
$C_{\mathrm{AN}}^- = K e^{k - (r + \zeta) T} - K e^{k - r T} \int_k^\infty e^{-y}
f_{\mathrm{TS}_+}(y; \alpha T, \beta, \lambda)\,\mathrm{d}y$. -/
theorem tsMinusANPrice_eq_sub_integral_Ioi {S₀ K r q α β lam T : ℝ} (hS₀ : 0 < S₀)
    (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T) :
    let ζ := tsMinusCompensator α β lam
    let k := logForwardMoneyness S₀ K r q ζ T
    tsMinusANPrice S₀ K r q α β lam T =
      K * Real.exp (k - (r + ζ) * T) -
        K * Real.exp (k - r * T) *
          ∫ y in Set.Ioi k, Real.exp (-y) * tsPlusDensity (α * T) β lam y := by
  intro ζ k
  have hKexp : K * Real.exp (k - r * T) =
      Real.exp (-r * T) * (S₀ * Real.exp ((r - q + ζ) * T)) := by
    dsimp only [k]; rw [logForwardMoneyness_def,
      show Real.log (S₀ / K) + (r - q + ζ) * T - r * T =
        Real.log (S₀ / K) + ((r - q + ζ) * T + (-r * T)) by ring, Real.exp_add,
      Real.exp_log (div_pos hS₀ hK), Real.exp_add]; field_simp [hK.ne']
  have hm : Measurable (fun x : ℝ ↦ anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) :=
    (measurable_anCallPayoff K).comp
      (measurable_const.mul (measurable_const.add measurable_id).exp)
  have htilted : (fun y : ℝ ↦ Real.exp (-y) * tsPlusDensity (α * T) β lam y) =
      fun y ↦ Real.exp (-(ζ * T)) * tsPlusDensity (α * T) β (lam + 1) y := funext fun y ↦ by
    have h1 := exp_neg_mul_tsPlusDensity_eq (mul_pos hα hT) hβ0 hβ1 hlam (q := 1) (by linarith) y
    simp only [one_mul] at h1; rw [h1]; congr 2
    simp only [ζ, tsMinusCompensator_def, tsOneSidedScale_def]; ring
  rw [tsMinusANPrice_def, integral_tsMinusMeasure_eq (mul_pos hα hT) hβ0.le hβ1 hlam hm,
    show (∫ y, tsPlusDensity (α * T) β lam y *
        anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + -y))) =
        S₀ * Real.exp ((r - q + ζ) * T) *
          ∫ y in Set.Iio k, Real.exp (-y) * tsPlusDensity (α * T) β lam y from by
      rw [← integral_indicator measurableSet_Iio, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [anCallPayoff_def]
      by_cases hy : y < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((spot_exp_gt_strike_neg_iff hS₀ hK).mpr hy) h,
          indicator_of_mem hy, Real.exp_add]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((spot_exp_gt_strike_neg_iff hS₀ hK).not.mpr hy),
          indicator_of_notMem hy, mul_zero, mul_zero],
    ← mul_assoc, ← hKexp, integral_Iio_sub_eq_univ_sub_Ioi (by
      rw [htilted]
      exact (integrable_tsPlusDensity (mul_pos hα hT) hβ0.le hβ1 (by linarith)).const_mul _) k,
    show ∫ y, Real.exp (-y) * tsPlusDensity (α * T) β lam y = Real.exp (-(ζ * T)) by
      rw [htilted, integral_const_mul,
        integral_Ioi_tsPlusDensity_one (mul_pos hα hT) hβ0.le hβ1 (by linarith), mul_one],
    mul_sub, mul_assoc K (Real.exp (k - r * T)), ← Real.exp_add]
  congr 2; congr 1; ring

/-- Spot-price form of the leading term: $K e^{k - (r + \zeta) T} = S_0 e^{-q T}$. -/
theorem mul_exp_logForwardMoneyness_sub_eq {S₀ K r q ζ T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) :
    K * Real.exp (logForwardMoneyness S₀ K r q ζ T - (r + ζ) * T) = S₀ * Real.exp (-q * T) := by
  rw [logForwardMoneyness_def, show Real.log (S₀ / K) + (r - q + ζ) * T - (r + ζ) * T =
      Real.log (S₀ / K) + (-q * T) by ring, Real.exp_add, Real.exp_log (div_pos hS₀ hK)]
  field_simp [hK.ne']

/-! ### Part 2: Mellin–Barnes representation (Proposition 6.1) -/

/-- Numerator matrix $U^- = \begin{pmatrix} -\beta^{-1} & 0 \\ -1 & 1 \end{pmatrix}$ in
Proposition 6.1. -/
def tsMinusMatrixU (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-β⁻¹, 0], ![-1, 1]]

theorem tsMinusMatrixU_def (β : ℝ) :
    tsMinusMatrixU β = Matrix.of ![![-β⁻¹, 0], ![-1, 1]] := by delta tsMinusMatrixU; rfl

/-- Denominator matrix $D^- = \begin{pmatrix} -1 & 0 \end{pmatrix}$ in Proposition 6.1. -/
def tsMinusMatrixD : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-1, 0]]

theorem tsMinusMatrixD_def : tsMinusMatrixD = Matrix.of ![![-1, 0]] := by
  delta tsMinusMatrixD; rfl

private lemma measurable_cpow {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a ^ g a) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.measurable_exp.comp ((Complex.measurable_log.comp hf).mul hg))

private lemma continuous_ofReal_cpow {X : Type*} [TopologicalSpace X] {c : ℝ} (hc : c ≠ 0)
    {g : X → ℂ} (hg : Continuous g) : Continuous (fun x ↦ (c : ℂ) ^ g x) := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc)]; fun_prop

private lemma continuous_vertical_Gamma {c : ℝ} (hc : ∀ n : ℕ, c ≠ -(n : ℝ)) :
    Continuous (fun y : ℝ ↦ Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I)) :=
  continuous_iff_continuousAt.mpr fun y ↦
    (Complex.differentiableAt_Gamma ((c : ℂ) + (y : ℂ) * Complex.I) fun m hm ↦
      hc m (by simpa using congrArg Complex.re hm)).continuousAt.comp
      (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)

private lemma continuous_tsOneSided_gammaRatio {β c : ℝ} (hβ0 : 0 < β) (hc : c < 0) :
    Continuous (fun y : ℝ ↦
      Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
  have h1 : Continuous (fun y : ℝ ↦
      Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ))) :=
    ((continuous_vertical_Gamma (c := -c / β) fun n hn ↦ by
      have : 0 < -c / β := div_pos (neg_pos.mpr hc) hβ0
      linarith [Nat.cast_nonneg (α := ℝ) n]).comp (continuous_neg.div_const β)).congr fun y ↦
      congrArg Complex.Gamma (by dsimp only [Function.comp_apply]; push_cast; ring)
  have h2 : Continuous (fun y : ℝ ↦ (Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I)))⁻¹) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (Complex.analyticAt_inv_Gamma _).differentiableAt.continuousAt.comp
        (f := fun t : ℝ ↦ -((c : ℂ) + (t : ℂ) * Complex.I)) (by fun_prop)
  exact (h1.mul h2).congr fun y ↦ (div_eq_mul_inv _ _).symm

private lemma integrable_tsOneSided_gammaRatio {α β c : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : c < 0) :
    Integrable (fun y : ℝ ↦
      Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ)) /
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
  have hint := integrable_tsOneSided_mbIntegrand hα hβ0 hβ1 one_pos hc
  have ha : 0 < tsOneSidedScale α β := tsOneSidedScale_pos hα hβ0 hβ1
  refine (integrable_norm_iff (continuous_tsOneSided_gammaRatio hβ0 hc).aestronglyMeasurable).mp
    (((hint.norm).const_mul (tsOneSidedScale α β ^ (-(c / β)))).congr
      (ae_of_all _ fun y ↦ ?_))
  have hpow_a : ‖(tsOneSidedScale α β : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / (β : ℂ))‖ =
      tsOneSidedScale α β ^ (c / β) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.div_ofReal_re]; simp
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, norm_mul, hpow_a]
  rw [mul_left_comm, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma integral_Ioi_exp_neg_mul_tsPlusDensity_vertical {α β lam q' c₀ k : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hlam' : 0 < lam + q')
    (hc₀ : c₀ < 0) (hk : 0 < k) :
    let a := tsOneSidedScale α β
    ((∫ y in Set.Ioi k, Real.exp (-(q' * y)) * tsPlusDensity α β lam y : ℝ) : ℂ) =
      ((Real.exp (a * lam ^ β) : ℝ) : ℂ) / (β : ℂ) *
        Complex.verticalIntegral c₀ fun s : ℂ ↦
          (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
            (a : ℂ) ^ (s / (β : ℂ)) * ((lam + q' : ℝ) : ℂ) ^ s *
            Complex.upperIncompleteGamma (-s) ((k * (lam + q') : ℝ) : ℂ) := by
  intro a; set lam' : ℝ := lam + q'
  have ha : 0 < a := tsOneSidedScale_pos hα hβ0 hβ1
  have hlam'C : (lam' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam'.ne'
  have hint_real : IntegrableOn (fun y : ℝ ↦ Real.exp (-(q' * y)) * tsPlusDensity α β lam y)
      (Set.Ioi k) := by
    have hfun : (fun y : ℝ ↦ Real.exp (-(q' * y)) * tsPlusDensity α β lam y) = fun y ↦
        Real.exp (α * Real.Gamma (-β) * ((lam + q') ^ β - lam ^ β)) *
          tsPlusDensity α β (lam + q') y := by
      ext y; exact exp_neg_mul_tsPlusDensity_eq hα hβ0 hβ1 hlam (by linarith) y
    rw [hfun]
    exact (integrable_tsPlusDensity hα hβ0.le hβ1 hlam').integrableOn.const_mul _
  have hlift : ((∫ y in Set.Ioi k, Real.exp (-(q' * y)) * tsPlusDensity α β lam y : ℝ) : ℂ) =
      ∫ y in Set.Ioi k, (Real.exp (-(q' * y)) : ℂ) * (tsPlusDensity α β lam y : ℂ) := by
    change Complex.ofRealCLM (∫ y in Set.Ioi k, _) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_real]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      simp [Complex.ofRealCLM_apply]
  let F : ℂ → ℂ → ℂ := fun y s ↦ Complex.exp (-((lam' : ℂ) * y)) *
    ((Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) * (a : ℂ) ^ (s / (β : ℂ)) * y ^ (-s - 1))
  have hcongr : (∫ y in Set.Ioi k, (Real.exp (-(q' * y)) * tsPlusDensity α β lam y : ℂ)) =
      (((Real.exp (a * lam ^ β) : ℝ) : ℂ) / (β : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
        ∫ y in Set.Ioi k, ∫ y₁ : ℝ, F (y : ℂ) ((c₀ : ℂ) + (y₁ : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : k < y) ↦ ?_
    rw [tsPlusDensity_eq_mellinBarnes hα hβ0 hβ1 hlam hc₀ (hk.trans hy),
      Complex.verticalIntegral_def, ← mul_assoc, show ((Real.exp (-(q' * y)) : ℝ) : ℂ) *
          (((Real.exp (-lam * y + a * lam ^ β) : ℝ) : ℂ) / (β : ℂ)) =
        (((Real.exp (a * lam ^ β) : ℝ) : ℂ) / (β : ℂ)) * Complex.exp (-((lam' : ℂ) * y)) by
          rw [← mul_div_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -(q' * y) +
            (-lam * y + a * lam ^ β) = a * lam ^ β + -(lam' * y) by simp [lam']; ring,
            Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
          push_cast; ring,
      mul_assoc _ (Complex.exp _), mul_left_comm (Complex.exp _),
      ← mul_assoc, ← integral_const_mul]
  have hfub : Integrable (uncurry fun y y₁ : ℝ ↦ F (y : ℂ) ((c₀ : ℂ) + (y₁ : ℂ) * Complex.I))
      ((volume.restrict (Set.Ioi k)).prod volume) := by
    have hmeas : Measurable (uncurry fun y y₁ : ℝ ↦
        F (y : ℂ) ((c₀ : ℂ) + (y₁ : ℂ) * Complex.I)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Complex.exp (-((lam' : ℂ) * p.1))).mul
        ((((continuous_tsOneSided_gammaRatio hβ0 hc₀).measurable.comp measurable_snd).mul
          (measurable_cpow measurable_const (by fun_prop))).mul
          (measurable_cpow (Complex.continuous_ofReal.measurable.comp measurable_fst)
            (by fun_prop)))
    have hy_int : Integrable (fun y : ℝ ↦ y ^ (-c₀ - 1) * Real.exp (-(lam' * y)))
        (volume.restrict (Set.Ioi k)) := by
      have hsc : IntegrableOn (fun y : ℝ ↦ Real.exp (-(lam' * y)) * (lam' * y) ^ (-c₀ - 1))
          (Set.Ioi k) :=
        (integrableOn_Ioi_comp_mul_left_iff (fun x ↦ Real.exp (-x) * x ^ (-c₀ - 1)) k hlam').mpr
          ((Real.GammaIntegral_convergent (neg_pos.mpr hc₀)).mono_set
            (Set.Ioi_subset_Ioi (mul_pos hlam' hk).le))
      refine (hsc.const_mul (lam' ^ (-c₀ - 1))⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : k < y)
      rw [Real.mul_rpow hlam'.le (hk.trans hy).le, mul_left_comm,
        inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hlam' _).ne', mul_comm]
    refine (hy_int.mul_prod ((integrable_tsOneSided_gammaRatio hα hβ0 hβ1 hc₀).norm.const_mul
      (a ^ (c₀ / β)))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with ⟨y, y₁⟩ (hy : k < y)
    dsimp only [uncurry_apply_pair, F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ha,
      Complex.norm_cpow_eq_rpow_re_of_pos (hk.trans hy), Complex.div_ofReal_re]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_re, Complex.one_re, mul_one,
      Complex.sub_re]
    exact le_of_eq (by ring)
  rw [hlift, hcongr, integral_integral_swap hfub, Complex.verticalIntegral_def,
    mul_assoc (((Real.exp (a * lam ^ β) : ℝ) : ℂ) / (β : ℂ))]
  congr 1; congr 1; refine integral_congr_ae (ae_of_all _ fun y₁ ↦ ?_); dsimp only
  set s : ℂ := (c₀ : ℂ) + (y₁ : ℂ) * Complex.I
  have hpt : Set.EqOn (fun y : ℝ ↦ Complex.exp (-((lam' : ℂ) * y)) * (y : ℂ) ^ (-s - 1))
      (fun y : ℝ ↦ (lam' : ℂ) ^ s * ((lam' : ℂ) *
        (((lam' * y : ℝ) : ℂ) ^ (-s - 1) * Complex.exp (-(lam' * y : ℝ)))))
      (Set.Ioi k) := fun y (hy : k < y) ↦ by
    have hl : (lam' : ℂ) ^ s * ((lam' : ℂ) * (lam' : ℂ) ^ (-s - 1)) = 1 := by
      nth_rw 2 [← Complex.cpow_one (lam' : ℂ)]
      rw [← Complex.cpow_add _ _ hlam'C, ← Complex.cpow_add _ _ hlam'C,
        show s + (1 + (-s - 1)) = 0 by ring, Complex.cpow_zero]
    dsimp only
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlam'.le (hk.trans hy).le (-s - 1),
      show -((lam' : ℂ) * (y : ℂ)) = -((lam' * y : ℝ) : ℂ) by push_cast; ring]
    linear_combination (y : ℂ) ^ (-s - 1) * Complex.exp (-((lam' * y : ℝ) : ℂ)) * hl.symm
  rw [show (∫ y in Set.Ioi k, F (y : ℂ) s) =
      ((Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) * (a : ℂ) ^ (s / (β : ℂ))) *
        ∫ y in Set.Ioi k, Complex.exp (-((lam' : ℂ) * y)) * (y : ℂ) ^ (-s - 1) from by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [F]; ring,
    mul_assoc, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * Complex.exp (-(t : ℂ))) k hlam',
    Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hlam'C, mul_comm lam' k,
    ← Complex.upperIncompleteGamma_ofReal (-s) (k * lam')]; ring

/-- Intermediate 1D upper incomplete Gamma representation for $C_{\mathrm{CN}}^-$ (lines 74–78):
$C_{\mathrm{CN}}^- = e^{-r T} - \frac{e^{(\gamma - r) T}}{\beta} \int_{c_1 + \mathrm{i}\mathbb{R}}
\frac{\Gamma(-s/\beta)}{\Gamma(-s)} (a T)^{s/\beta} \lambda^s \Gamma_{\mathrm{inc}}(-s, k\lambda)
\,\frac{\mathrm{d}s}{\mathrm{i}2\pi}$. -/
theorem tsMinusCNPrice_eq_verticalIntegral_upperGamma {S₀ K r q α β lam T c₁ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hT : 0 < T) (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc₁ : c₁ < 0) :
    (tsMinusCNPrice S₀ K r q α β lam T : ℂ) =
      Complex.exp (-r * T) -
        (Complex.exp ((tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          Complex.verticalIntegral c₁ fun s : ℂ ↦
            (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
              ((tsOneSidedScale α β * T : ℝ) : ℂ) ^ (s / (β : ℂ)) * (lam : ℂ) ^ s *
              Complex.upperIncompleteGamma (-s)
                ((logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T * lam : ℝ) : ℂ) := by
  have h1 := integral_Ioi_exp_neg_mul_tsPlusDensity_vertical (mul_pos hα hT) hβ0 hβ1 hlam
    (q' := 0) (by linarith) hc₁ hk
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero, tsOneSidedScale_mul_left] at h1
  have hcn := congrArg Complex.ofReal
    (tsMinusCNPrice_eq_one_sub_integral_Ioi (r := r) (q := q) hS₀ hK hα hβ0.le hβ1 hlam hT)
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_neg] at hcn
  rw [hcn, h1, mul_sub, mul_one, ← mul_assoc]; congr 1; congr 1
  · rw [Complex.ofReal_exp, ← mul_div_assoc, ← Complex.exp_add]
    congr 2; simp only [tsMinusGammaParam_def]; push_cast; ring
  · exact Complex.verticalIntegral_congr fun y ↦ by rw [mul_comm T (tsOneSidedScale α β)]

/-- Intermediate 1D upper incomplete Gamma representation for $C_{\mathrm{AN}}^-$. -/
theorem tsMinusANPrice_eq_verticalIntegral_upperGamma {S₀ K r q α β lam T c₁ : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hT : 0 < T) (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc₁ : c₁ < 0) :
    (tsMinusANPrice S₀ K r q α β lam T : ℂ) =
      K * Complex.exp
          (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T -
            (r + tsMinusCompensator α β lam) * T) -
        (K * Complex.exp
            (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T +
              (tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          Complex.verticalIntegral c₁ fun s : ℂ ↦
            (Complex.Gamma (-s / (β : ℂ)) / Complex.Gamma (-s)) *
              ((tsOneSidedScale α β * T : ℝ) : ℂ) ^ (s / (β : ℂ)) * ((lam + 1 : ℝ) : ℂ) ^ s *
              Complex.upperIncompleteGamma (-s)
                ((logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T *
                  (lam + 1) : ℝ) : ℂ) := by
  have h1 := integral_Ioi_exp_neg_mul_tsPlusDensity_vertical (mul_pos hα hT) hβ0 hβ1 hlam
    (q' := 1) (by linarith) hc₁ hk
  simp only [one_mul, tsOneSidedScale_mul_left] at h1
  have han := congrArg Complex.ofReal
    (tsMinusANPrice_eq_sub_integral_Ioi (r := r) (q := q) hS₀ hK hα hβ0 hβ1 hlam hT)
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub,
    Complex.ofReal_add] at han
  rw [han, h1]; congr 1; rw [← mul_assoc]; congr 1
  · rw [← mul_div_assoc, Complex.ofReal_exp, mul_assoc (K : ℂ), ← Complex.exp_add]
    congr 3; simp only [tsMinusGammaParam_def]; push_cast; ring
  · exact Complex.verticalIntegral_congr fun y ↦ by rw [mul_comm T (tsOneSidedScale α β)]

/-- Mellin–Barnes representation of the complex upper incomplete Gamma function (*NIST DLMF*
8.6.11): for $\mathrm{Re}(s_1) < 0$, $c_1 > 0$, and $z > 0$,
$\Gamma_{\mathrm{inc}}(-s_1, z) = \frac{1}{2\pi\mathrm{i}} \int_{c_1 + \mathrm{i}\mathbb{R}}
\frac{\Gamma(-s_1 + s_2)}{s_2} z^{-s_2}\,\mathrm{d}s_2$. -/
theorem complex_upperIncompleteGamma_eq_mellinBarnes {s₁ : ℂ} {c₁ z : ℝ} (hs₁ : s₁.re < 0)
    (hc₁ : 0 < c₁) (hz : 0 < z) :
    Complex.upperIncompleteGamma (-s₁) (z : ℂ) =
      Complex.verticalIntegral c₁ fun s₂ : ℂ ↦
        (Complex.Gamma (-s₁ + s₂) / s₂) * (z : ℂ) ^ (-s₂) := by
  let c₂ : ℝ := c₁ - s₁.re
  have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith
  rw [Complex.upperIncompleteGamma_ofReal]
  have hcongr : (∫ t in Set.Ioi z, (t : ℂ) ^ (-s₁ - 1) * Complex.exp (-(t : ℂ))) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Ioi z, ∫ y₂ : ℝ,
        Complex.Gamma ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) *
          (t : ℂ) ^ (-s₁ - ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← Complex.ofReal_neg t, ← Complex.ofReal_exp (-t),
      ← Complex.verticalIntegral_Gamma_mul_cpow_neg hc₂ (hz.trans ht),
      Complex.verticalIntegral_def, mul_left_comm, ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_)
    have hcp : (t : ℂ) ^ (-s₁ - 1) * (t : ℂ) ^ (-((c₂ : ℂ) + (y₂ : ℂ) * Complex.I)) =
        (t : ℂ) ^ (-s₁ - ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hz.trans ht).ne')]; congr 1; ring
    linear_combination Complex.Gamma ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) * hcp
  have hfub : Integrable (uncurry fun t y₂ : ℝ ↦
      Complex.Gamma ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) *
        (t : ℂ) ^ (-s₁ - ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) - 1))
      ((volume.restrict (Set.Ioi z)).prod volume) := by
    have hcontG := continuous_vertical_Gamma (c := c₂) fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    refine (((integrableOn_Ioi_rpow_iff hz).mpr (by linarith : -c₁ - 1 < -1)).mul_prod
      (Complex.verticalIntegrable_Gamma (σ := c₂) fun n _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) n]).norm).mono'
      ((hcontG.measurable.comp measurable_snd).mul
        (measurable_cpow (Complex.continuous_ofReal.measurable.comp measurable_fst)
          (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with ⟨t, y₂⟩ (ht : z < t)
    dsimp only [uncurry_apply_pair]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hz.trans ht),
      show (-s₁ - ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) - 1).re = -c₁ - 1 by simp [c₂]; ring,
      mul_comm]
  have hinner : ∀ y₂ : ℝ, (∫ t in Set.Ioi z, Complex.Gamma ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) *
        (t : ℂ) ^ (-s₁ - ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) - 1)) =
      (Complex.Gamma ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) /
        (s₁ + ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I))) *
        (z : ℂ) ^ (-(s₁ + ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I))) := fun y₂ ↦ by
    set u : ℂ := s₁ + ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I)
    have hu_re : u.re = c₁ := by simp [u, c₂]
    have hu_ne : u ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hderiv : ∀ t ∈ Set.Ici z,
        HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ (-u)) / u) ((t : ℂ) ^ (-u - 1)) t := fun t ht ↦ by
      have hc1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-u)) (-u * (t : ℂ) ^ (-u - 1)) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := -u) (Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simpa using hz.trans_le ht)))).comp_ofReal
      convert (hc1.neg).div_const u using 1; field_simp [hu_ne]
    have hint_u : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-u - 1)) (Set.Ioi z) := by
      refine ((integrableOn_Ioi_rpow_iff hz).mpr (by linarith : -c₁ - 1 < -1)).mono'
        (measurable_cpow Complex.continuous_ofReal.measurable
          measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : z < t)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hz.trans ht)]; exact le_of_eq (by simp [hu_re])
    have htend : Tendsto (fun x : ℝ ↦ -((x : ℂ) ^ (-u)) / u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [zero_div] using (tendsto_rpow_neg_atTop hc₁).div_const ‖u‖)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hu_re]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_u htend
    rw [zero_sub, neg_div, neg_neg] at hftc
    rw [integral_const_mul, show (fun t : ℝ ↦ (t : ℂ) ^ (-s₁ - ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I)
        - 1)) = fun t : ℝ ↦ (t : ℂ) ^ (-u - 1) from funext fun t ↦ by congr 1; dsimp [u]; ring,
      hftc]; ring
  rw [hcongr, integral_integral_swap hfub, Complex.verticalIntegral_def]
  simp_rw [hinner]; congr 1
  rw [show (fun y₂ : ℝ ↦ (Complex.Gamma ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) /
        (s₁ + ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I))) *
        (z : ℂ) ^ (-(s₁ + ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I)))) = fun y₂ : ℝ ↦
      (Complex.Gamma (-s₁ + ((c₁ : ℂ) + ((y₂ + s₁.im : ℝ) : ℂ) * Complex.I)) /
        ((c₁ : ℂ) + ((y₂ + s₁.im : ℝ) : ℂ) * Complex.I)) *
        (z : ℂ) ^ (-((c₁ : ℂ) + ((y₂ + s₁.im : ℝ) : ℂ) * Complex.I)) from funext fun y₂ ↦ by
      have hs1_eq : s₁ + ((c₂ : ℂ) + (y₂ : ℂ) * Complex.I) =
          (c₁ : ℂ) + ((y₂ + s₁.im : ℝ) : ℂ) * Complex.I :=
        Complex.ext (by simp [c₂]) (by simp; ring)
      rw [hs1_eq, show (c₂ : ℂ) + (y₂ : ℂ) * Complex.I =
        -s₁ + ((c₁ : ℂ) + ((y₂ + s₁.im : ℝ) : ℂ) * Complex.I) by rw [← hs1_eq]; ring]]
  exact integral_add_right_eq_self (fun y : ℝ ↦
    (Complex.Gamma (-s₁ + ((c₁ : ℂ) + (y : ℂ) * Complex.I)) /
      ((c₁ : ℂ) + (y : ℂ) * Complex.I)) *
      (z : ℂ) ^ (-((c₁ : ℂ) + (y : ℂ) * Complex.I))) s₁.im

private lemma tsMinus_mbKernel_2d_integrable {α β lam' aT k : ℝ} {c : Fin 2 → ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam' : 0 < lam') (haT : 0 < aT) (hk : 0 < k)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    Integrable (fun y : Fin 2 → ℝ ↦
      let s := mbContourPoint c y
      (Complex.Gamma (-s 0 / (β : ℂ)) * Complex.Gamma (-s 0 + s 1) /
          (Complex.Gamma (-s 0) * s 1)) *
        (k : ℂ) ^ (-s 1) * (aT : ℂ) ^ (s 0 / (β : ℂ)) * (lam' : ℂ) ^ (s 0 - s 1)) := by
  let F : ℝ × ℝ → ℂ := fun p ↦
    let s₀ : ℂ := (c 0 : ℂ) + (p.1 : ℂ) * Complex.I
    let s₁ : ℂ := (c 1 : ℂ) + (p.2 : ℂ) * Complex.I
    (Complex.Gamma (-s₀ / (β : ℂ)) * Complex.Gamma (-s₀ + s₁) / (Complex.Gamma (-s₀) * s₁)) *
      (k : ℂ) ^ (-s₁) * (aT : ℂ) ^ (s₀ / (β : ℂ)) * (lam' : ℂ) ^ (s₀ - s₁)
  suffices hF : Integrable F volume from
    (((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding).mpr hF).congr
      (ae_of_all _ fun y ↦ by simp [F, mbContourPoint_apply])
  have hcont : Continuous F := by
    have h1 := (continuous_tsOneSided_gammaRatio hβ0 hc0).comp
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have h2 := (continuous_vertical_Gamma (c := c 1 - c 0) fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp (continuous_snd.sub continuous_fst)
    have h3 : Continuous fun p : ℝ × ℝ ↦ ((c 1 : ℂ) + (p.2 : ℂ) * Complex.I)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre; linarith
    have hcp : ∀ {r : ℝ} (hr : r ≠ 0) (f : ℝ × ℝ → ℂ), Continuous f →
        Continuous fun p : ℝ × ℝ ↦ (r : ℂ) ^ f p := fun hr f hf ↦
      hf.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr))
    have hc_s1 : Continuous fun p : ℝ × ℝ ↦ -((c 1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    have hc_s0b : Continuous fun p : ℝ × ℝ ↦ ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I) / (β : ℂ) := by
      fun_prop
    have hc_s01 : Continuous fun p : ℝ × ℝ ↦
        ((c 0 : ℂ) + (p.1 : ℂ) * Complex.I) - ((c 1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
    refine ((((h1.mul h2).mul h3).mul (hcp hk.ne' _ hc_s1)).mul
      (hcp haT.ne' _ hc_s0b)).mul (hcp hlam'.ne' _ hc_s01) |>.congr fun p ↦ ?_
    simp only [F, Pi.mul_apply, Function.comp_apply, Pi.sub_apply, div_eq_mul_inv, mul_inv]
    congr 3
    rw [show ((c 1 - c 0 : ℝ) : ℂ) + (((p.2 - p.1 : ℝ) : ℂ) * Complex.I) =
      -((c 0 : ℂ) + (p.1 : ℂ) * Complex.I) + ((c 1 : ℂ) + (p.2 : ℂ) * Complex.I) by
      push_cast; ring]
    ring
  let C : ℝ := (c 1)⁻¹ * k ^ (-c 1) * aT ^ (c 0 / β) * lam' ^ (c 0 - c 1)
  let g₁ : ℝ → ℝ := fun y₁ ↦ C * ‖Complex.Gamma (-((c 0 : ℂ) + (y₁ : ℂ) * Complex.I) / (β : ℂ)) /
    Complex.Gamma (-((c 0 : ℂ) + (y₁ : ℂ) * Complex.I))‖
  let g₂ : ℝ → ℝ := fun u ↦ ‖Complex.Gamma (((c 1 - c 0 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
  have hg₁ : Integrable g₁ := (integrable_tsOneSided_gammaRatio hα hβ0 hβ1 hc0).norm.const_mul C
  have hg₂ : Integrable g₂ :=
    (Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]).norm
  have hgp_cont : Continuous (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ (p.2 - p.1)) :=
    (continuous_const.mul (continuous_tsOneSided_gammaRatio hβ0 hc0).norm).comp continuous_fst
      |>.mul ((continuous_vertical_Gamma (c := c 1 - c 0) fun m _ ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).norm.comp (continuous_snd.sub continuous_fst))
  have hg_prod : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ (p.2 - p.1)) volume := by
    refine (integrable_prod_iff hgp_cont.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y₁ ↦ (hg₂.comp_sub_right y₁).const_mul (g₁ y₁), ?_⟩
    rw [show (fun y₁ : ℝ ↦ ∫ y₂ : ℝ, ‖g₁ y₁ * g₂ (y₂ - y₁)‖) = fun y₁ ↦ (∫ u, g₂ u) * g₁ y₁ from
      funext fun y₁ ↦ by
        have hg1_nn : 0 ≤ g₁ y₁ := mul_nonneg (by positivity) (norm_nonneg _)
        have h_rw : (fun y₂ : ℝ ↦ ‖g₁ y₁ * g₂ (y₂ - y₁)‖) = fun y₂ ↦ g₁ y₁ * g₂ (y₂ - y₁) :=
          funext fun y₂ ↦ by
            rw [norm_mul, Real.norm_of_nonneg hg1_nn,
              Real.norm_of_nonneg (norm_nonneg _ : 0 ≤ g₂ (y₂ - y₁))]
        rw [h_rw, integral_const_mul, integral_sub_right_eq_self g₂ y₁, mul_comm]]
    exact hg₁.const_mul _
  refine hg_prod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨y₁, y₂⟩ ↦ ?_)
  let s₀ : ℂ := (c 0 : ℂ) + (y₁ : ℂ) * Complex.I; let s₁ : ℂ := (c 1 : ℂ) + (y₂ : ℂ) * Complex.I
  have hs1_inv : ‖s₁‖⁻¹ ≤ (c 1)⁻¹ :=
    inv_anti₀ hc1 ((le_abs_self (c 1)).trans (by simpa [s₁] using Complex.abs_re_le_norm s₁))
  dsimp only [F]
  have hdiv : Complex.Gamma (-s₀ / (β : ℂ)) * Complex.Gamma (-s₀ + s₁) /
      (Complex.Gamma (-s₀) * s₁) =
      (Complex.Gamma (-s₀ / (β : ℂ)) / Complex.Gamma (-s₀)) *
        Complex.Gamma (-s₀ + s₁) * s₁⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [hdiv,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.norm_cpow_eq_rpow_re_of_pos haT,
    Complex.norm_cpow_eq_rpow_re_of_pos hlam', Complex.div_ofReal_re,
    show -s₀ + s₁ = ((c 1 - c 0 : ℝ) : ℂ) + ((y₂ - y₁ : ℝ) : ℂ) * Complex.I from
      Complex.ext (by simp [s₀, s₁]; ring) (by simp [s₀, s₁]; ring)]
  simp only [s₀, s₁, Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  calc ‖Complex.Gamma (-s₀ / (β : ℂ)) / Complex.Gamma (-s₀)‖ * g₂ (y₂ - y₁) * ‖s₁‖⁻¹ *
        k ^ (-c 1) * aT ^ (c 0 / β) * lam' ^ (c 0 - c 1)
      ≤ ‖Complex.Gamma (-s₀ / (β : ℂ)) / Complex.Gamma (-s₀)‖ * g₂ (y₂ - y₁) * (c 1)⁻¹ *
          k ^ (-c 1) * aT ^ (c 0 / β) * lam' ^ (c 0 - c 1) := by gcongr
    _ = g₁ y₁ * g₂ (y₂ - y₁) := by dsimp [g₁, C]; ring

private lemma tsMinus_gammaProdRatio_eq {β : ℝ} (s : Fin 2 → ℂ) (hs1 : 0 < (s 1).re) :
    gammaProdRatio
        (affGammaArg !![-β⁻¹, 0; -1, 1; 0, 1] ![0, 0, 0] (vecPrefix 2 le_rfl s))
        (affGammaArg !![-1, 0; 0, 1] ![0, 1] (vecPrefix 2 le_rfl s)) =
      Complex.Gamma (-s 0 / (β : ℂ)) * Complex.Gamma (-s 0 + s 1) /
        (Complex.Gamma (-s 0) * s 1) := by
  have hs1_ne : s 1 ≠ 0 := Complex.ne_zero_of_re_pos hs1
  have hG_ne : Complex.Gamma (s 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs1
  simp only [gammaProdRatio_def, Fin.prod_univ_three, Fin.prod_univ_two, affGammaArg_apply,
    vecPrefix_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_inv, zero_mul, add_zero, neg_mul, one_mul, zero_add]
  have hrow2 : (![![-(β⁻¹), 0], ![-1, 1], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ) 2 0 = 0 ∧
      (![![-(β⁻¹), 0], ![-1, 1], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ) 2 1 = 1 ∧
      (![0, 0, 0] : Fin 3 → ℝ) 2 = 0 := ⟨rfl, rfl, rfl⟩
  rw [hrow2.1, hrow2.2.1, hrow2.2.2]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add, add_zero]
  rw [Complex.Gamma_add_one (s 1) hs1_ne, div_eq_mul_inv (-(s 0)) (β : ℂ),
    show -((β : ℂ)⁻¹ * s 0) = -(s 0) * (β : ℂ)⁻¹ by ring]
  field_simp [hG_ne, hs1_ne]

private lemma tsMinus_gammaProdRatio_matrix_eq {β : ℝ} (s : Fin 2 → ℂ) :
    gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s) (affGammaArg tsMinusMatrixD 0 s) / s 1 =
      Complex.Gamma (-s 0 / (β : ℂ)) * Complex.Gamma (-s 0 + s 1) /
        (Complex.Gamma (-s 0) * s 1) := by
  simp only [gammaProdRatio_def, Fin.prod_univ_two, Fin.prod_univ_one, affGammaArg_apply,
    tsMinusMatrixU_def, tsMinusMatrixD_def, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Complex.ofReal_zero, add_zero,
    Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_one, zero_mul, neg_mul, one_mul]
  rw [div_eq_mul_inv (-(s 0)) (β : ℂ), mul_comm (β : ℂ)⁻¹, ← neg_mul, div_div]

private lemma tsMinus_prod_cpow_eq {β aT lam' k : ℝ} (haT : 0 < aT) (hlam' : 0 < lam')
    (hk : 0 < k) (s : Fin 2 → ℂ) :
    ∏ i : Fin 2, (![aT ^ β⁻¹ * lam', (k * lam')⁻¹] i : ℂ) ^ s i =
      (k : ℂ) ^ (-s 1) * (aT : ℂ) ^ (s 0 / (β : ℂ)) * (lam' : ℂ) ^ (s 0 - s 1) := by
  have ha_pow : ((aT ^ β⁻¹ : ℝ) : ℂ) ^ s 0 = (aT : ℂ) ^ (s 0 / (β : ℂ)) := by
    have harg : (Complex.log (aT : ℂ) * (β⁻¹ : ℂ)).im = 0 := by
      rw [← Complex.ofReal_log haT.le, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; simp
    rw [Complex.ofReal_cpow haT.le, Complex.ofReal_inv,
      ← Complex.cpow_mul (s 0) (by rw [harg]; linarith [Real.pi_pos])
        (by rw [harg]; exact Real.pi_pos.le)]
    congr 1; rw [div_eq_mul_inv, mul_comm]
  have hkl_pow : (((k * lam')⁻¹ : ℝ) : ℂ) ^ s 1 = (k : ℂ) ^ (-s 1) * (lam' : ℂ) ^ (-s 1) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow ((k * lam' : ℝ) : ℂ) (s 1)
        (by rw [Complex.arg_ofReal_of_nonneg (mul_pos hk hlam').le]; exact Real.pi_ne_zero.symm),
      ← Complex.cpow_neg, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hk.le hlam'.le]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.rpow_pos_of_pos haT _).le hlam'.le,
    ha_pow, hkl_pow, show (aT : ℂ) ^ (s 0 / (β : ℂ)) * (lam' : ℂ) ^ s 0 *
        ((k : ℂ) ^ (-s 1) * (lam' : ℂ) ^ (-s 1)) =
      (k : ℂ) ^ (-s 1) * (aT : ℂ) ^ (s 0 / (β : ℂ)) * ((lam' : ℂ) ^ s 0 * (lam' : ℂ) ^ (-s 1))
      by ring,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam'.ne'), sub_eq_add_neg]

private lemma verticalIntegral_upperGamma_eq_mellinBarnes {β aT lam' k : ℝ} {c : Fin 2 → ℝ}
    (hlam' : 0 < lam') (hk : 0 < k) (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (Complex.verticalIntegral (c 0) fun s₁ : ℂ ↦
        (Complex.Gamma (-s₁ / (β : ℂ)) / Complex.Gamma (-s₁)) *
          (aT : ℂ) ^ (s₁ / (β : ℂ)) * (lam' : ℂ) ^ s₁ *
          Complex.upperIncompleteGamma (-s₁) ((k * lam' : ℝ) : ℂ)) =
      Complex.verticalIntegral (c 0) fun s₁ : ℂ ↦
        Complex.verticalIntegral (c 1) fun s₂ : ℂ ↦
          (Complex.Gamma (-s₁ / (β : ℂ)) * Complex.Gamma (-s₁ + s₂) /
              (Complex.Gamma (-s₁) * s₂)) *
            (k : ℂ) ^ (-s₂) * (aT : ℂ) ^ (s₁ / (β : ℂ)) * (lam' : ℂ) ^ (s₁ - s₂) := by
  refine Complex.verticalIntegral_congr fun y₁ ↦ ?_
  set s₁ : ℂ := (c 0 : ℂ) + (y₁ : ℂ) * Complex.I
  rw [complex_upperIncompleteGamma_eq_mellinBarnes
      (by simpa [s₁] using hc0) hc1 (mul_pos hk hlam'),
    ← Complex.verticalIntegral_const_mul]
  refine Complex.verticalIntegral_congr fun y₂ ↦ ?_
  set s₂ : ℂ := (c 1 : ℂ) + (y₂ : ℂ) * Complex.I
  have hrearr :
      (Complex.Gamma (-s₁ / (β : ℂ)) / Complex.Gamma (-s₁)) * (aT : ℂ) ^ (s₁ / (β : ℂ)) *
        (lam' : ℂ) ^ s₁ *
        (Complex.Gamma (-s₁ + s₂) / s₂ * ((k : ℂ) ^ (-s₂) * (lam' : ℂ) ^ (-s₂))) =
      (Complex.Gamma (-s₁ / (β : ℂ)) * Complex.Gamma (-s₁ + s₂) / (Complex.Gamma (-s₁) * s₂)) *
        (k : ℂ) ^ (-s₂) * (aT : ℂ) ^ (s₁ / (β : ℂ)) * ((lam' : ℂ) ^ s₁ * (lam' : ℂ) ^ (-s₂)) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hk.le hlam'.le, hrearr,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam'.ne'), sub_eq_add_neg]

private lemma tsMinus_mellinBarnes_eq_multiVerticalIntegral {α β aT lam' k : ℝ} {c : Fin 2 → ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam' : 0 < lam') (haT : 0 < aT) (hk : 0 < k)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (Complex.verticalIntegral (c 0) fun s₁ : ℂ ↦
        Complex.verticalIntegral (c 1) fun s₂ : ℂ ↦
          (Complex.Gamma (-s₁ / (β : ℂ)) * Complex.Gamma (-s₁ + s₂) /
              (Complex.Gamma (-s₁) * s₂)) *
            (k : ℂ) ^ (-s₂) * (aT : ℂ) ^ (s₁ / (β : ℂ)) * (lam' : ℂ) ^ (s₁ - s₂)) =
      multiVerticalIntegral c fun s : Fin 2 → ℂ ↦
        (gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
            (affGammaArg tsMinusMatrixD 0 s) / s 1) *
          (k : ℂ) ^ (-s 1) * (aT : ℂ) ^ (s 0 / (β : ℂ)) * (lam' : ℂ) ^ (s 0 - s 1) := by
  rw [multiVerticalIntegral_fin_two c _
    ((tsMinus_mbKernel_2d_integrable hα hβ0 hβ1 hlam' haT hk hc0 hc1).congr
      (ae_of_all _ fun y ↦ by
        dsimp only; rw [tsMinus_gammaProdRatio_matrix_eq (mbContourPoint c y)]))]
  refine Complex.verticalIntegral_congr fun y₁ ↦ Complex.verticalIntegral_congr fun y₂ ↦ ?_
  rw [tsMinus_gammaProdRatio_matrix_eq ![(c 0 : ℂ) + (y₁ : ℂ) * Complex.I,
    (c 1 : ℂ) + (y₂ : ℂ) * Complex.I]]; simp

private lemma tsMinus_multiVerticalIntegral_eq_mellinBarnesIntegral {β aT lam' k : ℝ}
    {c : Fin 2 → ℝ} (haT : 0 < aT) (hlam' : 0 < lam') (hk : 0 < k) (hc1 : 0 < c 1) :
    (multiVerticalIntegral c fun s : Fin 2 → ℂ ↦
        (gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
            (affGammaArg tsMinusMatrixD 0 s) / s 1) *
          (k : ℂ) ^ (-s 1) * (aT : ℂ) ^ (s 0 / (β : ℂ)) * (lam' : ℂ) ^ (s 0 - s 1)) =
      mellinBarnesIntegral (n := 2) (mu := 3) (md := 2) (lu := 2) (ld := 2)
        le_rfl le_rfl !![-β⁻¹, 0; -1, 1; 0, 1] ![0, 0, 0] !![-1, 0; 0, 1] ![0, 1]
        c ![aT ^ β⁻¹ * lam', (k * lam')⁻¹] := by
  rw [mellinBarnesIntegral_eq, multiVerticalIntegral_def, multiVerticalIntegral_def]
  congr 1; congr 1; funext y
  rw [tsMinus_gammaProdRatio_eq _ (by simpa [mbContourPoint_apply] using hc1),
    tsMinus_gammaProdRatio_matrix_eq, tsMinus_prod_cpow_eq haT hlam' hk]; simp only [mul_assoc]

/-- **Proposition 6.1**, cash-or-nothing iterated Mellin–Barnes representation
(`\label{prop:-cn-an-bg-mellin}`, corrected `\eqref{eq:digital-ts-one-sided}`):
for $k > 0$, $c_0 < 0$, and $c_1 > 0$,
$C_{\mathrm{CN}}^- = e^{-r T} - \frac{e^{(\gamma - r) T}}{\beta}
\int_{\bm{c}+\mathrm{i}\mathbb{R}^2} \frac{\Gamma(-s_1/\beta)\Gamma(-s_1+s_2)}
{\Gamma(-s_1) s_2} k^{-s_2} (a T)^{s_1/\beta} \lambda^{s_1 - s_2}
\frac{\mathrm{d}\bm{s}}{(\mathrm{i}2\pi)^2}$. -/
theorem tsMinusCNPrice_eq_mellinBarnes {S₀ K r q α β lam T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (tsMinusCNPrice S₀ K r q α β lam T : ℂ) =
      Complex.exp (-r * T) -
        (Complex.exp ((tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          Complex.verticalIntegral (c 0) fun s₁ : ℂ ↦
            Complex.verticalIntegral (c 1) fun s₂ : ℂ ↦
              (Complex.Gamma (-s₁ / (β : ℂ)) * Complex.Gamma (-s₁ + s₂) /
                  (Complex.Gamma (-s₁) * s₂)) *
                (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T : ℂ) ^ (-s₂) *
                ((tsOneSidedScale α β * T : ℝ) : ℂ) ^ (s₁ / (β : ℂ)) *
                (lam : ℂ) ^ (s₁ - s₂) := by
  rw [tsMinusCNPrice_eq_verticalIntegral_upperGamma hS₀ hK hα hβ0 hβ1 hlam hT hk hc0]
  congr 1; congr 1; exact verticalIntegral_upperGamma_eq_mellinBarnes hlam hk hc0 hc1

/-- **Proposition 6.1**, cash-or-nothing `multiVerticalIntegral` form using `tsMinusMatrixU` and
`tsMinusMatrixD`. -/
theorem tsMinusCNPrice_eq_multiVerticalIntegral {S₀ K r q α β lam T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (tsMinusCNPrice S₀ K r q α β lam T : ℂ) =
      Complex.exp (-r * T) -
        (Complex.exp ((tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          multiVerticalIntegral c fun s : Fin 2 → ℂ ↦
            (gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
                (affGammaArg tsMinusMatrixD 0 s) / s 1) *
              (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T : ℂ) ^ (-s 1) *
              ((tsOneSidedScale α β * T : ℝ) : ℂ) ^ (s 0 / (β : ℂ)) *
              (lam : ℂ) ^ (s 0 - s 1) := by
  have haT : 0 < tsOneSidedScale α β * T := mul_pos (tsOneSidedScale_pos hα hβ0 hβ1) hT
  rw [tsMinusCNPrice_eq_mellinBarnes hS₀ hK hα hβ0 hβ1 hlam hT hk hc0 hc1]; congr 1; congr 1
  exact tsMinus_mellinBarnes_eq_multiVerticalIntegral hα hβ0 hβ1 hlam haT hk hc0 hc1

/-- **Proposition 6.1**, cash-or-nothing `mellinBarnesIntegral` form
(`\label{prop:-cn-an-bg-mellin}`, corrected `\eqref{eq:digital-ts-one-sided}`). -/
theorem tsMinusCNPrice_eq_mellinBarnesIntegral {S₀ K r q α β lam T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (tsMinusCNPrice S₀ K r q α β lam T : ℂ) =
      Complex.exp (-r * T) -
        (Complex.exp ((tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          mellinBarnesIntegral (n := 2) (mu := 3) (md := 2) (lu := 2) (ld := 2)
            le_rfl le_rfl !![-β⁻¹, 0; -1, 1; 0, 1] ![0, 0, 0] !![-1, 0; 0, 1] ![0, 1]
            c ![(tsOneSidedScale α β * T) ^ β⁻¹ * lam,
              (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T * lam)⁻¹] := by
  have haT : 0 < tsOneSidedScale α β * T := mul_pos (tsOneSidedScale_pos hα hβ0 hβ1) hT
  rw [tsMinusCNPrice_eq_multiVerticalIntegral hS₀ hK hα hβ0 hβ1 hlam hT hk hc0 hc1]
  congr 1; congr 1; exact tsMinus_multiVerticalIntegral_eq_mellinBarnesIntegral haT hlam hk hc1

/-- **Proposition 6.1**, asset-or-nothing iterated Mellin–Barnes representation
(`\label{prop:-cn-an-bg-mellin}`, `\eqref{eq:digital-ts-one-sided}`):
for $k > 0$, $c_0 < 0$, and $c_1 > 0$,
$C_{\mathrm{AN}}^- = K e^{k - (r + \zeta) T} - \frac{K e^{k + (\gamma - r) T}}{\beta}
\int_{\bm{c}+\mathrm{i}\mathbb{R}^2} \frac{\Gamma(-s_1/\beta)\Gamma(-s_1+s_2)}
{\Gamma(-s_1) s_2} k^{-s_2} (a T)^{s_1/\beta} (\lambda + 1)^{s_1 - s_2}
\frac{\mathrm{d}\bm{s}}{(\mathrm{i}2\pi)^2}$. -/
theorem tsMinusANPrice_eq_mellinBarnes {S₀ K r q α β lam T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (tsMinusANPrice S₀ K r q α β lam T : ℂ) =
      K * Complex.exp
          (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T -
            (r + tsMinusCompensator α β lam) * T) -
        (K * Complex.exp
            (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T +
              (tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          Complex.verticalIntegral (c 0) fun s₁ : ℂ ↦
            Complex.verticalIntegral (c 1) fun s₂ : ℂ ↦
              (Complex.Gamma (-s₁ / (β : ℂ)) * Complex.Gamma (-s₁ + s₂) /
                  (Complex.Gamma (-s₁) * s₂)) *
                (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T : ℂ) ^ (-s₂) *
                ((tsOneSidedScale α β * T : ℝ) : ℂ) ^ (s₁ / (β : ℂ)) *
                ((lam + 1 : ℝ) : ℂ) ^ (s₁ - s₂) := by
  rw [tsMinusANPrice_eq_verticalIntegral_upperGamma hS₀ hK hα hβ0 hβ1 hlam hT hk hc0]
  congr 1; congr 1; exact verticalIntegral_upperGamma_eq_mellinBarnes (by linarith) hk hc0 hc1

/-- **Proposition 6.1**, asset-or-nothing `multiVerticalIntegral` form using `tsMinusMatrixU`
and `tsMinusMatrixD`. -/
theorem tsMinusANPrice_eq_multiVerticalIntegral {S₀ K r q α β lam T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (tsMinusANPrice S₀ K r q α β lam T : ℂ) =
      K * Complex.exp
          (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T -
            (r + tsMinusCompensator α β lam) * T) -
        (K * Complex.exp
            (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T +
              (tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          multiVerticalIntegral c fun s : Fin 2 → ℂ ↦
            (gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
                (affGammaArg tsMinusMatrixD 0 s) / s 1) *
              (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T : ℂ) ^ (-s 1) *
              ((tsOneSidedScale α β * T : ℝ) : ℂ) ^ (s 0 / (β : ℂ)) *
              ((lam + 1 : ℝ) : ℂ) ^ (s 0 - s 1) := by
  have haT : 0 < tsOneSidedScale α β * T := mul_pos (tsOneSidedScale_pos hα hβ0 hβ1) hT
  rw [tsMinusANPrice_eq_mellinBarnes hS₀ hK hα hβ0 hβ1 hlam hT hk hc0 hc1]; congr 1; congr 1
  exact tsMinus_mellinBarnes_eq_multiVerticalIntegral hα hβ0 hβ1 (by linarith) haT hk hc0 hc1

/-- **Proposition 6.1**, asset-or-nothing `mellinBarnesIntegral` form
(`\label{prop:-cn-an-bg-mellin}`, `\eqref{eq:digital-ts-one-sided}`). -/
theorem tsMinusANPrice_eq_mellinBarnesIntegral {S₀ K r q α β lam T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    (tsMinusANPrice S₀ K r q α β lam T : ℂ) =
      K * Complex.exp
          (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T -
            (r + tsMinusCompensator α β lam) * T) -
        (K * Complex.exp
            (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T +
              (tsMinusGammaParam α β lam - r) * T) / (β : ℂ)) *
          mellinBarnesIntegral (n := 2) (mu := 3) (md := 2) (lu := 2) (ld := 2)
            le_rfl le_rfl !![-β⁻¹, 0; -1, 1; 0, 1] ![0, 0, 0] !![-1, 0; 0, 1] ![0, 1]
            c ![(tsOneSidedScale α β * T) ^ β⁻¹ * (lam + 1),
              (logForwardMoneyness S₀ K r q (tsMinusCompensator α β lam) T * (lam + 1))⁻¹] := by
  have haT : 0 < tsOneSidedScale α β * T := mul_pos (tsOneSidedScale_pos hα hβ0 hβ1) hT
  rw [tsMinusANPrice_eq_multiVerticalIntegral hS₀ hK hα hβ0 hβ1 hlam hT hk hc0 hc1]
  congr 1; congr 1
  exact tsMinus_multiVerticalIntegral_eq_mellinBarnesIntegral haT (by linarith) hk hc1

/-- Counterexample refuting the denominator typo in `\eqref{eq:digital-ts-one-sided}` (line 38 of
`sections/5_option_pricing_one_sided_ts.tex`, compiled Section 6.1, `arXiv:2510.01211v1`), which
prints $\bm{\Gamma}^\pi[U^-\bm{s} \mid U^-\bm{s}]$ rather than
$\bm{\Gamma}^\pi[U^-\bm{s} \mid D^-\bm{s}]$: at $\beta = 1/2$ and $\bm{s} = (-2, 1)$,
the printed ratio equals $1$ whereas the true ratio equals $12$. -/
theorem tsMinusCNPrice_source_denom_typo_ne :
    let β : ℝ := 1 / 2
    let s : Fin 2 → ℂ := ![-2, 1]
    gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s) (affGammaArg (tsMinusMatrixU β) 0 s) ≠
      gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s) (affGammaArg tsMinusMatrixD 0 s) := by
  intro β s
  have hL : gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
      (affGammaArg (tsMinusMatrixU β) 0 s) = 1 := by
    simp [gammaProdRatio_def, Fin.prod_univ_two, affGammaArg_apply, tsMinusMatrixU_def, s, β]
    norm_num [Complex.Gamma_nat_eq_factorial]
  have hR : gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
      (affGammaArg tsMinusMatrixD 0 s) = 12 := by
    simp [gammaProdRatio_def, Fin.prod_univ_two, affGammaArg_apply, tsMinusMatrixU_def,
      tsMinusMatrixD_def, s, β]
    norm_num [Complex.Gamma_nat_eq_factorial]
  rw [hL, hR]; norm_num

/-- Structural non-integrability witness for `\eqref{eq:digital-ts-one-sided}` (line 38 of
`sections/5_option_pricing_one_sided_ts.tex`, compiled Section 6.1): replacing $D^-$ by $U^-$ in
the denominator collapses $\bm{\Gamma}^\pi[U^-\bm{s}\mid U^-\bm{s}] = 1$ almost everywhere,
yielding a constant-in-$y_1$ integrand modulus that is not integrable on $\mathbb{R}^2$ for any
$c_0 < 0 < c_1$. -/
theorem not_integrable_tsMinusCNPrice_source_denom_typo {α β lam T k : ℝ} {c : Fin 2 → ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hT : 0 < T) (hk : 0 < k)
    (hc0 : c 0 < 0) (hc1 : 0 < c 1) :
    let a := tsOneSidedScale α β
    ¬ Integrable (fun y : Fin 2 → ℝ ↦
      let s := mbContourPoint c y
      (gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s) (affGammaArg (tsMinusMatrixU β) 0 s) /
          s 1) *
        (k : ℂ) ^ (-s 1) * ((a * T : ℝ) : ℂ) ^ (s 0 / (β : ℂ)) * (lam : ℂ) ^ (s 0 - s 1)) := by
  intro a hint
  have haT : 0 < a * T := mul_pos (tsOneSidedScale_pos hα hβ0 hβ1) hT
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      let s : Fin 2 → ℂ :=
        ![(c 0 : ℂ) + (p.1 : ℂ) * Complex.I, (c 1 : ℂ) + (p.2 : ℂ) * Complex.I]
      (gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s) (affGammaArg (tsMinusMatrixU β) 0 s) /
          s 1) *
        (k : ℂ) ^ (-s 1) * ((a * T : ℝ) : ℂ) ^ (s 0 / (β : ℂ)) * (lam : ℂ) ^ (s 0 - s 1))
      volume :=
    ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding).mp
      (hint.congr (ae_of_all _ fun y ↦ by
        have hs : mbContourPoint c y = ![(c 0 : ℂ) + (y 0 : ℂ) * Complex.I,
            (c 1 : ℂ) + (y 1 : ℂ) * Complex.I] := by
          ext i; fin_cases i <;> simp [mbContourPoint_apply]
        dsimp only; rw [hs]; rfl))
  obtain ⟨y₂, hy₂⟩ := hint_prod.prod_left_ae.exists
  have hconst_int : Integrable (fun _y₁ : ℝ ↦
      (k ^ (-c 1) * (a * T) ^ (c 0 / β) * lam ^ (c 0 - c 1)) /
        ‖(c 1 : ℂ) + (y₂ : ℂ) * Complex.I‖) := by
    refine hy₂.norm.congr (ae_of_all _ fun y₁ ↦ ?_); dsimp only
    set s : Fin 2 → ℂ := ![(c 0 : ℂ) + (y₁ : ℂ) * Complex.I, (c 1 : ℂ) + (y₂ : ℂ) * Complex.I]
    have hratio : gammaProdRatio (affGammaArg (tsMinusMatrixU β) 0 s)
        (affGammaArg (tsMinusMatrixU β) 0 s) = 1 := by
      simp only [gammaProdRatio_def, Fin.prod_univ_two]
      exact div_self (mul_ne_zero
        (Complex.Gamma_ne_zero_of_re_pos (by
          have h0 : affGammaArg (tsMinusMatrixU β) 0 s 0 = -(s 0) / (β : ℂ) := by
            simp only [affGammaArg_apply, tsMinusMatrixU_def, Fin.sum_univ_two, Fin.isValue,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
              Complex.ofReal_zero, add_zero, Complex.ofReal_neg, Complex.ofReal_inv, zero_mul]
            rw [div_eq_mul_inv]; ring
          rw [h0, Complex.div_ofReal_re, Complex.neg_re]
          simp only [s, Matrix.cons_val_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          exact div_pos (neg_pos.mpr hc0) hβ0))
        (Complex.Gamma_ne_zero_of_re_pos (by
          have h1 : affGammaArg (tsMinusMatrixU β) 0 s 1 = -s 0 + s 1 := by
            simp only [affGammaArg_apply, tsMinusMatrixU_def, Fin.sum_univ_two, Fin.isValue,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
              Complex.ofReal_zero, add_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_mul,
              one_mul]
          rw [h1, Complex.add_re, Complex.neg_re]
          simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
            Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
            Complex.I_im, mul_one, sub_zero, add_zero]
          linarith)))
    rw [hratio, norm_mul, norm_mul, norm_mul, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.norm_cpow_eq_rpow_re_of_pos haT,
      Complex.norm_cpow_eq_rpow_re_of_pos hlam, Complex.div_ofReal_re]
    simp [s]; ring
  rcases integrable_const_iff.mp hconst_int with h0 | hfin
  · exact (div_pos (by positivity)
      (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by simpa using hc1)))).ne' h0
  · exact (not_isFiniteMeasure_iff.mpr (by simp : volume (Set.univ : Set ℝ) = ⊤)) hfin

end Papers.arxiv_2510_01211

end
end
