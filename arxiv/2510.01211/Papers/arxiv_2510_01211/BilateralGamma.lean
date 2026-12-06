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

public import PaperLib.Analysis.SpecialFunctions.AnalyticIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.WhittakerMellin
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2510_01211.MellinBarnes
public import Papers.arxiv_2510_01211.PricingFramework

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.WhittakerConnection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Bilateral Gamma Option Pricing Framework and Mellin–Barnes Representation

Formalization of Section 5.3 up to Proposition 5.1 (`sections/6_particular_cases.tex`,
lines 51–178) of Agazzotti and Aguilar (`arXiv:2510.01211v1`) under standard Lean axioms:

- **BG parameters, compensator, density, and Mellin–Barnes representation**:
  `bgLamUnder`, `bgLamOver`, `bgAlphaUnder`, `bgAlphaOver`, `bgMultiplier`, `bgCompensator`,
  `bgCNPrice`, `bgANPrice`, `bgEURPrice`, Küchler–Tappe Whittaker density
  `tsDensity_zero_beta_eq_whittakerW`, and Mellin–Barnes form `tsDensity_zero_beta_eq_mellinBarnes`
  (`\label{eq:MB-density-BG}`, lines 97–105).
- **Proposition 5.1** (`\label{eq:MB-digital-BG}`, lines 131–154): two-dimensional Mellin–Barnes
  pricing formulas `bgCNPrice_eq_mellinBarnes`, `bgANPrice_eq_mellinBarnes`,
  `bgCNPrice_eq_mellinBarnesIntegral`, and `bgANPrice_eq_mellinBarnesIntegral` for $k < 0$, with
  concrete disproof `bgCNPrice_mellinBarnes_ne_source_omitted_T` of the omitted $T$ in the
  exponent of $\lambda_+$ and $\lambda_+ - 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Part 1: BG Parameters, Compensator, Multiplier, and Option Prices -/

/-- Total Bilateral Gamma tempering rate $\underline{\lambda} = \lambda_+ + \lambda_-$. -/
def bgLamUnder (lamPos lamNeg : ℝ) : ℝ := lamPos + lamNeg
theorem bgLamUnder_def (lamPos lamNeg : ℝ) :
    bgLamUnder lamPos lamNeg = lamPos + lamNeg := by delta bgLamUnder; rfl
@[simp, grind =] theorem bgLamUnder_eq_tsLamSum (lamPos lamNeg : ℝ) :
    bgLamUnder lamPos lamNeg = tsLamSum lamPos lamNeg := by rw [bgLamUnder_def, tsLamSum_def]

/-- Asymmetric Bilateral Gamma tempering difference
$\overline{\lambda} = \frac{1}{2}(\lambda_+ - \lambda_-)$. -/
def bgLamOver (lamPos lamNeg : ℝ) : ℝ := (lamPos - lamNeg) / 2
theorem bgLamOver_def (lamPos lamNeg : ℝ) :
    bgLamOver lamPos lamNeg = (lamPos - lamNeg) / 2 := by delta bgLamOver; rfl

/-- Mean Bilateral Gamma shape parameter
$\underline{\alpha} = \frac{1}{2}(\alpha_+ + \alpha_-)$. -/
def bgAlphaUnder (αPos αNeg : ℝ) : ℝ := (αPos + αNeg) / 2
theorem bgAlphaUnder_def (αPos αNeg : ℝ) :
    bgAlphaUnder αPos αNeg = (αPos + αNeg) / 2 := by delta bgAlphaUnder; rfl

@[simp, grind =] theorem bgAlphaUnder_mul_time (αPos αNeg T : ℝ) :
    bgAlphaUnder (αPos * T) (αNeg * T) = bgAlphaUnder αPos αNeg * T := by
  simp only [bgAlphaUnder_def]; ring

/-- Half-difference of Bilateral Gamma shape parameters
$\overline{\alpha} = \frac{1}{2}(\alpha_+ - \alpha_-)$. -/
def bgAlphaOver (αPos αNeg : ℝ) : ℝ := (αPos - αNeg) / 2
theorem bgAlphaOver_def (αPos αNeg : ℝ) :
    bgAlphaOver αPos αNeg = (αPos - αNeg) / 2 := by delta bgAlphaOver; rfl

@[simp, grind =] theorem bgAlphaOver_mul_time (αPos αNeg T : ℝ) :
    bgAlphaOver (αPos * T) (αNeg * T) = bgAlphaOver αPos αNeg * T := by
  simp only [bgAlphaOver_def]; ring

/-- Bilateral Gamma normalizing multiplier $m_T$
(`sections/6_particular_cases.tex`, lines 62–75). -/
def bgMultiplier (αPos lamPos αNeg lamNeg T : ℝ) : ℝ :=
  lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T) /
    (bgLamUnder lamPos lamNeg ^ (bgAlphaUnder αPos αNeg * T) *
      Real.Gamma (αPos * T) * Real.Gamma (αNeg * T) * Real.Gamma (1 - αPos * T))

theorem bgMultiplier_def (αPos lamPos αNeg lamNeg T : ℝ) :
    bgMultiplier αPos lamPos αNeg lamNeg T =
      lamPos ^ (αPos * T) * lamNeg ^ (αNeg * T) /
        (bgLamUnder lamPos lamNeg ^ (bgAlphaUnder αPos αNeg * T) *
          Real.Gamma (αPos * T) * Real.Gamma (αNeg * T) * Real.Gamma (1 - αPos * T)) := by
  delta bgMultiplier; rfl

/-- Bilateral Gamma martingale drift compensator
$\zeta_{\mathrm{BG}} = -\ln[(\lambda_+ / (\lambda_+ - 1))^{\alpha_+}
(\lambda_- / (\lambda_- + 1))^{\alpha_-}]$. -/
def bgCompensator (αPos lamPos αNeg lamNeg : ℝ) : ℝ :=
  -Real.log ((lamPos / (lamPos - 1)) ^ αPos * (lamNeg / (lamNeg + 1)) ^ αNeg)

theorem bgCompensator_def (αPos lamPos αNeg lamNeg : ℝ) :
    bgCompensator αPos lamPos αNeg lamNeg =
      -Real.log ((lamPos / (lamPos - 1)) ^ αPos * (lamNeg / (lamNeg + 1)) ^ αNeg) := by
  delta bgCompensator; rfl

@[simp, grind =] theorem bgCompensator_mul_time {αPos lamPos αNeg lamNeg T : ℝ}
    (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) :
    bgCompensator (αPos * T) lamPos (αNeg * T) lamNeg =
      bgCompensator αPos lamPos αNeg lamNeg * T := by
  have hp : 0 < lamPos / (lamPos - 1) := div_pos (by linarith) (by linarith)
  have hn : 0 < lamNeg / (lamNeg + 1) := div_pos hlamNeg (by linarith)
  simp only [bgCompensator_def, Real.log_mul (Real.rpow_pos_of_pos hp _).ne'
    (Real.rpow_pos_of_pos hn _).ne', Real.log_rpow hp, Real.log_rpow hn]
  ring

/-- Complex MGF of `bgMeasure` on the open strip $-\lambda_- < \mathrm{Re}(z) < \lambda_+$. -/
theorem complexMGF_bgMeasure {αPos lamPos αNeg lamNeg : ℝ} (hαPos : 0 < αPos)
    (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) {z : ℂ}
    (hz_low : -lamNeg < z.re) (hz_high : z.re < lamPos) :
    complexMGF id (bgMeasure αPos lamPos αNeg lamNeg) z =
      (1 - z / (lamPos : ℂ)) ^ (-(αPos : ℂ)) *
        (1 + z / (lamNeg : ℂ)) ^ (-(αNeg : ℂ)) := by
  have h1 : Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)))
      (ProbabilityTheory.gammaMeasure αPos lamPos) :=
    (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hαPos hlamPos hz_high).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ by simp [Complex.norm_exp])
  have h2_int : Integrable (fun y : ℝ ↦ Complex.exp (z * (y : ℂ)))
      ((ProbabilityTheory.gammaMeasure αNeg lamNeg).map Neg.neg) := by
    rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hαNeg hlamNeg
      (t := -z.re) (by linarith)).mono' (by fun_prop)
      (ae_of_all _ fun y ↦ by simp [Complex.norm_exp, mul_neg])
  have hconv_eq : complexMGF id (bgMeasure αPos lamPos αNeg lamNeg) z =
      complexMGF id (ProbabilityTheory.gammaMeasure αPos lamPos) z *
        complexMGF id ((ProbabilityTheory.gammaMeasure αNeg lamNeg).map Neg.neg) z := by
    rw [bgMeasure_eq_gamma_conv hαPos hlamPos hαNeg hlamNeg, complexMGF, complexMGF, complexMGF,
      Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    simp only [id_eq]
    rw [show (fun p : ℝ × ℝ ↦ Complex.exp (z * ((p.1 + p.2 : ℝ) : ℂ))) =
        fun p ↦ Complex.exp (z * (p.1 : ℂ)) * Complex.exp (z * (p.2 : ℂ)) by
        ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      integral_prod_mul (f := fun x : ℝ ↦ Complex.exp (z * (x : ℂ)))
        (g := fun y : ℝ ↦ Complex.exp (z * (y : ℂ)))]
  have hneg_mgf : complexMGF id ((ProbabilityTheory.gammaMeasure αNeg lamNeg).map Neg.neg) z =
      (1 + z / (lamNeg : ℂ)) ^ (-(αNeg : ℂ)) := by
    rw [complexMGF, integral_map measurable_neg.aemeasurable (by fun_prop)]
    simp only [id_eq]
    rw [show (∫ x, Complex.exp (z * ((-x : ℝ) : ℂ)) ∂gammaMeasure αNeg lamNeg) =
        complexMGF id (gammaMeasure αNeg lamNeg) (-z) by
        rw [complexMGF]; congr 1; ext x; simp [mul_neg, neg_mul],
      TauCeti.Probability.complexMGF_id_gammaMeasure hαNeg hlamNeg
        (by rw [Complex.neg_re]; linarith),
      neg_div, sub_neg_eq_add]
  rw [hconv_eq, TauCeti.Probability.complexMGF_id_gammaMeasure hαPos hlamPos hz_high, hneg_mgf]

/-- Closed-form MGF of `bgMeasure` on $(-\lambda_-, \lambda_+)$. -/
theorem mgf_bgMeasure {αPos lamPos αNeg lamNeg θ : ℝ} (hαPos : 0 < αPos) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hθ_low : -lamNeg < θ) (hθ_high : θ < lamPos) :
    mgf id (bgMeasure αPos lamPos αNeg lamNeg) θ =
      (1 - θ / lamPos) ^ (-αPos) * (1 + θ / lamNeg) ^ (-αNeg) := by
  have hc := complexMGF_bgMeasure hαPos hlamPos hαNeg hlamNeg (z := (θ : ℂ))
    (by simpa using hθ_low) (by simpa using hθ_high)
  have h1 : (0 : ℝ) ≤ 1 - θ / lamPos := sub_nonneg.mpr ((div_le_one hlamPos).mpr hθ_high.le)
  have h2 : (0 : ℝ) ≤ 1 + θ / lamNeg := by
    rw [show 1 + θ / lamNeg = (lamNeg + θ) / lamNeg by field_simp [hlamNeg.ne']]
    exact div_nonneg (by linarith) hlamNeg.le
  rw [complexMGF_ofReal,
    show (1 : ℂ) - (θ : ℂ) / (lamPos : ℂ) = ((1 - θ / lamPos : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) + (θ : ℂ) / (lamNeg : ℂ) = ((1 + θ / lamNeg : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_neg αPos, ← Complex.ofReal_neg αNeg, ← Complex.ofReal_cpow h1,
    ← Complex.ofReal_cpow h2, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

/-- Characterization of the BG compensator via `complexMGF` at $z = 1$ ($\varphi_{\mathrm{BG}}
(-\mathrm{i})$) when $\lambda_+ > 1$. -/
theorem complexMGF_bgMeasure_one {αPos lamPos αNeg lamNeg : ℝ} (hαPos : 0 < αPos)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) :
    complexMGF id (bgMeasure αPos lamPos αNeg lamNeg) 1 =
      Complex.exp (-((bgCompensator αPos lamPos αNeg lamNeg : ℝ) : ℂ)) := by
  have h := mgf_bgMeasure hαPos (zero_lt_one.trans hlamPos) hαNeg hlamNeg (θ := 1)
    (by linarith) hlamPos
  have hp : 0 < lamPos / (lamPos - 1) := div_pos (by linarith) (by linarith)
  have hn : 0 < lamNeg / (lamNeg + 1) := div_pos hlamNeg (by linarith)
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, complexMGF_ofReal, h,
    show 1 - 1 / lamPos = (lamPos / (lamPos - 1))⁻¹ by field_simp [hlamPos.ne'],
    show 1 + 1 / lamNeg = (lamNeg / (lamNeg + 1))⁻¹ by field_simp [hlamNeg.ne'],
    Real.inv_rpow hp.le, Real.inv_rpow hn.le, ← Real.rpow_neg hp.le, ← Real.rpow_neg hn.le,
    neg_neg, neg_neg, bgCompensator_def, ← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp,
    Real.exp_log (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hn _))]

theorem neg_log_complexMGF_bgMeasure {αPos lamPos αNeg lamNeg : ℝ} (hαPos : 0 < αPos)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) :
    -Real.log (complexMGF id (bgMeasure αPos lamPos αNeg lamNeg) 1).re =
      bgCompensator αPos lamPos αNeg lamNeg := by
  rw [complexMGF_bgMeasure_one hαPos hlamPos hαNeg hlamNeg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_re, Real.log_exp, neg_neg]

theorem integral_exp_bgMeasure {αPos lamPos αNeg lamNeg T : ℝ} (hαPos : 0 < αPos)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    ∫ x, Real.exp x ∂bgMeasure (αPos * T) lamPos (αNeg * T) lamNeg =
      Real.exp (-bgCompensator αPos lamPos αNeg lamNeg * T) := by
  have h1 := complexMGF_bgMeasure_one (mul_pos hαPos hT) hlamPos (mul_pos hαNeg hT) hlamNeg
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, complexMGF_ofReal, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp] at h1
  simpa [mgf, one_mul, bgCompensator_mul_time hlamPos hlamNeg, neg_mul] using
    Complex.ofReal_injective h1

/-- Bilateral Gamma cash-or-nothing call price. -/
def bgCNPrice (S₀ K r q αPos lamPos αNeg lamNeg T : ℝ) : ℝ :=
  tsCNPrice S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) αPos 0 lamPos αNeg 0 lamNeg T
theorem bgCNPrice_def (S₀ K r q αPos lamPos αNeg lamNeg T : ℝ) :
    bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      tsCNPrice S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) αPos 0 lamPos αNeg 0 lamNeg T := by
  delta bgCNPrice; rfl

/-- Bilateral Gamma asset-or-nothing call price. -/
def bgANPrice (S₀ K r q αPos lamPos αNeg lamNeg T : ℝ) : ℝ :=
  tsANPrice S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) αPos 0 lamPos αNeg 0 lamNeg T
theorem bgANPrice_def (S₀ K r q αPos lamPos αNeg lamNeg T : ℝ) :
    bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      tsANPrice S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) αPos 0 lamPos αNeg 0 lamNeg T := by
  delta bgANPrice; rfl

/-- Bilateral Gamma European call price. -/
def bgEURPrice (S₀ K r q αPos lamPos αNeg lamNeg T : ℝ) : ℝ :=
  tsEURPrice S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) αPos 0 lamPos αNeg 0 lamNeg T
theorem bgEURPrice_def (S₀ K r q αPos lamPos αNeg lamNeg T : ℝ) :
    bgEURPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      tsEURPrice S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg)
        αPos 0 lamPos αNeg 0 lamNeg T := by
  delta bgEURPrice; rfl

theorem bgEURPrice_eq_bgANPrice_sub {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hT : 0 < T) :
    bgEURPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T -
        K * bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T := by
  let ζ := bgCompensator αPos lamPos αNeg lamNeg
  let μ := tsMeasure (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tsMeasure (mul_pos hαPos hT) le_rfl
    zero_lt_one (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT) le_rfl zero_lt_one hlamNeg
  have hm_exp : Measurable (fun x : ℝ ↦ S₀ * Real.exp ((r - q + ζ) * T + x)) := by fun_prop
  have hm_lt : MeasurableSet {x : ℝ | K < S₀ * Real.exp ((r - q + ζ) * T + x)} :=
    measurableSet_lt measurable_const hm_exp
  have hcn_meas : Measurable (fun x : ℝ ↦
      cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) := by
    simp_rw [cnCallPayoff_def]; exact Measurable.ite hm_lt measurable_const measurable_const
  have han_meas : Measurable (fun x : ℝ ↦
      anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) := by
    simp_rw [anCallPayoff_def]; exact Measurable.ite hm_lt hm_exp measurable_const
  have hcn_int : Integrable (fun x : ℝ ↦
      cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) μ :=
    Integrable.of_bound hcn_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      simp only [cnCallPayoff_def, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have han_int : Integrable (fun x : ℝ ↦
      anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) μ := by
    have hexp : Integrable Real.exp μ := by
      simpa [one_mul] using integrable_exp_mul_tsMeasure (mul_pos hαPos hT) le_rfl zero_lt_one
        (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT) le_rfl zero_lt_one hlamNeg (θ := 1)
        (by linarith) hlamPos
    refine (hexp.const_mul (|S₀| * Real.exp ((r - q + ζ) * T))).mono'
      han_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [anCallPayoff_def, Real.norm_eq_abs]; split_ifs
    · rw [Real.exp_add, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]; ring_nf; rfl
    · rw [abs_zero]; positivity
  rw [bgEURPrice_def, bgANPrice_def, bgCNPrice_def, tsEURPrice_def, tsANPrice_def, tsCNPrice_def]
  change Real.exp (-r * T) * ∫ x, eurCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) ∂μ =
    Real.exp (-r * T) * ∫ x, anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) ∂μ -
      K * (Real.exp (-r * T) * ∫ x, cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) ∂μ)
  rw [show (fun x ↦ eurCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x))) =
      fun x ↦ anCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) -
        K * cnCallPayoff K (S₀ * Real.exp ((r - q + ζ) * T + x)) by
      ext x; exact eurCallPayoff_eq_an_sub_cn K _,
    integral_sub han_int (hcn_int.const_mul K), integral_const_mul]; ring

theorem bgCNPrice_eq_integral_Ioi {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      Real.exp (-r * T) *
        ∫ x in Ioi (-logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T),
          tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x :=
  tsCNPrice_eq_integral_Ioi hS₀ hK hαPos le_rfl zero_lt_one (zero_lt_one.trans hlamPos) hαNeg
    le_rfl zero_lt_one hlamNeg hT

theorem bgANPrice_eq_integral_Ioi {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T =
      K * Real.exp (k - r * T) *
        ∫ x in Ioi (-k), Real.exp x * tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x :=
  tsANPrice_eq_integral_Ioi hS₀ hK hαPos le_rfl zero_lt_one hlamPos hαNeg
    le_rfl zero_lt_one hlamNeg hT

/-! ### Part 2: BG Density (Küchler–Tappe eq. 4.8 and `\label{eq:MB-density-BG}`) -/

/-- Bilateral Gamma density in Whittaker-$W$ form (Küchler–Tappe eq. 4.8). -/
theorem tsDensity_zero_beta_eq_whittakerW {αPos lamPos αNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hx : 0 < x) :
    tsDensity αPos 0 lamPos αNeg 0 lamNeg x =
      (lamPos ^ αPos * lamNeg ^ αNeg /
          (bgLamUnder lamPos lamNeg ^ bgAlphaUnder αPos αNeg * Real.Gamma αPos)) *
        x ^ (bgAlphaUnder αPos αNeg - 1) * Real.exp (-(lamPos - lamNeg) * x / 2) *
        Real.whittakerW (bgAlphaOver αPos αNeg) (bgAlphaUnder αPos αNeg - 1 / 2)
          (bgLamUnder lamPos lamNeg * x) := by
  rw [tsDensity_eq_integral_Ioi hαPos le_rfl zero_lt_one hlamPos hαNeg le_rfl zero_lt_one
    hlamNeg x]
  simp_rw [tsPlusDensity_zero_beta]
  have hcongr : ∫ y in Ioi (0 : ℝ),
        ProbabilityTheory.gammaPDFReal αPos lamPos (x + y) *
          ProbabilityTheory.gammaPDFReal αNeg lamNeg y =
      (lamPos ^ αPos * lamNeg ^ αNeg / (Real.Gamma αPos * Real.Gamma αNeg) *
          Real.exp (-lamPos * x)) *
        ∫ y in Ioi (0 : ℝ), Real.exp (-(lamPos + lamNeg) * y) * (x + y) ^ (αPos - 1) *
          y ^ (αNeg - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (by linarith),
      TauCeti.Probability.gammaPDFReal_of_nonneg hy.le,
      show -(lamPos * (x + y)) = -lamPos * x + -(lamPos * y) by ring, Real.exp_add]
    have hexp : Real.exp (-lamPos * x) * Real.exp (-(lamPos * y)) * Real.exp (-(lamNeg * y)) =
        Real.exp (-lamPos * x) * Real.exp (-(lamPos + lamNeg) * y) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linear_combination (lamPos ^ αPos / Real.Gamma αPos * (x + y) ^ (αPos - 1)) *
      (lamNeg ^ αNeg / Real.Gamma αNeg * y ^ (αNeg - 1)) * hexp
  have hint := Real.integral_Ioi_exp_neg_mul_rpow_add_rpow (add_pos hlamPos hlamNeg) hx αPos hαNeg
  rw [hcongr, hint, show (lamPos + lamNeg) ^ (-(αPos + αNeg) / 2) =
      (bgLamUnder lamPos lamNeg ^ bgAlphaUnder αPos αNeg)⁻¹ by
      rw [bgLamUnder_def, bgAlphaUnder_def, show -(αPos + αNeg) / 2 = -((αPos + αNeg) / 2) by ring,
        Real.rpow_neg (add_pos hlamPos hlamNeg).le],
    ← show Real.exp (-lamPos * x) * Real.exp ((lamPos + lamNeg) * x / 2) =
        Real.exp (-(lamPos - lamNeg) * x / 2) by rw [← Real.exp_add]; congr 1; ring]
  simp only [bgAlphaUnder_def, bgAlphaOver_def, bgLamUnder_def,
    show (αPos + αNeg - 1) / 2 = (αPos + αNeg) / 2 - 1 / 2 by ring]
  field_simp [(Real.Gamma_pos_of_pos hαNeg).ne']

/-- Multiplier form of Küchler–Tappe eq. 4.8 when $\alpha_+ \notin \mathbb{N}_{\ge 1}$. -/
theorem tsDensity_zero_beta_eq_whittakerW_multiplier {αPos lamPos αNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hpos_nr : ∀ m : ℕ, 1 ≤ m → αPos ≠ m) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hx : 0 < x) :
    tsDensity αPos 0 lamPos αNeg 0 lamNeg x =
      bgMultiplier αPos lamPos αNeg lamNeg 1 * Real.Gamma (1 - αPos) * Real.Gamma αNeg *
        x ^ (bgAlphaUnder αPos αNeg - 1) * Real.exp (-(lamPos - lamNeg) * x / 2) *
        Real.whittakerW (bgAlphaOver αPos αNeg) (bgAlphaUnder αPos αNeg - 1 / 2)
          (bgLamUnder lamPos lamNeg * x) := by
  have hG1 : Real.Gamma (1 - αPos) ≠ 0 := by
    rw [ne_eq, Real.Gamma_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hpos_nr (m + 1) (by omega) (by push_cast; linarith)
  rw [tsDensity_zero_beta_eq_whittakerW hαPos hlamPos hαNeg hlamNeg hx, bgMultiplier_def]
  simp only [mul_one]; field_simp [hG1, (Real.Gamma_pos_of_pos hαNeg).ne']

/-- Positivity of the Bilateral Gamma density on $(0, \infty)$. -/
theorem tsDensity_zero_beta_pos {αPos lamPos αNeg lamNeg x : ℝ}
    (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hx : 0 < x) :
    0 < tsDensity αPos 0 lamPos αNeg 0 lamNeg x := by
  rw [tsDensity_zero_beta_eq_whittakerW hαPos hlamPos hαNeg hlamNeg hx]
  have hlu : 0 < bgLamUnder lamPos lamNeg := add_pos hlamPos hlamNeg
  have hw := Real.whittakerW_pos (κ := bgAlphaOver αPos αNeg)
    (μ := bgAlphaUnder αPos αNeg - 1 / 2)
    (by simp [bgAlphaUnder_def, bgAlphaOver_def]; linarith) (mul_pos hlu hx)
  exact mul_pos (mul_pos (mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hlamPos _)
    (Real.rpow_pos_of_pos hlamNeg _)) (mul_pos (Real.rpow_pos_of_pos hlu _)
      (Real.Gamma_pos_of_pos hαPos))) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)) hw

private lemma bg_whittaker_hc_bounds {αPos αNeg c : ℝ}
    (hc : c ∈ Ioo (max (-bgAlphaUnder αPos αNeg) (bgAlphaUnder αPos αNeg - 1))
      (-bgAlphaOver αPos αNeg)) :
    -(1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ)).re < c ∧
      -(1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ)).re < c ∧
      c < (-((bgAlphaOver αPos αNeg : ℝ) : ℂ)).re := by
  have h1 := lt_of_le_of_lt (le_max_left _ _) hc.1
  have h2 := lt_of_le_of_lt (le_max_right _ _) hc.1
  simp only [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re, Complex.div_ofNat_re]
  exact ⟨by linarith, by linarith, hc.2⟩

private lemma bg_whittaker_mb_term_eq {αPos lamPos αNeg lamNeg x : ℝ}
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hx : 0 < x) (s : ℂ) :
    (Complex.Gamma (1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) + s) *
        Complex.Gamma (1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) + s) *
        Complex.Gamma (-((bgAlphaOver αPos αNeg : ℝ) : ℂ) - s) /
        (Complex.Gamma (1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) -
            ((bgAlphaOver αPos αNeg : ℝ) : ℂ)) *
          Complex.Gamma (1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) -
            ((bgAlphaOver αPos αNeg : ℝ) : ℂ)))) *
        (((lamPos + lamNeg) * x : ℝ) : ℂ) ^ (-s) =
      (Complex.Gamma (αNeg : ℂ) * Complex.Gamma ((1 - αPos : ℝ) : ℂ))⁻¹ *
        (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ)) *
        (Complex.Gamma (bgAlphaUnder αPos αNeg + s) *
          Complex.Gamma (1 - bgAlphaUnder αPos αNeg + s) *
          Complex.Gamma (-bgAlphaOver αPos αNeg - s) *
          (bgLamUnder lamPos lamNeg : ℂ) ^ (-s) *
          (x : ℂ) ^ (-s - 1 + bgAlphaUnder αPos αNeg)) := by
  have hlu : 0 < bgLamUnder lamPos lamNeg := add_pos hlamPos hlamNeg
  rw [show 1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) -
      ((bgAlphaOver αPos αNeg : ℝ) : ℂ) = (αNeg : ℂ) by
      simp [bgAlphaUnder_def, bgAlphaOver_def]; ring,
    show 1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) -
      ((bgAlphaOver αPos αNeg : ℝ) : ℂ) = ((1 - αPos : ℝ) : ℂ) by
      simp [bgAlphaUnder_def, bgAlphaOver_def]; ring,
    show 1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) + s =
      (bgAlphaUnder αPos αNeg : ℂ) + s by push_cast; ring,
    show 1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) + s =
      1 - (bgAlphaUnder αPos αNeg : ℂ) + s by push_cast; ring,
    ← bgLamUnder_def, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlu.le hx.le,
    show (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ)) *
        (x : ℂ) ^ (-s - 1 + bgAlphaUnder αPos αNeg) by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]; congr 1; ring,
    div_eq_mul_inv]
  ring

/-- Vertical integrability of the Bilateral Gamma density Mellin–Barnes integrand
(`\label{eq:MB-density-BG}`, `sections/6_particular_cases.tex`, lines 97–105). -/
theorem integrable_bgDensity_mbIntegrand {αPos lamPos αNeg lamNeg c x : ℝ}
    (hαPos1 : αPos < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hc : c ∈ Ioo (max (-bgAlphaUnder αPos αNeg) (bgAlphaUnder αPos αNeg - 1))
      (-bgAlphaOver αPos αNeg)) (hx : 0 < x) :
    Integrable (fun y : ℝ ↦
      Complex.Gamma (bgAlphaUnder αPos αNeg + ((c : ℂ) + y * Complex.I)) *
        Complex.Gamma (1 - bgAlphaUnder αPos αNeg + ((c : ℂ) + y * Complex.I)) *
        Complex.Gamma (-bgAlphaOver αPos αNeg - ((c : ℂ) + y * Complex.I)) *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c : ℂ) + y * Complex.I)) *
        (x : ℂ) ^ (-((c : ℂ) + y * Complex.I) - 1 + bgAlphaUnder αPos αNeg)) := by
  rcases bg_whittaker_hc_bounds hc with ⟨hc1, hc2, hc3⟩
  have hk := Complex.integrable_whittakerW_mellinBarnes_kernel hc1 hc2 hc3
    (mul_pos (add_pos hlamPos hlamNeg) hx)
  let D : ℂ := Complex.Gamma (αNeg : ℂ) * Complex.Gamma ((1 - αPos : ℝ) : ℂ)
  have hD_ne : D ≠ 0 := mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hαNeg))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  refine (hk.const_mul (D * (x : ℂ) ^ (bgAlphaUnder αPos αNeg - 1 : ℂ))).congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [bg_whittaker_mb_term_eq hlamPos hlamNeg hx, ← mul_assoc, ← mul_assoc,
    show D * (x : ℂ) ^ (bgAlphaUnder αPos αNeg - 1 : ℂ) *
        (D⁻¹ * (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ))) = 1 by
      rw [mul_assoc D, mul_left_comm ((x : ℂ) ^ _), ← Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr hx.ne'), add_neg_cancel, Complex.cpow_zero, mul_one,
        mul_inv_cancel₀ hD_ne],
    one_mul]

/-- **`\label{eq:MB-density-BG}`** (`sections/6_particular_cases.tex`, lines 97–105):
Mellin–Barnes representation of the Bilateral Gamma density for $0 < \alpha_+ < 1$,
$\alpha_- > 0$, $\lambda_+, \lambda_- > 0$, $x > 0$, and
$c \in (\max(-\underline{\alpha}, \underline{\alpha} - 1), -\overline{\alpha})$. -/
theorem tsDensity_zero_beta_eq_mellinBarnes {αPos lamPos αNeg lamNeg c x : ℝ}
    (hαPos0 : 0 < αPos) (hαPos1 : αPos < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg)
    (hc : c ∈ Ioo (max (-bgAlphaUnder αPos αNeg) (bgAlphaUnder αPos αNeg - 1))
      (-bgAlphaOver αPos αNeg)) (hx : 0 < x) :
    (tsDensity αPos 0 lamPos αNeg 0 lamNeg x : ℂ) =
      (bgMultiplier αPos lamPos αNeg lamNeg 1 : ℂ) * Complex.exp (-(lamPos : ℂ) * x) *
        Complex.verticalIntegral c (fun s : ℂ ↦
          Complex.Gamma (bgAlphaUnder αPos αNeg + s) *
            Complex.Gamma (1 - bgAlphaUnder αPos αNeg + s) *
            Complex.Gamma (-bgAlphaOver αPos αNeg - s) *
            (bgLamUnder lamPos lamNeg : ℂ) ^ (-s) *
            (x : ℂ) ^ (-s - 1 + bgAlphaUnder αPos αNeg)) := by
  have hlu : 0 < bgLamUnder lamPos lamNeg := add_pos hlamPos hlamNeg
  have hnr : ∀ m : ℕ, 1 ≤ m → αPos ≠ m := fun m hm h ↦ by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
  have hwhit := congrArg Complex.ofReal
    (tsDensity_zero_beta_eq_whittakerW_multiplier hαPos0 hnr hlamPos hαNeg hlamNeg hx)
  simp only [Complex.ofReal_mul] at hwhit
  rw [← Real.complex_whittakerW_ofReal _ _ (mul_pos hlu hx).le] at hwhit
  rcases bg_whittaker_hc_bounds hc with ⟨hc1, hc2, hc3⟩
  let D : ℂ := Complex.Gamma (αNeg : ℂ) * Complex.Gamma ((1 - αPos : ℝ) : ℂ)
  have hD_eq : (Real.Gamma (1 - αPos) : ℂ) * (Real.Gamma αNeg : ℂ) = D := by
    simp only [D, ← Complex.Gamma_ofReal]; ring
  have hD_ne : D ≠ 0 := mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hαNeg))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  let I : ℂ := ∫ y : ℝ, Complex.Gamma (bgAlphaUnder αPos αNeg + ((c : ℂ) + y * Complex.I)) *
    Complex.Gamma (1 - bgAlphaUnder αPos αNeg + ((c : ℂ) + y * Complex.I)) *
    Complex.Gamma (-bgAlphaOver αPos αNeg - ((c : ℂ) + y * Complex.I)) *
    (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c : ℂ) + y * Complex.I)) *
    (x : ℂ) ^ (-((c : ℂ) + y * Complex.I) - 1 + bgAlphaUnder αPos αNeg)
  rw [hwhit, Complex.ofReal_cpow hx.le, Complex.ofReal_exp,
    Complex.whittakerW_ofReal_eq_mellinBarnes hc1 hc2 hc3 (mul_pos hlu hx),
    Complex.verticalIntegral_def]
  have hpull : (∫ y : ℝ,
      (Complex.Gamma (1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) +
            ((c : ℂ) + y * Complex.I)) *
          Complex.Gamma (1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) +
            ((c : ℂ) + y * Complex.I)) *
          Complex.Gamma (-((bgAlphaOver αPos αNeg : ℝ) : ℂ) - ((c : ℂ) + y * Complex.I)) /
        (Complex.Gamma (1 / 2 + ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) -
            ((bgAlphaOver αPos αNeg : ℝ) : ℂ)) *
          Complex.Gamma (1 / 2 - ((bgAlphaUnder αPos αNeg - 1 / 2 : ℝ) : ℂ) -
            ((bgAlphaOver αPos αNeg : ℝ) : ℂ)))) *
        ((bgLamUnder lamPos lamNeg * x : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I))) =
      D⁻¹ * (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ)) * I := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [bgLamUnder_def]; exact bg_whittaker_mb_term_eq hlamPos hlamNeg hx _
  rw [hpull]
  have hexp_comb : Complex.exp ((-(lamPos - lamNeg) * x / 2 : ℝ) : ℂ) *
      Complex.exp (-((bgLamUnder lamPos lamNeg * x : ℝ) : ℂ) / 2) =
      Complex.exp (-(lamPos : ℂ) * x) := by
    rw [← Complex.exp_add]; congr 1; rw [bgLamUnder_def]; push_cast; ring
  have hx_can : (x : ℂ) ^ ((bgAlphaUnder αPos αNeg - 1 : ℝ) : ℂ) *
      (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ)) = 1 := by
    push_cast; rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]; simp
  calc (bgMultiplier αPos lamPos αNeg lamNeg 1 : ℂ) * (Real.Gamma (1 - αPos) : ℂ) *
          (Real.Gamma αNeg : ℂ) * (x : ℂ) ^ ((bgAlphaUnder αPos αNeg - 1 : ℝ) : ℂ) *
          Complex.exp ((-(lamPos - lamNeg) * x / 2 : ℝ) : ℂ) *
          (Complex.exp (-((bgLamUnder lamPos lamNeg * x : ℝ) : ℂ) / 2) *
            (2 * Real.pi : ℂ)⁻¹ *
            (D⁻¹ * (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ)) * I))
      = (bgMultiplier αPos lamPos αNeg lamNeg 1 : ℂ) *
          (Complex.exp ((-(lamPos - lamNeg) * x / 2 : ℝ) : ℂ) *
            Complex.exp (-((bgLamUnder lamPos lamNeg * x : ℝ) : ℂ) / 2)) *
          (D * D⁻¹) * ((x : ℂ) ^ ((bgAlphaUnder αPos αNeg - 1 : ℝ) : ℂ) *
            (x : ℂ) ^ (-(bgAlphaUnder αPos αNeg - 1 : ℂ))) *
          ((2 * Real.pi : ℂ)⁻¹ * I) := by rw [← hD_eq]; ring
    _ = _ := by rw [hexp_comb, mul_inv_cancel₀ hD_ne, hx_can, mul_one, mul_one]

/-! ### Part 3: Proposition 5.1 and Erratum -/

/-- Matrix $U^{\mathrm{BG}} \in \mathbb{R}^{4 \times 2}$ in Proposition 5.1
(`sections/6_particular_cases.tex`, lines 156–164). -/
def bgMatrixU : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 1, 0; -1, 0; -1, 1]
theorem bgMatrixU_def : bgMatrixU = !![1, 0; 1, 0; -1, 0; -1, 1] := by delta bgMatrixU; rfl

/-- Vector $\bm{u}^{\mathrm{BG}} \in \mathbb{R}^4$ in Proposition 5.1
(`sections/6_particular_cases.tex`, lines 165–172). -/
def bgVecU (αPos αNeg T : ℝ) : Fin 4 → ℝ :=
  ![bgAlphaUnder αPos αNeg * T, 1 - bgAlphaUnder αPos αNeg * T,
    -bgAlphaOver αPos αNeg * T, bgAlphaUnder αPos αNeg * T]
theorem bgVecU_def (αPos αNeg T : ℝ) :
    bgVecU αPos αNeg T =
      ![bgAlphaUnder αPos αNeg * T, 1 - bgAlphaUnder αPos αNeg * T,
        -bgAlphaOver αPos αNeg * T, bgAlphaUnder αPos αNeg * T] := by
  delta bgVecU; rfl

/-- Admissibility condition $U^{\mathrm{BG}} \bm{c} + \bm{u}^{\mathrm{BG}} > 0$ and
$\langle \bm{c}, (0, 1) \rangle > 0$ for Proposition 5.1
(`sections/6_particular_cases.tex`, line 173). -/
def IsBGAdmissibleContour (αPos αNeg T : ℝ) (c : Fin 2 → ℝ) : Prop :=
  (∀ p : Fin 4, 0 < (∑ k : Fin 2, bgMatrixU p k * c k) + bgVecU αPos αNeg T p) ∧ 0 < c 1

theorem isBGAdmissibleContour_iff {αPos αNeg T : ℝ} {c : Fin 2 → ℝ} :
    IsBGAdmissibleContour αPos αNeg T c ↔
      c 0 ∈ Ioo (max (-(bgAlphaUnder αPos αNeg * T)) (bgAlphaUnder αPos αNeg * T - 1))
        (-(bgAlphaOver αPos αNeg * T)) ∧
      0 < c 1 ∧ 0 < c 1 - c 0 + bgAlphaUnder αPos αNeg * T := by
  constructor
  · rintro ⟨h, hc1⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num [Fin.sum_univ_two, bgMatrixU_def, bgVecU_def] at h0 h1 h2 h3
    exact ⟨⟨max_lt_iff.mpr ⟨by linarith, by linarith⟩, by linarith⟩, hc1, by linarith⟩
  · rintro ⟨hc0, hc1, h3⟩
    have h0' := lt_of_le_of_lt (le_max_left _ _) hc0.1
    have h1' := lt_of_le_of_lt (le_max_right _ _) hc0.1
    have h2' := hc0.2
    refine ⟨fun p ↦ ?_, hc1⟩
    fin_cases p <;> norm_num [Fin.sum_univ_two, bgMatrixU_def, bgVecU_def] <;> linarith

private lemma continuous_Gamma_re_pos {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (hre : ∀ x, 0 < (f x).re) :
    Continuous (fun x ↦ Complex.Gamma (f x)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    ((Complex.differentiableAt_Gamma (f x) fun m h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [hre x, Nat.cast_nonneg (α := ℝ) m]).continuousAt).comp hf.continuousAt

private lemma continuous_ofReal_cpow_const {X : Type*} [TopologicalSpace X] {a : ℝ}
    (ha : 0 < a) {g : X → ℂ} (hg : Continuous g) : Continuous (fun x ↦ (a : ℂ) ^ g x) :=
  continuous_const.cpow hg fun _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha))

private lemma continuousOn_fst_cpow_of_pos {g : ℝ × ℝ → ℂ} (hg : Continuous g) (a : ℝ)
    (ha : 0 ≤ a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ g p) (Ioi a ×ˢ univ) := fun p hp ↦
  ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).cpow hg.continuousAt
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ha.trans_lt hp.1)))).continuousWithinAt

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ (-s) := by
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le (inv_nonneg.mpr hb.le), Complex.ofReal_inv,
    Complex.cpow_def_of_ne_zero (inv_ne_zero hb_ne), Complex.cpow_def_of_ne_zero hb_ne,
    ← Complex.ofReal_log hb.le,
    Complex.log_inv _ (by rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_ne_zero.symm),
    ← Complex.ofReal_log hb.le, neg_mul, mul_neg]

private lemma volume_restrict_Ioi_prod (a : ℝ) :
    (volume.restrict (Ioi a)).prod (volume : Measure ℝ) = volume.restrict (Ioi a ×ˢ univ) := by
  calc (volume.restrict (Ioi a)).prod (volume : Measure ℝ)
      = (volume.restrict (Ioi a)).prod (volume.restrict univ) := by rw [Measure.restrict_univ]
    _ = volume.restrict (Ioi a ×ˢ univ) := Measure.prod_restrict _ _

private lemma bg_contour_gamma_pos {αPos αNeg T : ℝ} {c : Fin 2 → ℝ}
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    c 0 ∈ Ioo (max (-bgAlphaUnder (αPos * T) (αNeg * T))
        (bgAlphaUnder (αPos * T) (αNeg * T) - 1)) (-bgAlphaOver (αPos * T) (αNeg * T)) ∧
      0 < c 0 + bgAlphaUnder αPos αNeg * T ∧ 0 < 1 - bgAlphaUnder αPos αNeg * T + c 0 ∧
      0 < -(bgAlphaOver αPos αNeg * T) - c 0 ∧ 0 < c 1 ∧
      0 < c 1 - c 0 + bgAlphaUnder αPos αNeg * T := by
  rcases isBGAdmissibleContour_iff.mp hc with ⟨hc0, hc1, hc3⟩
  have h0 := lt_of_le_of_lt (le_max_left _ _) hc0.1
  have h1 := lt_of_le_of_lt (le_max_right _ _) hc0.1
  exact ⟨by simpa [bgAlphaUnder_def, bgAlphaOver_def, add_mul, sub_mul, div_mul_eq_mul_div]
      using hc0,
    by linarith, by linarith, by linarith [hc0.2], hc1, hc3⟩

private lemma affGammaArg_bg (αPos αNeg T : ℝ) (s₀ s₁ : ℂ) :
    gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₀, s₁]) ![] =
      Complex.Gamma (bgAlphaUnder αPos αNeg * T + s₀) *
        Complex.Gamma (1 - bgAlphaUnder αPos αNeg * T + s₀) *
        Complex.Gamma (-bgAlphaOver αPos αNeg * T - s₀) *
        Complex.Gamma (-s₀ + s₁ + bgAlphaUnder αPos αNeg * T) := by
  simp only [gammaProdRatio_def, Fin.prod_univ_four, Fin.prod_univ_zero, div_one,
    affGammaArg_apply, Fin.sum_univ_two, bgMatrixU_def, bgVecU_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  simp only [one_mul, neg_mul, zero_mul, add_zero]
  ring_nf

private lemma bgMB_fubini_x_y2 {c₁ c₂ αUnderT lam x : ℝ}
    (hw_pos : 0 < c₂ - c₁ + αUnderT) (hlam : 0 < lam) (hx : 0 < x) (y₁ : ℝ) :
    Complex.exp (-(lam : ℂ) * x) * (x : ℂ) ^ (-((c₁ : ℂ) + y₁ * Complex.I) - 1 + αUnderT) =
      Complex.verticalIntegral c₂ (fun s₂ : ℂ ↦
        Complex.Gamma (-((c₁ : ℂ) + y₁ * Complex.I) + s₂ + αUnderT) *
          (lam : ℂ) ^ (((c₁ : ℂ) + y₁ * Complex.I) - s₂ - αUnderT) * (x : ℂ) ^ (-s₂ - 1)) := by
  set s₁ : ℂ := (c₁ : ℂ) + y₁ * Complex.I
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hmb := Complex.verticalIntegral_Gamma_mul_cpow_neg hw_pos (mul_pos hlam hx)
  have htrans : Complex.verticalIntegral (c₂ - c₁ + αUnderT)
        (fun w : ℂ ↦ Complex.Gamma w * ((lam * x : ℝ) : ℂ) ^ (-w)) =
      Complex.verticalIntegral c₂ (fun s₂ : ℂ ↦
        Complex.Gamma (-s₁ + s₂ + αUnderT) * ((lam * x : ℝ) : ℂ) ^ (s₁ - s₂ - αUnderT)) := by
    rw [Complex.verticalIntegral_def, Complex.verticalIntegral_def]; congr 1
    rw [← integral_sub_right_eq_self _ y₁]
    refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_); dsimp only
    rw [show (((c₂ - c₁ + αUnderT : ℝ) : ℂ) + ((y₂ - y₁ : ℝ) : ℂ) * Complex.I) =
        -s₁ + ((c₂ : ℂ) + y₂ * Complex.I) + αUnderT by simp only [s₁]; push_cast; ring,
      show -(-s₁ + ((c₂ : ℂ) + y₂ * Complex.I) + αUnderT) =
        s₁ - ((c₂ : ℂ) + y₂ * Complex.I) - αUnderT by ring]
  rw [show (-(lam : ℂ) * x) = ((-(lam * x) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    ← hmb, htrans, Complex.verticalIntegral_def, Complex.verticalIntegral_def,
    mul_assoc ((2 * Real.pi : ℂ)⁻¹), ← integral_mul_const]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_); dsimp only
  set s₂ : ℂ := (c₂ : ℂ) + y₂ * Complex.I
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlam.le hx.le, mul_assoc _ _ ((x : ℂ) ^ _),
    mul_assoc, ← Complex.cpow_add _ _ hx_ne,
    show s₁ - s₂ - αUnderT + (-s₁ - 1 + αUnderT) = -s₂ - 1 by ring]
  ring

private lemma integrable_bgMB_x_y2 {c₁ c₂ αUnderT lam k : ℝ} (hc₂ : 0 < c₂)
    (hw_pos : 0 < c₂ - c₁ + αUnderT) (hlam : 0 < lam) (hk : k < 0) (y₁ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      Complex.Gamma (-((c₁ : ℂ) + y₁ * Complex.I) + ((c₂ : ℂ) + p.2 * Complex.I) + αUnderT) *
        (lam : ℂ) ^ (((c₁ : ℂ) + y₁ * Complex.I) - ((c₂ : ℂ) + p.2 * Complex.I) - αUnderT) *
        (p.1 : ℂ) ^ (-((c₂ : ℂ) + p.2 * Complex.I) - 1))
      ((volume.restrict (Ioi (-k))).prod volume) := by
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have hg1 : Integrable (fun x : ℝ ↦ x ^ (-c₂ - 1)) (volume.restrict (Ioi (-k))) :=
    (integrableOn_Ioi_rpow_iff hk_pos).mpr (by linarith)
  have hg2_0 : Integrable (fun u : ℝ ↦
      Complex.Gamma (((c₂ - c₁ + αUnderT : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
    simpa using Complex.integrable_Gamma_mul_ofReal_cpow_neg_vertical (c := c₂ - c₁ + αUnderT)
      (x := 1) (fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos
  have hg2 : Integrable (fun y₂ : ℝ ↦
      Complex.Gamma (-((c₁ : ℂ) + y₁ * Complex.I) + ((c₂ : ℂ) + y₂ * Complex.I) + αUnderT)) :=
    (hg2_0.comp_sub_right y₁).congr (ae_of_all _ fun y₂ ↦ by
      dsimp only; congr 1; push_cast; ring)
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      Complex.Gamma (-((c₁ : ℂ) + y₁ * Complex.I) + ((c₂ : ℂ) + p.2 * Complex.I) + αUnderT) *
        (lam : ℂ) ^ (((c₁ : ℂ) + y₁ * Complex.I) - ((c₂ : ℂ) + p.2 * Complex.I) - αUnderT) *
        (p.1 : ℂ) ^ (-((c₂ : ℂ) + p.2 * Complex.I) - 1)) (Ioi (-k) ×ˢ univ) :=
    ((continuous_Gamma_re_pos (by fun_prop) fun _ ↦ by simp; linarith).continuousOn.mul
      (continuous_ofReal_cpow_const hlam (by fun_prop)).continuousOn).mul
      (continuousOn_fst_cpow_of_pos (by fun_prop) (-k) hk_pos.le)
  have hμ := volume_restrict_Ioi_prod (-k)
  refine (hg1.mul_prod (hg2.norm.const_mul (lam ^ (c₁ - c₂ - αUnderT)))).mono'
    (hμ ▸ hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)) ?_
  rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam,
    Complex.norm_cpow_eq_rpow_re_of_pos (hk_pos.trans hp.1), Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Complex.neg_re, Complex.one_re]
  ring_nf; exact le_rfl

private def bgMBGamma3 (αPos αNeg T : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma (bgAlphaUnder αPos αNeg * T + s) *
    Complex.Gamma (1 - bgAlphaUnder αPos αNeg * T + s) *
    Complex.Gamma (-bgAlphaOver αPos αNeg * T - s)

private lemma continuous_bgMBGamma3 {αPos αNeg T c : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hre : ∀ p, (f p).re = c)
    (h0 : 0 < c + bgAlphaUnder αPos αNeg * T) (h1 : 0 < 1 - bgAlphaUnder αPos αNeg * T + c)
    (h2 : 0 < -(bgAlphaOver αPos αNeg * T) - c) :
    Continuous (fun p ↦ bgMBGamma3 αPos αNeg T (f p)) :=
  ((continuous_Gamma_re_pos (by fun_prop) fun p ↦ by simp [hre p]; linarith).mul
    (continuous_Gamma_re_pos (by fun_prop) fun p ↦ by simp [hre p]; linarith)).mul
    (continuous_Gamma_re_pos (by fun_prop) fun p ↦ by simp [hre p]; linarith)

private lemma integrable_shear_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * g (p.2 - p.1)) := by
  let φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun q ↦ (q.1, q.2 + q.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
  have hmp : MeasurePreserving φ (volume.prod volume) (volume.prod volume) := by
    refine ⟨φ.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply φ.measurable hs, Measure.prod_apply hs,
      Measure.prod_apply (φ.measurable hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [show Prod.mk x ⁻¹' (⇑φ ⁻¹' s) = (fun y ↦ y - x) ⁻¹' (Prod.mk x ⁻¹' s) by ext y; simp [φ],
      ← Measure.map_apply (measurable_sub_const x) (measurable_prodMk_left hs),
      (MeasureTheory.measurePreserving_sub_right volume x).map_eq]
  exact ((hmp.integrable_comp_emb φ.measurableEmbedding).mpr (hf.mul_prod hg)).congr
    (ae_of_all _ fun _ ↦ rfl)

private lemma bg_gamma3_integrable {αPos lamPos αNeg lamNeg T : ℝ} {c : Fin 2 → ℝ}
    (hαPos1 : αPos * T < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg * T)
    (hlamNeg : 0 < lamNeg) (hc : IsBGAdmissibleContour αPos αNeg T c) :
    Integrable (fun y₁ : ℝ ↦
      ‖bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + y₁ * Complex.I) *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c 0 : ℂ) + y₁ * Complex.I))‖) := by
  refine (integrable_bgDensity_mbIntegrand hαPos1 hlamPos hαNeg hlamNeg
    (bg_contour_gamma_pos hc).1 one_pos).norm.congr (ae_of_all _ fun y₁ ↦ ?_)
  dsimp only [bgMBGamma3]
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos one_pos, Real.one_rpow, mul_one,
    bgAlphaUnder_def, bgAlphaOver_def]
  congr 2 <;> push_cast <;> ring_nf

private lemma integrable_bgMB_2d {αPos lamPos αNeg lamNeg T lam k : ℝ} {c : Fin 2 → ℝ}
    (hαPos1 : αPos * T < 1) (hlamPos : 0 < lamPos) (hαNeg : 0 < αNeg * T)
    (hlamNeg : 0 < lamNeg) (hlam : 0 < lam) (hk : k < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    Integrable (fun y : Fin 2 → ℝ ↦
      gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) (mbContourPoint c y)) ![] /
          (mbContourPoint c y 1) *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-mbContourPoint c y 0) *
        (lam : ℂ) ^ (mbContourPoint c y 0 - mbContourPoint c y 1 -
          bgAlphaUnder αPos αNeg * T) *
        ((-k : ℝ) : ℂ) ^ (-mbContourPoint c y 1)) := by
  rcases bg_contour_gamma_pos hc with ⟨_, h0_pos, h1_pos, h2_pos, hc1, hc3⟩
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have hlu : 0 < bgLamUnder lamPos lamNeg := add_pos hlamPos hlamNeg
  have h1_norm : Integrable (fun y₁ : ℝ ↦
      ‖bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + y₁ * Complex.I)‖) := by
    refine ((bg_gamma3_integrable hαPos1 hlamPos hαNeg hlamNeg hc).const_mul
      (bgLamUnder lamPos lamNeg ^ c 0)).congr (ae_of_all _ fun y₁ ↦ ?_)
    dsimp only; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlu]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [mul_left_comm, ← Real.rpow_add hlu, add_neg_cancel, Real.rpow_zero, mul_one]
  have h2_norm : Integrable (fun u : ℝ ↦
      ‖Complex.Gamma (((c 1 - c 0 + bgAlphaUnder αPos αNeg * T : ℝ) : ℂ) +
        (u : ℂ) * Complex.I)‖) := by
    simpa using (Complex.integrable_Gamma_mul_ofReal_cpow_neg_vertical
      (c := c 1 - c 0 + bgAlphaUnder αPos αNeg * T) (x := 1)
      (fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos).norm
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  rw [← (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.integrable_comp_emb
    e.symm.measurableEmbedding]
  let G : ℝ × ℝ → ℂ := fun q ↦
    bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + q.1 * Complex.I) *
      Complex.Gamma (-((c 0 : ℂ) + q.1 * Complex.I) + ((c 1 : ℂ) + q.2 * Complex.I) +
        bgAlphaUnder αPos αNeg * T) / ((c 1 : ℂ) + q.2 * Complex.I) *
      (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c 0 : ℂ) + q.1 * Complex.I)) *
      (lam : ℂ) ^ (((c 0 : ℂ) + q.1 * Complex.I) - ((c 1 : ℂ) + q.2 * Complex.I) -
        bgAlphaUnder αPos αNeg * T) * ((-k : ℝ) : ℂ) ^ (-((c 1 : ℂ) + q.2 * Complex.I))
  have hG_eq : ((fun y : Fin 2 → ℝ ↦
      gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) (mbContourPoint c y)) ![] /
          (mbContourPoint c y 1) * (bgLamUnder lamPos lamNeg : ℂ) ^ (-mbContourPoint c y 0) *
        (lam : ℂ) ^ (mbContourPoint c y 0 - mbContourPoint c y 1 - bgAlphaUnder αPos αNeg * T) *
        ((-k : ℝ) : ℂ) ^ (-mbContourPoint c y 1)) ∘ e.symm) = G := by
    ext q; dsimp only [Function.comp_apply, G, bgMBGamma3]
    have hpt : mbContourPoint c (e.symm q) =
        ![(c 0 : ℂ) + q.1 * Complex.I, (c 1 : ℂ) + q.2 * Complex.I] := by
      ext i; fin_cases i <;> simp [mbContourPoint_apply, e]
    rw [hpt, affGammaArg_bg]; rfl
  rw [hG_eq]
  have hcont : Continuous G := by
    have hγ := continuous_bgMBGamma3 (αPos := αPos) (αNeg := αNeg) (T := T) (c := c 0)
      (f := fun q : ℝ × ℝ ↦ (c 0 : ℂ) + q.1 * Complex.I) (by fun_prop) (fun _ ↦ by simp)
      h0_pos h1_pos h2_pos
    have hγ3 : Continuous (fun q : ℝ × ℝ ↦
        Complex.Gamma (-((c 0 : ℂ) + q.1 * Complex.I) + ((c 1 : ℂ) + q.2 * Complex.I) +
          bgAlphaUnder αPos αNeg * T)) :=
      continuous_Gamma_re_pos (by fun_prop) fun _ ↦ by simp; linarith
    have hp0 := continuous_ofReal_cpow_const hlu (by fun_prop :
      Continuous fun q : ℝ × ℝ ↦ -((c 0 : ℂ) + q.1 * Complex.I))
    have hp1 := continuous_ofReal_cpow_const hlam (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      ((c 0 : ℂ) + q.1 * Complex.I) - ((c 1 : ℂ) + q.2 * Complex.I) - bgAlphaUnder αPos αNeg * T)
    have hp2 := continuous_ofReal_cpow_const hk_pos (by fun_prop :
      Continuous fun q : ℝ × ℝ ↦ -((c 1 : ℂ) + q.2 * Complex.I))
    have hs2 : ∀ q : ℝ × ℝ, (c 1 : ℂ) + q.2 * Complex.I ≠ 0 := fun q h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (((hγ.mul hγ3).div (by fun_prop) hs2).mul hp0).mul (hp1.mul hp2) |>.congr fun _ ↦ by
      simp only [Pi.mul_apply, Pi.div_apply]; ring
  let C0 : ℝ := (c 1)⁻¹ * bgLamUnder lamPos lamNeg ^ (-c 0) *
    lam ^ (c 0 - c 1 - bgAlphaUnder αPos αNeg * T) * (-k) ^ (-c 1)
  refine ((integrable_shear_sub (h1_norm.const_mul C0) h2_norm).congr
    (ae_of_all _ fun _ ↦ rfl)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  have hinv_le : ‖((c 1 : ℂ) + p.2 * Complex.I)⁻¹‖ ≤ (c 1)⁻¹ :=
    norm_inv ((c 1 : ℂ) + p.2 * Complex.I) ▸
      inv_anti₀ hc1 (by simpa using Complex.re_le_norm ((c 1 : ℂ) + p.2 * Complex.I))
  have hG_rw : G p = bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + p.1 * Complex.I) *
      Complex.Gamma (((c 1 - c 0 + bgAlphaUnder αPos αNeg * T : ℝ) : ℂ) +
        ((p.2 - p.1 : ℝ) : ℂ) * Complex.I) * ((c 1 : ℂ) + p.2 * Complex.I)⁻¹ *
      (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c 0 : ℂ) + p.1 * Complex.I)) *
      (lam : ℂ) ^ (((c 0 : ℂ) + p.1 * Complex.I) - ((c 1 : ℂ) + p.2 * Complex.I) -
        bgAlphaUnder αPos αNeg * T) * ((-k : ℝ) : ℂ) ^ (-((c 1 : ℂ) + p.2 * Complex.I)) := by
    dsimp only [G]
    rw [div_eq_mul_inv,
      show -((c 0 : ℂ) + ↑p.1 * Complex.I) + ((c 1 : ℂ) + ↑p.2 * Complex.I) +
          ↑(bgAlphaUnder αPos αNeg) * ↑T =
        ↑(c 1 - c 0 + bgAlphaUnder αPos αNeg * T) + ↑(p.2 - p.1) * Complex.I by
        push_cast; ring,
      show (((c 0 : ℂ) + ↑p.1 * Complex.I) - ((c 1 : ℂ) + ↑p.2 * Complex.I) -
          ↑(bgAlphaUnder αPos αNeg) * ↑T) =
        ((c 0 : ℂ) + ↑p.1 * Complex.I - (↑(c 1) + ↑p.2 * Complex.I) -
          ↑(bgAlphaUnder αPos αNeg * T)) by push_cast; ring]
  rw [hG_rw, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hlu, Complex.norm_cpow_eq_rpow_re_of_pos hlam,
    Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
  simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.add_re, Complex.I_re, Complex.I_im, mul_one, add_zero]
  let n1 := ‖bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + p.1 * Complex.I)‖
  let n2 := ‖Complex.Gamma (((c 1 - c 0 + bgAlphaUnder αPos αNeg * T : ℝ) : ℂ) +
      ((p.2 - p.1 : ℝ) : ℂ) * Complex.I)‖
  calc n1 * n2 * ‖((c 1 : ℂ) + p.2 * Complex.I)⁻¹‖ * bgLamUnder lamPos lamNeg ^ (-c 0) *
          lam ^ (c 0 - c 1 - bgAlphaUnder αPos αNeg * T) * (-k) ^ (-c 1)
      ≤ n1 * n2 * (c 1)⁻¹ * bgLamUnder lamPos lamNeg ^ (-c 0) *
          lam ^ (c 0 - c 1 - bgAlphaUnder αPos αNeg * T) * (-k) ^ (-c 1) := by gcongr
    _ = C0 * n1 * n2 := by dsimp only [C0]; ring

private lemma integral_Ioi_exp_neg_mul_bgDensity_mellinBarnes
    {αPos lamPos αNeg lamNeg T lam k : ℝ} {c : Fin 2 → ℝ}
    (hαPos0 : 0 < αPos * T) (hαPos1 : αPos * T < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg * T) (hlamNeg : 0 < lamNeg) (hlam : 0 < lam) (hk : k < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    (∫ x in Ioi (-k), (Real.exp ((lamPos - lam) * x) *
        tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x : ℂ)) =
      (bgMultiplier αPos lamPos αNeg lamNeg T : ℂ) *
        Complex.verticalIntegral (c 0) (fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
            gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
              (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
              (lam : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg * T) *
              ((-k : ℝ) : ℂ) ^ (-s₂))) := by
  rcases bg_contour_gamma_pos hc with ⟨hc0', h0_pos, h1_pos, h2_pos, hc1, hc3⟩
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have hlu : 0 < bgLamUnder lamPos lamNeg := add_pos hlamPos hlamNeg
  have hm_eq : bgMultiplier (αPos * T) lamPos (αNeg * T) lamNeg 1 =
      bgMultiplier αPos lamPos αNeg lamNeg T := by
    simp [bgMultiplier_def, bgAlphaUnder_def]; ring_nf
  have hden_pt : ∀ x ∈ Ioi (-k),
      (Real.exp ((lamPos - lam) * x) : ℂ) *
          (tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x : ℂ) =
        (bgMultiplier αPos lamPos αNeg lamNeg T : ℂ) * (2 * Real.pi : ℂ)⁻¹ *
          ∫ y₁ : ℝ, bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + y₁ * Complex.I) *
              (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c 0 : ℂ) + y₁ * Complex.I)) *
              (Complex.exp (-(lam : ℂ) * x) *
                (x : ℂ) ^ (-((c 0 : ℂ) + y₁ * Complex.I) - 1 + bgAlphaUnder αPos αNeg * T)) := by
    intro x hx
    have hmb := tsDensity_zero_beta_eq_mellinBarnes hαPos0 hαPos1 hlamPos hαNeg hlamNeg hc0'
      (hk_pos.trans hx)
    simp_rw [bgAlphaUnder_mul_time, bgAlphaOver_mul_time, Complex.ofReal_mul] at hmb
    rw [Complex.ofReal_exp, hmb, hm_eq, Complex.verticalIntegral_def]
    have hexp_c : Complex.exp (((lamPos - lam) * x : ℝ) : ℂ) * Complex.exp (-(lamPos : ℂ) * x) =
        Complex.exp (-(lam : ℂ) * x) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show Complex.exp (((lamPos - lam) * x : ℝ) : ℂ) *
        ((bgMultiplier αPos lamPos αNeg lamNeg T : ℂ) * Complex.exp (-(lamPos : ℂ) * x) *
          ((2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, _)) =
        (bgMultiplier αPos lamPos αNeg lamNeg T : ℂ) * (2 * Real.pi : ℂ)⁻¹ *
          (Complex.exp (-(lam : ℂ) * x) * ∫ y : ℝ, _) by rw [← hexp_c]; ring,
      ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y₁ ↦ ?_); dsimp only [bgMBGamma3]
    rw [neg_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hden_pt, integral_const_mul]
  have hx_exp : Integrable (fun x : ℝ ↦
      Real.exp (-lam * x) * x ^ (-c 0 - 1 + bgAlphaUnder αPos αNeg * T))
      (volume.restrict (Ioi (-k))) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -c 0 + bgAlphaUnder αPos αNeg * T)
      hlam hk_pos).congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ioi
  have hfub1 : Integrable (fun p : ℝ × ℝ ↦
      bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + p.2 * Complex.I) *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c 0 : ℂ) + p.2 * Complex.I)) *
        (Complex.exp (-(lam : ℂ) * p.1) *
          (p.1 : ℂ) ^ (-((c 0 : ℂ) + p.2 * Complex.I) - 1 + bgAlphaUnder αPos αNeg * T)))
      ((volume.restrict (Ioi (-k))).prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        bgMBGamma3 αPos αNeg T ((c 0 : ℂ) + p.2 * Complex.I) *
          (bgLamUnder lamPos lamNeg : ℂ) ^ (-((c 0 : ℂ) + p.2 * Complex.I)) *
          (Complex.exp (-(lam : ℂ) * p.1) *
            (p.1 : ℂ) ^ (-((c 0 : ℂ) + p.2 * Complex.I) - 1 + bgAlphaUnder αPos αNeg * T)))
        (Ioi (-k) ×ˢ univ) :=
      ((continuous_bgMBGamma3 (f := fun p : ℝ × ℝ ↦ (c 0 : ℂ) + p.2 * Complex.I)
          (by fun_prop) (fun _ ↦ by simp) h0_pos h1_pos h2_pos).mul
        (continuous_ofReal_cpow_const hlu (by fun_prop))).continuousOn.mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(lam : ℂ) * p.1)).continuousOn.mul
          (continuousOn_fst_cpow_of_pos (by fun_prop) (-k) hk_pos.le))
    have hμ := volume_restrict_Ioi_prod (-k)
    refine (hx_exp.mul_prod (bg_gamma3_integrable hαPos1 hlamPos hαNeg hlamNeg hc)).mono'
      (hμ ▸ hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)) ?_
    rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    simp only [norm_mul, Complex.norm_exp,
      Complex.norm_cpow_eq_rpow_re_of_pos (hk_pos.trans hp.1), Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.sub_re,
      Complex.I_re, Complex.I_im, mul_one, add_zero, Complex.one_re]
    ring_nf; exact le_rfl
  change _ * ∫ x in Ioi (-k), ∫ y₁ : ℝ, _ = _
  rw [MeasureTheory.integral_integral_swap hfub1, Complex.verticalIntegral_def,
    mul_assoc (bgMultiplier αPos lamPos αNeg lamNeg T : ℂ)]
  congr 2; refine integral_congr_ae (ae_of_all _ fun y₁ ↦ ?_)
  dsimp only; rw [integral_const_mul]
  have hstep2 : (∫ x in Ioi (-k), Complex.exp (-(lam : ℂ) * x) *
        (x : ℂ) ^ (-((c 0 : ℂ) + y₁ * Complex.I) - 1 + bgAlphaUnder αPos αNeg * T)) =
      Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
        Complex.Gamma (-((c 0 : ℂ) + y₁ * Complex.I) + s₂ + bgAlphaUnder αPos αNeg * T) / s₂ *
          (lam : ℂ) ^ (((c 0 : ℂ) + y₁ * Complex.I) - s₂ - bgAlphaUnder αPos αNeg * T) *
          ((-k : ℝ) : ℂ) ^ (-s₂)) := by
    have h0 : ∀ x : ℝ, 0 < x → Complex.exp (-(lam : ℂ) * x) *
        (x : ℂ) ^ (-((c 0 : ℂ) + y₁ * Complex.I) - 1 + bgAlphaUnder αPos αNeg * T) =
        Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
          Complex.Gamma (-((c 0 : ℂ) + y₁ * Complex.I) + s₂ + bgAlphaUnder αPos αNeg * T) *
            (lam : ℂ) ^ (((c 0 : ℂ) + y₁ * Complex.I) - s₂ - bgAlphaUnder αPos αNeg * T) *
            (x : ℂ) ^ (-s₂ - 1)) := fun x hx ↦ by
      simpa using bgMB_fubini_x_y2 (c₁ := c 0) (c₂ := c 1)
        (αUnderT := bgAlphaUnder αPos αNeg * T) hc3 hlam hx y₁
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ h0 x (hk_pos.trans hx)]
    simp_rw [Complex.verticalIntegral_def]
    rw [integral_const_mul]; congr 1
    rw [MeasureTheory.integral_integral_swap
      ((integrable_bgMB_x_y2 hc1 hc3 hlam hk y₁).congr (ae_of_all _ fun ⟨_, _⟩ ↦ by
        dsimp only [Function.uncurry]; push_cast; rfl))]
    refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_); dsimp only
    set s₂ : ℂ := (c 1 : ℂ) + y₂ * Complex.I
    have hs₂_ne : s₂ ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [s₂] at this; linarith
    have hint := integral_Ioi_cpow_of_lt (a := -s₂ - 1) (by simp [s₂]; linarith) hk_pos
    rw [integral_const_mul, hint, show -s₂ - 1 + 1 = -s₂ by ring]; field_simp [hs₂_ne]
  rw [hstep2, Complex.verticalIntegral_def, Complex.verticalIntegral_def,
    mul_left_comm _ (2 * Real.pi : ℂ)⁻¹, ← integral_const_mul]
  congr 2; ext y₂; rw [affGammaArg_bg]; dsimp only [bgMBGamma3]; ring

/-- **Proposition 5.1** (`\label{eq:MB-digital-BG}`, `sections/6_particular_cases.tex`,
lines 131–154), CN call (iterated `verticalIntegral` form, with the required $T$ in the
exponent $\lambda_+^{s_1 - s_2 - \underline{\alpha} T}$). -/
theorem bgCNPrice_eq_mellinBarnes {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos0 : 0 < αPos * T) (hαPos1 : αPos * T < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    (bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T : ℂ) =
      (bgMultiplier αPos lamPos αNeg lamNeg T * Real.exp (-r * T) : ℂ) *
        Complex.verticalIntegral (c 0) (fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
            gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
              (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
              (lamPos : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg * T) *
              ((-k : ℝ) : ℂ) ^ (-s₂))) := by
  intro k
  have h1 := bgCNPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK
    (pos_of_mul_pos_left hαPos0 hT.le) hlamPos hαNeg hlamNeg hT
  have h2 := integral_Ioi_exp_neg_mul_bgDensity_mellinBarnes hαPos0 hαPos1
    (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT) hlamNeg (zero_lt_one.trans hlamPos) hk hc
  simp only [sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] at h2
  have hcast : ((∫ x in Ioi (-k), tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x : ℝ) : ℂ) =
      ∫ x in Ioi (-k), (tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [h1, Complex.ofReal_mul,
    show logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T = k from rfl,
    hcast, h2]
  push_cast; ring

/-- **Proposition 5.1** (`\label{eq:MB-digital-BG}`, `sections/6_particular_cases.tex`,
lines 131–154), AN call (iterated `verticalIntegral` form, with the required $T$ in the
exponent $(\lambda_+ - 1)^{s_1 - s_2 - \underline{\alpha} T}$). -/
theorem bgANPrice_eq_mellinBarnes {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos0 : 0 < αPos * T) (hαPos1 : αPos * T < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    (bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T : ℂ) =
      (K * bgMultiplier αPos lamPos αNeg lamNeg T * Real.exp (k - r * T) : ℂ) *
        Complex.verticalIntegral (c 0) (fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
            gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
              (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
              ((lamPos - 1 : ℝ) : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg * T) *
              ((-k : ℝ) : ℂ) ^ (-s₂))) := by
  intro k
  have h1 := bgANPrice_eq_integral_Ioi (r := r) (q := q) hS₀ hK
    (pos_of_mul_pos_left hαPos0 hT.le) hlamPos hαNeg hlamNeg hT
  have h2 := integral_Ioi_exp_neg_mul_bgDensity_mellinBarnes hαPos0 hαPos1
    (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT) hlamNeg (sub_pos.mpr hlamPos) hk hc
  simp only [sub_sub_cancel, one_mul, ← Complex.ofReal_mul] at h2
  have hcast : ((∫ x in Ioi (-k), Real.exp x *
        tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x : ℝ) : ℂ) =
      ∫ x in Ioi (-k), ((Real.exp x *
        tsDensity (αPos * T) 0 lamPos (αNeg * T) 0 lamNeg x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [h1, Complex.ofReal_mul, Complex.ofReal_mul,
    show logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T = k from rfl,
    hcast, h2]
  push_cast; ring

private lemma bg_vertical_eq_mellinBarnesIntegral {αPos lamPos αNeg lamNeg T lam k : ℝ}
    {c : Fin 2 → ℝ} (hαPos1 : αPos * T < 1) (hlamPos : 0 < lamPos)
    (hαNeg : 0 < αNeg * T) (hlamNeg : 0 < lamNeg) (hlam : 0 < lam) (hk : k < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    Complex.verticalIntegral (c 0) (fun s₁ : ℂ ↦
      Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
        gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
          (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
          (lam : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg * T) *
          ((-k : ℝ) : ℂ) ^ (-s₂))) =
      ((lam ^ (-bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
        mellinBarnesIntegral (n := 2) (mu := 5) (md := 1) (lu := 2) (ld := 2) le_rfl le_rfl
          !![1, 0; 1, 0; -1, 0; -1, 1; 0, 1]
          ![bgAlphaUnder αPos αNeg * T, 1 - bgAlphaUnder αPos αNeg * T,
            -bgAlphaOver αPos αNeg * T, bgAlphaUnder αPos αNeg * T, 0]
          !![0, 1] ![1] c ![lam / bgLamUnder lamPos lamNeg, (lam * (-k))⁻¹] := by
  have hlu : 0 < bgLamUnder lamPos lamNeg := add_pos hlamPos hlamNeg
  have hk_pos : 0 < -k := neg_pos.mpr hk
  have hc1 := (isBGAdmissibleContour_iff.mp hc).2.1
  have hfin2 := (multiVerticalIntegral_fin_two c (fun s : Fin 2 → ℂ ↦
      gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) s) ![] / s 1 *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-s 0) *
        (lam : ℂ) ^ (s 0 - s 1 - bgAlphaUnder αPos αNeg * T) * ((-k : ℝ) : ℂ) ^ (-s 1))
      (integrable_bgMB_2d hαPos1 hlamPos hαNeg hlamNeg hlam hk hc)).symm
  rw [show (Complex.verticalIntegral (c 0) fun s₁ ↦ Complex.verticalIntegral (c 1) fun s₂ ↦
      gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
        (lam : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg * T) * ((-k : ℝ) : ℂ) ^ (-s₂)) =
      multiVerticalIntegral c _ from hfin2,
    mellinBarnesIntegral_eq, multiVerticalIntegral_def, multiVerticalIntegral_def]
  have hcan : ((lam ^ (-bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
      ((lam ^ (bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow hlam.le, Complex.ofReal_cpow hlam.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam.ne')]; simp
  rw [← one_mul (((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ y : Fin 2 → ℝ, _), ← hcan, mul_assoc,
    mul_left_comm ((lam ^ (bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ), ← integral_const_mul]
  congr 2; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  set s := mbContourPoint c y
  have hs1_ne : s 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith
  have hG_ne : Complex.Gamma (s 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [s, mbContourPoint_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact hc1)
  have hq0 := ofReal_div_cpow hlam hlu (s 0)
  have hq1 : (((lam * (-k))⁻¹ : ℝ) : ℂ) ^ (s 1) =
      (lam : ℂ) ^ (-s 1) * ((-k : ℝ) : ℂ) ^ (-s 1) := by
    rw [← one_div, ofReal_div_cpow one_pos (mul_pos hlam hk_pos), Complex.ofReal_one,
      Complex.one_cpow, one_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hlam.le hk_pos.le]
  have hpt : (fun s : Fin 2 → ℂ ↦ ![s 0, s 1]) s = s := by ext i; fin_cases i <;> rfl
  rw [← hpt, affGammaArg_bg, hpt]
  have h5 : gammaProdRatio (affGammaArg !![1, 0; 1, 0; -1, 0; -1, 1; 0, 1]
        ![bgAlphaUnder αPos αNeg * T, 1 - bgAlphaUnder αPos αNeg * T,
          -bgAlphaOver αPos αNeg * T, bgAlphaUnder αPos αNeg * T, 0] (vecPrefix 2 le_rfl s))
      (affGammaArg !![0, 1] ![1] (vecPrefix 2 le_rfl s)) =
      (bgMBGamma3 αPos αNeg T (s 0) * Complex.Gamma (-s 0 + s 1 + bgAlphaUnder αPos αNeg * T) *
        Complex.Gamma (s 1)) / Complex.Gamma (s 1 + 1) := by
    simp only [bgMBGamma3, gammaProdRatio_def, Fin.prod_univ_five, Fin.prod_univ_one,
      vecPrefix_apply, affGammaArg_apply, Fin.sum_univ_two]
    norm_num; ring_nf
  rw [h5]; simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hq0, hq1, Complex.Gamma_add_one (s 1) hs1_ne]
  have hlam_eq : ((lam ^ (bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
      (lam : ℂ) ^ (s 0 - s 1 - (bgAlphaUnder αPos αNeg : ℂ) * T) =
      (lam : ℂ) ^ (s 0) * (lam : ℂ) ^ (-s 1) := by
    rw [Complex.ofReal_cpow hlam.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam.ne'),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam.ne')]
    congr 1; push_cast; ring
  calc ((lam ^ (bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
        (Complex.Gamma (bgAlphaUnder αPos αNeg * T + s 0) *
          Complex.Gamma (1 - bgAlphaUnder αPos αNeg * T + s 0) *
          Complex.Gamma (-bgAlphaOver αPos αNeg * T - s 0) *
          Complex.Gamma (-s 0 + s 1 + bgAlphaUnder αPos αNeg * T) / s 1 *
          (bgLamUnder lamPos lamNeg : ℂ) ^ (-s 0) *
          (lam : ℂ) ^ (s 0 - s 1 - bgAlphaUnder αPos αNeg * T) * ((-k : ℝ) : ℂ) ^ (-s 1))
      = (bgMBGamma3 αPos αNeg T (s 0) *
          Complex.Gamma (-s 0 + s 1 + bgAlphaUnder αPos αNeg * T) / s 1 *
          (bgLamUnder lamPos lamNeg : ℂ) ^ (-s 0) *
          (((lam ^ (bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
            (lam : ℂ) ^ (s 0 - s 1 - (bgAlphaUnder αPos αNeg : ℂ) * T)) *
          ((-k : ℝ) : ℂ) ^ (-s 1)) := by dsimp only [bgMBGamma3]; push_cast; ring
    _ = _ := by rw [hlam_eq]; field_simp [hs1_ne, hG_ne]

/-- **Proposition 5.1** (`\label{eq:MB-digital-BG}`, `sections/6_particular_cases.tex`,
lines 131–154), CN call (`mellinBarnesIntegral` form). -/
theorem bgCNPrice_eq_mellinBarnesIntegral {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos0 : 0 < αPos * T) (hαPos1 : αPos * T < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    (bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T : ℂ) =
      ((bgMultiplier αPos lamPos αNeg lamNeg T * Real.exp (-r * T) *
          lamPos ^ (-bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
        mellinBarnesIntegral (n := 2) (mu := 5) (md := 1) (lu := 2) (ld := 2) le_rfl le_rfl
          !![1, 0; 1, 0; -1, 0; -1, 1; 0, 1]
          ![bgAlphaUnder αPos αNeg * T, 1 - bgAlphaUnder αPos αNeg * T,
            -bgAlphaOver αPos αNeg * T, bgAlphaUnder αPos αNeg * T, 0]
          !![0, 1] ![1] c ![lamPos / bgLamUnder lamPos lamNeg, (lamPos * (-k))⁻¹] := by
  intro k
  rw [bgCNPrice_eq_mellinBarnes hS₀ hK hαPos0 hαPos1 hlamPos hαNeg hlamNeg hT hk hc,
    bg_vertical_eq_mellinBarnesIntegral hαPos1 (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT)
      hlamNeg (zero_lt_one.trans hlamPos) hk hc]
  push_cast; ring

/-- **Proposition 5.1** (`\label{eq:MB-digital-BG}`, `sections/6_particular_cases.tex`,
lines 131–154), AN call (`mellinBarnesIntegral` form). -/
theorem bgANPrice_eq_mellinBarnesIntegral {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ} {c : Fin 2 → ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos0 : 0 < αPos * T) (hαPos1 : αPos * T < 1)
    (hlamPos : 1 < lamPos) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T < 0)
    (hc : IsBGAdmissibleContour αPos αNeg T c) :
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    (bgANPrice S₀ K r q αPos lamPos αNeg lamNeg T : ℂ) =
      ((K * bgMultiplier αPos lamPos αNeg lamNeg T * Real.exp (k - r * T) *
          (lamPos - 1) ^ (-bgAlphaUnder αPos αNeg * T) : ℝ) : ℂ) *
        mellinBarnesIntegral (n := 2) (mu := 5) (md := 1) (lu := 2) (ld := 2) le_rfl le_rfl
          !![1, 0; 1, 0; -1, 0; -1, 1; 0, 1]
          ![bgAlphaUnder αPos αNeg * T, 1 - bgAlphaUnder αPos αNeg * T,
            -bgAlphaOver αPos αNeg * T, bgAlphaUnder αPos αNeg * T, 0]
          !![0, 1] ![1] c
          ![(lamPos - 1) / bgLamUnder lamPos lamNeg, ((lamPos - 1) * (-k))⁻¹] := by
  intro k
  rw [bgANPrice_eq_mellinBarnes hS₀ hK hαPos0 hαPos1 hlamPos hαNeg hlamNeg hT hk hc,
    bg_vertical_eq_mellinBarnesIntegral hαPos1 (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT)
      hlamNeg (sub_pos.mpr hlamPos) hk hc]
  push_cast; ring

private lemma bgCNPrice_pos {S₀ K r q αPos lamPos αNeg lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hlamPos : 1 < lamPos)
    (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) (hT : 0 < T) :
    0 < bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T := by
  rw [bgCNPrice_eq_integral_Ioi hS₀ hK hαPos hlamPos hαNeg hlamNeg hT]
  refine mul_pos (Real.exp_pos _) ((setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ tsDensity_nonneg (mul_pos hαPos hT) le_rfl zero_lt_one
      (zero_lt_one.trans hlamPos) (mul_pos hαNeg hT) le_rfl zero_lt_one hlamNeg x)
    (integrable_tsDensity (mul_pos hαPos hT) le_rfl zero_lt_one (zero_lt_one.trans hlamPos)
      (mul_pos hαNeg hT) le_rfl zero_lt_one hlamNeg).integrableOn).mpr ?_)
  set k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
  exact (isOpen_Ioi.measure_pos volume ⟨max (-k) 0 + 1, by simp⟩).trans_le (measure_mono
    fun x hx ↦ ⟨(tsDensity_zero_beta_pos (mul_pos hαPos hT) (zero_lt_one.trans hlamPos)
      (mul_pos hαNeg hT) hlamNeg ((le_max_right _ _).trans_lt hx)).ne',
      (le_max_left _ _).trans_lt hx⟩)

/-- Counterexample refuting the omitted $T$ in $\lambda_+^{s_1 - s_2 - \underline{\alpha}}$ of
Proposition 5.1 (`\eqref{eq:MB-digital-BG}`, `sections/6_particular_cases.tex`, line 141,
`arXiv:2510.01211v1`) at $\alpha_+ = \alpha_- = 1$, $\lambda_+ = 3$, $\lambda_- = 1$, $T = 1/2$,
$K = 1$, $r = q = 0$, $S_0 = 1/10$, and $\bm{c} = (-1/4, 1)^\top$. -/
theorem bgCNPrice_mellinBarnes_ne_source_omitted_T :
    let S₀ : ℝ := 1 / 10
    let K : ℝ := 1
    let r : ℝ := 0
    let q : ℝ := 0
    let αPos : ℝ := 1
    let lamPos : ℝ := 3
    let αNeg : ℝ := 1
    let lamNeg : ℝ := 1
    let T : ℝ := 1 / 2
    let c : Fin 2 → ℝ := ![-1 / 4, 1]
    let k := logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T
    (bgCNPrice S₀ K r q αPos lamPos αNeg lamNeg T : ℂ) ≠
      (bgMultiplier αPos lamPos αNeg lamNeg T * Real.exp (-r * T) : ℂ) *
        Complex.verticalIntegral (c 0) (fun s₁ : ℂ ↦
          Complex.verticalIntegral (c 1) (fun s₂ : ℂ ↦
            gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
              (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
              (lamPos : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg) *
              ((-k : ℝ) : ℂ) ^ (-s₂))) := by
  intro S₀ K r q αPos lamPos αNeg lamNeg T c k heq
  have hk : k < 0 := by
    have hcomp : bgCompensator αPos lamPos αNeg lamNeg = Real.log (4 / 3) := by
      simp only [bgCompensator_def, αPos, lamPos, αNeg, lamNeg]; rw [← Real.log_inv]; norm_num
    have hlog43 : Real.log (4 / 3) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have hlog10 : Real.log (1 / 10) < -Real.log 2 := by
      rw [one_div, Real.log_inv, neg_lt_neg_iff]; exact Real.log_lt_log (by norm_num) (by norm_num)
    dsimp only [k]; rw [logForwardMoneyness_def]; dsimp only [S₀, K, r, q, T]
    rw [div_one, hcomp]; linarith [Real.log_pos one_lt_two]
  have hc : IsBGAdmissibleContour αPos αNeg T c := by
    rw [isBGAdmissibleContour_iff]
    simp only [c, αPos, αNeg, T, bgAlphaUnder_def, bgAlphaOver_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_Ioo]
    exact ⟨⟨max_lt_iff.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num, by norm_num⟩
  have htrue := bgCNPrice_eq_mellinBarnes (by norm_num : 0 < S₀) (by norm_num : 0 < K)
    (by norm_num : 0 < αPos * T) (by norm_num : αPos * T < 1) (by norm_num : 1 < lamPos)
    (by norm_num : 0 < αNeg) (by norm_num : 0 < lamNeg) (by norm_num : 0 < T) hk hc
  dsimp only [k] at heq htrue
  have hpull : Complex.verticalIntegral (c 0) (fun s₁ ↦ Complex.verticalIntegral (c 1) fun s₂ ↦
      gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
        (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
        (lamPos : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg) *
        ((-logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T : ℝ) : ℂ) ^
          (-s₂)) =
      ((lamPos ^ (bgAlphaUnder αPos αNeg * (T - 1)) : ℝ) : ℂ) *
        Complex.verticalIntegral (c 0) (fun s₁ ↦ Complex.verticalIntegral (c 1) fun s₂ ↦
          gammaProdRatio (affGammaArg bgMatrixU (bgVecU αPos αNeg T) ![s₁, s₂]) ![] / s₂ *
            (bgLamUnder lamPos lamNeg : ℂ) ^ (-s₁) *
            (lamPos : ℂ) ^ (s₁ - s₂ - bgAlphaUnder αPos αNeg * T) *
            ((-logForwardMoneyness S₀ K r q (bgCompensator αPos lamPos αNeg lamNeg) T : ℝ) : ℂ) ^
              (-s₂)) := by
    rw [← Complex.verticalIntegral_const_mul]; refine Complex.verticalIntegral_congr fun y₁ ↦ ?_
    rw [← Complex.verticalIntegral_const_mul]; refine Complex.verticalIntegral_congr fun y₂ ↦ ?_
    rw [show (lamPos : ℂ) ^ ((c 0 : ℂ) + y₁ * Complex.I - ((c 1 : ℂ) + y₂ * Complex.I) -
        bgAlphaUnder αPos αNeg) = ((lamPos ^ (bgAlphaUnder αPos αNeg * (T - 1)) : ℝ) : ℂ) *
        (lamPos : ℂ) ^ ((c 0 : ℂ) + y₁ * Complex.I - ((c 1 : ℂ) + y₂ * Complex.I) -
          bgAlphaUnder αPos αNeg * T) by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ lamPos),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by norm_num : lamPos ≠ 0))]
      congr 1; push_cast; ring]; ring
  rw [hpull, mul_left_comm _ ((lamPos ^ (bgAlphaUnder αPos αNeg * (T - 1)) : ℝ) : ℂ),
    ← htrue, ← Complex.ofReal_mul] at heq
  have hpos_cn := bgCNPrice_pos (r := r) (q := q) (by norm_num : 0 < S₀) (by norm_num : 0 < K)
    (by norm_num : 0 < αPos) (by norm_num : (1 : ℝ) < lamPos) (by norm_num : 0 < αNeg)
    (by norm_num : 0 < lamNeg) (by norm_num : 0 < T)
  have h1 : (1 : ℝ) = lamPos ^ (bgAlphaUnder αPos αNeg * (T - 1)) :=
    mul_right_cancel₀ hpos_cn.ne' ((one_mul _).trans (Complex.ofReal_injective heq))
  have hlt1 : lamPos ^ (bgAlphaUnder αPos αNeg * (T - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < lamPos)
      (by simp [bgAlphaUnder_def, αPos, αNeg, T]; norm_num)
  linarith

end Papers.arxiv_2510_01211
