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

public import Papers.arxiv_2510_01211.BilateralGammaSeries

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Probability.LevyProcess.TemperedStable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Variance Gamma Option Pricing, Hypergeometric Identities, and Aguilar Series

Formalization of Section 5.4 (`sections/6_particular_cases.tex`, lines 377–459) of Agazzotti and
Aguilar (`arXiv:2510.01211v2`) under standard Lean axioms:

- **`\eqref{VG_notations}` (`sections/6_particular_cases.tex:381`) VG parameterization**
  (`vgSigmaSq`, `vgTheta`, `vgNu`, inverse VG-to-BG conversion `vgAlpha`, `vgLamPos`, `vgLamNeg`,
  round-trip algebraic identities, and `vgMeasure` characteristic function bridge).
- **Symmetric VG `bgHyperH` and `\eqref{eq:atm-symvg}` (`sections/6_particular_cases.tex:418`)**:
  `svgHyperH_eq` (via Legendre duplication `Real.Gamma_two_mul_eq`), `svgCompensator_eq`, and
  `svgEURPrice_atm`.
- **Hypergeometric identities DLMF `15.8.25` and `15.4.28`**:
  `ordinaryHypergeometric_two_mul_one_add_half` and
  `ordinaryHypergeometric_two_mul_one_add_half_sub`, proved from Euler's integral representation,
  Euler's transformation, and an explicit Möbius change of variables.
- **Aguilar (2020) ATM series and compiled source discrepancies**:
  `hasSum_svgEURPrice_atm_series`, `svgEURPrice_atm_eq_tsum` (the corrected series starting at
  $n = 1$ with $\Gamma(n/2 + T/\nu)$), `bgHyperH_svg_ne_source_typo` (disproving `x / lam` on
  line 396), `svgEURPrice_atm_ne_source_eq_6_20` (disproving `\eqref{eq:navas2}` at
  `sections/6_particular_cases.tex:450–457`), and joint intended-domain witness
  `svg_joint_domain_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Part 1: VG Parameterization (`\eqref{VG_notations}`, line 381) and Measure Bridge -/

/-- Variance Gamma volatility squared $\sigma^2 = 2\alpha / (\lambda_+ \lambda_-)$
(`\eqref{VG_notations}`, `sections/6_particular_cases.tex:381`). -/
def vgSigmaSq (α lamPos lamNeg : ℝ) : ℝ := 2 * α / (lamPos * lamNeg)

theorem vgSigmaSq_def (α lamPos lamNeg : ℝ) :
    vgSigmaSq α lamPos lamNeg = 2 * α / (lamPos * lamNeg) := by
  delta vgSigmaSq; rfl

/-- Variance Gamma skewness drift $\theta = \alpha / \lambda_+ - \alpha / \lambda_-$
(`\eqref{VG_notations}`, `sections/6_particular_cases.tex:381`). -/
def vgTheta (α lamPos lamNeg : ℝ) : ℝ := α / lamPos - α / lamNeg

theorem vgTheta_def (α lamPos lamNeg : ℝ) :
    vgTheta α lamPos lamNeg = α / lamPos - α / lamNeg := by
  delta vgTheta; rfl

/-- Variance Gamma kurtosis parameter $\nu = 1 / \alpha$
(`\eqref{VG_notations}`, `sections/6_particular_cases.tex:381`). -/
def vgNu (α : ℝ) : ℝ := 1 / α

theorem vgNu_def (α : ℝ) : vgNu α = 1 / α := by
  delta vgNu; rfl

/-- Inverse VG-to-BG shape parameter $\alpha = 1 / \nu$
(`\eqref{VG_notations}`, `sections/6_particular_cases.tex:381`). -/
def vgAlpha (ν : ℝ) : ℝ := 1 / ν

theorem vgAlpha_def (ν : ℝ) : vgAlpha ν = 1 / ν := by
  delta vgAlpha; rfl

/-- Inverse VG-to-BG positive tempering rate
$\lambda_+ = 2 / (\sqrt{\theta^2 \nu^2 + 2 \sigma^2 \nu} + \theta \nu)$. -/
def vgLamPos (σ θ ν : ℝ) : ℝ :=
  2 / (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) + θ * ν)

theorem vgLamPos_def (σ θ ν : ℝ) :
    vgLamPos σ θ ν = 2 / (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) + θ * ν) := by
  delta vgLamPos; rfl

/-- Inverse VG-to-BG negative tempering rate
$\lambda_- = 2 / (\sqrt{\theta^2 \nu^2 + 2 \sigma^2 \nu} - \theta \nu)$. -/
def vgLamNeg (σ θ ν : ℝ) : ℝ :=
  2 / (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) - θ * ν)

theorem vgLamNeg_def (σ θ ν : ℝ) :
    vgLamNeg σ θ ν = 2 / (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) - θ * ν) := by
  delta vgLamNeg; rfl

theorem vgAlpha_pos {ν : ℝ} (hν : 0 < ν) : 0 < vgAlpha ν := by
  rw [vgAlpha_def]; exact one_div_pos.mpr hν

private lemma abs_theta_mul_nu_lt_sqrt {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ : ℝ) :
    |θ * ν| < Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) := by
  rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
    Real.sq_sqrt (by positivity)]
  linarith [show 0 < 2 * σ ^ 2 * ν by positivity, show (θ * ν) ^ 2 = θ ^ 2 * ν ^ 2 by ring]

theorem vgLamPos_pos {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ : ℝ) :
    0 < vgLamPos σ θ ν := by
  have hlt := (abs_lt.mp (abs_theta_mul_nu_lt_sqrt hσ hν θ)).1
  rw [vgLamPos_def]
  exact div_pos two_pos (by linarith)

theorem vgLamNeg_pos {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ : ℝ) :
    0 < vgLamNeg σ θ ν := by
  have hlt := (abs_lt.mp (abs_theta_mul_nu_lt_sqrt hσ hν θ)).2
  rw [vgLamNeg_def]
  exact div_pos two_pos (by linarith)

theorem vgSigmaSq_vgAlpha_vgLamPos_vgLamNeg {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ : ℝ) :
    vgSigmaSq (vgAlpha ν) (vgLamPos σ θ ν) (vgLamNeg σ θ ν) = σ ^ 2 := by
  let R := Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν)
  have hR2 : R ^ 2 = θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν := Real.sq_sqrt (by positivity)
  have hlt := abs_lt.mp (abs_theta_mul_nu_lt_sqrt hσ hν θ)
  have hp : 0 < R + θ * ν := by linarith
  have hm : 0 < R - θ * ν := by linarith
  rw [vgSigmaSq_def, vgAlpha_def, vgLamPos_def, vgLamNeg_def]
  change 2 * (1 / ν) / ((2 / (R + θ * ν)) * (2 / (R - θ * ν))) = σ ^ 2
  have hdiff : (R + θ * ν) * (R - θ * ν) = 2 * σ ^ 2 * ν := by
    calc (R + θ * ν) * (R - θ * ν) = R ^ 2 - θ ^ 2 * ν ^ 2 := by ring
      _ = 2 * σ ^ 2 * ν := by rw [hR2]; ring
  field_simp [hν.ne', hp.ne', hm.ne']
  linear_combination hdiff

theorem vgTheta_vgAlpha_vgLamPos_vgLamNeg {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ : ℝ) :
    vgTheta (vgAlpha ν) (vgLamPos σ θ ν) (vgLamNeg σ θ ν) = θ := by
  let R := Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν)
  have hlt := abs_lt.mp (abs_theta_mul_nu_lt_sqrt hσ hν θ)
  have hp : 0 < R + θ * ν := by linarith
  have hm : 0 < R - θ * ν := by linarith
  rw [vgTheta_def, vgAlpha_def, vgLamPos_def, vgLamNeg_def]
  change (1 / ν) / (2 / (R + θ * ν)) - (1 / ν) / (2 / (R - θ * ν)) = θ
  field_simp [hν.ne', hp.ne', hm.ne']; ring

theorem vgNu_vgAlpha {ν : ℝ} (_hν : ν ≠ 0) : vgNu (vgAlpha ν) = ν := by
  rw [vgNu_def, vgAlpha_def, one_div_one_div]

theorem vgAlpha_vgNu {α : ℝ} (_hα : α ≠ 0) : vgAlpha (vgNu α) = α := by
  rw [vgAlpha_def, vgNu_def, one_div_one_div]

private lemma vg_radicand_eq {α lamPos lamNeg : ℝ} (hα : α ≠ 0) (hlamPos : lamPos ≠ 0)
    (hlamNeg : lamNeg ≠ 0) :
    vgTheta α lamPos lamNeg ^ 2 * vgNu α ^ 2 +
        2 * vgSigmaSq α lamPos lamNeg * vgNu α =
      (1 / lamPos + 1 / lamNeg) ^ 2 := by
  rw [vgTheta_def, vgNu_def, vgSigmaSq_def]
  field_simp [hα, hlamPos, hlamNeg]; ring

theorem vgLamPos_vgSigmaSq_vgTheta_vgNu {α lamPos lamNeg : ℝ} (hα : 0 < α)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    vgLamPos (Real.sqrt (vgSigmaSq α lamPos lamNeg)) (vgTheta α lamPos lamNeg)
      (vgNu α) = lamPos := by
  have hsig : 0 ≤ vgSigmaSq α lamPos lamNeg := by rw [vgSigmaSq_def]; positivity
  rw [vgLamPos_def, Real.sq_sqrt hsig, vg_radicand_eq hα.ne' hlamPos.ne' hlamNeg.ne',
    Real.sqrt_sq (by positivity), vgTheta_def, vgNu_def]
  field_simp [hα.ne', hlamPos.ne', hlamNeg.ne']; ring

theorem vgLamNeg_vgSigmaSq_vgTheta_vgNu {α lamPos lamNeg : ℝ} (hα : 0 < α)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    vgLamNeg (Real.sqrt (vgSigmaSq α lamPos lamNeg)) (vgTheta α lamPos lamNeg)
      (vgNu α) = lamNeg := by
  have hsig : 0 ≤ vgSigmaSq α lamPos lamNeg := by rw [vgSigmaSq_def]; positivity
  rw [vgLamNeg_def, Real.sq_sqrt hsig, vg_radicand_eq hα.ne' hlamPos.ne' hlamNeg.ne',
    Real.sqrt_sq (by positivity), vgTheta_def, vgNu_def]
  field_simp [hα.ne', hlamPos.ne', hlamNeg.ne']; ring

theorem vgLamPos_zero_theta {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) :
    vgLamPos σ 0 ν = 1 / (σ * Real.sqrt (ν / 2)) := by
  rw [vgLamPos_def, zero_pow two_ne_zero, zero_mul, zero_add, zero_mul, add_zero,
    show 2 * σ ^ 2 * ν = (2 * σ) ^ 2 * (ν / 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  field_simp [hσ.ne', (Real.sqrt_pos.mpr (half_pos hν)).ne']

theorem vgLamNeg_zero_theta {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) :
    vgLamNeg σ 0 ν = 1 / (σ * Real.sqrt (ν / 2)) := by
  rw [vgLamNeg_def, zero_pow two_ne_zero, zero_mul, zero_add, zero_mul, sub_zero,
    ← vgLamPos_zero_theta hσ hν, vgLamPos_def, zero_pow two_ne_zero, zero_mul, zero_add,
    zero_mul, add_zero]

theorem vgMeasure_param_eq_bgMeasure (σ θ ν : ℝ) :
    vgMeasure (vgAlpha ν) (vgLamPos σ θ ν) (vgLamNeg σ θ ν) =
      bgMeasure (vgAlpha ν) (vgLamPos σ θ ν) (vgAlpha ν) (vgLamNeg σ θ ν) :=
  vgMeasure_def _ _ _

/-- Characteristic function of the Madan–Carr–Chang parameterized Variance Gamma distribution
`vgMeasure (vgAlpha ν) (vgLamPos σ θ ν) (vgLamNeg σ θ ν)`:
$\varphi_{\mathrm{VG}}(u) = (1 - \mathrm{i} u \theta \nu + \tfrac{1}{2} \sigma^2 \nu u^2)^{-1/\nu}$.
-/
theorem charFun_vgMeasure_param {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (θ u : ℝ) :
    charFun (vgMeasure (vgAlpha ν) (vgLamPos σ θ ν) (vgLamNeg σ θ ν)) u =
      (1 - Complex.I * u * θ * ν + (σ : ℂ) ^ 2 * ν * (u : ℂ) ^ 2 / 2) ^
        (-((1 / ν : ℝ) : ℂ)) := by
  rw [charFun_vgMeasure (vgAlpha_pos hν) (vgLamPos_pos hσ hν θ) (vgLamNeg_pos hσ hν θ) u,
    vgAlpha_def, one_div, vgLamPos_def, vgLamNeg_def]
  have h1 : (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) - θ * ν) / 2 =
      Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2) - θ * ν / 2 := by
    rw [show θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2 =
        (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq two_pos.le]; ring
  have h2 : (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) + θ * ν) / 2 =
      Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2) + θ * ν / 2 := by
    rw [show θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2 =
        (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq two_pos.le]; ring
  rw [show 2 / (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) - θ * ν) =
      (Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2) - θ * ν / 2)⁻¹ by
      rw [← h1, inv_div],
    show 2 / (Real.sqrt (θ ^ 2 * ν ^ 2 + 2 * σ ^ 2 * ν) + θ * ν) =
      (Real.sqrt (θ ^ 2 * ν ^ 2 / 4 + σ ^ 2 * ν / 2) + θ * ν / 2)⁻¹ by
      rw [← h2, inv_div]]
  simpa [one_div] using ProbabilityTheory.pureJumpCharFun_vgLevyMeasure_mcc hσ hν θ 1 u

/-! ### Part 2: Symmetric VG `bgHyperH` and `\eqref{eq:atm-symvg}` (line 418) -/

/-- Symmetric Variance Gamma specialization of the Bilateral Gamma hypergeometric tail function
$h(x)$ via Legendre's duplication formula (`Real.Gamma_two_mul_eq`). -/
theorem svgHyperH_eq {ν lam T : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hT : 0 < T) (x : ℝ) :
    bgHyperH (1 / ν) lam (1 / ν) lam T x =
      (Real.Gamma (1 / 2 + T / ν) / (2 * Real.sqrt Real.pi * Real.Gamma (1 + T / ν))) *
        ordinaryHypergeometric (2 * T / ν) 1 (1 + T / ν) (x / (2 * lam)) := by
  have ha : 0 < T / ν := div_pos hT hν
  have h1a : 1 / ν * T = T / ν := by ring
  have h2a : 2 * bgAlphaUnder (1 / ν) (1 / ν) * T = 2 * (T / ν) := by
    rw [bgAlphaUnder_def]; ring
  have hlam2 : bgLamUnder lam lam = 2 * lam := by rw [bgLamUnder_def]; ring
  have hlam_pow : lam ^ (T / ν) * lam ^ (T / ν) = lam ^ (2 * (T / ν)) := by
    rw [← Real.rpow_add hlam, two_mul]
  have h2lam_pow : (2 * lam) ^ (2 * (T / ν)) = (2 : ℝ) ^ (2 * (T / ν)) * lam ^ (2 * (T / ν)) :=
    Real.mul_rpow two_pos.le hlam.le
  have h2split : (2 : ℝ) ^ (2 * (T / ν) - 1) / (2 : ℝ) ^ (2 * (T / ν)) = 1 / 2 := by
    rw [← Real.rpow_sub two_pos, show 2 * (T / ν) - 1 - 2 * (T / ν) = (-1 : ℝ) by ring,
      Real.rpow_neg_one, one_div]
  have hGa : Real.Gamma (T / ν) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG1a : Real.Gamma (1 + T / ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlp_ne : lam ^ (2 * (T / ν)) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have h2p_ne : (2 : ℝ) ^ (2 * (T / ν)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [bgHyperH_def, h1a, h2a, hlam2, hlam_pow, h2lam_pow, Real.Gamma_two_mul_eq (T / ν), hGhalf]
  rw [show 2 * T / ν = 2 * (T / ν) by ring, add_comm (1 / 2 : ℝ) (T / ν)]
  congr 1
  calc (lam ^ (2 * (T / ν)) * ((2 : ℝ) ^ (2 * (T / ν) - 1) *
          (Real.Gamma (T / ν) * Real.Gamma (T / ν + 1 / 2) / Real.sqrt Real.pi)) /
          ((2 : ℝ) ^ (2 * (T / ν)) * lam ^ (2 * (T / ν)) *
            Real.Gamma (1 + T / ν) * Real.Gamma (T / ν)))
      = ((2 : ℝ) ^ (2 * (T / ν) - 1) / (2 : ℝ) ^ (2 * (T / ν))) *
          (lam ^ (2 * (T / ν)) / lam ^ (2 * (T / ν))) *
          (Real.Gamma (T / ν) / Real.Gamma (T / ν)) *
          (Real.Gamma (T / ν + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (1 + T / ν))) := by
        field_simp [hGa, hG1a, hsqrt, hlp_ne, h2p_ne]
    _ = _ := by rw [h2split, div_self hlp_ne, div_self hGa, mul_one, mul_one]; ring

private lemma svg_y_lt_one_iff {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν) :
    σ * Real.sqrt (ν / 2) < 1 ↔ 1 < 1 / (σ * Real.sqrt (ν / 2)) := by
  have hy : 0 < σ * Real.sqrt (ν / 2) := mul_pos hσ (Real.sqrt_pos.mpr (half_pos hν))
  rw [one_div, one_lt_inv₀ hy]

private lemma svg_y_sq_eq {σ ν : ℝ} (hν : 0 < ν) :
    (σ * Real.sqrt (ν / 2)) ^ 2 = σ ^ 2 * ν / 2 := by
  rw [mul_pow, Real.sq_sqrt (half_pos hν).le]; ring

private lemma svg_one_sub_sq_pos {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    (hdom : σ * Real.sqrt (ν / 2) < 1) : 0 < 1 - σ ^ 2 * ν / 2 := by
  have hy : 0 < σ * Real.sqrt (ν / 2) := mul_pos hσ (Real.sqrt_pos.mpr (half_pos hν))
  have hsq : (σ * Real.sqrt (ν / 2)) ^ 2 < 1 ^ 2 := by nlinarith
  rw [svg_y_sq_eq hν, one_pow] at hsq; linarith

/-- Symmetric Variance Gamma martingale drift compensator
$\zeta_{\mathrm{sVG}} = \frac{1}{\nu} \ln(1 - \sigma^2 \nu / 2)$. -/
theorem svgCompensator_eq {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    (hdom : σ * Real.sqrt (ν / 2) < 1) :
    let lam := 1 / (σ * Real.sqrt (ν / 2))
    bgCompensator (1 / ν) lam (1 / ν) lam = (1 / ν) * Real.log (1 - σ ^ 2 * ν / 2) := by
  intro lam
  have hlam1 : 1 < lam := (svg_y_lt_one_iff hσ hν).mp hdom
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hm1 : 0 < lam - 1 := sub_pos.mpr hlam1
  have hp1 : 0 < lam + 1 := by linarith
  have h1m_pos : 0 < 1 - σ ^ 2 * ν / 2 := svg_one_sub_sq_pos hσ hν hdom
  have hprod : (lam / (lam - 1)) * (lam / (lam + 1)) = (1 - σ ^ 2 * ν / 2)⁻¹ := by
    have hlam_sq : lam ^ 2 = (σ ^ 2 * ν / 2)⁻¹ := by
      dsimp only [lam]; rw [one_div, inv_pow, ← svg_y_sq_eq hν]
    have hlam2_ne : lam ^ 2 - 1 ≠ 0 := by nlinarith
    calc (lam / (lam - 1)) * (lam / (lam + 1)) = lam ^ 2 / (lam ^ 2 - 1) := by
          field_simp [hm1.ne', hp1.ne']; ring
      _ = (1 - (lam ^ 2)⁻¹)⁻¹ := by field_simp [hlam0.ne', hlam2_ne]
      _ = (1 - σ ^ 2 * ν / 2)⁻¹ := by rw [hlam_sq, inv_inv]
  rw [bgCompensator_def, ← Real.mul_rpow (div_pos hlam0 hm1).le (div_pos hlam0 hp1).le,
    hprod, Real.inv_rpow h1m_pos.le, Real.log_inv, Real.log_rpow h1m_pos]
  ring

/-- `\eqref{eq:atm-symvg}` (`sections/6_particular_cases.tex:418`): at-the-money ($k = 0$)
European call price under the symmetric Variance Gamma model with
$\lambda = 1 / (\sigma \sqrt{\nu / 2}) > 1$. -/
theorem svgEURPrice_atm {S₀ K r q σ ν T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (hν : 0 < ν) (hT : 0 < T) (hdom : σ * Real.sqrt (ν / 2) < 1)
    (hk : logForwardMoneyness S₀ K r q
      (bgCompensator (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))
        (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))) T = 0) :
    let lam := 1 / (σ * Real.sqrt (ν / 2))
    bgEURPrice S₀ K r q (1 / ν) lam (1 / ν) lam T =
      K * Real.exp (-r * T) *
        ((1 - σ ^ 2 * ν / 2) ^ (-T / ν) - 1 +
          (Real.Gamma (1 / 2 + T / ν) / (2 * Real.sqrt Real.pi * Real.Gamma (1 + T / ν))) *
            (ordinaryHypergeometric (2 * T / ν) 1 (1 + T / ν) (1 / 2) -
              ordinaryHypergeometric (2 * T / ν) 1 (1 + T / ν)
                (1 / 2 - σ * Real.sqrt ν / (2 : ℝ) ^ (3 / 2 : ℝ)))) := by
  intro lam
  have hlam1 : 1 < lam := (svg_y_lt_one_iff hσ hν).mp hdom
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  have hα : 0 < 1 / ν := one_div_pos.mpr hν
  have h1m_pos : 0 < 1 - σ ^ 2 * ν / 2 := svg_one_sub_sq_pos hσ hν hdom
  have hexp : Real.exp (-bgCompensator (1 / ν) lam (1 / ν) lam * T) =
      (1 - σ ^ 2 * ν / 2) ^ (-T / ν) := by
    rw [svgCompensator_eq hσ hν hdom,
      show -((1 / ν) * Real.log (1 - σ ^ 2 * ν / 2)) * T =
        (-T / ν) * Real.log (1 - σ ^ 2 * ν / 2) by ring,
      Real.rpow_def_of_pos h1m_pos, mul_comm]
  have harg1 : lam / (2 * lam) = 1 / 2 := by field_simp [hlam0.ne']
  have harg2 : (lam - 1) / (2 * lam) = 1 / 2 - σ * Real.sqrt ν / (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hy : (σ * Real.sqrt (ν / 2)) / 2 = σ * Real.sqrt ν / (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_div hν.le, h2]; ring
    dsimp only [lam]
    rw [← hy]; field_simp [(mul_pos hσ (Real.sqrt_pos.mpr (half_pos hν))).ne']
  rw [bgEURPrice_atm hS₀ hK hα hlam1 hα hlam0 hT hk, hexp, svgHyperH_eq hν hlam0 hT lam,
    svgHyperH_eq hν hlam0 hT (lam - 1), harg1, harg2]
  ring

/-! ### Part 3: Hypergeometric Identities DLMF 15.8.25 and DLMF 15.4.28 -/

private lemma integral_euler_mobius_one_add_mul {a y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (a - 1) * (1 - (1 / 2 - y / 2) * t) ^ (-(2 * a)) =
      2 * ∫ w in Set.Ioo (0 : ℝ) 1, (1 - w ^ 2) ^ (a - 1) * (1 + y * w) ^ (-(2 * a)) := by
  let φ : ℝ → ℝ := fun w ↦ 2 * w / (1 + w)
  have him : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨w, hw, rfl⟩
      have h1w : 0 < 1 + w := by linarith [hw.1]
      exact ⟨div_pos (by linarith [hw.1]) h1w, (div_lt_one h1w).mpr (by linarith [hw.2])⟩
    · intro ht
      have h2t : 0 < 2 - t := by linarith [ht.2]
      refine ⟨t / (2 - t), ⟨div_pos ht.1 h2t, (div_lt_one h2t).mpr (by linarith [ht.2])⟩, ?_⟩
      dsimp only [φ]; field_simp [h2t.ne']; ring
  have hinj : InjOn φ (Set.Ioo 0 1) := by
    intro u hu v hv huv
    dsimp only [φ] at huv
    have hu1 : (1 + u) ≠ 0 := by linarith [hu.1]
    have hv1 : (1 + v) ≠ 0 := by linarith [hv.1]
    rw [div_eq_div_iff hu1 hv1] at huv
    linarith
  have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (2 / (1 + w) ^ 2) (Set.Ioo 0 1) w := fun w hw ↦ by
    have h1w : (1 + w) ≠ 0 := by linarith [hw.1]
    exact ((((hasDerivAt_id w).const_mul 2).div ((hasDerivAt_id w).const_add 1)
      h1w).congr_deriv (by simp only [id_eq]; ring)).hasDerivWithinAt
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  conv_lhs => rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have h1w : 0 < 1 + w := by linarith [hw.1]
  have h1mw : 0 < 1 - w := sub_pos.mpr hw.2
  have h1yw : 0 < 1 + y * w := by
    have hlt : |y * w| < 1 := by
      rw [abs_mul, abs_of_pos hw.1]
      exact (mul_le_of_le_one_right (abs_nonneg y) hw.2.le).trans_lt (abs_lt.mpr hy)
    linarith [(abs_lt.mp hlt).1]
  have h1mφ : 1 - φ w = (1 - w) / (1 + w) := by
    dsimp only [φ]; field_simp [h1w.ne']; ring
  have h1mxyφ : 1 - (1 / 2 - y / 2) * φ w = (1 + y * w) / (1 + w) := by
    dsimp only [φ]; field_simp [h1w.ne']; ring
  have hpow_1 : ((1 - w) / (1 + w)) ^ (a - 1) =
      (1 - w) ^ (a - 1) * (1 + w) ^ (1 - a) := by
    rw [Real.div_rpow h1mw.le h1w.le, div_eq_mul_inv, ← Real.rpow_neg h1w.le, neg_sub]
  have hpow_2 : ((1 + y * w) / (1 + w)) ^ (-(2 * a)) =
      (1 + y * w) ^ (-(2 * a)) * (1 + w) ^ (2 * a) := by
    rw [Real.div_rpow h1yw.le h1w.le, div_eq_mul_inv, ← Real.rpow_neg h1w.le, neg_neg]
  have hpow_w : (1 + w) ^ (1 - a) * (1 + w) ^ (2 * a) * ((1 + w) ^ 2)⁻¹ =
      (1 + w) ^ (a - 1) := by
    rw [← Real.rpow_natCast (1 + w) 2, ← Real.rpow_neg h1w.le, ← Real.rpow_add h1w,
      ← Real.rpow_add h1w]
    congr 1; push_cast; ring
  have hprod : (1 - w) ^ (a - 1) * (1 + w) ^ (a - 1) = (1 - w ^ 2) ^ (a - 1) := by
    rw [← Real.mul_rpow h1mw.le h1w.le]; congr 1; ring
  rw [smul_eq_mul, abs_of_pos (div_pos two_pos (sq_pos_of_pos h1w)), h1mφ, h1mxyφ, hpow_1,
    hpow_2, div_eq_mul_inv (2 : ℝ)]
  calc 2 * ((1 + w) ^ 2)⁻¹ * ((1 - w) ^ (a - 1) * (1 + w) ^ (1 - a) *
          ((1 + y * w) ^ (-(2 * a)) * (1 + w) ^ (2 * a)))
      = 2 * ((1 - w) ^ (a - 1) * ((1 + w) ^ (1 - a) * (1 + w) ^ (2 * a) *
          ((1 + w) ^ 2)⁻¹) * (1 + y * w) ^ (-(2 * a))) := by ring
    _ = 2 * ((1 - w ^ 2) ^ (a - 1) * (1 + y * w) ^ (-(2 * a))) := by rw [hpow_w, hprod]

private lemma ordinaryHypergeometric_two_mul_one_add_eq_integral {a y : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ordinaryHypergeometric (2 * a) 1 (1 + a) (1 / 2 - y / 2) =
      (2 * Real.Gamma (1 + a) / Real.Gamma a) *
        ∫ w in Set.Ioo (0 : ℝ) 1, (1 - w ^ 2) ^ (a - 1) * (1 + y * w) ^ (-(2 * a)) := by
  have hx : |1 / 2 - y / 2| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have he := Real.ordinaryHypergeometric_eq_euler_integral (a := 1) (2 * a) (c := 1 + a)
    (x := 1 / 2 - y / 2) one_pos (by linarith) hx
  simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one,
    show 1 + a - 1 = a by ring] at he
  rw [ordinaryHypergeometric_symm, he, integral_euler_mobius_one_add_mul hy]
  ring

/-- **DLMF 15.8.25**: for $0 < a$,
${}_2F_1(2a, 1; 1 + a; 1/2) = \sqrt{\pi} \Gamma(1 + a) / \Gamma(1/2 + a)$. -/
theorem ordinaryHypergeometric_two_mul_one_add_half {a : ℝ} (ha : 0 < a) :
    ordinaryHypergeometric (2 * a) 1 (1 + a) (1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (1 + a) / Real.Gamma (1 / 2 + a) := by
  have h :=
    ordinaryHypergeometric_two_mul_one_add_eq_integral ha (y := 0) (by constructor <;> norm_num)
  simp only [zero_div, sub_zero, zero_mul, add_zero, Real.one_rpow, mul_one] at h
  have hbeta := TauCeti.integral_one_sub_rpow_rpow (p := 2) (b := a) two_pos ha
  have hbeta_int : ∫ w in Set.Ioo (0 : ℝ) 1, (1 - w ^ 2) ^ (a - 1) =
      ProbabilityTheory.beta (1 / 2) a / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [one_div, Real.rpow_two] using hbeta
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGha : Real.Gamma (1 / 2 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [h, hbeta_int, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  field_simp [hGa, hGha]

private lemma integral_Ioo_mobius_sub {a y : ℝ} (_ha : 0 < a) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ w in Set.Ioo (0 : ℝ) 1, (1 - w ^ 2) ^ (a - 1) * (1 + y * w) ^ (-(2 * a)) =
      (1 - y ^ 2) ^ (-a) * ∫ u in Set.Ioo y 1, (1 - u ^ 2) ^ (a - 1) := by
  let ψ : ℝ → ℝ := fun u ↦ (u - y) / (1 - y * u)
  have h1y2 : 0 < 1 - y ^ 2 := by
    have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    linarith
  have hy_abs : |y| < 1 := abs_lt.mpr hy
  have hden : ∀ u ∈ Set.Ioo y 1, 0 < 1 - y * u := fun u hu ↦ by
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hy.1, hu.1], hu.2⟩
    have hmul : |y * u| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg u]
    linarith [(abs_lt.mp hmul).2]
  have him : ψ '' Set.Ioo y 1 = Set.Ioo 0 1 := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      have hd := hden u hu
      refine ⟨div_pos (sub_pos.mpr hu.1) hd, (div_lt_one hd).mpr ?_⟩
      nlinarith [hy.1, hu.2]
    · intro hw
      have hd : 0 < 1 + y * w := by
        have hmul : |y * w| < 1 := by
          rw [abs_mul, abs_of_pos hw.1]
          exact (mul_le_of_le_one_right (abs_nonneg y) hw.2.le).trans_lt hy_abs
        linarith [(abs_lt.mp hmul).1]
      let u := (w + y) / (1 + y * w)
      have hu_gt : y < u := by
        dsimp only [u]; rw [lt_div_iff₀ hd]; nlinarith [hw.1, h1y2]
      have hu_lt : u < 1 := by
        dsimp only [u]; rw [div_lt_one hd]; nlinarith [hw.2, hy.2]
      refine ⟨u, ⟨hu_gt, hu_lt⟩, ?_⟩
      have hd' : 1 + w * y ≠ 0 := by linarith
      have h1yw : 1 - y * u = (1 - y ^ 2) / (1 + y * w) := by
        dsimp only [u]; field_simp [hd.ne', hd']; ring
      have humy : u - y = w * (1 - y ^ 2) / (1 + y * w) := by
        dsimp only [u]; field_simp [hd.ne', hd']; ring
      dsimp only [ψ]; rw [humy, h1yw]; field_simp [hd.ne', hd', h1y2.ne']
  have hinj : InjOn ψ (Set.Ioo y 1) := by
    intro u hu v hv huv
    dsimp only [ψ] at huv
    rw [div_eq_div_iff (hden u hu).ne' (hden v hv).ne'] at huv
    have hfac : (u - v) * (1 - y ^ 2) = 0 := by linear_combination huv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h1y2.ne')
  have hderiv : ∀ u ∈ Set.Ioo y 1,
      HasDerivWithinAt ψ ((1 - y ^ 2) / (1 - y * u) ^ 2) (Set.Ioo y 1) u := fun u hu ↦ by
    have hd := (hden u hu).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t - y) 1 u := (hasDerivAt_id u).sub_const y
    have hden' : HasDerivAt (fun t : ℝ ↦ 1 - y * t) (-y) u := by
      simpa using ((hasDerivAt_id u).const_mul y).const_sub 1
    exact ((hnum.div hden' hd).congr_deriv (by ring)).hasDerivWithinAt
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hd : 0 < 1 - y * u := hden u hu
  have hd_comm : 1 - u * y ≠ 0 := by linarith
  have h1u2 : 0 < 1 - u ^ 2 := by
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hy.1, hu.1], hu.2⟩
    nlinarith [(abs_lt.mp hu_abs).1, (abs_lt.mp hu_abs).2]
  have h1w2 : 1 - (ψ u) ^ 2 = (1 - y ^ 2) * (1 - u ^ 2) / (1 - y * u) ^ 2 := by
    dsimp only [ψ]; rw [div_pow]; field_simp [hd.ne', hd_comm]; ring
  have h1yw : 1 + y * ψ u = (1 - y ^ 2) / (1 - y * u) := by
    dsimp only [ψ]; field_simp [hd.ne']; ring
  have hpow1 : ((1 - y ^ 2) * (1 - u ^ 2) / (1 - y * u) ^ 2) ^ (a - 1) =
      (1 - y ^ 2) ^ (a - 1) * (1 - u ^ 2) ^ (a - 1) * (1 - y * u) ^ (2 - 2 * a) := by
    rw [Real.div_rpow (mul_pos h1y2 h1u2).le (sq_nonneg _), Real.mul_rpow h1y2.le h1u2.le,
      div_eq_mul_inv, ← Real.rpow_natCast (1 - y * u) 2, ← Real.rpow_mul hd.le,
      ← Real.rpow_neg hd.le]
    congr 2; push_cast; ring
  have hpow2 : ((1 - y ^ 2) / (1 - y * u)) ^ (-(2 * a)) =
      (1 - y ^ 2) ^ (-(2 * a)) * (1 - y * u) ^ (2 * a) := by
    rw [Real.div_rpow h1y2.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le, neg_neg]
  have hpow_d : (1 - y * u) ^ (2 - 2 * a) * (1 - y * u) ^ (2 * a) * ((1 - y * u) ^ 2)⁻¹ = 1 := by
    rw [← Real.rpow_natCast (1 - y * u) 2, ← Real.rpow_neg hd.le, ← Real.rpow_add hd,
      ← Real.rpow_add hd, show 2 - 2 * a + 2 * a + -(2 : ℕ) = 0 by push_cast; ring,
      Real.rpow_zero]
  have hpow_y : (1 - y ^ 2) ^ (a - 1) * (1 - y ^ 2) ^ (-(2 * a)) * (1 - y ^ 2) =
      (1 - y ^ 2) ^ (-a) := by
    calc (1 - y ^ 2) ^ (a - 1) * (1 - y ^ 2) ^ (-(2 * a)) * (1 - y ^ 2)
        = (1 - y ^ 2) ^ (a - 1) * (1 - y ^ 2) ^ (-(2 * a)) * (1 - y ^ 2) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (1 - y ^ 2) ^ (-a) := by
          rw [← Real.rpow_add h1y2, ← Real.rpow_add h1y2]; congr 1; ring
  rw [smul_eq_mul, abs_of_pos (div_pos h1y2 (sq_pos_of_pos hd)), h1w2, h1yw, hpow1, hpow2,
    div_eq_mul_inv (1 - y ^ 2)]
  calc (1 - y ^ 2) * ((1 - y * u) ^ 2)⁻¹ * ((1 - y ^ 2) ^ (a - 1) * (1 - u ^ 2) ^ (a - 1) *
          (1 - y * u) ^ (2 - 2 * a) * ((1 - y ^ 2) ^ (-(2 * a)) * (1 - y * u) ^ (2 * a)))
      = ((1 - y ^ 2) ^ (a - 1) * (1 - y ^ 2) ^ (-(2 * a)) * (1 - y ^ 2)) *
          ((1 - y * u) ^ (2 - 2 * a) * (1 - y * u) ^ (2 * a) * ((1 - y * u) ^ 2)⁻¹) *
          (1 - u ^ 2) ^ (a - 1) := by ring
    _ = (1 - y ^ 2) ^ (-a) * (1 - u ^ 2) ^ (a - 1) := by rw [hpow_d, mul_one, hpow_y]

private lemma integral_zero_to_y_one_sub_sq {a y : ℝ} (_ha : 0 < a) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ u in (0 : ℝ)..y, (1 - u ^ 2) ^ (a - 1) =
      y * (1 - y ^ 2) ^ a * ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2) := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hy2 : |y ^ 2| < 1 := by
    rw [abs_pow, pow_two]; nlinarith [abs_lt.mpr hy, abs_nonneg y]
  have h1y2 : 0 < 1 - y ^ 2 := by
    have := abs_lt.mp hy2; linarith [sq_nonneg y]
  have hsub : ∫ u in (0 : ℝ)..y, (1 - u ^ 2) ^ (a - 1) =
      y * ∫ s in (0 : ℝ)..1, (1 - y ^ 2 * s ^ 2) ^ (a - 1) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ (1 - u ^ 2) ^ (a - 1)) (a := (0 : ℝ)) (b := 1) hy0
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [show (∫ x in (0 : ℝ)..1, (1 - (y * x) ^ 2) ^ (a - 1)) =
        ∫ s in (0 : ℝ)..1, (1 - y ^ 2 * s ^ 2) ^ (a - 1) from
      intervalIntegral.integral_congr fun s _ ↦ by rw [mul_pow]] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  have hsq : ∫ s in (0 : ℝ)..1, (1 - y ^ 2 * s ^ 2) ^ (a - 1) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (1 / 2 - 1 : ℝ) * (1 - y ^ 2 * t) ^ (a - 1) := by
    have him : (fun s : ℝ ↦ s ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
      ext t; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
      · intro ht
        refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht.1, Real.sqrt_lt' (by linarith [ht.2]) |>.mpr
          (by norm_num; exact ht.2)⟩, Real.sq_sqrt ht.1.le⟩
    have hinj : InjOn (fun s : ℝ ↦ s ^ 2) (Set.Ioo 0 1) := fun _ hu _ hv h ↦ by
      nlinarith [hu.1, hv.1]
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * s) (Set.Ioo 0 1) s := fun s _ ↦
      ((hasDerivAt_pow 2 s).congr_deriv (by norm_num)).hasDerivWithinAt
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    conv_rhs => rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_pow : (s ^ 2) ^ (1 / 2 - 1 : ℝ) = s⁻¹ := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le, show (2 : ℕ) * (1 / 2 - 1 : ℝ) = -1
        by push_cast; ring, Real.rpow_neg_one]
    rw [smul_eq_mul, abs_of_pos (by linarith [hs.1]), hs_pow]
    field_simp [hs.1.ne']
  have heul := Real.ordinaryHypergeometric_eq_euler_integral (a := 1 / 2) (1 - a) (c := 3 / 2)
    (x := y ^ 2) (by norm_num) (by norm_num) hy2
  have hG32 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  simp only [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, sub_self, Real.rpow_zero, mul_one,
    Real.Gamma_one, show -(1 - a) = a - 1 by ring, hG32] at heul
  have hGh_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [mul_div_cancel_right₀ _ hGh_ne] at heul
  have htr := Real.ordinaryHypergeometric_euler_transform (1 / 2) (1 - a) (c := 3 / 2)
    (x := y ^ 2) (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) hy2
  rw [show (3 / 2 : ℝ) - 1 / 2 - (1 - a) = a by ring, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
    show (3 / 2 : ℝ) - (1 - a) = 1 / 2 + a by ring, ordinaryHypergeometric_symm] at htr
  rw [hsub, hsq]
  have heul' : ∫ t in (0 : ℝ)..1, t ^ (1 / 2 - 1 : ℝ) * (1 - y ^ 2 * t) ^ (a - 1) =
      2 * ordinaryHypergeometric (1 / 2) (1 - a) (3 / 2) (y ^ 2) := by
    rw [heul]; ring
  rw [heul', ordinaryHypergeometric_symm (1 / 2) (1 - a), htr,
    ordinaryHypergeometric_symm 1 (1 / 2 + a)]
  ring

/-- **DLMF 15.4.28**: for $0 < a$ and $y \in (-1, 1)$,
${}_2F_1(2a, 1; 1 + a; \tfrac{1}{2} - \tfrac{y}{2}) =
\frac{\Gamma(1 + a)\sqrt{\pi}}{\Gamma(1/2 + a)}(1 - y^2)^{-a}
- 2 a y \, {}_2F_1(\tfrac{1}{2} + a, 1; \tfrac{3}{2}; y^2)$. -/
theorem ordinaryHypergeometric_two_mul_one_add_half_sub {a y : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ordinaryHypergeometric (2 * a) 1 (1 + a) (1 / 2 - y / 2) =
      (Real.Gamma (1 + a) * Real.sqrt Real.pi / Real.Gamma (1 / 2 + a)) * (1 - y ^ 2) ^ (-a) -
        2 * a * y * ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2) := by
  have hint_all : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (a - 1)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hy_mem : y ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨hy.1.le, hy.2.le⟩
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; constructor <;> norm_num
  have h1_mem : (1 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; constructor <;> norm_num
  have hint_y0 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (a - 1)) volume y 0 :=
    hint_all.mono_set (uIcc_subset_uIcc hy_mem h0_mem)
  have hint_01 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (a - 1)) volume 0 1 :=
    hint_all.mono_set (uIcc_subset_uIcc h0_mem h1_mem)
  have hsplit : ∫ u in Set.Ioo y 1, (1 - u ^ 2) ^ (a - 1) =
      (∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (a - 1)) - ∫ u in (0 : ℝ)..y, (1 - u ^ 2) ^ (a - 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy.2.le,
      ← intervalIntegral.integral_add_adjacent_intervals hint_y0 hint_01,
      intervalIntegral.integral_symm 0 y]
    ring
  have hbeta_int : ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (a - 1) =
      ProbabilityTheory.beta (1 / 2) a / 2 := by
    simpa only [one_div, Real.rpow_two] using
      TauCeti.integral_one_sub_rpow_rpow (p := 2) (b := a) two_pos ha
  have h1y2 : 0 < 1 - y ^ 2 := by
    have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    linarith
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGha : Real.Gamma (1 / 2 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1a : Real.Gamma (1 + a) = a * Real.Gamma a := by
    rw [add_comm, Real.Gamma_add_one ha.ne']
  rw [ordinaryHypergeometric_two_mul_one_add_eq_integral ha hy, integral_Ioo_mobius_sub ha hy,
    hsplit, hbeta_int, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    integral_zero_to_y_one_sub_sq ha hy, mul_sub]
  have hrpow_cancel : (1 - y ^ 2) ^ (-a) * (1 - y ^ 2) ^ a = 1 := by
    rw [← Real.rpow_add h1y2, neg_add_cancel, Real.rpow_zero]
  have ht1 : (2 * Real.Gamma (1 + a) / Real.Gamma a) *
      ((1 - y ^ 2) ^ (-a) * (Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (1 / 2 + a) / 2)) =
      (Real.Gamma (1 + a) * Real.sqrt Real.pi / Real.Gamma (1 / 2 + a)) * (1 - y ^ 2) ^ (-a) := by
    field_simp [hGa, hGha]
  have ht2 : (2 * Real.Gamma (1 + a) / Real.Gamma a) *
      ((1 - y ^ 2) ^ (-a) *
        (y * (1 - y ^ 2) ^ a * ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2))) =
      2 * a * y * ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2) := by
    have hcoeff : (2 * Real.Gamma (1 + a) / Real.Gamma a) *
        ((1 - y ^ 2) ^ (-a) * (y * (1 - y ^ 2) ^ a)) = 2 * a * y := by
      rw [hG1a, show (1 - y ^ 2) ^ (-a) * (y * (1 - y ^ 2) ^ a) =
          y * ((1 - y ^ 2) ^ (-a) * (1 - y ^ 2) ^ a) by ring, hrpow_cancel, mul_one]
      field_simp [hGa]
    calc (2 * Real.Gamma (1 + a) / Real.Gamma a) *
          ((1 - y ^ 2) ^ (-a) *
            (y * (1 - y ^ 2) ^ a * ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2)))
        = ((2 * Real.Gamma (1 + a) / Real.Gamma a) *
            ((1 - y ^ 2) ^ (-a) * (y * (1 - y ^ 2) ^ a))) *
            ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2) := by ring
      _ = 2 * a * y * ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2) := by rw [hcoeff]
  rw [mul_sub, ht1, ht2]

/-! ### Part 4: Aguilar (2020) ATM Series and Compiled Source Discrepancies -/

private lemma ordinaryHypergeometric_zero_right_eq_one (a c x : ℝ) :
    ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [ascPochhammer_ne_zero_eval_zero ℝ hn]

private lemma hasSum_even_part_svg {a y : ℝ} (ha : 0 < a) (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun k : ℕ ↦
        (1 / (2 * Real.Gamma a)) *
          ((Real.Gamma (((2 * k + 1 : ℕ) + 1 : ℝ) / 2 + a) /
              Real.Gamma (((2 * k + 1 : ℕ) + 1 : ℝ) / 2 + 1)) *
            y ^ ((2 * k + 1 : ℕ) + 1)))
      ((1 / 2 : ℝ) * ((1 - y ^ 2) ^ (-a) - 1)) := by
  have hy2 : ‖y ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]; nlinarith
  have hc1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have heul := Real.ordinaryHypergeometric_euler_transform a 1 hc1 (x := y ^ 2)
    (by simpa [Real.norm_eq_abs] using hy2)
  rw [sub_self, ordinaryHypergeometric_zero_right_eq_one, mul_one, show 1 - a - 1 = -a by ring]
    at heul
  have hs := hasSum_ordinaryHypergeometric a 1 1 hy2
  rw [heul] at hs
  have hs1 := ((hasSum_nat_add_iff' 1).mpr hs).mul_left (1 / 2 : ℝ)
  simp only [Finset.sum_range_one, ordinaryHypergeometricCoefficient, ascPochhammer_zero,
    Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, pow_zero] at hs1
  refine hs1.congr_fun fun k ↦ ?_
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGak : Real.Gamma (a + (k + 1 : ℕ)) / Real.Gamma a = (ascPochhammer ℝ (k + 1)).eval a :=
    Real.Gamma_add_nat_div_Gamma_eq a fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGk1 : Real.Gamma ((k + 1 : ℕ) + 1) = ((k + 1).factorial : ℝ) :=
    Real.Gamma_nat_eq_factorial (k + 1)
  have h2k : (((2 * k + 1 : ℕ) + 1 : ℝ) / 2) = (k + 1 : ℕ) := by push_cast; ring
  have hpoch1 : (ascPochhammer ℝ (k + 1)).eval (1 : ℝ) = ((k + 1).factorial : ℝ) := by
    simp [ascPochhammer_eval_one]
  have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h2k, add_comm ((k + 1 : ℕ) : ℝ) a, hGk1, show ((k + 1).factorial : ℝ)⁻¹ *
      (ascPochhammer ℝ (k + 1)).eval a * (ascPochhammer ℝ (k + 1)).eval 1 *
      ((ascPochhammer ℝ (k + 1)).eval 1)⁻¹ * (y ^ 2) ^ (k + 1) =
    (ascPochhammer ℝ (k + 1)).eval a / ((k + 1).factorial : ℝ) * y ^ (2 * (k + 1)) by
      rw [hpoch1, ← pow_mul]; field_simp [hfac_ne],
    ← hGak]
  rw [show (2 * k + 1 : ℕ) + 1 = 2 * (k + 1) by omega]
  field_simp [hGa, hfac_ne]

private lemma hasSum_odd_part_svg {a y : ℝ} (ha : 0 < a) (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun k : ℕ ↦
        (1 / (2 * Real.Gamma a)) *
          ((Real.Gamma (((2 * k : ℕ) + 1 : ℝ) / 2 + a) /
              Real.Gamma (((2 * k : ℕ) + 1 : ℝ) / 2 + 1)) *
            y ^ ((2 * k : ℕ) + 1)))
      ((Real.Gamma (1 / 2 + a) / (Real.sqrt Real.pi * Real.Gamma a)) * y *
        ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) (y ^ 2)) := by
  have hy2 : ‖y ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]; nlinarith
  have hs := (hasSum_ordinaryHypergeometric (1 / 2 + a) 1 (3 / 2) hy2).mul_left
    ((Real.Gamma (1 / 2 + a) / (Real.sqrt Real.pi * Real.Gamma a)) * y)
  refine hs.congr_fun fun k ↦ ?_
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGha : Real.Gamma (1 / 2 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG32 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hGak : Real.Gamma (1 / 2 + a + k) / Real.Gamma (1 / 2 + a) =
      (ascPochhammer ℝ k).eval (1 / 2 + a) :=
    Real.Gamma_add_nat_div_Gamma_eq (1 / 2 + a) fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG32k : Real.Gamma (3 / 2 + k) / Real.Gamma (3 / 2) =
      (ascPochhammer ℝ k).eval (3 / 2) :=
    Real.Gamma_add_nat_div_Gamma_eq (3 / 2) fun m h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpoch1 : (ascPochhammer ℝ k).eval (1 : ℝ) = (k.factorial : ℝ) := by
    simp [ascPochhammer_eval_one]
  have hpoch32 : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) ≠ 0 := by
    rw [← hG32k]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
      (by rw [hG32]; positivity)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG32k_ne : Real.Gamma (3 / 2 + k) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  rw [show (((2 * k : ℕ) + 1 : ℝ) / 2 + a) = 1 / 2 + a + k by push_cast; ring,
    show (((2 * k : ℕ) + 1 : ℝ) / 2 + 1) = 3 / 2 + k by push_cast; ring,
    show ((2 * k : ℕ) + 1) = 2 * k + 1 by omega]
  simp only [ordinaryHypergeometricCoefficient, hpoch1]
  rw [← hGak, ← hG32k, hG32, pow_succ', ← pow_mul]
  field_simp [hGa, hGha, hfac_ne, hsqrt_ne, hG32k_ne]

/-- Corrected Aguilar (2020) ATM European call series (`HasSum` form, starting at $n = 1$)
for the symmetric Variance Gamma model (`\eqref{eq:navas2}`,
`sections/6_particular_cases.tex:450–457`). -/
theorem hasSum_svgEURPrice_atm_series {S₀ K r q σ ν T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hν : 0 < ν) (hT : 0 < T) (hdom : σ * Real.sqrt (ν / 2) < 1)
    (hk : logForwardMoneyness S₀ K r q
      (bgCompensator (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))
        (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))) T = 0) :
    let lam := 1 / (σ * Real.sqrt (ν / 2))
    HasSum (fun n : ℕ ↦
        (K * Real.exp (-r * T) / (2 * Real.Gamma (T / ν))) *
          ((Real.Gamma ((n + 1 : ℝ) / 2 + T / ν) / Real.Gamma ((n + 1 : ℝ) / 2 + 1)) *
            (σ * Real.sqrt (ν / 2)) ^ (n + 1)))
      (bgEURPrice S₀ K r q (1 / ν) lam (1 / ν) lam T) := by
  intro lam
  let y := σ * Real.sqrt (ν / 2)
  have ha : 0 < T / ν := div_pos hT hν
  have hy0 : 0 < y := mul_pos hσ (Real.sqrt_pos.mpr (half_pos hν))
  have hy_mem : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hdom⟩
  let g : ℕ → ℝ := fun n ↦
    (1 / (2 * Real.Gamma (T / ν))) *
      ((Real.Gamma ((n + 1 : ℝ) / 2 + T / ν) / Real.Gamma ((n + 1 : ℝ) / 2 + 1)) *
        y ^ (n + 1))
  have hcomb_even : HasSum (fun k : ℕ ↦ g (2 * k))
      ((Real.Gamma (1 / 2 + T / ν) / (Real.sqrt Real.pi * Real.Gamma (T / ν))) * y *
        ordinaryHypergeometric (1 / 2 + T / ν) 1 (3 / 2) (y ^ 2)) :=
    (hasSum_odd_part_svg ha hy0 hdom).congr_fun fun k ↦ by dsimp only [g]
  have hcomb_odd : HasSum (fun k : ℕ ↦ g (2 * k + 1))
      ((1 / 2 : ℝ) * ((1 - y ^ 2) ^ (-(T / ν)) - 1)) :=
    (hasSum_even_part_svg ha hy0 hdom).congr_fun fun k ↦ by dsimp only [g]
  have hcomb := hcomb_even.even_add_odd hcomb_odd
  have hcomb' := hcomb.mul_left (K * Real.exp (-r * T))
  have hsum_eq : K * Real.exp (-r * T) *
      ((Real.Gamma (1 / 2 + T / ν) / (Real.sqrt Real.pi * Real.Gamma (T / ν))) * y *
          ordinaryHypergeometric (1 / 2 + T / ν) 1 (3 / 2) (y ^ 2) +
        (1 / 2 : ℝ) * ((1 - y ^ 2) ^ (-(T / ν)) - 1)) =
      bgEURPrice S₀ K r q (1 / ν) lam (1 / ν) lam T := by
    have h15_8 := ordinaryHypergeometric_two_mul_one_add_half ha
    have h15_4 := ordinaryHypergeometric_two_mul_one_add_half_sub ha hy_mem
    have hy2_eq : y ^ 2 = σ ^ 2 * ν / 2 := svg_y_sq_eq hν
    have hy_half : y / 2 = σ * Real.sqrt ν / (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow], show y = σ * Real.sqrt (ν / 2) from rfl, Real.sqrt_div hν.le]
      ring
    have hGa : Real.Gamma (T / ν) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGha : Real.Gamma (1 / 2 + T / ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG1a : Real.Gamma (1 + T / ν) = (T / ν) * Real.Gamma (T / ν) := by
      rw [add_comm, Real.Gamma_add_one ha.ne']
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hbracket :
        (1 - σ ^ 2 * ν / 2) ^ (-T / ν) - 1 +
          (Real.Gamma (1 / 2 + T / ν) / (2 * Real.sqrt Real.pi * Real.Gamma (1 + T / ν))) *
            (ordinaryHypergeometric (2 * T / ν) 1 (1 + T / ν) (1 / 2) -
              ordinaryHypergeometric (2 * T / ν) 1 (1 + T / ν)
                (1 / 2 - σ * Real.sqrt ν / (2 : ℝ) ^ (3 / 2 : ℝ))) =
          (Real.Gamma (1 / 2 + T / ν) / (Real.sqrt Real.pi * Real.Gamma (T / ν))) * y *
              ordinaryHypergeometric (1 / 2 + T / ν) 1 (3 / 2) (y ^ 2) +
            (1 / 2 : ℝ) * ((1 - y ^ 2) ^ (-(T / ν)) - 1) := by
      rw [show 2 * T / ν = 2 * (T / ν) by ring, h15_8, ← hy_half, h15_4, hy2_eq,
        show -T / ν = -(T / ν) by ring]
      set F := ordinaryHypergeometric (1 / 2 + T / ν) 1 (3 / 2) (σ ^ 2 * ν / 2)
      set P := (1 - σ ^ 2 * ν / 2) ^ (-(T / ν))
      rw [hG1a]
      field_simp [hGa, hGha, hsqrt_ne]
      ring
    rw [svgEURPrice_atm hS₀ hK hσ hν hT hdom hk, hbracket]
  rw [hsum_eq] at hcomb'
  refine hcomb'.congr_fun fun n ↦ ?_
  dsimp only [g, y]; ring

/-- Corrected Aguilar (2020) ATM European call series (`tsum` form, starting at $n = 1$)
for the symmetric Variance Gamma model (`\eqref{eq:navas2}`,
`sections/6_particular_cases.tex:450–457`). -/
theorem svgEURPrice_atm_eq_tsum {S₀ K r q σ ν T : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K)
    (hσ : 0 < σ) (hν : 0 < ν) (hT : 0 < T) (hdom : σ * Real.sqrt (ν / 2) < 1)
    (hk : logForwardMoneyness S₀ K r q
      (bgCompensator (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))
        (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))) T = 0) :
    let lam := 1 / (σ * Real.sqrt (ν / 2))
    bgEURPrice S₀ K r q (1 / ν) lam (1 / ν) lam T =
      (K * Real.exp (-r * T) / (2 * Real.Gamma (T / ν))) *
        ∑' n : ℕ,
          (Real.Gamma ((n + 1 : ℝ) / 2 + T / ν) / Real.Gamma ((n + 1 : ℝ) / 2 + 1)) *
            (σ * Real.sqrt (ν / 2)) ^ (n + 1) := by
  intro lam
  have hs := (hasSum_svgEURPrice_atm_series hS₀ hK hσ hν hT hdom hk).tsum_eq
  simp_rw [tsum_mul_left] at hs
  exact hs.symm

/-- Concrete counterexample refuting the argument $x / \lambda$ (instead of $x / (2\lambda)$) in
line 396 of `sections/6_particular_cases.tex` (`arXiv:2510.01211v2`) at
$\nu = 1$, $\lambda = 2$, $T = 1$, $x = 1$. -/
theorem bgHyperH_svg_ne_source_typo :
    bgHyperH (1 / 1) 2 (1 / 1) 2 1 1 ≠
      (Real.Gamma (1 / 2 + 1 / 1) / (2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / 1))) *
        ordinaryHypergeometric ((2 : ℝ) * 1 / 1) 1 (1 + (1 : ℝ) / 1) (1 / 2 : ℝ) := by
  rw [svgHyperH_eq one_pos two_pos one_pos 1]
  have h1 : ordinaryHypergeometric (2 : ℝ) 1 2 (1 / (2 * 2) : ℝ) = 4 / 3 := by
    have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have htr := Real.ordinaryHypergeometric_euler_transform 2 1 hc
      (by norm_num : |(1 : ℝ) / (2 * 2)| < 1)
    rw [htr, sub_self, ordinaryHypergeometric_symm, ordinaryHypergeometric_zero_right_eq_one,
      mul_one]
    norm_num
  have h2 : ordinaryHypergeometric (2 : ℝ) 1 2 (1 / 2 : ℝ) = 2 := by
    have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have htr := Real.ordinaryHypergeometric_euler_transform 2 1 hc
      (by norm_num : |(1 : ℝ) / 2| < 1)
    rw [htr, sub_self, ordinaryHypergeometric_symm, ordinaryHypergeometric_zero_right_eq_one,
      mul_one]
    norm_num
  have hpref : Real.Gamma (1 / 2 + 1 / 1) / (2 * Real.sqrt Real.pi * Real.Gamma 2) = 1 / 4 := by
    rw [show (1 / 2 + 1 / 1 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, Real.Gamma_two]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num
  rw [show 2 * (1 : ℝ) / 1 = 2 by norm_num, show (1 : ℝ) + 1 / 1 = 2 by norm_num,
    show (1 : ℝ) / (2 * 2) = 1 / (2 * 2 : ℝ) by norm_num, hpref, h1, h2]
  norm_num

/-- Concrete counterexample refuting the printed `\eqref{eq:navas2}`
(`sections/6_particular_cases.tex:450–457`, `arXiv:2510.01211v2`), which sums from $n = 0$ with
$\Gamma((n + 1)/2 + T / \nu)$, at $K = 1$, $r = q = 0$, $\sigma = 1/4$, $\nu = 1$, $T = 1$,
and ATM spot $S_0 = (1 - \sigma^2 \nu / 2)^{-1}$. -/
theorem svgEURPrice_atm_ne_source_eq_6_20 :
    let σ : ℝ := 1 / 4
    let ν : ℝ := 1
    let T : ℝ := 1
    let y : ℝ := σ * Real.sqrt (ν / 2)
    let lam : ℝ := 1 / y
    let S₀ : ℝ := (1 - σ ^ 2 * ν / 2)⁻¹
    bgEURPrice S₀ 1 0 0 (1 / ν) lam (1 / ν) lam T ≠
      (1 * Real.exp (-(0 : ℝ) * T) / (2 * Real.Gamma (T / ν))) *
        ∑' n : ℕ,
          (Real.Gamma (((n : ℝ) + 1) / 2 + T / ν) / Real.Gamma ((n : ℝ) / 2 + 1)) *
            y ^ n := by
  intro σ ν T y lam S₀ heq
  have hy_pos : 0 < y := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hy_lt : y < 1 / 4 := by
    have hs : Real.sqrt (1 / 2 : ℝ) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    dsimp only [y, σ, ν]; nlinarith
  have hdom : σ * Real.sqrt (ν / 2) < 1 := lt_trans hy_lt (by norm_num)
  have h1m_pos : 0 < 1 - σ ^ 2 * ν / 2 := svg_one_sub_sq_pos (by norm_num) (by norm_num) hdom
  have hS₀ : 0 < S₀ := inv_pos.mpr h1m_pos
  have hk : logForwardMoneyness S₀ 1 0 0 (bgCompensator (1 / ν) lam (1 / ν) lam) T = 0 := by
    rw [logForwardMoneyness_def, div_one, svgCompensator_eq (by norm_num) (by norm_num) hdom]
    dsimp only [S₀, ν, T]
    rw [Real.log_inv]; ring
  have hs := hasSum_svgEURPrice_atm_series (r := 0) (q := 0) hS₀ one_pos (by norm_num) one_pos
    one_pos hdom hk
  have hs_geom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * y ^ (n + 1))
      (bgEURPrice S₀ 1 0 0 (1 / ν) lam (1 / ν) lam T) := by
    refine hs.congr_fun fun n ↦ ?_
    have hGn : Real.Gamma ((n + 1 : ℝ) / 2 + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [div_one, Real.Gamma_one, mul_one, neg_zero, Real.exp_zero, mul_one,
      div_self hGn]; dsimp only [y]; ring
  have hprice_eq : bgEURPrice S₀ 1 0 0 (1 / ν) lam (1 / ν) lam T = 1 / 2 * (y / (1 - y)) := by
    have hgeo := (hasSum_geometric_of_lt_one hy_pos.le hdom).mul_left (1 / 2 * y)
    refine hs_geom.unique (hgeo.congr_fun fun n ↦ ?_) |>.trans ?_
    · rw [pow_succ']; ring
    · ring
  have hprice_pos : 0 < bgEURPrice S₀ 1 0 0 (1 / ν) lam (1 / ν) lam T := by
    rw [hprice_eq]; exact mul_pos (by norm_num) (div_pos hy_pos (sub_pos.mpr hdom))
  have hprice_lt : bgEURPrice S₀ 1 0 0 (1 / ν) lam (1 / ν) lam T < 1 / 6 := by
    rw [hprice_eq]
    have h1y : (3 / 4 : ℝ) < 1 - y := by linarith
    have hdiv : y / (1 - y) < (1 / 4) / (3 / 4) :=
      (div_lt_div_iff₀ (sub_pos.mpr hdom) (by norm_num)).mpr (by dsimp only [y] at *; nlinarith)
    linarith
  let src : ℕ → ℝ := fun n ↦
    (Real.Gamma (((n : ℝ) + 1) / 2 + T / ν) / Real.Gamma ((n : ℝ) / 2 + 1)) * y ^ n
  change bgEURPrice S₀ 1 0 0 (1 / ν) lam (1 / ν) lam T =
      (1 * Real.exp (-(0 : ℝ) * T) / (2 * Real.Gamma (T / ν))) * ∑' n : ℕ, src n at heq
  rw [show (1 * Real.exp (-(0 : ℝ) * T) / (2 * Real.Gamma (T / ν))) = 1 / 2 by
    dsimp only [T, ν]; simp] at heq
  by_cases hsum : Summable src
  · have hnn : ∀ n : ℕ, 0 ≤ src n := fun n ↦
      mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by dsimp [T, ν]; positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg hy_pos.le n)
    have hge0 : src 0 ≤ ∑' n : ℕ, src n := by
      rw [hsum.tsum_eq_zero_add]
      exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ hnn (n + 1))
    have h0_eq : 1 / 2 * src 0 = Real.sqrt Real.pi / 4 := by
      dsimp only [src, T, ν]
      rw [Nat.cast_zero, zero_add, zero_div, zero_add, div_one, pow_zero, mul_one, Real.Gamma_one,
        div_one, show (1 / 2 + 1 : ℝ) = 1 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    have hsqrt_gt : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
    linarith
  · rw [tsum_eq_zero_of_not_summable hsum, mul_zero] at heq
    linarith

/-- Concrete joint intended-domain non-vacuity witness showing all hypotheses of `svgEURPrice_atm`
and `hasSum_svgEURPrice_atm_series` are simultaneously satisfied at
$K = 1, r = q = 0, \sigma = 1/4, \nu = 1, T = 1, S_0 = (1 - \sigma^2 \nu / 2)^{-1}$. -/
theorem svg_joint_domain_witness :
    ∃ S₀ K r q σ ν T : ℝ,
      0 < S₀ ∧ 0 < K ∧ 0 < σ ∧ 0 < ν ∧ 0 < T ∧ σ * Real.sqrt (ν / 2) < 1 ∧
        1 < 1 / (σ * Real.sqrt (ν / 2)) ∧
        logForwardMoneyness S₀ K r q
          (bgCompensator (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))
            (1 / ν) (1 / (σ * Real.sqrt (ν / 2)))) T = 0 := by
  have hy_lt : (1 / 4 : ℝ) * Real.sqrt (1 / 2) < 1 := by
    have hs : Real.sqrt (1 / 2 : ℝ) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    nlinarith
  have hS₀ : 0 < (1 - (1 / 4 : ℝ) ^ 2 * 1 / 2)⁻¹ :=
    inv_pos.mpr (svg_one_sub_sq_pos (by norm_num) one_pos hy_lt)
  refine ⟨(1 - (1 / 4 : ℝ) ^ 2 * 1 / 2)⁻¹, 1, 0, 0, 1 / 4, 1, 1,
    hS₀, one_pos, by norm_num, one_pos, one_pos, hy_lt,
    (svg_y_lt_one_iff (by norm_num) one_pos).mp hy_lt, ?_⟩
  rw [logForwardMoneyness_def, div_one, svgCompensator_eq (by norm_num) one_pos hy_lt, Real.log_inv]
  ring

end Papers.arxiv_2510_01211
