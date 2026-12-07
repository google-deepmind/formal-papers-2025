module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deming Sheng, Ricardo Henao, "Learning
   Survival Distributions with the Asymmetric Laplace Distribution", arXiv:2505.03712 (v2),
   https://arxiv.org/abs/2505.03712. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.QuantileLoss
public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Papers.arxiv_2505_03712.Defs
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.LogNormal.Quantile
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Quantile-Regression ALD Reparameterization and Survival Analysis Baselines

This module formalizes Corollary 3.2 (Section 3.1), the comparison with Censored Quantile
Regression Neural Networks (Section 3.4), and the baseline analytical derivations (Appendix A.2)
of Deming Sheng and Ricardo Henao, *Learning Survival Distributions with the Asymmetric Laplace
Distribution* (`arXiv:2505.03712v2`), on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `aldQuantileParam`, `aldAsymmetryParam`, `aldQrScale`, `aldQrMeasure`, `aldQrPdf`,
  `aldMeasure_eq_aldQrMeasure`, `aldPdf_eq_aldQrPdf`, `cdf_aldMeasure_eq_cdf_aldQrMeasure`:
  Yu–Moyeed quantile-regression ALD reparameterization and exact measure/density/CDF equivalence.
* `qrNLL`, `pinballLoss`, `pinballLoss_eq_indicator`, `pinballLoss_eq_quantileLoss`,
  `integral_pinballLoss_aldMeasure_quantile_le`: quantile-regression NLL, pinball loss,
  `Statistics.quantileLoss` bridge, and population quantile optimality under `aldMeasure`.
* `portnoyWeight`, `cqrLoss`, `weighted_neg_log_aldQrPdf_eq`: Portnoy censored quantile-regression
  weights, pseudo-observation loss, and weighted negative log-likelihood.
* `logNormalLaw`, `stdNormal_cdf_eq_integral`, `logNormalPDFReal_eq_formula`,
  `cdf_logNormalLaw_eq_stdNormal`, `logNormalDatasetNLL`, `quantile_logNormalLaw_eq`:
  LogNormal MLE density, standard-normal CDF reduction, dataset NLL, and quantile function.
* `deepSurv_cumHazardFun_eq`, `deepSurv_survivalFun_eq`, `deepSurv_cdf_eq`,
  `deepSurv_hazardRate_eq`, `deepSurv_quantile_eq`: DeepSurv proportional-hazards identities.
* `deepHitMeasure`, `isProbabilityMeasure_deepHitMeasure`, `cdf_deepHitMeasure_eq`,
  `survivalFun_deepHitMeasure_eq`, `quantile_deepHitMeasure_le_iff`,
  `quantile_deepHitMeasure_eq_of_strictMono`: DeepHit discrete nonparametric survival distribution,
  cumulative distribution sum, survival function, and inverse-CDF quantiles.

## Source correspondence

* Corollary 3.2 (`\label{cor: 2}`, `example_paper.tex:247-249`) & Appendix A.2 Eqs. (16)–(18)
  (`example_paper.tex:771-796`): quantile-regression ALD reparameterization.
* Section 3.4 Eqs. (4)–(6) (`example_paper.tex:295-355`) & Appendix A.2 Eqs. (14)–(15), (19)–(22)
  (`example_paper.tex:752-770, 797-835`): QR NLL, pinball loss, and Portnoy / CQRNN objective.
* Appendix A.2 Eqs. (23)–(27) (`example_paper.tex:837-870`): LogNormal MLE baseline.
* Appendix A.2 Eqs. (28)–(35) (`example_paper.tex:872-921`): DeepSurv baseline.
* Appendix A.2 (`example_paper.tex:922`): DeepHit discrete nonparametric survival baseline.
-/

public section

namespace Papers.arxiv_2505_03712

open Filter MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Section 3.1 (Corollary 3.2) & Appendix A.2 (Eqs. 16–18): Quantile-regression ALD -/

/-- Percentile parameter $q = \frac{\kappa^2}{\kappa^2 + 1}$ mapping $\kappa > 0$ to $(0, 1)$. -/
noncomputable def aldQuantileParam (κ : ℝ) : ℝ := κ ^ 2 / (κ ^ 2 + 1)
theorem aldQuantileParam_def : aldQuantileParam = fun κ ↦ κ ^ 2 / (κ ^ 2 + 1) := by rfl
@[simp] theorem aldQuantileParam_apply (κ : ℝ) : aldQuantileParam κ = κ ^ 2 / (κ ^ 2 + 1) := by rfl

/-- Inverse asymmetry parameter $\kappa = \sqrt{\frac{q}{1 - q}}$ for $q \in (0, 1)$. -/
noncomputable def aldAsymmetryParam (q : ℝ) : ℝ := √(q / (1 - q))
theorem aldAsymmetryParam_def : aldAsymmetryParam = fun q ↦ √(q / (1 - q)) := by rfl
@[simp] theorem aldAsymmetryParam_apply (q : ℝ) : aldAsymmetryParam q = √(q / (1 - q)) := by rfl

/-- For $\kappa > 0$, `aldQuantileParam κ` lies strictly in $(0, 1)$. -/
theorem aldQuantileParam_mem_Ioo {κ : ℝ} (hκ : 0 < κ) : aldQuantileParam κ ∈ Ioo 0 1 := by
  rw [aldQuantileParam_apply, mem_Ioo]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- For $q \in (0, 1)$, `aldAsymmetryParam q` is strictly positive. -/
theorem aldAsymmetryParam_pos {q : ℝ} (hq : q ∈ Ioo 0 1) : 0 < aldAsymmetryParam q := by
  rw [aldAsymmetryParam_apply]; exact Real.sqrt_pos.mpr (div_pos hq.1 (sub_pos.mpr hq.2))

/-- Left-inverse identity `aldAsymmetryParam (aldQuantileParam κ) = κ` for $\kappa > 0$. -/
theorem aldAsymmetryParam_aldQuantileParam {κ : ℝ} (hκ : 0 < κ) :
    aldAsymmetryParam (aldQuantileParam κ) = κ := by
  rw [aldAsymmetryParam_apply, aldQuantileParam_apply]
  have hfrac : κ ^ 2 / (κ ^ 2 + 1) / (1 - κ ^ 2 / (κ ^ 2 + 1)) = κ ^ 2 := by field_simp; ring
  rw [hfrac, Real.sqrt_sq hκ.le]

/-- Right-inverse identity `aldQuantileParam (aldAsymmetryParam q) = q` for $q \in (0, 1)$. -/
theorem aldQuantileParam_aldAsymmetryParam {q : ℝ} (hq : q ∈ Ioo 0 1) :
    aldQuantileParam (aldAsymmetryParam q) = q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  rw [aldQuantileParam_apply, aldAsymmetryParam_apply, Real.sq_sqrt (div_nonneg hq.1.le h1q.le)]
  field_simp; ring

/-- `aldQuantileParam` restricts to a bijection from $(0, \infty)$ onto $(0, 1)$. -/
theorem bijOn_aldQuantileParam : BijOn aldQuantileParam (Ioi 0) (Ioo 0 1) := by
  refine ⟨fun _ hκ ↦ aldQuantileParam_mem_Ioo hκ, fun κ₁ hκ₁ κ₂ hκ₂ heq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← aldAsymmetryParam_aldQuantileParam hκ₁, heq, aldAsymmetryParam_aldQuantileParam hκ₂]
  · exact ⟨aldAsymmetryParam q, aldAsymmetryParam_pos hq, aldQuantileParam_aldAsymmetryParam hq⟩

/-- At $\theta$, the CDF of $\mathcal{AL}(\theta, \sigma, \kappa)$ equals `aldQuantileParam κ`. -/
theorem cdf_aldMeasure_self_eq_aldQuantileParam (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    cdf (aldMeasure θ σ κ) θ = aldQuantileParam κ := by
  rw [cdf_aldMeasure_self θ hσ hκ, aldQuantileParam_apply, add_comm]

/-- Under $\mathcal{AL}(\theta, \sigma, \kappa)$, the `aldQuantileParam κ`-quantile is $\theta$. -/
theorem quantile_aldMeasure_aldQuantileParam (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    (aldMeasure θ σ κ).quantile (aldQuantileParam κ) = θ :=
  Measure.quantile_eq_of_cdf_eq (aldMeasure θ σ κ)
    ((strictMono_cdf_aldMeasure θ hσ hκ).strictMonoOn _)
    (cdf_aldMeasure_self_eq_aldQuantileParam θ hσ hκ) (aldQuantileParam_mem_Ioo hκ)

/-- Yu–Moyeed quantile-regression Asymmetric Laplace probability measure with left rate
$\frac{1 - q}{\sigma}$ and right rate $\frac{q}{\sigma}$. -/
noncomputable def aldQrMeasure (θ σ q : ℝ) : Measure ℝ :=
  asymmetricLaplaceMeasure θ ((1 - q) / σ) (q / σ)
theorem aldQrMeasure_def (θ σ q : ℝ) :
    aldQrMeasure θ σ q = asymmetricLaplaceMeasure θ ((1 - q) / σ) (q / σ) := by rfl

/-- Real-valued Lebesgue density $f_{\mathrm{ALD,QR}}(y; \theta, \sigma, q)$ of `aldQrMeasure`. -/
noncomputable def aldQrPdf (θ σ q y : ℝ) : ℝ :=
  asymmetricLaplacePDFReal θ ((1 - q) / σ) (q / σ) y
theorem aldQrPdf_def (θ σ q y : ℝ) :
    aldQrPdf θ σ q y = asymmetricLaplacePDFReal θ ((1 - q) / σ) (q / σ) y := by rfl

/-- For $\sigma > 0$ and $q \in (0, 1)$, `aldQrMeasure θ σ q` is a probability measure. -/
theorem isProbabilityMeasure_aldQrMeasure (θ : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1) :
    IsProbabilityMeasure (aldQrMeasure θ σ q) := by
  rw [aldQrMeasure_def]
  exact isProbabilityMeasure_asymmetricLaplaceMeasure
    (div_pos (sub_pos.mpr hq.2) hσ) (div_pos hq.1 hσ) θ

/-- Strict positivity of `aldQrPdf θ σ q y` for $\sigma > 0$ and $q \in (0, 1)$. -/
theorem aldQrPdf_pos (θ : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1) (y : ℝ) :
    0 < aldQrPdf θ σ q y := by
  rw [aldQrPdf_def]
  exact asymmetricLaplacePDFReal_pos (div_pos (sub_pos.mpr hq.2) hσ) (div_pos hq.1 hσ) θ y

/-- Closed-form piecewise density formula for $f_{\mathrm{ALD,QR}}(y; \theta, \sigma, q)$. -/
theorem aldQrPdf_eq (θ : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1) (y : ℝ) :
    aldQrPdf θ σ q y = q * (1 - q) / σ *
      if θ ≤ y then Real.exp (q / σ * (θ - y)) else Real.exp ((1 - q) / σ * (y - θ)) := by
  have hl : 0 < (1 - q) / σ := div_pos (sub_pos.mpr hq.2) hσ
  have hr : 0 < q / σ := div_pos hq.1 hσ
  have hpref : (1 - q) / σ * (q / σ) / ((1 - q) / σ + q / σ) = q * (1 - q) / σ := by
    field_simp; ring
  rw [aldQrPdf_def]
  rcases lt_trichotomy y θ with hy | rfl | hy
  · rw [asymmetricLaplacePDFReal_of_le hl hr hy.le, hpref, ite_eq_right (not_le.mpr hy)]
  · rw [asymmetricLaplacePDFReal_of_le hl hr le_rfl, hpref, ite_eq_left le_rfl]; simp
  · rw [asymmetricLaplacePDFReal_of_lt hl hr hy, hpref, ite_eq_left hy.le]; congr 2; ring

/-- Closed-form piecewise CDF formula for $F_{\mathrm{ALD,QR}}(y; \theta, \sigma, q)$. -/
theorem cdf_aldQrMeasure_eq (θ : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1) (y : ℝ) :
    cdf (aldQrMeasure θ σ q) y =
      if θ ≤ y then 1 - (1 - q) * Real.exp (q / σ * (θ - y))
      else q * Real.exp ((1 - q) / σ * (y - θ)) := by
  have hl : 0 < (1 - q) / σ := div_pos (sub_pos.mpr hq.2) hσ
  have hr : 0 < q / σ := div_pos hq.1 hσ
  have hr_sum : q / σ / ((1 - q) / σ + q / σ) = q := by field_simp; ring
  have hl_sum : (1 - q) / σ / ((1 - q) / σ + q / σ) = 1 - q := by field_simp; ring
  rw [aldQrMeasure_def, cdf_asymmetricLaplaceMeasure_eq hl hr θ y]
  rcases lt_trichotomy y θ with hy | rfl | hy
  · rw [ite_eq_left hy.le, ite_eq_right (not_le.mpr hy), hr_sum]
  · rw [ite_eq_left le_rfl, ite_eq_left le_rfl, hr_sum]; simp
  · rw [ite_eq_right (not_le.mpr hy), ite_eq_left hy.le, hl_sum]; congr 3; ring

/-- For $\sigma > 0$ and $q \in (0, 1)$, the $q$-th quantile of `aldQrMeasure θ σ q` is $\theta$. -/
@[simp] theorem quantile_aldQrMeasure_self (θ : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1) :
    (aldQrMeasure θ σ q).quantile q = θ := by
  have hl : 0 < (1 - q) / σ := div_pos (sub_pos.mpr hq.2) hσ
  have hr : 0 < q / σ := div_pos hq.1 hσ
  have hr_sum : q / σ / ((1 - q) / σ + q / σ) = q := by field_simp; ring
  have hloc := quantile_asymmetricLaplaceMeasure_location (m := θ) hl hr
  rwa [← aldQrMeasure_def, hr_sum] at hloc

/-- Transformed scale parameter $\sigma_{\mathrm{QR}}(\sigma, \kappa) =
\frac{\sigma \kappa}{\sqrt{2}(\kappa^2 + 1)}$ aligning `aldMeasure` with `aldQrMeasure`. -/
noncomputable def aldQrScale (σ κ : ℝ) : ℝ := σ * κ / (√2 * (κ ^ 2 + 1))
theorem aldQrScale_def : aldQrScale = fun σ κ ↦ σ * κ / (√2 * (κ ^ 2 + 1)) := by rfl
@[simp] theorem aldQrScale_apply (σ κ : ℝ) : aldQrScale σ κ = σ * κ / (√2 * (κ ^ 2 + 1)) := by rfl

/-- Strict positivity of `aldQrScale σ κ` when $\sigma > 0$ and $\kappa > 0$. -/
theorem aldQrScale_pos {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) : 0 < aldQrScale σ κ := by
  rw [aldQrScale_apply]; positivity

private lemma aldQr_leftRate_eq (σ κ : ℝ) :
    (1 - aldQuantileParam κ) / aldQrScale σ κ = aldLeftRate σ κ := by
  rw [aldQuantileParam_apply, aldQrScale_apply, aldLeftRate_apply]
  have hnum : (1 - κ ^ 2 / (κ ^ 2 + 1)) * (√2 * (κ ^ 2 + 1)) = √2 := by field_simp; ring
  rw [div_div_eq_mul_div, hnum]

private lemma aldQr_rightRate_eq (σ κ : ℝ) :
    aldQuantileParam κ / aldQrScale σ κ = aldRightRate σ κ := by
  rw [aldQuantileParam_apply, aldQrScale_apply, aldRightRate_apply]
  have hnum : κ ^ 2 / (κ ^ 2 + 1) * (√2 * (κ ^ 2 + 1)) = √2 * κ * κ := by field_simp
  rw [div_div_eq_mul_div, hnum]
  by_cases hκ : κ = 0
  · subst hκ; simp
  · exact mul_div_mul_right (√2 * κ) σ hκ

/-- Exact measure identity between `aldMeasure` and `aldQrMeasure` under `aldQrScale`. -/
theorem aldMeasure_eq_aldQrMeasure (θ σ κ : ℝ) :
    aldMeasure θ σ κ = aldQrMeasure θ (aldQrScale σ κ) (aldQuantileParam κ) := by
  rw [aldMeasure_def, aldQrMeasure_def, aldQr_leftRate_eq, aldQr_rightRate_eq]

/-- Exact density identity between `aldPdf` and `aldQrPdf` under `aldQrScale`. -/
theorem aldPdf_eq_aldQrPdf (θ σ κ y : ℝ) :
    aldPdf θ σ κ y = aldQrPdf θ (aldQrScale σ κ) (aldQuantileParam κ) y := by
  rw [aldPdf_def, aldQrPdf_def, aldQr_leftRate_eq, aldQr_rightRate_eq]

/-- Exact CDF identity between `aldMeasure` and `aldQrMeasure` under `aldQrScale`. -/
theorem cdf_aldMeasure_eq_cdf_aldQrMeasure (θ σ κ y : ℝ) :
    cdf (aldMeasure θ σ κ) y =
      cdf (aldQrMeasure θ (aldQrScale σ κ) (aldQuantileParam κ)) y := by
  rw [aldMeasure_eq_aldQrMeasure]

/-- Witness at $\theta = 0, \sigma = 1, \kappa = 1, y = 0$ showing that keeping $\sigma$
numerically unrescaled yields unequal densities ($\frac{1}{\sqrt{2}} \neq \frac{1}{4}$). -/
theorem aldPdf_ne_aldQrPdf_same_scale :
    aldPdf 0 1 1 0 ≠ aldQrPdf 0 1 (aldQuantileParam 1) 0 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hlhs : aldPdf 0 1 1 0 = √2 / 2 := by rw [aldPdf_self 0 h1 h1]; ring
  have hrhs : aldQrPdf 0 1 (aldQuantileParam 1) 0 = 1 / 4 := by
    have hq : aldQuantileParam 1 = 1 / 2 := by rw [aldQuantileParam_apply]; norm_num
    rw [hq, aldQrPdf_eq 0 h1 (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) 0, ite_eq_left le_rfl]
    norm_num
  rw [hlhs, hrhs]
  intro heq
  have hsq : (√2 / 2) ^ 2 = ((1 : ℝ) / 4) ^ 2 := congrArg (· ^ 2) heq
  rw [div_pow, Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq

/-! ### Section 3.4 (Eqs. 4–5) & Appendix A.2 (Eqs. 19–20): QR NLL & pinball loss -/

/-- Quantile-regression negative log-likelihood $\mathcal{L}_{\mathrm{QR}}(y; \theta, \sigma,
q)$. -/
noncomputable def qrNLL (θ σ q y : ℝ) : ℝ :=
  Real.log σ - Real.log (q * (1 - q)) +
    1 / σ * if θ ≤ y then q * (y - θ) else (1 - q) * (θ - y)
theorem qrNLL_def : qrNLL = fun θ σ q y ↦ Real.log σ - Real.log (q * (1 - q)) +
    1 / σ * if θ ≤ y then q * (y - θ) else (1 - q) * (θ - y) := by rfl
@[simp] theorem qrNLL_apply (θ σ q y : ℝ) : qrNLL θ σ q y = Real.log σ - Real.log (q * (1 - q)) +
    1 / σ * if θ ≤ y then q * (y - θ) else (1 - q) * (θ - y) := by rfl

/-- Exact identity $-\log f_{\mathrm{ALD,QR}}(y; \theta, \sigma, q) =
\mathcal{L}_{\mathrm{QR}}(y; \theta, \sigma, q)$ for $\sigma > 0$ and $q \in (0, 1)$. -/
theorem neg_log_aldQrPdf_eq (θ : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1) (y : ℝ) :
    -Real.log (aldQrPdf θ σ q y) = qrNLL θ σ q y := by
  have hq1 : 0 < q * (1 - q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  have hpref : 0 < q * (1 - q) / σ := div_pos hq1 hσ
  rw [aldQrPdf_eq θ hσ hq y, qrNLL_apply]
  by_cases hy : θ ≤ y
  · rw [ite_eq_left hy, ite_eq_left hy, Real.log_mul hpref.ne' (Real.exp_pos _).ne',
      Real.log_div hq1.ne' hσ.ne', Real.log_exp]; ring
  · rw [ite_eq_right hy, ite_eq_right hy, Real.log_mul hpref.ne' (Real.exp_pos _).ne',
      Real.log_div hq1.ne' hσ.ne', Real.log_exp]; ring

/-- Pinball (checkmark) loss $\mathcal{L}_{\mathrm{QR}}(y; \theta_q, q)$. -/
noncomputable def pinballLoss (θ_q q y : ℝ) : ℝ :=
  if θ_q ≤ y then q * (y - θ_q) else (1 - q) * (θ_q - y)
theorem pinballLoss_def :
    pinballLoss = fun θ_q q y ↦ if θ_q ≤ y then q * (y - θ_q) else (1 - q) * (θ_q - y) := by rfl
@[simp] theorem pinballLoss_apply (θ_q q y : ℝ) :
    pinballLoss θ_q q y = if θ_q ≤ y then q * (y - θ_q) else (1 - q) * (θ_q - y) := by rfl

/-- Indicator identity $\mathcal{L}_{\mathrm{QR}}(y; \theta_q, q) =
(y - \theta_q)(q - \mathbb{I}[\theta_q > y])$. -/
theorem pinballLoss_eq_indicator (θ_q q y : ℝ) :
    pinballLoss θ_q q y = (y - θ_q) * (q - if y < θ_q then 1 else 0) := by
  rw [pinballLoss_apply]
  by_cases hy : θ_q ≤ y
  · rw [ite_eq_left hy, ite_eq_right (not_lt.mpr hy)]; ring
  · rw [ite_eq_right hy, ite_eq_left (not_le.mp hy)]; ring

/-- Bridge identifying `pinballLoss θ_q q y` with `Statistics.quantileLoss q (y - θ_q)`. -/
theorem pinballLoss_eq_quantileLoss (θ_q q y : ℝ) :
    pinballLoss θ_q q y = Statistics.quantileLoss q (y - θ_q) := by
  rw [pinballLoss_apply]
  rcases lt_trichotomy y θ_q with hy | rfl | hy
  · rw [ite_eq_right (not_le.mpr hy), Statistics.quantileLoss_of_nonpos q (sub_nonpos.mpr hy.le)]
    ring
  · rw [ite_eq_left le_rfl, sub_self, mul_zero, Statistics.quantileLoss_zero]
  · rw [ite_eq_left hy.le, Statistics.quantileLoss_of_pos q (sub_pos.mpr hy)]

/-- Decomposition of `qrNLL` into scale/quantile log-normalizer plus scaled `pinballLoss`. -/
theorem qrNLL_eq_pinballLoss (θ σ q y : ℝ) :
    qrNLL θ σ q y = Real.log σ - Real.log (q * (1 - q)) + pinballLoss θ q y / σ := by
  rw [qrNLL_apply, pinballLoss_apply]; ring

/-- Integrability of `y ↦ pinballLoss ϑ q y` under `aldMeasure θ σ κ` for $\sigma, \kappa > 0$. -/
theorem integrable_pinballLoss_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (ϑ q : ℝ) : Integrable (fun y ↦ pinballLoss ϑ q y) (aldMeasure θ σ κ) := by
  have : IsProbabilityMeasure (aldMeasure θ σ κ) := isProbabilityMeasure_aldMeasure θ hσ hκ
  have hid : Integrable id (aldMeasure θ σ κ) := by
    rw [aldMeasure_def]
    exact integrable_id_asymmetricLaplaceMeasure θ (aldLeftRate σ κ) (aldRightRate σ κ)
  simp_rw [pinballLoss_eq_quantileLoss]
  exact Statistics.integrable_quantileLoss_sub hid q ϑ

/-- Under $\mathcal{AL}(\theta, \sigma, \kappa)$ ($\sigma, \kappa > 0$), the $q$-th quantile
minimizes $\vartheta \mapsto \int \mathcal{L}_{\mathrm{QR}}(y; \vartheta, q)\,d\mu$ for
$q \in (0, 1)$. -/
theorem integral_pinballLoss_aldMeasure_quantile_le (θ : ℝ) {σ κ q : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hq : q ∈ Ioo 0 1) (ϑ : ℝ) :
    ∫ y, pinballLoss ((aldMeasure θ σ κ).quantile q) q y ∂aldMeasure θ σ κ ≤
      ∫ y, pinballLoss ϑ q y ∂aldMeasure θ σ κ := by
  have : IsProbabilityMeasure (aldMeasure θ σ κ) := isProbabilityMeasure_aldMeasure θ hσ hκ
  have hid : Integrable id (aldMeasure θ σ κ) := by
    rw [aldMeasure_def]
    exact integrable_id_asymmetricLaplaceMeasure θ (aldLeftRate σ κ) (aldRightRate σ κ)
  have hmin := Statistics.integral_quantileLoss_sub_quantile_le hid hq.1 hq.2 ϑ
  rw [Measure.map_id] at hmin
  simpa only [pinballLoss_eq_quantileLoss, id_eq] using hmin

/-! ### Section 3.4 (Eq. 6) & Appendix A.2 (Eqs. 14–15, 21–22): Portnoy / CQRNN censored loss -/

/-- Portnoy censored quantile-regression weight $w = \frac{q - q_c}{1 - q_c}$. -/
noncomputable def portnoyWeight (q q_c : ℝ) : ℝ := (q - q_c) / (1 - q_c)
theorem portnoyWeight_def : portnoyWeight = fun q q_c ↦ (q - q_c) / (1 - q_c) := by rfl
@[simp] theorem portnoyWeight_apply (q q_c : ℝ) : portnoyWeight q q_c = (q - q_c) / (1 - q_c) := by
  rfl

/-- When $q_c < q < 1$, Portnoy's weight satisfies $w \in (0, 1)$. -/
theorem portnoyWeight_mem_Ioo {q q_c : ℝ} (hqcq : q_c < q) (hq1 : q < 1) :
    portnoyWeight q q_c ∈ Ioo 0 1 := by
  have h1qc : 0 < 1 - q_c := by linarith
  rw [portnoyWeight_apply, mem_Ioo]
  exact ⟨div_pos (sub_pos.mpr hqcq) h1qc, (div_lt_one h1qc).mpr (by linarith)⟩

/-- Complementary weight identity $1 - w = \frac{1 - q}{1 - q_c}$ whenever $q_c \neq 1$. -/
theorem one_sub_portnoyWeight {q q_c : ℝ} (hqc : q_c ≠ 1) :
    1 - portnoyWeight q q_c = (1 - q) / (1 - q_c) := by
  have h1qc : 1 - q_c ≠ 0 := sub_ne_zero.mpr hqc.symm
  rw [portnoyWeight_apply]; field_simp; ring

/-- Per-sample Portnoy / CQRNN censored quantile-regression loss combining censoring point $y$
and pseudo-observation $y^*$ with weight $w$. -/
noncomputable def cqrLoss (θ_q q w y y_star : ℝ) : ℝ :=
  w * pinballLoss θ_q q y + (1 - w) * pinballLoss θ_q q y_star
theorem cqrLoss_def : cqrLoss = fun θ_q q w y y_star ↦
    w * pinballLoss θ_q q y + (1 - w) * pinballLoss θ_q q y_star := by rfl
@[simp] theorem cqrLoss_apply (θ_q q w y y_star : ℝ) :
    cqrLoss θ_q q w y y_star = w * pinballLoss θ_q q y + (1 - w) * pinballLoss θ_q q y_star := by
  rfl

/-- Weighted negative log-likelihood derivation of `cqrLoss` for $\sigma > 0$ and $q \in (0, 1)$. -/
theorem weighted_neg_log_aldQrPdf_eq (θ_q : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Ioo 0 1)
    (w y y_star : ℝ) :
    -(w * Real.log (aldQrPdf θ_q σ q y) + (1 - w) * Real.log (aldQrPdf θ_q σ q y_star)) =
      Real.log σ - Real.log (q * (1 - q)) + cqrLoss θ_q q w y y_star / σ := by
  have hy : -Real.log (aldQrPdf θ_q σ q y) = qrNLL θ_q σ q y := neg_log_aldQrPdf_eq θ_q hσ hq y
  have hys : -Real.log (aldQrPdf θ_q σ q y_star) = qrNLL θ_q σ q y_star :=
    neg_log_aldQrPdf_eq θ_q hσ hq y_star
  calc -(w * Real.log (aldQrPdf θ_q σ q y) + (1 - w) * Real.log (aldQrPdf θ_q σ q y_star))
      = w * (-Real.log (aldQrPdf θ_q σ q y)) +
          (1 - w) * (-Real.log (aldQrPdf θ_q σ q y_star)) := by ring
    _ = w * qrNLL θ_q σ q y + (1 - w) * qrNLL θ_q σ q y_star := by rw [hy, hys]
    _ = Real.log σ - Real.log (q * (1 - q)) + cqrLoss θ_q q w y y_star / σ := by
        rw [qrNLL_eq_pinballLoss, qrNLL_eq_pinballLoss, cqrLoss_apply]; ring

/-- Witness at $\theta_q = 0, \sigma = 1, q = \frac{1}{2}, w = \frac{1}{2}, y = 0, y^* = 1$
confirming that $-\big(\log f_{\mathrm{ALD,QR}}(y) + (1 - w) f_{\mathrm{ALD,QR}}(y^*)\big)$
differs from the weighted negative log-likelihood. -/
theorem cqr_eq15_censored_term_ne_weighted_nll :
    -(Real.log (aldQrPdf 0 1 (1 / 2) 0) + (1 - 1 / 2) * aldQrPdf 0 1 (1 / 2) 1) ≠
      -(1 / 2 * Real.log (aldQrPdf 0 1 (1 / 2) 0) +
        (1 - 1 / 2) * Real.log (aldQrPdf 0 1 (1 / 2) 1)) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hq : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h0 : -Real.log (aldQrPdf 0 1 (1 / 2) 0) = -Real.log (1 / 4) := by
    rw [neg_log_aldQrPdf_eq 0 h1 hq 0, qrNLL_apply, ite_eq_left le_rfl]; norm_num
  have hrhs : -(1 / 2 * Real.log (aldQrPdf 0 1 (1 / 2) 0) +
      (1 - 1 / 2) * Real.log (aldQrPdf 0 1 (1 / 2) 1)) = -Real.log (1 / 4) + 1 / 4 := by
    rw [weighted_neg_log_aldQrPdf_eq 0 h1 hq (1 / 2) 0 1, cqrLoss_apply, pinballLoss_apply,
      pinballLoss_apply, ite_eq_left le_rfl, ite_eq_left zero_le_one]
    norm_num
  have hpos : 0 < aldQrPdf 0 1 (1 / 2) 1 := aldQrPdf_pos 0 h1 hq 1
  rw [hrhs]; intro heq; linarith

/-! ### Appendix A.2 (Eqs. 23–27): LogNormal MLE baseline -/

/-- Canonical LogNormal probability measure $\mathrm{LogNormal}(\mu, \eta^2)$ on $\mathbb{R}$. -/
noncomputable def logNormalLaw (μ η : ℝ) : Measure ℝ := logNormalMeasure μ ⟨η ^ 2, sq_nonneg η⟩
theorem logNormalLaw_def (μ η : ℝ) :
    logNormalLaw μ η = logNormalMeasure μ ⟨η ^ 2, sq_nonneg η⟩ := by rfl

/-- `logNormalLaw μ η` is a Borel probability measure for all $\mu, \eta \in \mathbb{R}$. -/
instance instIsProbabilityMeasureLogNormalLaw (μ η : ℝ) :
    IsProbabilityMeasure (logNormalLaw μ η) := by
  rw [logNormalLaw_def]; exact isProbabilityMeasure_logNormalMeasure μ ⟨η ^ 2, sq_nonneg η⟩

/-- If $Z \sim \mathcal{N}(\mu, \eta^2)$ under $P$, then
$\exp(Z) \sim \mathrm{LogNormal}(\mu, \eta^2)$ under $P$. -/
theorem hasLaw_exp_logNormalLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {μ η : ℝ} (hZ : HasLaw Z (gaussianReal μ ⟨η ^ 2, sq_nonneg η⟩) P) :
    HasLaw (fun ω ↦ Real.exp (Z ω)) (logNormalLaw μ η) P := by
  refine ⟨Real.measurable_exp.comp_aemeasurable hZ.aemeasurable, ?_⟩
  rw [logNormalLaw_def, logNormalMeasure_map_exp μ ⟨η ^ 2, sq_nonneg η⟩, ← hZ.map_eq,
    AEMeasurable.map_map_of_aemeasurable Real.measurable_exp.aemeasurable hZ.aemeasurable]
  rfl

/-- Standard normal CDF integral formula
$\Phi(z) = \frac{1}{\sqrt{2\pi}} \int_{(-\infty, z]} \exp\left(-\frac{t^2}{2}\right)\,dt$. -/
theorem stdNormal_cdf_eq_integral (z : ℝ) :
    cdf (gaussianReal 0 1) z =
      1 / √(2 * Real.pi) * ∫ t in Iic z, Real.exp (-(t ^ 2) / 2) := by
  have hcdf : cdf (gaussianReal 0 1) z = ∫ t in Iic z, gaussianPDFReal 0 1 t := by
    rw [cdf_gaussianReal_eq 0 one_ne_zero z, integral_Iic_gaussianPDFReal 0 one_ne_zero z]
  rw [hcdf, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  rw [gaussianPDFReal_zero_one t, one_div]; congr 2; ring

/-- Closed-form LogNormal density formula for $y > 0$ and $\eta > 0$. -/
theorem logNormalPDFReal_eq_formula (μ : ℝ) {η y : ℝ} (hy : 0 < y) (hη : 0 < η) :
    logNormalPDFReal μ ⟨η ^ 2, sq_nonneg η⟩ y =
      1 / (y * η * √(2 * Real.pi)) * Real.exp (-(Real.log y - μ) ^ 2 / (2 * η ^ 2)) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  have hv_coe : (v : ℝ) = η ^ 2 := rfl
  change logNormalPDFReal μ v y = _
  rw [logNormalPDFReal_of_pos hy μ v, hv_coe,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hη.le, one_div]
  congr 2; ring

/-- Closed-form LogNormal CDF reduction
$F_{\mathrm{LogNormal}}(y; \mu, \eta) = \Phi\left(\frac{\log y - \mu}{\eta}\right)$ for
$y, \eta > 0$. -/
theorem cdf_logNormalLaw_eq_stdNormal (μ : ℝ) {η y : ℝ} (hy : 0 < y) (hη : 0 < η) :
    cdf (logNormalLaw μ η) y = cdf (gaussianReal 0 1) ((Real.log y - μ) / η) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  have hv_coe : (v : ℝ) = η ^ 2 := rfl
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hη.ne' (hv_coe ▸ congrArg NNReal.toReal h)
  rw [logNormalLaw_def]
  change cdf (logNormalMeasure μ v) y = _
  rw [cdf_logNormalMeasure_eq μ hv y, ite_eq_right (not_le.mpr hy), cdf_gaussianReal_zero_one,
    hv_coe, Real.sqrt_mul zero_le_two, Real.sqrt_sq hη.le, div_div, mul_comm √2 η]

/-- Dataset censored negative log-likelihood $\mathcal{L}_{\mathrm{LogNormal}}$ over observed
($e = \mathrm{true}$) and right-censored ($e = \mathrm{false}$) samples. -/
noncomputable def logNormalDatasetNLL {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (μ η : X → ℝ) : ℝ :=
  -∑ n ∈ D.filter (fun n ↦ e n = true),
      Real.log (logNormalPDFReal (μ (x n)) ⟨(η (x n)) ^ 2, sq_nonneg (η (x n))⟩ (y n)) -
    ∑ n ∈ D.filter (fun n ↦ e n = false),
      Real.log (1 - cdf (logNormalLaw (μ (x n)) (η (x n))) (y n))
theorem logNormalDatasetNLL_def {ι X : Type*} (D : Finset ι) (y : ι → ℝ) (e : ι → Bool)
    (x : ι → X) (μ η : X → ℝ) : logNormalDatasetNLL D y e x μ η =
      -∑ n ∈ D.filter (fun n ↦ e n = true),
          Real.log (logNormalPDFReal (μ (x n)) ⟨(η (x n)) ^ 2, sq_nonneg (η (x n))⟩ (y n)) -
        ∑ n ∈ D.filter (fun n ↦ e n = false),
          Real.log (1 - cdf (logNormalLaw (μ (x n)) (η (x n))) (y n)) := by rfl

/-- Closed-form expansion of `logNormalDatasetNLL` when $y_n > 0$ and $\eta(x_n) > 0$ on $D$. -/
theorem logNormalDatasetNLL_eq_stdNormal {ι X : Type*} (D : Finset ι) {y : ι → ℝ} (e : ι → Bool)
    (x : ι → X) {μ η : X → ℝ} (hy : ∀ n ∈ D, 0 < y n) (hη : ∀ n ∈ D, 0 < η (x n)) :
    logNormalDatasetNLL D y e x μ η =
      (∑ n ∈ D.filter (fun n ↦ e n = true), (Real.log (y n * η (x n) * √(2 * Real.pi)) +
          (Real.log (y n) - μ (x n)) ^ 2 / (2 * η (x n) ^ 2))) -
        ∑ n ∈ D.filter (fun n ↦ e n = false),
          Real.log (1 - cdf (gaussianReal 0 1) ((Real.log (y n) - μ (x n)) / η (x n))) := by
  rw [logNormalDatasetNLL_def, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hyn : 0 < y n := hy n (Finset.mem_filter.mp hn).1
    have hηn : 0 < η (x n) := hη n (Finset.mem_filter.mp hn).1
    have hdenom : 0 < y n * η (x n) * √(2 * Real.pi) := by positivity
    rw [logNormalPDFReal_eq_formula (μ (x n)) hyn hηn,
      Real.log_mul (one_div_pos.mpr hdenom).ne' (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_exp]; ring
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnD : n ∈ D := (Finset.mem_filter.mp hn).1
    rw [cdf_logNormalLaw_eq_stdNormal (μ (x n)) (hy n hnD) (hη n hnD)]

/-- Closed-form LogNormal quantile identity $\theta_q^{\mathrm{LogNormal}} =
\exp\big(\mu + \eta \Phi^{-1}(q)\big)$ for $\eta > 0$ and $q \in (0, 1)$. -/
theorem quantile_logNormalLaw_eq (μ : ℝ) {η q : ℝ} (hη : 0 < η) (hq : q ∈ Ioo 0 1) :
    (logNormalLaw μ η).quantile q = Real.exp (μ + η * (gaussianReal 0 1).quantile q) := by
  let v : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  have hv_coe : (v : ℝ) = η ^ 2 := rfl
  rw [logNormalLaw_def]
  change (logNormalMeasure μ v).quantile q = _
  rw [quantile_logNormalMeasure μ v hq, quantile_gaussianReal_zero_one hq, hv_coe,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hη.le]; congr 1; ring

/-! ### Appendix A.2 (Eqs. 28–35): DeepSurv Cox proportional hazards baseline -/

/-- DeepSurv cumulative-hazard scaling $\Lambda(t \mid x) = \Lambda_0(t) e^{h(x)}$. -/
theorem deepSurv_cumHazardFun_eq {X : Type*} {μ μ₀ : Measure ℝ} {h : X → ℝ} {x : X}
    (hph : HasProportionalHazards μ μ₀ (Real.exp (h x))) (t : ℝ) :
    cumHazardFun μ t = cumHazardFun μ₀ t * Real.exp (h x) := by
  rw [hph.cumHazardFun_eq t, mul_comm]

/-- DeepSurv survival power identity $S(t \mid x) = S_0(t)^{e^{h(x)}}$. -/
theorem deepSurv_survivalFun_eq {X : Type*} {μ μ₀ : Measure ℝ} {h : X → ℝ} {x : X}
    (hph : HasProportionalHazards μ μ₀ (Real.exp (h x))) (t : ℝ) :
    survivalFun μ t = survivalFun μ₀ t ^ Real.exp (h x) := hph.survivalFun_eq t

/-- Exponential cumulative-hazard form $S(t \mid x) = \exp(-\Lambda_0(t) e^{h(x)})$ when
$S_0(t) > 0$. -/
theorem deepSurv_survivalFun_eq_exp {X : Type*} {μ μ₀ : Measure ℝ} {h : X → ℝ} {x : X}
    (hph : HasProportionalHazards μ μ₀ (Real.exp (h x))) {t : ℝ} (hS₀ : 0 < survivalFun μ₀ t) :
    survivalFun μ t = Real.exp (-cumHazardFun μ₀ t * Real.exp (h x)) := by
  have hS : 0 < survivalFun μ t := (hph.survivalFun_pos_iff t).mpr hS₀
  rw [survivalFun_eq_exp_neg_cumHazardFun hS, deepSurv_cumHazardFun_eq hph t, neg_mul]

/-- DeepSurv CDF identity $F_{\mathrm{DeepSurv}}(t \mid x) = 1 - S_0(t)^{e^{h(x)}}$. -/
theorem deepSurv_cdf_eq {X : Type*} {μ μ₀ : Measure ℝ} {h : X → ℝ} {x : X}
    (hph : HasProportionalHazards μ μ₀ (Real.exp (h x))) (t : ℝ) :
    cdf μ t = 1 - survivalFun μ₀ t ^ Real.exp (h x) := by
  have hsub : cdf μ t = 1 - survivalFun μ t := by rw [survivalFun_def]; ring
  rw [hsub, deepSurv_survivalFun_eq hph t]

/-- DeepSurv proportional-hazards rate scaling $\lambda(t \mid x) = \lambda_0(t) e^{h(x)}$ at any
point where `cdf μ₀` has derivative $d$ and $S_0(t) > 0$. -/
theorem deepSurv_hazardRate_eq {X : Type*} {μ μ₀ : Measure ℝ} {h : X → ℝ} {x : X}
    (hph : HasProportionalHazards μ μ₀ (Real.exp (h x))) {t d : ℝ}
    (hd : HasDerivAt (cdf μ₀) d t) (hS₀ : 0 < survivalFun μ₀ t) :
    hazardRate μ t = hazardRate μ₀ t * Real.exp (h x) := by
  set r : ℝ := Real.exp (h x)
  have hS₀_deriv : HasDerivAt (survivalFun μ₀) (-d) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hd)
    rw [zero_sub] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall (survivalFun_def μ₀))
  have hS_deriv : HasDerivAt (survivalFun μ) ((-d) * r * survivalFun μ₀ t ^ (r - 1)) t :=
    (hS₀_deriv.rpow_const (p := r) (Or.inl hS₀.ne')).congr_of_eventuallyEq
      (Eventually.of_forall hph.survivalFun_eq)
  have hcdf_deriv : HasDerivAt (cdf μ) (d * r * survivalFun μ₀ t ^ (r - 1)) t := by
    have h1' : HasDerivAt (fun u ↦ (1 : ℝ) - survivalFun μ u)
        (d * r * survivalFun μ₀ t ^ (r - 1)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hS_deriv using 1; ring
    refine h1'.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [survivalFun_def]; ring
  have hS : 0 < survivalFun μ t := (hph.survivalFun_pos_iff t).mpr hS₀
  rw [hazardRate_eq_div_of_hasDerivAt hcdf_deriv hS, hazardRate_eq_div_of_hasDerivAt hd hS₀,
    hph.survivalFun_eq t]
  have hrpow_split : survivalFun μ₀ t ^ r = survivalFun μ₀ t ^ (r - 1) * survivalFun μ₀ t := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring]
    rw [Real.rpow_add hS₀, Real.rpow_one]
  have hrpow_ne : survivalFun μ₀ t ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hS₀ (r - 1)).ne'
  rw [hrpow_split]; field_simp

/-- Quantile inversion for DeepSurv: when `cdf μ` is continuous, $F(\mu.\mathrm{quantile}(q) \mid x)
= q$ and $S_0(\mu.\mathrm{quantile}(q))^{e^{h(x)}} = 1 - q$ for $q \in (0, 1)$. -/
theorem deepSurv_quantile_eq {X : Type*} {μ μ₀ : Measure ℝ} {h : X → ℝ} {x : X}
    (hph : HasProportionalHazards μ μ₀ (Real.exp (h x))) (hcont : Continuous (cdf μ)) {q : ℝ}
    (hq : q ∈ Ioo 0 1) :
    cdf μ (μ.quantile q) = q ∧ survivalFun μ₀ (μ.quantile q) ^ Real.exp (h x) = 1 - q :=
  ⟨Measure.cdf_quantile μ hcont hq.1 hq.2, by
    linarith [Measure.cdf_quantile μ hcont hq.1 hq.2, deepSurv_cdf_eq hph (μ.quantile q)]⟩

/-- Canonical exponential-baseline instantiation of DeepSurv for $r_0 > 0$ and $q \in (0, 1)$. -/
theorem deepSurv_quantile_expMeasure {X : Type*} (h : X → ℝ) (x : X) {r₀ q : ℝ} (hr₀ : 0 < r₀)
    (hq : q ∈ Ioo 0 1) :
    HasProportionalHazards (expMeasure (Real.exp (h x) * r₀)) (expMeasure r₀) (Real.exp (h x)) ∧
      (expMeasure (Real.exp (h x) * r₀)).quantile q = -Real.log (1 - q) / (Real.exp (h x) * r₀) :=
  ⟨hasProportionalHazards_expMeasure hr₀ (Real.exp_pos (h x)),
    quantile_expMeasure (mul_pos (Real.exp_pos (h x)) hr₀) hq⟩

/-! ### Appendix A.2: DeepHit discrete nonparametric survival baseline -/

/-- Discrete nonparametric DeepHit survival measure $\sum_{k \in s} f_k \, \delta_{t_k}$ on
$\mathbb{R}$ supported on a finite event-time grid `grid` with predicted probabilities `f`. -/
noncomputable def deepHitMeasure {ι : Type*} (s : Finset ι) (grid f : ι → ℝ) : Measure ℝ :=
  ∑ k ∈ s, ENNReal.ofReal (f k) • Measure.dirac (grid k)

theorem deepHitMeasure_def {ι : Type*} (s : Finset ι) (grid f : ι → ℝ) :
    deepHitMeasure s grid f = ∑ k ∈ s, ENNReal.ofReal (f k) • Measure.dirac (grid k) := by rfl

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Any nonnegative probability weights summing to $1$ over `s` define a Borel probability measure
`deepHitMeasure s grid f`. -/
theorem isProbabilityMeasure_deepHitMeasure {ι : Type*} (s : Finset ι) (grid f : ι → ℝ)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hf1 : ∑ k ∈ s, f k = 1) :
    IsProbabilityMeasure (deepHitMeasure s grid f) := by
  refine ⟨?_⟩
  rw [deepHitMeasure_def, measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hf0, hf1, ENNReal.ofReal_one]

/-- Cumulative distribution function $F_{\mathrm{DeepHit}}(t) = \sum_{t_k \le t} f_k$ of the
discrete nonparametric DeepHit survival measure. -/
theorem cdf_deepHitMeasure_eq {ι : Type*} (s : Finset ι) (grid f : ι → ℝ)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hf1 : ∑ k ∈ s, f k = 1) (t : ℝ) :
    cdf (deepHitMeasure s grid f) t = ∑ k ∈ s with grid k ≤ t, f k := by
  have : IsProbabilityMeasure (deepHitMeasure s grid f) :=
    isProbabilityMeasure_deepHitMeasure s grid f hf0 hf1
  rw [cdf_eq_real, Measure.real, deepHitMeasure_def, measure_finset_sum_apply]
  have hterm : ∀ k ∈ s, (ENNReal.ofReal (f k) • Measure.dirac (grid k)) (Iic t) =
      ENNReal.ofReal (if grid k ≤ t then f k else 0) := by
    intro k _
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_apply]
    by_cases hkt : grid k ≤ t
    · simp [Set.mem_Iic, hkt]
    · simp [Set.mem_Iic, hkt]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun k hk ↦ by
    split_ifs <;> [exact hf0 k hk; exact le_rfl],
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k hk ↦ by
      split_ifs <;> [exact hf0 k hk; exact le_rfl]),
    Finset.sum_filter]

/-- Survival function $S_{\mathrm{DeepHit}}(t) = \sum_{t < t_k} f_k$ of `deepHitMeasure`. -/
theorem survivalFun_deepHitMeasure_eq {ι : Type*} (s : Finset ι) (grid f : ι → ℝ)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hf1 : ∑ k ∈ s, f k = 1) (t : ℝ) :
    survivalFun (deepHitMeasure s grid f) t = ∑ k ∈ s with t < grid k, f k := by
  rw [survivalFun_def, cdf_deepHitMeasure_eq s grid f hf0 hf1 t]
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun k ↦ grid k ≤ t) f
  have hnot : (s.filter fun k ↦ ¬grid k ≤ t) = s.filter fun k ↦ t < grid k := by
    ext k; simp [not_le]
  rw [hnot, hf1] at hsplit
  linarith

/-- Inverse-CDF Galois characterization of the DeepHit quantile $\theta_q^{\mathrm{DeepHit}} =
F_{\mathrm{DeepHit}}^{-1}(q)$ for $q \in (0, 1)$. -/
theorem quantile_deepHitMeasure_le_iff {ι : Type*} (s : Finset ι) (grid f : ι → ℝ)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hf1 : ∑ k ∈ s, f k = 1) {q : ℝ} (hq : q ∈ Ioo 0 1) (t : ℝ) :
    (deepHitMeasure s grid f).quantile q ≤ t ↔ q ≤ ∑ k ∈ s with grid k ≤ t, f k := by
  rw [Measure.quantile_le_iff _ hq.1 hq.2, cdf_deepHitMeasure_eq s grid f hf0 hf1 t]

/-- On a strictly increasing discrete grid `grid : Fin K → ℝ`, the $q$-th DeepHit quantile equals
`grid k` whenever the cumulative mass strictly before `k` is below $q$ and the cumulative mass
through `k` is at least $q$. -/
theorem quantile_deepHitMeasure_eq_of_strictMono {K : ℕ} {grid f : Fin K → ℝ}
    (hgrid : StrictMono grid) (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∑ k, f k = 1) {k : Fin K} {q : ℝ}
    (hq : q ∈ Ioo 0 1) (hlt : ∑ j ∈ Finset.univ with j < k, f j < q)
    (hle : q ≤ ∑ j ∈ Finset.univ with j ≤ k, f j) :
    (deepHitMeasure Finset.univ grid f).quantile q = grid k := by
  have hle_q : (deepHitMeasure Finset.univ grid f).quantile q ≤ grid k := by
    rw [quantile_deepHitMeasure_le_iff Finset.univ grid f (fun j _ ↦ hf0 j) hf1 hq (grid k)]
    have hfilt : (Finset.univ.filter fun j : Fin K ↦ grid j ≤ grid k) =
        Finset.univ.filter fun j : Fin K ↦ j ≤ k := by
      ext j; simp [hgrid.le_iff_le]
    rwa [hfilt]
  refine le_antisymm hle_q (le_of_not_gt fun hgt ↦ ?_)
  set t := (deepHitMeasure Finset.univ grid f).quantile q
  have hqt : q ≤ ∑ j ∈ Finset.univ with grid j ≤ t, f j :=
    (quantile_deepHitMeasure_le_iff Finset.univ grid f (fun j _ ↦ hf0 j) hf1 hq t).mp le_rfl
  have hsub : (Finset.univ.filter fun j : Fin K ↦ grid j ≤ t) ⊆
      Finset.univ.filter fun j : Fin K ↦ j < k := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hgrid.lt_iff_lt.mp (lt_of_le_of_lt hj hgt)
  have hsum_le : ∑ j ∈ Finset.univ with grid j ≤ t, f j ≤
      ∑ j ∈ Finset.univ with j < k, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf0 j
  linarith

/-- Concrete 3-bin DeepHit instantiation on `Fin 3` verifying probability-measure normalization,
step-CDF evaluation, and exact inverse-CDF quantile recovery at $q = 1/2$. -/
theorem deepHit_example :
    let grid : Fin 3 → ℝ := ![1, 2, 4]
    let f : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    IsProbabilityMeasure (deepHitMeasure Finset.univ grid f) ∧
      cdf (deepHitMeasure Finset.univ grid f) 2 = 3 / 4 ∧
      (deepHitMeasure Finset.univ grid f).quantile (1 / 2) = 2 := by
  intro grid f
  have hgrid : StrictMono grid := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [grid] at hij ⊢; norm_num
  have hf0 : ∀ k, 0 ≤ f k := by
    intro k; fin_cases k <;> simp [f]
  have hf1 : ∑ k, f k = 1 := by
    rw [Fin.sum_univ_three]; simp [f]; norm_num
  refine ⟨isProbabilityMeasure_deepHitMeasure Finset.univ grid f (fun k _ ↦ hf0 k) hf1, ?_, ?_⟩
  · rw [cdf_deepHitMeasure_eq Finset.univ grid f (fun k _ ↦ hf0 k) hf1 2]
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ grid k ≤ 2) = {0, 1} := by
      ext k; fin_cases k <;> simp [grid]; norm_num
    rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [f]; norm_num
  · have hlt : ∑ j ∈ Finset.univ with j < (1 : Fin 3), f j < 1 / 2 := by
      have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j < 1) = {0} := by
        ext j; fin_cases j <;> decide
      rw [hfilt, Finset.sum_singleton]; simp [f]; norm_num
    have hle : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.univ with j ≤ (1 : Fin 3), f j := by
      have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 1) = {0, 1} := by
        ext j; fin_cases j <;> decide
      rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; simp [f]
    exact quantile_deepHitMeasure_eq_of_strictMono hgrid hf0 hf1 (k := 1) (by norm_num) hlt hle

end Papers.arxiv_2505_03712
