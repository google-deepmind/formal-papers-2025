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

public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Probability.Cdf.Density

/-!
# Asymmetric Laplace Survival Distributions and Hazard Calculus

This module formalizes the foundational survival-analysis relationships (Section 2) and the
Kotz–Kozubowski–Podgórski Asymmetric Laplace Distribution $\mathcal{AL}(\theta, \sigma, \kappa)$
(Section 3.1) of Deming Sheng and Ricardo Henao, *Learning Survival Distributions with the
Asymmetric Laplace Distribution* (`arXiv:2505.03712v2`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` probability and survival-analysis carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_03712.observedTime`, `Papers.arxiv_2505_03712.eventIndicator`:
  right-censored observed time $y = \min(o, c)$ and event indicator $e = \mathbb{I}[o < c]$.
* `Papers.arxiv_2505_03712.tendsto_cond_Ico_div_eq_hazardRate`,
  `Papers.arxiv_2505_03712.hasDerivAt_neg_log_survivalFun`,
  `Papers.arxiv_2505_03712.survivalFun_eq_exp_neg_integral_hazardRate`,
  `Papers.arxiv_2505_03712.hasDerivAt_survivalFun_neg`,
  `Papers.arxiv_2505_03712.density_eq_hazardRate_mul_survivalFun`:
  instantaneous conditional-probability limit and differential/integral identities linking
  $S(t)$, $F(t)$, $\lambda(t)$, and $f(t)$ on `MeasureTheory.Measure ℝ`.
* `Papers.arxiv_2505_03712.aldLeftRate`, `Papers.arxiv_2505_03712.aldRightRate`,
  `Papers.arxiv_2505_03712.aldMeasure`, `Papers.arxiv_2505_03712.aldPdf`:
  canonical probability measure and Lebesgue density of $\mathcal{AL}(\theta, \sigma, \kappa)$
  built on `TauCeti.Probability.asymmetricLaplaceMeasure` and
  `TauCeti.Probability.asymmetricLaplacePDFReal`.
* `Papers.arxiv_2505_03712.aldPdf_eq`, `Papers.arxiv_2505_03712.cdf_aldMeasure_eq`,
  `Papers.arxiv_2505_03712.survivalFun_aldMeasure_eq`,
  `Papers.arxiv_2505_03712.hazardRate_aldMeasure_eq`:
  exact piecewise PDF, CDF, survival function, and hazard rate of
  $\mathcal{AL}(\theta, \sigma, \kappa)$.

## Source correspondence

* Section 2 (`example_paper.tex:173-202`): right-censored survival data and survival-hazard-PDF
  relationships.
* Section 3.1, Definition (`\label{cor: 1}`, `example_paper.tex:216-231`)
  and Equation (2) (`\label{eq:ald_F}`, `example_paper.tex:233-245`): PDF and CDF of
  $\mathcal{AL}(\theta, \sigma, \kappa)$.
* Section 3.3 and Section 5 (`example_paper.tex:292, 625-626`): pre-zero cumulative probability
  $F_{\mathrm{ALD}}(0; \theta, \sigma, \kappa)$ and its exponential decay as
  $\theta / (\sigma \kappa) \to +\infty$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_03712

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

/-! ### Section 2: Right-censored survival observations and hazard-survival-density calculus -/

/-- Right-censored observed time $y = \min(o, c)$ from latent event time `o` and censoring
time `c`. -/
def observedTime (o c : ℝ) : ℝ := min o c

theorem observedTime_def : observedTime = fun o c ↦ min o c := by rfl

@[simp]
theorem observedTime_apply (o c : ℝ) : observedTime o c = min o c := by rfl

/-- Right-censoring event indicator, equal to `true` ($e = 1$) when the event occurs strictly
before censoring ($o < c$) and `false` ($e = 0$) otherwise. -/
noncomputable def eventIndicator (o c : ℝ) : Bool := decide (o < c)

theorem eventIndicator_def : eventIndicator = fun o c ↦ decide (o < c) := by rfl

@[simp]
theorem eventIndicator_eq_true_iff (o c : ℝ) : eventIndicator o c = true ↔ o < c := by
  change decide (o < c) = true ↔ o < c
  exact decide_eq_true_iff

@[simp]
theorem eventIndicator_eq_false_iff (o c : ℝ) : eventIndicator o c = false ↔ c ≤ o := by
  change decide (o < c) = false ↔ c ≤ o
  rw [decide_eq_false_iff_not, not_lt]

/-- When an observation is uncensored ($e = 1$, i.e., $o < c$), the observed time equals the
true event time $o$. -/
theorem observedTime_eq_left_of_eventIndicator {o c : ℝ} (he : eventIndicator o c = true) :
    observedTime o c = o := by
  rw [observedTime_apply]
  exact min_eq_left ((eventIndicator_eq_true_iff o c).mp he).le

/-- When an observation is right-censored ($e = 0$, i.e., $c \le o$), the observed time equals
the censoring time $c$. -/
theorem observedTime_eq_right_of_eventIndicator_false {o c : ℝ}
    (he : eventIndicator o c = false) : observedTime o c = c := by
  rw [observedTime_apply]
  exact min_eq_right ((eventIndicator_eq_false_iff o c).mp he)

/-- For an atomless probability measure $\mu$ on $\mathbb{R}$, the survival function satisfies
$S(t) = \mu([t, \infty))$. -/
theorem survivalFun_eq_measureReal_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (t : ℝ) :
    survivalFun μ t = μ.real (Ici t) := by
  rw [survivalFun_eq_measureReal_Ioi μ t]
  exact measureReal_congr Ioi_ae_eq_Ici

/-- Instantaneous conditional-probability limit characterization of the hazard rate:
for an atomless probability measure $\mu$ on $\mathbb{R}$ with $S(t) > 0$ and derivative $d$ of
its CDF at $t$,
$\lim_{\Delta t \to 0^+} \frac{\mu([t, t + \Delta t) \mid [t, \infty))}{\Delta t} = \lambda(t)
= \frac{d}{S(t)}$. -/
theorem tendsto_cond_Ico_div_eq_hazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t d : ℝ} (hS : 0 < survivalFun μ t)
    (hd : HasDerivAt (cdf μ) d t) :
    Tendsto (fun Δ ↦ (cond μ (Ici t)).real (Ico t (t + Δ)) / Δ)
      (𝓝[>] 0) (𝓝 (hazardRate μ t)) := by
  have hIci_eq : μ.real (Ici t) = survivalFun μ t := (survivalFun_eq_measureReal_Ici μ t).symm
  have hslope : Tendsto (fun Δ ↦ (cdf μ (t + Δ) - cdf μ t) / Δ) (𝓝[>] 0) (𝓝 d) := by
    refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun Δ ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hlim : Tendsto (fun Δ ↦ ((cdf μ (t + Δ) - cdf μ t) / Δ) / survivalFun μ t)
      (𝓝[>] 0) (𝓝 (d / survivalFun μ t)) := hslope.div_const (survivalFun μ t)
  rw [hazardRate_eq_div_of_hasDerivAt hd hS]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔ_pos : 0 < Δ := mem_Ioi.mp hΔ
  have hcond : (cond μ (Ici t)).real (Ico t (t + Δ)) =
      μ.real (Ico t (t + Δ)) / survivalFun μ t := by
    rw [measureReal_def, cond_apply measurableSet_Ici,
      Set.inter_eq_right.mpr Ico_subset_Ici_self, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hIci_eq, div_eq_inv_mul]
  have hIco : μ.real (Ico t (t + Δ)) = cdf μ (t + Δ) - cdf μ t := by
    have hae : (Ico t (t + Δ) : Set ℝ) =ᵐ[μ] Ioc t (t + Δ) := Ico_ae_eq_Ioc
    rw [measureReal_congr hae, cdf_eq_real μ (t + Δ), cdf_eq_real μ t]
    have hunion : Iic (t + Δ) = Iic t ∪ Ioc t (t + Δ) :=
      (Iic_union_Ioc_eq_Iic (by linarith)).symm
    have hdisj : Disjoint (Iic t) (Ioc t (t + Δ)) := Iic_disjoint_Ioc le_rfl
    rw [hunion, measureReal_union hdisj measurableSet_Ioc]
    ring
  rw [hcond, hIco, div_right_comm]

/-- Differential relation $-\frac{d}{dt} \log S(t) = \lambda(t) = \frac{d}{S(t)}$ at any point
where $S(t) > 0$ and the CDF has derivative $d$. -/
theorem hasDerivAt_neg_log_survivalFun {μ : Measure ℝ} {t d : ℝ}
    (hd : HasDerivAt (cdf μ) d t) (hS : 0 < survivalFun μ t) :
    HasDerivAt (fun s ↦ -Real.log (survivalFun μ s)) (hazardRate μ t) t := by
  rw [hazardRate_eq_div_of_hasDerivAt hd hS]
  exact (hasDerivAt_cumHazardFun hd hS).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (cumHazardFun_def μ s).symm)

/-- Integral recovery of the survival function $S(t) = \exp\left(-\int_0^t \lambda(u)\,du\right)$
when $S(0) = 1$, $F$ is absolutely continuous on $[0, t]$, and $S > 0$ on $[0, t]$. -/
theorem survivalFun_eq_exp_neg_integral_hazardRate {μ : Measure ℝ} {t : ℝ}
    (h0 : survivalFun μ 0 = 1) (hac : AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ u ∈ uIcc 0 t, 0 < survivalFun μ u) :
    survivalFun μ t = Real.exp (-∫ u in (0 : ℝ)..t, hazardRate μ u) := by
  have ht : 0 < survivalFun μ t := hS t right_mem_uIcc
  rw [survivalFun_eq_exp_neg_cumHazardFun ht, cumHazardFun_eq_integral_hazardRate h0 hac hS]

/-- Derivative relation $-\frac{d}{dt} S(t) = f(t)$ for a probability measure $\mu$ with density
$f$ continuous at $t$. -/
theorem hasDerivAt_survivalFun_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {t : ℝ}
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (hft : ContinuousAt f t) :
    HasDerivAt (survivalFun μ) (-f t) t := by
  have hcdf : HasDerivAt (cdf μ) (f t) t := hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn hft
  have hsub : HasDerivAt (fun u ↦ (1 : ℝ) - cdf μ u) (0 - f t) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hcdf
  rw [zero_sub] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall (survivalFun_def μ))

/-- Factorization $f(t) = \lambda(t) S(t)$ for a probability measure $\mu$ with density $f$
continuous at $t$ and positive survival probability $S(t) > 0$. -/
theorem density_eq_hazardRate_mul_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {t : ℝ} (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (hft : ContinuousAt f t)
    (hS : 0 < survivalFun μ t) :
    f t = hazardRate μ t * survivalFun μ t := by
  have hcdf : HasDerivAt (cdf μ) (f t) t := hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn hft
  rw [hazardRate_eq_div_of_hasDerivAt hcdf hS, div_mul_cancel₀ _ hS.ne']

/-! ### Section 3.1: Asymmetric Laplace Distribution $\mathcal{AL}(\theta, \sigma, \kappa)$ -/

/-- Left exponential rate $\frac{\sqrt{2}}{\sigma \kappa}$ of the Kotz–Kozubowski–Podgórski
Asymmetric Laplace Distribution $\mathcal{AL}(\theta, \sigma, \kappa)$. -/
noncomputable def aldLeftRate (σ κ : ℝ) : ℝ := √2 / (σ * κ)

theorem aldLeftRate_def (σ κ : ℝ) : aldLeftRate σ κ = √2 / (σ * κ) := by rfl

@[simp]
theorem aldLeftRate_apply (σ κ : ℝ) : aldLeftRate σ κ = √2 / (σ * κ) := by rfl

theorem aldLeftRate_pos {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) : 0 < aldLeftRate σ κ := by
  rw [aldLeftRate_apply]
  positivity

/-- Right exponential rate $\frac{\sqrt{2} \kappa}{\sigma}$ of the Kotz–Kozubowski–Podgórski
Asymmetric Laplace Distribution $\mathcal{AL}(\theta, \sigma, \kappa)$. -/
noncomputable def aldRightRate (σ κ : ℝ) : ℝ := √2 * κ / σ

theorem aldRightRate_def (σ κ : ℝ) : aldRightRate σ κ = √2 * κ / σ := by rfl

@[simp]
theorem aldRightRate_apply (σ κ : ℝ) : aldRightRate σ κ = √2 * κ / σ := by rfl

theorem aldRightRate_pos {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) : 0 < aldRightRate σ κ := by
  rw [aldRightRate_apply]
  positivity

private lemma aldRates_prefactor {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    aldLeftRate σ κ * aldRightRate σ κ / (aldLeftRate σ κ + aldRightRate σ κ) =
      √2 / σ * (κ / (1 + κ ^ 2)) := by
  rw [aldLeftRate_apply, aldRightRate_apply]
  field_simp

private lemma aldRight_div_sum {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    aldRightRate σ κ / (aldLeftRate σ κ + aldRightRate σ κ) = κ ^ 2 / (1 + κ ^ 2) := by
  rw [aldLeftRate_apply, aldRightRate_apply]
  field_simp

private lemma aldLeft_div_sum {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    aldLeftRate σ κ / (aldLeftRate σ κ + aldRightRate σ κ) = 1 / (1 + κ ^ 2) := by
  rw [aldLeftRate_apply, aldRightRate_apply]
  field_simp

/-- Canonical Borel probability measure on $\mathbb{R}$ for the Asymmetric Laplace Distribution
$\mathcal{AL}(\theta, \sigma, \kappa)$ with location $\theta \in \mathbb{R}$, scale $\sigma > 0$,
and asymmetry $\kappa > 0$, realized as `TauCeti.Probability.asymmetricLaplaceMeasure`. -/
noncomputable def aldMeasure (θ σ κ : ℝ) : Measure ℝ :=
  asymmetricLaplaceMeasure θ (aldLeftRate σ κ) (aldRightRate σ κ)

theorem aldMeasure_def (θ σ κ : ℝ) :
    aldMeasure θ σ κ = asymmetricLaplaceMeasure θ (aldLeftRate σ κ) (aldRightRate σ κ) := by rfl

/-- Real-valued probability density function $f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ of
$\mathcal{AL}(\theta, \sigma, \kappa)$, realized via
`TauCeti.Probability.asymmetricLaplacePDFReal`. -/
noncomputable def aldPdf (θ σ κ y : ℝ) : ℝ :=
  asymmetricLaplacePDFReal θ (aldLeftRate σ κ) (aldRightRate σ κ) y

theorem aldPdf_def (θ σ κ y : ℝ) :
    aldPdf θ σ κ y = asymmetricLaplacePDFReal θ (aldLeftRate σ κ) (aldRightRate σ κ) y := by rfl

/-- For $\sigma > 0$ and $\kappa > 0$, `aldMeasure θ σ κ` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    IsProbabilityMeasure (aldMeasure θ σ κ) := by
  rw [aldMeasure_def]
  exact isProbabilityMeasure_asymmetricLaplaceMeasure
    (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ) θ

/-- `aldMeasure θ σ κ` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassAldMeasure (θ σ κ : ℝ) :
    NullSingletonClass (aldMeasure θ σ κ) := by
  rw [aldMeasure_def]
  infer_instance

/-- `aldMeasure θ σ κ` has Lebesgue density `aldPdf θ σ κ`. -/
theorem aldMeasure_eq_withDensity (θ σ κ : ℝ) :
    aldMeasure θ σ κ = volume.withDensity fun y ↦ ENNReal.ofReal (aldPdf θ σ κ y) := by
  rw [aldMeasure_def, asymmetricLaplaceMeasure_eq_withDensity]
  congr 1
  ext y
  rw [aldPdf_def, asymmetricLaplacePDF_eq_ofReal]

/-- Closed-form piecewise formula for the Asymmetric Laplace PDF $f_{\mathrm{ALD}}(y; \theta,
\sigma, \kappa)$ for $\sigma > 0$ and $\kappa > 0$. -/
theorem aldPdf_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    aldPdf θ σ κ y =
      √2 / σ * (κ / (1 + κ ^ 2)) *
        if θ ≤ y then Real.exp (√2 * κ / σ * (θ - y))
        else Real.exp (√2 / (σ * κ) * (y - θ)) := by
  have hl := aldLeftRate_pos hσ hκ
  have hr := aldRightRate_pos hσ hκ
  rw [aldPdf_def]
  rcases lt_trichotomy y θ with hy | rfl | hy
  · have hnot : ¬ θ ≤ y := not_le.mpr hy
    rw [asymmetricLaplacePDFReal_of_le hl hr hy.le, aldRates_prefactor hσ hκ, ite_eq_right hnot,
      aldLeftRate_apply]
  · rw [asymmetricLaplacePDFReal_of_le hl hr le_rfl, aldRates_prefactor hσ hκ, ite_eq_left le_rfl]
    simp
  · rw [asymmetricLaplacePDFReal_of_lt hl hr hy, aldRates_prefactor hσ hκ, ite_eq_left hy.le,
      aldRightRate_apply]
    congr 2
    ring

/-- Upper-branch formula for $f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ when $y \ge \theta$. -/
theorem aldPdf_of_ge {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : θ ≤ y) :
    aldPdf θ σ κ y = √2 / σ * (κ / (1 + κ ^ 2)) * Real.exp (√2 * κ / σ * (θ - y)) := by
  rw [aldPdf_eq θ hσ hκ y, ite_eq_left hy]

/-- Lower-branch formula for $f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ when $y < \theta$. -/
theorem aldPdf_of_lt {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : y < θ) :
    aldPdf θ σ κ y = √2 / σ * (κ / (1 + κ ^ 2)) * Real.exp (√2 / (σ * κ) * (y - θ)) := by
  rw [aldPdf_eq θ hσ hκ y, ite_eq_right (not_le.mpr hy)]

/-- Value of the Asymmetric Laplace PDF at its location parameter $y = \theta$. -/
@[simp]
theorem aldPdf_self (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    aldPdf θ σ κ θ = √2 / σ * (κ / (1 + κ ^ 2)) := by
  rw [aldPdf_of_ge hσ hκ le_rfl]
  simp

/-- Nonnegativity of `aldPdf θ σ κ y` for all real arguments. -/
theorem aldPdf_nonneg (θ σ κ y : ℝ) : 0 ≤ aldPdf θ σ κ y := by
  rw [aldPdf_def]
  exact asymmetricLaplacePDFReal_nonneg θ (aldLeftRate σ κ) (aldRightRate σ κ) y

/-- Strict positivity of `aldPdf θ σ κ y` when $\sigma > 0$ and $\kappa > 0$. -/
theorem aldPdf_pos (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    0 < aldPdf θ σ κ y := by
  rw [aldPdf_def]
  exact asymmetricLaplacePDFReal_pos (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ) θ y

/-- Measurability of `aldPdf θ σ κ`. -/
theorem measurable_aldPdf (θ σ κ : ℝ) : Measurable (aldPdf θ σ κ) := by
  rw [funext (aldPdf_def θ σ κ)]
  exact measurable_asymmetricLaplacePDFReal θ (aldLeftRate σ κ) (aldRightRate σ κ)

/-- Continuity of $y \mapsto f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ on all of $\mathbb{R}$
for $\sigma > 0$ and $\kappa > 0$. -/
theorem continuous_aldPdf (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Continuous (aldPdf θ σ κ) := by
  have heq : aldPdf θ σ κ = fun y ↦ √2 / σ * (κ / (1 + κ ^ 2)) *
      if y ≤ θ then Real.exp (√2 / (σ * κ) * (y - θ))
      else Real.exp (√2 * κ / σ * (θ - y)) := by
    ext y
    rw [aldPdf_eq θ hσ hκ y]
    rcases lt_trichotomy y θ with hy | rfl | hy
    · rw [ite_eq_right (not_le.mpr hy), ite_eq_left hy.le]
    · simp
    · rw [ite_eq_left hy.le, ite_eq_right (not_le.mpr hy)]
  rw [heq]
  refine continuous_const.mul (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  · intro y hy
    subst hy
    simp

/-- Lebesgue integrability of `aldPdf θ σ κ` on $\mathbb{R}$. -/
theorem integrable_aldPdf (θ σ κ : ℝ) : Integrable (aldPdf θ σ κ) := by
  rw [funext (aldPdf_def θ σ κ)]
  exact integrable_asymmetricLaplacePDFReal θ (aldLeftRate σ κ) (aldRightRate σ κ)

/-- Unit total mass $\int_{\mathbb{R}} f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)\,dy = 1$ for
$\sigma > 0$ and $\kappa > 0$. -/
theorem integral_aldPdf_eq_one (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∫ y, aldPdf θ σ κ y = 1 := by
  simp_rw [aldPdf_def]
  exact integral_asymmetricLaplacePDFReal (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ) θ

/-- Integration against `aldMeasure θ σ κ` rewrites to Lebesgue integration against `aldPdf`. -/
theorem integral_aldMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ σ κ : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂aldMeasure θ σ κ = ∫ y, aldPdf θ σ κ y • g y := by
  rw [aldMeasure_def, integral_asymmetricLaplaceMeasure_eq]
  simp_rw [aldPdf_def]

/-- Closed-form piecewise formula for the Asymmetric Laplace CDF
$F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ for $\sigma > 0$ and $\kappa > 0$. -/
theorem cdf_aldMeasure_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    cdf (aldMeasure θ σ κ) y =
      if θ ≤ y then 1 - 1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y))
      else κ ^ 2 / (1 + κ ^ 2) * Real.exp (√2 / (σ * κ) * (y - θ)) := by
  have hl := aldLeftRate_pos hσ hκ
  have hr := aldRightRate_pos hσ hκ
  rw [aldMeasure_def, cdf_asymmetricLaplaceMeasure_eq hl hr θ y]
  rcases lt_trichotomy y θ with hy | rfl | hy
  · rw [ite_eq_left hy.le, ite_eq_right (not_le.mpr hy), aldRight_div_sum hσ hκ, aldLeftRate_apply]
  · rw [ite_eq_left le_rfl, ite_eq_left le_rfl, aldRight_div_sum hσ hκ]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have h1 : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · rw [ite_eq_right (not_le.mpr hy), ite_eq_left hy.le, aldLeft_div_sum hσ hκ, aldRightRate_apply]
    congr 3
    ring

/-- Upper-branch formula for $F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ when $y \ge \theta$. -/
theorem cdf_aldMeasure_of_ge {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : θ ≤ y) :
    cdf (aldMeasure θ σ κ) y = 1 - 1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y)) := by
  rw [cdf_aldMeasure_eq θ hσ hκ y, ite_eq_left hy]

/-- Lower-branch formula for $F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ when $y < \theta$. -/
theorem cdf_aldMeasure_of_lt {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : y < θ) :
    cdf (aldMeasure θ σ κ) y = κ ^ 2 / (1 + κ ^ 2) * Real.exp (√2 / (σ * κ) * (y - θ)) := by
  rw [cdf_aldMeasure_eq θ hσ hκ y, ite_eq_right (not_le.mpr hy)]

/-- At the location parameter $y = \theta$, $F_{\mathrm{ALD}}(\theta; \theta, \sigma, \kappa)
= \frac{\kappa^2}{1 + \kappa^2}$. -/
@[simp]
theorem cdf_aldMeasure_self (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    cdf (aldMeasure θ σ κ) θ = κ ^ 2 / (1 + κ ^ 2) := by
  rw [cdf_aldMeasure_of_ge hσ hκ le_rfl]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have h1 : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Strict positivity $0 < F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ for all $y \in \mathbb{R}$
when $\sigma > 0$ and $\kappa > 0$. -/
theorem cdf_aldMeasure_pos (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    0 < cdf (aldMeasure θ σ κ) y := by
  by_cases hy : θ ≤ y
  · rw [cdf_aldMeasure_of_ge hσ hκ hy]
    have hexp : Real.exp (√2 * κ / σ * (θ - y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hy)
    have hfrac : 1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y)) < 1 := by
      calc 1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y))
          ≤ 1 / (1 + κ ^ 2) * 1 := by gcongr
        _ < 1 := by rw [mul_one, div_lt_one (by positivity)]; linarith [sq_pos_of_pos hκ]
    linarith
  · rw [cdf_aldMeasure_of_lt hσ hκ (not_le.mp hy)]
    positivity

/-- Strict upper bound $F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) < 1$ for all $y \in \mathbb{R}$
when $\sigma > 0$ and $\kappa > 0$. -/
theorem cdf_aldMeasure_lt_one (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    cdf (aldMeasure θ σ κ) y < 1 := by
  by_cases hy : θ ≤ y
  · rw [cdf_aldMeasure_of_ge hσ hκ hy]
    have hpos : 0 < 1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y)) := by positivity
    linarith
  · have hlt : y < θ := not_le.mp hy
    rw [cdf_aldMeasure_of_lt hσ hκ hlt]
    have hexp : Real.exp (√2 / (σ * κ) * (y - θ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
    have hfrac : κ ^ 2 / (1 + κ ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith [Real.exp_pos (√2 / (σ * κ) * (y - θ)), sq_pos_of_pos hκ]

/-- Continuity of the Asymmetric Laplace CDF on $\mathbb{R}$ for $\sigma > 0$ and $\kappa > 0$. -/
theorem continuous_cdf_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Continuous (cdf (aldMeasure θ σ κ)) := by
  rw [aldMeasure_def]
  exact continuous_cdf_asymmetricLaplaceMeasure (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ)

/-- Strict monotonicity of the Asymmetric Laplace CDF on $\mathbb{R}$ for $\sigma > 0$ and
$\kappa > 0$. -/
theorem strictMono_cdf_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    StrictMono (cdf (aldMeasure θ σ κ)) := by
  rw [aldMeasure_def]
  exact strictMono_cdf_asymmetricLaplaceMeasure (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ)

/-- Closed-form piecewise formula for the Asymmetric Laplace survival function
$S_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) = 1 - F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$. -/
theorem survivalFun_aldMeasure_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    survivalFun (aldMeasure θ σ κ) y =
      if θ ≤ y then 1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y))
      else 1 - κ ^ 2 / (1 + κ ^ 2) * Real.exp (√2 / (σ * κ) * (y - θ)) := by
  rw [survivalFun_def, cdf_aldMeasure_eq θ hσ hκ y]
  split_ifs <;> ring

/-- Upper-branch formula for $S_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ when $y \ge \theta$. -/
theorem survivalFun_aldMeasure_of_ge {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : θ ≤ y) :
    survivalFun (aldMeasure θ σ κ) y =
      1 / (1 + κ ^ 2) * Real.exp (√2 * κ / σ * (θ - y)) := by
  rw [survivalFun_aldMeasure_eq θ hσ hκ y, ite_eq_left hy]

/-- Lower-branch formula for $S_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ when $y < \theta$. -/
theorem survivalFun_aldMeasure_of_lt {θ σ κ y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hy : y < θ) :
    survivalFun (aldMeasure θ σ κ) y =
      1 - κ ^ 2 / (1 + κ ^ 2) * Real.exp (√2 / (σ * κ) * (y - θ)) := by
  rw [survivalFun_aldMeasure_eq θ hσ hκ y, ite_eq_right (not_le.mpr hy)]

/-- Strict positivity $0 < S_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ for all $y \in \mathbb{R}$
when $\sigma > 0$ and $\kappa > 0$. -/
theorem survivalFun_aldMeasure_pos (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    0 < survivalFun (aldMeasure θ σ κ) y :=
  survivalFun_pos_iff_cdf_lt_one.mpr (cdf_aldMeasure_lt_one θ hσ hκ y)

/-- Strict upper bound $S_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) < 1$ for all $y \in \mathbb{R}$
when $\sigma > 0$ and $\kappa > 0$. -/
theorem survivalFun_aldMeasure_lt_one (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    survivalFun (aldMeasure θ σ κ) y < 1 := by
  rw [survivalFun_def]
  linarith [cdf_aldMeasure_pos θ hσ hκ y]

/-- Everywhere two-sided differentiability $\frac{d}{dt} F_{\mathrm{ALD}}(t) = f_{\mathrm{ALD}}(t)$
of the Asymmetric Laplace CDF on $\mathbb{R}$. -/
theorem hasDerivAt_cdf_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (cdf (aldMeasure θ σ κ)) (aldPdf θ σ κ t) t := by
  have : IsProbabilityMeasure (aldMeasure θ σ κ) := isProbabilityMeasure_aldMeasure θ hσ hκ
  exact hasDerivAt_cdf_of_eq_withDensity (aldMeasure_eq_withDensity θ σ κ)
    (measurable_aldPdf θ σ κ).aemeasurable (Eventually.of_forall (aldPdf_nonneg θ σ κ))
    (continuous_aldPdf θ hσ hκ).continuousAt

/-- Everywhere two-sided differentiability $-\frac{d}{dt} S_{\mathrm{ALD}}(t) =
f_{\mathrm{ALD}}(t)$ of the Asymmetric Laplace survival function on $\mathbb{R}$. -/
theorem hasDerivAt_survivalFun_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (survivalFun (aldMeasure θ σ κ)) (-aldPdf θ σ κ t) t := by
  have : IsProbabilityMeasure (aldMeasure θ σ κ) := isProbabilityMeasure_aldMeasure θ hσ hκ
  exact hasDerivAt_survivalFun_neg (aldMeasure_eq_withDensity θ σ κ)
    (measurable_aldPdf θ σ κ).aemeasurable (Eventually.of_forall (aldPdf_nonneg θ σ κ))
    (continuous_aldPdf θ hσ hκ).continuousAt

/-- Everywhere hazard-rate identity $\lambda_{\mathrm{ALD}}(t) =
\frac{f_{\mathrm{ALD}}(t)}{S_{\mathrm{ALD}}(t)}$ for $\mathcal{AL}(\theta, \sigma, \kappa)$. -/
theorem hazardRate_aldMeasure_eq (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (t : ℝ) :
    hazardRate (aldMeasure θ σ κ) t = aldPdf θ σ κ t / survivalFun (aldMeasure θ σ κ) t :=
  hazardRate_eq_div_of_hasDerivAt (hasDerivAt_cdf_aldMeasure θ hσ hκ t)
    (survivalFun_aldMeasure_pos θ hσ hκ t)

/-- On the upper tail $t \ge \theta$, the Asymmetric Laplace hazard rate is constant and equal to
$\frac{\sqrt{2}\kappa}{\sigma}$. -/
theorem hazardRate_aldMeasure_of_ge {θ σ κ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (ht : θ ≤ t) :
    hazardRate (aldMeasure θ σ κ) t = √2 * κ / σ := by
  rw [hazardRate_aldMeasure_eq θ hσ hκ t, aldPdf_of_ge hσ hκ ht,
    survivalFun_aldMeasure_of_ge hσ hκ ht]
  have hexp : Real.exp (√2 * κ / σ * (θ - t)) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
  field_simp

/-- Pre-zero cumulative probability $F_{\mathrm{ALD}}(0; \theta, \sigma, \kappa) =
\frac{\kappa^2}{1 + \kappa^2} \exp\left(-\frac{\sqrt{2}\theta}{\sigma\kappa}\right)$ when the
location parameter is positive ($\theta > 0$). -/
theorem cdf_aldMeasure_zero_of_pos {θ σ κ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) (hκ : 0 < κ) :
    cdf (aldMeasure θ σ κ) 0 =
      κ ^ 2 / (1 + κ ^ 2) * Real.exp (-(√2 * θ / (σ * κ))) := by
  rw [cdf_aldMeasure_of_lt hσ hκ hθ]
  congr 2
  ring

/-- For fixed $\sigma > 0$ and $\kappa > 0$, the pre-zero event probability
$F_{\mathrm{ALD}}(0; \theta, \sigma, \kappa)$ converges to $0$ as $\theta \to +\infty$. -/
theorem tendsto_cdf_aldMeasure_zero_atTop {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Tendsto (fun θ ↦ cdf (aldMeasure θ σ κ) 0) atTop (𝓝 0) := by
  have hexp : Tendsto (fun θ : ℝ ↦ κ ^ 2 / (1 + κ ^ 2) * Real.exp (-(√2 / (σ * κ) * θ)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by positivity : 0 < √2 / (σ * κ)) tendsto_id))).const_mul
        (κ ^ 2 / (1 + κ ^ 2))
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with θ hθ
  rw [cdf_aldMeasure_zero_of_pos hθ hσ hκ]
  congr 2
  ring

end Papers.arxiv_2505_03712
