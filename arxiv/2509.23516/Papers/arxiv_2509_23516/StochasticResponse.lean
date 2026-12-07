module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_23516.Defs
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Stochastic Shot-Noise Drive, Resolvent Sensitivity, and Avalanche Tail MLE

Formalizes the stochastic arrival model, Campbell moments, Lorentzian power spectral density,
linearised resolvent transfer function and output variance integral, and truncated continuous
Pareto maximum-likelihood estimator of the Network-Optimised Spiking (NOS) architecture under
standard Lean axioms.

## Main declarations

- `integrable_expShotKernel`, `integral_expShotKernel`, `integral_normExpShotKernel`,
  `integral_sq_expShotKernel`, `integral_expShotKernel_mul_shift`.
- `markedShotKernel`, `compoundShotNoise`, `integral_compoundShotNoise`,
  `variance_compoundShotNoise`, `covariance_compoundShotNoise`,
  `exists_compoundShotNoise_pos_moments`.
- `shotPsdCompiled`, `shotPsdRepaired`, `integral_shotPsdCompiled_ne_variance`,
  `counterexample_shotPsdCompiled_parseval`, `wienerKhinchin_shotPsdRepaired`,
  `parseval_shotPsdRepaired`.
- `nosTransferV`, `nosNodeJacobian_resolvent_mulVec`, `nosTransferV_zero`,
  `tendsto_norm_nosTransferV_zero_atTop`, `nosTransferV_zero_re_strictMono_dBar`,
  `nosTransferV_zero_nosDamping_lt_of_lam_lt`, `nosTransferV_zero_nosDamping_lt_of_chi_lt`,
  `nosTransferV_zero_nosDamping_lt_of_kappa_lt`, `nosLinearOutputVar`,
  `integrable_nosLinearOutputVar`, `nosLinearOutputVar_pos`, `nosLinearOutputVar_eq_closedForm`,
  `nosLinearOutputVar_lt_of_dBar_lt`, `nosLinearOutputVar_nosDamping_lt_of_lam_lt`,
  `nosLinearOutputVar_nosDamping_lt_of_chi_lt`, `nosLinearOutputVar_nosDamping_lt_of_kappa_lt`,
  `tendsto_nosLinearOutputVar_atTop`, `tendsto_nosLinearOutputVar_b_atTop`.
- `paretoTailCdf`, `paretoTailCdf_of_lt`, `paretoTailCdf_of_le`, `paretoPDFReal_eq_of_le`,
  `paretoLogLikelihood`, `sum_log_paretoPDFReal_eq_paretoLogLikelihood`, `paretoMle`,
  `paretoLogLikelihood_eq_paretoMle_iff`, `paretoMle_unique_max_of_forall_lt`,
  `paretoMle_unique_max_paretoPDFReal`, `exists_paretoMle_unique_max_witness`.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`): Appendices G (`L1065`), G.1 (`L1146`), and I (`L1250`).

## Formalization notes

See `## Formalization Notes` in `README.md` for Item 4 (Parseval discrepancy and
Wiener--Khinchin repair for Equation (36), `L1089`).
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Topology MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix

/-! ### Causal exponential shot-noise smoothing kernel integrals -/

private theorem measurable_expShotKernel (τs : ℝ) : Measurable (expShotKernel τs) := by
  rw [funext (expShotKernel_eq τs)]
  exact (Real.measurable_exp.comp (measurable_id.neg.div_const τs)).indicator measurableSet_Ici

private theorem sq_expShotKernel_eq (τs t : ℝ) :
    (expShotKernel τs t) ^ 2 = expShotKernel (τs / 2) t := by
  by_cases ht : 0 ≤ t
  · rw [expShotKernel_of_nonneg τs ht, expShotKernel_of_nonneg (τs / 2) ht, sq, ← Real.exp_add]
    congr 1; ring
  · rw [expShotKernel_of_neg τs (lt_of_not_ge ht), expShotKernel_of_neg _ (lt_of_not_ge ht)]
    norm_num

private theorem expShotKernel_eq_indicator_mul (τs : ℝ) :
    expShotKernel τs = (Set.Ici (0 : ℝ)).indicator (fun s ↦ Real.exp ((-1 / τs) * s)) := by
  ext s; simp only [expShotKernel_eq]; congr 2; ext u; congr 1; ring

/-- Lebesgue integrability of `expShotKernel` for $\tau_s > 0$. -/
theorem integrable_expShotKernel {τs : ℝ} (hτ : 0 < τs) : Integrable (expShotKernel τs) := by
  rw [expShotKernel_eq_indicator_mul, integrable_indicator_iff measurableSet_Ici]
  exact (integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos neg_one_lt_zero hτ) 0).congr_set_ae
    Ioi_ae_eq_Ici.symm

/-- Total area $\int_{\mathbb{R}} \kappa_s(t)\,dt = \tau_s$ for $\tau_s > 0$. -/
theorem integral_expShotKernel {τs : ℝ} (hτ : 0 < τs) : ∫ t : ℝ, expShotKernel τs t = τs := by
  rw [expShotKernel_eq_indicator_mul, integral_indicator measurableSet_Ici,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    integral_exp_mul_Ioi (div_neg_of_neg_of_pos neg_one_lt_zero hτ) 0]
  have hτ0 : τs ≠ 0 := hτ.ne'; simp only [mul_zero, Real.exp_zero]; field_simp

/-- Unit-area normalisation $\int_{\mathbb{R}} \kappa_s^{\mathrm{norm}}(t)\,dt = 1$. -/
theorem integral_normExpShotKernel {τs : ℝ} (hτ : 0 < τs) :
    ∫ t : ℝ, normExpShotKernel τs t = 1 := by
  have hτ0 : τs ≠ 0 := hτ.ne'; simp_rw [normExpShotKernel_eq]
  rw [integral_const_mul, integral_expShotKernel hτ]; field_simp

/-- Square-integrability of `expShotKernel` for $\tau_s > 0$. -/
theorem integrable_sq_expShotKernel {τs : ℝ} (hτ : 0 < τs) :
    Integrable (fun t : ℝ ↦ (expShotKernel τs t) ^ 2) := by
  simp_rw [sq_expShotKernel_eq]; exact integrable_expShotKernel (half_pos hτ)

/-- $L^2$ energy $\int_{\mathbb{R}} \kappa_s(t)^2\,dt = \tau_s / 2$ for $\tau_s > 0$. -/
theorem integral_sq_expShotKernel {τs : ℝ} (hτ : 0 < τs) :
    ∫ t : ℝ, (expShotKernel τs t) ^ 2 = τs / 2 := by
  simp_rw [sq_expShotKernel_eq]; exact integral_expShotKernel (half_pos hτ)

/-- Shift autocorrelation $\int_{\mathbb{R}} \kappa_s(t_1-s)\kappa_s(t_2-s)\,ds =
(\tau_s/2)e^{-|t_2-t_1|/\tau_s}$. -/
theorem integral_expShotKernel_mul_shift {τs : ℝ} (hτ : 0 < τs) (t₁ t₂ : ℝ) :
    ∫ s : ℝ, expShotKernel τs (t₁ - s) * expShotKernel τs (t₂ - s) =
      (τs / 2) * Real.exp (-|t₂ - t₁| / τs) := by
  have hpt : ∀ s : ℝ, expShotKernel τs (t₁ - s) * expShotKernel τs (t₂ - s) =
      Real.exp (-|t₂ - t₁| / τs) * expShotKernel (τs / 2) (min t₁ t₂ - s) := fun s ↦ by
    by_cases hm : 0 ≤ min t₁ t₂ - s
    · have hs : s ≤ min t₁ t₂ := sub_nonneg.mp hm
      rw [expShotKernel_of_nonneg τs (sub_nonneg.mpr (hs.trans (min_le_left t₁ t₂))),
        expShotKernel_of_nonneg τs (sub_nonneg.mpr (hs.trans (min_le_right t₁ t₂))),
        expShotKernel_of_nonneg (τs / 2) hm, ← Real.exp_add, ← Real.exp_add]; congr 1
      rcases le_total t₁ t₂ with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [expShotKernel_of_neg (τs / 2) (lt_of_not_ge hm), mul_zero]
      rcases min_lt_iff.mp (sub_neg.mp (lt_of_not_ge hm)) with h | h
      · rw [expShotKernel_of_neg τs (sub_neg.mpr h), zero_mul]
      · rw [expShotKernel_of_neg τs (sub_neg.mpr h), mul_zero]
  simp_rw [hpt]; rw [integral_const_mul,
    integral_sub_left_eq_self (expShotKernel (τs / 2)) volume (min t₁ t₂),
    integral_expShotKernel (half_pos hτ), mul_comm]

/-! ### Compound Poisson shot noise and stationary Campbell moments -/

local instance instSigmaFiniteOfRealSMul {α : Type*} [MeasurableSpace α] (ν : ℝ)
    (μ : Measure α) [SigmaFinite μ] : SigmaFinite (ENNReal.ofReal ν • μ) := by
  rw [show ENNReal.ofReal ν = ((Real.toNNReal ν : ℝ≥0) : ℝ≥0∞) from rfl, Measure.coe_nnreal_smul]
  infer_instance

/-- Marked shot-noise kernel $h((s, a), t) = a\,\kappa_s(t - s)$. -/
noncomputable def markedShotKernel (τs : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  p.2 * expShotKernel τs (t - p.1)
theorem markedShotKernel_eq (τs : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    markedShotKernel τs p t = p.2 * expShotKernel τs (t - p.1) := by rfl

/-- Compound Poisson shot-noise process defined via `ProbabilityTheory.shotNoise`. -/
noncomputable def compoundShotNoise {Ω : Type*} (M : Ω → Measure (ℝ × ℝ)) (τs : ℝ)
    (ω : Ω) (t : ℝ) : ℝ := shotNoise M (markedShotKernel τs) ω t
theorem compoundShotNoise_eq {Ω : Type*} (M : Ω → Measure (ℝ × ℝ)) (τs : ℝ) (ω : Ω) (t : ℝ) :
    compoundShotNoise M τs ω t = shotNoise M (markedShotKernel τs) ω t := by rfl

private theorem measurable_markedShotKernel_slice (τs t : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ markedShotKernel τs p t :=
  measurable_snd.mul ((measurable_expShotKernel τs).comp (measurable_const.sub measurable_fst))
private theorem markedShotKernel_slice_eq (τs t : ℝ) :
    (fun p : ℝ × ℝ ↦ markedShotKernel τs p t) = fun p ↦ expShotKernel τs (t - p.1) * p.2 := by
  ext p; rw [markedShotKernel_eq]; ring
private theorem sq_markedShotKernel_slice_eq (τs t : ℝ) :
    (fun p : ℝ × ℝ ↦ (markedShotKernel τs p t) ^ 2) =
      fun p ↦ (expShotKernel τs (t - p.1)) ^ 2 * p.2 ^ 2 := by
  ext p; rw [markedShotKernel_eq]; ring
private theorem integrable_markedShotKernel_slice {μA : Measure ℝ} {τs : ℝ} (ν : ℝ)
    (hτ : 0 < τs) (hA : Integrable id μA) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ markedShotKernel τs p t)
      ((ENNReal.ofReal ν • (volume : Measure ℝ)).prod μA) := by
  rw [markedShotKernel_slice_eq]
  exact (((integrable_expShotKernel hτ).comp_sub_left t).smul_measure
    ENNReal.ofReal_ne_top).mul_prod hA
private theorem integrable_sq_markedShotKernel_slice {μA : Measure ℝ} {τs : ℝ} (ν : ℝ)
    (hτ : 0 < τs) (hA2 : Integrable (fun a : ℝ ↦ a ^ 2) μA) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (markedShotKernel τs p t) ^ 2)
      ((ENNReal.ofReal ν • (volume : Measure ℝ)).prod μA) := by
  rw [sq_markedShotKernel_slice_eq]
  exact (((integrable_sq_expShotKernel hτ).comp_sub_left t).smul_measure
    ENNReal.ofReal_ne_top).mul_prod hA2

/-- Stationary Campbell mean $\mathbb{E}[\eta(t)] = \nu\,\mathbb{E}[A]\,\tau_s$. -/
theorem integral_compoundShotNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℝ × ℝ)} {μA : Measure ℝ} [IsProbabilityMeasure μA] {ν τs : ℝ}
    (hν : 0 ≤ ν) (hτ : 0 < τs)
    (hp : IsPoissonRandomMeasure P M ((ENNReal.ofReal ν • (volume : Measure ℝ)).prod μA))
    (hA : Integrable id μA) (t : ℝ) :
    ∫ ω, compoundShotNoise M τs ω t ∂P = ν * (∫ a, a ∂μA) * τs := by
  simp_rw [compoundShotNoise_eq]
  rw [hp.integral_shotNoise (measurable_markedShotKernel_slice τs t)
    (integrable_markedShotKernel_slice ν hτ hA t), markedShotKernel_slice_eq,
    integral_prod_mul (fun s : ℝ ↦ expShotKernel τs (t - s)) (fun a : ℝ ↦ a),
    integral_smul_measure, ENNReal.toReal_ofReal hν, smul_eq_mul,
    integral_sub_left_eq_self (expShotKernel τs) volume t, integral_expShotKernel hτ]; ring

/-- Stationary Campbell variance $\mathrm{Var}[\eta(t)] = \nu\,\mathbb{E}[A^2]\,(\tau_s / 2)$. -/
theorem variance_compoundShotNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℝ × ℝ)} {μA : Measure ℝ} [IsProbabilityMeasure μA] {ν τs : ℝ}
    (hν : 0 ≤ ν) (hτ : 0 < τs)
    (hp : IsPoissonRandomMeasure P M ((ENNReal.ofReal ν • (volume : Measure ℝ)).prod μA))
    (hA : Integrable id μA) (hA2 : Integrable (fun a : ℝ ↦ a ^ 2) μA) (t : ℝ) :
    variance (fun ω ↦ compoundShotNoise M τs ω t) P = ν * (∫ a, a ^ 2 ∂μA) * (τs / 2) := by
  simp_rw [compoundShotNoise_eq]
  rw [hp.variance_shotNoise (measurable_markedShotKernel_slice τs t)
    (integrable_markedShotKernel_slice ν hτ hA t)
    (integrable_sq_markedShotKernel_slice ν hτ hA2 t), sq_markedShotKernel_slice_eq,
    integral_prod_mul (fun s : ℝ ↦ (expShotKernel τs (t - s)) ^ 2) (fun a : ℝ ↦ a ^ 2),
    integral_smul_measure, ENNReal.toReal_ofReal hν, smul_eq_mul,
    integral_sub_left_eq_self (fun u : ℝ ↦ (expShotKernel τs u) ^ 2) volume t,
    integral_sq_expShotKernel hτ]; ring

/-- Stationary two-time autocovariance
$\mathrm{Cov}[\eta(t), \eta(t + \tau)] = \nu\,\mathbb{E}[A^2]\,(\tau_s/2)\,e^{-|\tau|/\tau_s}$. -/
theorem covariance_compoundShotNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℝ × ℝ)} {μA : Measure ℝ} [IsProbabilityMeasure μA] {ν τs : ℝ}
    (hν : 0 ≤ ν) (hτ : 0 < τs)
    (hp : IsPoissonRandomMeasure P M ((ENNReal.ofReal ν • (volume : Measure ℝ)).prod μA))
    (hA : Integrable id μA) (hA2 : Integrable (fun a : ℝ ↦ a ^ 2) μA) (t τ : ℝ) :
    covariance (fun ω ↦ compoundShotNoise M τs ω t) (fun ω ↦ compoundShotNoise M τs ω (t + τ)) P =
      ν * (∫ a, a ^ 2 ∂μA) * (τs / 2) * Real.exp (-|τ| / τs) := by
  simp_rw [compoundShotNoise_eq]
  rw [hp.covariance_shotNoise (measurable_markedShotKernel_slice τs t)
    (measurable_markedShotKernel_slice τs (t + τ)) (integrable_markedShotKernel_slice ν hτ hA t)
    (integrable_markedShotKernel_slice ν hτ hA (t + τ))
    (integrable_sq_markedShotKernel_slice ν hτ hA2 t)
    (integrable_sq_markedShotKernel_slice ν hτ hA2 (t + τ)),
    show (fun p : ℝ × ℝ ↦ markedShotKernel τs p t * markedShotKernel τs p (t + τ)) =
      fun p : ℝ × ℝ ↦ (expShotKernel τs (t - p.1) * expShotKernel τs (t + τ - p.1)) * p.2 ^ 2 by
        ext p; rw [markedShotKernel_eq, markedShotKernel_eq]; ring,
    integral_prod_mul (fun s : ℝ ↦ expShotKernel τs (t - s) * expShotKernel τs (t + τ - s))
      (fun a : ℝ ↦ a ^ 2),
    integral_smul_measure, ENNReal.toReal_ofReal hν, smul_eq_mul,
    integral_expShotKernel_mul_shift hτ t (t + τ), show t + τ - t = τ by ring]; ring

/-- Canonical `poissonLaw` witness with strictly positive shot-noise mean and variance. -/
theorem exists_compoundShotNoise_pos_moments {ν τs A₀ : ℝ}
    (hν : 0 < ν) (hτ : 0 < τs) (hA₀ : 0 < A₀) :
    let Λ : Measure (ℝ × ℝ) :=
      (ENNReal.ofReal ν • (volume : Measure ℝ)).prod (Measure.dirac A₀)
    let P : Measure (Measure (ℝ × ℝ)) := Λ.poissonLaw
    IsPoissonRandomMeasure P id Λ ∧ ∫ ω, compoundShotNoise id τs ω 0 ∂P = ν * A₀ * τs ∧
      0 < ∫ ω, compoundShotNoise id τs ω 0 ∂P ∧
      variance (fun ω ↦ compoundShotNoise id τs ω 0) P = ν * A₀ ^ 2 * (τs / 2) ∧
      0 < variance (fun ω ↦ compoundShotNoise id τs ω 0) P := by
  dsimp only
  set Λ : Measure (ℝ × ℝ) := (ENNReal.ofReal ν • (volume : Measure ℝ)).prod (Measure.dirac A₀)
  have hp : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hmean : ∫ ω, compoundShotNoise id τs ω 0 ∂Λ.poissonLaw = ν * A₀ * τs := by
    rw [integral_compoundShotNoise hν.le hτ hp (integrable_dirac (by simp)) 0, integral_dirac]
  have hvar : variance (fun ω ↦ compoundShotNoise id τs ω 0) Λ.poissonLaw =
      ν * A₀ ^ 2 * (τs / 2) := by
    rw [variance_compoundShotNoise hν.le hτ hp (integrable_dirac (by simp))
      (integrable_dirac (by simp)) 0, integral_dirac]
  exact ⟨hp, hmean, hmean ▸ by positivity, hvar, hvar ▸ by positivity⟩

/-- Single-shot threshold excursion ratio
$\epsilon = A\,\tau_s / (v_{\mathrm{th}} - v_{\mathrm{rest}})$
(`references.tex`, Appendix I). -/
noncomputable def singleShotExcursionRatio (A τs vTh vRest : ℝ) : ℝ :=
  A * τs / (vTh - vRest)

theorem singleShotExcursionRatio_eq (A τs vTh vRest : ℝ) :
    singleShotExcursionRatio A τs vTh vRest = A * τs / (vTh - vRest) := by rfl

/-- Integral calibration identity
$\frac{A\,\tau_s}{v_{\mathrm{th}} - v_{\mathrm{rest}}} =
\frac{1}{v_{\mathrm{th}} - v_{\mathrm{rest}}} \int_{\mathbb{R}} A\,\kappa_s(t)\,dt$ for
$\tau_s > 0$. -/
theorem singleShotExcursionRatio_eq_integral_div (A : ℝ) {τs : ℝ} (hτ : 0 < τs)
    (vTh vRest : ℝ) :
    singleShotExcursionRatio A τs vTh vRest =
      (∫ t : ℝ, A * expShotKernel τs t) / (vTh - vRest) := by
  rw [singleShotExcursionRatio_eq, integral_const_mul, integral_expShotKernel hτ]

/-! ### Lorentzian power spectral density, Parseval discrepancy, and Wiener--Khinchin repair -/

/-- Compiled Lorentzian PSD expression $2\nu m_2 \tau_s / (1 + \omega^2 \tau_s^2)$. -/
noncomputable def shotPsdCompiled (ν m2 τs ω : ℝ) : ℝ := 2 * ν * m2 * τs / (1 + ω ^ 2 * τs ^ 2)
theorem shotPsdCompiled_eq (ν m2 τs ω : ℝ) :
    shotPsdCompiled ν m2 τs ω = 2 * ν * m2 * τs / (1 + ω ^ 2 * τs ^ 2) := by rfl

/-- Repaired Lorentzian PSD $\nu m_2 \tau_s^2 / (1 + \omega^2 \tau_s^2)$. -/
noncomputable def shotPsdRepaired (ν m2 τs ω : ℝ) : ℝ := ν * m2 * τs ^ 2 / (1 + ω ^ 2 * τs ^ 2)
theorem shotPsdRepaired_eq (ν m2 τs ω : ℝ) :
    shotPsdRepaired ν m2 τs ω = ν * m2 * τs ^ 2 / (1 + ω ^ 2 * τs ^ 2) := by rfl
private theorem integrable_inv_one_add_sq_mul_sq {τs : ℝ} (hτ : 0 < τs) :
    Integrable (fun ω : ℝ ↦ (1 + ω ^ 2 * τs ^ 2)⁻¹) :=
  (show (fun ω : ℝ ↦ (1 + (τs * ω) ^ 2)⁻¹) = fun ω ↦ (1 + ω ^ 2 * τs ^ 2)⁻¹ by
    ext ω; congr 1; ring) ▸ integrable_inv_one_add_mul_sq hτ.ne'

private theorem integral_inv_one_add_sq_mul_sq {τs : ℝ} (hτ : 0 < τs) :
    ∫ ω : ℝ, (1 + ω ^ 2 * τs ^ 2)⁻¹ = Real.pi / τs := by
  rw [show (fun ω : ℝ ↦ (1 + ω ^ 2 * τs ^ 2)⁻¹) = fun ω ↦ (1 + (τs * ω) ^ 2)⁻¹ by
    ext ω; congr 1; ring, integral_univ_inv_one_add_mul_sq τs, abs_of_pos hτ]

/-- Integrating `shotPsdCompiled` against $(2\pi)^{-1}\,d\omega$ yields $\nu m_2$. -/
theorem integral_shotPsdCompiled {ν m2 τs : ℝ} (hτ : 0 < τs) :
    (1 / (2 * Real.pi)) * ∫ ω : ℝ, shotPsdCompiled ν m2 τs ω = ν * m2 := by
  rw [show shotPsdCompiled ν m2 τs = fun ω ↦ (2 * ν * m2 * τs) * (1 + ω ^ 2 * τs ^ 2)⁻¹ by
    ext ω; rw [shotPsdCompiled_eq, div_eq_mul_inv], integral_const_mul,
    integral_inv_one_add_sq_mul_sq hτ]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero; have hτ0 : τs ≠ 0 := hτ.ne'; field_simp

/-- Parseval discrepancy of `shotPsdCompiled` whenever $\nu m_2 \ne 0$ and $\tau_s \ne 2$. -/
theorem integral_shotPsdCompiled_ne_variance {ν m2 τs : ℝ} (hτ : 0 < τs)
    (hνm : ν * m2 ≠ 0) (hτ2 : τs ≠ 2) :
    (1 / (2 * Real.pi)) * ∫ ω : ℝ, shotPsdCompiled ν m2 τs ω ≠ ν * m2 * (τs / 2) := by
  rw [integral_shotPsdCompiled hτ]; intro heq
  exact (mul_eq_zero.mp (show ν * m2 * (1 - τs / 2) = 0 by linarith)).elim hνm
    fun h ↦ hτ2 (by linarith)

/-- Genuine-carrier Parseval counterexample at $\nu = A_0 = \tau_s = 1$. -/
theorem counterexample_shotPsdCompiled_parseval :
    let Λ : Measure (ℝ × ℝ) :=
      (ENNReal.ofReal (1 : ℝ) • (volume : Measure ℝ)).prod (Measure.dirac (1 : ℝ))
    let P : Measure (Measure (ℝ × ℝ)) := Λ.poissonLaw
    (1 / (2 * Real.pi)) * ∫ ω : ℝ, shotPsdCompiled 1 1 1 ω = 1 ∧
      variance (fun ω ↦ compoundShotNoise id 1 ω 0) P = 1 / 2 ∧
      (1 / (2 * Real.pi)) * ∫ ω : ℝ, shotPsdCompiled 1 1 1 ω ≠
        variance (fun ω ↦ compoundShotNoise id 1 ω 0) P := by
  dsimp only
  have hmom := exists_compoundShotNoise_pos_moments (ν := 1) (τs := 1) (A₀ := 1)
    zero_lt_one zero_lt_one zero_lt_one
  have hint := integral_shotPsdCompiled (ν := 1) (m2 := 1) (τs := 1) zero_lt_one
  norm_num at hint hmom ⊢
  exact ⟨hint, hmom.2.2.2.1, by rw [hint, hmom.2.2.2.1]; norm_num⟩

/-- Wiener--Khinchin Fourier transform for `shotPsdRepaired` ($\tau_s > 0$). -/
theorem wienerKhinchin_shotPsdRepaired {ν m2 τs : ℝ} (hτ : 0 < τs) (ω : ℝ) :
    ∫ τ : ℝ, ((ν * m2 * (τs / 2) * Real.exp (-|τ| / τs) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) = (shotPsdRepaired ν m2 τs ω : ℂ) := by
  set g : ℝ → ℂ := fun τ ↦
    ((Real.exp (-|τ| / τs) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
  rw [show (fun τ : ℝ ↦ ((ν * m2 * (τs / 2) * Real.exp (-|τ| / τs) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) =
    fun τ ↦ ((ν * m2 * (τs / 2) : ℝ) : ℂ) * g τ by ext τ; dsimp [g]; push_cast; ring,
    integral_const_mul]
  set c₁ : ℂ := ((1 / τs : ℝ) : ℂ) - Complex.I * (ω : ℂ)
  set c₂ : ℂ := ((-1 / τs : ℝ) : ℂ) - Complex.I * (ω : ℂ)
  have hc₁ : 0 < c₁.re := by simp [c₁, hτ]
  have hc₂ : c₂.re < 0 := by simp [c₂, div_neg_of_neg_of_pos neg_one_lt_zero hτ]
  have hIic : Set.EqOn g (fun τ : ℝ ↦ Complex.exp (c₁ * (τ : ℂ))) (Set.Iic 0) := fun τ hle ↦ by
    dsimp [g, c₁]; rw [abs_of_nonpos hle, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hIoi : Set.EqOn g (fun τ : ℝ ↦ Complex.exp (c₂ * (τ : ℂ))) (Set.Ioi 0) := fun τ hgt ↦ by
    dsimp [g, c₂]; rw [abs_of_pos hgt, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact ((integrableOn_exp_mul_complex_Iic hc₁ 0).congr_fun hIic.symm measurableSet_Iic).union
      ((integrableOn_exp_mul_complex_Ioi hc₂ 0).congr_fun hIoi.symm measurableSet_Ioi)
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hg_int
  rw [Set.compl_Iic] at hsplit
  have hle_val : ∫ τ in Set.Iic (0 : ℝ), g τ = 1 / c₁ := by
    rw [setIntegral_congr_fun measurableSet_Iic hIic, integral_exp_mul_complex_Iic hc₁ 0]; simp
  have hgt_val : ∫ τ in Set.Ioi (0 : ℝ), g τ = -1 / c₂ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi, integral_exp_mul_complex_Ioi hc₂ 0]
    simp [neg_div]
  rw [← hsplit, hle_val, hgt_val, shotPsdRepaired_eq]
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ hc₁.ne' (by simp [h])
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ hc₂.ne (by simp [h])
  have hτc : (τs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hdenc : (1 : ℂ) + (ω : ℂ) ^ 2 * (τs : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + ω ^ 2 * τs ^ 2).ne'
  have hc₁c₂ : c₁ * c₂ = -((1 : ℂ) + (ω : ℂ) ^ 2 * (τs : ℂ) ^ 2) / (τs : ℂ) ^ 2 := by
    dsimp [c₁, c₂]; push_cast; field_simp
    linear_combination (τs : ℂ) ^ 2 * (ω : ℂ) ^ 2 * Complex.I_sq
  have hsum : 1 / c₁ + (-1 / c₂) =
      (2 : ℂ) * (τs : ℂ) / ((1 : ℂ) + (ω : ℂ) ^ 2 * (τs : ℂ) ^ 2) := by
    rw [show 1 / c₁ + (-1 / c₂) = (c₂ - c₁) / (c₁ * c₂) by field_simp; ring,
      show c₂ - c₁ = -(2 : ℂ) / (τs : ℂ) by dsimp [c₁, c₂]; push_cast; ring, hc₁c₂]; field_simp
  rw [hsum]; push_cast; field_simp

/-- Repaired Parseval identity $(2\pi)^{-1}\int_{\mathbb{R}} S_\eta(\omega)\,d\omega =
\nu m_2 (\tau_s / 2)$. -/
theorem parseval_shotPsdRepaired {ν m2 τs : ℝ} (hτ : 0 < τs) :
    (1 / (2 * Real.pi)) * ∫ ω : ℝ, shotPsdRepaired ν m2 τs ω = ν * m2 * (τs / 2) := by
  rw [show shotPsdRepaired ν m2 τs = fun ω ↦ (ν * m2 * τs ^ 2) * (1 + ω ^ 2 * τs ^ 2)⁻¹ by
    ext ω; rw [shotPsdRepaired_eq, div_eq_mul_inv], integral_const_mul,
    integral_inv_one_add_sq_mul_sq hτ]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero; have hτ0 : τs ≠ 0 := hτ.ne'; field_simp

/-! ### Linearised resolvent transfer function and output variance integral -/

/-- Small-signal $v$-channel transfer function
$H_v(s) = \frac{s + (a + \mu)}{(s - \bar d)(s + a + \mu) + ab}$. -/
noncomputable def nosTransferV (dBar a b μ : ℝ) (s : ℂ) : ℂ :=
  (s + ((a + μ : ℝ) : ℂ)) / ((s - (dBar : ℂ)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ))
theorem nosTransferV_eq (dBar a b μ : ℝ) (s : ℂ) :
    nosTransferV dBar a b μ s = (s + ((a + μ : ℝ) : ℂ)) /
      ((s - (dBar : ℂ)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ)) := by rfl

/-- Exact $2 \times 2$ Laplace resolvent identity
$(s I_2 - J_i) [H_v(s), H_u(s)]^\top = [1, 0]^\top$. -/
theorem nosNodeJacobian_resolvent_mulVec {dBar a b μ : ℝ} {s : ℂ}
    (hden : (s - (dBar : ℂ)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (nosNodeJacobian dBar a b μ).map (algebraMap ℝ ℂ)) *ᵥ
      ![nosTransferV dBar a b μ s,
        ((a * b : ℝ) : ℂ) /
          ((s - (dBar : ℂ)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ))] = ![1, 0] := by
  ext i; fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      nosNodeJacobian_zero_zero, nosNodeJacobian_zero_one, nosNodeJacobian_one_zero,
      nosNodeJacobian_one_one, Complex.coe_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      nosTransferV_eq, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    push_cast at hden ⊢; field_simp; ring

/-- Exact DC gain identity $H_v(0) = (a + \mu) / \Delta_i$ in terms of `nosNodeDet`. -/
theorem nosTransferV_zero (dBar a b μ : ℝ) :
    nosTransferV dBar a b μ 0 = (((a + μ) / nosNodeDet dBar a b μ : ℝ) : ℂ) := by
  have hden : ((0 : ℂ) - (dBar : ℂ)) * ((0 : ℂ) + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) =
      (nosNodeDet dBar a b μ : ℂ) := by rw [nosNodeDet_eq]; push_cast; ring
  rw [nosTransferV_eq, hden, zero_add, Complex.ofReal_div]

/-- Divergence of the DC transfer gain $\|H_v(0)\| = |(a + \mu) / \Delta_i| \to +\infty$ as the
effective damping $\bar d$ approaches the determinant stability ceiling $ab / (a + \mu)$ from
below ($a + \mu > 0$). -/
theorem tendsto_norm_nosTransferV_zero_atTop {a μ : ℝ} (b : ℝ) (haμ : 0 < a + μ) :
    Tendsto (fun dBar : ℝ ↦ ‖nosTransferV dBar a b μ 0‖)
      (𝓝[<] (a * b / (a + μ))) atTop := by
  set c : ℝ := a * b / (a + μ)
  have hsub_gt : Tendsto (fun dBar : ℝ ↦ c - dBar) (𝓝[<] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun dBar : ℝ ↦ c - dBar) c := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with dBar hdBar
      exact sub_pos.mpr hdBar
  refine (tendsto_inv_nhdsGT_zero.comp hsub_gt).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dBar (hdBar : dBar < c)
  have hpos : 0 < c - dBar := sub_pos.mpr hdBar
  have haμ_ne : a + μ ≠ 0 := haμ.ne'
  have hdet : nosNodeDet dBar a b μ = (a + μ) * (c - dBar) := by
    rw [nosNodeDet_eq]; dsimp [c]; field_simp
  rw [Function.comp_apply, nosTransferV_zero, Complex.norm_real, Real.norm_eq_abs, hdet,
    div_mul_eq_div_div, div_self haμ_ne, one_div, abs_of_pos (inv_pos.mpr hpos)]

/-- Positivity and strict monotonicity of the DC transfer gain $(a + \mu) / \Delta_i = H_v(0)$
with respect to $\bar d$: reducing effective damping $\bar d_2 < \bar d_1$ (with $a + \mu > 0$ and
$\Delta_1 > 0$) strictly decreases $H_v(0) > 0$. -/
theorem nosTransferV_zero_re_strictMono_dBar {dBar₁ dBar₂ a b μ : ℝ}
    (haμ : 0 < a + μ) (hd : dBar₂ < dBar₁) (hΔ₁ : 0 < nosNodeDet dBar₁ a b μ) :
    0 < (a + μ) / nosNodeDet dBar₂ a b μ ∧
      (a + μ) / nosNodeDet dBar₂ a b μ < (a + μ) / nosNodeDet dBar₁ a b μ := by
  have hΔ_lt : nosNodeDet dBar₁ a b μ < nosNodeDet dBar₂ a b μ := by
    rw [nosNodeDet_eq, nosNodeDet_eq]
    nlinarith
  have hΔ₂ : 0 < nosNodeDet dBar₂ a b μ := lt_trans hΔ₁ hΔ_lt
  exact ⟨div_pos haμ hΔ₂, div_lt_div_of_pos_left haμ hΔ₁ hΔ_lt⟩

/-- Increasing service rate $\lambda_1 < \lambda_2$ strictly decreases the DC transfer gain
$H_v(0) = (a + \mu) / \Delta_i$ when $a + \mu > 0$ and $\Delta_1 > 0$. -/
theorem nosTransferV_zero_nosDamping_lt_of_lam_lt {fDeriv β lam₁ lam₂ χ a b μ : ℝ}
    (haμ : 0 < a + μ) (hlam : lam₁ < lam₂)
    (hΔ₁ : 0 < nosNodeDet (nosDamping fDeriv β lam₁ χ) a b μ) :
    (a + μ) / nosNodeDet (nosDamping fDeriv β lam₂ χ) a b μ <
      (a + μ) / nosNodeDet (nosDamping fDeriv β lam₁ χ) a b μ :=
  (nosTransferV_zero_re_strictMono_dBar haμ
    (by rw [nosDamping_eq, nosDamping_eq]; linarith) hΔ₁).2

/-- Increasing subthreshold damping $\chi_1 < \chi_2$ strictly decreases the DC transfer gain
$H_v(0) = (a + \mu) / \Delta_i$ when $a + \mu > 0$ and $\Delta_1 > 0$. -/
theorem nosTransferV_zero_nosDamping_lt_of_chi_lt {fDeriv β lam χ₁ χ₂ a b μ : ℝ}
    (haμ : 0 < a + μ) (hχ : χ₁ < χ₂)
    (hΔ₁ : 0 < nosNodeDet (nosDamping fDeriv β lam χ₁) a b μ) :
    (a + μ) / nosNodeDet (nosDamping fDeriv β lam χ₂) a b μ <
      (a + μ) / nosNodeDet (nosDamping fDeriv β lam χ₁) a b μ :=
  (nosTransferV_zero_re_strictMono_dBar haμ
    (by rw [nosDamping_eq, nosDamping_eq]; linarith) hΔ₁).2

/-- Increasing saturation parameter $\kappa_1 < \kappa_2$ ($\kappa_1 \ge 0$) at $v^* > 0$,
$\alpha > 0$ strictly decreases the DC transfer gain $H_v(0) = (a + \mu) / \Delta_i$ when
$a + \mu > 0$ and $\Delta_1 > 0$. -/
theorem nosTransferV_zero_nosDamping_lt_of_kappa_lt
    {α κ₁ κ₂ vStar β lam χ a b μ : ℝ}
    (hα : 0 < α) (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (hv : 0 < vStar) (haμ : 0 < a + μ)
    (hΔ₁ : 0 < nosNodeDet (nosDamping (fSatDeriv α κ₁ vStar) β lam χ) a b μ) :
    (a + μ) / nosNodeDet (nosDamping (fSatDeriv α κ₂ vStar) β lam χ) a b μ <
      (a + μ) / nosNodeDet (nosDamping (fSatDeriv α κ₁ vStar) β lam χ) a b μ := by
  have hf : fSatDeriv α κ₂ vStar < fSatDeriv α κ₁ vStar := by
    rw [fSatDeriv_eq, fSatDeriv_eq]
    have hnum : 0 < 2 * α * vStar := by positivity
    have hv2 : 0 < vStar ^ 2 := sq_pos_of_pos hv
    have h1 : 0 < 1 + κ₁ * vStar ^ 2 := by positivity
    have h12 : 1 + κ₁ * vStar ^ 2 < 1 + κ₂ * vStar ^ 2 := by nlinarith
    have hsq1 : 0 < (1 + κ₁ * vStar ^ 2) ^ 2 := sq_pos_of_pos h1
    have hsq12 : (1 + κ₁ * vStar ^ 2) ^ 2 < (1 + κ₂ * vStar ^ 2) ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hnum hsq1 hsq12
  exact (nosTransferV_zero_re_strictMono_dBar haμ
    (by rw [nosDamping_eq, nosDamping_eq]; linarith) hΔ₁).2

/-- Linearised steady-state voltage variance $(2\pi)^{-1}\int |H_v(i\omega)|^2 S_\eta$. -/
noncomputable def nosLinearOutputVar (dBar a b μ ν m2 τs : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ ω : ℝ, ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 * shotPsdRepaired ν m2 τs ω
theorem nosLinearOutputVar_eq (dBar a b μ ν m2 τs : ℝ) :
    nosLinearOutputVar dBar a b μ ν m2 τs = (1 / (2 * Real.pi)) *
      ∫ ω : ℝ, ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 *
        shotPsdRepaired ν m2 τs ω := by rfl

/-- Strict positivity of $(\Delta - \omega^2)^2 + T^2 \omega^2$ when $T < 0$ and $\Delta > 0$. -/
theorem norm_sq_nosTransferDenom_imag_pos {dBar a b μ : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ) (ω : ℝ) :
    0 < (nosNodeDet dBar a b μ - ω ^ 2) ^ 2 + (nosNodeTrace dBar a μ) ^ 2 * ω ^ 2 := by
  by_cases hω : ω = 0
  · subst hω; nlinarith [sq_pos_of_pos hΔ]
  · nlinarith [sq_nonneg (nosNodeDet dBar a b μ - ω ^ 2),
      mul_pos (sq_pos_of_neg hT) (sq_pos_of_ne_zero hω)]

/-- Exact rational expression for $|H_v(i\omega)|^2$ on $\mathbb{R}$. -/
theorem norm_sq_nosTransferV_imag (dBar a b μ ω : ℝ) :
    ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 = ((a + μ) ^ 2 + ω ^ 2) /
      ((nosNodeDet dBar a b μ - ω ^ 2) ^ 2 + (nosNodeTrace dBar a μ) ^ 2 * ω ^ 2) := by
  have hden_eq : (Complex.I * (ω : ℂ) - (dBar : ℂ)) * (Complex.I * (ω : ℂ) + ((a + μ : ℝ) : ℂ)) +
      ((a * b : ℝ) : ℂ) = ((nosNodeDet dBar a b μ - ω ^ 2 : ℝ) : ℂ) +
      ((-nosNodeTrace dBar a μ * ω : ℝ) : ℂ) * Complex.I := by
    rw [nosNodeDet_eq, nosNodeTrace_eq]; push_cast; linear_combination (ω : ℂ) ^ 2 * Complex.I_sq
  rw [nosTransferV_eq, norm_div, div_pow, hden_eq, show Complex.I * (ω : ℂ) + ((a + μ : ℝ) : ℂ) =
      ((a + μ : ℝ) : ℂ) + (ω : ℂ) * Complex.I by ring,
    Complex.sq_norm, Complex.normSq_add_mul_I, Complex.sq_norm, Complex.normSq_add_mul_I]; ring

/-- Continuity and global upper bound of $|H_v(i\omega)|^2$ on $\mathbb{R}$ for
$T < 0 < \Delta$. -/
theorem exists_upper_bound_norm_sq_nosTransferV {dBar a b μ : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ) :
    Continuous (fun ω : ℝ ↦ ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : ℝ, ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 ≤ M := by
  set Δ := nosNodeDet dBar a b μ; set T := nosNodeTrace dBar a μ
  have hT2 : 0 < T ^ 2 := sq_pos_of_neg hT
  have hcont : Continuous (fun ω : ℝ ↦ ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2) := by
    simp_rw [norm_sq_nosTransferV_imag]
    exact Continuous.div (by fun_prop) (by fun_prop) fun ω ↦
      (norm_sq_nosTransferDenom_imag_pos hT hΔ ω).ne'
  refine ⟨hcont, max (4 * ((a + μ) ^ 2 + Δ / 2) / Δ ^ 2)
    (2 * (a + μ) ^ 2 / (T ^ 2 * Δ) + 1 / T ^ 2), by positivity, fun ω ↦ ?_⟩
  rw [norm_sq_nosTransferV_imag]; by_cases hlow : ω ^ 2 ≤ Δ / 2
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Δ / 2) (by linarith : Δ / 2 ≤ Δ - ω ^ 2) 2
    exact ((div_le_div₀ (by positivity) (by linarith : (a + μ) ^ 2 + ω ^ 2 ≤ (a + μ) ^ 2 + Δ / 2)
      (by positivity) (by nlinarith [sq_nonneg (T * ω)] : Δ ^ 2 / 4 ≤ _)).trans
      (le_of_eq (by ring))).trans (le_max_left _ _)
  · push Not at hlow; have hω2 : 0 < ω ^ 2 := lt_trans (half_pos hΔ) hlow
    have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω2
    have hT0 : T ≠ 0 := hT.ne; have hΔ0 : Δ ≠ 0 := hΔ.ne'; rw [add_div]
    have h₁ : (a + μ) ^ 2 / ((Δ - ω ^ 2) ^ 2 + T ^ 2 * ω ^ 2) ≤ 2 * (a + μ) ^ 2 / (T ^ 2 * Δ) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [sq_nonneg (Δ - ω ^ 2)] : T ^ 2 * (Δ / 2) ≤ _)).trans
        (le_of_eq (by field_simp))
    have h₂ : ω ^ 2 / ((Δ - ω ^ 2) ^ 2 + T ^ 2 * ω ^ 2) ≤ 1 / T ^ 2 :=
      (div_le_div_of_nonneg_left hω2.le (mul_pos hT2 hω2)
        (by nlinarith [sq_nonneg (Δ - ω ^ 2)] : T ^ 2 * ω ^ 2 ≤ _)).trans
        (le_of_eq (by field_simp))
    exact (add_le_add h₁ h₂).trans (le_max_right _ _)

/-- Integrability of $|H_v(i\omega)|^2 S_\eta(\omega)$ on $\mathbb{R}$ for $T < 0 < \Delta$ and
$\tau_s > 0$. -/
theorem integrable_nosLinearOutputVar {dBar a b μ : ℝ} (ν m2 : ℝ) {τs : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ) (hτ : 0 < τs) :
    Integrable fun ω : ℝ ↦
      ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 * shotPsdRepaired ν m2 τs ω := by
  obtain ⟨hcont, M, _, hM⟩ := exists_upper_bound_norm_sq_nosTransferV hT hΔ
  have hpsd : shotPsdRepaired ν m2 τs = fun ω ↦ (ν * m2 * τs ^ 2) * (1 + ω ^ 2 * τs ^ 2)⁻¹ := by
    ext ω; rw [shotPsdRepaired_eq, div_eq_mul_inv]
  have hpsd_int : Integrable (shotPsdRepaired ν m2 τs) :=
    hpsd ▸ (integrable_inv_one_add_sq_mul_sq hτ).const_mul _
  have hpsd_cont : Continuous (shotPsdRepaired ν m2 τs) :=
    hpsd ▸ continuous_const.mul ((by fun_prop : Continuous _).inv₀ fun ω ↦ by positivity)
  refine (hpsd_int.norm.const_mul M).mono'
    (hcont.aestronglyMeasurable.mul hpsd_cont.aestronglyMeasurable) ?_
  filter_upwards with ω; rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hM ω) (norm_nonneg _)

/-- Strict positivity $0 < \sigma_v^2$ under nontrivial shot-noise drive
($\nu, m_2, \tau_s > 0$). -/
theorem nosLinearOutputVar_pos {dBar a b μ ν m2 τs : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ)
    (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    0 < nosLinearOutputVar dBar a b μ ν m2 τs := by
  rw [nosLinearOutputVar_eq]; refine mul_pos (by positivity) ?_
  set f : ℝ → ℝ := fun ω ↦
    ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 * shotPsdRepaired ν m2 τs ω
  have hf_int : Integrable f := integrable_nosLinearOutputVar ν m2 hT hΔ hτ
  set Δ := nosNodeDet dBar a b μ; set T := nosNodeTrace dBar a μ
  set Dmax : ℝ := (|Δ| + 4) ^ 2 + 4 * T ^ 2 + 1
  set c : ℝ := 1 / Dmax * (ν * m2 * τs ^ 2 / (1 + 4 * τs ^ 2))
  have hc_pos : 0 < c := by positivity
  have hf_lb : ∀ ω ∈ Set.Icc (1 : ℝ) 2, c ≤ f ω := fun ω ⟨hω1, hω2⟩ ↦ by
    dsimp [f]; rw [norm_sq_nosTransferV_imag, shotPsdRepaired_eq]
    have hω_sq4 : ω ^ 2 ≤ 4 := by nlinarith
    have habs : |Δ - ω ^ 2| ≤ |Δ| + 4 :=
      (abs_sub Δ (ω ^ 2)).trans (by rw [abs_of_nonneg (sq_nonneg ω)]; linarith)
    have hsq : (Δ - ω ^ 2) ^ 2 ≤ (|Δ| + 4) ^ 2 :=
      sq_abs (Δ - ω ^ 2) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul
      (div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (a + μ)])
        (norm_sq_nosTransferDenom_imag_pos hT hΔ ω) (by dsimp [Dmax]; nlinarith [sq_nonneg T]))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg τs]))
      (by positivity) (by positivity)
  have hset_le := setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Icc]; simp))
    hf_int.integrableOn measurableSet_Icc hf_lb
  have hset_val : ∫ ω in Set.Icc (1 : ℝ) 2, c = c := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]; norm_num
  have hint_le := setIntegral_le_integral (s := Set.Icc (1 : ℝ) 2) hf_int
    (Filter.Eventually.of_forall fun ω ↦ by dsimp [f]; rw [shotPsdRepaired_eq]; positivity)
  linarith

private noncomputable def lorentzDenom2 (a₁ a₂ ω : ℝ) : ℝ :=
  (a₂ - ω ^ 2) ^ 2 + a₁ ^ 2 * ω ^ 2

private theorem lorentzDenom2_pos {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ω : ℝ) :
    0 < lorentzDenom2 a₁ a₂ ω := by
  dsimp [lorentzDenom2]
  by_cases hω : ω = 0
  · subst hω; nlinarith [sq_pos_of_pos ha₂]
  · nlinarith [sq_nonneg (a₂ - ω ^ 2), mul_pos (sq_pos_of_pos ha₁) (sq_pos_of_ne_zero hω)]

private noncomputable def lorentzAntideriv (a₁ a₂ ω : ℝ) : ℝ :=
  if ω = 0 then -(Real.pi / (2 * a₁)) else (1 / a₁) * Real.arctan ((ω - a₂ / ω) / a₁)

private theorem continuousWithinAt_lorentzAntideriv {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ContinuousWithinAt (lorentzAntideriv a₁ a₂) (Set.Ici 0) 0 := by
  have hici : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext x; simp [le_iff_lt_or_eq, eq_comm]
  rw [hici, continuousWithinAt_insert_self]
  change Tendsto (lorentzAntideriv a₁ a₂) (𝓝[>] 0) (𝓝 (lorentzAntideriv a₁ a₂ 0))
  have hinv : Tendsto (fun ω : ℝ ↦ a₂ * ω⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop ha₂
  have hneg : Tendsto (fun ω : ℝ ↦ -(a₂ * ω⁻¹)) (𝓝[>] 0) atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hinv
  have hid : Tendsto (fun ω : ℝ ↦ ω) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun ω : ℝ ↦ ω - a₂ / ω) (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg, div_eq_mul_inv] using hid.add_atBot hneg
  have hdiv : Tendsto (fun ω : ℝ ↦ (ω - a₂ / ω) / a₁) (𝓝[>] 0) atBot :=
    hsub.atBot_div_const ha₁
  have harctan : Tendsto (fun ω : ℝ ↦ Real.arctan ((ω - a₂ / ω) / a₁)) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
  have hmul : Tendsto (fun ω : ℝ ↦ (1 / a₁) * Real.arctan ((ω - a₂ / ω) / a₁)) (𝓝[>] 0)
      (𝓝 ((1 / a₁) * -(Real.pi / 2))) :=
    harctan.const_mul (1 / a₁)
  have hval : (1 / a₁) * -(Real.pi / 2) = lorentzAntideriv a₁ a₂ 0 := by
    simp [lorentzAntideriv]; ring
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  simp [lorentzAntideriv, hω.ne']

private theorem hasDerivAt_lorentzAntideriv {a₁ a₂ ω : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hω : ω ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (lorentzAntideriv a₁ a₂)
      ((ω ^ 2 + a₂) / lorentzDenom2 a₁ a₂ ω) ω := by
  have hω0 : ω ≠ 0 := ne_of_gt hω
  have ha₁0 : a₁ ≠ 0 := ha₁.ne'
  have hden_pos : 0 < lorentzDenom2 a₁ a₂ ω := lorentzDenom2_pos ha₁ ha₂ ω
  have hsub : HasDerivAt (fun x : ℝ ↦ x - a₂ / x) (1 + a₂ / ω ^ 2) ω := by
    have hinv := (hasDerivAt_inv hω0).const_mul a₂
    simpa [div_eq_mul_inv, sub_eq_add_neg] using (hasDerivAt_id ω).fun_sub hinv
  have harg : HasDerivAt (fun x : ℝ ↦ (x - a₂ / x) / a₁) ((1 + a₂ / ω ^ 2) / a₁) ω :=
    hsub.div_const a₁
  have harc : HasDerivAt (fun x : ℝ ↦ (1 / a₁) * Real.arctan ((x - a₂ / x) / a₁))
      ((1 / a₁) * ((1 / (1 + ((ω - a₂ / ω) / a₁) ^ 2)) * ((1 + a₂ / ω ^ 2) / a₁))) ω :=
    ((Real.hasDerivAt_arctan _).comp ω harg).const_mul (1 / a₁)
  have harc' : HasDerivAt (fun x : ℝ ↦ (1 / a₁) * Real.arctan ((x - a₂ / x) / a₁))
      ((ω ^ 2 + a₂) / lorentzDenom2 a₁ a₂ ω) ω := by
    refine harc.congr_deriv ?_
    have hne1 : 1 + ((ω - a₂ / ω) / a₁) ^ 2 ≠ 0 := by positivity
    dsimp [lorentzDenom2] at hden_pos ⊢
    field_simp
    ring
  refine harc'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hω] with x (hx : 0 < x)
  simp [lorentzAntideriv, hx.ne']

private theorem tendsto_lorentzAntideriv_atTop {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) :
    Tendsto (lorentzAntideriv a₁ a₂) atTop (𝓝 (Real.pi / (2 * a₁))) := by
  have hinv : Tendsto (fun ω : ℝ ↦ a₂ / ω) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun ω : ℝ ↦ ω - a₂ / ω) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have h1 : ∀ᶠ ω : ℝ in atTop, a₂ / ω < 1 := (tendsto_order.mp hinv).2 1 zero_lt_one
    filter_upwards [h1, Filter.eventually_ge_atTop (b + 1)] with ω hω1 hωb
    linarith
  have hdiv : Tendsto (fun ω : ℝ ↦ (ω - a₂ / ω) / a₁) atTop atTop :=
    hsub.atTop_div_const ha₁
  have harctan : Tendsto (fun ω : ℝ ↦ Real.arctan ((ω - a₂ / ω) / a₁)) atTop
      (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hmul : Tendsto (fun ω : ℝ ↦ (1 / a₁) * Real.arctan ((ω - a₂ / ω) / a₁)) atTop
      (𝓝 ((1 / a₁) * (Real.pi / 2))) :=
    harctan.const_mul (1 / a₁)
  have hval : (1 / a₁) * (Real.pi / 2) = Real.pi / (2 * a₁) := by ring
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
  simp [lorentzAntideriv, hω.ne']

private theorem integral_Ioi_lorentzSum {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun ω : ℝ ↦ (ω ^ 2 + a₂) / lorentzDenom2 a₁ a₂ ω) (Set.Ioi 0) ∧
      ∫ ω in Set.Ioi (0 : ℝ), (ω ^ 2 + a₂) / lorentzDenom2 a₁ a₂ ω = Real.pi / a₁ := by
  have hcont := continuousWithinAt_lorentzAntideriv ha₁ ha₂ (a₂ := a₂)
  have hderiv : ∀ ω ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (lorentzAntideriv a₁ a₂) ((ω ^ 2 + a₂) / lorentzDenom2 a₁ a₂ ω) ω :=
    fun ω hω ↦ hasDerivAt_lorentzAntideriv ha₁ ha₂ hω
  have hnn : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ (ω ^ 2 + a₂) / lorentzDenom2 a₁ a₂ ω := fun ω _ ↦
    div_nonneg (by positivity) (lorentzDenom2_pos ha₁ ha₂ ω).le
  have htop := tendsto_lorentzAntideriv_atTop ha₁ (a₂ := a₂)
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htop
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htop
  have hsub : Real.pi / (2 * a₁) - lorentzAntideriv a₁ a₂ 0 = Real.pi / a₁ := by
    simp [lorentzAntideriv]; ring
  exact ⟨hint, heq.trans hsub⟩

private theorem integrableOn_Iic_of_even {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (heven : ∀ x : ℝ, f (-x) = f x) :
    IntegrableOn f (Set.Iic 0) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Ioi 0) |>.mpr hf
  rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at hmp
  exact (hmp.congr_fun (fun ω _ ↦ heven ω) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm

private theorem integral_of_even_half {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hs := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf
  have hneg : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have h : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
      simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
    exact h.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x)
  rw [Set.compl_Ioi, hneg] at hs
  linarith

private theorem integrable_lorentz0_and_2 {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Integrable (fun ω : ℝ ↦ 1 / lorentzDenom2 a₁ a₂ ω) ∧
      Integrable (fun ω : ℝ ↦ ω ^ 2 / lorentzDenom2 a₁ a₂ ω) := by
  obtain ⟨hsum_int, _⟩ := integral_Ioi_lorentzSum ha₁ ha₂
  have hc0 : Continuous (fun ω : ℝ ↦ 1 / lorentzDenom2 a₁ a₂ ω) :=
    Continuous.div continuous_const (by unfold lorentzDenom2; fun_prop)
      fun ω ↦ (lorentzDenom2_pos ha₁ ha₂ ω).ne'
  have hc2 : Continuous (fun ω : ℝ ↦ ω ^ 2 / lorentzDenom2 a₁ a₂ ω) :=
    Continuous.div (by fun_prop) (by unfold lorentzDenom2; fun_prop)
      fun ω ↦ (lorentzDenom2_pos ha₁ ha₂ ω).ne'
  have h0_Ioi : IntegrableOn (fun ω : ℝ ↦ 1 / lorentzDenom2 a₁ a₂ ω) (Set.Ioi 0) := by
    have hle : IntegrableOn (fun ω : ℝ ↦ a₂ * (1 / lorentzDenom2 a₁ a₂ ω)) (Set.Ioi 0) := by
      refine hsum_int.mono' (hc0.const_mul a₂).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
      rw [Real.norm_of_nonneg (mul_nonneg ha₂.le (div_nonneg zero_le_one
        (lorentzDenom2_pos ha₁ ha₂ ω).le))]
      have hmul_eq : a₂ * (1 / lorentzDenom2 a₁ a₂ ω) = a₂ / lorentzDenom2 a₁ a₂ ω := by ring
      rw [hmul_eq]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ω])
        (lorentzDenom2_pos ha₁ ha₂ ω).le
    exact (hle.const_mul a₂⁻¹).congr (Filter.Eventually.of_forall fun ω ↦ by
      field_simp [ha₂.ne'])
  have h2_Ioi : IntegrableOn (fun ω : ℝ ↦ ω ^ 2 / lorentzDenom2 a₁ a₂ ω) (Set.Ioi 0) := by
    refine hsum_int.mono' hc2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg ω) (lorentzDenom2_pos ha₁ ha₂ ω).le)]
    exact div_le_div_of_nonneg_right (by linarith) (lorentzDenom2_pos ha₁ ha₂ ω).le
  have h0_Iic : IntegrableOn (fun ω : ℝ ↦ 1 / lorentzDenom2 a₁ a₂ ω) (Set.Iic 0) :=
    integrableOn_Iic_of_even h0_Ioi fun ω ↦ by simp [lorentzDenom2]
  have h2_Iic : IntegrableOn (fun ω : ℝ ↦ ω ^ 2 / lorentzDenom2 a₁ a₂ ω) (Set.Iic 0) :=
    integrableOn_Iic_of_even h2_Ioi fun ω ↦ by simp [lorentzDenom2]
  exact ⟨by rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact h0_Iic.union h0_Ioi,
    by rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact h2_Iic.union h2_Ioi⟩

private theorem integral_lorentz0_and_2 {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∫ ω : ℝ, 1 / lorentzDenom2 a₁ a₂ ω = Real.pi / (a₁ * a₂) ∧
      ∫ ω : ℝ, ω ^ 2 / lorentzDenom2 a₁ a₂ ω = Real.pi / a₁ := by
  obtain ⟨hsum_int, hsum_val⟩ := integral_Ioi_lorentzSum ha₁ ha₂
  obtain ⟨h0_all, h2_all⟩ := integrable_lorentz0_and_2 ha₁ ha₂
  have h0_Ioi := h0_all.integrableOn (s := Set.Ioi 0)
  have h2_Ioi := h2_all.integrableOn (s := Set.Ioi 0)
  have hinv_sym : ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 / lorentzDenom2 a₁ a₂ ω =
      a₂ * ∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω := by
    have h1 := integral_comp_rpow_Ioi
      (fun y : ℝ ↦ 1 / lorentzDenom2 a₁ a₂ (a₂ * y)) (p := -1) (by norm_num)
    have h2 := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ 1 / lorentzDenom2 a₁ a₂ u) 0 ha₂
    rw [mul_zero] at h2
    have hLHS : ∫ x in Set.Ioi (0 : ℝ),
        (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (1 / lorentzDenom2 a₁ a₂ (a₂ * x ^ (-1 : ℝ))) =
        (a₂ ^ 2)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / lorentzDenom2 a₁ a₂ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [smul_eq_mul, abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
        Real.rpow_neg hx.le, Real.rpow_neg hx.le, Real.rpow_one, Real.rpow_two]
      have hx0 : x ≠ 0 := hx.ne'
      have ha₂0 : a₂ ≠ 0 := ha₂.ne'
      have hdx : lorentzDenom2 a₁ a₂ x ≠ 0 := (lorentzDenom2_pos ha₁ ha₂ x).ne'
      have hda : lorentzDenom2 a₁ a₂ (a₂ * x⁻¹) ≠ 0 :=
        (lorentzDenom2_pos ha₁ ha₂ (a₂ * x⁻¹)).ne'
      dsimp [lorentzDenom2] at hdx hda ⊢
      field_simp
      ring
    rw [hLHS, h2, smul_eq_mul] at h1
    have h3 : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 / lorentzDenom2 a₁ a₂ x) =
        a₂ ^ 2 * (a₂⁻¹ * ∫ u in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ u) := by
      have ha₂0 : a₂ ≠ 0 := ha₂.ne'
      calc (∫ x in Set.Ioi (0 : ℝ), x ^ 2 / lorentzDenom2 a₁ a₂ x)
          = a₂ ^ 2 * ((a₂ ^ 2)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 / lorentzDenom2 a₁ a₂ x) := by
              field_simp
        _ = a₂ ^ 2 * (a₂⁻¹ * ∫ u in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ u) := by rw [h1]
    rw [h3]
    have ha₂0 : a₂ ≠ 0 := ha₂.ne'
    field_simp
  have hsum_split : (∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 / lorentzDenom2 a₁ a₂ ω) +
      a₂ * (∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω) = Real.pi / a₁ := by
    rw [← integral_const_mul, ← integral_add h2_Ioi (h0_Ioi.const_mul a₂)]
    refine (setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_).trans hsum_val
    ring
  have h2_two : 2 * ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 / lorentzDenom2 a₁ a₂ ω = Real.pi / a₁ := by
    linarith [hinv_sym, hsum_split]
  have h2_val : ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 / lorentzDenom2 a₁ a₂ ω = Real.pi / (2 * a₁) := by
    have hdiv := congrArg (· / 2) h2_two
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), div_div, mul_comm] using hdiv
  have h0_val : ∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω = Real.pi / (2 * a₁ * a₂) := by
    have ha₂0 : a₂ ≠ 0 := ha₂.ne'
    have hmul : a₂ * ∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω = Real.pi / (2 * a₁) := by
      linarith [hinv_sym, h2_val]
    calc ∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω
        = a₂⁻¹ * (a₂ * ∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω) := by field_simp
      _ = a₂⁻¹ * (Real.pi / (2 * a₁)) := by rw [hmul]
      _ = Real.pi / (2 * a₁ * a₂) := by field_simp
  have h0_even : ∫ ω : ℝ, 1 / lorentzDenom2 a₁ a₂ ω =
      2 * ∫ ω in Set.Ioi (0 : ℝ), 1 / lorentzDenom2 a₁ a₂ ω :=
    integral_of_even_half h0_all fun ω ↦ by simp [lorentzDenom2]
  have h2_even : ∫ ω : ℝ, ω ^ 2 / lorentzDenom2 a₁ a₂ ω =
      2 * ∫ ω in Set.Ioi (0 : ℝ), ω ^ 2 / lorentzDenom2 a₁ a₂ ω :=
    integral_of_even_half h2_all fun ω ↦ by simp [lorentzDenom2]
  have ha₁0 : a₁ ≠ 0 := ha₁.ne'
  have ha₂0 : a₂ ≠ 0 := ha₂.ne'
  exact ⟨by rw [h0_even, h0_val]; field_simp, by rw [h2_even, h2_val]; field_simp⟩

private theorem integrable_inv_sq_add_sq {α₀ : ℝ} (hα₀ : 0 < α₀) :
    Integrable (fun ω : ℝ ↦ (ω ^ 2 + α₀ ^ 2)⁻¹) := by
  have heq : (fun ω : ℝ ↦ (ω ^ 2 + α₀ ^ 2)⁻¹) =
      fun ω ↦ (α₀ ^ 2)⁻¹ * (1 + ω ^ 2 * (1 / α₀) ^ 2)⁻¹ := by
    ext ω; have hα₀0 : α₀ ≠ 0 := hα₀.ne'; field_simp; ring
  rw [heq]
  exact (integrable_inv_one_add_sq_mul_sq (one_div_pos.mpr hα₀)).const_mul _

private theorem integral_inv_sq_add_sq {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∫ ω : ℝ, 1 / (ω ^ 2 + α₀ ^ 2) = Real.pi / α₀ := by
  have heq : (fun ω : ℝ ↦ 1 / (ω ^ 2 + α₀ ^ 2)) =
      fun ω ↦ (α₀ ^ 2)⁻¹ * (1 + ω ^ 2 * (1 / α₀) ^ 2)⁻¹ := by
    ext ω; have hα₀0 : α₀ ≠ 0 := hα₀.ne'; field_simp; ring
  rw [heq, integral_const_mul, integral_inv_one_add_sq_mul_sq (one_div_pos.mpr hα₀)]
  have hα₀0 : α₀ ≠ 0 := hα₀.ne'; field_simp

private theorem integral_lorentz3_of_ne {a₁ a₂ α₀ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hα₀ : 0 < α₀)
    (hDt : a₂ - a₁ * α₀ + α₀ ^ 2 ≠ 0) (r : ℝ) :
    ∫ ω : ℝ, (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2)) =
      Real.pi * (1 / (a₁ * (a₂ + a₁ * α₀ + α₀ ^ 2)) +
        r ^ 2 / (α₀ * a₂ * (a₂ + a₁ * α₀ + α₀ ^ 2)) +
        r ^ 2 / (a₁ * a₂ * (a₂ + a₁ * α₀ + α₀ ^ 2))) := by
  set D : ℝ := a₂ + a₁ * α₀ + α₀ ^ 2
  set Dt : ℝ := a₂ - a₁ * α₀ + α₀ ^ 2
  have hD0 : D ≠ 0 := (by dsimp [D]; positivity : 0 < D).ne'
  have hDt0 : Dt ≠ 0 := hDt
  let A : ℝ := (r ^ 2 - α₀ ^ 2) / (D * Dt)
  let B : ℝ := -A
  let C : ℝ := (r ^ 2 - A * a₂ ^ 2) / α₀ ^ 2
  have hpf : ∀ ω : ℝ,
      (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2)) =
        A * (1 / (ω ^ 2 + α₀ ^ 2)) +
          B * (ω ^ 2 / lorentzDenom2 a₁ a₂ ω) +
          C * (1 / lorentzDenom2 a₁ a₂ ω) := fun ω ↦ by
    have hα0 : α₀ ≠ 0 := hα₀.ne'
    have hden1 : lorentzDenom2 a₁ a₂ ω ≠ 0 := (lorentzDenom2_pos ha₁ ha₂ ω).ne'
    have hden2 : ω ^ 2 + α₀ ^ 2 ≠ 0 := by positivity
    dsimp [A, B, C]
    field_simp [hD0, hDt0, hα0, hden1, hden2]
    dsimp [D, Dt, lorentzDenom2]
    ring
  simp_rw [hpf]
  have hint_α : Integrable (fun ω : ℝ ↦ 1 / (ω ^ 2 + α₀ ^ 2)) := by
    simpa [one_div] using integrable_inv_sq_add_sq hα₀
  obtain ⟨hint0, hint2⟩ := integrable_lorentz0_and_2 ha₁ ha₂
  have hint12 : Integrable (fun ω : ℝ ↦
      A * (1 / (ω ^ 2 + α₀ ^ 2)) + B * (ω ^ 2 / lorentzDenom2 a₁ a₂ ω)) :=
    (hint_α.const_mul A).add (hint2.const_mul B)
  rw [integral_add hint12 (hint0.const_mul C),
    integral_add (hint_α.const_mul A) (hint2.const_mul B),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inv_sq_add_sq hα₀, (integral_lorentz0_and_2 ha₁ ha₂).2,
    (integral_lorentz0_and_2 ha₁ ha₂).1]
  have ha₁0 : a₁ ≠ 0 := ha₁.ne'
  have ha₂0 : a₂ ≠ 0 := ha₂.ne'
  have hα0 : α₀ ≠ 0 := hα₀.ne'
  dsimp [A, B, C]
  field_simp [hD0, hDt0, ha₁0, ha₂0, hα0]
  dsimp [D, Dt]
  ring

private theorem integrable_lorentz3 {a₁ a₂ α₀ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hα₀ : 0 < α₀) (r : ℝ) :
    Integrable (fun ω : ℝ ↦
      (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2))) := by
  obtain ⟨hint0, hint2⟩ := integrable_lorentz0_and_2 ha₁ ha₂
  have hmaj : Integrable (fun ω : ℝ ↦
      (α₀ ^ 2)⁻¹ * (ω ^ 2 / lorentzDenom2 a₁ a₂ ω + r ^ 2 * (1 / lorentzDenom2 a₁ a₂ ω))) :=
    (hint2.add (hint0.const_mul (r ^ 2))).const_mul (α₀ ^ 2)⁻¹
  have hcont : Continuous (fun ω : ℝ ↦
      (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2))) :=
    Continuous.div (by fun_prop)
      (Continuous.mul (by unfold lorentzDenom2; fun_prop) (by fun_prop))
      fun ω ↦ mul_ne_zero (lorentzDenom2_pos ha₁ ha₂ ω).ne' (by positivity)
  refine hmaj.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with ω
  have hden1 : 0 < lorentzDenom2 a₁ a₂ ω := lorentzDenom2_pos ha₁ ha₂ ω
  have hden2 : 0 < ω ^ 2 + α₀ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) (mul_pos hden1 hden2).le)]
  have h1 : (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2)) ≤
      (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * α₀ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hden1 (sq_pos_of_pos hα₀))
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ω]) hden1.le)
  refine h1.trans_eq ?_
  field_simp

private theorem integral_lorentz3 {a₁ a₂ α₀ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hα₀ : 0 < α₀) (r : ℝ) :
    ∫ ω : ℝ, (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2)) =
      Real.pi * (1 / (a₁ * (a₂ + a₁ * α₀ + α₀ ^ 2)) +
        r ^ 2 / (α₀ * a₂ * (a₂ + a₁ * α₀ + α₀ ^ 2)) +
        r ^ 2 / (a₁ * a₂ * (a₂ + a₁ * α₀ + α₀ ^ 2))) := by
  by_cases hDt : a₂ - a₁ * α₀ + α₀ ^ 2 ≠ 0
  · exact integral_lorentz3_of_ne ha₁ ha₂ hα₀ hDt r
  · push Not at hDt
    set α : ℕ → ℝ := fun n ↦ α₀ + 1 / ((n : ℝ) + 1)
    have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦ by positivity
    have hα_lim : Tendsto α atTop (𝓝 α₀) := by
      simpa [α] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hDt_ev : ∀ᶠ n : ℕ in atTop, a₂ - a₁ * α n + α n ^ 2 ≠ 0 := by
      have hne : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≠ a₁ - 2 * α₀ := by
        by_cases hc : a₁ - 2 * α₀ ≤ 0
        · refine Filter.Eventually.of_forall fun n ↦ ne_of_gt (lt_of_le_of_lt hc (by positivity))
        · push Not at hc
          filter_upwards [(tendsto_order.mp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2
            (a₁ - 2 * α₀) hc] with n hn
          exact ne_of_lt hn
      filter_upwards [hne] with n hn
      have hfac : a₂ - a₁ * α n + α n ^ 2 =
          (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1) - (a₁ - 2 * α₀)) := by
        dsimp [α]; linear_combination hDt
      rw [hfac]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hn)
    set F : ℕ → ℝ → ℝ := fun n ω ↦
      (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α n ^ 2))
    set f : ℝ → ℝ := fun ω ↦
      (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2))
    have hLHS_lim : Tendsto (fun n : ℕ ↦ ∫ ω : ℝ, F n ω) atTop (𝓝 (∫ ω : ℝ, f ω)) := by
      refine tendsto_integral_of_dominated_convergence f
        (fun n ↦ ?_) (integrable_lorentz3 ha₁ ha₂ hα₀ r) (fun n ↦ ?_) ?_
      · refine (Continuous.div (by fun_prop)
          (Continuous.mul (by unfold lorentzDenom2; fun_prop)
            ((continuous_pow 2).add (continuous_const (y := α n ^ 2))))
          fun ω ↦ mul_ne_zero (lorentzDenom2_pos ha₁ ha₂ ω).ne'
            (add_pos_of_nonneg_of_pos (sq_nonneg ω)
              (sq_pos_of_pos (hα_pos n))).ne').aestronglyMeasurable
      · filter_upwards with ω
        have hden1 : 0 < lorentzDenom2 a₁ a₂ ω := lorentzDenom2_pos ha₁ ha₂ ω
        have hden_n : 0 < ω ^ 2 + α n ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos (hα_pos n))
        have hle_α : α₀ ^ 2 ≤ α n ^ 2 := by
          have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          exact pow_le_pow_left₀ hα₀.le (by linarith) 2
        rw [Real.norm_of_nonneg (div_nonneg (by positivity) (mul_pos hden1 hden_n).le)]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hden1 (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) hden1.le)
      · filter_upwards with ω
        have hcont : ContinuousAt (fun t : ℝ ↦
            (ω ^ 2 + r ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + t ^ 2))) α₀ :=
          ContinuousAt.div continuousAt_const
            (ContinuousAt.mul continuousAt_const (by fun_prop))
            (mul_ne_zero (lorentzDenom2_pos ha₁ ha₂ ω).ne' (by positivity))
        exact hcont.tendsto.comp hα_lim
    have hRHS_lim : Tendsto (fun n : ℕ ↦
        Real.pi * (1 / (a₁ * (a₂ + a₁ * α n + α n ^ 2)) +
          r ^ 2 / (α n * a₂ * (a₂ + a₁ * α n + α n ^ 2)) +
          r ^ 2 / (a₁ * a₂ * (a₂ + a₁ * α n + α n ^ 2)))) atTop
        (𝓝 (Real.pi * (1 / (a₁ * (a₂ + a₁ * α₀ + α₀ ^ 2)) +
          r ^ 2 / (α₀ * a₂ * (a₂ + a₁ * α₀ + α₀ ^ 2)) +
          r ^ 2 / (a₁ * a₂ * (a₂ + a₁ * α₀ + α₀ ^ 2))))) := by
      have hD₀ : a₂ + a₁ * α₀ + α₀ ^ 2 ≠ 0 := (by positivity : 0 < a₂ + a₁ * α₀ + α₀ ^ 2).ne'
      have hcont : ContinuousAt (fun t : ℝ ↦
          Real.pi * (1 / (a₁ * (a₂ + a₁ * t + t ^ 2)) +
            r ^ 2 / (t * a₂ * (a₂ + a₁ * t + t ^ 2)) +
            r ^ 2 / (a₁ * a₂ * (a₂ + a₁ * t + t ^ 2)))) α₀ := by
        refine ContinuousAt.mul continuousAt_const ?_
        refine ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (mul_ne_zero ha₁.ne' hD₀)
        · exact ContinuousAt.div continuousAt_const (by fun_prop)
            (mul_ne_zero (mul_ne_zero hα₀.ne' ha₂.ne') hD₀)
        · exact ContinuousAt.div continuousAt_const (by fun_prop)
            (mul_ne_zero (mul_ne_zero ha₁.ne' ha₂.ne') hD₀)
      exact hcont.tendsto.comp hα_lim
    have hev : (fun n : ℕ ↦ ∫ ω : ℝ, F n ω) =ᶠ[atTop] fun n : ℕ ↦
        Real.pi * (1 / (a₁ * (a₂ + a₁ * α n + α n ^ 2)) +
          r ^ 2 / (α n * a₂ * (a₂ + a₁ * α n + α n ^ 2)) +
          r ^ 2 / (a₁ * a₂ * (a₂ + a₁ * α n + α n ^ 2))) := by
      filter_upwards [hDt_ev] with n hn
      exact integral_lorentz3_of_ne ha₁ ha₂ (hα_pos n) hn r
    exact tendsto_nhds_unique (hLHS_lim.congr' hev) hRHS_lim

/-- Exact closed-form $H_2$ variance identity for `nosLinearOutputVar` on the full Hurwitz
stability region ($T_i = \bar d - (a + \mu) < 0$, $\Delta_i = ab - \bar d(a + \mu) > 0$,
$\tau_s > 0$): letting $a_1 = -T_i > 0$, $a_2 = \Delta_i > 0$, $\alpha_0 = 1/\tau_s > 0$,
$r = a + \mu$, and $D = a_2 + a_1 \alpha_0 + \alpha_0^2$,
$$\sigma_v^2 = \frac{\nu m_2}{2}\left(\frac{1}{a_1 D} + \frac{r^2}{\alpha_0 a_2 D} +
\frac{r^2}{a_1 a_2 D}\right).$$ -/
theorem nosLinearOutputVar_eq_closedForm {dBar a b μ ν m2 τs : ℝ}
    (hT : nosNodeTrace dBar a μ < 0) (hΔ : 0 < nosNodeDet dBar a b μ) (hτ : 0 < τs) :
    nosLinearOutputVar dBar a b μ ν m2 τs =
      (ν * m2 / 2) *
        (1 / ((-nosNodeTrace dBar a μ) *
            (nosNodeDet dBar a b μ + (-nosNodeTrace dBar a μ) * (1 / τs) + (1 / τs) ^ 2)) +
          (a + μ) ^ 2 / ((1 / τs) * nosNodeDet dBar a b μ *
            (nosNodeDet dBar a b μ + (-nosNodeTrace dBar a μ) * (1 / τs) + (1 / τs) ^ 2)) +
          (a + μ) ^ 2 / ((-nosNodeTrace dBar a μ) * nosNodeDet dBar a b μ *
            (nosNodeDet dBar a b μ + (-nosNodeTrace dBar a μ) * (1 / τs) + (1 / τs) ^ 2))) := by
  set a₁ : ℝ := -nosNodeTrace dBar a μ
  set a₂ : ℝ := nosNodeDet dBar a b μ
  set α₀ : ℝ := 1 / τs
  have ha₁ : 0 < a₁ := neg_pos.mpr hT
  have hα₀ : 0 < α₀ := one_div_pos.mpr hτ
  have heq : (fun ω : ℝ ↦
      ‖nosTransferV dBar a b μ (Complex.I * (ω : ℂ))‖ ^ 2 * shotPsdRepaired ν m2 τs ω) =
      fun ω ↦ (ν * m2) *
        ((ω ^ 2 + (a + μ) ^ 2) / (lorentzDenom2 a₁ a₂ ω * (ω ^ 2 + α₀ ^ 2))) := by
    ext ω
    rw [norm_sq_nosTransferV_imag, shotPsdRepaired_eq]
    have hτ0 : τs ≠ 0 := hτ.ne'
    have hden1 : lorentzDenom2 a₁ a₂ ω ≠ 0 := (lorentzDenom2_pos ha₁ hΔ ω).ne'
    have hden2 : 1 + ω ^ 2 * τs ^ 2 ≠ 0 := by positivity
    have hden3 : ω ^ 2 + α₀ ^ 2 ≠ 0 := by positivity
    have ha₁_sq : a₁ ^ 2 = (nosNodeTrace dBar a μ) ^ 2 := by dsimp [a₁]; ring
    dsimp [lorentzDenom2, a₂, α₀] at hden1 hden3 ⊢
    rw [ha₁_sq]
    field_simp
    ring
  rw [nosLinearOutputVar_eq, heq, integral_const_mul, integral_lorentz3 ha₁ hΔ hα₀ (a + μ)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hD0 : a₂ + a₁ * α₀ + α₀ ^ 2 ≠ 0 := (by positivity : 0 < a₂ + a₁ * α₀ + α₀ ^ 2).ne'
  field_simp [hpi, ha₁.ne', hΔ.ne', hα₀.ne', hD0]

/-- Strict monotonicity of the linearised output variance $\sigma_v^2$ with respect to effective
damping $\bar d$ across the full Hurwitz stability region: reducing $\bar d_2 < \bar d_1$ (with
$T_1 = \bar d_1 - (a + \mu) < 0$, $a + \mu > 0$, $\Delta_1 > 0$, and $\nu, m_2, \tau_s > 0$)
strictly reduces $\sigma_v^2$. -/
theorem nosLinearOutputVar_lt_of_dBar_lt {dBar₁ dBar₂ a b μ ν m2 τs : ℝ}
    (hd : dBar₂ < dBar₁) (hT₁ : nosNodeTrace dBar₁ a μ < 0) (haμ : 0 < a + μ)
    (hΔ₁ : 0 < nosNodeDet dBar₁ a b μ) (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    nosLinearOutputVar dBar₂ a b μ ν m2 τs < nosLinearOutputVar dBar₁ a b μ ν m2 τs := by
  have hT_lt : nosNodeTrace dBar₂ a μ < nosNodeTrace dBar₁ a μ := by
    rw [nosNodeTrace_eq, nosNodeTrace_eq]; linarith
  have hT₂ : nosNodeTrace dBar₂ a μ < 0 := lt_trans hT_lt hT₁
  have hΔ_lt : nosNodeDet dBar₁ a b μ < nosNodeDet dBar₂ a b μ := by
    rw [nosNodeDet_eq, nosNodeDet_eq]; nlinarith
  have hΔ₂ : 0 < nosNodeDet dBar₂ a b μ := lt_trans hΔ₁ hΔ_lt
  rw [nosLinearOutputVar_eq_closedForm hT₁ hΔ₁ hτ, nosLinearOutputVar_eq_closedForm hT₂ hΔ₂ hτ]
  set a₁₁ : ℝ := -nosNodeTrace dBar₁ a μ
  set a₁₂ : ℝ := -nosNodeTrace dBar₂ a μ
  set a₂₁ : ℝ := nosNodeDet dBar₁ a b μ
  set a₂₂ : ℝ := nosNodeDet dBar₂ a b μ
  set α₀ : ℝ := 1 / τs
  set D₁ : ℝ := a₂₁ + a₁₁ * α₀ + α₀ ^ 2
  set D₂ : ℝ := a₂₂ + a₁₂ * α₀ + α₀ ^ 2
  have ha₁₁ : 0 < a₁₁ := neg_pos.mpr hT₁
  have ha₁_lt : a₁₁ < a₁₂ := neg_lt_neg hT_lt
  have hα₀ : 0 < α₀ := one_div_pos.mpr hτ
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hD_lt : D₁ < D₂ := by
    dsimp [D₁, D₂]
    nlinarith
  have hterm1 : 1 / (a₁₂ * D₂) < 1 / (a₁₁ * D₁) :=
    div_lt_div_of_pos_left zero_lt_one (mul_pos ha₁₁ hD₁) (mul_lt_mul'' ha₁_lt hD_lt ha₁₁.le hD₁.le)
  have hterm2 : (a + μ) ^ 2 / (α₀ * a₂₂ * D₂) < (a + μ) ^ 2 / (α₀ * a₂₁ * D₁) :=
    div_lt_div_of_pos_left (sq_pos_of_pos haμ) (mul_pos (mul_pos hα₀ hΔ₁) hD₁)
      (mul_lt_mul'' (mul_lt_mul_of_pos_left hΔ_lt hα₀) hD_lt (mul_pos hα₀ hΔ₁).le hD₁.le)
  have hterm3 : (a + μ) ^ 2 / (a₁₂ * a₂₂ * D₂) < (a + μ) ^ 2 / (a₁₁ * a₂₁ * D₁) :=
    div_lt_div_of_pos_left (sq_pos_of_pos haμ) (mul_pos (mul_pos ha₁₁ hΔ₁) hD₁)
      (mul_lt_mul'' (mul_lt_mul'' ha₁_lt hΔ_lt ha₁₁.le hΔ₁.le) hD_lt
        (mul_pos ha₁₁ hΔ₁).le hD₁.le)
  exact mul_lt_mul_of_pos_left (add_lt_add (add_lt_add hterm1 hterm2) hterm3) (by positivity)

/-- Increasing service rate $\lambda_1 < \lambda_2$ strictly decreases the linearised output
variance $\sigma_v^2$ on the full Hurwitz region ($T_1 < 0 < \Delta_1$, $a + \mu > 0$,
$\nu, m_2, \tau_s > 0$). -/
theorem nosLinearOutputVar_nosDamping_lt_of_lam_lt {fDeriv β lam₁ lam₂ χ a b μ ν m2 τs : ℝ}
    (hlam : lam₁ < lam₂) (hT₁ : nosNodeTrace (nosDamping fDeriv β lam₁ χ) a μ < 0)
    (haμ : 0 < a + μ) (hΔ₁ : 0 < nosNodeDet (nosDamping fDeriv β lam₁ χ) a b μ)
    (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    nosLinearOutputVar (nosDamping fDeriv β lam₂ χ) a b μ ν m2 τs <
      nosLinearOutputVar (nosDamping fDeriv β lam₁ χ) a b μ ν m2 τs :=
  nosLinearOutputVar_lt_of_dBar_lt
    (by rw [nosDamping_eq, nosDamping_eq]; linarith) hT₁ haμ hΔ₁ hν hm2 hτ

/-- Increasing subthreshold damping $\chi_1 < \chi_2$ strictly decreases the linearised output
variance $\sigma_v^2$ on the full Hurwitz region ($T_1 < 0 < \Delta_1$, $a + \mu > 0$,
$\nu, m_2, \tau_s > 0$). -/
theorem nosLinearOutputVar_nosDamping_lt_of_chi_lt {fDeriv β lam χ₁ χ₂ a b μ ν m2 τs : ℝ}
    (hχ : χ₁ < χ₂) (hT₁ : nosNodeTrace (nosDamping fDeriv β lam χ₁) a μ < 0)
    (haμ : 0 < a + μ) (hΔ₁ : 0 < nosNodeDet (nosDamping fDeriv β lam χ₁) a b μ)
    (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    nosLinearOutputVar (nosDamping fDeriv β lam χ₂) a b μ ν m2 τs <
      nosLinearOutputVar (nosDamping fDeriv β lam χ₁) a b μ ν m2 τs :=
  nosLinearOutputVar_lt_of_dBar_lt
    (by rw [nosDamping_eq, nosDamping_eq]; linarith) hT₁ haμ hΔ₁ hν hm2 hτ

/-- Increasing saturation parameter $\kappa_1 < \kappa_2$ ($\kappa_1 \ge 0$) at $v^* > 0$,
$\alpha > 0$ strictly decreases the linearised output variance $\sigma_v^2$ on the full Hurwitz
region ($T_1 < 0 < \Delta_1$, $a + \mu > 0$, $\nu, m_2, \tau_s > 0$). -/
theorem nosLinearOutputVar_nosDamping_lt_of_kappa_lt
    {α κ₁ κ₂ vStar β lam χ a b μ ν m2 τs : ℝ}
    (hα : 0 < α) (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (hv : 0 < vStar)
    (hT₁ : nosNodeTrace (nosDamping (fSatDeriv α κ₁ vStar) β lam χ) a μ < 0)
    (haμ : 0 < a + μ)
    (hΔ₁ : 0 < nosNodeDet (nosDamping (fSatDeriv α κ₁ vStar) β lam χ) a b μ)
    (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    nosLinearOutputVar (nosDamping (fSatDeriv α κ₂ vStar) β lam χ) a b μ ν m2 τs <
      nosLinearOutputVar (nosDamping (fSatDeriv α κ₁ vStar) β lam χ) a b μ ν m2 τs := by
  have hf : fSatDeriv α κ₂ vStar < fSatDeriv α κ₁ vStar := by
    rw [fSatDeriv_eq, fSatDeriv_eq]
    have hnum : 0 < 2 * α * vStar := by positivity
    have hv2 : 0 < vStar ^ 2 := sq_pos_of_pos hv
    have h1 : 0 < 1 + κ₁ * vStar ^ 2 := by positivity
    have h12 : 1 + κ₁ * vStar ^ 2 < 1 + κ₂ * vStar ^ 2 := by nlinarith
    have hsq1 : 0 < (1 + κ₁ * vStar ^ 2) ^ 2 := sq_pos_of_pos h1
    have hsq12 : (1 + κ₁ * vStar ^ 2) ^ 2 < (1 + κ₂ * vStar ^ 2) ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hnum hsq1 hsq12
  exact nosLinearOutputVar_lt_of_dBar_lt
    (by rw [nosDamping_eq, nosDamping_eq]; linarith) hT₁ haμ hΔ₁ hν hm2 hτ

/-- Near-margin blowup of linearised output variance: $\sigma_v^2 \to +\infty$ as effective
damping $\bar d$ approaches the Hurwitz stability boundary $\min(a + \mu,\, ab/(a + \mu))$ from
below ($a + \mu > 0$, $\nu, m_2, \tau_s > 0$). -/
theorem tendsto_nosLinearOutputVar_atTop {a b μ ν m2 τs : ℝ}
    (haμ : 0 < a + μ) (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    Tendsto (fun dBar : ℝ ↦ nosLinearOutputVar dBar a b μ ν m2 τs)
      (𝓝[<] min (a + μ) (a * b / (a + μ))) atTop := by
  set c : ℝ := min (a + μ) (a * b / (a + μ))
  set α₀ : ℝ := 1 / τs
  have hα₀ : 0 < α₀ := one_div_pos.mpr hτ
  set Dmax : ℝ :=
    (a * b - (c - 1) * (a + μ)) + ((a + μ) - (c - 1)) * α₀ + α₀ ^ 2
  have hc_le1 : c ≤ a + μ := min_le_left _ _
  have hc_le2 : c ≤ a * b / (a + μ) := min_le_right _ _
  have hDmax : 0 < Dmax := by
    have h1 : 0 < a * b - (c - 1) * (a + μ) := by
      have : c * (a + μ) ≤ a * b := (le_div_iff₀ haμ).mp hc_le2
      nlinarith
    have h2 : 0 < (a + μ) - (c - 1) := by linarith
    dsimp [Dmax]
    positivity
  set k : ℝ := (ν * m2 / 2) * (min 1 ((a + μ) / α₀) / Dmax)
  have hk : 0 < k := by
    have hm : 0 < min 1 ((a + μ) / α₀) := lt_min zero_lt_one (div_pos haμ hα₀)
    dsimp [k]; positivity
  have hsub_gt : Tendsto (fun dBar : ℝ ↦ c - dBar) (𝓝[<] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun dBar : ℝ ↦ c - dBar) c := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with dBar (hd : dBar < c)
      exact sub_pos.mpr hd
  have hlim : Tendsto (fun dBar : ℝ ↦ k * (c - dBar)⁻¹) (𝓝[<] c) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub_gt).const_mul_atTop hk
  refine tendsto_atTop_mono' _ ?_ hlim
  have hIoo : Set.Ioo (c - 1) c ∈ 𝓝[<] c :=
    Ioo_mem_nhdsLT (by linarith : c - 1 < c)
  filter_upwards [hIoo] with dBar ⟨hd_lo, hd_hi⟩
  have hT : nosNodeTrace dBar a μ < 0 := by
    rw [nosNodeTrace_eq]; linarith
  have hΔ : 0 < nosNodeDet dBar a b μ := by
    rw [nosNodeDet_eq]
    have hlt : dBar * (a + μ) < c * (a + μ) := mul_lt_mul_of_pos_right hd_hi haμ
    have hle : c * (a + μ) ≤ a * b := (le_div_iff₀ haμ).mp hc_le2
    linarith
  rw [nosLinearOutputVar_eq_closedForm hT hΔ hτ]
  set a₁ : ℝ := -nosNodeTrace dBar a μ
  set a₂ : ℝ := nosNodeDet dBar a b μ
  set D : ℝ := a₂ + a₁ * α₀ + α₀ ^ 2
  have ha₁ : 0 < a₁ := neg_pos.mpr hT
  have hD : 0 < D := by dsimp [D]; positivity
  have hD_le : D ≤ Dmax := by
    dsimp [D, Dmax, a₁, a₂]; rw [nosNodeDet_eq, nosNodeTrace_eq]; nlinarith
  have hcd_pos : 0 < c - dBar := sub_pos.mpr hd_hi
  have hcore : min 1 ((a + μ) / α₀) * (c - dBar)⁻¹ ≤
      1 / a₁ + (a + μ) ^ 2 / (α₀ * a₂) := by
    rcases le_total (a + μ) (a * b / (a + μ)) with hle | hle
    · have hc_eq : c = a + μ := min_eq_left hle
      have ha₁_eq : a₁ = c - dBar := by dsimp [a₁]; rw [nosNodeTrace_eq, hc_eq]; ring
      have h1 : min 1 ((a + μ) / α₀) * (c - dBar)⁻¹ ≤ 1 / a₁ := by
        rw [ha₁_eq, one_div]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hcd_pos.le) (min_le_left _ _)
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have hc_eq : c = a * b / (a + μ) := min_eq_right hle
      have ha₂_eq : a₂ = (a + μ) * (c - dBar) := by
        have haμ0 : a + μ ≠ 0 := haμ.ne'
        dsimp [a₂]; rw [nosNodeDet_eq, hc_eq]; field_simp
      have h2 : min 1 ((a + μ) / α₀) * (c - dBar)⁻¹ ≤ (a + μ) ^ 2 / (α₀ * a₂) := by
        have hstep : ((a + μ) / α₀) * (c - dBar)⁻¹ = (a + μ) ^ 2 / (α₀ * a₂) := by
          rw [ha₂_eq]; have haμ0 : a + μ ≠ 0 := haμ.ne'; field_simp
        rw [← hstep]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hcd_pos.le)
      exact h2.trans (le_add_of_nonneg_left (by positivity))
  have hdivD : (min 1 ((a + μ) / α₀) / Dmax) * (c - dBar)⁻¹ ≤
      1 / (a₁ * D) + (a + μ) ^ 2 / (α₀ * a₂ * D) := by
    have h1 : (min 1 ((a + μ) / α₀) / Dmax) * (c - dBar)⁻¹ =
        (min 1 ((a + μ) / α₀) * (c - dBar)⁻¹) / Dmax := by ring
    have h2 : 1 / (a₁ * D) + (a + μ) ^ 2 / (α₀ * a₂ * D) =
        (1 / a₁ + (a + μ) ^ 2 / (α₀ * a₂)) / D := by
      rw [add_div, div_div, div_div]
    rw [h1, h2]
    exact div_le_div₀ (by positivity) hcore hD hD_le
  have hsum_le : (min 1 ((a + μ) / α₀) / Dmax) * (c - dBar)⁻¹ ≤
      1 / (a₁ * D) + (a + μ) ^ 2 / (α₀ * a₂ * D) + (a + μ) ^ 2 / (a₁ * a₂ * D) :=
    hdivD.trans (le_add_of_nonneg_right (by positivity))
  calc k * (c - dBar)⁻¹
      = (ν * m2 / 2) * ((min 1 ((a + μ) / α₀) / Dmax) * (c - dBar)⁻¹) := by dsimp [k]; ring
    _ ≤ (ν * m2 / 2) *
          (1 / (a₁ * D) + (a + μ) ^ 2 / (α₀ * a₂ * D) + (a + μ) ^ 2 / (a₁ * a₂ * D)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Near-margin blowup of linearised output variance as $b$ approaches $(a + \mu)\bar d / a$
from above ($ab \downarrow (a + \mu)\bar d$ in `references.tex:1119`), for $a > 0$, $a + \mu > 0$,
$T_i < 0$, and $\nu, m_2, \tau_s > 0$. -/
theorem tendsto_nosLinearOutputVar_b_atTop {dBar a μ ν m2 τs : ℝ}
    (ha : 0 < a) (haμ : 0 < a + μ) (hT : nosNodeTrace dBar a μ < 0)
    (hν : 0 < ν) (hm2 : 0 < m2) (hτ : 0 < τs) :
    Tendsto (fun b : ℝ ↦ nosLinearOutputVar dBar a b μ ν m2 τs)
      (𝓝[>] ((a + μ) * dBar / a)) atTop := by
  set b₀ : ℝ := (a + μ) * dBar / a
  set a₁ : ℝ := -nosNodeTrace dBar a μ
  set α₀ : ℝ := 1 / τs
  have ha₁ : 0 < a₁ := neg_pos.mpr hT
  have hα₀ : 0 < α₀ := one_div_pos.mpr hτ
  set Dmax : ℝ := a * 1 + a₁ * α₀ + α₀ ^ 2
  have hDmax : 0 < Dmax := by dsimp [Dmax]; positivity
  set k : ℝ := (ν * m2 / 2) * ((a + μ) ^ 2 / (α₀ * a * Dmax))
  have hk : 0 < k := by dsimp [k]; positivity
  have hsub_gt : Tendsto (fun b : ℝ ↦ b - b₀) (𝓝[>] b₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun b : ℝ ↦ b - b₀) b₀ := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with b (hb : b₀ < b)
      exact sub_pos.mpr hb
  have hlim : Tendsto (fun b : ℝ ↦ k * (b - b₀)⁻¹) (𝓝[>] b₀) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub_gt).const_mul_atTop hk
  refine tendsto_atTop_mono' _ ?_ hlim
  have hIoo : Set.Ioo b₀ (b₀ + 1) ∈ 𝓝[>] b₀ :=
    Ioo_mem_nhdsGT (by linarith : b₀ < b₀ + 1)
  filter_upwards [hIoo] with b ⟨hb_lo, hb_hi⟩
  have hΔ_eq : nosNodeDet dBar a b μ = a * (b - b₀) := by
    rw [nosNodeDet_eq]; dsimp [b₀]; have ha0 : a ≠ 0 := ha.ne'; field_simp
  have hΔ : 0 < nosNodeDet dBar a b μ := hΔ_eq ▸ mul_pos ha (sub_pos.mpr hb_lo)
  rw [nosLinearOutputVar_eq_closedForm hT hΔ hτ]
  set a₂ : ℝ := nosNodeDet dBar a b μ
  set D : ℝ := a₂ + a₁ * α₀ + α₀ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hD_le : D ≤ Dmax := by
    dsimp [D, Dmax]; rw [hΔ_eq]; nlinarith [show b - b₀ < 1 by linarith]
  have hterm2 : k * (b - b₀)⁻¹ ≤
      (ν * m2 / 2) * ((a + μ) ^ 2 / (α₀ * a₂ * D)) := by
    have hkeq : k * (b - b₀)⁻¹ = (ν * m2 / 2) * ((a + μ) ^ 2 / (α₀ * a₂ * Dmax)) := by
      dsimp [k]; rw [hΔ_eq]; have ha0 : a ≠ 0 := ha.ne'; field_simp
    rw [hkeq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (mul_pos hα₀ hΔ) hD)
      (mul_le_mul_of_nonneg_left hD_le (mul_pos hα₀ hΔ).le)
  have hfull : (ν * m2 / 2) * ((a + μ) ^ 2 / (α₀ * a₂ * D)) ≤
      (ν * m2 / 2) *
        (1 / (a₁ * D) + (a + μ) ^ 2 / (α₀ * a₂ * D) + (a + μ) ^ 2 / (a₁ * a₂ * D)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [show 0 ≤ 1 / (a₁ * D) by positivity,
      show 0 ≤ (a + μ) ^ 2 / (a₁ * a₂ * D) by positivity]
  exact hterm2.trans hfull

/-! ### Truncated continuous Pareto distribution and maximum-likelihood estimation -/

/-- Truncated continuous Pareto cumulative distribution function with threshold $x_{\min}$ and
power-law tail exponent $\alpha$, defined via canonical `ProbabilityTheory.cdf` and
`ProbabilityTheory.paretoMeasure xMin (α - 1)`. -/
noncomputable def paretoTailCdf (xMin α x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure xMin (α - 1)) x

theorem paretoTailCdf_eq_cdf (xMin α x : ℝ) :
    paretoTailCdf xMin α x =
      ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure xMin (α - 1)) x := by rfl

/-- Below the truncation threshold $x < x_{\min}$, `paretoTailCdf` vanishes ($x_{\min} > 0$,
$\alpha > 1$). -/
theorem paretoTailCdf_of_lt {xMin α x : ℝ} (hxMin : 0 < xMin) (hα : 1 < α) (hx : x < xMin) :
    paretoTailCdf xMin α x = 0 := by
  rw [paretoTailCdf_eq_cdf, TauCeti.Probability.cdf_paretoMeasure_eq hxMin (sub_pos.mpr hα) x,
    ite_eq_left hx]

/-- Above the truncation threshold $x \ge x_{\min}$, `paretoTailCdf` equals the paper's power-law
tail formula $1 - (x / x_{\min})^{1 - \alpha}$ ($x_{\min} > 0$, $\alpha > 1$). -/
theorem paretoTailCdf_of_le {xMin α x : ℝ} (hxMin : 0 < xMin) (hα : 1 < α) (hx : xMin ≤ x) :
    paretoTailCdf xMin α x = 1 - (x / xMin) ^ (1 - α) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hxMin hx
  have hq_nn : 0 ≤ x / xMin := div_nonneg hx_pos.le hxMin.le
  rw [paretoTailCdf_eq_cdf, TauCeti.Probability.cdf_paretoMeasure_eq hxMin (sub_pos.mpr hα) x,
    ite_eq_right (not_lt.mpr hx)]
  have hrpow : (xMin / x) ^ (α - 1) = (x / xMin) ^ (1 - α) := by
    rw [show xMin / x = (x / xMin)⁻¹ by rw [inv_div], Real.inv_rpow hq_nn, ← Real.rpow_neg hq_nn]
    congr 1; ring
  rw [hrpow]

/-- Canonical `paretoPDFReal xMin (α - 1) x` agrees with the truncated power-law density
$\frac{\alpha - 1}{x_{\min}} (x / x_{\min})^{-\alpha}$ for $x \ge x_{\min} > 0$. -/
theorem paretoPDFReal_eq_of_le {xMin x : ℝ} (hxMin : 0 < xMin) (hx : xMin ≤ x) (α : ℝ) :
    ProbabilityTheory.paretoPDFReal xMin (α - 1) x = ((α - 1) / xMin) * (x / xMin) ^ (-α) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hxMin hx
  unfold ProbabilityTheory.paretoPDFReal
  rw [ite_eq_left hx, show -((α - 1) + 1) = -α by ring, Real.div_rpow hx_pos.le hxMin.le (-α),
    Real.rpow_neg hxMin.le, div_inv_eq_mul,
    show α - 1 = α + (-1 : ℝ) by ring, Real.rpow_add hxMin, Real.rpow_neg_one]
  ring

/-- Truncated continuous Pareto log-likelihood $\ell(\alpha)$. -/
noncomputable def paretoLogLikelihood {n : ℕ} (xMin : ℝ) (x : Fin n → ℝ) (α : ℝ) : ℝ :=
  (n : ℝ) * Real.log (α - 1) - (n : ℝ) * Real.log xMin - α * ∑ i : Fin n, Real.log (x i / xMin)
theorem paretoLogLikelihood_eq {n : ℕ} (xMin : ℝ) (x : Fin n → ℝ) (α : ℝ) :
    paretoLogLikelihood xMin x α = (n : ℝ) * Real.log (α - 1) - (n : ℝ) * Real.log xMin -
      α * ∑ i : Fin n, Real.log (x i / xMin) := by rfl

/-- Continuous-tail power-law MLE $\hat\alpha = 1 + n / \sum_{i=1}^n \log(x_i / x_{\min})$. -/
noncomputable def paretoMle {n : ℕ} (xMin : ℝ) (x : Fin n → ℝ) : ℝ :=
  1 + (n : ℝ) / ∑ i : Fin n, Real.log (x i / xMin)
theorem paretoMle_eq {n : ℕ} (xMin : ℝ) (x : Fin n → ℝ) :
    paretoMle xMin x = 1 + (n : ℝ) / ∑ i : Fin n, Real.log (x i / xMin) := by rfl

/-- Boundary condition $F(x_{\min}) = 0$ for $x_{\min} > 0$ and $\alpha > 1$. -/
theorem paretoTailCdf_self {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 1 < α) :
    paretoTailCdf xMin α xMin = 0 := by
  rw [paretoTailCdf_of_le hxMin hα le_rfl, div_self hxMin.ne', Real.one_rpow, sub_self]

/-- Range bounds $0 \le F(x) < 1$ on $[x_{\min}, \infty)$ for $x_{\min} > 0$ and $\alpha > 1$. -/
theorem paretoTailCdf_nonneg_and_lt_one {xMin α x : ℝ} (hxMin : 0 < xMin) (hα : 1 < α)
    (hx : xMin ≤ x) : 0 ≤ paretoTailCdf xMin α x ∧ paretoTailCdf xMin α x < 1 := by
  rw [paretoTailCdf_of_le hxMin hα hx]
  have h1le : 1 ≤ x / xMin := (one_le_div hxMin).mpr hx
  have hle := Real.rpow_le_one_of_one_le_of_nonpos h1le (by linarith : 1 - α ≤ 0)
  have hpos := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one h1le) (1 - α)
  constructor <;> linarith

/-- Upper-tail limit $\lim_{x \to +\infty} F(x) = 1$ for $x_{\min} > 0$ and $\alpha > 1$. -/
theorem tendsto_paretoTailCdf_atTop {xMin α : ℝ} (hxMin : 0 < xMin) (hα : 1 < α) :
    Tendsto (paretoTailCdf xMin α) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 - (x / xMin) ^ (-(α - 1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp (Tendsto.atTop_div_const hxMin tendsto_id))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop xMin] with x hx
  rw [paretoTailCdf_of_le hxMin hα hx, show -(α - 1) = 1 - α by ring]

/-- Interior Pareto density derivative `HasDerivAt (paretoTailCdf xMin α) (paretoPDFReal ...)`
on $(x_{\min}, \infty)$ for $x_{\min} > 0$ and $\alpha > 1$. -/
theorem hasDerivAt_paretoTailCdf {xMin α x : ℝ} (hxMin : 0 < xMin) (hα : 1 < α) (hx : xMin < x) :
    HasDerivAt (paretoTailCdf xMin α) (ProbabilityTheory.paretoPDFReal xMin (α - 1) x) x := by
  have hq_pos : 0 < x / xMin := div_pos (lt_trans hxMin hx) hxMin
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / xMin) (1 / xMin) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const xMin
  have hbase : HasDerivAt (fun y : ℝ ↦ 1 - (y / xMin) ^ (1 - α))
      (((α - 1) / xMin) * (x / xMin) ^ (-α)) x := by
    refine (((Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hq_pos.ne')).comp x hdiv).const_sub
      1).congr_deriv ?_
    rw [show 1 - α - 1 = -α by ring]; ring
  rw [paretoPDFReal_eq_of_le hxMin hx.le α]
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact paretoTailCdf_of_le hxMin hα (le_of_lt hy)

/-- Derivation of `paretoLogLikelihood` as the sum of log-densities of canonical
`ProbabilityTheory.paretoPDFReal xMin (α - 1)` for truncated tail samples $x_i \ge x_{\min}$. -/
theorem sum_log_paretoPDFReal_eq_paretoLogLikelihood {n : ℕ} {xMin α : ℝ} {x : Fin n → ℝ}
    (hxMin : 0 < xMin) (hα : 1 < α) (hx : ∀ i : Fin n, xMin ≤ x i) :
    (∑ i : Fin n, Real.log (ProbabilityTheory.paretoPDFReal xMin (α - 1) (x i))) =
      paretoLogLikelihood xMin x α := by
  have hterm : ∀ i : Fin n,
      Real.log (ProbabilityTheory.paretoPDFReal xMin (α - 1) (x i)) =
        (Real.log (α - 1) - Real.log xMin) + -(α * Real.log (x i / xMin)) := fun i ↦ by
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hqi : 0 < x i / xMin := div_pos (lt_of_lt_of_le hxMin (hx i)) hxMin
    rw [paretoPDFReal_eq_of_le hxMin (hx i) α,
      Real.log_mul (div_pos hα1 hxMin).ne' (Real.rpow_pos_of_pos hqi (-α)).ne',
      Real.log_div hα1.ne' hxMin.ne', Real.log_rpow hqi]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, paretoLogLikelihood_eq]; ring

/-- Unique global maximum-likelihood theorem on $(1, \infty)$: $\hat\alpha > 1$,
$\ell(\alpha) \le \ell(\hat\alpha)$ for all $\alpha > 1$, with equality iff
$\alpha = \hat\alpha$. -/
theorem paretoLogLikelihood_eq_paretoMle_iff {n : ℕ} (xMin : ℝ) {x : Fin n → ℝ}
    (hn : 0 < n) (hsum : 0 < ∑ i : Fin n, Real.log (x i / xMin)) :
    1 < paretoMle xMin x ∧ (∀ α : ℝ, 1 < α →
      paretoLogLikelihood xMin x α ≤ paretoLogLikelihood xMin x (paretoMle xMin x) ∧
        (paretoLogLikelihood xMin x α = paretoLogLikelihood xMin x (paretoMle xMin x) ↔
          α = paretoMle xMin x)) := by
  have hmle_sub : paretoMle xMin x - 1 = (n : ℝ) / ∑ i : Fin n, Real.log (x i / xMin) := by
    rw [paretoMle_eq]; ring
  have hmle_pos : 0 < paretoMle xMin x - 1 := hmle_sub ▸ div_pos (Nat.cast_pos.mpr hn) hsum
  refine ⟨by linarith, fun α hα ↦ ?_⟩
  have hdiff : paretoLogLikelihood xMin x α - paretoLogLikelihood xMin x (paretoMle xMin x) =
      (n : ℝ) * (Real.log ((α - 1) / (paretoMle xMin x - 1)) -
        ((α - 1) / (paretoMle xMin x - 1) - 1)) := by
    rw [paretoLogLikelihood_eq, paretoLogLikelihood_eq,
      Real.log_div (sub_pos.mpr hα).ne' hmle_pos.ne', hmle_sub, paretoMle_eq]
    set S := ∑ i : Fin n, Real.log (x i / xMin)
    have hS_ne : S ≠ 0 := hsum.ne'; field_simp; ring
  have ht_pos : 0 < (α - 1) / (paretoMle xMin x - 1) := div_pos (sub_pos.mpr hα) hmle_pos
  have hle : paretoLogLikelihood xMin x α ≤ paretoLogLikelihood xMin x (paretoMle xMin x) := by
    have hnp : paretoLogLikelihood xMin x α - paretoLogLikelihood xMin x (paretoMle xMin x) ≤ 0 :=
      hdiff ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
        (by linarith [Real.log_le_sub_one_of_pos ht_pos])
    linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩; by_contra hne
  have ht_ne : (α - 1) / (paretoMle xMin x - 1) ≠ 1 := fun ht1 ↦
    hne (by linarith [(div_eq_one_iff_eq hmle_pos.ne').mp ht1])
  have hneg : paretoLogLikelihood xMin x α - paretoLogLikelihood xMin x (paretoMle xMin x) < 0 :=
    hdiff ▸ mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn)
      (by linarith [Real.log_lt_sub_one_of_pos ht_pos ht_ne])
  linarith

/-- Unique global MLE theorem for strict tail samples $\forall i,\, x_{\min} < x_i$. -/
theorem paretoMle_unique_max_of_forall_lt {n : ℕ} {xMin : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hxMin : 0 < xMin) (hx : ∀ i : Fin n, xMin < x i) :
    1 < paretoMle xMin x ∧ (∀ α : ℝ, 1 < α →
      paretoLogLikelihood xMin x α ≤ paretoLogLikelihood xMin x (paretoMle xMin x) ∧
        (paretoLogLikelihood xMin x α = paretoLogLikelihood xMin x (paretoMle xMin x) ↔
          α = paretoMle xMin x)) :=
  paretoLogLikelihood_eq_paretoMle_iff xMin hn
    (Finset.sum_pos (fun i _ ↦ Real.log_pos ((one_lt_div hxMin).mpr (hx i)))
      (@Finset.univ_nonempty (Fin n) _ ⟨⟨0, hn⟩⟩))

/-- Unique global maximisation of the canonical Pareto sample log-likelihood
$\sum_{i=1}^n \log \mathrm{paretoPDFReal}(x_{\min}, \alpha - 1, x_i)$ over $\alpha > 1$ at
$\hat\alpha = \mathrm{paretoMle}(x_{\min}, x)$ for strict tail samples $x_i > x_{\min} > 0$. -/
theorem paretoMle_unique_max_paretoPDFReal {n : ℕ} {xMin : ℝ} {x : Fin n → ℝ}
    (hn : 0 < n) (hxMin : 0 < xMin) (hx : ∀ i : Fin n, xMin < x i) :
    1 < paretoMle xMin x ∧ (∀ α : ℝ, 1 < α →
      (∑ i : Fin n, Real.log (ProbabilityTheory.paretoPDFReal xMin (α - 1) (x i))) ≤
        (∑ i : Fin n,
          Real.log (ProbabilityTheory.paretoPDFReal xMin (paretoMle xMin x - 1) (x i))) ∧
      ((∑ i : Fin n, Real.log (ProbabilityTheory.paretoPDFReal xMin (α - 1) (x i))) =
        (∑ i : Fin n,
          Real.log (ProbabilityTheory.paretoPDFReal xMin (paretoMle xMin x - 1) (x i))) ↔
        α = paretoMle xMin x)) := by
  obtain ⟨hmle, hmax⟩ := paretoMle_unique_max_of_forall_lt hn hxMin hx
  have hx_le : ∀ i : Fin n, xMin ≤ x i := fun i ↦ (hx i).le
  refine ⟨hmle, fun α hα ↦ ?_⟩
  rw [sum_log_paretoPDFReal_eq_paretoLogLikelihood hxMin hα hx_le,
    sum_log_paretoPDFReal_eq_paretoLogLikelihood hxMin hmle hx_le]
  exact hmax α hα

/-- Unconditional concrete witness for `paretoMle_unique_max_paretoPDFReal` with $n = 2$,
$x_{\min} = 1$, and $x = [2, 4]$. -/
theorem exists_paretoMle_unique_max_witness :
    let x : Fin 2 → ℝ := ![2, 4]
    1 < paretoMle 1 x ∧
      (∀ α : ℝ, 1 < α →
        paretoLogLikelihood 1 x α ≤ paretoLogLikelihood 1 x (paretoMle 1 x) ∧
          (paretoLogLikelihood 1 x α = paretoLogLikelihood 1 x (paretoMle 1 x) ↔
            α = paretoMle 1 x)) ∧
      (∀ α : ℝ, 1 < α →
        (∑ i : Fin 2, Real.log (ProbabilityTheory.paretoPDFReal 1 (α - 1) (x i))) ≤
          (∑ i : Fin 2,
            Real.log (ProbabilityTheory.paretoPDFReal 1 (paretoMle 1 x - 1) (x i))) ∧
        ((∑ i : Fin 2, Real.log (ProbabilityTheory.paretoPDFReal 1 (α - 1) (x i))) =
          (∑ i : Fin 2,
            Real.log (ProbabilityTheory.paretoPDFReal 1 (paretoMle 1 x - 1) (x i))) ↔
          α = paretoMle 1 x)) := by
  dsimp only
  have hx : ∀ i : Fin 2, (1 : ℝ) < (![2, 4] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have h1 := paretoMle_unique_max_of_forall_lt zero_lt_two zero_lt_one hx
  have h2 := paretoMle_unique_max_paretoPDFReal zero_lt_two zero_lt_one hx
  exact ⟨h1.1, h1.2, h2.2⟩

end Papers.arxiv_2509_23516

end
