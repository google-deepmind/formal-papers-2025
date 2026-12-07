module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_09127.ResettingProcess

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Unconditional and Conditional Mean First-Passage Times under Stochastic Resetting

This module formalizes Section 2.1 (Eqs. `(7)`, `(8)`, `(10)`, `(11)`) and Appendix A
of Pal, Dagdug, Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`).

## Main declarations

* `Papers.«arxiv-2502.09127».uncondMFPT`,
  `Papers.«arxiv-2502.09127».uncondMoment`,
  `Papers.«arxiv-2502.09127».condMFPT`,
  `Papers.«arxiv-2502.09127».condMoment`:
  unconditional and outcome-conditioned mean first-passage times and higher moments.
* `Papers.«arxiv-2502.09127».integrable_resetExitTime`,
  `Papers.«arxiv-2502.09127».integrable_exp_neg_mul_mul_resetExitTime`:
  unconditional finiteness of the resetting MFPT for all `r > 0` without moment hypotheses on
  `T₀`.
* `Papers.«arxiv-2502.09127».uncondMFPT_reset_eq`:
  Eq. `(11)`, expressing `\langle T_r \rangle` in terms of `\widetilde{T}_0(r)`.
* `Papers.«arxiv-2502.09127».uncondMFPT_reset_eq_sum`:
  Eq. `(8)`, averaging conditional MFPTs over exit outcomes.
* `Papers.«arxiv-2502.09127».hasDerivAt_uncondFPTLaplace_of_pos`,
  `Papers.«arxiv-2502.09127».hasDerivAt_condFPTLaplace_of_pos`,
  `Papers.«arxiv-2502.09127».hasDerivAt_log_uncondFPTLaplace_div_condFPTLaplace`,
  `Papers.«arxiv-2502.09127».condMFPT_reset_eq`:
  Laplace-transform derivatives and Eq. `(10)`, proved via
  Appendix A's logarithmic-derivative identity at `s = 0^+`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

section MeanFirstPassageTimes

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

/-- Unconditional mean first-passage time `\langle T_0 \rangle = \mathbb{E}[T_0]`. -/
def uncondMFPT (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) : ℝ :=
  ∫ ω, (T₀ ω : ℝ) ∂P₀

/-- Definition equation for `uncondMFPT`. -/
theorem uncondMFPT_def (P₀ : Measure Ω₀) :
    uncondMFPT P₀ = fun T₀ ↦ ∫ ω, (T₀ ω : ℝ) ∂P₀ := by
  ext T₀; rw [uncondMFPT]

/-- Evaluation equation for `uncondMFPT`. -/
@[simp]
theorem uncondMFPT_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondMFPT P₀ T₀ = ∫ ω, (T₀ ω : ℝ) ∂P₀ := by
  rw [uncondMFPT]

/-- The unconditional MFPT is nonnegative. -/
theorem uncondMFPT_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    0 ≤ uncondMFPT P₀ T₀ :=
  integral_nonneg fun ω ↦ (T₀ ω).coe_nonneg

/-- Unconditional `k`-th moment `\langle T_0^k \rangle = \mathbb{E}[T_0^k]`. -/
def uncondMoment (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) : ℝ :=
  ∫ ω, (T₀ ω : ℝ) ^ k ∂P₀

/-- Definition equation for `uncondMoment`. -/
theorem uncondMoment_def (k : ℕ) (P₀ : Measure Ω₀) :
    uncondMoment k P₀ = fun T₀ ↦ ∫ ω, (T₀ ω : ℝ) ^ k ∂P₀ := by
  ext T₀; rw [uncondMoment]

/-- Evaluation equation for `uncondMoment`. -/
@[simp]
theorem uncondMoment_apply (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondMoment k P₀ T₀ = ∫ ω, (T₀ ω : ℝ) ^ k ∂P₀ := by
  rw [uncondMoment]

/-- Every unconditional moment of a nonnegative passage time is nonnegative. -/
theorem uncondMoment_nonneg (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    0 ≤ uncondMoment k P₀ T₀ :=
  integral_nonneg fun ω ↦ pow_nonneg (T₀ ω).coe_nonneg k

/-- Zeroth unconditional moment on a probability space equals `1`. -/
theorem uncondMoment_zero (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (T₀ : Ω₀ → ℝ≥0) :
    uncondMoment 0 P₀ T₀ = 1 := by
  simp [uncondMoment_apply]

/-- First unconditional moment equals `uncondMFPT`. -/
theorem uncondMoment_one (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondMoment 1 P₀ T₀ = uncondMFPT P₀ T₀ := by
  simp [uncondMoment_apply, uncondMFPT_apply]

/-- Conditional mean first-passage time `\langle T_0^\sigma \rangle` on `O₀ = \sigma`. -/
def condMFPT (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) : ℝ :=
  ∫ ω, (T₀ ω : ℝ) ∂(P₀[|{ω | O₀ ω = σ}])

/-- Definition equation for `condMFPT`. -/
theorem condMFPT_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condMFPT P₀ T₀ O₀ = fun σ ↦ ∫ ω, (T₀ ω : ℝ) ∂(P₀[|{ω | O₀ ω = σ}]) := by
  ext σ; rw [condMFPT]

/-- Evaluation equation for `condMFPT`. -/
@[simp]
theorem condMFPT_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMFPT P₀ T₀ O₀ σ = ∫ ω, (T₀ ω : ℝ) ∂(P₀[|{ω | O₀ ω = σ}]) := by
  rw [condMFPT]

/-- The conditional MFPT is nonnegative. -/
theorem condMFPT_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    0 ≤ condMFPT P₀ T₀ O₀ σ :=
  integral_nonneg fun ω ↦ (T₀ ω).coe_nonneg

/-- Ratio expression for `condMFPT` as a set integral divided by the exit probability. -/
theorem condMFPT_eq_setIntegral_div (P₀ : Measure Ω₀)
    (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMFPT P₀ T₀ O₀ σ =
      (∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) ∂P₀) / exitProb P₀ O₀ σ := by
  rw [condMFPT_apply, exitProb_apply, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, inv_mul_eq_div]

/-- Conditional `k`-th moment `\langle (T_0^\sigma)^k \rangle` on `O₀ = \sigma`. -/
def condMoment (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) : ℝ :=
  ∫ ω, (T₀ ω : ℝ) ^ k ∂(P₀[|{ω | O₀ ω = σ}])

/-- Definition equation for `condMoment`. -/
theorem condMoment_def (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condMoment k P₀ T₀ O₀ = fun σ ↦ ∫ ω, (T₀ ω : ℝ) ^ k ∂(P₀[|{ω | O₀ ω = σ}]) := by
  ext σ; rw [condMoment]

/-- Evaluation equation for `condMoment`. -/
@[simp]
theorem condMoment_apply (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMoment k P₀ T₀ O₀ σ = ∫ ω, (T₀ ω : ℝ) ^ k ∂(P₀[|{ω | O₀ ω = σ}]) := by
  rw [condMoment]

/-- Every conditional moment is nonnegative. -/
theorem condMoment_nonneg (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    0 ≤ condMoment k P₀ T₀ O₀ σ :=
  integral_nonneg fun ω ↦ pow_nonneg (T₀ ω).coe_nonneg k

/-- First conditional moment equals `condMFPT`. -/
theorem condMoment_one (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMoment 1 P₀ T₀ O₀ σ = condMFPT P₀ T₀ O₀ σ := by
  simp [condMoment_apply, condMFPT_apply]

/-- Ratio expression for `condMoment` as a set integral divided by the exit probability. -/
theorem condMoment_eq_setIntegral_div (k : ℕ) (P₀ : Measure Ω₀)
    (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMoment k P₀ T₀ O₀ σ =
      (∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) ^ k ∂P₀) / exitProb P₀ O₀ σ := by
  rw [condMoment_apply, exitProb_apply, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, inv_mul_eq_div]

/-- Eq. `(7)`: density-integral representation of `condMFPT` when
the restricted passage-time law has a probability-current density `J` on `(0, ∞)`. -/
theorem condMFPT_eq_integral_density (P₀ : Measure Ω₀)
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι) {J : ℝ → ℝ}
    (hJ_meas : AEMeasurable J (volume.restrict (Ioi 0)))
    (hJ_nonneg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ J t)
    (h_law : (P₀.restrict {ω | O₀ ω = σ}).map (fun ω ↦ (T₀ ω : ℝ)) =
      (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (J t))) :
    condMFPT P₀ T₀ O₀ σ =
      ∫ t in Ioi (0 : ℝ), t * (J t / exitProb P₀ O₀ σ) := by
  have h_eq : (∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) ∂P₀) =
      ∫ t in Ioi (0 : ℝ), t * J t := by
    have h1 : (∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) ∂P₀) =
        ∫ t : ℝ, t ∂((P₀.restrict {ω | O₀ ω = σ}).map (fun ω ↦ (T₀ ω : ℝ))) :=
      (integral_map (NNReal.continuous_coe.measurable.comp hT).aemeasurable
        aestronglyMeasurable_id).symm
    rw [h1, h_law, integral_withDensity_eq_integral_toReal_smul₀]
    · refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hJ_nonneg] with t ht ht0
      rw [smul_eq_mul, ENNReal.toReal_ofReal (ht ht0), mul_comm]
    · exact hJ_meas.ennreal_ofReal
    · exact ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top
  rw [condMFPT_eq_setIntegral_div, h_eq, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_div_assoc]

/-- Layer-cake identity expressing `uncondMFPT` as `\widetilde{Q}(0) = \int_0^\infty Q(t)\,dt`
whenever `T₀` is integrable. -/
theorem uncondMFPT_eq_uncondSurvivalLT_zero (P₀ : Measure Ω₀)
    {T₀ : Ω₀ → ℝ≥0} (hInt : Integrable (fun ω ↦ (T₀ ω : ℝ)) P₀) :
    uncondMFPT P₀ T₀ = uncondSurvivalLT P₀ T₀ 0 := by
  rw [uncondMFPT_apply, hInt.integral_eq_integral_meas_lt (Eventually.of_forall fun ω ↦ (T₀ ω).2),
    uncondSurvivalLT_apply, LaplaceTransform.realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    simp [uncondSurvival_apply]

/-- Averaging the `k`-th conditional moments over a finite outcome space reproduces the `k`-th
unconditional moment whenever `T₀^k` is integrable. -/
theorem uncondMoment_eq_sum_exitProb_mul_condMoment [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (k : ℕ) (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) {O₀ : Ω₀ → ι} (hO : Measurable O₀)
    (hInt : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ k) P₀) :
    uncondMoment k P₀ T₀ = ∑ σ : ι, exitProb P₀ O₀ σ * condMoment k P₀ T₀ O₀ σ := by
  have hmeas : ∀ σ ∈ (Finset.univ : Finset ι), MeasurableSet {ω : Ω₀ | O₀ ω = σ} :=
    fun σ _ ↦ hO (MeasurableSet.singleton σ)
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Disjoint fun σ : ι ↦ {ω : Ω₀ | O₀ ω = σ}) := fun _ _ _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hint : ∀ σ ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun ω ↦ (T₀ ω : ℝ) ^ k) {ω | O₀ ω = σ} P₀ :=
    fun _ _ ↦ hInt.integrableOn
  have hunion : (⋃ σ ∈ (Finset.univ : Finset ι), {ω : Ω₀ | O₀ ω = σ}) = univ := by ext ω; simp
  have hterm : ∀ σ : ι,
      exitProb P₀ O₀ σ * condMoment k P₀ T₀ O₀ σ =
        ∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) ^ k ∂P₀ := fun σ ↦ by
    rw [condMoment_eq_setIntegral_div]
    by_cases hε : exitProb P₀ O₀ σ = 0
    · have h0 : P₀ {ω | O₀ ω = σ} = 0 := by
        rw [exitProb_apply, measureReal_def, ENNReal.toReal_eq_zero_iff] at hε
        exact hε.resolve_right (measure_ne_top _ _)
      rw [hε, zero_mul, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    · rw [mul_div_cancel₀ _ hε]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ,
    ← integral_biUnion_finset Finset.univ hmeas hdisj hint, hunion, setIntegral_univ,
    uncondMoment_apply]

/-- Averaging conditional MFPTs over a finite outcome space reproduces `uncondMFPT` whenever `T₀`
is integrable. -/
theorem uncondMFPT_eq_sum_exitProb_mul_condMFPT [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) {O₀ : Ω₀ → ι} (hO : Measurable O₀)
    (hInt : Integrable (fun ω ↦ (T₀ ω : ℝ)) P₀) :
    uncondMFPT P₀ T₀ = ∑ σ : ι, exitProb P₀ O₀ σ * condMFPT P₀ T₀ O₀ σ := by
  simpa [uncondMoment_one, condMoment_one] using
    uncondMoment_eq_sum_exitProb_mul_condMoment 1 P₀ T₀ hO (by simpa using hInt)

end MeanFirstPassageTimes

section ResettingIntegrabilityAndMFPT

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

/-- For every `r > 0`, the resetting survival function `t ↦ Q_r(t)` is integrable on `(0, ∞)`
without any moment assumption on `T₀`. -/
theorem integrableOn_uncondSurvival_reset (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (uncondSurvival (resetSpaceMeasure P₀ r) (resetExitTime T₀)) (Ioi 0) := by
  let P_r := resetSpaceMeasure P₀ r
  let T_r := resetExitTime T₀
  have : IsProbabilityMeasure P_r := isProbabilityMeasure_resetSpaceMeasure P₀ hr
  let Q_r := uncondSurvival P_r T_r
  let sSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let fSeq : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.exp (-sSeq n * t) * Q_r t)
  have hf_meas : ∀ n, AEMeasurable (fSeq n) (volume.restrict (Ioi 0)) := fun n ↦
    ((Continuous.measurable (by fun_prop : Continuous fun t ↦ Real.exp (-sSeq n * t))).mul
      (measurable_uncondSurvival P_r T_r)).ennreal_ofReal.aemeasurable
  have hf_mono : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), Monotone fun n ↦ fSeq n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht m n hmn
    refine ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (uncondSurvival_nonneg P_r T_r t))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by gcongr))) (mem_Ioi.mp ht).le)
  have hf_lim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun n ↦ fSeq n t) atTop (nhds (ENNReal.ofReal (Q_r t))) := by
    filter_upwards with t
    have h1 : Tendsto (fun n : ℕ ↦ -sSeq n * t) atTop (nhds 0) := by
      simpa [sSeq] using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const t
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-sSeq n * t)) atTop (nhds 1) :=
      Real.exp_zero ▸ Real.continuous_exp.continuousAt.tendsto.comp h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa using h2.mul_const (Q_r t))
  have hmct := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_lim
  have hQ_anti : ∀ n : ℕ, uncondSurvivalLT P₀ T₀ (r + sSeq n) ≤ uncondSurvivalLT P₀ T₀ r :=
    fun n ↦ by
      rw [uncondSurvivalLT_apply, uncondSurvivalLT_apply, LaplaceTransform.realLaplaceTransform_def,
        LaplaceTransform.realLaplaceTransform_def]
      refine setIntegral_mono_on
        (integrableOn_exp_neg_mul_uncondSurvival P₀ T₀ (add_pos hr (by positivity : 0 < sSeq n)))
        (integrableOn_exp_neg_mul_uncondSurvival P₀ T₀ hr) measurableSet_Ioi fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (uncondSurvival_nonneg P₀ T₀ t)
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have hs0 : 0 ≤ sSeq n := by positivity
      nlinarith
  have hden0 : 0 < 1 - r * uncondSurvivalLT P₀ T₀ r := by
    simpa using one_sub_mul_uncondSurvivalLT_pos P₀ hT hr le_rfl
  let M : ℝ := uncondSurvivalLT P₀ T₀ r / (1 - r * uncondSurvivalLT P₀ T₀ r)
  have h_le : ∀ n : ℕ, (∫⁻ t in Ioi (0 : ℝ), fSeq n t) ≤ ENNReal.ofReal M := fun n ↦ by
    have hs_pos : 0 < sSeq n := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_neg_mul_uncondSurvival P_r T_r hs_pos)
      (Eventually.of_forall fun t ↦
        mul_nonneg (Real.exp_pos _).le (uncondSurvival_nonneg P_r T_r t)),
      ← LaplaceTransform.realLaplaceTransform_def, ← uncondSurvivalLT_apply,
      uncondSurvivalLT_reset P₀ hT hr hs_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden_n : 0 < 1 - r * uncondSurvivalLT P₀ T₀ (r + sSeq n) :=
      one_sub_mul_uncondSurvivalLT_pos P₀ hT hr hs_pos.le
    refine div_le_div₀ (uncondSurvivalLT_nonneg P₀ T₀ r) (hQ_anti n) hden0 ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hQ_anti n) hr.le) 1
  have h_fin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Q_r t)) < ⊤ :=
    lt_of_le_of_lt (le_of_tendsto hmct (Eventually.of_forall h_le)) ENNReal.ofReal_lt_top
  refine ⟨(measurable_uncondSurvival P_r T_r).aestronglyMeasurable, ?_⟩
  change (∫⁻ t in Ioi (0 : ℝ), ‖Q_r t‖ₑ) < ⊤
  rwa [lintegral_congr fun t ↦ Real.eNorm_of_nonneg (uncondSurvival_nonneg P_r T_r t)]

/-- For every `r > 0`, the resetting exit time `resetExitTime T₀` is integrable under
`resetSpaceMeasure P₀ r` without any moment assumption on `T₀`. -/
theorem integrable_resetExitTime (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ (resetExitTime T₀ ω : ℝ)) (resetSpaceMeasure P₀ r) := by
  let P_r := resetSpaceMeasure P₀ r
  let T_r := resetExitTime T₀
  have : IsProbabilityMeasure P_r := isProbabilityMeasure_resetSpaceMeasure P₀ hr
  have hT_meas : Measurable fun ω ↦ (T_r ω : ℝ) :=
    NNReal.continuous_coe.measurable.comp (measurable_resetExitTime hT)
  refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
  change (∫⁻ ω, ‖(T_r ω : ℝ)‖ₑ ∂P_r) < ⊤
  rw [lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (T_r ω).coe_nonneg,
    lintegral_eq_lintegral_meas_lt P_r (Eventually.of_forall fun ω ↦ (T_r ω).coe_nonneg)
      hT_meas.aemeasurable]
  have h_eq : (∫⁻ t in Ioi (0 : ℝ), P_r {ω | t < (T_r ω : ℝ)}) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (uncondSurvival P_r T_r t) := by
    refine lintegral_congr fun t ↦ ?_
    rw [uncondSurvival_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h_eq, ← lintegral_congr fun t ↦ Real.eNorm_of_nonneg (uncondSurvival_nonneg P_r T_r t)]
  exact (integrableOn_uncondSurvival_reset P₀ hT hr).2

/-- For every `r > 0` and `s ≥ 0`, `ω ↦ exp (-s * T_r ω) * T_r ω` is integrable under
`resetSpaceMeasure P₀ r`. -/
theorem integrable_exp_neg_mul_mul_resetExitTime (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * (resetExitTime T₀ ω : ℝ)) * (resetExitTime T₀ ω : ℝ))
      (resetSpaceMeasure P₀ r) := by
  have hT_int := integrable_resetExitTime P₀ hT hr
  have h_meas : Measurable
      (fun ω ↦ Real.exp (-s * (resetExitTime T₀ ω : ℝ)) * (resetExitTime T₀ ω : ℝ)) :=
    ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
      (NNReal.continuous_coe.measurable.comp (measurable_resetExitTime hT))).mul
      (NNReal.continuous_coe.measurable.comp (measurable_resetExitTime hT))
  refine hT_int.mono' h_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hnonneg : 0 ≤ (resetExitTime T₀ ω : ℝ) := (resetExitTime T₀ ω).coe_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnonneg]
  exact mul_le_of_le_one_left hnonneg
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hnonneg))

/-- Representation of `\langle T_r \rangle` as the zero-frequency survival Laplace transform
`\widetilde{Q}_r(0)`. -/
theorem uncondMFPT_reset_eq_survivalLT_zero (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) =
      uncondSurvivalLT (resetSpaceMeasure P₀ r) (resetExitTime T₀) 0 := by
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  exact uncondMFPT_eq_uncondSurvivalLT_zero (resetSpaceMeasure P₀ r)
    (integrable_resetExitTime P₀ hT hr)

/-- Representation `\langle T_r \rangle = \widetilde{Q}_0(r) / \widetilde{T}_0(r)`. -/
theorem uncondMFPT_reset (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) =
      uncondSurvivalLT P₀ T₀ r / uncondFPTLaplace P₀ T₀ r := by
  rw [uncondMFPT_reset_eq_survivalLT_zero P₀ hT hr,
    uncondSurvivalLT_reset P₀ hT hr le_rfl, add_zero,
    uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT P₀ hT hr]

/-- Eq. `(11)`: unconditional mean first-passage time under Poisson resetting,
`\langle T_r \rangle = (1 - \widetilde{T}_0(r)) / (r \widetilde{T}_0(r))`. -/
theorem uncondMFPT_reset_eq (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) =
      (1 - uncondFPTLaplace P₀ T₀ r) / (r * uncondFPTLaplace P₀ T₀ r) := by
  rw [uncondMFPT_reset P₀ hT hr, uncondSurvivalLT_eq P₀ hT hr]
  ring

/-- Eq. `(8)`: averaging conditional resetting MFPTs over a finite
outcome space yields `\langle T_r \rangle`. -/
theorem uncondMFPT_reset_eq_sum [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) {r : ℝ} (hr : 0 < r) :
    uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) =
      ∑ σ : ι, exitProb (resetSpaceMeasure P₀ r) (resetExitOutcome T₀ O₀) σ *
        condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ := by
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  exact uncondMFPT_eq_sum_exitProb_mul_condMFPT (resetSpaceMeasure P₀ r)
    (resetExitTime T₀) (measurable_resetExitOutcome hT hO)
    (integrable_resetExitTime P₀ hT hr)

end ResettingIntegrabilityAndMFPT

section LaplaceDerivativesAndCondMFPT

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

private lemma mem_interior_integrableExpSet_of_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {T : α → ℝ≥0} (hT : Measurable T)
    {r : ℝ} (hr : 0 < r) :
    -r ∈ interior (integrableExpSet (fun ω ↦ (T ω : ℝ)) μ) := by
  have hsub : Iio (0 : ℝ) ⊆ integrableExpSet (fun ω ↦ (T ω : ℝ)) μ := fun t ht ↦ by
    have ht0 : t ≤ 0 := (mem_Iio.mp ht).le
    change Integrable (fun ω ↦ Real.exp (t * (T ω : ℝ))) μ
    refine (integrable_const (1 : ℝ)).mono'
      ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x))).comp
        (NNReal.continuous_coe.measurable.comp hT)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht0 (T ω).coe_nonneg
  exact (interior_maximal hsub isOpen_Iio) (mem_Iio.mpr (neg_lt_zero.mpr hr))

/-- Derivative of the unconditional first-passage Laplace transform `\widetilde{T}_0(r)` at any
`r > 0`, without moment assumptions on `T₀`. -/
theorem hasDerivAt_uncondFPTLaplace_of_pos (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (uncondFPTLaplace P₀ T₀)
      (-(∫ ω, (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) ∂P₀)) r := by
  have hmem := mem_interior_integrableExpSet_of_neg P₀ hT hr
  have hmgf := (hasDerivAt_mgf hmem).comp r (hasDerivAt_neg r)
  refine (hmgf.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [mgf, uncondFPTLaplace_apply, neg_mul]
  · simp [neg_mul]

/-- Derivative of the probability current Laplace transform `\widetilde{J}_0^\sigma(r)` at any
`r > 0`. -/
theorem hasDerivAt_currentLaplace_of_pos (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (currentLaplace P₀ T₀ O₀ σ)
      (-(∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) ∂P₀)) r := by
  have hmem := mem_interior_integrableExpSet_of_neg (P₀.restrict {ω | O₀ ω = σ}) hT hr
  have hmgf := (hasDerivAt_mgf hmem).comp r (hasDerivAt_neg r)
  refine (hmgf.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [mgf, currentLaplace_apply, neg_mul]
  · simp [neg_mul]

/-- Derivative of the conditional first-passage Laplace transform `\widetilde{T}_0^\sigma(r)` at
any `r > 0`. -/
theorem hasDerivAt_condFPTLaplace_of_pos (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (condFPTLaplace P₀ T₀ O₀ σ)
      (-(∫ ω, (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) ∂(P₀[|{ω | O₀ ω = σ}]))) r := by
  have hJ := (hasDerivAt_currentLaplace_of_pos P₀ hT O₀ σ hr).div_const (exitProb P₀ O₀ σ)
  have hfun : (fun x ↦ currentLaplace P₀ T₀ O₀ σ x / exitProb P₀ O₀ σ) =
      condFPTLaplace P₀ T₀ O₀ σ := by
    ext x; rw [condFPTLaplace_apply]
  rw [hfun] at hJ
  have hrhs : -(∫ ω in {ω | O₀ ω = σ}, (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) ∂P₀) /
        exitProb P₀ O₀ σ =
      -(∫ ω, (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) ∂(P₀[|{ω | O₀ ω = σ}])) := by
    rw [exitProb_apply, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, measureReal_def, inv_mul_eq_div, neg_div]
  rwa [hrhs] at hJ

/-- Derivative of `\rho \mapsto \ln(\widetilde{T}_0(\rho) / \widetilde{T}_0^\sigma(\rho))` at
any `r > 0` with `\epsilon_0^\sigma > 0`. -/
theorem hasDerivAt_log_uncondFPTLaplace_div_condFPTLaplace (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι)
    {r : ℝ} (hr : 0 < r) (hε : 0 < exitProb P₀ O₀ σ) :
    HasDerivAt
      (fun ρ ↦ Real.log (uncondFPTLaplace P₀ T₀ ρ / condFPTLaplace P₀ T₀ O₀ σ ρ))
      (deriv (uncondFPTLaplace P₀ T₀) r / uncondFPTLaplace P₀ T₀ r -
        deriv (condFPTLaplace P₀ T₀ O₀ σ) r / condFPTLaplace P₀ T₀ O₀ σ r) r := by
  have hT0 := hasDerivAt_uncondFPTLaplace_of_pos P₀ hT hr
  have hTσ := hasDerivAt_condFPTLaplace_of_pos P₀ hT O₀ σ hr
  have hT0' : HasDerivAt (uncondFPTLaplace P₀ T₀) (deriv (uncondFPTLaplace P₀ T₀) r) r :=
    hT0.deriv ▸ hT0
  have hTσ' : HasDerivAt (condFPTLaplace P₀ T₀ O₀ σ) (deriv (condFPTLaplace P₀ T₀ O₀ σ) r) r :=
    hTσ.deriv ▸ hTσ
  have hT0_pos : 0 < uncondFPTLaplace P₀ T₀ r := uncondFPTLaplace_pos_of_pos P₀ hT hr
  have hTσ_pos : 0 < condFPTLaplace P₀ T₀ O₀ σ r := by
    rw [condFPTLaplace_apply]
    exact div_pos (currentLaplace_pos_of_exitProb_pos P₀ hT σ hε hr.le) hε
  have hdiv := (hT0'.fun_div hTσ' hTσ_pos.ne').log (div_ne_zero hT0_pos.ne' hTσ_pos.ne')
  refine hdiv.congr_deriv ?_
  field_simp [hT0_pos.ne', hTσ_pos.ne']

/-- Derivative of the unconditional survival Laplace transform `\widetilde{Q}_0(r)` at any
`r > 0` (Appendix A). -/
theorem hasDerivAt_uncondSurvivalLT_of_pos (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (uncondSurvivalLT P₀ T₀)
      ((-deriv (uncondFPTLaplace P₀ T₀) r * r - (1 - uncondFPTLaplace P₀ T₀ r)) / r ^ 2) r := by
  have hT0 := hasDerivAt_uncondFPTLaplace_of_pos P₀ hT hr
  have hQ_eq : (fun u ↦ (1 - uncondFPTLaplace P₀ T₀ u) / u) =ᶠ[𝓝 r] uncondSurvivalLT P₀ T₀ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
    exact (uncondSurvivalLT_eq P₀ hT hu).symm
  have hQ_deriv : HasDerivAt (fun u ↦ (1 - uncondFPTLaplace P₀ T₀ u) / u)
      ((-deriv (uncondFPTLaplace P₀ T₀) r * r - (1 - uncondFPTLaplace P₀ T₀ r)) / r ^ 2) r :=
    (((hasDerivAt_const r 1).fun_sub (hT0.deriv ▸ hT0)).fun_div (hasDerivAt_id' r)
      hr.ne').congr_deriv (by ring)
  exact hQ_deriv.congr_of_eventuallyEq hQ_eq.symm

private lemma hasDerivAt_one_sub_mul_uncondSurvivalLT_of_pos (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u ↦ 1 - r * uncondSurvivalLT P₀ T₀ u)
      (deriv (uncondFPTLaplace P₀ T₀) r + (1 - uncondFPTLaplace P₀ T₀ r) / r) r := by
  have hQ := hasDerivAt_uncondSurvivalLT_of_pos P₀ hT hr
  refine ((hasDerivAt_const r 1).fun_sub (hQ.const_mul r)).congr_deriv ?_
  field_simp [hr.ne']
  ring

private lemma hasDerivWithinAt_currentLaplace_reset_zero (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι)
    {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt
      (currentLaplace (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ)
      (-(∫ ω in {ω | resetExitOutcome T₀ O₀ ω = σ},
          (resetExitTime T₀ ω : ℝ) ∂(resetSpaceMeasure P₀ r)))
      (Ici 0) 0 := by
  let P_r := resetSpaceMeasure P₀ r
  let T_r := resetExitTime T₀
  let O_r := resetExitOutcome T₀ O₀
  let A : Set (ℕ → Ω₀ × ℝ≥0) := {ω | O_r ω = σ}
  have : IsProbabilityMeasure P_r := isProbabilityMeasure_resetSpaceMeasure P₀ hr
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 from by ext s; simp [lt_iff_le_and_ne, eq_comm]]
  have hT_int := integrable_resetExitTime P₀ hT hr
  have h_bound : ∀ s ∈ Ioi (0 : ℝ), ∀ ω : ℕ → Ω₀ × ℝ≥0,
      ‖(Real.exp (-s * (T_r ω : ℝ)) - 1) / s‖ ≤ (T_r ω : ℝ) := fun s hs ω ↦ by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hx : 0 ≤ (T_r ω : ℝ) := (T_r ω).coe_nonneg
    have h1 : Real.exp (-s * (T_r ω : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) hx)
    have h2 : 1 - s * (T_r ω : ℝ) ≤ Real.exp (-s * (T_r ω : ℝ)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-s * (T_r ω : ℝ))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub,
      div_le_iff₀ hs_pos]
    linarith
  have h_slope_eq : ∀ s ∈ Ioi (0 : ℝ),
      slope (currentLaplace P_r T_r O_r σ) 0 s =
        ∫ ω in A, (Real.exp (-s * (T_r ω : ℝ)) - 1) / s ∂P_r := fun s hs ↦ by
    rw [slope_def_field, sub_zero, currentLaplace_apply, currentLaplace_apply]
    have h0 : (∫ ω in A, Real.exp (-0 * (T_r ω : ℝ)) ∂P_r) = ∫ ω in A, (1 : ℝ) ∂P_r :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
    rw [h0, ← integral_sub
      (integrable_exp_neg_mul_coe P_r (measurable_resetExitTime hT) (mem_Ioi.mp hs).le).integrableOn
      (integrableOn_const (C := (1 : ℝ))), ← integral_div]
  have h_tend : Tendsto (fun s : ℝ ↦ ∫ ω in A, (Real.exp (-s * (T_r ω : ℝ)) - 1) / s ∂P_r)
      (𝓝[Ioi 0] 0) (𝓝 (∫ ω in A, -(T_r ω : ℝ) ∂P_r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (T_r ω : ℝ))
      (Eventually.of_forall fun s ↦ ?_) ?_ hT_int.integrableOn (Eventually.of_forall fun ω ↦ ?_)
    · exact (((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦
        (Real.exp (-s * x) - 1) / s)).comp
        (NNReal.continuous_coe.measurable.comp (measurable_resetExitTime hT)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Eventually.of_forall fun ω ↦ h_bound s hs ω
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * (T_r ω : ℝ))) (-(T_r ω : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (T_r ω : ℝ)).exp
      have hsl : Tendsto (slope (fun s : ℝ ↦ Real.exp (-s * (T_r ω : ℝ))) 0)
          (𝓝[≠] 0) (𝓝 (-(T_r ω : ℝ))) := hasDerivAt_iff_tendsto_slope.mp hd
      have hsub : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[≠] 0 :=
        nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht)
      refine (hsl.mono_left hsub).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [slope_def_field]
  rw [← integral_neg]
  exact h_tend.congr'
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (h_slope_eq s hs).symm)

/-- Eq. `(A10)`: explicit logarithmic-derivative form of the conditional resetting MFPT. -/
theorem condMFPT_reset [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι) {r : ℝ} (hr : 0 < r)
    (hε : 0 < exitProb P₀ O₀ σ) :
    condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ =
      uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) +
        (deriv (uncondFPTLaplace P₀ T₀) r / uncondFPTLaplace P₀ T₀ r -
          deriv (condFPTLaplace P₀ T₀ O₀ σ) r / condFPTLaplace P₀ T₀ O₀ σ r) := by
  let P_r := resetSpaceMeasure P₀ r
  let T_r := resetExitTime T₀
  let O_r := resetExitOutcome T₀ O₀
  let D : ℝ → ℝ := fun u ↦ 1 - r * uncondSurvivalLT P₀ T₀ u
  have hLHS := hasDerivWithinAt_currentLaplace_reset_zero P₀ hT O₀ σ hr
  have hJ₀ := hasDerivAt_currentLaplace_of_pos P₀ hT O₀ σ hr
  have hJ₀' : HasDerivAt (currentLaplace P₀ T₀ O₀ σ) (deriv (currentLaplace P₀ T₀ O₀ σ) r) r :=
    hJ₀.deriv ▸ hJ₀
  have hD := hasDerivAt_one_sub_mul_uncondSurvivalLT_of_pos P₀ hT hr
  have hshift : HasDerivAt (fun s : ℝ ↦ r + s) 1 0 := (hasDerivAt_id' 0).const_add r
  have hJ_comp := hJ₀'.comp_of_eq 0 hshift (add_zero r).symm
  have hD_comp := hD.comp_of_eq 0 hshift (add_zero r).symm
  have hT0r_pos : 0 < uncondFPTLaplace P₀ T₀ r := uncondFPTLaplace_pos_of_pos P₀ hT hr
  have hDr_eq : D r = uncondFPTLaplace P₀ T₀ r :=
    (uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT P₀ hT hr).symm
  have hDr_ne : D (r + 0) ≠ 0 := by simpa [hDr_eq] using hT0r_pos.ne'
  have hRHS_at := hJ_comp.fun_div hD_comp hDr_ne
  have hRHS : HasDerivWithinAt (currentLaplace P_r T_r O_r σ)
      (((deriv (currentLaplace P₀ T₀ O₀ σ) r * 1) * D (r + 0) -
        currentLaplace P₀ T₀ O₀ σ (r + 0) *
          ((deriv (uncondFPTLaplace P₀ T₀) r + (1 - uncondFPTLaplace P₀ T₀ r) / r) * 1)) /
        D (r + 0) ^ 2)
      (Ici 0) 0 := by
    refine hRHS_at.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact currentLaplace_reset P₀ hT hO σ hr (mem_Ici.mp hs)
    · exact currentLaplace_reset P₀ hT hO σ hr le_rfl
  have h_deriv_eq :
      -(∫ ω in {ω | O_r ω = σ}, (T_r ω : ℝ) ∂P_r) =
        ((deriv (currentLaplace P₀ T₀ O₀ σ) r * 1) * D (r + 0) -
          currentLaplace P₀ T₀ O₀ σ (r + 0) *
            ((deriv (uncondFPTLaplace P₀ T₀) r + (1 - uncondFPTLaplace P₀ T₀ r) / r) * 1)) /
          D (r + 0) ^ 2 :=
    (hLHS.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hRHS.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hTσ := hasDerivAt_condFPTLaplace_of_pos P₀ hT O₀ σ hr
  have hJ_deriv_rel : deriv (currentLaplace P₀ T₀ O₀ σ) r =
      exitProb P₀ O₀ σ * deriv (condFPTLaplace P₀ T₀ O₀ σ) r := by
    have hmul : HasDerivAt (currentLaplace P₀ T₀ O₀ σ)
        (exitProb P₀ O₀ σ * deriv (condFPTLaplace P₀ T₀ O₀ σ) r) r := by
      have h1 := (hTσ.deriv ▸ hTσ).const_mul (exitProb P₀ O₀ σ)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [condFPTLaplace_apply, mul_div_cancel₀ _ hε.ne']
    exact hmul.deriv
  have hTσr_pos : 0 < condFPTLaplace P₀ T₀ O₀ σ r := by
    rw [condFPTLaplace_apply]
    exact div_pos (currentLaplace_pos_of_exitProb_pos P₀ hT σ hε hr.le) hε
  have h_int_eq : (∫ ω in {ω | O_r ω = σ}, (T_r ω : ℝ) ∂P_r) =
      -((exitProb P₀ O₀ σ * deriv (condFPTLaplace P₀ T₀ O₀ σ) r * uncondFPTLaplace P₀ T₀ r -
          (exitProb P₀ O₀ σ * condFPTLaplace P₀ T₀ O₀ σ r) *
            (deriv (uncondFPTLaplace P₀ T₀) r + (1 - uncondFPTLaplace P₀ T₀ r) / r)) /
        uncondFPTLaplace P₀ T₀ r ^ 2) := by
    have h_eq1 := congrArg Neg.neg h_deriv_eq
    rw [neg_neg] at h_eq1
    rw [h_eq1, add_zero, hDr_eq, hJ_deriv_rel,
      currentLaplace_eq_exitProb_mul_condFPTLaplace P₀ hT O₀ σ hr.le]
    ring
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  rw [condMFPT_eq_setIntegral_div, h_int_eq, exitProb_reset_eq P₀ hT hO σ hr,
    uncondMFPT_reset_eq P₀ hT hr]
  field_simp [hr.ne', hε.ne', hT0r_pos.ne', hTσr_pos.ne']
  ring

/-- Eq. `(10)`: conditional mean first-passage time under stochastic
resetting in terms of `\langle T_r \rangle` and the logarithmic derivative of the ratio
`\widetilde{T}_0(r) / \widetilde{T}_0^\sigma(r)`. -/
theorem condMFPT_reset_eq [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι) {r : ℝ} (hr : 0 < r)
    (hε : 0 < exitProb P₀ O₀ σ) :
    condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ =
      uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) +
        deriv (fun ρ ↦ Real.log (uncondFPTLaplace P₀ T₀ ρ / condFPTLaplace P₀ T₀ O₀ σ ρ)) r := by
  rw [condMFPT_reset P₀ hT hO σ hr hε,
    (hasDerivAt_log_uncondFPTLaplace_div_condFPTLaplace P₀ hT O₀ σ hr hε).deriv]

end LaplaceDerivativesAndCondMFPT

section Witness

/-- Non-vacuity witness for Eqs. `(11)`, `(8)`, and `(10)` on `Ω₀ = Bool` with `T₀(false) = 1`,
`T₀(true) = 2`, `P₀ = (1/2) δ_false + (1/2) δ_true`, and resetting rate `r = 1`. -/
theorem exists_resettingMFPT_witness :
    ∃ (P₀ : Measure Bool) (_ : IsProbabilityMeasure P₀) (T₀ : Bool → ℝ≥0) (O₀ : Bool → Bool),
      Measurable T₀ ∧ Measurable O₀ ∧
      0 < exitProb P₀ O₀ true ∧
      uncondMFPT (resetSpaceMeasure P₀ 1) (resetExitTime T₀) =
        (2 - Real.exp (-1) - Real.exp (-2)) / (Real.exp (-1) + Real.exp (-2)) ∧
      condMFPT (resetSpaceMeasure P₀ 1) (resetExitTime T₀) (resetExitOutcome T₀ O₀) true =
        (2 - Real.exp (-2)) / (Real.exp (-1) + Real.exp (-2)) ∧
      (∑ σ : Bool,
        exitProb (resetSpaceMeasure P₀ 1) (resetExitOutcome T₀ O₀) σ *
          condMFPT (resetSpaceMeasure P₀ 1) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ) =
        uncondMFPT (resetSpaceMeasure P₀ 1) (resetExitTime T₀) := by
  let P₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]⟩
  have hInt : ∀ f : Bool → ℝ, ∫ b, f b ∂P₀ = (f false + f true) / 2 := fun f ↦ by
    dsimp only [P₀]
    rw [integral_add_measure ((Integrable.of_finite).smul_measure (by simp))
      ((Integrable.of_finite).smul_measure (by simp)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      show ((1 / 2 : ℝ≥0∞) : ℝ≥0∞).toReal = 1 / 2 by simp]
    ring
  let T₀ : Bool → ℝ≥0 := fun b ↦ if b then 2 else 1
  let O₀ : Bool → Bool := id
  have hε : exitProb P₀ O₀ true = 1 / 2 := by
    rw [exitProb_apply, show {ω : Bool | O₀ ω = true} = {true} by ext b; simp [O₀], measureReal_def]
    simp [P₀]
  have hε_pos : 0 < exitProb P₀ O₀ true := by rw [hε]; norm_num
  have hT1 : uncondFPTLaplace P₀ T₀ 1 = (Real.exp (-1) + Real.exp (-2)) / 2 := by
    rw [uncondFPTLaplace_apply, hInt]; simp [T₀]
  have hMFPT1 : uncondMFPT (resetSpaceMeasure P₀ 1) (resetExitTime T₀) =
      (2 - Real.exp (-1) - Real.exp (-2)) / (Real.exp (-1) + Real.exp (-2)) := by
    rw [uncondMFPT_reset_eq P₀ .of_discrete one_pos, hT1, one_mul]
    have hpos : Real.exp (-1) + Real.exp (-2) ≠ 0 :=
      (add_pos (Real.exp_pos (-1)) (Real.exp_pos (-2))).ne'
    field_simp [hpos]; ring
  have hdT1 : deriv (uncondFPTLaplace P₀ T₀) 1 = -(Real.exp (-1) + 2 * Real.exp (-2)) / 2 := by
    rw [(hasDerivAt_uncondFPTLaplace_of_pos P₀ .of_discrete one_pos).deriv, hInt]
    simp [T₀]; ring
  have hTσ_eq : condFPTLaplace P₀ T₀ O₀ true = fun ρ ↦ Real.exp (-2 * ρ) := by
    ext ρ
    rw [condFPTLaplace_apply, currentLaplace_apply,
      show {ω : Bool | O₀ ω = true} = {true} by ext b; simp [O₀],
      ← integral_indicator (MeasurableSet.singleton true), hInt, hε]
    simp [T₀]; ring
  have hdTσ1 : deriv (condFPTLaplace P₀ T₀ O₀ true) 1 = -2 * Real.exp (-2) := by
    have hd : HasDerivAt (fun ρ : ℝ ↦ Real.exp (-2 * ρ)) (-2 * Real.exp (-2 * 1)) 1 := by
      simpa [mul_comm] using ((hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ)).exp
    rw [hTσ_eq, hd.deriv]; norm_num
  refine ⟨P₀, hP₀, T₀, O₀, .of_discrete, measurable_id, hε_pos, hMFPT1, ?_, ?_⟩
  · rw [condMFPT_reset P₀ .of_discrete measurable_id true one_pos hε_pos, hMFPT1, hT1, hdT1,
      hdTσ1, hTσ_eq]
    dsimp only
    rw [show -2 * (1 : ℝ) = -2 by norm_num]
    have hpos : Real.exp (-1) + Real.exp (-2) ≠ 0 :=
      (add_pos (Real.exp_pos (-1)) (Real.exp_pos (-2))).ne'
    have hexp2 : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hpos, hexp2]
    ring
  · exact (uncondMFPT_reset_eq_sum P₀ .of_discrete measurable_id one_pos).symm

end Witness

end Papers.arxiv_2502_09127
