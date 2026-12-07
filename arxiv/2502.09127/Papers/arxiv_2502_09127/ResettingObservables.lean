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

public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi


/-!
# Multi-Outcome First-Passage Observables and Laplace Transforms

This module defines the multi-outcome and set-conditioned first-passage observables, survival
probabilities, exit probabilities, probability currents, and conditional/unconditional Laplace
transforms for Section 2.1 of Pal, Dagdug, Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2502_09127


section MultiOutcomeObservables

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

/-- Unconditional survival probability `Q₀(t) = P₀(T₀ > t)` of a first-passage time `T₀`. -/
def uncondSurvival (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (t : ℝ) : ℝ := P₀.real {ω | t < (T₀ ω : ℝ)}

/-- Definition equation for `uncondSurvival`. -/
theorem uncondSurvival_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondSurvival P₀ T₀ = fun t ↦ P₀.real {ω | t < (T₀ ω : ℝ)} := by ext t; rw [uncondSurvival]

/-- Evaluation equation for `uncondSurvival`. -/
@[simp]
theorem uncondSurvival_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (t : ℝ) :
    uncondSurvival P₀ T₀ t = P₀.real {ω | t < (T₀ ω : ℝ)} := by rw [uncondSurvival]

/-- Unconditional survival probability is nonnegative. -/
theorem uncondSurvival_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (t : ℝ) :
    0 ≤ uncondSurvival P₀ T₀ t := measureReal_nonneg

/-- Unconditional survival probability is at most `1` under a probability measure. -/
theorem uncondSurvival_le_one (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) (t : ℝ) : uncondSurvival P₀ T₀ t ≤ 1 := measureReal_le_one

/-- Unconditional survival probability equals `1` at negative times. -/
theorem uncondSurvival_of_neg (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) {t : ℝ} (ht : t < 0) : uncondSurvival P₀ T₀ t = 1 := by
  have hset : {ω | t < (T₀ ω : ℝ)} = univ := by ext ω; simp [lt_of_lt_of_le ht (T₀ ω).coe_nonneg]
  simp [hset]

/-- Unconditional survival probability is antitone in time `t` under a finite measure. -/
theorem antitone_uncondSurvival (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (T₀ : Ω₀ → ℝ≥0) :
    Antitone (uncondSurvival P₀ T₀) :=
  fun _ _ ht ↦ measureReal_mono fun ω hω ↦ lt_of_le_of_lt ht hω

/-- Unconditional survival probability is Borel measurable in time `t`. -/
theorem measurable_uncondSurvival (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] (T₀ : Ω₀ → ℝ≥0) :
    Measurable (uncondSurvival P₀ T₀) := (antitone_uncondSurvival P₀ T₀).measurable

/-- Laplace transform `\widetilde{T}₀(s) = ∫ exp (-s * T₀ ω) ∂P₀` of the unconditional
first-passage time `T₀`. -/
def uncondFPTLaplace (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀

/-- Definition equation for `uncondFPTLaplace`. -/
theorem uncondFPTLaplace_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondFPTLaplace P₀ T₀ = fun s ↦ ∫ ω, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀ := by
  ext s; rw [uncondFPTLaplace]

/-- Evaluation equation for `uncondFPTLaplace`. -/
@[simp]
theorem uncondFPTLaplace_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (s : ℝ) :
    uncondFPTLaplace P₀ T₀ s = ∫ ω, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀ := by rw [uncondFPTLaplace]

/-- At `s = 0`, the unconditional first-passage Laplace transform equals `1`. -/
theorem uncondFPTLaplace_zero (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (T₀ : Ω₀ → ℝ≥0) :
    uncondFPTLaplace P₀ T₀ 0 = 1 := by simp

/-- The unconditional first-passage Laplace transform is nonnegative. -/
theorem uncondFPTLaplace_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (s : ℝ) :
    0 ≤ uncondFPTLaplace P₀ T₀ s := integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The exponential kernel `ω ↦ Real.exp (-s * T₀ ω)` is integrable on a finite measure space for
`0 ≤ s`. -/
theorem integrable_exp_neg_mul_coe (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] {T₀ : Ω₀ → ℝ≥0}
    (hT : Measurable T₀) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) P₀ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
  · exact ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
      (NNReal.continuous_coe.measurable.comp hT)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (T₀ ω).coe_nonneg

/-- For `s ≥ 0`, the unconditional first-passage Laplace transform is strictly positive. -/
theorem uncondFPTLaplace_pos_of_nonneg (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {s : ℝ} (hs : 0 ≤ s) :
    0 < uncondFPTLaplace P₀ T₀ s := by
  rw [uncondFPTLaplace_apply, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (integrable_exp_neg_mul_coe P₀ hT hs)]
  rw [show Function.support (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) = univ from
    by ext ω; simp [(Real.exp_pos _).ne']]; simp

/-- For `s > 0`, the unconditional first-passage Laplace transform is strictly positive. -/
theorem uncondFPTLaplace_pos_of_pos (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {s : ℝ} (hs : 0 < s) :
    0 < uncondFPTLaplace P₀ T₀ s := uncondFPTLaplace_pos_of_nonneg P₀ hT hs.le

/-- For `s ≥ 0`, the unconditional first-passage Laplace transform is at most `1`. -/
theorem uncondFPTLaplace_le_one (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) {s : ℝ} (hs : 0 ≤ s) : uncondFPTLaplace P₀ T₀ s ≤ 1 := by
  rw [uncondFPTLaplace_apply]
  by_cases hint : Integrable (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) P₀
  · calc ∫ ω, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀
        ≤ ∫ _ : Ω₀, (1 : ℝ) ∂P₀ := integral_mono hint (integrable_const 1) fun ω ↦
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (T₀ ω).coe_nonneg)
      _ = 1 := by simp
  · rw [integral_undef hint]; exact zero_le_one

/-- Bridge between `uncondFPTLaplace` and `TauCeti.laplaceTransform` on the pushforward law. -/
theorem uncondFPTLaplace_eq_laplaceTransform (P₀ : Measure Ω₀) {T₀ : Ω₀ → ℝ≥0}
    (hT : Measurable T₀) (s : ℝ) :
    uncondFPTLaplace P₀ T₀ s = TauCeti.laplaceTransform (P₀.map T₀) s := by
  rw [uncondFPTLaplace_apply, TauCeti.laplaceTransform_apply,
    integral_map hT.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [neg_mul])

/-- Unilateral real Laplace transform `\widetilde{Q}₀(s)` of the survival probability `Q₀(t)`. -/
def uncondSurvivalLT (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (s : ℝ) : ℝ :=
  LaplaceTransform.realLaplaceTransform (uncondSurvival P₀ T₀) s

/-- Definition equation for `uncondSurvivalLT`. -/
theorem uncondSurvivalLT_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondSurvivalLT P₀ T₀ = LaplaceTransform.realLaplaceTransform (uncondSurvival P₀ T₀) := by
  ext s; rw [uncondSurvivalLT]

/-- Evaluation equation for `uncondSurvivalLT`. -/
@[simp]
theorem uncondSurvivalLT_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (s : ℝ) :
    uncondSurvivalLT P₀ T₀ s = LaplaceTransform.realLaplaceTransform (uncondSurvival P₀ T₀) s := by
  rw [uncondSurvivalLT]

/-- The survival Laplace transform is nonnegative. -/
theorem uncondSurvivalLT_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (s : ℝ) :
    0 ≤ uncondSurvivalLT P₀ T₀ s := by
  rw [uncondSurvivalLT_apply, LaplaceTransform.realLaplaceTransform_def]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (uncondSurvival_nonneg P₀ T₀ _)

/-- Exponentially weighted survival probability `t ↦ exp (-s * t) * Q₀(t)` is integrable on
`(0, ∞)` for every `s > 0`. -/
theorem integrableOn_exp_neg_mul_uncondSurvival (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * uncondSurvival P₀ T₀ t) (Ioi 0) := by
  refine LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := P₀.real univ) (σ := 0)
    (measurable_uncondSurvival P₀ T₀).aestronglyMeasurable (fun t _ ↦ ?_) hs
  rw [abs_of_nonneg (uncondSurvival_nonneg P₀ T₀ t), zero_mul, Real.exp_zero, mul_one]
  exact measureReal_mono (subset_univ _)

/-- Exponential integral over `(0, x)` for `x : ℝ≥0` and `s > 0`. -/
theorem integral_Ioi_exp_neg_mul_lt (x : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), if t < (x : ℝ) then Real.exp (-s * t) else 0) =
      (1 - Real.exp (-s * (x : ℝ))) / s := by
  have h_eq : (fun t : ℝ ↦ if t < (x : ℝ) then Real.exp (-s * t) else 0) =
      (Iio (x : ℝ)).indicator (fun t ↦ Real.exp (-s * t)) := by
    ext t; by_cases ht : t < (x : ℝ) <;> simp [ht]
  rw [h_eq, setIntegral_indicator measurableSet_Iio,
    show Ioi (0 : ℝ) ∩ Iio (x : ℝ) = Ioo (0 : ℝ) (x : ℝ) from rfl,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le x.coe_nonneg]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (x : ℝ),
      HasDerivAt (fun u ↦ -Real.exp (-s * u) / s) (Real.exp (-s * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    convert h1.neg.div_const s using 1; field_simp [hs.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (x : ℝ))]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Fundamental relation `\widetilde{Q}₀(s) = (1 - \widetilde{T}₀(s)) / s` for `s > 0`. -/
theorem uncondSurvivalLT_eq (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0}
    (hT : Measurable T₀) {s : ℝ} (hs : 0 < s) :
    uncondSurvivalLT P₀ T₀ s = (1 - uncondFPTLaplace P₀ T₀ s) / s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × Ω₀ → ℝ := fun p ↦ if p.1 < (T₀ p.2 : ℝ) then Real.exp (-s * p.1) else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_fst
        ((NNReal.continuous_coe.measurable.comp hT).comp measurable_snd))
      ((Continuous.measurable (by fun_prop : Continuous fun t ↦ Real.exp (-s * t))).comp
        measurable_fst) measurable_const
  have hF_int : Integrable F (μ.prod P₀) := by
    have hexp_Ioi : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) μ := by
      change IntegrableOn (fun t ↦ Real.exp (-s * t)) (Ioi 0)
      simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hs
    refine (hexp_Ioi.comp_fst P₀).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hp : p.1 < (T₀ p.2 : ℝ) <;>
      simp [F, hp, abs_of_pos (Real.exp_pos _), (Real.exp_pos _).le]
  have h_row : ∀ t : ℝ, (∫ ω, F (t, ω) ∂P₀) = Real.exp (-s * t) * uncondSurvival P₀ T₀ t := by
    intro t
    have h_ind : (fun ω ↦ F (t, ω)) =
        {ω | t < (T₀ ω : ℝ)}.indicator (fun _ ↦ Real.exp (-s * t)) := by
      ext ω; by_cases hω : t < (T₀ ω : ℝ) <;> simp [F, hω]
    have hset : MeasurableSet {ω : Ω₀ | t < (T₀ ω : ℝ)} :=
      measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp hT)
    rw [h_ind, integral_indicator_const _ hset, smul_eq_mul, mul_comm, uncondSurvival_apply]
  rw [uncondSurvivalLT_apply, LaplaceTransform.realLaplaceTransform_def]
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * uncondSurvival P₀ T₀ t
      = ∫ t, (∫ ω, F (t, ω) ∂P₀) ∂μ := by simp_rw [h_row]; rfl
    _ = ∫ ω, (∫ t, F (t, ω) ∂μ) ∂P₀ := integral_integral_swap hF_int
    _ = ∫ ω, (1 - Real.exp (-s * (T₀ ω : ℝ))) / s ∂P₀ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ integral_Ioi_exp_neg_mul_lt (T₀ ω) hs)
    _ = (∫ ω, (1 - Real.exp (-s * (T₀ ω : ℝ))) ∂P₀) / s := integral_div s _
    _ = (1 - uncondFPTLaplace P₀ T₀ s) / s := by
        rw [integral_sub (integrable_const 1) (integrable_exp_neg_mul_coe P₀ hT hs.le)]
        simp [uncondFPTLaplace_apply]

/-- Equivalent form `\widetilde{T}₀(s) = 1 - s * \widetilde{Q}₀(s)` for `s > 0`. -/
theorem uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {s : ℝ} (hs : 0 < s) :
    uncondFPTLaplace P₀ T₀ s = 1 - s * uncondSurvivalLT P₀ T₀ s := by
  rw [uncondSurvivalLT_eq P₀ hT hs, mul_div_cancel₀ _ hs.ne']; ring

/-- For `r > 0` and `s ≥ 0`, `r * \widetilde{Q}₀(r + s) < 1`. -/
theorem mul_uncondSurvivalLT_lt_one (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    r * uncondSurvivalLT P₀ T₀ (r + s) < 1 := by
  have hrs : 0 < r + s := add_pos_of_pos_of_nonneg hr hs
  have h1 : r * uncondSurvivalLT P₀ T₀ (r + s) ≤ (r + s) * uncondSurvivalLT P₀ T₀ (r + s) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) (uncondSurvivalLT_nonneg P₀ T₀ (r + s))
  have h2 : (r + s) * uncondSurvivalLT P₀ T₀ (r + s) < 1 := by
    have hpos := uncondFPTLaplace_pos_of_pos P₀ hT hrs
    rw [uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT P₀ hT hrs] at hpos; linarith
  exact lt_of_le_of_lt h1 h2

/-- For `r > 0` and `s ≥ 0`, `0 < 1 - r * \widetilde{Q}₀(r + s)`. -/
theorem one_sub_mul_uncondSurvivalLT_pos (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    0 < 1 - r * uncondSurvivalLT P₀ T₀ (r + s) :=
  sub_pos.mpr (mul_uncondSurvivalLT_lt_one P₀ hT hr hs)

/-- Splitting / exit probability `\epsilon₀^\sigma = P₀(O₀ = \sigma)` of outcome `\sigma`. -/
def exitProb (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (σ : ι) : ℝ := P₀.real {ω | O₀ ω = σ}

/-- Definition equation for `exitProb`. -/
theorem exitProb_def (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (σ : ι) :
    exitProb P₀ O₀ σ = P₀.real {ω | O₀ ω = σ} := by rw [exitProb]

/-- Evaluation equation for `exitProb`. -/
@[simp]
theorem exitProb_apply (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (σ : ι) :
    exitProb P₀ O₀ σ = P₀.real {ω | O₀ ω = σ} := by rw [exitProb]

/-- Exit probability is nonnegative. -/
theorem exitProb_nonneg (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (σ : ι) :
    0 ≤ exitProb P₀ O₀ σ := measureReal_nonneg

/-- Exit probability is at most `1` under a probability measure. -/
theorem exitProb_le_one (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (O₀ : Ω₀ → ι) (σ : ι) :
    exitProb P₀ O₀ σ ≤ 1 := measureReal_le_one

/-- Exit probabilities sum to `1` over a finite outcome space. -/
theorem sum_exitProb_eq_one [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {O₀ : Ω₀ → ι} (hO : Measurable O₀) :
    ∑ σ : ι, exitProb P₀ O₀ σ = 1 := by
  have hmeas : ∀ σ ∈ (Finset.univ : Finset ι), MeasurableSet {ω : Ω₀ | O₀ ω = σ} :=
    fun σ _ ↦ hO (MeasurableSet.singleton σ)
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Disjoint fun σ : ι ↦ {ω : Ω₀ | O₀ ω = σ}) := fun _ _ _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hunion : (⋃ σ ∈ (Finset.univ : Finset ι), {ω : Ω₀ | O₀ ω = σ}) = univ := by ext ω; simp
  simp only [exitProb_apply]; rw [← measureReal_biUnion_finset hdisj hmeas, hunion, probReal_univ]

/-- Laplace-transformed probability current `\widetilde{J}₀^\sigma(s)` for outcome `\sigma`. -/
def currentLaplace (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (s : ℝ) : ℝ :=
  ∫ ω in {ω | O₀ ω = σ}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀

/-- Definition equation for `currentLaplace`. -/
theorem currentLaplace_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    currentLaplace P₀ T₀ O₀ σ =
      fun s ↦ ∫ ω in {ω | O₀ ω = σ}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀ := by ext s; rw [currentLaplace]

/-- Evaluation equation for `currentLaplace`. -/
@[simp]
theorem currentLaplace_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (s : ℝ) :
    currentLaplace P₀ T₀ O₀ σ s = ∫ ω in {ω | O₀ ω = σ}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀ := by
  rw [currentLaplace]

/-- At `s = 0`, the probability current Laplace transform equals the exit probability
`\epsilon₀^\sigma`. -/
theorem currentLaplace_zero (P₀ : Measure Ω₀)
    (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    currentLaplace P₀ T₀ O₀ σ 0 = exitProb P₀ O₀ σ := by simp [currentLaplace_apply, exitProb_apply]

/-- The current Laplace transform is nonnegative. -/
theorem currentLaplace_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (s : ℝ) :
    0 ≤ currentLaplace P₀ T₀ O₀ σ s := integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- For `s ≥ 0`, the current Laplace transform is bounded above by the exit probability. -/
theorem currentLaplace_le_exitProb (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) {s : ℝ} (hs : 0 ≤ s) :
    currentLaplace P₀ T₀ O₀ σ s ≤ exitProb P₀ O₀ σ := by
  rw [currentLaplace_apply, exitProb_apply]
  by_cases hint : IntegrableOn (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) {ω | O₀ ω = σ} P₀
  · calc ∫ ω in {ω | O₀ ω = σ}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀
        ≤ ∫ _ in {ω | O₀ ω = σ}, (1 : ℝ) ∂P₀ := setIntegral_mono hint
          (integrableOn_const (C := (1 : ℝ))) fun ω ↦ Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (T₀ ω).coe_nonneg)
      _ = P₀.real {ω | O₀ ω = σ} := by simp
  · rw [integral_undef hint]; exact measureReal_nonneg

/-- If outcome `\sigma` has positive exit probability, then `\widetilde{J}₀^\sigma(s) > 0` for
all `s ≥ 0`. -/
theorem currentLaplace_pos_of_exitProb_pos (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (σ : ι)
    (hε : 0 < exitProb P₀ O₀ σ) {s : ℝ} (hs : 0 ≤ s) :
    0 < currentLaplace P₀ T₀ O₀ σ s := by
  rw [currentLaplace_apply, integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_mul_coe P₀ hT hs).integrableOn,
    show Function.support (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) = univ from
      by ext ω; simp [(Real.exp_pos _).ne'], Measure.restrict_apply_univ]
  rw [exitProb_apply, measureReal_def] at hε; exact (ENNReal.toReal_pos_iff.mp hε).1

/-- The unconditional first-passage Laplace transform is the sum of the outcome currents over a
finite outcome space. -/
theorem sum_currentLaplace_eq_uncondFPTLaplace [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀)
    {s : ℝ} (hs : 0 ≤ s) :
    ∑ σ : ι, currentLaplace P₀ T₀ O₀ σ s = uncondFPTLaplace P₀ T₀ s := by
  have hmeas : ∀ σ ∈ (Finset.univ : Finset ι), MeasurableSet {ω : Ω₀ | O₀ ω = σ} :=
    fun σ _ ↦ hO (MeasurableSet.singleton σ)
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Disjoint fun σ : ι ↦ {ω : Ω₀ | O₀ ω = σ}) := fun _ _ _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hint : ∀ σ ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) {ω | O₀ ω = σ} P₀ :=
    fun σ _ ↦ (integrable_exp_neg_mul_coe P₀ hT hs).integrableOn
  have hunion : (⋃ σ ∈ (Finset.univ : Finset ι), {ω : Ω₀ | O₀ ω = σ}) = univ := by ext ω; simp
  simp only [currentLaplace_apply]
  rw [← integral_biUnion_finset Finset.univ hmeas hdisj hint, hunion, setIntegral_univ,
    uncondFPTLaplace_apply]

/-- Conditional first-passage time Laplace transform `\widetilde{T}₀^\sigma(s)` conditioned on
outcome `\sigma`. -/
def condFPTLaplace (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (s : ℝ) : ℝ :=
  currentLaplace P₀ T₀ O₀ σ s / exitProb P₀ O₀ σ

/-- Definition equation for `condFPTLaplace`. -/
theorem condFPTLaplace_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condFPTLaplace P₀ T₀ O₀ σ =
      fun s ↦ currentLaplace P₀ T₀ O₀ σ s / exitProb P₀ O₀ σ := by ext s; rw [condFPTLaplace]

/-- Evaluation equation for `condFPTLaplace`. -/
@[simp]
theorem condFPTLaplace_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (s : ℝ) :
    condFPTLaplace P₀ T₀ O₀ σ s = currentLaplace P₀ T₀ O₀ σ s / exitProb P₀ O₀ σ := by
  rw [condFPTLaplace]

/-- Equivalence of `condFPTLaplace` with the expectation over the conditional probability measure
`P₀[|{ω | O₀ ω = \sigma}]`. -/
theorem condFPTLaplace_eq_integral_cond (P₀ : Measure Ω₀)
    (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (s : ℝ) :
    condFPTLaplace P₀ T₀ O₀ σ s =
      ∫ ω, Real.exp (-s * (T₀ ω : ℝ)) ∂(P₀[|{ω | O₀ ω = σ}]) := by
  rw [condFPTLaplace_apply, currentLaplace_apply, exitProb_apply, ProbabilityTheory.cond,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def, inv_mul_eq_div]

/-- Factorization `\widetilde{J}₀^\sigma(s) = \epsilon₀^\sigma \widetilde{T}₀^\sigma(s)` under
finite measure `P₀` (valid for all `s ≥ 0` when `T₀` is measurable, including `exitProb = 0`). -/
theorem currentLaplace_eq_exitProb_mul_condFPTLaplace (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (_hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι) {s : ℝ} (hs : 0 ≤ s) :
    currentLaplace P₀ T₀ O₀ σ s = exitProb P₀ O₀ σ * condFPTLaplace P₀ T₀ O₀ σ s := by
  by_cases hε : exitProb P₀ O₀ σ = 0
  · have hle := currentLaplace_le_exitProb P₀ T₀ O₀ σ hs
    rw [le_antisymm (by linarith) (currentLaplace_nonneg P₀ T₀ O₀ σ s), hε, zero_mul]
  · rw [condFPTLaplace_apply, mul_div_cancel₀ _ hε]

/-- Decomposition `\widetilde{T}₀(s) = \sum_\sigma \epsilon₀^\sigma \widetilde{T}₀^\sigma(s)`
over a finite outcome space. -/
theorem uncondFPTLaplace_eq_sum_exitProb_mul_condFPTLaplace [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀)
    {s : ℝ} (hs : 0 ≤ s) :
    uncondFPTLaplace P₀ T₀ s = ∑ σ : ι, exitProb P₀ O₀ σ * condFPTLaplace P₀ T₀ O₀ σ s := by
  rw [← sum_currentLaplace_eq_uncondFPTLaplace P₀ hT hO hs]
  exact Finset.sum_congr rfl fun σ _ ↦ currentLaplace_eq_exitProb_mul_condFPTLaplace P₀ hT O₀ σ hs

/-- Set-conditioned exit probability `\epsilon₀^S = P₀(O₀ \in S)` for a subset `S : Set ι`. -/
def exitProbSet (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (S : Set ι) : ℝ := P₀.real {ω | O₀ ω ∈ S}

/-- Definition equation for `exitProbSet`. -/
theorem exitProbSet_def (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (S : Set ι) :
    exitProbSet P₀ O₀ S = P₀.real {ω | O₀ ω ∈ S} := by rw [exitProbSet]

/-- Evaluation equation for `exitProbSet`. -/
@[simp]
theorem exitProbSet_apply (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (S : Set ι) :
    exitProbSet P₀ O₀ S = P₀.real {ω | O₀ ω ∈ S} := by rw [exitProbSet]

/-- Reduction of `exitProbSet` to `Bool`-valued `exitProb` at `true`. -/
theorem exitProbSet_eq_exitProb_decide (P₀ : Measure Ω₀) (O₀ : Ω₀ → ι) (S : Set ι) :
    exitProbSet P₀ O₀ S =
      let _ := Classical.propDecidable; exitProb P₀ (fun ω ↦ decide (O₀ ω ∈ S)) true := by
  classical
  simp [exitProbSet_apply, exitProb_apply]

/-- Set-conditioned Laplace current `\widetilde{J}₀^S(s)` for a subset `S : Set ι`. -/
def currentLaplaceSet (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) (s : ℝ) : ℝ :=
  ∫ ω in {ω | O₀ ω ∈ S}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀

/-- Definition equation for `currentLaplaceSet`. -/
theorem currentLaplaceSet_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    currentLaplaceSet P₀ T₀ O₀ S =
      fun s ↦ ∫ ω in {ω | O₀ ω ∈ S}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀ := by
  ext s; rw [currentLaplaceSet]

/-- Evaluation equation for `currentLaplaceSet`. -/
@[simp]
theorem currentLaplaceSet_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι)
    (s : ℝ) :
    currentLaplaceSet P₀ T₀ O₀ S s =
      ∫ ω in {ω | O₀ ω ∈ S}, Real.exp (-s * (T₀ ω : ℝ)) ∂P₀ := by rw [currentLaplaceSet]

/-- Reduction of `currentLaplaceSet` to `Bool`-valued `currentLaplace` at `true`. -/
theorem currentLaplaceSet_eq_currentLaplace_decide (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0)
    (O₀ : Ω₀ → ι) (S : Set ι) (s : ℝ) :
    currentLaplaceSet P₀ T₀ O₀ S s =
      let _ := Classical.propDecidable
      currentLaplace P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true s := by
  classical
  simp [currentLaplaceSet_apply, currentLaplace_apply]

/-- Set-conditioned first-passage Laplace transform `\widetilde{T}₀^S(s)`. -/
def condFPTLaplaceSet (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) (s : ℝ) : ℝ :=
  currentLaplaceSet P₀ T₀ O₀ S s / exitProbSet P₀ O₀ S

/-- Definition equation for `condFPTLaplaceSet`. -/
theorem condFPTLaplaceSet_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condFPTLaplaceSet P₀ T₀ O₀ S =
      fun s ↦ currentLaplaceSet P₀ T₀ O₀ S s / exitProbSet P₀ O₀ S := by
  ext s; rw [condFPTLaplaceSet]

/-- Evaluation equation for `condFPTLaplaceSet`. -/
@[simp]
theorem condFPTLaplaceSet_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι)
    (s : ℝ) :
    condFPTLaplaceSet P₀ T₀ O₀ S s =
      currentLaplaceSet P₀ T₀ O₀ S s / exitProbSet P₀ O₀ S := by rw [condFPTLaplaceSet]

/-- Reduction of `condFPTLaplaceSet` to `Bool`-valued `condFPTLaplace` at `true`. -/
theorem condFPTLaplaceSet_eq_condFPTLaplace_decide (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0)
    (O₀ : Ω₀ → ι) (S : Set ι) (s : ℝ) :
    condFPTLaplaceSet P₀ T₀ O₀ S s =
      let _ := Classical.propDecidable
      condFPTLaplace P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true s := by
  classical
  simp [condFPTLaplaceSet_apply, condFPTLaplace_apply, exitProbSet_apply, exitProb_apply,
    currentLaplaceSet_apply, currentLaplace_apply]

end MultiOutcomeObservables

end Papers.arxiv_2502_09127
