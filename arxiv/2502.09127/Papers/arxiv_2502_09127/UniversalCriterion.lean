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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2502_09127.ResettingMFPT

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Criterion for Selective Outcomes under Stochastic Resetting

This module formalizes Sections 2.2–2.4 (Eqs. `(1)`, `(2)`, `(13)`–`(16)`, Regions I–IV, and
set-conditioned outcomes) and Appendix B (Eq. `(B1)`) of Pal, Dagdug, Ghosh, Boyer, and Pal
(`arXiv:2502.09127v2`).

## Main declarations

* `Papers.«arxiv-2502.09127».uncondCV`,
  `Papers.«arxiv-2502.09127».condCV`,
  `Papers.«arxiv-2502.09127».condThreshold`,
  `Papers.«arxiv-2502.09127».condThresholdCrit`:
  unconditional and conditional coefficients of variation, the universal resetting threshold
  `\Lambda^\sigma`, and the intersection boundary `\Lambda_c^\sigma`.
* `Papers.«arxiv-2502.09127».condMFPTSet`,
  `Papers.«arxiv-2502.09127».condMomentSet`,
  `Papers.«arxiv-2502.09127».condCVSet`,
  `Papers.«arxiv-2502.09127».condThresholdSet`:
  set-conditioned observables and thresholds for an outcome subset `S : Set ι`.
* `Papers.«arxiv-2502.09127».hasDerivWithinAt_uncondMFPTResetCurve_zero`,
  `Papers.«arxiv-2502.09127».hasDerivWithinAt_condMFPTResetCurve_zero`,
  `Papers.«arxiv-2502.09127».isLittleO_condMFPTResetCurve_taylor_two`:
  right-hand derivatives at `r = 0` and the second-order Appendix B Taylor expansion Eq. `(B1)`.
* `Papers.«arxiv-2502.09127».uncondMFPT_reset_lt_of_one_lt_uncondCV`,
  `Papers.«arxiv-2502.09127».uncondMFPT_lt_reset_of_uncondCV_lt_one`,
  `Papers.«arxiv-2502.09127».condMFPT_reset_lt_of_condThreshold_lt_condCV`,
  `Papers.«arxiv-2502.09127».condMFPT_lt_reset_of_condCV_lt_condThreshold`:
  the unconditional `CV > 1` criterion and the universal conditional `CV^\sigma > \Lambda^\sigma`
  criterion.
* `Papers.«arxiv-2502.09127».universalRegionI_dynamical`..`universalRegionIV_dynamical`,
  `Papers.«arxiv-2502.09127».preferentialBias_outcome`,
  `Papers.«arxiv-2502.09127».preferentialBias_set_favor`,
  `Papers.«arxiv-2502.09127».preferentialBias_set_both`:
  dynamical trade-off Regions I–IV and preferential outcome/set biasing.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

section CVsAndThresholds

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

/-- Unconditional coefficient of variation of a first-passage time. -/
def uncondCV (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) : ℝ :=
  Real.sqrt (uncondMoment 2 P₀ T₀ - uncondMFPT P₀ T₀ ^ 2) / uncondMFPT P₀ T₀

/-- Definition equation for `uncondCV`. -/
theorem uncondCV_def (P₀ : Measure Ω₀) :
    uncondCV P₀ =
      fun T₀ ↦ Real.sqrt (uncondMoment 2 P₀ T₀ - uncondMFPT P₀ T₀ ^ 2) / uncondMFPT P₀ T₀ := by
  ext T₀; rw [uncondCV]

/-- Evaluation equation for `uncondCV`. -/
@[simp]
theorem uncondCV_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondCV P₀ T₀ =
      Real.sqrt (uncondMoment 2 P₀ T₀ - uncondMFPT P₀ T₀ ^ 2) / uncondMFPT P₀ T₀ := by
  rw [uncondCV]

/-- The unconditional coefficient of variation is nonnegative. -/
theorem uncondCV_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) : 0 ≤ uncondCV P₀ T₀ :=
  div_nonneg (Real.sqrt_nonneg _) (uncondMFPT_nonneg P₀ T₀)

/-- Equality between the second-moment difference and `ProbabilityTheory.variance`. -/
theorem uncondMoment_two_sub_sq_eq_variance (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    uncondMoment 2 P₀ T₀ - uncondMFPT P₀ T₀ ^ 2 =
      ProbabilityTheory.variance (fun ω ↦ (T₀ ω : ℝ)) P₀ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (T₀ ω : ℝ)) P₀ :=
    (NNReal.continuous_coe.measurable.comp hT).aestronglyMeasurable
  have hmem : MemLp (fun ω ↦ (T₀ ω : ℝ)) 2 P₀ :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hInt2)
  rw [uncondMoment_apply, uncondMFPT_apply, ProbabilityTheory.variance_eq_sub hmem]
  rfl

/-- Variance nonnegativity in moment form: `⟨T₀⟩² ≤ ⟨T₀²⟩`. -/
theorem uncondMFPT_sq_le_uncondMoment_two (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    uncondMFPT P₀ T₀ ^ 2 ≤ uncondMoment 2 P₀ T₀ := by
  rw [← sub_nonneg, uncondMoment_two_sub_sq_eq_variance P₀ hT hInt2]
  exact ProbabilityTheory.variance_nonneg _ _

/-- Expression of `uncondCV` via `ProbabilityTheory.variance`. -/
theorem uncondCV_eq_sqrt_variance_div (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    uncondCV P₀ T₀ =
      Real.sqrt (ProbabilityTheory.variance (fun ω ↦ (T₀ ω : ℝ)) P₀) / uncondMFPT P₀ T₀ := by
  rw [uncondCV_apply, uncondMoment_two_sub_sq_eq_variance P₀ hT hInt2]

/-- Square of `uncondCV` in terms of the first two unconditional moments. -/
theorem uncondCV_sq (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0}
    (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    uncondCV P₀ T₀ ^ 2 = (uncondMoment 2 P₀ T₀ - uncondMFPT P₀ T₀ ^ 2) / uncondMFPT P₀ T₀ ^ 2 := by
  rw [uncondCV_apply, div_pow,
    Real.sq_sqrt (sub_nonneg.mpr (uncondMFPT_sq_le_uncondMoment_two P₀ hT hInt2))]

/-- Conditional coefficient of variation for exit outcome `σ`. -/
def condCV (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) : ℝ :=
  Real.sqrt (condMoment 2 P₀ T₀ O₀ σ - condMFPT P₀ T₀ O₀ σ ^ 2) / condMFPT P₀ T₀ O₀ σ

/-- Definition equation for `condCV`. -/
theorem condCV_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condCV P₀ T₀ O₀ =
      fun σ ↦ Real.sqrt (condMoment 2 P₀ T₀ O₀ σ - condMFPT P₀ T₀ O₀ σ ^ 2) /
        condMFPT P₀ T₀ O₀ σ := by
  ext σ; rw [condCV]

/-- Evaluation equation for `condCV`. -/
@[simp]
theorem condCV_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condCV P₀ T₀ O₀ σ =
      Real.sqrt (condMoment 2 P₀ T₀ O₀ σ - condMFPT P₀ T₀ O₀ σ ^ 2) /
        condMFPT P₀ T₀ O₀ σ := by
  rw [condCV]

/-- The conditional coefficient of variation is nonnegative. -/
theorem condCV_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    0 ≤ condCV P₀ T₀ O₀ σ :=
  div_nonneg (Real.sqrt_nonneg _) (condMFPT_nonneg P₀ T₀ O₀ σ)

/-- Identification of `condCV` with `uncondCV` under the conditional measure. -/
theorem condCV_eq_uncondCV_cond (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condCV P₀ T₀ O₀ σ = uncondCV (P₀[|{ω | O₀ ω = σ}]) T₀ := by
  simp [condCV_apply, uncondCV_apply, condMoment_apply, condMFPT_apply]

private lemma isProb_cond_of_exitProb_pos (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {O₀ : Ω₀ → ι} {σ : ι} (hε : 0 < exitProb P₀ O₀ σ) :
    IsProbabilityMeasure (P₀[|{ω | O₀ ω = σ}]) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure ?_
  rw [exitProb_apply, measureReal_def] at hε
  exact (ENNReal.toReal_pos_iff.mp hε).1.ne'

private lemma integrable_cond_of_integrable (P₀ : Measure Ω₀)
    {O₀ : Ω₀ → ι} {σ : ι} (hε : 0 < exitProb P₀ O₀ σ) {f : Ω₀ → ℝ} (hf : Integrable f P₀) :
    Integrable f (P₀[|{ω | O₀ ω = σ}]) := by
  rw [ProbabilityTheory.cond]
  refine hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr ?_)
  rw [exitProb_apply, measureReal_def] at hε
  exact (ENNReal.toReal_pos_iff.mp hε).1.ne'

/-- Conditional variance nonnegativity in moment form. -/
theorem condMFPT_sq_le_condMoment_two (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι)
    (hε : 0 < exitProb P₀ O₀ σ) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    condMFPT P₀ T₀ O₀ σ ^ 2 ≤ condMoment 2 P₀ T₀ O₀ σ := by
  have := isProb_cond_of_exitProb_pos P₀ hε
  simpa [condMFPT_apply, condMoment_apply, uncondMFPT_apply, uncondMoment_apply] using
    uncondMFPT_sq_le_uncondMoment_two (P₀[|{ω | O₀ ω = σ}]) hT
      (integrable_cond_of_integrable P₀ hε hInt2)

/-- Expression of `condCV` via `ProbabilityTheory.variance` on the conditional measure. -/
theorem condCV_eq_sqrt_variance_div (P₀ : Measure Ω₀) [IsFiniteMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι)
    (hε : 0 < exitProb P₀ O₀ σ) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    condCV P₀ T₀ O₀ σ =
      Real.sqrt (ProbabilityTheory.variance (fun ω ↦ (T₀ ω : ℝ)) (P₀[|{ω | O₀ ω = σ}])) /
        condMFPT P₀ T₀ O₀ σ := by
  have := isProb_cond_of_exitProb_pos P₀ hε
  rw [condCV_eq_uncondCV_cond, uncondCV_eq_sqrt_variance_div _ hT
    (integrable_cond_of_integrable P₀ hε hInt2), uncondMFPT_apply, condMFPT_apply]

/-- Square of `condCV` in terms of the first two conditional moments. -/
theorem condCV_sq (P₀ : Measure Ω₀) [IsFiniteMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    (O₀ : Ω₀ → ι) (σ : ι) (hε : 0 < exitProb P₀ O₀ σ)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    condCV P₀ T₀ O₀ σ ^ 2 =
      (condMoment 2 P₀ T₀ O₀ σ - condMFPT P₀ T₀ O₀ σ ^ 2) / condMFPT P₀ T₀ O₀ σ ^ 2 := by
  have := isProb_cond_of_exitProb_pos P₀ hε
  simpa [condCV_eq_uncondCV_cond, condMoment_apply, condMFPT_apply, uncondMoment_apply,
    uncondMFPT_apply] using uncondCV_sq (P₀[|{ω | O₀ ω = σ}]) hT
      (integrable_cond_of_integrable P₀ hε hInt2)

/-- Universal conditional resetting threshold `Λ^σ` for outcome `σ`. -/
def condThreshold (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) : ℝ :=
  Real.sqrt (uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPT P₀ T₀ O₀ σ ^ 2) * (1 + uncondCV P₀ T₀ ^ 2))

/-- Definition equation for `condThreshold`. -/
theorem condThreshold_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condThreshold P₀ T₀ O₀ = fun σ ↦
      Real.sqrt (uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPT P₀ T₀ O₀ σ ^ 2) * (1 + uncondCV P₀ T₀ ^ 2)) :=
  by ext σ; rw [condThreshold]

/-- Evaluation equation for `condThreshold`. -/
@[simp]
theorem condThreshold_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condThreshold P₀ T₀ O₀ σ =
      Real.sqrt (uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPT P₀ T₀ O₀ σ ^ 2) * (1 + uncondCV P₀ T₀ ^ 2)) :=
  by rw [condThreshold]

/-- The universal threshold `Λ^σ` is nonnegative. -/
theorem condThreshold_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    0 ≤ condThreshold P₀ T₀ O₀ σ :=
  Real.sqrt_nonneg _

/-- Square of `condThreshold` in terms of `uncondCV`. -/
theorem condThreshold_sq (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condThreshold P₀ T₀ O₀ σ ^ 2 =
      uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPT P₀ T₀ O₀ σ ^ 2) * (1 + uncondCV P₀ T₀ ^ 2) := by
  rw [condThreshold_apply, Real.sq_sqrt (by positivity)]

/-- Square of `condThreshold` expressed via the unconditional second moment when `⟨T₀⟩ > 0`. -/
theorem condThreshold_sq_eq (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0}
    (hT : Measurable T₀) (O₀ : Ω₀ → ι) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hm : 0 < uncondMFPT P₀ T₀) :
    condThreshold P₀ T₀ O₀ σ ^ 2 = uncondMoment 2 P₀ T₀ / (2 * condMFPT P₀ T₀ O₀ σ ^ 2) := by
  rw [condThreshold_sq, uncondCV_sq P₀ hT hInt2]
  field_simp [hm.ne']
  ring

/-- Critical threshold `Λ_c^σ = ⟨T₀⟩ / ⟨T₀^σ⟩` at the intersection `CV = 1`. -/
def condThresholdCrit (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) : ℝ :=
  uncondMFPT P₀ T₀ / condMFPT P₀ T₀ O₀ σ

/-- Definition equation for `condThresholdCrit`. -/
theorem condThresholdCrit_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condThresholdCrit P₀ T₀ O₀ = fun σ ↦ uncondMFPT P₀ T₀ / condMFPT P₀ T₀ O₀ σ := by
  ext σ; rw [condThresholdCrit]

/-- Evaluation equation for `condThresholdCrit`. -/
@[simp]
theorem condThresholdCrit_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condThresholdCrit P₀ T₀ O₀ σ = uncondMFPT P₀ T₀ / condMFPT P₀ T₀ O₀ σ := by
  rw [condThresholdCrit]

/-- The critical threshold `Λ_c^σ` is nonnegative. -/
theorem condThresholdCrit_nonneg (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    0 ≤ condThresholdCrit P₀ T₀ O₀ σ :=
  div_nonneg (uncondMFPT_nonneg P₀ T₀) (condMFPT_nonneg P₀ T₀ O₀ σ)

/-- At `CV = 1`, `condThreshold` reduces to `condThresholdCrit`. -/
theorem condThreshold_eq_crit_of_cv_eq_one (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι)
    (σ : ι) (hcv : uncondCV P₀ T₀ = 1) :
    condThreshold P₀ T₀ O₀ σ = condThresholdCrit P₀ T₀ O₀ σ := by
  rw [condThreshold_apply, hcv, condThresholdCrit_apply]
  have hrhs : uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPT P₀ T₀ O₀ σ ^ 2) * (1 + (1 : ℝ) ^ 2) =
      (uncondMFPT P₀ T₀ / condMFPT P₀ T₀ O₀ σ) ^ 2 := by
    by_cases hc : condMFPT P₀ T₀ O₀ σ = 0
    · rw [hc]
      simp
    · field_simp [hc]; ring
  rw [hrhs, Real.sqrt_sq (div_nonneg (uncondMFPT_nonneg P₀ T₀) (condMFPT_nonneg P₀ T₀ O₀ σ))]

/-- Set-conditioned mean first-passage time on `O₀ ∈ S`. -/
def condMFPTSet (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) : ℝ :=
  ∫ ω, (T₀ ω : ℝ) ∂(P₀[|{ω | O₀ ω ∈ S}])

/-- Definition equation for `condMFPTSet`. -/
theorem condMFPTSet_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condMFPTSet P₀ T₀ O₀ = fun S ↦ ∫ ω, (T₀ ω : ℝ) ∂(P₀[|{ω | O₀ ω ∈ S}]) := by
  ext S; rw [condMFPTSet]

/-- Evaluation equation for `condMFPTSet`. -/
@[simp]
theorem condMFPTSet_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condMFPTSet P₀ T₀ O₀ S = ∫ ω, (T₀ ω : ℝ) ∂(P₀[|{ω | O₀ ω ∈ S}]) := by
  rw [condMFPTSet]

/-- Set-conditioned `k`-th moment on `O₀ ∈ S`. -/
def condMomentSet (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) : ℝ :=
  ∫ ω, (T₀ ω : ℝ) ^ k ∂(P₀[|{ω | O₀ ω ∈ S}])

/-- Definition equation for `condMomentSet`. -/
theorem condMomentSet_def (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condMomentSet k P₀ T₀ O₀ = fun S ↦ ∫ ω, (T₀ ω : ℝ) ^ k ∂(P₀[|{ω | O₀ ω ∈ S}]) := by
  ext S; rw [condMomentSet]

/-- Evaluation equation for `condMomentSet`. -/
@[simp]
theorem condMomentSet_apply (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condMomentSet k P₀ T₀ O₀ S = ∫ ω, (T₀ ω : ℝ) ^ k ∂(P₀[|{ω | O₀ ω ∈ S}]) := by
  rw [condMomentSet]

/-- Set-conditioned coefficient of variation on `O₀ ∈ S`. -/
def condCVSet (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) : ℝ :=
  Real.sqrt (condMomentSet 2 P₀ T₀ O₀ S - condMFPTSet P₀ T₀ O₀ S ^ 2) / condMFPTSet P₀ T₀ O₀ S

/-- Definition equation for `condCVSet`. -/
theorem condCVSet_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condCVSet P₀ T₀ O₀ = fun S ↦
      Real.sqrt (condMomentSet 2 P₀ T₀ O₀ S - condMFPTSet P₀ T₀ O₀ S ^ 2) /
        condMFPTSet P₀ T₀ O₀ S := by
  ext S; rw [condCVSet]

/-- Evaluation equation for `condCVSet`. -/
@[simp]
theorem condCVSet_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condCVSet P₀ T₀ O₀ S =
      Real.sqrt (condMomentSet 2 P₀ T₀ O₀ S - condMFPTSet P₀ T₀ O₀ S ^ 2) /
        condMFPTSet P₀ T₀ O₀ S := by
  rw [condCVSet]

/-- Set-conditioned resetting threshold on `O₀ ∈ S`. -/
def condThresholdSet (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) : ℝ :=
  Real.sqrt (uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPTSet P₀ T₀ O₀ S ^ 2) * (1 + uncondCV P₀ T₀ ^ 2))

/-- Definition equation for `condThresholdSet`. -/
theorem condThresholdSet_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) :
    condThresholdSet P₀ T₀ O₀ = fun S ↦ Real.sqrt
      (uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPTSet P₀ T₀ O₀ S ^ 2) * (1 + uncondCV P₀ T₀ ^ 2)) := by
  ext S; rw [condThresholdSet]

/-- Evaluation equation for `condThresholdSet`. -/
@[simp]
theorem condThresholdSet_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condThresholdSet P₀ T₀ O₀ S = Real.sqrt
      (uncondMFPT P₀ T₀ ^ 2 / (2 * condMFPTSet P₀ T₀ O₀ S ^ 2) * (1 + uncondCV P₀ T₀ ^ 2)) := by
  rw [condThresholdSet]

/-- Reduction of `condMFPTSet` to `Bool`-valued `condMFPT`. -/
theorem condMFPTSet_eq_condMFPT_decide (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι)
    (S : Set ι) :
    condMFPTSet P₀ T₀ O₀ S =
      let _ := Classical.propDecidable
      condMFPT P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true := by
  classical
  simp [condMFPTSet_apply, condMFPT_apply]

/-- Reduction of `condMomentSet` to `Bool`-valued `condMoment`. -/
theorem condMomentSet_eq_condMoment_decide (k : ℕ) (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0)
    (O₀ : Ω₀ → ι) (S : Set ι) :
    condMomentSet k P₀ T₀ O₀ S =
      let _ := Classical.propDecidable
      condMoment k P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true := by
  classical
  simp [condMomentSet_apply, condMoment_apply]

/-- Reduction of `condCVSet` to `Bool`-valued `condCV`. -/
theorem condCVSet_eq_condCV_decide (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι)
    (S : Set ι) :
    condCVSet P₀ T₀ O₀ S =
      let _ := Classical.propDecidable
      condCV P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true := by
  classical
  simp [condCVSet_apply, condCV_apply, condMomentSet_apply, condMoment_apply,
    condMFPTSet_apply, condMFPT_apply]

/-- Reduction of `condThresholdSet` to `Bool`-valued `condThreshold`. -/
theorem condThresholdSet_eq_condThreshold_decide (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι)
    (S : Set ι) :
    condThresholdSet P₀ T₀ O₀ S =
      let _ := Classical.propDecidable
      condThreshold P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true := by
  classical
  simp [condThresholdSet_apply, condThreshold_apply, condMFPTSet_apply, condMFPT_apply]

end CVsAndThresholds

section SmallRAsymptotics

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

/-- Resetting unconditional MFPT curve `r ↦ ⟨T_r⟩` extended at `r ≤ 0` by `⟨T₀⟩`. -/
def uncondMFPTResetCurve (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (r : ℝ) : ℝ :=
  if 0 < r then uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) else uncondMFPT P₀ T₀

/-- Definition equation for `uncondMFPTResetCurve`. -/
theorem uncondMFPTResetCurve_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondMFPTResetCurve P₀ T₀ = fun r ↦
      if 0 < r then uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀)
      else uncondMFPT P₀ T₀ := by
  ext r; rw [uncondMFPTResetCurve]

/-- Evaluation equation for `uncondMFPTResetCurve`. -/
@[simp]
theorem uncondMFPTResetCurve_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (r : ℝ) :
    uncondMFPTResetCurve P₀ T₀ r =
      if 0 < r then uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀)
      else uncondMFPT P₀ T₀ := by
  rw [uncondMFPTResetCurve]

/-- Value of `uncondMFPTResetCurve` at `r = 0`. -/
theorem uncondMFPTResetCurve_zero (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) :
    uncondMFPTResetCurve P₀ T₀ 0 = uncondMFPT P₀ T₀ := by
  simp [uncondMFPTResetCurve_apply]

/-- Value of `uncondMFPTResetCurve` for `r > 0`. -/
theorem uncondMFPTResetCurve_of_pos (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) {r : ℝ} (hr : 0 < r) :
    uncondMFPTResetCurve P₀ T₀ r = uncondMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) := by
  simp [uncondMFPTResetCurve_apply, hr]

/-- Resetting conditional MFPT curve `r ↦ ⟨T_r^σ⟩` extended at `r ≤ 0` by `⟨T₀^σ⟩`. -/
def condMFPTResetCurve (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) (r : ℝ) : ℝ :=
  if 0 < r then
    condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ
  else condMFPT P₀ T₀ O₀ σ

/-- Definition equation for `condMFPTResetCurve`. -/
theorem condMFPTResetCurve_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMFPTResetCurve P₀ T₀ O₀ σ = fun r ↦
      if 0 < r then
        condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ
      else condMFPT P₀ T₀ O₀ σ := by
  ext r; rw [condMFPTResetCurve]

/-- Evaluation equation for `condMFPTResetCurve`. -/
@[simp]
theorem condMFPTResetCurve_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι)
    (r : ℝ) :
    condMFPTResetCurve P₀ T₀ O₀ σ r =
      if 0 < r then
        condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ
      else condMFPT P₀ T₀ O₀ σ := by
  rw [condMFPTResetCurve]

/-- Value of `condMFPTResetCurve` at `r = 0`. -/
theorem condMFPTResetCurve_zero (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condMFPTResetCurve P₀ T₀ O₀ σ 0 = condMFPT P₀ T₀ O₀ σ := by
  simp [condMFPTResetCurve_apply]

/-- Value of `condMFPTResetCurve` for `r > 0`. -/
theorem condMFPTResetCurve_of_pos (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι)
    {r : ℝ} (hr : 0 < r) :
    condMFPTResetCurve P₀ T₀ O₀ σ r =
      condMFPT (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ := by
  simp [condMFPTResetCurve_apply, hr]

private lemma exp_neg_sub_one_sub_nonneg (u : ℝ) : 0 ≤ Real.exp (-u) - (1 - u) := by
  linarith [Real.add_one_le_exp (-u)]

private lemma one_sub_add_sq_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - u + u ^ 2 / 2) - Real.exp (-u) := by
  let g : ℝ → ℝ := fun x ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ ↦ ?_
    have hd : HasDerivAt g (Real.exp (-x) - (1 - x)) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
      exact (hpoly.sub hexp).congr_deriv (by ring)
    rw [hd.deriv]
    exact exp_neg_sub_one_sub_nonneg x
  simpa [g] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

private lemma exp_neg_sub_cub_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact (mem_Ioi.mp hx).le
    have hd : HasDerivAt g ((1 - x + x ^ 2 / 2) - Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
          (-1 + x - x ^ 2 / 2) x :=
        ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub
          ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
      exact (hexp.sub hpoly).congr_deriv (by ring)
    rw [hd.deriv]
    exact one_sub_add_sq_sub_exp_neg_nonneg hx0
  simpa [g] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

private lemma quartic_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24) - Real.exp (-u) := by
  let g : ℝ → ℝ := fun x ↦ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) - Real.exp (-x)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact (mem_Ioi.mp hx).le
    have hd : HasDerivAt g (Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24)
          (-1 + x - x ^ 2 / 2 + x ^ 3 / 6) x :=
        (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub
          ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by ring)
      exact (hpoly.sub hexp).congr_deriv (by ring)
    rw [hd.deriv]
    exact exp_neg_sub_cub_nonneg hx0
  simpa [g] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu

private lemma integrable_coe_of_sq {μ : Measure Ω₀} [IsFiniteMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ) :
    Integrable (fun ω ↦ (T₀ ω : ℝ)) μ := by
  refine ((integrable_const (1 : ℝ)).add hInt2).mono'
    (NNReal.continuous_coe.measurable.comp hT).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (T₀ ω).coe_nonneg]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((T₀ ω : ℝ) - 1)]

private lemma integrable_sq_of_cube {μ : Measure Ω₀} [IsFiniteMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) μ) :
    Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hInt3).mono'
    ((NNReal.continuous_coe.measurable.comp hT).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hx : 0 ≤ (T₀ ω : ℝ) := (T₀ ω).coe_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  rcases le_total (T₀ ω : ℝ) 1 with h1 | h1
  · nlinarith
  · calc (T₀ ω : ℝ) ^ 2 ≤ (T₀ ω : ℝ) ^ 3 := by nlinarith
      _ ≤ 1 + (T₀ ω : ℝ) ^ 3 := le_add_of_nonneg_left zero_le_one

private lemma abs_exp_neg_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - 1| ≤ 1 ∧ |Real.exp (-u) - 1| ≤ u := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))]
  exact ⟨by linarith [(Real.exp_pos (-u)).le], by linarith [Real.add_one_le_exp (-u)]⟩

private lemma abs_exp_neg_sub_one_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ 1 * u ^ 1 ∧ |Real.exp (-u) - (1 - u)| ≤ 1 / 2 * u ^ 2 := by
  rw [abs_of_nonneg (exp_neg_sub_one_sub_nonneg u), pow_one, one_mul]
  exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)],
    by linarith [one_sub_add_sq_sub_exp_neg_nonneg hu]⟩

private lemma abs_exp_neg_sub_sq_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u + u ^ 2 / 2)| ≤ 1 / 2 * u ^ 2 ∧
      |Real.exp (-u) - (1 - u + u ^ 2 / 2)| ≤ 1 / 6 * u ^ 3 := by
  rw [abs_of_nonpos (by linarith [one_sub_add_sq_sub_exp_neg_nonneg hu])]
  exact ⟨by linarith [exp_neg_sub_one_sub_nonneg u], by linarith [exp_neg_sub_cub_nonneg hu]⟩

private lemma abs_exp_neg_sub_cub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)| ≤ 1 / 6 * u ^ 3 ∧
      |Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)| ≤ 1 / 24 * u ^ 4 := by
  rw [abs_of_nonneg (exp_neg_sub_cub_nonneg hu)]
  exact ⟨by linarith [one_sub_add_sq_sub_exp_neg_nonneg hu],
    by linarith [quartic_sub_exp_neg_nonneg hu]⟩

private lemma integral_poly2 (μ : Measure Ω₀) [IsProbabilityMeasure μ] {T₀ : Ω₀ → ℝ≥0}
    (h1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) μ) (h2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ)
    (c₀ c₁ c₂ : ℝ) :
    Integrable (fun ω ↦ c₀ + c₁ * (T₀ ω : ℝ) + c₂ * (T₀ ω : ℝ) ^ 2) μ ∧
      (∫ ω, c₀ + c₁ * (T₀ ω : ℝ) + c₂ * (T₀ ω : ℝ) ^ 2 ∂μ) =
        c₀ + c₁ * uncondMFPT μ T₀ + c₂ * uncondMoment 2 μ T₀ := by
  have h01 : Integrable (fun ω ↦ c₀ + c₁ * (T₀ ω : ℝ)) μ :=
    ((integrable_const c₀).add (h1.const_mul c₁)).congr (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨(h01.add (h2.const_mul c₂)).congr (Eventually.of_forall fun _ ↦ rfl), ?_⟩
  rw [integral_add h01 (h2.const_mul c₂), integral_add (integrable_const c₀) (h1.const_mul c₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  simp only [uncondMFPT_apply, uncondMoment_apply]

private lemma integral_poly3 (μ : Measure Ω₀) [IsProbabilityMeasure μ] {T₀ : Ω₀ → ℝ≥0}
    (h1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) μ) (h2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ)
    (h3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) μ) (c₀ c₁ c₂ c₃ : ℝ) :
    Integrable (fun ω ↦ c₀ + c₁ * (T₀ ω : ℝ) + c₂ * (T₀ ω : ℝ) ^ 2 + c₃ * (T₀ ω : ℝ) ^ 3) μ ∧
      (∫ ω, c₀ + c₁ * (T₀ ω : ℝ) + c₂ * (T₀ ω : ℝ) ^ 2 + c₃ * (T₀ ω : ℝ) ^ 3 ∂μ) =
        c₀ + c₁ * uncondMFPT μ T₀ + c₂ * uncondMoment 2 μ T₀ + c₃ * uncondMoment 3 μ T₀ := by
  obtain ⟨h012, hi⟩ := integral_poly2 μ h1 h2 c₀ c₁ c₂
  refine ⟨(h012.add (h3.const_mul c₃)).congr (Eventually.of_forall fun _ ↦ rfl), ?_⟩
  rw [integral_add h012 (h3.const_mul c₃), hi, integral_const_mul]
  simp only [uncondMoment_apply]

private lemma integrable_coe_mul_exp_neg (μ : Measure Ω₀)
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) μ)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω ↦ (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ))) μ := by
  refine hInt1.mono'
    ((NNReal.continuous_coe.measurable.comp hT).mul
      ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-r * x))).comp
        (NNReal.continuous_coe.measurable.comp hT))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have ht : 0 ≤ (T₀ ω : ℝ) := (T₀ ω).coe_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right ht
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht))

private lemma tendsto_zero_of_norm_le_mul (φ : ℝ → ℝ) (c : ℝ)
    (h : ∀ r ∈ Ioi (0 : ℝ), ‖φ r‖ ≤ c * r) :
    Tendsto φ (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul
      (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h r hr

private lemma tendsto_integral_laplace_rem (μ : Measure Ω₀)
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (f : ℝ → ℝ → ℝ) (bound c : ℝ → ℝ)
    (hf_cont : ∀ r, Continuous (f r))
    (hbound_int : Integrable (fun ω ↦ bound (T₀ ω : ℝ)) μ)
    (hbound : ∀ r > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖f r t‖ ≤ bound t)
    (hlim : ∀ t ≥ (0 : ℝ), ∀ r > (0 : ℝ), ‖f r t‖ ≤ c t * r) :
    Tendsto (fun r ↦ ∫ ω, f r (T₀ ω : ℝ) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hF : Tendsto (fun r ↦ ∫ ω, f r (T₀ ω : ℝ) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : Ω₀, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ bound (T₀ ω : ℝ))
      (Eventually.of_forall fun r ↦ ((hf_cont r).measurable.comp
        (NNReal.continuous_coe.measurable.comp hT)).aestronglyMeasurable)
      ?_ hbound_int (Eventually.of_forall fun ω ↦
        tendsto_zero_of_norm_le_mul (fun r ↦ f r (T₀ ω : ℝ)) (c (T₀ ω : ℝ))
          fun r hr ↦ hlim _ (T₀ ω).coe_nonneg r (mem_Ioi.mp hr))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Eventually.of_forall fun ω ↦ hbound r (mem_Ioi.mp hr) _ (T₀ ω).coe_nonneg
  simpa only [integral_zero] using hF

private lemma tendsto_integral_taylor_rem (μ : Measure Ω₀)
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (k m : ℕ) (C₁ C₂ : ℝ) (rem : ℝ → ℝ)
    (hrem_cont : Continuous rem)
    (hbound_int : Integrable (fun ω ↦ C₁ * (T₀ ω : ℝ) ^ (k + m)) μ)
    (hrem1 : ∀ u ≥ (0 : ℝ), |rem u| ≤ C₁ * u ^ m)
    (hrem2 : ∀ u ≥ (0 : ℝ), |rem u| ≤ C₂ * u ^ (m + 1)) :
    Tendsto (fun r ↦ ∫ ω, (T₀ ω : ℝ) ^ k * rem (r * (T₀ ω : ℝ)) / r ^ m ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_integral_laplace_rem μ hT
    (fun r t ↦ t ^ k * rem (r * t) / r ^ m)
    (fun t ↦ C₁ * t ^ (k + m)) (fun t ↦ C₂ * t ^ (k + m + 1))
    (fun r ↦ ((continuous_pow k).mul
      (hrem_cont.comp (continuous_const.mul continuous_id))).div_const _)
    hbound_int ?_ ?_
  · intro r hr t ht
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht k),
      abs_of_pos (pow_pos hr m), div_le_iff₀ (pow_pos hr m)]
    calc t ^ k * |rem (r * t)|
        ≤ t ^ k * (C₁ * (r * t) ^ m) :=
          mul_le_mul_of_nonneg_left (hrem1 _ (mul_nonneg hr.le ht)) (pow_nonneg ht k)
      _ = C₁ * t ^ (k + m) * r ^ m := by ring
  · intro t ht r hr
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht k),
      abs_of_pos (pow_pos hr m), div_le_iff₀ (pow_pos hr m)]
    calc t ^ k * |rem (r * t)|
        ≤ t ^ k * (C₂ * (r * t) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (hrem2 _ (mul_nonneg hr.le ht)) (pow_nonneg ht k)
      _ = C₂ * t ^ (k + m + 1) * r * r ^ m := by ring

private lemma tendsto_one_sub_laplace_div (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) μ) :
    Tendsto (fun r ↦ (1 - uncondFPTLaplace μ T₀ r) / r) (𝓝[>] 0) (𝓝 (uncondMFPT μ T₀)) := by
  have hrem := (tendsto_integral_taylor_rem μ hT 0 1 1 (1 / 2)
    (fun u ↦ Real.exp (-u) - (1 - u)) (by fun_prop) (by simpa using hInt1)
    (fun _ hu ↦ (abs_exp_neg_sub_one_sub_le hu).1)
    (fun _ hu ↦ (abs_exp_neg_sub_one_sub_le hu).2)).neg
  rw [neg_zero] at hrem
  refine tendsto_sub_nhds_zero_iff.mp (hrem.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
  have h0 : Integrable (fun ω ↦ -Real.exp (-r * (T₀ ω : ℝ))) μ :=
    (integrable_exp_neg_mul_coe μ hT hr0).neg
  have h1 : Integrable (fun ω ↦ (1 : ℝ) - r * (T₀ ω : ℝ)) μ :=
    (integrable_const (1 : ℝ)).sub (hInt1.const_mul r)
  rw [← integral_neg, show (fun ω ↦ -((T₀ ω : ℝ) ^ 0 *
      (Real.exp (-(r * (T₀ ω : ℝ))) - (1 - r * (T₀ ω : ℝ))) / r ^ 1)) =
      fun ω ↦ (-Real.exp (-r * (T₀ ω : ℝ)) + ((1 : ℝ) - r * (T₀ ω : ℝ))) / r by
    ext ω; ring, integral_div, integral_add h0 h1, integral_neg,
    integral_sub (integrable_const (1 : ℝ)) (hInt1.const_mul r), integral_const,
    probReal_univ, one_smul, integral_const_mul, ← uncondFPTLaplace_apply, ← uncondMFPT_apply]
  have hrne : r ≠ 0 := (mem_Ioi.mp hr).ne'
  field_simp
  ring

private lemma tendsto_laplace_zero (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) μ) :
    Tendsto (uncondFPTLaplace μ T₀) (𝓝[>] 0) (𝓝 1) := by
  have h2 : Tendsto (fun r : ℝ ↦ 1 - r * ((1 - uncondFPTLaplace μ T₀ r) / r))
      (𝓝[>] 0) (𝓝 (1 - 0 * uncondMFPT μ T₀)) :=
    tendsto_const_nhds.sub ((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto.mul
      (tendsto_one_sub_laplace_div μ hT hInt1))
  rw [zero_mul, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
  field_simp [hr0]; ring

private lemma tendsto_deriv_laplace_zero (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) μ) :
    Tendsto (deriv (uncondFPTLaplace μ T₀)) (𝓝[>] 0) (𝓝 (-uncondMFPT μ T₀)) := by
  have hpos : Tendsto (fun r ↦ ∫ ω, (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) ∂μ)
      (𝓝[>] 0) (𝓝 (uncondMFPT μ T₀)) := by
    refine tendsto_sub_nhds_zero_iff.mp ((tendsto_integral_taylor_rem μ hT 1 0 1 1
        (fun u ↦ Real.exp (-u) - 1) (by fun_prop) (by simpa using hInt1)
        (fun u hu ↦ by simpa using (abs_exp_neg_sub_one_le hu).1)
        (fun u hu ↦ by simpa using (abs_exp_neg_sub_one_le hu).2)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [show (fun ω ↦ (T₀ ω : ℝ) ^ 1 * (Real.exp (-(r * (T₀ ω : ℝ))) - 1) / r ^ 0) =
        fun ω ↦ (T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)) - (T₀ ω : ℝ) by ext ω; ring,
      integral_sub (integrable_coe_mul_exp_neg μ hT hInt1 (mem_Ioi.mp hr).le) hInt1,
      uncondMFPT_apply]
  refine hpos.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hasDerivAt_uncondFPTLaplace_of_pos μ hT (mem_Ioi.mp hr)).deriv.symm

/-- Second-order small-`r` remainder limit for `uncondFPTLaplace`. -/
theorem tendsto_laplace_err2 (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ) :
    Tendsto (fun r ↦ (uncondFPTLaplace μ T₀ r -
      (1 - uncondMFPT μ T₀ * r + uncondMoment 2 μ T₀ / 2 * r ^ 2)) / r ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hInt1 := integrable_coe_of_sq hT hInt2
  refine (tendsto_integral_taylor_rem μ hT 0 2 (1 / 2) (1 / 6)
      (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)) (by fun_prop)
      (by simpa using hInt2.const_mul (1 / 2))
      (fun _ hu ↦ (abs_exp_neg_sub_sq_le hu).1)
      (fun _ hu ↦ (abs_exp_neg_sub_sq_le hu).2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
  obtain ⟨hp, hi⟩ := integral_poly2 μ hInt1 hInt2 1 (-r) (r ^ 2 / 2)
  rw [show (fun ω ↦ (T₀ ω : ℝ) ^ 0 *
      (Real.exp (-(r * (T₀ ω : ℝ))) - (1 - r * (T₀ ω : ℝ) + (r * (T₀ ω : ℝ)) ^ 2 / 2)) /
      r ^ 2) = fun ω ↦ (Real.exp (-r * (T₀ ω : ℝ)) -
        (1 + -r * (T₀ ω : ℝ) + r ^ 2 / 2 * (T₀ ω : ℝ) ^ 2)) / r ^ 2 by ext ω; ring,
    integral_div, integral_sub (integrable_exp_neg_mul_coe μ hT hr0) hp, hi,
    ← uncondFPTLaplace_apply]
  ring

/-- Third-order small-`r` remainder limit for `uncondFPTLaplace`. -/
theorem tendsto_laplace_err3 (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) μ) :
    Tendsto (fun r ↦ (uncondFPTLaplace μ T₀ r -
      (1 - uncondMFPT μ T₀ * r + uncondMoment 2 μ T₀ / 2 * r ^ 2 -
        uncondMoment 3 μ T₀ / 6 * r ^ 3)) / r ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
  have hInt2 := integrable_sq_of_cube hT hInt3
  have hInt1 := integrable_coe_of_sq hT hInt2
  refine (tendsto_integral_taylor_rem μ hT 0 3 (1 / 6) (1 / 24)
      (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (by fun_prop)
      (by simpa using hInt3.const_mul (1 / 6))
      (fun _ hu ↦ (abs_exp_neg_sub_cub_le hu).1)
      (fun _ hu ↦ (abs_exp_neg_sub_cub_le hu).2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
  obtain ⟨hp, hi⟩ := integral_poly3 μ hInt1 hInt2 hInt3 1 (-r) (r ^ 2 / 2) (-r ^ 3 / 6)
  rw [show (fun ω ↦ (T₀ ω : ℝ) ^ 0 *
      (Real.exp (-(r * (T₀ ω : ℝ))) -
        (1 - r * (T₀ ω : ℝ) + (r * (T₀ ω : ℝ)) ^ 2 / 2 - (r * (T₀ ω : ℝ)) ^ 3 / 6)) /
      r ^ 3) = fun ω ↦ (Real.exp (-r * (T₀ ω : ℝ)) - (1 + -r * (T₀ ω : ℝ) +
        r ^ 2 / 2 * (T₀ ω : ℝ) ^ 2 + -r ^ 3 / 6 * (T₀ ω : ℝ) ^ 3)) / r ^ 3 by ext ω; ring,
    integral_div, integral_sub (integrable_exp_neg_mul_coe μ hT hr0) hp, hi,
    ← uncondFPTLaplace_apply]
  ring

/-- First-order small-`r` remainder limit for the derivative of `uncondFPTLaplace`. -/
theorem tendsto_deriv_laplace_err1 (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ) :
    Tendsto (fun r ↦ (deriv (uncondFPTLaplace μ T₀) r -
      (-uncondMFPT μ T₀ + uncondMoment 2 μ T₀ * r)) / r)
      (𝓝[>] 0) (𝓝 0) := by
  have hInt1 := integrable_coe_of_sq hT hInt2
  have hrem := (tendsto_integral_taylor_rem μ hT 1 1 1 (1 / 2)
    (fun u ↦ Real.exp (-u) - (1 - u)) (by fun_prop) (by simpa using hInt2)
    (fun _ hu ↦ (abs_exp_neg_sub_one_sub_le hu).1)
    (fun _ hu ↦ (abs_exp_neg_sub_one_sub_le hu).2)).neg
  rw [neg_zero] at hrem
  refine hrem.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := mem_Ioi.mp hr
  have h1 : Integrable (fun ω ↦ -((T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)))) μ :=
    (integrable_coe_mul_exp_neg μ hT hInt1 hr_pos.le).neg
  obtain ⟨hp, hi⟩ := integral_poly2 μ hInt1 hInt2 0 1 (-r)
  rw [← integral_neg, show (fun ω ↦ -((T₀ ω : ℝ) ^ 1 *
      (Real.exp (-(r * (T₀ ω : ℝ))) - (1 - r * (T₀ ω : ℝ))) / r ^ 1)) = fun ω ↦
      (-((T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ))) +
        (0 + 1 * (T₀ ω : ℝ) + -r * (T₀ ω : ℝ) ^ 2)) / r by ext ω; ring,
    integral_div, integral_add h1 hp, integral_neg, hi,
    ← (hasDerivAt_uncondFPTLaplace_of_pos μ hT hr_pos).deriv]
  ring

/-- Second-order small-`r` remainder limit for the derivative of `uncondFPTLaplace`. -/
theorem tendsto_deriv_laplace_err2 (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) μ) :
    Tendsto (fun r ↦ (deriv (uncondFPTLaplace μ T₀) r -
      (-uncondMFPT μ T₀ + uncondMoment 2 μ T₀ * r - uncondMoment 3 μ T₀ / 2 * r ^ 2)) / r ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hInt2 := integrable_sq_of_cube hT hInt3
  have hInt1 := integrable_coe_of_sq hT hInt2
  have hrem := (tendsto_integral_taylor_rem μ hT 1 2 (1 / 2) (1 / 6)
    (fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2)) (by fun_prop)
    (by simpa using hInt3.const_mul (1 / 2))
    (fun _ hu ↦ (abs_exp_neg_sub_sq_le hu).1)
    (fun _ hu ↦ (abs_exp_neg_sub_sq_le hu).2)).neg
  rw [neg_zero] at hrem
  refine hrem.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := mem_Ioi.mp hr
  have h1 : Integrable (fun ω ↦ -((T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ)))) μ :=
    (integrable_coe_mul_exp_neg μ hT hInt1 hr_pos.le).neg
  obtain ⟨hp, hi⟩ := integral_poly3 μ hInt1 hInt2 hInt3 0 1 (-r) (r ^ 2 / 2)
  rw [← integral_neg, show (fun ω ↦ -((T₀ ω : ℝ) ^ 1 *
      (Real.exp (-(r * (T₀ ω : ℝ))) - (1 - r * (T₀ ω : ℝ) + (r * (T₀ ω : ℝ)) ^ 2 / 2)) /
      r ^ 2)) = fun ω ↦ (-((T₀ ω : ℝ) * Real.exp (-r * (T₀ ω : ℝ))) + (0 + 1 * (T₀ ω : ℝ) +
        -r * (T₀ ω : ℝ) ^ 2 + r ^ 2 / 2 * (T₀ ω : ℝ) ^ 3)) / r ^ 2 by ext ω; ring,
    integral_div, integral_add h1 hp, integral_neg, hi,
    ← (hasDerivAt_uncondFPTLaplace_of_pos μ hT hr_pos).deriv]
  ring

private lemma condFPTLaplace_eq_uncondFPTLaplace_cond (P₀ : Measure Ω₀)
    (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (σ : ι) :
    condFPTLaplace P₀ T₀ O₀ σ = uncondFPTLaplace (P₀[|{ω | O₀ ω = σ}]) T₀ := by
  ext s
  rw [condFPTLaplace_eq_integral_cond, uncondFPTLaplace_apply]

private lemma tendsto_uncondMFPTResetCurve_slope (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ) :
    Tendsto (fun r ↦ (uncondMFPTResetCurve μ T₀ r - uncondMFPT μ T₀) / r)
      (𝓝[>] 0) (𝓝 (uncondMFPT μ T₀ ^ 2 - uncondMoment 2 μ T₀ / 2)) := by
  have hInt1 := integrable_coe_of_sq hT hInt2
  let m₁ := uncondMFPT μ T₀; let m₂ := uncondMoment 2 μ T₀
  let E₂ : ℝ → ℝ := fun r ↦ (uncondFPTLaplace μ T₀ r - (1 - m₁ * r + m₂ / 2 * r ^ 2)) / r ^ 2
  let Q₁ : ℝ → ℝ := fun r ↦ (1 - uncondFPTLaplace μ T₀ r) / r
  refine Tendsto.congr' ?_ (show Tendsto
      (fun r ↦ (-E₂ r - m₂ / 2 + m₁ * Q₁ r) / uncondFPTLaplace μ T₀ r)
      (𝓝[>] 0) (𝓝 (m₁ ^ 2 - m₂ / 2)) from by
    convert (((tendsto_laplace_err2 μ hT hInt2).neg.sub tendsto_const_nhds).add
      (tendsto_const_nhds.mul (tendsto_one_sub_laplace_div μ hT hInt1))).div
      (tendsto_laplace_zero μ hT hInt1) one_ne_zero using 2
    ring)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hT0 : 0 < uncondFPTLaplace μ T₀ r := uncondFPTLaplace_pos_of_pos μ hT hr0
  rw [uncondMFPTResetCurve_of_pos μ T₀ hr0, uncondMFPT_reset_eq μ hT hr0]
  dsimp only [E₂, Q₁, m₁, m₂]; field_simp [hr0.ne', hT0.ne']; ring

private lemma tendsto_logDeriv_laplace_slope (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) μ) :
    Tendsto (fun r ↦ (deriv (uncondFPTLaplace μ T₀) r / uncondFPTLaplace μ T₀ r +
      uncondMFPT μ T₀) / r) (𝓝[>] 0) (𝓝 (uncondMoment 2 μ T₀ - uncondMFPT μ T₀ ^ 2)) := by
  have hInt1 := integrable_coe_of_sq hT hInt2
  let m₁ := uncondMFPT μ T₀; let m₂ := uncondMoment 2 μ T₀
  let D₁ : ℝ → ℝ := fun r ↦ (deriv (uncondFPTLaplace μ T₀) r - (-m₁ + m₂ * r)) / r
  let Q₁ : ℝ → ℝ := fun r ↦ (1 - uncondFPTLaplace μ T₀ r) / r
  refine Tendsto.congr' ?_ (show Tendsto
      (fun r ↦ (D₁ r + m₂ - m₁ * Q₁ r) / uncondFPTLaplace μ T₀ r)
      (𝓝[>] 0) (𝓝 (m₂ - m₁ ^ 2)) from by
    convert (((tendsto_deriv_laplace_err1 μ hT hInt2).add tendsto_const_nhds).sub
      (tendsto_const_nhds.mul (tendsto_one_sub_laplace_div μ hT hInt1))).div
      (tendsto_laplace_zero μ hT hInt1) one_ne_zero using 2
    ring)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hT0 : 0 < uncondFPTLaplace μ T₀ r := uncondFPTLaplace_pos_of_pos μ hT hr0
  dsimp only [D₁, Q₁, m₁, m₂]; field_simp [hr0.ne', hT0.ne']; ring

/-- Small-`r` continuity limit `lim_{r → 0⁺} ⟨T_r⟩ = ⟨T₀⟩`. -/
theorem tendsto_uncondMFPTResetCurve_zero (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) P₀) :
    Tendsto (uncondMFPTResetCurve P₀ T₀) (𝓝[>] 0) (𝓝 (uncondMFPT P₀ T₀)) := by
  have hlim := (tendsto_one_sub_laplace_div P₀ hT hInt1).div
    (tendsto_laplace_zero P₀ hT hInt1) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  rw [uncondMFPTResetCurve_of_pos P₀ T₀ hr0, uncondMFPT_reset_eq P₀ hT hr0]
  dsimp only [Pi.div_apply]; field_simp [hr0.ne']

/-- Right-hand derivative of `r ↦ ⟨T_r⟩` at `r = 0` in moment form: `⟨T₀⟩² - ⟨T₀²⟩ / 2`. -/
theorem hasDerivWithinAt_uncondMFPTResetCurve_zero (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) :
    HasDerivWithinAt (uncondMFPTResetCurve P₀ T₀)
      (uncondMFPT P₀ T₀ ^ 2 - uncondMoment 2 P₀ T₀ / 2) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 from by ext s; simp [lt_iff_le_and_ne, eq_comm]]
  refine (tendsto_uncondMFPTResetCurve_slope P₀ hT hInt2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp [slope_def_field]

/-- Right-hand derivative of `r ↦ ⟨T_r⟩` at `r = 0` in `CV` form: `(⟨T₀⟩² / 2) (1 - CV²)`. -/
theorem hasDerivWithinAt_uncondMFPTResetCurve_zero_cv (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hm : 0 < uncondMFPT P₀ T₀) :
    HasDerivWithinAt (uncondMFPTResetCurve P₀ T₀)
      (uncondMFPT P₀ T₀ ^ 2 / 2 * (1 - uncondCV P₀ T₀ ^ 2)) (Ici 0) 0 := by
  have hderiv := hasDerivWithinAt_uncondMFPTResetCurve_zero P₀ hT hInt2
  have heq : uncondMFPT P₀ T₀ ^ 2 - uncondMoment 2 P₀ T₀ / 2 =
      uncondMFPT P₀ T₀ ^ 2 / 2 * (1 - uncondCV P₀ T₀ ^ 2) := by
    rw [uncondCV_sq P₀ hT hInt2]; field_simp [hm.ne']; ring
  rwa [heq] at hderiv

/-- Small-`r` continuity limit `lim_{r → 0⁺} ⟨T_r^σ⟩ = ⟨T₀^σ⟩`. -/
theorem tendsto_condMFPTResetCurve_zero [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt1 : Integrable (fun ω ↦ (T₀ ω : ℝ)) P₀) (hε : 0 < exitProb P₀ O₀ σ) :
    Tendsto (condMFPTResetCurve P₀ T₀ O₀ σ) (𝓝[>] 0) (𝓝 (condMFPT P₀ T₀ O₀ σ)) := by
  let Pσ : Measure Ω₀ := P₀[|{ω | O₀ ω = σ}]
  have hPσ : IsProbabilityMeasure Pσ := isProb_cond_of_exitProb_pos P₀ hε
  have hInt1σ : Integrable (fun ω ↦ (T₀ ω : ℝ)) Pσ :=
    integrable_cond_of_integrable P₀ hε hInt1
  have h0 := (tendsto_deriv_laplace_zero P₀ hT hInt1).div
    (tendsto_laplace_zero P₀ hT hInt1) one_ne_zero
  have hσ := (tendsto_deriv_laplace_zero Pσ hT hInt1σ).div
    (tendsto_laplace_zero Pσ hT hInt1σ) one_ne_zero
  have hlim := (tendsto_uncondMFPTResetCurve_zero P₀ hT hInt1).add (h0.sub hσ)
  have hval : uncondMFPT P₀ T₀ + (-uncondMFPT P₀ T₀ / 1 - -uncondMFPT Pσ T₀ / 1) =
      condMFPT P₀ T₀ O₀ σ := by
    simp only [Pσ, uncondMFPT_apply, condMFPT_apply]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  dsimp only [Pi.div_apply, Pσ]
  rw [condMFPTResetCurve_of_pos P₀ T₀ O₀ σ hr0, condMFPT_reset P₀ hT hO σ hr0 hε,
    uncondMFPTResetCurve_of_pos P₀ T₀ hr0, condFPTLaplace_eq_uncondFPTLaplace_cond]

/-- Right-hand derivative of `r ↦ ⟨T_r^σ⟩` at `r = 0` in moment form:
`⟨T₀²⟩ / 2 - ⟨(T₀^σ)²⟩ + ⟨T₀^σ⟩²`. -/
theorem hasDerivWithinAt_condMFPTResetCurve_zero_moments [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ) :
    HasDerivWithinAt (condMFPTResetCurve P₀ T₀ O₀ σ)
      (uncondMoment 2 P₀ T₀ / 2 - condMoment 2 P₀ T₀ O₀ σ + condMFPT P₀ T₀ O₀ σ ^ 2)
      (Ici 0) 0 := by
  let Pσ : Measure Ω₀ := P₀[|{ω | O₀ ω = σ}]
  have hPσ : IsProbabilityMeasure Pσ := isProb_cond_of_exitProb_pos P₀ hε
  have hInt2σ : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) Pσ :=
    integrable_cond_of_integrable P₀ hε hInt2
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 from by ext s; simp [lt_iff_le_and_ne, eq_comm]]
  have hlim := (tendsto_uncondMFPTResetCurve_slope P₀ hT hInt2).add
    ((tendsto_logDeriv_laplace_slope P₀ hT hInt2).sub
      (tendsto_logDeriv_laplace_slope Pσ hT hInt2σ))
  have hval : (uncondMFPT P₀ T₀ ^ 2 - uncondMoment 2 P₀ T₀ / 2) +
      ((uncondMoment 2 P₀ T₀ - uncondMFPT P₀ T₀ ^ 2) -
        (uncondMoment 2 Pσ T₀ - uncondMFPT Pσ T₀ ^ 2)) =
      uncondMoment 2 P₀ T₀ / 2 - condMoment 2 P₀ T₀ O₀ σ + condMFPT P₀ T₀ O₀ σ ^ 2 := by
    simp only [Pσ, uncondMFPT_apply, uncondMoment_apply, condMFPT_apply, condMoment_apply]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  rw [slope_def_field, sub_zero, condMFPTResetCurve_zero,
    condMFPTResetCurve_of_pos P₀ T₀ O₀ σ hr0, condMFPT_reset P₀ hT hO σ hr0 hε,
    uncondMFPTResetCurve_of_pos P₀ T₀ hr0, condFPTLaplace_eq_uncondFPTLaplace_cond]
  simp only [Pσ, uncondMFPT_apply, condMFPT_apply]; ring

/-- Right-hand derivative of `r ↦ ⟨T_r^σ⟩` at `r = 0` in threshold/`CV` form (Eq. `(13)`):
`⟨T₀^σ⟩² ((Λ^σ)² - (CV^σ)²)`. -/
theorem hasDerivWithinAt_condMFPTResetCurve_zero [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ) :
    HasDerivWithinAt (condMFPTResetCurve P₀ T₀ O₀ σ)
      (condMFPT P₀ T₀ O₀ σ ^ 2 * (condThreshold P₀ T₀ O₀ σ ^ 2 - condCV P₀ T₀ O₀ σ ^ 2))
      (Ici 0) 0 := by
  have hderiv := hasDerivWithinAt_condMFPTResetCurve_zero_moments P₀ hT hO σ hInt2 hε
  have heq : uncondMoment 2 P₀ T₀ / 2 - condMoment 2 P₀ T₀ O₀ σ + condMFPT P₀ T₀ O₀ σ ^ 2 =
      condMFPT P₀ T₀ O₀ σ ^ 2 * (condThreshold P₀ T₀ O₀ σ ^ 2 - condCV P₀ T₀ O₀ σ ^ 2) := by
    rw [condThreshold_sq_eq P₀ hT O₀ σ hInt2 hm, condCV_sq P₀ hT O₀ σ hε hInt2]
    field_simp [hc.ne']; ring
  rwa [heq] at hderiv

private lemma tendsto_uncondMFPTResetCurve_err2 (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) μ) :
    let m₁ := uncondMFPT μ T₀
    let m₂ := uncondMoment 2 μ T₀
    let m₃ := uncondMoment 3 μ T₀
    Tendsto (fun r ↦ (uncondMFPTResetCurve μ T₀ r -
      (m₁ + (m₁ ^ 2 - m₂ / 2) * r + (m₁ ^ 3 - m₁ * m₂ + m₃ / 6) * r ^ 2)) / r ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  intro m₁ m₂ m₃
  have hInt2 := integrable_sq_of_cube hT hInt3
  have hInt1 := integrable_coe_of_sq hT hInt2
  let b₁ := m₁ ^ 2 - m₂ / 2; let b₂ := m₁ ^ 3 - m₁ * m₂ + m₃ / 6
  let E₂ : ℝ → ℝ := fun r ↦ (uncondFPTLaplace μ T₀ r - (1 - m₁ * r + m₂ / 2 * r ^ 2)) / r ^ 2
  let E₃ : ℝ → ℝ := fun r ↦
    (uncondFPTLaplace μ T₀ r - (1 - m₁ * r + m₂ / 2 * r ^ 2 - m₃ / 6 * r ^ 3)) / r ^ 3
  have hid := (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hlim : Tendsto
      (fun r ↦ (-E₃ r - (m₁ + b₁ * r + b₂ * r ^ 2) * E₂ r +
        r * (b₂ * m₁ - b₁ * m₂ / 2 - b₂ * m₂ / 2 * r)) / uncondFPTLaplace μ T₀ r)
      (𝓝[>] 0) (𝓝 ((-0 - (m₁ + b₁ * 0 + b₂ * 0 ^ 2) * 0 +
        0 * (b₂ * m₁ - b₁ * m₂ / 2 - b₂ * m₂ / 2 * 0)) / 1)) :=
    (((tendsto_laplace_err3 μ hT hInt3).neg.sub
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul hid)).add
        (tendsto_const_nhds.mul (hid.pow 2))).mul (tendsto_laplace_err2 μ hT hInt2))).add
      (hid.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)))).div
      (tendsto_laplace_zero μ hT hInt1) one_ne_zero
  rw [show (-0 - (m₁ + b₁ * 0 + b₂ * 0 ^ 2) * 0 +
      0 * (b₂ * m₁ - b₁ * m₂ / 2 - b₂ * m₂ / 2 * 0)) / 1 = (0 : ℝ) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hT0 : 0 < uncondFPTLaplace μ T₀ r := uncondFPTLaplace_pos_of_pos μ hT hr0
  rw [uncondMFPTResetCurve_of_pos μ T₀ hr0, uncondMFPT_reset_eq μ hT hr0]
  dsimp only [E₂, E₃, b₁, b₂, m₁, m₂, m₃]; field_simp [hr0.ne', hT0.ne']; ring

private lemma tendsto_logDeriv_laplace_err2 (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) μ) :
    let m₁ := uncondMFPT μ T₀
    let m₂ := uncondMoment 2 μ T₀
    let m₃ := uncondMoment 3 μ T₀
    Tendsto (fun r ↦ (deriv (uncondFPTLaplace μ T₀) r / uncondFPTLaplace μ T₀ r -
      (-m₁ + (m₂ - m₁ ^ 2) * r + (-m₁ ^ 3 + 3 / 2 * m₁ * m₂ - m₃ / 2) * r ^ 2)) / r ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  intro m₁ m₂ m₃
  have hInt2 := integrable_sq_of_cube hT hInt3
  have hInt1 := integrable_coe_of_sq hT hInt2
  let d₁ := -m₁; let d₂ := m₂ - m₁ ^ 2; let d₃ := -m₁ ^ 3 + 3 / 2 * m₁ * m₂ - m₃ / 2
  let E₂ : ℝ → ℝ := fun r ↦ (uncondFPTLaplace μ T₀ r - (1 - m₁ * r + m₂ / 2 * r ^ 2)) / r ^ 2
  let D₂ : ℝ → ℝ := fun r ↦
    (deriv (uncondFPTLaplace μ T₀) r - (-m₁ + m₂ * r - m₃ / 2 * r ^ 2)) / r ^ 2
  have hid := (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hlim : Tendsto
      (fun r ↦ (D₂ r - (d₁ + d₂ * r + d₃ * r ^ 2) * E₂ r +
        r * (d₃ * m₁ - d₂ * m₂ / 2 - d₃ * m₂ / 2 * r)) / uncondFPTLaplace μ T₀ r)
      (𝓝[>] 0) (𝓝 ((0 - (d₁ + d₂ * 0 + d₃ * 0 ^ 2) * 0 +
        0 * (d₃ * m₁ - d₂ * m₂ / 2 - d₃ * m₂ / 2 * 0)) / 1)) :=
    (((tendsto_deriv_laplace_err2 μ hT hInt3).sub
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul hid)).add
        (tendsto_const_nhds.mul (hid.pow 2))).mul (tendsto_laplace_err2 μ hT hInt2))).add
      (hid.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)))).div
      (tendsto_laplace_zero μ hT hInt1) one_ne_zero
  rw [show (0 - (d₁ + d₂ * 0 + d₃ * 0 ^ 2) * 0 +
      0 * (d₃ * m₁ - d₂ * m₂ / 2 - d₃ * m₂ / 2 * 0)) / 1 = (0 : ℝ) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hT0 : 0 < uncondFPTLaplace μ T₀ r := uncondFPTLaplace_pos_of_pos μ hT hr0
  dsimp only [E₂, D₂, d₁, d₂, d₃, m₁, m₂, m₃]; field_simp [hr0.ne', hT0.ne']; ring

/-- Second-order Appendix B Taylor expansion (Eq. `(B1)`):
`⟨T_r^σ⟩ = ⟨T₀^σ⟩ + a₁ r + a₂ r² + o(r²)` as `r → 0⁺`. -/
theorem isLittleO_condMFPTResetCurve_taylor_two [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt3 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) P₀) (hε : 0 < exitProb P₀ O₀ σ) :
    let a₁ : ℝ :=
      uncondMoment 2 P₀ T₀ / 2 - condMoment 2 P₀ T₀ O₀ σ + condMFPT P₀ T₀ O₀ σ ^ 2
    let a₂ : ℝ :=
      (6 * condMFPT P₀ T₀ O₀ σ ^ 3 - 9 * condMFPT P₀ T₀ O₀ σ * condMoment 2 P₀ T₀ O₀ σ +
        3 * condMoment 3 P₀ T₀ O₀ σ + 3 * uncondMFPT P₀ T₀ * uncondMoment 2 P₀ T₀ -
        2 * uncondMoment 3 P₀ T₀) / 6
    (fun r ↦ condMFPTResetCurve P₀ T₀ O₀ σ r -
      (condMFPT P₀ T₀ O₀ σ + a₁ * r + a₂ * r ^ 2)) =o[𝓝[>] 0] fun r ↦ r ^ 2 := by
  intro a₁ a₂
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr h0
    exact absurd (sq_eq_zero_iff.mp h0) (mem_Ioi.mp hr).ne'
  · let Pσ : Measure Ω₀ := P₀[|{ω | O₀ ω = σ}]
    have hPσ : IsProbabilityMeasure Pσ := isProb_cond_of_exitProb_pos P₀ hε
    have hInt3σ : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 3) Pσ :=
      integrable_cond_of_integrable P₀ hε hInt3
    have hlim := (tendsto_uncondMFPTResetCurve_err2 P₀ hT hInt3).add
      ((tendsto_logDeriv_laplace_err2 P₀ hT hInt3).sub
        (tendsto_logDeriv_laplace_err2 Pσ hT hInt3σ))
    rw [sub_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [condMFPTResetCurve_of_pos P₀ T₀ O₀ σ hr0, condMFPT_reset P₀ hT hO σ hr0 hε,
      uncondMFPTResetCurve_of_pos P₀ T₀ hr0, condFPTLaplace_eq_uncondFPTLaplace_cond]
    simp only [Pσ, a₁, a₂, uncondMFPT_apply, uncondMoment_apply, condMFPT_apply,
      condMoment_apply]
    field_simp [hr0.ne']; ring

end SmallRAsymptotics

section UniversalCriteria

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

private lemma exists_pos_lt_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Ici 0) 0) (hf' : f' < 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, f r < f 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0 : ℝ) \ {0} = Ioi 0 from by ext s; simp [lt_iff_le_and_ne, eq_comm]] at hd
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hd (isOpen_Iio.mem_nhds hf'))
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  have hsl : slope f 0 r < 0 := hsub ⟨by simpa [Real.dist_eq, abs_of_pos hr.1] using hr.2, hr.1⟩
  rw [slope_def_field, sub_zero, div_neg_iff] at hsl
  rcases hsl with ⟨_, hneg⟩ | ⟨hneg, _⟩
  · exact absurd hr.1 hneg.not_gt
  · exact sub_neg.mp hneg

private lemma exists_pos_gt_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivWithinAt f f' (Ici 0) 0) (hf' : 0 < f') :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, f 0 < f r := by
  obtain ⟨r₀, hr₀, hlt⟩ := exists_pos_lt_of_hasDerivWithinAt_neg hd.neg (neg_lt_zero.mpr hf')
  exact ⟨r₀, hr₀, fun r hr ↦ neg_lt_neg_iff.mp (hlt r hr)⟩

/-- Unconditional `CV > 1` criterion: if `1 < CV`, then small resetting rates strictly decrease
the unconditional MFPT (`⟨T_r⟩ < ⟨T₀⟩`). -/
theorem uncondMFPT_reset_lt_of_one_lt_uncondCV (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀)
    (hm : 0 < uncondMFPT P₀ T₀) (hcv : 1 < uncondCV P₀ T₀) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, uncondMFPTResetCurve P₀ T₀ r < uncondMFPT P₀ T₀ := by
  have hsq : 1 < uncondCV P₀ T₀ ^ 2 := by nlinarith [uncondCV_nonneg P₀ T₀]
  simpa [uncondMFPTResetCurve_zero] using exists_pos_lt_of_hasDerivWithinAt_neg
    (hasDerivWithinAt_uncondMFPTResetCurve_zero_cv P₀ hT hInt2 hm)
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsq))

/-- Unconditional `CV < 1` converse: if `CV < 1`, then small resetting rates strictly increase
the unconditional MFPT (`⟨T₀⟩ < ⟨T_r⟩`). -/
theorem uncondMFPT_lt_reset_of_uncondCV_lt_one (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀)
    (hm : 0 < uncondMFPT P₀ T₀) (hcv : uncondCV P₀ T₀ < 1) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, uncondMFPT P₀ T₀ < uncondMFPTResetCurve P₀ T₀ r := by
  have hsq : uncondCV P₀ T₀ ^ 2 < 1 := by nlinarith [uncondCV_nonneg P₀ T₀]
  simpa [uncondMFPTResetCurve_zero] using exists_pos_gt_of_hasDerivWithinAt_pos
    (hasDerivWithinAt_uncondMFPTResetCurve_zero_cv P₀ hT hInt2 hm)
    (mul_pos (by positivity) (sub_pos.mpr hsq))

/-- Universal conditional resetting criterion (Eq. `(2)` / `\label{main}`): if `Λ^σ < CV^σ`,
then small resetting rates strictly decrease the conditional MFPT (`⟨T_r^σ⟩ < ⟨T₀^σ⟩`). -/
theorem condMFPT_reset_lt_of_condThreshold_lt_condCV [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ)
    (hcrit : condThreshold P₀ T₀ O₀ σ < condCV P₀ T₀ O₀ σ) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, condMFPTResetCurve P₀ T₀ O₀ σ r < condMFPT P₀ T₀ O₀ σ := by
  have hsq : condThreshold P₀ T₀ O₀ σ ^ 2 < condCV P₀ T₀ O₀ σ ^ 2 :=
    sq_lt_sq' (by linarith [condThreshold_nonneg P₀ T₀ O₀ σ, condCV_nonneg P₀ T₀ O₀ σ]) hcrit
  simpa [condMFPTResetCurve_zero] using exists_pos_lt_of_hasDerivWithinAt_neg
    (hasDerivWithinAt_condMFPTResetCurve_zero P₀ hT hO σ hInt2 hε hm hc)
    (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (sub_neg.mpr hsq))

/-- Converse of the universal conditional resetting criterion: if `CV^σ < Λ^σ`, then small
resetting rates strictly increase the conditional MFPT (`⟨T₀^σ⟩ < ⟨T_r^σ⟩`). -/
theorem condMFPT_lt_reset_of_condCV_lt_condThreshold [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ)
    (hcrit : condCV P₀ T₀ O₀ σ < condThreshold P₀ T₀ O₀ σ) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, condMFPT P₀ T₀ O₀ σ < condMFPTResetCurve P₀ T₀ O₀ σ r := by
  have hsq : condCV P₀ T₀ O₀ σ ^ 2 < condThreshold P₀ T₀ O₀ σ ^ 2 :=
    sq_lt_sq' (by linarith [condThreshold_nonneg P₀ T₀ O₀ σ, condCV_nonneg P₀ T₀ O₀ σ]) hcrit
  simpa [condMFPTResetCurve_zero] using exists_pos_gt_of_hasDerivWithinAt_pos
    (hasDerivWithinAt_condMFPTResetCurve_zero P₀ hT hO σ hInt2 hε hm hc)
    (mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hsq))

/-- Resetting set-conditioned MFPT curve `r ↦ ⟨T_r^S⟩` extended at `r ≤ 0` by `⟨T₀^S⟩`. -/
def condMFPTSetResetCurve (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι)
    (r : ℝ) : ℝ :=
  if 0 < r then
    condMFPTSet (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) S
  else condMFPTSet P₀ T₀ O₀ S

/-- Definition equation for `condMFPTSetResetCurve`. -/
theorem condMFPTSetResetCurve_def (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condMFPTSetResetCurve P₀ T₀ O₀ S = fun r ↦
      if 0 < r then
        condMFPTSet (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) S
      else condMFPTSet P₀ T₀ O₀ S := by
  ext r; rw [condMFPTSetResetCurve]

/-- Evaluation equation for `condMFPTSetResetCurve`. -/
@[simp]
theorem condMFPTSetResetCurve_apply (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι)
    (r : ℝ) :
    condMFPTSetResetCurve P₀ T₀ O₀ S r =
      if 0 < r then
        condMFPTSet (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) S
      else condMFPTSet P₀ T₀ O₀ S := by
  rw [condMFPTSetResetCurve]

/-- Value of `condMFPTSetResetCurve` at `r = 0`. -/
theorem condMFPTSetResetCurve_zero (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι) :
    condMFPTSetResetCurve P₀ T₀ O₀ S 0 = condMFPTSet P₀ T₀ O₀ S := by
  simp [condMFPTSetResetCurve_apply]

/-- Value of `condMFPTSetResetCurve` for `r > 0`. -/
theorem condMFPTSetResetCurve_of_pos (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (S : Set ι)
    {r : ℝ} (hr : 0 < r) :
    condMFPTSetResetCurve P₀ T₀ O₀ S r =
      condMFPTSet (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) S := by
  simp [condMFPTSetResetCurve_apply, hr]

omit [MeasurableSpace Ω₀] in
private lemma resetExitOutcome_comp (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) {β : Type*} (f : ι → β)
    (ω : ℕ → Ω₀ × ℝ≥0) :
    resetExitOutcome T₀ (fun x ↦ f (O₀ x)) ω = f (resetExitOutcome T₀ O₀ ω) := by
  cases hc : resetCycleCount T₀ ω using ENat.recTopCoe with
  | top => simp [resetExitOutcome_of_eq_top _ hc]
  | coe n => simp [resetExitOutcome_of_eq_natCast _ hc]

/-- Reduction of `condMFPTSetResetCurve` to `Bool`-valued `condMFPTResetCurve` at `true`. -/
theorem condMFPTSetResetCurve_eq_condMFPTResetCurve_decide (P₀ : Measure Ω₀) (T₀ : Ω₀ → ℝ≥0)
    (O₀ : Ω₀ → ι) (S : Set ι) (r : ℝ) :
    condMFPTSetResetCurve P₀ T₀ O₀ S r =
      let _ := Classical.propDecidable
      condMFPTResetCurve P₀ T₀ (fun ω ↦ decide (O₀ ω ∈ S)) true r := by
  classical
  by_cases hr : 0 < r
  · rw [condMFPTSetResetCurve_of_pos P₀ T₀ O₀ S hr,
      condMFPTResetCurve_of_pos P₀ T₀ _ true hr,
      condMFPTSet_apply, condMFPT_apply]
    simp_rw [resetExitOutcome_comp T₀ O₀ (fun x ↦ decide (x ∈ S)), decide_eq_true_eq]
  · simp only [condMFPTSetResetCurve_apply, condMFPTResetCurve_apply, hr, ↓reduceIte,
      condMFPTSet_eq_condMFPT_decide]

private lemma measurable_decide_mem {O₀ : Ω₀ → ι} {S : Set ι}
    (hOS : MeasurableSet (O₀ ⁻¹' S)) :
    let _ := Classical.propDecidable
    Measurable (fun ω ↦ decide (O₀ ω ∈ S)) := by
  classical
  refine measurable_to_countable' fun b ↦ ?_
  cases b <;> [convert hOS.compl; convert hOS] <;> ext ω <;> simp

/-- Set-conditioned universal resetting criterion: if `Λ^S < CV^S`, then small resetting rates
strictly decrease the set-conditioned MFPT (`⟨T_r^S⟩ < ⟨T₀^S⟩`). -/
theorem condMFPTSet_reset_lt_of_condThresholdSet_lt_condCVSet
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} {S : Set ι} (hOS : MeasurableSet (O₀ ⁻¹' S))
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProbSet P₀ O₀ S)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPTSet P₀ T₀ O₀ S)
    (hcrit : condThresholdSet P₀ T₀ O₀ S < condCVSet P₀ T₀ O₀ S) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTSetResetCurve P₀ T₀ O₀ S r < condMFPTSet P₀ T₀ O₀ S := by
  classical
  rw [exitProbSet_eq_exitProb_decide] at hε
  rw [condMFPTSet_eq_condMFPT_decide] at hc ⊢
  rw [condThresholdSet_eq_condThreshold_decide, condCVSet_eq_condCV_decide] at hcrit
  obtain ⟨r₀, hr₀, hlt⟩ := condMFPT_reset_lt_of_condThreshold_lt_condCV P₀ hT
    (measurable_decide_mem hOS) true hInt2 hε hm hc hcrit
  exact ⟨r₀, hr₀, fun r hr ↦
    (condMFPTSetResetCurve_eq_condMFPTResetCurve_decide P₀ T₀ O₀ S r).symm ▸ hlt r hr⟩

/-- Set-conditioned converse criterion: if `CV^S < Λ^S`, then small resetting rates strictly
increase the set-conditioned MFPT (`⟨T₀^S⟩ < ⟨T_r^S⟩`). -/
theorem condMFPTSet_lt_reset_of_condCVSet_lt_condThresholdSet
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} {S : Set ι} (hOS : MeasurableSet (O₀ ⁻¹' S))
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProbSet P₀ O₀ S)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPTSet P₀ T₀ O₀ S)
    (hcrit : condCVSet P₀ T₀ O₀ S < condThresholdSet P₀ T₀ O₀ S) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTSet P₀ T₀ O₀ S < condMFPTSetResetCurve P₀ T₀ O₀ S r := by
  classical
  rw [exitProbSet_eq_exitProb_decide] at hε
  rw [condMFPTSet_eq_condMFPT_decide] at hc ⊢
  rw [condThresholdSet_eq_condThreshold_decide, condCVSet_eq_condCV_decide] at hcrit
  obtain ⟨r₀, hr₀, hlt⟩ := condMFPT_lt_reset_of_condCV_lt_condThreshold P₀ hT
    (measurable_decide_mem hOS) true hInt2 hε hm hc hcrit
  exact ⟨r₀, hr₀, fun r hr ↦
    (condMFPTSetResetCurve_eq_condMFPTResetCurve_decide P₀ T₀ O₀ S r).symm ▸ hlt r hr⟩

end UniversalCriteria

section TradeOffAndPreferentialBias

variable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]

private lemma exists_pos_and {P Q : ℝ → Prop}
    (hP : ∃ r₁ > 0, ∀ r ∈ Ioo 0 r₁, P r) (hQ : ∃ r₂ > 0, ∀ r ∈ Ioo 0 r₂, Q r) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, P r ∧ Q r :=
  let ⟨r₁, hr₁, h1⟩ := hP
  let ⟨r₂, hr₂, h2⟩ := hQ
  ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr ↦
    ⟨h1 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, h2 r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩⟩⟩

/-- Region I (`CV^σ > Λ^σ` and `CV > 1`, Section 2.3): small resetting rates strictly decrease
both the conditional MFPT and the unconditional MFPT. -/
theorem universalRegionI_dynamical [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ)
    (hcond : condThreshold P₀ T₀ O₀ σ < condCV P₀ T₀ O₀ σ) (huncond : 1 < uncondCV P₀ T₀) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTResetCurve P₀ T₀ O₀ σ r < condMFPT P₀ T₀ O₀ σ ∧
        uncondMFPTResetCurve P₀ T₀ r < uncondMFPT P₀ T₀ :=
  exists_pos_and
    (condMFPT_reset_lt_of_condThreshold_lt_condCV P₀ hT hO σ hInt2 hε hm hc hcond)
    (uncondMFPT_reset_lt_of_one_lt_uncondCV P₀ hT hInt2 hm huncond)

/-- Region II (`CV^σ > Λ^σ` and `CV < 1`, Section 2.3): small resetting rates strictly decrease
the conditional MFPT while strictly increasing the unconditional MFPT. -/
theorem universalRegionII_dynamical [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ)
    (hcond : condThreshold P₀ T₀ O₀ σ < condCV P₀ T₀ O₀ σ) (huncond : uncondCV P₀ T₀ < 1) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTResetCurve P₀ T₀ O₀ σ r < condMFPT P₀ T₀ O₀ σ ∧
        uncondMFPT P₀ T₀ < uncondMFPTResetCurve P₀ T₀ r :=
  exists_pos_and
    (condMFPT_reset_lt_of_condThreshold_lt_condCV P₀ hT hO σ hInt2 hε hm hc hcond)
    (uncondMFPT_lt_reset_of_uncondCV_lt_one P₀ hT hInt2 hm huncond)

/-- Region III (`CV^σ < Λ^σ` and `CV < 1`, Section 2.3): small resetting rates strictly increase
both the conditional MFPT and the unconditional MFPT. -/
theorem universalRegionIII_dynamical [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ)
    (hcond : condCV P₀ T₀ O₀ σ < condThreshold P₀ T₀ O₀ σ) (huncond : uncondCV P₀ T₀ < 1) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPT P₀ T₀ O₀ σ < condMFPTResetCurve P₀ T₀ O₀ σ r ∧
        uncondMFPT P₀ T₀ < uncondMFPTResetCurve P₀ T₀ r :=
  exists_pos_and
    (condMFPT_lt_reset_of_condCV_lt_condThreshold P₀ hT hO σ hInt2 hε hm hc hcond)
    (uncondMFPT_lt_reset_of_uncondCV_lt_one P₀ hT hInt2 hm huncond)

/-- Region IV (`CV^σ < Λ^σ` and `CV > 1`, Section 2.3): small resetting rates strictly increase
the conditional MFPT while strictly decreasing the unconditional MFPT. -/
theorem universalRegionIV_dynamical [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀) (hε : 0 < exitProb P₀ O₀ σ)
    (hm : 0 < uncondMFPT P₀ T₀) (hc : 0 < condMFPT P₀ T₀ O₀ σ)
    (hcond : condCV P₀ T₀ O₀ σ < condThreshold P₀ T₀ O₀ σ) (huncond : 1 < uncondCV P₀ T₀) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPT P₀ T₀ O₀ σ < condMFPTResetCurve P₀ T₀ O₀ σ r ∧
        uncondMFPTResetCurve P₀ T₀ r < uncondMFPT P₀ T₀ :=
  exists_pos_and
    (condMFPT_lt_reset_of_condCV_lt_condThreshold P₀ hT hO σ hInt2 hε hm hc hcond)
    (uncondMFPT_reset_lt_of_one_lt_uncondCV P₀ hT hInt2 hm huncond)

/-- Preferential biasing between outcomes (Eq. `(\ref{eq:preferential})`, Section 2.4): if
`CV^{σ₁} > Λ^{σ₁}` and `CV^{σ₂} < Λ^{σ₂}`, then small resetting rates expedite desired outcome
`σ₁` while prolonging undesired outcome `σ₂`. -/
theorem preferentialBias_outcome [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ₁ σ₂ : ι)
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀)
    (hε₁ : 0 < exitProb P₀ O₀ σ₁) (hε₂ : 0 < exitProb P₀ O₀ σ₂)
    (hm : 0 < uncondMFPT P₀ T₀)
    (hc₁ : 0 < condMFPT P₀ T₀ O₀ σ₁) (hc₂ : 0 < condMFPT P₀ T₀ O₀ σ₂)
    (hcrit₁ : condThreshold P₀ T₀ O₀ σ₁ < condCV P₀ T₀ O₀ σ₁)
    (hcrit₂ : condCV P₀ T₀ O₀ σ₂ < condThreshold P₀ T₀ O₀ σ₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTResetCurve P₀ T₀ O₀ σ₁ r < condMFPT P₀ T₀ O₀ σ₁ ∧
        condMFPT P₀ T₀ O₀ σ₂ < condMFPTResetCurve P₀ T₀ O₀ σ₂ r :=
  exists_pos_and
    (condMFPT_reset_lt_of_condThreshold_lt_condCV P₀ hT hO σ₁ hInt2 hε₁ hm hc₁ hcrit₁)
    (condMFPT_lt_reset_of_condCV_lt_condThreshold P₀ hT hO σ₂ hInt2 hε₂ hm hc₂ hcrit₂)

/-- Preferential biasing favoring desired outcome set `S₁` over undesired set `S₂`
(Section 2.4). -/
theorem preferentialBias_set_favor
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} {S₁ S₂ : Set ι}
    (hOS₁ : MeasurableSet (O₀ ⁻¹' S₁)) (hOS₂ : MeasurableSet (O₀ ⁻¹' S₂))
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀)
    (hε₁ : 0 < exitProbSet P₀ O₀ S₁) (hε₂ : 0 < exitProbSet P₀ O₀ S₂)
    (hm : 0 < uncondMFPT P₀ T₀)
    (hc₁ : 0 < condMFPTSet P₀ T₀ O₀ S₁) (hc₂ : 0 < condMFPTSet P₀ T₀ O₀ S₂)
    (hcrit₁ : condThresholdSet P₀ T₀ O₀ S₁ < condCVSet P₀ T₀ O₀ S₁)
    (hcrit₂ : condCVSet P₀ T₀ O₀ S₂ < condThresholdSet P₀ T₀ O₀ S₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTSetResetCurve P₀ T₀ O₀ S₁ r < condMFPTSet P₀ T₀ O₀ S₁ ∧
        condMFPTSet P₀ T₀ O₀ S₂ < condMFPTSetResetCurve P₀ T₀ O₀ S₂ r :=
  exists_pos_and
    (condMFPTSet_reset_lt_of_condThresholdSet_lt_condCVSet P₀ hT hOS₁ hInt2 hε₁ hm hc₁ hcrit₁)
    (condMFPTSet_lt_reset_of_condCVSet_lt_condThresholdSet P₀ hT hOS₂ hInt2 hε₂ hm hc₂ hcrit₂)

/-- Simultaneous expedition of two desired outcome sets `S₁` and `S₂` (Section 2.4). -/
theorem preferentialBias_set_both
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {O₀ : Ω₀ → ι} {S₁ S₂ : Set ι}
    (hOS₁ : MeasurableSet (O₀ ⁻¹' S₁)) (hOS₂ : MeasurableSet (O₀ ⁻¹' S₂))
    (hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) P₀)
    (hε₁ : 0 < exitProbSet P₀ O₀ S₁) (hε₂ : 0 < exitProbSet P₀ O₀ S₂)
    (hm : 0 < uncondMFPT P₀ T₀)
    (hc₁ : 0 < condMFPTSet P₀ T₀ O₀ S₁) (hc₂ : 0 < condMFPTSet P₀ T₀ O₀ S₂)
    (hcrit₁ : condThresholdSet P₀ T₀ O₀ S₁ < condCVSet P₀ T₀ O₀ S₁)
    (hcrit₂ : condThresholdSet P₀ T₀ O₀ S₂ < condCVSet P₀ T₀ O₀ S₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      condMFPTSetResetCurve P₀ T₀ O₀ S₁ r < condMFPTSet P₀ T₀ O₀ S₁ ∧
        condMFPTSetResetCurve P₀ T₀ O₀ S₂ r < condMFPTSet P₀ T₀ O₀ S₂ :=
  exists_pos_and
    (condMFPTSet_reset_lt_of_condThresholdSet_lt_condCVSet P₀ hT hOS₁ hInt2 hε₁ hm hc₁ hcrit₁)
    (condMFPTSet_reset_lt_of_condThresholdSet_lt_condCVSet P₀ hT hOS₂ hInt2 hε₂ hm hc₂ hcrit₂)

end TradeOffAndPreferentialBias

section Witness

/-- Non-vacuity witness on `Ω₀ = Fin 3` with `ι = Bool` jointly inhabiting all hypotheses of
the universal conditional criteria, dynamical trade-off Regions I–IV, and preferential biasing. -/
theorem exists_universalCriterion_witness :
    ∃ (P₀ : Measure (Fin 3)) (_ : IsProbabilityMeasure P₀)
      (T₁ T₂ : Fin 3 → ℝ≥0) (O₀ : Fin 3 → Bool),
      Measurable T₁ ∧ Measurable T₂ ∧ Measurable O₀ ∧
      0 < exitProb P₀ O₀ true ∧ 0 < exitProb P₀ O₀ false ∧
      0 < uncondMFPT P₀ T₁ ∧ 0 < condMFPT P₀ T₁ O₀ true ∧ 0 < condMFPT P₀ T₁ O₀ false ∧
      0 < uncondMFPT P₀ T₂ ∧ 0 < condMFPT P₀ T₂ O₀ true ∧ 0 < condMFPT P₀ T₂ O₀ false ∧
      (condThreshold P₀ T₁ O₀ true < condCV P₀ T₁ O₀ true ∧ uncondCV P₀ T₁ < 1) ∧
      (condCV P₀ T₁ O₀ false < condThreshold P₀ T₁ O₀ false ∧ uncondCV P₀ T₁ < 1) ∧
      (condThreshold P₀ T₂ O₀ true < condCV P₀ T₂ O₀ true ∧ 1 < uncondCV P₀ T₂) ∧
      (condCV P₀ T₂ O₀ false < condThreshold P₀ T₂ O₀ false ∧ 1 < uncondCV P₀ T₂) := by
  let P₀ : Measure (Fin 3) := (1 / 3 : ℝ≥0∞) • Measure.count
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    rw [smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hInt : ∀ f : Fin 3 → ℝ, ∫ i, f i ∂P₀ = (f 0 + f 1 + f 2) / 3 := fun f ↦ by
    rw [integral_smul_measure, integral_count, Fin.sum_univ_three, smul_eq_mul,
      show ((1 / 3 : ℝ≥0∞)).toReal = 1 / 3 by simp]; ring
  let T₁ : Fin 3 → ℝ≥0 := ![1, 9, 2]
  let T₂ : Fin 3 → ℝ≥0 := ![1, 15, 2]
  let O₀ : Fin 3 → Bool := fun i ↦ decide (i.val < 2)
  have hsetT : {i : Fin 3 | O₀ i = true} = (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i; fin_cases i <;> simp [O₀]
  have hsetF : {i : Fin 3 | O₀ i = false} = (↑({2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext i; fin_cases i <;> simp [O₀]
  have hεT : exitProb P₀ O₀ true = 2 / 3 := by
    rw [exitProb_apply, hsetT, measureReal_def, smul_apply, Measure.count_apply_finset]; norm_num
  have hεF : exitProb P₀ O₀ false = 1 / 3 := by
    rw [exitProb_apply, hsetF, measureReal_def, smul_apply, Measure.count_apply_finset]; norm_num
  have hsiT : ∀ f : Fin 3 → ℝ, (∫ i in {i | O₀ i = true}, f i ∂P₀) = (f 0 + f 1) / 3 := fun f ↦ by
    rw [← integral_indicator (MeasurableSet.of_discrete), hInt]; simp [hsetT]
  have hsiF : ∀ f : Fin 3 → ℝ, (∫ i in {i | O₀ i = false}, f i ∂P₀) = f 2 / 3 := fun f ↦ by
    rw [← integral_indicator (MeasurableSet.of_discrete), hInt]; simp [hsetF]
  have hm1 : uncondMFPT P₀ T₁ = 4 := by simp [hInt, T₁]; norm_num
  have hs1 : uncondMoment 2 P₀ T₁ = 86 / 3 := by simp [hInt, T₁]; norm_num
  have hm2 : uncondMFPT P₀ T₂ = 6 := by simp [hInt, T₂]; norm_num
  have hs2 : uncondMoment 2 P₀ T₂ = 230 / 3 := by simp [hInt, T₂]; norm_num
  have hc1T : condMFPT P₀ T₁ O₀ true = 5 := by
    rw [condMFPT_eq_setIntegral_div, hsiT, hεT]; simp [T₁]; norm_num
  have hcs1T : condMoment 2 P₀ T₁ O₀ true = 41 := by
    rw [condMoment_eq_setIntegral_div, hsiT, hεT]; simp [T₁]; norm_num
  have hc2T : condMFPT P₀ T₂ O₀ true = 8 := by
    rw [condMFPT_eq_setIntegral_div, hsiT, hεT]; simp [T₂]; norm_num
  have hcs2T : condMoment 2 P₀ T₂ O₀ true = 113 := by
    rw [condMoment_eq_setIntegral_div, hsiT, hεT]; simp [T₂]; norm_num
  have hc1F : condMFPT P₀ T₁ O₀ false = 2 := by
    rw [condMFPT_eq_setIntegral_div, hsiF, hεF]; simp [T₁]
  have hcs1F : condMoment 2 P₀ T₁ O₀ false = 4 := by
    rw [condMoment_eq_setIntegral_div, hsiF, hεF]; simp [T₁]; norm_num
  have hc2F : condMFPT P₀ T₂ O₀ false = 2 := by
    rw [condMFPT_eq_setIntegral_div, hsiF, hεF]; simp [T₂]
  have hcs2F : condMoment 2 P₀ T₂ O₀ false = 4 := by
    rw [condMoment_eq_setIntegral_div, hsiF, hεF]; simp [T₂]; norm_num
  have hcv1 : uncondCV P₀ T₁ = Real.sqrt (19 / 24) := by
    rw [uncondCV_apply, hs1, hm1, show (86 / 3 - 4 ^ 2 : ℝ) = 19 / 24 * 4 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hcv2 : uncondCV P₀ T₂ = Real.sqrt (61 / 54) := by
    rw [uncondCV_apply, hs2, hm2, show (230 / 3 - 6 ^ 2 : ℝ) = 61 / 54 * 6 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hcv1_lt : uncondCV P₀ T₁ < 1 := by rw [hcv1, Real.sqrt_lt' one_pos]; norm_num
  have hcv2_gt : 1 < uncondCV P₀ T₂ := by
    rw [hcv2, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hccv1T : condCV P₀ T₁ O₀ true = 4 / 5 := by
    rw [condCV_apply, hcs1T, hc1T, show (41 - 5 ^ 2 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hccv1F : condCV P₀ T₁ O₀ false = 0 := by rw [condCV_apply, hcs1F, hc1F]; norm_num
  have hccv2T : condCV P₀ T₂ O₀ true = 7 / 8 := by
    rw [condCV_apply, hcs2T, hc2T, show (113 - 8 ^ 2 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hccv2F : condCV P₀ T₂ O₀ false = 0 := by rw [condCV_apply, hcs2F, hc2F]; norm_num
  refine ⟨P₀, hP₀, T₁, T₂, O₀, .of_discrete, .of_discrete, .of_discrete,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, ⟨?_, hcv1_lt⟩, ⟨?_, hcv1_lt⟩, ⟨?_, hcv2_gt⟩, ⟨?_, hcv2_gt⟩⟩
  · rw [condThreshold_apply, hm1, hc1T, hcv1, Real.sq_sqrt (by norm_num), hccv1T,
      Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [hccv1F, condThreshold_apply, hm1, hc1F, hcv1, Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_pos.mpr (by norm_num)
  · rw [condThreshold_apply, hm2, hc2T, hcv2, Real.sq_sqrt (by norm_num), hccv2T,
      Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [hccv2F, condThreshold_apply, hm2, hc2F, hcv2, Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_pos.mpr (by norm_num)

end Witness

end Papers.arxiv_2502_09127
