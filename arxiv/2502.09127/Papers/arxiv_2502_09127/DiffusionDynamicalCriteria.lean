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

public import Papers.arxiv_2502_09127.DiffusionResetting
public import Papers.arxiv_2502_09127.UniversalCriterion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamical Speedup, Prolongation, Phase Diagrams, and Preferential Biasing for 1D Diffusion

End-to-end dynamical criteria for stochastic resetting of 1D Brownian diffusion in `[0, l]`,
bridging the abstract universal resetting criterion (`UniversalCriterion`) and the 1D Brownian
exit/resetting bridge (`DiffusionResetting`) (`arXiv:2502.09127v2`, Section 3 and Appendix D).

## Main declarations

* `Papers.«arxiv-2502.09127».brownian_uncondCV_eq`,
  `Papers.«arxiv-2502.09127».brownian_right_condCV_eq`,
  `Papers.«arxiv-2502.09127».brownian_right_condThreshold_eq`,
  `Papers.«arxiv-2502.09127».brownian_left_condCV_eq`,
  `Papers.«arxiv-2502.09127».brownian_left_condThreshold_eq`,
  `Papers.«arxiv-2502.09127».brownian_right_condThresholdCrit_eq`,
  `Papers.«arxiv-2502.09127».brownian_left_condThresholdCrit_eq`:
  exact identifications of `uncondCV`, `condCV`, `condThreshold`, and `condThresholdCrit` for 1D
  Brownian exit (`Eqs. (15)`, `(20)`--`(21)`).
* `Papers.«arxiv-2502.09127».diffusion_uncond_expedited`,
  `Papers.«arxiv-2502.09127».diffusion_uncond_prolonged`,
  `Papers.«arxiv-2502.09127».diffusion_right_expedited`,
  `Papers.«arxiv-2502.09127».diffusion_right_prolonged`,
  `Papers.«arxiv-2502.09127».diffusion_left_expedited`,
  `Papers.«arxiv-2502.09127».diffusion_left_prolonged`:
  dynamical speedup and prolongation intervals for unconditional and boundary-conditioned
  resetting MFPTs (`Section 3.1`).
* `Papers.«arxiv-2502.09127».diffusion_rightRegionI_dynamical`..`IV`,
  `Papers.«arxiv-2502.09127».diffusion_leftRegionI_dynamical`..`IV`:
  dynamical characterizations of phase-diagram Regions I--IV for right (`Section 3.2`, Fig. 2)
  and left (`Appendix D`, Fig. 2-minus) absorbing boundaries.
* `Papers.«arxiv-2502.09127».diffusion_preferRightOverLeft_dynamical`,
  `Papers.«arxiv-2502.09127».diffusion_preferLeftOverRight_dynamical`:
  dynamical preferential biasing intervals between right and left exits (`Section 3.3`,
  `Eq. (24)`, Fig. 5).
* `Papers.«arxiv-2502.09127».exists_diffusionDynamical_witness`:
  concrete non-vacuity witness at `D = 1 / 2`, `l = 5` on `stdWienerInfinitePi` and
  `gluedWienerProcess`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

open scoped Papers.arxiv_2502_09127

/-! ## 1. Brownian Exit Coefficients of Variation and Thresholds (Eqs. (15), (20)–(21)) -/

section BrownianCVAndThresholds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma sqrt_sub_sq_div_eq_sqrt_div_sq {a b : ℝ} (hab : b ^ 2 ≤ a) (hb : 0 < b) :
    Real.sqrt (a - b ^ 2) / b = Real.sqrt ((a - b ^ 2) / b ^ 2) := by
  rw [Real.sqrt_div (sub_nonneg.mpr hab), Real.sqrt_sq hb.le]

private lemma brownian_exit_moments_setup (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    IsProbabilityMeasure P ∧ 0 < l ∧ x₀ / l ∈ Set.Ioo 0 1 ∧
      Measurable (intervalExitTimeNNReal D l x₀ W) ∧
      Integrable (fun ω ↦ (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2) P := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  have hT_meas := measurable_intervalExitTimeNNReal D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont
  exact ⟨hP, hl_pos, hu, hT_meas, integrable_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀⟩

/-- Unconditional coefficient of variation `uncondCV` of the 1D Brownian interval exit time
equals `diffUncondCV (x₀ / l)`. -/
theorem brownian_uncondCV_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    uncondCV P (intervalExitTimeNNReal D l x₀ W) = diffUncondCV (x₀ / l) := by
  obtain ⟨_, hl_pos, hu, hT_meas, hInt2⟩ :=
    brownian_exit_moments_setup hW hcont h0 hD hx₀
  have hm : 0 < uncondMFPT P (intervalExitTimeNNReal D l x₀ W) := by
    rw [uncondMFPT_apply, integral_intervalExitTimeNNReal hW hcont h0 hD hx₀]
    exact diffUncondMean_pos hD hl_pos hu
  rw [uncondCV_apply,
    sqrt_sub_sq_div_eq_sqrt_div_sq (uncondMFPT_sq_le_uncondMoment_two P hT_meas hInt2) hm]
  simpa [uncondMoment_apply, uncondMFPT_apply] using
    cv_intervalExitTimeNNReal hW hcont h0 hD hx₀

/-- Conditional coefficient of variation `CV⁺` of the 1D Brownian interval exit time given
right-boundary exit (`x = l`) equals `diffRightCondCV (x₀ / l)` (`Eq. (20)`). -/
theorem brownian_right_condCV_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    condCV P (intervalExitTimeNNReal D l x₀ W) (intervalExitOutcome D l x₀ W) ExitSide.right =
      diffRightCondCV (x₀ / l) := by
  obtain ⟨_, hl_pos, hu, hT_meas, hInt2⟩ :=
    brownian_exit_moments_setup hW hcont h0 hD hx₀
  have hε : 0 < exitProb P (intervalExitOutcome D l x₀ W) ExitSide.right := by
    rw [exitProb_apply, probReal_intervalExitOutcome_right hW hcont h0 hD hx₀]
    exact div_pos hx₀.1 hl_pos
  have hc : 0 < condMFPT P (intervalExitTimeNNReal D l x₀ W)
      (intervalExitOutcome D l x₀ W) ExitSide.right := by
    rw [condMFPT_apply, integral_cond_right_intervalExitTimeNNReal hW hcont h0 hD hx₀]
    exact diffRightMean_pos hD hl_pos hu
  rw [condCV_apply, sqrt_sub_sq_div_eq_sqrt_div_sq
    (condMFPT_sq_le_condMoment_two P hT_meas _ ExitSide.right hε hInt2) hc]
  simpa [condMoment_apply, condMFPT_apply] using
    cond_right_cv_intervalExitTimeNNReal hW hcont h0 hD hx₀

/-- Conditional resetting threshold `Λ⁺` of the 1D Brownian interval exit time given
right-boundary exit (`x = l`) equals `diffRightThreshold (x₀ / l)` (`Eq. (20)`). -/
theorem brownian_right_condThreshold_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    condThreshold P (intervalExitTimeNNReal D l x₀ W)
      (intervalExitOutcome D l x₀ W) ExitSide.right =
      diffRightThreshold (x₀ / l) := by
  rw [condThreshold_apply, brownian_uncondCV_eq hW hcont h0 hD hx₀, uncondMFPT_apply,
    condMFPT_apply, ← cv_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact cond_right_threshold_intervalExitTimeNNReal hW hcont h0 hD hx₀

/-- Conditional coefficient of variation `CV⁻` of the 1D Brownian interval exit time given
left-boundary exit (`x = 0`) equals `diffLeftCondCV (x₀ / l)` (`Eq. (21)`). -/
theorem brownian_left_condCV_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    condCV P (intervalExitTimeNNReal D l x₀ W) (intervalExitOutcome D l x₀ W) ExitSide.left =
      diffLeftCondCV (x₀ / l) := by
  obtain ⟨_, hl_pos, hu, hT_meas, hInt2⟩ :=
    brownian_exit_moments_setup hW hcont h0 hD hx₀
  have hε : 0 < exitProb P (intervalExitOutcome D l x₀ W) ExitSide.left := by
    rw [exitProb_apply, probReal_intervalExitOutcome_left hW hcont h0 hD hx₀]
    exact sub_pos.mpr ((div_lt_one hl_pos).mpr hx₀.2)
  have hc : 0 < condMFPT P (intervalExitTimeNNReal D l x₀ W)
      (intervalExitOutcome D l x₀ W) ExitSide.left := by
    rw [condMFPT_apply, integral_cond_left_intervalExitTimeNNReal hW hcont h0 hD hx₀]
    exact diffLeftMean_pos hD hl_pos hu
  rw [condCV_apply, sqrt_sub_sq_div_eq_sqrt_div_sq
    (condMFPT_sq_le_condMoment_two P hT_meas _ ExitSide.left hε hInt2) hc]
  simpa [condMoment_apply, condMFPT_apply] using
    cond_left_cv_intervalExitTimeNNReal hW hcont h0 hD hx₀

/-- Conditional resetting threshold `Λ⁻` of the 1D Brownian interval exit time given
left-boundary exit (`x = 0`) equals `diffLeftThreshold (x₀ / l)` (`Eq. (21)`). -/
theorem brownian_left_condThreshold_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    condThreshold P (intervalExitTimeNNReal D l x₀ W)
      (intervalExitOutcome D l x₀ W) ExitSide.left =
      diffLeftThreshold (x₀ / l) := by
  rw [condThreshold_apply, brownian_uncondCV_eq hW hcont h0 hD hx₀, uncondMFPT_apply,
    condMFPT_apply, ← cv_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact cond_left_threshold_intervalExitTimeNNReal hW hcont h0 hD hx₀

/-- Critical threshold `Λ_c^+ = 3 u / (1 + u)` at `CV = 1` for right-boundary exit (`Eq. (15)`). -/
theorem brownian_right_condThresholdCrit_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    condThresholdCrit P (intervalExitTimeNNReal D l x₀ W)
      (intervalExitOutcome D l x₀ W) ExitSide.right =
      3 * (x₀ / l) / (1 + x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [condThresholdCrit_apply, uncondMFPT_apply, condMFPT_apply,
    integral_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_cond_right_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffUncondMean_div_diffRightMean hD.ne' hl_pos.ne' hu

/-- Critical threshold `Λ_c^- = 3 (1 - u) / (2 - u)` at `CV = 1` for left-boundary exit
(`Eq. (15)`). -/
theorem brownian_left_condThresholdCrit_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    condThresholdCrit P (intervalExitTimeNNReal D l x₀ W)
      (intervalExitOutcome D l x₀ W) ExitSide.left =
      3 * (1 - x₀ / l) / (2 - x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [condThresholdCrit_apply, uncondMFPT_apply, condMFPT_apply,
    integral_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_cond_left_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffUncondMean_div_diffLeftMean hD.ne' hl_pos.ne' hu

end BrownianCVAndThresholds

/-! ## 2. Dynamical Speedup and Prolongation for 1D Diffusion (Section 3.1) -/

section DynamicalSpeedupAndProlongation

private lemma gluedWiener_scaled_setup {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) :
    let x₀ := u * l
    let T₀ := intervalExitTimeNNReal D l x₀ gluedWienerProcess
    let O₀ := intervalExitOutcome D l x₀ gluedWienerProcess
    IsProbabilityMeasure stdWienerInfinitePi ∧
      Measurable T₀ ∧ Measurable O₀ ∧
      Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) stdWienerInfinitePi ∧
      0 < exitProb stdWienerInfinitePi O₀ ExitSide.right ∧
      0 < exitProb stdWienerInfinitePi O₀ ExitSide.left ∧
      0 < uncondMFPT stdWienerInfinitePi T₀ ∧
      0 < condMFPT stdWienerInfinitePi T₀ O₀ ExitSide.right ∧
      0 < condMFPT stdWienerInfinitePi T₀ O₀ ExitSide.left ∧
      uncondMFPT stdWienerInfinitePi T₀ = diffUncondMean D l u ∧
      condMFPT stdWienerInfinitePi T₀ O₀ ExitSide.right = diffRightMean D l u ∧
      condMFPT stdWienerInfinitePi T₀ O₀ ExitSide.left = diffLeftMean D l u ∧
      uncondCV stdWienerInfinitePi T₀ = diffUncondCV u ∧
      condCV stdWienerInfinitePi T₀ O₀ ExitSide.right = diffRightCondCV u ∧
      condThreshold stdWienerInfinitePi T₀ O₀ ExitSide.right = diffRightThreshold u ∧
      condCV stdWienerInfinitePi T₀ O₀ ExitSide.left = diffLeftCondCV u ∧
      condThreshold stdWienerInfinitePi T₀ O₀ ExitSide.left = diffLeftThreshold u ∧
      (∀ {r : ℝ}, 0 < r →
        uncondMFPTResetCurve stdWienerInfinitePi T₀ r = diffResetUncondMFPT D l u r ∧
        condMFPTResetCurve stdWienerInfinitePi T₀ O₀ ExitSide.right r =
          diffResetRightMFPT D l u r ∧
        condMFPTResetCurve stdWienerInfinitePi T₀ O₀ ExitSide.left r =
          diffResetLeftMFPT D l u r) := by
  intro x₀ T₀ O₀
  let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hP : IsProbabilityMeasure stdWienerInfinitePi := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hx₀ : x₀ ∈ Set.Ioo 0 l := ⟨mul_pos hu.1 hl, (mul_lt_iff_lt_one_left hl).mpr hu.2⟩
  have hux : x₀ / l = u := mul_div_cancel_right₀ u hl.ne'
  have hW_meas : ∀ t, Measurable (gluedWienerProcess t) :=
    fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl
  have hT_meas : Measurable T₀ :=
    measurable_intervalExitTimeNNReal D l x₀ hW_meas continuous_gluedWienerProcess
  have hO_meas : Measurable O₀ :=
    measurable_intervalExitOutcome D l x₀ hW_meas continuous_gluedWienerProcess
  have hInt2 : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ 2) stdWienerInfinitePi :=
    integrable_sq_intervalExitTimeNNReal hW continuous_gluedWienerProcess
      gluedWienerProcess_zero hD hx₀
  have hm_eq : uncondMFPT stdWienerInfinitePi T₀ = diffUncondMean D l u := by
    rw [uncondMFPT_apply,
      integral_intervalExitTimeNNReal hW continuous_gluedWienerProcess gluedWienerProcess_zero
        hD hx₀, hux]
  have hrm_eq : condMFPT stdWienerInfinitePi T₀ O₀ ExitSide.right = diffRightMean D l u := by
    rw [condMFPT_apply,
      integral_cond_right_intervalExitTimeNNReal hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀, hux]
  have hlm_eq : condMFPT stdWienerInfinitePi T₀ O₀ ExitSide.left = diffLeftMean D l u := by
    rw [condMFPT_apply,
      integral_cond_left_intervalExitTimeNNReal hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀, hux]
  refine ⟨hP, hT_meas, hO_meas, hInt2, ?_, ?_, ?_, ?_, ?_, hm_eq, hrm_eq, hlm_eq,
    ?_, ?_, ?_, ?_, ?_, fun {r} hr ↦ ?_⟩
  · rw [exitProb_apply, probReal_intervalExitOutcome_right hW continuous_gluedWienerProcess
      gluedWienerProcess_zero hD hx₀, hux]; exact hu.1
  · rw [exitProb_apply, probReal_intervalExitOutcome_left hW continuous_gluedWienerProcess
      gluedWienerProcess_zero hD hx₀, hux]; exact sub_pos.mpr hu.2
  · rw [hm_eq]; exact diffUncondMean_pos hD hl hu
  · rw [hrm_eq]; exact diffRightMean_pos hD hl hu
  · rw [hlm_eq]; exact diffLeftMean_pos hD hl hu
  · rw [brownian_uncondCV_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero hD hx₀, hux]
  · rw [brownian_right_condCV_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
      hD hx₀, hux]
  · rw [brownian_right_condThreshold_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
      hD hx₀, hux]
  · rw [brownian_left_condCV_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
      hD hx₀, hux]
  · rw [brownian_left_condThreshold_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
      hD hx₀, hux]
  · refine ⟨?_, ?_, ?_⟩
    · rw [uncondMFPTResetCurve_of_pos _ _ hr,
        brownian_uncondMFPT_reset_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
          hD hx₀ hr, hux]
    · rw [condMFPTResetCurve_of_pos _ _ _ _ hr,
        brownian_rightMFPT_reset_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
          hD hx₀ hr, hux]
    · rw [condMFPTResetCurve_of_pos _ _ _ _ hr,
        brownian_leftMFPT_reset_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
          hD hx₀ hr, hux]

private lemma diffResetUncondMFPT_lt_of_one_lt_cv {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hcv : 1 < diffUncondCV u) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffResetUncondMFPT D l u r < diffUncondMean D l u := by
  obtain ⟨_, hT, _, hInt2, _, _, hm_pos, _, _, hm_eq, _, _, hcv_eq, _, _, _, _, hcurve⟩ :=
    gluedWiener_scaled_setup hD hl hu
  obtain ⟨r₀, hr₀, hlt⟩ := uncondMFPT_reset_lt_of_one_lt_uncondCV stdWienerInfinitePi hT hInt2
    hm_pos (hcv_eq ▸ hcv)
  exact ⟨r₀, hr₀, fun r hr ↦ by rw [← (hcurve hr.1).1, ← hm_eq]; exact hlt r hr⟩

private lemma diffUncondMean_lt_diffResetUncondMFPT_of_cv_lt_one {D l u : ℝ} (hD : 0 < D)
    (hl : 0 < l) (hu : u ∈ Set.Ioo 0 1) (hcv : diffUncondCV u < 1) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffUncondMean D l u < diffResetUncondMFPT D l u r := by
  obtain ⟨_, hT, _, hInt2, _, _, hm_pos, _, _, hm_eq, _, _, hcv_eq, _, _, _, _, hcurve⟩ :=
    gluedWiener_scaled_setup hD hl hu
  obtain ⟨r₀, hr₀, hlt⟩ := uncondMFPT_lt_reset_of_uncondCV_lt_one stdWienerInfinitePi hT hInt2
    hm_pos (hcv_eq ▸ hcv)
  exact ⟨r₀, hr₀, fun r hr ↦ by rw [← (hcurve hr.1).1, ← hm_eq]; exact hlt r hr⟩

private lemma diffResetRightMFPT_lt_of_threshold_lt_cv {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hcrit : diffRightThreshold u < diffRightCondCV u) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffResetRightMFPT D l u r < diffRightMean D l u := by
  obtain ⟨_, hT, hO, hInt2, hε, _, hm_pos, hc_pos, _, _, hrm_eq, _, _, hcv_eq, hth_eq, _, _,
    hcurve⟩ := gluedWiener_scaled_setup hD hl hu
  obtain ⟨r₀, hr₀, hlt⟩ := condMFPT_reset_lt_of_condThreshold_lt_condCV stdWienerInfinitePi
    hT hO ExitSide.right hInt2 hε hm_pos hc_pos (hth_eq ▸ hcv_eq ▸ hcrit)
  exact ⟨r₀, hr₀, fun r hr ↦ by rw [← (hcurve hr.1).2.1, ← hrm_eq]; exact hlt r hr⟩

private lemma diffRightMean_lt_diffResetRightMFPT_of_cv_lt_threshold {D l u : ℝ} (hD : 0 < D)
    (hl : 0 < l) (hu : u ∈ Set.Ioo 0 1) (hcrit : diffRightCondCV u < diffRightThreshold u) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffRightMean D l u < diffResetRightMFPT D l u r := by
  obtain ⟨_, hT, hO, hInt2, hε, _, hm_pos, hc_pos, _, _, hrm_eq, _, _, hcv_eq, hth_eq, _, _,
    hcurve⟩ := gluedWiener_scaled_setup hD hl hu
  obtain ⟨r₀, hr₀, hlt⟩ := condMFPT_lt_reset_of_condCV_lt_condThreshold stdWienerInfinitePi
    hT hO ExitSide.right hInt2 hε hm_pos hc_pos (hth_eq ▸ hcv_eq ▸ hcrit)
  exact ⟨r₀, hr₀, fun r hr ↦ by rw [← (hcurve hr.1).2.1, ← hrm_eq]; exact hlt r hr⟩

private lemma diffResetLeftMFPT_lt_of_threshold_lt_cv {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 1) (hcrit : diffLeftThreshold u < diffLeftCondCV u) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffResetLeftMFPT D l u r < diffLeftMean D l u := by
  obtain ⟨_, hT, hO, hInt2, _, hε, hm_pos, _, hc_pos, _, _, hlm_eq, _, _, _, hcv_eq, hth_eq,
    hcurve⟩ := gluedWiener_scaled_setup hD hl hu
  obtain ⟨r₀, hr₀, hlt⟩ := condMFPT_reset_lt_of_condThreshold_lt_condCV stdWienerInfinitePi
    hT hO ExitSide.left hInt2 hε hm_pos hc_pos (hth_eq ▸ hcv_eq ▸ hcrit)
  exact ⟨r₀, hr₀, fun r hr ↦ by rw [← (hcurve hr.1).2.2, ← hlm_eq]; exact hlt r hr⟩

private lemma diffLeftMean_lt_diffResetLeftMFPT_of_cv_lt_threshold {D l u : ℝ} (hD : 0 < D)
    (hl : 0 < l) (hu : u ∈ Set.Ioo 0 1) (hcrit : diffLeftCondCV u < diffLeftThreshold u) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffLeftMean D l u < diffResetLeftMFPT D l u r := by
  obtain ⟨_, hT, hO, hInt2, _, hε, hm_pos, _, hc_pos, _, _, hlm_eq, _, _, _, hcv_eq, hth_eq,
    hcurve⟩ := gluedWiener_scaled_setup hD hl hu
  obtain ⟨r₀, hr₀, hlt⟩ := condMFPT_lt_reset_of_condCV_lt_condThreshold stdWienerInfinitePi
    hT hO ExitSide.left hInt2 hε hm_pos hc_pos (hth_eq ▸ hcv_eq ▸ hcrit)
  exact ⟨r₀, hr₀, fun r hr ↦ by rw [← (hcurve hr.1).2.2, ← hlm_eq]; exact hlt r hr⟩

private lemma mem_Ioo_zero_one_of_uncond_expedited {u : ℝ}
    (hu : u ∈ Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo diffUncondCritPlus 1) :
    u ∈ Set.Ioo 0 1 := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  rcases hu with ⟨h0, hm⟩ | ⟨hp, h1⟩
  · exact ⟨h0, by linarith⟩
  · exact ⟨by linarith, h1⟩

/-- Unconditional dynamical speedup: for `u ∈ (0, u₋) ∪ (u₊, 1)`, small resetting rates strictly
decrease the unconditional resetting MFPT (`diffResetUncondMFPT D l u r < diffUncondMean D l u`). -/
theorem diffusion_uncond_expedited {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo diffUncondCritPlus 1) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffResetUncondMFPT D l u r < diffUncondMean D l u :=
  let hu_ioo := mem_Ioo_zero_one_of_uncond_expedited hu
  diffResetUncondMFPT_lt_of_one_lt_cv hD hl hu_ioo ((one_lt_diffUncondCV_iff hu_ioo).mpr hu)

/-- Unconditional dynamical prolongation: for `u ∈ (u₋, u₊)`, small resetting rates strictly
increase the unconditional resetting MFPT (`diffUncondMean D l u < diffResetUncondMFPT D l u r`). -/
theorem diffusion_uncond_prolonged {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo diffUncondCritMinus diffUncondCritPlus) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffUncondMean D l u < diffResetUncondMFPT D l u r := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact diffUncondMean_lt_diffResetUncondMFPT_of_cv_lt_one hD hl hu_ioo
    ((diffUncondCV_lt_one_iff hu_ioo).mpr hu)

/-- Right-exit dynamical speedup: for `u ∈ (0, r₁) ∪ (r₂, 1)`, small resetting rates strictly
decrease the right-exit conditional MFPT (`diffResetRightMFPT D l u r < diffRightMean D l u`). -/
theorem diffusion_right_expedited {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 rightCrit₁ ∪ Set.Ioo rightCrit₂ 1) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffResetRightMFPT D l u r < diffRightMean D l u := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := by
    rcases hu with ⟨h0, hr1⟩ | ⟨hr2, h1⟩
    · exact ⟨h0, by linarith⟩
    · exact ⟨by linarith, h1⟩
  exact diffResetRightMFPT_lt_of_threshold_lt_cv hD hl hu_ioo
    ((diffRightThreshold_lt_diffRightCondCV_mem_iff hu_ioo).mpr hu)

/-- Right-exit dynamical prolongation: for `u ∈ (r₁, r₂)`, small resetting rates strictly increase
the right-exit conditional MFPT (`diffRightMean D l u < diffResetRightMFPT D l u r`). -/
theorem diffusion_right_prolonged {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo rightCrit₁ rightCrit₂) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffRightMean D l u < diffResetRightMFPT D l u r := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact diffRightMean_lt_diffResetRightMFPT_of_cv_lt_threshold hD hl hu_ioo
    ((diffRightCondCV_lt_diffRightThreshold_mem_iff hu_ioo).mpr hu)

/-- Left-exit dynamical speedup: for `u ∈ (0, l₁) ∪ (l₂, 1)`, small resetting rates strictly
decrease the left-exit conditional MFPT (`diffResetLeftMFPT D l u r < diffLeftMean D l u`). -/
theorem diffusion_left_expedited {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo 0 leftCrit₁ ∪ Set.Ioo leftCrit₂ 1) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffResetLeftMFPT D l u r < diffLeftMean D l u := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := by
    rcases hu with ⟨h0, hl1⟩ | ⟨hl2, h1⟩
    · exact ⟨h0, by linarith⟩
    · exact ⟨by linarith, h1⟩
  exact diffResetLeftMFPT_lt_of_threshold_lt_cv hD hl hu_ioo
    ((diffLeftThreshold_lt_diffLeftCondCV_mem_iff hu_ioo).mpr hu)

/-- Left-exit dynamical prolongation: for `u ∈ (l₁, l₂)`, small resetting rates strictly increase
the left-exit conditional MFPT (`diffLeftMean D l u < diffResetLeftMFPT D l u r`). -/
theorem diffusion_left_prolonged {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo leftCrit₁ leftCrit₂) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, diffLeftMean D l u < diffResetLeftMFPT D l u r := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact diffLeftMean_lt_diffResetLeftMFPT_of_cv_lt_threshold hD hl hu_ioo
    ((diffLeftCondCV_lt_diffLeftThreshold_mem_iff hu_ioo).mpr hu)

end DynamicalSpeedupAndProlongation

/-! ## 3. Dynamical Phase Diagram Regions I–IV and Preferential Biasing (Sections 3.2–3.3) -/

section DynamicalPhaseDiagrams

private lemma exists_pos_and_of_two {P Q : ℝ → Prop}
    (hP : ∃ r₁ > 0, ∀ r ∈ Set.Ioo 0 r₁, P r) (hQ : ∃ r₂ > 0, ∀ r ∈ Set.Ioo 0 r₂, Q r) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, P r ∧ Q r :=
  let ⟨r₁, hr₁, h1⟩ := hP
  let ⟨r₂, hr₂, h2⟩ := hQ
  ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr ↦
    ⟨h1 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, h2 r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩⟩⟩

private lemma mem_Ioo_zero_one_of_rightRegion {reg : PhaseRegion} {u : ℝ}
    (hu : u ∈ rightRegion reg) : u ∈ Set.Ioo 0 1 := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  cases reg <;> simp only [rightRegion_regionI, rightRegion_regionII, rightRegion_regionIII,
    rightRegion_regionIV, Set.mem_union, Set.mem_Ioo] at hu
  · rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private lemma mem_Ioo_zero_one_of_leftRegion {reg : PhaseRegion} {u : ℝ}
    (hu : u ∈ leftRegion reg) : u ∈ Set.Ioo 0 1 := by
  have hu' := mem_Ioo_zero_one_of_rightRegion ((mem_leftRegion_iff_one_sub reg u).mp hu)
  exact ⟨by linarith [hu'.2], by linarith [hu'.1]⟩

/-- Dynamical Region I for the right boundary (`Section 3.2`, Fig. 2(a)): for
`u ∈ rightRegion .regionI`, small resetting rates strictly decrease both the right-exit
conditional MFPT and the unconditional MFPT. -/
theorem diffusion_rightRegionI_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ rightRegion .regionI) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffResetRightMFPT D l u r < diffRightMean D l u ∧
        diffResetUncondMFPT D l u r < diffUncondMean D l u := by
  have hu_ioo := mem_Ioo_zero_one_of_rightRegion hu
  have hcond := (mem_rightRegion_iff .regionI hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffResetRightMFPT_lt_of_threshold_lt_cv hD hl hu_ioo hcond.1)
    (diffResetUncondMFPT_lt_of_one_lt_cv hD hl hu_ioo hcond.2)

/-- Dynamical Region II for the right boundary (`Section 3.2`, Fig. 2(b)): for
`u ∈ rightRegion .regionII`, small resetting rates strictly decrease the right-exit conditional
MFPT while strictly increasing the unconditional MFPT. -/
theorem diffusion_rightRegionII_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ rightRegion .regionII) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffResetRightMFPT D l u r < diffRightMean D l u ∧
        diffUncondMean D l u < diffResetUncondMFPT D l u r := by
  have hu_ioo := mem_Ioo_zero_one_of_rightRegion hu
  have hcond := (mem_rightRegion_iff .regionII hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffResetRightMFPT_lt_of_threshold_lt_cv hD hl hu_ioo hcond.1)
    (diffUncondMean_lt_diffResetUncondMFPT_of_cv_lt_one hD hl hu_ioo hcond.2)

/-- Dynamical Region III for the right boundary (`Section 3.2`, Fig. 2(c)): for
`u ∈ rightRegion .regionIII`, small resetting rates strictly increase both the right-exit
conditional MFPT and the unconditional MFPT. -/
theorem diffusion_rightRegionIII_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ rightRegion .regionIII) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffRightMean D l u < diffResetRightMFPT D l u r ∧
        diffUncondMean D l u < diffResetUncondMFPT D l u r := by
  have hu_ioo := mem_Ioo_zero_one_of_rightRegion hu
  have hcond := (mem_rightRegion_iff .regionIII hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffRightMean_lt_diffResetRightMFPT_of_cv_lt_threshold hD hl hu_ioo hcond.1)
    (diffUncondMean_lt_diffResetUncondMFPT_of_cv_lt_one hD hl hu_ioo hcond.2)

/-- Dynamical Region IV for the right boundary (`Section 3.2`, Fig. 2(d)): for
`u ∈ rightRegion .regionIV`, small resetting rates strictly increase the right-exit conditional
MFPT while strictly decreasing the unconditional MFPT. -/
theorem diffusion_rightRegionIV_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ rightRegion .regionIV) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffRightMean D l u < diffResetRightMFPT D l u r ∧
        diffResetUncondMFPT D l u r < diffUncondMean D l u := by
  have hu_ioo := mem_Ioo_zero_one_of_rightRegion hu
  have hcond := (mem_rightRegion_iff .regionIV hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffRightMean_lt_diffResetRightMFPT_of_cv_lt_threshold hD hl hu_ioo hcond.1)
    (diffResetUncondMFPT_lt_of_one_lt_cv hD hl hu_ioo hcond.2)

/-- Dynamical Region I for the left boundary (`Appendix D`, Fig. 2-minus(a)): for
`u ∈ leftRegion .regionI`, small resetting rates strictly decrease both the left-exit conditional
MFPT and the unconditional MFPT. -/
theorem diffusion_leftRegionI_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ leftRegion .regionI) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffResetLeftMFPT D l u r < diffLeftMean D l u ∧
        diffResetUncondMFPT D l u r < diffUncondMean D l u := by
  have hu_ioo := mem_Ioo_zero_one_of_leftRegion hu
  have hcond := (mem_leftRegion_iff .regionI hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffResetLeftMFPT_lt_of_threshold_lt_cv hD hl hu_ioo hcond.1)
    (diffResetUncondMFPT_lt_of_one_lt_cv hD hl hu_ioo hcond.2)

/-- Dynamical Region II for the left boundary (`Appendix D`, Fig. 2-minus(b)): for
`u ∈ leftRegion .regionII`, small resetting rates strictly decrease the left-exit conditional
MFPT while strictly increasing the unconditional MFPT. -/
theorem diffusion_leftRegionII_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ leftRegion .regionII) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffResetLeftMFPT D l u r < diffLeftMean D l u ∧
        diffUncondMean D l u < diffResetUncondMFPT D l u r := by
  have hu_ioo := mem_Ioo_zero_one_of_leftRegion hu
  have hcond := (mem_leftRegion_iff .regionII hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffResetLeftMFPT_lt_of_threshold_lt_cv hD hl hu_ioo hcond.1)
    (diffUncondMean_lt_diffResetUncondMFPT_of_cv_lt_one hD hl hu_ioo hcond.2)

/-- Dynamical Region III for the left boundary (`Appendix D`, Fig. 2-minus(c)): for
`u ∈ leftRegion .regionIII`, small resetting rates strictly increase both the left-exit conditional
MFPT and the unconditional MFPT. -/
theorem diffusion_leftRegionIII_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ leftRegion .regionIII) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffLeftMean D l u < diffResetLeftMFPT D l u r ∧
        diffUncondMean D l u < diffResetUncondMFPT D l u r := by
  have hu_ioo := mem_Ioo_zero_one_of_leftRegion hu
  have hcond := (mem_leftRegion_iff .regionIII hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffLeftMean_lt_diffResetLeftMFPT_of_cv_lt_threshold hD hl hu_ioo hcond.1)
    (diffUncondMean_lt_diffResetUncondMFPT_of_cv_lt_one hD hl hu_ioo hcond.2)

/-- Dynamical Region IV for the left boundary (`Appendix D`, Fig. 2-minus(d)): for
`u ∈ leftRegion .regionIV`, small resetting rates strictly increase the left-exit conditional
MFPT while strictly decreasing the unconditional MFPT. -/
theorem diffusion_leftRegionIV_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ leftRegion .regionIV) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffLeftMean D l u < diffResetLeftMFPT D l u r ∧
        diffResetUncondMFPT D l u r < diffUncondMean D l u := by
  have hu_ioo := mem_Ioo_zero_one_of_leftRegion hu
  have hcond := (mem_leftRegion_iff .regionIV hu_ioo).mp hu
  exact exists_pos_and_of_two
    (diffLeftMean_lt_diffResetLeftMFPT_of_cv_lt_threshold hD hl hu_ioo hcond.1)
    (diffResetUncondMFPT_lt_of_one_lt_cv hD hl hu_ioo hcond.2)

/-- Dynamical preferential biasing favoring the right exit (`Section 3.3`, `Eq. (24)`, Fig. 5(a)):
for `u ∈ (l₁, r₁)`, small resetting rates simultaneously accelerate right exit (`⟨T_r^+⟩ < ⟨T₀^+⟩`)
and prolong left exit (`⟨T₀^-⟩ < ⟨T_r^-⟩`). -/
theorem diffusion_preferRightOverLeft_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo leftCrit₁ rightCrit₁) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffResetRightMFPT D l u r < diffRightMean D l u ∧
        diffLeftMean D l u < diffResetLeftMFPT D l u r := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcond := (preferRightOverLeft_iff hu_ioo).mpr hu
  exact exists_pos_and_of_two
    (diffResetRightMFPT_lt_of_threshold_lt_cv hD hl hu_ioo hcond.1)
    (diffLeftMean_lt_diffResetLeftMFPT_of_cv_lt_threshold hD hl hu_ioo hcond.2)

/-- Dynamical preferential biasing favoring the left exit (`Section 3.3`, `Eq. (24)`, Fig. 5(b)):
for `u ∈ (l₂, r₂)`, small resetting rates simultaneously accelerate left exit (`⟨T_r^-⟩ < ⟨T₀^-⟩`)
and prolong right exit (`⟨T₀^+⟩ < ⟨T_r^+⟩`). -/
theorem diffusion_preferLeftOverRight_dynamical {D l u : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hu : u ∈ Set.Ioo leftCrit₂ rightCrit₂) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
      diffResetLeftMFPT D l u r < diffLeftMean D l u ∧
        diffRightMean D l u < diffResetRightMFPT D l u r := by
  rcases crit_ordering with ⟨_, _, _, _, _, _, _⟩
  have hu_ioo : u ∈ Set.Ioo 0 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcond := (preferLeftOverRight_iff hu_ioo).mpr hu
  exact exists_pos_and_of_two
    (diffResetLeftMFPT_lt_of_threshold_lt_cv hD hl hu_ioo hcond.1)
    (diffRightMean_lt_diffResetRightMFPT_of_cv_lt_threshold hD hl hu_ioo hcond.2)

end DynamicalPhaseDiagrams

/-! ## 4. Concrete Non-Vacuity Witness at `D = 1 / 2`, `l = 5` -/

section Witness

/-- Concrete non-vacuity witness at `D = 1 / 2` and `l = 5` on `stdWienerInfinitePi` and
`gluedWienerProcess`, certifying:
* Brownian CV, threshold, and critical-threshold identities (`Eqs. (15)`, `(20)`--`(21)`);
* dynamical speedup/prolongation in right-boundary Regions I--IV (`u = 1 / 5`, `3 / 10`, `1 / 2`,
  `4 / 5`) and left-boundary Regions I--IV (`u = 4 / 5`, `7 / 10`, `1 / 2`, `1 / 5`);
* dynamical preferential biasing at `u = 1 / 4` (accelerating right exit while prolonging left
  exit) and `u = 3 / 4` (accelerating left exit while prolonging right exit). -/
theorem exists_diffusionDynamical_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hmeas
    IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      (∀ {x₀ : ℝ}, x₀ ∈ Set.Ioo (0 : ℝ) 5 →
        uncondCV stdWienerInfinitePi
          (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess) =
          diffUncondCV (x₀ / 5) ∧
        condCV stdWienerInfinitePi
          (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
          (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess) ExitSide.right =
          diffRightCondCV (x₀ / 5) ∧
        condThreshold stdWienerInfinitePi
          (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
          (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess) ExitSide.right =
          diffRightThreshold (x₀ / 5) ∧
        condCV stdWienerInfinitePi
          (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
          (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess) ExitSide.left =
          diffLeftCondCV (x₀ / 5) ∧
        condThreshold stdWienerInfinitePi
          (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
          (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess) ExitSide.left =
          diffLeftThreshold (x₀ / 5)) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffResetRightMFPT (1 / 2) 5 (1 / 5) r < diffRightMean (1 / 2) 5 (1 / 5) ∧
          diffResetUncondMFPT (1 / 2) 5 (1 / 5) r < diffUncondMean (1 / 2) 5 (1 / 5)) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffResetRightMFPT (1 / 2) 5 (3 / 10) r < diffRightMean (1 / 2) 5 (3 / 10) ∧
          diffUncondMean (1 / 2) 5 (3 / 10) < diffResetUncondMFPT (1 / 2) 5 (3 / 10) r) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffRightMean (1 / 2) 5 (1 / 2) < diffResetRightMFPT (1 / 2) 5 (1 / 2) r ∧
          diffUncondMean (1 / 2) 5 (1 / 2) < diffResetUncondMFPT (1 / 2) 5 (1 / 2) r) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffRightMean (1 / 2) 5 (4 / 5) < diffResetRightMFPT (1 / 2) 5 (4 / 5) r ∧
          diffResetUncondMFPT (1 / 2) 5 (4 / 5) r < diffUncondMean (1 / 2) 5 (4 / 5)) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffResetLeftMFPT (1 / 2) 5 (4 / 5) r < diffLeftMean (1 / 2) 5 (4 / 5) ∧
          diffResetUncondMFPT (1 / 2) 5 (4 / 5) r < diffUncondMean (1 / 2) 5 (4 / 5)) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffResetLeftMFPT (1 / 2) 5 (7 / 10) r < diffLeftMean (1 / 2) 5 (7 / 10) ∧
          diffUncondMean (1 / 2) 5 (7 / 10) < diffResetUncondMFPT (1 / 2) 5 (7 / 10) r) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffLeftMean (1 / 2) 5 (1 / 2) < diffResetLeftMFPT (1 / 2) 5 (1 / 2) r ∧
          diffUncondMean (1 / 2) 5 (1 / 2) < diffResetUncondMFPT (1 / 2) 5 (1 / 2) r) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffLeftMean (1 / 2) 5 (1 / 5) < diffResetLeftMFPT (1 / 2) 5 (1 / 5) r ∧
          diffResetUncondMFPT (1 / 2) 5 (1 / 5) r < diffUncondMean (1 / 2) 5 (1 / 5)) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffResetRightMFPT (1 / 2) 5 (1 / 4) r < diffRightMean (1 / 2) 5 (1 / 4) ∧
          diffLeftMean (1 / 2) 5 (1 / 4) < diffResetLeftMFPT (1 / 2) 5 (1 / 4) r) ∧
      (∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
        diffResetLeftMFPT (1 / 2) 5 (3 / 4) r < diffLeftMean (1 / 2) 5 (3 / 4) ∧
          diffRightMean (1 / 2) 5 (3 / 4) < diffResetRightMFPT (1 / 2) 5 (3 / 4) r) := by
  intro hmeas ℱ
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hD : (0 : ℝ) < 1 / 2 := by norm_num
  have hl : (0 : ℝ) < 5 := by norm_num
  refine ⟨hW, fun hx₀ ↦ ?_,
    diffusion_rightRegionI_dynamical hD hl
      ((mem_rightRegion_iff .regionI ⟨by norm_num, by norm_num⟩).mpr rightRegionI_one_fifth),
    diffusion_rightRegionII_dynamical hD hl
      ((mem_rightRegion_iff .regionII ⟨by norm_num, by norm_num⟩).mpr rightRegionII_three_tenths),
    diffusion_rightRegionIII_dynamical hD hl
      ((mem_rightRegion_iff .regionIII ⟨by norm_num, by norm_num⟩).mpr rightRegionIII_half),
    diffusion_rightRegionIV_dynamical hD hl
      ((mem_rightRegion_iff .regionIV ⟨by norm_num, by norm_num⟩).mpr rightRegionIV_four_fifths),
    diffusion_leftRegionI_dynamical hD hl
      ((mem_leftRegion_iff .regionI ⟨by norm_num, by norm_num⟩).mpr leftRegionI_four_fifths),
    diffusion_leftRegionII_dynamical hD hl
      ((mem_leftRegion_iff .regionII ⟨by norm_num, by norm_num⟩).mpr leftRegionII_seven_tenths),
    diffusion_leftRegionIII_dynamical hD hl
      ((mem_leftRegion_iff .regionIII ⟨by norm_num, by norm_num⟩).mpr leftRegionIII_half),
    diffusion_leftRegionIV_dynamical hD hl
      ((mem_leftRegion_iff .regionIV ⟨by norm_num, by norm_num⟩).mpr leftRegionIV_one_fifth),
    diffusion_preferRightOverLeft_dynamical hD hl
      ((preferRightOverLeft_iff ⟨by norm_num, by norm_num⟩).mp preferRightOverLeft_one_fourth),
    diffusion_preferLeftOverRight_dynamical hD hl
      ((preferLeftOverRight_iff ⟨by norm_num, by norm_num⟩).mp
        preferLeftOverRight_three_fourths)⟩
  exact ⟨brownian_uncondCV_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero hD hx₀,
    brownian_right_condCV_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero hD hx₀,
    brownian_right_condThreshold_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
      hD hx₀,
    brownian_left_condCV_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero hD hx₀,
    brownian_left_condThreshold_eq hW continuous_gluedWienerProcess gluedWienerProcess_zero
      hD hx₀⟩

end Witness

end Papers.arxiv_2502_09127
