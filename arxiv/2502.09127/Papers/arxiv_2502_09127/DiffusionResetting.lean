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

public import Papers.arxiv_2502_09127.BrownianExitCV
public import Papers.arxiv_2502_09127.DiffusionCriticalRoots
public import Papers.arxiv_2502_09127.DiffusionPhaseDiagram
public import Papers.arxiv_2502_09127.DiffusionResetMFPT
public import Papers.arxiv_2502_09127.ResettingMFPT

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Resetting of 1D Brownian Diffusion in an Absorbing Interval

End-to-end bridge connecting 1D Brownian exit times (`intervalExitTimeNNReal`,
`intervalExitOutcome`) under Poisson stochastic resetting (`resetSpaceMeasure`, `resetExitTime`,
`resetExitOutcome`) to the explicit analytical resetting MFPT formulas Eqs. `(17)`--`(19)`
(`diffResetUncondMFPT`, `diffResetRightMFPT`, `diffResetLeftMFPT`), splitting probabilities,
reflection symmetries, zero-rate (`r → 0⁺`) limits, and concrete Wiener-space witnesses on
`stdWienerInfinitePi` and `gluedWienerProcess` (`arXiv:2502.09127v2`, Section 3 and Appendix D).

## Main declarations

* `Papers.«arxiv-2502.09127».brownian_uncondMFPT_reset_eq`:
  exact unconditional resetting MFPT identity Eq. `(17)`.
* `Papers.«arxiv-2502.09127».brownian_rightMFPT_reset_eq`,
  `Papers.«arxiv-2502.09127».brownian_leftMFPT_reset_eq`:
  exact boundary-conditioned resetting MFPT identities Eqs. `(18)`--`(19)`.
* `Papers.«arxiv-2502.09127».brownian_exitProb_reset_right`,
  `Papers.«arxiv-2502.09127».brownian_exitProb_reset_left`,
  `Papers.«arxiv-2502.09127».brownian_uncondMFPT_reset_eq_convex_comb`:
  resetting splitting probabilities and convex-combination decomposition Eq. `(8)`.
* `Papers.«arxiv-2502.09127».tendsto_brownian_uncondMFPT_reset_zero`,
  `Papers.«arxiv-2502.09127».tendsto_brownian_rightMFPT_reset_zero`,
  `Papers.«arxiv-2502.09127».tendsto_brownian_leftMFPT_reset_zero`:
  zero-resetting-rate (`r → 0⁺`) recovery of unreset unconditional and conditional MFPTs.
* `Papers.«arxiv-2502.09127».exists_diffusionResetting_wiener_witness`:
  concrete non-vacuity witness on `stdWienerInfinitePi` and `gluedWienerProcess` with `D = 1 / 2`
  and `l = 5` across Regions I--IV and preferential biasing (`u = 1 / 4`, `u = 3 / 4`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

open scoped Papers.arxiv_2502_09127

/-! ## 1. Resetting Mean First-Passage Time Formulas for 1D Brownian Exit (Eqs. (17)–(19)) -/

section BrownianResettingMFPT

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma measurable_intervalExitTimeNNReal_of_adapted (D l x₀ : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (intervalExitTimeNNReal D l x₀ W) :=
  measurable_intervalExitTimeNNReal D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont

private lemma measurable_intervalExitOutcome_of_adapted (D l x₀ : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (intervalExitOutcome D l x₀ W) :=
  measurable_intervalExitOutcome D l x₀
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont

/-- Unconditional mean first-passage time of 1D Brownian motion in `[0, l]` under Poisson
resetting at rate `r > 0` (`Eq. (17)`). -/
theorem brownian_uncondMFPT_reset_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    uncondMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l x₀ W)) =
      diffResetUncondMFPT D l (x₀ / l) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  have hT_meas := measurable_intervalExitTimeNNReal_of_adapted D l x₀ hW hcont
  have hL : uncondFPTLaplace P (intervalExitTimeNNReal D l x₀ W) r =
      fpUncondLaplace D l (x₀ / l) r := by
    rw [uncondFPTLaplace_apply]
    exact integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hr
  have hL_pos : 0 < fpUncondLaplace D l (x₀ / l) r := fpUncondLaplace_pos hD hl_pos hu hr
  rw [uncondMFPT_reset_eq P hT_meas hr, hL,
    show (1 - fpUncondLaplace D l (x₀ / l) r) / (r * fpUncondLaplace D l (x₀ / l) r) =
      (1 / r) * ((fpUncondLaplace D l (x₀ / l) r)⁻¹ - 1) by
      field_simp [hr.ne', hL_pos.ne'],
    fpUncondLaplace_apply]
  exact diffResetUncondMFPT_eq_inv_cosh hD hl_pos hr

private lemma brownian_condMFPT_reset_eq_add_deriv (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r)
    (σ : ExitSide) (hε : 0 < exitProb P (intervalExitOutcome D l x₀ W) σ) :
    condMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l x₀ W))
      (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W)) σ =
      diffResetUncondMFPT D l (x₀ / l) r +
        deriv (fun ρ ↦ Real.log (uncondFPTLaplace P (intervalExitTimeNNReal D l x₀ W) ρ /
          condFPTLaplace P (intervalExitTimeNNReal D l x₀ W)
            (intervalExitOutcome D l x₀ W) σ ρ)) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hT_meas := measurable_intervalExitTimeNNReal_of_adapted D l x₀ hW hcont
  have hO_meas := measurable_intervalExitOutcome_of_adapted D l x₀ hW hcont
  rw [condMFPT_reset_eq P hT_meas hO_meas σ hr hε,
    brownian_uncondMFPT_reset_eq hW hcont h0 hD hx₀ hr]

/-- Conditional mean first-passage time of 1D Brownian motion in `[0, l]` through the right
absorbing boundary `x = l` under Poisson resetting at rate `r > 0` (`Eq. (18)`). -/
theorem brownian_rightMFPT_reset_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    condMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l x₀ W))
      (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W)) ExitSide.right =
      diffResetRightMFPT D l (x₀ / l) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  have hε : 0 < exitProb P (intervalExitOutcome D l x₀ W) ExitSide.right := by
    rw [exitProb_apply, probReal_intervalExitOutcome_right hW hcont h0 hD hx₀]
    exact div_pos hx₀.1 hl_pos
  rw [brownian_condMFPT_reset_eq_add_deriv hW hcont h0 hD hx₀ hr ExitSide.right hε]
  have h_ev :
      (fun ρ ↦ Real.log (uncondFPTLaplace P (intervalExitTimeNNReal D l x₀ W) ρ /
        condFPTLaplace P (intervalExitTimeNNReal D l x₀ W)
          (intervalExitOutcome D l x₀ W) ExitSide.right ρ)) =ᶠ[𝓝 r]
      (fun ρ ↦ Real.log ((Real.sinh ((x₀ / l) * l * Real.sqrt (ρ / D)) +
          Real.sinh ((1 - x₀ / l) * l * Real.sqrt (ρ / D))) /
        Real.sinh (l * Real.sqrt (ρ / D)) /
        (Real.sinh ((x₀ / l) * l * Real.sqrt (ρ / D)) /
          ((x₀ / l) * Real.sinh (l * Real.sqrt (ρ / D)))))) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    rw [uncondFPTLaplace_apply, integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hρ,
      condFPTLaplace_eq_integral_cond,
      integral_cond_right_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hρ,
      fpUncondLaplace_apply, fpRightCondLaplace_apply]
  rw [h_ev.deriv_eq]
  exact diffResetUncondMFPT_add_deriv_eq_right hD hl_pos hu hr

/-- Conditional mean first-passage time of 1D Brownian motion in `[0, l]` through the left
absorbing boundary `x = 0` under Poisson resetting at rate `r > 0` (`Eq. (19)`). -/
theorem brownian_leftMFPT_reset_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    condMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l x₀ W))
      (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W)) ExitSide.left =
      diffResetLeftMFPT D l (x₀ / l) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  have hε : 0 < exitProb P (intervalExitOutcome D l x₀ W) ExitSide.left := by
    rw [exitProb_apply, probReal_intervalExitOutcome_left hW hcont h0 hD hx₀]
    exact sub_pos.mpr ((div_lt_one hl_pos).mpr hx₀.2)
  rw [brownian_condMFPT_reset_eq_add_deriv hW hcont h0 hD hx₀ hr ExitSide.left hε]
  have h_ev :
      (fun ρ ↦ Real.log (uncondFPTLaplace P (intervalExitTimeNNReal D l x₀ W) ρ /
        condFPTLaplace P (intervalExitTimeNNReal D l x₀ W)
          (intervalExitOutcome D l x₀ W) ExitSide.left ρ)) =ᶠ[𝓝 r]
      (fun ρ ↦ Real.log ((Real.sinh ((x₀ / l) * l * Real.sqrt (ρ / D)) +
          Real.sinh ((1 - x₀ / l) * l * Real.sqrt (ρ / D))) /
        Real.sinh (l * Real.sqrt (ρ / D)) /
        (Real.sinh ((1 - x₀ / l) * l * Real.sqrt (ρ / D)) /
          ((1 - x₀ / l) * Real.sinh (l * Real.sqrt (ρ / D)))))) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    rw [uncondFPTLaplace_apply, integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hρ,
      condFPTLaplace_eq_integral_cond,
      integral_cond_left_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hρ,
      fpUncondLaplace_apply, fpLeftCondLaplace_apply]
  rw [h_ev.deriv_eq]
  exact diffResetUncondMFPT_add_deriv_eq_left hD hl_pos hu hr

/-- Spatial reflection symmetry between the left-exit and right-exit Brownian resetting MFPTs. -/
theorem brownian_leftMFPT_reset_eq_right (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    condMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l x₀ W))
      (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W)) ExitSide.left =
      diffResetRightMFPT D l (1 - x₀ / l) r := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [brownian_leftMFPT_reset_eq hW hcont h0 hD hx₀ hr, diffResetLeftMFPT_eq_right hD hl_pos hr hu]

/-- At the interval midpoint `x₀ = l / 2` (`u = 1 / 2`), the right-exit conditional resetting
MFPT equals the unconditional resetting MFPT. -/
theorem brownian_rightMFPT_reset_midpoint (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l r : ℝ} (hD : 0 < D) (hl : 0 < l) (hr : 0 < r) :
    condMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l (l / 2) W))
      (resetExitOutcome (intervalExitTimeNNReal D l (l / 2) W)
        (intervalExitOutcome D l (l / 2) W)) ExitSide.right =
      diffResetUncondMFPT D l (1 / 2) r := by
  have hx₀ : l / 2 ∈ Set.Ioo 0 l := ⟨half_pos hl, half_lt_self hl⟩
  have hu : (l / 2) / l = 1 / 2 := by field_simp [hl.ne']
  rw [brownian_rightMFPT_reset_eq hW hcont h0 hD hx₀ hr, hu, diffResetRightMFPT_half]

/-- At the interval midpoint `x₀ = l / 2` (`u = 1 / 2`), the left-exit conditional resetting
MFPT equals the unconditional resetting MFPT. -/
theorem brownian_leftMFPT_reset_midpoint (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l r : ℝ} (hD : 0 < D) (hl : 0 < l) (hr : 0 < r) :
    condMFPT (resetSpaceMeasure P r) (resetExitTime (intervalExitTimeNNReal D l (l / 2) W))
      (resetExitOutcome (intervalExitTimeNNReal D l (l / 2) W)
        (intervalExitOutcome D l (l / 2) W)) ExitSide.left =
      diffResetUncondMFPT D l (1 / 2) r := by
  have hx₀ : l / 2 ∈ Set.Ioo 0 l := ⟨half_pos hl, half_lt_self hl⟩
  have hu : (l / 2) / l = 1 / 2 := by field_simp [hl.ne']
  rw [brownian_leftMFPT_reset_eq hW hcont h0 hD hx₀ hr, hu, diffResetLeftMFPT_half]

/-- Exact resetting splitting probability through the right boundary `x = l`. -/
theorem brownian_exitProb_reset_right (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    exitProb (resetSpaceMeasure P r)
      (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W)) ExitSide.right =
      fpRightCurrentLaplace D l x₀ r / fpUncondLaplace D l (x₀ / l) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hT_meas := measurable_intervalExitTimeNNReal_of_adapted D l x₀ hW hcont
  have hO_meas := measurable_intervalExitOutcome_of_adapted D l x₀ hW hcont
  rw [exitProb_reset_eq P hT_meas hO_meas ExitSide.right hr,
    ← currentLaplace_eq_exitProb_mul_condFPTLaplace P hT_meas
      (intervalExitOutcome D l x₀ W) ExitSide.right hr.le,
    currentLaplace_apply, integral_exp_neg_mul_intervalExitTime_right hW hcont h0 hD hx₀ hr,
    uncondFPTLaplace_apply, integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hr]

/-- Exact resetting splitting probability through the left boundary `x = 0`. -/
theorem brownian_exitProb_reset_left (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    exitProb (resetSpaceMeasure P r)
      (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W)) ExitSide.left =
      fpLeftCurrentLaplace D l x₀ r / fpUncondLaplace D l (x₀ / l) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hT_meas := measurable_intervalExitTimeNNReal_of_adapted D l x₀ hW hcont
  have hO_meas := measurable_intervalExitOutcome_of_adapted D l x₀ hW hcont
  rw [exitProb_reset_eq P hT_meas hO_meas ExitSide.left hr,
    ← currentLaplace_eq_exitProb_mul_condFPTLaplace P hT_meas
      (intervalExitOutcome D l x₀ W) ExitSide.left hr.le,
    currentLaplace_apply, integral_exp_neg_mul_intervalExitTime_left hW hcont h0 hD hx₀ hr,
    uncondFPTLaplace_apply, integral_exp_neg_mul_intervalExitTime hW hcont h0 hD hx₀ hr]

/-- The resetting exit probabilities through `x = l` and `x = 0` sum to `1`. -/
theorem brownian_exitProb_reset_right_add_left (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (D l x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    exitProb (resetSpaceMeasure P r)
        (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
          (intervalExitOutcome D l x₀ W)) ExitSide.right +
      exitProb (resetSpaceMeasure P r)
        (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
          (intervalExitOutcome D l x₀ W)) ExitSide.left = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := isProbabilityMeasure_resetSpaceMeasure P hr
  have hT_meas := measurable_intervalExitTimeNNReal_of_adapted D l x₀ hW hcont
  have hO_meas := measurable_intervalExitOutcome_of_adapted D l x₀ hW hcont
  have hsum := sum_exitProb_eq_one (resetSpaceMeasure P r)
    (measurable_resetExitOutcome hT_meas hO_meas)
  have huniv : (Finset.univ : Finset ExitSide) = {ExitSide.right, ExitSide.left} := by decide
  rwa [huniv, Finset.sum_pair (by decide)] at hsum

/-- Convex-combination identity `Eq. (8)` expressing the unconditional Brownian resetting MFPT
in terms of the resetting splitting probabilities and conditional resetting MFPTs. -/
theorem brownian_uncondMFPT_reset_eq_convex_comb (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ r : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) (hr : 0 < r) :
    diffResetUncondMFPT D l (x₀ / l) r =
      (fpRightCurrentLaplace D l x₀ r / fpUncondLaplace D l (x₀ / l) r) *
        diffResetRightMFPT D l (x₀ / l) r +
      (fpLeftCurrentLaplace D l x₀ r / fpUncondLaplace D l (x₀ / l) r) *
        diffResetLeftMFPT D l (x₀ / l) r := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hT_meas := measurable_intervalExitTimeNNReal_of_adapted D l x₀ hW hcont
  have hO_meas := measurable_intervalExitOutcome_of_adapted D l x₀ hW hcont
  have hsum := uncondMFPT_reset_eq_sum P hT_meas hO_meas hr
  have huniv : (Finset.univ : Finset ExitSide) = {ExitSide.left, ExitSide.right} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)] at hsum
  rw [← brownian_uncondMFPT_reset_eq hW hcont h0 hD hx₀ hr,
    ← brownian_exitProb_reset_right hW hcont h0 hD hx₀ hr,
    ← brownian_rightMFPT_reset_eq hW hcont h0 hD hx₀ hr,
    ← brownian_exitProb_reset_left hW hcont h0 hD hx₀ hr,
    ← brownian_leftMFPT_reset_eq hW hcont h0 hD hx₀ hr, hsum, add_comm]

/-- Zero-resetting-rate limit (`r → 0⁺`) of the unconditional Brownian resetting MFPT,
recovering `uncondMFPT P (intervalExitTimeNNReal D l x₀ W)`. -/
theorem tendsto_brownian_uncondMFPT_reset_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Tendsto
      (fun r ↦ uncondMFPT (resetSpaceMeasure P r)
        (resetExitTime (intervalExitTimeNNReal D l x₀ W)))
      (𝓝[>] 0) (𝓝 (uncondMFPT P (intervalExitTimeNNReal D l x₀ W))) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [uncondMFPT_apply, integral_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  refine (tendsto_diffResetUncondMFPT_zero hD hl_pos hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (brownian_uncondMFPT_reset_eq hW hcont h0 hD hx₀ hr).symm

/-- Zero-resetting-rate limit (`r → 0⁺`) of the conditional right-exit Brownian resetting MFPT,
recovering `condMFPT P (intervalExitTimeNNReal D l x₀ W) (intervalExitOutcome D l x₀ W)
ExitSide.right`. -/
theorem tendsto_brownian_rightMFPT_reset_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Tendsto
      (fun r ↦ condMFPT (resetSpaceMeasure P r)
        (resetExitTime (intervalExitTimeNNReal D l x₀ W))
        (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
          (intervalExitOutcome D l x₀ W)) ExitSide.right)
      (𝓝[>] 0)
      (𝓝 (condMFPT P (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W) ExitSide.right)) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [condMFPT_apply, integral_cond_right_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  refine (tendsto_diffResetRightMFPT_zero hD hl_pos hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (brownian_rightMFPT_reset_eq hW hcont h0 hD hx₀ hr).symm

/-- Zero-resetting-rate limit (`r → 0⁺`) of the conditional left-exit Brownian resetting MFPT,
recovering `condMFPT P (intervalExitTimeNNReal D l x₀ W) (intervalExitOutcome D l x₀ W)
ExitSide.left`. -/
theorem tendsto_brownian_leftMFPT_reset_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Tendsto
      (fun r ↦ condMFPT (resetSpaceMeasure P r)
        (resetExitTime (intervalExitTimeNNReal D l x₀ W))
        (resetExitOutcome (intervalExitTimeNNReal D l x₀ W)
          (intervalExitOutcome D l x₀ W)) ExitSide.left)
      (𝓝[>] 0)
      (𝓝 (condMFPT P (intervalExitTimeNNReal D l x₀ W)
        (intervalExitOutcome D l x₀ W) ExitSide.left)) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [condMFPT_apply, integral_cond_left_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  refine (tendsto_diffResetLeftMFPT_zero hD hl_pos hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (brownian_leftMFPT_reset_eq hW hcont h0 hD hx₀ hr).symm

end BrownianResettingMFPT

/-! ## 2. Concrete Wiener-Space Diffusion Resetting and Phase-Diagram Witness -/

section WienerWitness

private lemma gluedWiener_reset_mfpt_bundle {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 5) :
    ∀ {r : ℝ}, 0 < r →
      uncondMFPT (resetSpaceMeasure stdWienerInfinitePi r)
        (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)) =
        diffResetUncondMFPT (1 / 2) 5 (x₀ / 5) r ∧
      condMFPT (resetSpaceMeasure stdWienerInfinitePi r)
        (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess))
        (resetExitOutcome (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
          (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess)) ExitSide.right =
        diffResetRightMFPT (1 / 2) 5 (x₀ / 5) r ∧
      condMFPT (resetSpaceMeasure stdWienerInfinitePi r)
        (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess))
        (resetExitOutcome (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
          (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess)) ExitSide.left =
        diffResetLeftMFPT (1 / 2) 5 (x₀ / 5) r := by
  intro r hr
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hD : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨brownian_uncondMFPT_reset_eq hW continuous_gluedWienerProcess
      gluedWienerProcess_zero hD hx₀ hr,
    brownian_rightMFPT_reset_eq hW continuous_gluedWienerProcess
      gluedWienerProcess_zero hD hx₀ hr,
    brownian_leftMFPT_reset_eq hW continuous_gluedWienerProcess
      gluedWienerProcess_zero hD hx₀ hr⟩

/-- Concrete non-vacuity witness on `stdWienerInfinitePi` and `gluedWienerProcess` with `D = 1 / 2`
and `l = 5`, certifying:
* canonical filtered pre-Brownian structure and nontriviality of `ℕ → C(unitInterval, ℝ)`;
* exact resetting MFPT identities Eqs. `(17)`--`(19)` for all `x₀ ∈ (0, 5)` and `r > 0`;
* concrete starting positions in right-boundary Regions I--IV (`x₀ = 1`, `3 / 2`, `5 / 2`, `4`,
  corresponding to `u = 1 / 5`, `3 / 10`, `1 / 2`, `4 / 5`) and left-boundary Regions I--IV
  (`x₀ = 4`, `7 / 2`, `5 / 2`, `1`, corresponding to `u = 4 / 5`, `7 / 10`, `1 / 2`, `1 / 5`);
* concrete preferential biasing starting positions `x₀ = 5 / 4` (`u = 1 / 4`, favoring right exit)
  and `x₀ = 15 / 4` (`u = 3 / 4`, favoring left exit), together with their exact resetting MFPT
  identities. -/
theorem exists_diffusionResetting_wiener_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hmeas
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      (∀ ω, Continuous (gluedWienerProcess · ω)) ∧
      (∀ ω, gluedWienerProcess 0 ω = 0) ∧
      (∀ {x₀ r : ℝ}, x₀ ∈ Set.Ioo (0 : ℝ) 5 → 0 < r →
        uncondMFPT (resetSpaceMeasure stdWienerInfinitePi r)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)) =
          diffResetUncondMFPT (1 / 2) 5 (x₀ / 5) r ∧
        condMFPT (resetSpaceMeasure stdWienerInfinitePi r)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess))
          (resetExitOutcome (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
            (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess)) ExitSide.right =
          diffResetRightMFPT (1 / 2) 5 (x₀ / 5) r ∧
        condMFPT (resetSpaceMeasure stdWienerInfinitePi r)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess))
          (resetExitOutcome (intervalExitTimeNNReal (1 / 2) 5 x₀ gluedWienerProcess)
            (intervalExitOutcome (1 / 2) 5 x₀ gluedWienerProcess)) ExitSide.left =
          diffResetLeftMFPT (1 / 2) 5 (x₀ / 5) r) ∧
      ((1 / 5 : ℝ) ∈ rightRegion .regionI ∧
        (3 / 10 : ℝ) ∈ rightRegion .regionII ∧
        (1 / 2 : ℝ) ∈ rightRegion .regionIII ∧
        (4 / 5 : ℝ) ∈ rightRegion .regionIV) ∧
      ((4 / 5 : ℝ) ∈ leftRegion .regionI ∧
        (7 / 10 : ℝ) ∈ leftRegion .regionII ∧
        (1 / 2 : ℝ) ∈ leftRegion .regionIII ∧
        (1 / 5 : ℝ) ∈ leftRegion .regionIV) ∧
      ((1 / 4 : ℝ) ∈ Set.Ioo leftCrit₁ rightCrit₁ ∧
        diffRightThreshold (1 / 4) < diffRightCondCV (1 / 4) ∧
        diffLeftCondCV (1 / 4) < diffLeftThreshold (1 / 4) ∧
        uncondMFPT (resetSpaceMeasure stdWienerInfinitePi 1)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 (5 / 4) gluedWienerProcess)) =
          diffResetUncondMFPT (1 / 2) 5 (1 / 4) 1 ∧
        condMFPT (resetSpaceMeasure stdWienerInfinitePi 1)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 (5 / 4) gluedWienerProcess))
          (resetExitOutcome (intervalExitTimeNNReal (1 / 2) 5 (5 / 4) gluedWienerProcess)
            (intervalExitOutcome (1 / 2) 5 (5 / 4) gluedWienerProcess)) ExitSide.right =
          diffResetRightMFPT (1 / 2) 5 (1 / 4) 1) ∧
      ((3 / 4 : ℝ) ∈ Set.Ioo leftCrit₂ rightCrit₂ ∧
        diffLeftThreshold (3 / 4) < diffLeftCondCV (3 / 4) ∧
        diffRightCondCV (3 / 4) < diffRightThreshold (3 / 4) ∧
        uncondMFPT (resetSpaceMeasure stdWienerInfinitePi 1)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 (15 / 4) gluedWienerProcess)) =
          diffResetUncondMFPT (1 / 2) 5 (3 / 4) 1 ∧
        condMFPT (resetSpaceMeasure stdWienerInfinitePi 1)
          (resetExitTime (intervalExitTimeNNReal (1 / 2) 5 (15 / 4) gluedWienerProcess))
          (resetExitOutcome (intervalExitTimeNNReal (1 / 2) 5 (15 / 4) gluedWienerProcess)
            (intervalExitOutcome (1 / 2) 5 (15 / 4) gluedWienerProcess)) ExitSide.left =
          diffResetLeftMFPT (1 / 2) 5 (3 / 4) 1) := by
  intro hmeas ℱ
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have h14 := gluedWiener_reset_mfpt_bundle (x₀ := 5 / 4) ⟨by norm_num, by norm_num⟩ one_pos
  have h34 := gluedWiener_reset_mfpt_bundle (x₀ := 15 / 4) ⟨by norm_num, by norm_num⟩ one_pos
  rw [show ((5 / 4 : ℝ) / 5) = 1 / 4 by norm_num] at h14
  rw [show ((15 / 4 : ℝ) / 5) = 3 / 4 by norm_num] at h34
  refine ⟨inferInstance, hW, continuous_gluedWienerProcess, gluedWienerProcess_zero,
    fun hx₀ hr ↦ gluedWiener_reset_mfpt_bundle hx₀ hr, ?_, ?_, ?_, ?_⟩
  · refine ⟨(mem_rightRegion_iff .regionI ⟨by norm_num, by norm_num⟩).mpr rightRegionI_one_fifth,
      (mem_rightRegion_iff .regionII ⟨by norm_num, by norm_num⟩).mpr rightRegionII_three_tenths,
      (mem_rightRegion_iff .regionIII ⟨by norm_num, by norm_num⟩).mpr rightRegionIII_half,
      (mem_rightRegion_iff .regionIV ⟨by norm_num, by norm_num⟩).mpr
        rightRegionIV_four_fifths⟩
  · refine ⟨(mem_leftRegion_iff .regionI ⟨by norm_num, by norm_num⟩).mpr leftRegionI_four_fifths,
      (mem_leftRegion_iff .regionII ⟨by norm_num, by norm_num⟩).mpr leftRegionII_seven_tenths,
      (mem_leftRegion_iff .regionIII ⟨by norm_num, by norm_num⟩).mpr leftRegionIII_half,
      (mem_leftRegion_iff .regionIV ⟨by norm_num, by norm_num⟩).mpr leftRegionIV_one_fifth⟩
  · exact ⟨(preferRightOverLeft_iff ⟨by norm_num, by norm_num⟩).mp preferRightOverLeft_one_fourth,
      preferRightOverLeft_one_fourth.1, preferRightOverLeft_one_fourth.2, h14.1, h14.2.1⟩
  · exact ⟨(preferLeftOverRight_iff ⟨by norm_num, by norm_num⟩).mp
      preferLeftOverRight_three_fourths, preferLeftOverRight_three_fourths.1,
      preferLeftOverRight_three_fourths.2, h34.1, h34.2.2⟩

end WienerWitness

end Papers.arxiv_2502_09127
