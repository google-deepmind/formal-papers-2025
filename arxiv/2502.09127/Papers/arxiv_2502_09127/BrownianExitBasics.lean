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

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2502_09127.DiffusionObservables
public import Papers.arxiv_2502_09127.FokkerPlanckExit
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation


/-!
# Two-Sided Brownian Exit Stopping Time and Pathwise Bounds

Definitions, measurability, stopping-time properties, pathwise interval bounds, and almost-sure
finiteness (`prob_intervalExitTime_lt_top`) for one-dimensional Brownian diffusion
`X_t = x₀ + √(2 D) W_t` in an absorbing interval `[0, l]` (`arXiv:2502.09127v2`, Appendix C).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127


/-- Discrete measurable space instance on `ExitSide`. -/
scoped instance instMeasurableSpaceExitSide : MeasurableSpace ExitSide := ⊤

/-- Singleton measurability instance on `ExitSide`. -/
scoped instance instMeasurableSingletonClassExitSide : MeasurableSingletonClass ExitSide :=
  ⟨fun _ ↦ trivial⟩

/-! ## 1. Scaled Brownian Path and Two-Sided Exit Stopping Time -/

section Definitions

variable {Ω : Type*}

/-- One-dimensional diffused Brownian sample path `X_t(ω) = x₀ + √(2 D) W_t(ω)`. -/
def diffusedPath (D x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ + Real.sqrt (2 * D) * W t ω

theorem diffusedPath_def (D x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    diffusedPath D x₀ W = fun t ω ↦ x₀ + Real.sqrt (2 * D) * W t ω := by
      funext t ω; rw [diffusedPath]

@[simp]
theorem diffusedPath_apply (D x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    diffusedPath D x₀ W t ω = x₀ + Real.sqrt (2 * D) * W t ω := by rw [diffusedPath]

/-- First hitting time of the upper absorbing boundary `[l, ∞)` by `diffusedPath D x₀ W`. -/
def upperExitTime (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ProbabilityTheory.levelPassageTime (diffusedPath D x₀ W) l ω

theorem upperExitTime_def (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    upperExitTime D l x₀ W = ProbabilityTheory.levelPassageTime (diffusedPath D x₀ W) l := by
  funext ω; rw [upperExitTime]

@[simp]
theorem upperExitTime_apply (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    upperExitTime D l x₀ W ω = ProbabilityTheory.levelPassageTime (diffusedPath D x₀ W) l ω := by
  rw [upperExitTime]

/-- First hitting time of the lower absorbing boundary `(-∞, 0]` by `diffusedPath D x₀ W`. -/
def lowerExitTime (D x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ProbabilityTheory.levelPassageTime (fun t ω' ↦ -(diffusedPath D x₀ W t ω')) 0 ω

theorem lowerExitTime_def (D x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    lowerExitTime D x₀ W =
      ProbabilityTheory.levelPassageTime (fun t ω' ↦ -(diffusedPath D x₀ W t ω')) 0 := by
  funext ω; rw [lowerExitTime]

@[simp]
theorem lowerExitTime_apply (D x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    lowerExitTime D x₀ W ω =
      ProbabilityTheory.levelPassageTime (fun t ω' ↦ -(diffusedPath D x₀ W t ω')) 0 ω := by
  rw [lowerExitTime]

/-- Two-sided first-exit time `τ = min τ₊ τ₋` of `diffusedPath D x₀ W` from `(0, l)`. -/
def intervalExitTime (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  min (upperExitTime D l x₀ W ω) (lowerExitTime D x₀ W ω)

theorem intervalExitTime_def (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    intervalExitTime D l x₀ W =
      fun ω ↦ min (upperExitTime D l x₀ W ω) (lowerExitTime D x₀ W ω) := by
  funext ω; rw [intervalExitTime]

@[simp]
theorem intervalExitTime_apply (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    intervalExitTime D l x₀ W ω =
      min (upperExitTime D l x₀ W ω) (lowerExitTime D x₀ W ω) := by
  rw [intervalExitTime]

/-- Nonnegative-real exit time `τ.untopD 0` for `intervalExitTime`. -/
def intervalExitTimeNNReal (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0 :=
  (intervalExitTime D l x₀ W ω).untopD 0

theorem intervalExitTimeNNReal_def (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    intervalExitTimeNNReal D l x₀ W = fun ω ↦ (intervalExitTime D l x₀ W ω).untopD 0 := by
  funext ω; rw [intervalExitTimeNNReal]

@[simp]
theorem intervalExitTimeNNReal_apply (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    intervalExitTimeNNReal D l x₀ W ω = (intervalExitTime D l x₀ W ω).untopD 0 := by
  rw [intervalExitTimeNNReal]

/-- Binary exit boundary outcome: `ExitSide.right` (`x = l`) if `τ₊ ≤ τ₋`, else `ExitSide.left`. -/
def intervalExitOutcome (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ExitSide :=
  if upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω then ExitSide.right else ExitSide.left

theorem intervalExitOutcome_def (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    intervalExitOutcome D l x₀ W = fun ω ↦
      if upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω then
        ExitSide.right
      else
        ExitSide.left := by funext ω; rw [intervalExitOutcome]

@[simp]
theorem intervalExitOutcome_apply (D l x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    intervalExitOutcome D l x₀ W ω =
      if upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω then
        ExitSide.right
      else
        ExitSide.left := by rw [intervalExitOutcome]

theorem continuous_diffusedPath (D x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) : Continuous (diffusedPath D x₀ W · ω) := by
  simp_rw [diffusedPath_def]; exact continuous_const.add (continuous_const.mul hcont)

end Definitions

section MeasurabilityAndStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem adapted_diffusedPath (D x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) :
    Adapted ℱ (diffusedPath D x₀ W) := fun t ↦ by
  simp_rw [diffusedPath_def]; exact ((hW t).const_mul (Real.sqrt (2 * D))).const_add x₀

@[fun_prop]
theorem measurable_diffusedPath (D x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (t : ℝ≥0) : Measurable (diffusedPath D x₀ W t) := by
  simp_rw [diffusedPath_def]; exact ((hW t).const_mul (Real.sqrt (2 * D))).const_add x₀

theorem isStoppingTime_upperExitTime (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) :
    IsStoppingTime ℱ (upperExitTime D l x₀ W) := by
  rw [upperExitTime_def]; exact isStoppingTime_levelPassageTime (adapted_diffusedPath D x₀ hW)
    (fun ω ↦ continuous_diffusedPath D x₀ (hcont ω)) l

theorem isStoppingTime_lowerExitTime (D x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) :
    IsStoppingTime ℱ (lowerExitTime D x₀ W) := by
  rw [lowerExitTime_def]; exact isStoppingTime_levelPassageTime
    (fun t ↦ (adapted_diffusedPath D x₀ hW t).neg)
    (fun ω ↦ (continuous_diffusedPath D x₀ (hcont ω)).neg) 0

theorem isStoppingTime_intervalExitTime (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω)) :
    IsStoppingTime ℱ (intervalExitTime D l x₀ W) := by
  rw [intervalExitTime_def]
  exact (isStoppingTime_upperExitTime D l x₀ hW hcont).min
    (isStoppingTime_lowerExitTime D x₀ hW hcont)

@[fun_prop]
theorem measurable_upperExitTime (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (upperExitTime D l x₀ W) := by
  rw [upperExitTime_def]; exact measurable_levelPassageTime (measurable_diffusedPath D x₀ hW)
    (fun ω ↦ continuous_diffusedPath D x₀ (hcont ω)) l

@[fun_prop]
theorem measurable_lowerExitTime (D x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (lowerExitTime D x₀ W) := by
  rw [lowerExitTime_def]; exact measurable_levelPassageTime
    (fun t ↦ (measurable_diffusedPath D x₀ hW t).neg)
    (fun ω ↦ (continuous_diffusedPath D x₀ (hcont ω)).neg) 0

@[fun_prop]
theorem measurable_intervalExitTime (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (intervalExitTime D l x₀ W) := by
  rw [intervalExitTime_def]
  exact (measurable_upperExitTime D l x₀ hW hcont).min (measurable_lowerExitTime D x₀ hW hcont)

@[fun_prop]
theorem measurable_intervalExitTimeNNReal (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (intervalExitTimeNNReal D l x₀ W) := by
  rw [intervalExitTimeNNReal_def]; exact (measurable_intervalExitTime D l x₀ hW hcont).untopD 0

theorem measurableSet_intervalExitOutcome_eq (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (σ : ExitSide) :
    MeasurableSet {ω | intervalExitOutcome D l x₀ W ω = σ} := by
  have hle : MeasurableSet {ω | upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω} :=
    measurableSet_le (measurable_upperExitTime D l x₀ hW hcont)
      (measurable_lowerExitTime D x₀ hW hcont)
  cases σ with
  | right =>
    exact (show {ω | intervalExitOutcome D l x₀ W ω = ExitSide.right} =
      {ω | upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω} by
      ext ω; simp [intervalExitOutcome_apply]) ▸ hle
  | left =>
    exact (show {ω | intervalExitOutcome D l x₀ W ω = ExitSide.left} =
      {ω | upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω}ᶜ by
      ext ω; simp [intervalExitOutcome_apply]) ▸ hle.compl

@[fun_prop]
theorem measurable_intervalExitOutcome (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (intervalExitOutcome D l x₀ W) := by
  refine measurable_to_countable' fun σ ↦ ?_
  simpa only [preimage, mem_singleton_iff] using
    measurableSet_intervalExitOutcome_eq D l x₀ hW hcont σ

end MeasurabilityAndStopping

section PathwiseBoundsAndFiniteness

variable {Ω : Type*}

private lemma le_of_le_levelPassageTime {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ}
    (hcont : Continuous (Y · ω)) (h0 : Y 0 ω ≤ a)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ ProbabilityTheory.levelPassageTime Y a ω) : Y t ω ≤ a := by
  cases hτ : ProbabilityTheory.levelPassageTime Y a ω with
  | top =>
    by_contra hgt
    exact WithTop.not_top_le_coe t
      (hτ ▸ hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (mem_Ici.mpr (not_le.mp hgt).le))
  | coe u => exact (levelPassageTime_spec_of_lt_top hcont h0 (hτ ▸ WithTop.coe_lt_top u)).2 t ht

theorem diffusedPath_le_of_le_intervalExitTime (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hx₀ : x₀ ≤ l)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ intervalExitTime D l x₀ W ω) :
    diffusedPath D x₀ W t ω ≤ l :=
  le_of_le_levelPassageTime (continuous_diffusedPath D x₀ hcont)
    (by simpa [diffusedPath_apply, h0] using hx₀) (ht.trans (min_le_left _ _))

theorem nonneg_diffusedPath_of_le_intervalExitTime (D l x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hx₀ : 0 ≤ x₀)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ intervalExitTime D l x₀ W ω) :
    0 ≤ diffusedPath D x₀ W t ω := by
  have hneg := le_of_le_levelPassageTime (continuous_diffusedPath D x₀ hcont).neg
    (by simpa [diffusedPath_apply, h0] using neg_nonpos.mpr hx₀) (ht.trans (min_le_right _ _))
  linarith

/-- Dichotomy of exit outcome and boundary value at the finite two-sided exit time. -/
theorem diffusedPath_exit_cases {D l x₀ : ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hx₀ : x₀ ∈ Set.Ioo 0 l)
    (hfin : intervalExitTime D l x₀ W ω < ⊤) :
    (intervalExitOutcome D l x₀ W ω = ExitSide.right ∧
      diffusedPath D x₀ W (intervalExitTimeNNReal D l x₀ W ω) ω = l) ∨
    (intervalExitOutcome D l x₀ W ω = ExitSide.left ∧
      diffusedPath D x₀ W (intervalExitTimeNNReal D l x₀ W ω) ω = 0) := by
  have hXcont := continuous_diffusedPath D x₀ hcont
  by_cases hle : upperExitTime D l x₀ W ω ≤ lowerExitTime D x₀ W ω
  · left
    have hτ_eq : intervalExitTime D l x₀ W ω = upperExitTime D l x₀ W ω := by
      rw [intervalExitTime_apply, min_eq_left hle]
    have hfin' : upperExitTime D l x₀ W ω < ⊤ := by rwa [← hτ_eq]
    have hspec := (levelPassageTime_spec_of_lt_top hXcont
      (by simpa [diffusedPath_apply, h0] using hx₀.2.le) hfin').1
    rw [intervalExitOutcome_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      intervalExitTimeNNReal_apply, hτ_eq]
    exact ⟨rfl, hspec⟩
  · right
    have hτ_eq : intervalExitTime D l x₀ W ω = lowerExitTime D x₀ W ω := by
      rw [intervalExitTime_apply, min_eq_right (lt_of_not_ge hle).le]
    have hfin' : lowerExitTime D x₀ W ω < ⊤ := by rwa [← hτ_eq]
    have hspec := (levelPassageTime_spec_of_lt_top hXcont.neg
      (by simpa [diffusedPath_apply, h0] using neg_nonpos.mpr hx₀.1.le) hfin').1
    rw [intervalExitOutcome_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle,
      intervalExitTimeNNReal_apply, hτ_eq]
    exact ⟨rfl, neg_eq_zero.mp hspec⟩

theorem diffusedPath_exit_eq_right {D l x₀ : ℝ} (hl : 0 < l) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hx₀ : x₀ ∈ Set.Ioo 0 l)
    (hfin : intervalExitTime D l x₀ W ω < ⊤) :
    intervalExitOutcome D l x₀ W ω = ExitSide.right ↔
      diffusedPath D x₀ W (intervalExitTimeNNReal D l x₀ W ω) ω = l := by
  rcases diffusedPath_exit_cases hcont h0 hx₀ hfin with ⟨hO, hX⟩ | ⟨hO, hX⟩
  · exact ⟨fun _ ↦ hX, fun _ ↦ hO⟩
  · exact ⟨fun h ↦ absurd (hO.symm.trans h) (by decide), fun h ↦ absurd (h.symm.trans hX) hl.ne'⟩

theorem diffusedPath_exit_eq_left {D l x₀ : ℝ} (hl : 0 < l) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hx₀ : x₀ ∈ Set.Ioo 0 l)
    (hfin : intervalExitTime D l x₀ W ω < ⊤) :
    intervalExitOutcome D l x₀ W ω = ExitSide.left ↔
      diffusedPath D x₀ W (intervalExitTimeNNReal D l x₀ W ω) ω = 0 := by
  rcases diffusedPath_exit_cases hcont h0 hx₀ hfin with ⟨hO, hX⟩ | ⟨hO, hX⟩
  · exact ⟨fun h ↦ absurd (hO.symm.trans h) (by decide), fun h ↦ absurd (h.symm.trans hX) hl.ne⟩
  · exact ⟨fun _ ↦ hX, fun _ ↦ hO⟩

/-- Almost-sure finiteness of the two-sided Brownian exit time `intervalExitTime D l x₀ W`. -/
theorem prob_intervalExitTime_lt_top {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    P {ω | intervalExitTime D l x₀ W ω < ⊤} = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsqrt_pos : 0 < Real.sqrt (2 * D) := Real.sqrt_pos.mpr (by positivity)
  let a : ℝ := (l - x₀) / Real.sqrt (2 * D)
  have ha : 0 < a := div_pos (sub_pos.mpr hx₀.2) hsqrt_pos
  have hp1 := hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha
  have hsub : {ω | ProbabilityTheory.levelPassageTime (driftedBrownian 0 1 W) a ω < ⊤} ⊆
      {ω | intervalExitTime D l x₀ W ω < ⊤} := by
    intro ω hω
    have hspec := (levelPassageTime_spec_of_lt_top (continuous_driftedBrownian 0 1 (hcont ω))
      (by simpa [h0 ω] using ha.le) hω).1
    let u : ℝ≥0 := (ProbabilityTheory.levelPassageTime (driftedBrownian 0 1 W) a ω).untopD 0
    have hWu : W u ω = a := by simpa [u] using hspec
    have hXu : diffusedPath D x₀ W u ω = l := by
      rw [diffusedPath_apply, hWu]; dsimp [a]; field_simp [hsqrt_pos.ne']; ring
    have hup_le : upperExitTime D l x₀ W ω ≤ u := by
      rw [upperExitTime_apply, levelPassageTime_def]
      exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ u) (mem_Ici.mpr hXu.ge)
    exact lt_of_le_of_lt ((min_le_left _ _).trans hup_le) (WithTop.coe_lt_top u)
  exact le_antisymm prob_le_one (hp1 ▸ measure_mono hsub)

end PathwiseBoundsAndFiniteness


end Papers.arxiv_2502_09127
