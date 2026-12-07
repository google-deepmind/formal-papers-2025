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


public import Papers.arxiv_2502_09127.BrownianExitBasics
public import Papers.arxiv_2502_09127.BrownianExitLaw
public import Papers.arxiv_2502_09127.BrownianExitMoments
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
# Brownian Exit Coefficients of Variation, Thresholds, and Wiener Witness

Exact coefficients of variation `CV`, `CV^±`, resetting thresholds `Λ^±` (`Eq. (C7)`), and the
concrete non-vacuity witness `exists_gluedWiener_intervalExit_witness` on `stdWienerInfinitePi`
(`arXiv:2502.09127v2`, Appendix C).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_09127

open scoped Papers.arxiv_2502_09127

section MomentsAndWitness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Unconditional squared coefficient of variation identity (`Eq. (C7)`). -/
theorem cv_sq_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    ((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2 ∂P) -
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2) /
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2 =
      diffUncondCV (x₀ / l) ^ 2 := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  have hu : x₀ / l ∈ Set.Ioo 0 1 := ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩
  rw [integral_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffUncondCV_sq_eq hD.ne' hl_pos.ne' hu.1.ne' hu.2.ne
    (div_nonneg (by nlinarith [sq_nonneg ((x₀ / l) - 1 / 2), hu.1, hu.2])
      (by nlinarith [hu.1, hu.2]))

/-- Unconditional coefficient of variation `CV` identity (`Eq. (C7)`). -/
theorem cv_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Real.sqrt (((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2 ∂P) -
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2) /
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2) =
      diffUncondCV (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  rw [integral_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffUncondCV_eq_moments hD.ne' hl_pos.ne'
    ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩

/-- Conditional coefficient of variation `CV⁺` identity for exit at `x = l` (`Eq. (C7)`). -/
theorem cond_right_cv_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Real.sqrt (((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) -
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) ^ 2) /
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) ^ 2) =
      diffRightCondCV (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  rw [integral_sq_cond_right_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_cond_right_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffRightCondCV_eq_moments hD.ne' hl_pos.ne'
    ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩

/-- Conditional resetting threshold `Λ⁺` identity for exit at `x = l` (`Eq. (C7)`). -/
theorem cond_right_threshold_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Real.sqrt ((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2 /
      (2 * (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.right}])) ^ 2) *
      (1 + ((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2 ∂P) -
        (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2) /
        (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2)) =
      diffRightThreshold (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  rw [cv_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_cond_right_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffRightThreshold_eq_moments hD.ne' hl_pos.ne'
    ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩

/-- Conditional coefficient of variation `CV⁻` identity for exit at `x = 0` (`Eq. (C7)`). -/
theorem cond_left_cv_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Real.sqrt (((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) -
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) ^ 2) /
      (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) ^ 2) =
      diffLeftCondCV (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  rw [integral_sq_cond_left_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_cond_left_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffLeftCondCV_eq_moments hD.ne' hl_pos.ne'
    ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩

/-- Conditional resetting threshold `Λ⁻` identity for exit at `x = 0` (`Eq. (C7)`). -/
theorem cond_left_threshold_intervalExitTimeNNReal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {D l x₀ : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Set.Ioo 0 l) :
    Real.sqrt ((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2 /
      (2 * (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ)
        ∂(P[|{ω | intervalExitOutcome D l x₀ W ω = ExitSide.left}])) ^ 2) *
      (1 + ((∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ^ 2 ∂P) -
        (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2) /
        (∫ ω, (intervalExitTimeNNReal D l x₀ W ω : ℝ) ∂P) ^ 2)) =
      diffLeftThreshold (x₀ / l) := by
  have hl_pos : 0 < l := hx₀.1.trans hx₀.2
  rw [cv_sq_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_intervalExitTimeNNReal hW hcont h0 hD hx₀,
    integral_cond_left_intervalExitTimeNNReal hW hcont h0 hD hx₀]
  exact diffLeftThreshold_eq_moments hD.ne' hl_pos.ne'
    ⟨div_pos hx₀.1 hl_pos, (div_lt_one hl_pos).mpr hx₀.2⟩

/-- Concrete Wiener-space non-vacuity witness on `stdWienerInfinitePi` and `gluedWienerProcess`. -/
theorem exists_gluedWiener_intervalExit_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hmeas
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      (∀ ω, Continuous (gluedWienerProcess · ω)) ∧
      (∀ ω, gluedWienerProcess 0 ω = 0) ∧
      ∀ {D l x₀ : ℝ}, 0 < D → x₀ ∈ Set.Ioo 0 l →
        stdWienerInfinitePi {ω | intervalExitTime D l x₀ gluedWienerProcess ω < ⊤} = 1 ∧
        stdWienerInfinitePi.real
          {ω | intervalExitOutcome D l x₀ gluedWienerProcess ω = ExitSide.right} = x₀ / l ∧
        stdWienerInfinitePi.real
          {ω | intervalExitOutcome D l x₀ gluedWienerProcess ω = ExitSide.left} = 1 - x₀ / l ∧
        (∫ ω, (intervalExitTimeNNReal D l x₀ gluedWienerProcess ω : ℝ)
          ∂stdWienerInfinitePi) = diffUncondMean D l (x₀ / l) ∧
        (∫ ω, (intervalExitTimeNNReal D l x₀ gluedWienerProcess ω : ℝ) ^ 2
          ∂stdWienerInfinitePi) = diffUncondSecondMoment D l (x₀ / l) := by
  intro hmeas ℱ
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  exact ⟨inferInstance, hW, continuous_gluedWienerProcess, gluedWienerProcess_zero,
    fun hD hx₀ ↦
      ⟨prob_intervalExitTime_lt_top hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀,
       probReal_intervalExitOutcome_right hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀,
       probReal_intervalExitOutcome_left hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀,
       integral_intervalExitTimeNNReal hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀,
       integral_sq_intervalExitTimeNNReal hW continuous_gluedWienerProcess
        gluedWienerProcess_zero hD hx₀⟩⟩

end MomentsAndWitness

end Papers.arxiv_2502_09127
