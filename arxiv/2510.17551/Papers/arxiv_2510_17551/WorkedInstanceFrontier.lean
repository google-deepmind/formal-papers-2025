module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v1), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.WorkedBranchCerts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realized Nonconvex Frontier Witness on the Worked Bounce Instance

Formalization of the realized unsupported integer-dwell schedule witness in Section 8
(`main.tex:1816–1828`, `fig:worked-instance`(c)) of Benjamin Marsh, *The Algorithmic Geometry of
Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

On the zero-tail (`H_surf = 0`) worked three-compartment schedule `workedFixedStops 0 le_rfl`,
the three integer-minute dwell vectors in `{0, ..., 8}^6`

* `workedTauB = (2, 1, 3, 3, 1, 0)` (`T_B = 40 / 3` min, `R_B ≈ 0.051048219`),
* `workedTauMinus = (2, 1, 4, 2, 0, 0)` (`T_- = 37 / 3` min, `R_- ≈ 0.062112108`),
* `workedTauPlus = (2, 1, 4, 2, 2, 0)` (`T_+ = 43 / 3` min, `R_+ ≈ 0.038816495`),

satisfy `T_B = (T_- + T_+) / 2`, certified half-ULP 9-digit enclosures (`< 5 / 10 ^ 10`) on
`R_B`, `R_-`, `R_+`, and `(R_- + R_+) / 2 ≈ 0.050464302`, strict midpoint risk concavity
`(R_- + R_+) / 2 < R_B`, Pareto efficiency and risk-cap optimality of `workedTauB` on the
realized three-schedule menu at `ρ = 0.0555`, and strict scalarization dominance
`min (J_λ(τ_-), J_λ(τ_+)) < J_λ(τ_B)` for every `λ ≥ 0` over both `{0, ..., 8}^6` and `ℝ₊^6`.

## Main declarations

* `workedIntDwellMenu`, `workedOutcomeVec`, `workedRealizedMenu`: integer dwell menu
  `{0, ..., 8}^6` and realized `(T, R)` outcome set.
* `worked_witness_times`: exact schedule times `40 / 3`, `37 / 3`, `43 / 3` and midpoint identity.
* `worked_witness_risk_enclosures`: certified `< 5 / 10 ^ 10` enclosures matching all four
  9-digit values reported in `main.tex:1819–1827`.
* `worked_realized_frontier_witness`: nonconvexity and Pareto efficiency of `workedTauB` on the
  three-schedule realized menu `workedRealizedMenu`.
* `worked_realized_cap_optimality`: risk-cap feasibility and time optimality of `workedTauB` on
  `workedRealizedMenu` at `ρ = 0.0555`.
* `worked_realized_scalarization_gap`: universal `λ ≥ 0` scalarization suboptimality of
  `workedTauB` over `{0, ..., 8}^6` and `ℝ₊^6`.

## Source correspondence

* `main.tex`: Section 8, lines 1816–1828 (`sec:worked-example`,
  `fig:worked-instance`(c)).

## Formalization notes

`worked_witness_times`, `worked_witness_risk_enclosures`, and `worked_realized_scalarization_gap`
certify the exact times, all four 9-digit risk values (`< 5 / 10 ^ 10`), strict midpoint risk
concavity, and non-scalarizability of `workedTauB` over the full integer menu
`workedIntDwellMenu` (`{0, ..., 8}^6`) and `ℝ₊^6`. However, `worked_realized_frontier_witness`
and `worked_realized_cap_optimality` establish Pareto efficiency and `ρ = 0.0555` risk-cap
optimality only over the three-schedule subset `workedRealizedMenu = {y(τ_-), y(τ_B), y(τ_+)}`,
rather than by an exhaustive enumeration of all `9^6 = 531,441` integer schedules in `{0, ..., 8}^6`
(and infeasibility of 9-minute integer schedules under `R ≤ 0.0555` is likewise not checked
exhaustively).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-- Bounded integer-minute dwell menu `{0, ..., 8}^6 ⊂ ℝ₊^6` (`main.tex:1817`). -/
def workedIntDwellMenu : Set (EuclideanSpace ℝ (Fin 6)) :=
  {τ | ∃ d : Fin 6 → Fin 9, τ = WithLp.toLp 2 fun j => (d j : ℝ)}

/-- Definitional formula for `workedIntDwellMenu`. -/
theorem workedIntDwellMenu_def :
    workedIntDwellMenu = {τ | ∃ d : Fin 6 → Fin 9, τ = WithLp.toLp 2 fun j => (d j : ℝ)} := by
  rfl

/-- Realized `(T(τ), R(τ))` outcome vector in `Fin 2 → ℝ` for `H_surf = 0`. -/
noncomputable def workedOutcomeVec (τ : EuclideanSpace ℝ (Fin 6)) : Fin 2 → ℝ :=
  ![workedScheduleTime 0 le_rfl τ, dwellRisk (workedFixedStops 0 le_rfl) τ]

/-- Definitional formula for `workedOutcomeVec`. -/
theorem workedOutcomeVec_def (τ : EuclideanSpace ℝ (Fin 6)) :
    workedOutcomeVec τ =
      ![workedScheduleTime 0 le_rfl τ, dwellRisk (workedFixedStops 0 le_rfl) τ] := by rfl

/-- Three-schedule realized `(T, R)` menu `{y(τ_-), y(τ_B), y(τ_+)}` (`main.tex:1818–1828`). -/
noncomputable def workedRealizedMenu : Set (Fin 2 → ℝ) :=
  {workedOutcomeVec workedTauMinus, workedOutcomeVec workedTauB, workedOutcomeVec workedTauPlus}

/-- Definitional formula for `workedRealizedMenu`. -/
theorem workedRealizedMenu_def :
    workedRealizedMenu =
      {workedOutcomeVec workedTauMinus, workedOutcomeVec workedTauB,
        workedOutcomeVec workedTauPlus} := by rfl

/-! ## Public Frontier Theorems (`main.tex:1816–1828`) -/

/-- Exact total schedule times `T_B = 40 / 3`, `T_- = 37 / 3`, `T_+ = 43 / 3`, and midpoint
identity `T_B = (T_- + T_+) / 2` (`main.tex:1819–1826`). -/
theorem worked_witness_times :
    workedScheduleTime 0 le_rfl workedTauB = 40 / 3 ∧
    workedScheduleTime 0 le_rfl workedTauMinus = 37 / 3 ∧
    workedScheduleTime 0 le_rfl workedTauPlus = 43 / 3 ∧
    workedScheduleTime 0 le_rfl workedTauB =
      (workedScheduleTime 0 le_rfl workedTauMinus +
        workedScheduleTime 0 le_rfl workedTauPlus) / 2 := by
  have hB : workedScheduleTime 0 le_rfl workedTauB = 40 / 3 := by
    rw [workedScheduleTime_eq, workedTauB_def, Fin.sum_univ_six]; norm_num
  have hM : workedScheduleTime 0 le_rfl workedTauMinus = 37 / 3 := by
    rw [workedScheduleTime_eq, workedTauMinus_def, Fin.sum_univ_six]; norm_num
  have hP : workedScheduleTime 0 le_rfl workedTauPlus = 43 / 3 := by
    rw [workedScheduleTime_eq, workedTauPlus_def, Fin.sum_univ_six]; norm_num
  exact ⟨hB, hM, hP, by linarith⟩

/-- Certified `< 5 / 10 ^ 10` enclosures matching all four 9-digit risk values reported in
`main.tex:1819–1827`: `R_B ≈ 0.051048219`, `R_- ≈ 0.062112108`, `R_+ ≈ 0.038816495`, and
`(R_- + R_+) / 2 ≈ 0.050464302`. -/
theorem worked_witness_risk_enclosures :
    |dwellRisk (workedFixedStops 0 le_rfl) workedTauB - 51048219 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus - 62112108 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |dwellRisk (workedFixedStops 0 le_rfl) workedTauPlus - 38816495 / 10 ^ 9| < 5 / 10 ^ 10 ∧
    |(dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus +
        dwellRisk (workedFixedStops 0 le_rfl) workedTauPlus) / 2 - 50464302 / 10 ^ 9| <
      5 / 10 ^ 10 := by
  have hB := wf_risk_tauB
  have hM := wf_risk_tauMinus
  have hP := wf_risk_tauPlus
  rw [workedZeroStops_def] at hB hM hP
  push_cast at hB hM hP
  rw [abs_le] at hB hM hP
  refine ⟨by rw [abs_lt]; constructor <;> linarith,
    by rw [abs_lt]; constructor <;> linarith,
    by rw [abs_lt]; constructor <;> linarith,
    by rw [abs_lt]; constructor <;> linarith⟩

/-- Realized nonconvex frontier witness (`main.tex:1816–1828`, `fig:worked-instance`(c)):
`workedTauMinus`, `workedTauB`, and `workedTauPlus` belong to the integer menu `{0, ..., 8}^6`,
satisfy `(R_- + R_+) / 2 < R_B`, and make `workedRealizedMenu` nonconvex while
`workedOutcomeVec workedTauB` is Pareto-efficient. -/
theorem worked_realized_frontier_witness :
    workedTauMinus ∈ workedIntDwellMenu ∧
    workedTauB ∈ workedIntDwellMenu ∧
    workedTauPlus ∈ workedIntDwellMenu ∧
    (dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus +
      dwellRisk (workedFixedStops 0 le_rfl) workedTauPlus) / 2 <
        dwellRisk (workedFixedStops 0 le_rfl) workedTauB ∧
    ¬ Convex ℝ workedRealizedMenu ∧
    Multiobjective.IsEfficient workedRealizedMenu id (workedOutcomeVec workedTauB) := by
  obtain ⟨hB_enc, hM_enc, hP_enc, hAvg_enc⟩ := worked_witness_risk_enclosures
  obtain ⟨hTB, hTM, hTP, _⟩ := worked_witness_times
  rw [abs_lt] at hB_enc hM_enc hP_enc hAvg_enc
  have hmem_M : workedTauMinus ∈ workedIntDwellMenu := ⟨![2, 1, 4, 2, 0, 0], by
    rw [workedTauMinus_def]; apply PiLp.ext; intro j; fin_cases j <;> simp⟩
  have hmem_B : workedTauB ∈ workedIntDwellMenu := ⟨![2, 1, 3, 3, 1, 0], by
    rw [workedTauB_def]; apply PiLp.ext; intro j; fin_cases j <;> simp⟩
  have hmem_P : workedTauPlus ∈ workedIntDwellMenu := ⟨![2, 1, 4, 2, 2, 0], by
    rw [workedTauPlus_def]; apply PiLp.ext; intro j; fin_cases j <;> simp⟩
  have hconc : (dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus +
      dwellRisk (workedFixedStops 0 le_rfl) workedTauPlus) / 2 <
        dwellRisk (workedFixedStops 0 le_rfl) workedTauB := by linarith
  have hnconv : ¬ Convex ℝ workedRealizedMenu := fun hconv => by
    have hm1 : workedOutcomeVec workedTauMinus ∈ workedRealizedMenu := by
      rw [workedRealizedMenu_def]; simp
    have hm2 : workedOutcomeVec workedTauPlus ∈ workedRealizedMenu := by
      rw [workedRealizedMenu_def]; simp
    have hmid := hconv hm1 hm2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [workedRealizedMenu_def] at hmid
    rcases hmid with h | h | h
    · have h0 := congrFun h 0
      simp only [workedOutcomeVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      change 1 / 2 * workedScheduleTime 0 le_rfl workedTauMinus +
        1 / 2 * workedScheduleTime 0 le_rfl workedTauPlus =
        workedScheduleTime 0 le_rfl workedTauMinus at h0
      linarith
    · have h1 := congrFun h 1
      simp only [workedOutcomeVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      change 1 / 2 * dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus +
        1 / 2 * dwellRisk (workedFixedStops 0 le_rfl) workedTauPlus =
        dwellRisk (workedFixedStops 0 le_rfl) workedTauB at h1
      linarith
    · have h0 := congrFun h 0
      simp only [workedOutcomeVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      change 1 / 2 * workedScheduleTime 0 le_rfl workedTauMinus +
        1 / 2 * workedScheduleTime 0 le_rfl workedTauPlus =
        workedScheduleTime 0 le_rfl workedTauPlus at h0
      linarith
  have heff : Multiobjective.IsEfficient workedRealizedMenu id (workedOutcomeVec workedTauB) := by
    refine Multiobjective.isEfficient_iff_eq_of_le.mpr
      ⟨by rw [workedRealizedMenu_def]; simp, fun y hy hle => ?_⟩
    rw [workedRealizedMenu_def] at hy
    rcases hy with rfl | rfl | rfl
    · have h1 := hle 1
      rw [id_eq, id_eq, workedOutcomeVec_def, workedOutcomeVec_def] at h1
      change dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus ≤
        dwellRisk (workedFixedStops 0 le_rfl) workedTauB at h1
      linarith
    · rfl
    · have h0 := hle 0
      rw [id_eq, id_eq, workedOutcomeVec_def, workedOutcomeVec_def] at h0
      change workedScheduleTime 0 le_rfl workedTauPlus ≤
        workedScheduleTime 0 le_rfl workedTauB at h0
      linarith
  exact ⟨hmem_M, hmem_B, hmem_P, hconc, hnconv, heff⟩

/-- Risk-cap optimality of `workedTauB` on `workedRealizedMenu` at `ρ = 0.0555` (`main.tex:1825`):
`R_B ≤ 0.0555 < R_-`, and `workedOutcomeVec workedTauB` minimizes schedule time among outcomes in
`workedRealizedMenu` satisfying `R ≤ 0.0555`. -/
theorem worked_realized_cap_optimality :
    dwellRisk (workedFixedStops 0 le_rfl) workedTauB ≤ 555 / 10000 ∧
    555 / 10000 < dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus ∧
    IsMinOn (fun v : Fin 2 → ℝ => v 0)
      {v ∈ workedRealizedMenu | v 1 ≤ 555 / 10000} (workedOutcomeVec workedTauB) := by
  obtain ⟨hB_enc, hM_enc, _, _⟩ := worked_witness_risk_enclosures
  obtain ⟨hTB, _, hTP, _⟩ := worked_witness_times
  rw [abs_lt] at hB_enc hM_enc
  refine ⟨by linarith, by linarith, fun v hv => ?_⟩
  rcases hv with ⟨hvm, hv1⟩
  rw [workedRealizedMenu_def] at hvm
  rcases hvm with rfl | rfl | rfl
  · rw [workedOutcomeVec_def] at hv1
    change dwellRisk (workedFixedStops 0 le_rfl) workedTauMinus ≤ 555 / 10000 at hv1
    linarith
  · exact le_rfl
  · rw [workedOutcomeVec_def, workedOutcomeVec_def]
    change workedScheduleTime 0 le_rfl workedTauB ≤ workedScheduleTime 0 le_rfl workedTauPlus
    linarith

/-- Universal nonnegative Lagrangian scalarization suboptimality of `workedTauB`
    (`main.tex:1825–1828`):
for every `λ ≥ 0`, `min (J_λ(τ_-), J_λ(τ_+)) < J_λ(τ_B)`, so `workedTauB` is never a scalarized
minimizer over `{0, ..., 8}^6` or `ℝ₊^6`. -/
theorem worked_realized_scalarization_gap {lam : ℝ} (hlam : 0 ≤ lam) :
    min (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauMinus)
        (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauPlus) <
      dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauB ∧
    ¬ IsMinOn (dwellScalarCost (workedFixedStops 0 le_rfl) lam)
        workedIntDwellMenu workedTauB ∧
    ¬ IsMinOn (dwellScalarCost (workedFixedStops 0 le_rfl) lam)
        (ODE.nonnegOrthant (Fin 6)) workedTauB := by
  obtain ⟨hmem_M, _, hmem_P, hconc, _, _⟩ := worked_realized_frontier_witness
  obtain ⟨hTB, hTM, _, hTmid⟩ := worked_witness_times
  have hnn_M : workedTauMinus ∈ ODE.nonnegOrthant (Fin 6) := fun j => by
    rw [workedTauMinus_def]; fin_cases j <;> norm_num
  have hnn_P : workedTauPlus ∈ ODE.nonnegOrthant (Fin 6) := fun j => by
    rw [workedTauPlus_def]; fin_cases j <;> norm_num
  have hft : (workedFixedStops 0 le_rfl).fixedTransitTime = 10 / 3 := by
    rw [← workedZeroStops_def, FixedStopSequence.fixedTransitTime_def, Fin.sum_univ_seven]
    simp only [wf_transitDur_eq]; norm_num
  have hcost : ∀ τ, dwellScalarCost (workedFixedStops 0 le_rfl) lam τ =
      workedScheduleTime 0 le_rfl τ + lam * dwellRisk (workedFixedStops 0 le_rfl) τ := fun τ => by
    rw [dwellScalarCost_def, hft, ← workedScheduleTime_eq]
  have hmin_lt : min (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauMinus)
      (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauPlus) <
        dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauB := by
    rcases hlam.eq_or_lt with rfl | hpos
    · refine (min_le_left _ _).trans_lt ?_
      rw [hcost, hcost]; linarith [hTB, hTM]
    · have havg_lt : (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauMinus +
          dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauPlus) / 2 <
            dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauB := by
        rw [hcost, hcost, hcost]
        have hmul := mul_lt_mul_of_pos_left hconc hpos
        linarith [hTmid]
      linarith [min_le_left (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauMinus)
        (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauPlus),
        min_le_right (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauMinus)
          (dwellScalarCost (workedFixedStops 0 le_rfl) lam workedTauPlus)]
  refine ⟨hmin_lt, fun hmin => ?_, fun hmin => ?_⟩
  · rcases min_lt_iff.mp hmin_lt with h1 | h2
    · exact not_lt_of_ge (isMinOn_iff.mp hmin _ hmem_M) h1
    · exact not_lt_of_ge (isMinOn_iff.mp hmin _ hmem_P) h2
  · rcases min_lt_iff.mp hmin_lt with h1 | h2
    · exact not_lt_of_ge (isMinOn_iff.mp hmin _ hnn_M) h1
    · exact not_lt_of_ge (isMinOn_iff.mp hmin _ hnn_P) h2

end Papers.arxiv_2510_17551
end
