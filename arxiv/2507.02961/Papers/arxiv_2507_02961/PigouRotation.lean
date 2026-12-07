module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Pigou Network Multi-Period Rotation and Pareto Improvement

This module formalizes Section 3.1 ("Mathematical Formulation Using Pigou's Network") and Appendix C
("Proof of Pareto-Improving Coordination Benefits") of Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
Henan Zhu, Yudai Honma, and Ram M. Pendyala, *"Flow-Through Tensors: A Unified Computational Graph
Architecture for Multi-Layer Transportation Network Optimization"* (`arXiv:2507.02961`), under
standard Lean axioms.

## Main declarations

* `pigouTravelTimeB`, `pigouTotalCost`, `pigouUEFlow`, `pigouUETime`, `pigouUE_unique`,
  `pigouSystemOptimal_beta_one`, `pigouPriceOfAnarchy_beta_one`: single-period Pigou network with
  constant route `a` (`t_a = 1`) and power-law route `b` (`t_b(x) = x ^ β`), pure UE (`x = 1`,
  `t_UE = 1`), SO for `β = 1` (`x = 1/2`, `t_SO = 3/4`), and Price of Anarchy `4 / 3`.
* `alternatingRotation`, `rotationDayFlow`, `PigouGroup`, `PigouDay`, `PigouRoute`,
  `pigouTwoDayRoute`, `pigouGroupShare`, `pigouTwoDayRouteFlow`,
  `rotationDayFlow_alternating_eq_routeB`, `pigouTwoDayGroupTime`, `pigouParticipantAvgTime`,
  `pigouNonParticipantAvgTime`, `pigouRotatedSystemCost`, `pigouRotatedPoA`, `pigouBenefit`:
  two-day rotation schedules (`P1`, `P2`, `NP`), day-wise flows and travel times, mode-averaged
  participant/non-participant travel times, system cost `p / 2 + (1 - p / 2) ^ (β + 1)`,
  rotated-vs-UE cost ratio `PoA`, and benefit `Δ_p = t_UE - t_SO`.
* `pigou_pareto_participant_lt`, `pigou_pareto_nonParticipant_lt`, `pigou_pareto_systemCost_lt`,
  `pigou_pareto_improvement`, `hasDerivAt_pigouRotatedSystemCost`, `pigou_benefit_le_linear`,
  `pigou_benefit_taylor_bound`, `pigou_benefit_ratio_tendsto`: formal proof of the Pareto
  improvement over pure UE for `p ∈ (0, 1]` and `β ≥ 1`, derivative and local monotonicity of the
  rotated system cost, global Bernoulli upper bound `Δ_p ≤ β * p / 2`, exact `O(p^2)` Taylor
  remainder bound, and small-`p` ratio limit `Δ_p / (β * p / 2) → 1`.
* `pigou_systemCost_beta_one_antitone`, `pigou_normalizedSystemCost_beta_one_antitone`,
  `pigouRotatedPoA_lt_of_beta_one`, `pigouRotatedPoA_zero_lt_half`,
  `pigou_systemCost_beta_two_increases_near_one`, `pigouRotatedPoA_beta_two_lt_near_one`:
  monotonicity of rotated/normalized system cost and strict increase of `PoA` for `β = 1`,
  together with `β = 2` non-monotonicity witnesses near `p = 1`.

## Source correspondence

* Section 3.1 (lines 754–845) and Appendix C (lines 1335–1372) of
  `main.tex` (`arXiv:2507.02961`):
  - Single-period Pigou benchmark (`β = 1`, `t_SO = 3/4`, `t_UE = 1`, `PoA = 4/3`):
    `pigouUE_unique`, `pigouSystemOptimal_beta_one`, `pigouPriceOfAnarchy_beta_one`.
  - Multi-period rotation matrix and day flow (`main.tex` line 785): `alternatingRotation`,
    `alternatingRotation_two_four`, `rotationDayFlow`, `rotationDayFlow_alternating_eq_routeB`.
  - Two-day 3rd-order flow/travel-time tensor: `pigouTwoDayRoute`, `pigouGroupShare`,
    `pigouTwoDayRouteFlow`, `pigouTwoDayGroupTime`.
  - Mode-averaged travel times (`\eqref{eq:tnp}`, `(C.1)`, `(C.3)`): `pigouParticipantAvgTime`,
    `pigouNonParticipantAvgTime`, `pigouRotatedSystemCost_eq`, `pigouBenefit_eq`.
  - Pareto-improving theorem (`\label{thm:pareto}`): `pigou_pareto_participant_lt`,
    `pigou_pareto_nonParticipant_lt`, `pigou_pareto_systemCost_lt`, `pigou_pareto_improvement`,
    `pigou_systemCost_beta_one_antitone`, `pigou_normalizedSystemCost_beta_one_antitone`.
  - First-order Taylor approximation (`(C.4)`–`(C.5)`): `pigou_benefit_le_linear`,
    `pigou_benefit_taylor_bound`, `pigou_benefit_ratio_tendsto`.
  - Non-vacuity, boundary, and `PoA` monotonicity witnesses: `pigou_witness_beta_one_half`,
    `pigou_zero_participation_witness`, `pigouRotatedPoA_lt_of_beta_one`,
    `pigouRotatedPoA_zero_lt_half`, `pigou_systemCost_beta_two_increases_near_one`,
    `pigouRotatedPoA_beta_two_lt_near_one`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open Real

/-! ### 1. Single-Period Pigou Benchmark -/

section SinglePeriodPigou

/-- Travel time on route `b` of Pigou's network as a function of route-`b` flow `x` and
congestion sensitivity `β`. Route `a` has constant travel time `1`. -/
noncomputable def pigouTravelTimeB (β x : ℝ) : ℝ := x ^ β

theorem pigouTravelTimeB_def (β x : ℝ) : pigouTravelTimeB β x = x ^ β := rfl

@[simp, grind =]
theorem pigouTravelTimeB_one (β : ℝ) : pigouTravelTimeB β 1 = 1 := by
  simp [pigouTravelTimeB_def]

/-- Average network travel time in the single-period Pigou network when fraction `x ∈ [0, 1]`
uses route `b` and `1 - x` uses route `a`: `T(x) = (1 - x) * 1 + x * x ^ β`. -/
noncomputable def pigouTotalCost (β x : ℝ) : ℝ := (1 - x) * 1 + x * x ^ β

theorem pigouTotalCost_def (β x : ℝ) : pigouTotalCost β x = (1 - x) * 1 + x * x ^ β := rfl

/-- Pure user equilibrium (UE) split in the single-period Pigou network (`x_b = 1`, `t_UE = 1`). -/
def pigouUEFlow : ℝ := 1

/-- Pure user equilibrium system travel time (`t_UE = 1`). -/
noncomputable def pigouUETime (β : ℝ) : ℝ := pigouTotalCost β pigouUEFlow

@[simp, grind =]
theorem pigouUETime_eq_one (β : ℝ) : pigouUETime β = 1 := by
  simp [pigouUETime, pigouTotalCost_def, pigouUEFlow]

/-- Wardrop UE characterization on `[0, 1]` for `β > 0`: `x = 1` is the unique flow split where
no user has a strictly faster route (`x < 1` implies `t_b(x) < 1 = t_a`). -/
theorem pigouUE_unique {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hwardrop : x < 1 → pigouTravelTimeB β x ≥ 1) : x = 1 := by
  by_contra hne
  have hlt : x < 1 := lt_of_le_of_ne hx1 hne
  have htb : pigouTravelTimeB β x < 1 := by
    rw [pigouTravelTimeB_def]
    exact Real.rpow_lt_one hx0 hlt hβ
  linarith [hwardrop hlt]

/-- For `β = 1`, the single-period Pigou total cost equals `(x - 1/2)^2 + 3/4`. -/
theorem pigouTotalCost_beta_one (x : ℝ) :
    pigouTotalCost 1 x = (x - 1 / 2) ^ 2 + 3 / 4 := by
  rw [pigouTotalCost_def, Real.rpow_one]
  ring

/-- For `β = 1`, `x = 1/2` uniquely minimizes `pigouTotalCost 1 x` with value `t_SO = 3/4`. -/
theorem pigouSystemOptimal_beta_one :
    pigouTotalCost 1 (1 / 2) = 3 / 4 ∧ ∀ x : ℝ, 3 / 4 ≤ pigouTotalCost 1 x ∧
      (pigouTotalCost 1 x = 3 / 4 ↔ x = 1 / 2) := by
  refine ⟨by norm_num [pigouTotalCost_beta_one], fun x ↦ ⟨?_, ?_⟩⟩
  · rw [pigouTotalCost_beta_one]
    linarith [sq_nonneg (x - 1 / 2)]
  · rw [pigouTotalCost_beta_one]
    constructor
    · intro h
      have hsq : (x - 1 / 2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro hx
      rw [hx]
      norm_num

/-- Single-period Price of Anarchy `t_UE / t_SO` for `β = 1` equals `4 / 3`. -/
theorem pigouPriceOfAnarchy_beta_one :
    pigouUETime 1 / pigouTotalCost 1 (1 / 2) = 4 / 3 := by
  rw [pigouUETime_eq_one, pigouSystemOptimal_beta_one.1]
  norm_num

end SinglePeriodPigou

/-! ### 2. Multi-Period Rotation Tensor and Table 7 Summary -/

section MultiPeriodRotation

/-- Illustrative alternating rotation matrix: subgroup 1 uses SO on even 0-indexed days
(`1, 3, ...` 1-indexed) and subgroup 2 uses SO on odd days. -/
def alternatingRotation (I D : ℕ) (i : Fin I) (d : Fin D) : ℝ :=
  if (i.1 + d.1) % 2 = 0 then 1 else 0

theorem alternatingRotation_def (I D : ℕ) (i : Fin I) (d : Fin D) :
    alternatingRotation I D i d = if (i.1 + d.1) % 2 = 0 then 1 else 0 := rfl

/-- Exact entries of the 2-group, 4-day rotation matrix (`1,0,1,0` and `0,1,0,1`). -/
theorem alternatingRotation_two_four :
    (fun d : Fin 4 ↦ alternatingRotation 2 4 0 d) = ![1, 0, 1, 0] ∧
      (fun d : Fin 4 ↦ alternatingRotation 2 4 1 d) = ![0, 1, 0, 1] := by
  constructor <;> ext d <;> fin_cases d <;> simp [alternatingRotation]

/-- Multi-period temporal flow pattern on a fixed day:
`x^(d) = ∑ i, (R i * xSO i + (1 - R i) * xUE i)`. -/
def rotationDayFlow {I : ℕ} (R : Fin I → ℝ) (xSO xUE : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, (R i * xSO i + (1 - R i) * xUE i)

theorem rotationDayFlow_def {I : ℕ} (R xSO xUE : Fin I → ℝ) :
    rotationDayFlow R xSO xUE = ∑ i : Fin I, (R i * xSO i + (1 - R i) * xUE i) := rfl

/-- Three user groups in the two-day Pigou rotation scheme. -/
inductive PigouGroup : Type
  | p1
  | p2
  | np
  deriving DecidableEq, Repr

/-- Two planning days in the two-day Pigou rotation scheme. -/
inductive PigouDay : Type
  | day1
  | day2
  deriving DecidableEq, Repr

/-- Two routes in Pigou's network: route `a` (constant time `1`) and route `b` (`x ^ β`). -/
inductive PigouRoute : Type
  | routeA
  | routeB
  deriving DecidableEq, Repr

/-- Route choice assigned to each user group on each day in the two-day Pigou rotation. -/
def pigouTwoDayRoute : PigouDay → PigouGroup → PigouRoute
  | .day1, .p1 => .routeA
  | .day1, .p2 => .routeB
  | .day1, .np => .routeB
  | .day2, .p1 => .routeB
  | .day2, .p2 => .routeA
  | .day2, .np => .routeB

/-- Group population shares under participation rate `p`: `p/2` for `P1`, `p/2` for `P2`,
and `1 - p` for `NP`. -/
noncomputable def pigouGroupShare (p : ℝ) : PigouGroup → ℝ
  | .p1 => p / 2
  | .p2 => p / 2
  | .np => 1 - p

/-- The population shares of `P1`, `P2`, and `NP` sum to total demand `1`. -/
theorem pigouGroupShare_sum (p : ℝ) :
    pigouGroupShare p .p1 + pigouGroupShare p .p2 + pigouGroupShare p .np = 1 := by
  simp only [pigouGroupShare]
  ring

/-- Total flow on route `r` on day `d`: `f_a = p / 2` and `f_b = 1 - p / 2` on both days. -/
noncomputable def pigouTwoDayRouteFlow (p : ℝ) (d : PigouDay) (r : PigouRoute) : ℝ :=
  (if pigouTwoDayRoute d .p1 = r then pigouGroupShare p .p1 else 0) +
  (if pigouTwoDayRoute d .p2 = r then pigouGroupShare p .p2 else 0) +
  (if pigouTwoDayRoute d .np = r then pigouGroupShare p .np else 0)

@[simp, grind =]
theorem pigouTwoDayRouteFlow_routeA (p : ℝ) (d : PigouDay) :
    pigouTwoDayRouteFlow p d .routeA = p / 2 := by
  cases d <;> simp [pigouTwoDayRouteFlow, pigouTwoDayRoute, pigouGroupShare]

@[simp, grind =]
theorem pigouTwoDayRouteFlow_routeB (p : ℝ) (d : PigouDay) :
    pigouTwoDayRouteFlow p d .routeB = 1 - p / 2 := by
  cases d <;> simp [pigouTwoDayRouteFlow, pigouTwoDayRoute, pigouGroupShare] <;> ring

/-- Under the two-group alternating rotation schedule (`P1` and `P2` alternating between route `a`
with zero route-`b` contribution and route `b` with share `p / 2`, while `NP` remains on route
`b` with share `1 - p`), `rotationDayFlow` recovers `pigouTwoDayRouteFlow` on route `b`. -/
theorem rotationDayFlow_alternating_eq_routeB (d : Fin 2) (p : ℝ) :
    let R : Fin 3 → ℝ := ![alternatingRotation 2 2 0 d, alternatingRotation 2 2 1 d, 0]
    let xSO : Fin 3 → ℝ := ![0, 0, 0]
    let xUE : Fin 3 → ℝ := ![p / 2, p / 2, 1 - p]
    rotationDayFlow R xSO xUE =
      pigouTwoDayRouteFlow p (if d = 0 then .day1 else .day2) .routeB := by
  intro R xSO xUE
  rw [rotationDayFlow_def, Fin.sum_univ_three]
  fin_cases d <;>
    simp [R, xSO, xUE, alternatingRotation, pigouTwoDayRouteFlow_routeB] <;>
    ring

/-- Third-order Flow-and-Travel-Time tensor entry `(d, g) ↦ travelTime` over two days. -/
noncomputable def pigouTwoDayGroupTime (β p : ℝ) (d : PigouDay) (g : PigouGroup) : ℝ :=
  match pigouTwoDayRoute d g with
  | .routeA => 1
  | .routeB => (pigouTwoDayRouteFlow p d .routeB) ^ β

@[simp, grind =]
theorem pigouTwoDayGroupTime_day1_p1 (β p : ℝ) :
    pigouTwoDayGroupTime β p .day1 .p1 = 1 := rfl

@[simp, grind =]
theorem pigouTwoDayGroupTime_day1_p2 (β p : ℝ) :
    pigouTwoDayGroupTime β p .day1 .p2 = (1 - p / 2) ^ β := by
  simp [pigouTwoDayGroupTime, pigouTwoDayRoute]

@[simp, grind =]
theorem pigouTwoDayGroupTime_day1_np (β p : ℝ) :
    pigouTwoDayGroupTime β p .day1 .np = (1 - p / 2) ^ β := by
  simp [pigouTwoDayGroupTime, pigouTwoDayRoute]

@[simp, grind =]
theorem pigouTwoDayGroupTime_day2_p1 (β p : ℝ) :
    pigouTwoDayGroupTime β p .day2 .p1 = (1 - p / 2) ^ β := by
  simp [pigouTwoDayGroupTime, pigouTwoDayRoute]

@[simp, grind =]
theorem pigouTwoDayGroupTime_day2_p2 (β p : ℝ) :
    pigouTwoDayGroupTime β p .day2 .p2 = 1 := rfl

@[simp, grind =]
theorem pigouTwoDayGroupTime_day2_np (β p : ℝ) :
    pigouTwoDayGroupTime β p .day2 .np = (1 - p / 2) ^ β := by
  simp [pigouTwoDayGroupTime, pigouTwoDayRoute]

/-- Mode-averaged participant travel time over the two-day horizon:
`t̄_P(β, p) = (1 + (1 - p / 2) ^ β) / 2`. -/
noncomputable def pigouParticipantAvgTime (β p : ℝ) : ℝ :=
  (1 + (1 - p / 2) ^ β) / 2

theorem pigouParticipantAvgTime_def (β p : ℝ) :
    pigouParticipantAvgTime β p = (1 + (1 - p / 2) ^ β) / 2 := rfl

/-- Mode-average over `PigouDay` for both participating subgroups `P1` and `P2` equals
`pigouParticipantAvgTime β p`. -/
theorem pigouParticipantAvgTime_eq_modeAvg (β p : ℝ) :
    (pigouTwoDayGroupTime β p .day1 .p1 + pigouTwoDayGroupTime β p .day2 .p1) / 2 =
      pigouParticipantAvgTime β p ∧
    (pigouTwoDayGroupTime β p .day1 .p2 + pigouTwoDayGroupTime β p .day2 .p2) / 2 =
      pigouParticipantAvgTime β p := by
  simp [pigouParticipantAvgTime_def, add_comm]

/-- Mode-averaged non-participant travel time (`\eqref{eq:tnp}`):
`t̄_NP(β, p) = (1 - p / 2) ^ β`. -/
noncomputable def pigouNonParticipantAvgTime (β p : ℝ) : ℝ :=
  (1 - p / 2) ^ β

theorem pigouNonParticipantAvgTime_def (β p : ℝ) :
    pigouNonParticipantAvgTime β p = (1 - p / 2) ^ β := rfl

/-- Mode-average over `PigouDay` for non-participants `NP` equals
`pigouNonParticipantAvgTime β p`. -/
theorem pigouNonParticipantAvgTime_eq_modeAvg (β p : ℝ) :
    (pigouTwoDayGroupTime β p .day1 .np + pigouTwoDayGroupTime β p .day2 .np) / 2 =
      pigouNonParticipantAvgTime β p := by
  simp [pigouNonParticipantAvgTime_def]

/-- Average system travel cost under two-day rotation (`(C.1)`):
`t_SO(β, p) = p * t̄_P(β, p) + (1 - p) * t̄_NP(β, p)`. -/
noncomputable def pigouRotatedSystemCost (β p : ℝ) : ℝ :=
  p * pigouParticipantAvgTime β p + (1 - p) * pigouNonParticipantAvgTime β p

theorem pigouRotatedSystemCost_def (β p : ℝ) :
    pigouRotatedSystemCost β p =
      p * pigouParticipantAvgTime β p + (1 - p) * pigouNonParticipantAvgTime β p := rfl

/-- Exact algebraic identity `(C.1)`:
`t_SO(β, p) = p / 2 + (1 - p / 2) ^ (β + 1)` whenever `1 - p / 2 > 0`. -/
theorem pigouRotatedSystemCost_eq {β p : ℝ} (hp : 1 - p / 2 > 0) :
    pigouRotatedSystemCost β p = p / 2 + (1 - p / 2) ^ (β + 1) := by
  rw [pigouRotatedSystemCost_def, pigouParticipantAvgTime_def, pigouNonParticipantAvgTime_def,
    Real.rpow_add hp, Real.rpow_one]
  ring

/-- Price of Anarchy of pure UE relative to the rotated system cost:
`PoA(β, p) = t_UE / t_SO(β, p) = 1 / t_SO(β, p)`. -/
noncomputable def pigouRotatedPoA (β p : ℝ) : ℝ :=
  pigouUETime β / pigouRotatedSystemCost β p

theorem pigouRotatedPoA_def (β p : ℝ) :
    pigouRotatedPoA β p = pigouUETime β / pigouRotatedSystemCost β p := rfl

/-- Road-user coordination benefit `(C.3)`: `Δ_p = t_UE - t_SO = 1 - t_SO(β, p)`. -/
noncomputable def pigouBenefit (β p : ℝ) : ℝ :=
  pigouUETime β - pigouRotatedSystemCost β p

theorem pigouBenefit_def (β p : ℝ) :
    pigouBenefit β p = pigouUETime β - pigouRotatedSystemCost β p := rfl

/-- Explicit algebraic form of the rotation benefit:
`Δ_p = 1 - (p / 2 + (1 - p / 2) ^ (β + 1))` whenever `1 - p / 2 > 0`. -/
theorem pigouBenefit_eq {β p : ℝ} (hp : 1 - p / 2 > 0) :
    pigouBenefit β p = 1 - (p / 2 + (1 - p / 2) ^ (β + 1)) := by
  rw [pigouBenefit_def, pigouUETime_eq_one, pigouRotatedSystemCost_eq hp]

end MultiPeriodRotation

/-! ### 3. Pareto Improvement, Derivative, and Appendix C Taylor Bounds -/

section ParetoTheorem

private lemma one_sub_half_pos {p : ℝ} (hp1 : p ≤ 1) : 0 < 1 - p / 2 := by
  linarith

private lemma one_sub_half_lt_one {p : ℝ} (hp0 : 0 < p) : 1 - p / 2 < 1 := by
  linarith

/-- Non-participants strictly improve over pure UE (`t̄_NP < 1`) whenever `0 < p ≤ 1` and
`0 < β` (in particular for all `β ≥ 1`). -/
theorem pigou_pareto_nonParticipant_lt {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    pigouNonParticipantAvgTime β p < pigouUETime β := by
  rw [pigouNonParticipantAvgTime_def, pigouUETime_eq_one]
  exact Real.rpow_lt_one (one_sub_half_pos hp1).le (one_sub_half_lt_one hp0) hβ

/-- Participants strictly improve over pure UE (`t̄_P < 1`) whenever `0 < p ≤ 1` and `0 < β`
(in particular for all `β ≥ 1`). -/
theorem pigou_pareto_participant_lt {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    pigouParticipantAvgTime β p < pigouUETime β := by
  have hnp : (1 - p / 2) ^ β < 1 :=
    Real.rpow_lt_one (one_sub_half_pos hp1).le (one_sub_half_lt_one hp0) hβ
  rw [pigouParticipantAvgTime_def, pigouUETime_eq_one]
  linarith

/-- Average system travel cost strictly improves (`t_SO < t_UE = 1`) whenever `0 < p ≤ 1` and
`0 < β` (in particular for all `β ≥ 1`). -/
theorem pigou_pareto_systemCost_lt {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    pigouRotatedSystemCost β p < pigouUETime β := by
  have hP := pigou_pareto_participant_lt hβ hp0 hp1
  have hNP := pigou_pareto_nonParticipant_lt hβ hp0 hp1
  rw [pigouRotatedSystemCost_def, pigouUETime_eq_one]
  rw [pigouUETime_eq_one] at hP hNP
  nlinarith

/-- `t_SO(β, p) > 0` for `0 ≤ p ≤ 1`. -/
theorem pigouRotatedSystemCost_pos (β : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < pigouRotatedSystemCost β p := by
  have hhalf : 0 < 1 - p / 2 := one_sub_half_pos hp1
  rw [pigouRotatedSystemCost_eq hhalf]
  have hpow : 0 < (1 - p / 2) ^ (β + 1) := Real.rpow_pos_of_pos hhalf (β + 1)
  linarith

/-- **Main Pareto Improvement Theorem:**
For any participation rate `p ∈ (0, 1]` and congestion sensitivity `β ≥ 1`, the two-day rotation
achieves:
1. Strict improvement for participants: `t̄_P < t_UE = 1`,
2. Strict improvement for non-participants: `t̄_NP < t_UE = 1`,
3. Strictly lower system cost `0 < t_SO < t_UE = 1` and strictly positive benefit `Δ_p > 0`,
4. Strictly lower system-cost ratio (`1 < t_UE / t_SO`). -/
theorem pigou_pareto_improvement {β p : ℝ} (hβ : 1 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    pigouParticipantAvgTime β p < pigouUETime β ∧
    pigouNonParticipantAvgTime β p < pigouUETime β ∧
    0 < pigouRotatedSystemCost β p ∧
    pigouRotatedSystemCost β p < pigouUETime β ∧
    0 < pigouBenefit β p ∧
    1 < pigouRotatedPoA β p := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hP := pigou_pareto_participant_lt hβ_pos hp0 hp1
  have hNP := pigou_pareto_nonParticipant_lt hβ_pos hp0 hp1
  have hSO_pos := pigouRotatedSystemCost_pos β hp0.le hp1
  have hSO_lt := pigou_pareto_systemCost_lt hβ_pos hp0 hp1
  have hben : 0 < pigouBenefit β p := by
    rw [pigouBenefit_def]
    linarith
  have hpoa : 1 < pigouRotatedPoA β p := by
    rw [pigouRotatedPoA_def, pigouUETime_eq_one, one_lt_div hSO_pos]
    rwa [pigouUETime_eq_one] at hSO_lt
  exact ⟨hP, hNP, hSO_pos, hSO_lt, hben, hpoa⟩

/-- Derivative of `p ↦ t_SO(β, p)` for `p < 2`:
`d/dp t_SO(β, p) = (1 - (β + 1) * (1 - p / 2) ^ β) / 2` (in particular `-β / 2 < 0` at `p = 0`). -/
theorem hasDerivAt_pigouRotatedSystemCost {β p : ℝ} (hp : p < 2) :
    HasDerivAt (pigouRotatedSystemCost β)
      ((1 - (β + 1) * (1 - p / 2) ^ β) / 2) p := by
  have hpos : 0 < 1 - p / 2 := by linarith
  have heq : ∀ᶠ x in nhds p, pigouRotatedSystemCost β x = x / 2 + (1 - x / 2) ^ (β + 1) := by
    filter_upwards [eventually_lt_nhds hp] with x hx
    exact pigouRotatedSystemCost_eq (by linarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) p := (hasDerivAt_id p).div_const 2
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / 2) (-(1 / 2)) p := by
    have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + (-1 / 2) * x) (0 + (-1 / 2) * 1) p :=
      (hasDerivAt_const p (1 : ℝ)).add ((hasDerivAt_id p).const_mul (-1 / 2))
    convert hsub using 1 <;> [ext x; skip] <;> ring
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x / 2) ^ (β + 1))
      (-(1 / 2) * (β + 1) * (1 - p / 2) ^ (β + 1 - 1)) p :=
    hlin.rpow_const (Or.inl hpos.ne')
  have hsum := h1.add hpow
  convert hsum using 1
  simp only [add_sub_cancel_right]
  ring

/-- Global linear upper bound on the rotation benefit: for `0 ≤ β` and `p ≤ 1`,
`Δ_p ≤ β * p / 2` by Bernoulli's inequality. -/
theorem pigou_benefit_le_linear {β p : ℝ} (hβ : 0 ≤ β) (hp1 : p ≤ 1) :
    pigouBenefit β p ≤ β * p / 2 := by
  have hpos : 0 < 1 - p / 2 := one_sub_half_pos hp1
  rw [pigouBenefit_eq hpos]
  have hbern : 1 + (β + 1) * (-p / 2) ≤ (1 + (-p / 2)) ^ (β + 1) :=
    one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
  have hrew : 1 + (-p / 2) = 1 - p / 2 := by ring
  rw [hrew] at hbern
  linarith

/-- Exact second-order Taylor remainder bound for Appendix C (`(C.4)`–`(C.5)`):
for any `β ≥ 1` and `p ∈ [0, 1]`,
`0 ≤ β * p / 2 - Δ_p ≤ ((β + 1) * β / 4) * p ^ 2`,
so `Δ_p = β * p / 2 - O(p ^ 2)` and `Δ_p / (β * p / 2) → 1` as `p → 0⁺`. -/
theorem pigou_benefit_taylor_bound {β p : ℝ} (hβ : 1 ≤ β) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ β * p / 2 - pigouBenefit β p ∧
    β * p / 2 - pigouBenefit β p ≤ ((β + 1) * β / 4) * p ^ 2 := by
  have hlower : 0 ≤ β * p / 2 - pigouBenefit β p := by
    linarith [pigou_benefit_le_linear (zero_le_one.trans hβ) hp1]
  refine ⟨hlower, ?_⟩
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [pigouBenefit_eq (by norm_num)]
    norm_num
  · let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (β + 1)
    have hg_diff : ∀ t ∈ Set.Icc (0 : ℝ) (p / 2),
        HasDerivAt g (-(β + 1) * (1 - t) ^ β) t := by
      intro t ht
      have hpos : 0 < 1 - t := by linarith [ht.2, hp1]
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + (-1 : ℝ) * x) (0 + (-1 : ℝ) * 1) t :=
          (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (-1 : ℝ))
        convert hsub using 1 <;> [ext x; skip] <;> ring
      have hr := hlin.rpow_const (p := β + 1) (Or.inl hpos.ne')
      convert hr using 1
      simp only [add_sub_cancel_right]
      ring
    have hg_cont : ContinuousOn g (Set.Icc 0 (p / 2)) := fun t ht ↦
      (hg_diff t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -(β + 1) * (1 - t) ^ β)
      (by positivity : 0 < p / 2) hg_cont (fun t ht ↦ hg_diff t ⟨ht.1.le, ht.2.le⟩)
    rw [eq_div_iff (by linarith : (p / 2 : ℝ) - 0 ≠ 0)] at hceq
    have hpow_diff : 1 - (1 - c) ^ β ≤ β * c := by
      have hbern : 1 + β * (-c) ≤ (1 + (-c)) ^ β :=
        one_add_mul_self_le_rpow_one_add (by linarith [hc.2, hp1]) hβ
      have hrew : 1 + (-c) = 1 - c := by ring
      rw [hrew] at hbern
      linarith
    have hben_eq : pigouBenefit β p = 1 - (p / 2 + g (p / 2)) := by
      rw [pigouBenefit_eq (one_sub_half_pos hp1)]
    have hg0 : g 0 = 1 := by simp [g]
    have hg_half : g (p / 2) = 1 - (β + 1) * (1 - c) ^ β * (p / 2) := by
      have : g (p / 2) - g 0 = -(β + 1) * (1 - c) ^ β * (p / 2 - 0) := hceq.symm
      rw [hg0] at this
      linarith
    have hdiff_eq : β * p / 2 - pigouBenefit β p =
        (β + 1) * (p / 2) * (1 - (1 - c) ^ β) := by
      rw [hben_eq, hg_half]
      ring
    rw [hdiff_eq]
    have hmul1 : (β + 1) * (p / 2) * (1 - (1 - c) ^ β) ≤ (β + 1) * (p / 2) * (β * c) :=
      mul_le_mul_of_nonneg_left hpow_diff (by positivity)
    have hmul2 : (β + 1) * (p / 2) * (β * c) ≤ (β + 1) * (p / 2) * (β * (p / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc.2.le (zero_le_one.trans hβ)) (by positivity)
    calc (β + 1) * (p / 2) * (1 - (1 - c) ^ β)
        ≤ (β + 1) * (p / 2) * (β * (p / 2)) := hmul1.trans hmul2
      _ = ((β + 1) * β / 4) * p ^ 2 := by ring

/-- Ratio limit confirming Appendix C's linear asymptotic `Δ_p / (β * p / 2) → 1` as `p → 0⁺`. -/
theorem pigou_benefit_ratio_tendsto {β : ℝ} (hβ : 1 ≤ β) :
    Filter.Tendsto (fun p : ℝ ↦ pigouBenefit β p / (β * p / 2))
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 1) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hlo : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      1 - ((β + 1) / 2) * p ≤ pigouBenefit β p / (β * p / 2) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 < p := hp.1
    have hp1 : p ≤ 1 := hp.2.le
    have htb := (pigou_benefit_taylor_bound hβ hp0.le hp1).2
    have hden : 0 < β * p / 2 := by positivity
    rw [le_div_iff₀ hden]
    nlinarith [show (1 - ((β + 1) / 2) * p) * (β * p / 2) =
      β * p / 2 - ((β + 1) * β / 4) * p ^ 2 by ring]
  have hhi : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      pigouBenefit β p / (β * p / 2) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 < p := hp.1
    have hp1 : p ≤ 1 := hp.2.le
    have hden : 0 < β * p / 2 := by positivity
    rw [div_le_one hden]
    exact pigou_benefit_le_linear hβ_pos.le hp1
  have ht0 : Filter.Tendsto (fun p : ℝ ↦ 1 - ((β + 1) / 2) * p)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 1) := by
    have h : Filter.Tendsto (fun p : ℝ ↦ 1 - ((β + 1) / 2) * p) (nhds (0 : ℝ))
        (nhds (1 - ((β + 1) / 2) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul Filter.tendsto_id)
    simpa using h.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht0 tendsto_const_nhds hlo hhi

end ParetoTheorem

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete benchmark values at `β = 1`, `p = 1/2`:
`t̄_P = 7/8 < 1`, `t̄_NP = 3/4 < 1`, `t_SO = 13/16 < 1`, `PoA = 16/13 > 1`, `Δ = 3/16 > 0`. -/
theorem pigou_witness_beta_one_half :
    pigouParticipantAvgTime 1 (1 / 2) = 7 / 8 ∧
    pigouNonParticipantAvgTime 1 (1 / 2) = 3 / 4 ∧
    pigouRotatedSystemCost 1 (1 / 2) = 13 / 16 ∧
    pigouRotatedPoA 1 (1 / 2) = 16 / 13 ∧
    pigouBenefit 1 (1 / 2) = 3 / 16 := by
  have hhalf : (0 : ℝ) < 1 - (1 / 2) / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pigouParticipantAvgTime_def]; norm_num
  · simp [pigouNonParticipantAvgTime_def]; norm_num
  · rw [pigouRotatedSystemCost_eq hhalf]; norm_num
  · rw [pigouRotatedPoA_def, pigouUETime_eq_one, pigouRotatedSystemCost_eq hhalf]; norm_num
  · rw [pigouBenefit_eq hhalf]; norm_num

/-- Sharpness witness for `p > 0`: at `p = 0`, no Pareto improvement occurs (`t̄_P = t̄_NP = 1`). -/
theorem pigou_zero_participation_witness (β : ℝ) :
    pigouParticipantAvgTime β 0 = 1 ∧
    pigouNonParticipantAvgTime β 0 = 1 ∧
    pigouRotatedSystemCost β 0 = 1 ∧
    pigouBenefit β 0 = 0 := by
  simp [pigouParticipantAvgTime_def, pigouNonParticipantAvgTime_def,
    pigouRotatedSystemCost_def, pigouBenefit_def]

/-- Monotonicity of rotated system travel time at `β = 1`: since
`t_SO(1, p) = p / 2 + (1 - p / 2) ^ 2 = 3 / 4 + (1 - p) ^ 2 / 4`,
`p ↦ pigouRotatedSystemCost 1 p` is antitone for `p₁ ≤ p₂ ≤ 1` (`t_SO(1, p₂) ≤ t_SO(1, p₁)`). -/
theorem pigou_systemCost_beta_one_antitone {p₁ p₂ : ℝ} (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    pigouRotatedSystemCost 1 p₂ ≤ pigouRotatedSystemCost 1 p₁ := by
  rw [pigouRotatedSystemCost_eq (by linarith), pigouRotatedSystemCost_eq (by linarith)]
  have h1 : (1 - p₁ / 2) ^ (1 + 1 : ℝ) = (1 - p₁ / 2) ^ (2 : ℕ) := by norm_num
  have h2 : (1 - p₂ / 2) ^ (1 + 1 : ℝ) = (1 - p₂ / 2) ^ (2 : ℕ) := by norm_num
  rw [h1, h2]
  nlinarith

/-- The normalized system cost `t_SO(1, p) / t_UE` is antitone for `p₁ ≤ p₂ ≤ 1`. -/
theorem pigou_normalizedSystemCost_beta_one_antitone {p₁ p₂ : ℝ}
    (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    pigouRotatedSystemCost 1 p₂ / pigouUETime 1 ≤
      pigouRotatedSystemCost 1 p₁ / pigouUETime 1 := by
  rw [pigouUETime_eq_one, div_one, div_one]
  exact pigou_systemCost_beta_one_antitone hp12 hp2

/-- For `β = 1`, since `(1 - p/2)^2 + p/2 = 3/4 + (1 - p)^2 / 4`, `t_SO(1, p)` strictly
decreases on `[0, 1]`, so `PoA(1, p) = 1 / t_SO(1, p)` strictly increases on `[0, 1]`. -/
theorem pigouRotatedPoA_lt_of_beta_one {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    pigouRotatedPoA 1 p₁ < pigouRotatedPoA 1 p₂ := by
  have hcost_lt : pigouRotatedSystemCost 1 p₂ < pigouRotatedSystemCost 1 p₁ := by
    rw [pigouRotatedSystemCost_eq (by linarith), pigouRotatedSystemCost_eq (by linarith)]
    have h1 : (1 - p₁ / 2) ^ (1 + 1 : ℝ) = (1 - p₁ / 2) ^ (2 : ℕ) := by norm_num
    have h2 : (1 - p₂ / 2) ^ (1 + 1 : ℝ) = (1 - p₂ / 2) ^ (2 : ℕ) := by norm_num
    rw [h1, h2]
    have hs1 : p₁ / 2 + (1 - p₁ / 2) ^ 2 = 3 / 4 + (1 - p₁) ^ 2 / 4 := by ring
    have hs2 : p₂ / 2 + (1 - p₂ / 2) ^ 2 = 3 / 4 + (1 - p₂) ^ 2 / 4 := by ring
    rw [hs1, hs2]
    nlinarith
  have hpos₂ : 0 < pigouRotatedSystemCost 1 p₂ :=
    pigouRotatedSystemCost_pos 1 (hp₁.trans hp₁₂.le) hp₂
  rw [pigouRotatedPoA_def, pigouRotatedPoA_def, pigouUETime_eq_one]
  exact one_div_lt_one_div_of_lt hpos₂ hcost_lt

/-- Concrete witness that `PoA(1, p)` strictly increases with `p`: `PoA(1, 0) = 1 <
16 / 13 = PoA(1, 1/2)`. -/
theorem pigouRotatedPoA_zero_lt_half :
    pigouRotatedPoA 1 0 < pigouRotatedPoA 1 (1 / 2) := by
  have h0 : pigouRotatedPoA 1 0 = 1 := by
    rw [pigouRotatedPoA_def, pigouUETime_eq_one, (pigou_zero_participation_witness 1).2.2.1]
    norm_num
  have hhalf : pigouRotatedPoA 1 (1 / 2) = 16 / 13 :=
    pigou_witness_beta_one_half.2.2.2.1
  rw [h0, hhalf]
  norm_num

/-- Concrete non-monotonicity witness for `β = 2` near `p = 1`: `t_SO(2, 1) > t_SO(2, 4/5)`. -/
theorem pigou_systemCost_beta_two_increases_near_one :
    pigouRotatedSystemCost 2 (4 / 5) < pigouRotatedSystemCost 2 1 := by
  rw [pigouRotatedSystemCost_eq (by norm_num), pigouRotatedSystemCost_eq (by norm_num)]
  norm_num

/-- Concrete non-monotonicity witness for `PoA(2, p)` near `p = 1`:
`PoA(2, 1) = 8 / 5 < 125 / 77 = PoA(2, 4 / 5)`, directly from `77 / 125 < 5 / 8` for `t_SO`. -/
theorem pigouRotatedPoA_beta_two_lt_near_one :
    pigouRotatedPoA 2 1 < pigouRotatedPoA 2 (4 / 5) := by
  have hpos : 0 < pigouRotatedSystemCost 2 (4 / 5) :=
    pigouRotatedSystemCost_pos 2 (by norm_num) (by norm_num)
  rw [pigouRotatedPoA_def, pigouRotatedPoA_def, pigouUETime_eq_one]
  exact one_div_lt_one_div_of_lt hpos pigou_systemCost_beta_two_increases_near_one

end Witnesses

end Papers.arxiv_2507_02961
