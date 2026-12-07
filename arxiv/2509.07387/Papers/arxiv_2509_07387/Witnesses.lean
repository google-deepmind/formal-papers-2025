module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.StochasticEquiv
public import Papers.arxiv_2509_07387.StochasticMeasureEquiv
public import Papers.arxiv_2509_07387.RollingHorizon
public import Papers.arxiv_2509_07387.LdrInfEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proposition 1 Sharpness Lemmas and Intended-Domain Witnesses (`arXiv:2509.07387`)

Sharpness counterexamples for Proposition 1 hypotheses and joint
intended-domain non-vacuity witnesses for Section 3–4 main results in
`arXiv:2509.07387` (`Nurse_transshipment_problem_2.tex`):

1. **Proposition 1 sharpness lemmas** (`prop1_neg_shortage_sharpness`,
   `prop1_neg_emergency_sharpness`): demonstrating necessity of `0 ≤ spec.shortageCost` and
   `0 ≤ emergencyUnitCost + cancelAdjUnitCost` in `prop_reformulation_policy_le` and
   `prop_reformulation_inf_eq`.
2. **State transition and DP / rolling-horizon witnesses** (`twoHospital_state_witness`,
   `dp_and_rollingSubhorizon_witness`, `continuous_measure_dp_witness`): concrete 2-hospital,
   2-day discrete and non-atomic continuous probability-space witnesses inhabiting all hypotheses
   of `staffingImbalance_eq_state_form`, `plannedCost_add_dpRec_zero_eq_sInf_stochasticObj`,
   `plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure`,
   `sInf_dpMeasure_outer_eq_sInf_stochasticObjMeasure`, and
   `rollingSubhorizon_global_deployFeasible` (including discarded infeasible future recourse).
3. **SRO & LDR LP positive-radius witnesses** (`ldr_lp_positive_slope_witness`,
   `sro_twoHospital_witness`): nontrivial `ε = 1 > 0` witnesses with nonzero planned transfers,
   strictly positive adaptive LDR slope, dual feasibility (`IsLdrLpFeasible`), and rolling-step
   feasibility.

## Main declarations

- `Papers.arxiv_2509_07387.prop1_neg_shortage_sharpness`,
  `Papers.arxiv_2509_07387.prop1_neg_emergency_sharpness`.
- `Papers.arxiv_2509_07387.twoHospital_state_witness`,
  `Papers.arxiv_2509_07387.ldr_lp_positive_slope_witness`,
  `Papers.arxiv_2509_07387.sro_twoHospital_witness`,
  `Papers.arxiv_2509_07387.dp_and_rollingSubhorizon_witness`,
  `Papers.arxiv_2509_07387.continuous_measure_dp_witness`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section SharpnessAndWitnesses

/-- **Proposition 1 sharpness (negative shortage cost)**:
on a `NetworkSpec 1 1` instance with nonnegative `plannedUnitCost`, `emergencyUnitCost`, and
`cancelFee`, and valid non-anticipative `b = 0`, setting `shortageCost 0 0 = -1 < 0` gives
`sroEpigraphObj < sroPolicyObj` (`y = 10` outperforms `y = exactEpigraphY = 1`), showing necessity
of `0 ≤ spec.shortageCost` in `prop_reformulation_policy_le`. -/
theorem prop1_neg_shortage_sharpness :
    let spec : NetworkSpec 1 1 :=
      ⟨![1], fun _ _ ↦ 1, 1, fun _ _ ↦ 1, fun _ ↦ 1.6, 0.05, fun _ _ ↦ -1⟩
    let ξ : Fin 1 → DemandMatrix 1 1 := fun _ _ _ ↦ 2
    let a : TransferSchedule 1 1 := 0
    let b : DemandMatrix 1 1 → TransferSchedule 1 1 := fun _ ↦ 0
    let x : DemandMatrix 1 1 → TransferSchedule 1 1 := fun _ ↦ 0
    let y : DemandMatrix 1 1 → DemandMatrix 1 1 := fun _ _ _ ↦ 10
    IsEpigraphPolicyFeasible spec ξ 0 a b x y ∧
      sroEpigraphObj spec ξ 0 a b x y < sroPolicyObj spec ξ 0 a b := by
  intro spec ξ a b x y
  refine ⟨⟨zeroPolicy_isPolicyFeasible spec (fun i ↦ by fin_cases i; norm_num [spec]) _,
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun n ζ hζ ↦ ?_⟩, ?_⟩
  · have hnonneg : IsNonnegDemand (ξ n) := fun _ _ ↦ by norm_num
    have hζ0 := (sroUncertaintySet_zero_eq_singleton hnonneg).subset hζ
    rw [Set.mem_singleton_iff] at hζ0
    subst hζ0
    refine ⟨fun t i ↦ ?_, fun t i j ↦ ?_, fun t i j ↦ ?_, fun t i ↦ ?_⟩ <;>
      fin_cases t <;> fin_cases i <;>
      simp [staffingImbalance_def, activeOut_def, activeIn_def, b, a, x, y, ξ, spec]; norm_num
  · rw [sroEpigraphObj_def, sroPolicyObj_def]
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hξ0 : IsNonnegDemand (ξ 0) := fun _ _ ↦ by norm_num
    rw [sroUncertaintySet_zero_eq_singleton hξ0, worstCaseSampleCost_def,
      sroUncertaintySet_zero_eq_singleton hξ0, Set.image_singleton, Set.image_singleton,
      csSup_singleton, csSup_singleton]
    simp [plannedCost_def, dailyPlannedCost_def, epigraphDeployCost_def,
      dailyEpigraphDeployCost_def, deployCost_def, dailyDeployCost_def, staffingImbalance_def,
      activeOut_def, activeIn_def, spec, a, b, x, y, ξ]
    norm_num

/-- **Proposition 1 sharpness (negative emergency+cancellation
coefficient)**: on a two-hospital `NetworkSpec 2 1` instance with nonnegative `shortageCost` and
`b = 0`, setting `emergencyMult 0 = -1` and `cancelFee = 0.05` yields
`emergencyUnitCost + cancelAdjUnitCost = -0.95 < 0`, so `x = 10` makes
`sroEpigraphObj < sroPolicyObj`. -/
theorem prop1_neg_emergency_sharpness :
    let spec : NetworkSpec 2 1 :=
      ⟨![5, 5], fun _ _ ↦ 1, 1, fun _ _ ↦ 0, fun _ ↦ -1, 0.05, fun _ _ ↦ 15⟩
    let ξ : Fin 1 → DemandMatrix 2 1 := fun _ _ _ ↦ 1
    let a : TransferSchedule 2 1 := 0
    let b : DemandMatrix 2 1 → TransferSchedule 2 1 := fun _ ↦ 0
    let x : DemandMatrix 2 1 → TransferSchedule 2 1 := fun _ _ _ _ ↦ 10
    let y : DemandMatrix 2 1 → DemandMatrix 2 1 := fun _ ↦ 0
    IsEpigraphPolicyFeasible spec ξ 0 a b x y ∧
      sroEpigraphObj spec ξ 0 a b x y < sroPolicyObj spec ξ 0 a b := by
  intro spec ξ a b x y
  refine ⟨⟨zeroPolicy_isPolicyFeasible spec (fun i ↦ by fin_cases i <;> norm_num [spec]) _,
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun n ζ hζ ↦ ?_⟩, ?_⟩
  · have hnonneg : IsNonnegDemand (ξ n) := fun _ _ ↦ by norm_num
    have hζ0 := (sroUncertaintySet_zero_eq_singleton hnonneg).subset hζ
    rw [Set.mem_singleton_iff] at hζ0
    subst hζ0
    refine ⟨fun t i ↦ ?_, fun t i j ↦ ?_, fun t i j ↦ ?_, fun t i ↦ ?_⟩ <;>
      fin_cases t <;> fin_cases i <;>
      simp [staffingImbalance_def, activeOut_def, activeIn_def, b, a, x, y, ξ, spec]
  · rw [sroEpigraphObj_def, sroPolicyObj_def]
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hξ0 : IsNonnegDemand (ξ 0) := fun _ _ ↦ by norm_num
    rw [sroUncertaintySet_zero_eq_singleton hξ0, worstCaseSampleCost_def,
      sroUncertaintySet_zero_eq_singleton hξ0, Set.image_singleton, Set.image_singleton,
      csSup_singleton, csSup_singleton]
    simp [plannedCost_def, dailyPlannedCost_def, epigraphDeployCost_def,
      dailyEpigraphDeployCost_def, deployCost_def, dailyDeployCost_def, staffingImbalance_def,
      activeOut_def, activeIn_def, emergencyUnitCost_def, cancelAdjUnitCost_def,
      plannedUnitCost_def, effectiveStay_def, spec, a, b, x, y, ξ, Fin.sum_univ_two]
    norm_num

/-- Concrete two-hospital, two-day non-vacuity witness verifying `IsPlannedFeasible`,
`IsDeployFeasible`, state transition accumulation (`secondmentState spec b 1 0 1 1 = 4`), and exact
staffing balance (`staffingImbalance spec b ξ 1 1 = 0`). -/
theorem twoHospital_state_witness :
    let spec : NetworkSpec 2 2 :=
      ⟨![10, 5], fun _ _ ↦ 2, 1, fun _ _ ↦ 1.2, fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let a : TransferSchedule 2 2 := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 3 else 0
    let b : TransferSchedule 2 2 := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 4 else 0
    let ξ : DemandMatrix 2 2 := fun _ i ↦ if i = 1 then 9 else 4
    IsPlannedFeasible spec a ∧ IsDeployFeasible spec b ∧
      secondmentState spec b 1 0 1 1 = 4 ∧
      staffingImbalance spec b ξ 1 1 = 0 := by
  intro spec a b ξ
  refine ⟨⟨fun t i j ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩,
    ⟨fun t i j ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩, ?_, ?_⟩
  · dsimp [a]; split_ifs <;> norm_num
  · dsimp [a]; fin_cases i <;> simp
  · simp only [activeOut_def, a]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff, spec] <;> norm_num
  · dsimp [b]; split_ifs <;> norm_num
  · dsimp [b]; fin_cases i <;> simp
  · simp only [activeOut_def, b]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff, spec] <;> norm_num
  · simp [secondmentState_def, b, effectiveStay_def, spec]
  · simp [staffingImbalance_def, activeOut_def, activeIn_def, b, ξ, mem_activeWindow_iff, spec,
      Fin.sum_univ_two]
    norm_num

/-- Positive nontrivial `IsLdrLpFeasible` witness on `NetworkSpec 2 2` with `ε = 1 > 0`, nonzero
planned schedule `a`, strictly positive adaptive LDR slope `b¹ 0 0 1 0 1 = 0.5` responding to
day-0 hospital-1 demand, and strictly positive deterministic LP objective `ldrLpObj`. -/
theorem ldr_lp_positive_slope_witness :
    let spec : NetworkSpec 2 2 :=
      ⟨![10, 5], fun i j ↦ if i = j then 1 else 2, 1, fun _ _ ↦ 1.2,
        fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let ξ : Fin 1 → DemandMatrix 2 2 := fun _ _ i ↦ if i = 1 then 8 else 4
    let a : TransferSchedule 2 2 := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 2 else 0
    let bP : LdrTensor 2 2 :=
      { const := fun _ _ _ ↦ 0
        slope := fun t k l i j ↦
          if t = 0 ∧ k = 0 ∧ l = 1 ∧ i = 0 ∧ j = 1 then (0.5 : ℝ) else 0 }
    let xP : LdrTensor 2 2 :=
      { const := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then (2.5 : ℝ) else 0
        slope := fun _ _ _ _ _ ↦ 0 }
    let yP : LdrScalar 2 2 :=
      { const := fun _ i ↦ if i = 1 then (4 : ℝ) else 0
        slope := fun _ _ _ _ ↦ 0 }
    let duals : SroLdrDualVars 2 2 :=
      { nuEpi := fun k l ↦ if k = 0 ∧ l = 1 then (0.475 : ℝ) * (1 * 2 + 1.2) else 0
        psiEpi := fun _ _ ↦ 0
        nuCap := fun k l _ i ↦ if k = 0 ∧ l = 1 ∧ i = 0 then 0.5 else 0
        psiCap := fun _ _ _ _ ↦ 0
        nuSho := fun k l t i ↦
          (if k = t ∧ l = i then (1 : ℝ) else 0) +
          (if k = 0 ∧ l = 1 ∧ i = 0 then 0.5 else 0)
        psiSho := fun k l _ i ↦ if k = 0 ∧ l = 1 ∧ i = 1 then 0.5 else 0
        nuEme := fun k l t i j ↦
          if k = 0 ∧ l = 1 ∧ t = 0 ∧ i = 0 ∧ j = 1 then 0.5 else 0
        psiEme := fun _ _ _ _ _ ↦ 0
        nuNnb := fun _ _ _ _ _ ↦ 0
        psiNnb := fun k l t i j ↦
          if k = 0 ∧ l = 1 ∧ t = 0 ∧ i = 0 ∧ j = 1 then 0.5 else 0
        nuNnx := fun _ _ _ _ _ ↦ 0
        psiNnx := fun _ _ _ _ _ ↦ 0
        nuNny := fun _ _ _ _ ↦ 0
        psiNny := fun _ _ _ _ ↦ 0 }
    IsLdrLpFeasible spec ξ 1 a bP xP yP duals ∧
      0 < ldrLpObj spec ξ 1 a bP xP yP duals := by
  intro spec ξ a bP xP yP duals
  rw [isLdrLpFeasible_def, isPlannedFeasible_def, isLdrDiagZero_def]
  refine ⟨⟨fun k l ↦ ?_, fun k l t i ↦ ?_, fun k l t i ↦ ?_, fun k l t i j ↦ ?_,
    fun k l t i j ↦ ?_, fun k l t i j ↦ ?_, fun k l t i ↦ ?_,
    ⟨fun t i j ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩,
    ⟨fun t i ↦ ?_, fun t k l i ↦ ?_⟩,
    fun k l ↦ ?_, fun n t i ↦ ?_, fun k l t i ↦ ?_,
    fun n t i ↦ ?_, fun k l t i ↦ ?_,
    fun n t i j ↦ ?_, fun k l t i j ↦ ?_,
    fun n t i j ↦ ?_, fun k l t i j ↦ ?_,
    fun n t i j ↦ ?_, fun k l t i j ↦ ?_,
    fun n t i ↦ ?_, fun k l t i ↦ ?_⟩, ?_⟩
  · dsimp [duals]; split_ifs <;> norm_num
  · dsimp [duals]; split_ifs <;> norm_num
  · dsimp [duals]; constructor <;> split_ifs <;> norm_num
  · dsimp [duals]; split_ifs <;> norm_num
  · dsimp [duals]; split_ifs <;> norm_num
  · dsimp [duals]; norm_num
  · dsimp [duals]; norm_num
  · dsimp [a]; split_ifs <;> norm_num
  · dsimp [a]; fin_cases i <;> simp
  · simp only [activeOut_def, a]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff, spec] <;> norm_num
  · rfl
  · dsimp [bP]; fin_cases i <;> simp
  · simp only [ldrEpigraphSlope_def, cancelAdjUnitCost_def, plannedUnitCost_def, effectiveStay_def,
      emergencyUnitCost_def, duals, bP, xP, yP, spec]
    fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_two]; norm_num
  · simp only [boxUpper_def, boxLower_def, duals, bP, ξ, spec]
    fin_cases n; fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two] <;> norm_num
  · simp only [duals, bP, spec]
    fin_cases k <;> fin_cases l <;> fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff]
  · simp only [boxUpper_def, boxLower_def, duals, bP, yP, ξ, spec]
    fin_cases n; fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two] <;> norm_num
  · simp only [duals, bP, yP, spec]
    fin_cases k <;> fin_cases l <;> fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff]
  · simp only [boxUpper_def, boxLower_def, duals, bP, xP, a, ξ]
    fin_cases n; fin_cases t <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two]; norm_num
  · dsimp [duals, bP, xP]
    fin_cases k <;> fin_cases l <;> fin_cases t <;> fin_cases i <;> fin_cases j <;> simp
  · simp only [boxUpper_def, boxLower_def, duals, bP, ξ]
    fin_cases n; fin_cases t <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two]; norm_num
  · dsimp [duals, bP]
    fin_cases k <;> fin_cases l <;> fin_cases t <;> fin_cases i <;> fin_cases j <;> simp
  · simp only [boxUpper_def, boxLower_def, duals, xP, ξ]
    fin_cases t <;> fin_cases i <;> fin_cases j <;> simp; norm_num
  · dsimp [duals, xP]; simp
  · simp only [boxUpper_def, boxLower_def, duals, yP, ξ]
    fin_cases t <;> fin_cases i <;> simp
  · dsimp [duals, yP]; simp
  · simp [ldrLpObj_def, plannedCost_def, dailyPlannedCost_def, ldrEpigraphConst_def,
      plannedUnitCost_def, emergencyUnitCost_def, cancelAdjUnitCost_def, effectiveStay_def,
      boxUpper_def, boxLower_def, duals, a, bP, xP, yP, ξ, spec, Fin.sum_univ_two]
    norm_num

/-- Concrete 2-hospital, 2-day joint non-vacuity witness demonstrating a nontrivial positive-radius
(`ε = 1`) SRO solution satisfying `IsPlannedFeasible`, `IsRollingStepFeasible`, active capacity
bounds, and `IsPointEpigraphFeasible` at the worst-case upper corner `boxUpper (ξ 0) 1`. -/
theorem sro_twoHospital_witness :
    let spec : NetworkSpec 2 2 :=
      ⟨![10, 5], fun i j ↦ if i = j then 1 else 2, 1, fun _ _ ↦ 1.2,
        fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let ξ : Fin 1 → DemandMatrix 2 2 := fun _ _ i ↦ if i = 1 then 8 else 4
    let a : TransferSchedule 2 2 := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 2 else 0
    let bP : LdrTensor 2 2 := ⟨fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 2 else 0,
      fun _ _ _ _ _ ↦ 0⟩
    let xP : LdrTensor 2 2 := ⟨fun _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩
    let yP : LdrScalar 2 2 := ⟨fun _ i ↦ if i = 1 then 2 else 0, fun _ _ _ _ ↦ 0⟩
    IsPlannedFeasible spec a ∧
      (∀ t : Fin 2, IsRollingStepFeasible spec (evalLdrTensor bP (ξ 0)) t
        (evalLdrTensor bP (ξ 0) t)) ∧
      (∀ t i, activeOut spec (evalLdrTensor bP (ξ 0)) t i ≤ spec.capacity i) ∧
      IsPointEpigraphFeasible spec a (evalLdrTensor bP (ξ 0)) (evalLdrTensor xP (ξ 0))
        (evalLdrScalar yP (ξ 0)) (boxUpper (ξ 0) 1) := by
  intro spec ξ a bP xP yP
  have hmax : maxMinStay spec = 2 := by
    rw [maxMinStay_def]
    decide
  refine ⟨⟨fun t i j ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_⟩, fun t ↦ ?_, fun t i ↦ ?_,
    ⟨fun t i ↦ ?_, fun t i j ↦ ?_, fun t i j ↦ ?_, fun t i ↦ ?_⟩⟩
  · dsimp [a]; split_ifs <;> norm_num
  · dsimp [a]; fin_cases i <;> simp
  · simp only [activeOut_def, a]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff, spec] <;> norm_num
  · rw [isRollingStepFeasible_def]
    refine ⟨fun i' j' ↦ ?_, fun i' ↦ ?_, fun i' ↦ ?_⟩
    · simp only [evalLdrTensor_def, bP]; split_ifs <;> norm_num
    · simp only [evalLdrTensor_def, bP]; fin_cases i' <;> simp
    · simp only [evalLdrTensor_def, secondmentState_def, effectiveStay_def, hmax, bP, spec]
      fin_cases t <;> fin_cases i' <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp only [activeOut_def, evalLdrTensor_def, bP]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff, spec] <;> norm_num
  · simp only [staffingImbalance_def, activeOut_def, activeIn_def, evalLdrTensor_def,
      evalLdrScalar_def, boxUpper_def, bP, yP, ξ]
    fin_cases t <;> fin_cases i <;>
      simp [Fin.sum_univ_two, mem_activeWindow_iff, spec] <;> norm_num
  · simp only [evalLdrTensor_def, bP, xP, a]; split_ifs <;> norm_num
  · simp only [evalLdrTensor_def, xP]; norm_num
  · simp only [evalLdrScalar_def, yP]; split_ifs <;> norm_num

/-- Joint intended-domain non-vacuity witness for the Section 3.3–3.4 DP-to-SO equivalence
(`plannedCost_add_dpRec_zero_eq_sInf_stochasticObj`) and Section 4.4 rolling-horizon execution
(`rollingSubhorizon_global_deployFeasible`): verifies a nontrivial 2-hospital, 2-day, 2-scenario
network with `1 ≤ spec.minStay`, normalized scenario weights summing to `1`, rolling lookahead
lengths `[2, 1]`, and a day-0 re-optimized subhorizon schedule `bSub 0` whose discarded day-1
action (`bSub 0 1 0 1 = 20`) is capacity-infeasible while the executed rolling schedule `bImpl`
is globally deploy-feasible (`IsDeployFeasible spec bImpl`). -/
theorem dp_and_rollingSubhorizon_witness :
    let spec : NetworkSpec 2 2 :=
      ⟨![10, 5], fun _ _ ↦ 2, 1, fun _ _ ↦ 1.2, fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let w : Fin 2 → ℝ := ![0.5, 0.5]
    let ξ : Fin 2 → DemandMatrix 2 2 := fun ω _ i ↦
      if ω = 0 then (if i = 1 then 8 else 4) else (if i = 1 then 10 else 4)
    let a : TransferSchedule 2 2 := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 2 else 0
    let bSub : Fin 2 → TransferSchedule 2 2 := fun t s i j ↦
      if s = 0 ∧ i = 0 ∧ j = 1 then 3
      else if t = 0 ∧ s = 1 ∧ i = 0 ∧ j = 1 then 20
      else if t = 1 ∧ s = 1 ∧ i = 0 ∧ j = 1 then 1
      else 0
    let bImpl : TransferSchedule 2 2 := fun t ↦ bSub t t
    (∀ i, 0 ≤ spec.capacity i) ∧
      (∀ i j, 1 ≤ spec.minStay i j) ∧
      (∀ ω, 0 ≤ w ω) ∧
      (∑ ω : Fin 2, w ω = 1) ∧
      (∀ t i j, 0 ≤ bSub t t i j) ∧
      rollingHorizonLen spec 0 = 2 ∧
      rollingHorizonLen spec 1 = 1 ∧
      ¬ IsDeployFeasible spec (bSub 0) ∧
      IsDeployFeasible spec bImpl ∧
      sInf {v : ℝ | ∃ π : DemandMatrix 2 2 → TransferSchedule 2 2,
        IsPolicyFeasible spec (Set.range ξ) π ∧ v = stochasticObj spec w ξ a π} =
        plannedCost spec a + dpRec spec a w ξ 0 0 0 := by
  intro spec w ξ a bSub bImpl
  have hK : ∀ i, 0 ≤ spec.capacity i := fun i ↦ by fin_cases i <;> norm_num [spec]
  have hω : ∀ i j, 1 ≤ spec.minStay i j := fun _ _ ↦ by norm_num [spec]
  have hw : ∀ ω, 0 ≤ w ω := fun ω ↦ by fin_cases ω <;> norm_num [w]
  have hwsum : ∑ ω : Fin 2, w ω = 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hmax : maxMinStay spec = 2 := by
    rw [maxMinStay_def]
    decide
  refine ⟨hK, hω, hw, hwsum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i j; dsimp [bSub]; split_ifs <;> norm_num
  · simp [rollingHorizonLen_def, hmax]
  · simp [rollingHorizonLen_def, hmax]
  · intro h0
    have hcap := h0.2.2 1 0
    simp only [activeOut_def, activeWindow_def, Finset.sum_filter, bSub, spec] at hcap
    simp [Fin.sum_univ_two] at hcap
    norm_num at hcap
  · refine rollingSubhorizon_global_deployFeasible spec hω bSub bImpl (fun _ ↦ rfl)
      (fun t s hst ↦ ?_) (fun t i j ↦ ?_) (fun t i ↦ ?_) (fun t i ↦ ?_)
    · ext i j
      fin_cases t <;> fin_cases s <;> simp [bImpl, bSub] at hst ⊢
    · dsimp [bSub]; split_ifs <;> norm_num
    · dsimp [bSub]; fin_cases t <;> fin_cases i <;> simp
    · simp only [activeOut_def, activeWindow_def, Finset.sum_filter, bSub, spec]
      fin_cases t <;> fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · exact plannedCost_add_dpRec_zero_eq_sInf_stochasticObj spec hω hK a w hw hwsum ξ

/-- Joint non-vacuity witness on a **continuous probability space with null singletons**
`P = Measure.volume.restrict (Set.Icc (0 : ℝ) 1)` (`NullSingletonClass P`,
`IsProbabilityMeasure P`) with a measurable time-correlated demand process
`ξ : ℝ → DemandMatrix 2 2`, inhabiting all hypotheses of the general probability-space
DP-to-stochastic equivalences `plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure`
and `sInf_dpMeasure_outer_eq_sInf_stochasticObjMeasure`. -/
theorem continuous_measure_dp_witness :
    let spec : NetworkSpec 2 2 :=
      ⟨![10, 5], fun _ _ ↦ 2, 1, fun _ _ ↦ 1.2, fun _ ↦ 1.6, 0.05, fun _ _ ↦ 15⟩
    let P : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let ξ : ℝ → DemandMatrix 2 2 := fun ω t i ↦
      if t = 0 then 4 + min (max ω 0) 1
      else (if i = 1 then 8 + 2 * min (max ω 0) 1 else 4)
    let a : TransferSchedule 2 2 := fun t i j ↦ if t = 0 ∧ i = 0 ∧ j = 1 then 2 else 0
    ∃ (_ : MeasureTheory.NullSingletonClass P) (hProb : MeasureTheory.IsProbabilityMeasure P),
      (∀ i, 0 ≤ spec.capacity i) ∧
      (∀ i j, 1 ≤ spec.minStay i j) ∧
      Measurable ξ ∧
      (∀ (t : Fin 2) (i : Fin 2), MeasureTheory.Integrable (fun ω ↦ ξ ω t i) P) ∧
      sInf {v : ℝ | ∃ π : DemandMatrix 2 2 → TransferSchedule 2 2,
        IsPolicyFeasible spec (Set.range ξ) π ∧ Measurable π ∧
        v = stochasticObjMeasure P spec ξ a π} =
        plannedCost spec a + @dpRecMeasure 2 2 ℝ _ P hProb spec a ξ 0 0 0 ∧
      sInf {v : ℝ | ∃ b₀ : TransferSchedule 2 2,
        IsPlannedFeasible spec b₀ ∧
        v = plannedCost spec b₀ + @dpRecMeasure 2 2 ℝ _ P hProb spec b₀ ξ 0 0 0} =
      sInf {v : ℝ | ∃ (b₀ : TransferSchedule 2 2) (π : DemandMatrix 2 2 → TransferSchedule 2 2),
        IsPlannedFeasible spec b₀ ∧ IsPolicyFeasible spec (Set.range ξ) π ∧ Measurable π ∧
        v = stochasticObjMeasure P spec ξ b₀ π} := by
  intro spec P ξ a
  have hNo : MeasureTheory.NullSingletonClass P := inferInstance
  have hProb : MeasureTheory.IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp
  have hK : ∀ i, 0 ≤ spec.capacity i := fun i ↦ by fin_cases i <;> norm_num [spec]
  have hω : ∀ i j, 1 ≤ spec.minStay i j := fun _ _ ↦ by norm_num [spec]
  have hunitMeas : Measurable (fun ω : ℝ ↦ min (max ω 0) 1) :=
    (measurable_id.max measurable_const).min measurable_const
  have hξm : Measurable ξ := by
    rw [measurable_pi_iff]
    intro t
    rw [measurable_pi_iff]
    intro i
    fin_cases t <;> fin_cases i
    · exact measurable_const.add hunitMeas
    · exact measurable_const.add hunitMeas
    · exact measurable_const
    · exact measurable_const.add (measurable_const.mul hunitMeas)
  have hξInt : ∀ (t : Fin 2) (i : Fin 2), MeasureTheory.Integrable (fun ω ↦ ξ ω t i) P := by
    intro t i
    have hcoord_meas : Measurable (fun ω ↦ ξ ω t i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply t).comp hξm)
    refine ⟨hcoord_meas.aestronglyMeasurable, ?_⟩
    have hbd : ∀ ω, ‖ξ ω t i‖ₑ ≤ ENNReal.ofReal 10 := by
      intro ω
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : 0 ≤ min (max ω 0) 1 := le_min (le_max_right _ _) zero_le_one
      have h1 : min (max ω 0) 1 ≤ 1 := min_le_right _ _
      dsimp [ξ]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hint_le : ∫⁻ ω, ‖ξ ω t i‖ₑ ∂P ≤ ∫⁻ _, ENNReal.ofReal 10 ∂P :=
      MeasureTheory.lintegral_mono hbd
    refine hint_le.trans_lt ?_
    rw [MeasureTheory.lintegral_const, hProb.measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  refine ⟨hNo, hProb, hK, hω, hξm, hξInt, ?_, ?_⟩
  · exact @plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure
      2 2 ℝ _ P hProb spec hω hK a ξ hξm hξInt
  · exact @sInf_dpMeasure_outer_eq_sInf_stochasticObjMeasure
      2 2 ℝ _ P hProb spec hω hK ξ hξm hξInt

end SharpnessAndWitnesses

end Papers.arxiv_2509_07387
