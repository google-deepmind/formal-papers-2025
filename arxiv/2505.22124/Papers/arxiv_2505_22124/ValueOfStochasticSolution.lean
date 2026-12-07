module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Zhang, Paul Mingzheng Tang, Hoong Chuin
   Lau, "A Nurse Staffing and Scheduling Problem with Bounded Flexibility and Demand
   Uncertainty", arXiv:2505.22124, https://arxiv.org/abs/2505.22124v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22124.StructuralProperty
public import PaperLib.Optimization.StochasticProgramming.BlockSeparableReformulation
public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Value of Stochastic Solution (VSS) and Non-Degenerate Witness (Section 5.6)

Proves `exists_nondegenerate_model4_model5_vss`, a concrete 2-nurse, 14-day, 2-stage (`H = 2`),
2-realization (`pBar = 2/3, 1/3`) hospital witness satisfying Theorem 1, Remark 1,
`IsEVPOptimal`, `0 ≤ vss`, and strict dominance `model5OptVal < twoStageTPVal < eevVal`
(`0 < tpGap` and `0 < vss`), complementing `Papers/arxiv_2505_22124/StructuralProperty.lean`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_22124

open Optimization Finset
open scoped BigOperators

/-! ### 6. Non-Degenerate Witness (`PP < TP < EEV`, `0 < VSS`) -/

private abbrev vssDayEmb (h : Fin 2) : Fin 7 ↪ Fin 14 :=
  ⟨fun k => ⟨7 * h.1 + k.1, by omega⟩, fun _ _ hab => Fin.ext (by simp at hab; omega)⟩
private abbrev vssStageDays (h : Fin 2) : Finset (Fin 14) := univ.map (vssDayEmb h)
private abbrev vssPolicyOf (i : Fin 2) : WorkPolicy := if i = 0 then .p1 else .p2
private abbrev vssPolicyMaxSlots : WorkPolicy → ℕ | .p1 => 1 | .p2 => 2 | .p3 => 3
private abbrev vssPrefShifts (_ : Fin 2) : Finset TimeSlot := {.am, .pm}
private abbrev vssPrefShiftsInSlot (i : Fin 2) (j : TimeSlot) : Finset TimeSlot :=
  (vssPrefShifts i).filter (fun s => s = j)
private abbrev vssSatDays : Finset (Fin 14) := {⟨5, by omega⟩, ⟨12, by omega⟩}
private abbrev vssSunDays : Finset (Fin 14) := {⟨6, by omega⟩, ⟨13, by omega⟩}
private abbrev vssShiftHoursNat : TimeSlot → ℕ | .am => 8 | .pm => 8 | .night => 10

private noncomputable abbrev vssInst :
    StochasticInstance (Fin 2) TimeSlot (Fin 2) 14 2 (fun _ => Fin 2) :=
  { inst0 :=
      { policyOf := vssPolicyOf, slotOf := fun s => s, prefShifts := vssPrefShifts,
        weekDays := vssStageDays, satDays := vssSatDays, sunDays := vssSunDays,
        maxNurses := 2, minHours := fun _ => 0, maxHours := fun _ => 112,
        minRestPerWeek := fun _ => 0, shiftHours := fun s => (vssShiftHoursNat s : ℝ),
        request := fun _ _ _ => 0, policyMaxSlots := vssPolicyMaxSlots,
        maxConsecWork := fun _ => 7, maxViolations := fun _ => 0, maxWeekendWork := fun _ => 2,
        demand := fun j d => if j = .am ∧ d.1 = 0 then 1 else 0,
        costCoverage := 100, costRequest := 0, costStaffing := 30, costViolation := fun _ => 0 },
    pBar := fun _ ξ => if ξ = 0 then (2 : ℝ) / 3 else 1 / 3,
    stageDays := vssStageDays, costUnder := 10, costOver := 10, costAdjust := 1,
    stageMinHours := fun _ _ => 0, stageMaxHours := fun _ _ => 56,
    stageMinRest := fun _ _ => 0, stageMaxConsecWork := fun _ _ => 7,
    stageMaxViolations := fun _ _ => 0, stageMaxWeekendWork := fun _ _ => 2,
    stageDemand := fun h ω j d =>
      if h.1 = 0 ∧ j = .am ∧ d.1 = 0 then (if scenarioLast ω = 0 then 0 else 3) else 0,
    stageCostViolation := fun _ _ => 0 }

private abbrev vssDec1 : Model1Decision (Fin 2) TimeSlot 14 :=
  { beta := fun i => if i = 0 then 1 else 0,
    x := fun i d s => if i = 0 ∧ d.1 = 0 ∧ s = .am then 1 else 0,
    y := fun _ j => if j = .am then 1 else 0,
    qUnder := fun _ _ => 0, qOver := fun _ _ => 0, v := fun _ _ => 0,
    p1 := fun _ => 0, p2 := fun _ _ => 0, p3 := fun _ _ => 0, p4 := fun _ _ => 0 }

private abbrev vssEvpNode (h : Fin 2) : StageNodeDecision (Fin 2) TimeSlot 14 :=
  { n := 1, nUnder := 0, nOver := 0,
    beta := fun i => if h.1 = 0 ∧ i = 0 then 1 else 0,
    x := fun i d s => if h.1 = 0 ∧ i = 0 ∧ d.1 = 0 ∧ s = .am then 1 else 0,
    qUnder := fun _ _ => 0, qOver := fun _ _ => 0, v := fun _ _ => 0,
    p1 := fun _ => 0, p2 := fun _ _ => 0, p3 := fun _ _ => 0, p4 := fun _ _ => 0 }

private noncomputable abbrev vssEvpPol : Model4Policy (Fin 2) TimeSlot 14 2 (fun _ => Unit) :=
  model3ToModel4 ⟨model1ToModel2 vssDec1, fun h _ => vssEvpNode h⟩

private abbrev vssAdapCase (h ξ₀ : Fin 2) : StageNodeDecision (Fin 2) TimeSlot 14 :=
  if h.1 = 0 ∧ ξ₀ = 1 then
    { n := 2, nUnder := 1, nOver := 0, beta := fun _ => 1,
      x := fun _ d s => if d.1 = 0 ∧ s = .am then 1 else 0,
      qUnder := fun j d => if j = .am ∧ d.1 = 0 then 1 else 0,
      qOver := fun _ _ => 0, v := fun _ _ => 0,
      p1 := fun _ => 0, p2 := fun _ _ => 0, p3 := fun _ _ => 0, p4 := fun _ _ => 0 }
  else
    { n := if h.1 = 0 then 1 else (if ξ₀ = 0 then 1 else 2), nUnder := 0, nOver := 0,
      beta := fun _ => 0, x := fun _ _ _ => 0, qUnder := fun _ _ => 0, qOver := fun _ _ => 0,
      v := fun _ _ => 0, p1 := fun _ => 0, p2 := fun _ _ => 0, p3 := fun _ _ => 0,
      p4 := fun _ _ => 0 }

private noncomputable abbrev vssAdapPol : Model4Policy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2) :=
  model3ToModel4 ⟨model1ToModel2 vssDec1, fun h ω => vssAdapCase h (ω ⟨0, Nat.zero_lt_succ h.1⟩)⟩

private noncomputable abbrev vssEvpAgg :
    Model4AggPolicy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2) :=
  evpToAggPolicy (fun _ => Fin 2) vssEvpPol

private theorem vss_hp : ∀ h : Fin 2, IsProbWeights (vssInst.pBar h) := fun _ =>
  ⟨fun ξ => by fin_cases ξ <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

private theorem vss_intDem : ∀ (h : Fin 2) (ω : ScenarioNode (fun _ : Fin 2 => Fin 2) (h.1 + 1) h.2)
    (j : TimeSlot) (d : Fin 14), ∃ k : ℤ, vssInst.stageDemand h ω j d = (k : ℝ) := by
  intro h ω j d; dsimp only [vssInst]
  split_ifs <;> [exact ⟨0, by simp⟩; exact ⟨3, by simp⟩; exact ⟨0, by simp⟩]

private theorem vss_sum_stage0 {Ξ₀ : Type*} [Fintype Ξ₀] (hk : 1 ≤ 2)
    (f : ScenarioNode (fun _ : Fin 2 => Ξ₀) 1 hk → ℝ) :
    (∑ ω : ScenarioNode (fun _ : Fin 2 => Ξ₀) 1 hk, f ω) =
      ∑ ξ : Ξ₀, f (scenarioAppend (k := 0) (hk := hk) (scenarioRoot _) ξ) :=
  (@Optimization.sum_scenarioNode_succ 2 (fun _ => Ξ₀) _ ℝ _ 0 hk f).trans
    (Fintype.sum_eq_single (scenarioRoot _) (fun ω hne => absurd (scenarioRoot_eq_of_zero ω) hne))

private theorem vss_expectedDemand (h : Fin 2) (j : TimeSlot) (d : Fin 14) :
    expectedDemand vssInst h j d = if h.1 = 0 ∧ j = .am ∧ d.1 = 0 then 1 else 0 := by
  rw [expectedDemand_def]; rcases h with ⟨_ | k, hk⟩
  · change (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) 1 hk, _) = _
    rw [vss_sum_stage0 hk, Fin.sum_univ_two]
    have hL0 : scenarioLast (scenarioAppend (k := 0) (hk := hk)
        (scenarioRoot (fun _ : Fin 2 => Fin 2)) 0) = 0 := Optimization.scenarioAppend_last _ _
    have hL1 : scenarioLast (scenarioAppend (k := 0) (hk := hk)
        (scenarioRoot (fun _ : Fin 2 => Fin 2)) 1) = 1 := Optimization.scenarioAppend_last _ _
    simp only [StochasticInstance.scenarioProb_def, Optimization.scenarioProb_append,
      Optimization.scenarioProb_zero, one_mul, hL0, hL1, true_and, vssInst]
    by_cases hjd : j = .am ∧ d.1 = 0
    · simp only [hjd, ↓reduceIte]; norm_num
    · simp only [hjd, ↓reduceIte, mul_zero, add_zero]
  · obtain rfl : k = 0 := by omega
    simp [vssInst]

private theorem vss_natCast_demand_eq {I S : Type*} [Fintype I] (p : I → Finset S)
    (x : I → S → ℕ) (qU qO d : ℕ) (h : (∑ i : I, ∑ s ∈ p i, x i s) + qU = d + qO) :
    (∑ i : I, ∑ s ∈ p i, (x i s : ℝ)) + (qU : ℝ) - (qO : ℝ) = (d : ℝ) := by
  have hr : ((∑ i : I, ∑ s ∈ p i, x i s + qU : ℕ) : ℝ) = ((d + qO : ℕ) : ℝ) := congrArg Nat.cast h
  simp only [Nat.cast_add, Nat.cast_sum] at hr; linarith

private theorem vssDec1_feasible : Model1Feasible vssInst.inst0 vssDec1 := by
  have hHours : (∀ i : Fin 2, 0 * vssDec1.beta i ≤ ∑ s ∈ vssPrefShifts i,
      ∑ d : Fin 14, vssShiftHoursNat s * vssDec1.x i d s) ∧
      (∀ i : Fin 2, ∑ s ∈ vssPrefShifts i, ∑ d : Fin 14,
        vssShiftHoursNat s * vssDec1.x i d s ≤ 112 * vssDec1.beta i) := by decide
  have hDem : ∀ (d : Fin 14) (j : TimeSlot),
      (∑ i : Fin 2, ∑ s ∈ vssPrefShiftsInSlot i j, vssDec1.x i d s) +
      vssDec1.qUnder j d = (if j = .am ∧ d.1 = 0 then 1 else 0) + vssDec1.qOver j d := by
    decide
  refine
    { max_nurses := by decide, single_assignment := by decide, work_hours := fun i => ⟨?_, ?_⟩,
      work_policy_count := by decide, work_policy_slot := by decide,
      no_night_off_am := by decide, no_night_day := by decide,
      min_rest_per_week := by decide, max_consec_work := by decide,
      demand_coverage := fun d j => by
        have hNat := vss_natCast_demand_eq _ _ _ _ _ (hDem d j)
        dsimp only [vssInst]
        simp only [DeterministicInstance.prefShiftsInSlot_def]
        split_ifs at hNat ⊢ <;> simpa using hNat,
      weekend_work := by decide, undesired_off_am := by decide,
      undesired_weekend_nights := by decide, undesired_off_work_off := by decide,
      violation_count := by decide, beta_bin := by decide, x_bin := by decide,
      y_bin := by decide, v_bin := by decide, p2_bin := by decide, p3_bin := by decide,
      p4_bin := by decide }
  · simpa [vssInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.1 i)
  · simpa [vssInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.2 i)

private theorem vssEvpPol_feasible : Model4Feasible (evpInstance vssInst) vssEvpPol := by
  refine model3ToModel4_feasible ⟨model1ToModel2_feasible vssDec1_feasible, ?_, fun h ω => ?_⟩
  · refine { flow_conservation := ?_, over_staffing_le := ?_ } <;>
      · intro h ω; rcases h with ⟨_ | k, hk⟩
        · rw [prevStaffing_zero]; simp [vssDec1]
        · obtain rfl : k = 0 := by omega
          rw [prevStaffing_succ]; simp
  · have hHours : (∀ (h' : Fin 2) (i : Fin 2), 0 * (vssEvpNode h').beta i ≤
        ∑ s ∈ vssPrefShifts i, ∑ d ∈ vssStageDays h',
          vssShiftHoursNat s * (vssEvpNode h').x i d s) ∧
        (∀ (h' : Fin 2) (i : Fin 2), ∑ s ∈ vssPrefShifts i, ∑ d ∈ vssStageDays h',
          vssShiftHoursNat s * (vssEvpNode h').x i d s ≤ 56 * (vssEvpNode h').beta i) := by decide
    have hDem : ∀ (h' : Fin 2) (d : Fin 14) (j : TimeSlot), d ∈ vssStageDays h' →
        (∑ i : Fin 2, ∑ s ∈ vssPrefShiftsInSlot i j, (vssEvpNode h').x i d s) +
        (vssEvpNode h').qUnder j d =
        (if h'.1 = 0 ∧ j = .am ∧ d.1 = 0 then 1 else 0) + (vssEvpNode h').qOver j d := by
      decide
    refine
      { max_nurses_stage := by decide +revert, single_assignment := by decide +revert,
        work_hours := fun i => ⟨?_, ?_⟩, work_policy_slot := by decide +revert,
        no_night_off_am := by decide +revert, no_night_day := by decide +revert,
        min_rest_per_week := by decide +revert, max_consec_work := by decide +revert,
        demand_coverage := fun d j hmem => by
          change (∑ i : Fin 2, ∑ s ∈ vssPrefShiftsInSlot i j, ((vssEvpNode h).x i d s : ℝ)) +
            ((vssEvpNode h).qUnder j d : ℝ) - ((vssEvpNode h).qOver j d : ℝ) =
            expectedDemand vssInst h j d
          rw [vss_expectedDemand]
          have hNat := vss_natCast_demand_eq _ _ _ _ _ (hDem h d j hmem)
          split_ifs at hNat ⊢ <;> simpa using hNat,
        weekend_work := by decide +revert, undesired_off_am := by decide +revert,
        undesired_weekend_nights := by decide +revert, undesired_off_work_off := by decide +revert,
        violation_count := by decide +revert, beta_bin := by decide +revert,
        x_bin := by decide +revert, v_bin := by decide +revert, p2_bin := by decide +revert,
        p3_bin := by decide +revert, p4_bin := by decide +revert }
    · simpa [vssInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.1 h i)
    · simpa [vssInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.2 h i)

private theorem vssEvpPol_obj : model4Obj (evpInstance vssInst) vssEvpPol = 30 := by
  rw [model3ToModel4_obj, model3Obj_def, Fin.sum_univ_two]
  have hS0 : (∑ ω : ScenarioNode (fun _ : Fin 2 => Unit) ((0 : Fin 2).1 + 1) (0 : Fin 2).2,
      (evpInstance vssInst).scenarioProb ω * model3StageCost (evpInstance vssInst)
        (model1ToModel2 vssDec1) 0 (vssEvpNode 0)) = 0 :=
    sum_eq_zero fun _ _ => mul_eq_zero_of_right _
      (by simp [model3StageCost_def, vssInst, vssEvpNode, vssDec1])
  have hS1 : (∑ ω : ScenarioNode (fun _ : Fin 2 => Unit) ((1 : Fin 2).1 + 1) (1 : Fin 2).2,
      (evpInstance vssInst).scenarioProb ω * model3StageCost (evpInstance vssInst)
        (model1ToModel2 vssDec1) 1 (vssEvpNode 1)) = 0 := by
    refine sum_eq_zero fun _ _ => mul_eq_zero_of_right _ ?_
    have h0Mem : (0 : Fin 14) ∉ vssStageDays 1 := by decide
    simp only [model3StageCost_def, evpInstance_inst0, evpInstance_stageDays,
      evpInstance_costUnder, evpInstance_costOver, evpInstance_costAdjust,
      evpInstance_stageCostViolation, vssInst, vssEvpNode, vssDec1,
      Nat.cast_zero, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun d hd => sum_eq_zero fun s _ => by
      have hd0 : d ≠ 0 := fun h0 => h0Mem (h0 ▸ hd)
      simp [hd0]
  change model2Obj (evpInstance vssInst).inst0 (model1ToModel2 vssDec1) +
    ((∑ ω : ScenarioNode (fun _ : Fin 2 => Unit) ((0 : Fin 2).1 + 1) (0 : Fin 2).2, _) +
     (∑ ω : ScenarioNode (fun _ : Fin 2 => Unit) ((1 : Fin 2).1 + 1) (1 : Fin 2).2, _)) = 30
  rw [hS0, hS1, add_zero, add_zero]; simp [model2Obj_def, vssInst, vssDec1]

private theorem vss_model2Obj_ge_of_beta {dec0 : Model2Decision (Fin 2) TimeSlot 14}
    (hFeas : Model2Feasible vssInst.inst0 dec0) :
    (∑ i : Fin 2, dec0.beta i = 0 → 100 ≤ model2Obj vssInst.inst0 dec0) ∧
    (∀ b : ℕ, b ≤ ∑ i : Fin 2, dec0.beta i → 30 * (b : ℝ) ≤ model2Obj vssInst.inst0 dec0) := by
  have hRest : model2Obj vssInst.inst0 dec0 = 30 * ∑ i : Fin 2, (dec0.beta i : ℝ) +
      100 * ∑ j : TimeSlot, ∑ d : Fin 14, ((dec0.qUnder j d : ℝ) + (dec0.qOver j d : ℝ)) := by
    simp [model2Obj_def]
  have hCovNonneg : 0 ≤ 100 * ∑ j : TimeSlot, ∑ d : Fin 14,
      ((dec0.qUnder j d : ℝ) + (dec0.qOver j d : ℝ)) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  constructor
  · intro hb0
    have hb0' : dec0.beta 0 = 0 ∧ dec0.beta 1 = 0 := by rw [Fin.sum_univ_two] at hb0; omega
    have hx0 : ∀ i : Fin 2, ∑ s ∈ vssInst.inst0.prefShiftsInSlot i .am, dec0.x i 0 s = 0 :=
      fun i => sum_eq_zero fun s hs => hFeas.1.x_eq_zero_of_beta_eq_zero
        (by fin_cases i <;> [exact hb0'.1; exact hb0'.2]) 0
        (DeterministicInstance.mem_prefShiftsInSlot.mp hs).1
    have hDem := hFeas.1.demand_coverage 0 .am
    have hSumZero : (∑ i : Fin 2, ∑ s ∈ vssInst.inst0.prefShiftsInSlot i .am,
        (dec0.x i 0 s : ℝ)) = 0 :=
      sum_eq_zero fun i _ => by simpa using congrArg (Nat.cast (R := ℝ)) (hx0 i)
    rw [hSumZero, zero_add] at hDem
    have hDemR : (dec0.qUnder .am 0 : ℝ) - (dec0.qOver .am 0 : ℝ) = 1 := by
      simpa [vssInst] using hDem
    have hqO : (0 : ℝ) ≤ (dec0.qOver .am 0 : ℝ) := Nat.cast_nonneg _
    have hSingle := Finset.single_le_sum (f := fun j : TimeSlot =>
        ∑ d : Fin 14, ((dec0.qUnder j d : ℝ) + (dec0.qOver j d : ℝ)))
      (fun j _ => sum_nonneg fun d _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mem_univ TimeSlot.am)
    have hSingleD := Finset.single_le_sum (f := fun d : Fin 14 =>
        (dec0.qUnder .am d : ℝ) + (dec0.qOver .am d : ℝ))
      (fun d _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mem_univ (0 : Fin 14))
    have hStaff : (0 : ℝ) ≤ 30 * ∑ i : Fin 2, (dec0.beta i : ℝ) :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    linarith
  · intro b hb; have hB : (b : ℝ) ≤ ∑ i : Fin 2, (dec0.beta i : ℝ) := by exact_mod_cast hb
    linarith

private theorem vss_evp_lower {pol : Model4Policy (Fin 2) TimeSlot 14 2 (fun _ => Unit)}
    (hFeas : Model4Feasible (evpInstance vssInst) pol) :
    30 ≤ model4Obj (evpInstance vssInst) pol := by
  rw [model4Obj_def]
  have hStageNonneg : 0 ≤ ∑ h : Fin 2, ∑ ω : ScenarioNode (fun _ : Fin 2 => Unit) (h.1 + 1) h.2,
      (evpInstance vssInst).scenarioProb ω *
        model4StageCost (evpInstance vssInst) h (pol.stage h ω) := by
    refine sum_nonneg fun h _ => sum_nonneg fun ω _ => mul_nonneg
      (Optimization.scenarioProb_nonneg (fun _ _ => zero_le_one) ω) ?_
    rw [model4StageCost_def]
    simp only [evpInstance_costUnder, evpInstance_costOver, evpInstance_stageDays,
      evpInstance_inst0, evpInstance_costAdjust, evpInstance_stageMaxViolations,
      evpInstance_stageCostViolation]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by norm_num [vssInst]) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num [vssInst]) (Nat.cast_nonneg _)))
      (sum_nonneg fun i _ => sum_nonneg fun d hd => sum_nonneg fun s hs =>
        mul_nonneg (by norm_num [vssInst])
          (model4Linearization_nonneg (hFeas.linearization h ω) hd hs)))
      (sum_nonneg fun d _ => sum_nonneg fun j _ =>
        mul_nonneg (by norm_num [vssInst])
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
      (sum_nonneg fun i _ => sum_nonneg fun m _ =>
        mul_nonneg (by norm_num [vssInst]) (Nat.cast_nonneg _))
  have h2 : 30 ≤ model2Obj (evpInstance vssInst).inst0 pol.dec0 := by
    rcases Nat.eq_zero_or_pos (∑ i : Fin 2, pol.dec0.beta i) with hb0 | hb1
    · exact le_trans (by norm_num) ((vss_model2Obj_ge_of_beta hFeas.toModel3.stage0).1 hb0)
    · simpa using (vss_model2Obj_ge_of_beta hFeas.toModel3.stage0).2 1 hb1
  linarith

private theorem vssEvpPol_optimal : IsEVPOptimal vssInst vssEvpPol := by
  refine ⟨vssEvpPol_feasible, ?_⟩
  rw [vssEvpPol_obj, evpOptVal_def, model4OptVal_def]; symm
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨30, ?_⟩ ⟨vssEvpPol, vssEvpPol_feasible, vssEvpPol_obj⟩
    rintro _ ⟨_, hF, hv⟩; exact hv ▸ vss_evp_lower hF
  · refine le_csInf ⟨30, vssEvpPol, vssEvpPol_feasible, vssEvpPol_obj⟩ ?_
    rintro _ ⟨_, hF, hv⟩; exact hv ▸ vss_evp_lower hF

private theorem vssAdapCase01_feasible
    (ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2)
    (hL : scenarioLast ω = 1) :
    Model3StageDetailedFeasible vssInst (model1ToModel2 vssDec1) 0 (vssAdapCase 0 1) ω := by
  have hDem1 : ∀ (d : Fin 14) (j : TimeSlot), d ∈ vssStageDays 0 →
      (∑ i : Fin 2, ∑ s ∈ vssPrefShiftsInSlot i j, (vssAdapCase 0 1).x i d s) +
      (vssAdapCase 0 1).qUnder j d =
      (if j = .am ∧ d.1 = 0 then 3 else 0) + (vssAdapCase 0 1).qOver j d := by decide
  have hHr1 : (∀ i : Fin 2, 0 * (vssAdapCase 0 1).beta i ≤ ∑ s ∈ vssPrefShifts i,
        ∑ d ∈ vssStageDays 0, vssShiftHoursNat s * (vssAdapCase 0 1).x i d s) ∧
      (∀ i : Fin 2, ∑ s ∈ vssPrefShifts i, ∑ d ∈ vssStageDays 0,
        vssShiftHoursNat s * (vssAdapCase 0 1).x i d s ≤ 56 * (vssAdapCase 0 1).beta i) := by decide
  exact
    { max_nurses_stage := by decide, single_assignment := by decide,
      work_hours := fun i => ⟨by simpa [vssInst] using (Nat.cast_le (α := ℝ)).mpr (hHr1.1 i),
        by simpa [vssInst] using (Nat.cast_le (α := ℝ)).mpr (hHr1.2 i)⟩,
      work_policy_slot := by decide, no_night_off_am := by decide, no_night_day := by decide,
      min_rest_per_week := by decide, max_consec_work := by decide,
      demand_coverage := fun d j hmem => by
        have hNat := vss_natCast_demand_eq _ _ _ _ _ (hDem1 d j hmem)
        change (∑ i : Fin 2, ∑ s ∈ vssPrefShiftsInSlot i j, ((vssAdapCase 0 1).x i d s : ℝ)) +
          ((vssAdapCase 0 1).qUnder j d : ℝ) - ((vssAdapCase 0 1).qOver j d : ℝ) =
          if (0 : Fin 2).1 = 0 ∧ j = .am ∧ d.1 = 0 then
            (if scenarioLast ω = 0 then 0 else 3) else 0
        rw [hL]; simp only [Fin.val_zero, true_and, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        simpa [vssAdapCase] using hNat,
      weekend_work := by decide, undesired_off_am := by decide,
      undesired_weekend_nights := by decide, undesired_off_work_off := by decide,
      violation_count := by decide, beta_bin := by decide, x_bin := by decide,
      v_bin := by decide, p2_bin := by decide, p3_bin := by decide, p4_bin := by decide }

private theorem vssAdapCase_detailed_feasible (h' ξ' : Fin 2)
    (ω : ScenarioNode (fun _ : Fin 2 => Fin 2) (h'.1 + 1) h'.2)
    (hξ : ξ' = ω ⟨0, Nat.zero_lt_succ h'.1⟩) :
    Model3StageDetailedFeasible vssInst (model1ToModel2 vssDec1) h' (vssAdapCase h' ξ') ω := by
  rcases h' with ⟨_ | k, hk⟩
  · have h01 : ξ' = 0 ∨ ξ' = 1 := by fin_cases ξ' <;> [left; right] <;> rfl
    rcases h01 with rfl | rfl
    · have hL : scenarioLast ω = 0 := by rw [Optimization.scenarioLast_apply]; exact hξ.symm
      change Model3StageDetailedFeasible vssInst (model1ToModel2 vssDec1) ⟨0, hk⟩
        (vssAdapCase 0 0) ω
      simp only [vssAdapCase, Fin.val_zero, show (0 : Fin 2) ≠ 1 by decide, and_false, ↓reduceIte]
      exact
        { max_nurses_stage := by simp, single_assignment := by simp, work_hours := fun _ => by simp,
          work_policy_slot := by simp, no_night_off_am := by simp, no_night_day := by simp,
          min_rest_per_week := by simp, max_consec_work := by simp,
          demand_coverage := fun d j _ => by
            have h0 : ω 0 = 0 := by rw [Optimization.scenarioLast_apply] at hL; exact hL
            simp [Optimization.scenarioLast_apply, h0],
          weekend_work := by simp, undesired_off_am := by simp,
          undesired_weekend_nights := by simp, undesired_off_work_off := by simp,
          violation_count := by simp, beta_bin := by simp, x_bin := by simp, v_bin := by simp,
          p2_bin := by simp, p3_bin := by simp, p4_bin := by simp }
    · exact vssAdapCase01_feasible ω (by rw [Optimization.scenarioLast_apply]; exact hξ.symm)
  · obtain rfl : k = 0 := by omega
    have hCase1 : ¬((⟨1, hk⟩ : Fin 2).1 = 0 ∧ ξ' = 1) := by simp
    simp only [vssAdapCase, ite_eq_right_iff.mpr (fun h => absurd h hCase1)]
    exact
      { max_nurses_stage := by simp, single_assignment := by simp, work_hours := fun _ => by simp,
        work_policy_slot := by simp, no_night_off_am := by simp, no_night_day := by simp,
        min_rest_per_week := by simp, max_consec_work := by simp,
        demand_coverage := fun d j _ => by simp, weekend_work := by simp,
        undesired_off_am := by simp, undesired_weekend_nights := by simp,
        undesired_off_work_off := by simp, violation_count := by simp, beta_bin := by simp,
        x_bin := by simp, v_bin := by simp, p2_bin := by simp, p3_bin := by simp,
        p4_bin := by simp }

private theorem vssAdapPol_feasible : Model4Feasible vssInst vssAdapPol := by
  refine model3ToModel4_feasible ⟨model1ToModel2_feasible vssDec1_feasible, ?_,
    fun h ω => vssAdapCase_detailed_feasible h (ω ⟨0, Nat.zero_lt_succ h.1⟩) ω rfl⟩
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  refine { flow_conservation := ?_, over_staffing_le := ?_ } <;>
    · intro h ω; rcases h with ⟨_ | k, hk⟩
      · rw [prevStaffing_zero]
        have hB : ∑ i : Fin 2, (model1ToModel2 vssDec1).beta i = 1 := by decide
        rw [hB]; rcases h01 (ω 0) with hξ | hξ <;> simp [hξ, vssAdapCase]
      · obtain rfl : k = 0 := by omega
        rw [prevStaffing_succ]; rcases h01 (ω 0) with hξ | hξ <;>
          simp [scenarioParent_apply, hξ, vssAdapCase]

private theorem vssAdapPol_obj : model4Obj vssInst vssAdapPol = 203 / 3 := by
  rw [model3ToModel4_obj, model3Obj_def, Fin.sum_univ_two]
  have hS0 : (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2,
      vssInst.scenarioProb ω * model3StageCost vssInst (model1ToModel2 vssDec1) 0
        (vssAdapCase 0 (ω ⟨0, Nat.zero_lt_succ 0⟩))) = 113 / 3 := by
    change (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) 1 (0 : Fin 2).2, _) = _
    rw [vss_sum_stage0 (0 : Fin 2).2, Fin.sum_univ_two]
    have hA0 : (scenarioAppend (k := 0) (hk := (0 : Fin 2).2)
        (scenarioRoot (fun _ : Fin 2 => Fin 2)) (0 : Fin 2)) ⟨0, Nat.zero_lt_succ 0⟩ = 0 :=
      Optimization.scenarioAppend_last (k := 0) (hk := (0 : Fin 2).2) (scenarioRoot _) 0
    have hA1 : (scenarioAppend (k := 0) (hk := (0 : Fin 2).2)
        (scenarioRoot (fun _ : Fin 2 => Fin 2)) (1 : Fin 2)) ⟨0, Nat.zero_lt_succ 0⟩ = 1 :=
      Optimization.scenarioAppend_last (k := 0) (hk := (0 : Fin 2).2) (scenarioRoot _) 1
    have h0In : (0 : Fin 14) ∈ vssStageDays 0 := Finset.mem_map.mpr ⟨0, mem_univ _, rfl⟩
    have hC0 : model3StageCost vssInst (model1ToModel2 vssDec1) 0 (vssAdapCase 0 0) = 1 := by
      simp only [model3StageCost_def, vssInst, vssAdapCase, vssDec1]; norm_num
      rw [Finset.sum_eq_single (0 : Fin 7) (fun k _ hk => by
        have hk0 : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
        simp [vssDayEmb, Fin.ext_iff, hk0]) (fun h => absurd (mem_univ _) h)]
      simp [vssDayEmb]
    have hC1 : model3StageCost vssInst (model1ToModel2 vssDec1) 0 (vssAdapCase 0 1) = 111 := by
      have hCov : ∑ d ∈ vssStageDays 0, ∑ j : TimeSlot,
          (100 : ℝ) * (((if j = .am ∧ d.1 = 0 then 1 else 0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) = 100 := by
        rw [Finset.sum_eq_single 0 (fun d _ hd => sum_eq_zero fun _ _ => by
          have : d.1 ≠ 0 := fun h0 => hd (Fin.ext h0); simp [this]) (fun h => absurd h0In h)]
        simp
      have hAdj : ∑ i : Fin 2, ∑ d ∈ vssStageDays 0, ∑ s ∈ vssPrefShifts i,
          (1 : ℝ) * |((if i = 0 ∧ d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ) -
            ((if d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ)| = 1 := by
        rw [Fin.sum_univ_two]
        have hI0 : (∑ d ∈ vssStageDays 0, ∑ s ∈ vssPrefShifts 0,
            (1 : ℝ) * |((if (0 : Fin 2) = 0 ∧ d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ) -
              ((if d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ)|) = 0 :=
          sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp
        have hI1 : (∑ d ∈ vssStageDays 0, ∑ s ∈ vssPrefShifts 1,
            (1 : ℝ) * |((if (1 : Fin 2) = 0 ∧ d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ) -
              ((if d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ)|) = 1 := by
          rw [Finset.sum_eq_single 0 (fun d _ hd => sum_eq_zero fun _ _ => by
            have : d.1 ≠ 0 := fun h0 => hd (Fin.ext h0); simp [this]) (fun h => absurd h0In h)]
          simp [vssPrefShifts]
        rw [hI0, hI1, zero_add]
      rw [model3StageCost_def]
      change (10 : ℝ) * ((1 : ℕ) : ℝ) + (10 : ℝ) * ((0 : ℕ) : ℝ) +
        (∑ i : Fin 2, ∑ d ∈ vssStageDays 0, ∑ s ∈ vssPrefShifts i,
          (1 : ℝ) * |((if i = 0 ∧ d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ) -
            ((if d.1 = 0 ∧ s = .am then 1 else 0 : ℕ) : ℝ)|) +
        (∑ d ∈ vssStageDays 0, ∑ j : TimeSlot,
          (100 : ℝ) * (((if j = .am ∧ d.1 = 0 then 1 else 0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ))) +
        (∑ i : Fin 2, ∑ m ∈ Icc 1 0, (0 : ℝ) * ((0 : ℕ) : ℝ)) = 111
      rw [hAdj, hCov]; simp; norm_num
    simp only [StochasticInstance.scenarioProb_def, Optimization.scenarioProb_append,
      Optimization.scenarioProb_zero, one_mul, hA0, hA1, hC0, hC1, vssInst]; norm_num
  have hS1 : (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((1 : Fin 2).1 + 1) (1 : Fin 2).2,
      vssInst.scenarioProb ω * model3StageCost vssInst (model1ToModel2 vssDec1) 1
        (vssAdapCase 1 (ω ⟨0, Nat.zero_lt_succ 1⟩))) = 0 := by
    refine sum_eq_zero fun ω _ => mul_eq_zero_of_right _ ?_
    have h0Mem : (0 : Fin 14) ∉ vssStageDays 1 := by decide
    have h1Ne0 : ¬((1 : Fin 2).1 = 0 ∧ ω ⟨0, Nat.zero_lt_succ 1⟩ = 1) := by simp
    simp only [model3StageCost_def, vssAdapCase, ite_eq_right_iff.mpr (fun h => absurd h h1Ne0),
      vssInst, vssDec1, Nat.cast_zero, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun d hd => sum_eq_zero fun s _ => by
      have hd0 : d ≠ 0 := fun h0 => h0Mem (h0 ▸ hd)
      simp [hd0]
  have hD0 : model2Obj vssInst.inst0 (model1ToModel2 vssDec1) = 30 := by
    simp [model2Obj_def, vssDec1]
  change model2Obj vssInst.inst0 (model1ToModel2 vssDec1) +
    ((∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2, _) +
     (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((1 : Fin 2).1 + 1) (1 : Fin 2).2, _)) = 203 / 3
  rw [hD0, hS0, hS1]; norm_num

private theorem vss_aggStageCost_nonneg (z : AggStaffingDecision) : 0 ≤ aggStageCost vssInst z := by
  rw [aggStageCost_def]
  exact add_nonneg (mul_nonneg (by norm_num [vssInst]) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num [vssInst]) (Nat.cast_nonneg _))

private theorem vss_detailedStageCost_nonneg
    {dec0 : Model2Decision (Fin 2) TimeSlot 14} {h : Fin 2} {n : ℕ}
    {det : DetailedNodeDecision (Fin 2) TimeSlot 14}
    {ω : ScenarioNode (fun _ : Fin 2 => Fin 2) (h.1 + 1) h.2}
    (hDet : isModel4DetailedFeasible vssInst dec0 h n det ω) :
    0 ≤ detailedStageCost vssInst h det := by
  rw [detailedStageCost_def]
  exact add_nonneg (add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ hd => sum_nonneg fun _ hs =>
      mul_nonneg (by norm_num [vssInst]) (model4Linearization_nonneg hDet.2 hd hs))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num [vssInst]) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num [vssInst]) (Nat.cast_nonneg _))

private theorem vss_detailedRecourse_nonneg (dec0 : Model2Decision (Fin 2) TimeSlot 14)
    (h : Fin 2) (n : ℕ) (ω : ScenarioNode (fun _ : Fin 2 => Fin 2) (h.1 + 1) h.2) :
    0 ≤ model5DetailedRecourse vssInst dec0 h n ω := by
  have hNe := model4ToBlockSeparableDP_detNe vssInst vss_intDem h ω dec0 ⟨0, 0, 0⟩ ⟨n, 0, 0⟩
  rw [model5DetailedRecourse_def]
  exact le_csInf (hNe.image _) fun _ ⟨_, hDet, hv⟩ => hv ▸ vss_detailedStageCost_nonneg hDet

private theorem vss_detailed_recourse_omega1_lower
    (dec0 : Model2Decision (Fin 2) TimeSlot 14) (n : ℕ)
    (ω₁ : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2)
    (hω₁ : scenarioLast ω₁ = 1) :
    100 ≤ model5DetailedRecourse vssInst dec0 0 n ω₁ ∧
      (n ≤ 1 → 200 ≤ model5DetailedRecourse vssInst dec0 0 n ω₁) := by
  have hNe := model4ToBlockSeparableDP_detNe vssInst vss_intDem 0 ω₁ dec0 ⟨n, 0, 0⟩ ⟨n, 0, 0⟩
  have hBound : ∀ det, isModel4DetailedFeasible vssInst dec0 0 n det ω₁ →
      100 * (3 - min (n : ℝ) 2) ≤ detailedStageCost vssInst 0 det ∧
        (n ≤ 1 → 200 ≤ detailedStageCost vssInst 0 det) := by
    intro det hDet
    have hMaxN : ∑ i : Fin 2, det.beta i ≤ n := hDet.1.max_nurses_stage
    have hMax2 : ∑ i : Fin 2, det.beta i ≤ 2 := by
      rw [Fin.sum_univ_two]; exact Nat.add_le_add (hDet.1.beta_bin 0) (hDet.1.beta_bin 1)
    have h0In : (0 : Fin 14) ∈ vssStageDays 0 := Finset.mem_map.mpr ⟨0, mem_univ _, rfl⟩
    have hDem := hDet.1.demand_coverage 0 .am h0In
    have hDVal : vssInst.stageDemand 0 ω₁ .am 0 = 3 := by dsimp only [vssInst]; rw [hω₁]; simp
    rw [hDVal] at hDem
    simp only [DetailedNodeDecision.toStageNodeDecision_x,
      DetailedNodeDecision.toStageNodeDecision_qUnder,
      DetailedNodeDecision.toStageNodeDecision_qOver] at hDem
    have hxLe : (∑ i : Fin 2, ∑ s ∈ vssInst.inst0.prefShiftsInSlot i .am,
        (det.x i 0 s : ℝ)) ≤ ∑ i : Fin 2, (det.beta i : ℝ) :=
      sum_le_sum fun i _ => by exact_mod_cast (Finset.sum_le_sum_of_subset
        (Finset.filter_subset _ _)).trans (hDet.1.single_assignment i 0 h0In)
    have hqO : (0 : ℝ) ≤ (det.qOver .am 0 : ℝ) := Nat.cast_nonneg _
    have hSumB : (∑ i : Fin 2, (det.beta i : ℝ)) ≤ min (n : ℝ) 2 :=
      le_min (by exact_mod_cast hMaxN) (by exact_mod_cast hMax2)
    have hqU : 3 - min (n : ℝ) 2 ≤ (det.qUnder .am 0 : ℝ) := by linarith
    have hCostGe : 100 * (det.qUnder .am 0 : ℝ) ≤ detailedStageCost vssInst 0 det := by
      rw [detailedStageCost_def]
      have hA : 0 ≤ ∑ i : Fin 2, ∑ d ∈ vssInst.stageDays 0,
          ∑ s ∈ vssInst.inst0.prefShifts i, vssInst.costAdjust * det.auxU i d s :=
        sum_nonneg fun _ _ => sum_nonneg fun _ hd => sum_nonneg fun _ hs =>
          mul_nonneg (by norm_num [vssInst]) (model4Linearization_nonneg hDet.2 hd hs)
      have hV : 0 ≤ ∑ i : Fin 2, ∑ m ∈ Icc 1 (vssInst.stageMaxViolations 0 i),
          vssInst.stageCostViolation 0 m * (det.v i m : ℝ) := by simp
      have hSingle := Finset.single_le_sum (f := fun d : Fin 14 =>
          ∑ j : TimeSlot, vssInst.inst0.costCoverage * ((det.qUnder j d : ℝ) + (det.qOver j d : ℝ)))
        (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by norm_num [vssInst])
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) h0In
      have hSingleJ := Finset.single_le_sum (f := fun j : TimeSlot =>
          vssInst.inst0.costCoverage * ((det.qUnder j 0 : ℝ) + (det.qOver j 0 : ℝ)))
        (fun _ _ => mul_nonneg (by norm_num [vssInst])
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (mem_univ TimeSlot.am)
      have hC : vssInst.inst0.costCoverage = 100 := rfl
      rw [hC] at hSingleJ; linarith
    refine ⟨by nlinarith, fun hn1 => ?_⟩
    have hn1R : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
    have : min (n : ℝ) 2 ≤ 1 := min_le_of_left_le hn1R
    linarith
  rw [model5DetailedRecourse_def]
  refine ⟨le_csInf (hNe.image _) fun _ ⟨_, hD, hv⟩ => ?_, fun hn1 => le_csInf (hNe.image _)
      fun _ ⟨_, hD, hv⟩ => hv ▸ (hBound _ hD).2 hn1⟩
  have h1 := (hBound _ hD).1; have h2 : min (n : ℝ) 2 ≤ 2 := min_le_right _ _
  rw [← hv]; linarith

private theorem vss_tp_and_eev_lower :
    220 / 3 ≤ twoStageTPVal vssInst ∧ 290 / 3 ≤ eevVal vssInst vssEvpPol := by
  let ω₀ : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2 :=
    scenarioAppend (k := 0) (hk := (0 : Fin 2).2) (scenarioRoot _) 0
  let ω₁ : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2 :=
    scenarioAppend (k := 0) (hk := (0 : Fin 2).2) (scenarioRoot _) 1
  have hω1Last : scenarioLast ω₁ = 1 :=
    Optimization.scenarioAppend_last (k := 0) (hk := (0 : Fin 2).2) _ _
  have hP0 : vssInst.scenarioProb ω₀ = 2 / 3 := by
    have hA : ω₀ = scenarioAppend (scenarioRoot _) 0 := rfl
    rw [StochasticInstance.scenarioProb_def, hA, Optimization.scenarioProb_append,
      Optimization.scenarioProb_zero, one_mul]; simp
  have hP1 : vssInst.scenarioProb ω₁ = 1 / 3 := by
    have hA : ω₁ = scenarioAppend (scenarioRoot _) 1 := rfl
    rw [StochasticInstance.scenarioProb_def, hA, Optimization.scenarioProb_append,
      Optimization.scenarioProb_zero, one_mul]; simp
  have hStage0Split : ∀ (dec0 : Model2Decision (Fin 2) TimeSlot 14)
      (agg : AggPolicy (fun _ : Fin 2 => Fin 2) (fun _ => AggStaffingDecision)),
      (2 / 3 : ℝ) * (aggStageCost vssInst (agg 0 ω₀) +
        model5DetailedRecourse vssInst dec0 0 (agg 0 ω₀).n ω₀) +
      (1 / 3 : ℝ) * (aggStageCost vssInst (agg 0 ω₁) +
        model5DetailedRecourse vssInst dec0 0 (agg 0 ω₁).n ω₁) ≤
      ∑ h : Fin 2, ∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) (h.1 + 1) h.2,
        vssInst.scenarioProb ω * (aggStageCost vssInst (agg h ω) +
          model5DetailedRecourse vssInst dec0 h (agg h ω).n ω) := by
    intro dec0 agg; rw [Fin.sum_univ_two]
    have hS1Nonneg : 0 ≤ ∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((1 : Fin 2).1 + 1)
        (1 : Fin 2).2, vssInst.scenarioProb ω * (aggStageCost vssInst (agg 1 ω) +
          model5DetailedRecourse vssInst dec0 1 (agg 1 ω).n ω) :=
      sum_nonneg fun ω _ => mul_nonneg (vssInst.scenarioProb_nonneg vss_hp ω) (add_nonneg
        (vss_aggStageCost_nonneg _) (vss_detailedRecourse_nonneg dec0 1 (agg 1 ω).n ω))
    have hNodes0 : (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) ((0 : Fin 2).1 + 1) (0 : Fin 2).2,
        vssInst.scenarioProb ω * (aggStageCost vssInst (agg 0 ω) +
          model5DetailedRecourse vssInst dec0 0 (agg 0 ω).n ω)) =
        (2 / 3 : ℝ) * (aggStageCost vssInst (agg 0 ω₀) +
          model5DetailedRecourse vssInst dec0 0 (agg 0 ω₀).n ω₀) +
        (1 / 3 : ℝ) * (aggStageCost vssInst (agg 0 ω₁) +
          model5DetailedRecourse vssInst dec0 0 (agg 0 ω₁).n ω₁) := by
      change (∑ ω : ScenarioNode (fun _ : Fin 2 => Fin 2) 1 (0 : Fin 2).2, _) = _
      rw [vss_sum_stage0 (0 : Fin 2).2, Fin.sum_univ_two, hP0, hP1]
    linarith
  have hNALower : ∀ dec0 agg, (model4ToBlockSeparableDP vssInst).IsFeasibleAggPolicy dec0 agg →
      IsNonAdaptivePolicy agg → 220 / 3 ≤ model5Obj vssInst ⟨dec0, agg⟩ := by
    intro dec0 agg hFeas hNA
    have hAgg := (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff vssInst dec0 agg).mp hFeas
    rw [model5Obj_def]; dsimp only
    have hSp := hStage0Split dec0 agg
    have hRec1 := vss_detailed_recourse_omega1_lower dec0 (agg 0 ω₁).n ω₁ hω1Last
    have hAgg0Nonneg := vss_aggStageCost_nonneg (agg 0 ω₀)
    have hAgg1Nonneg := vss_aggStageCost_nonneg (agg 0 ω₁)
    have hDet0Nonneg := vss_detailedRecourse_nonneg dec0 0 (agg 0 ω₀).n ω₀
    have hBMax : ∑ i : Fin 2, dec0.beta i ≤ 2 := by
      rw [Fin.sum_univ_two]
      exact Nat.add_le_add (hAgg.stage0.1.beta_bin 0) (hAgg.stage0.1.beta_bin 1)
    rcases (by omega : ∑ i : Fin 2, dec0.beta i = 0 ∨ ∑ i : Fin 2, dec0.beta i = 1 ∨
        ∑ i : Fin 2, dec0.beta i = 2) with hb0 | hb1 | hb2
    · have h0 := (vss_model2Obj_ge_of_beta hAgg.stage0).1 hb0; linarith [hRec1.1]
    · have h0 : 30 ≤ model2Obj vssInst.inst0 dec0 := by
        have h2 := (vss_model2Obj_ge_of_beta hAgg.stage0).2 1 (le_of_eq hb1.symm)
        norm_num at h2; exact h2
      by_cases hn : (agg 0 ω₁).n ≤ 1
      · linarith [hRec1.2 hn]
      · have hFlow0 := hAgg.flow_conservation 0 ω₀
        have hFlow1 := hAgg.flow_conservation 0 ω₁
        have hP0Z : (prevStaffingAgg ({ dec0 := dec0, agg := agg } :
            Model4AggPolicy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2)).dec0
            ({ dec0 := dec0, agg := agg } :
            Model4AggPolicy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2)).agg 0 ω₀ : ℤ) = 1 := by
          change (prevStaffingAgg dec0 agg ⟨0, (0 : Fin 2).2⟩ ω₀ : ℤ) = 1
          rw [prevStaffingAgg_zero]; exact_mod_cast hb1
        have hP1Z : (prevStaffingAgg ({ dec0 := dec0, agg := agg } :
            Model4AggPolicy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2)).dec0
            ({ dec0 := dec0, agg := agg } :
            Model4AggPolicy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2)).agg 0 ω₁ : ℤ) = 1 := by
          change (prevStaffingAgg dec0 agg ⟨0, (0 : Fin 2).2⟩ ω₁ : ℤ) = 1
          rw [prevStaffingAgg_zero]; exact_mod_cast hb1
        rw [hP0Z] at hFlow0; rw [hP1Z] at hFlow1; dsimp only at hFlow0 hFlow1
        have hnEq : (agg 0 ω₀).n = (agg 0 ω₁).n := congrArg AggStaffingDecision.n (hNA 0 ω₀ ω₁)
        have hnU0 : 1 ≤ (agg 0 ω₀).nUnder := by omega
        have hnU1 : 1 ≤ (agg 0 ω₁).nUnder := by omega
        have hAC0 : 10 ≤ aggStageCost vssInst (agg 0 ω₀) := by
          rw [aggStageCost_def]
          have h1 : (1 : ℝ) ≤ (agg 0 ω₀).nUnder := by exact_mod_cast hnU0
          have h2 : (0 : ℝ) ≤ (agg 0 ω₀).nOver := Nat.cast_nonneg _
          dsimp only [vssInst]; linarith
        have hAC1 : 10 ≤ aggStageCost vssInst (agg 0 ω₁) := by
          rw [aggStageCost_def]
          have h1 : (1 : ℝ) ≤ (agg 0 ω₁).nUnder := by exact_mod_cast hnU1
          have h2 : (0 : ℝ) ≤ (agg 0 ω₁).nOver := Nat.cast_nonneg _
          dsimp only [vssInst]; linarith
        linarith [hRec1.1]
    · have h0 : 60 ≤ model2Obj vssInst.inst0 dec0 := by
        have h2 := (vss_model2Obj_ge_of_beta hAgg.stage0).2 2 (le_of_eq hb2.symm)
        norm_num at h2; exact h2
      linarith [hRec1.1]
  refine ⟨?_, ?_⟩
  · rw [twoStageTPVal_def, BlockSeparableDP.nonAdaptiveOptVal_apply]
    refine le_csInf ⟨_, vssEvpAgg.dec0, vssEvpAgg.agg,
      (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff vssInst _ _).mpr
        (evpToAggPolicy_feasible vssInst vssEvpPol_feasible),
      evpToAggPolicy_nonAdaptive _ vssEvpPol, rfl⟩ ?_
    rintro _ ⟨dec0, agg, hFeas, hNA, rfl⟩
    rw [model4ToBlockSeparableDP_twoStageReformObj_eq]; exact hNALower dec0 agg hFeas hNA
  · rw [eevVal_def, model5Obj_def]; dsimp only
    have hSp := hStage0Split vssEvpAgg.dec0 vssEvpAgg.agg
    have hRec1 := vss_detailed_recourse_omega1_lower vssEvpAgg.dec0 1 ω₁ hω1Last
    have hD0 : 30 ≤ model2Obj vssInst.inst0 vssEvpAgg.dec0 := by
      change 30 ≤ model2Obj vssInst.inst0 (model1ToModel2 vssDec1)
      have hB : ∑ i : Fin 2, (model1ToModel2 vssDec1).beta i = 1 := by decide
      have h2 := (vss_model2Obj_ge_of_beta (model1ToModel2_feasible vssDec1_feasible)).2
        1 (by omega)
      norm_num at h2; exact h2
    have hDet0Nonneg := vss_detailedRecourse_nonneg vssEvpAgg.dec0 0 1 ω₀
    have hAgg0 : aggStageCost vssInst (vssEvpAgg.agg 0 ω₀) = 0 := by
      change vssInst.costUnder * ((0 : ℕ) : ℝ) + vssInst.costOver * ((0 : ℕ) : ℝ) = 0; simp
    have hAgg1 : aggStageCost vssInst (vssEvpAgg.agg 0 ω₁) = 0 := by
      change vssInst.costUnder * ((0 : ℕ) : ℝ) + vssInst.costOver * ((0 : ℕ) : ℝ) = 0; simp
    have hN0 : (vssEvpAgg.agg 0 ω₀).n = 1 := rfl
    have hN1 : (vssEvpAgg.agg 0 ω₁).n = 1 := rfl
    rw [hAgg0, hAgg1, hN0, hN1] at hSp
    linarith [hRec1.2 (le_refl 1)]

/-- Non-degenerate 2-nurse, 14-day, 2-stage (`H = 2`), 2-realization (`pBar = 2/3, 1/3`)
hospital witness verifying Theorem 1, Remark 1, `IsEVPOptimal`, `0 ≤ VSS`, and the strict
inequalities `model5OptVal < twoStageTPVal` (`0 < tpGap`) and `model5OptVal < eevVal`
(`0 < vss`). -/
theorem exists_nondegenerate_model4_model5_vss :
    ∃ (inst : StochasticInstance (Fin 2) TimeSlot (Fin 2) 14 2 (fun _ => Fin 2))
      (polEVP : Model4Policy (Fin 2) TimeSlot 14 2 (fun _ => Unit)),
      (∀ h ξ, 0 < inst.pBar h ξ) ∧ (∀ h, IsProbWeights (inst.pBar h)) ∧
      IsEVPOptimal inst polEVP ∧
      (model4ToBlockSeparableDP inst).multiStageOptVal = model4OptVal inst ∧
      model4OptVal inst = model5OptVal inst ∧ 0 ≤ vss inst polEVP ∧
      0 < tpGap inst ∧ 0 < vss inst polEVP := by
  have hBdd := model4ToBlockSeparableDP_bddBelow vssInst vss_hp vss_intDem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => by norm_num)
  have hR1 := remark1_model4_eq_model5 vssInst vss_hp vss_intDem
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => by norm_num)
  have h4Le : model4OptVal vssInst ≤ 203 / 3 := by
    rw [model4OptVal_def, ← vssAdapPol_obj]
    have hBdd4 : BddBelow { v : ℝ | ∃ pol, Model4Feasible vssInst pol ∧
      model4Obj vssInst pol = v } := by
      obtain ⟨m, hm⟩ := hBdd; refine ⟨m, fun _ ⟨pol, hFeas, hv⟩ => ?_⟩
      have h5 := model4Obj_ge_model5Obj vssInst vss_hp
        (fun h ω dec0 n => ⟨0, fun _ ⟨det, hDet, hv'⟩ => hv' ▸ vss_detailedStageCost_nonneg hDet⟩)
        hFeas
      have hm5 : m ≤ model5Obj vssInst pol.toAggPolicy := hm ⟨pol.dec0, pol.toAggPolicy.agg,
        (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff vssInst _ _).mpr
          (model4Policy_toAgg_feasible vssInst hFeas), rfl⟩
      linarith
    exact csInf_le hBdd4 ⟨vssAdapPol, vssAdapPol_feasible, rfl⟩
  have h5Le : model5OptVal vssInst ≤ 203 / 3 := hR1.2 ▸ h4Le
  obtain ⟨hTP, hEEV⟩ := vss_tp_and_eev_lower
  refine ⟨vssInst, vssEvpPol, fun h ξ => by fin_cases ξ <;> norm_num [vssInst], vss_hp,
    vssEvpPol_optimal, hR1.1, hR1.2, vss_nonneg vssInst hBdd vssEvpPol_feasible, ?_, ?_⟩
  · rw [tpGap_def]; linarith
  · rw [vss_def]; linarith

end Papers.arxiv_2505_22124
