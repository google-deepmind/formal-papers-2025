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

public import Papers.arxiv_2505_22124.StochasticModel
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
# Block-Separable Recourse Structure, Model 5 Reformulation, and Value of Stochastic Solution

Formalizes Section 4.1 (Structural property: Theorem 1 / Proposition 1
`proposition-block separable` and Remark 1), Appendix G (Model 5: Two-stage Stochastic Program
with Recourse), Appendix I (`app-proof-block-sep`), Appendix J (`app-proof-remark-1`), and
Section 5.6 (`Section-VSS`: `eq-VSS-EVP`, `eq-EEV`, `eq-VSS-final`, and two-stage TP comparison)
of Si Zhang, Paul Mingzheng Tang, and Hoong Chuin Lau, *A Nurse Staffing and Scheduling Problem
with Bounded Flexibility and Demand Uncertainty* (`arXiv:2505.22124v2`).

Also documents and proves the Case-1 index counterexample and repair for Equation
`eq-proof-blockb`(b) (`07_appendix.tex:332`), and treats both the literal scenario-adaptive
aggregate staffing convention (`07_app_model3.tex:51`) and the pre-realization aggregate
staffing convention (`03_model_form.tex:273`, `Figure/multi_stage_procedure.jpg`,
`07_app_model5.tex:11`).

Main results include `proposition_block_separable`, `eq_proof_blockb_b_counterexample`,
`eq_proof_blockb_b_repaired`, `model4_blockTriangular_decoupling`, `remark1_model4_eq_model5`,
`model4OptVal_eq_model5OptVal`, `model4PreRealizationOptVal_eq_model5PreRealizationOptVal`,
`vss_nonneg`, and `tpGap_le_vss`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_22124

open Optimization Finset
open scoped BigOperators Matrix

/-! ### 1. Model 5 Aggregate and Detailed Decomposition (Appendix G) -/

/-- Stage-`h` aggregate staffing decision `(n_h, \bar{n}_h, \tilde{n}_h)` in Model 5. -/
@[ext] structure AggStaffingDecision where
  /-- Number of nurses scheduled at stage `h` (`n_h(ω_h) ∈ Z^+`). -/
  n : ℕ
  /-- Number of under-staffing (outsourced) nurses at stage `h` (`\bar{n}_h(ω_h) ∈ Z^+`). -/
  nUnder : ℕ
  /-- Number of over-staffing (transferred/canceled) nurses at stage `h`
  (`\tilde{n}_h(ω_h) ∈ Z^+`). -/
  nOver : ℕ
  deriving DecidableEq, Repr

/-- Stage-`h` node `ω_h` detailed scheduling and slack decisions in Model 5, projecting out the
aggregate staffing triple `(n_h, \bar{n}_h, \tilde{n}_h)`. -/
@[ext] structure DetailedNodeDecision (I S : Type*) (numDays : ℕ) where
  /-- Stage-`h` nurse activation indicator (`β_{i,h}(ω_h) ∈ {0, 1}`). -/
  beta : I → ℕ
  /-- Stage-`h` shift assignment indicator (`x_{i,h}^{d,s}(ω_h) ∈ {0, 1}`). -/
  x : I → Fin numDays → S → ℕ
  /-- Stage-`h` under-supplied demand slack (`\bar{q}_{j,h}^d(ω_h) ∈ Z^+`). -/
  qUnder : TimeSlot → Fin numDays → ℕ
  /-- Stage-`h` over-supplied demand slack (`\tilde{q}_{j,h}^d(ω_h) ∈ Z^+`). -/
  qOver : TimeSlot → Fin numDays → ℕ
  /-- Stage-`h` soft violation count indicator (`v_{i,h}^m(ω_h) ∈ {0, 1}`). -/
  v : I → ℕ → ℕ
  /-- Stage-`h` excess working weekend days (`p_{1,i}^h(ω_h) ∈ Z^+`). -/
  p1 : I → ℕ
  /-- Stage-`h` undesired `NW-AM` pattern indicator (`p_{2,i}^{d,h}(ω_h) ∈ {0, 1}`). -/
  p2 : I → Fin numDays → ℕ
  /-- Stage-`h` undesired weekend `N-N` pattern indicator (`p_{3,i}^{d,h}(ω_h) ∈ {0, 1}`). -/
  p3 : I → Fin numDays → ℕ
  /-- Stage-`h` undesired `NW-W-NW` pattern indicator (`p_{4,i}^{d,h}(ω_h) ∈ {0, 1}`). -/
  p4 : I → Fin numDays → ℕ
  /-- Auxiliary linearization variable `U_{i,h}^{d,s}(ω_h)` for `|x_i^{d,s} - x_{i,h}^{d,s}|`. -/
  auxU : I → Fin numDays → S → ℝ

/-- Combine a detailed node decision with `(n, nUnder, nOver)` into a `StageNodeDecision`. -/
def DetailedNodeDecision.toStageNodeDecision {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    StageNodeDecision I S numDays where
  n := n; nUnder := nUnder; nOver := nOver; beta := det.beta; x := det.x
  qUnder := det.qUnder; qOver := det.qOver; v := det.v
  p1 := det.p1; p2 := det.p2; p3 := det.p3; p4 := det.p4

@[simp] theorem DetailedNodeDecision.toStageNodeDecision_n {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toStageNodeDecision n nUnder nOver).n = n := rfl

@[simp] theorem DetailedNodeDecision.toStageNodeDecision_beta {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toStageNodeDecision n nUnder nOver).beta = det.beta := rfl

@[simp] theorem DetailedNodeDecision.toStageNodeDecision_x {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toStageNodeDecision n nUnder nOver).x = det.x := rfl

@[simp] theorem DetailedNodeDecision.toStageNodeDecision_qUnder {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toStageNodeDecision n nUnder nOver).qUnder = det.qUnder := rfl

@[simp] theorem DetailedNodeDecision.toStageNodeDecision_qOver {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toStageNodeDecision n nUnder nOver).qOver = det.qOver := rfl

/-- Combine a detailed node decision with `(n, nUnder, nOver)` into a
`Model4StageNodeDecision`. -/
def DetailedNodeDecision.toModel4StageNodeDecision {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    Model4StageNodeDecision I S numDays where
  toStageNodeDecision := det.toStageNodeDecision n nUnder nOver
  auxU := det.auxU

/-- Extract `(n, nUnder, nOver)` from a `Model4StageNodeDecision`. -/
def Model4StageNodeDecision.toAggStaffingDecision {I S : Type*} {numDays : ℕ}
    (st : Model4StageNodeDecision I S numDays) : AggStaffingDecision := ⟨st.n, st.nUnder, st.nOver⟩

/-- Extract the detailed node decision from a `Model4StageNodeDecision`. -/
def Model4StageNodeDecision.toDetailedNodeDecision {I S : Type*} {numDays : ℕ}
    (st : Model4StageNodeDecision I S numDays) : DetailedNodeDecision I S numDays where
  beta := st.beta; x := st.x; qUnder := st.qUnder; qOver := st.qOver
  v := st.v; p1 := st.p1; p2 := st.p2; p3 := st.p3; p4 := st.p4; auxU := st.auxU

@[simp] theorem toModel4StageNodeDecision_toAggStaffingDecision {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toModel4StageNodeDecision n nUnder nOver).toAggStaffingDecision =
      ⟨n, nUnder, nOver⟩ := rfl

@[simp] theorem toModel4StageNodeDecision_toDetailedNodeDecision {I S : Type*} {numDays : ℕ}
    (n nUnder nOver : ℕ) (det : DetailedNodeDecision I S numDays) :
    (det.toModel4StageNodeDecision n nUnder nOver).toDetailedNodeDecision = det := rfl

@[simp] theorem toDetailedNodeDecision_toModel4StageNodeDecision {I S : Type*} {numDays : ℕ}
    (st : Model4StageNodeDecision I S numDays) :
    st.toDetailedNodeDecision.toModel4StageNodeDecision st.n st.nUnder st.nOver = st := by
  cases st; rfl

/-- First-stage aggregate policy of Model 5 pairing `dec0` with scenario-tree staffing `agg`. -/
structure Model4AggPolicy (I S : Type*) (numDays H : ℕ) (Ξ : Fin H → Type*) where
  /-- Stage-0 staffing and scheduling decisions (`χ`). -/
  dec0 : Model2Decision I S numDays
  /-- Scenario-tree aggregate staffing policy `(n_h, \bar{n}_h, \tilde{n}_h)`. -/
  agg : AggPolicy Ξ (fun _ => AggStaffingDecision)

/-- Project a Model 4 extensive-form policy to its Model 5 aggregate part. -/
def Model4Policy.toAggPolicy {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model4Policy I S numDays H Ξ) : Model4AggPolicy I S numDays H Ξ where
  dec0 := pol.dec0
  agg h ω := (pol.stage h ω).toAggStaffingDecision

/-- Assemble a `Model4Policy` from a Model 5 aggregate policy and node detailed decisions. -/
def mkModel4Policy {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (aggPol : Model4AggPolicy I S numDays H Ξ)
    (det : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → DetailedNodeDecision I S numDays) :
    Model4Policy I S numDays H Ξ where
  dec0 := aggPol.dec0
  stage h ω := let z := aggPol.agg h ω; (det h ω).toModel4StageNodeDecision z.n z.nUnder z.nOver

@[simp] theorem mkModel4Policy_toAggPolicy {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (aggPol : Model4AggPolicy I S numDays H Ξ)
    (det : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → DetailedNodeDecision I S numDays) :
    (mkModel4Policy aggPol det).toAggPolicy = aggPol := rfl

section Model5Core

variable {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}

/-- Stage-`h` aggregate staffing adjustment cost `C_U \bar{n}_h + C_O \tilde{n}_h`. -/
def aggStageCost (inst : StochasticInstance I S K numDays H Ξ) (z : AggStaffingDecision) : ℝ :=
  inst.costUnder * (z.nUnder : ℝ) + inst.costOver * (z.nOver : ℝ)

theorem aggStageCost_def (inst : StochasticInstance I S K numDays H Ξ)
    (z : AggStaffingDecision) :
    aggStageCost inst z = inst.costUnder * (z.nUnder : ℝ) + inst.costOver * (z.nOver : ℝ) := rfl

/-- Stage-`h` detailed scheduling recourse cost (adjustments + coverage + violations) in
Model 5 (`model5-2stage-stoch-obj`). -/
def detailedStageCost [Fintype I] (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (det : DetailedNodeDecision I S numDays) : ℝ :=
  ∑ i : I, ∑ d ∈ inst.stageDays h, ∑ s ∈ inst.inst0.prefShifts i,
    inst.costAdjust * det.auxU i d s +
  ∑ d ∈ inst.stageDays h, ∑ j : TimeSlot,
    inst.inst0.costCoverage * ((det.qUnder j d : ℝ) + (det.qOver j d : ℝ)) +
  ∑ i : I, ∑ m ∈ Icc 1 (inst.stageMaxViolations h i),
    inst.stageCostViolation h m * (det.v i m : ℝ)

theorem detailedStageCost_def [Fintype I] (inst : StochasticInstance I S K numDays H Ξ)
    (h : Fin H) (det : DetailedNodeDecision I S numDays) :
    detailedStageCost inst h det =
      ∑ i : I, ∑ d ∈ inst.stageDays h, ∑ s ∈ inst.inst0.prefShifts i,
        inst.costAdjust * det.auxU i d s +
      ∑ d ∈ inst.stageDays h, ∑ j : TimeSlot,
        inst.inst0.costCoverage * ((det.qUnder j d : ℝ) + (det.qOver j d : ℝ)) +
      ∑ i : I, ∑ m ∈ Icc 1 (inst.stageMaxViolations h i),
        inst.stageCostViolation h m * (det.v i m : ℝ) := rfl

/-- Additive separation of `model4StageCost` into aggregate and detailed recourse costs. -/
theorem model4StageCost_eq_agg_add_detailed [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (st : Model4StageNodeDecision I S numDays) :
    model4StageCost inst h st =
      aggStageCost inst st.toAggStaffingDecision +
        detailedStageCost inst h st.toDetailedNodeDecision := by
  rw [model4StageCost_def, aggStageCost_def, detailedStageCost_def]
  simp only [Model4StageNodeDecision.toAggStaffingDecision,
    Model4StageNodeDecision.toDetailedNodeDecision]; ring

/-- Stage-`h` node-`ω` detailed feasibility predicate of Model 4/5 given `(dec0, n)`
(`model5-solution-equi-milp-constraint`), independent of `(nUnder, nOver)` and previous detailed
decisions. -/
def isModel4DetailedFeasible [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (n : ℕ) (det : DetailedNodeDecision I S numDays)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) : Prop :=
  Model3StageDetailedFeasible inst dec0 h (det.toStageNodeDecision n 0 0) ω ∧
    Model4Linearization inst dec0 h (det.toModel4StageNodeDecision n 0 0)

theorem isModel4DetailedFeasible_def [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (n : ℕ) (det : DetailedNodeDecision I S numDays)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    isModel4DetailedFeasible inst dec0 h n det ω =
      (Model3StageDetailedFeasible inst dec0 h (det.toStageNodeDecision n 0 0) ω ∧
        Model4Linearization inst dec0 h (det.toModel4StageNodeDecision n 0 0)) := rfl

/-- Detailed feasibility depends only on `(dec0, n, det, ω)` and not on `(nUnder, nOver)`. -/
theorem isModel4DetailedFeasible_iff_stageNode [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (st : Model4StageNodeDecision I S numDays)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    (Model3StageDetailedFeasible inst dec0 h st.toStageNodeDecision ω ∧
      Model4Linearization inst dec0 h st) ↔
      isModel4DetailedFeasible inst dec0 h st.n st.toDetailedNodeDecision ω := by
  rw [isModel4DetailedFeasible_def]
  constructor <;> rintro ⟨hDet, hLin⟩ <;> refine ⟨⟨hDet.max_nurses_stage, hDet.single_assignment,
    hDet.work_hours, hDet.work_policy_slot, hDet.no_night_off_am, hDet.no_night_day,
    hDet.min_rest_per_week, hDet.max_consec_work, hDet.demand_coverage, hDet.weekend_work,
    hDet.undesired_off_am, hDet.undesired_weekend_nights, hDet.undesired_off_work_off,
    hDet.violation_count, hDet.beta_bin, hDet.x_bin, hDet.v_bin, hDet.p2_bin, hDet.p3_bin,
    hDet.p4_bin⟩, fun i d s hd hs => hLin i d s hd hs⟩

/-- Previous-stage aggregate staffing entering stage `h` at node `ω` for an `AggPolicy`. -/
def prevStaffingAgg [Fintype I] (dec0 : Model2Decision I S numDays)
    (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) (h : Fin H)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) : ℕ :=
  (Optimization.parentState ⟨∑ i : I, dec0.beta i, 0, 0⟩ agg h ω).n

theorem prevStaffingAgg_zero [Fintype I] (dec0 : Model2Decision I S numDays)
    (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) (h0 : 0 < H)
    (ω : ScenarioNode Ξ 1 h0) : prevStaffingAgg dec0 agg ⟨0, h0⟩ ω = ∑ i : I, dec0.beta i := rfl

theorem prevStaffingAgg_succ [Fintype I] (dec0 : Model2Decision I S numDays)
    (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) (k : ℕ) (hk : k + 1 < H)
    (ω : ScenarioNode Ξ ((k + 1) + 1) hk) :
    prevStaffingAgg dec0 agg ⟨k + 1, hk⟩ ω =
      (agg ⟨k, Nat.lt_of_succ_lt hk⟩ (scenarioParent ω)).n := rfl

theorem prevStaffingAgg_toAggPolicy [Fintype I] (pol : Model4Policy I S numDays H Ξ)
    (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    prevStaffingAgg pol.dec0 pol.toAggPolicy.agg h ω =
      prevStaffing pol.dec0 pol.toModel3Policy.stage h ω := by
  rcases h with ⟨_ | k, hk⟩
  · rw [prevStaffingAgg_zero, prevStaffing_zero]
  · rw [prevStaffingAgg_succ, prevStaffing_succ]; rfl

/-- Aggregate feasibility predicate of Model 5 (`model2-linearizations`–`model2-others`,
`model3-stoch-flow conservation`, `model3-stoch-num of nurses1`). -/
structure Model5AggFeasible [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ)
    (aggPol : Model4AggPolicy I S numDays H Ξ) : Prop where
  stage0 : Model2Feasible inst.inst0 aggPol.dec0
  flow_conservation : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
    ((aggPol.agg h ω).n : ℤ) = (prevStaffingAgg aggPol.dec0 aggPol.agg h ω : ℤ) +
      ((aggPol.agg h ω).nUnder : ℤ) - ((aggPol.agg h ω).nOver : ℤ)
  over_staffing_le : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
    (aggPol.agg h ω).nOver ≤ prevStaffingAgg aggPol.dec0 aggPol.agg h ω

/-- Pre-realization aggregate staffing predicate on `AggPolicy`: decisions at stage `h` depend
only on the parent scenario `a(ω_h)` (`03_model_form.tex:273`, `07_app_model5.tex:11`). -/
def IsPreRealizationAgg (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) : Prop :=
  ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.1 + 1) h.2),
    scenarioParent ω₁ = scenarioParent ω₂ → agg h ω₁ = agg h ω₂

theorem isPreRealizationAgg_def (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) :
    IsPreRealizationAgg agg = (∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.1 + 1) h.2),
      scenarioParent ω₁ = scenarioParent ω₂ → agg h ω₁ = agg h ω₂) := rfl

theorem isPreRealizationAgg_toAggPolicy (pol : Model4Policy I S numDays H Ξ) :
    IsPreRealizationAgg pol.toAggPolicy.agg ↔
      IsPreRealizationAggPolicy pol.toModel3Policy.stage := by
  rw [isPreRealizationAgg_def, isPreRealizationAggPolicy_def]
  constructor
  · intro hPre h ω₁ ω₂ hPar; have hEq := hPre h ω₁ ω₂ hPar
    exact ⟨congrArg AggStaffingDecision.n hEq, congrArg AggStaffingDecision.nUnder hEq,
      congrArg AggStaffingDecision.nOver hEq⟩
  · intro hPre h ω₁ ω₂ hPar; obtain ⟨hn, hU, hO⟩ := hPre h ω₁ ω₂ hPar
    exact AggStaffingDecision.ext hn hU hO

/-- Second-stage detailed recourse function `f_{h+1}` of Model 5 (`model5-2stage-stoch-obj`). -/
noncomputable def model5DetailedRecourse [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (n : ℕ) (ω : ScenarioNode Ξ (h.1 + 1) h.2) : ℝ :=
  sInf (detailedStageCost inst h ''
    { det : DetailedNodeDecision I S numDays | isModel4DetailedFeasible inst dec0 h n det ω })

theorem model5DetailedRecourse_def [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (n : ℕ) (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    model5DetailedRecourse inst dec0 h n ω = sInf (detailedStageCost inst h ''
      { det : DetailedNodeDecision I S numDays |
        isModel4DetailedFeasible inst dec0 h n det ω }) := rfl

/-- Total expected objective of Model 5 (`model5-2stage-obj`). -/
noncomputable def model5Obj [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (aggPol : Model4AggPolicy I S numDays H Ξ) : ℝ :=
  model2Obj inst.inst0 aggPol.dec0 + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
    inst.scenarioProb ω * (aggStageCost inst (aggPol.agg h ω) +
      model5DetailedRecourse inst aggPol.dec0 h (aggPol.agg h ω).n ω)

theorem model5Obj_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (aggPol : Model4AggPolicy I S numDays H Ξ) :
    model5Obj inst aggPol = model2Obj inst.inst0 aggPol.dec0 +
      ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2, inst.scenarioProb ω *
        (aggStageCost inst (aggPol.agg h ω) +
          model5DetailedRecourse inst aggPol.dec0 h (aggPol.agg h ω).n ω) := rfl

/-- Optimal value `U_5^*` of Model 5 under scenario-adaptive aggregate staffing. -/
noncomputable def model5OptVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  sInf { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧ model5Obj inst aggPol = v }

theorem model5OptVal_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : model5OptVal inst =
      sInf { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧ model5Obj inst aggPol = v } := rfl

/-- Optimal value of Model 4 under pre-realization aggregate staffing. -/
noncomputable def model4PreRealizationOptVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  sInf { v : ℝ | ∃ pol, Model4Feasible inst pol ∧
    IsPreRealizationAggPolicy pol.toModel3Policy.stage ∧ model4Obj inst pol = v }

theorem model4PreRealizationOptVal_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    model4PreRealizationOptVal inst = sInf { v : ℝ | ∃ pol, Model4Feasible inst pol ∧
      IsPreRealizationAggPolicy pol.toModel3Policy.stage ∧ model4Obj inst pol = v } := rfl

/-- Optimal value of Model 5 under pre-realization aggregate staffing. -/
noncomputable def model5PreRealizationOptVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  sInf { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧
    IsPreRealizationAgg aggPol.agg ∧ model5Obj inst aggPol = v }

theorem model5PreRealizationOptVal_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    model5PreRealizationOptVal inst = sInf { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧
      IsPreRealizationAgg aggPol.agg ∧ model5Obj inst aggPol = v } := rfl

end Model5Core

/-! ### 2. Embedding Model 4 into `Optimization.BlockSeparableDP` -/

section BlockSeparableEmbedding

variable {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}

/-- Embedding of Model 4 into `Optimization.BlockSeparableDP`. Its `detFeas` depends only on
`(dec0, zCurr.n, ω)` and is independent of `yPrev`, `zPrev`, and `(nUnder, nOver)`. -/
def model4ToBlockSeparableDP [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) :
    BlockSeparableDP H Ξ (Model2Decision I S numDays) (fun _ => AggStaffingDecision)
      (fun _ => DetailedNodeDecision I S numDays) where
  pBar := inst.pBar
  S₀ := { dec0 | Model2Feasible inst.inst0 dec0 }
  c₀ := model2Obj inst.inst0
  z₀ dec0 := ⟨∑ i : I, dec0.beta i, 0, 0⟩
  aggFeas _ _ _ zPrev := { z : AggStaffingDecision |
    (z.n : ℤ) = (zPrev.n : ℤ) + (z.nUnder : ℤ) - (z.nOver : ℤ) ∧ z.nOver ≤ zPrev.n }
  detFeas h ω dec0 _ zCurr :=
    { det : DetailedNodeDecision I S numDays | isModel4DetailedFeasible inst dec0 h zCurr.n det ω }
  aggCost _ _ z := aggStageCost inst z
  detCost h _ det := detailedStageCost inst h det

theorem model4ToBlockSeparableDP_aggFeas_indep [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (ω₁ ω₂ : ScenarioNode Ξ (h.1 + 1) h.2) (dec0₁ dec0₂ : Model2Decision I S numDays)
    (zPrev : AggStaffingDecision) :
    (model4ToBlockSeparableDP inst).aggFeas h ω₁ dec0₁ zPrev =
      (model4ToBlockSeparableDP inst).aggFeas h ω₂ dec0₂ zPrev := rfl

theorem model4ToBlockSeparableDP_aggCost_indep [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (ω₁ ω₂ : ScenarioNode Ξ (h.1 + 1) h.2) (z : AggStaffingDecision) :
    (model4ToBlockSeparableDP inst).aggCost h ω₁ z =
      (model4ToBlockSeparableDP inst).aggCost h ω₂ z := rfl

theorem model4ToBlockSeparableDP_detFeas_indep_zPrev [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) (dec0 : Model2Decision I S numDays)
    (zPrev₁ zPrev₂ : AggStaffingDecision) (n nU₁ nO₁ nU₂ nO₂ : ℕ) :
    (model4ToBlockSeparableDP inst).detFeas h ω dec0 zPrev₁ ⟨n, nU₁, nO₁⟩ =
      (model4ToBlockSeparableDP inst).detFeas h ω dec0 zPrev₂ ⟨n, nU₂, nO₂⟩ := rfl

theorem model4ToBlockSeparableDP_detRecourse_eq [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) (dec0 : Model2Decision I S numDays)
    (zPrev zCurr : AggStaffingDecision) :
    (model4ToBlockSeparableDP inst).detRecourse h ω dec0 zPrev zCurr =
      model5DetailedRecourse inst dec0 h zCurr.n ω := rfl

theorem model4ToBlockSeparableDP_isFeasibleAggPolicy_iff [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) :
    (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ↔
      Model5AggFeasible inst ⟨dec0, agg⟩ := by
  rw [BlockSeparableDP.isFeasibleAggPolicy_iff]
  exact ⟨fun ⟨h0, hA⟩ => ⟨h0, fun h ω => (hA h ω).1, fun h ω => (hA h ω).2⟩,
    fun hF => ⟨hF.stage0, fun h ω => ⟨hF.flow_conservation h ω, hF.over_staffing_le h ω⟩⟩⟩

theorem model4ToBlockSeparableDP_twoStageReformObj_eq [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (dec0 : Model2Decision I S numDays) (agg : AggPolicy Ξ (fun _ => AggStaffingDecision)) :
    (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg =
      model5Obj inst ⟨dec0, agg⟩ := rfl

theorem model4ToBlockSeparableDP_twoStageReformOptVal_eq [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ) :
    (model4ToBlockSeparableDP inst).twoStageReformOptVal = model5OptVal inst := by
  rw [BlockSeparableDP.twoStageReformOptVal_apply, model5OptVal_def]
  refine congrArg sInf (Set.ext fun v => ?_); simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨dec0, agg, hF, hv⟩ => ⟨⟨dec0, agg⟩,
      (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff inst dec0 agg).mp hF, hv.symm⟩,
    fun ⟨⟨dec0, agg⟩, hF, hv⟩ => ⟨dec0, agg,
      (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff inst dec0 agg).mpr hF, hv.symm⟩⟩

/-- Aggregate feasibility in `model4ToBlockSeparableDP` is always nonempty (`z = (zPrev.n, 0, 0)`).
-/
theorem model4ToBlockSeparableDP_aggNe [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (ω : ScenarioNode Ξ (h.1 + 1) h.2) (dec0 : Model2Decision I S numDays)
    (zPrev : AggStaffingDecision) :
    ((model4ToBlockSeparableDP inst).aggFeas h ω dec0 zPrev).Nonempty :=
  ⟨⟨zPrev.n, 0, 0⟩, by simp [model4ToBlockSeparableDP]⟩

/-- Detailed feasibility in `model4ToBlockSeparableDP` is nonempty whenever stage demand takes
integer values (achieved by zero staffing and coverage slacks absorbing `stageDemand`). -/
theorem model4ToBlockSeparableDP_detNe [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hIntDem : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) (j : TimeSlot)
      (d : Fin numDays), ∃ k : ℤ, inst.stageDemand h ω j d = (k : ℝ))
    (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) (dec0 : Model2Decision I S numDays)
    (zPrev zCurr : AggStaffingDecision) :
    ((model4ToBlockSeparableDP inst).detFeas h ω dec0 zPrev zCurr).Nonempty := by
  classical
  let kDem : TimeSlot → Fin numDays → ℤ := fun j d => (hIntDem h ω j d).choose
  have hkDem : ∀ j d, inst.stageDemand h ω j d = (kDem j d : ℝ) :=
    fun j d => (hIntDem h ω j d).choose_spec
  let det0 : DetailedNodeDecision I S numDays :=
    { beta := fun _ => 0, x := fun _ _ _ => 0, qUnder := fun j d => (kDem j d).toNat,
      qOver := fun j d => (-kDem j d).toNat, v := fun _ _ => 0, p1 := fun _ => 0,
      p2 := fun _ _ => 0, p3 := fun _ _ => 0, p4 := fun _ _ => 0,
      auxU := fun i d s => |(dec0.x i d s : ℝ)| }
  refine ⟨det0, ?_, fun i d s _ _ => ?_⟩
  · refine
      { max_nurses_stage := by simp [det0, DetailedNodeDecision.toStageNodeDecision],
        single_assignment := by intro i d _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        work_hours := by intro i; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        work_policy_slot := by intro i d j _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        no_night_off_am := by intro i d _ _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        no_night_day := by intro i d _ _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        min_rest_per_week := by intro i; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        max_consec_work := by intro i d' _ _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        demand_coverage := fun d j _ => by
          simp only [det0, DetailedNodeDecision.toStageNodeDecision, Nat.cast_zero, sum_const_zero,
            zero_add, hkDem j d]
          have hInt : ((kDem j d).toNat : ℤ) - ((-kDem j d).toNat : ℤ) = kDem j d := by omega
          exact_mod_cast hInt,
        weekend_work := by intro i; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        undesired_off_am := by intro i d _ _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        undesired_weekend_nights := by
          intro i d _ _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        undesired_off_work_off := by
          intro i d _ _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        violation_count := by intro i; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        beta_bin := by intro i; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        x_bin := by intro i d s _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        v_bin := by intro i m _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        p2_bin := by intro i d _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        p3_bin := by intro i d _; simp [det0, DetailedNodeDecision.toStageNodeDecision],
        p4_bin := by intro i d _; simp [det0, DetailedNodeDecision.toStageNodeDecision] }
  · simp only [det0, DetailedNodeDecision.toModel4StageNodeDecision,
      DetailedNodeDecision.toStageNodeDecision, Nat.cast_zero, sub_zero, zero_sub]
    exact ⟨le_abs_self _, neg_le_abs _⟩

theorem model4ToBlockSeparableDP_aggBdd [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hCU : 0 ≤ inst.costUnder) (hCO : 0 ≤ inst.costOver)
    (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    ∃ m : ℝ, ∀ dec0 ∈ (model4ToBlockSeparableDP inst).S₀, ∀ zPrev : AggStaffingDecision,
      (model4ToBlockSeparableDP inst).IsReachableState dec0 h.1 (Nat.le_of_lt h.2)
        (scenarioParent ω) zPrev →
      ∀ z ∈ (model4ToBlockSeparableDP inst).aggFeas h ω dec0 zPrev,
        m ≤ (model4ToBlockSeparableDP inst).aggCost h ω z :=
  ⟨0, fun _ _ _ _ _ _ => add_nonneg (mul_nonneg hCU (Nat.cast_nonneg _))
    (mul_nonneg hCO (Nat.cast_nonneg _))⟩

theorem model4ToBlockSeparableDP_detBdd [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hCA : 0 ≤ inst.costAdjust) (hCC : 0 ≤ inst.inst0.costCoverage)
    (hCV : ∀ (h' : Fin H) (m : ℕ), 0 ≤ inst.stageCostViolation h' m)
    (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    ∃ m : ℝ, ∀ dec0 ∈ (model4ToBlockSeparableDP inst).S₀, ∀ zPrev : AggStaffingDecision,
      (model4ToBlockSeparableDP inst).IsReachableState dec0 h.1 (Nat.le_of_lt h.2)
        (scenarioParent ω) zPrev →
      ∀ z ∈ (model4ToBlockSeparableDP inst).aggFeas h ω dec0 zPrev,
      ∀ det ∈ (model4ToBlockSeparableDP inst).detFeas h ω dec0 zPrev z,
        m ≤ (model4ToBlockSeparableDP inst).detCost h ω det := by
  refine ⟨0, fun dec0 _ _ _ _z _ det hDet => ?_⟩
  change 0 ≤ detailedStageCost inst h det; rw [detailedStageCost_def]
  exact add_nonneg (add_nonneg
    (sum_nonneg fun i _ => sum_nonneg fun d hd => sum_nonneg fun s hs =>
      mul_nonneg hCA (model4Linearization_nonneg hDet.2 hd hs))
    (sum_nonneg fun d _ => sum_nonneg fun j _ =>
      mul_nonneg hCC (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    (sum_nonneg fun i _ => sum_nonneg fun m _ => mul_nonneg (hCV h m) (Nat.cast_nonneg _))

/-- Stage-0 `model2Obj` is bounded below on `Model2Feasible` when `0 ≤ costCoverage`. -/
theorem bddBelow_model2Obj [Fintype I] [DecidableEq S]
    (inst0 : DeterministicInstance I S K numDays) (hCC : 0 ≤ inst0.costCoverage) :
    BddBelow (model2Obj inst0 '' { dec0 | Model2Feasible inst0 dec0 }) := by
  let m0 : ℝ := -|inst0.costStaffing| * (Fintype.card I : ℝ) - |inst0.costRequest| *
    ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst0.prefShifts i, |inst0.request i d s| -
    ∑ i : I, ∑ m ∈ Icc 1 (inst0.maxViolations i), |inst0.costViolation m|
  refine ⟨m0, ?_⟩; rintro _ ⟨dec0, hFeas, rfl⟩; rw [model2Obj_def]
  have hStaff : -|inst0.costStaffing| * (Fintype.card I : ℝ) ≤
      inst0.costStaffing * ∑ i : I, (dec0.beta i : ℝ) := by
    have h1 : |inst0.costStaffing * ∑ i : I, (dec0.beta i : ℝ)| ≤
        |inst0.costStaffing| * (Fintype.card I : ℝ) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)]
      exact (sum_le_sum (f := fun i : I => (dec0.beta i : ℝ)) (g := fun _ => (1 : ℝ))
        fun i _ => by exact_mod_cast hFeas.1.beta_bin i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
    linarith [neg_abs_le (inst0.costStaffing * ∑ i : I, (dec0.beta i : ℝ))]
  have hCov : 0 ≤ inst0.costCoverage * ∑ j : TimeSlot, ∑ d : Fin numDays,
      ((dec0.qUnder j d : ℝ) + (dec0.qOver j d : ℝ)) :=
    mul_nonneg hCC (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hReq : -(|inst0.costRequest| * ∑ i : I, ∑ d : Fin numDays,
      ∑ s ∈ inst0.prefShifts i, |inst0.request i d s|) ≤ inst0.costRequest *
      ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst0.prefShifts i,
        inst0.request i d s * (dec0.auxY i d s : ℝ) := by
    have h1 : |inst0.costRequest * ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst0.prefShifts i,
        inst0.request i d s * (dec0.auxY i d s : ℝ)| ≤ |inst0.costRequest| *
        ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst0.prefShifts i, |inst0.request i d s| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)))) (abs_nonneg _)
      have hy0 : (0 : ℝ) ≤ (dec0.auxY i d s : ℝ) := Nat.cast_nonneg _
      have hy1 : (dec0.auxY i d s : ℝ) ≤ 1 := by exact_mod_cast (hFeas.2 i d s hs).1
      rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_of_le_one_right (abs_nonneg _) hy1
    linarith [neg_abs_le (inst0.costRequest * ∑ i : I, ∑ d : Fin numDays,
      ∑ s ∈ inst0.prefShifts i, inst0.request i d s * (dec0.auxY i d s : ℝ))]
  have hViol : -(∑ i : I, ∑ m ∈ Icc 1 (inst0.maxViolations i), |inst0.costViolation m|) ≤
      ∑ i : I, ∑ m ∈ Icc 1 (inst0.maxViolations i), inst0.costViolation m * (dec0.v i m : ℝ) := by
    have h1 : |∑ i : I, ∑ m ∈ Icc 1 (inst0.maxViolations i),
        inst0.costViolation m * (dec0.v i m : ℝ)| ≤
        ∑ i : I, ∑ m ∈ Icc 1 (inst0.maxViolations i), |inst0.costViolation m| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => by
          have hv0 : (0 : ℝ) ≤ (dec0.v i m : ℝ) := Nat.cast_nonneg _
          have hv1 : (dec0.v i m : ℝ) ≤ 1 := by exact_mod_cast hFeas.1.v_bin i m (mem_Icc.mp hm).2
          rw [abs_mul, abs_of_nonneg hv0]; exact mul_le_of_le_one_right (abs_nonneg _) hv1))
    linarith [neg_abs_le (∑ i : I, ∑ m ∈ Icc 1 (inst0.maxViolations i),
      inst0.costViolation m * (dec0.v i m : ℝ))]
  dsimp only [m0]; linarith

theorem model4ToBlockSeparableDP_bddBelow [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hIntDem : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) (j : TimeSlot)
      (d : Fin numDays), ∃ k : ℤ, inst.stageDemand h ω j d = (k : ℝ))
    (hCU : 0 ≤ inst.costUnder) (hCO : 0 ≤ inst.costOver)
    (hCA : 0 ≤ inst.costAdjust) (hCC : 0 ≤ inst.inst0.costCoverage)
    (hCV : ∀ (h : Fin H) (m : ℕ), 0 ≤ inst.stageCostViolation h m) :
    BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg } :=
  (model4ToBlockSeparableDP inst).bddBelow_twoStageReformObj hp
    (fun h ω dec0 _ zPrev _ z _ => model4ToBlockSeparableDP_detNe inst hIntDem h ω dec0 zPrev z)
    (bddBelow_model2Obj inst.inst0 hCC)
    (model4ToBlockSeparableDP_aggBdd inst hCU hCO)
    (model4ToBlockSeparableDP_detBdd inst hCA hCC hCV)

end BlockSeparableEmbedding

/-! ### 3. Theorem 1 (`proposition_block_separable`) & Appendix I (`eq-proof-blockb`(b)) -/

/-- Case-1 Counterexample (`07_appendix.tex:332`, Equation `eq-proof-blockb`(b)):
Appendix I literally expands `eq-proof-block-3` row (b) as
`B^h y^h(ω_h) = d(ω_h) - S(ω^{h-1}) y^{h-1}`, which is false even for `1 × 1` matrices
because the second block column of `T(ω^{h-1})` is `0`. -/
theorem eq_proof_blockb_b_counterexample :
    ∃ (A B R_mat S_mat : Matrix (Fin 1) (Fin 1) ℝ) (z y zPrev yPrev b d : Fin 1 → ℝ),
      (Matrix.fromBlocks A (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) B) *ᵥ Sum.elim z y =
        Sum.elim b d - (Matrix.fromBlocks R_mat (0 : Matrix (Fin 1) (Fin 1) ℝ)
          S_mat (0 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ Sum.elim zPrev yPrev ∧
      A *ᵥ z = b - R_mat *ᵥ zPrev ∧ B *ᵥ y = d - S_mat *ᵥ zPrev ∧
      B *ᵥ y ≠ d - S_mat *ᵥ yPrev := by
  refine ⟨1, 1, 1, 1, fun _ => -1, fun _ => -1, fun _ => 1, fun _ => 0,
    fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · ext x; rcases x with i | i <;> fin_cases i <;>
      simp [Matrix.fromBlocks_mulVec, Matrix.one_mulVec]
  · ext i; fin_cases i; simp [Matrix.one_mulVec]
  · ext i; fin_cases i; simp [Matrix.one_mulVec]
  · intro hEq; have h0 := congrFun hEq 0; simp [Matrix.one_mulVec] at h0

/-- Repaired row (b) of `eq-proof-blockb` (`07_appendix.tex:332`) via
`Optimization.blockSeparable_mulVec_eq_iff`: `T(ω^{h-1})` acts strictly on `z^{h-1}`
(`S *ᵥ zPrev`), eliminating `y^{h-1}`. -/
theorem eq_proof_blockb_b_repaired {m₁ m₂ n₁ n₂ p₁ p₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype p₁] [Fintype p₂] [Ring R]
    (A : Matrix m₁ n₁ R) (B : Matrix m₂ n₂ R) (R_mat : Matrix m₁ p₁ R) (S_mat : Matrix m₂ p₁ R)
    (z : n₁ → R) (y : n₂ → R) (zPrev : p₁ → R) (yPrev : p₂ → R) (b : m₁ → R) (d : m₂ → R) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) B) *ᵥ Sum.elim z y =
        Sum.elim b d - (Matrix.fromBlocks R_mat (0 : Matrix m₁ p₂ R)
          S_mat (0 : Matrix m₂ p₂ R)) *ᵥ Sum.elim zPrev yPrev ↔
      A *ᵥ z = b - R_mat *ᵥ zPrev ∧ B *ᵥ y = d - S_mat *ᵥ zPrev :=
  Optimization.blockSeparable_mulVec_eq_iff A B R_mat S_mat z y zPrev yPrev b d

/-- Block-lower-triangular inequality decoupling for Model 4 (`model3-stoch-flow conservation`,
`model3-stoch-num of nurses1`, `model3-stoch-num of nurses2`): previous detailed schedules `yPrev`
never appear in stage `h`. -/
theorem model4_blockTriangular_decoupling {m₁ m₂ n₁ n₂ p₁ p₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype p₁] [Fintype p₂] [Ring R] [PartialOrder R]
    (A : Matrix m₁ n₁ R) (C : Matrix m₂ n₁ R) (B : Matrix m₂ n₂ R)
    (R_mat : Matrix m₁ p₁ R) (S_mat : Matrix m₂ p₁ R)
    (z : n₁ → R) (y : n₂ → R) (zPrev : p₁ → R) (yPrev : p₂ → R) (b : m₁ → R) (d : m₂ → R) :
    (Matrix.fromBlocks A (0 : Matrix m₁ n₂ R) C B) *ᵥ Sum.elim z y ≤
        Sum.elim b d - (Matrix.fromBlocks R_mat (0 : Matrix m₁ p₂ R)
          S_mat (0 : Matrix m₂ p₂ R)) *ᵥ Sum.elim zPrev yPrev ↔
      A *ᵥ z ≤ b - R_mat *ᵥ zPrev ∧ C *ᵥ z + B *ᵥ y ≤ d - S_mat *ᵥ zPrev :=
  Optimization.blockTriangular_mulVec_le_iff A C B R_mat S_mat z y zPrev yPrev b d

/-- **Theorem 1 (`proposition_block_separable`, `04_sol_approach.tex:8-11`, Appendix I)**:
Model 4 satisfies all four Birge–Louveaux block-separable recourse conditions via
`model4ToBlockSeparableDP inst`. -/
theorem proposition_block_separable {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hIntDem : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) (j : TimeSlot)
      (d : Fin numDays), ∃ k : ℤ, inst.stageDemand h ω j d = (k : ℝ))
    (hCU : 0 ≤ inst.costUnder) (hCO : 0 ≤ inst.costOver)
    (hCA : 0 ≤ inst.costAdjust) (hCC : 0 ≤ inst.inst0.costCoverage)
    (hCV : ∀ (h : Fin H) (m : ℕ), 0 ≤ inst.stageCostViolation h m) :
    let P := model4ToBlockSeparableDP inst
    (∀ h ω₁ ω₂ dec0₁ dec0₂ zPrev,
      P.aggFeas h ω₁ dec0₁ zPrev = P.aggFeas h ω₂ dec0₂ zPrev) ∧
    (∀ h ω₁ ω₂ z, P.aggCost h ω₁ z = P.aggCost h ω₂ z) ∧
    (∀ h ω dec0 zPrev₁ zPrev₂ n nU₁ nO₁ nU₂ nO₂,
      P.detFeas h ω dec0 zPrev₁ ⟨n, nU₁, nO₁⟩ = P.detFeas h ω dec0 zPrev₂ ⟨n, nU₂, nO₂⟩) ∧
    (∀ h ω st, model4StageCost inst h st =
      P.aggCost h ω st.toAggStaffingDecision + P.detCost h ω st.toDetailedNodeDecision) ∧
    P.multiStageOptVal = P.twoStageReformOptVal := by
  intro P
  refine ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
    fun h _ st => model4StageCost_eq_agg_add_detailed inst h st, ?_⟩
  exact P.multiStageOptVal_eq_twoStageReformOptVal hp
    (fun h ω dec0 _ zPrev _ => model4ToBlockSeparableDP_aggNe inst h ω dec0 zPrev)
    (fun h ω dec0 _ zPrev _ z _ => model4ToBlockSeparableDP_detNe inst hIntDem h ω dec0 zPrev z)
    (model4ToBlockSeparableDP_aggBdd inst hCU hCO)
    (model4ToBlockSeparableDP_detBdd inst hCA hCC hCV)

/-! ### 4. Remark 1 (`remark1_model4_eq_model5`) & Appendix J (`07_appendix.tex:340-442`) -/

section Remark1Proofs

variable {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}

private theorem model4Feasible_mkModel4Policy_iff [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) (aggPol : Model4AggPolicy I S numDays H Ξ)
    (det : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → DetailedNodeDecision I S numDays) :
    Model4Feasible inst (mkModel4Policy aggPol det) ↔ Model5AggFeasible inst aggPol ∧
      ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
        isModel4DetailedFeasible inst aggPol.dec0 h (aggPol.agg h ω).n (det h ω) ω := by
  have hPrev : ∀ h ω, prevStaffing (mkModel4Policy aggPol det).dec0
      (mkModel4Policy aggPol det).toModel3Policy.stage h ω =
      prevStaffingAgg aggPol.dec0 aggPol.agg h ω := fun h ω => by
    rw [← prevStaffingAgg_toAggPolicy (mkModel4Policy aggPol det) h ω]; rfl
  constructor
  · intro hF; refine ⟨⟨hF.toModel3.stage0, fun h ω => ?_, fun h ω => ?_⟩, fun h ω => ?_⟩
    · have h1 := hF.toModel3.agg.flow_conservation h ω; rw [← hPrev h ω]; exact h1
    · have h2 := hF.toModel3.agg.over_staffing_le h ω; rw [← hPrev h ω]; exact h2
    · exact (isModel4DetailedFeasible_iff_stageNode inst aggPol.dec0 h
        ((mkModel4Policy aggPol det).stage h ω) ω).mp
        ⟨hF.toModel3.detailed h ω, hF.linearization h ω⟩
  · rintro ⟨hA, hD⟩; refine ⟨⟨hA.stage0, ⟨fun h ω => ?_, fun h ω => ?_⟩, fun h ω => ?_⟩, ?_⟩
    · have h1 := hA.flow_conservation h ω; rw [← hPrev] at h1; exact h1
    · have h2 := hA.over_staffing_le h ω; rw [← hPrev] at h2; exact h2
    · exact ((isModel4DetailedFeasible_iff_stageNode inst aggPol.dec0 h
        ((mkModel4Policy aggPol det).stage h ω) ω).mpr (hD h ω)).1
    · exact fun h ω => ((isModel4DetailedFeasible_iff_stageNode inst aggPol.dec0 h
        ((mkModel4Policy aggPol det).stage h ω) ω).mpr (hD h ω)).2

private theorem model4Obj_mkModel4Policy [Fintype I] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (aggPol : Model4AggPolicy I S numDays H Ξ)
    (det : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → DetailedNodeDecision I S numDays) :
    model4Obj inst (mkModel4Policy aggPol det) =
      model2Obj inst.inst0 aggPol.dec0 + (∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * aggStageCost inst (aggPol.agg h ω)) +
      ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * detailedStageCost inst h (det h ω) := by
  rw [model4Obj_def]
  have hSplit :
      (∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * model4StageCost inst h ((mkModel4Policy aggPol det).stage h ω)) =
      (∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * aggStageCost inst (aggPol.agg h ω)) +
      ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * detailedStageCost inst h (det h ω) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun h _ => sum_congr rfl fun ω _ => by
      rw [model4StageCost_eq_agg_add_detailed]; rfl
  rw [hSplit, add_assoc]; rfl

private theorem model5Obj_eq_sInf_model4Obj [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ), Model2Feasible inst.inst0 dec0 →
      ∃ det, isModel4DetailedFeasible inst dec0 h n det ω)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ),
      BddBelow (detailedStageCost inst h '' { det | isModel4DetailedFeasible inst dec0 h n det ω }))
    {aggPol : Model4AggPolicy I S numDays H Ξ} (hAgg : Model5AggFeasible inst aggPol) :
    model5Obj inst aggPol = sInf { v : ℝ | ∃ det : (h : Fin H) →
        ScenarioNode Ξ (h.1 + 1) h.2 → DetailedNodeDecision I S numDays,
      (∀ h ω, isModel4DetailedFeasible inst aggPol.dec0 h (aggPol.agg h ω).n (det h ω) ω) ∧
      v = model4Obj inst (mkModel4Policy aggPol det) } := by
  let ι := Σ h : Fin H, ScenarioNode Ξ (h.1 + 1) h.2
  let p : ι → ℝ := fun hw => inst.scenarioProb hw.2
  let Sset : ι → Set (DetailedNodeDecision I S numDays) := fun hw =>
    { det | isModel4DetailedFeasible inst aggPol.dec0 hw.1 (aggPol.agg hw.1 hw.2).n det hw.2 }
  let g : ι → DetailedNodeDecision I S numDays → ℝ := fun hw det => detailedStageCost inst hw.1 det
  have hSumInf := Optimization.sum_mul_sInf_eq_sInf_sum p Sset g
    (fun hw => inst.scenarioProb_nonneg hp hw.2)
    (fun hw => hDetNe hw.1 hw.2 aggPol.dec0 (aggPol.agg hw.1 hw.2).n hAgg.stage0)
    (fun hw => hDetBdd hw.1 hw.2 aggPol.dec0 (aggPol.agg hw.1 hw.2).n)
  let c : ℝ := model2Obj inst.inst0 aggPol.dec0 + ∑ h : Fin H,
    ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2, inst.scenarioProb ω * aggStageCost inst (aggPol.agg h ω)
  have hLHS : model5Obj inst aggPol = c + ∑ hw : ι, p hw * sInf (g hw '' Sset hw) := by
    rw [model5Obj_def]; simp_rw [mul_add, sum_add_distrib]
    have hSig : (∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * model5DetailedRecourse inst aggPol.dec0 h (aggPol.agg h ω).n ω) =
        ∑ hw : ι, p hw * sInf (g hw '' Sset hw) := by rw [Fintype.sum_sigma]; rfl
    dsimp only [c]; rw [hSig]; ring
  set T := { w : ℝ | ∃ f : (hw : ι) → DetailedNodeDecision I S numDays,
    (∀ hw : ι, f hw ∈ Sset hw) ∧ w = ∑ hw : ι, p hw * g hw (f hw) }
  set U := { v : ℝ | ∃ det : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 →
      DetailedNodeDecision I S numDays,
    (∀ h ω, isModel4DetailedFeasible inst aggPol.dec0 h (aggPol.agg h ω).n (det h ω) ω) ∧
    v = model4Obj inst (mkModel4Policy aggPol det) }
  have hSne : T.Nonempty := ⟨_, fun hw => (hDetNe hw.1 hw.2 aggPol.dec0
    (aggPol.agg hw.1 hw.2).n hAgg.stage0).choose, fun hw => (hDetNe hw.1 hw.2 aggPol.dec0
    (aggPol.agg hw.1 hw.2).n hAgg.stage0).choose_spec, rfl⟩
  have hBdd : BddBelow T := ⟨∑ hw : ι, p hw * sInf (g hw '' Sset hw), by
    rintro _ ⟨f, hf, rfl⟩
    exact sum_le_sum fun hw _ => mul_le_mul_of_nonneg_left
      (csInf_le (hDetBdd hw.1 hw.2 aggPol.dec0 (aggPol.agg hw.1 hw.2).n) ⟨f hw, hf hw, rfl⟩)
      (inst.scenarioProb_nonneg hp hw.2)⟩
  have hMap : U = (fun w => c + w) '' T := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, U, T]; constructor
    · rintro ⟨det, hDet, rfl⟩
      exact ⟨∑ hw : ι, p hw * g hw (det hw.1 hw.2),
        ⟨fun hw => det hw.1 hw.2, fun hw => hDet hw.1 hw.2, rfl⟩,
        by rw [model4Obj_mkModel4Policy, Fintype.sum_sigma]⟩
    · rintro ⟨w, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨fun h ω => f ⟨h, ω⟩, fun h ω => hf ⟨h, ω⟩,
        by rw [model4Obj_mkModel4Policy, Fintype.sum_sigma]⟩
  rw [hLHS, hSumInf, hMap]
  refine le_antisymm (le_csInf (hSne.image _) fun v hv => by
      rcases hv with ⟨w, hw, rfl⟩; exact add_le_add_right (csInf_le hBdd hw) c) ?_
  have hBddU : BddBelow ((fun w => c + w) '' T) :=
    ⟨c + hBdd.some, fun _ ⟨w, hw, hv⟩ => hv ▸ add_le_add_right (hBdd.some_mem hw) c⟩
  have hLe : sInf ((fun w => c + w) '' T) - c ≤ sInf T :=
    le_csInf hSne fun w hw => by linarith [csInf_le hBddU ⟨w, hw, rfl⟩]
  linarith

theorem model4Obj_ge_model5Obj [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ),
      BddBelow (detailedStageCost inst h '' { det | isModel4DetailedFeasible inst dec0 h n det ω }))
    {pol : Model4Policy I S numDays H Ξ} (hFeas : Model4Feasible inst pol) :
    model5Obj inst pol.toAggPolicy ≤ model4Obj inst pol := by
  rw [model5Obj_def, model4Obj_def]
  refine add_le_add_right (sum_le_sum fun h _ => sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ (inst.scenarioProb_nonneg hp ω)) _
  rw [model4StageCost_eq_agg_add_detailed]
  exact add_le_add_right (csInf_le (hDetBdd h ω pol.dec0 (pol.stage h ω).n) ⟨_,
    (isModel4DetailedFeasible_iff_stageNode inst pol.dec0 h (pol.stage h ω) ω).mp
      ⟨hFeas.toModel3.detailed h ω, hFeas.linearization h ω⟩, rfl⟩) _

theorem model4Policy_toAgg_feasible [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) {pol : Model4Policy I S numDays H Ξ}
    (hFeas : Model4Feasible inst pol) : Model5AggFeasible inst pol.toAggPolicy := by
  have hPrev : ∀ h ω, prevStaffingAgg pol.toAggPolicy.dec0 pol.toAggPolicy.agg h ω =
      prevStaffing pol.dec0 pol.toModel3Policy.stage h ω :=
    fun h ω => prevStaffingAgg_toAggPolicy pol h ω
  refine ⟨hFeas.toModel3.stage0, fun h ω => ?_, fun h ω => ?_⟩
  · have hFlow := hFeas.toModel3.agg.flow_conservation h ω
    rw [Model4Policy.toModel3Policy_dec0] at hFlow; rw [← hPrev h ω] at hFlow; exact hFlow
  · have hOver := hFeas.toModel3.agg.over_staffing_le h ω
    rw [Model4Policy.toModel3Policy_dec0] at hOver; rw [← hPrev h ω] at hOver; exact hOver

private theorem model4OptVal_eq_model5OptVal_pred [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ), Model2Feasible inst.inst0 dec0 →
      ∃ det, isModel4DetailedFeasible inst dec0 h n det ω)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ),
      BddBelow (detailedStageCost inst h '' { det | isModel4DetailedFeasible inst dec0 h n det ω }))
    (P : Model4AggPolicy I S numDays H Ξ → Prop) :
    sInf { v : ℝ | ∃ pol, Model4Feasible inst pol ∧ P pol.toAggPolicy ∧ model4Obj inst pol = v } =
      sInf { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧ P aggPol ∧
        model5Obj inst aggPol = v } := by
  set S4 := { v : ℝ | ∃ pol, Model4Feasible inst pol ∧ P pol.toAggPolicy ∧ model4Obj inst pol = v }
  set S5 := { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧ P aggPol ∧
    model5Obj inst aggPol = v }
  have h4to5 : ∀ v ∈ S4, ∃ w ∈ S5, w ≤ v := fun _ ⟨pol, hFeas, hP, hv⟩ =>
    ⟨model5Obj inst pol.toAggPolicy, ⟨pol.toAggPolicy, model4Policy_toAgg_feasible inst hFeas, hP,
      rfl⟩, hv ▸ model4Obj_ge_model5Obj inst hp hDetBdd hFeas⟩
  have h5to4 : ∀ w ∈ S5, ∃ U : Set ℝ, U.Nonempty ∧ U ⊆ S4 ∧ w = sInf U := by
    rintro _ ⟨aggPol, hAgg, hP, rfl⟩
    let U : Set ℝ := { v : ℝ | ∃ det : (h : Fin H) →
        ScenarioNode Ξ (h.1 + 1) h.2 → DetailedNodeDecision I S numDays,
      (∀ h ω, isModel4DetailedFeasible inst aggPol.dec0 h (aggPol.agg h ω).n (det h ω) ω) ∧
      v = model4Obj inst (mkModel4Policy aggPol det) }
    refine ⟨U, ⟨_, fun h ω => (hDetNe h ω aggPol.dec0 (aggPol.agg h ω).n hAgg.stage0).choose,
        fun h ω => (hDetNe h ω aggPol.dec0 (aggPol.agg h ω).n hAgg.stage0).choose_spec, rfl⟩,
      fun _ ⟨det, hDet, hv⟩ => ⟨mkModel4Policy aggPol det,
        (model4Feasible_mkModel4Policy_iff inst aggPol det).mpr ⟨hAgg, hDet⟩, hP, hv.symm⟩,
      model5Obj_eq_sInf_model4Obj inst hp hDetNe hDetBdd hAgg⟩
  by_cases hNe4 : S4.Nonempty
  · have hNe5 : S5.Nonempty := let ⟨v, hv⟩ := hNe4; let ⟨w, hw, _⟩ := h4to5 v hv; ⟨w, hw⟩
    by_cases hBdd4 : BddBelow S4
    · have hS4_le_S5 : ∀ w ∈ S5, sInf S4 ≤ w := fun w hw => by
        obtain ⟨U, hUne, hUsub, rfl⟩ := h5to4 w hw
        exact le_csInf hUne fun v hv => csInf_le hBdd4 (hUsub hv)
      have hBdd5 : BddBelow S5 := ⟨sInf S4, hS4_le_S5⟩
      refine le_antisymm (le_csInf hNe5 hS4_le_S5) (le_csInf hNe4 fun v hv => ?_)
      obtain ⟨w, hw, hle⟩ := h4to5 v hv; exact (csInf_le hBdd5 hw).trans hle
    · have hNotBdd5 : ¬ BddBelow S5 := fun ⟨m, hm⟩ =>
        hBdd4 ⟨m, fun v hv => let ⟨w, hw, hle⟩ := h4to5 v hv; (hm hw).trans hle⟩
      rw [Real.sInf_of_not_bddBelow hBdd4, Real.sInf_of_not_bddBelow hNotBdd5]
  · have hEmp4 : S4 = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe4
    have hEmp5 : S5 = ∅ := by
      by_contra hNe5; obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hNe5
      obtain ⟨U, hUne, hUsub, _⟩ := h5to4 w hw
      exact absurd (hUsub hUne.some_mem) (by rw [hEmp4]; exact Set.notMem_empty _)
    rw [hEmp4, hEmp5]

/-- **Remark 1 (`model4OptVal_eq_model5OptVal`, `04_sol_approach.tex:21-23`, Appendix G & J)**:
Under scenario-adaptive aggregate staffing (`07_app_model3.tex:51`), Model 4 and Model 5 have
identical optimal objective values `U_4^* = U_5^*`. -/
theorem model4OptVal_eq_model5OptVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ), Model2Feasible inst.inst0 dec0 →
      ∃ det, isModel4DetailedFeasible inst dec0 h n det ω)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ),
      BddBelow (detailedStageCost inst h '' { det | isModel4DetailedFeasible inst dec0 h n det ω }))
        :
    model4OptVal inst = model5OptVal inst := by
  rw [model4OptVal_def, model5OptVal_def]
  simpa only [true_and] using
    model4OptVal_eq_model5OptVal_pred inst hp hDetNe hDetBdd (fun _ => True)

/-- Full Remark 1 equivalence (`04_sol_approach.tex:21-23`, Appendix J): the backward dynamic
programming value of `model4ToBlockSeparableDP inst`, Model 4's optimal value `U_4^*`, and
Model 5's two-stage recourse reformulation value `U_5^*` are all equal. -/
theorem remark1_model4_eq_model5 [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hIntDem : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) (j : TimeSlot)
      (d : Fin numDays), ∃ k : ℤ, inst.stageDemand h ω j d = (k : ℝ))
    (hCU : 0 ≤ inst.costUnder) (hCO : 0 ≤ inst.costOver)
    (hCA : 0 ≤ inst.costAdjust) (hCC : 0 ≤ inst.inst0.costCoverage)
    (hCV : ∀ (h : Fin H) (m : ℕ), 0 ≤ inst.stageCostViolation h m) :
    (model4ToBlockSeparableDP inst).multiStageOptVal = model4OptVal inst ∧
      model4OptVal inst = model5OptVal inst := by
  have hDP := (proposition_block_separable inst hp hIntDem hCU hCO hCA hCC hCV).2.2.2.2
  rw [model4ToBlockSeparableDP_twoStageReformOptVal_eq] at hDP
  have h45 := model4OptVal_eq_model5OptVal inst hp
    (fun h ω dec0 n _ => model4ToBlockSeparableDP_detNe inst hIntDem h ω dec0 ⟨n, 0, 0⟩ ⟨n, 0, 0⟩)
    (fun h ω dec0 n => ⟨0, by
      rintro _ ⟨det, hDet, rfl⟩; rw [detailedStageCost_def]
      exact add_nonneg (add_nonneg
        (sum_nonneg fun i _ => sum_nonneg fun d hd => sum_nonneg fun s hs =>
          mul_nonneg hCA (model4Linearization_nonneg hDet.2 hd hs))
        (sum_nonneg fun d _ => sum_nonneg fun j _ =>
          mul_nonneg hCC (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
        (sum_nonneg fun i _ => sum_nonneg fun m _ => mul_nonneg (hCV h m) (Nat.cast_nonneg _))⟩)
  exact ⟨hDP.trans h45.symm, h45⟩

/-- **Remark 1 (Pre-realization staffing, `03_model_form.tex:273`, `07_app_model5.tex:11`)**:
When aggregate staffing decisions `(n_h, \bar{n}_h, \tilde{n}_h)` are chosen before stage-`h`
uncertainty realizes (`IsPreRealizationAggPolicy`), Model 4 and Model 5 have equal optimal
values `model4PreRealizationOptVal = model5PreRealizationOptVal`. -/
theorem model4PreRealizationOptVal_eq_model5PreRealizationOptVal [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ), Model2Feasible inst.inst0 dec0 →
      ∃ det, isModel4DetailedFeasible inst dec0 h n det ω)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n : ℕ),
      BddBelow (detailedStageCost inst h '' { det | isModel4DetailedFeasible inst dec0 h n det ω }))
        :
    model4PreRealizationOptVal inst = model5PreRealizationOptVal inst := by
  rw [model4PreRealizationOptVal_def, model5PreRealizationOptVal_def]
  have h := model4OptVal_eq_model5OptVal_pred inst hp hDetNe hDetBdd
    (fun aggPol => IsPreRealizationAgg aggPol.agg)
  have hEq : { v : ℝ | ∃ pol, Model4Feasible inst pol ∧ IsPreRealizationAgg pol.toAggPolicy.agg ∧
      model4Obj inst pol = v } = { v : ℝ | ∃ pol, Model4Feasible inst pol ∧
        IsPreRealizationAggPolicy pol.toModel3Policy.stage ∧ model4Obj inst pol = v } := by
    ext v; simp only [Set.mem_ofPred_eq, isPreRealizationAgg_toAggPolicy]
  rwa [← hEq]

/-- Scenario-adaptive Model 4 dominates pre-realization Model 4 (`model4OptVal ≤
model4PreRealizationOptVal`). -/
theorem model4OptVal_le_model4PreRealizationOptVal [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hNePre : ∃ pol, Model4Feasible inst pol ∧ IsPreRealizationAggPolicy pol.toModel3Policy.stage)
    (hBdd : BddBelow { v : ℝ | ∃ pol, Model4Feasible inst pol ∧ model4Obj inst pol = v }) :
    model4OptVal inst ≤ model4PreRealizationOptVal inst := by
  rw [model4OptVal_def, model4PreRealizationOptVal_def]
  obtain ⟨pol, hFeas, hPre⟩ := hNePre
  refine csInf_le_csInf hBdd ⟨model4Obj inst pol, pol, hFeas, hPre, rfl⟩ ?_
  rintro _ ⟨pol', hFeas', _, rfl⟩; exact ⟨pol', hFeas', rfl⟩

/-- Scenario-adaptive Model 5 dominates pre-realization Model 5 (`model5OptVal ≤
model5PreRealizationOptVal`). -/
theorem model5OptVal_le_model5PreRealizationOptVal [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hNePre : ∃ aggPol, Model5AggFeasible inst aggPol ∧ IsPreRealizationAgg aggPol.agg)
    (hBdd : BddBelow { v : ℝ | ∃ aggPol, Model5AggFeasible inst aggPol ∧
      model5Obj inst aggPol = v }) :
    model5OptVal inst ≤ model5PreRealizationOptVal inst := by
  rw [model5OptVal_def, model5PreRealizationOptVal_def]
  obtain ⟨aggPol, hFeas, hPre⟩ := hNePre
  refine csInf_le_csInf hBdd ⟨model5Obj inst aggPol, aggPol, hFeas, hPre, rfl⟩ ?_
  rintro _ ⟨aggPol', hFeas', _, rfl⟩; exact ⟨aggPol', hFeas', rfl⟩

end Remark1Proofs

/-! ### 5. EVP, EEV, VSS, and Two-Stage TP Benchmark (Section 5.6) -/

section VSSSection

variable {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}

/-- Expected demand `D^E = 𝔼[D]` at stage `h`, time slot `j`, and day `d`
(`05_experiments.tex:198`). -/
noncomputable def expectedDemand [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H) (j : TimeSlot)
    (d : Fin numDays) : ℝ :=
  ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2, inst.scenarioProb ω * inst.stageDemand h ω j d

theorem expectedDemand_def [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H) (j : TimeSlot) (d : Fin numDays) :
    expectedDemand inst h j d =
      ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2, inst.scenarioProb ω * inst.stageDemand h ω j d := rfl

/-- Bridge expressing `expectedDemand` as `Optimization.scenarioExpectation`. -/
theorem expectedDemand_eq_scenarioExpectation [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H) (j : TimeSlot) (d : Fin numDays) :
    expectedDemand inst h j d = Optimization.scenarioExpectation
      (fun ω : ScenarioNode Ξ (h.1 + 1) h.2 => inst.scenarioProb ω)
      (fun ω => inst.stageDemand h ω j d) := rfl

/-- Deterministic single-scenario instance of the Expected Value Problem (`EVP`, `eq-VSS-EVP`). -/
noncomputable def evpInstance [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    StochasticInstance I S K numDays H (fun _ => Unit) where
  inst0 := inst.inst0; pBar := fun _ _ => 1; stageDays := inst.stageDays
  costUnder := inst.costUnder; costOver := inst.costOver; costAdjust := inst.costAdjust
  stageMinHours := inst.stageMinHours; stageMaxHours := inst.stageMaxHours
  stageMinRest := inst.stageMinRest; stageMaxConsecWork := inst.stageMaxConsecWork
  stageMaxViolations := inst.stageMaxViolations; stageMaxWeekendWork := inst.stageMaxWeekendWork
  stageDemand := fun h _ j d => expectedDemand inst h j d
  stageCostViolation := inst.stageCostViolation

@[simp] theorem evpInstance_inst0 [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : (evpInstance inst).inst0 = inst.inst0 := rfl

@[simp] theorem evpInstance_pBar [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).pBar = fun _ _ => 1 := rfl

@[simp] theorem evpInstance_stageDays [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).stageDays = inst.stageDays := rfl

@[simp] theorem evpInstance_costUnder [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).costUnder = inst.costUnder := rfl

@[simp] theorem evpInstance_costOver [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).costOver = inst.costOver := rfl

@[simp] theorem evpInstance_costAdjust [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).costAdjust = inst.costAdjust := rfl

@[simp] theorem evpInstance_stageMinHours [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).stageMinHours = inst.stageMinHours := rfl

@[simp] theorem evpInstance_stageMaxHours [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).stageMaxHours = inst.stageMaxHours := rfl

@[simp] theorem evpInstance_stageMaxViolations [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).stageMaxViolations = inst.stageMaxViolations := rfl

@[simp] theorem evpInstance_stageDemand [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (ω : ScenarioNode (fun _ => Unit) (h.1 + 1) h.2) (j : TimeSlot) (d : Fin numDays) :
    (evpInstance inst).stageDemand h ω j d = expectedDemand inst h j d := rfl

@[simp] theorem evpInstance_stageCostViolation [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    (evpInstance inst).stageCostViolation = inst.stageCostViolation := rfl

/-- Optimal value `U_EVP` of the Expected Value Problem (`eq-VSS-EVP`). -/
noncomputable def evpOptVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  model4OptVal (evpInstance inst)

theorem evpOptVal_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    evpOptVal inst = model4OptVal (evpInstance inst) := rfl

/-- Optimality predicate for an Expected Value Problem solution `polEVP` (`\bar{χ}_1(D^E)`). -/
def IsEVPOptimal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) : Prop :=
  Model4Feasible (evpInstance inst) polEVP ∧ model4Obj (evpInstance inst) polEVP = evpOptVal inst

/-- Extract the non-adaptive stage-0 and aggregate policy `\bar{χ}_1(D^E)` from `polEVP`. -/
def evpToAggPolicy (Ξ : Fin H → Type*)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) : Model4AggPolicy I S numDays H Ξ where
  dec0 := polEVP.dec0
  agg h _ := (polEVP.stage h (fun _ => ())).toAggStaffingDecision

theorem evpToAggPolicy_nonAdaptive (Ξ : Fin H → Type*)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) :
    IsNonAdaptivePolicy (evpToAggPolicy Ξ polEVP).agg := fun _ _ _ => rfl

theorem evpToAggPolicy_feasible [Fintype I] [DecidableEq S]
    (inst : StochasticInstance I S K numDays H Ξ) [∀ h, Fintype (Ξ h)]
    {polEVP : Model4Policy I S numDays H (fun _ => Unit)}
    (hFeas : Model4Feasible (evpInstance inst) polEVP) :
    Model5AggFeasible inst (evpToAggPolicy Ξ polEVP) := by
  have hPrev : ∀ h ω, prevStaffingAgg (evpToAggPolicy Ξ polEVP).dec0
      (evpToAggPolicy Ξ polEVP).agg h ω =
      prevStaffing polEVP.toModel3Policy.dec0 polEVP.toModel3Policy.stage h (fun _ => ()) := by
    intro h ω; rcases h with ⟨_ | k, hk⟩
    · rw [prevStaffingAgg_zero, Model4Policy.toModel3Policy_dec0, prevStaffing_zero]; rfl
    · rw [prevStaffingAgg_succ, Model4Policy.toModel3Policy_dec0, prevStaffing_succ]; rfl
  refine ⟨hFeas.toModel3.stage0, fun h ω => ?_, fun h ω => ?_⟩
  · have hFlow := hFeas.toModel3.agg.flow_conservation h (fun _ => ())
    rw [← hPrev h ω] at hFlow; exact hFlow
  · have hOver := hFeas.toModel3.agg.over_staffing_le h (fun _ => ())
    rw [← hPrev h ω] at hOver; exact hOver

/-- Expected result of the Expected Value solution (`U_EEV`, `eq-EEV`). -/
noncomputable def eevVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) : ℝ :=
  model5Obj inst (evpToAggPolicy Ξ polEVP)

theorem eevVal_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) :
    eevVal inst polEVP = model5Obj inst (evpToAggPolicy Ξ polEVP) := rfl

/-- Value of the Stochastic Solution (`VSS = U_EEV - U_5^*`, Equation `eq-VSS-final`). -/
noncomputable def vss [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) : ℝ :=
  eevVal inst polEVP - model5OptVal inst

theorem vss_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (polEVP : Model4Policy I S numDays H (fun _ => Unit)) :
    vss inst polEVP = eevVal inst polEVP - model5OptVal inst := rfl

/-- Two-stage stochastic programming benchmark (`TP`, `05_experiments.tex:221`). -/
noncomputable def twoStageTPVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  (model4ToBlockSeparableDP inst).nonAdaptiveOptVal

theorem twoStageTPVal_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    twoStageTPVal inst = (model4ToBlockSeparableDP inst).nonAdaptiveOptVal := rfl

/-- Value of sequential aggregate decision-making (`TP - PP`, Table `table-VSS`). -/
noncomputable def tpGap [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  twoStageTPVal inst - model5OptVal inst

theorem tpGap_def [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) :
    tpGap inst = twoStageTPVal inst - model5OptVal inst := rfl

/-- Pre-realization Model 5 dominates the two-stage non-adaptive aggregate benchmark. -/
theorem model5PreRealizationOptVal_le_twoStageTPVal [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hNeNA : ∃ dec0 agg, (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      IsNonAdaptivePolicy agg)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg }) :
    model5PreRealizationOptVal inst ≤ twoStageTPVal inst := by
  rw [model5PreRealizationOptVal_def, twoStageTPVal_def, BlockSeparableDP.nonAdaptiveOptVal_apply]
  obtain ⟨dec0, agg, hFeas, hNA⟩ := hNeNA
  refine csInf_le_csInf ⟨hBdd.some, fun _ ⟨ap, hF, _, hv⟩ => hBdd.some_mem ⟨ap.dec0, ap.agg,
      (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff inst _ _).mpr hF, hv.symm⟩⟩
    ⟨_, dec0, agg, hFeas, hNA, rfl⟩ ?_
  rintro _ ⟨d, a, hF, hN, rfl⟩
  exact ⟨⟨d, a⟩, (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff inst _ _).mp hF,
    fun h ω₁ ω₂ _ => hN h ω₁ ω₂, rfl⟩

/-- Multi-stage Model 5 outperforms the two-stage non-adaptive aggregate benchmark (`PP ≤ TP`). -/
theorem model5OptVal_le_twoStageTPVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hNeNA : ∃ dec0 agg, (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      IsNonAdaptivePolicy agg)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg }) :
    model5OptVal inst ≤ twoStageTPVal inst := by
  rw [← model4ToBlockSeparableDP_twoStageReformOptVal_eq, twoStageTPVal_def]
  exact (model4ToBlockSeparableDP inst).twoStageReformOptVal_le_nonAdaptive hNeNA hBdd

/-- Two-stage TP outperforms the Expected Value solution (`TP ≤ EEV`). -/
theorem twoStageTPVal_le_eevVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg })
    {polEVP : Model4Policy I S numDays H (fun _ => Unit)}
    (hFeas : Model4Feasible (evpInstance inst) polEVP) :
    twoStageTPVal inst ≤ eevVal inst polEVP := by
  rw [twoStageTPVal_def, BlockSeparableDP.nonAdaptiveOptVal_apply, eevVal_def,
    ← model4ToBlockSeparableDP_twoStageReformObj_eq]
  have hBddNA : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      IsNonAdaptivePolicy agg ∧ v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg } :=
    ⟨hBdd.some, fun _ ⟨d, a, hf, _, hv⟩ => hBdd.some_mem ⟨d, a, hf, hv⟩⟩
  have hFeasDP : (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy
      (evpToAggPolicy Ξ polEVP).dec0 (evpToAggPolicy Ξ polEVP).agg :=
    (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff inst _ _).mpr
      (evpToAggPolicy_feasible inst hFeas)
  exact csInf_le hBddNA ⟨(evpToAggPolicy Ξ polEVP).dec0, (evpToAggPolicy Ξ polEVP).agg,
    hFeasDP, evpToAggPolicy_nonAdaptive Ξ polEVP, rfl⟩

/-- Model 5 dominates the Expected Value solution (`U_5^* ≤ U_EEV`). -/
theorem model5OptVal_le_eevVal [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg })
    {polEVP : Model4Policy I S numDays H (fun _ => Unit)}
    (hFeas : Model4Feasible (evpInstance inst) polEVP) :
    model5OptVal inst ≤ eevVal inst polEVP :=
  (model5OptVal_le_twoStageTPVal inst
    ⟨(evpToAggPolicy Ξ polEVP).dec0, (evpToAggPolicy Ξ polEVP).agg,
      (model4ToBlockSeparableDP_isFeasibleAggPolicy_iff inst _ _).mpr
        (evpToAggPolicy_feasible inst hFeas),
      evpToAggPolicy_nonAdaptive Ξ polEVP⟩ hBdd).trans
    (twoStageTPVal_le_eevVal inst hBdd hFeas)

/-- Nonnegativity of the Value of the Stochastic Solution (`0 ≤ VSS`). -/
theorem vss_nonneg [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg })
    {polEVP : Model4Policy I S numDays H (fun _ => Unit)}
    (hFeas : Model4Feasible (evpInstance inst) polEVP) : 0 ≤ vss inst polEVP :=
  sub_nonneg.mpr (model5OptVal_le_eevVal inst hBdd hFeas)

/-- Nonnegativity of the sequential aggregate gap (`0 ≤ TP - PP`). -/
theorem tpGap_nonneg [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hNeNA : ∃ dec0 agg, (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      IsNonAdaptivePolicy agg)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg }) : 0 ≤ tpGap inst :=
  sub_nonneg.mpr (model5OptVal_le_twoStageTPVal inst hNeNA hBdd)

/-- Ordering between the sequential aggregate gap and VSS (`TP - PP ≤ EEV - PP`). -/
theorem tpGap_le_vss [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hBdd : BddBelow { v : ℝ | ∃ dec0 agg,
      (model4ToBlockSeparableDP inst).IsFeasibleAggPolicy dec0 agg ∧
      v = (model4ToBlockSeparableDP inst).twoStageReformObj dec0 agg })
    {polEVP : Model4Policy I S numDays H (fun _ => Unit)}
    (hFeas : Model4Feasible (evpInstance inst) polEVP) : tpGap inst ≤ vss inst polEVP :=
  sub_le_sub_right (twoStageTPVal_le_eevVal inst hBdd hFeas) _

/-- When `model5DetailedRecourse` is independent of the aggregate nurse count `n`,
`BlockSeparableDP.multiStageOptVal_eq_nonAdaptive_of_preRealization` collapses `model4OptVal`
directly to `twoStageTPVal` (`04_sol_approach.tex:18`). -/
theorem model4OptVal_eq_twoStageTPVal_of_detRecourse_indep [Fintype I] [DecidableEq S]
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h))
    (hS₀Ne : ∃ dec0 : Model2Decision I S numDays, Model2Feasible inst.inst0 dec0)
    (hIntDem : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) (j : TimeSlot)
      (d : Fin numDays), ∃ k : ℤ, inst.stageDemand h ω j d = (k : ℝ))
    (hCU : 0 ≤ inst.costUnder) (hCO : 0 ≤ inst.costOver)
    (hCA : 0 ≤ inst.costAdjust) (hCC : 0 ≤ inst.inst0.costCoverage)
    (hCV : ∀ (h : Fin H) (m : ℕ), 0 ≤ inst.stageCostViolation h m)
    (hRecIndep : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
      (dec0 : Model2Decision I S numDays) (n₁ n₂ : ℕ),
      model5DetailedRecourse inst dec0 h n₁ ω = model5DetailedRecourse inst dec0 h n₂ ω) :
    model4OptVal inst = twoStageTPVal inst := by
  have hR1 := remark1_model4_eq_model5 inst hp hIntDem hCU hCO hCA hCC hCV
  rw [← hR1.1, twoStageTPVal_def]
  exact (model4ToBlockSeparableDP inst).multiStageOptVal_eq_nonAdaptive_of_preRealization hp hS₀Ne
    (fun h ω dec0 _ zPrev _ => model4ToBlockSeparableDP_aggNe inst h ω dec0 zPrev)
    (fun h ω dec0 _ zPrev _ z _ => model4ToBlockSeparableDP_detNe inst hIntDem h ω dec0 zPrev z)
    (bddBelow_model2Obj inst.inst0 hCC)
    (model4ToBlockSeparableDP_aggBdd inst hCU hCO)
    (model4ToBlockSeparableDP_detBdd inst hCA hCC hCV)
    (fun h ω₁ ω₂ dec0 zPrev => model4ToBlockSeparableDP_aggFeas_indep inst h ω₁ ω₂ dec0 dec0 zPrev)
    (fun h ω₁ ω₂ z => model4ToBlockSeparableDP_aggCost_indep inst h ω₁ ω₂ z)
    (fun h ω dec0 _ _ z₁ z₂ => hRecIndep h ω dec0 z₁.n z₂.n)

end VSSSection


end Papers.arxiv_2505_22124
