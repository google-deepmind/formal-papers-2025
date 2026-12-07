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

public import Papers.arxiv_2505_22124.DeterministicModel
public import PaperLib.Optimization.StochasticProgramming.IndependentScenarioTree
public import PaperLib.Optimization.StochasticProgramming.BlockSeparableDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Stochastic Nurse Staffing and Scheduling Models (Models 3 & 4)

Formalizes Section 3.2 (Decision Groups, Discrete Scenarios, Scenario Tree), Appendix E
(Model 3: `model3-stoch-obj` to `model3-variable domain_p3`), and Appendix F
(Model 4: `model4-stoch-linearize abs` to `model4-stoch-linear-stageh-constraints-3`)
of Si Zhang, Paul Mingzheng Tang, and Hoong Chuin Lau, *A Nurse Staffing and Scheduling Problem
with Bounded Flexibility and Demand Uncertainty* (`arXiv:2505.22124v2`).

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_22124

open Optimization Finset
open scoped BigOperators

/-! ### Scenario tree helpers and stochastic instance -/

/-- Days in `stageDays h` excluding the last `t` days (`D_h \ D_t^{h,L}` in Appendix B). -/
def stageDaysExcludingLast {numDays H : ℕ} (stageDays : Fin H → Finset (Fin numDays))
    (h : Fin H) (t : ℕ) : Finset (Fin numDays) :=
  (stageDays h).filter (fun d : Fin numDays => d.1 + t < numDays ∧
    ∀ r ≤ t, if hr : d.1 + r < numDays then ⟨d.1 + r, hr⟩ ∈ stageDays h else False)

/-- Definitional equation for `stageDaysExcludingLast`. -/
theorem stageDaysExcludingLast_def {numDays H : ℕ} (stageDays : Fin H → Finset (Fin numDays))
    (h : Fin H) (t : ℕ) : stageDaysExcludingLast stageDays h t = (stageDays h).filter
      (fun d : Fin numDays => d.1 + t < numDays ∧ ∀ r ≤ t,
        if hr : d.1 + r < numDays then ⟨d.1 + r, hr⟩ ∈ stageDays h else False) := rfl

/-- Membership characterization for `stageDaysExcludingLast`. -/
@[simp] theorem mem_stageDaysExcludingLast {numDays H : ℕ}
    {stageDays : Fin H → Finset (Fin numDays)} {h : Fin H} {t : ℕ} {d : Fin numDays} :
    d ∈ stageDaysExcludingLast stageDays h t ↔ d ∈ stageDays h ∧
      ∃ _ : d.1 + t < numDays, ∀ (r : ℕ) (_ : r ≤ t), ⟨d.1 + r, by omega⟩ ∈ stageDays h := by
  rw [stageDaysExcludingLast_def, mem_filter]; constructor
  · rintro ⟨hd, hlt, hall⟩
    exact ⟨hd, hlt, fun r hr => by simpa [show d.1 + r < numDays by omega] using hall r hr⟩
  · rintro ⟨hd, hlt, hall⟩; refine ⟨hd, hlt, fun r hr => ?_⟩
    split_ifs with hr' <;> [exact hall r hr; omega]

/-- Any day in `stageDaysExcludingLast stageDays h t` satisfies `d.1 + t < numDays`. -/
theorem lt_of_mem_stageDaysExcludingLast {numDays H : ℕ} {stageDays : Fin H → Finset (Fin numDays)}
    {h : Fin H} {t : ℕ} {d : Fin numDays} (hd : d ∈ stageDaysExcludingLast stageDays h t) :
    d.1 + t < numDays := ((mem_stageDaysExcludingLast.mp hd).2).1

/-- Multi-stage stochastic nurse staffing and scheduling instance (Section 3.2, Appendix B). -/
structure StochasticInstance (I S K : Type*) (numDays H : ℕ) (Ξ : Fin H → Type*) where
  /-- Deterministic stage-0 instance data (`inst0`), probabilities (`pBar`), stage days (`D_h`). -/
  inst0 : DeterministicInstance I S K numDays
  /-- Stage realization probability weights `\bar{p}(ξ_h)` on `Ξ h`. -/
  pBar : (h : Fin H) → Ξ h → ℝ
  /-- Subset of days belonging to stage `h` (`D_h`). -/
  stageDays : Fin H → Finset (Fin numDays)
  /-- Cost per under-staffed nurse (`C_U`), over-staffed nurse (`C_O`), and adjustment (`C_A`). -/
  costUnder : ℝ
  /-- Cost per over-staffed nurse (`C_O`). -/
  costOver : ℝ
  /-- Penalty per unit schedule adjustment (`C_A`). -/
  costAdjust : ℝ
  /-- Minimum and maximum effective work hours (`T_{i,h}^{min}`, `T_{i,h}^{max}`). -/
  stageMinHours : Fin H → I → ℝ
  /-- Maximum effective work hours for nurse `i` at stage `h` (`T_{i,h}^{max}`). -/
  stageMaxHours : Fin H → I → ℝ
  /-- Minimum non-working days (`E_{i,h}`), max consecutive work (`F_{i,h}`). -/
  stageMinRest : Fin H → I → ℕ
  /-- Maximum consecutive working days for nurse `i` at stage `h` (`F_{i,h}`). -/
  stageMaxConsecWork : Fin H → I → ℕ
  /-- Maximum total soft violations (`V_{i,h}`) and weekend days (`M_{i,h}`). -/
  stageMaxViolations : Fin H → I → ℕ
  /-- Maximum working weekend days for nurse `i` at stage `h` (`M_{i,h}`). -/
  stageMaxWeekendWork : Fin H → I → ℕ
  /-- Stochastic patient demand `Q_{j,h}^d(ω_h)` and violation penalty `C_m`. -/
  stageDemand : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → TimeSlot → Fin numDays → ℝ
  /-- Penalty for accumulating `m` soft violations at stage `h` (`C_m`). -/
  stageCostViolation : Fin H → ℕ → ℝ

/-- Independent product probability `p(ω_k)` of a depth-`k` scenario node `ω_k` in `inst`. -/
def StochasticInstance.scenarioProb {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (inst : StochasticInstance I S K numDays H Ξ) {k : ℕ} {hk : k ≤ H}
    (ω : ScenarioNode Ξ k hk) : ℝ := Optimization.scenarioProb inst.pBar ω

/-- Definitional equation for `StochasticInstance.scenarioProb`. -/
theorem StochasticInstance.scenarioProb_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (inst : StochasticInstance I S K numDays H Ξ) {k : ℕ} {hk : k ≤ H}
    (ω : ScenarioNode Ξ k hk) : inst.scenarioProb ω = Optimization.scenarioProb inst.pBar ω := rfl

/-- Nonnegativity of `StochasticInstance.scenarioProb` under probability weights. -/
theorem StochasticInstance.scenarioProb_nonneg {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h)) {k : ℕ} {hk : k ≤ H}
    (ω : ScenarioNode Ξ k hk) : 0 ≤ inst.scenarioProb ω :=
  Optimization.scenarioProb_nonneg (fun h => (hp h).nonneg) ω

/-- Total probability mass of stage-`h` scenario nodes equals `1` (Section 3.2). -/
theorem sum_scenarioProb_stage_eq_one {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h)) (h : Fin H) :
    ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2, inst.scenarioProb ω = 1 :=
  Optimization.sum_scenarioProb_eq_one hp (h.1 + 1) h.2

/-! ### Stage decision variables and policies (Models 3 & 4) -/

/-- Stage-`h` node `ω_h` aggregate and detailed recourse variables in Model 3 (Appendix E). -/
structure StageNodeDecision (I S : Type*) (numDays : ℕ) where
  /-- Number of nurses scheduled at stage `h` (`n_h(ω_h) ∈ Z^+`). -/
  n : ℕ
  /-- Number of under-staffing (outsourced) nurses at stage `h` (`\bar{n}_h(ω_h) ∈ Z^+`). -/
  nUnder : ℕ
  /-- Number of over-staffing (transferred/canceled) nurses at stage `h`
  (`\tilde{n}_h(ω_h) ∈ Z^+`). -/
  nOver : ℕ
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

/-- Stage-`h` node `ω_h` decision variables in Model 4 (Appendix F), adding `auxU`. -/
structure Model4StageNodeDecision (I S : Type*) (numDays : ℕ)
    extends StageNodeDecision I S numDays where
  /-- Auxiliary linearization variable `U_{i,h}^{d,s}(ω_h)` for `|x_i^{d,s} - x_{i,h}^{d,s}|`. -/
  auxU : I → Fin numDays → S → ℝ

/-- Extensive-form policy for Model 3 pairing stage-0 `dec0` with stage-`h` recourse. -/
structure Model3Policy (I S : Type*) (numDays H : ℕ) (Ξ : Fin H → Type*) where
  /-- Stage-0 staffing and scheduling decisions (`χ`). -/
  dec0 : Model2Decision I S numDays
  /-- Scenario-indexed recourse decisions for each stage `h` and scenario node `ω_h`. -/
  stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays

/-- Extensive-form policy for Model 4 pairing stage-0 `dec0` with linearized stage-`h` recourse. -/
structure Model4Policy (I S : Type*) (numDays H : ℕ) (Ξ : Fin H → Type*) where
  /-- Stage-0 staffing and scheduling decisions (`χ`). -/
  dec0 : Model2Decision I S numDays
  /-- Scenario-indexed linearized recourse decisions for each stage `h` and node `ω_h`. -/
  stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → Model4StageNodeDecision I S numDays

/-- Project a Model 4 policy to its underlying Model 3 policy by dropping `auxU`. -/
def Model4Policy.toModel3Policy {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model4Policy I S numDays H Ξ) : Model3Policy I S numDays H Ξ :=
  { dec0 := pol.dec0, stage := fun h ω => (pol.stage h ω).toStageNodeDecision }

/-- Stage-0 projection equality for `Model4Policy.toModel3Policy`. -/
@[simp] theorem Model4Policy.toModel3Policy_dec0 {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model4Policy I S numDays H Ξ) : pol.toModel3Policy.dec0 = pol.dec0 := rfl

/-- Stage-`h` projection equality for `Model4Policy.toModel3Policy`. -/
@[simp] theorem Model4Policy.toModel3Policy_stage {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model4Policy I S numDays H Ξ) (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    pol.toModel3Policy.stage h ω = (pol.stage h ω).toStageNodeDecision := rfl

/-- Previous-stage aggregate staffing entering stage `h` at `ω`: `∑ i, dec0.beta i` at stage `0`,
and `n_{h-1}(a(ω_h))` at subsequent stages. -/
def prevStaffing {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (dec0 : Model2Decision I S numDays)
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays)
    (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) : ℕ :=
  if hz : h.1 = 0 then ∑ i : I, dec0.beta i
  else have hlt : h.1 - 1 < H := by omega
    have hh : h.1 < H := h.isLt
    (stage ⟨h.1 - 1, hlt⟩ (fun i =>
      have hi : i.1 < (h.1 - 1) + 1 := i.isLt
      scenarioParent ω ⟨i.1, by omega⟩)).n

/-- Stage-0 evaluation of `prevStaffing`. -/
@[simp] theorem prevStaffing_zero {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (dec0 : Model2Decision I S numDays)
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays)
    (h0 : 0 < H) (ω : ScenarioNode Ξ 1 h0) :
    prevStaffing dec0 stage ⟨0, h0⟩ ω = ∑ i : I, dec0.beta i := rfl

/-- Successor-stage evaluation of `prevStaffing` via `scenarioParent`. -/
@[simp] theorem prevStaffing_succ {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (dec0 : Model2Decision I S numDays)
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays)
    (k : ℕ) (hk : k + 1 < H) (ω : ScenarioNode Ξ ((k + 1) + 1) hk) :
    prevStaffing dec0 stage ⟨k + 1, hk⟩ ω =
      (stage ⟨k, Nat.lt_of_succ_lt hk⟩ (scenarioParent ω)).n := by dsimp [prevStaffing]; congr 2

/-! ### Feasibility constraints of Models 3 and 4 -/

/-- Node-level detailed feasibility constraints at stage `h` and scenario node `ω`
(Appendix E, Equations `model3-stoch-num of nurses2` through `model3-variable domain_p3`). -/
structure Model3StageDetailedFeasible {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] (inst : StochasticInstance I S K numDays H Ξ)
    (dec0 : Model2Decision I S numDays) (h : Fin H)
    (st : StageNodeDecision I S numDays) (ω : ScenarioNode Ξ (h.1 + 1) h.2) : Prop where
  max_nurses_stage : ∑ i : I, st.beta i ≤ st.n
  single_assignment : ∀ (i : I) (d : Fin numDays), d ∈ inst.stageDays h →
    ∑ s ∈ inst.inst0.prefShifts i, st.x i d s ≤ st.beta i
  work_hours : ∀ i : I, inst.stageMinHours h i * (st.beta i : ℝ) ≤ ∑ s ∈ inst.inst0.prefShifts i,
      ∑ d ∈ inst.stageDays h, inst.inst0.shiftHours s * (st.x i d s : ℝ) ∧
    ∑ s ∈ inst.inst0.prefShifts i, ∑ d ∈ inst.stageDays h,
      inst.inst0.shiftHours s * (st.x i d s : ℝ) ≤ inst.stageMaxHours h i * (st.beta i : ℝ)
  work_policy_slot : ∀ (i : I) (d : Fin numDays) (j : TimeSlot), d ∈ inst.stageDays h →
    ∑ s ∈ inst.inst0.prefShiftsInSlot i j, st.x i d s ≤ dec0.y i j
  no_night_off_am : ∀ (i : I) (d : Fin numDays), d ∈ stageDaysExcludingLast inst.stageDays h 2 →
    ∀ (hd : d.1 + 2 < numDays), ((1 : ℤ) - ∑ s ∈ inst.inst0.prefShiftsInSlot i .night,
      (st.x i d s : ℤ)) + (∑ s ∈ inst.inst0.prefShifts i, (st.x i ⟨d.1 + 1, by omega⟩ s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.inst0.prefShiftsInSlot i .am, (st.x i ⟨d.1 + 2, hd⟩ s : ℤ)) ≥
      (st.beta i : ℤ)
  no_night_day : ∀ (i : I) (d : Fin numDays), d ∈ stageDaysExcludingLast inst.stageDays h 1 →
    ∀ (hd : d.1 + 1 < numDays), (∑ s ∈ inst.inst0.prefShiftsInSlot i .night, st.x i d s) +
      (∑ s ∈ (inst.inst0.prefShifts i).filter (fun s =>
        inst.inst0.slotOf s = .am ∨ inst.inst0.slotOf s = .pm), st.x i ⟨d.1 + 1, hd⟩ s) ≤
      st.beta i
  min_rest_per_week : ∀ i : I, (7 : ℤ) - ∑ d ∈ inst.stageDays h,
      ∑ s ∈ inst.inst0.prefShifts i, (st.x i d s : ℤ) ≥
    (inst.stageMinRest h i : ℤ) * (st.beta i : ℤ)
  max_consec_work : ∀ (i : I) (d' : Fin numDays),
    d' ∈ stageDaysExcludingLast inst.stageDays h (inst.stageMaxConsecWork h i) →
    ∀ (hd : d'.1 + inst.stageMaxConsecWork h i < numDays),
      ∑ t : Fin (inst.stageMaxConsecWork h i + 1), ∑ s ∈ inst.inst0.prefShifts i,
        st.x i ⟨d'.1 + t.1, by omega⟩ s ≤ inst.stageMaxConsecWork h i * st.beta i
  demand_coverage : ∀ (d : Fin numDays) (j : TimeSlot), d ∈ inst.stageDays h →
    (∑ i : I, ∑ s ∈ inst.inst0.prefShiftsInSlot i j, (st.x i d s : ℝ)) +
    (st.qUnder j d : ℝ) - (st.qOver j d : ℝ) = inst.stageDemand h ω j d
  weekend_work : ∀ i : I, (∑ d ∈ inst.stageDays h ∩ (inst.inst0.satDays ∪ inst.inst0.sunDays),
      ∑ s ∈ inst.inst0.prefShifts i, (st.x i d s : ℤ)) -
    (st.p1 i : ℤ) ≤ (inst.stageMaxWeekendWork h i : ℤ) * (st.beta i : ℤ)
  undesired_off_am : ∀ (i : I) (d : Fin numDays), d ∈ stageDaysExcludingLast inst.stageDays h 1 →
    ∀ (hd : d.1 + 1 < numDays), (∑ s ∈ inst.inst0.prefShifts i, (st.x i d s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.inst0.prefShiftsInSlot i .am, (st.x i ⟨d.1 + 1, hd⟩ s : ℤ)) +
      (st.p2 i d : ℤ) ≥ (st.beta i : ℤ)
  undesired_weekend_nights : ∀ (i : I) (d : Fin numDays),
    d ∈ inst.inst0.satDays ∩ inst.stageDays h → ∀ (hd : d.1 + 1 < numDays),
      ((1 : ℤ) - ∑ s ∈ inst.inst0.prefShiftsInSlot i .night, (st.x i d s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.inst0.prefShiftsInSlot i .night, (st.x i ⟨d.1 + 1, hd⟩ s : ℤ)) +
      (st.p3 i d : ℤ) ≥ (st.beta i : ℤ)
  undesired_off_work_off : ∀ (i : I) (d : Fin numDays),
    d ∈ stageDaysExcludingLast inst.stageDays h 2 → ∀ (hd : d.1 + 2 < numDays),
      (∑ s ∈ inst.inst0.prefShifts i, (st.x i d s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.inst0.prefShifts i, (st.x i ⟨d.1 + 1, by omega⟩ s : ℤ)) +
      (∑ s ∈ inst.inst0.prefShifts i, (st.x i ⟨d.1 + 2, hd⟩ s : ℤ)) + (st.p4 i d : ℤ) ≥
      (st.beta i : ℤ)
  violation_count : ∀ i : I, ∑ m ∈ Icc 1 (inst.stageMaxViolations h i), m * st.v i m =
    st.p1 i + ∑ d ∈ stageDaysExcludingLast inst.stageDays h 1, st.p2 i d +
    ∑ d ∈ inst.inst0.satDays ∩ inst.stageDays h, st.p3 i d +
    ∑ d ∈ stageDaysExcludingLast inst.stageDays h 2, st.p4 i d
  beta_bin : ∀ i : I, st.beta i ≤ 1
  x_bin : ∀ (i : I) (d : Fin numDays) (s : S), s ∈ inst.inst0.prefShifts i → st.x i d s ≤ 1
  v_bin : ∀ (i : I) (m : ℕ), m ≤ inst.stageMaxViolations h i → st.v i m ≤ 1
  p2_bin : ∀ (i : I) (d : Fin numDays), d ∈ stageDaysExcludingLast inst.stageDays h 1 →
    st.p2 i d ≤ 1
  p3_bin : ∀ (i : I) (d : Fin numDays), d ∈ inst.inst0.satDays ∩ inst.stageDays h → st.p3 i d ≤ 1
  p4_bin : ∀ (i : I) (d : Fin numDays), d ∈ stageDaysExcludingLast inst.stageDays h 2 →
    st.p4 i d ≤ 1

/-- Aggregate staffing flow-conservation and transfer constraints across stages (Appendix E). -/
structure Model3AggFeasible {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (dec0 : Model2Decision I S numDays)
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays) :
    Prop where
  flow_conservation : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2), ((stage h ω).n : ℤ) =
    (prevStaffing dec0 stage h ω : ℤ) + ((stage h ω).nUnder : ℤ) - ((stage h ω).nOver : ℤ)
  over_staffing_le : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
    (stage h ω).nOver ≤ prevStaffing dec0 stage h ω

/-- Natural-number form of `Model3AggFeasible.flow_conservation`. -/
theorem Model3AggFeasible.n_add_nOver_eq {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] {dec0 : Model2Decision I S numDays}
    {stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays}
    (hAgg : Model3AggFeasible dec0 stage) (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2) :
    (stage h ω).n + (stage h ω).nOver = prevStaffing dec0 stage h ω + (stage h ω).nUnder := by
  have hFlow := hAgg.flow_conservation h ω; omega

/-- Complete feasibility predicate of Model 3 (Appendix E). -/
structure Model3Feasible {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] (inst : StochasticInstance I S K numDays H Ξ)
    (pol : Model3Policy I S numDays H Ξ) : Prop where
  stage0 : Model2Feasible inst.inst0 pol.dec0
  agg : Model3AggFeasible pol.dec0 pol.stage
  detailed : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
    Model3StageDetailedFeasible inst pol.dec0 h (pol.stage h ω) ω

/-- Pre-realization aggregate decision predicate: `(n_h, \bar{n}_h, \tilde{n}_h)` depends only
on the parent scenario `a(ω_h)` prior to stage-`h` uncertainty realization (Section 3.2.1). -/
def IsPreRealizationAggPolicy {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays) :
    Prop :=
  ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.1 + 1) h.2), scenarioParent ω₁ = scenarioParent ω₂ →
    (stage h ω₁).n = (stage h ω₂).n ∧ (stage h ω₁).nUnder = (stage h ω₂).nUnder ∧
    (stage h ω₁).nOver = (stage h ω₂).nOver

/-- Definitional equation for `IsPreRealizationAggPolicy`. -/
theorem isPreRealizationAggPolicy_def {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays) :
    IsPreRealizationAggPolicy stage =
      (∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.1 + 1) h.2),
        scenarioParent ω₁ = scenarioParent ω₂ →
          (stage h ω₁).n = (stage h ω₂).n ∧ (stage h ω₁).nUnder = (stage h ω₂).nUnder ∧
          (stage h ω₁).nOver = (stage h ω₂).nOver) := rfl

/-- Characterization of `IsPreRealizationAggPolicy` via `scenarioAppend`. -/
theorem isPreRealizationAggPolicy_iff_append {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (stage : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → StageNodeDecision I S numDays) :
    IsPreRealizationAggPolicy stage ↔
      ∀ (h : Fin H) (ωPrev : ScenarioNode Ξ h.1 (Nat.le_of_lt h.2)) (ξ₁ ξ₂ : Ξ h),
        (stage h (scenarioAppend (hk := h.2) ωPrev ξ₁)).n =
          (stage h (scenarioAppend (hk := h.2) ωPrev ξ₂)).n ∧
        (stage h (scenarioAppend (hk := h.2) ωPrev ξ₁)).nUnder =
          (stage h (scenarioAppend (hk := h.2) ωPrev ξ₂)).nUnder ∧
        (stage h (scenarioAppend (hk := h.2) ωPrev ξ₁)).nOver =
          (stage h (scenarioAppend (hk := h.2) ωPrev ξ₂)).nOver := by
  constructor
  · intro hPre h ωPrev ξ₁ ξ₂; exact hPre h _ _ (by simp)
  · intro hApp h ω₁ ω₂ hPar
    rw [← scenarioAppend_parent_last ω₁, ← scenarioAppend_parent_last ω₂, hPar]
    exact hApp h (scenarioParent ω₂) (scenarioLast ω₁) (scenarioLast ω₂)

/-- Linearization constraints of Model 4 at stage `h` and node `ω_h` (Appendix F). -/
def Model4Linearization {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (st : Model4StageNodeDecision I S numDays) : Prop :=
  ∀ (i : I) (d : Fin numDays) (s : S), d ∈ inst.stageDays h → s ∈ inst.inst0.prefShifts i →
    (dec0.x i d s : ℝ) - (st.x i d s : ℝ) ≤ st.auxU i d s ∧
    (st.x i d s : ℝ) - (dec0.x i d s : ℝ) ≤ st.auxU i d s

/-- Unfolding characterization of `Model4Linearization`. -/
@[simp] theorem model4Linearization_iff {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    {inst : StochasticInstance I S K numDays H Ξ} {dec0 : Model2Decision I S numDays}
    {h : Fin H} {st : Model4StageNodeDecision I S numDays} :
    Model4Linearization inst dec0 h st ↔
      ∀ (i : I) (d : Fin numDays) (s : S), d ∈ inst.stageDays h → s ∈ inst.inst0.prefShifts i →
        (dec0.x i d s : ℝ) - (st.x i d s : ℝ) ≤ st.auxU i d s ∧
        (st.x i d s : ℝ) - (dec0.x i d s : ℝ) ≤ st.auxU i d s := Iff.rfl

/-- Complete feasibility predicate of Model 4 (Appendix F). -/
structure Model4Feasible {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] (inst : StochasticInstance I S K numDays H Ξ)
    (pol : Model4Policy I S numDays H Ξ) : Prop where
  toModel3 : Model3Feasible inst pol.toModel3Policy
  linearization : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
    Model4Linearization inst pol.dec0 h (pol.stage h ω)

/-! ### Objectives, nested expectations, and optimal values -/

/-- Stage-`h` nonlinear recourse cost `Υ_h` in Model 3 (Appendix E, `model3-stoch-obj2`). -/
def model3StageCost {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (h : Fin H) (st : StageNodeDecision I S numDays) : ℝ :=
  inst.costUnder * (st.nUnder : ℝ) + inst.costOver * (st.nOver : ℝ) +
  ∑ i : I, ∑ d ∈ inst.stageDays h, ∑ s ∈ inst.inst0.prefShifts i,
    inst.costAdjust * |(dec0.x i d s : ℝ) - (st.x i d s : ℝ)| +
  ∑ d ∈ inst.stageDays h, ∑ j : TimeSlot,
    inst.inst0.costCoverage * ((st.qUnder j d : ℝ) + (st.qOver j d : ℝ)) +
  ∑ i : I, ∑ m ∈ Icc 1 (inst.stageMaxViolations h i), inst.stageCostViolation h m * (st.v i m : ℝ)

/-- Definitional equation for `model3StageCost`. -/
theorem model3StageCost_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays) (h : Fin H)
    (st : StageNodeDecision I S numDays) : model3StageCost inst dec0 h st = inst.costUnder *
      (st.nUnder : ℝ) + inst.costOver * (st.nOver : ℝ) + ∑ i : I, ∑ d ∈ inst.stageDays h,
      ∑ s ∈ inst.inst0.prefShifts i, inst.costAdjust * |(dec0.x i d s : ℝ) - (st.x i d s : ℝ)| +
      ∑ d ∈ inst.stageDays h, ∑ j : TimeSlot, inst.inst0.costCoverage *
      ((st.qUnder j d : ℝ) + (st.qOver j d : ℝ)) + ∑ i : I,
      ∑ m ∈ Icc 1 (inst.stageMaxViolations h i), inst.stageCostViolation h m * (st.v i m : ℝ) :=
  rfl

/-- Total expected objective `U_3` of Model 3 (Appendix E, Equation `model3-stoch-obj`). -/
def model3Obj {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (pol : Model3Policy I S numDays H Ξ) : ℝ :=
  model2Obj inst.inst0 pol.dec0 + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
    inst.scenarioProb ω * model3StageCost inst pol.dec0 h (pol.stage h ω)

/-- Definitional equation for `model3Obj`. -/
theorem model3Obj_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (pol : Model3Policy I S numDays H Ξ) : model3Obj inst pol = model2Obj inst.inst0 pol.dec0 +
      ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * model3StageCost inst pol.dec0 h (pol.stage h ω) := rfl

/-- Optimal value `U_3^*` of Model 3 via `sInf` over feasible objective values. -/
noncomputable def model3OptVal {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  sInf {v : ℝ | ∃ pol, Model3Feasible inst pol ∧ model3Obj inst pol = v}

/-- Definitional equation for `model3OptVal`. -/
theorem model3OptVal_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : model3OptVal inst =
      sInf {v : ℝ | ∃ pol, Model3Feasible inst pol ∧ model3Obj inst pol = v} := rfl

/-- Stage-`h` linearized recourse cost `Υ_h` in Model 4 (Appendix F, `model4-stoch-obj`). -/
def model4StageCost {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ)
    (h : Fin H) (st : Model4StageNodeDecision I S numDays) : ℝ :=
  inst.costUnder * (st.nUnder : ℝ) + inst.costOver * (st.nOver : ℝ) +
  ∑ i : I, ∑ d ∈ inst.stageDays h, ∑ s ∈ inst.inst0.prefShifts i,
    inst.costAdjust * st.auxU i d s +
  ∑ d ∈ inst.stageDays h, ∑ j : TimeSlot,
    inst.inst0.costCoverage * ((st.qUnder j d : ℝ) + (st.qOver j d : ℝ)) +
  ∑ i : I, ∑ m ∈ Icc 1 (inst.stageMaxViolations h i), inst.stageCostViolation h m * (st.v i m : ℝ)

/-- Definitional equation for `model4StageCost`. -/
theorem model4StageCost_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ) (h : Fin H)
    (st : Model4StageNodeDecision I S numDays) : model4StageCost inst h st = inst.costUnder *
      (st.nUnder : ℝ) + inst.costOver * (st.nOver : ℝ) + ∑ i : I, ∑ d ∈ inst.stageDays h,
      ∑ s ∈ inst.inst0.prefShifts i, inst.costAdjust * st.auxU i d s +
      ∑ d ∈ inst.stageDays h, ∑ j : TimeSlot, inst.inst0.costCoverage *
      ((st.qUnder j d : ℝ) + (st.qOver j d : ℝ)) + ∑ i : I,
      ∑ m ∈ Icc 1 (inst.stageMaxViolations h i), inst.stageCostViolation h m * (st.v i m : ℝ) :=
  rfl

/-- Total expected objective `U_4` of Model 4 (Appendix F, `model4-stoch-linear-obj`). -/
def model4Obj {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (pol : Model4Policy I S numDays H Ξ) : ℝ :=
  model2Obj inst.inst0 pol.dec0 + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
    inst.scenarioProb ω * model4StageCost inst h (pol.stage h ω)

/-- Definitional equation for `model4Obj`. -/
theorem model4Obj_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [∀ h, Fintype (Ξ h)] (inst : StochasticInstance I S K numDays H Ξ)
    (pol : Model4Policy I S numDays H Ξ) : model4Obj inst pol = model2Obj inst.inst0 pol.dec0 +
      ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        inst.scenarioProb ω * model4StageCost inst h (pol.stage h ω) := rfl

/-- Optimal value `U_4^*` of Model 4 via `sInf` over feasible objective values. -/
noncomputable def model4OptVal {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : ℝ :=
  sInf {v : ℝ | ∃ pol, Model4Feasible inst pol ∧ model4Obj inst pol = v}

/-- Definitional equation for `model4OptVal`. -/
theorem model4OptVal_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) : model4OptVal inst =
      sInf {v : ℝ | ∃ pol, Model4Feasible inst pol ∧ model4Obj inst pol = v} := rfl

/-- Recursive nested stage expectation
`E_{ξ_{k+1}}[f_{k+1}(ω_{k+1}) + E_{ξ_{k+2}}[...]]` from depth `k ≤ H` to `H`. -/
def nestedStageExpectation {H : ℕ} {Ξ : Fin H → Type*} [∀ h, Fintype (Ξ h)]
    (pBar : (h : Fin H) → Ξ h → ℝ) (f : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → ℝ) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → ℝ
  | k, _hk, ω => if hlt : k < H then
      let h : Fin H := ⟨k, hlt⟩
      ∑ ξ : Ξ h, pBar h ξ * (f h (scenarioAppend (hk := hlt) ω ξ) +
        nestedStageExpectation pBar f (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ))
    else 0
termination_by k => H - k

private theorem sum_scenarioNode_congr_depth {H : ℕ} {Ξ : Fin H → Type*}
    [∀ h, Fintype (Ξ h)] {k₁ k₂ : ℕ} (hEq : k₁ = k₂)
    (hk₁ : k₁ ≤ H) (hk₂ : k₂ ≤ H) (g : ∀ {k} (hk : k ≤ H), ScenarioNode Ξ k hk → ℝ) :
    (∑ ω : ScenarioNode Ξ k₁ hk₁, g hk₁ ω) = ∑ ω : ScenarioNode Ξ k₂ hk₂, g hk₂ ω := by
  subst hEq; rfl

private theorem sum_scenarioProb_mul_nested_aux {H : ℕ} {Ξ : Fin H → Type*}
    [∀ h, Fintype (Ξ h)] (pBar : (h : Fin H) → Ξ h → ℝ)
    (f : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → ℝ) :
    ∀ (m : ℕ), m ≤ H → ∀ (hk : H - m ≤ H),
      ∑ ω : ScenarioNode Ξ (H - m) hk,
          Optimization.scenarioProb pBar ω * nestedStageExpectation pBar f (H - m) hk ω =
        ∑ h : Fin H, if H - m ≤ h.1 then
          ∑ ω' : ScenarioNode Ξ (h.1 + 1) h.2, Optimization.scenarioProb pBar ω' * f h ω'
        else 0
  | 0, _, hk => by
    have hL : ∀ ω : ScenarioNode Ξ (H - 0) hk,
        nestedStageExpectation pBar f (H - 0) hk ω = 0 := by
      intro ω; rw [nestedStageExpectation]; split_ifs <;> [omega; rfl]
    simp_rw [hL, mul_zero, sum_const_zero]
    symm; refine sum_eq_zero fun h _ => ?_; split_ifs <;> [omega; rfl]
  | m + 1, hm, hk => by
    have hlt : H - (m + 1) < H := by omega
    have hsucc : H - (m + 1) + 1 = H - m := by omega
    let h₀ : Fin H := ⟨H - (m + 1), hlt⟩
    have hStep : ∀ ω : ScenarioNode Ξ (H - (m + 1)) hk,
        Optimization.scenarioProb pBar ω * nestedStageExpectation pBar f (H - (m + 1)) hk ω =
          (∑ ξ : Ξ h₀, Optimization.scenarioProb pBar (scenarioAppend (hk := hlt) ω ξ) *
            f h₀ (scenarioAppend (hk := hlt) ω ξ)) +
          ∑ ξ : Ξ h₀, Optimization.scenarioProb pBar (scenarioAppend (hk := hlt) ω ξ) *
            nestedStageExpectation pBar f (H - (m + 1) + 1) hlt
              (scenarioAppend (hk := hlt) ω ξ) := by
      intro ω; rw [nestedStageExpectation]; split_ifs
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ξ _ => ?_; rw [Optimization.scenarioProb_append]; ring
    rw [sum_congr rfl fun ω _ => hStep ω, sum_add_distrib,
      ← Optimization.sum_scenarioNode_succ (hk := hlt)
        (fun ω' => Optimization.scenarioProb pBar ω' * f h₀ ω'),
      ← Optimization.sum_scenarioNode_succ (hk := hlt)
        (fun ω' => Optimization.scenarioProb pBar ω' *
          nestedStageExpectation pBar f (H - (m + 1) + 1) hlt ω')]
    have ih := sum_scenarioProb_mul_nested_aux pBar f m (Nat.le_of_succ_le hm) (by omega)
    rw [sum_scenarioNode_congr_depth hsucc hlt (by omega : H - m ≤ H) (fun {k} hk' ω' =>
      Optimization.scenarioProb pBar ω' * nestedStageExpectation pBar f k hk' ω'), ih]
    have hSingle : (∑ ω' : ScenarioNode Ξ (H - (m + 1) + 1) hlt,
        Optimization.scenarioProb pBar ω' * f h₀ ω') = ∑ h : Fin H, if h = h₀ then
          ∑ ω' : ScenarioNode Ξ (H - (m + 1) + 1) hlt,
            Optimization.scenarioProb pBar ω' * f h₀ ω' else 0 := by simp
    rw [hSingle, ← sum_add_distrib]; refine sum_congr rfl fun h _ => ?_
    by_cases hh : h = h₀
    · subst hh
      have h1 : ¬ (H - m ≤ h₀.1) := by dsimp [h₀]; omega
      have h2 : H - (m + 1) ≤ h₀.1 := by dsimp [h₀]; omega
      simp only [↓reduceIte, h1, h2, add_zero]; rfl
    · have hne : h.1 ≠ H - (m + 1) := fun heq => hh (Fin.ext heq)
      have hiff : H - m ≤ h.1 ↔ H - (m + 1) ≤ h.1 := by omega
      simp [hh, hiff]

/-- Equivalence between nested stage expectation (Equations `model3-stoch-obj`,
`model4-stoch-linear-obj`) and extensive-form scenario probability summation. -/
theorem nestedStageExpectation_eq_sum_scenarioProb {H : ℕ} {Ξ : Fin H → Type*}
    [∀ h, Fintype (Ξ h)] (pBar : (h : Fin H) → Ξ h → ℝ)
    (f : (h : Fin H) → ScenarioNode Ξ (h.1 + 1) h.2 → ℝ) :
    nestedStageExpectation pBar f 0 (Nat.zero_le H) (scenarioRoot Ξ) =
      ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.1 + 1) h.2,
        Optimization.scenarioProb pBar ω * f h ω := by
  have hZero : (0 : ℕ) = H - H := (Nat.sub_self H).symm
  have hSum := sum_scenarioProb_mul_nested_aux pBar f H (le_refl H) (by omega : H - H ≤ H)
  have hRoot : nestedStageExpectation pBar f 0 (Nat.zero_le H) (scenarioRoot Ξ) =
      ∑ ω : ScenarioNode Ξ 0 (Nat.zero_le H), Optimization.scenarioProb pBar ω *
        nestedStageExpectation pBar f 0 (Nat.zero_le H) ω := by
    rw [Fintype.sum_eq_single (scenarioRoot Ξ)
      (fun ω hne => absurd (scenarioRoot_eq_of_zero ω) hne),
      Optimization.scenarioProb_zero, one_mul]
  rw [hRoot, sum_scenarioNode_congr_depth hZero (Nat.zero_le H) (by omega : H - H ≤ H)
    (fun {k} hk' ω => Optimization.scenarioProb pBar ω * nestedStageExpectation pBar f k hk' ω),
    hSum]
  refine sum_congr rfl fun h _ => ?_
  have hle : H - H ≤ h.1 := by omega
  simp only [hle, ↓reduceIte]

/-! ### Exact linearization equivalence between Model 3 and Model 4 -/

/-- Exact linear inequality characterization of `|x - x'| ≤ u`. -/
theorem abs_sub_linearization_le {x x' u : ℝ} :
    x - x' ≤ u ∧ x' - x ≤ u ↔ |x - x'| ≤ u := abs_sub_le_iff.symm

/-- Nonnegativity of `auxU` implied by `Model4Linearization`. -/
theorem model4Linearization_nonneg {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    {inst : StochasticInstance I S K numDays H Ξ} {dec0 : Model2Decision I S numDays}
    {h : Fin H} {st : Model4StageNodeDecision I S numDays}
    (hLin : Model4Linearization inst dec0 h st) {i : I} {d : Fin numDays} {s : S}
    (hd : d ∈ inst.stageDays h) (hs : s ∈ inst.inst0.prefShifts i) : 0 ≤ st.auxU i d s :=
  (abs_nonneg _).trans (abs_sub_linearization_le.mp (hLin i d s hd hs))

/-- For binary `{0, 1}` values `a, b : ℕ`, `|(a : ℝ) - (b : ℝ)|` lies in `{0, 1}`. -/
theorem binary_abs_sub_mem {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    |(a : ℝ) - (b : ℝ)| ∈ ({0, 1} : Set ℝ) := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> norm_num

/-- Every Model 4 linearized stage cost dominates the corresponding Model 3 stage cost when
`0 ≤ costAdjust`. -/
theorem model4StageCost_ge_model3StageCost {I S K : Type*} {numDays H : ℕ}
    {Ξ : Fin H → Type*} [Fintype I]
    {inst : StochasticInstance I S K numDays H Ξ} {dec0 : Model2Decision I S numDays}
    {h : Fin H} {st : Model4StageNodeDecision I S numDays}
    (hLin : Model4Linearization inst dec0 h st) (hCA : 0 ≤ inst.costAdjust) :
    model3StageCost inst dec0 h st.toStageNodeDecision ≤ model4StageCost inst h st := by
  rw [model3StageCost_def, model4StageCost_def]
  gcongr with i _ d hd s hs; exact abs_sub_linearization_le.mp (hLin i d s hd hs)

/-- Every Model 4 feasible policy has objective `≥` its projected Model 3 objective when
stage weights are probability weights and `0 ≤ costAdjust`. -/
theorem model4Obj_ge_model3Obj {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [∀ h, Fintype (Ξ h)]
    {inst : StochasticInstance I S K numDays H Ξ} {pol : Model4Policy I S numDays H Ξ}
    (hLin : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2),
      Model4Linearization inst pol.dec0 h (pol.stage h ω))
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h)) (hCA : 0 ≤ inst.costAdjust) :
    model3Obj inst pol.toModel3Policy ≤ model4Obj inst pol := by
  rw [model3Obj_def, model4Obj_def]
  refine add_le_add_right (sum_le_sum fun h _ => sum_le_sum fun ω _ => ?_) _
  exact mul_le_mul_of_nonneg_left
    (model4StageCost_ge_model3StageCost (hLin h ω) hCA) (inst.scenarioProb_nonneg hp ω)

/-- Canonical lift of a Model 3 policy to a Model 4 policy by setting
`U_{i,h}^{d,s}(ω_h) = |x_i^{d,s} - x_{i,h}^{d,s}(ω_h)|`. -/
def model3ToModel4 {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model3Policy I S numDays H Ξ) : Model4Policy I S numDays H Ξ :=
  { dec0 := pol.dec0
    stage := fun h ω =>
      { toStageNodeDecision := pol.stage h ω
        auxU := fun i d s => |(pol.dec0.x i d s : ℝ) - ((pol.stage h ω).x i d s : ℝ)| } }

/-- Underlying Model 3 policy of `model3ToModel4 pol` is definitionally `pol`. -/
@[simp] theorem model3ToModel4_toModel3Policy {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model3Policy I S numDays H Ξ) : (model3ToModel4 pol).toModel3Policy = pol := rfl

/-- Evaluation of `auxU` on `model3ToModel4 pol`. -/
@[simp] theorem model3ToModel4_auxU {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    (pol : Model3Policy I S numDays H Ξ) (h : Fin H) (ω : ScenarioNode Ξ (h.1 + 1) h.2)
    (i : I) (d : Fin numDays) (s : S) : ((model3ToModel4 pol).stage h ω).auxU i d s =
      |(pol.dec0.x i d s : ℝ) - ((pol.stage h ω).x i d s : ℝ)| := rfl

/-- On binary `{0, 1}` schedule assignments, the canonical lift's `auxU` lies in `{0, 1}`. -/
theorem model3ToModel4_auxU_mem {I S : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    {pol : Model3Policy I S numDays H Ξ} {h : Fin H} {ω : ScenarioNode Ξ (h.1 + 1) h.2}
    {i : I} {d : Fin numDays} {s : S}
    (hx0 : pol.dec0.x i d s ≤ 1) (hx1 : (pol.stage h ω).x i d s ≤ 1) :
    ((model3ToModel4 pol).stage h ω).auxU i d s ∈ ({0, 1} : Set ℝ) :=
  binary_abs_sub_mem hx0 hx1

/-- The canonical lift `model3ToModel4` preserves feasibility. -/
theorem model3ToModel4_feasible {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S]
    {inst : StochasticInstance I S K numDays H Ξ} {pol : Model3Policy I S numDays H Ξ}
    (hFeas : Model3Feasible inst pol) : Model4Feasible inst (model3ToModel4 pol) :=
  ⟨hFeas, fun _ _ _ _ _ _ _ => abs_sub_linearization_le.mpr le_rfl⟩

/-- The canonical lift `model3ToModel4` preserves the objective value unconditionally. -/
theorem model3ToModel4_obj {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ) (pol : Model3Policy I S numDays H Ξ) :
    model4Obj inst (model3ToModel4 pol) = model3Obj inst pol := rfl

/-- Exact equivalence of optimal objective values between Model 3 and Model 4 under stage
probability weights and non-negative adjustment penalty `0 ≤ C_A`. -/
theorem model3OptVal_eq_model4OptVal {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] [DecidableEq S] [∀ h, Fintype (Ξ h)]
    (inst : StochasticInstance I S K numDays H Ξ)
    (hp : ∀ h : Fin H, IsProbWeights (inst.pBar h)) (hCA : 0 ≤ inst.costAdjust) :
    model3OptVal inst = model4OptVal inst := by
  rw [model3OptVal_def, model4OptVal_def]
  set S3 : Set ℝ := {v : ℝ | ∃ pol, Model3Feasible inst pol ∧ model3Obj inst pol = v}
  set S4 : Set ℝ := {v : ℝ | ∃ pol, Model4Feasible inst pol ∧ model4Obj inst pol = v}
  have hSub : S3 ⊆ S4 := fun v ⟨pol, hFeas, hv⟩ =>
    ⟨model3ToModel4 pol, model3ToModel4_feasible hFeas, hv ▸ model3ToModel4_obj inst pol⟩
  have hDom : ∀ y ∈ S4, ∃ x ∈ S3, x ≤ y := fun y ⟨pol, hFeas, hy⟩ =>
    ⟨model3Obj inst pol.toModel3Policy, ⟨pol.toModel3Policy, hFeas.toModel3, rfl⟩,
      hy ▸ model4Obj_ge_model3Obj hFeas.linearization hp hCA⟩
  by_cases hNe3 : S3.Nonempty
  · have hNe4 : S4.Nonempty := hNe3.mono hSub
    by_cases hBdd3 : BddBelow S3
    · have hBdd4 : BddBelow S4 := by
        obtain ⟨m, hm⟩ := hBdd3
        exact ⟨m, fun y hy => by obtain ⟨x, hx, hxy⟩ := hDom y hy; exact (hm hx).trans hxy⟩
      refine le_antisymm ?_ (csInf_le_csInf hBdd4 hNe3 hSub)
      exact le_csInf hNe4 fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hDom y hy; exact (csInf_le hBdd3 hx).trans hxy
    · have hUnbdd4 : ¬ BddBelow S4 := fun ⟨m, hm⟩ => hBdd3 ⟨m, fun x hx => hm (hSub hx)⟩
      rw [Real.sInf_of_not_bddBelow hBdd3, Real.sInf_of_not_bddBelow hUnbdd4]
  · have hEmpty3 : S3 = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe3
    have hEmpty4 : S4 = ∅ := by
      by_contra hNe4; obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hNe4
      obtain ⟨x, hx, _⟩ := hDom y hy; rw [hEmpty3] at hx; exact hx
    rw [hEmpty3, hEmpty4]

/-! ### Necessity of `0 ≤ costAdjust` (Counterexample when `costAdjust < 0`) -/

private noncomputable def negAdjustInst :
    StochasticInstance (Fin 1) TimeSlot Unit 7 1 (fun _ => Unit) :=
  { inst0 :=
      { policyOf := fun _ => .p1, slotOf := fun s => s, prefShifts := fun _ => {.am},
        weekDays := fun _ => univ, satDays := {⟨5, by omega⟩}, sunDays := {⟨6, by omega⟩},
        maxNurses := 1, minHours := fun _ => 0, maxHours := fun _ => 56,
        minRestPerWeek := fun _ => 0, shiftHours := fun _ => 8, request := fun _ _ _ => 0,
        policyMaxSlots := fun _ => 1, maxConsecWork := fun _ => 7, maxViolations := fun _ => 0,
        maxWeekendWork := fun _ => 2, demand := fun _ _ => 0, costCoverage := 0,
        costRequest := 0, costStaffing := 0, costViolation := fun _ => 0 },
    pBar := fun _ _ => 1, stageDays := fun _ => univ, costUnder := 0, costOver := 0,
    costAdjust := -1, stageMinHours := fun _ _ => 0, stageMaxHours := fun _ _ => 56,
    stageMinRest := fun _ _ => 0, stageMaxConsecWork := fun _ _ => 7,
    stageMaxViolations := fun _ _ => 0, stageMaxWeekendWork := fun _ _ => 2,
    stageDemand := fun _ _ _ _ => 0, stageCostViolation := fun _ _ => 0 }

private def negAdjustPolicy4 (uVal : ℝ) : Model4Policy (Fin 1) TimeSlot 7 1 (fun _ => Unit) :=
  { dec0 :=
      { beta := fun _ => 0, x := fun _ _ _ => 0, y := fun _ _ => 0, qUnder := fun _ _ => 0,
        qOver := fun _ _ => 0, v := fun _ _ => 0, p1 := fun _ => 0, p2 := fun _ _ => 0,
        p3 := fun _ _ => 0, p4 := fun _ _ => 0, auxY := fun _ _ _ => 0 },
    stage := fun _ _ =>
      { n := 0, nUnder := 0, nOver := 0, beta := fun _ => 0, x := fun _ _ _ => 0,
        qUnder := fun _ _ => 0, qOver := fun _ _ => 0, v := fun _ _ => 0, p1 := fun _ => 0,
        p2 := fun _ _ => 0, p3 := fun _ _ => 0, p4 := fun _ _ => 0, auxU := fun _ _ _ => uVal } }

private theorem negAdjustPolicy4_feasible {uVal : ℝ} (hu : 0 ≤ uVal) :
    Model4Feasible negAdjustInst (negAdjustPolicy4 uVal) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, fun h ω => ?_⟩, fun h ω i d s _ _ => ?_⟩
  · refine
      { max_nurses := ?_, single_assignment := ?_, work_hours := ?_, work_policy_count := ?_,
        work_policy_slot := ?_, no_night_off_am := ?_, no_night_day := ?_, min_rest_per_week := ?_,
        max_consec_work := ?_, demand_coverage := ?_, weekend_work := ?_, undesired_off_am := ?_,
        undesired_weekend_nights := ?_, undesired_off_work_off := ?_, violation_count := ?_,
        beta_bin := ?_, x_bin := ?_, y_bin := ?_, v_bin := ?_, p2_bin := ?_, p3_bin := ?_,
        p4_bin := ?_ } <;> simp [negAdjustInst, negAdjustPolicy4]
  · intro i d s _; simp [negAdjustPolicy4]
  · refine { flow_conservation := ?_, over_staffing_le := ?_ } <;>
      · intro h ω; obtain ⟨h, hn⟩ := h; obtain rfl : h = 0 := (by omega)
        rw [prevStaffing_zero]; simp [negAdjustPolicy4]
  · refine
      { max_nurses_stage := ?_, single_assignment := ?_, work_hours := ?_,
        work_policy_slot := ?_, no_night_off_am := ?_, no_night_day := ?_, min_rest_per_week := ?_,
        max_consec_work := ?_, demand_coverage := ?_, weekend_work := ?_, undesired_off_am := ?_,
        undesired_weekend_nights := ?_, undesired_off_work_off := ?_, violation_count := ?_,
        beta_bin := ?_, x_bin := ?_, v_bin := ?_, p2_bin := ?_, p3_bin := ?_, p4_bin := ?_ } <;>
      simp [negAdjustInst, negAdjustPolicy4]
  · simp [negAdjustPolicy4, hu]

private theorem negAdjustPolicy4_obj (uVal : ℝ) :
    model4Obj negAdjustInst (negAdjustPolicy4 uVal) = -7 * uVal := by
  rw [model4Obj_def, model2Obj_def, Fin.sum_univ_one]
  change _ + ∑ ω : ScenarioNode (fun _ : Fin 1 => Unit) (0 + 1) (by omega), _ = _
  rw [Fintype.sum_eq_single (fun _ : Fin (0 + 1) => (() : Unit))
    (fun ω hne => absurd (funext fun _ => rfl) hne)]
  simp [negAdjustInst, negAdjustPolicy4, StochasticInstance.scenarioProb_def,
    Optimization.scenarioProb_apply, model4StageCost_def]

/-- Counterexample showing necessity of `0 ≤ costAdjust` (Section 3.2): when `costAdjust < 0`,
Model 4 admits feasible solutions (even with `auxU ∈ {0, 1}`) strictly below Model 3 and is
unbounded below. -/
theorem exists_model4_lt_model3_of_neg_costAdjust :
    ∃ (inst : StochasticInstance (Fin 1) TimeSlot Unit 7 1 (fun _ => Unit))
      (pol4 : Model4Policy (Fin 1) TimeSlot 7 1 (fun _ => Unit)),
      inst.costAdjust < 0 ∧ (∀ h, IsProbWeights (inst.pBar h)) ∧ Model4Feasible inst pol4 ∧
      (∀ h ω i d s, (pol4.stage h ω).auxU i d s ∈ ({0, 1} : Set ℝ)) ∧
      model4Obj inst pol4 < model3Obj inst pol4.toModel3Policy ∧
      (∀ B : ℝ, ∃ pol4' : Model4Policy (Fin 1) TimeSlot 7 1 (fun _ => Unit),
        Model4Feasible inst pol4' ∧ model4Obj inst pol4' < B) := by
  refine ⟨negAdjustInst, negAdjustPolicy4 1, by norm_num [negAdjustInst], ?_,
    negAdjustPolicy4_feasible zero_le_one, fun h ω i d s => by simp [negAdjustPolicy4], ?_, ?_⟩
  · intro h; exact ⟨fun _ => zero_le_one, by simp [negAdjustInst]⟩
  · have h3 : model3Obj negAdjustInst (negAdjustPolicy4 1).toModel3Policy = 0 := by
      rw [model3Obj_def, model2Obj_def, Fin.sum_univ_one]
      change _ + ∑ ω : ScenarioNode (fun _ : Fin 1 => Unit) (0 + 1) (by omega), _ = _
      rw [Fintype.sum_eq_single (fun _ : Fin (0 + 1) => (() : Unit))
        (fun ω hne => absurd (funext fun _ => rfl) hne)]
      simp [negAdjustInst, negAdjustPolicy4, StochasticInstance.scenarioProb_def,
        Optimization.scenarioProb_apply, model3StageCost_def]
    rw [negAdjustPolicy4_obj, h3]; norm_num
  · intro B; refine ⟨negAdjustPolicy4 (|B| + 1), negAdjustPolicy4_feasible (by positivity), ?_⟩
    rw [negAdjustPolicy4_obj]
    have hle : -B ≤ |B| := neg_le_abs B; have habs : 0 ≤ |B| := abs_nonneg B; linarith

/-! ### Non-degenerate multi-stage stochastic hospital witness -/

private abbrev stochStageDayEmb (h : Fin 2) : Fin 7 ↪ Fin 14 :=
  ⟨fun k => ⟨7 * h.1 + k.1, by omega⟩, fun a b hab => Fin.ext (by simp at hab; omega)⟩
private abbrev stochStageDays (h : Fin 2) : Finset (Fin 14) := univ.map (stochStageDayEmb h)
private abbrev stochPolicyOf (i : Fin 2) : WorkPolicy := if i = 0 then .p1 else .p2
private abbrev stochPolicyMaxSlots : WorkPolicy → ℕ | .p1 => 1 | .p2 => 2 | .p3 => 3
private abbrev stochPrefShifts (i : Fin 2) : Finset TimeSlot :=
  if i = 0 then {.am, .pm} else {.am, .pm, .night}
private abbrev stochPrefShiftsInSlot (i : Fin 2) (j : TimeSlot) : Finset TimeSlot :=
  (stochPrefShifts i).filter (fun s => s = j)
private abbrev stochSatDays : Finset (Fin 14) := {⟨5, by omega⟩, ⟨12, by omega⟩}
private abbrev stochSunDays : Finset (Fin 14) := {⟨6, by omega⟩, ⟨13, by omega⟩}
private abbrev stochShiftHoursNat : TimeSlot → ℕ | .am => 8 | .pm => 8 | .night => 10
private abbrev stochDemandNat (j : TimeSlot) (d : Fin 14) : ℕ := match j with
  | .am => if d.1 % 7 < 4 then 1 else 0 | .pm => if d.1 % 7 < 2 then 1 else 0
  | .night => if d.1 % 7 = 2 ∨ d.1 % 7 = 3 then 1 else 0
private abbrev stochStageDemandNat (h ξ : Fin 2) (j : TimeSlot) (d : Fin 14) : ℕ := match j with
  | .am => if d.1 % 7 < 4 then 1 else 0 | .pm => if d.1 % 7 < 2 then 1 else 0
  | .night => if d.1 % 7 = 2 ∨ d.1 % 7 = 3 ∨ (ξ = 1 ∧ d.1 = 7 * h.1 + 4) then 1 else 0

private noncomputable abbrev stochWitnessInst :
    StochasticInstance (Fin 2) TimeSlot (Fin 2) 14 2 (fun _ => Fin 2) :=
  { inst0 :=
      { policyOf := stochPolicyOf, slotOf := fun s => s, prefShifts := stochPrefShifts,
        weekDays := stochStageDays, satDays := stochSatDays, sunDays := stochSunDays,
        maxNurses := 2, minHours := fun _ => 64, maxHours := fun _ => 80,
        minRestPerWeek := fun _ => 2, shiftHours := fun s => (stochShiftHoursNat s : ℝ),
        request := fun _ d s => if (d.1 = 0 ∨ d.1 = 7) ∧ s = .am then 1 else 0,
        policyMaxSlots := stochPolicyMaxSlots, maxConsecWork := fun _ => 5,
        maxViolations := fun _ => 4, maxWeekendWork := fun _ => 2,
        demand := fun j d => (stochDemandNat j d : ℝ), costCoverage := 50, costRequest := 20,
        costStaffing := 100, costViolation := fun m => 10 * (m : ℝ) },
    pBar := fun _ ξ => if ξ = 0 then (3 : ℝ) / 5 else 2 / 5, stageDays := stochStageDays,
    costUnder := 120, costOver := 30, costAdjust := 15, stageMinHours := fun _ _ => 32,
    stageMaxHours := fun _ _ => 48, stageMinRest := fun _ _ => 2,
    stageMaxConsecWork := fun _ _ => 5, stageMaxViolations := fun _ _ => 4,
    stageMaxWeekendWork := fun _ _ => 2,
    stageDemand := fun h ω j d => (stochStageDemandNat h (scenarioLast ω) j d : ℝ),
    stageCostViolation := fun _ m => 10 * (m : ℝ) }

private abbrev stochWitnessDec1 : Model1Decision (Fin 2) TimeSlot 14 :=
  { beta := fun _ => 1,
    x := fun i d s => if i = 0 then if d.1 % 7 < 4 ∧ s = .am then 1 else 0
      else if (d.1 % 7 < 2 ∧ s = .pm) ∨ ((d.1 % 7 = 2 ∨ d.1 % 7 = 3) ∧ s = .night) then 1 else 0,
    y := fun i j => if i = 0 then if j = .am then 1 else 0 else if j = .pm ∨
      j = .night then 1 else 0,
    qUnder := fun _ _ => 0, qOver := fun _ _ => 0,
    v := fun i m => if i = 0 ∧ m = 1 then 1 else 0,
    p1 := fun _ => 0, p2 := fun i d => if i = 0 ∧ d.1 = 6 then 1 else 0,
    p3 := fun _ _ => 0, p4 := fun _ _ => 0 }

private abbrev stochWitnessNode (h ξ : Fin 2) : StageNodeDecision (Fin 2) TimeSlot 14 :=
  { n := 2, nUnder := 0, nOver := 0, beta := fun _ => 1,
    x := fun i d s => if i = 0 then if 7 * h.1 ≤ d.1 ∧ d.1 < 7 * h.1 + 4 ∧ s = .am then 1 else 0
      else if (7 * h.1 ≤ d.1 ∧ d.1 < 7 * h.1 + 2 ∧ s = .pm) ∨
        (7 * h.1 + 2 ≤ d.1 ∧ (d.1 < 7 * h.1 + 4 ∨ (ξ = 1 ∧ d.1 = 7 * h.1 + 4)) ∧ s = .night)
        then 1 else 0,
    qUnder := fun _ _ => 0, qOver := fun _ _ => 0, v := fun _ _ => 0, p1 := fun _ => 0,
    p2 := fun _ _ => 0, p3 := fun _ _ => 0, p4 := fun _ _ => 0 }

private abbrev stochWitnessPol3 : Model3Policy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2) :=
  { dec0 := model1ToModel2 stochWitnessDec1, stage :=
    fun h ω => stochWitnessNode h (scenarioLast ω) }

private theorem natCast_demand_eq {I S : Type*} [Fintype I] (p : I → Finset S)
    (x : I → S → ℕ) (qU qO d : ℕ) (h : (∑ i : I, ∑ s ∈ p i, x i s) + qU = d + qO) :
    (∑ i : I, ∑ s ∈ p i, (x i s : ℝ)) + (qU : ℝ) - (qO : ℝ) = (d : ℝ) := by
  have hr : ((∑ i : I, ∑ s ∈ p i, x i s + qU : ℕ) : ℝ) = ((d + qO : ℕ) : ℝ) := congrArg Nat.cast h
  simp only [Nat.cast_add, Nat.cast_sum] at hr; linarith

private theorem stochWitnessDec1_feasible :
    Model1Feasible stochWitnessInst.inst0 stochWitnessDec1 := by
  have hHours : (∀ i : Fin 2, 64 * stochWitnessDec1.beta i ≤ ∑ s ∈ stochPrefShifts i,
      ∑ d : Fin 14, stochShiftHoursNat s * stochWitnessDec1.x i d s) ∧
      (∀ i : Fin 2, ∑ s ∈ stochPrefShifts i, ∑ d : Fin 14,
        stochShiftHoursNat s * stochWitnessDec1.x i d s ≤ 80 * stochWitnessDec1.beta i) := by decide
  have hDem : ∀ (d : Fin 14) (j : TimeSlot),
      (∑ i : Fin 2, ∑ s ∈ stochPrefShiftsInSlot i j, stochWitnessDec1.x i d s) +
      stochWitnessDec1.qUnder j d = stochDemandNat j d + stochWitnessDec1.qOver j d := by decide
  refine
    { max_nurses := by decide, single_assignment := by decide, work_hours := fun i => ⟨?_, ?_⟩,
      work_policy_count := by decide, work_policy_slot := by decide, no_night_off_am := by decide,
      no_night_day := by decide, min_rest_per_week := by decide, max_consec_work := by decide,
      demand_coverage := fun d j => natCast_demand_eq _ _ _ _ _ (hDem d j),
      weekend_work := by decide, undesired_off_am := by decide,
      undesired_weekend_nights := by decide, undesired_off_work_off := by decide,
      violation_count := by decide, beta_bin := by decide, x_bin := by decide, y_bin := by decide,
      v_bin := by decide, p2_bin := by decide, p3_bin := by decide, p4_bin := by decide }
  · simpa [stochWitnessInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.1 i)
  · simpa [stochWitnessInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.2 i)

private theorem stochWitnessNode_detailed_feasible (h : Fin 2)
    (ω : ScenarioNode (fun _ => Fin 2) (h.1 + 1) h.2) :
    Model3StageDetailedFeasible stochWitnessInst (model1ToModel2 stochWitnessDec1) h
      (stochWitnessNode h (scenarioLast ω)) ω := by
  have hHours : (∀ (h' ξ' i : Fin 2), 32 * (stochWitnessNode h' ξ').beta i ≤
      ∑ s ∈ stochPrefShifts i, ∑ d ∈ stochStageDays h',
        stochShiftHoursNat s * (stochWitnessNode h' ξ').x i d s) ∧
      (∀ (h' ξ' i : Fin 2), ∑ s ∈ stochPrefShifts i, ∑ d ∈ stochStageDays h',
        stochShiftHoursNat s * (stochWitnessNode h' ξ').x i d s ≤
        48 * (stochWitnessNode h' ξ').beta i) := by decide
  have hDem : ∀ (h' ξ' : Fin 2) (d : Fin 14) (j : TimeSlot), d ∈ stochStageDays h' →
      (∑ i : Fin 2, ∑ s ∈ stochPrefShiftsInSlot i j, (stochWitnessNode h' ξ').x i d s) +
      (stochWitnessNode h' ξ').qUnder j d =
      stochStageDemandNat h' ξ' j d + (stochWitnessNode h' ξ').qOver j d := by decide
  refine
    { max_nurses_stage := by decide +revert, single_assignment := by decide +revert,
      work_hours := fun i => ⟨?_, ?_⟩, work_policy_slot := by decide +revert,
      no_night_off_am := by decide +revert, no_night_day := by decide +revert,
      min_rest_per_week := by decide +revert, max_consec_work := by decide +revert,
      demand_coverage := fun d j hmem =>
        natCast_demand_eq _ _ _ _ _ (hDem h (scenarioLast ω) d j hmem),
      weekend_work := by decide +revert, undesired_off_am := by decide +revert,
      undesired_weekend_nights := by decide +revert, undesired_off_work_off := by decide +revert,
      violation_count := by decide +revert, beta_bin := by decide +revert,
      x_bin := by decide +revert, v_bin := by decide +revert, p2_bin := by decide +revert,
      p3_bin := by decide +revert, p4_bin := by decide +revert }
  · simpa [stochWitnessInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.1 h (scenarioLast ω) i)
  · simpa [stochWitnessInst] using (Nat.cast_le (α := ℝ)).mpr (hHours.2 h (scenarioLast ω) i)

private theorem stochWitnessPol3_feasible :
    Model3Feasible stochWitnessInst stochWitnessPol3 := by
  refine ⟨model1ToModel2_feasible stochWitnessDec1_feasible, ?_,
    stochWitnessNode_detailed_feasible⟩
  refine { flow_conservation := ?_, over_staffing_le := ?_ } <;>
    · intro h ω; rcases h with ⟨_ | n, hn⟩
      · rw [prevStaffing_zero]; simp
      · obtain rfl : n = 0 := (by omega)
        rw [prevStaffing_succ]; simp

/-- Non-degenerate 2-nurse, 2-stage (`H = 2`, 7 days per stage = 14 days total), 2-realization
hospital witness satisfying joint feasibility of Models 3 and 4 with non-trivial stage probabilities
(`0.6` and `0.4`), distinct demand realizations, positive adjustment penalty, active schedule
adjustments, and matching objectives and optimal values. -/
theorem exists_nondegenerate_model3_model4_feasible :
    ∃ (inst : StochasticInstance (Fin 2) TimeSlot (Fin 2) 14 2 (fun _ => Fin 2))
      (pol3 : Model3Policy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2))
      (pol4 : Model4Policy (Fin 2) TimeSlot 14 2 (fun _ => Fin 2)),
      (∀ h, IsProbWeights (inst.pBar h)) ∧ Model3Feasible inst pol3 ∧ Model4Feasible inst pol4 ∧
      IsPreRealizationAggPolicy pol3.stage ∧ 0 < inst.costAdjust ∧
      (∃ h ω₁ ω₂ j d, d ∈ inst.stageDays h ∧
        inst.stageDemand h ω₁ j d ≠ inst.stageDemand h ω₂ j d) ∧
      (∃ h ω i d s, d ∈ inst.stageDays h ∧ s ∈ inst.inst0.prefShifts i ∧
        (pol3.dec0.x i d s : ℝ) ≠ ((pol3.stage h ω).x i d s : ℝ)) ∧
      model4Obj inst pol4 = model3Obj inst pol3 ∧ model3OptVal inst = model4OptVal inst := by
  have hp : ∀ h : Fin 2, IsProbWeights (stochWitnessInst.pBar h) := by
    intro h; refine ⟨fun ξ => ?_, ?_⟩
    · fin_cases ξ <;> norm_num
    · rw [Fin.sum_univ_two]; norm_num
  have hPre : IsPreRealizationAggPolicy stochWitnessPol3.stage := by intro h ω₁ ω₂ _; simp
  let ωLow : ScenarioNode (fun _ : Fin 2 => Fin 2) 1 (by omega) := fun _ => 0
  let ωHigh : ScenarioNode (fun _ : Fin 2 => Fin 2) 1 (by omega) := fun _ => 1
  have hDay4 : (⟨4, by omega⟩ : Fin 14) ∈ stochStageDays ⟨0, by omega⟩ := by decide
  have hDem : ∃ h ω₁ ω₂ j d, d ∈ stochWitnessInst.stageDays h ∧
      stochWitnessInst.stageDemand h ω₁ j d ≠ stochWitnessInst.stageDemand h ω₂ j d :=
    ⟨⟨0, by omega⟩, ωLow, ωHigh, .night, ⟨4, by omega⟩, hDay4,
      by norm_num [ωLow, ωHigh, Optimization.scenarioLast_apply]⟩
  have hAdj : ∃ h ω i d s, d ∈ stochWitnessInst.stageDays h ∧
      s ∈ stochWitnessInst.inst0.prefShifts i ∧
      (stochWitnessPol3.dec0.x i d s : ℝ) ≠ ((stochWitnessPol3.stage h ω).x i d s : ℝ) := by
    refine ⟨⟨0, by omega⟩, ωHigh, 1, ⟨4, by omega⟩, .night, hDay4, by decide, ?_⟩
    change ((model1ToModel2 stochWitnessDec1).toModel1Decision.x 1 ⟨4, _⟩ .night : ℝ) ≠
      ((stochWitnessNode ⟨0, _⟩ (scenarioLast ωHigh)).x 1 ⟨4, _⟩ .night : ℝ)
    rw [model1ToModel2_toModel1Decision]
    norm_num [ωHigh, Optimization.scenarioLast_apply]
  exact ⟨stochWitnessInst, stochWitnessPol3, model3ToModel4 stochWitnessPol3,
    hp, stochWitnessPol3_feasible, model3ToModel4_feasible stochWitnessPol3_feasible,
    hPre, by norm_num, hDem, hAdj, model3ToModel4_obj stochWitnessInst stochWitnessPol3,
    model3OptVal_eq_model4OptVal stochWitnessInst hp (by norm_num)⟩

end Papers.arxiv_2505_22124
