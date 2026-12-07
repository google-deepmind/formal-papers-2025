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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic Nurse Staffing and Scheduling Models (Models 1 & 2)

This module formalizes Section 3.1, Appendix B, Appendix C (Model 1: Deterministic Model), and
Appendix D (Model 2: Linearization of the Deterministic Model) of Si Zhang, Paul Mingzheng Tang,
and Hoong Chuin Lau, *A Nurse Staffing and Scheduling Problem with Bounded Flexibility and Demand
Uncertainty* (`arXiv:2505.22124v2`).

## Main definitions
* `TimeSlot` and `WorkPolicy`: discrete time slots (`AM`, `PM`, `N`) and contractual work policies
  (`p_1`, `p_2`, `p_3`).
* `DeterministicInstance`: all sets, subsets, and parameters of the deterministic nurse staffing
  and scheduling problem (Appendix B).
* `Model1Decision` and `Model2Decision`: integer/binary decision vectors for Models 1 and 2.
* `Model1Feasible`, `Model2Linearization`, `Model2Feasible`: full hard and soft constraints
  (Equations `model1-num of nurses2` through `model1-variable domain_p3`, and
  `model2-linearizations`).
* `model1Obj`, `model2Obj`, `model1OptVal`, `model2OptVal`: objectives and optimal values.

## Main results
* `binary_request_linearization_iff`: exact equivalence of the McCormick/Fortet binary
  linearization constraints with `y = (1 - x) * β` for `β, x ∈ {0, 1}`.
* `model2Feasible_auxY_eq` and `model2Obj_eq_model1Obj`: every Model 2 feasible solution agrees
  pointwise on the linearized request term and has identical objective value to Model 1.
* `model1ToModel2_feasible` and `model1OptVal_eq_model2OptVal`: exact equivalence between Model 1
  and Model 2 without any sign restriction on the request penalty.
* `exists_nondegenerate_model1_model2_feasible`: concrete 2-nurse, 7-day, 3-shift hospital witness
  with active staffing, distinct policies, non-zero demand, and non-zero requests.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_22124

open scoped BigOperators

/-! ### Core domain types -/

/-- The three daily time slots `J = {AM, PM, N}` (Section 3.1 and Appendix A). -/
inductive TimeSlot : Type
  | am
  | pm
  | night
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `TimeSlot`. -/
instance instFintypeTimeSlot : Fintype TimeSlot where
  elems := {.am, .pm, .night}
  complete x := by cases x <;> simp

/-- Explicit enumeration of `Finset.univ` for `TimeSlot`. -/
theorem TimeSlot.univ_eq : (Finset.univ : Finset TimeSlot) = {.am, .pm, .night} := rfl

/-- `TimeSlot` has cardinality `3`. -/
@[simp]
theorem TimeSlot.card_eq : Fintype.card TimeSlot = 3 := rfl

/-- Expanding a sum over `TimeSlot`. -/
@[simp]
theorem TimeSlot.sum_univ {M : Type*} [AddCommMonoid M] (f : TimeSlot → M) :
    ∑ j : TimeSlot, f j = f .am + f .pm + f .night := by
  change ∑ j ∈ ({.am, .pm, .night} : Finset TimeSlot), f j = _
  simp [add_assoc]

/-- The three contractual work policies `P = {p_1, p_2, p_3}` (Section 3.1 and Appendix B). -/
inductive WorkPolicy : Type
  | p1
  | p2
  | p3
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `WorkPolicy`. -/
instance instFintypeWorkPolicy : Fintype WorkPolicy where
  elems := {.p1, .p2, .p3}
  complete x := by cases x <;> simp

/-- Explicit enumeration of `Finset.univ` for `WorkPolicy`. -/
theorem WorkPolicy.univ_eq : (Finset.univ : Finset WorkPolicy) = {.p1, .p2, .p3} := rfl

/-- `WorkPolicy` has cardinality `3`. -/
@[simp]
theorem WorkPolicy.card_eq : Fintype.card WorkPolicy = 3 := rfl

/-- Expanding a sum over `WorkPolicy`. -/
@[simp]
theorem WorkPolicy.sum_univ {M : Type*} [AddCommMonoid M] (f : WorkPolicy → M) :
    ∑ p : WorkPolicy, f p = f .p1 + f .p2 + f .p3 := by
  change ∑ p ∈ ({.p1, .p2, .p3} : Finset WorkPolicy), f p = _
  simp [add_assoc]

/-! ### Horizon indexing helpers -/

/-- Days in `Fin numDays` excluding the last `t` days (`D \ D_t^L` in Appendix B). -/
def daysExcludingLast (numDays t : ℕ) : Finset (Fin numDays) :=
  Finset.univ.filter (fun d : Fin numDays => d.1 + t < numDays)

/-- Definitional equation for `daysExcludingLast`. -/
theorem daysExcludingLast_def (numDays t : ℕ) :
    daysExcludingLast numDays t =
      Finset.univ.filter (fun d : Fin numDays => d.1 + t < numDays) := rfl

/-- Membership characterization for `daysExcludingLast`. -/
@[simp]
theorem mem_daysExcludingLast {numDays t : ℕ} {d : Fin numDays} :
    d ∈ daysExcludingLast numDays t ↔ d.1 + t < numDays := by
  simp [daysExcludingLast_def]

/-! ### Deterministic instance and decision variables -/

/-- Full specification of a deterministic nurse staffing and scheduling instance (Appendix B). -/
structure DeterministicInstance (I S K : Type*) (numDays : ℕ) where
  /-- Contractual work policy of each nurse (`i ∈ I_p`). -/
  policyOf : I → WorkPolicy
  /-- Unique time slot to which each shift belongs (`s ∈ S_j`). -/
  slotOf : S → TimeSlot
  /-- Subset of preferred shifts of nurse `i` (`S_i ⊆ S`). -/
  prefShifts : I → Finset S
  /-- Subset of days belonging to week `k` (`D_k`). -/
  weekDays : K → Finset (Fin numDays)
  /-- Subset of Saturdays in the planning horizon (`D_Sat`). -/
  satDays : Finset (Fin numDays)
  /-- Subset of Sundays in the planning horizon (`D_Sun`). -/
  sunDays : Finset (Fin numDays)
  /-- Total number of available nurses (`N`). -/
  maxNurses : ℕ
  /-- Minimum effective work hours across the horizon for nurse `i` (`T_i^min`). -/
  minHours : I → ℝ
  /-- Maximum effective work hours across the horizon for nurse `i` (`T_i^max`). -/
  maxHours : I → ℝ
  /-- Minimum non-working days per week for nurse `i` (`E_i`). -/
  minRestPerWeek : I → ℕ
  /-- Effective work hours for shift `s` (`L_s`). -/
  shiftHours : S → ℝ
  /-- Request indicator (`R_i^{d,s}`: `1` if nurse `i` requests shift `s` on day `d`). -/
  request : I → Fin numDays → S → ℝ
  /-- Maximum number of distinct time slots allowed by work policy `p` (`W_p`). -/
  policyMaxSlots : WorkPolicy → ℕ
  /-- Maximum consecutive working days for nurse `i` (`F_i`). -/
  maxConsecWork : I → ℕ
  /-- Maximum total soft violations counted for nurse `i` (`V_i`). -/
  maxViolations : I → ℕ
  /-- Maximum working weekend days for nurse `i` (`M_i`). -/
  maxWeekendWork : I → ℕ
  /-- Patient demand (number of nurses needed) for slot `j` on day `d` (`Q_j^d`). -/
  demand : TimeSlot → Fin numDays → ℝ
  /-- Penalty per unit of demand-supply mismatch (`C_C`). -/
  costCoverage : ℝ
  /-- Penalty per rejected nurse request (`C_R`). -/
  costRequest : ℝ
  /-- Cost of scheduling one nurse over the planning horizon (`C_S`). -/
  costStaffing : ℝ
  /-- Penalty for accumulating `m` total soft violations (`C_m`). -/
  costViolation : ℕ → ℝ

/-- Preferred shifts of nurse `i` belonging to time slot `j` (`S_i ∩ S_j`). -/
def DeterministicInstance.prefShiftsInSlot {I S K : Type*} {numDays : ℕ}
    (inst : DeterministicInstance I S K numDays) (i : I) (j : TimeSlot) : Finset S :=
  (inst.prefShifts i).filter (fun s => inst.slotOf s = j)

/-- Definitional equation for `DeterministicInstance.prefShiftsInSlot`. -/
theorem DeterministicInstance.prefShiftsInSlot_def {I S K : Type*} {numDays : ℕ}
    (inst : DeterministicInstance I S K numDays) (i : I) (j : TimeSlot) :
    inst.prefShiftsInSlot i j = (inst.prefShifts i).filter (fun s => inst.slotOf s = j) := rfl

/-- Membership characterization for `DeterministicInstance.prefShiftsInSlot`. -/
@[simp]
theorem DeterministicInstance.mem_prefShiftsInSlot {I S K : Type*} {numDays : ℕ}
    {inst : DeterministicInstance I S K numDays} {i : I} {j : TimeSlot} {s : S} :
    s ∈ inst.prefShiftsInSlot i j ↔ s ∈ inst.prefShifts i ∧ inst.slotOf s = j := by
  simp [DeterministicInstance.prefShiftsInSlot_def]

/-- Subset of nurses with contractual work policy `p` (`I_p`). -/
def DeterministicInstance.nursesOfPolicy {I S K : Type*} {numDays : ℕ} [Fintype I]
    (inst : DeterministicInstance I S K numDays) (p : WorkPolicy) : Finset I :=
  Finset.univ.filter (fun i => inst.policyOf i = p)

/-- Membership characterization for `DeterministicInstance.nursesOfPolicy`. -/
@[simp]
theorem DeterministicInstance.mem_nursesOfPolicy {I S K : Type*} {numDays : ℕ} [Fintype I]
    {inst : DeterministicInstance I S K numDays} {p : WorkPolicy} {i : I} :
    i ∈ inst.nursesOfPolicy p ↔ inst.policyOf i = p := by
  simp [DeterministicInstance.nursesOfPolicy]

/-- Decision variables of Model 1 (Appendix B and Appendix C). Non-negative integer domains
`Z^+` are encoded directly by `ℕ`, while binary `{0, 1}` domains are enforced via `≤ 1`. -/
structure Model1Decision (I S : Type*) (numDays : ℕ) where
  /-- Nurse staffing indicator (`β_i ∈ {0, 1}`). -/
  beta : I → ℕ
  /-- Shift assignment indicator (`x_i^{d,s} ∈ {0, 1}`). -/
  x : I → Fin numDays → S → ℕ
  /-- Time slot activation indicator (`y_i^j ∈ {0, 1}`). -/
  y : I → TimeSlot → ℕ
  /-- Under-supplied demand slack (`\bar{q}_j^d ∈ Z^+`). -/
  qUnder : TimeSlot → Fin numDays → ℕ
  /-- Over-supplied demand slack (`\tilde{q}_j^d ∈ Z^+`). -/
  qOver : TimeSlot → Fin numDays → ℕ
  /-- Violation count indicator (`v_i^m ∈ {0, 1}`). -/
  v : I → ℕ → ℕ
  /-- Excess working weekend days (`p_{1,i} ∈ Z^+`). -/
  p1 : I → ℕ
  /-- Undesired `NW-AM` pattern indicator (`p_{2,i}^d ∈ {0, 1}`). -/
  p2 : I → Fin numDays → ℕ
  /-- Undesired weekend `N-N` pattern indicator (`p_{3,i}^d ∈ {0, 1}`). -/
  p3 : I → Fin numDays → ℕ
  /-- Undesired `NW-W-NW` pattern indicator (`p_{4,i}^d ∈ {0, 1}`). -/
  p4 : I → Fin numDays → ℕ

/-- Decision variables of Model 2 (Appendix D), extending Model 1 with the auxiliary binary
variable `Y_i^{d,s}` linearizing `(1 - x_i^{d,s}) β_i`. -/
structure Model2Decision (I S : Type*) (numDays : ℕ) extends Model1Decision I S numDays where
  /-- Auxiliary binary linearization variable (`Y_i^{d,s} ∈ {0, 1}`). -/
  auxY : I → Fin numDays → S → ℕ

/-! ### Model 1 & Model 2 feasibility constraints -/

/-- Complete constraint system of Model 1 (Appendix C, Equations `model1-num of nurses2` through
`model1-variable domain_p3`). All subtracted inequalities are written over `ℤ` or `ℝ` to avoid
natural-number truncation. -/
structure Model1Feasible {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) (dec : Model1Decision I S numDays) : Prop where
  /-- Total number of scheduled nurses is at most `N`. -/
  max_nurses :
    ∑ i : I, dec.beta i ≤ inst.maxNurses
  /-- Single shift assignment per nurse per day (`≤ β_i`). -/
  single_assignment :
    ∀ (i : I) (d : Fin numDays), ∑ s ∈ inst.prefShifts i, dec.x i d s ≤ dec.beta i
  /-- Total effective work hours within `[T_i^min β_i, T_i^max β_i]`. -/
  work_hours :
    ∀ i : I,
      inst.minHours i * (dec.beta i : ℝ) ≤
        ∑ s ∈ inst.prefShifts i, ∑ d : Fin numDays, inst.shiftHours s * (dec.x i d s : ℝ) ∧
      ∑ s ∈ inst.prefShifts i, ∑ d : Fin numDays, inst.shiftHours s * (dec.x i d s : ℝ) ≤
        inst.maxHours i * (dec.beta i : ℝ)
  /-- Work policy limit on the number of distinct time slots (`≤ W_p`). -/
  work_policy_count :
    ∀ i : I, ∑ j : TimeSlot, dec.y i j ≤ inst.policyMaxSlots (inst.policyOf i)
  /-- Slot activation linking `x_i^{d,s}` to `y_i^j`. -/
  work_policy_slot :
    ∀ (i : I) (d : Fin numDays) (j : TimeSlot),
      ∑ s ∈ inst.prefShiftsInSlot i j, dec.x i d s ≤ dec.y i j
  /-- Forbidden three-day pattern `N-NW-AM`. -/
  no_night_off_am :
    ∀ (i : I) (d : Fin numDays) (hd : d.1 + 2 < numDays),
      ((1 : ℤ) - ∑ s ∈ inst.prefShiftsInSlot i .night, (dec.x i d s : ℤ)) +
      (∑ s ∈ inst.prefShifts i, (dec.x i ⟨d.1 + 1, by omega⟩ s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.prefShiftsInSlot i .am, (dec.x i ⟨d.1 + 2, hd⟩ s : ℤ)) ≥
      (dec.beta i : ℤ)
  /-- Forbidden two-day pattern `N-(AM or PM)`. -/
  no_night_day :
    ∀ (i : I) (d : Fin numDays) (hd : d.1 + 1 < numDays),
      (∑ s ∈ inst.prefShiftsInSlot i .night, dec.x i d s) +
      (∑ s ∈ (inst.prefShifts i).filter (fun s => inst.slotOf s = .am ∨ inst.slotOf s = .pm),
        dec.x i ⟨d.1 + 1, hd⟩ s) ≤ dec.beta i
  /-- Minimum non-working days per week (`7 - workingDays ≥ E_i β_i`). -/
  min_rest_per_week :
    ∀ (i : I) (k : K),
      (7 : ℤ) - ∑ d ∈ inst.weekDays k, ∑ s ∈ inst.prefShifts i, (dec.x i d s : ℤ) ≥
      (inst.minRestPerWeek i : ℤ) * (dec.beta i : ℤ)
  /-- Maximum consecutive working days (`F_i`). -/
  max_consec_work :
    ∀ (i : I) (d' : Fin numDays) (hd : d'.1 + inst.maxConsecWork i < numDays),
      ∑ t : Fin (inst.maxConsecWork i + 1),
        ∑ s ∈ inst.prefShifts i, dec.x i ⟨d'.1 + t.1, by omega⟩ s ≤
      inst.maxConsecWork i * dec.beta i
  /-- Demand coverage balance equation with under- and over-supply slacks. -/
  demand_coverage :
    ∀ (d : Fin numDays) (j : TimeSlot),
      (∑ i : I, ∑ s ∈ inst.prefShiftsInSlot i j, (dec.x i d s : ℝ)) +
      (dec.qUnder j d : ℝ) - (dec.qOver j d : ℝ) = inst.demand j d
  /-- Soft rule: maximum working weekend days with excess counted by `p_{1,i}`. -/
  weekend_work :
    ∀ i : I,
      (∑ d ∈ inst.satDays ∪ inst.sunDays, ∑ s ∈ inst.prefShifts i, (dec.x i d s : ℤ)) -
      (dec.p1 i : ℤ) ≤ (inst.maxWeekendWork i : ℤ) * (dec.beta i : ℤ)
  /-- Soft rule: undesired `NW-AM` pattern counted by `p_{2,i}^d`. -/
  undesired_off_am :
    ∀ (i : I) (d : Fin numDays) (hd : d.1 + 1 < numDays),
      (∑ s ∈ inst.prefShifts i, (dec.x i d s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.prefShiftsInSlot i .am, (dec.x i ⟨d.1 + 1, hd⟩ s : ℤ)) +
      (dec.p2 i d : ℤ) ≥ (dec.beta i : ℤ)
  /-- Soft rule: undesired `N-N` pattern on weekends counted by `p_{3,i}^d`. -/
  undesired_weekend_nights :
    ∀ (i : I) (d : Fin numDays), d ∈ inst.satDays → (hd : d.1 + 1 < numDays) →
      ((1 : ℤ) - ∑ s ∈ inst.prefShiftsInSlot i .night, (dec.x i d s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.prefShiftsInSlot i .night, (dec.x i ⟨d.1 + 1, hd⟩ s : ℤ)) +
      (dec.p3 i d : ℤ) ≥ (dec.beta i : ℤ)
  /-- Soft rule: undesired `NW-W-NW` pattern counted by `p_{4,i}^d`. -/
  undesired_off_work_off :
    ∀ (i : I) (d : Fin numDays) (hd : d.1 + 2 < numDays),
      (∑ s ∈ inst.prefShifts i, (dec.x i d s : ℤ)) +
      ((1 : ℤ) - ∑ s ∈ inst.prefShifts i, (dec.x i ⟨d.1 + 1, by omega⟩ s : ℤ)) +
      (∑ s ∈ inst.prefShifts i, (dec.x i ⟨d.1 + 2, hd⟩ s : ℤ)) +
      (dec.p4 i d : ℤ) ≥ (dec.beta i : ℤ)
  /-- Total soft violation tally equation. -/
  violation_count :
    ∀ i : I,
      ∑ m ∈ Finset.Icc 1 (inst.maxViolations i), m * dec.v i m =
      dec.p1 i +
      ∑ d ∈ daysExcludingLast numDays 1, dec.p2 i d +
      ∑ d ∈ inst.satDays, dec.p3 i d +
      ∑ d ∈ daysExcludingLast numDays 2, dec.p4 i d
  /-- Binary domain for `β_i`. -/
  beta_bin : ∀ i : I, dec.beta i ≤ 1
  /-- Binary domain for `x_i^{d,s}` on preferred shifts `s ∈ S_i`. -/
  x_bin : ∀ (i : I) (d : Fin numDays) (s : S), s ∈ inst.prefShifts i → dec.x i d s ≤ 1
  /-- Binary domain for `y_i^j`. -/
  y_bin : ∀ (i : I) (j : TimeSlot), dec.y i j ≤ 1
  /-- Binary domain for `v_i^m` on `m ∈ [0, V_i]`. -/
  v_bin : ∀ (i : I) (m : ℕ), m ≤ inst.maxViolations i → dec.v i m ≤ 1
  /-- Binary domain for `p_{2,i}^d` on `D \ D_1^L`. -/
  p2_bin : ∀ (i : I) (d : Fin numDays), d ∈ daysExcludingLast numDays 1 → dec.p2 i d ≤ 1
  /-- Binary domain for `p_{3,i}^d` on `D_Sat`. -/
  p3_bin : ∀ (i : I) (d : Fin numDays), d ∈ inst.satDays → dec.p3 i d ≤ 1
  /-- Binary domain for `p_{4,i}^d` on `D \ D_2^L`. -/
  p4_bin : ∀ (i : I) (d : Fin numDays), d ∈ daysExcludingLast numDays 2 → dec.p4 i d ≤ 1

/-- Linearization constraints of Model 2 (Appendix D, Equation `model2-linearizations`). -/
def Model2Linearization {I S K : Type*} {numDays : ℕ}
    (inst : DeterministicInstance I S K numDays) (dec : Model2Decision I S numDays) : Prop :=
  ∀ (i : I) (d : Fin numDays) (s : S), s ∈ inst.prefShifts i →
    dec.auxY i d s ≤ 1 ∧
    (dec.auxY i d s : ℤ) ≤ 1 - (dec.x i d s : ℤ) ∧
    dec.auxY i d s ≤ dec.beta i ∧
    (dec.beta i : ℤ) - (dec.x i d s : ℤ) ≤ (dec.auxY i d s : ℤ)

/-- Unfolding characterization of `Model2Linearization`. -/
@[simp]
theorem model2Linearization_iff {I S K : Type*} {numDays : ℕ}
    {inst : DeterministicInstance I S K numDays} {dec : Model2Decision I S numDays} :
    Model2Linearization inst dec ↔
      ∀ (i : I) (d : Fin numDays) (s : S), s ∈ inst.prefShifts i →
        dec.auxY i d s ≤ 1 ∧
        (dec.auxY i d s : ℤ) ≤ 1 - (dec.x i d s : ℤ) ∧
        dec.auxY i d s ≤ dec.beta i ∧
        (dec.beta i : ℤ) - (dec.x i d s : ℤ) ≤ (dec.auxY i d s : ℤ) :=
  Iff.rfl

/-- Complete feasibility predicate of Model 2 (Appendix D, Equations `model2-linearizations` and
`model2-others`). -/
def Model2Feasible {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) (dec : Model2Decision I S numDays) : Prop :=
  Model1Feasible inst dec.toModel1Decision ∧ Model2Linearization inst dec

/-- Unfolding characterization of `Model2Feasible`. -/
@[simp]
theorem model2Feasible_iff {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    {inst : DeterministicInstance I S K numDays} {dec : Model2Decision I S numDays} :
    Model2Feasible inst dec ↔
      Model1Feasible inst dec.toModel1Decision ∧ Model2Linearization inst dec :=
  Iff.rfl

/-- Work policy count written explicitly over `p : WorkPolicy` and `i ∈ inst.nursesOfPolicy p`. -/
theorem Model1Feasible.work_policy_count_mem {I S K : Type*} {numDays : ℕ}
    [Fintype I] [DecidableEq S] {inst : DeterministicInstance I S K numDays}
    {dec : Model1Decision I S numDays} (h : Model1Feasible inst dec)
    (p : WorkPolicy) {i : I} (hi : i ∈ inst.nursesOfPolicy p) :
    ∑ j : TimeSlot, dec.y i j ≤ inst.policyMaxSlots p := by
  rw [DeterministicInstance.mem_nursesOfPolicy] at hi
  simpa [hi] using h.work_policy_count i

/-- An unscheduled nurse (`β_i = 0`) has no preferred shift assigned on any day. -/
theorem Model1Feasible.x_eq_zero_of_beta_eq_zero {I S K : Type*} {numDays : ℕ}
    [Fintype I] [DecidableEq S] {inst : DeterministicInstance I S K numDays}
    {dec : Model1Decision I S numDays} (h : Model1Feasible inst dec)
    {i : I} (hβ : dec.beta i = 0) (d : Fin numDays) {s : S} (hs : s ∈ inst.prefShifts i) :
    dec.x i d s = 0 := by
  have hsum : ∑ s' ∈ inst.prefShifts i, dec.x i d s' = 0 := by
    have hle := h.single_assignment i d
    omega
  exact (Finset.sum_eq_zero_iff.mp hsum) s hs

/-! ### Objectives and optimal values -/

/-- Nonlinear objective `U_1(χ)` of Model 1 (Appendix C, Equation `model1-obj`). -/
def model1Obj {I S K : Type*} {numDays : ℕ} [Fintype I]
    (inst : DeterministicInstance I S K numDays) (dec : Model1Decision I S numDays) : ℝ :=
  inst.costStaffing * ∑ i : I, (dec.beta i : ℝ) +
  inst.costCoverage * ∑ j : TimeSlot, ∑ d : Fin numDays,
    ((dec.qUnder j d : ℝ) + (dec.qOver j d : ℝ)) +
  inst.costRequest * ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst.prefShifts i,
    inst.request i d s * (1 - (dec.x i d s : ℝ)) * (dec.beta i : ℝ) +
  ∑ i : I, ∑ m ∈ Finset.Icc 1 (inst.maxViolations i),
    inst.costViolation m * (dec.v i m : ℝ)

/-- Definitional equation for `model1Obj`. -/
theorem model1Obj_def {I S K : Type*} {numDays : ℕ} [Fintype I]
    (inst : DeterministicInstance I S K numDays) (dec : Model1Decision I S numDays) :
    model1Obj inst dec =
      inst.costStaffing * ∑ i : I, (dec.beta i : ℝ) +
      inst.costCoverage * ∑ j : TimeSlot, ∑ d : Fin numDays,
        ((dec.qUnder j d : ℝ) + (dec.qOver j d : ℝ)) +
      inst.costRequest * ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst.prefShifts i,
        inst.request i d s * (1 - (dec.x i d s : ℝ)) * (dec.beta i : ℝ) +
      ∑ i : I, ∑ m ∈ Finset.Icc 1 (inst.maxViolations i),
        inst.costViolation m * (dec.v i m : ℝ) := rfl

/-- Linearized objective `U_2(χ)` of Model 2 (Appendix D, Equation `model2-obj`). -/
def model2Obj {I S K : Type*} {numDays : ℕ} [Fintype I]
    (inst : DeterministicInstance I S K numDays) (dec : Model2Decision I S numDays) : ℝ :=
  inst.costStaffing * ∑ i : I, (dec.beta i : ℝ) +
  inst.costCoverage * ∑ j : TimeSlot, ∑ d : Fin numDays,
    ((dec.qUnder j d : ℝ) + (dec.qOver j d : ℝ)) +
  inst.costRequest * ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst.prefShifts i,
    inst.request i d s * (dec.auxY i d s : ℝ) +
  ∑ i : I, ∑ m ∈ Finset.Icc 1 (inst.maxViolations i),
    inst.costViolation m * (dec.v i m : ℝ)

/-- Definitional equation for `model2Obj`. -/
theorem model2Obj_def {I S K : Type*} {numDays : ℕ} [Fintype I]
    (inst : DeterministicInstance I S K numDays) (dec : Model2Decision I S numDays) :
    model2Obj inst dec =
      inst.costStaffing * ∑ i : I, (dec.beta i : ℝ) +
      inst.costCoverage * ∑ j : TimeSlot, ∑ d : Fin numDays,
        ((dec.qUnder j d : ℝ) + (dec.qOver j d : ℝ)) +
      inst.costRequest * ∑ i : I, ∑ d : Fin numDays, ∑ s ∈ inst.prefShifts i,
        inst.request i d s * (dec.auxY i d s : ℝ) +
      ∑ i : I, ∑ m ∈ Finset.Icc 1 (inst.maxViolations i),
        inst.costViolation m * (dec.v i m : ℝ) := rfl

/-- Optimal objective value of Model 1 via `sInf` over feasible objective values. -/
noncomputable def model1OptVal {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) : ℝ :=
  sInf {v : ℝ | ∃ dec, Model1Feasible inst dec ∧ model1Obj inst dec = v}

/-- Definitional equation for `model1OptVal`. -/
theorem model1OptVal_def {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) :
    model1OptVal inst =
      sInf {v : ℝ | ∃ dec, Model1Feasible inst dec ∧ model1Obj inst dec = v} := rfl

/-- Optimal objective value of Model 2 via `sInf` over feasible objective values. -/
noncomputable def model2OptVal {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) : ℝ :=
  sInf {v : ℝ | ∃ dec, Model2Feasible inst dec ∧ model2Obj inst dec = v}

/-- Definitional equation for `model2OptVal`. -/
theorem model2OptVal_def {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) :
    model2OptVal inst =
      sInf {v : ℝ | ∃ dec, Model2Feasible inst dec ∧ model2Obj inst dec = v} := rfl

/-! ### Exact equivalence between Model 1 and Model 2 -/

/-- Exact binary linearization of `(1 - x) β` for `β, x ∈ {0, 1}`. -/
theorem binary_request_linearization_iff {β x y : ℕ} (hβ : β ≤ 1) (hx : x ≤ 1) :
    (y ≤ 1 ∧ (y : ℤ) ≤ 1 - (x : ℤ) ∧ y ≤ β ∧ (β : ℤ) - (x : ℤ) ≤ (y : ℤ)) ↔
      y = (1 - x) * β := by
  rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl <;>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    omega

/-- Cast identity connecting the natural-number product `(1 - x) * β` to the real-number product
`(1 - x) * β` when `x ≤ 1`. -/
private theorem nat_one_sub_mul_cast_real {β x : ℕ} (hx : x ≤ 1) :
    (((1 - x) * β : ℕ) : ℝ) = (1 - (x : ℝ)) * (β : ℝ) := by
  have hx' : x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl <;> simp

/-- Every Model 2 feasible solution uniquely determines `Y_i^{d,s} = (1 - x_i^{d,s}) β_i` on
preferred shifts `s ∈ S_i`. -/
theorem model2Feasible_auxY_eq {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    {inst : DeterministicInstance I S K numDays} {dec : Model2Decision I S numDays}
    (h : Model2Feasible inst dec) {i : I} {d : Fin numDays} {s : S}
    (hs : s ∈ inst.prefShifts i) :
    dec.auxY i d s = (1 - dec.x i d s) * dec.beta i := by
  exact (binary_request_linearization_iff (h.1.beta_bin i) (h.1.x_bin i d s hs)).mp (h.2 i d s hs)

/-- For every Model 2 feasible solution, the linearized objective `U_2` equals the nonlinear
objective `U_1` of the underlying Model 1 decision. -/
theorem model2Obj_eq_model1Obj {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    {inst : DeterministicInstance I S K numDays} {dec : Model2Decision I S numDays}
    (h : Model2Feasible inst dec) :
    model2Obj inst dec = model1Obj inst dec.toModel1Decision := by
  rw [model2Obj_def, model1Obj_def]
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro s hs
  rw [model2Feasible_auxY_eq h hs, nat_one_sub_mul_cast_real (h.1.x_bin i d s hs), mul_assoc]

/-- Canonical lift of a Model 1 decision vector to a Model 2 decision vector by setting
`Y_i^{d,s} = (1 - x_i^{d,s}) β_i`. -/
def model1ToModel2 {I S : Type*} {numDays : ℕ}
    (dec : Model1Decision I S numDays) : Model2Decision I S numDays where
  toModel1Decision := dec
  auxY i d s := (1 - dec.x i d s) * dec.beta i

/-- Underlying Model 1 decision of `model1ToModel2`. -/
@[simp]
theorem model1ToModel2_toModel1Decision {I S : Type*} {numDays : ℕ}
    (dec : Model1Decision I S numDays) :
    (model1ToModel2 dec).toModel1Decision = dec := rfl

/-- Auxiliary linearization variable of `model1ToModel2`. -/
@[simp]
theorem model1ToModel2_auxY {I S : Type*} {numDays : ℕ}
    (dec : Model1Decision I S numDays) (i : I) (d : Fin numDays) (s : S) :
    (model1ToModel2 dec).auxY i d s = (1 - dec.x i d s) * dec.beta i := rfl

/-- The canonical lift `model1ToModel2` preserves feasibility. -/
theorem model1ToModel2_feasible {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    {inst : DeterministicInstance I S K numDays} {dec : Model1Decision I S numDays}
    (h : Model1Feasible inst dec) :
    Model2Feasible inst (model1ToModel2 dec) := by
  refine ⟨h, fun i d s hs => ?_⟩
  exact (binary_request_linearization_iff (h.beta_bin i) (h.x_bin i d s hs)).mpr rfl

/-- The canonical lift `model1ToModel2` preserves the objective value on feasible decisions. -/
theorem model1ToModel2_obj {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    {inst : DeterministicInstance I S K numDays} {dec : Model1Decision I S numDays}
    (h : Model1Feasible inst dec) :
    model2Obj inst (model1ToModel2 dec) = model1Obj inst dec :=
  model2Obj_eq_model1Obj (model1ToModel2_feasible h)

/-- Models 1 and 2 have identical sets of feasible objective values. -/
theorem model1_feasibleObjSet_eq_model2 {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) :
    {v : ℝ | ∃ dec, Model1Feasible inst dec ∧ model1Obj inst dec = v} =
      {v : ℝ | ∃ dec, Model2Feasible inst dec ∧ model2Obj inst dec = v} := by
  ext v
  constructor
  · rintro ⟨dec, hfeas, rfl⟩
    exact ⟨model1ToModel2 dec, model1ToModel2_feasible hfeas, model1ToModel2_obj hfeas⟩
  · rintro ⟨dec, hfeas, rfl⟩
    exact ⟨dec.toModel1Decision, hfeas.1, (model2Obj_eq_model1Obj hfeas).symm⟩

/-- Exact equivalence of optimal objective values between Model 1 and Model 2, with no sign
restriction on `C_R` or `R_i^{d,s}`. -/
theorem model1OptVal_eq_model2OptVal {I S K : Type*} {numDays : ℕ} [Fintype I] [DecidableEq S]
    (inst : DeterministicInstance I S K numDays) :
    model1OptVal inst = model2OptVal inst :=
  congrArg sInf (model1_feasibleObjSet_eq_model2 inst)

/-! ### Non-degenerate hospital witness -/

/-- Concrete 2-nurse, 7-day, 3-shift deterministic hospital instance with distinct work policies,
non-zero demand, and non-zero nurse requests. -/
private noncomputable def witnessInstance : DeterministicInstance (Fin 2) TimeSlot Unit 7 where
  policyOf i := if i = 0 then .p1 else .p2
  slotOf s := s
  prefShifts i := if i = 0 then {.am, .pm} else {.am, .pm, .night}
  weekDays _ := Finset.univ
  satDays := {⟨5, by omega⟩}
  sunDays := {⟨6, by omega⟩}
  maxNurses := 2
  minHours _ := 32
  maxHours _ := 40
  minRestPerWeek _ := 2
  shiftHours s := match s with
    | .am => 8
    | .pm => 8
    | .night => 10
  request i d s :=
    if (i = 0 ∧ d.1 = 0 ∧ s = .am) ∨ (i = 1 ∧ d.1 = 0 ∧ s = .am) then 1 else 0
  policyMaxSlots p := match p with
    | .p1 => 1
    | .p2 => 2
    | .p3 => 3
  maxConsecWork _ := 4
  maxViolations _ := 4
  maxWeekendWork _ := 1
  demand j d := match j with
    | .am => if d.1 < 4 then 1 else 0
    | .pm => if d.1 < 2 ∨ d.1 = 4 then 1 else 0
    | .night => if d.1 = 2 ∨ d.1 = 3 then 1 else 0
  costCoverage := 50
  costRequest := 20
  costStaffing := 100
  costViolation m := 10 * (m : ℝ)

/-- Concrete feasible Model 1 schedule for `witnessInstance`:
Nurse 0 (`p_1`) works `AM` on days 0–3; Nurse 1 (`p_2`) works `PM` on days 0–1 and `N` on
days 2–3, with one unit of under-coverage on day 4 `PM`. -/
private def witnessDecision1 : Model1Decision (Fin 2) TimeSlot 7 where
  beta _ := 1
  x i d s :=
    if i = 0 then
      if d.1 < 4 ∧ s = .am then 1 else 0
    else
      if (d.1 < 2 ∧ s = .pm) ∨ ((d.1 = 2 ∨ d.1 = 3) ∧ s = .night) then 1 else 0
  y i j :=
    if i = 0 then
      if j = .am then 1 else 0
    else
      if j = .pm ∨ j = .night then 1 else 0
  qUnder j d := if j = .pm ∧ d.1 = 4 then 1 else 0
  qOver _ _ := 0
  v _ _ := 0
  p1 _ := 0
  p2 _ _ := 0
  p3 _ _ := 0
  p4 _ _ := 0

private theorem witness_prefShiftsInSlot (i : Fin 2) (j : TimeSlot) :
    witnessInstance.prefShiftsInSlot i j =
      if i = 0 ∧ j = .night then ∅ else {j} := by
  fin_cases i <;> cases j <;>
    ext s <;> cases s <;> simp [DeterministicInstance.prefShiftsInSlot_def, witnessInstance]

private theorem witness_sum_x (i : Fin 2) (d : Fin 7) :
    ∑ s ∈ witnessInstance.prefShifts i, witnessDecision1.x i d s =
      if d.1 < 4 then 1 else 0 := by
  fin_cases i
  · change ∑ s ∈ ({.am, .pm} : Finset TimeSlot), witnessDecision1.x 0 d s = _
    rw [Finset.sum_pair (by decide)]
    simp [witnessDecision1]
  · change ∑ s ∈ ({.am, .pm, .night} : Finset TimeSlot), witnessDecision1.x 1 d s = _
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [witnessDecision1]
    split_ifs <;> omega

private theorem witness_sum_x_int (i : Fin 2) (d : Fin 7) :
    ∑ s ∈ witnessInstance.prefShifts i, (witnessDecision1.x i d s : ℤ) =
      if d.1 < 4 then 1 else 0 := by
  have h := congrArg (Nat.cast (R := ℤ)) (witness_sum_x i d)
  push_cast at h
  simpa using h

private theorem witness_sum_x_slot (i : Fin 2) (d : Fin 7) (j : TimeSlot) :
    ∑ s ∈ witnessInstance.prefShiftsInSlot i j, witnessDecision1.x i d s =
      if i = 0 ∧ j = .night then 0 else witnessDecision1.x i d j := by
  rw [witness_prefShiftsInSlot]
  split_ifs <;> simp

private theorem witness_sum_x_slot_int (i : Fin 2) (d : Fin 7) (j : TimeSlot) :
    ∑ s ∈ witnessInstance.prefShiftsInSlot i j, (witnessDecision1.x i d s : ℤ) =
      if i = 0 ∧ j = .night then 0 else (witnessDecision1.x i d j : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (witness_sum_x_slot i d j)
  push_cast at h
  simpa using h

private theorem witness_sum_x_day_slots (i : Fin 2) (d : Fin 7) :
    ∑ s ∈ (witnessInstance.prefShifts i).filter
        (fun s => witnessInstance.slotOf s = .am ∨ witnessInstance.slotOf s = .pm),
      witnessDecision1.x i d s =
      witnessDecision1.x i d .am + witnessDecision1.x i d .pm := by
  have hfilt :
      (witnessInstance.prefShifts i).filter
        (fun s => witnessInstance.slotOf s = .am ∨ witnessInstance.slotOf s = .pm) =
      {.am, .pm} := by
    fin_cases i <;> ext s <;> cases s <;> simp [witnessInstance]
  rw [hfilt]
  simp

private theorem witness_work_hours (i : Fin 2) :
    32 ≤ ∑ s ∈ witnessInstance.prefShifts i, ∑ d : Fin 7,
        witnessInstance.shiftHours s * (witnessDecision1.x i d s : ℝ) ∧
      (∑ s ∈ witnessInstance.prefShifts i, ∑ d : Fin 7,
        witnessInstance.shiftHours s * (witnessDecision1.x i d s : ℝ)) ≤ 40 := by
  fin_cases i
  · change 32 ≤ ∑ s ∈ ({.am, .pm} : Finset TimeSlot), ∑ d : Fin 7,
        witnessInstance.shiftHours s * (witnessDecision1.x 0 d s : ℝ) ∧
      (∑ s ∈ ({.am, .pm} : Finset TimeSlot), ∑ d : Fin 7,
        witnessInstance.shiftHours s * (witnessDecision1.x 0 d s : ℝ)) ≤ 40
    rw [Finset.sum_pair (by decide)]
    simp [witnessInstance, witnessDecision1, Fin.sum_univ_succ]
    norm_num
  · change 32 ≤ ∑ s ∈ ({.am, .pm, .night} : Finset TimeSlot), ∑ d : Fin 7,
        witnessInstance.shiftHours s * (witnessDecision1.x 1 d s : ℝ) ∧
      (∑ s ∈ ({.am, .pm, .night} : Finset TimeSlot), ∑ d : Fin 7,
        witnessInstance.shiftHours s * (witnessDecision1.x 1 d s : ℝ)) ≤ 40
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [witnessInstance, witnessDecision1, Fin.sum_univ_succ]
    norm_num

/-- Helper verifying Model 1 feasibility of `witnessDecision1` on `witnessInstance`. -/
private theorem witnessDecision1_feasible : Model1Feasible witnessInstance witnessDecision1 := by
  refine
    { max_nurses := by simp [witnessInstance, witnessDecision1]
      single_assignment := ?_
      work_hours := ?_
      work_policy_count := ?_
      work_policy_slot := ?_
      no_night_off_am := ?_
      no_night_day := ?_
      min_rest_per_week := ?_
      max_consec_work := ?_
      demand_coverage := ?_
      weekend_work := ?_
      undesired_off_am := ?_
      undesired_weekend_nights := ?_
      undesired_off_work_off := ?_
      violation_count := ?_
      beta_bin := by intro i; simp [witnessDecision1]
      x_bin := ?_
      y_bin := by intro i j; fin_cases i <;> cases j <;> simp [witnessDecision1]
      v_bin := by intro i m _; simp [witnessDecision1]
      p2_bin := by intro i d _; simp [witnessDecision1]
      p3_bin := by intro i d _; simp [witnessDecision1]
      p4_bin := by intro i d _; simp [witnessDecision1] }
  · intro i d
    rw [witness_sum_x]
    simp only [witnessDecision1]
    split_ifs <;> omega
  · intro i
    simpa [witnessInstance, witnessDecision1] using witness_work_hours i
  · intro i
    rw [TimeSlot.sum_univ]
    fin_cases i <;> simp [witnessInstance, witnessDecision1]
  · intro i d j
    rw [witness_sum_x_slot]
    fin_cases i <;> cases j <;> simp [witnessDecision1] <;> split_ifs <;> omega
  · intro i d hd
    rw [witness_sum_x_slot_int, witness_sum_x_int, witness_sum_x_slot_int]
    fin_cases i <;> simp [witnessDecision1] <;> split_ifs <;> omega
  · intro i d hd
    rw [witness_sum_x_slot, witness_sum_x_day_slots]
    fin_cases i <;> simp [witnessDecision1] <;> split_ifs <;> omega
  · intro i k
    change (7 : ℤ) - ∑ d : Fin 7, ∑ s ∈ witnessInstance.prefShifts i,
      (witnessDecision1.x i d s : ℤ) ≥
      (witnessInstance.minRestPerWeek i : ℤ) * (witnessDecision1.beta i : ℤ)
    simp_rw [witness_sum_x_int, Fin.sum_univ_succ]
    simp [witnessInstance, witnessDecision1]
  · intro i d' hd
    have hd4 : d'.1 + 4 < 7 := hd
    change (∑ t : Fin 5, ∑ s ∈ witnessInstance.prefShifts i,
      witnessDecision1.x i ⟨d'.1 + t.1, by omega⟩ s) ≤ 4 * 1
    simp_rw [witness_sum_x]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.sum_empty]
    split_ifs <;> omega
  · intro d j
    have hcast : ∀ i : Fin 2,
        ∑ s ∈ witnessInstance.prefShiftsInSlot i j, (witnessDecision1.x i d s : ℝ) =
          ((if i = 0 ∧ j = .night then 0 else witnessDecision1.x i d j : ℕ) : ℝ) := by
      intro i
      have h := congrArg (Nat.cast (R := ℝ)) (witness_sum_x_slot i d j)
      push_cast at h
      simpa using h
    simp_rw [Fin.sum_univ_two, hcast]
    cases j <;> simp [witnessInstance, witnessDecision1]
    split_ifs <;> norm_num <;> omega
  · intro i
    have hunion : witnessInstance.satDays ∪ witnessInstance.sunDays =
        {⟨5, by omega⟩, ⟨6, by omega⟩} := by
      ext d; simp [witnessInstance]
    rw [hunion, Finset.sum_pair (by decide), witness_sum_x_int, witness_sum_x_int]
    simp [witnessInstance, witnessDecision1]
  · intro i d hd
    rw [witness_sum_x_int, witness_sum_x_slot_int]
    fin_cases i <;> simp [witnessDecision1] <;> split_ifs <;> omega
  · intro i d hsat hd
    rw [witness_sum_x_slot_int, witness_sum_x_slot_int]
    have hd5 : d = ⟨5, by omega⟩ := by simpa [witnessInstance] using hsat
    rcases d with ⟨d, hd_lt⟩
    simp only [Fin.mk.injEq] at hd5
    subst hd5
    fin_cases i <;> simp [witnessDecision1]
  · intro i d hd
    rw [witness_sum_x_int, witness_sum_x_int, witness_sum_x_int]
    simp only [witnessDecision1]
    split_ifs <;> omega
  · intro i
    simp [witnessDecision1]
  · intro i d s _
    fin_cases i <;> cases s <;> simp [witnessDecision1] <;> split_ifs <;> omega

/-- Non-degenerate 2-nurse, 7-day, 3-shift hospital instance witnessing joint feasibility of
Model 1 and Model 2 with active staffing, distinct work policies, positive patient demand,
non-trivial requests, and matching objective values. -/
theorem exists_nondegenerate_model1_model2_feasible :
    ∃ (inst : DeterministicInstance (Fin 2) TimeSlot Unit 7)
      (d1 : Model1Decision (Fin 2) TimeSlot 7)
      (d2 : Model2Decision (Fin 2) TimeSlot 7),
      Model1Feasible inst d1 ∧
      Model2Feasible inst d2 ∧
      d1.beta 0 = 1 ∧ d1.beta 1 = 1 ∧
      inst.policyOf 0 ≠ inst.policyOf 1 ∧
      (∃ j d, 0 < inst.demand j d) ∧
      (∃ i d s, s ∈ inst.prefShifts i ∧ 0 < inst.request i d s) ∧
      model2Obj inst d2 = model1Obj inst d1 := by
  refine ⟨witnessInstance, witnessDecision1, model1ToModel2 witnessDecision1,
    witnessDecision1_feasible, model1ToModel2_feasible witnessDecision1_feasible,
    rfl, rfl, by decide, ⟨.am, ⟨0, by omega⟩, by norm_num [witnessInstance]⟩,
    ⟨0, ⟨0, by omega⟩, .am, by simp [witnessInstance], by norm_num [witnessInstance]⟩,
    model1ToModel2_obj witnessDecision1_feasible⟩

end Papers.arxiv_2505_22124

end
