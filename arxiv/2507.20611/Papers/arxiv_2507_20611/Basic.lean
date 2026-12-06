module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v1), https://arxiv.org/abs/2507.20611v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Problem Formulation and Objective Functions for Two-Color Calendering Scheduling

Formalization of Section 2 (`problem_formulation.tex`) and the four-point auxiliary inequality of
Appendix Lemma 1 (`appendix.tex`) from Leib, Heller, and Kühn
(`arXiv:2507.20611v1`).

A job is represented as a pair `(t, c) : ℝ × α` consisting of a process temperature `t` and a
color `c` (`α = Bool` in the two-color setting, and `α = Fin 3` in the multi-color outlook).
Representing a job set as `P : Finset (Job α)` natively captures the paper's standing assumption
that for each color there is at most one job with a given process temperature.

## Main declarations

- `Job`, `Job.temp`, `Job.color`, `IsPositiveTemp`: job representation and positive process
  temperature condition.
- `totalColorChange`, `totalTempChange`: sequence-dependent color changeover count `C(S)` and
  total process temperature change `T(S)`, together with concatenation (`append`), reversal,
  single-job removal, and monotone insertion lemmas.
- `IsSchedule`, `IsFeasibleSchedule`, `IsOptimalSchedule`, `IsImprovement`: permutation schedules,
  problem **(P)** feasibility/optimality, and schedule improvement order.
- `exists_isOptimalSchedule_of_feasible`: existence of an optimal schedule whenever at least one
  feasible schedule exists.
- `helper_four_point_ineq_nat`, `helper_four_point_ineq`: four-point absolute-value inequality of
  Appendix Lemma 1.

## Source correspondence

- `problem_formulation.tex`: `Job`, `IsPositiveTemp`,
  `totalColorChange`, `totalColorChange_eq_sum_abs_sub`, `totalTempChange`, `IsSchedule`,
  `IsFeasibleSchedule`, `IsOptimalSchedule`.
- `theoretical_results.tex`: `IsImprovement`.
- `appendix.tex`: `helper_four_point_ineq_nat`,
  `helper_four_point_ineq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List

/-! ### Jobs, Temperatures, and Colors -/

/-- A job characterized by a process temperature `t : ℝ` and a color `c : α`. -/
abbrev Job (α : Type*) := ℝ × α

/-- The process temperature `t(p)` of a job `p`. -/
def Job.temp {α : Type*} (p : Job α) : ℝ := p.1

/-- The color `c(p)` of a job `p`. -/
def Job.color {α : Type*} (p : Job α) : α := p.2

@[simp, grind =] lemma job_temp_apply {α : Type*} (p : Job α) : p.temp = p.1 := by rfl
@[simp, grind =] lemma job_color_apply {α : Type*} (p : Job α) : p.color = p.2 := by rfl

/-- Every job in `P` has strictly positive process temperature `t(p) ∈ (0, ∞)`. -/
def IsPositiveTemp {α : Type*} (P : Finset (Job α)) : Prop :=
  ∀ p ∈ P, 0 < p.temp

lemma isPositiveTemp_def {α : Type*} (P : Finset (Job α)) :
    IsPositiveTemp P = ∀ p ∈ P, 0 < p.temp := by rfl

/-! ### Total Color Changes and Total Process Temperature Change -/

/-- Total number of color changes `C(p₁, ..., pₙ)` along a sequence of jobs, counting adjacent
indices where the color changes (`c(pᵢ) ≠ c(pᵢ₊₁)`). -/
def totalColorChange {α : Type*} [DecidableEq α] : List (Job α) → ℕ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => (if p.color = q.color then 0 else 1) + totalColorChange (q :: rest)

@[simp, grind =] lemma totalColorChange_nil {α : Type*} [DecidableEq α] :
    totalColorChange ([] : List (Job α)) = 0 := by rfl

@[simp, grind =] lemma totalColorChange_singleton {α : Type*} [DecidableEq α] (p : Job α) :
    totalColorChange [p] = 0 := by rfl

@[simp, grind =] lemma totalColorChange_cons_cons {α : Type*} [DecidableEq α]
    (p q : Job α) (rest : List (Job α)) :
    totalColorChange (p :: q :: rest) =
      (if p.color = q.color then 0 else 1) + totalColorChange (q :: rest) := by rfl

/-- Numeric indicator `{0, 1}` of a Boolean color `c : Bool`. -/
def boolColorNat (c : Bool) : ℤ := if c then 1 else 0

@[simp] lemma boolColorNat_false : boolColorNat false = 0 := by rfl
@[simp] lemma boolColorNat_true : boolColorNat true = 1 := by rfl

/-- For two colors (`Bool`), `totalColorChange` equals `∑_{i=1}^{n-1} |c(p_{i+1}) - c(p_i)|`. -/
theorem totalColorChange_eq_sum_abs_sub : ∀ (S : List (Job Bool)),
    (totalColorChange S : ℤ) =
      match S with
      | [] => 0
      | [_] => 0
      | p :: q :: rest =>
        |boolColorNat q.color - boolColorNat p.color| + (totalColorChange (q :: rest) : ℤ)
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    have hstep : ((if p.color = q.color then 0 else 1 : ℕ) : ℤ) =
        |boolColorNat q.color - boolColorNat p.color| := by
      cases hp : p.color <;> cases hq : q.color <;> simp [boolColorNat]
    simp only [totalColorChange_cons_cons, Nat.cast_add, hstep]

/-- Total process temperature change `T(p₁, ..., pₙ) := ∑_{i=1}^{n-1} |t(pᵢ₊₁) - t(pᵢ)|`. -/
def totalTempChange {α : Type*} : List (Job α) → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => |q.temp - p.temp| + totalTempChange (q :: rest)

@[simp, grind =] lemma totalTempChange_nil {α : Type*} :
    totalTempChange ([] : List (Job α)) = 0 := by rfl

@[simp, grind =] lemma totalTempChange_singleton {α : Type*} (p : Job α) :
    totalTempChange [p] = 0 := by rfl

@[simp, grind =] lemma totalTempChange_cons_cons {α : Type*}
    (p q : Job α) (rest : List (Job α)) :
    totalTempChange (p :: q :: rest) = |q.temp - p.temp| + totalTempChange (q :: rest) := by rfl

/-- Total process temperature change is always nonnegative. -/
theorem totalTempChange_nonneg {α : Type*} : ∀ (S : List (Job α)), 0 ≤ totalTempChange S
  | [] => le_rfl
  | [_] => le_rfl
  | _p :: q :: rest =>
    add_nonneg (abs_nonneg _) (totalTempChange_nonneg (q :: rest))

/-- Temperature junction cost between the last job of `L₁` and the first job of `L₂` (`0` if
either list is empty). -/
def tempJunctionCost {α : Type*} (L₁ L₂ : List (Job α)) : ℝ :=
  match L₁.getLast?, L₂.head? with
  | some p, some q => |q.temp - p.temp|
  | _, _ => 0

@[simp] lemma tempJunctionCost_nil_left {α : Type*} (L : List (Job α)) :
    tempJunctionCost [] L = 0 := by rfl

@[simp] lemma tempJunctionCost_nil_right {α : Type*} (L : List (Job α)) :
    tempJunctionCost L [] = 0 := by
  cases L <;> rfl

lemma tempJunctionCost_eq_of_ne_nil {α : Type*} {L₁ L₂ : List (Job α)}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    tempJunctionCost L₁ L₂ = |(L₂.head h₂).temp - (L₁.getLast h₁).temp| := by
  simp [tempJunctionCost, List.getLast?_eq_some_getLast h₁, List.head?_eq_some_head h₂]

/-- Concatenation formula for `totalTempChange`. -/
theorem totalTempChange_append {α : Type*} : ∀ (L₁ L₂ : List (Job α)),
    totalTempChange (L₁ ++ L₂) =
      totalTempChange L₁ + tempJunctionCost L₁ L₂ + totalTempChange L₂
  | [], L₂ => by simp
  | [_], [] => by simp
  | [p], q :: rest => by simp [tempJunctionCost]
  | p :: q :: rest, L₂ => by
    have ih : totalTempChange (q :: (rest ++ L₂)) =
        totalTempChange (q :: rest) + tempJunctionCost (q :: rest) L₂ + totalTempChange L₂ :=
      totalTempChange_append (q :: rest) L₂
    have hj : tempJunctionCost (p :: q :: rest) L₂ = tempJunctionCost (q :: rest) L₂ := rfl
    change totalTempChange (p :: (q :: (rest ++ L₂))) = _
    rw [totalTempChange_cons_cons, ih, hj, totalTempChange_cons_cons]
    ring

/-- Color junction cost between the last job of `L₁` and the first job of `L₂`. -/
def colorJunctionCost {α : Type*} [DecidableEq α] (L₁ L₂ : List (Job α)) : ℕ :=
  match L₁.getLast?, L₂.head? with
  | some p, some q => if p.color = q.color then 0 else 1
  | _, _ => 0

@[simp] lemma colorJunctionCost_nil_left {α : Type*} [DecidableEq α] (L : List (Job α)) :
    colorJunctionCost [] L = 0 := by rfl

@[simp] lemma colorJunctionCost_nil_right {α : Type*} [DecidableEq α] (L : List (Job α)) :
    colorJunctionCost L [] = 0 := by
  cases L <;> rfl

lemma colorJunctionCost_eq_of_ne_nil {α : Type*} [DecidableEq α] {L₁ L₂ : List (Job α)}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    colorJunctionCost L₁ L₂ =
      if (L₁.getLast h₁).color = (L₂.head h₂).color then 0 else 1 := by
  simp [colorJunctionCost, List.getLast?_eq_some_getLast h₁, List.head?_eq_some_head h₂]

/-- Concatenation formula for `totalColorChange`. -/
theorem totalColorChange_append {α : Type*} [DecidableEq α] : ∀ (L₁ L₂ : List (Job α)),
    totalColorChange (L₁ ++ L₂) =
      totalColorChange L₁ + colorJunctionCost L₁ L₂ + totalColorChange L₂
  | [], L₂ => by simp
  | [_], [] => by simp
  | [p], q :: rest => by simp [colorJunctionCost]
  | p :: q :: rest, L₂ => by
    have ih : totalColorChange (q :: (rest ++ L₂)) =
        totalColorChange (q :: rest) + colorJunctionCost (q :: rest) L₂ + totalColorChange L₂ :=
      totalColorChange_append (q :: rest) L₂
    have hj : colorJunctionCost (p :: q :: rest) L₂ = colorJunctionCost (q :: rest) L₂ := rfl
    change totalColorChange (p :: (q :: (rest ++ L₂))) = _
    rw [totalColorChange_cons_cons, ih, hj, totalColorChange_cons_cons]
    omega

/-- Reversing a job sequence preserves `totalTempChange`. -/
theorem totalTempChange_reverse {α : Type*} : ∀ (S : List (Job α)),
    totalTempChange S.reverse = totalTempChange S
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    have hrev : (p :: q :: rest).reverse = (q :: rest).reverse ++ [p] := List.reverse_cons
    rw [hrev, totalTempChange_append, totalTempChange_reverse (q :: rest),
      totalTempChange_singleton, totalTempChange_cons_cons]
    simp [tempJunctionCost, abs_sub_comm, add_comm]

/-- Reversing a job sequence preserves `totalColorChange`. -/
theorem totalColorChange_reverse {α : Type*} [DecidableEq α] : ∀ (S : List (Job α)),
    totalColorChange S.reverse = totalColorChange S
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    have hrev : (p :: q :: rest).reverse = (q :: rest).reverse ++ [p] := List.reverse_cons
    rw [hrev, totalColorChange_append, totalColorChange_reverse (q :: rest),
      totalColorChange_singleton, totalColorChange_cons_cons]
    simp [colorJunctionCost, eq_comm, Nat.add_comm]

/-- Removing a single job from a sequence does not increase `totalTempChange`. -/
theorem totalTempChange_eraseIdx_le {α : Type*} : ∀ (S : List (Job α)) (i : ℕ),
    totalTempChange (S.eraseIdx i) ≤ totalTempChange S
  | [], _ => le_rfl
  | [_], 0 => le_rfl
  | [_], _ + 1 => le_rfl
  | p :: q :: rest, 0 => by
    simp only [List.eraseIdx_zero, List.tail_cons, totalTempChange_cons_cons]
    linarith [abs_nonneg (q.temp - p.temp)]
  | p :: [q], 1 => by
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons,
      totalTempChange_singleton, totalTempChange_cons_cons, add_zero]
    exact abs_nonneg _
  | p :: q :: r :: rest, 1 => by
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons,
      totalTempChange_cons_cons]
    have htri : |r.temp - p.temp| ≤ |q.temp - p.temp| + |r.temp - q.temp| := by
      have h1 := abs_add_le (q.temp - p.temp) (r.temp - q.temp)
      have h2 : (q.temp - p.temp) + (r.temp - q.temp) = r.temp - p.temp := by ring
      rwa [h2] at h1
    linarith
  | p :: q :: rest, k + 2 => by
    have ih := totalTempChange_eraseIdx_le (q :: rest) (k + 1)
    simp only [List.eraseIdx_cons_succ, totalTempChange_cons_cons] at ih ⊢
    linarith

/-- Removing a single job from a sequence does not increase `totalColorChange`. -/
theorem totalColorChange_eraseIdx_le {α : Type*} [DecidableEq α] : ∀ (S : List (Job α)) (i : ℕ),
    totalColorChange (S.eraseIdx i) ≤ totalColorChange S
  | [], _ => le_rfl
  | [_], 0 => le_rfl
  | [_], _ + 1 => le_rfl
  | p :: q :: rest, 0 => by
    simp only [List.eraseIdx_zero, List.tail_cons, totalColorChange_cons_cons]
    omega
  | p :: [q], 1 => by
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons,
      totalColorChange_singleton, totalColorChange_cons_cons]
    omega
  | p :: q :: r :: rest, 1 => by
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons,
      totalColorChange_cons_cons]
    by_cases hpq : p.color = q.color <;> by_cases hqr : q.color = r.color <;>
      by_cases hpr : p.color = r.color <;> simp_all
    omega
  | p :: q :: rest, k + 2 => by
    have ih := totalColorChange_eraseIdx_le (q :: rest) (k + 1)
    simp only [List.eraseIdx_cons_succ, totalColorChange_cons_cons] at ih ⊢
    omega

/-- Inserting a job `p` between two jobs `p'` and `p''` of the same color whose temperatures
bracket `p.temp` (either increasing or decreasing) leaves `totalTempChange` unchanged. -/
theorem totalTempChange_insert_between_eq {α : Type*} (L₁ L₂ : List (Job α))
    (p' p p'' : Job α)
    (hord : (p'.temp ≤ p.temp ∧ p.temp ≤ p''.temp) ∨ (p''.temp ≤ p.temp ∧ p.temp ≤ p'.temp)) :
    totalTempChange (L₁ ++ p' :: p :: p'' :: L₂) = totalTempChange (L₁ ++ p' :: p'' :: L₂) := by
  have habs : |p.temp - p'.temp| + |p''.temp - p.temp| = |p''.temp - p'.temp| := by
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
      ring
  have h1 : totalTempChange (L₁ ++ p' :: p :: p'' :: L₂) =
      totalTempChange L₁ + tempJunctionCost L₁ (p' :: p :: p'' :: L₂) +
        (|p.temp - p'.temp| + |p''.temp - p.temp| + totalTempChange (p'' :: L₂)) := by
    rw [totalTempChange_append, totalTempChange_cons_cons, totalTempChange_cons_cons]
    ring
  have h2 : totalTempChange (L₁ ++ p' :: p'' :: L₂) =
      totalTempChange L₁ + tempJunctionCost L₁ (p' :: p'' :: L₂) +
        (|p''.temp - p'.temp| + totalTempChange (p'' :: L₂)) := by
    rw [totalTempChange_append, totalTempChange_cons_cons]
  have hj : tempJunctionCost L₁ (p' :: p :: p'' :: L₂) =
      tempJunctionCost L₁ (p' :: p'' :: L₂) := by
    cases L₁ <;> rfl
  rw [h1, h2, hj, habs]

/-- Inserting a job `p` between two jobs `p'` and `p''` of the same color `c` leaves
`totalColorChange` unchanged. -/
theorem totalColorChange_insert_between_eq {α : Type*} [DecidableEq α] (L₁ L₂ : List (Job α))
    (p' p p'' : Job α) (hc₁ : p'.color = p.color) (hc₂ : p.color = p''.color) :
    totalColorChange (L₁ ++ p' :: p :: p'' :: L₂) = totalColorChange (L₁ ++ p' :: p'' :: L₂) := by
  have hj : colorJunctionCost L₁ (p' :: p :: p'' :: L₂) =
      colorJunctionCost L₁ (p' :: p'' :: L₂) := by
    cases L₁ <;> rfl
  have hc₃ : p'.color = p''.color := hc₁.trans hc₂
  rw [totalColorChange_append, totalColorChange_append, hj,
    totalColorChange_cons_cons, totalColorChange_cons_cons, totalColorChange_cons_cons]
  simp [Job.color] at hc₁ hc₂
  simp [hc₁, hc₂]

/-! ### Schedules, Feasibility, Optimality, and Improvements -/

/-- A sequence `S` is a valid schedule of a job set `P` if `S` contains each job in `P`
exactly once (`S.Perm P.toList`). -/
def IsSchedule {α : Type*} (P : Finset (Job α)) (S : List (Job α)) : Prop :=
  S.Perm P.toList

lemma isSchedule_def {α : Type*} (P : Finset (Job α)) (S : List (Job α)) :
    IsSchedule P S = S.Perm P.toList := by rfl

lemma IsSchedule.nodup {α : Type*} {P : Finset (Job α)} {S : List (Job α)}
    (hS : IsSchedule P S) : S.Nodup :=
  hS.nodup_iff.mpr (Finset.nodup_toList P)

lemma IsSchedule.mem_iff {α : Type*} {P : Finset (Job α)} {S : List (Job α)}
    (hS : IsSchedule P S) (p : Job α) : p ∈ S ↔ p ∈ P :=
  List.Perm.mem_iff hS |>.trans Finset.mem_toList

lemma IsSchedule.length_eq {α : Type*} {P : Finset (Job α)} {S : List (Job α)}
    (hS : IsSchedule P S) : S.length = P.card :=
  List.Perm.length_eq hS |>.trans (Finset.length_toList P)

lemma IsSchedule.perm {α : Type*} {P : Finset (Job α)} {S S' : List (Job α)}
    (hS : IsSchedule P S) (hp : S'.Perm S) : IsSchedule P S' :=
  hp.trans hS

lemma IsSchedule.reverse {α : Type*} {P : Finset (Job α)} {S : List (Job α)}
    (hS : IsSchedule P S) : IsSchedule P S.reverse :=
  hS.perm (List.reverse_perm S)

/-- A schedule `S` is feasible for problem **(P)** with color-change budget `kHat` if `S` is a
schedule of `P` with `totalColorChange S ≤ kHat`. -/
def IsFeasibleSchedule {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ) (S : List (Job α)) : Prop :=
  IsSchedule P S ∧ totalColorChange S ≤ kHat

lemma isFeasibleSchedule_def {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ) (S : List (Job α)) :
    IsFeasibleSchedule P kHat S = (IsSchedule P S ∧ totalColorChange S ≤ kHat) := by rfl

@[grind =] lemma isFeasibleSchedule_iff {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {kHat : ℕ} {S : List (Job α)} :
    IsFeasibleSchedule P kHat S ↔ IsSchedule P S ∧ totalColorChange S ≤ kHat := by exact Iff.rfl

/-- A schedule `S*` is optimal for problem **(P)** with color-change budget `kHat` if `S*` is
feasible and minimizes `totalTempChange` among all feasible schedules. -/
def IsOptimalSchedule {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ) (S : List (Job α)) : Prop :=
  IsFeasibleSchedule P kHat S ∧
    ∀ S', IsFeasibleSchedule P kHat S' → totalTempChange S ≤ totalTempChange S'

lemma isOptimalSchedule_def {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ) (S : List (Job α)) :
    IsOptimalSchedule P kHat S =
      (IsFeasibleSchedule P kHat S ∧
        ∀ S', IsFeasibleSchedule P kHat S' → totalTempChange S ≤ totalTempChange S') := by rfl

@[grind =] lemma isOptimalSchedule_iff {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {kHat : ℕ} {S : List (Job α)} :
    IsOptimalSchedule P kHat S ↔
      IsFeasibleSchedule P kHat S ∧
        ∀ S', IsFeasibleSchedule P kHat S' → totalTempChange S ≤ totalTempChange S' := by
  exact Iff.rfl

/-- A schedule `S'` is an improvement of `S` on `P` if `S'` is a valid schedule of `P` with
`totalTempChange S' ≤ totalTempChange S` and `totalColorChange S' ≤ totalColorChange S`. -/
def IsImprovement {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (S S' : List (Job α)) : Prop :=
  IsSchedule P S' ∧ totalTempChange S' ≤ totalTempChange S ∧
    totalColorChange S' ≤ totalColorChange S

lemma isImprovement_def {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (S S' : List (Job α)) :
    IsImprovement P S S' =
      (IsSchedule P S' ∧ totalTempChange S' ≤ totalTempChange S ∧
        totalColorChange S' ≤ totalColorChange S) := by rfl

@[grind =] lemma isImprovement_iff {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S S' : List (Job α)} :
    IsImprovement P S S' ↔
      IsSchedule P S' ∧ totalTempChange S' ≤ totalTempChange S ∧
        totalColorChange S' ≤ totalColorChange S := by exact Iff.rfl

lemma IsImprovement.refl {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S : List (Job α)} (hS : IsSchedule P S) :
    IsImprovement P S S :=
  ⟨hS, le_rfl, le_rfl⟩

lemma IsImprovement.trans {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S₁ S₂ S₃ : List (Job α)}
    (h₁₂ : IsImprovement P S₁ S₂) (h₂₃ : IsImprovement P S₂ S₃) :
    IsImprovement P S₁ S₃ :=
  ⟨h₂₃.1, h₂₃.2.1.trans h₁₂.2.1, h₂₃.2.2.trans h₁₂.2.2⟩

lemma IsImprovement.reverse {α : Type*} [DecidableEq α]
    {P : Finset (Job α)} {S : List (Job α)} (hS : IsSchedule P S) :
    IsImprovement P S S.reverse :=
  ⟨hS.reverse, (totalTempChange_reverse S).le, (totalColorChange_reverse S).le⟩

/-- Whenever at least one feasible schedule exists for `(P, kHat)`, an optimal schedule exists. -/
theorem exists_isOptimalSchedule_of_feasible {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ)
    (hfeas : ∃ S, IsFeasibleSchedule P kHat S) :
    ∃ S, IsOptimalSchedule P kHat S := by
  classical
  let feasSet : Finset (List (Job α)) :=
    P.toList.permutations.toFinset.filter (fun S ↦ totalColorChange S ≤ kHat)
  have hmem_iff : ∀ S, S ∈ feasSet ↔ IsFeasibleSchedule P kHat S := by
    intro S
    simp [feasSet, IsFeasibleSchedule, IsSchedule, List.mem_permutations]
  obtain ⟨S₀, hS₀⟩ := hfeas
  have hne : feasSet.Nonempty := ⟨S₀, (hmem_iff S₀).mpr hS₀⟩
  obtain ⟨S_best, hbest_mem, hbest_min⟩ :=
    Finset.exists_min_image feasSet (fun S ↦ totalTempChange S) hne
  exact ⟨S_best, (hmem_iff S_best).mp hbest_mem,
    fun S' hS' ↦ hbest_min S' ((hmem_iff S').mpr hS')⟩

/-- Any job sequence `S` incurs at most `S.length - 1` color changes. -/
theorem totalColorChange_le_length_sub_one {α : Type*} [DecidableEq α] :
    ∀ S : List (Job α), totalColorChange S ≤ S.length - 1
  | [] => le_rfl
  | [_] => le_rfl
  | p :: q :: rest => by
    have ih := totalColorChange_le_length_sub_one (q :: rest)
    simp only [totalColorChange_cons_cons, List.length_cons] at ih ⊢
    split_ifs <;> omega

/-- Clamping the color-change budget `kHat` to `min kHat P.card` preserves feasibility identically,
since any schedule of `P` has at most `P.card - 1 ≤ P.card` color changes. -/
theorem isFeasibleSchedule_min_card_iff {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ) (S : List (Job α)) :
    IsFeasibleSchedule P (min kHat P.card) S ↔ IsFeasibleSchedule P kHat S := by
  constructor
  · rintro ⟨hS, hcol⟩
    exact ⟨hS, hcol.trans (Nat.min_le_left _ _)⟩
  · rintro ⟨hS, hcol⟩
    refine ⟨hS, le_min hcol ?_⟩
    have hlen : S.length = P.card := by
      have h1 : S.length = P.toList.length := (isSchedule_def P S ▸ hS).length_eq
      simpa [Finset.length_toList] using h1
    exact (totalColorChange_le_length_sub_one S).trans (by omega)

/-- Clamping the color-change budget `kHat` to `min kHat P.card` preserves optimality
identically. -/
theorem isOptimalSchedule_min_card_iff {α : Type*} [DecidableEq α]
    (P : Finset (Job α)) (kHat : ℕ) (S : List (Job α)) :
    IsOptimalSchedule P (min kHat P.card) S ↔ IsOptimalSchedule P kHat S := by
  simp only [isOptimalSchedule_iff, isFeasibleSchedule_min_card_iff]


/-! ### Four-Point Auxiliary Inequality (Appendix Lemma 1) -/

/-- Four-point inequality on `ℕ` (Appendix Lemma 1): for
`a, b, c, d : ℕ` with `b < c` and `a < d`, `|b - a| + |d - c| ≤ |c - a| + |d - b|`. -/
theorem helper_four_point_ineq_nat {a b c d : ℕ} (hbc : b < c) (had : a < d) :
    |(b : ℤ) - a| + |(d : ℤ) - c| ≤ |(c : ℤ) - a| + |(d : ℤ) - b| := by
  have hbc' : (b : ℤ) < c := Int.ofNat_lt.mpr hbc
  have had' : (a : ℤ) < d := Int.ofNat_lt.mpr had
  rcases le_total (d : ℤ) b with hdb | hbd
  · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith),
      abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total (c : ℤ) a with hca | hac
    · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith),
        abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rcases le_total (b : ℤ) a with hba | hab <;> rcases le_total (c : ℤ) d with hcd | hdc
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith

/-- Real-valued four-point inequality used in Section 3: for
`a, b, c, d : ℝ` with `b < c` and `a < d`, `|b - a| + |d - c| ≤ |c - a| + |d - b|`. -/
theorem helper_four_point_ineq {a b c d : ℝ} (hbc : b < c) (had : a < d) :
    |b - a| + |d - c| ≤ |c - a| + |d - b| := by
  rcases le_total d b with hdb | hbd
  · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith),
      abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total c a with hca | hac
    · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith),
        abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
      linarith
    · rcases le_total b a with hba | hab <;> rcases le_total c d with hcd | hdc
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith

attribute [nolint defsWithUnderscore]
  Job
  Job.temp
  Job.color
  IsPositiveTemp
  totalColorChange
  boolColorNat
  totalTempChange
  tempJunctionCost
  colorJunctionCost
  IsSchedule
  IsFeasibleSchedule
  IsOptimalSchedule
  IsImprovement

end Papers.arxiv_2507_20611
