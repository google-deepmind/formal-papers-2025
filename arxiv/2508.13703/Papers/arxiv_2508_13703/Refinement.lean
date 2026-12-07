module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Antonov, Prěmysl Šůcha, Mikoláš
   Janota, Jan Hůla, "Minimizing the Weighted Number of Tardy Jobs: Data-Driven Heuristic for
   Single-Machine Scheduling", arXiv:2508.13703 (v2), https://arxiv.org/abs/2508.13703, DOI:
   https://doi.org/10.1016/j.cor.2025.107281. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13703.Algorithm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Problem Reduction and ILP Prediction Refinement for $1|\tilde{d}_i|\sum w_i U_i$

Formalizes completion-time list agreement, tardy-weight duality, Pinedo's optimal EDD theorem
(Section 4, lines 244–245), Case-1 counterexamples and optimal-weight equivalences for Theorem 1
(`\label{the:reduction_theorem}`), iterated multi-job problem reduction, and Algorithm 2
(`\label{alg:ILP}`, `Refine`, Section 4.2, lines 307–324) of Antonov et al. (`arXiv:2508.13703v2`).
See `Papers/arxiv-2508.13703/README.md` (`## Formalization Notes`) for Theorem 1.
-/

public section

namespace Papers.arxiv_2508_13703

open Scheduling

/-! ### Completion-time list equivalence and objective duality (Sections 1, 3, 4) -/

private lemma completionTimesAux_getElem {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (t : ℝ) :
    ∀ {s : List ι} (_ : s.Nodup) (k : ℕ) (hk : k < s.length),
      (completionTimesAux p t s)[k]'(by simp [hk]) = t + completionTime p s s[k]
  | [], _, k, hk => (Nat.not_lt_zero k hk).elim
  | j :: js, _, 0, _ => by simp [completionTimesAux, completionTime_cons_self]
  | j :: js, hnodup, k + 1, hk => by
    obtain ⟨hjnot, hjs⟩ := List.nodup_cons.mp hnodup
    have hk' : k < js.length := Nat.succ_lt_succ_iff.mp hk
    have hne : j ≠ js[k] := fun hEq ↦ hjnot (hEq ▸ List.getElem_mem hk')
    change (completionTimesAux p (t + p j) js)[k]'(by simp [hk']) =
      t + completionTime p (j :: js) js[k]
    rw [completionTimesAux_getElem p (t + p j) hjs k hk',
      completionTime_cons_of_ne p hne js, add_assoc]

/-- On any duplicate-free schedule `s`, the `k`-th entry of `Scheduling.completionTimes p s`
equals `completionTime p s s[k]`. -/
theorem completionTimes_getElem_eq_completionTime {ι : Type*} [DecidableEq ι] (p : ι → ℝ)
    {s : List ι} (hnodup : s.Nodup) (k : ℕ) (hk : k < s.length) :
    (completionTimes p s)[k]'(by simp [hk]) = completionTime p s s[k] :=
  (completionTimesAux_getElem p 0 hnodup k hk).trans (zero_add _)

/-- Total weight `∑_{i ∈ T_s} w_i` of tardy jobs in schedule `s`. -/
@[expose] noncomputable def tardyWeight {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (jobs s : List ι) : ℝ := ∑ i ∈ tardyJobs inst jobs s, inst.w i

lemma tardyWeight_def {ι : Type*} [DecidableEq ι] (inst : Instance ι) (jobs s : List ι) :
    tardyWeight inst jobs s = ∑ i ∈ tardyJobs inst jobs s, inst.w i := rfl
@[simp] lemma tardyWeight_apply {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (jobs s : List ι) : tardyWeight inst jobs s = ∑ i ∈ tardyJobs inst jobs s, inst.w i := rfl

/-- For any feasible schedule `s`, early and tardy weights sum to `∑ i ∈ jobs.toFinset, inst.w i`.
-/
theorem earlyWeight_add_tardyWeight_eq {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    {jobs s : List ι} (hfeas : IsFeasibleSchedule inst jobs s) :
    earlyWeight inst jobs s + tardyWeight inst jobs s = ∑ i ∈ jobs.toFinset, inst.w i := by
  rw [earlyWeight_def, tardyWeight_def,
    ← Finset.sum_union (disjoint_earlyJobs_tardyJobs inst jobs s),
    ((isFeasibleSchedule_iff_union_eq inst jobs s).mp hfeas).2]

/-- Maximizing `earlyWeight` over feasible schedules is equivalent to minimizing `tardyWeight`. -/
theorem isOptimalSchedule_iff_min_tardyWeight {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    {jobs sStar : List ι} :
    IsOptimalSchedule inst jobs sStar ↔
      IsFeasibleSchedule inst jobs sStar ∧
        ∀ s : List ι, IsFeasibleSchedule inst jobs s →
          tardyWeight inst jobs sStar ≤ tardyWeight inst jobs s := by
  rw [isOptimalSchedule_def]
  refine and_congr_right fun hfeasStar ↦ ⟨fun hmax s hfeas ↦ ?_, fun hmin s hfeas ↦ ?_⟩
  · have h1 := earlyWeight_add_tardyWeight_eq inst hfeasStar
    have h2 := earlyWeight_add_tardyWeight_eq inst hfeas
    linarith [hmax s hfeas]
  · have h1 := earlyWeight_add_tardyWeight_eq inst hfeasStar
    have h2 := earlyWeight_add_tardyWeight_eq inst hfeas
    linarith [hmin s hfeas]

/-- Pinedo's optimal EDD characterization (Section 4, lines 244–245): sorting `jobs` by
`D j = if j ∈ earlyJobs inst jobs sStar then inst.d j else inst.dTilde j` preserves optimality.
-/
theorem isOptimalSchedule_eddSort_of_isOptimalSchedule {ι : Type*} [DecidableEq ι]
    (inst : Instance ι) {jobs sStar : List ι} (hnodup : jobs.Nodup)
    (hopt : IsOptimalSchedule inst jobs sStar) :
    let D : ι → ℝ := fun j ↦ if j ∈ earlyJobs inst jobs sStar then inst.d j else inst.dTilde j
    IsOptimalSchedule inst jobs (eddSort D jobs) := by
  intro D
  obtain ⟨hfeas', _, hle⟩ :=
    eddSort_optimal_for_partition inst hnodup hopt.1 (earlyJobs inst jobs sStar) Finset.Subset.rfl
  rw [← earlyWeight_def] at hle; exact ⟨hfeas', fun s hfeas ↦ (hopt.2 s hfeas).trans hle⟩

/-! ### Theorem 1 Counterexamples and Optimal-Weight Corollaries (Section 4.2) -/

private def exactEqInst : Instance (Fin 2) where
  p := fun i ↦ if i = 0 then 2 else 1
  d := fun i ↦ if i = 0 then 4 else 2
  dTilde := fun i ↦ if i = 0 then 4 else 5
  w := fun _ ↦ 1
  p_pos := fun i ↦ by fin_cases i <;> norm_num
  p_le_d := fun i ↦ by fin_cases i <;> norm_num
  d_le_dTilde := fun i ↦ by fin_cases i <;> norm_num
  w_nonneg := fun _ ↦ zero_le_one

private lemma exactEq_feas : IsFeasibleSchedule exactEqInst [0, 1] [0, 1] := by
  refine ⟨List.Perm.refl _, fun i _ ↦ ?_⟩
  fin_cases i <;> simp [exactEqInst, completionTime, prefixThrough, makespan] <;> norm_num

private lemma perm_fin2_one {s' : List (Fin 2)} (hp : s'.Perm [1]) : s' = [1] := by
  match s', hp.length_eq with
  | [_], _ => rw [List.mem_singleton.mp (hp.subset List.mem_cons_self)]

private lemma exactEq_one_not_early :
    (1 : Fin 2) ∉ earlyJobs exactEqInst [0, 1] [0, 1] \ {0} := by
  simp [exactEqInst, earlyJobs, completionTime, prefixThrough, makespan]

/-- Counterexample showing Theorem 1 (`\label{the:reduction_theorem}`) fails with exact set
equality `E'_{s'} = E_s \setminus \{j\}` even when `j ∈ E_s` (`D_j = d_j`). -/
theorem reduction_theorem_exact_equality_early_counterexample :
    ∃ (inst : Instance (Fin 2)) (jobs s : List (Fin 2)),
      jobs.Nodup ∧ (0 : Fin 2) ∈ jobs ∧ IsFeasibleSchedule inst jobs s ∧
      (0 : Fin 2) ∈ earlyJobs inst jobs s ∧
      ¬ ∃ s' : List (Fin 2), IsReducedFeasibleSchedule inst 0 true jobs s' ∧
        reducedEarlyJobs inst 0 true jobs s' = earlyJobs inst jobs s \ {0} := by
  have h0E : (0 : Fin 2) ∈ earlyJobs exactEqInst [0, 1] [0, 1] := by
    simp [exactEqInst, earlyJobs, completionTime, prefixThrough, makespan]; norm_num
  refine ⟨exactEqInst, [0, 1], [0, 1], by decide, by simp, exactEq_feas, h0E, ?_⟩
  rintro ⟨s', hfeas', heq⟩
  rw [perm_fin2_one (s' := s') (by simpa using hfeas'.1)] at heq
  have h1L : (1 : Fin 2) ∈ reducedEarlyJobs exactEqInst 0 true [0, 1] [1] := by
    simp [exactEqInst, reducedEarlyJobs, reducedDueDate, reduceThreshold, pivotDeadline,
      completionTime, prefixThrough, makespan]; norm_num
  exact exactEq_one_not_early (heq ▸ h1L)

private def exactEqTardyInst : Instance (Fin 3) where
  p := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 2
  d := fun i ↦ if i = 0 then 3 else if i = 1 then 4 else 2
  dTilde := fun i ↦ if i = 0 then 6 else if i = 1 then 10 else 10
  w := fun _ ↦ 1
  p_pos := fun i ↦ by fin_cases i <;> norm_num
  p_le_d := fun i ↦ by fin_cases i <;> norm_num
  d_le_dTilde := fun i ↦ by fin_cases i <;> norm_num
  w_nonneg := fun _ ↦ zero_le_one

private lemma perm_fin3_one_two {s' : List (Fin 3)} (hp : s'.Perm [1, 2]) :
    s' = [1, 2] ∨ s' = [2, 1] := by
  match s', hp.length_eq with
  | [a, b], _ =>
    have ha : a = 1 ∨ a = 2 := by simpa using hp.subset List.mem_cons_self
    have hb : b = 1 ∨ b = 2 := by simpa using hp.subset (by simp)
    have hnd : ([a, b] : List (Fin 3)).Nodup := hp.nodup_iff.mpr (by decide)
    have hab : a ≠ b := by simpa using hnd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hab rfl).elim

/-- Counterexample showing Theorem 1 (`\label{the:reduction_theorem}`) also fails with exact
set equality `E'_{s'} = E_s \setminus \{j\}` in the tardy-pivot case (`D_j = \tilde{d}_j`), even
when `j ∈ T_s`: on `Fin 3` with `p = (2, 1, 2)`, `d = (3, 4, 2)`, `\tilde{d} = (6, 10, 10)`,
the schedule `s = [2, 0, 1]` is feasible with `0 ∈ T_s` and `1 ∉ E_s`, yet every reduced schedule
on `{1, 2}` makes job `1` early. -/
theorem reduction_theorem_exact_equality_tardy_counterexample :
    ∃ (inst : Instance (Fin 3)) (jobs s : List (Fin 3)),
      jobs.Nodup ∧ (0 : Fin 3) ∈ jobs ∧ IsFeasibleSchedule inst jobs s ∧
      (0 : Fin 3) ∈ tardyJobs inst jobs s ∧
      ¬ ∃ s' : List (Fin 3), IsReducedFeasibleSchedule inst 0 false jobs s' ∧
        reducedEarlyJobs inst 0 false jobs s' = earlyJobs inst jobs s \ {0} := by
  have hfeas : IsFeasibleSchedule exactEqTardyInst [0, 1, 2] [2, 0, 1] := by
    refine ⟨?_, fun i _ ↦ ?_⟩
    · exact (List.Perm.swap (0 : Fin 3) 2 [1]).trans
        (List.Perm.cons 0 (List.Perm.swap (1 : Fin 3) 2 []))
    · fin_cases i <;> simp [exactEqTardyInst, completionTime, prefixThrough, makespan] <;> norm_num
  have h0T : (0 : Fin 3) ∈ tardyJobs exactEqTardyInst [0, 1, 2] [2, 0, 1] := by
    simp [exactEqTardyInst, tardyJobs, completionTime, prefixThrough, makespan]; norm_num
  have h1notE : (1 : Fin 3) ∉ earlyJobs exactEqTardyInst [0, 1, 2] [2, 0, 1] \ {0} := by
    simp [exactEqTardyInst, earlyJobs, completionTime, prefixThrough, makespan]; norm_num
  refine ⟨exactEqTardyInst, [0, 1, 2], [2, 0, 1], by decide, by simp, hfeas, h0T, ?_⟩
  rintro ⟨s', hfeas', heq⟩
  rcases perm_fin3_one_two (s' := s') (by simpa using hfeas'.1) with rfl | rfl
  · have h1L : (1 : Fin 3) ∈ reducedEarlyJobs exactEqTardyInst 0 false [0, 1, 2] [1, 2] := by
      simp [exactEqTardyInst, reducedEarlyJobs, reducedDueDate, reduceThreshold, pivotDeadline,
        completionTime, prefixThrough, makespan]; norm_num
    exact h1notE (heq ▸ h1L)
  · have h1L : (1 : Fin 3) ∈ reducedEarlyJobs exactEqTardyInst 0 false [0, 1, 2] [2, 1] := by
      simp [exactEqTardyInst, reducedEarlyJobs, reducedDueDate, reduceThreshold, pivotDeadline,
        completionTime, prefixThrough, makespan]; norm_num
    exact h1notE (heq ▸ h1L)

/-- Total early weight `∑_{i ∈ E'_{s'}} w_i` in the reduced problem on `jobs.erase j`. -/
@[expose] noncomputable def reducedEarlyWeight {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (j : ι) (isEarly : Bool) (jobs s' : List ι) : ℝ :=
  ∑ i ∈ reducedEarlyJobs inst j isEarly jobs s', inst.w i

lemma reducedEarlyWeight_def {ι : Type*} [DecidableEq ι] (inst : Instance ι) (j : ι)
    (isEarly : Bool) (jobs s' : List ι) : reducedEarlyWeight inst j isEarly jobs s' =
      ∑ i ∈ reducedEarlyJobs inst j isEarly jobs s', inst.w i := rfl
@[simp] lemma reducedEarlyWeight_apply {ι : Type*} [DecidableEq ι] (inst : Instance ι) (j : ι)
    (isEarly : Bool) (jobs s' : List ι) : reducedEarlyWeight inst j isEarly jobs s' =
      ∑ i ∈ reducedEarlyJobs inst j isEarly jobs s', inst.w i := rfl

/-- Optimality predicate for a schedule `s'Star` in the reduced problem on `jobs.erase j`. -/
@[expose] def IsReducedOptimalSchedule {ι : Type*} [DecidableEq ι] (inst : Instance ι) (j : ι)
    (isEarly : Bool) (jobs s'Star : List ι) : Prop :=
  IsReducedFeasibleSchedule inst j isEarly jobs s'Star ∧
    ∀ s' : List ι, IsReducedFeasibleSchedule inst j isEarly jobs s' →
      reducedEarlyWeight inst j isEarly jobs s' ≤ reducedEarlyWeight inst j isEarly jobs s'Star

lemma isReducedOptimalSchedule_def {ι : Type*} [DecidableEq ι] (inst : Instance ι) (j : ι)
    (isEarly : Bool) (jobs s'Star : List ι) :
    IsReducedOptimalSchedule inst j isEarly jobs s'Star =
      (IsReducedFeasibleSchedule inst j isEarly jobs s'Star ∧
        ∀ s' : List ι, IsReducedFeasibleSchedule inst j isEarly jobs s' →
          reducedEarlyWeight inst j isEarly jobs s' ≤
            reducedEarlyWeight inst j isEarly jobs s'Star) := rfl

/-- Optimal-weight equivalence for the early-pivot Reduction Theorem (`D_j = d_j`). -/
theorem reduction_theorem_early_optimal_weight {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    {jobs sStar s'Star : List ι} (hnodup : jobs.Nodup) {j : ι} (hj : j ∈ jobs)
    (hopt : IsOptimalSchedule inst jobs sStar) (hjE : j ∈ earlyJobs inst jobs sStar)
    (hopt' : IsReducedOptimalSchedule inst j true jobs s'Star) :
    earlyWeight inst jobs sStar = inst.w j + reducedEarlyWeight inst j true jobs s'Star := by
  let E₁ := earlyJobs inst jobs sStar \ {j}
  have hins : insert j E₁ = earlyJobs inst jobs sStar := Finset.insert_sdiff_self_of_mem hjE
  obtain ⟨s', hfeas', hsub'⟩ := (reduction_theorem_early inst hnodup hj fun i hi ↦
    (List.mem_erase_of_ne (by simpa using (Finset.mem_sdiff.mp hi).2)).mpr
      (mem_earlyJobs_iff.mp (Finset.mem_sdiff.mp hi).1).1).mp ⟨sStar, hopt.1, hins.subset⟩
  have hsum₁ : earlyWeight inst jobs sStar = inst.w j + ∑ i ∈ E₁, inst.w i := by
    rw [earlyWeight_def, ← hins,
      Finset.sum_insert (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self j))]
  have hle₁ : ∑ i ∈ E₁, inst.w i ≤ reducedEarlyWeight inst j true jobs s'Star :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun i _ _ ↦ inst.w_nonneg i).trans
      (hopt'.2 s' hfeas')
  have hE₂sub : ∀ i ∈ reducedEarlyJobs inst j true jobs s'Star, i ∈ jobs.erase j :=
    fun i hi ↦ (mem_reducedEarlyJobs_iff.mp hi).1
  obtain ⟨s, hfeas, hsub⟩ :=
    (reduction_theorem_early inst hnodup hj hE₂sub).mpr ⟨s'Star, hopt'.1, Finset.Subset.rfl⟩
  have hsum₂ := sum_le_earlyWeight_of_subset inst hsub
  rw [Finset.sum_insert (fun hm ↦ hnodup.not_mem_erase (hE₂sub j hm)),
    ← reducedEarlyWeight_def] at hsum₂
  linarith [hopt.2 s hfeas]

/-- Optimal-weight equivalence for the tardy-pivot Reduction Theorem (`D_j = \tilde{d}_j`). -/
theorem reduction_theorem_tardy_optimal_weight {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    {jobs sStar s'Star : List ι} (hnodup : jobs.Nodup) {j : ι} (hj : j ∈ jobs)
    (hopt : IsOptimalSchedule inst jobs sStar) (hjT : j ∈ tardyJobs inst jobs sStar)
    (hopt' : IsReducedOptimalSchedule inst j false jobs s'Star) :
    earlyWeight inst jobs sStar = reducedEarlyWeight inst j false jobs s'Star := by
  have hjnotE := Finset.disjoint_right.mp (disjoint_earlyJobs_tardyJobs inst jobs sStar) hjT
  obtain ⟨s', hfeas', hsub'⟩ := (reduction_theorem_tardy inst hnodup hj fun i hi ↦
    (List.mem_erase_of_ne (fun hEq : i = j ↦ hjnotE (hEq ▸ hi))).mpr
      (mem_earlyJobs_iff.mp hi).1).mp ⟨sStar, hopt.1, Finset.Subset.rfl⟩
  have hle₁ : earlyWeight inst jobs sStar ≤ reducedEarlyWeight inst j false jobs s'Star :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun i _ _ ↦ inst.w_nonneg i).trans
      (hopt'.2 s' hfeas')
  obtain ⟨s, hfeas, hsub⟩ := (reduction_theorem_tardy inst hnodup hj
    fun i hi ↦ (mem_reducedEarlyJobs_iff.mp hi).1).mpr ⟨s'Star, hopt'.1, Finset.Subset.rfl⟩
  exact le_antisymm hle₁ ((sum_le_earlyWeight_of_subset inst hsub).trans (hopt.2 s hfeas))

/-! ### Iterated Multi-Job Problem Reduction (Section 4.2) -/

/-- Raw job parameters `(p, d, dTilde, w)` for intermediate reduced scheduling problems. -/
@[ext] structure SchedulingData (ι : Type*) where
  /-- Job processing duration `p_i`. -/
  p : ι → ℝ
  /-- Soft due date `d_i`. -/
  d : ι → ℝ
  /-- Hard deadline `\tilde{d}_i`. -/
  dTilde : ι → ℝ
  /-- Job weight `w_i`. -/
  w : ι → ℝ

/-- Embed an `Instance ι` into `SchedulingData ι`. -/
@[expose] def Instance.toSchedulingData {ι : Type*} (inst : Instance ι) : SchedulingData ι :=
  ⟨inst.p, inst.d, inst.dTilde, inst.w⟩

lemma Instance.toSchedulingData_def {ι : Type*} (inst : Instance ι) :
    inst.toSchedulingData = ⟨inst.p, inst.d, inst.dTilde, inst.w⟩ := rfl
@[simp] lemma Instance.toSchedulingData_apply {ι : Type*} (inst : Instance ι) :
    inst.toSchedulingData = ⟨inst.p, inst.d, inst.dTilde, inst.w⟩ := rfl

/-- Pivot deadline `D_j = d_j` if `isEarly = true` else `\tilde{d}_j` for `SchedulingData`. -/
@[expose] def dataPivotDeadline {ι : Type*} (data : SchedulingData ι) (j : ι) (b : Bool) : ℝ :=
  if b then data.d j else data.dTilde j

lemma dataPivotDeadline_def {ι : Type*} (data : SchedulingData ι) (j : ι) (b : Bool) :
    dataPivotDeadline data j b = if b then data.d j else data.dTilde j := rfl
@[simp] lemma dataPivotDeadline_true {ι : Type*} (data : SchedulingData ι) (j : ι) :
    dataPivotDeadline data j true = data.d j := rfl
@[simp] lemma dataPivotDeadline_false {ι : Type*} (data : SchedulingData ι) (j : ι) :
    dataPivotDeadline data j false = data.dTilde j := rfl

/-- Single-step parameter reduction of `data` upon fixing job `j` as `isEarly`. -/
@[expose] noncomputable def reduceDataStep {ι : Type*} (data : SchedulingData ι) (j : ι)
    (isEarly : Bool) : SchedulingData ι where
  p := data.p
  d := fun i ↦ reduceThreshold (dataPivotDeadline data j isEarly) (data.p j) (data.d i)
  dTilde := fun i ↦
    reduceThreshold (dataPivotDeadline data j isEarly) (data.p j) (data.dTilde i)
  w := data.w

lemma reduceDataStep_def {ι : Type*} (data : SchedulingData ι) (j : ι) (b : Bool) :
    reduceDataStep data j b =
      { p := data.p,
        d := fun i ↦ reduceThreshold (dataPivotDeadline data j b) (data.p j) (data.d i),
        dTilde := fun i ↦ reduceThreshold (dataPivotDeadline data j b) (data.p j) (data.dTilde i),
        w := data.w } := rfl
@[simp] lemma reduceDataStep_p {ι : Type*} (data : SchedulingData ι) (j : ι) (b : Bool) :
    (reduceDataStep data j b).p = data.p := rfl
@[simp] lemma reduceDataStep_d {ι : Type*} (data : SchedulingData ι) (j : ι) (b : Bool) (i : ι) :
    (reduceDataStep data j b).d i =
      reduceThreshold (dataPivotDeadline data j b) (data.p j) (data.d i) := rfl
@[simp] lemma reduceDataStep_dTilde {ι : Type*} (data : SchedulingData ι) (j : ι) (b : Bool)
    (i : ι) : (reduceDataStep data j b).dTilde i =
      reduceThreshold (dataPivotDeadline data j b) (data.p j) (data.dTilde i) := rfl

/-- Iterated reduction of `data` by sequentially fixing each job `j` in `excluded` to `c j`. -/
@[expose] noncomputable def reduceDataList {ι : Type*} (data : SchedulingData ι) (c : ι → Bool) :
    List ι → SchedulingData ι
  | [] => data
  | j :: js => reduceDataList (reduceDataStep data j (c j)) c js

@[simp] lemma reduceDataList_nil {ι : Type*} (data : SchedulingData ι) (c : ι → Bool) :
    reduceDataList data c [] = data := rfl
@[simp] lemma reduceDataList_cons {ι : Type*} (data : SchedulingData ι) (c : ι → Bool)
    (j : ι) (js : List ι) :
    reduceDataList data c (j :: js) = reduceDataList (reduceDataStep data j (c j)) c js := rfl

/-- Schedule feasibility with respect to raw `SchedulingData`. -/
@[expose] def IsDataFeasibleSchedule {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (jobs s : List ι) : Prop :=
  s.Perm jobs ∧ ∀ i ∈ jobs, completionTime data.p s i ≤ data.dTilde i

lemma isDataFeasibleSchedule_def {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (jobs s : List ι) : IsDataFeasibleSchedule data jobs s =
      (s.Perm jobs ∧ ∀ i ∈ jobs, completionTime data.p s i ≤ data.dTilde i) := rfl
@[simp] lemma isDataFeasibleSchedule_iff {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    {jobs s : List ι} : IsDataFeasibleSchedule data jobs s ↔
      s.Perm jobs ∧ ∀ i ∈ jobs, completionTime data.p s i ≤ data.dTilde i := Iff.rfl

/-- Early job set `{i ∈ jobs | C_i^s ≤ data.d i}` with respect to raw `SchedulingData`. -/
@[expose] noncomputable def dataEarlyJobs {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (jobs s : List ι) : Finset ι :=
  jobs.toFinset.filter (fun i ↦ completionTime data.p s i ≤ data.d i)

lemma dataEarlyJobs_def {ι : Type*} [DecidableEq ι] (data : SchedulingData ι) (jobs s : List ι) :
    dataEarlyJobs data jobs s =
      jobs.toFinset.filter (fun i ↦ completionTime data.p s i ≤ data.d i) := rfl
@[simp] lemma mem_dataEarlyJobs_iff {ι : Type*} [DecidableEq ι] {data : SchedulingData ι}
    {jobs s : List ι} {i : ι} :
    i ∈ dataEarlyJobs data jobs s ↔ i ∈ jobs ∧ completionTime data.p s i ≤ data.d i := by
  simp [dataEarlyJobs]

private lemma isDataFeasibleSchedule_perm_jobs {ι : Type*} [DecidableEq ι]
    (data : SchedulingData ι) {jobs₁ jobs₂ s : List ι} (hperm : jobs₁.Perm jobs₂) :
    IsDataFeasibleSchedule data jobs₁ s ↔ IsDataFeasibleSchedule data jobs₂ s :=
  ⟨fun ⟨hp, hd⟩ ↦ ⟨hp.trans hperm, fun i hi ↦ hd i (hperm.symm.subset hi)⟩,
   fun ⟨hp, hd⟩ ↦ ⟨hp.trans hperm.symm, fun i hi ↦ hd i (hperm.subset hi)⟩⟩

private lemma dataEarlyJobs_perm_jobs {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    {jobs₁ jobs₂ s : List ι} (hperm : jobs₁.Perm jobs₂) :
    dataEarlyJobs data jobs₁ s = dataEarlyJobs data jobs₂ s := by ext i; simp [hperm.mem_iff]

/-- Validity condition ensuring each sequential pivot `j` in `excluded` satisfies `p_j ≤ D_j`. -/
@[expose] def CanReduceList {ι : Type*} (data : SchedulingData ι) (c : ι → Bool) :
    List ι → Prop
  | [] => True
  | j :: js =>
    data.p j ≤ dataPivotDeadline data j (c j) ∧ CanReduceList (reduceDataStep data j (c j)) c js

@[simp] lemma canReduceList_nil {ι : Type*} (data : SchedulingData ι) (c : ι → Bool) :
    CanReduceList data c [] := trivial
@[simp] lemma canReduceList_cons {ι : Type*} (data : SchedulingData ι) (c : ι → Bool)
    (j : ι) (js : List ι) : CanReduceList data c (j :: js) ↔
      data.p j ≤ dataPivotDeadline data j (c j) ∧
        CanReduceList (reduceDataStep data j (c j)) c js := Iff.rfl

private theorem isEDD_partition_le' {ι : Type*} {D' : ι → ℝ} {T : ℝ} :
    ∀ {σ : List ι}, IsEDD D' σ →
      σ = σ.filter (fun i ↦ decide (D' i ≤ T)) ++ σ.filter (fun i ↦ decide (¬ D' i ≤ T))
  | [], _ => rfl
  | a :: as, hEDD => by
    obtain ⟨ha, has⟩ := isEDD_cons_iff.mp hEDD
    by_cases haT : D' a ≤ T
    · rw [List.filter_cons_of_pos (by simp [haT]),
        List.filter_cons_of_neg (by simp [haT]), List.cons_append]
      exact congrArg (a :: ·) (isEDD_partition_le' has)
    · have hfnil : as.filter (fun i ↦ decide (D' i ≤ T)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hxt ↦ haT ((ha x hx).trans (of_decide_eq_true hxt))
      rw [List.filter_cons_of_neg (by simp [haT]), hfnil,
        List.filter_cons_of_pos (by simp [haT]), List.nil_append]
      exact congrArg (a :: ·) ((isEDD_partition_le' has).trans (by rw [hfnil, List.nil_append]))

private theorem completionTime_getLast_eq_makespan' {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    ∀ {l : List ι} (hne : l ≠ []), l.Nodup → completionTime p l (l.getLast hne) = makespan p l
  | [], hne, _ => (hne rfl).elim
  | [x], _, _ => by simp [completionTime, prefixThrough]
  | x :: y :: ys, _, hnodup => by
    obtain ⟨hxnot, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
    have hxne : x ≠ (y :: ys).getLast hne' := fun hEq ↦ hxnot (hEq ▸ List.getLast_mem hne')
    rw [List.getLast_cons hne', completionTime_cons_of_ne p hxne,
      completionTime_getLast_eq_makespan' p hne' hnodup', ← makespan_cons]

private theorem forward_data_reduction {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (hp : ∀ i, 0 ≤ data.p i) {jobs s : List ι} (hnodup : jobs.Nodup) {j : ι} (hj : j ∈ jobs)
    (isEarly : Bool) (hfeas : IsDataFeasibleSchedule data jobs s)
    (hjD : completionTime data.p s j ≤ dataPivotDeadline data j isEarly)
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j)
    (hE'early : ∀ i ∈ E', i ∈ dataEarlyJobs data jobs s) :
    IsDataFeasibleSchedule (reduceDataStep data j isEarly) (jobs.erase j) (s.erase j) ∧
      E' ⊆ dataEarlyJobs (reduceDataStep data j isEarly) (jobs.erase j) (s.erase j) := by
  obtain ⟨l₁, l₂, hs_eq⟩ := List.append_of_mem (hfeas.1.symm.subset hj)
  have hnodup_app : (l₁ ++ j :: l₂).Nodup := hs_eq ▸ (hfeas.1.nodup_iff.mpr hnodup)
  have hjnot₁ : j ∉ l₁ := fun hm ↦
    (List.nodup_append.mp hnodup_app).2.2 j hm j List.mem_cons_self rfl
  have herase_eq : s.erase j = l₁ ++ l₂ := by
    rw [hs_eq, List.erase_append_right (j :: l₂) hjnot₁, List.erase_cons_head]
  have hCj : completionTime data.p s j = makespan data.p l₁ + data.p j := by
    rw [hs_eq]; simpa [List.append_assoc] using completionTime_append_singleton data.p hjnot₁
  have hmk₁ : makespan data.p l₁ ≤ dataPivotDeadline data j isEarly - data.p j := by linarith
  have hbound : ∀ (x : ι → ℝ) (i : ι), i ∈ jobs.erase j → completionTime data.p s i ≤ x i →
      completionTime data.p (s.erase j) i ≤
        reduceThreshold (dataPivotDeadline data j isEarly) (data.p j) (x i) := by
    intro x i hi hci
    have his : i ∈ l₁ ++ j :: l₂ := hs_eq ▸ hfeas.1.symm.subset (List.mem_of_mem_erase hi)
    have hij : i ≠ j := fun hEq ↦ hnodup.not_mem_erase (hEq ▸ hi)
    rcases List.mem_append.mp his with hil₁ | hil₂
    · have hci_mk : completionTime data.p l₁ i ≤ makespan data.p l₁ := by
        obtain ⟨a₁, a₂, hl₁_eq⟩ := List.append_of_mem hil₁
        have hinota₁ : i ∉ a₁ := fun hm ↦
          (List.nodup_append.mp (hl₁_eq ▸ (List.nodup_append.mp hnodup_app).1)).2.2
            i hm i List.mem_cons_self rfl
        rw [hl₁_eq]
        have hc_a : completionTime data.p (a₁ ++ i :: a₂) i = makespan data.p a₁ + data.p i := by
          simpa [List.append_assoc] using completionTime_append_singleton data.p hinota₁
        have := makespan_nonneg (p := data.p) (π := a₂) fun z _ ↦ hp z
        rw [hc_a, makespan_append, makespan_cons]; linarith
      have hci' : completionTime data.p l₁ i ≤ x i := by
        rwa [hs_eq, completionTime_append_of_mem_left data.p hil₁] at hci
      rw [herase_eq, completionTime_append_of_mem_left data.p hil₁, reduceThreshold_def]
      split_ifs <;> [exact le_min hci' (hci_mk.trans hmk₁); linarith]
    · have hinotl₁ : i ∉ l₁ := fun hm ↦ (List.nodup_append.mp hnodup_app).2.2 i hm i hil₂ rfl
      have hsub_eq : completionTime data.p (s.erase j) i =
        completionTime data.p s i - data.p j := by
        rw [herase_eq, hs_eq, completionTime_append_of_not_mem_left data.p hinotl₁,
          completionTime_append_of_not_mem_left data.p hinotl₁,
          completionTime_cons_of_ne data.p hij.symm]; ring
      rw [hsub_eq, reduceThreshold_def]
      split_ifs <;> [exact le_min (by linarith [hp j]) (by linarith); exact sub_le_sub_right hci _]
  exact ⟨⟨hfeas.1.erase j,
    fun i hi ↦ hbound data.dTilde i hi (hfeas.2 i (List.mem_of_mem_erase hi))⟩,
    fun i hiE' ↦ mem_dataEarlyJobs_iff.mpr ⟨hE'sub i hiE',
      hbound data.d i (hE'sub i hiE') (mem_dataEarlyJobs_iff.mp (hE'early i hiE')).2⟩⟩

private theorem backward_data_reduction {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (hp : ∀ i, 0 ≤ data.p i) (hd : ∀ i, data.d i ≤ data.dTilde i)
    {jobs : List ι} (hnodup : jobs.Nodup) {j : ι} (hj : j ∈ jobs) (isEarly : Bool)
    (hcan : data.p j ≤ dataPivotDeadline data j isEarly) {s' : List ι}
    (hfeas' : IsDataFeasibleSchedule (reduceDataStep data j isEarly) (jobs.erase j) s')
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j)
    (hE'early : E' ⊆ dataEarlyJobs (reduceDataStep data j isEarly) (jobs.erase j) s') :
    ∃ s : List ι, IsDataFeasibleSchedule data jobs s ∧
      completionTime data.p s j ≤ dataPivotDeadline data j isEarly ∧
      E' ⊆ dataEarlyJobs data jobs s := by
  let Dj := dataPivotDeadline data j isEarly; let pj := data.p j
  let D : ι → ℝ := fun i ↦ if i ∈ E' then data.d i else data.dTilde i
  let D' : ι → ℝ := fun i ↦ reduceThreshold Dj pj (D i); let N' := jobs.erase j
  let σ' := eddSort D' N'
  have hFrom_σ' : IsDeadlineFeasibleFrom data.p D' 0 σ' :=
    isDeadlineFeasibleFrom_eddSort_of_perm hp hfeas'.1 (hnodup.erase j) fun i hi ↦ by
      rw [zero_add]; dsimp only [D', D]; split_ifs with hiE'
      · exact (mem_dataEarlyJobs_iff.mp (hE'early hiE')).2
      · exact hfeas'.2 i (hfeas'.1.subset hi)
  have hnodup_σ' : σ'.Nodup := (eddSort_perm D' N').nodup_iff.mpr (hnodup.erase j)
  let σ₁ := σ'.filter (fun i ↦ decide (D' i ≤ Dj - pj))
  let σ₂ := σ'.filter (fun i ↦ decide (¬ D' i ≤ Dj - pj))
  have hsplit : σ' = σ₁ ++ σ₂ := isEDD_partition_le' (isEDD_eddSort D' N')
  let s := σ₁ ++ [j] ++ σ₂
  have hperm_s : s.Perm jobs :=
    (hsplit ▸ (by simp [List.append_assoc, List.perm_middle] :
      (σ₁ ++ [j] ++ σ₂).Perm (j :: (σ₁ ++ σ₂)))).trans
      ((List.Perm.cons j (eddSort_perm D' N')).trans (List.perm_cons_erase hj).symm)
  have hjnot_σ' : j ∉ σ' := fun hm ↦ hnodup.not_mem_erase ((eddSort_perm D' N').subset hm)
  have hjnot_σ₁ : j ∉ σ₁ := fun hm ↦ hjnot_σ' (List.mem_of_mem_filter hm)
  have hmk_σ₁ : makespan data.p σ₁ ≤ Dj - pj := by
    cases hσ₁ : σ₁ with
    | nil => rw [makespan_nil]; linarith
    | cons a as =>
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      have hlast : (a :: as).getLast hne ∈ σ₁ := hσ₁.symm ▸ List.getLast_mem hne
      have hsplit_σ' : (σ₁ ++ σ₂).Nodup := hsplit ▸ hnodup_σ'
      have hFrom_σ₁ := ((isDeadlineFeasibleFrom_append_iff hsplit_σ').mp (hsplit ▸ hFrom_σ')).1
      rw [← completionTime_getLast_eq_makespan' data.p hne
        (hσ₁ ▸ (List.nodup_append.mp hsplit_σ').1)]
      exact (by simpa [hσ₁] using hFrom_σ₁ _ hlast :
        completionTime data.p (a :: as) ((a :: as).getLast hne) ≤
          D' ((a :: as).getLast hne)).trans (by simpa [σ₁] using (List.mem_filter.mp hlast).2)
  have hCj_s : completionTime data.p s j ≤ Dj := by
    dsimp only [s]; rw [completionTime_append_singleton data.p hjnot_σ₁]; linarith
  have hci_D : ∀ i ∈ N', completionTime data.p s i ≤ D i := by
    intro i hiN'
    have hiσ' : i ∈ σ' := (eddSort_perm D' N').mem_iff.mpr hiN'
    have hsplit_σ' : (σ₁ ++ σ₂).Nodup := hsplit ▸ hnodup_σ'
    have hFrom_app := (isDeadlineFeasibleFrom_append_iff hsplit_σ').mp (hsplit ▸ hFrom_σ')
    rw [hsplit] at hiσ'
    rcases List.mem_append.mp hiσ' with hi₁ | hi₂
    · have hcD' : completionTime data.p σ₁ i ≤ reduceThreshold Dj pj (D i) := by
        simpa using hFrom_app.1 i hi₁
      dsimp only [s]; rw [List.append_assoc, completionTime_append_of_mem_left data.p hi₁]
      rw [reduceThreshold_def] at hcD'
      split_ifs at hcD' <;> [exact hcD'.trans (min_le_left _ _); linarith [hp j]]
    · have hD'_gt : Dj - pj < D' i := lt_of_not_ge (by simpa [σ₂] using (List.mem_filter.mp hi₂).2)
      have hci_σ₂ : makespan data.p σ₁ + completionTime data.p σ₂ i ≤ D' i := by
        simpa using hFrom_app.2 i hi₂
      have hinot_σ₁ : i ∉ σ₁ := fun hm ↦ (List.nodup_append.mp hsplit_σ').2.2 i hm i hi₂ rfl
      have hji : j ≠ i := fun hEq ↦ hjnot_σ' (hEq ▸ ((eddSort_perm D' N').mem_iff.mpr hiN'))
      dsimp only [s]; rw [List.append_assoc, List.singleton_append,
        completionTime_append_of_not_mem_left data.p hinot_σ₁,
        completionTime_cons_of_ne data.p hji, ← add_assoc]
      have hD'_def : D' i = reduceThreshold Dj pj (D i) := rfl
      rw [reduceThreshold_def] at hD'_def
      split_ifs at hD'_def
      · exfalso; linarith [hD'_def ▸ hD'_gt, min_le_right (D i) (Dj - pj)]
      · linarith
  refine ⟨s, ⟨hperm_s, fun i hi ↦ ?_⟩, hCj_s, fun i hiE' ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; dsimp only [Dj, dataPivotDeadline] at hCj_s
      split_ifs at hCj_s <;> [exact hCj_s.trans (hd i); exact hCj_s]
    · have hle := hci_D i ((List.mem_erase_of_ne hij).mpr hi)
      dsimp only [D] at hle; split_ifs at hle <;> [exact hle.trans (hd i); exact hle]
  · have hiN' := hE'sub i hiE'
    have hle := hci_D i hiN'; dsimp only [D] at hle; split_ifs at hle
    exact mem_dataEarlyJobs_iff.mpr ⟨List.mem_of_mem_erase hiN', hle⟩

/-- Single-step reduction equivalence on `SchedulingData`. -/
theorem single_step_data_reduction {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (hp : ∀ i, 0 ≤ data.p i) (hd : ∀ i, data.d i ≤ data.dTilde i)
    {jobs : List ι} (hnodup : jobs.Nodup) {j : ι} (hj : j ∈ jobs) (isEarly : Bool)
    (hcan : data.p j ≤ dataPivotDeadline data j isEarly)
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j) :
    (∃ s : List ι, IsDataFeasibleSchedule data jobs s ∧
      (isEarly = true → j ∈ dataEarlyJobs data jobs s) ∧ E' ⊆ dataEarlyJobs data jobs s) ↔
    (∃ s' : List ι, IsDataFeasibleSchedule (reduceDataStep data j isEarly) (jobs.erase j) s' ∧
      E' ⊆ dataEarlyJobs (reduceDataStep data j isEarly) (jobs.erase j) s') := by
  refine ⟨fun ⟨s, hfeas, hjE, hsub⟩ ↦ ?_, fun ⟨s', hfeas', hsub'⟩ ↦ ?_⟩
  · have hjD : completionTime data.p s j ≤ dataPivotDeadline data j isEarly := by
      cases isEarly <;> [exact hfeas.2 j hj; exact (mem_dataEarlyJobs_iff.mp (hjE rfl)).2]
    obtain ⟨hfeas', hsub'⟩ :=
      forward_data_reduction data hp hnodup hj isEarly hfeas hjD hE'sub (fun i hi ↦ hsub hi)
    exact ⟨s.erase j, hfeas', hsub'⟩
  · obtain ⟨s, hfeas, hjD, hsub⟩ :=
      backward_data_reduction data hp hd hnodup hj isEarly hcan hfeas' hE'sub hsub'
    refine ⟨s, hfeas, fun his ↦ ?_, hsub⟩
    subst his; exact mem_dataEarlyJobs_iff.mpr ⟨hj, hjD⟩

private lemma mem_of_mem_foldl_erase {ι : Type*} [DecidableEq ι] :
    ∀ (l jobs : List ι) {i : ι}, i ∈ l.foldl List.erase jobs → i ∈ jobs
  | [], _, _, hi => hi
  | _ :: js, _, _, hi => List.mem_of_mem_erase (mem_of_mem_foldl_erase js _ hi)

/-- Any duplicate-free sublist `excluded` of `jobs` realized with `c j = true` jobs early in
some feasible schedule satisfies `CanReduceList data c excluded`. -/
theorem canReduceList_of_exists_feasible {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (hp : ∀ i, 0 ≤ data.p i) {jobs excluded : List ι} (hnodup : jobs.Nodup)
    (hex_nodup : excluded.Nodup) (hex_sub : ∀ j ∈ excluded, j ∈ jobs) (c : ι → Bool)
    (hex : ∃ s : List ι, IsDataFeasibleSchedule data jobs s ∧
      ∀ j ∈ excluded, c j = true → j ∈ dataEarlyJobs data jobs s) :
    CanReduceList data c excluded := by
  induction excluded generalizing data jobs with
  | nil => exact canReduceList_nil data c
  | cons j js ih =>
    obtain ⟨hj_not_js, hjs_nodup⟩ := List.nodup_cons.mp hex_nodup
    have hj_jobs : j ∈ jobs := hex_sub j List.mem_cons_self
    have hjs_sub : ∀ k ∈ js, k ∈ jobs.erase j := fun k hk ↦
      (List.mem_erase_of_ne (fun hEq : k = j ↦ hj_not_js (hEq ▸ hk))).mpr
        (hex_sub k (List.mem_cons_of_mem j hk))
    obtain ⟨s, hfeas, hexEarly⟩ := hex
    obtain ⟨l₁, l₂, hs_eq⟩ := List.append_of_mem (hfeas.1.symm.subset hj_jobs)
    have hjnot₁ : j ∉ l₁ := fun hm ↦
      (List.nodup_append.mp (hs_eq ▸ (hfeas.1.nodup_iff.mpr hnodup))).2.2
        j hm j List.mem_cons_self rfl
    have hCj : completionTime data.p s j = makespan data.p l₁ + data.p j := by
      rw [hs_eq]; simpa [List.append_assoc] using completionTime_append_singleton data.p hjnot₁
    have hmk₁ : 0 ≤ makespan data.p l₁ := makespan_nonneg fun z _ ↦ hp z
    have hjD : completionTime data.p s j ≤ dataPivotDeadline data j (c j) := by
      cases hcj : c j <;> simp only [dataPivotDeadline_false, dataPivotDeadline_true]
      · exact hfeas.2 j hj_jobs
      · exact (mem_dataEarlyJobs_iff.mp (hexEarly j List.mem_cons_self hcj)).2
    obtain ⟨hfeas₁, hE'₁⟩ := forward_data_reduction data hp hnodup hj_jobs (c j) hfeas hjD
      (E' := js.toFinset.filter (fun k ↦ c k = true))
      (fun i hi ↦ hjs_sub i (List.mem_toFinset.mp (Finset.mem_filter.mp hi).1))
      (fun i hi ↦ hexEarly i (List.mem_cons_of_mem j
        (List.mem_toFinset.mp (Finset.mem_filter.mp hi).1)) (Finset.mem_filter.mp hi).2)
    exact ⟨by linarith, ih (reduceDataStep data j (c j)) hp (hnodup.erase j) hjs_nodup hjs_sub
      ⟨s.erase j, hfeas₁, fun k hk hck ↦
        hE'₁ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk, hck⟩)⟩⟩

/-- Iterated multi-job reduction theorem: sequentially excluding `excluded` from `jobs` preserves
schedule feasibility and early subsets `E'` on `excluded.foldl List.erase jobs`. -/
theorem iterated_reduction_theorem {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (hp : ∀ i, 0 ≤ data.p i) (hd : ∀ i, data.d i ≤ data.dTilde i)
    {jobs excluded : List ι} (hnodup : jobs.Nodup) (hex_nodup : excluded.Nodup)
    (hex_sub : ∀ j ∈ excluded, j ∈ jobs) (c : ι → Bool)
    (hcan : CanReduceList data c excluded)
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ excluded.foldl List.erase jobs) :
    (∃ s : List ι, IsDataFeasibleSchedule data jobs s ∧
      (∀ j ∈ excluded, c j = true → j ∈ dataEarlyJobs data jobs s) ∧
      E' ⊆ dataEarlyJobs data jobs s) ↔
    (∃ s' : List ι, IsDataFeasibleSchedule (reduceDataList data c excluded)
        (excluded.foldl List.erase jobs) s' ∧
      E' ⊆ dataEarlyJobs (reduceDataList data c excluded)
        (excluded.foldl List.erase jobs) s') := by
  induction excluded generalizing data jobs with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj_not_js, hjs_nodup⟩ := List.nodup_cons.mp hex_nodup
    have hj_jobs : j ∈ jobs := hex_sub j List.mem_cons_self
    have hjs_sub : ∀ k ∈ js, k ∈ jobs.erase j := fun k hk ↦
      (List.mem_erase_of_ne (fun hEq : k = j ↦ hj_not_js (hEq ▸ hk))).mpr
        (hex_sub k (List.mem_cons_of_mem j hk))
    rw [canReduceList_cons] at hcan; obtain ⟨hcan_j, hcan_js⟩ := hcan
    let data₁ := reduceDataStep data j (c j); let jobs₁ := jobs.erase j
    have hE'sub₁ : ∀ i ∈ E', i ∈ js.foldl List.erase jobs₁ := by simpa [jobs₁] using hE'sub
    let E₁ : Finset ι := E' ∪ js.toFinset.filter (fun k ↦ c k = true)
    have hstep := single_step_data_reduction data hp hd hnodup hj_jobs (c j) hcan_j
      (E' := E₁) fun i hi ↦ (Finset.mem_union.mp hi).elim
        (fun h ↦ mem_of_mem_foldl_erase js jobs₁ (hE'sub₁ i h))
        (fun h ↦ hjs_sub i (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))
    have hih := ih data₁ hp (fun i ↦ reduceThreshold_mono (hd i))
      (hnodup.erase j) hjs_nodup hjs_sub hcan_js hE'sub₁
    simp only [reduceDataList_cons, List.foldl_cons]
    refine ⟨fun ⟨s, hfeas, hExEarly, hE'Early⟩ ↦ ?_, fun ⟨s', hfeas', hE'Early'⟩ ↦ ?_⟩
    · obtain ⟨s₁, hfeas₁, hE₁Early₁⟩ := hstep.mp ⟨s, hfeas, hExEarly j List.mem_cons_self,
        fun i hi ↦ (Finset.mem_union.mp hi).elim (fun h ↦ hE'Early h) fun h ↦
          hExEarly i (List.mem_cons_of_mem j (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))
            (Finset.mem_filter.mp h).2⟩
      exact hih.mp ⟨s₁, hfeas₁, fun k hk hck ↦ hE₁Early₁ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk, hck⟩)),
        Finset.Subset.trans Finset.subset_union_left hE₁Early₁⟩
    · obtain ⟨s₁, hfeas₁, hjsEarly₁, hE'Early₁⟩ := hih.mpr ⟨s', hfeas', hE'Early'⟩
      obtain ⟨s, hfeas, hjEarly, hE₁Early⟩ := hstep.mpr ⟨s₁, hfeas₁, fun i hi ↦
        (Finset.mem_union.mp hi).elim (fun h ↦ hE'Early₁ h) fun h ↦
          hjsEarly₁ i (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
            (Finset.mem_filter.mp h).2⟩
      refine ⟨s, hfeas, fun k hk hck ↦ ?_, Finset.Subset.trans Finset.subset_union_left hE₁Early⟩
      rcases List.mem_cons.mp hk with rfl | hkjs
      · exact hjEarly hck
      · exact hE₁Early (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hkjs, hck⟩))

/-- Unconditional iterated multi-job reduction equivalence: feasibility and early-subset
realizability on `jobs` are equivalent to `CanReduceList data c excluded` together with
feasibility and early-subset realizability on the reduced problem. -/
theorem iterated_reduction_theorem_iff {ι : Type*} [DecidableEq ι] (data : SchedulingData ι)
    (hp : ∀ i, 0 ≤ data.p i) (hd : ∀ i, data.d i ≤ data.dTilde i)
    {jobs excluded : List ι} (hnodup : jobs.Nodup) (hex_nodup : excluded.Nodup)
    (hex_sub : ∀ j ∈ excluded, j ∈ jobs) (c : ι → Bool)
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ excluded.foldl List.erase jobs) :
    (∃ s : List ι, IsDataFeasibleSchedule data jobs s ∧
      (∀ j ∈ excluded, c j = true → j ∈ dataEarlyJobs data jobs s) ∧
      E' ⊆ dataEarlyJobs data jobs s) ↔
    (CanReduceList data c excluded ∧
      ∃ s' : List ι, IsDataFeasibleSchedule (reduceDataList data c excluded)
          (excluded.foldl List.erase jobs) s' ∧
        E' ⊆ dataEarlyJobs (reduceDataList data c excluded)
          (excluded.foldl List.erase jobs) s') := by
  refine ⟨fun ⟨s, hfeas, hexEarly, hE'Early⟩ ↦ ?_, fun ⟨hcan, hred⟩ ↦
    (iterated_reduction_theorem data hp hd hnodup hex_nodup hex_sub c hcan hE'sub).mpr hred⟩
  have hcan :=
    canReduceList_of_exists_feasible data hp hnodup hex_nodup hex_sub c ⟨s, hfeas, hexEarly⟩
  exact ⟨hcan, (iterated_reduction_theorem data hp hd hnodup hex_nodup hex_sub c hcan hE'sub).mp
    ⟨s, hfeas, hexEarly, hE'Early⟩⟩

/-! ### Algorithm 2: ILP Prediction Refinement (`\label{alg:ILP}`, Section 4.2) -/

/-- Sort `jobs` in non-descending order of prediction uncertainty `|Pr j - 1 / 2|`. -/
@[expose] noncomputable def refineSort {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) : List ι :=
  eddSort (fun j ↦ |Pr j - 1 / 2|) jobs

lemma refineSort_def {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) :
    refineSort Pr jobs = eddSort (fun j ↦ |Pr j - 1 / 2|) jobs := rfl
theorem refineSort_perm {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) :
    (refineSort Pr jobs).Perm jobs := eddSort_perm _ jobs
@[simp] theorem length_refineSort {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) :
    (refineSort Pr jobs).length = jobs.length := length_eddSort _ jobs
@[simp] theorem mem_refineSort {ι : Type*} {Pr : ι → ℝ} {jobs : List ι} {j : ι} :
    j ∈ refineSort Pr jobs ↔ j ∈ jobs := mem_eddSort

/-- First `γ` least-confident jobs `N'` selected for ILP refinement. -/
@[expose] noncomputable def refineSelected {ι : Type*} (Pr : ι → ℝ) (jobs : List ι)
    (γ : ℕ) : List ι := (refineSort Pr jobs).take γ

lemma refineSelected_def {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ) :
    refineSelected Pr jobs γ = (refineSort Pr jobs).take γ := rfl

/-- Remaining high-confidence jobs `N \setminus N'` excluded from the ILP subproblem. -/
@[expose] noncomputable def refineExcluded {ι : Type*} (Pr : ι → ℝ) (jobs : List ι)
    (γ : ℕ) : List ι := (refineSort Pr jobs).drop γ

lemma refineExcluded_def {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ) :
    refineExcluded Pr jobs γ = (refineSort Pr jobs).drop γ := rfl

/-- Reduced `SchedulingData` obtained by fixing `refineExcluded Pr jobs γ` to `cApr`. -/
@[expose] noncomputable def refineReducedData {ι : Type*} (inst : Instance ι) (cApr : ι → Bool)
    (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ) : SchedulingData ι :=
  reduceDataList inst.toSchedulingData cApr (refineExcluded Pr jobs γ)

lemma refineReducedData_def {ι : Type*} (inst : Instance ι) (cApr : ι → Bool) (Pr : ι → ℝ)
    (jobs : List ι) (γ : ℕ) : refineReducedData inst cApr Pr jobs γ =
      reduceDataList inst.toSchedulingData cApr (refineExcluded Pr jobs γ) := rfl

/-- Algorithm 2 (`Refine` function, `\label{alg:ILP}`, lines 313–324). -/
@[expose] noncomputable def refine {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (cApr : ι → Bool) (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ)
    (ilpSolve : SchedulingData ι → List ι → ℝ → Option (ι → Bool)) (β : ℝ) : ι → Bool :=
  match ilpSolve (refineReducedData inst cApr Pr jobs γ) (refineSelected Pr jobs γ) β with
  | none => cApr
  | some s => fun j ↦ if j ∈ refineSelected Pr jobs γ then s j else cApr j

lemma refine_def {ι : Type*} [DecidableEq ι] (inst : Instance ι) (cApr : ι → Bool) (Pr : ι → ℝ)
    (jobs : List ι) (γ : ℕ) (ilpSolve : SchedulingData ι → List ι → ℝ → Option (ι → Bool))
    (β : ℝ) : refine inst cApr Pr jobs γ ilpSolve β =
      match ilpSolve (refineReducedData inst cApr Pr jobs γ) (refineSelected Pr jobs γ) β with
      | none => cApr
      | some s => fun j ↦ if j ∈ refineSelected Pr jobs γ then s j else cApr j := rfl

/-- Concatenating `refineSelected` and `refineExcluded` yields a permutation of `jobs`. -/
theorem refine_selected_append_excluded_perm {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ) :
    (refineSelected Pr jobs γ ++ refineExcluded Pr jobs γ).Perm jobs := by
  rw [refineSelected_def, refineExcluded_def, List.take_append_drop]; exact refineSort_perm Pr jobs

/-- The number of jobs selected for ILP refinement is `min γ jobs.length`. -/
theorem refine_selected_length {ι : Type*} (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ) :
    (refineSelected Pr jobs γ).length = min γ jobs.length := by
  rw [refineSelected_def, List.length_take, length_refineSort]

/-- When `ilpSolve` returns `none`, `refine` leaves the initial predictions `cApr` unchanged. -/
theorem refine_eq_of_none {ι : Type*} [DecidableEq ι] (inst : Instance ι) (cApr : ι → Bool)
    (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ)
    (ilpSolve : SchedulingData ι → List ι → ℝ → Option (ι → Bool)) (β : ℝ)
    (hnone : ilpSolve (refineReducedData inst cApr Pr jobs γ)
      (refineSelected Pr jobs γ) β = none) :
    refine inst cApr Pr jobs γ ilpSolve β = cApr := by
  rw [refine_def, hnone]

/-- On duplicate-free `jobs`, `refine` preserves `cApr` on every excluded job. -/
theorem refine_agrees_on_excluded {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (cApr : ι → Bool) (Pr : ι → ℝ) (jobs : List ι) (γ : ℕ)
    (ilpSolve : SchedulingData ι → List ι → ℝ → Option (ι → Bool)) (β : ℝ)
    (hnodup : jobs.Nodup) {j : ι} (hj : j ∈ refineExcluded Pr jobs γ) :
    refine inst cApr Pr jobs γ ilpSolve β j = cApr j := by
  have hjnot : j ∉ refineSelected Pr jobs γ := fun hmem ↦
    (List.nodup_append.mp
      ((refine_selected_append_excluded_perm Pr jobs γ).nodup_iff.mpr hnodup)).2.2 j hmem j hj rfl
  rw [refine_def]
  cases ilpSolve (refineReducedData inst cApr Pr jobs γ) (refineSelected Pr jobs γ) β with
  | none => rfl
  | some s => exact ite_eq_right_iff.mpr fun h ↦ (hjnot h).elim

private lemma perm_foldl_erase_of_append_perm {ι : Type*} [DecidableEq ι] :
    ∀ {ys l xs : List ι}, (ys ++ l).Perm xs → xs.Nodup → ys.Perm (l.foldl List.erase xs)
  | ys, [], xs, hperm, _ => by simpa using hperm
  | ys, a :: as, xs, hperm, hnodup => by
    have ha : a ∈ xs := hperm.subset (List.mem_append_right ys List.mem_cons_self)
    simpa using perm_foldl_erase_of_append_perm
      (((List.perm_middle (a := a) (l₁ := ys) (l₂ := as)).symm.trans
        (hperm.trans (List.perm_cons_erase ha))).cons_inv) (hnodup.erase a)

/-- Realizability of refined predictions: if `CanReduceList` holds for the excluded jobs and
`ilpSolve` returns a decision assignment `sIlp` realized by a feasible schedule of the reduced
subproblem, then `refine` is realized by a feasible schedule of `inst` on `jobs`. -/
theorem refine_realizable_of_reduced_feasible {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (cApr : ι → Bool) (Pr : ι → ℝ) {jobs : List ι} (hnodup : jobs.Nodup) (γ : ℕ)
    (ilpSolve : SchedulingData ι → List ι → ℝ → Option (ι → Bool)) (β : ℝ)
    {sIlp : ι → Bool}
    (hcan : CanReduceList inst.toSchedulingData cApr (refineExcluded Pr jobs γ))
    (hilp : ilpSolve (refineReducedData inst cApr Pr jobs γ)
      (refineSelected Pr jobs γ) β = some sIlp)
    (hred : ∃ s' : List ι,
      IsDataFeasibleSchedule (refineReducedData inst cApr Pr jobs γ)
        (refineSelected Pr jobs γ) s' ∧
      ∀ j ∈ refineSelected Pr jobs γ, sIlp j = true →
        j ∈ dataEarlyJobs (refineReducedData inst cApr Pr jobs γ)
          (refineSelected Pr jobs γ) s') :
    ∃ s : List ι, IsFeasibleSchedule inst jobs s ∧
      ∀ j ∈ jobs, refine inst cApr Pr jobs γ ilpSolve β j = true →
        j ∈ earlyJobs inst jobs s := by
  let selected := refineSelected Pr jobs γ; let excluded := refineExcluded Pr jobs γ
  let data' := refineReducedData inst cApr Pr jobs γ
  have hperm_app := refine_selected_append_excluded_perm Pr jobs γ
  have hex_nodup : excluded.Nodup := (List.nodup_append.mp (hperm_app.nodup_iff.mpr hnodup)).2.1
  have hex_sub : ∀ j ∈ excluded, j ∈ jobs := fun j hj ↦
    hperm_app.subset (List.mem_append_right selected hj)
  have hperm_rem := perm_foldl_erase_of_append_perm hperm_app hnodup
  obtain ⟨s', hfeas', hEarly'⟩ := hred
  let E' : Finset ι := selected.toFinset.filter (fun j ↦ sIlp j = true)
  obtain ⟨s, hfeas, hExEarly, hE'Early_s⟩ :=
    (iterated_reduction_theorem inst.toSchedulingData (fun i ↦ le_of_lt (inst.p_pos i))
      inst.d_le_dTilde hnodup hex_nodup hex_sub cApr hcan (E' := E')
      (fun i hi ↦ hperm_rem.subset (List.mem_toFinset.mp (Finset.mem_filter.mp hi).1))).mpr
      ⟨s', (isDataFeasibleSchedule_perm_jobs data' hperm_rem).mp hfeas', fun i hi ↦ by
        obtain ⟨hisel, hsi⟩ := Finset.mem_filter.mp hi
        exact (dataEarlyJobs_perm_jobs data' hperm_rem).subset
          (hEarly' i (List.mem_toFinset.mp hisel) hsi)⟩
  refine ⟨s, hfeas, fun j hj hcref ↦ ?_⟩
  rw [refine_def, hilp] at hcref; dsimp only at hcref
  split_ifs at hcref with hjsel
  · exact hE'Early_s (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hjsel, hcref⟩)
  · exact hExEarly j ((List.mem_append.mp (hperm_app.symm.subset hj)).resolve_left hjsel) hcref

/-- Feasibility guarantee for Algorithm 3 (`schedAlgo`) applied to the refined predictions of
Algorithm 2 (`refine`): whenever `jobs` admits a feasible schedule, `schedAlgo` on the output
of `refine` succeeds and returns a feasible schedule. -/
theorem schedAlgo_refine_feasible {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    (cApr : ι → Bool) (Pr : ι → ℝ) {jobs : List ι} (hnodup : jobs.Nodup) (γ : ℕ)
    (ilpSolve : SchedulingData ι → List ι → ℝ → Option (ι → Bool)) (β : ℝ)
    (hex : ∃ s : List ι, IsFeasibleSchedule inst jobs s) :
    ∃ sAlgo : List ι,
      schedAlgo inst jobs (refine inst cApr Pr jobs γ ilpSolve β) = some sAlgo ∧
        IsFeasibleSchedule inst jobs sAlgo :=
  schedAlgo_feasible inst hnodup _ hex

private lemma fin3_mergeSort_eq (le : Fin 3 → Fin 3 → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htot : ∀ a b, (le a b || le b a) = true)
    (h01 : le 0 1 = false) (h12 : le 1 2 = true) (h02 : le 0 2 = true) :
    [0, 1, 2].mergeSort le = [1, 0, 2] := by
  obtain ⟨a₁, a₂, ha, has, ha_all⟩ := List.mergeSort_cons htrans htot 1 [2]
  rw [List.mergeSort_singleton] at has
  have ha12 : [1, 2].mergeSort le = [1, 2] := by
    rcases List.append_eq_cons_iff.mp has.symm with ⟨rfl, rfl⟩ | ⟨_, rfl, _⟩
    · simpa using ha
    · have h := ha_all 2 List.mem_cons_self; rw [h12] at h; cases h
  obtain ⟨b₁, b₂, hb, hbs, hb_all⟩ := List.mergeSort_cons htrans htot 0 [1, 2]
  rw [ha12] at hbs; have hp := List.pairwise_mergeSort htrans htot [0, 1, 2]; rw [hb] at hp
  rcases b₁ with _ | ⟨x, _ | ⟨y, z⟩⟩
  · simp only [List.nil_append] at hbs; subst hbs; simp [h01] at hp
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hbs
    rcases hbs with ⟨rfl, rfl⟩; exact hb
  · simp only [List.cons_append, List.cons.injEq] at hbs; rcases hbs with ⟨rfl, rfl, _⟩
    have h := hb_all 2 (by simp); rw [h02] at h; cases h

/-- Concrete joint non-vacuity witness on `Fin 3` verifying `CanReduceList`,
`refine_realizable_of_reduced_feasible`, and `schedAlgo_refine_feasible` for Algorithm 2
(`refine`) with `γ = 1`, `β = 1`, and `ilpSolve := fun _ _ _ ↦ some (fun _ ↦ false)`. -/
theorem fin3_refine_intended_domain_witness :
    ∃ (inst : Instance (Fin 3)),
      let jobs : List (Fin 3) := [0, 1, 2]
      let Pr : Fin 3 → ℝ :=
        fun j ↦ if j = 0 then 9 / 10 else if j = 1 then 11 / 20 else 1 / 10
      let cApr : Fin 3 → Bool := classify Pr (1 / 2)
      let ilpSolve : SchedulingData (Fin 3) → List (Fin 3) → ℝ → Option (Fin 3 → Bool) :=
        fun _ _ _ ↦ some (fun _ ↦ false)
      let β : ℝ := 1
      jobs.Nodup ∧
      CanReduceList inst.toSchedulingData cApr (refineExcluded Pr jobs 1) ∧
      (∃ s : List (Fin 3), IsFeasibleSchedule inst jobs s ∧
        ∀ j ∈ jobs, refine inst cApr Pr jobs 1 ilpSolve β j = true →
          j ∈ earlyJobs inst jobs s) ∧
      (∃ sAlgo : List (Fin 3),
        schedAlgo inst jobs (refine inst cApr Pr jobs 1 ilpSolve β) = some sAlgo ∧
          IsFeasibleSchedule inst jobs sAlgo) := by
  let inst : Instance (Fin 3) :=
    { p := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
      d := fun i ↦ if i = 0 then 4 else if i = 1 then 3 else 9
      dTilde := fun i ↦ if i = 0 then 6 else if i = 1 then 7 else 10
      w := fun i ↦ if i = 0 then 5 else if i = 1 then 3 else 2
      p_pos := fun i ↦ by fin_cases i <;> norm_num, p_le_d := fun i ↦ by fin_cases i <;> norm_num
      d_le_dTilde := fun i ↦ by fin_cases i <;> norm_num
      w_nonneg := fun i ↦ by fin_cases i <;> norm_num }
  let jobs : List (Fin 3) := [0, 1, 2]; let β : ℝ := 1
  let Pr : Fin 3 → ℝ := fun j ↦ if j = 0 then 9 / 10 else if j = 1 then 11 / 20 else 1 / 10
  let cApr : Fin 3 → Bool := classify Pr (1 / 2)
  let ilpSolve : SchedulingData (Fin 3) → List (Fin 3) → ℝ → Option (Fin 3 → Bool) :=
    fun _ _ _ ↦ some (fun _ ↦ false)
  have hsort : refineSort Pr jobs = [1, 0, 2] := by
    rw [refineSort_def, eddSort_def]; exact fin3_mergeSort_eq _
      (fun _ _ _ hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (by simp [Pr]; norm_num) (by simp [Pr]; norm_num) (by simp [Pr]; norm_num)
  have hsel : refineSelected Pr jobs 1 = [1] := by rw [refineSelected_def, hsort]; rfl
  have hexcl : refineExcluded Pr jobs 1 = [0, 2] := by rw [refineExcluded_def, hsort]; rfl
  have hc0 : cApr 0 = true := by simp [cApr, classify, Pr]; norm_num
  have hc2 : cApr 2 = false := by simp [cApr, classify, Pr]; norm_num
  have hcan : CanReduceList inst.toSchedulingData cApr (refineExcluded Pr jobs 1) := by
    rw [hexcl, canReduceList_cons, canReduceList_cons]; refine ⟨?_, ?_, trivial⟩
    · rw [hc0]; simp [Instance.toSchedulingData, inst]; norm_num
    · rw [hc0, hc2]; simp [reduceDataStep, reduceThreshold, Instance.toSchedulingData,
      inst]; norm_num
  have hred : ∃ s' : List (Fin 3),
      IsDataFeasibleSchedule (refineReducedData inst cApr Pr jobs 1)
        (refineSelected Pr jobs 1) s' ∧
      ∀ j ∈ refineSelected Pr jobs 1, (fun _ : Fin 3 ↦ false) j = true →
        j ∈ dataEarlyJobs (refineReducedData inst cApr Pr jobs 1)
          (refineSelected Pr jobs 1) s' := by
    rw [hsel]; refine ⟨[1], ⟨List.Perm.refl _, fun i hi ↦ ?_⟩, fun _ _ h ↦ Bool.noConfusion h⟩
    rcases List.mem_singleton.mp hi with rfl
    rw [refineReducedData_def, hexcl, reduceDataList_cons, reduceDataList_cons,
      reduceDataList_nil, hc0, hc2]
    simp [reduceDataStep, reduceThreshold, Instance.toSchedulingData, inst, completionTime,
      prefixThrough, makespan]; norm_num
  obtain ⟨s, hfeas, hreal⟩ := refine_realizable_of_reduced_feasible inst cApr Pr (by decide) 1
    ilpSolve β hcan rfl hred
  exact ⟨inst, by decide, hcan, ⟨s, hfeas, hreal⟩,
    schedAlgo_refine_feasible inst cApr Pr (by decide) 1 ilpSolve β ⟨s, hfeas⟩⟩

end Papers.arxiv_2508_13703
