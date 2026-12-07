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

public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Machine Scheduling $1|\tilde{d}_i|\sum w_i U_i$ and EDF Feasibility

Formalizes the single-machine non-preemptive scheduling problem without idle time from
Section 3 (`\label{sec:Problem Statement}`) and the Earliest Deadline First (EDF) feasibility
and fixed-partition optimality results from Section 4 (`\label{sec:Solution Approach}`) of
Antonov, Šůcha, Janota, and Hůla (`arXiv:2508.13703v2`), built directly on
`PaperLib.Optimization.Scheduling.SingleMachine`.

## Main declarations

- `Papers.«arxiv-2508.13703».Instance`: job parameters `(p, d, dTilde, w)` satisfying
  `0 < p i`, `p i ≤ d i`, `d i ≤ dTilde i`, and `0 ≤ w i`.
- `Papers.«arxiv-2508.13703».completionTime`: completion time `C_i^s` of job `i` in schedule `s`.
- `Papers.«arxiv-2508.13703».earlyJobs`, `Papers.«arxiv-2508.13703».tardyJobs`: the sets `E_s`
  and `T_s` of early and tardy jobs in a schedule `s`.
- `Papers.«arxiv-2508.13703».IsFeasibleSchedule`: schedule feasibility `C_i^s ≤ dTilde i` for
  all `i ∈ jobs`, proved equivalent to `earlyJobs ∪ tardyJobs = jobs.toFinset`.
- `Papers.«arxiv-2508.13703».earlyWeight`, `Papers.«arxiv-2508.13703».IsOptimalSchedule`: the
  maximization objective `f(s) = ∑ i ∈ E_s, w i` and optimality predicate.
- `Papers.«arxiv-2508.13703».isDeadlineFeasibleFrom_eddSort_of_perm`,
  `Papers.«arxiv-2508.13703».exists_isFeasibleSchedule_iff_eddSort`, and
  `Papers.«arxiv-2508.13703».eddSort_optimal_for_partition`: EDF feasibility and fixed-partition
  optimality theorems.

## Source correspondence

Corresponds to `main.tex`:

- `\label{sec:Problem Statement}`: `Instance`, `completionTime`, `earlyJobs`, `tardyJobs`,
  `IsFeasibleSchedule`, `isFeasibleSchedule_iff_union_eq`, `earlyWeight`, `IsOptimalSchedule`.
- `\label{sec:Solution Approach}` (Section 4 & Section 4.3 EDF check):
  `isDeadlineFeasibleFrom_eddSort_of_perm`, `exists_isFeasibleSchedule_iff_eddSort`,
  `eddSort_optimal_for_partition`.
-/

@[expose] public section

namespace Papers.arxiv_2508_13703

open Scheduling

/-! ### Problem instance, completion times, early/tardy sets, and objective -/

/-- A single-machine scheduling instance for `1 | \tilde{d}_i | \sum w_i U_i` over a job type
`ι`: each job `i` has positive duration `p i`, due date `d i`, hard deadline `dTilde i`
satisfying `p i ≤ d i ≤ dTilde i`, and nonnegative weight `w i`. -/
structure Instance (ι : Type*) where
  /-- Job processing duration `p_i`. -/
  p : ι → ℝ
  /-- Soft due date `d_i`. -/
  d : ι → ℝ
  /-- Hard deadline `\tilde{d}_i`. -/
  dTilde : ι → ℝ
  /-- Job weight (cost) `w_i`. -/
  w : ι → ℝ
  /-- Processing durations are strictly positive. -/
  p_pos : ∀ i, 0 < p i
  /-- Processing durations do not exceed due dates. -/
  p_le_d : ∀ i, p i ≤ d i
  /-- Due dates do not exceed hard deadlines. -/
  d_le_dTilde : ∀ i, d i ≤ dTilde i
  /-- Job weights are nonnegative. -/
  w_nonneg : ∀ i, 0 ≤ w i

section Schedule

variable {ι : Type*} [DecidableEq ι]

/-- Prefix of `s` up to and including the first occurrence of `i` (or `s` if `i ∉ s`). -/
def prefixThrough (i : ι) : List ι → List ι
  | [] => []
  | j :: js => if j = i then [j] else j :: prefixThrough i js

@[simp, grind =] lemma prefixThrough_nil (i : ι) : prefixThrough i [] = [] := rfl

lemma prefixThrough_cons_of_eq {i j : ι} (h : j = i) (js : List ι) :
    prefixThrough i (j :: js) = [j] := by
  simp [prefixThrough, h]

lemma prefixThrough_cons_of_ne {i j : ι} (h : j ≠ i) (js : List ι) :
    prefixThrough i (j :: js) = j :: prefixThrough i js := by
  simp [prefixThrough, h]

/-- If `i ∉ l₁`, `prefixThrough i (l₁ ++ [i] ++ l₂) = l₁ ++ [i]`. -/
lemma prefixThrough_append_singleton {i : ι} {l₁ l₂ : List ι} (hi : i ∉ l₁) :
    prefixThrough i (l₁ ++ [i] ++ l₂) = l₁ ++ [i] := by
  induction l₁ with
  | nil => simp [prefixThrough]
  | cons a as ih =>
    have hai : a ≠ i := fun h ↦ hi (h ▸ List.mem_cons_self)
    have hias : i ∉ as := fun h ↦ hi (List.mem_cons_of_mem a h)
    rw [List.cons_append, List.cons_append, prefixThrough_cons_of_ne hai, ih hias]

/-- If `i ∈ l₁`, `prefixThrough i (l₁ ++ l₂) = prefixThrough i l₁`. -/
lemma prefixThrough_append_of_mem_left {i : ι} {l₁ l₂ : List ι} (hi : i ∈ l₁) :
    prefixThrough i (l₁ ++ l₂) = prefixThrough i l₁ := by
  induction l₁ with
  | nil => exact (List.not_mem_nil hi).elim
  | cons a as ih =>
    by_cases hai : a = i
    · simp [prefixThrough, hai]
    · have hias : i ∈ as := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      simp [prefixThrough, hai, ih hias]

/-- Completion time `C_i^s` of job `i` processed consecutively without idle time starting at `0`
along the schedule `s`. -/
def completionTime (p : ι → ℝ) (s : List ι) (i : ι) : ℝ :=
  makespan p (prefixThrough i s)

lemma completionTime_def (p : ι → ℝ) (s : List ι) (i : ι) :
    completionTime p s i = makespan p (prefixThrough i s) := rfl

@[simp, grind =] lemma completionTime_cons_self (p : ι → ℝ) (i : ι) (js : List ι) :
    completionTime p (i :: js) i = p i := by
  simp [completionTime, prefixThrough]

lemma completionTime_cons_of_ne (p : ι → ℝ) {i j : ι} (h : j ≠ i) (js : List ι) :
    completionTime p (j :: js) i = p j + completionTime p js i := by
  simp [completionTime, prefixThrough, h]

/-- Completion time of job `i` at split point `l₁ ++ [i] ++ l₂` when `i ∉ l₁`. -/
theorem completionTime_append_singleton (p : ι → ℝ) {i : ι} {l₁ l₂ : List ι} (hi : i ∉ l₁) :
    completionTime p (l₁ ++ [i] ++ l₂) i = makespan p l₁ + p i := by
  rw [completionTime_def, prefixThrough_append_singleton hi, makespan_append,
    makespan_cons, makespan_nil, add_zero]

/-- Completion time of a job `x ∈ l₁` is unaffected by appending `l₂`. -/
theorem completionTime_append_of_mem_left (p : ι → ℝ) {x : ι} {l₁ l₂ : List ι} (hx : x ∈ l₁) :
    completionTime p (l₁ ++ l₂) x = completionTime p l₁ x := by
  rw [completionTime_def, prefixThrough_append_of_mem_left hx, ← completionTime_def]

/-- Completion time of a job `x ∈ l₂` when `x ∉ l₁` shifts by `makespan p l₁`. -/
theorem completionTime_append_of_not_mem_left (p : ι → ℝ) {x : ι} {l₁ l₂ : List ι} (hx : x ∉ l₁) :
    completionTime p (l₁ ++ l₂) x = makespan p l₁ + completionTime p l₂ x := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    have hax : a ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxas : x ∉ as := fun h ↦ hx (List.mem_cons_of_mem a h)
    rw [List.cons_append, completionTime_cons_of_ne p hax, ih hxas, makespan_cons, add_assoc]

/-- Set of early jobs `E_s = {i ∈ jobs | C_i^s ≤ d_i}` for a job list `jobs` and schedule `s`. -/
noncomputable def earlyJobs (inst : Instance ι) (jobs s : List ι) : Finset ι :=
  jobs.toFinset.filter (fun i ↦ completionTime inst.p s i ≤ inst.d i)

/-- Set of tardy jobs `T_s = {i ∈ jobs | d_i < C_i^s ≤ \tilde{d}_i}` for `jobs` and `s`. -/
noncomputable def tardyJobs (inst : Instance ι) (jobs s : List ι) : Finset ι :=
  jobs.toFinset.filter (fun i ↦ inst.d i < completionTime inst.p s i ∧
    completionTime inst.p s i ≤ inst.dTilde i)

lemma mem_earlyJobs_iff {inst : Instance ι} {jobs s : List ι} {i : ι} :
    i ∈ earlyJobs inst jobs s ↔ i ∈ jobs ∧ completionTime inst.p s i ≤ inst.d i := by
  simp [earlyJobs]

lemma mem_tardyJobs_iff {inst : Instance ι} {jobs s : List ι} {i : ι} :
    i ∈ tardyJobs inst jobs s ↔
      i ∈ jobs ∧ inst.d i < completionTime inst.p s i ∧
        completionTime inst.p s i ≤ inst.dTilde i := by
  simp [tardyJobs]

/-- Early and tardy job sets are always disjoint. -/
theorem disjoint_earlyJobs_tardyJobs (inst : Instance ι) (jobs s : List ι) :
    Disjoint (earlyJobs inst jobs s) (tardyJobs inst jobs s) := by
  rw [Finset.disjoint_left]
  intro i hiE hiT
  rw [mem_earlyJobs_iff] at hiE
  rw [mem_tardyJobs_iff] at hiT
  linarith [hiE.2, hiT.2.1]

/-- A schedule `s` is feasible for `jobs` if `s` is a permutation of `jobs` and every job
completes on or before its hard deadline `C_i^s ≤ \tilde{d}_i`. -/
def IsFeasibleSchedule (inst : Instance ι) (jobs s : List ι) : Prop :=
  s.Perm jobs ∧ ∀ i ∈ jobs, completionTime inst.p s i ≤ inst.dTilde i

lemma isFeasibleSchedule_def (inst : Instance ι) (jobs s : List ι) :
    IsFeasibleSchedule inst jobs s =
      (s.Perm jobs ∧ ∀ i ∈ jobs, completionTime inst.p s i ≤ inst.dTilde i) := rfl

@[simp, grind =] lemma isFeasibleSchedule_iff {inst : Instance ι} {jobs s : List ι} :
    IsFeasibleSchedule inst jobs s ↔
      s.Perm jobs ∧ ∀ i ∈ jobs, completionTime inst.p s i ≤ inst.dTilde i := Iff.rfl

/-- Equivalence between schedule feasibility and `E_s ∪ T_s = N` (`jobs.toFinset`). -/
theorem isFeasibleSchedule_iff_union_eq (inst : Instance ι) (jobs s : List ι) :
    IsFeasibleSchedule inst jobs s ↔
      s.Perm jobs ∧ earlyJobs inst jobs s ∪ tardyJobs inst jobs s = jobs.toFinset := by
  refine and_congr_right fun _ ↦ ⟨fun hfeas ↦ ?_, fun hunion i hi ↦ ?_⟩
  · ext i
    simp only [Finset.mem_union, mem_earlyJobs_iff, mem_tardyJobs_iff, List.mem_toFinset]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · by_cases hd : completionTime inst.p s i ≤ inst.d i
      · exact Or.inl ⟨hi, hd⟩
      · exact Or.inr ⟨hi, lt_of_not_ge hd, hfeas i hi⟩
  · have hiMem : i ∈ earlyJobs inst jobs s ∪ tardyJobs inst jobs s := by
      rw [hunion]; exact List.mem_toFinset.mpr hi
    rcases Finset.mem_union.mp hiMem with hiE | hiT
    · exact ((mem_earlyJobs_iff.mp hiE).2).trans (inst.d_le_dTilde i)
    · exact (mem_tardyJobs_iff.mp hiT).2.2

/-- Total weight `f(s) = ∑_{i ∈ E_s} w_i` of early jobs in schedule `s`. -/
noncomputable def earlyWeight (inst : Instance ι) (jobs s : List ι) : ℝ :=
  ∑ i ∈ earlyJobs inst jobs s, inst.w i

lemma earlyWeight_def (inst : Instance ι) (jobs s : List ι) :
    earlyWeight inst jobs s = ∑ i ∈ earlyJobs inst jobs s, inst.w i := rfl

/-- If `E ⊆ earlyJobs inst jobs s`, then `∑ i ∈ E, inst.w i ≤ earlyWeight inst jobs s`. -/
theorem sum_le_earlyWeight_of_subset (inst : Instance ι) {jobs s : List ι} {E : Finset ι}
    (hsub : E ⊆ earlyJobs inst jobs s) :
    ∑ i ∈ E, inst.w i ≤ earlyWeight inst jobs s :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ inst.w_nonneg i

/-- A schedule `sStar` is optimal for `jobs` if it is feasible and achieves at least as much
early weight `f(sStar) ≥ f(s)` as every feasible schedule `s`. -/
def IsOptimalSchedule (inst : Instance ι) (jobs sStar : List ι) : Prop :=
  IsFeasibleSchedule inst jobs sStar ∧
    ∀ s : List ι, IsFeasibleSchedule inst jobs s →
      earlyWeight inst jobs s ≤ earlyWeight inst jobs sStar

lemma isOptimalSchedule_def (inst : Instance ι) (jobs sStar : List ι) :
    IsOptimalSchedule inst jobs sStar =
      (IsFeasibleSchedule inst jobs sStar ∧
        ∀ s : List ι, IsFeasibleSchedule inst jobs s →
          earlyWeight inst jobs s ≤ earlyWeight inst jobs sStar) := rfl

/-! ### General deadline feasibility from arbitrary start time `t` and EDF ordering -/

/-- Auxiliary deadline feasibility starting at time `t`: every job in `s` completes on or before
its deadline `D i` when `s` is executed consecutively starting at `t`. -/
def IsDeadlineFeasibleFrom (p D : ι → ℝ) (t : ℝ) (s : List ι) : Prop :=
  ∀ i ∈ s, t + completionTime p s i ≤ D i

lemma isDeadlineFeasibleFrom_def (p D : ι → ℝ) (t : ℝ) (s : List ι) :
    IsDeadlineFeasibleFrom p D t s = ∀ i ∈ s, t + completionTime p s i ≤ D i := rfl

@[simp] lemma isDeadlineFeasibleFrom_nil (p D : ι → ℝ) (t : ℝ) :
    IsDeadlineFeasibleFrom p D t [] := fun _ h ↦ (List.not_mem_nil h).elim

lemma isDeadlineFeasibleFrom_cons_of_not_mem (p D : ι → ℝ) (t : ℝ) {j : ι} {js : List ι}
    (hj : j ∉ js) :
    IsDeadlineFeasibleFrom p D t (j :: js) ↔
      t + p j ≤ D j ∧ IsDeadlineFeasibleFrom p D (t + p j) js := by
  refine ⟨fun h ↦ ⟨?_, fun x hx ↦ ?_⟩, fun ⟨hjD, hjs⟩ x hx ↦ ?_⟩
  · simpa using h j List.mem_cons_self
  · have hxj : x ≠ j := fun hEq ↦ hj (hEq ▸ hx)
    have hx' := h x (List.mem_cons_of_mem j hx)
    rw [completionTime_cons_of_ne p hxj.symm js, ← add_assoc] at hx'
    exact hx'
  · rcases List.mem_cons.mp hx with rfl | hx'
    · simpa using hjD
    · have hxj : x ≠ j := fun hEq ↦ hj (hEq ▸ hx')
      rw [completionTime_cons_of_ne p hxj.symm js, ← add_assoc]
      exact hjs x hx'

/-- Concatenation characterization of `IsDeadlineFeasibleFrom` on duplicate-free lists. -/
theorem isDeadlineFeasibleFrom_append_iff {p D : ι → ℝ} {t : ℝ} {l₁ l₂ : List ι}
    (hnodup : (l₁ ++ l₂).Nodup) :
    IsDeadlineFeasibleFrom p D t (l₁ ++ l₂) ↔
      IsDeadlineFeasibleFrom p D t l₁ ∧
        IsDeadlineFeasibleFrom p D (t + makespan p l₁) l₂ := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨h1, h2⟩ x hx ↦ ?_⟩
  · have hx' := h x (List.mem_append_left l₂ hx)
    rwa [completionTime_append_of_mem_left p hx] at hx'
  · have hnot : x ∉ l₁ := fun hxl₁ ↦
      (List.nodup_append.mp hnodup).2.2 x hxl₁ x hx rfl
    have hx' := h x (List.mem_append_right l₁ hx)
    rw [completionTime_append_of_not_mem_left p hnot, ← add_assoc] at hx'
    exact hx'
  · rcases List.mem_append.mp hx with hxl₁ | hxl₂
    · rw [completionTime_append_of_mem_left p hxl₁]
      exact h1 x hxl₁
    · have hnot : x ∉ l₁ := fun hxl₁ ↦
        (List.nodup_append.mp hnodup).2.2 x hxl₁ x hxl₂ rfl
      rw [completionTime_append_of_not_mem_left p hnot, ← add_assoc]
      exact h2 x hxl₂

/-- Adjacent exchange preserves deadline feasibility when the later job has no larger deadline. -/
theorem isDeadlineFeasibleFrom_swap_adj {p D : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} {k j : ι} {js : List ι} (hnodup : (k :: j :: js).Nodup) (hD : D j ≤ D k)
    (h : IsDeadlineFeasibleFrom p D t (k :: j :: js)) :
    IsDeadlineFeasibleFrom p D t (j :: k :: js) := by
  obtain ⟨hknot, hnodup1⟩ := List.nodup_cons.mp hnodup
  obtain ⟨hjnot, _⟩ := List.nodup_cons.mp hnodup1
  have hkj : k ≠ j := fun hEq ↦ hknot (hEq ▸ List.mem_cons_self)
  have hknot' : k ∉ js := fun hm ↦ hknot (List.mem_cons_of_mem j hm)
  have hjnot' : j ∉ k :: js := by simp [hkj.symm, hjnot]
  rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t hknot] at h
  rw [isDeadlineFeasibleFrom_cons_of_not_mem p D (t + p k) hjnot] at h
  rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t hjnot']
  rw [isDeadlineFeasibleFrom_cons_of_not_mem p D (t + p j) hknot']
  refine ⟨?_, ?_, ?_⟩
  · linarith [hp k, h.2.1]
  · linarith [h.2.1, hD]
  · have heq : t + p j + p k = t + p k + p j := by ring
    simpa [heq] using h.2.2

/-- Bubbling a minimum-deadline element `m ∈ s` to the head preserves deadline feasibility. -/
private theorem exists_cons_perm_isDeadlineFeasibleFrom {p D : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} {s : List ι} (hnodup : s.Nodup) (hfeas : IsDeadlineFeasibleFrom p D t s)
    {m : ι} (hm : m ∈ s) (hmin : ∀ x ∈ s, D m ≤ D x) :
    ∃ s' : List ι, (m :: s').Perm s ∧ IsDeadlineFeasibleFrom p D t (m :: s') := by
  induction s generalizing t with
  | nil => exact (List.not_mem_nil hm).elim
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hm with rfl | hmas
    · exact ⟨as, List.Perm.refl (m :: as), hfeas⟩
    · have hfeas_as : IsDeadlineFeasibleFrom p D (t + p a) as :=
        ((isDeadlineFeasibleFrom_cons_of_not_mem p D t ha).mp hfeas).2
      obtain ⟨as', hperm', hfeas'⟩ :=
        ih has hfeas_as hmas (fun x hx ↦ hmin x (List.mem_cons_of_mem a hx))
      have hperm_am : (a :: m :: as').Perm (a :: as) := List.Perm.cons a hperm'
      have hnodup_am : (a :: m :: as').Nodup := hperm_am.nodup_iff.mpr hnodup
      have hanot : a ∉ m :: as' := (List.nodup_cons.mp hnodup_am).1
      have hfeas_am : IsDeadlineFeasibleFrom p D t (a :: m :: as') := by
        rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t hanot]
        exact ⟨((isDeadlineFeasibleFrom_cons_of_not_mem p D t ha).mp hfeas).1, hfeas'⟩
      have hfeas_ma := isDeadlineFeasibleFrom_swap_adj hp hnodup_am
        (hmin a List.mem_cons_self) hfeas_am
      exact ⟨a :: as', (List.Perm.swap a m as').trans hperm_am, hfeas_ma⟩

omit [DecidableEq ι] in
private lemma exists_min_deadline_mem {D : ι → ℝ} :
    ∀ {s : List ι}, s ≠ [] → ∃ m ∈ s, ∀ x ∈ s, D m ≤ D x
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_cons_self, fun _ hx ↦ by rw [List.mem_singleton.mp hx]⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hmmem, hmmin⟩ := exists_min_deadline_mem (D := D) (List.cons_ne_nil b t)
    rcases le_total (D a) (D m) with ham | hma
    · exact ⟨a, List.mem_cons_self, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ ham.trans (hmmin x h))⟩
    · exact ⟨m, List.mem_cons_of_mem a hmmem, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hma) (fun h ↦ hmmin x h)⟩

/-- Any duplicate-free deadline-feasible list admits an `IsEDD D` permutation that is also
deadline-feasible from `t`. -/
theorem exists_isEDD_isDeadlineFeasibleFrom {p D : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} {s : List ι} (hnodup : s.Nodup) (hfeas : IsDeadlineFeasibleFrom p D t s) :
    ∃ π : List ι, π.Perm s ∧ IsEDD D π ∧ IsDeadlineFeasibleFrom p D t π := by
  induction hn : s.length generalizing s t with
  | zero =>
    have hs : s = [] := List.length_eq_zero_iff.mp hn
    subst hs
    exact ⟨[], List.Perm.refl [], List.Pairwise.nil, isDeadlineFeasibleFrom_nil p D t⟩
  | succ n ih =>
    have hsne : s ≠ [] := fun h ↦ by simp [h] at hn
    obtain ⟨m, hm, hmin⟩ := exists_min_deadline_mem (D := D) hsne
    obtain ⟨s', hperm', hfeas'⟩ :=
      exists_cons_perm_isDeadlineFeasibleFrom hp hnodup hfeas hm hmin
    have hnodup' : (m :: s').Nodup := hperm'.nodup_iff.mpr hnodup
    obtain ⟨hmnot, hnodups'⟩ := List.nodup_cons.mp hnodup'
    have hlen' : s'.length = n := by
      have := hperm'.length_eq
      simp only [List.length_cons, hn, Nat.add_right_cancel_iff] at this
      exact this
    obtain ⟨π', hpermπ', hEDDπ', hfeasπ'⟩ :=
      ih hnodups' ((isDeadlineFeasibleFrom_cons_of_not_mem p D t hmnot).mp hfeas').2 hlen'
    refine ⟨m :: π', (List.Perm.cons m hpermπ').trans hperm', ?_, ?_⟩
    · rw [isEDD_cons_iff]
      exact ⟨fun x hx ↦ hmin x (hperm'.subset (List.mem_cons_of_mem m (hpermπ'.subset hx))),
        hEDDπ'⟩
    · rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t (fun hmπ ↦ hmnot (hpermπ'.subset hmπ))]
      exact ⟨((isDeadlineFeasibleFrom_cons_of_not_mem p D t hmnot).mp hfeas').1, hfeasπ'⟩

/-- If `j :: s.erase j` is deadline-feasible and `j ∈ s` with `D j ≤ D x` for all `x ∈ s`,
then `s` itself is deadline-feasible. -/
private theorem isDeadlineFeasibleFrom_of_cons_erase {p D : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} {s : List ι} (hnodup : s.Nodup) (hEDD : IsEDD D s) {j : ι} (hj : j ∈ s)
    (hDj : ∀ x ∈ s, D j ≤ D x)
    (hfeas : IsDeadlineFeasibleFrom p D t (j :: s.erase j)) :
    IsDeadlineFeasibleFrom p D t s := by
  induction s generalizing t with
  | nil => exact (List.not_mem_nil hj).elim
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hj with rfl | hjas
    · simpa [List.erase_cons_head] using hfeas
    · have haj : a ≠ j := fun h ↦ ha (h ▸ hjas)
      rw [List.erase_cons_tail (beq_iff_eq.not.mpr haj)] at hfeas
      have ha_le_j : D a ≤ D j := (isEDD_cons_iff.mp hEDD).1 j hjas
      have hperm_ja : (j :: a :: as.erase j).Perm (a :: as) :=
        (List.Perm.swap a j (as.erase j)).trans
          (List.Perm.cons a (List.perm_cons_erase hjas).symm)
      have hnodup_ja : (j :: a :: as.erase j).Nodup := hperm_ja.nodup_iff.mpr hnodup
      have hfeas_aj := isDeadlineFeasibleFrom_swap_adj hp hnodup_ja ha_le_j hfeas
      have hanot : a ∉ j :: as.erase j :=
        (List.nodup_cons.mp
          ((List.Perm.cons a (List.perm_cons_erase hjas).symm).nodup_iff.mpr hnodup)).1
      rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t hanot] at hfeas_aj
      rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t ha]
      refine ⟨hfeas_aj.1, ih has (isEDD_cons_iff.mp hEDD).2 hjas
        (fun x hx ↦ hDj x (List.mem_cons_of_mem a hx)) hfeas_aj.2⟩

/-- Any two `IsEDD D` permutations of the same duplicate-free list have identical deadline
feasibility from any start time `t`. -/
theorem isDeadlineFeasibleFrom_of_isEDD_of_perm {p D : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} {π₁ π₂ : List ι} (hperm : π₁.Perm π₂) (hnodup : π₁.Nodup)
    (hEDD₁ : IsEDD D π₁) (hEDD₂ : IsEDD D π₂) (hfeas₁ : IsDeadlineFeasibleFrom p D t π₁) :
    IsDeadlineFeasibleFrom p D t π₂ := by
  induction hn : π₁.length generalizing π₁ π₂ t with
  | zero =>
    have h1 : π₁ = [] := List.length_eq_zero_iff.mp hn
    subst h1
    have h2 : π₂ = [] := List.nil_perm.mp hperm
    subst h2
    exact isDeadlineFeasibleFrom_nil p D t
  | succ n ih =>
    cases π₁ with
    | nil => simp at hn
    | cons j js =>
      obtain ⟨hjnot, hnodup_js⟩ := List.nodup_cons.mp hnodup
      have hj_mem_π₂ : j ∈ π₂ := hperm.subset List.mem_cons_self
      have hDj_all : ∀ x ∈ π₂, D j ≤ D x := by
        intro x hx
        have hx1 : x ∈ j :: js := hperm.symm.subset hx
        rcases List.mem_cons.mp hx1 with rfl | hxjs
        · exact le_rfl
        · exact (isEDD_cons_iff.mp hEDD₁).1 x hxjs
      have hperm_js : js.Perm (π₂.erase j) :=
        (hperm.trans (List.perm_cons_erase hj_mem_π₂)).cons_inv
      have hEDD_erase : IsEDD D (π₂.erase j) := IsEDD.sublist List.erase_sublist hEDD₂
      have hlen_js : js.length = n := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
        exact hn
      have hfeas_js := ((isDeadlineFeasibleFrom_cons_of_not_mem p D t hjnot).mp hfeas₁).2
      have hfeas_erase := ih hperm_js hnodup_js (isEDD_cons_iff.mp hEDD₁).2 hEDD_erase
        hfeas_js hlen_js
      have hj_not_erase : j ∉ π₂.erase j :=
        (hperm.nodup_iff.mp hnodup).not_mem_erase
      have hfeas_cons_erase : IsDeadlineFeasibleFrom p D t (j :: π₂.erase j) := by
        rw [isDeadlineFeasibleFrom_cons_of_not_mem p D t hj_not_erase]
        exact ⟨((isDeadlineFeasibleFrom_cons_of_not_mem p D t hjnot).mp hfeas₁).1, hfeas_erase⟩
      exact isDeadlineFeasibleFrom_of_cons_erase hp (hperm.nodup_iff.mp hnodup) hEDD₂
        hj_mem_π₂ hDj_all hfeas_cons_erase

/-- If any permutation `s` of `jobs` meets deadlines `D` starting from `t`, then `eddSort D jobs`
also meets deadlines `D` starting from `t`. -/
theorem isDeadlineFeasibleFrom_eddSort_of_perm {p D : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} {jobs s : List ι} (hperm : s.Perm jobs) (hnodup : jobs.Nodup)
    (hfeas : IsDeadlineFeasibleFrom p D t s) :
    IsDeadlineFeasibleFrom p D t (eddSort D jobs) := by
  obtain ⟨π, hpermπ, hEDDπ, hfeasπ⟩ :=
    exists_isEDD_isDeadlineFeasibleFrom hp (hperm.nodup_iff.mpr hnodup) hfeas
  have hperm_all : π.Perm (eddSort D jobs) :=
    hpermπ.trans (hperm.trans (eddSort_perm D jobs).symm)
  exact isDeadlineFeasibleFrom_of_isEDD_of_perm hp hperm_all
    (hpermπ.nodup_iff.mpr (hperm.nodup_iff.mpr hnodup)) hEDDπ (isEDD_eddSort D jobs) hfeasπ

/-- Jackson's EDF feasibility theorem: a duplicate-free job list `jobs` admits a feasible
schedule if and only if scheduling in non-descending order of hard deadlines `\tilde{d}_i`
(`eddSort inst.dTilde jobs`) is feasible. -/
theorem exists_isFeasibleSchedule_iff_eddSort (inst : Instance ι) {jobs : List ι}
    (hnodup : jobs.Nodup) :
    (∃ s : List ι, IsFeasibleSchedule inst jobs s) ↔
      IsFeasibleSchedule inst jobs (eddSort inst.dTilde jobs) := by
  refine ⟨fun ⟨s, hperm, hfeas⟩ ↦ ⟨eddSort_perm inst.dTilde jobs, fun i hi ↦ ?_⟩,
    fun h ↦ ⟨eddSort inst.dTilde jobs, h⟩⟩
  have hFrom : IsDeadlineFeasibleFrom inst.p inst.dTilde 0 s := fun x hx ↦ by
    rw [zero_add]; exact hfeas x (hperm.subset hx)
  have hFrom' := isDeadlineFeasibleFrom_eddSort_of_perm
    (fun i ↦ le_of_lt (inst.p_pos i)) hperm hnodup hFrom
  have hmem := (mem_eddSort (d := inst.dTilde)).mpr hi
  simpa using hFrom' i hmem

/-- Fixed-partition EDF optimality: if `s` is a feasible schedule whose early job set contains
`E`, then sorting `jobs` in non-descending order of
`D j = if j ∈ E then d j else \tilde{d}_j` yields a feasible schedule `s'` with `E ⊆ E_{s'}`
and `earlyWeight inst jobs s ≤ earlyWeight inst jobs s'`. -/
theorem eddSort_optimal_for_partition (inst : Instance ι) {jobs s : List ι}
    (hnodup : jobs.Nodup) (hfeas : IsFeasibleSchedule inst jobs s) (E : Finset ι)
    (hE : E ⊆ earlyJobs inst jobs s) :
    let D : ι → ℝ := fun j ↦ if j ∈ E then inst.d j else inst.dTilde j
    let s' : List ι := eddSort D jobs
    IsFeasibleSchedule inst jobs s' ∧ E ⊆ earlyJobs inst jobs s' ∧
      ∑ i ∈ E, inst.w i ≤ earlyWeight inst jobs s' := by
  intro D s'
  have hFrom : IsDeadlineFeasibleFrom inst.p D 0 s := by
    intro x hx
    rw [zero_add]
    dsimp only [D]
    split_ifs with hxE
    · exact (mem_earlyJobs_iff.mp (hE hxE)).2
    · exact hfeas.2 x (hfeas.1.subset hx)
  have hFrom' := isDeadlineFeasibleFrom_eddSort_of_perm
    (fun i ↦ le_of_lt (inst.p_pos i)) hfeas.1 hnodup hFrom
  have hE' : E ⊆ earlyJobs inst jobs s' := by
    intro x hxE
    have hxjobs : x ∈ jobs := (mem_earlyJobs_iff.mp (hE hxE)).1
    have hxs' : x ∈ s' := (mem_eddSort (d := D)).mpr hxjobs
    have hle := hFrom' x hxs'
    rw [zero_add] at hle
    dsimp only [D] at hle
    split_ifs at hle
    exact mem_earlyJobs_iff.mpr ⟨hxjobs, hle⟩
  refine ⟨⟨eddSort_perm D jobs, fun x hx ↦ ?_⟩, hE', sum_le_earlyWeight_of_subset inst hE'⟩
  have hxs' : x ∈ s' := (mem_eddSort (d := D)).mpr hx
  have hle := hFrom' x hxs'
  rw [zero_add] at hle
  dsimp only [D] at hle
  split_ifs at hle with hxE
  · exact hle.trans (inst.d_le_dTilde x)
  · exact hle

end Schedule

end Papers.arxiv_2508_13703
