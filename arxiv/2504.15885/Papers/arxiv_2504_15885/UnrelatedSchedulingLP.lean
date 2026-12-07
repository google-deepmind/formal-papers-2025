module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koppány István Encz, Monaldo Mastrolilli,
   Eleonora Vercesi, "Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes",
   arXiv:2504.15885 (v3), https://arxiv.org/abs/2504.15885. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15885.SchedulingPolytope

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Processing-Time Rounding and Subproblem Polytopes for Unrelated Scheduling

Formalization in Lean with standard axioms of the minimum-processing-time LP rounding bound and
parametric subproblem LP lower-bound monotonicity for unrelated parallel machine scheduling
($Rm \parallel C_{\max}$) from Encz, Mastrolilli, and Vercesi (`arXiv:2504.15885v3`, Section 3.2).

## Main declarations

- **Minimum processing time and rounding**: `minProcTime`, `minProcRounding`,
  `makespan_minProcRounding_le`, `makespan_minProcRounding_le_of_nonempty`, and
  `sum_minProcTime_le_mul_of_mem_partialLPMS`.
- **Subproblems with fixed jobs and overheads**: `subProcTime`, `fixedJobSet`, `pathOverhead`,
  `subproblemLB`, `subproblemVertex`, `nodeSchedule`, `natMakespan`, `makespan_eq_cast_natMakespan`,
  `makespan_nodeSchedule_eq`, `nodeSchedule_consistent`, `subproblemLB_le_of_consistent`,
  `sum_minProcTime_le_mul_lb`, and `subproblemLB_child_le`.

## Source correspondence

- Minimum job processing time $p'_j = \min_i p_{j, i}$ and minimum-processing-time rounding:
  `minProcTime`, `minProcRounding`, `makespan_minProcRounding_le`.
- Subproblem lower bound $LB(v) \ge \frac{1}{m}\sum_{j=1}^n p'_j$ and child monotonicity:
  `sum_minProcTime_le_mul_lb`, `subproblemLB_child_le`.

## Formalization Notes

None in Section 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Minimum Processing Time and Rounding -/

/-- Minimum processing time `min_i P j i` of job `j` across all `m` machines (or `0` if `m = 0`). -/
noncomputable def minProcTime {n m : ℕ} (P : Fin n → Fin m → ℝ) (j : Fin n) : ℝ :=
  if hm : 0 < m then
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => P j i)
  else 0

/-- Definitional unfolding of `minProcTime`. -/
theorem minProcTime_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (j : Fin n) :
    minProcTime P j =
      if hm : 0 < m then
        Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i => P j i)
      else 0 := rfl

/-- The minimum processing time of job `j` is at most its processing time on any machine `i`. -/
theorem minProcTime_le {n m : ℕ} (P : Fin n → Fin m → ℝ) (j : Fin n) (i : Fin m) :
    minProcTime P j ≤ P j i := by
  rw [minProcTime_def]
  split_ifs with hm
  · exact Finset.inf'_le (fun i' => P j i') (Finset.mem_univ i)
  · exact absurd i.pos hm

/-- When `m` is nonzero, some machine achieves `minProcTime P j`. -/
theorem exists_machine_eq_minProcTime {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (j : Fin n) :
    ∃ i : Fin m, P j i = minProcTime P j := by
  rw [minProcTime_def]
  split_ifs with hm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun i => P j i)
    exact ⟨i, hi.symm⟩
  · exact absurd (NeZero.pos m) hm

/-- Minimum processing times are nonnegative when all processing times are nonnegative. -/
theorem minProcTime_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (j : Fin n) :
    0 ≤ minProcTime P j := by
  by_cases hm : 0 < m
  · rw [minProcTime_def]
    split_ifs
    exact Finset.le_inf' _ _ fun i _ => hP j i
  · rw [minProcTime_def]
    split_ifs
    exact le_rfl

/-- Minimum-processing-time rounding schedule: assigns integral jobs to their assigned machine in
`x` and each fractional job `j ∈ fracJobs x` to a machine achieving `minProcTime P j`. -/
noncomputable def minProcRounding {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) : Schedule n m :=
  fun j =>
    if j ∈ fracJobs x then
      (exists_machine_eq_minProcTime P j).choose
    else if hi : ∃ i, x j i = 1 then
      hi.choose
    else ⟨0, NeZero.pos m⟩

private lemma exists_unique_one_of_not_frac {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T)
    {j : Fin n} (hj : j ∉ fracJobs x) :
    ∃! i : Fin m, x j i = 1 := by
  have h01 : ∀ i : Fin m, x j i = 0 ∨ x j i = 1 := by
    intro i
    have hnot : ¬ (0 < x j i ∧ x j i < 1) := fun h => hj (mem_fracJobs.mpr ⟨i, h⟩)
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle0 | hge1
    · exact Or.inl (le_antisymm hle0 (hx.1 j i))
    · exact Or.inr (le_antisymm (le_one_of_mem_partialLPMS hx j i) hge1)
  have hex : ∃ i : Fin m, x j i = 1 := by
    by_contra! hall
    have hzero : ∀ i : Fin m, x j i = 0 := fun i => (h01 i).resolve_right (hall i)
    have hsum : ∑ i : Fin m, x j i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith [hx.2.2.1 j]
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi => ?_⟩
  by_contra hne
  have hpair : x j i + x j i₀ ≤ ∑ i' : Fin m, x j i' := by
    have hsub : ({i, i₀} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i' _ _ => hx.1 j i')
    rwa [Finset.sum_pair hne] at hsum_sub
  linarith [hx.2.2.1 j]

/-- For an integral job `j ∉ fracJobs x` with `x j i = 1`, `minProcRounding P x j = i`. -/
theorem minProcRounding_of_not_mem_fracJobs {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T)
    {j : Fin n} (hj : j ∉ fracJobs x) {i : Fin m} (hi : x j i = 1) :
    minProcRounding P x j = i := by
  obtain ⟨i', hi', huniq⟩ := exists_unique_one_of_not_frac hx hj
  have hex : ∃ i, x j i = 1 := ⟨i', hi'⟩
  have h1 : minProcRounding P x j = hex.choose := by
    dsimp only [minProcRounding]
    split_ifs
    rfl
  rw [h1]
  exact (huniq hex.choose hex.choose_spec).trans (huniq i hi).symm

/-- For a fractional job `j ∈ fracJobs x`, `minProcRounding P x` achieves `minProcTime P j`. -/
theorem procTime_minProcRounding_of_mem_fracJobs {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) {j : Fin n} (hj : j ∈ fracJobs x) :
    P j (minProcRounding P x j) = minProcTime P j := by
  have h1 : minProcRounding P x j = (exists_machine_eq_minProcTime P j).choose := by
    dsimp only [minProcRounding]
    split_ifs
    rfl
  rw [h1]
  exact (exists_machine_eq_minProcTime P j).choose_spec

attribute [irreducible] minProcRounding

/-- Makespan of `minProcRounding P x` is at most `T' + ∑ j ∈ fracJobs x, minProcTime P j`. -/
theorem makespan_minProcRounding_le_sum {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ partialLPMS P t T') :
    makespan P t (minProcRounding P x) ≤ T' + ∑ j ∈ fracJobs x, minProcTime P j := by
  refine makespan_le_of_forall_le fun i => ?_
  rw [machineLoad_def]
  have hsplit : (∑ j : Fin n, if minProcRounding P x j = i then P j i else 0) =
      (∑ j ∈ Finset.univ.filter (· ∉ fracJobs x),
        if minProcRounding P x j = i then P j i else 0) +
      (∑ j ∈ fracJobs x, if minProcRounding P x j = i then P j i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fracJobs x)
      (fun j => if minProcRounding P x j = i then P j i else 0), add_comm]
    congr 1
    refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hint_le : (∑ j ∈ Finset.univ.filter (· ∉ fracJobs x),
        if minProcRounding P x j = i then P j i else 0) ≤
      ∑ j : Fin n, P j i * x j i := by
    have heq : (∑ j ∈ Finset.univ.filter (· ∉ fracJobs x),
          if minProcRounding P x j = i then P j i else 0) =
        ∑ j ∈ Finset.univ.filter (· ∉ fracJobs x), P j i * x j i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∉ fracJobs x := (Finset.mem_filter.mp hj).2
      obtain ⟨i', hi', huniq⟩ := exists_unique_one_of_not_frac hx hj'
      have hσi' : minProcRounding P x j = i' :=
        minProcRounding_of_not_mem_fracJobs P hx hj' hi'
      split_ifs with heq_i
      · have heq' : i' = i := hσi'.symm.trans heq_i
        subst heq'
        rw [hi', mul_one]
      · have hx0 : x j i = 0 := by
          have hnot : ¬ (0 < x j i ∧ x j i < 1) := fun h => hj' (mem_fracJobs.mpr ⟨i, h⟩)
          rw [not_and_or, not_lt, not_lt] at hnot
          rcases hnot with hle0 | hge1
          · exact le_antisymm hle0 (hx.1 j i)
          · have hx1 : x j i = 1 := le_antisymm (le_one_of_mem_partialLPMS hx j i) hge1
            exact False.elim (heq_i (hσi'.trans (huniq i hx1).symm))
        rw [hx0, mul_zero]
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hP j i) (hx.1 j i)
  have hfrac_le : (∑ j ∈ fracJobs x, if minProcRounding P x j = i then P j i else 0) ≤
      ∑ j ∈ fracJobs x, minProcTime P j := by
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs with heq_i
    · rw [← heq_i, procTime_minProcRounding_of_mem_fracJobs P x hj]
    · exact minProcTime_nonneg hP j
  linarith [hx.2.2.2 i]

/-- Makespan bound for `minProcRounding`: for any extreme point `x` of `partialLPMS P t T'` and any
job `jStar` maximizing `minProcTime P` over `fracJobs x`, the makespan of `minProcRounding P x`
is at most `T' + (fracJobs x).card * minProcTime P jStar ≤ T' + m * minProcTime P jStar`. -/
theorem makespan_minProcRounding_le {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T')) {jStar : Fin n}
    (hjStar : ∀ j ∈ fracJobs x, minProcTime P j ≤ minProcTime P jStar) :
    makespan P t (minProcRounding P x) ≤
      T' + ((fracJobs x).card : ℝ) * minProcTime P jStar ∧
    T' + ((fracJobs x).card : ℝ) * minProcTime P jStar ≤
      T' + (m : ℝ) * minProcTime P jStar := by
  have hx_mem : x ∈ partialLPMS P t T' := extremePoints_subset hx
  have hjStar_nn : 0 ≤ minProcTime P jStar := minProcTime_nonneg hP jStar
  have hsum : ∑ j ∈ fracJobs x, minProcTime P j ≤
      ((fracJobs x).card : ℝ) * minProcTime P jStar := by
    calc
      ∑ j ∈ fracJobs x, minProcTime P j
          ≤ ∑ _j ∈ fracJobs x, minProcTime P jStar :=
            Finset.sum_le_sum fun j hj => hjStar j hj
      _ = ((fracJobs x).card : ℝ) * minProcTime P jStar := by
            rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨(makespan_minProcRounding_le_sum hP hx_mem).trans (by linarith), ?_⟩
  have hcard : ((fracJobs x).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (card_fracJobs_le hx)
  linarith [mul_le_mul_of_nonneg_right hcard hjStar_nn]

/-- Existential form of `makespan_minProcRounding_le` when `fracJobs x` is nonempty. -/
theorem makespan_minProcRounding_le_of_nonempty {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {t : Fin m → ℝ} {T' : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T'))
    (hne : (fracJobs x).Nonempty) :
    ∃ jStar ∈ fracJobs x,
      (∀ j ∈ fracJobs x, minProcTime P j ≤ minProcTime P jStar) ∧
      makespan P t (minProcRounding P x) ≤
        T' + ((fracJobs x).card : ℝ) * minProcTime P jStar ∧
      T' + ((fracJobs x).card : ℝ) * minProcTime P jStar ≤
        T' + (m : ℝ) * minProcTime P jStar := by
  obtain ⟨jStar, hjStar_mem, hjStar_max⟩ := Finset.exists_max_image (fracJobs x) (minProcTime P) hne
  obtain ⟨h1, h2⟩ := makespan_minProcRounding_le hP hx hjStar_max
  exact ⟨jStar, hjStar_mem, hjStar_max, h1, h2⟩

/-- General lower bound on the subproblem LP threshold: if `fixed` jobs contribute at least
`∑ j ∈ fixed, minProcTime P j` to `∑ i, t i`, and `partialLPMS` on the remaining jobs is feasible
at threshold `T'`, then `∑ j, minProcTime P j ≤ m * T'`. -/
theorem sum_minProcTime_le_mul_of_mem_partialLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {fixed : Finset (Fin n)} {t : Fin m → ℝ} {T' : ℝ}
    {x : Fin n → Fin m → ℝ} (ht_sum : ∑ j ∈ fixed, minProcTime P j ≤ ∑ i : Fin m, t i)
    (hx : x ∈ partialLPMS (fun j i => if j ∈ fixed then 0 else P j i) t T') :
    ∑ j : Fin n, minProcTime P j ≤ (m : ℝ) * T' := by
  have hunfixed : ∑ j ∈ Finset.univ.filter (· ∉ fixed), minProcTime P j ≤
      ∑ j : Fin n, ∑ i : Fin m, (if j ∈ fixed then 0 else P j i) * x j i := by
    calc
      ∑ j ∈ Finset.univ.filter (· ∉ fixed), minProcTime P j
          = ∑ j ∈ Finset.univ.filter (· ∉ fixed), minProcTime P j * (∑ i : Fin m, x j i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hx.2.2.1 j, mul_one]
      _ = ∑ j ∈ Finset.univ.filter (· ∉ fixed), ∑ i : Fin m, minProcTime P j * x j i := by
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (· ∉ fixed),
            ∑ i : Fin m, (if j ∈ fixed then 0 else P j i) * x j i := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => ?_
            have hj' : j ∉ fixed := (Finset.mem_filter.mp hj).2
            rw [ite_eq_right_iff.mpr (fun h => absurd h hj')]
            exact mul_le_mul_of_nonneg_right (minProcTime_le P j i) (hx.1 j i)
      _ ≤ ∑ j : Fin n, ∑ i : Fin m, (if j ∈ fixed then 0 else P j i) * x j i := by
            refine Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun i _ => ?_
            split_ifs
            · simp
            · exact mul_nonneg (hP j i) (hx.1 j i)
  have hsplit : ∑ j : Fin n, minProcTime P j =
      (∑ j ∈ fixed, minProcTime P j) +
      (∑ j ∈ Finset.univ.filter (· ∉ fixed), minProcTime P j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixed) (minProcTime P)]
    congr 1
    refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hmach : (∑ i : Fin m, t i) +
      (∑ j : Fin n, ∑ i : Fin m, (if j ∈ fixed then 0 else P j i) * x j i) ≤
      (m : ℝ) * T' := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    calc
      ∑ i : Fin m, (t i + ∑ j : Fin n, (if j ∈ fixed then 0 else P j i) * x j i)
          ≤ ∑ _i : Fin m, T' := Finset.sum_le_sum fun i _ => hx.2.2.2 i
      _ = (m : ℝ) * T' := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  linarith

/-! ### Subproblem Polytopes with Fixed Jobs and Overheads -/

/-- Subproblem processing time matrix after fixing a set of jobs `fixed` (zeroing out already
assigned jobs while keeping their machine overheads in `t_v`). -/
def subProcTime {n m : ℕ} (P : Fin n → Fin m → ℕ) (fixed : Finset (Fin n))
    (j : Fin n) (i : Fin m) : ℕ :=
  if j ∈ fixed then 0 else P j i

/-- Definitional unfolding of `subProcTime`. -/
theorem subProcTime_def {n m : ℕ} (P : Fin n → Fin m → ℕ) (fixed : Finset (Fin n))
    (j : Fin n) (i : Fin m) :
    subProcTime P fixed j i = if j ∈ fixed then 0 else P j i := rfl

/-- Real-valued cast of the original processing time matrix `P`. -/
abbrev castProc {n m : ℕ} (P : Fin n → Fin m → ℕ) : Fin n → Fin m → ℝ :=
  fun j i => (P j i : ℝ)

/-- Real-valued cast of a machine overhead vector `t`. -/
abbrev castOverhead {m : ℕ} (t : Fin m → ℕ) : Fin m → ℝ :=
  fun i => (t i : ℝ)

@[simp]
private lemma castProc_subProcTime {n m : ℕ} (P : Fin n → Fin m → ℕ) (fixed : Finset (Fin n)) :
    castProc (subProcTime P fixed) = fun j i => if j ∈ fixed then 0 else castProc P j i := by
  ext j i
  dsimp only [castProc, subProcTime]
  split_ifs <;> simp

/-- Set of jobs fixed along a path `fixedList`. -/
def fixedJobSet {n m : ℕ} (fixedList : List (Fin n × Fin m)) : Finset (Fin n) :=
  (fixedList.map Prod.fst).toFinset

/-- Definitional unfolding of `fixedJobSet`. -/
theorem fixedJobSet_def {n m : ℕ} (fixedList : List (Fin n × Fin m)) :
    fixedJobSet fixedList = (fixedList.map Prod.fst).toFinset := rfl

/-- The empty path fixes no jobs. -/
@[simp]
theorem fixedJobSet_nil {n m : ℕ} :
    fixedJobSet ([] : List (Fin n × Fin m)) = ∅ := rfl

/-- Prepending `p` inserts `p.1` into `fixedJobSet`. -/
@[simp]
theorem fixedJobSet_cons {n m : ℕ} (p : Fin n × Fin m) (rest : List (Fin n × Fin m)) :
    fixedJobSet (p :: rest) = insert p.1 (fixedJobSet rest) := by
  simp [fixedJobSet_def]

/-- Membership in `fixedJobSet fixedList`. -/
@[simp]
theorem mem_fixedJobSet {n m : ℕ} {j : Fin n} {fixedList : List (Fin n × Fin m)} :
    j ∈ fixedJobSet fixedList ↔ j ∈ fixedList.map Prod.fst :=
  List.mem_toFinset

/-- Machine overhead vector accumulated from a list of fixed `(job, machine)` pairs. -/
def pathOverhead {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (i : Fin m) : ℕ :=
  (fixedList.map (fun p => if p.2 = i then P p.1 p.2 else 0)).sum

/-- Total machine overhead across all machines equals the sum of fixed job processing times. -/
theorem sum_pathOverhead_eq {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) :
    ∑ i : Fin m, pathOverhead P fixedList i =
      (fixedList.map (fun p => P p.1 p.2)).sum := by
  induction fixedList with
  | nil => simp [pathOverhead]
  | cons p rest ih =>
    simp only [pathOverhead, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp

/-- When no job appears twice in `fixedList`, the total overhead dominates the sum of
`minProcTime` over all fixed jobs. -/
theorem sum_minProcTime_fixed_le_overhead {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (hnodup : (fixedList.map Prod.fst).Nodup) :
    ∑ j ∈ fixedJobSet fixedList, minProcTime (castProc P) j ≤
      ∑ i : Fin m, (pathOverhead P fixedList i : ℝ) := by
  suffices h : ∑ j ∈ fixedJobSet fixedList, minProcTime (castProc P) j ≤
      ((fixedList.map (fun p => P p.1 p.2)).sum : ℝ) by
    have hcast : ∑ i : Fin m, (pathOverhead P fixedList i : ℝ) =
        ((fixedList.map (fun p => P p.1 p.2)).sum : ℝ) := by
      rw [← Nat.cast_sum, sum_pathOverhead_eq]
    rwa [hcast]
  induction fixedList with
  | nil => simp [fixedJobSet]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hp_not_mem, hrest_nodup⟩ := hnodup
    have hp_not_set : p.1 ∉ fixedJobSet rest := by
      simpa [fixedJobSet] using hp_not_mem
    have hset : fixedJobSet (p :: rest) = insert p.1 (fixedJobSet rest) := by
      simp [fixedJobSet]
    rw [hset, Finset.sum_insert hp_not_set, List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (minProcTime_le (castProc P) p.1 p.2) (ih hrest_nodup)

/-- At any extreme point `x` of `partialLPMS (castProc (subProcTime P fixed)) t T`, no fixed job
`j ∈ fixed` can be fractional. -/
theorem not_mem_fracJobs_of_fixed {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℝ) (T : ℝ) {x : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (partialLPMS (castProc (subProcTime P fixed)) t T))
    {j : Fin n} (hj : j ∈ fixed) :
    j ∉ fracJobs x := by
  intro hj_frac
  have hx_mem := extremePoints_subset hx
  have h2 := two_le_card_fracNeighbors hx_mem hj_frac
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two h2)
  let δ : Fin n → Fin m → ℝ := fun j' i' =>
    if j' = j then (if i' = i₁ then 1 else if i' = i₂ then -1 else 0) else 0
  have hsupp : ∀ j' i', ¬ (0 < x j' i' ∧ x j' i' < 1) → δ j' i' = 0 := by
    intro j' i' hnot
    dsimp only [δ]
    split_ifs with hj_eq hi1_eq hi2_eq
    · subst hj_eq hi1_eq; exact absurd (mem_fracNeighbors.mp hi₁) hnot
    · subst hj_eq hi2_eq; exact absurd (mem_fracNeighbors.mp hi₂) hnot
    · rfl
    · rfl
  have hrow : ∀ j', ∑ i' : Fin m, δ j' i' = 0 := by
    intro j'
    by_cases hj_eq : j' = j
    · subst hj_eq
      have h1 : (∑ i' : Fin m, δ j' i') =
          (∑ i' : Fin m, if i' = i₁ then (1 : ℝ) else 0) +
          (∑ i' : Fin m, if i' = i₂ then (-1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i' _ => ?_
        dsimp only [δ]
        split_ifs <;> simp_all
      rw [h1]
      simp
    · refine Finset.sum_eq_zero fun i' _ => ?_
      simp [δ, hj_eq]
  have hcol : ∀ i', ∑ j' : Fin n, castProc (subProcTime P fixed) j' i' * δ j' i' = 0 := by
    intro i'
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hj_eq : j' = j
    · subst hj_eq
      simp [subProcTime, hj]
    · simp [δ, hj_eq]
  have hδ0 := eq_zero_of_extremePoint_perturbation hx hsupp hrow hcol
  have hval : δ j i₁ = 0 := congr_fun (congr_fun hδ0 j) i₁
  simp [δ] at hval

/-- Minimal feasible natural-number makespan threshold `T'_v` for a subproblem with fixed jobs
`fixed` and overhead vector `t`. -/
noncomputable def subproblemLB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℕ) : ℕ :=
  (exists_minFeasibleMakespan (subProcTime P fixed) t).choose

/-- The subproblem polytope at threshold `subproblemLB P fixed t` is nonempty. -/
theorem subproblemLB_nonempty {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℕ) :
    (partialLPMS (castProc (subProcTime P fixed)) (castOverhead t)
      (subproblemLB P fixed t)).Nonempty :=
  (exists_minFeasibleMakespan (subProcTime P fixed) t).choose_spec.1

/-- No natural number strictly smaller than `subproblemLB P fixed t` yields a nonempty subproblem
polytope. -/
theorem subproblemLB_min {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℕ) {T : ℕ}
    (hT : T < subproblemLB P fixed t) :
    ¬ (partialLPMS (castProc (subProcTime P fixed)) (castOverhead t) T).Nonempty :=
  (exists_minFeasibleMakespan (subProcTime P fixed) t).choose_spec.2 T hT

/-- Chosen extreme point (vertex) `x*` of `partialLPMS` at the minimal feasible threshold
`subproblemLB P fixed t`. -/
noncomputable def subproblemVertex {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℕ) : Fin n → Fin m → ℝ :=
  (exists_extremePoint_of_nonempty (subproblemLB_nonempty P fixed t)).choose

/-- `subproblemVertex P fixed t` is an extreme point of the subproblem polytope at threshold
`subproblemLB P fixed t`. -/
theorem subproblemVertex_mem_extremePoints {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixed : Finset (Fin n)) (t : Fin m → ℕ) :
    subproblemVertex P fixed t ∈
      Set.extremePoints ℝ
        (partialLPMS (castProc (subProcTime P fixed)) (castOverhead t)
          (subproblemLB P fixed t)) :=
  (exists_extremePoint_of_nonempty (subproblemLB_nonempty P fixed t)).choose_spec

attribute [irreducible] subproblemLB subproblemVertex

/-- Lookup the assigned machine of job `j` in `fixedList`, if present. -/
def lookupFixed? {n m : ℕ} : List (Fin n × Fin m) → Fin n → Option (Fin m)
  | [], _ => none
  | (j', i') :: rest, j => if j' = j then some i' else lookupFixed? rest j

private lemma mem_of_lookupFixed?_eq_some {n m : ℕ} {l : List (Fin n × Fin m)}
    {j : Fin n} {i : Fin m} (h : lookupFixed? l j = some i) :
    (j, i) ∈ l := by
  induction l with
  | nil => simp [lookupFixed?] at h
  | cons p rest ih =>
    simp only [lookupFixed?] at h
    split_ifs at h with hp
    · rcases Option.some.inj h with rfl
      subst hp
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma lookupFixed?_eq_some_of_mem {n m : ℕ} {l : List (Fin n × Fin m)}
    (hnodup : (l.map Prod.fst).Nodup) {j : Fin n} {i : Fin m} (hmem : (j, i) ∈ l) :
    lookupFixed? l j = some i := by
  induction l with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hp_not, hrest⟩ := hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · simp [lookupFixed?]
    · have hne : p.1 ≠ j := fun h => hp_not (h ▸ List.mem_map.mpr ⟨(j, i), hmem_rest, rfl⟩)
      simp [lookupFixed?, hne, ih hrest hmem_rest]

private lemma lookupFixed?_eq_none_iff {n m : ℕ} (l : List (Fin n × Fin m)) (j : Fin n) :
    lookupFixed? l j = none ↔ j ∉ fixedJobSet l := by
  induction l with
  | nil => simp [lookupFixed?, fixedJobSet]
  | cons p rest ih =>
    simp only [lookupFixed?, fixedJobSet, List.map_cons, List.toFinset_cons, Finset.mem_insert,
      not_or]
    split_ifs with h
    · simp [h]
    · rw [ih]
      exact ⟨fun hmem => ⟨Ne.symm h, hmem⟩, fun hmem => hmem.2⟩

private lemma pathOverhead_eq_sum_lookup {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (i : Fin m) :
    pathOverhead P l i =
      ∑ j ∈ fixedJobSet l, if lookupFixed? l j = some i then P j i else 0 := by
  induction l with
  | nil => simp [pathOverhead, fixedJobSet]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hp_not, hrest⟩ := hnodup
    have hp_not_set : p.1 ∉ fixedJobSet rest := by
      simpa [fixedJobSet] using hp_not
    have hset : fixedJobSet (p :: rest) = insert p.1 (fixedJobSet rest) := by
      simp [fixedJobSet]
    rw [pathOverhead, List.map_cons, List.sum_cons, hset, Finset.sum_insert hp_not_set]
    have hhead : (if lookupFixed? (p :: rest) p.1 = some i then P p.1 i else 0) =
        if p.2 = i then P p.1 p.2 else 0 := by
      simp only [lookupFixed?, ↓reduceIte, Option.some.injEq]
      split_ifs with h
      · subst h; simp
      · simp
    have htail : (∑ j ∈ fixedJobSet rest,
          if lookupFixed? (p :: rest) j = some i then P j i else 0) =
        pathOverhead P rest i := by
      rw [ih hrest]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : p.1 ≠ j := fun h => hp_not_set (h ▸ hj)
      simp [lookupFixed?, hne]
    rw [hhead, htail]
    rfl

/-- Full schedule constructed at a B&B node by keeping fixed job assignments from `fixedList` and
rounding unfixed jobs via `minProcRounding`. -/
noncomputable def nodeSchedule {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (x : Fin n → Fin m → ℝ) : Schedule n m :=
  fun j =>
    match lookupFixed? fixedList j with
    | some i => i
    | none => minProcRounding (castProc (subProcTime P (fixedJobSet fixedList))) x j

/-- Exact natural-number makespan of a schedule `σ` under `P` with zero initial overhead. -/
def natMakespan {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (σ : Schedule n m) : ℕ :=
  Finset.univ.sup' ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
    (fun i => ∑ j : Fin n, if σ j = i then P j i else 0)

/-- Real makespan of `σ` under `castProc P` with zero overhead equals `(natMakespan P σ : ℝ)`. -/
theorem makespan_eq_cast_natMakespan {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (σ : Schedule n m) :
    makespan (castProc P) 0 σ = (natMakespan P σ : ℝ) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  rw [makespan_def]
  split_ifs with hm
  · have hload : ∀ i : Fin m, machineLoad (castProc P) 0 σ i =
        ((∑ j : Fin n, if σ j = i then P j i else 0 : ℕ) : ℝ) := by
      intro i
      rw [machineLoad_def]
      simp only [Pi.zero_apply, zero_add, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hcomp := Finset.apply_sup'_eq_sup'_comp hne (Nat.cast : ℕ → ℝ) Nat.cast_max
      (f := fun i : Fin m => ∑ j : Fin n, if σ j = i then P j i else 0)
    change Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (machineLoad (castProc P) 0 σ) =
      ((natMakespan P σ : ℕ) : ℝ)
    rw [natMakespan, hcomp]
    exact Finset.sup'_congr hne rfl fun i _ => hload i
  · exact absurd (NeZero.pos m) hm

/-- The makespan of `nodeSchedule P fixedList x` equals the subproblem makespan of
`minProcRounding` with overhead `pathOverhead P fixedList`. -/
theorem makespan_nodeSchedule_eq {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (hnodup : (fixedList.map Prod.fst).Nodup)
    (x : Fin n → Fin m → ℝ) :
    makespan (castProc P) 0 (nodeSchedule P fixedList x) =
      makespan (castProc (subProcTime P (fixedJobSet fixedList)))
        (castOverhead (pathOverhead P fixedList))
        (minProcRounding (castProc (subProcTime P (fixedJobSet fixedList))) x) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  have hload : ∀ i : Fin m,
      machineLoad (castProc P) 0 (nodeSchedule P fixedList x) i =
        machineLoad (castProc (subProcTime P (fixedJobSet fixedList)))
          (castOverhead (pathOverhead P fixedList))
          (minProcRounding (castProc (subProcTime P (fixedJobSet fixedList))) x) i := by
    intro i
    rw [machineLoad_def, machineLoad_def]
    simp only [Pi.zero_apply, zero_add]
    have hsplit1 : (∑ j : Fin n, if nodeSchedule P fixedList x j = i then (P j i : ℝ) else 0) =
        (∑ j ∈ fixedJobSet fixedList,
          if nodeSchedule P fixedList x j = i then (P j i : ℝ) else 0) +
        (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
          if nodeSchedule P fixedList x j = i then (P j i : ℝ) else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixedJobSet fixedList)]
      congr 1
      refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have hpart1 : (∑ j ∈ fixedJobSet fixedList,
          if nodeSchedule P fixedList x j = i then (P j i : ℝ) else 0) =
        (pathOverhead P fixedList i : ℝ) := by
      rw [pathOverhead_eq_sum_lookup P fixedList hnodup i, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnot_none : lookupFixed? fixedList j ≠ none :=
        fun h => ((lookupFixed?_eq_none_iff fixedList j).mp h) hj
      obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp hnot_none
      simp only [nodeSchedule, hi', Option.some.injEq]
      split_ifs <;> simp
    have hpart2 : (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
          if nodeSchedule P fixedList x j = i then (P j i : ℝ) else 0) =
        ∑ j : Fin n,
          if minProcRounding (castProc (subProcTime P (fixedJobSet fixedList))) x j = i then
            (subProcTime P (fixedJobSet fixedList) j i : ℝ)
          else 0 := by
      have heq : (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
            if nodeSchedule P fixedList x j = i then (P j i : ℝ) else 0) =
          ∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
            if minProcRounding (castProc (subProcTime P (fixedJobSet fixedList))) x j = i then
              (subProcTime P (fixedJobSet fixedList) j i : ℝ)
            else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ∉ fixedJobSet fixedList := (Finset.mem_filter.mp hj).2
        have hnone : lookupFixed? fixedList j = none :=
          (lookupFixed?_eq_none_iff fixedList j).mpr hj'
        simp [nodeSchedule, hnone, subProcTime, hj']
      rw [heq]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hj' : j ∈ fixedJobSet fixedList := by simpa using hj
      simp [subProcTime, hj']
    rw [hsplit1, hpart1, hpart2]
  rw [makespan_def, makespan_def]
  split_ifs with hm
  · exact Finset.sup'_congr hne rfl fun i _ => hload i
  · exact rfl

/-- Subproblem lower bound `sum_minProcTime_le_mul_lb`: at any subproblem node (defined by a
duplicate-free list of fixed `(job, machine)` pairs), `∑ j, minProcTime P j ≤ m * subproblemLB`. -/
theorem sum_minProcTime_le_mul_lb {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (hnodup : (fixedList.map Prod.fst).Nodup) :
    ∑ j : Fin n, minProcTime (castProc P) j ≤
      (m : ℝ) * (subproblemLB P (fixedJobSet fixedList) (pathOverhead P fixedList) : ℝ) := by
  have hP : ∀ j i, 0 ≤ castProc P j i := fun j i => Nat.cast_nonneg _
  have ht_sum := sum_minProcTime_fixed_le_overhead P fixedList hnodup
  have hx := extremePoints_subset
    (subproblemVertex_mem_extremePoints P (fixedJobSet fixedList) (pathOverhead P fixedList))
  rw [castProc_subProcTime] at hx
  exact sum_minProcTime_le_mul_of_mem_partialLPMS hP ht_sum hx

/-- Predicate stating that a schedule `σ` agrees with all fixed `(job, machine)` pairs in
`fixedList`. -/
def ConsistentWith {n m : ℕ} (σ : Schedule n m) (fixedList : List (Fin n × Fin m)) : Prop :=
  ∀ p ∈ fixedList, σ p.1 = p.2

/-- `nodeSchedule P fixedList x` is consistent with `fixedList` whenever `fixedList` has no
duplicate jobs. -/
theorem nodeSchedule_consistent {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (hnodup : (fixedList.map Prod.fst).Nodup)
    (x : Fin n → Fin m → ℝ) :
    ConsistentWith (nodeSchedule P fixedList x) fixedList := by
  intro p hp
  have hlook := lookupFixed?_eq_some_of_mem hnodup hp
  simp [nodeSchedule, hlook]

/-- Any schedule `σ` consistent with `fixedList` has makespan at least `subproblemLB`. -/
theorem subproblemLB_le_of_consistent {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (hnodup : (fixedList.map Prod.fst).Nodup)
    {σ : Schedule n m} (hcons : ConsistentWith σ fixedList) :
    (subproblemLB P (fixedJobSet fixedList) (pathOverhead P fixedList) : ℝ) ≤
      makespan (castProc P) 0 σ := by
  let M := natMakespan P σ
  have hM : makespan (castProc P) 0 σ = (M : ℝ) := makespan_eq_cast_natMakespan P σ
  rw [hM]
  refine Nat.cast_le.mpr ?_
  by_contra! hlt
  apply subproblemLB_min P (fixedJobSet fixedList) (pathOverhead P fixedList) hlt
  refine ⟨scheduleToLP σ, scheduleToLP_nonneg σ, fun j i hgt => ?_,
    sum_scheduleToLP σ, fun i => ?_⟩
  · rw [scheduleToLP_apply]
    split_ifs with heq
    · subst heq
      have hle : (subProcTime P (fixedJobSet fixedList) j (σ j) : ℝ) ≤ (M : ℝ) := by
        by_cases hj : j ∈ fixedJobSet fixedList
        · simp [subProcTime, hj]
        · have h1 : (P j (σ j) : ℝ) ≤ machineLoad (castProc P) 0 σ (σ j) := by
            rw [machineLoad_def]
            simp only [Pi.zero_apply, zero_add]
            have hle' := Finset.single_le_sum
              (f := fun j' : Fin n => if σ j' = σ j then (P j' (σ j) : ℝ) else 0)
              (fun j' _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl])
              (Finset.mem_univ j)
            simpa using hle'
          have h2 : machineLoad (castProc P) 0 σ (σ j) ≤ (M : ℝ) :=
            hM ▸ machineLoad_le_makespan (castProc P) 0 σ (σ j)
          simpa [subProcTime, hj] using le_trans h1 h2
      linarith
    · rfl
  · have hsplit : (∑ j : Fin n, if σ j = i then (P j i : ℝ) else 0) =
        (∑ j ∈ fixedJobSet fixedList, if σ j = i then (P j i : ℝ) else 0) +
        (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
          if σ j = i then (P j i : ℝ) else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixedJobSet fixedList)]
      congr 1
      refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have hpart1 : (pathOverhead P fixedList i : ℝ) =
        ∑ j ∈ fixedJobSet fixedList, if σ j = i then (P j i : ℝ) else 0 := by
      rw [pathOverhead_eq_sum_lookup P fixedList hnodup i, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnot_none : lookupFixed? fixedList j ≠ none :=
        fun h => ((lookupFixed?_eq_none_iff fixedList j).mp h) hj
      obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp hnot_none
      have hmem : (j, i') ∈ fixedList := mem_of_lookupFixed?_eq_some hi'
      rw [hi', hcons (j, i') hmem]
      simp
    have hpart2 : (∑ j : Fin n,
          (subProcTime P (fixedJobSet fixedList) j i : ℝ) * scheduleToLP σ j i) =
        ∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
          if σ j = i then (P j i : ℝ) else 0 := by
      have heq : (∑ j : Fin n,
            (subProcTime P (fixedJobSet fixedList) j i : ℝ) * scheduleToLP σ j i) =
          ∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet fixedList),
            (subProcTime P (fixedJobSet fixedList) j i : ℝ) * scheduleToLP σ j i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        have hj' : j ∈ fixedJobSet fixedList := by simpa using hj
        simp [subProcTime, hj']
      rw [heq]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∉ fixedJobSet fixedList := (Finset.mem_filter.mp hj).2
      rw [scheduleToLP_apply]
      simp [subProcTime, hj']
    have hload : (∑ j : Fin n, if σ j = i then (P j i : ℝ) else 0) ≤ (M : ℝ) := by
      have hml := machineLoad_le_makespan (castProc P) 0 σ i
      rw [machineLoad_def] at hml
      simpa [hM] using hml
    linarith

/-- Monotonicity of `subproblemLB` when fixing an additional unfixed job `jStar` to machine
`i₀`. -/
theorem subproblemLB_child_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) (jStar : Fin n)
    (hjStar : jStar ∉ fixedJobSet fixedList) (i₀ : Fin m) :
    subproblemLB P (fixedJobSet fixedList) (pathOverhead P fixedList) ≤
      subproblemLB P (fixedJobSet ((jStar, i₀) :: fixedList))
        (pathOverhead P ((jStar, i₀) :: fixedList)) := by
  by_contra! hlt
  apply subproblemLB_min P (fixedJobSet fixedList) (pathOverhead P fixedList) hlt
  let fixed' := fixedJobSet ((jStar, i₀) :: fixedList)
  let t' := pathOverhead P ((jStar, i₀) :: fixedList)
  let T' := subproblemLB P fixed' t'
  obtain ⟨y, hy⟩ := subproblemLB_nonempty P fixed' t'
  let x : Fin n → Fin m → ℝ := fun j i =>
    if j = jStar then (if i = i₀ then 1 else 0) else y j i
  have hfixed' : fixed' = insert jStar (fixedJobSet fixedList) := by
    simp [fixed', fixedJobSet]
  have ht'_eq : ∀ i, (t' i : ℝ) =
      (pathOverhead P fixedList i : ℝ) + if i = i₀ then (P jStar i₀ : ℝ) else 0 := by
    intro i
    simp only [t', pathOverhead, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [add_comm]
    congr 1
    by_cases h : i = i₀
    · subst h; simp
    · simp [h, Ne.symm h]
  have hP_le : (P jStar i₀ : ℝ) ≤ (T' : ℝ) := by
    have hmach := hy.2.2.2 i₀
    have ht0 : (t' i₀ : ℝ) = (pathOverhead P fixedList i₀ : ℝ) + (P jStar i₀ : ℝ) := by
      simpa using ht'_eq i₀
    have hsum_nn : 0 ≤ ∑ j : Fin n, (subProcTime P fixed' j i₀ : ℝ) * y j i₀ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 j i₀)
    have hov_nn : (0 : ℝ) ≤ (pathOverhead P fixedList i₀ : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨x, fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
  · dsimp only [x]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hy.1 j i
  · dsimp only [x]
    split_ifs with hj hi
    · subst hj hi
      have hsub : (subProcTime P (fixedJobSet fixedList) j i : ℝ) = (P j i : ℝ) := by
        simp [subProcTime, hjStar]
      linarith
    · rfl
    · have hsub : (subProcTime P fixed' j i : ℝ) =
          (subProcTime P (fixedJobSet fixedList) j i : ℝ) := by
        simp [subProcTime, hfixed', hj]
      change (subProcTime P (fixedJobSet fixedList) j i : ℝ) > (T' : ℝ) at hgt
      rw [← hsub] at hgt
      exact hy.2.1 j i hgt
  · dsimp only [x]
    split_ifs with hj
    · simp
    · exact hy.2.2.1 j
  · have hsplit : (∑ j : Fin n, (subProcTime P (fixedJobSet fixedList) j i : ℝ) * x j i) =
        (subProcTime P (fixedJobSet fixedList) jStar i : ℝ) * x jStar i +
        ∑ j ∈ Finset.univ.filter (· ≠ jStar),
          (subProcTime P (fixedJobSet fixedList) j i : ℝ) * x j i := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j => (subProcTime P (fixedJobSet fixedList) j i : ℝ) * x j i)
        (Finset.mem_univ jStar)]
      congr 1
      refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ => rfl
    have htail : (∑ j ∈ Finset.univ.filter (· ≠ jStar),
          (subProcTime P (fixedJobSet fixedList) j i : ℝ) * x j i) =
        ∑ j : Fin n, (subProcTime P fixed' j i : ℝ) * y j i := by
      have heq : (∑ j ∈ Finset.univ.filter (· ≠ jStar),
            (subProcTime P (fixedJobSet fixedList) j i : ℝ) * x j i) =
          ∑ j ∈ Finset.univ.filter (· ≠ jStar), (subProcTime P fixed' j i : ℝ) * y j i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≠ jStar := (Finset.mem_filter.mp hj).2
        simp [x, hj', subProcTime, hfixed']
      rw [heq]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hj' : j = jStar := by simpa using hj
      subst hj'
      simp [subProcTime, hfixed']
    have hhead : (pathOverhead P fixedList i : ℝ) +
        (subProcTime P (fixedJobSet fixedList) jStar i : ℝ) * x jStar i = (t' i : ℝ) := by
      rw [ht'_eq i]
      simp only [x, ↓reduceIte, subProcTime, hjStar]
      split_ifs with h
      · subst h; simp
      · simp
    linarith [hy.2.2.2 i]


end Papers.arxiv_2504_15885
