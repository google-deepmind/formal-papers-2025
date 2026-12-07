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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parametric Pruning Polytope and Lenstra–Shmoys–Tardos Rounding

Formalization in Lean with standard axioms of the unrelated parallel machine scheduling polytope
with machine overheads, the Lenstra–Shmoys–Tardos vertex sparsity and bipartite matching rounding
lemmas, and the binary-search 2-approximation guarantee from Encz, Mastrolilli, and Vercesi
(`arXiv:2504.15885v3`, Section 3.1).

## Main declarations

- **Schedules and makespan**: `Schedule`, `machineLoad`, `makespan`, `optMakespan`, and
  `scheduleToLP`.
- **Parametric pruning LP polytope**: `allowedPairs`, `partialLPMS`, `fracJobs`, `fracGraph`,
  `fracCompletion`, `convex_partialLPMS`, `isCompact_partialLPMS`, and
  `exists_extremePoint_of_nonempty`.
- **Vertex sparsity, Hall matching, and rounding**: `eq_zero_of_extremePoint_perturbation`,
  `card_fracJobs_le`, `exists_fracJob_injection`, `exists_lstRounding_schedule`,
  `exists_lstRounding_schedule_makespan`, and `exists_lstRounding_of_extremePoint`.
- **Binary-search minimal makespan and 2-approximation**: `exists_minFeasibleMakespan`,
  `exists_minFeasibleMakespan_le`, `lstRounding_two_approx_of_vertex`,
  `binarySearch_two_approx`, and `binarySearch_two_approx_opt`.
- **Benchmark witness**: `benchmark_witness_nonempty`, verifying joint satisfiability of the
  polytope, extreme points, fractional bipartite graph, and makespan bounds on a 3-job,
  2-machine instance with positive machine overheads.

## Source correspondence

- Machine completion times with overheads $C_S'(i) = t_i + C_S(i)$ and makespan: `machineLoad`,
  `makespan`, `optMakespan`.
- Allowed job–machine pairs $S_T$ and parametric pruning polyhedron
  $\mathrm{PARTIAL\text{-}LP\text{-}MS}_m(\bm{P}, \bm{t}, T)$: `allowedPairs`, `partialLPMS`,
  `fracJobs`, `fracGraph`, `fracCompletion`.
- Lenstra–Shmoys–Tardos vertex bound ($|\mathrm{fracJobs}(\bm{x}^*)| \le m$), injective
  machine assignment on fractional jobs, and $2T$-makespan rounding schedule: `card_fracJobs_le`,
  `exists_fracJob_injection`, `exists_lstRounding_schedule`,
  `exists_lstRounding_schedule_makespan`.
- Binary-search minimal feasible integer threshold $T'$ and $2 T_{\mathrm{opt}}$ rounding
  guarantee: `exists_minFeasibleMakespan`, `binarySearch_two_approx`.

## Formalization Notes

None in Section 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Schedules, Overheads, Machine Loads, and Makespan -/

/-- A deterministic schedule assigning each of `n` jobs to one of `m` machines. -/
abbrev Schedule (n m : ℕ) := Fin n → Fin m

/-- The completion time `t i + ∑ j, [σ j = i] * P j i` of machine `i` under schedule `σ` with
initial machine overhead `t i` and processing time matrix `P`. -/
def machineLoad {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (σ : Schedule n m) (i : Fin m) : ℝ :=
  t i + ∑ j : Fin n, if σ j = i then P j i else 0

/-- Definitional unfolding of `machineLoad`. -/
theorem machineLoad_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (σ : Schedule n m) (i : Fin m) :
    machineLoad P t σ i = t i + ∑ j : Fin n, if σ j = i then P j i else 0 := rfl

/-- Machine loads are nonnegative when processing times and overheads are nonnegative. -/
theorem machineLoad_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i) (σ : Schedule n m) (i : Fin m) :
    0 ≤ machineLoad P t σ i := by
  refine add_nonneg (ht i) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact hP j i
  · exact le_rfl

/-- The makespan of schedule `σ` with overheads `t`, defined as the maximum load over all
machines when `m > 0`, and `0` when `m = 0`. -/
noncomputable def makespan {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (σ : Schedule n m) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (machineLoad P t σ)
  else 0

/-- Definitional unfolding of `makespan`. -/
theorem makespan_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (σ : Schedule n m) :
    makespan P t σ =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (machineLoad P t σ)
      else 0 := rfl

/-- Every machine load is at most the makespan. -/
theorem machineLoad_le_makespan {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (σ : Schedule n m) (i : Fin m) :
    machineLoad P t σ i ≤ makespan P t σ := by
  rw [makespan_def]
  split_ifs with hm
  · exact Finset.le_sup' (machineLoad P t σ) (Finset.mem_univ i)
  · exact absurd i.pos hm

/-- When `m` is nonzero, `makespan P t σ ≤ B` iff every machine load is at most `B`. -/
theorem makespan_le_iff {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {σ : Schedule n m} {B : ℝ} :
    makespan P t σ ≤ B ↔ ∀ i, machineLoad P t σ i ≤ B := by
  refine ⟨fun h i => (machineLoad_le_makespan P t σ i).trans h, fun h => ?_⟩
  rw [makespan_def]
  split_ifs with hm
  · exact Finset.sup'_le _ _ fun i _ => h i
  · exact absurd (NeZero.pos m) hm

/-- Bounding the makespan from per-machine load bounds when `m` is nonzero. -/
theorem makespan_le_of_forall_le {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {σ : Schedule n m} {B : ℝ} (h : ∀ i, machineLoad P t σ i ≤ B) :
    makespan P t σ ≤ B :=
  makespan_le_iff.mpr h

/-- Bounding the makespan from per-machine load bounds when the bound `B` is nonnegative. -/
theorem makespan_le_of_forall_le_of_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {σ : Schedule n m} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, machineLoad P t σ i ≤ B) :
    makespan P t σ ≤ B := by
  by_cases hm : 0 < m
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact makespan_le_of_forall_le h
  · rw [makespan_def]
    split_ifs
    exact hB

/-- When `m` is nonzero, some machine achieves the makespan. -/
theorem exists_machineLoad_eq_makespan {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (t : Fin m → ℝ) (σ : Schedule n m) :
    ∃ i : Fin m, machineLoad P t σ i = makespan P t σ := by
  rw [makespan_def]
  split_ifs with hm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (machineLoad P t σ)
    exact ⟨i, hi.symm⟩
  · exact absurd (NeZero.pos m) hm

/-- Makespan is nonnegative when processing times and overheads are nonnegative. -/
theorem makespan_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i) (σ : Schedule n m) :
    0 ≤ makespan P t σ := by
  by_cases hm : 0 < m
  · exact (machineLoad_nonneg hP ht σ ⟨0, hm⟩).trans (machineLoad_le_makespan P t σ ⟨0, hm⟩)
  · rw [makespan_def]
    split_ifs
    exact le_rfl

/-- The minimum makespan over all schedules `Fin n → Fin m` when `m > 0`, and `0` when `m = 0`. -/
noncomputable def optMakespan {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then
    Finset.univ.inf' ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩ (makespan P t)
  else 0

/-- Definitional unfolding of `optMakespan`. -/
theorem optMakespan_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    optMakespan P t =
      if hm : 0 < m then
        Finset.univ.inf' ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩ (makespan P t)
      else 0 := rfl

/-- The optimal makespan is at most the makespan of any schedule `σ`. -/
theorem optMakespan_le {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (σ : Schedule n m) :
    optMakespan P t ≤ makespan P t σ := by
  rw [optMakespan_def]
  split_ifs with hm
  · exact Finset.inf'_le (makespan P t) (Finset.mem_univ σ)
  · rw [makespan_def]
    split_ifs
    exact le_rfl

/-- When `m` is nonzero, there exists a schedule attaining `optMakespan`. -/
theorem exists_optSchedule {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) :
    ∃ σ : Schedule n m, makespan P t σ = optMakespan P t := by
  rw [optMakespan_def]
  split_ifs with hm
  · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf'
      (⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Schedule n m)).Nonempty)
      (makespan P t)
    exact ⟨σ, hσ.symm⟩
  · exact absurd (NeZero.pos m) hm

/-- Lower bound characterization of `optMakespan` when `m` is nonzero. -/
theorem le_optMakespan_iff {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {B : ℝ} :
    B ≤ optMakespan P t ↔ ∀ σ : Schedule n m, B ≤ makespan P t σ := by
  refine ⟨fun h σ => h.trans (optMakespan_le P t σ), fun h => ?_⟩
  rw [optMakespan_def]
  split_ifs with hm
  · exact Finset.le_inf' _ _ fun σ _ => h σ
  · exact absurd (NeZero.pos m) hm

/-- Optimal makespan is nonnegative when processing times and overheads are nonnegative. -/
theorem optMakespan_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i) :
    0 ≤ optMakespan P t := by
  by_cases hm : 0 < m
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact le_optMakespan_iff.mpr (fun σ => makespan_nonneg hP ht σ)
  · rw [optMakespan_def]
    split_ifs
    exact le_rfl

/-! ### Parametric Pruning Polytope and Fractional Support Graph -/

/-- The set of job–machine pairs `(j, i)` whose processing time satisfies `P j i ≤ T`. -/
noncomputable def allowedPairs {n m : ℕ} (P : Fin n → Fin m → ℝ) (T : ℝ) :
    Finset (Fin n × Fin m) :=
  @Finset.filter (Fin n × Fin m) (fun p => P p.1 p.2 ≤ T) (Classical.decPred _) Finset.univ

/-- Membership characterization for `allowedPairs`. -/
@[simp]
theorem mem_allowedPairs {n m : ℕ} {P : Fin n → Fin m → ℝ} {T : ℝ} {p : Fin n × Fin m} :
    p ∈ allowedPairs P T ↔ P p.1 p.2 ≤ T := by
  simp [allowedPairs]

/-- The parametric pruning linear programming relaxation polyhedron for unrelated machine
scheduling with processing times `P`, machine overheads `t`, and makespan threshold `T`. -/
def partialLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    Set (Fin n → Fin m → ℝ) :=
  { x | (∀ j i, 0 ≤ x j i) ∧
        (∀ j i, P j i > T → x j i = 0) ∧
        (∀ j, ∑ i, x j i = 1) ∧
        (∀ i, t i + ∑ j, P j i * x j i ≤ T) }

/-- Definitional unfolding of `partialLPMS`. -/
theorem partialLPMS_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    partialLPMS P t T =
      { x | (∀ j i, 0 ≤ x j i) ∧
            (∀ j i, P j i > T → x j i = 0) ∧
            (∀ j, ∑ i, x j i = 1) ∧
            (∀ i, t i + ∑ j, P j i * x j i ≤ T) } := rfl

/-- Membership characterization for `partialLPMS`. -/
theorem mem_partialLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} :
    x ∈ partialLPMS P t T ↔
      (∀ j i, 0 ≤ x j i) ∧
      (∀ j i, P j i > T → x j i = 0) ∧
      (∀ j, ∑ i, x j i = 1) ∧
      (∀ i, t i + ∑ j, P j i * x j i ≤ T) := Iff.rfl

/-- Every entry of a feasible solution in `partialLPMS` is at most `1`. -/
theorem le_one_of_mem_partialLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T) (j : Fin n) (i : Fin m) :
    x j i ≤ 1 := by
  calc
    x j i ≤ ∑ i' : Fin m, x j i' :=
      Finset.single_le_sum (fun i' _ => hx.1 j i') (Finset.mem_univ i)
    _ = 1 := hx.2.2.1 j

/-- The polyhedron `partialLPMS P t T` is convex over `ℝ`. -/
theorem convex_partialLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    Convex ℝ (partialLPMS P t T) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j i => ?_, fun j i hP => ?_, fun j => ?_, fun i => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 j i)) (mul_nonneg hb (hy.1 j i))
  · simp [hx.2.1 j i hP, hy.2.1 j i hP]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2.1 j, hy.2.2.1 j]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have hxa : ∑ j : Fin n, P j i * (a * x j i) = a * ∑ j : Fin n, P j i * x j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hyb : ∑ j : Fin n, P j i * (b * y j i) = b * ∑ j : Fin n, P j i * y j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hxa, hyb]
    have h1 : a * (t i + ∑ j : Fin n, P j i * x j i) ≤ a * T :=
      mul_le_mul_of_nonneg_left (hx.2.2.2 i) ha
    have h2 : b * (t i + ∑ j : Fin n, P j i * y j i) ≤ b * T :=
      mul_le_mul_of_nonneg_left (hy.2.2.2 i) hb
    have htab : a * t i + b * t i = t i := by rw [← add_mul, hab, one_mul]
    have hTab : a * T + b * T = T := by rw [← add_mul, hab, one_mul]
    linarith

/-- The polyhedron `partialLPMS P t T` is compact in `Fin n → Fin m → ℝ`. -/
theorem isCompact_partialLPMS {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ) (T : ℝ) :
    IsCompact (partialLPMS P t T) := by
  let box : Set (Fin n → Fin m → ℝ) :=
    Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : partialLPMS P t T ⊆ box := fun x hx j _ i _ =>
    ⟨hx.1 j i, le_one_of_mem_partialLPMS hx j i⟩
  have hclosed : IsClosed (partialLPMS P t T) := by
    have h1 : IsClosed (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | 0 ≤ x j i }) :=
      isClosed_iInter fun j => isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply j))
    have h2 : IsClosed
        (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | P j i > T → x j i = 0 }) := by
      refine isClosed_iInter fun j => isClosed_iInter fun i => ?_
      by_cases hP : P j i > T
      · simp only [hP, true_implies]
        exact isClosed_eq ((continuous_apply i).comp (continuous_apply j)) continuous_const
      · simp only [hP, false_implies, Set.ofPred_true, isClosed_univ]
    have h3 : IsClosed (⋂ j : Fin n, { x : Fin n → Fin m → ℝ | ∑ i, x j i = 1 }) :=
      isClosed_iInter fun j =>
        isClosed_eq
          (continuous_finsetSum Finset.univ fun i _ =>
            (continuous_apply i).comp (continuous_apply j))
          continuous_const
    have h4 : IsClosed
        (⋂ i : Fin m, { x : Fin n → Fin m → ℝ | t i + ∑ j, P j i * x j i ≤ T }) :=
      isClosed_iInter fun i =>
        isClosed_le
          (continuous_const.add
            (continuous_finsetSum Finset.univ fun j _ =>
              continuous_const.mul ((continuous_apply i).comp (continuous_apply j))))
          continuous_const
    have heq : partialLPMS P t T =
        (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | 0 ≤ x j i }) ∩
        (⋂ j : Fin n, ⋂ i : Fin m, { x : Fin n → Fin m → ℝ | P j i > T → x j i = 0 }) ∩
        (⋂ j : Fin n, { x : Fin n → Fin m → ℝ | ∑ i, x j i = 1 }) ∩
        (⋂ i : Fin m, { x : Fin n → Fin m → ℝ | t i + ∑ j, P j i * x j i ≤ T }) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_partialLPMS, and_assoc]
    rw [heq]
    exact ((h1.inter h2).inter h3).inter h4
  exact hbox.of_isClosed_subset hclosed hsub

/-- Every nonempty `partialLPMS` polyhedron possesses at least one extreme point (vertex). -/
theorem exists_extremePoint_of_nonempty {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} (hne : (partialLPMS P t T).Nonempty) :
    (Set.extremePoints ℝ (partialLPMS P t T)).Nonempty :=
  (isCompact_partialLPMS P t T).extremePoints_nonempty hne

/-- The set of fractional jobs in an LP point `x`, i.e., jobs `j` having some machine `i` with
`0 < x j i < 1`. -/
noncomputable def fracJobs {n m : ℕ} (x : Fin n → Fin m → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j => ∃ i, 0 < x j i ∧ x j i < 1) (Classical.decPred _) Finset.univ

/-- Membership characterization for `fracJobs`. -/
@[simp]
theorem mem_fracJobs {n m : ℕ} {x : Fin n → Fin m → ℝ} {j : Fin n} :
    j ∈ fracJobs x ↔ ∃ i, 0 < x j i ∧ x j i < 1 := by
  simp [fracJobs]

/-- The bipartite fractional support graph on `Fin n ⊕ Fin m`, connecting job `Sum.inl j` and
machine `Sum.inr i` whenever `0 < x j i ∧ x j i < 1`. -/
def fracGraph {n m : ℕ} (x : Fin n → Fin m → ℝ) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl j, Sum.inr i => 0 < x j i ∧ x j i < 1
    | Sum.inr i, Sum.inl j => 0 < x j i ∧ x j i < 1
    | _, _ => False
  symm := ⟨fun u v h => by rcases u with j | i <;> rcases v with j' | i' <;> simp_all⟩
  loopless := ⟨fun u h => by rcases u with j | i <;> simp_all⟩

/-- Adjacency between job `Sum.inl j` and machine `Sum.inr i` in `fracGraph x`. -/
@[simp]
theorem fracGraph_adj_inl_inr {n m : ℕ} (x : Fin n → Fin m → ℝ) (j : Fin n) (i : Fin m) :
    (fracGraph x).Adj (Sum.inl j) (Sum.inr i) ↔ 0 < x j i ∧ x j i < 1 := Iff.rfl

/-- Adjacency between machine `Sum.inr i` and job `Sum.inl j` in `fracGraph x`. -/
@[simp]
theorem fracGraph_adj_inr_inl {n m : ℕ} (x : Fin n → Fin m → ℝ) (i : Fin m) (j : Fin n) :
    (fracGraph x).Adj (Sum.inr i) (Sum.inl j) ↔ 0 < x j i ∧ x j i < 1 := Iff.rfl

/-- No two job vertices are adjacent in `fracGraph x`. -/
@[simp]
theorem not_fracGraph_adj_inl_inl {n m : ℕ} (x : Fin n → Fin m → ℝ) (j₁ j₂ : Fin n) :
    ¬ (fracGraph x).Adj (Sum.inl j₁) (Sum.inl j₂) := by
  simp [fracGraph]

/-- No two machine vertices are adjacent in `fracGraph x`. -/
@[simp]
theorem not_fracGraph_adj_inr_inr {n m : ℕ} (x : Fin n → Fin m → ℝ) (i₁ i₂ : Fin m) :
    ¬ (fracGraph x).Adj (Sum.inr i₁) (Sum.inr i₂) := by
  simp [fracGraph]

/-- A job belongs to `fracJobs x` iff it has an adjacent machine in `fracGraph x`. -/
theorem mem_fracJobs_iff_exists_adj {n m : ℕ} {x : Fin n → Fin m → ℝ} {j : Fin n} :
    j ∈ fracJobs x ↔ ∃ i, (fracGraph x).Adj (Sum.inl j) (Sum.inr i) := by
  simp

/-- The fractional completion time `t i + ∑ j, P j i * x j i` of machine `i` under LP vector `x`. -/
def fracCompletion {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (i : Fin m) : ℝ :=
  t i + ∑ j : Fin n, P j i * x j i

/-- Definitional unfolding of `fracCompletion`. -/
theorem fracCompletion_def {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (i : Fin m) :
    fracCompletion P t x i = t i + ∑ j : Fin n, P j i * x j i := rfl

/-- Fractional completion time is nonnegative when `P`, `t`, and `x` are entrywise nonnegative. -/
theorem fracCompletion_nonneg {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {x : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i)
    (hx : ∀ j i, 0 ≤ x j i) (i : Fin m) :
    0 ≤ fracCompletion P t x i :=
  add_nonneg (ht i) (Finset.sum_nonneg fun j _ => mul_nonneg (hP j i) (hx j i))

/-- Embed an integer schedule `σ` into `Fin n → Fin m → ℝ` as a 0-1 indicator matrix. -/
def scheduleToLP {n m : ℕ} (σ : Schedule n m) : Fin n → Fin m → ℝ :=
  fun j i => if σ j = i then 1 else 0

/-- Coordinate evaluation of `scheduleToLP`. -/
theorem scheduleToLP_apply {n m : ℕ} (σ : Schedule n m) (j : Fin n) (i : Fin m) :
    scheduleToLP σ j i = if σ j = i then 1 else 0 := rfl

/-- Indicator entries of `scheduleToLP` are nonnegative. -/
theorem scheduleToLP_nonneg {n m : ℕ} (σ : Schedule n m) (j : Fin n) (i : Fin m) :
    0 ≤ scheduleToLP σ j i := by
  rw [scheduleToLP_apply]
  split_ifs <;> norm_num

/-- Each job in `scheduleToLP σ` has assignment sum `1`. -/
@[simp]
theorem sum_scheduleToLP {n m : ℕ} (σ : Schedule n m) (j : Fin n) :
    ∑ i : Fin m, scheduleToLP σ j i = 1 := by
  simp [scheduleToLP]

/-- The fractional completion time of `scheduleToLP σ` equals `machineLoad P t σ`. -/
@[simp]
theorem fracCompletion_scheduleToLP {n m : ℕ} (P : Fin n → Fin m → ℝ) (t : Fin m → ℝ)
    (σ : Schedule n m) (i : Fin m) :
    fracCompletion P t (scheduleToLP σ) i = machineLoad P t σ i := by
  simp [fracCompletion, machineLoad, scheduleToLP]

/-- Any schedule `σ` with `makespan P t σ ≤ T` embeds into `partialLPMS P t T` when `P ≥ 0`
and `t ≥ 0`. -/
theorem scheduleToLP_mem_partialLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i) {σ : Schedule n m}
    (hσ : makespan P t σ ≤ T) :
    scheduleToLP σ ∈ partialLPMS P t T := by
  refine ⟨scheduleToLP_nonneg σ, fun j i hgt => ?_, sum_scheduleToLP σ, fun i => ?_⟩
  · rw [scheduleToLP_apply]
    split_ifs with heq
    · subst heq
      have hle : P j (σ j) ≤ T := by
        have h1 : P j (σ j) ≤ machineLoad P t σ (σ j) := by
          rw [machineLoad_def]
          have hsingle : P j (σ j) ≤ ∑ j' : Fin n, if σ j' = σ j then P j' (σ j) else 0 := by
            have hmem : j ∈ Finset.univ := Finset.mem_univ j
            have hle' := Finset.single_le_sum
              (f := fun j' : Fin n => if σ j' = σ j then P j' (σ j) else 0)
              (fun j' _ => by split_ifs <;> [exact hP j' (σ j); exact le_rfl]) hmem
            simpa using hle'
          linarith [ht (σ j)]
        exact h1.trans ((machineLoad_le_makespan P t σ (σ j)).trans hσ)
      linarith
    · rfl
  · rw [← fracCompletion_def, fracCompletion_scheduleToLP]
    exact (machineLoad_le_makespan P t σ i).trans hσ

/-! ### Lenstra–Shmoys–Tardos Vertex Sparsity and Rounding -/

/-- The finite set of machines fractionally assigned to job `j` in `x`. -/
noncomputable def fracNeighbors {n m : ℕ} (x : Fin n → Fin m → ℝ) (j : Fin n) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i => 0 < x j i ∧ x j i < 1) (Classical.decPred _) Finset.univ

/-- Membership characterization for `fracNeighbors`. -/
@[simp]
theorem mem_fracNeighbors {n m : ℕ} {x : Fin n → Fin m → ℝ} {j : Fin n} {i : Fin m} :
    i ∈ fracNeighbors x j ↔ 0 < x j i ∧ x j i < 1 := by
  simp [fracNeighbors]

/-- The neighborhood `N(S)` of a subset of jobs `S` in `fracGraph x`. -/
noncomputable def fracNeighborhood {n m : ℕ} (x : Fin n → Fin m → ℝ) (S : Finset (Fin n)) :
    Finset (Fin m) :=
  S.biUnion (fracNeighbors x)

/-- Membership characterization for `fracNeighborhood`. -/
@[simp]
theorem mem_fracNeighborhood {n m : ℕ} {x : Fin n → Fin m → ℝ} {S : Finset (Fin n)} {i : Fin m} :
    i ∈ fracNeighborhood x S ↔ ∃ j ∈ S, 0 < x j i ∧ x j i < 1 := by
  simp [fracNeighborhood]

/-- The set of fractional edges `(j, i)` incident to a subset of jobs `S`. -/
noncomputable def fracEdgesIn {n m : ℕ} (x : Fin n → Fin m → ℝ) (S : Finset (Fin n)) :
    Finset (Fin n × Fin m) :=
  @Finset.filter (Fin n × Fin m)
    (fun p => p.1 ∈ S ∧ 0 < x p.1 p.2 ∧ x p.1 p.2 < 1) (Classical.decPred _) Finset.univ

/-- Membership characterization for `fracEdgesIn`. -/
@[simp]
theorem mem_fracEdgesIn {n m : ℕ} {x : Fin n → Fin m → ℝ} {S : Finset (Fin n)}
    {p : Fin n × Fin m} :
    p ∈ fracEdgesIn x S ↔ p.1 ∈ S ∧ 0 < x p.1 p.2 ∧ x p.1 p.2 < 1 := by
  simp [fracEdgesIn]

private lemma add_smul_mem_partialLPMS {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} {x δ : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T)
    (hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0)
    (hrow : ∀ j, ∑ i, δ j i = 0) (hcol : ∀ i, ∑ j, P j i * δ j i = 0)
    {c : ℝ} (hc : ∀ j i, 0 < x j i ∧ x j i < 1 → |c| * |δ j i| ≤ x j i) :
    x + c • δ ∈ partialLPMS P t T := by
  refine ⟨fun j i => ?_, fun j i hP => ?_, fun j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hfrac : 0 < x j i ∧ x j i < 1
    · have h1 := neg_le_abs (c * δ j i)
      rw [abs_mul] at h1
      linarith [hc j i hfrac]
    · rw [hsupp j i hfrac, mul_zero, add_zero]
      exact hx.1 j i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx0 : x j i = 0 := hx.2.1 j i hP
    have hnot : ¬ (0 < x j i ∧ x j i < 1) := by simp [hx0]
    rw [hx0, hsupp j i hnot, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.1 j, hrow j, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum : ∑ j : Fin n, P j i * (c * δ j i) = 0 := by
      have heq : ∑ j : Fin n, P j i * (c * δ j i) = c * ∑ j : Fin n, P j i * δ j i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq, hcol i, mul_zero]
    rw [hsum, add_zero]
    exact hx.2.2.2 i

/-- At any extreme point `x` of `partialLPMS P t T`, every perturbation `δ` supported on
fractional coordinates `(j, i)` (where `0 < x j i < 1`) that preserves all job sums and all
machine loads must vanish identically. -/
theorem eq_zero_of_extremePoint_perturbation {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} {x δ : Fin n → Fin m → ℝ} (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T))
    (hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0)
    (hrow : ∀ j, ∑ i, δ j i = 0) (hcol : ∀ i, ∑ j, P j i * δ j i = 0) :
    δ = 0 := by
  by_contra hδ
  have hex : ∃ p : Fin n × Fin m, δ p.1 p.2 ≠ 0 := by
    by_contra! hall
    exact hδ (funext fun j => funext fun i => hall (j, i))
  obtain ⟨p₀, hp₀⟩ := hex
  let E : Finset (Fin n × Fin m) :=
    @Finset.filter (Fin n × Fin m) (fun p => 0 < x p.1 p.2 ∧ x p.1 p.2 < 1)
      (Classical.decPred _) Finset.univ
  have hp₀_mem : p₀ ∈ E := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    exact hp₀ (hsupp p₀.1 p₀.2 hnot)
  have hE : E.Nonempty := ⟨p₀, hp₀_mem⟩
  let m₀ : ℝ := E.inf' hE (fun p => x p.1 p.2)
  have hm₀_pos : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp.1
  let M : ℝ := 1 + ∑ p : Fin n × Fin m, |δ p.1 p.2|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ p : Fin n × Fin m, |δ p.1 p.2| :=
      Finset.sum_nonneg fun p _ => abs_nonneg _
    linarith
  let ε : ℝ := m₀ / M
  have hε_pos : 0 < ε := div_pos hm₀_pos hM_pos
  have hbound : ∀ j i, 0 < x j i ∧ x j i < 1 → ε * |δ j i| ≤ x j i := by
    intro j i hfrac
    have hmem : (j, i) ∈ E := by
      simp [E, hfrac]
    have hm₀_le : m₀ ≤ x j i := Finset.inf'_le (fun p : Fin n × Fin m => x p.1 p.2) hmem
    have hδ_le : |δ j i| ≤ M := by
      have hsingle : |δ j i| ≤ ∑ p : Fin n × Fin m, |δ p.1 p.2| :=
        Finset.single_le_sum (f := fun p : Fin n × Fin m => |δ p.1 p.2|)
          (fun p _ => abs_nonneg _) (Finset.mem_univ (j, i))
      linarith
    have hdiv_le : |δ j i| / M ≤ 1 := div_le_one_of_le₀ hδ_le hM_pos.le
    calc
      ε * |δ j i| = m₀ * (|δ j i| / M) := by ring
      _ ≤ m₀ * 1 := mul_le_mul_of_nonneg_left hdiv_le hm₀_pos.le
      _ = m₀ := mul_one m₀
      _ ≤ x j i := hm₀_le
  have hx_mem : x ∈ partialLPMS P t T := extremePoints_subset hx
  have hx_pos : x + ε • δ ∈ partialLPMS P t T :=
    add_smul_mem_partialLPMS hx_mem hsupp hrow hcol fun j i h => by
      rw [abs_of_pos hε_pos]
      exact hbound j i h
  have hx_neg : x + (-ε) • δ ∈ partialLPMS P t T :=
    add_smul_mem_partialLPMS hx_mem hsupp hrow hcol fun j i h => by
      rw [abs_neg, abs_of_pos hε_pos]
      exact hbound j i h
  have hseg : x ∈ openSegment ℝ (x + ε • δ) (x + (-ε) • δ) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext j i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq : x + ε • δ = x := ((mem_extremePoints.mp hx).2 _ hx_pos _ hx_neg hseg).1
  have hsmul : ε • δ = 0 := add_eq_left.mp heq
  exact hδ ((smul_eq_zero.mp hsmul).resolve_left hε_pos.ne')

/-- Every fractional job in `partialLPMS P t T` is fractionally assigned to at least `2`
machines. -/
theorem two_le_card_fracNeighbors {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T) {j : Fin n} (hj : j ∈ fracJobs x) :
    2 ≤ (fracNeighbors x j).card := by
  by_contra! hlt
  have hne : (fracNeighbors x j).Nonempty := by
    obtain ⟨i, hi⟩ := mem_fracJobs.mp hj
    exact ⟨i, mem_fracNeighbors.mpr hi⟩
  have hcard : (fracNeighbors x j).card = 1 := by
    have hpos : 1 ≤ (fracNeighbors x j).card := hne.card_pos
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hi₀_mem : i₀ ∈ fracNeighbors x j := hi₀ ▸ Finset.mem_singleton_self i₀
  obtain ⟨h0, h1⟩ := mem_fracNeighbors.mp hi₀_mem
  have hother : ∀ i : Fin m, i ≠ i₀ → x j i = 0 := by
    intro i hne_i
    have hnot : i ∉ fracNeighbors x j := by
      rw [hi₀, Finset.mem_singleton]
      exact hne_i
    rw [mem_fracNeighbors, not_and_or, not_lt, not_lt] at hnot
    have hle1 : x j i ≤ 1 := le_one_of_mem_partialLPMS hx j i
    rcases hnot with hle0 | hge1
    · exact le_antisymm hle0 (hx.1 j i)
    · have hx1 : x j i = 1 := le_antisymm hle1 hge1
      have hpair : x j i + x j i₀ ≤ ∑ i' : Fin m, x j i' := by
        have hsub : ({i, i₀} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i' _ _ => hx.1 j i')
        rwa [Finset.sum_pair hne_i] at hsum_sub
      rw [hx1, hx.2.2.1 j] at hpair
      linarith
  have hsum_eq : ∑ i : Fin m, x j i = x j i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hne_i => hother i hne_i)
      (fun h => absurd (Finset.mem_univ _) h)
  rw [hx.2.2.1 j] at hsum_eq
  linarith

/-- For any extreme point `x` of `partialLPMS P t T` and any subset of jobs `S`, the number of
fractional edges incident to `S` is at most `S.card + (fracNeighborhood x S).card`. -/
theorem card_fracEdgesIn_le {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T))
    (S : Finset (Fin n)) :
    (fracEdgesIn x S).card ≤ S.card + (fracNeighborhood x S).card := by
  let E := { p : Fin n × Fin m // p ∈ fracEdgesIn x S }
  let J := { j : Fin n // j ∈ S }
  let M := { i : Fin m // i ∈ fracNeighborhood x S }
  let L : (E → ℝ) →ₗ[ℝ] (J → ℝ) × (M → ℝ) :=
    { toFun := fun v =>
        ( fun j => ∑ i : M,
            if h : (j.1, i.1) ∈ fracEdgesIn x S then v ⟨(j.1, i.1), h⟩ else 0,
          fun i => ∑ j : J,
            if h : (j.1, i.1) ∈ fracEdgesIn x S then
              P j.1 i.1 * v ⟨(j.1, i.1), h⟩
            else 0 )
      map_add' := fun u v => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp [mul_add]
      map_smul' := fun c v => by
        ext <;> simp only [Prod.smul_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · ring
          · simp }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let δ : Fin n → Fin m → ℝ := fun j i =>
      if h : (j, i) ∈ fracEdgesIn x S then v ⟨(j, i), h⟩ else 0
    have hδ_not : ∀ {j i}, (j, i) ∉ fracEdgesIn x S → δ j i = 0 := by
      intro j i hnot
      dsimp only [δ]
      split_ifs
      rfl
    have hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0 := by
      intro j i hnot
      exact hδ_not (by rw [mem_fracEdgesIn]; tauto)
    have hrow : ∀ j, ∑ i : Fin m, δ j i = 0 := by
      intro j
      by_cases hj : j ∈ S
      · have hL1 : (L v).1 ⟨j, hj⟩ = 0 := congr_fun (congr_arg Prod.fst hv) ⟨j, hj⟩
        have hsub : ∑ i : M, δ j i.1 = ∑ i : Fin m, δ j i := by
          rw [Finset.sum_coe_sort (fracNeighborhood x S) (δ j)]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          refine hδ_not ?_
          rw [mem_fracEdgesIn]
          rintro ⟨hj', hfrac⟩
          exact hi (mem_fracNeighborhood.mpr ⟨j, hj', hfrac⟩)
        have hL1_eq : (L v).1 ⟨j, hj⟩ = ∑ i : M, δ j i.1 := rfl
        rw [← hsub, ← hL1_eq, hL1]
      · refine Finset.sum_eq_zero fun i _ => ?_
        exact hδ_not (by rw [mem_fracEdgesIn]; tauto)
    have hcol : ∀ i, ∑ j : Fin n, P j i * δ j i = 0 := by
      intro i
      by_cases hi : i ∈ fracNeighborhood x S
      · have hL2 : (L v).2 ⟨i, hi⟩ = 0 := congr_fun (congr_arg Prod.snd hv) ⟨i, hi⟩
        have hsub : ∑ j : J, P j.1 i * δ j.1 i = ∑ j : Fin n, P j i * δ j i := by
          rw [Finset.sum_coe_sort S (fun j => P j i * δ j i)]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          rw [hδ_not (by rw [mem_fracEdgesIn]; tauto), mul_zero]
        have hL2_eq : (L v).2 ⟨i, hi⟩ = ∑ j : J, P j.1 i * δ j.1 i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [L, δ]
          split_ifs
          · rfl
          · rw [mul_zero]
        rw [← hsub, ← hL2_eq, hL2]
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : (j, i) ∉ fracEdgesIn x S := by
          rw [mem_fracEdgesIn]
          rintro ⟨hj, hfrac⟩
          exact hi (mem_fracNeighborhood.mpr ⟨j, hj, hfrac⟩)
        rw [hδ_not hnot, mul_zero]
    have hδ0 : δ = 0 := eq_zero_of_extremePoint_perturbation hx hsupp hrow hcol
    ext ⟨⟨j, i⟩, hp⟩
    have hij : δ j i = 0 := congr_fun (congr_fun hδ0 j) i
    have hval : δ j i = v ⟨(j, i), hp⟩ := by
      dsimp only [δ]
      split_ifs
      rfl
    exact hval.symm.trans hij
  by_contra! hlt
  have hfin_V : Module.finrank ℝ (E → ℝ) = (fracEdgesIn x S).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hfin_W : Module.finrank ℝ ((J → ℝ) × (M → ℝ)) =
      S.card + (fracNeighborhood x S).card := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe]
  have hfin_lt : Module.finrank ℝ ((J → ℝ) × (M → ℝ)) < Module.finrank ℝ (E → ℝ) := by
    omega
  exact LinearMap.ker_ne_bot_of_finrank_lt hfin_lt hker

private lemma card_fracEdgesIn_eq_sum {n m : ℕ} (x : Fin n → Fin m → ℝ) (S : Finset (Fin n)) :
    (fracEdgesIn x S).card = ∑ j ∈ S, (fracNeighbors x j).card := by
  have heq : fracEdgesIn x S =
      S.biUnion fun j =>
        (fracNeighbors x j).map ⟨fun i => (j, i), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨j, i⟩
    simp only [mem_fracEdgesIn, Finset.mem_biUnion, Finset.mem_map, mem_fracNeighbors]
    constructor
    · rintro ⟨hj, h0, h1⟩
      exact ⟨j, hj, i, ⟨h0, h1⟩, rfl⟩
    · rintro ⟨j', hj', i', ⟨h0, h1⟩, hpair⟩
      rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
      exact ⟨hj', h0, h1⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => Finset.card_map _
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [Finset.mem_map] at hp₁ hp₂
    obtain ⟨i₁, _, rfl⟩ := hp₁
    obtain ⟨i₂, _, hpair⟩ := hp₂
    exact hne (Prod.ext_iff.mp hpair).1.symm

/-- Hall's marriage condition on fractional jobs: for every subset `S ⊆ fracJobs x` at an extreme
point `x` of `partialLPMS P t T`, `S.card ≤ (fracNeighborhood x S).card`. -/
theorem hall_condition_fracJobs {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T))
    {S : Finset (Fin n)} (hS : S ⊆ fracJobs x) :
    S.card ≤ (fracNeighborhood x S).card := by
  have hx_mem : x ∈ partialLPMS P t T := extremePoints_subset hx
  have h2 : 2 * S.card ≤ (fracEdgesIn x S).card := by
    rw [card_fracEdgesIn_eq_sum]
    calc
      2 * S.card = ∑ _j ∈ S, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ S, (fracNeighbors x j).card :=
        Finset.sum_le_sum fun j hj => two_le_card_fracNeighbors hx_mem (hS hj)
  have hle := card_fracEdgesIn_le hx S
  omega

/-- Every extreme point `x` of `partialLPMS P t T` has at most `m` fractional jobs. -/
theorem card_fracJobs_le {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T)) :
    (fracJobs x).card ≤ m := by
  have hhall := hall_condition_fracJobs hx (Finset.Subset.refl (fracJobs x))
  have hsub : (fracNeighborhood x (fracJobs x)).card ≤ m := by
    calc
      (fracNeighborhood x (fracJobs x)).card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_univ _
      _ = m := Finset.card_fin m
  exact hhall.trans hsub

/-- At any extreme point `x` of `partialLPMS P t T`, there exists an injection `φ : Fin n → Fin m`
on `fracJobs x` mapping each fractional job `j` to a machine `φ j` with `0 < x j (φ j) < 1`. -/
theorem exists_fracJob_injection {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ} {T : ℝ}
    {x : Fin n → Fin m → ℝ} (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T)) :
    ∃ φ : Fin n → Fin m,
      Set.InjOn φ (fracJobs x) ∧ ∀ j ∈ fracJobs x, 0 < x j (φ j) ∧ x j (φ j) < 1 := by
  have hx_mem : x ∈ partialLPMS P t T := extremePoints_subset hx
  by_cases hm : 0 < m
  · let J_frac := { j : Fin n // j ∈ fracJobs x }
    let t_hall : J_frac → Finset (Fin m) := fun j => fracNeighbors x j.1
    have hhall : ∀ S' : Finset J_frac, S'.card ≤ (S'.biUnion t_hall).card := by
      intro S'
      let S : Finset (Fin n) := S'.image Subtype.val
      have hS_sub : S ⊆ fracJobs x := Finset.image_subset_iff.mpr fun j _ => j.2
      have hS_card : S.card = S'.card :=
        Finset.card_image_of_injective S' Subtype.val_injective
      have hS_nbhd : fracNeighborhood x S = S'.biUnion t_hall := by
        dsimp only [fracNeighborhood, S]
        rw [Finset.image_biUnion]
      rw [← hS_card, ← hS_nbhd]
      exact hall_condition_fracJobs hx hS_sub
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t_hall).mp hhall
    let i₀ : Fin m := ⟨0, hm⟩
    let φ : Fin n → Fin m := fun j => if hj : j ∈ fracJobs x then f ⟨j, hj⟩ else i₀
    refine ⟨φ, fun j₁ hj₁ j₂ hj₂ hEq => ?_, fun j hj => ?_⟩
    · have h1 : φ j₁ = f ⟨j₁, hj₁⟩ := by
        dsimp only [φ]; split_ifs <;> first | rfl | contradiction
      have h2 : φ j₂ = f ⟨j₂, hj₂⟩ := by
        dsimp only [φ]; split_ifs <;> first | rfl | contradiction
      rw [h1, h2] at hEq
      exact Subtype.ext_iff.mp (hf_inj hEq)
    · have h1 : φ j = f ⟨j, hj⟩ := by
        dsimp only [φ]
        split_ifs
        rfl
      rw [h1]
      exact mem_fracNeighbors.mp (hf_mem ⟨j, hj⟩)
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    by_cases hn : 0 < n
    · have hsum := hx_mem.2.2.1 ⟨0, hn⟩
      simp at hsum
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩

private lemma exists_unique_one_of_not_mem_fracJobs {n m : ℕ} {P : Fin n → Fin m → ℝ}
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

/-- Rounding a feasible point `x ∈ partialLPMS P t T` by keeping integral job assignments and
routing fractional jobs along an injection `φ : Fin n → Fin m` yields a schedule `σ` whose
machine loads are at most `2 * T`. -/
theorem exists_lstRounding_schedule {n m : ℕ} {P : Fin n → Fin m → ℝ} {t : Fin m → ℝ}
    {T : ℝ} {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T)
    (hP : ∀ j i, 0 ≤ P j i) (hT : 0 ≤ T) {φ : Fin n → Fin m}
    (hφ_inj : Set.InjOn φ (fracJobs x))
    (hφ_mem : ∀ j ∈ fracJobs x, 0 < x j (φ j) ∧ x j (φ j) < 1) :
    ∃ σ : Schedule n m,
      (∀ j, j ∉ fracJobs x → ∀ i, x j i = 1 → σ j = i) ∧
      (∀ j ∈ fracJobs x, σ j = φ j) ∧
      (∀ i, machineLoad P t σ i ≤ 2 * T) := by
  by_cases hm : 0 < m
  · let i₀ : Fin m := ⟨0, hm⟩
    let σ : Schedule n m := fun j =>
      if hj : j ∈ fracJobs x then φ j
      else if hi : ∃ i, x j i = 1 then hi.choose else i₀
    have hσ_int : ∀ j, j ∉ fracJobs x → ∀ i, x j i = 1 → σ j = i := by
      intro j hj i hi
      obtain ⟨i', hi', huniq⟩ := exists_unique_one_of_not_mem_fracJobs hx hj
      have hex : ∃ i, x j i = 1 := ⟨i', hi'⟩
      have h1 : σ j = hex.choose := by
        dsimp only [σ]
        split_ifs
        rfl
      rw [h1]
      exact (huniq hex.choose hex.choose_spec).trans (huniq i hi).symm
    have hσ_frac : ∀ j ∈ fracJobs x, σ j = φ j := fun j hj => by
      dsimp only [σ]
      split_ifs
      rfl
    refine ⟨σ, hσ_int, hσ_frac, fun i => ?_⟩
    rw [machineLoad_def]
    have hsplit : (∑ j : Fin n, if σ j = i then P j i else 0) =
        (∑ j ∈ Finset.univ.filter (· ∉ fracJobs x), if σ j = i then P j i else 0) +
        (∑ j ∈ fracJobs x, if σ j = i then P j i else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fracJobs x)
        (fun j => if σ j = i then P j i else 0), add_comm]
      congr 1
      refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have hint_le : (∑ j ∈ Finset.univ.filter (· ∉ fracJobs x), if σ j = i then P j i else 0) ≤
        ∑ j : Fin n, P j i * x j i := by
      have heq : (∑ j ∈ Finset.univ.filter (· ∉ fracJobs x), if σ j = i then P j i else 0) =
          ∑ j ∈ Finset.univ.filter (· ∉ fracJobs x), P j i * x j i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ∉ fracJobs x := (Finset.mem_filter.mp hj).2
        obtain ⟨i', hi', huniq⟩ := exists_unique_one_of_not_mem_fracJobs hx hj'
        have hσi' : σ j = i' := hσ_int j hj' i' hi'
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
    have hfrac_le : (∑ j ∈ fracJobs x, if σ j = i then P j i else 0) ≤ T := by
      have heq : (∑ j ∈ fracJobs x, if σ j = i then P j i else 0) =
          ∑ j ∈ fracJobs x, if φ j = i then P j i else 0 :=
        Finset.sum_congr rfl fun j hj => by rw [hσ_frac j hj]
      rw [heq]
      by_cases hex : ∃ j₀ ∈ fracJobs x, φ j₀ = i
      · obtain ⟨j₀, hj₀, hφj₀⟩ := hex
        have hsingle : (∑ j ∈ fracJobs x, if φ j = i then P j i else 0) = P j₀ i := by
          rw [Finset.sum_eq_single_of_mem j₀ hj₀]
          · split_ifs
            rfl
          · intro j hj hne
            split_ifs with heq_i
            · exact False.elim (hne (hφ_inj hj hj₀ (heq_i.trans hφj₀.symm)))
            · rfl
        rw [hsingle, ← hφj₀]
        by_contra! hgt
        have hx0 := hx.2.1 j₀ (φ j₀) hgt
        linarith [(hφ_mem j₀ hj₀).1]
      · push Not at hex
        have hzero : (∑ j ∈ fracJobs x, if φ j = i then P j i else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            split_ifs with heq_i
            · exact False.elim (hex j hj heq_i)
            · rfl
        rw [hzero]
        exact hT
    linarith [hx.2.2.2 i]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    by_cases hn : 0 < n
    · have hsum := hx.2.2.1 ⟨0, hn⟩
      simp at hsum
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩

/-- Rounding a feasible point `x ∈ partialLPMS P t T` along an injection `φ` on `fracJobs x`
yields a schedule `σ` with `makespan P t σ ≤ 2 * T` when `m` is nonzero and `P, t ≥ 0`. -/
theorem exists_lstRounding_schedule_makespan {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T)
    (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i) {φ : Fin n → Fin m}
    (hφ_inj : Set.InjOn φ (fracJobs x))
    (hφ_mem : ∀ j ∈ fracJobs x, 0 < x j (φ j) ∧ x j (φ j) < 1) :
    ∃ σ : Schedule n m,
      (∀ j, j ∉ fracJobs x → ∀ i, x j i = 1 → σ j = i) ∧
      (∀ j ∈ fracJobs x, σ j = φ j) ∧
      makespan P t σ ≤ 2 * T := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hT : 0 ≤ T := by
    have hsum : 0 ≤ ∑ j : Fin n, P j i₀ * x j i₀ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hP j i₀) (hx.1 j i₀)
    linarith [ht i₀, hx.2.2.2 i₀]
  obtain ⟨σ, h1, h2, h3⟩ := exists_lstRounding_schedule hx hP hT hφ_inj hφ_mem
  exact ⟨σ, h1, h2, makespan_le_of_forall_le h3⟩

/-- Combining vertex matching existence and rounding: any extreme point `x` of `partialLPMS P t T`
(with `P, t ≥ 0`) rounds to a schedule `σ` with `makespan P t σ ≤ 2 * T`. -/
theorem exists_lstRounding_of_extremePoint {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T))
    (hP : ∀ j i, 0 ≤ P j i) (ht : ∀ i, 0 ≤ t i) :
    ∃ σ : Schedule n m,
      (∀ j, j ∉ fracJobs x → ∀ i, x j i = 1 → σ j = i) ∧
      makespan P t σ ≤ 2 * T := by
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := exists_fracJob_injection hx
  obtain ⟨σ, h1, _, h3⟩ :=
    exists_lstRounding_schedule_makespan (extremePoints_subset hx) hP ht hφ_inj hφ_mem
  exact ⟨σ, h1, h3⟩

/-! ### Binary-Search Minimal Makespan and 2-Approximation Guarantee -/

private lemma nat_schedule_makespan_eq_cast {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (t : Fin m → ℕ) (σ : Schedule n m) :
    ∃ M : ℕ, makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ = (M : ℝ) := by
  let M_nat : Fin m → ℕ := fun i => t i + ∑ j : Fin n, if σ j = i then P j i else 0
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  let M : ℕ := Finset.univ.sup' hne M_nat
  refine ⟨M, ?_⟩
  rw [makespan_def]
  split_ifs with hm
  · have hload : ∀ i : Fin m,
        machineLoad (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ i = (M_nat i : ℝ) := by
      intro i
      simp only [machineLoad, M_nat, Nat.cast_add, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hcomp :
        ((Finset.univ.sup' hne M_nat : ℕ) : ℝ) =
          Finset.univ.sup' hne (fun i => (M_nat i : ℝ)) :=
      Finset.apply_sup'_eq_sup'_comp hne (Nat.cast : ℕ → ℝ) (fun a b => Nat.cast_max a b)
    change Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (machineLoad (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ) =
      ((Finset.univ.sup' hne M_nat : ℕ) : ℝ)
    rw [hcomp]
    exact Finset.sup'_congr hne rfl fun i _ => hload i
  · exact absurd (NeZero.pos m) hm

/-- For natural-number processing times `P` and machine overheads `t` with `m > 0`, there exists
a minimal natural number `T'` for which `partialLPMS` is nonempty. -/
theorem exists_minFeasibleMakespan {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (t : Fin m → ℕ) :
    ∃ T' : ℕ,
      (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T').Nonempty ∧
      ∀ T : ℕ, T < T' →
        ¬ (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T).Nonempty := by
  classical
  let σ₀ : Schedule n m := fun _ => ⟨0, NeZero.pos m⟩
  obtain ⟨M, hM⟩ := nat_schedule_makespan_eq_cast P t σ₀
  have hP : ∀ j i, 0 ≤ (P j i : ℝ) := fun j i => Nat.cast_nonneg _
  have ht : ∀ i, 0 ≤ (t i : ℝ) := fun i => Nat.cast_nonneg _
  have hex : ∃ T : ℕ,
      (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T).Nonempty :=
    ⟨M, scheduleToLP σ₀, scheduleToLP_mem_partialLPMS hP ht hM.le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun T hT => Nat.find_min hex hT⟩

/-- If an initial schedule `σ₀` has makespan at most `T_init : ℕ`, then the minimal feasible
natural-number makespan `T'` satisfies `T' ≤ T_init`. -/
theorem exists_minFeasibleMakespan_le {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (t : Fin m → ℕ) (σ₀ : Schedule n m) (T_init : ℕ)
    (hσ₀ : makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ₀ ≤ T_init) :
    ∃ T' : ℕ, T' ≤ T_init ∧
      (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T').Nonempty ∧
      ∀ T : ℕ, T < T' →
        ¬ (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T).Nonempty := by
  obtain ⟨T', hne, hmin⟩ := exists_minFeasibleMakespan P t
  have hP : ∀ j i, 0 ≤ (P j i : ℝ) := fun j i => Nat.cast_nonneg _
  have ht : ∀ i, 0 ≤ (t i : ℝ) := fun i => Nat.cast_nonneg _
  have hinit_ne :
      (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T_init).Nonempty :=
    ⟨scheduleToLP σ₀, scheduleToLP_mem_partialLPMS hP ht hσ₀⟩
  have hle : T' ≤ T_init := by
    by_contra! hgt
    exact hmin T_init hgt hinit_ne
  exact ⟨T', hle, hne, hmin⟩

/-- Rounding any vertex `x` of `partialLPMS` at the minimal feasible natural-number threshold `T'`
produces a schedule `σ` with makespan at most `2 * makespan P t σ_opt` for every schedule
`σ_opt`. -/
theorem lstRounding_two_approx_of_vertex {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (t : Fin m → ℕ) (T' : ℕ)
    (hmin : ∀ T : ℕ, T < T' →
      ¬ (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T).Nonempty)
    {x : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ
      (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T')) :
    ∃ σ : Schedule n m, ∀ σ_opt : Schedule n m,
      makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ ≤
        2 * makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ_opt := by
  have hP : ∀ j i, 0 ≤ (P j i : ℝ) := fun j i => Nat.cast_nonneg _
  have ht : ∀ i, 0 ≤ (t i : ℝ) := fun i => Nat.cast_nonneg _
  obtain ⟨σ, _, hσ_le⟩ := exists_lstRounding_of_extremePoint hx hP ht
  refine ⟨σ, fun σ_opt => ?_⟩
  obtain ⟨M, hM⟩ := nat_schedule_makespan_eq_cast P t σ_opt
  have hM_ne :
      (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) M).Nonempty :=
    ⟨scheduleToLP σ_opt, scheduleToLP_mem_partialLPMS hP ht hM.le⟩
  have hT'_le_M : T' ≤ M := by
    by_contra! hgt
    exact hmin M hgt hM_ne
  have hreal_le : (T' : ℝ) ≤ makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ_opt := by
    rw [hM]
    exact Nat.cast_le.mpr hT'_le_M
  linarith

/-- Binary search for the minimal feasible natural-number threshold `T'` followed by vertex
rounding yields a 2-approximate schedule `σ` against every schedule `σ_opt`. -/
theorem binarySearch_two_approx {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (t : Fin m → ℕ) (T' : ℕ)
    (hne : (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T').Nonempty)
    (hmin : ∀ T : ℕ, T < T' →
      ¬ (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T).Nonempty) :
    ∃ σ : Schedule n m, ∀ σ_opt : Schedule n m,
      makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ ≤
        2 * makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ_opt := by
  obtain ⟨x, hx⟩ := exists_extremePoint_of_nonempty hne
  exact lstRounding_two_approx_of_vertex P t T' hmin hx

/-- Binary search for the minimal feasible natural-number threshold `T'` followed by vertex
rounding yields a schedule `σ` with makespan at most `2 * optMakespan`. -/
theorem binarySearch_two_approx_opt {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (t : Fin m → ℕ) (T' : ℕ)
    (hne : (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T').Nonempty)
    (hmin : ∀ T : ℕ, T < T' →
      ¬ (partialLPMS (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) T).Nonempty) :
    ∃ σ : Schedule n m,
      makespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) σ ≤
        2 * optMakespan (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ)) := by
  obtain ⟨σ, hσ⟩ := binarySearch_two_approx P t T' hne hmin
  obtain ⟨σ_opt, hopt⟩ :=
    exists_optSchedule (fun j i => (P j i : ℝ)) (fun i => (t i : ℝ))
  exact ⟨σ, hopt ▸ hσ σ_opt⟩

/-! ### Benchmark Witness -/

/-- Benchmark 3-job, 2-machine processing time matrix for sanity checking `partialLPMS`. -/
def benchmarkP : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 2
  | 0, 1 => 2
  | 1, 0 => 3
  | 1, 1 => 10
  | 2, 0 => 10
  | 2, 1 => 2

/-- Benchmark 2-machine overhead vector `(1, 2)` for sanity checking `partialLPMS`. -/
def benchmarkT : Fin 2 → ℝ
  | 0 => 1
  | 1 => 2

/-- Benchmark fractional LP solution on 3 jobs and 2 machines with job `0` split evenly. -/
noncomputable def benchmarkVertex : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 1 / 2
  | 0, 1 => 1 / 2
  | 1, 0 => 1
  | 1, 1 => 0
  | 2, 0 => 0
  | 2, 1 => 1

/-- Non-degenerate 3-job, 2-machine intended-domain witness with positive machine overheads
(`t = (1, 2)`), threshold `T = 5`, and a genuine fractional LP extreme point having 1 fractional
job and 2 integral jobs. -/
theorem benchmark_witness_nonempty :
    benchmarkVertex ∈ Set.extremePoints ℝ (partialLPMS benchmarkP benchmarkT 5) ∧
    (0 : Fin 3) ∈ fracJobs benchmarkVertex ∧
    (fracGraph benchmarkVertex).Adj (Sum.inl 0) (Sum.inr 0) ∧
    (fracGraph benchmarkVertex).Adj (Sum.inl 0) (Sum.inr 1) := by
  have hmem : benchmarkVertex ∈ partialLPMS benchmarkP benchmarkT 5 := by
    refine ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
    · fin_cases j <;> fin_cases i <;> norm_num [benchmarkVertex]
    · fin_cases j <;> fin_cases i
      · exact absurd hgt (by norm_num [benchmarkP])
      · exact absurd hgt (by norm_num [benchmarkP])
      · exact absurd hgt (by norm_num [benchmarkP])
      · rfl
      · rfl
      · exact absurd hgt (by norm_num [benchmarkP])
    · fin_cases j <;> (simp only [Fin.sum_univ_two, benchmarkVertex]; norm_num)
    · fin_cases i <;>
        (simp only [Fin.sum_univ_three, benchmarkP, benchmarkT, benchmarkVertex]; norm_num)
  have hext : benchmarkVertex ∈ Set.extremePoints ℝ (partialLPMS benchmarkP benchmarkT 5) := by
    refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ _ => ?_⟩
    have h11 : x₁ 1 1 = 0 := hx₁.2.1 1 1 (by norm_num [benchmarkP])
    have h10 : x₁ 1 0 = 1 := by
      have hs := hx₁.2.2.1 1
      rw [Fin.sum_univ_two, h11, add_zero] at hs
      exact hs
    have h20 : x₁ 2 0 = 0 := hx₁.2.1 2 0 (by norm_num [benchmarkP])
    have h21 : x₁ 2 1 = 1 := by
      have hs := hx₁.2.2.1 2
      rw [Fin.sum_univ_two, h20, zero_add] at hs
      exact hs
    have hm0 : x₁ 0 0 ≤ 1 / 2 := by
      have hi := hx₁.2.2.2 0
      simp [Fin.sum_univ_three, benchmarkP, benchmarkT, h10, h20] at hi
      linarith
    have hm1 : x₁ 0 1 ≤ 1 / 2 := by
      have hi := hx₁.2.2.2 1
      simp [Fin.sum_univ_three, benchmarkP, benchmarkT, h11, h21] at hi
      linarith
    have h00 : x₁ 0 0 = 1 / 2 := by
      have hs := hx₁.2.2.1 0
      simp [Fin.sum_univ_two] at hs
      linarith
    have h01 : x₁ 0 1 = 1 / 2 := by
      have hs := hx₁.2.2.1 0
      simp [Fin.sum_univ_two] at hs
      linarith
    ext j i
    fin_cases j <;> fin_cases i <;> simp [benchmarkVertex, h00, h01, h10, h11, h20, h21]
  refine ⟨hext, ?_, ?_, ?_⟩
  · rw [mem_fracJobs]
    exact ⟨0, by norm_num [benchmarkVertex]⟩
  · rw [fracGraph_adj_inl_inr]
    norm_num [benchmarkVertex]
  · rw [fracGraph_adj_inl_inr]
    norm_num [benchmarkVertex]

end Papers.arxiv_2504_15885
