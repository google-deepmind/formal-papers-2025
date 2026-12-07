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

public import Papers.arxiv_2504_15885.UniformSchedulingFPTASState

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Literal Lemma 7 and Lemma 8 Full-Tree Reachability (`Q_m || C_max`)

Formalization in Lean with standard axioms of:
1. `i_eps_literal_counterexample`: an explicit rescaled uniform instance
   `scaledUniformProc ![8, 7, 5, 1] ![3, 2]` with `ε = 1 / 2` where, under BOTH `.bestFirst` and
   `.breadthFirst`, `runSimProfUnstopped` at `ε = 0` (`F^{full}`) produces a box-bounded depth-3
   node `c` with `c.lb = 1 < 65 / 63 = OPT`, whereas `runSimProfUnstopped` at `ε = 1 / 2`
   (`F^{sim-prof}`) terminates with `seen 3 = []` due to bound pruning after similarity merging.
2. `similar_lb_ub_counterexample_mem_full`: full-tree reachability witness for the Lemma 8
   (`similar_lb_ub_counterexample`) instance `p = ![6, 6, 4, 3, 3]`, `s = ![1, 1]`.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

private def simCexP : Fin 4 → ℕ := ![8, 7, 5, 1]
private def simCexS : Fin 2 → ℕ := ![3, 2]

private lemma simCex_root_lb :
    partialRealLB (uniformMatrix (fun j => (simCexP j : ℝ)) (fun i => (simCexS i : ℝ))) 0 =
      21 / 5 := by
  let P₀ := uniformMatrix (fun j => (simCexP j : ℝ)) (fun i => (simCexS i : ℝ))
  have hP0_eval : ∀ j i, P₀ j i = (simCexP j : ℝ) / (simCexS i : ℝ) := fun j i => by
    simp [P₀, uniformMatrix_apply]
  refine le_antisymm ?_ ?_
  · refine partialRealLB_le ⟨![![1, 0], ![0, 1], ![23 / 25, 2 / 25], ![0, 1]],
      mem_partialLPMS.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro j i; fin_cases j <;> fin_cases i <;> norm_num
    · intro j i hgt; fin_cases j <;> fin_cases i <;>
        exact absurd hgt (by simp only [uniformMatrix_apply, simCexP, simCexS]; norm_num)
    · intro j; fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num)
    · intro i; fin_cases i <;>
        (simp only [Fin.sum_univ_four, uniformMatrix_apply, simCexP, simCexS, Pi.zero_apply,
          zero_add]; norm_num)
  · obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P₀ 0
    have hm0 := hx.2.2.2 0; have hm1 := hx.2.2.2 1
    simp only [Fin.sum_univ_four, hP0_eval, simCexP, simCexS, Pi.zero_apply, zero_add] at hm0 hm1
    have h0 : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 0
    have h1 : x 1 0 + x 1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 1
    have h2 : x 2 0 + x 2 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 2
    have h3 : x 3 0 + x 3 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 3
    norm_num at hm0 hm1; linarith

private lemma simCex_scaled_eval (j : Fin 4) (i : Fin 2) :
    scaledUniformProc simCexP simCexS j i =
      (simCexP j : ℝ) / (simCexS i : ℝ) / (21 / 5) := by
  rw [scaledUniformProc_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h => absurd (by rw [simCex_root_lb]; norm_num) h,
    simCex_root_lb, uniformMatrix_apply]

private lemma simCex_optMakespan :
    optMakespan (scaledUniformProc simCexP simCexS) 0 = 65 / 63 := by
  let P' := scaledUniformProc simCexP simCexS
  have hP'_eval : ∀ j i, P' j i = (simCexP j : ℝ) / (simCexS i : ℝ) / (21 / 5) :=
    simCex_scaled_eval
  refine le_antisymm ?_ ?_
  · refine (optMakespan_le P' 0 ![0, 1, 0, 1]).trans (makespan_le_of_forall_le fun i => ?_)
    fin_cases i <;>
      (simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_four, hP'_eval,
        simCexP, simCexS]; norm_num)
  · obtain ⟨σ, hσ⟩ := exists_optSchedule P' 0
    rw [← hσ]
    have hge : ∀ i, machineLoad P' 0 σ i ≤ makespan P' 0 σ := machineLoad_le_makespan P' 0 σ
    have h0 := hge 0; have h1 := hge 1
    simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_four, hP'_eval,
      simCexP, simCexS] at h0 h1
    rcases (show σ 0 = 0 ∨ σ 0 = 1 by have := (σ 0).isLt; omega) with hs0 | hs0 <;>
      rcases (show σ 1 = 0 ∨ σ 1 = 1 by have := (σ 1).isLt; omega) with hs1 | hs1 <;>
      rcases (show σ 2 = 0 ∨ σ 2 = 1 by have := (σ 2).isLt; omega) with hs2 | hs2 <;>
      rcases (show σ 3 = 0 ∨ σ 3 = 1 by have := (σ 3).isLt; omega) with hs3 | hs3 <;>
      (simp only [hs0, hs1, hs2, hs3] at h0 h1; norm_num at h0 h1; linarith)

private lemma simCex_branch_unique {fixed : Finset (Fin 4)} {j0 : Fin 4} (hj0 : j0 ∉ fixed)
    (hstrict : ∀ j ∉ fixed, j ≠ j0 → simCexP j < simCexP j0) :
    longestUnfixedJob? simCexP fixed = some j0 := by
  have hne : longestUnfixedJob? simCexP fixed ≠ none := by
    rw [ne_eq, longestUnfixedJob?_eq_none_iff]
    intro hu; exact hj0 (hu ▸ mem_univ j0)
  obtain ⟨jStar, hjStar⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hjs_nf, hjs_max⟩ := longestUnfixedJob?_eq_some simCexP fixed hjStar
  have heq : jStar = j0 := by
    by_contra hne'
    have hlt := hstrict jStar hjs_nf hne'
    have hle := hjs_max j0 hj0
    omega
  exact heq ▸ hjStar

private lemma simCex_lb_eq_one (l : List (Fin 4 × Fin 2))
    (x : Fin 4 → Fin 2 → ℝ)
    (hx_nn : ∀ j i, 0 ≤ x j i) (hx_row : ∀ j, ∑ i : Fin 2, x j i = 1)
    (hx_m : ∀ i : Fin 2, pathRealOverhead (scaledUniformProc simCexP simCexS) l i +
      ∑ j : Fin 4, subProcMatrix (scaledUniformProc simCexP simCexS) (fixedJobSet l) j i * x j i ≤
        1)
    (hsum_ov : 3 * pathRealOverhead (scaledUniformProc simCexP simCexS) l 0 +
      2 * pathRealOverhead (scaledUniformProc simCexP simCexS) l 1 +
      ∑ j ∈ (fixedJobSet l)ᶜ, (simCexP j : ℝ) / (21 / 5) = 5) :
    (mkSimNode (scaledUniformProc simCexP simCexS) simCexP l).lb = 1 := by
  let P' := scaledUniformProc simCexP simCexS
  have hP'_eval : ∀ j i, P' j i = (simCexP j : ℝ) / (simCexS i : ℝ) / (21 / 5) :=
    simCex_scaled_eval
  have hle1 : ∀ j i, subProcMatrix P' (fixedJobSet l) j i ≤ 1 := fun j i => by
    rw [subProcMatrix_apply]; split_ifs
    · norm_num
    · fin_cases j <;> fin_cases i <;>
        (simp only [hP'_eval, simCexP, simCexS]; norm_num)
  rw [mkSimNode_lb]
  refine le_antisymm (partialRealLB_le ⟨x, mem_partialLPMS.mpr
    ⟨hx_nn, fun j i hgt => absurd hgt (not_lt.mpr (hle1 j i)), hx_row, hx_m⟩⟩) ?_
  obtain ⟨y, hy⟩ := exists_mem_partialLPMS_partialRealLB
    (subProcMatrix P' (fixedJobSet l)) (pathRealOverhead P' l)
  have hm0 := hy.2.2.2 0; have hm1 := hy.2.2.2 1
  have hcomb : 3 * (∑ j : Fin 4, subProcMatrix P' (fixedJobSet l) j 0 * y j 0) +
      2 * (∑ j : Fin 4, subProcMatrix P' (fixedJobSet l) j 1 * y j 1) =
      ∑ j ∈ (fixedJobSet l)ᶜ, (simCexP j : ℝ) / (21 / 5) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_sum_compl (fixedJobSet l),
      sum_eq_zero fun j hj => by simp [subProcMatrix_apply, hj], zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hnf : j ∉ fixedJobSet l := mem_compl.mp hj
    have hrow : y j 0 + y j 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2.2.1 j
    simp only [subProcMatrix_apply, hnf, ↓reduceIte, hP'_eval, simCexS]
    have hs0 : ((![3, 2] : Fin 2 → ℕ) 0 : ℝ) = 3 := by norm_num
    have hs1 : ((![3, 2] : Fin 2 → ℕ) 1 : ℝ) = 2 := by norm_num
    rw [hs0, hs1]; linear_combination ((simCexP j : ℝ) / (21 / 5)) * hrow
  linarith

private lemma simCex_pop_head (strategy : SelectionStrategy) {u : SimNode 4 2}
    {us : List (SimNode 4 2)} (hmin : ∀ w ∈ us, u.lb ≤ w.lb) :
    popSimNode strategy (u :: us) = some (u, us) := by
  have hlm : listMinSimLB (u :: us) = u.lb := by
    obtain ⟨v, _, _, hperm, hv⟩ := popSimNode_spec .bestFirst (q := u :: us) (List.cons_ne_nil _ _)
    refine le_antisymm (listMinSimLB_le List.mem_cons_self) ?_
    have hvmem : v ∈ u :: us := hperm.symm.subset List.mem_cons_self
    rcases List.mem_cons.mp hvmem with rfl | hvu
    · exact (hv rfl).le
    · exact (hv rfl) ▸ hmin v hvu
  cases strategy with
  | breadthFirst => exact popSimNode_breadthFirst_cons u us
  | bestFirst => exact popSimNode_bestFirst_cons_of_eq hlm.symm

private lemma simCex_node_lbs :
    let P' := scaledUniformProc simCexP simCexS
    (mkSimNode P' simCexP [(0, 0)]).lb = 1 ∧
    (mkSimNode P' simCexP [(0, 1)]).lb = 1 ∧
    (mkSimNode P' simCexP [(1, 1), (0, 0)]).lb = 1 ∧
    (mkSimNode P' simCexP [(1, 0), (0, 1)]).lb = 1 ∧
    (mkSimNode P' simCexP [(2, 0), (1, 0), (0, 1)]).lb = 1 := by
  intro P'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine simCex_lb_eq_one [(0, 0)] ![![1, 0], ![0, 1], ![23 / 25, 2 / 25], ![0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
      (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
      (fun i => by
        fin_cases i <;> (
          simp [Fin.sum_univ_four, subProcMatrix_apply, pathRealOverhead_cons,
            pathRealOverhead_nil, fixedJobSet_cons, fixedJobSet_nil, simCex_scaled_eval]
          simp only [simCexP, simCexS]; norm_num)) ?_
    rw [show (fixedJobSet ([(0, 0)] : List (Fin 4 × Fin 2)))ᶜ = {1, 2, 3} by decide]
    simp only [pathRealOverhead_cons, pathRealOverhead_nil, Pi.zero_apply, sum_insert,
      sum_singleton, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, simCex_scaled_eval]
    simp only [simCexP, simCexS]; norm_num
  · refine simCex_lb_eq_one [(0, 1)] ![![1, 0], ![1, 0], ![1, 0], ![3 / 5, 2 / 5]]
      (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
      (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
      (fun i => by
        fin_cases i <;> (
          simp [Fin.sum_univ_four, subProcMatrix_apply, pathRealOverhead_cons,
            pathRealOverhead_nil, fixedJobSet_cons, fixedJobSet_nil, simCex_scaled_eval]
          simp only [simCexP, simCexS]; norm_num)) ?_
    rw [show (fixedJobSet ([(0, 1)] : List (Fin 4 × Fin 2)))ᶜ = {1, 2, 3} by decide]
    simp only [pathRealOverhead_cons, pathRealOverhead_nil, Pi.zero_apply, sum_insert,
      sum_singleton, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, simCex_scaled_eval]
    simp only [simCexP, simCexS]; norm_num
  · refine simCex_lb_eq_one [(1, 1), (0, 0)] ![![1, 0], ![0, 1], ![23 / 25, 2 / 25], ![0, 1]]
      (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
      (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
      (fun i => by
        fin_cases i <;> (
          simp [Fin.sum_univ_four, subProcMatrix_apply, pathRealOverhead_cons,
            pathRealOverhead_nil, fixedJobSet_cons, fixedJobSet_nil, simCex_scaled_eval]
          simp only [simCexP, simCexS]; norm_num)) ?_
    rw [show (fixedJobSet ([(1, 1), (0, 0)] : List (Fin 4 × Fin 2)))ᶜ = {2, 3} by decide]
    simp only [pathRealOverhead_cons, pathRealOverhead_nil, Pi.zero_apply, sum_insert,
      sum_singleton, mem_singleton, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      simCex_scaled_eval]
    simp only [simCexP, simCexS]; norm_num
  · refine simCex_lb_eq_one [(1, 0), (0, 1)] ![![1, 0], ![1, 0], ![1, 0], ![3 / 5, 2 / 5]]
      (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
      (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
      (fun i => by
        fin_cases i <;> (
          simp [Fin.sum_univ_four, subProcMatrix_apply, pathRealOverhead_cons,
            pathRealOverhead_nil, fixedJobSet_cons, fixedJobSet_nil, simCex_scaled_eval]
          simp only [simCexP, simCexS]; norm_num)) ?_
    rw [show (fixedJobSet ([(1, 0), (0, 1)] : List (Fin 4 × Fin 2)))ᶜ = {2, 3} by decide]
    simp only [pathRealOverhead_cons, pathRealOverhead_nil, Pi.zero_apply, sum_insert,
      sum_singleton, mem_singleton, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      simCex_scaled_eval]
    simp only [simCexP, simCexS]; norm_num
  · refine simCex_lb_eq_one [(2, 0), (1, 0), (0, 1)] ![![1, 0], ![1, 0], ![1, 0], ![3 / 5, 2 / 5]]
      (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
      (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
      (fun i => by
        fin_cases i <;> (
          simp [Fin.sum_univ_four, subProcMatrix_apply, pathRealOverhead_cons,
            pathRealOverhead_nil, fixedJobSet_cons, fixedJobSet_nil, simCex_scaled_eval]
          simp only [simCexP, simCexS]; norm_num)) ?_
    rw [show (fixedJobSet ([(2, 0), (1, 0), (0, 1)] : List (Fin 4 × Fin 2)))ᶜ = {3} by decide]
    simp only [pathRealOverhead_cons, pathRealOverhead_nil, Pi.zero_apply, sum_singleton,
      simCex_scaled_eval]
    simp only [simCexP, simCexS]; norm_num

private lemma simCex_forced_nodes :
    let P' := scaledUniformProc simCexP simCexS
    ((mkSimNode P' simCexP [(1, 0), (0, 0)]).lb = 25 / 21 ∧
      (mkSimNode P' simCexP [(1, 0), (0, 0)]).ub = 25 / 21) ∧
    ((mkSimNode P' simCexP [(1, 1), (0, 1)]).lb = 25 / 14 ∧
      (mkSimNode P' simCexP [(1, 1), (0, 1)]).ub = 25 / 14) ∧
    ((mkSimNode P' simCexP [(2, 0), (1, 1), (0, 0)]).lb = 65 / 63 ∧
      (mkSimNode P' simCexP [(2, 0), (1, 1), (0, 0)]).ub = 65 / 63) ∧
    ((mkSimNode P' simCexP [(2, 1), (1, 1), (0, 0)]).lb = 10 / 7 ∧
      (mkSimNode P' simCexP [(2, 1), (1, 1), (0, 0)]).ub = 10 / 7) := by
  intro P'
  have hP'_nn : ∀ j i, 0 ≤ P' j i := scaledUniformProc_nonneg simCexP simCexS
  have hP'_eval : ∀ j i, P' j i = (simCexP j : ℝ) / (simCexS i : ℝ) / (21 / 5) :=
    simCex_scaled_eval
  have hP'_pos : ∀ j i, 0 < P' j i := fun j i => by
    fin_cases j <;> fin_cases i <;>
      (simp only [hP'_eval, simCexP, simCexS]; norm_num)
  have hP'_le1 : ∀ j i, P' j i ≤ 1 := fun j i => by
    fin_cases j <;> fin_cases i <;>
      (simp only [hP'_eval, simCexP, simCexS]; norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mkSimNode_lb_ub_eq_of_forced hP'_nn simCexP [(1, 0), (0, 0)] (by decide) (i₀ := 0)
      (i₁ := 1) (by decide)
      (by simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => hP'_pos j 0)
      (by rw [show (fixedJobSet ([(1, 0), (0, 0)] : List (Fin 4 × Fin 2)))ᶜ = {2, 3} by decide]
          simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => (hP'_le1 j 1).trans (by norm_num))
  · exact mkSimNode_lb_ub_eq_of_forced hP'_nn simCexP [(1, 1), (0, 1)] (by decide) (i₀ := 1)
      (i₁ := 0) (by decide)
      (by simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => hP'_pos j 1)
      (by rw [show (fixedJobSet ([(1, 1), (0, 1)] : List (Fin 4 × Fin 2)))ᶜ = {2, 3} by decide]
          simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => (hP'_le1 j 0).trans (by norm_num))
  · exact mkSimNode_lb_ub_eq_of_forced hP'_nn simCexP [(2, 0), (1, 1), (0, 0)] (by decide)
      (i₀ := 0) (i₁ := 1) (by decide)
      (by simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => hP'_pos j 0)
      (by rw [show (fixedJobSet ([(2, 0), (1, 1), (0, 0)] : List (Fin 4 × Fin 2)))ᶜ = {3} by decide]
          simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => (hP'_le1 j 1).trans (by norm_num))
  · exact mkSimNode_lb_ub_eq_of_forced hP'_nn simCexP [(2, 1), (1, 1), (0, 0)] (by decide)
      (i₀ := 1) (i₁ := 0) (by decide)
      (by simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => hP'_pos j 1)
      (by rw [show (fixedJobSet ([(2, 1), (1, 1), (0, 0)] : List (Fin 4 × Fin 2)))ᶜ = {3} by decide]
          simp [pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, simCexP, simCexS]; norm_num)
      (fun j _ => (hP'_le1 j 0).trans (by norm_num))

/-- Airtight counterexample to the unguarded literal statement of Lemma 7: on
the rescaled uniform instance `scaledUniformProc ![8, 7, 5, 1] ![3, 2]` with `ε = 1 / 2`, for
BOTH `.bestFirst` and `.breadthFirst` selection strategies, `runSimProfUnstopped` with `ε = 0`
(representing `F^{full}`) produces a box-bounded depth-3 node `c` with `lb = 1 < 65 / 63 = OPT`
and `overhead ≤ 2`, whereas `runSimProfUnstopped` with `ε = 1 / 2` (representing `F^{sim-prof}`)
has `(seen 3) = []`, leaving `c` with no `3ε`-similar shadow. -/
theorem i_eps_literal_counterexample (strategy : SelectionStrategy) :
    let p : Fin 4 → ℕ := ![8, 7, 5, 1]
    let s : Fin 2 → ℕ := ![3, 2]
    let P' := scaledUniformProc p s
    let ε : ℝ := 1 / 2
    let full := runSimProfUnstopped strategy P' p 0 (initSimBBState P' p)
    let pruned := runSimProfUnstopped strategy P' p ε (initSimBBState P' p)
    let c : SimNode 4 2 := mkSimNode P' p [(2, 0), (1, 0), (0, 1)]
    0 < partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0 ∧
    optMakespan P' 0 = 65 / 63 ∧
    c.fixedList.length = 3 ∧ c.lb < optMakespan P' 0 ∧ (∀ i, c.overhead i ≤ 2) ∧
    c ∈ full.seen 3 ∧ pruned.seen 3 = [] ∧
    ∀ w ∈ pruned.seen 3, ¬ SimProfile 4 ((3 : ℕ) * ε) w.overhead c.overhead := by
  intro p s P' ε full pruned c
  have hP'_nn : ∀ j i, 0 ≤ P' j i := scaledUniformProc_nonneg p s
  have hopt : optMakespan P' 0 = 65 / 63 := simCex_optMakespan
  have hpos_root :
      0 < partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0 := by
    change 0 < partialRealLB (uniformMatrix (fun j => (simCexP j : ℝ))
      (fun i => (simCexS i : ℝ))) 0
    rw [simCex_root_lb]; norm_num
  let root := mkSimNode P' p []
  let v0 := mkSimNode P' p [(0, 0)]
  let v1 := mkSimNode P' p [(0, 1)]
  let w00 := mkSimNode P' p [(1, 0), (0, 0)]
  let w01 := mkSimNode P' p [(1, 1), (0, 0)]
  let w10 := mkSimNode P' p [(1, 0), (0, 1)]
  let w11 := mkSimNode P' p [(1, 1), (0, 1)]
  let c010 := mkSimNode P' p [(2, 0), (1, 1), (0, 0)]
  let c011 := mkSimNode P' p [(2, 1), (1, 1), (0, 0)]
  let c101 := mkSimNode P' p [(2, 1), (1, 0), (0, 1)]
  have hbr_root : root.branchJob? = some 0 := by
    rw [mkSimNode_branchJob?]
    exact simCex_branch_unique (by decide) fun j _ hne => by fin_cases j <;> simp_all [simCexP]
  have hbr_v0 : v0.branchJob? = some 1 := by
    rw [mkSimNode_branchJob?]
    exact simCex_branch_unique (by decide) fun j hj hne => by
      fin_cases j <;> simp_all [simCexP]
  have hbr_v1 : v1.branchJob? = some 1 := by
    rw [mkSimNode_branchJob?]
    exact simCex_branch_unique (by decide) fun j hj hne => by
      fin_cases j <;> simp_all [simCexP]
  have hbr_w01 : w01.branchJob? = some 2 := by
    rw [mkSimNode_branchJob?]
    exact simCex_branch_unique (by decide) fun j hj hne => by
      fin_cases j <;> simp_all [simCexP]
  have hbr_w10 : w10.branchJob? = some 2 := by
    rw [mkSimNode_branchJob?]
    exact simCex_branch_unique (by decide) fun j hj hne => by
      fin_cases j <;> simp_all [simCexP]
  have hv0_lb : v0.lb = 1 := simCex_node_lbs.1
  have hv1_lb : v1.lb = 1 := simCex_node_lbs.2.1
  have hw01_lb : w01.lb = 1 := simCex_node_lbs.2.2.1
  have hw10_lb : w10.lb = 1 := simCex_node_lbs.2.2.2.1
  have hc_lb : c.lb = 1 := simCex_node_lbs.2.2.2.2
  have hw00_lu : w00.lb = 25 / 21 ∧ w00.ub = 25 / 21 := simCex_forced_nodes.1
  have hw11_lu : w11.lb = 25 / 14 ∧ w11.ub = 25 / 14 := simCex_forced_nodes.2.1
  have hc010_lu : c010.lb = 65 / 63 ∧ c010.ub = 65 / 63 := simCex_forced_nodes.2.2.1
  have hc011_lu : c011.lb = 10 / 7 ∧ c011.ub = 10 / 7 := simCex_forced_nodes.2.2.2
  have hP'_eval : ∀ j i, P' j i = (p j : ℝ) / (s i : ℝ) / (21 / 5) := simCex_scaled_eval
  have hv0_ov : ∀ i, v0.overhead i ≤ 2 := fun i => by
    fin_cases i <;> (simp only [v0, mkSimNode_overhead, pathRealOverhead_cons, pathRealOverhead_nil,
      hP'_eval, p, s, Pi.zero_apply]; norm_num)
  have hv1_ov : ∀ i, v1.overhead i ≤ 2 := fun i => by
    fin_cases i <;> (simp only [v1, mkSimNode_overhead, pathRealOverhead_cons, pathRealOverhead_nil,
      hP'_eval, p, s, Pi.zero_apply]; norm_num)
  have hw01_ov : ∀ i, w01.overhead i ≤ 2 := fun i => by
    fin_cases i <;> (simp only [w01, mkSimNode_overhead, pathRealOverhead_cons,
      pathRealOverhead_nil, hP'_eval, p, s, Pi.zero_apply]; norm_num)
  have hw10_ov : ∀ i, w10.overhead i ≤ 2 := fun i => by
    fin_cases i <;> (simp only [w10, mkSimNode_overhead, pathRealOverhead_cons,
      pathRealOverhead_nil, hP'_eval, p, s, Pi.zero_apply]; norm_num)
  have hc_ov : ∀ i, c.overhead i ≤ 2 := fun i => by
    fin_cases i <;> (simp only [c, mkSimNode_overhead, pathRealOverhead_cons, pathRealOverhead_nil,
      hP'_eval, p, s, Pi.zero_apply]; norm_num)
  have hnsim_v0_v1_half : ¬ SimProfile 4 ε v0.overhead v1.overhead := fun h => by
    have h0 := (simProfile_iff 4 ε v0.overhead v1.overhead).mp h 0
    simp only [v0, v1, mkSimNode_overhead, pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval,
      p, s, Pi.zero_apply, ε] at h0
    norm_num at h0
  have hnsim_v0_v1_zero : ¬ SimProfile 4 0 v0.overhead v1.overhead := fun h => by
    have h0 := (simProfile_iff 4 0 v0.overhead v1.overhead).mp h 0
    simp only [v0, v1, mkSimNode_overhead, pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval,
      p, s, Pi.zero_apply] at h0
    norm_num at h0
  have hsim_w01_w10_half : SimProfile 4 ε w01.overhead w10.overhead :=
    (simProfile_iff 4 ε w01.overhead w10.overhead).mpr fun i => by
      fin_cases i <;> (simp only [w01, w10, mkSimNode_overhead, pathRealOverhead_cons,
        pathRealOverhead_nil, hP'_eval, p, s, Pi.zero_apply, ε]; norm_num)
  have hnsim_w01_w10_zero : ¬ SimProfile 4 0 w01.overhead w10.overhead := fun h => by
    have h0 := (simProfile_iff 4 0 w01.overhead w10.overhead).mp h 0
    simp only [w01, w10, mkSimNode_overhead, pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval,
      p, s, Pi.zero_apply] at h0
    norm_num at h0
  have hbox_of_le2 : ∀ {ε' : ℝ} (_ : 0 ≤ ε') {f : Fin 2 → ℝ}, (∀ i, f i ≤ 2) →
      ∀ i, f i ≤ 2 * (1 + ε') ^ 2 := fun {ε'} hε' {_} hf i => (hf i).trans (by nlinarith)
  have hlub_ge_opt : ∀ {ε' : ℝ} (_ : 0 ≤ ε') (s' : SimBBState 4 2),
      SimBBInv P' p ε' s' → 65 / 63 ≤ s'.lub := fun _ s' hinv' =>
    hopt ▸ hinv'.lub_eq_makespan.symm ▸ optMakespan_le P' 0 s'.bestSched
  have hexp_root : expandSimChildren P' p root = [v0, v1] := by
    rw [expandSimChildren_def, hbr_root]; simp [List.finRange, root, v0, v1]
  have hexp_v0 : expandSimChildren P' p v0 = [w00, w01] := by
    rw [expandSimChildren_def, hbr_v0]; simp [List.finRange, v0, w00, w01]
  have hexp_v1 : expandSimChildren P' p v1 = [w10, w11] := by
    rw [expandSimChildren_def, hbr_v1]; simp [List.finRange, v1, w10, w11]
  have hexp_w01 : expandSimChildren P' p w01 = [c010, c011] := by
    rw [expandSimChildren_def, hbr_w01]; simp [List.finRange, w01, c010, c011]
  have hexp_w10 : expandSimChildren P' p w10 = [c, c101] := by
    rw [expandSimChildren_def, hbr_w10]; simp [List.finRange, w10, c, c101]
  have hpruned_seen3 : pruned.seen 3 = [] := by
    let s0 := initSimBBState P' p
    have hi0 : SimBBInv P' p ε s0 := initSimBBState_inv P' p ε
    let s1 := simProfStep strategy P' p ε s0
    have hi1 : SimBBInv P' p ε s1 := simProfStep_preserves_inv strategy hP'_nn p (by norm_num [ε])
      hi0 (by simp [s0])
    have hlub1 : 65 / 63 ≤ s1.lub := hlub_ge_opt (by norm_num [ε]) s1 hi1
    have hstep0 : s1.queue = [v0, v1] ∧ s1.seen 2 = [] ∧ s1.seen 3 = [] := by
      have hpop : popSimNode strategy s0.queue = some (root, []) := by
        rw [show s0.queue = [root] by simp [s0, root]]
        exact simCex_pop_head strategy fun _ h => by simp at h
      have hs1_eq : s1 = {
          queue := [] ++ (filterSimChildren ε (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1
            [v0, v1] (s0.seen (root.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s0.lub s0.bestSched [v0, v1]).2,
          lub := (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1,
          llb := listMinSimLB ([] ++ (filterSimChildren ε
            (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1 [v0, v1]
            (s0.seen (root.fixedList.length + 1))).1),
          processedNodes := s0.processedNodes + 1,
          expanded := root :: s0.expanded,
          seen := fun k => if k = root.fixedList.length + 1 then
            (filterSimChildren ε (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1 [v0, v1]
              (s0.seen (root.fixedList.length + 1))).2 else s0.seen k } := by
        dsimp only [s1]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_root]
      have hlub1_eq : (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1 = s1.lub := by
        rw [hs1_eq]
      have hs0_seen1 : s0.seen (root.fixedList.length + 1) = [] := by simp [s0, root]
      have hf : filterSimChildren ε s1.lub [v0, v1] [] = ([v0, v1], [v1, v0]) := by
        rw [filterSimChildren_cons, ite_eq_left ⟨by linarith [hv0_lb, hlub1],
          hbox_of_le2 (by norm_num [ε]) hv0_ov, fun _ h => by simp at h⟩]
        dsimp only
        rw [filterSimChildren_cons, ite_eq_left ⟨by linarith [hv1_lb, hlub1],
          hbox_of_le2 (by norm_num [ε]) hv1_ov, fun w hw => by
            rcases List.mem_singleton.mp hw with rfl; exact hnsim_v0_v1_half⟩,
          filterSimChildren_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs1_eq]; simp [hlub1_eq, hs0_seen1, hf]
      · rw [hs1_eq]; simp [s0, root]
      · rw [hs1_eq]; simp [s0, root]
    let s2 := simProfStep strategy P' p ε s1
    have hi2 : SimBBInv P' p ε s2 := simProfStep_preserves_inv strategy hP'_nn p (by norm_num [ε])
      hi1 (by rw [hstep0.1]; exact List.cons_ne_nil _ _)
    have hlub2 : 65 / 63 ≤ s2.lub := hlub_ge_opt (by norm_num [ε]) s2 hi2
    have hstep1 : s2.queue = [v1, w01] ∧ s2.seen 2 = [w01] ∧ s2.seen 3 = [] := by
      have hpop : popSimNode strategy s1.queue = some (v0, [v1]) := by
        rw [hstep0.1]; exact simCex_pop_head strategy fun w hw => by
          rcases List.mem_singleton.mp hw with rfl; linarith [hv0_lb, hv1_lb]
      have hs2_eq : s2 = {
          queue := [v1] ++ (filterSimChildren ε (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1
            [w00, w01] (s1.seen (v0.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s1.lub s1.bestSched [w00, w01]).2,
          lub := (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1,
          llb := listMinSimLB ([v1] ++ (filterSimChildren ε
            (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1 [w00, w01]
            (s1.seen (v0.fixedList.length + 1))).1),
          processedNodes := s1.processedNodes + 1,
          expanded := v0 :: s1.expanded,
          seen := fun k => if k = v0.fixedList.length + 1 then
            (filterSimChildren ε (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1 [w00, w01]
              (s1.seen (v0.fixedList.length + 1))).2 else s1.seen k } := by
        dsimp only [s2]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_v0]
      have hlub2_eq : (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1 = s2.lub := by
        rw [hs2_eq]
      have hlub2_w00 : s2.lub ≤ w00.ub :=
        hlub2_eq ▸ updateBestSimUB_le_of_mem _ _ List.mem_cons_self
      have hs1_seen2 : s1.seen (v0.fixedList.length + 1) = [] := by
        simpa [v0] using hstep0.2.1
      have hf : filterSimChildren ε s2.lub [w00, w01] [] = ([w01], [w01]) := by
        rw [filterSimChildren_cons, ite_eq_right fun h => by linarith [h.1, hw00_lu.1, hw00_lu.2],
          filterSimChildren_cons, ite_eq_left ⟨by linarith [hw01_lb, hlub2],
            hbox_of_le2 (by norm_num [ε]) hw01_ov, fun _ h => by simp at h⟩,
          filterSimChildren_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2_eq]; simp [hlub2_eq, hs1_seen2, hf]
      · rw [hs2_eq]; dsimp only; rw [hlub2_eq, hs1_seen2, hf]; simp [v0]
      · rw [hs2_eq]; simp [v0, hstep0.2.2]
    let s3 := simProfStep strategy P' p ε s2
    have hi3 : SimBBInv P' p ε s3 := simProfStep_preserves_inv strategy hP'_nn p (by norm_num [ε])
      hi2 (by rw [hstep1.1]; exact List.cons_ne_nil _ _)
    have hstep2 : s3.queue = [w01] ∧ s3.seen 3 = [] := by
      have hpop : popSimNode strategy s2.queue = some (v1, [w01]) := by
        rw [hstep1.1]; exact simCex_pop_head strategy fun w hw => by
          rcases List.mem_singleton.mp hw with rfl; linarith [hv1_lb, hw01_lb]
      have hs3_eq : s3 = {
          queue := [w01] ++ (filterSimChildren ε (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1
            [w10, w11] (s2.seen (v1.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s2.lub s2.bestSched [w10, w11]).2,
          lub := (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1,
          llb := listMinSimLB ([w01] ++ (filterSimChildren ε
            (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1 [w10, w11]
            (s2.seen (v1.fixedList.length + 1))).1),
          processedNodes := s2.processedNodes + 1,
          expanded := v1 :: s2.expanded,
          seen := fun k => if k = v1.fixedList.length + 1 then
            (filterSimChildren ε (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1 [w10, w11]
              (s2.seen (v1.fixedList.length + 1))).2 else s2.seen k } := by
        dsimp only [s3]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_v1]
      have hlub3_eq : (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1 = s3.lub := by
        rw [hs3_eq]
      have hlub3_w11 : s3.lub ≤ w11.ub :=
        hlub3_eq ▸ updateBestSimUB_le_of_mem _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hs2_seen2 : s2.seen (v1.fixedList.length + 1) = [w01] := by
        simpa [v1] using hstep1.2.1
      have hf : filterSimChildren ε s3.lub [w10, w11] [w01] = ([], [w01]) := by
        rw [filterSimChildren_cons,
          ite_eq_right fun h => h.2.2 w01 List.mem_cons_self hsim_w01_w10_half,
          filterSimChildren_cons,
          ite_eq_right fun h => by linarith [h.1, hw11_lu.1, hw11_lu.2],
          filterSimChildren_nil]
      refine ⟨?_, ?_⟩
      · rw [hs3_eq]; simp [hlub3_eq, hs2_seen2, hf]
      · rw [hs3_eq]; simp [v1, hstep1.2.2]
    let s4 := simProfStep strategy P' p ε s3
    have hstep3 : s4.queue = [] ∧ s4.seen 3 = [] := by
      have hpop : popSimNode strategy s3.queue = some (w01, []) := by
        rw [hstep2.1]; exact simCex_pop_head strategy fun _ h => by simp at h
      have hs4_eq : s4 = {
          queue := [] ++ (filterSimChildren ε (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1
            [c010, c011] (s3.seen (w01.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s3.lub s3.bestSched [c010, c011]).2,
          lub := (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1,
          llb := listMinSimLB ([] ++ (filterSimChildren ε
            (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 [c010, c011]
            (s3.seen (w01.fixedList.length + 1))).1),
          processedNodes := s3.processedNodes + 1,
          expanded := w01 :: s3.expanded,
          seen := fun k => if k = w01.fixedList.length + 1 then
            (filterSimChildren ε (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 [c010, c011]
              (s3.seen (w01.fixedList.length + 1))).2 else s3.seen k } := by
        dsimp only [s4]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_w01]
      have hlub4_eq : (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 = s4.lub := by
        rw [hs4_eq]
      have hlub4_0 : s4.lub ≤ c010.ub :=
        hlub4_eq ▸ updateBestSimUB_le_of_mem _ _ List.mem_cons_self
      have hlub4_1 : s4.lub ≤ c011.ub :=
        hlub4_eq ▸ updateBestSimUB_le_of_mem _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hs3_seen3 : s3.seen (w01.fixedList.length + 1) = [] := by
        simpa [w01] using hstep2.2
      have hf : filterSimChildren ε s4.lub [c010, c011] [] = ([], []) := by
        rw [filterSimChildren_cons,
          ite_eq_right fun h => by linarith [h.1, hc010_lu.1, hc010_lu.2],
          filterSimChildren_cons,
          ite_eq_right fun h => by linarith [h.1, hc011_lu.1, hc011_lu.2],
          filterSimChildren_nil]
      refine ⟨?_, ?_⟩
      · rw [hs4_eq]; simp [hlub4_eq, hs3_seen3, hf]
      · rw [hs4_eq]; dsimp only; rw [hlub4_eq, hs3_seen3, hf]; simp [w01]
    have hrun_eq : pruned = s4 := by
      dsimp only [pruned]
      rw [runSimProfUnstopped_step strategy P' p ε hi0.queue_tree (by simp [s0]),
        runSimProfUnstopped_step strategy P' p ε hi1.queue_tree (by rw [hstep0.1]; simp),
        runSimProfUnstopped_step strategy P' p ε hi2.queue_tree (by rw [hstep1.1]; simp),
        runSimProfUnstopped_step strategy P' p ε hi3.queue_tree (by rw [hstep2.1]; simp),
        runSimProfUnstopped_stop strategy P' p ε hstep3.1]
    rw [hrun_eq]; exact hstep3.2
  have hfull_mem : c ∈ full.seen 3 := by
    let s0 := initSimBBState P' p
    have hi0 : SimBBInv P' p 0 s0 := initSimBBState_inv P' p 0
    let s1 := simProfStep strategy P' p 0 s0
    have hi1 : SimBBInv P' p 0 s1 := simProfStep_preserves_inv strategy hP'_nn p le_rfl
      hi0 (by simp [s0])
    have hlub1 : 65 / 63 ≤ s1.lub := hlub_ge_opt le_rfl s1 hi1
    have hstep0 : s1.queue = [v0, v1] ∧ s1.seen 2 = [] ∧ s1.seen 3 = [] := by
      have hpop : popSimNode strategy s0.queue = some (root, []) := by
        rw [show s0.queue = [root] by simp [s0, root]]
        exact simCex_pop_head strategy fun _ h => by simp at h
      have hs1_eq : s1 = {
          queue := [] ++ (filterSimChildren 0 (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1
            [v0, v1] (s0.seen (root.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s0.lub s0.bestSched [v0, v1]).2,
          lub := (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1,
          llb := listMinSimLB ([] ++ (filterSimChildren 0
            (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1 [v0, v1]
            (s0.seen (root.fixedList.length + 1))).1),
          processedNodes := s0.processedNodes + 1,
          expanded := root :: s0.expanded,
          seen := fun k => if k = root.fixedList.length + 1 then
            (filterSimChildren 0 (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1 [v0, v1]
              (s0.seen (root.fixedList.length + 1))).2 else s0.seen k } := by
        dsimp only [s1]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_root]
      have hlub1_eq : (updateBestSimUB s0.lub s0.bestSched [v0, v1]).1 = s1.lub := by
        rw [hs1_eq]
      have hs0_seen1 : s0.seen (root.fixedList.length + 1) = [] := by simp [s0, root]
      have hf : filterSimChildren 0 s1.lub [v0, v1] [] = ([v0, v1], [v1, v0]) := by
        rw [filterSimChildren_cons, ite_eq_left ⟨by linarith [hv0_lb, hlub1],
          hbox_of_le2 le_rfl hv0_ov, fun _ h => by simp at h⟩]
        dsimp only
        rw [filterSimChildren_cons, ite_eq_left ⟨by linarith [hv1_lb, hlub1],
          hbox_of_le2 le_rfl hv1_ov, fun w hw => by
            rcases List.mem_singleton.mp hw with rfl; exact hnsim_v0_v1_zero⟩,
          filterSimChildren_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs1_eq]; simp [hlub1_eq, hs0_seen1, hf]
      · rw [hs1_eq]; simp [s0, root]
      · rw [hs1_eq]; simp [s0, root]
    let s2 := simProfStep strategy P' p 0 s1
    have hi2 : SimBBInv P' p 0 s2 := simProfStep_preserves_inv strategy hP'_nn p le_rfl
      hi1 (by rw [hstep0.1]; exact List.cons_ne_nil _ _)
    have hlub2 : 65 / 63 ≤ s2.lub := hlub_ge_opt le_rfl s2 hi2
    have hstep1 : s2.queue = [v1, w01] ∧ s2.seen 2 = [w01] ∧ s2.seen 3 = [] := by
      have hpop : popSimNode strategy s1.queue = some (v0, [v1]) := by
        rw [hstep0.1]; exact simCex_pop_head strategy fun w hw => by
          rcases List.mem_singleton.mp hw with rfl; linarith [hv0_lb, hv1_lb]
      have hs2_eq : s2 = {
          queue := [v1] ++ (filterSimChildren 0 (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1
            [w00, w01] (s1.seen (v0.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s1.lub s1.bestSched [w00, w01]).2,
          lub := (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1,
          llb := listMinSimLB ([v1] ++ (filterSimChildren 0
            (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1 [w00, w01]
            (s1.seen (v0.fixedList.length + 1))).1),
          processedNodes := s1.processedNodes + 1,
          expanded := v0 :: s1.expanded,
          seen := fun k => if k = v0.fixedList.length + 1 then
            (filterSimChildren 0 (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1 [w00, w01]
              (s1.seen (v0.fixedList.length + 1))).2 else s1.seen k } := by
        dsimp only [s2]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_v0]
      have hlub2_eq : (updateBestSimUB s1.lub s1.bestSched [w00, w01]).1 = s2.lub := by
        rw [hs2_eq]
      have hlub2_w00 : s2.lub ≤ w00.ub :=
        hlub2_eq ▸ updateBestSimUB_le_of_mem _ _ List.mem_cons_self
      have hs1_seen2 : s1.seen (v0.fixedList.length + 1) = [] := by
        simpa [v0] using hstep0.2.1
      have hf : filterSimChildren 0 s2.lub [w00, w01] [] = ([w01], [w01]) := by
        rw [filterSimChildren_cons, ite_eq_right fun h => by linarith [h.1, hw00_lu.1, hw00_lu.2],
          filterSimChildren_cons, ite_eq_left ⟨by linarith [hw01_lb, hlub2],
            hbox_of_le2 le_rfl hw01_ov, fun _ h => by simp at h⟩,
          filterSimChildren_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2_eq]; simp [hlub2_eq, hs1_seen2, hf]
      · rw [hs2_eq]; dsimp only; rw [hlub2_eq, hs1_seen2, hf]; simp [v0]
      · rw [hs2_eq]; simp [v0, hstep0.2.2]
    let s3 := simProfStep strategy P' p 0 s2
    have hi3 : SimBBInv P' p 0 s3 := simProfStep_preserves_inv strategy hP'_nn p le_rfl
      hi2 (by rw [hstep1.1]; exact List.cons_ne_nil _ _)
    have hlub3 : 65 / 63 ≤ s3.lub := hlub_ge_opt le_rfl s3 hi3
    have hstep2 : s3.queue = [w01, w10] ∧ s3.seen 3 = [] := by
      have hpop : popSimNode strategy s2.queue = some (v1, [w01]) := by
        rw [hstep1.1]; exact simCex_pop_head strategy fun w hw => by
          rcases List.mem_singleton.mp hw with rfl; linarith [hv1_lb, hw01_lb]
      have hs3_eq : s3 = {
          queue := [w01] ++ (filterSimChildren 0 (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1
            [w10, w11] (s2.seen (v1.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s2.lub s2.bestSched [w10, w11]).2,
          lub := (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1,
          llb := listMinSimLB ([w01] ++ (filterSimChildren 0
            (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1 [w10, w11]
            (s2.seen (v1.fixedList.length + 1))).1),
          processedNodes := s2.processedNodes + 1,
          expanded := v1 :: s2.expanded,
          seen := fun k => if k = v1.fixedList.length + 1 then
            (filterSimChildren 0 (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1 [w10, w11]
              (s2.seen (v1.fixedList.length + 1))).2 else s2.seen k } := by
        dsimp only [s3]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_v1]
      have hlub3_eq : (updateBestSimUB s2.lub s2.bestSched [w10, w11]).1 = s3.lub := by
        rw [hs3_eq]
      have hlub3_w11 : s3.lub ≤ w11.ub :=
        hlub3_eq ▸ updateBestSimUB_le_of_mem _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hs2_seen2 : s2.seen (v1.fixedList.length + 1) = [w01] := by
        simpa [v1] using hstep1.2.1
      have hf : filterSimChildren 0 s3.lub [w10, w11] [w01] = ([w10], [w10, w01]) := by
        rw [filterSimChildren_cons, ite_eq_left ⟨by linarith [hw10_lb, hlub3],
          hbox_of_le2 le_rfl hw10_ov, fun w hw => by
            rcases List.mem_singleton.mp hw with rfl; exact hnsim_w01_w10_zero⟩]
        dsimp only
        rw [filterSimChildren_cons,
          ite_eq_right fun h => by linarith [h.1, hw11_lu.1, hw11_lu.2],
          filterSimChildren_nil]
      refine ⟨?_, ?_⟩
      · rw [hs3_eq]; simp [hlub3_eq, hs2_seen2, hf]
      · rw [hs3_eq]; simp [v1, hstep1.2.2]
    let s4 := simProfStep strategy P' p 0 s3
    have hi4 : SimBBInv P' p 0 s4 := simProfStep_preserves_inv strategy hP'_nn p le_rfl
      hi3 (by rw [hstep2.1]; exact List.cons_ne_nil _ _)
    have hstep3 : s4.queue = [w10] ∧ s4.seen 3 = [] := by
      have hpop : popSimNode strategy s3.queue = some (w01, [w10]) := by
        rw [hstep2.1]; exact simCex_pop_head strategy fun w hw => by
          rcases List.mem_singleton.mp hw with rfl; linarith [hw01_lb, hw10_lb]
      have hs4_eq : s4 = {
          queue := [w10] ++ (filterSimChildren 0
            (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 [c010, c011]
            (s3.seen (w01.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s3.lub s3.bestSched [c010, c011]).2,
          lub := (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1,
          llb := listMinSimLB ([w10] ++ (filterSimChildren 0
            (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 [c010, c011]
            (s3.seen (w01.fixedList.length + 1))).1),
          processedNodes := s3.processedNodes + 1,
          expanded := w01 :: s3.expanded,
          seen := fun k => if k = w01.fixedList.length + 1 then
            (filterSimChildren 0 (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 [c010, c011]
              (s3.seen (w01.fixedList.length + 1))).2 else s3.seen k } := by
        dsimp only [s4]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_w01]
      have hlub4_eq : (updateBestSimUB s3.lub s3.bestSched [c010, c011]).1 = s4.lub := by
        rw [hs4_eq]
      have hlub4_0 : s4.lub ≤ c010.ub :=
        hlub4_eq ▸ updateBestSimUB_le_of_mem _ _ List.mem_cons_self
      have hlub4_1 : s4.lub ≤ c011.ub :=
        hlub4_eq ▸ updateBestSimUB_le_of_mem _ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hs3_seen3 : s3.seen (w01.fixedList.length + 1) = [] := by
        simpa [w01] using hstep2.2
      have hf : filterSimChildren 0 s4.lub [c010, c011] [] = ([], []) := by
        rw [filterSimChildren_cons,
          ite_eq_right fun h => by linarith [h.1, hc010_lu.1, hc010_lu.2],
          filterSimChildren_cons,
          ite_eq_right fun h => by linarith [h.1, hc011_lu.1, hc011_lu.2],
          filterSimChildren_nil]
      refine ⟨?_, ?_⟩
      · rw [hs4_eq]; simp [hlub4_eq, hs3_seen3, hf]
      · rw [hs4_eq]; dsimp only; rw [hlub4_eq, hs3_seen3, hf]; simp [w01]
    let s5 := simProfStep strategy P' p 0 s4
    have hi5 : SimBBInv P' p 0 s5 := simProfStep_preserves_inv strategy hP'_nn p le_rfl
      hi4 (by rw [hstep3.1]; exact List.cons_ne_nil _ _)
    have hlub5 : 65 / 63 ≤ s5.lub := hlub_ge_opt le_rfl s5 hi5
    have hc_in_s5 : c ∈ s5.seen 3 := by
      have hpop : popSimNode strategy s4.queue = some (w10, []) := by
        rw [hstep3.1]; exact simCex_pop_head strategy fun _ h => by simp at h
      have hs5_eq : s5 = {
          queue := [] ++ (filterSimChildren 0 (updateBestSimUB s4.lub s4.bestSched [c, c101]).1
            [c, c101] (s4.seen (w10.fixedList.length + 1))).1,
          bestSched := (updateBestSimUB s4.lub s4.bestSched [c, c101]).2,
          lub := (updateBestSimUB s4.lub s4.bestSched [c, c101]).1,
          llb := listMinSimLB ([] ++ (filterSimChildren 0
            (updateBestSimUB s4.lub s4.bestSched [c, c101]).1 [c, c101]
            (s4.seen (w10.fixedList.length + 1))).1),
          processedNodes := s4.processedNodes + 1,
          expanded := w10 :: s4.expanded,
          seen := fun k => if k = w10.fixedList.length + 1 then
            (filterSimChildren 0 (updateBestSimUB s4.lub s4.bestSched [c, c101]).1 [c, c101]
              (s4.seen (w10.fixedList.length + 1))).2 else s4.seen k } := by
        dsimp only [s5]; rw [simProfStep_def, hpop]; dsimp only; rw [hexp_w10]
      have hlub5_eq : (updateBestSimUB s4.lub s4.bestSched [c, c101]).1 = s5.lub := by
        rw [hs5_eq]
      have hs4_seen3 : s4.seen (w10.fixedList.length + 1) = [] := by
        simpa [w10] using hstep3.2
      have hc_keep : c ∈ (filterSimChildren 0 s5.lub [c, c101] []).2 := by
        rw [filterSimChildren_cons, ite_eq_left ⟨by linarith [hc_lb, hlub5],
          hbox_of_le2 le_rfl hc_ov, fun _ h => by simp at h⟩]
        exact (filterSimChildren_spec 0 s5.lub [c101] [c]).2.2.1 c List.mem_cons_self
      rw [hs5_eq]; dsimp only; rw [hlub5_eq, hs4_seen3]; simpa [w10] using hc_keep
    have hfull_eq : full = runSimProfUnstopped strategy P' p 0 s5 := by
      dsimp only [full]
      rw [runSimProfUnstopped_step strategy P' p 0 hi0.queue_tree (by simp [s0]),
        runSimProfUnstopped_step strategy P' p 0 hi1.queue_tree (by rw [hstep0.1]; simp),
        runSimProfUnstopped_step strategy P' p 0 hi2.queue_tree (by rw [hstep1.1]; simp),
        runSimProfUnstopped_step strategy P' p 0 hi3.queue_tree (by rw [hstep2.1]; simp),
        runSimProfUnstopped_step strategy P' p 0 hi4.queue_tree (by rw [hstep3.1]; simp)]
    rw [hfull_eq]
    exact mem_runSimProfUnstopped_seen_of_mem strategy hP'_nn p le_rfl hi5 hc_in_s5
  refine ⟨hpos_root, hopt, by rw [mkSimNode_fixedList]; rfl, by linarith [hc_lb, hopt], hc_ov,
    hfull_mem, hpruned_seen3, fun w hw => by rw [hpruned_seen3] at hw; simp at hw⟩

/-- Companion full-tree reachability witness for the Lemma 8 (`similar_lb_ub_counterexample`)
instance `p = ![6, 6, 4, 3, 3]`, `s = ![1, 1]`: both depth-2 nodes `[(1, 1), (0, 0)]` and
`[(1, 0), (0, 1)]` have `lb = 1 < 12 / 11 = optMakespan` and are valid `IsSimTreeNode` nodes of
`F^{full}_2` (with `lb = 1 < 12 / 11` along their entire root-to-node paths). -/
theorem similar_lb_ub_counterexample_mem_full :
    let p : Fin 5 → ℕ := ![6, 6, 4, 3, 3]
    let s : Fin 2 → ℕ := ![1, 1]
    let P' := scaledUniformProc p s
    let u := mkSimNode P' p [(1, 1), (0, 0)]
    let v := mkSimNode P' p [(1, 0), (0, 1)]
    let v0 := mkSimNode P' p [(0, 0)]
    let v1 := mkSimNode P' p [(0, 1)]
    optMakespan P' 0 = 12 / 11 ∧
    v0.lb < optMakespan P' 0 ∧ v1.lb < optMakespan P' 0 ∧
    u.lb < optMakespan P' 0 ∧ v.lb < optMakespan P' 0 ∧
    (∀ i, u.overhead i ≤ 2) ∧ (∀ i, v.overhead i ≤ 2) := by
  intro p s P' u v v0 v1
  have hP0_lb :
      partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0 = 11 := by
    let P₀ := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
    have hP0_eval : ∀ j i, P₀ j i = (p j : ℝ) / (s i : ℝ) := fun j i => by
      simp [P₀, uniformMatrix_apply]
    refine le_antisymm ?_ ?_
    · refine partialRealLB_le ⟨![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]],
        mem_partialLPMS.mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro j i; fin_cases j <;> fin_cases i <;> norm_num
      · intro j i hgt; fin_cases j <;> fin_cases i <;>
          exact absurd hgt (by simp only [uniformMatrix_apply, p, s]; norm_num)
      · intro j; fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num)
      · intro i; fin_cases i <;>
          (simp only [Fin.sum_univ_five, uniformMatrix_apply, p, s, Pi.zero_apply, zero_add];
            norm_num)
    · obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P₀ 0
      have hm0 := hx.2.2.2 0; have hm1 := hx.2.2.2 1
      simp only [Fin.sum_univ_five, hP0_eval, p, s, Pi.zero_apply, zero_add] at hm0 hm1
      have h0 : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 0
      have h1 : x 1 0 + x 1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 1
      have h2 : x 2 0 + x 2 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 2
      have h3 : x 3 0 + x 3 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 3
      have h4 : x 4 0 + x 4 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 4
      norm_num at hm0 hm1; linarith
  have hP'_eval : ∀ j i, P' j i = (p j : ℝ) / 11 := fun j i => by
    dsimp only [P']; rw [scaledUniformProc_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h => absurd (by rw [hP0_lb]; norm_num) h, hP0_lb,
      uniformMatrix_apply]
    fin_cases i <;> simp [s]
  have hopt : optMakespan P' 0 = 12 / 11 := by
    refine le_antisymm ?_ ?_
    · refine (optMakespan_le P' 0 ![1, 0, 0, 1, 1]).trans (makespan_le_of_forall_le fun i => ?_)
      fin_cases i <;>
        (simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, hP'_eval, p];
          norm_num)
    · obtain ⟨σ, hσ⟩ := exists_optSchedule P' 0
      rw [← hσ]
      have hge := machineLoad_le_makespan P' 0 σ
      have h0 := hge 0; have h1 := hge 1
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, hP'_eval, p]
        at h0 h1
      rcases (show σ 0 = 0 ∨ σ 0 = 1 by have := (σ 0).isLt; omega) with hs0 | hs0 <;>
        rcases (show σ 1 = 0 ∨ σ 1 = 1 by have := (σ 1).isLt; omega) with hs1 | hs1 <;>
        rcases (show σ 2 = 0 ∨ σ 2 = 1 by have := (σ 2).isLt; omega) with hs2 | hs2 <;>
        rcases (show σ 3 = 0 ∨ σ 3 = 1 by have := (σ 3).isLt; omega) with hs3 | hs3 <;>
        rcases (show σ 4 = 0 ∨ σ 4 = 1 by have := (σ 4).isLt; omega) with hs4 | hs4 <;>
        (simp only [hs0, hs1, hs2, hs3, hs4] at h0 h1; norm_num at h0 h1; linarith)
  have hle1 : ∀ (l : List (Fin 5 × Fin 2)) (j : Fin 5) (i : Fin 2),
      subProcMatrix P' (fixedJobSet l) j i ≤ 1 := fun l j i => by
    rw [subProcMatrix_apply]; split_ifs
    · norm_num
    · fin_cases j <;> (simp only [hP'_eval, p]; norm_num)
  have hlb_le1 : ∀ (l : List (Fin 5 × Fin 2)) (x : Fin 5 → Fin 2 → ℝ),
      (∀ j i, 0 ≤ x j i) → (∀ j, ∑ i : Fin 2, x j i = 1) →
      (∀ i, pathRealOverhead P' l i + ∑ j : Fin 5, subProcMatrix P' (fixedJobSet l) j i * x j i ≤
        1) → (mkSimNode P' p l).lb ≤ 1 := fun l x hnn hrow hm => by
    rw [mkSimNode_lb]
    exact partialRealLB_le ⟨x, mem_partialLPMS.mpr
      ⟨hnn, fun j i hgt => absurd hgt (not_lt.mpr (hle1 l j i)), hrow, hm⟩⟩
  have hv0_le : v0.lb ≤ 1 := hlb_le1 [(0, 0)] ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, pathRealOverhead_cons, pathRealOverhead_nil,
          fixedJobSet_cons, fixedJobSet_nil, hP'_eval, p]
         norm_num))
  have hv1_le : v1.lb ≤ 1 := hlb_le1 [(0, 1)] ![![1, 0], ![1, 0], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, pathRealOverhead_cons, pathRealOverhead_nil,
          fixedJobSet_cons, fixedJobSet_nil, hP'_eval, p]
         norm_num))
  have hu_le : u.lb ≤ 1 := hlb_le1 [(1, 1), (0, 0)]
    ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, pathRealOverhead_cons, pathRealOverhead_nil,
          fixedJobSet_cons, fixedJobSet_nil, hP'_eval, p]
         norm_num))
  have hv_le : v.lb ≤ 1 := hlb_le1 [(1, 0), (0, 1)]
    ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, pathRealOverhead_cons, pathRealOverhead_nil,
          fixedJobSet_cons, fixedJobSet_nil, hP'_eval, p]
         norm_num))
  refine ⟨hopt, by linarith, by linarith, by linarith, by linarith,
    fun i => by fin_cases i <;>
      (simp [u, pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, p]; norm_num),
    fun i => by fin_cases i <;>
      (simp [v, pathRealOverhead_cons, pathRealOverhead_nil, hP'_eval, p]; norm_num)⟩

end Papers.arxiv_2504_15885
