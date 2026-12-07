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

public import Papers.arxiv_2504_15885.IdenticalSchedulingPTASState
public import Papers.arxiv_2504_15885.IdenticalSchedulingCounterexamples

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identical Machine Scheduling PTAS (`A^{eq-prof}_ε`)

Formalization in Lean with standard axioms of the identical-machine equivalence branch-and-bound
PTAS (`arXiv:2504.15885v3`, Section 5): the big-job cardinality bound `d ≤ 2m / ε`, the
`O(m^{f(ε)} / ε)` node-count bound of Theorem 4, the repaired optimal-shadow
invariant `exists_eqProf_shadow_along_opt` for Lemma 11, the `(1 + ε)^2`-
approximation guarantee of Theorem 4, and a non-degenerate benchmark witness. The rescaled literal
counterexamples to Lemma 11 and Lemma 12 are re-exported
from `IdenticalSchedulingCounterexamples`.

## Formalization Notes

1. **Lemma 11**: The unguarded claim that every full-tree node `v ∈ F^{full}_i`
   has an `ε`-equivalent witness in `F^{eq-prof}_i` fails as stated even for `v ∈ F^{full}_i` with
   all profile loads `≤ 2 * (1 + ε)^2` because `F^{eq-prof}` prunes via incumbent `ub` and can
   eliminate a surviving branch via a worse-LB `ε`-equivalent node (`repet_literal_counterexample`).
   The repaired theorem `exists_eqProf_shadow_along_opt` tracks an optimal schedule prefix `σ_opt`
   whose profile loads stay bounded by `2 ≤ 2 * (1 + ε)^2` and whose lower bound transfers within
   `(1 + ε)`.
2. **Theorem 4, `m = 1` vs `ε > 2`**: The node-count bound `2 * m^(k + 1) / ε`
   requires `ε ≤ 1` when `m = 1` (`eqProf_m_one_eps_gt_two_counterexample`), whereas for `2 ≤ m`
   it holds for all `0 < ε` (`eqProfBBWith_processedNodes_le_of_two_le`).
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Big-Job Cardinality Bound (`d ≤ 2m / ε`) -/

private lemma bigJobsFinset_eq_empty_of_not_pos {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    {ε : ℝ} (hε : 0 < ε)
    (hzero : ¬ 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0) :
    bigJobsFinset ε (scaledIdentReq (m := m) p) = ∅ := by
  have hp0 := (scaledIdentReq_eq_zero_of_lb_zero p hzero).2
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  have hbig := (isBigJob_iff _ _).mp (mem_bigJobsFinset.mp hj)
  rw [hp0 j] at hbig; linarith

/-- For `0 < ε`, the number of big jobs `(bigJobsFinset ε (scaledIdentReq p)).card` is at most
`2 * (m : ℝ) / ε`. -/
theorem card_bigJobsFinset_le {n m : ℕ} [NeZero m] (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((bigJobsFinset ε (scaledIdentReq (m := m) p)).card : ℝ) ≤ 2 * (m : ℝ) / ε := by
  let P₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  let p' : Fin n → ℝ := scaledIdentReq (m := m) p
  by_cases hpos : 0 < partialRealLB P₀ 0
  · let P' : Fin n → Fin m → ℝ := scaledIdentMatrix p'
    have hopt2 : optMakespan P' 0 ≤ 2 := (scaledIdentReq_rescaled_bounds p hpos).2.2
    obtain ⟨σ_opt, hσ_opt⟩ := exists_optSchedule P' 0
    have hload : ∀ i : Fin m, machineLoad P' 0 σ_opt i ≤ 2 := fun i =>
      (machineLoad_le_makespan P' 0 σ_opt i).trans (hσ_opt.trans_le hopt2)
    have hsum_m : ∑ i : Fin m, machineLoad P' 0 σ_opt i ≤ 2 * (m : ℝ) :=
      (Finset.sum_le_sum fun i _ => hload i).trans_eq (by simp [mul_comm])
    have hsum_j : ∑ i : Fin m, machineLoad P' 0 σ_opt i = ∑ j : Fin n, p' j := by
      dsimp only [P']
      simp_rw [machineLoad_def, Pi.zero_apply, zero_add, scaledIdentMatrix_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp
    have hbig_le : ((bigJobsFinset ε p').card : ℝ) * ε ≤ ∑ j : Fin n, p' j := by
      calc ((bigJobsFinset ε p').card : ℝ) * ε
          = ∑ _j ∈ bigJobsFinset ε p', ε := by simp
        _ ≤ ∑ j ∈ bigJobsFinset ε p', p' j :=
            Finset.sum_le_sum fun j hj => (isBigJob_iff _ _).mp (mem_bigJobsFinset.mp hj)
        _ ≤ ∑ j : Fin n, p' j :=
            Finset.sum_le_univ_sum_of_nonneg fun j => scaledIdentReq_nonneg p j
    exact (le_div_iff₀ hε).mpr (by linarith)
  · rw [bigJobsFinset_eq_empty_of_not_pos p hε hpos, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Theorem 4 Node-Count Bound -/

/-- Exponent `2 * (identRoundedValues ε).card + 1 + (if ε ≤ 1 then 0 else ⌈ε⌉₊)` for the
polynomial node-count bound of `A^{eq-prof}_ε`. -/
noncomputable def eqBoundExp (ε : ℝ) : ℕ :=
  2 * (identRoundedValues ε).card + 1 + @ite ℕ (ε ≤ 1) (Classical.propDecidable _) 0 (Nat.ceil ε)

/-- Definitional unfolding of `eqBoundExp`. -/
theorem eqBoundExp_def (ε : ℝ) : eqBoundExp ε =
    2 * (identRoundedValues ε).card + 1 +
      @ite ℕ (ε ≤ 1) (Classical.propDecidable _) 0 (Nat.ceil ε) := by rfl

private lemma processedNodes_eq_one_of_m_one {n : ℕ} (strategy : SelectionStrategy)
    (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε) :
    (eqProfBBWith (m := 1) strategy p ε).processedNodes = 1 := by
  let p' := scaledIdentReq (m := 1) p
  let s₀ := initEqBBState (m := 1) ε p'
  have hroot : (mkEqNode (m := 1) ε p' []).ub ≤ (1 + ε) * (mkEqNode (m := 1) ε p' []).lb := by
    rw [mkEqNode_ub_eq_lb_of_m_one ε p' [] List.nodup_nil (scaledIdentReq_nonneg p)]
    have hlb : 0 ≤ (mkEqNode (m := 1) ε p' []).lb := by
      rw [mkEqNode_lb]
      exact subproblemRealLB_nonneg
        (subProcMatrix_nonneg (fun j _ => by
          rw [scaledIdentMatrix_apply]; exact scaledIdentReq_nonneg p j) _)
        fun _ => by rw [exactLoad_nil]
    exact le_mul_of_one_le_left hlb (by linarith)
  rw [eqProfBBWith_processedNodes]
  change (runEqProfLoop strategy ε p' s₀).processedNodes = 1
  rw [runEqProfLoop_stop_of_done strategy ε p' (.inr (by simpa [s₀] using hroot))]
  exact initEqBBState_processedNodes ε p'

private lemma processedNodes_eq_one_of_card_zero {n m : ℕ} [NeZero m]
    (strategy : SelectionStrategy) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hd0 : (bigJobsFinset ε (scaledIdentReq (m := m) p)).card = 0) :
    (eqProfBBWith (m := m) strategy p ε).processedNodes = 1 := by
  let P₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  let p' := scaledIdentReq (m := m) p
  let s₀ := initEqBBState (m := m) ε p'
  have hbr : (mkEqNode (m := m) ε p' []).branchJob? = none := by
    rw [mkEqNode_branchJob?, longestUnfixedBigJob?_eq_none_iff]
    intro j _; rw [← not_isBigJob_iff_isSmallJob, ← mem_bigJobsFinset, Finset.card_eq_zero.mp hd0]
    exact Finset.notMem_empty j
  have hroot : (mkEqNode (m := m) ε p' []).ub ≤ (1 + ε) * (mkEqNode (m := m) ε p' []).lb := by
    by_cases hpos : 0 < partialRealLB P₀ 0
    · have h1 : 1 ≤ (mkEqNode (m := m) ε p' []).lb := by
        have hres := (scaledIdentReq_rescaled_bounds p hpos).1
        exact hres ▸ mkEqNode_lb_ge_one ε p' [] List.nodup_nil (scaledIdentReq_nonneg p)
      have hub := mkEqNode_ub_le_lb_add_eps (m := m) hε p' [] List.nodup_nil
        (scaledIdentReq_nonneg p) hbr
      nlinarith
    · have hp0' : ∀ j, p' j = 0 := (scaledIdentReq_eq_zero_of_lb_zero p hpos).2
      have hP_nn : ∀ j (i : Fin m),
          0 ≤ subProcMatrix (scaledIdentMatrix (m := m) p') (fixedJobSet (m := m) []) j i :=
        subProcMatrix_nonneg (P := scaledIdentMatrix (m := m) p')
          (fun j _ => by rw [scaledIdentMatrix_apply]; exact scaledIdentReq_nonneg p j)
          (fixedJobSet (m := m) [])
      have ht_nn : ∀ i : Fin m, 0 ≤ exactLoad p' [] i := fun _ => by rw [exactLoad_nil]
      have hlb0 : (mkEqNode (m := m) ε p' []).lb = 0 := by
        rw [mkEqNode_lb]
        refine le_antisymm ?_ (subproblemRealLB_nonneg hP_nn ht_nn)
        have hsch := subproblemRealLB_le_of_schedule hP_nn ht_nn (fun _ => ⟨0, NeZero.pos m⟩)
        refine hsch.trans_eq (le_antisymm (makespan_le_of_forall_le fun i => ?_)
          (makespan_nonneg hP_nn ht_nn _))
        rw [machineLoad_def, exactLoad_nil, zero_add]
        exact (Finset.sum_eq_zero fun j _ => by
          split_ifs; exacts [by rw [subProcMatrix_apply, scaledIdentMatrix_apply, hp0', ite_self],
            rfl]).le
      have hub0 := mkEqNode_ub_le_two_mul_lb (m := m) ε p' [] List.nodup_nil
        (scaledIdentReq_nonneg p)
      rw [hlb0] at hub0 ⊢; linarith
  rw [eqProfBBWith_processedNodes]
  change (runEqProfLoop strategy ε p' s₀).processedNodes = 1
  rw [runEqProfLoop_stop_of_done strategy ε p' (.inr (by simpa [s₀] using hroot))]
  exact initEqBBState_processedNodes ε p'

private lemma pairwise_toFinset_of_list_pairwise {α : Type*} [DecidableEq α]
    {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → Set.Pairwise (l.toFinset : Set α) R
  | [], _ => by simp
  | a :: l, hpw => by
    rw [List.pairwise_cons] at hpw
    intro u hu v hv hne
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hu hv
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
    · exact absurd rfl hne
    · exact hpw.1 v hv'
    · exact hsymm _ _ (hpw.1 u hu')
    · exact pairwise_toFinset_of_list_pairwise hsymm hpw.2
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hu'))
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hv')) hne

private lemma processedNodes_le_of_two_le_pos {n m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (strategy : SelectionStrategy) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hd : 1 ≤ (bigJobsFinset ε (scaledIdentReq (m := m) p)).card) :
    ((eqProfBBWith (m := m) strategy p ε).processedNodes : ℝ) ≤
      2 * (m : ℝ) ^ (eqBoundExp ε + 1) / ε := by
  classical
  let P₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  let p' : Fin n → ℝ := scaledIdentReq (m := m) p
  set d := (bigJobsFinset ε p').card
  set k₀ := (identRoundedValues ε).card
  let final := runEqProfLoop strategy ε p' (initEqBBState (m := m) ε p')
  obtain ⟨hinv, _⟩ := runEqProfLoop_inv strategy ε p' _ (initEqBBState_inv (m := m) ε p')
  have hsub_bi : final.expanded.toFinset ⊆
      (Finset.range (d + 1)).biUnion (fun k => (final.seen k).toFinset) := by
    intro v hv
    rw [List.mem_toFinset] at hv
    refine Finset.mem_biUnion.mpr ⟨v.fixedList.length, ?_, List.mem_toFinset.mpr
      (hinv.mem_seen v (List.mem_append_right _ hv))⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hinv.expanded_tree v hv).depth_le)
  have hexp_le : final.expanded.length ≤ ∑ k ∈ Finset.range (d + 1), (final.seen k).length := by
    calc final.expanded.length
        = final.expanded.toFinset.card := (List.toFinset_card_of_nodup hinv.expanded_nodup).symm
      _ ≤ ((Finset.range (d + 1)).biUnion (fun k => (final.seen k).toFinset)).card :=
          Finset.card_le_card hsub_bi
      _ ≤ ∑ k ∈ Finset.range (d + 1), (final.seen k).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (d + 1), (final.seen k).length :=
          Finset.sum_le_sum fun k _ => List.toFinset_card_le _
  have hseen_le : ∀ k, (final.seen k).length ≤ m ^ (2 * k₀) := fun k => by
    rw [← List.toFinset_card_of_nodup (hinv.seen_nodup k)]
    refine card_non_profileEquiv_le_pow_two hm (final.seen k).toFinset EqNode.roundedProfile ?_
    exact pairwise_toFinset_of_list_pairwise (fun _ _ h heq => h (profileEquiv_symm heq))
      (hinv.seen_pairwise k)
  have hsum_le : ∑ k ∈ Finset.range (d + 1), (final.seen k).length ≤ 1 + d * m ^ (2 * k₀) := by
    rw [Finset.sum_range_succ', hinv.seen_zero, List.length_singleton]
    have hrest : ∑ k ∈ Finset.range d, (final.seen (k + 1)).length ≤ d * m ^ (2 * k₀) :=
      (Finset.sum_le_sum fun k _ => hseen_le (k + 1)).trans_eq (by simp [mul_comm])
    omega
  have hk₀_pos : 1 ≤ k₀ := one_le_card_identRoundedValues hε
  have hm_pow : 2 ≤ m ^ (2 * k₀) := by
    have h2 : 2 * k₀ ≥ 2 := by omega
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      _ ≤ m ^ (2 * k₀) := Nat.pow_le_pow_right (by omega) h2
  have hproc_nat : final.processedNodes ≤ 2 * d * m ^ (2 * k₀) := by
    have h1 : final.processedNodes = 1 + final.expanded.length := hinv.processed_eq
    have h2 : final.processedNodes ≤ 2 + d * m ^ (2 * k₀) := by omega
    have h3 : 2 + d * m ^ (2 * k₀) ≤ (1 + d) * m ^ (2 * k₀) := by nlinarith [hm_pow]
    have h4 : (1 + d) * m ^ (2 * k₀) ≤ (2 * d) * m ^ (2 * k₀) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hproc_real : (final.processedNodes : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) ^ (2 * k₀) := by
    exact_mod_cast hproc_nat
  have hd_real : (d : ℝ) ≤ 2 * (m : ℝ) / ε := card_bigJobsFinset_le p hε
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp_le_full : 2 * k₀ + 2 ≤ eqBoundExp ε + 1 := by
    rw [eqBoundExp_def]; split_ifs <;> omega
  have hpow_le : (m : ℝ) ^ (2 * k₀ + 2) ≤ (m : ℝ) ^ (eqBoundExp ε + 1) :=
    pow_le_pow_right₀ (by linarith) hexp_le_full
  rw [eqProfBBWith_processedNodes]
  change (final.processedNodes : ℝ) ≤ _
  calc (final.processedNodes : ℝ)
      ≤ 2 * (d : ℝ) * (m : ℝ) ^ (2 * k₀) := hproc_real
    _ ≤ 2 * (2 * (m : ℝ) / ε) * (m : ℝ) ^ (2 * k₀) := by gcongr
    _ = 4 * (m : ℝ) ^ (2 * k₀ + 1) / ε := by rw [pow_succ]; ring
    _ ≤ (2 * (m : ℝ)) * (m : ℝ) ^ (2 * k₀ + 1) / ε := by gcongr; linarith
    _ = 2 * (m : ℝ) ^ (2 * k₀ + 2) / ε := by rw [pow_succ]; ring
    _ ≤ 2 * (m : ℝ) ^ (eqBoundExp ε + 1) / ε := by gcongr

/-- Theorem 4 node-count bound: for `[NeZero m]`, any `strategy`, and
`0 < ε ≤ 1`, `(eqProfBBWith strategy p ε).processedNodes ≤ 2 * m ^ (eqBoundExp ε + 1) / ε`. -/
theorem eqProfBBWith_processedNodes_le {n m : ℕ} [NeZero m] (strategy : SelectionStrategy)
    (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((eqProfBBWith (m := m) strategy p ε).processedNodes : ℝ) ≤
      2 * (m : ℝ) ^ (eqBoundExp ε + 1) / ε := by
  by_cases hm1 : m = 1
  · subst hm1; rw [processedNodes_eq_one_of_m_one strategy p hε]
    simp only [Nat.cast_one, one_pow, mul_one]
    exact (le_div_iff₀ hε).mpr (by linarith)
  · have hm2 : 2 ≤ m := by have := NeZero.pos m; omega
    by_cases hd0 : (bigJobsFinset ε (scaledIdentReq (m := m) p)).card = 0
    · rw [processedNodes_eq_one_of_card_zero strategy p hε hd0]
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
      have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ (eqBoundExp ε + 1) := one_le_pow₀ hm1_r
      exact (le_div_iff₀ hε).mpr (by rw [Nat.cast_one, one_mul]; linarith)
    · exact processedNodes_le_of_two_le_pos hm2 strategy p hε (Nat.pos_of_ne_zero hd0)

/-- Node-count bound for `2 ≤ m` and any `0 < ε` (including `ε > 1`). -/
theorem eqProfBBWith_processedNodes_le_of_two_le {n m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (strategy : SelectionStrategy) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((eqProfBBWith (m := m) strategy p ε).processedNodes : ℝ) ≤
      2 * (m : ℝ) ^ (eqBoundExp ε + 1) / ε := by
  by_cases hd0 : (bigJobsFinset ε (scaledIdentReq (m := m) p)).card = 0
  · rw [processedNodes_eq_one_of_card_zero strategy p hε hd0]
    by_cases hε1 : ε ≤ 1
    · have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
      have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ (eqBoundExp ε + 1) := one_le_pow₀ hm1_r
      exact (le_div_iff₀ hε).mpr (by rw [Nat.cast_one, one_mul]; linarith)
    · have hceil_le_pow : Nat.ceil ε ≤ m ^ Nat.ceil ε :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _)
      have hpow_le : m ^ Nat.ceil ε ≤ m ^ (eqBoundExp ε + 1) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        rw [eqBoundExp_def, ite_eq_right_iff.mpr fun h => absurd h hε1]; omega
      have hε_le_pow : ε ≤ (m : ℝ) ^ (eqBoundExp ε + 1) :=
        (Nat.le_ceil ε).trans (by exact_mod_cast hceil_le_pow.trans hpow_le)
      exact (le_div_iff₀ hε).mpr (by rw [Nat.cast_one, one_mul]; linarith)
  · exact processedNodes_le_of_two_le_pos hm strategy p hε (Nat.pos_of_ne_zero hd0)

/-- Theorem 4 node-count bound specialized to best-first `eqProfBB`. -/
theorem eqProfBB_processedNodes_le {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((eqProfBB (m := m) p ε).processedNodes : ℝ) ≤ 2 * (m : ℝ) ^ (eqBoundExp ε + 1) / ε := by
  rw [eqProfBB_processedNodes]; exact eqProfBBWith_processedNodes_le .bestFirst p hε hε1

/-- On `m = 1` with `ε = 3 > 2`, `processedNodes = 1` exceeds `2 * 1 ^ (k + 1) / 3` for every
`k : ℕ`, showing why `m = 1` requires `ε ≤ 1` in the `2 * m^(k + 1) / ε` bound. -/
theorem eqProf_m_one_eps_gt_two_counterexample (strategy : SelectionStrategy) (k : ℕ) :
    let p : Fin 1 → ℕ := fun _ => 1
    (eqProfBBWith (m := 1) strategy p 3).processedNodes = 1 ∧
      2 * (1 : ℝ) ^ (k + 1) / 3 < ((eqProfBBWith (m := 1) strategy p 3).processedNodes : ℝ) := by
  intro p
  have hp1 := processedNodes_eq_one_of_m_one strategy p (ε := 3) (by norm_num)
  refine ⟨hp1, ?_⟩; rw [hp1]; norm_num

/-! ### Prefix Alignment and Repaired Lemma 11 Shadow -/

/-- Canonical sequence of big jobs selected along any `EqTreeNode` up to depth `k`. -/
noncomputable def bigJobPrefix (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 =>
    let prev := bigJobPrefix ε p' k
    match longestUnfixedBigJob? ε p' prev.toFinset with
    | some jStar => jStar :: prev
    | none => prev

/-- Base case of `bigJobPrefix`. -/
@[simp] theorem bigJobPrefix_zero (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ) :
    bigJobPrefix ε p' 0 = [] := by rfl

/-- Recursive step of `bigJobPrefix`. -/
theorem bigJobPrefix_succ (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ) (k : ℕ) :
    bigJobPrefix ε p' (k + 1) =
      match longestUnfixedBigJob? ε p' (bigJobPrefix ε p' k).toFinset with
      | some jStar => jStar :: bigJobPrefix ε p' k
      | none => bigJobPrefix ε p' k := by rfl

/-- Every valid tree node `v` fixes the canonical prefix
`bigJobPrefix ε p' v.fixedList.length`. -/
theorem EqTreeNode.map_fst_eq_bigJobPrefix {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ}
    {v : EqNode n m} (hv : EqTreeNode ε p' v) :
    v.fixedList.map Prod.fst = bigJobPrefix ε p' v.fixedList.length := by
  induction hv with
  | root => rw [mkEqNode_fixedList]; rfl
  | @child u jStar hu hbr i ih =>
    rw [hu.eq_mkEqNode, mkEqNode_branchJob?, fixedJobSet_def, ih] at hbr
    simp only [mkEqNode_fixedList, List.map_cons, List.length_cons, ih, bigJobPrefix_succ, hbr]

private lemma bigJobPrefix_spec (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ) (k : ℕ) :
    (bigJobPrefix ε p' k).Nodup ∧ (∀ j ∈ bigJobPrefix ε p' k, IsBigJob ε (p' j)) ∧
      (k ≤ (bigJobsFinset ε p').card → (bigJobPrefix ε p' k).length = k) := by
  induction k with
  | zero => exact ⟨List.nodup_nil, fun _ h => by simp at h, fun _ => rfl⟩
  | succ k ih =>
    rw [bigJobPrefix_succ]
    cases hbr : longestUnfixedBigJob? ε p' (bigJobPrefix ε p' k).toFinset with
    | none =>
      refine ⟨ih.1, ih.2.1, fun hk => ?_⟩
      have hk' : k < (bigJobsFinset ε p').card := Nat.lt_of_succ_le hk
      have hlen : (bigJobPrefix ε p' k).toFinset.card = k := by
        rw [List.toFinset_card_of_nodup ih.1]; exact ih.2.2 hk'.le
      have hnot_sub : ¬ bigJobsFinset ε p' ⊆ (bigJobPrefix ε p' k).toFinset := fun hsub => by
        have hle := Finset.card_le_card hsub; rw [hlen] at hle; omega
      obtain ⟨j, hj_big, hj_nf⟩ := Finset.not_subset.mp hnot_sub
      exact absurd (mem_bigJobsFinset.mp hj_big)
        ((not_isBigJob_iff_isSmallJob ε (p' j)).mpr
          ((longestUnfixedBigJob?_eq_none_iff ε p' _).mp hbr j hj_nf))
    | some jStar =>
      obtain ⟨hj_nf, hj_big, _⟩ := longestUnfixedBigJob?_eq_some ε p' _ hbr
      refine ⟨List.nodup_cons.mpr ⟨fun hm => hj_nf (List.mem_toFinset.mpr hm), ih.1⟩,
        fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ hj_big) (ih.2.1 j), fun hk => ?_⟩
      simp [ih.2.2 (Nat.le_of_succ_le hk)]

private lemma bigJobPrefix_succ_eq_cons {ε : ℝ} {n : ℕ} {p' : Fin n → ℝ} {k : ℕ}
    (hk : k < (bigJobsFinset ε p').card) :
    ∃ jStar : Fin n,
      longestUnfixedBigJob? ε p' (bigJobPrefix ε p' k).toFinset = some jStar ∧
      bigJobPrefix ε p' (k + 1) = jStar :: bigJobPrefix ε p' k := by
  cases hbr : longestUnfixedBigJob? ε p' (bigJobPrefix ε p' k).toFinset with
  | none =>
    have hsp := bigJobPrefix_spec ε p' k
    have hlen : (bigJobPrefix ε p' k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hsp.1]; exact hsp.2.2 hk.le
    have hnot_sub : ¬ bigJobsFinset ε p' ⊆ (bigJobPrefix ε p' k).toFinset := fun hsub => by
      have hle := Finset.card_le_card hsub; rw [hlen] at hle; omega
    obtain ⟨j, hj_big, hj_nf⟩ := Finset.not_subset.mp hnot_sub
    exact absurd (mem_bigJobsFinset.mp hj_big)
      ((not_isBigJob_iff_isSmallJob ε (p' j)).mpr
        ((longestUnfixedBigJob?_eq_none_iff ε p' _).mp hbr j hj_nf))
  | some jStar => exact ⟨jStar, rfl, by rw [bigJobPrefix_succ, hbr]⟩

/-- Depth-`k` prefix of big jobs assigned according to schedule `σ`. -/
noncomputable def optPrefix (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m)
    (k : ℕ) : List (Fin n × Fin m) :=
  (bigJobPrefix ε p' k).map fun j => (j, σ j)

/-- Definitional unfolding of `optPrefix`. -/
theorem optPrefix_def (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m) (k : ℕ) :
    optPrefix ε p' σ k = (bigJobPrefix ε p' k).map fun j => (j, σ j) := by rfl

/-- Base case `k = 0` of `optPrefix`. -/
@[simp] theorem optPrefix_zero (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m) :
    optPrefix ε p' σ 0 = [] := by rfl

private lemma optPrefix_map_fst (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m)
    (k : ℕ) : (optPrefix ε p' σ k).map Prod.fst = bigJobPrefix ε p' k := by
  simp [optPrefix_def, Function.comp_def]

private lemma optPrefix_nodup (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m)
    (k : ℕ) : ((optPrefix ε p' σ k).map Prod.fst).Nodup := by
  rw [optPrefix_map_fst]; exact (bigJobPrefix_spec ε p' k).1

private lemma optPrefix_consistent (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m)
    (k : ℕ) : ConsistentWith σ (optPrefix ε p' σ k) := fun pair hp => by
  rw [optPrefix_def, List.mem_map] at hp; obtain ⟨j, _, rfl⟩ := hp; rfl

private lemma optPrefix_big (ε : ℝ) {n m : ℕ} (p' : Fin n → ℝ) (σ : Schedule n m)
    (k : ℕ) : ∀ pair ∈ optPrefix ε p' σ k, IsBigJob ε (p' pair.1) := fun pair hp => by
  rw [optPrefix_def, List.mem_map] at hp; obtain ⟨j, hj, rfl⟩ := hp
  exact (bigJobPrefix_spec ε p' k).2.1 j hj

private lemma optPrefix_rounded_le_two {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    {σ_opt : Schedule n m}
    (hopt : makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt =
      optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0)
    (k : ℕ) (i : Fin m) :
    geomRoundLoad ε (scaledIdentReq (m := m) p)
      (optPrefix ε (scaledIdentReq (m := m) p) σ_opt k) i ≤ 2 := by
  let p' := scaledIdentReq (m := m) p; let P' := scaledIdentMatrix (m := m) p'
  have h1 := (geomRoundLoad_le_exactLoad_le_mul hε p' (optPrefix ε p' σ_opt k)
    (optPrefix_big ε p' σ_opt k) i).1
  have h2 := exactLoad_le_machineLoad p' (optPrefix ε p' σ_opt k) (optPrefix_nodup ε p' σ_opt k)
    (scaledIdentReq_nonneg p) (optPrefix_consistent ε p' σ_opt k) i
  have h3 := (machineLoad_le_makespan P' 0 σ_opt i).trans hopt.le
  exact h1.trans (h2.trans (h3.trans (scaledIdentReq_rescaled_bounds p hpos).2.2))

private lemma optPrefix_rounded_mem {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    {σ_opt : Schedule n m}
    (hopt : makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt =
      optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0)
    (k : ℕ) (i : Fin m) :
    geomRoundLoad ε (scaledIdentReq (m := m) p)
      (optPrefix ε (scaledIdentReq (m := m) p) σ_opt k) i ∈ identRoundedValues ε := by
  refine geomRoundLoad_mem_identRoundedValues hε _ _ (optPrefix_big ε _ σ_opt k) i ?_
  calc geomRoundLoad ε (scaledIdentReq (m := m) p)
        (optPrefix ε (scaledIdentReq (m := m) p) σ_opt k) i ≤ 2 :=
      optPrefix_rounded_le_two p hε hpos hopt k i
    _ ≤ 2 * (1 + ε) ^ 2 := by nlinarith

private lemma eqProf_node_lb_le_of_shadow {n m : ℕ} [NeZero m] (p : Fin n → ℕ) {ε : ℝ}
    (hε : 0 < ε)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    {σ_opt : Schedule n m}
    (hopt : makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt =
      optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0)
    (k : ℕ) {w : EqNode n m} (hw_tree : EqTreeNode ε (scaledIdentReq (m := m) p) w)
    (hw_len : w.fixedList.length = k)
    (hw_box : ∀ i, w.roundedProfile i ≤ 2 * (1 + ε) ^ 2)
    (heq : ProfileEquiv ε w.roundedProfile
      (geomRoundLoad ε (scaledIdentReq (m := m) p)
        (optPrefix ε (scaledIdentReq (m := m) p) σ_opt k))) :
    w.lb ≤
      (1 + ε) * makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt := by
  let p' := scaledIdentReq (m := m) p; let P' := scaledIdentMatrix (m := m) p'
  have hfixed_eq : fixedJobSet w.fixedList = fixedJobSet (optPrefix ε p' σ_opt k) := by
    rw [fixedJobSet_def, fixedJobSet_def, hw_tree.map_fst_eq_bigJobPrefix, hw_len,
      optPrefix_map_fst]
  have hw_prof : w.roundedProfile = geomRoundLoad ε p' w.fixedList := by
    rw [hw_tree.eq_mkEqNode, mkEqNode_roundedProfile, mkEqNode_fixedList]
  let F := fixedJobSet (optPrefix ε p' σ_opt k)
  let P_rem := subProcMatrix P' F
  have hlb_eq : w.lb = subproblemRealLB P_rem (exactLoad p' w.fixedList) := by
    rw [hw_tree.eq_mkEqNode, mkEqNode_lb, mkEqNode_fixedList, hfixed_eq]
  have hmul := (subproblemRealLB_le_mul_of_profileEquiv hε
    hw_tree.nodup_and_big.2.1 (optPrefix_big ε p' σ_opt k)
    (fun i => hw_prof ▸ hw_box i)
    (fun i => (optPrefix_rounded_le_two p hε hpos hopt k i).trans (by nlinarith))
    (hw_prof ▸ heq)
    (p_rem := fun j => if j ∈ F then 0 else p' j)
    (fun j => by split_ifs <;> [exact le_rfl; exact scaledIdentReq_nonneg p j])
    (P_rem := P_rem)
    (fun j i => by simp [P_rem, subProcMatrix_apply, P', scaledIdentMatrix_apply])).2
  have hopt_le := subproblemRealLB_le_of_consistent p' (optPrefix ε p' σ_opt k)
    (optPrefix_nodup ε p' σ_opt k) (scaledIdentReq_nonneg p)
    (optPrefix_consistent ε p' σ_opt k)
  rw [hlb_eq]
  exact hmul.trans (mul_le_mul_of_nonneg_left hopt_le (by linarith))

private lemma eqProf_expanded_shadow_step {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    {σ_opt : Schedule n m}
    (hopt : makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt =
      optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0)
    {s : EqBBState n m} (hinv : EqBBInv ε (scaledIdentReq (m := m) p) s)
    {i : ℕ} (hi : i < (bigJobsFinset ε (scaledIdentReq (m := m) p)).card)
    {w : EqNode n m} (hw_seen : w ∈ s.seen i) (hw_exp : w ∈ s.expanded)
    (heq : ProfileEquiv ε w.roundedProfile
      (geomRoundLoad ε (scaledIdentReq (m := m) p)
        (optPrefix ε (scaledIdentReq (m := m) p) σ_opt i))) :
    s.lub ≤ (1 + ε) * makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt ∨
      ∃ u ∈ s.seen (i + 1), ProfileEquiv ε u.roundedProfile
        (geomRoundLoad ε (scaledIdentReq (m := m) p)
          (optPrefix ε (scaledIdentReq (m := m) p) σ_opt (i + 1))) := by
  let p' := scaledIdentReq (m := m) p
  have hw_tree := hinv.seen_tree i w hw_seen
  have hw_len := hinv.seen_depth i w hw_seen
  have hw_prof : w.roundedProfile = geomRoundLoad ε p' w.fixedList := by
    rw [hw_tree.eq_mkEqNode, mkEqNode_roundedProfile, mkEqNode_fixedList]
  obtain ⟨jStar, hjStar_br, hpref_succ⟩ := bigJobPrefix_succ_eq_cons hi
  have hw_br : w.branchJob? = some jStar := by
    rw [hw_tree.eq_mkEqNode, mkEqNode_branchJob?, fixedJobSet_def,
      hw_tree.map_fst_eq_bigJobPrefix, hw_len]
    exact hjStar_br
  have hw_mem : ∀ k : Fin m, geomRoundLoad ε p' w.fixedList k ∈ identRoundedValues ε := fun k =>
    geomRoundLoad_mem_identRoundedValues hε p' w.fixedList hw_tree.nodup_and_big.2.1 k
      (hw_prof ▸ hinv.seen_box i w hw_seen k)
  obtain ⟨π, hπ⟩ := (profileEquiv_iff_exists_perm hw_mem
    (optPrefix_rounded_mem p hε hpos hopt i)).mp (hw_prof ▸ heq)
  let l := π.symm (σ_opt jStar)
  let c := mkEqNode (m := m) ε p' ((jStar, l) :: w.fixedList)
  have hc_mem : c ∈ expandEqChildren ε p' w := by
    rw [expandEqChildren_def, hw_br, List.mem_map]; exact ⟨l, List.mem_finRange l, rfl⟩
  have hc_tree : EqTreeNode ε p' c := EqTreeNode.child hw_tree hw_br l
  have hc_perm : ∀ k : Fin m, c.roundedProfile k =
      geomRoundLoad ε p' (optPrefix ε p' σ_opt (i + 1)) (π k) := fun k => by
    dsimp only [c]; rw [mkEqNode_roundedProfile, geomRoundLoad_cons, optPrefix_def, hpref_succ,
      List.map_cons, geomRoundLoad_cons]
    have hlk : l = k ↔ σ_opt jStar = π k := by
      simpa [l] using π.symm_apply_eq (x := σ_opt jStar) (y := k)
    have hp_eq : geomRoundLoad ε p' w.fixedList k =
        geomRoundLoad ε p' (optPrefix ε p' σ_opt i) (π k) := hπ k
    rw [optPrefix_def] at hp_eq
    by_cases h1 : l = k
    · rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
        ite_eq_left_iff.mpr fun hn => absurd (hlk.mp h1) hn, hp_eq]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1,
        ite_eq_right_iff.mpr fun h => absurd (hlk.mpr h) h1, zero_add, zero_add, hp_eq]
  have hc_equiv : ProfileEquiv ε c.roundedProfile
      (geomRoundLoad ε p' (optPrefix ε p' σ_opt (i + 1))) :=
    profileEquiv_of_exists_perm ⟨π, hc_perm⟩
  have hc_box : ∀ k : Fin m, c.roundedProfile k ≤ 2 * (1 + ε) ^ 2 := fun k => by
    rw [hc_perm k]
    exact (optPrefix_rounded_le_two p hε hpos hopt (i + 1) (π k)).trans (by nlinarith)
  by_cases hlt : c.lb < s.lub
  · obtain ⟨u, hu_seen, hu_eq⟩ := hinv.expanded_children_in_seen w hw_exp c hc_mem hlt hc_box
    rw [hw_len] at hu_seen
    exact .inr ⟨u, hu_seen, profileEquiv_trans hu_eq hc_equiv⟩
  · have hle_c : s.lub ≤ c.lb := not_lt.mp hlt
    have hc_len : c.fixedList.length = i + 1 := by
      dsimp only [c]; rw [mkEqNode_fixedList, List.length_cons, hw_len]
    have hc_lb := eqProf_node_lb_le_of_shadow p hε hpos hopt (i + 1) hc_tree
      hc_len hc_box hc_equiv
    exact .inl (hle_c.trans hc_lb)

/-- Repaired Lemma 11 for `runEqProfUnstopped` (`F^{eq-prof}`): for any optimal
schedule `σ_opt` and every depth `i ≤ d`, either `final.lub ≤ (1 + ε) * optMakespan` or
`final.seen i` contains a node `ε`-equivalent to `optPrefix ε p' σ_opt i`. -/
theorem exists_eqProf_shadow_along_opt {n m : ℕ} [NeZero m] (strategy : SelectionStrategy)
    (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    {σ_opt : Schedule n m}
    (hopt : makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt =
      optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0) :
    let p' := scaledIdentReq (m := m) p
    let final := runEqProfUnstopped strategy ε p' (initEqBBState (m := m) ε p')
    ∀ i ≤ (bigJobsFinset ε p').card,
      final.lub ≤ (1 + ε) * makespan (scaledIdentMatrix (m := m) p') 0 σ_opt ∨
        ∃ w ∈ final.seen i, ProfileEquiv ε w.roundedProfile
          (geomRoundLoad ε p' (optPrefix ε p' σ_opt i)) := by
  intro p' final i hi
  obtain ⟨hinv, hq_empty⟩ :=
    runEqProfUnstopped_inv strategy ε p' _ (initEqBBState_inv (m := m) ε p')
  induction i with
  | zero =>
    refine .inr ⟨mkEqNode (m := m) ε p' [], ?_, ?_⟩
    · rw [hinv.seen_zero]; exact List.mem_cons_self
    · rw [mkEqNode_roundedProfile, optPrefix_zero]; exact profileEquiv_refl ε _
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) with hlub | ⟨w, hw_seen, heq⟩
    · exact .inl hlub
    · have hw_exp : w ∈ final.expanded :=
        (hinv.seen_sub i w hw_seen).resolve_left fun hq => by rw [hq_empty] at hq; simp at hq
      exact eqProf_expanded_shadow_step p hε hpos hopt hinv (Nat.lt_of_succ_le hi)
        hw_seen hw_exp heq

/-- Repaired optimal-shadow invariant for the stopping loop `runEqProfLoop`: for every depth
`i ≤ d`, either `final.lub ≤ (1 + ε)^2 * optMakespan` or `final.seen i` contains an
`ε`-equivalent shadow of `optPrefix ε p' σ_opt i`. -/
theorem exists_eqProfLoop_shadow_along_opt {n m : ℕ} [NeZero m] (strategy : SelectionStrategy)
    (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    {σ_opt : Schedule n m}
    (hopt : makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ_opt =
      optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0) :
    let p' := scaledIdentReq (m := m) p
    let final := runEqProfLoop strategy ε p' (initEqBBState (m := m) ε p')
    ∀ i ≤ (bigJobsFinset ε p').card,
      final.lub ≤ (1 + ε) ^ 2 * makespan (scaledIdentMatrix (m := m) p') 0 σ_opt ∨
        ∃ w ∈ final.seen i, ProfileEquiv ε w.roundedProfile
          (geomRoundLoad ε p' (optPrefix ε p' σ_opt i)) := by
  intro p' final i hi
  obtain ⟨hinv, hdone⟩ := runEqProfLoop_inv strategy ε p' _ (initEqBBState_inv (m := m) ε p')
  have hmk_nn : 0 ≤ makespan (scaledIdentMatrix (m := m) p') 0 σ_opt :=
    makespan_nonneg (P := scaledIdentMatrix p') (t := 0)
      (fun j _ => by rw [scaledIdentMatrix_apply]; exact scaledIdentReq_nonneg p j)
      (fun _ => le_rfl) σ_opt
  induction i with
  | zero =>
    refine .inr ⟨mkEqNode (m := m) ε p' [], ?_, ?_⟩
    · rw [hinv.seen_zero]; exact List.mem_cons_self
    · rw [mkEqNode_roundedProfile, optPrefix_zero]; exact profileEquiv_refl ε _
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) with hlub | ⟨w, hw_seen, heq⟩
    · exact .inl hlub
    · rcases hinv.seen_sub i w hw_seen with hw_q | hw_exp
      · have hne : final.queue ≠ [] := List.ne_nil_of_mem hw_q
        have hgap : final.lub ≤ (1 + ε) * final.llb := hdone.resolve_left hne
        have hllb_le : final.llb ≤ w.lb := hinv.llb_le w hw_q
        have hw_lb := eqProf_node_lb_le_of_shadow p hε hpos hopt i
          (hinv.seen_tree i w hw_seen) (hinv.seen_depth i w hw_seen)
          (hinv.seen_box i w hw_seen) heq
        refine .inl (hgap.trans ((mul_le_mul_of_nonneg_left (hllb_le.trans hw_lb)
          (by linarith)).trans_eq ?_))
        rw [sq, mul_assoc]
      · refine (eqProf_expanded_shadow_step p hε hpos hopt hinv (Nat.lt_of_succ_le hi)
          hw_seen hw_exp heq).elim (fun hlub => .inl (hlub.trans ?_)) .inr
        rw [sq, mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)

/-! ### Theorem 4 `(1 + ε)^2`-Approximation Guarantee -/

/-- Theorem 4 approximation guarantee for `eqProfBBWith`: for `[NeZero m]`,
any `strategy`, any `p : Fin n → ℕ`, and `0 < ε`, the returned schedule achieves makespan at most
`(1 + ε)^2 * optMakespan`. -/
theorem eqProfBBWith_approx {n m : ℕ} [NeZero m] (strategy : SelectionStrategy)
    (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := uniformMatrix (fun j => (p j : ℝ)) (fun _ => 1)
    makespan P₀ 0 (eqProfBBWith (m := m) strategy p ε).schedule ≤
      (1 + ε) ^ 2 * optMakespan P₀ 0 := by
  intro P₀
  let Q₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  have hPQ : Q₀ = P₀ := scaledIdentMatrix_eq_uniformMatrix _
  by_cases hpos : 0 < partialRealLB Q₀ 0
  · let p' := scaledIdentReq (m := m) p; let P' := scaledIdentMatrix (m := m) p'
    let final := runEqProfLoop strategy ε p' (initEqBBState (m := m) ε p')
    obtain ⟨hinv, _⟩ := runEqProfLoop_inv strategy ε p' _ (initEqBBState_inv (m := m) ε p')
    obtain ⟨σ_opt, hσ_opt⟩ := exists_optSchedule P' 0
    have hopt_ge1 : 1 ≤ optMakespan P' 0 := (scaledIdentReq_rescaled_bounds p hpos).2.1
    have hsh := exists_eqProfLoop_shadow_along_opt strategy p hε hpos hσ_opt
      (bigJobsFinset ε p').card le_rfl
    have hlub_le : final.lub ≤ (1 + ε) ^ 2 * optMakespan P' 0 := by
      rcases hsh with hlub | ⟨w, hw_seen, heq⟩
      · exact hσ_opt ▸ hlub
      · have hw_tree := hinv.seen_tree _ w hw_seen
        have hw_len := hinv.seen_depth _ w hw_seen
        have hw_sub : w.fixedJobs ⊆ bigJobsFinset ε p' := hw_tree.nodup_and_big.2.2.2.2
        have hw_card : w.fixedJobs.card = (bigJobsFinset ε p').card := by
          rw [← hw_tree.nodup_and_big.2.2.2.1, hw_len]
        have hw_fixed_eq : w.fixedJobs = bigJobsFinset ε p' :=
          Finset.eq_of_subset_of_card_le hw_sub hw_card.ge
        have hw_br : w.branchJob? = none := by
          rw [hw_tree.eq_mkEqNode, mkEqNode_branchJob?, longestUnfixedBigJob?_eq_none_iff]
          intro j hj; rw [← not_isBigJob_iff_isSmallJob, ← mem_bigJobsFinset,
            ← hw_fixed_eq, hw_tree.nodup_and_big.2.2.1]
          exact hj
        have hw_ub : w.ub ≤ w.lb + ε := by
          rw [hw_tree.eq_mkEqNode]
          exact mkEqNode_ub_le_lb_add_eps (m := m) hε p' w.fixedList hw_tree.nodup_and_big.1
            (scaledIdentReq_nonneg p) (by rwa [← hw_tree.eq_mkEqNode])
        have hw_lb : w.lb ≤ (1 + ε) * optMakespan P' 0 := by
          rw [← hσ_opt]
          exact eqProf_node_lb_le_of_shadow p hε hpos hσ_opt _ hw_tree hw_len
            (hinv.seen_box _ w hw_seen) heq
        have hw_ub_le : w.ub ≤ (1 + ε) ^ 2 * optMakespan P' 0 := by
          have h1 : 1 ≤ (1 + ε) * optMakespan P' 0 := by nlinarith [hε, hopt_ge1]
          have heps_le : ε ≤ ε * (1 + ε) * optMakespan P' 0 := by
            nlinarith [hε, h1]
          calc w.ub ≤ w.lb + ε := hw_ub
            _ ≤ (1 + ε) * optMakespan P' 0 + ε * (1 + ε) * optMakespan P' 0 :=
                add_le_add hw_lb heps_le
            _ = (1 + ε) ^ 2 * optMakespan P' 0 := by ring
        exact (hinv.lub_le_ub_seen _ w hw_seen).trans hw_ub_le
    have hdiv := makespan_scaledIdentMatrix_div p hpos final.bestSched
    have hfin_mk : makespan P' 0 final.bestSched = final.lub := hinv.lub_eq_makespan.symm
    have hmk_div : makespan Q₀ 0 final.bestSched / partialRealLB Q₀ 0 ≤
        (1 + ε) ^ 2 * (optMakespan Q₀ 0 / partialRealLB Q₀ 0) := by
      rw [← hdiv.1, ← hdiv.2, hfin_mk]; exact hlub_le
    rw [eqProfBBWith_schedule, ← hPQ]
    rw [← mul_div_assoc] at hmk_div
    exact (div_le_div_iff_of_pos_right hpos).mp hmk_div
  · obtain ⟨ho0, _⟩ := scaledIdentReq_eq_zero_of_lb_zero p hpos
    have hP₀_nn : ∀ j (i : Fin m), 0 ≤ Q₀ j i := fun j _ => by
      dsimp only [Q₀]; rw [scaledIdentMatrix_apply]; exact Nat.cast_nonneg _
    have hp_zero : ∀ j : Fin n, p j = 0 := fun j => by
      obtain ⟨σ_opt, hσ⟩ := exists_optSchedule Q₀ 0
      have h1 : (p j : ℝ) ≤ machineLoad Q₀ 0 σ_opt (σ_opt j) := by
        rw [machineLoad_def, Pi.zero_apply, zero_add]
        simpa [Q₀] using Finset.single_le_sum
          (f := fun j' : Fin n => if σ_opt j' = σ_opt j then Q₀ j' (σ_opt j) else 0)
          (fun j' _ => by split_ifs <;> [exact hP₀_nn j' (σ_opt j); exact le_rfl])
          (Finset.mem_univ j)
      have hle0 : (p j : ℝ) ≤ 0 := h1.trans ((machineLoad_le_makespan Q₀ 0 σ_opt (σ_opt j)).trans
        (hσ.trans ho0).le)
      exact Nat.cast_eq_zero.mp (le_antisymm hle0 (Nat.cast_nonneg _))
    have hQ₀_zero : Q₀ = 0 := by ext j i; simp [Q₀, hp_zero j]
    have hmk0 : ∀ σ : Schedule n m, makespan (0 : Fin n → Fin m → ℝ) 0 σ = 0 := fun σ =>
      le_antisymm (makespan_le_of_forall_le fun i => by rw [machineLoad_def]; simp)
        (makespan_nonneg (P := 0) (t := 0) (fun _ _ => le_rfl) (fun _ => le_rfl) σ)
    have hopt0 : optMakespan (0 : Fin n → Fin m → ℝ) 0 = 0 :=
      le_antisymm
        ((optMakespan_le (0 : Fin n → Fin m → ℝ) 0 (fun _ => ⟨0, NeZero.pos m⟩)).trans_eq
          (hmk0 _)) (optMakespan_nonneg (fun _ _ => le_rfl) (fun _ => le_rfl))
    rw [← hPQ, hQ₀_zero, hmk0, hopt0, mul_zero]

/-- Theorem 4 approximation guarantee for best-first `eqProfBB`. -/
theorem eqProfBB_approx {n m : ℕ} [NeZero m] (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := uniformMatrix (fun j => (p j : ℝ)) (fun _ => 1)
    makespan P₀ 0 (eqProfBB (m := m) p ε).schedule ≤
      (1 + ε) ^ 2 * optMakespan P₀ 0 := by
  rw [eqProfBB_schedule]; exact eqProfBBWith_approx .bestFirst p hε

/-! ### Non-Degenerate Identical Benchmark Witness -/

/-- Benchmark 4-job processing times `![4, 3, 2, 2]` for identical-machine PTAS verification. -/
def benchmarkIdentP : Fin 4 → ℕ := ![4, 3, 2, 2]

/-- Definitional unfolding of `benchmarkIdentP`. -/
theorem benchmarkIdentP_def : benchmarkIdentP = ![4, 3, 2, 2] := by rfl

/-- Non-degenerate 4-job, 2-machine identical-machine benchmark witness (`p = ![4, 3, 2, 2]`,
`ε = 1 / 2`), verifying positive continuous root bound, positive optimal makespan, nonempty
big-job set, `(1 + ε)^2`-approximation, and polynomial node-count bound. -/
theorem benchmarkIdentP_witness :
    let P₀ : Fin 4 → Fin 2 → ℝ :=
      uniformMatrix (fun j => (benchmarkIdentP j : ℝ)) (fun _ => 1)
    let p' := scaledIdentReq (m := 2) benchmarkIdentP
    0 < partialRealLB P₀ 0 ∧
    0 < optMakespan P₀ 0 ∧
    0 < (bigJobsFinset (1 / 2 : ℝ) p').card ∧
    makespan P₀ 0 (eqProfBB (m := 2) benchmarkIdentP (1 / 2)).schedule ≤
      (1 + 1 / 2 : ℝ) ^ 2 * optMakespan P₀ 0 ∧
    ((eqProfBB (m := 2) benchmarkIdentP (1 / 2)).processedNodes : ℝ) ≤
      2 * (2 : ℝ) ^ (eqBoundExp (1 / 2) + 1) / (1 / 2) := by
  intro P₀ p'
  have hPQ : scaledIdentMatrix (m := 2) (fun j => (benchmarkIdentP j : ℝ)) = P₀ :=
    scaledIdentMatrix_eq_uniformMatrix _
  have hlb_ge : (11 / 2 : ℝ) ≤ partialRealLB P₀ 0 := by
    obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P₀ 0
    have hs : ∑ i : Fin 2, (0 + ∑ j : Fin 4, P₀ j i * x j i) ≤
        ∑ _i : Fin 2, partialRealLB P₀ 0 := Finset.sum_le_sum fun i _ => hx.2.2.2 i
    have hsum_j : ∑ i : Fin 2, (0 + ∑ j : Fin 4, P₀ j i * x j i) = 11 := by
      simp only [zero_add]; rw [Finset.sum_comm]
      have hxrow :
          ∀ j : Fin 4, ∑ i : Fin 2, P₀ j i * x j i = (benchmarkIdentP j : ℝ) := fun j => by
        have hP : ∀ i : Fin 2, P₀ j i = (benchmarkIdentP j : ℝ) := fun i => by
          simp [P₀, uniformMatrix_apply]
        simp_rw [hP, ← Finset.mul_sum, hx.2.2.1 j, mul_one]
      simp_rw [hxrow]; simp [Fin.sum_univ_four, benchmarkIdentP]; norm_num
    rw [hsum_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
    norm_num at hs; linarith
  have hpos : 0 < partialRealLB P₀ 0 := by linarith
  have hlb_le : partialRealLB P₀ 0 ≤ 11 / 2 := by
    refine partialRealLB_le ⟨fun _ _ => (1 / 2 : ℝ), mem_partialLPMS.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro _ _; norm_num
    · intro j i hgt; exfalso; fin_cases j <;> fin_cases i <;>
        (simp only [P₀, uniformMatrix_apply, benchmarkIdentP] at hgt; norm_num at hgt)
    · intro j; simp
    · intro i; simp [Fin.sum_univ_four, P₀, uniformMatrix_apply, benchmarkIdentP]; norm_num
  have hlb_eq : partialRealLB P₀ 0 = 11 / 2 := le_antisymm hlb_le hlb_ge
  have hopt_pos : 0 < optMakespan P₀ 0 := by
    obtain ⟨h1, _, _⟩ := partialRealLB_rescaled_bounds (P := P₀)
      (fun j i => by simp [P₀, uniformMatrix_apply])
    exact hpos.trans_le h1
  have hbig0 : (0 : Fin 4) ∈ bigJobsFinset (1 / 2 : ℝ) p' := by
    rw [mem_bigJobsFinset, isBigJob_iff]
    dsimp only [p']; rw [scaledIdentReq_def, ite_eq_left_iff.mpr fun h => absurd (hPQ ▸ hpos) h]
    rw [hPQ, hlb_eq]; norm_num [benchmarkIdentP]
  exact ⟨hpos, hopt_pos, Finset.card_pos.mpr ⟨0, hbig0⟩,
    eqProfBB_approx benchmarkIdentP (by norm_num),
    eqProfBB_processedNodes_le benchmarkIdentP (by norm_num) (by norm_num)⟩

end Papers.arxiv_2504_15885
