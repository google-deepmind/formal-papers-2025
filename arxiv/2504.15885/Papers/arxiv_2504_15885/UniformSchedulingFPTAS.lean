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
public import Papers.arxiv_2504_15885.UniformSchedulingFPTASState
public import Papers.arxiv_2504_15885.UniformSchedulingProfile
public import Papers.arxiv_2504_15885.UniformVertexChar
public import Papers.arxiv_2504_15885.UnrelatedSchedulingLP
public import Papers.arxiv_2504_15885.UnrelatedSchedulingState

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPTAS Analysis and Counterexamples for Uniform Parallel Machine Scheduling

Formalization in Lean with standard axioms of the node-count complexity bound, repaired
similarity-profile shadow invariant, and $(1 + \varepsilon)^2$-approximation guarantee for
$A^{\mathrm{sim\text{-}prof}}_\varepsilon$ on $Q_m \mid\mid C_{\max}$ from Encz, Mastrolilli,
and Vercesi (`arXiv:2504.15885v3`, Section 4), together with counterexamples to the unguarded
literal statement of Lemma 7 and the unrelated-machine longest-job pivot property.

## Main declarations

- **Node-count complexity (Theorem 3)**: `simProfBBWith_processedNodes_le`,
  `simProfBB_processedNodes_le`.
- **Literal Lemma 7 counterexample**: `i_eps_literal_counterexample`.
- **Lemma 8 full-tree membership witness**: `similar_lb_ub_counterexample_mem_full`.
- **Repaired Lemma 7**: `exists_simProf_shadow_along_opt`, `exists_simProf_unstopped_shadow`.
- **Approximation guarantee (Theorem 3)**: `simProfBBWith_approx`, `simProfBB_approx`,
  `simProfBB_approx_nat`.
- **Section 4 examples**: `unrelPivot_counterexample`,
  `same_profile_diff_fixedJobs_example`.
- **Non-degenerate uniform witness**: `benchmarkUniformP`, `benchmarkUniformS`,
  `benchmark_simProfBB_witness`.

## Formalization Notes

- **Literal Lemma 7**: The unguarded statement claiming every node in
  $F^{\mathrm{full}}_i$ has an $i\varepsilon$-similar shadow in $F^{\mathrm{sim\text{-}prof}}_i$
  fails on a rescaled uniform instance `scaledUniformProc ![8, 7, 5, 1] ![3, 2]` with `ε = 1 / 2`
  under both `.bestFirst` and `.breadthFirst` because bound pruning drops both children of the
  kept representative at depth 2 while the pruned sibling has a strictly unpruned depth-3 child in
  $F^{\mathrm{full}}_3$ (`i_eps_literal_counterexample`). The repaired theorem
  `exists_simProf_shadow_along_opt` tracks an optimal schedule's path and yields the alternative
  `LUB ≤ optMakespan + ε` (or active queue bound `LLB ≤ optMakespan + ε`), which suffices cleanly
  for Theorem 3.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Section 1: Theorem 3 Node-Count Complexity Bound -/

private lemma two_le_gridCardBound {n m : ℕ} [NeZero n] [NeZero m] {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ≤ gridCardBound n m ε := by
  rw [gridCardBound_def]
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le (n := n)
  have hsq : 4 * ε ≤ (1 + ε) ^ 2 := by nlinarith [sq_nonneg (1 - ε)]
  have hbase : (2 : ℝ) ≤ 3 * (n : ℝ) * (1 + ε) ^ 2 / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hm : 1 ≤ m := NeZero.one_le
  have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ (3 * (n : ℝ) * (1 + ε) ^ 2 / ε) ^ m := by
    calc (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hm
      _ ≤ (3 * (n : ℝ) * (1 + ε) ^ 2 / ε) ^ m :=
          pow_le_pow_left₀ (by norm_num) hbase m
  simpa using hpow

/-- Theorem 3 (node-count bound): for any `strategy`, uniform instance `(p, s)`
with `n ≥ 1`, `m ≥ 1`, and accuracy `ε > 0`, `simProfBBWith` processes at most
`n * gridCardBound n m ε` nodes. -/
theorem simProfBBWith_processedNodes_le (strategy : SelectionStrategy) {n m : ℕ}
    [NeZero n] [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((simProfBBWith strategy p s ε).processedNodes : ℝ) ≤ (n : ℝ) * gridCardBound n m ε := by
  let P' := scaledUniformProc p s
  have hP' : ∀ j i, 0 ≤ P' j i := scaledUniformProc_nonneg p s
  obtain ⟨K, hrun, _, hinv, _⟩ := runSimProfLoop_iter_spec strategy hP' p hε.le
    (initSimBBState P' p) (initSimBBState_inv P' p ε)
  set final := (simProfStep strategy P' p ε)^[K] (initSimBBState P' p)
  have hproc : (simProfBBWith strategy p s ε).processedNodes = 1 + final.expanded.length := by
    rw [simProfBBWith_processedNodes]; change (runSimProfLoop strategy P' p ε
      (initSimBBState P' p)).processedNodes = _; rw [hrun]; exact hinv.processed_eq
  rw [hproc]
  have hexp_le : final.expanded.length ≤ ∑ d ∈ range n, (final.seen d).length := by
    classical
    have hsub : final.expanded.toFinset ⊆
        (range n).biUnion (fun d => (final.seen d).toFinset) := by
      intro v hv
      have hv_e : v ∈ final.expanded := List.mem_toFinset.mp hv
      have hv_seen : v ∈ final.seen v.fixedList.length :=
        hinv.mem_seen_of_queue_or_expanded v (List.mem_append_right _ hv_e)
      have hlt : v.fixedList.length < n := by
        by_contra hge; push Not at hge
        have hpos : 1 ≤ v.fixedList.length := lt_of_lt_of_le (NeZero.pos n) hge
        rw [hinv.seen_ge_n _ hpos hge] at hv_seen; simp at hv_seen
      exact mem_biUnion.mpr ⟨v.fixedList.length, mem_range.mpr hlt, List.mem_toFinset.mpr hv_seen⟩
    calc final.expanded.length = final.expanded.toFinset.card :=
          (List.toFinset_card_of_nodup hinv.expanded_nodup).symm
      _ ≤ ((range n).biUnion (fun d => (final.seen d).toFinset)).card := card_le_card hsub
      _ ≤ ∑ d ∈ range n, (final.seen d).toFinset.card := card_biUnion_le
      _ ≤ ∑ d ∈ range n, (final.seen d).length := sum_le_sum fun d _ => List.toFinset_card_le _
  have hsplit : ∑ d ∈ range n, (final.seen d).length =
      1 + ∑ d ∈ Ico 1 n, (final.seen d).length := by
    have h0 : (0 : ℕ) ∈ range n := mem_range.mpr (NeZero.pos n)
    rw [← add_sum_erase _ _ h0, hinv.seen_zero, List.length_singleton]
    congr 1; apply sum_congr _ fun _ _ => rfl
    ext d; simp only [mem_erase, mem_range, mem_Ico]; omega
  have hbound_d : ∀ d ∈ Ico 1 n, ((final.seen d).length : ℝ) ≤ gridCardBound n m ε := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Ico.mp hd).1
    have hlen : (final.seen d).length = ((final.seen d).map SimNode.overhead).length := by simp
    rw [hlen]
    refine length_pairwise_not_simProfile_le (NeZero.one_le (n := n)) hε _ ?_ ?_
    · intro u hu i
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact ⟨hinv.seen_nonneg hP' d hw i, hinv.seen_box d hd1 w hw i⟩
    · exact List.pairwise_map.mpr (hinv.seen_pairwise d hd1)
  have hsum_real : (∑ d ∈ Ico 1 n, ((final.seen d).length : ℝ)) ≤
      ((n - 1 : ℕ) : ℝ) * gridCardBound n m ε := by
    calc (∑ d ∈ Ico 1 n, ((final.seen d).length : ℝ))
        ≤ ∑ _d ∈ Ico 1 n, gridCardBound n m ε := sum_le_sum hbound_d
      _ = ((Ico 1 n).card : ℝ) * gridCardBound n m ε := by rw [sum_const, nsmul_eq_mul]
      _ = ((n - 1 : ℕ) : ℝ) * gridCardBound n m ε := by rw [Nat.card_Ico]
  have hnat_cast : ((1 + final.expanded.length : ℕ) : ℝ) ≤
      2 + ∑ d ∈ Ico 1 n, ((final.seen d).length : ℝ) := by
    have hle : 1 + final.expanded.length ≤ 2 + ∑ d ∈ Ico 1 n, (final.seen d).length := by omega
    exact_mod_cast hle
  have hB2 : (2 : ℝ) ≤ gridCardBound n m ε := two_le_gridCardBound hε
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (NeZero.one_le (n := n))
  have hcomb : ((n - 1 : ℕ) : ℝ) * gridCardBound n m ε + gridCardBound n m ε =
      (n : ℝ) * gridCardBound n m ε := by rw [← add_one_mul, hn1]
  linarith [hnat_cast, hsum_real, hB2, hcomb]

/-- Theorem 3 (node-count bound for best-first `simProfBB`). -/
theorem simProfBB_processedNodes_le {n m : ℕ} [NeZero n] [NeZero m]
    (p : Fin n → ℕ) (s : Fin m → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((simProfBB p s ε).processedNodes : ℝ) ≤ (n : ℝ) * gridCardBound n m ε := by
  rw [simProfBB_processedNodes]; exact simProfBBWith_processedNodes_le .bestFirst p s hε

/-! ### Section 3: Repaired Lemma 7 (Shadow Along an Optimal Schedule) -/

private lemma pathRealOverhead_eq_sum_fixed' {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup)
    {σ : Schedule n m} (hcons : ConsistentWith σ l) (i : Fin m) :
    pathRealOverhead P l i = ∑ j ∈ fixedJobSet l, if σ j = i then P j i else 0 := by
  induction l with
  | nil => simp [fixedJobSet_nil]
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hq_nf : q.1 ∉ fixedJobSet rest := by simpa [fixedJobSet_def] using hnodup.1
    have ih' := ih hnodup.2 fun q' hq' => hcons q' (List.mem_cons_of_mem _ hq')
    rw [pathRealOverhead_cons, fixedJobSet_cons, sum_insert hq_nf, add_comm, ih',
      hcons q List.mem_cons_self]
    congr 1; by_cases h : i = q.2 <;> simp [h, Ne.symm]

private lemma pathRealOverhead_le_makespan {n m : ℕ} {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {l : List (Fin n × Fin m)} (hnodup : (l.map Prod.fst).Nodup)
    {σ : Schedule n m} (hcons : ConsistentWith σ l) (i : Fin m) :
    pathRealOverhead P l i ≤ makespan P 0 σ := by
  have hsum_le : pathRealOverhead P l i ≤ machineLoad P 0 σ i := by
    rw [pathRealOverhead_eq_sum_fixed' P l hnodup hcons i, machineLoad_def, Pi.zero_apply, zero_add]
    exact sum_le_univ_sum_of_nonneg fun j => by split_ifs <;> [exact hP j i; exact le_rfl]
  exact hsum_le.trans (machineLoad_le_makespan P 0 σ i)

/-- Repaired Lemma 7: along any `K`-step trajectory of `simProfStep` from
`initSimBBState P p` on an instance with `optMakespan P 0 ≤ 2`, if `σ_opt` is an optimal schedule,
then for every depth `i ≤ n`, either `final.lub ≤ optMakespan P 0 + ε`, or the active queue is
nonempty with `final.llb ≤ optMakespan P 0 + ε`, or `i < n` and there is an expanded node
`w ∈ final.seen i` whose profile is `(i * ε)`-similar to the depth-`i` optimal prefix. -/
theorem exists_simProf_shadow_along_opt (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hopt : optMakespan P 0 ≤ 2) {σ_opt : Schedule n m}
    (hσ_opt : makespan P 0 σ_opt = optMakespan P 0) {K : ℕ}
    (hsteps : ∀ t < K, SimBBInv P p ε ((simProfStep strategy P p ε)^[t] (initSimBBState P p)) ∧
      ((simProfStep strategy P p ε)^[t] (initSimBBState P p)).queue ≠ [])
    (hinv : SimBBInv P p ε ((simProfStep strategy P p ε)^[K] (initSimBBState P p))) :
    let final := (simProfStep strategy P p ε)^[K] (initSimBBState P p)
    ∀ i ≤ n, final.lub ≤ optMakespan P 0 + ε ∨
      (final.queue ≠ [] ∧ final.llb ≤ optMakespan P 0 + ε) ∨
      (i < n ∧ ∃ w ∈ final.seen i, w ∈ final.expanded ∧ SimProfile n ((i : ℝ) * ε) w.overhead
        (pathRealOverhead P (prefixByLongest p σ_opt i))) := by
  intro final i hi
  induction i with
  | zero =>
    have hroot_seen : mkSimNode P p [] ∈ final.seen 0 := by
      rw [hinv.seen_zero]; exact List.mem_cons_self
    rcases hinv.seen_subset 0 _ hroot_seen with hq | he
    · refine Or.inr (Or.inl ⟨List.ne_nil_of_mem hq, ?_⟩)
      have hlb_le : (mkSimNode P p []).lb ≤ optMakespan P 0 := by
        rw [mkSimNode_lb, ← hσ_opt]
        exact partialRealLB_le_of_consistent hP [] List.nodup_nil (fun _ h => by simp at h)
      linarith [hinv.llb_le _ hq]
    · by_cases hn0 : 0 < n
      · refine Or.inr (Or.inr ⟨hn0, mkSimNode P p [], hroot_seen, he, ?_⟩)
        rw [Nat.cast_zero, zero_mul, mkSimNode_overhead, prefixByLongest_zero]
        exact simProfile_refl n le_rfl _
      · have hn_eq : n = 0 := by omega
        subst hn_eq
        refine Or.inl ?_
        have hroot_eq : (mkSimNode P p []).ub = (mkSimNode P p []).lb :=
          mkSimNode_ub_eq_lb_of_fixed_univ hP p [] List.nodup_nil (by ext j; exact Fin.elim0 j)
        have hlb_le : (mkSimNode P p []).lb ≤ optMakespan P 0 := by
          rw [mkSimNode_lb, ← hσ_opt]
          exact partialRealLB_le_of_consistent hP [] List.nodup_nil (fun _ h => by simp at h)
        have hlub_le : final.lub ≤ (initSimBBState P p).lub :=
          iter_simProfStep_lub_antitone strategy P p ε (initSimBBState P p) (Nat.zero_le K)
        rw [initSimBBState_lub, hroot_eq] at hlub_le
        linarith
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) with hlub | hq | ⟨hi_lt, w, hw_seen, hw_exp, hsim_w⟩
    · exact Or.inl hlub
    · exact Or.inr (Or.inl hq)
    · obtain ⟨t, htK, rest, hpop⟩ := exists_step_popped_of_mem_expanded strategy P p ε hw_exp
      set st := (simProfStep strategy P p ε)^[t] (initSimBBState P p)
      set st' := (simProfStep strategy P p ε)^[t + 1] (initSimBBState P p)
      have hw_tree : IsSimTreeNode P p w := hinv.expanded_tree w hw_exp
      have hw_depth : w.fixedList.length = i := hinv.seen_depth i w hw_seen
      have hw_fixed : fixedJobSet w.fixedList = fixedJobsAtDepth p i := by
        have h1 := hw_tree.fixedJobs_eq
        rw [hw_tree.eq_mkSimNode, mkSimNode_fixedJobs, mkSimNode_fixedList, hw_depth] at h1
        exact h1
      obtain ⟨hplen, hpnd, hpcons⟩ := prefixByLongest_spec p σ_opt (Nat.le_of_succ_le hi)
      have hcard_p : (fixedJobsAtDepth p i).card = i := by
        rw [← fixedJobSet_prefixByLongest p σ_opt i, fixedJobSet_def,
          List.toFinset_card_of_nodup hpnd, List.length_map, hplen]
      have hne_univ : fixedJobsAtDepth p i ≠ univ := fun hu => by
        rw [hu, card_univ, Fintype.card_fin] at hcard_p; omega
      obtain ⟨jStar, hjStar⟩ := Option.ne_none_iff_exists'.mp
        (mt (longestUnfixedJob?_eq_none_iff p _).mp hne_univ)
      have hw_br : w.branchJob? = some jStar := by
        rw [hw_tree.eq_mkSimNode, mkSimNode_branchJob?, hw_fixed, hjStar]
      let u : SimNode n m := mkSimNode P p ((jStar, σ_opt jStar) :: w.fixedList)
      have hu_ch : u ∈ expandSimChildren P p w := by
        rw [expandSimChildren_def, hw_br]
        exact List.mem_map.mpr ⟨σ_opt jStar, List.mem_finRange _, rfl⟩
      have hpref_succ : prefixByLongest p σ_opt (i + 1) =
          (jStar, σ_opt jStar) :: prefixByLongest p σ_opt i := by
        rw [prefixByLongest_succ]; dsimp only
        rw [fixedJobSet_prefixByLongest, hjStar]
      have hu_sim : SimProfile n ((i : ℝ) * ε) u.overhead
          (pathRealOverhead P (prefixByLongest p σ_opt (i + 1))) := by
        rw [mkSimNode_overhead, hpref_succ]
        have h1 : pathRealOverhead P ((jStar, σ_opt jStar) :: w.fixedList) =
            fun k => w.overhead k + (if k = σ_opt jStar then P jStar (σ_opt jStar) else 0) := by
          ext k
          rw [pathRealOverhead_cons, hw_tree.eq_mkSimNode, mkSimNode_overhead, mkSimNode_fixedList]
        have h2 : pathRealOverhead P ((jStar, σ_opt jStar) :: prefixByLongest p σ_opt i) =
            fun k => pathRealOverhead P (prefixByLongest p σ_opt i) k +
              (if k = σ_opt jStar then P jStar (σ_opt jStar) else 0) := by
          ext k; rw [pathRealOverhead_cons]
        rw [h1, h2]
        exact simProfile_add _ hsim_w
      have hu_box : ∀ k : Fin m, u.overhead k ≤ 2 * (1 + ε) ^ 2 := by
        intro k
        obtain ⟨_, hpnd1, hpcons1⟩ := prefixByLongest_spec p σ_opt hi
        have hov_le : pathRealOverhead P (prefixByLongest p σ_opt (i + 1)) k ≤ 2 :=
          (pathRealOverhead_le_makespan hP hpnd1 hpcons1 k).trans (hσ_opt.le.trans hopt)
        have hdiff : |u.overhead k - pathRealOverhead P (prefixByLongest p σ_opt (i + 1)) k| ≤
            (i : ℝ) * ε / (n : ℝ) := (simProfile_iff _ _ _ _).mp hu_sim k
        have hfrac : (i : ℝ) * ε / (n : ℝ) ≤ ε := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [div_le_iff₀ hn_pos]
          have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hi
          nlinarith
        have habs_le : u.overhead k - pathRealOverhead P (prefixByLongest p σ_opt (i + 1)) k ≤
            (i : ℝ) * ε / (n : ℝ) := (le_abs_self _).trans hdiff
        nlinarith [sq_nonneg ε]
      have hu_lb : u.lb ≤ optMakespan P 0 + (i : ℝ) * ε / (n : ℝ) := by
        obtain ⟨_, hpnd1, hpcons1⟩ := prefixByLongest_spec p σ_opt hi
        have hfix_u : fixedJobSet ((jStar, σ_opt jStar) :: w.fixedList) =
            fixedJobSet (prefixByLongest p σ_opt (i + 1)) := by
          rw [fixedJobSet_cons, hw_fixed, fixedJobSet_prefixByLongest, fixedJobsAtDepth_succ,
            hjStar]
        have hlb_opt : partialRealLB
            (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1))))
            (pathRealOverhead P (prefixByLongest p σ_opt (i + 1))) ≤ optMakespan P 0 := by
          rw [← hσ_opt]
          exact partialRealLB_le_of_consistent hP _ hpnd1 hpcons1
        have hlip := abs_partialRealLB_sub_le_of_simProfile
          (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1)))) hu_sim
        rw [mkSimNode_overhead] at hlip
        rw [mkSimNode_lb, hfix_u]
        have hsub : partialRealLB
            (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1))))
            (pathRealOverhead P ((jStar, σ_opt jStar) :: w.fixedList)) -
            partialRealLB
            (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1))))
            (pathRealOverhead P (prefixByLongest p σ_opt (i + 1))) ≤ (i : ℝ) * ε / (n : ℝ) :=
          (le_abs_self _).trans hlip
        linarith
      have hstep_eq : st' = simProfStep strategy P p ε st := Function.iterate_succ_apply' _ t _
      set ch := expandSimChildren P p w
      set lub' := (updateBestSimUB st.lub st.bestSched ch).1
      set unp := (filterSimChildren ε lub' ch (st.seen (i + 1))).1
      set seen' := (filterSimChildren ε lub' ch (st.seen (i + 1))).2
      have hst'_lub : st'.lub = lub' := by
        rw [hstep_eq, simProfStep_def, hpop]
      have hst'_seen : st'.seen (i + 1) = seen' := by
        rw [hstep_eq, simProfStep_def, hpop]; dsimp only
        rw [hw_depth, ite_eq_left_iff.mpr fun h => absurd rfl h]
      have hf_spec := filterSimChildren_spec ε lub' ch (st.seen (i + 1))
      rcases hf_spec.2.2.2.2.2.2.2 u hu_ch with
        hu_unp | hlub_le | ⟨k, hk_gt⟩ | ⟨u', hu'_seen, hu'_sim⟩
      · -- u itself entered unpruned ⊆ seen'
        have hu_s' : u ∈ st'.seen (i + 1) := by rw [hst'_seen]; exact hf_spec.2.2.2.1 u hu_unp
        have hu_final : u ∈ final.seen (i + 1) :=
          iter_simProfStep_seen_mono strategy P p ε (initSimBBState P p) (Nat.succ_le_of_lt htK)
            (i + 1) hu_s'
        rcases hinv.seen_subset (i + 1) u hu_final with hu_q | hu_e
        · refine Or.inr (Or.inl ⟨List.ne_nil_of_mem hu_q, ?_⟩)
          have hfrac : (i : ℝ) * ε / (n : ℝ) ≤ ε := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [div_le_iff₀ hn_pos]
            have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hi
            nlinarith
          linarith [hinv.llb_le u hu_q]
        · have hlt1 : i + 1 < n := by
            by_contra hge; push Not at hge
            rw [hinv.seen_ge_n (i + 1) (Nat.succ_pos i) hge] at hu_final; simp at hu_final
          refine Or.inr (Or.inr ⟨hlt1, u, hu_final, hu_e, ?_⟩)
          have hle_eps : (i : ℝ) * ε ≤ ((i + 1 : ℕ) : ℝ) * ε := by
            push_cast; nlinarith
          exact simProfile_mono hle_eps hu_sim
      · -- lub' ≤ u.lb, so final.lub ≤ lub' ≤ optMakespan P 0 + ε
        have hfin_lub : final.lub ≤ lub' := by
          rw [← hst'_lub]
          exact iter_simProfStep_lub_antitone strategy P p ε (initSimBBState P p)
            (Nat.succ_le_of_lt htK)
        have hfrac : (i : ℝ) * ε / (n : ℝ) ≤ ε := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [div_le_iff₀ hn_pos]
          have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hi
          nlinarith
        exact Or.inl (by linarith)
      · exact absurd (hu_box k) (not_le_of_gt hk_gt)
      · -- u' ∈ seen' is ε-similar to u
        have hu'_s' : u' ∈ st'.seen (i + 1) := by rw [hst'_seen]; exact hu'_seen
        have hu'_final : u' ∈ final.seen (i + 1) :=
          iter_simProfStep_seen_mono strategy P p ε (initSimBBState P p) (Nat.succ_le_of_lt htK)
            (i + 1) hu'_s'
        have hu'_sim_opt : SimProfile n (((i + 1 : ℕ) : ℝ) * ε) u'.overhead
            (pathRealOverhead P (prefixByLongest p σ_opt (i + 1))) := by
          have h1 := simProfile_trans_add hu'_sim hu_sim
          have hcoeff : ε + (i : ℝ) * ε = ((i + 1 : ℕ) : ℝ) * ε := by push_cast; ring
          rwa [hcoeff] at h1
        rcases hinv.seen_subset (i + 1) u' hu'_final with hu'_q | hu'_e
        · refine Or.inr (Or.inl ⟨List.ne_nil_of_mem hu'_q, ?_⟩)
          have hu'_tree : IsSimTreeNode P p u' := hinv.queue_tree u' hu'_q
          have hu'_depth : u'.fixedList.length = i + 1 := hinv.seen_depth (i + 1) u' hu'_final
          have hu'_fixed : fixedJobSet u'.fixedList = fixedJobsAtDepth p (i + 1) := by
            have h1 := hu'_tree.fixedJobs_eq
            rw [hu'_tree.eq_mkSimNode, mkSimNode_fixedJobs, mkSimNode_fixedList, hu'_depth] at h1
            exact h1
          obtain ⟨_, hpnd1, hpcons1⟩ := prefixByLongest_spec p σ_opt hi
          have hlb_opt : partialRealLB
              (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1))))
              (pathRealOverhead P (prefixByLongest p σ_opt (i + 1))) ≤ optMakespan P 0 := by
            rw [← hσ_opt]; exact partialRealLB_le_of_consistent hP _ hpnd1 hpcons1
          have hlip := abs_partialRealLB_sub_le_of_simProfile
            (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1)))) hu'_sim_opt
          have hu'_lb_eq : u'.lb = partialRealLB
              (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1)))) u'.overhead := by
            rw [hu'_tree.eq_mkSimNode, mkSimNode_lb, mkSimNode_overhead, hu'_fixed,
              fixedJobSet_prefixByLongest]
          have hsub : u'.lb - partialRealLB
              (subProcMatrix P (fixedJobSet (prefixByLongest p σ_opt (i + 1))))
              (pathRealOverhead P (prefixByLongest p σ_opt (i + 1))) ≤
              ((i + 1 : ℕ) : ℝ) * ε / (n : ℝ) := by
            rw [hu'_lb_eq]; exact (le_abs_self _).trans hlip
          have hfrac : ((i + 1 : ℕ) : ℝ) * ε / (n : ℝ) ≤ ε := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [div_le_iff₀ hn_pos]
            have hin : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
            nlinarith
          linarith [hinv.llb_le u' hu'_q]
        · have hlt1 : i + 1 < n := by
            by_contra hge; push Not at hge
            rw [hinv.seen_ge_n (i + 1) (Nat.succ_pos i) hge] at hu'_final; simp at hu'_final
          exact Or.inr (Or.inr ⟨hlt1, u', hu'_final, hu'_e, hu'_sim_opt⟩)

/-- Repaired Lemma 7 corollary for the unstopped search tree `runSimProfUnstopped`: since the
final queue is empty, at every depth `i ≤ n`, either `final.lub ≤ optMakespan P 0 + ε` or
`i < n` and `final.seen i` contains an `(i * ε)`-similar shadow of the optimal prefix. -/
theorem exists_simProf_unstopped_shadow (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hopt : optMakespan P 0 ≤ 2) {σ_opt : Schedule n m}
    (hσ_opt : makespan P 0 σ_opt = optMakespan P 0) :
    let final := runSimProfUnstopped strategy P p ε (initSimBBState P p)
    ∀ i ≤ n, final.lub ≤ optMakespan P 0 + ε ∨
      (i < n ∧ ∃ w ∈ final.seen i, SimProfile n ((i : ℝ) * ε) w.overhead
        (pathRealOverhead P (prefixByLongest p σ_opt i))) := by
  obtain ⟨K, hrun, hsteps, hinv, hq_nil⟩ := runSimProfUnstopped_iter_spec strategy hP p hε.le
    (initSimBBState P p) (initSimBBState_inv P p ε)
  intro final i hi
  have hsh := exists_simProf_shadow_along_opt strategy hP p hε hopt hσ_opt hsteps hinv i hi
  change final = _ at *
  rcases hsh with hlub | ⟨hne, _⟩ | ⟨hlt, w, hw_s, _, hsim⟩
  · exact Or.inl (by rw [hrun]; exact hlub)
  · exact absurd hq_nil hne
  · exact Or.inr ⟨hlt, w, by rw [hrun]; exact hw_s, hsim⟩

/-! ### Section 4: Theorem 3 Approximation Guarantee -/

/-- Theorem 3 (approximation guarantee): for any `strategy`, uniform instance
`(p, s)`, and accuracy `ε > 0`, the schedule returned by `simProfBBWith` achieves makespan at
most `(1 + ε) ^ 2 * optMakespan P 0` on `P := uniformMatrix (p : Fin n → ℝ) (s : Fin m → ℝ)`. -/
theorem simProfBBWith_approx (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (s : Fin m → ℕ) {ε : ℝ} (hε : 0 < ε) :
    let P := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
    makespan P 0 (simProfBBWith strategy p s ε).schedule ≤ (1 + ε) ^ 2 * optMakespan P 0 := by
  intro P
  let P' := scaledUniformProc p s
  have hP' : ∀ j i, 0 ≤ P' j i := scaledUniformProc_nonneg p s
  obtain ⟨K, hrun, hsteps, hinv, hstop⟩ := runSimProfLoop_iter_spec strategy hP' p hε.le
    (initSimBBState P' p) (initSimBBState_inv P' p ε)
  set final := (simProfStep strategy P' p ε)^[K] (initSimBBState P' p)
  have hsched : (simProfBBWith strategy p s ε).schedule = final.bestSched := by
    rw [simProfBBWith_schedule]; change (runSimProfLoop strategy P' p ε
      (initSimBBState P' p)).bestSched = _; rw [hrun]
  rw [hsched]
  by_cases hT : 0 < partialRealLB P 0
  · obtain ⟨_, hopt_ge1, hopt_le2⟩ := scaledUniformProc_pos_bounds p s hT
    obtain ⟨σ_opt, hσ_opt⟩ := exists_optSchedule P' 0
    have hsh := exists_simProf_shadow_along_opt strategy hP' p hε hopt_le2 hσ_opt
      (fun t ht => ⟨(hsteps t ht).1, (hsteps t ht).2.1⟩) hinv n le_rfl
    have hfin_lub_le : final.lub ≤ (1 + ε) ^ 2 * optMakespan P' 0 := by
      rcases hsh with hlub | ⟨hne, hllb⟩ | ⟨hlt, _⟩
      · have h1 : ε ≤ ε * optMakespan P' 0 := le_mul_of_one_le_right hε.le hopt_ge1
        have h2 : 0 ≤ ε ^ 2 * optMakespan P' 0 := by positivity
        have hstep : optMakespan P' 0 + ε ≤ (1 + ε) ^ 2 * optMakespan P' 0 := by nlinarith
        exact hlub.trans hstep
      · rcases hstop with hnil | hgap
        · exact absurd hnil hne
        · have hstep1 : final.lub ≤ (1 + ε) * (optMakespan P' 0 + ε) :=
            hgap.trans (mul_le_mul_of_nonneg_left hllb (by linarith))
          have hstep2 : optMakespan P' 0 + ε ≤ (1 + ε) * optMakespan P' 0 := by nlinarith
          calc final.lub ≤ (1 + ε) * (optMakespan P' 0 + ε) := hstep1
            _ ≤ (1 + ε) * ((1 + ε) * optMakespan P' 0) :=
                mul_le_mul_of_nonneg_left hstep2 (by linarith)
            _ = (1 + ε) ^ 2 * optMakespan P' 0 := by ring
      · exact absurd hlt (lt_irrefl n)
    have hP'_eq : P' = fun j i => P j i / partialRealLB P 0 := by
      dsimp only [P']; rw [scaledUniformProc_def]; dsimp only
      exact ite_eq_left_iff.mpr fun h => absurd hT h
    have hP'_symm : (fun j i => P j i / partialRealLB P 0) = P' := hP'_eq.symm
    have hz : (fun i : Fin m => (0 : Fin m → ℝ) i / partialRealLB P 0) = 0 :=
      funext fun _ => zero_div _
    have hmk_div : makespan P' 0 final.bestSched =
        makespan P 0 final.bestSched / partialRealLB P 0 := by
      have h1 := makespan_div_pos P 0 hT final.bestSched
      rwa [hP'_symm, hz] at h1
    have hopt_div : optMakespan P' 0 = optMakespan P 0 / partialRealLB P 0 := by
      have h1 := optMakespan_div_pos P 0 hT
      rwa [hP'_symm, hz] at h1
    rw [hinv.lub_eq_makespan, hmk_div, hopt_div] at hfin_lub_le
    have hmul := mul_le_mul_of_nonneg_right hfin_lub_le hT.le
    rw [div_mul_cancel₀ _ hT.ne', mul_assoc, div_mul_cancel₀ _ hT.ne'] at hmul
    exact hmul
  · obtain ⟨hT0, hopt0, hP'_eq⟩ := scaledUniformProc_zero_bounds p s hT
    have hP'_eq' : P' = P := hP'_eq
    have hlub_le : final.lub ≤ (initSimBBState P' p).lub :=
      iter_simProfStep_lub_antitone strategy P' p ε (initSimBBState P' p) (Nat.zero_le K)
    have hroot_ub : (initSimBBState P' p).lub ≤ 2 * (mkSimNode P' p []).lb := by
      rw [initSimBBState_lub]
      exact mkSimNode_ub_le_two_mul_lb hP' p [] List.nodup_nil
    have hroot_lb : (mkSimNode P' p []).lb = 0 := by
      rw [mkSimNode_lb, fixedJobSet_nil, pathRealOverhead_nil]
      have hsub : subProcMatrix P' ∅ = P := by
        rw [hP'_eq']; ext j i; rw [subProcMatrix_apply]; simp
      rw [hsub, hT0]
    have hmk_eq : makespan P 0 final.bestSched = final.lub := by
      calc makespan P 0 final.bestSched = makespan P' 0 final.bestSched := by rw [hP'_eq']
        _ = final.lub := hinv.lub_eq_makespan.symm
    rw [hmk_eq, hopt0]; linarith

/-- Theorem 3 (approximation guarantee for best-first `simProfBB`). -/
theorem simProfBB_approx {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    let P := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
    makespan P 0 (simProfBB p s ε).schedule ≤ (1 + ε) ^ 2 * optMakespan P 0 := by
  rw [simProfBB_schedule]
  exact simProfBBWith_approx .bestFirst p s hε

/-- Theorem 3 (approximation guarantee on exact integer uniform matrix
`castProc (uniformNatProc p s)` when `s i > 0` and `s i ∣ p j`). -/
theorem simProfBB_approx_nat {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ)
    (hs : ∀ i, 0 < s i) (hdiv : ∀ j i, s i ∣ p j) {ε : ℝ} (hε : 0 < ε) :
    makespan (castProc (uniformNatProc p s)) 0 (simProfBB p s ε).schedule ≤
      (1 + ε) ^ 2 * optMakespan (castProc (uniformNatProc p s)) 0 := by
  rw [← uniformMatrix_nat_eq_castProc p s hs hdiv]
  exact simProfBB_approx p s hε

/-! ### Section 5: Unrelated-Machine Pivot Counterexample and Different-Fixed-Jobs Example -/

private def unrelCounterP : Fin 4 → Fin 3 → ℕ :=
  ![![5, 5, 5], ![1, 3, 3], ![1, 3, 3], ![2, 2, 2]]

private def unrelBranchT (i₀ : Fin 3) : Fin 3 → ℕ :=
  fun i => if i = i₀ then 5 else 0

private noncomputable def unrelWitnessX : Fin 3 → Fin 4 → Fin 3 → ℝ
  | 0 => ![![1, 0, 0], ![0, 1, 0], ![0, 2 / 3, 1 / 3], ![0, 0, 1]]
  | 1 => ![![1, 0, 0], ![0, 0, 1], ![1 / 3, 0, 2 / 3], ![1, 0, 0]]
  | 2 => ![![1, 0, 0], ![0, 1, 0], ![1 / 3, 2 / 3, 0], ![1, 0, 0]]

private lemma cex_eq_of_zero_one {a b x₁ x₂ f : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx1_0 : 0 ≤ x₁) (hx1_1 : x₁ ≤ 1) (hx2_0 : 0 ≤ x₂) (hx2_1 : x₂ ≤ 1)
    (hcomb : a * x₁ + b * x₂ = f) (hf : f = 0 ∨ f = 1) : x₁ = f ∧ x₂ = f := by
  rcases hf with rfl | rfl <;> constructor <;> nlinarith

private lemma cex_eq_of_le_val {a b x₁ x₂ v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx1 : x₁ ≤ v) (hx2 : x₂ ≤ v) (hcomb : a * x₁ + b * x₂ = v) : x₁ = v ∧ x₂ = v := by
  have h1 : a * x₁ ≤ a * v := mul_le_mul_of_nonneg_left hx1 ha.le
  have h2 : b * x₂ ≤ b * v := mul_le_mul_of_nonneg_left hx2 hb.le
  have hv : a * v + b * v = v := by linear_combination v * hab
  exact ⟨mul_left_cancel₀ ha.ne' (by linarith), mul_left_cancel₀ hb.ne' (by linarith)⟩

private lemma subProcTime_unrel_eq (j : Fin 4) (i : Fin 3) :
    subProcTime unrelCounterP {0} j i =
      ![![0, 0, 0], ![1, 3, 3], ![1, 3, 3], ![2, 2, 2]] j i := by
  rw [subProcTime_def]; fin_cases j <;> fin_cases i <;> decide

private lemma unrelQ_eval (j : Fin 4) (i : Fin 3) :
    castProc (subProcTime unrelCounterP {0}) j i =
      ![![0, 0, 0], ![1, 3, 3], ![1, 3, 3], ![2, 2, 2]] j i := by
  have h1 : castProc (subProcTime unrelCounterP {0}) j i =
      ((subProcTime unrelCounterP {0} j i : ℕ) : ℝ) := rfl
  rw [h1, subProcTime_unrel_eq]
  fin_cases j <;> fin_cases i <;> norm_num

private lemma unrelT_eval (i₀ i : Fin 3) :
    castOverhead (unrelBranchT i₀) i = if i = i₀ then (5 : ℝ) else 0 := by
  change ((unrelBranchT i₀ i : ℕ) : ℝ) = _
  dsimp only [unrelBranchT]; split_ifs <;> simp

private lemma eq_of_coords_4x3 {x y : Fin 4 → Fin 3 → ℝ}
    (h00 : x 0 0 = y 0 0) (h01 : x 0 1 = y 0 1) (h02 : x 0 2 = y 0 2)
    (h10 : x 1 0 = y 1 0) (h11 : x 1 1 = y 1 1) (h12 : x 1 2 = y 1 2)
    (h20 : x 2 0 = y 2 0) (h21 : x 2 1 = y 2 1) (h22 : x 2 2 = y 2 2)
    (h30 : x 3 0 = y 3 0) (h31 : x 3 1 = y 3 1) (h32 : x 3 2 = y 3 2) : x = y := by
  ext j i; fin_cases j <;> fin_cases i <;> assumption

private lemma unrelWitnessX_mem_extreme (i₀ : Fin 3) :
    unrelWitnessX i₀ ∈ Set.extremePoints ℝ
      (partialLPMS (castProc (subProcTime unrelCounterP {0}))
        (castOverhead (unrelBranchT i₀)) 5) := by
  let Q := castProc (subProcTime unrelCounterP {0})
  let t := castOverhead (unrelBranchT i₀)
  let x := unrelWitnessX i₀
  have hx_mem : x ∈ partialLPMS Q t 5 := by
    refine mem_partialLPMS.mpr ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
    · fin_cases i₀ <;> fin_cases j <;> fin_cases i <;> norm_num [x, unrelWitnessX]
    · exfalso; dsimp only [Q] at hgt; rw [unrelQ_eval] at hgt
      fin_cases j <;> fin_cases i <;> norm_num at hgt
    · fin_cases i₀ <;> fin_cases j <;>
        simp [x, unrelWitnessX, Fin.sum_univ_three] <;> norm_num
    · fin_cases i₀ <;> fin_cases i <;>
        simp [Fin.sum_univ_four, t, Q, unrelT_eval, unrelQ_eval, x, unrelWitnessX] <;> norm_num
  refine mem_extremePoints.mpr ⟨hx_mem, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
  have hx₁m := mem_partialLPMS.mp hx₁
  have hx₂m := mem_partialLPMS.mp hx₂
  have hc : ∀ j i, a * x₁ j i + b * x₂ j i = x j i := fun j i =>
    congr_fun (congr_fun hcomb j) i
  have h01 : ∀ j i, x j i = 0 ∨ x j i = 1 → x₁ j i = x j i ∧ x₂ j i = x j i := fun j i h =>
    cex_eq_of_zero_one ha hb hab (hx₁m.1 j i) (le_one_of_mem_partialLPMS hx₁ j i)
      (hx₂m.1 j i) (le_one_of_mem_partialLPMS hx₂ j i) (hc j i) h
  have hrow1 : ∀ j, x₁ j 0 + x₁ j 1 + x₁ j 2 = 1 := fun j => by
    simpa [Fin.sum_univ_three] using hx₁m.2.2.1 j
  have hrow2 : ∀ j, x₂ j 0 + x₂ j 1 + x₂ j 2 = 1 := fun j => by
    simpa [Fin.sum_univ_three] using hx₂m.2.2.1 j
  have hm1 : ∀ i, (if i = i₀ then (5 : ℝ) else 0) +
      (Q 0 i * x₁ 0 i + Q 1 i * x₁ 1 i + Q 2 i * x₁ 2 i + Q 3 i * x₁ 3 i) ≤ 5 := fun i => by
    simpa [t, unrelT_eval, Fin.sum_univ_four] using hx₁m.2.2.2 i
  have hm2 : ∀ i, (if i = i₀ then (5 : ℝ) else 0) +
      (Q 0 i * x₂ 0 i + Q 1 i * x₂ 1 i + Q 2 i * x₂ 2 i + Q 3 i * x₂ 3 i) ≤ 5 := fun i => by
    simpa [t, unrelT_eval, Fin.sum_univ_four] using hx₂m.2.2.2 i
  have hQ0 : ∀ i, Q 0 i = 0 := fun i => by
    dsimp only [Q]; fin_cases i <;> rw [unrelQ_eval] <;> norm_num
  have hQ11 : Q 1 1 = 3 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
  have hQ21 : Q 2 1 = 3 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
  have hQ31 : Q 3 1 = 2 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
  have hQ12 : Q 1 2 = 3 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
  have hQ22 : Q 2 2 = 3 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
  have hQ32 : Q 3 2 = 2 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
  fin_cases i₀
  · have h00 := h01 0 0 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h01' := h01 0 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h02 := h01 0 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h10 := h01 1 0 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h11 := h01 1 1 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h12 := h01 1 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h20 := h01 2 0 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h30 := h01 3 0 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h31 := h01 3 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h32 := h01 3 2 (Or.inr (by norm_num [x, unrelWitnessX]))
    have hx11 : x 1 1 = 1 := by norm_num [x, unrelWitnessX]
    have hx31 : x 3 1 = 0 := by norm_num [x, unrelWitnessX]
    have hx20 : x 2 0 = 0 := by norm_num [x, unrelWitnessX]
    have hm1_1 := hm1 1; have hm2_1 := hm2 1
    rw [hQ0 1, hQ11, hQ21, hQ31, h11.1, h31.1, hx11, hx31] at hm1_1
    rw [hQ0 1, hQ11, hQ21, hQ31, h11.2, h31.2, hx11, hx31] at hm2_1
    norm_num at hm1_1 hm2_1
    have h21 := cex_eq_of_le_val ha hb hab (show x₁ 2 1 ≤ 2 / 3 by linarith)
      (show x₂ 2 1 ≤ 2 / 3 by linarith) (by simpa [x, unrelWitnessX] using hc 2 1)
    have h1_20 : x₁ 2 0 = 0 := h20.1.trans hx20
    have h2_20 : x₂ 2 0 = 0 := h20.2.trans hx20
    have h22_1 : x₁ 2 2 = 1 / 3 := by linarith [hrow1 2, h1_20, h21.1]
    have h22_2 : x₂ 2 2 = 1 / 3 := by linarith [hrow2 2, h2_20, h21.2]
    have hx21 : x 2 1 = 2 / 3 := by norm_num [x, unrelWitnessX]
    have hx22 : x 2 2 = 1 / 3 := by norm_num [x, unrelWitnessX]
    exact ⟨eq_of_coords_4x3 h00.1 h01'.1 h02.1 h10.1 h11.1 h12.1 h20.1
        (h21.1.trans hx21.symm) (h22_1.trans hx22.symm) h30.1 h31.1 h32.1,
      eq_of_coords_4x3 h00.2 h01'.2 h02.2 h10.2 h11.2 h12.2 h20.2
        (h21.2.trans hx21.symm) (h22_2.trans hx22.symm) h30.2 h31.2 h32.2⟩
  · have h00 := h01 0 0 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h01' := h01 0 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h02 := h01 0 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h10 := h01 1 0 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h11 := h01 1 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h12 := h01 1 2 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h21 := h01 2 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h30 := h01 3 0 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h31 := h01 3 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h32 := h01 3 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have hx12 : x 1 2 = 1 := by norm_num [x, unrelWitnessX]
    have hx32 : x 3 2 = 0 := by norm_num [x, unrelWitnessX]
    have hx21 : x 2 1 = 0 := by norm_num [x, unrelWitnessX]
    have hm1_2 := hm1 2; have hm2_2 := hm2 2
    rw [hQ0 2, hQ12, hQ22, hQ32, h12.1, h32.1, hx12, hx32] at hm1_2
    rw [hQ0 2, hQ12, hQ22, hQ32, h12.2, h32.2, hx12, hx32] at hm2_2
    norm_num at hm1_2 hm2_2
    have h22 := cex_eq_of_le_val ha hb hab (show x₁ 2 2 ≤ 2 / 3 by linarith)
      (show x₂ 2 2 ≤ 2 / 3 by linarith) (by simpa [x, unrelWitnessX] using hc 2 2)
    have h1_21 : x₁ 2 1 = 0 := h21.1.trans hx21
    have h2_21 : x₂ 2 1 = 0 := h21.2.trans hx21
    have h20_1 : x₁ 2 0 = 1 / 3 := by linarith [hrow1 2, h1_21, h22.1]
    have h20_2 : x₂ 2 0 = 1 / 3 := by linarith [hrow2 2, h2_21, h22.2]
    have hx20 : x 2 0 = 1 / 3 := by norm_num [x, unrelWitnessX]
    have hx22 : x 2 2 = 2 / 3 := by norm_num [x, unrelWitnessX]
    exact ⟨eq_of_coords_4x3 h00.1 h01'.1 h02.1 h10.1 h11.1 h12.1
        (h20_1.trans hx20.symm) h21.1 (h22.1.trans hx22.symm) h30.1 h31.1 h32.1,
      eq_of_coords_4x3 h00.2 h01'.2 h02.2 h10.2 h11.2 h12.2
        (h20_2.trans hx20.symm) h21.2 (h22.2.trans hx22.symm) h30.2 h31.2 h32.2⟩
  · have h00 := h01 0 0 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h01' := h01 0 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h02 := h01 0 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h10 := h01 1 0 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h11 := h01 1 1 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h12 := h01 1 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h22 := h01 2 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h30 := h01 3 0 (Or.inr (by norm_num [x, unrelWitnessX]))
    have h31 := h01 3 1 (Or.inl (by norm_num [x, unrelWitnessX]))
    have h32 := h01 3 2 (Or.inl (by norm_num [x, unrelWitnessX]))
    have hx11 : x 1 1 = 1 := by norm_num [x, unrelWitnessX]
    have hx31 : x 3 1 = 0 := by norm_num [x, unrelWitnessX]
    have hx22 : x 2 2 = 0 := by norm_num [x, unrelWitnessX]
    have hm1_1 := hm1 1; have hm2_1 := hm2 1
    rw [hQ0 1, hQ11, hQ21, hQ31, h11.1, h31.1, hx11, hx31] at hm1_1
    rw [hQ0 1, hQ11, hQ21, hQ31, h11.2, h31.2, hx11, hx31] at hm2_1
    norm_num at hm1_1 hm2_1
    have h21 := cex_eq_of_le_val ha hb hab (show x₁ 2 1 ≤ 2 / 3 by linarith)
      (show x₂ 2 1 ≤ 2 / 3 by linarith) (by simpa [x, unrelWitnessX] using hc 2 1)
    have h1_22 : x₁ 2 2 = 0 := h22.1.trans hx22
    have h2_22 : x₂ 2 2 = 0 := h22.2.trans hx22
    have h20_1 : x₁ 2 0 = 1 / 3 := by linarith [hrow1 2, h21.1, h1_22]
    have h20_2 : x₂ 2 0 = 1 / 3 := by linarith [hrow2 2, h21.2, h2_22]
    have hx20 : x 2 0 = 1 / 3 := by norm_num [x, unrelWitnessX]
    have hx21 : x 2 1 = 2 / 3 := by norm_num [x, unrelWitnessX]
    exact ⟨eq_of_coords_4x3 h00.1 h01'.1 h02.1 h10.1 h11.1 h12.1
        (h20_1.trans hx20.symm) (h21.1.trans hx21.symm) h22.1 h30.1 h31.1 h32.1,
      eq_of_coords_4x3 h00.2 h01'.2 h02.2 h10.2 h11.2 h12.2
        (h20_2.trans hx20.symm) (h21.2.trans hx21.symm) h22.2 h30.2 h31.2 h32.2⟩

private lemma eq_zero_of_extremePoint_partialLPMS_tight {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T' : ℝ} {x δ : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T'))
    (hsupp : ∀ j i, ¬ (0 < x j i ∧ x j i < 1) → δ j i = 0)
    (hrow : ∀ j, ∑ i, δ j i = 0)
    (hcol : ∀ i, fracCompletion P t x i = T' → ∑ j, P j i * δ j i = 0) :
    δ = 0 := by
  classical
  by_contra hδ
  obtain ⟨p₀, hp₀⟩ : ∃ p : Fin n × Fin m, δ p.1 p.2 ≠ 0 := by
    by_contra! hall; exact hδ (funext fun j => funext fun i => hall (j, i))
  let E := Finset.univ.filter (fun p : Fin n × Fin m => 0 < x p.1 p.2 ∧ x p.1 p.2 < 1)
  have hE : E.Nonempty := ⟨p₀, by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_not.mp fun hnot => hp₀ (hsupp p₀.1 p₀.2 hnot)⟩
  let m₀ : ℝ := E.inf' hE (fun p => x p.1 p.2)
  have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hE).mpr fun p hp => (Finset.mem_filter.mp hp).2.1
  let M : ℝ := 1 + ∑ p : Fin n × Fin m, |δ p.1 p.2|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ p : Fin n × Fin m, |δ p.1 p.2| := sum_nonneg fun p _ => abs_nonneg _
    linarith
  let machBound : Fin m → ℝ := fun i =>
    if fracCompletion P t x i < T' then
      (T' - fracCompletion P t x i) / (1 + |∑ j, P j i * δ j i|)
    else 1
  let B : Finset ℝ := insert (m₀ / M) (Finset.univ.image machBound)
  have hB : B.Nonempty := Finset.insert_nonempty _ _
  let c : ℝ := B.inf' hB id
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact div_pos hm₀_pos hM_pos
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr_img
      dsimp only [machBound]; split_ifs with hlt
      · exact div_pos (sub_pos.mpr hlt) (by linarith [abs_nonneg (∑ j, P j i * δ j i)])
      · exact zero_lt_one
  have hc_mM : c ≤ m₀ / M := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hc_mach : ∀ i : Fin m, c ≤ machBound i := fun i =>
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hbound_entry : ∀ j i, 0 < x j i ∧ x j i < 1 → c * |δ j i| ≤ x j i := fun j i hf => by
    have hm₀_le : m₀ ≤ x j i :=
      Finset.inf'_le (fun p : Fin n × Fin m => x p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hf⟩)
    have hδ_le : |δ j i| ≤ M := by
      have hsingle := Finset.single_le_sum (f := fun p : Fin n × Fin m => |δ p.1 p.2|)
        (fun p _ => abs_nonneg _) (Finset.mem_univ (j, i))
      linarith
    exact (mul_le_mul hc_mM hδ_le (abs_nonneg _) (div_pos hm₀_pos hM_pos).le).trans
      ((div_mul_cancel₀ m₀ hM_pos.ne').le.trans hm₀_le)
  have hbound_load : ∀ i, fracCompletion P t x i < T' →
      c * |∑ j, P j i * δ j i| ≤ T' - fracCompletion P t x i := fun i hlt => by
    let denom : ℝ := 1 + |∑ j, P j i * δ j i|
    have hdenom_pos : 0 < denom := by linarith [abs_nonneg (∑ j, P j i * δ j i)]
    have hle_mb : c ≤ (T' - fracCompletion P t x i) / denom := by
      have h1 := hc_mach i; simp only [machBound, hlt, ↓reduceIte] at h1; exact h1
    exact (mul_le_mul hle_mb (by linarith) (abs_nonneg _)
      (div_pos (sub_pos.mpr hlt) hdenom_pos).le).trans_eq (div_mul_cancel₀ _ hdenom_pos.ne')
  have hxm := mem_partialLPMS.mp (extremePoints_subset hx)
  have hmem_pm : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      x + (sgn * c) • δ ∈ partialLPMS P t T' := by
    intro sgn hsgn
    refine mem_partialLPMS.mpr ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hf : 0 < x j i ∧ x j i < 1
      · have h1 := neg_le_abs ((sgn * c) * δ j i)
        have hsc : |sgn * c| = c := by rcases hsgn with rfl | rfl <;> simp [hc_pos.le]
        rw [abs_mul, hsc] at h1; linarith [hbound_entry j i hf]
      · rw [hsupp j i hf, mul_zero, add_zero]; exact hxm.1 j i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx0 : x j i = 0 := hxm.2.1 j i hgt
      rw [hx0, hsupp j i (by simp [hx0]), mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hxm.2.2.1 j, hrow j, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [Finset.sum_add_distrib]
      have hsum : ∑ j : Fin n, P j i * (sgn * c * δ j i) =
          (sgn * c) * ∑ j : Fin n, P j i * δ j i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, ← add_assoc, ← fracCompletion_def P t x i]
      rcases lt_or_eq_of_le (show fracCompletion P t x i ≤ T' by
          rw [fracCompletion_def]; exact hxm.2.2.2 i) with hlt | heq
      · have hsc : |sgn * c| = c := by rcases hsgn with rfl | rfl <;> simp [hc_pos.le]
        have hle : sgn * c * ∑ j : Fin n, P j i * δ j i ≤ c * |∑ j : Fin n, P j i * δ j i| := by
          simpa [abs_mul, hsc] using le_abs_self ((sgn * c) * ∑ j : Fin n, P j i * δ j i)
        linarith [hbound_load i hlt]
      · rw [hcol i heq, mul_zero, add_zero, heq]
  have hseg : x ∈ openSegment ℝ (x + (1 * c) • δ) (x + (-1 * c) • δ) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext j i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have heq : x + (1 * c) • δ = x :=
    ((mem_extremePoints.mp hx).2 _ (hmem_pm 1 (Or.inl rfl)) _ (hmem_pm (-1) (Or.inr rfl)) hseg).1
  rw [one_mul] at heq
  exact hδ ((smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hc_pos.ne')

private lemma sum_pair_cancels {m : ℕ} {c d : Fin m} (hcd : c ≠ d) (r : ℝ) :
    ∑ i : Fin m, (if i = c then r else if i = d then -r else 0) = 0 := by
  have h1 : (fun i : Fin m => if i = c then r else if i = d then -r else 0) =
      fun i => (if i = c then r else 0) + (if i = d then -r else 0) := by
    ext i; by_cases hc : i = c
    · subst hc; simp [hcd]
    · by_cases hd : i = d
      · subst hd; simp [hcd.symm]
      · simp [hc, hd]
  rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  ring

private lemma unrelPivot_no_job3_frac (i₀ : Fin 3) (x : Fin 4 → Fin 3 → ℝ)
    (hx : x ∈ Set.extremePoints ℝ
      (partialLPMS (castProc (subProcTime unrelCounterP {0}))
        (castOverhead (unrelBranchT i₀)) 5)) :
    (3 : Fin 4) ∉ fracJobs x := by
  intro hx3
  let Q := castProc (subProcTime unrelCounterP {0})
  let t := castOverhead (unrelBranchT i₀)
  have hxm := mem_partialLPMS.mp (extremePoints_subset hx)
  let a : Fin 3 := if i₀ = 0 then 1 else 0
  let b : Fin 3 := if i₀ = 2 then 1 else 2
  have ha_ne : a ≠ i₀ := by fin_cases i₀ <;> decide
  have hb_ne : b ≠ i₀ := by fin_cases i₀ <;> decide
  have hab : a ≠ b := by fin_cases i₀ <;> decide
  have hforall_i : ∀ i : Fin 3, i = i₀ ∨ i = a ∨ i = b := by
    intro i; fin_cases i₀ <;> fin_cases i <;> decide
  have hQb : Q 1 b = 3 ∧ Q 2 b = 3 ∧ Q 3 b = 2 := by
    fin_cases i₀ <;> simp [Q, b, unrelQ_eval]
  have hQa3 : Q 3 a = 2 := by fin_cases i₀ <;> simp [Q, a, unrelQ_eval]
  have hQi0 : 0 < Q 1 i₀ ∧ 0 < Q 2 i₀ ∧ 0 < Q 3 i₀ := by
    fin_cases i₀ <;> simp [Q, unrelQ_eval]
  have hQnn : ∀ j i, 0 ≤ Q j i := fun j i => by
    dsimp only [Q]; rw [unrelQ_eval]; fin_cases j <;> fin_cases i <;> norm_num
  have hti0 : t i₀ = 5 := by simp [t, unrelT_eval]
  have hta : t a = 0 := by simp [t, unrelT_eval, ha_ne]
  have htb : t b = 0 := by simp [t, unrelT_eval, hb_ne]
  have hi0_zero : x 1 i₀ = 0 ∧ x 2 i₀ = 0 ∧ x 3 i₀ = 0 := by
    have hm := hxm.2.2.2 i₀
    change t i₀ + ∑ j : Fin 4, Q j i₀ * x j i₀ ≤ 5 at hm
    rw [hti0, Fin.sum_univ_four] at hm
    have ht_nn : ∀ j : Fin 4, 0 ≤ Q j i₀ * x j i₀ :=
      fun j => mul_nonneg (hQnn j i₀) (hxm.1 j i₀)
    have hq1 : Q 1 i₀ * x 1 i₀ = 0 := by linarith [ht_nn 0, ht_nn 1, ht_nn 2, ht_nn 3]
    have hq2 : Q 2 i₀ * x 2 i₀ = 0 := by linarith [ht_nn 0, ht_nn 1, ht_nn 2, ht_nn 3]
    have hq3 : Q 3 i₀ * x 3 i₀ = 0 := by linarith [ht_nn 0, ht_nn 1, ht_nn 2, ht_nn 3]
    exact ⟨(mul_eq_zero.mp hq1).resolve_left hQi0.1.ne',
      (mul_eq_zero.mp hq2).resolve_left hQi0.2.1.ne',
      (mul_eq_zero.mp hq3).resolve_left hQi0.2.2.ne'⟩
  have hsum_ab : ∀ j : Fin 4, x j i₀ = 0 → x j a + x j b = 1 := fun j hj0 => by
    have hs : x j 0 + x j 1 + x j 2 = 1 := by simpa [Fin.sum_univ_three] using hxm.2.2.1 j
    fin_cases i₀ <;> (dsimp only [a, b]; simp at hj0 ⊢; linarith)
  have hx1_ab := hsum_ab 1 hi0_zero.1
  have hx2_ab := hsum_ab 2 hi0_zero.2.1
  have hx3_ab := hsum_ab 3 hi0_zero.2.2
  have hx3_frac : (0 < x 3 a ∧ x 3 a < 1) ∧ (0 < x 3 b ∧ x 3 b < 1) := by
    obtain ⟨i, hi_pos, hi_lt⟩ := mem_fracJobs.mp hx3
    rcases hforall_i i with rfl | rfl | rfl
    · linarith [hi0_zero.2.2]
    · exact ⟨⟨hi_pos, hi_lt⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨hi_pos, hi_lt⟩⟩
  have hfc_a_lt : i₀ ≠ 0 → fracCompletion Q t x a < 5 := fun hne => by
    have ha0 : a = 0 := by simp [a, hne]
    rw [fracCompletion_def, hta, zero_add, Fin.sum_univ_four, ha0]
    have hq00 : Q 0 0 = 0 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
    have hq10 : Q 1 0 = 1 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
    have hq20 : Q 2 0 = 1 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
    have hq30 : Q 3 0 = 2 := by dsimp only [Q]; rw [unrelQ_eval]; norm_num
    rw [hq00, hq10, hq20, hq30]
    linarith [le_one_of_mem_partialLPMS (extremePoints_subset hx) 1 0,
      le_one_of_mem_partialLPMS (extremePoints_subset hx) 2 0,
      le_one_of_mem_partialLPMS (extremePoints_subset hx) 3 0]
  by_cases htight : fracCompletion Q t x a = 5 ∨ fracCompletion Q t x b = 5
  · let c : Fin 3 := if fracCompletion Q t x a = 5 then a else b
    let d : Fin 3 := if fracCompletion Q t x a = 5 then b else a
    have hc_tight : fracCompletion Q t x c = 5 := by
      dsimp only [c]; split_ifs with ha5
      · exact ha5
      · exact htight.resolve_left ha5
    have hcd : c ≠ d := by dsimp only [c, d]; split_ifs; exacts [hab, hab.symm]
    have hc_ne : c ≠ i₀ := by dsimp only [c]; split_ifs; exacts [ha_ne, hb_ne]
    have hd_ne : d ≠ i₀ := by dsimp only [d]; split_ifs; exacts [hb_ne, ha_ne]
    have hQc : Q 0 c = 0 ∧ Q 1 c = 3 ∧ Q 2 c = 3 ∧ Q 3 c = 2 := by
      by_cases ha5 : fracCompletion Q t x a = 5
      · have hi0 : i₀ = 0 := by_contra fun hn => (hfc_a_lt hn).ne ha5
        have hc1 : c = 1 := by dsimp only [c]; rw [ite_eq_left ha5]; simp [a, hi0]
        rw [hc1]; dsimp only [Q]
        exact ⟨by rw [unrelQ_eval]; norm_num, by rw [unrelQ_eval]; norm_num,
          by rw [unrelQ_eval]; norm_num, by rw [unrelQ_eval]; norm_num⟩
      · have hcb : c = b := ite_eq_right ha5
        rw [hcb]; exact ⟨by fin_cases i₀ <;> simp [Q, b, unrelQ_eval], hQb⟩
    have htc : t c = 0 := by simp [t, unrelT_eval, hc_ne]
    have hd_slack : fracCompletion Q t x d < 5 := by
      by_cases ha5 : fracCompletion Q t x a = 5
      · have hi0 : i₀ = 0 := by_contra fun hn => (hfc_a_lt hn).ne ha5
        have hc1 : c = 1 := by dsimp only [c]; rw [ite_eq_left ha5]; simp [a, hi0]
        have hd2 : d = 2 := by dsimp only [d]; rw [ite_eq_left ha5]; simp [b, hi0]
        have hc_eq : 3 * x 1 1 + 3 * x 2 1 + 2 * x 3 1 = 5 := by
          have := hc_tight; rw [hc1, fracCompletion_def, show t 1 = 0 by simp [t, unrelT_eval, hi0],
            zero_add, Fin.sum_univ_four] at this
          dsimp only [Q] at this
          rw [show castProc (subProcTime unrelCounterP {0}) 0 1 = 0 by rw [unrelQ_eval]; norm_num,
            show castProc (subProcTime unrelCounterP {0}) 1 1 = 3 by rw [unrelQ_eval]; norm_num,
            show castProc (subProcTime unrelCounterP {0}) 2 1 = 3 by rw [unrelQ_eval]; norm_num,
            show castProc (subProcTime unrelCounterP {0}) 3 1 = 2 by rw [unrelQ_eval]; norm_num]
            at this
          linarith
        have h1_sum : x 1 1 + x 1 2 = 1 := by simpa [a, b, hi0] using hx1_ab
        have h2_sum : x 2 1 + x 2 2 = 1 := by simpa [a, b, hi0] using hx2_ab
        have h3_sum : x 3 1 + x 3 2 = 1 := by simpa [a, b, hi0] using hx3_ab
        rw [hd2, fracCompletion_def, show t 2 = 0 by simp [t, unrelT_eval, hi0],
          zero_add, Fin.sum_univ_four]
        dsimp only [Q]
        rw [show castProc (subProcTime unrelCounterP {0}) 0 2 = 0 by rw [unrelQ_eval]; norm_num,
          show castProc (subProcTime unrelCounterP {0}) 1 2 = 3 by rw [unrelQ_eval]; norm_num,
          show castProc (subProcTime unrelCounterP {0}) 2 2 = 3 by rw [unrelQ_eval]; norm_num,
          show castProc (subProcTime unrelCounterP {0}) 3 2 = 2 by rw [unrelQ_eval]; norm_num]
        linarith
      · have hda : d = a := ite_eq_right ha5
        rw [hda]; exact lt_of_le_of_ne (by rw [fracCompletion_def]; exact hxm.2.2.2 a) ha5
    have hx3c : 0 < x 3 c ∧ x 3 c < 1 := by
      dsimp only [c]; split_ifs; exacts [hx3_frac.1, hx3_frac.2]
    have hx3d : 0 < x 3 d ∧ x 3 d < 1 := by
      dsimp only [d]; split_ifs; exacts [hx3_frac.2, hx3_frac.1]
    have hload_c : 3 * x 1 c + 3 * x 2 c + 2 * x 3 c = 5 := by
      have := hc_tight
      rw [fracCompletion_def, htc, zero_add, Fin.sum_univ_four,
        hQc.1, hQc.2.1, hQc.2.2.1, hQc.2.2.2] at this
      linarith
    have hex_j0 : (0 < x 1 c ∧ x 1 c < 1) ∨ (0 < x 2 c ∧ x 2 c < 1) := by
      by_contra! hnot
      have h01_1 : x 1 c = 0 ∨ x 1 c = 1 := by
        rcases le_or_gt (x 1 c) 0 with h | h
        · exact Or.inl (le_antisymm h (hxm.1 1 c))
        · exact Or.inr (le_antisymm (le_one_of_mem_partialLPMS (extremePoints_subset hx) 1 c)
            (hnot.1 h))
      have h01_2 : x 2 c = 0 ∨ x 2 c = 1 := by
        rcases le_or_gt (x 2 c) 0 with h | h
        · exact Or.inl (le_antisymm h (hxm.1 2 c))
        · exact Or.inr (le_antisymm (le_one_of_mem_partialLPMS (extremePoints_subset hx) 2 c)
            (hnot.2 h))
      rcases h01_1 with h1 | h1 <;> rcases h01_2 with h2 | h2 <;> linarith
    have hstep : ∀ j₀ : Fin 4, (j₀ = 1 ∨ j₀ = 2) → (0 < x j₀ c ∧ x j₀ c < 1) → False := by
      intro j₀ hj₀_12 hj₀c
      have hj₀_ne3 : j₀ ≠ 3 := by rcases hj₀_12 with rfl | rfl <;> decide
      have hj₀_sum : x j₀ c + x j₀ d = 1 := by
        rcases hj₀_12 with rfl | rfl <;> (dsimp only [c, d]; split_ifs <;> linarith)
      have hj₀d : 0 < x j₀ d ∧ x j₀ d < 1 := ⟨by linarith, by linarith⟩
      have hQj0c : Q j₀ c = 3 := by rcases hj₀_12 with rfl | rfl; exacts [hQc.2.1, hQc.2.2.1]
      let δ : Fin 4 → Fin 3 → ℝ := fun j i =>
        if j = j₀ then (if i = c then 2 else if i = d then -2 else 0)
        else if j = 3 then (if i = c then -3 else if i = d then 3 else 0)
        else 0
      have hδ0 := eq_zero_of_extremePoint_partialLPMS_tight hx (δ := δ)
        (fun j i hnf => by
          dsimp only [δ]; split_ifs with hjj hic hid hj3 hic3 hid3 <;> try rfl
          · exact absurd (hjj ▸ hic ▸ hj₀c) hnf
          · exact absurd (hjj ▸ hid ▸ hj₀d) hnf
          · exact absurd (hj3 ▸ hic3 ▸ hx3c) hnf
          · exact absurd (hj3 ▸ hid3 ▸ hx3d) hnf)
        (fun j => by
          dsimp only [δ]
          by_cases hjj : j = j₀
          · simp only [hjj, ↓reduceIte]
            exact sum_pair_cancels hcd 2
          · by_cases hj3 : j = 3
            · simp only [ite_eq_right hjj, ite_eq_left hj3]
              have h := sum_pair_cancels hcd (-3)
              simp only [neg_neg] at h; exact h
            · exact Finset.sum_eq_zero fun i _ => by
                simp only [ite_eq_right hjj, ite_eq_right hj3])
        (fun i hfc => by
          rcases eq_or_ne i c with rfl | hic
          · have hterm (j : Fin 4) : Q j c * δ j c =
                (if j = j₀ then Q j₀ c * 2 else 0) + (if j = 3 then Q 3 c * (-3) else 0) := by
              dsimp only [δ]
              by_cases hjj : j = j₀
              · subst hjj; simp [hj₀_ne3]
              · by_cases hj3 : j = 3
                · subst hj3; simp [Ne.symm hj₀_ne3]
                · simp [hjj, hj3]
            change ∑ j : Fin 4, Q j c * δ j c = 0
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_univ _)]
            rw [hQj0c, hQc.2.2.2]; ring
          · rcases eq_or_ne i d with rfl | hid
            · exact absurd hfc hd_slack.ne
            · exact Finset.sum_eq_zero fun j _ => by dsimp only [δ]; simp [hic, hid])
      have hval : δ 3 c = 0 := congr_fun (congr_fun hδ0 3) c
      simp only [δ, hj₀_ne3.symm, ↓reduceIte] at hval; norm_num at hval
    exact hex_j0.elim (hstep 1 (Or.inl rfl)) (hstep 2 (Or.inr rfl))
  · push Not at htight
    have hlt_a : fracCompletion Q t x a < 5 :=
      lt_of_le_of_ne (by rw [fracCompletion_def]; exact hxm.2.2.2 a) htight.1
    have hlt_b : fracCompletion Q t x b < 5 :=
      lt_of_le_of_ne (by rw [fracCompletion_def]; exact hxm.2.2.2 b) htight.2
    let δ : Fin 4 → Fin 3 → ℝ := fun j i =>
      if j = 3 then (if i = a then 1 else if i = b then -1 else 0) else 0
    have hδ0 := eq_zero_of_extremePoint_partialLPMS_tight hx (δ := δ)
      (fun j i hnf => by
        dsimp only [δ]; split_ifs with hj hia hib <;> try rfl
        · exact absurd (hj ▸ hia ▸ hx3_frac.1) hnf
        · exact absurd (hj ▸ hib ▸ hx3_frac.2) hnf)
      (fun j => by
        dsimp only [δ]
        by_cases hj : j = 3
        · simp only [hj, ↓reduceIte]
          exact sum_pair_cancels hab 1
        · exact Finset.sum_eq_zero fun i _ => by simp [hj])
      (fun i hfc => by
        rcases hforall_i i with rfl | rfl | rfl
        · refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [δ]
          by_cases hj : j = 3
          · simp [hj, ha_ne.symm, hb_ne.symm]
          · simp [hj]
        · exact absurd hfc hlt_a.ne
        · exact absurd hfc hlt_b.ne)
    have hval : δ 3 a = 0 := congr_fun (congr_fun hδ0 3) a
    simp only [δ, ↓reduceIte] at hval; norm_num at hval

/-- Appendix B counterexample (`js_fptas_proof.tex:98`): on the 4-job, 3-machine unrelated instance
`P = ![![5, 5, 5], ![1, 3, 3], ![1, 3, 3], ![2, 2, 2]]`, job `0` uniquely maximizes `minProcTime`
at the root and job `3` uniquely maximizes `minProcTime` among `{1, 2, 3}`, yet on every root
branch `i₀ : Fin 3`, `subproblemLB P {0} t = 5`, a fractional extreme point exists at `T' = 5`,
and NO extreme point of `partialLPMS (castProc (subProcTime P {0})) (castOverhead t) 5` has
`3 ∈ fracJobs x`. -/
theorem unrelPivot_counterexample :
    let P : Fin 4 → Fin 3 → ℕ := ![![5, 5, 5], ![1, 3, 3], ![1, 3, 3], ![2, 2, 2]]
    (∀ j : Fin 4, j ≠ 0 → minProcTime (castProc P) j < minProcTime (castProc P) 0) ∧
    (∀ j : Fin 4, j ∉ ({0} : Finset (Fin 4)) → j ≠ 3 →
      minProcTime (castProc P) j < minProcTime (castProc P) 3) ∧
    ∀ i₀ : Fin 3,
      let t : Fin 3 → ℕ := fun i => if i = i₀ then 5 else 0
      subproblemLB P {0} t = 5 ∧
      (∃ x ∈ Set.extremePoints ℝ (partialLPMS (castProc (subProcTime P {0})) (castOverhead t) 5),
        (fracJobs x).Nonempty) ∧
      ∀ x ∈ Set.extremePoints ℝ (partialLPMS (castProc (subProcTime P {0})) (castOverhead t) 5),
        (3 : Fin 4) ∉ fracJobs x := by
  intro P
  have hmin0 : minProcTime (castProc P) 0 = 5 := by
    refine le_antisymm ((minProcTime_le (castProc P) 0 0).trans_eq
      (by change ((P 0 0 : ℕ) : ℝ) = 5; norm_num [P])) ?_
    rw [minProcTime_def, dite_eq_left (by decide)]
    exact Finset.le_inf' _ _ fun i _ => by fin_cases i <;> norm_num [P]
  have hmin1 : minProcTime (castProc P) 1 ≤ 1 :=
    (minProcTime_le (castProc P) 1 0).trans_eq (by norm_num [P])
  have hmin2 : minProcTime (castProc P) 2 ≤ 1 :=
    (minProcTime_le (castProc P) 2 0).trans_eq (by norm_num [P])
  have hmin3 : minProcTime (castProc P) 3 = 2 := by
    refine le_antisymm ((minProcTime_le (castProc P) 3 0).trans_eq
      (by change ((P 3 0 : ℕ) : ℝ) = 2; norm_num [P])) ?_
    rw [minProcTime_def, dite_eq_left (by decide)]
    exact Finset.le_inf' _ _ fun i _ => by fin_cases i <;> norm_num [P]
  refine ⟨fun j hj => ?_, fun j hj0 hj3 => ?_, fun i₀ => ?_⟩
  · fin_cases j <;> dsimp at hj ⊢
    · exact absurd rfl hj
    · linarith
    · linarith
    · linarith
  · fin_cases j <;> dsimp at hj0 hj3 ⊢
    · exact absurd (mem_singleton_self 0) hj0
    · linarith
    · linarith
    · exact absurd rfl hj3
  · intro t
    change subproblemLB unrelCounterP {0} (unrelBranchT i₀) = 5 ∧
      (∃ x ∈ Set.extremePoints ℝ (partialLPMS (castProc (subProcTime unrelCounterP {0}))
        (castOverhead (unrelBranchT i₀)) 5), (fracJobs x).Nonempty) ∧
      ∀ x ∈ Set.extremePoints ℝ (partialLPMS (castProc (subProcTime unrelCounterP {0}))
        (castOverhead (unrelBranchT i₀)) 5), (3 : Fin 4) ∉ fracJobs x
    have hlb_eq : subproblemLB unrelCounterP {0} (unrelBranchT i₀) = 5 := by
      refine le_antisymm ?_ ?_
      · by_contra! hgt
        exact subproblemLB_min unrelCounterP {0} (unrelBranchT i₀) hgt
          ⟨unrelWitnessX i₀, extremePoints_subset (unrelWitnessX_mem_extreme i₀)⟩
      · obtain ⟨y, hy⟩ := subproblemLB_nonempty unrelCounterP {0} (unrelBranchT i₀)
        have hm := (mem_partialLPMS.mp hy).2.2.2 i₀
        have hsum_nn : 0 ≤ ∑ j : Fin 4,
            castProc (subProcTime unrelCounterP {0}) j i₀ * y j i₀ :=
          sum_nonneg fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) ((mem_partialLPMS.mp hy).1 j i₀)
        have hti0 : castOverhead (unrelBranchT i₀) i₀ = (5 : ℝ) := by simp [unrelT_eval]
        have hle : (5 : ℝ) ≤ (subproblemLB unrelCounterP {0} (unrelBranchT i₀) : ℝ) := by
          linarith
        exact_mod_cast hle
    have hx_ne : (fracJobs (unrelWitnessX i₀)).Nonempty := ⟨2, mem_fracJobs.mpr (by
      fin_cases i₀
      · exact ⟨1, by norm_num [unrelWitnessX], by norm_num [unrelWitnessX]⟩
      · exact ⟨0, by norm_num [unrelWitnessX], by norm_num [unrelWitnessX]⟩
      · exact ⟨0, by norm_num [unrelWitnessX], by norm_num [unrelWitnessX]⟩)⟩
    exact ⟨hlb_eq, ⟨unrelWitnessX i₀, unrelWitnessX_mem_extreme i₀, hx_ne⟩,
      unrelPivot_no_job3_frac i₀⟩

/-- Section 4 example (`js_fptas_proof.tex:18`): two partial assignments fixing different sets of
jobs can share the exact same machine-overhead profile `![2, 2]` while having strictly different
minimum extension makespans (`3` vs `4`). -/
theorem same_profile_diff_fixedJobs_example :
    let P : Fin 4 → Fin 2 → ℝ := uniformMatrix ![2, 2, 1, 1] ![1, 1]
    let l₁ : List (Fin 4 × Fin 2) := [(0, 0), (1, 1)]
    let l₂ : List (Fin 4 × Fin 2) := [(0, 0), (2, 1), (3, 1)]
    pathRealOverhead P l₁ = pathRealOverhead P l₂ ∧
    fixedJobSet l₁ ≠ fixedJobSet l₂ ∧
    (∃ σ₁ : Schedule 4 2, ConsistentWith σ₁ l₁ ∧ makespan P 0 σ₁ = 3) ∧
    (∀ σ₂ : Schedule 4 2, ConsistentWith σ₂ l₂ → 4 ≤ makespan P 0 σ₂) := by
  intro P l₁ l₂
  have hP00 : P 0 0 = 2 := by simp [P, uniformMatrix_apply]
  have hP01 : P 0 1 = 2 := by simp [P, uniformMatrix_apply]
  have hP10 : P 1 0 = 2 := by simp [P, uniformMatrix_apply]
  have hP11 : P 1 1 = 2 := by simp [P, uniformMatrix_apply]
  have hP20 : P 2 0 = 1 := by simp [P, uniformMatrix_apply]
  have hP21 : P 2 1 = 1 := by simp [P, uniformMatrix_apply]
  have hP30 : P 3 0 = 1 := by simp [P, uniformMatrix_apply]
  have hP31 : P 3 1 = 1 := by simp [P, uniformMatrix_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [l₁, l₂, pathRealOverhead_cons, pathRealOverhead_nil, hP00, hP11, hP21, hP31];
      norm_num
  · intro heq
    have h1 : (1 : Fin 4) ∈ fixedJobSet l₁ := by simp [l₁, fixedJobSet_cons]
    rw [heq] at h1
    simp [l₂, fixedJobSet_cons, fixedJobSet_nil] at h1
  · refine ⟨![0, 1, 0, 1], fun q hq => ?_, ?_⟩
    · simp only [l₁, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    · refine le_antisymm (makespan_le_of_forall_le fun i => ?_) ?_
      · fin_cases i <;>
          simp [machineLoad_def, Fin.sum_univ_four, hP00, hP11, hP20, hP31] <;> norm_num
      · calc (3 : ℝ) = machineLoad P 0 ![0, 1, 0, 1] 0 := by
              simp [machineLoad_def, Fin.sum_univ_four, hP00, hP20]; norm_num
          _ ≤ makespan P 0 ![0, 1, 0, 1] := machineLoad_le_makespan P 0 _ 0
  · intro σ₂ hcons
    have h0 : σ₂ 0 = 0 := hcons (0, 0) (by simp [l₂])
    have h2 : σ₂ 2 = 1 := hcons (2, 1) (by simp [l₂])
    have h3 : σ₂ 3 = 1 := hcons (3, 1) (by simp [l₂])
    have h1_cases : σ₂ 1 = 0 ∨ σ₂ 1 = 1 := by
      match h1 : σ₂ 1 with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    rcases h1_cases with h1 | h1
    · calc (4 : ℝ) = machineLoad P 0 σ₂ 0 := by
            simp [machineLoad_def, Fin.sum_univ_four, h0, h1, h2, h3, hP00, hP10]; norm_num
        _ ≤ makespan P 0 σ₂ := machineLoad_le_makespan P 0 σ₂ 0
    · calc (4 : ℝ) = machineLoad P 0 σ₂ 1 := by
            simp [machineLoad_def, Fin.sum_univ_four, h0, h1, h2, h3, hP11, hP21, hP31]; norm_num
        _ ≤ makespan P 0 σ₂ := machineLoad_le_makespan P 0 σ₂ 1

/-! ### Section 6: Non-Degenerate Uniform Benchmark Witness -/

/-- Non-degenerate 3-job processing requirements for the uniform FPTAS witness. -/
def benchmarkUniformP : Fin 3 → ℕ := ![4, 4, 2]

/-- Non-degenerate 2-machine speeds `s = (1, 2)` dividing every `benchmarkUniformP j`. -/
def benchmarkUniformS : Fin 2 → ℕ := ![1, 2]

/-- Concrete instantiation of Theorem 3 (`simProfBB_approx`, `simProfBB_approx_nat`, and
`simProfBB_processedNodes_le`) on `benchmarkUniformP`, `benchmarkUniformS`, and `ε = 1 / 2`. -/
theorem benchmark_simProfBB_witness :
    let P := uniformMatrix (fun j => (benchmarkUniformP j : ℝ))
      (fun i => (benchmarkUniformS i : ℝ))
    let res := simProfBB benchmarkUniformP benchmarkUniformS (1 / 2)
    (∀ i, 0 < benchmarkUniformS i) ∧
    (∀ j i, benchmarkUniformS i ∣ benchmarkUniformP j) ∧
    makespan P 0 res.schedule ≤ (1 + (1 / 2 : ℝ)) ^ 2 * optMakespan P 0 ∧
    makespan (castProc (uniformNatProc benchmarkUniformP benchmarkUniformS)) 0 res.schedule ≤
      (1 + (1 / 2 : ℝ)) ^ 2 *
        optMakespan (castProc (uniformNatProc benchmarkUniformP benchmarkUniformS)) 0 ∧
    (res.processedNodes : ℝ) ≤ (3 : ℝ) * gridCardBound 3 2 (1 / 2) := by
  have hs : ∀ i, 0 < benchmarkUniformS i := fun i => by
    fin_cases i <;> decide
  have hdiv : ∀ j i, benchmarkUniformS i ∣ benchmarkUniformP j := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨hs, hdiv, simProfBB_approx benchmarkUniformP benchmarkUniformS hε,
    simProfBB_approx_nat benchmarkUniformP benchmarkUniformS hs hdiv hε,
    simProfBB_processedNodes_le benchmarkUniformP benchmarkUniformS hε⟩

end Papers.arxiv_2504_15885
