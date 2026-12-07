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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Literal Lemma 11 and Lemma 12 Reachability (`P_m || C_max`)

Formalization in Lean with standard axioms of:
1. `runEqProfFull`: the full unpruned branch-and-bound exploration `F^{full}_{\le d}` (filtering by
   `c.lb < lub` and the `2 * (1 + ε)^2` profile box, with NO `ProfileEquiv` pruning and NO early
   gap stopping).
2. `repet_literal_counterexample`: an explicit rescaled identical-machine instance
   `scaledIdentReq (m := 2) ![35, 33, 17, 17, 17, 16]` with `ε = 1 / 4` where, under BOTH
   `.bestFirst` and `.breadthFirst`, `runEqProfFull` produces a depth-4 node `c` with
   `c.lb = 1 < 136 / 135 = OPT` and `roundedProfile ≤ 2 * (1 + ε)^2`, whereas
   `runEqProfUnstopped` (`F^{eq-prof}`) visits no `ProfileEquiv` shadow of `c` in `seen 4`.
3. `equal_lb_ub_counterexample_mem_full`: full-tree reachability witness for the Lemma 12
   (`equal_lb_ub_counterexample`) instance `p = ![6, 6, 4, 3, 3]`, `m = 2`, `ε = 1 / 20`.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Full Unpruned Exploration `F^{full}_{\le d}` -/

/-- Filter child nodes by `c.lb < lub` and box `≤ 2 * (1 + ε)^2`, WITHOUT `ProfileEquiv`
pruning (matching `F^{full}_{\le d}` in `js_ptas_m.tex:46`). -/
noncomputable def filterEqFullChildren {n m : ℕ} (ε lub : ℝ) (children : List (EqNode n m))
    (seenAtDepth : List (EqNode n m)) : List (EqNode n m) × List (EqNode n m) :=
  match children with
  | [] => ([], seenAtDepth)
  | c :: cs => @ite _ (c.lb < lub ∧ ∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2)
    (Classical.propDecidable _)
    (let res := filterEqFullChildren ε lub cs (c :: seenAtDepth); (c :: res.1, res.2))
    (filterEqFullChildren ε lub cs seenAtDepth)

/-- Base equation for `filterEqFullChildren` on `[]`. -/
@[simp] theorem filterEqFullChildren_nil {n m : ℕ} (ε lub : ℝ) (s : List (EqNode n m)) :
    filterEqFullChildren ε lub [] s = ([], s) := by rfl

/-- Step equation for `filterEqFullChildren` on `c :: cs`. -/
theorem filterEqFullChildren_cons {n m : ℕ} (ε lub : ℝ) (c : EqNode n m)
    (cs s : List (EqNode n m)) :
    filterEqFullChildren ε lub (c :: cs) s =
      @ite _ (c.lb < lub ∧ ∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2)
        (Classical.propDecidable _)
        (let res := filterEqFullChildren ε lub cs (c :: s); (c :: res.1, res.2))
        (filterEqFullChildren ε lub cs s) := by rfl

private lemma filterEqFullChildren_sublist {n m : ℕ} (ε lub : ℝ) (cs s : List (EqNode n m)) :
    (filterEqFullChildren ε lub cs s).1.Sublist cs := by
  induction cs generalizing s with
  | nil => simp [filterEqFullChildren]
  | cons c cs ih =>
    dsimp only [filterEqFullChildren]; split_ifs
    exacts [.cons_cons c (ih (c :: s)), .cons c (ih s)]

private lemma filterEqFullChildren_mem_seen_iff {n m : ℕ} (ε lub : ℝ) (cs s : List (EqNode n m))
    (w : EqNode n m) :
    w ∈ (filterEqFullChildren ε lub cs s).2 ↔ w ∈ (filterEqFullChildren ε lub cs s).1 ∨ w ∈ s := by
  induction cs generalizing s with
  | nil => simp [filterEqFullChildren]
  | cons a as ih =>
    dsimp only [filterEqFullChildren]; split_ifs
    exacts [by rw [ih (a :: s)]; simp only [List.mem_cons]; tauto, ih s]

/-- Single step of the full unpruned exploration `F^{full}_{\le d}` (no `ProfileEquiv` pruning). -/
noncomputable def eqProfFullStep (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) : EqBBState n m :=
  match popEqNode strategy s.queue with
  | none => s
  | some (v, rest) =>
    let children := expandEqChildren ε p' v
    let (lub', sched') := updateBestEqUB s.lub s.bestSched children
    let d := v.fixedList.length + 1
    let res := filterEqFullChildren ε lub' children (s.seen d)
    let queue' := rest ++ res.1
    { queue := queue', bestSched := sched', lub := lub', llb := listMinEqLB queue',
      processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
      seen := fun k => if k = d then res.2 else s.seen k }

/-- Definitional unfolding of `eqProfFullStep`. -/
theorem eqProfFullStep_def (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) :
    eqProfFullStep strategy ε p' s = match popEqNode strategy s.queue with
      | none => s
      | some (v, rest) =>
        let children := expandEqChildren ε p' v
        let (lub', sched') := updateBestEqUB s.lub s.bestSched children
        let d := v.fixedList.length + 1
        let res := filterEqFullChildren ε lub' children (s.seen d)
        let queue' := rest ++ res.1
        { queue := queue', bestSched := sched', lub := lub', llb := listMinEqLB queue',
          processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
          seen := fun k => if k = d then res.2 else s.seen k } := by rfl

private lemma eqQueueWeight_le_of_forall_full {m n : ℕ} (l : List (EqNode n m)) (bound : ℕ)
    (h : ∀ c ∈ l, (m + 1) ^ (n - c.fixedList.length) ≤ bound) :
    eqQueueWeight m n l ≤ l.length * bound := by
  induction l with
  | nil => simp [eqQueueWeight_def]
  | cons c cs ih =>
    rw [eqQueueWeight_def, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h c List.mem_cons_self
    have h2 := ih fun c' hc' => h c' (.tail _ hc')
    rw [eqQueueWeight_def] at h2; omega

private lemma queueWeight_eqProfFullStep_lt (strategy : SelectionStrategy) (ε : ℝ)
    {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (s : EqBBState n m) (hne : s.queue ≠ [])
    (htree : ∀ u ∈ s.queue, EqTreeNode ε p' u) :
    eqQueueWeight m n (eqProfFullStep strategy ε p' s).queue < eqQueueWeight m n s.queue := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popEqNode_spec strategy hne
  have hv_tree := htree v (hperm.symm.subset List.mem_cons_self)
  have hq_eq : eqQueueWeight m n s.queue =
      (m + 1) ^ (n - v.fixedList.length) + eqQueueWeight m n rest := by
    rw [eqQueueWeight_def, eqQueueWeight_def, (hperm.map _).sum_eq, List.map_cons, List.sum_cons]
  set ch := expandEqChildren ε p' v
  set lub' := (updateBestEqUB s.lub s.bestSched ch).1
  set acc := (filterEqFullChildren ε lub' ch (s.seen (v.fixedList.length + 1))).1
  rw [hq_eq, show (eqProfFullStep strategy ε p' s).queue = rest ++ acc by
    simp [eqProfFullStep, hpop, ch, lub', acc], eqQueueWeight_def, List.map_append, List.sum_append]
  suffices hlt : eqQueueWeight m n acc < (m + 1) ^ (n - v.fixedList.length) by
    rw [eqQueueWeight_def] at hlt ⊢; omega
  cases hbr : v.branchJob? with
  | none =>
    rw [show acc = [] by simp [acc, ch, expandEqChildren_def, hbr], eqQueueWeight_def]
    exact Nat.one_le_pow _ _ (Nat.succ_pos m)
  | some jStar =>
    have hnd := hv_tree.nodup_and_big
    rw [hv_tree.eq_mkEqNode, mkEqNode_branchJob?] at hbr
    obtain ⟨hj_nf, _, _⟩ := longestUnfixedBigJob?_eq_some ε p' _ hbr
    have hlen_lt : v.fixedList.length < n := by
      have hc := Finset.card_le_univ (insert jStar v.fixedJobs)
      rw [Finset.card_insert_of_notMem (hnd.2.2.1.symm ▸ hj_nf), Fintype.card_fin] at hc; omega
    have hsub := filterEqFullChildren_sublist ε lub' ch (s.seen (v.fixedList.length + 1))
    have hch : ch = List.map (fun i => mkEqNode ε p' ((jStar, i) :: v.fixedList))
        (List.finRange m) := by
      dsimp only [ch]; rw [expandEqChildren_def, hv_tree.eq_mkEqNode, mkEqNode_branchJob?, hbr]
    have hpow : (m + 1) * (m + 1) ^ (n - v.fixedList.length - 1) =
        (m + 1) ^ (n - v.fixedList.length) := by
      rw [← pow_succ', show n - v.fixedList.length - 1 + 1 = n - v.fixedList.length by omega]
    exact (eqQueueWeight_le_of_forall_full acc _ fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hch ▸ hsub.subset hc)
      simp [mkEqNode_fixedList, Nat.sub_add_eq]).trans_lt ((Nat.mul_lt_mul_of_pos_right
        (Nat.lt_succ_of_le (hsub.length_le.trans (by
          rw [hch, List.length_map, List.length_finRange])))
        (Nat.one_le_pow _ _ (Nat.succ_pos m))).trans_eq hpow)

/-- Full unpruned exploration `F^{full}_{\le d}` (no `ProfileEquiv` pruning, no early stopping). -/
noncomputable def runEqProfFull (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) : EqBBState n m := by
  classical
  exact if hrun : (∀ u ∈ s.queue, EqTreeNode ε p' u) ∧ s.queue ≠ [] then
    have hlt := queueWeight_eqProfFullStep_lt strategy ε p' s hrun.2 hrun.1
    runEqProfFull strategy ε p' (eqProfFullStep strategy ε p' s)
  else s
termination_by eqQueueWeight m n s.queue

private lemma eqProfFullStep_preserves_basic (strategy : SelectionStrategy) (ε : ℝ)
    {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) {s : EqBBState n m}
    (htree : ∀ u ∈ s.queue, EqTreeNode ε p' u)
    (hmk : s.lub = makespan (scaledIdentMatrix (m := m) p') 0 s.bestSched) (hne : s.queue ≠ []) :
    (∀ u ∈ (eqProfFullStep strategy ε p' s).queue, EqTreeNode ε p' u) ∧
    (eqProfFullStep strategy ε p' s).lub =
      makespan (scaledIdentMatrix (m := m) p') 0 (eqProfFullStep strategy ε p' s).bestSched ∧
    (∀ d w, w ∈ s.seen d → w ∈ (eqProfFullStep strategy ε p' s).seen d) ∧
    (eqProfFullStep strategy ε p' s).lub ≤ s.lub := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popEqNode_spec strategy hne
  have hv_tree := htree v (hperm.symm.subset List.mem_cons_self)
  set ch := expandEqChildren ε p' v
  have hch_tree : ∀ c ∈ ch, EqTreeNode ε p' c := fun c hc => by
    cases hbr : v.branchJob? with
    | none => simp [ch, expandEqChildren_def, hbr] at hc
    | some j =>
      simp only [ch, expandEqChildren_def, hbr, List.mem_map] at hc
      obtain ⟨_, _, rfl⟩ := hc; exact .child hv_tree hbr _
  have hsub := filterEqFullChildren_sublist ε (updateBestEqUB s.lub s.bestSched ch).1 ch
    (s.seen (v.fixedList.length + 1))
  refine ⟨fun u hu => ?_, ?_, fun d w hw => ?_, ?_⟩
  · simp only [eqProfFullStep_def, hpop] at hu
    rcases List.mem_append.mp hu with hr | ha
    · exact htree u (hperm.symm.subset (.tail _ hr))
    · exact hch_tree u (hsub.subset ha)
  · simp only [eqProfFullStep_def, hpop]
    exact updateBestEqUB_makespan p' s.lub s.bestSched ch hmk fun c hc => by
      rw [(hch_tree c hc).eq_mkEqNode, mkEqNode_ub]
  · simp only [eqProfFullStep_def, hpop]; split_ifs with hd
    · exact (filterEqFullChildren_mem_seen_iff _ _ _ _ w).mpr (.inr (hd ▸ hw))
    · exact hw
  · simp only [eqProfFullStep_def, hpop]
    exact updateBestEqUB_le_init s.lub s.bestSched ch

private lemma mem_runEqProfFull_seen_of_mem (strategy : SelectionStrategy) (ε : ℝ)
    {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) {s : EqBBState n m}
    (htree : ∀ u ∈ s.queue, EqTreeNode ε p' u)
    (hmk : s.lub = makespan (scaledIdentMatrix (m := m) p') 0 s.bestSched)
    {d : ℕ} {w : EqNode n m} (hw : w ∈ s.seen d) :
    w ∈ (runEqProfFull strategy ε p' s).seen d := by
  generalize hwt : eqQueueWeight m n s.queue = wt
  induction wt using Nat.strong_induction_on generalizing s with
  | ind wt ih =>
    by_cases hq : s.queue = []
    · rw [runEqProfFull]; split_ifs with hrun; exacts [absurd hq hrun.2, hw]
    · have hstep : runEqProfFull strategy ε p' s =
          runEqProfFull strategy ε p' (eqProfFullStep strategy ε p' s) := by
        rw [runEqProfFull]; split_ifs with hrun; exacts [rfl, absurd ⟨htree, hq⟩ hrun]
      obtain ⟨htree', hmk', hmono, _⟩ := eqProfFullStep_preserves_basic strategy ε p' htree hmk hq
      rw [hstep]
      exact ih _ (hwt ▸ queueWeight_eqProfFullStep_lt strategy ε p' s hq htree) htree' hmk'
        (hmono d w hw) rfl

private lemma runEqProfFull_step_expand (strategy : SelectionStrategy) (ε : ℝ)
    {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) {s : EqBBState n m}
    (htree : ∀ u ∈ s.queue, EqTreeNode ε p' u)
    (hmk : s.lub = makespan (scaledIdentMatrix p') 0 s.bestSched)
    {v : EqNode n m} (hv : v ∈ s.queue) {c : EqNode n m}
    (hc : c ∈ expandEqChildren ε p' v)
    (hlb : c.lb < optMakespan (scaledIdentMatrix (m := m) p') 0)
    (hbox : ∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) :
    ∃ s', (∀ u ∈ s'.queue, EqTreeNode ε p' u) ∧
      s'.lub = makespan (scaledIdentMatrix (m := m) p') 0 s'.bestSched ∧
      runEqProfFull strategy ε p' s = runEqProfFull strategy ε p' s' ∧
      c ∈ s'.queue ∧ c ∈ s'.seen (v.fixedList.length + 1) := by
  generalize hwt : eqQueueWeight m n s.queue = wt
  induction wt using Nat.strong_induction_on generalizing s with
  | ind wt ih =>
    have hq : s.queue ≠ [] := List.ne_nil_of_mem hv
    have hstep : runEqProfFull strategy ε p' s =
        runEqProfFull strategy ε p' (eqProfFullStep strategy ε p' s) := by
      rw [runEqProfFull]; split_ifs with hrun; exacts [rfl, absurd ⟨htree, hq⟩ hrun]
    obtain ⟨u, rest, hpop, hperm, _⟩ := popEqNode_spec strategy hq
    obtain ⟨htree', hmk', _, _⟩ := eqProfFullStep_preserves_basic strategy ε p' htree hmk hq
    rcases List.mem_cons.mp (hperm.subset hv) with rfl | hv_rest
    · refine ⟨eqProfFullStep strategy ε p' s, htree', hmk', hstep, ?_, ?_⟩
      · have hopt_le : optMakespan (scaledIdentMatrix (m := m) p') 0 ≤
            (eqProfFullStep strategy ε p' s).lub :=
          hmk' ▸ optMakespan_le (scaledIdentMatrix p') 0 _
        have hc_in : c ∈ (filterEqFullChildren ε (eqProfFullStep strategy ε p' s).lub
            (expandEqChildren ε p' v) (s.seen (v.fixedList.length + 1))).1 := by
          have hgen : ∀ (cs s0 : List (EqNode n m)), c ∈ cs →
              c ∈ (filterEqFullChildren ε (eqProfFullStep strategy ε p' s).lub cs s0).1 := by
            intro cs s0 hmem
            induction cs generalizing s0 with
            | nil => simp at hmem
            | cons a as iha =>
              rw [filterEqFullChildren_cons]
              rcases List.mem_cons.mp hmem with rfl | htail
              · rw [ite_eq_left ⟨hlb.trans_le hopt_le, hbox⟩]; exact List.mem_cons_self
              · split_ifs
                · exact List.mem_cons_of_mem _ (iha _ htail)
                · exact iha _ htail
          exact hgen _ _ hc
        have hlub_eq : (updateBestEqUB s.lub s.bestSched (expandEqChildren ε p' v)).1 =
            (eqProfFullStep strategy ε p' s).lub := by
          simp [eqProfFullStep_def, hpop]
        simp only [eqProfFullStep_def, hpop]
        rw [hlub_eq]
        exact List.mem_append_right _ hc_in
      · have hopt_le : optMakespan (scaledIdentMatrix (m := m) p') 0 ≤
            (eqProfFullStep strategy ε p' s).lub :=
          hmk' ▸ optMakespan_le (scaledIdentMatrix p') 0 _
        have hc_in : c ∈ (filterEqFullChildren ε (eqProfFullStep strategy ε p' s).lub
            (expandEqChildren ε p' v) (s.seen (v.fixedList.length + 1))).1 := by
          have hgen : ∀ (cs s0 : List (EqNode n m)), c ∈ cs →
              c ∈ (filterEqFullChildren ε (eqProfFullStep strategy ε p' s).lub cs s0).1 := by
            intro cs s0 hmem
            induction cs generalizing s0 with
            | nil => simp at hmem
            | cons a as iha =>
              rw [filterEqFullChildren_cons]
              rcases List.mem_cons.mp hmem with rfl | htail
              · rw [ite_eq_left ⟨hlb.trans_le hopt_le, hbox⟩]; exact List.mem_cons_self
              · split_ifs
                · exact List.mem_cons_of_mem _ (iha _ htail)
                · exact iha _ htail
          exact hgen _ _ hc
        have hlub_eq : (updateBestEqUB s.lub s.bestSched (expandEqChildren ε p' v)).1 =
            (eqProfFullStep strategy ε p' s).lub := by
          simp [eqProfFullStep_def, hpop]
        simp only [eqProfFullStep_def, hpop, ↓reduceIte]
        rw [hlub_eq]
        exact (filterEqFullChildren_mem_seen_iff _ _ _ _ c).mpr (.inl hc_in)
    · have hv_in' : v ∈ (eqProfFullStep strategy ε p' s).queue := by
        simp only [eqProfFullStep_def, hpop]; exact List.mem_append_left _ hv_rest
      obtain ⟨s', ht', hm', heq', hcq, hcs⟩ := ih _
        (hwt ▸ queueWeight_eqProfFullStep_lt strategy ε p' s hq htree) htree' hmk' hv_in' rfl
      exact ⟨s', ht', hm', hstep.trans heq', hcq, hcs⟩

/-! ### Airtight Counterexample to Literal Lemma 11 -/

private def eqCexP : Fin 6 → ℕ := ![35, 33, 17, 17, 17, 16]

private lemma eqCex_root_lb :
    partialRealLB (scaledIdentMatrix (m := 2) (fun j => (eqCexP j : ℝ))) 0 = 135 / 2 := by
  let P₀ := scaledIdentMatrix (m := 2) (fun j => (eqCexP j : ℝ))
  refine le_antisymm ?_ ?_
  · refine partialRealLB_le ⟨![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 2, 1 / 2],
        ![7 / 16, 9 / 16]], mem_partialLPMS.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro j i; fin_cases j <;> fin_cases i <;> norm_num
    · intro j i hgt; fin_cases j <;> fin_cases i <;>
        exact absurd hgt (by simp only [scaledIdentMatrix_apply, eqCexP]; norm_num)
    · intro j; fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num)
    · intro i; fin_cases i <;>
        (simp only [Fin.sum_univ_six, scaledIdentMatrix_apply, eqCexP, Pi.zero_apply,
          zero_add]; norm_num)
  · obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P₀ 0
    have hm0 := hx.2.2.2 0; have hm1 := hx.2.2.2 1
    simp only [Fin.sum_univ_six, P₀, scaledIdentMatrix_apply, eqCexP, Pi.zero_apply, zero_add]
      at hm0 hm1
    have h0 : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 0
    have h1 : x 1 0 + x 1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 1
    have h2 : x 2 0 + x 2 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 2
    have h3 : x 3 0 + x 3 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 3
    have h4 : x 4 0 + x 4 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 4
    have h5 : x 5 0 + x 5 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 5
    change (35 : ℝ) * x 0 0 + 33 * x 1 0 + 17 * x 2 0 + 17 * x 3 0 + 17 * x 4 0 + 16 * x 5 0 ≤
      partialRealLB P₀ 0 at hm0
    change (35 : ℝ) * x 0 1 + 33 * x 1 1 + 17 * x 2 1 + 17 * x 3 1 + 17 * x 4 1 + 16 * x 5 1 ≤
      partialRealLB P₀ 0 at hm1
    linarith

private lemma eqCex_scaled_eval (j : Fin 6) :
    scaledIdentReq (m := 2) eqCexP j = (eqCexP j : ℝ) / (135 / 2) := by
  rw [scaledIdentReq_def]
  rw [ite_eq_left_iff.mpr fun h => absurd (by rw [eqCex_root_lb]; norm_num) h, eqCex_root_lb]

private lemma eqCex_optMakespan :
    optMakespan (scaledIdentMatrix (m := 2) (scaledIdentReq (m := 2) eqCexP)) 0 = 136 / 135 := by
  let p' := scaledIdentReq (m := 2) eqCexP
  let P' := scaledIdentMatrix (m := 2) p'
  refine le_antisymm ?_ ?_
  · refine (optMakespan_le P' 0 ![0, 1, 0, 1, 1, 0]).trans (makespan_le_of_forall_le fun i => ?_)
    fin_cases i <;> (
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_six, P',
        scaledIdentMatrix_apply, p', eqCex_scaled_eval]
      simp only [eqCexP]; norm_num)
  · obtain ⟨σ, hσ⟩ := exists_optSchedule P' 0
    rw [← hσ]
    have hge := machineLoad_le_makespan P' 0 σ
    have h0 := hge 0; have h1 := hge 1
    simp only [machineLoad_def, Pi.zero_apply, zero_add, P', scaledIdentMatrix_apply, p',
      eqCex_scaled_eval] at h0 h1
    let S0 : ℕ := ∑ j : Fin 6, if σ j = 0 then eqCexP j else 0
    let S1 : ℕ := ∑ j : Fin 6, if σ j = 1 then eqCexP j else 0
    have hsum_nat : S0 + S1 = 135 := by
      dsimp only [S0, S1]; rw [← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin 6, (if σ j = 0 then eqCexP j else 0) +
          (if σ j = 1 then eqCexP j else 0) = eqCexP j := fun j => by
        rcases (show σ j = 0 ∨ σ j = 1 by have := (σ j).isLt; omega) with hj | hj <;> simp [hj]
      simp_rw [hpt]; decide
    have h0' : (S0 : ℝ) / (135 / 2) ≤ makespan P' 0 σ := by
      have heq : (S0 : ℝ) / (135 / 2) =
          ∑ j : Fin 6, if σ j = 0 then (eqCexP j : ℝ) / (135 / 2) else 0 := by
        dsimp only [S0]; rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [div_eq_mul_inv]
      rw [heq]; exact h0
    have h1' : (S1 : ℝ) / (135 / 2) ≤ makespan P' 0 σ := by
      have heq : (S1 : ℝ) / (135 / 2) =
          ∑ j : Fin 6, if σ j = 1 then (eqCexP j : ℝ) / (135 / 2) else 0 := by
        dsimp only [S1]; rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [div_eq_mul_inv]
      rw [heq]; exact h1
    have hge68 : ((68 : ℕ) : ℝ) / (135 / 2) ≤ makespan P' 0 σ := by
      rcases le_total S0 S1 with hle | hle
      · have h1ge : 68 ≤ S1 := by omega
        have hcast : ((68 : ℕ) : ℝ) ≤ (S1 : ℝ) := Nat.cast_le.mpr h1ge
        exact (div_le_div_of_nonneg_right hcast (by norm_num)).trans h1'
      · have h0ge : 68 ≤ S0 := by omega
        have hcast : ((68 : ℕ) : ℝ) ≤ (S0 : ℝ) := Nat.cast_le.mpr h0ge
        exact (div_le_div_of_nonneg_right hcast (by norm_num)).trans h0'
    norm_num at hge68; linarith

private lemma eqCex_geomRound_vals :
    let p' := scaledIdentReq (m := 2) eqCexP
    geomRound (1 / 4) (p' 0) = 125 / 256 ∧
    geomRound (1 / 4) (p' 1) = 125 / 256 ∧
    geomRound (1 / 4) (p' 2) = 1 / 4 ∧
    geomRound (1 / 4) (p' 3) = 1 / 4 ∧
    geomRound (1 / 4) (p' 4) = 1 / 4 ∧
    ¬ IsBigJob (1 / 4) (p' 5) := by
  intro p'
  have hgr_eq : ∀ (x : ℝ) (k : ℕ), (1 / 4 : ℝ) * (1 + 1 / 4) ^ k ≤ x →
      x < (1 / 4 : ℝ) * (1 + 1 / 4) ^ (k + 1) →
      geomRound (1 / 4) x = (1 / 4 : ℝ) * (1 + 1 / 4) ^ k := fun x k hlo hhi => by
    have hx : (1 / 4 : ℝ) ≤ x :=
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))).trans hlo
    obtain ⟨k', hk', hk'_le, hk'_lt⟩ := geomRound_eq_pow_of_le (by norm_num) hx
    have hkk' : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (1 / 4 : ℝ) * (1 + 1 / 4) ^ (k' + 1) ≤ (1 / 4 : ℝ) * (1 + 1 / 4) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt) (by norm_num)
        linarith
      · have h1 : (1 / 4 : ℝ) * (1 + 1 / 4) ^ (k + 1) ≤ (1 / 4 : ℝ) * (1 + 1 / 4) ^ k' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hgt) (by norm_num)
        linarith
    exact hk'.trans (hkk' ▸ rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hgr_eq (p' 0) 3 (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
      (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)).trans (by norm_num)
  · exact (hgr_eq (p' 1) 3 (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
      (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)).trans (by norm_num)
  · exact (hgr_eq (p' 2) 0 (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
      (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)).trans (by norm_num)
  · exact (hgr_eq (p' 3) 0 (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
      (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)).trans (by norm_num)
  · exact (hgr_eq (p' 4) 0 (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
      (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)).trans (by norm_num)
  · rw [isBigJob_iff]; simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num

private lemma eqCex_pop_head (strategy : SelectionStrategy) {u : EqNode 6 2}
    {us : List (EqNode 6 2)} (hmin : ∀ w ∈ us, u.lb ≤ w.lb) :
    popEqNode strategy (u :: us) = some (u, us) := by
  have hlm : listMinEqLB (u :: us) = u.lb := by
    obtain ⟨v, _, _, hperm, hv⟩ := popEqNode_spec .bestFirst (q := u :: us) (List.cons_ne_nil _ _)
    refine le_antisymm (listMinEqLB_le List.mem_cons_self) ?_
    have hvmem : v ∈ u :: us := hperm.symm.subset List.mem_cons_self
    rcases List.mem_cons.mp hvmem with rfl | hvu
    · exact (hv rfl).le
    · exact (hv rfl) ▸ hmin v hvu
  cases strategy with
  | breadthFirst => exact popEqNode_breadthFirst_cons u us
  | bestFirst => exact popEqNode_bestFirst_cons_of_eq hlm.symm

private lemma exactLoad_sum_eq_sum_fixedJobSet {n : ℕ} (p' : Fin n → ℝ) :
    ∀ (l : List (Fin n × Fin 2)), (l.map Prod.fst).Nodup →
      exactLoad p' l 0 + exactLoad p' l 1 = ∑ j ∈ fixedJobSet l, p' j
  | [], _ => by simp
  | (j, i) :: rest, hnodup => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hj_not : j ∉ fixedJobSet rest := fun h => hnodup.1 (mem_fixedJobSet.mp h)
    rw [exactLoad_cons, exactLoad_cons, fixedJobSet_cons, Finset.sum_insert hj_not,
      ← exactLoad_sum_eq_sum_fixedJobSet p' rest hnodup.2]
    rcases (show i = 0 ∨ i = 1 by have := i.isLt; omega) with rfl | rfl <;>
      · simp only [Fin.reduceEq, ↓reduceIte, zero_add]; ring

private lemma eqCex_lb_eq_one (l : List (Fin 6 × Fin 2)) (hnodup : (l.map Prod.fst).Nodup)
    (h0_le : exactLoad (scaledIdentReq (m := 2) eqCexP) l 0 ≤ 1)
    (h1_le : exactLoad (scaledIdentReq (m := 2) eqCexP) l 1 ≤ 1) :
    (mkEqNode (1 / 4) (scaledIdentReq (m := 2) eqCexP) l).lb = 1 := by
  let p' : Fin 6 → ℝ := scaledIdentReq (m := 2) eqCexP
  have hsum_all : ∑ j : Fin 6, p' j = 2 := by
    simp only [Fin.sum_univ_six, p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num
  have hfixed_sum : exactLoad p' l 0 + exactLoad p' l 1 = ∑ j ∈ fixedJobSet l, p' j :=
    exactLoad_sum_eq_sum_fixedJobSet p' l hnodup
  have hunfixed_sum : ∑ j ∈ (fixedJobSet l)ᶜ, p' j = 2 - exactLoad p' l 0 - exactLoad p' l 1 := by
    have hsplit := Finset.sum_add_sum_compl (fixedJobSet l) p'
    linarith
  have hle1 : ∀ j i, subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i ≤ 1 := by
    intro j i; rw [subProcMatrix_apply]; split_ifs
    · norm_num
    · rw [scaledIdentMatrix_apply]
      fin_cases j <;> (simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
  rw [mkEqNode_lb]
  have hp'_nn : ∀ j, 0 ≤ p' j := fun j => scaledIdentReq_nonneg eqCexP j
  have hP'_nn : ∀ j i, 0 ≤ scaledIdentMatrix (m := 2) p' j i := fun j i => by
    rw [scaledIdentMatrix_apply]; exact hp'_nn j
  refine le_antisymm ?_ ?_
  · by_cases hrem : (2 : ℝ) - exactLoad p' l 0 - exactLoad p' l 1 = 0
    · refine subproblemRealLB_le_of_nonempty
        (fun j i => subProcMatrix_nonneg hP'_nn (fixedJobSet l) j i)
        (fun i => exactLoad_nonneg p' l (fun q _ => hp'_nn q.1) i)
        ⟨fun _ i => if i = 0 then 1 else 0,
        mem_partialLPMS.mpr ⟨fun _ _ => by split_ifs <;> norm_num,
          fun j i hgt => absurd hgt (not_lt.mpr (hle1 j i)),
          fun j => by simp, fun i => ?_⟩⟩
      have hzero_u : ∀ j ∉ fixedJobSet l, p' j = 0 := fun j hj => by
        have hpos : 0 < p' j := by
          fin_cases j <;> (simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
        have hle_sum := Finset.single_le_sum (f := p')
          (fun j' _ => scaledIdentReq_nonneg eqCexP j') (Finset.mem_compl.mpr hj)
        linarith
      have hsum0 : ∑ j : Fin 6, subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i *
          (if i = 0 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          by_cases hf : j ∈ fixedJobSet l
          · simp [subProcMatrix_apply, hf]
          · simp [subProcMatrix_apply, hf, scaledIdentMatrix_apply, hzero_u j hf]
      rw [hsum0, add_zero]
      fin_cases i <;> [exact h0_le; exact h1_le]
    · have hrem_pos : 0 < (2 : ℝ) - exactLoad p' l 0 - exactLoad p' l 1 := by
        have : 0 ≤ (2 : ℝ) - exactLoad p' l 0 - exactLoad p' l 1 := by
          rw [← hunfixed_sum]; exact Finset.sum_nonneg fun j _ => scaledIdentReq_nonneg eqCexP j
        exact lt_of_le_of_ne this (Ne.symm hrem)
      let α : ℝ := (1 - exactLoad p' l 0) / (2 - exactLoad p' l 0 - exactLoad p' l 1)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hrem_pos.le
      have hα1 : α ≤ 1 := (div_le_one hrem_pos).mpr (by linarith)
      refine subproblemRealLB_le_of_nonempty
        (fun j i => subProcMatrix_nonneg hP'_nn (fixedJobSet l) j i)
        (fun i => exactLoad_nonneg p' l (fun q _ => hp'_nn q.1) i)
        ⟨fun _ i => if i = 0 then α else 1 - α,
        mem_partialLPMS.mpr ⟨fun _ i => by split_ifs <;> linarith,
          fun j i hgt => absurd hgt (not_lt.mpr (hle1 j i)),
          fun j => by simp [Fin.sum_univ_two], fun i => ?_⟩⟩
      have hsum_sub : ∀ (c : ℝ),
          ∑ j : Fin 6, subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i * c =
            (2 - exactLoad p' l 0 - exactLoad p' l 1) * c := fun c => by
        rw [← Finset.sum_mul, ← Finset.sum_add_sum_compl (fixedJobSet l),
          Finset.sum_eq_zero fun j hj => by simp [subProcMatrix_apply, hj], zero_add]
        have heq : ∑ j ∈ (fixedJobSet l)ᶜ,
            subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i =
            ∑ j ∈ (fixedJobSet l)ᶜ, p' j :=
          Finset.sum_congr rfl fun j hj => by
            simp [subProcMatrix_apply, Finset.mem_compl.mp hj, scaledIdentMatrix_apply]
        rw [heq, hunfixed_sum]
      rcases (show i = 0 ∨ i = 1 by have := i.isLt; omega) with rfl | rfl
      · simp only [↓reduceIte, hsum_sub]
        have : (2 - exactLoad p' l 0 - exactLoad p' l 1) * α = 1 - exactLoad p' l 0 :=
          mul_div_cancel₀ _ hrem
        linarith
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hsum_sub]
        have : (2 - exactLoad p' l 0 - exactLoad p' l 1) * (1 - α) =
            (2 - exactLoad p' l 0 - exactLoad p' l 1) - (1 - exactLoad p' l 0) := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hrem]
        linarith
  · obtain ⟨y, hy⟩ := nonempty_partialLPMS_subproblemRealLB
      (fun j i => subProcMatrix_nonneg hP'_nn (fixedJobSet l) j i)
      (fun i => exactLoad_nonneg p' l (fun q _ => hp'_nn q.1) i)
    have hm0 := hy.2.2.2 0; have hm1 := hy.2.2.2 1
    have hcomb : (∑ j : Fin 6, subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j 0 *
          y j 0) +
        (∑ j : Fin 6, subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j 1 *
          y j 1) = ∑ j ∈ (fixedJobSet l)ᶜ, p' j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl (fixedJobSet l),
        Finset.sum_eq_zero fun j hj => by simp [subProcMatrix_apply, hj], zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnf : j ∉ fixedJobSet l := Finset.mem_compl.mp hj
      have hrow : y j 0 + y j 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2.2.1 j
      simp only [subProcMatrix_apply, hnf, ↓reduceIte, scaledIdentMatrix_apply]
      linear_combination p' j * hrow
    change exactLoad p' l 0 + ∑ j : Fin 6,
      subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j 0 * y j 0 ≤
      subproblemRealLB (subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l))
        (exactLoad p' l) at hm0
    change exactLoad p' l 1 + ∑ j : Fin 6,
      subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j 1 * y j 1 ≤
      subproblemRealLB (subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l))
        (exactLoad p' l) at hm1
    linarith

private lemma eqCex_branch_0 :
    longestUnfixedBigJob? (1 / 4) (scaledIdentReq (m := 2) eqCexP) ∅ = some 0 := by
  let p' := scaledIdentReq (m := 2) eqCexP
  have hbig0 : IsBigJob (1 / 4) (p' 0) :=
    (isBigJob_iff _ _).mpr (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
  have hne : longestUnfixedBigJob? (1 / 4) p' ∅ ≠ none := by
    rw [ne_eq, longestUnfixedBigJob?_eq_none_iff]
    intro h; exact absurd hbig0 ((not_isBigJob_iff_isSmallJob _ _).mpr (h 0 (by simp)))
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨_, _, hmax⟩ := longestUnfixedBigJob?_eq_some (1 / 4) p' ∅ hj
  have hle := hmax 0 (by simp) hbig0
  have heq : j = 0 := by
    fin_cases j
    · rfl
    all_goals
      exfalso; simp only [p', eqCex_scaled_eval] at hle; simp only [eqCexP] at hle; norm_num at hle
  exact heq ▸ hj

private lemma eqCex_branch_1 :
    longestUnfixedBigJob? (1 / 4) (scaledIdentReq (m := 2) eqCexP) {0} = some 1 := by
  let p' := scaledIdentReq (m := 2) eqCexP
  have hbig1 : IsBigJob (1 / 4) (p' 1) :=
    (isBigJob_iff _ _).mpr (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
  have hne : longestUnfixedBigJob? (1 / 4) p' {0} ≠ none := by
    rw [ne_eq, longestUnfixedBigJob?_eq_none_iff]
    intro h; exact absurd hbig1 ((not_isBigJob_iff_isSmallJob _ _).mpr (h 1 (by decide)))
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hnf, _, hmax⟩ := longestUnfixedBigJob?_eq_some (1 / 4) p' {0} hj
  have hle := hmax 1 (by decide) hbig1
  have heq : j = 1 := by
    fin_cases j
    · exact absurd (by simp) hnf
    · rfl
    all_goals
      exfalso; simp only [p', eqCex_scaled_eval] at hle; simp only [eqCexP] at hle; norm_num at hle
  exact heq ▸ hj

private lemma eqCex_branch_234 {fixed : Finset (Fin 6)} (h0 : (0 : Fin 6) ∈ fixed)
    (h1 : (1 : Fin 6) ∈ fixed) (hex : ∃ j ∈ ({2, 3, 4} : Finset (Fin 6)), j ∉ fixed) :
    ∃ jStar, longestUnfixedBigJob? (1 / 4) (scaledIdentReq (m := 2) eqCexP) fixed = some jStar ∧
      jStar ∉ fixed ∧ (jStar = 2 ∨ jStar = 3 ∨ jStar = 4) := by
  let p' := scaledIdentReq (m := 2) eqCexP
  obtain ⟨j0, hj0_mem, hj0_nf⟩ := hex
  have hbig0 : IsBigJob (1 / 4) (p' j0) := by
    rcases (show j0 = 2 ∨ j0 = 3 ∨ j0 = 4 by simp at hj0_mem; omega) with rfl | rfl | rfl <;>
      exact (isBigJob_iff _ _).mpr
        (by simp only [p', eqCex_scaled_eval]; simp only [eqCexP]; norm_num)
  have hne : longestUnfixedBigJob? (1 / 4) p' fixed ≠ none := by
    rw [ne_eq, longestUnfixedBigJob?_eq_none_iff]
    intro h; exact absurd hbig0 ((not_isBigJob_iff_isSmallJob _ _).mpr (h j0 hj0_nf))
  obtain ⟨jStar, hjStar⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hjs_nf, hjs_big, _⟩ := longestUnfixedBigJob?_eq_some (1 / 4) p' fixed hjStar
  have hmem : jStar = 2 ∨ jStar = 3 ∨ jStar = 4 := by
    fin_cases jStar
    · exact absurd h0 hjs_nf
    · exact absurd h1 hjs_nf
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hjs_big eqCex_geomRound_vals.2.2.2.2.2
  exact ⟨jStar, hjStar, hjs_nf, hmem⟩

/-- Airtight counterexample to the unguarded literal statement of Lemma 11:
on the rescaled identical-machine instance `p' = scaledIdentReq (m := 2) ![35, 33, 17, 17, 17, 16]`
with `ε = 1 / 4`, for BOTH `.bestFirst` and `.breadthFirst` selection strategies, there is a
depth-4 node `c` in `F^{full}_4` (`runEqProfFull`) with `c.lb = 1 < 136 / 135 = OPT` and
`∀ i, c.roundedProfile i ≤ 2 * (1 + ε)^2`, yet `runEqProfUnstopped` (`F^{eq-prof}`) visits NO
`ProfileEquiv`-equivalent node in `seen 4`. -/
theorem repet_literal_counterexample (strategy : SelectionStrategy) :
    let p : Fin 6 → ℕ := ![35, 33, 17, 17, 17, 16]
    let p' := scaledIdentReq (m := 2) p
    let ε : ℝ := 1 / 4
    let full := runEqProfFull strategy ε p' (initEqBBState (m := 2) ε p')
    let pruned := runEqProfUnstopped strategy ε p' (initEqBBState (m := 2) ε p')
    0 < partialRealLB (scaledIdentMatrix (m := 2) (fun j => (p j : ℝ))) 0 ∧
    optMakespan (scaledIdentMatrix (m := 2) p') 0 = 136 / 135 ∧
    ∃ c ∈ full.seen 4,
      c.fixedList.length = 4 ∧
      c.lb < optMakespan (scaledIdentMatrix (m := 2) p') 0 ∧
      (∀ i : Fin 2, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) ∧
      ∀ w ∈ pruned.seen 4, ¬ ProfileEquiv ε w.roundedProfile c.roundedProfile := by
  intro p p' ε full pruned
  have hp'_eval : ∀ j, p' j = (eqCexP j : ℝ) / (135 / 2) := eqCex_scaled_eval
  have hp'_nn : ∀ j, 0 ≤ p' j := scaledIdentReq_nonneg p
  have hp'_pos : ∀ j, 0 < p' j := fun j => by
    fin_cases j <;> (simp only [hp'_eval]; simp only [eqCexP]; norm_num)
  have hp'_le1 : ∀ j, p' j ≤ 1 := fun j => by
    fin_cases j <;> (simp only [hp'_eval]; simp only [eqCexP]; norm_num)
  have hopt : optMakespan (scaledIdentMatrix (m := 2) p') 0 = 136 / 135 := eqCex_optMakespan
  have hpos_root : 0 < partialRealLB (scaledIdentMatrix (m := 2) (fun j => (p j : ℝ))) 0 := by
    change 0 < partialRealLB (scaledIdentMatrix (m := 2) (fun j => (eqCexP j : ℝ))) 0
    rw [eqCex_root_lb]; norm_num
  have hgr0 : geomRound ε (p' 0) = 125 / 256 := eqCex_geomRound_vals.1
  have hgr1 : geomRound ε (p' 1) = 125 / 256 := eqCex_geomRound_vals.2.1
  have hgr_234 : ∀ j : Fin 6, j = 2 ∨ j = 3 ∨ j = 4 →
      p' j = 34 / 135 ∧ geomRound ε (p' j) = 1 / 4 := by
    rintro j (rfl | rfl | rfl)
    · exact ⟨by simp only [hp'_eval]; simp only [eqCexP]; norm_num, eqCex_geomRound_vals.2.2.1⟩
    · exact ⟨by simp only [hp'_eval]; simp only [eqCexP]; norm_num, eqCex_geomRound_vals.2.2.2.1⟩
    · exact ⟨by simp only [hp'_eval]; simp only [eqCexP]; norm_num, eqCex_geomRound_vals.2.2.2.2.1⟩
  have hp0 : p' 0 = 70 / 135 := by simp only [hp'_eval]; simp only [eqCexP]; norm_num
  have hp1 : p' 1 = 66 / 135 := by simp only [hp'_eval]; simp only [eqCexP]; norm_num
  let root := mkEqNode (m := 2) ε p' []
  let v0 := mkEqNode (m := 2) ε p' [(0, 0)]
  let v1 := mkEqNode (m := 2) ε p' [(0, 1)]
  let u0 := mkEqNode (m := 2) ε p' [(1, 0), (0, 0)]
  let u1 := mkEqNode (m := 2) ε p' [(1, 1), (0, 0)]
  have hbr_root : root.branchJob? = some 0 := by rw [mkEqNode_branchJob?]; exact eqCex_branch_0
  have hbr_v0 : v0.branchJob? = some 1 := by
    rw [mkEqNode_branchJob?, show fixedJobSet ([(0, 0)] : List (Fin 6 × Fin 2)) = {0} by decide]
    exact eqCex_branch_1
  obtain ⟨j2, hbr_u1_raw, hj2_nf, hj2_mem⟩ := eqCex_branch_234
    (fixed := fixedJobSet ([(1, 1), (0, 0)] : List (Fin 6 × Fin 2))) (by decide) (by decide)
    ⟨2, by decide, by decide⟩
  have hbr_u1 : u1.branchJob? = some j2 := by rw [mkEqNode_branchJob?]; exact hbr_u1_raw
  have hj2_ne0 : j2 ≠ 0 := by rcases hj2_mem with rfl | rfl | rfl <;> decide
  have hj2_ne1 : j2 ≠ 1 := by rcases hj2_mem with rfl | rfl | rfl <;> decide
  let w0 := mkEqNode (m := 2) ε p' [(j2, 0), (1, 1), (0, 0)]
  let w1 := mkEqNode (m := 2) ε p' [(j2, 1), (1, 1), (0, 0)]
  have hex_j3 : ∃ j ∈ ({2, 3, 4} : Finset (Fin 6)),
      j ∉ fixedJobSet ([(j2, 0), (1, 1), (0, 0)] : List (Fin 6 × Fin 2)) := by
    rcases hj2_mem with rfl | rfl | rfl
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  obtain ⟨j3, hbr_w0_raw, hj3_nf, hj3_mem⟩ := eqCex_branch_234
    (fixed := fixedJobSet ([(j2, 0), (1, 1), (0, 0)] : List (Fin 6 × Fin 2)))
    (by simp [fixedJobSet_cons]) (by simp [fixedJobSet_cons]) hex_j3
  have hfixed_w0_w1 : fixedJobSet ([(j2, 0), (1, 1), (0, 0)] : List (Fin 6 × Fin 2)) =
      fixedJobSet ([(j2, 1), (1, 1), (0, 0)] : List (Fin 6 × Fin 2)) := by
    simp [fixedJobSet_cons]
  have hbr_w0 : w0.branchJob? = some j3 := by rw [mkEqNode_branchJob?]; exact hbr_w0_raw
  have hbr_w1 : w1.branchJob? = some j3 := by
    rw [mkEqNode_branchJob?, ← hfixed_w0_w1]; exact hbr_w0_raw
  have hj3_ne0 : j3 ≠ 0 := by rcases hj3_mem with rfl | rfl | rfl <;> decide
  have hj3_ne1 : j3 ≠ 1 := by rcases hj3_mem with rfl | rfl | rfl <;> decide
  have hj3_nej2 : j3 ≠ j2 := fun h => hj3_nf (by simp [fixedJobSet_cons, h])
  let c00 := mkEqNode (m := 2) ε p' [(j3, 0), (j2, 0), (1, 1), (0, 0)]
  let c01 := mkEqNode (m := 2) ε p' [(j3, 1), (j2, 0), (1, 1), (0, 0)]
  let c11 := mkEqNode (m := 2) ε p' [(j3, 1), (j2, 1), (1, 1), (0, 0)]
  have hpj2 : p' j2 = 34 / 135 := (hgr_234 j2 hj2_mem).1
  have hgrj2 : geomRound ε (p' j2) = 1 / 4 := (hgr_234 j2 hj2_mem).2
  have hpj3 : p' j3 = 34 / 135 := (hgr_234 j3 hj3_mem).1
  have hgrj3 : geomRound ε (p' j3) = 1 / 4 := (hgr_234 j3 hj3_mem).2
  -- Node lower bounds
  have hv0_lb : v0.lb = 1 := eqCex_lb_eq_one [(0, 0)] (by decide)
    (by change exactLoad p' [(0, 0)] 0 ≤ 1; simp [exactLoad_cons, exactLoad_nil, hp0]; norm_num)
    (by change exactLoad p' [(0, 0)] 1 ≤ 1; simp [exactLoad_cons, exactLoad_nil])
  have hu1_lb : u1.lb = 1 := eqCex_lb_eq_one [(1, 1), (0, 0)] (by decide)
    (by change exactLoad p' [(1, 1), (0, 0)] 0 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp0]; norm_num)
    (by change exactLoad p' [(1, 1), (0, 0)] 1 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp1]; norm_num)
  have hw0_lb : w0.lb = 1 := eqCex_lb_eq_one [(j2, 0), (1, 1), (0, 0)]
    (by simp [hj2_ne0, hj2_ne1])
    (by change exactLoad p' [(j2, 0), (1, 1), (0, 0)] 0 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp0, hpj2]; norm_num)
    (by change exactLoad p' [(j2, 0), (1, 1), (0, 0)] 1 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp1]; norm_num)
  have hw1_lb : w1.lb = 1 := eqCex_lb_eq_one [(j2, 1), (1, 1), (0, 0)]
    (by simp [hj2_ne0, hj2_ne1])
    (by change exactLoad p' [(j2, 1), (1, 1), (0, 0)] 0 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp0]; norm_num)
    (by change exactLoad p' [(j2, 1), (1, 1), (0, 0)] 1 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp1, hpj2]; norm_num)
  have hc01_lb : c01.lb = 1 := eqCex_lb_eq_one [(j3, 1), (j2, 0), (1, 1), (0, 0)]
    (by simp [hj3_nej2, hj3_ne1, hj3_ne0, hj2_ne1, hj2_ne0])
    (by change exactLoad p' [(j3, 1), (j2, 0), (1, 1), (0, 0)] 0 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp0, hpj2]; norm_num)
    (by change exactLoad p' [(j3, 1), (j2, 0), (1, 1), (0, 0)] 1 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp1, hpj3]; norm_num)
  have hc11_lb : c11.lb = 1 := eqCex_lb_eq_one [(j3, 1), (j2, 1), (1, 1), (0, 0)]
    (by simp [hj3_nej2, hj3_ne1, hj3_ne0, hj2_ne1, hj2_ne0])
    (by change exactLoad p' [(j3, 1), (j2, 1), (1, 1), (0, 0)] 0 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp0]; norm_num)
    (by change exactLoad p' [(j3, 1), (j2, 1), (1, 1), (0, 0)] 1 ≤ 1
        simp [exactLoad_cons, exactLoad_nil, hp1, hpj2, hpj3]; norm_num)
  -- Forced nodes: u0 has lb = ub = 136/135, c00 has lb = ub = 138/135
  have hu0_lu : u0.lb = 136 / 135 ∧ u0.ub = 136 / 135 := by
    exact mkEqNode_lb_ub_eq_of_forced ε p' [(1, 0), (0, 0)] (by decide) hp'_nn (i₀ := 0) (i₁ := 1)
      (by decide)
      (by simp [exactLoad_cons, exactLoad_nil, hp0, hp1]; norm_num)
      (fun j _ => hp'_pos j)
      (by rw [show (fixedJobSet ([(1, 0), (0, 0)] : List (Fin 6 × Fin 2)))ᶜ =
            {2, 3, 4, 5} by decide]
          simp only [exactLoad_cons, exactLoad_nil, Fin.reduceEq, ↓reduceIte,
            add_zero, zero_add, sum_insert, sum_singleton, mem_insert, mem_singleton, Fin.isValue,
            or_self, not_false_eq_true, hp'_eval]
          simp only [eqCexP]; norm_num)
      (fun j _ => (hp'_le1 j).trans (by norm_num))
  have hc00_lu : c00.lb = 138 / 135 ∧ c00.ub = 138 / 135 := by
    have hrem_sum : ∑ j ∈ (fixedJobSet ([(j3, 0), (j2, 0), (1, 1), (0, 0)] :
        List (Fin 6 × Fin 2)))ᶜ, p' j = 66 / 135 := by
      have htot : ∑ j : Fin 6, p' j = 2 := by
        simp only [Fin.sum_univ_six, hp'_eval]; simp only [eqCexP]; norm_num
      have hfix : ∑ j ∈ fixedJobSet ([(j3, 0), (j2, 0), (1, 1), (0, 0)] :
          List (Fin 6 × Fin 2)), p' j = 204 / 135 := by
        simp only [fixedJobSet_cons, fixedJobSet_nil]
        rw [Finset.sum_insert (by simp [hj3_nej2, hj3_ne1, hj3_ne0]),
          Finset.sum_insert (by simp [hj2_ne1, hj2_ne0]),
          Finset.sum_insert (by decide), Finset.sum_insert (by simp), Finset.sum_empty, add_zero]
        rw [hpj3, hpj2, hp1, hp0]; norm_num
      linarith [Finset.sum_add_sum_compl
        (fixedJobSet ([(j3, 0), (j2, 0), (1, 1), (0, 0)] : List (Fin 6 × Fin 2))) p']
    exact mkEqNode_lb_ub_eq_of_forced ε p' [(j3, 0), (j2, 0), (1, 1), (0, 0)]
      (by simp [hj3_nej2, hj3_ne1, hj3_ne0, hj2_ne1, hj2_ne0]) hp'_nn (i₀ := 0) (i₁ := 1)
      (by decide)
      (by simp [exactLoad_cons, exactLoad_nil, hp0, hpj2, hpj3]; norm_num)
      (fun j _ => hp'_pos j)
      (by simp only [exactLoad_cons, exactLoad_nil, Fin.reduceEq, ↓reduceIte, zero_add, add_zero,
            hp1, hrem_sum]; norm_num)
      (fun j _ => (hp'_le1 j).trans (by norm_num))
  -- Profile box and equivalence facts
  have hv0_box : ∀ i : Fin 2, v0.roundedProfile i ≤ 2 * (1 + ε) ^ 2 := fun i => by
    fin_cases i <;>
      (simp only [v0, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, ε];
        norm_num)
  have hu1_box : ∀ i : Fin 2, u1.roundedProfile i ≤ 2 * (1 + ε) ^ 2 := fun i => by
    fin_cases i <;>
      (simp only [u1, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, hgr1,
        ε]; norm_num)
  have hw0_box : ∀ i : Fin 2, w0.roundedProfile i ≤ 2 * (1 + ε) ^ 2 := fun i => by
    fin_cases i <;>
      (simp only [w0, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, hgr1,
        hgrj2, ε]; norm_num)
  have hw1_box : ∀ i : Fin 2, w1.roundedProfile i ≤ 2 * (1 + ε) ^ 2 := fun i => by
    fin_cases i <;>
      (simp only [w1, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, hgr1,
        hgrj2, ε]; norm_num)
  have hc01_box : ∀ i : Fin 2, c01.roundedProfile i ≤ 2 * (1 + ε) ^ 2 := fun i => by
    fin_cases i <;>
      (simp only [c01, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, hgr1,
        hgrj2, hgrj3, ε]; norm_num)
  have hc11_box : ∀ i : Fin 2, c11.roundedProfile i ≤ 2 * (1 + ε) ^ 2 := fun i => by
    fin_cases i <;>
      (simp only [c11, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, hgr1,
        hgrj2, hgrj3, ε]; norm_num)
  have hswap_v : ProfileEquiv ε v0.roundedProfile v1.roundedProfile :=
    profileEquiv_of_exists_perm ⟨Equiv.swap (0 : Fin 2) 1, fun i => by
      fin_cases i <;> simp [v0, v1, geomRoundLoad_cons, geomRoundLoad_nil, hgr0]⟩
  have hswap_w : ProfileEquiv ε w0.roundedProfile w1.roundedProfile :=
    profileEquiv_of_exists_perm ⟨Equiv.swap (0 : Fin 2) 1, fun i => by
      fin_cases i <;> simp [w0, w1, geomRoundLoad_cons, geomRoundLoad_nil, hgr0, hgr1, hgrj2]⟩
  have hc01_mem : ∀ i : Fin 2, c01.roundedProfile i ∈ identRoundedValues ε := fun i => by
    dsimp only [c01]; rw [mkEqNode_roundedProfile]
    exact geomRoundLoad_mem_identRoundedValues (by norm_num [ε]) p'
      [(j3, 1), (j2, 0), (1, 1), (0, 0)]
      (by intro pair hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · simp [hpj3, ε]; norm_num
          · simp [hpj2, ε]; norm_num
          · simp [hp1, ε]; norm_num
          · simp [hp0, ε]; norm_num)
      i (by simpa [c01] using hc01_box i)
  have hc11_mem : ∀ i : Fin 2, c11.roundedProfile i ∈ identRoundedValues ε := fun i => by
    dsimp only [c11]; rw [mkEqNode_roundedProfile]
    exact geomRoundLoad_mem_identRoundedValues (by norm_num [ε]) p'
      [(j3, 1), (j2, 1), (1, 1), (0, 0)]
      (by intro pair hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · simp [hpj3, ε]; norm_num
          · simp [hpj2, ε]; norm_num
          · simp [hp1, ε]; norm_num
          · simp [hp0, ε]; norm_num)
      i (by simpa [c11] using hc11_box i)
  have hneq_c : ¬ ProfileEquiv ε c01.roundedProfile c11.roundedProfile := by
    intro h
    obtain ⟨π, hπ⟩ := (profileEquiv_iff_exists_perm hc01_mem hc11_mem).mp h
    have h0 := hπ 0
    simp only [c01, c11, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil, hgr0,
      hgr1, hgrj2, hgrj3] at h0
    rcases (show π 0 = 0 ∨ π 0 = 1 by have := (π 0).isLt; omega) with hp | hp
    · rw [hp] at h0; norm_num at h0
    · rw [hp] at h0; norm_num at h0
  -- Child expansion equations
  have hexp_root : expandEqChildren ε p' root = [v0, v1] := by
    rw [expandEqChildren_def, hbr_root]; simp [List.finRange, root, v0, v1]
  have hexp_v0 : expandEqChildren ε p' v0 = [u0, u1] := by
    rw [expandEqChildren_def, hbr_v0]; simp [List.finRange, v0, u0, u1]
  have hexp_u1 : expandEqChildren ε p' u1 = [w0, w1] := by
    rw [expandEqChildren_def, hbr_u1]; simp [List.finRange, u1, w0, w1]
  have hexp_w0 : expandEqChildren ε p' w0 = [c00, c01] := by
    rw [expandEqChildren_def, hbr_w0]; simp [List.finRange, w0, c00, c01]
  have hexp_w1 : expandEqChildren ε p' w1 =
      [mkEqNode (m := 2) ε p' [(j3, 0), (j2, 1), (1, 1), (0, 0)], c11] := by
    rw [expandEqChildren_def, hbr_w1]; simp [List.finRange, w1, c11]
  -- Part 1: trace 4 steps of `runEqProfUnstopped` (`pruned`)
  have hpruned_seen4 : pruned.seen 4 = [c01] ∨ pruned.seen 4 = [] := by
    have hlub_ge_opt : ∀ s' : EqBBState 6 2, EqBBInv ε p' s' → 136 / 135 ≤ s'.lub :=
      fun s' hinv' => hopt ▸ hinv'.lub_eq_makespan.symm ▸
        optMakespan_le (scaledIdentMatrix p') 0 s'.bestSched
    let s0 := initEqBBState (m := 2) ε p'
    have hi0 : EqBBInv ε p' s0 := initEqBBState_inv (m := 2) ε p'
    let s1 := eqProfStep strategy ε p' s0
    have hi1 : EqBBInv ε p' s1 := eqProfStep_preserves_inv strategy ε p' hi0 (by simp [s0])
    have hlub1 : 136 / 135 ≤ s1.lub := hlub_ge_opt s1 hi1
    have hstep0 : s1.queue = [v0] ∧ s1.seen 2 = [] ∧ s1.seen 3 = [] ∧ s1.seen 4 = [] := by
      have hpop : popEqNode strategy s0.queue = some (root, []) := by
        rw [show s0.queue = [root] by simp [s0, root]]
        exact eqCex_pop_head strategy fun _ h => by simp at h
      have hs1_eq : s1 = {
          queue := [] ++ (filterEqChildren ε (updateBestEqUB s0.lub s0.bestSched [v0, v1]).1
            [v0, v1] (s0.seen (root.fixedList.length + 1))).1,
          bestSched := (updateBestEqUB s0.lub s0.bestSched [v0, v1]).2,
          lub := (updateBestEqUB s0.lub s0.bestSched [v0, v1]).1,
          llb := listMinEqLB ([] ++ (filterEqChildren ε
            (updateBestEqUB s0.lub s0.bestSched [v0, v1]).1 [v0, v1]
            (s0.seen (root.fixedList.length + 1))).1),
          processedNodes := s0.processedNodes + 1,
          expanded := root :: s0.expanded,
          seen := fun k => if k = root.fixedList.length + 1 then
            (filterEqChildren ε (updateBestEqUB s0.lub s0.bestSched [v0, v1]).1 [v0, v1]
              (s0.seen (root.fixedList.length + 1))).2 else s0.seen k } := by
        dsimp only [s1]; rw [eqProfStep_def, hpop]; dsimp only; rw [hexp_root]
      have hlub1_eq : (updateBestEqUB s0.lub s0.bestSched [v0, v1]).1 = s1.lub := by rw [hs1_eq]
      have hs0_s1 : s0.seen (root.fixedList.length + 1) = [] := by simp [s0, root]
      have hf : filterEqChildren ε s1.lub [v0, v1] [] = ([v0], [v0]) := by
        rw [filterEqChildren_cons, ite_eq_left ⟨by linarith [hv0_lb, hlub1], hv0_box,
          fun _ h => by simp at h⟩]
        dsimp only
        rw [filterEqChildren_cons, ite_eq_right fun h => h.2.2 v0 List.mem_cons_self hswap_v,
          filterEqChildren_nil]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs1_eq]; simp [hlub1_eq, hs0_s1, hf]
      · rw [hs1_eq]; simp [s0, root]
      · rw [hs1_eq]; simp [s0, root]
      · rw [hs1_eq]; simp [s0, root]
    let s2 := eqProfStep strategy ε p' s1
    have hi2 : EqBBInv ε p' s2 := eqProfStep_preserves_inv strategy ε p' hi1
      (by rw [hstep0.1]; simp)
    have hlub2 : 136 / 135 ≤ s2.lub := hlub_ge_opt s2 hi2
    have hstep1 : s2.queue = [u1] ∧ s2.seen 3 = [] ∧ s2.seen 4 = [] := by
      have hpop : popEqNode strategy s1.queue = some (v0, []) := by
        rw [hstep0.1]; exact eqCex_pop_head strategy fun _ h => by simp at h
      have hs2_eq : s2 = {
          queue := [] ++ (filterEqChildren ε (updateBestEqUB s1.lub s1.bestSched [u0, u1]).1
            [u0, u1] (s1.seen (v0.fixedList.length + 1))).1,
          bestSched := (updateBestEqUB s1.lub s1.bestSched [u0, u1]).2,
          lub := (updateBestEqUB s1.lub s1.bestSched [u0, u1]).1,
          llb := listMinEqLB ([] ++ (filterEqChildren ε
            (updateBestEqUB s1.lub s1.bestSched [u0, u1]).1 [u0, u1]
            (s1.seen (v0.fixedList.length + 1))).1),
          processedNodes := s1.processedNodes + 1,
          expanded := v0 :: s1.expanded,
          seen := fun k => if k = v0.fixedList.length + 1 then
            (filterEqChildren ε (updateBestEqUB s1.lub s1.bestSched [u0, u1]).1 [u0, u1]
              (s1.seen (v0.fixedList.length + 1))).2 else s1.seen k } := by
        dsimp only [s2]; rw [eqProfStep_def, hpop]; dsimp only; rw [hexp_v0]
      have hlub2_eq : (updateBestEqUB s1.lub s1.bestSched [u0, u1]).1 = s2.lub := by rw [hs2_eq]
      have hlub2_u0 : s2.lub ≤ u0.ub :=
        hlub2_eq ▸ updateBestEqUB_le_of_mem _ _ List.mem_cons_self
      have hs1_s2 : s1.seen (v0.fixedList.length + 1) = [] := by simpa [v0] using hstep0.2.1
      have hf : filterEqChildren ε s2.lub [u0, u1] [] = ([u1], [u1]) := by
        rw [filterEqChildren_cons, ite_eq_right fun h => by linarith [h.1, hu0_lu.1, hu0_lu.2],
          filterEqChildren_cons, ite_eq_left ⟨by linarith [hu1_lb, hlub2], hu1_box,
            fun _ h => by simp at h⟩,
          filterEqChildren_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2_eq]; simp [hlub2_eq, hs1_s2, hf]
      · rw [hs2_eq]; simp [v0, hstep0.2.2.1]
      · rw [hs2_eq]; simp [v0, hstep0.2.2.2]
    let s3 := eqProfStep strategy ε p' s2
    have hi3 : EqBBInv ε p' s3 := eqProfStep_preserves_inv strategy ε p' hi2
      (by rw [hstep1.1]; simp)
    have hlub3 : 136 / 135 ≤ s3.lub := hlub_ge_opt s3 hi3
    have hstep2 : s3.queue = [w0] ∧ s3.seen 4 = [] := by
      have hpop : popEqNode strategy s2.queue = some (u1, []) := by
        rw [hstep1.1]; exact eqCex_pop_head strategy fun _ h => by simp at h
      have hs3_eq : s3 = {
          queue := [] ++ (filterEqChildren ε (updateBestEqUB s2.lub s2.bestSched [w0, w1]).1
            [w0, w1] (s2.seen (u1.fixedList.length + 1))).1,
          bestSched := (updateBestEqUB s2.lub s2.bestSched [w0, w1]).2,
          lub := (updateBestEqUB s2.lub s2.bestSched [w0, w1]).1,
          llb := listMinEqLB ([] ++ (filterEqChildren ε
            (updateBestEqUB s2.lub s2.bestSched [w0, w1]).1 [w0, w1]
            (s2.seen (u1.fixedList.length + 1))).1),
          processedNodes := s2.processedNodes + 1,
          expanded := u1 :: s2.expanded,
          seen := fun k => if k = u1.fixedList.length + 1 then
            (filterEqChildren ε (updateBestEqUB s2.lub s2.bestSched [w0, w1]).1 [w0, w1]
              (s2.seen (u1.fixedList.length + 1))).2 else s2.seen k } := by
        dsimp only [s3]; rw [eqProfStep_def, hpop]; dsimp only; rw [hexp_u1]
      have hlub3_eq : (updateBestEqUB s2.lub s2.bestSched [w0, w1]).1 = s3.lub := by rw [hs3_eq]
      have hs2_s3 : s2.seen (u1.fixedList.length + 1) = [] := by simpa [u1] using hstep1.2.1
      have hf : filterEqChildren ε s3.lub [w0, w1] [] = ([w0], [w0]) := by
        rw [filterEqChildren_cons, ite_eq_left ⟨by linarith [hw0_lb, hlub3], hw0_box,
          fun _ h => by simp at h⟩]
        dsimp only
        rw [filterEqChildren_cons, ite_eq_right fun h => h.2.2 w0 List.mem_cons_self hswap_w,
          filterEqChildren_nil]
      refine ⟨?_, ?_⟩
      · rw [hs3_eq]; simp [hlub3_eq, hs2_s3, hf]
      · rw [hs3_eq]; simp [u1, hstep1.2.2]
    let s4 := eqProfStep strategy ε p' s3
    have hi4 : EqBBInv ε p' s4 := eqProfStep_preserves_inv strategy ε p' hi3
      (by rw [hstep2.1]; simp)
    have hlub4 : 136 / 135 ≤ s4.lub := hlub_ge_opt s4 hi4
    have hstep3 : s4.queue = [c01] ∧ s4.seen 4 = [c01] := by
      have hpop : popEqNode strategy s3.queue = some (w0, []) := by
        rw [hstep2.1]; exact eqCex_pop_head strategy fun _ h => by simp at h
      have hs4_eq : s4 = {
          queue := [] ++ (filterEqChildren ε (updateBestEqUB s3.lub s3.bestSched [c00, c01]).1
            [c00, c01] (s3.seen (w0.fixedList.length + 1))).1,
          bestSched := (updateBestEqUB s3.lub s3.bestSched [c00, c01]).2,
          lub := (updateBestEqUB s3.lub s3.bestSched [c00, c01]).1,
          llb := listMinEqLB ([] ++ (filterEqChildren ε
            (updateBestEqUB s3.lub s3.bestSched [c00, c01]).1 [c00, c01]
            (s3.seen (w0.fixedList.length + 1))).1),
          processedNodes := s3.processedNodes + 1,
          expanded := w0 :: s3.expanded,
          seen := fun k => if k = w0.fixedList.length + 1 then
            (filterEqChildren ε (updateBestEqUB s3.lub s3.bestSched [c00, c01]).1 [c00, c01]
              (s3.seen (w0.fixedList.length + 1))).2 else s3.seen k } := by
        dsimp only [s4]; rw [eqProfStep_def, hpop]; dsimp only; rw [hexp_w0]
      have hlub4_eq : (updateBestEqUB s3.lub s3.bestSched [c00, c01]).1 = s4.lub := by rw [hs4_eq]
      have hlub4_0 : s4.lub ≤ c00.ub :=
        hlub4_eq ▸ updateBestEqUB_le_of_mem _ _ List.mem_cons_self
      have hs3_s4 : s3.seen (w0.fixedList.length + 1) = [] := by simpa [w0] using hstep2.2
      have hf : filterEqChildren ε s4.lub [c00, c01] [] = ([c01], [c01]) := by
        rw [filterEqChildren_cons, ite_eq_right fun h => by linarith [h.1, hc00_lu.1, hc00_lu.2],
          filterEqChildren_cons, ite_eq_left ⟨by linarith [hc01_lb, hlub4], hc01_box,
            fun _ h => by simp at h⟩,
          filterEqChildren_nil]
      refine ⟨?_, ?_⟩
      · rw [hs4_eq]; simp [hlub4_eq, hs3_s4, hf]
      · rw [hs4_eq]; dsimp only; rw [hlub4_eq, hs3_s4, hf]; simp [w0]
    have hrun_eq : pruned = runEqProfUnstopped strategy ε p' s4 := by
      dsimp only [pruned]
      rw [runEqProfUnstopped_step strategy ε p' hi0.queue_tree (by simp [s0]),
        runEqProfUnstopped_step strategy ε p' hi1.queue_tree (by rw [hstep0.1]; simp),
        runEqProfUnstopped_step strategy ε p' hi2.queue_tree (by rw [hstep1.1]; simp),
        runEqProfUnstopped_step strategy ε p' hi3.queue_tree (by rw [hstep2.1]; simp)]
    have hc01_len : c01.fixedList.length = 4 := by
      dsimp only [c01]; rw [mkEqNode_fixedList]; rfl
    have hfreeze := runEqProfUnstopped_seen_eq_of_queue_depth_ge strategy ε p' 4 s4 hi4
      (fun u hu => by rw [hstep3.1] at hu; rcases List.mem_singleton.mp hu with rfl; omega)
    exact Or.inl (by rw [hrun_eq, hfreeze, hstep3.2])
  -- Part 2: c11 ∈ full.seen 4 via 4-step path root → v0 → u1 → w1 → c11
  have hfull_mem : c11 ∈ full.seen 4 := by
    let s0 := initEqBBState (m := 2) ε p'
    have ht0 : ∀ u ∈ s0.queue, EqTreeNode ε p' u := (initEqBBState_inv (m := 2) ε p').queue_tree
    have hm0 : s0.lub = makespan (scaledIdentMatrix (m := 2) p') 0 s0.bestSched :=
      (initEqBBState_inv (m := 2) ε p').lub_eq_makespan
    obtain ⟨s1, ht1, hm1, heq1, hv0_q, _⟩ := runEqProfFull_step_expand strategy ε p' ht0 hm0
      (v := root) (by simp [s0, root]) (c := v0) (by rw [hexp_root]; simp)
      (by linarith [hv0_lb, hopt]) hv0_box
    obtain ⟨s2, ht2, hm2, heq2, hu1_q, _⟩ := runEqProfFull_step_expand strategy ε p' ht1 hm1
      hv0_q (c := u1) (by rw [hexp_v0]; simp) (by linarith [hu1_lb, hopt]) hu1_box
    obtain ⟨s3, ht3, hm3, heq3, hw1_q, _⟩ := runEqProfFull_step_expand strategy ε p' ht2 hm2
      hu1_q (c := w1) (by rw [hexp_u1]; simp) (by linarith [hw1_lb, hopt]) hw1_box
    obtain ⟨s4, ht4, hm4, heq4, _, hc11_s⟩ := runEqProfFull_step_expand strategy ε p' ht3 hm3
      hw1_q (c := c11) (by rw [hexp_w1]; simp) (by linarith [hc11_lb, hopt]) hc11_box
    have hfull_eq : full = runEqProfFull strategy ε p' s4 :=
      heq1.trans (heq2.trans (heq3.trans heq4))
    rw [hfull_eq]
    exact mem_runEqProfFull_seen_of_mem strategy ε p' ht4 hm4 (by simpa [w1] using hc11_s)
  have hc11_len : c11.fixedList.length = 4 := by dsimp only [c11]; rw [mkEqNode_fixedList]; rfl
  refine ⟨hpos_root, hopt, c11, hfull_mem, hc11_len, by linarith [hc11_lb, hopt], hc11_box, ?_⟩
  intro w hw
  rcases hpruned_seen4 with h4 | h4
  · rw [h4] at hw; rcases List.mem_singleton.mp hw with rfl; exact hneq_c
  · rw [h4] at hw; simp at hw

/-- Companion full-tree reachability witness for the Lemma 12 (`equal_lb_ub_counterexample`)
instance `p = ![6, 6, 4, 3, 3]`, `m = 2`, `ε = 1 / 20`: both depth-2 nodes `[(1, 1), (0, 0)]` and
`[(1, 0), (0, 1)]` have `lb = 1 < 12 / 11 = optMakespan` and `roundedProfile ≤ 2 * (1 + ε)^2`
along their entire root-to-node paths, so both belong to `F^{full}_2`. -/
theorem equal_lb_ub_counterexample_mem_full :
    let p : Fin 5 → ℕ := ![6, 6, 4, 3, 3]
    let p' := scaledIdentReq (m := 2) p
    let ε : ℝ := 1 / 20
    let u := mkEqNode (m := 2) ε p' [(1, 1), (0, 0)]
    let v := mkEqNode (m := 2) ε p' [(1, 0), (0, 1)]
    let v0 := mkEqNode (m := 2) ε p' [(0, 0)]
    let v1 := mkEqNode (m := 2) ε p' [(0, 1)]
    optMakespan (scaledIdentMatrix (m := 2) p') 0 = 12 / 11 ∧
    v0.lb < optMakespan (scaledIdentMatrix (m := 2) p') 0 ∧
    v1.lb < optMakespan (scaledIdentMatrix (m := 2) p') 0 ∧
    u.lb < optMakespan (scaledIdentMatrix (m := 2) p') 0 ∧
    v.lb < optMakespan (scaledIdentMatrix (m := 2) p') 0 ∧
    (∀ i : Fin 2, u.roundedProfile i ≤ 2 * (1 + ε) ^ 2) ∧
    (∀ i : Fin 2, v.roundedProfile i ≤ 2 * (1 + ε) ^ 2) := by
  intro p p' ε u v v0 v1
  have hP0_lb : partialRealLB (scaledIdentMatrix (m := 2) (fun j => (p j : ℝ))) 0 = 11 := by
    let P₀ := scaledIdentMatrix (m := 2) (fun j => (p j : ℝ))
    refine le_antisymm ?_ ?_
    · refine partialRealLB_le ⟨![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]],
        mem_partialLPMS.mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro j i; fin_cases j <;> fin_cases i <;> norm_num
      · intro j i hgt; fin_cases j <;> fin_cases i <;>
          exact absurd hgt (by simp only [scaledIdentMatrix_apply, p]; norm_num)
      · intro j; fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num)
      · intro i; fin_cases i <;>
          (simp only [Fin.sum_univ_five, scaledIdentMatrix_apply, p]; norm_num)
    · obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P₀ 0
      have hm0 := hx.2.2.2 0; have hm1 := hx.2.2.2 1
      simp only [Fin.sum_univ_five, P₀, scaledIdentMatrix_apply, p, Pi.zero_apply, zero_add]
        at hm0 hm1
      have h0 : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 0
      have h1 : x 1 0 + x 1 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 1
      have h2 : x 2 0 + x 2 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 2
      have h3 : x 3 0 + x 3 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 3
      have h4 : x 4 0 + x 4 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 4
      norm_num at hm0 hm1; linarith
  have hp'_eval : ∀ j, p' j = (p j : ℝ) / 11 := fun j => by
    change scaledIdentReq (m := 2) p j = (p j : ℝ) / 11
    rw [scaledIdentReq_def]
    rw [ite_eq_left_iff.mpr fun h => absurd (by rw [hP0_lb]; norm_num) h, hP0_lb]
  have hp'_nn : ∀ j, 0 ≤ p' j := fun j => scaledIdentReq_nonneg p j
  have hP'_nn : ∀ j i, 0 ≤ scaledIdentMatrix (m := 2) p' j i := fun j i => by
    rw [scaledIdentMatrix_apply]; exact hp'_nn j
  have hopt : optMakespan (scaledIdentMatrix (m := 2) p') 0 = 12 / 11 := by
    let P' := scaledIdentMatrix (m := 2) p'
    refine le_antisymm ?_ ?_
    · refine (optMakespan_le P' 0 ![1, 0, 0, 1, 1]).trans (makespan_le_of_forall_le fun i => ?_)
      fin_cases i <;>
        (simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, P',
          scaledIdentMatrix_apply, hp'_eval, p]; norm_num)
    · obtain ⟨σ, hσ⟩ := exists_optSchedule P' 0
      rw [← hσ]
      have hge := machineLoad_le_makespan P' 0 σ
      have h0 := hge 0; have h1 := hge 1
      simp only [machineLoad_def, Pi.zero_apply, zero_add, Fin.sum_univ_five, P',
        scaledIdentMatrix_apply, hp'_eval, p] at h0 h1
      rcases (show σ 0 = 0 ∨ σ 0 = 1 by have := (σ 0).isLt; omega) with hs0 | hs0 <;>
        rcases (show σ 1 = 0 ∨ σ 1 = 1 by have := (σ 1).isLt; omega) with hs1 | hs1 <;>
        rcases (show σ 2 = 0 ∨ σ 2 = 1 by have := (σ 2).isLt; omega) with hs2 | hs2 <;>
        rcases (show σ 3 = 0 ∨ σ 3 = 1 by have := (σ 3).isLt; omega) with hs3 | hs3 <;>
        rcases (show σ 4 = 0 ∨ σ 4 = 1 by have := (σ 4).isLt; omega) with hs4 | hs4 <;>
        (simp only [hs0, hs1, hs2, hs3, hs4] at h0 h1; norm_num at h0 h1; linarith)
  have hle1 : ∀ (l : List (Fin 5 × Fin 2)) (j : Fin 5) (i : Fin 2),
      subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i ≤ 1 := fun l j i => by
    rw [subProcMatrix_apply]; split_ifs
    · norm_num
    · rw [scaledIdentMatrix_apply]; fin_cases j <;> (simp only [hp'_eval, p]; norm_num)
  have hlb_le1 : ∀ (l : List (Fin 5 × Fin 2)) (x : Fin 5 → Fin 2 → ℝ),
      (∀ j i, 0 ≤ x j i) → (∀ j, ∑ i : Fin 2, x j i = 1) →
      (∀ i, exactLoad p' l i +
        ∑ j : Fin 5, subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i * x j i ≤
          1) → (mkEqNode (m := 2) ε p' l).lb ≤ 1 := fun l x hnn hrow hm => by
    rw [mkEqNode_lb]
    refine subproblemRealLB_le_of_nonempty
      (fun j i => subProcMatrix_nonneg hP'_nn (fixedJobSet l) j i)
      (fun i => exactLoad_nonneg p' l (fun q _ => hp'_nn q.1) i)
      ⟨x, mem_partialLPMS.mpr ⟨hnn, fun j i hgt => ?_, hrow, fun i => ?_⟩⟩
    · exact absurd hgt (not_lt.mpr (hle1 l j i))
    · exact hm i
  have hv0_le : v0.lb ≤ 1 := hlb_le1 [(0, 0)] ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, scaledIdentMatrix_apply, exactLoad_cons,
          exactLoad_nil, fixedJobSet_cons, fixedJobSet_nil, hp'_eval, p]
         norm_num))
  have hv1_le : v1.lb ≤ 1 := hlb_le1 [(0, 1)] ![![1, 0], ![1, 0], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, scaledIdentMatrix_apply, exactLoad_cons,
          exactLoad_nil, fixedJobSet_cons, fixedJobSet_nil, hp'_eval, p]
         norm_num))
  have hu_le : u.lb ≤ 1 := hlb_le1 [(1, 1), (0, 0)]
    ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, scaledIdentMatrix_apply, exactLoad_cons,
          exactLoad_nil, fixedJobSet_cons, fixedJobSet_nil, hp'_eval, p]
         norm_num))
  have hv_le : v.lb ≤ 1 := hlb_le1 [(1, 0), (0, 1)]
    ![![1, 0], ![0, 1], ![1, 0], ![0, 1], ![1 / 3, 2 / 3]]
    (fun j i => by fin_cases j <;> fin_cases i <;> norm_num)
    (fun j => by fin_cases j <;> (simp only [Fin.sum_univ_two]; norm_num))
    (fun i => by
      fin_cases i <;>
        (simp [Fin.sum_univ_five, subProcMatrix_apply, scaledIdentMatrix_apply, exactLoad_cons,
          exactLoad_nil, fixedJobSet_cons, fixedJobSet_nil, hp'_eval, p]
         norm_num))
  have hgr_le : ∀ j : Fin 5, geomRound ε (p' j) ≤ p' j := fun j =>
    geomRound_le (by norm_num [ε]) (by fin_cases j <;> (simp only [hp'_eval, p, ε]; norm_num))
  have hp0 : p' 0 = 6 / 11 := by simp only [hp'_eval, p]; norm_num
  have hp1 : p' 1 = 6 / 11 := by simp only [hp'_eval, p]; norm_num
  refine ⟨hopt, by linarith, by linarith, by linarith, by linarith, fun i => ?_, fun i => ?_⟩
  · rcases (show i = 0 ∨ i = 1 by have := i.isLt; omega) with rfl | rfl <;>
      · simp only [u, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ε]
        linarith [hgr_le 0, hgr_le 1, hp0, hp1]
  · rcases (show i = 0 ∨ i = 1 by have := i.isLt; omega) with rfl | rfl <;>
      · simp only [v, mkEqNode_roundedProfile, geomRoundLoad_cons, geomRoundLoad_nil,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ε]
        linarith [hgr_le 0, hgr_le 1, hp0, hp1]

end Papers.arxiv_2504_15885
