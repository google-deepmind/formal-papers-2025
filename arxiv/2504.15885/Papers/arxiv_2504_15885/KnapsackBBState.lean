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

public import Papers.arxiv_2504_15885.KnapsackBBNode

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Multi-Knapsack Branch-and-Bound State Machine and Approximation Guarantee

Formalization in Lean with standard axioms of the best-first queue operations, branching state
machine, forward tree path navigation, soundness invariants, integer feasibility, and
$\alpha$-approximation guarantee for $A^{\mathrm{knap}}_\alpha$ from Encz, Mastrolilli, and
Vercesi (`arXiv:2504.15885v3`, Section 2.2).

## Main declarations

- **Best-first queue and child expansion**: `listMaxUB`, `extractByUB`, `popBestNode`,
  `updateBestLB`, `expandKnapChildren`.
- **State machine and termination**: `KnapBBState`, `KnapBBResult`, `initKnapBBState`,
  `knapBBStep`, `decidedCount`, `knapQueueWeight`, `knapQueueWeight_step_lt`, `runKnapBBLoop`,
  `toKnapBBResult`, `knapBB`.
- **Path navigation and correctness invariants**: `nodeOfPathFwd`, `KnapBBInv`,
  `root_validKnapNode`, `initKnapBBState_inv`, `knapBBStep_preserves_inv`, `runKnapBBLoop_inv`,
  `knapBB_isIntKnapsackSol`, `knapBB_approx`.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Best-First Queue, State Machine, and Path Navigation -/

section KnapBBAlgorithm

/-- Maximum `ub` value over a list of active B&B nodes (or `0` if empty). -/
def listMaxUB {n m : ℕ} : List (KnapNode n m) → ℝ
  | [] => 0
  | u :: us => us.foldl (fun acc w ↦ max acc w.ub) u.ub

private lemma init_le_foldl_max {n m : ℕ} (us : List (KnapNode n m)) (a : ℝ) :
    a ≤ us.foldl (fun acc w ↦ max acc w.ub) a := by
  induction us generalizing a with
  | nil => exact le_rfl
  | cons u us ih => exact le_trans (le_max_left a u.ub) (ih (max a u.ub))

private lemma le_foldl_max_of_mem {n m : ℕ} {us : List (KnapNode n m)} {u : KnapNode n m}
    (hu : u ∈ us) (a : ℝ) :
    u.ub ≤ us.foldl (fun acc w ↦ max acc w.ub) a := by
  induction us generalizing a with
  | nil => simp at hu
  | cons w ws ih =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact le_trans (le_max_right a u.ub) (init_le_foldl_max ws (max a u.ub))
    · exact ih hmem (max a w.ub)

private lemma exists_eq_foldl_max {n m : ℕ} (us : List (KnapNode n m)) (a : ℝ) :
    us.foldl (fun acc w ↦ max acc w.ub) a = a ∨
      ∃ u ∈ us, u.ub = us.foldl (fun acc w ↦ max acc w.ub) a := by
  induction us generalizing a with
  | nil => exact Or.inl rfl
  | cons w ws ih =>
    rcases ih (max a w.ub) with h | ⟨u, hu, heq⟩
    · rw [List.foldl_cons, h]
      rcases max_cases a w.ub with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · exact Or.inl hmax
      · exact Or.inr ⟨w, List.mem_cons_self, hmax.symm⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩

/-- Every active node in `q` has `u.ub ≤ listMaxUB q`. -/
theorem le_listMaxUB {n m : ℕ} {q : List (KnapNode n m)} {u : KnapNode n m} (hu : u ∈ q) :
    u.ub ≤ listMaxUB q := by
  cases q with
  | nil => simp at hu
  | cons w ws =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact init_le_foldl_max ws u.ub
    · exact le_foldl_max_of_mem hmem w.ub

/-- Every nonempty queue `q` contains a node achieving `listMaxUB q`. -/
theorem exists_mem_eq_listMaxUB {n m : ℕ} {q : List (KnapNode n m)} (hq : q ≠ []) :
    ∃ u ∈ q, u.ub = listMaxUB q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons w ws =>
    rcases exists_eq_foldl_max ws w.ub with h | ⟨u, hu, heq⟩
    · exact ⟨w, List.mem_cons_self, h.symm⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩

/-- Extract the first node in `q` whose `ub` equals `target`. -/
noncomputable def extractByUB {n m : ℕ} (target : ℝ) :
    List (KnapNode n m) → Option (KnapNode n m × List (KnapNode n m))
  | [] => none
  | u :: us =>
    @dite _ (u.ub = target) (Classical.propDecidable _)
      (fun _ ↦ some (u, us))
      (fun _ ↦ match extractByUB target us with
        | none => none
        | some (v, rest) => some (v, u :: rest))

private lemma extractByUB_spec {n m : ℕ} {target : ℝ} {q : List (KnapNode n m)}
    (hex : ∃ u ∈ q, u.ub = target) :
    ∃ v rest, extractByUB target q = some (v, rest) ∧ v.ub = target ∧ q.Perm (v :: rest) := by
  induction q with
  | nil => simp at hex
  | cons u us ih =>
    by_cases hu : u.ub = target
    · exact ⟨u, us, by simp [extractByUB, hu], hu, List.Perm.refl _⟩
    · have hex' : ∃ w ∈ us, w.ub = target := by
        obtain ⟨w, hw, hub⟩ := hex
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact absurd hub hu
        · exact ⟨w, hmem, hub⟩
      obtain ⟨v, rest, hrec, hvub, hperm⟩ := ih hex'
      refine ⟨v, u :: rest, by simp [extractByUB, hu, hrec], hvub, ?_⟩
      exact (hperm.cons u).trans (List.Perm.swap v u rest)

/-- Pop an active node achieving `HUB = listMaxUB q` from the queue. -/
noncomputable def popBestNode {n m : ℕ} (q : List (KnapNode n m)) :
    Option (KnapNode n m × List (KnapNode n m)) :=
  extractByUB (listMaxUB q) q

/-- Any nonempty queue yields a node `v` and remainder `rest` permuting `q` with `v.ub = HUB`. -/
theorem popBestNode_spec {n m : ℕ} {q : List (KnapNode n m)} (hq : q ≠ []) :
    ∃ v rest, popBestNode q = some (v, rest) ∧ q.Perm (v :: rest) ∧ v.ub = listMaxUB q := by
  obtain ⟨v, rest, hpop, hub, hperm⟩ := extractByUB_spec (exists_mem_eq_listMaxUB hq)
  exact ⟨v, rest, hpop, hperm, hub⟩

/-- Update the global incumbent lower bound `HLB` and best integer assignment across `children`.
-/
noncomputable def updateBestLB {n m : ℕ} (hlb : ℝ) (sol : Fin n → Fin m → ℝ) :
    List (KnapNode n m) → ℝ × (Fin n → Fin m → ℝ)
  | [] => (hlb, sol)
  | c :: cs =>
    @dite _ (hlb < c.lb) (Classical.propDecidable _)
      (fun _ ↦ updateBestLB c.lb c.sol cs)
      (fun _ ↦ updateBestLB hlb sol cs)

private lemma le_updateBestLB_init {n m : ℕ} (hlb : ℝ) (sol : Fin n → Fin m → ℝ)
    (cs : List (KnapNode n m)) :
    hlb ≤ (updateBestLB hlb sol cs).1 := by
  induction cs generalizing hlb sol with
  | nil => exact le_rfl
  | cons c cs ih =>
    dsimp only [updateBestLB]
    split_ifs with h
    · exact le_trans (le_of_lt h) (ih c.lb c.sol)
    · exact ih hlb sol

private lemma le_updateBestLB_of_mem {n m : ℕ} (hlb : ℝ) (sol : Fin n → Fin m → ℝ)
    {cs : List (KnapNode n m)} {c : KnapNode n m} (hc : c ∈ cs) :
    c.lb ≤ (updateBestLB hlb sol cs).1 := by
  induction cs generalizing hlb sol with
  | nil => simp at hc
  | cons c' cs ih =>
    dsimp only [updateBestLB]
    rcases List.mem_cons.mp hc with rfl | hmem
    · split_ifs with h
      · exact le_updateBestLB_init c.lb c.sol cs
      · exact le_trans (not_lt.mp h) (le_updateBestLB_init hlb sol cs)
    · split_ifs
      · exact ih c'.lb c'.sol hmem
      · exact ih hlb sol hmem

private lemma updateBestLB_spec {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hlb : ℝ) (sol : Fin n → Fin m → ℝ)
    (cs : List (KnapNode n m)) (hhlb : hlb = knapsackProfit p sol)
    (hcs : ∀ c ∈ cs, c.lb = knapsackProfit p c.sol)
    (hsol : IsIntKnapsackSol C w sol)
    (hcs_sol : ∀ c ∈ cs, IsIntKnapsackSol C w c.sol) :
    (updateBestLB hlb sol cs).1 = knapsackProfit p (updateBestLB hlb sol cs).2 ∧
      IsIntKnapsackSol C w (updateBestLB hlb sol cs).2 := by
  induction cs generalizing hlb sol with
  | nil => exact ⟨hhlb, hsol⟩
  | cons c cs ih =>
    have hc_eq := hcs c List.mem_cons_self
    have hc_sol := hcs_sol c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c'.lb = knapsackProfit p c'.sol :=
      fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')
    have hcs_sol' : ∀ c' ∈ cs, IsIntKnapsackSol C w c'.sol :=
      fun c' hc' ↦ hcs_sol c' (List.mem_cons_of_mem _ hc')
    dsimp only [updateBestLB]
    split_ifs
    · exact ih c.lb c.sol hc_eq hcs' hc_sol hcs_sol'
    · exact ih hlb sol hhlb hcs' hsol hcs_sol'

/-- Generate the `m` feasible left-turn children (assigning `j*` to knapsack `i` when
`w j* ≤ v.remCap i`) and `1` right-turn child (excluding `j*`) for node `v`. -/
noncomputable def expandKnapChildren {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (v : KnapNode n m) : List (KnapNode n m) :=
  match v.branchItem? with
  | none => []
  | some jStar =>
    let leftChildren :=
      ((List.finRange m).filter (fun i ↦ decide (w jStar ≤ v.remCap i))).map
        (fun i ↦ mkKnapNode C w p ((jStar, i) :: v.inc) v.exc)
    let rightChild := mkKnapNode C w p v.inc (insert jStar v.exc)
    leftChildren ++ [rightChild]

/-- Definitional equation for `expandKnapChildren`. -/
theorem expandKnapChildren_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (v : KnapNode n m) :
    expandKnapChildren C w p v =
      match v.branchItem? with
      | none => []
      | some jStar =>
        ((List.finRange m).filter (fun i ↦ decide (w jStar ≤ v.remCap i))).map
          (fun i ↦ mkKnapNode C w p ((jStar, i) :: v.inc) v.exc) ++
            [mkKnapNode C w p v.inc (insert jStar v.exc)] := by rfl

/-- `expandKnapChildren` returns `[]` when `v.branchItem? = none`. -/
theorem expandKnapChildren_eq_none {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hbr : v.branchItem? = none) :
    expandKnapChildren C w p v = [] := by
  simp [expandKnapChildren, hbr]

/-- Explicit child list returned by `expandKnapChildren` when `v.branchItem? = some jStar`. -/
theorem expandKnapChildren_eq_some {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} {jStar : Fin n} (hbr : v.branchItem? = some jStar) :
    expandKnapChildren C w p v =
      ((List.finRange m).filter (fun i ↦ decide (w jStar ≤ v.remCap i))).map
        (fun i ↦ mkKnapNode C w p ((jStar, i) :: v.inc) v.exc) ++
          [mkKnapNode C w p v.inc (insert jStar v.exc)] := by
  simp [expandKnapChildren, hbr]

/-- State of the multi-knapsack branch-and-bound algorithm `A^{knap}_α`. -/
structure KnapBBState (n m : ℕ) where
  /-- Active nodes remaining in the frontier queue. -/
  queue : List (KnapNode n m)
  /-- Best integer feasible solution discovered so far. -/
  bestSol : Fin n → Fin m → ℝ
  /-- Global upper bound `HUB` across active nodes in `queue`. -/
  hub : ℝ
  /-- Global lower bound `HLB` (profit of `bestSol`). -/
  hlb : ℝ
  /-- Number of processed nodes in the branching tree. -/
  processedNodes : ℕ
  /-- List of internal nodes popped and expanded so far. -/
  expanded : List (KnapNode n m)
  /-- List of all tree nodes generated so far (root and all generated children). -/
  generated : List (KnapNode n m)

/-- Output returned by the multi-knapsack branch-and-bound algorithm `knapBB`. -/
structure KnapBBResult (n m : ℕ) where
  /-- Returned integer feasible assignment `x : Fin n → Fin m → ℝ`. -/
  sol : Fin n → Fin m → ℝ
  /-- Final global upper bound `HUB`. -/
  hub : ℝ
  /-- Final global lower bound `HLB`. -/
  hlb : ℝ
  /-- Total number of processed nodes in the branching tree. -/
  processedNodes : ℕ

/-- Initial branch-and-bound state at the root node `(∅, ∅)`. -/
noncomputable def initKnapBBState {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    KnapBBState n m :=
  let root := mkKnapNode C w p [] ∅
  { queue := [root]
    bestSol := root.sol
    hub := root.ub
    hlb := root.lb
    processedNodes := 1
    expanded := []
    generated := [root] }

/-- Definitional characterization of `initKnapBBState`. -/
theorem initKnapBBState_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    initKnapBBState C w p =
      let root := mkKnapNode C w p [] ∅
      { queue := [root], bestSol := root.sol, hub := root.ub, hlb := root.lb,
        processedNodes := 1, expanded := [], generated := [root] } := by rfl

/-- The `generated` list of `initKnapBBState C w p` is `[mkKnapNode C w p [] ∅]`. -/
@[simp] theorem initKnapBBState_generated {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    (initKnapBBState C w p).generated = [mkKnapNode C w p [] ∅] := by rfl

/-- Single iteration of `A^{knap}_α`: pop an active node achieving `HUB`, generate its children,
update `HLB`, prune children with `UB < HLB`, and recompute `HUB`. -/
noncomputable def knapBBStep {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (s : KnapBBState n m) : KnapBBState n m :=
  match popBestNode s.queue with
  | none => s
  | some (v, rest) =>
    let children := expandKnapChildren C w p v
    let (hlb', sol') := updateBestLB s.hlb s.bestSol children
    let unpruned :=
      children.filter (fun c ↦ @decide (hlb' ≤ c.ub) (Classical.propDecidable _))
    let queue' := rest ++ unpruned
    { queue := queue'
      bestSol := sol'
      hub := listMaxUB queue'
      hlb := hlb'
      processedNodes := s.processedNodes + 1
      expanded := v :: s.expanded
      generated := children ++ s.generated }

/-- Definitional characterization of `knapBBStep`. -/
theorem knapBBStep_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (s : KnapBBState n m) :
    knapBBStep C w p s =
      match popBestNode s.queue with
      | none => s
      | some (v, rest) =>
        let children := expandKnapChildren C w p v
        let (hlb', sol') := updateBestLB s.hlb s.bestSol children
        let unpruned :=
          children.filter (fun c ↦ @decide (hlb' ≤ c.ub) (Classical.propDecidable _))
        let queue' := rest ++ unpruned
        { queue := queue', bestSol := sol', hub := listMaxUB queue', hlb := hlb',
          processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
          generated := children ++ s.generated } := by rfl

/-- Generated node list update when `popBestNode s.queue = some (v, rest)`. -/
theorem knapBBStep_generated_of_pop {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {s : KnapBBState n m} {v : KnapNode n m} {rest : List (KnapNode n m)}
    (hpop : popBestNode s.queue = some (v, rest)) :
    (knapBBStep C w p s).generated = expandKnapChildren C w p v ++ s.generated := by
  simp [knapBBStep, hpop]

/-- Number of items fixed or excluded at node `u`. -/
def decidedCount {n m : ℕ} (u : KnapNode n m) : ℕ :=
  (fixedItems u.inc ∪ u.exc).card

/-- Definitional characterization of `decidedCount`. -/
theorem decidedCount_def {n m : ℕ} (u : KnapNode n m) :
    decidedCount u = (fixedItems u.inc ∪ u.exc).card := by rfl

/-- Termination measure for `runKnapBBLoop`: sum of `(m + 2) ^ (n - decidedCount u)` across active
nodes in `q`. -/
def knapQueueWeight (m n : ℕ) (q : List (KnapNode n m)) : ℕ :=
  (q.map (fun u ↦ (m + 2) ^ (n - decidedCount u))).sum

private lemma knapQueueWeight_perm {m n : ℕ} {q₁ q₂ : List (KnapNode n m)} (h : q₁.Perm q₂) :
    knapQueueWeight m n q₁ = knapQueueWeight m n q₂ :=
  (h.map _).sum_eq

private lemma knapQueueWeight_append (m n : ℕ) (q₁ q₂ : List (KnapNode n m)) :
    knapQueueWeight m n (q₁ ++ q₂) = knapQueueWeight m n q₁ + knapQueueWeight m n q₂ := by
  simp [knapQueueWeight]

private lemma decidedCount_child {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {v : KnapNode n m} (hv : ValidKnapNode C w p v) {jStar : Fin n}
    (hj_sub : jStar ∈ v.subItems) :
    (∀ i : Fin m,
      decidedCount (mkKnapNode C w p ((jStar, i) :: v.inc) v.exc) = decidedCount v + 1) ∧
    decidedCount (mkKnapNode C w p v.inc (insert jStar v.exc)) = decidedCount v + 1 ∧
    decidedCount v < n := by
  have hv_eq := ((validKnapNode_iff C w p v).mp hv).1
  have hj_mem := (mem_subItems_iff C w p v.inc v.exc jStar).mp (hv_eq ▸ hj_sub)
  have hj_not_union : jStar ∉ fixedItems v.inc ∪ v.exc :=
    Finset.mem_union.not.mpr (not_or.mpr ⟨hj_mem.1, hj_mem.2.1⟩)
  have hlt : decidedCount v < n := by
    have hsub := Finset.card_le_univ (insert jStar (fixedItems v.inc ∪ v.exc))
    rw [Finset.card_insert_of_notMem hj_not_union, Fintype.card_fin] at hsub
    change decidedCount v + 1 ≤ n at hsub
    omega
  refine ⟨fun i ↦ ?_, ?_, hlt⟩
  · simp only [decidedCount, mkKnapNode_inc, mkKnapNode_exc, fixedItems_cons,
      Finset.insert_union, Finset.card_insert_of_notMem hj_not_union]
  · simp only [decidedCount, mkKnapNode_inc, mkKnapNode_exc, Finset.union_insert,
      Finset.card_insert_of_notMem hj_not_union]

/-- Strict decrease of `knapQueueWeight` along a single `knapBBStep` on a nonempty valid queue. -/
theorem knapQueueWeight_step_lt {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (s : KnapBBState n m) (hne : s.queue ≠ []) (hval : ∀ u ∈ s.queue, ValidKnapNode C w p u) :
    knapQueueWeight m n (knapBBStep C w p s).queue < knapQueueWeight m n s.queue := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popBestNode_spec hne
  have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
  have hv_val : ValidKnapNode C w p v := hval v hv_mem
  have hq_eq : knapQueueWeight m n s.queue =
      (m + 2) ^ (n - decidedCount v) + knapQueueWeight m n rest := by
    rw [knapQueueWeight_perm hperm]; simp [knapQueueWeight]
  have hstep_q : (knapBBStep C w p s).queue =
      rest ++ (expandKnapChildren C w p v).filter
        (fun c ↦ @decide ((updateBestLB s.hlb s.bestSol
          (expandKnapChildren C w p v)).1 ≤ c.ub) (Classical.propDecidable _)) := by
    simp [knapBBStep, hpop]
  rw [hq_eq, hstep_q, knapQueueWeight_append]
  suffices hlt :
      knapQueueWeight m n ((expandKnapChildren C w p v).filter
        (fun c ↦ @decide ((updateBestLB s.hlb s.bestSol
          (expandKnapChildren C w p v)).1 ≤ c.ub) (Classical.propDecidable _))) <
      (m + 2) ^ (n - decidedCount v) by omega
  cases hbr : v.branchItem? with
  | none =>
    simp only [expandKnapChildren, hbr, List.filter_nil, knapQueueWeight, List.map_nil,
      List.sum_nil]
    exact Nat.one_le_pow _ _ (by omega)
  | some jStar =>
    have hj_sub : jStar ∈ v.subItems := mem_subItems_of_branchItem? C w p hv_val hbr
    obtain ⟨hdc_left, hdc_right, hdc_lt⟩ := decidedCount_child C w p hv_val hj_sub
    set children := expandKnapChildren C w p v
    set unpruned := children.filter (fun c ↦ @decide ((updateBestLB s.hlb s.bestSol
      children).1 ≤ c.ub) (Classical.propDecidable _))
    have hterm : ∀ c ∈ unpruned,
        (m + 2) ^ (n - decidedCount c) = (m + 2) ^ (n - decidedCount v - 1) := by
      intro c hc
      have hc_mem : c ∈ children := (List.mem_filter.mp hc).1
      simp only [children, expandKnapChildren, hbr, List.mem_append, List.mem_map,
        List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and,
        List.mem_singleton] at hc_mem
      rcases hc_mem with ⟨i, _, rfl⟩ | rfl
      · rw [hdc_left i, Nat.sub_add_eq]
      · rw [hdc_right, Nat.sub_add_eq]
    have hsum_le : ∀ l : List (KnapNode n m),
        (∀ c ∈ l, (m + 2) ^ (n - decidedCount c) = (m + 2) ^ (n - decidedCount v - 1)) →
        knapQueueWeight m n l ≤ l.length * (m + 2) ^ (n - decidedCount v - 1) := by
      intro l
      induction l with
      | nil => intro _; simp [knapQueueWeight]
      | cons c cs ih =>
        intro hcs
        have hcs' := ih (fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc'))
        dsimp only [knapQueueWeight] at hcs' ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons, hcs c List.mem_cons_self,
          add_mul, one_mul]
        omega
    have hlen_unpruned : unpruned.length ≤ m + 1 := by
      have h1 : unpruned.length ≤ children.length := List.length_filter_le _ _
      have h2 : children.length ≤ m + 1 := by
        simp only [children, expandKnapChildren, hbr, List.length_append, List.length_map,
          List.length_singleton]
        exact Nat.add_le_add_right ((List.length_filter_le _ _).trans (by simp)) 1
      omega
    have hmul_lt : unpruned.length * (m + 2) ^ (n - decidedCount v - 1) <
        (m + 2) * (m + 2) ^ (n - decidedCount v - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.one_le_pow _ _ (by omega))
    have hpow : (m + 2) * (m + 2) ^ (n - decidedCount v - 1) =
        (m + 2) ^ (n - decidedCount v) := by
      have hexp : n - decidedCount v - 1 + 1 = n - decidedCount v := by omega
      rw [mul_comm, ← pow_succ, hexp]
    have hsl := hsum_le unpruned hterm
    omega

/-- Main termination loop of `A^{knap}_α`, stepping while the queue is nonempty and
`HLB < α * HUB`. -/
noncomputable def runKnapBBLoop {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ)
    (s : KnapBBState n m) : KnapBBState n m := by
  classical
  exact if hrun : (∀ u ∈ s.queue, ValidKnapNode C w p u) ∧
      (s.queue ≠ [] ∧ s.hlb < α * s.hub) then
    have hlt : knapQueueWeight m n (knapBBStep C w p s).queue < knapQueueWeight m n s.queue :=
      knapQueueWeight_step_lt C w p s hrun.2.1 hrun.1
    runKnapBBLoop C w p α (knapBBStep C w p s)
  else s
termination_by knapQueueWeight m n s.queue

/-- Convert a final `KnapBBState` into a `KnapBBResult`. -/
def toKnapBBResult {n m : ℕ} (s : KnapBBState n m) : KnapBBResult n m :=
  { sol := s.bestSol, hub := s.hub, hlb := s.hlb, processedNodes := s.processedNodes }

/-- Best-first branch-and-bound PTAS $A^{\mathrm{knap}}_\alpha$ for the `0`-`1` multi-knapsack
problem. -/
noncomputable def knapBB {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ) :
    KnapBBResult n m :=
  toKnapBBResult (runKnapBBLoop C w p α (initKnapBBState C w p))

/-- Solution field of `knapBB` equals `bestSol` of the final `runKnapBBLoop` state. -/
theorem knapBB_sol_eq {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ) :
    (knapBB C w p α).sol = (runKnapBBLoop C w p α (initKnapBBState C w p)).bestSol := by rfl

/-- Processed node count of `knapBB` equals `processedNodes` of the final `runKnapBBLoop` state.
-/
theorem knapBB_processedNodes_eq {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ) :
    (knapBB C w p α).processedNodes =
      (runKnapBBLoop C w p α (initKnapBBState C w p)).processedNodes := by rfl

/-- Forward execution along a branching path of `some i` (left-turn) and `none` (right-turn)
choices starting from node `u`. -/
noncomputable def nodeOfPathFwd {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    KnapNode n m → List (Option (Fin m)) → Option (KnapNode n m)
  | u, [] => some u
  | u, step :: rest =>
    match u.branchItem? with
    | none => none
    | some jStar =>
      match step with
      | some i =>
        @dite _ (w jStar ≤ u.remCap i) (Classical.propDecidable _)
          (fun _ ↦ nodeOfPathFwd C w p (mkKnapNode C w p ((jStar, i) :: u.inc) u.exc) rest)
          (fun _ ↦ none)
      | none => nodeOfPathFwd C w p (mkKnapNode C w p u.inc (insert jStar u.exc)) rest

/-- Path composition property for `nodeOfPathFwd`. -/
theorem nodeOfPathFwd_append {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (u : KnapNode n m) (p₁ p₂ : List (Option (Fin m))) :
    nodeOfPathFwd C w p u (p₁ ++ p₂) =
      match nodeOfPathFwd C w p u p₁ with
      | none => none
      | some w' => nodeOfPathFwd C w p w' p₂ := by
  induction p₁ generalizing u with
  | nil => rfl
  | cons step rest ih =>
    dsimp only [List.cons_append, nodeOfPathFwd]
    rcases hbr : u.branchItem? with _ | jStar
    · rfl
    · rcases step with _ | i
      · exact ih _
      · dsimp only; split_ifs <;> [exact ih _; rfl]

/-- Validity, decided count growth, and inclusion/exclusion monotonicity along `nodeOfPathFwd`. -/
theorem nodeOfPathFwd_spec {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (u : KnapNode n m) {target : KnapNode n m} (hu : ValidKnapNode C w p u)
    (path : List (Option (Fin m))) (h : nodeOfPathFwd C w p u path = some target) :
    ValidKnapNode C w p target ∧
    decidedCount target = decidedCount u + path.length ∧
    fixedItems u.inc ⊆ fixedItems target.inc ∧
    u.exc ⊆ target.exc := by
  induction path generalizing u with
  | nil =>
    simp only [nodeOfPathFwd, Option.some.injEq] at h
    subst h
    exact ⟨hu, rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
  | cons step rest ih =>
    dsimp only [nodeOfPathFwd] at h
    rcases hbr : u.branchItem? with _ | jStar
    · rw [hbr] at h; contradiction
    · rw [hbr] at h
      have hj_sub := mem_subItems_of_branchItem? C w p hu hbr
      rcases step with _ | i
      · have hc_val := validKnapNode_rightChild C w p hu hj_sub
        obtain ⟨ht_val, hlen, hinc_sub, hexc_sub⟩ := ih _ hc_val h
        rw [mkKnapNode_inc] at hinc_sub
        have hexc_u : u.exc ⊆ (mkKnapNode C w p u.inc (insert jStar u.exc)).exc := by
          rw [mkKnapNode_exc]; exact Finset.subset_insert _ _
        have hdc := (decidedCount_child C w p hu hj_sub).2.1
        refine ⟨ht_val, ?_, hinc_sub, Finset.Subset.trans hexc_u hexc_sub⟩
        rw [hlen, hdc]; simp; omega
      · dsimp only at h
        split_ifs at h with hfit
        have hc_val := validKnapNode_leftChild C w p hu hj_sub i hfit
        obtain ⟨ht_val, hlen, hinc_sub, hexc_sub⟩ := ih _ hc_val h
        rw [mkKnapNode_exc] at hexc_sub
        have hinc_u : fixedItems u.inc ⊆
            fixedItems (mkKnapNode C w p ((jStar, i) :: u.inc) u.exc).inc := by
          rw [mkKnapNode_inc, fixedItems_cons]; exact Finset.subset_insert _ _
        have hdc := (decidedCount_child C w p hu hj_sub).1 i
        refine ⟨ht_val, ?_, Finset.Subset.trans hinc_u hinc_sub, hexc_sub⟩
        rw [hlen, hdc]; simp; omega

private lemma mem_inc_of_nodeOfPathFwd {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (u : KnapNode n m) {target : KnapNode n m} (hu : ValidKnapNode C w p u)
    (path : List (Option (Fin m))) (h : nodeOfPathFwd C w p u path = some target) :
    ∀ pair ∈ u.inc, pair ∈ target.inc := by
  induction path generalizing u with
  | nil =>
    simp only [nodeOfPathFwd, Option.some.injEq] at h
    subst h; exact fun _ hp ↦ hp
  | cons step rest ih =>
    dsimp only [nodeOfPathFwd] at h
    rcases hbr : u.branchItem? with _ | jStar
    · rw [hbr] at h; contradiction
    · rw [hbr] at h
      have hj_sub := mem_subItems_of_branchItem? C w p hu hbr
      rcases step with _ | i
      · simpa only [mkKnapNode_inc] using
          ih (mkKnapNode C w p u.inc (insert jStar u.exc))
            (validKnapNode_rightChild C w p hu hj_sub) h
      · dsimp only at h
        split_ifs at h with hfit
        intro pair hp
        exact ih (mkKnapNode C w p ((jStar, i) :: u.inc) u.exc)
          (validKnapNode_leftChild C w p hu hj_sub i hfit) h pair
          (by simp [List.mem_cons_of_mem _ hp])

private lemma eq_of_nodup_mem_inc {n m : ℕ} {l : List (Fin n × Fin m)}
    (hl : (l.map Prod.fst).Nodup) {j : Fin n} {i₁ i₂ : Fin m}
    (h1 : (j, i₁) ∈ l) (h2 : (j, i₂) ∈ l) : i₁ = i₂ := by
  induction l with
  | nil => simp at h1
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
    · exact (Prod.mk.inj h2eq).2.symm
    · exact absurd (List.mem_map.mpr ⟨(j, i₂), h2', rfl⟩) hl.1
    · subst h2eq; exact absurd (List.mem_map.mpr ⟨(j, i₁), h1', rfl⟩) hl.1
    · exact ih hl.2 h1' h2'

/-- Injectivity of `nodeOfPathFwd C w p u` on valid nodes `u`. -/
theorem nodeOfPathFwd_inj {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (u : KnapNode n m) {target : KnapNode n m} (hu : ValidKnapNode C w p u)
    {p₁ p₂ : List (Option (Fin m))}
    (h₁ : nodeOfPathFwd C w p u p₁ = some target)
    (h₂ : nodeOfPathFwd C w p u p₂ = some target) :
    p₁ = p₂ := by
  have hlen : p₁.length = p₂.length := by
    have s₁ := (nodeOfPathFwd_spec C w p u hu p₁ h₁).2.1
    have s₂ := (nodeOfPathFwd_spec C w p u hu p₂ h₂).2.1
    omega
  induction p₁ generalizing u p₂ with
  | nil => cases p₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a₁ r₁ ih =>
    cases p₂ with
    | nil => simp at hlen
    | cons a₂ r₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      dsimp only [nodeOfPathFwd] at h₁ h₂
      rcases hbr : u.branchItem? with _ | jStar
      · rw [hbr] at h₁; contradiction
      · rw [hbr] at h₁ h₂
        have hj_sub := mem_subItems_of_branchItem? C w p hu hbr
        rcases a₁ with _ | i₁ <;> rcases a₂ with _ | i₂
        · congr 1; exact ih _ (validKnapNode_rightChild C w p hu hj_sub) h₁ h₂ hlen
        · dsimp only at h₂; split_ifs at h₂ with hfit
          have s₁ := nodeOfPathFwd_spec C w p _
            (validKnapNode_rightChild C w p hu hj_sub) r₁ h₁
          have s₂ := nodeOfPathFwd_spec C w p _
            (validKnapNode_leftChild C w p hu hj_sub i₂ hfit) r₂ h₂
          have hs₁ := (validKnapNode_iff C w p target).mp s₁.1
          have hj_exc : jStar ∈ target.exc := s₁.2.2.2 (by simp)
          have hj_inc : jStar ∈ fixedItems target.inc := s₂.2.2.1 (by simp)
          exact absurd hj_exc (Finset.disjoint_left.mp hs₁.2.2.1 hj_inc)
        · dsimp only at h₁; split_ifs at h₁ with hfit
          have s₁ := nodeOfPathFwd_spec C w p _
            (validKnapNode_leftChild C w p hu hj_sub i₁ hfit) r₁ h₁
          have s₂ := nodeOfPathFwd_spec C w p _
            (validKnapNode_rightChild C w p hu hj_sub) r₂ h₂
          have hs₁ := (validKnapNode_iff C w p target).mp s₁.1
          have hj_exc : jStar ∈ target.exc := s₂.2.2.2 (by simp)
          have hj_inc : jStar ∈ fixedItems target.inc := s₁.2.2.1 (by simp)
          exact absurd hj_exc (Finset.disjoint_left.mp hs₁.2.2.1 hj_inc)
        · dsimp only at h₁ h₂
          split_ifs at h₁ with hfit₁
          split_ifs at h₂ with hfit₂
          by_cases hi : i₁ = i₂
          · subst hi
            congr 1
            exact ih _ (validKnapNode_leftChild C w p hu hj_sub i₁ hfit₁) h₁ h₂ hlen
          · exfalso
            have c₁ := validKnapNode_leftChild C w p hu hj_sub i₁ hfit₁
            have c₂ := validKnapNode_leftChild C w p hu hj_sub i₂ hfit₂
            have s₁ := nodeOfPathFwd_spec C w p _ c₁ r₁ h₁
            have hs₁ := (validKnapNode_iff C w p target).mp s₁.1
            have hp1 : (jStar, i₁) ∈ target.inc :=
              mem_inc_of_nodeOfPathFwd C w p _ c₁ r₁ h₁ (jStar, i₁) (by simp)
            have hp2 : (jStar, i₂) ∈ target.inc :=
              mem_inc_of_nodeOfPathFwd C w p _ c₂ r₂ h₂ (jStar, i₂) (by simp)
            exact hi (eq_of_nodup_mem_inc hs₁.2.1 hp1 hp2)

/-- Number of left-turn (`some _`) steps in a `nodeOfPathFwd` path equals the gain in
`inc.length`. -/
theorem nodeOfPathFwd_leftTurns {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (u : KnapNode n m) {target : KnapNode n m} (hu : ValidKnapNode C w p u)
    (path : List (Option (Fin m))) (h : nodeOfPathFwd C w p u path = some target) :
    target.inc.length = u.inc.length + (path.filter Option.isSome).length := by
  induction path generalizing u with
  | nil =>
    simp only [nodeOfPathFwd, Option.some.injEq] at h
    subst h; simp
  | cons step rest ih =>
    dsimp only [nodeOfPathFwd] at h
    rcases hbr : u.branchItem? with _ | jStar
    · rw [hbr] at h; contradiction
    · rw [hbr] at h
      have hj_sub := mem_subItems_of_branchItem? C w p hu hbr
      rcases step with _ | i
      · have ih' := ih _ (validKnapNode_rightChild C w p hu hj_sub) h
        simpa [List.filter_cons] using ih'
      · dsimp only at h
        split_ifs at h with hfit
        have ih' := ih _ (validKnapNode_leftChild C w p hu hj_sub i hfit) h
        have hf : ((some i :: rest).filter Option.isSome).length =
            (rest.filter Option.isSome).length + 1 := by simp
        simp only [mkKnapNode_inc, List.length_cons] at ih'
        omega

/-- Full state invariant maintained along every execution of `A^{knap}_α`. -/
def KnapBBInv {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (s : KnapBBState n m) : Prop :=
  (∀ u ∈ s.queue, ValidKnapNode C w p u) ∧ (∀ v ∈ s.expanded, ValidKnapNode C w p v) ∧
  (∀ u ∈ s.generated, ValidKnapNode C w p u) ∧ IsIntKnapsackSol C w s.bestSol ∧
  s.hlb = knapsackProfit p s.bestSol ∧ s.hub = listMaxUB s.queue ∧
  (∀ u ∈ s.queue, u.lb ≤ s.hlb) ∧
  (∀ x : Fin n → Fin m → ℝ, IsIntKnapsackSol C w x →
    knapsackProfit p x ≤ s.hlb ∨ ∃ u ∈ s.queue, ConsistentWithKnap x u.inc u.exc) ∧
  s.processedNodes = 1 + s.expanded.length ∧ s.processedNodes ≤ s.generated.length ∧
  s.queue.Nodup ∧ s.generated.Nodup ∧
  (∀ u ∈ s.queue, u ∈ s.generated) ∧ (∀ v ∈ s.expanded, v ∈ s.generated) ∧
  (∀ v ∈ s.expanded, v ∉ s.queue) ∧
  (∀ u ∈ s.generated, u = mkKnapNode C w p [] ∅ ∨
    ∃ w' ∈ s.expanded, u ∈ expandKnapChildren C w p w') ∧
  (∀ u ∈ s.generated, ∃ path : List (Option (Fin m)),
    nodeOfPathFwd C w p (mkKnapNode C w p [] ∅) path = some u)

/-- Equivalence unfolding `KnapBBInv`. -/
theorem knapBBInv_iff {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (s : KnapBBState n m) :
    KnapBBInv C w p s ↔
      (∀ u ∈ s.queue, ValidKnapNode C w p u) ∧ (∀ v ∈ s.expanded, ValidKnapNode C w p v) ∧
      (∀ u ∈ s.generated, ValidKnapNode C w p u) ∧ IsIntKnapsackSol C w s.bestSol ∧
      s.hlb = knapsackProfit p s.bestSol ∧ s.hub = listMaxUB s.queue ∧
      (∀ u ∈ s.queue, u.lb ≤ s.hlb) ∧
      (∀ x : Fin n → Fin m → ℝ, IsIntKnapsackSol C w x →
        knapsackProfit p x ≤ s.hlb ∨ ∃ u ∈ s.queue, ConsistentWithKnap x u.inc u.exc) ∧
      s.processedNodes = 1 + s.expanded.length ∧ s.processedNodes ≤ s.generated.length ∧
      s.queue.Nodup ∧ s.generated.Nodup ∧
      (∀ u ∈ s.queue, u ∈ s.generated) ∧ (∀ v ∈ s.expanded, v ∈ s.generated) ∧
      (∀ v ∈ s.expanded, v ∉ s.queue) ∧
      (∀ u ∈ s.generated, u = mkKnapNode C w p [] ∅ ∨
        ∃ w' ∈ s.expanded, u ∈ expandKnapChildren C w p w') ∧
      (∀ u ∈ s.generated, ∃ path : List (Option (Fin m)),
        nodeOfPathFwd C w p (mkKnapNode C w p [] ∅) path = some u) := by rfl

/-- The root node `mkKnapNode C w p [] ∅` satisfies `ValidKnapNode`. -/
theorem root_validKnapNode {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    ValidKnapNode C w p (mkKnapNode C w p [] ∅) := by
  rw [validKnapNode_iff]
  exact ⟨by simp, by simp, by simp, fun _ ↦ by simp⟩

/-- The initial state `initKnapBBState C w p` satisfies `KnapBBInv`. -/
theorem initKnapBBState_inv {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    KnapBBInv C w p (initKnapBBState C w p) := by
  have hroot_val := root_validKnapNode C w p
  rw [knapBBInv_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, le_rfl, List.nodup_singleton _,
    List.nodup_singleton _, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; simp only [initKnapBBState, List.mem_singleton] at hu; subst hu; exact hroot_val
  · intro v hv; simp [initKnapBBState] at hv
  · intro u hu; simp only [initKnapBBState, List.mem_singleton] at hu; subst hu; exact hroot_val
  · exact isIntKnapsackSol_of_validKnapNode C w p hroot_val
  · exact (knapsackProfit_sol_eq_lb C w p hroot_val).symm
  · simp [initKnapBBState, listMaxUB]
  · intro u hu; simp only [initKnapBBState, List.mem_singleton] at hu; subst hu; exact le_rfl
  · intro x _; refine Or.inr ⟨mkKnapNode C w p [] ∅, List.mem_cons_self, ?_⟩
    rw [consistentWithKnap_iff]; exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  · intro u hu; exact hu
  · intro v hv; simp [initKnapBBState] at hv
  · intro v hv; simp [initKnapBBState] at hv
  · intro u hu; simp only [initKnapBBState, List.mem_singleton] at hu; exact Or.inl hu
  · intro u hu; simp only [initKnapBBState, List.mem_singleton] at hu; subst hu; exact ⟨[], rfl⟩

/-- Child validity, `subUB` monotonicity, deduplication, and length guarantee for
`expandKnapChildren`. -/
theorem expandKnapChildren_spec {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {v : KnapNode n m} (hv : ValidKnapNode C w p v) :
    (∀ c ∈ expandKnapChildren C w p v, ValidKnapNode C w p c ∧ c.subUB ≤ v.subUB) ∧
    (expandKnapChildren C w p v).Nodup ∧
    (∀ jStar, v.branchItem? = some jStar → 1 ≤ (expandKnapChildren C w p v).length) := by
  cases hbr : v.branchItem? with
  | none => simp [expandKnapChildren, hbr]
  | some jStar =>
    have hj_sub := mem_subItems_of_branchItem? C w p hv hbr
    have hval_sub :
        ∀ c ∈ expandKnapChildren C w p v, ValidKnapNode C w p c ∧ c.subUB ≤ v.subUB := by
      intro c hc
      simp only [expandKnapChildren, hbr, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and, List.mem_singleton] at hc
      rcases hc with ⟨i, hfit, rfl⟩ | rfl
      · exact ⟨validKnapNode_leftChild C w p hv hj_sub i hfit,
          subUB_leftChild_le hm C w p hv hj_sub i hfit⟩
      · exact ⟨validKnapNode_rightChild C w p hv hj_sub, subUB_rightChild_le hm C w p hv jStar⟩
    have hnodup : (expandKnapChildren C w p v).Nodup := by
      simp only [expandKnapChildren, hbr]
      refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
      · refine List.Nodup.map (fun i₁ i₂ heq ↦ ?_) ((List.nodup_finRange m).filter _)
        have hinc := congrArg KnapNode.inc heq
        simp only [mkKnapNode_inc, List.cons.injEq, Prod.mk.injEq] at hinc
        exact hinc.1.2
      · intro c hc_left hc_right
        simp only [List.mem_map] at hc_left
        simp only [List.mem_singleton] at hc_right
        obtain ⟨i, _, rfl⟩ := hc_left
        have hlen := congrArg (fun u : KnapNode n m ↦ u.inc.length) hc_right
        simp only [mkKnapNode_inc, List.length_cons] at hlen
        omega
    refine ⟨hval_sub, hnodup, fun _ _ ↦ ?_⟩
    simp [expandKnapChildren, hbr]

/-- `knapBBStep` preserves `KnapBBInv` when the queue is nonempty and `HLB < α * HUB`. -/
theorem knapBBStep_preserves_inv {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {α : ℝ} {s : KnapBBState n m}
    (hinv : KnapBBInv C w p s) (hne : s.queue ≠ []) (hgap : s.hlb < α * s.hub)
    (hα0 : 0 < α) (hα1 : α < 1) :
    KnapBBInv C w p (knapBBStep C w p s) := by
  obtain ⟨hq_val, hexp_val, hgen_val, hbest_int, hhlb_eq, hhub_eq, hlb_le, hopt,
    hproc_eq, hproc_le, hq_nodup, hgen_nodup, hq_gen, hexp_gen, hexp_disj,
    hgen_from, hgen_path⟩ := hinv
  obtain ⟨v, rest, hpop, hperm, hv_ub⟩ := popBestNode_spec hne
  have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
  have hv_val : ValidKnapNode C w p v := hq_val v hv_mem
  have hv_not_exp : v ∉ s.expanded := fun h ↦ hexp_disj v h hv_mem
  have hvr_nodup : (v :: rest).Nodup := hperm.nodup_iff.mp hq_nodup
  have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hvr_nodup).1
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hvr_nodup).2
  have hrest_mem : ∀ u ∈ rest, u ∈ s.queue ∧ u ≠ v := by
    intro u hu
    refine ⟨hperm.symm.subset (List.mem_cons_of_mem _ hu), fun heq ↦ ?_⟩
    subst heq; exact hv_not_rest hu
  have hv_lb_lt_ub : v.lb < v.ub := by
    have h1 : v.lb ≤ s.hlb := hlb_le v hv_mem
    have h2 : 0 ≤ v.lb := lb_nonneg_of_validKnapNode C w p hv_val
    have h3 : 0 < α * s.hub := lt_of_le_of_lt (le_trans h2 h1) hgap
    have h4 : 0 < s.hub := pos_of_mul_pos_right h3 hα0.le
    have h5 : α * s.hub < s.hub := mul_lt_of_lt_one_left h4 hα1
    linarith
  obtain ⟨jStar, hjStar_br, hjStar_sub, _⟩ :=
    branchItem?_spec_of_lb_lt_ub C w p hv_val hv_lb_lt_ub
  obtain ⟨hch_spec, hch_nodup, hch_len⟩ := expandKnapChildren_spec hm C w p hv_val
  set children := expandKnapChildren C w p v
  set hlb' := (updateBestLB s.hlb s.bestSol children).1
  set sol' := (updateBestLB s.hlb s.bestSol children).2
  set unpruned := children.filter (fun c ↦ @decide (hlb' ≤ c.ub) (Classical.propDecidable _))
  set queue' := rest ++ unpruned
  have hch_eq : ∀ c ∈ children, c.lb = knapsackProfit p c.sol ∧ IsIntKnapsackSol C w c.sol :=
    fun c hc ↦ ⟨(knapsackProfit_sol_eq_lb C w p (hch_spec c hc).1).symm,
      isIntKnapsackSol_of_validKnapNode C w p (hch_spec c hc).1⟩
  obtain ⟨hhlb'_eq, hsol'_int⟩ := updateBestLB_spec C w p s.hlb s.bestSol children hhlb_eq
    (fun c hc ↦ (hch_eq c hc).1) hbest_int (fun c hc ↦ (hch_eq c hc).2)
  have hhlb_le_hlb' : s.hlb ≤ hlb' := le_updateBestLB_init s.hlb s.bestSol children
  have hch_le_hlb' : ∀ c ∈ children, c.lb ≤ hlb' :=
    fun c hc ↦ le_updateBestLB_of_mem s.hlb s.bestSol hc
  obtain ⟨path_v, hpath_v⟩ := hgen_path v (hq_gen v hv_mem)
  have hroot_val := root_validKnapNode C w p
  have hch_path : ∀ c ∈ children, ∃ step : Option (Fin m),
      nodeOfPathFwd C w p (mkKnapNode C w p [] ∅) (path_v ++ [step]) = some c := by
    intro c hc
    simp only [children, expandKnapChildren, hjStar_br, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, List.mem_singleton] at hc
    rcases hc with ⟨i, hfit, rfl⟩ | rfl
    · exact ⟨some i, by rw [nodeOfPathFwd_append, hpath_v]; simp [nodeOfPathFwd, hjStar_br, hfit]⟩
    · exact ⟨none, by rw [nodeOfPathFwd_append, hpath_v]; simp [nodeOfPathFwd, hjStar_br]⟩
  have hdisj_ch_gen : List.Disjoint children s.generated := by
    intro c hc_ch hc_gen
    obtain ⟨step_v, hpc_v⟩ := hch_path c hc_ch
    rcases hgen_from c hc_gen with rfl | ⟨w', hw'_exp, hc_w'⟩
    · have h1 := (nodeOfPathFwd_spec C w p _ hroot_val (path_v ++ [step_v]) hpc_v).2.1
      have h0 : decidedCount (mkKnapNode C w p [] ∅) = 0 := by simp [decidedCount]
      simp only [h0, zero_add, List.length_append, List.length_singleton] at h1
      omega
    · obtain ⟨path_w, hpath_w⟩ := hgen_path w' (hexp_gen w' hw'_exp)
      obtain ⟨jW, hjW_br⟩ : ∃ jW, w'.branchItem? = some jW := by
        cases hbr' : w'.branchItem? with
        | none => simp [expandKnapChildren, hbr'] at hc_w'
        | some jW => exact ⟨jW, rfl⟩
      have hpc_w : ∃ step_w : Option (Fin m),
          nodeOfPathFwd C w p (mkKnapNode C w p [] ∅) (path_w ++ [step_w]) = some c := by
        simp only [expandKnapChildren, hjW_br, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_finRange, decide_eq_true_eq, true_and, List.mem_singleton] at hc_w'
        rcases hc_w' with ⟨i, hfit, rfl⟩ | rfl
        · exact ⟨some i, by
            rw [nodeOfPathFwd_append, hpath_w]; simp [nodeOfPathFwd, hjW_br, hfit]⟩
        · exact ⟨none, by rw [nodeOfPathFwd_append, hpath_w]; simp [nodeOfPathFwd, hjW_br]⟩
      obtain ⟨step_w, hpc_w'⟩ := hpc_w
      have happ := nodeOfPathFwd_inj C w p _ hroot_val hpc_v hpc_w'
      have hlen_eq : path_v.length = path_w.length := by
        have hlen_app := congrArg List.length happ
        simp only [List.length_append, List.length_singleton] at hlen_app
        omega
      have hp_eq : path_v = path_w := (List.append_inj happ hlen_eq).1
      have hvw : v = w' := Option.some.inj (hpath_v.symm.trans (hp_eq ▸ hpath_w))
      exact hv_not_exp (hvw ▸ hw'_exp)
  have hunpr_nodup : unpruned.Nodup := hch_nodup.filter _
  have hdisj_rest_unpr : List.Disjoint rest unpruned := fun u hu_r hu_u ↦
    hdisj_ch_gen (List.mem_filter.mp hu_u).1 (hq_gen u (hrest_mem u hu_r).1)
  have hstep_eq : knapBBStep C w p s =
      { queue := queue', bestSol := sol', hub := listMaxUB queue', hlb := hlb',
        processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
        generated := children ++ s.generated } := by
    simp [knapBBStep, hpop, children, hlb', sol', unpruned, queue']
  rw [hstep_eq, knapBBInv_iff]
  refine ⟨?_, ?_, ?_, hsol'_int, hhlb'_eq, rfl, ?_, ?_, ?_, ?_,
    hrest_nodup.append hunpr_nodup hdisj_rest_unpr,
    hch_nodup.append hgen_nodup hdisj_ch_gen, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact hq_val u (hrest_mem u h).1
    · exact (hch_spec u (List.mem_filter.mp h).1).1
  · intro u hu; rcases List.mem_cons.mp hu with rfl | h
    · exact hv_val
    · exact hexp_val u h
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact (hch_spec u h).1
    · exact hgen_val u h
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact le_trans (hlb_le u (hrest_mem u h).1) hhlb_le_hlb'
    · exact hch_le_hlb' u (List.mem_filter.mp h).1
  · intro x hx
    rcases hopt x hx with hdom | ⟨u, hu_q, hcons⟩
    · exact Or.inl (le_trans hdom hhlb_le_hlb')
    · by_cases huv : u = v
      · obtain rfl := huv
        have hv_iff := (validKnapNode_iff C w p u).mp hv_val
        have hcons_iff := (consistentWithKnap_iff x u.inc u.exc).mp hcons
        by_cases hex_i : ∃ i₀ : Fin m, x jStar i₀ = 1
        · obtain ⟨i₀, hi₀⟩ := hex_i
          have hj_not_fix : jStar ∉ fixedItems u.inc :=
            ((mem_subItems_iff C w p u.inc u.exc jStar).mp (hv_iff.1 ▸ hjStar_sub)).1
          have hfit : w jStar ≤ u.remCap i₀ := by
            have hle := weight_add_usedCap_le_of_consistent C w u.inc hv_iff.2.1 hx hcons_iff.1
              hj_not_fix hi₀
            have hrem_eq : u.remCap i₀ = C i₀ - usedCap w u.inc i₀ := by
              rw [hv_iff.1, mkKnapNode_remCap, mkKnapNode_inc]
            omega
          let c := mkKnapNode C w p ((jStar, i₀) :: u.inc) u.exc
          have hc_ch : c ∈ children := by
            simp only [children, expandKnapChildren, hjStar_br, List.mem_append, List.mem_map,
              List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
            exact Or.inl ⟨i₀, hfit, rfl⟩
          have hcons_c : ConsistentWithKnap x c.inc c.exc := by
            rw [consistentWithKnap_iff]
            refine ⟨fun pair hp ↦ ?_, by simp only [c, mkKnapNode_exc]; exact hcons_iff.2⟩
            simp only [c, mkKnapNode_inc, List.mem_cons] at hp
            rcases hp with rfl | hp_r
            · exact hi₀
            · exact hcons_iff.1 pair hp_r
          by_cases hpr : hlb' ≤ c.ub
          · exact Or.inr ⟨c, List.mem_append_right _
              (List.mem_filter.mpr ⟨hc_ch, decide_eq_true hpr⟩), hcons_c⟩
          · exact Or.inl (le_trans (knapsackProfit_le_ub_of_consistent hm C w p
              (hch_spec c hc_ch).1 hx hcons_c) (not_le.mp hpr).le)
        · push Not at hex_i
          have hx0 : ∀ i : Fin m, x jStar i = 0 := fun i ↦
            (hx.2.2 jStar i).resolve_right (hex_i i)
          let c := mkKnapNode C w p u.inc (insert jStar u.exc)
          have hc_ch : c ∈ children := by simp [children, expandKnapChildren, hjStar_br, c]
          have hcons_c : ConsistentWithKnap x c.inc c.exc := by
            rw [consistentWithKnap_iff]
            refine ⟨by simp only [c, mkKnapNode_inc]; exact hcons_iff.1, fun e he i ↦ ?_⟩
            simp only [c, mkKnapNode_exc, Finset.mem_insert] at he
            rcases he with rfl | he_r
            · exact hx0 i
            · exact hcons_iff.2 e he_r i
          by_cases hpr : hlb' ≤ c.ub
          · exact Or.inr ⟨c, List.mem_append_right _
              (List.mem_filter.mpr ⟨hc_ch, decide_eq_true hpr⟩), hcons_c⟩
          · exact Or.inl (le_trans (knapsackProfit_le_ub_of_consistent hm C w p
              (hch_spec c hc_ch).1 hx hcons_c) (not_le.mp hpr).le)
      · have hu_r : u ∈ rest := by
          rcases List.mem_cons.mp (hperm.subset hu_q) with rfl | hr
          · exact absurd rfl huv
          · exact hr
        exact Or.inr ⟨u, List.mem_append_left _ hu_r, hcons⟩
  · simp [hproc_eq]; omega
  · have h1 : 1 ≤ children.length := hch_len jStar hjStar_br
    simp only [List.length_append]; omega
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_right _ (hq_gen u (hrest_mem u h).1)
    · exact List.mem_append_left _ (List.mem_filter.mp h).1
  · intro u hu; rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_append_right _ (hq_gen u hv_mem)
    · exact List.mem_append_right _ (hexp_gen u h)
  · intro w' hw' hmem; rcases List.mem_cons.mp hw' with rfl | hw'_e
    · rcases List.mem_append.mp hmem with hw_r | hw_u
      · exact hv_not_rest hw_r
      · exact hdisj_ch_gen (List.mem_filter.mp hw_u).1 (hq_gen w' hv_mem)
    · rcases List.mem_append.mp hmem with hw_r | hw_u
      · exact hexp_disj w' hw'_e (hrest_mem w' hw_r).1
      · exact hdisj_ch_gen (List.mem_filter.mp hw_u).1 (hexp_gen w' hw'_e)
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact Or.inr ⟨v, List.mem_cons_self, h⟩
    · rcases hgen_from u h with hroot | ⟨w', hw', hu_w'⟩
      · exact Or.inl hroot
      · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', hu_w'⟩
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · obtain ⟨step, hstep⟩ := hch_path u h; exact ⟨path_v ++ [step], hstep⟩
    · exact hgen_path u h

/-- One-step unfolding of `runKnapBBLoop` when queue validity, nonemptiness, and `HLB < α * HUB`
hold. -/
theorem runKnapBBLoop_step_of_continue {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (α : ℝ) {s : KnapBBState n m} (hval : ∀ u ∈ s.queue, ValidKnapNode C w p u)
    (hne : s.queue ≠ []) (hgap : s.hlb < α * s.hub) :
    runKnapBBLoop C w p α s = runKnapBBLoop C w p α (knapBBStep C w p s) := by
  rw [runKnapBBLoop]; split_ifs with hrun
  · rfl
  · exact absurd ⟨hval, hne, hgap⟩ hrun

/-- Stopping characterization of `runKnapBBLoop` when `s.queue = []` or `α * s.hub ≤ s.hlb`. -/
theorem runKnapBBLoop_stop_of_done {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (α : ℝ) {s : KnapBBState n m} (hstop : s.queue = [] ∨ α * s.hub ≤ s.hlb) :
    runKnapBBLoop C w p α s = s := by
  rw [runKnapBBLoop]; split_ifs with hrun
  · exact absurd hrun.2.2 (not_lt.mpr (hstop.resolve_left hrun.2.1))
  · rfl

/-- Stopping characterization of `runKnapBBLoop` whenever its loop guard fails. -/
theorem runKnapBBLoop_stop_of_not {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (α : ℝ) {s : KnapBBState n m}
    (hnot : ¬ ((∀ u ∈ s.queue, ValidKnapNode C w p u) ∧ s.queue ≠ [] ∧ s.hlb < α * s.hub)) :
    runKnapBBLoop C w p α s = s := by
  rw [runKnapBBLoop]; split_ifs; rfl

/-- `runKnapBBLoop` preserves `KnapBBInv` and terminates with an empty queue or
`α * HUB ≤ HLB`. -/
theorem runKnapBBLoop_inv {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s : KnapBBState n m) (hinv : KnapBBInv C w p s) :
    KnapBBInv C w p (runKnapBBLoop C w p α s) ∧
      ((runKnapBBLoop C w p α s).queue = [] ∨
        α * (runKnapBBLoop C w p α s).hub ≤ (runKnapBBLoop C w p α s).hlb) := by
  suffices h : ∀ wt : ℕ, ∀ s : KnapBBState n m, knapQueueWeight m n s.queue = wt →
      KnapBBInv C w p s →
      KnapBBInv C w p (runKnapBBLoop C w p α s) ∧
        ((runKnapBBLoop C w p α s).queue = [] ∨
          α * (runKnapBBLoop C w p α s).hub ≤ (runKnapBBLoop C w p α s).hlb) from
    h (knapQueueWeight m n s.queue) s rfl hinv
  intro wt
  induction wt using Nat.strong_induction_on with
  | ind wt ih =>
    intro s hwt hinv_s
    by_cases hstop : s.queue = [] ∨ α * s.hub ≤ s.hlb
    · rw [runKnapBBLoop_stop_of_done C w p α hstop]
      exact ⟨hinv_s, hstop⟩
    · have hne : s.queue ≠ [] := fun h ↦ hstop (Or.inl h)
      have hgap : s.hlb < α * s.hub := lt_of_not_ge fun h ↦ hstop (Or.inr h)
      rw [runKnapBBLoop_step_of_continue C w p α hinv_s.1 hne hgap]
      have hlt := knapQueueWeight_step_lt C w p s hne hinv_s.1
      rw [hwt] at hlt
      exact ih _ hlt (knapBBStep C w p s) rfl
        (knapBBStep_preserves_inv hm C w p hinv_s hne hgap hα0 hα1)

/-- Integer feasibility of `knapBB`: for any `0 < m`, `C : Fin m → ℕ`, `w p : Fin n → ℕ`, and
`α : ℝ`, `knapBB C w p α` returns a valid integer feasible solution to `MK_m(C, w, p)`. -/
theorem knapBB_isIntKnapsackSol {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ)
    (w p : Fin n → ℕ) (α : ℝ) :
    IsIntKnapsackSol C w (knapBB C w p α).sol := by
  rw [knapBB_sol_eq]
  suffices h : ∀ wt : ℕ, ∀ s : KnapBBState n m, knapQueueWeight m n s.queue = wt →
      (∀ u ∈ s.queue, ValidKnapNode C w p u) →
      s.hlb = knapsackProfit p s.bestSol →
      IsIntKnapsackSol C w s.bestSol →
      IsIntKnapsackSol C w (runKnapBBLoop C w p α s).bestSol from
    h (knapQueueWeight m n (initKnapBBState C w p).queue) (initKnapBBState C w p) rfl
      (initKnapBBState_inv C w p).1 (initKnapBBState_inv C w p).2.2.2.2.1
      (initKnapBBState_inv C w p).2.2.2.1
  intro wt
  induction wt using Nat.strong_induction_on with
  | ind wt ih =>
    intro s hwt hval hhlb hsol
    rw [runKnapBBLoop]
    split_ifs with hrun
    · obtain ⟨v, rest, hpop, hperm, _⟩ := popBestNode_spec hrun.2.1
      have hv_val := hval v (hperm.symm.subset List.mem_cons_self)
      obtain ⟨hch_spec, _⟩ := expandKnapChildren_spec hm C w p hv_val
      set children := expandKnapChildren C w p v
      have hch_eq : ∀ c ∈ children, c.lb = knapsackProfit p c.sol ∧ IsIntKnapsackSol C w c.sol :=
        fun c hc ↦ ⟨(knapsackProfit_sol_eq_lb C w p (hch_spec c hc).1).symm,
          isIntKnapsackSol_of_validKnapNode C w p (hch_spec c hc).1⟩
      obtain ⟨hhlb', hsol'⟩ := updateBestLB_spec C w p s.hlb s.bestSol children hhlb
        (fun c hc ↦ (hch_eq c hc).1) hsol (fun c hc ↦ (hch_eq c hc).2)
      have hval' : ∀ u ∈ (knapBBStep C w p s).queue, ValidKnapNode C w p u := by
        intro u hu
        simp only [knapBBStep, hpop, List.mem_append, List.mem_filter] at hu
        rcases hu with hu_r | ⟨hu_c, _⟩
        · exact hval u (hperm.symm.subset (List.mem_cons_of_mem _ hu_r))
        · exact (hch_spec u hu_c).1
      have hstep_hlb : (knapBBStep C w p s).hlb = (updateBestLB s.hlb s.bestSol children).1 := by
        simp [knapBBStep, hpop, children]
      have hstep_sol : (knapBBStep C w p s).bestSol =
          (updateBestLB s.hlb s.bestSol children).2 := by
        simp [knapBBStep, hpop, children]
      have hlt := knapQueueWeight_step_lt C w p s hrun.2.1 hrun.1
      rw [hwt] at hlt
      exact ih _ hlt (knapBBStep C w p s) rfl hval'
        (hstep_hlb.trans (hhlb'.trans (congrArg (knapsackProfit p) hstep_sol.symm)))
        (hstep_sol ▸ hsol')
    · exact hsol

/-- Approximation guarantee of `knapBB`: for `0 < m` and `0 < α < 1`, `knapBB C w p α` returns
an integer feasible assignment whose profit is at least `α * knapsackOptProfit C w p`. -/
theorem knapBB_approx {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    knapsackProfit p (knapBB C w p α).sol ≥ α * knapsackOptProfit C w p := by
  obtain ⟨hinv, hstop⟩ := runKnapBBLoop_inv hm C w p hα0 hα1 (initKnapBBState C w p)
    (initKnapBBState_inv C w p)
  set final := runKnapBBLoop C w p α (initKnapBBState C w p)
  obtain ⟨hq_val, _, _, hbest_int, hhlb_eq, hhub_eq, _, hopt, _⟩ := hinv
  rw [knapBB_sol_eq, ← hhlb_eq]
  have hbound : ∀ x : Fin n → Fin m → ℝ, IsIntKnapsackSol C w x →
      knapsackProfit p x ≤ final.hlb / α := by
    intro x hx
    rw [le_div_iff₀ hα0, mul_comm]
    rcases hopt x hx with hdom | ⟨u, hu_q, hcons⟩
    · exact le_trans (mul_le_of_le_one_left (knapsackProfit_nonneg p hx.toFrac.2.2) hα1.le) hdom
    · have hq_ne : final.queue ≠ [] := List.ne_nil_of_mem hu_q
      have hstop_le : α * final.hub ≤ final.hlb := hstop.resolve_left hq_ne
      have hx_ub : knapsackProfit p x ≤ u.ub :=
        knapsackProfit_le_ub_of_consistent hm C w p (hq_val u hu_q) hx hcons
      have hub_le : u.ub ≤ final.hub := by rw [hhub_eq]; exact le_listMaxUB hu_q
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hx_ub hub_le) hα0.le) hstop_le
  have hsup : knapsackOptProfit C w p ≤ final.hlb / α := by
    refine csSup_le ⟨0, fun _ _ ↦ 0, isIntKnapsackSol_zero C w, by simp [knapsackProfit_def]⟩ ?_
    rintro v ⟨x, hx, rfl⟩
    exact hbound x hx
  linarith [(le_div_iff₀ hα0).mp hsup]

end KnapBBAlgorithm

end Papers.arxiv_2504_15885
