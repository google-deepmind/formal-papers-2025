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

public import Papers.arxiv_2504_15885.UnrelatedSchedulingLP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Branch-and-Bound State Machine and Approximation Invariant for Unrelated Scheduling

Formalization in Lean with standard axioms of the branch-and-bound tree, node bounds, state
transitions, and $(1 + \varepsilon)$-approximation invariant for $A^{\mathrm{unrel}}_\varepsilon$
and $A^{\mathrm{BFS\text{-}unrel}}_\varepsilon$ from Encz, Mastrolilli, and Vercesi
(`arXiv:2504.15885v3`, Section 3.2 and Section 7).

## Main declarations

- **Branch-and-bound tree and node bounds**: `maxMinProcFracJob?`, `BBNode`, `mkBBNode`,
  `mkBBNode_lb_le_ub`, `mkBBNode_ub_le`, `IsTreeNode`, and `eq_of_isTreeNode_map_snd_eq`.
- **Queue selection and branch-and-bound algorithms**: `SelectionStrategy`, `listMinLB`, `BBState`,
  `BBResult`, `expandChildren`, `bbStep`, `queueWeight`, `queueWeight_bbStep_lt`, `runBBLoop`,
  `unrelBB`, and `unrelBFSBB`.
- **Shared soundness and $(1 + \varepsilon)$-approximation**: `BBInv`, `initBBState_inv`,
  `bbStep_preserves_inv`, `runBBLoop_inv`, `unrelBB_approx`, and `unrelBFSBB_approx`.

## Source correspondence

- Node lower/upper bounds $LB(v), UB(v)$ and branching variable $j^*$: `BBNode`, `mkBBNode`,
  `mkBBNode_lb_le_ub`, `mkBBNode_ub_le`.
- Best-first and breadth-first algorithms $A^{\mathrm{unrel}}_\varepsilon$ and
  $A^{\mathrm{BFS\text{-}unrel}}_\varepsilon$: `unrelBB`, `unrelBFSBB`, `unrelBB_approx`,
  `unrelBFSBB_approx`.

## Formalization Notes

None in Section 3.2 or Section 7.
-/

@[expose] public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Branch-and-Bound Tree, Nodes, and State Machine -/

/-- Select a fractional job `j* ∈ fracJobs x` maximizing `minProcTime (castProc P) j`, or `none`
when `fracJobs x` is empty. -/
noncomputable def maxMinProcFracJob? {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (x : Fin n → Fin m → ℝ) : Option (Fin n) :=
  if hne : (fracJobs x).Nonempty then
    some (Finset.exists_max_image (fracJobs x) (minProcTime (castProc P)) hne).choose
  else none

/-- Specification of `maxMinProcFracJob?`: when it returns `some jStar`, `jStar ∈ fracJobs x` and
`jStar` maximizes `minProcTime (castProc P)` over `fracJobs x`. -/
theorem maxMinProcFracJob?_eq_some {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (x : Fin n → Fin m → ℝ) {jStar : Fin n} (h : maxMinProcFracJob? P x = some jStar) :
    jStar ∈ fracJobs x ∧
      ∀ j ∈ fracJobs x, minProcTime (castProc P) j ≤ minProcTime (castProc P) jStar := by
  dsimp only [maxMinProcFracJob?] at h
  split_ifs at h with hne
  have hspec := (Finset.exists_max_image (fracJobs x) (minProcTime (castProc P)) hne).choose_spec
  rw [← Option.some.inj h]
  exact hspec

/-- When `maxMinProcFracJob? P x = none`, `fracJobs x` is empty. -/
theorem maxMinProcFracJob?_eq_none {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (x : Fin n → Fin m → ℝ) (h : maxMinProcFracJob? P x = none) :
    fracJobs x = ∅ := by
  dsimp only [maxMinProcFracJob?] at h
  split_ifs at h with hne
  exact Finset.not_nonempty_iff_eq_empty.mp hne

attribute [irreducible] maxMinProcFracJob?

/-- A node of the branch-and-bound search tree for `Rm || C_max`. -/
structure BBNode (n m : ℕ) where
  /-- Chronologically prepended list of fixed `(job, machine)` pairs from the root to this node. -/
  fixedList : List (Fin n × Fin m)
  /-- Set of fixed jobs along the path from the root. -/
  fixedJobs : Finset (Fin n)
  /-- Accumulated machine overhead vector `t_v`. -/
  overhead : Fin m → ℕ
  /-- Subproblem minimal feasible integer makespan lower bound `LB(v) = T'_v`. -/
  lb : ℕ
  /-- Extreme point `x*` of the subproblem LP polytope at threshold `lb`. -/
  vertex : Fin n → Fin m → ℝ
  /-- Complete schedule obtained by keeping fixed assignments and rounding fractional jobs. -/
  sched : Schedule n m
  /-- Makespan upper bound `UB(v)` of `sched`. -/
  ub : ℕ
  /-- Selected fractional branching job maximizing `minProcTime`, or `none` if integral. -/
  branchJob? : Option (Fin n)

/-- Canonical constructor of a `BBNode` from a list of fixed `(job, machine)` pairs. -/
noncomputable def mkBBNode {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (fixedList : List (Fin n × Fin m)) : BBNode n m :=
  let fixed := fixedJobSet fixedList
  let ov := pathOverhead P fixedList
  let lbVal := subproblemLB P fixed ov
  let vtx := subproblemVertex P fixed ov
  let sc := nodeSchedule P fixedList vtx
  { fixedList := fixedList
    fixedJobs := fixed
    overhead := ov
    lb := lbVal
    vertex := vtx
    sched := sc
    ub := natMakespan P sc
    branchJob? := maxMinProcFracJob? P vtx }

/-- Projection `fixedList` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_fixedList {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) : (mkBBNode P l).fixedList = l := rfl

/-- Projection `fixedJobs` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_fixedJobs {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) : (mkBBNode P l).fixedJobs = fixedJobSet l := rfl

/-- Projection `overhead` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_overhead {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) : (mkBBNode P l).overhead = pathOverhead P l := rfl

/-- Projection `lb` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_lb {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) :
    (mkBBNode P l).lb = subproblemLB P (fixedJobSet l) (pathOverhead P l) := rfl

/-- Projection `vertex` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_vertex {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) :
    (mkBBNode P l).vertex = subproblemVertex P (fixedJobSet l) (pathOverhead P l) := rfl

/-- Projection `sched` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_sched {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) :
    (mkBBNode P l).sched = nodeSchedule P l (mkBBNode P l).vertex := rfl

/-- Projection `ub` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_ub {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) :
    (mkBBNode P l).ub = natMakespan P (mkBBNode P l).sched := rfl

/-- Projection `branchJob?` of `mkBBNode P l`. -/
@[simp]
theorem mkBBNode_branchJob? {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) :
    (mkBBNode P l).branchJob? = maxMinProcFracJob? P (mkBBNode P l).vertex := rfl

/-- Two nodes constructed via `mkBBNode P` are equal iff their `fixedList`s are equal. -/
theorem mkBBNode_inj {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {l₁ l₂ : List (Fin n × Fin m)} (h : mkBBNode P l₁ = mkBBNode P l₂) : l₁ = l₂ :=
  congrArg BBNode.fixedList h

/-- At any node `v = mkBBNode P l` with duplicate-free `l`, `v.lb ≤ v.ub`. -/
theorem mkBBNode_lb_le_ub {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) :
    (mkBBNode P l).lb ≤ (mkBBNode P l).ub := by
  have hreal : ((mkBBNode P l).lb : ℝ) ≤ ((mkBBNode P l).ub : ℝ) := by
    have hcons := nodeSchedule_consistent P l hnodup (mkBBNode P l).vertex
    have hle := subproblemLB_le_of_consistent P l hnodup hcons
    simpa [makespan_eq_cast_natMakespan] using hle
  exact Nat.cast_le.mp hreal

/-- At any node `v = mkBBNode P l` with duplicate-free `l`, `v.ub ≤ v.lb + m * minProcTime jStar`
when `v.branchJob? = some jStar`, and `v.ub ≤ v.lb` when `v.branchJob? = none`. -/
theorem mkBBNode_ub_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) :
    match (mkBBNode P l).branchJob? with
    | some jStar =>
        ((mkBBNode P l).ub : ℝ) ≤
          ((mkBBNode P l).lb : ℝ) + (m : ℝ) * minProcTime (castProc P) jStar
    | none =>
        ((mkBBNode P l).ub : ℝ) ≤ ((mkBBNode P l).lb : ℝ) := by
  have hvtx := subproblemVertex_mem_extremePoints P (fixedJobSet l) (pathOverhead P l)
  have hP_sub : ∀ j i, 0 ≤ castProc (subProcTime P (fixedJobSet l)) j i :=
    fun j i => Nat.cast_nonneg _
  have hmk : ((mkBBNode P l).ub : ℝ) =
      makespan (castProc (subProcTime P (fixedJobSet l))) (castOverhead (pathOverhead P l))
        (minProcRounding (castProc (subProcTime P (fixedJobSet l))) (mkBBNode P l).vertex) := by
    simp only [mkBBNode_ub, mkBBNode_sched, mkBBNode_vertex]
    rw [← makespan_eq_cast_natMakespan]
    exact makespan_nodeSchedule_eq P l hnodup _
  cases hbr : (mkBBNode P l).branchJob? with
  | none =>
    simp only [mkBBNode_branchJob?, mkBBNode_vertex] at hbr
    have hemp : fracJobs (subproblemVertex P (fixedJobSet l) (pathOverhead P l)) = ∅ :=
      maxMinProcFracJob?_eq_none P _ hbr
    have hle := makespan_minProcRounding_le_sum hP_sub (extremePoints_subset hvtx)
    rw [hemp, Finset.sum_empty, add_zero] at hle
    change ((mkBBNode P l).ub : ℝ) ≤ ((mkBBNode P l).lb : ℝ)
    rw [hmk]
    exact hle
  | some jStar =>
    simp only [mkBBNode_branchJob?, mkBBNode_vertex] at hbr
    obtain ⟨hjStar_mem, hjStar_max⟩ := maxMinProcFracJob?_eq_some P _ hbr
    have hjStar_unfixed : jStar ∉ fixedJobSet l :=
      fun hj_mem => not_mem_fracJobs_of_fixed P (fixedJobSet l) (castOverhead (pathOverhead P l))
        (subproblemLB P (fixedJobSet l) (pathOverhead P l)) hvtx hj_mem hjStar_mem
    have hmin_eq : minProcTime (castProc (subProcTime P (fixedJobSet l))) =
        fun j => if j ∈ fixedJobSet l then 0 else minProcTime (castProc P) j := by
      ext j
      by_cases hj : j ∈ fixedJobSet l
      · simp only [hj, ↓reduceIte, minProcTime_def]
        split_ifs with hm
        · exact Finset.inf'_eq_of_forall _ _ (fun i _ => by simp [subProcTime_def, hj])
        · exact absurd (NeZero.pos m) hm
      · simp only [hj, ↓reduceIte, minProcTime_def]
        split_ifs with hm
        · refine Finset.inf'_congr ⟨⟨0, hm⟩, Finset.mem_univ _⟩ rfl fun i _ => ?_
          simp [subProcTime_def, hj]
        · exact absurd (NeZero.pos m) hm
    have hjStar_sub : ∀ j ∈ fracJobs (subproblemVertex P (fixedJobSet l) (pathOverhead P l)),
        minProcTime (castProc (subProcTime P (fixedJobSet l))) j ≤
          minProcTime (castProc (subProcTime P (fixedJobSet l))) jStar := by
      intro j hj
      have hj_unfixed : j ∉ fixedJobSet l :=
        fun hj_mem => not_mem_fracJobs_of_fixed P (fixedJobSet l) (castOverhead (pathOverhead P l))
          (subproblemLB P (fixedJobSet l) (pathOverhead P l)) hvtx hj_mem hj
      rw [hmin_eq]
      simp only [hj_unfixed, ↓reduceIte, hjStar_unfixed]
      exact hjStar_max j hj
    obtain ⟨h1, h2⟩ := makespan_minProcRounding_le hP_sub hvtx hjStar_sub
    have hle := le_trans h1 h2
    rw [hmin_eq] at hle
    simp only [hjStar_unfixed, ↓reduceIte] at hle
    change ((mkBBNode P l).ub : ℝ) ≤
      ((mkBBNode P l).lb : ℝ) + (m : ℝ) * minProcTime (castProc P) jStar
    rw [hmk]
    exact hle

/-- Inductive predicate characterizing valid nodes of the branching tree rooted at
`mkBBNode P []`. -/
inductive IsTreeNode {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) : BBNode n m → Prop
  | root : IsTreeNode P (mkBBNode P [])
  | child {u : BBNode n m} {jStar : Fin n} (hu : IsTreeNode P u)
      (hbr : u.branchJob? = some jStar) (i : Fin m) :
      IsTreeNode P (mkBBNode P ((jStar, i) :: u.fixedList))

/-- Every tree node is canonically reconstructed from its `fixedList`. -/
theorem IsTreeNode.eq_mkBBNode {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {u : BBNode n m} (hu : IsTreeNode P u) :
    u = mkBBNode P u.fixedList := by
  cases hu with
  | root => rfl
  | child _ _ _ => rfl

/-- A chosen branching job at a valid tree node is not yet in `u.fixedJobs`. -/
theorem not_mem_fixedJobs_of_branchJob? {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {u : BBNode n m} (hu : IsTreeNode P u) {jStar : Fin n} (hbr : u.branchJob? = some jStar) :
    jStar ∉ u.fixedJobs := by
  rw [hu.eq_mkBBNode] at hbr ⊢
  simp only [mkBBNode_branchJob?, mkBBNode_vertex] at hbr
  have hvtx := subproblemVertex_mem_extremePoints P (fixedJobSet u.fixedList)
    (pathOverhead P u.fixedList)
  obtain ⟨hjStar_mem, _⟩ := maxMinProcFracJob?_eq_some P _ hbr
  exact fun hj_mem => not_mem_fracJobs_of_fixed P _ _ _ hvtx hj_mem hjStar_mem

/-- Every node in the branching tree has a duplicate-free list of fixed jobs. -/
theorem IsTreeNode.nodup {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {u : BBNode n m} (hu : IsTreeNode P u) :
    (u.fixedList.map Prod.fst).Nodup := by
  induction hu with
  | root => simp
  | @child u jStar hu hbr i ih =>
    have hjStar_not_set : jStar ∉ u.fixedJobs := not_mem_fixedJobs_of_branchJob? hu hbr
    have hjStar_not_list : jStar ∉ u.fixedList.map Prod.fst := by
      rw [hu.eq_mkBBNode] at hjStar_not_set
      simpa [fixedJobSet_def] using hjStar_not_set
    simpa using List.nodup_cons.mpr ⟨hjStar_not_list, ih⟩

/-- Two tree nodes with equal machine-choice histories `fixedList.map Prod.snd` are identical. -/
theorem eq_of_isTreeNode_map_snd_eq {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {u w : BBNode n m} (hu : IsTreeNode P u) (hw : IsTreeNode P w)
    (hsnd : u.fixedList.map Prod.snd = w.fixedList.map Prod.snd) :
    u = w := by
  induction hu generalizing w with
  | root =>
    cases hw with
    | root => rfl
    | child _ _ _ => simp at hsnd
  | @child u j₁ hu hbr₁ i₁ ih =>
    cases hw with
    | root => simp at hsnd
    | @child w j₂ hw hbr₂ i₂ =>
      simp only [mkBBNode_fixedList, List.map_cons, List.cons.injEq] at hsnd
      obtain ⟨rfl, htail⟩ := hsnd
      obtain rfl := ih hw htail
      have hj : j₁ = j₂ := Option.some.inj (hbr₁.symm.trans hbr₂)
      subst hj
      rfl

/-- Node selection strategy for the branch-and-bound queue: best-first (`LLB`) or breadth-first. -/
inductive SelectionStrategy
  | bestFirst
  | breadthFirst
  deriving DecidableEq

/-- Minimum `lb` value over a list of active B&B nodes (or `0` if empty). -/
def listMinLB {n m : ℕ} : List (BBNode n m) → ℕ
  | [] => 0
  | u :: us => us.foldl (fun acc w => min acc w.lb) u.lb

private lemma foldl_min_le_init {n m : ℕ} (us : List (BBNode n m)) (a : ℕ) :
    us.foldl (fun acc w => min acc w.lb) a ≤ a := by
  induction us generalizing a with
  | nil => exact le_rfl
  | cons u us ih => exact le_trans (ih (min a u.lb)) (min_le_left a u.lb)

private lemma foldl_min_le_of_mem {n m : ℕ} {us : List (BBNode n m)} {u : BBNode n m}
    (hu : u ∈ us) (a : ℕ) :
    us.foldl (fun acc w => min acc w.lb) a ≤ u.lb := by
  induction us generalizing a with
  | nil => simp at hu
  | cons w ws ih =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact le_trans (foldl_min_le_init ws (min a u.lb)) (min_le_right a u.lb)
    · exact ih hmem (min a w.lb)

private lemma exists_eq_foldl_min {n m : ℕ} (us : List (BBNode n m)) (a : ℕ) :
    us.foldl (fun acc w => min acc w.lb) a = a ∨
      ∃ u ∈ us, u.lb = us.foldl (fun acc w => min acc w.lb) a := by
  induction us generalizing a with
  | nil => exact Or.inl rfl
  | cons w ws ih =>
    rcases ih (min a w.lb) with h | ⟨u, hu, heq⟩
    · rw [List.foldl_cons, h]
      rcases min_cases a w.lb with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl hmin
      · exact Or.inr ⟨w, List.mem_cons_self, hmin.symm⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩

/-- Every active node in `q` has `listMinLB q ≤ u.lb`. -/
theorem listMinLB_le {n m : ℕ} {q : List (BBNode n m)} {u : BBNode n m} (hu : u ∈ q) :
    listMinLB q ≤ u.lb := by
  cases q with
  | nil => simp at hu
  | cons w ws =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact foldl_min_le_init ws u.lb
    · exact foldl_min_le_of_mem hmem w.lb

/-- Every nonempty queue `q` contains a node achieving `listMinLB q`. -/
theorem exists_mem_eq_listMinLB {n m : ℕ} {q : List (BBNode n m)} (hq : q ≠ []) :
    ∃ u ∈ q, u.lb = listMinLB q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons w ws =>
    rcases exists_eq_foldl_min ws w.lb with h | ⟨u, hu, heq⟩
    · exact ⟨w, List.mem_cons_self, h.symm⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩

/-- Extract the first node in `q` whose `lb` equals `target`. -/
def extractByLB {n m : ℕ} (target : ℕ) :
    List (BBNode n m) → Option (BBNode n m × List (BBNode n m))
  | [] => none
  | u :: us =>
    if u.lb = target then some (u, us)
    else match extractByLB target us with
      | none => none
      | some (v, rest) => some (v, u :: rest)

private lemma extractByLB_spec {n m : ℕ} {target : ℕ} {q : List (BBNode n m)}
    (hex : ∃ u ∈ q, u.lb = target) :
    ∃ v rest, extractByLB target q = some (v, rest) ∧ v.lb = target ∧ q.Perm (v :: rest) := by
  induction q with
  | nil => simp at hex
  | cons u us ih =>
    by_cases hu : u.lb = target
    · exact ⟨u, us, by simp [extractByLB, hu], hu, List.Perm.refl _⟩
    · have hex' : ∃ w ∈ us, w.lb = target := by
        obtain ⟨w, hw, hlb⟩ := hex
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact absurd hlb hu
        · exact ⟨w, hmem, hlb⟩
      obtain ⟨v, rest, hrec, hvlb, hperm⟩ := ih hex'
      refine ⟨v, u :: rest, by simp [extractByLB, hu, hrec], hvlb, ?_⟩
      exact (hperm.cons u).trans (List.Perm.swap v u rest)

/-- Pop the next node from the active queue according to `strategy`. -/
def popNode {n m : ℕ} (strategy : SelectionStrategy) (q : List (BBNode n m)) :
    Option (BBNode n m × List (BBNode n m)) :=
  match strategy with
  | .bestFirst => extractByLB (listMinLB q) q
  | .breadthFirst =>
    match q with
    | [] => none
    | v :: rest => some (v, rest)

/-- Definitional unfolding of `popNode`. -/
theorem popNode_def {n m : ℕ} (strategy : SelectionStrategy) (q : List (BBNode n m)) :
    popNode strategy q =
      match strategy with
      | .bestFirst => extractByLB (listMinLB q) q
      | .breadthFirst =>
        match q with
        | [] => none
        | v :: rest => some (v, rest) := rfl

/-- Breadth-first `popNode` on the empty queue returns `none`. -/
@[simp]
theorem popNode_breadthFirst_nil {n m : ℕ} :
    popNode .breadthFirst ([] : List (BBNode n m)) = none := rfl

/-- Breadth-first `popNode` on `v :: rest` pops `v` and leaves `rest`. -/
@[simp]
theorem popNode_breadthFirst_cons {n m : ℕ} (v : BBNode n m) (rest : List (BBNode n m)) :
    popNode .breadthFirst (v :: rest) = some (v, rest) := rfl

/-- Specification of `popNode`: on any nonempty queue, it pops a node `v` leaving `rest` such
that `q.Perm (v :: rest)`, and under best-first selection `v.lb = listMinLB q`. -/
theorem popNode_spec {n m : ℕ} (strategy : SelectionStrategy) {q : List (BBNode n m)}
    (hq : q ≠ []) :
    ∃ v rest, popNode strategy q = some (v, rest) ∧ q.Perm (v :: rest) ∧
      (strategy = .bestFirst → v.lb = listMinLB q) := by
  cases strategy with
  | bestFirst =>
    obtain ⟨v, rest, hpop, hlb, hperm⟩ := extractByLB_spec (exists_mem_eq_listMinLB hq)
    exact ⟨v, rest, hpop, hperm, fun _ => hlb⟩
  | breadthFirst =>
    cases q with
    | nil => exact absurd rfl hq
    | cons v rest =>
      exact ⟨v, rest, rfl, List.Perm.refl _, fun h => by contradiction⟩

/-- Generate the `m` child subproblems of `v` when `v.branchJob? = some jStar` (or `[]` if
`v.branchJob? = none`). -/
noncomputable def expandChildren {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (v : BBNode n m) : List (BBNode n m) :=
  match v.branchJob? with
  | none => []
  | some jStar => (List.finRange m).map (fun i => mkBBNode P ((jStar, i) :: v.fixedList))

/-- Definitional unfolding of `expandChildren`. -/
theorem expandChildren_def {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (v : BBNode n m) :
    expandChildren P v =
      match v.branchJob? with
      | none => []
      | some jStar =>
          (List.finRange m).map (fun i => mkBBNode P ((jStar, i) :: v.fixedList)) := rfl

/-- Update the global upper bound `LUB` and champion schedule across a list of child nodes. -/
def updateBestUB {n m : ℕ} (lub : ℕ) (sched : Schedule n m) :
    List (BBNode n m) → ℕ × Schedule n m
  | [] => (lub, sched)
  | c :: cs =>
    if c.ub < lub then updateBestUB c.ub c.sched cs
    else updateBestUB lub sched cs

/-- The updated `LUB` returned by `updateBestUB lub sched cs` never exceeds `lub`. -/
theorem updateBestUB_le_init {n m : ℕ} (lub : ℕ) (sched : Schedule n m)
    (cs : List (BBNode n m)) :
    (updateBestUB lub sched cs).1 ≤ lub := by
  induction cs generalizing lub sched with
  | nil => exact le_rfl
  | cons c cs ih =>
    dsimp only [updateBestUB]
    split_ifs with h
    · exact le_trans (ih c.ub c.sched) (le_of_lt h)
    · exact ih lub sched

/-- The updated `LUB` returned by `updateBestUB lub sched cs` is at most `c.ub` for every
child `c ∈ cs`. -/
theorem updateBestUB_le_of_mem {n m : ℕ} (lub : ℕ) (sched : Schedule n m)
    {cs : List (BBNode n m)} {c : BBNode n m} (hc : c ∈ cs) :
    (updateBestUB lub sched cs).1 ≤ c.ub := by
  induction cs generalizing lub sched with
  | nil => simp at hc
  | cons c' cs ih =>
    dsimp only [updateBestUB]
    rcases List.mem_cons.mp hc with rfl | hmem
    · split_ifs with h
      · exact updateBestUB_le_init c.ub c.sched cs
      · exact le_trans (updateBestUB_le_init lub sched cs) (not_lt.mp h)
    · split_ifs
      · exact ih c'.ub c'.sched hmem
      · exact ih lub sched hmem

private lemma updateBestUB_spec {n m : ℕ} (P : Fin n → Fin m → ℕ)
    (lub : ℕ) (sched : Schedule n m) (cs : List (BBNode n m))
    (hlub : (lub : ℝ) = makespan (castProc P) 0 sched)
    (hcs : ∀ c ∈ cs, (c.ub : ℝ) = makespan (castProc P) 0 c.sched) :
    ((updateBestUB lub sched cs).1 : ℝ) =
      makespan (castProc P) 0 (updateBestUB lub sched cs).2 ∧
    ((updateBestUB lub sched cs).1 = lub ∨
      ∃ c ∈ cs, (updateBestUB lub sched cs).1 = c.ub) := by
  induction cs generalizing lub sched with
  | nil => exact ⟨hlub, Or.inl rfl⟩
  | cons c cs ih =>
    have hc_eq := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, (c'.ub : ℝ) = makespan (castProc P) 0 c'.sched :=
      fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    dsimp only [updateBestUB]
    split_ifs with h
    · obtain ⟨hmk, hsrc⟩ := ih c.ub c.sched hc_eq hcs'
      refine ⟨hmk, Or.inr ?_⟩
      rcases hsrc with heq | ⟨c', hc', heq⟩
      · exact ⟨c, List.mem_cons_self, heq⟩
      · exact ⟨c', List.mem_cons_of_mem _ hc', heq⟩
    · obtain ⟨hmk, hsrc⟩ := ih lub sched hlub hcs'
      refine ⟨hmk, ?_⟩
      rcases hsrc with heq | ⟨c', hc', heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', heq⟩

/-- State of the branch-and-bound algorithm for `Rm || C_max`. -/
structure BBState (n m : ℕ) where
  /-- Active nodes remaining in the frontier queue. -/
  queue : List (BBNode n m)
  /-- Best integer schedule discovered so far. -/
  bestSched : Schedule n m
  /-- Global upper bound `LUB` (makespan of `bestSched`). -/
  lub : ℕ
  /-- Global lower bound `LLB` (minimum `LB` among active nodes). -/
  llb : ℕ
  /-- Number of processed nodes in the branching tree. -/
  processedNodes : ℕ
  /-- List of internal nodes popped and expanded so far. -/
  expanded : List (BBNode n m)

/-- Output returned by the branch-and-bound algorithm. -/
structure BBResult (n m : ℕ) where
  /-- Returned integer schedule. -/
  schedule : Schedule n m
  /-- Final global upper bound `LUB`. -/
  upperBound : ℕ
  /-- Final global lower bound `LLB`. -/
  lowerBound : ℕ
  /-- Total number of processed nodes. -/
  processedNodes : ℕ

/-- Initial branch-and-bound state at the root node (with zero fixed jobs and zero overheads). -/
noncomputable def initBBState {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) : BBState n m :=
  let root := mkBBNode P []
  { queue := [root]
    bestSched := root.sched
    lub := root.ub
    llb := root.lb
    processedNodes := 1
    expanded := [] }

/-- Definitional unfolding of `initBBState`. -/
theorem initBBState_def {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    initBBState P =
      let root := mkBBNode P []
      { queue := [root]
        bestSched := root.sched
        lub := root.ub
        llb := root.lb
        processedNodes := 1
        expanded := [] } := rfl

/-- Initial frontier queue of `initBBState P`. -/
@[simp]
theorem initBBState_queue {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (initBBState P).queue = [mkBBNode P []] := rfl

/-- Initial schedule of `initBBState P`. -/
@[simp]
theorem initBBState_bestSched {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (initBBState P).bestSched = (mkBBNode P []).sched := rfl

/-- Initial upper bound of `initBBState P`. -/
@[simp]
theorem initBBState_lub {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (initBBState P).lub = (mkBBNode P []).ub := rfl

/-- Initial lower bound of `initBBState P`. -/
@[simp]
theorem initBBState_llb {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (initBBState P).llb = (mkBBNode P []).lb := rfl

/-- Initial processed-node count of `initBBState P`. -/
@[simp]
theorem initBBState_processedNodes {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (initBBState P).processedNodes = 1 := rfl

/-- Initial expanded-node list of `initBBState P`. -/
@[simp]
theorem initBBState_expanded {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    (initBBState P).expanded = [] := rfl

/-- Single step of the branch-and-bound state machine under selection strategy `strategy`. -/
noncomputable def bbStep (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (s : BBState n m) : BBState n m :=
  match popNode strategy s.queue with
  | none => s
  | some (v, rest) =>
    let children := expandChildren P v
    let (lub', sched') := updateBestUB s.lub s.bestSched children
    let unpruned := children.filter (fun c => decide (c.lb ≤ lub'))
    let queue' := rest ++ unpruned
    { queue := queue'
      bestSched := sched'
      lub := lub'
      llb := listMinLB queue'
      processedNodes := s.processedNodes + 1
      expanded := v :: s.expanded }

/-- Definitional unfolding of `bbStep`. -/
theorem bbStep_def (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (s : BBState n m) :
    bbStep strategy P s =
      match popNode strategy s.queue with
      | none => s
      | some (v, rest) =>
        let children := expandChildren P v
        let (lub', sched') := updateBestUB s.lub s.bestSched children
        let unpruned := children.filter (fun c => decide (c.lb ≤ lub'))
        let queue' := rest ++ unpruned
        { queue := queue'
          bestSched := sched'
          lub := lub'
          llb := listMinLB queue'
          processedNodes := s.processedNodes + 1
          expanded := v :: s.expanded } := rfl

/-- Termination measure for the branch-and-bound state machine: sum of `(m + 1) ^ (n - depth)`
over all active nodes in `q`. -/
def queueWeight (m n : ℕ) (q : List (BBNode n m)) : ℕ :=
  (q.map (fun u => (m + 1) ^ (n - u.fixedList.length))).sum

private lemma queueWeight_perm {m n : ℕ} {q₁ q₂ : List (BBNode n m)} (h : q₁.Perm q₂) :
    queueWeight m n q₁ = queueWeight m n q₂ :=
  (h.map _).sum_eq

private lemma queueWeight_append (m n : ℕ) (q₁ q₂ : List (BBNode n m)) :
    queueWeight m n (q₁ ++ q₂) = queueWeight m n q₁ + queueWeight m n q₂ := by
  simp [queueWeight]

private lemma queueWeight_le_of_forall {m n : ℕ} (l : List (BBNode n m)) (bound : ℕ)
    (h : ∀ c ∈ l, (m + 1) ^ (n - c.fixedList.length) ≤ bound) :
    queueWeight m n l ≤ l.length * bound := by
  induction l with
  | nil => simp [queueWeight]
  | cons c cs ih =>
    simp only [queueWeight, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    have h1 := h c List.mem_cons_self
    have h2 := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    omega

/-- Strict decrease of `queueWeight` along a single `bbStep` transition on nonempty tree queues. -/
theorem queueWeight_bbStep_lt (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (s : BBState n m) (hne : s.queue ≠ [])
    (htree : ∀ u ∈ s.queue, IsTreeNode P u) :
    queueWeight m n (bbStep strategy P s).queue < queueWeight m n s.queue := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popNode_spec strategy hne
  have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
  have hv_tree : IsTreeNode P v := htree v hv_mem
  have hq_eq : queueWeight m n s.queue =
      (m + 1) ^ (n - v.fixedList.length) + queueWeight m n rest := by
    rw [queueWeight_perm hperm]
    simp [queueWeight]
  have hstep_q : (bbStep strategy P s).queue =
      rest ++ (expandChildren P v).filter
        (fun c => decide (c.lb ≤ (updateBestUB s.lub s.bestSched (expandChildren P v)).1)) := by
    simp [bbStep, hpop]
  rw [hq_eq, hstep_q, queueWeight_append]
  suffices hlt :
      queueWeight m n ((expandChildren P v).filter
        (fun c => decide (c.lb ≤ (updateBestUB s.lub s.bestSched (expandChildren P v)).1))) <
      (m + 1) ^ (n - v.fixedList.length) by
    omega
  cases hbr : v.branchJob? with
  | none =>
    simp only [expandChildren, hbr, List.filter_nil, queueWeight, List.map_nil, List.sum_nil]
    exact Nat.one_le_pow _ _ (Nat.succ_pos m)
  | some jStar =>
    have hjStar_unfixed : jStar ∉ v.fixedJobs := not_mem_fixedJobs_of_branchJob? hv_tree hbr
    have hnodup := hv_tree.nodup
    have hlen_lt : v.fixedList.length < n := by
      have hfv : v.fixedJobs = fixedJobSet v.fixedList := by
        cases hv_tree <;> rfl
      have hcard : v.fixedList.length = v.fixedJobs.card := by
        rw [hfv, fixedJobSet_def, List.toFinset_card_of_nodup hnodup, List.length_map]
      have hcard_lt : v.fixedJobs.card < n := by
        have hle := Finset.card_le_univ (insert jStar v.fixedJobs)
        rw [Finset.card_insert_of_notMem hjStar_unfixed, Fintype.card_fin] at hle
        omega
      omega
    set lub' := (updateBestUB s.lub s.bestSched (expandChildren P v)).1
    set unpruned := (expandChildren P v).filter (fun c => decide (c.lb ≤ lub'))
    have hterm : ∀ c ∈ unpruned,
        (m + 1) ^ (n - c.fixedList.length) ≤ (m + 1) ^ (n - v.fixedList.length - 1) := by
      intro c hc
      have hc_mem : c ∈ expandChildren P v := (List.mem_filter.mp hc).1
      simp only [expandChildren, hbr, List.mem_map] at hc_mem
      obtain ⟨i, _, rfl⟩ := hc_mem
      have hclen : (mkBBNode P ((jStar, i) :: v.fixedList)).fixedList.length =
          v.fixedList.length + 1 := rfl
      rw [hclen, Nat.sub_add_eq]
    have hsum_le : queueWeight m n unpruned ≤
        unpruned.length * (m + 1) ^ (n - v.fixedList.length - 1) :=
      queueWeight_le_of_forall unpruned _ hterm
    have hlen_unpruned : unpruned.length ≤ m := by
      have h1 : unpruned.length ≤ (expandChildren P v).length := List.length_filter_le _ _
      have h2 : (expandChildren P v).length = m := by
        simp [expandChildren, hbr]
      omega
    have hmul_lt : unpruned.length * (m + 1) ^ (n - v.fixedList.length - 1) <
        (m + 1) * (m + 1) ^ (n - v.fixedList.length - 1) := by
      have hpos : 0 < (m + 1) ^ (n - v.fixedList.length - 1) := Nat.one_le_pow _ _ (Nat.succ_pos m)
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hlen_unpruned) hpos
    have hpow : (m + 1) * (m + 1) ^ (n - v.fixedList.length - 1) =
        (m + 1) ^ (n - v.fixedList.length) := by
      have hexp : n - v.fixedList.length - 1 + 1 = n - v.fixedList.length := by omega
      rw [← pow_succ', hexp]
    omega

private lemma queue_tree_bbStep (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (s : BBState n m) (htree : ∀ u ∈ s.queue, IsTreeNode P u) :
    ∀ u ∈ (bbStep strategy P s).queue, IsTreeNode P u := by
  cases hq : s.queue with
  | nil =>
    have hpop : popNode strategy s.queue = none := by
      rw [hq]
      cases strategy <;> rfl
    have hstep : (bbStep strategy P s).queue = s.queue := by
      dsimp only [bbStep]
      rw [hpop]
    rw [hstep, hq]
    intro u hu
    contradiction
  | cons hd tl =>
    have hne : s.queue ≠ [] := by simp [hq]
    obtain ⟨v, rest, hpop, hperm, _⟩ := popNode_spec strategy hne
    have hv_tree : IsTreeNode P v := htree v (hperm.symm.subset List.mem_cons_self)
    intro u hu
    simp only [bbStep, hpop, List.mem_append, List.mem_filter] at hu
    rcases hu with hu_rest | ⟨hu_child, _⟩
    · exact htree u (hperm.symm.subset (List.mem_cons_of_mem _ hu_rest))
    · cases hbr : v.branchJob? with
      | none => simp [expandChildren, hbr] at hu_child
      | some jStar =>
        simp only [expandChildren, hbr, List.mem_map] at hu_child
        obtain ⟨i, _, rfl⟩ := hu_child
        exact IsTreeNode.child hv_tree hbr i

/-- Main branch-and-bound termination loop executing `bbStep` until the queue is empty or
`LUB ≤ (1 + ε) * LLB`. -/
noncomputable def runBBLoop (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (ε : ℝ) (s : BBState n m) : BBState n m := by
  classical
  exact if hrun : (∀ u ∈ s.queue, IsTreeNode P u) ∧
      ¬ (s.queue = [] ∨ (s.lub : ℝ) ≤ (1 + ε) * (s.llb : ℝ)) then
    have hlt : queueWeight m n (bbStep strategy P s).queue < queueWeight m n s.queue :=
      queueWeight_bbStep_lt strategy P s (not_or.mp hrun.2).1 hrun.1
    runBBLoop strategy P ε (bbStep strategy P s)
  else s
termination_by queueWeight m n s.queue

/-- Convert a final `BBState` into a `BBResult`. -/
def toBBResult {n m : ℕ} (s : BBState n m) : BBResult n m :=
  { schedule := s.bestSched
    upperBound := s.lub
    lowerBound := s.llb
    processedNodes := s.processedNodes }

/-- Best-first branch-and-bound EPTAS $A^{\mathrm{unrel}}_\varepsilon$ for unrelated parallel
machine scheduling. -/
noncomputable def unrelBB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (ε : ℝ) : BBResult n m :=
  toBBResult (runBBLoop .bestFirst P ε (initBBState P))

/-- Breadth-first branch-and-bound variant $A^{\mathrm{BFS\text{-}unrel}}_\varepsilon$ for unrelated
parallel machine scheduling. -/
noncomputable def unrelBFSBB {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (ε : ℝ) :
    BBResult n m :=
  toBBResult (runBBLoop .breadthFirst P ε (initBBState P))

/-- Schedule returned by `unrelBB P ε`. -/
theorem unrelBB_schedule {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (ε : ℝ) :
    (unrelBB P ε).schedule = (runBBLoop .bestFirst P ε (initBBState P)).bestSched := rfl

/-- Processed node count returned by `unrelBB P ε`. -/
theorem unrelBB_processedNodes {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (ε : ℝ) :
    (unrelBB P ε).processedNodes =
      (runBBLoop .bestFirst P ε (initBBState P)).processedNodes := rfl

/-- Schedule returned by `unrelBFSBB P ε`. -/
theorem unrelBFSBB_schedule {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (ε : ℝ) :
    (unrelBFSBB P ε).schedule = (runBBLoop .breadthFirst P ε (initBBState P)).bestSched := rfl

/-- Processed node count returned by `unrelBFSBB P ε`. -/
theorem unrelBFSBB_processedNodes {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (ε : ℝ) :
    (unrelBFSBB P ε).processedNodes =
      (runBBLoop .breadthFirst P ε (initBBState P)).processedNodes := rfl

attribute [irreducible] unrelBB unrelBFSBB

/-! ### Shared Soundness and Approximation Invariant -/

/-- Structural invariant maintained across all iterations of `bbStep` for any selection
strategy. -/
structure BBInv {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (s : BBState n m) : Prop where
  /-- Every active node in `queue` is a valid tree node. -/
  queue_tree : ∀ u ∈ s.queue, IsTreeNode P u
  /-- Every expanded node in `expanded` is a valid tree node. -/
  expanded_tree : ∀ v ∈ s.expanded, IsTreeNode P v
  /-- `lub` equals the makespan of `bestSched`. -/
  lub_eq_makespan : (s.lub : ℝ) = makespan (castProc P) 0 s.bestSched
  /-- `lub` is at most `u.ub` for every active node `u`. -/
  lub_le_ub : ∀ u ∈ s.queue, s.lub ≤ u.ub
  /-- When `queue` is nonempty, some active node achieves `llb`. -/
  llb_spec : s.queue ≠ [] → ∃ u ∈ s.queue, u.lb = s.llb
  /-- `llb` is at most `u.lb` for every active node `u`. -/
  llb_le : ∀ u ∈ s.queue, s.llb ≤ u.lb
  /-- Every schedule `σ` is either dominated by `lub` or consistent with some active node. -/
  opt_inv : ∀ σ : Schedule n m,
    (s.lub : ℝ) ≤ makespan (castProc P) 0 σ ∨
    ∃ u ∈ s.queue, ConsistentWith σ u.fixedList
  /-- `processedNodes` equals `1 + expanded.length`. -/
  processed_eq : s.processedNodes = 1 + s.expanded.length
  /-- No node is expanded twice. -/
  expanded_nodup : s.expanded.Nodup
  /-- No node appears twice in `queue`. -/
  queue_nodup : s.queue.Nodup
  /-- Expanded nodes are disjoint from `queue`. -/
  expanded_disjoint_queue : ∀ v ∈ s.expanded, v ∉ s.queue
  /-- Every node in `queue ++ expanded` is either the root or a child of an expanded node. -/
  created_from_expanded : ∀ u ∈ s.queue ++ s.expanded,
    u = mkBBNode P [] ∨
    ∃ w ∈ s.expanded, ∃ jStar i, w.branchJob? = some jStar ∧
      u = mkBBNode P ((jStar, i) :: w.fixedList)
  /-- `lub` is achieved by either the root or a child of some expanded node. -/
  lub_achieved : s.lub = (mkBBNode P []).ub ∨
    ∃ w ∈ s.expanded, ∃ jStar i, w.branchJob? = some jStar ∧
      s.lub = (mkBBNode P ((jStar, i) :: w.fixedList)).ub

/-- The initial state `initBBState P` satisfies `BBInv P`. -/
theorem initBBState_inv {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    BBInv P (initBBState P) := by
  refine
    { queue_tree := fun u hu => by
        simp only [initBBState, List.mem_singleton] at hu
        subst hu
        exact IsTreeNode.root
      expanded_tree := fun v hv => by simp [initBBState] at hv
      lub_eq_makespan := (makespan_eq_cast_natMakespan P (mkBBNode P []).sched).symm
      lub_le_ub := fun u hu => by
        simp only [initBBState, List.mem_singleton] at hu
        subst hu
        exact le_rfl
      llb_spec := fun _ => ⟨mkBBNode P [], List.mem_cons_self, rfl⟩
      llb_le := fun u hu => by
        simp only [initBBState, List.mem_singleton] at hu
        subst hu
        exact le_rfl
      opt_inv := fun σ =>
        Or.inr ⟨mkBBNode P [], List.mem_cons_self, fun p hp => by simp at hp⟩
      processed_eq := rfl
      expanded_nodup := List.nodup_nil
      queue_nodup := List.nodup_singleton _
      expanded_disjoint_queue := fun v hv => by simp [initBBState] at hv
      created_from_expanded := fun u hu => by
        simp only [initBBState, List.append_nil, List.mem_singleton] at hu
        exact Or.inl hu
      lub_achieved := Or.inl rfl }

/-- Every single step `bbStep strategy P s` from a nonempty queue preserves `BBInv P`. -/
theorem bbStep_preserves_inv (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) {s : BBState n m} (hinv : BBInv P s) (hne : s.queue ≠ []) :
    BBInv P (bbStep strategy P s) := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popNode_spec strategy hne
  have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
  have hv_tree : IsTreeNode P v := hinv.queue_tree v hv_mem
  have hv_nodup : (v.fixedList.map Prod.fst).Nodup := hv_tree.nodup
  have hv_not_exp : v ∉ s.expanded := fun h => hinv.expanded_disjoint_queue v h hv_mem
  have hvr_nodup : (v :: rest).Nodup := hperm.nodup_iff.mp hinv.queue_nodup
  have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hvr_nodup).1
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hvr_nodup).2
  have hrest_mem : ∀ u, u ∈ rest → u ∈ s.queue ∧ u ≠ v := by
    intro u hu
    refine ⟨hperm.symm.subset (List.mem_cons_of_mem _ hu), fun heq => ?_⟩
    subst heq
    exact hv_not_rest hu
  set children := expandChildren P v
  set lub' := (updateBestUB s.lub s.bestSched children).1
  set sched' := (updateBestUB s.lub s.bestSched children).2
  set unpruned := children.filter (fun c => decide (c.lb ≤ lub'))
  set queue' := rest ++ unpruned
  have hchildren_tree : ∀ c ∈ children, IsTreeNode P c := by
    intro c hc
    cases hbr : v.branchJob? with
    | none => simp [children, expandChildren, hbr] at hc
    | some jStar =>
      simp only [children, expandChildren, hbr, List.mem_map] at hc
      obtain ⟨i, _, rfl⟩ := hc
      exact IsTreeNode.child hv_tree hbr i
  have hchildren_mk : ∀ c ∈ children, (c.ub : ℝ) = makespan (castProc P) 0 c.sched := by
    intro c hc
    rw [(hchildren_tree c hc).eq_mkBBNode, mkBBNode_ub]
    exact (makespan_eq_cast_natMakespan P _).symm
  obtain ⟨hlub'_mk, hlub'_src⟩ :=
    updateBestUB_spec P s.lub s.bestSched children hinv.lub_eq_makespan hchildren_mk
  have hlub'_le_lub : lub' ≤ s.lub := updateBestUB_le_init s.lub s.bestSched children
  have hlub'_le_child : ∀ c ∈ children, lub' ≤ c.ub :=
    fun c hc => updateBestUB_le_of_mem s.lub s.bestSched hc
  have hstep_eq : bbStep strategy P s =
      { queue := queue'
        bestSched := sched'
        lub := lub'
        llb := listMinLB queue'
        processedNodes := s.processedNodes + 1
        expanded := v :: s.expanded } := by
    simp [bbStep, hpop, children, lub', sched', unpruned, queue']
  rw [hstep_eq]
  have hchild_not_old : ∀ c ∈ children, c ∉ s.queue ++ s.expanded := by
    intro c hc hmem
    have hclen : c.fixedList.length = v.fixedList.length + 1 := by
      cases hbr : v.branchJob? with
      | none => simp [children, expandChildren, hbr] at hc
      | some jStar =>
        simp only [children, expandChildren, hbr, List.mem_map] at hc
        obtain ⟨i, _, rfl⟩ := hc
        rfl
    rcases hinv.created_from_expanded c hmem with hroot | ⟨w, hw_exp, jStar, i, hbr, heq⟩
    · have h0 : c.fixedList.length = 0 := by rw [hroot]; rfl
      omega
    · have hfl : c.fixedList = (jStar, i) :: w.fixedList := by rw [heq]; rfl
      have hv_fl : v.fixedList = w.fixedList := by
        cases hbrv : v.branchJob? with
        | none => simp [children, expandChildren, hbrv] at hc
        | some jv =>
          simp only [children, expandChildren, hbrv, List.mem_map] at hc
          obtain ⟨iv, _, rfl⟩ := hc
          exact List.tail_eq_of_cons_eq hfl
      have hvw : v = w := by
        rw [hv_tree.eq_mkBBNode, (hinv.expanded_tree w hw_exp).eq_mkBBNode, hv_fl]
      subst hvw
      exact hv_not_exp hw_exp
  have hchildren_nodup : children.Nodup := by
    cases hbr : v.branchJob? with
    | none => simp [children, expandChildren, hbr]
    | some jStar =>
      simp only [children, expandChildren, hbr]
      refine List.Nodup.map (fun i₁ i₂ heq => ?_) (List.nodup_finRange m)
      have hfl := mkBBNode_inj P heq
      exact Prod.ext_iff.mp (List.cons.inj hfl).1 |>.2
  have hunpruned_nodup : unpruned.Nodup := hchildren_nodup.filter _
  have hdisj_rest_unpruned : List.Disjoint rest unpruned := by
    intro u hu_rest hu_unpr
    have hu_child : u ∈ children := (List.mem_filter.mp hu_unpr).1
    have hu_old : u ∈ s.queue ++ s.expanded :=
      List.mem_append_left _ (hrest_mem u hu_rest).1
    exact hchild_not_old u hu_child hu_old
  refine
    { queue_tree := fun u hu => by
        rcases List.mem_append.mp hu with hu_rest | hu_unpr
        · exact hinv.queue_tree u (hrest_mem u hu_rest).1
        · exact hchildren_tree u (List.mem_filter.mp hu_unpr).1
      expanded_tree := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu_exp
        · exact hv_tree
        · exact hinv.expanded_tree u hu_exp
      lub_eq_makespan := hlub'_mk
      lub_le_ub := fun u hu => by
        rcases List.mem_append.mp hu with hu_rest | hu_unpr
        · exact le_trans hlub'_le_lub (hinv.lub_le_ub u (hrest_mem u hu_rest).1)
        · exact hlub'_le_child u (List.mem_filter.mp hu_unpr).1
      llb_spec := fun hq' => exists_mem_eq_listMinLB hq'
      llb_le := fun u hu => listMinLB_le hu
      opt_inv := fun σ => by
        rcases hinv.opt_inv σ with hdom | ⟨u, hu_q, hcons⟩
        · exact Or.inl (le_trans (Nat.cast_le.mpr hlub'_le_lub) hdom)
        · by_cases huv : u = v
          · obtain rfl := huv
            cases hbr : u.branchJob? with
            | none =>
              have hub_le := mkBBNode_ub_le P u.fixedList hv_nodup
              rw [← hv_tree.eq_mkBBNode, hbr] at hub_le
              have hlb_le := subproblemLB_le_of_consistent P u.fixedList hv_nodup hcons
              have hle1 : (lub' : ℝ) ≤ (u.ub : ℝ) :=
                Nat.cast_le.mpr (le_trans hlub'_le_lub (hinv.lub_le_ub u hv_mem))
              have hle3 : (u.lb : ℝ) ≤ makespan (castProc P) 0 σ := by
                have heq : u.lb = subproblemLB P (fixedJobSet u.fixedList)
                    (pathOverhead P u.fixedList) := by cases hv_tree <;> rfl
                rwa [heq]
              exact Or.inl (by linarith)
            | some jStar =>
              let i₀ := σ jStar
              let c := mkBBNode P ((jStar, i₀) :: u.fixedList)
              have hc_child : c ∈ children := by
                simp only [children, expandChildren, hbr, List.mem_map]
                exact ⟨i₀, List.mem_finRange i₀, rfl⟩
              have hc_tree : IsTreeNode P c := hchildren_tree c hc_child
              have hcons_c : ConsistentWith σ c.fixedList := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp_rest
                · rfl
                · exact hcons p hp_rest
              have hlb_c : (c.lb : ℝ) ≤ makespan (castProc P) 0 σ := by
                have hle := subproblemLB_le_of_consistent P c.fixedList hc_tree.nodup hcons_c
                simpa [c] using hle
              by_cases hpr : c.lb ≤ lub'
              · refine Or.inr ⟨c, List.mem_append_right _ ?_, hcons_c⟩
                exact List.mem_filter.mpr ⟨hc_child, decide_eq_true hpr⟩
              · have hlt : (lub' : ℝ) < (c.lb : ℝ) := Nat.cast_lt.mpr (not_le.mp hpr)
                exact Or.inl (le_trans (le_of_lt hlt) hlb_c)
          · have hu_rest : u ∈ rest := by
              rcases List.mem_cons.mp (hperm.subset hu_q) with rfl | hmem
              · exact absurd rfl huv
              · exact hmem
            exact Or.inr ⟨u, List.mem_append_left _ hu_rest, hcons⟩
      processed_eq := by simp [hinv.processed_eq]; omega
      expanded_nodup := List.nodup_cons.mpr ⟨hv_not_exp, hinv.expanded_nodup⟩
      queue_nodup := hrest_nodup.append hunpruned_nodup hdisj_rest_unpruned
      expanded_disjoint_queue := fun w hw hmem => by
        rcases List.mem_cons.mp hw with rfl | hw_exp
        · rcases List.mem_append.mp hmem with hw_r | hw_u
          · exact hv_not_rest hw_r
          · exact hchild_not_old w (List.mem_filter.mp hw_u).1
              (List.mem_append_left _ hv_mem)
        · rcases List.mem_append.mp hmem with hw_r | hw_u
          · exact hinv.expanded_disjoint_queue w hw_exp (hrest_mem w hw_r).1
          · exact hchild_not_old w (List.mem_filter.mp hw_u).1
              (List.mem_append_right _ hw_exp)
      created_from_expanded := fun u hu => by
        rcases List.mem_append.mp hu with hu_q | hu_exp
        · rcases List.mem_append.mp hu_q with hu_r | hu_u
          · rcases hinv.created_from_expanded u
                (List.mem_append_left _ (hrest_mem u hu_r).1) with hroot | ⟨w, hw, j, i, hbr, heq⟩
            · exact Or.inl hroot
            · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, j, i, hbr, heq⟩
          · have hu_c : u ∈ children := (List.mem_filter.mp hu_u).1
            cases hbr : v.branchJob? with
            | none => simp [children, expandChildren, hbr] at hu_c
            | some jStar =>
              simp only [children, expandChildren, hbr, List.mem_map] at hu_c
              obtain ⟨i, _, rfl⟩ := hu_c
              exact Or.inr ⟨v, List.mem_cons_self, jStar, i, hbr, rfl⟩
        · rcases List.mem_cons.mp hu_exp with hu_eq | hu_old
          · rcases hinv.created_from_expanded v (List.mem_append_left _ hv_mem) with
                hroot | ⟨w, hw, j, i, hbr, heq⟩
            · exact Or.inl (hu_eq ▸ hroot)
            · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, j, i, hbr, hu_eq ▸ heq⟩
          · rcases hinv.created_from_expanded u (List.mem_append_right _ hu_old) with
                hroot | ⟨w, hw, j, i, hbr, heq⟩
            · exact Or.inl hroot
            · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, j, i, hbr, heq⟩
      lub_achieved := by
        rcases hlub'_src with heq | ⟨c, hc_c, heq⟩
        · change lub' = s.lub at heq
          rw [heq]
          rcases hinv.lub_achieved with hroot | ⟨w, hw, j, i, hbr, hach⟩
          · exact Or.inl hroot
          · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, j, i, hbr, hach⟩
        · cases hbr : v.branchJob? with
          | none => simp [children, expandChildren, hbr] at hc_c
          | some jStar =>
            simp only [children, expandChildren, hbr, List.mem_map] at hc_c
            obtain ⟨i, _, rfl⟩ := hc_c
            exact Or.inr ⟨v, List.mem_cons_self, jStar, i, hbr, heq⟩ }

/-- Unfolding step for `runBBLoop` when the queue is nonempty and the gap exceeds `ε`. -/
theorem runBBLoop_step_of_continue (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (ε : ℝ) {s : BBState n m}
    (htree : ∀ u ∈ s.queue, IsTreeNode P u)
    (hne : s.queue ≠ [])
    (hgap : ¬ ((s.lub : ℝ) ≤ (1 + ε) * (s.llb : ℝ))) :
    runBBLoop strategy P ε s = runBBLoop strategy P ε (bbStep strategy P s) := by
  rw [runBBLoop]
  split_ifs with hrun
  · rfl
  · exact absurd ⟨htree, not_or.mpr ⟨hne, hgap⟩⟩ hrun

/-- Stopping lemma for `runBBLoop` when the queue is empty or `LUB ≤ (1 + ε) * LLB`. -/
theorem runBBLoop_stop_of_done (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (ε : ℝ) {s : BBState n m}
    (hstop : s.queue = [] ∨ (s.lub : ℝ) ≤ (1 + ε) * (s.llb : ℝ)) :
    runBBLoop strategy P ε s = s := by
  rw [runBBLoop]
  split_ifs with hrun
  · exact absurd hstop hrun.2
  · rfl

/-- `runBBLoop` preserves `BBInv P` and terminates in a state satisfying the stopping condition. -/
theorem runBBLoop_inv (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (ε : ℝ) (s : BBState n m) (hinv : BBInv P s) :
    BBInv P (runBBLoop strategy P ε s) ∧
      ((runBBLoop strategy P ε s).queue = [] ∨
        ((runBBLoop strategy P ε s).lub : ℝ) ≤
          (1 + ε) * ((runBBLoop strategy P ε s).llb : ℝ)) := by
  suffices h : ∀ w : ℕ, ∀ s : BBState n m, queueWeight m n s.queue = w → BBInv P s →
      BBInv P (runBBLoop strategy P ε s) ∧
        ((runBBLoop strategy P ε s).queue = [] ∨
          ((runBBLoop strategy P ε s).lub : ℝ) ≤
            (1 + ε) * ((runBBLoop strategy P ε s).llb : ℝ)) from
    h (queueWeight m n s.queue) s rfl hinv
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro s hw hinv_s
    by_cases hstop : s.queue = [] ∨ (s.lub : ℝ) ≤ (1 + ε) * (s.llb : ℝ)
    · rw [runBBLoop_stop_of_done strategy P ε hstop]
      exact ⟨hinv_s, hstop⟩
    · obtain ⟨hne, hgap⟩ := not_or.mp hstop
      rw [runBBLoop_step_of_continue strategy P ε hinv_s.queue_tree hne hgap]
      have hlt := queueWeight_bbStep_lt strategy P s hne hinv_s.queue_tree
      rw [hw] at hlt
      exact ih _ hlt (bbStep strategy P s) rfl (bbStep_preserves_inv strategy P hinv_s hne)

private theorem runBB_approx_of_strategy (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) {ε : ℝ} (hε : 0 < ε) :
    makespan (castProc P) 0 (runBBLoop strategy P ε (initBBState P)).bestSched ≤
      (1 + ε) * optMakespan (castProc P) 0 := by
  obtain ⟨hinv, hstop⟩ := runBBLoop_inv strategy P ε (initBBState P) (initBBState_inv P)
  set final := runBBLoop strategy P ε (initBBState P)
  obtain ⟨σ_opt, hopt⟩ := exists_optSchedule (castProc P) (0 : Fin m → ℝ)
  rw [← hopt, ← hinv.lub_eq_makespan]
  have hopt_nn : 0 ≤ makespan (castProc P) 0 σ_opt :=
    makespan_nonneg (fun j i => Nat.cast_nonneg _) (fun _ => le_rfl) σ_opt
  have h1eps_pos : 0 < 1 + ε := by linarith
  rcases hinv.opt_inv σ_opt with hdom | ⟨u, hu_q, hcons⟩
  · nlinarith
  · have hq_ne : final.queue ≠ [] := List.ne_nil_of_mem hu_q
    have hgap : (final.lub : ℝ) ≤ (1 + ε) * (final.llb : ℝ) := hstop.resolve_left hq_ne
    have hllb_le : final.llb ≤ u.lb := hinv.llb_le u hu_q
    have hulb_le : (u.lb : ℝ) ≤ makespan (castProc P) 0 σ_opt := by
      have hu_tree := hinv.queue_tree u hu_q
      have hle := subproblemLB_le_of_consistent P u.fixedList hu_tree.nodup hcons
      have heq : u.lb = subproblemLB P (fixedJobSet u.fixedList)
          (pathOverhead P u.fixedList) := by cases hu_tree <;> rfl
      rwa [heq]
    have hllb_real : (final.llb : ℝ) ≤ makespan (castProc P) 0 σ_opt :=
      le_trans (Nat.cast_le.mpr hllb_le) hulb_le
    nlinarith

/-- Approximation guarantee for $A^{\mathrm{unrel}}_\varepsilon$ (best-first selection): for every
`ε > 0`, `unrelBB P ε` returns a valid schedule `σ` with makespan at most
`(1 + ε) * optMakespan P 0`. -/
theorem unrelBB_approx {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    makespan (castProc P) 0 (unrelBB P ε).schedule ≤
      (1 + ε) * optMakespan (castProc P) 0 := by
  rw [unrelBB_schedule P ε]
  exact runBB_approx_of_strategy .bestFirst P hε

/-- Approximation guarantee for $A^{\mathrm{BFS\text{-}unrel}}_\varepsilon$ (breadth-first
selection): for every `ε > 0`, `unrelBFSBB P ε` returns a valid schedule `σ` with makespan at
most `(1 + ε) * optMakespan P 0`. -/
theorem unrelBFSBB_approx {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    makespan (castProc P) 0 (unrelBFSBB P ε).schedule ≤
      (1 + ε) * optMakespan (castProc P) 0 := by
  rw [unrelBFSBB_schedule P ε]
  exact runBB_approx_of_strategy .breadthFirst P hε


end Papers.arxiv_2504_15885
