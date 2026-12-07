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
public import Papers.arxiv_2504_15885.UniformSchedulingProfile
public import Papers.arxiv_2504_15885.UniformVertexChar
public import Papers.arxiv_2504_15885.UnrelatedSchedulingLP
public import Papers.arxiv_2504_15885.UnrelatedSchedulingState

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Similarity-Profile Branch-and-Bound State Machine for Uniform Scheduling

Formalization in Lean with standard axioms of the deterministic longest-unfixed-job branching rule,
real-valued subproblem node bounds, rescaled uniform processing matrix `scaledUniformProc`,
similarity-and-box filtered branch-and-bound state machine
$A^{\mathrm{sim\text{-}prof}}_\varepsilon$, and structural invariants from Encz, Mastrolilli, and
Vercesi (`arXiv:2504.15885v3`, Section 4).

## Main declarations

- **Longest-unfixed-job branching**: `longestUnfixedJob?`, `fixedJobsAtDepth`, `prefixByLongest`.
- **Subproblem nodes**: `SimNode`, `mkSimNode`, `mkSimNode_consistent`, `mkSimNode_lb_le_ub`,
  `mkSimNode_ub_le_two_mul_lb`, `mkSimNode_ub_eq_lb_of_fixed_univ`,
  `partialRealLB_le_of_consistent`, `IsSimTreeNode`.
- **State machine**: `scaledUniformProc`, `listMinSimLB`, `popSimNode`, `expandSimChildren`,
  `filterSimChildren`, `updateBestSimUB`, `SimBBState`, `SimBBResult`, `initSimBBState`,
  `simProfStep`, `simQueueWeight`, `runSimProfLoop`, `runSimProfUnstopped`, `simProfBBWith`,
  `simProfBB`.
- **Invariants and trajectories**: `SimBBInv`, `initSimBBState_inv`, `simProfStep_preserves_inv`,
  `runSimProfLoop_iter_spec`, `runSimProfUnstopped_iter_spec`, `iter_simProfStep_lub_antitone`,
  `iter_simProfStep_seen_mono`, `exists_step_popped_of_mem_expanded`.

## Formalization Notes

None in the state machine definitions and invariant preservation.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Lookup Helpers and Deterministic Longest Unfixed Job -/

private def findFixed? {n m : ℕ} : List (Fin n × Fin m) → Fin n → Option (Fin m)
  | [], _ => none
  | p :: rest, j => if p.1 = j then some p.2 else findFixed? rest j
private lemma mem_of_findFixed?_eq_some {n m : ℕ} {l : List (Fin n × Fin m)}
    {j : Fin n} {i : Fin m} (h : findFixed? l j = some i) : (j, i) ∈ l := by
  induction l with
  | nil => simp [findFixed?] at h
  | cons p rest ih =>
    simp only [findFixed?] at h; split_ifs at h with hp
    · rcases Option.some.inj h with rfl; subst hp; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
private lemma findFixed?_eq_some_of_mem {n m : ℕ} {l : List (Fin n × Fin m)}
    (hnodup : (l.map Prod.fst).Nodup) {j : Fin n} {i : Fin m} (hmem : (j, i) ∈ l) :
    findFixed? l j = some i := by
  induction l with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hr
    · simp [findFixed?]
    · have hne : p.1 ≠ j := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨_, hr, rfl⟩)
      simp [findFixed?, hne, ih hnodup.2 hr]
private lemma findFixed?_eq_none_iff {n m : ℕ} (l : List (Fin n × Fin m)) (j : Fin n) :
    findFixed? l j = none ↔ j ∉ fixedJobSet l := by
  induction l with
  | nil => simp [findFixed?, fixedJobSet_nil]
  | cons p rest ih =>
    simp only [findFixed?, fixedJobSet_cons, mem_insert, not_or]
    split_ifs with h <;> [simp [h]; (rw [ih]; exact ⟨fun hm => ⟨Ne.symm h, hm⟩, fun hm => hm.2⟩)]
private lemma pathRealOverhead_eq_sum_lookup {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (i : Fin m) :
    pathRealOverhead P l i =
      ∑ j ∈ fixedJobSet l, if findFixed? l j = some i then P j i else 0 := by
  induction l with
  | nil => simp [fixedJobSet_nil]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hp : p.1 ∉ fixedJobSet rest := by simpa [fixedJobSet_def] using hnodup.1
    rw [pathRealOverhead_cons, fixedJobSet_cons, sum_insert hp, add_comm, ih hnodup.2]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j hj => by
      have hne : p.1 ≠ j := fun h => hp (h ▸ hj)
      rw [show findFixed? (p :: rest) j = findFixed? rest j by simp [findFixed?, hne]])
    rw [show findFixed? (p :: rest) p.1 = some p.2 by simp [findFixed?]]
    rcases eq_or_ne i p.2 with rfl | hne <;> [simp; simp [hne, Ne.symm hne]]

/-- Deterministic selection of an unfixed job maximizing processing requirement `p j`. -/
noncomputable def longestUnfixedJob? {n : ℕ} (p : Fin n → ℕ)
    (fixed : Finset (Fin n)) : Option (Fin n) :=
  if hne : (univ \ fixed).Nonempty then some (exists_max_image (univ \ fixed) p hne).choose
  else none
/-- `longestUnfixedJob? p fixed = none` iff every job is fixed. -/
theorem longestUnfixedJob?_eq_none_iff {n : ℕ} (p : Fin n → ℕ) (fixed : Finset (Fin n)) :
    longestUnfixedJob? p fixed = none ↔ fixed = univ := by
  dsimp only [longestUnfixedJob?]; split_ifs with hne
  · simp only [false_iff, eq_univ_iff_forall, not_forall]
    obtain ⟨j, hj⟩ := hne; exact ⟨j, (mem_sdiff.mp hj).2⟩
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
    exact ⟨fun _ => Subset.antisymm (subset_univ _) hne, fun _ => rfl⟩
/-- When `longestUnfixedJob? p fixed = some jStar`, `jStar` is unfixed and maximizes `p`. -/
theorem longestUnfixedJob?_eq_some {n : ℕ} (p : Fin n → ℕ) (fixed : Finset (Fin n))
    {jStar : Fin n} (h : longestUnfixedJob? p fixed = some jStar) :
    jStar ∉ fixed ∧ ∀ j ∉ fixed, p j ≤ p jStar := by
  dsimp only [longestUnfixedJob?] at h; split_ifs at h with hne
  have hs := (exists_max_image (univ \ fixed) p hne).choose_spec; rw [← Option.some.inj h]
  exact ⟨(mem_sdiff.mp hs.1).2, fun j hj => hs.2 j (mem_sdiff.mpr ⟨mem_univ j, hj⟩)⟩
/-- Canonical set of fixed jobs after `d` deterministic longest-job branching steps. -/
noncomputable def fixedJobsAtDepth {n : ℕ} (p : Fin n → ℕ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | d + 1 => match longestUnfixedJob? p (fixedJobsAtDepth p d) with
    | none => fixedJobsAtDepth p d | some jStar => insert jStar (fixedJobsAtDepth p d)
/-- At depth `0`, `fixedJobsAtDepth p 0 = ∅`. -/
@[simp] theorem fixedJobsAtDepth_zero {n : ℕ} (p : Fin n → ℕ) : fixedJobsAtDepth p 0 = ∅ := by rfl
/-- Step equation for `fixedJobsAtDepth`. -/
theorem fixedJobsAtDepth_succ {n : ℕ} (p : Fin n → ℕ) (d : ℕ) :
    fixedJobsAtDepth p (d + 1) = match longestUnfixedJob? p (fixedJobsAtDepth p d) with
      | none => fixedJobsAtDepth p d | some jStar => insert jStar (fixedJobsAtDepth p d) := by rfl
/-- Prefix of `(job, machine)` pairs fixing the first `d` branching jobs to `σ`. -/
noncomputable def prefixByLongest {n m : ℕ} (p : Fin n → ℕ) (σ : Schedule n m) :
    ℕ → List (Fin n × Fin m)
  | 0 => []
  | d + 1 => match longestUnfixedJob? p (fixedJobSet (prefixByLongest p σ d)) with
    | none => prefixByLongest p σ d | some jStar => (jStar, σ jStar) :: prefixByLongest p σ d
/-- At depth `0`, `prefixByLongest p σ 0 = []`. -/
@[simp] theorem prefixByLongest_zero {n m : ℕ} (p : Fin n → ℕ) (σ : Schedule n m) :
    prefixByLongest p σ 0 = [] := by rfl
/-- Step equation for `prefixByLongest`. -/
theorem prefixByLongest_succ {n m : ℕ} (p : Fin n → ℕ) (σ : Schedule n m) (d : ℕ) :
    prefixByLongest p σ (d + 1) = let prev := prefixByLongest p σ d
      match longestUnfixedJob? p (fixedJobSet prev) with
      | none => prev | some jStar => (jStar, σ jStar) :: prev := by rfl
/-- The fixed-job set of `prefixByLongest p σ d` equals `fixedJobsAtDepth p d`. -/
@[simp] theorem fixedJobSet_prefixByLongest {n m : ℕ} (p : Fin n → ℕ) (σ : Schedule n m) (d : ℕ) :
    fixedJobSet (prefixByLongest p σ d) = fixedJobsAtDepth p d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prefixByLongest_succ, fixedJobsAtDepth_succ]; dsimp only; rw [ih]
    cases longestUnfixedJob? p (fixedJobsAtDepth p d) <;> simp [ih]
/-- For `d ≤ n`, `prefixByLongest p σ d` has length `d`, duplicate-free jobs, and agrees with
`σ`. -/
theorem prefixByLongest_spec {n m : ℕ} (p : Fin n → ℕ) (σ : Schedule n m) {d : ℕ} (hd : d ≤ n) :
    (prefixByLongest p σ d).length = d ∧ ((prefixByLongest p σ d).map Prod.fst).Nodup ∧
      ConsistentWith σ (prefixByLongest p σ d) := by
  induction d with
  | zero => exact ⟨by simp, by simp, fun _ hp => by simp at hp⟩
  | succ d ih =>
    obtain ⟨hlen, hnd, hcons⟩ := ih (Nat.le_of_succ_le hd)
    have hcard : (fixedJobSet (prefixByLongest p σ d)).card = d := by
      rw [fixedJobSet_def, List.toFinset_card_of_nodup hnd, List.length_map, hlen]
    have hne : fixedJobSet (prefixByLongest p σ d) ≠ univ := fun hu => by
      rw [hu, card_univ, Fintype.card_fin] at hcard; omega
    obtain ⟨jStar, hj⟩ := Option.ne_none_iff_exists'.mp
      (mt (longestUnfixedJob?_eq_none_iff p _).mp hne)
    rw [prefixByLongest_succ]; dsimp only; rw [hj]
    refine ⟨by simp [hlen], by simp [hnd, by simpa [fixedJobSet_def] using
      (longestUnfixedJob?_eq_some p _ hj).1], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq' <;> [rfl; exact hcons q hq']

/-! ### Real-Valued Subproblem Nodes and Continuous Bounds -/

/-- A node of the similarity-profile branch-and-bound tree for uniform scheduling. -/
structure SimNode (n m : ℕ) where
  /-- Chronologically prepended list of fixed `(job, machine)` pairs from the root. -/
  fixedList : List (Fin n × Fin m)
  /-- Set of fixed jobs along the path from the root. -/
  fixedJobs : Finset (Fin n)
  /-- Real-valued machine overhead vector `Π(v) = t_v`. -/
  overhead : Fin m → ℝ
  /-- Continuous subproblem LP lower bound `LB(v)`. -/
  lb : ℝ
  /-- Makespan upper bound `UB(v)` of `sched`. -/
  ub : ℝ
  /-- Complete schedule obtained by keeping fixed assignments and rounding unfixed jobs. -/
  sched : Schedule n m
  /-- Deterministic longest unfixed job to branch on, or `none` if all jobs are fixed. -/
  branchJob? : Option (Fin n)

private noncomputable def subRoundedSched {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (l : List (Fin n × Fin m)) : Schedule n m :=
  let hex := exists_extremePoint_of_nonempty
    (exists_mem_partialLPMS_partialRealLB (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l))
  (exists_lstRounding_of_extremePoint hex.choose_spec
    (subProcMatrix_nonneg hP (fixedJobSet l)) (pathRealOverhead_nonneg hP l)).choose
private lemma subRoundedSched_le {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (l : List (Fin n × Fin m)) :
    makespan (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l) (subRoundedSched hP l) ≤
      2 * partialRealLB (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l) :=
  (exists_lstRounding_of_extremePoint
    (exists_extremePoint_of_nonempty (exists_mem_partialLPMS_partialRealLB
      (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l))).choose_spec
    (subProcMatrix_nonneg hP (fixedJobSet l)) (pathRealOverhead_nonneg hP l)).choose_spec.2
private noncomputable def roundSubSchedule {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (l : List (Fin n × Fin m)) : Schedule n m :=
  if hP : ∀ j i, 0 ≤ P j i then
    fun j => match findFixed? l j with | some i => i | none => subRoundedSched hP l j
  else fun _ => ⟨0, NeZero.pos m⟩
private lemma roundSubSchedule_eq_of_nonneg {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (l : List (Fin n × Fin m)) (j : Fin n) :
    roundSubSchedule P l j =
      match findFixed? l j with | some i => i | none => subRoundedSched hP l j := by
  simp [roundSubSchedule, hP]

/-- Canonical constructor of a `SimNode` from a list of fixed `(job, machine)` pairs. -/
noncomputable def mkSimNode {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (fixedList : List (Fin n × Fin m)) : SimNode n m :=
  let fixed := fixedJobSet fixedList; let ov := pathRealOverhead P fixedList
  let sc := roundSubSchedule P fixedList
  { fixedList := fixedList, fixedJobs := fixed, overhead := ov,
    lb := partialRealLB (subProcMatrix P fixed) ov, ub := makespan P 0 sc,
    sched := sc, branchJob? := longestUnfixedJob? p fixed }
/-- Projection `fixedList` of `mkSimNode`. -/
@[simp] theorem mkSimNode_fixedList {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) : (mkSimNode P p l).fixedList = l := by rfl
/-- Projection `fixedJobs` of `mkSimNode`. -/
@[simp] theorem mkSimNode_fixedJobs {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) : (mkSimNode P p l).fixedJobs = fixedJobSet l := by rfl
/-- Projection `overhead` of `mkSimNode`. -/
@[simp] theorem mkSimNode_overhead {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) : (mkSimNode P p l).overhead = pathRealOverhead P l := by rfl
/-- Projection `lb` of `mkSimNode`. -/
@[simp] theorem mkSimNode_lb {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) : (mkSimNode P p l).lb =
      partialRealLB (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l) := by rfl
/-- Projection `ub` of `mkSimNode`. -/
@[simp] theorem mkSimNode_ub {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) : (mkSimNode P p l).ub = makespan P 0 (mkSimNode P p l).sched := by
  rfl
/-- Projection `branchJob?` of `mkSimNode`. -/
@[simp] theorem mkSimNode_branchJob? {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) :
    (mkSimNode P p l).branchJob? = longestUnfixedJob? p (fixedJobSet l) := by rfl
private lemma mkSimNode_sched_eq {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (l : List (Fin n × Fin m)) : (mkSimNode P p l).sched = roundSubSchedule P l := rfl
/-- Two nodes constructed via `mkSimNode P p` are equal iff their `fixedList`s are equal. -/
theorem mkSimNode_inj {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    {l₁ l₂ : List (Fin n × Fin m)} (h : mkSimNode P p l₁ = mkSimNode P p l₂) : l₁ = l₂ :=
  congrArg SimNode.fixedList h
private lemma sum_compl_subProcMatrix {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (fixed : Finset (Fin n)) (i : Fin m) (f : Fin n → ℝ) :
    (∑ j : Fin n, subProcMatrix P fixed j i * f j) = ∑ j ∈ fixedᶜ, P j i * f j := by
  rw [← sum_add_sum_compl fixed, sum_eq_zero fun j hj => by simp [subProcMatrix_apply, hj],
    zero_add]
  exact sum_congr rfl fun j hj => by
    rw [subProcMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h (mem_compl.mp hj)]
private lemma sum_fixed_eq_pathRealOverhead {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup)
    {σ : Schedule n m} (hcons : ConsistentWith σ l) (i : Fin m) :
    (∑ j ∈ fixedJobSet l, if σ j = i then P j i else 0) = pathRealOverhead P l i := by
  rw [pathRealOverhead_eq_sum_lookup P l hnodup i]; refine sum_congr rfl fun j hj => ?_
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp
    fun h => ((findFixed?_eq_none_iff l j).mp h) hj
  rw [hi', hcons (j, i') (mem_of_findFixed?_eq_some hi')]; simp

/-- Any schedule `σ` consistent with duplicate-free `fixedList` has makespan at least
`partialRealLB`. -/
theorem partialRealLB_le_of_consistent {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (fixedList : List (Fin n × Fin m))
    (hnodup : (fixedList.map Prod.fst).Nodup) {σ : Schedule n m}
    (hcons : ConsistentWith σ fixedList) :
    partialRealLB (subProcMatrix P (fixedJobSet fixedList)) (pathRealOverhead P fixedList) ≤
      makespan P 0 σ := by
  refine partialRealLB_le ⟨scheduleToLP σ, mem_partialLPMS.mpr
    ⟨scheduleToLP_nonneg σ, fun j i hgt => ?_, sum_scheduleToLP σ, fun i => ?_⟩⟩
  · rw [scheduleToLP_apply]; split_ifs with heq
    · subst heq; by_cases hj : j ∈ fixedJobSet fixedList
      · have hz : subProcMatrix P (fixedJobSet fixedList) j (σ j) = 0 := by simp [hj]
        linarith [hz, makespan_nonneg hP (t := 0) (fun _ => le_rfl) σ]
      · have h1 : P j (σ j) ≤ machineLoad P 0 σ (σ j) := by
          rw [machineLoad_def, Pi.zero_apply, zero_add]
          simpa using single_le_sum (f := fun j' : Fin n => if σ j' = σ j then P j' (σ j) else 0)
            (fun j' _ => by split_ifs <;> [exact hP j' (σ j); exact le_rfl]) (mem_univ j)
        simp only [subProcMatrix_apply, hj, ↓reduceIte] at hgt
        linarith [machineLoad_le_makespan P 0 σ (σ j)]
    · rfl
  · have hsplit := (sum_add_sum_compl (fixedJobSet fixedList)
      (fun j => if σ j = i then P j i else 0)).symm
    have h1 := sum_fixed_eq_pathRealOverhead P fixedList hnodup hcons i
    have h2 : (∑ j : Fin n, subProcMatrix P (fixedJobSet fixedList) j i * scheduleToLP σ j i) =
        ∑ j ∈ (fixedJobSet fixedList)ᶜ, if σ j = i then P j i else 0 := by
      rw [sum_compl_subProcMatrix]
      exact sum_congr rfl fun j _ => by rw [scheduleToLP_apply]; split_ifs <;> simp
    have hload : (∑ j : Fin n, if σ j = i then P j i else 0) ≤ makespan P 0 σ := by
      simpa [machineLoad_def] using machineLoad_le_makespan P 0 σ i
    linarith
/-- At any `mkSimNode P p l` with `P ≥ 0` and duplicate-free `l`, `sched` is consistent with `l`. -/
theorem mkSimNode_consistent {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) (l : List (Fin n × Fin m))
    (hnodup : (l.map Prod.fst).Nodup) : ConsistentWith (mkSimNode P p l).sched l := fun _ hq => by
  rw [mkSimNode_sched_eq, roundSubSchedule_eq_of_nonneg hP, findFixed?_eq_some_of_mem hnodup hq]
/-- At any `mkSimNode P p l` with `P ≥ 0` and duplicate-free `l`, `lb ≤ ub`. -/
theorem mkSimNode_lb_le_ub {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) (l : List (Fin n × Fin m))
    (hnodup : (l.map Prod.fst).Nodup) : (mkSimNode P p l).lb ≤ (mkSimNode P p l).ub :=
  partialRealLB_le_of_consistent hP l hnodup (mkSimNode_consistent hP p l hnodup)
private lemma machineLoad_roundSubSchedule_eq {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup)
    (i : Fin m) : machineLoad P 0 (roundSubSchedule P l) i =
      machineLoad (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l)
        (subRoundedSched hP l) i := by
  rw [machineLoad_def, machineLoad_def, Pi.zero_apply, zero_add,
    ← sum_add_sum_compl (fixedJobSet l)]
  have h1 : (∑ j ∈ fixedJobSet l, if roundSubSchedule P l j = i then P j i else 0) =
      pathRealOverhead P l i := by
    rw [pathRealOverhead_eq_sum_lookup P l hnodup i]; refine sum_congr rfl fun j hj => ?_
    obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp
      fun h => ((findFixed?_eq_none_iff l j).mp h) hj
    rw [roundSubSchedule_eq_of_nonneg hP, hi']; dsimp only
    rcases eq_or_ne i' i with rfl | hne <;> simp [*]
  have h2 : (∑ j ∈ (fixedJobSet l)ᶜ, if roundSubSchedule P l j = i then P j i else 0) =
      ∑ j : Fin n, if subRoundedSched hP l j = i then
        subProcMatrix P (fixedJobSet l) j i else 0 := by
    have hz := sum_compl_subProcMatrix P (fixedJobSet l) i
      (fun j => if subRoundedSched hP l j = i then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hz
    rw [hz]; exact sum_congr rfl fun j hj => by
      rw [roundSubSchedule_eq_of_nonneg hP, (findFixed?_eq_none_iff l j).mpr (mem_compl.mp hj)]
  rw [h1, h2]
/-- At any `mkSimNode P p l` with `P ≥ 0` and duplicate-free `l`, `ub ≤ 2 * lb`. -/
theorem mkSimNode_ub_le_two_mul_lb {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) (l : List (Fin n × Fin m))
    (hnodup : (l.map Prod.fst).Nodup) : (mkSimNode P p l).ub ≤ 2 * (mkSimNode P p l).lb := by
  have hmk : (mkSimNode P p l).ub =
      makespan (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l) (subRoundedSched hP l) := by
    rw [mkSimNode_ub, mkSimNode_sched_eq, makespan_def, makespan_def]; split_ifs with hm
    · exact sup'_congr ⟨⟨0, hm⟩, mem_univ _⟩ rfl fun i _ =>
        machineLoad_roundSubSchedule_eq hP l hnodup i
    · rfl
  exact hmk ▸ subRoundedSched_le hP l
/-- When all jobs are fixed (`fixedJobSet l = Finset.univ`), `ub = lb`. -/
theorem mkSimNode_ub_eq_lb_of_fixed_univ {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) (l : List (Fin n × Fin m))
    (hnodup : (l.map Prod.fst).Nodup) (huniv : fixedJobSet l = univ) :
    (mkSimNode P p l).ub = (mkSimNode P p l).lb := by
  refine le_antisymm ?_ (mkSimNode_lb_le_ub hP p l hnodup)
  rw [mkSimNode_ub, mkSimNode_lb]; refine makespan_le_of_forall_le fun i => ?_
  have hload : machineLoad P 0 (mkSimNode P p l).sched i = pathRealOverhead P l i := by
    rw [machineLoad_def, Pi.zero_apply, zero_add,
      ← sum_fixed_eq_pathRealOverhead P l hnodup (mkSimNode_consistent hP p l hnodup) i, huniv]
  obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB
    (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l)
  have hsum0 : ∑ j : Fin n, subProcMatrix P (fixedJobSet l) j i * x j i = 0 :=
    sum_eq_zero fun j _ => by simp [huniv]
  linarith [(mem_partialLPMS.mp hx).2.2.2 i]

/-- For `m = 2`, when one machine `i₀` already has overhead `T` and all unfixed jobs have positive
processing time on `i₀` and fit together on the other machine `i₁` within `T`, both `lb` and `ub`
of `mkSimNode P p l` equal `T` deterministically regardless of vertex or rounding choices. -/
theorem mkSimNode_lb_ub_eq_of_forced {n : ℕ} {P : Fin n → Fin 2 → ℝ} (hP : ∀ j i, 0 ≤ P j i)
    (p : Fin n → ℕ) (l : List (Fin n × Fin 2)) (hnodup : (l.map Prod.fst).Nodup)
    {i₀ i₁ : Fin 2} (hne : i₀ ≠ i₁) {T : ℝ} (hov0 : pathRealOverhead P l i₀ = T)
    (hpos0 : ∀ j ∉ fixedJobSet l, 0 < P j i₀)
    (hov1 : pathRealOverhead P l i₁ + ∑ j ∈ (fixedJobSet l)ᶜ, P j i₁ ≤ T)
    (hfit1 : ∀ j ∉ fixedJobSet l, P j i₁ ≤ T) :
    (mkSimNode P p l).lb = T ∧ (mkSimNode P p l).ub = T := by
  have hT_nn : 0 ≤ T := hov0 ▸ pathRealOverhead_nonneg hP l i₀
  have hi_cases : ∀ i : Fin 2, i = i₀ ∨ i = i₁ := fun i => by
    fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
  have hlb : (mkSimNode P p l).lb = T := by
    rw [mkSimNode_lb]; refine le_antisymm ?_ ?_
    · refine partialRealLB_le ⟨fun _ i => if i = i₁ then (1 : ℝ) else 0,
        mem_partialLPMS.mpr ⟨fun _ _ => by split_ifs <;> norm_num, fun j i hgt => ?_,
          fun _ => by simp, fun i => ?_⟩⟩
      · split_ifs with hi
        · subst hi; exfalso; rw [subProcMatrix_apply] at hgt; split_ifs at hgt with hj
          · linarith
          · linarith [hfit1 j hj]
        · rfl
      · rcases hi_cases i with rfl | rfl
        · simp [hne, hov0]
        · rw [sum_compl_subProcMatrix]
          simpa using hov1
    · obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB
        (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l)
      have hsum_nn : 0 ≤ ∑ j : Fin n, subProcMatrix P (fixedJobSet l) j i₀ * x j i₀ :=
        sum_nonneg fun j _ => mul_nonneg (subProcMatrix_nonneg hP _ j i₀) (hx.1 j i₀)
      linarith [hx.2.2.2 i₀]
  refine ⟨hlb, le_antisymm ?_ (hlb ▸ mkSimNode_lb_le_ub hP p l hnodup)⟩
  let hex := exists_extremePoint_of_nonempty
    (exists_mem_partialLPMS_partialRealLB (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l))
  let x := hex.choose
  have hx_ext := hex.choose_spec
  have hx := extremePoints_subset hx_ext
  have hlb_eq : partialRealLB (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l) = T := hlb
  have hsum0 : ∑ j : Fin n, subProcMatrix P (fixedJobSet l) j i₀ * x j i₀ = 0 := by
    have hnn : 0 ≤ ∑ j : Fin n, subProcMatrix P (fixedJobSet l) j i₀ * x j i₀ :=
      sum_nonneg fun j _ => mul_nonneg (subProcMatrix_nonneg hP _ j i₀) (hx.1 j i₀)
    have hle : pathRealOverhead P l i₀ +
        ∑ j : Fin n, subProcMatrix P (fixedJobSet l) j i₀ * x j i₀ ≤
        partialRealLB (subProcMatrix P (fixedJobSet l)) (pathRealOverhead P l) := hx.2.2.2 i₀
    linarith
  have hxj : ∀ j ∉ fixedJobSet l, x j i₀ = 0 ∧ x j i₁ = 1 := fun j hj => by
    have hterm : subProcMatrix P (fixedJobSet l) j i₀ * x j i₀ = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j' _ =>
        mul_nonneg (subProcMatrix_nonneg hP _ j' i₀) (hx.1 j' i₀)).mp hsum0 j (mem_univ j)
    rw [subProcMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hj] at hterm
    have hx0 : x j i₀ = 0 := (mul_eq_zero.mp hterm).resolve_left (hpos0 j hj).ne'
    have h1 : x j 0 + x j 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2.1 j
    have hx1 : x j i₁ = 1 := by
      fin_cases i₀ <;> fin_cases i₁ <;> (dsimp at hx0 ⊢; first | exact absurd rfl hne | linarith)
    exact ⟨hx0, hx1⟩
  have hround_eq : ∀ j ∉ fixedJobSet l, subRoundedSched hP l j = i₁ := fun j hj => by
    have hnf : j ∉ fracJobs x := fun hfr => by
      obtain ⟨i, h0, h1⟩ := mem_fracJobs.mp hfr
      rcases hi_cases i with rfl | rfl
      · linarith [(hxj j hj).1]
      · linarith [(hxj j hj).2]
    exact (exists_lstRounding_of_extremePoint hx_ext
      (subProcMatrix_nonneg hP (fixedJobSet l)) (pathRealOverhead_nonneg hP l)).choose_spec.1
      j hnf i₁ (hxj j hj).2
  rw [mkSimNode_ub, mkSimNode_sched_eq]
  refine makespan_le_of_forall_le fun i => ?_
  rw [machineLoad_roundSubSchedule_eq hP l hnodup i, machineLoad_def]
  have hsub_sum : (∑ j : Fin n,
      if subRoundedSched hP l j = i then subProcMatrix P (fixedJobSet l) j i else 0) =
      ∑ j ∈ (fixedJobSet l)ᶜ, if subRoundedSched hP l j = i then P j i else 0 := by
    have hz := sum_compl_subProcMatrix P (fixedJobSet l) i
      (fun j => if subRoundedSched hP l j = i then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hz
    simpa [ite_eq_right_iff] using hz
  rw [hsub_sum]
  rcases hi_cases i with hi | hi
  · rw [hi, sum_eq_zero fun j hj => by simp [hround_eq j (mem_compl.mp hj), hne.symm], hov0,
      add_zero]
  · rw [hi]
    calc pathRealOverhead P l i₁ +
          ∑ j ∈ (fixedJobSet l)ᶜ, (if subRoundedSched hP l j = i₁ then P j i₁ else 0)
        = pathRealOverhead P l i₁ + ∑ j ∈ (fixedJobSet l)ᶜ, P j i₁ := by
          congr 1; exact sum_congr rfl fun j hj => by simp [hround_eq j (mem_compl.mp hj)]
      _ ≤ T := hov1

/-- Inductive predicate characterizing valid nodes of the deterministic longest-job branching tree
rooted at `mkSimNode P p []`. -/
inductive IsSimTreeNode {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) :
    SimNode n m → Prop
  | root : IsSimTreeNode P p (mkSimNode P p [])
  | child {u : SimNode n m} {jStar : Fin n} (hu : IsSimTreeNode P p u)
      (hbr : u.branchJob? = some jStar) (i : Fin m) :
      IsSimTreeNode P p (mkSimNode P p ((jStar, i) :: u.fixedList))
/-- Every tree node is canonically reconstructed from its `fixedList`. -/
theorem IsSimTreeNode.eq_mkSimNode {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    {p : Fin n → ℕ} {u : SimNode n m} (hu : IsSimTreeNode P p u) :
    u = mkSimNode P p u.fixedList := by cases hu <;> rfl
/-- A chosen branching job at a valid tree node is not yet in `u.fixedJobs`. -/
theorem not_mem_fixedJobs_of_simBranchJob? {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    {p : Fin n → ℕ} {u : SimNode n m} (hu : IsSimTreeNode P p u) {jStar : Fin n}
    (hbr : u.branchJob? = some jStar) : jStar ∉ u.fixedJobs := by
  rw [hu.eq_mkSimNode] at hbr ⊢; rw [mkSimNode_branchJob?] at hbr; rw [mkSimNode_fixedJobs]
  exact (longestUnfixedJob?_eq_some p (fixedJobSet u.fixedList) hbr).1
/-- Every node in the branching tree has a duplicate-free list of fixed jobs. -/
theorem IsSimTreeNode.nodup {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {p : Fin n → ℕ}
    {u : SimNode n m} (hu : IsSimTreeNode P p u) : (u.fixedList.map Prod.fst).Nodup := by
  induction hu with
  | root => simp
  | @child u _ hu hbr _ ih =>
    have h := not_mem_fixedJobs_of_simBranchJob? hu hbr
    rw [hu.eq_mkSimNode, mkSimNode_fixedJobs] at h
    exact List.nodup_cons.mpr ⟨by simpa [fixedJobSet_def] using h, ih⟩
/-- Every valid tree node at depth `d` has the canonical fixed-job set `fixedJobsAtDepth p d`. -/
theorem IsSimTreeNode.fixedJobs_eq {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {p : Fin n → ℕ}
    {u : SimNode n m} (hu : IsSimTreeNode P p u) :
    u.fixedJobs = fixedJobsAtDepth p u.fixedList.length := by
  induction hu with
  | root => simp
  | @child u jStar hu hbr _ ih =>
    have hprev : fixedJobSet u.fixedList = fixedJobsAtDepth p u.fixedList.length := by
      have h1 : (mkSimNode P p u.fixedList).fixedJobs = u.fixedJobs := by rw [← hu.eq_mkSimNode]
      rw [← ih, ← h1, mkSimNode_fixedJobs]
    have hbr' : longestUnfixedJob? p (fixedJobsAtDepth p u.fixedList.length) = some jStar := by
      rw [← hprev, ← mkSimNode_branchJob? P p u.fixedList, ← hu.eq_mkSimNode]; exact hbr
    rw [mkSimNode_fixedJobs, mkSimNode_fixedList, List.length_cons, fixedJobsAtDepth_succ,
      fixedJobSet_cons, hprev, hbr']

/-! ### Rescaled Uniform Matrix -/

/-- Rescaled uniform matrix `P j i / partialRealLB P 0` (falling back to `P` when
`partialRealLB P 0 = 0`) on `uniformMatrix (p : Fin n → ℝ) (s : Fin m → ℝ)`. -/
noncomputable def scaledUniformProc {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ) :
    Fin n → Fin m → ℝ :=
  let P := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
  let T := partialRealLB P 0; if 0 < T then fun j i => P j i / T else P
/-- Definitional unfolding of `scaledUniformProc`. -/
theorem scaledUniformProc_def {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ) :
    scaledUniformProc p s = let P := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
      let T := partialRealLB P 0; if 0 < T then fun j i => P j i / T else P := by rfl
/-- Entries of `scaledUniformProc p s` are always nonnegative. -/
theorem scaledUniformProc_nonneg {n m : ℕ} (p : Fin n → ℕ) (s : Fin m → ℕ)
    (j : Fin n) (i : Fin m) : 0 ≤ scaledUniformProc p s j i := by
  rw [scaledUniformProc_def]; dsimp only
  have hP := uniformMatrix_nonneg (fun j' : Fin n => Nat.cast_nonneg (α := ℝ) (p j'))
    (fun i' : Fin m => Nat.cast_nonneg (α := ℝ) (s i'))
  split_ifs with hT <;> [exact div_nonneg (hP j i) hT.le; exact hP j i]
/-- When `0 < partialRealLB P 0`, `scaledUniformProc p s` satisfies `\eqref{const_norm}`. -/
theorem scaledUniformProc_pos_bounds {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ)
    (hT : 0 < partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0) :
    partialRealLB (scaledUniformProc p s) 0 = 1 ∧ 1 ≤ optMakespan (scaledUniformProc p s) 0 ∧
      optMakespan (scaledUniformProc p s) 0 ≤ 2 := by
  have hP := uniformMatrix_nonneg (fun j' : Fin n => Nat.cast_nonneg (α := ℝ) (p j'))
    (fun i' : Fin m => Nat.cast_nonneg (α := ℝ) (s i'))
  have heq : scaledUniformProc p s = fun j i =>
      uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ)) j i /
        partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0 := by
    rw [scaledUniformProc_def]; dsimp only; exact ite_eq_left_iff.mpr fun h => absurd hT h
  simpa [heq] using (partialRealLB_rescaled_bounds hP).2.2 hT
/-- When `¬ (0 < partialRealLB P 0)`, `partialRealLB P 0 = 0` and `optMakespan P 0 = 0`. -/
theorem scaledUniformProc_zero_bounds {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ)
    (hT : ¬ 0 < partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0) :
    partialRealLB (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0 = 0 ∧
      optMakespan (uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))) 0 = 0 ∧
      scaledUniformProc p s = uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ)) := by
  let P := uniformMatrix (fun j => (p j : ℝ)) (fun i => (s i : ℝ))
  have hP : ∀ j i, 0 ≤ P j i :=
    uniformMatrix_nonneg (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  have hT0 : partialRealLB P 0 = 0 := le_antisymm (not_lt.mp hT)
    ((unprunedRealLB_nonneg hP fun _ => le_rfl).trans (unprunedRealLB_le_partialRealLB P 0))
  have hopt_le : optMakespan P 0 ≤ 2 * partialRealLB P 0 := (partialRealLB_rescaled_bounds hP).2.1
  have hopt_nn : 0 ≤ optMakespan P 0 := optMakespan_nonneg hP fun _ => le_rfl
  refine ⟨hT0, by linarith, ?_⟩
  rw [scaledUniformProc_def]; dsimp only; exact ite_eq_right_iff.mpr fun h => absurd h hT

/-! ### Queue Operations, Filtering, and State Machine -/

/-- Minimum `lb` value over a list of active `SimNode`s (or `0` if empty). -/
def listMinSimLB {n m : ℕ} : List (SimNode n m) → ℝ
  | [] => 0 | u :: us => us.foldl (fun acc w => min acc w.lb) u.lb
private lemma foldl_min_sim_le_init {n m : ℕ} (us : List (SimNode n m)) (a : ℝ) :
    us.foldl (fun acc w => min acc w.lb) a ≤ a := by
  induction us generalizing a with
  | nil => exact le_rfl | cons _ _ ih => exact (ih _).trans (min_le_left _ _)
private lemma foldl_min_sim_le_of_mem {n m : ℕ} {us : List (SimNode n m)} {u : SimNode n m}
    (hu : u ∈ us) (a : ℝ) : us.foldl (fun acc w => min acc w.lb) a ≤ u.lb := by
  induction us generalizing a with
  | nil => simp at hu
  | cons _ ws ih => rcases List.mem_cons.mp hu with rfl | hm <;>
      [exact (foldl_min_sim_le_init ws _).trans (min_le_right _ _); exact ih hm _]
private lemma exists_eq_foldl_min_sim {n m : ℕ} (us : List (SimNode n m)) (a : ℝ) :
    us.foldl (fun acc w => min acc w.lb) a = a ∨
      ∃ u ∈ us, u.lb = us.foldl (fun acc w => min acc w.lb) a := by
  induction us generalizing a with
  | nil => exact Or.inl rfl
  | cons w _ ih =>
    rcases ih (min a w.lb) with h | ⟨u, hu, heq⟩
    · rw [List.foldl_cons, h]; rcases min_cases a w.lb with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        [exact Or.inl hm; exact Or.inr ⟨w, List.mem_cons_self, hm.symm⟩]
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩
/-- Every active node in `q` has `listMinSimLB q ≤ u.lb`. -/
theorem listMinSimLB_le {n m : ℕ} {q : List (SimNode n m)} {u : SimNode n m} (hu : u ∈ q) :
    listMinSimLB q ≤ u.lb := by
  cases q with
  | nil => simp at hu
  | cons _ ws => rcases List.mem_cons.mp hu with rfl | hmem <;>
      [exact foldl_min_sim_le_init ws _; exact foldl_min_sim_le_of_mem hmem _]
private lemma exists_mem_eq_listMinSimLB {n m : ℕ} {q : List (SimNode n m)} (hq : q ≠ []) :
    ∃ u ∈ q, u.lb = listMinSimLB q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons w ws => rcases exists_eq_foldl_min_sim ws w.lb with h | ⟨u, hu, heq⟩ <;>
      [exact ⟨w, List.mem_cons_self, h.symm⟩; exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩]
private noncomputable def extractSimByLB {n m : ℕ} (target : ℝ) :
    List (SimNode n m) → Option (SimNode n m × List (SimNode n m))
  | [] => none
  | u :: us => @ite _ (u.lb = target) (Classical.propDecidable _) (some (u, us))
      (match extractSimByLB target us with | none => none | some (v, rest) => some (v, u :: rest))
private lemma extractSimByLB_spec {n m : ℕ} {target : ℝ} {q : List (SimNode n m)}
    (hex : ∃ u ∈ q, u.lb = target) :
    ∃ v rest, extractSimByLB target q = some (v, rest) ∧ v.lb = target ∧ q.Perm (v :: rest) := by
  classical
  induction q with
  | nil => simp at hex
  | cons u us ih =>
    by_cases hu : u.lb = target
    · exact ⟨u, us, by simp [extractSimByLB, hu], hu, List.Perm.refl _⟩
    · obtain ⟨w, hw, hlb⟩ := hex
      have hex' : ∃ w ∈ us, w.lb = target :=
        (List.mem_cons.mp hw).elim (fun h => absurd (h ▸ hlb) hu) fun hm => ⟨w, hm, hlb⟩
      obtain ⟨v, rest, hrec, hvlb, hperm⟩ := ih hex'
      exact ⟨v, u :: rest, by simp [extractSimByLB, hu, hrec], hvlb,
        (hperm.cons u).trans (List.Perm.swap v u rest)⟩
/-- Pop the next node from the active queue according to `strategy`. -/
noncomputable def popSimNode {n m : ℕ} (strategy : SelectionStrategy) (q : List (SimNode n m)) :
    Option (SimNode n m × List (SimNode n m)) := match strategy with
  | .bestFirst => extractSimByLB (listMinSimLB q) q
  | .breadthFirst => match q with | [] => none | v :: rest => some (v, rest)
/-- Specification of `popSimNode` on nonempty queues. -/
theorem popSimNode_spec {n m : ℕ} (strategy : SelectionStrategy) {q : List (SimNode n m)}
    (hq : q ≠ []) : ∃ v rest, popSimNode strategy q = some (v, rest) ∧ q.Perm (v :: rest) ∧
      (strategy = .bestFirst → v.lb = listMinSimLB q) := by
  cases strategy with
  | bestFirst =>
    obtain ⟨v, rest, hpop, hlb, hperm⟩ := extractSimByLB_spec (exists_mem_eq_listMinSimLB hq)
    exact ⟨v, rest, hpop, hperm, fun _ => hlb⟩
  | breadthFirst => cases q with
    | nil => exact absurd rfl hq | cons v rest => exact ⟨v, rest, rfl, List.Perm.refl _, by simp⟩
/-- Under breadth-first search, `popSimNode` pops the head of a nonempty queue. -/
theorem popSimNode_breadthFirst_cons {n m : ℕ} (u : SimNode n m) (us : List (SimNode n m)) :
    popSimNode .breadthFirst (u :: us) = some (u, us) := by rfl
/-- Under best-first search, `popSimNode` pops the head when its lower bound equals the queue
minimum. -/
theorem popSimNode_bestFirst_cons_of_eq {n m : ℕ} {u : SimNode n m} {us : List (SimNode n m)}
    (h : u.lb = listMinSimLB (u :: us)) :
    popSimNode .bestFirst (u :: us) = some (u, us) := by
  simp [popSimNode, extractSimByLB, h]
/-- Generate the `m` child subproblems of `v` when `v.branchJob? = some jStar`. -/
noncomputable def expandSimChildren {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (p : Fin n → ℕ) (v : SimNode n m) : List (SimNode n m) := match v.branchJob? with
  | none => []
  | some jStar => (List.finRange m).map (fun i => mkSimNode P p ((jStar, i) :: v.fixedList))
/-- Definitional unfolding of `expandSimChildren`. -/
theorem expandSimChildren_def {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (v : SimNode n m) : expandSimChildren P p v = match v.branchJob? with
      | none => []
      | some jStar =>
          (List.finRange m).map (fun i => mkSimNode P p ((jStar, i) :: v.fixedList)) := by rfl
/-- Update the global upper bound `LUB` and champion schedule across a list of child nodes. -/
noncomputable def updateBestSimUB {n m : ℕ} (lub : ℝ) (sched : Schedule n m) :
    List (SimNode n m) → ℝ × Schedule n m
  | [] => (lub, sched)
  | c :: cs => @ite _ (c.ub < lub) (Classical.propDecidable _)
      (updateBestSimUB c.ub c.sched cs) (updateBestSimUB lub sched cs)
private lemma updateBestSimUB_cons {n m : ℕ} (lub : ℝ) (sched : Schedule n m)
    (c : SimNode n m) (cs : List (SimNode n m)) :
    updateBestSimUB lub sched (c :: cs) = @ite _ (c.ub < lub) (Classical.propDecidable _)
      (updateBestSimUB c.ub c.sched cs) (updateBestSimUB lub sched cs) := rfl
private lemma updateBestSimUB_le_init {n m : ℕ} (lub : ℝ) (sched : Schedule n m)
    (cs : List (SimNode n m)) : (updateBestSimUB lub sched cs).1 ≤ lub := by
  classical
  induction cs generalizing lub sched with
  | nil => exact le_rfl
  | cons c _ ih =>
    rw [updateBestSimUB_cons]; split_ifs with h
    exacts [(ih c.ub c.sched).trans (le_of_lt h), ih lub sched]
/-- The updated global upper bound is at most `c.ub` for every child `c ∈ cs`. -/
theorem updateBestSimUB_le_of_mem {n m : ℕ} (lub : ℝ) (sched : Schedule n m)
    {cs : List (SimNode n m)} {c : SimNode n m} (hc : c ∈ cs) :
    (updateBestSimUB lub sched cs).1 ≤ c.ub := by
  classical
  induction cs generalizing lub sched with
  | nil => simp at hc
  | cons c' cs ih =>
    rw [updateBestSimUB_cons]; rcases List.mem_cons.mp hc with rfl | hm
    · split_ifs with h
      exacts [updateBestSimUB_le_init c.ub c.sched cs,
        (updateBestSimUB_le_init lub sched cs).trans (not_lt.mp h)]
    · split_ifs <;> [exact ih c'.ub c'.sched hm; exact ih lub sched hm]
private lemma updateBestSimUB_spec {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (lub : ℝ) (sched : Schedule n m) (cs : List (SimNode n m))
    (hlub : lub = makespan P 0 sched) (hcs : ∀ c ∈ cs, c.ub = makespan P 0 c.sched) :
    (updateBestSimUB lub sched cs).1 = makespan P 0 (updateBestSimUB lub sched cs).2 := by
  classical
  induction cs generalizing lub sched with
  | nil => exact hlub
  | cons c _ ih =>
    rw [updateBestSimUB_cons]
    have hcs' := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    split_ifs <;> [exact ih c.ub c.sched (hcs c List.mem_cons_self) hcs';
      exact ih lub sched hlub hcs']

/-- Sequential child filter enforcing `c.lb < lub`, `c.overhead i ≤ 2 * (1 + ε) ^ 2`, and
`ε`-similarity pruning against `seen_d`, immediately inserting accepted children into `seen_d`. -/
noncomputable def filterSimChildren {n m : ℕ} (ε lub : ℝ) :
    List (SimNode n m) → List (SimNode n m) → List (SimNode n m) × List (SimNode n m)
  | [], seen_d => ([], seen_d)
  | c :: cs, seen_d =>
    @ite _ (c.lb < lub ∧ (∀ i : Fin m, c.overhead i ≤ 2 * (1 + ε) ^ 2) ∧
        (∀ w ∈ seen_d, ¬ SimProfile n ε w.overhead c.overhead)) (Classical.propDecidable _)
      (let res := filterSimChildren ε lub cs (c :: seen_d); (c :: res.1, res.2))
      (filterSimChildren ε lub cs seen_d)

/-- Base equation for `filterSimChildren` on an empty child list. -/
@[simp] theorem filterSimChildren_nil {n m : ℕ} (ε lub : ℝ) (seen_d : List (SimNode n m)) :
    filterSimChildren ε lub [] seen_d = ([], seen_d) := by rfl

/-- Step equation for `filterSimChildren` on a non-empty child list. -/
theorem filterSimChildren_cons {n m : ℕ} (ε lub : ℝ) (c : SimNode n m)
    (cs seen_d : List (SimNode n m)) :
    filterSimChildren ε lub (c :: cs) seen_d =
      @ite _ (c.lb < lub ∧ (∀ i : Fin m, c.overhead i ≤ 2 * (1 + ε) ^ 2) ∧
          (∀ w ∈ seen_d, ¬ SimProfile n ε w.overhead c.overhead)) (Classical.propDecidable _)
        (let res := filterSimChildren ε lub cs (c :: seen_d); (c :: res.1, res.2))
        (filterSimChildren ε lub cs seen_d) := by rfl

/-- Specification of `filterSimChildren`. -/
theorem filterSimChildren_spec {n m : ℕ} (ε lub : ℝ) (children seen_d : List (SimNode n m)) :
    let (unpruned, seen') := filterSimChildren ε lub children seen_d
    unpruned.length ≤ children.length ∧
    (∀ c ∈ unpruned, c ∈ children ∧ c.lb < lub ∧ ∀ i : Fin m, c.overhead i ≤ 2 * (1 + ε) ^ 2) ∧
    (∀ w ∈ seen_d, w ∈ seen') ∧ (∀ c ∈ unpruned, c ∈ seen') ∧
    (∀ w ∈ seen', w ∈ seen_d ∨ w ∈ unpruned) ∧ (children.Nodup → unpruned.Nodup) ∧
    (0 ≤ ε → seen_d.Pairwise (fun u w => ¬ SimProfile n ε u.overhead w.overhead) →
      seen'.Pairwise (fun u w => ¬ SimProfile n ε u.overhead w.overhead)) ∧
    (∀ c ∈ children, c ∈ unpruned ∨ lub ≤ c.lb ∨
      (∃ i : Fin m, 2 * (1 + ε) ^ 2 < c.overhead i) ∨
      ∃ w ∈ seen', SimProfile n ε w.overhead c.overhead) := by
  classical
  induction children generalizing seen_d with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h, fun _ h => h, fun _ h => by simp at h,
      fun _ h => Or.inl h, fun _ => List.nodup_nil, fun _ hp => hp, fun _ h => by simp at h⟩
  | cons c _ ih =>
    dsimp only; rw [filterSimChildren_cons]; split_ifs with hkeep
    · obtain ⟨hlen, hmem, hsub, huseen, hsor, hnd, hpair, hcov⟩ := ih (c :: seen_d)
      refine ⟨Nat.succ_le_succ hlen, fun x hx => ?_, fun w hw => hsub w (List.mem_cons_of_mem _ hw),
        fun x hx => ?_, fun w hw => ?_, fun hl => ?_, fun hε hp => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        exacts [⟨List.mem_cons_self, hkeep.1, hkeep.2.1⟩,
          ⟨List.mem_cons_of_mem _ (hmem x hx').1, (hmem x hx').2⟩]
      · exact (List.mem_cons.mp hx).elim (fun h => h ▸ hsub c List.mem_cons_self) (huseen x)
      · exact (hsor w hw).elim (fun hw' => (List.mem_cons.mp hw').elim
          (fun h => h ▸ Or.inr List.mem_cons_self) Or.inl)
          fun hw' => Or.inr (List.mem_cons_of_mem _ hw')
      · rw [List.nodup_cons] at hl ⊢; exact ⟨fun hc => hl.1 (hmem c hc).1, hnd hl.2⟩
      · exact hpair hε
          (List.pairwise_cons.mpr ⟨fun w hw hs => hkeep.2.2 w hw (simProfile_symm hs), hp⟩)
      · exact (List.mem_cons.mp hx).elim (fun h => h ▸ Or.inl List.mem_cons_self)
          fun hx' => (hcov x hx').elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr
    · obtain ⟨hlen, hmem, hsub, huseen, hsor, hnd, hpair, hcov⟩ := ih seen_d
      refine ⟨hlen.trans (Nat.le_succ _),
        fun x hx => ⟨List.mem_cons_of_mem _ (hmem x hx).1, (hmem x hx).2⟩,
        hsub, huseen, hsor, fun hl => hnd (List.nodup_cons.mp hl).2, hpair, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · by_cases h1 : x.lb < lub
        · by_cases h2 : ∀ i : Fin m, x.overhead i ≤ 2 * (1 + ε) ^ 2
          · obtain ⟨w, hw, hs⟩ : ∃ w ∈ seen_d, SimProfile n ε w.overhead x.overhead := by
              by_contra! hall; exact hkeep ⟨h1, h2, hall⟩
            exact Or.inr (Or.inr (Or.inr ⟨w, hsub w hw, hs⟩))
          · push Not at h2; exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl (not_lt.mp h1))
      · exact hcov x hx'

/-- State of the similarity-profile branch-and-bound algorithm for `Qm || C_max`. -/
structure SimBBState (n m : ℕ) where
  /-- Active nodes remaining in the frontier queue. -/
  queue : List (SimNode n m)
  /-- Best integer schedule discovered so far. -/
  bestSched : Schedule n m
  /-- Global upper bound `LUB` (makespan of `bestSched`). -/
  lub : ℝ
  /-- Global lower bound `LLB` (minimum `lb` among active nodes). -/
  llb : ℝ
  /-- Number of processed nodes in the branching tree. -/
  processedNodes : ℕ
  /-- List of internal nodes popped and expanded so far. -/
  expanded : List (SimNode n m)
  /-- Accepted nodes indexed by tree depth `d`. -/
  seen : ℕ → List (SimNode n m)

/-- Output returned by the similarity-profile branch-and-bound algorithm. -/
structure SimBBResult (n m : ℕ) where
  /-- Returned integer schedule. -/
  schedule : Schedule n m
  /-- Final global upper bound `LUB`. -/
  upperBound : ℝ
  /-- Final global lower bound `LLB`. -/
  lowerBound : ℝ
  /-- Total number of processed nodes. -/
  processedNodes : ℕ

/-- Initial branch-and-bound state at the root node. -/
noncomputable def initSimBBState {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (p : Fin n → ℕ) : SimBBState n m :=
  let root := mkSimNode P p []
  { queue := [root], bestSched := root.sched, lub := root.ub, llb := root.lb,
    processedNodes := 1, expanded := [], seen := fun d => if d = 0 then [root] else [] }
/-- Initial frontier queue of `initSimBBState P p`. -/
@[simp] theorem initSimBBState_queue {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) :
    (initSimBBState P p).queue = [mkSimNode P p []] := by rfl
/-- Initial upper bound of `initSimBBState P p`. -/
@[simp] theorem initSimBBState_lub {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) :
    (initSimBBState P p).lub = (mkSimNode P p []).ub := by rfl
/-- Initial expanded-node list of `initSimBBState P p`. -/
@[simp] theorem initSimBBState_expanded {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (p : Fin n → ℕ) : (initSimBBState P p).expanded = [] := by rfl
/-- Initial seen-node map of `initSimBBState P p`. -/
@[simp] theorem initSimBBState_seen {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ)
    (p : Fin n → ℕ) (d : ℕ) :
    (initSimBBState P p).seen d = if d = 0 then [mkSimNode P p []] else [] := by rfl

/-- Single transition step of the similarity-profile branch-and-bound state machine. -/
noncomputable def simProfStep (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m) : SimBBState n m :=
  match popSimNode strategy s.queue with
  | none => s
  | some (v, rest) =>
    let children := expandSimChildren P p v
    let (lub', sched') := updateBestSimUB s.lub s.bestSched children
    let d := v.fixedList.length + 1
    let (unpruned, seen_d') := filterSimChildren ε lub' children (s.seen d)
    let queue' := rest ++ unpruned
    { queue := queue', bestSched := sched', lub := lub', llb := listMinSimLB queue',
      processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
      seen := fun k => if k = d then seen_d' else s.seen k }

/-- Definitional unfolding of `simProfStep`. -/
theorem simProfStep_def (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m) :
    simProfStep strategy P p ε s = match popSimNode strategy s.queue with
      | none => s
      | some (v, rest) =>
        let children := expandSimChildren P p v
        let (lub', sched') := updateBestSimUB s.lub s.bestSched children
        let d := v.fixedList.length + 1
        let (unpruned, seen_d') := filterSimChildren ε lub' children (s.seen d)
        let queue' := rest ++ unpruned
        { queue := queue', bestSched := sched', lub := lub', llb := listMinSimLB queue',
          processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
          seen := fun k => if k = d then seen_d' else s.seen k } := by rfl

/-- Termination measure for `simProfStep`: sum of `(m + 1) ^ (n - depth)` over active nodes. -/
def simQueueWeight (m n : ℕ) (q : List (SimNode n m)) : ℕ :=
  (q.map (fun u => (m + 1) ^ (n - u.fixedList.length))).sum

private lemma mem_expandSimChildren {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {p : Fin n → ℕ}
    {v c : SimNode n m} (hc : c ∈ expandSimChildren P p v) :
    ∃ jStar i, v.branchJob? = some jStar ∧ c = mkSimNode P p ((jStar, i) :: v.fixedList) := by
  rw [expandSimChildren_def] at hc; cases hbr : v.branchJob? with
  | none => simp [hbr] at hc
  | some jStar =>
    simp only [hbr, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨i, rfl⟩ := hc; exact ⟨jStar, i, rfl, rfl⟩

private lemma simQueueWeight_le_of_forall {m n : ℕ} (l : List (SimNode n m)) (bound : ℕ)
    (h : ∀ c ∈ l, (m + 1) ^ (n - c.fixedList.length) ≤ bound) :
    simQueueWeight m n l ≤ l.length * bound := by
  induction l with
  | nil => simp [simQueueWeight]
  | cons c _ ih =>
    simp only [simQueueWeight, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    have h1 := h c List.mem_cons_self
    have h2 := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'); omega

/-- Strict decrease of `simQueueWeight` across a single `simProfStep` on nonempty tree queues. -/
theorem simQueueWeight_step_lt (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m) (hne : s.queue ≠ [])
    (htree : ∀ u ∈ s.queue, IsSimTreeNode P p u) :
    simQueueWeight m n (simProfStep strategy P p ε s).queue < simQueueWeight m n s.queue := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popSimNode_spec strategy hne
  have hv_tree := htree v (hperm.symm.subset List.mem_cons_self)
  have hq_eq : simQueueWeight m n s.queue =
      (m + 1) ^ (n - v.fixedList.length) + simQueueWeight m n rest := by
    dsimp only [simQueueWeight]; rw [(hperm.map _).sum_eq]; simp
  set ch := expandSimChildren P p v; set lub' := (updateBestSimUB s.lub s.bestSched ch).1
  set unp := (filterSimChildren ε lub' ch (s.seen (v.fixedList.length + 1))).1
  have hstep_q : (simProfStep strategy P p ε s).queue = rest ++ unp := by
    simp [simProfStep_def, hpop, ch, lub', unp]
  rw [hq_eq, hstep_q, show simQueueWeight m n (rest ++ unp) =
    simQueueWeight m n rest + simQueueWeight m n unp by simp [simQueueWeight]]
  suffices simQueueWeight m n unp < (m + 1) ^ (n - v.fixedList.length) by omega
  obtain ⟨hlen_f, hmem_f, _⟩ := filterSimChildren_spec ε lub' ch (s.seen (v.fixedList.length + 1))
  cases hbr : v.branchJob? with
  | none =>
    have h0 : unp.length = 0 :=
      Nat.eq_zero_of_le_zero (hlen_f.trans_eq (by simp [ch, expandSimChildren_def, hbr]))
    rw [List.length_eq_zero_iff.mp h0]; simp [simQueueWeight]
  | some jStar =>
    have hjStar := not_mem_fixedJobs_of_simBranchJob? hv_tree hbr
    have hlen_lt : v.fixedList.length < n := by
      have hcard : v.fixedList.length = v.fixedJobs.card := by
        rw [show v.fixedJobs = fixedJobSet v.fixedList by cases hv_tree <;> rfl, fixedJobSet_def,
          List.toFinset_card_of_nodup hv_tree.nodup, List.length_map]
      have hle := card_le_univ (insert jStar v.fixedJobs)
      rw [card_insert_of_notMem hjStar, Fintype.card_fin] at hle; omega
    have hsum_le : simQueueWeight m n unp ≤ unp.length * (m + 1) ^ (n - v.fixedList.length - 1) :=
      simQueueWeight_le_of_forall unp _ fun c hc => by
        obtain ⟨_, _, _, rfl⟩ := mem_expandSimChildren (hmem_f c hc).1
        rw [mkSimNode_fixedList, List.length_cons, Nat.sub_add_eq]
    have hch_len : ch.length = m := by simp [ch, expandSimChildren_def, hbr]
    have hmul_lt : unp.length * (m + 1) ^ (n - v.fixedList.length - 1) <
        (m + 1) * (m + 1) ^ (n - v.fixedList.length - 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (hlen_f.trans_eq hch_len))
        (Nat.one_le_pow (n - v.fixedList.length - 1) (m + 1) (Nat.succ_pos m))
    have hexp : n - v.fixedList.length - 1 + 1 = n - v.fixedList.length := by omega
    rw [← pow_succ', hexp] at hmul_lt; exact lt_of_le_of_lt hsum_le hmul_lt

/-- Main similarity-profile B&B loop executing until `queue = []` or `LUB ≤ (1 + ε) * LLB`. -/
noncomputable def runSimProfLoop (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m) : SimBBState n m := by
  classical
  exact if hrun : (∀ u ∈ s.queue, IsSimTreeNode P p u) ∧
      ¬ (s.queue = [] ∨ s.lub ≤ (1 + ε) * s.llb) then
    have _hlt := simQueueWeight_step_lt strategy P p ε s (not_or.mp hrun.2).1 hrun.1
    runSimProfLoop strategy P p ε (simProfStep strategy P p ε s)
  else s
termination_by simQueueWeight m n s.queue

/-- Unstopped similarity-profile B&B loop executing until `queue = []` (`F^{sim-prof}`). -/
noncomputable def runSimProfUnstopped (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m) : SimBBState n m := by
  classical
  exact if hrun : (∀ u ∈ s.queue, IsSimTreeNode P p u) ∧ s.queue ≠ [] then
    have _hlt := simQueueWeight_step_lt strategy P p ε s hrun.2 hrun.1
    runSimProfUnstopped strategy P p ε (simProfStep strategy P p ε s)
  else s
termination_by simQueueWeight m n s.queue

/-- Similarity-profile B&B FPTAS for uniform parallel machine scheduling parameterized by
`strategy`. -/
noncomputable def simProfBBWith (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (s : Fin m → ℕ) (ε : ℝ) : SimBBResult n m :=
  let final := runSimProfLoop strategy (scaledUniformProc p s) p ε
    (initSimBBState (scaledUniformProc p s) p)
  { schedule := final.bestSched, upperBound := final.lub, lowerBound := final.llb,
    processedNodes := final.processedNodes }
/-- Best-first similarity-profile B&B FPTAS $A^{\mathrm{sim\text{-}prof}}_\varepsilon$. -/
noncomputable def simProfBB {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ) (ε : ℝ) :
    SimBBResult n m := simProfBBWith .bestFirst p s ε
/-- Schedule returned by `simProfBBWith`. -/
@[simp] theorem simProfBBWith_schedule (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (s : Fin m → ℕ) (ε : ℝ) : (simProfBBWith strategy p s ε).schedule =
      (runSimProfLoop strategy (scaledUniformProc p s) p ε
        (initSimBBState (scaledUniformProc p s) p)).bestSched := by rfl
/-- Processed node count returned by `simProfBBWith`. -/
@[simp] theorem simProfBBWith_processedNodes (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (s : Fin m → ℕ) (ε : ℝ) : (simProfBBWith strategy p s ε).processedNodes =
      (runSimProfLoop strategy (scaledUniformProc p s) p ε
        (initSimBBState (scaledUniformProc p s) p)).processedNodes := by rfl
/-- Schedule returned by `simProfBB`. -/
@[simp] theorem simProfBB_schedule {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ) (ε : ℝ) :
    (simProfBB p s ε).schedule = (simProfBBWith .bestFirst p s ε).schedule := by rfl
/-- Processed node count returned by `simProfBB`. -/
@[simp] theorem simProfBB_processedNodes {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (s : Fin m → ℕ)
    (ε : ℝ) :
    (simProfBB p s ε).processedNodes = (simProfBBWith .bestFirst p s ε).processedNodes := by rfl

/-! ### Structural Invariants and Trajectory Helpers -/

/-- Structural invariant preserved across all iterations of `simProfStep`. -/
structure SimBBInv {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ)
    (s : SimBBState n m) : Prop where
  /-- Every active node in `queue` is a valid tree node. -/
  queue_tree : ∀ u ∈ s.queue, IsSimTreeNode P p u
  /-- Every expanded node in `expanded` is a valid tree node. -/
  expanded_tree : ∀ v ∈ s.expanded, IsSimTreeNode P p v
  /-- Every node in `seen d` has depth `d`. -/
  seen_depth : ∀ d, ∀ w ∈ s.seen d, w.fixedList.length = d
  /-- Depth `0` contains only the root node. -/
  seen_zero : s.seen 0 = [mkSimNode P p []]
  /-- No node at depth `d ≥ max 1 n` can enter `seen d`. -/
  seen_ge_n : ∀ d, 1 ≤ d → n ≤ d → s.seen d = []
  /-- Accepted nodes at each depth `1 ≤ d` have pairwise non-`ε`-similar profiles. -/
  seen_pairwise : ∀ d, 1 ≤ d →
    (s.seen d).Pairwise (fun u w => ¬ SimProfile n ε u.overhead w.overhead)
  /-- Every accepted node at depth `1 ≤ d` satisfies the `2 * (1 + ε)^2` box bound. -/
  seen_box : ∀ d, 1 ≤ d → ∀ w ∈ s.seen d, ∀ i : Fin m, w.overhead i ≤ 2 * (1 + ε) ^ 2
  /-- Every node in `queue ++ expanded` belongs to `seen` at its depth. -/
  mem_seen_of_queue_or_expanded : ∀ u ∈ s.queue ++ s.expanded, u ∈ s.seen u.fixedList.length
  /-- Every node in `seen d` is either active in `queue` or already in `expanded`. -/
  seen_subset : ∀ d, ∀ w ∈ s.seen d, w ∈ s.queue ∨ w ∈ s.expanded
  /-- `lub` equals the makespan of `bestSched`. -/
  lub_eq_makespan : s.lub = makespan P 0 s.bestSched
  /-- `llb` is at most `u.lb` for every active node `u`. -/
  llb_le : ∀ u ∈ s.queue, s.llb ≤ u.lb
  /-- `processedNodes` equals `1 + expanded.length`. -/
  processed_eq : s.processedNodes = 1 + s.expanded.length
  /-- No node is expanded twice. -/
  expanded_nodup : s.expanded.Nodup
  /-- No node appears twice in `queue`. -/
  queue_nodup : s.queue.Nodup
  /-- Expanded nodes are disjoint from `queue`. -/
  expanded_disjoint_queue : ∀ v ∈ s.expanded, v ∉ s.queue
  /-- Every node in `queue ++ expanded` is the root or a child of an expanded node. -/
  created_from_expanded : ∀ u ∈ s.queue ++ s.expanded,
    u = mkSimNode P p [] ∨ ∃ w ∈ s.expanded, ∃ jStar i, w.branchJob? = some jStar ∧
      u = mkSimNode P p ((jStar, i) :: w.fixedList)

/-- Every accepted node in `seen d` is a valid tree node. -/
theorem SimBBInv.seen_tree {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ} {p : Fin n → ℕ} {ε : ℝ}
    {s : SimBBState n m} (hinv : SimBBInv P p ε s) (d : ℕ) {w : SimNode n m}
    (hw : w ∈ s.seen d) : IsSimTreeNode P p w :=
  (hinv.seen_subset d w hw).elim (hinv.queue_tree w) (hinv.expanded_tree w)

/-- Every accepted node has nonnegative overhead when `P ≥ 0`. -/
theorem SimBBInv.seen_nonneg {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℝ}
    (hP : ∀ j i, 0 ≤ P j i) {p : Fin n → ℕ} {ε : ℝ} {s : SimBBState n m}
    (hinv : SimBBInv P p ε s) (d : ℕ) {w : SimNode n m} (hw : w ∈ s.seen d) (i : Fin m) :
    0 ≤ w.overhead i := by
  rw [(hinv.seen_tree d hw).eq_mkSimNode, mkSimNode_overhead]; exact pathRealOverhead_nonneg hP _ i

/-- The initial state `initSimBBState P p` satisfies `SimBBInv P p ε`. -/
theorem initSimBBState_inv {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ)
    (ε : ℝ) : SimBBInv P p ε (initSimBBState P p) :=
  { queue_tree := fun u hu => by
      simp only [initSimBBState_queue, List.mem_singleton] at hu; subst hu; exact .root
    expanded_tree := fun _ hv => by simp at hv
    seen_depth := fun d w hw => by
      simp only [initSimBBState_seen] at hw; split_ifs at hw <;> simp_all
    seen_zero := by simp
    seen_ge_n := fun d hd _ => by simp [Nat.ne_of_gt hd]
    seen_pairwise := fun d hd => by simp [Nat.ne_of_gt hd]
    seen_box := fun d hd w hw => by simp [Nat.ne_of_gt hd] at hw
    mem_seen_of_queue_or_expanded := fun u hu => by
      simp only [initSimBBState_queue, initSimBBState_expanded, List.append_nil,
        List.mem_singleton] at hu; subst hu; simp
    seen_subset := fun d w hw => by
      simp only [initSimBBState_seen] at hw; split_ifs at hw <;> [simp_all; simp at hw]
    lub_eq_makespan := rfl
    llb_le := fun u hu => by
      simp only [initSimBBState_queue, List.mem_singleton] at hu; subst hu; exact le_rfl
    processed_eq := rfl, expanded_nodup := List.nodup_nil, queue_nodup := List.nodup_singleton _
    expanded_disjoint_queue := fun _ hv => by simp at hv
    created_from_expanded := fun u hu => by
      simp only [initSimBBState_queue, initSimBBState_expanded, List.append_nil,
        List.mem_singleton] at hu; exact Or.inl hu }

/-- Every single step `simProfStep strategy P p ε s` from a nonempty queue preserves
`SimBBInv P p ε` whenever `P ≥ 0` and `0 ≤ ε`. -/
theorem simProfStep_preserves_inv (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {s : SimBBState n m} (hinv : SimBBInv P p ε s) (hne : s.queue ≠ []) :
    SimBBInv P p ε (simProfStep strategy P p ε s) := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popSimNode_spec strategy hne
  have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
  have hv_tree := hinv.queue_tree v hv_mem
  have hv_not_exp : v ∉ s.expanded := fun h => hinv.expanded_disjoint_queue v h hv_mem
  have hvr_nd := hperm.nodup_iff.mp hinv.queue_nodup
  have hv_not_rest := (List.nodup_cons.mp hvr_nd).1; have hrest_nd := (List.nodup_cons.mp hvr_nd).2
  have hrest_mem : ∀ u ∈ rest, u ∈ s.queue ∧ u ≠ v := fun u hu =>
    ⟨hperm.symm.subset (List.mem_cons_of_mem _ hu), fun heq => hv_not_rest (heq ▸ hu)⟩
  set ch := expandSimChildren P p v
  set lub' := (updateBestSimUB s.lub s.bestSched ch).1
  set sched' := (updateBestSimUB s.lub s.bestSched ch).2
  set d := v.fixedList.length + 1
  set unp := (filterSimChildren ε lub' ch (s.seen d)).1
  set seen_d' := (filterSimChildren ε lub' ch (s.seen d)).2
  set queue' := rest ++ unp
  obtain ⟨_, hmem_f, hseen_sub, hunpr_seen, hseen_or, hnodup_f, hpair_f, _⟩ :=
    filterSimChildren_spec ε lub' ch (s.seen d)
  have hch_tree : ∀ c ∈ ch, IsSimTreeNode P p c := fun c hc => by
    obtain ⟨jStar, i, hbr, rfl⟩ := mem_expandSimChildren hc; exact IsSimTreeNode.child hv_tree hbr i
  have hch_depth : ∀ c ∈ ch, c.fixedList.length = d := fun c hc => by
    obtain ⟨_, _, _, rfl⟩ := mem_expandSimChildren hc; rfl
  have hlub'_mk := updateBestSimUB_spec P s.lub s.bestSched ch hinv.lub_eq_makespan fun c hc => by
    rw [(hch_tree c hc).eq_mkSimNode, mkSimNode_ub]
  rw [show simProfStep strategy P p ε s =
      { queue := queue', bestSched := sched', lub := lub', llb := listMinSimLB queue',
        processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
        seen := fun k => if k = d then seen_d' else s.seen k } by
      simp [simProfStep_def, hpop, ch, lub', sched', d, unp, seen_d', queue']]
  have hchild_not_old : ∀ c ∈ ch, c ∉ s.queue ++ s.expanded := fun c hc hmem => by
    obtain ⟨_, _, _, rfl⟩ := mem_expandSimChildren hc
    rcases hinv.created_from_expanded _ hmem with hroot | ⟨w, hw_exp, _, _, _, heq⟩
    · have := congrArg (List.length ∘ SimNode.fixedList) hroot; simp at this
    · have hv_fl := List.tail_eq_of_cons_eq (congrArg SimNode.fixedList heq)
      have hvw : v = w := by
        rw [hv_tree.eq_mkSimNode, (hinv.expanded_tree w hw_exp).eq_mkSimNode, hv_fl]
      exact hv_not_exp (hvw ▸ hw_exp)
  have hch_nodup : ch.Nodup := by
    cases hbr : v.branchJob? with
    | none => simp [ch, expandSimChildren_def, hbr]
    | some jStar =>
      simp only [ch, expandSimChildren_def, hbr]
      exact (List.nodup_finRange m).map fun _ _ h =>
        (Prod.ext_iff.mp (List.cons.inj (mkSimNode_inj P p h)).1).2
  have hseen_ge_n' : ∀ k, 1 ≤ k → n ≤ k → (if k = d then seen_d' else s.seen k) = [] := by
    intro k hk1 hkn; split_ifs with hkd
    · subst hkd
      have hunp0 : unp = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
        have hc_ch := (hmem_f c hc).1; have hc_t := hch_tree c hc_ch
        have hcard : c.fixedList.length = (fixedJobSet c.fixedList).card := by
          rw [fixedJobSet_def, List.toFinset_card_of_nodup hc_t.nodup, List.length_map]
        have hle_n := (card_le_univ (fixedJobSet c.fixedList)).trans_eq (Fintype.card_fin n)
        have hcd := hch_depth c hc_ch
        have huniv : fixedJobSet c.fixedList = univ :=
          eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
        have hlb_eq : c.lb = c.ub := by
          rw [hc_t.eq_mkSimNode, mkSimNode_lb, mkSimNode_ub]
          exact (mkSimNode_ub_eq_lb_of_fixed_univ hP p c.fixedList hc_t.nodup huniv).symm
        linarith [(hmem_f c hc).2.1, updateBestSimUB_le_of_mem s.lub s.bestSched hc_ch]
      exact List.eq_nil_iff_forall_not_mem.mpr fun w hw => (hseen_or w hw).elim
        (fun h => by rw [hinv.seen_ge_n d hk1 hkn] at h; simp at h)
        (fun h => by change w ∈ unp at h; rw [hunp0] at h; simp at h)
    · exact hinv.seen_ge_n k hk1 hkn
  refine
    { queue_tree := fun u hu => (List.mem_append.mp hu).elim
        (fun hr => hinv.queue_tree u (hrest_mem u hr).1) (fun h => hch_tree u (hmem_f u h).1)
      expanded_tree := fun u hu =>
        (List.mem_cons.mp hu).elim (fun h => h ▸ hv_tree) (hinv.expanded_tree u)
      seen_depth := fun k w hw => by
        dsimp only at hw; split_ifs at hw with hkd
        · subst hkd
          exact (hseen_or w hw).elim (hinv.seen_depth d w) fun h => hch_depth w (hmem_f w h).1
        · exact hinv.seen_depth k w hw
      seen_zero := by simp [show (0 : ℕ) ≠ d by omega, hinv.seen_zero]
      seen_ge_n := hseen_ge_n'
      seen_pairwise := fun k hk => by
        dsimp only; split_ifs with hkd
        · subst hkd; exact hpair_f hε (hinv.seen_pairwise d hk)
        · exact hinv.seen_pairwise k hk
      seen_box := fun k hk w hw i => by
        dsimp only at hw; split_ifs at hw with hkd
        · subst hkd
          exact (hseen_or w hw).elim
            (fun h => hinv.seen_box d hk w h i) fun h => (hmem_f w h).2.2 i
        · exact hinv.seen_box k hk w hw i
      mem_seen_of_queue_or_expanded := fun u hu => by
        dsimp only; rcases List.mem_append.mp hu with hu_q | hu_e
        · rcases List.mem_append.mp hu_q with hu_r | hu_u
          · have hs := hinv.mem_seen_of_queue_or_expanded u
              (List.mem_append_left _ (hrest_mem u hu_r).1)
            split_ifs with hkd; exacts [hseen_sub u (hkd ▸ hs), hs]
          · rw [hch_depth u (hmem_f u hu_u).1, ite_eq_left_iff.mpr fun h => absurd rfl h]
            exact hunpr_seen u hu_u
        · have hs : u ∈ s.seen u.fixedList.length := (List.mem_cons.mp hu_e).elim
            (fun h => h ▸ hinv.mem_seen_of_queue_or_expanded v (List.mem_append_left _ hv_mem))
            (fun h => hinv.mem_seen_of_queue_or_expanded u (List.mem_append_right _ h))
          split_ifs with hkd; exacts [hseen_sub u (hkd ▸ hs), hs]
      seen_subset := fun k w hw => by
        have hprev : (w ∈ s.queue ∨ w ∈ s.expanded) → w ∈ queue' ∨ w ∈ v :: s.expanded := by
          rintro (hw_q | hw_e)
          · rcases List.mem_cons.mp (hperm.subset hw_q) with rfl | hw_r
            exacts [Or.inr List.mem_cons_self, Or.inl (List.mem_append_left _ hw_r)]
          · exact Or.inr (List.mem_cons_of_mem _ hw_e)
        dsimp only at hw; split_ifs at hw
        · exact (hseen_or w hw).elim (fun h => hprev (hinv.seen_subset d w h))
            fun h => Or.inl (List.mem_append_right _ h)
        · exact hprev (hinv.seen_subset k w hw)
      lub_eq_makespan := hlub'_mk, llb_le := fun _ hu => listMinSimLB_le hu
      processed_eq := by simp [hinv.processed_eq]; omega
      expanded_nodup := List.nodup_cons.mpr ⟨hv_not_exp, hinv.expanded_nodup⟩
      queue_nodup := hrest_nd.append (hnodup_f hch_nodup) fun u hr hu =>
        hchild_not_old u (hmem_f u hu).1 (List.mem_append_left _ (hrest_mem u hr).1)
      expanded_disjoint_queue := fun w hw hmem => by
        rcases List.mem_cons.mp hw with rfl | hw_e
        · exact (List.mem_append.mp hmem).elim hv_not_rest
            fun h => hchild_not_old w (hmem_f w h).1 (List.mem_append_left _ hv_mem)
        · exact (List.mem_append.mp hmem).elim
            (fun hr => hinv.expanded_disjoint_queue w hw_e (hrest_mem w hr).1)
            (fun hu => hchild_not_old w (hmem_f w hu).1 (List.mem_append_right _ hw_e))
      created_from_expanded := fun u hu => by
        have hlift : u ∈ s.queue ++ s.expanded → u = mkSimNode P p [] ∨
            ∃ w ∈ v :: s.expanded, ∃ jStar i, w.branchJob? = some jStar ∧
              u = mkSimNode P p ((jStar, i) :: w.fixedList) := fun h =>
          (hinv.created_from_expanded u h).elim Or.inl
            fun ⟨w, hw, j, i, hbr, heq⟩ => Or.inr ⟨w, List.mem_cons_of_mem _ hw, j, i, hbr, heq⟩
        rcases List.mem_append.mp hu with hu_q | hu_e
        · rcases List.mem_append.mp hu_q with hu_r | hu_u
          · exact hlift (List.mem_append_left _ (hrest_mem u hu_r).1)
          · obtain ⟨jStar, i, hbr, heq⟩ := mem_expandSimChildren (hmem_f u hu_u).1
            exact Or.inr ⟨v, List.mem_cons_self, jStar, i, hbr, heq⟩
        · rcases List.mem_cons.mp hu_e with rfl | h
          exacts [hlift (List.mem_append_left _ hv_mem), hlift (List.mem_append_right _ h)] }

private lemma simProf_while_iter_spec (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (done : SimBBState n m → Prop) (run : SimBBState n m → SimBBState n m)
    (hstep_eq : ∀ s, (∀ u ∈ s.queue, IsSimTreeNode P p u) → s.queue ≠ [] → ¬ done s →
      run s = run (simProfStep strategy P p ε s))
    (hstop_eq : ∀ s, (s.queue = [] ∨ done s) → run s = s)
    (s0 : SimBBState n m) (hinv : SimBBInv P p ε s0) :
    ∃ K : ℕ, run s0 = (simProfStep strategy P p ε)^[K] s0 ∧
      (∀ t < K, SimBBInv P p ε ((simProfStep strategy P p ε)^[t] s0) ∧
        ((simProfStep strategy P p ε)^[t] s0).queue ≠ [] ∧
        ¬ done ((simProfStep strategy P p ε)^[t] s0)) ∧
      SimBBInv P p ε ((simProfStep strategy P p ε)^[K] s0) ∧
      (((simProfStep strategy P p ε)^[K] s0).queue = [] ∨
        done ((simProfStep strategy P p ε)^[K] s0)) := by
  suffices hmain : ∀ w s, simQueueWeight m n s.queue = w → SimBBInv P p ε s →
      ∃ K : ℕ, run s = (simProfStep strategy P p ε)^[K] s ∧
        (∀ t < K, SimBBInv P p ε ((simProfStep strategy P p ε)^[t] s) ∧
          ((simProfStep strategy P p ε)^[t] s).queue ≠ [] ∧
          ¬ done ((simProfStep strategy P p ε)^[t] s)) ∧
        SimBBInv P p ε ((simProfStep strategy P p ε)^[K] s) ∧
        (((simProfStep strategy P p ε)^[K] s).queue = [] ∨
          done ((simProfStep strategy P p ε)^[K] s)) from
    hmain (simQueueWeight m n s0.queue) s0 rfl hinv
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro s hw hinv_s; by_cases hstop : s.queue = [] ∨ done s
    · exact ⟨0, by rw [hstop_eq s hstop]; rfl, fun _ ht => by omega, hinv_s, hstop⟩
    · obtain ⟨hne, hgap⟩ := not_or.mp hstop
      have hlt := hw ▸ simQueueWeight_step_lt strategy P p ε s hne hinv_s.queue_tree
      obtain ⟨K', hrun, hstep, hinv_f, hstop_f⟩ := ih _ hlt (simProfStep strategy P p ε s) rfl
        (simProfStep_preserves_inv strategy hP p hε hinv_s hne)
      refine ⟨K' + 1, by
        rw [hstep_eq s hinv_s.queue_tree hne hgap, hrun, Function.iterate_succ_apply],
        fun t ht => ?_, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩
      cases t with
      | zero => exact ⟨hinv_s, hne, hgap⟩
      | succ t' => rw [Function.iterate_succ_apply]; exact hstep t' (Nat.succ_lt_succ_iff.mp ht)

/-- `runSimProfLoop` equals a finite iterate `(simProfStep ...)^[K] s` with invariant preservation
at every step and termination condition at step `K`. -/
theorem runSimProfLoop_iter_spec (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (s : SimBBState n m) (hinv : SimBBInv P p ε s) :
    ∃ K : ℕ, runSimProfLoop strategy P p ε s = (simProfStep strategy P p ε)^[K] s ∧
      (∀ t < K, SimBBInv P p ε ((simProfStep strategy P p ε)^[t] s) ∧
        ((simProfStep strategy P p ε)^[t] s).queue ≠ [] ∧
        ¬ ((simProfStep strategy P p ε)^[t] s).lub ≤
          (1 + ε) * ((simProfStep strategy P p ε)^[t] s).llb) ∧
      SimBBInv P p ε ((simProfStep strategy P p ε)^[K] s) ∧
      (((simProfStep strategy P p ε)^[K] s).queue = [] ∨
        ((simProfStep strategy P p ε)^[K] s).lub ≤
          (1 + ε) * ((simProfStep strategy P p ε)^[K] s).llb) :=
  simProf_while_iter_spec strategy hP p hε (fun st => st.lub ≤ (1 + ε) * st.llb)
    (runSimProfLoop strategy P p ε)
    (fun st ht hne hg => by
      rw [runSimProfLoop]; split_ifs with hr <;> [rfl; exact absurd ⟨ht, not_or.mpr ⟨hne, hg⟩⟩ hr])
    (fun st hs => by rw [runSimProfLoop]; split_ifs with hr <;> [exact absurd hs hr.2; rfl]) s hinv

/-- `runSimProfUnstopped` equals a finite iterate `(simProfStep ...)^[K] s` with empty final
queue and invariant preservation at every step. -/
theorem runSimProfUnstopped_iter_spec (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (s : SimBBState n m) (hinv : SimBBInv P p ε s) :
    ∃ K : ℕ, runSimProfUnstopped strategy P p ε s = (simProfStep strategy P p ε)^[K] s ∧
      (∀ t < K, SimBBInv P p ε ((simProfStep strategy P p ε)^[t] s) ∧
        ((simProfStep strategy P p ε)^[t] s).queue ≠ []) ∧
      SimBBInv P p ε ((simProfStep strategy P p ε)^[K] s) ∧
      ((simProfStep strategy P p ε)^[K] s).queue = [] := by
  obtain ⟨K, hrun, hstep, hinv_K, hstop_K⟩ := simProf_while_iter_spec strategy hP p hε
    (fun _ => False) (runSimProfUnstopped strategy P p ε)
    (fun st ht hne _ => by
      rw [runSimProfUnstopped]; split_ifs with hr <;> [rfl; exact absurd ⟨ht, hne⟩ hr])
    (fun st hs => by
      rw [runSimProfUnstopped]
      split_ifs with hr <;> [exact absurd (hs.elim id False.elim) hr.2; rfl]) s hinv
  exact ⟨K, hrun, fun t ht => ⟨(hstep t ht).1, (hstep t ht).2.1⟩, hinv_K,
    hstop_K.elim id False.elim⟩

/-- Global upper bound `lub` is antitone along iterates of `simProfStep`. -/
theorem iter_simProfStep_lub_antitone (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    ((simProfStep strategy P p ε)^[t₂] s).lub ≤ ((simProfStep strategy P p ε)^[t₁] s).lub := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← add_assoc, Function.iterate_succ_apply']; refine le_trans ?_ ih
    set st := (simProfStep strategy P p ε)^[t₁ + k] s; rw [simProfStep_def]
    cases popSimNode strategy st.queue with
    | none => exact le_rfl
    | some pair => exact updateBestSimUB_le_init st.lub st.bestSched (expandSimChildren P p pair.1)

/-- Accepted node lists `seen d` grow monotonically along iterates of `simProfStep`. -/
theorem iter_simProfStep_seen_mono (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) (s : SimBBState n m)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (d : ℕ) {w : SimNode n m}
    (hw : w ∈ ((simProfStep strategy P p ε)^[t₁] s).seen d) :
    w ∈ ((simProfStep strategy P p ε)^[t₂] s).seen d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [← add_assoc, Function.iterate_succ_apply']
    set st := (simProfStep strategy P p ε)^[t₁ + k] s; rw [simProfStep_def]
    cases popSimNode strategy st.queue with
    | none => exact ih
    | some pair =>
      dsimp only; split_ifs with hd
      · subst hd; exact (filterSimChildren_spec ε _ (expandSimChildren P p pair.1) _).2.2.1 w ih
      · exact ih

/-- Any node in `expanded` after `K` steps from `initSimBBState` was popped at some `t < K`. -/
theorem exists_step_popped_of_mem_expanded (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) {K : ℕ} {w : SimNode n m}
    (hw : w ∈ ((simProfStep strategy P p ε)^[K] (initSimBBState P p)).expanded) :
    ∃ t < K, ∃ rest,
      popSimNode strategy ((simProfStep strategy P p ε)^[t] (initSimBBState P p)).queue =
        some (w, rest) := by
  induction K with
  | zero => simp at hw
  | succ K ih =>
    rw [Function.iterate_succ_apply'] at hw
    set st := (simProfStep strategy P p ε)^[K] (initSimBBState P p)
    cases hpop : popSimNode strategy st.queue with
    | none =>
      rw [show simProfStep strategy P p ε st = st by rw [simProfStep_def, hpop]] at hw
      obtain ⟨t, ht, rest, hp⟩ := ih hw; exact ⟨t, Nat.lt_succ_of_lt ht, rest, hp⟩
    | some pair =>
      rw [show (simProfStep strategy P p ε st).expanded = pair.1 :: st.expanded by
        rw [simProfStep_def, hpop]] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨K, Nat.lt_succ_self K, pair.2, hpop⟩
      · obtain ⟨t, ht, rest, hp⟩ := ih hw'; exact ⟨t, Nat.lt_succ_of_lt ht, rest, hp⟩

/-- One-step unfolding of `runSimProfUnstopped` on a nonempty valid queue. -/
theorem runSimProfUnstopped_step (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) {s : SimBBState n m}
    (htree : ∀ u ∈ s.queue, IsSimTreeNode P p u) (hne : s.queue ≠ []) :
    runSimProfUnstopped strategy P p ε s =
      runSimProfUnstopped strategy P p ε (simProfStep strategy P p ε s) := by
  rw [runSimProfUnstopped]; split_ifs with hrun
  · rfl
  · exact absurd ⟨htree, hne⟩ hrun

/-- Stopping equation for `runSimProfUnstopped` on an empty queue. -/
theorem runSimProfUnstopped_stop (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℝ) (p : Fin n → ℕ) (ε : ℝ) {s : SimBBState n m} (hq : s.queue = []) :
    runSimProfUnstopped strategy P p ε s = s := by
  rw [runSimProfUnstopped]; split_ifs with hrun
  · exact absurd hq hrun.2
  · rfl

/-- Any node already in `s.seen d` remains in `(runSimProfUnstopped ... s).seen d`. -/
theorem mem_runSimProfUnstopped_seen_of_mem (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    {P : Fin n → Fin m → ℝ} (hP : ∀ j i, 0 ≤ P j i) (p : Fin n → ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {s : SimBBState n m} (hinv : SimBBInv P p ε s) {d : ℕ} {w : SimNode n m} (hw : w ∈ s.seen d) :
    w ∈ (runSimProfUnstopped strategy P p ε s).seen d := by
  obtain ⟨K, hrun, _, _, _⟩ := runSimProfUnstopped_iter_spec strategy hP p hε s hinv
  rw [hrun]
  exact iter_simProfStep_seen_mono strategy P p ε s (Nat.zero_le K) d hw

end Papers.arxiv_2504_15885
