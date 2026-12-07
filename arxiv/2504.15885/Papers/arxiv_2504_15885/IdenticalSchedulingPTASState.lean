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

public import Papers.arxiv_2504_15885.IdenticalSchedulingProfile
public import Papers.arxiv_2504_15885.UniformSchedulingProfile
public import Papers.arxiv_2504_15885.UnrelatedSchedulingState

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identical-Machine Equivalence Branch-and-Bound State Machine (`A^{eq-prof}_ε`)

Formalization in Lean with standard axioms of the rescaled identical-machine instance, big-job
branching selection, `ε`-equivalent profile subproblem nodes `EqNode`, the small-job rounding
makespan bound `mkEqNode_ub_le_lb_add_eps`, and the state machine and invariants for
$A^{\mathrm{eq\text{-}prof}}_\varepsilon$ (`arXiv:2504.15885v3`, Section 5).
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Rescaled Identical Instance and Big-Job Selection -/

/-- Natural-number identical-machine processing time matrix `uniformNatProc p (fun _ => 1)`. -/
def identNatProc {n m : ℕ} (p : Fin n → ℕ) : Fin n → Fin m → ℕ := uniformNatProc p (fun _ => 1)
/-- Definitional unfolding of `identNatProc`. -/
theorem identNatProc_def {n m : ℕ} (p : Fin n → ℕ) :
    identNatProc (m := m) p = uniformNatProc p (fun _ => 1) := by rfl
/-- Coordinate evaluation of `identNatProc`. -/
@[simp, grind =] theorem identNatProc_apply {n m : ℕ} (p : Fin n → ℕ) (j : Fin n) (i : Fin m) :
    identNatProc p j i = p j := by rw [identNatProc_def, uniformNatProc_apply, Nat.div_one]

/-- Identical-machine real processing time matrix `fun j _ => p' j`. -/
def scaledIdentMatrix {n m : ℕ} (p' : Fin n → ℝ) : Fin n → Fin m → ℝ := fun j _ => p' j
/-- Definitional unfolding of `scaledIdentMatrix`. -/
theorem scaledIdentMatrix_def {n m : ℕ} (p' : Fin n → ℝ) :
    scaledIdentMatrix (m := m) p' = fun j _ => p' j := by rfl
/-- Coordinate evaluation of `scaledIdentMatrix`. -/
@[simp, grind =] theorem scaledIdentMatrix_apply {n m : ℕ} (p' : Fin n → ℝ)
    (j : Fin n) (i : Fin m) : scaledIdentMatrix p' j i = p' j := by rfl
/-- Compatibility between `scaledIdentMatrix` and `uniformMatrix` with unit speeds. -/
theorem scaledIdentMatrix_eq_uniformMatrix {n m : ℕ} (p' : Fin n → ℝ) :
    scaledIdentMatrix (m := m) p' = uniformMatrix p' (fun _ => 1) := by
  ext j i; rw [scaledIdentMatrix_apply, uniformMatrix_apply, div_one]

/-- Rescaled job requirements normalized by the continuous root LP threshold `T` when `0 < T`. -/
noncomputable def scaledIdentReq {n m : ℕ} (p : Fin n → ℕ) : Fin n → ℝ :=
  @ite (Fin n → ℝ) (0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    (Classical.propDecidable _)
    (fun j => (p j : ℝ) / partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    (fun j => (p j : ℝ))
/-- Definitional unfolding of `scaledIdentReq`. -/
theorem scaledIdentReq_def {n m : ℕ} (p : Fin n → ℕ) : scaledIdentReq (m := m) p =
    @ite (Fin n → ℝ) (0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
      (Classical.propDecidable _)
      (fun j => (p j : ℝ) / partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
      (fun j => (p j : ℝ)) := by rfl

/-- Rescaled job requirements are always nonnegative. -/
theorem scaledIdentReq_nonneg {n m : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    0 ≤ scaledIdentReq (m := m) p j := by
  rw [scaledIdentReq_def]; split_ifs with hT
  exacts [div_nonneg (Nat.cast_nonneg _) hT.le, Nat.cast_nonneg _]

private lemma scaledIdentMatrix_div_eq {n m : ℕ} (p : Fin n → ℕ)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0) :
    scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p) = fun j i =>
      scaledIdentMatrix (m := m) (fun j => (p j : ℝ)) j i /
        partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0 := by
  ext j i; rw [scaledIdentMatrix_apply, scaledIdentReq_def]; split_ifs; rfl

/-- Normalization bounds: when `0 < partialRealLB P₀ 0`, `subproblemRealLB P' 0 = 1` and
`1 ≤ optMakespan P' 0 ≤ 2`. -/
theorem scaledIdentReq_rescaled_bounds {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0) :
    let P' := scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)
    subproblemRealLB P' 0 = 1 ∧ 1 ≤ optMakespan P' 0 ∧ optMakespan P' 0 ≤ 2 := by
  obtain ⟨_, _, hres⟩ := partialRealLB_rescaled_bounds
    (P := scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) fun j _ => Nat.cast_nonneg _
  dsimp only; rw [scaledIdentMatrix_div_eq p hpos, subproblemRealLB_def, ← partialRealLB_def]
  exact hres hpos

/-- When `0 < partialRealLB P₀ 0`, every rescaled job size satisfies `scaledIdentReq p j ≤ 1`. -/
theorem scaledIdentReq_le_one {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    (j : Fin n) : scaledIdentReq (m := m) p j ≤ 1 := by
  let P₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  obtain ⟨x, hx⟩ := exists_mem_partialLPMS_partialRealLB P₀ 0
  have ⟨i, _⟩ : ∃ i : Fin m, 0 < x j i := by
    by_contra! hall
    linarith [Finset.sum_nonpos (s := (Finset.univ : Finset (Fin m))) fun i _ => hall i,
      hx.2.2.1 j]
  have hle : (p j : ℝ) ≤ partialRealLB P₀ 0 := by
    by_contra! hgt; linarith [hx.2.1 j i (by simpa [P₀] using hgt)]
  rw [scaledIdentReq_def]; split_ifs; exact (div_le_one hpos).mpr hle

/-- When `¬ 0 < partialRealLB P₀ 0`, `optMakespan P₀ 0 = 0` and `scaledIdentReq p j = 0`. -/
theorem scaledIdentReq_eq_zero_of_lb_zero {n m : ℕ} [NeZero m] (p : Fin n → ℕ)
    (hzero : ¬ 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0) :
    optMakespan (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0 = 0 ∧
      ∀ j, scaledIdentReq (m := m) p j = 0 := by
  let P₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  have hP₀_nn : ∀ j i, 0 ≤ P₀ j i := fun j _ => Nat.cast_nonneg _
  have hlb0 : partialRealLB P₀ 0 = 0 := le_antisymm (not_lt.mp hzero) <| by
    rw [partialRealLB_def, ← subproblemRealLB_def]
    exact subproblemRealLB_nonneg (P := P₀) hP₀_nn fun _ => le_rfl
  have ho0 : optMakespan P₀ 0 = 0 := by
    obtain ⟨_, hres, _⟩ := partialRealLB_rescaled_bounds hP₀_nn
    exact le_antisymm (by linarith) (optMakespan_nonneg hP₀_nn fun _ => le_rfl)
  refine ⟨ho0, fun j => ?_⟩; rw [scaledIdentReq_def]; split_ifs
  obtain ⟨σ_opt, hopt⟩ := exists_optSchedule P₀ 0
  have h1' : (p j : ℝ) ≤ machineLoad P₀ 0 σ_opt (σ_opt j) := by
    rw [machineLoad_def, Pi.zero_apply, zero_add]
    simpa [P₀] using Finset.single_le_sum
      (f := fun j' : Fin n => if σ_opt j' = σ_opt j then P₀ j' (σ_opt j) else 0)
      (fun j' _ => by split_ifs <;> [exact hP₀_nn j' (σ_opt j); exact le_rfl])
      (Finset.mem_univ j)
  linarith [h1'.trans (machineLoad_le_makespan P₀ 0 σ_opt (σ_opt j)), hopt.trans ho0,
    (Nat.cast_nonneg (p j) : (0 : ℝ) ≤ p j)]

/-- Rescaling identity for makespans when `0 < partialRealLB P₀ 0`. -/
theorem makespan_scaledIdentMatrix_div {n m : ℕ} (p : Fin n → ℕ)
    (hpos : 0 < partialRealLB (scaledIdentMatrix (m := m) (fun j => (p j : ℝ))) 0)
    (σ : Schedule n m) :
    let P₀ := scaledIdentMatrix (m := m) (fun j => (p j : ℝ))
    let T := partialRealLB P₀ 0
    makespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 σ =
      makespan P₀ 0 σ / T ∧
    optMakespan (scaledIdentMatrix (m := m) (scaledIdentReq (m := m) p)) 0 =
      optMakespan P₀ 0 / T := by
  let P₀ : Fin n → Fin m → ℝ := scaledIdentMatrix (fun j => (p j : ℝ))
  have hz : (fun i : Fin m => (0 : Fin m → ℝ) i / partialRealLB P₀ 0) = 0 := by ext; simp
  have h1 := makespan_div_pos P₀ 0 hpos σ; have h2 := optMakespan_div_pos P₀ 0 hpos
  rw [hz] at h1 h2; dsimp only; rw [scaledIdentMatrix_div_eq p hpos]; exact ⟨h1, h2⟩

/-- Finset of big jobs (`ε ≤ p' j`). -/
noncomputable def bigJobsFinset (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j => IsBigJob ε (p' j)) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `bigJobsFinset`. -/
theorem bigJobsFinset_def (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ) : bigJobsFinset ε p' =
    @Finset.filter (Fin n) (fun j => IsBigJob ε (p' j)) (Classical.decPred _) Finset.univ := by
  rfl
/-- Membership characterization for `bigJobsFinset`. -/
@[simp] theorem mem_bigJobsFinset {ε : ℝ} {n : ℕ} {p' : Fin n → ℝ} {j : Fin n} :
    j ∈ bigJobsFinset ε p' ↔ IsBigJob ε (p' j) := by rw [bigJobsFinset_def]; simp

/-- Deterministic selection of the longest unfixed big job, or `none` if all are small. -/
noncomputable def longestUnfixedBigJob? (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ)
    (fixed : Finset (Fin n)) : Option (Fin n) :=
  let S := (bigJobsFinset ε p').filter (fun j => j ∉ fixed)
  if hne : S.Nonempty then some (Finset.exists_max_image S p' hne).choose else none

/-- `longestUnfixedBigJob?` returns `none` iff every unfixed job is small (`< ε`). -/
theorem longestUnfixedBigJob?_eq_none_iff (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ)
    (fixed : Finset (Fin n)) :
    longestUnfixedBigJob? ε p' fixed = none ↔ ∀ j ∉ fixed, IsSmallJob ε (p' j) := by
  dsimp only [longestUnfixedBigJob?]; split_ifs with hne
  · refine ⟨fun h => by contradiction, fun hs => ?_⟩
    obtain ⟨j, hj⟩ := hne; rw [Finset.mem_filter, mem_bigJobsFinset] at hj
    exact absurd hj.1 ((not_isBigJob_iff_isSmallJob ε (p' j)).mpr (hs j hj.2))
  · exact ⟨fun _ j hj => (not_isBigJob_iff_isSmallJob ε _).mp fun hb =>
      hne ⟨j, Finset.mem_filter.mpr ⟨mem_bigJobsFinset.mpr hb, hj⟩⟩, fun _ => rfl⟩

/-- When `longestUnfixedBigJob?` returns `some jStar`, `jStar` is unfixed, big, and maximizes
`p'` among all unfixed big jobs. -/
theorem longestUnfixedBigJob?_eq_some (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ)
    (fixed : Finset (Fin n)) {jStar : Fin n}
    (h : longestUnfixedBigJob? ε p' fixed = some jStar) : jStar ∉ fixed ∧ IsBigJob ε (p' jStar) ∧
      ∀ j ∉ fixed, IsBigJob ε (p' j) → p' j ≤ p' jStar := by
  dsimp only [longestUnfixedBigJob?] at h; split_ifs at h with hne
  rcases Option.some.inj h with rfl
  obtain ⟨hm, hmax⟩ := (Finset.exists_max_image _ p' hne).choose_spec
  rw [Finset.mem_filter, mem_bigJobsFinset] at hm
  exact ⟨hm.2, hm.1, fun j hnf hb =>
    hmax j (Finset.mem_filter.mpr ⟨mem_bigJobsFinset.mpr hb, hnf⟩)⟩

/-! ### Subproblem Nodes `EqNode` and Small-Job Rounding Property -/

/-- A node of the identical-machine `ε`-equivalence branch-and-bound tree. -/
structure EqNode (n m : ℕ) where
  /-- Chronologically prepended list of fixed `(job, machine)` pairs from the root. -/
  fixedList : List (Fin n × Fin m)
  /-- Set of fixed jobs along the path from the root. -/
  fixedJobs : Finset (Fin n)
  /-- Rounded machine load profile `geomRoundLoad ε p' fixedList`. -/
  roundedProfile : Fin m → ℝ
  /-- Exact machine overhead `exactLoad p' fixedList`. -/
  exactOverhead : Fin m → ℝ
  /-- Continuous subproblem LP lower bound `LB(v)`. -/
  lb : ℝ
  /-- Makespan upper bound `UB(v)` of the rounded extreme-point schedule `sched`. -/
  ub : ℝ
  /-- Complete schedule constructed from fixed jobs and an extreme-point rounding. -/
  sched : Schedule n m
  /-- Selected longest unfixed big job, or `none` if all unfixed jobs are small. -/
  branchJob? : Option (Fin n)

private def eqLookup? {n m : ℕ} : List (Fin n × Fin m) → Fin n → Option (Fin m)
  | [], _ => none
  | (j', i') :: rest, j => if j' = j then some i' else eqLookup? rest j

private lemma mem_of_eqLookup?_some {n m : ℕ} {l : List (Fin n × Fin m)} {j : Fin n} {i : Fin m} :
    eqLookup? l j = some i → (j, i) ∈ l := by
  induction l with | nil => simp [eqLookup?] | cons p rest ih =>
    simp only [eqLookup?]; split_ifs with hp
    exacts [fun h => by rcases Option.some.inj h with rfl; subst hp; exact List.mem_cons_self,
      fun h => .tail _ (ih h)]

private lemma eqLookup?_some_of_mem {n m : ℕ} {l : List (Fin n × Fin m)}
    (hnodup : (l.map Prod.fst).Nodup) {j : Fin n} {i : Fin m} (hmem : (j, i) ∈ l) :
    eqLookup? l j = some i := by
  induction l with | nil => simp at hmem | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hr; · simp [eqLookup?]
    · simp [eqLookup?, show p.1 ≠ j from fun h =>
        hnodup.1 (h ▸ List.mem_map.mpr ⟨(j, i), hr, rfl⟩), ih hnodup.2 hr]

private lemma eqLookup?_none_iff {n m : ℕ} (l : List (Fin n × Fin m)) (j : Fin n) :
    eqLookup? l j = none ↔ j ∉ fixedJobSet l := by
  induction l with | nil => simp [eqLookup?, fixedJobSet_def] | cons p rest ih =>
    simp only [eqLookup?, fixedJobSet_cons, Finset.mem_insert, not_or]; split_ifs with h
    exacts [by simp [h], by rw [ih]; exact ⟨fun hm => ⟨Ne.symm h, hm⟩, fun hm => hm.2⟩]

private lemma partialLPMS_eqNode_nonempty {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : (partialLPMS (subProcMatrix (scaledIdentMatrix p')
      (fixedJobSet l)) (exactLoad p' l) (subproblemRealLB (subProcMatrix (scaledIdentMatrix p')
        (fixedJobSet l)) (exactLoad p' l))).Nonempty := by
  rw [subproblemRealLB_def, ← partialRealLB_def]; exact exists_mem_partialLPMS_partialRealLB _ _

private noncomputable def eqNodeVertex {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : Fin n → Fin m → ℝ :=
  (exists_extremePoint_of_nonempty (partialLPMS_eqNode_nonempty p' l)).choose

private lemma eqNodeVertex_mem_extremePoints {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : eqNodeVertex p' l ∈ Set.extremePoints ℝ
      (partialLPMS (subProcMatrix (scaledIdentMatrix p') (fixedJobSet l)) (exactLoad p' l)
        (subproblemRealLB (subProcMatrix (scaledIdentMatrix p') (fixedJobSet l))
          (exactLoad p' l))) :=
  (exists_extremePoint_of_nonempty (partialLPMS_eqNode_nonempty p' l)).choose_spec

private noncomputable def eqNodeInj {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : Fin n → Fin m :=
  (exists_fracJob_injection (eqNodeVertex_mem_extremePoints p' l)).choose

private lemma eqNodeInj_spec {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (l : List (Fin n × Fin m)) :
    Set.InjOn (eqNodeInj p' l) (fracJobs (eqNodeVertex p' l)) ∧
      ∀ j ∈ fracJobs (eqNodeVertex p' l), 0 < eqNodeVertex p' l j (eqNodeInj p' l j) ∧
        eqNodeVertex p' l j (eqNodeInj p' l j) < 1 :=
  (exists_fracJob_injection (eqNodeVertex_mem_extremePoints p' l)).choose_spec

private noncomputable def eqNodeSchedule {n m : ℕ} [NeZero m]
    (x : Fin n → Fin m → ℝ) (φ : Fin n → Fin m) (l : List (Fin n × Fin m)) : Schedule n m :=
  fun j => match eqLookup? l j with
    | some i => i
    | none => @ite (Fin m) (j ∈ fracJobs x) (Classical.propDecidable _) (φ j)
        (@dite (Fin m) (∃ i, x j i = 1) (Classical.propDecidable _)
          (fun hi => hi.choose) (fun _ => ⟨0, NeZero.pos m⟩))

/-- Canonical constructor of an `EqNode` from `(ε, p', fixedList)`. -/
noncomputable def mkEqNode (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (fixedList : List (Fin n × Fin m)) : EqNode n m :=
  let fixed := fixedJobSet fixedList; let ov := exactLoad p' fixedList
  let sc := eqNodeSchedule (eqNodeVertex p' fixedList) (eqNodeInj p' fixedList) fixedList
  { fixedList := fixedList, fixedJobs := fixed, roundedProfile := geomRoundLoad ε p' fixedList,
    exactOverhead := ov, lb := subproblemRealLB (subProcMatrix (scaledIdentMatrix p') fixed) ov,
    ub := makespan (scaledIdentMatrix p') 0 sc, sched := sc,
    branchJob? := longestUnfixedBigJob? ε p' fixed }

/-- Projection `fixedList` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_fixedList (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : (mkEqNode ε p' l).fixedList = l := by rfl
/-- Projection `fixedJobs` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_fixedJobs (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : (mkEqNode ε p' l).fixedJobs = fixedJobSet l := by rfl
/-- Projection `roundedProfile` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_roundedProfile (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : (mkEqNode ε p' l).roundedProfile = geomRoundLoad ε p' l := by rfl
/-- Projection `exactOverhead` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_exactOverhead (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : (mkEqNode ε p' l).exactOverhead = exactLoad p' l := by rfl
/-- Projection `lb` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_lb (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) : (mkEqNode ε p' l).lb =
      subproblemRealLB (subProcMatrix (scaledIdentMatrix p') (fixedJobSet l))
        (exactLoad p' l) := by rfl
/-- Projection `ub` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_ub (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) :
    (mkEqNode ε p' l).ub = makespan (scaledIdentMatrix p') 0 (mkEqNode ε p' l).sched := by rfl
/-- Projection `branchJob?` of `mkEqNode ε p' l`. -/
@[simp] theorem mkEqNode_branchJob? (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) :
    (mkEqNode ε p' l).branchJob? = longestUnfixedBigJob? ε p' (fixedJobSet l) := by rfl

/-- Two nodes built with `mkEqNode ε p'` are equal iff their `fixedList`s are equal. -/
theorem mkEqNode_inj (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    {l₁ l₂ : List (Fin n × Fin m)} (h : mkEqNode ε p' l₁ = mkEqNode ε p' l₂) : l₁ = l₂ :=
  congrArg EqNode.fixedList h

/-- Every node schedule `(mkEqNode ε p' l).sched` is consistent with `l` when `l` is nodup. -/
theorem mkEqNode_consistent (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) :
    ConsistentWith (mkEqNode ε p' l).sched l := fun pair hp => by
  change eqNodeSchedule (eqNodeVertex p' l) (eqNodeInj p' l) l pair.1 = pair.2
  simp [eqNodeSchedule, eqLookup?_some_of_mem hnodup hp]

private lemma exactLoad_eq_sum_lookup {n m : ℕ} (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (i : Fin m) :
    exactLoad p' l i = ∑ j ∈ fixedJobSet l, if eqLookup? l j = some i then p' j else 0 := by
  induction l with | nil => simp | cons pair rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hnot : pair.1 ∉ fixedJobSet rest := by simpa [fixedJobSet_def] using hnodup.1
    rw [exactLoad_cons, fixedJobSet_cons, Finset.sum_insert hnot]
    have htail : (∑ j ∈ fixedJobSet rest,
          if eqLookup? (pair :: rest) j = some i then p' j else 0) = exactLoad p' rest i := by
      rw [ih hnodup.2]; refine Finset.sum_congr rfl fun j hj => ?_
      simp [eqLookup?, show pair.1 ≠ j from fun h => hnot (h ▸ hj)]
    rw [htail]; simp [eqLookup?]

private lemma exactLoad_eq_sum_consistent {n m : ℕ} (p' : Fin n → ℝ) (l : List (Fin n × Fin m))
    (hnodup : (l.map Prod.fst).Nodup) {σ : Schedule n m} (hcons : ConsistentWith σ l)
    (i : Fin m) : exactLoad p' l i = ∑ j ∈ fixedJobSet l, if σ j = i then p' j else 0 := by
  rw [exactLoad_eq_sum_lookup p' l hnodup i]; refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp fun h => ((eqLookup?_none_iff l j).mp h) hj
  rw [hi', hcons (j, i') (mem_of_eqLookup?_some hi')]; simp

private lemma sum_univ_split_fixed {n m : ℕ} (l : List (Fin n × Fin m)) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) = (∑ j ∈ fixedJobSet l, f j) +
      (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet l), f j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixedJobSet l)]
  congr 1; exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl

private lemma sum_subProcMatrix_mul {n m : ℕ} (P : Fin n → Fin m → ℝ)
    (fixed : Finset (Fin n)) (y : Fin n → Fin m → ℝ) (i : Fin m) :
    (∑ j : Fin n, subProcMatrix P fixed j i * y j i) =
      ∑ j ∈ Finset.univ.filter (· ∉ fixed), P j i * y j i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ fixed),
    Finset.sum_eq_zero fun j hj => by simp [subProcMatrix_apply, (Finset.mem_filter.mp hj).2],
    zero_add]
  exact Finset.sum_congr (by ext j; simp) fun j hj => by
    rw [subProcMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hj).2]

/-- Exact overhead of a consistent partial assignment never exceeds machine load. -/
theorem exactLoad_le_machineLoad {n m : ℕ} (p' : Fin n → ℝ) (l : List (Fin n × Fin m))
    (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j) {σ : Schedule n m}
    (hcons : ConsistentWith σ l) (i : Fin m) :
    exactLoad p' l i ≤ machineLoad (scaledIdentMatrix p') 0 σ i := by
  rw [exactLoad_eq_sum_consistent p' l hnodup hcons i, machineLoad_def, Pi.zero_apply, zero_add]
  exact Finset.sum_le_univ_sum_of_nonneg fun j => by split_ifs <;> [exact hp' j; exact le_rfl]

/-- Any schedule consistent with `l` bounds `subproblemRealLB` from above. -/
theorem subproblemRealLB_le_of_consistent {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup)
    (hp' : ∀ j, 0 ≤ p' j) {σ : Schedule n m} (hcons : ConsistentWith σ l) :
    subproblemRealLB (subProcMatrix (scaledIdentMatrix (m := m) p') (fixedJobSet l))
      (exactLoad p' l) ≤ makespan (scaledIdentMatrix (m := m) p') 0 σ := by
  have hP_nn : ∀ j (i : Fin m),
      0 ≤ subProcMatrix (scaledIdentMatrix (m := m) p') (fixedJobSet l) j i :=
    fun j _ => by rw [subProcMatrix_apply]; split_ifs <;> [exact le_rfl; exact hp' j]
  refine subproblemRealLB_le_of_nonempty hP_nn (fun i => exactLoad_nonneg p' l
    (fun q _ => hp' q.1) i) ⟨scheduleToLP σ, mem_partialLPMS.mpr
      ⟨scheduleToLP_nonneg σ, fun j i hgt => ?_, sum_scheduleToLP σ, fun i => ?_⟩⟩
  · rw [scheduleToLP_apply]; split_ifs with heq
    · subst heq; exfalso; rw [subProcMatrix_apply] at hgt; split_ifs at hgt
      · linarith [makespan_nonneg (P := scaledIdentMatrix p') (t := 0) (fun j' _ => hp' j')
          (fun _ => le_rfl) σ]
      · have h1 : p' j ≤ machineLoad (scaledIdentMatrix (m := m) p') 0 σ (σ j) := by
          rw [machineLoad_def, Pi.zero_apply, zero_add]
          simpa using Finset.single_le_sum (f := fun j' : Fin n =>
              if σ j' = σ j then scaledIdentMatrix (m := m) p' j' (σ j) else 0)
            (fun j' _ => by split_ifs <;> [exact hp' j'; exact le_rfl]) (Finset.mem_univ j)
        linarith [h1.trans (machineLoad_le_makespan _ 0 σ (σ j)),
          scaledIdentMatrix_apply p' j (σ j)]
    · rfl
  · have hp2 : (∑ j : Fin n, subProcMatrix (scaledIdentMatrix (m := m) p') (fixedJobSet l) j i *
          scheduleToLP σ j i) =
        ∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet l), if σ j = i then p' j else 0 := by
      rw [sum_subProcMatrix_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [scheduleToLP_apply, scaledIdentMatrix_apply]; split_ifs <;> simp
    have hml := machineLoad_le_makespan (scaledIdentMatrix (m := m) p') 0 σ i
    rw [machineLoad_def, Pi.zero_apply, zero_add] at hml
    simp only [scaledIdentMatrix_apply] at hml
    change exactLoad p' l i + _ ≤ _; rw [exactLoad_eq_sum_consistent p' l hnodup hcons i, hp2,
      ← sum_univ_split_fixed l]; exact hml

/-- Lower bound `v.lb ≤ v.ub` for any nodup node `v = mkEqNode ε p' l` with `p' ≥ 0`. -/
theorem mkEqNode_lb_le_ub (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j) :
    (mkEqNode ε p' l).lb ≤ (mkEqNode ε p' l).ub := by
  rw [mkEqNode_lb, mkEqNode_ub]
  exact subproblemRealLB_le_of_consistent p' l hnodup hp' (mkEqNode_consistent ε p' l hnodup)

private lemma not_mem_fracJobs_of_fixed_real {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (partialLPMS P t T))
    {j : Fin n} (hzero : ∀ i : Fin m, P j i = 0) : j ∉ fracJobs x := by
  intro hj_frac; obtain ⟨i₁, hi₁, i₂, hi₂, _⟩ := Finset.one_lt_card.mp
    (lt_of_lt_of_le Nat.one_lt_two (two_le_card_fracNeighbors (extremePoints_subset hx) hj_frac))
  let δ : Fin n → Fin m → ℝ := fun j' i' =>
    if j' = j then (if i' = i₁ then 1 else if i' = i₂ then -1 else 0) else 0
  have hsupp : ∀ j' i', ¬ (0 < x j' i' ∧ x j' i' < 1) → δ j' i' = 0 := fun j' i' hnot => by
    dsimp only [δ]; split_ifs with hj hi1 hi2
    exacts [absurd (mem_fracNeighbors.mp (hj ▸ hi1 ▸ hi₁)) hnot,
      absurd (mem_fracNeighbors.mp (hj ▸ hi2 ▸ hi₂)) hnot, rfl, rfl]
  have hrow : ∀ j', ∑ i' : Fin m, δ j' i' = 0 := fun j' => by
    by_cases hj : j' = j
    · subst hj; rw [show (∑ i' : Fin m, δ j' i') = (∑ i' : Fin m, if i' = i₁ then (1 : ℝ) else 0)
        + ∑ i' : Fin m, if i' = i₂ then (-1 : ℝ) else 0 from by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i' _ => by
          dsimp only [δ]; split_ifs <;> simp_all]; simp
    · exact Finset.sum_eq_zero fun i' _ => by simp [δ, hj]
  have hcol : ∀ i', ∑ j' : Fin n, P j' i' * δ j' i' = 0 := fun i' =>
    Finset.sum_eq_zero fun j' _ => by
      by_cases hj : j' = j <;> [subst hj; simp [δ, hj]]; rw [hzero i', zero_mul]
  simpa [δ] using
    congr_fun (congr_fun (eq_zero_of_extremePoint_perturbation hx hsupp hrow hcol) j) i₁

private lemma eqNodeVertex_not_frac_of_mem {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) {j : Fin n} (hm : j ∈ fixedJobSet l) :
    j ∉ fracJobs (eqNodeVertex p' l) :=
  not_mem_fracJobs_of_fixed_real (eqNodeVertex_mem_extremePoints p' l) fun _ => by
    simp [subProcMatrix_apply, hm]

private lemma exists_unique_one_of_not_frac_real {n m : ℕ} {P : Fin n → Fin m → ℝ}
    {t : Fin m → ℝ} {T : ℝ} {x : Fin n → Fin m → ℝ} (hx : x ∈ partialLPMS P t T)
    {j : Fin n} (hj : j ∉ fracJobs x) : ∃! i : Fin m, x j i = 1 := by
  have h01 : ∀ i : Fin m, x j i = 0 ∨ x j i = 1 := fun i => by
    have hnot := mt (fun h => mem_fracJobs.mpr ⟨i, h⟩) hj; rw [not_and_or, not_lt, not_lt] at hnot
    exact hnot.elim (fun h => Or.inl (le_antisymm h (hx.1 j i)))
      (fun h => Or.inr (le_antisymm (le_one_of_mem_partialLPMS hx j i) h))
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, x j i = 1 := by
    by_contra! hall; linarith [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m)))
      fun i _ => (h01 i).resolve_right (hall i), hx.2.2.1 j]
  refine ⟨i₀, hi₀, fun i hi => ?_⟩; by_contra hne
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, i₀} : Finset _))
    (fun i' _ _ => hx.1 j i'); rw [Finset.sum_pair hne] at hs; linarith [hx.2.2.1 j]

private lemma machineLoad_eqNode_le (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j)
    (i : Fin m) :
    machineLoad (scaledIdentMatrix p') 0 (mkEqNode ε p' l).sched i ≤ (mkEqNode ε p' l).lb +
      ∑ j ∈ fracJobs (eqNodeVertex p' l), if eqNodeInj p' l j = i then p' j else 0 := by
  let x := eqNodeVertex p' l; let φ := eqNodeInj p' l; let sc := eqNodeSchedule x φ l
  have hx := extremePoints_subset (eqNodeVertex_mem_extremePoints p' l)
  change machineLoad (scaledIdentMatrix p') 0 sc i ≤ _
  rw [machineLoad_def, Pi.zero_apply, zero_add]
  have hpart_fixed : (∑ j ∈ fixedJobSet l, if sc j = i then p' j else 0) = exactLoad p' l i := by
    rw [exactLoad_eq_sum_lookup p' l hnodup i]; refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.mp fun h => ((eqLookup?_none_iff l j).mp h) hj
    simp [sc, eqNodeSchedule, hi']
  let U := Finset.univ.filter (· ∉ fixedJobSet l)
  have hsplit_all : (∑ j : Fin n, if sc j = i then scaledIdentMatrix p' j i else 0) =
      (∑ j ∈ fixedJobSet l, if sc j = i then p' j else 0) +
      ((∑ j ∈ U.filter (· ∉ fracJobs x), if sc j = i then p' j else 0) +
      (∑ j ∈ U.filter (· ∈ fracJobs x), if sc j = i then p' j else 0)) := by
    rw [sum_univ_split_fixed l, ← Finset.sum_filter_add_sum_filter_not U (· ∈ fracJobs x),
      add_comm (∑ j ∈ U.filter (· ∈ fracJobs x), _)]; simp
  have hint_le : (∑ j ∈ U.filter (· ∉ fracJobs x), if sc j = i then p' j else 0) ≤
      ∑ j : Fin n, subProcMatrix (scaledIdentMatrix p') (fixedJobSet l) j i * x j i := by
    refine (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun j => by
        rw [subProcMatrix_apply]
        split_ifs <;> [rw [zero_mul]; exact mul_nonneg (hp' j) (hx.1 j i)])
    have hju : j ∉ fixedJobSet l := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hjf : j ∉ fracJobs x := (Finset.mem_filter.mp hj).2
    obtain ⟨i', hi', huniq⟩ := exists_unique_one_of_not_frac_real hx hjf
    have hsci' : sc j = i' := by
      dsimp only [sc, eqNodeSchedule]; rw [(eqLookup?_none_iff l j).mpr hju]; dsimp only
      rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => absurd h hjf]
      split_ifs with hex; exacts [huniq hex.choose hex.choose_spec, absurd ⟨i', hi'⟩ hex]
    rw [subProcMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hju, scaledIdentMatrix_apply]
    split_ifs with heq_i
    · rw [← heq_i, hsci']; change p' j = p' j * eqNodeVertex p' l j i'; rw [hi', mul_one]
    · have hx0 : x j i = 0 := by
        have hnot := mt (fun h => mem_fracJobs.mpr ⟨i, h⟩) hjf
        rw [not_and_or, not_lt, not_lt] at hnot
        exact hnot.elim (fun h => le_antisymm h (hx.1 j i)) fun h => False.elim (heq_i
          (hsci'.trans (huniq i (le_antisymm (le_one_of_mem_partialLPMS hx j i) h)).symm))
      rw [hx0, mul_zero]
  have hfrac_eq : (∑ j ∈ U.filter (· ∈ fracJobs x), if sc j = i then p' j else 0) =
      ∑ j ∈ fracJobs x, if φ j = i then p' j else 0 := by
    rw [show U.filter (· ∈ fracJobs x) = fracJobs x from by
      ext j; simp only [Finset.mem_filter, U, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hj_f hm => eqNodeVertex_not_frac_of_mem p' l hm hj_f]
    exact Finset.sum_congr rfl fun j hj_f => by
      simp [sc, eqNodeSchedule, (eqLookup?_none_iff l j).mpr fun hm =>
        eqNodeVertex_not_frac_of_mem p' l hm hj_f, hj_f]
  have hlp := hx.2.2.2 i; change exactLoad p' l i + _ ≤ (mkEqNode ε p' l).lb at hlp; linarith

private lemma mkEqNode_ub_le_lb_add_bound (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j)
    {B : ℝ} (hB0 : 0 ≤ B) (hle : ∀ j₀ ∈ fracJobs (eqNodeVertex p' l), p' j₀ ≤ B) :
    (mkEqNode ε p' l).ub ≤ (mkEqNode ε p' l).lb + B := by
  rw [mkEqNode_ub]; refine makespan_le_of_forall_le fun i => ?_
  have hm := machineLoad_eqNode_le ε p' l hnodup hp' i; obtain ⟨hφ_inj, _⟩ := eqNodeInj_spec p' l
  have hsum : (∑ j ∈ fracJobs (eqNodeVertex p' l),
      if eqNodeInj p' l j = i then p' j else 0) ≤ B := by
    by_cases hex : ∃ j₀ ∈ fracJobs (eqNodeVertex p' l), eqNodeInj p' l j₀ = i
    · obtain ⟨j₀, hj₀, hφj₀⟩ := hex; rw [Finset.sum_eq_single_of_mem j₀ hj₀]
      · simp only [hφj₀, ↓reduceIte]; exact hle j₀ hj₀
      · intro j hj hne; split_ifs with heq
        exacts [False.elim (hne (hφ_inj hj hj₀ (heq.trans hφj₀.symm))), rfl]
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj => ite_eq_right_iff.mpr fun h => absurd h (hex j hj)]
      exact hB0
  linarith

/-- Small-job rounding bound: when `v = mkEqNode ε p' l` has `v.branchJob? = none`,
`0 < ε`, `p' ≥ 0`, and `l` is nodup, then `v.ub ≤ v.lb + ε`. -/
theorem mkEqNode_ub_le_lb_add_eps {ε : ℝ} (hε : 0 < ε) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j)
    (hbr : (mkEqNode ε p' l).branchJob? = none) :
    (mkEqNode ε p' l).ub ≤ (mkEqNode ε p' l).lb + ε := by
  rw [mkEqNode_branchJob?, longestUnfixedBigJob?_eq_none_iff] at hbr
  exact mkEqNode_ub_le_lb_add_bound ε p' l hnodup hp' hε.le fun j₀ hj₀ =>
    ((isSmallJob_iff _ _).mp (hbr j₀ fun hm => eqNodeVertex_not_frac_of_mem p' l hm hj₀)).le

/-- On a single machine (`m = 1`), any nodup node satisfies `v.ub = v.lb`. -/
theorem mkEqNode_ub_eq_lb_of_m_one (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ)
    (l : List (Fin n × Fin 1)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j) :
    (mkEqNode ε p' l).ub = (mkEqNode ε p' l).lb := by
  refine le_antisymm ?_ (mkEqNode_lb_le_ub ε p' l hnodup hp')
  have hx := extremePoints_subset (eqNodeVertex_mem_extremePoints p' l)
  linarith [mkEqNode_ub_le_lb_add_bound ε p' l hnodup hp' le_rfl fun j₀ hj₀ => by
    obtain ⟨i', _, _⟩ := mem_fracJobs.mp hj₀; rw [Subsingleton.elim i' 0] at *
    have hsum := hx.2.2.1 j₀; simp at hsum; linarith]

/-- For `m = 2`, when one machine `i₀` already has exact load `T` and all unfixed jobs have
positive size and fit together on the other machine `i₁` within `T`, both `lb` and `ub` of
`mkEqNode ε p' l` equal `T` deterministically regardless of vertex or rounding choices. -/
theorem mkEqNode_lb_ub_eq_of_forced (ε : ℝ) {n : ℕ} (p' : Fin n → ℝ)
    (l : List (Fin n × Fin 2)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j)
    {i₀ i₁ : Fin 2} (hne : i₀ ≠ i₁) {T : ℝ} (hov0 : exactLoad p' l i₀ = T)
    (hpos0 : ∀ j ∉ fixedJobSet l, 0 < p' j)
    (hov1 : exactLoad p' l i₁ + ∑ j ∈ (fixedJobSet l)ᶜ, p' j ≤ T)
    (hfit1 : ∀ j ∉ fixedJobSet l, p' j ≤ T) :
    (mkEqNode ε p' l).lb = T ∧ (mkEqNode ε p' l).ub = T := by
  have hT_nn : 0 ≤ T := hov0 ▸ exactLoad_nonneg p' l (fun q _ => hp' q.1) i₀
  have hi_cases : ∀ i : Fin 2, i = i₀ ∨ i = i₁ := fun i => by
    fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
  have hP_nn : ∀ j (i : Fin 2),
      0 ≤ subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i :=
    fun j _ => by rw [subProcMatrix_apply]; split_ifs <;> [exact le_rfl; exact hp' j]
  have hlb : (mkEqNode ε p' l).lb = T := by
    rw [mkEqNode_lb]; refine le_antisymm ?_ ?_
    · refine subproblemRealLB_le_of_nonempty hP_nn
        (fun i => exactLoad_nonneg p' l (fun q _ => hp' q.1) i)
        ⟨fun _ i => if i = i₁ then (1 : ℝ) else 0,
        mem_partialLPMS.mpr ⟨fun _ _ => by split_ifs <;> norm_num, fun j i hgt => ?_,
          fun _ => by simp, fun i => ?_⟩⟩
      · split_ifs with hi
        · subst hi; exfalso; rw [subProcMatrix_apply] at hgt; split_ifs at hgt with hj
          · linarith
          · rw [scaledIdentMatrix_apply] at hgt; linarith [hfit1 j hj]
        · rfl
      · rcases hi_cases i with rfl | rfl
        · simp [hne, hov0]
        · have hsm := sum_subProcMatrix_mul (scaledIdentMatrix (m := 2) p') (fixedJobSet l)
            (fun _ _ => (1 : ℝ)) i
          have hfilt : Finset.univ.filter (· ∉ fixedJobSet l) = (fixedJobSet l)ᶜ := by
            ext j; simp
          simp only [↓reduceIte, mul_one] at hsm ⊢
          rw [hsm, hfilt]; simpa [scaledIdentMatrix_apply] using hov1
    · have hx := extremePoints_subset (eqNodeVertex_mem_extremePoints p' l)
      have hsum_nn : 0 ≤ ∑ j : Fin n,
          subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i₀ *
            eqNodeVertex p' l j i₀ :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hP_nn j i₀) (hx.1 j i₀)
      linarith [hx.2.2.2 i₀]
  refine ⟨hlb, le_antisymm ?_ (hlb ▸ mkEqNode_lb_le_ub ε p' l hnodup hp')⟩
  have hx := extremePoints_subset (eqNodeVertex_mem_extremePoints p' l)
  have hsum0 : ∑ j : Fin n,
      subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i₀ *
        eqNodeVertex p' l j i₀ = 0 := by
    have hnn : 0 ≤ ∑ j : Fin n,
        subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j i₀ *
          eqNodeVertex p' l j i₀ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hP_nn j i₀) (hx.1 j i₀)
    have hle := hx.2.2.2 i₀; change exactLoad p' l i₀ + _ ≤ (mkEqNode ε p' l).lb at hle
    rw [hov0, hlb] at hle; linarith
  have hno_frac : ∀ j₀ ∈ fracJobs (eqNodeVertex p' l), p' j₀ ≤ 0 := fun j₀ hj₀ => by
    exfalso
    have hj_nf : j₀ ∉ fixedJobSet l := fun hm => eqNodeVertex_not_frac_of_mem p' l hm hj₀
    have hterm : subProcMatrix (scaledIdentMatrix (m := 2) p') (fixedJobSet l) j₀ i₀ *
        eqNodeVertex p' l j₀ i₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_nonneg (hP_nn j' i₀) (hx.1 j' i₀)).mp
        hsum0 j₀ (Finset.mem_univ j₀)
    rw [subProcMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hj_nf,
      scaledIdentMatrix_apply] at hterm
    have hx0 : eqNodeVertex p' l j₀ i₀ = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (hpos0 j₀ hj_nf).ne'
    have hx1 : eqNodeVertex p' l j₀ i₁ = 1 := by
      have h1 := hx.2.2.1 j₀
      fin_cases i₀ <;> fin_cases i₁ <;> simp_all [Fin.sum_univ_two, add_comm]
    obtain ⟨i, h0, h1⟩ := mem_fracJobs.mp hj₀
    rcases hi_cases i with rfl | rfl <;> linarith
  linarith [mkEqNode_ub_le_lb_add_bound ε p' l hnodup hp' le_rfl hno_frac]

/-- General 2-approximation bound at any nodup node: `v.ub ≤ 2 * v.lb`. -/
theorem mkEqNode_ub_le_two_mul_lb (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j) :
    (mkEqNode ε p' l).ub ≤ 2 * (mkEqNode ε p' l).lb := by
  have hx := extremePoints_subset (eqNodeVertex_mem_extremePoints p' l)
  have hlb_nn : 0 ≤ (mkEqNode ε p' l).lb := by
    rw [mkEqNode_lb]; exact subproblemRealLB_nonneg
      (fun j _ => by rw [subProcMatrix_apply]; split_ifs <;> [exact le_rfl; exact hp' j])
      (fun i' => exactLoad_nonneg p' l (fun q _ => hp' q.1) i')
  linarith [mkEqNode_ub_le_lb_add_bound ε p' l hnodup hp' hlb_nn fun j₀ hj₀ => by
    have hju : j₀ ∉ fixedJobSet l := fun hm => eqNodeVertex_not_frac_of_mem p' l hm hj₀
    by_contra! hgt; linarith [hx.2.1 j₀ (eqNodeInj p' l j₀)
      (by simpa [subProcMatrix_apply, hju] using hgt), ((eqNodeInj_spec p' l).2 j₀ hj₀).1]]

/-- Root LP lower bound dominance: `subproblemRealLB (scaledIdentMatrix p') 0 ≤ v.lb`. -/
theorem mkEqNode_lb_ge_one (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup) (hp' : ∀ j, 0 ≤ p' j) :
    subproblemRealLB (scaledIdentMatrix (m := m) p') 0 ≤ (mkEqNode ε p' l).lb := by
  have hx := extremePoints_subset (eqNodeVertex_mem_extremePoints p' l)
  let x := eqNodeVertex p' l
  let x' : Fin n → Fin m → ℝ := fun j i =>
    match eqLookup? l j with | some i₀ => if i = i₀ then 1 else 0 | none => x j i
  refine subproblemRealLB_le_of_nonempty (fun j _ => hp' j) (fun _ => le_rfl)
    ⟨x', mem_partialLPMS.mpr ⟨fun j i => ?_, fun j i hgt => ?_, fun j => ?_, fun i => ?_⟩⟩
  · dsimp only [x']; cases eqLookup? l j <;> [exact hx.1 j i; (dsimp; split_ifs <;> norm_num)]
  · dsimp only [x']; rcases hlk : eqLookup? l j with _ | i₀
    · exact hx.2.1 j i (by simpa [subProcMatrix_apply, (eqLookup?_none_iff l j).mp hlk] using hgt)
    · dsimp only; split_ifs with hi
      · subst hi; exfalso
        have hle_ov : p' j ≤ exactLoad p' l i := by
          rw [exactLoad_eq_sum_lookup p' l hnodup i]
          simpa [hlk] using Finset.single_le_sum
            (f := fun j' => if eqLookup? l j' = some i then p' j' else 0)
            (fun j' _ => by split_ifs <;> [exact hp' j'; exact le_rfl])
            (mem_fixedJobSet.mpr (List.mem_map.mpr ⟨(j, i), mem_of_eqLookup?_some hlk, rfl⟩))
        have hsum_nn : 0 ≤ ∑ j' : Fin n,
            subProcMatrix (scaledIdentMatrix p') (fixedJobSet l) j' i * x j' i :=
          Finset.sum_nonneg fun j' _ => mul_nonneg
            (by rw [subProcMatrix_apply]; split_ifs <;> [exact le_rfl; exact hp' j']) (hx.1 j' i)
        have hlim := hx.2.2.2 i; change exactLoad p' l i + _ ≤ (mkEqNode ε p' l).lb at hlim
        linarith
      · rfl
  · dsimp only [x']; cases eqLookup? l j <;> [exact hx.2.2.1 j; simp]
  · change 0 + ∑ j : Fin n, scaledIdentMatrix p' j i * x' j i ≤ (mkEqNode ε p' l).lb
    rw [zero_add, sum_univ_split_fixed l]
    have h1 : (∑ j ∈ fixedJobSet l, scaledIdentMatrix p' j i * x' j i) = exactLoad p' l i := by
      rw [exactLoad_eq_sum_lookup p' l hnodup i]; refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨i₀, hi₀⟩ :=
        Option.ne_none_iff_exists'.mp fun h => ((eqLookup?_none_iff l j).mp h) hj
      dsimp only [x']; rw [hi₀, scaledIdentMatrix_apply]
      by_cases h : i = i₀ <;> simp [h, eq_comm]
    have h2 : (∑ j ∈ Finset.univ.filter (· ∉ fixedJobSet l), scaledIdentMatrix p' j i * x' j i) =
        ∑ j : Fin n, subProcMatrix (scaledIdentMatrix p') (fixedJobSet l) j i * x j i := by
      rw [sum_subProcMatrix_mul]; refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [x']; rw [(eqLookup?_none_iff l j).mpr (Finset.mem_filter.mp hj).2]
    rw [h1, h2]; exact hx.2.2.2 i

/-! ### Branch-and-Bound Tree and State Machine for `A^{eq-prof}_ε` -/

/-- Valid branching tree nodes for `A^{eq-prof}_ε` rooted at `mkEqNode ε p' []`. -/
inductive EqTreeNode (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) : EqNode n m → Prop
  | root : EqTreeNode ε p' (mkEqNode ε p' [])
  | child {u : EqNode n m} {jStar : Fin n} (hu : EqTreeNode ε p' u)
      (hbr : u.branchJob? = some jStar) (i : Fin m) :
      EqTreeNode ε p' (mkEqNode ε p' ((jStar, i) :: u.fixedList))

/-- Every valid tree node equals `mkEqNode ε p' v.fixedList`. -/
theorem EqTreeNode.eq_mkEqNode {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ}
    {v : EqNode n m} (hv : EqTreeNode ε p' v) : v = mkEqNode ε p' v.fixedList := by
  cases hv <;> rfl

/-- Valid tree nodes have nodup big fixed jobs and depth ≤ `(bigJobsFinset ε p').card`. -/
theorem EqTreeNode.nodup_and_big {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ}
    {v : EqNode n m} (hv : EqTreeNode ε p' v) :
    (v.fixedList.map Prod.fst).Nodup ∧ (∀ pair ∈ v.fixedList, IsBigJob ε (p' pair.1)) ∧
      v.fixedJobs = fixedJobSet v.fixedList ∧ v.fixedList.length = v.fixedJobs.card ∧
      v.fixedJobs ⊆ bigJobsFinset ε p' := by
  induction hv with
  | root => exact ⟨List.nodup_nil, fun _ h => by simp at h, by rfl, by simp, by simp⟩
  | @child u jStar hu hbr i ih =>
    rw [hu.eq_mkEqNode, mkEqNode_branchJob?] at hbr
    obtain ⟨hj_nf, hj_big, _⟩ := longestUnfixedBigJob?_eq_some ε p' _ hbr
    have hj_nl : jStar ∉ u.fixedList.map Prod.fst := fun hm =>
      hj_nf (ih.2.2.1.symm ▸ mem_fixedJobSet.mpr hm)
    refine ⟨List.nodup_cons.mpr ⟨hj_nl, ih.1⟩, fun pair hp =>
      (List.mem_cons.mp hp).elim (fun h => h ▸ hj_big) (ih.2.1 pair), by rfl, ?_, ?_⟩
    · simp only [mkEqNode_fixedList, mkEqNode_fixedJobs, fixedJobSet_cons, List.length_cons]
      rw [Finset.card_insert_of_notMem (ih.2.2.1 ▸ hj_nf), ← ih.2.2.1, ih.2.2.2.1]
    · simp only [mkEqNode_fixedJobs, fixedJobSet_cons]
      exact Finset.insert_subset_iff.mpr ⟨mem_bigJobsFinset.mpr hj_big, ih.2.2.1 ▸ ih.2.2.2.2⟩

/-- Depth of any valid tree node is at most `(bigJobsFinset ε p').card`. -/
theorem EqTreeNode.depth_le {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ}
    {v : EqNode n m} (hv : EqTreeNode ε p' v) :
    v.fixedList.length ≤ (bigJobsFinset ε p').card :=
  hv.nodup_and_big.2.2.2.1.symm ▸ Finset.card_le_card hv.nodup_and_big.2.2.2.2

/-- Minimum `lb` over a list of `EqNode`s (`0` if empty). -/
noncomputable def listMinEqLB {n m : ℕ} : List (EqNode n m) → ℝ
  | [] => 0
  | [u] => u.lb
  | u :: v :: ws => min u.lb (listMinEqLB (v :: ws))

/-- Every node `u ∈ q` satisfies `listMinEqLB q ≤ u.lb`. -/
theorem listMinEqLB_le {n m : ℕ} : ∀ {q : List (EqNode n m)} {u : EqNode n m},
    u ∈ q → listMinEqLB q ≤ u.lb
  | [], _, hu => by simp at hu
  | [_], _, hu => by simp [listMinEqLB, List.mem_singleton.mp hu]
  | _ :: _ :: _, _, hu => (List.mem_cons.mp hu).elim (fun h => h ▸ min_le_left _ _)
      fun hm => (min_le_right _ _).trans (listMinEqLB_le hm)

/-- Every nonempty queue `q` contains a node achieving `listMinEqLB q`. -/
theorem exists_mem_eq_listMinEqLB {n m : ℕ} : ∀ {q : List (EqNode n m)},
    q ≠ [] → ∃ u ∈ q, u.lb = listMinEqLB q
  | [], hq => absurd rfl hq
  | [w], _ => ⟨w, List.mem_cons_self, rfl⟩
  | w :: v :: ws, _ => by
    obtain ⟨u, hu, heq⟩ := exists_mem_eq_listMinEqLB (q := v :: ws) (List.cons_ne_nil _ _)
    rcases min_cases w.lb (listMinEqLB (v :: ws)) with ⟨hm, _⟩ | ⟨hm, _⟩
    exacts [⟨w, List.mem_cons_self, by simp [listMinEqLB, hm]⟩,
      ⟨u, List.mem_cons_of_mem _ hu, by simp [listMinEqLB, hm, heq]⟩]

/-- Extract the first node in `q` whose `lb` equals `target`. -/
noncomputable def extractByEqLB {n m : ℕ} (target : ℝ) :
    List (EqNode n m) → Option (EqNode n m × List (EqNode n m))
  | [] => none
  | u :: us => @ite _ (u.lb = target) (Classical.propDecidable _) (some (u, us))
      (match extractByEqLB target us with | none => none | some (v, rest) => some (v, u :: rest))

private lemma extractByEqLB_spec {n m : ℕ} {target : ℝ} {q : List (EqNode n m)}
    (hex : ∃ u ∈ q, u.lb = target) :
    ∃ v rest, extractByEqLB target q = some (v, rest) ∧ v.lb = target ∧ q.Perm (v :: rest) := by
  induction q with | nil => simp at hex | cons u us ih =>
    by_cases hu : u.lb = target
    · exact ⟨u, us, by simp [extractByEqLB, hu], hu, List.Perm.refl _⟩
    · obtain ⟨w, hw, hlb⟩ := hex
      obtain ⟨v, rest, hrec, hvlb, hperm⟩ := ih
        ((List.mem_cons.mp hw).elim (fun h => absurd (h ▸ hlb) hu) fun hm => ⟨w, hm, hlb⟩)
      exact ⟨v, u :: rest, by dsimp [extractByEqLB]; rw [ite_eq_right_iff.mpr (by tauto), hrec],
        hvlb, (hperm.cons u).trans (List.Perm.swap v u rest)⟩

/-- Pop the next active `EqNode` according to `strategy`. -/
noncomputable def popEqNode {n m : ℕ} (strategy : SelectionStrategy) (q : List (EqNode n m)) :
    Option (EqNode n m × List (EqNode n m)) :=
  match strategy with
  | .bestFirst => extractByEqLB (listMinEqLB q) q
  | .breadthFirst => match q with | [] => none | v :: rest => some (v, rest)

/-- Specification of `popEqNode` on nonempty queues. -/
theorem popEqNode_spec {n m : ℕ} (strategy : SelectionStrategy) {q : List (EqNode n m)}
    (hq : q ≠ []) : ∃ v rest, popEqNode strategy q = some (v, rest) ∧ q.Perm (v :: rest) ∧
      (strategy = .bestFirst → v.lb = listMinEqLB q) := by
  cases strategy with
  | bestFirst =>
    obtain ⟨v, rest, hpop, hlb, hperm⟩ := extractByEqLB_spec (exists_mem_eq_listMinEqLB hq)
    exact ⟨v, rest, hpop, hperm, fun _ => hlb⟩
  | breadthFirst => cases q with
    | nil => exact absurd rfl hq
    | cons v rest => exact ⟨v, rest, rfl, List.Perm.refl _, fun h => by contradiction⟩

/-- Under breadth-first search, `popEqNode` pops the head of a nonempty queue. -/
theorem popEqNode_breadthFirst_cons {n m : ℕ} (u : EqNode n m) (us : List (EqNode n m)) :
    popEqNode .breadthFirst (u :: us) = some (u, us) := by rfl

/-- Under best-first search, `popEqNode` pops the head when its lower bound equals the queue
minimum. -/
theorem popEqNode_bestFirst_cons_of_eq {n m : ℕ} {u : EqNode n m} {us : List (EqNode n m)}
    (h : u.lb = listMinEqLB (u :: us)) :
    popEqNode .bestFirst (u :: us) = some (u, us) := by
  simp [popEqNode, extractByEqLB, h]

/-- Generate the `m` child nodes of `v` when `v.branchJob? = some jStar`, or `[]` else. -/
noncomputable def expandEqChildren (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ)
    (v : EqNode n m) : List (EqNode n m) :=
  match v.branchJob? with
  | none => []
  | some jStar => (List.finRange m).map fun i => mkEqNode ε p' ((jStar, i) :: v.fixedList)

/-- Definitional unfolding of `expandEqChildren`. -/
theorem expandEqChildren_def (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (v : EqNode n m) :
    expandEqChildren ε p' v = match v.branchJob? with
      | none => []
      | some jStar =>
          (List.finRange m).map fun i => mkEqNode ε p' ((jStar, i) :: v.fixedList) := by rfl

/-- Update global upper bound `lub` and champion schedule across `cs`. -/
noncomputable def updateBestEqUB {n m : ℕ} (lub : ℝ) (sched : Schedule n m) :
    List (EqNode n m) → ℝ × Schedule n m
  | [] => (lub, sched)
  | c :: cs => @ite _ (c.ub < lub) (Classical.propDecidable _)
      (updateBestEqUB c.ub c.sched cs) (updateBestEqUB lub sched cs)

/-- Updated `lub` from `updateBestEqUB` never exceeds the initial `lub`. -/
theorem updateBestEqUB_le_init {n m : ℕ} (lub : ℝ) (sched : Schedule n m)
    (cs : List (EqNode n m)) : (updateBestEqUB lub sched cs).1 ≤ lub := by
  induction cs generalizing lub sched with | nil => exact le_rfl | cons c cs ih =>
    dsimp only [updateBestEqUB]; split_ifs with h
    exacts [(ih c.ub c.sched).trans h.le, ih lub sched]

/-- Updated `lub` from `updateBestEqUB` is at most `c.ub` for every `c ∈ cs`. -/
theorem updateBestEqUB_le_of_mem {n m : ℕ} (lub : ℝ) (sched : Schedule n m)
    {cs : List (EqNode n m)} {c : EqNode n m} (hc : c ∈ cs) :
    (updateBestEqUB lub sched cs).1 ≤ c.ub := by
  induction cs generalizing lub sched with | nil => simp at hc | cons c' cs ih =>
    dsimp only [updateBestEqUB]; rcases List.mem_cons.mp hc with rfl | hm
    · split_ifs with h; exacts [updateBestEqUB_le_init c.ub c.sched cs,
        (updateBestEqUB_le_init lub sched cs).trans (not_lt.mp h)]
    · split_ifs <;> [exact ih c'.ub c'.sched hm; exact ih lub sched hm]

/-- `updateBestEqUB` preserves the invariant `lub = makespan P' 0 sched`. -/
theorem updateBestEqUB_makespan {n m : ℕ} (p' : Fin n → ℝ) (lub : ℝ)
    (sched : Schedule n m) (cs : List (EqNode n m))
    (hlub : lub = makespan (scaledIdentMatrix p') 0 sched)
    (hcs : ∀ c ∈ cs, c.ub = makespan (scaledIdentMatrix p') 0 c.sched) :
    (updateBestEqUB lub sched cs).1 =
      makespan (scaledIdentMatrix p') 0 (updateBestEqUB lub sched cs).2 := by
  induction cs generalizing lub sched with | nil => exact hlub | cons c cs ih =>
    dsimp only [updateBestEqUB]; split_ifs
    exacts [ih c.ub c.sched (hcs c List.mem_cons_self)
        fun c' h => hcs c' (List.mem_cons_of_mem _ h),
      ih lub sched hlub fun c' h => hcs c' (List.mem_cons_of_mem _ h)]

/-- Filter child nodes by `c.lb < lub`, box `≤ 2*(1+ε)^2`, and non-`ProfileEquiv`. -/
noncomputable def filterEqChildren {n m : ℕ} (ε lub : ℝ) (children : List (EqNode n m))
    (seenAtDepth : List (EqNode n m)) : List (EqNode n m) × List (EqNode n m) :=
  match children with
  | [] => ([], seenAtDepth)
  | c :: cs => @ite _ (c.lb < lub ∧ (∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) ∧
      (∀ w ∈ seenAtDepth, ¬ ProfileEquiv ε w.roundedProfile c.roundedProfile))
    (Classical.propDecidable _)
    (let res := filterEqChildren ε lub cs (c :: seenAtDepth); (c :: res.1, res.2))
    (filterEqChildren ε lub cs seenAtDepth)

/-- Base equation for `filterEqChildren` on `[]`. -/
@[simp] theorem filterEqChildren_nil {n m : ℕ} (ε lub : ℝ) (seenAtDepth : List (EqNode n m)) :
    filterEqChildren ε lub [] seenAtDepth = ([], seenAtDepth) := by rfl

/-- Step equation for `filterEqChildren` on `c :: cs`. -/
theorem filterEqChildren_cons {n m : ℕ} (ε lub : ℝ) (c : EqNode n m) (cs s : List (EqNode n m)) :
    filterEqChildren ε lub (c :: cs) s =
      @ite _ (c.lb < lub ∧ (∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) ∧
        (∀ w ∈ s, ¬ ProfileEquiv ε w.roundedProfile c.roundedProfile)) (Classical.propDecidable _)
      (let res := filterEqChildren ε lub cs (c :: s); (c :: res.1, res.2))
      (filterEqChildren ε lub cs s) := by rfl

private lemma filterEqChildren_sublist {n m : ℕ} (ε lub : ℝ) (cs s : List (EqNode n m)) :
    (filterEqChildren ε lub cs s).1.Sublist cs := by
  induction cs generalizing s with | nil => simp [filterEqChildren] | cons c cs ih =>
    dsimp only [filterEqChildren]; split_ifs
    exacts [.cons_cons c (ih (c :: s)), .cons c (ih s)]

private lemma filterEqChildren_mem_seen_iff {n m : ℕ} (ε lub : ℝ) (cs s : List (EqNode n m))
    (w : EqNode n m) :
    w ∈ (filterEqChildren ε lub cs s).2 ↔ w ∈ (filterEqChildren ε lub cs s).1 ∨ w ∈ s := by
  induction cs generalizing s with | nil => simp [filterEqChildren] | cons a as ih =>
    dsimp only [filterEqChildren]; split_ifs
    exacts [by rw [ih (a :: s)]; simp only [List.mem_cons]; tauto, ih s]

private lemma filterEqChildren_spec {n m : ℕ} (ε lub : ℝ) (cs s0 : List (EqNode n m))
    (hpw0 : s0.Pairwise (fun u w => ¬ ProfileEquiv ε u.roundedProfile w.roundedProfile)) :
    let res := filterEqChildren ε lub cs s0
    (∀ c ∈ res.1, c ∈ cs) ∧
    (∀ c ∈ res.1, c.lb < lub ∧ ∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) ∧
    (∀ w, w ∈ res.2 ↔ w ∈ res.1 ∨ w ∈ s0) ∧ (∀ c ∈ res.1, c ∉ s0) ∧ res.1.Nodup ∧
    res.2.Pairwise (fun u w => ¬ ProfileEquiv ε u.roundedProfile w.roundedProfile) := by
  induction cs generalizing s0 with | nil => simpa [filterEqChildren] using hpw0 | cons c cs ih =>
    dsimp only [filterEqChildren]; split_ifs with hacc
    · obtain ⟨hs, hb, hm, hns, hnd, hpw2⟩ := ih (c :: s0)
        (List.pairwise_cons.mpr ⟨fun w hw heq => hacc.2.2 w hw (profileEquiv_symm heq), hpw0⟩)
      have hcn : c ∉ s0 := fun hc => hacc.2.2 c hc (profileEquiv_refl ε c.roundedProfile)
      exact ⟨fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ .head _)
          fun h => .tail _ (hs w h),
        fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ ⟨hacc.1, hacc.2.1⟩) (hb w),
        fun w => by rw [hm]; simp only [List.mem_cons]; tauto,
        fun w hw hws => (List.mem_cons.mp hw).elim (fun h => hcn (h ▸ hws))
          fun h => hns w h (.tail _ hws),
        List.nodup_cons.mpr ⟨fun hc => hns c hc List.mem_cons_self, hnd⟩, hpw2⟩
    · obtain ⟨hs, hb, hm, hns, hnd, hpw2⟩ := ih s0 hpw0
      exact ⟨fun w hw => .tail _ (hs w hw), hb, hm, hns, hnd, hpw2⟩

private lemma filterEqChildren_shadow {n m : ℕ} (ε lub : ℝ) (cs s0 : List (EqNode n m))
    {c : EqNode n m} (hc : c ∈ cs) (hlb : c.lb < lub)
    (hbox : ∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) :
    ∃ w ∈ (filterEqChildren ε lub cs s0).2,
      ProfileEquiv ε w.roundedProfile c.roundedProfile := by
  induction cs generalizing s0 with | nil => simp at hc | cons c₀ cs ih =>
    dsimp only [filterEqChildren]; rcases List.mem_cons.mp hc with rfl | hcs
    · split_ifs with hacc
      · exact ⟨c, (filterEqChildren_mem_seen_iff ε lub cs (c :: s0) c).mpr
          (.inr List.mem_cons_self), profileEquiv_refl ε _⟩
      · obtain ⟨w, hw, heq⟩ : ∃ w ∈ s0, ProfileEquiv ε w.roundedProfile c.roundedProfile := by
          by_contra! hall; exact hacc ⟨hlb, hbox, hall⟩
        exact ⟨w, (filterEqChildren_mem_seen_iff ε lub cs s0 w).mpr (.inr hw), heq⟩
    · split_ifs <;> [exact ih (c₀ :: s0) hcs; exact ih s0 hcs]

/-- State of the `A^{eq-prof}_ε` branch-and-bound algorithm. -/
structure EqBBState (n m : ℕ) where
  /-- Active frontier queue. -/
  queue : List (EqNode n m)
  /-- Incumbent schedule found so far. -/
  bestSched : Schedule n m
  /-- Global upper bound `LUB`. -/
  lub : ℝ
  /-- Global lower bound `LLB` (minimum `lb` over `queue`). -/
  llb : ℝ
  /-- Number of processed nodes (root plus expanded internal nodes). -/
  processedNodes : ℕ
  /-- Popped and expanded nodes. -/
  expanded : List (EqNode n m)
  /-- Accepted nodes indexed by tree depth. -/
  seen : ℕ → List (EqNode n m)

/-- Output returned by `A^{eq-prof}_ε`. -/
structure EqBBResult (n m : ℕ) where
  /-- Returned schedule. -/
  schedule : Schedule n m
  /-- Final upper bound `LUB`. -/
  upperBound : ℝ
  /-- Final lower bound `LLB`. -/
  lowerBound : ℝ
  /-- Total processed nodes. -/
  processedNodes : ℕ

/-- Initial state at the root node `mkEqNode ε p' []`. -/
noncomputable def initEqBBState (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) : EqBBState n m :=
  let root := mkEqNode ε p' []
  { queue := [root], bestSched := root.sched, lub := root.ub, llb := root.lb,
    processedNodes := 1, expanded := [], seen := fun d => if d = 0 then [root] else [] }

/-- Initial queue of `initEqBBState ε p'`. -/
@[simp] theorem initEqBBState_queue (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) :
    (initEqBBState (m := m) ε p').queue = [mkEqNode (m := m) ε p' []] := by rfl
/-- Initial `lub` of `initEqBBState ε p'`. -/
@[simp] theorem initEqBBState_lub (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) :
    (initEqBBState (m := m) ε p').lub = (mkEqNode (m := m) ε p' []).ub := by rfl
/-- Initial `llb` of `initEqBBState ε p'`. -/
@[simp] theorem initEqBBState_llb (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) :
    (initEqBBState (m := m) ε p').llb = (mkEqNode (m := m) ε p' []).lb := by rfl
/-- Initial `processedNodes` of `initEqBBState ε p'`. -/
@[simp] theorem initEqBBState_processedNodes (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) :
    (initEqBBState (m := m) ε p').processedNodes = 1 := by rfl
/-- Initial `seen` of `initEqBBState ε p'`. -/
@[simp] theorem initEqBBState_seen (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (d : ℕ) :
    (initEqBBState (m := m) ε p').seen d = if d = 0 then [mkEqNode (m := m) ε p' []] else [] := by
  rfl

/-- Single branch-and-bound transition `eqProfStep` for `A^{eq-prof}_ε`. -/
noncomputable def eqProfStep (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) : EqBBState n m :=
  match popEqNode strategy s.queue with
  | none => s
  | some (v, rest) =>
    let children := expandEqChildren ε p' v
    let (lub', sched') := updateBestEqUB s.lub s.bestSched children
    let d := v.fixedList.length + 1
    let res := filterEqChildren ε lub' children (s.seen d)
    let queue' := rest ++ res.1
    { queue := queue', bestSched := sched', lub := lub', llb := listMinEqLB queue',
      processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
      seen := fun k => if k = d then res.2 else s.seen k }

/-- Definitional unfolding of `eqProfStep`. -/
theorem eqProfStep_def (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) :
    eqProfStep strategy ε p' s = match popEqNode strategy s.queue with
      | none => s
      | some (v, rest) =>
        let children := expandEqChildren ε p' v
        let (lub', sched') := updateBestEqUB s.lub s.bestSched children
        let d := v.fixedList.length + 1
        let res := filterEqChildren ε lub' children (s.seen d)
        let queue' := rest ++ res.1
        { queue := queue', bestSched := sched', lub := lub', llb := listMinEqLB queue',
          processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
          seen := fun k => if k = d then res.2 else s.seen k } := by rfl

/-- Termination measure for `EqBBState`: sum of `(m + 1) ^ (n - depth)` over `queue`. -/
def eqQueueWeight (m n : ℕ) (q : List (EqNode n m)) : ℕ :=
  (q.map (fun u => (m + 1) ^ (n - u.fixedList.length))).sum

/-- Definitional unfolding of `eqQueueWeight`. -/
theorem eqQueueWeight_def (m n : ℕ) (q : List (EqNode n m)) :
    eqQueueWeight m n q = (q.map (fun u => (m + 1) ^ (n - u.fixedList.length))).sum := by rfl

private lemma eqQueueWeight_le_of_forall {m n : ℕ} (l : List (EqNode n m)) (bound : ℕ)
    (h : ∀ c ∈ l, (m + 1) ^ (n - c.fixedList.length) ≤ bound) :
    eqQueueWeight m n l ≤ l.length * bound := by
  induction l with | nil => simp [eqQueueWeight] | cons c cs ih =>
    simp only [eqQueueWeight, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h c List.mem_cons_self; have h2 := ih fun c' hc' => h c' (.tail _ hc')
    simp only [eqQueueWeight] at h2; omega

/-- Strict decrease of `eqQueueWeight` along a nonempty `eqProfStep` transition. -/
theorem queueWeight_eqProfStep_lt (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) (hne : s.queue ≠ [])
    (htree : ∀ u ∈ s.queue, EqTreeNode ε p' u) :
    eqQueueWeight m n (eqProfStep strategy ε p' s).queue < eqQueueWeight m n s.queue := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popEqNode_spec strategy hne
  have hv_tree := htree v (hperm.symm.subset List.mem_cons_self)
  have hq_eq : eqQueueWeight m n s.queue =
      (m + 1) ^ (n - v.fixedList.length) + eqQueueWeight m n rest := by
    rw [show eqQueueWeight m n s.queue = eqQueueWeight m n (v :: rest) from (hperm.map _).sum_eq]
    simp [eqQueueWeight]
  set ch := expandEqChildren ε p' v; set lub' := (updateBestEqUB s.lub s.bestSched ch).1
  set acc := (filterEqChildren ε lub' ch (s.seen (v.fixedList.length + 1))).1
  rw [hq_eq, show (eqProfStep strategy ε p' s).queue = rest ++ acc by
    simp [eqProfStep, hpop, ch, lub', acc], eqQueueWeight, List.map_append, List.sum_append]
  suffices hlt : eqQueueWeight m n acc < (m + 1) ^ (n - v.fixedList.length) by
    change eqQueueWeight m n rest + eqQueueWeight m n acc < _; omega
  cases hbr : v.branchJob? with
  | none =>
    rw [show acc = [] by simp [acc, ch, expandEqChildren, hbr], eqQueueWeight]
    exact Nat.one_le_pow _ _ (Nat.succ_pos m)
  | some jStar =>
    have hnd := hv_tree.nodup_and_big; rw [hv_tree.eq_mkEqNode, mkEqNode_branchJob?] at hbr
    obtain ⟨hj_nf, _, _⟩ := longestUnfixedBigJob?_eq_some ε p' _ hbr
    have hlen_lt : v.fixedList.length < n := by
      have hc := Finset.card_le_univ (insert jStar v.fixedJobs)
      rw [Finset.card_insert_of_notMem (hnd.2.2.1.symm ▸ hj_nf), Fintype.card_fin] at hc; omega
    have hsub := filterEqChildren_sublist ε lub' ch (s.seen (v.fixedList.length + 1))
    have hch : ch = List.map (fun i => mkEqNode ε p' ((jStar, i) :: v.fixedList))
        (List.finRange m) := by
      dsimp only [ch, expandEqChildren]; rw [hv_tree.eq_mkEqNode, mkEqNode_branchJob?, hbr]
    have hpow : (m + 1) * (m + 1) ^ (n - v.fixedList.length - 1) =
        (m + 1) ^ (n - v.fixedList.length) := by
      rw [← pow_succ', show n - v.fixedList.length - 1 + 1 = n - v.fixedList.length by omega]
    exact (eqQueueWeight_le_of_forall acc _ fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hch ▸ hsub.subset hc)
      simp [mkEqNode_fixedList, Nat.sub_add_eq]).trans_lt ((Nat.mul_lt_mul_of_pos_right
        (Nat.lt_succ_of_le (hsub.length_le.trans (by
          rw [hch, List.length_map, List.length_finRange])))
        (Nat.one_le_pow _ _ (Nat.succ_pos m))).trans_eq hpow)

private noncomputable def runEqProfCore (stopOnGap : Bool) (strategy : SelectionStrategy)
    (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (s : EqBBState n m) : EqBBState n m := by
  classical
  exact if hrun : (∀ u ∈ s.queue, EqTreeNode ε p' u) ∧
      ¬ (s.queue = [] ∨ (stopOnGap = true ∧ s.lub ≤ (1 + ε) * s.llb)) then
    have hlt := queueWeight_eqProfStep_lt strategy ε p' s (not_or.mp hrun.2).1 hrun.1
    runEqProfCore stopOnGap strategy ε p' (eqProfStep strategy ε p' s)
  else s
termination_by eqQueueWeight m n s.queue

/-- Main loop for `A^{eq-prof}_ε`, terminating on `queue = []` or `LUB ≤ (1 + ε) * LLB`. -/
noncomputable def runEqProfLoop (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) : EqBBState n m := runEqProfCore true strategy ε p' s

/-- Unstopped branch-and-bound exploration `F^{eq-prof}` terminating only when `queue = []`. -/
noncomputable def runEqProfUnstopped (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) : EqBBState n m := runEqProfCore false strategy ε p' s

/-- Convert a final `EqBBState` into an `EqBBResult`. -/
def toEqBBResult {n m : ℕ} (s : EqBBState n m) : EqBBResult n m :=
  { schedule := s.bestSched, upperBound := s.lub, lowerBound := s.llb,
    processedNodes := s.processedNodes }

/-- Equivalence branch-and-bound PTAS `A^{eq-prof}_ε` parameterized by `strategy`. -/
noncomputable def eqProfBBWith (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (ε : ℝ) : EqBBResult n m :=
  toEqBBResult (runEqProfLoop strategy ε (scaledIdentReq (m := m) p)
    (initEqBBState (m := m) ε (scaledIdentReq (m := m) p)))

/-- Best-first identical-machine PTAS `A^{eq-prof}_ε`. -/
noncomputable def eqProfBB {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (ε : ℝ) : EqBBResult n m :=
  eqProfBBWith (m := m) .bestFirst p ε

/-- Schedule returned by `eqProfBBWith`. -/
theorem eqProfBBWith_schedule (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (ε : ℝ) : (eqProfBBWith (m := m) strategy p ε).schedule =
    (runEqProfLoop strategy ε (scaledIdentReq (m := m) p)
      (initEqBBState (m := m) ε (scaledIdentReq (m := m) p))).bestSched := by rfl
/-- Upper bound returned by `eqProfBBWith`. -/
theorem eqProfBBWith_upperBound (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (ε : ℝ) : (eqProfBBWith (m := m) strategy p ε).upperBound =
    (runEqProfLoop strategy ε (scaledIdentReq (m := m) p)
      (initEqBBState (m := m) ε (scaledIdentReq (m := m) p))).lub := by rfl
/-- Processed node count returned by `eqProfBBWith`. -/
theorem eqProfBBWith_processedNodes (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (p : Fin n → ℕ) (ε : ℝ) : (eqProfBBWith (m := m) strategy p ε).processedNodes =
    (runEqProfLoop strategy ε (scaledIdentReq (m := m) p)
      (initEqBBState (m := m) ε (scaledIdentReq (m := m) p))).processedNodes := by rfl
/-- Schedule returned by `eqProfBB`. -/
theorem eqProfBB_schedule {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (ε : ℝ) :
    (eqProfBB (m := m) p ε).schedule = (eqProfBBWith (m := m) .bestFirst p ε).schedule := by rfl
/-- Processed node count returned by `eqProfBB`. -/
theorem eqProfBB_processedNodes {n m : ℕ} [NeZero m] (p : Fin n → ℕ) (ε : ℝ) :
    (eqProfBB (m := m) p ε).processedNodes =
      (eqProfBBWith (m := m) .bestFirst p ε).processedNodes := by rfl

/-! ### Structural Invariant `EqBBInv` -/

/-- Structural invariant preserved across all iterations of `eqProfStep`. -/
structure EqBBInv (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (s : EqBBState n m) : Prop where
  /-- Every node in `seen d` is a valid tree node. -/
  seen_tree : ∀ d, ∀ w ∈ s.seen d, EqTreeNode ε p' w
  /-- Every node in `seen d` has depth `d`. -/
  seen_depth : ∀ d, ∀ w ∈ s.seen d, w.fixedList.length = d
  /-- Every node in `seen d` satisfies the profile box filter `≤ 2 * (1 + ε)^2`. -/
  seen_box : ∀ d, ∀ w ∈ s.seen d, ∀ i : Fin m, w.roundedProfile i ≤ 2 * (1 + ε) ^ 2
  /-- `seen d` is pairwise non-`ProfileEquiv`. -/
  seen_pairwise :
    ∀ d, (s.seen d).Pairwise (fun u w => ¬ ProfileEquiv ε u.roundedProfile w.roundedProfile)
  /-- `seen 0` consists solely of the root node. -/
  seen_zero : s.seen 0 = [mkEqNode ε p' []]
  /-- Every node in `queue ++ expanded` is recorded in `seen` at its depth. -/
  mem_seen : ∀ u ∈ s.queue ++ s.expanded, u ∈ s.seen u.fixedList.length
  /-- Every node in `seen d` lies in `queue` or `expanded`. -/
  seen_sub : ∀ d, ∀ w ∈ s.seen d, w ∈ s.queue ∨ w ∈ s.expanded
  /-- `lub` equals the makespan of `bestSched`. -/
  lub_eq_makespan : s.lub = makespan (scaledIdentMatrix (m := m) p') 0 s.bestSched
  /-- `lub ≤ w.ub` for all nodes `w` in `seen d`. -/
  lub_le_ub_seen : ∀ d, ∀ w ∈ s.seen d, s.lub ≤ w.ub
  /-- When `queue` is nonempty, some queued node attains `llb`. -/
  llb_spec : s.queue ≠ [] → ∃ u ∈ s.queue, u.lb = s.llb
  /-- `llb ≤ u.lb` for all queued nodes. -/
  llb_le : ∀ u ∈ s.queue, s.llb ≤ u.lb
  /-- `processedNodes = 1 + expanded.length`. -/
  processed_eq : s.processedNodes = 1 + s.expanded.length
  /-- `queue ++ expanded` has no duplicates. -/
  queue_append_expanded_nodup : (s.queue ++ s.expanded).Nodup
  /-- Every bounded/boxed child of an expanded node has a `ProfileEquiv` witness in `seen`. -/
  expanded_children_in_seen : ∀ w ∈ s.expanded, ∀ c ∈ expandEqChildren ε p' w,
    c.lb < s.lub → (∀ i : Fin m, c.roundedProfile i ≤ 2 * (1 + ε) ^ 2) →
      ∃ u ∈ s.seen (w.fixedList.length + 1), ProfileEquiv ε u.roundedProfile c.roundedProfile

/-- Active queue nodes are valid tree nodes under `EqBBInv`. -/
theorem EqBBInv.queue_tree {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ} {s : EqBBState n m}
    (hinv : EqBBInv ε p' s) : ∀ u ∈ s.queue, EqTreeNode ε p' u := fun u hu =>
  hinv.seen_tree u.fixedList.length u (hinv.mem_seen u (List.mem_append_left _ hu))
/-- Expanded nodes are valid tree nodes under `EqBBInv`. -/
theorem EqBBInv.expanded_tree {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ} {s : EqBBState n m}
    (hinv : EqBBInv ε p' s) : ∀ v ∈ s.expanded, EqTreeNode ε p' v := fun v hv =>
  hinv.seen_tree v.fixedList.length v (hinv.mem_seen v (List.mem_append_right _ hv))
/-- `s.expanded` is duplicate-free under `EqBBInv`. -/
theorem EqBBInv.expanded_nodup {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ} {s : EqBBState n m}
    (hinv : EqBBInv ε p' s) : s.expanded.Nodup :=
  (List.nodup_append.mp hinv.queue_append_expanded_nodup).2.1
/-- Every depth slice `s.seen d` is duplicate-free under `EqBBInv`. -/
theorem EqBBInv.seen_nodup {ε : ℝ} {n m : ℕ} [NeZero m] {p' : Fin n → ℝ} {s : EqBBState n m}
    (hinv : EqBBInv ε p' s) (d : ℕ) : (s.seen d).Nodup :=
  (hinv.seen_pairwise d).imp fun {u w} hne heq => by subst heq; exact hne (profileEquiv_refl ε _)

/-- The initial state satisfies `EqBBInv`. -/
theorem initEqBBState_inv (ε : ℝ) {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) :
    EqBBInv ε p' (initEqBBState (m := m) ε p') := by
  have hseen : ∀ d w, w ∈ (initEqBBState (m := m) ε p').seen d →
      d = 0 ∧ w = mkEqNode ε p' [] := fun d w hw => by
    dsimp only [initEqBBState] at hw; split_ifs at hw with hd <;>
      simp only [List.mem_singleton, List.not_mem_nil] at hw; exact ⟨hd, hw⟩
  exact
    { seen_tree := fun d w hw => (hseen d w hw).2 ▸ EqTreeNode.root
      seen_depth := fun d w hw => by obtain ⟨rfl, rfl⟩ := hseen d w hw; rfl
      seen_box := fun d w hw _ => by
        rw [(hseen d w hw).2, mkEqNode_roundedProfile, geomRoundLoad_nil]; positivity
      seen_pairwise := fun d => by dsimp [initEqBBState]; split_ifs <;> simp
      seen_zero := rfl, mem_seen := fun u hu => by simp_all [initEqBBState]
      seen_sub := fun d w hw => .inl (by simp [initEqBBState, (hseen d w hw).2])
      lub_eq_makespan := by simp [initEqBBState, mkEqNode_ub]
      lub_le_ub_seen := fun d w hw => by simp [initEqBBState, (hseen d w hw).2]
      llb_spec := fun _ => ⟨mkEqNode (m := m) ε p' [], List.mem_cons_self, rfl⟩
      llb_le := fun u hu => by simp_all [initEqBBState]
      processed_eq := rfl, queue_append_expanded_nodup := List.nodup_singleton _
      expanded_children_in_seen := fun _ hw => by simp [initEqBBState] at hw }

/-- Single step `eqProfStep` preserves `EqBBInv`. -/
theorem eqProfStep_preserves_inv (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) {s : EqBBState n m} (hinv : EqBBInv ε p' s) (hne : s.queue ≠ []) :
    EqBBInv ε p' (eqProfStep strategy ε p' s) := by
  obtain ⟨v, rest, hpop, hperm, _⟩ := popEqNode_spec strategy hne
  have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
  have hv_tree := hinv.queue_tree v hv_mem
  obtain ⟨hq_nd, hexp_nd, hdisj_qe⟩ := List.nodup_append.mp hinv.queue_append_expanded_nodup
  obtain ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.mp (hperm.nodup_iff.mp hq_nd)
  have hrest_mem : ∀ u ∈ rest, u ∈ s.queue ∧ u ≠ v := fun u hu =>
    ⟨hperm.symm.subset (.tail _ hu), fun heq => hv_not_rest (heq ▸ hu)⟩
  set ch := expandEqChildren ε p' v; set lub' := (updateBestEqUB s.lub s.bestSched ch).1
  set sched' := (updateBestEqUB s.lub s.bestSched ch).2; set d := v.fixedList.length + 1
  set res := filterEqChildren ε lub' ch (s.seen d); set queue' := rest ++ res.1
  have hch_spec : ∀ c ∈ ch, EqTreeNode ε p' c ∧ c.fixedList.length = d := fun c hc => by
    cases hbr : v.branchJob? with | none => simp [ch, expandEqChildren, hbr] at hc | some j =>
      simp only [ch, expandEqChildren, hbr, List.mem_map] at hc
      obtain ⟨_, _, rfl⟩ := hc; exact ⟨.child hv_tree hbr _, rfl⟩
  have hlub'_mk := updateBestEqUB_makespan p' s.lub s.bestSched ch hinv.lub_eq_makespan
    fun c hc => by rw [(hch_spec c hc).1.eq_mkEqNode, mkEqNode_ub]
  have hlub'_le := updateBestEqUB_le_init s.lub s.bestSched ch
  obtain ⟨hs, hb, hm, hns, hnd, hpw⟩ := filterEqChildren_spec ε lub' ch (s.seen d)
    (hinv.seen_pairwise d)
  have hdisj_ra : List.Disjoint rest res.1 := fun u hr ha => hns u ha
    ((hch_spec u (hs u ha)).2 ▸ hinv.mem_seen u (List.mem_append_left _ (hrest_mem u hr).1))
  have hdisj_qe' : ∀ a ∈ queue', ∀ b ∈ v :: s.expanded, a ≠ b := by
    rintro w hq b he rfl; rcases List.mem_append.mp hq with hr | ha
    · exact (List.mem_cons.mp he).elim (fun h => hv_not_rest (h ▸ hr))
        fun hexp => hdisj_qe w (hrest_mem w hr).1 w hexp rfl
    · exact hns w ha ((hch_spec w (hs w ha)).2 ▸ hinv.mem_seen w
        ((List.mem_cons.mp he).elim (fun h => List.mem_append_left _ (h ▸ hv_mem))
          (List.mem_append_right _)))
  let s' : EqBBState n m :=
    { queue := queue', bestSched := sched', lub := lub', llb := listMinEqLB queue',
      processedNodes := s.processedNodes + 1, expanded := v :: s.expanded,
      seen := fun k => if k = d then res.2 else s.seen k }
  rw [show eqProfStep strategy ε p' s = s' by
    simp [eqProfStep, hpop, s', ch, lub', sched', d, res, queue']]
  exact
    { seen_tree := fun k w hw => by
        dsimp only [s'] at hw; split_ifs at hw
        exacts [((hm w).mp hw).elim (fun h => (hch_spec w (hs w h)).1) (hinv.seen_tree d w),
          hinv.seen_tree k w hw]
      seen_depth := fun k w hw => by
        dsimp only [s'] at hw; split_ifs at hw with hk
        exacts [hk ▸ ((hm w).mp hw).elim (fun h => (hch_spec w (hs w h)).2)
          (hinv.seen_depth d w), hinv.seen_depth k w hw]
      seen_box := fun k w hw i => by
        dsimp only [s'] at hw; split_ifs at hw
        exacts [((hm w).mp hw).elim (fun h => (hb w h).2 i) (hinv.seen_box d w · i),
          hinv.seen_box k w hw i]
      seen_pairwise := fun k => by dsimp [s']; split_ifs; exacts [hpw, hinv.seen_pairwise k]
      seen_zero := by dsimp [s']; exact hinv.seen_zero
      mem_seen := fun u hu => by
        dsimp only [s'] at hu ⊢; rcases List.mem_append.mp hu with hq | he
        · rcases List.mem_append.mp hq with hr | ha
          · have hms := hinv.mem_seen u (List.mem_append_left _ (hrest_mem u hr).1)
            split_ifs with hk; exacts [(hm u).mpr (.inr (hk ▸ hms)), hms]
          · split_ifs with hk; exacts [(hm u).mpr (.inl ha), absurd (hch_spec u (hs u ha)).2 hk]
        · have hms := hinv.mem_seen u ((List.mem_cons.mp he).elim
            (fun h => List.mem_append_left _ (h ▸ hv_mem)) (List.mem_append_right _))
          split_ifs with hk; exacts [(hm u).mpr (.inr (hk ▸ hms)), hms]
      seen_sub := fun k w hw => by
        dsimp only [s'] at hw ⊢
        have hs0 : ∀ w', w' ∈ s.seen k → w' ∈ queue' ∨ w' ∈ v :: s.expanded := fun w' hw' =>
          (hinv.seen_sub k w' hw').elim (fun hq => (List.mem_cons.mp (hperm.subset hq)).elim
            (fun h => .inr (h ▸ List.mem_cons_self)) fun hr => .inl (List.mem_append_left _ hr))
            fun he => .inr (.tail _ he)
        split_ifs at hw with hk
        · subst hk
          exact ((hm w).mp hw).elim (fun ha => .inl (List.mem_append_right _ ha)) (hs0 w)
        · exact hs0 w hw
      lub_eq_makespan := hlub'_mk
      lub_le_ub_seen := fun k w hw => by
        dsimp only [s'] at hw ⊢; split_ifs at hw
        · exact ((hm w).mp hw).elim (fun ha => updateBestEqUB_le_of_mem s.lub s.bestSched
            (hs w ha)) fun h => hlub'_le.trans (hinv.lub_le_ub_seen d w h)
        · exact hlub'_le.trans (hinv.lub_le_ub_seen k w hw)
      llb_spec := fun hq' => exists_mem_eq_listMinEqLB hq'
      llb_le := fun _ hu => listMinEqLB_le hu
      processed_eq := by dsimp [s']; rw [hinv.processed_eq]; omega
      queue_append_expanded_nodup := List.nodup_append.mpr
        ⟨hrest_nd.append hnd hdisj_ra, List.nodup_cons.mpr ⟨fun h => hdisj_qe v hv_mem v h rfl,
          hexp_nd⟩, hdisj_qe'⟩
      expanded_children_in_seen := fun w hw c hc hlt hbox => by
        dsimp only [s'] at hw ⊢; rcases List.mem_cons.mp hw with rfl | hw_old
        · split_ifs with hk
          exacts [filterEqChildren_shadow ε lub' ch (s.seen d) hc hlt hbox, absurd rfl hk]
        · obtain ⟨u, hu, heq⟩ := hinv.expanded_children_in_seen w hw_old c hc
            (hlt.trans_le hlub'_le) hbox
          refine ⟨u, ?_, heq⟩
          split_ifs with hk; exacts [(hm u).mpr (.inr (hk ▸ hu)), hu] }

private lemma runEqProfCore_inv (stopOnGap : Bool) (strategy : SelectionStrategy) (ε : ℝ)
    {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (s : EqBBState n m) (hinv : EqBBInv ε p' s) :
    EqBBInv ε p' (runEqProfCore stopOnGap strategy ε p' s) ∧
      ((runEqProfCore stopOnGap strategy ε p' s).queue = [] ∨ (stopOnGap = true ∧
        (runEqProfCore stopOnGap strategy ε p' s).lub ≤
          (1 + ε) * (runEqProfCore stopOnGap strategy ε p' s).llb)) := by
  generalize hw : eqQueueWeight m n s.queue = w
  induction w using Nat.strong_induction_on generalizing s with | ind w ih =>
    by_cases hstop : s.queue = [] ∨ (stopOnGap = true ∧ s.lub ≤ (1 + ε) * s.llb)
    · rw [runEqProfCore]; split_ifs with hrun; exacts [absurd hstop hrun.2, ⟨hinv, hstop⟩]
    · obtain ⟨hne, hgap⟩ := not_or.mp hstop
      have hstep : runEqProfCore stopOnGap strategy ε p' s =
          runEqProfCore stopOnGap strategy ε p' (eqProfStep strategy ε p' s) := by
        rw [runEqProfCore]; split_ifs with hrun
        exacts [rfl, absurd ⟨hinv.queue_tree, not_or.mpr ⟨hne, hgap⟩⟩ hrun]
      rw [hstep]
      exact ih _ (hw ▸ queueWeight_eqProfStep_lt strategy ε p' s hne hinv.queue_tree) _
        (eqProfStep_preserves_inv strategy ε p' hinv hne) rfl

/-- Stopping lemma for `runEqProfLoop`. -/
theorem runEqProfLoop_stop_of_done (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) {s : EqBBState n m} (hstop : s.queue = [] ∨ s.lub ≤ (1 + ε) * s.llb) :
    runEqProfLoop strategy ε p' s = s := by
  rw [runEqProfLoop, runEqProfCore]; split_ifs with hrun
  exacts [absurd (hstop.elim Or.inl fun h => Or.inr ⟨rfl, h⟩) hrun.2, rfl]

/-- `runEqProfLoop` preserves `EqBBInv` and terminates in a done state. -/
theorem runEqProfLoop_inv (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) (hinv : EqBBInv ε p' s) :
    EqBBInv ε p' (runEqProfLoop strategy ε p' s) ∧
      ((runEqProfLoop strategy ε p' s).queue = [] ∨
        (runEqProfLoop strategy ε p' s).lub ≤ (1 + ε) * (runEqProfLoop strategy ε p' s).llb) :=
  let ⟨hi, hd⟩ := runEqProfCore_inv true strategy ε p' s hinv
  ⟨hi, hd.elim Or.inl fun h => Or.inr h.2⟩

/-- `runEqProfUnstopped` preserves `EqBBInv` and terminates with an empty queue. -/
theorem runEqProfUnstopped_inv (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) (s : EqBBState n m) (hinv : EqBBInv ε p' s) :
    EqBBInv ε p' (runEqProfUnstopped strategy ε p' s) ∧
      (runEqProfUnstopped strategy ε p' s).queue = [] :=
  let ⟨hi, hd⟩ := runEqProfCore_inv false strategy ε p' s hinv
  ⟨hi, hd.elim id fun h => by simp at h⟩

/-- One-step unfolding of `runEqProfUnstopped` on a nonempty valid queue. -/
theorem runEqProfUnstopped_step (strategy : SelectionStrategy) (ε : ℝ) {n m : ℕ} [NeZero m]
    (p' : Fin n → ℝ) {s : EqBBState n m} (htree : ∀ u ∈ s.queue, EqTreeNode ε p' u)
    (hne : s.queue ≠ []) :
    runEqProfUnstopped strategy ε p' s =
      runEqProfUnstopped strategy ε p' (eqProfStep strategy ε p' s) := by
  rw [runEqProfUnstopped, runEqProfCore]
  split_ifs with hrun
  · rfl
  · exact absurd ⟨htree, not_or.mpr ⟨hne, by simp⟩⟩ hrun

/-- If every queued node has depth at least `d`, `runEqProfUnstopped` never modifies `seen d`. -/
theorem runEqProfUnstopped_seen_eq_of_queue_depth_ge (strategy : SelectionStrategy) (ε : ℝ)
    {n m : ℕ} [NeZero m] (p' : Fin n → ℝ) (d : ℕ) (s : EqBBState n m) (hinv : EqBBInv ε p' s)
    (hge : ∀ u ∈ s.queue, d ≤ u.fixedList.length) :
    (runEqProfUnstopped strategy ε p' s).seen d = s.seen d := by
  generalize hw : eqQueueWeight m n s.queue = w
  induction w using Nat.strong_induction_on generalizing s with | ind w ih =>
    by_cases hq : s.queue = []
    · rw [runEqProfUnstopped, runEqProfCore]; split_ifs with hrun
      · exact absurd (Or.inl hq) hrun.2
      · rfl
    · rw [runEqProfUnstopped_step strategy ε p' hinv.queue_tree hq]
      obtain ⟨v, rest, hpop, hperm, _⟩ := popEqNode_spec strategy hq
      have hv_ge : d ≤ v.fixedList.length := hge v (hperm.symm.subset List.mem_cons_self)
      have hne_d : d ≠ v.fixedList.length + 1 := by omega
      have hseen_eq : (eqProfStep strategy ε p' s).seen d = s.seen d := by
        simp [eqProfStep, hpop, hne_d]
      have hge' : ∀ u ∈ (eqProfStep strategy ε p' s).queue, d ≤ u.fixedList.length := by
        intro u hu
        simp only [eqProfStep, hpop] at hu
        rcases List.mem_append.mp hu with hr | ha
        · exact hge u (hperm.symm.subset (List.mem_cons_of_mem _ hr))
        · have hc := (filterEqChildren_spec ε _ _ _ (hinv.seen_pairwise _)).1 u ha
          cases hbr : v.branchJob? with
          | none => rw [expandEqChildren, hbr] at hc; simp at hc
          | some jStar =>
            rw [expandEqChildren, hbr] at hc
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
            rw [mkEqNode_fixedList, List.length_cons]; omega
      rw [ih _ (hw ▸ queueWeight_eqProfStep_lt strategy ε p' s hq hinv.queue_tree)
        (eqProfStep strategy ε p' s) (eqProfStep_preserves_inv strategy ε p' hinv hq) hge' rfl,
        hseen_eq]

end Papers.arxiv_2504_15885
