/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Problem
public import Papers.arxiv_2503_03509.Planner
public import Papers.arxiv_2503_03509.Geometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Multi-Modal RRT* Planner and Cost-Aware Geometric Lemmas

This module formalizes:
- `CostSeminorm`: Lipschitz seminorm cost functions on `Q`, instantiated to the paper's
  regularized makespan + sum-of-lengths cost `paperCostSeminorm` (Eq. (2) of `arXiv:2503.03509v3`).
- `ValidPathCost`: valid collision-free multi-modal paths carrying exact cumulative cost.
- `RRTStarState`, `rrtStarStep` (`ChooseParent` + `Rewire` + zero-cost mode transitions),
  cost monotonicity, and soundness (`validStarState_rrtStarStep`, `solvedWithin_sound`).
- Cost-aware ball and mode-transition advancement lemmas (`rrtStarStep_advances_ball`,
  `rrtStarStep_advances_transition`).
- `locallyInformedSet` (Eq. (3)) and a concrete counterexample
  (`locallyInformedSet_excludes_better_goal`) showing that anchoring Eq. (3) to a single
  incumbent terminal configuration `q_N` can exclude a strictly cheaper valid goal configuration
  when the goal set is not a singleton.
-/

open scoped BigOperators

namespace Papers.arxiv_2503_03509

public section

/-- A seminorm cost function on `Q`, Lipschitz with respect to the norm of `Q`.
Covers the paper's regularized makespan + sum-of-lengths cost (Eq. (2) of `arXiv:2503.03509v3`). -/
structure CostSeminorm (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  /-- Cost seminorm value on a displacement vector. -/
  normC : Q → ℝ
  /-- Nonnegativity of `normC`. -/
  nonneg : ∀ v, 0 ≤ normC v
  /-- `normC 0 = 0`. -/
  zero : normC 0 = 0
  /-- Symmetry `normC (-v) = normC v`. -/
  neg : ∀ v, normC (-v) = normC v
  /-- Subadditivity `normC (u + v) ≤ normC u + normC v`. -/
  add_le : ∀ u v, normC (u + v) ≤ normC u + normC v
  /-- Positive homogeneity for nonnegative scalars. -/
  smul_nonneg : ∀ {a : ℝ}, 0 ≤ a → ∀ v, normC (a • v) = a * normC v
  /-- Lipschitz constant relative to the norm on `Q`. -/
  lip : ℝ
  /-- Positivity of the Lipschitz constant. -/
  hlip_pos : 0 < lip
  /-- Lipschitz bound `normC v ≤ lip * ‖v‖`. -/
  hlip : ∀ v, normC v ≤ lip * ‖v‖

/-- Edge cost `c(q₁, q₂) = normC (q₂ - q₁)`. -/
@[expose] def CostSeminorm.dist {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q₁ q₂ : Q) : ℝ :=
  cost.normC (q₂ - q₁)

/-- Edge cost is nonnegative. -/
lemma CostSeminorm.dist_nonneg {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q₁ q₂ : Q) : 0 ≤ cost.dist q₁ q₂ :=
  cost.nonneg _

/-- Self edge cost is zero. -/
lemma CostSeminorm.dist_self {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q : Q) : cost.dist q q = 0 := by
  simp [CostSeminorm.dist, cost.zero]

/-- Symmetry of edge cost. -/
lemma CostSeminorm.dist_symm {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q₁ q₂ : Q) : cost.dist q₁ q₂ = cost.dist q₂ q₁ := by
  unfold CostSeminorm.dist
  rw [← neg_sub q₁ q₂, cost.neg]

/-- Triangle inequality for edge cost. -/
lemma CostSeminorm.dist_triangle {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q₁ q₂ q₃ : Q) :
    cost.dist q₁ q₃ ≤ cost.dist q₁ q₂ + cost.dist q₂ q₃ := by
  unfold CostSeminorm.dist
  have h : q₃ - q₁ = (q₂ - q₁) + (q₃ - q₂) := by abel
  rw [h]
  exact cost.add_le _ _

/-- Lipschitz upper bound on edge cost. -/
lemma CostSeminorm.dist_le_lip {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q₁ q₂ : Q) :
    cost.dist q₁ q₂ ≤ cost.lip * ‖q₂ - q₁‖ :=
  cost.hlip _

/-- Subdividing a straight-line segment into `m > 0` equal subsegments preserves
the exact total cost under any `CostSeminorm`. -/
lemma CostSeminorm.subdiv_sum {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (a b : Q) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.range m,
      cost.dist (a + ((i : ℝ) / (m : ℝ)) • (b - a))
                (a + (((i + 1 : ℕ) : ℝ) / (m : ℝ)) • (b - a)) =
      cost.dist a b := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hterm : ∀ i : ℕ,
      cost.dist (a + ((i : ℝ) / (m : ℝ)) • (b - a))
                (a + (((i + 1 : ℕ) : ℝ) / (m : ℝ)) • (b - a)) =
      (1 / (m : ℝ)) * cost.dist a b := by
    intro i
    unfold CostSeminorm.dist
    have hdiff : (a + (((i + 1 : ℕ) : ℝ) / (m : ℝ)) • (b - a)) -
        (a + ((i : ℝ) / (m : ℝ)) • (b - a)) = (1 / (m : ℝ)) • (b - a) := by
      have hsub : (((i + 1 : ℕ) : ℝ) / (m : ℝ)) - ((i : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by
        push_cast; ring
      rw [← hsub, sub_smul]
      abel
    rw [hdiff]
    exact cost.smul_nonneg (by positivity) (b - a)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hm_pos.ne']

/-- Exact instantiation of the paper's cost function (Eq. (2) of `arXiv:2503.03509v3`):
`c(q₁, q₂) = (1 - w) * max_r ‖q₁^r - q₂^r‖ + w * ∑_r ‖q₁^r - q₂^r‖`
on `∀ r : Fin N, Qr r` for any `w ∈ [0, 1]`. -/
@[expose] noncomputable def paperCostSeminorm {N : ℕ} (Qr : Fin N → Type*)
    [∀ r, NormedAddCommGroup (Qr r)] [∀ r, NormedSpace ℝ (Qr r)]
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    CostSeminorm (∀ r : Fin N, Qr r) where
  normC v := (1 - w) * ‖v‖ + w * ∑ r : Fin N, ‖v r‖
  nonneg v := by
    have h1 : 0 ≤ (1 - w) * ‖v‖ := mul_nonneg (sub_nonneg.mpr hw1) (norm_nonneg v)
    have h2 : 0 ≤ w * ∑ r : Fin N, ‖v r‖ :=
      mul_nonneg hw0 (Finset.sum_nonneg (fun r _ => norm_nonneg (v r)))
    linarith
  zero := by simp
  neg v := by simp
  add_le u v := by
    have h1 : (1 - w) * ‖u + v‖ ≤ (1 - w) * (‖u‖ + ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le u v) (sub_nonneg.mpr hw1)
    have h2 : ∑ r : Fin N, ‖(u + v) r‖ ≤ (∑ r : Fin N, ‖u r‖) + ∑ r : Fin N, ‖v r‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun r _ => norm_add_le (u r) (v r))
    have h3 : w * ∑ r : Fin N, ‖(u + v) r‖ ≤
        w * ((∑ r : Fin N, ‖u r‖) + ∑ r : Fin N, ‖v r‖) :=
      mul_le_mul_of_nonneg_left h2 hw0
    linarith
  smul_nonneg := by
    intro a ha v
    have hnorm : ‖a • v‖ = a * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha]
    have hsum : ∑ r : Fin N, ‖(a • v) r‖ = a * ∑ r : Fin N, ‖v r‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp [norm_smul, Real.norm_of_nonneg ha]
    rw [hnorm, hsum]
    ring
  lip := (1 - w) + w * (N : ℝ) + 1
  hlip_pos := by
    have : (0 : ℝ) ≤ w * (N : ℝ) := mul_nonneg hw0 (Nat.cast_nonneg N)
    linarith
  hlip v := by
    have hsum : ∑ r : Fin N, ‖v r‖ ≤ (N : ℝ) * ‖v‖ := by
      calc
        ∑ r : Fin N, ‖v r‖ ≤ ∑ _r : Fin N, ‖v‖ :=
          Finset.sum_le_sum (fun r _ => norm_le_pi_norm v r)
        _ = (N : ℝ) * ‖v‖ := by simp
    have hmul : w * ∑ r : Fin N, ‖v r‖ ≤ w * ((N : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hsum hw0
    have hnn : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith

/-- Locally informed sampling set `Q_lis(q_i, q_j)` from Eq. (3) of `arXiv:2503.03509v3`:
configurations `q` satisfying `c(q_i, q) + c(q, q_j) ≤ budget`. -/
@[expose] def locallyInformedSet {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (q₁ q₂ : Q) (budget : ℝ) : Set Q :=
  { q | cost.dist q₁ q + cost.dist q q₂ ≤ budget }

/-- Non-singleton goal counterexample to Eq. (3): on two 1D robots with makespan cost (`w = 0`),
starting at `(0, 0)` with an incumbent path ending at `q_N = (1, 10)` of cost `10.5`, the strictly
better goal configuration `q' = (1, -1)` (cost `1.5` from `(0, 0)`) lies outside
`locallyInformedSet cost (0, 0) (1, 10) 10.5`. Thus pure locally informed sampling anchored on a
single incumbent terminal configuration is not guaranteed to cover all optimal goal configurations
unless mixed with global sampling over the full goal set. -/
theorem locallyInformedSet_excludes_better_goal :
    let cost := paperCostSeminorm (fun _ : Fin 2 => ℝ) 0 (le_refl 0) zero_le_one
    let qStart : Fin 2 → ℝ := ![0, 0]
    let qIncGoal : Fin 2 → ℝ := ![1, 10]
    let qOptGoal : Fin 2 → ℝ := ![1, -1]
    cost.dist qStart qOptGoal < 10.5 ∧
    qOptGoal ∉ locallyInformedSet cost qStart qIncGoal 10.5 := by
  dsimp only [locallyInformedSet, Set.mem_ofPred_eq, CostSeminorm.dist, paperCostSeminorm]
  have h1 : ‖(![1, -1] : Fin 2 → ℝ) - ![0, 0]‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> norm_num
    · have := norm_le_pi_norm ((![1, -1] : Fin 2 → ℝ) - ![0, 0]) (0 : Fin 2)
      simpa using this
  have h2 : ‖(![1, 10] : Fin 2 → ℝ) - ![1, -1]‖ = 11 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> norm_num
    · let v : Fin 2 → ℝ := ![1, 10] - ![1, -1]
      have hle : ‖v (1 : Fin 2)‖ ≤ ‖v‖ := norm_le_pi_norm v (1 : Fin 2)
      have hval : ‖v (1 : Fin 2)‖ = 11 := by simp [v]; norm_num
      linarith
  rw [h1, h2]
  constructor <;> norm_num

/-- Valid collision-free multi-modal path carrying its exact cumulative cost `C`. -/
inductive ValidPathCost {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) (cost : CostSeminorm Q) : Q → M → ℝ → Prop
  | start : ValidPathCost P cost P.qStart P.mStart 0
  | move {q₁ q₂ : Q} {m : M} {C : ℝ} :
      ValidPathCost P cost q₁ m C →
      SegmentFree (P.free m) q₁ q₂ →
      ValidPathCost P cost q₂ m (C + cost.dist q₁ q₂)
  | transition {q : Q} {m m' : M} {C : ℝ} :
      ValidPathCost P cost q m C →
      m' ∈ P.nextModes m q →
      ValidPathCost P cost q m' C

/-- Forgetting cost from a `ValidPathCost` yields a `ValidPath`. -/
lemma ValidPathCost.toValidPath {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {P : MRMGProblem Q M} {cost : CostSeminorm Q} {q : Q} {m : M} {C : ℝ}
    (h : ValidPathCost P cost q m C) : ValidPath P q m := by
  induction h with
  | start => exact ValidPath.start
  | move _ hseg ih => exact ValidPath.move ih hseg
  | transition _ hm' ih => exact ValidPath.transition ih hm'

/-- State of Multi-Modal RRT*: the base RRT state plus a cost-to-come map `costMap`
assigning each vertex `(q, m) ∈ base.nodes` the cost of its current tree path. -/
structure RRTStarState (Q M : Type*) where
  /-- Underlying tree vertices and mode bookkeeping. -/
  base : RRTState Q M
  /-- Current cost-to-come assigned to each tree vertex. -/
  costMap : Q × M → ℝ

/-- Initial RRT* state with `(qStart, mStart)` at cost `0`. -/
@[expose] def initStarState {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) : RRTStarState Q M where
  base := initState P
  costMap := fun _ => 0

/-- Soundness and bookkeeping invariant for Multi-Modal RRT*. -/
structure ValidStarState {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (cost : CostSeminorm Q) (s : RRTStarState Q M) : Prop where
  /-- The underlying base RRT state is valid. -/
  hBase : ValidState P s.base
  /-- Every tree vertex has a valid multi-modal path witnessing its recorded cost. -/
  hCostValid : ∀ x ∈ s.base.nodes, ValidPathCost P cost x.1 x.2 (s.costMap x)

/-- Predicate stating that RRT* has found a terminal vertex of cost at most `budget`. -/
@[expose] def solvedWithin {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) (budget : ℝ) (s : RRTStarState Q M) : Prop :=
  ∃ x ∈ s.base.nodes, x.2 ∈ P.terminalModes ∧ s.costMap x ≤ budget

/-- Soundness of RRT* solution cost: if a valid RRT* state satisfies `solvedWithin P budget s`,
there exists a genuine collision-free multi-modal path to a terminal mode of cost `≤ budget`. -/
theorem solvedWithin_sound {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {budget : ℝ} {s : RRTStarState Q M}
    (hs : ValidStarState P cost s) (hsol : solvedWithin P budget s) :
    ∃ q m C, m ∈ P.terminalModes ∧ C ≤ budget ∧ ValidPathCost P cost q m C := by
  rcases hsol with ⟨⟨q, m⟩, hxMem, hTerm, hCost⟩
  exact ⟨q, m, s.costMap (q, m), hTerm, hCost, hs.hCostValid (q, m) hxMem⟩

/-- Choose the lowest-cost collision-free parent among a nonempty finite candidate set. -/
@[expose] noncomputable def chooseParent {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (s : RRTStarState Q M)
    (m : M) (qNew : Q) (cands : Finset Q) (hcands : cands.Nonempty) : Q :=
  Classical.choose
    (Finset.exists_min_image cands (fun v => s.costMap (v, m) + cost.dist v qNew) hcands)

/-- The chosen parent belongs to the candidate set `cands`. -/
lemma chooseParent_mem {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (s : RRTStarState Q M)
    (m : M) (qNew : Q) (cands : Finset Q) (hcands : cands.Nonempty) :
    chooseParent cost s m qNew cands hcands ∈ cands :=
  (Classical.choose_spec (Finset.exists_min_image cands
    (fun v => s.costMap (v, m) + cost.dist v qNew) hcands)).1

/-- The chosen parent minimizes total path cost to `qNew` over `cands`. -/
lemma chooseParent_le {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (cost : CostSeminorm Q) (s : RRTStarState Q M)
    (m : M) (qNew : Q) (cands : Finset Q) (hcands : cands.Nonempty)
    {v : Q} (hv : v ∈ cands) :
    s.costMap (chooseParent cost s m qNew cands hcands, m) +
      cost.dist (chooseParent cost s m qNew cands hcands) qNew ≤
    s.costMap (v, m) + cost.dist v qNew :=
  (Classical.choose_spec (Finset.exists_min_image cands
    (fun v => s.costMap (v, m) + cost.dist v qNew) hcands)).2 v hv

section RRTStarStep

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [DecidableEq Q] [DecidableEq M]

open Classical in
/-- One deterministic Multi-Modal RRT* step (nearest neighbor + steer + `ChooseParent`
within `rRewire` + `Rewire` of nearby vertices within `rRewire` + zero-cost mode transitions). -/
@[expose] noncomputable def rrtStarStep (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (η rRewire : ℝ) (s : RRTStarState Q M) (m : M) (qRand : Q) : RRTStarState Q M :=
  if hV : (modeNodes s.base m).Nonempty then
    if _hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand) then
      let vNear := nearestNeighbor (modeNodes s.base m) hV qRand
      let qNew := steer η vNear qRand
      let cands : Finset Q :=
        insert vNear ((modeNodes s.base m).filter
          (fun v => ‖v - qNew‖ ≤ rRewire ∧ SegmentFree (P.free m) v qNew))
      let hcands : cands.Nonempty := Finset.insert_nonempty vNear _
      let vBest := chooseParent cost s m qNew cands hcands
      let cBest := s.costMap (vBest, m) + cost.dist vBest qNew
      let cNew := if (qNew, m) ∈ s.base.nodes then min (s.costMap (qNew, m)) cBest else cBest
      let next := P.nextModes m qNew
      let newBase := rrtStep P η s.base m qRand
      let newCost : Q × M → ℝ := fun x =>
        if x = (qNew, m) then cNew
        else if x.1 = qNew ∧ x.2 ∈ next then
          if x ∈ s.base.nodes then min (s.costMap x) cNew else cNew
        else if x.2 = m ∧ x ∈ s.base.nodes ∧ ‖qNew - x.1‖ ≤ rRewire ∧
            SegmentFree (P.free m) qNew x.1 then
          min (s.costMap x) (cNew + cost.dist qNew x.1)
        else s.costMap x
      { base := newBase, costMap := newCost }
    else s
  else s

/-- The base RRT state after `rrtStarStep` agrees with `rrtStep`. -/
lemma rrtStarStep_base (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (η rRewire : ℝ) (s : RRTStarState Q M) (m : M) (qRand : Q) :
    (rrtStarStep P cost η rRewire s m qRand).base = rrtStep P η s.base m qRand := by
  unfold rrtStarStep
  by_cases hV : (modeNodes s.base m).Nonempty
  · simp only [hV, ↓reduceDIte]
    by_cases hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand)
    · simp only [hFree, ↓reduceDIte]
    · simp only [hFree, ↓reduceDIte]
      unfold rrtStep
      simp only [hV, hFree, ↓reduceDIte]
  · simp only [hV, ↓reduceDIte]
    unfold rrtStep
    simp only [hV, ↓reduceDIte]

/-- The initial RRT* state satisfies `ValidStarState`. -/
lemma validStarState_init (P : MRMGProblem Q M) (cost : CostSeminorm Q) :
    ValidStarState P cost (initStarState P) where
  hBase := validState_init P
  hCostValid := by
    intro x hx
    simp only [initStarState, initState, Finset.mem_singleton] at hx
    subst hx
    exact ValidPathCost.start

/-- Monotonicity of costs: `rrtStarStep` never increases the cost of any existing vertex. -/
lemma rrtStarStep_cost_le (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (η rRewire : ℝ) (s : RRTStarState Q M) (m : M) (qRand : Q)
    {x : Q × M} (hx : x ∈ s.base.nodes) :
    (rrtStarStep P cost η rRewire s m qRand).costMap x ≤ s.costMap x := by
  unfold rrtStarStep
  by_cases hV : (modeNodes s.base m).Nonempty
  · simp only [hV, ↓reduceDIte]
    by_cases hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand)
    · simp only [hFree, ↓reduceDIte]
      by_cases h1 : x = (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand, m)
      · simp only [h1, ↓reduceIte]
        rw [h1] at hx
        simp only [hx, ↓reduceIte, min_le_left]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : x.1 = steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand ∧
            x.2 ∈ P.nextModes m (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand)
        · simp only [h2, and_self, hx, ↓reduceIte, min_le_left]
        · simp only [h2, ↓reduceIte]
          by_cases h4 : x.2 = m ∧ x ∈ s.base.nodes ∧
              ‖steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand - x.1‖ ≤ rRewire ∧
              SegmentFree (P.free m)
                (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand) x.1
          · simp only [h4, and_self, ↓reduceIte, min_le_left]
          · simp only [h4, ↓reduceIte, le_refl]
    · simp only [hFree, ↓reduceDIte, le_refl]
  · simp only [hV, ↓reduceDIte, le_refl]

/-- `solvedWithin` is preserved by `rrtStarStep`. -/
lemma solvedWithin_mono_rrtStarStep (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (η rRewire budget : ℝ) {s : RRTStarState Q M} (m : M) (qRand : Q)
    (hsol : solvedWithin P budget s) :
    solvedWithin P budget (rrtStarStep P cost η rRewire s m qRand) := by
  rcases hsol with ⟨x, hxMem, hTerm, hCost⟩
  refine ⟨x, ?_, hTerm, le_trans (rrtStarStep_cost_le P cost η rRewire s m qRand hxMem) hCost⟩
  rw [rrtStarStep_base]
  exact nodes_subset_rrtStep P η s.base m qRand hxMem

/-- `rrtStarStep` preserves `ValidStarState` (exact soundness of paths and costs,
including both `ChooseParent` and `Rewire`). -/
lemma validStarState_rrtStarStep {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    (η rRewire : ℝ) {s : RRTStarState Q M} (m : M) (qRand : Q)
    (hs : ValidStarState P cost s) :
    ValidStarState P cost (rrtStarStep P cost η rRewire s m qRand) := by
  classical
  refine ⟨by rw [rrtStarStep_base]; exact validState_rrtStep η m qRand hs.hBase, ?_⟩
  unfold rrtStarStep
  by_cases hV : (modeNodes s.base m).Nonempty
  · simp only [hV, ↓reduceDIte]
    by_cases hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand)
    · simp only [hFree, ↓reduceDIte]
      set vNear := nearestNeighbor (modeNodes s.base m) hV qRand
      set qNew := steer η vNear qRand
      set cands : Finset Q :=
        insert vNear ((modeNodes s.base m).filter
          (fun v => ‖v - qNew‖ ≤ rRewire ∧ SegmentFree (P.free m) v qNew))
      have hcands : cands.Nonempty := Finset.insert_nonempty vNear _
      set vBest := chooseParent cost s m qNew cands hcands
      set cBest := s.costMap (vBest, m) + cost.dist vBest qNew
      set cNew := if (qNew, m) ∈ s.base.nodes then min (s.costMap (qNew, m)) cBest else cBest
      have hvBestMem : vBest ∈ cands := chooseParent_mem cost s m qNew cands hcands
      have hvBest_props : (vBest, m) ∈ s.base.nodes ∧ SegmentFree (P.free m) vBest qNew := by
        simp only [cands, Finset.mem_insert, Finset.mem_filter] at hvBestMem
        rcases hvBestMem with heq | ⟨hvMode, _, hvSeg⟩
        · rw [heq]
          exact ⟨mem_modeNodes_iff.mp (nearestNeighbor_mem (modeNodes s.base m) hV qRand), hFree⟩
        · exact ⟨mem_modeNodes_iff.mp hvMode, hvSeg⟩
      have hcBest_valid : ValidPathCost P cost qNew m cBest :=
        ValidPathCost.move (hs.hCostValid (vBest, m) hvBest_props.1) hvBest_props.2
      have hcNew_valid : ValidPathCost P cost qNew m cNew := by
        dsimp only [cNew]
        by_cases hqMem : (qNew, m) ∈ s.base.nodes
        · simp only [hqMem, ↓reduceIte]
          by_cases hle : s.costMap (qNew, m) ≤ cBest
          · rw [min_eq_left hle]; exact hs.hCostValid (qNew, m) hqMem
          · rw [min_eq_right (le_of_not_ge hle)]; exact hcBest_valid
        · simp only [hqMem, ↓reduceIte]; exact hcBest_valid
      intro x hx
      split_ifs with h1 h2 h3 h4
      · subst h1; exact hcNew_valid
      · rcases h2 with ⟨hx1, hx2⟩
        by_cases hle : s.costMap x ≤ cNew
        · rw [min_eq_left hle]; exact hs.hCostValid x h3
        · rw [min_eq_right (le_of_not_ge hle)]
          rw [hx1]
          exact ValidPathCost.transition hcNew_valid hx2
      · rcases h2 with ⟨hx1, hx2⟩
        rw [hx1]
        exact ValidPathCost.transition hcNew_valid hx2
      · rcases h4 with ⟨hx2, hxOld, _, hxSeg⟩
        by_cases hle : s.costMap x ≤ cNew + cost.dist qNew x.1
        · rw [min_eq_left hle]; exact hs.hCostValid x hxOld
        · rw [min_eq_right (le_of_not_ge hle), hx2]
          exact ValidPathCost.move hcNew_valid hxSeg
      · have hxOld : x ∈ s.base.nodes := by
          unfold rrtStep at hx
          simp only [hV, ↓reduceDIte] at hx
          have hFree' : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
              (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand) := hFree
          simp only [hFree', ↓reduceDIte, Finset.mem_union, Finset.mem_insert,
            Finset.mem_image] at hx
          rcases hx with (rfl | hxOld) | ⟨m', hm', rfl⟩
          · exact absurd rfl h1
          · exact hxOld
          · exact absurd ⟨rfl, hm'⟩ h2
        exact hs.hCostValid x hxOld
    · simp only [hFree, ↓reduceDIte]; exact hs.hCostValid
  · simp only [hV, ↓reduceDIte]; exact hs.hCostValid

/-- Cost-aware ball-advancement lemma for Multi-Modal RRT*:
if `(v, m) ∈ s.base.nodes` lies in `B(x₁, ρ)` with `s.costMap (v, m) ≤ B`,
`‖x₂ - x₁‖ ≤ ℓ`, `ℓ + 2ρ ≤ η`, `ℓ + 2ρ ≤ rRewire`, `ℓ + 3ρ ≤ δ`, and
`B(x₂, δ) ⊆ P.free m`, then any sample `qRand ∈ B(x₂, ρ)` is added to `nodes`
with cost at most `B + cost.dist x₁ x₂ + 2 * cost.lip * ρ`. -/
lemma rrtStarStep_advances_ball {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {η rRewire δ ℓ ρ B : ℝ} (hρ : 0 < ρ)
    (hη : ℓ + 2 * ρ ≤ η) (hrew : ℓ + 2 * ρ ≤ rRewire) (hδ : ℓ + 3 * ρ ≤ δ)
    {s : RRTStarState Q M} {m : M} {x₁ x₂ v qRand : Q}
    (hvMem : (v, m) ∈ s.base.nodes)
    (hvBall : v ∈ Metric.ball x₁ ρ)
    (hvCost : s.costMap (v, m) ≤ B)
    (hdist : ‖x₂ - x₁‖ ≤ ℓ)
    (hfree : Metric.ball x₂ δ ⊆ P.free m)
    (hqRand : qRand ∈ Metric.ball x₂ ρ) :
    (qRand, m) ∈ (rrtStarStep P cost η rRewire s m qRand).base.nodes ∧
    (rrtStarStep P cost η rRewire s m qRand).costMap (qRand, m) ≤
      B + cost.dist x₁ x₂ + 2 * cost.lip * ρ := by
  classical
  have hV : (modeNodes s.base m).Nonempty := ⟨v, mem_modeNodes_iff.mpr hvMem⟩
  set vNear := nearestNeighbor (modeNodes s.base m) hV qRand
  have hvBall' : ‖v - x₁‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hvBall
  have hqRand' : ‖qRand - x₂‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hqRand
  have hv_qRand : ‖v - qRand‖ < ℓ + 2 * ρ := by
    have hEq : v - qRand = (v - x₁) + (x₁ - x₂) + (x₂ - qRand) := by abel
    rw [hEq]
    calc
      ‖(v - x₁) + (x₁ - x₂) + (x₂ - qRand)‖
          ≤ ‖(v - x₁) + (x₁ - x₂)‖ + ‖x₂ - qRand‖ := norm_add_le _ _
      _ ≤ ‖v - x₁‖ + ‖x₁ - x₂‖ + ‖x₂ - qRand‖ := by gcongr; exact norm_add_le _ _
      _ = ‖v - x₁‖ + ‖x₂ - x₁‖ + ‖qRand - x₂‖ := by
        rw [norm_sub_rev x₁ x₂, norm_sub_rev x₂ qRand]
      _ < ρ + ℓ + ρ := by linarith
      _ = ℓ + 2 * ρ := by ring
  have hnear_qRand : ‖vNear - qRand‖ < ℓ + 2 * ρ :=
    lt_of_le_of_lt (nearestNeighbor_le (modeNodes s.base m) hV qRand (mem_modeNodes_iff.mpr hvMem))
      hv_qRand
  have hsteer : steer η vNear qRand = qRand := by
    apply steer_eq_self_of_norm_le
    rw [norm_sub_rev]; linarith
  have hqRand_ball : qRand ∈ Metric.ball x₂ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hℓ0 : 0 ≤ ℓ := le_trans (norm_nonneg _) hdist
    linarith
  have hvNear_ball : vNear ∈ Metric.ball x₂ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hEq : vNear - x₂ = (vNear - qRand) + (qRand - x₂) := by abel
    rw [hEq]
    calc
      ‖(vNear - qRand) + (qRand - x₂)‖ ≤ ‖vNear - qRand‖ + ‖qRand - x₂‖ := norm_add_le _ _
      _ < (ℓ + 2 * ρ) + ρ := by linarith
      _ ≤ δ := by linarith
  have hv_ball : v ∈ Metric.ball x₂ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hEq : v - x₂ = (v - x₁) + (x₁ - x₂) := by abel
    rw [hEq]
    calc
      ‖(v - x₁) + (x₁ - x₂)‖ ≤ ‖v - x₁‖ + ‖x₁ - x₂‖ := norm_add_le _ _
      _ = ‖v - x₁‖ + ‖x₂ - x₁‖ := by rw [norm_sub_rev x₁ x₂]
      _ < ρ + ℓ := by linarith
      _ ≤ δ := by linarith
  have hFreeNear : SegmentFree (P.free m) vNear (steer η vNear qRand) := by
    rw [hsteer]
    exact segmentFree_of_ball hvNear_ball hqRand_ball hfree
  have hFreeV : SegmentFree (P.free m) v qRand :=
    segmentFree_of_ball hv_ball hqRand_ball hfree
  have hv_cands : v ∈ insert vNear ((modeNodes s.base m).filter
      (fun u => ‖u - qRand‖ ≤ rRewire ∧ SegmentFree (P.free m) u qRand)) := by
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter]
    exact ⟨mem_modeNodes_iff.mpr hvMem, by linarith, hFreeV⟩
  have hcost_vq : cost.dist v qRand ≤ cost.dist x₁ x₂ + 2 * cost.lip * ρ := by
    have h1 : cost.dist v x₁ ≤ cost.lip * ρ := by
      have := cost.dist_le_lip v x₁
      rw [norm_sub_rev] at this
      have hmul : cost.lip * ‖v - x₁‖ ≤ cost.lip * ρ :=
        mul_le_mul_of_nonneg_left hvBall'.le cost.hlip_pos.le
      linarith
    have h2 : cost.dist x₂ qRand ≤ cost.lip * ρ := by
      have := cost.dist_le_lip x₂ qRand
      have hmul : cost.lip * ‖qRand - x₂‖ ≤ cost.lip * ρ :=
        mul_le_mul_of_nonneg_left hqRand'.le cost.hlip_pos.le
      linarith
    have htri1 := cost.dist_triangle v x₂ qRand
    have htri2 := cost.dist_triangle v x₁ x₂
    linarith
  constructor
  · rw [rrtStarStep_base]
    unfold rrtStep
    simp only [hV, ↓reduceDIte]
    have hseg' : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand) := hFreeNear
    simp only [hseg', ↓reduceDIte]
    rw [hsteer]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · unfold rrtStarStep
    simp only [hV, ↓reduceDIte]
    have hseg' : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand) := hFreeNear
    simp only [hseg', ↓reduceDIte]
    have hsteer' : steer η (nearestNeighbor (modeNodes s.base m) hV qRand) qRand = qRand := hsteer
    simp only [hsteer', ↓reduceIte]
    set cands := insert vNear ((modeNodes s.base m).filter
      (fun u => ‖u - qRand‖ ≤ rRewire ∧ SegmentFree (P.free m) u qRand))
    have hcands : cands.Nonempty := Finset.insert_nonempty vNear _
    have hbest_le : s.costMap (chooseParent cost s m qRand cands hcands, m) +
        cost.dist (chooseParent cost s m qRand cands hcands) qRand ≤
        s.costMap (v, m) + cost.dist v qRand :=
      chooseParent_le cost s m qRand cands hcands hv_cands
    have hbound : s.costMap (chooseParent cost s m qRand cands hcands, m) +
        cost.dist (chooseParent cost s m qRand cands hcands) qRand ≤
        B + cost.dist x₁ x₂ + 2 * cost.lip * ρ := by linarith
    split_ifs
    · exact le_trans (min_le_right _ _) hbound
    · exact hbound

/-- Cost-aware mode-transition advancement lemma for Multi-Modal RRT*:
if `(v, m) ∈ s.base.nodes` lies in `B(xEnd, ρ)` with `s.costMap (v, m) ≤ B`,
and a sampled transition `qTrans ∈ B(xEnd, ρ)` triggers `m' ∈ P.nextModes m qTrans`,
then `(qTrans, m')` is added to `nodes` with `m' ∈ reached` and cost at most
`B + 2 * cost.lip * ρ`. -/
lemma rrtStarStep_advances_transition {P : MRMGProblem Q M} {cost : CostSeminorm Q}
    {η rRewire δ ρ B : ℝ} (hρ : 0 < ρ)
    (hη : 2 * ρ ≤ η) (hrew : 2 * ρ ≤ rRewire) (hδ : 3 * ρ ≤ δ)
    {s : RRTStarState Q M} {m m' : M} {xEnd v qTrans : Q}
    (hvMem : (v, m) ∈ s.base.nodes)
    (hvBall : v ∈ Metric.ball xEnd ρ)
    (hvCost : s.costMap (v, m) ≤ B)
    (hfree : Metric.ball xEnd δ ⊆ P.free m)
    (hqTrans : qTrans ∈ Metric.ball xEnd ρ)
    (hnext : m' ∈ P.nextModes m qTrans) :
    (qTrans, m') ∈ (rrtStarStep P cost η rRewire s m qTrans).base.nodes ∧
    m' ∈ (rrtStarStep P cost η rRewire s m qTrans).base.reached ∧
    (rrtStarStep P cost η rRewire s m qTrans).costMap (qTrans, m') ≤ B + 2 * cost.lip * ρ := by
  have hball_step := rrtStarStep_advances_ball (η := η) (rRewire := rRewire) (δ := δ) (ℓ := 0)
    (cost := cost) hρ (by linarith) (by linarith) (by linarith) hvMem hvBall hvCost
    (by simp) hfree hqTrans
  rw [cost.dist_self, add_zero] at hball_step
  have htrans := rrtStep_advances_transition hη hδ hvMem hvBall hfree hqTrans hnext
  refine ⟨by rw [rrtStarStep_base]; exact htrans.1,
          by rw [rrtStarStep_base]; exact htrans.2, ?_⟩
  have hV : (modeNodes s.base m).Nonempty := ⟨v, mem_modeNodes_iff.mpr hvMem⟩
  set vNear := nearestNeighbor (modeNodes s.base m) hV qTrans
  have hvBall' : ‖v - xEnd‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hvBall
  have hqTrans' : ‖qTrans - xEnd‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hqTrans
  have hv_qTrans : ‖v - qTrans‖ < 2 * ρ := by
    have hEq : v - qTrans = (v - xEnd) + (xEnd - qTrans) := by abel
    rw [hEq]
    calc
      ‖(v - xEnd) + (xEnd - qTrans)‖ ≤ ‖v - xEnd‖ + ‖xEnd - qTrans‖ := norm_add_le _ _
      _ = ‖v - xEnd‖ + ‖qTrans - xEnd‖ := by rw [norm_sub_rev xEnd qTrans]
      _ < ρ + ρ := by linarith
      _ = 2 * ρ := by ring
  have hnear_qTrans : ‖vNear - qTrans‖ < 2 * ρ :=
    lt_of_le_of_lt (nearestNeighbor_le (modeNodes s.base m) hV qTrans (mem_modeNodes_iff.mpr hvMem))
      hv_qTrans
  have hsteer : steer η vNear qTrans = qTrans := by
    apply steer_eq_self_of_norm_le; rw [norm_sub_rev]; linarith
  have hvNear_ball : vNear ∈ Metric.ball xEnd δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hEq : vNear - xEnd = (vNear - qTrans) + (qTrans - xEnd) := by abel
    rw [hEq]
    calc
      ‖(vNear - qTrans) + (qTrans - xEnd)‖ ≤ ‖vNear - qTrans‖ + ‖qTrans - xEnd‖ :=
        norm_add_le _ _
      _ < 2 * ρ + ρ := by linarith
      _ ≤ δ := by linarith
  have hqTrans_ball : qTrans ∈ Metric.ball xEnd δ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hFreeNear : SegmentFree (P.free m) vNear (steer η vNear qTrans) := by
    rw [hsteer]; exact segmentFree_of_ball hvNear_ball hqTrans_ball hfree
  have hcNew_le : (rrtStarStep P cost η rRewire s m qTrans).costMap (qTrans, m) ≤
      B + 2 * cost.lip * ρ := hball_step.2
  have hm'_le : (rrtStarStep P cost η rRewire s m qTrans).costMap (qTrans, m') ≤
      (rrtStarStep P cost η rRewire s m qTrans).costMap (qTrans, m) := by
    unfold rrtStarStep
    simp only [hV, ↓reduceDIte]
    have hseg' : SegmentFree (P.free m) (nearestNeighbor (modeNodes s.base m) hV qTrans)
        (steer η (nearestNeighbor (modeNodes s.base m) hV qTrans) qTrans) := hFreeNear
    simp only [hseg', ↓reduceDIte]
    have hsteer' : steer η (nearestNeighbor (modeNodes s.base m) hV qTrans) qTrans = qTrans :=
      hsteer
    simp only [hsteer', ↓reduceIte]
    by_cases heq : m' = m
    · subst heq; simp
    · have hne : (qTrans, m') ≠ (qTrans, m) := fun h => heq (Prod.mk.inj h).2
      simp only [hne, ↓reduceIte, hnext, and_self]
      by_cases hmem : (qTrans, m') ∈ s.base.nodes
      · simp only [hmem, ↓reduceIte, min_le_right]
      · simp only [hmem, ↓reduceIte, le_refl]
  exact le_trans hm'_le hcNew_le

end RRTStarStep

end

end Papers.arxiv_2503_03509
