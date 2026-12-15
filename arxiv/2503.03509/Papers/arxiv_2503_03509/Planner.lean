/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Problem
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Modal RRT Planner

This module formalizes the Multi-Modal RRT planner from Section 3 of
*Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`), including:

- The frontier mode-sampling distribution over reached modes `M`, unexpanded frontier `F`, and most
  recently added mode `F_{-1}` (with parameters `p, ε`), plus a boundary counterexample showing why
  `p = 1` assigns weight `0` to already-expanded modes `M \ F`.
- Nearest-neighbor selection in the active mode using the norm of `Q`.
- Straight-line steering with step size `η > 0` and exact segment collision checking.
- Mode-transition expansion when a new configuration satisfies a task goal constraint.
- Soundness (`validState_rrtStep`, `solved_sound`).
-/

open scoped BigOperators ENNReal

namespace Papers.arxiv_2503_03509

public section

/-- Parameters of the Multi-Modal RRT planner (Section 3 of `arXiv:2503.03509v3`).

The conditions `0 < p < 1` and `0 ≤ ε < 1` are the minimal sharp conditions for probabilistic
completeness of the frontier mode-sampling strategy:
- `p = 1` gives probability `0` to already-expanded modes `M \ F` (incomplete whenever a mode has
  multiple outgoing transitions or dead-end branches).
- `p = 0` gives probability `0` to unexpanded frontier modes `F`.
- `pTrans ∈ (0, 1)` gives positive probability to both free-space exploration and goal/transition
  sampling (necessary when goal manifolds have measure zero).
-/
structure RRTParams where
  /-- Steering step size `η > 0`. -/
  η : ℝ
  /-- Positivity of the steering step size. -/
  hη : 0 < η
  /-- Frontier sampling probability `p ∈ (0, 1)`. -/
  p : ℝ
  /-- Lower bound `0 < p`. -/
  hp_pos : 0 < p
  /-- Upper bound `p < 1`. -/
  hp_lt_one : p < 1
  /-- Most-recent-mode bias `ε ∈ [0, 1)` within the frontier. -/
  ε : ℝ
  /-- Lower bound `0 ≤ ε`. -/
  hε_nonneg : 0 ≤ ε
  /-- Upper bound `ε < 1`. -/
  hε_lt_one : ε < 1
  /-- Goal/transition sampling probability `pTrans ∈ (0, 1)`. -/
  pTrans : ℝ
  /-- Lower bound `0 < pTrans`. -/
  hpTrans_pos : 0 < pTrans
  /-- Upper bound `pTrans < 1`. -/
  hpTrans_lt_one : pTrans < 1

/-- Lower-bound constant `α = min (p (1 - ε)) (1 - p) > 0` for the mode-sampling distribution. -/
@[expose] def RRTParams.modeAlpha (params : RRTParams) : ℝ :=
  min (params.p * (1 - params.ε)) (1 - params.p)

/-- Positivity of `RRTParams.modeAlpha`. -/
lemma RRTParams.modeAlpha_pos (params : RRTParams) : 0 < params.modeAlpha := by
  unfold RRTParams.modeAlpha
  apply lt_min
  · exact mul_pos params.hp_pos (sub_pos.mpr params.hε_lt_one)
  · exact sub_pos.mpr params.hp_lt_one

/-- `RRTParams.modeAlpha` is at most `1`. -/
lemma RRTParams.modeAlpha_le_one (params : RRTParams) : params.modeAlpha ≤ 1 := by
  unfold RRTParams.modeAlpha
  exact le_trans (min_le_right _ _) (by linarith [params.hp_pos])

/-- `RRTParams.modeAlpha` is at most `1 - ε`. -/
lemma RRTParams.modeAlpha_le_one_sub_eps (params : RRTParams) :
    params.modeAlpha ≤ 1 - params.ε := by
  unfold RRTParams.modeAlpha
  have h1 : params.p * (1 - params.ε) ≤ 1 - params.ε := by
    have hε : 0 ≤ 1 - params.ε := by linarith [params.hε_lt_one]
    nlinarith [params.hp_lt_one]
  exact le_trans (min_le_left _ _) h1

/-- State of the Multi-Modal RRT planner: the finite set of tree vertices `(q, m)`,
the reached modes `M`, the unexpanded frontier `F`, and the most recently added mode `F_{-1}`. -/
structure RRTState (Q M : Type*) where
  /-- Finite set of tree vertices `(q, m)`. -/
  nodes : Finset (Q × M)
  /-- Finite set of reached modes `M`. -/
  reached : Finset M
  /-- Unexpanded frontier modes `F ⊆ M`. -/
  frontier : Finset M
  /-- Most recently added mode `F_{-1} ∈ M`. -/
  lastAdded : M

/-- All configurations in the tree that belong to mode `m`. -/
@[expose] noncomputable def modeNodes {Q M : Type*} [DecidableEq Q] [DecidableEq M]
    (s : RRTState Q M) (m : M) : Finset Q :=
  (s.nodes.filter (fun x => x.2 = m)).image Prod.fst

/-- Membership characterization for `modeNodes`. -/
lemma mem_modeNodes_iff {Q M : Type*} [DecidableEq Q] [DecidableEq M]
    {s : RRTState Q M} {m : M} {q : Q} :
    q ∈ modeNodes s m ↔ (q, m) ∈ s.nodes := by
  unfold modeNodes
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨q', m', ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨q, m, ⟨hmem, rfl⟩, rfl⟩

/-- Initial RRT state containing `(P.qStart, P.mStart)` and `{P.mStart}`. -/
@[expose] def initState {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) : RRTState Q M where
  nodes := {(P.qStart, P.mStart)}
  reached := {P.mStart}
  frontier := {P.mStart}
  lastAdded := P.mStart

/-- Invariant maintained by the Multi-Modal RRT planner, encoding soundness
(every tree node has a valid collision-free multi-modal path) and mode bookkeeping. -/
structure ValidState {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (s : RRTState Q M) : Prop where
  /-- Every tree vertex has a valid collision-free multi-modal path from `(qStart, mStart)`. -/
  hNodesValid : ∀ x ∈ s.nodes, ValidPath P x.1 x.2
  /-- The reached mode set is nonempty. -/
  hReachedNonempty : s.reached.Nonempty
  /-- The frontier is a subset of the reached modes. -/
  hFrontierSub : s.frontier ⊆ s.reached
  /-- The most recently added mode is in `s.reached`. -/
  hLastMem : s.lastAdded ∈ s.reached
  /-- Every reached mode contains at least one tree vertex. -/
  hModeNodesNonempty : ∀ m ∈ s.reached, (modeNodes s m).Nonempty

/-- A planner state has solved the problem when a terminal mode has been reached. -/
@[expose] def solved {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) (s : RRTState Q M) : Prop :=
  ∃ m ∈ s.reached, m ∈ P.terminalModes

/-- Soundness: whenever a valid state is solved, there exists a genuine valid
collision-free multi-modal path from `(P.qStart, P.mStart)` to a terminal mode. -/
theorem solved_sound {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} {s : RRTState Q M}
    (hs : ValidState P s) (hsol : solved P s) :
    ∃ q m, m ∈ P.terminalModes ∧ ValidPath P q m := by
  rcases hsol with ⟨m, hmReached, hmTerm⟩
  rcases hs.hModeNodesNonempty m hmReached with ⟨q, hq⟩
  rw [mem_modeNodes_iff] at hq
  exact ⟨q, m, hmTerm, hs.hNodesValid (q, m) hq⟩

/-- Raw frontier mode-sampling formula from Section 3 of `arXiv:2503.03509v3` parameterized by
arbitrary reals `p, ε` (used to state both `modeWeight` and the `p = 1` boundary counterexample). -/
@[expose] noncomputable def modeWeightRaw {Q M : Type*} [DecidableEq M]
    (p ε : ℝ) (s : RRTState Q M) (m : M) : ℝ≥0∞ :=
  let F := s.frontier
  let E := s.reached \ s.frontier
  if F.Nonempty then
    if E.Nonempty then
      (if m ∈ F then ENNReal.ofReal (p * (1 - ε)) / (F.card : ℝ≥0∞) else 0) +
      (if m = s.lastAdded then ENNReal.ofReal (p * ε) else 0) +
      (if m ∈ E then ENNReal.ofReal (1 - p) / (E.card : ℝ≥0∞) else 0)
    else
      (if m ∈ F then ENNReal.ofReal (1 - ε) / (F.card : ℝ≥0∞) else 0) +
      (if m = s.lastAdded then ENNReal.ofReal ε else 0)
  else
    if m ∈ s.reached then 1 / (s.reached.card : ℝ≥0∞) else 0

/-- Frontier mode-sampling probability weights from Section 3 of `arXiv:2503.03509v3`:
- When both `F = s.frontier` and `E = s.reached \ s.frontier` are nonempty:
  `U(F)` with probability `p (1 - ε)`, `F_{-1}` with probability `p ε`,
  and `U(M \ F)` with probability `1 - p`.
- When `E = ∅` and `F` is nonempty (e.g., initially `F = M = {mStart}`):
  `U(F)` with probability `1 - ε` and `F_{-1}` with probability `ε`.
- When `F = ∅`: uniform over `M = s.reached`. -/
@[expose] noncomputable def modeWeight {Q M : Type*} [DecidableEq M]
    (params : RRTParams) (s : RRTState Q M) (m : M) : ℝ≥0∞ :=
  modeWeightRaw params.p params.ε s m

/-- Boundary sharpness remark: setting `p = 1` (even with `ε = 0`) assigns probability `0` to every
already-expanded mode `m ∈ s.reached \ s.frontier` whenever `s.frontier` is nonempty and
`m ≠ s.lastAdded`, showing that `p < 1` (not merely `(p, ε) ≠ (1, 1)`) is required for completeness
on branching mode graphs. -/
theorem modeWeightRaw_p_one_eq_zero_of_expanded {Q M : Type*} [DecidableEq M]
    (ε : ℝ) (s : RRTState Q M) (hF : s.frontier.Nonempty)
    {m : M} (hmR : m ∈ s.reached) (hmNotF : m ∉ s.frontier) (hmLast : m ≠ s.lastAdded) :
    modeWeightRaw 1 ε s m = 0 := by
  have hmE : m ∈ s.reached \ s.frontier := Finset.mem_sdiff.mpr ⟨hmR, hmNotF⟩
  have hE : (s.reached \ s.frontier).Nonempty := ⟨m, hmE⟩
  unfold modeWeightRaw
  simp only [hF, hE, hmNotF, hmLast, hmE, ↓reduceIte, sub_self, ENNReal.ofReal_zero,
    ENNReal.zero_div, add_zero]

private lemma sum_ite_const_div {M : Type*} [DecidableEq M]
    {A B : Finset M} (hAB : A ⊆ B) (hA : A.Nonempty) (c : ℝ≥0∞) :
    ∑ m ∈ B, (if m ∈ A then c / (A.card : ℝ≥0∞) else 0) = c := by
  rw [← Finset.sum_filter]
  have hfilt : B.filter (fun m => m ∈ A) = A := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hAB h, h⟩⟩
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hpos : (A.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hA.card_pos.ne'
  have htop : (A.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_div_cancel hpos htop]

/-- `modeWeight` is a genuine probability distribution over `s.reached`. -/
lemma sum_modeWeight {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} (params : RRTParams) {s : RRTState Q M}
    (hs : ValidState P s) :
    ∑ m ∈ s.reached, modeWeight params s m = 1 := by
  unfold modeWeight modeWeightRaw
  dsimp only
  by_cases hF : s.frontier.Nonempty
  · simp only [hF, ↓reduceIte]
    by_cases hE : (s.reached \ s.frontier).Nonempty
    · simp only [hE, ↓reduceIte, Finset.sum_add_distrib]
      rw [sum_ite_const_div hs.hFrontierSub hF]
      rw [Finset.sum_ite_eq' s.reached s.lastAdded]
      simp only [hs.hLastMem, ↓reduceIte]
      rw [sum_ite_const_div Finset.sdiff_subset hE]
      have h1 : 0 ≤ params.p * (1 - params.ε) :=
        mul_nonneg params.hp_pos.le (sub_nonneg.mpr params.hε_lt_one.le)
      have h2 : 0 ≤ params.p * params.ε :=
        mul_nonneg params.hp_pos.le params.hε_nonneg
      have h3 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp_lt_one.le
      rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by linarith) h3]
      have hsum : params.p * (1 - params.ε) + params.p * params.ε + (1 - params.p) = 1 := by ring
      rw [hsum, ENNReal.ofReal_one]
    · simp only [hE, ↓reduceIte, Finset.sum_add_distrib]
      rw [sum_ite_const_div hs.hFrontierSub hF]
      rw [Finset.sum_ite_eq' s.reached s.lastAdded]
      simp only [hs.hLastMem, ↓reduceIte]
      have h1 : 0 ≤ 1 - params.ε := sub_nonneg.mpr params.hε_lt_one.le
      rw [← ENNReal.ofReal_add h1 params.hε_nonneg]
      have hsum : 1 - params.ε + params.ε = 1 := by ring
      rw [hsum, ENNReal.ofReal_one]
  · simp only [hF, ↓reduceIte]
    rw [sum_ite_const_div (Finset.Subset.refl s.reached) hs.hReachedNonempty]

/-- Uniform lower bound: every reached mode `m ∈ s.reached` is sampled with
probability at least `params.modeAlpha / s.reached.card`. -/
lemma modeWeight_ge {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} (params : RRTParams) {s : RRTState Q M}
    (hs : ValidState P s) {m : M} (hm : m ∈ s.reached) :
    ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞) ≤ modeWeight params s m := by
  unfold modeWeight modeWeightRaw
  dsimp only
  by_cases hF : s.frontier.Nonempty
  · simp only [hF, ↓reduceIte]
    by_cases hE : (s.reached \ s.frontier).Nonempty
    · simp only [hE, ↓reduceIte]
      by_cases hmF : m ∈ s.frontier
      · have hcard : (s.frontier.card : ℝ≥0∞) ≤ (s.reached.card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hs.hFrontierSub
        have hnum : ENNReal.ofReal params.modeAlpha ≤
            ENNReal.ofReal (params.p * (1 - params.ε)) :=
          ENNReal.ofReal_le_ofReal (min_le_left _ _)
        calc
          ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)
              ≤ ENNReal.ofReal (params.p * (1 - params.ε)) / (s.frontier.card : ℝ≥0∞) :=
            ENNReal.div_le_div hnum hcard
          _ = (if m ∈ s.frontier then
                ENNReal.ofReal (params.p * (1 - params.ε)) / (s.frontier.card : ℝ≥0∞)
              else 0) := by
            simp only [hmF, ↓reduceIte]
          _ ≤ _ := le_trans le_self_add le_self_add
      · have hmE : m ∈ s.reached \ s.frontier := Finset.mem_sdiff.mpr ⟨hm, hmF⟩
        have hcard : ((s.reached \ s.frontier).card : ℝ≥0∞) ≤ (s.reached.card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        have hnum : ENNReal.ofReal params.modeAlpha ≤ ENNReal.ofReal (1 - params.p) :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
        calc
          ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)
              ≤ ENNReal.ofReal (1 - params.p) / ((s.reached \ s.frontier).card : ℝ≥0∞) :=
            ENNReal.div_le_div hnum hcard
          _ = (if m ∈ s.reached \ s.frontier then
                ENNReal.ofReal (1 - params.p) / ((s.reached \ s.frontier).card : ℝ≥0∞)
              else 0) := by
            simp only [hmE, ↓reduceIte]
          _ ≤ _ := le_add_self
    · simp only [hE, ↓reduceIte]
      have hmF : m ∈ s.frontier := by
        by_contra hnot
        exact hE ⟨m, Finset.mem_sdiff.mpr ⟨hm, hnot⟩⟩
      have hcard : (s.frontier.card : ℝ≥0∞) ≤ (s.reached.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card hs.hFrontierSub
      have hnum : ENNReal.ofReal params.modeAlpha ≤ ENNReal.ofReal (1 - params.ε) :=
        ENNReal.ofReal_le_ofReal params.modeAlpha_le_one_sub_eps
      calc
        ENNReal.ofReal params.modeAlpha / (s.reached.card : ℝ≥0∞)
            ≤ ENNReal.ofReal (1 - params.ε) / (s.frontier.card : ℝ≥0∞) :=
          ENNReal.div_le_div hnum hcard
        _ = (if m ∈ s.frontier then
              ENNReal.ofReal (1 - params.ε) / (s.frontier.card : ℝ≥0∞) else 0) := by
          simp only [hmF, ↓reduceIte]
        _ ≤ _ := le_self_add
  · simp only [hF, hm, ↓reduceIte]
    have hnum : ENNReal.ofReal params.modeAlpha ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal params.modeAlpha_le_one
    exact ENNReal.div_le_div_right hnum _

/-- Nearest neighbor to `qRand` among a nonempty finite set `V` of configurations. -/
@[expose] noncomputable def nearestNeighbor {Q : Type*} [NormedAddCommGroup Q]
    (V : Finset Q) (hV : V.Nonempty) (qRand : Q) : Q :=
  Classical.choose (Finset.exists_min_image V (fun v => ‖v - qRand‖) hV)

/-- The nearest neighbor lies in `V`. -/
lemma nearestNeighbor_mem {Q : Type*} [NormedAddCommGroup Q]
    (V : Finset Q) (hV : V.Nonempty) (qRand : Q) :
    nearestNeighbor V hV qRand ∈ V :=
  (Classical.choose_spec (Finset.exists_min_image V (fun v => ‖v - qRand‖) hV)).1

/-- The nearest neighbor minimizes distance to `qRand` over `V`. -/
lemma nearestNeighbor_le {Q : Type*} [NormedAddCommGroup Q]
    (V : Finset Q) (hV : V.Nonempty) (qRand : Q) {v : Q} (hv : v ∈ V) :
    ‖nearestNeighbor V hV qRand - qRand‖ ≤ ‖v - qRand‖ :=
  (Classical.choose_spec (Finset.exists_min_image V (fun v => ‖v - qRand‖) hV)).2 v hv

open Classical in
/-- RRT straight-line steering with step size `η`: moves from `qNear` toward
`qRand` by at most `η`, snapping exactly to `qRand` when `‖qRand - qNear‖ ≤ η`. -/
@[expose] noncomputable def steer {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (η : ℝ) (qNear qRand : Q) : Q :=
  if ‖qRand - qNear‖ ≤ η then qRand
  else qNear + (η / ‖qRand - qNear‖) • (qRand - qNear)

open Classical in
/-- One deterministic RRT extension step given sampled mode `m` and configuration `qRand`. -/
@[expose] noncomputable def rrtStep {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (η : ℝ) (s : RRTState Q M) (m : M) (qRand : Q) : RRTState Q M :=
  if hV : (modeNodes s m).Nonempty then
    let vNear := nearestNeighbor (modeNodes s m) hV qRand
    let qNew := steer η vNear qRand
    if _hFree : SegmentFree (P.free m) vNear qNew then
      let next := P.nextModes m qNew
      let transNodes : Finset (Q × M) := next.image (fun m' => (qNew, m'))
      let newlyAdded := next \ s.reached
      { nodes := insert (qNew, m) s.nodes ∪ transNodes
        reached := s.reached ∪ next
        frontier := (if next.Nonempty then s.frontier.erase m else s.frontier) ∪ newlyAdded
        lastAdded := if hNew : newlyAdded.Nonempty then hNew.choose else s.lastAdded }
    else s
  else s

/-- The initial state satisfies `ValidState`. -/
lemma validState_init {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) : ValidState P (initState P) where
  hNodesValid := by
    intro x hx
    simp only [initState, Finset.mem_singleton] at hx
    subst hx
    exact ValidPath.start
  hReachedNonempty := Finset.singleton_nonempty P.mStart
  hFrontierSub := Finset.Subset.refl _
  hLastMem := Finset.mem_singleton_self _
  hModeNodesNonempty := by
    intro m hm
    simp only [initState, Finset.mem_singleton] at hm
    subst hm
    exact ⟨P.qStart, mem_modeNodes_iff.mpr (Finset.mem_singleton_self _)⟩

/-- `rrtStep` only adds vertices to `s.nodes`. -/
lemma nodes_subset_rrtStep {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (η : ℝ) (s : RRTState Q M) (m : M) (qRand : Q) :
    s.nodes ⊆ (rrtStep P η s m qRand).nodes := by
  unfold rrtStep
  by_cases hV : (modeNodes s m).Nonempty
  · simp only [hV, ↓reduceDIte]
    by_cases hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s m) hV qRand) qRand)
    · simp only [hFree, ↓reduceDIte]
      exact Finset.Subset.trans (Finset.subset_insert _ _) Finset.subset_union_left
    · simp only [hFree, ↓reduceDIte, Finset.Subset.refl]
  · simp only [hV, ↓reduceDIte, Finset.Subset.refl]

/-- `rrtStep` only adds modes to `s.reached`. -/
lemma reached_subset_rrtStep {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (η : ℝ) (s : RRTState Q M) (m : M) (qRand : Q) :
    s.reached ⊆ (rrtStep P η s m qRand).reached := by
  unfold rrtStep
  by_cases hV : (modeNodes s m).Nonempty
  · simp only [hV, ↓reduceDIte]
    by_cases hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s m) hV qRand) qRand)
    · simp only [hFree, ↓reduceDIte]
      exact Finset.subset_union_left
    · simp only [hFree, ↓reduceDIte, Finset.Subset.refl]
  · simp only [hV, ↓reduceDIte, Finset.Subset.refl]

/-- `solved` is preserved by `rrtStep`. -/
lemma solved_mono_rrtStep {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (η : ℝ) {s : RRTState Q M} (m : M) (qRand : Q)
    (hsol : solved P s) : solved P (rrtStep P η s m qRand) := by
  rcases hsol with ⟨m', hm', hterm⟩
  exact ⟨m', reached_subset_rrtStep P η s m qRand hm', hterm⟩

/-- Each `rrtStep` increases `s.reached.card` by at most `P.maxBranching`. -/
lemma reached_card_rrtStep {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (η : ℝ) (s : RRTState Q M) (m : M) (qRand : Q) :
    (rrtStep P η s m qRand).reached.card ≤ s.reached.card + P.maxBranching := by
  unfold rrtStep
  by_cases hV : (modeNodes s m).Nonempty
  · simp only [hV, ↓reduceDIte]
    by_cases hFree : SegmentFree (P.free m) (nearestNeighbor (modeNodes s m) hV qRand)
        (steer η (nearestNeighbor (modeNodes s m) hV qRand) qRand)
    · simp only [hFree, ↓reduceDIte]
      calc
        (s.reached ∪
          P.nextModes m (steer η (nearestNeighbor (modeNodes s m) hV qRand) qRand)).card
            ≤ s.reached.card + (P.nextModes m _).card := Finset.card_union_le _ _
        _ ≤ s.reached.card + P.maxBranching := Nat.add_le_add_left (P.hBranching _ _) _
    · simp only [hFree, ↓reduceDIte]
      exact Nat.le_add_right _ _
  · simp only [hV, ↓reduceDIte]
    exact Nat.le_add_right _ _

/-- `rrtStep` preserves `ValidState` (and hence soundness of the tree). -/
lemma validState_rrtStep {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} (η : ℝ) {s : RRTState Q M} (m : M) (qRand : Q)
    (hs : ValidState P s) : ValidState P (rrtStep P η s m qRand) := by
  unfold rrtStep
  by_cases hV : (modeNodes s m).Nonempty
  · simp only [hV, ↓reduceDIte]
    set vNear := nearestNeighbor (modeNodes s m) hV qRand
    set qNew := steer η vNear qRand
    by_cases hFree : SegmentFree (P.free m) vNear qNew
    · simp only [hFree, ↓reduceDIte]
      set next := P.nextModes m qNew
      set transNodes : Finset (Q × M) := next.image (fun m' => (qNew, m'))
      set newlyAdded := next \ s.reached
      have hvNearMem : (vNear, m) ∈ s.nodes :=
        mem_modeNodes_iff.mp (nearestNeighbor_mem (modeNodes s m) hV qRand)
      have hqNewValid : ValidPath P qNew m :=
        ValidPath.move (hs.hNodesValid (vNear, m) hvNearMem) hFree
      refine
        { hNodesValid := ?_
          hReachedNonempty := hs.hReachedNonempty.mono Finset.subset_union_left
          hFrontierSub := ?_
          hLastMem := ?_
          hModeNodesNonempty := ?_ }
      · intro x hx
        simp only [transNodes, Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hx
        rcases hx with (rfl | hxOld) | ⟨m', hm', rfl⟩
        · exact hqNewValid
        · exact hs.hNodesValid x hxOld
        · exact ValidPath.transition hqNewValid hm'
      · intro m' hm'
        simp only [Finset.mem_union] at hm'
        rcases hm' with hmF | hmNew
        · apply Finset.mem_union_left
          split_ifs at hmF
          · exact hs.hFrontierSub (Finset.mem_of_mem_erase hmF)
          · exact hs.hFrontierSub hmF
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hmNew).1
      · dsimp only
        split_ifs with hNew
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hNew.choose_spec).1
        · exact Finset.mem_union_left _ hs.hLastMem
      · intro m' hm'
        simp only [Finset.mem_union] at hm'
        rcases hm' with hmOld | hmNext
        · rcases hs.hModeNodesNonempty m' hmOld with ⟨q', hq'⟩
          rw [mem_modeNodes_iff] at hq'
          refine ⟨q', mem_modeNodes_iff.mpr ?_⟩
          exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hq')
        · refine ⟨qNew, mem_modeNodes_iff.mpr ?_⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m', hmNext, rfl⟩)
    · simp only [hFree, ↓reduceDIte]
      exact hs
  · simp only [hV, ↓reduceDIte]
    exact hs

end

end Papers.arxiv_2503_03509
