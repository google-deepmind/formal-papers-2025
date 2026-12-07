module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v2), https://arxiv.org/abs/2507.20611v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.ShortestPathGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Bounds and Constructive DAG Shortest-Path Solver

Extensions to the Section 4 layered shortest-path graph (`ShortestPathGraph.lean`):
1. Explicit outgoing-edge enumeration `scheduleGraphOutEdges` (out-degree at most `3`),
   `Fintype` instances on directed edges, and the `O(kHat * N^2)` edge-count bound
   `scheduleGraphEdgeCount_le`.
2. Topological ranking `scheduleTopoRank` and ordering `scheduleTopoVertices` proving that the
   layered graph is a DAG.
3. Constructive topological shortest-path dynamic programming `shortestPathDAG` (with zero
   `Classical.choose`) together with soundness (`shortestPathDAG_sound`), optimality
   (`shortestPathDAG_le`), and equivalence with `Quiver.shortestPathDist`
   (`shortestPathDAG_eq_shortestPathDist`).

## Main declarations

- `scheduleGraphOutEdges`, `scheduleGraphEdgeCount`, `scheduleGraphEdgeCount_le`
- `scheduleTopoRank`, `scheduleTopoRank_lt`, `scheduleTopoVertices`, `mem_scheduleTopoVertices`,
  `scheduleTopoVertices_pairwise_rank`
- `shortestPathDAG`, `shortestPathDAG_sound`, `shortestPathDAG_le`,
  `shortestPathDAG_eq_shortestPathDist`

## Source correspondence

- `algorithm.tex` (lines 5–46): `scheduleGraphEdgeCount_le`, `shortestPathDAG`,
  `shortestPathDAG_eq_shortestPathDist`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List Quiver

/-! ### Explicit Outgoing Edge Enumeration and `O(kHat * N^2)` Edge-Count Bound -/

private def mkOutEdge {N₀ N₁ kHat : ℕ} {u u' v : ScheduleGraphVertex N₀ N₁ kHat}
    (h : u' = u) (e : u' ⟶ v) : Σ w : ScheduleGraphVertex N₀ N₁ kHat, u ⟶ w :=
  ⟨v, h ▸ e⟩

/-- Explicit finite list of all outgoing edges `(v, e)` from vertex `u` in
`ScheduleGraphVertex N₀ N₁ kHat`, having length at most `3`. -/
def scheduleGraphOutEdges (N₀ N₁ kHat : ℕ) (u : ScheduleGraphVertex N₀ N₁ kHat) :
    List (Σ v : ScheduleGraphVertex N₀ N₁ kHat, u ⟶ v) :=
  match u with
  | .source =>
      (if h0 : 0 < N₀ then [⟨.whiteEntry ⟨0, h0⟩, .sourceToWhite h0⟩] else []) ++
      (if h1 : 0 < N₁ then [⟨.blackEntry ⟨0, h1⟩, .sourceToBlack h1⟩] else [])
  | .whiteEntry i =>
      (if hi : i.1 + 1 < N₀ then
        [⟨.whiteEntry ⟨i.1 + 1, hi⟩, .whiteEntryStep i.1 hi⟩] else []) ++
      (if hk : 0 < kHat - 1 then
        if h1 : 0 < N₁ then
          [⟨.card ⟨0, hk⟩ true i ⟨0, h1⟩, .whiteEntryToBlackCard hk i h1⟩]
        else []
      else [])
  | .blackEntry j =>
      (if hj : j.1 + 1 < N₁ then
        [⟨.blackEntry ⟨j.1 + 1, hj⟩, .blackEntryStep j.1 hj⟩] else []) ++
      (if hk : 0 < kHat - 1 then
        if h0 : 0 < N₀ then
          [⟨.card ⟨0, hk⟩ false ⟨0, h0⟩ j, .blackEntryToWhiteCard hk j h0⟩]
        else []
      else [])
  | .card l false i j =>
      (if hi : i.1 + 1 < N₀ then
        [⟨.card l false ⟨i.1 + 1, hi⟩ j, .whiteCardStep l i.1 hi j⟩] else []) ++
      (if hl : l.1 + 1 < kHat - 1 then
        if hj : j.1 + 1 < N₁ then
          [⟨.card ⟨l.1 + 1, hl⟩ true i ⟨j.1 + 1, hj⟩,
            .whiteCardToBlackCard l.1 hl i j.1 hj⟩]
        else []
      else []) ++
      (if hiLast : i.1 = N₀ - 1 then
        if hj : j.1 + 1 < N₁ then
          let h0 : 0 < N₀ := Nat.zero_lt_of_lt i.2
          [mkOutEdge (congrArg (ScheduleGraphVertex.card l false · j) (Fin.ext hiLast.symm))
            (.whiteCardToBlackExit l h0 j.1 hj)]
        else []
      else [])
  | .card l true i j =>
      (if hj : j.1 + 1 < N₁ then
        [⟨.card l true i ⟨j.1 + 1, hj⟩, .blackCardStep l i j.1 hj⟩] else []) ++
      (if hl : l.1 + 1 < kHat - 1 then
        if hi : i.1 + 1 < N₀ then
          [⟨.card ⟨l.1 + 1, hl⟩ false ⟨i.1 + 1, hi⟩ j,
            .blackCardToWhiteCard l.1 hl i.1 hi j⟩]
        else []
      else []) ++
      (if hjLast : j.1 = N₁ - 1 then
        if hi : i.1 + 1 < N₀ then
          let h1 : 0 < N₁ := Nat.zero_lt_of_lt j.2
          [mkOutEdge (congrArg (ScheduleGraphVertex.card l true i ·) (Fin.ext hjLast.symm))
            (.blackCardToWhiteExit l i.1 hi h1)]
        else []
      else [])
  | .whiteExit l i =>
      (if hi : i.1 + 1 < N₀ then
        [⟨.whiteExit l ⟨i.1 + 1, hi⟩, .whiteExitStep l i.1 hi⟩] else []) ++
      (if hiLast : i.1 = N₀ - 1 then
        let h0 : 0 < N₀ := Nat.zero_lt_of_lt i.2
        [mkOutEdge (congrArg (ScheduleGraphVertex.whiteExit l ·) (Fin.ext hiLast.symm))
          (.whiteExitToSink l h0)]
      else [])
  | .blackExit l j =>
      (if hj : j.1 + 1 < N₁ then
        [⟨.blackExit l ⟨j.1 + 1, hj⟩, .blackExitStep l j.1 hj⟩] else []) ++
      (if hjLast : j.1 = N₁ - 1 then
        let h1 : 0 < N₁ := Nat.zero_lt_of_lt j.2
        [mkOutEdge (congrArg (ScheduleGraphVertex.blackExit l ·) (Fin.ext hjLast.symm))
          (.blackExitToSink l h1)]
      else [])
  | .layerSink l => [⟨.target, .layerSinkToTarget l⟩]
  | .target => []

private lemma mem_singleton_mkOutEdge {N₀ N₁ kHat : ℕ} {u u' v : ScheduleGraphVertex N₀ N₁ kHat}
    (h : u' = u) (e : u' ⟶ v) (e' : u ⟶ v) :
    (⟨v, e'⟩ : Σ w, u ⟶ w) ∈ [mkOutEdge h e] := by
  subst h
  simp [mkOutEdge, Subsingleton.elim e' e]

/-- Every directed edge `e : u ⟶ v` appears in `scheduleGraphOutEdges N₀ N₁ kHat u`. -/
theorem mem_scheduleGraphOutEdges {N₀ N₁ kHat : ℕ}
    {u v : ScheduleGraphVertex N₀ N₁ kHat} (e : u ⟶ v) :
    (⟨v, e⟩ : Σ w, u ⟶ w) ∈ scheduleGraphOutEdges N₀ N₁ kHat u := by
  cases e with
  | sourceToWhite h0 => simp [scheduleGraphOutEdges, h0]
  | sourceToBlack h1 => simp [scheduleGraphOutEdges, h1]
  | whiteEntryStep i hi => simp [scheduleGraphOutEdges, hi]
  | blackEntryStep j hj => simp [scheduleGraphOutEdges, hj]
  | whiteEntryToBlackCard hk i h1 => simp [scheduleGraphOutEdges, hk, h1]
  | blackEntryToWhiteCard hk j h0 => simp [scheduleGraphOutEdges, hk, h0]
  | whiteCardStep l i hi j => simp [scheduleGraphOutEdges, hi]
  | blackCardStep l i j hj => simp [scheduleGraphOutEdges, hj]
  | whiteCardToBlackCard l hl i j hj => simp [scheduleGraphOutEdges, hl, hj]
  | blackCardToWhiteCard l hl i hi j => simp [scheduleGraphOutEdges, hl, hi]
  | blackCardToWhiteExit l i hi h1 =>
    simp only [scheduleGraphOutEdges, List.mem_append]
    right
    simp only [hi, ↓reduceDIte]
    exact mem_singleton_mkOutEdge _ _ _
  | whiteCardToBlackExit l h0 j hj =>
    simp only [scheduleGraphOutEdges, List.mem_append]
    right
    simp only [hj, ↓reduceDIte]
    exact mem_singleton_mkOutEdge _ _ _
  | whiteExitStep l i hi => simp [scheduleGraphOutEdges, hi]
  | blackExitStep l j hj => simp [scheduleGraphOutEdges, hj]
  | whiteExitToSink l h0 =>
    simp only [scheduleGraphOutEdges, List.mem_append]
    right
    simp only [↓reduceDIte]
    exact mem_singleton_mkOutEdge _ _ _
  | blackExitToSink l h1 =>
    simp only [scheduleGraphOutEdges, List.mem_append]
    right
    simp only [↓reduceDIte]
    exact mem_singleton_mkOutEdge _ _ _
  | layerSinkToTarget l => simp [scheduleGraphOutEdges]

/-- Every vertex in `ScheduleGraphVertex N₀ N₁ kHat` has out-degree at most `3`. -/
theorem scheduleGraphOutEdges_length_le (N₀ N₁ kHat : ℕ)
    (u : ScheduleGraphVertex N₀ N₁ kHat) :
    (scheduleGraphOutEdges N₀ N₁ kHat u).length ≤ 3 := by
  cases u with
  | source => simp only [scheduleGraphOutEdges, List.length_append]; split_ifs <;> simp
  | whiteEntry i => simp only [scheduleGraphOutEdges, List.length_append]; split_ifs <;> simp
  | blackEntry j => simp only [scheduleGraphOutEdges, List.length_append]; split_ifs <;> simp
  | card l c i j =>
    cases c <;> simp only [scheduleGraphOutEdges, List.length_append] <;> split_ifs <;> simp
  | whiteExit l i => simp only [scheduleGraphOutEdges, List.length_append]; split_ifs <;> simp
  | blackExit l j => simp only [scheduleGraphOutEdges, List.length_append]; split_ifs <;> simp
  | layerSink l => simp [scheduleGraphOutEdges]
  | target => simp [scheduleGraphOutEdges]

instance (N₀ N₁ kHat : ℕ) (u v : ScheduleGraphVertex N₀ N₁ kHat) : Fintype (u ⟶ v) where
  elems := ((scheduleGraphOutEdges N₀ N₁ kHat u).filterMap fun p ↦
    if h : p.1 = v then some (h ▸ p.2) else none).toFinset
  complete e := List.mem_toFinset.mpr (List.mem_filterMap.mpr
    ⟨⟨v, e⟩, mem_scheduleGraphOutEdges e, by simp⟩)

/-- Total number of directed edges in the layered shortest-path graph
`ScheduleGraphVertex N₀ N₁ kHat`. -/
def scheduleGraphEdgeCount (N₀ N₁ kHat : ℕ) : ℕ :=
  Fintype.card (Σ u : ScheduleGraphVertex N₀ N₁ kHat,
    (Σ v : ScheduleGraphVertex N₀ N₁ kHat, u ⟶ v))

/-- Edge-count formula as a double sum over endpoints. -/
theorem scheduleGraphEdgeCount_eq_sum (N₀ N₁ kHat : ℕ) :
    scheduleGraphEdgeCount N₀ N₁ kHat =
      Finset.sum (Finset.univ : Finset (ScheduleGraphVertex N₀ N₁ kHat)) fun u ↦
        Finset.sum (Finset.univ : Finset (ScheduleGraphVertex N₀ N₁ kHat)) fun v ↦
          Fintype.card (u ⟶ v) := by
  simp only [scheduleGraphEdgeCount, Fintype.card_sigma]

/-- Explicit `O(kHat * N^2)` bound on the number of directed edges: since each vertex has
out-degree at most `3`, `|E| ≤ 3 * |V| ≤ 3 * (kHat + 1) * (2 * N^2 + 2 * N + 2)`. -/
theorem scheduleGraphEdgeCount_le {N₀ N₁ N kHat : ℕ} (h0 : N₀ ≤ N) (h1 : N₁ ≤ N) :
    scheduleGraphEdgeCount N₀ N₁ kHat ≤ 3 * Fintype.card (ScheduleGraphVertex N₀ N₁ kHat) ∧
      scheduleGraphEdgeCount N₀ N₁ kHat ≤ 3 * ((kHat + 1) * (2 * N ^ 2 + 2 * N + 2)) := by
  have h1st : scheduleGraphEdgeCount N₀ N₁ kHat ≤
      3 * Fintype.card (ScheduleGraphVertex N₀ N₁ kHat) := by
    rw [scheduleGraphEdgeCount_eq_sum]
    have hrow : ∀ u : ScheduleGraphVertex N₀ N₁ kHat,
        (Finset.sum (Finset.univ : Finset (ScheduleGraphVertex N₀ N₁ kHat)) fun v ↦
          Fintype.card (u ⟶ v)) ≤ 3 := by
      intro u
      rw [← Fintype.card_sigma]
      calc
        Fintype.card (Σ v : ScheduleGraphVertex N₀ N₁ kHat, u ⟶ v)
          = (Finset.univ : Finset (Σ v : ScheduleGraphVertex N₀ N₁ kHat, u ⟶ v)).card := rfl
        _ ≤ (scheduleGraphOutEdges N₀ N₁ kHat u).toFinset.card :=
            Finset.card_le_card (fun p _ ↦ List.mem_toFinset.mpr (mem_scheduleGraphOutEdges p.2))
        _ ≤ (scheduleGraphOutEdges N₀ N₁ kHat u).length := List.toFinset_card_le _
        _ ≤ 3 := scheduleGraphOutEdges_length_le N₀ N₁ kHat u
    calc
      Finset.sum (Finset.univ : Finset (ScheduleGraphVertex N₀ N₁ kHat)) (fun u ↦
          Finset.sum (Finset.univ : Finset (ScheduleGraphVertex N₀ N₁ kHat)) fun v ↦
            Fintype.card (u ⟶ v))
        ≤ Finset.sum (Finset.univ : Finset (ScheduleGraphVertex N₀ N₁ kHat)) (fun _ ↦ 3) :=
            Finset.sum_le_sum (fun u _ ↦ hrow u)
      _ = 3 * Fintype.card (ScheduleGraphVertex N₀ N₁ kHat) := by
          simp [Finset.sum_const, mul_comm]
  exact ⟨h1st, h1st.trans (Nat.mul_le_mul_left 3 (scheduleGraphVertex_card_le h0 h1))⟩

/-! ### Topological Ranking and Constructive DAG Shortest-Path DP -/

/-- Topological rank on `ScheduleGraphVertex N₀ N₁ kHat` strictly increasing along every directed
edge. -/
def scheduleTopoRank (N₀ N₁ kHat : ℕ) : ScheduleGraphVertex N₀ N₁ kHat → ℕ
  | .source => 0
  | .whiteEntry i => 1 + i.1
  | .blackEntry j => 1 + N₀ + j.1
  | .card l false i j =>
      1 + N₀ + N₁ + (2 * l.1) * (N₀ * N₁ + 1) + i.1 * N₁ + j.1
  | .card l true i j =>
      1 + N₀ + N₁ + (2 * l.1 + 1) * (N₀ * N₁ + 1) + i.1 * N₁ + j.1
  | .whiteExit l i =>
      1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) + l.1 * (N₀ + N₁ + 1) + i.1
  | .blackExit l j =>
      1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) + l.1 * (N₀ + N₁ + 1) + N₀ + j.1
  | .layerSink l =>
      1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) + (kHat - 1) * (N₀ + N₁ + 1) + l.1
  | .target =>
      1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) + (kHat - 1) * (N₀ + N₁ + 1) + (kHat - 1)

/-- Every directed edge in `ScheduleGraphEdge N₀ N₁ kHat` strictly increases
`scheduleTopoRank`. -/
theorem scheduleTopoRank_lt {N₀ N₁ kHat : ℕ}
    {u v : ScheduleGraphVertex N₀ N₁ kHat} (e : u ⟶ v) :
    scheduleTopoRank N₀ N₁ kHat u < scheduleTopoRank N₀ N₁ kHat v := by
  cases e with
  | sourceToWhite _ => simp [scheduleTopoRank]
  | sourceToBlack _ => simp [scheduleTopoRank]
  | whiteEntryStep _ _ => simp [scheduleTopoRank]
  | blackEntryStep _ _ => simp [scheduleTopoRank]
  | whiteEntryToBlackCard _ i _ =>
    simp only [scheduleTopoRank]
    have hi : i.1 < N₀ := i.2
    nlinarith
  | blackEntryToWhiteCard _ j _ =>
    simp only [scheduleTopoRank]
    have hj : j.1 < N₁ := j.2
    omega
  | whiteCardStep l i hi j =>
    simp only [scheduleTopoRank]
    have h1 : 0 < N₁ := Nat.zero_lt_of_lt j.2
    nlinarith
  | blackCardStep l i j hj =>
    simp only [scheduleTopoRank]
    omega
  | whiteCardToBlackCard l hl i j hj =>
    simp only [scheduleTopoRank]
    have hi : i.1 < N₀ := i.2
    have hmul : i.1 * N₁ + j < N₀ * N₁ := by
      have : i.1 * N₁ + N₁ ≤ N₀ * N₁ := by nlinarith
      omega
    have hmul2 : (2 * l + 1) * (N₀ * N₁ + 1) ≤ (2 * (l + 1) + 1) * (N₀ * N₁ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | blackCardToWhiteCard l hl i hi j =>
    simp only [scheduleTopoRank]
    have hj : j.1 < N₁ := j.2
    have hmul : i * N₁ + j.1 < N₀ * N₁ := by
      have : i * N₁ + N₁ ≤ N₀ * N₁ := by
        have := Nat.mul_le_mul_right N₁ hi
        linarith
      omega
    have hmul2 : (2 * l + 2) * (N₀ * N₁ + 1) ≤ (2 * (l + 1)) * (N₀ * N₁ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | blackCardToWhiteExit l i hi h1 =>
    simp only [scheduleTopoRank]
    have hl : l.1 < kHat - 1 := l.2
    have hmul : (2 * l.1 + 2) * (N₀ * N₁ + 1) ≤ 2 * (kHat - 1) * (N₀ * N₁ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hprod : i * N₁ + (N₁ - 1) < N₀ * N₁ := by
      have : i * N₁ + N₁ ≤ N₀ * N₁ := by
        have := Nat.mul_le_mul_right N₁ hi
        linarith
      omega
    have hmul_exp : (2 * l.1 + 1) * (N₀ * N₁ + 1) + (N₀ * N₁ + 1) =
        (2 * l.1 + 2) * (N₀ * N₁ + 1) := by
      ring
    omega
  | whiteCardToBlackExit l h0 j hj =>
    simp only [scheduleTopoRank]
    have hl : l.1 < kHat - 1 := l.2
    have hmul : (2 * l.1 + 1) * (N₀ * N₁ + 1) ≤ 2 * (kHat - 1) * (N₀ * N₁ + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hprod : (N₀ - 1) * N₁ + j < N₀ * N₁ := by
      have h1 : (N₀ - 1) * N₁ + N₁ = N₀ * N₁ := by
        calc (N₀ - 1) * N₁ + N₁ = (N₀ - 1 + 1) * N₁ := by ring
        _ = N₀ * N₁ := by rw [Nat.sub_add_cancel h0]
      omega
    nlinarith
  | whiteExitStep _ _ _ => simp [scheduleTopoRank]
  | blackExitStep _ _ _ => simp [scheduleTopoRank]
  | whiteExitToSink l h0 =>
    simp only [scheduleTopoRank]
    have hl : l.1 < kHat - 1 := l.2
    have hmul : (l.1 + 1) * (N₀ + N₁ + 1) ≤ (kHat - 1) * (N₀ + N₁ + 1) :=
      Nat.mul_le_mul_right _ hl
    have hmul' : l.1 * (N₀ + N₁ + 1) + (N₀ + N₁ + 1) ≤ (kHat - 1) * (N₀ + N₁ + 1) := by
      nlinarith
    omega
  | blackExitToSink l h1 =>
    simp only [scheduleTopoRank]
    have hl : l.1 < kHat - 1 := l.2
    have hmul : (l.1 + 1) * (N₀ + N₁ + 1) ≤ (kHat - 1) * (N₀ + N₁ + 1) :=
      Nat.mul_le_mul_right _ hl
    have hmul' : l.1 * (N₀ + N₁ + 1) + (N₀ + N₁ + 1) ≤ (kHat - 1) * (N₀ + N₁ + 1) := by
      nlinarith
    omega
  | layerSinkToTarget l =>
    simp only [scheduleTopoRank]
    have hl : l.1 < kHat - 1 := l.2
    omega

/-- Explicit computable topological ordering of all vertices of `ScheduleGraphVertex N₀ N₁ kHat`. -/
def scheduleTopoVertices (N₀ N₁ kHat : ℕ) : List (ScheduleGraphVertex N₀ N₁ kHat) :=
  [.source] ++
    (List.finRange N₀).map .whiteEntry ++
    (List.finRange N₁).map .blackEntry ++
    ((List.finRange (kHat - 1)).flatMap fun l ↦
      ((List.finRange N₀).flatMap fun i ↦
        (List.finRange N₁).map fun j ↦ .card l false i j) ++
      ((List.finRange N₀).flatMap fun i ↦
        (List.finRange N₁).map fun j ↦ .card l true i j)) ++
    ((List.finRange (kHat - 1)).flatMap fun l ↦
      (List.finRange N₀).map (.whiteExit l) ++
      (List.finRange N₁).map (.blackExit l)) ++
    (List.finRange (kHat - 1)).map .layerSink ++
    [.target]

/-- Every vertex belongs to `scheduleTopoVertices N₀ N₁ kHat`. -/
theorem mem_scheduleTopoVertices {N₀ N₁ kHat : ℕ}
    (v : ScheduleGraphVertex N₀ N₁ kHat) :
    v ∈ scheduleTopoVertices N₀ N₁ kHat := by
  cases v with
  | card l c i j => cases c <;> simp [scheduleTopoVertices]
  | _ => simp [scheduleTopoVertices]

private lemma pairwise_finRange_lt (n : ℕ) :
    (List.finRange n).Pairwise (fun (a b : Fin n) ↦ a.1 < b.1) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- Vertices in `scheduleTopoVertices N₀ N₁ kHat` are ordered in nondecreasing `scheduleTopoRank`
order. -/
theorem scheduleTopoVertices_pairwise_rank (N₀ N₁ kHat : ℕ) :
    (scheduleTopoVertices N₀ N₁ kHat).Pairwise
      (fun u v ↦ scheduleTopoRank N₀ N₁ kHat u ≤ scheduleTopoRank N₀ N₁ kHat v) := by
  let rk := scheduleTopoRank N₀ N₁ kHat
  have hcard_blk : ∀ (l : Fin (kHat - 1)) (c : Bool),
      ((List.finRange N₀).flatMap fun i ↦
        (List.finRange N₁).map fun j ↦ ScheduleGraphVertex.card l c i j).Pairwise
        (fun u v ↦ rk u ≤ rk v) := by
    intro l c
    refine List.pairwise_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · refine List.pairwise_map.mpr ((pairwise_finRange_lt N₁).imp fun {a b} hab ↦ ?_)
      cases c <;> simp [rk, scheduleTopoRank] <;> omega
    · refine (pairwise_finRange_lt N₀).imp fun {i₁ i₂} hi u hu v hv ↦ ?_
      simp only [List.mem_map, List.mem_finRange, true_and] at hu hv
      rcases hu with ⟨j₁, rfl⟩
      rcases hv with ⟨j₂, rfl⟩
      have h1 : (i₁.1 + 1) * N₁ ≤ i₂.1 * N₁ := Nat.mul_le_mul_right N₁ hi
      cases c <;> simp only [rk, scheduleTopoRank] <;> nlinarith [j₁.2, j₂.2]
  have hcards : ((List.finRange (kHat - 1)).flatMap fun l ↦
      ((List.finRange N₀).flatMap fun i ↦
        (List.finRange N₁).map fun j ↦ ScheduleGraphVertex.card l false i j) ++
      ((List.finRange N₀).flatMap fun i ↦
        (List.finRange N₁).map fun j ↦ ScheduleGraphVertex.card l true i j)).Pairwise
      (fun u v ↦ rk u ≤ rk v) := by
    refine List.pairwise_flatMap.mpr ⟨fun l _ ↦ ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨hcard_blk l false, hcard_blk l true, fun u hu v hv ↦ ?_⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hu hv
      rcases hu with ⟨i₁, j₁, rfl⟩
      rcases hv with ⟨i₂, j₂, rfl⟩
      simp only [rk, scheduleTopoRank]
      have : i₁.1 * N₁ + j₁.1 < N₀ * N₁ + 1 := by
        have : (i₁.1 + 1) * N₁ ≤ N₀ * N₁ := Nat.mul_le_mul_right N₁ i₁.2
        nlinarith [j₁.2]
      nlinarith
    · refine (pairwise_finRange_lt (kHat - 1)).imp fun {l₁ l₂} hl u hu v hv ↦ ?_
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hu hv
      have hu_ub : rk u ≤ 1 + N₀ + N₁ + (2 * l₁.1 + 1) * (N₀ * N₁ + 1) + N₀ * N₁ := by
        cases u <;> simp only [ScheduleGraphVertex.card.injEq, reduceCtorEq,
          exists_false, or_self] at hu
        · rename_i l c _ _
          rcases hu with ⟨i, j, rfl, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl, rfl⟩
          · have : i.1 * N₁ + j.1 ≤ N₀ * N₁ := by nlinarith [i.2, j.2]
            have : (2 * l₁.1) * (N₀ * N₁ + 1) ≤ (2 * l₁.1 + 1) * (N₀ * N₁ + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [rk, scheduleTopoRank]; omega
          · have : i.1 * N₁ + j.1 ≤ N₀ * N₁ := by nlinarith [i.2, j.2]
            simp only [rk, scheduleTopoRank]; omega
      have hv_lb : 1 + N₀ + N₁ + (2 * l₂.1) * (N₀ * N₁ + 1) ≤ rk v := by
        cases v <;> simp only [ScheduleGraphVertex.card.injEq, reduceCtorEq,
          exists_false, or_self] at hv
        · rename_i l c _ _
          rcases hv with ⟨i, j, rfl, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl, rfl⟩
          · simp only [rk, scheduleTopoRank]; omega
          · have : (2 * l₂.1) * (N₀ * N₁ + 1) ≤ (2 * l₂.1 + 1) * (N₀ * N₁ + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [rk, scheduleTopoRank]; omega
      have hmid : (2 * l₁.1 + 1) * (N₀ * N₁ + 1) + N₀ * N₁ ≤ (2 * l₂.1) * (N₀ * N₁ + 1) := by
        have : (2 * l₁.1 + 2) * (N₀ * N₁ + 1) ≤ (2 * l₂.1) * (N₀ * N₁ + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      exact hu_ub.trans (Nat.le_trans (by omega) hv_lb)
  have hexits : ((List.finRange (kHat - 1)).flatMap fun l ↦
      (List.finRange N₀).map (.whiteExit l) ++
      (List.finRange N₁).map (.blackExit l)).Pairwise (fun u v ↦ rk u ≤ rk v) := by
    refine List.pairwise_flatMap.mpr ⟨fun l _ ↦ ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨?_, ?_, fun u hu v hv ↦ ?_⟩
      · exact List.pairwise_map.mpr ((pairwise_finRange_lt N₀).imp fun {a b} hab ↦ by
          simp [rk, scheduleTopoRank]; omega)
      · exact List.pairwise_map.mpr ((pairwise_finRange_lt N₁).imp fun {a b} hab ↦ by
          simp [rk, scheduleTopoRank]; omega)
      · simp only [List.mem_map, List.mem_finRange, true_and] at hu hv
        rcases hu with ⟨i, rfl⟩
        rcases hv with ⟨j, rfl⟩
        simp only [rk, scheduleTopoRank]; omega
    · refine (pairwise_finRange_lt (kHat - 1)).imp fun {l₁ l₂} hl u hu v hv ↦ ?_
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu hv
      have hu_ub : rk u ≤ 1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) +
          l₁.1 * (N₀ + N₁ + 1) + (N₀ + N₁) := by
        rcases hu with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> simp only [rk, scheduleTopoRank] <;> omega
      have hv_lb : 1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) +
          l₂.1 * (N₀ + N₁ + 1) ≤ rk v := by
        rcases hv with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> simp only [rk, scheduleTopoRank] <;> omega
      have hmid : (l₁.1 + 1) * (N₀ + N₁ + 1) ≤ l₂.1 * (N₀ + N₁ + 1) :=
        Nat.mul_le_mul_right _ hl
      nlinarith
  have hsinks : ((List.finRange (kHat - 1)).map
      (ScheduleGraphVertex.layerSink (N₀ := N₀) (N₁ := N₁))).Pairwise
      (fun u v ↦ rk u ≤ rk v) :=
    List.pairwise_map.mpr ((pairwise_finRange_lt (kHat - 1)).imp fun {a b} hab ↦ by
      simp [rk, scheduleTopoRank]; omega)
  have hwe : ((List.finRange N₀).map
      (ScheduleGraphVertex.whiteEntry (N₁ := N₁) (kHat := kHat))).Pairwise
      (fun u v ↦ rk u ≤ rk v) :=
    List.pairwise_map.mpr ((pairwise_finRange_lt N₀).imp fun {a b} hab ↦ by
      simp [rk, scheduleTopoRank]; omega)
  have hbe : ((List.finRange N₁).map
      (ScheduleGraphVertex.blackEntry (N₀ := N₀) (kHat := kHat))).Pairwise
      (fun u v ↦ rk u ≤ rk v) :=
    List.pairwise_map.mpr ((pairwise_finRange_lt N₁).imp fun {a b} hab ↦ by
      simp [rk, scheduleTopoRank]; omega)
  simp only [scheduleTopoVertices, List.append_assoc]
  refine List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, ?_, fun u hu v hv ↦ ?_⟩
  · refine List.pairwise_append.mpr ⟨hwe, ?_, fun u hu v hv ↦ ?_⟩
    · refine List.pairwise_append.mpr ⟨hbe, ?_, fun u hu v hv ↦ ?_⟩
      · refine List.pairwise_append.mpr ⟨hcards, ?_, fun u hu v hv ↦ ?_⟩
        · refine List.pairwise_append.mpr ⟨hexits, ?_, fun u hu v hv ↦ ?_⟩
          · refine List.pairwise_append.mpr
              ⟨hsinks, List.pairwise_singleton _ _, fun u hu v hv ↦ ?_⟩
            simp only [List.mem_map, List.mem_finRange, true_and] at hu
            simp only [List.mem_singleton] at hv
            rcases hu with ⟨l, rfl⟩; subst hv
            simp only [scheduleTopoRank]; omega
          · simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
              true_and] at hu
            have hu_ub : rk u ≤ 1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) +
                (kHat - 1) * (N₀ + N₁ + 1) := by
              cases u <;> simp only [ScheduleGraphVertex.whiteExit.injEq,
                ScheduleGraphVertex.blackExit.injEq, reduceCtorEq, exists_false,
                or_self] at hu
              · rename_i l i
                have : (l.1 + 1) * (N₀ + N₁ + 1) ≤ (kHat - 1) * (N₀ + N₁ + 1) :=
                  Nat.mul_le_mul_right _ l.2
                simp only [rk, scheduleTopoRank]; nlinarith [i.2]
              · rename_i l j
                have : (l.1 + 1) * (N₀ + N₁ + 1) ≤ (kHat - 1) * (N₀ + N₁ + 1) :=
                  Nat.mul_le_mul_right _ l.2
                simp only [rk, scheduleTopoRank]; nlinarith [j.2]
            have hv_lb : 1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) +
                (kHat - 1) * (N₀ + N₁ + 1) ≤ rk v := by
              cases v <;> simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
                List.mem_singleton, ScheduleGraphVertex.layerSink.injEq, reduceCtorEq,
                exists_false, or_self] at hv <;> simp only [rk, scheduleTopoRank] <;> omega
            exact hu_ub.trans hv_lb
        · simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
            true_and] at hu
          have hu_ub : rk u ≤ 1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) := by
            cases u <;> simp only [ScheduleGraphVertex.card.injEq, reduceCtorEq,
              exists_false, or_self] at hu
            · rename_i l c i j
              cases c
              · have : (2 * l.1 + 1) * (N₀ * N₁ + 1) ≤ 2 * (kHat - 1) * (N₀ * N₁ + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                have : i.1 * N₁ + j.1 ≤ N₀ * N₁ := by nlinarith [i.2, j.2]
                simp only [rk, scheduleTopoRank]; nlinarith
              · have : (2 * l.1 + 2) * (N₀ * N₁ + 1) ≤ 2 * (kHat - 1) * (N₀ * N₁ + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                have : i.1 * N₁ + j.1 ≤ N₀ * N₁ := by nlinarith [i.2, j.2]
                simp only [rk, scheduleTopoRank]; nlinarith
          have hv_lb : 1 + N₀ + N₁ + 2 * (kHat - 1) * (N₀ * N₁ + 1) ≤ rk v := by
            cases v <;> simp only [List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_finRange, true_and, List.mem_singleton,
              ScheduleGraphVertex.whiteExit.injEq, ScheduleGraphVertex.blackExit.injEq,
              ScheduleGraphVertex.layerSink.injEq, reduceCtorEq,
              exists_false, or_self] at hv
            · rename_i l i; simp only [rk, scheduleTopoRank]; omega
            · rename_i l j; simp only [rk, scheduleTopoRank]; omega
            · simp only [rk, scheduleTopoRank]; omega
            · simp only [rk, scheduleTopoRank]; omega
          exact hu_ub.trans hv_lb
      · simp only [List.mem_map, List.mem_finRange, true_and] at hu
        rcases hu with ⟨j, rfl⟩
        have hu_ub : rk (.blackEntry j) ≤ 1 + N₀ + N₁ := by
          simp only [rk, scheduleTopoRank]; omega
        have hv_lb : 1 + N₀ + N₁ ≤ rk v := by
          cases v <;> simp only [List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_finRange, true_and, List.mem_singleton,
            ScheduleGraphVertex.card.injEq, ScheduleGraphVertex.whiteExit.injEq,
            ScheduleGraphVertex.blackExit.injEq, ScheduleGraphVertex.layerSink.injEq,
            reduceCtorEq, exists_false, or_self] at hv
          · rename_i l c i j'; cases c <;> simp only [rk, scheduleTopoRank] <;> omega
          · simp only [rk, scheduleTopoRank]; omega
          · simp only [rk, scheduleTopoRank]; omega
          · simp only [rk, scheduleTopoRank]; omega
          · simp only [rk, scheduleTopoRank]; omega
        exact hu_ub.trans hv_lb
    · simp only [List.mem_map, List.mem_finRange, true_and] at hu
      rcases hu with ⟨i, rfl⟩
      have hu_ub : rk (.whiteEntry i) ≤ 1 + N₀ := by simp only [rk, scheduleTopoRank]; omega
      have hv_lb : 1 + N₀ ≤ rk v := by
        cases v <;> simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and, List.mem_singleton,
          ScheduleGraphVertex.blackEntry.injEq, ScheduleGraphVertex.card.injEq,
          ScheduleGraphVertex.whiteExit.injEq, ScheduleGraphVertex.blackExit.injEq,
          ScheduleGraphVertex.layerSink.injEq, reduceCtorEq,
          exists_false, or_self] at hv
        · simp only [rk, scheduleTopoRank]; omega
        · rename_i l c i' j; cases c <;> simp only [rk, scheduleTopoRank] <;> omega
        · simp only [rk, scheduleTopoRank]; omega
        · simp only [rk, scheduleTopoRank]; omega
        · simp only [rk, scheduleTopoRank]; omega
        · simp only [rk, scheduleTopoRank]; omega
      exact hu_ub.trans hv_lb
  · simp only [List.mem_singleton] at hu
    subst hu
    simp [scheduleTopoRank]

/-- Single-edge relaxation step in the constructive DAG shortest-path DP. -/
def relaxEdgeDP {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K] [DecidableLE K]
    (s : ScheduleGraphVertex N₀ N₁ kHat)
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    (u : ScheduleGraphVertex N₀ N₁ kHat) (du : K) (pu : Quiver.Path s u)
    (dp : ∀ v, Option (K × Quiver.Path s v))
    (edge : Σ w, u ⟶ w) : ∀ v, Option (K × Quiver.Path s v) :=
  fun v ↦
    if hv : edge.1 = v then
      let dNew := du + c edge.2
      let pNew : Quiver.Path s v := hv ▸ pu.cons edge.2
      match dp v with
      | none => some (dNew, pNew)
      | some (dOld, pOld) => if dNew ≤ dOld then some (dNew, pNew) else some (dOld, pOld)
    else dp v

/-- Single-vertex relaxation step in the constructive DAG shortest-path DP. -/
def relaxVertexDP {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K] [DecidableLE K]
    (s : ScheduleGraphVertex N₀ N₁ kHat)
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    (dp : ∀ v, Option (K × Quiver.Path s v))
    (u : ScheduleGraphVertex N₀ N₁ kHat) : ∀ v, Option (K × Quiver.Path s v) :=
  match dp u with
  | none => dp
  | some (du, pu) =>
      (scheduleGraphOutEdges N₀ N₁ kHat u).foldl (relaxEdgeDP s c u du pu) dp

/-- **Constructive DAG shortest-path DP** on `ScheduleGraphVertex N₀ N₁ kHat` (with zero
`Classical.choose`): iterates `relaxVertexDP` in topological order `scheduleTopoVertices`. -/
def shortestPathDAG {N₀ N₁ kHat : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [DecidableLE K]
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    (s v : ScheduleGraphVertex N₀ N₁ kHat) : Option (K × Quiver.Path s v) :=
  let dp₀ : ∀ w, Option (K × Quiver.Path s w) :=
    fun w ↦ if hw : w = s then some (0, hw ▸ .nil) else none
  (scheduleTopoVertices N₀ N₁ kHat).foldl (relaxVertexDP s c) dp₀ v

private lemma relaxEdgeDP_sound {N₀ N₁ kHat : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {u : ScheduleGraphVertex N₀ N₁ kHat} {du : K} {pu : Quiver.Path s u}
    (hpu : pu.addWeight c = du)
    {dp : ∀ v, Option (K × Quiver.Path s v)}
    (hdp : ∀ v d p, dp v = some (d, p) → p.addWeight c = d)
    (edge : Σ w, u ⟶ w) :
    ∀ v d p, relaxEdgeDP s c u du pu dp edge v = some (d, p) → p.addWeight c = d := by
  intro v d p hv
  simp only [relaxEdgeDP] at hv
  split_ifs at hv with hw
  · subst hw
    cases hprev : dp edge.1 with
    | none =>
      simp only [hprev, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      simp [Quiver.Path.addWeight_cons, hpu]
    | some val =>
      rcases val with ⟨dOld, pOld⟩
      simp only [hprev] at hv
      split_ifs at hv with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        simp [Quiver.Path.addWeight_cons, hpu]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        exact hdp edge.1 dOld pOld hprev
  · exact hdp v d p hv

private lemma relaxEdgeDP_mono {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {u : ScheduleGraphVertex N₀ N₁ kHat} {du : K} {pu : Quiver.Path s u}
    {dp : ∀ v, Option (K × Quiver.Path s v)}
    (edge : Σ w, u ⟶ w) (v : ScheduleGraphVertex N₀ N₁ kHat) {d : K} {p : Quiver.Path s v}
    (hd : dp v = some (d, p)) :
    ∃ d' p', relaxEdgeDP s c u du pu dp edge v = some (d', p') ∧ d' ≤ d := by
  simp only [relaxEdgeDP]
  split_ifs with hv
  · rw [hd]
    dsimp only
    split_ifs with hle
    · exact ⟨_, _, rfl, hle⟩
    · exact ⟨d, p, rfl, le_rfl⟩
  · exact ⟨d, p, hd, le_rfl⟩

private lemma relaxEdgeDP_eq_of_lt_rank {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {u : ScheduleGraphVertex N₀ N₁ kHat} {du : K} {pu : Quiver.Path s u}
    (dp : ∀ v, Option (K × Quiver.Path s v))
    (edge : Σ w, u ⟶ w) {v : ScheduleGraphVertex N₀ N₁ kHat}
    (hv : scheduleTopoRank N₀ N₁ kHat v ≤ scheduleTopoRank N₀ N₁ kHat u) :
    relaxEdgeDP s c u du pu dp edge v = dp v := by
  simp only [relaxEdgeDP]
  split_ifs with hweq
  · exfalso
    have hlt := scheduleTopoRank_lt edge.2
    rw [hweq] at hlt
    omega
  · rfl

private lemma relaxEdgeDP_hits {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {u : ScheduleGraphVertex N₀ N₁ kHat} {du : K} {pu : Quiver.Path s u}
    (dp : ∀ w, Option (K × Quiver.Path s w))
    {v : ScheduleGraphVertex N₀ N₁ kHat} (e : u ⟶ v) :
    ∃ d' p', relaxEdgeDP s c u du pu dp ⟨v, e⟩ v = some (d', p') ∧ d' ≤ du + c e := by
  simp only [relaxEdgeDP, ↓reduceDIte]
  cases dp v with
  | none => exact ⟨_, _, rfl, le_rfl⟩
  | some val =>
    dsimp only
    split_ifs with hle
    · exact ⟨_, _, rfl, le_rfl⟩
    · exact ⟨val.1, val.2, rfl, le_of_not_ge hle⟩

private lemma relaxVertexDP_sound {N₀ N₁ kHat : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {dp : ∀ v, Option (K × Quiver.Path s v)}
    (hdp : ∀ v d p, dp v = some (d, p) → p.addWeight c = d)
    (u : ScheduleGraphVertex N₀ N₁ kHat) :
    ∀ v d p, relaxVertexDP s c dp u v = some (d, p) → p.addWeight c = d := by
  cases hdu : dp u with
  | none =>
    simp only [relaxVertexDP, hdu]
    exact hdp
  | some val =>
    rcases val with ⟨du, pu⟩
    simp only [relaxVertexDP, hdu]
    have hpu : pu.addWeight c = du := hdp u du pu hdu
    suffices h : ∀ (es : List (Σ w, u ⟶ w)) (dp₀ : ∀ v, Option (K × Quiver.Path s v)),
        (∀ v d p, dp₀ v = some (d, p) → p.addWeight c = d) →
        ∀ v d p, es.foldl (relaxEdgeDP s c u du pu) dp₀ v = some (d, p) → p.addWeight c = d from
      h _ dp hdp
    intro es
    induction es with
    | nil => intro dp₀ hdp₀; exact hdp₀
    | cons hd tl ih =>
      intro dp₀ hdp₀
      exact ih _ (relaxEdgeDP_sound c hpu hdp₀ hd)

private lemma relaxVertexDP_mono {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    (dp : ∀ v, Option (K × Quiver.Path s v)) (u v : ScheduleGraphVertex N₀ N₁ kHat)
    {d : K} {p : Quiver.Path s v} (hd : dp v = some (d, p)) :
    ∃ d' p', relaxVertexDP s c dp u v = some (d', p') ∧ d' ≤ d := by
  cases hdu : dp u with
  | none => simp [relaxVertexDP, hdu, hd]
  | some val =>
    rcases val with ⟨du, pu⟩
    simp only [relaxVertexDP, hdu]
    suffices h : ∀ (es : List (Σ w, u ⟶ w)) (dp₀ : ∀ w, Option (K × Quiver.Path s w)),
        (∃ d₀ p₀, dp₀ v = some (d₀, p₀) ∧ d₀ ≤ d) →
        ∃ d' p', es.foldl (relaxEdgeDP s c u du pu) dp₀ v = some (d', p') ∧ d' ≤ d from
      h _ dp ⟨d, p, hd, le_rfl⟩
    intro es
    induction es with
    | nil => intro dp₀ h; exact h
    | cons hd tl ih =>
      intro dp₀ ⟨d₀, p₀, h0, hle⟩
      obtain ⟨d₁, p₁, h1, hle1⟩ := relaxEdgeDP_mono c hd v h0
      exact ih _ ⟨d₁, p₁, h1, hle1.trans hle⟩

private lemma relaxVertexDP_eq_of_le_rank {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    (dp : ∀ w, Option (K × Quiver.Path s w))
    {u v : ScheduleGraphVertex N₀ N₁ kHat}
    (hv : scheduleTopoRank N₀ N₁ kHat v ≤ scheduleTopoRank N₀ N₁ kHat u) :
    relaxVertexDP s c dp u v = dp v := by
  cases hdu : dp u with
  | none => simp [relaxVertexDP, hdu]
  | some val =>
    rcases val with ⟨du, pu⟩
    simp only [relaxVertexDP, hdu]
    suffices h : ∀ (es : List (Σ w, u ⟶ w)) (dp₀ : ∀ w, Option (K × Quiver.Path s w)),
        es.foldl (relaxEdgeDP s c u du pu) dp₀ v = dp₀ v from
      h _ dp
    intro es
    induction es with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro dp₀
      rw [List.foldl_cons, ih, relaxEdgeDP_eq_of_lt_rank c dp₀ hd hv]

private lemma relaxVertexDP_edge {N₀ N₁ kHat : ℕ} {K : Type*} [Add K] [LinearOrder K]
    [DecidableLE K] {s : ScheduleGraphVertex N₀ N₁ kHat}
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    (dp : ∀ w, Option (K × Quiver.Path s w))
    {u v : ScheduleGraphVertex N₀ N₁ kHat} (e : u ⟶ v)
    {du : K} {pu : Quiver.Path s u} (hdu : dp u = some (du, pu)) :
    ∃ d' p', relaxVertexDP s c dp u v = some (d', p') ∧ d' ≤ du + c e := by
  simp only [relaxVertexDP, hdu]
  have hmem := mem_scheduleGraphOutEdges e
  suffices h : ∀ (es : List (Σ w, u ⟶ w)) (dp₀ : ∀ w, Option (K × Quiver.Path s w)),
      (⟨v, e⟩ : Σ w, u ⟶ w) ∈ es →
      ∃ d' p', es.foldl (relaxEdgeDP s c u du pu) dp₀ v = some (d', p') ∧ d' ≤ du + c e from
    h _ dp hmem
  intro es
  induction es with
  | nil => intro _ hm; simp at hm
  | cons hd tl ih =>
    intro dp₀ hm
    rcases List.mem_cons.mp hm with rfl | htl
    · obtain ⟨d₁, p₁, h1, hle1⟩ := relaxEdgeDP_hits c dp₀ e
      suffices hm2 : ∀ (es' : List (Σ w, u ⟶ w)) (dp₁ : ∀ w, Option (K × Quiver.Path s w)),
          (∃ d₀ p₀, dp₁ v = some (d₀, p₀) ∧ d₀ ≤ du + c e) →
          ∃ d' p', es'.foldl (relaxEdgeDP s c u du pu) dp₁ v = some (d', p') ∧ d' ≤ du + c e by
        exact hm2 tl _ ⟨d₁, p₁, h1, hle1⟩
      intro es'
      induction es' with
      | nil => intro _ h0; exact h0
      | cons hd' tl' ih' =>
        intro dp₁ ⟨d₀, p₀, h0, hle0⟩
        obtain ⟨d₂, p₂, h2, hle2⟩ := relaxEdgeDP_mono c hd' v h0
        exact ih' _ ⟨d₂, p₂, h2, hle2.trans hle0⟩
    · exact ih _ htl

/-- **Soundness of `shortestPathDAG`**: any path returned by `shortestPathDAG c s v` has total
arc weight equal to its reported distance `d`. -/
theorem shortestPathDAG_sound {N₀ N₁ kHat : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [DecidableLE K]
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {s v : ScheduleGraphVertex N₀ N₁ kHat} {d : K} {p : Quiver.Path s v}
    (hp : shortestPathDAG c s v = some (d, p)) :
    p.addWeight c = d := by
  let dp₀ : ∀ w, Option (K × Quiver.Path s w) :=
    fun w ↦ if hw : w = s then some (0, hw ▸ .nil) else none
  have h0 : ∀ w d₀ p₀, dp₀ w = some (d₀, p₀) → p₀.addWeight c = d₀ := by
    intro w d₀ p₀ hw
    dsimp only [dp₀] at hw
    split_ifs at hw with hws
    · subst hws
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      simp
  suffices h : ∀ (vs : List (ScheduleGraphVertex N₀ N₁ kHat))
      (dp : ∀ w, Option (K × Quiver.Path s w)),
      (∀ w d₀ p₀, dp w = some (d₀, p₀) → p₀.addWeight c = d₀) →
      ∀ w d₀ p₀, vs.foldl (relaxVertexDP s c) dp w = some (d₀, p₀) → p₀.addWeight c = d₀ from
    h _ dp₀ h0 v d p hp
  intro vs
  induction vs with
  | nil => intro _ hdp; exact hdp
  | cons hd tl ih =>
    intro dp hdp
    exact ih _ (relaxVertexDP_sound c hdp hd)

/-- **Optimality of `shortestPathDAG`**: for every walk `q : Quiver.Path s v`, `shortestPathDAG`
returns `some (d, p)` with `d ≤ q.addWeight c` (hence `p.addWeight c ≤ q.addWeight c`). -/
theorem shortestPathDAG_le {N₀ N₁ kHat : ℕ} {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] [DecidableLE K]
    (c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K)
    {s v : ScheduleGraphVertex N₀ N₁ kHat} (q : Quiver.Path s v) :
    ∃ d p, shortestPathDAG c s v = some (d, p) ∧ d ≤ q.addWeight c := by
  let rk := scheduleTopoRank N₀ N₁ kHat
  let dp₀ : ∀ w, Option (K × Quiver.Path s w) :=
    fun w ↦ if hw : w = s then some (0, hw ▸ .nil) else none
  have hfold_mono : ∀ (vs : List (ScheduleGraphVertex N₀ N₁ kHat))
      (dp : ∀ w, Option (K × Quiver.Path s w)) (w : ScheduleGraphVertex N₀ N₁ kHat)
      {d : K} {p : Quiver.Path s w},
      dp w = some (d, p) →
      ∃ d' p', vs.foldl (relaxVertexDP s c) dp w = some (d', p') ∧ d' ≤ d := by
    intro vs
    induction vs with
    | nil => intro dp w d p hdp; exact ⟨d, p, hdp, le_rfl⟩
    | cons hd tl ih =>
      intro dp w d p hdp
      obtain ⟨d₁, p₁, h1, hle1⟩ := relaxVertexDP_mono c dp hd w hdp
      obtain ⟨d₂, p₂, h2, hle2⟩ := ih _ w h1
      exact ⟨d₂, p₂, h2, hle2.trans hle1⟩
  have hfold_stable : ∀ (vs : List (ScheduleGraphVertex N₀ N₁ kHat))
      (dp : ∀ w, Option (K × Quiver.Path s w)) (w : ScheduleGraphVertex N₀ N₁ kHat),
      (∀ x ∈ vs, rk w ≤ rk x) →
      vs.foldl (relaxVertexDP s c) dp w = dp w := by
    intro vs
    induction vs with
    | nil => intro _ _ _; rfl
    | cons hd tl ih =>
      intro dp w hle
      rw [List.foldl_cons, ih _ w (fun x hx ↦ hle x (List.mem_cons_of_mem hd hx)),
        relaxVertexDP_eq_of_le_rank c dp (hle hd List.mem_cons_self)]
  induction q with
  | nil =>
    have hs : dp₀ s = some (0, .nil) := by simp [dp₀]
    simpa [shortestPathDAG, Quiver.Path.addWeight_nil] using
      hfold_mono (scheduleTopoVertices N₀ N₁ kHat) dp₀ s hs
  | @cons u w q' e ih =>
    obtain ⟨du, pu, hdu_end, hdu_le⟩ := ih
    obtain ⟨pref, suf, hsplit⟩ := List.mem_iff_append.mp (mem_scheduleTopoVertices u)
    have hpair : (pref ++ u :: suf).Pairwise (fun a b ↦ rk a ≤ rk b) := by
      rw [← hsplit]; exact scheduleTopoVertices_pairwise_rank N₀ N₁ kHat
    have hsuf_ge : ∀ x ∈ u :: suf, rk u ≤ rk x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_suf
      · exact le_rfl
      · have hp2 := (List.pairwise_append.mp hpair).2.1
        exact (List.pairwise_cons.mp hp2).1 x hx_suf
    have hdu_at_u : pref.foldl (relaxVertexDP s c) dp₀ u = some (du, pu) := by
      have hstab := hfold_stable (u :: suf) (pref.foldl (relaxVertexDP s c) dp₀) u hsuf_ge
      rw [← hstab, ← List.foldl_append, ← hsplit]
      exact hdu_end
    obtain ⟨d₁, p₁, h1, hle1⟩ :=
      relaxVertexDP_edge c (pref.foldl (relaxVertexDP s c) dp₀) e hdu_at_u
    obtain ⟨d₂, p₂, h2, hle2⟩ := hfold_mono suf _ w h1
    refine ⟨d₂, p₂, ?_, ?_⟩
    · simpa [shortestPathDAG, hsplit, List.foldl_append, List.foldl_cons] using h2
    · rw [Quiver.Path.addWeight_cons]
      exact hle2.trans (hle1.trans (add_le_add hdu_le le_rfl))

/-- On any vertex `v` reachable from `s`, `shortestPathDAG` computes a walk realizing
`Quiver.shortestPathDist`. -/
theorem shortestPathDAG_eq_shortestPathDist {N₀ N₁ kHat : ℕ} {K : Type*}
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] [DecidableLE K]
    {c : ∀ {u v : ScheduleGraphVertex N₀ N₁ kHat}, (u ⟶ v) → K}
    (hc : Quiver.IsConservativeWeight c)
    {s v : ScheduleGraphVertex N₀ N₁ kHat} (hreach : Nonempty (Quiver.Path s v)) :
    ∃ d p, shortestPathDAG c s v = some (d, p) ∧
      ((p.addWeight c : K) : WithTop K) = Quiver.shortestPathDist c s v := by
  obtain ⟨q⟩ := hreach
  obtain ⟨d, p, hp, _⟩ := shortestPathDAG_le c q
  have hsound := shortestPathDAG_sound c hp
  refine ⟨d, p, hp, le_antisymm ?_ (hc.shortestPathDist_le_addWeight p)⟩
  rw [hc.le_shortestPathDist_iff]
  intro q'
  obtain ⟨d', p', hp', hq'⟩ := shortestPathDAG_le c q'
  rw [hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  rcases hp' with ⟨rfl, _⟩
  exact WithTop.coe_le_coe.mpr (hsound.symm ▸ hq')

attribute [nolint defsWithUnderscore]
  scheduleGraphOutEdges
  instFintypeHomScheduleGraphVertex
  scheduleGraphEdgeCount
  scheduleTopoRank
  scheduleTopoVertices
  relaxEdgeDP
  relaxVertexDP
  shortestPathDAG

end Papers.arxiv_2507_20611
