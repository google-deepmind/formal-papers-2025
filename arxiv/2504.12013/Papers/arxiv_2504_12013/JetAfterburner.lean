module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krause, Lars Gottesbüren, Nikolai
   Maas, "Deterministic Parallel High-Quality Hypergraph Partitioning", arXiv:2504.12013v2,
   https://arxiv.org/abs/2504.12013v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Papers.arxiv_2504_12013.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Deterministic Jet Refinement and Hypergraph-Afterburner

This module formalizes Sections 3.1–3.2 (`\label{sec:detjet}`, `\label{sec:jet-overview}`,
Algorithm 1 `alg:jet-overview`, and Algorithm 2 `alg:hyp-ab-improved`, `main.tex:337-475`) of
Krause–Gottesbüren–Maas, *Deterministic Parallel High-Quality Hypergraph Partitioning*
(`arXiv:2504.12013`).

## Main definitions

- `Papers.«arxiv-2504.12013».WeightedHypergraph.vertexAffinity`, `passesTemperature`,
  `moveCandidates`: affinity of a vertex to its current block (`∑_{e ∈ I(v) : |e ∩ V_s| > 1} ω(e)`)
  and the temperature-thresholded move candidate set `M` (`main.tex:386-388`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.applyMoveList`, `seqRecomputedGain`,
  `seqAfterburner`: sequential move execution in global FM-like gain order and the specification
  of the Jet afterburner (`main.tex:396-399`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.edgeAfterburnerPinCounts`,
  `edgeAfterburnerLoop`, `edgeAfterburnerContrib`, `hypergraphAfterburnerGain`,
  `hypergraphAfterburner`: Algorithm 2 (`Hypergraph-Afterburner`, `main.tex:417-447`).
- `Papers.«arxiv-2504.12013».PinOrderKey`, `pinOrderSort`, `afterburnerEdgeWork`,
  `afterburnerTotalWork`, `naiveAfterburnerWork`: deterministic gain-descending + ID-ascending
  merge sort via `Cslib.Algorithms.Lean.TimeM.mergeSort` and its work-complexity model
  (`main.tex:241-242, 433, 452, 471`).

## Main results

- `Papers.«arxiv-2504.12013».WeightedHypergraph.neg_vertexAffinity_le_moveGain`: every single-vertex
  move gain is bounded below by `-vertexAffinity`, showing why `τ ∈ [0, 1]` interpolates from
  non-negative gains (`τ = 0`) to all vertices (`τ = 1`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.edgeAfterburnerPinCounts_eq`: loop invariant showing
  Algorithm 2's pin-count array `φ_e` tracks exact sequentially updated pin counts.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.hypergraphAfterburnerGain_eq_seqRecomputedGain`
  and `hypergraphAfterburner_eq_seqAfterburner`: exact equivalence between Algorithm 2 and
  sequential move-order simulation.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.hypergraphAfterburnerGain_eq_sum_nonempty_inter`:
  skipping hyperedges with `e ∩ M = ∅` (`main.tex:472`) preserves every recomputed gain.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.hypergraphAfterburnerGain_foldl_perm`: parallel
  accumulation via atomic fetch-add over `E` is deterministic (invariant under any edge ordering).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.sum_hypergraphAfterburnerGain_eq_totalImprovement`:
  telescoping identity equating the sum of recomputed gains to the total `(λ - 1)` improvement.
- `Papers.«arxiv-2504.12013».pinOrderSort_eq_filter_global` and `afterburnerTotalWork_le`:
  sorting `e ∩ M` per hyperedge matches filtering the global sorted move order and incurs
  `O(∑_{e ∈ E} |e| log |e|)` work (strictly improving over naive `∑_{e ∈ E} |e|²` for `|e| ≥ 6`).
-/

public section

namespace Papers.arxiv_2504_12013

open scoped Finset

namespace WeightedHypergraph

/-! ### Section 3.1: Temperature-Thresholded Move Candidates (`main.tex:381-388`) -/

section Temperature

variable {V E : Type*} (H : WeightedHypergraph V E) {k : ℕ}

/-- Affinity of vertex `v` to its current block `V_s` (`s = π v`): sum of weights of incident
hyperedges having at least one other pin in `V_s` (`|e ∩ V_s| > 1`, `main.tex:386`). -/
noncomputable def vertexAffinity (π : V → Fin k) (v : V) : ℕ :=
  ∑ e ∈ (H.incNets v).filter fun e ↦ 1 < H.pinCount π e (π v), H.edgeWeight e

/-- Temperature threshold condition (`main.tex:386`):
`gain(v, t(v)) ≥ -τ * ∑_{e ∈ I(v) : |e ∩ V_s| > 1} ω(e)`. -/
def passesTemperature [DecidableEq V] (π t : V → Fin k) (τ : ℝ) (v : V) : Prop :=
  -(τ * (H.vertexAffinity π v : ℝ)) ≤ (H.moveGain π v (t v) : ℝ)

/-- Candidate set `M ⊆ V` of vertices passing the temperature threshold (`main.tex:381-388`). -/
noncomputable def moveCandidates [DecidableEq V] (π t : V → Fin k) (τ : ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ H.passesTemperature π t τ v) (Classical.decPred _) H.verts

/-- Membership characterization of `moveCandidates`. -/
theorem mem_moveCandidates_iff [DecidableEq V] (π t : V → Fin k) (τ : ℝ) {v : V} :
    v ∈ H.moveCandidates π t τ ↔ v ∈ H.verts ∧ H.passesTemperature π t τ v := by
  classical
  simp [moveCandidates]

/-- Worst-case gain lower bound: for every vertex `v` and every target block `b`, moving `v` to `b`
cannot worsen `(λ - 1)` by more than `vertexAffinity H π v` (`main.tex:386`). -/
theorem neg_vertexAffinity_le_moveGain [DecidableEq V] (π : V → Fin k) (v : V) (b : Fin k) :
    -(H.vertexAffinity π v : ℤ) ≤ H.moveGain π v b := by
  by_cases hst : π v = b
  · rw [← hst, H.moveGain_self]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · rw [H.moveGain_eq_sum_incEdges π v hst]
    unfold vertexAffinity
    rw [Finset.sum_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hv : v ∈ H.inc e := (H.mem_incNets_iff.mp he).2
    have hpos : 0 < H.pinCount π e (π v) := (H.pinCount_pos_iff π e (π v)).mpr ⟨v, hv, rfl⟩
    split_ifs <;> omega

/-- Candidate sets are monotone in the temperature parameter `τ` (`main.tex:841, 853`). -/
theorem moveCandidates_mono [DecidableEq V] (π t : V → Fin k) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    H.moveCandidates π t τ₁ ⊆ H.moveCandidates π t τ₂ := by
  intro v hv
  rw [H.mem_moveCandidates_iff] at hv ⊢
  refine ⟨hv.1, ?_⟩
  unfold passesTemperature at hv ⊢
  have haff : (0 : ℝ) ≤ (H.vertexAffinity π v : ℝ) := Nat.cast_nonneg _
  have hmul : τ₁ * (H.vertexAffinity π v : ℝ) ≤ τ₂ * (H.vertexAffinity π v : ℝ) :=
    mul_le_mul_of_nonneg_right hτ haff
  linarith

/-- At temperature `τ = 0`, `moveCandidates` retains exactly vertices with non-negative gain. -/
theorem mem_moveCandidates_zero_iff [DecidableEq V] (π t : V → Fin k) {v : V} :
    v ∈ H.moveCandidates π t 0 ↔ v ∈ H.verts ∧ 0 ≤ H.moveGain π v (t v) := by
  rw [H.mem_moveCandidates_iff]
  unfold passesTemperature
  simp

/-- At temperature `τ = 1`, every vertex passes the temperature threshold (`M = V`). -/
theorem moveCandidates_one_eq_verts [DecidableEq V] (π t : V → Fin k) :
    H.moveCandidates π t 1 = H.verts := by
  ext v
  rw [H.mem_moveCandidates_iff]
  refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, ?_⟩⟩
  unfold passesTemperature
  have hbound : -(H.vertexAffinity π v : ℤ) ≤ H.moveGain π v (t v) :=
    H.neg_vertexAffinity_le_moveGain π v (t v)
  have hboundR : (-(H.vertexAffinity π v : ℤ) : ℝ) ≤ (H.moveGain π v (t v) : ℝ) := by
    exact_mod_cast hbound
  simpa using hboundR

end Temperature

/-! ### Section 3.2: Sequential Specification vs. Hypergraph-Afterburner (`main.tex:396-475`) -/

section Afterburner

variable {V E : Type*} {k : ℕ}

/-- Sequentially apply a list of vertex moves `u ↦ t u` to partition `π`. -/
def applyMoveList [DecidableEq V] (π t : V → Fin k) : List V → (V → Fin k)
  | [] => π
  | u :: rest => applyMoveList (movePartition π u (t u)) t rest

/-- Applying the empty move list leaves `π` unchanged. -/
@[simp]
theorem applyMoveList_nil [DecidableEq V] (π t : V → Fin k) :
    applyMoveList π t [] = π := by rfl

/-- Applying `u :: rest` moves `u` first and then applies `rest`. -/
@[simp]
theorem applyMoveList_cons [DecidableEq V] (π t : V → Fin k) (u : V) (rest : List V) :
    applyMoveList π t (u :: rest) = applyMoveList (movePartition π u (t u)) t rest := by rfl

/-- Applying a concatenation of move lists equals applying the first then the second. -/
theorem applyMoveList_append [DecidableEq V] (π t : V → Fin k) (l₁ l₂ : List V) :
    applyMoveList π t (l₁ ++ l₂) = applyMoveList (applyMoveList π t l₁) t l₂ := by
  induction l₁ generalizing π with
  | nil => rfl
  | cons u rest ih => exact ih (movePartition π u (t u))

/-- Vertices absent from `l` retain their initial block assignment under `applyMoveList`. -/
theorem applyMoveList_apply_of_notMem [DecidableEq V] (π t : V → Fin k) {l : List V} {v : V}
    (hv : v ∉ l) : applyMoveList π t l v = π v := by
  induction l generalizing π with
  | nil => rfl
  | cons u rest ih =>
    have hvu : v ≠ u := fun h ↦ hv (h ▸ List.mem_cons_self)
    have hvr : v ∉ rest := fun h ↦ hv (List.mem_cons_of_mem u h)
    rw [applyMoveList_cons, ih _ hvr, movePartition_apply_ne _ _ hvu]

/-- Sequential afterburner specification (`main.tex:396-399`): for `v` in the duplicate-free move
order `order`, returns the exact connectivity-metric gain of moving `v` to `t v` after all
vertices strictly preceding `v` in `order` have already moved (and `0` for `v ∉ order`). -/
def seqRecomputedGain [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k) :
    List V → V → ℤ
  | [], _ => 0
  | u :: rest, v =>
    if u = v then H.moveGain π u (t u)
    else H.seqRecomputedGain (movePartition π u (t u)) t rest v

/-- Sequential afterburner filter (`main.tex:398, 446`): keeps moves in `order` with strictly
positive sequentially recomputed gain. -/
def seqAfterburner [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k)
    (order : List V) : List V :=
  order.filter fun v ↦ decide (0 < H.seqRecomputedGain π t order v)

/-- At index `i` of a duplicate-free move order `order`, `seqRecomputedGain` equals the exact
single-vertex move gain after applying `order.take i` (`main.tex:398`). -/
theorem seqRecomputedGain_getElem [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k)
    {order : List V} (hnd : order.Nodup) {i : ℕ} (hi : i < order.length) :
    H.seqRecomputedGain π t order order[i] =
      H.moveGain (applyMoveList π t (order.take i)) order[i] (t order[i]) := by
  induction order generalizing π i with
  | nil => simp at hi
  | cons u rest ih =>
    cases i with
    | zero => simp [seqRecomputedGain]
    | succ j =>
      have hnd' := List.nodup_cons.mp hnd
      have hj : j < rest.length := by simpa using hi
      have hne : u ≠ rest[j] := fun h ↦ hnd'.1 (h ▸ List.getElem_mem hj)
      simp only [List.getElem_cons_succ, seqRecomputedGain, hne, ↓reduceIte, List.take_succ_cons,
        applyMoveList_cons]
      exact ih (movePartition π u (t u)) hnd'.2 hj

/-- Pin-count table maintained by Algorithm 2's inner loop (`main.tex:434-443`) over a pin list `L`,
using initial partition `π₀` to read each pin's source block `π₀(u)`. -/
def edgeAfterburnerPinCounts (π₀ t : V → Fin k) (φ : Fin k → ℕ) : List V → (Fin k → ℕ)
  | [] => φ
  | u :: rest => edgeAfterburnerPinCounts π₀ t (updatePinCount φ (π₀ u) (t u)) rest

/-- Inner loop of Algorithm 2 (`alg:hyp-ab-improved`, `main.tex:434-443`) on one hyperedge of weight
`w`: walks pins `u ∈ L` in sorted order, updating `φ` and accumulating the gain contribution of
hyperedge `e` to vertex `v`. -/
def edgeAfterburnerLoop [DecidableEq V] (π₀ t : V → Fin k) (w : ℕ) (φ : Fin k → ℕ) :
    List V → V → ℤ
  | [], _ => 0
  | u :: rest, v =>
    let g := edgePinMoveGain φ w (π₀ u) (t u)
    let φ' := updatePinCount φ (π₀ u) (t u)
    (if u = v then g else 0) + edgeAfterburnerLoop π₀ t w φ' rest v

/-- A vertex absent from `L` receives zero gain contribution from `edgeAfterburnerLoop`. -/
theorem edgeAfterburnerLoop_eq_zero_of_notMem [DecidableEq V] (π₀ t : V → Fin k) (w : ℕ)
    (φ : Fin k → ℕ) {L : List V} {v : V} (hv : v ∉ L) :
    edgeAfterburnerLoop π₀ t w φ L v = 0 := by
  induction L generalizing φ with
  | nil => rfl
  | cons u rest ih =>
    have hne : u ≠ v := fun h ↦ hv (h ▸ List.mem_cons_self)
    have hvr : v ∉ rest := fun h ↦ hv (List.mem_cons_of_mem u h)
    simp [edgeAfterburnerLoop, hne, ih _ hvr]

/-- Per-hyperedge gain contribution in Algorithm 2 (`main.tex:430-444`) for hyperedge `e` and
vertex `v`, obtained by simulating `L = order.filter (· ∈ H.inc e)` from initial pin counts
`H.pinCount π e`. -/
def edgeAfterburnerContrib [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k)
    (order : List V) (e : E) (v : V) : ℤ :=
  edgeAfterburnerLoop π t (H.edgeWeight e) (H.pinCount π e)
    (order.filter fun u ↦ decide (u ∈ H.inc e)) v

/-- Total recomputed gain `recomputed-gain[v]` computed by Algorithm 2 (`alg:hyp-ab-improved`,
`main.tex:429-444`) as the sum of contributions over all hyperedges `e ∈ E`. -/
def hypergraphAfterburnerGain [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k)
    (order : List V) (v : V) : ℤ :=
  ∑ e ∈ H.edges, H.edgeAfterburnerContrib π t order e v

/-- Filtered move list returned by Algorithm 2 (`main.tex:446`):
`{v ∈ M | recomputed-gain[v] > 0}`. -/
def hypergraphAfterburner [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k)
    (order : List V) : List V :=
  order.filter fun v ↦ decide (0 < H.hypergraphAfterburnerGain π t order v)

/-- If every vertex in `order` has strictly positive sequentially recomputed gain,
`seqAfterburner` retains the entire move list `order`. -/
theorem seqAfterburner_eq_self_of_pos [DecidableEq V] (H : WeightedHypergraph V E)
    (π t : V → Fin k) {order : List V}
    (hpos : ∀ v ∈ order, 0 < H.seqRecomputedGain π t order v) :
    H.seqAfterburner π t order = order := by
  unfold seqAfterburner
  exact List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (hpos v hv)

/-- Loop invariant for Algorithm 2 (`main.tex:431-443, 460`): simulating the filtered pin list
`order.filter (· ∈ e)` starting from `H.pinCount π e` yields the exact pin counts of `e` under
`applyMoveList π t order`. -/
theorem edgeAfterburnerPinCounts_eq [DecidableEq V] (H : WeightedHypergraph V E)
    (π₀ π t : V → Fin k) (e : E) {order : List V} (hnd : order.Nodup)
    (hagree : ∀ u ∈ order, π u = π₀ u) :
    edgeAfterburnerPinCounts π₀ t (H.pinCount π e)
        (order.filter fun u ↦ decide (u ∈ H.inc e)) =
      H.pinCount (applyMoveList π t order) e := by
  induction order generalizing π with
  | nil => rfl
  | cons u rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hu_eq : π u = π₀ u := hagree u List.mem_cons_self
    have hagree' : ∀ w ∈ rest, movePartition π u (t u) w = π₀ w := fun w hw ↦ by
      have hwu : w ≠ u := fun h ↦ hnd'.1 (h ▸ hw)
      rw [movePartition_apply_ne _ _ hwu]
      exact hagree w (List.mem_cons_of_mem u hw)
    by_cases hue : u ∈ H.inc e
    · simp only [List.filter_cons, hue, decide_true, ↓reduceIte, edgeAfterburnerPinCounts,
        applyMoveList_cons]
      rw [← hu_eq, ← H.pinCount_movePartition_eq_updatePinCount π hue (t u)]
      exact ih (movePartition π u (t u)) hnd'.2 hagree'
    · simp only [List.filter_cons, hue, decide_false, Bool.false_eq_true, ↓reduceIte,
        applyMoveList_cons]
      have hsame : H.pinCount (movePartition π u (t u)) e = H.pinCount π e := by
        ext i; exact H.pinCount_movePartition_of_notMem π hue (t u) i
      rw [← hsame]
      exact ih (movePartition π u (t u)) hnd'.2 hagree'

private def seqEdgeGain [DecidableEq V] (H : WeightedHypergraph V E) (π t : V → Fin k) (e : E) :
    List V → V → ℤ
  | [], _ => 0
  | u :: rest, v =>
    if u = v then
      (((H.connectivity π e - 1) * H.edgeWeight e : ℕ) : ℤ) -
        (((H.connectivity (movePartition π u (t u)) e - 1) * H.edgeWeight e : ℕ) : ℤ)
    else H.seqEdgeGain (movePartition π u (t u)) t e rest v

private theorem seqRecomputedGain_eq_sum_seqEdgeGain [DecidableEq V] (H : WeightedHypergraph V E)
    (π t : V → Fin k) (order : List V) (v : V) :
    H.seqRecomputedGain π t order v = ∑ e ∈ H.edges, H.seqEdgeGain π t e order v := by
  induction order generalizing π with
  | nil => simp [seqRecomputedGain, seqEdgeGain]
  | cons u rest ih =>
    by_cases huv : u = v
    · simp only [seqRecomputedGain, seqEdgeGain, huv, ↓reduceIte]
      exact H.moveGain_eq_sum_edges π v (t v)
    · simp only [seqRecomputedGain, seqEdgeGain, huv, ↓reduceIte]
      exact ih (movePartition π u (t u))

private theorem edgeAfterburnerLoop_eq_seqEdgeGain [DecidableEq V] (H : WeightedHypergraph V E)
    (π₀ π t : V → Fin k) (e : E) {order : List V} (hnd : order.Nodup)
    (hagree : ∀ u ∈ order, π u = π₀ u) (v : V) :
    edgeAfterburnerLoop π₀ t (H.edgeWeight e) (H.pinCount π e)
        (order.filter fun u ↦ decide (u ∈ H.inc e)) v =
      H.seqEdgeGain π t e order v := by
  induction order generalizing π with
  | nil => rfl
  | cons u rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hu_eq : π u = π₀ u := hagree u List.mem_cons_self
    have hagree' : ∀ w ∈ rest, movePartition π u (t u) w = π₀ w := fun w hw ↦ by
      have hwu : w ≠ u := fun h ↦ hnd'.1 (h ▸ hw)
      rw [movePartition_apply_ne _ _ hwu]
      exact hagree w (List.mem_cons_of_mem u hw)
    by_cases hue : u ∈ H.inc e
    · simp only [List.filter_cons, hue, decide_true, ↓reduceIte, edgeAfterburnerLoop, seqEdgeGain]
      rw [← hu_eq, ← H.pinCount_movePartition_eq_updatePinCount π hue (t u)]
      by_cases huv : u = v
      · subst huv
        have hnotMem : u ∉ rest.filter fun w ↦ decide (w ∈ H.inc e) := fun hm ↦
          hnd'.1 (List.mem_filter.mp hm).1
        simp only [↓reduceIte, edgeAfterburnerLoop_eq_zero_of_notMem _ _ _ _ hnotMem, add_zero]
        exact (H.edge_connectivity_diff_eq_edgePinMoveGain π hue (t u)).symm
      · simp only [huv, ↓reduceIte, zero_add]
        exact ih (movePartition π u (t u)) hnd'.2 hagree'
    · simp only [List.filter_cons, hue, decide_false, Bool.false_eq_true, ↓reduceIte, seqEdgeGain]
      have hsame : H.pinCount (movePartition π u (t u)) e = H.pinCount π e := by
        ext i; exact H.pinCount_movePartition_of_notMem π hue (t u) i
      by_cases huv : u = v
      · subst huv
        have hnotMem : u ∉ rest.filter fun w ↦ decide (w ∈ H.inc e) := fun hm ↦
          hnd'.1 (List.mem_filter.mp hm).1
        simp only [↓reduceIte, edgeAfterburnerLoop_eq_zero_of_notMem _ _ _ _ hnotMem,
          H.connectivity_movePartition_of_notMem π hue (t u), sub_self]
      · simp only [huv, ↓reduceIte, ← hsame]
        exact ih (movePartition π u (t u)) hnd'.2 hagree'

/-- **Exactness of `Hypergraph-Afterburner`** (Algorithm 2 `alg:hyp-ab-improved`,
`main.tex:396-399, 417-467`): for any duplicate-free move order `order`, the hyperedge-parallel
afterburner computes the exact same `recomputed-gain[v]` for every vertex `v` as sequentially
applying the moves in `order`. -/
theorem hypergraphAfterburnerGain_eq_seqRecomputedGain [DecidableEq V]
    (H : WeightedHypergraph V E) (π t : V → Fin k) {order : List V} (hnd : order.Nodup) (v : V) :
    H.hypergraphAfterburnerGain π t order v = H.seqRecomputedGain π t order v := by
  rw [H.seqRecomputedGain_eq_sum_seqEdgeGain π t order v]
  unfold hypergraphAfterburnerGain edgeAfterburnerContrib
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact H.edgeAfterburnerLoop_eq_seqEdgeGain π π t e hnd (fun _ _ ↦ rfl) v

/-- **Equivalence of filtered move sets** (Algorithm 2, `main.tex:446`): `Hypergraph-Afterburner`
returns the exact same filtered move list as the sequential FM-order specification. -/
theorem hypergraphAfterburner_eq_seqAfterburner [DecidableEq V] (H : WeightedHypergraph V E)
    (π t : V → Fin k) {order : List V} (hnd : order.Nodup) :
    H.hypergraphAfterburner π t order = H.seqAfterburner π t order := by
  unfold hypergraphAfterburner seqAfterburner
  refine List.filter_congr fun v _ ↦ ?_
  rw [H.hypergraphAfterburnerGain_eq_seqRecomputedGain π t hnd v]

/-- **Skipping empty intersections** (`main.tex:472`): restricting Algorithm 2's outer parallel loop
to hyperedges `e ∈ E` with `e ∩ M ≠ ∅` yields the exact same recomputed gain for every vertex. -/
theorem hypergraphAfterburnerGain_eq_sum_nonempty_inter [DecidableEq V]
    (H : WeightedHypergraph V E) (π t : V → Fin k) (order : List V) (v : V) :
    H.hypergraphAfterburnerGain π t order v =
      ∑ e ∈ H.edges.filter fun e ↦ (order.filter fun u ↦ decide (u ∈ H.inc e)) ≠ [],
        H.edgeAfterburnerContrib π t order e v := by
  unfold hypergraphAfterburnerGain
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with hne
  · rfl
  · push Not at hne
    unfold edgeAfterburnerContrib
    rw [hne]
    rfl

/-- **Parallelism and determinism of atomic fetch-add accumulation**
(`main.tex:430, 437, 441, 464`): accumulating hyperedge gain contributions across `E` in any
concurrent interleaving / edge permutation `edgeList` produces the exact same
`recomputed-gain[v]`. -/
theorem hypergraphAfterburnerGain_foldl_perm [DecidableEq V] (H : WeightedHypergraph V E)
    (π t : V → Fin k) (order : List V) {edgeList : List E} (hnd : edgeList.Nodup)
    (hmem : ∀ e, e ∈ edgeList ↔ e ∈ H.edges) (v : V) :
    edgeList.foldl (fun acc e ↦ acc + H.edgeAfterburnerContrib π t order e v) 0 =
      H.hypergraphAfterburnerGain π t order v := by
  classical
  have hfold : ∀ (l : List E) (init : ℤ),
      l.foldl (fun acc e ↦ acc + H.edgeAfterburnerContrib π t order e v) init =
        init + (l.map fun e ↦ H.edgeAfterburnerContrib π t order e v).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons e es ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hfold, zero_add]
  unfold hypergraphAfterburnerGain
  have hset : edgeList.toFinset = H.edges := by
    ext e
    simp [hmem]
  rw [← hset, ← List.sum_toFinset _ hnd]

/-- **Telescoping total gain identity**: summing `hypergraphAfterburnerGain` over all vertices in a
duplicate-free move order `order` equals the exact net `(λ - 1)` improvement of applying all moves
in `order`. -/
theorem sum_hypergraphAfterburnerGain_eq_totalImprovement [DecidableEq V]
    (H : WeightedHypergraph V E) (π t : V → Fin k) {order : List V} (hnd : order.Nodup) :
    (order.map fun v ↦ H.hypergraphAfterburnerGain π t order v).sum =
      (H.connectivityMetric π : ℤ) - (H.connectivityMetric (applyMoveList π t order) : ℤ) := by
  have hseq : ∀ (π' : V → Fin k) (l : List V), l.Nodup →
      (l.map fun v ↦ H.seqRecomputedGain π' t l v).sum =
        (H.connectivityMetric π' : ℤ) - (H.connectivityMetric (applyMoveList π' t l) : ℤ) := by
    intro π' l
    induction l generalizing π' with
    | nil => intro _; simp
    | cons u rest ih =>
      intro hl
      have hl' := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons, seqRecomputedGain, ↓reduceIte, applyMoveList_cons]
      have hmap : (rest.map fun v ↦ if u = v then H.moveGain π' u (t u)
          else H.seqRecomputedGain (movePartition π' u (t u)) t rest v) =
          rest.map fun v ↦ H.seqRecomputedGain (movePartition π' u (t u)) t rest v := by
        refine List.map_congr_left fun v hv ↦ ?_
        have huv : u ≠ v := fun h ↦ hl'.1 (h ▸ hv)
        simp [huv]
      rw [hmap, ih _ hl'.2, H.moveGain_eq_sub_connectivityMetric]
      omega
  have heq : (order.map fun v ↦ H.hypergraphAfterburnerGain π t order v) =
      order.map fun v ↦ H.seqRecomputedGain π t order v :=
    List.map_congr_left fun v _ ↦ H.hypergraphAfterburnerGain_eq_seqRecomputedGain π t hnd v
  rw [heq]
  exact hseq π order hnd

end Afterburner

end WeightedHypergraph

/-! ### Deterministic Pin Sorting & Work Complexity (`main.tex:241-242, 433, 452, 471`) -/

section SortingAndWork

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-- Sort key for deterministic gain-descending, vertex-ID-ascending pin ordering in Algorithm 2
(`main.tex:433`). Storing `negGain := -gain(v, t(v))` turns descending gain into ascending
lexicographic order. -/
@[ext]
structure PinOrderKey (V : Type) where
  /-- Negated precomputed move gain `-gain(v, t(v))`. -/
  negGain : ℤ
  /-- Vertex identifier used for deterministic tie-breaking. -/
  vertex : V

namespace PinOrderKey

variable {V : Type}

instance [DecidableEq V] : DecidableEq (PinOrderKey V) := fun a b ↦
  if h1 : a.negGain = b.negGain then
    if h2 : a.vertex = b.vertex then
      isTrue (PinOrderKey.ext h1 h2)
    else
      isFalse fun h ↦ h2 (congrArg vertex h)
  else
    isFalse fun h ↦ h1 (congrArg negGain h)

/-- Lexicographic linear order on `PinOrderKey V`: higher precomputed gain first (smaller
`negGain`), breaking ties by smaller vertex ID. -/
instance [LinearOrder V] : LinearOrder (PinOrderKey V) :=
  LinearOrder.lift' (fun a : PinOrderKey V ↦ toLex (a.negGain, a.vertex)) fun a b h ↦ by
    have h' : (a.negGain, a.vertex) = (b.negGain, b.vertex) := ofLex.injective h
    exact PinOrderKey.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- Explicit lexicographic comparison characterization for `PinOrderKey V`. -/
theorem le_iff [LinearOrder V] (a b : PinOrderKey V) :
    a ≤ b ↔ a.negGain < b.negGain ∨ (a.negGain = b.negGain ∧ a.vertex ≤ b.vertex) := by
  change toLex (a.negGain, a.vertex) ≤ toLex (b.negGain, b.vertex) ↔ _
  exact Prod.Lex.le_iff

end PinOrderKey

/-- Sort a pin list `L` in descending precomputed gain order (with deterministic vertex-ID
tie-breaking) using `Cslib.Algorithms.Lean.TimeM.mergeSort`, returning both the sorted vertex list
and the exact comparison count in `TimeM ℕ` (`main.tex:433, 471`). -/
def pinOrderSort {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (L : List V) : TimeM ℕ (List V) := do
  let keyed := L.map fun v ↦ PinOrderKey.mk (-H.moveGain π v (t v)) v
  let sorted ← mergeSort keyed
  return sorted.map PinOrderKey.vertex

/-- Number of comparisons performed by `pinOrderSort` is at most `|L| * ⌈log₂ |L|⌉`
(reusing `Cslib.Algorithms.Lean.TimeM.mergeSort_time`, `main.tex:471`). -/
theorem pinOrderSort_time_le {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (L : List V) :
    (pinOrderSort H π t L).time ≤ L.length * Nat.clog 2 L.length := by
  unfold pinOrderSort
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have h := mergeSort_time (L.map fun v ↦ PinOrderKey.mk (-H.moveGain π v (t v)) v)
  simpa [List.length_map] using h

private theorem pinOrderSort_keyed_sorted {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (L : List V) :
    List.Pairwise (· ≤ ·)
      ((pinOrderSort H π t L).ret.map fun v ↦ PinOrderKey.mk (-H.moveGain π v (t v)) v) := by
  let f : V → PinOrderKey V := fun v ↦ PinOrderKey.mk (-H.moveGain π v (t v)) v
  have hret : (pinOrderSort H π t L).ret =
      (mergeSort (L.map f)).ret.map PinOrderKey.vertex := rfl
  rw [hret, List.map_map]
  have hperm : List.Perm (mergeSort (L.map f)).ret (L.map f) := mergeSort_perm (L.map f)
  have hmem : ∀ x ∈ (mergeSort (L.map f)).ret, f x.vertex = x := fun x hx ↦ by
    rcases List.mem_map.mp (hperm.subset hx) with ⟨v, _, rfl⟩
    rfl
  have hmap_eq : ((mergeSort (L.map f)).ret.map (f ∘ PinOrderKey.vertex)) =
      (mergeSort (L.map f)).ret := by
    calc (mergeSort (L.map f)).ret.map (f ∘ PinOrderKey.vertex)
        = (mergeSort (L.map f)).ret.map id :=
          List.map_congr_left fun x hx ↦ hmem x hx
      _ = (mergeSort (L.map f)).ret := List.map_id _
  rw [hmap_eq]
  exact mergeSort_sorted (L.map f)

/-- `pinOrderSort` returns a permutation of its input list. -/
theorem pinOrderSort_perm {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (L : List V) :
    List.Perm (pinOrderSort H π t L).ret L := by
  let f : V → PinOrderKey V := fun v ↦ PinOrderKey.mk (-H.moveGain π v (t v)) v
  have hret : (pinOrderSort H π t L).ret =
      (mergeSort (L.map f)).ret.map PinOrderKey.vertex := rfl
  rw [hret]
  have h1 := (mergeSort_perm (L.map f)).map PinOrderKey.vertex
  simpa [f, List.map_map, Function.comp_def] using h1

/-- **Per-hyperedge sorting matches global order** (`main.tex:432-434, 458`): sorting any
permutation `L` of `e ∩ M` via `pinOrderSort` produces the exact same vertex list as filtering the
globally sorted candidate list `(pinOrderSort H π t M).ret` to pins of `e`. -/
theorem pinOrderSort_eq_filter_global {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) {M L : List V} {e : E}
    (hperm : List.Perm L (M.filter fun u ↦ decide (u ∈ H.inc e))) :
    (pinOrderSort H π t L).ret =
      (pinOrderSort H π t M).ret.filter fun u ↦ decide (u ∈ H.inc e) := by
  let f : V → PinOrderKey V := fun v ↦ PinOrderKey.mk (-H.moveGain π v (t v)) v
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg PinOrderKey.vertex h
  have hsortedL : List.Pairwise (· ≤ ·) ((pinOrderSort H π t L).ret.map f) :=
    pinOrderSort_keyed_sorted H π t L
  have hsortedR : List.Pairwise (· ≤ ·)
      (((pinOrderSort H π t M).ret.filter fun u ↦ decide (u ∈ H.inc e)).map f) := by
    have hsub : (((pinOrderSort H π t M).ret.filter fun u ↦ decide (u ∈ H.inc e)).map f).Sublist
        ((pinOrderSort H π t M).ret.map f) :=
      List.filter_sublist.map f
    exact (pinOrderSort_keyed_sorted H π t M).sublist hsub
  have hperm_both : List.Perm (pinOrderSort H π t L).ret
      ((pinOrderSort H π t M).ret.filter fun u ↦ decide (u ∈ H.inc e)) :=
    (pinOrderSort_perm H π t L).trans <|
      hperm.trans ((pinOrderSort_perm H π t M).symm.filter _)
  have hkey_eq : (pinOrderSort H π t L).ret.map f =
      ((pinOrderSort H π t M).ret.filter fun u ↦ decide (u ∈ H.inc e)).map f :=
    (hperm_both.map f).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hsortedL hsortedR
  exact List.map_injective_iff.mpr hinj hkey_eq

/-- Explicit work count for Algorithm 2 on a single hyperedge `e` with candidate pins `L`
(`|e|` initial pin-counting steps + `mergeSort` comparisons on `L` + `|L|` simulation steps,
`main.tex:430-444, 471`). -/
def afterburnerEdgeWork {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (e : E) (L : List V) : ℕ :=
  H.edgeSize e + (pinOrderSort H π t L).time + L.length

/-- Total work of Algorithm 2 across all hyperedges `e ∈ E` given per-edge candidate pin lists
`pinsOf e` (`main.tex:242, 471`). -/
def afterburnerTotalWork {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (pinsOf : E → List V) : ℕ :=
  ∑ e ∈ H.edges, afterburnerEdgeWork H π t e (pinsOf e)

/-- Naive quadratic work `∑_{e ∈ E} |e|²` incurred by scanning all pins of incident hyperedges for
every pin (`main.tex:241, 452`). -/
def naiveAfterburnerWork {V E : Type*} (H : WeightedHypergraph V E) : ℕ :=
  ∑ e ∈ H.edges, H.edgeSize e * H.edgeSize e

/-- **Per-hyperedge `O(|e| log |e|)` work bound** (`main.tex:471`): whenever `|L| ≤ |e|`,
Algorithm 2 performs at most `|e| * (⌈log₂ |e|⌉ + 2)` operations on hyperedge `e`. -/
theorem afterburnerEdgeWork_le {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (e : E) {L : List V}
    (hlen : L.length ≤ H.edgeSize e) :
    afterburnerEdgeWork H π t e L ≤ H.edgeSize e * (Nat.clog 2 (H.edgeSize e) + 2) := by
  unfold afterburnerEdgeWork
  have hsort : (pinOrderSort H π t L).time ≤ L.length * Nat.clog 2 L.length :=
    pinOrderSort_time_le H π t L
  have hlog : Nat.clog 2 L.length ≤ Nat.clog 2 (H.edgeSize e) :=
    Nat.clog_monotone 2 hlen
  have hmul : L.length * Nat.clog 2 L.length ≤ H.edgeSize e * Nat.clog 2 (H.edgeSize e) :=
    Nat.mul_le_mul hlen hlog
  have hmul2 : H.edgeSize e * (Nat.clog 2 (H.edgeSize e) + 2) =
      H.edgeSize e * Nat.clog 2 (H.edgeSize e) + H.edgeSize e + H.edgeSize e := by
    rw [Nat.mul_add, Nat.mul_two]
    omega
  omega

/-- **Total `O(∑_{e ∈ E} |e| log |e|)` work bound** (`main.tex:242, 471`): when each hyperedge's
candidate pin list `pinsOf e` has length at most `|e|`, the total work of `Hypergraph-Afterburner`
is bounded by `∑_{e ∈ E} |e| * (⌈log₂ |e|⌉ + 2)`. -/
theorem afterburnerTotalWork_le {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (pinsOf : E → List V)
    (hlen : ∀ e ∈ H.edges, (pinsOf e).length ≤ H.edgeSize e) :
    afterburnerTotalWork H π t pinsOf ≤
      ∑ e ∈ H.edges, H.edgeSize e * (Nat.clog 2 (H.edgeSize e) + 2) :=
  Finset.sum_le_sum fun e he ↦ afterburnerEdgeWork_le H π t e (hlen e he)

private theorem clog2_add_two_lt_self {m : ℕ} (hm : 6 ≤ m) : Nat.clog 2 m + 2 < m := by
  have hlt : ∀ n : ℕ, 6 ≤ n → n ≤ 2 ^ (n - 3) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hsub : n + 1 - 3 = (n - 3) + 1 := by omega
      rw [hsub, pow_succ]
      omega
  have hclog : Nat.clog 2 m ≤ m - 3 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hlt m hm)
  omega

/-- Strict work improvement over the naive `∑ |e|²` generalization (`main.tex:241-242`): whenever
`H` is nonempty and every hyperedge has size at least `6`, Algorithm 2's total work is strictly
smaller than `naiveAfterburnerWork H`. -/
theorem afterburnerTotalWork_lt_naive {V E : Type} [LinearOrder V] {k : ℕ}
    (H : WeightedHypergraph V E) (π t : V → Fin k) (pinsOf : E → List V)
    (hne : H.edges.Nonempty)
    (hlen : ∀ e ∈ H.edges, (pinsOf e).length ≤ H.edgeSize e)
    (hlarge : ∀ e ∈ H.edges, 6 ≤ H.edgeSize e) :
    afterburnerTotalWork H π t pinsOf < naiveAfterburnerWork H := by
  refine lt_of_le_of_lt (afterburnerTotalWork_le H π t pinsOf hlen) ?_
  unfold naiveAfterburnerWork
  refine Finset.sum_lt_sum_of_nonempty hne fun e he ↦ ?_
  have hge := hlarge e he
  exact Nat.mul_lt_mul_of_pos_left (clog2_add_two_lt_self hge) (by omega)

end SortingAndWork

end Papers.arxiv_2504_12013
