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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Deterministic Parallel High-Quality Hypergraph Partitioning

This module formalizes Section 2 (`\label{sec:preliminaries}`, `main.tex:261-286`) of
Krause–Gottesbüren–Maas, *Deterministic Parallel High-Quality Hypergraph Partitioning*
(`arXiv:2504.12013`), together with the pin-count and single-vertex move-gain identities used
throughout Sections 3–5.

## Main definitions

- `Papers.«arxiv-2504.12013».WeightedHypergraph`: a weighted finite edge-indexed hypergraph
  extending `MultiHypergraph V E` with vertex weights `c : V → ℕ` and hyperedge weights
  `ω : E → ℕ`.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.block`, `blockWeight`, `avgBlockWeight`,
  `maxBlockWeight`, `IsBalanced`: `k`-way partitions `π : V → Fin k`, block vertex sets `V_i`,
  block weights `c(V_i)`, average block weight `⌈c(V) / k⌉`, balance threshold
  `L_max = (1 + ε) ⌈c(V) / k⌉`, and the `ε`-balance constraint.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.pinCount`, `connectivitySet`, `connectivity`,
  `IsCutEdge`, `connectivityMetric`: pin counts `φ_e[i] = |e ∩ V_i|`, connectivity set `Λ(e)`,
  connectivity `λ(e) = |Λ(e)|`, cut hyperedges `λ(e) > 1`, and the connectivity metric
  `(λ - 1)(π) = ∑_{e ∈ E} (λ(e) - 1) ω(e)`.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.movePartition`, `moveGain`,
  `edgePinMoveGain`: single-vertex partition updates, exact connectivity-metric move gains, and
  the two-step decrement/increment pin-count formula used by `Hypergraph-Afterburner`.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.pinRestrict`: pin-restricted subhypergraph
  `H[U]` retaining the intersection `e ∩ U` of every hyperedge with `U`.

## Main results

- `Papers.«arxiv-2504.12013».WeightedHypergraph.connectivityMetric_two_eq_hypergraphCut`: for any
  2-way partition, `(λ - 1)(π)` equals the total weight of hyperedges crossing the bipartition.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.moveGain_eq_sum_incEdges`: exact pin-count gain
  characterization across incident hyperedges `I(v)`.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.moveGain_eq_sum_edgePinMoveGain`: exact
  agreement between true connectivity-metric change and the two-step pin-count update of
  Algorithm 2 (valid even for no-op moves `t = π v`).
-/

public section

namespace Papers.arxiv_2504_12013

open scoped Finset

/-! ### Weighted hypergraphs (`main.tex:263-271`) -/

/-- A finite weighted hypergraph `H = (V, E, c, ω)` built on the canonical edge-indexed
multi-hypergraph carrier `MultiHypergraph V E`, equipped with vertex weights `c : V → ℕ` and
hyperedge weights `ω : E → ℕ` (`main.tex:265`). -/
@[ext]
structure WeightedHypergraph (V E : Type*) extends MultiHypergraph V E where
  /-- Vertex weight function `c : V → ℕ`. -/
  vertexWeight : V → ℕ
  /-- Hyperedge weight function `ω : E → ℕ`. -/
  edgeWeight : E → ℕ

namespace WeightedHypergraph

section Basic

variable {V E : Type*} (H : WeightedHypergraph V E)

/-- Total weight `c(U) = ∑ v ∈ U, c(v)` of a finite vertex subset `U` (`main.tex:271`). -/
def setVertexWeight (U : Finset V) : ℕ :=
  ∑ v ∈ U, H.vertexWeight v

/-- Characterization of `setVertexWeight` as a `Finset` sum. -/
theorem setVertexWeight_eq_sum (U : Finset V) :
    H.setVertexWeight U = ∑ v ∈ U, H.vertexWeight v := by rfl

/-- Total weight `c(V)` of all vertices in `H`. -/
def totalVertexWeight : ℕ :=
  H.setVertexWeight H.verts

/-- Characterization of `totalVertexWeight` as a `Finset` sum over `V(H)`. -/
theorem totalVertexWeight_eq_sum : H.totalVertexWeight = ∑ v ∈ H.verts, H.vertexWeight v := by
  rfl

/-- Total weight `ω(F) = ∑ e ∈ F, ω(e)` of a finite hyperedge subset `F` (`main.tex:271`). -/
def setEdgeWeight (F : Finset E) : ℕ :=
  ∑ e ∈ F, H.edgeWeight e

/-- Characterization of `setEdgeWeight` as a `Finset` sum. -/
theorem setEdgeWeight_eq_sum (F : Finset E) :
    H.setEdgeWeight F = ∑ e ∈ F, H.edgeWeight e := by rfl

/-- Size `|e|` of a hyperedge `e`, i.e., the number of its pins (`main.tex:270`). -/
def edgeSize (e : E) : ℕ :=
  #(H.inc e)

/-- Characterization of `edgeSize` as pin-set cardinality. -/
theorem edgeSize_eq_card (e : E) : H.edgeSize e = #(H.inc e) := by rfl

/-- The set `I(v)` of hyperedges incident to vertex `v` (`main.tex:268`). -/
noncomputable def incNets (v : V) : Finset E :=
  H.toMultiHypergraph.incEdges v

/-- The degree `d(v) = |I(v)|` of vertex `v` (`main.tex:269`). -/
noncomputable def vertDegree (v : V) : ℕ :=
  H.toMultiHypergraph.degree v

/-- The vertex weight of the empty set is `0`. -/
@[simp]
theorem setVertexWeight_empty : H.setVertexWeight ∅ = 0 := by
  simp [setVertexWeight]

/-- The edge weight of the empty set is `0`. -/
@[simp]
theorem setEdgeWeight_empty : H.setEdgeWeight ∅ = 0 := by
  simp [setEdgeWeight]

/-- Vertex set weight is additive over disjoint unions. -/
theorem setVertexWeight_union_disjoint [DecidableEq V] {U W : Finset V} (h : Disjoint U W) :
    H.setVertexWeight (U ∪ W) = H.setVertexWeight U + H.setVertexWeight W :=
  Finset.sum_union h

/-- Splitting a vertex set `U` into `U \ W` and `W ⊆ U` decomposes its weight additively. -/
theorem setVertexWeight_sdiff_add [DecidableEq V] {U W : Finset V} (h : W ⊆ U) :
    H.setVertexWeight (U \ W) + H.setVertexWeight W = H.setVertexWeight U :=
  Finset.sum_sdiff h

/-- Vertex set weight is monotone under set inclusion. -/
theorem setVertexWeight_mono {U W : Finset V} (h : U ⊆ W) :
    H.setVertexWeight U ≤ H.setVertexWeight W :=
  Finset.sum_le_sum_of_subset h

/-- Membership characterization of incident hyperedges `I(v)`. -/
theorem mem_incNets_iff {v : V} {e : E} :
    e ∈ H.incNets v ↔ e ∈ H.edges ∧ v ∈ H.inc e :=
  MultiHypergraph.mem_incEdges_iff

/-- Vertex degree equals the cardinality of `I(v)`. -/
theorem vertDegree_eq_card_incNets (v : V) : H.vertDegree v = #(H.incNets v) := by
  rw [vertDegree, incNets, MultiHypergraph.degree_def]

/-- Pin-restricted subhypergraph `H[U]` on `U ⊆ V`: retains vertices `H.verts ∩ U`, restricts each
hyperedge to `H.inc e ∩ U`, and preserves vertex and hyperedge weights (`main.tex:536, 641`). -/
def pinRestrict [DecidableEq V] (U : Finset V) : WeightedHypergraph V E where
  verts := H.verts ∩ U
  edges := H.edges
  inc e := H.inc e ∩ U
  inc_subset_verts e he := Finset.inter_subset_inter_right (H.inc_subset_verts he)
  inc_eq_empty_of_notMem e he := by simp [H.inc_eq_empty_of_notMem he]
  vertexWeight := H.vertexWeight
  edgeWeight := H.edgeWeight

/-- Vertex set of `H.pinRestrict U`. -/
@[simp]
theorem pinRestrict_verts [DecidableEq V] (U : Finset V) :
    (H.pinRestrict U).verts = H.verts ∩ U := by rfl

/-- Edge-index set of `H.pinRestrict U`. -/
@[simp]
theorem pinRestrict_edges [DecidableEq V] (U : Finset V) :
    (H.pinRestrict U).edges = H.edges := by rfl

/-- Pin set of hyperedge `e` in `H.pinRestrict U`. -/
@[simp]
theorem pinRestrict_inc [DecidableEq V] (U : Finset V) (e : E) :
    (H.pinRestrict U).inc e = H.inc e ∩ U := by rfl

/-- Vertex weight function of `H.pinRestrict U`. -/
@[simp]
theorem pinRestrict_vertexWeight [DecidableEq V] (U : Finset V) :
    (H.pinRestrict U).vertexWeight = H.vertexWeight := by rfl

/-- Hyperedge weight function of `H.pinRestrict U`. -/
@[simp]
theorem pinRestrict_edgeWeight [DecidableEq V] (U : Finset V) :
    (H.pinRestrict U).edgeWeight = H.edgeWeight := by rfl

end Basic

/-! ### Partitions, balance, pin counts, and connectivity metric (`main.tex:273-286`) -/

section Partitions

variable {V E : Type*} (H : WeightedHypergraph V E) {k : ℕ}

/-- Block `V_i = {v ∈ V(H) | π(v) = i}` of a `k`-way partition `π : V → Fin k`
(`main.tex:277`). -/
def block (π : V → Fin k) (i : Fin k) : Finset V :=
  H.verts.filter fun v ↦ π v = i

/-- Weight `c(V_i)` of block `i` under partition `π` (`main.tex:279`). -/
def blockWeight (π : V → Fin k) (i : Fin k) : ℕ :=
  H.setVertexWeight (H.block π i)

/-- Characterization of `blockWeight` in terms of `setVertexWeight`. -/
theorem blockWeight_eq_setVertexWeight (π : V → Fin k) (i : Fin k) :
    H.blockWeight π i = H.setVertexWeight (H.block π i) := by rfl

/-- Ceiling average block weight `⌈c(V) / k⌉` for `k > 0` (equals `0` when `k = 0`)
(`main.tex:279`). -/
def avgBlockWeight (k : ℕ) : ℕ :=
  (H.totalVertexWeight + k - 1) / k

/-- Balance threshold `L_max = (1 + ε) ⌈c(V) / k⌉` (`main.tex:279`). -/
noncomputable def maxBlockWeight (k : ℕ) (ε : ℝ) : ℝ :=
  (1 + ε) * (H.avgBlockWeight k : ℝ)

/-- Decomposition of `maxBlockWeight` into average block weight plus `ε`-slack. -/
theorem maxBlockWeight_eq_add_mul (k : ℕ) (ε : ℝ) :
    H.maxBlockWeight k ε = (H.avgBlockWeight k : ℝ) + ε * (H.avgBlockWeight k : ℝ) := by
  unfold maxBlockWeight
  ring

/-- A `k`-way partition `π` is `ε`-balanced if every block satisfies
`c(V_i) ≤ L_max = (1 + ε) ⌈c(V) / k⌉` (`main.tex:278-279`). -/
def IsBalanced (ε : ℝ) (π : V → Fin k) : Prop :=
  ∀ i : Fin k, (H.blockWeight π i : ℝ) ≤ H.maxBlockWeight k ε

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff {ε : ℝ} {π : V → Fin k} :
    H.IsBalanced ε π ↔ ∀ i : Fin k, (H.blockWeight π i : ℝ) ≤ H.maxBlockWeight k ε :=
  Iff.rfl

/-- Natural-number ceiling `(c(V) + k - 1) / k` matches `⌈(c(V) : ℝ) / k⌉₊` for `k > 0`. -/
theorem avgBlockWeight_eq_natCeil (hk : 0 < k) :
    H.avgBlockWeight k = ⌈(H.totalVertexWeight : ℝ) / (k : ℝ)⌉₊ := by
  unfold avgBlockWeight
  set w := H.totalVertexWeight
  by_cases hw : w = 0
  · rw [hw]
    simp [Nat.div_eq_of_lt (Nat.sub_lt hk Nat.zero_lt_one)]
  · have hq_pos : 0 < (w + k - 1) / k := Nat.div_pos (by omega) hk
    symm
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hq_pos)]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ hkR, lt_div_iff₀ hkR]
    set q := (w + k - 1) / k
    have hdiv : k * q + (w + k - 1) % k = w + k - 1 := Nat.div_add_mod (w + k - 1) k
    have hmod : (w + k - 1) % k < k := Nat.mod_lt (w + k - 1) hk
    have hmul_sub : k * (q - 1) + k = k * q := by
      cases hq : q with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    have hlt_nat : (q - 1) * k < w := by
      rw [Nat.mul_comm]
      omega
    have hle_nat : w ≤ q * k := by
      rw [Nat.mul_comm]
      omega
    exact ⟨by exact_mod_cast hlt_nat, by exact_mod_cast hle_nat⟩

/-- Membership characterization of `H.block π i`. -/
theorem mem_block_iff {π : V → Fin k} {i : Fin k} {v : V} :
    v ∈ H.block π i ↔ v ∈ H.verts ∧ π v = i :=
  Finset.mem_filter

/-- Every block is a subset of `H.verts`. -/
theorem block_subset_verts (π : V → Fin k) (i : Fin k) : H.block π i ⊆ H.verts :=
  Finset.filter_subset _ _

/-- Distinct blocks of a partition are pairwise disjoint. -/
theorem pairwiseDisjoint_block (π : V → Fin k) :
    Pairwise fun i j : Fin k ↦ Disjoint (H.block π i) (H.block π j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij (((H.mem_block_iff.mp hvi).2).symm.trans (H.mem_block_iff.mp hvj).2)

/-- Summing block weights over all `k` blocks yields the total vertex weight `c(V)`. -/
theorem sum_blockWeight_eq_totalVertexWeight (π : V → Fin k) :
    ∑ i : Fin k, H.blockWeight π i = H.totalVertexWeight := by
  classical
  unfold blockWeight totalVertexWeight setVertexWeight
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ H.pairwiseDisjoint_block π hij)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_block_iff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨π v, hv, rfl⟩⟩

/-- Pin count `φ_e[i] = |e ∩ V_i|` of hyperedge `e` in block `i` (`main.tex:431, 456`). -/
def pinCount (π : V → Fin k) (e : E) (i : Fin k) : ℕ :=
  #((H.inc e).filter fun v ↦ π v = i)

/-- For an active hyperedge `e ∈ E(H)`, `pinCount` equals `|e ∩ V_i|`. -/
theorem pinCount_eq_card_inter_block [DecidableEq V] (π : V → Fin k) {e : E} (he : e ∈ H.edges)
    (i : Fin k) :
    H.pinCount π e i = #(H.inc e ∩ H.block π i) := by
  unfold pinCount block
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun ⟨hve, hπ⟩ ↦ ⟨hve, H.inc_subset_verts he hve, hπ⟩, fun ⟨hve, _, hπ⟩ ↦ ⟨hve, hπ⟩⟩

/-- Summing pin counts of `e` across all blocks yields the hyperedge size `|e|`. -/
theorem sum_pinCount_eq_edgeSize (π : V → Fin k) (e : E) :
    ∑ i : Fin k, H.pinCount π e i = H.edgeSize e := by
  unfold pinCount edgeSize
  simpa using Finset.sum_card_fiberwise_eq_card_filter (s := H.inc e) (t := Finset.univ)
    (g := π)

/-- A hyperedge has positive pin count in block `i` iff some pin of `e` belongs to block `i`. -/
theorem pinCount_pos_iff (π : V → Fin k) (e : E) (i : Fin k) :
    0 < H.pinCount π e i ↔ ∃ v ∈ H.inc e, π v = i := by
  unfold pinCount
  rw [Finset.card_pos, Finset.filter_nonempty_iff]

/-- A hyperedge has zero pin count in block `i` iff none of its pins belong to block `i`. -/
theorem pinCount_eq_zero_iff (π : V → Fin k) (e : E) (i : Fin k) :
    H.pinCount π e i = 0 ↔ ∀ v ∈ H.inc e, π v ≠ i := by
  simp [pinCount, Finset.filter_eq_empty_iff]

/-- Connectivity set `Λ(e) = {i ∈ [k] | e ∩ V_i ≠ ∅}` of hyperedge `e` (`main.tex:281`). -/
def connectivitySet (π : V → Fin k) (e : E) : Finset (Fin k) :=
  (H.inc e).image π

/-- Connectivity `λ(e) = |Λ(e)|` of hyperedge `e` (`main.tex:282`). -/
def connectivity (π : V → Fin k) (e : E) : ℕ :=
  #(H.connectivitySet π e)

/-- Characterization of `connectivity` as the cardinality of `connectivitySet`. -/
theorem connectivity_eq_card (π : V → Fin k) (e : E) :
    H.connectivity π e = #(H.connectivitySet π e) := by rfl

/-- An empty hyperedge has connectivity `0`. -/
theorem connectivity_eq_zero_of_inc_eq_empty {π : V → Fin k} {e : E} (he : H.inc e = ∅) :
    H.connectivity π e = 0 := by
  simp [connectivity, connectivitySet, he]

/-- A hyperedge `e` is a cut hyperedge if `λ(e) > 1` (`main.tex:283`). -/
def IsCutEdge (π : V → Fin k) (e : E) : Prop :=
  1 < H.connectivity π e

/-- The connectivity metric `(λ - 1)(π) = ∑_{e ∈ E} (λ(e) - 1) ω(e)` (`main.tex:284`). -/
def connectivityMetric (π : V → Fin k) : ℕ :=
  ∑ e ∈ H.edges, (H.connectivity π e - 1) * H.edgeWeight e

/-- Characterization of `connectivityMetric` as a `Finset` sum over `E(H)`. -/
theorem connectivityMetric_eq_sum (π : V → Fin k) :
    H.connectivityMetric π = ∑ e ∈ H.edges, (H.connectivity π e - 1) * H.edgeWeight e := by
  rfl

/-- A block `i` lies in `Λ(e)` iff `e` has positive pin count in block `i`. -/
theorem mem_connectivitySet_iff {π : V → Fin k} {e : E} {i : Fin k} :
    i ∈ H.connectivitySet π e ↔ 0 < H.pinCount π e i := by
  rw [connectivitySet, Finset.mem_image, H.pinCount_pos_iff]

/-- A block `i` lies in `Λ(e)` iff some pin of `e` is assigned to block `i`. -/
theorem mem_connectivitySet_iff_exists {π : V → Fin k} {e : E} {i : Fin k} :
    i ∈ H.connectivitySet π e ↔ ∃ v ∈ H.inc e, π v = i := by
  rw [H.mem_connectivitySet_iff, H.pinCount_pos_iff]

/-- Connectivity set `Λ(e)` as the blocks with positive pin count. -/
theorem connectivitySet_eq_filter_pinCount_pos (π : V → Fin k) (e : E) :
    H.connectivitySet π e = Finset.univ.filter fun i ↦ 0 < H.pinCount π e i := by
  ext i
  simp [mem_connectivitySet_iff]

/-- Connectivity `λ(e)` equals the number of blocks with positive pin count in `e`. -/
theorem connectivity_eq_card_filter_pinCount_pos (π : V → Fin k) (e : E) :
    H.connectivity π e = #(Finset.univ.filter fun i ↦ 0 < H.pinCount π e i) := by
  rw [connectivity, connectivitySet_eq_filter_pinCount_pos]

/-- Every nonempty hyperedge has positive connectivity. -/
theorem connectivity_pos_of_nonempty {π : V → Fin k} {e : E} (hne : (H.inc e).Nonempty) :
    0 < H.connectivity π e := by
  obtain ⟨v, hv⟩ := hne
  exact Finset.card_pos.mpr ⟨π v, Finset.mem_image_of_mem π hv⟩

/-- A hyperedge is a cut hyperedge iff it contains two pins assigned to distinct blocks. -/
theorem isCutEdge_iff_exists_ne {π : V → Fin k} {e : E} :
    H.IsCutEdge π e ↔ ∃ u ∈ H.inc e, ∃ v ∈ H.inc e, π u ≠ π v := by
  unfold IsCutEdge connectivity connectivitySet
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    exact ⟨u, hu, v, hv, hab⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨π u, Finset.mem_image_of_mem π hu, π v, Finset.mem_image_of_mem π hv, huv⟩

/-- Hypergraph bipartition cut weight for a vertex subset `X`: sum of weights of hyperedges having
at least one pin in `X` and at least one pin outside `X`. -/
def hypergraphCut [DecidableEq V] (X : Finset V) : ℕ :=
  ∑ e ∈ H.edges with (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty, H.edgeWeight e

/-- Characterization of `hypergraphCut` as a filtered `Finset` sum. -/
theorem hypergraphCut_eq_sum [DecidableEq V] (X : Finset V) :
    H.hypergraphCut X =
      ∑ e ∈ H.edges with (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty, H.edgeWeight e := by
  rfl

/-- On any 2-way partition `π : V → Fin 2`, the connectivity metric `(λ - 1)(π)` equals the
hypergraph cut weight of block `0` (`main.tex:284, 536`). -/
theorem connectivityMetric_two_eq_hypergraphCut [DecidableEq V] (π : V → Fin 2) :
    H.connectivityMetric π = H.hypergraphCut (H.block π 0) := by
  unfold connectivityMetric hypergraphCut
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : H.connectivity π e ≤ 2 := by
    calc H.connectivity π e ≤ #(Finset.univ : Finset (Fin 2)) :=
          Finset.card_le_univ _
      _ = 2 := by simp
  have hcut_iff :
      ((H.inc e ∩ H.block π 0).Nonempty ∧ (H.inc e \ H.block π 0).Nonempty) ↔
        H.connectivity π e = 2 := by
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      rw [Finset.mem_inter, mem_block_iff] at hu
      rw [Finset.mem_sdiff, mem_block_iff] at hv
      have hv1 : π v ≠ 0 := fun h0 ↦ hv.2 ⟨H.inc_subset_verts he hv.1, h0⟩
      have hgt : 1 < H.connectivity π e :=
        H.isCutEdge_iff_exists_ne.mpr ⟨u, hu.1, v, hv.1, by omega⟩
      omega
    · intro h2
      have h0mem : (0 : Fin 2) ∈ H.connectivitySet π e := by
        by_contra h0
        have hsub : H.connectivitySet π e ⊆ {1} := by
          intro x hx
          fin_cases x
          · exact absurd hx h0
          · simp
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        change H.connectivity π e ≤ 1 at this
        omega
      have h1mem : (1 : Fin 2) ∈ H.connectivitySet π e := by
        by_contra h1
        have hsub : H.connectivitySet π e ⊆ {0} := by
          intro x hx
          fin_cases x
          · simp
          · exact absurd hx h1
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        change H.connectivity π e ≤ 1 at this
        omega
      rcases Finset.mem_image.mp h0mem with ⟨u, hu, hu0⟩
      rcases Finset.mem_image.mp h1mem with ⟨v, hv, hv1⟩
      refine ⟨⟨u, Finset.mem_inter.mpr ⟨hu, H.mem_block_iff.mpr ⟨H.inc_subset_verts he hu, hu0⟩⟩⟩,
        ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun h ↦ by
          have := (H.mem_block_iff.mp h).2
          rw [hv1] at this
          exact absurd this (by decide)⟩⟩⟩
  split_ifs with h
  · rw [hcut_iff.mp h]
    simp
  · have hne2 : H.connectivity π e ≠ 2 := mt hcut_iff.mpr h
    have hsub0 : H.connectivity π e - 1 = 0 := by omega
    simp [hsub0]

/-! ### Single-vertex moves, pin-count updates, and exact move gains (`main.tex:382, 434-443`) -/

/-- Partition obtained by moving vertex `v` to target block `t`. -/
def movePartition [DecidableEq V] (π : V → Fin k) (v : V) (t : Fin k) : V → Fin k :=
  Function.update π v t

/-- Moving `v` to its current block leaves `π` unchanged. -/
@[simp]
theorem movePartition_self [DecidableEq V] (π : V → Fin k) (v : V) :
    movePartition π v (π v) = π := by
  exact Function.update_eq_self v π

/-- Evaluation of `movePartition` at the moved vertex. -/
@[simp]
theorem movePartition_apply_self [DecidableEq V] (π : V → Fin k) (v : V) (t : Fin k) :
    movePartition π v t v = t := by
  exact Function.update_self v t π

/-- Evaluation of `movePartition` at any other vertex. -/
@[simp]
theorem movePartition_apply_ne [DecidableEq V] (π : V → Fin k) {v u : V} (t : Fin k)
    (h : u ≠ v) : movePartition π v t u = π u := by
  exact Function.update_of_ne h t π

/-- Exact connectivity-metric gain `gain(π, v, t) = (λ - 1)(π) - (λ - 1)(π[v ↦ t])` of moving
vertex `v` to target block `t` (`main.tex:225, 382`). -/
def moveGain [DecidableEq V] (π : V → Fin k) (v : V) (t : Fin k) : ℤ :=
  (H.connectivityMetric π : ℤ) - (H.connectivityMetric (movePartition π v t) : ℤ)

/-- Characterization of `moveGain` as the difference of connectivity metrics. -/
theorem moveGain_eq_sub_connectivityMetric [DecidableEq V] (π : V → Fin k) (v : V) (t : Fin k) :
    H.moveGain π v t =
      (H.connectivityMetric π : ℤ) - (H.connectivityMetric (movePartition π v t) : ℤ) := by
  rfl

/-- Characterization of `moveGain` as a sum of per-hyperedge connectivity changes across `E(H)`. -/
theorem moveGain_eq_sum_edges [DecidableEq V] (π : V → Fin k) (v : V) (t : Fin k) :
    H.moveGain π v t =
      ∑ e ∈ H.edges,
        ((((H.connectivity π e - 1) * H.edgeWeight e : ℕ) : ℤ) -
          (((H.connectivity (movePartition π v t) e - 1) * H.edgeWeight e : ℕ) : ℤ)) := by
  unfold moveGain connectivityMetric
  push_cast
  rw [Finset.sum_sub_distrib]

/-- Moving a vertex to its current block has gain `0`. -/
@[simp]
theorem moveGain_self [DecidableEq V] (π : V → Fin k) (v : V) :
    H.moveGain π v (π v) = 0 := by
  simp [moveGain]

/-- Two-step pin-count update of Algorithm 2 (`main.tex:435-442`): given pin counts `φ`, source
block `s`, and target block `t`, decrements `φ[s]` by `1` and increments `φ[t]` by `1`. -/
def updatePinCount (φ : Fin k → ℕ) (s t : Fin k) : Fin k → ℕ :=
  let φ₁ := Function.update φ s (φ s - 1)
  Function.update φ₁ t (φ₁ t + 1)

/-- Two-step hyperedge gain contribution of Algorithm 2 (`main.tex:435-442`): given pin counts `φ`,
edge weight `w`, source block `s`, and target block `t`, adds `+w` if decrementing `φ[s]` reaches
`0` and subtracts `-w` if incrementing `φ[t]` reaches `1`. -/
def edgePinMoveGain (φ : Fin k → ℕ) (w : ℕ) (s t : Fin k) : ℤ :=
  let φ₁ := Function.update φ s (φ s - 1)
  let g₁ : ℤ := if φ₁ s = 0 then (w : ℤ) else 0
  let φ₂ := Function.update φ₁ t (φ₁ t + 1)
  if φ₂ t = 1 then g₁ - (w : ℤ) else g₁

/-- When `t = s` and `φ s > 0`, the two-step pin-count contribution is `0`. -/
theorem edgePinMoveGain_self (φ : Fin k → ℕ) (w : ℕ) (s : Fin k) (hpos : 0 < φ s) :
    edgePinMoveGain φ w s s = 0 := by
  unfold edgePinMoveGain
  simp only [Function.update_self]
  by_cases h1 : φ s = 1
  · simp [h1]
  · have hs1 : φ s - 1 ≠ 0 := by omega
    simp [hs1]

/-- Explicit formula for `edgePinMoveGain` when `s ≠ t`. -/
theorem edgePinMoveGain_ne (φ : Fin k → ℕ) (w : ℕ) {s t : Fin k} (hst : s ≠ t) :
    edgePinMoveGain φ w s t =
      (if φ s - 1 = 0 then (w : ℤ) else 0) - (if φ t + 1 = 1 then (w : ℤ) else 0) := by
  unfold edgePinMoveGain
  simp only [Function.update_self, Function.update_of_ne hst.symm]
  split_ifs <;> omega

/-- Moving a vertex not incident to `e` leaves all pin counts of `e` unchanged. -/
theorem pinCount_movePartition_of_notMem [DecidableEq V] (π : V → Fin k) {e : E} {v : V}
    (hv : v ∉ H.inc e) (t : Fin k) (i : Fin k) :
    H.pinCount (movePartition π v t) e i = H.pinCount π e i := by
  unfold pinCount
  congr 1
  refine Finset.filter_congr fun u hu ↦ ?_
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  simp [movePartition_apply_ne π t huv]

/-- Moving a vertex not incident to `e` leaves the connectivity `λ(e)` unchanged. -/
theorem connectivity_movePartition_of_notMem [DecidableEq V] (π : V → Fin k) {e : E} {v : V}
    (hv : v ∉ H.inc e) (t : Fin k) :
    H.connectivity (movePartition π v t) e = H.connectivity π e := by
  rw [connectivity_eq_card_filter_pinCount_pos, connectivity_eq_card_filter_pinCount_pos]
  congr 1
  ext i
  simp [H.pinCount_movePartition_of_notMem π hv t i]

/-- Moving a pin `v ∈ e` from `π v` to `t` updates the pin-count vector `φ_e` by exactly
`updatePinCount` (`main.tex:435-442`). -/
theorem pinCount_movePartition_eq_updatePinCount [DecidableEq V] (π : V → Fin k) {e : E} {v : V}
    (hv : v ∈ H.inc e) (t : Fin k) :
    H.pinCount (movePartition π v t) e = updatePinCount (H.pinCount π e) (π v) t := by
  ext i
  unfold updatePinCount pinCount
  by_cases hts : t = π v
  · subst hts
    rw [movePartition_self]
    by_cases hi : i = π v
    · subst hi
      simp only [Function.update_self]
      have hpos : 0 < #((H.inc e).filter fun u ↦ π u = π v) :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      omega
    · simp [Function.update_of_ne hi]
  · have hv_mem : v ∈ (H.inc e).filter fun u ↦ π u = π v := Finset.mem_filter.mpr ⟨hv, rfl⟩
    have hv_notMem_t : v ∉ (H.inc e).filter fun u ↦ π u = t := by
      simp [Ne.symm hts]
    by_cases hit : i = t
    · subst hit
      simp only [Function.update_self, Function.update_of_ne hts]
      have hset : ((H.inc e).filter fun u ↦ movePartition π v i u = i) =
          insert v ((H.inc e).filter fun u ↦ π u = i) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases huv : u = v
        · subst huv; simp [hv]
        · simp [huv]
      rw [hset, Finset.card_insert_of_notMem hv_notMem_t]
    · by_cases his : i = π v
      · subst his
        simp only [Function.update_of_ne hit, Function.update_self]
        have hset : ((H.inc e).filter fun u ↦ movePartition π v t u = π v) =
            ((H.inc e).filter fun u ↦ π u = π v).erase v := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases huv : u = v
          · subst huv; simp [hts]
          · simp [huv]
        rw [hset, Finset.card_erase_of_mem hv_mem]
      · simp only [Function.update_of_ne hit, Function.update_of_ne his]
        congr 1
        refine Finset.filter_congr fun u _ ↦ ?_
        by_cases huv : u = v
        · subst huv; simp [Ne.symm hit, Ne.symm his]
        · simp [movePartition_apply_ne π t huv]

/-- For a hyperedge `e` containing `v`, its exact change in `(λ(e) - 1) ω(e)` upon moving `v` to
`t` equals the two-step pin-count update `edgePinMoveGain` (`main.tex:435-442`). -/
theorem edge_connectivity_diff_eq_edgePinMoveGain [DecidableEq V] (π : V → Fin k) {e : E} {v : V}
    (hv : v ∈ H.inc e) (t : Fin k) :
    (((H.connectivity π e - 1) * H.edgeWeight e : ℕ) : ℤ) -
        (((H.connectivity (movePartition π v t) e - 1) * H.edgeWeight e : ℕ) : ℤ) =
      edgePinMoveGain (H.pinCount π e) (H.edgeWeight e) (π v) t := by
  have hpos_pre : 0 < H.connectivity π e := H.connectivity_pos_of_nonempty ⟨v, hv⟩
  have hpos_post : 0 < H.connectivity (movePartition π v t) e :=
    H.connectivity_pos_of_nonempty ⟨v, hv⟩
  have hpin_pos : 0 < H.pinCount π e (π v) := (H.pinCount_pos_iff π e (π v)).mpr ⟨v, hv, rfl⟩
  by_cases hst : π v = t
  · rw [← hst, movePartition_self, sub_self, edgePinMoveGain_self _ _ _ hpin_pos]
  · rw [edgePinMoveGain_ne _ _ hst]
    have hupd := H.pinCount_movePartition_eq_updatePinCount π hv t
    have hcard : (H.connectivity π e : ℤ) - (H.connectivity (movePartition π v t) e : ℤ) =
        (if H.pinCount π e (π v) - 1 = 0 then (1 : ℤ) else 0) -
          (if H.pinCount π e t + 1 = 1 then (1 : ℤ) else 0) := by
      rw [connectivity_eq_card_filter_pinCount_pos, connectivity_eq_card_filter_pinCount_pos, hupd]
      let P : Fin k → Prop := fun i ↦ 0 < H.pinCount π e i
      let Q : Fin k → Prop := fun i ↦ 0 < updatePinCount (H.pinCount π e) (π v) t i
      have hPQ_ne : ∀ i, i ≠ π v → i ≠ t → (Q i ↔ P i) := fun i hs ht ↦ by
        simp [P, Q, updatePinCount, Function.update_of_ne ht, Function.update_of_ne hs]
      have hP_s : P (π v) := hpin_pos
      have hQ_s : Q (π v) ↔ 0 < H.pinCount π e (π v) - 1 := by
        simp [Q, updatePinCount, Function.update_of_ne hst, Function.update_self]
      have hQ_t : Q t := by
        simp [Q, updatePinCount, Function.update_self]
      have hsum_P : (#(Finset.univ.filter P) : ℤ) =
          ∑ i : Fin k, if P i then (1 : ℤ) else 0 := by
        simp [Finset.sum_boole]
      have hsum_Q : (#(Finset.univ.filter Q) : ℤ) =
          ∑ i : Fin k, if Q i then (1 : ℤ) else 0 := by
        simp [Finset.sum_boole]
      change (#(Finset.univ.filter P) : ℤ) - (#(Finset.univ.filter Q) : ℤ) = _
      rw [hsum_P, hsum_Q, ← Finset.sum_sub_distrib]
      have hpair : (∑ i : Fin k, ((if P i then (1 : ℤ) else 0) - if Q i then 1 else 0)) =
          ((if P (π v) then (1 : ℤ) else 0) - if Q (π v) then 1 else 0) +
            ((if P t then (1 : ℤ) else 0) - if Q t then 1 else 0) := by
        have hsub : ({π v, t} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hst]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hPQ_ne i hi.1 hi.2]
      rw [hpair]
      simp only [hP_s, hQ_s, hQ_t, ↓reduceIte]
      have hPt : P t ↔ H.pinCount π e t ≠ 0 := by simp [P, Nat.pos_iff_ne_zero]
      split_ifs <;> omega
    have hmul : (((H.connectivity π e - 1) * H.edgeWeight e : ℕ) : ℤ) -
        (((H.connectivity (movePartition π v t) e - 1) * H.edgeWeight e : ℕ) : ℤ) =
        ((H.connectivity π e : ℤ) - (H.connectivity (movePartition π v t) e : ℤ)) *
          (H.edgeWeight e : ℤ) := by
      push_cast [Nat.cast_sub hpos_pre, Nat.cast_sub hpos_post]
      ring
    rw [hmul, hcard]
    split_ifs <;> ring

/-- Exact expression of single-vertex move gain as the sum of Algorithm 2's two-step pin-count
contributions over all incident hyperedges `e ∈ I(v)` (`main.tex:435-442, 455-456`). -/
theorem moveGain_eq_sum_edgePinMoveGain [DecidableEq V] (π : V → Fin k) (v : V) (t : Fin k) :
    H.moveGain π v t =
      ∑ e ∈ H.incNets v, edgePinMoveGain (H.pinCount π e) (H.edgeWeight e) (π v) t := by
  classical
  unfold moveGain connectivityMetric
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hsub : H.incNets v ⊆ H.edges := MultiHypergraph.incEdges_subset_edges _ v
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have hv : v ∈ H.inc e := (H.mem_incNets_iff.mp he).2
    simpa [Nat.cast_mul] using H.edge_connectivity_diff_eq_edgePinMoveGain π hv t
  · intro e he hnot
    have hv : v ∉ H.inc e := fun h ↦ hnot (H.mem_incNets_iff.mpr ⟨he, h⟩)
    rw [H.connectivity_movePartition_of_notMem π hv t, sub_self]

/-- Standard pin-count gain formula for `t ≠ π v`: moving `v` from `π v` to `t` gains `+ω(e)` on
incident hyperedges where `v` is the unique pin in `π v` (`φ_e[π v] = 1`) and loses `-ω(e)` on
incident hyperedges currently absent from `t` (`φ_e[t] = 0`) (`main.tex:436-442, 455-456`). -/
theorem moveGain_eq_sum_incEdges [DecidableEq V] (π : V → Fin k) (v : V) {t : Fin k}
    (hst : π v ≠ t) :
    H.moveGain π v t =
      ∑ e ∈ H.incNets v,
        ((if H.pinCount π e (π v) = 1 then (H.edgeWeight e : ℤ) else 0) -
          (if H.pinCount π e t = 0 then (H.edgeWeight e : ℤ) else 0)) := by
  rw [H.moveGain_eq_sum_edgePinMoveGain π v t]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hv : v ∈ H.inc e := (H.mem_incNets_iff.mp he).2
  have hpos : 0 < H.pinCount π e (π v) := (H.pinCount_pos_iff π e (π v)).mpr ⟨v, hv, rfl⟩
  rw [edgePinMoveGain_ne _ _ hst]
  have h1 : (H.pinCount π e (π v) - 1 = 0) ↔ (H.pinCount π e (π v) = 1) := by omega
  simp [h1]

end Partitions

end WeightedHypergraph

end Papers.arxiv_2504_12013
