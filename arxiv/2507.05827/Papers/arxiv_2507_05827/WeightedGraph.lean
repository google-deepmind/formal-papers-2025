/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Judicious Partitions in Edge-Weighted Graphs with Bounded Maximum Weighted Degree
   Authors: Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
   Source: https://arxiv.org/abs/2507.05827v1 (arXiv:2507.05827v1)
   Copyright: Copyright © 2025 Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ;
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this formalization. -/

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge-Weighted Graphs, Weighted Degrees, and Induced Weights

This module develops the foundational finite edge-weighted graph, weighted degree, induced subgraph
weight, cut weight, and degree-extremum API on Mathlib's `SimpleGraph`, bridging to
`WeightedGraph.IsGraphWeight` and `WeightedGraph.simpleGraphWeight`.

## Main declarations

- **Edge weights and bridges**: `IsEdgeWeight`, `IsEdgeWeight.isGraphWeight`,
  `isEdgeWeight_simpleGraphWeight`, `IsEdgeWeight.induce`, `IsEdgeWeight.mono`.
- **Vertex-to-set weights and weighted degrees**: `vertexWeightTo`, `weightedDegree`,
  `maxWeightedDegree`, `avgWeightedDegree`, `avgWeightedDegree_le_maxWeightedDegree`.
- **Induced and cut weights**: `inducedWeight`, `betweenWeight`, `totalWeight`,
  `two_mul_inducedWeight_eq`, `inducedWeight_insert`, `inducedWeight_erase`,
  `inducedWeight_union_disjoint`, `two_mul_totalWeight_eq_sum_weightedDegree`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 1
`\subsection{Our contribution}`: definitions of $w : E(G) \to \mathbb{R}_{\ge 0}$, $w(v)$,
$\Delta_w(G)$, $d_w(G)$, $w(G[V_i])$, and $w_X(v)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### Edge Weights and Bridges to `WeightedGraph` -/

section EdgeWeight

variable {V : Type*}

/-- A symmetric nonnegative function `w : V → V → ℝ` vanishing on non-edges of `G` is a
nonnegative edge weight for `G`. -/
def IsEdgeWeight (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ w u v) ∧ (∀ u v, w u v = w v u) ∧ ∀ u v, ¬ G.Adj u v → w u v = 0

lemma isEdgeWeight_def (G : SimpleGraph V) (w : V → V → ℝ) :
    IsEdgeWeight G w =
      ((∀ u v, 0 ≤ w u v) ∧ (∀ u v, w u v = w v u) ∧ ∀ u v, ¬ G.Adj u v → w u v = 0) := by
  rw [IsEdgeWeight]

@[simp, grind =]
lemma isEdgeWeight_iff (G : SimpleGraph V) (w : V → V → ℝ) :
    IsEdgeWeight G w ↔
      (∀ u v, 0 ≤ w u v) ∧ (∀ u v, w u v = w v u) ∧ ∀ u v, ¬ G.Adj u v → w u v = 0 :=
  Iff.rfl

lemma IsEdgeWeight.nonneg {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (u v : V) : 0 ≤ w u v := hw.1 u v

lemma IsEdgeWeight.symm {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (u v : V) : w u v = w v u := hw.2.1 u v

lemma IsEdgeWeight.eq_zero_of_not_adj {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {u v : V} (h : ¬ G.Adj u v) : w u v = 0 := hw.2.2 u v h

lemma IsEdgeWeight.self_eq_zero {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (v : V) : w v v = 0 := hw.eq_zero_of_not_adj G.irrefl

/-- On a finite vertex type, every edge weight `w` for `G` is a locally summable graph weight in
the sense of `WeightedGraph.IsGraphWeight`. -/
theorem IsEdgeWeight.isGraphWeight [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : WeightedGraph.IsGraphWeight w := by
  let _ := Fintype.ofFinite V
  exact ⟨hw.nonneg, hw.symm, hw.self_eq_zero,
    fun v ↦ summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦ absurd (Finset.mem_univ y) hy⟩

/-- The canonical `{0, 1}`-valued weight `WeightedGraph.simpleGraphWeight G` is an edge weight
for `G`. -/
theorem isEdgeWeight_simpleGraphWeight (G : SimpleGraph V) :
    IsEdgeWeight G (WeightedGraph.simpleGraphWeight G) := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v h ↦ WeightedGraph.simpleGraphWeight_of_not_adj h⟩
  · by_cases h : G.Adj u v <;> simp [h]
  · by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun ha ↦ h ha.symm
      simp [h, h']

/-- Restriction of an edge weight of `G` to an induced subgraph `G.induce S` is an edge weight
for `G.induce S`. -/
theorem IsEdgeWeight.induce {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (S : Set V) : IsEdgeWeight (G.induce S) (fun u v : S ↦ w u v) :=
  ⟨fun u v ↦ hw.nonneg u v, fun u v ↦ hw.symm u v,
    fun u v h ↦ hw.eq_zero_of_not_adj (by simpa [induce_adj] using h)⟩

/-- Monotonicity of `IsEdgeWeight` under subgraph inclusion `G ≤ H`. -/
theorem IsEdgeWeight.mono {G H : SimpleGraph V} (hle : G ≤ H) {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : IsEdgeWeight H w :=
  ⟨hw.nonneg, hw.symm, fun _ _ h ↦ hw.eq_zero_of_not_adj fun ha ↦ h (hle ha)⟩

end EdgeWeight

/-! ### Vertex-to-Set Weights and Weighted Degrees -/

section VertexWeights

variable {V : Type*}

/-- The total weight of edges of `G` incident from `v` into `X`,
`w_X(v) = ∑ x ∈ X, w(v, x)` (with non-edges contributing `0`). -/
noncomputable def vertexWeightTo (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) (v : V) :
    ℝ := by
  classical exact ∑ x ∈ X, if G.Adj v x then w v x else 0

lemma vertexWeightTo_def (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) (v : V) :
    vertexWeightTo G w X v = by classical exact ∑ x ∈ X, if G.Adj v x then w v x else 0 := by
  rw [vertexWeightTo]

lemma vertexWeightTo_eq_sum_ite (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (X : Finset V) (v : V) :
    vertexWeightTo G w X v = ∑ x ∈ X, if G.Adj v x then w v x else 0 := by
  classical
  rw [vertexWeightTo_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> rfl

/-- For an edge weight `w` of `G`, `vertexWeightTo G w X v` equals the raw sum
`∑ x ∈ X, w v x`. -/
theorem vertexWeightTo_eq_sum {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Finset V) (v : V) : vertexWeightTo G w X v = ∑ x ∈ X, w v x := by
  classical
  rw [vertexWeightTo_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rfl
  · exact (hw.eq_zero_of_not_adj h).symm

lemma vertexWeightTo_nonneg {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Finset V) (v : V) : 0 ≤ vertexWeightTo G w X v := by
  rw [vertexWeightTo_eq_sum hw]
  exact Finset.sum_nonneg fun x _ ↦ hw.nonneg v x

@[simp, grind =]
lemma vertexWeightTo_empty (G : SimpleGraph V) (w : V → V → ℝ) (v : V) :
    vertexWeightTo G w ∅ v = 0 := by
  classical
  rw [vertexWeightTo_eq_sum_ite, Finset.sum_empty]

lemma vertexWeightTo_singleton_of_adj {G : SimpleGraph V} (w : V → V → ℝ) {x v : V}
    (h : G.Adj v x) : vertexWeightTo G w {x} v = w v x := by
  classical
  rw [vertexWeightTo_eq_sum_ite, Finset.sum_singleton]
  simp [h]

lemma vertexWeightTo_singleton_of_not_adj {G : SimpleGraph V} (w : V → V → ℝ) {x v : V}
    (h : ¬ G.Adj v x) : vertexWeightTo G w {x} v = 0 := by
  classical
  rw [vertexWeightTo_eq_sum_ite, Finset.sum_singleton]
  simp [h]

lemma vertexWeightTo_singleton {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (x v : V) : vertexWeightTo G w {x} v = w v x := by
  rw [vertexWeightTo_eq_sum hw, Finset.sum_singleton]

@[simp, grind =]
lemma vertexWeightTo_disjUnion (G : SimpleGraph V) (w : V → V → ℝ) (X Y : Finset V)
    (h : Disjoint X Y) (v : V) :
    vertexWeightTo G w (X.disjUnion Y h) v =
      vertexWeightTo G w X v + vertexWeightTo G w Y v := by
  classical
  simp only [vertexWeightTo_eq_sum_ite, Finset.sum_disjUnion]

lemma vertexWeightTo_union [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ) (X Y : Finset V)
    (v : V) :
    vertexWeightTo G w (X ∪ Y) v + vertexWeightTo G w (X ∩ Y) v =
      vertexWeightTo G w X v + vertexWeightTo G w Y v := by
  classical
  simp only [vertexWeightTo_eq_sum_ite]
  exact Finset.sum_union_inter

lemma vertexWeightTo_union_of_disjoint [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {X Y : Finset V} (h : Disjoint X Y) (v : V) :
    vertexWeightTo G w (X ∪ Y) v = vertexWeightTo G w X v + vertexWeightTo G w Y v := by
  classical
  simp only [vertexWeightTo_eq_sum_ite]
  exact Finset.sum_union h

lemma vertexWeightTo_sdiff [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {X Y : Finset V} (h : Y ⊆ X) (v : V) :
    vertexWeightTo G w (X \ Y) v = vertexWeightTo G w X v - vertexWeightTo G w Y v := by
  classical
  simp only [vertexWeightTo_eq_sum_ite]
  exact Finset.sum_sdiff_eq_sub h

lemma vertexWeightTo_insert [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {x : V} {X : Finset V} (hx : x ∉ X) (v : V) :
    vertexWeightTo G w (insert x X) v =
      vertexWeightTo G w {x} v + vertexWeightTo G w X v := by
  classical
  simp only [vertexWeightTo_eq_sum_ite, Finset.sum_insert hx, Finset.sum_singleton]

lemma IsEdgeWeight.vertexWeightTo_insert [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {x : V} {X : Finset V} (hx : x ∉ X) (v : V) :
    vertexWeightTo G w (insert x X) v = w v x + vertexWeightTo G w X v := by
  rw [Papers.arxiv_2507_05827.vertexWeightTo_insert G w hx v, vertexWeightTo_singleton hw]

lemma vertexWeightTo_insert_self [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X : Finset V) (v : V) : vertexWeightTo G w (insert v X) v = vertexWeightTo G w X v := by
  by_cases hv : v ∈ X
  · rw [Finset.insert_eq_of_mem hv]
  · rw [vertexWeightTo_insert G w hv v, vertexWeightTo_singleton_of_not_adj w G.irrefl, zero_add]

lemma vertexWeightTo_erase [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {x : V} {X : Finset V} (hx : x ∈ X) (v : V) :
    vertexWeightTo G w (X.erase x) v =
      vertexWeightTo G w X v - vertexWeightTo G w {x} v := by
  have h := vertexWeightTo_insert G w (Finset.notMem_erase x X) v
  rw [Finset.insert_erase hx] at h
  linarith

lemma IsEdgeWeight.vertexWeightTo_erase [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {x : V} {X : Finset V} (hx : x ∈ X) (v : V) :
    vertexWeightTo G w (X.erase x) v = vertexWeightTo G w X v - w v x := by
  rw [Papers.arxiv_2507_05827.vertexWeightTo_erase G w hx v, vertexWeightTo_singleton hw]

lemma vertexWeightTo_erase_self [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X : Finset V) (v : V) : vertexWeightTo G w (X.erase v) v = vertexWeightTo G w X v := by
  by_cases hv : v ∈ X
  · rw [vertexWeightTo_erase G w hv v, vertexWeightTo_singleton_of_not_adj w G.irrefl, sub_zero]
  · rw [Finset.erase_eq_of_notMem hv]

lemma vertexWeightTo_mono {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {X Y : Finset V} (h : X ⊆ Y) (v : V) :
    vertexWeightTo G w X v ≤ vertexWeightTo G w Y v := by
  rw [vertexWeightTo_eq_sum hw, vertexWeightTo_eq_sum hw]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ ↦ hw.nonneg v x

/-- For the `{0, 1}`-weight of `G`, `vertexWeightTo` counts the neighbors of `v` in `X`. -/
theorem vertexWeightTo_simpleGraphWeight [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) (v : V) [Fintype (G.neighborSet v)] :
    vertexWeightTo G (WeightedGraph.simpleGraphWeight G) X v =
      ((X ∩ G.neighborFinset v).card : ℝ) := by
  classical
  rw [vertexWeightTo_eq_sum (isEdgeWeight_simpleGraphWeight G)]
  calc ∑ x ∈ X, WeightedGraph.simpleGraphWeight G v x
      = ∑ x ∈ X, if x ∈ G.neighborFinset v then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases h : G.Adj v x
          · simp [h]
          · simp [h]
    _ = ((X ∩ G.neighborFinset v).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- The weighted degree of a vertex `v` in `G` with respect to `w`. -/
noncomputable def weightedDegree (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (v : V) : ℝ :=
  vertexWeightTo G w Finset.univ v

lemma weightedDegree_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (v : V) :
    weightedDegree G w v = vertexWeightTo G w Finset.univ v := by
  rw [weightedDegree]

lemma weightedDegree_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (v : V) : 0 ≤ weightedDegree G w v :=
  vertexWeightTo_nonneg hw Finset.univ v

lemma vertexWeightTo_le_weightedDegree {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (X : Finset V) (v : V) :
    vertexWeightTo G w X v ≤ weightedDegree G w v :=
  vertexWeightTo_mono hw (Finset.subset_univ X) v

lemma vertexWeightTo_add_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X : Finset V) (v : V) :
    vertexWeightTo G w X v + vertexWeightTo G w (Finset.univ \ X) v = weightedDegree G w v := by
  rw [← vertexWeightTo_union_of_disjoint G w disjoint_sdiff_self_right v,
    Finset.union_sdiff_of_subset (Finset.subset_univ X), weightedDegree_def]

/-- The weighted degree of `v` equals the sum of `w v u` over `u ∈ G.neighborFinset v`. -/
theorem weightedDegree_eq_sum_neighborFinset (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (v : V) [Fintype (G.neighborSet v)] :
    weightedDegree G w v = ∑ u ∈ G.neighborFinset v, w v u := by
  classical
  rw [weightedDegree_def, vertexWeightTo_eq_sum_ite]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- For the `{0, 1}`-weight of `G`, `weightedDegree` equals the combinatorial degree `G.degree v`.
-/
theorem weightedDegree_simpleGraphWeight (G : SimpleGraph V) [Fintype V] (v : V)
    [Fintype (G.neighborSet v)] :
    weightedDegree G (WeightedGraph.simpleGraphWeight G) v = (G.degree v : ℝ) := by
  rw [weightedDegree_eq_sum_neighborFinset]
  calc ∑ u ∈ G.neighborFinset v, WeightedGraph.simpleGraphWeight G v u
      = ∑ u ∈ G.neighborFinset v, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          exact WeightedGraph.simpleGraphWeight_of_adj ((G.mem_neighborFinset v u).mp hu)
    _ = (G.degree v : ℝ) := by simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- On an induced subgraph `G.induce S`, the weighted degree of any vertex `v : S` is at most its
weighted degree in `G`. -/
theorem weightedDegree_induce_le {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (S : Set V) [Fintype S] (v : S) :
    weightedDegree (G.induce S) (fun x y : S ↦ w x y) v ≤ weightedDegree G w v := by
  classical
  rw [weightedDegree_def, vertexWeightTo_eq_sum (hw.induce S), weightedDegree_def,
    vertexWeightTo_eq_sum hw]
  calc ∑ x : S, w v x
      = ∑ x ∈ (Finset.univ : Finset S).map (Function.Embedding.subtype _), w v x := by
          rw [Finset.sum_map]; rfl
    _ ≤ ∑ x : V, w v x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ ↦ hw.nonneg v x

/-- On an induced subgraph `G.induce (S : Set V)`, the weighted degree of `v : S` equals
`vertexWeightTo G w S v`. -/
theorem weightedDegree_induce_eq_vertexWeightTo (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Finset V) (v : (S : Set V)) :
    weightedDegree (G.induce (S : Set V)) (fun x y : (S : Set V) ↦ w x y) v =
      vertexWeightTo G w S v := by
  classical
  simp only [weightedDegree_def, vertexWeightTo_eq_sum_ite, induce_adj]
  rw [← Finset.sum_coe_sort S (fun x ↦ if G.Adj v.1 x then w v.1 x else 0)]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : G.Adj v.1 x.1 <;> simp [h]

end VertexWeights

/-! ### Induced Weights, Cut Weights, Total Weight, and Degree Extrema -/

section GraphWeights

variable {V : Type*}

/-- The total weight `w(G[X])` of edges of `G` with both endpoints in `X`. -/
noncomputable def inducedWeight (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) : ℝ := by
  classical exact (1 / 2 : ℝ) * ∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then w u v else 0

lemma inducedWeight_def (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) :
    inducedWeight G w X =
      by classical exact (1 / 2 : ℝ) * ∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then w u v else 0 := by
  rw [inducedWeight]

lemma inducedWeight_eq_sum_vertexWeightTo (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) :
    inducedWeight G w X = (1 / 2 : ℝ) * ∑ u ∈ X, vertexWeightTo G w X u := by
  classical
  simp only [inducedWeight_def, vertexWeightTo_eq_sum_ite]

lemma inducedWeight_eq_sum {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Finset V) :
    inducedWeight G w X = (1 / 2 : ℝ) * ∑ u ∈ X, ∑ v ∈ X, w u v := by
  rw [inducedWeight_eq_sum_vertexWeightTo]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ vertexWeightTo_eq_sum hw X u

/-- Double the induced weight `2 * w(G[X])` equals the sum of `vertexWeightTo` over `X`. -/
lemma two_mul_inducedWeight_eq (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) :
    2 * inducedWeight G w X = ∑ u ∈ X, vertexWeightTo G w X u := by
  rw [inducedWeight_eq_sum_vertexWeightTo]; ring

lemma inducedWeight_nonneg {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Finset V) : 0 ≤ inducedWeight G w X := by
  rw [inducedWeight_eq_sum_vertexWeightTo]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ vertexWeightTo_nonneg hw X u)

@[simp, grind =]
lemma inducedWeight_empty (G : SimpleGraph V) (w : V → V → ℝ) : inducedWeight G w ∅ = 0 := by
  rw [inducedWeight_eq_sum_vertexWeightTo, Finset.sum_empty, mul_zero]

@[simp, grind =]
lemma inducedWeight_singleton (G : SimpleGraph V) (w : V → V → ℝ) (x : V) :
    inducedWeight G w {x} = 0 := by
  rw [inducedWeight_eq_sum_vertexWeightTo, Finset.sum_singleton,
    vertexWeightTo_singleton_of_not_adj w G.irrefl, mul_zero]

/-- Inserting a fresh vertex `x ∉ X` increases `inducedWeight` by `w_X(x)`. -/
lemma inducedWeight_insert [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {x : V} {X : Finset V} (hx : x ∉ X) :
    inducedWeight G w (insert x X) = inducedWeight G w X + vertexWeightTo G w X x := by
  have h2 : 2 * inducedWeight G w (insert x X) =
      2 * (inducedWeight G w X + vertexWeightTo G w X x) := by
    rw [two_mul_inducedWeight_eq, Finset.sum_insert hx, vertexWeightTo_insert_self]
    have hsum : ∑ u ∈ X, vertexWeightTo G w (insert x X) u =
        (∑ u ∈ X, w u x) + ∑ u ∈ X, vertexWeightTo G w X u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ hw.vertexWeightTo_insert hx u
    have hsym : ∑ u ∈ X, w u x = vertexWeightTo G w X x := by
      rw [vertexWeightTo_eq_sum hw]
      exact Finset.sum_congr rfl fun u _ ↦ hw.symm u x
    rw [hsum, hsym, ← two_mul_inducedWeight_eq]
    ring
  linarith

/-- Removing a vertex `x ∈ X` decreases `inducedWeight` by `w_X(x)`. -/
lemma inducedWeight_erase [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {x : V} {X : Finset V} (hx : x ∈ X) :
    inducedWeight G w (X.erase x) = inducedWeight G w X - vertexWeightTo G w X x := by
  have h := inducedWeight_insert hw (Finset.notMem_erase x X)
  rw [Finset.insert_erase hx, vertexWeightTo_erase_self] at h
  linarith

/-- The total weight of edges of `G` with one endpoint in `X` and the other in `Y`. -/
noncomputable def betweenWeight (G : SimpleGraph V) (w : V → V → ℝ) (X Y : Finset V) : ℝ :=
  ∑ u ∈ X, vertexWeightTo G w Y u

lemma betweenWeight_def (G : SimpleGraph V) (w : V → V → ℝ) (X Y : Finset V) :
    betweenWeight G w X Y = ∑ u ∈ X, vertexWeightTo G w Y u := by
  rw [betweenWeight]

lemma betweenWeight_nonneg {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X Y : Finset V) : 0 ≤ betweenWeight G w X Y :=
  Finset.sum_nonneg fun u _ ↦ vertexWeightTo_nonneg hw Y u

/-- Symmetry of `betweenWeight` under swapping vertex sets for symmetric edge weights. -/
lemma betweenWeight_symm {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X Y : Finset V) : betweenWeight G w X Y = betweenWeight G w Y X := by
  simp only [betweenWeight_def, vertexWeightTo_eq_sum hw]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ hw.symm x y

@[simp, grind =]
lemma betweenWeight_empty_left (G : SimpleGraph V) (w : V → V → ℝ) (Y : Finset V) :
    betweenWeight G w ∅ Y = 0 := by rw [betweenWeight_def, Finset.sum_empty]

@[simp, grind =]
lemma betweenWeight_empty_right (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) :
    betweenWeight G w X ∅ = 0 := by simp [betweenWeight_def]

@[simp, grind =]
lemma betweenWeight_singleton_left (G : SimpleGraph V) (w : V → V → ℝ) (x : V) (Y : Finset V) :
    betweenWeight G w {x} Y = vertexWeightTo G w Y x := by
  rw [betweenWeight_def, Finset.sum_singleton]

lemma betweenWeight_singleton_right {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Finset V) (y : V) : betweenWeight G w X {y} = vertexWeightTo G w X y := by
  rw [betweenWeight_symm hw, betweenWeight_singleton_left]

@[simp, grind =]
lemma betweenWeight_disjUnion_left (G : SimpleGraph V) (w : V → V → ℝ) (X₁ X₂ Y : Finset V)
    (h : Disjoint X₁ X₂) :
    betweenWeight G w (X₁.disjUnion X₂ h) Y =
      betweenWeight G w X₁ Y + betweenWeight G w X₂ Y := by
  simp only [betweenWeight_def, Finset.sum_disjUnion]

@[simp, grind =]
lemma betweenWeight_disjUnion_right (G : SimpleGraph V) (w : V → V → ℝ) (X Y₁ Y₂ : Finset V)
    (h : Disjoint Y₁ Y₂) :
    betweenWeight G w X (Y₁.disjUnion Y₂ h) =
      betweenWeight G w X Y₁ + betweenWeight G w X Y₂ := by
  simp only [betweenWeight_def, vertexWeightTo_disjUnion, Finset.sum_add_distrib]

lemma betweenWeight_union_of_disjoint_left [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {X₁ X₂ : Finset V} (h : Disjoint X₁ X₂) (Y : Finset V) :
    betweenWeight G w (X₁ ∪ X₂) Y = betweenWeight G w X₁ Y + betweenWeight G w X₂ Y := by
  simp only [betweenWeight_def, Finset.sum_union h]

lemma betweenWeight_union_of_disjoint_right [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X : Finset V) {Y₁ Y₂ : Finset V} (h : Disjoint Y₁ Y₂) :
    betweenWeight G w X (Y₁ ∪ Y₂) = betweenWeight G w X Y₁ + betweenWeight G w X Y₂ := by
  simp only [betweenWeight_def, vertexWeightTo_union_of_disjoint G w h, Finset.sum_add_distrib]

lemma betweenWeight_union_left [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X₁ X₂ Y : Finset V) :
    betweenWeight G w (X₁ ∪ X₂) Y + betweenWeight G w (X₁ ∩ X₂) Y =
      betweenWeight G w X₁ Y + betweenWeight G w X₂ Y := by
  simp only [betweenWeight_def]
  exact Finset.sum_union_inter

lemma betweenWeight_union_right [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X Y₁ Y₂ : Finset V) :
    betweenWeight G w X (Y₁ ∪ Y₂) + betweenWeight G w X (Y₁ ∩ Y₂) =
      betweenWeight G w X Y₁ + betweenWeight G w X Y₂ := by
  simp only [betweenWeight_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ vertexWeightTo_union G w Y₁ Y₂ u

lemma betweenWeight_sdiff_left [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    {X₁ X₂ : Finset V} (h : X₂ ⊆ X₁) (Y : Finset V) :
    betweenWeight G w (X₁ \ X₂) Y = betweenWeight G w X₁ Y - betweenWeight G w X₂ Y := by
  simp only [betweenWeight_def]
  exact Finset.sum_sdiff_eq_sub h

lemma betweenWeight_sdiff_right [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (X : Finset V) {Y₁ Y₂ : Finset V} (h : Y₂ ⊆ Y₁) :
    betweenWeight G w X (Y₁ \ Y₂) = betweenWeight G w X Y₁ - betweenWeight G w X Y₂ := by
  simp only [betweenWeight_def, vertexWeightTo_sdiff G w h, Finset.sum_sub_distrib]

lemma betweenWeight_mono_left {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {X₁ X₂ : Finset V} (h : X₁ ⊆ X₂) (Y : Finset V) :
    betweenWeight G w X₁ Y ≤ betweenWeight G w X₂ Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun u _ _ ↦ vertexWeightTo_nonneg hw Y u

lemma betweenWeight_mono_right {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Finset V) {Y₁ Y₂ : Finset V} (h : Y₁ ⊆ Y₂) :
    betweenWeight G w X Y₁ ≤ betweenWeight G w X Y₂ :=
  Finset.sum_le_sum fun u _ ↦ vertexWeightTo_mono hw h u

/-- For the `{0, 1}`-weight of `G`, `betweenWeight` counts ordered pairs `(u, v) ∈ X ×ˢ Y` with
`G.Adj u v`. -/
theorem betweenWeight_simpleGraphWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    betweenWeight G (WeightedGraph.simpleGraphWeight G) X Y =
      (((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by
  rw [betweenWeight_def]
  simp only [vertexWeightTo_eq_sum (isEdgeWeight_simpleGraphWeight G)]
  calc ∑ u ∈ X, ∑ v ∈ Y, WeightedGraph.simpleGraphWeight G u v
      = ∑ p ∈ X ×ˢ Y, if G.Adj p.1 p.2 then (1 : ℝ) else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases h : G.Adj u v <;> simp [h]
    _ = (((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by
          rw [Finset.sum_boole]

/-- Induced weight of a disjoint union `X ∪ Y` splits as `w(G[X]) + w(G[Y]) + w(X, Y)`. -/
lemma inducedWeight_union_disjoint [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {X Y : Finset V} (h : Disjoint X Y) :
    inducedWeight G w (X ∪ Y) =
      inducedWeight G w X + inducedWeight G w Y + betweenWeight G w X Y := by
  have h2 : 2 * inducedWeight G w (X ∪ Y) =
      2 * (inducedWeight G w X + inducedWeight G w Y + betweenWeight G w X Y) := by
    rw [two_mul_inducedWeight_eq, Finset.sum_union h]
    simp only [vertexWeightTo_union_of_disjoint G w h, Finset.sum_add_distrib]
    rw [← two_mul_inducedWeight_eq, ← two_mul_inducedWeight_eq, ← betweenWeight_def,
      ← betweenWeight_def, betweenWeight_symm hw Y X]
    ring
  linarith

/-- Monotonicity of `inducedWeight` under subset inclusion for nonnegative edge weights. -/
lemma inducedWeight_mono {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {X Y : Finset V} (h : X ⊆ Y) : inducedWeight G w X ≤ inducedWeight G w Y := by
  classical
  rw [← Finset.union_sdiff_of_subset h, inducedWeight_union_disjoint hw disjoint_sdiff_self_right]
  linarith [inducedWeight_nonneg hw (Y \ X), betweenWeight_nonneg hw X (Y \ X)]

/-- For a subset `X` of `V`, the weighted degrees of vertices in `X` sum to
`w(X, V \ X) + 2 w(G[X])`. -/
theorem sum_weightedDegree_eq_between_add_two_mul_induced [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (X : Finset V) :
    ∑ v ∈ X, weightedDegree G w v =
      betweenWeight G w X (Finset.univ \ X) + 2 * inducedWeight G w X := by
  rw [betweenWeight_def, two_mul_inducedWeight_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [add_comm, vertexWeightTo_add_compl]

/-- The induced weight on `X` equals the induced weight on the corresponding finset in
`G.induce S`. -/
theorem inducedWeight_induce_map (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (T : Finset S) :
    inducedWeight (G.induce S) (fun x y : S ↦ w x y) T =
      inducedWeight G w (T.map (Function.Embedding.subtype _)) := by
  classical
  simp only [inducedWeight_eq_sum_vertexWeightTo, Finset.sum_map, Function.Embedding.coe_subtype]
  refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  simp only [vertexWeightTo_eq_sum_ite, Finset.sum_map, Function.Embedding.coe_subtype, induce_adj]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : G.Adj u.1 v.1 <;> simp [h]

/-- The total weight of `G.induce (S : Set V)` equals `inducedWeight G w S`. -/
theorem totalWeight_induce_eq_inducedWeight (G : SimpleGraph V) (w : V → V → ℝ) (S : Finset V) :
    inducedWeight (G.induce (S : Set V)) (fun x y : (S : Set V) ↦ w x y) Finset.univ =
      inducedWeight G w S := by
  rw [inducedWeight_induce_map]
  have hmap : Finset.univ.map (Function.Embedding.subtype fun x ↦ x ∈ (S : Set V)) = S := by
    ext x; simp
  rw [hmap]

/-- For the `{0, 1}`-weight of `G`, `inducedWeight` counts the edges in `G.induce X`. -/
theorem inducedWeight_simpleGraphWeight (G : SimpleGraph V) (X : Finset V)
    [inst : Fintype (G.induce (X : Set V)).edgeSet] :
    inducedWeight G (WeightedGraph.simpleGraphWeight G) X =
      ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
  classical
  let H := G.induce (X : Set V)
  have hdeg : ∑ v : X, (H.degree v : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    have hnat :
        ∑ v : X, H.degree v = 2 * @Fintype.card H.edgeSet (SimpleGraph.fintypeEdgeSet H) := by
      simpa [SimpleGraph.edgeFinset_card] using H.sum_degrees_eq_twice_card_edges
    have hcard : H.edgeFinset.card = @Fintype.card H.edgeSet inst := SimpleGraph.edgeFinset_card
    have hfin : @Fintype.card H.edgeSet (SimpleGraph.fintypeEdgeSet H) =
        @Fintype.card H.edgeSet inst :=
      @Fintype.card_congr _ _ (SimpleGraph.fintypeEdgeSet H) inst (Equiv.refl _)
    rw [hcard, ← hfin]
    exact_mod_cast hnat
  have hsum : ∑ u ∈ X, vertexWeightTo G (WeightedGraph.simpleGraphWeight G) X u =
      ∑ v : X, (H.degree v : ℝ) := by
    calc ∑ u ∈ X, vertexWeightTo G (WeightedGraph.simpleGraphWeight G) X u
        = ∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [vertexWeightTo_eq_sum (isEdgeWeight_simpleGraphWeight G)]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h : G.Adj u v <;> simp [h]
      _ = ∑ u : X, ∑ v : X, if H.Adj u v then (1 : ℝ) else 0 := by
            rw [← Finset.sum_coe_sort X (fun u ↦ ∑ v ∈ X, if G.Adj u v then (1 : ℝ) else 0)]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_coe_sort X (fun v ↦ if G.Adj u.1 v then (1 : ℝ) else 0)]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h : G.Adj u.1 v.1 <;> simp [H, h]
      _ = ∑ u : X, (H.degree u : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
              ← Finset.sum_filter]
            simp only [Nat.cast_one]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v
            simp
  rw [inducedWeight_eq_sum_vertexWeightTo, hsum, hdeg]
  ring

/-- The total edge weight `w(G)` of `G`. -/
noncomputable def totalWeight (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ :=
  inducedWeight G w Finset.univ

lemma totalWeight_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    totalWeight G w = inducedWeight G w Finset.univ := by
  rw [totalWeight]

lemma totalWeight_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : 0 ≤ totalWeight G w :=
  inducedWeight_nonneg hw Finset.univ

lemma inducedWeight_le_totalWeight [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (X : Finset V) : inducedWeight G w X ≤ totalWeight G w :=
  inducedWeight_mono hw (Finset.subset_univ X)

/-- Twice the total weight `2 w(G)` equals the sum of all weighted degrees `∑ v, w(v)`. -/
theorem two_mul_totalWeight_eq_sum_weightedDegree (G : SimpleGraph V) [Fintype V]
    (w : V → V → ℝ) :
    2 * totalWeight G w = ∑ v : V, weightedDegree G w v :=
  two_mul_inducedWeight_eq G w Finset.univ

/-- Decomposition of `totalWeight` across a subset `X` and its complement `Finset.univ \ X`. -/
theorem totalWeight_eq_induced_add_between [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) (X : Finset V) :
    totalWeight G w =
      inducedWeight G w X + inducedWeight G w (Finset.univ \ X) +
        betweenWeight G w X (Finset.univ \ X) := by
  rw [totalWeight_def, ← Finset.union_sdiff_of_subset (Finset.subset_univ X),
    inducedWeight_union_disjoint hw disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ X)]

/-- For the `{0, 1}`-weight of `G`, `totalWeight` equals the number of edges `G.edgeFinset.card`.
-/
theorem totalWeight_simpleGraphWeight (G : SimpleGraph V) [Fintype V] [inst : Fintype G.edgeSet] :
    totalWeight G (WeightedGraph.simpleGraphWeight G) = (G.edgeFinset.card : ℝ) := by
  classical
  have h1 : totalWeight G (WeightedGraph.simpleGraphWeight G) =
      ((G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card : ℝ) :=
    inducedWeight_simpleGraphWeight G (Finset.univ : Finset V)
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := (·.1)
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hcard :
      (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr (Iso.mapEdgeSet e)
  rw [h1, hcard]

/-- The maximum weighted degree `Δ_w(G)`, returning `0` on an empty vertex type. -/
noncomputable def maxWeightedDegree (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.sup' h (weightedDegree G w) else 0

lemma maxWeightedDegree_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    maxWeightedDegree G w =
      if h : (Finset.univ : Finset V).Nonempty then
        Finset.univ.sup' h (weightedDegree G w)
      else 0 := by
  rw [maxWeightedDegree]

@[simp, grind =]
lemma maxWeightedDegree_of_isEmpty (G : SimpleGraph V) [Fintype V] [IsEmpty V] (w : V → V → ℝ) :
    maxWeightedDegree G w = 0 := by
  rw [maxWeightedDegree_def]
  simp

lemma weightedDegree_le_maxWeightedDegree (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (v : V) : weightedDegree G w v ≤ maxWeightedDegree G w := by
  rw [maxWeightedDegree_def]
  split_ifs with h
  · exact Finset.le_sup' (weightedDegree G w) (Finset.mem_univ v)
  · exact absurd ⟨v, Finset.mem_univ v⟩ h

lemma exists_weightedDegree_eq_maxWeightedDegree (G : SimpleGraph V) [Fintype V] [Nonempty V]
    (w : V → V → ℝ) : ∃ v : V, weightedDegree G w v = maxWeightedDegree G w := by
  rw [maxWeightedDegree_def]
  split_ifs with h
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' h (weightedDegree G w)
    exact ⟨v, hv.symm⟩
  · exact absurd Finset.univ_nonempty h

lemma maxWeightedDegree_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : 0 ≤ maxWeightedDegree G w := by
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact (weightedDegree_nonneg hw v).trans (weightedDegree_le_maxWeightedDegree G w v)

lemma maxWeightedDegree_le_of_forall {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    [Nonempty V] {c : ℝ} (h : ∀ v : V, weightedDegree G w v ≤ c) :
    maxWeightedDegree G w ≤ c := by
  obtain ⟨v, hv⟩ := exists_weightedDegree_eq_maxWeightedDegree G w
  exact hv ▸ h v

lemma maxWeightedDegree_le_iff {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    [Nonempty V] {c : ℝ} :
    maxWeightedDegree G w ≤ c ↔ ∀ v : V, weightedDegree G w v ≤ c :=
  ⟨fun h v ↦ (weightedDegree_le_maxWeightedDegree G w v).trans h, maxWeightedDegree_le_of_forall⟩

lemma sum_weightedDegree_le_card_mul_maxWeightedDegree (G : SimpleGraph V) [Fintype V]
    (w : V → V → ℝ) (S : Finset V) :
    ∑ v ∈ S, weightedDegree G w v ≤ (S.card : ℝ) * maxWeightedDegree G w :=
  calc ∑ v ∈ S, weightedDegree G w v
      ≤ ∑ _v ∈ S, maxWeightedDegree G w :=
          Finset.sum_le_sum fun v _ ↦ weightedDegree_le_maxWeightedDegree G w v
    _ = (S.card : ℝ) * maxWeightedDegree G w := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- The maximum weighted degree of `G.induce S` is at most `maxWeightedDegree G w`. -/
theorem maxWeightedDegree_induce_le {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (S : Set V) [Fintype S] :
    maxWeightedDegree (G.induce S) (fun x y : S ↦ w x y) ≤ maxWeightedDegree G w := by
  cases isEmpty_or_nonempty S
  · rw [maxWeightedDegree_of_isEmpty]
    exact maxWeightedDegree_nonneg hw
  · refine maxWeightedDegree_le_of_forall fun v ↦ ?_
    exact (weightedDegree_induce_le hw S v).trans (weightedDegree_le_maxWeightedDegree G w v)

/-- For the `{0, 1}`-weight of `G`, `maxWeightedDegree` equals `G.maxDegree`. -/
theorem maxWeightedDegree_simpleGraphWeight (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    maxWeightedDegree G (WeightedGraph.simpleGraphWeight G) = (G.maxDegree : ℝ) := by
  cases isEmpty_or_nonempty V
  · simp
  · refine le_antisymm ?_ ?_
    · refine maxWeightedDegree_le_of_forall fun v ↦ ?_
      rw [weightedDegree_simpleGraphWeight]
      exact_mod_cast G.degree_le_maxDegree v
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, ← weightedDegree_simpleGraphWeight G v]
      exact weightedDegree_le_maxWeightedDegree G _ v

/-- The average weighted degree `d_w(G) = 2 w(G) / |V(G)|`. -/
noncomputable def avgWeightedDegree (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ :=
  2 * totalWeight G w / (Fintype.card V : ℝ)

lemma avgWeightedDegree_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    avgWeightedDegree G w = 2 * totalWeight G w / (Fintype.card V : ℝ) := by
  rw [avgWeightedDegree]

lemma avgWeightedDegree_eq_sum_div (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    avgWeightedDegree G w = (∑ v : V, weightedDegree G w v) / (Fintype.card V : ℝ) := by
  rw [avgWeightedDegree_def, two_mul_totalWeight_eq_sum_weightedDegree]

lemma avgWeightedDegree_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : 0 ≤ avgWeightedDegree G w := by
  rw [avgWeightedDegree_def]
  exact div_nonneg (mul_nonneg (by positivity) (totalWeight_nonneg hw)) (Nat.cast_nonneg _)

/-- The average weighted degree never exceeds the maximum weighted degree: `d_w(G) ≤ Δ_w(G)`. -/
theorem avgWeightedDegree_le_maxWeightedDegree (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    avgWeightedDegree G w ≤ maxWeightedDegree G w := by
  cases isEmpty_or_nonempty V
  · simp [avgWeightedDegree_def]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [avgWeightedDegree_eq_sum_div, div_le_iff₀ hpos, mul_comm]
    simpa using sum_weightedDegree_le_card_mul_maxWeightedDegree G w Finset.univ

/-- For the `{0, 1}`-weight of `G`, `avgWeightedDegree` equals `2 * G.edgeFinset.card / |V|`. -/
theorem avgWeightedDegree_simpleGraphWeight (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    avgWeightedDegree G (WeightedGraph.simpleGraphWeight G) =
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [avgWeightedDegree_def, totalWeight_simpleGraphWeight]

end GraphWeights

end Papers.arxiv_2507_05827
