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

public import Papers.arxiv_2507_05827.WeightedGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Analytical Comparisons for Unweighted Graphs

This module formalizes the analytical comparisons for unweighted graphs between the edge-weighted
judicious $k$-partition and bipartition bounds and the classical Bollobás–Scott bounds.

## Main declarations

- `kPartition_unweighted_le_bollobasScott_iff`: characterization of when the general $k$-partition
  induced-weight upper bound is at most the Bollobás–Scott bound (`Δ(G)^2 + Δ(G) ≤ 2 * e(G)`).
- `kPartition_unweighted_le_bollobasScott_of_regular`: verification that the $k$-partition bound
  never exceeds the Bollobás–Scott bound on nonempty regular graphs.
- `bipartition_cut_le_oddMaxDegree`, `bipartition_cut_lt_oddMaxDegree`: comparisons of the
  bipartition cut lower bound `e(G)/2 + d(G)/4` with the odd-maximum-degree Bollobás–Scott cut
  bound.
- `bipartition_cut_le_evenMaxDegree_plus_one`, `bipartition_cut_lt_evenMaxDegree_plus_one_iff`:
  comparisons of `e(G)/2 + d(G)/4` with the Bollobás–Scott cut bound evaluated at `Δ(G) + 1`.
- `bipartition_induced_le_oddMaxDegree_iff`, `bipartition_induced_le_evenMaxDegree_plus_one_iff`:
  comparisons of the bipartition induced-weight upper bound `e(G)/4 + Δ(G)/8` with the
  Bollobás–Scott induced-weight bounds.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 1.1,
analytical comparisons with the Bollobás–Scott bounds).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### Section 1.1 Analytical Comparisons for Unweighted Graphs -/

section UnweightedComparisons

/-- For any finite unweighted graph `G` and `k ≥ 2`, the `judicious_kPartition` induced-weight
upper bound is at most the Bollobás–Scott bound
`e(G) / k^2 + (k - 1) / (2 * k^2) * (sqrt (2 * e(G) + 1 / 4) - 1 / 2)`
if and only if `Δ(G)^2 + Δ(G) ≤ 2 * e(G)`. -/
theorem kPartition_unweighted_le_bollobasScott_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w ≤
      totalWeight G w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) *
          (Real.sqrt (2 * totalWeight G w + 1 / 4) - 1 / 2) ↔
      G.maxDegree ^ 2 + G.maxDegree ≤ 2 * G.edgeFinset.card := by
  classical
  have hcoef : (0 : ℝ) < ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have he : totalWeight G (WeightedGraph.simpleGraphWeight G) = (G.edgeFinset.card : ℝ) := by
    convert totalWeight_simpleGraphWeight G
  have hΔ : maxWeightedDegree G (WeightedGraph.simpleGraphWeight G) = (G.maxDegree : ℝ) :=
    maxWeightedDegree_simpleGraphWeight G
  dsimp only
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hcoef, he, hΔ, le_sub_iff_add_le]
  constructor
  · intro h
    have hsq : ((G.maxDegree : ℝ) + 1 / 2) ^ 2 ≤
        (Real.sqrt (2 * (G.edgeFinset.card : ℝ) + 1 / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hr : ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ)) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro h
    have hr : ((G.maxDegree : ℝ) ^ 2 + (G.maxDegree : ℝ)) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast h
    exact Real.le_sqrt_of_sq_le (by linarith)

/-- For every nonempty `r`-regular finite graph `G` and `k ≥ 2`, the `judicious_kPartition`
induced-weight bound is at most the Bollobás–Scott bound. -/
theorem kPartition_unweighted_le_bollobasScott_of_regular {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ} (hreg : G.IsRegularOfDegree r)
    (hk : 2 ≤ k) :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w ≤
      totalWeight G w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) *
          (Real.sqrt (2 * totalWeight G w + 1 / 4) - 1 / 2) := by
  classical
  refine (kPartition_unweighted_le_bollobasScott_iff G hk).mpr ?_
  have v₀ : V := Classical.arbitrary V
  have hr_lt : r + 1 ≤ Fintype.card V := by
    rw [← hreg v₀]
    exact G.degree_lt_card_verts v₀
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum_r : ∑ v : V, G.degree v = r * Fintype.card V := by
    calc ∑ v : V, G.degree v = ∑ _v : V, r := Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = Fintype.card V * r := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = r * Fintype.card V := mul_comm _ _
  have hΔ : G.maxDegree = r := hreg.maxDegree_eq
  calc G.maxDegree ^ 2 + G.maxDegree = r * (r + 1) := by rw [hΔ]; ring
    _ ≤ r * Fintype.card V := Nat.mul_le_mul_left r hr_lt
    _ = 2 * G.edgeFinset.card := by rw [← hsum_r, hsum]

private lemma card_pos_and_maxDegree_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    0 < Fintype.card V ∧ G.maxDegree < Fintype.card V := by
  have hne : Nonempty V := by
    by_contra! hempty
    have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨Fintype.card_pos, hv ▸ G.degree_lt_card_verts v⟩

private lemma bipartition_cut_diff_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hn_pos : 0 < Fintype.card V) {d : ℝ} (hd : 0 < d) :
    let w := WeightedGraph.simpleGraphWeight G
    (d + 1) / (2 * d) * totalWeight G w - (totalWeight G w / 2 + avgWeightedDegree G w / 4) =
      (((Fintype.card V : ℝ) - d) * (G.edgeFinset.card : ℝ)) /
        (2 * d * (Fintype.card V : ℝ)) := by
  dsimp only
  rw [totalWeight_simpleGraphWeight G, avgWeightedDegree_simpleGraphWeight G]
  have hn_posr : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
  field_simp
  ring

/-- For any finite unweighted graph `G` with `1 ≤ Δ(G)`, the `judicious_bipartition` cut lower
bound `e(G)/2 + d(G)/4` never exceeds the Bollobás–Scott odd-maximum-degree cut bound
`(Δ(G) + 1) / (2 * Δ(G)) * e(G)`. -/
theorem bipartition_cut_le_oddMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / 2 + avgWeightedDegree G w / 4 ≤
      ((G.maxDegree : ℝ) + 1) / (2 * (G.maxDegree : ℝ)) * totalWeight G w := by
  classical
  obtain ⟨hn_pos, hlt⟩ := card_pos_and_maxDegree_lt_card G hΔ
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hΔ_le : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hlt.le
  have he_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  rw [← sub_nonneg, bipartition_cut_diff_eq G hn_pos hΔ_pos]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hΔ_le) he_nn) (by positivity)

/-- When `1 ≤ Δ(G)` and `G` has at least one edge, the Bollobás–Scott odd-maximum-degree cut
bound `(Δ(G) + 1) / (2 * Δ(G)) * e(G)` is strictly larger than `e(G)/2 + d(G)/4`. -/
theorem bipartition_cut_lt_oddMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) (he_pos : 0 < G.edgeFinset.card) :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / 2 + avgWeightedDegree G w / 4 <
      ((G.maxDegree : ℝ) + 1) / (2 * (G.maxDegree : ℝ)) * totalWeight G w := by
  classical
  obtain ⟨hn_pos, hlt⟩ := card_pos_and_maxDegree_lt_card G hΔ
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hΔ_lt : (G.maxDegree : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hlt
  have he_posr : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast he_pos
  rw [← sub_pos, bipartition_cut_diff_eq G hn_pos hΔ_pos]
  exact div_pos (mul_pos (sub_pos.mpr hΔ_lt) he_posr) (by positivity)

/-- For any finite unweighted graph `G` of order `n ≥ 2`, comparing `e(G)/2 + d(G)/4` with the
Bollobás–Scott bound evaluated at `Δ(G) + 1`:
`e(G)/2 + d(G)/4 ≤ ((Δ(G) + 1) + 1) / (2 * (Δ(G) + 1)) * e(G)`. -/
theorem bipartition_cut_le_evenMaxDegree_plus_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / 2 + avgWeightedDegree G w / 4 ≤
      (((G.maxDegree : ℝ) + 1) + 1) / (2 * ((G.maxDegree : ℝ) + 1)) * totalWeight G w := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hΔ_le : G.maxDegree + 1 ≤ Fintype.card V := hv ▸ G.degree_lt_card_verts v
  have hΔ1_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hle_r : (G.maxDegree : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hΔ_le
  have he_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  rw [← sub_nonneg, bipartition_cut_diff_eq G (by omega) hΔ1_pos]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle_r) he_nn) (by positivity)

/-- For any finite unweighted graph `G` of order `n ≥ 2`, the Bollobás–Scott bound evaluated at
`Δ(G) + 1` is strictly stronger than `e(G)/2 + d(G)/4` if and only if `0 < e(G)` and
`Δ(G) < n - 1` (so equality holds when `Δ(G) = n - 1`). -/
theorem bipartition_cut_lt_evenMaxDegree_plus_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    let w := WeightedGraph.simpleGraphWeight G
    (totalWeight G w / 2 + avgWeightedDegree G w / 4 <
      (((G.maxDegree : ℝ) + 1) + 1) / (2 * ((G.maxDegree : ℝ) + 1)) * totalWeight G w) ↔
      0 < G.edgeFinset.card ∧ G.maxDegree < Fintype.card V - 1 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hΔ_le : G.maxDegree + 1 ≤ Fintype.card V := hv ▸ G.degree_lt_card_verts v
  have hΔ1_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hn_posr : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  dsimp only
  rw [← sub_pos (b := totalWeight G (WeightedGraph.simpleGraphWeight G) / 2 +
      avgWeightedDegree G (WeightedGraph.simpleGraphWeight G) / 4),
    bipartition_cut_diff_eq G (by omega) hΔ1_pos, div_pos_iff_of_pos_right (by positivity)]
  have h1 : 0 ≤ (Fintype.card V : ℝ) - ((G.maxDegree : ℝ) + 1) := by
    have hle : (G.maxDegree : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hΔ_le
    linarith
  have h2 : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  constructor
  · intro hmul
    refine ⟨?_, ?_⟩
    · exact_mod_cast show (0 : ℝ) < (G.edgeFinset.card : ℝ) by nlinarith
    · have hsub_pos : 0 < (Fintype.card V : ℝ) - ((G.maxDegree : ℝ) + 1) := by nlinarith
      have hlt_r : (G.maxDegree : ℝ) + 1 < (Fintype.card V : ℝ) := by linarith
      have : G.maxDegree + 1 < Fintype.card V := by exact_mod_cast hlt_r
      omega
  · rintro ⟨he_pos, hlt⟩
    have he_posr : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast he_pos
    have hlt_r : (G.maxDegree : ℝ) + 1 < (Fintype.card V : ℝ) :=
      by exact_mod_cast (by omega : G.maxDegree + 1 < Fintype.card V)
    exact mul_pos (sub_pos.mpr hlt_r) he_posr

/-- For any finite unweighted graph `G` with `1 ≤ Δ(G)`, the `judicious_bipartition` induced-weight
upper bound `e(G)/4 + Δ(G)/8` is at most the Bollobás–Scott odd-maximum-degree bound
`(Δ(G) - 1) / (4 * Δ(G)) * e(G) + (Δ(G) - 1) / 4` if and only if
`2 * e(G) ≤ Δ(G) * (Δ(G) - 2)` (cast to `ℝ`). -/
theorem bipartition_induced_le_oddMaxDegree_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / 4 + maxWeightedDegree G w / 8 ≤
      ((G.maxDegree : ℝ) - 1) / (4 * (G.maxDegree : ℝ)) * totalWeight G w +
        ((G.maxDegree : ℝ) - 1) / 4 ↔
      2 * (G.edgeFinset.card : ℝ) ≤ (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 2) := by
  classical
  have he : totalWeight G (WeightedGraph.simpleGraphWeight G) = (G.edgeFinset.card : ℝ) := by
    convert totalWeight_simpleGraphWeight G
  have hΔw : maxWeightedDegree G (WeightedGraph.simpleGraphWeight G) = (G.maxDegree : ℝ) :=
    maxWeightedDegree_simpleGraphWeight G
  dsimp only
  rw [he, hΔw]
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  rw [← sub_nonneg, show ((G.maxDegree : ℝ) - 1) / (4 * (G.maxDegree : ℝ)) *
      (G.edgeFinset.card : ℝ) + ((G.maxDegree : ℝ) - 1) / 4 -
      ((G.edgeFinset.card : ℝ) / 4 + (G.maxDegree : ℝ) / 8) =
      ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 2) - 2 * (G.edgeFinset.card : ℝ)) /
        (8 * (G.maxDegree : ℝ)) by field_simp; ring]
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden⟩) <;> linarith
  · intro h
    exact Or.inl ⟨by linarith, by positivity⟩

/-- For any finite unweighted graph `G`, the `judicious_bipartition` induced-weight upper bound
`e(G)/4 + Δ(G)/8` is at most the Bollobás–Scott induced-weight bound evaluated at `Δ(G) + 1`,
namely `((Δ(G) + 1) - 1) / (4 * (Δ(G) + 1)) * e(G) + ((Δ(G) + 1) - 1) / 4`, if and only if
`2 * e(G) ≤ Δ(G) * (Δ(G) + 1)`. -/
theorem bipartition_induced_le_evenMaxDegree_plus_one_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let w := WeightedGraph.simpleGraphWeight G
    totalWeight G w / 4 + maxWeightedDegree G w / 8 ≤
      (((G.maxDegree : ℝ) + 1) - 1) / (4 * ((G.maxDegree : ℝ) + 1)) * totalWeight G w +
        (((G.maxDegree : ℝ) + 1) - 1) / 4 ↔
      2 * G.edgeFinset.card ≤ G.maxDegree * (G.maxDegree + 1) := by
  classical
  have he : totalWeight G (WeightedGraph.simpleGraphWeight G) = (G.edgeFinset.card : ℝ) := by
    convert totalWeight_simpleGraphWeight G
  have hΔw : maxWeightedDegree G (WeightedGraph.simpleGraphWeight G) = (G.maxDegree : ℝ) :=
    maxWeightedDegree_simpleGraphWeight G
  dsimp only
  rw [he, hΔw]
  have hΔ1_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  rw [← sub_nonneg, show (((G.maxDegree : ℝ) + 1) - 1) / (4 * ((G.maxDegree : ℝ) + 1)) *
      (G.edgeFinset.card : ℝ) + (((G.maxDegree : ℝ) + 1) - 1) / 4 -
      ((G.edgeFinset.card : ℝ) / 4 + (G.maxDegree : ℝ) / 8) =
      ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) - 2 * (G.edgeFinset.card : ℝ)) /
        (8 * ((G.maxDegree : ℝ) + 1)) by field_simp; ring]
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden⟩)
    · have hle : 2 * (G.edgeFinset.card : ℝ) ≤ (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) := by
        linarith
      exact_mod_cast hle
    · linarith
  · intro h
    have hle : 2 * (G.edgeFinset.card : ℝ) ≤ (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + 1) := by
      exact_mod_cast h
    exact Or.inl ⟨by linarith, by positivity⟩

end UnweightedComparisons

end Papers.arxiv_2507_05827
