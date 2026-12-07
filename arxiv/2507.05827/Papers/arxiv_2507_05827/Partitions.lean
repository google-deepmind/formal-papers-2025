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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# $k$-Partitions, Maximum $k$-Cuts, Minimal Induced Subgraphs, and Witnesses

This module develops the $k$-partition and maximum $k$-cut API, minimal-induced-subgraph utilities,
and concrete finite edge-weighted benchmark witnesses on top of
`Papers.arxiv_2507_05827.WeightedGraph`.

## Main declarations

- **Weighted graph utilities**: `weightedDegree_le_totalWeight`,
  `maxWeightedDegree_le_totalWeight`, `inducedWeight_eq_zero_of_card_le_one`,
  `exists_minimal_inducedWeight_gt`, `exists_minimal_inducedWeight_gt_of_nonneg`.
- **$k$-partitions and maximum $k$-cuts**: `IsKPartition`, `kCutWeight`, `IsMaxKCut`,
  `IsKPartition.move_vertex`, `exists_isKPartition_of_le`, `IsKPartition.induce_compl`,
  `kCutWeight_add_sum_inducedWeight`, `kCutWeight_move_vertex`, `kCutWeight_induce_split`,
  `exists_isMaxKCut`, `IsMaxKCut.vertexWeightTo_le`,
  `IsMaxKCut.k_mul_vertexWeightTo_le_weightedDegree`.
- **Benchmark witnesses**: `completeGraph_fin3_simpleGraphWeight_witness`,
  `nonuniform_weighted_fin3_witness`, `exists_not_isEdgeWeight_fin2`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 1
`\subsection{Our contribution}`: definitions of $k$-partitions, $w(X_1, \dots, X_k)$, and maximum
$k$-cuts, together with minimal-induced-subgraph extraction utilities used in Sections 2–4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### General Utilities Extending `WeightedGraph` -/

section WeightedGraphUtilities

variable {V : Type*}

/-- Every vertex weighted degree is at most the total edge weight of the graph. -/
theorem weightedDegree_le_totalWeight [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (v : V) : weightedDegree G w v ≤ totalWeight G w := by
  classical
  have h := totalWeight_eq_induced_add_between hw {v}
  rw [inducedWeight_singleton, zero_add, betweenWeight_singleton_left, ← Finset.erase_eq,
    vertexWeightTo_erase_self, ← weightedDegree_def] at h
  linarith [inducedWeight_nonneg hw (Finset.univ.erase v)]

/-- The maximum weighted degree never exceeds the total edge weight of the graph. -/
theorem maxWeightedDegree_le_totalWeight [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : maxWeightedDegree G w ≤ totalWeight G w := by
  cases isEmpty_or_nonempty V
  · rw [maxWeightedDegree_of_isEmpty]; exact totalWeight_nonneg hw
  · exact maxWeightedDegree_le_of_forall fun v ↦ weightedDegree_le_totalWeight hw v

lemma inducedWeight_eq_zero_of_card_le_one {G : SimpleGraph V} (w : V → V → ℝ)
    {X : Finset V} (hX : X.card ≤ 1) : inducedWeight G w X = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, inducedWeight_empty]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; exact inducedWeight_singleton G w x

/-- Whenever `B < inducedWeight G w X`, `X` contains a minimal subset `S` whose induced weight
still exceeds `B`, i.e., `B < inducedWeight G w S` and erasing any single vertex from `S` drops
the induced weight to at most `B`. -/
theorem exists_minimal_inducedWeight_gt [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    {X : Finset V} {B : ℝ} (hB : B < inducedWeight G w X) :
    ∃ S ⊆ X, B < inducedWeight G w S ∧ ∀ y ∈ S, inducedWeight G w (S.erase y) ≤ B := by
  suffices h : ∀ n : ℕ, ∀ Y : Finset V, Y.card = n → B < inducedWeight G w Y →
      ∃ S ⊆ Y, B < inducedWeight G w S ∧ ∀ y ∈ S, inducedWeight G w (S.erase y) ≤ B from
    h X.card X rfl hB
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hcard hYB
    by_cases hmin : ∀ y ∈ Y, inducedWeight G w (Y.erase y) ≤ B
    · exact ⟨Y, Subset.rfl, hYB, hmin⟩
    · push Not at hmin; obtain ⟨y, hy, hyB⟩ := hmin
      have hlt : (Y.erase y).card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hy
      obtain ⟨S, hSY, hSB, hSmin⟩ := ih (Y.erase y).card hlt (Y.erase y) rfl hyB
      exact ⟨S, hSY.trans (Finset.erase_subset y Y), hSB, hSmin⟩

/-- If `0 ≤ B` and `B < inducedWeight G w X`, then a minimal subset `S ⊆ X` with induced weight
exceeding `B` automatically satisfies `2 ≤ S.card` and admits a vertex `x ∈ S` maximizing
`vertexWeightTo G w S` over `S`. -/
theorem exists_minimal_inducedWeight_gt_of_nonneg [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} {X : Finset V} {B : ℝ} (hB0 : 0 ≤ B) (hB : B < inducedWeight G w X) :
    ∃ S ⊆ X, 2 ≤ S.card ∧ B < inducedWeight G w S ∧
      (∀ y ∈ S, inducedWeight G w (S.erase y) ≤ B) ∧
      ∃ x ∈ S, ∀ y ∈ S, vertexWeightTo G w S y ≤ vertexWeightTo G w S x := by
  obtain ⟨S, hSX, hSB, hSmin⟩ := exists_minimal_inducedWeight_gt hB
  have hcard : 2 ≤ S.card := by
    by_contra! hlt
    rw [inducedWeight_eq_zero_of_card_le_one w (by omega : S.card ≤ 1)] at hSB; linarith
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image S (vertexWeightTo G w S)
    (Finset.card_pos.mp (by omega))
  exact ⟨S, hSX, hcard, hSB, hSmin, x, hx, hxmax⟩

end WeightedGraphUtilities

/-! ### $k$-Partitions, $k$-Cut Weights, and Maximum $k$-Cuts -/

section PartitionsAndCuts

variable {V : Type*}

/-- A $k$-partition of a finite vertex type `V` is a family `X : Fin k → Finset V` of `k`
nonempty, pairwise disjoint subsets covering `V`. -/
def IsKPartition [Fintype V] (k : ℕ) (X : Fin k → Finset V) : Prop := by
  classical
  exact (∀ i, (X i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = Finset.univ

lemma isKPartition_def [Fintype V] (k : ℕ) (X : Fin k → Finset V) :
    IsKPartition k X = by
      classical
      exact (∀ i, (X i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = Finset.univ := by
  rw [IsKPartition]

@[simp, grind =]
lemma isKPartition_iff [Fintype V] (k : ℕ) (X : Fin k → Finset V) :
    IsKPartition k X ↔
      (∀ i, (X i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧ ∀ v : V, ∃ i, v ∈ X i := by
  classical
  rw [isKPartition_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.ext_iff]
  simp

lemma isKPartition_iff_biUnion [Fintype V] [DecidableEq V] (k : ℕ) (X : Fin k → Finset V) :
    IsKPartition k X ↔
      (∀ i, (X i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = Finset.univ := by
  rw [isKPartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.ext_iff]
  simp

lemma IsKPartition.nonempty [Fintype V] {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X)
    (i : Fin k) : (X i).Nonempty := ((isKPartition_iff k X).mp hX).1 i

lemma IsKPartition.disjoint [Fintype V] {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (X i) (X j) := ((isKPartition_iff k X).mp hX).2.1 hij

lemma IsKPartition.mem_exists [Fintype V] {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X)
    (v : V) : ∃ i, v ∈ X i := ((isKPartition_iff k X).mp hX).2.2 v

lemma IsKPartition.biUnion [Fintype V] [DecidableEq V] {k : ℕ} {X : Fin k → Finset V}
    (hX : IsKPartition k X) : Finset.univ.biUnion X = Finset.univ :=
  (isKPartition_iff_biUnion k X).mp hX |>.2.2

lemma IsKPartition.exists_unique_mem [Fintype V] {k : ℕ} {X : Fin k → Finset V}
    (hX : IsKPartition k X) (v : V) : ∃! i, v ∈ X i := by
  obtain ⟨i, hi⟩ := hX.mem_exists v
  refine ⟨i, hi, fun j hj ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (hX.disjoint (Ne.symm hne)) hi hj⟩

lemma IsKPartition.sum_card [Fintype V] {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X) :
    ∑ i : Fin k, (X i).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hX.disjoint hij), hX.biUnion, Finset.card_univ]

lemma IsKPartition.card_ge [Fintype V] {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X) :
    k ≤ Fintype.card V := by
  have h1 : ∀ i : Fin k, 1 ≤ (X i).card := fun i ↦ Finset.card_pos.mpr (hX.nonempty i)
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (X i).card := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = Fintype.card V := hX.sum_card

lemma IsKPartition.comp_equiv [Fintype V] {k : ℕ} {X : Fin k → Finset V}
    (hX : IsKPartition k X) (e : Fin k ≃ Fin k) : IsKPartition k (X ∘ e) := by
  rw [isKPartition_iff]
  refine ⟨fun i ↦ hX.nonempty (e i), fun i j hij ↦ hX.disjoint (e.injective.ne hij), fun v ↦ ?_⟩
  obtain ⟨i, hi⟩ := hX.mem_exists v
  exact ⟨e.symm i, by simp [hi]⟩

private lemma sum_weightedDegree_of_cover [Fintype V] {k : ℕ} {X : Fin k → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j))) (hcov : ∀ v : V, ∃ i, v ∈ X i)
    (G : SimpleGraph V) (w : V → V → ℝ) :
    ∑ i : Fin k, ∑ v ∈ X i, weightedDegree G w v = 2 * totalWeight G w := by
  classical
  have hbi : Finset.univ.biUnion X = Finset.univ := by ext v; simp [hcov v]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij), hbi,
    two_mul_totalWeight_eq_sum_weightedDegree]

private lemma sum_vertexWeightTo_of_cover [Fintype V] {k : ℕ} {X : Fin k → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j))) (hcov : ∀ v : V, ∃ i, v ∈ X i)
    (G : SimpleGraph V) (w : V → V → ℝ) (v : V) :
    ∑ i : Fin k, vertexWeightTo G w (X i) v = weightedDegree G w v := by
  classical
  have hbi : Finset.univ.biUnion X = Finset.univ := by ext u; simp [hcov u]
  simp only [vertexWeightTo_eq_sum_ite]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij), hbi, weightedDegree_def,
    vertexWeightTo_eq_sum_ite]

lemma IsKPartition.sum_weightedDegree_eq [Fintype V] {k : ℕ} {X : Fin k → Finset V}
    (hX : IsKPartition k X) (G : SimpleGraph V) (w : V → V → ℝ) :
    ∑ i : Fin k, ∑ v ∈ X i, weightedDegree G w v = 2 * totalWeight G w :=
  sum_weightedDegree_of_cover ((isKPartition_iff k X).mp hX).2.1 hX.mem_exists G w

lemma IsKPartition.sum_vertexWeightTo_eq [Fintype V] {k : ℕ} {X : Fin k → Finset V}
    (hX : IsKPartition k X) (G : SimpleGraph V) (w : V → V → ℝ) (v : V) :
    ∑ i : Fin k, vertexWeightTo G w (X i) v = weightedDegree G w v :=
  sum_vertexWeightTo_of_cover ((isKPartition_iff k X).mp hX).2.1 hX.mem_exists G w v

private lemma move_vertex_disjoint [DecidableEq V] {k : ℕ} {X : Fin k → Finset V}
    (hdisj : Pairwise (fun a b ↦ Disjoint (X a) (X b))) {i j : Fin k} (hij : i ≠ j) {u : V}
    (hu : u ∈ X i) :
    Pairwise fun a b ↦ Disjoint
      (Function.update (Function.update X i ((X i).erase u)) j (insert u (X j)) a)
      (Function.update (Function.update X i ((X i).erase u)) j (insert u (X j)) b) := by
  intro a b hab
  let X' := Function.update (Function.update X i ((X i).erase u)) j (insert u (X j))
  change Disjoint (X' a) (X' b)
  have hsub : ∀ m, m ≠ j → X' m ⊆ X m := fun m hm ↦ by
    by_cases hmi : m = i
    · subst hmi; simp [X', hm, Finset.erase_subset]
    · simp [X', hm, hmi]
  rw [Finset.disjoint_left]
  intro x hxa hxb
  by_cases hxu : x = u
  · subst hxu
    have hmem_j : ∀ m, x ∈ X' m → m = j := fun m hxm ↦ by_contra fun hne ↦ by
      have hmi : m =
        i := by_contra fun hmi ↦ Finset.disjoint_left.mp (hdisj hmi) (hsub m hne hxm) hu
      subst hmi; simp [X', hne] at hxm
    exact hab ((hmem_j a hxa).trans (hmem_j b hxb).symm)
  · have hsub' : ∀ m, X' m ⊆ insert u (X m) := fun m ↦ by
      by_cases hmj : m = j
      · subst hmj; simp [X']
      · exact (hsub m hmj).trans (Finset.subset_insert _ _)
    have hmem : ∀ m, x ∈ X' m → x ∈ X m := fun m hxm ↦
      (Finset.mem_insert.mp (hsub' m hxm)).resolve_left hxu
    exact Finset.disjoint_left.mp (hdisj hab) (hmem a hxa) (hmem b hxb)

private lemma move_vertex_cover [DecidableEq V] {k : ℕ} {X : Fin k → Finset V}
    (hcov : ∀ v : V, ∃ m, v ∈ X m) {i j : Fin k} (hij : i ≠ j) (u : V) :
    ∀ v : V, ∃ m,
      v ∈ Function.update (Function.update X i ((X i).erase u)) j (insert u (X j)) m := by
  intro v
  by_cases hvu : v = u
  · exact ⟨j, by simp [hvu]⟩
  · obtain ⟨m, hm⟩ := hcov v
    by_cases hmj : m = j
    · subst hmj; exact ⟨m, by simp [hm]⟩
    · by_cases hmi : m = i
      · subst hmi; exact ⟨m, by simp [hij, hvu, hm]⟩
      · exact ⟨m, by simp [hmj, hmi, hm]⟩

/-- Moving a vertex `u ∈ X i` from a part with at least `2` elements to another part `X j`
(`j ≠ i`) preserves `IsKPartition`. -/
theorem IsKPartition.move_vertex [Fintype V] [DecidableEq V] {k : ℕ} {X : Fin k → Finset V}
    (hX : IsKPartition k X) {i j : Fin k} (hij : i ≠ j) {u : V} (hu : u ∈ X i)
    (hcard : 2 ≤ (X i).card) :
    IsKPartition k (Function.update (Function.update X i ((X i).erase u)) j (insert u (X j))) := by
  rw [isKPartition_iff]
  refine ⟨fun m ↦ ?_, move_vertex_disjoint ((isKPartition_iff k X).mp hX).2.1 hij hu,
    move_vertex_cover hX.mem_exists hij u⟩
  by_cases hmj : m = j
  · subst hmj; simp
  · by_cases hmi : m = i
    · subst hmi
      simp only [Function.update_of_ne hmj, Function.update_self]
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
      omega
    · simp only [Function.update_of_ne hmj, Function.update_of_ne hmi]
      exact hX.nonempty m

/-- Whenever `1 ≤ k ≤ Fintype.card V`, there exists a $k$-partition of `V`. -/
theorem exists_isKPartition_of_le [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ X : Fin k → Finset V, IsKPartition k X := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Fin k := fun v ↦ ⟨min (e v).val (k - 1), by omega⟩
  let X : Fin k → Finset V := fun i ↦ Finset.univ.filter fun v ↦ f v = i
  refine ⟨X, (isKPartition_iff k X).mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_⟩⟩
  · refine ⟨e.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_⟩
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    ext
    simp [f, min_eq_left (by omega : i.val ≤ k - 1)]
  · dsimp only
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  · exact ⟨f v, by simp [X]⟩

/-- Extending a $k$-partition `Y` of `V \ S` by a nonempty set `S` produces a `(k + 1)`-partition
of `V`. -/
theorem IsKPartition.induce_compl [Fintype V] {S : Finset V} (hS : S.Nonempty)
    {k : ℕ} [Fintype ↥(S : Set V)ᶜ] {Y : Fin k → Finset ↥(S : Set V)ᶜ}
    (hY : IsKPartition k Y) :
    IsKPartition (k + 1) (Fin.cases S (fun i ↦ (Y i).map (Function.Embedding.subtype _))) := by
  let X : Fin (k + 1) → Finset V :=
    Fin.cases S (fun i ↦ (Y i).map (Function.Embedding.subtype _))
  change IsKPartition (k + 1) X
  rw [isKPartition_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [X] using hS
    · simpa [X] using hY.nonempty j
  · dsimp only
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
    · exact hij rfl
    · simp only [X, Fin.cases_zero, Fin.cases_succ, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists] at hvi hvj
      obtain ⟨y, hy, _, rfl⟩ := hvj
      exact hy hvi
    · simp only [X, Fin.cases_zero, Fin.cases_succ, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.exists] at hvi hvj
      obtain ⟨y, hy, _, rfl⟩ := hvi
      exact hy hvj
    · have hab' : a ≠ b := fun h ↦ hij (congrArg Fin.succ h)
      simp only [X, Fin.cases_succ, Finset.mem_map, Function.Embedding.coe_subtype,
        Subtype.exists] at hvi hvj
      obtain ⟨y₁, hy₁, h1, rfl⟩ := hvi
      obtain ⟨y₂, hy₂, h2, heq⟩ := hvj
      have hsub : (⟨y₁, hy₁⟩ : ↥(S : Set V)ᶜ) = ⟨y₂, hy₂⟩ := Subtype.ext heq.symm
      exact Finset.disjoint_left.mp (hY.disjoint hab') h1 (hsub ▸ h2)
  · by_cases hv : v ∈ S
    · exact ⟨0, by simp [X, hv]⟩
    · have hv' : v ∈ (S : Set V)ᶜ := hv
      obtain ⟨i, hi⟩ := hY.mem_exists ⟨v, hv'⟩
      refine ⟨i.succ, ?_⟩
      simp only [X, Fin.cases_succ, Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨⟨v, hv'⟩, hi, rfl⟩

/-- The $k$-cut weight `w(X_0, ..., X_{k-1})` of a family `X : Fin k → Finset V`. -/
noncomputable def kCutWeight (G : SimpleGraph V) (w : V → V → ℝ) {k : ℕ}
    (X : Fin k → Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, betweenWeight G w (X i) (X j)

lemma kCutWeight_def (G : SimpleGraph V) (w : V → V → ℝ) {k : ℕ} (X : Fin k → Finset V) :
    kCutWeight G w X =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, betweenWeight G w (X i) (X j) := by
  rw [kCutWeight]

/-- Nonnegativity of `kCutWeight` for nonnegative edge weights. -/
lemma kCutWeight_nonneg {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {k : ℕ} (X : Fin k → Finset V) : 0 ≤ kCutWeight G w X := by
  rw [kCutWeight_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ betweenWeight_nonneg hw (X i) (X j))

/-- Permuting the parts of a $k$-family preserves `kCutWeight`. -/
lemma kCutWeight_comp_equiv (G : SimpleGraph V) (w : V → V → ℝ) {k : ℕ}
    (X : Fin k → Finset V) (e : Fin k ≃ Fin k) :
    kCutWeight G w (X ∘ e) = kCutWeight G w X := by
  rw [kCutWeight_def, kCutWeight_def]
  congr 1
  refine Finset.sum_equiv e (by simp) fun i _ ↦ ?_
  refine Finset.sum_equiv e (fun j ↦ ?_) (fun j _ ↦ rfl)
  simp [e.apply_eq_iff_eq]

/-- For a $2$-family `X`, `kCutWeight G w X` equals `betweenWeight G w (X 0) (X 1)`. -/
lemma kCutWeight_two_eq {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Fin 2 → Finset V) : kCutWeight G w X = betweenWeight G w (X 0) (X 1) := by
  rw [kCutWeight_def, Fin.sum_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton, betweenWeight_symm hw (X 1) (X 0)]
  ring

/-- For a $3$-family `X`, `kCutWeight G w X` equals the sum of the three pairwise
`betweenWeight`s. -/
lemma kCutWeight_three_eq {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X : Fin 3 → Finset V) :
    kCutWeight G w X =
      betweenWeight G w (X 0) (X 1) + betweenWeight G w (X 0) (X 2) +
        betweenWeight G w (X 1) (X 2) := by
  rw [kCutWeight_def, Fin.sum_univ_three]
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [he0, he1, he2]
  simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [betweenWeight_symm hw (X 1) (X 0), betweenWeight_symm hw (X 2) (X 0),
    betweenWeight_symm hw (X 2) (X 1)]
  ring

private lemma kCutWeight_add_sum_inducedWeight_of_cover [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) {k : ℕ} {X : Fin k → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (X i) (X j))) (hcov : ∀ v : V, ∃ i, v ∈ X i) :
    kCutWeight G w X + ∑ i : Fin k, inducedWeight G w (X i) = totalWeight G w := by
  have h2 : 2 * (kCutWeight G w X + ∑ i : Fin k, inducedWeight G w (X i)) =
      2 * totalWeight G w := by
    rw [mul_add, kCutWeight_def]
    have hA : 2 * ((1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        betweenWeight G w (X i) (X j)) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, betweenWeight G w (X i) (X j) := by ring
    rw [hA, Finset.mul_sum]
    have hB : ∑ i : Fin k, 2 * inducedWeight G w (X i) =
        ∑ i : Fin k, betweenWeight G w (X i) (X i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [two_mul_inducedWeight_eq, betweenWeight_def]
    rw [hB, ← Finset.sum_add_distrib]
    have hC : ∑ i : Fin k, ((∑ j ∈ Finset.univ.erase i, betweenWeight G w (X i) (X j)) +
        betweenWeight G w (X i) (X i)) =
        ∑ i : Fin k, ∑ j : Fin k, betweenWeight G w (X i) (X j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)
    rw [hC]
    calc ∑ i : Fin k, ∑ j : Fin k, betweenWeight G w (X i) (X j)
        = ∑ i : Fin k, ∑ u ∈ X i, ∑ j : Fin k, vertexWeightTo G w (X j) u := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [betweenWeight_def]
            exact Finset.sum_comm
      _ = ∑ i : Fin k, ∑ u ∈ X i, weightedDegree G w u := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            exact sum_vertexWeightTo_of_cover hdisj hcov G w u
      _ = 2 * totalWeight G w := sum_weightedDegree_of_cover hdisj hcov G w
  linarith

/-- For any $k$-partition `X`, cut weight plus induced subgraph weights equals `totalWeight`. -/
theorem kCutWeight_add_sum_inducedWeight [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X) :
    kCutWeight G w X + ∑ i : Fin k, inducedWeight G w (X i) = totalWeight G w :=
  kCutWeight_add_sum_inducedWeight_of_cover G w ((isKPartition_iff k X).mp hX).2.1 hX.mem_exists

/-- For any $k$-partition `X`, `kCutWeight` equals `totalWeight` minus the sum of part induced
weights. -/
theorem kCutWeight_eq_totalWeight_sub_sum_inducedWeight [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X) :
    kCutWeight G w X = totalWeight G w - ∑ i : Fin k, inducedWeight G w (X i) :=
  eq_sub_of_add_eq (kCutWeight_add_sum_inducedWeight G w hX)

/-- Moving a vertex `u ∈ X i` to `X j` (`i ≠ j`) changes `kCutWeight` by
`w_{X_i}(u) - w_{X_j}(u)`. -/
theorem kCutWeight_move_vertex [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X)
    {i j : Fin k} (hij : i ≠ j) {u : V} (hu : u ∈ X i) :
    kCutWeight G w (Function.update (Function.update X i ((X i).erase u)) j (insert u (X j))) =
      kCutWeight G w X + vertexWeightTo G w (X i) u - vertexWeightTo G w (X j) u := by
  let X' := Function.update (Function.update X i ((X i).erase u)) j (insert u (X j))
  have h1 := kCutWeight_add_sum_inducedWeight G w hX
  have h2 := kCutWeight_add_sum_inducedWeight_of_cover G w
    (move_vertex_disjoint ((isKPartition_iff k X).mp hX).2.1 hij hu)
    (move_vertex_cover hX.mem_exists hij u)
  have hu_not_j : u ∉ X j := Finset.disjoint_left.mp (hX.disjoint hij) hu
  have hind : ∑ m : Fin k, inducedWeight G w (X' m) =
      (∑ m : Fin k, inducedWeight G w (X m)) -
        vertexWeightTo G w (X i) u + vertexWeightTo G w (X j) u := by
    have hsplit : ∀ f : Fin k → ℝ,
        ∑ m : Fin k, f m = f i + f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m := by
      intro f
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
      ring
    rw [hsplit (fun m ↦ inducedWeight G w (X' m)), hsplit (fun m ↦ inducedWeight G w (X m))]
    have hXi : inducedWeight G w (X' i) = inducedWeight G w (X i) - vertexWeightTo G w (X i) u := by
      simp only [X', Function.update_of_ne hij]
      rw [Function.update_self]
      exact inducedWeight_erase hw hu
    have hXj : inducedWeight G w (X' j) = inducedWeight G w (X j) + vertexWeightTo G w (X j) u := by
      simp only [X', Function.update_self]
      exact inducedWeight_insert hw hu_not_j
    have hother : ∑ m ∈ (Finset.univ.erase i).erase j, inducedWeight G w (X' m) =
        ∑ m ∈ (Finset.univ.erase i).erase j, inducedWeight G w (X m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      simp only [X', Function.update_of_ne hm.1, Function.update_of_ne hm.2.1]
    rw [hXi, hXj, hother]
    ring
  linarith

/-- Splitting a `(k + 1)`-cut weight at its `0`-th part `S` into `betweenWeight S (univ \ S)` and
the `k`-cut weight on the induced subgraph `G.induce (S : Set V)ᶜ`. -/
theorem kCutWeight_induce_split [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (S : Finset V) {k : ℕ} {Y : Fin k → Finset ↥(S : Set V)ᶜ}
    (hY : IsKPartition k Y) :
    kCutWeight G w (Fin.cases S (fun i ↦ (Y i).map (Function.Embedding.subtype _))) =
      betweenWeight G w S (Finset.univ \ S) +
        kCutWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y) Y := by
  let X : Fin (k + 1) → Finset V :=
    Fin.cases S (fun i ↦ (Y i).map (Function.Embedding.subtype _))
  have hYbi : Finset.univ.biUnion (fun i : Fin k ↦ (Y i).map (Function.Embedding.subtype _)) =
      Finset.univ \ S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, y, hy, _, rfl⟩; exact hy
    · intro hv
      obtain ⟨i, hi⟩ := hY.mem_exists ⟨v, hv⟩
      exact ⟨i, v, hv, hi, rfl⟩
  have hYdisj : Pairwise fun i j : Fin k ↦
      Disjoint ((Y i).map (Function.Embedding.subtype _))
        ((Y j).map (Function.Embedding.subtype _)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hvi hvj
    obtain ⟨x₁, hx₁, h1, rfl⟩ := hvi
    obtain ⟨x₂, hx₂, h2, heq⟩ := hvj
    have hsub : (⟨x₁, hx₁⟩ : ↥(S : Set V)ᶜ) = ⟨x₂, hx₂⟩ := Subtype.ext heq.symm
    exact Finset.disjoint_left.mp (hY.disjoint hij) h1 (hsub ▸ h2)
  have hcross : ∑ i : Fin k, betweenWeight G w S ((Y i).map (Function.Embedding.subtype _)) =
      betweenWeight G w S (Finset.univ \ S) := by
    simp only [betweenWeight_def, vertexWeightTo_eq_sum hw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hYdisj hij), hYbi]
  have hind_btw : ∀ i j : Fin k,
      betweenWeight G w ((Y i).map (Function.Embedding.subtype _))
        ((Y j).map (Function.Embedding.subtype _)) =
      betweenWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y) (Y i) (Y j) := by
    intro i j
    simp only [betweenWeight_def, vertexWeightTo_eq_sum hw,
      vertexWeightTo_eq_sum (hw.induce (S : Set V)ᶜ), Finset.sum_map,
      Function.Embedding.coe_subtype]
  change kCutWeight G w X = _
  rw [kCutWeight_def, kCutWeight_def, Fin.sum_univ_succ]
  have h0_erase : (Finset.univ : Finset (Fin (k + 1))).erase 0 =
      Finset.univ.map (Fin.succEmb k) := by
    ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨a, rfl⟩ <;> simp
  have hsuc_erase : ∀ a : Fin k, (Finset.univ : Finset (Fin (k + 1))).erase a.succ =
      insert 0 ((Finset.univ.erase a).map (Fin.succEmb k)) := by
    intro a; ext x
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨b, rfl⟩
    · simp [(Fin.succ_ne_zero a).symm]
    · simp [Fin.succ_inj]
  have h0_sum : ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, betweenWeight G w (X 0) (X j) =
      betweenWeight G w S (Finset.univ \ S) := by
    rw [h0_erase, Finset.sum_map]; exact hcross
  have hsuc_sum : ∑ i : Fin k, ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ,
      betweenWeight G w (X i.succ) (X j) =
      betweenWeight G w S (Finset.univ \ S) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          betweenWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y) (Y i) (Y j) := by
    calc ∑ i : Fin k, ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ,
          betweenWeight G w (X i.succ) (X j)
        = ∑ i : Fin k, (betweenWeight G w (X i.succ) (X 0) +
            ∑ j ∈ Finset.univ.erase i, betweenWeight G w (X i.succ) (X j.succ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hsuc_erase, Finset.sum_insert (by simp), Finset.sum_map]; rfl
      _ = (∑ i : Fin k, betweenWeight G w (X 0) (X i.succ)) +
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              betweenWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y)
                (Y i) (Y j) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ betweenWeight_symm hw (X i.succ) (X 0)
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hind_btw i j
      _ = betweenWeight G w S (Finset.univ \ S) +
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              betweenWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y)
                (Y i) (Y j) :=
            congrArg (· + _) hcross
  change (1 / 2 : ℝ) * (∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0,
      betweenWeight G w (X 0) (X j) +
      ∑ i : Fin k, ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))).erase i.succ,
        betweenWeight G w (X i.succ) (X j)) = _
  rw [h0_sum, hsuc_sum]
  ring

/-- A $k$-partition `X` is a maximum $k$-cut of `(G, w)` if it maximizes `kCutWeight G w` among
all $k$-partitions of `V`. -/
def IsMaxKCut (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (k : ℕ)
    (X : Fin k → Finset V) : Prop :=
  IsKPartition k X ∧ ∀ Y : Fin k → Finset V, IsKPartition k Y → kCutWeight G w Y ≤ kCutWeight G w X

lemma isMaxKCut_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (k : ℕ)
    (X : Fin k → Finset V) :
    IsMaxKCut G w k X =
      (IsKPartition k X ∧
        ∀ Y : Fin k → Finset V, IsKPartition k Y → kCutWeight G w Y ≤ kCutWeight G w X) := by
  rw [IsMaxKCut]

@[simp, grind =]
lemma isMaxKCut_iff (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (k : ℕ)
    (X : Fin k → Finset V) :
    IsMaxKCut G w k X ↔
      IsKPartition k X ∧
        ∀ Y : Fin k → Finset V, IsKPartition k Y → kCutWeight G w Y ≤ kCutWeight G w X :=
  Iff.rfl

lemma IsMaxKCut.isKPartition {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ} {k : ℕ}
    {X : Fin k → Finset V} (h : IsMaxKCut G w k X) : IsKPartition k X := h.1

lemma IsMaxKCut.le {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ} {k : ℕ}
    {X : Fin k → Finset V} (h : IsMaxKCut G w k X) {Y : Fin k → Finset V}
    (hY : IsKPartition k Y) : kCutWeight G w Y ≤ kCutWeight G w X := h.2 Y hY

/-- Whenever `1 ≤ k ≤ Fintype.card V`, `(G, w)` admits a maximum $k$-cut. -/
theorem exists_isMaxKCut (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ X : Fin k → Finset V, IsMaxKCut G w k X := by
  classical
  obtain ⟨X₀, hX₀⟩ := exists_isKPartition_of_le (V := V) hk1 hk
  let s : Finset (Fin k → Finset V) := Finset.univ.filter (IsKPartition k)
  have hs : s.Nonempty := ⟨X₀, Finset.mem_filter.mpr ⟨Finset.mem_univ X₀, hX₀⟩⟩
  obtain ⟨X, hXs, hmax⟩ := s.exists_max_image (kCutWeight G w) hs
  rw [Finset.mem_filter] at hXs
  exact ⟨X, hXs.2, fun Y hY ↦ hmax Y (Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩)⟩

/-- Local optimality of a maximum $k$-cut: for every `u ∈ X i` and every part `j`,
`w_{X_i}(u) ≤ w_{X_j}(u)`. -/
theorem IsMaxKCut.vertexWeightTo_le {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} {X : Fin k → Finset V} (hmax : IsMaxKCut G w k X)
    {i : Fin k} {u : V} (hu : u ∈ X i) (j : Fin k) :
    vertexWeightTo G w (X i) u ≤ vertexWeightTo G w (X j) u := by
  classical
  rcases Nat.lt_or_ge (X i).card 2 with hlt | hge
  · have hpos : 0 < (X i).card := Finset.card_pos.mpr ⟨u, hu⟩
    have hcard1 : (X i).card = 1 := by omega
    have hsingle : X i = {u} := Finset.card_eq_one.mp hcard1 |> fun ⟨a, ha⟩ ↦ by
      rw [ha] at hu
      rw [(Finset.mem_singleton.mp hu).symm] at ha
      exact ha
    rw [hsingle, vertexWeightTo_singleton_of_not_adj w G.irrefl]
    exact vertexWeightTo_nonneg hw (X j) u
  · by_cases hij : i = j
    · subst hij; exact le_rfl
    · have hpart := hmax.isKPartition.move_vertex hij hu hge
      have hle := hmax.le hpart
      rw [kCutWeight_move_vertex hw hmax.isKPartition hij hu] at hle
      linarith

/-- Averaging local optimality over all `k` parts: for every `u ∈ X i`,
`k * w_{X_i}(u) ≤ w(u)`. -/
theorem IsMaxKCut.k_mul_vertexWeightTo_le_weightedDegree {G : SimpleGraph V} [Fintype V]
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) {k : ℕ} {X : Fin k → Finset V}
    (hmax : IsMaxKCut G w k X) {i : Fin k} {u : V} (hu : u ∈ X i) :
    (k : ℝ) * vertexWeightTo G w (X i) u ≤ weightedDegree G w u := by
  calc (k : ℝ) * vertexWeightTo G w (X i) u
      = ∑ _j : Fin k, vertexWeightTo G w (X i) u := by simp
    _ ≤ ∑ j : Fin k, vertexWeightTo G w (X j) u :=
        Finset.sum_le_sum fun j _ ↦ hmax.vertexWeightTo_le hw hu j
    _ = weightedDegree G w u := hmax.isKPartition.sum_vertexWeightTo_eq G w u

end PartitionsAndCuts

/-! ### Benchmark Witnesses and Non-Vacuity -/

section Witnesses

/-- Concrete non-degenerate benchmark witness on the complete graph $K_3$ with unit edge weights:
verifies `IsEdgeWeight`, `totalWeight = 3`, `maxWeightedDegree = 2`, `avgWeightedDegree = 2`,
and an explicit $2$-partition `({0, 1}, {2})` with `kCutWeight = 2`. -/
theorem completeGraph_fin3_simpleGraphWeight_witness :
    let G := completeGraph (Fin 3)
    let w := WeightedGraph.simpleGraphWeight G
    let X : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
    IsEdgeWeight G w ∧
      totalWeight G w = 3 ∧
      maxWeightedDegree G w = 2 ∧
      avgWeightedDegree G w = 2 ∧
      IsKPartition 2 X ∧
      kCutWeight G w X = 2 := by
  intro G w X
  refine ⟨isEdgeWeight_simpleGraphWeight G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [totalWeight_simpleGraphWeight, card_edgeFinset_top_eq_card_choose_two]
    norm_num
  · have h := maxWeightedDegree_simpleGraphWeight G
    simpa [G] using h
  · rw [avgWeightedDegree_simpleGraphWeight, card_edgeFinset_top_eq_card_choose_two]
    norm_num
  · rw [isKPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [X]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [X]
    · intro v; fin_cases v <;> [exact ⟨0, by simp [X]⟩; exact ⟨0, by simp [X]⟩;
        exact ⟨1, by simp [X]⟩]
  · rw [kCutWeight_two_eq (isEdgeWeight_simpleGraphWeight G)]
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, betweenWeight_def,
      vertexWeightTo_eq_sum (isEdgeWeight_simpleGraphWeight G), Finset.sum_singleton]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : G.Adj 0 2 := by decide
    have h12 : G.Adj 1 2 := by decide
    rw [Finset.sum_pair h01]
    simp only [WeightedGraph.simpleGraphWeight_of_adj h02,
      WeightedGraph.simpleGraphWeight_of_adj h12]
    norm_num

/-- Concrete non-uniform positive edge-weighted witness on `completeGraph (Fin 3)` with weights
`w 0 1 = 1`, `w 0 2 = 2`, `w 1 2 = 3`: verifies `IsEdgeWeight`, `totalWeight = 6`,
`maxWeightedDegree = 5`, `avgWeightedDegree = 4`, and that `![{0, 1}, {2}]` is a maximum $2$-cut
of weight `5`. -/
theorem nonuniform_weighted_fin3_witness :
    let G := completeGraph (Fin 3)
    let w : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else ((u : ℕ) + (v : ℕ) : ℝ)
    let X : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
    IsEdgeWeight G w ∧
      totalWeight G w = 6 ∧
      maxWeightedDegree G w = 5 ∧
      avgWeightedDegree G w = 4 ∧
      IsMaxKCut G w 2 X ∧
      kCutWeight G w X = 5 := by
  intro G w X
  have hw : IsEdgeWeight G w := by
    rw [isEdgeWeight_iff]
    refine ⟨fun u v ↦ by dsimp only [w]; split_ifs <;> positivity, fun u v ↦ ?_,
      fun u v h ↦ by simp [w, show u = v by simpa [G] using h]⟩
    by_cases huv : u = v
    · subst huv; simp [w]
    · simp [w, huv, Ne.symm huv, add_comm]
  have hdeg : ∀ v : Fin 3, weightedDegree G w v = match v with | 0 => 3 | 1 => 4 | 2 => 5 := by
    intro v
    rw [weightedDegree_def, vertexWeightTo_eq_sum hw, Fin.sum_univ_three]
    fin_cases v <;> simp [w] <;> norm_num
  have htw : totalWeight G w = 6 := by
    have h2 := two_mul_totalWeight_eq_sum_weightedDegree G w
    rw [Fin.sum_univ_three, hdeg 0, hdeg 1, hdeg 2] at h2; linarith
  have hmaxd : maxWeightedDegree G w = 5 := by
    refine le_antisymm (maxWeightedDegree_le_of_forall fun v ↦ by fin_cases v <;> rw [hdeg] <;>
      norm_num) (by have h2 := weightedDegree_le_maxWeightedDegree G w 2; rwa [hdeg 2] at h2)
  have havg : avgWeightedDegree G w = 4 := by rw [avgWeightedDegree_def, htw]; norm_num
  have hXpart : IsKPartition 2 X := by
    rw [isKPartition_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [X],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [X],
      fun v ↦ by fin_cases v <;> [exact ⟨0, by simp [X]⟩; exact ⟨0, by simp [X]⟩;
        exact ⟨1, by simp [X]⟩]⟩
  have hXcut : kCutWeight G w X = 5 := by
    rw [kCutWeight_two_eq hw]
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, betweenWeight_def,
      vertexWeightTo_eq_sum hw, Finset.sum_singleton]
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp [w]; norm_num
  have hXmax : IsMaxKCut G w 2 X := by
    refine (isMaxKCut_iff G w 2 X).mpr ⟨hXpart, fun Y hY ↦ ?_⟩
    have hsum := kCutWeight_add_sum_inducedWeight G w hY
    rw [Fin.sum_univ_two, htw] at hsum
    have hcard := hY.sum_card
    rw [Fin.sum_univ_two] at hcard
    have hge1 : ∀ S : Finset (Fin 3), 2 ≤ S.card → 1 ≤ inducedWeight G w S := fun S hS ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hsub : ({a, b} : Finset (Fin 3)) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      have hpair : inducedWeight G w ({a, b} : Finset (Fin 3)) = w a b := by
        rw [inducedWeight_insert hw (by simpa using hab), inducedWeight_singleton, zero_add,
          vertexWeightTo_singleton hw]
      have hwab : 1 ≤ w a b := by
        simp only [w, ite_eq_right hab]
        have : 1 ≤ (a : ℕ) + (b : ℕ) := by
          have : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
          omega
        exact_mod_cast this
      exact hwab.trans (hpair.symm.trans_le (inducedWeight_mono hw hsub))
    have h0nonneg := inducedWeight_nonneg hw (Y 0)
    have h1nonneg := inducedWeight_nonneg hw (Y 1)
    rcases le_or_gt 2 (Y 0).card with h0 | h0
    · linarith [hge1 (Y 0) h0]
    · have h1 : 2 ≤ (Y 1).card := by simp only [Fintype.card_fin] at hcard; omega
      linarith [hge1 (Y 1) h1]
  exact ⟨hw, htw, hmaxd, havg, hXmax, hXcut⟩

/-- Negative witness for `IsEdgeWeight`: a symmetric nonnegative function that is nonzero on a
non-edge of the empty graph on `Fin 2`. -/
theorem exists_not_isEdgeWeight_fin2 :
    ∃ (G : SimpleGraph (Fin 2)) (w : Fin 2 → Fin 2 → ℝ), ¬ IsEdgeWeight G w := by
  refine ⟨⊥, fun u v ↦ if u = v then 0 else 1, fun hw ↦ ?_⟩
  have h := hw.eq_zero_of_not_adj (u := 0) (v := 1) (by simp)
  norm_num at h

end Witnesses

end Papers.arxiv_2507_05827
