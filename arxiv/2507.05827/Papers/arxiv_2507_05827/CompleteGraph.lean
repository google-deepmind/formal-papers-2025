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

/-!
# Uniform Complete-Graph Edge-Weight API

This module provides the uniform edge-weight API `constCompleteWeight` on the complete graph
`(⊤ : SimpleGraph V)`, evaluating vertex-to-set weights, induced weights, cut weights, total
weights, and weighted degrees for constant off-diagonal weights and canonical `{0, 1}` complete
graphs.

## Main declarations

- **Uniform weight**: `constCompleteWeight`, `constCompleteWeight_def`,
  `constCompleteWeight_eq_ite`, `constCompleteWeight_self`, `constCompleteWeight_of_ne`,
  `simpleGraphWeight_top_eq_constCompleteWeight`, `isEdgeWeight_top_constCompleteWeight`.
- **Constant off-diagonal evaluations**: `vertexWeightTo_eq_top_const`,
  `inducedWeight_eq_top_const`, `betweenWeight_eq_top_const`, `totalWeight_eq_top_const`,
  `weightedDegree_eq_top_const`, `maxWeightedDegree_eq_top_const`,
  `avgWeightedDegree_eq_top_const`.
- **Specializations to `constCompleteWeight` and `simpleGraphWeight`**:
  `vertexWeightTo_top_constCompleteWeight`, `inducedWeight_top_constCompleteWeight`,
  `betweenWeight_top_constCompleteWeight`, `totalWeight_top_constCompleteWeight`,
  `weightedDegree_top_constCompleteWeight`, `maxWeightedDegree_top_constCompleteWeight`,
  `avgWeightedDegree_top_constCompleteWeight`, `inducedWeight_top_simpleGraphWeight`,
  `betweenWeight_top_simpleGraphWeight`, `totalWeight_top_simpleGraphWeight`,
  `weightedDegree_top_simpleGraphWeight`, `maxWeightedDegree_top_simpleGraphWeight`,
  `avgWeightedDegree_top_simpleGraphWeight`.

## Source correspondence

Corresponds to the complete-graph calculations on $K_n$ with uniform edge weights in
`wjud_v10.tex` (`arXiv:2507.05827v1`, Sections 1 and 5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### Uniform Complete-Graph Weight (`K_n`) API -/

section CompleteGraphWeights

variable {V : Type*}

/-- Uniform edge weight on the complete graph: `0` on the diagonal and `c` on distinct vertices. -/
noncomputable def constCompleteWeight (c : ℝ) (u v : V) : ℝ := by
  classical exact if u = v then 0 else c

lemma constCompleteWeight_def (c : ℝ) (u v : V) :
    constCompleteWeight c u v = by classical exact if u = v then 0 else c := by
  rw [constCompleteWeight]

lemma constCompleteWeight_eq_ite [DecidableEq V] (c : ℝ) (u v : V) :
    constCompleteWeight c u v = if u = v then 0 else c := by
  classical rw [constCompleteWeight_def]; split_ifs <;> rfl

@[simp, grind =]
lemma constCompleteWeight_self (c : ℝ) (v : V) : constCompleteWeight c v v = 0 := by
  classical simp [constCompleteWeight_eq_ite]

@[simp, grind =]
lemma constCompleteWeight_of_ne (c : ℝ) {u v : V} (h : u ≠ v) :
    constCompleteWeight c u v = c := by
  classical simp [constCompleteWeight_eq_ite, h]

/-- The unweighted `{0, 1}`-weight of the complete graph `⊤` equals `constCompleteWeight 1`. -/
theorem simpleGraphWeight_top_eq_constCompleteWeight {V : Type*} :
    WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V) = constCompleteWeight (V := V) 1 := by
  funext u v
  by_cases huv : u = v
  · subst huv
    rw [WeightedGraph.simpleGraphWeight_of_not_adj (⊤ : SimpleGraph V).irrefl,
      constCompleteWeight_self]
  · have hadj : (⊤ : SimpleGraph V).Adj u v := by simpa using huv
    rw [WeightedGraph.simpleGraphWeight_of_adj hadj, constCompleteWeight_of_ne 1 huv]

/-- For `0 ≤ c`, `constCompleteWeight c` is an edge weight on the complete graph `⊤`. -/
theorem isEdgeWeight_top_constCompleteWeight {V : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsEdgeWeight (⊤ : SimpleGraph V) (constCompleteWeight c) := by
  rw [isEdgeWeight_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v h ↦ ?_⟩
  · by_cases huv : u = v <;> simp [huv, hc]
  · by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  · rw [top_adj, not_not] at h; subst h; simp

section TopConst

variable {w : V → V → ℝ} {c : ℝ}

/-- On `(⊤ : SimpleGraph V)`, if `w` is an edge weight taking constant value `c` on distinct
vertices, then `vertexWeightTo (⊤ : SimpleGraph V) w S v = c * (S.erase v).card`. -/
theorem vertexWeightTo_eq_top_const [DecidableEq V] (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) (S : Finset V) (v : V) :
    vertexWeightTo (⊤ : SimpleGraph V) w S v = c * ((S.erase v).card : ℝ) := by
  rw [← vertexWeightTo_erase_self (⊤ : SimpleGraph V) w S v, vertexWeightTo_eq_sum hw,
    Finset.sum_congr rfl fun x hx ↦ hc (Finset.ne_of_mem_erase hx).symm,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma vertexWeightTo_eq_top_const_of_notMem (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) {S : Finset V} {v : V} (hv : v ∉ S) :
    vertexWeightTo (⊤ : SimpleGraph V) w S v = c * (S.card : ℝ) := by
  classical rw [vertexWeightTo_eq_top_const hw hc S v, Finset.erase_eq_of_notMem hv]

lemma vertexWeightTo_eq_top_const_of_mem (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) {S : Finset V} {v : V} (hv : v ∈ S) :
    vertexWeightTo (⊤ : SimpleGraph V) w S v = c * ((S.card : ℝ) - 1) := by
  classical
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
  rw [vertexWeightTo_eq_top_const hw hc S v, Finset.card_erase_of_mem hv,
    Nat.cast_sub hpos, Nat.cast_one]

/-- Induced weight on `S` in `(⊤ : SimpleGraph V)` with off-diagonal constant weight `c`. -/
theorem inducedWeight_eq_top_const (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) (S : Finset V) :
    inducedWeight (⊤ : SimpleGraph V) w S = c * ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) := by
  have h2 := two_mul_inducedWeight_eq (⊤ : SimpleGraph V) w S
  have hsum : ∑ u ∈ S, vertexWeightTo (⊤ : SimpleGraph V) w S u =
      (S.card : ℝ) * (c * ((S.card : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl fun u hu ↦ vertexWeightTo_eq_top_const_of_mem hw hc hu,
      Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Cut weight between disjoint `A` and `B` in `(⊤ : SimpleGraph V)` with off-diagonal constant
weight `c`. -/
theorem betweenWeight_eq_top_const (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) {A B : Finset V} (hAB : Disjoint A B) :
    betweenWeight (⊤ : SimpleGraph V) w A B = c * (A.card : ℝ) * (B.card : ℝ) := by
  rw [betweenWeight_def, Finset.sum_congr rfl fun _ hu ↦
    vertexWeightTo_eq_top_const_of_notMem hw hc (Finset.disjoint_left.mp hAB hu),
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Total weight of `(⊤ : SimpleGraph V)` with off-diagonal constant weight `c`. -/
theorem totalWeight_eq_top_const [Fintype V] (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) :
    totalWeight (⊤ : SimpleGraph V) w =
      c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) := by
  rw [totalWeight_def, inducedWeight_eq_top_const hw hc, Finset.card_univ]

/-- Weighted degree of `v` in `(⊤ : SimpleGraph V)` with off-diagonal constant weight `c`. -/
theorem weightedDegree_eq_top_const [Fintype V] (hw : IsEdgeWeight (⊤ : SimpleGraph V) w)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) (v : V) :
    weightedDegree (⊤ : SimpleGraph V) w v = c * ((Fintype.card V : ℝ) - 1) := by
  rw [weightedDegree_def, vertexWeightTo_eq_top_const_of_mem hw hc (Finset.mem_univ v),
    Finset.card_univ]

/-- Maximum weighted degree of nonempty `(⊤ : SimpleGraph V)` with off-diagonal constant `c`. -/
theorem maxWeightedDegree_eq_top_const [Fintype V] [Nonempty V]
    (hw : IsEdgeWeight (⊤ : SimpleGraph V) w) (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) :
    maxWeightedDegree (⊤ : SimpleGraph V) w = c * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_antisymm
    (maxWeightedDegree_le_of_forall fun u ↦ (weightedDegree_eq_top_const hw hc u).le) ?_
  rw [← weightedDegree_eq_top_const hw hc v]
  exact weightedDegree_le_maxWeightedDegree (⊤ : SimpleGraph V) w v

/-- Average weighted degree of nonempty `(⊤ : SimpleGraph V)` with off-diagonal constant `c`. -/
theorem avgWeightedDegree_eq_top_const [Fintype V] [Nonempty V]
    (hw : IsEdgeWeight (⊤ : SimpleGraph V) w) (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) :
    avgWeightedDegree (⊤ : SimpleGraph V) w = c * ((Fintype.card V : ℝ) - 1) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgWeightedDegree_def, totalWeight_eq_top_const hw hc]; field_simp

end TopConst

section TopSpecializations

/-- `vertexWeightTo` on `(⊤ : SimpleGraph V)` with uniform edge weight
`constCompleteWeight c`. -/
theorem vertexWeightTo_top_constCompleteWeight [DecidableEq V] {c : ℝ} (hc : 0 ≤ c)
    (S : Finset V) (v : V) :
    vertexWeightTo (⊤ : SimpleGraph V) (constCompleteWeight c) S v =
      c * ((S.erase v).card : ℝ) :=
  vertexWeightTo_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h) S v

/-- `inducedWeight` on `(⊤ : SimpleGraph V)` with uniform edge weight
`constCompleteWeight c`. -/
theorem inducedWeight_top_constCompleteWeight {c : ℝ} (hc : 0 ≤ c) (S : Finset V) :
    inducedWeight (⊤ : SimpleGraph V) (constCompleteWeight c) S =
      c * ((S.card : ℝ) * ((S.card : ℝ) - 1) / 2) :=
  inducedWeight_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h) S

/-- `betweenWeight` on `(⊤ : SimpleGraph V)` with uniform edge weight
`constCompleteWeight c`. -/
theorem betweenWeight_top_constCompleteWeight {c : ℝ} (hc : 0 ≤ c) {A B : Finset V}
    (hAB : Disjoint A B) :
    betweenWeight (⊤ : SimpleGraph V) (constCompleteWeight c) A B =
      c * (A.card : ℝ) * (B.card : ℝ) :=
  betweenWeight_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h) hAB

/-- `totalWeight` on `(⊤ : SimpleGraph V)` with uniform edge weight `constCompleteWeight c`. -/
theorem totalWeight_top_constCompleteWeight [Fintype V] {c : ℝ} (hc : 0 ≤ c) :
    totalWeight (⊤ : SimpleGraph V) (constCompleteWeight c) =
      c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) :=
  totalWeight_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h)

/-- `weightedDegree` on `(⊤ : SimpleGraph V)` with uniform edge weight
`constCompleteWeight c`. -/
theorem weightedDegree_top_constCompleteWeight [Fintype V] {c : ℝ} (hc : 0 ≤ c) (v : V) :
    weightedDegree (⊤ : SimpleGraph V) (constCompleteWeight c) v =
      c * ((Fintype.card V : ℝ) - 1) :=
  weightedDegree_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h) v

/-- `maxWeightedDegree` on `(⊤ : SimpleGraph V)` with uniform weight `constCompleteWeight c`. -/
theorem maxWeightedDegree_top_constCompleteWeight [Fintype V] [Nonempty V] {c : ℝ} (hc : 0 ≤ c) :
    maxWeightedDegree (⊤ : SimpleGraph V) (constCompleteWeight c) =
      c * ((Fintype.card V : ℝ) - 1) :=
  maxWeightedDegree_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h)

/-- `avgWeightedDegree` on `(⊤ : SimpleGraph V)` with uniform weight `constCompleteWeight c`. -/
theorem avgWeightedDegree_top_constCompleteWeight [Fintype V] [Nonempty V] {c : ℝ} (hc : 0 ≤ c) :
    avgWeightedDegree (⊤ : SimpleGraph V) (constCompleteWeight c) =
      c * ((Fintype.card V : ℝ) - 1) :=
  avgWeightedDegree_eq_top_const (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h)

/-- `inducedWeight` on `(⊤ : SimpleGraph V)` with canonical `{0, 1}` simple-graph weights. -/
theorem inducedWeight_top_simpleGraphWeight (S : Finset V) :
    inducedWeight (⊤ : SimpleGraph V) (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) S =
      (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
  simp [simpleGraphWeight_top_eq_constCompleteWeight, inducedWeight_top_constCompleteWeight]

/-- `betweenWeight` on `(⊤ : SimpleGraph V)` with canonical `{0, 1}` simple-graph weights. -/
theorem betweenWeight_top_simpleGraphWeight {A B : Finset V} (hAB : Disjoint A B) :
    betweenWeight (⊤ : SimpleGraph V) (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) A B =
      (A.card : ℝ) * (B.card : ℝ) := by
  rw [simpleGraphWeight_top_eq_constCompleteWeight,
    betweenWeight_top_constCompleteWeight zero_le_one hAB, one_mul]

/-- `totalWeight` on `(⊤ : SimpleGraph V)` with canonical `{0, 1}` simple-graph weights. -/
theorem totalWeight_top_simpleGraphWeight [Fintype V] :
    totalWeight (⊤ : SimpleGraph V) (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  simp [simpleGraphWeight_top_eq_constCompleteWeight, totalWeight_top_constCompleteWeight]

/-- `weightedDegree` on `(⊤ : SimpleGraph V)` with canonical `{0, 1}` simple-graph weights. -/
theorem weightedDegree_top_simpleGraphWeight [Fintype V] (v : V) :
    weightedDegree (⊤ : SimpleGraph V) (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) v =
      (Fintype.card V : ℝ) - 1 := by
  simp [simpleGraphWeight_top_eq_constCompleteWeight, weightedDegree_top_constCompleteWeight]

/-- `maxWeightedDegree` on `(⊤ : SimpleGraph V)` with canonical `{0, 1}` simple-graph weights. -/
theorem maxWeightedDegree_top_simpleGraphWeight [Fintype V] [Nonempty V] :
    maxWeightedDegree (⊤ : SimpleGraph V) (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) =
      (Fintype.card V : ℝ) - 1 := by
  simp [simpleGraphWeight_top_eq_constCompleteWeight, maxWeightedDegree_top_constCompleteWeight]

/-- `avgWeightedDegree` on `(⊤ : SimpleGraph V)` with canonical `{0, 1}` simple-graph weights. -/
theorem avgWeightedDegree_top_simpleGraphWeight [Fintype V] [Nonempty V] :
    avgWeightedDegree (⊤ : SimpleGraph V) (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) =
      (Fintype.card V : ℝ) - 1 := by
  simp [simpleGraphWeight_top_eq_constCompleteWeight, avgWeightedDegree_top_constCompleteWeight]

end TopSpecializations

end CompleteGraphWeights

end Papers.arxiv_2507_05827
