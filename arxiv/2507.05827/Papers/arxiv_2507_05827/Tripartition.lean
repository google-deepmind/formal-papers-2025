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

public import Papers.arxiv_2507_05827.CompleteGraph
public import Papers.arxiv_2507_05827.CutUniqueness
public import Papers.arxiv_2507_05827.TripartitionCases

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Judicious 3-Partitions and Simultaneous Tightness on Complete Graphs

This module proves the simultaneous judicious $3$-partition theorem for edge-weighted graphs of
order $n \ge 3$ and establishes simultaneous tightness of both bounds on complete graphs
$K_{3q+1}$ ($q \ge 1$).

## Main declarations

- **Simultaneous judicious $3$-partition theorem**:
  `Papers.arxiv_2507_05827.judicious_tripartition`.
- **Simultaneous tightness on $K_{3q+1}$**:
  `Papers.arxiv_2507_05827.tripartition_bounds_tight_complete`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 1
`\label{thm:max32}`, Section 3 proof of `\label{thm:max32}` including final rebalancing and the
$K_{3q+1}$ ($q \ge 1$) simultaneous tightness construction).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

section Rebalancing

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma rebalance_tripartition_transfer {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (X3' : Finset V) (u : V) {X1' X2' X1'' X2'' : Finset V}
    (hdisj12 : Disjoint X1' X2') (hunion12 : X1' ∪ X2' = Finset.univ \ X3')
    (hX2''sub : X2'' ⊆ X2') (hX1'sub : X1' ⊆ X1'') (huX2' : u ∈ X2') (huX1'' : u ∈ X1'')
    (hu_not_X3' : u ∉ X3') (hX1''_card2 : 2 ≤ X1''.card)
    (hpart'' : IsKPartition 3 ![X1'', X2'', X3'])
    (hmax_opt : ∀ v ∈ X2', vertexWeightTo G w X2' v ≤ vertexWeightTo G w X1' v)
    (r r' θ : ℝ) (hrΔ : r ≤ maxWeightedDegree G w / 3) (hθ0 : 0 ≤ θ)
    (hr'u : r' < vertexWeightTo G w X2'' u) (hr'_gt : (maxWeightedDegree G w - r) / 2 < r')
    (hind : inducedWeight G w X3' = totalWeight G w / 9 + maxWeightedDegree G w / 9 - r)
    (hind2 : inducedWeight G w X2'' = totalWeight G w / 9 + maxWeightedDegree G w / 9 - r')
    (hcut'' : 6 * totalWeight G w / 9 + 6 * maxWeightedDegree G w / 9 - r + θ ≤
      kCutWeight G w ![X1'', X2'', X3'])
    (hind_X1'' : inducedWeight G w X1'' ≤
      totalWeight G w / 9 - 8 * maxWeightedDegree G w / 9 + 2 * r + r' - θ) :
    ∃ Z : Fin 3 → Finset V,
      IsKPartition 3 Z ∧
        2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w Z ∧
        max (inducedWeight G w (Z 0))
            (max (inducedWeight G w (Z 1)) (inducedWeight G w (Z 2))) ≤
          totalWeight G w / 9 + maxWeightedDegree G w / 9 := by
  let B : ℝ := totalWeight G w / 9 + maxWeightedDegree G w / 9
  have hΔ := maxWeightedDegree_nonneg hw
  have havg_le := avgWeightedDegree_le_maxWeightedDegree G w
  have hX1''u : r' < vertexWeightTo G w X1'' u := by
    have h1 := vertexWeightTo_mono hw hX2''sub u
    have h2 := hmax_opt u huX2'
    have h3 := vertexWeightTo_mono hw hX1'sub u
    linarith
  have hX3'u : vertexWeightTo G w X3' u < r := by
    have h1 : vertexWeightTo G w X1' u + vertexWeightTo G w X2' u =
        vertexWeightTo G w (Finset.univ \ X3') u := by
      rw [← vertexWeightTo_union_of_disjoint G w hdisj12 u, hunion12]
    have h2 : vertexWeightTo G w (Finset.univ \ X3') u + vertexWeightTo G w X3' u =
        weightedDegree G w u := by
      rw [add_comm]; exact vertexWeightTo_add_compl G w X3' u
    have h3 := weightedDegree_le_maxWeightedDegree G w u
    have h4 := vertexWeightTo_mono hw hX2''sub u
    have h5 := hmax_opt u huX2'
    linarith
  let Z : Fin 3 → Finset V :=
    Function.update (Function.update ![X1'', X2'', X3'] 0 (X1''.erase u)) 2 (insert u X3')
  have hZpart : IsKPartition 3 Z :=
    hpart''.move_vertex (i := 0) (j := 2) (by decide) huX1'' hX1''_card2
  have hZcut : 2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w Z := by
    have hmv := kCutWeight_move_vertex hw hpart'' (i := 0) (j := 2) (by decide) huX1''
    change kCutWeight G w Z = kCutWeight G w ![X1'', X2'', X3'] +
      vertexWeightTo G w X1'' u - vertexWeightTo G w X3' u at hmv
    linarith
  have hZind0 : inducedWeight G w (Z 0) ≤ B := by
    rw [show Z 0 = X1''.erase u by simp [Z], inducedWeight_erase hw huX1'']
    dsimp only [B] at *; linarith
  have hZind1 : inducedWeight G w (Z 1) ≤ B := by
    rw [show Z 1 = X2'' by simp [Z]]; dsimp only [B] at *; linarith
  have hZind2 : inducedWeight G w (Z 2) ≤ B := by
    rw [show Z 2 = insert u X3' by simp [Z], inducedWeight_insert hw hu_not_X3']
    dsimp only [B] at *; linarith
  exact ⟨Z, hZpart, hZcut, max_le hZind0 (max_le hZind1 hZind2)⟩

private lemma rebalance_tripartition_of_gt {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (X3' : Finset V) (hX3ne : X3'.Nonempty)
    {Y : Fin 2 → Finset ↥(X3' : Set V)ᶜ}
    (hYmax : IsMaxKCut (G.induce (X3' : Set V)ᶜ) (fun x y : ↥(X3' : Set V)ᶜ ↦ w x y) 2 Y)
    (r θ : ℝ) (hr0 : 0 ≤ r) (hrΔ : r ≤ maxWeightedDegree G w / 3) (hθ0 : 0 ≤ θ)
    (hind : inducedWeight G w X3' =
      totalWeight G w / 9 + maxWeightedDegree G w / 9 - r)
    (hbtw : betweenWeight G w X3' (Finset.univ \ X3') =
      4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r + θ)
    (hgt2 : totalWeight G w / 9 + maxWeightedDegree G w / 9 <
      inducedWeight G w ((Y 1).map (Function.Embedding.subtype _))) :
    ∃ Z : Fin 3 → Finset V,
      IsKPartition 3 Z ∧
        2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w Z ∧
        max (inducedWeight G w (Z 0))
            (max (inducedWeight G w (Z 1)) (inducedWeight G w (Z 2))) ≤
          totalWeight G w / 9 + maxWeightedDegree G w / 9 := by
  let B : ℝ := totalWeight G w / 9 + maxWeightedDegree G w / 9
  let X1' : Finset V := (Y 0).map (Function.Embedding.subtype _)
  let X2' : Finset V := (Y 1).map (Function.Embedding.subtype _)
  have hB0 : 0 ≤ B := by
    dsimp only [B]; linarith [totalWeight_nonneg hw, maxWeightedDegree_nonneg hw]
  obtain ⟨S2, hS2sub, hS2card, hS2gt, hS2min, u, huS2, _⟩ :=
    exists_minimal_inducedWeight_gt_of_nonneg hB0 hgt2
  let X2'' : Finset V := S2.erase u
  let X1'' : Finset V := (X1' ∪ X2') \ X2''
  let r' : ℝ := B - inducedWeight G w X2''
  have hdisj12 : Disjoint X1' X2' := map_compl_disjoint (hYmax.isKPartition.disjoint (by decide))
  have hunion12 : X1' ∪ X2' = Finset.univ \ X3' := map_compl_union hYmax.isKPartition
  have hX2''sub : X2'' ⊆ X2' := (Finset.erase_subset u S2).trans hS2sub
  have hX1'sub : X1' ⊆ X1'' := fun v hv ↦ Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left X2' hv, fun hv2 ↦ Finset.disjoint_left.mp hdisj12 hv (hX2''sub hv2)⟩
  have huX2' : u ∈ X2' := hS2sub huS2
  have hu_not_X1' : u ∉ X1' := Finset.disjoint_right.mp hdisj12 huX2'
  have huX1'' : u ∈ X1'' :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right X1' huX2', Finset.notMem_erase u S2⟩
  have hu_not_X3' : u ∉ X3' :=
    (Finset.mem_sdiff.mp (hunion12 ▸ Finset.mem_union_right X1' huX2')).2
  have hX1'ne : X1'.Nonempty := by
    obtain ⟨v, hv⟩ := hYmax.isKPartition.nonempty 0
    exact ⟨v.1, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
  have hX1''_erase_ne : (X1''.erase u).Nonempty := hX1'ne.mono fun v hv ↦
    Finset.mem_erase.mpr ⟨fun hvu ↦ hu_not_X1' (hvu ▸ hv), hX1'sub hv⟩
  have hX1''_ne : X1''.Nonempty := ⟨u, huX1''⟩
  have hX1''_card2 : 2 ≤ X1''.card := by
    have hpos : 0 < (X1''.erase u).card := Finset.card_pos.mpr hX1''_erase_ne
    have h1 := Finset.card_erase_add_one huX1''
    omega
  have hX2''_ne : X2''.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem huS2]; omega
  have hpart'' : IsKPartition 3 ![X1'', X2'', X3'] := by
    have hunion'' : X1'' ∪ X2'' = Finset.univ \ X3' := by
      rw [← hunion12]; exact Finset.sdiff_union_of_subset (hX2''sub.trans Finset.subset_union_right)
    have hdisj12'' : Disjoint X1'' X2'' := disjoint_sdiff_self_left
    have hdisj13'' : Disjoint X1'' X3' := Finset.disjoint_left.mpr fun v hv1 hv3 ↦
      (Finset.mem_sdiff.mp (hunion12 ▸ (Finset.mem_sdiff.mp hv1).1)).2 hv3
    have hdisj23'' : Disjoint X2'' X3' := Finset.disjoint_left.mpr fun v hv2 hv3 ↦
      (Finset.mem_sdiff.mp (hunion12 ▸ Finset.mem_union_right X1' (hX2''sub hv2))).2 hv3
    rw [isKPartition_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun v ↦ ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact hdisj12''
        | exact hdisj12''.symm
        | exact hdisj13''
        | exact hdisj13''.symm
        | exact hdisj23''
        | exact hdisj23''.symm
    · by_cases hv3 : v ∈ X3'
      · exact ⟨2, by simpa using hv3⟩
      · rcases Finset.mem_union.mp (hunion'' ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv3⟩) with
          hv1 | hv2
        · exact ⟨0, by simpa using hv1⟩
        · exact ⟨1, by simpa using hv2⟩
  have hr'0 : 0 ≤ r' := by dsimp only [r']; linarith [hS2min u huS2]
  have hr'u : r' < vertexWeightTo G w X2'' u := by
    have heq := inducedWeight_erase hw huS2
    have hself := vertexWeightTo_erase_self G w S2 u
    dsimp only [r']; linarith
  have hmax_opt : ∀ v ∈ X2', vertexWeightTo G w X2' v ≤ vertexWeightTo G w X1' v := by
    intro v hv
    simp only [X2', Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at hv
    obtain ⟨a, ha, ha1, rfl⟩ := hv
    have hle := hYmax.vertexWeightTo_le (hw.induce (X3' : Set V)ᶜ) ha1 0
    rwa [vertexWeightTo_induce_map hw, vertexWeightTo_induce_map hw] at hle
  have hbtw_X2''_X1'' : 2 * B ≤ betweenWeight G w X2'' X1'' := by
    have hsum_S2 := sum_erase_vertexWeightTo hw huS2
    have hsum_le : ∑ v ∈ X2'', vertexWeightTo G w S2 v ≤ betweenWeight G w X2'' X1' := by
      rw [betweenWeight_def]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      exact (vertexWeightTo_mono hw hS2sub v).trans
        (hmax_opt v (hS2sub (Finset.erase_subset u S2 hv)))
    have hbtw_mono := betweenWeight_mono_right hw X2''
      (Finset.insert_subset_iff.mpr ⟨huX1'', hX1'sub⟩)
    have hbtw_ins : betweenWeight G w X2'' (insert u X1') =
        vertexWeightTo G w X2'' u + betweenWeight G w X2'' X1' := by
      have hdisj_ux1 : Disjoint {u} X1' := Finset.disjoint_singleton_left.mpr hu_not_X1'
      rw [← Finset.union_singleton,
        betweenWeight_union_of_disjoint_right G w X2'' hdisj_ux1.symm,
        betweenWeight_singleton_right hw, add_comm]
    have hind2 : inducedWeight G w X2'' = B - r' := by dsimp only [r']; ring
    linarith
  have hcut'' : 6 * totalWeight G w / 9 + 6 * maxWeightedDegree G w / 9 - r + θ ≤
      kCutWeight G w ![X1'', X2'', X3'] := by
    have h3 := kCutWeight_three_eq hw ![X1'', X2'', X3']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    have hunion'' : X1'' ∪ X2'' = Finset.univ \ X3' := by
      rw [← hunion12]; exact Finset.sdiff_union_of_subset (hX2''sub.trans Finset.subset_union_right)
    have hcross : betweenWeight G w X1'' X3' + betweenWeight G w X2'' X3' =
        betweenWeight G w X3' (Finset.univ \ X3') := by
      rw [betweenWeight_symm hw X1'' X3', betweenWeight_symm hw X2'' X3',
        ← betweenWeight_union_of_disjoint_right G w X3' disjoint_sdiff_self_left, hunion'']
    rw [h3, betweenWeight_symm hw X1'' X2'', add_assoc, hcross, hbtw]
    dsimp only [B] at hbtw_X2''_X1''; linarith
  have hind2_eq : inducedWeight G w X2'' = B - r' := by dsimp only [r']; ring
  have hind_X1'' : inducedWeight G w X1'' ≤
      totalWeight G w / 9 - 8 * maxWeightedDegree G w / 9 + 2 * r + r' - θ := by
    have htot := kCutWeight_add_sum_inducedWeight G w hpart''
    rw [Fin.sum_univ_three] at htot
    change kCutWeight G w ![X1'', X2'', X3'] + (inducedWeight G w X1'' +
      inducedWeight G w X2'' + inducedWeight G w X3') = totalWeight G w at htot
    dsimp only [B] at hind2_eq; linarith
  have havg_le := avgWeightedDegree_le_maxWeightedDegree G w
  by_cases hr' : r' ≤ (maxWeightedDegree G w - r) / 2
  · refine ⟨![X1'', X2'', X3'], hpart'', by linarith, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hind2_le : inducedWeight G w X2'' ≤ B := by dsimp only [r'] at hr'0; linarith
    have hind1_le : inducedWeight G w X1'' ≤ B := by dsimp only [B]; linarith
    have hind3_le : inducedWeight G w X3' ≤ B := by dsimp only [B]; linarith
    exact max_le hind1_le (max_le hind2_le hind3_le)
  · exact rebalance_tripartition_transfer hw X3' u hdisj12 hunion12 hX2''sub hX1'sub huX2' huX1''
      hu_not_X3' hX1''_card2 hpart'' hmax_opt r r' θ hrΔ hθ0 hr'u (not_le.mp hr') hind hind2_eq
      hcut'' hind_X1''

private lemma rebalance_tripartition {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (X3' : Finset V) (hX3ne : X3'.Nonempty)
    {Y : Fin 2 → Finset ↥(X3' : Set V)ᶜ}
    (hYmax : IsMaxKCut (G.induce (X3' : Set V)ᶜ) (fun x y : ↥(X3' : Set V)ᶜ ↦ w x y) 2 Y)
    (r θ : ℝ) (hr0 : 0 ≤ r) (hrΔ : r ≤ maxWeightedDegree G w / 3) (hθ0 : 0 ≤ θ)
    (hind : inducedWeight G w X3' =
      totalWeight G w / 9 + maxWeightedDegree G w / 9 - r)
    (hbtw : betweenWeight G w X3' (Finset.univ \ X3') =
      4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r + θ)
    (hcut : 2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤
      kCutWeight G w ![(Y 0).map (Function.Embedding.subtype _),
        (Y 1).map (Function.Embedding.subtype _), X3']) :
    ∃ Z : Fin 3 → Finset V,
      IsKPartition 3 Z ∧
        2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w Z ∧
        max (inducedWeight G w (Z 0))
            (max (inducedWeight G w (Z 1)) (inducedWeight G w (Z 2))) ≤
          totalWeight G w / 9 + maxWeightedDegree G w / 9 := by
  let B : ℝ := totalWeight G w / 9 + maxWeightedDegree G w / 9
  let X1' : Finset V := (Y 0).map (Function.Embedding.subtype _)
  let X2' : Finset V := (Y 1).map (Function.Embedding.subtype _)
  by_cases hle : max (inducedWeight G w X1') (inducedWeight G w X2') ≤ B
  · refine ⟨![X1', X2', X3'], isKPartition_three_of_induce hX3ne hYmax.isKPartition, hcut, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hmax12 := max_le_iff.mp hle
    exact max_le hmax12.1 (max_le hmax12.2 (by dsimp only [B] at *; linarith))
  · push Not at hle
    rcases lt_max_iff.mp hle with hgt1 | hgt2
    · exact rebalance_tripartition_of_gt hw X3' hX3ne
        (isMaxKCut_comp_equiv hYmax (Equiv.swap 0 1)) r θ hr0 hrΔ hθ0 hind hbtw hgt1
    · exact rebalance_tripartition_of_gt hw X3' hX3ne hYmax r θ hr0 hrΔ hθ0 hind hbtw hgt2

end Rebalancing

section MainTheorems

variable {V : Type*}

/-- Every edge-weighted graph `(G, w)` of order `n ≥ 3` admits a $3$-partition `(X 0, X 1, X 2)`
simultaneously achieving cut weight at least `2 * w(G) / 3 + d_w(G) / 3` and maximum part
induced weight at most `w(G) / 9 + Δ_w(G) / 9`. -/
theorem judicious_tripartition [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 3 ≤ Fintype.card V) :
    ∃ X : Fin 3 → Finset V,
      IsKPartition 3 X ∧
        2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w X ∧
        max (inducedWeight G w (X 0))
            (max (inducedWeight G w (X 1)) (inducedWeight G w (X 2))) ≤
          totalWeight G w / 9 + maxWeightedDegree G w / 9 := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_isMaxKCut G w (k := 3) (by decide) hn
  obtain ⟨k_max, _, hk_max⟩ := Finset.univ.exists_max_image
    (fun i : Fin 3 ↦ inducedWeight G w (P₀ i)) Finset.univ_nonempty
  let P : Fin 3 → Finset V := P₀ ∘ Equiv.swap 2 k_max
  have hPmax : IsMaxKCut G w 3 P := isMaxKCut_comp_equiv hP₀ (Equiv.swap 2 k_max)
  have hP_ge : ∀ i : Fin 3, inducedWeight G w (P i) ≤ inducedWeight G w (P 2) := fun i ↦ by
    simpa [P] using hk_max (Equiv.swap 2 k_max i) (Finset.mem_univ _)
  let B : ℝ := totalWeight G w / 9 + maxWeightedDegree G w / 9
  by_cases hP2 : inducedWeight G w (P 2) ≤ B
  · exact ⟨P, hPmax.isKPartition, hPmax.three_cut_ge hw hn,
      max_le ((hP_ge 0).trans hP2) (max_le ((hP_ge 1).trans hP2) hP2)⟩
  · push Not at hP2
    have hB0 : 0 ≤ B := by
      dsimp only [B]; linarith [totalWeight_nonneg hw, maxWeightedDegree_nonneg hw]
    obtain ⟨X3star, hX3sub, hX3card, hX3gt, hX3min, x, hx, hxmax⟩ :=
      exists_minimal_inducedWeight_gt_of_nonneg hB0 hP2
    let X3' : Finset V := X3star.erase x
    have hΔpos : 0 < maxWeightedDegree G w := maxWeightedDegree_pos_of_lt hw hX3gt
    have hX3ne : X3'.Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
    have hm3 : 3 ≤ Fintype.card V - X3'.card := by
      have h02 : Disjoint (P 0) (P 2) := hPmax.isKPartition.disjoint (by decide)
      have h12 : Disjoint (P 1) (P 2) := hPmax.isKPartition.disjoint (by decide)
      have h01 : Disjoint (P 0) (P 1) := hPmax.isKPartition.disjoint (by decide)
      have hx2 : x ∈ P 2 := hX3sub hx
      have hsub_compl : P 0 ∪ P 1 ∪ {x} ⊆ Finset.univ \ X3' := by
        intro y hy
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ y, fun hy3 ↦ ?_⟩
        have hy2 : y ∈ P 2 := hX3sub (Finset.erase_subset x X3star hy3)
        rcases Finset.mem_union.mp hy with hy01 | hyx
        · rcases Finset.mem_union.mp hy01 with hy0 | hy1
          · exact Finset.disjoint_left.mp h02 hy0 hy2
          · exact Finset.disjoint_left.mp h12 hy1 hy2
        · rw [Finset.mem_singleton] at hyx; subst hyx; exact Finset.notMem_erase y X3star hy3
      have hx_not : x ∉ P 0 ∪ P 1 := by
        simp [Finset.disjoint_right.mp h02 hx2, Finset.disjoint_right.mp h12 hx2]
      have hc0 : 1 ≤ (P 0).card := Finset.card_pos.mpr (hPmax.isKPartition.nonempty 0)
      have hc1 : 1 ≤ (P 1).card := Finset.card_pos.mpr (hPmax.isKPartition.nonempty 1)
      have hcard_u : (P 0 ∪ P 1 ∪ {x}).card = (P 0).card + (P 1).card + 1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hx_not),
          Finset.card_union_of_disjoint h01, Finset.card_singleton]
      have hcard_c : (Finset.univ \ X3').card = Fintype.card V - X3'.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X3'), Finset.card_univ]
      have hle := Finset.card_le_card hsub_compl
      omega
    obtain ⟨hr0, hrx, hrΔ, hc0, hc3, hrc⟩ :=
      tri_claim1 hw hPmax hX3sub hx hX3gt (hX3min x hx) hΔpos
    let r : ℝ := B - inducedWeight G w X3'
    let c : ℝ := 9 * r / maxWeightedDegree G w
    let θ : ℝ := betweenWeight G w X3' (Finset.univ \ X3') -
      (4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r)
    obtain ⟨hθ_lb, hθ0⟩ := tri_claim2 hw hPmax hX3sub hx hrx
    have hind : inducedWeight G w X3' = B - r := by dsimp only [r]; ring
    have hbtw : betweenWeight G w X3' (Finset.univ \ X3') =
        4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r + θ := by dsimp only [θ]; ring
    have hG' : inducedWeight G w (Finset.univ \ X3') =
        4 * totalWeight G w / 9 - 5 * maxWeightedDegree G w / 9 + 2 * r - θ := by
      have htot := totalWeight_eq_induced_add_between hw X3'; dsimp only [B] at hind; linarith
    have h4W3θ : 0 ≤ 4 * totalWeight G w - 3 * θ :=
      tri_four_W_sub_three_theta_nonneg hw X3' r θ (hrx.le.trans hrΔ) hG'
    obtain ⟨hδ1, hδ2⟩ := tri_claim4 X3' r c θ hrc hind hbtw
    have hcardS' : 2 ≤ Fintype.card ↥(X3' : Set V)ᶜ := by rw [card_induce_compl X3']; omega
    obtain ⟨Y, hYmax⟩ :=
      exists_isMaxKCut (G.induce (X3' : Set V)ᶜ) (fun x y : ↥(X3' : Set V)ᶜ ↦ w x y)
        (k := 2) (by decide) hcardS'
    obtain ⟨hLBt, hLB0⟩ := tri_claim5 hw X3' hm3 hYmax r c θ hrc hind hbtw
    have havg : 2 * totalWeight G w ≤ (Fintype.card V : ℝ) * maxWeightedDegree G w := by
      have h1 := avgWeightedDegree_le_maxWeightedDegree G w
      rw [avgWeightedDegree_def] at h1
      have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      rw [div_le_iff₀ hpos] at h1; linarith
    have hθ2 : ∀ (hn3_ge2 : 2 ≤ X3'.card),
        ((Fintype.card V : ℝ) - (X3'.card : ℝ) - 1) /
            (3 * ((Fintype.card V : ℝ) - (X3'.card : ℝ)) * ((X3'.card : ℝ) - 1)) *
            totalWeight G w +
          (2 - c * ((X3'.card : ℝ) + 1)) *
            ((Fintype.card V : ℝ) - (X3'.card : ℝ) - 1) /
            (6 * ((Fintype.card V : ℝ) - (X3'.card : ℝ)) * ((X3'.card : ℝ) - 1)) *
            maxWeightedDegree G w ≤
        θ / 2 * (1 - 1 / ((Fintype.card V : ℝ) - (X3'.card : ℝ))) :=
      fun hn3_ge2 ↦ tri_claim3 hw hx hxmax hn3_ge2 hm3 hΔpos hθ_lb
    have hcut_diff : 0 ≤ kCutWeight G w ![(Y 0).map (Function.Embedding.subtype _),
          (Y 1).map (Function.Embedding.subtype _), X3'] -
        (2 * totalWeight G w / 3 + avgWeightedDegree G w / 3) :=
      tri_claim_lb3cut (totalWeight G w) (maxWeightedDegree G w) c θ _ _
        (Fintype.card V) X3'.card (Finset.card_pos.mpr hX3ne) hm3
        (totalWeight_nonneg hw) hΔpos hc0 hc3 hθ0 h4W3θ havg hδ1 hδ2 hLB0 hLBt rfl hθ2
    exact rebalance_tripartition hw X3' hX3ne hYmax r θ hr0 (hrx.le.trans hrΔ) hθ0 hind hbtw
      (by linarith)

/-- Simultaneous tightness of `judicious_tripartition` on complete graphs $K_{3q+1}$ ($q \ge 1$)
with unit edge weights: every $3$-partition satisfies the reverse inequalities in both bounds, and
there exists a balanced $3$-partition achieving equality in both bounds simultaneously. -/
theorem tripartition_bounds_tight_complete [Fintype V] {q : ℕ} (hq : 1 ≤ q)
    (hcard : Fintype.card V = 3 * q + 1) :
    let G : SimpleGraph V := ⊤
    let w := WeightedGraph.simpleGraphWeight G
    (∀ X : Fin 3 → Finset V, IsKPartition 3 X →
      kCutWeight G w X ≤ 2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ∧
      totalWeight G w / 9 + maxWeightedDegree G w / 9 ≤
        max (inducedWeight G w (X 0))
          (max (inducedWeight G w (X 1)) (inducedWeight G w (X 2)))) ∧
    ∃ X : Fin 3 → Finset V,
      IsKPartition 3 X ∧
        kCutWeight G w X = 2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ∧
        max (inducedWeight G w (X 0))
            (max (inducedWeight G w (X 1)) (inducedWeight G w (X 2))) =
          totalWeight G w / 9 + maxWeightedDegree G w / 9 := by
  intro G w
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hW : totalWeight G w = (3 * (q : ℝ) + 1) * (3 * (q : ℝ)) / 2 := by
    dsimp only [G, w]; rw [totalWeight_top_simpleGraphWeight, hcard]; push_cast; ring
  have hΔ : maxWeightedDegree G w = 3 * (q : ℝ) := by
    dsimp only [G, w]; rw [maxWeightedDegree_top_simpleGraphWeight, hcard]; push_cast; ring
  have hd : avgWeightedDegree G w = 3 * (q : ℝ) := by
    dsimp only [G, w]; rw [avgWeightedDegree_top_simpleGraphWeight, hcard]; push_cast; ring
  have hB_val : totalWeight G w / 9 + maxWeightedDegree G w / 9 = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
    rw [hW, hΔ]; ring
  have hC_val : 2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 =
      3 * (q : ℝ) ^ 2 + 2 * (q : ℝ) := by rw [hW, hd]; ring
  constructor
  · intro X hX
    refine ⟨?_, ?_⟩
    · have hmod : Fintype.card V % 3 = 3 / 2 ∨ Fintype.card V % 3 = (3 + 1) / 2 := by left; omega
      have hfor := (forall_kCutWeight_top_const_le_lowerBound_iff (V := V) (k := 3)
        (by decide) hn3 one_pos).mpr hmod X hX
      have hslack : kCutSlackFactor 3 (Fintype.card V) = 0 :=
        (kCutSlackFactor_eq_zero_iff (by decide) (by omega)).mpr (Or.inr rfl)
      have hlb : kCutLowerBound 3 (Fintype.card V)
          (totalWeight (⊤ : SimpleGraph V) (constCompleteWeight 1))
          (avgWeightedDegree (⊤ : SimpleGraph V) (constCompleteWeight 1)) =
          2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 := by
        rw [kCutLowerBound_def, hslack, ← simpleGraphWeight_top_eq_constCompleteWeight]; ring
      rw [hlb] at hfor
      dsimp only [G, w] at hfor ⊢
      rwa [← simpleGraphWeight_top_eq_constCompleteWeight] at hfor
    · have hsum : (X 0).card + (X 1).card + (X 2).card = 3 * q + 1 := by
        have hs := hX.sum_card; rw [Fin.sum_univ_three, hcard] at hs; exact hs
      have hge : q + 1 ≤ (X 0).card ∨ q + 1 ≤ (X 1).card ∨ q + 1 ≤ (X 2).card := by omega
      have hind_ge : ∀ S : Finset V, q + 1 ≤ S.card →
          (q : ℝ) * ((q : ℝ) + 1) / 2 ≤ inducedWeight G w S := fun S hS ↦ by
        dsimp only [G, w]; rw [inducedWeight_top_simpleGraphWeight]
        have hSr : (q : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hS
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
      rw [hB_val]
      rcases hge with h0 | h1 | h2
      · exact (hind_ge _ h0).trans (le_max_left _ _)
      · exact (hind_ge _ h1).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hind_ge _ h2).trans ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨X, hX, hXcard⟩ := exists_isKPartition_partSize (V := V) (k := 3) (by decide) hn3
    have hdiv : Fintype.card V / 3 = q := by omega
    have hmod : Fintype.card V % 3 = 1 := by omega
    have hc0 : (X 0).card = q + 1 := by rw [hXcard 0, partSize_def, hdiv, hmod]; simp
    have hc1 : (X 1).card = q := by rw [hXcard 1, partSize_def, hdiv, hmod]; simp
    have hc2 : (X 2).card = q := by rw [hXcard 2, partSize_def, hdiv, hmod]; simp
    have hi0 : inducedWeight G w (X 0) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
      dsimp only [G, w]; rw [inducedWeight_top_simpleGraphWeight, hc0]; push_cast; ring
    have hi1 : inducedWeight G w (X 1) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      dsimp only [G, w]; rw [inducedWeight_top_simpleGraphWeight, hc1]
    have hi2 : inducedWeight G w (X 2) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      dsimp only [G, w]; rw [inducedWeight_top_simpleGraphWeight, hc2]
    have hmax_eq : max (inducedWeight G w (X 0))
        (max (inducedWeight G w (X 1)) (inducedWeight G w (X 2))) =
        (q : ℝ) * ((q : ℝ) + 1) / 2 := by
      rw [hi0, hi1, hi2, max_self]
      exact max_eq_left (by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq])
    have hcut_eq : kCutWeight G w X = 3 * (q : ℝ) ^ 2 + 2 * (q : ℝ) := by
      rw [kCutWeight_eq_totalWeight_sub_sum_inducedWeight G w hX, Fin.sum_univ_three,
        hW, hi0, hi1, hi2]; ring
    exact ⟨X, hX, hcut_eq.trans hC_val.symm, hmax_eq.trans hB_val.symm⟩

end MainTheorems

end Papers.arxiv_2507_05827
