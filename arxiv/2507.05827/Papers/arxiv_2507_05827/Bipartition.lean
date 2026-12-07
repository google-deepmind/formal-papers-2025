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
public import Papers.arxiv_2507_05827.CutAverage

import Mathlib.Algebra.BigOperators.Fin

/-!
# Judicious Bipartitions of Edge-Weighted Graphs

This module formalizes the judicious bipartition theorem and its tightness and sharpness results
for finite nonnegative edge-weighted graphs: the simultaneous lower bound on cut weight and upper
bound on maximum induced subgraph weight, simultaneous tightness of both bounds on unweighted
complete graphs of odd order, and sharpness constructions showing that average weighted degree
cannot be replaced by maximum weighted degree in the cut bound and maximum weighted degree cannot
be replaced by average weighted degree in the induced-weight bound.

## Main declarations

- **Judicious bipartition theorem**: `Papers.arxiv_2507_05827.judicious_bipartition`.
- **Odd complete-graph tightness**:
  `Papers.arxiv_2507_05827.bipartition_bounds_tight_odd_complete`.
- **Sharpness constructions**:
  `Papers.arxiv_2507_05827.exists_forall_bipartition_cutWeight_lt`,
  `Papers.arxiv_2507_05827.exists_forall_bipartition_max_inducedWeight_gt`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 2:
Theorem `\label{thm:maxd}`, odd complete-graph tightness, and the two sharpness propositions
following `\label{thm:maxd}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

section Bipartition

variable {V : Type*}

private lemma isMaxKCut_comp_equiv [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {k : ℕ} {X : Fin k → Finset V} (hmax : IsMaxKCut G w k X) (e : Fin k ≃ Fin k) :
    IsMaxKCut G w k (X ∘ e) :=
  (isMaxKCut_iff G w k (X ∘ e)).mpr
    ⟨hmax.isKPartition.comp_equiv e,
      fun _ hY ↦ (hmax.le hY).trans_eq (kCutWeight_comp_equiv G w X e).symm⟩

private lemma fin_two_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact h0
  · obtain rfl := Fin.eq_zero j
    exact h1

/-- Every finite edge-weighted graph `(G, w)` of order `n ≥ 2` admits a bipartition `(X 0, X 1)`
simultaneously satisfying `w(X 0, X 1) ≥ w(G) / 2 + d_w(G) / 4` and
`max (w(G[X 0])) (w(G[X 1])) ≤ w(G) / 4 + Δ_w(G) / 8`. -/
theorem judicious_bipartition [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 2 ≤ Fintype.card V) :
    ∃ X : Fin 2 → Finset V,
      IsKPartition 2 X ∧
        totalWeight G w / 2 + avgWeightedDegree G w / 4 ≤ kCutWeight G w X ∧
        max (inducedWeight G w (X 0)) (inducedWeight G w (X 1)) ≤
          totalWeight G w / 4 + maxWeightedDegree G w / 8 := by
  classical
  obtain ⟨P₀, hmax₀⟩ := exists_isMaxKCut G w (by decide : 1 ≤ 2) hn
  have hex_max : ∃ P : Fin 2 → Finset V,
      IsMaxKCut G w 2 P ∧ inducedWeight G w (P 1) ≤ inducedWeight G w (P 0) := by
    by_cases hlt : inducedWeight G w (P₀ 0) < inducedWeight G w (P₀ 1)
    · exact ⟨P₀ ∘ Equiv.swap 0 1, isMaxKCut_comp_equiv hmax₀ (Equiv.swap 0 1),
        by simpa using hlt.le⟩
    · exact ⟨P₀, hmax₀, not_lt.mp hlt⟩
  obtain ⟨P, hmax, hle_ind⟩ := hex_max
  let B : ℝ := totalWeight G w / 4 + maxWeightedDegree G w / 8
  by_cases hcase : inducedWeight G w (P 0) ≤ B
  · refine ⟨P, hmax.isKPartition, hmax.bipartition_cutWeight_ge_avg hw hn, ?_⟩
    exact max_le hcase (hle_ind.trans hcase)
  · have hB0 : 0 ≤ B := by
      have ht := totalWeight_nonneg hw
      have hm := maxWeightedDegree_nonneg hw
      dsimp only [B]
      linarith
    have hgt : B < inducedWeight G w (P 0) := lt_of_not_ge hcase
    obtain ⟨S, hSP0, hS_card, hSB, hSmin, v, hvS, _⟩ :=
      exists_minimal_inducedWeight_gt_of_nonneg hB0 hgt
    let Y' : Finset V := Finset.univ \ S
    let X : Fin 2 → Finset V := fun i ↦ if i = 0 then S.erase v else insert v Y'
    have hX0 : X 0 = S.erase v := rfl
    have hX1 : X 1 = insert v Y' := ite_eq_right (by decide : (1 : Fin 2) ≠ 0)
    have hS_disj_P1 : Disjoint S (P 1) :=
      (hmax.isKPartition.disjoint (by decide : (0 : Fin 2) ≠ 1)).mono_left hSP0
    have hP1_sub_Y' : P 1 ⊆ Y' :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ (P 1), hS_disj_P1.symm⟩
    have hvY' : v ∉ Y' := fun h ↦ (Finset.mem_sdiff.mp h).2 hvS
    have hX_part : IsKPartition 2 X := by
      rw [isKPartition_iff]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun u ↦ ?_⟩
      · revert i
        refine fin_two_cases ?_ ?_
        · rw [hX0, ← Finset.card_pos, Finset.card_erase_of_mem hvS]
          omega
        · rw [hX1]
          exact Finset.insert_nonempty v Y'
      · have hdisj01 : Disjoint (X 0) (X 1) := by
          rw [hX0, hX1, Finset.disjoint_left]
          intro u huS huY
          have hu_ne : u ≠ v := (Finset.mem_erase.mp huS).1
          have hu_in_S : u ∈ S := (Finset.mem_erase.mp huS).2
          rcases Finset.mem_insert.mp huY with rfl | huY'
          · exact hu_ne rfl
          · exact (Finset.mem_sdiff.mp huY').2 hu_in_S
        revert i j hij
        refine fin_two_cases (fin_two_cases (fun h ↦ absurd rfl h) (fun _ ↦ hdisj01))
          (fin_two_cases (fun _ ↦ hdisj01.symm) (fun h ↦ absurd rfl h))
      · by_cases huv : u = v
        · exact ⟨1, by simp [hX1, huv]⟩
        · by_cases huS : u ∈ S
          · exact ⟨0, by simp [hX0, Finset.mem_erase.mpr ⟨huv, huS⟩]⟩
          · exact ⟨1, by simp [hX1, Y', huS]⟩
    have hwt_le : ∀ u ∈ S, vertexWeightTo G w S u ≤ vertexWeightTo G w Y' u := by
      intro u huS
      have huP0 : u ∈ P 0 := hSP0 huS
      have h1 : vertexWeightTo G w S u ≤ vertexWeightTo G w (P 0) u :=
        vertexWeightTo_mono hw hSP0 u
      have h2 : vertexWeightTo G w (P 0) u ≤ vertexWeightTo G w (P 1) u :=
        hmax.vertexWeightTo_le hw huP0 1
      have h3 : vertexWeightTo G w (P 1) u ≤ vertexWeightTo G w Y' u :=
        vertexWeightTo_mono hw hP1_sub_Y' u
      exact h1.trans (h2.trans h3)
    have hcut_gt : totalWeight G w / 2 + maxWeightedDegree G w / 4 < kCutWeight G w X := by
      have hcut_eq : kCutWeight G w X = betweenWeight G w (S.erase v) (insert v Y') := by
        rw [kCutWeight_two_eq hw, hX0, hX1]
      have hbtw : betweenWeight G w (S.erase v) (insert v Y') =
          (∑ u ∈ S.erase v, w u v) + ∑ u ∈ S.erase v, vertexWeightTo G w Y' u := by
        rw [betweenWeight_def]
        simp_rw [hw.vertexWeightTo_insert hvY']
        rw [Finset.sum_add_distrib]
      have hsym_v : ∑ u ∈ S.erase v, w u v = vertexWeightTo G w S v := by
        rw [← vertexWeightTo_erase_self G w S v, vertexWeightTo_eq_sum hw]
        exact Finset.sum_congr rfl fun u _ ↦ hw.symm u v
      have hsum_ge : vertexWeightTo G w S v + ∑ u ∈ S.erase v, vertexWeightTo G w S u ≤
          kCutWeight G w X := by
        rw [hcut_eq, hbtw, hsym_v]
        gcongr with u hu
        exact hwt_le u (Finset.erase_subset v S hu)
      have h2ind : vertexWeightTo G w S v + ∑ u ∈ S.erase v, vertexWeightTo G w S u =
          2 * inducedWeight G w S := by
        rw [Finset.add_sum_erase S (vertexWeightTo G w S) hvS, ← two_mul_inducedWeight_eq]
      rw [h2ind] at hsum_ge
      dsimp only [B] at hSB
      linarith
    have hcut_avg : totalWeight G w / 2 + avgWeightedDegree G w / 4 ≤ kCutWeight G w X := by
      have havg := avgWeightedDegree_le_maxWeightedDegree G w
      linarith
    have hind0 : inducedWeight G w (X 0) ≤ B := by
      rw [hX0]
      exact hSmin v hvS
    have hind1 : inducedWeight G w (X 1) ≤ B := by
      have htot := kCutWeight_add_sum_inducedWeight G w hX_part
      rw [Fin.sum_univ_two] at htot
      have herase : inducedWeight G w (X 0) =
          inducedWeight G w S - vertexWeightTo G w S v := by
        rw [hX0]
        exact inducedWeight_erase hw hvS
      have hv_deg : vertexWeightTo G w S v + vertexWeightTo G w Y' v = weightedDegree G w v :=
        vertexWeightTo_add_compl G w S v
      have hv_half : vertexWeightTo G w S v ≤ maxWeightedDegree G w / 2 := by
        have h1 := hwt_le v hvS
        have h2 := weightedDegree_le_maxWeightedDegree G w v
        linarith
      dsimp only [B] at hSB ⊢
      linarith
    exact ⟨X, hX_part, hcut_avg, max_le hind0 hind1⟩

/-- Both bounds in `Papers.arxiv_2507_05827.judicious_bipartition` are simultaneously tight on
the unweighted complete graph `(⊤ : SimpleGraph V)` of odd order `n ≥ 2`: every bipartition
satisfies the reverse inequalities, and a balanced bipartition achieves equality in both bounds
simultaneously. -/
theorem bipartition_bounds_tight_odd_complete [Fintype V]
    (hn : 2 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) :
    let G : SimpleGraph V := ⊤
    let w : V → V → ℝ := WeightedGraph.simpleGraphWeight G
    (∀ X : Fin 2 → Finset V, IsKPartition 2 X →
      kCutWeight G w X ≤ totalWeight G w / 2 + avgWeightedDegree G w / 4 ∧
      totalWeight G w / 4 + maxWeightedDegree G w / 8 ≤
        max (inducedWeight G w (X 0)) (inducedWeight G w (X 1))) ∧
    (∃ X : Fin 2 → Finset V, IsKPartition 2 X ∧
      kCutWeight G w X = totalWeight G w / 2 + avgWeightedDegree G w / 4 ∧
      max (inducedWeight G w (X 0)) (inducedWeight G w (X 1)) =
        totalWeight G w / 4 + maxWeightedDegree G w / 8) := by
  intro G w
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m, hm⟩ := hodd
  have hn_cast : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  have htot : totalWeight G w = (2 * (m : ℝ) + 1) * (m : ℝ) := by
    rw [show G = (⊤ : SimpleGraph V) from rfl,
      show w = WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V) from rfl,
      totalWeight_top_simpleGraphWeight, hn_cast]
    ring
  have havg : avgWeightedDegree G w = 2 * (m : ℝ) := by
    rw [show G = (⊤ : SimpleGraph V) from rfl,
      show w = WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V) from rfl,
      avgWeightedDegree_top_simpleGraphWeight, hn_cast]
    ring
  have hmaxd : maxWeightedDegree G w = 2 * (m : ℝ) := by
    rw [show G = (⊤ : SimpleGraph V) from rfl,
      show w = WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V) from rfl,
      maxWeightedDegree_top_simpleGraphWeight, hn_cast]
    ring
  have hbound1 : totalWeight G w / 2 + avgWeightedDegree G w / 4 = (m : ℝ) * ((m : ℝ) + 1) := by
    rw [htot, havg]; ring
  have hbound2 :
      totalWeight G w / 4 + maxWeightedDegree G w / 8 = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    rw [htot, hmaxd]; ring
  refine ⟨fun X hX ↦ ?_, ?_⟩
  · have hcard_sum : (X 0).card + (X 1).card = 2 * m + 1 := by
      have h := hX.sum_card
      rw [Fin.sum_univ_two, hm] at h
      exact h
    have hdisj : Disjoint (X 0) (X 1) := hX.disjoint (by decide : (0 : Fin 2) ≠ 1)
    have hcut_eq : kCutWeight G w X = ((X 0).card : ℝ) * ((X 1).card : ℝ) := by
      rw [kCutWeight_two_eq (isEdgeWeight_simpleGraphWeight G)]
      exact betweenWeight_top_simpleGraphWeight hdisj
    refine ⟨?_, ?_⟩
    · have hdiff_sq : (1 : ℝ) ≤ (((X 0).card : ℝ) - ((X 1).card : ℝ)) ^ 2 := by
        have hne_z : ((X 0).card : ℤ) - ((X 1).card : ℤ) ≠ 0 := by omega
        exact_mod_cast show (1 : ℤ) ≤ (((X 0).card : ℤ) - ((X 1).card : ℤ)) ^ 2 by
          rcases Int.lt_or_gt_of_ne hne_z with h | h <;> nlinarith
      have hsum_sq : (((X 0).card : ℝ) + ((X 1).card : ℝ)) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 := by
        have hsum_r : ((X 0).card : ℝ) + ((X 1).card : ℝ) = 2 * (m : ℝ) + 1 := by
          exact_mod_cast hcard_sum
        rw [hsum_r]
      rw [hcut_eq, hbound1]
      linarith
    · have hmax_card : m + 1 ≤ (X 0).card ∨ m + 1 ≤ (X 1).card := by omega
      rw [hbound2]
      rcases hmax_card with h0 | h1
      · have h0r : (m : ℝ) + 1 ≤ ((X 0).card : ℝ) := by exact_mod_cast h0
        have hind0 :
            inducedWeight G w (X 0) = ((X 0).card : ℝ) * (((X 0).card : ℝ) - 1) / 2 :=
          inducedWeight_top_simpleGraphWeight (X 0)
        refine le_trans ?_ (le_max_left _ _)
        rw [hind0]
        nlinarith
      · have h1r : (m : ℝ) + 1 ≤ ((X 1).card : ℝ) := by exact_mod_cast h1
        have hind1 :
            inducedWeight G w (X 1) = ((X 1).card : ℝ) * (((X 1).card : ℝ) - 1) / 2 :=
          inducedWeight_top_simpleGraphWeight (X 1)
        refine le_trans ?_ (le_max_right _ _)
        rw [hind1]
        nlinarith
  · obtain ⟨X, hX, hcard⟩ := exists_isKPartition_partSize (V := V) (k := 2) (by decide) hn
    have hc0 : (X 0).card = m + 1 := by
      rw [hcard 0, partSize_def, hm]
      simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
    have hc1 : (X 1).card = m := by
      rw [hcard 1, partSize_def, hm]
      simp [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
    refine ⟨X, hX, ?_, ?_⟩
    · rw [kCutWeight_two_eq (isEdgeWeight_simpleGraphWeight G),
        show G = (⊤ : SimpleGraph V) from rfl,
        show w = WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V) from rfl,
        betweenWeight_top_simpleGraphWeight (hX.disjoint (by decide : (0 : Fin 2) ≠ 1)),
        hc0, hc1, hbound1]
      push_cast
      ring
    · rw [show G = (⊤ : SimpleGraph V) from rfl,
        show w = WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V) from rfl,
        inducedWeight_top_simpleGraphWeight, inducedWeight_top_simpleGraphWeight,
        hc0, hc1, hbound2]
      have hi0 :
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        push_cast
        ring
      have hi1 : (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        nlinarith
      rw [hi0, max_eq_left hi1]

private noncomputable def starCliqueWeight (c' : ℝ) (m : ℕ) (u v : Fin (m + 1)) : ℝ := by
  classical
  exact if u = v then 0 else if u = Fin.last m ∨ v = Fin.last m then 2 * c' * (m : ℝ) else 1

private lemma starCliqueWeight_isEdgeWeight {c' : ℝ} (hc' : 0 ≤ c') (m : ℕ) :
    IsEdgeWeight (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) := by
  classical
  rw [isEdgeWeight_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v h ↦ ?_⟩
  · dsimp only [starCliqueWeight]
    split_ifs <;> positivity
  · dsimp only [starCliqueWeight]
    by_cases huv : u = v
    · simp [huv]
    · simp [huv, ne_comm.mp huv, or_comm]
  · rw [top_adj, not_not] at h
    simp [starCliqueWeight, h]

private lemma starCliqueWeight_last {c' : ℝ} (m : ℕ) (u : Fin m) :
    starCliqueWeight c' m (Fin.last m) u.castSucc = 2 * c' * (m : ℝ) := by
  classical
  have hne : (Fin.last m : Fin (m + 1)) ≠ u.castSucc := (Fin.castSucc_lt_last u).ne'
  dsimp only [starCliqueWeight]
  rw [ite_eq_right hne, ite_eq_left (Or.inl rfl)]

private lemma starCliqueWeight_to_last {c' : ℝ} (hc' : 0 ≤ c') (m : ℕ) (u : Fin m) :
    starCliqueWeight c' m u.castSucc (Fin.last m) = 2 * c' * (m : ℝ) := by
  rw [(starCliqueWeight_isEdgeWeight hc' m).symm, starCliqueWeight_last]

private lemma starCliqueWeight_cast {c' : ℝ} (hc' : 0 ≤ c') (m : ℕ) (u v : Fin m) :
    starCliqueWeight c' m u.castSucc v.castSucc = if u = v then 0 else 1 := by
  classical
  have hu : u.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last u).ne
  have hv : v.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last v).ne
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, (starCliqueWeight_isEdgeWeight hc' m).self_eq_zero]
  · have huv' : u.castSucc ≠ v.castSucc := fun h ↦ huv (Fin.castSucc_inj.mp h)
    dsimp only [starCliqueWeight]
    rw [ite_eq_right huv, ite_eq_right huv', ite_eq_right (not_or.mpr ⟨hu, hv⟩)]

private lemma starCliqueWeight_deg_last {c' : ℝ} (hc' : 0 ≤ c') (m : ℕ) :
    weightedDegree (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) (Fin.last m) =
      2 * c' * (m : ℝ) ^ 2 := by
  have hw := starCliqueWeight_isEdgeWeight hc' m
  rw [weightedDegree_def, vertexWeightTo_eq_sum hw, Fin.sum_univ_castSucc]
  simp_rw [starCliqueWeight_last, hw.self_eq_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  ring

private lemma starCliqueWeight_deg_cast {c' : ℝ} (hc' : 0 ≤ c') {m : ℕ} (hm1 : 1 ≤ m)
    (u : Fin m) :
    weightedDegree (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) u.castSucc =
      (m : ℝ) - 1 + 2 * c' * (m : ℝ) := by
  have hw := starCliqueWeight_isEdgeWeight hc' m
  rw [weightedDegree_def, vertexWeightTo_eq_sum hw, Fin.sum_univ_castSucc,
    starCliqueWeight_to_last hc']
  simp_rw [starCliqueWeight_cast hc']
  have hsum_er : ∑ v : Fin m, (if u = v then (0 : ℝ) else 1) = (m : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun v : Fin m ↦ if u = v then (0 : ℝ) else 1)
      (Finset.mem_univ u)]
    simp only [ite_true, zero_add]
    have hcon : ∑ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else (1 : ℝ)) =
        ((Finset.univ.erase u).card : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun v hv ↦
        ite_eq_right (Finset.mem_erase.mp hv).1.symm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcon, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hm1, Nat.cast_one]
  rw [hsum_er]

private lemma starCliqueWeight_maxWeightedDegree {c' : ℝ} (hc' : 0 < c')
    (hc'_le : c' ≤ 1 / 4) {m : ℕ} (hm : 1 / (4 * c' ^ 2) < (m : ℝ)) (hm1 : 1 ≤ m) :
    maxWeightedDegree (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) =
      2 * c' * (m : ℝ) ^ 2 := by
  have h2cm_gt : 2 < 2 * c' * (m : ℝ) := by
    have h1 : 1 < (m : ℝ) * (4 * c' ^ 2) := by rwa [div_lt_iff₀ (by positivity)] at hm
    have h2 : 1 / (2 * c') < 2 * c' * (m : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h3 : (2 : ℝ) ≤ 1 / (2 * c') := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact h3.trans_lt h2
  refine le_antisymm (maxWeightedDegree_le_of_forall fun v ↦ ?_) ?_
  · rcases Fin.eq_castSucc_or_eq_last v with ⟨u, rfl⟩ | rfl
    · rw [starCliqueWeight_deg_cast hc'.le hm1 u]
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    · exact (starCliqueWeight_deg_last hc'.le m).le
  · rw [← starCliqueWeight_deg_last hc'.le m]
    exact weightedDegree_le_maxWeightedDegree (⊤ : SimpleGraph (Fin (m + 1)))
      (starCliqueWeight c' m) (Fin.last m)

private lemma starCliqueWeight_totalWeight {c' : ℝ} (hc' : 0 ≤ c') {m : ℕ} (hm1 : 1 ≤ m) :
    totalWeight (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) =
      2 * c' * (m : ℝ) ^ 2 + (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 := two_mul_totalWeight_eq_sum_weightedDegree
    (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m)
  rw [Fin.sum_univ_castSucc, starCliqueWeight_deg_last hc' m] at h2
  rw [Finset.sum_congr rfl (g := fun _ : Fin m ↦ (m : ℝ) - 1 + 2 * c' * (m : ℝ))
    fun u _ ↦ starCliqueWeight_deg_cast hc' hm1 u,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

private lemma starCliqueWeight_kCutWeight_eq {c' : ℝ} (hc' : 0 ≤ c') {m : ℕ}
    {Y : Fin 2 → Finset (Fin (m + 1))} (hY : IsKPartition 2 Y) (hlast : Fin.last m ∈ Y 0) :
    ∃ a : ℕ, kCutWeight (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) Y =
      (a : ℝ) * (2 * c' * (m : ℝ) + ((m : ℝ) - (a : ℝ))) := by
  classical
  have hw := starCliqueWeight_isEdgeWeight hc' m
  let A : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ Y 1
  let B : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ Y 0
  have hdisj : Disjoint (Y 0) (Y 1) := hY.disjoint (by decide : (0 : Fin 2) ≠ 1)
  have hlast_not_Y1 : Fin.last m ∉ Y 1 := Finset.disjoint_left.mp hdisj hlast
  have hY1_eq : Y 1 = A.map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, A, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hx
      rcases Fin.eq_castSucc_or_eq_last x with ⟨u, rfl⟩ | rfl
      · exact ⟨u, hx, rfl⟩
      · exact absurd hx hlast_not_Y1
    · rintro ⟨u, hu, rfl⟩
      exact hu
  have hY0_eq : Y 0 = insert (Fin.last m) (B.map Fin.castSuccEmb) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hy
      rcases Fin.eq_castSucc_or_eq_last y with ⟨v, rfl⟩ | rfl
      · exact Or.inr ⟨v, hy, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact hlast
      · exact hv
  have hlast_not_map : Fin.last m ∉ B.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro v _ hveq
    exact (Fin.castSucc_lt_last v).ne hveq
  have hAB_card : A.card + B.card = m := by
    have hiff : ∀ u : Fin m, u.castSucc ∈ Y 0 ↔ u.castSucc ∉ Y 1 := by
      intro u
      constructor
      · exact fun hu0 ↦ Finset.disjoint_left.mp hdisj hu0
      · intro hnot
        obtain ⟨i, hi⟩ := hY.mem_exists u.castSucc
        revert i hi
        exact fin_two_cases (fun h ↦ h) (fun h ↦ absurd h hnot)
    have hB_eq : B = Finset.univ.filter fun u : Fin m ↦ u.castSucc ∉ Y 1 := by
      ext u
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff u
    rw [hB_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ u ∈ A,
      vertexWeightTo (⊤ : SimpleGraph (Fin (m + 1))) (starCliqueWeight c' m) (Y 0)
        u.castSucc = 2 * c' * (m : ℝ) + (B.card : ℝ) := by
    intro u huA
    have huY1 : u.castSucc ∈ Y 1 := (Finset.mem_filter.mp huA).2
    have hu_not_B : u ∉ B := fun huB ↦
      Finset.disjoint_right.mp hdisj huY1 (Finset.mem_filter.mp huB).2
    rw [vertexWeightTo_eq_sum hw, hY0_eq, Finset.sum_insert hlast_not_map,
      starCliqueWeight_to_last hc', Finset.sum_map]
    simp only [Fin.coe_castSuccEmb]
    have hsumB : ∑ v ∈ B, starCliqueWeight c' m u.castSucc v.castSucc = (B.card : ℝ) := by
      have hcon :
          ∑ v ∈ B, starCliqueWeight c' m u.castSucc v.castSucc = ∑ _v ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun v hvB ↦ ?_
        have huv : u ≠ v := fun h ↦ hu_not_B (h ▸ hvB)
        rw [starCliqueWeight_cast hc', ite_eq_right huv]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsumB]
  refine ⟨A.card, ?_⟩
  rw [kCutWeight_two_eq hw, betweenWeight_symm hw, betweenWeight_def, hY1_eq, Finset.sum_map]
  simp only [Fin.coe_castSuccEmb]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hB_cast : (B.card : ℝ) = (m : ℝ) - (A.card : ℝ) := by
    have hsum_r : (A.card : ℝ) + (B.card : ℝ) = (m : ℝ) := by exact_mod_cast hAB_card
    linarith
  rw [hB_cast]

/-- For every `c > 0`, there exists a finite edge-weighted graph `(G, w)` of order `n ≥ 2` such
that every bipartition `(X 0, X 1)` has cut weight strictly less than
`w(G) / 2 + c * Δ_w(G)`. -/
theorem exists_forall_bipartition_cutWeight_lt {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ),
      2 ≤ n ∧ IsEdgeWeight G w ∧
        ∀ X : Fin 2 → Finset (Fin n), IsKPartition 2 X →
          kCutWeight G w X < totalWeight G w / 2 + c * maxWeightedDegree G w := by
  let c' : ℝ := min c (1 / 4)
  have hc'_pos : 0 < c' := lt_min hc (by norm_num)
  have hc'_le_quarter : c' ≤ 1 / 4 := min_le_right c (1 / 4)
  have hc'_le_c : c' ≤ c := min_le_left c (1 / 4)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * c' ^ 2))
  have hm_ge5 : 5 ≤ m := by
    have h4 : (4 : ℝ) ≤ 1 / (4 * c' ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hm4 : 4 < m := by exact_mod_cast h4.trans_lt hm
    omega
  let G : SimpleGraph (Fin (m + 1)) := ⊤
  let w : Fin (m + 1) → Fin (m + 1) → ℝ := starCliqueWeight c' m
  have hw : IsEdgeWeight G w := starCliqueWeight_isEdgeWeight hc'_pos.le m
  have hmax : maxWeightedDegree G w = 2 * c' * (m : ℝ) ^ 2 :=
    starCliqueWeight_maxWeightedDegree hc'_pos hc'_le_quarter hm (by omega)
  have htot : totalWeight G w = 2 * c' * (m : ℝ) ^ 2 + (m : ℝ) * ((m : ℝ) - 1) / 2 :=
    starCliqueWeight_totalWeight hc'_pos.le (by omega)
  have hbound : ∀ Y : Fin 2 → Finset (Fin (m + 1)), IsKPartition 2 Y → Fin.last m ∈ Y 0 →
      kCutWeight G w Y < totalWeight G w / 2 + c' * maxWeightedDegree G w := by
    intro Y hY hlast
    obtain ⟨a, ha⟩ := starCliqueWeight_kCutWeight_eq hc'_pos.le hY hlast
    have hquad : kCutWeight G w Y ≤ (c' + 1 / 2) ^ 2 * (m : ℝ) ^ 2 := by
      rw [ha]
      nlinarith [sq_nonneg ((a : ℝ) - (c' + 1 / 2) * (m : ℝ))]
    have hstrict : (c' + 1 / 2) ^ 2 * (m : ℝ) ^ 2 <
        totalWeight G w / 2 + c' * maxWeightedDegree G w := by
      rw [htot, hmax]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h1 : 1 < (m : ℝ) * (4 * c' ^ 2) := by rwa [div_lt_iff₀ (by positivity)] at hm
      have h2 : (m : ℝ) / 4 < c' ^ 2 * (m : ℝ) ^ 2 := by nlinarith
      linarith
    exact hquad.trans_lt hstrict
  refine ⟨m + 1, G, w, by omega, hw, fun X hX ↦ ?_⟩
  have hc'_le_max : totalWeight G w / 2 + c' * maxWeightedDegree G w ≤
      totalWeight G w / 2 + c * maxWeightedDegree G w := by
    have hmax_nonneg := maxWeightedDegree_nonneg hw
    gcongr
  obtain ⟨i, hi⟩ := hX.mem_exists (Fin.last m)
  revert i hi
  refine fin_two_cases ?_ ?_
  · intro hi
    exact (hbound X hX hi).trans_le hc'_le_max
  · intro hi
    have hswap := hbound (X ∘ Equiv.swap 0 1) (hX.comp_equiv (Equiv.swap 0 1)) (by simpa using hi)
    rw [kCutWeight_comp_equiv] at hswap
    exact hswap.trans_le hc'_le_max

/-- For every `c > 0`, there exists a finite edge-weighted graph `(G, w)` of order `n ≥ 2` such
that every bipartition `(X 0, X 1)` satisfies
`w(G) / 4 + c * d_w(G) < max (w(G[X 0])) (w(G[X 1]))`. -/
theorem exists_forall_bipartition_max_inducedWeight_gt {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ),
      2 ≤ n ∧ IsEdgeWeight G w ∧
        ∀ X : Fin 2 → Finset (Fin n), IsKPartition 2 X →
          totalWeight G w / 4 + c * avgWeightedDegree G w <
            max (inducedWeight G w (X 0)) (inducedWeight G w (X 1)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (24 * c)
  have hn₀_pos : 0 < n₀ :=
    Nat.cast_pos.mp ((mul_pos (by norm_num) hc).trans hn₀)
  let n : ℕ := n₀ + 2
  have hn3 : 3 ≤ n := by omega
  have hn_gt : 24 * c < (n : ℝ) := by
    have hle : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n₀ ≤ n)
    exact hn₀.trans_le hle
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.val < 3 ∧ v.val < 3
      symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let w : Fin n → Fin n → ℝ := WeightedGraph.simpleGraphWeight G
  have hw : IsEdgeWeight G w := isEdgeWeight_simpleGraphWeight G
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let T : Finset (Fin n) := {v₀, v₁, v₂}
  have hsum_top3 : ∀ f : Fin n → ℝ, (∀ v : Fin n, 3 ≤ v.val → f v = 0) →
      ∑ v : Fin n, f v = f v₀ + f v₁ + f v₂ := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · have h01 : v₀ ≠ v₁ := by simp [v₀, v₁]
      have h02 : v₀ ≠ v₂ := by simp [v₀, v₂]
      have h12 : v₁ ≠ v₂ := by simp [v₁, v₂]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ring
    · intro x _ hxT
      refine hf x ?_
      by_contra! hlt
      have hx3 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
      have hx_mem : x ∈ T := by
        rcases hx3 with h | h | h
        · rw [show x = v₀ from Fin.ext h]; simp [T]
        · rw [show x = v₁ from Fin.ext h]; simp [T]
        · rw [show x = v₂ from Fin.ext h]; simp [T]
      exact hxT hx_mem
  have hadj01 : G.Adj v₀ v₁ := ⟨by simp [v₀, v₁], by simp [v₀], by simp [v₁]⟩
  have hadj02 : G.Adj v₀ v₂ := ⟨by simp [v₀, v₂], by simp [v₀], by simp [v₂]⟩
  have hadj12 : G.Adj v₁ v₂ := ⟨by simp [v₁, v₂], by simp [v₁], by simp [v₂]⟩
  have hw01 : w v₀ v₁ = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj01
  have hw02 : w v₀ v₂ = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj02
  have hw10 : w v₁ v₀ = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj01.symm
  have hw12 : w v₁ v₂ = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj12
  have hw20 : w v₂ v₀ = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj02.symm
  have hw21 : w v₂ v₁ = 1 := WeightedGraph.simpleGraphWeight_of_adj hadj12.symm
  have hdeg_ge3 : ∀ v : Fin n, 3 ≤ v.val → weightedDegree G w v = 0 := by
    intro v hv
    rw [weightedDegree_def, vertexWeightTo_eq_sum hw]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    exact hw.eq_zero_of_not_adj fun h ↦ by linarith [h.2.1]
  have hdeg_lt3 : ∀ u : Fin n, u.val < 3 →
      weightedDegree G w u = w u v₀ + w u v₁ + w u v₂ := by
    intro u _
    rw [weightedDegree_def, vertexWeightTo_eq_sum hw]
    exact hsum_top3 (w u) fun v hv ↦ hw.eq_zero_of_not_adj fun h ↦ by linarith [h.2.2]
  have hdeg0 : weightedDegree G w v₀ = 2 := by
    rw [hdeg_lt3 v₀ (by simp [v₀]), hw.self_eq_zero, hw01, hw02]
    norm_num
  have hdeg1 : weightedDegree G w v₁ = 2 := by
    rw [hdeg_lt3 v₁ (by simp [v₁]), hw10, hw.self_eq_zero, hw12]
    norm_num
  have hdeg2 : weightedDegree G w v₂ = 2 := by
    rw [hdeg_lt3 v₂ (by simp [v₂]), hw20, hw21, hw.self_eq_zero]
    norm_num
  have htot : totalWeight G w = 3 := by
    have h2 := two_mul_totalWeight_eq_sum_weightedDegree G w
    rw [hsum_top3 (weightedDegree G w) hdeg_ge3, hdeg0, hdeg1, hdeg2] at h2
    linarith
  have havg : avgWeightedDegree G w = 6 / (n : ℝ) := by
    rw [avgWeightedDegree_def, htot, Fintype.card_fin]
    ring
  have hlt_one : totalWeight G w / 4 + c * avgWeightedDegree G w < 1 := by
    rw [htot, havg]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfrac : c * (6 / (n : ℝ)) < 1 / 4 := by
      have h6 : 6 * c / (n : ℝ) < 1 / 4 := by
        rw [div_lt_iff₀ hn_pos]
        linarith
      linarith [show c * (6 / (n : ℝ)) = 6 * c / (n : ℝ) by ring]
    linarith
  refine ⟨n, G, w, by omega, hw, fun X hX ↦ ?_⟩
  have hpair_le : ∀ {i : Fin 2} {u v : Fin n},
      u ∈ X i → v ∈ X i → G.Adj u v → (1 : ℝ) ≤ inducedWeight G w (X i) := by
    intro i u v hu hv hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    have hsub : ({u, v} : Finset (Fin n)) ⊆ X i :=
      Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
    have hind_uv : inducedWeight G w {u, v} = 1 := by
      rw [inducedWeight_insert hw (Finset.notMem_singleton.mpr huv), inducedWeight_singleton,
        zero_add, vertexWeightTo_singleton hw]
      exact WeightedGraph.simpleGraphWeight_of_adj hadj
    exact hind_uv ▸ inducedWeight_mono hw hsub
  have mem_zero_or_one : ∀ x : Fin n, x ∈ X 0 ∨ x ∈ X 1 := fun x ↦ by
    obtain ⟨i, hi⟩ := hX.mem_exists x
    revert i hi
    exact fin_two_cases (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)
  have hge_one : 1 ≤ max (inducedWeight G w (X 0)) (inducedWeight G w (X 1)) := by
    rcases mem_zero_or_one v₀ with h0 | h0 <;>
      rcases mem_zero_or_one v₁ with h1 | h1 <;>
      rcases mem_zero_or_one v₂ with h2 | h2
    · exact (hpair_le h0 h1 hadj01).trans (le_max_left _ _)
    · exact (hpair_le h0 h1 hadj01).trans (le_max_left _ _)
    · exact (hpair_le h0 h2 hadj02).trans (le_max_left _ _)
    · exact (hpair_le h1 h2 hadj12).trans (le_max_right _ _)
    · exact (hpair_le h1 h2 hadj12).trans (le_max_left _ _)
    · exact (hpair_le h0 h2 hadj02).trans (le_max_right _ _)
    · exact (hpair_le h0 h1 hadj01).trans (le_max_right _ _)
    · exact (hpair_le h0 h1 hadj01).trans (le_max_right _ _)
  exact hlt_one.trans_le hge_one

end Bipartition

end Papers.arxiv_2507_05827
