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

public import Papers.arxiv_2507_05827.Bipartition
public import Papers.arxiv_2507_05827.CompleteGraph

import Mathlib.Algebra.BigOperators.Fin

/-!
# Judicious $k$-Partitions of Edge-Weighted Graphs

This module proves the general induced-weight upper bound for judicious $k$-partitions of finite
edge-weighted graphs with bounded maximum weighted degree ($k \ge 2$) and establishes its
tightness on complete graphs $K_{qk+1}$ ($q \ge 1$) with unit edge weights.

## Main declarations

- **General judicious $k$-partition bound**: `Papers.arxiv_2507_05827.judicious_kPartition`.
- **Complete-graph tightness**: `Papers.arxiv_2507_05827.kPartition_bound_tight_complete`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 4
`\label{sec:k-cut}`: Theorem `\label{thm:maxk}` and tightness on $K_{qk+1}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### General Judicious $k$-Partition Upper Bound -/

section GeneralKPartition

private lemma card_induce_compl {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    [Fintype ↥(S : Set V)ᶜ] :
    Fintype.card ↥(S : Set V)ᶜ = (Finset.univ \ S).card := by
  let e : ↥(S : Set V)ᶜ ≃ ↥(Finset.univ \ S) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e |>.trans (Fintype.card_coe _)

private lemma totalWeight_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (S : Finset V) [Fintype ↥(S : Set V)ᶜ] :
    totalWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y) =
      inducedWeight G w (Finset.univ \ S) := by
  rw [totalWeight_def, inducedWeight_induce_map]
  congr 1
  ext x
  simp

private lemma weightedDegree_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (S : Finset V)
    [Fintype ↥(S : Set V)ᶜ] (v : ↥(S : Set V)ᶜ) :
    weightedDegree (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y) v =
      vertexWeightTo G w (Finset.univ \ S) v.1 := by
  rw [weightedDegree_def, vertexWeightTo_eq_sum (hw.induce _), vertexWeightTo_eq_sum hw]
  have hmap : (Finset.univ : Finset ↥(S : Set V)ᶜ).map (Function.Embedding.subtype _) =
      Finset.univ \ S := by
    ext x
    simp
  rw [← hmap, Finset.sum_map]
  rfl

private lemma isMaxKCut_comp_equiv {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {k : ℕ} {X : Fin k → Finset V} (hmax : IsMaxKCut G w k X) (e : Fin k ≃ Fin k) :
    IsMaxKCut G w k (X ∘ e) := by
  rw [isMaxKCut_iff]
  exact ⟨hmax.isKPartition.comp_equiv e,
    fun Y hY ↦ (hmax.le hY).trans_eq (kCutWeight_comp_equiv G w X e).symm⟩

private lemma kPartition_k1_step_card {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {P : Fin (k + 1) → Finset V} (hP : IsKPartition (k + 1) P)
    {S : Finset V} (hSP0 : S ⊆ P 0) {x : V} (hxS : x ∈ S) :
    k + 1 ≤ Fintype.card ↥(S.erase x : Set V)ᶜ := by
  have hx0 : x ∈ P 0 := hSP0 hxS
  have hsub_compl : insert x (Finset.univ \ P 0) ⊆ Finset.univ \ S.erase x := by
    intro u hu
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ u, fun hu' ↦ ?_⟩
    have huS : u ∈ S := Finset.erase_subset _ _ hu'
    rcases Finset.mem_insert.mp hu with rfl | hu_c
    · exact Finset.notMem_erase u S hu'
    · exact (Finset.mem_sdiff.mp hu_c).2 (hSP0 huS)
  have hx_not_c : x ∉ Finset.univ \ P 0 := fun h ↦ (Finset.mem_sdiff.mp h).2 hx0
  have hdisj : Pairwise fun a b : Fin k ↦ Disjoint (P a.succ) (P b.succ) :=
    fun a b hab ↦ hP.disjoint (Fin.succ_inj.ne.mpr hab)
  have hbi_sub : Finset.univ.biUnion (fun a : Fin k ↦ P a.succ) ⊆ Finset.univ \ P 0 := by
    rw [Finset.biUnion_subset_iff_forall_subset]
    intro a _ u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu0 ↦ ?_⟩
    exact Finset.disjoint_left.mp (hP.disjoint (Fin.succ_ne_zero a).symm) hu0 hu
  have hcard_bi : k ≤ (Finset.univ \ P 0).card := by
    have h1 : ∀ a : Fin k, 1 ≤ (P a.succ).card := fun a ↦ Finset.card_pos.mpr (hP.nonempty _)
    calc k = ∑ _a : Fin k, 1 := by simp
      _ ≤ ∑ a : Fin k, (P a.succ).card := Finset.sum_le_sum fun a _ ↦ h1 a
      _ = (Finset.univ.biUnion fun a : Fin k ↦ P a.succ).card :=
          (Finset.card_biUnion fun a _ b _ hab ↦ hdisj hab).symm
      _ ≤ (Finset.univ \ P 0).card := Finset.card_le_card hbi_sub
  rw [card_induce_compl]
  calc k + 1 ≤ (Finset.univ \ P 0).card + 1 := Nat.add_le_add_right hcard_bi 1
    _ = (insert x (Finset.univ \ P 0)).card := (Finset.card_insert_of_notMem hx_not_c).symm
    _ ≤ (Finset.univ \ S.erase x).card := Finset.card_le_card hsub_compl

private lemma kPartition_k1_step_between {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {k : ℕ} {P : Fin (k + 1) → Finset V} (hmax : IsMaxKCut G w (k + 1) P)
    {S : Finset V} (hSP0 : S ⊆ P 0) {x : V} (hxS : x ∈ S) :
    2 * (k : ℝ) * inducedWeight G w (S.erase x) + ((k : ℝ) + 1) * vertexWeightTo G w S x ≤
      betweenWeight G w (S.erase x) (Finset.univ \ S.erase x) := by
  let X1' := S.erase x
  have hsub_compl : insert x (Finset.univ \ P 0) ⊆ Finset.univ \ X1' := by
    intro u hu
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ u, fun hu' ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu_c
    · exact Finset.notMem_erase u S hu'
    · exact (Finset.mem_sdiff.mp hu_c).2 (hSP0 (Finset.erase_subset _ _ hu'))
  have hx_not_c : x ∉ Finset.univ \ P 0 := fun h ↦ (Finset.mem_sdiff.mp h).2 (hSP0 hxS)
  have hcompl_eq : ∀ u : V, vertexWeightTo G w (Finset.univ \ P 0) u =
      ∑ j : Fin k, vertexWeightTo G w (P j.succ) u := fun u ↦ by
    have hsum := hmax.isKPartition.sum_vertexWeightTo_eq G w u
    rw [Fin.sum_univ_succ] at hsum
    have hadd := vertexWeightTo_add_compl G w (P 0) u
    linarith
  have hu_ge : ∀ u ∈ X1', (k : ℝ) * vertexWeightTo G w S u ≤
      vertexWeightTo G w (Finset.univ \ P 0) u := fun u hu ↦ by
    have hu0 : u ∈ P 0 := hSP0 (Finset.erase_subset _ _ hu)
    rw [hcompl_eq u]
    calc (k : ℝ) * vertexWeightTo G w S u
        = ∑ _j : Fin k, vertexWeightTo G w S u := by simp
      _ ≤ ∑ j : Fin k, vertexWeightTo G w (P j.succ) u := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (vertexWeightTo_mono hw hSP0 u).trans (hmax.vertexWeightTo_le hw hu0 j.succ)
  have hsum_X1' : ∑ u ∈ X1', vertexWeightTo G w S u =
      2 * inducedWeight G w X1' + vertexWeightTo G w S x := by
    have h1 := Finset.add_sum_erase S (vertexWeightTo G w S) hxS
    rw [← two_mul_inducedWeight_eq] at h1
    have h2 := inducedWeight_erase hw hxS
    change vertexWeightTo G w S x + ∑ u ∈ X1', vertexWeightTo G w S u =
      2 * inducedWeight G w S at h1
    change inducedWeight G w X1' = inducedWeight G w S - vertexWeightTo G w S x at h2
    linarith
  have hsum_x : ∑ u ∈ X1', w u x = vertexWeightTo G w S x := by
    rw [← vertexWeightTo_erase_self G w S x, vertexWeightTo_eq_sum hw]
    exact Finset.sum_congr rfl fun u _ ↦ hw.symm u x
  calc 2 * (k : ℝ) * inducedWeight G w X1' + ((k : ℝ) + 1) * vertexWeightTo G w S x
      = (k : ℝ) * (2 * inducedWeight G w X1' + vertexWeightTo G w S x) +
          vertexWeightTo G w S x := by ring
    _ = ∑ u ∈ X1', (w u x + (k : ℝ) * vertexWeightTo G w S u) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_X1', hsum_x, add_comm]
    _ ≤ ∑ u ∈ X1', (w u x + vertexWeightTo G w (Finset.univ \ P 0) u) := by
          gcongr with u hu
          exact hu_ge u hu
    _ = ∑ u ∈ X1', vertexWeightTo G w (insert x (Finset.univ \ P 0)) u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hw.vertexWeightTo_insert hx_not_c u]
    _ ≤ betweenWeight G w X1' (Finset.univ \ X1') := by
          rw [betweenWeight_def]
          gcongr with u _
          exact vertexWeightTo_mono hw hsub_compl u

private lemma kPartition_step_alg1 {k : ℕ} (hk : 2 ≤ k) {W Δ r w' Δ' : ℝ}
    (hrk : r ≤ Δ / ((k : ℝ) + 1))
    (hw' : w' ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
      (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ + (k : ℝ) * r)
    (hΔ' : Δ' ≤ Δ - r) :
    w' / (k : ℝ) ^ 2 + ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ' ≤
      W / ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have h1 : w' / (k : ℝ) ^ 2 + ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ' ≤
      (((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
        (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ + (k : ℝ) * r) / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * (Δ - r) := by
    gcongr
  have hrΔ : ((k : ℝ) + 1) * r ≤ Δ := by rw [mul_comm]; exact (le_div_iff₀ hk1_pos).mp hrk
  have h2 : (((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
        (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ + (k : ℝ) * r) / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * (Δ - r) ≤
      W / ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ := by
    rw [← sub_nonneg]
    have hden : 0 < 2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
    rw [show W / ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ -
        ((((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
          (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ + (k : ℝ) * r) /
          (k : ℝ) ^ 2 + ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * (Δ - r)) =
        (((k : ℝ) + 1) ^ 2 * (Δ - ((k : ℝ) + 1) * r)) /
          (2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) by field_simp; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hrΔ)) hden.le
  exact h1.trans h2

private lemma kPartition_step_alg2 {k : ℕ} (hk : 2 ≤ k) {W Δ r w'' Δ'' : ℝ}
    (hΔ : 0 ≤ Δ) (hrk : r ≤ Δ / ((k : ℝ) + 1))
    (hw'' : w'' ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
      ((4 * ((k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) + 1) / (2 * ((k : ℝ) + 1) ^ 2)) * Δ +
        ((k : ℝ) + 1) * r)
    (hΔ'' : Δ'' ≤ Δ) :
    w'' / (k : ℝ) ^ 2 + ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ'' ≤
      W / ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have h1 : w'' / (k : ℝ) ^ 2 + ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ'' ≤
      (((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
        ((4 * ((k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) + 1) / (2 * ((k : ℝ) + 1) ^ 2)) * Δ +
          ((k : ℝ) + 1) * r) / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ := by
    gcongr
  have hrΔ : ((k : ℝ) + 1) * r ≤ Δ := by rw [mul_comm]; exact (le_div_iff₀ hk1_pos).mp hrk
  have h2 : (((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
        ((4 * ((k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) + 1) / (2 * ((k : ℝ) + 1) ^ 2)) * Δ +
          ((k : ℝ) + 1) * r) / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ ≤
      W / ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ := by
    rw [← sub_nonneg]
    have hden : 0 < 2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
    rw [show W / ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * Δ -
        ((((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * W -
          ((4 * ((k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) + 1) / (2 * ((k : ℝ) + 1) ^ 2)) * Δ +
            ((k : ℝ) + 1) * r) / (k : ℝ) ^ 2 +
          ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * Δ) =
        (2 * ((k : ℝ) + 1) ^ 2 * (Δ - ((k : ℝ) + 1) * r) +
          ((k : ℝ) + 1) ^ 2 * Δ) / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) by field_simp; ring]
    exact div_nonneg
      (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrΔ)) (mul_nonneg (sq_nonneg _) hΔ))
      hden.le
  exact h1.trans h2

private lemma judicious_kPartition_case2.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) {k : ℕ} (hk : 2 ≤ k)
    (X1' : Finset V) (r : ℝ)
    (hrk : r ≤ maxWeightedDegree G w / ((k : ℝ) + 1))
    (hcard' : k + 1 ≤ Fintype.card ↥(X1' : Set V)ᶜ)
    (hw'_le : totalWeight (G.induce (X1' : Set V)ᶜ) (fun a b ↦ w a b) ≤
      ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * totalWeight G w -
        (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) * maxWeightedDegree G w +
        (k : ℝ) * r)
    (hr_eq : r = totalWeight G w / ((k + 1 : ℕ) : ℝ) ^ 2 +
      (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w -
        inducedWeight G w X1')
    (hcase : maxWeightedDegree G w - r <
      maxWeightedDegree (G.induce (X1' : Set V)ᶜ) (fun a b ↦ w a b))
    (ih : ∀ {V' : Type u} [Fintype V'] {G' : SimpleGraph V'} {w' : V' → V' → ℝ},
      IsEdgeWeight G' w' → k ≤ Fintype.card V' →
        ∃ Y : Fin k → Finset V', IsKPartition k Y ∧ ∀ j : Fin k,
          inducedWeight G' w' (Y j) ≤
            totalWeight G' w' / (k : ℝ) ^ 2 +
              ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G' w') :
    ∃ X : Fin (k + 1) → Finset V,
      IsKPartition (k + 1) X ∧
        ∀ i : Fin (k + 1), inducedWeight G w (X i) ≤
          totalWeight G w / ((k + 1 : ℕ) : ℝ) ^ 2 +
            (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w := by
  classical
  let B : ℝ :=
    totalWeight G w / ((k + 1 : ℕ) : ℝ) ^ 2 +
      (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w
  let G' := G.induce (X1' : Set V)ᶜ
  let w' : ↥(X1' : Set V)ᶜ → ↥(X1' : Set V)ᶜ → ℝ := fun a b ↦ w a b
  have hne' : Nonempty ↥(X1' : Set V)ᶜ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy⟩ := exists_weightedDegree_eq_maxWeightedDegree G' w'
  have hy_gt : maxWeightedDegree G w - r < weightedDegree G' w' y := hy ▸ hcase
  let X1'' : Finset V := insert y.1 X1'
  have hX1''_ne : X1''.Nonempty := Finset.insert_nonempty y.1 X1'
  have hX1''_lt : inducedWeight G w X1'' < B := by
    have hy_deg_sum :
        vertexWeightTo G w X1' y.1 + weightedDegree G' w' y = weightedDegree G w y.1 := by
      rw [weightedDegree_induce_compl hw X1' y]; exact vertexWeightTo_add_compl G w X1' y.1
    have hy_le := weightedDegree_le_maxWeightedDegree G w y.1
    have hlt_r : vertexWeightTo G w X1' y.1 < r := by linarith
    rw [show inducedWeight G w X1'' = inducedWeight G w X1' + vertexWeightTo G w X1' y.1 from
      inducedWeight_insert hw y.2]
    dsimp only [B] at hr_eq ⊢; linarith
  let G'' := G.induce (X1'' : Set V)ᶜ
  let w'' : ↥(X1'' : Set V)ᶜ → ↥(X1'' : Set V)ᶜ → ℝ := fun a b ↦ w a b
  have hw'' : IsEdgeWeight G'' w'' := hw.induce _
  have hy_mem : y.1 ∈ Finset.univ \ X1' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩
  have hsdiff : Finset.univ \ X1'' = (Finset.univ \ X1').erase y.1 := by
    ext z; simp only [X1'', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_erase, true_and, not_or]
  have hcard'' : k ≤ Fintype.card ↥(X1'' : Set V)ᶜ := by
    rw [card_induce_compl X1'] at hcard'
    rw [card_induce_compl X1'', hsdiff, Finset.card_erase_of_mem hy_mem]; omega
  have hw''_lt : totalWeight G'' w'' < totalWeight G' w' - (maxWeightedDegree G w - r) := by
    rw [totalWeight_induce_compl, hsdiff, inducedWeight_erase hw hy_mem,
      ← weightedDegree_induce_compl hw X1' y, ← totalWeight_induce_compl]
    linarith
  have hw''_le : totalWeight G'' w'' ≤
      ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * totalWeight G w -
        ((4 * ((k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) + 1) / (2 * ((k : ℝ) + 1) ^ 2)) *
          maxWeightedDegree G w + ((k : ℝ) + 1) * r := by
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hcoef : (4 * ((k : ℝ) + 1) ^ 2 - 3 * ((k : ℝ) + 1) + 1) / (2 * ((k : ℝ) + 1) ^ 2) =
        (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) + 1 := by field_simp; ring
    rw [hcoef]; linarith
  have hΔ'' : maxWeightedDegree G'' w'' ≤ maxWeightedDegree G w :=
    maxWeightedDegree_induce_le hw (X1'' : Set V)ᶜ
  obtain ⟨Y, hY, hYbound⟩ := ih hw'' hcard''
  let X : Fin (k + 1) → Finset V :=
    Fin.cases X1'' (fun j ↦ (Y j).map (Function.Embedding.subtype _))
  refine ⟨X, hY.induce_compl hX1''_ne, fun i ↦ ?_⟩
  refine Fin.cases hX1''_lt.le (fun j ↦ ?_) i
  change inducedWeight G w ((Y j).map (Function.Embedding.subtype _)) ≤ B
  rw [← inducedWeight_induce_map G w (X1'' : Set V)ᶜ (Y j)]
  have hY_alg := (hYbound j).trans (kPartition_step_alg2 hk (maxWeightedDegree_nonneg hw)
    hrk hw''_le hΔ'')
  dsimp only [B]; exact hY_alg.trans_eq (by push_cast; ring)

private lemma judicious_kPartition_aux.{u} :
    ∀ {k : ℕ}, 2 ≤ k →
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ},
        IsEdgeWeight G w → k ≤ Fintype.card V →
          ∃ X : Fin k → Finset V,
            IsKPartition k X ∧
              ∀ i : Fin k, inducedWeight G w (X i) ≤
                totalWeight G w / (k : ℝ) ^ 2 +
                  ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro V _ G w hw hn
    obtain ⟨X, hX, _, hmax⟩ := judicious_bipartition hw hn
    refine ⟨X, hX, fun i ↦ ?_⟩
    have hcast :
        totalWeight G w / ((2 : ℕ) : ℝ) ^ 2 +
          (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w =
        totalWeight G w / 4 + maxWeightedDegree G w / 8 := by ring
    rw [hcast]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (le_max_left _ _).trans hmax
    · obtain rfl := Fin.eq_zero j; exact (le_max_right _ _).trans hmax
  | succ k hk ih =>
    intro V _ G w hw hcard
    classical
    obtain ⟨P₀, hmax₀⟩ := exists_isMaxKCut G w (by omega : 1 ≤ k + 1) hcard
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (k + 1) ↦ inducedWeight G w (P₀ i)) Finset.univ_nonempty
    let P : Fin (k + 1) → Finset V := P₀ ∘ Equiv.swap 0 i₀
    have hmax : IsMaxKCut G w (k + 1) P := isMaxKCut_comp_equiv hmax₀ (Equiv.swap 0 i₀)
    have hPmax : ∀ i : Fin (k + 1), inducedWeight G w (P i) ≤ inducedWeight G w (P 0) :=
      fun i ↦ by simpa [P] using hi₀ (Equiv.swap 0 i₀ i) (Finset.mem_univ _)
    let B : ℝ :=
      totalWeight G w / ((k + 1 : ℕ) : ℝ) ^ 2 +
        (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w
    by_cases hP0 : inducedWeight G w (P 0) ≤ B
    · exact ⟨P, hmax.isKPartition, fun i ↦ (hPmax i).trans hP0⟩
    · push Not at hP0
      have hB0 : 0 ≤ B := by
        dsimp only [B]
        have ht := totalWeight_nonneg hw; have hm := maxWeightedDegree_nonneg hw
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        positivity
      obtain ⟨S, hSP0, _, hSB, hSmin, x, hxS, _⟩ :=
        exists_minimal_inducedWeight_gt_of_nonneg hB0 hP0
      let X1' : Finset V := S.erase x
      have hX1'_ne : X1'.Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hxS]; omega
      let r : ℝ := B - inducedWeight G w X1'
      have hrx : r < vertexWeightTo G w S x := by
        have herase := inducedWeight_erase hw hxS; dsimp only [r, X1']; linarith
      have hrk : r ≤ maxWeightedDegree G w / ((k : ℝ) + 1) := by
        have hkm := hmax.k_mul_vertexWeightTo_le_weightedDegree hw (hSP0 hxS)
        have hdeg := weightedDegree_le_maxWeightedDegree G w x
        have hmono := vertexWeightTo_mono hw hSP0 x
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hk1_pos, mul_comm]
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at hkm
        have hkr_le : ((k : ℝ) + 1) * r ≤ ((k : ℝ) + 1) * vertexWeightTo G w (P 0) x :=
          mul_le_mul_of_nonneg_left (hrx.le.trans hmono) hk1_pos.le
        linarith
      have hcard' : k + 1 ≤ Fintype.card ↥(X1' : Set V)ᶜ :=
        kPartition_k1_step_card hmax.isKPartition hSP0 hxS
      have hbtw := kPartition_k1_step_between hw hmax hSP0 hxS
      let G' := G.induce (X1' : Set V)ᶜ
      let w' : ↥(X1' : Set V)ᶜ → ↥(X1' : Set V)ᶜ → ℝ := fun a b ↦ w a b
      have hw' : IsEdgeWeight G' w' := hw.induce _
      have hw'_le : totalWeight G' w' ≤
          ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * totalWeight G w -
            (k : ℝ) * (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1) ^ 2) * maxWeightedDegree G w +
            (k : ℝ) * r := by
        have htot := totalWeight_eq_induced_add_between hw X1'
        rw [totalWeight_induce_compl]
        have hB_eq : B = totalWeight G w / ((k : ℝ) + 1) ^ 2 +
            (k : ℝ) / (2 * ((k : ℝ) + 1) ^ 2) * maxWeightedDegree G w := by
          dsimp only [B]; push_cast; ring
        have hX1'_eq : inducedWeight G w X1' = B - r := by dsimp only [r]; ring
        have hbtw_r : 2 * (k : ℝ) * inducedWeight G w X1' + ((k : ℝ) + 1) * r ≤
            betweenWeight G w X1' (Finset.univ \ X1') := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
          nlinarith
        have hstep1 : inducedWeight G w (Finset.univ \ X1') ≤
            totalWeight G w - (2 * (k : ℝ) + 1) * inducedWeight G w X1' - ((k : ℝ) + 1) * r := by
          linarith
        rw [hB_eq] at hX1'_eq; rw [hX1'_eq] at hstep1
        refine hstep1.trans_eq ?_
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      by_cases hcase : maxWeightedDegree G' w' ≤ maxWeightedDegree G w - r
      · obtain ⟨Y, hY, hYbound⟩ := ih hw' (by omega : k ≤ Fintype.card ↥(X1' : Set V)ᶜ)
        let X : Fin (k + 1) → Finset V :=
          Fin.cases X1' (fun j ↦ (Y j).map (Function.Embedding.subtype _))
        refine ⟨X, hY.induce_compl hX1'_ne, fun i ↦ ?_⟩
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · change inducedWeight G w X1' ≤ B; exact hSmin x hxS
        · change inducedWeight G w ((Y j).map (Function.Embedding.subtype _)) ≤ B
          rw [← inducedWeight_induce_map G w (X1' : Set V)ᶜ (Y j)]
          have hY_alg := (hYbound j).trans (kPartition_step_alg1 hk hrk hw'_le hcase)
          dsimp only [B]; exact hY_alg.trans_eq (by push_cast; ring)
      · exact judicious_kPartition_case2 hw hk X1' r hrk hcard' hw'_le rfl (not_le.mp hcase)
          (fun hw'' hc'' ↦ ih hw'' hc'')

/-- Every finite edge-weighted graph `(G, w)` of order `n ≥ k ≥ 2` admits a $k$-partition
`(X 0, ..., X (k - 1))` such that every induced subgraph weight satisfies
`w(G[X i]) ≤ w(G) / k^2 + (k - 1) / (2 * k^2) * Δ_w(G)`. -/
theorem judicious_kPartition {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} (hk : 2 ≤ k) (hcard : k ≤ Fintype.card V) :
    ∃ X : Fin k → Finset V,
      IsKPartition k X ∧
        ∀ i : Fin k, inducedWeight G w (X i) ≤
          totalWeight G w / (k : ℝ) ^ 2 +
            ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w :=
  judicious_kPartition_aux hk hw hcard

/-- Tightness of `Papers.arxiv_2507_05827.judicious_kPartition` on complete graphs $K_{qk+1}$
($q \ge 1$) with unit edge weights: every $k$-partition has some part with induced weight at
least the bound, and a balanced $k$-partition satisfies the upper bound on all parts with
equality on `X 0`. -/
theorem kPartition_bound_tight_complete {V : Type*} [Fintype V] {k q : ℕ} (hk : 2 ≤ k)
    (hq : 1 ≤ q) (hcard : Fintype.card V = q * k + 1) :
    let G : SimpleGraph V := ⊤
    let w := WeightedGraph.simpleGraphWeight G
    (∀ X : Fin k → Finset V, IsKPartition k X →
      ∃ i : Fin k,
        totalWeight G w / (k : ℝ) ^ 2 +
          ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w ≤
            inducedWeight G w (X i)) ∧
    ∃ X : Fin k → Finset V,
      IsKPartition k X ∧
        (∀ i : Fin k, inducedWeight G w (X i) ≤
          totalWeight G w / (k : ℝ) ^ 2 +
            ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w) ∧
        ∃ i : Fin k, inducedWeight G w (X i) =
          totalWeight G w / (k : ℝ) ^ 2 +
            ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w := by
  classical
  intro G w
  have hkn : k ≤ Fintype.card V := by nlinarith
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hW : totalWeight G w = ((q : ℝ) * (k : ℝ) + 1) * ((q : ℝ) * (k : ℝ)) / 2 := by
    dsimp only [G, w]
    rw [totalWeight_top_simpleGraphWeight, hcard]
    push_cast
    ring
  have hΔ : maxWeightedDegree G w = (q : ℝ) * (k : ℝ) := by
    dsimp only [G, w]
    rw [maxWeightedDegree_top_simpleGraphWeight, hcard]
    push_cast
    ring
  have hB : totalWeight G w / (k : ℝ) ^ 2 +
      ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w =
      (q : ℝ) * ((q : ℝ) + 1) / 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [hW, hΔ]
    field_simp
    ring
  refine ⟨fun X hX ↦ ?_, ?_⟩
  · have hex : ∃ i : Fin k, q + 1 ≤ (X i).card := by
      by_contra! hlt
      have hle : ∑ i : Fin k, (X i).card ≤ ∑ _i : Fin k, q :=
        Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hlt i)
      rw [hX.sum_card, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm] at hle
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    rw [hB]
    dsimp only [G, w]
    rw [inducedWeight_top_simpleGraphWeight]
    have hir : (q : ℝ) + 1 ≤ ((X i).card : ℝ) := by exact_mod_cast hi
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  · obtain ⟨X, hX, hXcard⟩ := exists_isKPartition_partSize (V := V) (by omega) hkn
    have hdiv : Fintype.card V / k = q := by
      rw [hcard, add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k),
        Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : Fintype.card V % k = 1 := by
      rw [hcard, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hc0 : (X ⟨0, by omega⟩).card = q + 1 := by
      rw [hXcard ⟨0, by omega⟩, partSize_def, hdiv, hmod]
      simp
    refine ⟨X, hX, fun i ↦ ?_, ⟨⟨0, by omega⟩, ?_⟩⟩
    · rw [hB]
      dsimp only [G, w]
      rw [inducedWeight_top_simpleGraphWeight, hXcard i, partSize_def, hdiv, hmod]
      split_ifs
      · push_cast; ring_nf; rfl
      · nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    · rw [hB]
      dsimp only [G, w]
      rw [inducedWeight_top_simpleGraphWeight, hc0]
      push_cast
      ring

end GeneralKPartition

end Papers.arxiv_2507_05827
