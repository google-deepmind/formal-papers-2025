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

public import Papers.arxiv_2507_05827.CutAverage

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Judicious Tripartition Helpers and Structural Claims

This module provides induced-complement partition helpers and the six structural claims
(`tri_claim1`–`tri_claim5b`) used in the proof of the simultaneous judicious $3$-partition
theorem.

## Main declarations

- **Induced-complement and cut helpers**: `vertexWeightTo_induce_map`, `card_induce_compl`,
  `totalWeight_induce_compl`, `isMaxKCut_comp_equiv`, `isKPartition_three_of_induce`,
  `map_compl_disjoint`, `map_compl_union`, `maxWeightedDegree_pos_of_lt`,
  `sum_erase_vertexWeightTo`, `cast_sub_ge`, `one_sub_inv_nonneg`.
- **Tripartition claims**: `tri_claim1`, `tri_claim2`, `tri_claim3`,
  `tri_four_W_sub_three_theta_nonneg`, `tri_claim4`, `tri_claim5`, `tri_claim5b`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 3
proof of `\label{thm:max32}`, Claims `\label{cl:r}`, and `\label{cl:w(x1x2x3)-2}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

section Helpers

variable {V : Type*}

private def rot3 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Vertex-to-set weight in an induced subgraph `G.induce S` agrees with `vertexWeightTo` in `G`
on the subtype-mapped finset. -/
lemma vertexWeightTo_induce_map {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (S : Set V) (T : Finset S) (v : S) :
    vertexWeightTo (G.induce S) (fun x y : S ↦ w x y) T v =
      vertexWeightTo G w (T.map (Function.Embedding.subtype _)) v.1 := by
  rw [vertexWeightTo_eq_sum (hw.induce S), vertexWeightTo_eq_sum hw, Finset.sum_map]
  rfl

/-- Cardinality of the complement subtype `↥(S : Set V)ᶜ` equals `Fintype.card V - S.card`. -/
lemma card_induce_compl [Fintype V] (S : Finset V) [Fintype ↥(S : Set V)ᶜ] :
    Fintype.card ↥(S : Set V)ᶜ = Fintype.card V - S.card := by
  classical
  let e : ↥(S : Set V)ᶜ ≃ ↥(Finset.univ \ S) :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

/-- Total weight of `G.induce (S : Set V)ᶜ` equals `inducedWeight G w (Finset.univ \ S)`. -/
lemma totalWeight_induce_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (S : Finset V) [Fintype ↥(S : Set V)ᶜ] :
    totalWeight (G.induce (S : Set V)ᶜ) (fun x y : ↥(S : Set V)ᶜ ↦ w x y) =
      inducedWeight G w (Finset.univ \ S) := by
  rw [totalWeight_def, inducedWeight_induce_map]
  congr 1
  ext x
  simp

/-- Permuting parts of a maximum $k$-cut preserves `IsMaxKCut`. -/
lemma isMaxKCut_comp_equiv [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {k : ℕ}
    {X : Fin k → Finset V} (hmax : IsMaxKCut G w k X) (e : Fin k ≃ Fin k) :
    IsMaxKCut G w k (X ∘ e) := by
  rw [isMaxKCut_iff]
  exact ⟨hmax.isKPartition.comp_equiv e,
    fun Y hY ↦ (hmax.le hY).trans_eq (kCutWeight_comp_equiv G w X e).symm⟩

/-- Lifting a $2$-partition of `↥(S : Set V)ᶜ` alongside a nonempty `S` yields a $3$-partition
of `V`. -/
lemma isKPartition_three_of_induce [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) {Y : Fin 2 → Finset ↥(S : Set V)ᶜ} (hY : IsKPartition 2 Y) :
    IsKPartition 3 ![(Y 0).map (Function.Embedding.subtype _),
      (Y 1).map (Function.Embedding.subtype _), S] := by
  have hpart := (hY.induce_compl hS).comp_equiv rot3
  have hfun :
      (Fin.cases S (fun i : Fin 2 ↦ (Y i).map (Function.Embedding.subtype _))) ∘ rot3 =
        ![(Y 0).map (Function.Embedding.subtype _),
          (Y 1).map (Function.Embedding.subtype _), S] := by
    funext i; fin_cases i <;> rfl
  rwa [← hfun]

/-- Disjoint finsets in `↥(S : Set V)ᶜ` map to disjoint finsets in `V`. -/
lemma map_compl_disjoint {S : Finset V} {Y : Fin 2 → Finset ↥(S : Set V)ᶜ}
    (hdisj : Disjoint (Y 0) (Y 1)) :
    Disjoint ((Y 0).map (Function.Embedding.subtype _))
      ((Y 1).map (Function.Embedding.subtype _)) := by
  rw [Finset.disjoint_left]
  intro x h0 h1
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists] at h0 h1
  obtain ⟨a, ha, haY, rfl⟩ := h0
  obtain ⟨b, hb, hbY, heq⟩ := h1
  have hsub : (⟨b, hb⟩ : ↥(S : Set V)ᶜ) = ⟨a, ha⟩ := Subtype.ext heq
  exact Finset.disjoint_left.mp hdisj haY (hsub ▸ hbY)

/-- The images of the two parts of a $2$-partition of `↥(S : Set V)ᶜ` cover `Finset.univ \ S`. -/
lemma map_compl_union [Fintype V] [DecidableEq V] {S : Finset V}
    {Y : Fin 2 → Finset ↥(S : Set V)ᶜ} (hY : IsKPartition 2 Y) :
    ((Y 0).map (Function.Embedding.subtype _)) ∪
        ((Y 1).map (Function.Embedding.subtype _)) =
      Finset.univ \ S := by
  ext x
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨a, ha, _, rfl⟩ | ⟨a, ha, _, rfl⟩) <;> exact ha
  · obtain ⟨i, hi⟩ := hY.mem_exists ⟨x, hx⟩
    fin_cases i <;> [exact Or.inl ⟨x, hx, hi, rfl⟩; exact Or.inr ⟨x, hx, hi, rfl⟩]

/-- If some subset has induced weight strictly exceeding `(w(G) + Δ_w(G)) / 9`, then `Δ_w(G) > 0`.
-/
lemma maxWeightedDegree_pos_of_lt [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {X : Finset V}
    (hlt : totalWeight G w / 9 + maxWeightedDegree G w / 9 < inducedWeight G w X) :
    0 < maxWeightedDegree G w := by
  by_contra! hle
  have hΔ0 : maxWeightedDegree G w = 0 := le_antisymm hle (maxWeightedDegree_nonneg hw)
  have h2W : 2 * totalWeight G w ≤ (Fintype.card V : ℝ) * maxWeightedDegree G w := by
    rw [two_mul_totalWeight_eq_sum_weightedDegree]
    simpa using sum_weightedDegree_le_card_mul_maxWeightedDegree G w Finset.univ
  rw [hΔ0, mul_zero] at h2W
  have hind : inducedWeight G w X ≤ totalWeight G w := inducedWeight_le_totalWeight hw X
  linarith

/-- Sum of `vertexWeightTo G w S` over `S.erase x` equals `2 * w(G[S \ {x}]) + w_{S \ {x}}(x)`.
-/
lemma sum_erase_vertexWeightTo [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {S : Finset V} {x : V} (hx : x ∈ S) :
    ∑ y ∈ S.erase x, vertexWeightTo G w S y =
      2 * inducedWeight G w (S.erase x) + vertexWeightTo G w (S.erase x) x := by
  have hsum_ins : ∑ y ∈ insert x (S.erase x), vertexWeightTo G w S y =
      vertexWeightTo G w S x + ∑ y ∈ S.erase x, vertexWeightTo G w S y :=
    Finset.sum_insert (Finset.notMem_erase x S)
  rw [Finset.insert_erase hx, ← two_mul_inducedWeight_eq] at hsum_ins
  have heq : inducedWeight G w S =
      inducedWeight G w (S.erase x) + vertexWeightTo G w (S.erase x) x := by
    rw [inducedWeight_erase hw hx, vertexWeightTo_erase_self]; ring
  have hself : vertexWeightTo G w S x = vertexWeightTo G w (S.erase x) x :=
    (vertexWeightTo_erase_self G w S x).symm
  linarith

/-- Real-cast lower bound `(k : ℝ) ≤ (a : ℝ) - (b : ℝ)` from `0 < k ≤ a - b` in `ℕ`. -/
lemma cast_sub_ge (a b k : ℕ) (_hkpos : 0 < k) (hk : k ≤ a - b) :
    (k : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
  have h1 : k + b ≤ a := by omega
  have h2 : (k : ℝ) + (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  linarith

/-- Nonnegativity of `1 - 1 / x` for `1 ≤ x`. -/
lemma one_sub_inv_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ 1 - 1 / x := by
  rw [sub_nonneg, div_le_one (by linarith)]
  exact hx

end Helpers

section Claims

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bounds on the residual induced weight `r` and normalized parameter `c = 9 * r / Δ_w(G)` after
removing a vertex `x` from a minimal overweight subset `X3star ⊆ X 2`. -/
lemma tri_claim1 {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {X : Fin 3 → Finset V} (hmax : IsMaxKCut G w 3 X) {X3star : Finset V}
    (hsub : X3star ⊆ X 2) {x : V} (hx : x ∈ X3star)
    (hgt : totalWeight G w / 9 + maxWeightedDegree G w / 9 < inducedWeight G w X3star)
    (hmin : inducedWeight G w (X3star.erase x) ≤
      totalWeight G w / 9 + maxWeightedDegree G w / 9)
    (hΔ : 0 < maxWeightedDegree G w) :
    let X3' := X3star.erase x
    let r := totalWeight G w / 9 + maxWeightedDegree G w / 9 - inducedWeight G w X3'
    let c := 9 * r / maxWeightedDegree G w
    0 ≤ r ∧ r < vertexWeightTo G w X3' x ∧
      vertexWeightTo G w X3' x ≤ maxWeightedDegree G w / 3 ∧
      0 ≤ c ∧ c < 3 ∧ r = c / 9 * maxWeightedDegree G w := by
  intro X3' r c
  have herase : inducedWeight G w X3' = inducedWeight G w X3star - vertexWeightTo G w X3star x :=
    inducedWeight_erase hw hx
  have hself : vertexWeightTo G w X3' x = vertexWeightTo G w X3star x :=
    vertexWeightTo_erase_self G w X3star x
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hrx : r < vertexWeightTo G w X3' x := by dsimp only [r]; linarith
  have hxdeg : vertexWeightTo G w X3' x ≤ maxWeightedDegree G w / 3 := by
    have h1 : vertexWeightTo G w X3' x ≤ vertexWeightTo G w (X 2) x :=
      vertexWeightTo_mono hw ((Finset.erase_subset x X3star).trans hsub) x
    have h2 : 3 * vertexWeightTo G w (X 2) x ≤ weightedDegree G w x := by
      simpa using hmax.k_mul_vertexWeightTo_le_weightedDegree hw (hsub hx)
    have h3 : weightedDegree G w x ≤ maxWeightedDegree G w :=
      weightedDegree_le_maxWeightedDegree G w x
    linarith
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hc3 : c < 3 := by dsimp only [c]; rw [div_lt_iff₀ hΔ]; linarith
  have hrc : r = c / 9 * maxWeightedDegree G w := by dsimp only [c]; field_simp
  exact ⟨hr0, hrx, hxdeg, hc0, hc3, hrc⟩

/-- Lower bound `3 * (w_{X3'}(x) - r) ≤ θ` and nonnegativity `0 ≤ θ` for the boundary-cut
excess `θ` of `X3' = X3star.erase x`. -/
lemma tri_claim2 {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {X : Fin 3 → Finset V} (hmax : IsMaxKCut G w 3 X) {X3star : Finset V}
    (hsub : X3star ⊆ X 2) {x : V} (hx : x ∈ X3star)
    (hrx : totalWeight G w / 9 + maxWeightedDegree G w / 9 -
      inducedWeight G w (X3star.erase x) < vertexWeightTo G w (X3star.erase x) x) :
    let X3' := X3star.erase x
    let r := totalWeight G w / 9 + maxWeightedDegree G w / 9 - inducedWeight G w X3'
    let θ := betweenWeight G w X3' (Finset.univ \ X3') -
      (4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r)
    3 * (vertexWeightTo G w X3' x - r) ≤ θ ∧ 0 ≤ θ := by
  intro X3' r θ
  have hX3'sub : X3' ⊆ X3star := Finset.erase_subset x X3star
  have hx2 : x ∈ X 2 := hsub hx
  have h02 : Disjoint (X 0) (X 2) := hmax.isKPartition.disjoint (by decide)
  have h12 : Disjoint (X 1) (X 2) := hmax.isKPartition.disjoint (by decide)
  have h01 : Disjoint (X 0) (X 1) := hmax.isKPartition.disjoint (by decide)
  have hsub_compl : X 0 ∪ X 1 ∪ {x} ⊆ Finset.univ \ X3' := by
    intro y hy
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ y, fun hy3 ↦ ?_⟩
    have hy2 : y ∈ X 2 := hsub (hX3'sub hy3)
    rcases Finset.mem_union.mp hy with hy01 | hyx
    · rcases Finset.mem_union.mp hy01 with hy0 | hy1
      · exact Finset.disjoint_left.mp h02 hy0 hy2
      · exact Finset.disjoint_left.mp h12 hy1 hy2
    · rw [Finset.mem_singleton] at hyx
      subst hyx
      exact Finset.notMem_erase y X3star hy3
  have hdisj01x : Disjoint (X 0 ∪ X 1) {x} :=
    Finset.disjoint_singleton_right.mpr
      (by simp [Finset.disjoint_right.mp h02 hx2, Finset.disjoint_right.mp h12 hx2])
  have hbtw_lb : betweenWeight G w X3' (X 0) + betweenWeight G w X3' (X 1) +
      vertexWeightTo G w X3' x ≤ betweenWeight G w X3' (Finset.univ \ X3') := by
    calc betweenWeight G w X3' (X 0) + betweenWeight G w X3' (X 1) + vertexWeightTo G w X3' x
        = betweenWeight G w X3' (X 0 ∪ X 1 ∪ {x}) := by
            rw [betweenWeight_union_of_disjoint_right G w X3' hdisj01x,
              betweenWeight_union_of_disjoint_right G w X3' h01, betweenWeight_singleton_right hw]
      _ ≤ betweenWeight G w X3' (Finset.univ \ X3') :=
            betweenWeight_mono_right hw X3' hsub_compl
  have hbtw01 : 2 * (2 * inducedWeight G w X3' + vertexWeightTo G w X3' x) ≤
      betweenWeight G w X3' (X 0) + betweenWeight G w X3' (X 1) := by
    calc 2 * (2 * inducedWeight G w X3' + vertexWeightTo G w X3' x)
        = ∑ y ∈ X3', (2 * vertexWeightTo G w X3star y) := by
            rw [← Finset.mul_sum, sum_erase_vertexWeightTo hw hx]
      _ ≤ ∑ y ∈ X3', (vertexWeightTo G w (X 0) y + vertexWeightTo G w (X 1) y) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hy2 : y ∈ X 2 := hsub (hX3'sub hy)
            have hle : vertexWeightTo G w X3star y ≤ vertexWeightTo G w (X 2) y :=
              vertexWeightTo_mono hw hsub y
            linarith [hmax.vertexWeightTo_le hw hy2 0, hmax.vertexWeightTo_le hw hy2 1]
      _ = betweenWeight G w X3' (X 0) + betweenWeight G w X3' (X 1) := by
            rw [Finset.sum_add_distrib, betweenWeight_def, betweenWeight_def]
  have hrx' : r < vertexWeightTo G w X3' x := hrx
  have hθ_lb : 3 * (vertexWeightTo G w X3' x - r) ≤ θ := by
    dsimp only [θ, r] at *; linarith
  exact ⟨hθ_lb, by linarith⟩

/-- Second lower bound on `θ / 2 * (1 - 1 / (n - n3))` when `2 ≤ X3'.card`. -/
lemma tri_claim3 {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {X3star : Finset V} {x : V} (hx : x ∈ X3star)
    (hxmax : ∀ y ∈ X3star, vertexWeightTo G w X3star y ≤ vertexWeightTo G w X3star x)
    (hn3 : 2 ≤ (X3star.erase x).card) (hm3 : 3 ≤ Fintype.card V - (X3star.erase x).card)
    (hΔ : 0 < maxWeightedDegree G w)
    (hθ_lb : 3 * (vertexWeightTo G w (X3star.erase x) x -
      (totalWeight G w / 9 + maxWeightedDegree G w / 9 -
        inducedWeight G w (X3star.erase x))) ≤
      betweenWeight G w (X3star.erase x) (Finset.univ \ (X3star.erase x)) -
        (4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 -
          (totalWeight G w / 9 + maxWeightedDegree G w / 9 -
            inducedWeight G w (X3star.erase x)))) :
    let X3' := X3star.erase x
    let n : ℝ := Fintype.card V
    let n3 : ℝ := X3'.card
    let r := totalWeight G w / 9 + maxWeightedDegree G w / 9 - inducedWeight G w X3'
    let c := 9 * r / maxWeightedDegree G w
    let θ := betweenWeight G w X3' (Finset.univ \ X3') -
      (4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r)
    (n - n3 - 1) / (3 * (n - n3) * (n3 - 1)) * totalWeight G w +
        (2 - c * (n3 + 1)) * (n - n3 - 1) / (6 * (n - n3) * (n3 - 1)) *
          maxWeightedDegree G w ≤
      θ / 2 * (1 - 1 / (n - n3)) := by
  intro X3' n n3 r c θ
  change 3 * (vertexWeightTo G w X3' x - r) ≤ θ at hθ_lb
  have hn3_pos : (0 : ℝ) < n3 - 1 := by
    have h : (2 : ℝ) ≤ (X3'.card : ℝ) := by exact_mod_cast hn3
    change (2 : ℝ) ≤ n3 at h; linarith
  have hm_ge3 : (3 : ℝ) ≤ n - n3 := cast_sub_ge (Fintype.card V) X3'.card 3 (by omega) hm3
  have h2ind : 2 * inducedWeight G w X3' ≤ (n3 - 1) * vertexWeightTo G w X3' x := by
    have hsum : 2 * inducedWeight G w X3star ≤ (X3star.card : ℝ) * vertexWeightTo G w X3' x := by
      rw [two_mul_inducedWeight_eq]
      calc ∑ y ∈ X3star, vertexWeightTo G w X3star y
          ≤ ∑ _y ∈ X3star, vertexWeightTo G w X3star x := Finset.sum_le_sum fun y hy ↦ hxmax y hy
        _ = (X3star.card : ℝ) * vertexWeightTo G w X3' x := by
            rw [Finset.sum_const, nsmul_eq_mul, vertexWeightTo_erase_self]
    have hcard : (X3star.card : ℝ) = n3 + 1 := by
      change (X3star.card : ℝ) = (X3'.card : ℝ) + 1
      exact_mod_cast (Finset.card_erase_add_one hx).symm
    have hind_eq : inducedWeight G w X3star = inducedWeight G w X3' + vertexWeightTo G w X3' x := by
      rw [inducedWeight_erase hw hx, vertexWeightTo_erase_self]; ring
    rw [hcard, hind_eq] at hsum; linarith
  have hmul_θ : 2 / 3 * totalWeight G w + (2 - c * (n3 + 1)) / 3 * maxWeightedDegree G w ≤
      (n3 - 1) * θ := by
    have h1 : 3 * (n3 - 1) * vertexWeightTo G w X3' x - 3 * (n3 - 1) * r ≤ (n3 - 1) * θ := by
      nlinarith [hn3_pos, hθ_lb]
    have hind : inducedWeight G w X3' = totalWeight G w / 9 + maxWeightedDegree G w / 9 - r := by
      dsimp only [r]; ring
    have hrc : r = c / 9 * maxWeightedDegree G w := by dsimp only [c]; field_simp
    have h3 : 6 * inducedWeight G w X3' - 3 * (n3 - 1) * r =
        2 / 3 * totalWeight G w + (2 - c * (n3 + 1)) / 3 * maxWeightedDegree G w := by
      rw [hind, hrc]; ring
    linarith
  have hdiv : (2 / 3 * totalWeight G w + (2 - c * (n3 + 1)) / 3 * maxWeightedDegree G w) /
      (n3 - 1) ≤ θ := (div_le_iff₀ hn3_pos).mpr (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hdiv (div_nonneg (by linarith) (by linarith) :
    0 ≤ (n - n3 - 1) / (2 * (n - n3)))
  have hlhs : (n - n3 - 1) / (2 * (n - n3)) *
      ((2 / 3 * totalWeight G w + (2 - c * (n3 + 1)) / 3 * maxWeightedDegree G w) / (n3 - 1)) =
      (n - n3 - 1) / (3 * (n - n3) * (n3 - 1)) * totalWeight G w +
        (2 - c * (n3 + 1)) * (n - n3 - 1) / (6 * (n - n3) * (n3 - 1)) *
          maxWeightedDegree G w := by
    field_simp; ring
  have hrhs : (n - n3 - 1) / (2 * (n - n3)) * θ = θ / 2 * (1 - 1 / (n - n3)) := by field_simp
  linarith

/-- Nonnegativity of `4 * w(G) - 3 * θ` from nonnegativity of the induced weight on `V \ X3'`. -/
lemma tri_four_W_sub_three_theta_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (X3' : Finset V) (r θ : ℝ)
    (hr_le : r ≤ maxWeightedDegree G w / 3)
    (hG' : inducedWeight G w (Finset.univ \ X3') =
      4 * totalWeight G w / 9 - 5 * maxWeightedDegree G w / 9 + 2 * r - θ) :
    0 ≤ 4 * totalWeight G w - 3 * θ := by
  have hnonneg : 0 ≤ inducedWeight G w (Finset.univ \ X3') := inducedWeight_nonneg hw _
  have hΔW : maxWeightedDegree G w ≤ totalWeight G w := maxWeightedDegree_le_totalWeight hw
  have hW0 : 0 ≤ totalWeight G w := totalWeight_nonneg hw
  linarith

/-- Degree-sum upper bounds on `2 * w(G) + 3 * θ` and `4 * w(G) - 3 * θ`. -/
lemma tri_claim4 {G : SimpleGraph V} {w : V → V → ℝ}
    (X3' : Finset V) (r c θ : ℝ)
    (hrc : r = c / 9 * maxWeightedDegree G w)
    (hind : inducedWeight G w X3' =
      totalWeight G w / 9 + maxWeightedDegree G w / 9 - r)
    (hbtw : betweenWeight G w X3' (Finset.univ \ X3') =
      4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r + θ) :
    2 * totalWeight G w + 3 * θ ≤
        (3 * (X3'.card : ℝ) - 2 + c) * maxWeightedDegree G w ∧
      4 * totalWeight G w - 3 * θ ≤
        (3 * ((Fintype.card V : ℝ) - (X3'.card : ℝ)) + 2 - c) * maxWeightedDegree G w := by
  have hsum1 := sum_weightedDegree_le_card_mul_maxWeightedDegree G w X3'
  have heq1 := sum_weightedDegree_eq_between_add_two_mul_induced G w X3'
  have hcl1 : 2 * totalWeight G w + 3 * θ ≤
      (3 * (X3'.card : ℝ) - 2 + c) * maxWeightedDegree G w := by
    rw [heq1, hbtw, hind, hrc] at hsum1; linarith
  have hsum2 := sum_weightedDegree_le_card_mul_maxWeightedDegree G w (Finset.univ \ X3')
  have hcard2 : ((Finset.univ \ X3').card : ℝ) = (Fintype.card V : ℝ) - (X3'.card : ℝ) := by
    have hle : X3'.card ≤ Fintype.card V := by simpa using Finset.card_le_univ X3'
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X3'), Finset.card_univ, Nat.cast_sub hle]
  have htot : ∑ v ∈ Finset.univ \ X3', weightedDegree G w v +
      ∑ v ∈ X3', weightedDegree G w v = 2 * totalWeight G w := by
    rw [Finset.sum_sdiff (Finset.subset_univ X3'), ← two_mul_totalWeight_eq_sum_weightedDegree]
  rw [hcard2] at hsum2
  rw [heq1, hbtw, hind, hrc] at htot
  exact ⟨hcl1, by linarith⟩

private lemma tri_claim5_identity (W Δ c θ n n3 t : ℝ) (hn : n ≠ 0) (hmt : n - n3 - t ≠ 0) :
    (1 / 2 + 1 / (2 * (n - n3 - t))) * (4 * W / 9 - 5 * Δ / 9 + 2 * (c / 9 * Δ) - θ) +
        (4 * W / 9 + 4 * Δ / 9 - c / 9 * Δ + θ) - (2 * W / 3 + 2 * W / (3 * n)) =
      (3 * (n - n3 - t) - 5 + 2 * c) / (18 * (n - n3 - t)) * Δ -
        (4 * n - 6 * n3 - 6 * t) / (9 * n * (n - n3 - t)) * W +
        θ / 2 * (1 - 1 / (n - n3 - t)) := by
  field_simp; ring

/-- Cut-excess lower bounds for extending `X3'` by a maximum $2$-cut `Y` of `G - X3'`. -/
lemma tri_claim5 {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (X3' : Finset V) (hm3 : 3 ≤ Fintype.card V - X3'.card)
    {Y : Fin 2 → Finset ↥(X3' : Set V)ᶜ}
    (hYmax : IsMaxKCut (G.induce (X3' : Set V)ᶜ) (fun x y : ↥(X3' : Set V)ᶜ ↦ w x y) 2 Y)
    (r c θ : ℝ) (hrc : r = c / 9 * maxWeightedDegree G w)
    (hind : inducedWeight G w X3' =
      totalWeight G w / 9 + maxWeightedDegree G w / 9 - r)
    (hbtw : betweenWeight G w X3' (Finset.univ \ X3') =
      4 * totalWeight G w / 9 + 4 * maxWeightedDegree G w / 9 - r + θ) :
    let X1' := (Y 0).map (Function.Embedding.subtype _)
    let X2' := (Y 1).map (Function.Embedding.subtype _)
    let n : ℝ := Fintype.card V
    let n3 : ℝ := X3'.card
    let t' : ℝ := if Even (Fintype.card V - X3'.card) then 1 else 0
    let diff := kCutWeight G w ![X1', X2', X3'] -
      (2 * totalWeight G w / 3 + avgWeightedDegree G w / 3)
    ((3 * (n - n3 - t') - 5 + 2 * c) / (18 * (n - n3 - t')) * maxWeightedDegree G w -
        (4 * n - 6 * n3 - 6 * t') / (9 * n * (n - n3 - t')) * totalWeight G w +
        θ / 2 * (1 - 1 / (n - n3 - t')) ≤ diff) ∧
      ((3 * (n - n3) - 5 + 2 * c) / (18 * (n - n3)) * maxWeightedDegree G w -
        (4 * n - 6 * n3) / (9 * n * (n - n3)) * totalWeight G w +
        θ / 2 * (1 - 1 / (n - n3)) ≤ diff) := by
  intro X1' X2' n n3 t' diff
  let S' : Set V := (X3' : Set V)ᶜ
  let G' := G.induce S'
  let w' : S' → S' → ℝ := fun x y ↦ w x y
  have hcardS' : Fintype.card S' = Fintype.card V - X3'.card := card_induce_compl X3'
  have hcard_cast : (Fintype.card S' : ℝ) = n - n3 := by
    have hle : X3'.card ≤ Fintype.card V := by simpa using Finset.card_le_univ X3'
    rw [hcardS', Nat.cast_sub hle]
  have hn_pos : (0 : ℝ) < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ); exact_mod_cast (by omega : 0 < Fintype.card V)
  have hm_ge3 : (3 : ℝ) ≤ n - n3 := by
    rw [← hcard_cast]
    exact_mod_cast (by omega : 3 ≤ Fintype.card S')
  have ht0 : 0 ≤ t' := by dsimp only [t']; split_ifs <;> norm_num
  have ht1 : t' ≤ 1 := by dsimp only [t']; split_ifs <;> norm_num
  have hmt_pos : 0 < n - n3 - t' := by linarith
  have hW' : totalWeight G' w' =
      4 * totalWeight G w / 9 - 5 * maxWeightedDegree G w / 9 + 2 * r - θ := by
    rw [totalWeight_induce_compl G w X3']
    have htot := totalWeight_eq_induced_add_between hw X3'
    linarith
  have hW'_nonneg : 0 ≤ totalWeight G' w' := totalWeight_nonneg (hw.induce S')
  have hsplit : kCutWeight G w ![X1', X2', X3'] =
      betweenWeight G w X3' (Finset.univ \ X3') + kCutWeight G' w' Y := by
    have hfun : (Fin.cases X3' (fun i : Fin 2 ↦ (Y i).map (Function.Embedding.subtype _))) ∘
        rot3 = ![X1', X2', X3'] := by funext i; fin_cases i <;> rfl
    rw [← hfun, kCutWeight_comp_equiv, kCutWeight_induce_split hw X3' hYmax.isKPartition]
  have hmax2 := hYmax.bipartition_cutWeight_ge (hw.induce S') (by omega : 2 ≤ Fintype.card S')
  have havg : avgWeightedDegree G w = 2 * totalWeight G w / n := avgWeightedDegree_def G w
  have hbnd_t : (1 / 2 + 1 / (2 * (n - n3 - t'))) * totalWeight G' w' ≤ kCutWeight G' w' Y := by
    dsimp only [t']; rw [← hcardS', ← hcard_cast]; exact hmax2
  have hbnd_0 : (1 / 2 + 1 / (2 * (n - n3))) * totalWeight G' w' ≤
      (1 / 2 + 1 / (2 * (n - n3 - t'))) * totalWeight G' w' := by
    refine mul_le_mul_of_nonneg_right ?_ hW'_nonneg
    exact add_le_add_right
      (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)) _
  have hid_t := tri_claim5_identity (totalWeight G w) (maxWeightedDegree G w) c θ n n3 t'
    hn_pos.ne' hmt_pos.ne'
  have hid_0 := tri_claim5_identity (totalWeight G w) (maxWeightedDegree G w) c θ n n3 0
    hn_pos.ne' (by linarith)
  simp only [sub_zero, mul_zero] at hid_0
  have hdiv3 : 2 * totalWeight G w / n / 3 = 2 * totalWeight G w / (3 * n) := by ring
  constructor
  · dsimp only [diff]
    rw [hsplit, havg, hdiv3, ← hid_t, ← hrc, ← hW', ← hbtw]
    linarith
  · dsimp only [diff]
    rw [hsplit, havg, hdiv3, ← hid_0, ← hrc, ← hW', ← hbtw]
    linarith

/-- Combined cut-excess lower bound incorporating the `θ` bound when `2 ≤ n3`. -/
lemma tri_claim5b (W Δ c θ diff : ℝ) (n n3 : ℕ) (hn3 : 2 ≤ n3) (hm3 : 3 ≤ n - n3)
    (hLB : (3 * ((n : ℝ) - (n3 : ℝ)) - 5 + 2 * c) / (18 * ((n : ℝ) - (n3 : ℝ))) * Δ -
        (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * ((n : ℝ) - (n3 : ℝ))) * W +
        θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ))) ≤ diff)
    (hθ2 : ((n : ℝ) - (n3 : ℝ) - 1) / (3 * ((n : ℝ) - (n3 : ℝ)) * ((n3 : ℝ) - 1)) * W +
        (2 - c * ((n3 : ℝ) + 1)) * ((n : ℝ) - (n3 : ℝ) - 1) /
          (6 * ((n : ℝ) - (n3 : ℝ)) * ((n3 : ℝ) - 1)) * Δ ≤
      θ / 2 * (1 - 1 / ((n : ℝ) - (n3 : ℝ)))) :
    let i : ℤ := (n : ℤ) - 3 * (n3 : ℤ)
    let m : ℝ := (n : ℝ) - (n3 : ℝ)
    (1 - c) * (3 * (m - 1) * ((n3 : ℝ) + 1) - 2 * ((n3 : ℝ) - 1)) /
        (18 * m * ((n3 : ℝ) - 1)) * Δ +
      (12 * (n3 : ℝ) ^ 2 + (11 * (i : ℝ) - 3) * (n3 : ℝ) +
        3 * (i : ℝ) ^ 2 + (i : ℝ)) / (9 * (n : ℝ) * m * ((n3 : ℝ) - 1)) * W ≤ diff := by
  intro i m
  have hm_ne : m ≠ 0 := by
    have := cast_sub_ge n n3 3 (by omega) hm3
    change (3 : ℝ) ≤ m at this
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    linarith
  have hn3_ne : (n3 : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n3 : ℝ) := by exact_mod_cast hn3
    linarith
  have hi_eq : (n : ℝ) = 3 * (n3 : ℝ) + (i : ℝ) := by
    dsimp only [i]
    exact_mod_cast (by omega : (n : ℤ) = 3 * (n3 : ℤ) + ((n : ℤ) - 3 * (n3 : ℤ)))
  have hid : (3 * m - 5 + 2 * c) / (18 * m) * Δ -
      (4 * (n : ℝ) - 6 * (n3 : ℝ)) / (9 * (n : ℝ) * m) * W +
      ((m - 1) / (3 * m * ((n3 : ℝ) - 1)) * W +
        (2 - c * ((n3 : ℝ) + 1)) * (m - 1) / (6 * m * ((n3 : ℝ) - 1)) * Δ) =
      (1 - c) * (3 * (m - 1) * ((n3 : ℝ) + 1) - 2 * ((n3 : ℝ) - 1)) /
          (18 * m * ((n3 : ℝ) - 1)) * Δ +
        (12 * (n3 : ℝ) ^ 2 + (11 * (i : ℝ) - 3) * (n3 : ℝ) +
          3 * (i : ℝ) ^ 2 + (i : ℝ)) / (9 * (n : ℝ) * m * ((n3 : ℝ) - 1)) * W := by
    dsimp only [m]; field_simp; rw [hi_eq]; ring
  linarith

end Claims

end Papers.arxiv_2507_05827
