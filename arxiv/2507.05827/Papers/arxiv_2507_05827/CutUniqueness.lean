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
# Tightness and Uniqueness for the General $k$-Cut Lower Bound

This module establishes the tightness and uniqueness characterization for the general $k$-cut
lower bound `kCutLowerBound`: for any edge-weighted graph `(G, w)` of order `n ≥ k ≥ 2` with
positive total edge weight, every $k$-partition has cut weight at most `kCutLowerBound` if and
only if `n % k = k / 2` or `n % k = (k + 1) / 2`, `G = ⊤` is the complete graph, and `w` is a
positive constant on all pairs of distinct vertices.

## Main declarations

- `kCutWeight_balanced_top_const`: exact cut weight of a balanced $k$-partition on
  `(⊤ : SimpleGraph V)` with uniform edge weight `constCompleteWeight c`.
- `forall_kCutWeight_top_const_le_lowerBound_iff`: characterization of when every $k$-partition of
  uniformly weighted `⊤` has cut weight at most `kCutLowerBound`.
- `kCutLowerBound_top_const_tight_iff`: tightness characterization for maximum $k$-cuts on
  uniformly weighted `⊤`.
- `kCutLowerBound_complete_tight_iff`: tightness characterization for maximum $k$-cuts on the
  unweighted complete graph `⊤`.
- `kCut_tight_iff_complete_const`: full tightness and uniqueness characterization for general
  edge-weighted graphs `(G, w)`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 5, tightness and uniqueness
characterization in `\label{thm:kkkk}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### Tightness and Uniqueness for the General $k$-Cut Lower Bound -/

section TightnessAndUniqueness

variable {V : Type*}

private lemma kCutWeight_top_const_eq [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight (⊤ : SimpleGraph V) w) {c : ℝ} (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c)
    {k : ℕ} {X : Fin k → Finset V} (hX : IsKPartition k X) :
    kCutWeight (⊤ : SimpleGraph V) w X =
      (c / 2) * ((Fintype.card V : ℝ) ^ 2 - ∑ i : Fin k, ((X i).card : ℝ) ^ 2) := by
  rw [kCutWeight_eq_totalWeight_sub_sum_inducedWeight (⊤ : SimpleGraph V) w hX,
    totalWeight_eq_top_const hw hc,
    Finset.sum_congr rfl fun i _ ↦ inducedWeight_eq_top_const hw hc (X i), ← Finset.mul_sum,
    Finset.sum_congr rfl (g := fun i ↦ (1 / 2 : ℝ) * (((X i).card : ℝ) ^ 2 - ((X i).card : ℝ)))
      fun i _ ↦ by ring,
    ← Finset.mul_sum, Finset.sum_sub_distrib,
    show ∑ i : Fin k, ((X i).card : ℝ) = Fintype.card V by exact_mod_cast hX.sum_card]
  ring

private lemma kCutWeight_balanced_top_const_of_eq [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight (⊤ : SimpleGraph V) w) {c : ℝ} (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) {X : Fin k → Finset V}
    (hX : IsKPartition k X) (hcard : ∀ i, (X i).card = partSize k (Fintype.card V) i) :
    kCutWeight (⊤ : SimpleGraph V) w X =
      (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) /
          ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        totalWeight (⊤ : SimpleGraph V) w := by
  have hden_pos := den_pos hk2 (hk2.trans hkn)
  have hsq : ∑ i : Fin k, ((X i).card : ℝ) ^ 2 =
      ((Fintype.card V % k : ℕ) : ℝ) * (((Fintype.card V / k : ℕ) : ℝ) + 1) ^ 2 +
        ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ)) * ((Fintype.card V / k : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hcard i]]; exact sum_sq_partSize (by omega) _
  have hn_eq : (Fintype.card V : ℝ) =
      (k : ℝ) * ((Fintype.card V / k : ℕ) : ℝ) + ((Fintype.card V % k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (Fintype.card V) k).symm
  rw [kCutWeight_top_const_eq hw hc hX, totalWeight_eq_top_const hw hc, hsq]
  apply mul_left_cancel₀ hden_pos.ne'
  have hrhs : ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
      ((((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) /
          ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        (c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2))) =
      ((((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ)))) *
        (c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2)) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
  rw [hrhs, hn_eq]; ring

/-- Every balanced $k$-partition of `(⊤ : SimpleGraph V)` with uniform edge weight
`constCompleteWeight c` (`0 ≤ c`) achieves exact cut weight equal to the balanced complete-graph
cut ratio times `totalWeight`. -/
theorem kCutWeight_balanced_top_const [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V) {c : ℝ} (hc : 0 ≤ c) {X : Fin k → Finset V}
    (hX : IsKPartition k X) (hcard : ∀ i, (X i).card = partSize k (Fintype.card V) i) :
    kCutWeight (⊤ : SimpleGraph V) (constCompleteWeight c) X =
      (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) /
          ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        totalWeight (⊤ : SimpleGraph V) (constCompleteWeight c) :=
  kCutWeight_balanced_top_const_of_eq (isEdgeWeight_top_constCompleteWeight hc)
    (fun _ _ h ↦ constCompleteWeight_of_ne c h) hk2 hkn hX hcard

private lemma kCutWeight_top_const_le_balanced [Fintype V] {w : V → V → ℝ}
    (hw : IsEdgeWeight (⊤ : SimpleGraph V) w) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ⦃u v : V⦄, u ≠ v → w u v = c) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V) {X : Fin k → Finset V} (hX : IsKPartition k X) :
    kCutWeight (⊤ : SimpleGraph V) w X ≤
      (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) /
          ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        totalWeight (⊤ : SimpleGraph V) w := by
  let q : ℕ := Fintype.card V / k
  have hsum_sq_ge : ((Fintype.card V % k : ℕ) : ℝ) * ((q : ℝ) + 1) ^ 2 +
      ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ)) * (q : ℝ) ^ 2 ≤
      ∑ i : Fin k, ((X i).card : ℝ) ^ 2 := by
    have hterm : ∀ i : Fin k,
        (2 * (q : ℝ) + 1) * ((X i).card : ℝ) - (q : ℝ) * ((q : ℝ) + 1) ≤
          ((X i).card : ℝ) ^ 2 := fun i ↦ by
      have hint : (0 : ℤ) ≤
          (((X i).card : ℤ) - (q : ℤ)) * (((X i).card : ℤ) - ((q : ℤ) + 1)) := by
        rcases le_or_gt ((X i).card : ℤ) (q : ℤ) with _ | _
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      linarith [show (0 : ℝ) ≤ (((X i).card : ℝ) - (q : ℝ)) * (((X i).card : ℝ) - ((q : ℝ) + 1))
        from by exact_mod_cast hint]
    have hsum_ineq :
        ∑ i : Fin k, ((2 * (q : ℝ) + 1) * ((X i).card : ℝ) - (q : ℝ) * ((q : ℝ) + 1)) ≤
          ∑ i : Fin k, ((X i).card : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    have hsum_c : ∑ i : Fin k, ((X i).card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hX.sum_card
    have hn_eq : (Fintype.card V : ℝ) = (k : ℝ) * (q : ℝ) + ((Fintype.card V % k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (Fintype.card V) k).symm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hn_eq] at hsum_ineq
    linarith
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_isKPartition_partSize (V := V) (by omega) hkn
  have hP₀_eq := kCutWeight_balanced_top_const_of_eq hw hc hk2 hkn hP₀ hcard₀
  rw [← hP₀_eq, kCutWeight_top_const_eq hw hc hX, kCutWeight_top_const_eq hw hc hP₀]
  have hsq₀ : ∑ i : Fin k, ((P₀ i).card : ℝ) ^ 2 =
      ((Fintype.card V % k : ℕ) : ℝ) * ((q : ℝ) + 1) ^ 2 +
        ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ)) * (q : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hcard₀ i]]; exact sum_sq_partSize (by omega) _
  rw [hsq₀]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsum_sq_ge _) (by positivity)

/-- On `(⊤ : SimpleGraph V)` with uniform positive edge weight `constCompleteWeight c`, every
$k$-partition satisfies `kCutWeight ≤ kCutLowerBound` if and only if
`n % k = k / 2 ∨ n % k = (k + 1) / 2`. -/
theorem forall_kCutWeight_top_const_le_lowerBound_iff [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V) {c : ℝ} (hc : 0 < c) :
    (∀ X : Fin k → Finset V, IsKPartition k X →
        kCutWeight (⊤ : SimpleGraph V) (constCompleteWeight c) X ≤
          kCutLowerBound k (Fintype.card V)
            (totalWeight (⊤ : SimpleGraph V) (constCompleteWeight c))
            (avgWeightedDegree (⊤ : SimpleGraph V) (constCompleteWeight c))) ↔
      Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2 := by
  let G : SimpleGraph V := ⊤
  let w : V → V → ℝ := constCompleteWeight c
  have hw : IsEdgeWeight G w := isEdgeWeight_top_constCompleteWeight hc.le
  have hconst : ∀ ⦃u v : V⦄, u ≠ v → w u v = c := fun _ _ h ↦ constCompleteWeight_of_ne c h
  have hden_pos := den_pos hk2 (hk2.trans hkn)
  have hW_pos : 0 < totalWeight G w := by
    rw [totalWeight_eq_top_const hw hconst]
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have := sub_one_pos (hk2.trans hkn)
    positivity
  have hlb_eq := kCutLowerBound_avg_eq (G := G) (w := w) hk2 hkn
  constructor
  · intro hforall
    obtain ⟨P₀, hP₀, hcard₀⟩ := exists_isKPartition_partSize (V := V) (by omega) hkn
    have h1 := hforall P₀ hP₀
    rw [kCutWeight_balanced_top_const hk2 hkn hc.le hP₀ hcard₀, hlb_eq] at h1
    have hmul := (div_le_div_iff_of_pos_right hden_pos).mp (le_of_mul_le_mul_right h1 hW_pos)
    exact (mod_mul_sub_eq_half_iff k _).mp (le_antisymm (mod_mul_sub_le_half k _) (by linarith))
  · intro hmod X hX
    have heq := (mod_mul_sub_eq_half_iff k (Fintype.card V)).mpr hmod
    have hle := kCutWeight_top_const_le_balanced hw hc.le hconst hk2 hkn hX
    rwa [hlb_eq, ← heq]

/-- Tightness characterization for the general $k$-cut lower bound on `(⊤ : SimpleGraph V)` with
uniform positive edge weight `constCompleteWeight c`: a maximum $k$-cut meets `kCutLowerBound`
with equality if and only if `Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2`. -/
theorem kCutLowerBound_top_const_tight_iff [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V) {c : ℝ} (hc : 0 < c) :
    (∃ X : Fin k → Finset V,
        IsMaxKCut (⊤ : SimpleGraph V) (constCompleteWeight c) k X ∧
          kCutWeight (⊤ : SimpleGraph V) (constCompleteWeight c) X =
            kCutLowerBound k (Fintype.card V)
              (totalWeight (⊤ : SimpleGraph V) (constCompleteWeight c))
              (avgWeightedDegree (⊤ : SimpleGraph V) (constCompleteWeight c))) ↔
      Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2 := by
  rw [← forall_kCutWeight_top_const_le_lowerBound_iff hk2 hkn hc]
  have hw := isEdgeWeight_top_constCompleteWeight (V := V) hc.le
  constructor
  · rintro ⟨X, hmax, heq⟩ Y hY; exact (hmax.le hY).trans_eq heq
  · intro hforall
    obtain ⟨X, hmax⟩ := exists_isMaxKCut (⊤ : SimpleGraph V) (constCompleteWeight c) (by omega) hkn
    exact ⟨X, hmax, le_antisymm (hforall X hmax.isKPartition)
      (hmax.kCutWeight_ge_lowerBound hw hk2 hkn)⟩

/-- Tightness characterization for the general $k$-cut lower bound on the unweighted complete
graph `(⊤ : SimpleGraph V)`. -/
theorem kCutLowerBound_complete_tight_iff [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V) :
    (∃ X : Fin k → Finset V,
        IsMaxKCut (⊤ : SimpleGraph V)
            (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) k X ∧
          kCutWeight (⊤ : SimpleGraph V)
              (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)) X =
            kCutLowerBound k (Fintype.card V)
              (totalWeight (⊤ : SimpleGraph V)
                (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)))
              (avgWeightedDegree (⊤ : SimpleGraph V)
                (WeightedGraph.simpleGraphWeight (⊤ : SimpleGraph V)))) ↔
      Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2 := by
  rw [simpleGraphWeight_top_eq_constCompleteWeight]
  exact kCutLowerBound_top_const_tight_iff hk2 hkn one_pos

private lemma perm_of_card_eq [Fintype V] {k : ℕ} {P X : Fin k → Finset V}
    (hP : IsKPartition k P) (hX : IsKPartition k X) (hcard : ∀ i, (P i).card = (X i).card) :
    ∃ σ : Equiv.Perm V, ∀ i, (P i).map σ.toEmbedding = X i := by
  classical
  let e : ∀ i : Fin k, ↥(P i) ≃ ↥(X i) := fun i ↦ Fintype.equivOfCardEq (by simp [hcard i])
  let idxP : V → Fin k := fun v ↦ (hP.mem_exists v).choose
  have memP : ∀ v, v ∈ P (idxP v) := fun v ↦ (hP.mem_exists v).choose_spec
  let idxX : V → Fin k := fun w ↦ (hX.mem_exists w).choose
  have memX : ∀ w, w ∈ X (idxX w) := fun w ↦ (hX.mem_exists w).choose_spec
  have idxP_eq : ∀ {v i}, v ∈ P i → idxP v = i := fun hv ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hP.disjoint hne) (memP _) hv
  have idxX_eq : ∀ {w i}, w ∈ X i → idxX w = i := fun hw ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hX.disjoint hne) (memX _) hw
  let f : V → V := fun v ↦ (e (idxP v) ⟨v, memP v⟩).1
  let g : V → V := fun w ↦ ((e (idxX w)).symm ⟨w, memX w⟩).1
  have hf_mem : ∀ {v i} (hv : v ∈ P i), f v = (e i ⟨v, hv⟩).1 := fun {v i} hv ↦ by
    have heq : idxP v = i := idxP_eq hv; subst heq; rfl
  have hg_mem : ∀ {w i} (hw : w ∈ X i), g w = ((e i).symm ⟨w, hw⟩).1 := fun {w i} hw ↦ by
    have heq : idxX w = i := idxX_eq hw; subst heq; rfl
  let σ : Equiv.Perm V :=
    { toFun := f, invFun := g
      left_inv := fun v ↦ by
        have hw : f v ∈ X (idxP v) := (e (idxP v) ⟨v, memP v⟩).2
        rw [hg_mem hw, show (⟨f v, hw⟩ : ↥(X (idxP v))) = e (idxP v) ⟨v, memP v⟩ from rfl,
          Equiv.symm_apply_apply]
      right_inv := fun w ↦ by
        have hv : g w ∈ P (idxX w) := ((e (idxX w)).symm ⟨w, memX w⟩).2
        rw [hf_mem hv, show (⟨g w, hv⟩ : ↥(P (idxX w))) = (e (idxX w)).symm ⟨w, memX w⟩ from rfl,
          Equiv.apply_symm_apply] }
  refine ⟨σ, fun i ↦ ?_⟩
  ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨v, hv, hfv⟩ ↦ by rw [← hfv]; change f v ∈ X i; rw [hf_mem hv]; exact (e i ⟨v, hv⟩).2,
    fun hw ↦ ⟨((e i).symm ⟨w, hw⟩).1, ((e i).symm ⟨w, hw⟩).2, by
      change f ((e i).symm ⟨w, hw⟩).1 = w; rw [hf_mem ((e i).symm ⟨w, hw⟩).2]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨w, hw⟩)⟩⟩

private lemma balanced_swap_diff_eq [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (ht1 : 1 ≤ Fintype.card V % k) (htk : Fintype.card V % k ≤ k - 1)
    (heq_bal : ∀ X : Fin k → Finset V, IsKPartition k X →
      (∀ i, (X i).card = partSize k (Fintype.card V) i) →
      kCutWeight G w X =
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w))
    {u v : V} (huv : u ≠ v) {A B : Finset V} (hAu : u ∉ A) (hAv : v ∉ A)
    (hBu : u ∉ B) (hBv : v ∉ B) (hAB : Disjoint A B)
    (hAcard : A.card = Fintype.card V / k) (hBcard : B.card = Fintype.card V / k - 1) :
    vertexWeightTo G w A u - vertexWeightTo G w A v =
      vertexWeightTo G w B u - vertexWeightTo G w B v := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hq1 : 1 ≤ Fintype.card V / (m + 2) := Nat.div_pos hkn (by omega)
  let R : Finset V := (Finset.univ \ {u, v}) \ (A ∪ B)
  have hsub_AB : A ∪ B ⊆ Finset.univ \ {u, v} := fun z hz ↦ by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hz with hzA | hzB <;> rintro (rfl | rfl) <;> contradiction
  have hRcard : R.card = Fintype.card V - (2 * (Fintype.card V / (m + 2)) + 1) := by
    rw [Finset.card_sdiff_of_subset hsub_AB, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_pair huv, Finset.card_union_of_disjoint hAB, hAcard, hBcard]
    omega
  let f : Fin m → ℕ := fun j ↦ partSize (m + 2) (Fintype.card V) j.castSucc.succ
  have h0 : partSize (m + 2) (Fintype.card V) 0 = Fintype.card V / (m + 2) + 1 := by
    rw [partSize_def]
    exact ite_eq_left_iff.mpr fun h ↦ by simp only [Fin.val_zero] at h; omega
  have hlast : partSize (m + 2) (Fintype.card V) (Fin.last (m + 1)) = Fintype.card V / (m + 2) := by
    rw [partSize_def]
    exact ite_eq_right_iff.mpr fun h ↦ by change m + 1 < Fintype.card V % (m + 2) at h; omega
  have hsum_f : ∑ j : Fin m, f j = R.card := by
    have htot := sum_partSize (by omega : 0 < m + 2) (Fintype.card V)
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at htot
    change partSize (m + 2) (Fintype.card V) 0 +
        ((∑ j : Fin m, f j) + partSize (m + 2) (Fintype.card V) (Fin.last m).succ) =
      Fintype.card V at htot
    rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, h0, hlast] at htot
    omega
  obtain ⟨Q, hQdisj, hQbi, hQcard⟩ := exists_partition_of_sum_card R m f hsum_f
  have hQsub : ∀ j, Q j ⊆ R := fun j ↦ hQbi ▸ Finset.subset_biUnion_of_mem Q (Finset.mem_univ j)
  let mkPart : Finset V → Finset V → Fin (m + 2) → Finset V :=
    fun P0 P1 ↦ Fin.cases P0 (Fin.snoc Q P1)
  have hmk_last : ∀ P0 P1, mkPart P0 P1 (Fin.last m).succ = P1 := fun P0 P1 ↦ by
    change Fin.cases P0 (Fin.snoc Q P1) (Fin.last m).succ = P1; rw [Fin.cases_succ, Fin.snoc_last]
  have hmk_mid : ∀ P0 P1 (j : Fin m), mkPart P0 P1 j.castSucc.succ = Q j :=
    fun P0 P1 j ↦ by simp [mkPart]
  have mk_valid : ∀ P0 P1, P0 ∪ P1 = {u, v} ∪ (A ∪ B) → Disjoint P0 P1 →
      P0.card = Fintype.card V / (m + 2) + 1 → P1.card = Fintype.card V / (m + 2) →
      IsKPartition (m + 2) (mkPart P0 P1) ∧
        ∀ i, (mkPart P0 P1 i).card = partSize (m + 2) (Fintype.card V) i := by
    intro P0 P1 hU hP01 hP0c hP1c
    have hdisj_QR : ∀ P j, P ⊆ {u, v} ∪ (A ∪ B) → Disjoint P (Q j) := fun P j hP ↦
      Finset.disjoint_left.mpr fun z hzP hzQ ↦ by
        have hzR := hQsub j hzQ; have hzU := hP hzP
        simp only [R, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hzR hzU; tauto
    have hpart : IsKPartition (m + 2) (mkPart P0 P1) := by
      rw [isKPartition_iff_biUnion]
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rw [← Finset.card_pos]; simp only [mkPart, Fin.cases_zero, hP0c]; omega
        · rcases Fin.eq_castSucc_or_eq_last i' with ⟨j, rfl⟩ | rfl
          · rw [← Finset.card_pos, hmk_mid, hQcard]; exact one_le_partSize hkn _
          · rw [← Finset.card_pos, hmk_last, hP1c]; exact hq1
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd rfl hij
        · rcases Fin.eq_castSucc_or_eq_last j' with ⟨b, rfl⟩ | rfl
          · simpa [mkPart] using hdisj_QR P0 b (hU ▸ Finset.subset_union_left)
          · rw [show mkPart P0 P1 0 = P0 from rfl, hmk_last]; exact hP01
        · rcases Fin.eq_castSucc_or_eq_last i' with ⟨a, rfl⟩ | rfl
          · simpa [mkPart] using (hdisj_QR P0 a (hU ▸ Finset.subset_union_left)).symm
          · rw [show mkPart P0 P1 0 = P0 from rfl, hmk_last]; exact hP01.symm
        · rcases Fin.eq_castSucc_or_eq_last i' with ⟨a, rfl⟩ | rfl <;>
            rcases Fin.eq_castSucc_or_eq_last j' with ⟨b, rfl⟩ | rfl
          · rw [hmk_mid, hmk_mid]; exact hQdisj fun h ↦ hij (by subst h; rfl)
          · rw [hmk_mid, hmk_last]; exact (hdisj_QR P1 a (hU ▸ Finset.subset_union_right)).symm
          · rw [hmk_last, hmk_mid]; exact hdisj_QR P1 b (hU ▸ Finset.subset_union_right)
          · exact absurd rfl hij
      · ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hzU : z ∈ ({u, v} ∪ (A ∪ B) : Finset V)
        · rcases Finset.mem_union.mp (hU ▸ hzU) with hz0 | hz1
          · exact ⟨0, by simpa [mkPart] using hz0⟩
          · exact ⟨(Fin.last m).succ, by rwa [hmk_last]⟩
        · have hzR : z ∈ R := by
            simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton] at hzU ⊢; tauto
          obtain ⟨j, _, hjz⟩ := Finset.mem_biUnion.mp (hQbi.symm ▸ hzR)
          exact ⟨j.castSucc.succ, by rwa [hmk_mid]⟩
    refine ⟨hpart, fun i ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [mkPart, h0, hP0c]
    · rcases Fin.eq_castSucc_or_eq_last i' with ⟨j, rfl⟩ | rfl
      · rw [hmk_mid, hQcard]
      · rw [hmk_last, show (Fin.last m).succ = Fin.last (m + 1) from rfl, hlast, hP1c]
  have hU : ∀ x y : V, insert x A ∪ insert y B = {x, y} ∪ (A ∪ B) := fun x y ↦ by
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hdisj_ins : ∀ {x y}, x ≠ y → x ∉ A → y ∉ A → x ∉ B → y ∉ B →
      Disjoint (insert x A) (insert y B) := fun hxy hxA hyA hxB hyB ↦
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases Finset.mem_insert.mp hz1 with rfl | hzA <;>
        rcases Finset.mem_insert.mp hz2 with hzy | hzB <;>
        [exact hxy hzy; exact hxB hzB; exact hyA (hzy ▸ hzA);
          exact Finset.disjoint_left.mp hAB hzA hzB]
  obtain ⟨hX1_part, hX1_card⟩ := mk_valid (insert u A) (insert v B) (hU u v)
    (hdisj_ins huv hAu hAv hBu hBv) (by rw [Finset.card_insert_of_notMem hAu, hAcard])
    (by rw [Finset.card_insert_of_notMem hBv, hBcard]; omega)
  obtain ⟨hX2_part, hX2_card⟩ := mk_valid (insert v A) (insert u B)
    (Finset.pair_comm v u ▸ hU v u) (hdisj_ins huv.symm hAv hAu hBv hBu)
    (by rw [Finset.card_insert_of_notMem hAv, hAcard])
    (by rw [Finset.card_insert_of_notMem hBu, hBcard]; omega)
  have heq_cut := (heq_bal _ hX1_part hX1_card).trans (heq_bal _ hX2_part hX2_card).symm
  rw [kCutWeight_eq_totalWeight_sub_sum_inducedWeight G w hX1_part,
    kCutWeight_eq_totalWeight_sub_sum_inducedWeight G w hX2_part] at heq_cut
  have hsum_split : ∀ P0 P1, ∑ i : Fin (m + 2), inducedWeight G w (mkPart P0 P1 i) =
      inducedWeight G w P0 + ((∑ j : Fin m, inducedWeight G w (Q j)) + inducedWeight G w P1) :=
    fun P0 P1 ↦ by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      change inducedWeight G w (mkPart P0 P1 0) +
          ((∑ j : Fin m, inducedWeight G w (mkPart P0 P1 j.castSucc.succ)) +
            inducedWeight G w (mkPart P0 P1 (Fin.last m).succ)) = _
      simp only [hmk_mid, hmk_last]; rfl
  rw [hsum_split, hsum_split] at heq_cut
  have hind_eq : inducedWeight G w (insert u A) + inducedWeight G w (insert v B) =
      inducedWeight G w (insert v A) + inducedWeight G w (insert u B) := by linarith
  rw [inducedWeight_insert hw hAu, inducedWeight_insert hw hBv,
    inducedWeight_insert hw hAv, inducedWeight_insert hw hBu] at hind_eq
  linarith

private lemma kCut_tight_bal_eq_of_forall [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hpos : 0 < totalWeight G w) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V)
    (hle : ∀ X : Fin k → Finset V, IsKPartition k X →
      kCutWeight G w X ≤
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w)) :
    (Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2) ∧
      ∀ X : Fin k → Finset V, IsKPartition k X →
        (∀ i, (X i).card = partSize k (Fintype.card V) i) →
        kCutWeight G w X =
          kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) := by
  classical
  let B : ℝ := kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w)
  have hlb_eq : B = (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
      ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ))) /
        ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * totalWeight G w :=
    kCutLowerBound_avg_eq hk2 hkn
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_isKPartition_partSize (V := V) (by omega) hkn
  have hsum := sum_perm_kCutWeight_balanced hw (by omega) hP₀ hcard₀
  have hperm_le : ∀ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) ≤ B :=
    fun σ ↦ hle _ (isKPartition_map_perm hP₀ σ)
  have hsum_le : ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) ≤
      (Fintype.card (Equiv.Perm V) : ℝ) * B := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ ↦ hperm_le σ
  have hden_pos := den_pos hk2 (hk2.trans hkn)
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm V) := by
    rw [Nat.cast_pos, Fintype.card_pos_iff]; exact ⟨1⟩
  have hrhs_mul : ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
      ((Fintype.card (Equiv.Perm V) : ℝ) * B) = (Fintype.card (Equiv.Perm V) : ℝ) *
        (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
          ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ))) * totalWeight G w := by
    rw [hlb_eq, ← mul_assoc, mul_comm _ (Fintype.card (Equiv.Perm V) : ℝ),
      mul_assoc (Fintype.card (Equiv.Perm V) : ℝ), ← mul_assoc _ _ (totalWeight G w),
      mul_div_cancel₀ _ hden_pos.ne']; ring
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le hden_pos.le
  rw [hsum, hrhs_mul] at hmul_le
  have ht_eq : Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2 :=
    (mod_mul_sub_eq_half_iff k _).mp (le_antisymm (mod_mul_sub_le_half k _) (by
      linarith [le_of_mul_le_mul_left (le_of_mul_le_mul_right hmul_le hpos) hperm_pos]))
  have hsum_eq : ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) =
      ∑ _σ : Equiv.Perm V, B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_left_cancel₀ hden_pos.ne'
    rw [hsum, hrhs_mul, (mod_mul_sub_eq_half_iff k (Fintype.card V)).mpr ht_eq]
  refine ⟨ht_eq, fun X hX hXcard ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := perm_of_card_eq hP₀ hX fun i ↦ (hcard₀ i).trans (hXcard i).symm
  rw [show X = fun i ↦ (P₀ i).map σ.toEmbedding from funext fun i ↦ (hσ i).symm]
  exact (Finset.sum_eq_sum_iff_of_le fun τ _ ↦ hperm_le τ).mp hsum_eq σ (Finset.mem_univ σ)

private lemma weight_eq_of_bal_eq [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (ht : Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2)
    (heq_bal : ∀ X : Fin k → Finset V, IsKPartition k X →
      (∀ i, (X i).card = partSize k (Fintype.card V) i) →
      kCutWeight G w X =
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w))
    {u v x : V} (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
    w u x = w v x := by
  classical
  have hq1 : 1 ≤ Fintype.card V / k := Nat.div_pos hkn (by omega)
  have ht1 : 1 ≤ Fintype.card V % k := by rcases ht with h | h <;> rw [h] <;> omega
  have htk : Fintype.card V % k ≤ k - 1 := by rcases ht with h | h <;> rw [h] <;> omega
  have hn_lb : 2 * (Fintype.card V / k) + 1 ≤ Fintype.card V := by
    have := Nat.div_add_mod (Fintype.card V) k
    have : 2 * (Fintype.card V / k) ≤ k * (Fintype.card V / k) := Nat.mul_le_mul_right _ hk2
    omega
  let R : Finset V := Finset.univ \ {u, v}
  have hRcard : R.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]
  have hxR : x ∈ R := by simp [R, hxu, hxv]
  rcases Nat.eq_or_lt_of_le hq1 with hq_eq | hq2
  · have hswap := balanced_swap_diff_eq hw hk2 hkn ht1 htk heq_bal huv
      (A := {x}) (B := ∅) (by simp [hxu.symm]) (by simp [hxv.symm]) (by simp) (by simp) (by simp)
      (by rw [Finset.card_singleton, ← hq_eq]) (by rw [Finset.card_empty, ← hq_eq])
    rw [vertexWeightTo_singleton hw, vertexWeightTo_singleton hw,
      vertexWeightTo_empty, vertexWeightTo_empty] at hswap
    linarith
  · have hnotR : ∀ {S : Finset V}, S ⊆ R → u ∉ S ∧ v ∉ S := fun hS ↦
      ⟨fun h ↦ (Finset.mem_sdiff.mp (hS h)).2 (by simp),
       fun h ↦ (Finset.mem_sdiff.mp (hS h)).2 (by simp)⟩
    have hdiff_eq : ∀ y ∈ R, w u y - w v y = w u x - w v x := fun y hyR ↦ by
      by_cases hyx : y = x
      · subst hyx; rfl
      · obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hyR⟩),
            Finset.card_erase_of_mem hxR, hRcard]; omega :
          Fintype.card V / k - 1 ≤ ((R.erase x).erase y).card)
        have hA₀_R : A₀ ⊆ R :=
          hA₀_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hxA₀ : x ∉ A₀ :=
          fun h ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _ (hA₀_sub h))).1 rfl
        have hyA₀ : y ∉ A₀ := fun h ↦ (Finset.mem_erase.mp (hA₀_sub h)).1 rfl
        have hAx_sub : insert x A₀ ⊆ R := Finset.insert_subset_iff.mpr ⟨hxR, hA₀_R⟩
        obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq (by
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hyR, by simp [hyx, hyA₀]⟩),
            Finset.card_sdiff_of_subset hAx_sub, hRcard,
            Finset.card_insert_of_notMem hxA₀, hA₀_card]; omega :
          Fintype.card V / k - 2 ≤ ((R \ insert x A₀).erase y).card)
        have hB₀_R : B₀ ⊆ R := hB₀_sub.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
        have hxB₀ : x ∉ B₀ := fun h ↦
          (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (hB₀_sub h))).2
            (Finset.mem_insert_self x A₀)
        have hyB₀ : y ∉ B₀ := fun h ↦ (Finset.mem_erase.mp (hB₀_sub h)).1 rfl
        have hAB₀ : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun _ hzA hzB ↦
          (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (hB₀_sub hzB))).2
            (Finset.mem_insert_of_mem hzA)
        have hdisj_xy : ∀ {a b : V}, a ≠ b → a ∉ B₀ → b ∉ A₀ →
            Disjoint (insert a A₀) (insert b B₀) := fun hab haB hbA ↦
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
            rcases Finset.mem_insert.mp hz1 with rfl | hzA <;>
              rcases Finset.mem_insert.mp hz2 with hzb | hzB <;>
              [exact hab hzb; exact haB hzB; exact hbA (hzb ▸ hzA);
                exact Finset.disjoint_left.mp hAB₀ hzA hzB]
        have hBy_R := Finset.insert_subset_iff.mpr ⟨hyR, hB₀_R⟩
        have hAy_R := Finset.insert_subset_iff.mpr ⟨hyR, hA₀_R⟩
        have hBx_R := Finset.insert_subset_iff.mpr ⟨hxR, hB₀_R⟩
        have hswap1 := balanced_swap_diff_eq hw hk2 hkn ht1 htk heq_bal huv (hnotR hAx_sub).1
          (hnotR hAx_sub).2 (hnotR hBy_R).1 (hnotR hBy_R).2 (hdisj_xy (Ne.symm hyx) hxB₀ hyA₀)
          (by rw [Finset.card_insert_of_notMem hxA₀, hA₀_card]; omega)
          (by rw [Finset.card_insert_of_notMem hyB₀, hB₀_card]; omega)
        have hswap2 := balanced_swap_diff_eq hw hk2 hkn ht1 htk heq_bal huv (hnotR hAy_R).1
          (hnotR hAy_R).2 (hnotR hBx_R).1 (hnotR hBx_R).2 (hdisj_xy hyx hyB₀ hxA₀)
          (by rw [Finset.card_insert_of_notMem hyA₀, hA₀_card]; omega)
          (by rw [Finset.card_insert_of_notMem hxB₀, hB₀_card]; omega)
        rw [hw.vertexWeightTo_insert hxA₀, hw.vertexWeightTo_insert hxA₀,
          hw.vertexWeightTo_insert hyB₀, hw.vertexWeightTo_insert hyB₀] at hswap1
        rw [hw.vertexWeightTo_insert hyA₀, hw.vertexWeightTo_insert hyA₀,
          hw.vertexWeightTo_insert hxB₀, hw.vertexWeightTo_insert hxB₀] at hswap2
        linarith
    obtain ⟨A, hA_sub, hA_card⟩ :=
      Finset.exists_subset_card_eq (by rw [hRcard]; omega : Fintype.card V / k ≤ R.card)
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq (by
      rw [Finset.card_sdiff_of_subset hA_sub, hRcard, hA_card]; omega :
      Fintype.card V / k - 1 ≤ (R \ A).card)
    have hB_sub_R : B ⊆ R := hB_sub.trans Finset.sdiff_subset
    have hswap := balanced_swap_diff_eq hw hk2 hkn ht1 htk heq_bal huv
      (hnotR hA_sub).1 (hnotR hA_sub).2 (hnotR hB_sub_R).1 (hnotR hB_sub_R).2
      (disjoint_sdiff_self_right.mono_right hB_sub) hA_card hB_card
    have hsum_set : ∀ {S : Finset V}, S ⊆ R →
        vertexWeightTo G w S u - vertexWeightTo G w S v = (S.card : ℝ) * (w u x - w v x) :=
      fun hS ↦ by
        rw [vertexWeightTo_eq_sum hw, vertexWeightTo_eq_sum hw, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl fun z hz ↦ hdiff_eq z (hS hz), Finset.sum_const, nsmul_eq_mul]
    rw [hsum_set hA_sub, hsum_set hB_sub_R, hA_card, hB_card, Nat.cast_sub hq1,
      Nat.cast_one] at hswap
    linarith

/-- Full tightness and uniqueness characterization for the general $k$-cut lower bound:
for any edge-weighted graph `(G, w)` of order `n ≥ k ≥ 2` with positive total weight
`0 < totalWeight G w`, every $k$-partition has cut weight at most `kCutLowerBound` if and only if
`n % k = k / 2 ∨ n % k = (k + 1) / 2`, `G = ⊤` is complete, and `w` takes a constant positive value
`c > 0` on all distinct vertex pairs. -/
theorem kCut_tight_iff_complete_const [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hpos : 0 < totalWeight G w) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card V) :
    (∀ X : Fin k → Finset V, IsKPartition k X →
        kCutWeight G w X ≤
          kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w)) ↔
      (Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2) ∧
        ∃ c > 0, G = ⊤ ∧ ∀ u v, u ≠ v → w u v = c := by
  classical
  constructor
  · intro hle
    obtain ⟨ht, heq_bal⟩ := kCut_tight_bal_eq_of_forall hw hpos hk2 hkn hle
    have htri : ∀ a b d : V, a ≠ b → a ≠ d → b ≠ d → w a b = w a d := fun a b d hab had hbd ↦ by
      rw [hw.symm a b, hw.symm a d]; exact weight_eq_of_bal_eq hw hk2 hkn ht heq_bal hbd hab had
    obtain ⟨a₀, b₀, hab₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    let c : ℝ := w a₀ b₀
    have hconst_a₀ : ∀ z : V, z ≠ a₀ → w a₀ z = c := fun z hza ↦ by
      by_cases hzb : z = b₀ <;> [rw [hzb]; exact htri a₀ z b₀ hza.symm hab₀ hzb]
    have hconst : ∀ u v : V, u ≠ v → w u v = c := fun u v huv ↦ by
      by_cases hua : u = a₀
      · rw [hua]; exact hconst_a₀ v (hua ▸ huv).symm
      · by_cases hva : v = a₀
        · rw [hva, hw.symm u a₀]; exact hconst_a₀ u (hva ▸ huv)
        · exact (htri u v a₀ huv hua hva).trans (by rw [hw.symm u a₀]; exact hconst_a₀ u hua)
    have hc_pos : 0 < c := by
      by_contra! hc0
      have hc_zero : c = 0 := le_antisymm hc0 (hw.nonneg a₀ b₀)
      have hW0 : totalWeight G w = 0 := by
        rw [totalWeight_def, inducedWeight_eq_sum hw]
        refine mul_eq_zero_of_right (1 / 2 : ℝ) (Finset.sum_eq_zero fun u _ ↦
          Finset.sum_eq_zero fun v _ ↦ ?_)
        by_cases huv : u = v
        · subst huv; exact hw.self_eq_zero u
        · rw [hconst u v huv, hc_zero]
      linarith
    have hG_top : G = ⊤ := by
      ext u v; rw [top_adj]
      refine ⟨fun hadj ↦ G.ne_of_adj hadj, fun huv ↦ by_contra fun hnot ↦ ?_⟩
      have h0 : w u v = 0 := hw.eq_zero_of_not_adj hnot
      rw [hconst u v huv] at h0; linarith
    exact ⟨ht, c, hc_pos, hG_top, hconst⟩
  · rintro ⟨ht, c, hc, rfl, hconst⟩ X hX
    rw [kCutLowerBound_avg_eq hk2 hkn, ← (mod_mul_sub_eq_half_iff k (Fintype.card V)).mpr ht]
    exact kCutWeight_top_const_le_balanced hw hc.le (fun _ _ h ↦ hconst _ _ h) hk2 hkn hX

end TightnessAndUniqueness

end Papers.arxiv_2507_05827
