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

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2507_05827.Partitions

import Mathlib.Algebra.BigOperators.Fin

/-!
# Balanced $k$-Partitions and Averaging Cut Lower Bounds

This module develops balanced $k$-partitions of finite vertex sets, averaging bounds over
`Equiv.Perm V`, the balanced bipartition bound, the maximum $3$-cut bound, and the general $k$-cut
lower bound in terms of total weight and average weighted degree.

## Main declarations

- **Balanced part sizes and averaging**: `partSize`, `sum_partSize`, `one_le_partSize`,
  `sum_sq_partSize`, `exists_partition_of_sum_card`, `exists_isKPartition_partSize`,
  `isKPartition_map_perm`, `sum_perm_kCutWeight_balanced`,
  `exists_balanced_kPartition_cutWeight_ge`.
- **Bipartition and $3$-cut bounds**: `balancedCut_bipartition`,
  `IsMaxKCut.bipartition_cutWeight_ge`, `bipartition_cutWeight_ge_avg`,
  `IsMaxKCut.bipartition_cutWeight_ge_avg`, `max_three_cut`, `IsMaxKCut.three_cut_ge`.
- **General $k$-cut lower bound**: `kCutSlackFactor`, `kCutLowerBound`,
  `kCutSlackFactor_eq_zero_iff`, `kCutLowerBound_avg_eq`, `mod_mul_sub_le_half`,
  `mod_mul_sub_eq_half_iff`, `balanced_kPartition_cutWeight_ge_lowerBound`, `kCut_lower_bound`,
  `IsMaxKCut.kCutWeight_ge_lowerBound`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`:
`\label{lem:balancedcut}` in Section 2, `\label{lem:max-3-cut}` in Section 3, and the lower-bound
direction of `\label{thm:kkkk}` in Section 5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### Arithmetic Positivity Helpers -/

lemma sub_one_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma den_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    0 < (k : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
  have : (0 : ℝ) < k := by positivity
  have : (0 : ℝ) < n := by positivity
  have := sub_one_pos hn
  positivity

/-! ### Balanced $k$-Partitions, Averaging over `Equiv.Perm V`, and Cut Lower Bounds -/

section BalancedPartitionsAndCutBounds

variable {V : Type*}

/-- Canonical balanced part size: the first `n % k` parts have size `n / k + 1` and the remaining
`k - n % k` parts have size `n / k`. -/
def partSize (k n : ℕ) (i : Fin k) : ℕ :=
  if (i : ℕ) < n % k then n / k + 1 else n / k

lemma partSize_def (k n : ℕ) (i : Fin k) :
    partSize k n i = if (i : ℕ) < n % k then n / k + 1 else n / k := by
  rw [partSize]

private lemma card_filter_lt_fin (k r : ℕ) (hk : 0 < k) (hr : r ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < r).card = r := by
  have hbij : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < r).card = (Finset.range r).card :=
    Finset.card_nbij' (fun i : Fin k ↦ (i : ℕ)) (fun m ↦ ⟨min m (k - 1), by omega⟩)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change min m (k - 1) < r; have := Finset.mem_range.mp hm; omega⟩)
      (fun i hi ↦ by
        ext; change min (i : ℕ) (k - 1) = (i : ℕ); have := (Finset.mem_filter.mp hi).2; omega)
      (fun m hm ↦ by change min m (k - 1) = m; have := Finset.mem_range.mp hm; omega)
  rwa [Finset.card_range] at hbij

/-- The balanced `partSize` values over `Fin k` sum to `n`. -/
lemma sum_partSize {k : ℕ} (hk : 0 < k) (n : ℕ) : ∑ i : Fin k, partSize k n i = n := by
  have hlt : n % k < k := Nat.mod_lt n hk
  have hsplit : ∑ i : Fin k, partSize k n i =
      (∑ _i : Fin k, n / k) + ∑ i : Fin k, if (i : ℕ) < n % k then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [partSize_def]; split_ifs <;> ring
  rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id, card_filter_lt_fin k (n % k) hk hlt.le]
  exact Nat.div_add_mod n k

/-- When `k ≤ n`, every balanced part size is at least `1`. -/
lemma one_le_partSize {k n : ℕ} (hk : k ≤ n) (i : Fin k) : 1 ≤ partSize k n i := by
  have hq : 1 ≤ n / k := Nat.div_pos hk (Nat.zero_lt_of_lt i.isLt)
  rw [partSize_def]; split_ifs <;> omega

/-- Any finset `s` can be partitioned into `m` pairwise disjoint subsets of prescribed sizes
summing to `s.card`. -/
lemma exists_partition_of_sum_card [DecidableEq V] (s : Finset V) (m : ℕ)
    (f : Fin m → ℕ) (hsum : ∑ i : Fin m, f i = s.card) :
    ∃ P : Fin m → Finset V,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ Finset.univ.biUnion P = s ∧
        ∀ i, (P i).card = f i := by
  induction m generalizing s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    obtain rfl := Finset.card_eq_zero.mp hsum.symm
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨A, hAs, hAc⟩ := Finset.exists_subset_card_eq (by omega : f 0 ≤ s.card)
    obtain ⟨Q, hQdisj, hQbi, hQcard⟩ := ih (s \ A) (fun i ↦ f i.succ)
      (by rw [Finset.card_sdiff_of_subset hAs, hAc]; omega)
    refine ⟨Fin.cases A Q, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
      · exact absurd rfl hij
      · exact Finset.disjoint_left.mpr fun _ hvA hvQ ↦
          (Finset.mem_sdiff.mp ((hQbi ▸ Finset.subset_biUnion_of_mem Q (mem_univ b)) hvQ)).2 hvA
      · exact Finset.disjoint_right.mpr fun _ hvA hvQ ↦
          (Finset.mem_sdiff.mp ((hQbi ▸ Finset.subset_biUnion_of_mem Q (mem_univ a)) hvQ)).2 hvA
      · exact hQdisj fun h ↦ hij (congrArg Fin.succ h)
    · ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hvs ↦ ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
        · exact hAs hi
        · exact (Finset.mem_sdiff.mp (hQbi ▸ Finset.mem_biUnion.mpr ⟨a, mem_univ a, hi⟩)).1
      · by_cases hvA : v ∈ A
        · exact ⟨0, hvA⟩
        · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (hQbi.symm ▸ Finset.mem_sdiff.mpr ⟨hvs, hvA⟩)
          exact ⟨a.succ, ha⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;> [exact hAc; exact hQcard a]

/-- Whenever `1 ≤ k ≤ Fintype.card V`, there exists a balanced $k$-partition `P₀` of `V` whose
part sizes equal `partSize k (Fintype.card V)`. -/
theorem exists_isKPartition_partSize [Fintype V] {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Fintype.card V) :
    ∃ P₀ : Fin k → Finset V,
      IsKPartition k P₀ ∧ ∀ i, (P₀ i).card = partSize k (Fintype.card V) i := by
  classical
  have hsum : ∑ i : Fin k, partSize k (Fintype.card V) i = (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; exact sum_partSize (by omega) (Fintype.card V)
  obtain ⟨P₀, hdisj, hbi, hcard⟩ :=
    exists_partition_of_sum_card (Finset.univ : Finset V) k (partSize k (Fintype.card V)) hsum
  refine ⟨P₀, (isKPartition_iff_biUnion k P₀).mpr ⟨fun i ↦ ?_, hdisj, hbi⟩, hcard⟩
  rw [← Finset.card_pos, hcard i]; exact one_le_partSize hkn i

/-- Mapping a $k$-partition through a vertex permutation `σ : Equiv.Perm V` yields a $k$-partition.
-/
lemma isKPartition_map_perm [Fintype V] {k : ℕ} {P : Fin k → Finset V}
    (hP : IsKPartition k P) (σ : Equiv.Perm V) :
    IsKPartition k (fun i ↦ (P i).map σ.toEmbedding) := by
  rw [isKPartition_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ (Finset.disjoint_map σ.toEmbedding).mpr (hP.disjoint hij),
    fun v ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hP.nonempty i; exact ⟨σ x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  · obtain ⟨i, hi⟩ := hP.mem_exists (σ.symm v)
    exact ⟨i, Finset.mem_map.mpr ⟨σ.symm v, hi, σ.apply_symm_apply v⟩⟩

private lemma sum_perm_eval_pair [Fintype V] [DecidableEq V] (f : V → V → ℝ) {a b : V}
    (hab : a ≠ b) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * ∑ σ : Equiv.Perm V, f (σ a) (σ b) =
      (Fintype.card (Equiv.Perm V) : ℝ) * ∑ u : V, ∑ v ∈ Finset.univ.erase u, f u v := by
  let fib : V × V → ℕ := fun p ↦
    (Finset.univ.filter fun σ : Equiv.Perm V ↦ (σ a, σ b) = p).card
  have hfib_const : ∀ u v : V, u ≠ v → fib (a, b) = fib (u, v) := fun u v huv ↦ by
    let τ₁ : Equiv.Perm V := Equiv.swap a u
    let τ : Equiv.Perm V := Equiv.swap (τ₁ b) v * τ₁
    have hτ₁b : u ≠ τ₁ b := fun heq ↦ hab (τ₁.injective ((Equiv.swap_apply_left a u).trans heq))
    have hτa : τ a = u := by
      change Equiv.swap (τ₁ b) v (τ₁ a) = u
      rw [Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne hτ₁b huv
    have hτb : τ b = v := by change Equiv.swap (τ₁ b) v (τ₁ b) = v; exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun σ _ ↦ τ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · rw [Finset.mem_filter] at hσ ⊢
      have hpa : σ a = a := congrArg Prod.fst hσ.2
      have hpb : σ b = b := congrArg Prod.snd hσ.2
      refine ⟨Finset.mem_univ _, ?_⟩
      change (τ (σ a), τ (σ b)) = (u, v); rw [hpa, hpb, hτa, hτb]
    · intro σ' hσ'
      rw [Finset.mem_filter] at hσ'
      have hpa : σ' a = u := congrArg Prod.fst hσ'.2
      have hpb : σ' b = v := congrArg Prod.snd hσ'.2
      have hia : τ⁻¹ u = a := by simp [← hτa]
      have hib : τ⁻¹ v = b := by simp [← hτb]
      refine ⟨τ⁻¹ * σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [← mul_assoc]⟩
      change (τ⁻¹ (σ' a), τ⁻¹ (σ' b)) = (a, b); rw [hpa, hpb, hia, hib]
  have hfib_diag : ∀ u : V, fib (u, u) = 0 := fun u ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun σ _ heq ↦
      hab (σ.injective ((congrArg Prod.fst heq).trans (congrArg Prod.snd heq).symm))
  have hsum_gen : ∀ g : V → V → ℝ,
      ∑ σ : Equiv.Perm V, g (σ a) (σ b) =
        (fib (a, b) : ℝ) * ∑ u : V, ∑ v ∈ Finset.univ.erase u, g u v := fun g ↦ by
    calc ∑ σ : Equiv.Perm V, g (σ a) (σ b)
        = ∑ p : V × V, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ (σ a, σ b) = p),
            g (σ a) (σ b) := by
            rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm V ↦ (σ a, σ b))
              (fun σ ↦ g (σ a) (σ b))]
      _ = ∑ p : V × V, (fib p : ℝ) * g p.1 p.2 :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [Finset.sum_congr rfl (g := fun _ ↦ g p.1 p.2) fun σ hσ ↦ by
                have hp := (Finset.mem_filter.mp hσ).2
                have h1 : σ a = p.1 := congrArg Prod.fst hp
                have h2 : σ b = p.2 := congrArg Prod.snd hp
                rw [h1, h2], Finset.sum_const, nsmul_eq_mul]
      _ = ∑ u : V, ∑ v : V, (fib (u, v) : ℝ) * g u v := Fintype.sum_prod_type _
      _ = ∑ u : V, ∑ v : V, if u ≠ v then (fib (a, b) : ℝ) * g u v else 0 :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              by_cases huv : u = v
              · subst huv; simp [hfib_diag u]
              · simp [huv, ← hfib_const u v huv]
      _ = ∑ u : V, ∑ v ∈ Finset.univ.erase u, (fib (a, b) : ℝ) * g u v :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext v; simp [ne_comm]) fun _ _ ↦ rfl
      _ = (fib (a, b) : ℝ) * ∑ u : V, ∑ v ∈ Finset.univ.erase u, g u v := by
            simp only [Finset.mul_sum]
  have h1 := hsum_gen (fun _ _ ↦ (1 : ℝ))
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hcard2 : ∑ u : V, ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (Fintype.card V : ℝ) - 1) fun u _ ↦ by
      simp [Finset.card_erase_of_mem (Finset.mem_univ u), Nat.cast_sub hpos],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (∑ _σ : Equiv.Perm V, (1 : ℝ)) = (Fintype.card (Equiv.Perm V) : ℝ) by simp, hcard2] at h1
  rw [hsum_gen f, ← mul_assoc, mul_comm ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)), ← h1]

/-- Sum of squared balanced part sizes over `Fin k`. -/
lemma sum_sq_partSize {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ i : Fin k, (partSize k n i : ℝ) ^ 2 =
      ((n % k : ℕ) : ℝ) * (((n / k : ℕ) : ℝ) + 1) ^ 2 +
        ((k : ℝ) - ((n % k : ℕ) : ℝ)) * ((n / k : ℕ) : ℝ) ^ 2 := by
  have hlt : n % k < k := Nat.mod_lt n hk
  have hcard := card_filter_lt_fin k (n % k) hk hlt.le
  have hcard_c : (Finset.univ.filter fun i : Fin k ↦ ¬ (i : ℕ) < n % k).card = k - n % k := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i : Fin k ↦ (i : ℕ) < n % k)
    rw [Finset.card_univ, Fintype.card_fin, hcard] at htot; omega
  have hcon : ∑ i : Fin k, (partSize k n i : ℝ) ^ 2 =
      ∑ i : Fin k, ((if (i : ℕ) < n % k then (((n / k : ℕ) : ℝ) + 1) ^ 2 else 0) +
        (if ¬ (i : ℕ) < n % k then ((n / k : ℕ) : ℝ) ^ 2 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [partSize_def]; split_ifs <;> simp
  rw [hcon, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, hcard, hcard_c, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (le_of_lt hlt)]

/-- Summing the cut weight over all vertex permutations of a balanced $k$-partition `P₀` equals
`Fintype.card (Equiv.Perm V)` times the balanced complete-graph cut ratio times `totalWeight G w`
(cleared of denominators). -/
theorem sum_perm_kCutWeight_balanced [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) {k : ℕ} (hk : 1 ≤ k) {P₀ : Fin k → Finset V}
    (hP₀ : IsKPartition k P₀) (hcard : ∀ i, (P₀ i).card = partSize k (Fintype.card V) i) :
    ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) =
      (Fintype.card (Equiv.Perm V) : ℝ) *
        (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
          ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) *
        totalWeight G w := by
  let n : ℕ := Fintype.card V
  let M : ℝ := Fintype.card (Equiv.Perm V)
  have htw : ∑ u : V, ∑ v ∈ Finset.univ.erase u, w u v = 2 * totalWeight G w := by
    rw [two_mul_totalWeight_eq_sum_weightedDegree]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [weightedDegree_def, ← vertexWeightTo_erase_self G w Finset.univ u,
        vertexWeightTo_eq_sum hw]
  have hind : ∀ i : Fin k,
      ((n : ℝ) * ((n : ℝ) - 1)) *
          ∑ σ : Equiv.Perm V, inducedWeight G w ((P₀ i).map σ.toEmbedding) =
        ((P₀ i).card : ℝ) * (((P₀ i).card : ℝ) - 1) * M * totalWeight G w := fun i ↦ by
    have hsw : ∑ σ : Equiv.Perm V, inducedWeight G w ((P₀ i).map σ.toEmbedding) =
        (1 / 2 : ℝ) * ∑ a ∈ P₀ i, ∑ b ∈ (P₀ i).erase a, ∑ σ : Equiv.Perm V, w (σ a) (σ b) := by
      have hi_sum : ∀ σ : Equiv.Perm V, inducedWeight G w ((P₀ i).map σ.toEmbedding) =
          (1 / 2 : ℝ) * ∑ a ∈ P₀ i, ∑ b ∈ (P₀ i).erase a, w (σ a) (σ b) := fun σ ↦ by
        rw [inducedWeight_eq_sum hw, Finset.sum_map]
        refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
        rw [Finset.sum_map]; simp only [Equiv.coe_toEmbedding]
        rw [← Finset.add_sum_erase (P₀ i) (fun b ↦ w (σ a) (σ b)) ha, hw.self_eq_zero, zero_add]
      simp_rw [hi_sum, ← Finset.mul_sum]
      refine congrArg ((1 / 2 : ℝ) * ·) ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    have hpos : 1 ≤ (P₀ i).card := Finset.card_pos.mpr (hP₀.nonempty i)
    calc ((n : ℝ) * ((n : ℝ) - 1)) *
            ∑ σ : Equiv.Perm V, inducedWeight G w ((P₀ i).map σ.toEmbedding)
        = (1 / 2 : ℝ) * ∑ a ∈ P₀ i, ∑ b ∈ (P₀ i).erase a,
            ((n : ℝ) * ((n : ℝ) - 1)) * ∑ σ : Equiv.Perm V, w (σ a) (σ b) := by
            rw [hsw, ← mul_assoc, mul_comm ((n : ℝ) * ((n : ℝ) - 1)), mul_assoc]
            refine congrArg ((1 / 2 : ℝ) * ·) ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      _ = (1 / 2 : ℝ) * ∑ a ∈ P₀ i, ∑ _b ∈ (P₀ i).erase a, M * (2 * totalWeight G w) :=
            congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun b hb ↦ by
                rw [sum_perm_eval_pair w (Finset.ne_of_mem_erase hb).symm, htw])
      _ = ((P₀ i).card : ℝ) * (((P₀ i).card : ℝ) - 1) * M * totalWeight G w := by
            have hin : ∑ a ∈ P₀ i, ∑ _b ∈ (P₀ i).erase a, M * (2 * totalWeight G w) =
                ((P₀ i).card : ℝ) * ((((P₀ i).card : ℝ) - 1) * (M * (2 * totalWeight G w))) := by
              rw [Finset.sum_congr rfl (g := fun _ ↦ (((P₀ i).card : ℝ) - 1) *
                  (M * (2 * totalWeight G w))) fun a ha ↦ by
                rw [Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
                  Nat.cast_sub hpos, Nat.cast_one], Finset.sum_const, nsmul_eq_mul]
            rw [hin]; ring
  have hcut : ((n : ℝ) * ((n : ℝ) - 1)) *
      ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) =
      ((n : ℝ) ^ 2 - ∑ i : Fin k, ((P₀ i).card : ℝ) ^ 2) * M * totalWeight G w := by
    have hcut_eq : ∀ σ : Equiv.Perm V,
        kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) =
          totalWeight G w - ∑ i : Fin k, inducedWeight G w ((P₀ i).map σ.toEmbedding) :=
      fun σ ↦ kCutWeight_eq_totalWeight_sub_sum_inducedWeight G w (isKPartition_map_perm hP₀ σ)
    have hsum_ind : ((n : ℝ) * ((n : ℝ) - 1)) *
        ∑ σ : Equiv.Perm V, ∑ i : Fin k, inducedWeight G w ((P₀ i).map σ.toEmbedding) =
        ((∑ i : Fin k, ((P₀ i).card : ℝ) ^ 2) - (n : ℝ)) * M * totalWeight G w := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hind i,
        Finset.sum_congr rfl (g := fun i ↦ (((P₀ i).card : ℝ) ^ 2 - ((P₀ i).card : ℝ)) *
          (M * totalWeight G w)) fun i _ ↦ by ring,
        ← Finset.sum_mul, Finset.sum_sub_distrib,
        show ∑ i : Fin k, ((P₀ i).card : ℝ) = n by exact_mod_cast hP₀.sum_card]
      ring
    have hsplit : ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) =
        M * totalWeight G w -
          ∑ σ : Equiv.Perm V, ∑ i : Fin k, inducedWeight G w ((P₀ i).map σ.toEmbedding) := by
      simp_rw [hcut_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    rw [hsplit, mul_sub, hsum_ind]; ring
  have hsq : ∑ i : Fin k, ((P₀ i).card : ℝ) ^ 2 =
      ((n % k : ℕ) : ℝ) * (((n / k : ℕ) : ℝ) + 1) ^ 2 +
        ((k : ℝ) - ((n % k : ℕ) : ℝ)) * ((n / k : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hcard i]]; exact sum_sq_partSize (by omega) n
  have hn_eq : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n k).symm
  have hpoly : (k : ℝ) * ((n : ℝ) ^ 2 - ∑ i : Fin k, ((P₀ i).card : ℝ) ^ 2) =
      ((k : ℝ) - 1) * (n : ℝ) ^ 2 - ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) := by
    rw [hsq, hn_eq]; ring
  calc ((k : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) *
        ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding)
      = (k : ℝ) * (((n : ℝ) * ((n : ℝ) - 1)) *
          ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding)) := by ring
    _ = M * ((k : ℝ) * ((n : ℝ) ^ 2 - ∑ i : Fin k, ((P₀ i).card : ℝ) ^ 2)) * totalWeight G w := by
          rw [hcut]; ring
    _ = M * (((k : ℝ) - 1) * (n : ℝ) ^ 2 -
          ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ))) * totalWeight G w := by rw [hpoly]

/-- Every edge-weighted graph of order `n ≥ k ≥ 2` admits a balanced $k$-partition with part sizes
`partSize k n` and cut weight at least the balanced complete-graph cut ratio times
`totalWeight G w`. -/
theorem exists_balanced_kPartition_cutWeight_ge [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ X : Fin k → Finset V,
      IsKPartition k X ∧
        (∀ i, (X i).card = partSize k (Fintype.card V) i) ∧
        (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
          ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) /
            ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
          totalWeight G w ≤ kCutWeight G w X := by
  classical
  obtain ⟨P₀, hP₀, hcard⟩ := exists_isKPartition_partSize (V := V) (by omega) hkn
  have hsum := sum_perm_kCutWeight_balanced hw (by omega) hP₀ hcard
  let B : ℝ := (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
      ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) /
        ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * totalWeight G w
  have hden_pos := den_pos hk2 (hk2.trans hkn)
  by_contra! hlt
  have hstrict : ∑ σ : Equiv.Perm V, kCutWeight G w (fun i ↦ (P₀ i).map σ.toEmbedding) <
      (Fintype.card (Equiv.Perm V) : ℝ) * B := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hlt _
      (isKPartition_map_perm hP₀ σ) fun i ↦ by rw [Finset.card_map, hcard i]
  have hmul := mul_lt_mul_of_pos_left hstrict hden_pos
  have hrhs : ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
      ((Fintype.card (Equiv.Perm V) : ℝ) * B) = (Fintype.card (Equiv.Perm V) : ℝ) *
        (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
          ((Fintype.card V % k : ℕ) : ℝ) * ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ))) *
        totalWeight G w := by
    dsimp only [B]
    rw [← mul_assoc, mul_comm _ (Fintype.card (Equiv.Perm V) : ℝ),
      mul_assoc (Fintype.card (Equiv.Perm V) : ℝ), ← mul_assoc _ _ (totalWeight G w),
      mul_div_cancel₀ _ hden_pos.ne']
    ring
  rw [hsum, hrhs] at hmul
  exact lt_irrefl _ hmul

/-- Balanced cut lower bound for bipartitions: every edge-weighted graph of order `n ≥ 2` admits
a bipartition with cut weight at least `(1 / 2 + 1 / (2 * (n - t))) * totalWeight G w`, where
`t = 1` if `n` is even and `t = 0` otherwise. -/
theorem balancedCut_bipartition [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 2 ≤ Fintype.card V) :
    let t : ℝ := if Even (Fintype.card V) then 1 else 0
    ∃ X : Fin 2 → Finset V,
      IsKPartition 2 X ∧
        (1 / 2 + 1 / (2 * ((Fintype.card V : ℝ) - t))) * totalWeight G w ≤ kCutWeight G w X := by
  intro t
  obtain ⟨X, hX, _, hle⟩ := exists_balanced_kPartition_cutWeight_ge hw (k := 2) le_rfl hn
  refine ⟨X, hX, ?_⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hn1_pos := sub_one_pos hn
  have hcoeff : (1 / 2 + 1 / (2 * ((Fintype.card V : ℝ) - t))) =
      (((2 : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V % 2 : ℕ) : ℝ) * ((2 : ℝ) - ((Fintype.card V % 2 : ℕ) : ℝ))) /
          ((2 : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    dsimp only [t]
    by_cases he : Even (Fintype.card V)
    · rw [ite_eq_left he, Nat.even_iff.mp he]; field_simp; ring
    · rw [ite_eq_right he, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)]; field_simp; ring
  rwa [hcoeff]

/-- Every maximum $2$-cut of a graph of order `n ≥ 2` has weight at least
`(1 / 2 + 1 / (2 * (n - t))) * totalWeight G w`. -/
theorem IsMaxKCut.bipartition_cutWeight_ge [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 2 ≤ Fintype.card V) {X : Fin 2 → Finset V}
    (hmax : IsMaxKCut G w 2 X) :
    let t : ℝ := if Even (Fintype.card V) then 1 else 0
    (1 / 2 + 1 / (2 * ((Fintype.card V : ℝ) - t))) * totalWeight G w ≤ kCutWeight G w X := by
  intro t; obtain ⟨Y, hY, hle⟩ := balancedCut_bipartition hw hn; exact hle.trans (hmax.le hY)

private lemma bipartition_avg_le_balanced_coeff {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 + 1 / (2 * (n : ℝ))) ≤
      (1 / 2 + 1 / (2 * ((n : ℝ) - if Even n then (1 : ℝ) else 0))) := by
  have : (0 : ℝ) < n := by positivity
  have := sub_one_pos hn
  split_ifs <;> gcongr <;> linarith

/-- Every edge-weighted graph of order `n ≥ 2` admits a bipartition of weight at least
`totalWeight G w / 2 + avgWeightedDegree G w / 4`. -/
theorem bipartition_cutWeight_ge_avg [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 2 ≤ Fintype.card V) :
    ∃ X : Fin 2 → Finset V,
      IsKPartition 2 X ∧ totalWeight G w / 2 + avgWeightedDegree G w / 4 ≤ kCutWeight G w X := by
  obtain ⟨X, hX, hle⟩ := balancedCut_bipartition hw hn
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg : totalWeight G w / 2 + avgWeightedDegree G w / 4 =
      (1 / 2 + 1 / (2 * (Fintype.card V : ℝ))) * totalWeight G w := by
    rw [avgWeightedDegree_def]; field_simp; ring
  exact ⟨X, hX, havg ▸ (mul_le_mul_of_nonneg_right (bipartition_avg_le_balanced_coeff hn)
    (totalWeight_nonneg hw)).trans hle⟩

/-- Every maximum $2$-cut of a graph of order `n ≥ 2` has weight at least
`totalWeight G w / 2 + avgWeightedDegree G w / 4`. -/
theorem IsMaxKCut.bipartition_cutWeight_ge_avg [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 2 ≤ Fintype.card V) {X : Fin 2 → Finset V}
    (hmax : IsMaxKCut G w 2 X) :
    totalWeight G w / 2 + avgWeightedDegree G w / 4 ≤ kCutWeight G w X :=
  let ⟨_, hY, hle⟩ := Papers.arxiv_2507_05827.bipartition_cutWeight_ge_avg hw hn
  hle.trans (hmax.le hY)

/-- The slack factor in the general $k$-cut lower bound:
`((k - 2)^2) / (4 (n - 1) (k - 1))` for even `k`, and `(k - 3) / (4 (n - 1))` for odd `k`. -/
noncomputable def kCutSlackFactor (k n : ℕ) : ℝ :=
  if Even k then ((k : ℝ) - 2) ^ 2 / (4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))
  else ((k : ℝ) - 3) / (4 * ((n : ℝ) - 1))

lemma kCutSlackFactor_def (k n : ℕ) :
    kCutSlackFactor k n =
      if Even k then ((k : ℝ) - 2) ^ 2 / (4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))
      else ((k : ℝ) - 3) / (4 * ((n : ℝ) - 1)) := by
  rw [kCutSlackFactor]

/-- Slack factor formula in the even-`k` case. -/
lemma kCutSlackFactor_even {k : ℕ} (hk : Even k) (n : ℕ) :
    kCutSlackFactor k n = ((k : ℝ) - 2) ^ 2 / (4 * ((n : ℝ) - 1) * ((k : ℝ) - 1)) := by
  rw [kCutSlackFactor_def]; exact ite_eq_left hk

/-- Slack factor formula in the odd-`k` case. -/
lemma kCutSlackFactor_odd {k : ℕ} (hk : Odd k) (n : ℕ) :
    kCutSlackFactor k n = ((k : ℝ) - 3) / (4 * ((n : ℝ) - 1)) := by
  rw [kCutSlackFactor_def]; exact ite_eq_right (Nat.not_even_iff_odd.mpr hk)

/-- The general $k$-cut lower bound expression
`((k - 1) / k) * W + ((k - 1) / (2 * k)) * (1 - kCutSlackFactor k n) * d`. -/
noncomputable def kCutLowerBound (k n : ℕ) (W d : ℝ) : ℝ :=
  ((k : ℝ) - 1) / k * W + ((k : ℝ) - 1) / (2 * k) * (1 - kCutSlackFactor k n) * d

lemma kCutLowerBound_def (k n : ℕ) (W d : ℝ) :
    kCutLowerBound k n W d =
      ((k : ℝ) - 1) / k * W + ((k : ℝ) - 1) / (2 * k) * (1 - kCutSlackFactor k n) * d := by
  rw [kCutLowerBound]

/-- Expanded $k$-cut lower bound in the even-`k` case. -/
lemma kCutLowerBound_even {k : ℕ} (hk : Even k) (n : ℕ) (W d : ℝ) :
    kCutLowerBound k n W d =
      ((k : ℝ) - 1) / k * W +
        ((k : ℝ) - 1) / (2 * k) *
          (1 - ((k : ℝ) - 2) ^ 2 / (4 * ((n : ℝ) - 1) * ((k : ℝ) - 1))) * d := by
  rw [kCutLowerBound_def, kCutSlackFactor_even hk]

/-- Expanded $k$-cut lower bound in the odd-`k` case. -/
lemma kCutLowerBound_odd {k : ℕ} (hk : Odd k) (n : ℕ) (W d : ℝ) :
    kCutLowerBound k n W d =
      ((k : ℝ) - 1) / k * W +
        ((k : ℝ) - 1) / (2 * k) * (1 - ((k : ℝ) - 3) / (4 * ((n : ℝ) - 1))) * d := by
  rw [kCutLowerBound_def, kCutSlackFactor_odd hk]

/-- For `k ≥ 2` and `n ≥ 2`, the slack factor vanishes if and only if `k = 2` or `k = 3`. -/
theorem kCutSlackFactor_eq_zero_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    kCutSlackFactor k n = 0 ↔ k = 2 ∨ k = 3 := by
  have hk1_pos := sub_one_pos hk
  have hn1_pos := sub_one_pos hn
  by_cases he : Even k
  · have hden : 4 * ((n : ℝ) - 1) * ((k : ℝ) - 1) ≠ 0 := by positivity
    rw [kCutSlackFactor_even he, div_eq_zero_iff]
    simp only [hden, or_false, sq_eq_zero_iff, sub_eq_zero]
    refine ⟨fun h ↦ Or.inl (by exact_mod_cast h), ?_⟩
    rintro (rfl | rfl) <;> [norm_num; exact absurd he (by decide)]
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    have hden : 4 * ((n : ℝ) - 1) ≠ 0 := by positivity
    rw [kCutSlackFactor_odd ho, div_eq_zero_iff]
    simp only [hden, or_false, sub_eq_zero]
    refine ⟨fun h ↦ Or.inr (by exact_mod_cast h), ?_⟩
    rintro (rfl | rfl) <;> [exact absurd ho (by decide); norm_num]

private lemma kCutLowerBound_eq_ratio_mul {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (W : ℝ) :
    kCutLowerBound k n W (2 * W / n) =
      (((k : ℝ) - 1) * (n : ℝ) ^ 2 - ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ))) /
        ((k : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * W := by
  have : (0 : ℝ) < k := by positivity
  have : (0 : ℝ) < n := by positivity
  have := sub_one_pos hk; have := sub_one_pos hn
  by_cases he : Even k
  · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    rw [kCutLowerBound_even he, show k / 2 = m from by omega]; field_simp; rw [hk_cast]; ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [kCutLowerBound_odd ⟨m, hm⟩, show k / 2 = m from by omega]; field_simp; rw [hk_cast]; ring

/-- Quadratic upper bound `(n % k) * (k - n % k) ≤ (k / 2) * (k - k / 2)`. -/
lemma mod_mul_sub_le_half (k n : ℕ) :
    ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) ≤
      ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) := by
  by_cases he : Even k
  · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    rw [show k / 2 = m from by omega, hk_cast]; nlinarith [sq_nonneg ((m : ℝ) - ((n % k : ℕ) : ℝ))]
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    have hne : 2 * (m : ℤ) + 1 - 2 * ((n % k : ℕ) : ℤ) ≠ 0 := by omega
    have hreal : (1 : ℝ) ≤ (2 * (m : ℝ) + 1 - 2 * ((n % k : ℕ) : ℝ)) ^ 2 := by
      exact_mod_cast show (1 : ℤ) ≤ (2 * (m : ℤ) + 1 - 2 * ((n % k : ℕ) : ℤ)) ^ 2 by
        rcases Int.lt_or_gt_of_ne hne with h | h <;> nlinarith
    rw [show k / 2 = m from by omega, hk_cast]; linarith

/-- Equality characterization in `mod_mul_sub_le_half`:
`(n % k) * (k - n % k) = (k / 2) * (k - k / 2)` iff `n % k = k / 2` or `n % k = (k + 1) / 2`. -/
lemma mod_mul_sub_eq_half_iff (k n : ℕ) :
    ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ)) =
        ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) ↔
      n % k = k / 2 ∨ n % k = (k + 1) / 2 := by
  let t : ℕ := n % k
  change (t : ℝ) * ((k : ℝ) - (t : ℝ)) =
      ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) ↔ t = k / 2 ∨ t = (k + 1) / 2
  by_cases he : Even k
  · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    rw [show k / 2 = m from by omega, show (k + 1) / 2 = m from by omega, hk_cast]
    refine ⟨fun heq ↦ Or.inl (by exact_mod_cast (by
      linarith [sq_eq_zero_iff.mp (by linarith : ((m : ℝ) - (t : ℝ)) ^ 2 = 0)] :
      (t : ℝ) = (m : ℝ))), fun h ↦ by rcases h with ht | ht <;> rw [ht]⟩
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [show k / 2 = m from by omega, show (k + 1) / 2 = m + 1 from by omega, hk_cast]
    constructor
    · intro heq
      rcases sq_eq_one_iff.mp (by linarith : (2 * (m : ℝ) + 1 - 2 * (t : ℝ)) ^ 2 = 1) with
        h1 | h1
      · left; exact_mod_cast (by linarith : (t : ℝ) = (m : ℝ))
      · right; exact_mod_cast (by linarith : (t : ℝ) = (m : ℝ) + 1)
    · rintro (ht | ht)
      · rw [ht]
      · rw [ht]; push_cast; ring

private lemma balanced_ratio_ge_lowerBound {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) {W : ℝ}
    (hW : 0 ≤ W) :
    kCutLowerBound k n W (2 * W / n) ≤
      (((k : ℝ) - 1) * (n : ℝ) ^ 2 -
        ((n % k : ℕ) : ℝ) * ((k : ℝ) - ((n % k : ℕ) : ℝ))) /
          ((k : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * W := by
  rw [kCutLowerBound_eq_ratio_mul hk hn W]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (den_pos hk hn).le) hW
  linarith [mod_mul_sub_le_half k n]

/-- Ratio form of `kCutLowerBound` evaluated at `totalWeight G w` and `avgWeightedDegree G w`. -/
lemma kCutLowerBound_avg_eq [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) =
      (((k : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 -
        ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ))) /
          ((k : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        totalWeight G w := by
  rw [avgWeightedDegree_def]; exact kCutLowerBound_eq_ratio_mul hk (hk.trans hkn) _

/-- Every edge-weighted graph of order `n ≥ k ≥ 2` admits a balanced $k$-partition `X` with part
sizes `partSize k n` and `kCutWeight` at least `kCutLowerBound k n (totalWeight G w)
(avgWeightedDegree G w)`. -/
theorem balanced_kPartition_cutWeight_ge_lowerBound [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ X : Fin k → Finset V,
      IsKPartition k X ∧
        (∀ i, (X i).card = partSize k (Fintype.card V) i) ∧
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) ≤
          kCutWeight G w X := by
  obtain ⟨X, hX, hcard, hle⟩ := exists_balanced_kPartition_cutWeight_ge hw hk2 hkn
  refine ⟨X, hX, hcard, ?_⟩
  rw [avgWeightedDegree_def]
  exact (balanced_ratio_ge_lowerBound hk2 (hk2.trans hkn) (totalWeight_nonneg hw)).trans hle

/-- Every edge-weighted graph of order `n ≥ k ≥ 2` admits a $k$-partition of weight at least
`kCutLowerBound k n (totalWeight G w) (avgWeightedDegree G w)`. -/
theorem kCut_lower_bound [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ X : Fin k → Finset V,
      IsKPartition k X ∧
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) ≤
          kCutWeight G w X := by
  obtain ⟨X, hX, _, hle⟩ := balanced_kPartition_cutWeight_ge_lowerBound hw hk2 hkn
  exact ⟨X, hX, hle⟩

/-- Every maximum $k$-cut of a graph of order `n ≥ k ≥ 2` has weight at least
`kCutLowerBound k n (totalWeight G w) (avgWeightedDegree G w)`. -/
theorem IsMaxKCut.kCutWeight_ge_lowerBound [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    {X : Fin k → Finset V} (hmax : IsMaxKCut G w k X) :
    kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) ≤
      kCutWeight G w X := by
  obtain ⟨Y, hY, hle⟩ := kCut_lower_bound hw hk2 hkn; exact hle.trans (hmax.le hY)

/-- Every edge-weighted graph of order `n ≥ 3` admits a $3$-partition of weight at least
`2 * totalWeight G w / 3 + avgWeightedDegree G w / 3`. -/
theorem max_three_cut [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (hn : 3 ≤ Fintype.card V) :
    ∃ X : Fin 3 → Finset V,
      IsKPartition 3 X ∧
        2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w X := by
  obtain ⟨X, hX, hle⟩ := kCut_lower_bound hw (k := 3) (by decide) hn
  refine ⟨X, hX, ?_⟩
  have hslack : kCutSlackFactor 3 (Fintype.card V) = 0 :=
    (kCutSlackFactor_eq_zero_iff (by decide) (by omega)).mpr (Or.inr rfl)
  have hlb : kCutLowerBound 3 (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) =
      2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 := by
    rw [kCutLowerBound_def, hslack]; ring
  rwa [hlb] at hle

/-- Every maximum $3$-cut of a graph of order `n ≥ 3` has weight at least
`2 * totalWeight G w / 3 + avgWeightedDegree G w / 3`. -/
theorem IsMaxKCut.three_cut_ge [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (hn : 3 ≤ Fintype.card V) {X : Fin 3 → Finset V}
    (hmax : IsMaxKCut G w 3 X) :
    2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 ≤ kCutWeight G w X := by
  obtain ⟨Y, hY, hle⟩ := max_three_cut hw hn; exact hle.trans (hmax.le hY)

end BalancedPartitionsAndCutBounds

end Papers.arxiv_2507_05827
