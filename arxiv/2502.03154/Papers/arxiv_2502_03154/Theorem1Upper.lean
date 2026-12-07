module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_03154.Defs
public import TauCeti.NumberTheory.Height.House

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2502_03154.SeriesAux
import Papers.arxiv_2502_03154.Theorem1UpperAux
import Papers.arxiv_2502_03154.Theorem1UpperLarge

/-!
# Upper Bound Estimate for Single-Sequence Infinite Products

This module formalizes Case 3 and the final assembly of the upper bound lemma for single-sequence
infinite products in Section 3 of *Infinite products with algebraic numbers* by Simon Kristensen
and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under standard Lean axioms.

The proof combines `Theorem1UpperLarge` (Cases 1 and 2, where `x_n ≥ 2 ^ n` eventually) with
Case 3 (`x_n < 2 ^ n` infinitely often and `limsup H_n > 1`), proved here via minimal jump
extraction on intervals `[k₂, k₁)` and splitting the tail at `k₁`.

## Main declarations

- `Papers.arxiv_2502_03154.lemma_upper_bound_1_abs`: infinitely-many-indices upper bound with
  absolute values inside the tail sum `∑' k, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖`.
- `Papers.arxiv_2502_03154.liminf_upper_bound_1_abs`: `Filter.liminf = 0` corollary for the
  absolute tail sum.
- `Papers.arxiv_2502_03154.lemma_upper_bound_1_lt`: infinitely-many-indices upper bound for
  `‖∑' k, (b (N + k + 1) : ℂ) / α (N + k + 1)‖`.
- `Papers.arxiv_2502_03154.lemma_upper_bound_1`: `Filter.liminf = 0` upper bound for
  `‖∑' k, (b (N + k + 1) : ℂ) / α (N + k + 1)‖`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 3):
  - Lemma 16 (`lem:upper bound 1`, lines 445–851): `lemma_upper_bound_1_abs`,
    `liminf_upper_bound_1_abs`, `lemma_upper_bound_1_lt`, `lemma_upper_bound_1`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

private lemma caseC_part_S1 {D : ℕ} (hD : 1 ≤ D) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {α : ℕ → ℂ} {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n)
    {N₀ k₂ N k₁ : ℕ} (hk₂_ge_4 : 4 ≤ k₂) (hNk₂ : k₂ ≤ N) (hNk₁ : N < k₁) (hN_ge_N₀ : N₀ ≤ N)
    (hIco : ∀ N k : ℕ, N₀ ≤ N → N + 1 ≤ k →
      (∀ n ∈ Finset.Ico (N + 1) k, (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
        b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)) →
      ∑ n ∈ Finset.Ico (N + 1) k, b n / x n ≤
        (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1))
    (hbetween : ∀ n ∈ Finset.Ico (N + 1) k₁, (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
      b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a))
    (hE_pos : ∀ n, 1 ≤ n → (0 : ℝ) < (towerExp α D n : ℝ))
    (hE_succ : (towerExp α D (N + 1) : ℝ) =
      ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerWeight α D N : ℝ))
    (hE1_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D (N + 1) : ℝ))
    (hN_jump : ∀ j ∈ Finset.Icc k₂ N,
      (1 + 1 / ((N + 1 : ℕ) : ℝ) ^ 2) * (x j) ^ (1 / (towerExp α D j : ℝ)) <
        (x (N + 1)) ^ (1 / (towerExp α D (N + 1) : ℝ)))
    (hsum_pre : ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n) ≤ (N : ℝ) ^ 2)
    (hsum_mid : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
      (4 / (k₂ : ℝ)) * (towerExp α D (N + 1) : ℝ))
    (hDD_N2_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤
      (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / (2 : ℝ) ^ (N - 1)))
    (hterm1_E : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
      (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ (N - 1)) ^ (1 - a)))
    {C_p1 C_p2 δ : ℝ} (hδ : 0 < δ) (hCp1_128 : 128 ≤ C_p1)
    (hCp2_δ1 : 32 * (|Real.logb 2 (δ / 2)| + 1) ≤ C_p2)
    (hCp2_8T : 8 * max 1 ((2 * a) ^ (1 / (1 - a))) ≤ C_p2)
    (hp1 : C_p1 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ ((2 : ℝ) ^ (N - 1)) ^ (1 - a))
    (hp2 : C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ (2 : ℝ) ^ (N - 1)) :
    ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
        ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
      (∑ n ∈ Finset.Ico (N + 1) k₁, b n / x n) < δ / 2 := by
  have hN1 : 1 ≤ N := by omega
  let H : ℕ → ℝ := fun n ↦ (x n) ^ (1 / (towerExp α D n : ℝ))
  have hlogH (n : ℕ) (hn : 1 ≤ n) :
      Real.logb 2 (H n) = Real.logb 2 (x n) / (towerExp α D n : ℝ) := by
    dsimp only [H]
    rw [Real.logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans_le (hx1 n hn))]
    ring
  have hH1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ H n := one_le_rpow (hx1 n hn) (by positivity)
  set T₂ : ℝ := max 1 ((2 * a) ^ (1 / (1 - a)))
  have hT₂_ge1 : 1 ≤ T₂ := le_max_left _ _
  have hanti2 := antitoneOn_mul_rpow_sub_mul ha0 ha1 zero_lt_two zero_lt_one
  simp only [div_one, one_mul] at hanti2
  have hN1sq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((N : ℝ) ^ 2 + 1) := by
    have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [this]
    linarith [sq_nonneg (N : ℝ), sq_nonneg ((N : ℝ) - 1)]
  have hN2_le_sq : (N : ℝ) ^ 2 + 1 ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by
    have h1 : 1 ≤ (N : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (N : ℝ)]
    simpa [pow_one] using pow_le_pow_right₀ h1 (by omega : 1 ≤ 2)
  have hN1sq_le_sq : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((N : ℝ) ^ 2 + 1) ^ 2 :=
    hN1sq.trans (mul_le_mul_of_nonneg_left hN2_le_sq (by norm_num))
  have h1_le_N1sq : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    simpa using pow_le_pow_left₀ zero_le_one h1 2
  have hsum_all_split : ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) =
      (∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n)) +
      (∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n)) := by
    have hU : Finset.Icc 1 N = Finset.Icc 1 (k₂ - 1) ∪ Finset.Icc k₂ N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hD_disj : Disjoint (Finset.Icc 1 (k₂ - 1)) (Finset.Icc k₂ N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
    rw [hU, Finset.sum_union hD_disj]
  set P_N : ℝ := ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
      ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N)
  have hprod_eq : ∏ n ∈ Finset.Icc 1 N, x n = (2 : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) :=
    prod_Icc_eq_two_rpow_sum_logb fun n hn ↦ zero_lt_one.trans_le (hx1 n (Finset.mem_Icc.mp hn).1)
  have hPN_eq : P_N = (2 : ℝ) ^ (((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 *
        (Real.logb 2 (x N)) ^ a +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) := by
    dsimp only [P_N]
    rw [hprod_eq, ← rpow_add zero_lt_two, ← rpow_natCast, ← rpow_mul zero_le_two]
    congr 1; ring
  have hS₁_le := hIco N k₁ hN_ge_N₀ (by omega) hbetween
  set L : ℝ := Real.logb 2 (x (N + 1))
  let hne : (Finset.Icc k₂ N).Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨hNk₂, le_rfl⟩⟩
  set M_H : ℝ := (Finset.Icc k₂ N).sup' hne H
  have hMH_ge1 : 1 ≤ M_H :=
    (hH1 N hN1).trans (Finset.le_sup' H (Finset.mem_Icc.mpr ⟨hNk₂, le_rfl⟩))
  have hHN1_gt : (1 + 1 / ((N + 1 : ℕ) : ℝ) ^ 2) * M_H < H (N + 1) := by
    obtain ⟨j, hj, hsup_eq⟩ := Finset.exists_mem_eq_sup' hne H
    dsimp only [M_H]
    rw [hsup_eq]
    exact hN_jump j hj
  have hlog_HN1 : 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) + Real.logb 2 M_H ≤
      Real.logb 2 (H (N + 1)) := by
    have hpos1 : 0 < 1 + 1 / ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hposM : 0 < M_H := zero_lt_one.trans_le hMH_ge1
    have h1 := Real.logb_le_logb_of_le one_lt_two (mul_pos hpos1 hposM) hHN1_gt.le
    rw [Real.logb_mul hpos1.ne' hposM.ne'] at h1
    have hinv_le1 : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr h1_le_N1sq
    have h2 := logb_two_one_add_ge_half (by positivity) hinv_le1
    linarith [show 1 / ((N + 1 : ℕ) : ℝ) ^ 2 / 2 = 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) by ring]
  have hsum_mid_le_WM : ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
      (towerWeight α D N : ℝ) * Real.logb 2 M_H := by
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc k₂ N) :
        Real.logb 2 (x n) ≤ ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * Real.logb 2 M_H := by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hEn := hE_pos n hn1
      have hDpow : (1 : ℝ) ≤ (D ^ (N - n) : ℕ) := by exact_mod_cast Nat.one_le_pow (N - n) D hD
      have hlog_le : Real.logb 2 (H n) ≤ Real.logb 2 M_H :=
        Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le (hH1 n hn1))
          (Finset.le_sup' H hn)
      rw [hlogH n hn1, div_le_iff₀ hEn] at hlog_le
      calc Real.logb 2 (x n) ≤ Real.logb 2 M_H * (towerExp α D n : ℝ) := hlog_le
        _ = (towerExp α D n : ℝ) * Real.logb 2 M_H := mul_comm _ _
        _ ≤ ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * Real.logb 2 M_H := by
            rw [Nat.cast_mul]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hEn.le hDpow)
              (Real.logb_nonneg one_lt_two hMH_ge1)
    calc ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n)
        ≤ ∑ n ∈ Finset.Icc k₂ N, ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * Real.logb 2 M_H :=
          Finset.sum_le_sum hterm
      _ = ((∑ n ∈ Finset.Icc k₂ N, D ^ (N - n) * towerExp α D n : ℕ) : ℝ) * Real.logb 2 M_H := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (towerWeight α D N : ℝ) * Real.logb 2 M_H := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.logb_nonneg one_lt_two hMH_ge1)
          have hsub : Finset.Icc k₂ N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by omega)
          exact_mod_cast (Finset.sum_le_sum_of_subset hsub).trans
            (sum_towerExp_le_towerWeight α D N)
  set T_exp : ℝ := (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n)
  have hT_le_L : T_exp ≤ L := by
    have hL_eq : L = (towerExp α D (N + 1) : ℝ) * Real.logb 2 (H (N + 1)) := by
      dsimp only [L]
      rw [hlogH (N + 1) (by omega)]
      have hne := (hE_pos (N + 1) (by omega)).ne'
      field_simp [hne]
    rw [hL_eq]
    have h1 := mul_le_mul_of_nonneg_left hlog_HN1 (Nat.cast_nonneg (towerExp α D (N + 1)))
    rw [mul_add, mul_one_div] at h1
    have h2 : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
        (towerExp α D (N + 1) : ℝ) * Real.logb 2 M_H := by
      rw [hE_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_mid_le_WM (Nat.cast_nonneg _)
    dsimp only [T_exp]
    linarith
  have hT_ge_T₂ : T₂ ≤ T_exp := by
    have h1 : T₂ * (2 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤ (towerExp α D (N + 1) : ℝ) := by
      have hT₂_pos : 0 ≤ T₂ := zero_le_one.trans hT₂_ge1
      calc T₂ * (2 * ((N + 1 : ℕ) : ℝ) ^ 2)
          ≤ T₂ * (8 * ((N : ℝ) ^ 2 + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hN1sq_le_sq]) hT₂_pos
        _ = (8 * T₂) * ((N : ℝ) ^ 2 + 1) ^ 2 := by ring
        _ ≤ C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 := mul_le_mul_of_nonneg_right hCp2_8T (by positivity)
        _ ≤ (2 : ℝ) ^ (N - 1) := hp2
        _ ≤ (towerExp α D (N + 1) : ℝ) := hE1_ge
    have h2 : T₂ ≤ (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr h1
    have h3 : 0 ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun n hn ↦
        Real.logb_nonneg one_lt_two (hx1 n (by have := (Finset.mem_Icc.mp hn).1; omega)))
    linarith
  have hT_le_2E : T_exp ≤ 2 * (towerExp α D (N + 1) : ℝ) := by
    have h4k : 4 / (k₂ : ℝ) ≤ 1 := by
      have : (4 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂_ge_4
      exact (div_le_one (by linarith)).mpr this
    have hdiv_le : (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤
        (towerExp α D (N + 1) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by linarith [h1_le_N1sq])
    have hmid_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
        (towerExp α D (N + 1) : ℝ) :=
      hsum_mid.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h4k)
    linarith
  have hanti_L : 2 * L ^ a - L ≤ 2 * T_exp ^ a - T_exp :=
    hanti2 hT_ge_T₂ (hT_ge_T₂.trans hT_le_L) hT_le_L
  set Expo₁ : ℝ := ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) +
      (2 * L ^ a - L)
  have hExpo₁_lt : Expo₁ < Real.logb 2 (δ / 2) := by
    have hE1_pos := hE_pos (N + 1) (by omega)
    have h128_pow : 128 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ ((2 : ℝ) ^ (N - 1)) ^ (1 - a) :=
      (mul_le_mul_of_nonneg_right hCp1_128 (by positivity)).trans hp1
    have h128_2pow : 128 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ (2 : ℝ) ^ (N - 1) := by
      have hle : ((2 : ℝ) ^ (N - 1)) ^ (1 - a) ≤ (2 : ℝ) ^ (N - 1) := by
        nth_rw 2 [← rpow_one ((2 : ℝ) ^ (N - 1))]
        exact rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
      exact h128_pow.trans hle
    have hprod_8N : (N : ℝ) ^ 2 * (8 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤
        128 * ((N : ℝ) ^ 2 + 1) ^ 2 := by
      calc (N : ℝ) ^ 2 * (8 * ((N + 1 : ℕ) : ℝ) ^ 2)
          ≤ ((N : ℝ) ^ 2 + 1) * (32 * ((N : ℝ) ^ 2 + 1)) :=
            mul_le_mul (by linarith) (by linarith [hN1sq]) (by positivity) (by positivity)
        _ = 32 * ((N : ℝ) ^ 2 + 1) ^ 2 := by ring
        _ ≤ 128 * ((N : ℝ) ^ 2 + 1) ^ 2 := by linarith [sq_nonneg ((N : ℝ) ^ 2 + 1)]
    have ht1 : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
        (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have hdiv : (N : ℝ) ^ 2 / ((2 : ℝ) ^ (N - 1)) ^ (1 - a) ≤
          1 / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hprod_8N.trans h128_pow
      exact hterm1_E.trans
        ((mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans_eq (mul_one_div _ _))
    have ht2 : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n) ≤
        (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have h1 : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n) ≤
          ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_pre (Nat.cast_nonneg _)
      have hdiv : (N : ℝ) ^ 2 / (2 : ℝ) ^ (N - 1) ≤ 1 / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hprod_8N.trans h128_2pow
      exact (h1.trans hDD_N2_le).trans
        ((mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans_eq (mul_one_div _ _))
    have ht3 : 2 * T_exp ^ a ≤ (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have h2a_le : (2 : ℝ) ^ a ≤ 2 := by
        nth_rw 2 [← rpow_one (2 : ℝ)]
        exact rpow_le_rpow_of_exponent_le one_le_two ha1.le
      have hpow : 32 * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ (towerExp α D (N + 1) : ℝ) ^ (1 - a) := by
        have h1 : 32 * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 128 * ((N : ℝ) ^ 2 + 1) ^ 2 := by
          linarith [hN1sq_le_sq]
        exact h1.trans (h128_pow.trans
          (rpow_le_rpow (by positivity) hE1_ge (sub_pos.mpr ha1).le))
      have hT_nn : 0 ≤ T_exp := (zero_le_one.trans hT₂_ge1).trans hT_ge_T₂
      have hmul : 8 * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * T_exp ^ a) ≤ (towerExp α D (N + 1) : ℝ) := by
        calc 8 * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * T_exp ^ a)
            ≤ 8 * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * (2 * (towerExp α D (N + 1) : ℝ)) ^ a) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (rpow_le_rpow hT_nn hT_le_2E ha0.le) zero_le_two)
                (by positivity)
          _ = (16 * (2 : ℝ) ^ a * ((N + 1 : ℕ) : ℝ) ^ 2) * (towerExp α D (N + 1) : ℝ) ^ a := by
              rw [mul_rpow zero_le_two hE1_pos.le]; ring
          _ ≤ (32 * ((N + 1 : ℕ) : ℝ) ^ 2) * (towerExp α D (N + 1) : ℝ) ^ a :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by positivity)
          _ ≤ (towerExp α D (N + 1) : ℝ) ^ (1 - a) * (towerExp α D (N + 1) : ℝ) ^ a :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (towerExp α D (N + 1) : ℝ) := by rw [← rpow_add hE1_pos, sub_add_cancel, rpow_one]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hExpo_neg : Expo₁ ≤ -(towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [Expo₁]
      rw [hsum_all_split, mul_add]
      have hsplit : (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) -
          (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) -
          (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) -
          (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) =
          (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by ring
      have hT_def : T_exp = (towerExp α D (N + 1) : ℝ) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) +
          ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) := rfl
      have hneg_div : -(towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) =
          -((towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2)) := by ring
      linarith
    have hbig_neg : |Real.logb 2 (δ / 2)| + 1 ≤
        (towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have hmul : (|Real.logb 2 (δ / 2)| + 1) * (8 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤
          (towerExp α D (N + 1) : ℝ) := by
        have hsq : 8 * ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 32 * ((N : ℝ) ^ 2 + 1) ^ 2 := by
          linarith [hN1sq_le_sq]
        calc (|Real.logb 2 (δ / 2)| + 1) * (8 * ((N + 1 : ℕ) : ℝ) ^ 2)
            ≤ (|Real.logb 2 (δ / 2)| + 1) * (32 * ((N : ℝ) ^ 2 + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (32 * (|Real.logb 2 (δ / 2)| + 1)) * ((N : ℝ) ^ 2 + 1) ^ 2 := by ring
          _ ≤ C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 := mul_le_mul_of_nonneg_right hCp2_δ1 (by positivity)
          _ ≤ (2 : ℝ) ^ (N - 1) := hp2
          _ ≤ (towerExp α D (N + 1) : ℝ) := hE1_ge
      exact (le_div_iff₀ (by positivity)).mpr hmul
    have habs : -|Real.logb 2 (δ / 2)| ≤ Real.logb 2 (δ / 2) := neg_abs_le _
    linarith [show -(towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2) =
      -((towerExp α D (N + 1) : ℝ) / (8 * ((N + 1 : ℕ) : ℝ) ^ 2)) by ring]
  have hxN1_pos : 0 < x (N + 1) := zero_lt_one.trans_le (hx1 (N + 1) (by omega))
  have hPN_nn : 0 ≤ P_N := by rw [hPN_eq]; positivity
  calc P_N * (∑ n ∈ Finset.Ico (N + 1) k₁, b n / x n)
      ≤ P_N * ((2 : ℝ) ^ (2 * L ^ a) / x (N + 1)) :=
        mul_le_mul_of_nonneg_left hS₁_le hPN_nn
    _ = (2 : ℝ) ^ Expo₁ := by
        rw [hPN_eq, show (2 : ℝ) ^ (2 * L ^ a) / x (N + 1) = (2 : ℝ) ^ (2 * L ^ a - L) by
          rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hxN1_pos],
          ← rpow_add zero_lt_two]
    _ < (2 : ℝ) ^ Real.logb 2 (δ / 2) := rpow_lt_rpow_of_exponent_lt one_lt_two hExpo₁_lt
    _ = δ / 2 := rpow_logb zero_lt_two one_lt_two.ne' (by positivity)

private lemma caseC_part_S2 {D : ℕ} (hD : 1 ≤ D) {ε a γ δ C_p1 C_p2 : ℝ}
    (hε : 0 < ε) (hγ : 1 < γ) (hδ : 0 < δ)
    {α : ℕ → ℂ} (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n))
    {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n)
    {k₂ N k₁ : ℕ} (hk₂_ge_4 : 4 ≤ k₂) (hNk₂ : k₂ ≤ N) (hNk₁ : N < k₁)
    (hE_pos : ∀ n, 1 ≤ n → (0 : ℝ) < (towerExp α D n : ℝ))
    (hE1_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D (N + 1) : ℝ))
    (hHk₁ : γ < (x k₁) ^ (1 / (towerExp α D k₁ : ℝ)))
    (hS₂_le : ∑' j : ℕ, b (k₁ + j) / x (k₁ + j) ≤
      (2 + 2 / ε) / (x k₁) ^ (ε / (2 * (2 + ε))))
    (hsum_pre : ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n) ≤ (N : ℝ) ^ 2)
    (hsum_mid : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
      (4 / (k₂ : ℝ)) * (towerExp α D (N + 1) : ℝ))
    (hDD_N2_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤
      (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / (2 : ℝ) ^ (N - 1)))
    (hterm1_E : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
      (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ (N - 1)) ^ (1 - a)))
    (hk₂_cγ : Nat.ceil (24 / ((ε / (2 * (2 + ε))) * Real.logb 2 γ)) + 1 ≤ k₂)
    (hCp1_6c : 6 / ((ε / (2 * (2 + ε))) * Real.logb 2 γ) ≤ C_p1)
    (hCp2_6c : 6 / ((ε / (2 * (2 + ε))) * Real.logb 2 γ) ≤ C_p2)
    (hCp2_δ2 : 2 * (|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1) /
      ((ε / (2 * (2 + ε))) * Real.logb 2 γ) ≤ C_p2)
    (hp1 : C_p1 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ ((2 : ℝ) ^ (N - 1)) ^ (1 - a))
    (hp2 : C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ (2 : ℝ) ^ (N - 1)) :
    ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
        ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
      (∑' j : ℕ, b (k₁ + j) / x (k₁ + j)) < δ / 2 := by
  let H : ℕ → ℝ := fun n ↦ (x n) ^ (1 / (towerExp α D n : ℝ))
  have hlogH (n : ℕ) (hn : 1 ≤ n) :
      Real.logb 2 (H n) = Real.logb 2 (x n) / (towerExp α D n : ℝ) := by
    dsimp only [H]
    rw [Real.logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans_le (hx1 n hn))]
    ring
  have hlogbγ_pos : 0 < Real.logb 2 γ := Real.logb_pos one_lt_two hγ
  set c_γ : ℝ := (ε / (2 * (2 + ε))) * Real.logb 2 γ
  have hc_γ : 0 < c_γ := by positivity
  have hCp1_nn : 0 ≤ C_p1 := (by positivity : 0 ≤ 6 / c_γ).trans hCp1_6c
  have hCp2_nn : 0 ≤ C_p2 := (by positivity : 0 ≤ 6 / c_γ).trans hCp2_6c
  have hN2_le_sq : (N : ℝ) ^ 2 + 1 ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by
    have h1 : 1 ≤ (N : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (N : ℝ)]
    simpa [pow_one] using pow_le_pow_right₀ h1 (by omega : 1 ≤ 2)
  have hsum_all_split : ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) =
      (∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n)) +
      (∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n)) := by
    have hU : Finset.Icc 1 N = Finset.Icc 1 (k₂ - 1) ∪ Finset.Icc k₂ N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hD_disj : Disjoint (Finset.Icc 1 (k₂ - 1)) (Finset.Icc k₂ N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
    rw [hU, Finset.sum_union hD_disj]
  set P_N : ℝ := ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
      ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N)
  have hprod_eq : ∏ n ∈ Finset.Icc 1 N, x n = (2 : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) :=
    prod_Icc_eq_two_rpow_sum_logb fun n hn ↦ zero_lt_one.trans_le (hx1 n (Finset.mem_Icc.mp hn).1)
  have hPN_eq : P_N = (2 : ℝ) ^ (((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 *
        (Real.logb 2 (x N)) ^ a +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) := by
    dsimp only [P_N]
    rw [hprod_eq, ← rpow_add zero_lt_two, ← rpow_natCast, ← rpow_mul zero_le_two]
    congr 1; ring
  have hxk₁_ge : (2 : ℝ) ^ (Real.logb 2 γ * (towerExp α D (N + 1) : ℝ)) ≤ x k₁ := by
    have hE_le : (towerExp α D (N + 1) : ℝ) ≤ (towerExp α D k₁ : ℝ) := by
      exact_mod_cast towerExp_mono hD hα (by omega) (by omega)
    have hxk₁_pos : 0 < x k₁ := zero_lt_one.trans_le (hx1 k₁ (by omega))
    have h1 := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans hγ) hHk₁.le
    rw [hlogH k₁ (by omega), le_div_iff₀ (hE_pos k₁ (by omega))] at h1
    have h2 : Real.logb 2 γ * (towerExp α D (N + 1) : ℝ) ≤ Real.logb 2 (x k₁) :=
      (mul_le_mul_of_nonneg_left hE_le hlogbγ_pos.le).trans h1
    exact (le_logb_iff_rpow_le one_lt_two hxk₁_pos).mp h2
  have hS₂_exp : ∑' j : ℕ, b (k₁ + j) / x (k₁ + j) ≤
      (2 + 2 / ε) * (2 : ℝ) ^ (-c_γ * (towerExp α D (N + 1) : ℝ)) := by
    have hpow : (2 : ℝ) ^ (c_γ * (towerExp α D (N + 1) : ℝ)) ≤
        (x k₁) ^ (ε / (2 * (2 + ε))) := by
      calc (2 : ℝ) ^ (c_γ * (towerExp α D (N + 1) : ℝ))
          = ((2 : ℝ) ^ (Real.logb 2 γ * (towerExp α D (N + 1) : ℝ))) ^ (ε / (2 * (2 + ε))) := by
              rw [← rpow_mul zero_le_two]; congr 1; dsimp only [c_γ]; ring
        _ ≤ (x k₁) ^ (ε / (2 * (2 + ε))) := rpow_le_rpow (by positivity) hxk₁_ge (by positivity)
    calc ∑' j : ℕ, b (k₁ + j) / x (k₁ + j)
        ≤ (2 + 2 / ε) / (x k₁) ^ (ε / (2 * (2 + ε))) := hS₂_le
      _ ≤ (2 + 2 / ε) / (2 : ℝ) ^ (c_γ * (towerExp α D (N + 1) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = (2 + 2 / ε) * (2 : ℝ) ^ (-c_γ * (towerExp α D (N + 1) : ℝ)) := by
          rw [div_eq_mul_inv, ← rpow_neg zero_le_two, neg_mul]
  have hPN_exp_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a +
      ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n) ≤
      (c_γ / 2) * (towerExp α D (N + 1) : ℝ) := by
    have hsq_N : (N : ℝ) ^ 2 ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by linarith [hN2_le_sq]
    have h1 : (N : ℝ) ^ 2 / ((2 : ℝ) ^ (N - 1)) ^ (1 - a) ≤ c_γ / 6 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (6 / c_γ) * (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (N - 1)) ^ (1 - a) := by
        calc (6 / c_γ) * (N : ℝ) ^ 2 ≤ C_p1 * ((N : ℝ) ^ 2 + 1) ^ 2 :=
              mul_le_mul hCp1_6c hsq_N (by positivity) hCp1_nn
          _ ≤ ((2 : ℝ) ^ (N - 1)) ^ (1 - a) := hp1
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ c_γ / 6 by positivity)
      have hcancel : c_γ / 6 * (6 / c_γ) = 1 := by field_simp [hc_γ.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul2
    have h2 : (N : ℝ) ^ 2 / (2 : ℝ) ^ (N - 1) ≤ c_γ / 6 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (6 / c_γ) * (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (N - 1) := by
        calc (6 / c_γ) * (N : ℝ) ^ 2 ≤ C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 :=
              mul_le_mul hCp2_6c hsq_N (by positivity) hCp2_nn
          _ ≤ (2 : ℝ) ^ (N - 1) := hp2
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ c_γ / 6 by positivity)
      have hcancel : c_γ / 6 * (6 / c_γ) = 1 := by field_simp [hc_γ.ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul2
    have h3 : 4 / (k₂ : ℝ) ≤ c_γ / 6 := by
      have hk₂_big : 24 / c_γ ≤ (k₂ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (24 / c_γ) ≤ k₂ by omega))
      have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
      rw [div_le_iff₀ hk₂_pos]
      have := (div_le_iff₀ hc_γ).mp hk₂_big
      linarith
    rw [hsum_all_split, mul_add]
    have hpre_le : ((D * seqAbsDeg α N : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n) ≤
        (towerExp α D (N + 1) : ℝ) * (c_γ / 6) :=
      ((mul_le_mul_of_nonneg_left hsum_pre (Nat.cast_nonneg _)).trans hDD_N2_le).trans
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have ht1_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
        (towerExp α D (N + 1) : ℝ) * (c_γ / 6) :=
      hterm1_E.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    have hmid_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
        (c_γ / 6) * (towerExp α D (N + 1) : ℝ) :=
      hsum_mid.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
    linarith
  have hE_neg : -(c_γ / 2) * (towerExp α D (N + 1) : ℝ) <
      Real.logb 2 (δ / (2 * (2 + 2 / ε))) := by
    have h1 : 2 * (|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1) / c_γ ≤
        (towerExp α D (N + 1) : ℝ) := by
      have hsq : (1 : ℝ) ≤ ((N : ℝ) ^ 2 + 1) ^ 2 := by linarith [hN2_le_sq, sq_nonneg (N : ℝ)]
      calc 2 * (|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1) / c_γ
          ≤ C_p2 * 1 := by linarith
        _ ≤ C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq hCp2_nn
        _ ≤ (2 : ℝ) ^ (N - 1) := hp2
        _ ≤ (towerExp α D (N + 1) : ℝ) := hE1_ge
    have h2 : |Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1 ≤
        (c_γ / 2) * (towerExp α D (N + 1) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c_γ / 2 by positivity)
      have hcancel : c_γ / 2 * (2 * (|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1) / c_γ) =
          |Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1 := by field_simp [hc_γ.ne']
      linarith
    have habs : -|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| ≤ Real.logb 2 (δ / (2 * (2 + 2 / ε))) :=
      neg_abs_le _
    linarith
  have hconst_pos : (0 : ℝ) < 2 + 2 / ε := by positivity
  have hPN_nn : 0 ≤ P_N := by rw [hPN_eq]; positivity
  calc P_N * (∑' j : ℕ, b (k₁ + j) / x (k₁ + j))
      ≤ P_N * ((2 + 2 / ε) * (2 : ℝ) ^ (-c_γ * (towerExp α D (N + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left hS₂_exp hPN_nn
    _ = (2 + 2 / ε) * (P_N * (2 : ℝ) ^ (-c_γ * (towerExp α D (N + 1) : ℝ))) := by ring
    _ ≤ (2 + 2 / ε) * ((2 : ℝ) ^ ((c_γ / 2) * (towerExp α D (N + 1) : ℝ)) *
          (2 : ℝ) ^ (-c_γ * (towerExp α D (N + 1) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ?_ (by positivity)) hconst_pos.le
        rw [hPN_eq]
        exact rpow_le_rpow_of_exponent_le one_le_two hPN_exp_le
    _ = (2 + 2 / ε) * (2 : ℝ) ^ (-(c_γ / 2) * (towerExp α D (N + 1) : ℝ)) := by
        rw [← rpow_add zero_lt_two]; congr 2; ring
    _ < (2 + 2 / ε) * (2 : ℝ) ^ Real.logb 2 (δ / (2 * (2 + 2 / ε))) :=
        mul_lt_mul_of_pos_left (rpow_lt_rpow_of_exponent_lt one_lt_two hE_neg) hconst_pos
    _ = (2 + 2 / ε) * (δ / (2 * (2 + 2 / ε))) := by
        rw [rpow_logb zero_lt_two one_lt_two.ne' (by positivity)]
    _ = δ / 2 := by field_simp [hconst_pos.ne']

private lemma upper_bound_caseC {D : ℕ} (hD : 1 ≤ D) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a)
    (ha1 : a < 1) {α : ℕ → ℂ} (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n))
    {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n) (hmono : ∀ n, 1 ≤ n → x n ≤ x (n + 1))
    {N_grow N₀ N_y : ℕ} (hN_grow1 : 2 ≤ N_grow) (hN_y : N_grow ≤ N_y)
    (hb : ∀ n, N_grow ≤ n → 0 ≤ b n ∧ b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a))
    (hsum : ∀ N : ℕ, N_grow ≤ N → Summable (fun k : ℕ ↦ b (N + k + 1) / x (N + k + 1)))
    (hIco : ∀ N k : ℕ, N₀ ≤ N → N + 1 ≤ k →
      (∀ n ∈ Finset.Ico (N + 1) k, (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
        b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)) →
      ∑ n ∈ Finset.Ico (N + 1) k, b n / x n ≤
        (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1))
    (hS₂ : ∀ k₁ : ℕ, N_y + 1 ≤ k₁ →
      ∑' j : ℕ, b (k₁ + j) / x (k₁ + j) ≤
        (2 + 2 / ε) / (x k₁) ^ (ε / (2 * (2 + ε))))
    (hsmall : ∀ K : ℕ, ∃ n ≥ K, x n < (2 : ℝ) ^ n)
    {γ : ℝ} (hγ : 1 < γ)
    (hbig : ∀ K : ℕ, ∃ n ≥ K, γ < (x n) ^ (1 / (towerExp α D n : ℝ)))
    {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, max M N_grow ≤ N ∧ 1 ≤ N ∧
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, b (N + k + 1) / x (N + k + 1)) < δ := by
  let H : ℕ → ℝ := fun n ↦ (x n) ^ (1 / (towerExp α D n : ℝ))
  have hE_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < (towerExp α D n : ℝ) := by
    have : 1 ≤ towerExp α D n :=
      (Nat.one_le_pow _ _ zero_lt_two).trans (two_pow_le_towerExp hD hα hn)
    exact_mod_cast this
  have hlogH (n : ℕ) (hn : 1 ≤ n) :
      Real.logb 2 (H n) = Real.logb 2 (x n) / (towerExp α D n : ℝ) := by
    dsimp only [H]
    rw [Real.logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans_le (hx1 n hn))]
    ring
  have hH1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ H n := one_le_rpow (hx1 n hn) (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  set c_γ : ℝ := (ε / (2 * (2 + ε))) * Real.logb 2 γ
  set T₂ : ℝ := max 1 ((2 * a) ^ (1 / (1 - a)))
  obtain ⟨C_p1, hCp1_128, hCp1_6c⟩ : ∃ C_p1 : ℝ, 128 ≤ C_p1 ∧ 6 / c_γ ≤ C_p1 :=
    ⟨max 128 (6 / c_γ), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_p2, hCp2_δ1, hCp2_8T, hCp2_6c, hCp2_δ2⟩ :
      ∃ C_p2 : ℝ, 32 * (|Real.logb 2 (δ / 2)| + 1) ≤ C_p2 ∧ 8 * T₂ ≤ C_p2 ∧
        6 / c_γ ≤ C_p2 ∧ 2 * (|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1) / c_γ ≤ C_p2 := by
    refine ⟨max (max (32 * (|Real.logb 2 (δ / 2)| + 1)) (8 * T₂))
      (max (6 / c_γ) (2 * (|Real.logb 2 (δ / (2 * (2 + 2 / ε)))| + 1) / c_γ)),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨N_p1, -, hN_p1⟩ := eventually_poly_le_rpow_two_pow (sub_pos.mpr ha1) C_p1
  obtain ⟨N_p2, -, hN_p2⟩ := eventually_poly_le_rpow_two_pow zero_lt_one C_p2
  obtain ⟨K, hK_M, hK_N₀, hK_Ny, hK_p1, hK_p2, hK_4, hK_logγ, hK_cγ⟩ :
      ∃ K : ℕ, max M N_grow ≤ K ∧ N₀ ≤ K ∧ N_y + 1 ≤ K ∧ N_p1 ≤ K ∧ N_p2 ≤ K ∧
        4 ≤ K ∧ Nat.ceil (2 / Real.log γ) + 1 ≤ K ∧ Nat.ceil (24 / c_γ) + 1 ≤ K := by
    refine ⟨max (max (max (max M N_grow) N₀) (max (N_y + 1) N_p1))
      (max (max N_p2 4) (max (Nat.ceil (2 / Real.log γ) + 1) (Nat.ceil (24 / c_γ) + 1))),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  obtain ⟨k₂', hk₂'_ge, hxk₂'⟩ := hsmall K
  obtain ⟨k₁, hk₁_ge, hHk₁⟩ := hbig (k₂' + 1)
  obtain ⟨k₂, hk₂_ge', hk₂_lt_k₁, hxk₂, hge2_between⟩ :
      ∃ k₂ : ℕ, k₂' ≤ k₂ ∧ k₂ < k₁ ∧ x k₂ < (2 : ℝ) ^ k₂ ∧
        ∀ n ∈ Finset.Ico (k₂ + 1) k₁, (2 : ℝ) ^ n ≤ x n := by
    let S_small : Finset ℕ := (Finset.Ico k₂' k₁).filter (fun n ↦ x n < (2 : ℝ) ^ n)
    have hS_ne : S_small.Nonempty :=
      ⟨k₂', Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hxk₂'⟩⟩
    let k₂ := S_small.max' hS_ne
    have hk₂_mem := Finset.mem_filter.mp (Finset.max'_mem S_small hS_ne)
    have hk₂_ico := Finset.mem_Ico.mp hk₂_mem.1
    refine ⟨k₂, hk₂_ico.1, hk₂_ico.2, hk₂_mem.2, fun n hn ↦ ?_⟩
    by_contra! hlt
    have hn_mem : n ∈ S_small :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega,
        (Finset.mem_Ico.mp hn).2⟩, hlt⟩
    have := Finset.le_max' S_small n hn_mem
    have := (Finset.mem_Ico.mp hn).1
    omega
  have hk₂_K : K ≤ k₂ := hk₂'_ge.trans hk₂_ge'
  have hk₂_ge_4 : 4 ≤ k₂ := hK_4.trans hk₂_K
  have hHk₂_le : H k₂ ≤ Real.exp (1 / (k₂ : ℝ)) := by
    have hp2 := hN_p2 k₂ (hK_p2.trans hk₂_K)
    rw [rpow_one] at hp2
    have hC2_ge1 : (1 : ℝ) ≤ C_p2 := by
      have : (8 : ℝ) ≤ 8 * T₂ := by linarith [le_max_left 1 ((2 * a) ^ (1 / (1 - a)))]
      linarith [this.trans hCp2_8T]
    have hk₂sq_le : (k₂ : ℝ) ^ 2 ≤ (towerExp α D k₂ : ℝ) := by
      have h1 : (k₂ : ℝ) ^ 2 ≤ C_p2 * ((k₂ : ℝ) ^ 2 + 1) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ (k₂ - 1) ≤ (towerExp α D k₂ : ℝ) := by
        exact_mod_cast two_pow_le_towerExp hD hα (by omega)
      exact h1.trans (hp2.trans h2)
    have hlog_xk₂ : Real.logb 2 (x k₂) ≤ (k₂ : ℝ) := by
      have hpos : 0 < x k₂ := zero_lt_one.trans_le (hx1 k₂ (by omega))
      have := Real.logb_le_logb_of_le one_lt_two hpos hxk₂.le
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
    have hlogH_k₂ : Real.logb 2 (H k₂) ≤ 1 / (k₂ : ℝ) := by
      rw [hlogH k₂ (by omega)]
      have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
      rw [div_le_div_iff₀ (hE_pos k₂ (by omega)) hk₂_pos]
      nlinarith
    have hHk₂_pos : 0 < H k₂ := zero_lt_one.trans_le (hH1 k₂ (by omega))
    calc H k₂ = (2 : ℝ) ^ Real.logb 2 (H k₂) := (rpow_logb zero_lt_two one_lt_two.ne' hHk₂_pos).symm
      _ ≤ (2 : ℝ) ^ (1 / (k₂ : ℝ)) := rpow_le_rpow_of_exponent_le one_le_two hlogH_k₂
      _ = Real.exp (Real.log 2 * (1 / (k₂ : ℝ))) := rpow_def_of_pos zero_lt_two _
      _ ≤ Real.exp (1 / (k₂ : ℝ)) := Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ 1 / (k₂ : ℝ) := by positivity
          nlinarith)
  let c_seq : ℕ → ℝ := fun j ↦ 1 / (j : ℝ) ^ 2
  have hc_nn (j : ℕ) : 0 ≤ c_seq j := by positivity
  have hprod_le_exp (n : ℕ) :
      ∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c_seq j) ≤ Real.exp (1 / (k₂ : ℝ)) := by
    calc ∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c_seq j)
        ≤ Real.exp (∑ j ∈ Finset.Icc (k₂ + 1) n, c_seq j) := Real.prod_one_add_le_exp_sum _ hc_nn
      _ ≤ Real.exp (1 / (k₂ : ℝ)) := Real.exp_le_exp.mpr (sum_inv_sq_Icc_le (by omega))
  have hjump_cond : (∏ j ∈ Finset.Icc (k₂ + 1) k₁, (1 + c_seq j)) * H k₂ < H k₁ := by
    have hk₂_log : 2 / Real.log γ < (k₂ : ℝ) := by
      have h1 : Nat.ceil (2 / Real.log γ) + 1 ≤ k₂ := hK_logγ.trans hk₂_K
      have h2 : 2 / Real.log γ ≤ (Nat.ceil (2 / Real.log γ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (2 / Real.log γ) : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h1
      linarith
    have h2div : 2 / (k₂ : ℝ) < Real.log γ := by
      have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
      rw [div_lt_iff₀ hk₂_pos]
      have := (div_lt_iff₀ hlogγ_pos).mp hk₂_log
      linarith
    calc (∏ j ∈ Finset.Icc (k₂ + 1) k₁, (1 + c_seq j)) * H k₂
        ≤ Real.exp (1 / (k₂ : ℝ)) * Real.exp (1 / (k₂ : ℝ)) :=
          mul_le_mul (hprod_le_exp k₁) hHk₂_le (zero_le_one.trans (hH1 k₂ (by omega)))
            (Real.exp_pos _).le
      _ = Real.exp (2 / (k₂ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (Real.log γ) := Real.exp_lt_exp.mpr h2div
      _ = γ := Real.exp_log (zero_lt_one.trans hγ)
      _ < H k₁ := hHk₁
  obtain ⟨N, hN_ico, hN_jump, hN_pref⟩ :=
    exists_minimal_jump_on_Ico hc_nn hk₂_lt_k₁ (zero_lt_one.trans_le (hH1 k₂ (by omega))) hjump_cond
  obtain ⟨hNk₂, hNk₁⟩ := Finset.mem_Ico.mp hN_ico
  have hN_K : K ≤ N := hk₂_K.trans hNk₂
  have hN_ge_M : max M N_grow ≤ N := hK_M.trans hN_K
  have hN_ge_grow : N_grow ≤ N := (le_max_right M N_grow).trans hN_ge_M
  have hN1 : 1 ≤ N := by omega
  have hN_ge_N₀ : N₀ ≤ N := hK_N₀.trans hN_K
  have hN_ge_p1 : N_p1 ≤ N := hK_p1.trans hN_K
  have hN_ge_p2 : N_p2 ≤ N := hK_p2.trans hN_K
  refine ⟨N, hN_ge_M, hN1, ?_⟩
  have hlogH_le (n : ℕ) (hn : n ∈ Finset.Icc k₂ N) :
      Real.logb 2 (H n) ≤ 4 / (k₂ : ℝ) := by
    have hHn_le : H n ≤ Real.exp (2 / (k₂ : ℝ)) := by
      calc H n ≤ (∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c_seq j)) * H k₂ := hN_pref n hn
        _ ≤ Real.exp (1 / (k₂ : ℝ)) * Real.exp (1 / (k₂ : ℝ)) :=
          mul_le_mul (hprod_le_exp n) hHk₂_le (zero_le_one.trans (hH1 k₂ (by omega)))
            (Real.exp_pos _).le
        _ = Real.exp (2 / (k₂ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hHn_pos : 0 < H n :=
      zero_lt_one.trans_le (hH1 n (by have := (Finset.mem_Icc.mp hn).1; omega))
    have hlog_le : Real.log (H n) ≤ 2 / (k₂ : ℝ) := by
      calc Real.log (H n) ≤ Real.log (Real.exp (2 / (k₂ : ℝ))) := Real.log_le_log hHn_pos hHn_le
        _ = 2 / (k₂ : ℝ) := Real.log_exp _
    rw [Real.logb]
    calc Real.log (H n) / Real.log 2 ≤ (2 / (k₂ : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_le hlog2_pos.le
      _ ≤ (2 / (k₂ : ℝ)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_gt.le
      _ = 4 / (k₂ : ℝ) := by ring
  have hE_succ : (towerExp α D (N + 1) : ℝ) =
      ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerWeight α D N : ℝ) := by
    exact_mod_cast (towerExp_succ_eq_and_towerWeight_succ α D hN1).1
  have hE1_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D (N + 1) : ℝ) := by
    have h1 : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1)
    have h2 : 2 ^ N ≤ towerExp α D (N + 1) := by
      simpa using two_pow_le_towerExp hD hα (show 1 ≤ N + 1 by omega)
    exact_mod_cast h1.trans h2
  have hEN_ge : (2 : ℝ) ^ (N - 1) ≤ (towerExp α D N : ℝ) := by
    exact_mod_cast two_pow_le_towerExp hD hα hN1
  have hWN_ge : (2 : ℝ) ^ (N - 1) ≤ (towerWeight α D N : ℝ) := by
    have h1 : 2 ^ (N - 1) ≤ 2 ^ N := Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1)
    exact_mod_cast h1.trans (two_pow_le_towerWeight hD hα hN1)
  have hlogN_le_EN : Real.logb 2 (x N) ≤ (towerExp α D N : ℝ) := by
    have hEN := hE_pos N hN1
    have h4k : 4 / (k₂ : ℝ) ≤ 1 := by
      have : (4 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂_ge_4
      exact (div_le_one (by linarith)).mpr this
    have h := (hlogH_le N (Finset.mem_Icc.mpr ⟨hNk₂, le_rfl⟩)).trans h4k
    rw [hlogH N hN1, div_le_one hEN] at h
    exact h
  have hsum_pre : ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n) ≤ (N : ℝ) ^ 2 := by
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 (k₂ - 1)) : Real.logb 2 (x n) ≤ (N : ℝ) := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnk : n ≤ k₂ := by have := (Finset.mem_Icc.mp hn).2; omega
      have hxn_le : x n ≤ (2 : ℝ) ^ k₂ := (mono_from_step_u hmono hn1 hnk).trans hxk₂.le
      have hxn_pos : 0 < x n := zero_lt_one.trans_le (hx1 n hn1)
      have h1 := Real.logb_le_logb_of_le one_lt_two hxn_pos hxn_le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
      exact h1.trans (by exact_mod_cast hNk₂)
    calc ∑ n ∈ Finset.Icc 1 (k₂ - 1), Real.logb 2 (x n)
        ≤ ∑ _n ∈ Finset.Icc 1 (k₂ - 1), (N : ℝ) := Finset.sum_le_sum hterm
      _ = ((k₂ - 1 : ℕ) : ℝ) * (N : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k₂ - 1 ≤ N)) (Nat.cast_nonneg N)
      _ = (N : ℝ) ^ 2 := (sq _).symm
  have hsum_mid : ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
      (4 / (k₂ : ℝ)) * (towerExp α D (N + 1) : ℝ) := by
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc k₂ N) :
        Real.logb 2 (x n) ≤ (4 / (k₂ : ℝ)) * ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) := by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hEn := hE_pos n hn1
      have hDpow : (1 : ℝ) ≤ (D ^ (N - n) : ℕ) := by exact_mod_cast Nat.one_le_pow (N - n) D hD
      have h := hlogH_le n hn
      rw [hlogH n hn1, div_le_iff₀ hEn] at h
      calc Real.logb 2 (x n) ≤ (4 / (k₂ : ℝ)) * (towerExp α D n : ℝ) := h
        _ ≤ (4 / (k₂ : ℝ)) * (((D ^ (N - n) : ℕ) : ℝ) * (towerExp α D n : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEn.le hDpow) (by positivity)
        _ = (4 / (k₂ : ℝ)) * ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) := by push_cast; rfl
    have hle_W : ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n) ≤
        (4 / (k₂ : ℝ)) * (towerWeight α D N : ℝ) := by
      calc ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n)
          ≤ ∑ n ∈ Finset.Icc k₂ N, (4 / (k₂ : ℝ)) * ((D ^ (N - n) * towerExp α D n : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (4 / (k₂ : ℝ)) * ((∑ n ∈ Finset.Icc k₂ N, D ^ (N - n) * towerExp α D n : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Nat.cast_sum]
        _ ≤ (4 / (k₂ : ℝ)) * (towerWeight α D N : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : Finset.Icc k₂ N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by omega)
            exact_mod_cast (Finset.sum_le_sum_of_subset hsub).trans
              (sum_towerExp_le_towerWeight α D N)
    calc ((D * seqAbsDeg α N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc k₂ N, Real.logb 2 (x n)
        ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * ((4 / (k₂ : ℝ)) * (towerWeight α D N : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_W (Nat.cast_nonneg _)
      _ = (4 / (k₂ : ℝ)) * (towerExp α D (N + 1) : ℝ) := by rw [hE_succ]; ring
  have hDD_N2_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 ≤
      (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / (2 : ℝ) ^ (N - 1)) := by
    have hWN_pos : (0 : ℝ) < (towerWeight α D N : ℝ) := lt_of_lt_of_le (by positivity) hWN_ge
    calc ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2
        = (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / (towerWeight α D N : ℝ)) := by
            rw [hE_succ]; field_simp [hWN_pos.ne']
      _ ≤ (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / (2 : ℝ) ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hWN_ge)
            (Nat.cast_nonneg _)
  have hterm1_E : ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a ≤
      (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ (N - 1)) ^ (1 - a)) := by
    have hEN_pos := hE_pos N hN1
    have hE_le : ((D * seqAbsDeg α N : ℕ) : ℝ) * (towerExp α D N : ℝ) ≤
        (towerExp α D (N + 1) : ℝ) := by
      exact_mod_cast mul_seqAbsDeg_mul_towerExp_le_succ (α := α) (D := D) hN1
    have hpow_le : ((2 : ℝ) ^ (N - 1)) ^ (1 - a) ≤ (towerExp α D N : ℝ) ^ (1 - a) :=
      rpow_le_rpow (by positivity) hEN_ge (sub_pos.mpr ha1).le
    calc ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a
        ≤ ((D * seqAbsDeg α N : ℕ) : ℝ) * (N : ℝ) ^ 2 * (towerExp α D N : ℝ) ^ a :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow (Real.logb_nonneg one_lt_two (hx1 N hN1)) hlogN_le_EN ha0.le)
            (by positivity)
      _ = (((D * seqAbsDeg α N : ℕ) : ℝ) * (towerExp α D N : ℝ)) *
            ((N : ℝ) ^ 2 / (towerExp α D N : ℝ) ^ (1 - a)) := by
          have hmul : (towerExp α D N : ℝ) ^ a * (towerExp α D N : ℝ) ^ (1 - a) =
              (towerExp α D N : ℝ) := by rw [← rpow_add hEN_pos, add_sub_cancel, rpow_one]
          have hpos : (0 : ℝ) < (towerExp α D N : ℝ) ^ (1 - a) := rpow_pos_of_pos hEN_pos _
          field_simp [hpos.ne']
          rw [mul_assoc _ ((towerExp α D N : ℝ) ^ a), hmul]
      _ ≤ (towerExp α D (N + 1) : ℝ) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ (N - 1)) ^ (1 - a)) :=
          mul_le_mul hE_le
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
            (by positivity) (Nat.cast_nonneg _)
  set P_N : ℝ := ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
      ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N)
  have hsum_N := hsum N hN_ge_grow
  have htail_split : ∑' k : ℕ, b (N + k + 1) / x (N + k + 1) =
      (∑ n ∈ Finset.Ico (N + 1) k₁, b n / x n) +
      (∑' j : ℕ, b (k₁ + j) / x (k₁ + j)) := by
    rw [← hsum_N.sum_add_tsum_nat_add (k₁ - (N + 1))]
    congr 1
    · refine Finset.sum_nbij' (· + (N + 1)) (· - (N + 1)) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro k _; omega
      · intro n hn; rw [Finset.mem_Ico] at hn; omega
      · intro k _
        have hidx : k + (N + 1) = N + k + 1 := by omega
        rw [hidx]
    · refine tsum_congr fun j ↦ ?_
      have hidx : N + (j + (k₁ - (N + 1))) + 1 = k₁ + j := by omega
      rw [hidx]
  have hp1 : C_p1 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ ((2 : ℝ) ^ (N - 1)) ^ (1 - a) := hN_p1 N hN_ge_p1
  have hp2 : C_p2 * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ (2 : ℝ) ^ (N - 1) := by
    have h := hN_p2 N hN_ge_p2
    rwa [rpow_one] at h
  have hbetween : ∀ n ∈ Finset.Ico (N + 1) k₁, (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
      b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) := fun n hn ↦ by
    have hn_ge : k₂ + 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hn_lt : n < k₁ := (Finset.mem_Ico.mp hn).2
    have hnb := hb n (by omega)
    exact ⟨hge2_between n (Finset.mem_Ico.mpr ⟨hn_ge, hn_lt⟩), hnb.1, hnb.2⟩
  have hpart_S₁ : P_N * (∑ n ∈ Finset.Ico (N + 1) k₁, b n / x n) < δ / 2 :=
    caseC_part_S1 hD ha0 ha1 hx1 hk₂_ge_4 hNk₂ hNk₁ hN_ge_N₀ hIco hbetween hE_pos hE_succ
      hE1_ge hN_jump hsum_pre hsum_mid hDD_N2_le hterm1_E hδ hCp1_128 hCp2_δ1 hCp2_8T hp1 hp2
  have hk₁_Ny : N_y + 1 ≤ k₁ := (hK_Ny.trans hk₂_K).trans hk₂_lt_k₁.le
  have hk₂_cγ : Nat.ceil (24 / c_γ) + 1 ≤ k₂ := hK_cγ.trans hk₂_K
  have hpart_S₂ : P_N * (∑' j : ℕ, b (k₁ + j) / x (k₁ + j)) < δ / 2 :=
    caseC_part_S2 hD hε hγ hδ hα hx1 hk₂_ge_4 hNk₂ hNk₁ hE_pos hE1_ge hHk₁ (hS₂ k₁ hk₁_Ny)
      hsum_pre hsum_mid hDD_N2_le hterm1_E hk₂_cγ hCp1_6c hCp2_6c hCp2_δ2 hp1 hp2
  rw [htail_split, mul_add]
  linarith

/-! ### Main theorems -/

/-- Strong upper bound (with absolute values inside the tail sum) for single-sequence infinite
products: under the hypotheses of Theorem 1, for every `δ > 0` and `M : ℕ`, there exists `N ≥ M`
(`1 ≤ N`) such that
`((2 ^ (N ^ 2 * (log_2 ‖α_N‖) ^ a) * ∏_{n=1}^N ‖α_n‖) ^ (D * D_N)) *`
`∑_{k=0}^∞ ‖b_{N+k+1} / α_{N+k+1}‖ < δ`.
-/
theorem lemma_upper_bound_1_abs {D : ℕ} (hD : 1 ≤ D) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a)
    (ha1 : a < 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hdiv : ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖) < δ := by
  intro δ hδ M
  obtain ⟨n₀, hn₀1, hn₀⟩ := hgrow
  set N_grow : ℕ := max n₀ 2
  have hN_grow1 : 2 ≤ N_grow := le_max_right _ _
  have hα_alg (n : ℕ) (hn : 1 ≤ n) : IsAlgebraic ℚ (α n) :=
    ((hα_int n hn).tower_top (A := ℚ)).isAlgebraic
  let x : ℕ → ℝ := fun n ↦ max 1 ‖α n‖
  let bR : ℕ → ℝ := fun n ↦ (b n : ℝ)
  have hx1 (n : ℕ) (_ : 1 ≤ n) : 1 ≤ x n := le_max_left _ _
  have hx_mono (n : ℕ) (hn : 1 ≤ n) : x n ≤ x (n + 1) := max_le_max le_rfl (hmono n hn)
  have hx_eq (n : ℕ) (hn : N_grow ≤ n) : x n = ‖α n‖ := by
    have hgt : (n : ℝ) ^ (1 + ε) < ‖α n‖ := hn₀ n ((le_max_left _ _).trans hn)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hN_grow1.trans hn)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := one_le_rpow (by linarith) (by linarith)
    exact max_eq_right (h1.trans hgt.le)
  have hx_grow (n : ℕ) (hn : N_grow ≤ n) : (n : ℝ) ^ (1 + ε) < x n := by
    rw [hx_eq n hn]; exact hn₀ n ((le_max_left _ _).trans hn)
  have hb_le (n : ℕ) (hn : N_grow ≤ n) :
      0 ≤ bR n ∧ bR n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [hx_eq n hn]
    have hn1 : 1 ≤ n := by omega
    have hnorm_pos : 0 < ‖α n‖ := by
      rw [← hx_eq n hn]; exact zero_lt_one.trans_le (hx1 n hn1)
    have hnh : ‖α n‖ ≤ TauCeti.house (α n) := TauCeti.norm_le_house (hα_alg n hn1)
    have hmul : ‖α n‖ * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a) :=
      (mul_le_mul_of_nonneg_right hnh (Nat.cast_nonneg _)).trans (hhouse n hn1)
    exact le_of_mul_le_mul_left hmul hnorm_pos
  have hdiv_H : ¬ ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (x n) ^ (1 / (towerExp α D n : ℝ))) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    refine hdiv ⟨L, hL.congr' (eventually_atTop.mpr ⟨N_grow, fun n hn ↦ ?_⟩)⟩
    rw [towerExp_eq, hx_eq n hn]
  have hdiv_u : ¬ ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ Real.logb 2 (x n) / (towerExp α D n : ℝ)) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    refine hdiv_H ⟨(2 : ℝ) ^ L, ?_⟩
    have hcont : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ t) (𝓝 L) (𝓝 ((2 : ℝ) ^ L)) :=
      (continuousAt_const_rpow zero_lt_two.ne').tendsto
    refine (hcont.comp hL).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_def]
    rw [div_eq_mul_one_div, rpow_mul zero_le_two,
      rpow_logb zero_lt_two one_lt_two.ne' (zero_lt_one.trans_le (hx1 n hn))]
  obtain ⟨N₀, hN₀2, hIco⟩ := tail_sum_Ico_le_of_two_pow_le ha0 ha1 hx1 hx_mono
  obtain ⟨hsum, N_y, hN_y, hS₂⟩ :=
    exists_tail_rpow_bound hε ha0 ha1 hx1 hx_mono hN_grow1 hx_grow hb_le
  have hreduce : ∀ N : ℕ, max M N_grow ≤ N → 1 ≤ N →
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) *
        (∑' k : ℕ, bR (N + k + 1) / x (N + k + 1)) < δ →
      ∃ N' : ℕ, M ≤ N' ∧ 1 ≤ N' ∧
        ((2 : ℝ) ^ ((N' : ℝ) ^ 2 * (Real.logb 2 ‖α N'‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N', ‖α n‖) ^ (D * seqAbsDeg α N') *
          (∑' k : ℕ, ‖(b (N' + k + 1) : ℂ) / α (N' + k + 1)‖) < δ := by
    intro N hNM hN1 hlt
    have hN_grow : N_grow ≤ N := (le_max_right M N_grow).trans hNM
    refine ⟨N, (le_max_left M N_grow).trans hNM, hN1, ?_⟩
    have hprod_le : ∏ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ ∏ n ∈ Finset.Icc 1 N, x n :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun n _ ↦ le_max_right 1 ‖α n‖)
    have htsum_eq : (∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖) =
        ∑' k : ℕ, bR (N + k + 1) / x (N + k + 1) := by
      refine tsum_congr fun k ↦ ?_
      rw [norm_div, Complex.norm_natCast, hx_eq (N + k + 1) (by omega)]
    rw [htsum_eq, ← hx_eq N hN_grow]
    have htsum_nn : 0 ≤ ∑' k : ℕ, bR (N + k + 1) / x (N + k + 1) :=
      tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hx1 _ (by omega)))
    have hbase_le : (2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖ ≤
        (2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hpow_le : ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) ≤
        ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 (x N)) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, x n) ^ (D * seqAbsDeg α N) :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        hbase_le _
    exact (mul_le_mul_of_nonneg_right hpow_le htsum_nn).trans_lt hlt
  by_cases hev2 : ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n → (2 : ℝ) ^ n ≤ x n
  · obtain ⟨N₂, hN₂⟩ := hev2
    set N_base : ℕ := max N_grow (max N₀ N₂)
    have hN_base1 : 2 ≤ N_base := hN_grow1.trans (le_max_left _ _)
    have htail (N : ℕ) (hN : N_base ≤ N) :
        ∑' k : ℕ, bR (N + k + 1) / x (N + k + 1) ≤
          (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1) := by
      refine tsum_tail_le_of_two_pow_le hIco
        (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
        (hsum N ((le_max_left _ _).trans hN)) fun n hn ↦ ?_
      have hnb := hb_le n (by have := (le_max_left N_grow (max N₀ N₂)).trans hN; omega)
      have hn2 := hN₂ n
        (by have := ((le_max_right N₀ N₂).trans (le_max_right _ _)).trans hN; omega)
      exact ⟨hn2, hnb.1, hnb.2⟩
    by_cases hunb : ∀ B : ℝ, ∃ n : ℕ, 1 ≤ n ∧ B < Real.logb 2 (x n) / (towerExp α D n : ℝ)
    · obtain ⟨N, hNM, hN1, hlt⟩ :=
        upper_bound_caseA hD ha0 ha1 hα_alg hx1 htail hunb hδ M
      exact hreduce N (le_trans (max_le_max le_rfl (le_max_left _ _)) hNM) hN1 hlt
    · push Not at hunb
      obtain ⟨B, hB⟩ := hunb
      obtain ⟨N, hNM, hN1, hlt⟩ :=
        upper_bound_caseB hD ha0 ha1 hα_alg hx1 hN_base1 htail (le_max_left 1 B)
          (fun n hn ↦ (hB n hn).trans (le_max_right 1 B)) hdiv_u hδ M
      exact hreduce N (le_trans (max_le_max le_rfl (le_max_left _ _)) hNM) hN1 hlt
  · push Not at hev2
    have hbig : ∃ γ : ℝ, 1 < γ ∧ ∀ K : ℕ, ∃ n ≥ K, γ < (x n) ^ (1 / (towerExp α D n : ℝ)) := by
      by_contra! hno
      refine hdiv_H ⟨1, Metric.tendsto_atTop.mpr fun r hr ↦ ?_⟩
      obtain ⟨K, hK⟩ := hno (1 + r / 2) (by linarith)
      refine ⟨max K 1, fun n hn ↦ ?_⟩
      have hge1 : 1 ≤ (x n) ^ (1 / (towerExp α D n : ℝ)) :=
        one_le_rpow (hx1 n ((le_max_right _ _).trans hn)) (by positivity)
      have hle : (x n) ^ (1 / (towerExp α D n : ℝ)) ≤ 1 + r / 2 :=
        hK n ((le_max_left _ _).trans hn)
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨γ, hγ, hγ_io⟩ := hbig
    obtain ⟨N, hNM, hN1, hlt⟩ := upper_bound_caseC hD hε ha0 ha1 hα_alg hx1 hx_mono
      hN_grow1 hN_y hb_le hsum hIco hS₂ hev2 hγ hγ_io hδ M
    exact hreduce N hNM hN1 hlt

/-- `Filter.liminf = 0` corollary of `lemma_upper_bound_1_abs` for the absolute tail sum. -/
theorem liminf_upper_bound_1_abs {D : ℕ} (hD : 1 ≤ D) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a)
    (ha1 : a < 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hdiv : ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    Filter.liminf
      (fun N : ℕ ↦
        ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
          (∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖))
      Filter.atTop = 0 := by
  refine liminf_eq_zero_of_nonneg_of_forall_lt (fun N ↦ ?_) (fun δ hδ M ↦ ?_)
  · exact mul_nonneg
      (pow_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) _)
      (tsum_nonneg fun _ ↦ norm_nonneg _)
  · obtain ⟨N, hNM, -, hlt⟩ :=
      lemma_upper_bound_1_abs hD hε ha0 ha1 hα_int hhouse hmono hgrow hdiv δ hδ M
    exact ⟨N, hNM, hlt⟩

/-- Infinitely-many-indices upper bound for `‖∑' k, (b (N + k + 1) : ℂ) / α (N + k + 1)‖`,
deduced from `lemma_upper_bound_1_abs` via the triangle inequality `norm_tsum_le_tsum_norm`. -/
theorem lemma_upper_bound_1_lt {D : ℕ} (hD : 1 ≤ D) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a)
    (ha1 : a < 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hdiv : ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
        ‖∑' k : ℕ, (b (N + k + 1) : ℂ) / α (N + k + 1)‖ < δ := by
  intro δ hδ M
  obtain ⟨n₀, hn₀1, hn₀⟩ := hgrow
  set N_grow : ℕ := max n₀ 2
  have hN_grow1 : 2 ≤ N_grow := le_max_right _ _
  have hα_alg (n : ℕ) (hn : 1 ≤ n) : IsAlgebraic ℚ (α n) :=
    ((hα_int n hn).tower_top (A := ℚ)).isAlgebraic
  let x : ℕ → ℝ := fun n ↦ max 1 ‖α n‖
  let bR : ℕ → ℝ := fun n ↦ (b n : ℝ)
  have hx1 (n : ℕ) (_ : 1 ≤ n) : 1 ≤ x n := le_max_left _ _
  have hx_mono (n : ℕ) (hn : 1 ≤ n) : x n ≤ x (n + 1) := max_le_max le_rfl (hmono n hn)
  have hx_eq (n : ℕ) (hn : N_grow ≤ n) : x n = ‖α n‖ := by
    have hgt : (n : ℝ) ^ (1 + ε) < ‖α n‖ := hn₀ n ((le_max_left _ _).trans hn)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hN_grow1.trans hn)
    exact max_eq_right ((one_le_rpow (by linarith) (by linarith)).trans hgt.le)
  have hb_le (n : ℕ) (hn : N_grow ≤ n) :
      0 ≤ bR n ∧ bR n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [hx_eq n hn]
    have hn1 : 1 ≤ n := by omega
    have hnorm_pos : 0 < ‖α n‖ := by
      rw [← hx_eq n hn]; exact zero_lt_one.trans_le (hx1 n hn1)
    have hnh : ‖α n‖ ≤ TauCeti.house (α n) := TauCeti.norm_le_house (hα_alg n hn1)
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hnh (Nat.cast_nonneg _)).trans (hhouse n hn1)) hnorm_pos
  have hsum := (exists_tail_rpow_bound hε ha0 ha1 hx1 hx_mono hN_grow1
    (fun n hn ↦ by rw [hx_eq n hn]; exact hn₀ n ((le_max_left _ _).trans hn)) hb_le).1
  obtain ⟨N, hNM, hN1, hlt⟩ := lemma_upper_bound_1_abs hD hε ha0 ha1 hα_int hhouse hmono
    ⟨n₀, hn₀1, hn₀⟩ hdiv δ hδ (max M N_grow)
  have hN_grow : N_grow ≤ N := (le_max_right M N_grow).trans hNM
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖) := by
    refine (hsum N hN_grow).congr fun k ↦ ?_
    rw [norm_div, Complex.norm_natCast, hx_eq (N + k + 1) (by omega)]
  refine ⟨N, (le_max_left M N_grow).trans hNM, hN1, ?_⟩
  have htri : ‖∑' k : ℕ, (b (N + k + 1) : ℂ) / α (N + k + 1)‖ ≤
      ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖ :=
    norm_tsum_le_tsum_norm hsum_norm
  have hpref_nn : 0 ≤ ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) *
      ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) :=
    pow_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) _
  exact (mul_le_mul_of_nonneg_left htri hpref_nn).trans_lt hlt

/-- Upper bound for single-sequence infinite products:
`liminf_{N → ∞} ((2 ^ (N ^ 2 * (log_2 ‖α_N‖) ^ a) * ∏_{n=1}^N ‖α_n‖) ^ (D * D_N)) *`
`‖∑_{k=0}^∞ b_{N+k+1} / α_{N+k+1}‖ = 0`.
-/
theorem lemma_upper_bound_1 {D : ℕ} (hD : 1 ≤ D) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a)
    (ha1 : a < 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hdiv : ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    Filter.liminf
      (fun N : ℕ ↦
        ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
          ‖∑' k : ℕ, (b (N + k + 1) : ℂ) / α (N + k + 1)‖)
      Filter.atTop = 0 := by
  refine liminf_eq_zero_of_nonneg_of_forall_lt (fun N ↦ ?_) (fun δ hδ M ↦ ?_)
  · exact mul_nonneg
      (pow_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) _)
      (norm_nonneg _)
  · obtain ⟨N, hNM, -, hlt⟩ :=
      lemma_upper_bound_1_lt hD hε ha0 ha1 hα_int hhouse hmono hgrow hdiv δ hδ M
    exact ⟨N, hNM, hlt⟩

end Papers.arxiv_2502_03154
