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

public import Papers.arxiv_2502_03154.Theorem2UpperSmall

import Mathlib.Analysis.PSeries
import Papers.arxiv_2502_03154.DoubleLogAux
import Papers.arxiv_2502_03154.SeriesAux

/-!
# Upper Bound for Theorem 2: Case 4 and Full Four-Case Assembly

This module formalizes Case 4 of the upper bound lemma in Section 4 of *Infinite products with
algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), and
combines Cases 1–4 (`Theorem2UpperLarge`, `Theorem2UpperSmall`, and `Theorem2Upper`) to prove the
complete upper bound lemma (`liminf_{N → ∞} Z_N = 0`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_03154.lemma_upper_bound_2_case4`: Case 4 of the upper bound lemma
  (`‖α_{n, 1}‖ ≤ 2 ^ n` infinitely often under factorial-root divergence).
- `Papers.arxiv_2502_03154.lemma_upper_bound_2_lt`: quantitative form of Lemma 19 producing
  arbitrarily large `N ≥ 1` with `thm2Z D D_seq ε α N < η` for any `η > 0`.
- `Papers.arxiv_2502_03154.lemma_upper_bound_2`: full four-case assembly yielding
  `Filter.liminf (thm2Z D D_seq ε α) Filter.atTop = 0`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 4):
  - Lemma 19 (`lem:upper bound 2`, lines 1097–1411): `lemma_upper_bound_2_case4` (Case 4,
    lines 1295–1411), `lemma_upper_bound_2_lt`, `lemma_upper_bound_2`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set

/-! ### Case 4 helpers -/

private lemma case4_mid_prod_le {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε S_max K : ℝ}
    (hε : 0 < ε) (hS_gt1 : 1 < S_max) (hK_ge2 : 2 ≤ K)
    {α : ℕ → ℕ → ℂ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    {k₂ N : ℕ} (hk₂_32 : 32 ≤ k₂) (hk₂N : k₂ ≤ N)
    (hk₂_exp : 2 * exp (3 + ε) ≤ (k₂ : ℝ))
    (hk₂_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (k₂ : ℝ))
    (h2_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, (2 : ℝ) ^ n < ‖α n 1‖)
    (hS_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, ‖α n 1‖ ≤ S_max ^ weightW D D_seq 0 n)
    (hK_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, ‖α n 1‖ ≤ K ^ weightW D D_seq 0 n) :
    (∏ n ∈ Finset.Icc (k₂ + 1) N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) ≤
      exp (weightW D D_seq 0 (N + 1) * log S_max +
        ((D * D_seq N : ℕ) : ℝ) * (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N) := by
  have hlogK_ge : log 2 ≤ log K := log_le_log zero_lt_two hK_ge2
  have hlogK_pos : 0 < log K := (log_pos one_lt_two).trans_le hlogK_ge
  have hterm : ∀ n ∈ Finset.Icc (k₂ + 1) N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) ≤
        exp ((n : ℝ) * weightW D D_seq 0 n * log S_max +
          (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n) := by
    intro n hn
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Icc.mp hn
    have hn32 : 32 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have han_pos : 0 < ‖α n 1‖ := hpos n hn1
    set u : ℝ := log ‖α n 1‖
    set v : ℝ := weightW D D_seq 0 n * log K
    have hu_le_S : u ≤ weightW D D_seq 0 n * log S_max := by
      have h := log_le_log han_pos (hS_mid n hn)
      rwa [log_rpow (by linarith)] at h
    have hu_ge_exp : exp (3 + ε) ≤ u := by
      have h2n : (n : ℝ) * log 2 < u := by
        have h := log_lt_log (by positivity) (h2_mid n hn)
        simpa [u, log_pow] using h
      have hnR : (k₂ : ℝ) ≤ n := by exact_mod_cast (by omega : k₂ ≤ n)
      nlinarith [half_le_log_two_s]
    have huv : u ≤ v := by
      have h := log_le_log han_pos (hK_mid n hn)
      rwa [log_rpow (by linarith)] at h
    have hlogv_ge : (n : ℝ) / 4 ≤ log v := by
      have hv_ge : (n.factorial : ℝ) * (1 / 2) ≤ v := by
        dsimp only [v]
        exact mul_le_mul (factorial_le_weightW_zero hD hD_seq n)
          (half_le_log_two_s.trans hlogK_ge) (by positivity)
          (weightW_pos hD hD_seq le_rfl n).le
      have h1 := log_le_log (by positivity) hv_ge
      rw [log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (by norm_num)] at h1
      have hlog_half : -(1 : ℝ) ≤ log (1 / 2 : ℝ) := by
        rw [one_div, log_inv]
        linarith [(log_le_sub_one_of_pos zero_lt_two)]
      have hn32R : (32 : ℝ) ≤ n := by exact_mod_cast hn32
      linarith [log_factorial_ge_n hn32]
    have hdiv_le : ((n : ℝ) + 2) * (u / (log u) ^ (3 + ε)) ≤
        (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n := by
      have hmono_u := div_log_rpow_le_of_exp_le (by linarith : 0 < 3 + ε) hu_ge_exp huv
      have hq_pos : 0 < (n : ℝ) / 4 := by positivity
      have hpow_v : ((n : ℝ) / 4) ^ (3 + ε) ≤ (log v) ^ (3 + ε) :=
        rpow_le_rpow hq_pos.le hlogv_ge (by positivity)
      have hv_nn : 0 ≤ v := mul_nonneg (weightW_pos hD hD_seq le_rfl n).le hlogK_pos.le
      have hv_div : v / (log v) ^ (3 + ε) ≤ v / ((n : ℝ) / 4) ^ (3 + ε) :=
        div_le_div_of_nonneg_left hv_nn (rpow_pos_of_pos hq_pos _) hpow_v
      have hn_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (n : ℝ) :=
        hk₂_eps.trans (by exact_mod_cast (by omega : k₂ ≤ n))
      have hinv := add_two_div_quarter_rpow_le_inv_sq hε (by omega) hn_eps
      calc ((n : ℝ) + 2) * (u / (log u) ^ (3 + ε))
          ≤ ((n : ℝ) + 2) * (v / ((n : ℝ) / 4) ^ (3 + ε)) :=
            mul_le_mul_of_nonneg_left (hmono_u.trans hv_div) (by positivity)
        _ = (((n : ℝ) + 2) / ((n : ℝ) / 4) ^ (3 + ε)) * v := by ring
        _ ≤ (1 / (n : ℝ) ^ 2) * v := mul_le_mul_of_nonneg_right hinv hv_nn
        _ = (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n := by dsimp [v]; ring
    rw [rpow_def_of_pos han_pos]
    refine exp_le_exp.mpr ?_
    have h1 : (n : ℝ) * u ≤ (n : ℝ) * weightW D D_seq 0 n * log S_max := by
      have h := mul_le_mul_of_nonneg_left hu_le_S (Nat.cast_nonneg n)
      linarith
    have h2 : u * ((n : ℝ) + ((n : ℝ) + 2) / (log u) ^ (3 + ε)) =
        (n : ℝ) * u + ((n : ℝ) + 2) * (u / (log u) ^ (3 + ε)) := by ring
    linarith
  have hsub : Finset.Icc (k₂ + 1) N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by omega)
  have hsum1 : ((D * D_seq N : ℕ) : ℝ) *
      (∑ n ∈ Finset.Icc (k₂ + 1) N, (n : ℝ) * weightW D D_seq 0 n * log S_max) ≤
      weightW D D_seq 0 (N + 1) * log S_max := by
    have hlogS_pos : 0 < log S_max := log_pos hS_gt1
    have h1 : (∑ n ∈ Finset.Icc (k₂ + 1) N, (n : ℝ) * weightW D D_seq 0 n) ≤
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * weightW D D_seq 0 n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
        mul_nonneg (Nat.cast_nonneg n) (weightW_pos hD hD_seq le_rfl n).le
    calc ((D * D_seq N : ℕ) : ℝ) *
            (∑ n ∈ Finset.Icc (k₂ + 1) N, (n : ℝ) * weightW D D_seq 0 n * log S_max)
        = (((D * D_seq N : ℕ) : ℝ) *
            ∑ n ∈ Finset.Icc (k₂ + 1) N, (n : ℝ) * weightW D D_seq 0 n) * log S_max := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ (((D * D_seq N : ℕ) : ℝ) *
            ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * weightW D D_seq 0 n) * log S_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
            hlogS_pos.le
      _ ≤ weightW D D_seq 0 (N + 1) * log S_max :=
          mul_le_mul_of_nonneg_right (sum_Icc_mul_weightW_zero_le hD hD_seq (by omega))
            hlogS_pos.le
  have hsum2 : (∑ n ∈ Finset.Icc (k₂ + 1) N, (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n) ≤
      (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
    have h1 : (∑ n ∈ Finset.Icc (k₂ + 1) N, (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n) ≤
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
        mul_nonneg (by positivity) (weightW_pos hD hD_seq le_rfl n).le
    have hrew : (∑ n ∈ Finset.Icc (k₂ + 1) N, (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n) =
        log K * ∑ n ∈ Finset.Icc (k₂ + 1) N, (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hrew]
    calc log K * ∑ n ∈ Finset.Icc (k₂ + 1) N, (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n
        ≤ log K * ((6 / (N : ℝ) ^ 2) * weightW D D_seq 0 N) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (sum_Icc_inv_sq_mul_weightW_zero_le hD hD_seq (by omega))) hlogK_pos.le
      _ = (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by ring
  calc (∏ n ∈ Finset.Icc (k₂ + 1) N,
          ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N)
      ≤ (∏ n ∈ Finset.Icc (k₂ + 1) N,
          exp ((n : ℝ) * weightW D D_seq 0 n * log S_max +
            (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n)) ^ (D * D_seq N) :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _)
          (Finset.prod_le_prod₀ (fun _ _ ↦ rpow_nonneg (norm_nonneg _) _) hterm) _
    _ = exp (((D * D_seq N : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc (k₂ + 1) N, ((n : ℝ) * weightW D D_seq 0 n * log S_max +
            (log K / (n : ℝ) ^ 2) * weightW D D_seq 0 n)) := by
        rw [← Real.exp_sum, ← Real.exp_nat_mul]
    _ ≤ exp (weightW D D_seq 0 (N + 1) * log S_max +
          ((D * D_seq N : ℕ) : ℝ) * (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N) := by
        refine exp_le_exp.mpr ?_
        rw [Finset.sum_add_distrib, mul_add]
        have h2 := mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg (D * D_seq N))
        linarith

private lemma case4_S1_bound {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε S_max K cN1 x : ℝ}
    (hε : 0 < ε) (hS_gt1 : 1 < S_max) (hS_le_K : S_max ≤ K)
    (hc_nn : 0 ≤ cN1) (hc_le1 : cN1 ≤ 1)
    {N : ℕ} (hN256 : 256 ≤ N)
    (hc_ge_inv_sq : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ cN1)
    (hjump : ((1 + cN1) * S_max) ^ weightW D D_seq 0 (N + 1) ≤ x) :
    x ^ (-1 + 1 / (log (log x)) ^ (3 + ε / 2)) ≤
      exp (-weightW D D_seq 0 (N + 1) * log S_max -
        ((D * D_seq N : ℕ) : ℝ) * (1 / (4 * (N : ℝ))) * weightW D D_seq 0 N +
        ((D * D_seq N : ℕ) : ℝ) * (8 * log (2 * K) / (N : ℝ) ^ 2) * weightW D D_seq 0 N) := by
  have hN1 : 1 ≤ N := by omega
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  set L_jump : ℝ := ((1 + cN1) * S_max) ^ weightW D D_seq 0 (N + 1)
  have hlogL_ge_fac : (((N - 2).factorial : ℕ) : ℝ) ≤ log L_jump := by
    dsimp only [L_jump]
    rw [log_rpow (by positivity), log_mul (by positivity) (by linarith)]
    have hlogS_nn : 0 ≤ log S_max := (log_pos hS_gt1).le
    have hlog_c : 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤ log (1 + cN1) := by
      have h1 := half_mul_le_log_one_add_s hc_nn hc_le1
      have h2 := div_le_div_of_nonneg_right hc_ge_inv_sq zero_le_two
      linarith [show (1 / ((N + 1 : ℕ) : ℝ) ^ 2) / 2 = 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) by ring]
    have hW1_ge : (((N + 1).factorial : ℕ) : ℝ) ≤ weightW D D_seq 0 (N + 1) :=
      factorial_le_weightW_zero hD hD_seq (N + 1)
    have hfac_step : 2 * ((N + 1 : ℕ) : ℝ) ^ 2 * (((N - 2).factorial : ℕ) : ℝ) ≤
        (((N + 1).factorial : ℕ) : ℝ) := by
      have hrec : (N + 1).factorial = (N + 1) * (N * ((N - 1) * (N - 2).factorial)) := by
        have e1 : N + 1 = (N - 2) + 3 := by omega
        have e2 : N = (N - 2) + 2 := by omega
        have e3 : N - 1 = (N - 2) + 1 := by omega
        conv_lhs => rw [e1]
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ← e2, ← e3]
      have hnat : 2 * (N + 1) ^ 2 ≤ (N + 1) * (N * (N - 1)) := by
        have h1 : 2 * (N + 1) ≤ N * (N - 1) := by
          have hm : N - 1 = (N - 4) + 3 := by omega
          have hN_eq : N = (N - 4) + 4 := by omega
          rw [hm]; nth_rw 2 [hN_eq]; nth_rw 1 [hN_eq]
          nlinarith
        nlinarith
      have hle_nat : 2 * (N + 1) ^ 2 * (N - 2).factorial ≤ (N + 1).factorial := by
        rw [hrec]
        exact (Nat.mul_le_mul_right (N - 2).factorial hnat).trans_eq (by ring)
      exact_mod_cast hle_nat
    have hdiv_ge : (((N - 2).factorial : ℕ) : ℝ) ≤
        weightW D D_seq 0 (N + 1) * (1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [weightW_pos hD hD_seq le_rfl (N + 1)]
  have hllogL_ge : ((N + 1 : ℕ) : ℝ) / 2 ≤ log (log L_jump) := by
    have h1 := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) hlogL_ge_fac
    have h2 := log_factorial_ge_n (n := N - 2) (by omega)
    have hsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hN256R : (256 : ℝ) ≤ N := by exact_mod_cast hN256
    push_cast; linarith
  have hL_ge_ee : exp (exp 1) ≤ L_jump := by
    have hll : 1 < log (log L_jump) := by
      have : (64 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2 := by
        have : (256 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 256 ≤ N + 1)
        linarith
      linarith
    have hl_pos : 0 < log L_jump :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _)) hlogL_ge_fac
    have h1 : exp 1 < log L_jump := by
      have h := exp_lt_exp.mpr hll
      rwa [exp_log hl_pos] at h
    have h2 := exp_lt_exp.mpr h1
    rw [exp_log (rpow_pos_of_pos (by positivity) _)] at h2
    exact h2.le
  have hanti := antitoneOn_rpow_log_log_s (by positivity : 0 < 3 + ε / 2) hL_ge_ee hjump
  rw [rpow_def_of_pos (rpow_pos_of_pos (by positivity) _)] at hanti
  refine hanti.trans (exp_le_exp.mpr ?_)
  have hlogL_eq : log L_jump =
      weightW D D_seq 0 (N + 1) * log (1 + cN1) +
        weightW D D_seq 0 (N + 1) * log S_max := by
    dsimp only [L_jump]
    rw [log_rpow (by positivity), log_mul (by positivity) (by linarith), mul_add]
  have hlogL_le : log L_jump ≤ weightW D D_seq 0 (N + 1) * log (2 * K) := by
    dsimp only [L_jump]
    rw [log_rpow (by positivity)]
    refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_)
      (weightW_pos hD hD_seq le_rfl (N + 1)).le
    exact mul_le_mul (by linarith) hS_le_K (by linarith) zero_le_two
  have hW_succ := weightW_succ (D := D) (D_seq := D_seq) le_rfl hN1
  rw [add_zero] at hW_succ
  have hW_pos_N : 0 < weightW D D_seq 0 N := weightW_pos hD hD_seq le_rfl N
  have hneg_part : DD * (1 / (4 * (N : ℝ))) * weightW D D_seq 0 N ≤
      weightW D D_seq 0 (N + 1) * log (1 + cN1) := by
    have hlog_c : 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) ≤ log (1 + cN1) := by
      have h1 := half_mul_le_log_one_add_s hc_nn hc_le1
      have h2 := div_le_div_of_nonneg_right hc_ge_inv_sq zero_le_two
      linarith [show (1 / ((N + 1 : ℕ) : ℝ) ^ 2) / 2 = 1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) by ring]
    have hdiv : 1 / (4 * (N : ℝ)) ≤ ((N : ℝ) + 1) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hN1R]
    calc DD * (1 / (4 * (N : ℝ))) * weightW D D_seq 0 N
        ≤ DD * (((N : ℝ) + 1) / (2 * ((N + 1 : ℕ) : ℝ) ^ 2)) * weightW D D_seq 0 N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) hW_pos_N.le
      _ = weightW D D_seq 0 (N + 1) * (1 / (2 * ((N + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [hW_succ]; ring
      _ ≤ weightW D D_seq 0 (N + 1) * log (1 + cN1) :=
          mul_le_mul_of_nonneg_left hlog_c (weightW_pos hD hD_seq le_rfl (N + 1)).le
  have hpos_part : log L_jump / (log (log L_jump)) ^ (3 + ε / 2) ≤
      DD * (8 * log (2 * K) / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
    have hpow_ge : (((N + 1 : ℕ) : ℝ) / 2) ^ (3 : ℕ) ≤ (log (log L_jump)) ^ (3 + ε / 2) := by
      have h1 : 1 ≤ ((N + 1 : ℕ) : ℝ) / 2 := by
        have : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N + 1)
        linarith
      calc (((N + 1 : ℕ) : ℝ) / 2) ^ (3 : ℕ)
          = (((N + 1 : ℕ) : ℝ) / 2) ^ (3 : ℝ) := (rpow_natCast _ 3).symm
        _ ≤ (((N + 1 : ℕ) : ℝ) / 2) ^ (3 + ε / 2) :=
            rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ ≤ (log (log L_jump)) ^ (3 + ε / 2) :=
            rpow_le_rpow (by positivity) hllogL_ge (by positivity)
    have hl_pos : 0 < log L_jump :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _)) hlogL_ge_fac
    have hden_pos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) / 2) ^ (3 : ℕ) := by positivity
    calc log L_jump / (log (log L_jump)) ^ (3 + ε / 2)
        ≤ log L_jump / ((((N + 1 : ℕ) : ℝ) / 2) ^ (3 : ℕ)) :=
          div_le_div_of_nonneg_left hl_pos.le hden_pos hpow_ge
      _ ≤ (weightW D D_seq 0 (N + 1) * log (2 * K)) / ((((N + 1 : ℕ) : ℝ) / 2) ^ (3 : ℕ)) :=
          div_le_div_of_nonneg_right hlogL_le hden_pos.le
      _ = DD * (8 * log (2 * K) / ((N + 1 : ℕ) : ℝ) ^ 2) * weightW D D_seq 0 N := by
          rw [hW_succ]
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have hne : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
      _ ≤ DD * (8 * log (2 * K) / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
          have hsq : (N : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ hN_pos.le (by exact_mod_cast Nat.le_succ N) 2
          have hlog2K : 0 ≤ 8 * log (2 * K) := by
            have : 1 ≤ 2 * K := by linarith
            exact mul_nonneg (by norm_num) (log_nonneg this)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hlog2K (by positivity) hsq) (by positivity))
            hW_pos_N.le
  have hexp_expand : log L_jump * (-1 + 1 / (log (log L_jump)) ^ (3 + ε / 2)) =
      -log L_jump + log L_jump / (log (log L_jump)) ^ (3 + ε / 2) := by ring
  rw [hexp_expand]
  linarith [hlogL_eq, hneg_part, hpos_part]

private lemma case4_margin {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {K L_init η : ℝ}
    (hK_ge2 : 2 ≤ K) (hL_init_nn : 0 ≤ L_init)
    {N : ℕ} (hN256 : 256 ≤ N)
    (hN_K : 64 * (6 * log K + 8 * log (2 * K) + 1) ≤ (N : ℝ))
    (hN_big : 4096 * (5 + L_init + (max 0 (-log (η / 2)) + 1)) ≤ (N : ℝ)) :
    ((D * D_seq N : ℕ) : ℝ) * (4 * (N : ℝ) ^ 3 + L_init +
      ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
        weightW D D_seq 0 N) < log (η / 2) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  have hDD_ge1 : 1 ≤ DD := by
    dsimp only [DD]
    exact_mod_cast Nat.mul_pos hD (hD_seq N hN1)
  set L_η : ℝ := max 0 (-log (η / 2)) + 1
  have hcoeff : (6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ)) ≤
      -(1 / (8 * (N : ℝ))) := by
    have hlogK_nn : 0 ≤ log K := log_nonneg (by linarith)
    have hlog2K_nn : 0 ≤ log (2 * K) := log_nonneg (by linarith)
    have hdiv : (6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 ≤ 1 / (8 * (N : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show (1 : ℝ) / (8 * (N : ℝ)) - 1 / (4 * (N : ℝ)) = -(1 / (8 * (N : ℝ))) by ring]
  have hWN_div : (N : ℝ) ^ 4 / (8 * 512) ≤ (1 / (8 * (N : ℝ))) * weightW D D_seq 0 N := by
    have hfac_eq : (N.factorial : ℝ) = (N : ℝ) * (((N - 1).factorial : ℕ) : ℝ) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [Nat.factorial_succ, show (N - 1) + 1 = N by omega]
      push_cast; rfl
    have h1 : (((N - 1).factorial : ℕ) : ℝ) ≤ (1 / (N : ℝ)) * weightW D D_seq 0 N := by
      have hw := factorial_le_weightW_zero hD hD_seq N
      rw [hfac_eq] at hw
      rw [one_div_mul_eq_div, le_div_iff₀ hN_pos, mul_comm]
      exact hw
    have h2 := nat_pow_four_div_sixteen_le_factorial (N := N - 1) (by omega)
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub] at h2
    have hN2 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have hpow4 : (N : ℝ) ^ 4 / 256 ≤ ((N : ℝ) - 1) ^ 4 / 16 := by
      have hp := pow_le_pow_left₀ (by positivity) hN2 4
      linarith [show ((N : ℝ) / 2) ^ 4 = (N : ℝ) ^ 4 / 16 by ring]
    have h3 : (N : ℝ) ^ 4 / 256 ≤ (1 / (N : ℝ)) * weightW D D_seq 0 N :=
      hpow4.trans (h2.trans h1)
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith [show (1 / 8 : ℝ) * ((1 / (N : ℝ)) * weightW D D_seq 0 N) =
      (1 / (8 * (N : ℝ))) * weightW D D_seq 0 N by ring]
  have hN4_dom : (5 + L_init + L_η) * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 / (8 * 512) := by
    have hmul := mul_le_mul_of_nonneg_right hN_big (by positivity : 0 ≤ (N : ℝ) ^ 3)
    linarith [show (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ 4 by ring]
  have hNR3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN1)
  have hL_η_pos : 0 < L_η := by dsimp [L_η]; positivity
  have hW_pos_N : 0 < weightW D D_seq 0 N := weightW_pos hD hD_seq le_rfl N
  have hinner : 4 * (N : ℝ) ^ 3 + L_init +
      ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
        weightW D D_seq 0 N ≤ -L_η := by
    have hw_step := mul_le_mul_of_nonneg_right hcoeff hW_pos_N.le
    nlinarith
  have hDD_le : DD * (4 * (N : ℝ) ^ 3 + L_init +
      ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
        weightW D D_seq 0 N) ≤ -L_η := by
    calc DD * _ ≤ DD * (-L_η) := mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ 1 * (-L_η) := by nlinarith
      _ = -L_η := one_mul _
  have hL_η_gt : -L_η < log (η / 2) := by
    dsimp only [L_η]
    linarith [le_max_right 0 (-log (η / 2))]
  exact hDD_le.trans_lt hL_η_gt

private lemma case4_part2 {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n)
    {ε K S_max L_init P_pref x_k1 η : ℝ}
    (hε : 0 < ε) (hK_ge2 : 2 ≤ K) (hS_gt1 : 1 < S_max) (hS_le_K : S_max ≤ K) (hη : 0 < η)
    {N k₁ : ℕ} (hN1 : 1 ≤ N) (hN_lt_k₁ : N < k₁)
    (hP_pref_le : P_pref ≤
      exp (weightW D D_seq 0 (N + 1) * log S_max +
        ((D * D_seq N : ℕ) : ℝ) * (4 * (N : ℝ) ^ 3 + L_init +
          (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N)))
    (hk₁_gt : (4 * K) ^ ((2 * (1 + ε)) / ε + 2) < x_k1 ^ (1 / weightW D D_seq 0 k₁))
    (hx_nn : 0 ≤ x_k1)
    (hmargin : ((D * D_seq N : ℕ) : ℝ) * (4 * (N : ℝ) ^ 3 + L_init +
      ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
        weightW D D_seq 0 N) < log (η / 2)) :
    P_pref * x_k1 ^ (-ε / (2 * (1 + ε))) < η / 2 := by
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  set A : ℝ := (4 * K) ^ ((2 * (1 + ε)) / ε + 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hWk₁ : 0 < weightW D D_seq 0 k₁ := weightW_pos hD hD_seq le_rfl k₁
  have ha_gt : A ^ weightW D D_seq 0 k₁ < x_k1 := by
    have h := rpow_lt_rpow hA_pos.le hk₁_gt hWk₁
    rwa [← rpow_mul hx_nn, one_div_mul_cancel hWk₁.ne', rpow_one] at h
  have hW_le : weightW D D_seq 0 (N + 1) ≤ weightW D D_seq 0 k₁ :=
    weightW_mono hD hD_seq le_rfl (by omega) (by omega)
  have hA_gt1 : 1 ≤ A := by
    dsimp [A]
    exact one_le_rpow (by linarith) (by positivity)
  have ha_ge : A ^ weightW D D_seq 0 (N + 1) ≤ x_k1 :=
    (rpow_le_rpow_of_exponent_le hA_gt1 hW_le).trans ha_gt.le
  have hS2_le : x_k1 ^ (-ε / (2 * (1 + ε))) ≤
      exp (-weightW D D_seq 0 (N + 1) * log (4 * K)) := by
    calc x_k1 ^ (-ε / (2 * (1 + ε)))
        ≤ (A ^ weightW D D_seq 0 (N + 1)) ^ (-ε / (2 * (1 + ε))) :=
          rpow_le_rpow_of_nonpos (rpow_pos_of_pos hA_pos _) ha_ge
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      _ = (4 * K) ^ (-(((2 * (1 + ε)) / ε + 2) * (ε / (2 * (1 + ε)))) *
            weightW D D_seq 0 (N + 1)) := by
          dsimp only [A]
          rw [← rpow_mul (by linarith), ← rpow_mul (by linarith)]
          congr 1; ring
      _ ≤ (4 * K) ^ (-weightW D D_seq 0 (N + 1)) := by
          refine rpow_le_rpow_of_exponent_le (by linarith) ?_
          have h1ε : (2 * (1 + ε)) ≠ 0 := by positivity
          have hprod_ge1 : 1 ≤ ((2 * (1 + ε)) / ε + 2) * (ε / (2 * (1 + ε))) := by
            have h1 : ((2 * (1 + ε)) / ε) * (ε / (2 * (1 + ε))) = 1 := by
              field_simp [hε.ne', h1ε]
            have h2 : 0 ≤ 2 * (ε / (2 * (1 + ε))) := by positivity
            linarith
          have hW_nn : 0 ≤ weightW D D_seq 0 (N + 1) :=
            (weightW_pos hD hD_seq le_rfl (N + 1)).le
          have hmul_W := mul_le_mul_of_nonneg_right hprod_ge1 hW_nn
          linarith
      _ = exp (-weightW D D_seq 0 (N + 1) * log (4 * K)) := by
          rw [rpow_def_of_pos (by linarith)]; congr 1; ring
  have hexp_le : weightW D D_seq 0 (N + 1) * log S_max +
        DD * (4 * (N : ℝ) ^ 3 + L_init +
          (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N) +
        (-weightW D D_seq 0 (N + 1) * log (4 * K)) ≤
      DD * (4 * (N : ℝ) ^ 3 + L_init +
        ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
          weightW D D_seq 0 N) := by
    have hlog_gap : log S_max - log (4 * K) ≤ -1 := by
      have h1 : log S_max ≤ log K := log_le_log (zero_lt_one.trans hS_gt1) hS_le_K
      have h2 : log (4 * K) = log 4 + log K := log_mul (by norm_num) (by linarith)
      have hlog4 : 1 ≤ log 4 := by
        have : log 4 = 2 * log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
        linarith [half_le_log_two_s]
      linarith
    have hW_succ := weightW_succ (D := D) (D_seq := D_seq) le_rfl hN1
    rw [add_zero] at hW_succ
    have hW1_ge : DD * (1 / (4 * (N : ℝ))) * weightW D D_seq 0 N ≤
        weightW D D_seq 0 (N + 1) := by
      rw [hW_succ]
      have h1 : 1 / (4 * (N : ℝ)) ≤ (N : ℝ) + 1 := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have : 1 / (4 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (D * D_seq N)))
        (weightW_pos hD hD_seq le_rfl N).le
    have h8_nn : 0 ≤ DD * ((8 * log (2 * K) / (N : ℝ) ^ 2) * weightW D D_seq 0 N) :=
      mul_nonneg (Nat.cast_nonneg (D * D_seq N))
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
          (sq_nonneg _)) (weightW_pos hD hD_seq le_rfl N).le)
    have hmul_gap := mul_le_mul_of_nonneg_left hlog_gap
      (weightW_pos hD hD_seq le_rfl (N + 1)).le
    have hgap_expand : weightW D D_seq 0 (N + 1) * (log S_max - log (4 * K)) =
        weightW D D_seq 0 (N + 1) * log S_max +
          (-weightW D D_seq 0 (N + 1) * log (4 * K)) := by ring
    have hrhs_expand : DD * (4 * (N : ℝ) ^ 3 + L_init +
        ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
          weightW D D_seq 0 N) =
      DD * (4 * (N : ℝ) ^ 3 + L_init + (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N) +
        DD * ((8 * log (2 * K) / (N : ℝ) ^ 2) * weightW D D_seq 0 N) -
        DD * (1 / (4 * (N : ℝ))) * weightW D D_seq 0 N := by ring
    linarith
  calc P_pref * x_k1 ^ (-ε / (2 * (1 + ε)))
      ≤ exp (weightW D D_seq 0 (N + 1) * log S_max +
          DD * (4 * (N : ℝ) ^ 3 + L_init +
            (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N)) *
        exp (-weightW D D_seq 0 (N + 1) * log (4 * K)) :=
        mul_le_mul hP_pref_le hS2_le (rpow_nonneg hx_nn _) (exp_pos _).le
    _ = exp (weightW D D_seq 0 (N + 1) * log S_max +
          DD * (4 * (N : ℝ) ^ 3 + L_init +
            (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N) +
          (-weightW D D_seq 0 (N + 1) * log (4 * K))) := (exp_add _ _).symm
    _ ≤ exp (DD * (4 * (N : ℝ) ^ 3 + L_init +
          ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
            weightW D D_seq 0 N)) := exp_le_exp.mpr hexp_le
    _ < exp (log (η / 2)) := exp_lt_exp.mpr hmargin
    _ = η / 2 := exp_log (half_pos hη)

/-! ### Case 4 and Complete Upper Bound Assembly -/

/-- Case 4 of the superexponential upper bound lemma: if `‖α_{n, 1}‖ ≤ 2 ^ n` infinitely often and
the factorial-weighted root `limsup` is `⊤`, then `thm2Z D D_seq ε α N` takes arbitrarily small
values for arbitrarily large `N ≥ 1`. -/
theorem lemma_upper_bound_2_case4 {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hlimsup : Filter.limsup (fun n : ℕ ↦
      ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * (n.factorial : ℝ) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤)
    (hinf_le : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ ‖α n 1‖ ≤ (2 : ℝ) ^ n) :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ thm2Z D D_seq ε α N < η := by
  classical
  intro η hη M
  by_cases hα1 : ‖α 1 1‖ = 0
  · refine ⟨max M 1, le_max_left _ _, le_max_right _ _, ?_⟩
    rw [thm2Z_eq_zero_of_norm_one_eq_zero_s hD hD_seq hε hα1 (le_max_right _ _)]
    exact hη
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖ := fun n hn ↦
    lt_of_lt_of_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα1)) (mono_from_step_s hmono le_rfl hn)
  obtain ⟨n₀, hn₀_1, hgrow_n₀⟩ := hgrow
  obtain ⟨T₀, _, hT₀⟩ := sum_Icc_rpow_lt_of_two_pow_lt hε hmono
  obtain ⟨N_tail, _, hN_tail⟩ := tsum_rpow_lt_of_rpow_le hε hmono ⟨n₀, hn₀_1, hgrow_n₀⟩
  obtain ⟨C_init, hC_init1, hM1_bound⟩ := subexp_prefix_M1_le hε hmono hn₀_1 hgrow_n₀
  set η_e : ℝ := min (ε / 4) (1 / 4)
  have hη_e_pos : 0 < η_e := lt_min (by positivity) (by norm_num)
  have hη_e_le : η_e ≤ 1 / 4 := min_le_right _ _
  let c : ℕ → ℝ := fun j ↦ 1 / (j : ℝ) ^ (1 + η_e)
  have hc_nn (j : ℕ) : 0 ≤ c j := by dsimp [c]; positivity
  have hsum_c : Summable c := Real.summable_one_div_nat_rpow.mpr (by linarith)
  set C_prod : ℝ := exp (∑' j : ℕ, c j)
  have hC_prod_ge1 : 1 ≤ C_prod := one_le_exp (tsum_nonneg hc_nn)
  set K : ℝ := 2 * C_prod
  have hK_ge2 : 2 ≤ K := by dsimp [K]; linarith
  set A : ℝ := (4 * K) ^ ((2 * (1 + ε)) / ε + 2)
  have hA_gt_4K : 4 * K < A := by
    dsimp only [A]
    nth_rw 1 [← rpow_one (4 * K)]
    refine rpow_lt_rpow_of_exponent_lt (by linarith) ?_
    have hpos_div : 0 < (2 * (1 + ε)) / ε := by positivity
    linarith
  set L_η : ℝ := max 0 (-log (η / 2)) + 1
  set L_init : ℝ := log C_init
  obtain ⟨M_target, hMt_M, hMt_256, hMt_n₀, hMt_T₀, hMt_exp, hMt_eps, hMt_K, hMt_big⟩ :
      ∃ M_target : ℕ, M ≤ M_target ∧ 256 ≤ M_target ∧ n₀ ≤ M_target ∧ T₀ ≤ M_target ∧
        ⌈2 * exp (3 + ε)⌉₊ + 1 ≤ M_target ∧ ⌈4 * (128 : ℝ) ^ (1 / ε)⌉₊ + 1 ≤ M_target ∧
        ⌈64 * (6 * log K + 8 * log (2 * K) + 1)⌉₊ + 1 ≤ M_target ∧
        ⌈4096 * (5 + L_init + L_η)⌉₊ + 1 ≤ M_target := by
    refine ⟨max (max (max M 256) (max n₀ T₀))
      (max (max (⌈2 * exp (3 + ε)⌉₊ + 1) (⌈4 * (128 : ℝ) ^ (1 / ε)⌉₊ + 1))
        (max (⌈64 * (6 * log K + 8 * log (2 * K) + 1)⌉₊ + 1)
          (⌈4096 * (5 + L_init + L_η)⌉₊ + 1))),
      ((le_max_left M 256).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right M 256).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left n₀ T₀).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right n₀ T₀).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  obtain ⟨m₀, hm₀_ge, hm₀_le⟩ := hinf_le M_target
  let H_0 : ℕ → ℝ := fun n ↦ ‖α n 1‖ ^ (1 / weightW D D_seq 0 n)
  have hlim0 : Filter.limsup (fun n : ℕ ↦ ((H_0 n : ℝ) : EReal)) Filter.atTop = ⊤ := by
    dsimp only [H_0]
    simp_rw [weightW_zero]
    exact hlimsup
  obtain ⟨k₁, hk₁_ge, hk₁_gt⟩ := exists_gt_of_limsup_eq_top_s hlim0 A (max (m₀ + 1) N_tail)
  have hk₁_m₀ : m₀ + 1 ≤ k₁ := (le_max_left _ _).trans hk₁_ge
  have hk₁_tail : N_tail ≤ k₁ := (le_max_right _ _).trans hk₁_ge
  obtain ⟨k₂, hm₀_k₂, hk₂_k₁, hk₂_le, h2_mid_all⟩ := exists_maximal_subexp_lt hk₁_m₀ hm₀_le
  have hk₂_M : M_target ≤ k₂ := hm₀_ge.trans hm₀_k₂
  have hk₂_256 : 256 ≤ k₂ := hMt_256.trans hk₂_M
  have hk₂_n₀ : n₀ ≤ k₂ := hMt_n₀.trans hk₂_M
  have hH0_k₂_gt1 : 1 < H_0 k₂ := by
    have hgt1 : 1 < ‖α k₂ 1‖ := by
      have hk₂2 : (2 : ℝ) ≤ k₂ := by exact_mod_cast (by omega : 2 ≤ k₂)
      have hpow : (k₂ : ℝ) ≤ (k₂ : ℝ) ^ (1 + ε) := by
        simpa [rpow_one] using
          rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k₂) (by linarith : 1 ≤ 1 + ε)
      linarith [hgrow_n₀ k₂ hk₂_n₀]
    dsimp only [H_0]
    exact one_lt_rpow hgt1 (one_div_pos.mpr (weightW_pos hD hD_seq le_rfl k₂))
  have hH0_k₂_le2 : H_0 k₂ ≤ 2 := by
    have hWk₂_ge : (k₂ : ℝ) ≤ weightW D D_seq 0 k₂ := by
      have hk₂_fac : k₂ ≤ k₂.factorial := Nat.self_le_factorial k₂
      exact (by exact_mod_cast hk₂_fac : (k₂ : ℝ) ≤ k₂.factorial).trans
        (factorial_le_weightW_zero hD hD_seq k₂)
    have hk₂_pos : (0 : ℝ) < k₂ := by exact_mod_cast (by omega : 0 < k₂)
    dsimp only [H_0]
    calc ‖α k₂ 1‖ ^ (1 / weightW D D_seq 0 k₂)
        ≤ ((2 : ℝ) ^ k₂) ^ (1 / weightW D D_seq 0 k₂) :=
          rpow_le_rpow (norm_nonneg _) hk₂_le
            (one_div_nonneg.mpr (weightW_pos hD hD_seq le_rfl k₂).le)
      _ ≤ ((2 : ℝ) ^ k₂) ^ (1 / (k₂ : ℝ)) :=
          rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
            (one_div_le_one_div_of_le hk₂_pos hWk₂_ge)
      _ = 2 := by
          rw [← rpow_natCast 2 k₂, ← rpow_mul zero_le_two, mul_one_div, div_self hk₂_pos.ne',
            rpow_one]
  have hprod_c_le (n : ℕ) : (∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c j)) ≤ C_prod := by
    calc (∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c j))
        ≤ exp (∑ j ∈ Finset.Icc (k₂ + 1) n, c j) := prod_one_add_le_exp_sum _ hc_nn
      _ ≤ exp (∑' j : ℕ, c j) := exp_le_exp.mpr (hsum_c.sum_le_tsum _ fun j _ ↦ hc_nn j)
  have hjump_k₁ : (∏ j ∈ Finset.Icc (k₂ + 1) k₁, (1 + c j)) * H_0 k₂ < H_0 k₁ := by
    calc (∏ j ∈ Finset.Icc (k₂ + 1) k₁, (1 + c j)) * H_0 k₂
        ≤ C_prod * 2 := mul_le_mul (hprod_c_le k₁) hH0_k₂_le2 (by linarith) (by linarith)
      _ = K := by dsimp [K]; ring
      _ < 4 * K := by linarith
      _ < A := hA_gt_4K
      _ < H_0 k₁ := hk₁_gt
  obtain ⟨N, hN_Ico, hN_jump_all, hN_prefix⟩ :=
    exists_minimal_jump_on_Ico hc_nn hk₂_k₁ (zero_lt_one.trans hH0_k₂_gt1) hjump_k₁
  obtain ⟨hk₂_N, hN_lt_k₁⟩ := Finset.mem_Ico.mp hN_Ico
  have hN_Mtarget : M_target ≤ N := hk₂_M.trans hk₂_N
  have hN_M : M ≤ N := hMt_M.trans hN_Mtarget
  have hN256 : 256 ≤ N := hk₂_256.trans hk₂_N
  have hN1 : 1 ≤ N := by omega
  refine ⟨N, hN_M, hN1, ?_⟩
  let hne_k₂N : (Finset.Icc k₂ N).Nonempty := ⟨k₂, Finset.mem_Icc.mpr ⟨le_rfl, hk₂_N⟩⟩
  set S_max : ℝ := (Finset.Icc k₂ N).sup' hne_k₂N H_0
  have hS_gt1 : 1 < S_max :=
    hH0_k₂_gt1.trans_le (Finset.le_sup' H_0 (Finset.mem_Icc.mpr ⟨le_rfl, hk₂_N⟩))
  have hS_le_K : S_max ≤ K := by
    refine Finset.sup'_le hne_k₂N H_0 fun n hn ↦ ?_
    calc H_0 n ≤ (∏ j ∈ Finset.Icc (k₂ + 1) n, (1 + c j)) * H_0 k₂ := hN_prefix n hn
      _ ≤ C_prod * 2 := mul_le_mul (hprod_c_le n) hH0_k₂_le2
          (rpow_nonneg (norm_nonneg _) _) (by linarith)
      _ = K := by dsimp [K]; ring
  have hjump_S : (1 + c (N + 1)) * S_max < H_0 (N + 1) := by
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hne_k₂N H_0
    dsimp only [S_max]
    rw [hj₀_eq]
    exact hN_jump_all j₀ hj₀_mem
  have hS_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, ‖α n 1‖ ≤ S_max ^ weightW D D_seq 0 n := by
    intro n hn
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Icc.mp hn
    have hWn := weightW_pos hD hD_seq le_rfl n
    have hHn : H_0 n ≤ S_max := Finset.le_sup' H_0 (Finset.mem_Icc.mpr ⟨by omega, hn_le⟩)
    have heq : H_0 n ^ weightW D D_seq 0 n = ‖α n 1‖ := by
      dsimp only [H_0]
      rw [← rpow_mul (norm_nonneg _), one_div_mul_cancel hWn.ne', rpow_one]
    rw [← heq]
    exact rpow_le_rpow (rpow_nonneg (norm_nonneg _) _) hHn hWn.le
  have hK_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, ‖α n 1‖ ≤ K ^ weightW D D_seq 0 n := fun n hn ↦
    (hS_mid n hn).trans (rpow_le_rpow (by linarith) hS_le_K (weightW_pos hD hD_seq le_rfl n).le)
  let g : ℕ → ℝ := fun n ↦ ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  set P_pref : ℝ := ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 N, g n) ^ (D * D_seq N)
  have hsplit_prod : (∏ n ∈ Finset.Icc 1 N, g n) =
      (∏ n ∈ Finset.Icc 1 k₂, g n) * (∏ n ∈ Finset.Icc (k₂ + 1) N, g n) := by
    have hIcc : Finset.Icc 1 N = Finset.Icc 1 k₂ ∪ Finset.Icc (k₂ + 1) N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k₂) (Finset.Icc (k₂ + 1) N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2; omega
    rw [hIcc, Finset.prod_union hdisj]
  have hk₂_exp : 2 * exp (3 + ε) ≤ (k₂ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_exp.trans hk₂_M)))
  have hk₂_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (k₂ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_eps.trans hk₂_M)))
  have hM2 := case4_mid_prod_le hD hD_seq hε hS_gt1 hK_ge2 hpos (by omega) hk₂_N hk₂_exp hk₂_eps
    (fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      exact h2_mid_all n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩))
    hS_mid hK_mid
  have hP_pref_le : P_pref ≤
      exp (weightW D D_seq 0 (N + 1) * log S_max +
        DD * (4 * (N : ℝ) ^ 3 + L_init +
          (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N)) := by
    dsimp only [P_pref]
    rw [hsplit_prod, ← mul_assoc, mul_pow]
    have hM1_exp : ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n) ^ (D * D_seq N) ≤
        exp (DD * (4 * (N : ℝ) ^ 3 + L_init)) := by
      have h1 := hM1_bound k₂ (max_le hk₂_n₀ hk₂_256) hk₂_le
      have hk₂N_R : (k₂ : ℝ) ≤ N := by exact_mod_cast hk₂_N
      have hNR1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hlog2_lt1 : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      have hbase : (2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n ≤
          exp (4 * (N : ℝ) ^ 3 + L_init) := by
        calc (2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n
            ≤ (2 : ℝ) ^ ((N : ℝ) ^ 2) * (C_init * (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = exp (L_init + ((N : ℝ) ^ 2 + 3 * (k₂ : ℝ) ^ 3) * log 2) := by
              have hC_eq : C_init = exp L_init :=
                (exp_log (zero_lt_one.trans_le hC_init1)).symm
              rw [hC_eq, rpow_def_of_pos zero_lt_two, rpow_def_of_pos zero_lt_two,
                ← exp_add, ← exp_add]
              congr 1; ring
          _ ≤ exp (4 * (N : ℝ) ^ 3 + L_init) := by
              refine exp_le_exp.mpr ?_
              have hk3 : (k₂ : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 :=
                pow_le_pow_left₀ (Nat.cast_nonneg k₂) hk₂N_R 3
              have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
              nlinarith [log_pos one_lt_two]
      calc ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n) ^ (D * D_seq N)
          ≤ (exp (4 * (N : ℝ) ^ 3 + L_init)) ^ (D * D_seq N) :=
            pow_le_pow_left₀ (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _)) hbase _
        _ = exp (DD * (4 * (N : ℝ) ^ 3 + L_init)) := (exp_nat_mul _ _).symm
    calc ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n) ^ (D * D_seq N) *
            (∏ n ∈ Finset.Icc (k₂ + 1) N, g n) ^ (D * D_seq N)
        ≤ exp (DD * (4 * (N : ℝ) ^ 3 + L_init)) *
            exp (weightW D D_seq 0 (N + 1) * log S_max +
              DD * (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N) :=
          mul_le_mul hM1_exp hM2
            (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _) _)
            (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hNT₀ : T₀ ≤ N + 1 := (hMt_T₀.trans hN_Mtarget).trans (Nat.le_succ N)
  have htail_lt := subexp_tail_split_lt hε hT₀ hN_tail hNT₀ hk₁_tail
    (by omega : N + 1 ≤ k₁) (hpos (N + 1) (by omega))
    (fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      exact h2_mid_all n (Finset.mem_Icc.mpr ⟨by omega, hn2⟩))
  have hL_jump_lt : ((1 + c (N + 1)) * S_max) ^ weightW D D_seq 0 (N + 1) < ‖α (N + 1) 1‖ := by
    have hW1 := weightW_pos hD hD_seq le_rfl (N + 1)
    have h := rpow_lt_rpow
      (mul_nonneg (by linarith [hc_nn (N + 1)]) (zero_le_one.trans hS_gt1.le)) hjump_S hW1
    rwa [show H_0 (N + 1) ^ weightW D D_seq 0 (N + 1) = ‖α (N + 1) 1‖ by
      dsimp only [H_0]
      rw [← rpow_mul (norm_nonneg _), one_div_mul_cancel hW1.ne', rpow_one]] at h
  have h1_le_N1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hcN1_le1 : c (N + 1) ≤ 1 := by
    dsimp only [c]
    exact div_le_one_of_le₀ (one_le_rpow h1_le_N1 (by positivity)) (by positivity)
  have hcN1_ge_inv_sq : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ c (N + 1) := by
    dsimp only [c]
    have hpow : ((N + 1 : ℕ) : ℝ) ^ (1 + η_e) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← rpow_natCast _ 2]
      exact rpow_le_rpow_of_exponent_le h1_le_N1 (by push_cast; linarith)
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hS1_bound := case4_S1_bound hD hD_seq hε hS_gt1 hS_le_K (hc_nn (N + 1)) hcN1_le1 hN256
    hcN1_ge_inv_sq hL_jump_lt.le
  have hN_K : 64 * (6 * log K + 8 * log (2 * K) + 1) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_K.trans hN_Mtarget)))
  have hN_big : 4096 * (5 + L_init + L_η) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_big.trans hN_Mtarget)))
  have hmargin := case4_margin hD hD_seq hK_ge2 (log_nonneg hC_init1) hN256 hN_K hN_big
  have hpart1 : P_pref *
      ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) < η / 2 := by
    calc P_pref * ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2))
        ≤ exp (weightW D D_seq 0 (N + 1) * log S_max +
            DD * (4 * (N : ℝ) ^ 3 + L_init +
              (6 * log K / (N : ℝ) ^ 2) * weightW D D_seq 0 N)) *
          exp (-weightW D D_seq 0 (N + 1) * log S_max -
            DD * (1 / (4 * (N : ℝ))) * weightW D D_seq 0 N +
            DD * (8 * log (2 * K) / (N : ℝ) ^ 2) * weightW D D_seq 0 N) :=
          mul_le_mul hP_pref_le hS1_bound (rpow_nonneg (norm_nonneg _) _) (exp_pos _).le
      _ = exp (DD * (4 * (N : ℝ) ^ 3 + L_init +
            ((6 * log K + 8 * log (2 * K)) / (N : ℝ) ^ 2 - 1 / (4 * (N : ℝ))) *
              weightW D D_seq 0 N)) := by
          rw [← exp_add]; congr 1; ring
      _ < exp (log (η / 2)) := exp_lt_exp.mpr hmargin
      _ = η / 2 := exp_log (half_pos hη)
  have hpart2 : P_pref * ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε))) < η / 2 :=
    case4_part2 hD hD_seq hε hK_ge2 hS_gt1 hS_le_K hη hN1 hN_lt_k₁ hP_pref_le hk₁_gt
      (norm_nonneg _) hmargin
  have hP_pref_pos : 0 < P_pref := by
    dsimp only [P_pref]
    exact pow_pos (mul_pos (by positivity)
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _)) _
  rw [thm2Z_def]
  change P_pref * _ < η
  calc P_pref * ∑' k : ℕ, ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))
      < P_pref * (‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) +
          ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε)))) := mul_lt_mul_of_pos_left htail_lt hP_pref_pos
    _ = P_pref * ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) +
          P_pref * ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε))) := mul_add _ _ _
    _ < η / 2 + η / 2 := add_lt_add hpart1 hpart2
    _ = η := add_halves η

/-- Full four-case upper bound lemma: under the standing monotonicity,
polynomial growth, and factorial-root `limsup = ⊤` hypotheses, `thm2Z D D_seq ε α N` takes
arbitrarily small positive values for arbitrarily large `N ≥ 1`. -/
theorem lemma_upper_bound_2_lt {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hlimsup : Filter.limsup (fun n : ℕ ↦
      ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * (n.factorial : ℝ) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ thm2Z D D_seq ε α N < η := by
  by_cases hev2 : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖
  · by_cases hδ_lim : ∃ δ ∈ Ioo (0 : ℝ) 1,
        Filter.limsup (fun n : ℕ ↦
          ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
            ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤
    · exact lemma_upper_bound_2_case1 hD hD_seq hε hmono hev2 hδ_lim
    · refine lemma_upper_bound_2_case2 hD hD_seq hε hmono hlimsup hev2 fun δ hδ ↦ ?_
      rw [lt_top_iff_ne_top]
      exact fun htop ↦ hδ_lim ⟨δ, hδ, htop⟩
  · push Not at hev2
    by_cases hδ_lim : ∃ δ ∈ Ioo (0 : ℝ) 1,
        Filter.limsup (fun n : ℕ ↦
          ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
            ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤
    · exact lemma_upper_bound_2_case3 hD hD_seq hε hmono hgrow hev2 hδ_lim
    · exact lemma_upper_bound_2_case4 hD hD_seq hε hmono hgrow hlimsup hev2

/-- **Lemma 19**: Under the standing monotonicity, polynomial growth,
and factorial-root `limsup = ⊤` hypotheses, `Filter.liminf (thm2Z D D_seq ε α) Filter.atTop = 0`.
-/
theorem lemma_upper_bound_2 {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hlimsup : Filter.limsup (fun n : ℕ ↦
      ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * (n.factorial : ℝ) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    Filter.liminf (thm2Z D D_seq ε α) Filter.atTop = 0 := by
  have hnn : ∀ N : ℕ, 0 ≤ thm2Z D D_seq ε α N := fun N ↦ by
    rw [thm2Z_def]
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _)) _)
      (tsum_nonneg fun _ ↦ rpow_nonneg (norm_nonneg _) _)
  have hlt := lemma_upper_bound_2_lt hD hD_seq hε hmono hgrow hlimsup
  have hbl : IsBoundedUnder (· ≥ ·) atTop (thm2Z D D_seq ε α) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩
  have hcl : IsCoboundedUnder (· ≥ ·) atTop (thm2Z D D_seq ε α) := by
    refine ⟨1, fun b hb ↦ ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp hb
    obtain ⟨N, hNM, -, hNlt⟩ := hlt 1 zero_lt_one M
    exact (hM N hNM).trans hNlt.le
  refine le_antisymm ?_ (Filter.le_liminf_of_le hcl (Eventually.of_forall hnn))
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  rw [zero_add]
  have hfreq : ∃ᶠ N in atTop, thm2Z D D_seq ε α N ≤ η := Filter.frequently_atTop.mpr fun M ↦ by
    obtain ⟨N, hNM, -, hNlt⟩ := hlt η hη M
    exact ⟨N, hNM, hNlt.le⟩
  exact Filter.liminf_le_of_frequently_le hfreq hbl

end Papers.arxiv_2502_03154
