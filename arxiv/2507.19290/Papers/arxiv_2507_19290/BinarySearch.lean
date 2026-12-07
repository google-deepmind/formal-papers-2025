module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.BinarySearchTrace

import all Papers.arxiv_2507_19290.BinarySearchAlg
import all Papers.arxiv_2507_19290.BinarySearchTrace
import all Papers.arxiv_2507_19290.CoarseSketching
import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimParams
import all Papers.arxiv_2507_19290.TwoSidedSimulation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite Family Matrix Approximation via Binary Search

Proves the main finite-family theorem `\label{thm:robust}`
(`main.tex` L230–236 and L704–770):

1. **Query complexity (`binSearchQueries_le`)**: `binSearchAlg` makes `0` queries when `|F| ≤ 1` and
   `O(√(log |F|) * log(log |F| / (δ * ε)) * log(log |F| / ε) / ε ^ 2)` two-sided matvec queries
   for `2 ≤ |F|`.
2. **Binary search correctness (`thm_robust`, `exists_binary_search_alg`)**: on any nonempty
   finite matrix family `F`, `ε, δ ∈ (0, 1)`, and target matrix `A`, `binSearchAlg` returns
   `B̃ ∈ F` satisfying `‖A - B̃‖_F ≤ (3 + ε) * optFrob A F` with probability strictly greater
   than `1 - δ`.
3. **Source erratum (`thm_robust_opt_zero_erratum`)**: witnesses that strict `< (3 + ε) * OPT` in
   L234 fails when `OPT = 0` (`A ∈ F`), confirming the non-strict `≤` in L708/L736.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Query Complexity Bound for Binary Search -/

section QueryBound

private lemma binSearchEps_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < binSearchEps ε := by
  rw [binSearchEps_def]; positivity

private lemma binSearchEps_lt_one {ε : ℝ} (hε1 : ε < 1) : binSearchEps ε < 1 := by
  rw [binSearchEps_def]; linarith

private lemma binSearchDelta_pos {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) : 0 < binSearchDelta F ε δ := by
  rw [binSearchDelta_def]; positivity

private lemma binSearchDelta_lt_one {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ)
    {δ : ℝ} (hδ1 : δ < 1) : binSearchDelta F ε δ < 1 := by
  rw [binSearchDelta_def, div_lt_one (by positivity)]
  linarith

private lemma binSearchCheckCols_ge_spec {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (ε δ : ℝ) :
    41 * Real.log (2 / binSearchDelta F ε δ) / (binSearchEps ε) ^ 2 ≤
      (binSearchCheckCols F ε δ : ℝ) := by
  rw [binSearchCheckCols_def]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

private lemma log_one_add_div_twelve_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε / 13 ≤ Real.log (1 + ε / 12) := by
  have hpos : 0 < 1 + ε / 12 := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hle : ε / 13 ≤ 1 - (1 + ε / 12)⁻¹ := by
    rw [← one_div, one_sub_div hpos.ne', add_sub_cancel_left, div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

private lemma binSearchMaxIdx_add_one_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF2 : 2 ≤ F.card) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) ≤ 57 * Real.log (F.card : ℝ) / ε := by
  have hF2r : (2 : ℝ) ≤ F.card := by exact_mod_cast hF2
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_ge : (0.69 : ℝ) ≤ Real.log (F.card : ℝ) :=
    hlog2_ge.trans (Real.log_le_log two_pos hF2r)
  have hL_pos : 0 < Real.log (F.card : ℝ) := by linarith
  have h6F_le : (6 : ℝ) * (F.card : ℝ) ≤ (F.card : ℝ) ^ 4 := by
    have hF3 : (8 : ℝ) ≤ (F.card : ℝ) ^ 3 :=
      (by norm_num : (8 : ℝ) = (2 : ℝ) ^ 3).symm ▸ pow_le_pow_left₀ (by norm_num) hF2r 3
    calc (6 : ℝ) * (F.card : ℝ) ≤ (F.card : ℝ) ^ 3 * (F.card : ℝ) := by nlinarith
      _ = (F.card : ℝ) ^ 4 := by ring
  have hlog6F : Real.log (6 * (F.card : ℝ)) ≤ 4 * Real.log (F.card : ℝ) :=
    (Real.log_le_log (by positivity) h6F_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog1ε := log_one_add_div_twelve_ge hε0 hε1
  have hdiv_le : Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12) ≤
      52 * Real.log (F.card : ℝ) / ε := by
    calc Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12)
        ≤ (4 * Real.log (F.card : ℝ)) / (ε / 13) :=
          div_le_div₀ (by positivity) hlog6F (by positivity) hlog1ε
      _ = 52 * Real.log (F.card : ℝ) / ε := by ring
  have hnn : 0 ≤ Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12) :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have hceil : (Nat.ceil (Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12)) : ℝ) ≤
      52 * Real.log (F.card : ℝ) / ε + 1 :=
    (Nat.ceil_lt_add_one hnn).le.trans (by linarith)
  have h3_le : (3 : ℝ) ≤ 5 * (Real.log (F.card : ℝ) / ε) := by
    rw [← mul_div_assoc, le_div_iff₀ hε0]; nlinarith
  rw [binSearchMaxIdx_def]
  push_cast
  calc (Nat.ceil (Real.log (6 * (F.card : ℝ)) / Real.log (1 + ε / 12)) : ℝ) + 1 + 1
      ≤ 52 * Real.log (F.card : ℝ) / ε + 3 := by linarith only [hceil]
    _ = 52 * (Real.log (F.card : ℝ) / ε) + 3 := by ring
    _ ≤ 52 * (Real.log (F.card : ℝ) / ε) + 5 * (Real.log (F.card : ℝ) / ε) :=
        by linarith only [h3_le]
    _ = 57 * Real.log (F.card : ℝ) / ε := by ring

/-- Explicit `O(√(log |F|) * log (log |F| / (δ * ε)) * log (log |F| / ε) / ε ^ 2)`
query-complexity upper bound for `binSearchAlg`, handling `|F| = 1` (`0` queries),
general `2 ≤ |F|`, and the regime `16 ≤ |F| ∨ ε ≤ 1 / 4` without `max 2`. -/
theorem binSearchQueries_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (binSearchQueries F ε δ : ℝ) ≤
        10 ^ 13 * Real.sqrt (Real.log (F.card : ℝ)) *
          Real.log (max 2 (Real.log (F.card : ℝ)) / (δ * ε)) *
          Real.log (max 2 (Real.log (F.card : ℝ)) / ε) / ε ^ 2 ∧
      (16 ≤ F.card ∨ ε ≤ 1 / 4 →
        (binSearchQueries F ε δ : ℝ) ≤
          10 ^ 13 * Real.sqrt (Real.log (F.card : ℝ)) *
            Real.log (Real.log (F.card : ℝ) / (δ * ε)) *
            Real.log (Real.log (F.card : ℝ) / ε) / ε ^ 2) := by
  rw [binSearchQueries_def]
  by_cases hF1 : F.card ≤ 1
  · have hFc : F.card = 1 := Nat.le_antisymm hF1 hF.card_pos
    simp [hFc]
  · have hF2 : 2 ≤ F.card := by omega
    have hF2r : (2 : ℝ) ≤ F.card := by exact_mod_cast hF2
    let L : ℝ := Real.log (F.card : ℝ)
    let M : ℝ := max 2 L
    let Alog : ℝ := Real.log (M / (δ * ε))
    let Blog : ℝ := Real.log (M / ε)
    have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL_ge : (0.69 : ℝ) ≤ L := hlog2_ge.trans (Real.log_le_log two_pos hF2r)
    have hM2 : (2 : ℝ) ≤ M := le_max_left 2 L
    have hM_pos : 0 < M := by linarith
    have hMε_ge : (2 : ℝ) ≤ M / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
    have hMδε_ge : (2 : ℝ) ≤ M / (δ * ε) := (le_div_iff₀ (mul_pos hδ0 hε0)).mpr (by nlinarith)
    have hAlog_ge : (0.69 : ℝ) ≤ Alog := hlog2_ge.trans (Real.log_le_log two_pos hMδε_ge)
    have hBlog_ge : (0.69 : ℝ) ≤ Blog := hlog2_ge.trans (Real.log_le_log two_pos hMε_ge)
    have hAlog_pos : 0 < Alog := by linarith
    have hBlog_pos : 0 < Blog := by linarith
    have hsqrt_ge : (0.8 : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have hR1 : ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) ≤ 57 * M / ε :=
      (binSearchMaxIdx_add_one_le hF2 hε0 hε1).trans (by gcongr; exact le_max_right _ _)
    have hR1_pos : (0 : ℝ) < (binSearchMaxIdx F ε + 1 : ℕ) := by positivity
    have h57_pow : (57 : ℝ) ≤ (M / ε) ^ 6 :=
      (by norm_num : (57 : ℝ) ≤ 2 ^ 6).trans (pow_le_pow_left₀ (by norm_num) hMε_ge 6)
    have hR1_pow : ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) ≤ (M / ε) ^ 7 := by
      calc ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) ≤ 57 * (M / ε) := by
            rw [mul_div_assoc']; exact hR1
        _ ≤ (M / ε) ^ 6 * (M / ε) := mul_le_mul_of_nonneg_right h57_pow (by positivity)
        _ = (M / ε) ^ 7 := by ring
    have hlog_R1 : Real.log ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) ≤ 7 * Blog :=
      (Real.log_le_log hR1_pos hR1_pow).trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have hIters_le : (binSearchIters F ε : ℝ) ≤ 13 * Blog := by
      have hpow2_le : (2 : ℝ) ^ Nat.log 2 (binSearchMaxIdx F ε + 1) ≤
          ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
      have hlog_nat : (Nat.log 2 (binSearchMaxIdx F ε + 1) : ℝ) * Real.log 2 ≤
          Real.log ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) := by
        calc (Nat.log 2 (binSearchMaxIdx F ε + 1) : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ Nat.log 2 (binSearchMaxIdx F ε + 1)) := by
              rw [Real.log_pow]
          _ ≤ Real.log ((binSearchMaxIdx F ε + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) hpow2_le
      have hnat_le : (Nat.log 2 (binSearchMaxIdx F ε + 1) : ℝ) ≤ 11 * Blog := by
        nlinarith only [hlog2_ge, hlog_nat, hlog_R1, hBlog_pos]
      rw [binSearchIters_def, Nat.cast_add, Nat.cast_one]
      linarith only [hnat_le, hBlog_ge]
    have hδ'_pos : 0 < binSearchDelta F ε δ := binSearchDelta_pos F ε hδ0
    have hδ'_lt1 : binSearchDelta F ε δ < 1 := binSearchDelta_lt_one F ε hδ1
    have hε'_pos : 0 < binSearchEps ε := binSearchEps_pos hε0
    have hε'_lt1 : binSearchEps ε < 1 := binSearchEps_lt_one hε1
    have hinv_δ' : 1 / binSearchDelta F ε δ ≤ 228 * (M / (δ * ε)) := by
      rw [binSearchDelta_def, one_div_div]
      calc 4 * ((binSearchMaxIdx F ε : ℝ) + 1) / δ
          ≤ 4 * (57 * M / ε) / δ := by
            have : (binSearchMaxIdx F ε : ℝ) + 1 ≤ 57 * M / ε := by exact_mod_cast hR1
            gcongr
        _ = 228 * (M / (δ * ε)) := by ring
    have h2_div_δ' : 2 / binSearchDelta F ε δ ≤ (M / (δ * ε)) ^ 10 := by
      have h456 : (456 : ℝ) ≤ (M / (δ * ε)) ^ 9 :=
        (by norm_num : (456 : ℝ) ≤ 2 ^ 9).trans (pow_le_pow_left₀ (by norm_num) hMδε_ge 9)
      calc 2 / binSearchDelta F ε δ = 2 * (1 / binSearchDelta F ε δ) := by ring
        _ ≤ 2 * (228 * (M / (δ * ε))) := by linarith only [hinv_δ']
        _ = 456 * (M / (δ * ε)) := by ring
        _ ≤ (M / (δ * ε)) ^ 9 * (M / (δ * ε)) := mul_le_mul_of_nonneg_right h456 (by positivity)
        _ = (M / (δ * ε)) ^ 10 := by ring
    have hlog_2δ' : Real.log (2 / binSearchDelta F ε δ) ≤ 10 * Alog :=
      (Real.log_le_log (by positivity) h2_div_δ').trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have hM_div_δ' : M / binSearchDelta F ε δ ≤ (M / (δ * ε)) ^ 10 := by
      have h228 : (228 : ℝ) ≤ (M / (δ * ε)) ^ 8 :=
        (by norm_num : (228 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hMδε_ge 8)
      have hM_le : M ≤ M / (δ * ε) := le_div_self hM_pos.le (mul_pos hδ0 hε0) (by nlinarith)
      calc M / binSearchDelta F ε δ = M * (1 / binSearchDelta F ε δ) := by ring
        _ ≤ M * (228 * (M / (δ * ε))) := mul_le_mul_of_nonneg_left hinv_δ' hM_pos.le
        _ ≤ (M / (δ * ε)) * (228 * (M / (δ * ε))) := by gcongr
        _ = 228 * (M / (δ * ε)) ^ 2 := by ring
        _ ≤ (M / (δ * ε)) ^ 8 * (M / (δ * ε)) ^ 2 := by gcongr
        _ = (M / (δ * ε)) ^ 10 := by ring
    have hlog_Mδ' : Real.log (M / binSearchDelta F ε δ) ≤ 10 * Alog :=
      (Real.log_le_log (by positivity) hM_div_δ').trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have h4_div_δ : 4 / δ ≤ (M / (δ * ε)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos (mul_pos hδ0 hε0))]
      have h4_le_M2 : 4 ≤ M ^ 2 := by nlinarith only [hM2]
      calc 4 * (δ * ε) ^ 2 = (4 * ε ^ 2 * δ) * δ := by ring
        _ ≤ (M ^ 2 * 1 * 1) * δ := by
            have h_inner : 4 * ε ^ 2 * δ ≤ M ^ 2 * 1 * 1 := by
              nlinarith only [h4_le_M2, hδ0, hδ1, hε2_le1]
            exact mul_le_mul_of_nonneg_right h_inner hδ0.le
        _ = M ^ 2 * δ := by ring
    have hlog_4δ : Real.log (4 / δ) ≤ 2 * Alog :=
      (Real.log_le_log (by positivity) h4_div_δ).trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have hcoarse_le : (coarseOptQueries (δ / 2) : ℝ) ≤
        1200 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
      have hc := (coarseOptQueries_le (half_pos hδ0) (by linarith)).1
      rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring] at hc
      have hA_le : 298 * Alog ≤ 1192 * Real.sqrt L * Alog * Blog := by
        have h12 : 1 ≤ 4 * Real.sqrt L * Blog := by nlinarith only [hsqrt_ge, hBlog_ge]
        calc 298 * Alog = 298 * Alog * 1 := by ring
          _ ≤ 298 * Alog * (4 * Real.sqrt L * Blog) := by gcongr
          _ = 1192 * Real.sqrt L * Alog * Blog := by ring
      have hpos : 0 ≤ Real.sqrt L * Alog * Blog := by positivity
      calc (coarseOptQueries (δ / 2) : ℝ) ≤ 149 * Real.log (4 / δ) := hc
        _ ≤ 149 * (2 * Alog) := by linarith only [hlog_4δ]
        _ = 298 * Alog := by ring
        _ ≤ 1192 * Real.sqrt L * Alog * Blog := hA_le
        _ ≤ 1200 * (Real.sqrt L * Alog * Blog) := by linarith only [hpos]
        _ ≤ 1200 * (Real.sqrt L * Alog * Blog) / ε ^ 2 :=
            le_div_self (by positivity) (sq_pos_of_pos hε0) hε2_le1
        _ = 1200 * Real.sqrt L * Alog * Blog / ε ^ 2 := by ring
    have hcheck_le : (binSearchCheckCols F ε δ : ℝ) ≤
        4000000 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
      have hpos_rhs : 0 ≤ 41 * Real.log (2 / binSearchDelta F ε δ) / (ε / 48) ^ 2 := by
        refine div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ?_)) (sq_nonneg _)
        rw [one_le_div hδ'_pos]; linarith only [hδ'_lt1]
      have hceil_le : (binSearchCheckCols F ε δ : ℝ) ≤
          944640 * Alog / ε ^ 2 + 1 := by
        rw [binSearchCheckCols_def, binSearchEps_def, Nat.cast_max, Nat.cast_one]
        have hpos_term : 0 ≤ 944640 * Alog / ε ^ 2 := by positivity
        refine max_le (by linarith only [hpos_term]) ?_
        calc (Nat.ceil (41 * Real.log (2 / binSearchDelta F ε δ) / (ε / 48) ^ 2) : ℝ)
            ≤ 41 * Real.log (2 / binSearchDelta F ε δ) / (ε / 48) ^ 2 + 1 :=
              (Nat.ceil_lt_add_one hpos_rhs).le
          _ ≤ 41 * (10 * Alog) / (ε / 48) ^ 2 + 1 := by gcongr
          _ = 944640 * Alog / ε ^ 2 + 1 := by ring
      have hA_sq : 944640 * Alog / ε ^ 2 ≤ 3778560 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hε0).le
        have h12 : 1 ≤ 4 * Real.sqrt L * Blog := by nlinarith only [hsqrt_ge, hBlog_ge]
        calc 944640 * Alog = 944640 * Alog * 1 := by ring
          _ ≤ 944640 * Alog * (4 * Real.sqrt L * Blog) := by gcongr
          _ = 3778560 * Real.sqrt L * Alog * Blog := by ring
      have h1_sq : (1 : ℝ) ≤ 8 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε0)]
        have hAB : 0.4 ≤ Alog * Blog := by nlinarith only [hAlog_ge, hBlog_ge]
        have h8 : 1 ≤ 8 * Real.sqrt L * (Alog * Blog) := by nlinarith only [hsqrt_ge, hAB]
        exact hε2_le1.trans (by linarith only [h8])
      calc (binSearchCheckCols F ε δ : ℝ) ≤ 944640 * Alog / ε ^ 2 + 1 := hceil_le
        _ ≤ 3778560 * Real.sqrt L * Alog * Blog / ε ^ 2 +
              8 * Real.sqrt L * Alog * Blog / ε ^ 2 := add_le_add hA_sq h1_sq
        _ = (3778560 + 8) * (Real.sqrt L * Alog * Blog / ε ^ 2) := by ring
        _ ≤ 4000000 * (Real.sqrt L * Alog * Blog / ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 4000000 * Real.sqrt L * Alog * Blog / ε ^ 2 := by ring
    have hsim_le : (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) : ℝ) ≤
        46080000000 * Real.sqrt L * Alog / ε ^ 2 := by
      have hs := (twoSidedSimQueries_le hF hε'_pos hε'_lt1 hδ'_pos hδ'_lt1).1
      calc (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) : ℝ)
          ≤ 2000000 * Real.sqrt L * Real.log (M / binSearchDelta F ε δ) / (ε / 48) ^ 2 := by
            simpa only [binSearchEps_def] using hs
        _ ≤ 2000000 * Real.sqrt L * (10 * Alog) / (ε / 48) ^ 2 := by gcongr
        _ = 46080000000 * Real.sqrt L * Alog / ε ^ 2 := by ring
    have hprod_le : ((binSearchIters F ε : ℝ) *
        (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) : ℝ)) ≤
        600000000000 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
      have hpos : 0 ≤ Real.sqrt L * Alog * Blog / ε ^ 2 := by positivity
      calc (binSearchIters F ε : ℝ) *
            (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) : ℝ)
          ≤ (13 * Blog) * (46080000000 * Real.sqrt L * Alog / ε ^ 2) :=
            mul_le_mul hIters_le hsim_le (Nat.cast_nonneg _) (by positivity)
        _ = 599040000000 * (Real.sqrt L * Alog * Blog / ε ^ 2) := by ring
        _ ≤ 600000000000 * (Real.sqrt L * Alog * Blog / ε ^ 2) := by linarith only [hpos]
        _ = 600000000000 * Real.sqrt L * Alog * Blog / ε ^ 2 := by ring
    have htot_uncond :
        ((coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
            binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) :
          ℕ) : ℝ) ≤
          10 ^ 12 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
      push_cast
      have hpos : 0 ≤ Real.sqrt L * Alog * Blog / ε ^ 2 := by positivity
      calc (coarseOptQueries (δ / 2) : ℝ) + (binSearchCheckCols F ε δ : ℝ) +
            (binSearchIters F ε : ℝ) *
              (twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) : ℝ)
          ≤ 1200 * Real.sqrt L * Alog * Blog / ε ^ 2 +
              4000000 * Real.sqrt L * Alog * Blog / ε ^ 2 +
              600000000000 * Real.sqrt L * Alog * Blog / ε ^ 2 :=
            add_le_add (add_le_add hcoarse_le hcheck_le) hprod_le
        _ = (1200 + 4000000 + 600000000000) * (Real.sqrt L * Alog * Blog / ε ^ 2) := by ring
        _ ≤ 10 ^ 12 * (Real.sqrt L * Alog * Blog / ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 10 ^ 12 * Real.sqrt L * Alog * Blog / ε ^ 2 := by ring
    have htot_10_13 :
        ((coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
            binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) :
          ℕ) : ℝ) ≤
          10 ^ 13 * Real.sqrt L * Alog * Blog / ε ^ 2 := by
      have hpos : 0 ≤ Real.sqrt L * Alog * Blog / ε ^ 2 := by positivity
      calc _ ≤ 10 ^ 12 * (Real.sqrt L * Alog * Blog / ε ^ 2) :=
            htot_uncond.trans_eq (by ring)
        _ ≤ 10 ^ 13 * (Real.sqrt L * Alog * Blog / ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 10 ^ 13 * Real.sqrt L * Alog * Blog / ε ^ 2 := by ring
    simp only [hF1, ↓reduceIte]
    refine ⟨htot_10_13, fun hcond ↦ ?_⟩
    rcases hcond with hF16 | hε4
    · have hL_gt2 : 2 < L := lt_trans Real.exp_one_gt_two
        (core_L_props hF16 hδ0 hδ1).1
      have hMeq : M = L := max_eq_right hL_gt2.le
      have hAeq : Alog = Real.log (L / (δ * ε)) := by dsimp [Alog]; rw [hMeq]
      have hBeq : Blog = Real.log (L / ε) := by dsimp [Blog]; rw [hMeq]
      rwa [hAeq, hBeq] at htot_10_13
    · have hLε_ge : (2.7 : ℝ) ≤ L / ε := by
        rw [le_div_iff₀ hε0]; nlinarith only [hL_ge, hε4, hε0]
      have hM_le_4L : M ≤ 4 * L := max_le (by linarith only [hL_ge]) (by linarith only [hL_ge])
      have h4_le_Lε2 : (4 : ℝ) ≤ (L / ε) ^ 2 :=
        (by norm_num : (4 : ℝ) ≤ 2.7 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hLε_ge 2)
      have hBlog_3 : Blog ≤ 3 * Real.log (L / ε) := by
        have hpow : M / ε ≤ (L / ε) ^ 3 := by
          calc M / ε ≤ (4 * L) / ε := div_le_div_of_nonneg_right hM_le_4L hε0.le
            _ = 4 * (L / ε) := by ring
            _ ≤ (L / ε) ^ 2 * (L / ε) := mul_le_mul_of_nonneg_right h4_le_Lε2 (by positivity)
            _ = (L / ε) ^ 3 := by ring
        exact (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; norm_num)
      have hLδε_ge : (2.7 : ℝ) ≤ L / (δ * ε) := by
        have hδε : δ * ε ≤ ε := mul_le_of_le_one_left hε0.le hδ1.le
        have : L / ε ≤ L / (δ * ε) := by
          rw [div_le_div_iff₀ hε0 (mul_pos hδ0 hε0)]
          exact mul_le_mul_of_nonneg_left hδε (by linarith only [hL_ge])
        linarith only [hLε_ge, this]
      have h4_le_Lδε2 : (4 : ℝ) ≤ (L / (δ * ε)) ^ 2 :=
        (by norm_num : (4 : ℝ) ≤ 2.7 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hLδε_ge 2)
      have hAlog_3 : Alog ≤ 3 * Real.log (L / (δ * ε)) := by
        have hpow : M / (δ * ε) ≤ (L / (δ * ε)) ^ 3 := by
          calc M / (δ * ε) ≤ (4 * L) / (δ * ε) :=
                div_le_div_of_nonneg_right hM_le_4L (mul_pos hδ0 hε0).le
            _ = 4 * (L / (δ * ε)) := by ring
            _ ≤ (L / (δ * ε)) ^ 2 * (L / (δ * ε)) :=
                mul_le_mul_of_nonneg_right h4_le_Lδε2 (by positivity)
            _ = (L / (δ * ε)) ^ 3 := by ring
        exact (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; norm_num)
      have hlogLε_nn : 0 ≤ Real.log (L / ε) := Real.log_nonneg (by linarith only [hLε_ge])
      have hlogLδε_nn : 0 ≤ Real.log (L / (δ * ε)) := Real.log_nonneg (by linarith only [hLδε_ge])
      calc _ ≤ 10 ^ 12 * Real.sqrt L * Alog * Blog / ε ^ 2 := htot_uncond
        _ ≤ 10 ^ 12 * Real.sqrt L * (3 * Real.log (L / (δ * ε))) *
              (3 * Real.log (L / ε)) / ε ^ 2 := by gcongr
        _ = (9 * 10 ^ 12) *
              (Real.sqrt L * Real.log (L / (δ * ε)) * Real.log (L / ε) / ε ^ 2) := by ring
        _ ≤ 10 ^ 13 *
              (Real.sqrt L * Real.log (L / (δ * ε)) * Real.log (L / ε) / ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 10 ^ 13 * Real.sqrt L * Real.log (L / (δ * ε)) *
              Real.log (L / ε) / ε ^ 2 := by ring

end QueryBound

/-! ### 2. Window Invariant, Probabilistic Union Bound, and `\label{thm:robust}` -/

section Robustness

private lemma binSearchBound_mono {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (k : Bool × ℤ) {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    binSearchBound F ε k z₁ ≤ binSearchBound F ε k z₂ := by
  rcases k with ⟨b, kz⟩
  cases b
  · rw [binSearchBound_def, binSearchBound_def]
    simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
  · rw [binSearchBound_def, binSearchBound_def]
    simp only [↓reduceIte]
    have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact zpow_le_zpow_right₀ (by linarith) (by omega)

private lemma exists_good_bound_idx {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε : ℝ} (hε0 : 0 < ε) {A : Matrix (Fin n) (Fin n) ℝ} {M_init : ℝ}
    (hM_lo : optFrob A F ≤ M_init) (hM_hi : M_init ≤ 6 * (F.card : ℝ) * optFrob A F) :
    ∃ zStar : ℕ, zStar ≤ binSearchMaxIdx F ε ∧
      optFrob A F ≤ binSearchBound F ε (binSearchInitKey ε M_init) zStar ∧
      binSearchBound F ε (binSearchInitKey ε M_init) zStar ≤ (1 + ε / 12) * optFrob A F := by
  by_cases hM0 : M_init ≤ 0
  · have hopt0 : optFrob A F = 0 := le_antisymm (hM_lo.trans hM0) (optFrob_nonneg A F)
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩ <;>
      simp only [binSearchInitKey_def, hM0, ↓reduceIte, binSearchBound_def, Bool.false_eq_true,
        hopt0, mul_zero, le_refl]
  · push Not at hM0
    have hopt_pos : 0 < optFrob A F := by
      by_contra hle; push Not at hle
      have h0 : 6 * (F.card : ℝ) * optFrob A F ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith
    let r : ℝ := 1 + ε / 12
    have hr1 : 1 < r := by dsimp [r]; linarith
    have hrpos : 0 < r := zero_lt_one.trans hr1
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    let kz : ℤ := Int.ceil (Real.log M_init / Real.log r)
    have hk_eq : binSearchInitKey ε M_init = (true, kz) := by
      simp only [binSearchInitKey_def, not_le_of_gt hM0, ↓reduceIte, kz, r]
    have hlog_M_hi : Real.log M_init ≤ (kz : ℝ) * Real.log r := by
      have hc : Real.log M_init / Real.log r ≤ (kz : ℝ) := Int.le_ceil _
      exact (div_le_iff₀ hlogr_pos).mp hc
    have hlog_M_lo : ((kz - 1 : ℤ) : ℝ) * Real.log r < Real.log M_init := by
      have hc : (kz : ℝ) - 1 < Real.log M_init / Real.log r := by
        linarith [Int.ceil_lt_add_one (Real.log M_init / Real.log r)]
      push_cast
      exact (lt_div_iff₀ hlogr_pos).mp hc
    have hrz_hi : M_init ≤ r ^ kz := by
      calc M_init = Real.exp (Real.log M_init) := (Real.exp_log hM0).symm
        _ ≤ Real.exp ((kz : ℝ) * Real.log r) := Real.exp_le_exp.mpr hlog_M_hi
        _ = r ^ kz := by rw [← Real.rpow_intCast, Real.rpow_def_of_pos hrpos, mul_comm]
    have hrz_lo : r ^ (kz - 1) < M_init := by
      calc r ^ (kz - 1) = Real.exp (((kz - 1 : ℤ) : ℝ) * Real.log r) := by
            rw [← Real.rpow_intCast, Real.rpow_def_of_pos hrpos, mul_comm]
        _ < Real.exp (Real.log M_init) := Real.exp_lt_exp.mpr hlog_M_lo
        _ = M_init := Real.exp_log hM0
    have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    have hM0_lt : binSearchBound F ε (true, kz) 0 < optFrob A F := by
      rw [binSearchBound_def]
      simp only [Nat.cast_zero, add_zero, ite_true]
      rw [div_lt_iff₀ (by positivity)]
      exact hrz_lo.trans_le (by linarith)
    let R_hi := binSearchMaxIdx F ε
    have h6F_le : 6 * (F.card : ℝ) ≤ r ^ (R_hi - 1 : ℤ) := by
      have hceil_le : Real.log (6 * (F.card : ℝ)) / Real.log r ≤ ((R_hi - 1 : ℕ) : ℝ) := by
        dsimp only [R_hi, r]; rw [binSearchMaxIdx_def, Nat.add_sub_cancel]
        exact Nat.le_ceil _
      have hmul_le : Real.log (6 * (F.card : ℝ)) ≤ ((R_hi - 1 : ℕ) : ℝ) * Real.log r :=
        (div_le_iff₀ hlogr_pos).mp hceil_le
      calc 6 * (F.card : ℝ) = Real.exp (Real.log (6 * (F.card : ℝ))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (((R_hi - 1 : ℕ) : ℝ) * Real.log r) := Real.exp_le_exp.mpr hmul_le
        _ = r ^ ((R_hi - 1 : ℕ) : ℤ) := by
            rw [← Real.rpow_intCast, Int.cast_natCast, Real.rpow_def_of_pos hrpos, mul_comm]
        _ = r ^ ((R_hi : ℤ) - 1) := by
            have hR1 : 1 ≤ R_hi := binSearchMaxIdx_pos F ε
            congr 1; omega
    have hMR_ge : optFrob A F ≤ binSearchBound F ε (true, kz) R_hi := by
      rw [binSearchBound_def]
      simp only [ite_true]
      rw [le_div_iff₀ (by positivity)]
      have hpow_eq : r ^ (kz + (R_hi : ℤ) - 1) = r ^ kz * r ^ ((R_hi : ℤ) - 1) := by
        rw [← zpow_add₀ hrpos.ne']; congr 1; omega
      rw [hpow_eq]
      calc optFrob A F * (6 * (F.card : ℝ)) ≤ M_init * (6 * (F.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_lo (by positivity)
        _ ≤ r ^ kz * r ^ ((R_hi : ℤ) - 1) :=
            mul_le_mul hrz_hi h6F_le (by positivity) (by positivity)
    let P : ℕ → Prop := fun z ↦ optFrob A F ≤ binSearchBound F ε (true, kz) z
    classical
    have hex : ∃ z : ℕ, P z := ⟨R_hi, hMR_ge⟩
    let zStar := Nat.find hex
    have hzStar_spec : P zStar := Nat.find_spec hex
    have hzStar_le : zStar ≤ R_hi := Nat.find_le hMR_ge
    have hzStar_pos : 0 < zStar := by
      by_contra h0
      have hz0 : zStar = 0 := by omega
      have hbad : P 0 := hz0 ▸ hzStar_spec
      linarith [hbad, hM0_lt]
    have hprev_lt : binSearchBound F ε (true, kz) (zStar - 1) < optFrob A F :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt hzStar_pos Nat.one_pos))
    have hstep_eq : binSearchBound F ε (true, kz) zStar =
        r * binSearchBound F ε (true, kz) (zStar - 1) := by
      simp only [binSearchBound_def, ite_true]
      have hpow : r ^ (kz + (zStar : ℤ) - 1) = r * r ^ (kz + ((zStar - 1 : ℕ) : ℤ) - 1) := by
        rw [← zpow_one_add₀ hrpos.ne']
        congr 1; omega
      rw [hpow, mul_div_assoc']
    refine ⟨zStar, hzStar_le, hk_eq ▸ hzStar_spec, ?_⟩
    rw [hk_eq, hstep_eq]
    exact (mul_lt_mul_of_pos_left hprev_lt hrpos).le

private lemma binSearch_ideal_accuracy {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    {M_init : ℝ} (hM_lo : optFrob A F ≤ M_init)
    (hM_hi : M_init ≤ 6 * (F.card : ℝ) * optFrob A F)
    (B_cand : Fin (binSearchMaxIdx F ε + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hMem : ∀ z : Fin (binSearchMaxIdx F ε + 1), B_cand z ∈ F)
    (hSk : ∀ z : Fin (binSearchMaxIdx F ε + 1),
      (1 - ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand z‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) ∧
      (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) ≤
        (1 + ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand z‖))
    (hSim : ∀ z : Fin (binSearchMaxIdx F ε + 1),
      optFrob A F ≤ binSearchBound F ε (binSearchInitKey ε M_init) z.1 →
      B_cand z ∈ F ∧ (open scoped Matrix.Norms.Frobenius in ‖A - B_cand z‖) ≤
        (3 + ε / 48) * binSearchBound F ε (binSearchInitKey ε M_init) z.1) :
    let st := binSearchIdealLoop F ε δ (binSearchInitKey ε M_init) A sketch B_cand
      (binSearchIters F ε)
    st.2.1 = true ∧ st.2.2 ∈ F ∧
      (open scoped Matrix.Norms.Frobenius in ‖A - st.2.2‖) ≤ (3 + ε) * optFrob A F := by
  let R_hi := binSearchMaxIdx F ε
  let K := binSearchIters F ε
  let k_init := binSearchInitKey ε M_init
  obtain ⟨zStar, hzStar_le, hMz_lo, hMz_hi⟩ := exists_good_bound_idx hF hε0 hM_lo hM_hi
  let MStar := binSearchBound F ε k_init zStar
  let BestValid (best : Bool × Matrix (Fin n) (Fin n) ℝ) : Prop :=
    best.1 = true → best.2 ∈ F ∧
      (1 - ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - best.2‖) ≤
        (open scoped Matrix.Norms.Frobenius in ‖A * sketch - best.2 * sketch‖)
  let BestGood (best : Bool × Matrix (Fin n) (Fin n) ℝ) : Prop :=
    best.1 = true ∧
      (open scoped Matrix.Norms.Frobenius in ‖A * sketch - best.2 * sketch‖) ≤
        (3 + ε / 6) * MStar
  have hge_ok : ∀ z : Fin (R_hi + 1), zStar ≤ z.1 →
      (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) ≤
        (3 + ε / 6) * binSearchBound F ε k_init z.1 := by
    intro z hz
    have hM_ge : optFrob A F ≤ binSearchBound F ε k_init z.1 :=
      hMz_lo.trans (binSearchBound_mono F hF hε0 k_init hz)
    have hnorm := (hSim z hM_ge).2
    have hsk_hi := (hSk z).2
    have hM_nn : 0 ≤ binSearchBound F ε k_init z.1 := (optFrob_nonneg A F).trans hM_ge
    have hfac : (1 + ε / 48) * (3 + ε / 48) ≤ 3 + ε / 6 := by nlinarith
    calc (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖)
        ≤ (1 + ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand z‖) := hsk_hi
      _ ≤ (1 + ε / 48) * ((3 + ε / 48) * binSearchBound F ε k_init z.1) :=
          mul_le_mul_of_nonneg_left hnorm (by linarith)
      _ = ((1 + ε / 48) * (3 + ε / 48)) * binSearchBound F ε k_init z.1 := by ring
      _ ≤ (3 + ε / 6) * binSearchBound F ε k_init z.1 :=
          mul_le_mul_of_nonneg_right hfac hM_nn
  have hBestValid : ∀ t : ℕ,
      BestValid (binSearchIdealLoop F ε δ k_init A sketch B_cand t).2 := by
    intro t
    induction t with
    | zero => intro h; simp only [binSearchIdealLoop_zero] at h; exact absurd h (by decide)
    | succ t ih =>
      rw [binSearchIdealLoop_succ]
      dsimp only
      split_ifs with hw hok hb1 hlt
      · exact ih
      · intro _; exact ⟨hMem _, (hSk _).1⟩
      · intro _; exact ⟨hMem _, (hSk _).1⟩
      · exact ih
      · exact ih
  have hBestGood_step : ∀ (best : Bool × Matrix (Fin n) (Fin n) ℝ) (z : Fin (R_hi + 1)),
      let ok : Bool := by
        classical
        exact decide ((open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) ≤
          (3 + ε / 6) * binSearchBound F ε k_init z.1)
      let best' := if ok then
          if !best.1 then (true, B_cand z)
          else if (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) <
              (open scoped Matrix.Norms.Frobenius in ‖A * sketch - best.2 * sketch‖) then
            (true, B_cand z)
          else best
        else best
      (BestGood best → BestGood best') ∧
      (ok = true → z.1 ≤ zStar → BestGood best') := by
    intro best z
    refine ⟨fun hgood ↦ ?_, fun hok hz ↦ ?_⟩
    · split_ifs with hok hb1 hlt
      · exact absurd hgood.1 (by simp_all)
      · exact ⟨rfl, hlt.le.trans hgood.2⟩
      · exact hgood
      · exact hgood
    · have hok_le : (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) ≤
          (3 + ε / 6) * binSearchBound F ε k_init z.1 := of_decide_eq_true (by simpa using hok)
      have hM_le : binSearchBound F ε k_init z.1 ≤ MStar := binSearchBound_mono F hF hε0 k_init hz
      have herr_z : (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) ≤
          (3 + ε / 6) * MStar := hok_le.trans (mul_le_mul_of_nonneg_left hM_le (by linarith))
      simp only [hok, ↓reduceIte]
      split_ifs with hb1 hlt
      · exact ⟨rfl, herr_z⟩
      · exact ⟨rfl, herr_z⟩
      · exact ⟨Bool.eq_true_of_not_eq_false (by simpa using hb1), (not_lt.mp hlt).trans herr_z⟩
  have hWinInv : ∀ (t : ℕ), t ≤ K →
      let st := binSearchIdealLoop F ε δ k_init A sketch B_cand t
      if st.1.1 then
        st.1.2.1 ≤ st.1.2.2 ∧ st.1.2.2 ≤ R_hi ∧ st.1.2.2 - st.1.2.1 + 1 < 2 ^ (K - t) ∧
          ((st.1.2.1 ≤ zStar ∧ zStar ≤ st.1.2.2) ∨ BestGood st.2)
      else BestGood st.2 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [binSearchIdealLoop_zero, ite_true, Nat.sub_zero]
      refine ⟨Nat.zero_le _, le_rfl, ?_, Or.inl ⟨Nat.zero_le _, hzStar_le⟩⟩
      simp only [K, binSearchIters_def]
      exact Nat.lt_pow_succ_log_self one_lt_two _
    | succ t ih =>
      intro ht
      have iht := ih (Nat.le_of_succ_le ht)
      change if (binSearchIdealLoop F ε δ k_init A sketch B_cand (t + 1)).1.1 then _ else _
      set st_t := binSearchIdealLoop F ε δ k_init A sketch B_cand t
      have hsucc_eq : binSearchIdealLoop F ε δ k_init A sketch B_cand (t + 1) =
          if !st_t.1.1 then st_t
          else
            let z := binSearchMid st_t.1.2.1 st_t.1.2.2 R_hi
            let ok := by
              classical
              exact decide ((open scoped Matrix.Norms.Frobenius in
                ‖A * sketch - B_cand z * sketch‖) ≤ (3 + ε / 6) * binSearchBound F ε k_init z.1)
            let best' := if ok then
                if !st_t.2.1 then (true, B_cand z)
                else if (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) <
                    (open scoped Matrix.Norms.Frobenius in
                      ‖A * sketch - st_t.2.2 * sketch‖) then
                  (true, B_cand z)
                else st_t.2
              else st_t.2
            (binSearchNextWin R_hi st_t.1 ok, best') := rfl
      rw [hsucc_eq]
      by_cases hact : st_t.1.1 = false
      · simp only [hact, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at iht ⊢
        exact iht
      · have hact_t : st_t.1.1 = true := Bool.eq_true_of_not_eq_false hact
        simp only [hact_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at iht ⊢
        set L := st_t.1.2.1
        set R := st_t.1.2.2
        rcases iht with ⟨hLR, hR_hi, hwidth, hloc⟩
        set z := binSearchMid L R R_hi
        set half := 2 ^ (K - (t + 1))
        have hz_val : z.1 = (L + R) / 2 := by
          dsimp only [z]; rw [binSearchMid_val]; exact min_eq_left (by omega)
        have hpow_split : 2 ^ (K - t) = 2 * half := by
          have hk_sub : K - t = (K - (t + 1)) + 1 := by omega
          dsimp [half]; rw [hk_sub, pow_succ']
        have hwidth' : R - L + 1 < 2 * half := hpow_split ▸ hwidth
        have hhalf_left : L < z.1 → (z.1 - 1) - L + 1 < half := by
          intro hLz; omega
        have hhalf_right : z.1 < R → R - (z.1 + 1) + 1 < half := by
          intro hzR; omega
        classical
        set ok : Bool := decide ((open scoped Matrix.Norms.Frobenius in
          ‖A * sketch - B_cand z * sketch‖) ≤ (3 + ε / 6) * binSearchBound F ε k_init z.1)
        obtain ⟨hstep_mono, hstep_le⟩ := hBestGood_step st_t.2 z
        by_cases hok_f : ok = false
        · have hne : z.1 < zStar := by
            by_contra hge
            have hgt := hge_ok z (Nat.le_of_not_lt hge)
            exact absurd (decide_eq_true hgt) (by simp [ok, hok_f])
          have hwin_eq : binSearchNextWin R_hi st_t.1 ok =
              if z.1 < R then (true, z.1 + 1, R) else (false, 0, 0) := by
            rw [binSearchNextWin_def]
            simp only [hok_f, hact_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hwin_eq]
          rcases hloc with ⟨_, hstarR⟩ | hg
          · have hzR : z.1 < R := hne.trans_le hstarR
            simp only [hzR, ↓reduceIte]
            exact ⟨by omega, hR_hi, hhalf_right hzR, Or.inl ⟨hne, hstarR⟩⟩
          · by_cases hzR : z.1 < R
            · simp only [hzR, ↓reduceIte]
              exact ⟨by omega, hR_hi, hhalf_right hzR, Or.inr (hstep_mono hg)⟩
            · simp only [hzR, Bool.false_eq_true, ↓reduceIte]
              exact hstep_mono hg
        · have hok_t : ok = true := Bool.eq_true_of_not_eq_false hok_f
          have hwin_eq : binSearchNextWin R_hi st_t.1 ok =
              if L < z.1 then (true, L, z.1 - 1) else (false, 0, 0) := by
            rw [binSearchNextWin_def]
            simp only [hok_t, hact_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hwin_eq]
          have hbest_if : z.1 ≤ zStar ∨ BestGood st_t.2 →
              BestGood (if ok then
                if !st_t.2.1 then (true, B_cand z)
                else if (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_cand z * sketch‖) <
                    (open scoped Matrix.Norms.Frobenius in
                      ‖A * sketch - st_t.2.2 * sketch‖) then
                  (true, B_cand z)
                else st_t.2
              else st_t.2) := by
            intro hor
            rcases hor with hz_le | hg
            · exact hstep_le hok_t hz_le
            · exact hstep_mono hg
          by_cases hLz : L < z.1
          · simp only [hLz, ↓reduceIte]
            refine ⟨by omega, by omega, hhalf_left hLz, ?_⟩
            by_cases hz_gt : zStar < z.1
            · rcases hloc with ⟨hLz', _⟩ | hg
              · exact Or.inl ⟨hLz', by omega⟩
              · exact Or.inr (hbest_if (Or.inr hg))
            · exact Or.inr (hbest_if (Or.inl (Nat.le_of_not_lt hz_gt)))
          · simp only [hLz, Bool.false_eq_true, ↓reduceIte]
            rcases hloc with ⟨hLz', _⟩ | hg
            · exact hbest_if (Or.inl (by omega))
            · exact hbest_if (Or.inr hg)
  have hfinal_inv := hWinInv K le_rfl
  dsimp only at hfinal_inv
  set stK := binSearchIdealLoop F ε δ k_init A sketch B_cand K
  have hfinal_f : stK.1.1 = false := by
    by_contra hnt
    have ht : stK.1.1 = true := Bool.eq_true_of_not_eq_false hnt
    have hbad := hfinal_inv
    simp only [ht, ↓reduceIte] at hbad
    have hL_le_R := hbad.1
    have hlt1 : stK.1.2.2 - stK.1.2.1 + 1 < 2 ^ (K - K) := hbad.2.2.1
    rw [Nat.sub_self, pow_zero] at hlt1
    omega
  have hGoodK : BestGood stK.2 := by
    simpa only [hfinal_f, Bool.false_eq_true, ↓reduceIte] using hfinal_inv
  have hValidK := hBestValid K hGoodK.1
  have h1ε_pos : 0 < 1 - ε / 48 := by linarith
  have hfac_final : (3 + ε / 6) * (1 + ε / 12) ≤ (3 + ε) * (1 - ε / 48) := by nlinarith
  have hopt_nn : 0 ≤ optFrob A F := optFrob_nonneg A F
  have hmul_le : (1 - ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - stK.2.2‖) ≤
      (1 - ε / 48) * ((3 + ε) * optFrob A F) :=
    calc (1 - ε / 48) * (open scoped Matrix.Norms.Frobenius in ‖A - stK.2.2‖)
        ≤ (open scoped Matrix.Norms.Frobenius in ‖A * sketch - stK.2.2 * sketch‖) := hValidK.2
      _ ≤ (3 + ε / 6) * MStar := hGoodK.2
      _ ≤ (3 + ε / 6) * ((1 + ε / 12) * optFrob A F) :=
          mul_le_mul_of_nonneg_left hMz_hi (by linarith)
      _ = ((3 + ε / 6) * (1 + ε / 12)) * optFrob A F := by ring
      _ ≤ ((3 + ε) * (1 - ε / 48)) * optFrob A F :=
          mul_le_mul_of_nonneg_right hfac_final hopt_nn
      _ = (1 - ε / 48) * ((3 + ε) * optFrob A F) := by ring
  exact ⟨hGoodK.1, hValidK.1, le_of_mul_le_mul_left hmul_le h1ε_pos⟩

private lemma measurable_run_left {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out]
    (alg : AdaptiveMatvecAlg n m Ω Out) (halg : alg.IsMeasurable)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun ω : Ω ↦ alg.run ω A :=
  halg.measurable_run.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω ↦ A))

private lemma binSearchInitKey_real_measurable (ε : ℝ) :
    Measurable (binSearchInitKey ε) := by
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.prodMk measurable_const ?_
  intro s _
  have heq : (fun m : ℝ ↦ Int.ceil (Real.log m / Real.log (1 + ε / 12))) ⁻¹' s =
      ⋃ z ∈ s, {m | (z : ℝ) - 1 < Real.log m / Real.log (1 + ε / 12) ∧
        Real.log m / Real.log (1 + ε / 12) ≤ z} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hm ↦ ⟨_, hm, Int.ceil_eq_iff.mp rfl⟩,
      fun ⟨z, hz, hlt, hle⟩ ↦ (Int.ceil_eq_iff.mpr ⟨hlt, hle⟩).symm ▸ hz⟩
  rw [heq]
  refine MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hlog : Measurable fun m : ℝ ↦ Real.log m / Real.log (1 + ε / 12) :=
    Real.measurable_log.div_const _
  exact (measurableSet_lt measurable_const hlog).inter (measurableSet_le hlog measurable_const)

private lemma binSearchInitKey_measurable {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun ω : BinarySearchSpace F ε δ ↦
      binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).run ω.1 A) :=
  (binSearchInitKey_real_measurable ε).comp
    ((measurable_run_left (coarseOptAlg F hF (δ / 2))
      (isMeasurable_coarseOptAlg F hF (δ / 2)) A).comp measurable_fst)

private lemma binSearchCand_measurable {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin (binSearchMaxIdx F ε + 1)) :
    Measurable fun ω : BinarySearchSpace F ε δ ↦
      (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
        (binSearchBound F ε (binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).run ω.1 A))
          z.1)).run (ω.2.2 z) A := by
  refine measurable_apply_of_countable (β := Bool × ℤ) (γ := Matrix (Fin n) (Fin n) ℝ)
    (binSearchInitKey_measurable F hF ε δ A)
    (g := fun k ω ↦ (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
      (binSearchBound F ε k z.1)).run (ω.2.2 z) A)
    fun k ↦ ?_
  have hrun := measurable_run_left
    (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) (binSearchBound F ε k z.1))
    (isMeasurable_twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
      (binSearchBound F ε k z.1)) A
  exact hrun.comp ((measurable_pi_apply z).comp (measurable_snd.comp measurable_snd))

private lemma badCoarse_real_lt {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    (binSearchMeasure F ε δ).real
      {ω | ¬ (optFrob A F ≤ (coarseOptAlg F hF (δ / 2)).run ω.1 A ∧
        (coarseOptAlg F hF (δ / 2)).run ω.1 A ≤ 6 * (F.card : ℝ) * optFrob A F)} < δ / 2 := by
  let M_init_fn (ω₁ : Fin (coarseOptRounds (δ / 2)) → Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
    (coarseOptAlg F hF (δ / 2)).run ω₁ A
  have hM_meas : Measurable M_init_fn :=
    measurable_run_left (coarseOptAlg F hF (δ / 2)) (isMeasurable_coarseOptAlg F hF (δ / 2)) A
  let G₁ := {ω₁ | optFrob A F ≤ M_init_fn ω₁ ∧
    M_init_fn ω₁ ≤ 6 * (F.card : ℝ) * optFrob A F}
  have hG₁_meas : MeasurableSet G₁ :=
    (measurableSet_le measurable_const hM_meas).inter (measurableSet_le hM_meas measurable_const)
  have hmp : MeasurePreserving (Prod.fst : BinarySearchSpace F ε δ → _)
      (binSearchMeasure F ε δ) (coarseOptMeasure n (δ / 2)) :=
    measurePreserving_fst
  have hcompl_lt : (coarseOptMeasure n (δ / 2)).real G₁ᶜ < δ / 2 := by
    have hgt := coarse_upper_bound_claim hF (half_pos hδ0) (by linarith) A
    have hG1_eq : {ω | optFrob A F ≤ (coarseOptAlg F hF (δ / 2)).run ω A ∧
        (coarseOptAlg F hF (δ / 2)).run ω A ≤ 6 * (F.card : ℝ) * optFrob A F} = G₁ := rfl
    rw [hG1_eq] at hgt
    rw [measureReal_compl hG₁_meas, probReal_univ]
    linarith only [hgt]
  have hpre_eq : {ω : BinarySearchSpace F ε δ |
      ¬ (optFrob A F ≤ (coarseOptAlg F hF (δ / 2)).run ω.1 A ∧
        (coarseOptAlg F hF (δ / 2)).run ω.1 A ≤ 6 * (F.card : ℝ) * optFrob A F)} =
      Prod.fst ⁻¹' G₁ᶜ := rfl
  rw [hpre_eq, measureReal_def, hmp.measure_preimage hG₁_meas.compl.nullMeasurableSet,
    ← measureReal_def]
  exact hcompl_lt

private lemma badCheck_real_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin (binSearchMaxIdx F ε + 1)) :
    (binSearchMeasure F ε δ).real
      {ω | let sk := scaledRademacherSketch n (binSearchCheckCols F ε δ) fun c r ↦ ω.2.1 (c, r)
        let B := (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
          (binSearchBound F ε (binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).run ω.1 A))
            z.1)).run (ω.2.2 z) A
        ¬ ((1 - binSearchEps ε) * (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖A * sk - B * sk‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖A * sk - B * sk‖) ≤
            (1 + binSearchEps ε) * (open scoped Matrix.Norms.Frobenius in ‖A - B‖))} ≤
      binSearchDelta F ε δ := by
  let R_hi := binSearchMaxIdx F ε; let ε' := binSearchEps ε; let δ' := binSearchDelta F ε δ
  let ℓ := binSearchCheckCols F ε δ
  have hε'0 : 0 < ε' := binSearchEps_pos hε0
  have hε'1 : ε' < 1 := binSearchEps_lt_one hε1
  have hδ'0 : 0 < δ' := binSearchDelta_pos F ε hδ0
  have hδ'1 : δ' < 1 := binSearchDelta_lt_one F ε hδ1
  have hℓ_spec : 41 * Real.log (2 / δ') / ε' ^ 2 ≤ (ℓ : ℝ) := binSearchCheckCols_ge_spec F ε δ
  let P₁ := coarseOptMeasure n (δ / 2); let P₂ := rademacherSketchMeasure n ℓ
  let P₃ := Measure.pi fun _ : Fin (R_hi + 1) ↦ twoSidedSimMeasure F ε' δ'
  let B_cand_fn (ω : BinarySearchSpace F ε δ) : Matrix (Fin n) (Fin n) ℝ :=
    (twoSidedSimAlg F hF ε' δ' (binSearchBound F ε (binSearchInitKey ε
      ((coarseOptAlg F hF (δ / 2)).run ω.1 A)) z.1)).run (ω.2.2 z) A
  let BadCheck : Set (BinarySearchSpace F ε δ) :=
    {ω | let sk := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
      ¬ ((1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn ω‖) ≤
          (open scoped Matrix.Norms.Frobenius in ‖A * sk - B_cand_fn ω * sk‖) ∧
        (open scoped Matrix.Norms.Frobenius in ‖A * sk - B_cand_fn ω * sk‖) ≤
          (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn ω‖))}
  have hB_meas : Measurable B_cand_fn := binSearchCand_measurable F hF ε δ A z
  have hnormA_meas : Measurable fun ω : BinarySearchSpace F ε δ ↦
      open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn ω‖ :=
    measurable_frobeniusNorm _ fun r c ↦ measurable_const.sub
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hB_meas))
  have hsk_meas (a : Fin n) (b : Fin ℓ) : Measurable fun ω : BinarySearchSpace F ε δ ↦
      (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)) a b := by
    simp only [scaledRademacherSketch_apply]
    exact ((measurable_pi_apply (b, a)).comp (measurable_fst.comp measurable_snd)).div_const _
  have hnormS_meas : Measurable fun ω : BinarySearchSpace F ε δ ↦
      open scoped Matrix.Norms.Frobenius in
        ‖A * (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)) -
          B_cand_fn ω * (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r))‖ := by
    refine measurable_frobeniusNorm _ fun r c ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    refine (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
      (hsk_meas l c)).sub (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
    exact ((measurable_pi_apply l).comp ((measurable_pi_apply r).comp hB_meas)).mul
      (hsk_meas l c)
  have hBadCheck_meas : MeasurableSet BadCheck :=
    ((measurableSet_le (measurable_const.mul hnormA_meas) hnormS_meas).inter
      (measurableSet_le hnormS_meas (measurable_const.mul hnormA_meas))).compl
  have hprod1 : binSearchMeasure F ε δ BadCheck =
      ∫⁻ ω₁, (P₂.prod P₃) (Prod.mk ω₁ ⁻¹' BadCheck) ∂P₁ := by
    rw [binSearchMeasure_def]
    exact Measure.prod_apply hBadCheck_meas
  have hfiber1 (ω₁ : Fin (coarseOptRounds (δ / 2)) → Matrix (Fin n) (Fin 2) ℝ) :
      (P₂.prod P₃) (Prod.mk ω₁ ⁻¹' BadCheck) ≤ ENNReal.ofReal δ' := by
    have hm1 : MeasurableSet (Prod.mk ω₁ ⁻¹' BadCheck) :=
      hBadCheck_meas.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.prod_apply_symm hm1]
    have hfiber2 (ω₃ : Fin (R_hi + 1) → TwoSidedSimSpace F ε' δ') :
        P₂ {ω₂ | (ω₂, ω₃) ∈ Prod.mk ω₁ ⁻¹' BadCheck} ≤ ENNReal.ofReal δ' := by
      let B₀ := B_cand_fn (ω₁, (fun _ ↦ 0, ω₃))
      have hpre_eq : {ω₂ | (ω₂, ω₃) ∈ Prod.mk ω₁ ⁻¹' BadCheck} =
          {ω₂ : Fin ℓ × Fin n → ℝ | ¬((1 - ε') *
            (open scoped Matrix.Norms.Frobenius in ‖A - B₀‖) ≤
            (open scoped Matrix.Norms.Frobenius in
              ‖(A - B₀) * scaledRademacherSketch n ℓ (fun c r ↦ ω₂ (c, r))‖) ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖(A - B₀) * scaledRademacherSketch n ℓ (fun c r ↦ ω₂ (c, r))‖) ≤
            (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B₀‖))} := by
        ext ω₂
        simp only [BadCheck, Set.mem_preimage, Matrix.sub_mul]
        exact Iff.rfl
      rw [hpre_eq]
      have hlt := fact_hutch_standard_fail_lt (iIndepFun_rademacherSketchMeasure n ℓ)
        (hasLaw_rademacherSketchMeasure n ℓ) (A - B₀) hε'0 hε'1 hδ'0 hδ'1 hℓ_spec
      have hrle := hlt.le
      rw [measureReal_def] at hrle
      exact (ENNReal.ofReal_toReal (measure_ne_top P₂ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hrle)
    calc ∫⁻ ω₃, P₂ {ω₂ | (ω₂, ω₃) ∈ Prod.mk ω₁ ⁻¹' BadCheck} ∂P₃
        ≤ ∫⁻ _ω₃, ENNReal.ofReal δ' ∂P₃ := lintegral_mono hfiber2
      _ = ENNReal.ofReal δ' * P₃ Set.univ := lintegral_const _
      _ = ENNReal.ofReal δ' := by simp [measure_univ]
  have hP_le : binSearchMeasure F ε δ BadCheck ≤ ENNReal.ofReal δ' := by
    rw [hprod1]
    calc ∫⁻ ω₁, (P₂.prod P₃) (Prod.mk ω₁ ⁻¹' BadCheck) ∂P₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal δ' ∂P₁ := lintegral_mono hfiber1
      _ = ENNReal.ofReal δ' * P₁ Set.univ := lintegral_const _
      _ = ENNReal.ofReal δ' := by simp [measure_univ]
  change (binSearchMeasure F ε δ).real BadCheck ≤ δ'
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
    (ENNReal.toReal_ofReal hδ'0.le)

private lemma badSim_real_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin (binSearchMaxIdx F ε + 1)) :
    (binSearchMeasure F ε δ).real
      {ω | let M_z := binSearchBound F ε (binSearchInitKey ε
          ((coarseOptAlg F hF (δ / 2)).run ω.1 A)) z.1
        let B := (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).run
          (ω.2.2 z) A
        optFrob A F ≤ M_z ∧
          ¬ (B ∈ F ∧ (open scoped Matrix.Norms.Frobenius in ‖A - B‖) ≤
            (3 + binSearchEps ε) * M_z)} ≤
      binSearchDelta F ε δ := by
  let R_hi := binSearchMaxIdx F ε; let ε' := binSearchEps ε; let δ' := binSearchDelta F ε δ
  let ℓ := binSearchCheckCols F ε δ
  have hε'0 : 0 < ε' := binSearchEps_pos hε0
  have hε'1 : ε' < 1 := binSearchEps_lt_one hε1
  have hδ'0 : 0 < δ' := binSearchDelta_pos F ε hδ0
  have hδ'1 : δ' < 1 := binSearchDelta_lt_one F ε hδ1
  let P₁ := coarseOptMeasure n (δ / 2); let P₂ := rademacherSketchMeasure n ℓ
  let P₃ := Measure.pi fun _ : Fin (R_hi + 1) ↦ twoSidedSimMeasure F ε' δ'
  let M_init_fn (ω₁ : Fin (coarseOptRounds (δ / 2)) → Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
    (coarseOptAlg F hF (δ / 2)).run ω₁ A
  let B_cand_fn (ω : BinarySearchSpace F ε δ) : Matrix (Fin n) (Fin n) ℝ :=
    (twoSidedSimAlg F hF ε' δ' (binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1)).run
      (ω.2.2 z) A
  let BadSim : Set (BinarySearchSpace F ε δ) :=
    {ω | let M_z := binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1
      optFrob A F ≤ M_z ∧ ¬ (B_cand_fn ω ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn ω‖) ≤ (3 + ε') * M_z)}
  have hk_meas := binSearchInitKey_measurable F hF ε δ A
  have hM_meas : Measurable fun ω : BinarySearchSpace F ε δ ↦
      binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1 :=
    measurable_apply_of_countable (β := Bool × ℤ) (γ := ℝ) hk_meas
      (g := fun k _ ↦ binSearchBound F ε k z.1) fun _ ↦ measurable_const
  have hB_meas : Measurable B_cand_fn := binSearchCand_measurable F hF ε δ A z
  have hnormA_meas : Measurable fun ω : BinarySearchSpace F ε δ ↦
      open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn ω‖ :=
    measurable_frobeniusNorm _ fun r c ↦ measurable_const.sub
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hB_meas))
  have hBadSim_meas : MeasurableSet BadSim :=
    (measurableSet_le measurable_const hM_meas).inter
      (((hB_meas (Finset.measurableSet F)).inter
        (measurableSet_le hnormA_meas (measurable_const.mul hM_meas))).compl)
  have hprod1 : binSearchMeasure F ε δ BadSim =
      ∫⁻ ω₁, (P₂.prod P₃) (Prod.mk ω₁ ⁻¹' BadSim) ∂P₁ := by
    rw [binSearchMeasure_def]
    exact Measure.prod_apply hBadSim_meas
  have hfiber1 (ω₁ : Fin (coarseOptRounds (δ / 2)) → Matrix (Fin n) (Fin 2) ℝ) :
      (P₂.prod P₃) (Prod.mk ω₁ ⁻¹' BadSim) ≤ ENNReal.ofReal δ' := by
    let M_z := binSearchBound F ε (binSearchInitKey ε (M_init_fn ω₁)) z.1
    by_cases hopt : optFrob A F ≤ M_z
    · let BadMz : Set (TwoSidedSimSpace F ε' δ') :=
        {ωz | ¬ ((twoSidedSimAlg F hF ε' δ' M_z).run ωz A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (twoSidedSimAlg F hF ε' δ' M_z).run ωz A‖) ≤ (3 + ε') * M_z)}
      have hrun_m : Measurable fun ωz : TwoSidedSimSpace F ε' δ' ↦
          (twoSidedSimAlg F hF ε' δ' M_z).run ωz A :=
        measurable_run_left (twoSidedSimAlg F hF ε' δ' M_z)
          (isMeasurable_twoSidedSimAlg F hF ε' δ' M_z) A
      have hBadMz_meas : MeasurableSet BadMz :=
        ((hrun_m (Finset.measurableSet F)).inter
          (measurableSet_le (measurable_frobeniusNorm _ fun r c ↦
            measurable_const.sub ((measurable_pi_apply c).comp
              ((measurable_pi_apply r).comp hrun_m))) measurable_const)).compl
      have hpre_eq : Prod.mk ω₁ ⁻¹' BadSim =
          Prod.snd ⁻¹' ((fun ω₃ : Fin (R_hi + 1) → TwoSidedSimSpace F ε' δ' ↦ ω₃ z) ⁻¹'
            BadMz) := by
        ext ⟨ω₂, ω₃⟩
        change (optFrob A F ≤ M_z ∧ ¬ _) ↔ ¬ _
        exact and_iff_right hopt
      have hmp2 : MeasurePreserving (Prod.snd : _ → Fin (R_hi + 1) →
          TwoSidedSimSpace F ε' δ') (P₂.prod P₃) P₃ := measurePreserving_snd
      have hmp3 : MeasurePreserving
          (fun ω₃ : Fin (R_hi + 1) → TwoSidedSimSpace F ε' δ' ↦ ω₃ z) P₃
          (twoSidedSimMeasure F ε' δ') :=
        measurePreserving_eval (fun _ ↦ twoSidedSimMeasure F ε' δ') z
      have heval_meas : MeasurableSet
          ((fun ω₃ : Fin (R_hi + 1) → TwoSidedSimSpace F ε' δ' ↦ ω₃ z) ⁻¹' BadMz) :=
        hBadMz_meas.preimage (measurable_pi_apply z)
      rw [hpre_eq, hmp2.measure_preimage heval_meas.nullMeasurableSet,
        hmp3.measure_preimage hBadMz_meas.nullMeasurableSet]
      have hgt := thm_main_opt_known hF hε'0 hε'1 hδ'0 hδ'1 A hopt
      have hcompl_le : (twoSidedSimMeasure F ε' δ').real BadMz ≤ δ' := by
        have hgood_eq : {ωz | (twoSidedSimAlg F hF ε' δ' M_z).run ωz A ∈ F ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖A - (twoSidedSimAlg F hF ε' δ' M_z).run ωz A‖) ≤ (3 + ε') * M_z} =
            BadMzᶜ := by
          ext ωz; simp [BadMz]
        rw [hgood_eq, measureReal_compl hBadMz_meas, probReal_univ] at hgt
        linarith only [hgt]
      rw [measureReal_def] at hcompl_le
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hcompl_le)
    · have hempty : Prod.mk ω₁ ⁻¹' BadSim = ∅ := by
        ext ⟨ω₂, ω₃⟩
        simp only [Set.mem_preimage, BadSim, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        intro ⟨h, _⟩
        exact hopt h
      rw [hempty, measure_empty]
      exact zero_le
  have hP_le : binSearchMeasure F ε δ BadSim ≤ ENNReal.ofReal δ' := by
    rw [hprod1]
    calc ∫⁻ ω₁, (P₂.prod P₃) (Prod.mk ω₁ ⁻¹' BadSim) ∂P₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal δ' ∂P₁ := lintegral_mono hfiber1
      _ = ENNReal.ofReal δ' * P₁ Set.univ := lintegral_const _
      _ = ENNReal.ofReal δ' := by simp [measure_univ]
  change (binSearchMeasure F ε δ).real BadSim ≤ δ'
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
    (ENNReal.toReal_ofReal hδ'0.le)

/-- **Finite Family Matrix Approximation (`\label{thm:robust}`, `main.tex` L230–236 & L734–770)**:
for any nonempty finite family `F ⊆ ℝ^{n × n}`, `ε, δ ∈ (0, 1)`, and target matrix `A`,
`binSearchAlg` returns `B̃ ∈ F` satisfying `‖A - B̃‖_F ≤ (3 + ε) * optFrob A F` with
probability strictly greater than `1 - δ`. -/
theorem thm_robust {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)} (hF : F.Nonempty)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    1 - δ < (binSearchMeasure F ε δ).real
      {ω | (binSearchAlg F hF ε δ).run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - (binSearchAlg F hF ε δ).run ω A‖) ≤ (3 + ε) * optFrob A F} := by
  by_cases hF1 : F.card ≤ 1
  · have huniv :
        {ω : BinarySearchSpace F ε δ | (binSearchAlg F hF ε δ).run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (binSearchAlg F hF ε δ).run ω A‖) ≤ (3 + ε) * optFrob A F} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        binSearchAlg_run_le_one F hF hF1 ε δ ω A]
      refine ⟨(finsetIdx F ⟨0, hF.card_pos⟩).2, ?_⟩
      obtain ⟨B_opt, hBopt_mem, hBopt_norm⟩ := exists_mem_frobenius_norm_eq_optFrob A hF
      let e := finsetIdx F
      have heq_idx : (⟨0, hF.card_pos⟩ : Fin F.card) = e.symm ⟨B_opt, hBopt_mem⟩ :=
        Fin.ext (by have := (e.symm ⟨B_opt, hBopt_mem⟩).isLt; omega)
      change (open scoped Matrix.Norms.Frobenius in ‖A - (e ⟨0, hF.card_pos⟩).1‖) ≤
        (3 + ε) * optFrob A F
      rw [heq_idx, congrArg Subtype.val (e.apply_symm_apply ⟨B_opt, hBopt_mem⟩), hBopt_norm]
      nlinarith [optFrob_nonneg A F]
    rw [huniv, probReal_univ]; linarith
  · have hF2 : 2 ≤ F.card := by omega
    let R_hi := binSearchMaxIdx F ε; let ε' := binSearchEps ε; let δ' := binSearchDelta F ε δ
    let ℓ := binSearchCheckCols F ε δ; let P := binSearchMeasure F ε δ
    let M_init_fn (ω₁ : Fin (coarseOptRounds (δ / 2)) → Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
      (coarseOptAlg F hF (δ / 2)).run ω₁ A
    let B_cand_fn (z : Fin (R_hi + 1)) (ω : BinarySearchSpace F ε δ) : Matrix (Fin n) (Fin n) ℝ :=
      (twoSidedSimAlg F hF ε' δ'
        (binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1)).run (ω.2.2 z) A
    let BadCoarse : Set (BinarySearchSpace F ε δ) :=
      {ω | ¬ (optFrob A F ≤ M_init_fn ω.1 ∧ M_init_fn ω.1 ≤ 6 * (F.card : ℝ) * optFrob A F)}
    let BadCheck (z : Fin (R_hi + 1)) : Set (BinarySearchSpace F ε δ) :=
      {ω | let sk := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
        ¬ ((1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn z ω‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖A * sk - B_cand_fn z ω * sk‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖A * sk - B_cand_fn z ω * sk‖) ≤
            (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn z ω‖))}
    let BadSim (z : Fin (R_hi + 1)) : Set (BinarySearchSpace F ε δ) :=
      {ω | let M_z := binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1
        optFrob A F ≤ M_z ∧ ¬ (B_cand_fn z ω ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn z ω‖) ≤ (3 + ε') * M_z)}
    have hBadCoarse_lt : P.real BadCoarse < δ / 2 := badCoarse_real_lt hF hδ0 hδ1 A
    let BadAll : Set (BinarySearchSpace F ε δ) :=
      BadCoarse ∪ (⋃ z : Fin (R_hi + 1), BadCheck z) ∪ (⋃ z : Fin (R_hi + 1), BadSim z)
    have hBadAll_lt : P.real BadAll < δ := by
      have hsumCheck : P.real (⋃ z : Fin (R_hi + 1), BadCheck z) ≤ δ / 4 := by
        calc P.real (⋃ z : Fin (R_hi + 1), BadCheck z)
            ≤ ∑ z : Fin (R_hi + 1), P.real (BadCheck z) := measureReal_iUnion_fintype_le _
          _ ≤ ∑ _z : Fin (R_hi + 1), δ' :=
              Finset.sum_le_sum fun z _ ↦ badCheck_real_le hF hε0 hε1 hδ0 hδ1 A z
          _ = ((R_hi + 1 : ℕ) : ℝ) * δ' := by simp [Finset.sum_const]
          _ = δ / 4 := by dsimp only [δ', R_hi]; rw [binSearchDelta_def]; push_cast; field_simp
      have hsumSim : P.real (⋃ z : Fin (R_hi + 1), BadSim z) ≤ δ / 4 := by
        calc P.real (⋃ z : Fin (R_hi + 1), BadSim z)
            ≤ ∑ z : Fin (R_hi + 1), P.real (BadSim z) := measureReal_iUnion_fintype_le _
          _ ≤ ∑ _z : Fin (R_hi + 1), δ' :=
              Finset.sum_le_sum fun z _ ↦ badSim_real_le hF hε0 hε1 hδ0 hδ1 A z
          _ = ((R_hi + 1 : ℕ) : ℝ) * δ' := by simp [Finset.sum_const]
          _ = δ / 4 := by dsimp only [δ', R_hi]; rw [binSearchDelta_def]; push_cast; field_simp
      have hu1 := measureReal_union_le (μ := P) BadCoarse (⋃ z : Fin (R_hi + 1), BadCheck z)
      have hu2 := measureReal_union_le (μ := P)
        (BadCoarse ∪ ⋃ z : Fin (R_hi + 1), BadCheck z) (⋃ z : Fin (R_hi + 1), BadSim z)
      linarith only [hBadCoarse_lt, hsumCheck, hsumSim, hu1, hu2]
    have hgood_sub : BadAllᶜ ⊆
        {ω | (binSearchAlg F hF ε δ).run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (binSearchAlg F hF ε δ).run ω A‖) ≤ (3 + ε) * optFrob A F} := by
      intro ω hω
      have hC : optFrob A F ≤ M_init_fn ω.1 ∧ M_init_fn ω.1 ≤ 6 * (F.card : ℝ) * optFrob A F := by
        by_contra hbad
        exact hω (Or.inl (Or.inl hbad))
      have hSk (z : Fin (R_hi + 1)) :
          (1 - ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn z ω‖) ≤
            (open scoped Matrix.Norms.Frobenius in
              ‖A * (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)) -
                B_cand_fn z ω * (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r))‖) ∧
          (open scoped Matrix.Norms.Frobenius in
              ‖A * (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)) -
                B_cand_fn z ω * (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r))‖) ≤
            (1 + ε') * (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn z ω‖) := by
        by_contra hbad
        exact hω (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨z, hbad⟩)))
      have hSim (z : Fin (R_hi + 1))
          (hMz : optFrob A F ≤ binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1) :
          B_cand_fn z ω ∈ F ∧
            (open scoped Matrix.Norms.Frobenius in ‖A - B_cand_fn z ω‖) ≤
              (3 + ε') * binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1 := by
        by_contra hbad
        exact hω (Or.inr (Set.mem_iUnion.mpr ⟨z, hMz, hbad⟩))
      have hMem (z : Fin (R_hi + 1)) : B_cand_fn z ω ∈ F :=
        twoSidedSimAlg_run_mem F hF ε' δ'
          (binSearchBound F ε (binSearchInitKey ε (M_init_fn ω.1)) z.1) (ω.2.2 z) A
      have hacc := binSearch_ideal_accuracy hF hε0 hε1 A
        (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)) hC.1 hC.2 (fun z ↦ B_cand_fn z ω)
        hMem (fun z ↦ by simpa only [ε', binSearchEps_def] using hSk z)
        (fun z hMz ↦ by simpa only [ε', binSearchEps_def] using hSim z hMz)
      have hrun := binSearchAlg_run_eq_ideal F hF hF2 ε δ ω A
      change (binSearchAlg F hF ε δ).run ω A ∈ F ∧
        (open scoped Matrix.Norms.Frobenius in ‖A - (binSearchAlg F hF ε δ).run ω A‖) ≤
          (3 + ε) * optFrob A F
      have hacc_eq :
          binSearchIdealLoop F ε δ (binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).run ω.1 A)) A
            (scaledRademacherSketch n (binSearchCheckCols F ε δ) fun c r ↦ ω.2.1 (c, r))
            (fun z ↦ (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
              (binSearchBound F ε (binSearchInitKey ε
                ((coarseOptAlg F hF (δ / 2)).run ω.1 A)) z.1)).run (ω.2.2 z) A)
            (binSearchIters F ε) =
          binSearchIdealLoop F ε δ (binSearchInitKey ε (M_init_fn ω.1)) A
            (scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)) (fun z ↦ B_cand_fn z ω)
            (binSearchIters F ε) := rfl
      rw [hrun, hacc_eq]
      simp only [hacc.1, ↓reduceIte]
      exact ⟨hacc.2.1, hacc.2.2⟩
    have h1 : (1 : ℝ) ≤ P.real BadAllᶜ + P.real BadAll := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ = P.real (BadAllᶜ ∪ BadAll) := by rw [Set.compl_union_self]
        _ ≤ P.real BadAllᶜ + P.real BadAll := measureReal_union_le _ _
    have hmono : P.real BadAllᶜ ≤ P.real
        {ω | (binSearchAlg F hF ε δ).run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (binSearchAlg F hF ε δ).run ω A‖) ≤ (3 + ε) * optFrob A F} :=
      measureReal_mono hgood_sub (measure_ne_top P _)
    linarith only [hBadAll_lt, h1, hmono]

/-- Existential formulation of `\label{thm:robust}` (`main.tex` L230–236 & L734–738). -/
theorem exists_binary_search_alg {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      IsProbabilityMeasure P ∧ alg.IsMeasurable ∧
      (m : ℝ) ≤ 10 ^ 13 * Real.sqrt (Real.log (F.card : ℝ)) *
        Real.log (max 2 (Real.log (F.card : ℝ)) / (δ * ε)) *
        Real.log (max 2 (Real.log (F.card : ℝ)) / ε) / ε ^ 2 ∧
      (16 ≤ F.card ∨ ε ≤ 1 / 4 →
        (m : ℝ) ≤ 10 ^ 13 * Real.sqrt (Real.log (F.card : ℝ)) *
          Real.log (Real.log (F.card : ℝ) / (δ * ε)) *
          Real.log (Real.log (F.card : ℝ) / ε) / ε ^ 2) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | alg.run ω A ∈ F ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤ (3 + ε) * optFrob A F} :=
  ⟨binSearchQueries F ε δ, BinarySearchSpace F ε δ, inferInstance, binSearchMeasure F ε δ,
    binSearchAlg F hF ε δ, inferInstance, isMeasurable_binSearchAlg F hF ε δ,
    (binSearchQueries_le hF hε0 hε1 hδ0 hδ1).1, (binSearchQueries_le hF hε0 hε1 hδ0 hδ1).2,
    fun A ↦ thm_robust hF hε0 hε1 hδ0 hδ1 A⟩

/-- **Source erratum check (`\label{thm:robust}`, L234 vs L708/L736)**: when `F = {0}` and `A = 0`,
`optFrob A F = 0`, so no `B̃ ∈ F` can satisfy the strict inequality
`‖A - B̃‖_F < (3 + ε) * optFrob A F` stated in L234. -/
theorem thm_robust_opt_zero_erratum (n : ℕ) (ε : ℝ) :
    let F : Finset (Matrix (Fin n) (Fin n) ℝ) := {0}
    let A : Matrix (Fin n) (Fin n) ℝ := 0
    F.Nonempty ∧
      ¬ ∃ B ∈ F, (open scoped Matrix.Norms.Frobenius in ‖A - B‖) < (3 + ε) * optFrob A F := by
  refine ⟨Finset.singleton_nonempty 0, ?_⟩
  rintro ⟨B, hB, hlt⟩
  rw [Finset.mem_singleton] at hB
  subst hB
  have hopt : optFrob (0 : Matrix (Fin n) (Fin n) ℝ) {0} = 0 := by
    have h0 : optFrob (0 : Matrix (Fin n) (Fin n) ℝ) {0} ≤
        (open scoped Matrix.Norms.Frobenius in ‖(0 : Matrix (Fin n) (Fin n) ℝ) - 0‖) :=
      optFrob_le_norm_sub 0 (Finset.mem_singleton_self 0)
    open scoped Matrix.Norms.Frobenius in
    have h0' : optFrob (0 : Matrix (Fin n) (Fin n) ℝ) {0} ≤ 0 := by simpa using h0
    exact le_antisymm h0' (optFrob_nonneg _ _)
  open scoped Matrix.Norms.Frobenius in
  simp [hopt] at hlt

end Robustness

end Papers.arxiv_2507_19290

end
