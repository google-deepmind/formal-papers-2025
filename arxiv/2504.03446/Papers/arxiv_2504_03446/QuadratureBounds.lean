module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2504_03446.ConvexTail

/-!
# Sharpened Certified Kalmár Constant Brackets

Uses the convex tail quadrature bounds and exponential-linear splitting lemmas from
`Papers.arxiv_2504_03446.ConvexTail` together with rational continued-fraction approximations
for $n^{-121/70}$ and $\log n$ to establish sharpened certified brackets around Kalmár's constant
$\rho$, supporting the certified Section 1 bounds for *On a theorem of Erdős and Loxton*
(`arXiv:2504.03446v1`):
- `kalmarConstant_gt_s0`: `121 / 70 + 1 / 18000 < Real.kalmarConstant`;
- `kalmarConstant_lt_s1`: `Real.kalmarConstant < 121 / 70 + 1 / 9000`;
- `neg_deriv_kalmarConstant_le_tight`:
  `-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re ≤ 1.81841`.
-/

public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Certified rational power and logarithm tables -/

private def rpowLoRat : ℕ → ℚ
  | 1 => 1
  | 2 => 3637 / 12053
  | 3 => 340 / 2271
  | 4 => (3637 / 12053) * (3637 / 12053)
  | 5 => 257 / 4151
  | 6 => (3637 / 12053) * (340 / 2271)
  | 7 => 511 / 14765
  | 8 => (3637 / 12053) * ((3637 / 12053) * (3637 / 12053))
  | 9 => (340 / 2271) * (340 / 2271)
  | 10 => (3637 / 12053) * (257 / 4151)
  | 11 => 141 / 8899
  | 12 => (3637 / 12053) * ((3637 / 12053) * (340 / 2271))
  | 13 => 33 / 2780
  | 14 => (3637 / 12053) * (511 / 14765)
  | 15 => (340 / 2271) * (257 / 4151)
  | 16 => (3637 / 12053) * ((3637 / 12053) * ((3637 / 12053) * (3637 / 12053)))
  | 17 => 35 / 4688
  | 18 => (3637 / 12053) * ((340 / 2271) * (340 / 2271))
  | 19 => 92 / 14935
  | 20 => (3637 / 12053) * ((3637 / 12053) * (257 / 4151))
  | 21 => (340 / 2271) * (511 / 14765)
  | 22 => (3637 / 12053) * (141 / 8899)
  | 23 => 51 / 11519
  | 24 => (3637 / 12053) * ((3637 / 12053) * ((3637 / 12053) * (340 / 2271)))
  | 25 => (257 / 4151) * (257 / 4151)
  | _ => 0

private def rpowHiRat : ℕ → ℚ
  | 1 => 1
  | 2 => 1965 / 6512
  | 3 => 2171 / 14501
  | 4 => (1965 / 6512) * (1965 / 6512)
  | 5 => 916 / 14795
  | 6 => (1965 / 6512) * (2171 / 14501)
  | 7 => 123 / 3554
  | 8 => (1965 / 6512) * ((1965 / 6512) * (1965 / 6512))
  | 9 => (2171 / 14501) * (2171 / 14501)
  | 10 => (1965 / 6512) * (916 / 14795)
  | 11 => 97 / 6122
  | 12 => (1965 / 6512) * ((1965 / 6512) * (2171 / 14501))
  | 13 => 161 / 13563
  | 14 => (1965 / 6512) * (123 / 3554)
  | 15 => (2171 / 14501) * (916 / 14795)
  | _ => 0

private lemma rpowHiRat_nonneg {n : ℕ} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    0 ≤ rpowHiRat n := by
  interval_cases n <;> norm_num [rpowHiRat]

private lemma rpowLoRat_le {n : ℕ} (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    (rpowLoRat n : ℝ) ≤ (n : ℝ) ^ (-(121 / 70 : ℝ)) := by
  have h2 : (3637 / 12053 : ℝ) ≤ (2 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h3 : (340 / 2271 : ℝ) ≤ (3 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h5 : (257 / 4151 : ℝ) ≤ (5 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h7 : (511 / 14765 : ℝ) ≤ (7 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h11 : (141 / 8899 : ℝ) ≤ (11 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h13 : (33 / 2780 : ℝ) ≤ (13 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h17 : (35 / 4688 : ℝ) ≤ (17 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h19 : (92 / 14935 : ℝ) ≤ (19 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have h23 : (51 / 11519 : ℝ) ≤ (23 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  interval_cases n <;> simp only [rpowLoRat] <;> push_cast
  · norm_num
  · exact h2
  · exact h3
  · exact (le_rpow_neg_mul h2 h2).trans_eq (by norm_num)
  · exact h5
  · exact (le_rpow_neg_mul h2 h3).trans_eq (by norm_num)
  · exact h7
  · exact (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 h2)).trans_eq (by norm_num)
  · exact (le_rpow_neg_mul h3 h3).trans_eq (by norm_num)
  · exact (le_rpow_neg_mul h2 h5).trans_eq (by norm_num)
  · exact h11
  · exact (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 h3)).trans_eq (by norm_num)
  · exact h13
  · exact (le_rpow_neg_mul h2 h7).trans_eq (by norm_num)
  · exact (le_rpow_neg_mul h3 h5).trans_eq (by norm_num)
  · exact (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 h2))).trans_eq
      (by norm_num)
  · exact h17
  · exact (le_rpow_neg_mul h2 (le_rpow_neg_mul h3 h3)).trans_eq (by norm_num)
  · exact h19
  · exact (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 h5)).trans_eq (by norm_num)
  · exact (le_rpow_neg_mul h3 h7).trans_eq (by norm_num)
  · exact (le_rpow_neg_mul h2 h11).trans_eq (by norm_num)
  · exact h23
  · exact (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 (le_rpow_neg_mul h2 h3))).trans_eq
      (by norm_num)
  · exact (le_rpow_neg_mul h5 h5).trans_eq (by norm_num)

private lemma le_rpowHiRat {n : ℕ} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    (n : ℝ) ^ (-(121 / 70 : ℝ)) ≤ (rpowHiRat n : ℝ) := by
  have h2 : (2 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 1965 / 6512 := rpow_neg_div_le 121 70 (by norm_num)
  have h3 : (3 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 2171 / 14501 := rpow_neg_div_le 121 70 (by norm_num)
  have h5 : (5 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 916 / 14795 := rpow_neg_div_le 121 70 (by norm_num)
  have h7 : (7 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 123 / 3554 := rpow_neg_div_le 121 70 (by norm_num)
  have h11 : (11 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 97 / 6122 := rpow_neg_div_le 121 70 (by norm_num)
  have h13 : (13 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 161 / 13563 := rpow_neg_div_le 121 70 (by norm_num)
  interval_cases n <;> simp only [rpowHiRat] <;> push_cast
  · norm_num
  · exact h2
  · exact h3
  · exact (rpow_neg_mul_le h2 h2).trans_eq' (by norm_num)
  · exact h5
  · exact (rpow_neg_mul_le h2 h3).trans_eq' (by norm_num)
  · exact h7
  · exact (rpow_neg_mul_le h2 (rpow_neg_mul_le h2 h2)).trans_eq' (by norm_num)
  · exact (rpow_neg_mul_le h3 h3).trans_eq' (by norm_num)
  · exact (rpow_neg_mul_le h2 h5).trans_eq' (by norm_num)
  · exact h11
  · exact (rpow_neg_mul_le h2 (rpow_neg_mul_le h2 h3)).trans_eq' (by norm_num)
  · exact h13
  · exact (rpow_neg_mul_le h2 h7).trans_eq' (by norm_num)
  · exact (rpow_neg_mul_le h3 h5).trans_eq' (by norm_num)

private def logUpZetaRat : ℕ → ℚ
  | 1 => 0
  | 2 => 693148 / 1000000
  | 3 => 1098613 / 1000000
  | 4 => 2 * (693148 / 1000000)
  | 5 => 1609438 / 1000000
  | 6 => 693148 / 1000000 + 1098613 / 1000000
  | 7 | 8 | 9 | 10 => 693148 / 1000000 + 1609438 / 1000000
  | _ => 3 * (1098613 / 1000000)

private def logLoZetaRat : ℕ → ℚ
  | 1 => 0
  | 2 => 693147 / 1000000
  | 3 => 1098612 / 1000000
  | 4 => 2 * (693147 / 1000000)
  | 5 => 1609437 / 1000000
  | 6 | 7 => 693147 / 1000000 + 1098612 / 1000000
  | 8 => 3 * (693147 / 1000000)
  | 9 => 2 * (1098612 / 1000000)
  | 10 | 11 => 693147 / 1000000 + 1609437 / 1000000
  | 12 | 13 | 14 => 2 * (693147 / 1000000) + 1098612 / 1000000
  | _ => 1098612 / 1000000 + 1609437 / 1000000

private def logUpDzRat : ℕ → ℚ
  | 1 => 0
  | 2 => 693148 / 1000000
  | 3 => 1098613 / 1000000
  | 4 => 2 * (693148 / 1000000)
  | 5 => 1609438 / 1000000
  | 6 => 693148 / 1000000 + 1098613 / 1000000
  | 7 => 194596 / 100000
  | 8 => 3 * (693148 / 1000000)
  | 9 => 2 * (1098613 / 1000000)
  | 10 => 693148 / 1000000 + 1609438 / 1000000
  | 11 => 239791 / 100000
  | _ => 2 * (693148 / 1000000) + 1098613 / 1000000

private lemma logUpZetaRat_le {n : ℕ} (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    (logUpZetaRat n : ℝ) ≤ 3.5 := by
  interval_cases n <;> norm_num [logUpZetaRat]

private lemma logLoZetaRat_nonneg {n : ℕ} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    (0 : ℚ) ≤ logLoZetaRat n := by
  interval_cases n <;> norm_num [logLoZetaRat]

private lemma logUpDzRat_nonneg {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    (0 : ℚ) ≤ logUpDzRat n := by
  interval_cases n <;> norm_num [logUpDzRat]

private lemma log_le_logUpZetaRat {n : ℕ} (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    Real.log (n : ℝ) ≤ (logUpZetaRat n : ℝ) := by
  have hl2 : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hl3 : Real.log 3 ≤ 1098613 / 1000000 := by linarith [Real.log_three_lt_d9]
  have hl5 : Real.log 5 ≤ 1609438 / 1000000 := by linarith [Real.log_five_lt_d9]
  have hl4 : Real.log 4 ≤ 2 * (693148 / 1000000) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith
  have hl6 : Real.log 6 ≤ 693148 / 1000000 + 1098613 / 1000000 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hl10 : Real.log 10 ≤ 693148 / 1000000 + 1609438 / 1000000 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hl27 : Real.log 27 ≤ 3 * (1098613 / 1000000) := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; linarith
  interval_cases n <;> simp only [logUpZetaRat] <;> push_cast
  · simp
  · exact hl2
  · exact hl3
  · exact hl4
  · exact hl5
  · exact hl6
  · exact (Real.log_le_log (by norm_num) (by norm_num)).trans hl10
  · exact (Real.log_le_log (by norm_num) (by norm_num)).trans hl10
  · exact (Real.log_le_log (by norm_num) (by norm_num)).trans hl10
  · exact hl10
  all_goals exact (Real.log_le_log (by norm_num) (by norm_num)).trans hl27

private lemma logLoZetaRat_le {n : ℕ} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    (logLoZetaRat n : ℝ) ≤ Real.log (n : ℝ) := by
  have hl2 : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl3 : (1098612 / 1000000 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl5 : (1609437 / 1000000 : ℝ) ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have hl4 : (2 * (693147 / 1000000) : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith
  have hl6 : (693147 / 1000000 + 1098612 / 1000000 : ℝ) ≤ Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hl8 : (3 * (693147 / 1000000) : ℝ) ≤ Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; linarith
  have hl9 : (2 * (1098612 / 1000000) : ℝ) ≤ Real.log 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; linarith
  have hl10 : (693147 / 1000000 + 1609437 / 1000000 : ℝ) ≤ Real.log 10 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have hl12 : (2 * (693147 / 1000000) + 1098612 / 1000000 : ℝ) ≤ Real.log 12 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; linarith
  have hl15 : (1098612 / 1000000 + 1609437 / 1000000 : ℝ) ≤ Real.log 15 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  interval_cases n <;> simp only [logLoZetaRat] <;> push_cast
  · simp
  · exact hl2
  · exact hl3
  · exact hl4
  · exact hl5
  · exact hl6
  · exact hl6.trans (Real.log_le_log (by norm_num) (by norm_num))
  · exact hl8
  · exact hl9
  · exact hl10
  · exact hl10.trans (Real.log_le_log (by norm_num) (by norm_num))
  · exact hl12
  · exact hl12.trans (Real.log_le_log (by norm_num) (by norm_num))
  · exact hl12.trans (Real.log_le_log (by norm_num) (by norm_num))
  · exact hl15

private lemma log_le_logUpDzRat {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    Real.log (n : ℝ) ≤ (logUpDzRat n : ℝ) := by
  have hl2 : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hl3 : Real.log 3 ≤ 1098613 / 1000000 := by linarith [Real.log_three_lt_d9]
  have hl5 : Real.log 5 ≤ 1609438 / 1000000 := by linarith [Real.log_five_lt_d9]
  interval_cases n <;> simp only [logUpDzRat] <;> push_cast
  · simp
  · exact hl2
  · exact hl3
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith
  · exact hl5
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  · exact log_seven_le.trans_eq (by norm_num)
  · rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; linarith
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; linarith
  · rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  · exact log_eleven_le.trans_eq (by norm_num)
  · rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; linarith

/-! ### 2. Sharpened certified brackets for `ρ` and `-ζ'(ρ)` -/

/-- Sharpened lower bound `121 / 70 + 1 / 18000 < Real.kalmarConstant`. -/
theorem kalmarConstant_gt_s0 : (121 / 70 + 1 / 18000 : ℝ) < Real.kalmarConstant := by
  refine Real.lt_kalmarConstant_of_two_lt_riemannZeta_re (by norm_num) ?_
  let δ₀ : ℝ := 1 / 18000
  let s₀ : ℝ := 121 / 70 + δ₀
  have hz := zeta_tail_lower (s := s₀) (by norm_num [s₀, δ₀]) 25 (by decide)
  rw [show ((25 : ℕ) : ℝ) = 25 by norm_num, show (25 - 1 : ℕ) = 24 by rfl] at hz
  have hsum_bd :
      (∑ n ∈ Finset.range 24,
        (rpowLoRat (n + 1) * (1 - (1 / 18000 : ℚ) * logUpZetaRat (n + 1)) : ℚ) : ℝ) ≤
        ∑ n ∈ Finset.range 24, ((n : ℝ) + 1) ^ (-s₀) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_lt : n < 24 := Finset.mem_range.1 hn
    have hlog := log_le_logUpZetaRat (n := n + 1) (by omega) (by omega)
    have hrp := rpowLoRat_le (n := n + 1) (by omega) (by omega)
    have hlin : (1 - (1 / 18000 : ℝ) * (logUpZetaRat (n + 1) : ℝ)) ≤
        1 - δ₀ * Real.log ((n + 1 : ℕ) : ℝ) := by dsimp only [δ₀]; linarith
    have hlin_pos : (0 : ℝ) ≤ 1 - (1 / 18000 : ℝ) * (logUpZetaRat (n + 1) : ℝ) := by
      have h3 := logUpZetaRat_le (n := n + 1) (by omega) (by omega)
      linarith
    have hmul := mul_le_mul hrp hlin hlin_pos (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsp := rpow_neg_split_lower (x := ((n + 1 : ℕ) : ℝ)) (δ := δ₀)
      (Nat.cast_pos.2 (by omega))
    push_cast at hmul hsp ⊢
    exact hmul.trans hsp
  have htail25_bd :
      (rpowLoRat 25 : ℝ) * (1 - (1 / 18000 : ℝ) * (logUpZetaRat 25 : ℝ)) ≤
        (25 : ℝ) ^ (-s₀) := by
    have hlog : Real.log (25 : ℝ) ≤ (logUpZetaRat 25 : ℝ) := by
      simpa using log_le_logUpZetaRat (n := 25) (by decide) (by decide)
    have hrp : (rpowLoRat 25 : ℝ) ≤ (25 : ℝ) ^ (-(121 / 70 : ℝ)) := by
      simpa using rpowLoRat_le (n := 25) (by decide) (by decide)
    have hlin : (1 - (1 / 18000 : ℝ) * (logUpZetaRat 25 : ℝ)) ≤ 1 - δ₀ * Real.log 25 := by
      dsimp only [δ₀]; linarith
    have hlin_pos : (0 : ℝ) ≤ 1 - (1 / 18000 : ℝ) * (logUpZetaRat 25 : ℝ) := by
      norm_num [logUpZetaRat]
    exact (mul_le_mul hrp hlin hlin_pos (Real.rpow_nonneg (by norm_num) _)).trans
      (by simpa [s₀] using rpow_neg_split_lower (x := (25 : ℝ)) (δ := δ₀) (by norm_num))
  have hpow_tail : (25 : ℝ) ^ (1 - s₀) = 25 * (25 : ℝ) ^ (-s₀) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  have hrat :
      (2 : ℝ) <
        (∑ n ∈ Finset.range 24,
          (rpowLoRat (n + 1) * (1 - (1 / 18000 : ℚ) * logUpZetaRat (n + 1)) : ℚ) : ℝ) +
          ((rpowLoRat 25 : ℝ) * (1 - (1 / 18000 : ℝ) * (logUpZetaRat 25 : ℝ))) *
            (1 / 2 + 25 / (s₀ - 1)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
    norm_num [s₀, δ₀, rpowLoRat, logUpZetaRat]
  rw [hpow_tail] at hz
  have htail_mul :
      ((rpowLoRat 25 : ℝ) * (1 - (1 / 18000 : ℝ) * (logUpZetaRat 25 : ℝ))) *
          (1 / 2 + 25 / (s₀ - 1)) ≤
        (25 : ℝ) ^ (-s₀) / 2 + 25 * (25 : ℝ) ^ (-s₀) / (s₀ - 1) := by
    have hcoeff_pos : (0 : ℝ) ≤ 1 / 2 + 25 / (s₀ - 1) := by norm_num [s₀, δ₀]
    calc
      ((rpowLoRat 25 : ℝ) * (1 - (1 / 18000 : ℝ) * (logUpZetaRat 25 : ℝ))) *
            (1 / 2 + 25 / (s₀ - 1))
          ≤ (25 : ℝ) ^ (-s₀) * (1 / 2 + 25 / (s₀ - 1)) :=
            mul_le_mul_of_nonneg_right htail25_bd hcoeff_pos
      _ = (25 : ℝ) ^ (-s₀) / 2 + 25 * (25 : ℝ) ^ (-s₀) / (s₀ - 1) := by ring
  dsimp only [s₀, δ₀] at *
  linarith

/-- Sharpened upper bound `Real.kalmarConstant < 121 / 70 + 1 / 9000`. -/
theorem kalmarConstant_lt_s1 : Real.kalmarConstant < (121 / 70 + 1 / 9000 : ℝ) := by
  refine Real.kalmarConstant_lt_of_riemannZeta_re_lt_two (by norm_num) ?_
  let δ₁ : ℝ := 1 / 9000
  let s₁ : ℝ := 121 / 70 + δ₁
  have hz := zeta_tail_upper (s := s₁) (by norm_num [s₁, δ₁]) 16 (by decide)
  rw [show ((16 : ℕ) : ℝ) = 16 by norm_num, show (16 - 1 : ℕ) = 15 by rfl] at hz
  have hsum_bd :
      ∑ n ∈ Finset.range 15, ((n : ℝ) + 1) ^ (-s₁) ≤
        (∑ n ∈ Finset.range 15,
          (rpowHiRat (n + 1) / (1 + (1 / 9000 : ℚ) * logLoZetaRat (n + 1)) : ℚ) : ℝ) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_lt : n < 15 := Finset.mem_range.1 hn
    have hlog := logLoZetaRat_le (n := n + 1) (by omega) (by omega)
    have hrp := le_rpowHiRat (n := n + 1) (by omega) (by omega)
    have hden_pos : (0 : ℝ) < 1 + (1 / 9000 : ℝ) * (logLoZetaRat (n + 1) : ℝ) := by
      have h0r : (0 : ℝ) ≤ (logLoZetaRat (n + 1) : ℝ) :=
        by exact_mod_cast logLoZetaRat_nonneg (by omega) (by omega)
      positivity
    have hsp := rpow_neg_split_upper (x := ((n + 1 : ℕ) : ℝ)) (p := 121 / 70) (δ := δ₁)
      (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by norm_num [δ₁])
    have hdiv :
        ((n + 1 : ℕ) : ℝ) ^ (-(121 / 70 : ℝ)) / (1 + δ₁ * Real.log ((n + 1 : ℕ) : ℝ)) ≤
          (rpowHiRat (n + 1) : ℝ) / (1 + (1 / 9000 : ℝ) * (logLoZetaRat (n + 1) : ℝ)) :=
      div_le_div₀ (Rat.cast_nonneg.2 (rpowHiRat_nonneg (by omega) (by omega)))
        hrp hden_pos (by dsimp only [δ₁]; linarith)
    push_cast at hsp hdiv ⊢
    exact hsp.trans hdiv
  have htail_bd :
      ((16 : ℝ) - 1 / 2) ^ (1 - s₁) / (s₁ - 1) ≤
        ((1472 / 10843 : ℝ) / (1 + (1 / 9000 : ℝ) * (1098612 / 1000000 + 1609437 / 1000000))) /
          (s₁ - 1) := by
    have h51 : ((31 / 2 : ℝ)) ^ (-(51 / 70 : ℝ)) ≤ 1472 / 10843 :=
      rpow_neg_div_le 51 70 (by norm_num)
    have hlog15 : (1098612 / 1000000 + 1609437 / 1000000 : ℝ) ≤ Real.log (31 / 2) := by
      have h15 : (1098612 / 1000000 + 1609437 / 1000000 : ℝ) ≤ Real.log 15 := by
        rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
      exact h15.trans (Real.log_le_log (by norm_num) (by norm_num))
    have hsp := rpow_neg_split_upper (x := (31 / 2 : ℝ)) (p := 51 / 70) (δ := δ₁)
      (by norm_num) (by norm_num [δ₁])
    rw [show (16 : ℝ) - 1 / 2 = 31 / 2 by norm_num,
      show 1 - s₁ = -(51 / 70 + δ₁) by norm_num [s₁, δ₁]]
    refine div_le_div_of_nonneg_right (hsp.trans ?_) (by norm_num [s₁, δ₁])
    exact div_le_div₀ (by norm_num) h51 (by norm_num) (by dsimp only [δ₁]; linarith)
  have hrat :
      (∑ n ∈ Finset.range 15,
        (rpowHiRat (n + 1) / (1 + (1 / 9000 : ℚ) * logLoZetaRat (n + 1)) : ℚ) : ℝ) +
          ((1472 / 10843 : ℝ) / (1 + (1 / 9000 : ℝ) * (1098612 / 1000000 + 1609437 / 1000000))) /
            (s₁ - 1) < 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Rat.cast_add, Rat.cast_div,
      Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
    norm_num [s₁, δ₁, rpowHiRat, logLoZetaRat]
  dsimp only [s₁, δ₁] at *
  linarith

/-- Sharpened upper bound `-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re ≤ 1.81841`. -/
theorem neg_deriv_kalmarConstant_le_tight :
    -(deriv riemannZeta (Real.kalmarConstant : ℂ)).re ≤ (1.81841 : ℝ) := by
  let δ₀ : ℝ := 1 / 18000
  let s₀ : ℝ := 121 / 70 + δ₀
  refine (antitoneOn_neg_deriv_riemannZeta_re (by norm_num [s₀, δ₀]) Real.one_lt_kalmarConstant
    kalmarConstant_gt_s0.le).trans ?_
  have hd := neg_deriv_zeta_tail_upper (s := s₀) (by norm_num [s₀, δ₀]) 13 (by decide)
  rw [show ((13 : ℕ) : ℝ) = 13 by norm_num, show (13 - 1 : ℕ) = 12 by rfl] at hd
  have hsum_bd :
      ∑ n ∈ Finset.range 12, Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s₀) ≤
        (∑ n ∈ Finset.range 12,
          (logUpDzRat (n + 1) * rpowHiRat (n + 1) /
            (1 + (1 / 18000 : ℚ) * logLoZetaRat (n + 1)) : ℚ) : ℝ) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_lt : n < 12 := Finset.mem_range.1 hn
    have hlog_u := log_le_logUpDzRat (n := n + 1) (by omega) (by omega)
    have hlog_l := logLoZetaRat_le (n := n + 1) (by omega) (by omega)
    have hrp := le_rpowHiRat (n := n + 1) (by omega) (by omega)
    have hden_pos : (0 : ℝ) < 1 + (1 / 18000 : ℝ) * (logLoZetaRat (n + 1) : ℝ) := by
      have h0r : (0 : ℝ) ≤ (logLoZetaRat (n + 1) : ℝ) :=
        by exact_mod_cast logLoZetaRat_nonneg (by omega) (by omega)
      positivity
    have hsp := rpow_neg_split_upper (x := ((n + 1 : ℕ) : ℝ)) (p := 121 / 70) (δ := δ₀)
      (by exact_mod_cast (by omega : 1 ≤ n + 1)) (by norm_num [δ₀])
    have hrp_bd :
        ((n + 1 : ℕ) : ℝ) ^ (-s₀) ≤
          (rpowHiRat (n + 1) : ℝ) / (1 + (1 / 18000 : ℝ) * (logLoZetaRat (n + 1) : ℝ)) := by
      have h1 :
          ((n + 1 : ℕ) : ℝ) ^ (-(121 / 70 : ℝ)) / (1 + δ₀ * Real.log ((n + 1 : ℕ) : ℝ)) ≤
            (rpowHiRat (n + 1) : ℝ) / (1 + (1 / 18000 : ℝ) * (logLoZetaRat (n + 1) : ℝ)) :=
        div_le_div₀ (Rat.cast_nonneg.2 (rpowHiRat_nonneg (by omega) (by omega)))
          hrp hden_pos (by dsimp only [δ₀]; linarith)
      push_cast at hsp h1 ⊢
      exact hsp.trans h1
    have hmul := mul_le_mul hlog_u hrp_bd (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by exact_mod_cast logUpDzRat_nonneg (by omega) (by omega))
    push_cast at hmul ⊢
    linarith [show (logUpDzRat (n + 1) : ℝ) *
      ((rpowHiRat (n + 1) : ℝ) / (1 + (1 / 18000 : ℝ) * (logLoZetaRat (n + 1) : ℝ))) =
      (logUpDzRat (n + 1) : ℝ) * (rpowHiRat (n + 1) : ℝ) /
        (1 + (1 / 18000 : ℝ) * (logLoZetaRat (n + 1) : ℝ)) by ring]
  have htail_bd :
      (((13 : ℝ) - 1 / 2) ^ (1 - s₀) / (s₀ - 1)) *
          (Real.log ((13 : ℝ) - 1 / 2) + 1 / (s₀ - 1)) ≤
        (((1858 / 11701 : ℝ) / (1 + (1 / 18000 : ℝ) * (2 * 1.609437 - 0.693148))) / (s₀ - 1)) *
          ((2 * 1.609438 - 0.693147) + 1 / (s₀ - 1)) := by
    have h51 : ((25 / 2 : ℝ)) ^ (-(51 / 70 : ℝ)) ≤ 1858 / 11701 :=
      rpow_neg_div_le 51 70 (by norm_num)
    have hlog_eq : Real.log ((13 : ℝ) - 1 / 2) = 2 * Real.log 5 - Real.log 2 := by
      rw [show (13 : ℝ) - 1 / 2 = 5 ^ 2 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hlog_lo : (2 * 1.609437 - 0.693148 : ℝ) ≤ Real.log ((13 : ℝ) - 1 / 2) := by
      rw [hlog_eq]; linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
    have hlog_hi : Real.log ((13 : ℝ) - 1 / 2) ≤ (2 * 1.609438 - 0.693147 : ℝ) := by
      rw [hlog_eq]; linarith [Real.log_five_lt_d9, Real.log_two_gt_d9]
    have hsp := rpow_neg_split_upper (x := (25 / 2 : ℝ)) (p := 51 / 70) (δ := δ₀)
      (by norm_num) (by norm_num [δ₀])
    have hpow_eq : ((13 : ℝ) - 1 / 2) ^ (1 - s₀) = (25 / 2 : ℝ) ^ (-(51 / 70 + δ₀)) := by
      rw [show (13 : ℝ) - 1 / 2 = 25 / 2 by norm_num,
        show 1 - s₀ = -(51 / 70 + δ₀) by norm_num [s₀, δ₀]]
    rw [hpow_eq]
    have hfac1 :
        (25 / 2 : ℝ) ^ (-(51 / 70 + δ₀)) / (s₀ - 1) ≤
          ((1858 / 11701 : ℝ) / (1 + (1 / 18000 : ℝ) * (2 * 1.609437 - 0.693148))) / (s₀ - 1) :=
      div_le_div_of_nonneg_right
        (hsp.trans (div_le_div₀ (by norm_num) h51 (by norm_num) (by dsimp only [δ₀]; linarith)))
        (by norm_num [s₀, δ₀])
    exact mul_le_mul hfac1 (by linarith)
      (by have : 0 ≤ Real.log ((13 : ℝ) - 1 / 2) := Real.log_nonneg (by norm_num)
          have : 0 < s₀ - 1 := by norm_num [s₀, δ₀]
          positivity)
      (by norm_num [s₀, δ₀])
  have hrat :
      (∑ n ∈ Finset.range 12,
        (logUpDzRat (n + 1) * rpowHiRat (n + 1) /
          (1 + (1 / 18000 : ℚ) * logLoZetaRat (n + 1)) : ℚ) : ℝ) +
        (((1858 / 11701 : ℝ) / (1 + (1 / 18000 : ℝ) * (2 * 1.609437 - 0.693148))) / (s₀ - 1)) *
          ((2 * 1.609438 - 0.693147) + 1 / (s₀ - 1)) ≤ 1.81841 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
    norm_num [s₀, δ₀, rpowHiRat, logLoZetaRat, logUpDzRat]
  dsimp only [s₀, δ₀] at *
  linarith

end Papers.arxiv_2504_03446
