module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12906.DecimalElementary
public import Papers.arxiv_2507_12906.Defs

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_12906.DecimalStep1
import Papers.arxiv_2507_12906.DecimalStep2P11
import Papers.arxiv_2507_12906.DecimalStep2P3
import Papers.arxiv_2507_12906.DecimalStep2P7
import Papers.arxiv_2507_12906.Preliminaries
import Papers.arxiv_2507_12906.Sum

/-!
# Decimal Sum of Two Repdigits for $2 \le b \le 12$

This module formalizes Subsection 3.1 (*Application for the $g = 10$ and $2 \le b \le 12$*, lines
768–898) and Theorem 13 (lines 900–910) of Kouèssi Norbert Adédji, Marija Bliznac Trebješanin,
and Jelena Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two
$g$-Repdigits* (`arXiv:2507.12906v2`, `main.tex`).

Combining the general sum bounds (`Sum.sum_bounds`, via Matveev's lower bound in `Preliminaries`)
with the Step-1 decimal Baker–Davenport reduction (`DecimalStep1`), the $p$-adic Step-2 logarithm
reductions (`DecimalStep2P3`, `DecimalStep2P7`, `DecimalStep2P11`), and the elementary modular
bounds and finite-range enumeration engine (`DecimalElementary`), we obtain:

- non-exceptionality (`¬ IsSumException`) and explicit numerical upper bounds on $l, m, n$
  together with the Step-1 gap bound $m - l \le 39$ for $b \in \{3, 7, 9, 11\}$;
- Step-2 exponent upper bounds $n \le 79, 47, 41, 39$ for $b = 3, 7, 9, 11$;
- exact positive-exponent ($n \ge 1$, $l \le m$) solution counts for $b \in \{3, 7, 9, 11\}$
  ($37, 6, 4, 1$);
- exact parameter maxima $(l, m, n)$ for $b \in \{2, \dots, 9, 11, 12\}$ and $b = 10$ (outside
  the infinite Proposition 1(c) family), together with exact $n = 0$ characterizations for
  $2 \le b \le 12$ and the $b = 10$ total count of $34$ non-exceptional ordered solutions;
- the headline Theorem 13 packaging both exact positive-exponent counts ($163$ for
  $2 \le b \le 12$, $b \ne 10$; $164$ for $2 \le b \le 12$ outside Proposition 1(c)) and the
  four concrete base-$2$ sum representations.

## Main declarations

- **Step 1 & Step 2 reduction for $b \in \{3, 7, 9, 11\}$**:
  `Papers.arxiv_2507_12906.not_isSumException_of_decimal_b37911`,
  `Papers.arxiv_2507_12906.decimal_sum_b_bounds`,
  `Papers.arxiv_2507_12906.decimal_sum_gap_le_39`,
  `Papers.arxiv_2507_12906.decimal_sum_b3_n_le`,
  `Papers.arxiv_2507_12906.decimal_sum_b7_n_le`,
  `Papers.arxiv_2507_12906.decimal_sum_b9_n_le`,
  `Papers.arxiv_2507_12906.decimal_sum_b11_n_le`.
- **Exact positive-exponent counts for $b \in \{3, 7, 9, 11\}$**:
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalSumPosSet_three`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalSumPosSet_seven`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalSumPosSet_nine`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalSumPosSet_eleven`.
- **Zero-exponent characterizations, $b = 10$ summary, and table maxima ($2 \le b \le 12$)**:
  `Papers.arxiv_2507_12906.decimalSumZeroSet`,
  `Papers.arxiv_2507_12906.mem_decimalSumZeroSet_iff`,
  `Papers.arxiv_2507_12906.decimalSumNonExSet`,
  `Papers.arxiv_2507_12906.mem_decimalSumNonExSet_iff`,
  `Papers.arxiv_2507_12906.decimal_sum_n_zero_eq_one_one_of_le_nine`,
  `Papers.arxiv_2507_12906.decimal_sum_b2_n_zero_count`,
  `Papers.arxiv_2507_12906.decimal_sum_b11_n_zero_non_one_one`,
  `Papers.arxiv_2507_12906.decimal_sum_b12_n_zero_non_one_one`,
  `Papers.arxiv_2507_12906.decimal_sum_b10_summary`,
  `Papers.arxiv_2507_12906.decimal_sum_param_max_*` (`two`..`twelve`).
- **Headline Theorem 13**:
  `Papers.arxiv_2507_12906.decimalSumPosNeTenAllSet`,
  `Papers.arxiv_2507_12906.mem_decimalSumPosNeTenAllSet_iff`,
  `Papers.arxiv_2507_12906.decimalSumPosNonExAllSet`,
  `Papers.arxiv_2507_12906.mem_decimalSumPosNonExAllSet_iff`,
  `Papers.arxiv_2507_12906.decimal_sum_thm35`.

## Source correspondence

- `main.tex` (Subsection 3.1, lines 768–898):
  - Step-1 linear form $\Gamma_1$ and gap bound $m - l \le 39$ (`\label{eq:Gamma1_defn}`,
    `\label{eq:jdba_reduction}`, lines 773–805):
    `Papers.arxiv_2507_12906.not_isSumException_of_decimal_b37911`,
    `Papers.arxiv_2507_12906.decimal_sum_b_bounds`,
    `Papers.arxiv_2507_12906.decimal_sum_gap_le_39`.
  - Step-2 reduction for $b \in \{3, 7, 9, 11\}$ (`\label{eq:jdba_reduction_2}`,
    lines 835–856):
    `Papers.arxiv_2507_12906.decimal_sum_b3_n_le`,
    `Papers.arxiv_2507_12906.decimal_sum_b7_n_le`,
    `Papers.arxiv_2507_12906.decimal_sum_b9_n_le`,
    `Papers.arxiv_2507_12906.decimal_sum_b11_n_le`.
  - $n = 0$ solutions, counts $N$, and parameter maxima table (Table 3, lines 858–882):
    `Papers.arxiv_2507_12906.finite_and_ncard_decimalSumPosSet_{three,seven,nine,eleven}`,
    `Papers.arxiv_2507_12906.decimal_sum_n_zero_eq_one_one_of_le_nine`,
    `Papers.arxiv_2507_12906.decimal_sum_b2_n_zero_count`,
    `Papers.arxiv_2507_12906.decimal_sum_b11_n_zero_non_one_one`,
    `Papers.arxiv_2507_12906.decimal_sum_b12_n_zero_non_one_one`,
    `Papers.arxiv_2507_12906.decimal_sum_param_max_*` (`two`..`nine`, `eleven`, `twelve`).
  - Case $b = g = 10$ (lines 885–897):
    `Papers.arxiv_2507_12906.decimal_sum_b10_summary`,
    `Papers.arxiv_2507_12906.decimal_sum_param_max_ten`.
- `main.tex` (Theorem 13, lines 900–910):
  `Papers.arxiv_2507_12906.decimalSumPosNeTenAllSet`,
  `Papers.arxiv_2507_12906.decimalSumPosNonExAllSet`,
  `Papers.arxiv_2507_12906.decimal_sum_thm35`.

## Formalization notes

- For $b = 12$ and $n = 0$ (`main.tex`, line 860), the text states there are $4$ additional
  solutions beyond $(d_1, d_2, 1, 1, 0)$, whereas exhaustive enumeration of ordered ($l \le m$)
  solutions finds exactly $3$ non-$(1, 1)$ solutions: $(-1, 1, 1, 1, 1, 2, 0)$,
  $(1, -1, 1, 1, 1, 2, 0)$, and $(1, 1, 3, 1, 1, 2, 0)$
  (`Papers.arxiv_2507_12906.decimal_sum_b12_n_zero_non_one_one`).
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Step 1 & Step 2 reduction for $b \in \{3, 7, 9, 11\}$ and $g = 10$ -/

private lemma not_isMulDepSubbaseException_of_decimal_b37911 {b : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11) {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    ¬ IsMulDepSubbaseException b 10 s₁ s₂ d₁ d₂ l m n := by
  rw [isMulDepSubbaseException_iff]
  rintro ⟨_, _, _, _, a, γ, δ, _, hγ, hγδ, rfl, h10⟩
  have h5_pow : 5 ∣ a ^ δ := by rw [← h10]; norm_num
  have h5_a : 5 ∣ a := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5_pow
  have h5_b : 5 ∣ a ^ γ := h5_a.trans (dvd_pow_self a (by omega))
  rcases hb with hb3 | hb7 | hb9 | hb11
  · rw [hb3] at h5_b; norm_num at h5_b
  · rw [hb7] at h5_b; norm_num at h5_b
  · rw [hb9] at h5_b; norm_num at h5_b
  · rw [hb11] at h5_b; norm_num at h5_b

/-- None of the decimal sum equations for $b \in \{3, 7, 9, 11\}$ and $g = 10$ fall under any
exceptional infinite family (`IsSumException`). -/
theorem not_isSumException_of_decimal_b37911 {b : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11) {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    ¬ IsSumException b 10 s₁ s₂ d₁ d₂ l m n := by
  have hne10 : b ≠ 10 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [isSumException_iff, isSumOrderedException_iff, isSumOrderedException_iff]
  rintro ((h | h) | (h | h))
  · exact not_isProp12OrderedException_ten_of_ne hne10 h
  · exact not_isMulDepSubbaseException_of_decimal_b37911 hb h
  · exact not_isProp12OrderedException_ten_of_ne hne10 h
  · exact not_isMulDepSubbaseException_of_decimal_b37911 hb h

private lemma log_ten_lt_2303 : Real.log 10 < 2.303 := by
  have h := log_ten_bounds.2
  have hlt :
      (2302585092994045684017991454684364207601101488628772976033327900967572609678 : ℝ) /
        10 ^ 75 < 2.303 := by norm_num
  linarith

private lemma log_three_lt_11 : Real.log 3 < 1.1 := by
  have h := log_three_bounds.2
  have hlt :
      (1098612288668109691395245236922525704647490557822749451734694333637494293219 : ℝ) /
        10 ^ 75 < 1.1 := by norm_num
  linarith

private lemma log_seven_lt_1946 : Real.log 7 < 1.946 := by
  have h := log_seven_bounds.2
  have hlt :
      (1945910149055313305105352743443179729637084729581861188459390149937579862753 : ℝ) /
        10 ^ 75 < 1.946 := by norm_num
  linarith

private lemma log_nine_lt_22 : Real.log 9 < 2.2 := by
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [log_three_lt_11]

private lemma log_eleven_lt_2398 : Real.log 11 < 2.398 := by
  have h := log_eleven_bounds.2
  have hlt :
      (2397895272798370544061943577965129299821706853937417175218567709130573623914 : ℝ) /
        10 ^ 75 < 2.398 := by norm_num
  linarith

private lemma sum_bounds_num_aux {l m n : ℕ} {lg lb lM C_lm C_n : ℝ}
    (hlg_nn : 0 ≤ lg) (hlb_nn : 0 ≤ lb) (hlM_nn : 0 ≤ lM) (hlg_le : lg < 2.303)
    {ub ubM : ℝ} (hlb_le : lb < ub) (hlM_le : lM < ubM)
    (hl_lt : (l : ℝ) < 2.71e29 * lg ^ 2 * lb ^ 3 * lM ^ 2)
    (hm_lt : (m : ℝ) < 2.71e29 * lg ^ 2 * lb ^ 3 * lM ^ 2)
    (hn_lt : (n : ℝ) < 2.08e29 * lg ^ 3 * lb ^ 2 * lM ^ 2)
    (hClm : 2.71e29 * 2.303 ^ 2 * ub ^ 3 * ubM ^ 2 ≤ C_lm)
    (hCn : 2.08e29 * 2.303 ^ 3 * ub ^ 2 * ubM ^ 2 ≤ C_n) :
    (l : ℝ) < C_lm ∧ (m : ℝ) < C_lm ∧ (n : ℝ) < C_n := by
  have hlg2 : lg ^ 2 ≤ 2.303 ^ 2 := pow_le_pow_left₀ hlg_nn hlg_le.le 2
  have hlg3 : lg ^ 3 ≤ 2.303 ^ 3 := pow_le_pow_left₀ hlg_nn hlg_le.le 3
  have hlb2 : lb ^ 2 ≤ ub ^ 2 := pow_le_pow_left₀ hlb_nn hlb_le.le 2
  have hlb3 : lb ^ 3 ≤ ub ^ 3 := pow_le_pow_left₀ hlb_nn hlb_le.le 3
  have hlM2 : lM ^ 2 ≤ ubM ^ 2 := pow_le_pow_left₀ hlM_nn hlM_le.le 2
  have hub_nn : 0 ≤ ub := le_trans hlb_nn hlb_le.le
  have hubM_nn : 0 ≤ ubM := le_trans hlM_nn hlM_le.le
  have hlm_ub : 2.71e29 * lg ^ 2 * lb ^ 3 * lM ^ 2 ≤
      2.71e29 * 2.303 ^ 2 * ub ^ 3 * ubM ^ 2 := by
    have h1 : lg ^ 2 * lb ^ 3 ≤ 2.303 ^ 2 * ub ^ 3 :=
      mul_le_mul hlg2 hlb3 (by positivity) (by positivity)
    have h2 : (lg ^ 2 * lb ^ 3) * lM ^ 2 ≤ (2.303 ^ 2 * ub ^ 3) * ubM ^ 2 :=
      mul_le_mul h1 hlM2 (by positivity) (by positivity)
    nlinarith only [h2]
  have hn_ub : 2.08e29 * lg ^ 3 * lb ^ 2 * lM ^ 2 ≤
      2.08e29 * 2.303 ^ 3 * ub ^ 2 * ubM ^ 2 := by
    have h1 : lg ^ 3 * lb ^ 2 ≤ 2.303 ^ 3 * ub ^ 2 :=
      mul_le_mul hlg3 hlb2 (by positivity) (by positivity)
    have h2 : (lg ^ 3 * lb ^ 2) * lM ^ 2 ≤ (2.303 ^ 3 * ub ^ 2) * ubM ^ 2 :=
      mul_le_mul h1 hlM2 (by positivity) (by positivity)
    nlinarith only [h2]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit numerical bounds from `sum_bounds` for $b \in \{3, 7, 9, 11\}$ and $g = 10$:
$n \le 10^{32}$ in all four cases, $l, m < 10^{32}$ for $b \in \{3, 7, 9\}$, and
$l, m < 15 \cdot 10^{31}$ for $b = 11$. -/
theorem decimal_sum_b_bounds {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11)
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) :
    n ≤ 10 ^ 32 ∧
      (b = 11 → l < 15 * 10 ^ 31 ∧ m < 15 * 10 ^ 31) ∧
      (b ≠ 11 → l < 10 ^ 32 ∧ m < 10 ^ 32) := by
  obtain ⟨hl_lt, hm_lt, hn_lt⟩ := sum_bounds hsol (not_isSumException_of_decimal_b37911 hb)
  have hlg_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  rcases hb with rfl | rfl | rfl | rfl
  · push_cast at hl_lt hm_lt hn_lt
    rw [max_eq_right (by norm_num : (3 : ℝ) ≤ 10)] at hl_lt hm_lt hn_lt
    obtain ⟨hl_r, hm_r, hn_r⟩ := sum_bounds_num_aux (C_lm := ((10 ^ 32 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hlg_nn (Real.log_nonneg (by norm_num)) hlg_nn
      log_ten_lt_2303 log_three_lt_11 log_ten_lt_2303 hl_lt hm_lt hn_lt
      (by norm_num) (by norm_num)
    exact ⟨le_of_lt (Nat.cast_lt.mp hn_r), fun h ↦ absurd h (by omega),
      fun _ ↦ ⟨Nat.cast_lt.mp hl_r, Nat.cast_lt.mp hm_r⟩⟩
  · push_cast at hl_lt hm_lt hn_lt
    rw [max_eq_right (by norm_num : (7 : ℝ) ≤ 10)] at hl_lt hm_lt hn_lt
    obtain ⟨hl_r, hm_r, hn_r⟩ := sum_bounds_num_aux (C_lm := ((10 ^ 32 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hlg_nn (Real.log_nonneg (by norm_num)) hlg_nn
      log_ten_lt_2303 log_seven_lt_1946 log_ten_lt_2303 hl_lt hm_lt hn_lt
      (by norm_num) (by norm_num)
    exact ⟨le_of_lt (Nat.cast_lt.mp hn_r), fun h ↦ absurd h (by omega),
      fun _ ↦ ⟨Nat.cast_lt.mp hl_r, Nat.cast_lt.mp hm_r⟩⟩
  · push_cast at hl_lt hm_lt hn_lt
    rw [max_eq_right (by norm_num : (9 : ℝ) ≤ 10)] at hl_lt hm_lt hn_lt
    obtain ⟨hl_r, hm_r, hn_r⟩ := sum_bounds_num_aux (C_lm := ((10 ^ 32 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hlg_nn (Real.log_nonneg (by norm_num)) hlg_nn
      log_ten_lt_2303 log_nine_lt_22 log_ten_lt_2303 hl_lt hm_lt hn_lt
      (by norm_num) (by norm_num)
    exact ⟨le_of_lt (Nat.cast_lt.mp hn_r), fun h ↦ absurd h (by omega),
      fun _ ↦ ⟨Nat.cast_lt.mp hl_r, Nat.cast_lt.mp hm_r⟩⟩
  · push_cast at hl_lt hm_lt hn_lt
    rw [max_eq_left (by norm_num : (10 : ℝ) ≤ 11)] at hl_lt hm_lt hn_lt
    obtain ⟨hl_r, hm_r, hn_r⟩ := sum_bounds_num_aux (C_lm := ((15 * 10 ^ 31 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hlg_nn (Real.log_nonneg (by norm_num))
      (Real.log_nonneg (by norm_num)) log_ten_lt_2303 log_eleven_lt_2398 log_eleven_lt_2398
      hl_lt hm_lt hn_lt (by norm_num) (by norm_num)
    exact ⟨le_of_lt (Nat.cast_lt.mp hn_r),
      fun _ ↦ ⟨Nat.cast_lt.mp hl_r, Nat.cast_lt.mp hm_r⟩, fun h ↦ absurd rfl h⟩

/-- **Step-1 gap bound** for ordered ($l \le m$) decimal sum-of-two-repdigits solutions in bases
$b \in \{3, 7, 9, 11\}$: every solution satisfies $m - l \le 39$. -/
theorem decimal_sum_gap_le_39 {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11) (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : m - l ≤ 39 := by
  by_cases hgap : m - l ≤ 2
  · omega
  push Not at hgap
  by_cases hΛ₀ : sumLambda₁ b 10 s₁ d₂ m n = 0
  · obtain ⟨_, _, hl1, _, hcases⟩ := sumLambda₁_eq_zero_analysis (by omega : 3 ≤ 10) hsol hΛ₀
    have hne10 : b ≠ 10 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    rcases hcases with hex | ⟨hm_le, _⟩
    · exact absurd hex (not_isProp12OrderedException_ten_of_ne hne10)
    · have hbs_pos : (0 : ℝ) < (b : ℝ) + s₁ := by
        have hb3 : (3 : ℝ) ≤ b := by
          exact_mod_cast (by rcases hb with rfl | rfl | rfl | rfl <;> omega : 3 ≤ b)
        rcases isSign_iff.mp (isSumRepdigitSolution_iff.mp hsol).2.2.1 with rfl | rfl <;>
          (push_cast; linarith)
      have hbs_lt : (b : ℝ) + s₁ < (2 : ℝ) ^ (4 : ℕ) := by
        have hb11 : (b : ℝ) ≤ 11 := by
          exact_mod_cast (by rcases hb with rfl | rfl | rfl | rfl <;> omega : b ≤ 11)
        rcases isSign_iff.mp (isSumRepdigitSolution_iff.mp hsol).2.2.1 with rfl | rfl <;>
          (push_cast; linarith)
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_lt : Real.log ((b : ℝ) + s₁) < 4 * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_lt_log hbs_pos hbs_lt
      have hm_lt4 : (m : ℝ) < 4 :=
        hm_le.trans_lt ((div_lt_iff₀ hlog2_pos).mpr hlog_lt)
      have hm_nat : m < 4 := by exact_mod_cast hm_lt4
      omega
  · obtain ⟨hn_le, _, _⟩ := decimal_sum_b_bounds hb hsol
    have hΛ_lt := abs_sumLambda₁_lt hsol
    rcases isSumRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, _, _, _, hd₂, hd₂', _, _, _⟩
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hbs_pos : (0 : ℝ) < (b : ℝ) + s₁ := by
      have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
      rcases isSign_iff.mp hs₁ with rfl | rfl <;> (push_cast; linarith)
    have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
    have h10m_pos : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
    have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    set Γ₁ : ℝ := (n : ℝ) * Real.log b - (m : ℝ) * Real.log 10 +
      Real.log (9 * ((b : ℝ) + s₁) / (d₂ : ℝ))
    have hexp_eq : Real.exp Γ₁ - 1 = sumLambda₁ b 10 s₁ d₂ m n := by
      rw [sumLambda₁_def]
      have hexp : Real.exp Γ₁ =
          ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((10 : ℝ) - 1) / ((d₂ : ℝ) * (10 : ℝ) ^ m) := by
        have harg_pos : 0 < 9 * ((b : ℝ) + s₁) / (d₂ : ℝ) := by positivity
        simp only [Γ₁, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hb_pos,
          Real.exp_log (by norm_num : (0 : ℝ) < 10), Real.exp_log harg_pos]
        field_simp [h10m_pos.ne', hd₂_pos.ne']
        ring
      rw [hexp]; push_cast; rfl
    have hΓ_ne : Γ₁ ≠ 0 := by
      intro h0
      apply hΛ₀
      rw [← hexp_eq, h0, Real.exp_zero, sub_self]
    have hpow_zcast : (10 : ℝ) ^ ((l : ℤ) + 2 - (m : ℤ)) = 1 / (10 : ℝ) ^ (m - l - 2) := by
      rw [show (l : ℤ) + 2 - (m : ℤ) = -(((m - l - 2 : ℕ) : ℤ)) by omega,
        zpow_neg, zpow_natCast, one_div]
    rw [← hexp_eq, Nat.cast_ofNat, hpow_zcast] at hΛ_lt
    have hΓ_lt := abs_lt_112_div_ten_pow_of_abs_exp_sub_one_lt hgap hΛ_lt
    set L : ℝ := (n : ℝ) * (Real.log b / Real.log 10) - (m : ℝ) +
      Real.log (9 * ((b : ℝ) + s₁) / (d₂ : ℝ)) / Real.log 10
    have hL_eq : L = Γ₁ / Real.log 10 := by
      dsimp only [L, Γ₁]; field_simp [hlog10_pos.ne']
    have habs_L : |L| = |Γ₁| / Real.log 10 := by
      rw [hL_eq, abs_div, abs_of_pos hlog10_pos]
    have hL_pos : 0 < |L| := by
      rw [habs_L]; exact div_pos (abs_pos.mpr hΓ_ne) hlog10_pos
    have hL_lt : |L| < (200 / Real.log 10) / (10 : ℝ) ^ (m - l) := by
      rw [habs_L, show (200 / Real.log 10) / (10 : ℝ) ^ (m - l) =
        (200 / (10 : ℝ) ^ (m - l)) / Real.log 10 by ring]
      exact div_lt_div_of_pos_right
        (lt_trans hΓ_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))) hlog10_pos
    exact step1_decimal_gap_le hb hs₁ hd₂ hd₂' hn_le hL_pos hL_lt

private lemma decimal_sum_n_le_of_ordered {b nMax : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11)
    (hstep2 : ∀ {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ},
      IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → l ≤ m → m - l ≤ 39 →
        (if b = 11 then l < 15 * 10 ^ 31 else l < 10 ^ 32) → n ≤ nMax)
    {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : n ≤ nMax := by
  rcases le_total l m with hlm | hml
  · obtain ⟨_, h11, hne11⟩ := decimal_sum_b_bounds hb hsol
    have hgap := decimal_sum_gap_le_39 hb hlm hsol
    by_cases hb11 : b = 11
    · exact hstep2 hsol hlm hgap (by simpa [hb11] using (h11 hb11).1)
    · exact hstep2 hsol hlm hgap (by simpa [hb11] using (hne11 hb11).1)
  · obtain ⟨_, h11, hne11⟩ := decimal_sum_b_bounds hb hsol.swap
    have hgap := decimal_sum_gap_le_39 hb hml hsol.swap
    by_cases hb11 : b = 11
    · exact hstep2 hsol.swap hml hgap (by simpa [hb11] using (h11 hb11).1)
    · exact hstep2 hsol.swap hml hgap (by simpa [hb11] using (hne11 hb11).1)

/-- Every decimal sum-of-two-repdigits solution in base `b = 3` satisfies `n ≤ 79`. -/
theorem decimal_sum_b3_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 3 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 79 :=
  decimal_sum_n_le_of_ordered (Or.inl rfl)
    (fun hs hlm hgap hl ↦ decimal_sum_b3_n_le_of_gap hs hlm hgap (by simpa using hl)) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 7` satisfies `n ≤ 47`. -/
theorem decimal_sum_b7_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 7 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 47 :=
  decimal_sum_n_le_of_ordered (Or.inr (Or.inl rfl))
    (fun hs hlm hgap hl ↦ decimal_sum_b7_n_le_of_gap hs hlm hgap (by simpa using hl)) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 9` satisfies `n ≤ 41`. -/
theorem decimal_sum_b9_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 9 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 41 :=
  decimal_sum_n_le_of_ordered (Or.inr (Or.inr (Or.inl rfl)))
    (fun hs hlm hgap hl ↦ decimal_sum_b9_n_le_of_gap hs hlm hgap (by simpa using hl)) hsol

/-- Every decimal sum-of-two-repdigits solution in base `b = 11` satisfies `n ≤ 39`. -/
theorem decimal_sum_b11_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 11 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 39 :=
  decimal_sum_n_le_of_ordered (Or.inr (Or.inr (Or.inr rfl)))
    (fun hs hlm hgap hl ↦ decimal_sum_b11_n_le_of_gap hs hlm hgap (by simpa using hl)) hsol

/-! ### Exact positive-exponent ($n \ge 1$) solution counts for $b \in \{3, 7, 9, 11\}$ -/

private lemma sum_count_of_three_slices {b a c d k : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ {s₁ s₂ d₁ d₂ l m n}, IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n →
      n ≤ a + (c + d))
    (h1 : (sumSolutionsSlice b 1 a).length = k)
    (h2 : (sumSolutionsSlice b (1 + a) c).length = 0)
    (h3 : (sumSolutionsSlice b (1 + a + c) d).length = 0) :
    (decimalSumPosSet b).Finite ∧ (decimalSumPosSet b).ncard = k := by
  have h := finite_and_ncard_decimalSumPosSet_of_bound hb (fun _ _ _ _ _ _ _ _ _ hs ↦ hbound hs)
  have hlen : (sumSolutionsPosRange b (a + (c + d))).length = k := by
    rw [sumSolutionsPosRange_def, sumSolutionsSlice_length_add, sumSolutionsSlice_length_add]
    omega
  exact ⟨h.1, h.2.trans hlen⟩

/-- There are `37` ordered (`l ≤ m`) decimal sum solutions in base `b = 3` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_three :
    (decimalSumPosSet 3).Finite ∧ (decimalSumPosSet 3).ncard = 37 := by
  have h := finite_and_ncard_decimalSumPosSet_of_bound (b := 3) (nMax := 79) (by omega)
    (fun _ _ _ _ _ _ _ _ _ hs ↦ decimal_sum_b3_n_le hs)
  have h1 : (sumSolutionsSlice 3 1 16).length = 37 := by decide
  have h2 : (sumSolutionsSlice 3 17 16).length = 0 := by decide
  have h3 : (sumSolutionsSlice 3 33 16).length = 0 := by decide
  have h4 : (sumSolutionsSlice 3 49 16).length = 0 := by decide
  have h5 : (sumSolutionsSlice 3 65 15).length = 0 := by decide
  have hlen : (sumSolutionsPosRange 3 79).length = 37 := by
    rw [sumSolutionsPosRange_def, show (79 : ℕ) = 16 + (16 + (16 + (16 + 15))) from rfl,
      sumSolutionsSlice_length_add, sumSolutionsSlice_length_add,
      sumSolutionsSlice_length_add, sumSolutionsSlice_length_add]
    simp only [Nat.reduceAdd]; omega
  exact ⟨h.1, h.2.trans hlen⟩

/-- There are `6` ordered (`l ≤ m`) decimal sum solutions in base `b = 7` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_seven :
    (decimalSumPosSet 7).Finite ∧ (decimalSumPosSet 7).ncard = 6 :=
  sum_count_of_three_slices (a := 16) (c := 16) (d := 15) (by omega)
    (fun hs ↦ decimal_sum_b7_n_le hs) (by decide) (by decide) (by decide)

/-- There are `4` ordered (`l ≤ m`) decimal sum solutions in base `b = 9` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_nine :
    (decimalSumPosSet 9).Finite ∧ (decimalSumPosSet 9).ncard = 4 :=
  sum_count_of_three_slices (a := 14) (c := 14) (d := 13) (by omega)
    (fun hs ↦ decimal_sum_b9_n_le hs) (by decide) (by decide) (by decide)

/-- There are `1` ordered (`l ≤ m`) decimal sum solutions in base `b = 11` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalSumPosSet_eleven :
    (decimalSumPosSet 11).Finite ∧ (decimalSumPosSet 11).ncard = 1 :=
  sum_count_of_three_slices (a := 13) (c := 13) (d := 13) (by omega)
    (fun hs ↦ decimal_sum_b11_n_le hs) (by decide) (by decide) (by decide)

/-! ### Zero-exponent counts, $b = 10$ summary, and table parameter bounds ($2 \le b \le 12$) -/

/-- Set of all ordered (`l ≤ m`) decimal sum-of-two-repdigits solutions in base `b` with `n = 0`. -/
def decimalSumZeroSet (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | t.2.2.2.2.2.2 = 0 ∧ t.2.2.2.2.1 ≤ t.2.2.2.2.2.1 ∧
    IsSumRepdigitSolution b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2}

@[grind =] theorem mem_decimalSumZeroSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumZeroSet b ↔
      n = 0 ∧ l ≤ m ∧ IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

/-- Set of all ordered (`l ≤ m`) decimal sum solutions in base `b` (for all `n ≥ 0`) outside the
ordered parametric infinite families `IsProp12OrderedException b 10`. -/
def decimalSumNonExSet (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | t.2.2.2.2.1 ≤ t.2.2.2.2.2.1 ∧
    IsSumRepdigitSolution b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2 ∧
    ¬ IsProp12OrderedException b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2}

@[grind =] theorem mem_decimalSumNonExSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumNonExSet b ↔
      l ≤ m ∧ IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n ∧
      ¬ IsProp12OrderedException b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

private def isNonOneOne (t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  (t.2.2.2.2.1 != 1) || (t.2.2.2.2.2.1 != 1)

private lemma isNonOneOne_eq_true (t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    isNonOneOne t = true ↔ t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1 := by
  simp [isNonOneOne]

private lemma decimalSumZeroSet_filter_eq {b : ℕ} (hb : 2 ≤ b)
    (p : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ → Bool) :
    {t ∈ decimalSumZeroSet b | p t = true} = {t | t ∈ (sumSolutionsAt b 0).filter p} := by
  ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
  simp [mem_decimalSumZeroSet_iff, mem_sumSolutionsAt_iff hb]

private lemma decimalSumZeroSet_nonOneOne_eq {b : ℕ} (hb : 2 ≤ b) :
    {t ∈ decimalSumZeroSet b | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {t | t ∈ (sumSolutionsAt b 0).filter isNonOneOne} := by
  rw [← decimalSumZeroSet_filter_eq hb isNonOneOne]
  ext t
  simp [isNonOneOne_eq_true]

private lemma finite_and_ncard_decimalSumZeroSet_filter {b k : ℕ} (hb : 2 ≤ b)
    (p : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ → Bool)
    (hlen : ((sumSolutionsAt b 0).filter p).length = k) :
    ({t ∈ decimalSumZeroSet b | p t = true}).Finite ∧
      ({t ∈ decimalSumZeroSet b | p t = true}).ncard = k := by
  classical
  have hset := decimalSumZeroSet_filter_eq hb p
  have hnodup : ((sumSolutionsAt b 0).filter p).Nodup := (nodup_sumSolutionsAt b 0).filter p
  have hcoe : {t ∈ decimalSumZeroSet b | p t = true} =
      (((sumSolutionsAt b 0).filter p).toFinset : Set _) := by
    rw [hset]; ext t; simp
  rw [hcoe]
  exact ⟨((sumSolutionsAt b 0).filter p).toFinset.finite_toSet, by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hlen]⟩

private lemma finite_and_ncard_decimalSumZeroSet_of_length {b k : ℕ} (hb : 2 ≤ b)
    (hlen : (sumSolutionsAt b 0).length = k) :
    (decimalSumZeroSet b).Finite ∧ (decimalSumZeroSet b).ncard = k := by
  have h := finite_and_ncard_decimalSumZeroSet_filter hb (fun _ ↦ true) (by simpa using hlen)
  simpa using h

/-- For `2 ≤ b ≤ 9`, every ordered (`l ≤ m`) decimal sum solution with `n = 0` has `l = 1` and
`m = 1`. -/
theorem decimal_sum_n_zero_eq_one_one_of_le_nine {b : ℕ} (hb : 2 ≤ b) (hb9 : b ≤ 9)
    {s₁ s₂ : ℤ} {d₁ d₂ l m : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m 0) : l = 1 ∧ m = 1 := by
  rcases isSumRepdigitSolution_iff.mp hsol with
    ⟨_, _, hs₁, hs₂, hd₁, _, hd₂, _, hl, hm, heq⟩
  rw [thabitWilliamsVal_def, pow_zero, mul_one] at heq
  have htw_le : (b : ℤ) + s₁ + s₂ ≤ 11 := by
    rcases isSign_iff.mp hs₁ with rfl | rfl <;> rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  have hm1 : m = 1 := by
    by_contra hne
    have h2m : 2 ≤ m := by omega
    have hr1 : 1 ≤ repdigitVal 10 d₁ l := repdigitVal_pos (by omega) hd₁ hl
    have hr2 : 11 ≤ repdigitVal 10 d₂ m := by
      have h10 : 10 ≤ 10 ^ (m - 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 10) (by omega : 1 ≤ m - 1)
      have hle := pow_pred_le_repdigitVal (g := 10) (d := d₂) (m := m) (by omega) hd₂ hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' h2m
      rw [repdigitVal_succ (by omega)]
      have hpos := repdigitVal_pos (by omega : 2 ≤ 10) hd₂ (by omega : 1 ≤ m' + 1)
      nlinarith
    omega
  exact ⟨by omega, hm1⟩

/-- Base `b = 2` has `5` ordered decimal sum solutions with `n = 0` (all with `(l, m) = (1, 1)`),
and `12`, `20`, `14` ordered solutions with `(l, m) = (1, 1)` at `n = 1, 2, 3`. -/
theorem decimal_sum_b2_n_zero_count :
    (decimalSumZeroSet 2).Finite ∧ (decimalSumZeroSet 2).ncard = 5 ∧
    ((sumSolutionsAt 2 1).filter (fun t ↦ decide (t.2.2.2.2.1 = 1 ∧ t.2.2.2.2.2.1 = 1))).length =
      12 ∧
    ((sumSolutionsAt 2 2).filter (fun t ↦ decide (t.2.2.2.2.1 = 1 ∧ t.2.2.2.2.2.1 = 1))).length =
      20 ∧
    ((sumSolutionsAt 2 3).filter (fun t ↦ decide (t.2.2.2.2.1 = 1 ∧ t.2.2.2.2.2.1 = 1))).length =
      14 := by
  have h0 := finite_and_ncard_decimalSumZeroSet_of_length (b := 2) (k := 5) (by omega) (by decide)
  exact ⟨h0.1, h0.2, by decide, by decide, by decide⟩

/-- For `b = 11` and `n = 0`, the unique ordered decimal sum solution outside `(l, m) = (1, 1)` is
`(1, 1, 2, 1, 1, 2, 0)`. -/
theorem decimal_sum_b11_n_zero_non_one_one :
    {t ∈ decimalSumZeroSet 11 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {(1, 1, 2, 1, 1, 2, 0)} := by
  have hlist : (sumSolutionsAt 11 0).filter isNonOneOne = [(1, 1, 2, 1, 1, 2, 0)] := rfl
  rw [decimalSumZeroSet_nonOneOne_eq (by omega), hlist]
  ext t; simp

/-- For `b = 12` and `n = 0`, there are `3` (not `4`) ordered decimal sum solutions outside
`(l, m) = (1, 1)`: `(-1, 1, 1, 1, 1, 2, 0)`, `(1, -1, 1, 1, 1, 2, 0)`, and
`(1, 1, 3, 1, 1, 2, 0)`. -/
theorem decimal_sum_b12_n_zero_non_one_one :
    {t ∈ decimalSumZeroSet 12 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {(-1, 1, 1, 1, 1, 2, 0), (1, -1, 1, 1, 1, 2, 0), (1, 1, 3, 1, 1, 2, 0)} ∧
    ({t ∈ decimalSumZeroSet 12 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1}).ncard = 3 := by
  have hlist : (sumSolutionsAt 12 0).filter isNonOneOne =
      [(-1, 1, 1, 1, 1, 2, 0), (1, -1, 1, 1, 1, 2, 0), (1, 1, 3, 1, 1, 2, 0)] := rfl
  have hcard := finite_and_ncard_decimalSumZeroSet_filter (b := 12) (k := 3) (by omega)
    isNonOneOne (by decide)
  have heq : {t ∈ decimalSumZeroSet 12 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {(-1, 1, 1, 1, 1, 2, 0), (1, -1, 1, 1, 1, 2, 0), (1, 1, 3, 1, 1, 2, 0)} := by
    rw [decimalSumZeroSet_nonOneOne_eq (by omega), hlist]
    ext t; simp
  have hset_eq : {t ∈ decimalSumZeroSet 12 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {t ∈ decimalSumZeroSet 12 | isNonOneOne t = true} := by
    ext t; simp [isNonOneOne_eq_true]
  exact ⟨heq, by rw [hset_eq]; exact hcard.2⟩

/-- Complete classification for `b = g = 10` outside `IsProp12OrderedException 10 10`:
`33` solutions with `n = 0` (`32` with `(l, m) = (1, 1)` and `(1, 1, 1, 1, 1, 2, 0)`), `1` solution
`(-1, 1, 3, 8, 1, 2, 1)` with `n ≥ 1`, and `34` total solutions. -/
theorem decimal_sum_b10_summary :
    (decimalSumZeroSet 10).Finite ∧ (decimalSumZeroSet 10).ncard = 33 ∧
    ({t ∈ decimalSumZeroSet 10 | t.2.2.2.2.1 = 1 ∧ t.2.2.2.2.2.1 = 1}).ncard = 32 ∧
    {t ∈ decimalSumZeroSet 10 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {(1, 1, 1, 1, 1, 2, 0)} ∧
    decimalSumPosNonExSet 10 = {(-1, 1, 3, 8, 1, 2, 1)} ∧
    (decimalSumNonExSet 10).Finite ∧ (decimalSumNonExSet 10).ncard = 34 := by
  have h0 := finite_and_ncard_decimalSumZeroSet_of_length (b := 10) (k := 33) (by omega) (by decide)
  have h11 := finite_and_ncard_decimalSumZeroSet_filter (b := 10) (k := 32) (by omega)
    (fun t ↦ decide (t.2.2.2.2.1 = 1 ∧ t.2.2.2.2.2.1 = 1)) (by decide)
  have hne : {t ∈ decimalSumZeroSet 10 | t.2.2.2.2.1 ≠ 1 ∨ t.2.2.2.2.2.1 ≠ 1} =
      {(1, 1, 1, 1, 1, 2, 0)} := by
    have hlist : (sumSolutionsAt 10 0).filter isNonOneOne = [(1, 1, 1, 1, 1, 2, 0)] := rfl
    rw [decimalSumZeroSet_nonOneOne_eq (by omega), hlist]
    ext t; simp
  have hunion : decimalSumNonExSet 10 = decimalSumZeroSet 10 ∪ decimalSumPosNonExSet 10 := by
    ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
    simp only [mem_decimalSumNonExSet_iff, Set.mem_union, mem_decimalSumZeroSet_iff,
      mem_decimalSumPosNonExSet_iff]
    constructor
    · rintro ⟨hlm, hsol, hnotex⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · exact Or.inl ⟨rfl, hlm, hsol⟩
      · exact Or.inr ⟨hn1, hlm, hsol, hnotex⟩
    · rintro (⟨rfl, hlm, hsol⟩ | ⟨_, hlm, hsol, hnotex⟩)
      · refine ⟨hlm, hsol, ?_⟩
        rw [isProp12OrderedException_iff]
        have hl := (isSumRepdigitSolution_iff.mp hsol).2.2.2.2.2.2.2.2.1
        rintro (⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, _, _, _, _, hnl⟩) <;> omega
      · exact ⟨hlm, hsol, hnotex⟩
  have hdisj : Disjoint (decimalSumZeroSet 10) (decimalSumPosNonExSet 10) := by
    rw [Set.disjoint_left]
    rintro ⟨s₁, s₂, d₁, d₂, l, m, n⟩ h0m hpm
    rw [mem_decimalSumZeroSet_iff] at h0m
    rw [mem_decimalSumPosNonExSet_iff] at hpm
    omega
  have hpos := finite_and_ncard_decimalSumPosNonExSet_ten
  have htot_fin : (decimalSumNonExSet 10).Finite := hunion ▸ h0.1.union hpos.1
  have htot_card : (decimalSumNonExSet 10).ncard = 34 := by
    rw [hunion, Set.ncard_union_eq hdisj h0.1 hpos.1, h0.2, hpos.2]
  exact ⟨h0.1, h0.2, by simpa using h11.2, hne, decimalSumPosNonExSet_ten, htot_fin, htot_card⟩

private def checkSumParamMax (lMax mMax nMax : ℕ)
    (L : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  L.all fun t ↦ decide (t.2.2.2.2.1 ≤ lMax ∧ t.2.2.2.2.2.1 ≤ mMax ∧ t.2.2.2.2.2.2 ≤ nMax)

private lemma sum_param_max_of_mem_slice {b nMax lMax mMax nLim : ℕ} {s₁ s₂ : ℤ}
    {d₁ d₂ l m n : ℕ} (hb : 2 ≤ b) (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) (hn_le : n ≤ nMax)
    (hchk0 : checkSumParamMax lMax mMax nLim (sumSolutionsAt b 0) = true)
    (hchkPos : checkSumParamMax lMax mMax nLim (sumSolutionsPosRange b nMax) = true) :
    l ≤ lMax ∧ m ≤ mMax ∧ n ≤ nLim := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hmem : (s₁, s₂, d₁, d₂, l, m, 0) ∈ sumSolutionsAt b 0 :=
      (mem_sumSolutionsAt_iff hb).mpr ⟨rfl, hlm, hsol⟩
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hchk0 _ hmem)
  · have hmem : (s₁, s₂, d₁, d₂, l, m, n) ∈ sumSolutionsPosRange b nMax :=
      (mem_sumSolutionsPosRange_iff hb).mpr ⟨hn1, hn_le, hlm, hsol⟩
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hchkPos _ hmem)

private lemma checkSumParamMax_append {lMax mMax nLim : ℕ}
    {L₁ L₂ : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h1 : checkSumParamMax lMax mMax nLim L₁ = true)
    (h2 : checkSumParamMax lMax mMax nLim L₂ = true) :
    checkSumParamMax lMax mMax nLim (L₁ ++ L₂) = true := by
  simp only [checkSumParamMax, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private lemma checkSumParamMax_of_length_zero {lMax mMax nLim : ℕ}
    {L : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)} (h : L.length = 0) :
    checkSumParamMax lMax mMax nLim L = true := by
  rw [List.length_eq_zero_iff.mp h]; rfl

private lemma checkSumParamMax_of_two_slices {b a c lMax mMax nLim : ℕ}
    (h1 : checkSumParamMax lMax mMax nLim (sumSolutionsSlice b 1 a) = true)
    (h2 : (sumSolutionsSlice b (1 + a) c).length = 0) :
    checkSumParamMax lMax mMax nLim (sumSolutionsPosRange b (a + c)) = true := by
  rw [sumSolutionsPosRange_def, sumSolutionsSlice_add]
  exact checkSumParamMax_append h1 (checkSumParamMax_of_length_zero h2)

private lemma checkSumParamMax_of_three_slices {b a c d lMax mMax nLim : ℕ}
    (h1 : checkSumParamMax lMax mMax nLim (sumSolutionsSlice b 1 a) = true)
    (h2 : (sumSolutionsSlice b (1 + a) c).length = 0)
    (h3 : (sumSolutionsSlice b (1 + a + c) d).length = 0) :
    checkSumParamMax lMax mMax nLim (sumSolutionsPosRange b (a + (c + d))) = true := by
  rw [sumSolutionsPosRange_def, sumSolutionsSlice_add, sumSolutionsSlice_add]
  exact checkSumParamMax_append h1
    (checkSumParamMax_append (checkSumParamMax_of_length_zero h2)
      (checkSumParamMax_of_length_zero h3))

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 2` satisfies
`l ≤ 2`, `m ≤ 3`, and `n ≤ 8`. -/
theorem decimal_sum_param_max_two {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 2 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 3 ∧ n ≤ 8 := by
  have hchkPos : checkSumParamMax 2 3 8 (sumSolutionsPosRange 2 53) = true := by
    have h1 : checkSumParamMax 2 3 8 (sumSolutionsSlice 2 1 15) = true := by decide
    have h2 : (sumSolutionsSlice 2 16 15).length = 0 := by decide
    have h3 : (sumSolutionsSlice 2 31 15).length = 0 := by decide
    have h4 : (sumSolutionsSlice 2 46 8).length = 0 := by decide
    rw [sumSolutionsPosRange_def, show (53 : ℕ) = 15 + (15 + (15 + 8)) from rfl,
      sumSolutionsSlice_add, sumSolutionsSlice_add, sumSolutionsSlice_add]
    exact checkSumParamMax_append h1
      (checkSumParamMax_append (checkSumParamMax_of_length_zero h2)
        (checkSumParamMax_append (checkSumParamMax_of_length_zero h3)
          (checkSumParamMax_of_length_zero h4)))
  exact sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b2_n_le hsol)
    (by decide) hchkPos

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 3` satisfies
`l ≤ 2`, `m ≤ 2`, and `n ≤ 3`. -/
theorem decimal_sum_param_max_three {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 3 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 2 ∧ n ≤ 3 := by
  have hchkPos : checkSumParamMax 2 2 3 (sumSolutionsPosRange 3 79) = true := by
    have h1 : checkSumParamMax 2 2 3 (sumSolutionsSlice 3 1 16) = true := by decide
    have h2 : (sumSolutionsSlice 3 17 16).length = 0 := by decide
    have h3 : (sumSolutionsSlice 3 33 16).length = 0 := by decide
    have h4 : (sumSolutionsSlice 3 49 16).length = 0 := by decide
    have h5 : (sumSolutionsSlice 3 65 15).length = 0 := by decide
    rw [sumSolutionsPosRange_def, show (79 : ℕ) = 16 + (16 + (16 + (16 + 15))) from rfl,
      sumSolutionsSlice_add, sumSolutionsSlice_add, sumSolutionsSlice_add, sumSolutionsSlice_add]
    exact checkSumParamMax_append h1
      (checkSumParamMax_append (checkSumParamMax_of_length_zero h2)
        (checkSumParamMax_append (checkSumParamMax_of_length_zero h3)
          (checkSumParamMax_append (checkSumParamMax_of_length_zero h4)
            (checkSumParamMax_of_length_zero h5))))
  exact sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b3_n_le hsol)
    (by decide) hchkPos

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 4` satisfies
`l ≤ 2`, `m ≤ 3`, and `n ≤ 3`. -/
theorem decimal_sum_param_max_four {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 4 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 3 ∧ n ≤ 3 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b4_n_le hsol) (by decide)
    (checkSumParamMax_of_two_slices (a := 15) (c := 10) (by decide) (by decide))

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 5` satisfies
`l ≤ 2`, `m ≤ 3`, and `n ≤ 3`. -/
theorem decimal_sum_param_max_five {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 5 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 3 ∧ n ≤ 3 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b5_n_le hsol)
    (by decide) (by decide)

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 6` satisfies
`l ≤ 1`, `m ≤ 2`, and `n ≤ 1`. -/
theorem decimal_sum_param_max_six {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 6 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 1 ∧ m ≤ 2 ∧ n ≤ 1 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b6_n_le hsol) (by decide)
    (checkSumParamMax_of_two_slices (a := 10) (c := 9) (by decide) (by decide))

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 7` satisfies
`l ≤ 2`, `m ≤ 2`, and `n ≤ 1`. -/
theorem decimal_sum_param_max_seven {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 7 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 2 ∧ n ≤ 1 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b7_n_le hsol) (by decide)
    (checkSumParamMax_of_three_slices (a := 16) (c := 16) (d := 15)
      (by decide) (by decide) (by decide))

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 8` satisfies
`l ≤ 2`, `m ≤ 3`, and `n ≤ 2`. -/
theorem decimal_sum_param_max_eight {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 8 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 3 ∧ n ≤ 2 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b8_n_le hsol) (by decide)
    (checkSumParamMax_of_two_slices (a := 8) (c := 8) (by decide) (by decide))

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 9` satisfies
`l ≤ 1`, `m ≤ 2`, and `n ≤ 1`. -/
theorem decimal_sum_param_max_nine {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 9 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 1 ∧ m ≤ 2 ∧ n ≤ 1 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b9_n_le hsol) (by decide)
    (checkSumParamMax_of_three_slices (a := 14) (c := 14) (d := 13)
      (by decide) (by decide) (by decide))

/-- Every non-exceptional ordered (`l ≤ m`) decimal sum solution in base `b = 10` satisfies
`l ≤ 1`, `m ≤ 2`, and `n ≤ 1`. -/
theorem decimal_sum_param_max_ten {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 10 10 s₁ s₂ d₁ d₂ l m n)
    (hnotex : ¬ IsProp12OrderedException 10 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 1 ∧ m ≤ 2 ∧ n ≤ 1 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b10_n_le_one hlm hsol hnotex)
    (by decide) (by decide)

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 11` satisfies
`l ≤ 2`, `m ≤ 3`, and `n ≤ 1`. -/
theorem decimal_sum_param_max_eleven {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 11 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 3 ∧ n ≤ 1 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b11_n_le hsol) (by decide)
    (checkSumParamMax_of_three_slices (a := 13) (c := 13) (d := 13)
      (by decide) (by decide) (by decide))

/-- Every ordered (`l ≤ m`) decimal sum solution in base `b = 12` satisfies
`l ≤ 2`, `m ≤ 3`, and `n ≤ 1`. -/
theorem decimal_sum_param_max_twelve {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hlm : l ≤ m)
    (hsol : IsSumRepdigitSolution 12 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 3 ∧ n ≤ 1 :=
  sum_param_max_of_mem_slice (by omega) hlm hsol (decimal_sum_b12_n_le hsol) (by decide)
    (checkSumParamMax_of_two_slices (a := 8) (c := 8) (by decide) (by decide))

/-! ### Headline decimal sum Theorem 13 (`2 ≤ b ≤ 12`, `n ≥ 1`, `l ≤ m`) -/

/-- Set of all ordered (`l ≤ m`) decimal sum-of-two-repdigits solutions
`(b, s₁, s₂, d₁, d₂, l, m, n)` with `2 ≤ b ≤ 12`, `b ≠ 10`, and `n ≥ 1`. -/
def decimalSumPosNeTenAllSet : Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {q | 2 ≤ q.1 ∧ q.1 ≤ 12 ∧ q.1 ≠ 10 ∧ 1 ≤ q.2.2.2.2.2.2.2 ∧
    q.2.2.2.2.2.1 ≤ q.2.2.2.2.2.2.1 ∧
    IsSumRepdigitSolution q.1 10 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2}

@[grind =] theorem mem_decimalSumPosNeTenAllSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (b, s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumPosNeTenAllSet ↔
      2 ≤ b ∧ b ≤ 12 ∧ b ≠ 10 ∧ 1 ≤ n ∧ l ≤ m ∧
      IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

/-- Set of all ordered (`l ≤ m`) decimal sum-of-two-repdigits solutions
`(b, s₁, s₂, d₁, d₂, l, m, n)` with `2 ≤ b ≤ 12` and `n ≥ 1` outside `IsProp12OrderedException`. -/
def decimalSumPosNonExAllSet : Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {q | 2 ≤ q.1 ∧ q.1 ≤ 12 ∧ 1 ≤ q.2.2.2.2.2.2.2 ∧
    q.2.2.2.2.2.1 ≤ q.2.2.2.2.2.2.1 ∧
    IsSumRepdigitSolution q.1 10 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 ∧
    ¬ IsProp12OrderedException q.1 10 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2}

@[grind =] theorem mem_decimalSumPosNonExAllSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (b, s₁, s₂, d₁, d₂, l, m, n) ∈ decimalSumPosNonExAllSet ↔
      2 ≤ b ∧ b ≤ 12 ∧ 1 ≤ n ∧ l ≤ m ∧
      IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n ∧
      ¬ IsProp12OrderedException b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

private def fiberSumPos (b : ℕ) : Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun t ↦ (b, t)) '' decimalSumPosSet b

private def fiberSumPosNonEx (b : ℕ) : Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun t ↦ (b, t)) '' decimalSumPosNonExSet b

private lemma finite_and_ncard_fiberSumPos {b k : ℕ}
    (h : (decimalSumPosSet b).Finite ∧ (decimalSumPosSet b).ncard = k) :
    (fiberSumPos b).Finite ∧ (fiberSumPos b).ncard = k := by
  have hinj : Function.Injective (fun t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ ↦ (b, t)) :=
    fun _ _ heq ↦ (Prod.mk.inj heq).2
  exact ⟨h.1.image _, by rw [fiberSumPos, Set.ncard_image_of_injective _ hinj, h.2]⟩

private lemma finite_and_ncard_fiberSumPosNonEx {b k : ℕ}
    (h : (decimalSumPosNonExSet b).Finite ∧ (decimalSumPosNonExSet b).ncard = k) :
    (fiberSumPosNonEx b).Finite ∧ (fiberSumPosNonEx b).ncard = k := by
  have hinj : Function.Injective (fun t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ ↦ (b, t)) :=
    fun _ _ heq ↦ (Prod.mk.inj heq).2
  exact ⟨h.1.image _, by rw [fiberSumPosNonEx, Set.ncard_image_of_injective _ hinj, h.2]⟩

private lemma disjoint_fiberSumPos {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (fiberSumPos b₁) (fiberSumPos b₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

private lemma decimalSumPosNeTenAllSet_eq_biUnion :
    decimalSumPosNeTenAllSet = ⋃ b ∈ ((Finset.Icc 2 12).erase 10 : Finset ℕ), fiberSumPos b := by
  ext ⟨b, s₁, s₂, d₁, d₂, l, m, n⟩
  simp only [mem_decimalSumPosNeTenAllSet_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_Icc,
    fiberSumPos, Set.mem_image, Prod.mk.injEq, exists_prop]
  constructor
  · rintro ⟨hb2, hb12, hb10, hn1, hlm, hsol⟩
    exact ⟨b, ⟨hb10, hb2, hb12⟩, (s₁, s₂, d₁, d₂, l, m, n),
      mem_decimalSumPosSet_iff.mpr ⟨hn1, hlm, hsol⟩, rfl, rfl⟩
  · rintro ⟨b', ⟨hb10, hb2, hb12⟩, ⟨s₁', s₂', d₁', d₂', l', m', n'⟩, hmem, rfl, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [mem_decimalSumPosSet_iff] at hmem
    exact ⟨hb2, hb12, hb10, hmem.1, hmem.2.1, hmem.2.2⟩

private lemma decimalSumPosNonExAllSet_eq_union :
    decimalSumPosNonExAllSet = decimalSumPosNeTenAllSet ∪ fiberSumPosNonEx 10 := by
  ext ⟨b, s₁, s₂, d₁, d₂, l, m, n⟩
  simp only [mem_decimalSumPosNonExAllSet_iff, Set.mem_union, mem_decimalSumPosNeTenAllSet_iff,
    fiberSumPosNonEx, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hb2, hb12, hn1, hlm, hsol, hnotex⟩
    by_cases hb10 : b = 10
    · subst hb10
      exact Or.inr ⟨(s₁, s₂, d₁, d₂, l, m, n),
        mem_decimalSumPosNonExSet_iff.mpr ⟨hn1, hlm, hsol, hnotex⟩, rfl, rfl⟩
    · exact Or.inl ⟨hb2, hb12, hb10, hn1, hlm, hsol⟩
  · rintro (⟨hb2, hb12, hb10, hn1, hlm, hsol⟩ |
      ⟨⟨s₁', s₂', d₁', d₂', l', m', n'⟩, hmem, hb_eq, heq⟩)
    · exact ⟨hb2, hb12, hn1, hlm, hsol, not_isProp12OrderedException_ten_of_ne hb10⟩
    · subst hb_eq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [mem_decimalSumPosNonExSet_iff] at hmem
      exact ⟨by omega, by omega, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩

private lemma finite_and_ncard_biUnion_finset {f : ℕ → Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (s : Finset ℕ) (hdisj : Pairwise fun a b ↦ Disjoint (f a) (f b))
    (hfin : ∀ b ∈ s, (f b).Finite) :
    (⋃ b ∈ s, f b).Finite ∧ (⋃ b ∈ s, f b).ncard = ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : ∀ b ∈ s, (f b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    obtain ⟨hU_fin, hU_card⟩ := ih hfin_s
    have hdisj_as : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion_right]
      intro b
      rw [Set.disjoint_iUnion_right]
      intro hb
      exact hdisj (fun heq ↦ ha (heq ▸ hb))
    have hEq : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by simp
    rw [hEq, Finset.sum_insert ha]
    exact ⟨hfin_a.union hU_fin, by rw [Set.ncard_union_eq hdisj_as hfin_a hU_fin, hU_card]⟩

/-- **Headline decimal sum classification (`2 ≤ b ≤ 12`, `n ≥ 1`, `l ≤ m`, Theorem 13)**: there
are `163` ordered solutions with `2 ≤ b ≤ 12`, `b ≠ 10`, and `n ≥ 1`, and exactly `164`
non-exceptional ordered solutions over `2 ≤ b ≤ 12` with `n ≥ 1` (adding the unique `b = 10`
solution `(-1, 1, 3, 8, 1, 2, 1)` outside `IsProp12OrderedException`), together with the four
displayed base-`2` representations. -/
theorem decimal_sum_thm35 :
    decimalSumPosNeTenAllSet.Finite ∧ decimalSumPosNeTenAllSet.ncard = 163 ∧
    decimalSumPosNonExAllSet.Finite ∧ decimalSumPosNonExAllSet.ncard = 164 ∧
    IsSumRepdigitSolution 2 10 (-1) (-1) 3 2 2 3 8 ∧
    IsSumRepdigitSolution 2 10 (-1) 1 9 8 1 1 4 ∧
    IsSumRepdigitSolution 2 10 1 1 9 8 1 2 5 ∧
    IsSumRepdigitSolution 2 10 1 (-1) 1 2 1 2 3 := by
  have h2 := finite_and_ncard_fiberSumPos (b := 2) finite_and_ncard_decimalSumPosSet_two
  have h3 := finite_and_ncard_fiberSumPos (b := 3) finite_and_ncard_decimalSumPosSet_three
  have h4 := finite_and_ncard_fiberSumPos (b := 4) finite_and_ncard_decimalSumPosSet_four
  have h5 := finite_and_ncard_fiberSumPos (b := 5) finite_and_ncard_decimalSumPosSet_five
  have h6 := finite_and_ncard_fiberSumPos (b := 6) finite_and_ncard_decimalSumPosSet_six
  have h7 := finite_and_ncard_fiberSumPos (b := 7) finite_and_ncard_decimalSumPosSet_seven
  have h8 := finite_and_ncard_fiberSumPos (b := 8) finite_and_ncard_decimalSumPosSet_eight
  have h9 := finite_and_ncard_fiberSumPos (b := 9) finite_and_ncard_decimalSumPosSet_nine
  have h10 := finite_and_ncard_fiberSumPosNonEx (b := 10) finite_and_ncard_decimalSumPosNonExSet_ten
  have h11 := finite_and_ncard_fiberSumPos (b := 11) finite_and_ncard_decimalSumPosSet_eleven
  have h12 := finite_and_ncard_fiberSumPos (b := 12) finite_and_ncard_decimalSumPosSet_twelve
  have hfin_all : ∀ b ∈ ((Finset.Icc 2 12).erase 10 : Finset ℕ), (fiberSumPos b).Finite := by
    intro b hb
    rw [Finset.mem_erase, Finset.mem_Icc] at hb
    rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
        b = 8 ∨ b = 9 ∨ b = 11 ∨ b = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact h5.1
    · exact h6.1
    · exact h7.1
    · exact h8.1
    · exact h9.1
    · exact h11.1
    · exact h12.1
  obtain ⟨hU_fin, hU_card⟩ := finite_and_ncard_biUnion_finset ((Finset.Icc 2 12).erase 10)
    (fun _ _ hne ↦ disjoint_fiberSumPos hne) hfin_all
  have hIcc : ((Finset.Icc 2 12).erase 10 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8, 9, 11, 12} := by
    decide
  have hsum : ∑ b ∈ ((Finset.Icc 2 12).erase 10 : Finset ℕ), (fiberSumPos b).ncard = 163 := by
    rw [hIcc]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h11.2, h12.2]
    norm_num
  have hne10_fin : decimalSumPosNeTenAllSet.Finite := by
    rw [decimalSumPosNeTenAllSet_eq_biUnion]; exact hU_fin
  have hne10_card : decimalSumPosNeTenAllSet.ncard = 163 := by
    rw [decimalSumPosNeTenAllSet_eq_biUnion, hU_card, hsum]
  have hdisj10 : Disjoint decimalSumPosNeTenAllSet (fiberSumPosNonEx 10) := by
    rw [Set.disjoint_left]
    rintro ⟨b, s₁, s₂, d₁, d₂, l, m, n⟩ hne ⟨t, _, heq⟩
    have hb10 : b = 10 := (Prod.mk.inj heq).1.symm
    exact (mem_decimalSumPosNeTenAllSet_iff.mp hne).2.2.1 hb10
  have hnonex_fin : decimalSumPosNonExAllSet.Finite := by
    rw [decimalSumPosNonExAllSet_eq_union]; exact hne10_fin.union h10.1
  have hnonex_card : decimalSumPosNonExAllSet.ncard = 164 := by
    rw [decimalSumPosNonExAllSet_eq_union, Set.ncard_union_eq hdisj10 hne10_fin h10.1,
      hne10_card, h10.2]
  exact ⟨hne10_fin, hne10_card, hnonex_fin, hnonex_card,
    isSumRepdigitSolution_thm35_ex1, isSumRepdigitSolution_thm35_ex2,
    isSumRepdigitSolution_thm35_ex3, isSumRepdigitSolution_thm35_ex4⟩

end Papers.arxiv_2507_12906

end
