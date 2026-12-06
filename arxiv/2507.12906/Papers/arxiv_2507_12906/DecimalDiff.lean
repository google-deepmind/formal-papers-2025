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
import Papers.arxiv_2507_12906.Diff
import Papers.arxiv_2507_12906.Preliminaries

/-!
# Decimal Difference of Two Repdigits for $2 \le b \le 12$

This module formalizes Subsection 4.1 (*Application for the $g = 10$ and $2 \le b \le 12$*, lines
1174–1272) and Theorem 19 (lines 1274–1282) of Kouèssi Norbert Adédji, Marija Bliznac Trebješanin,
and Jelena Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two
$g$-Repdigits* (`arXiv:2507.12906v2`, `main.tex`).

Combining the general difference bounds (`Diff.diff_bounds`, via Matveev's lower bound in
`Preliminaries`) with the Step-1 decimal Baker–Davenport reduction (`DecimalStep1`), the $p$-adic
Step-2 logarithm reductions (`DecimalStep2P3`, `DecimalStep2P7`, `DecimalStep2P11`), and the
elementary modular bounds and finite-range enumeration engine (`DecimalElementary`), we obtain:

- explicit numerical bounds on $n$, $l$, $m$ and the Step-1 gap bound $l - m \le 39$ for
  $b \in \{3, 7, 9, 11\}$;
- Step-2 exponent upper bounds $n \le 79, 47, 39, 39$ for $b = 3, 7, 9, 11$;
- exact positive-exponent ($n \ge 1$) solution counts for $b \in \{3, 7, 9, 11\}$ ($29, 7, 5, 9$);
- exact zero-exponent ($n = 0$, strictly positive Thabit/Williams value) solution counts $N_0$ for
  all $2 \le b \le 12$ ($22, 27, 24, 20, 16, 12, 9, 13, 5, 18, 4$) together with the exact
  parameter maxima $(l, m, n)$ for every base $2 \le b \le 12$;
- the headline Theorem 19 count of exactly $160$ decimal difference solutions with $n \ge 1$ across
  $2 \le b \le 12$, together with the four displayed base-$2$ representations.

## Main declarations

- **Numerical bounds and Step-1/Step-2 reduction for $b \in \{3, 7, 9, 11\}$**:
  `Papers.arxiv_2507_12906.decimal_diff_b_bounds`,
  `Papers.arxiv_2507_12906.decimal_diff_gap_le_39`,
  `Papers.arxiv_2507_12906.decimal_diff_b3_n_le`,
  `Papers.arxiv_2507_12906.decimal_diff_b7_n_le`,
  `Papers.arxiv_2507_12906.decimal_diff_b9_n_le`,
  `Papers.arxiv_2507_12906.decimal_diff_b11_n_le`.
- **Exact positive-exponent counts for $b \in \{3, 7, 9, 11\}$**:
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffPosSet_three`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffPosSet_seven`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffPosSet_nine`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffPosSet_eleven`.
- **Zero-exponent positive-value solution counts and parameter maxima ($2 \le b \le 12$)**:
  `Papers.arxiv_2507_12906.decimalDiffZeroPosSet`,
  `Papers.arxiv_2507_12906.mem_decimalDiffZeroPosSet_iff`,
  `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffZeroPosSet_*` (`two`..`twelve`),
  `Papers.arxiv_2507_12906.decimal_diff_param_max_*` (`two`..`twelve`).
- **Headline decimal difference theorem (Theorem 19)**:
  `Papers.arxiv_2507_12906.decimalDiffPosAllSet`,
  `Papers.arxiv_2507_12906.mem_decimalDiffPosAllSet_iff`,
  `Papers.arxiv_2507_12906.decimal_diff_thm46`.

## Source correspondence

- `main.tex` (Subsection 4.1, lines 1174–1282):
  - Step-1 linear form $\Gamma_3$ and gap bound $l - m \le 39$ (`\label{dp}`, lines 1178–1225):
    `Papers.arxiv_2507_12906.decimal_diff_b_bounds`,
    `Papers.arxiv_2507_12906.decimal_diff_gap_le_39`.
  - Step-2 reduction for $b \in \{3, 7, 9, 11\}$ (`\label{ineq:diff_final_app}`, lines 1237–1246):
    `Papers.arxiv_2507_12906.decimal_diff_b3_n_le`,
    `Papers.arxiv_2507_12906.decimal_diff_b7_n_le`,
    `Papers.arxiv_2507_12906.decimal_diff_b9_n_le`,
    `Papers.arxiv_2507_12906.decimal_diff_b11_n_le`.
  - Solution counts $N_0$, $N$, and parameter maxima table (Table 5, lines 1248–1272):
    `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffPosSet_{three,seven,nine,eleven}`,
    `Papers.arxiv_2507_12906.decimalDiffZeroPosSet`,
    `Papers.arxiv_2507_12906.finite_and_ncard_decimalDiffZeroPosSet_*` (`two`..`twelve`),
    `Papers.arxiv_2507_12906.decimal_diff_param_max_*` (`two`..`twelve`).
  - Theorem 19 (lines 1274–1282):
    `Papers.arxiv_2507_12906.decimalDiffPosAllSet`,
    `Papers.arxiv_2507_12906.decimal_diff_thm46`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Step 1 & Step 2 reduction for $b \in \{3, 7, 9, 11\}$ and $g = 10$ -/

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

private lemma diff_bounds_num_aux {l m n : ℕ} {lg lb lM C_l C_n : ℝ}
    (hml : m ≤ l) (hlg_nn : 0 ≤ lg) (hlb_nn : 0 ≤ lb) (hlM_nn : 0 ≤ lM)
    (hlg_le : lg < 2.303)
    {ub ubM : ℝ} (hlb_le : lb < ub) (hlM_le : lM < ubM)
    (hl_lt : (l : ℝ) < 2.85e29 * lg ^ 2 * lb ^ 3 * lM ^ 2)
    (hn_lt : (n : ℝ) < 2.19e29 * lg ^ 3 * lb ^ 2 * lM ^ 2)
    (hCl : 2.85e29 * 2.303 ^ 2 * ub ^ 3 * ubM ^ 2 ≤ C_l)
    (hCn : 2.19e29 * 2.303 ^ 3 * ub ^ 2 * ubM ^ 2 ≤ C_n) :
    m ≤ l ∧ (l : ℝ) < C_l ∧ (n : ℝ) < C_n := by
  have hlg2 : lg ^ 2 ≤ 2.303 ^ 2 := pow_le_pow_left₀ hlg_nn hlg_le.le 2
  have hlg3 : lg ^ 3 ≤ 2.303 ^ 3 := pow_le_pow_left₀ hlg_nn hlg_le.le 3
  have hlb2 : lb ^ 2 ≤ ub ^ 2 := pow_le_pow_left₀ hlb_nn hlb_le.le 2
  have hlb3 : lb ^ 3 ≤ ub ^ 3 := pow_le_pow_left₀ hlb_nn hlb_le.le 3
  have hlM2 : lM ^ 2 ≤ ubM ^ 2 := pow_le_pow_left₀ hlM_nn hlM_le.le 2
  have hub_nn : 0 ≤ ub := le_trans hlb_nn hlb_le.le
  have hubM_nn : 0 ≤ ubM := le_trans hlM_nn hlM_le.le
  have hl_ub : 2.85e29 * lg ^ 2 * lb ^ 3 * lM ^ 2 ≤
      2.85e29 * 2.303 ^ 2 * ub ^ 3 * ubM ^ 2 := by
    have h1 : lg ^ 2 * lb ^ 3 ≤ 2.303 ^ 2 * ub ^ 3 :=
      mul_le_mul hlg2 hlb3 (by positivity) (by positivity)
    have h2 : (lg ^ 2 * lb ^ 3) * lM ^ 2 ≤ (2.303 ^ 2 * ub ^ 3) * ubM ^ 2 :=
      mul_le_mul h1 hlM2 (by positivity) (by positivity)
    nlinarith only [h2]
  have hn_ub : 2.19e29 * lg ^ 3 * lb ^ 2 * lM ^ 2 ≤
      2.19e29 * 2.303 ^ 3 * ub ^ 2 * ubM ^ 2 := by
    have h1 : lg ^ 3 * lb ^ 2 ≤ 2.303 ^ 3 * ub ^ 2 :=
      mul_le_mul hlg3 hlb2 (by positivity) (by positivity)
    have h2 : (lg ^ 3 * lb ^ 2) * lM ^ 2 ≤ (2.303 ^ 3 * ub ^ 2) * ubM ^ 2 :=
      mul_le_mul h1 hlM2 (by positivity) (by positivity)
    nlinarith only [h2]
  exact ⟨hml, by linarith, by linarith⟩

/-- Explicit numerical bounds from `diff_bounds` for $b \in \{3, 7, 9, 11\}$ and $g = 10$:
$n \le 10^{32}$ in all four cases, $m \le l < 10^{32}$ for $b \in \{3, 7, 9\}$, and
$m \le l < 15 \cdot 10^{31}$ for $b = 11$. -/
theorem decimal_diff_b_bounds {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11)
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) :
    m ≤ l ∧ n ≤ 10 ^ 32 ∧
      (b = 11 → l < 15 * 10 ^ 31) ∧ (b ≠ 11 → l < 10 ^ 32) := by
  have hpos : 0 < thabitWilliamsVal b n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]
    rcases hb with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨hml, hl_lt, hn_lt⟩ := diff_bounds hsol hpos
  have hlg_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  rcases hb with rfl | rfl | rfl | rfl
  · push_cast at hl_lt hn_lt
    rw [max_eq_right (by norm_num : (3 : ℝ) ≤ 10)] at hl_lt hn_lt
    obtain ⟨_, hl_r, hn_r⟩ := diff_bounds_num_aux (C_l := ((10 ^ 32 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hml hlg_nn (Real.log_nonneg (by norm_num)) hlg_nn
      log_ten_lt_2303 log_three_lt_11 log_ten_lt_2303 hl_lt hn_lt (by norm_num) (by norm_num)
    exact ⟨hml, le_of_lt (Nat.cast_lt.mp hn_r), fun h ↦ absurd h (by omega),
      fun _ ↦ Nat.cast_lt.mp hl_r⟩
  · push_cast at hl_lt hn_lt
    rw [max_eq_right (by norm_num : (7 : ℝ) ≤ 10)] at hl_lt hn_lt
    obtain ⟨_, hl_r, hn_r⟩ := diff_bounds_num_aux (C_l := ((10 ^ 32 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hml hlg_nn (Real.log_nonneg (by norm_num)) hlg_nn
      log_ten_lt_2303 log_seven_lt_1946 log_ten_lt_2303 hl_lt hn_lt (by norm_num) (by norm_num)
    exact ⟨hml, le_of_lt (Nat.cast_lt.mp hn_r), fun h ↦ absurd h (by omega),
      fun _ ↦ Nat.cast_lt.mp hl_r⟩
  · push_cast at hl_lt hn_lt
    rw [max_eq_right (by norm_num : (9 : ℝ) ≤ 10)] at hl_lt hn_lt
    obtain ⟨_, hl_r, hn_r⟩ := diff_bounds_num_aux (C_l := ((10 ^ 32 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hml hlg_nn (Real.log_nonneg (by norm_num)) hlg_nn
      log_ten_lt_2303 log_nine_lt_22 log_ten_lt_2303 hl_lt hn_lt (by norm_num) (by norm_num)
    exact ⟨hml, le_of_lt (Nat.cast_lt.mp hn_r), fun h ↦ absurd h (by omega),
      fun _ ↦ Nat.cast_lt.mp hl_r⟩
  · push_cast at hl_lt hn_lt
    rw [max_eq_left (by norm_num : (10 : ℝ) ≤ 11)] at hl_lt hn_lt
    obtain ⟨_, hl_r, hn_r⟩ := diff_bounds_num_aux (C_l := ((15 * 10 ^ 31 : ℕ) : ℝ))
      (C_n := ((10 ^ 32 : ℕ) : ℝ)) hml hlg_nn (Real.log_nonneg (by norm_num))
      (Real.log_nonneg (by norm_num)) log_ten_lt_2303 log_eleven_lt_2398 log_eleven_lt_2398
      hl_lt hn_lt (by norm_num) (by norm_num)
    exact ⟨hml, le_of_lt (Nat.cast_lt.mp hn_r), fun _ ↦ Nat.cast_lt.mp hl_r,
      fun h ↦ absurd rfl h⟩

/-- **Step-1 gap bound** for decimal difference-of-two-repdigits solutions in bases
$b \in \{3, 7, 9, 11\}$: every solution satisfies $l - m \le 39$. -/
theorem decimal_diff_gap_le_39 {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hb : b = 3 ∨ b = 7 ∨ b = 9 ∨ b = 11)
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) : l - m ≤ 39 := by
  by_cases hgap : l - m ≤ 2
  · omega
  push Not at hgap
  obtain ⟨hml, hn_le, _, _⟩ := decimal_diff_b_bounds hb hsol
  have hΛ_lt := abs_diffLambda₃_lt hsol
  have hΛ_ne := diffLambda₃_ne_zero hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, _, hd₁, hd₁', _, _, _, _, _⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbs_pos : (0 : ℝ) < (b : ℝ) + s₁ := by
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    rcases isSign_iff.mp hs₁ with rfl | rfl <;> (push_cast; linarith)
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have h10l_pos : (0 : ℝ) < (10 : ℝ) ^ l := by positivity
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  set Γ₃ : ℝ := (n : ℝ) * Real.log b - (l : ℝ) * Real.log 10 +
    Real.log (9 * ((b : ℝ) + s₁) / (d₁ : ℝ))
  have hexp_eq : Real.exp Γ₃ - 1 = diffLambda₃ b 10 s₁ d₁ l n := by
    rw [diffLambda₃_def]
    have hexp : Real.exp Γ₃ =
        ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((10 : ℝ) - 1) / ((d₁ : ℝ) * (10 : ℝ) ^ l) := by
      have harg_pos : 0 < 9 * ((b : ℝ) + s₁) / (d₁ : ℝ) := by positivity
      simp only [Γ₃, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hb_pos,
        Real.exp_log (by norm_num : (0 : ℝ) < 10), Real.exp_log harg_pos]
      field_simp [h10l_pos.ne', hd₁_pos.ne']
      ring
    rw [hexp]; push_cast; rfl
  have hΓ_ne : Γ₃ ≠ 0 := by
    intro h0
    apply hΛ_ne
    rw [← hexp_eq, h0, Real.exp_zero, sub_self]
  have hpow_zcast : (10 : ℝ) ^ ((l : ℤ) - (m : ℤ) - 2) = (10 : ℝ) ^ (l - m - 2) := by
    rw [← zpow_natCast]
    congr 1
    omega
  rw [← hexp_eq, Nat.cast_ofNat, hpow_zcast] at hΛ_lt
  have hδ_le : 1 / (10 : ℝ) ^ (l - m - 2) ≤ 1 / 2 := by
    have h10_ge : (10 : ℝ) ≤ (10 : ℝ) ^ (l - m - 2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega : 1 ≤ l - m - 2)
    have h2_le : (2 : ℝ) ≤ (10 : ℝ) ^ (l - m - 2) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h2_le
  have hΓ_lt := abs_lt_two_mul_of_abs_exp_sub_one_lt hδ_le hΛ_lt
  have hpow_split : (10 : ℝ) ^ (l - m) = (10 : ℝ) ^ (l - m - 2) * 100 := by
    have hsplit : l - m = (l - m - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have h200 : 2 * (1 / (10 : ℝ) ^ (l - m - 2)) = 200 / (10 : ℝ) ^ (l - m) := by
    rw [hpow_split]; field_simp; norm_num
  rw [h200] at hΓ_lt
  set L : ℝ := (n : ℝ) * (Real.log b / Real.log 10) - (l : ℝ) +
    Real.log (9 * ((b : ℝ) + s₁) / (d₁ : ℝ)) / Real.log 10
  have hL_eq : L = Γ₃ / Real.log 10 := by
    dsimp only [L, Γ₃]; field_simp [hlog10_pos.ne']
  have habs_L : |L| = |Γ₃| / Real.log 10 := by
    rw [hL_eq, abs_div, abs_of_pos hlog10_pos]
  have hL_pos : 0 < |L| := by
    rw [habs_L]; exact div_pos (abs_pos.mpr hΓ_ne) hlog10_pos
  have hL_lt : |L| < (200 / Real.log 10) / (10 : ℝ) ^ (l - m) := by
    rw [habs_L, show (200 / Real.log 10) / (10 : ℝ) ^ (l - m) =
      (200 / (10 : ℝ) ^ (l - m)) / Real.log 10 by ring]
    exact div_lt_div_of_pos_right hΓ_lt hlog10_pos
  exact step1_decimal_gap_le hb hs₁ hd₁ (by omega) hn_le hL_pos hL_lt

/-- Every decimal difference-of-two-repdigits solution in base `b = 3` satisfies `n ≤ 79`. -/
theorem decimal_diff_b3_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 3 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 79 := by
  obtain ⟨hml, _, _, hl⟩ := decimal_diff_b_bounds (Or.inl rfl) hsol
  exact decimal_diff_b3_n_le_of_gap hsol hml (decimal_diff_gap_le_39 (Or.inl rfl) hsol)
    (lt_of_le_of_lt hml (hl (by omega)))

/-- Every decimal difference-of-two-repdigits solution in base `b = 7` satisfies `n ≤ 47`. -/
theorem decimal_diff_b7_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 7 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 47 := by
  obtain ⟨hml, _, _, hl⟩ := decimal_diff_b_bounds (Or.inr (Or.inl rfl)) hsol
  exact decimal_diff_b7_n_le_of_gap hsol hml
    (decimal_diff_gap_le_39 (Or.inr (Or.inl rfl)) hsol) (lt_of_le_of_lt hml (hl (by omega)))

/-- Every decimal difference-of-two-repdigits solution in base `b = 9` satisfies `n ≤ 39`. -/
theorem decimal_diff_b9_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 9 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 39 := by
  obtain ⟨hml, _, _, hl⟩ := decimal_diff_b_bounds (Or.inr (Or.inr (Or.inl rfl))) hsol
  exact decimal_diff_b9_n_le_of_gap hsol hml
    (decimal_diff_gap_le_39 (Or.inr (Or.inr (Or.inl rfl))) hsol)
    (lt_of_le_of_lt hml (hl (by omega)))

/-- Every decimal difference-of-two-repdigits solution in base `b = 11` satisfies `n ≤ 39`. -/
theorem decimal_diff_b11_n_le {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 11 10 s₁ s₂ d₁ d₂ l m n) : n ≤ 39 := by
  obtain ⟨hml, _, hl, _⟩ := decimal_diff_b_bounds (Or.inr (Or.inr (Or.inr rfl))) hsol
  exact decimal_diff_b11_n_le_of_gap hsol hml
    (decimal_diff_gap_le_39 (Or.inr (Or.inr (Or.inr rfl))) hsol)
    (lt_of_le_of_lt hml (hl rfl))

/-! ### Exact positive-exponent ($n \ge 1$) solution counts for $b \in \{3, 7, 9, 11\}$ -/

private lemma diff_count_of_bound_local {b nMax k : ℕ} (hb : 2 ≤ b)
    (hbound : ∀ {s₁ s₂ d₁ d₂ l m n}, IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n → n ≤ nMax)
    (hlen : (diffSolutionsPosRange b nMax).length = k) :
    (decimalDiffPosSet b).Finite ∧ (decimalDiffPosSet b).ncard = k :=
  have h := finite_and_ncard_decimalDiffPosSet_of_bound hb (fun _ _ _ _ _ _ _ _ hs ↦ hbound hs)
  ⟨h.1, h.2.trans hlen⟩

private lemma diff_tail_b3 : (diffSolutionsSlice 3 17 63).length = 0 := by
  have h2 : (diffSolutionsSlice 3 17 16).length = 0 := by decide
  have h3 : (diffSolutionsSlice 3 33 16).length = 0 := by decide
  have h4 : (diffSolutionsSlice 3 49 16).length = 0 := by decide
  have h5 : (diffSolutionsSlice 3 65 15).length = 0 := by decide
  rw [show (63 : ℕ) = 16 + (16 + (16 + 15)) from rfl, diffSolutionsSlice_length_add,
    diffSolutionsSlice_length_add, diffSolutionsSlice_length_add]
  simp only [Nat.reduceAdd]; omega

private lemma diff_tail_b7 : (diffSolutionsSlice 7 17 31).length = 0 := by
  have h2 : (diffSolutionsSlice 7 17 16).length = 0 := by decide
  have h3 : (diffSolutionsSlice 7 33 15).length = 0 := by decide
  rw [show (31 : ℕ) = 16 + 15 from rfl, diffSolutionsSlice_length_add]
  simp only [Nat.reduceAdd]; omega

private lemma diff_tail_b9 : (diffSolutionsSlice 9 14 26).length = 0 := by
  have h2 : (diffSolutionsSlice 9 14 13).length = 0 := by decide
  have h3 : (diffSolutionsSlice 9 27 13).length = 0 := by decide
  rw [show (26 : ℕ) = 13 + 13 from rfl, diffSolutionsSlice_length_add]
  simp only [Nat.reduceAdd]; omega

private lemma diff_tail_b11 : (diffSolutionsSlice 11 14 26).length = 0 := by
  have h2 : (diffSolutionsSlice 11 14 13).length = 0 := by decide
  have h3 : (diffSolutionsSlice 11 27 13).length = 0 := by decide
  rw [show (26 : ℕ) = 13 + 13 from rfl, diffSolutionsSlice_length_add]
  simp only [Nat.reduceAdd]; omega

/-- There are `29` decimal difference solutions in base `b = 3` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_three :
    (decimalDiffPosSet 3).Finite ∧ (decimalDiffPosSet 3).ncard = 29 :=
  diff_count_of_bound_local (by omega) decimal_diff_b3_n_le <| by
    have h1 : (diffSolutionsSlice 3 1 16).length = 29 := by decide
    rw [diffSolutionsPosRange_def, show (79 : ℕ) = 16 + 63 from rfl,
      diffSolutionsSlice_length_add, diff_tail_b3, h1]

/-- There are `7` decimal difference solutions in base `b = 7` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_seven :
    (decimalDiffPosSet 7).Finite ∧ (decimalDiffPosSet 7).ncard = 7 :=
  diff_count_of_bound_local (by omega) decimal_diff_b7_n_le <| by
    have h1 : (diffSolutionsSlice 7 1 16).length = 7 := by decide
    rw [diffSolutionsPosRange_def, show (47 : ℕ) = 16 + 31 from rfl,
      diffSolutionsSlice_length_add, diff_tail_b7, h1]

/-- There are `5` decimal difference solutions in base `b = 9` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_nine :
    (decimalDiffPosSet 9).Finite ∧ (decimalDiffPosSet 9).ncard = 5 :=
  diff_count_of_bound_local (by omega) decimal_diff_b9_n_le <| by
    have h1 : (diffSolutionsSlice 9 1 13).length = 5 := by decide
    rw [diffSolutionsPosRange_def, show (39 : ℕ) = 13 + 26 from rfl,
      diffSolutionsSlice_length_add, diff_tail_b9, h1]

/-- There are `9` decimal difference solutions in base `b = 11` with `n ≥ 1`. -/
theorem finite_and_ncard_decimalDiffPosSet_eleven :
    (decimalDiffPosSet 11).Finite ∧ (decimalDiffPosSet 11).ncard = 9 :=
  diff_count_of_bound_local (by omega) decimal_diff_b11_n_le <| by
    have h1 : (diffSolutionsSlice 11 1 13).length = 9 := by decide
    rw [diffSolutionsPosRange_def, show (39 : ℕ) = 13 + 26 from rfl,
      diffSolutionsSlice_length_add, diff_tail_b11, h1]

/-! ### Zero-exponent positive-value counts ($N_0$) and parameter maxima ($2 \le b \le 12$) -/

/-- Set of all decimal difference-of-two-repdigits solutions in base `b` with `n = 0` and strictly
positive Thabit/Williams value `0 < thabitWilliamsVal b 0 s₁ s₂`. -/
def decimalDiffZeroPosSet (b : ℕ) : Set (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | t.2.2.2.2.2.2 = 0 ∧ 0 < thabitWilliamsVal b 0 t.1 t.2.1 ∧
    IsDiffRepdigitSolution b 10 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
      t.2.2.2.2.2.2}

@[grind =] theorem mem_decimalDiffZeroPosSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (s₁, s₂, d₁, d₂, l, m, n) ∈ decimalDiffZeroPosSet b ↔
      n = 0 ∧ 0 < thabitWilliamsVal b 0 s₁ s₂ ∧ IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n :=
  Iff.rfl

private lemma finite_and_ncard_decimalDiffZeroPosSet_of_length {b k : ℕ} (hb : 2 ≤ b)
    (hlen : (diffSolutionsAt b 0).length = k) :
    (decimalDiffZeroPosSet b).Finite ∧ (decimalDiffZeroPosSet b).ncard = k := by
  classical
  have hset : decimalDiffZeroPosSet b = ((diffSolutionsAt b 0).toFinset : Set _) := by
    ext ⟨s₁, s₂, d₁, d₂, l, m, n⟩
    simp only [mem_decimalDiffZeroPosSet_iff, Finset.mem_coe, List.mem_toFinset,
      mem_diffSolutionsAt_iff hb]
    constructor
    · rintro ⟨rfl, hpos, hsol⟩; exact ⟨rfl, hpos, hsol⟩
    · rintro ⟨rfl, hpos, hsol⟩; exact ⟨rfl, hpos, hsol⟩
  rw [hset]
  exact ⟨(diffSolutionsAt b 0).toFinset.finite_toSet, by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_diffSolutionsAt b 0), hlen]⟩

/-- There are `22` positive-value decimal difference solutions in base `b = 2` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_two :
    (decimalDiffZeroPosSet 2).Finite ∧ (decimalDiffZeroPosSet 2).ncard = 22 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `27` positive-value decimal difference solutions in base `b = 3` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_three :
    (decimalDiffZeroPosSet 3).Finite ∧ (decimalDiffZeroPosSet 3).ncard = 27 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `24` positive-value decimal difference solutions in base `b = 4` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_four :
    (decimalDiffZeroPosSet 4).Finite ∧ (decimalDiffZeroPosSet 4).ncard = 24 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `20` positive-value decimal difference solutions in base `b = 5` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_five :
    (decimalDiffZeroPosSet 5).Finite ∧ (decimalDiffZeroPosSet 5).ncard = 20 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `16` positive-value decimal difference solutions in base `b = 6` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_six :
    (decimalDiffZeroPosSet 6).Finite ∧ (decimalDiffZeroPosSet 6).ncard = 16 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `12` positive-value decimal difference solutions in base `b = 7` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_seven :
    (decimalDiffZeroPosSet 7).Finite ∧ (decimalDiffZeroPosSet 7).ncard = 12 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `9` positive-value decimal difference solutions in base `b = 8` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_eight :
    (decimalDiffZeroPosSet 8).Finite ∧ (decimalDiffZeroPosSet 8).ncard = 9 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `13` positive-value decimal difference solutions in base `b = 9` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_nine :
    (decimalDiffZeroPosSet 9).Finite ∧ (decimalDiffZeroPosSet 9).ncard = 13 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `5` positive-value decimal difference solutions in base `b = 10` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_ten :
    (decimalDiffZeroPosSet 10).Finite ∧ (decimalDiffZeroPosSet 10).ncard = 5 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `18` positive-value decimal difference solutions in base `b = 11` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_eleven :
    (decimalDiffZeroPosSet 11).Finite ∧ (decimalDiffZeroPosSet 11).ncard = 18 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

/-- There are `4` positive-value decimal difference solutions in base `b = 12` with `n = 0`. -/
theorem finite_and_ncard_decimalDiffZeroPosSet_twelve :
    (decimalDiffZeroPosSet 12).Finite ∧ (decimalDiffZeroPosSet 12).ncard = 4 :=
  finite_and_ncard_decimalDiffZeroPosSet_of_length (by omega) (by decide)

private def checkParamMax (lMax mMax nMax : ℕ) (L : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  L.all fun t ↦ decide (t.2.2.2.2.1 ≤ lMax ∧ t.2.2.2.2.2.1 ≤ mMax ∧ t.2.2.2.2.2.2 ≤ nMax)

private lemma param_max_of_mem_slice {b nMax lMax mMax nLim : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hb : 2 ≤ b)
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂)
    (hn_le : n ≤ nMax)
    (hchk0 : checkParamMax lMax mMax nLim (diffSolutionsAt b 0) = true)
    (hchkPos : checkParamMax lMax mMax nLim (diffSolutionsPosRange b nMax) = true) :
    l ≤ lMax ∧ m ≤ mMax ∧ n ≤ nLim := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hmem : (s₁, s₂, d₁, d₂, l, m, 0) ∈ diffSolutionsAt b 0 :=
      (mem_diffSolutionsAt_iff hb).mpr ⟨rfl, hpos, hsol⟩
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hchk0 _ hmem)
  · have hmem : (s₁, s₂, d₁, d₂, l, m, n) ∈ diffSolutionsPosRange b nMax :=
      (mem_diffSolutionsPosRange_iff hb).mpr ⟨hn1, hn_le, hsol⟩
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hchkPos _ hmem)

private lemma checkParamMax_append {lMax mMax nLim : ℕ}
    {L₁ L₂ : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h1 : checkParamMax lMax mMax nLim L₁ = true)
    (h2 : checkParamMax lMax mMax nLim L₂ = true) :
    checkParamMax lMax mMax nLim (L₁ ++ L₂) = true := by
  simp only [checkParamMax, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private lemma checkParamMax_of_length_zero {lMax mMax nLim : ℕ}
    {L : List (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)} (h : L.length = 0) :
    checkParamMax lMax mMax nLim L = true := by
  rw [List.length_eq_zero_iff.mp h]; rfl

private lemma checkParamMax_of_two_slices {b a c lMax mMax nLim : ℕ}
    (h1 : checkParamMax lMax mMax nLim (diffSolutionsSlice b 1 a) = true)
    (h2 : (diffSolutionsSlice b (1 + a) c).length = 0) :
    checkParamMax lMax mMax nLim (diffSolutionsPosRange b (a + c)) = true := by
  rw [diffSolutionsPosRange_def, diffSolutionsSlice_add]
  exact checkParamMax_append h1 (checkParamMax_of_length_zero h2)

/-- Every positive-value decimal difference solution in base `b = 2` satisfies
`l ≤ 4`, `m ≤ 2`, and `n ≤ 10`. -/
theorem decimal_diff_param_max_two {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 2 10 s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal 2 n s₁ s₂) : l ≤ 4 ∧ m ≤ 2 ∧ n ≤ 10 := by
  have hchkPos : checkParamMax 4 2 10 (diffSolutionsPosRange 2 53) = true := by
    have h1 : checkParamMax 4 2 10 (diffSolutionsSlice 2 1 15) = true := by decide
    have h2 : (diffSolutionsSlice 2 16 15).length = 0 := by decide
    have h3 : (diffSolutionsSlice 2 31 15).length = 0 := by decide
    have h4 : (diffSolutionsSlice 2 46 8).length = 0 := by decide
    rw [diffSolutionsPosRange_def, show (53 : ℕ) = 15 + (15 + (15 + 8)) from rfl,
      diffSolutionsSlice_add, diffSolutionsSlice_add, diffSolutionsSlice_add]
    exact checkParamMax_append h1
      (checkParamMax_append (checkParamMax_of_length_zero h2)
        (checkParamMax_append (checkParamMax_of_length_zero h3)
          (checkParamMax_of_length_zero h4)))
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b2_n_le hsol)
    (by decide) hchkPos

/-- Every decimal difference solution in base `b = 3` satisfies `l ≤ 3`, `m ≤ 2`, and `n ≤ 4`. -/
theorem decimal_diff_param_max_three {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 3 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 3 ∧ m ≤ 2 ∧ n ≤ 4 := by
  have hpos : 0 < thabitWilliamsVal 3 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b3_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 16) (c := 63) (by decide) diff_tail_b3)

/-- Every decimal difference solution in base `b = 4` satisfies `l ≤ 3`, `m ≤ 2`, and `n ≤ 4`. -/
theorem decimal_diff_param_max_four {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 4 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 3 ∧ m ≤ 2 ∧ n ≤ 4 := by
  have hpos : 0 < thabitWilliamsVal 4 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b4_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 15) (c := 10) (by decide) (by decide))

/-- Every decimal difference solution in base `b = 5` satisfies `l ≤ 2`, `m ≤ 1`, and `n ≤ 1`. -/
theorem decimal_diff_param_max_five {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 5 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 1 ∧ n ≤ 1 := by
  have hpos : 0 < thabitWilliamsVal 5 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b5_n_le hsol)
    (by decide) (by decide)

/-- Every decimal difference solution in base `b = 6` satisfies `l ≤ 2`, `m ≤ 1`, and `n ≤ 1`. -/
theorem decimal_diff_param_max_six {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 6 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 1 ∧ n ≤ 1 := by
  have hpos : 0 < thabitWilliamsVal 6 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b6_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 10) (c := 9) (by decide) (by decide))

/-- Every decimal difference solution in base `b = 7` satisfies `l ≤ 2`, `m ≤ 2`, and `n ≤ 1`. -/
theorem decimal_diff_param_max_seven {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 7 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 2 ∧ n ≤ 1 := by
  have hpos : 0 < thabitWilliamsVal 7 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b7_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 16) (c := 31) (by decide) diff_tail_b7)

/-- Every decimal difference solution in base `b = 8` satisfies `l ≤ 2`, `m ≤ 2`, and `n ≤ 1`. -/
theorem decimal_diff_param_max_eight {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 8 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 2 ∧ m ≤ 2 ∧ n ≤ 1 := by
  have hpos : 0 < thabitWilliamsVal 8 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b8_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 8) (c := 8) (by decide) (by decide))

/-- Every decimal difference solution in base `b = 9` satisfies `l ≤ 3`, `m ≤ 2`, and `n ≤ 2`. -/
theorem decimal_diff_param_max_nine {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 9 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 3 ∧ m ≤ 2 ∧ n ≤ 2 := by
  have hpos : 0 < thabitWilliamsVal 9 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b9_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 13) (c := 26) (by decide) diff_tail_b9)

/-- Every decimal difference solution in base `b = 10` satisfies `l ≤ 3`, `m ≤ 3`, and `n ≤ 1`. -/
theorem decimal_diff_param_max_ten {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 10 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 3 ∧ m ≤ 3 ∧ n ≤ 1 := by
  have hpos : 0 < thabitWilliamsVal 10 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b10_n_le_one hsol)
    (by decide) (by decide)

/-- Every decimal difference solution in base `b = 11` satisfies `l ≤ 3`, `m ≤ 3`, and `n ≤ 1`. -/
theorem decimal_diff_param_max_eleven {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 11 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 3 ∧ m ≤ 3 ∧ n ≤ 1 := by
  have hpos : 0 < thabitWilliamsVal 11 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b11_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 13) (c := 26) (by decide) diff_tail_b11)

/-- Every decimal difference solution in base `b = 12` satisfies `l ≤ 3`, `m ≤ 2`, and `n = 0`. -/
theorem decimal_diff_param_max_twelve {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 12 10 s₁ s₂ d₁ d₂ l m n) : l ≤ 3 ∧ m ≤ 2 ∧ n ≤ 0 := by
  have hpos : 0 < thabitWilliamsVal 12 n s₁ s₂ := by
    rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb2, _, hs₁, hs₂, _⟩
    rw [thabitWilliamsVal_pos_iff hb2 hs₁ hs₂]; omega
  exact param_max_of_mem_slice (by omega) hsol hpos (decimal_diff_b12_n_le hsol) (by decide)
    (checkParamMax_of_two_slices (a := 8) (c := 8) (by decide) (by decide))

/-! ### Headline decimal difference theorem (`2 ≤ b ≤ 12`, `n ≥ 1`) -/

/-- Set of all decimal difference-of-two-repdigits solutions `(b, s₁, s₂, d₁, d₂, l, m, n)` with
`2 ≤ b ≤ 12` and `n ≥ 1`. -/
def decimalDiffPosAllSet : Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {q | 2 ≤ q.1 ∧ q.1 ≤ 12 ∧ 1 ≤ q.2.2.2.2.2.2.2 ∧
    IsDiffRepdigitSolution q.1 10 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2}

@[grind =] theorem mem_decimalDiffPosAllSet_iff {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} :
    (b, s₁, s₂, d₁, d₂, l, m, n) ∈ decimalDiffPosAllSet ↔
      2 ≤ b ∧ b ≤ 12 ∧ 1 ≤ n ∧ IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n := Iff.rfl

private def fiberDiffPos (b : ℕ) : Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun t ↦ (b, t)) '' decimalDiffPosSet b

private lemma finite_and_ncard_fiberDiffPos {b k : ℕ}
    (h : (decimalDiffPosSet b).Finite ∧ (decimalDiffPosSet b).ncard = k) :
    (fiberDiffPos b).Finite ∧ (fiberDiffPos b).ncard = k := by
  have hinj : Function.Injective (fun t : ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ ↦ (b, t)) :=
    fun _ _ heq ↦ (Prod.mk.inj heq).2
  exact ⟨h.1.image _, by rw [fiberDiffPos, Set.ncard_image_of_injective _ hinj, h.2]⟩

private lemma disjoint_fiberDiffPos {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (fiberDiffPos b₁) (fiberDiffPos b₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

private lemma decimalDiffPosAllSet_eq_biUnion :
    decimalDiffPosAllSet = ⋃ b ∈ (Finset.Icc 2 12 : Finset ℕ), fiberDiffPos b := by
  ext ⟨b, s₁, s₂, d₁, d₂, l, m, n⟩
  simp only [mem_decimalDiffPosAllSet_iff, Set.mem_iUnion, Finset.mem_Icc, fiberDiffPos,
    Set.mem_image, Prod.mk.injEq, exists_prop]
  constructor
  · rintro ⟨hb2, hb12, hn1, hsol⟩
    exact ⟨b, ⟨hb2, hb12⟩, (s₁, s₂, d₁, d₂, l, m, n),
      mem_decimalDiffPosSet_iff.mpr ⟨hn1, hsol⟩, rfl, rfl⟩
  · rintro ⟨b', ⟨hb2, hb12⟩, ⟨s₁', s₂', d₁', d₂', l', m', n'⟩, hmem, rfl, heq⟩
    rcases mem_decimalDiffPosSet_iff.mp hmem with ⟨hn1, hsol⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hb2, hb12, hn1, hsol⟩

private lemma finite_and_ncard_biUnion_Icc {f : ℕ → Set (ℕ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)}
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

/-- **Headline decimal difference classification (`2 ≤ b ≤ 12`, `n ≥ 1`)**: there are exactly `160`
decimal difference-of-two-repdigits solutions with `2 ≤ b ≤ 12` and `n ≥ 1`, together with the four
displayed base-`2` representations. -/
theorem decimal_diff_thm46 :
    decimalDiffPosAllSet.Finite ∧ decimalDiffPosAllSet.ncard = 160 ∧
    IsDiffRepdigitSolution 2 10 (-1) (-1) 5 4 3 2 9 ∧
    IsDiffRepdigitSolution 2 10 (-1) 1 6 1 2 1 6 ∧
    IsDiffRepdigitSolution 2 10 1 1 7 8 3 1 8 ∧
    IsDiffRepdigitSolution 2 10 1 (-1) 7 6 2 2 2 := by
  have h2 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_two
  have h3 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_three
  have h4 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_four
  have h5 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_five
  have h6 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_six
  have h7 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_seven
  have h8 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_eight
  have h9 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_nine
  have h10 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_ten
  have h11 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_eleven
  have h12 := finite_and_ncard_fiberDiffPos finite_and_ncard_decimalDiffPosSet_twelve
  have hfin_all : ∀ b ∈ (Finset.Icc 2 12 : Finset ℕ), (fiberDiffPos b).Finite := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
        b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact h5.1
    · exact h6.1
    · exact h7.1
    · exact h8.1
    · exact h9.1
    · exact h10.1
    · exact h11.1
    · exact h12.1
  obtain ⟨hU_fin, hU_card⟩ := finite_and_ncard_biUnion_Icc (Finset.Icc 2 12)
    (fun _ _ hne ↦ disjoint_fiberDiffPos hne) hfin_all
  have hsum : ∑ b ∈ (Finset.Icc 2 12 : Finset ℕ), (fiberDiffPos b).ncard = 160 := by
    have hIcc : (Finset.Icc 2 12 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, h12.2]
    norm_num
  rw [decimalDiffPosAllSet_eq_biUnion]
  exact ⟨hU_fin, hU_card.trans hsum, isDiffRepdigitSolution_thm46_ex1,
    isDiffRepdigitSolution_thm46_ex2, isDiffRepdigitSolution_thm46_ex3,
    isDiffRepdigitSolution_thm46_ex4⟩

end Papers.arxiv_2507_12906

end
