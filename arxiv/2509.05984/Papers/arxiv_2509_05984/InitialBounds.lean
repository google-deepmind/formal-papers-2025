module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05984.StepMatveevSetup

import Papers.arxiv_2509_05984.LLLandBootstrap

/-!
# Initial Bounds on $n$ and $2\ell + m$ via Matveev's Theorem

This module completes Section 3.2 of Mahadi Ddamulira, *"Tribonacci-Lucas numbers that are
palindromic concatenations of two distinct repdigits"* (`arXiv:2509.05984v1`). Building on the
Matveev linear-form setup, Lemma `\label{l4}`, and Step 1 bound in
`Papers.arxiv_2509_05984.StepMatveevSetup` together with the Gúzman Sánchez--Luca bootstrap
lemma (`guzmanSanchez_luca_bound`), we prove Steps 2 and 3 and establish Lemma `\label{lemx}`
($2\ell + m < 1.8 \times 10^{50}$ and $n < 6.6 \times 10^{50}$).

## Main declarations

* `Papers.arxiv_2509_05984.step2_linearForm_bound`: Step 2 inequality `\eqref{eq6}`,
  nonvanishing $\Gamma_2 \ne 0$, and bound `\eqref{eq7}` $m\log 10 < 1.56 \times 10^{28}
  (1 + \log n)^2$ for $n > 500$.
* `Papers.arxiv_2509_05984.step3_linearForm_bound`: Step 3 inequality `\eqref{eq8}`,
  nonvanishing $\Gamma_3 \ne 0$, and the logarithmic inequality `\eqref{eq9}` on $n$ for
  $n > 500$.
* `Papers.arxiv_2509_05984.initial_bounds_solution`: Lemma `\label{lemx}`, proving
  $2\ell + m < 1.8 \times 10^{50}$ and $n < 6.6 \times 10^{50}$ for every solution.

## Source correspondence

* Section 3.2, Step 2 (`\label{eq6}`, `lines 351–437`):
  `Papers.arxiv_2509_05984.step2_linearForm_bound`.
* Section 3.2, Step 3 (`\label{eq8}`, `lines 439–527`):
  `Papers.arxiv_2509_05984.step3_linearForm_bound`.
* Section 3.2, Lemma `\label{lemx}` (`lines 529–554`):
  `Papers.arxiv_2509_05984.initial_bounds_solution`.

## Formalization Notes

* In Section 3.2 (`lines 367, 449`), the Binet error bound $|\xi(n)| \le 2 \alpha^{-n/2}$ yields
  $9|\xi(n)| \le 18 \alpha^{-n/2} < 1$ for $n > 500$, so `\eqref{eq6}` and `\eqref{eq8}` hold.
* In Section 3.2 (`lines 430, 514`), the evaluations of Bugeaud--Mignotte--Siksek Theorem 9.4 apply
  larger constants $1.55 \times 10^{28}$ and $5.13 \times 10^{42}$; applying
  `matveev_tribonacci_step` establishes `step2_linearForm_bound`, `step3_linearForm_bound`, and
  `initial_bounds_solution` unconditionally from `Real.mul_log_sub_log_lt_of_matveev`.
* In Section 3.2 Step 3 (`lines 448, 455, 461, 467, 473, 479`), factoring $-10^\ell$ out of
  `-d₁ 10^(2ℓ+m) + (d₁ - d₂) 10^(ℓ+m) - (d₁ - d₂) 10^ℓ` gives `-(d₁ 10^(ℓ+m) - (d₁ - d₂) 10^m +
  (d₁ - d₂)) 10^ℓ` rather than `-(d₁ 10^(ℓ+m) + (d₁ - d₂) 10^m - (d₁ - d₂)) 10^ℓ`;
  `step3_linearForm_bound` uses the corrected signs.
-/

public section

namespace Papers.arxiv_2509_05984

/-- **Section 3.2, Step 2 (`\eqref{eq6}` and `\eqref{eq7}`)**: for `n > 500`,
`Γ₂ = (9 / (d₁ 10^ℓ - (d₁ - d₂))) α^n 10^{-(ℓ+m)} - 1` is nonzero and satisfies
`|Γ₂| < 19 / 10^m`, and Matveev's theorem yields `m log 10 < 1.56 × 10^{28} (1 + log n)^2`. -/
theorem step2_linearForm_bound {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
    let Γ₂ : ℝ := (9 / den₂) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-((ℓ : ℤ) + m)) - 1
    Γ₂ ≠ 0 ∧ |Γ₂| < 19 / (10 : ℝ) ^ m ∧
      (m : ℝ) * Real.log 10 < 1.56 * 10 ^ 28 * (1 + Real.log n) ^ 2 := by
  dsimp only
  obtain ⟨h9_le, hle_9pow⟩ := nine_le_matveev_denom2 hd₁9 hd₂9 hd₁ hℓ
  let den₂Z : ℤ := (d₁ : ℤ) * 10 ^ ℓ - ((d₁ : ℤ) - d₂)
  have h9_leZ : 9 ≤ den₂Z := h9_le
  have hlt_powZ : den₂Z < 10 ^ (ℓ + 1) := by
    have hpow : (10 : ℤ) ^ (ℓ + 1) = 10 * 10 ^ ℓ := by rw [pow_succ']
    have hpos : (0 : ℤ) < 10 ^ ℓ := by positivity
    linarith only [hle_9pow, hpow, hpos]
  have hden₂_cast : (den₂Z : ℝ) = (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂) := by
    simp [den₂Z]
  have h9_leR : (9 : ℝ) ≤ (den₂Z : ℝ) := by exact_mod_cast h9_leZ
  have hlt_powR : (den₂Z : ℝ) < (10 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hlt_powZ
  have hden₂_pos : (0 : ℝ) < (den₂Z : ℝ) := by linarith only [h9_leR]
  have hten_pos : (0 : ℝ) < (10 : ℝ) ^ (ℓ + m) := by positivity
  have hbinet := nine_mul_alpha_binet_eq heq
  have hpow_split : (10 : ℝ) ^ (2 * ℓ + m) = (10 : ℝ) ^ ℓ * (10 : ℝ) ^ (ℓ + m) := by
    rw [← pow_add]; congr 1; omega
  have hdiff :
      9 * tribonacciAlpha ^ n - (den₂Z : ℝ) * (10 : ℝ) ^ (ℓ + m) =
        -9 * tribonacciXi n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁ := by
    rw [hden₂_cast]; rw [hpow_split] at hbinet; linarith only [hbinet]
  have hξ_lt1 : |-9 * tribonacciXi n| < 1 := by
    rw [neg_mul, abs_neg]; exact abs_nine_mul_tribonacciXi_lt_one hn
  have hd12_abs : |(d₁ : ℝ) - d₂| ≤ 9 := abs_digit_sub_le_nine hd₁9 hd₂9
  have hd₁_le_pow : (d₁ : ℝ) ≤ 9 * (10 : ℝ) ^ ℓ := by
    have h1 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    nlinarith only [h1, h2]
  have hdiff_lt : |9 * tribonacciAlpha ^ n - (den₂Z : ℝ) * (10 : ℝ) ^ (ℓ + m)| <
      19 * (10 : ℝ) ^ ℓ := by
    have htri1 :
        |-9 * tribonacciXi n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁| ≤
          |-9 * tribonacciXi n + ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ| + (d₁ : ℝ) := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_neg, abs_of_nonneg (a := (d₁ : ℝ)) (Nat.cast_nonneg d₁)])
    have htri2 := abs_add_le (-9 * tribonacciXi n) (((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ)
    have hm1 : |((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ| ≤ 9 * (10 : ℝ) ^ ℓ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ ℓ)]
      exact mul_le_mul_of_nonneg_right hd12_abs (by positivity)
    have h1pow : (1 : ℝ) ≤ (10 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    rw [hdiff]
    linarith only [htri1, htri2, hξ_lt1, hm1, hd₁_le_pow, h1pow]
  have hΓ_id :
      (9 / (den₂Z : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-((ℓ : ℤ) + m)) - 1 =
        (9 * tribonacciAlpha ^ n - (den₂Z : ℝ) * (10 : ℝ) ^ (ℓ + m)) /
          ((den₂Z : ℝ) * (10 : ℝ) ^ (ℓ + m)) := by
    have hpow_z : (10 : ℝ) ^ (-((ℓ : ℤ) + m)) = ((10 : ℝ) ^ (ℓ + m))⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [zpow_natCast, hpow_z]; field_simp [hden₂_pos.ne', hten_pos.ne']
  have hΓ_ub :
      |(9 / (den₂Z : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-((ℓ : ℤ) + m)) - 1| <
        19 / (10 : ℝ) ^ m := by
    rw [hΓ_id, abs_div, abs_of_pos (mul_pos hden₂_pos hten_pos)]
    have h1 := div_lt_div_of_pos_right hdiff_lt (mul_pos hden₂_pos hten_pos)
    have h2 : 19 * (10 : ℝ) ^ ℓ / ((den₂Z : ℝ) * (10 : ℝ) ^ (ℓ + m)) ≤ 19 / (10 : ℝ) ^ m := by
      rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
      have hden_ge1 : (1 : ℝ) ≤ (den₂Z : ℝ) := by linarith only [h9_leR]
      have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ ℓ * (10 : ℝ) ^ m := by positivity
      nlinarith only [hden_ge1, hpow_pos]
    exact lt_of_lt_of_le h1 h2
  have hΓ_ne :
      (9 / (den₂Z : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-((ℓ : ℤ) + m)) - 1 ≠ 0 := by
    intro h0; rw [hΓ_id, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · have hrat : tribonacciAlpha ^ n = (((10 ^ (ℓ + m) * den₂Z : ℚ) / 9 : ℚ) : ℝ) := by
        push_cast; linarith only [hnum]
      have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ (ℓ + m) := by
        have h : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (ℓ + m) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h; exact h
      have hq_ge : (1 : ℝ) ≤ |((((10 ^ (ℓ + m) * den₂Z : ℚ) / 9 : ℚ) : ℝ))| := by
        push_cast; rw [abs_of_nonneg (by positivity)]; nlinarith only [h100, h9_leR]
      exact tribonacciAlpha_pow_ne_rat_of_one_le_abs (by omega) hq_ge hrat
    · linarith only [mul_pos hden₂_pos hten_pos, hden]
  refine ⟨by rwa [← hden₂_cast], by rw [← hden₂_cast]; exact hΓ_ub, ?_⟩
  obtain ⟨-, -, hstep1_l⟩ := step1_linearForm_bound hn hd₁9 hd₂9 hd₁ hℓ hm heq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1n_pos : 0 < 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
  have hlen_lt_n : ℓ + m < n := by
    have h := (len_log_ten_lt_n_log_alpha hd₁9 hd₂9 hd₁ hℓ hm heq).1
    have hlogα := log_tribonacciAlpha_bounds.2
    have hlog10 := log10_decimal_bounds.1
    have hnR : (n : ℝ) ≥ 501 := by exact_mod_cast hn
    have : ((ℓ + m : ℕ) : ℝ) * 2.3 < (n : ℝ) * 0.62 + 3 := by
      push_cast; nlinarith only [h, hlogα, hlog10]
    have : ((ℓ + m : ℕ) : ℝ) < (n : ℝ) := by linarith only [this, hnR]
    exact_mod_cast this
  obtain ⟨hht, hlog, h16⟩ := step2_A1_bounds h9_leZ hlt_powR (by omega)
  have hub : |(((9 : ℚ) / den₂Z : ℚ) : ℝ) * tribonacciAlpha ^ (n : ℤ) *
      (10 : ℝ) ^ (-((ℓ : ℤ) + m)) - 1| ≤ 19 * (10 : ℝ) ^ (-(m : ℝ)) := by
    push_cast; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
    exact hΓ_ub.le
  have hΛ_ne' : (((9 : ℚ) / den₂Z : ℚ) : ℝ) * tribonacciAlpha ^ (n : ℤ) *
      (10 : ℝ) ^ (-((ℓ : ℤ) + m)) - 1 ≠ 0 := by push_cast; exact hΓ_ne
  have hmat := matveev_tribonacci_step (by positivity) (by omega : 1 ≤ n)
    (by rw [abs_of_nonneg (by positivity)])
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hlen_lt_n.le)
    hht hlog h16 (by norm_num) (by norm_num) hΛ_ne' hub
  have hA₁_ub : 3 * (((ℓ + 1 : ℕ) : ℝ) * Real.log 10) < 4.59 * 10 ^ 14 * (1 + Real.log n) := by
    push_cast
    have hlog10_lt : Real.log 10 < 3 := by linarith only [log10_decimal_bounds.2]
    have h1n_ge1 : 1 ≤ 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
    nlinarith only [hstep1_l, hlog10_lt, h1n_ge1]
  have hlog19_lt : Real.log 19 < 4 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (19 : ℝ) < 2 ^ (5 : ℕ))
    rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, log2_decimal_bounds.2]
  have h1n_ge1 : 1 ≤ (1 + Real.log n) ^ 2 := by
    have : 1 ≤ 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
    nlinarith only [this]
  have hprod_lt : (1.14 * 10 ^ 13 : ℝ) * (3 * (((ℓ + 1 : ℕ) : ℝ) * Real.log 10)) *
      (1 + Real.log n) <
      1.14 * 10 ^ 13 * (4.59 * 10 ^ 14 * (1 + Real.log n)) * (1 + Real.log n) :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (a := (1.14 * 10 ^ 13 : ℝ)) hA₁_ub (by norm_num)) h1n_pos
  have hrhs : 1.14 * 10 ^ 13 * (4.59 * 10 ^ 14 * (1 + Real.log n)) * (1 + Real.log n) =
      (1.14 * 10 ^ 13 * 4.59 * 10 ^ 14) * (1 + Real.log n) ^ 2 := by ring
  rw [hrhs] at hprod_lt
  nlinarith only [hmat, hprod_lt, hlog19_lt, h1n_ge1]

/-- **Section 3.2, Step 3 (`\eqref{eq8}` and `\eqref{eq9}`)**: for `n > 500`,
`Γ₃ = ((d₁ 10^{ℓ+m} - (d₁ - d₂) 10^m + (d₁ - d₂)) / 9) α^{-n} 10^ℓ - 1` is nonzero and
satisfies `|Γ₃| < 2 / α^n`, and Matveev's theorem yields
`n log α < 5.6 × 10^{41} (1 + log n)^3 + 1`. -/
theorem step3_linearForm_bound {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let num₃ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ m +
      ((d₁ : ℝ) - d₂)
    let Γ₃ : ℝ := (num₃ / 9) * tribonacciAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (ℓ : ℤ) - 1
    Γ₃ ≠ 0 ∧ |Γ₃| < 2 / tribonacciAlpha ^ n ∧
      (n : ℝ) * Real.log tribonacciAlpha < 5.6 * 10 ^ 41 * (1 + Real.log n) ^ 3 + 1 := by
  dsimp only
  obtain ⟨h9_le, hlt_pow⟩ := nine_le_matveev_num3 hd₁9 hd₂9 hd₁ hℓ hm
  let num₃Z : ℤ := (d₁ : ℤ) * 10 ^ (ℓ + m) - ((d₁ : ℤ) - d₂) * 10 ^ m + ((d₁ : ℤ) - d₂)
  have h9_leZ : 9 ≤ num₃Z := h9_le
  have hlt_powZ : num₃Z < 10 ^ (ℓ + m + 1) := hlt_pow
  have hnum₃_cast : (num₃Z : ℝ) =
      (d₁ : ℝ) * (10 : ℝ) ^ (ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ m + ((d₁ : ℝ) - d₂) := by
    simp [num₃Z]
  have h9_leR : (9 : ℝ) ≤ (num₃Z : ℝ) := by exact_mod_cast h9_leZ
  have hlt_powR : (num₃Z : ℝ) < (10 : ℝ) ^ (ℓ + m + 1) := by exact_mod_cast hlt_powZ
  have hnum₃_pos : (0 : ℝ) < (num₃Z : ℝ) := by linarith only [h9_leR]
  have hαn_pos : 0 < tribonacciAlpha ^ n := pow_pos tribonacciAlpha_pos _
  have hbinet := nine_mul_alpha_binet_eq heq
  have hpow1 : (10 : ℝ) ^ (2 * ℓ + m) = (10 : ℝ) ^ (ℓ + m) * (10 : ℝ) ^ ℓ := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (10 : ℝ) ^ (ℓ + m) = (10 : ℝ) ^ m * (10 : ℝ) ^ ℓ := by
    rw [← pow_add, add_comm]
  have hdiff : (num₃Z : ℝ) * (10 : ℝ) ^ ℓ - 9 * tribonacciAlpha ^ n = 9 * tribonacciXi n + d₁ := by
    rw [hnum₃_cast]
    linear_combination -hbinet + (d₁ : ℝ) * hpow1 - ((d₁ : ℝ) - d₂) * hpow2
  have hξ_lt1 : |9 * tribonacciXi n| < 1 := abs_nine_mul_tribonacciXi_lt_one hn
  have hdiff_lt : |(num₃Z : ℝ) * (10 : ℝ) ^ ℓ - 9 * tribonacciAlpha ^ n| < 10 := by
    rw [hdiff]
    have htri := abs_add_le (9 * tribonacciXi n) (d₁ : ℝ)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ d₁)] at htri
    have hd1_le9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    linarith only [htri, hξ_lt1, hd1_le9]
  have hΓ_id :
      ((num₃Z : ℝ) / 9) * tribonacciAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (ℓ : ℤ) - 1 =
        ((num₃Z : ℝ) * (10 : ℝ) ^ ℓ - 9 * tribonacciAlpha ^ n) / (9 * tribonacciAlpha ^ n) := by
    rw [zpow_neg, zpow_natCast, zpow_natCast]; field_simp [hαn_pos.ne']
  have hΓ_ub :
      |((num₃Z : ℝ) / 9) * tribonacciAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (ℓ : ℤ) - 1| <
        2 / tribonacciAlpha ^ n := by
    rw [hΓ_id, abs_div, abs_of_pos (mul_pos (by norm_num) hαn_pos)]
    calc |(num₃Z : ℝ) * (10 : ℝ) ^ ℓ - 9 * tribonacciAlpha ^ n| / (9 * tribonacciAlpha ^ n)
        < 10 / (9 * tribonacciAlpha ^ n) := div_lt_div_of_pos_right hdiff_lt (by positivity)
      _ < 2 / tribonacciAlpha ^ n := by
          rw [div_lt_div_iff₀ (by positivity) hαn_pos]; nlinarith only [hαn_pos]
  have hΓ_ne :
      ((num₃Z : ℝ) / 9) * tribonacciAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (ℓ : ℤ) - 1 ≠ 0 := by
    intro h0; rw [hΓ_id, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · have hrat : tribonacciAlpha ^ n = (((num₃Z * 10 ^ ℓ : ℚ) / 9 : ℚ) : ℝ) := by
        push_cast; linarith only [hnum]
      have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hℓ
      have hq_ge : (1 : ℝ) ≤ |((((num₃Z * 10 ^ ℓ : ℚ) / 9 : ℚ) : ℝ))| := by
        push_cast; rw [abs_of_nonneg (by positivity)]; nlinarith only [h9_leR, h10]
      exact tribonacciAlpha_pow_ne_rat_of_one_le_abs (by omega) hq_ge hrat
    · linarith only [hαn_pos, hden]
  refine ⟨by rwa [← hnum₃_cast], by rw [← hnum₃_cast]; exact hΓ_ub, ?_⟩
  obtain ⟨-, -, hstep1_l⟩ := step1_linearForm_bound hn hd₁9 hd₂9 hd₁ hℓ hm heq
  obtain ⟨-, -, hstep2_m⟩ := step2_linearForm_bound hn hd₁9 hd₂9 hd₁ hℓ hm heq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1n_pos : 0 < 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
  have h1n_ge1 : 1 ≤ 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
  have hℓ_le_n : ℓ ≤ n := by
    have h := (len_log_ten_lt_n_log_alpha hd₁9 hd₂9 hd₁ hℓ hm heq).1
    have hlogα := log_tribonacciAlpha_bounds.2
    have hlog10 := log10_decimal_bounds.1
    have hnR : (n : ℝ) ≥ 501 := by exact_mod_cast hn
    have : (ℓ : ℝ) < (n : ℝ) := by nlinarith only [h, hlogα, hlog10, hnR]
    exact_mod_cast this.le
  obtain ⟨hht, hlog, h16⟩ := step3_A1_bounds h9_leZ hlt_powR (by omega)
  have hub : |(((num₃Z : ℚ) / 9 : ℚ) : ℝ) * tribonacciAlpha ^ (-(n : ℤ)) *
      (10 : ℝ) ^ (ℓ : ℤ) - 1| ≤ 2 * tribonacciAlpha ^ (-(n : ℝ)) := by
    push_cast; rw [Real.rpow_neg tribonacciAlpha_pos.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact hΓ_ub.le
  have hΛ_ne' : (((num₃Z : ℚ) / 9 : ℚ) : ℝ) * tribonacciAlpha ^ (-(n : ℤ)) *
      (10 : ℝ) ^ (ℓ : ℤ) - 1 ≠ 0 := by push_cast; exact hΓ_ne
  have hmat := matveev_tribonacci_step (by positivity) (by omega : 1 ≤ n)
    (by rw [abs_neg, abs_of_nonneg (by positivity)])
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hℓ_le_n)
    hht hlog h16 (by norm_num) tribonacciAlpha_pos hΛ_ne' hub
  have hA₁_ub : 3 * (((ℓ + m + 1 : ℕ) : ℝ) * Real.log 10) <
      4.71 * 10 ^ 28 * (1 + Real.log n) ^ 2 := by
    push_cast
    have hlog10_lt : Real.log 10 < 3 := by linarith only [log10_decimal_bounds.2]
    have h_sum : ((ℓ : ℝ) + m + 1) * Real.log 10 <
        1.52 * 10 ^ 14 * (1 + Real.log n) + 1.56 * 10 ^ 28 * (1 + Real.log n) ^ 2 + 3 := by
      rw [add_mul, add_mul, one_mul]; linarith only [hstep1_l, hstep2_m, hlog10_lt]
    have h1 : 1.52 * 10 ^ 14 * (1 + Real.log n) ≤ 1.52 * 10 ^ 14 * (1 + Real.log n) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [h1n_ge1]) (by positivity)
    have h2 : (3 : ℝ) ≤ 3 * (1 + Real.log n) ^ 2 := by nlinarith only [h1n_ge1]
    linarith only [h_sum, h1, h2]
  have hprod_lt : (1.14 * 10 ^ 13 : ℝ) * (3 * (((ℓ + m + 1 : ℕ) : ℝ) * Real.log 10)) *
      (1 + Real.log n) < 5.6 * 10 ^ 41 * (1 + Real.log n) ^ 3 := by
    have h1 := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (a := (1.14 * 10 ^ 13 : ℝ)) hA₁_ub (by norm_num)) h1n_pos
    have hpow3 : (1 + Real.log n) ^ 2 * (1 + Real.log n) = (1 + Real.log n) ^ 3 := by ring
    have hpos3 : 0 < (1 + Real.log n) ^ 3 := pow_pos h1n_pos 3
    have hrhs : (1.14 * 10 ^ 13 : ℝ) * (4.71 * 10 ^ 28 * (1 + Real.log n) ^ 2) *
        (1 + Real.log n) = (1.14 * 10 ^ 13 * 4.71 * 10 ^ 28) * (1 + Real.log n) ^ 3 := by
      rw [← hpow3]; ring
    rw [hrhs] at h1
    have hconst : (1.14 * 10 ^ 13 * 4.71 * 10 ^ 28 : ℝ) < 5.6 * 10 ^ 41 := by norm_num
    nlinarith only [h1, hconst, hpos3]
  have hlog2_lt : Real.log 2 < 1 := by linarith only [log2_decimal_bounds.2]
  linarith only [hmat, hprod_lt, hlog2_lt]

/-- **Lemma `\label{lemx}`**: every solution `(n, d₁, d₂, ℓ, m)` of
`S_n = palinRepdigitConcat d₁ d₂ ℓ m` with `1 ≤ d₁ ≤ 9`, `d₂ ≤ 9`, `d₁ ≠ d₂`, and `ℓ, m ≥ 1`
satisfies `2ℓ + m < 1.8 × 10^{50}` and `n < 6.6 × 10^{50}`. -/
theorem initial_bounds_solution {n d₁ d₂ ℓ m : ℕ}
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    (2 * (ℓ : ℝ) + m) < 1.8 * 10 ^ 50 ∧ (n : ℝ) < 6.6 * 10 ^ 50 := by
  by_cases hn : n ≤ 500
  · obtain ⟨rfl, -, -, rfl, rfl⟩ :=
      (tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_500 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm).mp heq
    norm_num
  · have hn_gt : 500 < n := by omega
    obtain ⟨-, -, hstep3⟩ := step3_linearForm_bound hn_gt hd₁9 hd₂9 hd₁ hℓ hm heq
    have hn486 : (486 : ℝ) ≤ n := by exact_mod_cast (by omega : 486 ≤ n)
    have hlog_486 : (6 : ℝ) < Real.log 486 := by
      have heq_log : Real.log (486 : ℝ) = Real.log 2 + 5 * Real.log 3 := by
        rw [show (486 : ℝ) = 2 * 3 ^ (5 : ℕ) by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      linarith only [heq_log, log2_decimal_bounds.1, log3_decimal_bounds.1]
    have hlog_n : (6 : ℝ) < Real.log n := hlog_486.trans_le (Real.log_le_log (by norm_num) hn486)
    have h1_log : 1 + Real.log n ≤ (7 / 6 : ℝ) * Real.log n := by linarith only [hlog_n]
    have hpow3 : (1 + Real.log n) ^ 3 ≤ ((7 / 6 : ℝ) * Real.log n) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlog_n]) h1_log 3
    have hlogα_gt := log_tribonacciAlpha_bounds.1
    have hn_lt_log3 : (n : ℝ) < 1.5 * 10 ^ 42 * Real.log n ^ 3 := by
      have h1 : (n : ℝ) * 0.608 < (n : ℝ) * Real.log tribonacciAlpha :=
        mul_lt_mul_of_pos_left hlogα_gt (by linarith only [hn486])
      have h216 : (216 : ℝ) < Real.log n ^ 3 := by
        have h := pow_lt_pow_left₀ hlog_n (by norm_num) (by decide : 3 ≠ 0)
        norm_num at h; exact h
      have h2 : (1 : ℝ) < 0.001 * 10 ^ 41 * Real.log n ^ 3 := by nlinarith only [h216]
      have hcub : ((7 / 6 : ℝ) * Real.log n) ^ 3 = (343 / 216 : ℝ) * Real.log n ^ 3 := by ring
      nlinarith only [hstep3, h1, h2, hpow3, hcub]
    have hdiv : (n : ℝ) / Real.log n ^ (3 : ℝ) < 1.5 * 10 ^ 42 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (div_lt_iff₀ (by positivity)).mpr hn_lt_log3
    have hH_gt : (4 * (3 : ℝ) ^ 2) ^ (3 : ℝ) < 1.5 * 10 ^ 42 := by norm_num
    have hgsl := guzmanSanchez_luca_bound (r := 3) (H := 1.5 * 10 ^ 42) (L := n)
      (by norm_num) (by positivity) hH_gt hdiv
    have hlogH : Real.log (1.5 * 10 ^ 42 : ℝ) < 98 := by
      calc Real.log (1.5 * 10 ^ 42 : ℝ)
          < Real.log (2 * 10 ^ 42 : ℝ) := Real.log_lt_log (by positivity) (by norm_num)
        _ = Real.log 2 + 42 * Real.log 10 := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ < 98 := by linarith only [log2_decimal_bounds.2, log10_decimal_bounds.2]
    have hgsl_num : (n : ℝ) < 6.6 * 10 ^ 50 := by
      have hlogH_pos : 0 < Real.log (1.5 * 10 ^ 42 : ℝ) := Real.log_pos (by norm_num)
      have hpowH : Real.log (1.5 * 10 ^ 42 : ℝ) ^ (3 : ℝ) < 98 ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_lt_pow_left₀ hlogH hlogH_pos.le (by decide)
      have hr2 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [hr2] at hgsl
      nlinarith only [hgsl, hpowH]
    have hlen_ub : 2 * (ℓ : ℝ) + m < 1.8 * 10 ^ 50 := by
      have h1 := (len_log_ten_lt_n_log_alpha hd₁9 hd₂9 hd₁ hℓ hm heq).1
      have hlogα_lt := log_tribonacciAlpha_bounds.2
      have hlog10_gt := log10_decimal_bounds.1
      nlinarith only [h1, hgsl_num, hlogα_lt, hlog10_gt]
    exact ⟨hlen_ub, hgsl_num⟩

end Papers.arxiv_2509_05984
