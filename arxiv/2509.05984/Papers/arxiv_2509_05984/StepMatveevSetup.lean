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

public import Papers.arxiv_2509_05984.LogApproximation
public import Papers.arxiv_2509_05984.TribonacciField

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Papers.arxiv_2509_05984.WeilHeightAndLegendre

/-!
# Matveev Linear-Form Setup, Lemma `\label{l4}`, and Step 1 Bound

This module formalizes the three-term Matveev specialization in $\mathbb{Q}(\alpha)$,
Lemma `\label{l4}`, and Step 1 of Section 3.2 of Mahadi Ddamulira, *"Tribonacci-Lucas numbers
that are palindromic concatenations of two distinct repdigits"* (`arXiv:2509.05984v1`). Combining
the Binet-like formula for $S_n$, the Galois non-rationality of $\alpha^n$, and Matveev's theorem
(`Real.mul_log_sub_log_lt_of_matveev`), we establish the shared estimates used in Steps 1–3
together with Lemma `\label{l4}` and the Step 1 linear-form bound `\eqref{eq4}`–`\eqref{eq5}`.

## Main declarations

* `log_tribonacciAlpha_bounds`, `nine_mul_alpha_binet_eq`, `abs_nine_mul_tribonacciXi_lt_one`,
  `abs_digit_sub_le_nine`, `nine_le_matveev_denom2`, `nine_le_matveev_num3`: Binet, digit, and
  denominator estimates.
* `matveev_tribonacci_step`, `step2_A1_bounds`, `step3_A1_bounds`: Matveev specialization in
  $\mathbb{Q}(\alpha)$ and height bounds for Steps 2 and 3.
* `len_log_ten_lt_n_log_alpha`: Lemma `\label{l4}`, showing
  $(2\ell + m)\log 10 - 3 < n\log\alpha < (2\ell + m)\log 10 + 1$.
* `step1_linearForm_bound`: Step 1 inequality `\eqref{eq4}`, $\Gamma_1 \ne 0$, and `\eqref{eq5}`
  for $\ell \log 10$ ($n > 500$).

## Source correspondence

* Section 3.2, Lemma `\label{l4}` (`lines 232–238`): `len_log_ten_lt_n_log_alpha`.
* Section 3.2, Step 1 (`\label{eq4}`, `lines 275–349`): `step1_linearForm_bound`,
  `matveev_tribonacci_step`, `nine_mul_alpha_binet_eq`, `abs_nine_mul_tribonacciXi_lt_one`.

## Formalization Notes

* In Section 3.2 (`lines 291, 367, 449`), $|\xi(n)| \le 2 \alpha^{-n/2}$ yields
  $9|\xi(n)| \le 18 \alpha^{-n/2} < 1$ for $n > 500$ (`abs_nine_mul_tribonacciXi_lt_one`).
* In Section 3.2 (`line 336`), the evaluation of Bugeaud--Mignotte--Siksek Theorem 9.4 omits
  $(1 + \log 3)$ ($7.17 \times 10^{13}$ vs. $\approx 1.50 \times 10^{14}$);
  `step1_linearForm_bound` proves the exact bound from `Real.mul_log_sub_log_lt_of_matveev`.
-/

public section

namespace Papers.arxiv_2509_05984

/-- Certified decimal enclosure `0.608 < log α < 0.610` for `tribonacciAlpha`. -/
theorem log_tribonacciAlpha_bounds :
    (0.608 : ℝ) < Real.log tribonacciAlpha ∧ Real.log tribonacciAlpha < 0.610 := by
  have hlo_α : (147 / 80 : ℝ) < tribonacciAlpha :=
    lt_tribonacciAlpha_of_eval_neg (by norm_num) (by norm_num)
  have hhi_α : tribonacciAlpha < 1.84 := tribonacciAlpha_lt_184
  have hlog_lo : Real.log (147 / 80 : ℝ) < Real.log tribonacciAlpha :=
    Real.log_lt_log (by norm_num) hlo_α
  have h147 : Real.log (147 / 80 : ℝ) =
      2 * Real.log 7 + Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    have heq : (147 / 80 : ℝ) = (7 ^ 2 * 3) / (2 ^ 4 * 5) := by norm_num
    rw [heq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hratio_pos : 0 < 80 * tribonacciAlpha / 147 := by
    have := tribonacciAlpha_pos; positivity
  have hlog_ratio : Real.log (80 * tribonacciAlpha / 147) < 0.0014 := by
    have h1 := Real.log_le_sub_one_of_pos hratio_pos
    have h2 : 80 * tribonacciAlpha / 147 - 1 < 0.0014 := by linarith
    linarith
  have hlog_split :
      Real.log tribonacciAlpha =
        Real.log (147 / 80 : ℝ) + Real.log (80 * tribonacciAlpha / 147) := by
    rw [← Real.log_mul (by norm_num) hratio_pos.ne']
    congr 1; ring
  obtain ⟨h2l, h2u⟩ := log2_decimal_bounds
  obtain ⟨h3l, h3u⟩ := log3_decimal_bounds
  obtain ⟨h5l, h5u⟩ := log5_decimal_bounds
  obtain ⟨h7l, h7u⟩ := log7_decimal_bounds
  exact ⟨by linarith only [hlog_lo, h147, h2u, h3l, h5u, h7l],
    by linarith only [hlog_split, h147, hlog_ratio, h2l, h3u, h5l, h7u]⟩

private lemma eighteen_div_alpha_half_lt_one {n : ℕ} (hn : 500 < n) :
    18 / tribonacciAlpha ^ ((n : ℝ) / 2) < 1 := by
  have hα := tribonacciAlpha_gt_183
  have hpow_le : (1.83 : ℝ) ^ (5 : ℕ) < tribonacciAlpha ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hα (by norm_num) (by decide)
  have hpow5 : (18 : ℝ) < tribonacciAlpha ^ (5 : ℕ) := by
    have hnum : (18 : ℝ) < (1.83 : ℝ) ^ (5 : ℕ) := by norm_num
    linarith only [hnum, hpow_le]
  have h5_le : (5 : ℝ) ≤ (n : ℝ) / 2 := by
    have hnR : (501 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hnR]
  have hrpow : tribonacciAlpha ^ (5 : ℕ) ≤ tribonacciAlpha ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_lt_tribonacciAlpha.le h5_le
  have hden : 0 < tribonacciAlpha ^ ((n : ℝ) / 2) := by positivity
  rw [div_lt_one hden]; linarith only [hpow5, hrpow]

/-- Scaled Binet-repdigit identity relating `9 (α^n + ξ(n))` to
`palinRepdigitConcat d₁ d₂ ℓ m`. -/
theorem nine_mul_alpha_binet_eq {n d₁ d₂ ℓ m : ℕ}
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    9 * (tribonacciAlpha ^ n + tribonacciXi n) =
      (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m) +
        ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁ := by
  have hbinet := congrArg (fun x : ℕ ↦ 9 * (x : ℝ)) heq
  rw [nine_mul_palinRepdigitConcat_real] at hbinet
  have hSn : (tribonacciLucas n : ℝ) = tribonacciAlpha ^ n + tribonacciXi n := by
    rw [tribonacciXi_def]; ring
  rwa [← hSn]

/-- For `n > 500`, the scaled Binet error satisfies `|9 ξ(n)| < 1`. -/
theorem abs_nine_mul_tribonacciXi_lt_one {n : ℕ} (hn : 500 < n) :
    |9 * tribonacciXi n| < 1 := by
  rw [abs_mul, abs_of_pos (by norm_num)]
  calc 9 * |tribonacciXi n| ≤ 9 * (2 / tribonacciAlpha ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (abs_tribonacciXi_le (by omega)) (by norm_num)
    _ = 18 / tribonacciAlpha ^ ((n : ℝ) / 2) := by ring
    _ < 1 := eighteen_div_alpha_half_lt_one hn

/-- Difference bound `|(d₁ : ℝ) - d₂| ≤ 9` for decimal digits `d₁, d₂ ≤ 9`. -/
theorem abs_digit_sub_le_nine {d₁ d₂ : ℕ} (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) :
    |(d₁ : ℝ) - d₂| ≤ 9 := by
  rw [abs_le]
  have h1 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
  have h2 : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂9
  constructor <;> linarith only [h1, h2, show (0 : ℝ) ≤ d₁ by positivity,
    show (0 : ℝ) ≤ d₂ by positivity]

/-- Integral enclosure `9 ≤ d₁ 10^ℓ - (d₁ - d₂) ≤ 9 · 10^ℓ` for the Step 2 denominator. -/
theorem nine_le_matveev_denom2 {d₁ d₂ ℓ : ℕ} (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) :
    (9 : ℤ) ≤ (d₁ : ℤ) * 10 ^ ℓ - ((d₁ : ℤ) - d₂) ∧
      (d₁ : ℤ) * 10 ^ ℓ - ((d₁ : ℤ) - d₂) ≤ 9 * 10 ^ ℓ := by
  have h10_1 : (10 : ℤ) ≤ 10 ^ ℓ := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) hℓ
  have hlo : (9 : ℤ) ≤ (d₁ : ℤ) * 10 ^ ℓ - ((d₁ : ℤ) - d₂) := by nlinarith
  have hhi : (d₁ : ℤ) * 10 ^ ℓ - ((d₁ : ℤ) - d₂) ≤ 9 * 10 ^ ℓ := by nlinarith
  exact ⟨hlo, hhi⟩

/-- Integral enclosure `9 ≤ d₁ 10^(ℓ+m) - (d₁ - d₂) 10^m + (d₁ - d₂) < 10^(ℓ+m+1)` for Step 3. -/
theorem nine_le_matveev_num3 {d₁ d₂ ℓ m : ℕ} (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (9 : ℤ) ≤ (d₁ : ℤ) * 10 ^ (ℓ + m) - ((d₁ : ℤ) - d₂) * 10 ^ m + ((d₁ : ℤ) - d₂) ∧
      (d₁ : ℤ) * 10 ^ (ℓ + m) - ((d₁ : ℤ) - d₂) * 10 ^ m + ((d₁ : ℤ) - d₂) <
        10 ^ (ℓ + m + 1) := by
  obtain ⟨hden_lo, hden_hi⟩ := nine_le_matveev_denom2 hd₁9 hd₂9 hd₁ hℓ
  have h10m : (10 : ℤ) ≤ 10 ^ m := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) hm
  have hpow : (10 : ℤ) ^ (ℓ + m) = 10 ^ ℓ * 10 ^ m := pow_add 10 ℓ m
  have hpow_succ : (10 : ℤ) ^ (ℓ + m + 1) = 10 * (10 ^ ℓ * 10 ^ m) := by
    rw [pow_succ', hpow]
  have hid : (d₁ : ℤ) * 10 ^ (ℓ + m) - ((d₁ : ℤ) - d₂) * 10 ^ m + ((d₁ : ℤ) - d₂) =
      ((d₁ : ℤ) * 10 ^ ℓ - ((d₁ : ℤ) - d₂)) * 10 ^ m + ((d₁ : ℤ) - d₂) := by
    rw [hpow]; ring
  rw [hid]
  refine ⟨by nlinarith, ?_⟩
  rw [hpow_succ]; nlinarith

private lemma matveev_common_factor_le :
    1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 *
        (1 + Real.log 3) * Real.log tribonacciAlpha * (3 * Real.log 10) <
      (1.14 * 10 ^ 13 : ℝ) := by
  have h3rpow : (3 : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
    rw [show (4.5 : ℝ) = ((4 : ℕ) : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]; norm_num
  have hsqrt3 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨_, h3u⟩ := log3_decimal_bounds
  obtain ⟨_, h10u⟩ := log10_decimal_bounds
  obtain ⟨_, hαu⟩ := log_tribonacciAlpha_bounds
  have hlog3_pos : 0 < 1 + Real.log 3 := by linarith only [log3_decimal_bounds.1]
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hlog10_pos : 0 < 3 * Real.log 10 := by linarith only [log10_decimal_bounds.1]
  have hstep1 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 <
      1.4 * 729000000 * (81 * 1.7321) * 9 := by
    rw [h3rpow]; nlinarith only [hsqrt3]
  have hstep2 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 *
      (1 + Real.log 3) < (1.4 * 729000000 * (81 * 1.7321) * 9) * (1 + 1.09861229) := by
    nlinarith only [hstep1, h3u, hlog3_pos]
  have hstep3 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 *
      (1 + Real.log 3) * Real.log tribonacciAlpha <
      (1.4 * 729000000 * (81 * 1.7321) * 9) * (1 + 1.09861229) * 0.610 := by
    nlinarith only [hstep2, hαu, hlogα_pos]
  nlinarith only [hstep3, h10u, hlog10_pos]

private lemma ratCast_tribonacciRealField_coe (q : ℚ) :
    ((algebraMap ℚ tribonacciRealField q : tribonacciRealField) : ℝ) = (q : ℝ) := by
  simp

private lemma sixteen_le_log_tribonacciAlpha : (0.16 : ℝ) ≤ Real.log tribonacciAlpha := by
  linarith only [log_tribonacciAlpha_bounds.1]

private lemma sixteen_le_log_ten : (0.16 : ℝ) ≤ Real.log 10 := by
  linarith only [log10_decimal_bounds.1]

private lemma absLogHeight₁_ten : NumberField.absLogHeight₁ (10 : ℝ) = Real.log 10 := by
  have h := absLogHeight₁_rat_reduced (p := 10) (q := 1) (by decide) (by decide)
  norm_num at h
  exact h

/-- Specialized three-term Matveev linear-form bound in `ℚ(α)` for `(q₁, α, 10)`. -/
theorem matveev_tribonacci_step {q₁ : ℚ} {b₂ b₃ : ℤ} {B : ℕ} {A₁ C ρ x : ℝ}
    (hq₁ : 0 < q₁) (hB1 : 1 ≤ B) (hb₂ : |b₂| ≤ (B : ℤ)) (hb₃ : |b₃| ≤ (B : ℤ))
    (hA₁_ht : 3 * NumberField.absLogHeight₁ (q₁ : ℝ) ≤ A₁)
    (hA₁_log : |Real.log (q₁ : ℝ)| ≤ A₁) (hA₁_16 : (0.16 : ℝ) ≤ A₁)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hΛ_ne : (q₁ : ℝ) * tribonacciAlpha ^ b₂ * (10 : ℝ) ^ b₃ - 1 ≠ 0)
    (hΛ_ub : |(q₁ : ℝ) * tribonacciAlpha ^ b₂ * (10 : ℝ) ^ b₃ - 1| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ < (1.14 * 10 ^ 13) * A₁ * (1 + Real.log B) + Real.log C := by
  let γ : Fin 3 → tribonacciRealField
    | ⟨0, _⟩ => algebraMap ℚ tribonacciRealField q₁
    | ⟨1, _⟩ => tribonacciAlphaElem
    | ⟨2, _⟩ => algebraMap ℚ tribonacciRealField 10
  let b : Fin 3 → ℤ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => b₂
    | ⟨2, _⟩ => b₃
  let A : Fin 3 → ℝ
    | ⟨0, _⟩ => A₁
    | ⟨1, _⟩ => Real.log tribonacciAlpha
    | ⟨2, _⟩ => 3 * Real.log 10
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · dsimp only [γ]; rw [ratCast_tribonacciRealField_coe]; exact_mod_cast hq₁
    · dsimp only [γ]; rw [coe_tribonacciAlphaElem]; exact tribonacciAlpha_pos
    · dsimp only [γ]; rw [ratCast_tribonacciRealField_coe]; norm_num
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
      (q₁ : ℝ) * tribonacciAlpha ^ b₂ * (10 : ℝ) ^ b₃ - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]
    dsimp only [γ, b]
    rw [ratCast_tribonacciRealField_coe, coe_tribonacciAlphaElem, ratCast_tribonacciRealField_coe,
      zpow_one, show ((10 : ℚ) : ℝ) = 10 by norm_num]
  have hB : ∀ i : Fin 3, |(b i : ℝ)| ≤ (B : ℝ) := by
    intro i; fin_cases i
    · dsimp only [b]; norm_num; exact_mod_cast hB1
    · dsimp only [b]; exact_mod_cast hb₂
    · dsimp only [b]; exact_mod_cast hb₃
  have hA : ∀ i : Fin 3,
      max ((Module.finrank ℚ tribonacciRealField : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    intro i; fin_cases i
    · dsimp only [γ, A]
      rw [finrank_tribonacciRealField, ratCast_tribonacciRealField_coe]
      exact max_le (by push_cast; exact hA₁_ht) (max_le hA₁_log hA₁_16)
    · dsimp only [γ, A]
      rw [finrank_tribonacciRealField, coe_tribonacciAlphaElem, absLogHeight₁_tribonacciAlpha,
        abs_of_pos (Real.log_pos one_lt_tribonacciAlpha)]
      exact max_le (by push_cast; linarith) (max_le le_rfl sixteen_le_log_tribonacciAlpha)
    · dsimp only [γ, A]
      rw [finrank_tribonacciRealField, ratCast_tribonacciRealField_coe,
        show ((10 : ℚ) : ℝ) = 10 by norm_num, absLogHeight₁_ten,
        abs_of_pos (Real.log_pos (by norm_num))]
      exact max_le (by push_cast; linarith)
        (max_le (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 10)])
          (by linarith [sixteen_le_log_ten]))
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev tribonacciRealField hγ_pos
    (hΛ_eq.symm ▸ hΛ_ne) hB hA hC hρ (hΛ_eq.symm ▸ hΛ_ub)
  rw [finrank_tribonacciRealField, PaperLib.Real.matveevLowerBoundRHS_def,
    Fin.prod_univ_three] at hmat
  dsimp only [A] at hmat
  push_cast at hmat
  have h1B : 0 < 1 + Real.log B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    linarith only [Real.log_nonneg this]
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le (by norm_num) hA₁_16
  have hcf := matveev_common_factor_le
  have hfac_eq :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 *
          (1 + Real.log 3) * (1 + Real.log B) *
          (A₁ * Real.log tribonacciAlpha * (3 * Real.log 10)) =
        (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ 2 *
            (1 + Real.log 3) * Real.log tribonacciAlpha * (3 * Real.log 10)) *
          (A₁ * (1 + Real.log B)) := by ring
  rw [hfac_eq] at hmat
  have hprod_lt := mul_lt_mul_of_pos_right hcf (mul_pos hA₁_pos h1B)
  have hassoc : (1.14 * 10 ^ 13 : ℝ) * (A₁ * (1 + Real.log B)) =
      (1.14 * 10 ^ 13) * A₁ * (1 + Real.log B) := by ring
  linarith only [hmat, hprod_lt, hassoc]

private lemma step1_A1_bounds {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) :
    3 * NumberField.absLogHeight₁ (((9 : ℚ) / d₁ : ℚ) : ℝ) ≤ 12 * Real.log 3 ∧
      |Real.log (((9 : ℚ) / d₁ : ℚ) : ℝ)| ≤ 12 * Real.log 3 ∧
      (0.16 : ℝ) ≤ 12 * Real.log 3 := by
  have hq_val : (((9 : ℚ) / d₁ : ℚ) : ℝ) = (9 : ℤ) / (d₁ : ℕ) := by push_cast; rfl
  have hht : NumberField.absLogHeight₁ (((9 : ℚ) / d₁ : ℚ) : ℝ) ≤ 2 * Real.log 3 := by
    rw [hq_val]
    refine (absLogHeight₁_div_int_le 9 hd₁).trans_eq ?_
    have hd1_le9 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    rw [show (|(9 : ℤ)| : ℝ) = 9 by norm_num, max_eq_left hd1_le9,
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog : |Real.log (((9 : ℚ) / d₁ : ℚ) : ℝ)| ≤ 2 * Real.log 3 := by
    have hge1 : 1 ≤ (((9 : ℚ) / d₁ : ℚ) : ℝ) := by
      rw [hq_val]; exact (one_le_div (by exact_mod_cast hd₁)).mpr (by exact_mod_cast hd₁9)
    have hle9 : (((9 : ℚ) / d₁ : ℚ) : ℝ) ≤ 9 := by
      rw [hq_val]; exact div_le_self (by norm_num) (by exact_mod_cast hd₁)
    rw [abs_of_nonneg (Real.log_nonneg hge1)]
    calc Real.log (((9 : ℚ) / d₁ : ℚ) : ℝ) ≤ Real.log 9 := Real.log_le_log (by positivity) hle9
      _ = 2 * Real.log 3 := by
          rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact ⟨by linarith, by linarith, by linarith [log3_decimal_bounds.1]⟩

/-- Height and logarithm bounds for `A₁ = 3 k log 10` on `9 / m` (`9 ≤ m < 10^k`, `k ≥ 2`). -/
theorem step2_A1_bounds {m : ℤ} {k : ℕ} (hm9 : 9 ≤ m) (hmk : (m : ℝ) < (10 : ℝ) ^ k)
    (hk : 2 ≤ k) :
    3 * NumberField.absLogHeight₁ (((9 : ℚ) / m : ℚ) : ℝ) ≤ 3 * ((k : ℝ) * Real.log 10) ∧
      |Real.log (((9 : ℚ) / m : ℚ) : ℝ)| ≤ 3 * ((k : ℝ) * Real.log 10) ∧
      (0.16 : ℝ) ≤ 3 * ((k : ℝ) * Real.log 10) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm9R : (9 : ℝ) ≤ m := by exact_mod_cast hm9
  have hm_toNat : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
  have hq_val : (((9 : ℚ) / m : ℚ) : ℝ) = (9 : ℤ) / (m.toNat : ℕ) := by
    rw [hm_toNat]; push_cast; rfl
  have hlog_m : Real.log (m : ℝ) < (k : ℝ) * Real.log 10 := by
    have h := Real.log_lt_log hm_pos hmk
    rwa [Real.log_pow] at h
  have hht : NumberField.absLogHeight₁ (((9 : ℚ) / m : ℚ) : ℝ) ≤ (k : ℝ) * Real.log 10 := by
    rw [hq_val]
    refine (absLogHeight₁_div_int_le 9 (by omega : 0 < m.toNat)).trans ?_
    rw [hm_toNat, show (|(9 : ℤ)| : ℝ) = 9 by norm_num, max_eq_right hm9R]
    exact hlog_m.le
  have hlog : |Real.log (((9 : ℚ) / m : ℚ) : ℝ)| ≤ (k : ℝ) * Real.log 10 := by
    have hq_eq : (((9 : ℚ) / m : ℚ) : ℝ) = 9 / m := by push_cast; rfl
    have hle1 : (((9 : ℚ) / m : ℚ) : ℝ) ≤ 1 := by rw [hq_eq]; exact (div_le_one hm_pos).mpr hm9R
    have hpos : 0 < (((9 : ℚ) / m : ℚ) : ℝ) := by rw [hq_eq]; positivity
    rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1), hq_eq,
      Real.log_div (by norm_num) hm_pos.ne', neg_sub]
    linarith only [hlog_m, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)]
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hle_k : (k : ℝ) * Real.log 10 ≤ 3 * ((k : ℝ) * Real.log 10) := by
    have : 0 ≤ (k : ℝ) * Real.log 10 := mul_nonneg (by positivity) hlog10_pos.le
    linarith only [this]
  exact ⟨by linarith only [hht], hlog.trans hle_k,
    by nlinarith only [hk_ge2, log10_decimal_bounds.1]⟩

/-- Height and logarithm bounds for `A₁ = 3 k log 10` on `m / 9` (`9 ≤ m < 10^k`, `k ≥ 3`). -/
theorem step3_A1_bounds {m : ℤ} {k : ℕ} (hm9 : 9 ≤ m) (hmk : (m : ℝ) < (10 : ℝ) ^ k)
    (hk : 3 ≤ k) :
    3 * NumberField.absLogHeight₁ (((m : ℚ) / 9 : ℚ) : ℝ) ≤ 3 * ((k : ℝ) * Real.log 10) ∧
      |Real.log (((m : ℚ) / 9 : ℚ) : ℝ)| ≤ 3 * ((k : ℝ) * Real.log 10) ∧
      (0.16 : ℝ) ≤ 3 * ((k : ℝ) * Real.log 10) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm9R : (9 : ℝ) ≤ m := by exact_mod_cast hm9
  have hq_val : (((m : ℚ) / 9 : ℚ) : ℝ) = m / ((9 : ℕ) : ℝ) := by push_cast; rfl
  have hlog_m : Real.log (m : ℝ) < (k : ℝ) * Real.log 10 := by
    have h := Real.log_lt_log hm_pos hmk
    rwa [Real.log_pow] at h
  have hht : NumberField.absLogHeight₁ (((m : ℚ) / 9 : ℚ) : ℝ) ≤ (k : ℝ) * Real.log 10 := by
    rw [hq_val]
    refine (absLogHeight₁_div_int_le m (by decide : 0 < 9)).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m),
      max_eq_left (by norm_num at hm9R ⊢; linarith only [hm9R])]
    exact hlog_m.le
  have hlog : |Real.log (((m : ℚ) / 9 : ℚ) : ℝ)| ≤ (k : ℝ) * Real.log 10 := by
    have hq_eq : (((m : ℚ) / 9 : ℚ) : ℝ) = m / 9 := by push_cast; rfl
    have hge1 : 1 ≤ (((m : ℚ) / 9 : ℚ) : ℝ) := by
      rw [hq_eq]; exact (one_le_div (by norm_num)).mpr hm9R
    rw [abs_of_nonneg (Real.log_nonneg hge1), hq_eq, Real.log_div hm_pos.ne' (by norm_num)]
    linarith only [hlog_m, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9)]
  have hk_ge3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hle_k : (k : ℝ) * Real.log 10 ≤ 3 * ((k : ℝ) * Real.log 10) := by
    have : 0 ≤ (k : ℝ) * Real.log 10 := mul_nonneg (by positivity) hlog10_pos.le
    linarith only [this]
  exact ⟨by linarith only [hht], hlog.trans hle_k,
    by nlinarith only [hk_ge3, log10_decimal_bounds.1]⟩

/-- **Lemma `\label{l4}`**: every solution `(n, d₁, d₂, ℓ, m)` of
`S_n = palinRepdigitConcat d₁ d₂ ℓ m` with `1 ≤ d₁ ≤ 9`, `d₂ ≤ 9`, and `ℓ, m ≥ 1` satisfies
`(2ℓ + m) log 10 - 3 < n log α < (2ℓ + m) log 10 + 1`. -/
theorem len_log_ten_lt_n_log_alpha {n d₁ d₂ ℓ m : ℕ}
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    (2 * (ℓ : ℝ) + m) * Real.log 10 - 3 < (n : ℝ) * Real.log tribonacciAlpha ∧
      (n : ℝ) * Real.log tribonacciAlpha < (2 * (ℓ : ℝ) + m) * Real.log 10 + 1 := by
  have hn8 : 8 ≤ n := eight_le_of_tribonacciLucas_eq_palinRepdigitConcat hd₁ hℓ hm heq
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hpow_le, hpow_lt⟩ := tribonacciAlpha_pow_le_and_lt hn1
  have hS_lt_ten : (tribonacciLucas n : ℝ) < (10 : ℝ) ^ (2 * ℓ + m) := by
    exact_mod_cast heq ▸ palinRepdigitConcat_lt_ten_pow hd₁9 hd₂9
  have hten_lt_S : (10 : ℝ) ^ (2 * ℓ + m - 1) < (tribonacciLucas n : ℝ) := by
    exact_mod_cast heq ▸ ten_pow_lt_palinRepdigitConcat hd₁ hℓ
  have hα_pos := tribonacciAlpha_pos
  have hlogα_bounds := log_tribonacciAlpha_bounds
  have hlog10_bounds := log10_decimal_bounds
  have hup_pow : tribonacciAlpha ^ (n - 1) < (10 : ℝ) ^ (2 * ℓ + m) :=
    lt_of_le_of_lt hpow_le hS_lt_ten
  have hup_log := Real.log_lt_log (pow_pos hα_pos _) hup_pow
  rw [Real.log_pow, Real.log_pow] at hup_log
  push_cast [Nat.cast_sub hn1] at hup_log
  have hup : (n : ℝ) * Real.log tribonacciAlpha < (2 * (ℓ : ℝ) + m) * Real.log 10 + 1 := by
    linarith only [hup_log, hlogα_bounds.2]
  have hlo_pow : (10 : ℝ) ^ (2 * ℓ + m - 1) < tribonacciAlpha ^ (n + 1) :=
    lt_of_lt_of_le hten_lt_S hpow_lt.le
  have hlo_log := Real.log_lt_log (pow_pos (by norm_num) _) hlo_pow
  have h1le_len : 1 ≤ 2 * ℓ + m := by omega
  rw [Real.log_pow, Real.log_pow] at hlo_log
  push_cast [Nat.cast_sub h1le_len] at hlo_log
  have hlo : (2 * (ℓ : ℝ) + m) * Real.log 10 - 3 < (n : ℝ) * Real.log tribonacciAlpha := by
    linarith only [hlo_log, hlogα_bounds.2, hlog10_bounds.2]
  exact ⟨hlo, hup⟩

/-- **Section 3.2, Step 1 (`\eqref{eq4}` and `\eqref{eq5}`)**: for `n > 500`,
`Γ₁ = (9 / d₁) α^n 10^{-(2ℓ+m)} - 1` is nonzero and satisfies `|Γ₁| < 28 / 10^ℓ`, and
Matveev's theorem yields `ℓ log 10 < 1.52 × 10^{14} (1 + log n)`. -/
theorem step1_linearForm_bound {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let Γ₁ : ℝ :=
      (9 / (d₁ : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) - 1
    Γ₁ ≠ 0 ∧ |Γ₁| < 28 / (10 : ℝ) ^ ℓ ∧
      (ℓ : ℝ) * Real.log 10 < 1.52 * 10 ^ 14 * (1 + Real.log n) := by
  dsimp only
  have hd₁_pos : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
  have hten_pos : (0 : ℝ) < (10 : ℝ) ^ (2 * ℓ + m) := by positivity
  have hbinet := nine_mul_alpha_binet_eq heq
  have hdiff :
      9 * tribonacciAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m) =
        -9 * tribonacciXi n - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m) +
          ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁ := by linarith only [hbinet]
  have hξ_lt1 : |-9 * tribonacciXi n| < 1 := by
    rw [neg_mul, abs_neg]; exact abs_nine_mul_tribonacciXi_lt_one hn
  have hd12_abs : |(d₁ : ℝ) - d₂| ≤ 9 := abs_digit_sub_le_nine hd₁9 hd₂9
  have h10_mono : (10 : ℝ) ^ ℓ ≤ (10 : ℝ) ^ (ℓ + m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd1_le_pow : (d₁ : ℝ) ≤ 9 * (10 : ℝ) ^ (ℓ + m) := by
    have h1 : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ (ℓ + m) := one_le_pow₀ (by norm_num)
    nlinarith only [h1, h2]
  have hdiff_lt : |9 * tribonacciAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)| <
      28 * (10 : ℝ) ^ (ℓ + m) := by
    have htri1 :
        |-9 * tribonacciXi n - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m) +
            ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ - d₁| ≤
          |-9 * tribonacciXi n - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m) +
            ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ| + (d₁ : ℝ) := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_neg, abs_of_nonneg (a := (d₁ : ℝ)) (Nat.cast_nonneg d₁)])
    have htri2 := abs_add_le
      (-9 * tribonacciXi n - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m))
      (((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ)
    have htri3 :
        |-9 * tribonacciXi n - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m)| ≤
          |-9 * tribonacciXi n| + |((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m)| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hm1 : |((d₁ : ℝ) - d₂) * (10 : ℝ) ^ (ℓ + m)| ≤ 9 * (10 : ℝ) ^ (ℓ + m) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (ℓ + m))]
      exact mul_le_mul_of_nonneg_right hd12_abs (by positivity)
    have hm2 : |((d₁ : ℝ) - d₂) * (10 : ℝ) ^ ℓ| ≤ 9 * (10 : ℝ) ^ (ℓ + m) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ ℓ)]
      exact (mul_le_mul_of_nonneg_right hd12_abs (by positivity)).trans
        (by nlinarith only [h10_mono])
    have h1pow : (1 : ℝ) ≤ (10 : ℝ) ^ (ℓ + m) := one_le_pow₀ (by norm_num)
    rw [hdiff]
    linarith only [htri1, htri2, htri3, hξ_lt1, hm1, hm2, hd1_le_pow, h1pow]
  have hΓ_id :
      (9 / (d₁ : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) - 1 =
        (9 * tribonacciAlpha ^ n - (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) /
          ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) := by
    have hpow_z : (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) = ((10 : ℝ) ^ (2 * ℓ + m))⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [zpow_natCast, hpow_z]; field_simp [hd₁_pos.ne', hten_pos.ne']
  have hΓ_ub :
      |(9 / (d₁ : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) - 1| <
        28 / (10 : ℝ) ^ ℓ := by
    rw [hΓ_id, abs_div, abs_of_pos (mul_pos hd₁_pos hten_pos)]
    have hdiv1 := div_lt_div_of_pos_right hdiff_lt (mul_pos hd₁_pos hten_pos)
    have hpow_split : (10 : ℝ) ^ (2 * ℓ + m) = (10 : ℝ) ^ ℓ * (10 : ℝ) ^ (ℓ + m) := by
      rw [← pow_add]; congr 1; omega
    have hdiv2 : 28 * (10 : ℝ) ^ (ℓ + m) / ((d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m)) ≤
        28 / (10 : ℝ) ^ ℓ := by
      rw [hpow_split, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
      have hpos : (0 : ℝ) < (10 : ℝ) ^ ℓ * (10 : ℝ) ^ (ℓ + m) := by positivity
      nlinarith only [h1, hpos]
    exact lt_of_lt_of_le hdiv1 hdiv2
  have hΓ_ne :
      (9 / (d₁ : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) - 1 ≠ 0 := by
    intro h0; rw [hΓ_id, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden
    · have hrat : tribonacciAlpha ^ n = (((d₁ * 10 ^ (2 * ℓ + m) : ℚ) / 9 : ℚ) : ℝ) := by
        push_cast; linarith only [hnum]
      have h1000 : (1000 : ℝ) ≤ (d₁ : ℝ) * (10 : ℝ) ^ (2 * ℓ + m) := by
        have h1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
        have h3 : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ (2 * ℓ + m) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith only [h1, h3]
      have hq_ge : (1 : ℝ) ≤ |((((d₁ * 10 ^ (2 * ℓ + m) : ℚ) / 9 : ℚ) : ℝ))| := by
        push_cast; rw [abs_of_nonneg (by positivity)]; linarith only [h1000]
      exact tribonacciAlpha_pow_ne_rat_of_one_le_abs (by omega) hq_ge hrat
    · linarith only [mul_pos hd₁_pos hten_pos, hden]
  refine ⟨hΓ_ne, hΓ_ub, ?_⟩
  have hlen_lt_n : 2 * ℓ + m < n := by
    have h1 : (10 : ℝ) ^ (2 * ℓ + m - 1) < (tribonacciLucas n : ℝ) := by
      exact_mod_cast heq ▸ ten_pow_lt_palinRepdigitConcat hd₁ hℓ
    have h2 := (tribonacciAlpha_pow_le_and_lt (by omega : 1 ≤ n)).2
    have h3 : tribonacciAlpha ^ (n + 1) < (10 : ℝ) ^ (n - 1) := by
      have hpow184 : tribonacciAlpha ^ (n + 1) < (1.84 : ℝ) ^ (n + 1) :=
        pow_lt_pow_left₀ tribonacciAlpha_lt_184 tribonacciAlpha_pos.le (by omega)
      have hn2 : (1.84 : ℝ) ^ (n + 1) = (1.84 : ℝ) ^ 3 * (1.84 : ℝ) ^ (n - 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow10 : (1.84 : ℝ) ^ (n - 2) ≤ (10 : ℝ) ^ (n - 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hsplit : (10 : ℝ) ^ (n - 1) = 10 * (10 : ℝ) ^ (n - 2) := by
        rw [← pow_succ']; congr 1; omega
      calc tribonacciAlpha ^ (n + 1) < (1.84 : ℝ) ^ (n + 1) := hpow184
        _ = (1.84 : ℝ) ^ 3 * (1.84 : ℝ) ^ (n - 2) := hn2
        _ ≤ (1.84 : ℝ) ^ 3 * (10 : ℝ) ^ (n - 2) := by gcongr
        _ < 10 * (10 : ℝ) ^ (n - 2) := by gcongr; norm_num
        _ = (10 : ℝ) ^ (n - 1) := hsplit.symm
    have hpow : (10 : ℝ) ^ (2 * ℓ + m - 1) < (10 : ℝ) ^ (n - 1) := by linarith only [h1, h2, h3]
    by_contra! hge
    exact hpow.not_ge (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hht, hlog, h16⟩ := step1_A1_bounds hd₁ hd₁9
  have hub : |(((9 : ℚ) / d₁ : ℚ) : ℝ) * tribonacciAlpha ^ (n : ℤ) *
      (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) - 1| ≤ 28 * (10 : ℝ) ^ (-(ℓ : ℝ)) := by
    push_cast; rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv]
    exact hΓ_ub.le
  have hΛ_ne' : (((9 : ℚ) / d₁ : ℚ) : ℝ) * tribonacciAlpha ^ (n : ℤ) *
      (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) - 1 ≠ 0 := by push_cast; exact hΓ_ne
  have hmat := matveev_tribonacci_step (by positivity) (by omega : 1 ≤ n)
    (by rw [abs_of_nonneg (by positivity)])
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hlen_lt_n.le)
    hht hlog h16 (by norm_num) (by norm_num) hΛ_ne' hub
  have hmat_num : Real.log 28 < 4 := by
    have h := Real.log_lt_log (by norm_num) (by norm_num : (28 : ℝ) < 2 ^ (5 : ℕ))
    rw [Real.log_pow] at h; push_cast at h; linarith only [h, log2_decimal_bounds.2]
  have h1n_ge1 : 1 ≤ 1 + Real.log n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith only [Real.log_nonneg this]
  have h1 : (1.14 * 10 ^ 13 : ℝ) * (12 * Real.log 3) <
      1.14 * 10 ^ 13 * (12 * 1.09861229) := by
    have h := log3_decimal_bounds.2; nlinarith only [h]
  have h2 : (1.14 * 10 ^ 13 * (12 * 1.09861229) : ℝ) < 1.52 * 10 ^ 14 - 4 := by norm_num
  have h3 : (1.14 * 10 ^ 13 : ℝ) * (12 * Real.log 3) * (1 + Real.log n) + 4 <
      1.52 * 10 ^ 14 * (1 + Real.log n) := by nlinarith only [h1, h2, h1n_ge1]
  linarith only [hmat, hmat_num, h3]

end Papers.arxiv_2509_05984
