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

public import Papers.arxiv_2509_05984.Step2Reduction

/-!
# Main Classification Theorem (Theorem 1), Final Reduction, and Counterexamples

This module completes the formalization of Mahadi Ddamulira, *"Tribonacci-Lucas numbers that are
palindromic concatenations of two distinct repdigits"* (`arXiv:2509.05984v1`).

1. **Final linear-form inequality**: from `step3_linearForm_bound` and
   `Real.abs_lt_two_mul_of_abs_exp_sub_one_lt`, we derive the corrected Step 3 linear-form
   inequalities (`step3_reduction_ineq_unscaled` and `step3_reduction_ineq`).
2. **Main theorem (Theorem 1)**: combining Step 1 (`ℓ ≤ 56`), Step 2 (`m ≤ 60`), and
   Lemma 6 (`len_log_ten_lt_n_log_alpha`) yields `n ≤ 651` for every solution with
   `n > 500` (`bound_n_le_651`). Cross-checking with the verified low-range search up to `n ≤ 660`
   (`tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660`) rules out all solutions with `n > 500`
   (`no_solution_of_gt_500`) and proves Theorem 1: `S₈ = 131` is the unique
   Tribonacci-Lucas number that is a palindromic concatenation of two distinct repdigits.
3. **Compiling counterexamples**: we record verified counterexamples supporting the notes in
   `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2509_05984.step3_reduction_ineq_unscaled`,
  `Papers.arxiv_2509_05984.step3_reduction_ineq`: Step 3 linear-form inequalities (with corrected
  signs and `/ log α` placement).
* `Papers.arxiv_2509_05984.bound_n_le_651`, `Papers.arxiv_2509_05984.no_solution_of_gt_500`:
  final bound `n ≤ 651` from `ℓ ≤ 56`, `m ≤ 60`, and Lemma 6, ruling out `n > 500`.
* `Papers.arxiv_2509_05984.tribonacciLucas_eq_palinRepdigitConcat_iff`: complete parametric
  classification of Eq. (1).
* `Papers.arxiv_2509_05984.isPalinTwoDistinctRepdigits_tribonacciLucas_iff`,
  `Papers.arxiv_2509_05984.tribonacciLucas_palinTwoDistinctRepdigits_eq_131`,
  `Papers.arxiv_2509_05984.exists_tribonacciLucas_palinTwoDistinctRepdigits`: Theorem 1 and
  concrete `IsPalindromicInBase 10` witness `S₈ = 131`.
* `Papers.arxiv_2509_05984.step1_matveev_const_counterexample`,
  `Papers.arxiv_2509_05984.step3_sign_identity_counterexample`,
  `Papers.arxiv_2509_05984.step2_lll_quad_threshold_impossible`,
  `Papers.arxiv_2509_05984.step3_q98_counterexample`: compiling counterexamples for
  `README.md#formalization-notes`.

## Source correspondence

* Section 1, Theorem 1:
  `isPalinTwoDistinctRepdigits_tribonacciLucas_iff`,
  `tribonacciLucas_palinTwoDistinctRepdigits_eq_131`,
  `tribonacciLucas_eq_palinRepdigitConcat_iff`.
* Section 3.3: `step3_reduction_ineq_unscaled`, `step3_reduction_ineq`,
  `bound_n_le_651`, `no_solution_of_gt_500`.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. Step 3 Linear-Form Inequalities -/

/-- **Section 3.3, Step 3 (unscaled, `lines 664–679`)**: for any solution with `n > 500`,
`|ℓ log 10 - n log α + log((d₁ 10^(ℓ+m) - (d₁ - d₂) 10^m + (d₁ - d₂)) / 9)| < 4 / α^n`. -/
theorem step3_reduction_ineq_unscaled {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let num₃ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ m +
      ((d₁ : ℝ) - d₂)
    |(ℓ : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha + Real.log (num₃ / 9)| <
      4 / tribonacciAlpha ^ n := by
  dsimp only
  obtain ⟨-, hΓ3, -⟩ := step3_linearForm_bound hn hd₁9 hd₂9 hd₁ hℓ hm heq
  set num₃ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ m +
    ((d₁ : ℝ) - d₂)
  have hnum₃_pos : 0 < num₃ := by
    have h10ℓ : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hℓ
    have h10m : (10 : ℝ) ≤ (10 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hm
    have hd1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    have hd19R : (d₁ : ℝ) ≤ 9 := by exact_mod_cast hd₁9
    have hd29R : (d₂ : ℝ) ≤ 9 := by exact_mod_cast hd₂9
    have hd2 : (0 : ℝ) ≤ d₂ := Nat.cast_nonneg d₂
    have hpow : (10 : ℝ) ^ (ℓ + m) = (10 : ℝ) ^ ℓ * (10 : ℝ) ^ m := pow_add 10 ℓ m
    have hden₂ : (9 : ℝ) ≤ (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂) := by nlinarith
    have hid : num₃ = ((d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)) * (10 : ℝ) ^ m +
        ((d₁ : ℝ) - d₂) := by dsimp only [num₃]; rw [hpow]; ring
    rw [hid]; nlinarith
  set z₃ : ℝ := (ℓ : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
    Real.log (num₃ / 9)
  have hexp_eq : Real.exp z₃ =
      (num₃ / 9) * tribonacciAlpha ^ (-(n : ℤ)) * (10 : ℝ) ^ (ℓ : ℤ) := by
    have hz : z₃ = Real.log (num₃ / 9) + Real.log tribonacciAlpha * ((-(n : ℤ) : ℤ) : ℝ) +
        Real.log 10 * ((ℓ : ℤ) : ℝ) := by
      dsimp only [z₃]; push_cast; ring
    rw [hz, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
      ← Real.rpow_def_of_pos tribonacciAlpha_pos,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
      Real.rpow_intCast, Real.rpow_intCast]
  have hαn_gt4 : (4 : ℝ) < tribonacciAlpha ^ n := by
    have h1 : (4 : ℝ) < (1.83 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2 : (1.83 : ℝ) ^ (3 : ℕ) < tribonacciAlpha ^ (3 : ℕ) :=
      pow_lt_pow_left₀ tribonacciAlpha_gt_183 (by norm_num) (by decide)
    have h3 : tribonacciAlpha ^ (3 : ℕ) ≤ tribonacciAlpha ^ n :=
      pow_le_pow_right₀ one_lt_tribonacciAlpha.le (by omega)
    linarith
  have hx_lt : 2 / tribonacciAlpha ^ n < 1 / 2 := by
    rw [div_lt_div_iff₀ (pow_pos tribonacciAlpha_pos n) (by norm_num)]; linarith
  have h := Real.abs_lt_two_mul_of_abs_exp_sub_one_lt hx_lt.le (by rwa [hexp_eq])
  have h2 : 2 * (2 / tribonacciAlpha ^ n) = 4 / tribonacciAlpha ^ n := by ring
  linarith

/-- **Section 3.3, Step 3 (divided by `log α`, `lines 680–683`)**: for any solution with `n > 500`,
`|ℓ κ - n + log((d₁ 10^(ℓ+m) - (d₁ - d₂) 10^m + (d₁ - d₂)) / 9) / log α| <
(4 / log α) * α^(-n)`. -/
theorem step3_reduction_ineq {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let num₃ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ m +
      ((d₁ : ℝ) - d₂)
    |(ℓ : ℝ) * kappa - (n : ℝ) + Real.log (num₃ / 9) / Real.log tribonacciAlpha| <
      (4 / Real.log tribonacciAlpha) * tribonacciAlpha ^ (-(n : ℝ)) := by
  dsimp only
  have hunscaled := step3_reduction_ineq_unscaled hn hd₁9 hd₂9 hd₁ hℓ hm heq
  dsimp only at hunscaled
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  set num₃ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ (ℓ + m) - ((d₁ : ℝ) - d₂) * (10 : ℝ) ^ m +
    ((d₁ : ℝ) - d₂)
  have hdiv : |((ℓ : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
      Real.log (num₃ / 9)) / Real.log tribonacciAlpha| <
      4 / tribonacciAlpha ^ n / Real.log tribonacciAlpha := by
    rw [abs_div, abs_of_pos hlogα_pos]
    exact div_lt_div_of_pos_right hunscaled hlogα_pos
  have hlhs : ((ℓ : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
      Real.log (num₃ / 9)) / Real.log tribonacciAlpha =
      (ℓ : ℝ) * kappa - (n : ℝ) + Real.log (num₃ / 9) / Real.log tribonacciAlpha := by
    rw [kappa_def]; field_simp [hlogα_pos.ne']
  have hrhs : 4 / tribonacciAlpha ^ n / Real.log tribonacciAlpha =
      (4 / Real.log tribonacciAlpha) * tribonacciAlpha ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg tribonacciAlpha_pos.le, Real.rpow_natCast]; ring
  rwa [hlhs, hrhs] at hdiv

/-! ### 2. Final Bound on `n` and Proof of Theorem 1 -/

/-- Every solution `(n, d₁, d₂, ℓ, m)` with `n > 500` satisfies `n ≤ 651`, deduced from
`ℓ ≤ 56`, `m ≤ 60`, and Lemma `\label{l4}`. -/
theorem bound_n_le_651 {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : n ≤ 651 := by
  have hℓ56 : ℓ ≤ 56 := bound_ell_le_56 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq
  have hm60 : m ≤ 60 := bound_m_le_60 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq
  have hl4 := (len_log_ten_lt_n_log_alpha hd₁9 hd₂9 hd₁ hℓ hm heq).2
  have hlogα_gt := log_tribonacciAlpha_gt_0609
  have hlog10_lt : Real.log 10 < 2.30258510 := log10_decimal_bounds.2
  have hlenR : 2 * (ℓ : ℝ) + (m : ℝ) ≤ 172 := by
    have h1 : (ℓ : ℝ) ≤ 56 := by exact_mod_cast hℓ56
    have h2 : (m : ℝ) ≤ 60 := by exact_mod_cast hm60
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) * 0.609 < (n : ℝ) * Real.log tribonacciAlpha :=
    mul_lt_mul_of_pos_left hlogα_gt hn_pos
  have h2 : (2 * (ℓ : ℝ) + (m : ℝ)) * Real.log 10 ≤ 172 * 2.30258510 :=
    mul_le_mul hlenR hlog10_lt.le (Real.log_nonneg (by norm_num)) (by norm_num)
  have hn_lt652 : (n : ℝ) < 652 := by linarith
  have hn_nat : n < 652 := by exact_mod_cast hn_lt652
  omega

/-- There are no solutions `(n, d₁, d₂, ℓ, m)` to Eq. `\eqref{eq1}` with `n > 500`. -/
theorem no_solution_of_gt_500 {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : False := by
  have hn651 : n ≤ 651 := bound_n_le_651 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq
  have hsol := (tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660 (by omega)
    hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm).mp heq
  omega

/-- **Theorem 1 (`\label{thm1x}`, parametric classification)**: the Diophantine equation
`S_n = palinRepdigitConcat d₁ d₂ ℓ m` (`1 ≤ d₁ ≤ 9`, `0 ≤ d₂ ≤ 9`, `d₁ ≠ d₂`, `ℓ, m ≥ 1`) has the
unique solution `(n, d₁, d₂, ℓ, m) = (8, 1, 3, 1, 1)`. -/
theorem tribonacciLucas_eq_palinRepdigitConcat_iff {n d₁ d₂ ℓ m : ℕ}
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂)
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m ↔
      n = 8 ∧ d₁ = 1 ∧ d₂ = 3 ∧ ℓ = 1 ∧ m = 1 := by
  by_cases hn : n ≤ 500
  · exact tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_500 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm
  · constructor
    · intro heq; exact (no_solution_of_gt_500 (by omega) hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq).elim
    · rintro ⟨rfl, -⟩; omega

/-- **Theorem 1**: `S_n` is a palindromic concatenation of two distinct repdigits
if and only if `n = 8` (giving `S₈ = 131`). -/
theorem isPalinTwoDistinctRepdigits_tribonacciLucas_iff {n : ℕ} :
    IsPalinTwoDistinctRepdigits (tribonacciLucas n) ↔ n = 8 := by
  rw [isPalinTwoDistinctRepdigits_iff]
  constructor
  · rintro ⟨d₁, d₂, ℓ, m, hd₁9, hd₂9, hd₁, hd₁₂, hℓ, hm, heq⟩
    exact ((tribonacciLucas_eq_palinRepdigitConcat_iff hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm).mp heq).1
  · rintro rfl
    exact ⟨1, 3, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide, by rfl⟩

/-- **Theorem 1 (`\label{thm1x}`, value form)**: the unique Tribonacci-Lucas number that is a
palindromic concatenation of two distinct repdigits is `S₈ = 131`. -/
theorem tribonacciLucas_palinTwoDistinctRepdigits_eq_131 {n : ℕ}
    (h : IsPalinTwoDistinctRepdigits (tribonacciLucas n)) :
    n = 8 ∧ tribonacciLucas n = 131 := by
  have h8 : n = 8 := isPalinTwoDistinctRepdigits_tribonacciLucas_iff.mp h
  exact ⟨h8, h8 ▸ tribonacciLucas_eight⟩

/-- Concrete non-vacuity witness for Theorem 1: `S₈ = 131` satisfies
`IsPalinTwoDistinctRepdigits` and `IsPalindromicInBase 10`, and its base-10 digit list is a
palindrome. -/
theorem exists_tribonacciLucas_palinTwoDistinctRepdigits :
    ∃ n : ℕ, IsPalinTwoDistinctRepdigits (tribonacciLucas n) ∧
      IsPalindromicInBase 10 (tribonacciLucas n) ∧
      tribonacciLucas n = 131 ∧ (Nat.digits 10 (tribonacciLucas n)).Palindrome := by
  have hpal2 : IsPalinTwoDistinctRepdigits (tribonacciLucas 8) :=
    isPalinTwoDistinctRepdigits_tribonacciLucas_iff.mpr rfl
  have hpal10 : IsPalindromicInBase 10 (tribonacciLucas 8) :=
    isPalindromicInBase_of_isPalinTwoDistinctRepdigits hpal2
  refine ⟨8, hpal2, hpal10, tribonacciLucas_eight, ?_⟩
  have heq : tribonacciLucas 8 = palinRepdigitConcat 1 3 1 1 := by rfl
  rw [heq]
  exact palindrome_digits_palinRepdigitConcat (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

/-- **Source erratum counterexample (Section 3.2, `line 336`)**: the Step 1 numerical evaluation of
Theorem `\label{thm1}` states `7.17 × 10¹³`, whereas the full Matveev factor (including
`1 + log 3`) strictly exceeds `1.50 × 10¹⁴ > 7.17 × 10¹³`. -/
theorem step1_matveev_const_counterexample :
    (7.17 * 10 ^ 13 : ℝ) <
      1.4 * (30 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (4.5 : ℝ) * (3 : ℝ) ^ (2 : ℕ) *
        (1 + Real.log 3) * (12 * Real.log 3) * Real.log tribonacciAlpha * (3 * Real.log 10) := by
  have h3rpow : (3 : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
    rw [show (4.5 : ℝ) = ((4 : ℕ) : ℝ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]; norm_num
  have hsqrt3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog3 : (1.0986 : ℝ) < Real.log 3 := by linarith [log3_decimal_bounds.1]
  have hlog10 : (2.3025 : ℝ) < Real.log 10 := by linarith [log10_decimal_bounds.1]
  have hlogα := log_tribonacciAlpha_gt_0609
  rw [h3rpow]
  have h1 : (1.4 : ℝ) * 30 ^ (6 : ℕ) * (81 * 1.732) * 3 ^ (2 : ℕ) <
      1.4 * (30 : ℝ) ^ (6 : ℕ) * (81 * Real.sqrt 3) * (3 : ℝ) ^ (2 : ℕ) := by nlinarith
  have h2 : ((1.4 : ℝ) * 30 ^ (6 : ℕ) * (81 * 1.732) * 3 ^ (2 : ℕ)) * (1 + 1.0986) <
      1.4 * (30 : ℝ) ^ (6 : ℕ) * (81 * Real.sqrt 3) * (3 : ℝ) ^ (2 : ℕ) * (1 + Real.log 3) := by
    nlinarith
  have h3 : ((1.4 : ℝ) * 30 ^ (6 : ℕ) * (81 * 1.732) * 3 ^ (2 : ℕ)) * (1 + 1.0986) *
      (12 * 1.0986) <
      1.4 * (30 : ℝ) ^ (6 : ℕ) * (81 * Real.sqrt 3) * (3 : ℝ) ^ (2 : ℕ) * (1 + Real.log 3) *
        (12 * Real.log 3) := by nlinarith
  have h4 : ((1.4 : ℝ) * 30 ^ (6 : ℕ) * (81 * 1.732) * 3 ^ (2 : ℕ)) * (1 + 1.0986) *
      (12 * 1.0986) * 0.609 <
      1.4 * (30 : ℝ) ^ (6 : ℕ) * (81 * Real.sqrt 3) * (3 : ℝ) ^ (2 : ℕ) * (1 + Real.log 3) *
        (12 * Real.log 3) * Real.log tribonacciAlpha := by nlinarith
  have h5 : ((1.4 : ℝ) * 30 ^ (6 : ℕ) * (81 * 1.732) * 3 ^ (2 : ℕ)) * (1 + 1.0986) *
      (12 * 1.0986) * 0.609 * (3 * 2.3025) <
      1.4 * (30 : ℝ) ^ (6 : ℕ) * (81 * Real.sqrt 3) * (3 : ℝ) ^ (2 : ℕ) * (1 + Real.log 3) *
        (12 * Real.log 3) * Real.log tribonacciAlpha * (3 * Real.log 10) := by nlinarith
  have hnum : (7.17 * 10 ^ 13 : ℝ) <
      ((1.4 : ℝ) * 30 ^ (6 : ℕ) * (81 * 1.732) * 3 ^ (2 : ℕ)) * (1 + 1.0986) *
        (12 * 1.0986) * 0.609 * (3 * 2.3025) := by norm_num
  linarith

/-- **Source erratum counterexample (Section 3.2, `line 448`)**: on the solution
`S₈ = 131 = palinRepdigitConcat 1 3 1 1` (and for every solution of Eq. `\eqref{eq3}` with
`d₁ ≠ d₂` and `m ≥ 1`), replacing the inner factor by the source paper's sign-inverted expression
`d₁ 10^(ℓ+m) + (d₁ - d₂) 10^m - (d₁ - d₂)` violates both the equality at `line 448` and the bound
`< 10` at `line 449`. -/
theorem step3_sign_identity_counterexample :
    tribonacciLucas 8 = palinRepdigitConcat 1 3 1 1 ∧
      (10 : ℝ) <
        |9 * tribonacciAlpha ^ (8 : ℕ) -
          ((1 : ℝ) * (10 : ℝ) ^ (1 + 1) + ((1 : ℝ) - 3) * (10 : ℝ) ^ (1 : ℕ) - ((1 : ℝ) - 3)) *
            (10 : ℝ) ^ (1 : ℕ)| ∧
      |9 * tribonacciAlpha ^ (8 : ℕ) -
          ((1 : ℝ) * (10 : ℝ) ^ (1 + 1) + ((1 : ℝ) - 3) * (10 : ℝ) ^ (1 : ℕ) - ((1 : ℝ) - 3)) *
            (10 : ℝ) ^ (1 : ℕ)| ≠
        |-9 * tribonacciXi 8 - 1| := by
  have hS8 : (tribonacciLucas 8 : ℝ) = 131 := by rw [tribonacciLucas_eight]; norm_num
  have hα8 : 9 * tribonacciAlpha ^ (8 : ℕ) = 1179 - 9 * tribonacciXi 8 := by
    have h := tribonacciXi_def 8
    linarith [hS8]
  have hξ8 : |tribonacciXi 8| < 1 := by
    have hle := abs_tribonacciXi_le (n := 8) (by decide)
    have h4 : ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast] at hle
    have hpow : (1.83 : ℝ) ^ (4 : ℕ) < tribonacciAlpha ^ (4 : ℕ) :=
      pow_lt_pow_left₀ tribonacciAlpha_gt_183 (by norm_num) (by decide)
    have h183 : (2 : ℝ) < 1.83 ^ (4 : ℕ) := by norm_num
    have h2lt : (2 : ℝ) < tribonacciAlpha ^ (4 : ℕ) := h183.trans hpow
    have hdiv : 2 / tribonacciAlpha ^ (4 : ℕ) < 1 :=
      (div_lt_one (pow_pos tribonacciAlpha_pos 4)).mpr h2lt
    linarith
  have h9ξ : |9 * tribonacciXi 8| < 9 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
  have h9ξ_bounds := abs_lt.mp h9ξ
  have hval :
      9 * tribonacciAlpha ^ (8 : ℕ) -
          ((1 : ℝ) * (10 : ℝ) ^ (1 + 1) + ((1 : ℝ) - 3) * (10 : ℝ) ^ (1 : ℕ) - ((1 : ℝ) - 3)) *
            (10 : ℝ) ^ (1 : ℕ) =
        359 - 9 * tribonacciXi 8 := by
    rw [hα8]; ring
  have hgt10 : (10 : ℝ) < |359 - 9 * tribonacciXi 8| := by
    rw [abs_of_pos (by linarith)]; linarith
  have hne : |359 - 9 * tribonacciXi 8| ≠ |-9 * tribonacciXi 8 - 1| := by
    have hrhs : |-9 * tribonacciXi 8 - 1| < 10 := by
      rw [abs_lt]; constructor <;> linarith
    have hlhs : (350 : ℝ) < |359 - 9 * tribonacciXi 8| := by
      rw [abs_of_pos (by linarith)]; linarith
    linarith
  exact ⟨by rfl, by rwa [hval], by rwa [hval]⟩

/-- **Source erratum counterexample (Section 3.3, `lines 654–656`)**: for every `ℤ`-basis
`(v₁, v₂)` of the LLL approximation lattice at `C = 10¹¹⁰`, `d_Λ² < 10¹¹⁰` whereas the quadratic
parameter `T = (1 + X₁² + X₂²) / 2` at `X₁ = 1.8 × 10⁵⁰`, `X₂ = 6.6 × 10⁵⁰` satisfies
`T² + X₁² > 5 × 10²⁰²`, so `d_Λ² ≥ T² + X₁²` never holds. -/
theorem step2_lll_quad_threshold_impossible (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hbasis : IsZBasis2D
      (lllApproxLattice ((10 : ℝ) ^ 110) (Real.log 10) (Real.log tribonacciAlpha)) v₁ v₂) :
    lllDistParam v₁ v₂ ^ 2 <
      lllQuadParamT (18 * 10 ^ 49) (66 * 10 ^ 49) ^ 2 + ((18 * 10 ^ 49 : ℕ) : ℝ) ^ 2 := by
  have hle := lllDistParam_sq_le_abs_round hbasis
  rw [round_lllC110_mul_logAlpha] at hle
  have hb2_lt : (|lllB2| : ℝ) < (10 : ℝ) ^ 110 := by
    have hZ : |lllB2| < (10 : ℤ) ^ 110 := by decide
    have hR := Int.cast_lt (R := ℝ).mpr hZ
    simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hR
  have hT_gt : (10 : ℝ) ^ 110 <
      lllQuadParamT (18 * 10 ^ 49) (66 * 10 ^ 49) ^ 2 + ((18 * 10 ^ 49 : ℕ) : ℝ) ^ 2 := by
    rw [lllQuadParamT_def]; push_cast; norm_num
  linarith

/-- **Source erratum counterexample (Section 3.3, `line 688`)**: at the 98th convergent `p₉₈ / q₉₈`
with `M = 10⁵¹`, the tuple `(d₁, d₂, ℓ, m) = (9, 8, 56, 1)` gives `ε = ‖μ₃ q₉₈‖ - 10⁵¹ ‖κ q₉₈‖ < 0`
both for the corrected `num₃ = 9 · 10⁵⁷ - 10 + 1` and for the source paper's sign-inverted
`num₃' = 9 · 10⁵⁷ + 10 - 1`. -/
theorem step3_q98_counterexample :
    let num₃ : ℝ := 9 * (10 : ℝ) ^ 57 - (9 - 8) * (10 : ℝ) ^ 1 + (9 - 8)
    let num₃' : ℝ := 9 * (10 : ℝ) ^ 57 + (9 - 8) * (10 : ℝ) ^ 1 - (9 - 8)
    Real.distInt (Real.log (num₃ / 9) / Real.log tribonacciAlpha *
        ((kappa.convergent 98).den : ℝ)) -
      ((10 ^ 51 : ℕ) : ℝ) *
        Real.distInt (kappa * ((kappa.convergent 98).den : ℝ)) < 0 ∧
    Real.distInt (Real.log (num₃' / 9) / Real.log tribonacciAlpha *
        ((kappa.convergent 98).den : ℝ)) -
      ((10 ^ 51 : ℕ) : ℝ) *
        Real.distInt (kappa * ((kappa.convergent 98).den : ℝ)) < 0 := by
  dsimp only
  rw [kappa_convergent_98_den]
  have hq98_lt : (kappaQ98 : ℝ) < 1.05 * (10 : ℝ) ^ 52 := by
    have hR : (100 : ℝ) * (kappaQ98 : ℝ) < 105 * (10 : ℝ) ^ 52 := by
      exact_mod_cast (by decide : 100 * kappaQ98 < 105 * 10 ^ 52)
    linarith
  have hlogα_gt := log_tribonacciAlpha_gt_0609
  have hK98_lt : (kappaQ98 : ℝ) / Real.log tribonacciAlpha < 2 * (10 : ℝ) ^ 52 := by
    rw [div_lt_iff₀ (Real.log_pos one_lt_tribonacciAlpha)]; linarith
  have hK98_pos : 0 < (kappaQ98 : ℝ) / Real.log tribonacciAlpha :=
    div_pos (by exact_mod_cast (by decide : 0 < kappaQ98)) (Real.log_pos one_lt_tribonacciAlpha)
  have hM1 : (33 : ℝ) / 1000 ≤
      ((10 ^ 51 : ℕ) : ℝ) * Real.distInt (kappa * (kappaQ98 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left distInt_kappa_mul_q98_ge
      (by positivity : (0 : ℝ) ≤ ((10 ^ 51 : ℕ) : ℝ))
    have h2 : ((10 ^ 51 : ℕ) : ℝ) * (330 / (10 : ℝ) ^ 55) = 33 / 1000 := by push_cast; norm_num
    linarith
  have hstep (s : ℝ) (hs_abs : |s| = 1 / (10 : ℝ) ^ 57) :
      Real.distInt
          (Real.log ((10 : ℝ) ^ 57 * (1 - s)) / Real.log tribonacciAlpha * (kappaQ98 : ℝ)) <
        1 / 1000 := by
    have hs_lt : |s| < 1 := by rw [hs_abs]; norm_num
    have h1s : 0 < 1 - s := by have := (abs_lt.mp hs_lt).2; linarith
    have hlog_eq :
        Real.log ((10 : ℝ) ^ 57 * (1 - s)) / Real.log tribonacciAlpha * (kappaQ98 : ℝ) -
            (57 * kappaP98 : ℤ) =
          57 * (kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ)) +
          ((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * Real.log (1 - s) := by
      rw [Real.log_mul (by positivity) h1s.ne', Real.log_pow, kappa_def]; push_cast; ring
    have hlog1s : |Real.log (1 - s)| ≤ |s| / (1 - |s|) := by
      have h := abs_log_one_sub_add_sum_le hs_lt 0
      simpa only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one,
        Nat.cast_zero, one_mul] using h
    have hs_ub : |s| / (1 - |s|) < 2 / (10 : ℝ) ^ 57 := by rw [hs_abs]; norm_num
    calc Real.distInt (Real.log ((10 : ℝ) ^ 57 * (1 - s)) /
            Real.log tribonacciAlpha * (kappaQ98 : ℝ))
        ≤ |Real.log ((10 : ℝ) ^ 57 * (1 - s)) / Real.log tribonacciAlpha * (kappaQ98 : ℝ) -
            (57 * kappaP98 : ℤ)| := Real.distInt_le_abs_sub_int _ (57 * kappaP98)
      _ ≤ |57 * (kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ))| +
          |((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * Real.log (1 - s)| := by
          rw [hlog_eq]; exact abs_add_le _ _
      _ = 57 * |kappa * (kappaQ98 : ℝ) - (kappaP98 : ℝ)| +
          ((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * |Real.log (1 - s)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 57), abs_of_pos hK98_pos]
      _ ≤ 57 * (331 / (10 : ℝ) ^ 55) + (2 * (10 : ℝ) ^ 52) * (2 / (10 : ℝ) ^ 57) := by
          have h1 := mul_le_mul_of_nonneg_left kappa_convergent_98_err (by norm_num : (0 : ℝ) ≤ 57)
          have h2 : ((kappaQ98 : ℝ) / Real.log tribonacciAlpha) * |Real.log (1 - s)| ≤
              (2 * (10 : ℝ) ^ 52) * (2 / (10 : ℝ) ^ 57) :=
            mul_le_mul hK98_lt.le (hlog1s.trans hs_ub.le) (abs_nonneg _) (by positivity)
          linarith
      _ < 1 / 1000 := by norm_num
  have h1 : (9 * (10 : ℝ) ^ 57 - (9 - 8) * (10 : ℝ) ^ 1 + (9 - 8)) / 9 =
      (10 : ℝ) ^ 57 * (1 - 1 / (10 : ℝ) ^ 57) := by field_simp; ring
  have h2 : (9 * (10 : ℝ) ^ 57 + (9 - 8) * (10 : ℝ) ^ 1 - (9 - 8)) / 9 =
      (10 : ℝ) ^ 57 * (1 - -(1 / (10 : ℝ) ^ 57)) := by field_simp; ring
  have hb1 := hstep (1 / (10 : ℝ) ^ 57) (abs_of_pos (by positivity))
  have hb2 := hstep (-(1 / (10 : ℝ) ^ 57)) (by rw [abs_neg, abs_of_pos (by positivity)])
  rw [h1, h2]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2509_05984
