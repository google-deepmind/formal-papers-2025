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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2509_05984.InitialBounds
public import Papers.arxiv_2509_05984.KappaContinuedFraction
public import Papers.arxiv_2509_05984.LLLandBootstrap

import Papers.arxiv_2509_05984.WeilHeightAndLegendre

/-!
# Section 3.3 Bound Reductions: Step 1 (`ℓ ≤ 56`) and Step 2 LLL Case `(1, 0, 1)`

This module formalizes the first part of Section 3.3 of Mahadi Ddamulira, *"Tribonacci-Lucas
numbers that are palindromic concatenations of two distinct repdigits"* (`arXiv:2509.05984`):

1. **Step 1 reduction (`ℓ ≤ 56`)**: from `step1_linearForm_bound` and
   `Real.abs_lt_two_mul_of_abs_exp_sub_one_lt`, we derive Eq. `\eqref{kala}`, apply
   Dujella--Pethő reduction (`dujellaPetho_rpow_lt_log_div`) at the 98th convergent
   `p₉₈ / q₉₈` of `κ` for `1 ≤ d₁ ≤ 8` and Legendre's criterion (`legendre_lower_bound_of_lt_den`)
   with `a(M) = 44` for `d₁ = 9`, establishing `ℓ ≤ 56` for every solution with `n > 500`.
2. **Step 2 linear-form inequality and the `(d₁, d₂, ℓ) = (1, 0, 1)` LLL case**: we derive
   Eq. `\eqref{kala2}`, exhibit an explicit LLL-reduced `ℤ`-basis `(lllV1, lllV2)` of the
   two-dimensional lattice `lllApproxLattice (10¹¹⁰) (Real.log 10) (Real.log α)`, instantiate the
   upstream `InnerProductSpace.IsLLLReducedBasis` and `ZLattice.IsLovaszReduced` predicates
   (`isLLLReducedBasis_tribonacciLLL`, `isLovaszReduced_tribonacciLLL`), and apply Cohen's
   Proposition 2.3.20 (`cohen_lll_linearForm_lower_bound`) to prove `m ≤ 56` in the degenerate
   case `(d₁, d₂, ℓ) = (1, 0, 1)`.

## Main declarations

* `Papers.arxiv_2509_05984.distInt_ge_of_shift_enclosure`: nearest-integer distance lower bound
  from a shifted fixed-point interval enclosure.
* `Papers.arxiv_2509_05984.dujellaPethoEps`, `Papers.arxiv_2509_05984.dujellaPetho_rpow_lt_log_div`:
  Dujella--Pethő reduction lemma (Lemma `\label{DP}`, Lemma 5a of Dujella--Pethő 1998).
* `Papers.arxiv_2509_05984.step1_reduction_ineq`: Step 1 linear-form inequality `\eqref{kala}`.
* `Papers.arxiv_2509_05984.step1_bound_ell_of_ne_nine`: Dujella--Pethő bound `ℓ ≤ 56` for
  `1 ≤ d₁ ≤ 8`.
* `Papers.arxiv_2509_05984.step1_bound_ell_of_eq_nine`: Legendre bound `ℓ ≤ 54` for `d₁ = 9`.
* `Papers.arxiv_2509_05984.bound_ell_le_56`: combined Step 1 bound `ℓ ≤ 56` for all `n > 500`.
* `Papers.arxiv_2509_05984.step2_reduction_ineq_unscaled`,
  `Papers.arxiv_2509_05984.step2_reduction_ineq`: Step 2 linear-form inequalities `\eqref{kala2}`.
* `Papers.arxiv_2509_05984.lllV1`, `Papers.arxiv_2509_05984.lllV2`,
  `Papers.arxiv_2509_05984.isLLLReducedBasis2D_tribonacciLLL`,
  `Papers.arxiv_2509_05984.isLLLReducedBasis_tribonacciLLL`,
  `Papers.arxiv_2509_05984.isLovaszReduced_tribonacciLLL`,
  `Papers.arxiv_2509_05984.step2_bound_m_case_1_0_1`: certified LLL basis at `C = 10¹¹⁰`,
  upstream LLL/Lovász bridge instances, and bound `m ≤ 56` for `(d₁, d₂, ℓ) = (1, 0, 1)`.

## Source correspondence

* Section 3.3 (`lines 561–605`): `step1_reduction_ineq`,
  `step1_bound_ell_of_ne_nine`, `step1_bound_ell_of_eq_nine`, `bound_ell_le_56`.
* Section 3.3 (`lines 609–661`):
  `step2_reduction_ineq_unscaled`, `step2_reduction_ineq`, `lllV1`, `lllV2`,
  `isLLLReducedBasis2D_tribonacciLLL`, `isLLLReducedBasis_tribonacciLLL`,
  `isLovaszReduced_tribonacciLLL`, `step2_bound_m_case_1_0_1`.

## Formalization Notes

* In Section 3.3 (`lines 627, 631`), dividing `\eqref{kala2}` by `log α` places `/ log α` inside
  the outer logarithm rather than outside; `step2_reduction_ineq` uses the correct quotient
  `Real.log (den₂ / 9) / Real.log α`.
* In Section 3.3 (`lines 654–661`), at `C = 10¹¹⁰` any `ℤ`-basis satisfies `d_Λ² ≤ |⌊10¹¹⁰ log α⌉|
  < 10¹¹⁰` (`lllDistParam_sq_le_abs_round`), so `d_Λ = 5.10 × 10¹⁰⁹` and the quadratic threshold
  `T = (1 + X₁² + X₂²) / 2` cannot hold; applying Cohen's Proposition 2.3.20
  (`cohen_lll_linearForm_lower_bound`) with `T = (1 + X₁ + X₂) / 2` to the reduced basis
  `(lllV1, lllV2)` yields `d_Λ ≥ 7 × 10⁵⁴` and `m ≤ 56`.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. Shifted Enclosure Helper for `Real.distInt` -/

/-- If `x - n ∈ [rLo / S, rHi / S]` for an integer `n` and `T ≤ rLo`, `rHi ≤ S - T` with `0 < S`,
then `T / S ≤ Real.distInt x`. -/
theorem distInt_ge_of_shift_enclosure {x : ℝ} {n rLo rHi S T : ℤ}
    (hS : 0 < S) (hlo : (rLo : ℝ) / S ≤ x - n) (hhi : x - n ≤ (rHi : ℝ) / S)
    (hT_lo : T ≤ rLo) (hT_hi : rHi ≤ S - T) :
    (T : ℝ) / S ≤ Real.distInt x := by
  rw [Real.distInt_def]
  set k : ℤ := round x - n
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hTloR : (T : ℝ) / S ≤ (rLo : ℝ) / S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hT_lo) hSR.le
  have hThiR : (rHi : ℝ) / S ≤ 1 - (T : ℝ) / S := by
    have h1 : (rHi : ℝ) ≤ (S : ℝ) - (T : ℝ) := by exact_mod_cast hT_hi
    rw [div_le_iff₀ hSR]; field_simp [hSR.ne']; linarith
  have hx_sub : x - (round x : ℝ) = (x - n) - (k : ℝ) := by push_cast [k]; ring
  rw [hx_sub]
  rcases le_or_gt k 0 with hk0 | hk1
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    exact (by linarith : (T : ℝ) / S ≤ (x - n) - (k : ℝ)).trans (le_abs_self _)
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact (by linarith : (T : ℝ) / S ≤ -((x - n) - (k : ℝ))).trans (neg_le_abs _)

/-- Dujella--Pethő separation parameter `ε(M, τ, μ, q) = ‖μ q‖ - M ‖τ q‖`. -/
noncomputable def dujellaPethoEps (M : ℕ) (τ μ : ℝ) (q : ℕ) : ℝ :=
  Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q)

theorem dujellaPethoEps_def (M : ℕ) (τ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M τ μ q = Real.distInt (μ * q) - (M : ℝ) * Real.distInt (τ * q) := by rfl

/-- **Lemma `\label{DP}` (Dujella--Pethő 1998, Lemma 5a)**: if `q > 0`, `B > 1`,
`ε := dujellaPethoEps M τ μ q > 0`, `|m| ≤ M`, and `|m τ - n + μ| < A * B ^ (-κ)`, then
`κ < log (A * q / ε) / log B`. -/
theorem dujellaPetho_rpow_lt_log_div {M q : ℕ} (hq : 0 < q)
    {τ μ A B κ : ℝ} (hB : 1 < B) (hε : 0 < dujellaPethoEps M τ μ q)
    {m n : ℤ} (hm : m.natAbs ≤ M) (h : |(m : ℝ) * τ - n + μ| < A * B ^ (-κ)) :
    κ < Real.log (A * q / dujellaPethoEps M τ μ q) / Real.log B := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hB_pos : 0 < B := by linarith
  set p : ℤ := round (τ * q)
  set k : ℤ := n * q - m * p
  have hsub : μ * q - (k : ℝ) = ((m : ℝ) * τ - n + μ) * q - (m : ℝ) * (τ * q - p) := by
    push_cast [k]; ring
  have hdist_le : Real.distInt (μ * q) ≤
      |(m : ℝ) * τ - n + μ| * q + (M : ℝ) * Real.distInt (τ * q) := by
    have h1 := Real.distInt_le_abs_sub_int (μ * q) k
    have h2 : |((m : ℝ) * τ - n + μ) * q - (m : ℝ) * (τ * q - p)| ≤
        |((m : ℝ) * τ - n + μ) * q| + |(m : ℝ) * (τ * q - p)| := abs_sub _ _
    have h3 : |((m : ℝ) * τ - n + μ) * q| = |(m : ℝ) * τ - n + μ| * q := by
      rw [abs_mul, abs_of_pos hqR]
    have hmR : |(m : ℝ)| ≤ (M : ℝ) := by
      have : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [this]
      exact_mod_cast hm
    have h4 : |(m : ℝ) * (τ * q - p)| ≤ (M : ℝ) * Real.distInt (τ * q) := by
      rw [abs_mul, ← Real.distInt_def (τ * q)]
      exact mul_le_mul_of_nonneg_right hmR (by rw [Real.distInt_def]; exact abs_nonneg _)
    rw [hsub] at h1
    linarith
  have hε_lt : dujellaPethoEps M τ μ q < A * q * B ^ (-κ) := by
    have hmul := mul_lt_mul_of_pos_right h hqR
    rw [dujellaPethoEps_def]
    linarith
  have hrpow_pos : 0 < B ^ κ := Real.rpow_pos_of_pos hB_pos κ
  have hmul_pos : dujellaPethoEps M τ μ q * B ^ κ < A * q := by
    have h1 := mul_lt_mul_of_pos_right hε_lt hrpow_pos
    have hcancel : A * q * B ^ (-κ) * B ^ κ = A * q := by
      rw [mul_assoc, ← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rwa [hcancel] at h1
  have hrpow_lt : B ^ κ < A * q / dujellaPethoEps M τ μ q :=
    (lt_div_iff₀ hε).mpr (by linarith)
  have hlog_lt := Real.log_lt_log hrpow_pos hrpow_lt
  rw [Real.log_rpow hB_pos] at hlog_lt
  exact (lt_div_iff₀ (Real.log_pos hB)).mpr hlog_lt

/-! ### 2. Step 1 Bound Reduction (`ℓ ≤ 56`) -/

/-- **Section 3.3, Eq. `\eqref{kala}`**: for any solution with `n > 500` and `ℓ ≥ 2`,
`|(2ℓ + m) κ - n + log(d₁ / 9) / log α| < (56 / log α) * 10^(-ℓ)`. -/
theorem step1_reduction_ineq {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ2 : 2 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    |((2 * ℓ + m : ℕ) : ℝ) * kappa - (n : ℝ) +
        Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha| <
      (56 / Real.log tribonacciAlpha) * (10 : ℝ) ^ (-(ℓ : ℝ)) := by
  obtain ⟨-, hΓ1, -⟩ := step1_linearForm_bound hn hd₁9 hd₂9 hd₁ (by omega) hm heq
  set z₁ : ℝ := ((2 * ℓ + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
    Real.log ((d₁ : ℝ) / 9)
  have hd₁_pos : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
  have hα_pos : 0 < tribonacciAlpha := tribonacciAlpha_pos
  have hexp_eq : Real.exp (-z₁) =
      (9 / (d₁ : ℝ)) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-(2 * (ℓ : ℤ) + m)) := by
    have hz : -z₁ = Real.log (9 / (d₁ : ℝ)) + Real.log tribonacciAlpha * (n : ℝ) +
        Real.log 10 * (((-(2 * (ℓ : ℤ) + m)) : ℤ) : ℝ) := by
      simp only [z₁, Real.log_div (by norm_num : (9 : ℝ) ≠ 0) hd₁_pos.ne',
        Real.log_div hd₁_pos.ne' (by norm_num : (9 : ℝ) ≠ 0)]
      push_cast; ring
    rw [hz, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
      ← Real.rpow_def_of_pos hα_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
      Real.rpow_natCast, Real.rpow_intCast, zpow_natCast]
  have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
    simpa [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hℓ2
  have hx_lt : 28 / (10 : ℝ) ^ ℓ < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hz₁_lt : |z₁| < 56 / (10 : ℝ) ^ ℓ := by
    have h := Real.abs_lt_two_mul_of_abs_exp_sub_one_lt hx_lt.le (by rwa [hexp_eq])
    rw [abs_neg] at h
    have h2 : 2 * (28 / (10 : ℝ) ^ ℓ) = 56 / (10 : ℝ) ^ ℓ := by ring
    linarith
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hdiv : |z₁ / Real.log tribonacciAlpha| <
      56 / (10 : ℝ) ^ ℓ / Real.log tribonacciAlpha := by
    rw [abs_div, abs_of_pos hlogα_pos]
    exact div_lt_div_of_pos_right hz₁_lt hlogα_pos
  have hlhs : z₁ / Real.log tribonacciAlpha = ((2 * ℓ + m : ℕ) : ℝ) * kappa - (n : ℝ) +
      Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha := by
    rw [kappa_def]; dsimp only [z₁]; field_simp [hlogα_pos.ne']
  have hrhs : 56 / (10 : ℝ) ^ ℓ / Real.log tribonacciAlpha =
      (56 / Real.log tribonacciAlpha) * (10 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
  rwa [hlhs, hrhs] at hdiv

private lemma distInt_logDigitDivNine_mul_q98_ge_of_shift {d : ℕ} {nSh rLo rHi : ℤ}
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hlo : (nSh * (10 : ℤ) ^ 8 + rLo) * logAlphaLo130 ≤
      logDigitDivNineLo130 d * (kappaQ98 : ℤ) * (10 : ℤ) ^ 8)
    (hhi : logDigitDivNineHi130 d * (kappaQ98 : ℤ) * (10 : ℤ) ^ 8 ≤
      (nSh * (10 : ℤ) ^ 8 + rHi) * logAlphaHi130)
    (hnonpos : logDigitDivNineHi130 d ≤ 0)
    (hTlo : 3535641 ≤ rLo) (hThi : rHi ≤ (10 : ℤ) ^ 8 - 3535641) :
    (3535641 : ℝ) / (10 : ℝ) ^ 8 ≤
      Real.distInt (Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ98 : ℝ)) := by
  obtain ⟨hdl, hdu⟩ := logDigitDivNine_enclosure_130 hd1 hd9
  obtain ⟨hαl, hαu⟩ := logAlpha_enclosure_130
  have hS : (0 : ℝ) < logScale130 := by exact_mod_cast logScale130_pos
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hαLo_pos : (0 : ℝ) < logAlphaLo130 := by exact_mod_cast (by decide : 0 < logAlphaLo130)
  have hαHi_pos : (0 : ℝ) < logAlphaHi130 := by exact_mod_cast (by decide : 0 < logAlphaHi130)
  have hdu_np : Real.log ((d : ℝ) / 9) ≤ 0 :=
    hdu.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnonpos) hS.le)
  have hq_nn : (0 : ℝ) ≤ (kappaQ98 : ℝ) := Nat.cast_nonneg _
  have hloR : ((nSh : ℝ) * (10 : ℝ) ^ 8 + rLo) * logAlphaLo130 ≤
      (logDigitDivNineLo130 d : ℝ) * (kappaQ98 : ℝ) * (10 : ℝ) ^ 8 := by exact_mod_cast hlo
  have hhiR : (logDigitDivNineHi130 d : ℝ) * (kappaQ98 : ℝ) * (10 : ℝ) ^ 8 ≤
      ((nSh : ℝ) * (10 : ℝ) ^ 8 + rHi) * logAlphaHi130 := by exact_mod_cast hhi
  have hleft : (nSh : ℝ) + (rLo : ℝ) / (10 : ℝ) ^ 8 ≤
      Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ98 : ℝ) := by
    have h1 : (nSh : ℝ) + (rLo : ℝ) / (10 : ℝ) ^ 8 ≤
        ((logDigitDivNineLo130 d : ℝ) / logScale130) /
          ((logAlphaLo130 : ℝ) / logScale130) * (kappaQ98 : ℝ) := by
      rw [div_div_div_cancel_right₀ hS.ne']
      have hdiv : ((nSh : ℝ) * (10 : ℝ) ^ 8 + rLo) / (10 : ℝ) ^ 8 ≤
          (logDigitDivNineLo130 d : ℝ) * (kappaQ98 : ℝ) / logAlphaLo130 := by
        rw [div_le_div_iff₀ (by positivity) hαLo_pos]; linarith
      have hl : (nSh : ℝ) + (rLo : ℝ) / (10 : ℝ) ^ 8 =
          ((nSh : ℝ) * (10 : ℝ) ^ 8 + rLo) / (10 : ℝ) ^ 8 := by field_simp
      rw [hl, div_mul_eq_mul_div]; exact hdiv
    have h2 : ((logDigitDivNineLo130 d : ℝ) / logScale130) /
        ((logAlphaLo130 : ℝ) / logScale130) ≤
        Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha := by
      have ha : (logDigitDivNineLo130 d : ℝ) / logScale130 ≤ Real.log ((d : ℝ) / 9) := hdl
      have hb : ((logDigitDivNineLo130 d : ℝ) / logScale130) /
          ((logAlphaLo130 : ℝ) / logScale130) ≤
          Real.log ((d : ℝ) / 9) / ((logAlphaLo130 : ℝ) / logScale130) :=
        div_le_div_of_nonneg_right ha (div_pos hαLo_pos hS).le
      have hc : Real.log ((d : ℝ) / 9) / ((logAlphaLo130 : ℝ) / logScale130) ≤
          Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha := by
        rw [div_le_div_iff₀ (div_pos hαLo_pos hS) hlogα_pos]
        exact mul_le_mul_of_nonpos_left hαl hdu_np
      exact hb.trans hc
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hq_nn)
  have hright : Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ98 : ℝ) ≤
      (nSh : ℝ) + (rHi : ℝ) / (10 : ℝ) ^ 8 := by
    have h1 : Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha ≤
        ((logDigitDivNineHi130 d : ℝ) / logScale130) / ((logAlphaHi130 : ℝ) / logScale130) := by
      have ha : Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha ≤
          Real.log ((d : ℝ) / 9) / ((logAlphaHi130 : ℝ) / logScale130) := by
        rw [div_le_div_iff₀ hlogα_pos (div_pos hαHi_pos hS)]
        exact mul_le_mul_of_nonpos_left hαu hdu_np
      have hb : Real.log ((d : ℝ) / 9) / ((logAlphaHi130 : ℝ) / logScale130) ≤
          ((logDigitDivNineHi130 d : ℝ) / logScale130) / ((logAlphaHi130 : ℝ) / logScale130) :=
        div_le_div_of_nonneg_right hdu (div_pos hαHi_pos hS).le
      exact ha.trans hb
    have h2 : ((logDigitDivNineHi130 d : ℝ) / logScale130) /
        ((logAlphaHi130 : ℝ) / logScale130) * (kappaQ98 : ℝ) ≤
        (nSh : ℝ) + (rHi : ℝ) / (10 : ℝ) ^ 8 := by
      rw [div_div_div_cancel_right₀ hS.ne']
      have hdiv : (logDigitDivNineHi130 d : ℝ) * (kappaQ98 : ℝ) / logAlphaHi130 ≤
          ((nSh : ℝ) * (10 : ℝ) ^ 8 + rHi) / (10 : ℝ) ^ 8 := by
        rw [div_le_div_iff₀ hαHi_pos (by positivity)]; linarith
      have hr : (nSh : ℝ) + (rHi : ℝ) / (10 : ℝ) ^ 8 =
          ((nSh : ℝ) * (10 : ℝ) ^ 8 + rHi) / (10 : ℝ) ^ 8 := by field_simp
      rw [hr, div_mul_eq_mul_div]; exact hdiv
    exact (mul_le_mul_of_nonneg_right h1 hq_nn).trans h2
  have hres := distInt_ge_of_shift_enclosure
    (x := Real.log ((d : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ98 : ℝ))
    (n := nSh) (rLo := rLo) (rHi := rHi) (S := (10 : ℤ) ^ 8) (T := 3535641) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) hTlo hThi
  simpa only [Int.cast_pow, Int.cast_ofNat] using hres

private lemma distInt_mu1_mul_q98_ge {d₁ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁8 : d₁ ≤ 8) :
    (3535641 : ℝ) / (10 : ℝ) ^ 8 ≤
      Real.distInt (Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha * (kappaQ98 : ℝ)) := by
  interval_cases d₁
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -37640046821937912303537095243939525215276941258800813)
      (rLo := 92928716) (rHi := 92928717)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -25765934089046208963448514988629424826847688960308878)
      (rLo := 64543447) (rHi := 64543448)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -18820023410968956151768547621969762607638470629400407)
      (rLo := 96464358) (rHi := 96464359)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -13891821356154505623359934733319324438418436661816943)
      (rLo := 36158178) (rHi := 36158179)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -10069210865576907905136147308489557789800927535442285)
      (rLo := 21313986) (rHi := 21313987)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -6945910678077252811679967366659662219209218330908472)
      (rLo := 68079089) (rHi := 68079090)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -4305197996187519973132029952298043570054434910618562)
      (rLo := 95116191) (rHi := 95116192)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact distInt_logDigitDivNine_mul_q98_ge_of_shift
      (nSh := -2017708623262802283271354478009224049989184363325008)
      (rLo := 7772909) (rHi := 7772910)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Step 1 Dujella--Pethő reduction (`1 ≤ d₁ ≤ 8`)**: every solution with `n > 500`, `d₁ ≤ 8`,
and `ℓ ≥ 2` satisfies `ℓ ≤ 56`. -/
theorem step1_bound_ell_of_ne_nine {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁8 : d₁ ≤ 8) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ2 : 2 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : ℓ ≤ 56 := by
  have hd₁9 : d₁ ≤ 9 := by omega
  obtain ⟨hlen_ub, -⟩ := initial_bounds_solution hd₁9 hd₂9 hd₁ hd₁₂ (by omega) hm heq
  have hlen_le_M : 2 * ℓ + m ≤ 10 ^ 51 := by
    have hR : ((2 * ℓ + m : ℕ) : ℝ) < (10 : ℝ) ^ 51 := by push_cast; linarith
    exact_mod_cast hR.le
  have hineq := step1_reduction_ineq hn hd₁9 hd₂9 hd₁ hℓ2 hm heq
  have hdist_mu := distInt_mu1_mul_q98_ge hd₁ hd₁8
  have hdist_k := distInt_kappa_mul_q98_le
  set μ : ℝ := Real.log ((d₁ : ℝ) / 9) / Real.log tribonacciAlpha
  set ε : ℝ := dujellaPethoEps (10 ^ 51) kappa μ (kappa.convergent 98).den
  have hε_ge : (225641 : ℝ) / (10 : ℝ) ^ 8 ≤ ε := by
    dsimp only [ε]; rw [dujellaPethoEps_def, kappa_convergent_98_den]
    have hmul : ((10 ^ 51 : ℕ) : ℝ) * Real.distInt (kappa * (kappaQ98 : ℝ)) ≤
        (3310000 : ℝ) / (10 : ℝ) ^ 8 := by
      have h1 := mul_le_mul_of_nonneg_left hdist_k
        (by positivity : (0 : ℝ) ≤ ((10 ^ 51 : ℕ) : ℝ))
      have h2 : ((10 ^ 51 : ℕ) : ℝ) * (331 / (10 : ℝ) ^ 55) =
          (3310000 : ℝ) / (10 : ℝ) ^ 8 := by
        push_cast; norm_num
      linarith
    linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε_ge
  have hdp := dujellaPetho_rpow_lt_log_div (M := 10 ^ 51)
    (q := (kappa.convergent 98).den) (kappa.convergent 98).pos
    (A := 56 / Real.log tribonacciAlpha) (B := 10) (κ := (ℓ : ℝ))
    (by norm_num) hε_pos
    (m := ((2 * ℓ + m : ℕ) : ℤ)) (n := (n : ℤ))
    (by simpa only [Int.natAbs_natCast] using hlen_le_M)
    (by simpa only [Int.cast_natCast] using hineq)
  have hq98_lt : ((kappa.convergent 98).den : ℝ) < 1.05 * (10 : ℝ) ^ 52 := by
    rw [kappa_convergent_98_den]
    have hnat : 100 * kappaQ98 < 105 * 10 ^ 52 := by decide
    have hR : (100 : ℝ) * (kappaQ98 : ℝ) < 105 * (10 : ℝ) ^ 52 := by exact_mod_cast hnat
    linarith
  have hlogα_gt := log_tribonacciAlpha_gt_0609
  have hA_lt : 56 / Real.log tribonacciAlpha < 92 := by
    rw [div_lt_iff₀ (Real.log_pos one_lt_tribonacciAlpha)]; linarith
  have harg_lt : (56 / Real.log tribonacciAlpha) * ((kappa.convergent 98).den : ℝ) / ε <
      (10 : ℝ) ^ (57 : ℕ) := by
    rw [div_lt_iff₀ hε_pos]
    have hnum : (56 / Real.log tribonacciAlpha) * ((kappa.convergent 98).den : ℝ) <
        92 * (1.05 * (10 : ℝ) ^ 52) :=
      mul_lt_mul'' hA_lt hq98_lt (by positivity) (Nat.cast_nonneg _)
    have hden : 92 * (1.05 * (10 : ℝ) ^ 52) <
        (10 : ℝ) ^ (57 : ℕ) * ((225641 : ℝ) / (10 : ℝ) ^ 8) := by
      norm_num
    nlinarith [hε_ge]
  have hlog_lt : Real.log ((56 / Real.log tribonacciAlpha) * ((kappa.convergent 98).den : ℝ) / ε) /
      Real.log 10 < 57 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_lt_log (by positivity) harg_lt
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hℓ_lt57 : (ℓ : ℝ) < 57 := hdp.trans hlog_lt
  have hℓ_nat : ℓ < 57 := by exact_mod_cast hℓ_lt57
  omega

/-- **Step 1 Legendre reduction (`d₁ = 9`)**: every solution with `n > 500`, `d₁ = 9`, and
`ℓ ≥ 2` satisfies `ℓ ≤ 54`. -/
theorem step1_bound_ell_of_eq_nine {n d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₂9 : d₂ ≤ 9) (hd₁₂ : 9 ≠ d₂) (hℓ2 : 2 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat 9 d₂ ℓ m) : ℓ ≤ 54 := by
  obtain ⟨hlen_ub, -⟩ := initial_bounds_solution (by decide) hd₂9 (by decide) hd₁₂ (by omega) hm heq
  have hy_pos : 0 < 2 * ℓ + m := by omega
  have hy_lt : 2 * ℓ + m < 10 ^ 51 := by
    have hR : ((2 * ℓ + m : ℕ) : ℝ) < (10 : ℝ) ^ 51 := by push_cast; linarith
    exact_mod_cast hR
  have hqN : 10 ^ 51 < (kappa.convergent 98).den := by
    rw [kappa_convergent_98_den]; decide
  have hleg := legendre_lower_bound_of_lt_den (κ := kappa) (M := 10 ^ 51) (N := 98)
    (x := (n : ℤ)) (y := 2 * ℓ + m) hqN hy_pos hy_lt
  rw [cfMaxPartialQuotient_kappa_98] at hleg
  have hineq := step1_reduction_ineq hn (by decide) hd₂9 (by decide) hℓ2 hm heq
  simp only [Nat.cast_ofNat, div_self (by norm_num : (9 : ℝ) ≠ 0), Real.log_one, zero_div,
    add_zero] at hineq
  have hyR_pos : (0 : ℝ) < ((2 * ℓ + m : ℕ) : ℝ) := by exact_mod_cast hy_pos
  have hdist_lt : |kappa - (n : ℝ) / ((2 * ℓ + m : ℕ) : ℝ)| <
      56 / ((10 : ℝ) ^ ℓ * ((2 * ℓ + m : ℕ) : ℝ) * Real.log tribonacciAlpha) := by
    have hdiv : |(((2 * ℓ + m : ℕ) : ℝ) * kappa - (n : ℝ)) / ((2 * ℓ + m : ℕ) : ℝ)| <
        (56 / Real.log tribonacciAlpha) * (10 : ℝ) ^ (-(ℓ : ℝ)) / ((2 * ℓ + m : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hyR_pos]
      exact div_lt_div_of_pos_right hineq hyR_pos
    have hlhs : (((2 * ℓ + m : ℕ) : ℝ) * kappa - (n : ℝ)) / ((2 * ℓ + m : ℕ) : ℝ) =
        kappa - (n : ℝ) / ((2 * ℓ + m : ℕ) : ℝ) := by field_simp [hyR_pos.ne']
    have hrhs : (56 / Real.log tribonacciAlpha) * (10 : ℝ) ^ (-(ℓ : ℝ)) /
        ((2 * ℓ + m : ℕ) : ℝ) =
        56 / ((10 : ℝ) ^ ℓ * ((2 * ℓ + m : ℕ) : ℝ) * Real.log tribonacciAlpha) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
    rwa [hlhs, hrhs] at hdiv
  have hchain : 1 / ((46 : ℝ) * ((2 * ℓ + m : ℕ) : ℝ) ^ 2) <
      56 / ((10 : ℝ) ^ ℓ * ((2 * ℓ + m : ℕ) : ℝ) * Real.log tribonacciAlpha) := by
    have h46 : (((44 : ℤ) : ℝ) + 2) = 46 := by norm_num
    rw [h46] at hleg
    exact hleg.trans_lt (by simpa using hdist_lt)
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hlogα_gt := log_tribonacciAlpha_gt_0609
  have hpow_lt : (10 : ℝ) ^ ℓ < (10 : ℝ) ^ (55 : ℕ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hchain
    have hcancel : (10 : ℝ) ^ ℓ * Real.log tribonacciAlpha <
        46 * 56 * ((2 * ℓ + m : ℕ) : ℝ) := by nlinarith
    have hyR_lt : ((2 * ℓ + m : ℕ) : ℝ) < (10 : ℝ) ^ 51 := by exact_mod_cast hy_lt
    nlinarith
  by_contra! hge
  have hge55 : (10 : ℝ) ^ (55 : ℕ) ≤ (10 : ℝ) ^ ℓ :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- **Section 3.3, Step 1**: every solution `(n, d₁, d₂, ℓ, m)` with `n > 500` satisfies
`ℓ ≤ 56`. -/
theorem bound_ell_le_56 {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : ℓ ≤ 56 := by
  by_cases hℓ2 : 2 ≤ ℓ
  · by_cases hd9 : d₁ = 9
    · subst hd9; exact (step1_bound_ell_of_eq_nine hn hd₂9 hd₁₂ hℓ2 hm heq).trans (by decide)
    · exact step1_bound_ell_of_ne_nine hn (by omega) hd₂9 hd₁ hd₁₂ hℓ2 hm heq
  · omega

/-! ### 3. Step 2 Linear-Form Inequality and LLL Case `(d₁, d₂, ℓ) = (1, 0, 1)` -/

/-- **Section 3.3, Eq. `\eqref{kala2}` (unscaled)**: for any solution with `n > 500` and `m ≥ 2`,
`|(ℓ + m) log 10 - n log α + log((d₁ 10^ℓ - (d₁ - d₂)) / 9)| < 38 / 10^m`. -/
theorem step2_reduction_ineq_unscaled {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm2 : 2 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
    |((ℓ + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
        Real.log (den₂ / 9)| < 38 / (10 : ℝ) ^ m := by
  dsimp only
  obtain ⟨-, hΓ2, -⟩ := step2_linearForm_bound hn hd₁9 hd₂9 hd₁ hℓ (by omega) heq
  set den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
  have hden₂_pos : 0 < den₂ := by
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hℓ
    have hd1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    have hd2 : (0 : ℝ) ≤ d₂ := Nat.cast_nonneg d₂
    dsimp only [den₂]; nlinarith
  set z₂ : ℝ := ((ℓ + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
    Real.log (den₂ / 9)
  have hexp_eq : Real.exp (-z₂) =
      (9 / den₂) * tribonacciAlpha ^ (n : ℤ) * (10 : ℝ) ^ (-((ℓ : ℤ) + m)) := by
    have hz : -z₂ = Real.log (9 / den₂) + Real.log tribonacciAlpha * (n : ℝ) +
        Real.log 10 * (((-((ℓ : ℤ) + m)) : ℤ) : ℝ) := by
      simp only [z₂, Real.log_div (by norm_num : (9 : ℝ) ≠ 0) hden₂_pos.ne',
        Real.log_div hden₂_pos.ne' (by norm_num : (9 : ℝ) ≠ 0)]
      push_cast; ring
    rw [hz, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
      ← Real.rpow_def_of_pos tribonacciAlpha_pos,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
      Real.rpow_natCast, Real.rpow_intCast, zpow_natCast]
  have h100 : (100 : ℝ) ≤ (10 : ℝ) ^ m := by
    simpa [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hm2
  have hx_lt : 19 / (10 : ℝ) ^ m < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h := Real.abs_lt_two_mul_of_abs_exp_sub_one_lt hx_lt.le (by rwa [hexp_eq])
  rw [abs_neg] at h
  have h2 : 2 * (19 / (10 : ℝ) ^ m) = 38 / (10 : ℝ) ^ m := by ring
  linarith

/-- **Section 3.3, Eq. `\eqref{kala2}` (divided by `log α`)**: for any solution with `n > 500`
and `m ≥ 2`, `|(ℓ + m) κ - n + log((d₁ 10^ℓ - (d₁ - d₂)) / 9) / log α| <
(38 / log α) * 10^(-m)`. -/
theorem step2_reduction_ineq {n d₁ d₂ ℓ m : ℕ} (hn : 500 < n)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm2 : 2 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) :
    let den₂ : ℝ := (d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)
    |((ℓ + m : ℕ) : ℝ) * kappa - (n : ℝ) +
        Real.log (den₂ / 9) / Real.log tribonacciAlpha| <
      (38 / Real.log tribonacciAlpha) * (10 : ℝ) ^ (-(m : ℝ)) := by
  dsimp only
  have hunscaled := step2_reduction_ineq_unscaled hn hd₁9 hd₂9 hd₁ hℓ hm2 heq
  dsimp only at hunscaled
  have hlogα_pos : 0 < Real.log tribonacciAlpha := Real.log_pos one_lt_tribonacciAlpha
  have hdiv : |(((ℓ + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
      Real.log (((d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)) / 9)) / Real.log tribonacciAlpha| <
      38 / (10 : ℝ) ^ m / Real.log tribonacciAlpha := by
    rw [abs_div, abs_of_pos hlogα_pos]
    exact div_lt_div_of_pos_right hunscaled hlogα_pos
  have hlhs : (((ℓ + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha +
      Real.log (((d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)) / 9)) / Real.log tribonacciAlpha =
      ((ℓ + m : ℕ) : ℝ) * kappa - (n : ℝ) +
        Real.log (((d₁ : ℝ) * (10 : ℝ) ^ ℓ - ((d₁ : ℝ) - d₂)) / 9) / Real.log tribonacciAlpha := by
    rw [kappa_def]; field_simp [hlogα_pos.ne']
  have hrhs : 38 / (10 : ℝ) ^ m / Real.log tribonacciAlpha =
      (38 / Real.log tribonacciAlpha) * (10 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
  rwa [hlhs, hrhs] at hdiv

private def lllU11 : ℤ := -876594345962224204574066534597618630675161549619039823
private def lllU21 : ℤ := 3312284864163675459034077238995382676883385856775126379
private def lllU12 : ℤ := -8131528211984730572083055624739332620286141600006735008
private def lllU22 : ℤ := 30725657703748894868548457476480989660325679335811408497
private def lllV1y : ℤ := 7822495872562606718104651537575209821628232378254349017
private def lllV2y : ℤ := 3047087338151085019572583403787553611315542054601735855

/-- First reduced basis vector `v₁` of the LLL approximation lattice at `C = 10¹¹⁰`. -/
noncomputable def lllV1 : EuclideanSpace ℝ (Fin 2) := vec2 (lllU11 : ℝ) (lllV1y : ℝ)

/-- Second reduced basis vector `v₂` of the LLL approximation lattice at `C = 10¹¹⁰`. -/
noncomputable def lllV2 : EuclideanSpace ℝ (Fin 2) := vec2 (lllU12 : ℝ) (lllV2y : ℝ)

private lemma lllV1_def : lllV1 = vec2 (lllU11 : ℝ) (lllV1y : ℝ) := by rfl
private lemma lllV2_def : lllV2 = vec2 (lllU12 : ℝ) (lllV2y : ℝ) := by rfl

/-- `(lllV1, lllV2)` is an LLL-reduced `ℤ`-basis of
`lllApproxLattice (10¹¹⁰) (Real.log 10) (Real.log tribonacciAlpha)` with `d_Λ ≥ 7 × 10⁵⁴`. -/
theorem isLLLReducedBasis2D_tribonacciLLL :
    IsLLLReducedBasis2D
        (lllApproxLattice ((10 : ℝ) ^ 110) (Real.log 10) (Real.log tribonacciAlpha))
        lllV1 lllV2 ∧
      7 * (10 : ℝ) ^ 54 ≤ lllDistParam lllV1 lllV2 := by
  have hcol1 : lllCol₁ ((10 : ℝ) ^ 110) (Real.log 10) = vec2 1 (lllB1 : ℝ) := by
    rw [lllCol₁_def, round_lllC110_mul_log10]
  have hcol2 : lllCol₂ ((10 : ℝ) ^ 110) (Real.log tribonacciAlpha) = vec2 0 (lllB2 : ℝ) := by
    rw [lllCol₂_def, round_lllC110_mul_logAlpha]
  have hv1_eq : lllU11 * lllB1 + lllU21 * lllB2 = lllV1y := by decide
  have hv2_eq : lllU12 * lllB1 + lllU22 * lllB2 = lllV2y := by decide
  have hdetU : lllU11 * lllU22 - lllU12 * lllU21 = 1 := by decide
  have hdetV : lllU11 * lllV2y - lllV1y * lllU12 = lllB2 := by decide
  have hv1_mem : lllV1 ∈
      lllApproxLattice ((10 : ℝ) ^ 110) (Real.log 10) (Real.log tribonacciAlpha) := by
    rw [mem_lllApproxLattice_iff]
    refine ⟨lllU11, lllU21, ?_⟩
    rw [lllV1_def, hcol1, hcol2, vec2_zsmul, vec2_zsmul, vec2_add, vec2_eq_iff]
    exact ⟨by ring, by exact_mod_cast hv1_eq.symm⟩
  have hv2_mem : lllV2 ∈
      lllApproxLattice ((10 : ℝ) ^ 110) (Real.log 10) (Real.log tribonacciAlpha) := by
    rw [mem_lllApproxLattice_iff]
    refine ⟨lllU12, lllU22, ?_⟩
    rw [lllV2_def, hcol1, hcol2, vec2_zsmul, vec2_zsmul, vec2_add, vec2_eq_iff]
    exact ⟨by ring, by exact_mod_cast hv2_eq.symm⟩
  have hdetV_R : (lllU11 : ℝ) * lllV2y - (lllV1y : ℝ) * lllU12 = lllB2 := by exact_mod_cast hdetV
  have hb2_ne : (lllB2 : ℝ) ≠ 0 := by exact_mod_cast (by decide : lllB2 ≠ 0)
  have hli : LinearIndependent ℝ ![lllV1, lllV2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      lllV1_def, lllV2_def, vec2_smul, vec2_smul, vec2_add, ← vec2_zero_zero, vec2_eq_iff] at hg
    have hg0 : g 0 * (lllB2 : ℝ) = 0 := by
      linear_combination lllV2y * hg.1 - lllU12 * hg.2 - g 0 * hdetV_R
    have hg1 : g 1 * (lllB2 : ℝ) = 0 := by
      linear_combination -lllV1y * hg.1 + lllU11 * hg.2 - g 1 * hdetV_R
    fin_cases i
    · exact (mul_eq_zero.mp hg0).resolve_right hb2_ne
    · exact (mul_eq_zero.mp hg1).resolve_right hb2_ne
  have hspan : ∀ w ∈ lllApproxLattice ((10 : ℝ) ^ 110) (Real.log 10) (Real.log tribonacciAlpha),
      ∃ c₁ c₂ : ℤ, w = c₁ • lllV1 + c₂ • lllV2 := by
    intro w hw; rw [mem_lllApproxLattice_iff] at hw; obtain ⟨x₁, x₂, rfl⟩ := hw
    refine ⟨x₁ * lllU22 - x₂ * lllU12, -x₁ * lllU21 + x₂ * lllU11, ?_⟩
    rw [hcol1, hcol2, lllV1_def, lllV2_def]
    simp only [vec2_zsmul, vec2_add, vec2_eq_iff]
    have hdetUR : (lllU11 : ℝ) * lllU22 - (lllU12 : ℝ) * lllU21 = 1 := by exact_mod_cast hdetU
    have hv1R : (lllU11 : ℝ) * lllB1 + (lllU21 : ℝ) * lllB2 = lllV1y := by exact_mod_cast hv1_eq
    have hv2R : (lllU12 : ℝ) * lllB1 + (lllU22 : ℝ) * lllB2 = lllV2y := by exact_mod_cast hv2_eq
    constructor <;> push_cast
    · linear_combination -(x₁ : ℝ) * hdetUR
    · linear_combination ((x₁ : ℝ) * lllU22 - (x₂ : ℝ) * lllU12) * hv1R +
        (-(x₁ : ℝ) * lllU21 + (x₂ : ℝ) * lllU11) * hv2R -
        ((x₁ : ℝ) * lllB1 + (x₂ : ℝ) * lllB2) * hdetUR
  have hn1_pos : (0 : ℝ) < (lllU11 : ℝ) ^ 2 + (lllV1y : ℝ) ^ 2 := by
    exact_mod_cast (by decide : 0 < lllU11 ^ 2 + lllV1y ^ 2)
  have hip_eq : inner ℝ lllV2 lllV1 = (lllU12 : ℝ) * lllU11 + (lllV2y : ℝ) * lllV1y := by
    rw [lllV1_def, lllV2_def, inner_vec2]
  have hn1_eq : inner ℝ lllV1 lllV1 = (lllU11 : ℝ) ^ 2 + (lllV1y : ℝ) ^ 2 := by
    rw [lllV1_def, inner_vec2]; ring
  have hn1_norm_sq : ‖lllV1‖ ^ 2 = (lllU11 : ℝ) ^ 2 + (lllV1y : ℝ) ^ 2 := by
    rw [lllV1_def, norm_vec2_sq]
  have hn2_norm_sq : ‖lllV2‖ ^ 2 = (lllU12 : ℝ) ^ 2 + (lllV2y : ℝ) ^ 2 := by
    rw [lllV2_def, norm_vec2_sq]
  have hsize : |inner ℝ lllV2 lllV1 / inner ℝ lllV1 lllV1| ≤ 1 / 2 := by
    rw [hip_eq, hn1_eq, abs_div, abs_of_pos hn1_pos, div_le_div_iff₀ hn1_pos (by norm_num)]
    have hZ : 2 * |lllU12 * lllU11 + lllV2y * lllV1y| ≤ lllU11 ^ 2 + lllV1y ^ 2 := by decide
    have hR : 2 * |(lllU12 : ℝ) * lllU11 + (lllV2y : ℝ) * lllV1y| ≤
        (lllU11 : ℝ) ^ 2 + (lllV1y : ℝ) ^ 2 := by
      simpa only [Int.cast_mul, Int.cast_abs, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using
        Int.cast_le (R := ℝ).mpr hZ
    linarith
  have hpyth : ‖gramSchmidtSecond lllV1 lllV2‖ ^ 2 +
      (inner ℝ lllV2 lllV1 / inner ℝ lllV1 lllV1) ^ 2 * ‖lllV1‖ ^ 2 = ‖lllV2‖ ^ 2 := by
    set μ := inner ℝ lllV2 lllV1 / inner ℝ lllV1 lllV1
    have hv2_split : lllV2 = gramSchmidtSecond lllV1 lllV2 + μ • lllV1 := by
      simp [gramSchmidtSecond_def, μ]
    have horth : inner ℝ (gramSchmidtSecond lllV1 lllV2) (μ • lllV1) = 0 := by
      rw [inner_smul_right, inner_gramSchmidtSecond_right, mul_zero]
    have horth' : inner ℝ (μ • lllV1) (gramSchmidtSecond lllV1 lllV2) = 0 := by
      rw [real_inner_comm, horth]
    calc ‖gramSchmidtSecond lllV1 lllV2‖ ^ 2 + μ ^ 2 * ‖lllV1‖ ^ 2
        = inner ℝ (gramSchmidtSecond lllV1 lllV2) (gramSchmidtSecond lllV1 lllV2) +
            inner ℝ (μ • lllV1) (μ • lllV1) := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]
      _ = inner ℝ (gramSchmidtSecond lllV1 lllV2 + μ • lllV1)
            (gramSchmidtSecond lllV1 lllV2 + μ • lllV1) := by
          rw [inner_add_left, inner_add_right, inner_add_right, horth, horth']; ring
      _ = ‖lllV2‖ ^ 2 := by rw [← hv2_split, real_inner_self_eq_norm_sq]
  have hlovasz : (3 / 4 : ℝ) * ‖lllV1‖ ^ 2 ≤ ‖gramSchmidtSecond lllV1 lllV2‖ ^ 2 +
      (inner ℝ lllV2 lllV1 / inner ℝ lllV1 lllV1) ^ 2 * ‖lllV1‖ ^ 2 := by
    rw [hpyth, hn1_norm_sq, hn2_norm_sq]
    have hZ : 3 * (lllU11 ^ 2 + lllV1y ^ 2) ≤ 4 * (lllU12 ^ 2 + lllV2y ^ 2) := by decide
    have hR : 3 * ((lllU11 : ℝ) ^ 2 + (lllV1y : ℝ) ^ 2) ≤
        4 * ((lllU12 : ℝ) ^ 2 + (lllV2y : ℝ) ^ 2) := by exact_mod_cast hZ
    linarith
  refine ⟨?_, ?_⟩
  · rw [isLLLReducedBasis2D_iff, isZBasis2D_iff]
    exact ⟨⟨hv1_mem, hv2_mem, hli, hspan⟩, hsize, hlovasz⟩
  rw [lllDistParam_eq_min hli]
  have hn1_ge : (7 * (10 : ℝ) ^ 54) ^ 2 ≤ ‖lllV1‖ ^ 2 := by
    rw [hn1_norm_sq]
    have hZ : 49 * (10 : ℤ) ^ 108 ≤ lllU11 ^ 2 + lllV1y ^ 2 := by decide
    have hR : 49 * (10 : ℝ) ^ 108 ≤ (lllU11 : ℝ) ^ 2 + (lllV1y : ℝ) ^ 2 := by exact_mod_cast hZ
    linarith [show (7 * (10 : ℝ) ^ 54) ^ 2 = 49 * (10 : ℝ) ^ 108 by ring]
  have hv2s_sq : ‖gramSchmidtSecond lllV1 lllV2‖ ^ 2 * ‖lllV1‖ ^ 2 = (lllB2 : ℝ) ^ 2 := by
    have h1 : ‖gramSchmidtSecond lllV1 lllV2‖ ^ 2 * ‖lllV1‖ ^ 2 =
        ‖lllV2‖ ^ 2 * ‖lllV1‖ ^ 2 - inner ℝ lllV2 lllV1 ^ 2 := by
      have hne : ‖lllV1‖ ^ 2 ≠ 0 := by rw [hn1_norm_sq]; exact hn1_pos.ne'
      have hpyth' := hpyth
      rw [real_inner_self_eq_norm_sq] at hpyth'
      have hmul := congrArg (· * ‖lllV1‖ ^ 2) hpyth'
      have hne0 : ‖lllV1‖ ≠ 0 := fun h ↦ hne (by rw [h]; norm_num)
      have hcancel :
          (inner ℝ lllV2 lllV1 / ‖lllV1‖ ^ 2) ^ 2 * ‖lllV1‖ ^ 2 * ‖lllV1‖ ^ 2 =
            inner ℝ lllV2 lllV1 ^ 2 := by
        field_simp [hne0]
      rw [add_mul, hcancel] at hmul
      linarith
    rw [h1, hn1_norm_sq, hn2_norm_sq, hip_eq]
    linear_combination ((lllU11 : ℝ) * lllV2y - (lllV1y : ℝ) * lllU12 + lllB2) * hdetV_R
  have hn2s_ge : (7 * (10 : ℝ) ^ 54) ^ 2 ≤ ‖gramSchmidtSecond lllV1 lllV2‖ ^ 2 := by
    have hZ : 49 * (10 : ℤ) ^ 108 * (lllU11 ^ 2 + lllV1y ^ 2) ≤ lllB2 ^ 2 := by decide
    have hR : 49 * (10 : ℝ) ^ 108 * ‖lllV1‖ ^ 2 ≤ (lllB2 : ℝ) ^ 2 := by
      rw [hn1_norm_sq]; exact_mod_cast hZ
    rw [← hv2s_sq] at hR
    have hdiv := le_of_mul_le_mul_right hR (by rw [hn1_norm_sq]; exact hn1_pos)
    linarith [show (7 * (10 : ℝ) ^ 54) ^ 2 = 49 * (10 : ℝ) ^ 108 by ring]
  exact le_min
    ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hn1_ge)
    ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hn2s_ge)

/-- Upstream `InnerProductSpace.IsLLLReducedBasis` bridge on `![lllV1, lllV2]`. -/
theorem isLLLReducedBasis_tribonacciLLL : InnerProductSpace.IsLLLReducedBasis ![lllV1, lllV2] :=
  isLLLReducedBasis2D_tribonacciLLL.1.isLLLReducedBasis

/-- Upstream `ZLattice.IsLovaszReduced` bridge (parameter `3 / 4`) on `![lllV1, lllV2]`. -/
theorem isLovaszReduced_tribonacciLLL : ZLattice.IsLovaszReduced (3 / 4) ![lllV1, lllV2] :=
  isLLLReducedBasis2D_tribonacciLLL.1.isLovaszReduced

/-- **Section 3.3, Step 2 degenerate case `(d₁, d₂, ℓ) = (1, 0, 1)`**: applying Cohen's
two-dimensional LLL bound (`cohen_lll_linearForm_lower_bound`) at `C = 10¹¹⁰` yields `m ≤ 56`. -/
theorem step2_bound_m_case_1_0_1 {n m : ℕ} (hn : 500 < n) (hm2 : 2 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat 1 0 1 m) : m ≤ 56 := by
  obtain ⟨hlen_ub, hn_ub⟩ :=
    initial_bounds_solution (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      heq
  obtain ⟨hlll, hd_ge⟩ := isLLLReducedBasis2D_tribonacciLLL
  set X₁ : ℕ := 18 * 10 ^ 49
  set X₂ : ℕ := 66 * 10 ^ 49
  have hx₁ : |((1 + m : ℕ) : ℤ)| ≤ X₁ := by
    have hR : ((1 + m : ℕ) : ℝ) ≤ (X₁ : ℝ) := by
      dsimp only [X₁]; push_cast; linarith
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hR
  have hx₂ : |-(n : ℤ)| ≤ X₂ := by
    have hR : (n : ℝ) ≤ (X₂ : ℝ) := by dsimp only [X₂]; push_cast; linarith
    rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hR
  have hT_lt : lllLinParamT X₁ X₂ < 5 * (10 : ℝ) ^ 50 := by
    rw [lllLinParamT_def]; dsimp only [X₁, X₂]; push_cast; norm_num
  have hX₁_eq : (X₁ : ℝ) = 1.8 * (10 : ℝ) ^ 50 := by dsimp only [X₁]; push_cast; norm_num
  have hd_sq : (49 : ℝ) * (10 : ℝ) ^ 108 ≤ lllDistParam lllV1 lllV2 ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hd_ge 2
    linarith [show (7 * (10 : ℝ) ^ 54) ^ 2 = 49 * (10 : ℝ) ^ 108 by ring]
  have hd_cond : lllLinParamT X₁ X₂ ^ 2 + (X₁ : ℝ) ^ 2 ≤ lllDistParam lllV1 lllV2 ^ 2 := by
    have hT_nn : 0 ≤ lllLinParamT X₁ X₂ := by rw [lllLinParamT_def]; positivity
    have hT2 : lllLinParamT X₁ X₂ ^ 2 < (5 * (10 : ℝ) ^ 50) ^ 2 :=
      pow_lt_pow_left₀ hT_lt hT_nn (by decide)
    calc lllLinParamT X₁ X₂ ^ 2 + (X₁ : ℝ) ^ 2
        ≤ (5 * (10 : ℝ) ^ 50) ^ 2 + (1.8 * (10 : ℝ) ^ 50) ^ 2 := by
          rw [hX₁_eq]; exact add_le_add hT2.le le_rfl
      _ ≤ 49 * (10 : ℝ) ^ 108 := by norm_num
      _ ≤ lllDistParam lllV1 lllV2 ^ 2 := hd_sq
  have hcohen := cohen_lll_linearForm_lower_bound (lam₁ := Real.log 10)
    (lam₂ := Real.log tribonacciAlpha) (C := (10 : ℝ) ^ 110) (X₁ := X₁) (X₂ := X₂)
    (x₁ := ((1 + m : ℕ) : ℤ)) (x₂ := -(n : ℤ))
    hx₁ hx₂ (Or.inl (by omega)) (by positivity) hlll hd_cond
  have hsqrt_ge : 6 * (10 : ℝ) ^ 54 ≤ Real.sqrt (lllDistParam lllV1 lllV2 ^ 2 - (X₁ : ℝ) ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by rw [hX₁_eq]; linarith)]
    rw [hX₁_eq]; linarith [show (6 * (10 : ℝ) ^ 54) ^ 2 = 36 * (10 : ℝ) ^ 108 by ring]
  have hlb : 5 / (10 : ℝ) ^ 56 ≤
      |((1 + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha| := by
    have h1 : 5 / (10 : ℝ) ^ 56 ≤
        (Real.sqrt (lllDistParam lllV1 lllV2 ^ 2 - (X₁ : ℝ) ^ 2) - lllLinParamT X₁ X₂) /
          (10 : ℝ) ^ 110 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (5 : ℝ) * (10 : ℝ) ^ 110 = 5 * (10 : ℝ) ^ 54 * (10 : ℝ) ^ 56 by ring,
        show (5 * (10 : ℝ) ^ 54 : ℝ) < 6 * (10 : ℝ) ^ 54 - 5 * (10 : ℝ) ^ 50 by norm_num,
        show (0 : ℝ) < (10 : ℝ) ^ 56 by positivity]
    have hrew : Real.log 10 * (((1 + m : ℕ) : ℤ) : ℝ) +
        Real.log tribonacciAlpha * ((-(n : ℤ) : ℤ) : ℝ) =
        ((1 + m : ℕ) : ℝ) * Real.log 10 - (n : ℝ) * Real.log tribonacciAlpha := by
      push_cast; ring
    rw [hrew] at hcohen
    exact h1.trans hcohen
  have hub := step2_reduction_ineq_unscaled hn (by decide) (by decide) (by decide) (by decide)
    hm2 heq
  dsimp only at hub
  have hden101 : (((1 : ℕ) : ℝ) * (10 : ℝ) ^ (1 : ℕ) - (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) / 9 = 1 :=
    by norm_num
  rw [hden101, Real.log_one, add_zero] at hub
  have hchain : 5 / (10 : ℝ) ^ 56 < 38 / (10 : ℝ) ^ m := hlb.trans_lt hub
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hchain
  by_contra! hge
  have hpow57 : (10 : ℝ) ^ (57 : ℕ) ≤ (10 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcontra : (38 : ℝ) * (10 : ℝ) ^ 56 < 5 * (10 : ℝ) ^ (57 : ℕ) := by norm_num
  linarith

end Papers.arxiv_2509_05984
