module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.ContourAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2505_14228.OscillatoryBounds
import Papers.arxiv_2505_14228.StationaryPhase

/-!
# Unconditional High-Frequency Prime Asymptotic and Theorem 2

This module completes the unconditional high-frequency prime-power asymptotic (Theorem 2, Part 2,
`arXiv:2505.14228v1`, Section 1 lines 135–149 and Section 3 lines
353–406) and bundles both unconditional regimes of Theorem 2 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_14228.exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le`:
  Theorem 2, Part 2: uniformly on `2 ≤ x ≤ y ≤ K_y * x` and
  `c * x * log 2 ≤ τ ≤ K_τ * x * log x`,
  `‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤`
  `C * shiftedZetaZeroErrorBound x y τ`.
* `Papers.arxiv_2505_14228.theorem2_unconditional`:
  full Theorem 2, combining the low-frequency regime
  `0 ≤ τ ≤ c * x * log 2` (`exists_norm_shiftedZetaZeroSum_sub_intervalIntegral_le`) and the
  high-frequency regime `c * x * log 2 ≤ τ ≤ K_τ * x * log x`.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 1 (lines 135–149) and Section 3 (Eq. (17),
    lines 353–406): `exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le`,
    `theorem2_unconditional`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Elementary Error-Scale Inequalities and Finset Splitting -/

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp two_pos).mpr (by linarith [Real.exp_one_gt_d9])

private lemma log_two_pi_le_two : Real.log (2 * π) ≤ 2 := by
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (by nlinarith [Real.pi_lt_d20])

private lemma shiftedZetaZeroErrorBound_nonneg {x y τ : ℝ} (hx : 1 ≤ x) (hτ : 0 ≤ τ) :
    0 ≤ shiftedZetaZeroErrorBound x y τ := by
  rw [shiftedZetaZeroErrorBound_def]; have := Real.log_nonneg hx; positivity

private lemma exp_half_mul_log_sq_le_errorBound {x y τ : ℝ} (hx : 2 ≤ x) (_hτ : 0 ≤ τ) :
    Real.exp (τ / (2 * x)) * (Real.log x) ^ 2 ≤ shiftedZetaZeroErrorBound x y τ := by
  rw [shiftedZetaZeroErrorBound_def]
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le) (by positivity)

private lemma log_two_sq_le_shiftedZetaZeroErrorBound {x y τ : ℝ} (hx : 2 ≤ x) (hτ : 0 ≤ τ) :
    (Real.log 2) ^ 2 ≤ shiftedZetaZeroErrorBound x y τ := by
  have hsq : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg one_le_two) (Real.log_le_log two_pos hx) 2
  calc (Real.log 2) ^ 2 = 1 * (Real.log 2) ^ 2 := (one_mul _).symm
    _ ≤ Real.exp (τ / (2 * x)) * (Real.log x) ^ 2 :=
        mul_le_mul (Real.one_le_exp (by positivity)) hsq (sq_nonneg _) (Real.exp_pos _).le
    _ ≤ shiftedZetaZeroErrorBound x y τ := exp_half_mul_log_sq_le_errorBound hx hτ

private lemma exp_half_mul_log_le_errorBound {x y τ : ℝ} (hx : 2 ≤ x) (hτ : 0 ≤ τ) :
    Real.exp (τ / (2 * x)) * Real.log x ≤ (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : Real.log x ≤ (Real.log 2)⁻¹ * (Real.log x) ^ 2 := by
    calc Real.log x = (Real.log 2)⁻¹ * (Real.log 2 * Real.log x) := by field_simp [hlog2.ne']
      _ ≤ (Real.log 2)⁻¹ * (Real.log x * Real.log x) := by
          gcongr; exact hlog2.le.trans (Real.log_le_log two_pos hx)
      _ = (Real.log 2)⁻¹ * (Real.log x) ^ 2 := by ring
  calc Real.exp (τ / (2 * x)) * Real.log x
      ≤ (Real.log 2)⁻¹ * (Real.exp (τ / (2 * x)) * (Real.log x) ^ 2) := by
        nlinarith [Real.exp_pos (τ / (2 * x))]
    _ ≤ (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ :=
        mul_le_mul_of_nonneg_left (exp_half_mul_log_sq_le_errorBound hx hτ) (by positivity)

private lemma log_le_errorBound {x y τ : ℝ} (hx : 2 ≤ x) (hτ : 0 ≤ τ) :
    Real.log x ≤ (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc Real.log x = 1 * Real.log x := (one_mul _).symm
    _ ≤ Real.exp (τ / (2 * x)) * Real.log x :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) hlogx
    _ ≤ (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := exp_half_mul_log_le_errorBound hx hτ

private lemma exp_half_mul_tau_div_sq_mul_log_le_errorBound {x y τ : ℝ} (hx : 2 ≤ x) (_hτ : 0 ≤ τ) :
    Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x) ≤ shiftedZetaZeroErrorBound x y τ := by
  rw [shiftedZetaZeroErrorBound_def]
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (Real.exp_pos _).le) (by positivity)

private lemma exp_half_mul_tau_div_mul_log_le_errorBound {c x y τ : ℝ} (hc0 : 0 < c)
    (hx : 2 ≤ x) (hτc : c * x * Real.log 2 ≤ τ) :
    Real.exp (τ / (2 * x)) * ((τ / x) * Real.log x) ≤
      (c * Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτc
  have h1 : 1 ≤ (c * Real.log 2)⁻¹ * (τ / x) := by
    have hτx : c * Real.log 2 ≤ τ / x := (le_div_iff₀ hx0).mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hτx (inv_pos.mpr (mul_pos hc0 hlog2)).le
    rwa [inv_mul_cancel₀ (mul_pos hc0 hlog2).ne'] at hmul
  calc Real.exp (τ / (2 * x)) * ((τ / x) * Real.log x)
      ≤ (c * Real.log 2)⁻¹ * (Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x)) := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (τ / x) * Real.log x)
        nlinarith [Real.exp_pos (τ / (2 * x))]
    _ ≤ (c * Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ :=
        mul_le_mul_of_nonneg_left (exp_half_mul_tau_div_sq_mul_log_le_errorBound hx hτ0)
          (by positivity)

private lemma exp_half_mul_tau_div_cube_le_errorBound {K_τ x y τ : ℝ} (hKτ : 0 < K_τ)
    (hx : 2 ≤ x) (hτ0 : 0 ≤ τ) (hτK : τ ≤ K_τ * x * Real.log x) :
    Real.exp (τ / (2 * x)) * (τ / x) ^ 3 ≤ K_τ * shiftedZetaZeroErrorBound x y τ := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hτx : τ / x ≤ K_τ * Real.log x := (div_le_iff₀ hx0).mpr (by nlinarith)
  calc Real.exp (τ / (2 * x)) * (τ / x) ^ 3
      = Real.exp (τ / (2 * x)) * (τ / x) ^ 2 * (τ / x) := by ring
    _ ≤ K_τ * (Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x)) :=
        (mul_le_mul_of_nonneg_left hτx (by positivity)).trans_eq (by ring)
    _ ≤ K_τ * shiftedZetaZeroErrorBound x y τ :=
        mul_le_mul_of_nonneg_left (exp_half_mul_tau_div_sq_mul_log_le_errorBound hx hτ0) hKτ.le

private lemma tau_sqrt_mul_exp_half_sub_le_errorBound {x y τ : ℝ} (hx : 2 ≤ x) (_hτ : 0 ≤ τ) :
    τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x) ≤
      shiftedZetaZeroErrorBound x y τ := by
  rw [shiftedZetaZeroErrorBound_def]; have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact le_add_of_nonneg_left (by positivity)

private lemma sum_Icc_split_at {A B₁ A₂ B : ℕ} (_h1 : A ≤ A₂) (_h2 : B₁ ≤ B)
    (h3 : B₁ ≤ A₂) (h4 : A₂ ≤ B₁ + 1) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc A B, f n =
      ∑ n ∈ Finset.Icc A B₁, f n + ∑ n ∈ Finset.Icc A₂ B, f n -
        ∑ n ∈ Finset.Icc A₂ B₁, f n := by
  have hi : Finset.Icc A B₁ ∩ Finset.Icc A₂ B = Finset.Icc A₂ B₁ := by
    ext n; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
  have hu : Finset.Icc A B₁ ∪ Finset.Icc A₂ B = Finset.Icc A B := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h := Finset.sum_union_inter (s₁ := Finset.Icc A B₁) (s₂ := Finset.Icc A₂ B) (f := f)
  rw [hu, hi] at h; exact eq_sub_of_add_eq h

private lemma sum_Icc_sub_Icc {A' A A'' B'' B' B : ℕ} (h1 : A' ≤ A) (h2 : A ≤ A'')
    (h3 : B'' ≤ B') (h4 : B' ≤ B) (h5 : A ≤ B'' + 1) (h6 : A'' ≤ B' + 1) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc A' B', f n - ∑ n ∈ Finset.Icc A B, f n =
      (∑ n ∈ Finset.Icc A' B'', f n - ∑ n ∈ Finset.Icc A B'', f n) -
        (∑ n ∈ Finset.Icc A'' B, f n - ∑ n ∈ Finset.Icc A'' B', f n) := by
  have hi : ∀ u v : ℕ, A' ≤ u → v ≤ B →
      ∑ n ∈ Finset.Icc u v, f n =
        ∑ n ∈ Finset.Icc A' B, (if u ≤ n ∧ n ≤ v then f n else 0) := fun u v _ _ ↦ by
    rw [← Finset.sum_filter, Finset.filter_congr_decidable]
    congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hi A' B' le_rfl h4, hi A B h1 le_rfl, hi A' B'' le_rfl (h3.trans h4),
    hi A B'' h1 (h3.trans h4), hi A'' B (h1.trans h2) le_rfl, hi A'' B' (h1.trans h2) h4]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_mem := Finset.mem_Icc.mp hn
  by_cases hA : A ≤ n <;> by_cases hA'' : A'' ≤ n <;>
    by_cases hB'' : n ≤ B'' <;> by_cases hB' : n ≤ B' <;> simp_all <;> omega

/-! ### 2. Compact and Short-Interval Cases -/

private lemma exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le_compact
    {c K_y K_τ X₀ : ℝ} (hKy : 1 ≤ K_y) (hKτ : 0 < K_τ) (hX₀ : 2 ≤ X₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      2 ≤ x → x ≤ X₀ → x ≤ y → y ≤ K_y * x →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x → 0 < τ →
        ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
          C * shiftedZetaZeroErrorBound x y τ := by
  obtain ⟨C_cmp, hCcmp_pos, hCcmp⟩ := exists_norm_shiftedZetaZeroSum_le_on_compact (X₀ := X₀) hKy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX₀_nn : 0 ≤ Real.log X₀ := Real.log_nonneg (by linarith)
  let C_sum : ℝ := C_cmp / Real.log 2
  let C_prm : ℝ :=
    ((Real.exp (K_τ * Real.log X₀) + 1) * (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ)) /
      (Real.log 2) ^ 2
  refine ⟨C_sum + C_prm + 1, by dsimp [C_sum, C_prm]; positivity,
    fun x y τ hx hxX hxy hyK _ hτK hτ0 ↦ ?_⟩
  have ⟨hx0, hy0⟩ : 0 < x ∧ 0 < y := ⟨by linarith, by linarith⟩
  have hsum_bd : ‖shiftedZetaZeroSum x y τ‖ ≤ C_sum * shiftedZetaZeroErrorBound x y τ := by
    calc ‖shiftedZetaZeroSum x y τ‖
        ≤ C_cmp * Real.exp (τ / (2 * x)) * Real.log x := hCcmp x y τ hx hxX hxy hyK hτ0.le
      _ = C_cmp * (Real.exp (τ / (2 * x)) * Real.log x) := by ring
      _ ≤ C_cmp * ((Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ) :=
          mul_le_mul_of_nonneg_left (exp_half_mul_log_le_errorBound (y := y) (τ := τ) hx hτ0.le)
            hCcmp_pos.le
      _ = C_sum * shiftedZetaZeroErrorBound x y τ := by dsimp [C_sum]; ring
  have hlogx_le : Real.log x ≤ Real.log X₀ := Real.log_le_log hx0 hxX
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hτ_ub : τ ≤ K_τ * X₀ * Real.log X₀ := hτK.trans (by gcongr)
  have hτx_ub : τ / x ≤ K_τ * Real.log X₀ := by
    calc τ / x ≤ (K_τ * x * Real.log x) / x := div_le_div_of_nonneg_right hτK hx0.le
      _ = K_τ * Real.log x := by field_simp [hx0.ne']
      _ ≤ K_τ * Real.log X₀ := by gcongr
  have hterm : ∀ n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊,
      ‖primeMainTermSummand τ n‖ ≤ (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ) := by
    intro n hn
    have hna : Real.exp (τ / y) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have h1_lt : 1 < Real.exp (τ / y) := Real.one_lt_exp_iff.mpr (div_pos hτ0 hy0)
    have hn2 : 2 ≤ n := by
      by_contra hlt; push Not at hlt
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith
    have hrpow_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h2pi_ge1 : (1 : ℝ) ≤ (2 * π) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    calc ‖primeMainTermSummand τ n‖
        ≤ (τ ^ (1 / 2 : ℝ) / (2 * π) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          norm_primeMainTermSummand_le hτ0 hn2
      _ ≤ τ ^ (1 / 2 : ℝ) * 1 :=
          mul_le_mul (div_le_self (Real.rpow_nonneg hτ0.le _) h2pi_ge1) hrpow_le
            (by positivity) (by positivity)
      _ ≤ (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ) := by
          rw [mul_one]; exact Real.rpow_le_rpow hτ0.le hτ_ub (by norm_num)
  have hcard : ((Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊).card : ℝ) ≤
      Real.exp (K_τ * Real.log X₀) + 1 := by
    have hc1 : (Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊).card ≤
        ⌊Real.exp (τ / x)⌋₊ + 1 := by
      rw [Nat.card_Icc]; omega
    have hc2 : ((⌊Real.exp (τ / x)⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp (τ / x) + 1 := by
      push_cast; linarith [Nat.floor_le (Real.exp_pos (τ / x)).le]
    have hexp : Real.exp (τ / x) ≤ Real.exp (K_τ * Real.log X₀) := Real.exp_le_exp.mpr hτx_ub
    exact (Nat.cast_le.mpr hc1).trans (hc2.trans (by linarith))
  have hprm_bd : ‖shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
      C_prm * shiftedZetaZeroErrorBound x y τ := by
    rw [shiftedZetaZeroPrimeMainTerm_eq_sum]
    have hconst : ‖∑ n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊,
          primeMainTermSummand τ n‖ ≤
        (Real.exp (K_τ * Real.log X₀) + 1) * (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ) := by
      calc ‖∑ n ∈ Finset.Icc _ _, primeMainTermSummand τ n‖
          ≤ ∑ n ∈ Finset.Icc _ _, ‖primeMainTermSummand τ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊,
              (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / x)⌋₊).card : ℝ) *
              (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ) := by simp
        _ ≤ (Real.exp (K_τ * Real.log X₀) + 1) * (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    have herr_lb : 1 ≤ shiftedZetaZeroErrorBound x y τ / (Real.log 2) ^ 2 :=
      (one_le_div (pow_pos hlog2_pos 2)).mpr (log_two_sq_le_shiftedZetaZeroErrorBound hx hτ0.le)
    calc ‖∑ n ∈ Finset.Icc _ _, primeMainTermSummand τ n‖
        ≤ ((Real.exp (K_τ * Real.log X₀) + 1) * (K_τ * X₀ * Real.log X₀) ^ (1 / 2 : ℝ)) *
            (shiftedZetaZeroErrorBound x y τ / (Real.log 2) ^ 2) :=
          hconst.trans (le_mul_of_one_le_right (by positivity) herr_lb)
      _ = C_prm * shiftedZetaZeroErrorBound x y τ := by dsimp [C_prm]; ring
  have herr_nn : 0 ≤ shiftedZetaZeroErrorBound x y τ :=
    shiftedZetaZeroErrorBound_nonneg (by linarith) hτ0.le
  calc ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖
      ≤ ‖shiftedZetaZeroSum x y τ‖ + ‖shiftedZetaZeroPrimeMainTerm x y τ‖ := norm_add_le _ _
    _ ≤ (C_sum + C_prm) * shiftedZetaZeroErrorBound x y τ := by linarith
    _ ≤ (C_sum + C_prm + 1) * shiftedZetaZeroErrorBound x y τ := by nlinarith

private lemma exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le_short
    {c K_y K_τ : ℝ} (hc0 : 0 < c) (hKy : 1 ≤ K_y) (hKτ : 0 < K_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      10 ≤ x → x ≤ y → y ≤ K_y * x → y < x + 2 →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x →
        ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
          C * shiftedZetaZeroErrorBound x y τ := by
  obtain ⟨C_str, hCstr_pos, hCstr⟩ := exists_norm_shiftedZetaZeroSum_strip_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKy_log : 0 ≤ Real.log K_y := Real.log_nonneg hKy
  let C_prm : ℝ :=
    (Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ)) / Real.log 2 +
      Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)
  let C_sum : ℝ := C_str * (2 + Real.log K_y / Real.log 2 + 1) / Real.log 2
  refine ⟨C_sum + 3 * C_prm + 1, by dsimp [C_sum, C_prm]; positivity,
    fun x y τ hx hxy hyK hy2 hτc hτK ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτc
  set m : ℝ := min y (x + 1)
  have hxm : x ≤ m := le_min hxy (by linarith)
  have hmy : m ≤ y := min_le_left _ _
  have hm1 : m ≤ x + 1 := min_le_right _ _
  have hym1 : y ≤ m + 1 := by
    rcases min_cases y (x + 1) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩ <;> linarith
  have hm_pos : 0 < m := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le_x : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos (by linarith)
  have hsum_split :
      shiftedZetaZeroSum x y τ = shiftedZetaZeroSum x m τ + shiftedZetaZeroSum m y τ :=
    (shiftedZetaZeroSum_add_adjacent hxm hmy τ).symm
  have hlog_m : Real.log m ≤ 2 * Real.log x := by
    calc Real.log m ≤ Real.log (2 * x) := Real.log_le_log hm_pos (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx0.ne'
      _ ≤ 2 * Real.log x := by linarith
  have hlog_y : Real.log y ≤ (Real.log K_y / Real.log 2 + 1) * Real.log x := by
    have h1 : Real.log K_y ≤ (Real.log K_y / Real.log 2) * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2_le_x hKy_log
    calc Real.log y ≤ Real.log (K_y * x) := Real.log_le_log (by linarith) hyK
      _ = Real.log K_y + Real.log x := Real.log_mul (by linarith) hx0.ne'
      _ ≤ (Real.log K_y / Real.log 2 + 1) * Real.log x := by linarith
  have hb1 : ‖shiftedZetaZeroSum x m τ‖ ≤
      C_str * 2 * (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by
    calc ‖shiftedZetaZeroSum x m τ‖
        ≤ C_str * Real.exp (τ / (2 * x)) * Real.log m := hCstr x m τ (by linarith) hxm hm1 hτ0.le
      _ ≤ C_str * Real.exp (τ / (2 * x)) * (2 * Real.log x) :=
          mul_le_mul_of_nonneg_left hlog_m (by positivity)
      _ = C_str * 2 * (Real.exp (τ / (2 * x)) * Real.log x) := by ring
      _ ≤ C_str * 2 * ((Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ) :=
          mul_le_mul_of_nonneg_left
            (exp_half_mul_log_le_errorBound (y := y) (τ := τ) (by linarith) hτ0.le)
            (by positivity)
      _ = C_str * 2 * (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by ring
  have hb2 : ‖shiftedZetaZeroSum m y τ‖ ≤
      C_str * (Real.log K_y / Real.log 2 + 1) * (Real.log 2)⁻¹ *
        shiftedZetaZeroErrorBound x y τ := by
    have hexp : Real.exp (τ / (2 * m)) ≤ Real.exp (τ / (2 * x)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ0.le (by positivity) (by linarith))
    calc ‖shiftedZetaZeroSum m y τ‖
        ≤ C_str * Real.exp (τ / (2 * m)) * Real.log y :=
          hCstr m y τ (by linarith) hmy hym1 hτ0.le
      _ ≤ C_str * Real.exp (τ / (2 * x)) * ((Real.log K_y / Real.log 2 + 1) * Real.log x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hCstr_pos.le) hlog_y
            (Real.log_nonneg (by linarith)) (by positivity)
      _ = C_str * (Real.log K_y / Real.log 2 + 1) * (Real.exp (τ / (2 * x)) * Real.log x) := by
          ring
      _ ≤ C_str * (Real.log K_y / Real.log 2 + 1) *
            ((Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ) :=
          mul_le_mul_of_nonneg_left
            (exp_half_mul_log_le_errorBound (y := y) (τ := τ) (by linarith) hτ0.le)
            (mul_nonneg hCstr_pos.le (by positivity))
      _ = C_str * (Real.log K_y / Real.log 2 + 1) * (Real.log 2)⁻¹ *
            shiftedZetaZeroErrorBound x y τ := by ring
  have hsum_bd : ‖shiftedZetaZeroSum x y τ‖ ≤ C_sum * shiftedZetaZeroErrorBound x y τ := by
    rw [hsum_split]
    calc ‖shiftedZetaZeroSum x m τ + shiftedZetaZeroSum m y τ‖
        ≤ ‖shiftedZetaZeroSum x m τ‖ + ‖shiftedZetaZeroSum m y τ‖ := norm_add_le _ _
      _ ≤ C_str * 2 * (Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ +
            C_str * (Real.log K_y / Real.log 2 + 1) * (Real.log 2)⁻¹ *
              shiftedZetaZeroErrorBound x y τ := add_le_add hb1 hb2
      _ = C_sum * shiftedZetaZeroErrorBound x y τ := by dsimp [C_sum]; ring
  have hτ_ym : τ / y ≤ τ / m := div_le_div_of_nonneg_left hτ0.le hm_pos hmy
  have hτ_mx : τ / m ≤ τ / x := div_le_div_of_nonneg_left hτ0.le hx0 hxm
  have h1 : ⌈Real.exp (τ / y)⌉₊ ≤ ⌈Real.exp (τ / m)⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.mpr hτ_ym)
  have h2 : ⌊Real.exp (τ / m)⌋₊ ≤ ⌊Real.exp (τ / x)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr hτ_mx)
  have h3 : ⌊Real.exp (τ / m)⌋₊ ≤ ⌈Real.exp (τ / m)⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_pos _).le).trans (Nat.le_ceil _)
  have h4 : ⌈Real.exp (τ / m)⌉₊ ≤ ⌊Real.exp (τ / m)⌋₊ + 1 := by
    refine Nat.ceil_le.mpr ?_; push_cast; exact (Nat.lt_floor_add_one (Real.exp (τ / m))).le
  have hprm_eq : shiftedZetaZeroPrimeMainTerm x y τ =
      ∑ n ∈ Finset.Icc ⌈Real.exp (τ / y)⌉₊ ⌊Real.exp (τ / m)⌋₊, primeMainTermSummand τ n +
      ∑ n ∈ Finset.Icc ⌈Real.exp (τ / m)⌉₊ ⌊Real.exp (τ / x)⌋₊, primeMainTermSummand τ n -
      ∑ n ∈ Finset.Icc ⌈Real.exp (τ / m)⌉₊ ⌊Real.exp (τ / m)⌋₊, primeMainTermSummand τ n := by
    rw [shiftedZetaZeroPrimeMainTerm_eq_sum]; exact sum_Icc_split_at h1 h2 h3 h4 _
  have hp1 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy hxm hmy (by linarith)
    (by linarith) hτc hτK
  have hp2 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy le_rfl hxm (by linarith)
    (by linarith) hτc hτK
  have hp3 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy hxm le_rfl (by linarith)
    (by linarith) hτc hτK
  have hprm_bd : ‖shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
      3 * C_prm * shiftedZetaZeroErrorBound x y τ := by
    rw [hprm_eq]
    calc ‖_ + _ - _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 * C_prm * shiftedZetaZeroErrorBound x y τ := by dsimp [C_prm]; linarith
  have herr_nn : 0 ≤ shiftedZetaZeroErrorBound x y τ :=
    shiftedZetaZeroErrorBound_nonneg (by linarith) hτ0.le
  calc ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖
      ≤ ‖shiftedZetaZeroSum x y τ‖ + ‖shiftedZetaZeroPrimeMainTerm x y τ‖ := norm_add_le _ _
    _ ≤ (C_sum + 3 * C_prm) * shiftedZetaZeroErrorBound x y τ := by linarith
    _ ≤ (C_sum + 3 * C_prm + 1) * shiftedZetaZeroErrorBound x y τ := by nlinarith

/-! ### 3. Main Regime Helpers: Interval Integral, Tail Modes, and Stationary Phase -/

private lemma norm_zetaZeroOrdIntervalIntegral_le_high_freq
    {c K_y : ℝ} (hc0 : 0 < c) (hKy : 1 ≤ K_y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      10 ≤ x → x ≤ y → y ≤ K_y * x → c * x * Real.log 2 ≤ τ →
        ‖zetaZeroOrdIntervalIntegral x y τ‖ ≤ C * Real.log x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (1 + K_y) * (Real.log K_y + 3) / (c * Real.log 2) + 1
  refine ⟨C, by dsimp [C]; have := Real.log_nonneg hKy; positivity,
    fun x y τ hx hxy hyK hτc ↦ ?_⟩
  have ⟨hx0, hy0⟩ : 0 < x ∧ 0 < y := ⟨by linarith, by linarith⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτc
  have hlogx_ge2 : (2 : ℝ) ≤ Real.log x := by
    have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : (2 : ℝ) ≤ Real.log 10 := (Real.le_log_iff_exp_le (by norm_num)).mpr
      (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])
    exact h1.trans (Real.log_le_log (by norm_num) hx)
  have hdiv_le : x / (2 * π * τ) ≤ 1 / (c * Real.log 2) := by
    have hτx : c * Real.log 2 ≤ τ / x := (le_div_iff₀ hx0).mpr (by linarith)
    have hxτ : x / τ ≤ 1 / (c * Real.log 2) := by
      calc x / τ = (τ / x)⁻¹ := by field_simp [hx0.ne', hτ0.ne']
        _ ≤ (c * Real.log 2)⁻¹ := inv_anti₀ (mul_pos hc0 hlog2_pos) hτx
        _ = 1 / (c * Real.log 2) := (one_div _).symm
    have h2pi1 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
    calc x / (2 * π * τ) = (1 / (2 * π)) * (x / τ) := by ring
      _ ≤ 1 * (1 / (c * Real.log 2)) :=
          mul_le_mul ((div_le_one (by positivity)).mpr h2pi1) hxτ (by positivity) zero_le_one
      _ = 1 / (c * Real.log 2) := one_mul _
  have h2pi_nn : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hKy_nn : 0 ≤ Real.log K_y := Real.log_nonneg hKy
  have hmx : ‖zetaZeroOrdMainTerm x τ‖ ≤
      (Real.log K_y + 3) / (c * Real.log 2) * Real.log x := by
    have hlog_div : |Real.log (x / (2 * π))| + 1 ≤ (Real.log K_y + 3) * Real.log x := by
      rw [Real.log_div hx0.ne' (by positivity)]
      have h1 : |Real.log x - Real.log (2 * π)| ≤ Real.log x + 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by linarith), abs_of_nonneg h2pi_nn]
        linarith [log_two_pi_le_two]
      have hmul_nn : 0 ≤ Real.log K_y * Real.log x := mul_nonneg hKy_nn (by linarith)
      calc |Real.log x - Real.log (2 * π)| + 1 ≤ Real.log x + 3 := by linarith
        _ ≤ 3 * Real.log x := by linarith
        _ ≤ Real.log K_y * Real.log x + 3 * Real.log x := by linarith
        _ = (Real.log K_y + 3) * Real.log x := by ring
    calc ‖zetaZeroOrdMainTerm x τ‖
        ≤ (x / (2 * π * τ)) * (|Real.log (x / (2 * π))| + 1) := by
          simpa [abs_of_pos hτ0] using norm_zetaZeroOrdMainTerm_le_div_abs_tau hx0 hτ0.ne'
      _ ≤ (1 / (c * Real.log 2)) * ((Real.log K_y + 3) * Real.log x) :=
          mul_le_mul hdiv_le hlog_div (by positivity) (by positivity)
      _ = (Real.log K_y + 3) / (c * Real.log 2) * Real.log x := by ring
  have hmy : ‖zetaZeroOrdMainTerm y τ‖ ≤
      K_y * (Real.log K_y + 3) / (c * Real.log 2) * Real.log x := by
    have hdiv_y : y / (2 * π * τ) ≤ K_y * (1 / (c * Real.log 2)) := by
      calc y / (2 * π * τ) ≤ (K_y * x) / (2 * π * τ) :=
            div_le_div_of_nonneg_right hyK (by positivity)
        _ = K_y * (x / (2 * π * τ)) := by ring
        _ ≤ K_y * (1 / (c * Real.log 2)) := mul_le_mul_of_nonneg_left hdiv_le (by linarith)
    have hlog_div : |Real.log (y / (2 * π))| + 1 ≤ (Real.log K_y + 3) * Real.log x := by
      rw [Real.log_div hy0.ne' (by positivity)]
      have hlog_y : Real.log y ≤ Real.log K_y + Real.log x := by
        calc Real.log y ≤ Real.log (K_y * x) := Real.log_le_log hy0 hyK
          _ = Real.log K_y + Real.log x := Real.log_mul (by linarith) hx0.ne'
      have h1 : |Real.log y - Real.log (2 * π)| ≤ Real.log y + 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg h2pi_nn]
        linarith [log_two_pi_le_two]
      have hKy_mul : Real.log K_y ≤ Real.log K_y * Real.log x :=
        le_mul_of_one_le_right hKy_nn (by linarith)
      calc |Real.log y - Real.log (2 * π)| + 1 ≤ Real.log y + 3 := by linarith
        _ ≤ Real.log K_y + Real.log x + 3 := by linarith
        _ ≤ Real.log K_y * Real.log x + 3 * Real.log x := by linarith
        _ = (Real.log K_y + 3) * Real.log x := by ring
    calc ‖zetaZeroOrdMainTerm y τ‖
        ≤ (y / (2 * π * τ)) * (|Real.log (y / (2 * π))| + 1) := by
          simpa [abs_of_pos hτ0] using norm_zetaZeroOrdMainTerm_le_div_abs_tau hy0 hτ0.ne'
      _ ≤ (K_y * (1 / (c * Real.log 2))) * ((Real.log K_y + 3) * Real.log x) :=
          mul_le_mul hdiv_y hlog_div (by positivity) (by positivity)
      _ = K_y * (Real.log K_y + 3) / (c * Real.log 2) * Real.log x := by ring
  rw [zetaZeroOrdIntervalIntegral_eq_sub_mainTerm hx0 hy0 τ]
  calc ‖zetaZeroOrdMainTerm y τ - zetaZeroOrdMainTerm x τ‖
      ≤ ‖zetaZeroOrdMainTerm y τ‖ + ‖zetaZeroOrdMainTerm x τ‖ := norm_sub_le _ _
    _ ≤ K_y * (Real.log K_y + 3) / (c * Real.log 2) * Real.log x +
          (Real.log K_y + 3) / (c * Real.log 2) * Real.log x := add_le_add hmy hmx
    _ = ((1 + K_y) * (Real.log K_y + 3) / (c * Real.log 2)) * Real.log x := by ring
    _ ≤ C * Real.log x := by
        dsimp [C]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by linarith)

private lemma summable_mode_terms {x x' y' τ : ℝ} (hx : 10 ≤ x) (hxx' : x ≤ x')
    (hx'y' : x' ≤ y') (hτ : 0 ≤ τ) :
    Summable (fun n : ℕ ↦
      (((ArithmeticFunction.vonMangoldt n : ℝ) /
        (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
        leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n) := by
  set η : ℝ := 1 / Real.log x
  set d : ℝ := 1 / 2 + η
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hη : 0 < η := by dsimp [η]; positivity
  have hsum : Summable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) :=
    summable_vonMangoldt_div_rpow (by linarith)
  let B : ℝ := (y' - x') * Real.exp (d * τ / x')
  refine Summable.of_norm_bounded (hsum.mul_right B) fun n ↦ ?_
  have hcoeff_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn]
  refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
  rw [leftVerticalModeIntegral_def]
  have hpt : ∀ t ∈ Set.Ioc x' y',
      ‖(Real.exp (d * τ / t) : ℂ) *
          stdExp ((t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π))‖ ≤
        Real.exp (d * τ / x') := fun t ht ↦ by
    rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_left (by dsimp [d]; positivity) (by linarith) ht.1.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le hx'y'
    (Filter.Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  dsimp [B]; exact hle

private lemma modeAmp_le_M0 {x t τ K_τ : ℝ} (hx : 10 ≤ x) (hxt : x ≤ t) (hτ0 : 0 ≤ τ)
    (hτK : τ ≤ K_τ * x * Real.log x) :
    modeAmp (1 / 2 + 1 / Real.log x) τ t ≤ Real.exp K_τ * Real.exp (τ / (2 * x)) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [modeAmp_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (1 / 2 + 1 / Real.log x) * τ / t ≤ (1 / 2 + 1 / Real.log x) * τ / x :=
    div_le_div_of_nonneg_left (by positivity) hx0 hxt
  have h2 : (1 / Real.log x) * τ / x ≤ K_τ := by
    have heq : (1 / Real.log x) * τ / x = τ / (x * Real.log x) := by ring
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  linarith [show (1 / 2 + 1 / Real.log x) * τ / x =
    (1 / Real.log x) * τ / x + τ / (2 * x) by ring]

private lemma exists_norm_modeTail_le (K_τ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x x' y' τ : ℝ,
      10 ≤ x → x ≤ x' → x' ≤ y' → 0 ≤ τ → τ ≤ K_τ * x * Real.log x →
        ‖(1 / (2 * (π : ℂ))) * ∑' n : ℕ,
          (if n ∈ Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊) ⌊Real.exp (τ / x' + 1)⌋₊
            then (0 : ℂ)
            else (((ArithmeticFunction.vonMangoldt n : ℝ) /
                (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
              leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n)‖ ≤
          C * Real.exp (τ / (2 * x)) * Real.log x := by
  obtain ⟨C_L, hCL_pos, hCL⟩ := exists_tsum_vonMangoldt_one_add_le
  refine ⟨2 * C_L * Real.exp K_τ + 1, by positivity, fun x x' y' τ hx hxx' hx'y' hτ0 hτK ↦ ?_⟩
  set η : ℝ := 1 / Real.log x
  set d : ℝ := 1 / 2 + η
  set Mid : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊) ⌊Real.exp (τ / x' + 1)⌋₊
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he10 : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (he10.trans hx)
    rwa [Real.log_exp] at this
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le1 : η ≤ 1 := by dsimp [η]; exact div_le_one_of_le₀ hlogx_ge1 hlogx_pos.le
  have hsum_η : Summable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) :=
    summable_vonMangoldt_div_rpow (by linarith)
  have hS_le : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) ≤
      C_L * Real.log x := by
    calc ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)
        ≤ C_L / η := hCL η hη_pos hη_le1
      _ = C_L * Real.log x := by dsimp [η]; field_simp [hlogx_pos.ne']
  let M₀ : ℝ := Real.exp K_τ * Real.exp (τ / (2 * x))
  have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hterm_bd : ∀ n : ℕ,
      ‖if n ∈ Mid then (0 : ℂ)
        else (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
          leftVerticalModeIntegral x' y' d τ n‖ ≤
      ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) * (2 * M₀) := by
    intro n
    by_cases hn_mem : n ∈ Mid
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hn_mem).elim), norm_zero]
      exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (by positivity)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hn_mem h).elim)]
      rcases le_or_gt n 1 with hn1 | hn2
      · interval_cases n <;> simp
      · have hcoeff_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn]
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
        have hpos_Icc : ∀ t ∈ Set.Icc x' y', 0 < t := fun t ht ↦ by linarith [ht.1]
        have hne_Icc : ∀ t ∈ Set.Icc x' y', t ≠ 0 := fun t ht ↦ (hpos_Icc t ht).ne'
        let f' : ℝ → ℝ := fun t ↦ (Real.log (n : ℝ) - τ / t) / (2 * π)
        have hf_d : ∀ t ∈ Set.Icc x' y', HasDerivAt (modePhase τ n) (f' t) t := fun t ht ↦ by
          have ht0 : 0 < t := hpos_Icc t ht
          dsimp [f']; rw [← deriv_modePhase_eq ht0 τ n]
          exact ((contDiffOn_modePhase τ n).differentiableOn (by norm_num) t
            ht0).differentiableAt (isOpen_Ioi.mem_nhds ht0) |>.hasDerivAt
        have hf'_c : ContinuousOn f' (Set.Icc x' y') :=
          ((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne_Icc))).div_const _
        have hf'_m : MonotoneOn f' (Set.Icc x' y') := fun t₁ ht₁ t₂ _ h12 ↦ by
          dsimp [f']
          have hdiv : τ / t₂ ≤ τ / t₁ := div_le_div_of_nonneg_left hτ0 (hpos_Icc t₁ ht₁) h12
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hnot_mid : n < ⌈Real.exp (τ / y' - 1)⌉₊ ∨ ⌊Real.exp (τ / x' + 1)⌋₊ < n := by
          by_contra hcon; push Not at hcon
          exact hn_mem (Finset.mem_Icc.mpr ⟨max_le hn2 hcon.1, hcon.2⟩)
        have hf'_ge : ∀ t ∈ Set.Icc x' y', 1 / (2 * π) ≤ |f' t| := fun t ht ↦ by
          dsimp [f']
          have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
          rw [abs_div, abs_of_pos h2pi_pos]
          refine div_le_div_of_nonneg_right ?_ h2pi_pos.le
          have hn_pos : (0 : ℝ) < n := by positivity
          rcases hnot_mid with hlo | hhi
          · have hlt_exp : (n : ℝ) < Real.exp (τ / y' - 1) := by
              by_contra hge; push Not at hge
              exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hlo)
            have hlog_lt : Real.log (n : ℝ) < τ / y' - 1 := by
              have := Real.log_lt_log hn_pos hlt_exp; rwa [Real.log_exp] at this
            have hτ_le : τ / y' ≤ τ / t := div_le_div_of_nonneg_left hτ0 (hpos_Icc t ht) ht.2
            have hneg : Real.log (n : ℝ) - τ / t ≤ -1 := by linarith
            rw [abs_of_nonpos (by linarith)]; linarith
          · have hexp_lt : Real.exp (τ / x' + 1) < (n : ℝ) := by
              have h1 : Real.exp (τ / x' + 1) < ((⌊Real.exp (τ / x' + 1)⌋₊ + 1 : ℕ) : ℝ) := by
                push_cast; exact Nat.lt_floor_add_one _
              have h2 : ((⌊Real.exp (τ / x' + 1)⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast hhi
              linarith
            have hlog_gt : τ / x' + 1 < Real.log (n : ℝ) := by
              have := Real.log_lt_log (Real.exp_pos _) hexp_lt; rwa [Real.log_exp] at this
            have hτ_le : τ / t ≤ τ / x' := div_le_div_of_nonneg_left hτ0 (by linarith) ht.1
            have hpos : 1 ≤ Real.log (n : ℝ) - τ / t := by linarith
            rw [abs_of_nonneg (by linarith)]; linarith
        have hamp_anti : AntitoneOn (modeAmp d τ) (Set.Icc x' y') :=
          fun t₁ ht₁ t₂ _ h12 ↦ by
            rw [modeAmp_def, modeAmp_def]
            exact Real.exp_le_exp.mpr <|
              div_le_div_of_nonneg_left (by dsimp [d]; positivity) (hpos_Icc t₁ ht₁) h12
        have hamp_le : ∀ t ∈ Set.Icc x' y', modeAmp d τ t ≤ M₀ := fun t ht ↦
          modeAmp_le_M0 hx (hxx'.trans ht.1) hτ0 hτK
        have hvdc := norm_integral_mul_stdExp_le_of_monotone_weight_deriv hx'y' hM₀_nn
          (by positivity : 0 < 1 / (2 * π)) hf_d hf'_c (Or.inl hf'_m) hf'_ge
          (fun _ _ ↦ by rw [modeAmp_def]; exact (Real.exp_pos _).le) hamp_le (Or.inr hamp_anti)
        rw [leftVerticalModeIntegral_def]
        refine (le_of_eq_of_le ?_ hvdc).trans_eq ?_
        · congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [modeAmp_def, modePhase_def]
        · field_simp [Real.pi_pos.ne']
  have hsum_tail : Summable (fun n : ℕ ↦
      if n ∈ Mid then (0 : ℂ)
      else (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
        leftVerticalModeIntegral x' y' d τ n) :=
    Summable.of_norm_bounded (hsum_η.mul_right (2 * M₀)) hterm_bd
  have h2pi1 : 1 / (2 * π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc (1 / (2 * π)) * ‖∑' n : ℕ, _‖
      ≤ 1 * ∑' n : ℕ, ‖if n ∈ Mid then (0 : ℂ)
            else (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
              leftVerticalModeIntegral x' y' d τ n‖ :=
        mul_le_mul h2pi1 (norm_tsum_le_tsum_norm hsum_tail.norm) (norm_nonneg _) zero_le_one
    _ = ∑' n : ℕ, ‖if n ∈ Mid then (0 : ℂ) else _‖ := one_mul _
    _ ≤ ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) * (2 * M₀) :=
        Summable.tsum_le_tsum hterm_bd hsum_tail.norm (hsum_η.mul_right (2 * M₀))
    _ = (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) * (2 * M₀) :=
        tsum_mul_right
    _ ≤ (C_L * Real.log x) * (2 * M₀) := mul_le_mul_of_nonneg_right hS_le (by positivity)
    _ = (2 * C_L * Real.exp K_τ) * Real.exp (τ / (2 * x)) * Real.log x := by dsimp [M₀]; ring
    _ ≤ (2 * C_L * Real.exp K_τ + 1) * Real.exp (τ / (2 * x)) * Real.log x := by
        have hnn : 0 ≤ Real.exp (τ / (2 * x)) * Real.log x := by positivity
        nlinarith

private lemma mode_stationary_bound
    {c K_y C_st K_sp x x' y' τ U A M₀ M₁ M₂ H : ℝ} {n : ℕ}
    (hc0 : 0 < c) (hKy : 1 ≤ K_y) (_hx0 : 0 < x) (hx'0 : 0 < x') (hy'0 : 0 < y')
    (hx'y' : x' < y') (hτ0 : 0 < τ) (hη_pos : 0 < 1 / Real.log x)
    (hCst_pos : 0 < C_st) (hU_len : y' - x' ≤ U) (_hA_pos : 0 < A) (hH_pos : 0 < H)
    (hM₀_le : M₀ ≤ (c * Real.log 2)⁻¹ * H)
    (hAU_le : A / U ≤ (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹)
    (hM₁_A : M₁ * A = (K_y + 1) * H * (A / U)) (hM₁_U : M₁ * U = (K_y + 1) * H)
    (hM₂_AU : M₂ * A * U ≤ (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H)
    (hKsp_st : C_st * ((c * Real.log 2)⁻¹ * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) +
        (K_y + 1) * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) +
        (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹)) ≤ K_sp)
    (hn2 : 2 ≤ n) (hn_S' : n ∈ Finset.Icc ⌈Real.exp (τ / y')⌉₊ ⌊Real.exp (τ / x')⌋₊)
    (hsp : ∀ {t₀ : ℝ}, t₀ ∈ Set.Icc x' y' → deriv (modePhase τ n) t₀ = 0 →
      ‖(∫ t in x'..y', (modeAmp (1 / 2 + 1 / Real.log x) τ t : ℂ) *
            stdExp (modePhase τ n t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) *
            (modeAmp (1 / 2 + 1 / Real.log x) τ t₀ : ℂ) *
            stdExp (modePhase τ n t₀)) /
          (((iteratedDeriv 2 (modePhase τ n) t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C_st * (M₀ * stationaryPhaseError A U (deriv (modePhase τ n) x')
            (deriv (modePhase τ n) y') +
          M₁ * (A + U * ((max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) x'|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) y'|)⁻¹)) + M₂ * A * U)) :
    let η : ℝ := 1 / Real.log x
    let d : ℝ := 1 / 2 + η
    let c_n : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)
    let E_end : ℝ :=
      (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) x'|)⁻¹ +
      (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) y'|)⁻¹
    ‖(1 / (2 * (π : ℂ))) * ((c_n : ℂ) * leftVerticalModeIntegral x' y' d τ n) -
        primeMainTermSummand τ n‖ ≤
      K_sp * H * (c_n + (Real.log (n : ℝ) / (n : ℝ)) * E_end) := by
  intro η d c_n E_end
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_n_nn : 0 ≤ c_n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hc_n_le_log : c_n ≤ Real.log (n : ℝ) / (n : ℝ) := by
    have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + η) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by linarith : (1 : ℝ) ≤ 1 + η)
    exact div_le_div₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      ArithmeticFunction.vonMangoldt_le_log hn_pos hn_rpow
  have hpref_norm : ‖(1 / (2 * (π : ℂ))) * (c_n : ℂ)‖ ≤ c_n := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc_n_nn]
    exact mul_le_of_le_one_left hc_n_nn
      ((div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three]))
  have h_int_eq : leftVerticalModeIntegral x' y' d τ n =
      ∫ t in x'..y', (modeAmp d τ t : ℂ) * stdExp (modePhase τ n t) := by
    rw [leftVerticalModeIntegral_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [modeAmp_def, modePhase_def]
  have hE_end_nn : 0 ≤ E_end := by positivity
  have hErr_le : stationaryPhaseError A U (deriv (modePhase τ n) x')
        (deriv (modePhase τ n) y') ≤
      (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end := by
    rw [stationaryPhaseError_def]
    dsimp only [E_end]
    linarith
  have hna : Real.exp (τ / y') ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_S').1)
  have hnb : (n : ℝ) ≤ Real.exp (τ / x') :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_S').2).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_lo : τ / y' ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hna; rwa [Real.log_exp] at this
  have hlogn_hi : Real.log (n : ℝ) ≤ τ / x' := by
    have := Real.log_le_log hn_pos hnb; rwa [Real.log_exp] at this
  set t₀ : ℝ := τ / Real.log (n : ℝ)
  have ht₀_mem : t₀ ∈ Set.Icc x' y' := by
    refine ⟨(le_div_iff₀ hlogn_pos).mpr ?_, (div_le_iff₀ hlogn_pos).mpr ?_⟩
    · calc x' * Real.log (n : ℝ) ≤ x' * (τ / x') := mul_le_mul_of_nonneg_left hlogn_hi hx'0.le
        _ = τ := by field_simp [hx'0.ne']
    · calc τ = y' * (τ / y') := by field_simp [hy'0.ne']
        _ ≤ y' * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlogn_lo hy'0.le
  have ht₀_pos : 0 < t₀ := div_pos hτ0 hlogn_pos
  have hf'0 : deriv (modePhase τ n) t₀ = 0 := by
    rw [deriv_modePhase_eq ht₀_pos τ n]
    dsimp [t₀]
    field_simp [hlogn_pos.ne', hτ0.ne']
    ring
  have hsp0 := hsp ht₀_mem hf'0
  have hmain := stationaryPhase_mainTerm_eq_primeMainTermSummand (η := η) hτ0 hn2
  have hrew : (1 / (2 * (π : ℂ))) * ((c_n : ℂ) * leftVerticalModeIntegral x' y' d τ n) -
        primeMainTermSummand τ n =
      ((1 / (2 * (π : ℂ))) * (c_n : ℂ)) *
        ((∫ t in x'..y', (modeAmp d τ t : ℂ) * stdExp (modePhase τ n t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) * (modeAmp d τ t₀ : ℂ) *
              stdExp (modePhase τ n t₀)) /
            (((iteratedDeriv 2 (modePhase τ n) t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
    rw [← hmain, ← h_int_eq]; dsimp [c_n, d, t₀]; ring
  set Q : ℝ :=
    M₀ * stationaryPhaseError A U (deriv (modePhase τ n) x') (deriv (modePhase τ n) y') +
    M₁ * (A + U * E_end) + M₂ * A * U
  have hU_pos : 0 < U := (sub_pos.mpr hx'y').trans_le hU_len
  have hM₀_term : M₀ * stationaryPhaseError A U (deriv (modePhase τ n) x')
        (deriv (modePhase τ n) y') ≤
      (c * Real.log 2)⁻¹ * H * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end) :=
    mul_le_mul hM₀_le hErr_le (by rw [stationaryPhaseError_def]; positivity) (by positivity)
  have hM₁_term : M₁ * (A + U * E_end) ≤
      (K_y + 1) * H * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end) := by
    calc M₁ * (A + U * E_end) = M₁ * A + M₁ * U * E_end := by ring
      _ = (K_y + 1) * H * (A / U + E_end) := by rw [hM₁_A, hM₁_U]; ring
      _ ≤ (K_y + 1) * H * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end) := by gcongr
  have hE_add : (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end ≤
      ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) * (1 + E_end) := by
    have h1 : 0 ≤ (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ := by positivity
    nlinarith
  have hE_add1 : 1 ≤ 1 + E_end := le_add_of_nonneg_right hE_end_nn
  have hsum_le : C_st * Q ≤ K_sp * H * (1 + E_end) := by
    have h3 : (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H ≤
        (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H * (1 + E_end) :=
      le_mul_of_one_le_right (by positivity) hE_add1
    calc C_st * Q
        ≤ C_st * ((c * Real.log 2)⁻¹ * H * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end) +
            (K_y + 1) * H * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end) +
            (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H) := by
          dsimp [Q]; exact mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add hM₀_term hM₁_term) hM₂_AU) hCst_pos.le
      _ ≤ C_st * ((c * Real.log 2)⁻¹ * H *
              (((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) * (1 + E_end)) +
            (K_y + 1) * H *
              (((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) * (1 + E_end)) +
            (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H * (1 + E_end)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hE_add (by positivity))
            (mul_le_mul_of_nonneg_left hE_add (by positivity))) h3) hCst_pos.le
      _ = C_st * ((c * Real.log 2)⁻¹ * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) +
            (K_y + 1) * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) +
            (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹)) * H * (1 + E_end) := by ring
      _ ≤ K_sp * H * (1 + E_end) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKsp_st hH_pos.le)
            (by positivity : 0 ≤ 1 + E_end)
  have hKsp_pos : 0 < K_sp := lt_of_lt_of_le (by positivity) hKsp_st
  rw [hrew, norm_mul]
  calc ‖(1 / (2 * (π : ℂ))) * (c_n : ℂ)‖ * ‖_‖
      ≤ c_n * (C_st * Q) := mul_le_mul hpref_norm hsp0 (norm_nonneg _) hc_n_nn
    _ ≤ c_n * (K_sp * H * (1 + E_end)) := mul_le_mul_of_nonneg_left hsum_le hc_n_nn
    _ = K_sp * H * (c_n * 1 + c_n * E_end) := by ring
    _ ≤ K_sp * H * (c_n + (Real.log (n : ℝ) / (n : ℝ)) * E_end) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_one _).le
          (mul_le_mul_of_nonneg_right hc_n_le_log hE_end_nn)) (by positivity)

private lemma mode_nonstationary_bound
    {c K_y C_ns K_sp x x' y' τ U A H : ℝ} {n : ℕ}
    (hc0 : 0 < c) (hKy : 1 ≤ K_y) (hη_pos : 0 < 1 / Real.log x)
    (hCns_pos : 0 < C_ns) (hH_pos : 0 < H)
    (hAU_le : A / U ≤ (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹)
    (hns : C_ns * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) ≤ K_sp)
    (hn2 : 2 ≤ n)
    (hsp_ns : ‖∫ t in x'..y', (modeAmp (1 / 2 + 1 / Real.log x) τ t : ℂ) *
          stdExp (modePhase τ n t)‖ ≤
        C_ns * H * stationaryPhaseError A U (deriv (modePhase τ n) x')
          (deriv (modePhase τ n) y')) :
    let η : ℝ := 1 / Real.log x
    let d : ℝ := 1 / 2 + η
    let c_n : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)
    let E_end : ℝ :=
      (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) x'|)⁻¹ +
      (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) y'|)⁻¹
    ‖(1 / (2 * (π : ℂ))) * ((c_n : ℂ) * leftVerticalModeIntegral x' y' d τ n)‖ ≤
      K_sp * H * (c_n + (Real.log (n : ℝ) / (n : ℝ)) * E_end) := by
  intro η d c_n E_end
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := by positivity
  have hc_n_nn : 0 ≤ c_n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hc_n_le_log : c_n ≤ Real.log (n : ℝ) / (n : ℝ) := by
    have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + η) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by linarith : (1 : ℝ) ≤ 1 + η)
    exact div_le_div₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      ArithmeticFunction.vonMangoldt_le_log hn_pos hn_rpow
  have hpref_norm : ‖(1 / (2 * (π : ℂ))) * (c_n : ℂ)‖ ≤ c_n := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc_n_nn]
    exact mul_le_of_le_one_left hc_n_nn
      ((div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three]))
  have h_int_eq : leftVerticalModeIntegral x' y' d τ n =
      ∫ t in x'..y', (modeAmp d τ t : ℂ) * stdExp (modePhase τ n t) := by
    rw [leftVerticalModeIntegral_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [modeAmp_def, modePhase_def]
  have hE_end_nn : 0 ≤ E_end := by positivity
  have hErr_le : stationaryPhaseError A U (deriv (modePhase τ n) x')
        (deriv (modePhase τ n) y') ≤
      (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end := by
    rw [stationaryPhaseError_def]
    dsimp only [E_end]
    linarith
  have hE_add : (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end ≤
      ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) * (1 + E_end) := by
    have h1 : 0 ≤ (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ := by positivity
    nlinarith
  have hKsp_pos : 0 < K_sp := lt_of_lt_of_le (by positivity) hns
  rw [← mul_assoc, norm_mul, h_int_eq]
  calc ‖(1 / (2 * (π : ℂ))) * (c_n : ℂ)‖ *
          ‖∫ t in x'..y', (modeAmp d τ t : ℂ) * stdExp (modePhase τ n t)‖
      ≤ c_n * (C_ns * H * stationaryPhaseError A U (deriv (modePhase τ n) x')
            (deriv (modePhase τ n) y')) := mul_le_mul hpref_norm hsp_ns (norm_nonneg _) hc_n_nn
    _ ≤ c_n * (C_ns * H * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + E_end)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hErr_le (by positivity)) hc_n_nn
    _ ≤ c_n * (C_ns * H * (((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) * (1 + E_end))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_add (by positivity)) hc_n_nn
    _ = c_n * ((C_ns * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1)) * H * (1 + E_end)) := by ring
    _ ≤ c_n * (K_sp * H * (1 + E_end)) := by gcongr
    _ = K_sp * H * (c_n * 1 + c_n * E_end) := by ring
    _ ≤ K_sp * H * (c_n + (Real.log (n : ℝ) / (n : ℝ)) * E_end) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_one _).le
          (mul_le_mul_of_nonneg_right hc_n_le_log hE_end_nn)) (by positivity)

private lemma exists_norm_sum_Mid_sub_primeMainTerm_le
    {c K_y K_τ : ℝ} (hc0 : 0 < c) (hKy : 1 ≤ K_y) (hKτ : 0 < K_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y x' y' τ : ℝ,
      10 ≤ x → x + 2 ≤ y → y ≤ K_y * x →
      x ≤ x' → x' ≤ x + 1 → y ≤ y' → y' ≤ y + 1 →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x → 4 * τ ≤ x ^ 2 →
        ‖(1 / (2 * (π : ℂ))) * ∑ n ∈ Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊)
              ⌊Real.exp (τ / x' + 1)⌋₊,
            (((ArithmeticFunction.vonMangoldt n : ℝ) /
              (n : ℝ) ^ (1 + 1 / Real.log x) : ℝ) : ℂ) *
              leftVerticalModeIntegral x' y' (1 / 2 + 1 / Real.log x) τ n -
          ∑ n ∈ Finset.Icc ⌈Real.exp (τ / y')⌉₊ ⌊Real.exp (τ / x')⌋₊,
            primeMainTermSummand τ n‖ ≤
          C * shiftedZetaZeroErrorBound x y τ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₁ : ℝ := 1 / (2 * π * (K_y + 1) ^ 2)
  let C₂ : ℝ := 1 / (2 * π)
  let C₃ : ℝ := (K_y + 1) / π
  let C₄ : ℝ := 3 * (K_y + 1) ^ 2 / π
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_le_C₂ : c₁ ≤ C₂ := by
    dsimp [c₁, C₂]
    have hsq : (1 : ℝ) ≤ (K_y + 1) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) hsq)
  let B₀ : ℝ := (c * Real.log 2)⁻¹
  let B₁ : ℝ := K_y + 1
  obtain ⟨C_st, hCst_pos, hCst⟩ :=
    exists_norm_integral_stdExp_sub_mainTerm_le hc₁_pos hc₁_le_C₂
      (by positivity : 0 ≤ C₃) (by positivity : 0 ≤ C₄)
  obtain ⟨C_ns, hCns_pos, hCns⟩ :=
    exists_stationary_phase_bound_of_deriv_ne_zero hc₁_pos
      (by dsimp [B₀]; positivity : 0 ≤ B₀) (by dsimp [B₁]; linarith : 0 ≤ B₁)
  obtain ⟨C_L, hCL_pos, hCL⟩ := exists_tsum_vonMangoldt_one_add_le
  obtain ⟨C_mid, hCmid_pos, hCmid⟩ := sum_Mid_log_div_mul_E_le hc0 hKy hKτ
  let K_sp : ℝ := max (C_st * ((c * Real.log 2)⁻¹ * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) +
      (K_y + 1) * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1) +
      (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹)))
    (C_ns * ((K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ + 1))
  have hKsp_pos : 0 < K_sp := lt_max_of_lt_right (mul_pos hCns_pos (by positivity))
  let C_tot : ℝ := K_sp * (C_L * Real.exp K_τ * (c * Real.log 2)⁻¹ +
    2 * Real.exp K_τ * C_mid * (K_τ + 1 + Real.exp K_τ))
  refine ⟨C_tot, by dsimp [C_tot]; positivity,
    fun x y x' y' τ hx hxy2 hyK hxx' hx'1 hyy' hy'1 hτc hτK h4τ ↦ ?_⟩
  have ⟨hx0, hy0, hx'0, hy'0, hx'y'⟩ : 0 < x ∧ 0 < y ∧ 0 < x' ∧ 0 < y' ∧ x' < y' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτc
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he10 : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (he10.trans hx)
    rwa [Real.log_exp] at this
  set η : ℝ := 1 / Real.log x
  set d : ℝ := 1 / 2 + η
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le1 : η ≤ 1 := by dsimp [η]; exact div_le_one_of_le₀ hlogx_ge1 hlogx_pos.le
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_le1 : d ≤ 1 := by
    have hlog10 : 2 ≤ Real.log x := by
      have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : (2 : ℝ) ≤ Real.log 10 := (Real.le_log_iff_exp_le (by norm_num)).mpr
        (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])
      exact h1.trans (Real.log_le_log (by norm_num) hx)
    have hη_half : η ≤ 1 / 2 := by dsimp [η]; exact one_div_le_one_div_of_le two_pos hlog10
    dsimp [d]; linarith
  set Mid : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊) ⌊Real.exp (τ / x' + 1)⌋₊
  set S' : Finset ℕ := Finset.Icc ⌈Real.exp (τ / y')⌉₊ ⌊Real.exp (τ / x')⌋₊
  have hS'_sub_Mid : S' ⊆ Mid := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    have h1_lt : 1 < Real.exp (τ / y') := Real.one_lt_exp_iff.mpr (div_pos hτ0 hy'0)
    have hn2 : 2 ≤ n := by
      by_contra hlt; push Not at hlt
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith [(Nat.le_ceil _).trans (Nat.cast_le.mpr hn.1)]
    have hlo : ⌈Real.exp (τ / y' - 1)⌉₊ ≤ n :=
      (Nat.ceil_mono (Real.exp_le_exp.mpr (by linarith))).trans hn.1
    have hhi : n ≤ ⌊Real.exp (τ / x' + 1)⌋₊ :=
      hn.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
    exact ⟨max_le hn2 hlo, hhi⟩
  let U : ℝ := (K_y + 1) * x
  let A : ℝ := x ^ 2 / τ
  let M₀ : ℝ := Real.exp K_τ * Real.exp (τ / (2 * x))
  let M₁ : ℝ := (τ / x ^ 2) * M₀
  let M₂ : ℝ := (τ ^ 2 / x ^ 4 + 2 * τ / x ^ 3) * M₀
  let H : ℝ := M₀ * (τ / x)
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hy'_ub : y' ≤ U := by dsimp [U]; nlinarith
  have hU_len : y' - x' ≤ U := by linarith
  have hτx_ge : c * Real.log 2 ≤ τ / x := (le_div_iff₀ hx0).mpr (by linarith)
  have hM₀_le : M₀ ≤ (c * Real.log 2)⁻¹ * H := by
    have h1 : 1 ≤ (c * Real.log 2)⁻¹ * (τ / x) := by
      have := mul_le_mul_of_nonneg_left hτx_ge (inv_pos.mpr (mul_pos hc0 hlog2_pos)).le
      rwa [inv_mul_cancel₀ (mul_pos hc0 hlog2_pos).ne'] at this
    calc M₀ = M₀ * 1 := (mul_one _).symm
      _ ≤ M₀ * ((c * Real.log 2)⁻¹ * (τ / x)) := mul_le_mul_of_nonneg_left h1 hM₀_pos.le
      _ = (c * Real.log 2)⁻¹ * H := by dsimp [H]; ring
  have hAU_le : A / U ≤ (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ := by
    have hdiv : x / τ ≤ (c * Real.log 2)⁻¹ := by
      calc x / τ = (τ / x)⁻¹ := by field_simp [hx0.ne', hτ0.ne']
        _ ≤ (c * Real.log 2)⁻¹ := inv_anti₀ (mul_pos hc0 hlog2_pos) hτx_ge
    calc A / U = (K_y + 1)⁻¹ * (x / τ) := by
          dsimp [A, U]; field_simp [hx0.ne', hτ0.ne', (by linarith : K_y + 1 ≠ 0)]
      _ ≤ (K_y + 1)⁻¹ * (c * Real.log 2)⁻¹ := mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hM₁_A : M₁ * A = (K_y + 1) * H * (A / U) := by
    dsimp [M₁, H, A, U]; field_simp [hx0.ne', hτ0.ne', (by linarith : K_y + 1 ≠ 0)]
  have hM₁_U : M₁ * U = (K_y + 1) * H := by
    dsimp [M₁, H, U]; field_simp [hx0.ne', (by linarith : K_y + 1 ≠ 0)]
  have hM₂_AU : M₂ * A * U ≤ (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H := by
    have h1 : 1 ≤ (c * Real.log 2)⁻¹ * (τ / x) := by
      have := mul_le_mul_of_nonneg_left hτx_ge (inv_pos.mpr (mul_pos hc0 hlog2_pos)).le
      rwa [inv_mul_cancel₀ (mul_pos hc0 hlog2_pos).ne'] at this
    calc M₂ * A * U = (K_y + 1) * M₀ * (τ / x + 2) := by
          dsimp [M₂, A, U]; field_simp [hx0.ne', hτ0.ne']
      _ ≤ (K_y + 1) * M₀ * (τ / x + 2 * ((c * Real.log 2)⁻¹ * (τ / x))) := by gcongr; linarith
      _ = (K_y + 1) * (1 + 2 * (c * Real.log 2)⁻¹) * H := by dsimp [H]; ring
  have hamp_bd : ∀ t ∈ Set.Icc x' y', |modeAmp d τ t| ≤ M₀ := fun t ht ↦ by
    rw [modeAmp_def, abs_of_pos (Real.exp_pos _), ← modeAmp_def]
    exact modeAmp_le_M0 hx (hxx'.trans ht.1) hτ0.le hτK
  have hamp1_bd : ∀ t ∈ Set.Icc x' y', |deriv (modeAmp d τ) t| ≤ M₁ := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    rw [deriv_modeAmp_eq ht_pos d τ, abs_mul, abs_neg,
      abs_of_pos (div_pos (mul_pos hd_pos hτ0) (sq_pos_of_pos ht_pos)),
      modeAmp_def, abs_of_pos (Real.exp_pos _), ← modeAmp_def]
    have hd_num : d * τ / t ^ 2 ≤ τ / x ^ 2 := by
      have h1 : d * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hd_le1 hτ0.le
      exact div_le_div₀ hτ0.le (by linarith) (sq_pos_of_pos hx0)
        (pow_le_pow_left₀ hx0.le (hxx'.trans ht.1) 2)
    have h_amp_nn : 0 ≤ modeAmp d τ t := by rw [modeAmp_def]; exact (Real.exp_pos _).le
    exact mul_le_mul hd_num (modeAmp_le_M0 hx (hxx'.trans ht.1) hτ0.le hτK)
      h_amp_nn (by positivity)
  have hamp2_bd : ∀ t ∈ Set.Icc x' y', |iteratedDeriv 2 (modeAmp d τ) t| ≤ M₂ := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    rw [iteratedDeriv_two_modeAmp_eq ht_pos d τ, abs_mul, abs_of_pos (by positivity),
      modeAmp_def, abs_of_pos (Real.exp_pos _), ← modeAmp_def]
    have hpow1 : (d * τ) ^ 2 / t ^ 4 ≤ τ ^ 2 / x ^ 4 :=
      div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hτ0.le hd_le1) 2)
        (pow_pos hx0 4) (pow_le_pow_left₀ hx0.le (hxx'.trans ht.1) 4)
    have hpow2 : 2 * (d * τ) / t ^ 3 ≤ 2 * τ / x ^ 3 :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hτ0.le hd_le1) zero_le_two)
        (pow_pos hx0 3) (pow_le_pow_left₀ hx0.le (hxx'.trans ht.1) 3)
    have h_amp_nn : 0 ≤ modeAmp d τ t := by rw [modeAmp_def]; exact (Real.exp_pos _).le
    exact mul_le_mul (add_le_add hpow1 hpow2)
      (modeAmp_le_M0 hx (hxx'.trans ht.1) hτ0.le hτK) h_amp_nn (by positivity)
  have hIoi_sub : Set.Icc x' y' ⊆ Set.Ioi 0 := fun _ ht ↦ lt_of_lt_of_le hx'0 ht.1
  have hamp_cd : ContDiffOn ℝ 2 (modeAmp d τ) (Set.Ioi 0) := contDiffOn_modeAmp d τ
  have hsplit_sum :
      (1 / (2 * (π : ℂ))) * ∑ n ∈ Mid,
          (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
            leftVerticalModeIntegral x' y' d τ n -
        ∑ n ∈ S', primeMainTermSummand τ n =
      ∑ n ∈ Mid,
        ((1 / (2 * (π : ℂ))) *
            ((((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
              leftVerticalModeIntegral x' y' d τ n) -
          if n ∈ S' then primeMainTermSummand τ n else 0) := by
    rw [Finset.mul_sum]
    have hS'_ite : ∑ n ∈ Mid, (if n ∈ S' then primeMainTermSummand τ n else 0) =
        ∑ n ∈ S', primeMainTermSummand τ n := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS'_sub_Mid]
    rw [← hS'_ite, ← Finset.sum_sub_distrib]
  have hpt_mid : ∀ n ∈ Mid,
      ‖(1 / (2 * (π : ℂ))) *
          ((((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
            leftVerticalModeIntegral x' y' d τ n) -
        if n ∈ S' then primeMainTermSummand τ n else 0‖ ≤
      K_sp * H * (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) +
        (Real.log (n : ℝ) / (n : ℝ)) *
          ((max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) x'|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) y'|)⁻¹)) := by
    intro n hn_mid
    have hn2 : 2 ≤ n := (le_max_left _ _).trans (Finset.mem_Icc.mp hn_mid).1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hph_cd : ContDiffOn ℝ 4 (modePhase τ n) (Set.Ioi 0) := contDiffOn_modePhase τ n
    have hcurv_lo : ∀ t ∈ Set.Icc x' y', c₁ * A⁻¹ ≤ iteratedDeriv 2 (modePhase τ n) t :=
      fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [iteratedDeriv_two_modePhase_eq ht_pos τ n]
        have ht_sq : t ^ 2 ≤ ((K_y + 1) * x) ^ 2 :=
          pow_le_pow_left₀ ht_pos.le (ht.2.trans hy'_ub) 2
        calc c₁ * A⁻¹ = τ / (2 * π * ((K_y + 1) * x) ^ 2) := by
              dsimp [c₁, A]; field_simp [hx0.ne', Real.pi_pos.ne', hτ0.ne']
          _ ≤ τ / (2 * π * t ^ 2) :=
              div_le_div_of_nonneg_left hτ0.le (by positivity)
                (mul_le_mul_of_nonneg_left ht_sq (by positivity))
    have hcurv_hi : ∀ t ∈ Set.Icc x' y', iteratedDeriv 2 (modePhase τ n) t ≤ C₂ * A⁻¹ :=
      fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [iteratedDeriv_two_modePhase_eq ht_pos τ n]
        have hx_sq : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx0.le (hxx'.trans ht.1) 2
        calc τ / (2 * π * t ^ 2) ≤ τ / (2 * π * x ^ 2) :=
              div_le_div_of_nonneg_left hτ0.le (by positivity)
                (mul_le_mul_of_nonneg_left hx_sq (by positivity))
          _ = C₂ * A⁻¹ := by dsimp [C₂, A]; field_simp [hx0.ne', Real.pi_pos.ne', hτ0.ne']
    have hcurv_abs_lo : ∀ t ∈ Set.Icc x' y',
        c₁ * A⁻¹ ≤ |iteratedDeriv 2 (modePhase τ n) t| := fun t ht ↦
      (hcurv_lo t ht).trans (le_abs_self _)
    have hph3 : ∀ t ∈ Set.Icc x' y', |iteratedDeriv 3 (modePhase τ n) t| ≤ C₃ * (U * A)⁻¹ :=
      fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [iteratedDeriv_three_modePhase_eq ht_pos τ n, abs_neg, abs_of_pos (by positivity)]
        have hx_cb : x ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hx0.le (hxx'.trans ht.1) 3
        calc τ / (π * t ^ 3) ≤ τ / (π * x ^ 3) :=
              div_le_div_of_nonneg_left hτ0.le (by positivity)
                (mul_le_mul_of_nonneg_left hx_cb Real.pi_pos.le)
          _ = C₃ * (U * A)⁻¹ := by
              dsimp [C₃, U, A]; field_simp [hx0.ne', Real.pi_pos.ne', hτ0.ne']
    have hph4 : ∀ t ∈ Set.Icc x' y', |iteratedDeriv 4 (modePhase τ n) t| ≤ C₄ * (U ^ 2 * A)⁻¹ :=
      fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [iteratedDeriv_four_modePhase_eq ht_pos τ n, abs_of_pos (by positivity)]
        have hx_q : x ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hx0.le (hxx'.trans ht.1) 4
        calc 3 * τ / (π * t ^ 4) ≤ 3 * τ / (π * x ^ 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hx_q Real.pi_pos.le)
          _ = C₄ * (U ^ 2 * A)⁻¹ := by
              dsimp [C₄, U, A]; field_simp [hx0.ne', Real.pi_pos.ne', hτ0.ne']
    by_cases hn_S' : n ∈ S'
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hn_S').elim)]
      exact mode_stationary_bound hc0 hKy hx0 hx'0 hy'0 hx'y' hτ0 hη_pos hCst_pos hU_len hA_pos
        hH_pos hM₀_le hAU_le hM₁_A hM₁_U hM₂_AU (le_max_left _ _) hn2 hn_S'
        (fun hmem hf0 ↦ hCst hx'y' hU_len hA_pos isOpen_Ioi hIoi_sub hph_cd hamp_cd hmem hf0
          hcurv_lo hcurv_hi hph3 hph4 hamp_bd hamp1_bd hamp2_bd)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hn_S' h).elim), sub_zero]
      have hne : ∀ t ∈ Set.Icc x' y', deriv (modePhase τ n) t ≠ 0 := by
        intro t ht h0
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [deriv_modePhase_eq ht_pos τ n] at h0
        have hlog_eq : Real.log (n : ℝ) = τ / t := by
          have : Real.log (n : ℝ) - τ / t = 0 := by
            exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)
          linarith
        have hlog_lo : τ / y' ≤ Real.log (n : ℝ) := by
          rw [hlog_eq]; exact div_le_div_of_nonneg_left hτ0.le ht_pos ht.2
        have hlog_hi : Real.log (n : ℝ) ≤ τ / x' := by
          rw [hlog_eq]; exact div_le_div_of_nonneg_left hτ0.le hx'0 ht.1
        have hna : Real.exp (τ / y') ≤ (n : ℝ) := by
          have := Real.exp_le_exp.mpr hlog_lo; rwa [Real.exp_log hn_pos] at this
        have hnb : (n : ℝ) ≤ Real.exp (τ / x') := by
          have := Real.exp_le_exp.mpr hlog_hi; rwa [Real.exp_log hn_pos] at this
        exact hn_S' (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hna, Nat.le_floor hnb⟩)
      have hφ_bd : ∀ t ∈ Set.Icc x' y', |modeAmp d τ t| ≤ B₀ * H := fun t ht ↦
        (hamp_bd t ht).trans (by dsimp [B₀]; exact hM₀_le)
      have hφ1_bd : ∀ t ∈ Set.Icc x' y', |deriv (modeAmp d τ) t| ≤ B₁ * H * U⁻¹ := fun t ht ↦
        (hamp1_bd t ht).trans_eq (by
          dsimp [B₁, M₁, H, U]; field_simp [hx0.ne', (by linarith : K_y + 1 ≠ 0)])
      have hns := hCns hx'y' hU_len hA_pos hH_pos.le isOpen_Ioi hIoi_sub
        (hph_cd.of_le (by norm_num)) (hamp_cd.of_le (by norm_num)) hcurv_abs_lo hφ_bd hφ1_bd hne
      exact mode_nonstationary_bound hc0 hKy hη_pos hCns_pos hH_pos
        hAU_le (le_max_right _ _) hn2 hns
  have hA_inv : A ^ (-(1 / 2 : ℝ)) = τ ^ (1 / 2 : ℝ) / x := by
    dsimp [A]
    rw [Real.rpow_neg (by positivity), Real.div_rpow (sq_nonneg x) hτ0.le, inv_div,
      ← Real.rpow_natCast x 2, Nat.cast_ofNat, ← Real.rpow_mul hx0.le]
    norm_num
  have hsum_cη : ∑ n ∈ Mid, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) ≤
      C_L * Real.log x := by
    have hsumm := summable_vonMangoldt_div_rpow (by linarith : 1 < 1 + η)
    calc ∑ n ∈ Mid, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η))
        ≤ ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) :=
          hsumm.sum_le_tsum Mid fun _ _ ↦
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ ≤ C_L / η := hCL η hη_pos hη_le1
      _ = C_L * Real.log x := by dsimp [η]; field_simp [hlogx_pos.ne']
  have hEnd_sum_bd : ∀ t_end : ℝ, x ≤ t_end → t_end ≤ (K_y + 1) * x →
      Real.exp (-(τ / t_end)) ≤ Real.exp K_τ * Real.exp (-(τ / y)) →
      H * ∑ n ∈ Mid, (Real.log (n : ℝ) / (n : ℝ)) *
          (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) t_end|)⁻¹ ≤
        Real.exp K_τ * C_mid * (K_τ + 1 + Real.exp K_τ) * shiftedZetaZeroErrorBound x y τ := by
    intro t_end hxt htK hexp_t
    have ht_pos : 0 < t_end := by linarith
    have hcongr : ∑ n ∈ Mid, (Real.log (n : ℝ) / (n : ℝ)) *
          (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) t_end|)⁻¹ =
        ∑ n ∈ Mid, (Real.log (n : ℝ) / (n : ℝ)) *
          (max (τ ^ (1 / 2 : ℝ) / x) (|Real.log (n : ℝ) - τ / t_end| / (2 * π)))⁻¹ := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hA_inv, deriv_modePhase_eq ht_pos τ n, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
    have hsm := hCmid x y x' y' t_end τ hx (by linarith) hyK hxx' hx'1 hyy' hy'1 hxt htK hτc
      hτK h4τ
    rw [hcongr]
    have h1 : H * (τ / x) ^ 2 ≤ Real.exp K_τ * K_τ * shiftedZetaZeroErrorBound x y τ := by
      calc H * (τ / x) ^ 2 = Real.exp K_τ * (Real.exp (τ / (2 * x)) * (τ / x) ^ 3) := by
            dsimp [H, M₀]; ring
        _ ≤ Real.exp K_τ * (K_τ * shiftedZetaZeroErrorBound x y τ) :=
            mul_le_mul_of_nonneg_left
              (exp_half_mul_tau_div_cube_le_errorBound (y := y) hKτ (by linarith) hτ0.le hτK)
              (Real.exp_pos _).le
        _ = Real.exp K_τ * K_τ * shiftedZetaZeroErrorBound x y τ := by ring
    have h2 : H * ((τ / x) * Real.log x) ≤ Real.exp K_τ * shiftedZetaZeroErrorBound x y τ := by
      calc H * ((τ / x) * Real.log x) =
            Real.exp K_τ * (Real.exp (τ / (2 * x)) * ((τ / x) ^ 2 * Real.log x)) := by
            dsimp [H, M₀]; ring
        _ ≤ Real.exp K_τ * shiftedZetaZeroErrorBound x y τ :=
            mul_le_mul_of_nonneg_left
              (exp_half_mul_tau_div_sq_mul_log_le_errorBound (y := y) (by linarith) hτ0.le)
              (Real.exp_pos _).le
    have h3 : H * (τ ^ (1 / 2 : ℝ) * Real.exp (-(τ / t_end))) ≤
        Real.exp K_τ * Real.exp K_τ * shiftedZetaZeroErrorBound x y τ := by
      have hsub_le : Real.exp (τ / (2 * x)) * Real.exp (-(τ / t_end)) ≤
          Real.exp K_τ * Real.exp (τ / (2 * x) - τ / y) := by
        rw [sub_eq_add_neg, Real.exp_add]
        calc Real.exp (τ / (2 * x)) * Real.exp (-(τ / t_end))
            ≤ Real.exp (τ / (2 * x)) * (Real.exp K_τ * Real.exp (-(τ / y))) :=
              mul_le_mul_of_nonneg_left hexp_t (Real.exp_pos _).le
          _ = Real.exp K_τ * (Real.exp (τ / (2 * x)) * Real.exp (-(τ / y))) := by ring
      calc H * (τ ^ (1 / 2 : ℝ) * Real.exp (-(τ / t_end)))
          = Real.exp K_τ * (τ ^ (1 / 2 : ℝ) * (Real.exp (τ / (2 * x)) * Real.exp (-(τ / t_end))) *
              (τ / x)) := by dsimp [H, M₀]; ring
        _ ≤ Real.exp K_τ * (τ ^ (1 / 2 : ℝ) *
              (Real.exp K_τ * Real.exp (τ / (2 * x) - τ / y)) * (τ / x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsub_le (by positivity)) (by positivity)) (by positivity)
        _ = Real.exp K_τ * Real.exp K_τ *
              (τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x)) := by ring
        _ ≤ Real.exp K_τ * Real.exp K_τ * shiftedZetaZeroErrorBound x y τ :=
            mul_le_mul_of_nonneg_left
              (tau_sqrt_mul_exp_half_sub_le_errorBound (by linarith) hτ0.le) (by positivity)
    calc H * ∑ n ∈ Mid, _
        ≤ H * (C_mid * ((τ / x) ^ 2 + (τ / x) * Real.log x +
            τ ^ (1 / 2 : ℝ) * Real.exp (-(τ / t_end)))) :=
          mul_le_mul_of_nonneg_left hsm hH_pos.le
      _ = C_mid * (H * (τ / x) ^ 2 + H * ((τ / x) * Real.log x) +
            H * (τ ^ (1 / 2 : ℝ) * Real.exp (-(τ / t_end)))) := by ring
      _ ≤ C_mid * (Real.exp K_τ * K_τ * shiftedZetaZeroErrorBound x y τ +
            Real.exp K_τ * shiftedZetaZeroErrorBound x y τ +
            Real.exp K_τ * Real.exp K_τ * shiftedZetaZeroErrorBound x y τ) := by gcongr
      _ = Real.exp K_τ * C_mid * (K_τ + 1 + Real.exp K_τ) * shiftedZetaZeroErrorBound x y τ := by
          ring
  have hexp_x' : Real.exp (-(τ / x')) ≤ Real.exp K_τ * Real.exp (-(τ / y)) := by
    have hxy'1 : x' ≤ y := by linarith
    have hle : -(τ / x') ≤ -(τ / y) := by
      have := div_le_div_of_nonneg_left hτ0.le hx'0 hxy'1; linarith
    exact (Real.exp_le_exp.mpr hle).trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_exp hKτ.le))
  have hexp_y' : Real.exp (-(τ / y')) ≤ Real.exp K_τ * Real.exp (-(τ / y)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
    have hgap : τ / y - τ / y' ≤ K_τ := by
      have heq : τ / y - τ / y' = τ * (y' - y) / (y * y') := by field_simp [hy0.ne', hy'0.ne']
      rw [heq, div_le_iff₀ (mul_pos hy0 hy'0)]
      calc τ * (y' - y) ≤ (K_τ * x * Real.log x) * 1 :=
            mul_le_mul hτK (by linarith) (by linarith) (by positivity)
        _ ≤ K_τ * x * x := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hlog_le_x (by positivity)
        _ ≤ K_τ * (y * y') := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hx0.le hy0.le)
              hKτ.le
    linarith
  have hEnd_x' := hEnd_sum_bd x' hxx' (by linarith) hexp_x'
  have hEnd_y' := hEnd_sum_bd y' (by linarith) hy'_ub hexp_y'
  have hH_cη : H * ∑ n ∈ Mid, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) ≤
      C_L * Real.exp K_τ * (c * Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by
    calc H * ∑ n ∈ Mid, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η))
        ≤ H * (C_L * Real.log x) := mul_le_mul_of_nonneg_left hsum_cη hH_pos.le
      _ = C_L * Real.exp K_τ * (Real.exp (τ / (2 * x)) * ((τ / x) * Real.log x)) := by
          dsimp [H, M₀]; ring
      _ ≤ C_L * Real.exp K_τ * ((c * Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ) :=
          mul_le_mul_of_nonneg_left
            (exp_half_mul_tau_div_mul_log_le_errorBound hc0 (by linarith) hτc) (by positivity)
      _ = C_L * Real.exp K_τ * (c * Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ := by ring
  rw [hsplit_sum]
  calc ‖∑ n ∈ Mid, _‖ ≤ ∑ n ∈ Mid, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Mid, K_sp * H * (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) +
          (Real.log (n : ℝ) / (n : ℝ)) *
            ((max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) x'|)⁻¹ +
              (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) y'|)⁻¹)) :=
        Finset.sum_le_sum hpt_mid
    _ = K_sp * (H * ∑ n ∈ Mid, ((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η)) +
          H * ∑ n ∈ Mid, (Real.log (n : ℝ) / (n : ℝ)) *
            (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) x'|)⁻¹ +
          H * ∑ n ∈ Mid, (Real.log (n : ℝ) / (n : ℝ)) *
            (max (A ^ (-(1 / 2 : ℝ))) |deriv (modePhase τ n) y'|)⁻¹) := by
        simp only [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ K_sp * (C_L * Real.exp K_τ * (c * Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ +
          Real.exp K_τ * C_mid * (K_τ + 1 + Real.exp K_τ) * shiftedZetaZeroErrorBound x y τ +
          Real.exp K_τ * C_mid * (K_τ + 1 + Real.exp K_τ) * shiftedZetaZeroErrorBound x y τ) := by
        gcongr
    _ = C_tot * shiftedZetaZeroErrorBound x y τ := by dsimp [C_tot]; ring

private lemma norm_sum_S'_sub_S_le
    {c K_τ x y x' y' τ : ℝ} (hc0 : 0 < c) (hKτ : 0 < K_τ)
    (hx : 10 ≤ x) (hxy2 : x + 2 ≤ y) (hxx' : x ≤ x') (hx'1 : x' ≤ x + 1)
    (hyy' : y ≤ y') (hy'1 : y' ≤ y + 1)
    (hτc : c * x * Real.log 2 ≤ τ) (hτK : τ ≤ K_τ * x * Real.log x) :
    ‖∑ n ∈ Finset.Icc ⌈Real.exp (τ / y')⌉₊ ⌊Real.exp (τ / x')⌋₊, primeMainTermSummand τ n -
        shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
      4 * ((Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ)) / Real.log 2 +
        Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)) *
        shiftedZetaZeroErrorBound x y τ := by
  have ⟨hx0, hx'0, hy0, hy'0, hxy, hx'y⟩ :
      0 < x ∧ 0 < x' ∧ 0 < y ∧ 0 < y' ∧ x ≤ y ∧ x' ≤ y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτc
  have h1 : ⌈Real.exp (τ / y')⌉₊ ≤ ⌈Real.exp (τ / y)⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ0 hy0 hyy'))
  have h2 : ⌈Real.exp (τ / y)⌉₊ ≤ ⌈Real.exp (τ / x')⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ0 hx'0 hx'y))
  have h3 : ⌊Real.exp (τ / y)⌋₊ ≤ ⌊Real.exp (τ / x')⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ0 hx'0 hx'y))
  have h4 : ⌊Real.exp (τ / x')⌋₊ ≤ ⌊Real.exp (τ / x)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ0 hx0 hxx'))
  have h5 : ⌈Real.exp (τ / y)⌉₊ ≤ ⌊Real.exp (τ / y)⌋₊ + 1 := by
    refine Nat.ceil_le.mpr ?_; push_cast; exact (Nat.lt_floor_add_one _).le
  have h6 : ⌈Real.exp (τ / x')⌉₊ ≤ ⌊Real.exp (τ / x')⌋₊ + 1 := by
    refine Nat.ceil_le.mpr ?_; push_cast; exact (Nat.lt_floor_add_one _).le
  rw [shiftedZetaZeroPrimeMainTerm_eq_sum, sum_Icc_sub_Icc h1 h2 h3 h4 h5 h6]
  have hb1 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy (by linarith) hyy' hy'1
    (by linarith) hτc hτK
  have hb2 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy (a := y) (b := y)
    (by linarith) le_rfl (by linarith) (by linarith) hτc hτK
  have hb3 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy le_rfl hxx' (by linarith)
    (by linarith) hτc hτK
  have hb4 := norm_sum_primeMainTermSummand_Icc_le hc0 hKτ hx hxy (a := x') (b := x')
    hxx' le_rfl (by linarith) (by linarith) hτc hτK
  calc ‖(_ - _) - (_ - _)‖ ≤ ‖_ - _‖ + ‖_ - _‖ := norm_sub_le _ _
    _ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ 4 * ((Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ)) / Real.log 2 +
          Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹)) *
          shiftedZetaZeroErrorBound x y τ := by linarith

/-! ### 4. Main Unconditional Asymptotics (Theorem 2) -/

/-- Second part of Theorem 2 (`arXiv:2505.14228v1`, Section 1
lines 135–149 and Section 3 lines 353–406): for fixed `c > 0`, `K_y ≥ 1`, and `K_τ > 0`,
uniformly on `2 ≤ x ≤ y ≤ K_y * x` and `c * x * log 2 ≤ τ ≤ K_τ * x * log x`,
`‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤`
`C * shiftedZetaZeroErrorBound x y τ`. -/
theorem exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le
    {c K_y K_τ : ℝ} (hc0 : 0 < c) (hKy : 1 ≤ K_y) (hKτ : 0 < K_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y τ : ℝ,
      2 ≤ x → x ≤ y → y ≤ K_y * x →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x →
        ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
          C * shiftedZetaZeroErrorBound x y τ := by
  let X₀ : ℝ := max 10 ((8 * K_τ) ^ 2)
  have hX₀_10 : 10 ≤ X₀ := le_max_left _ _
  have hX₀_2 : 2 ≤ X₀ := by linarith
  obtain ⟨C_cmp, hCcmp_pos, hCcmp⟩ :=
    exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le_compact (c := c) hKy hKτ hX₀_2
  obtain ⟨C_shr, hCshr_pos, hCshr⟩ :=
    exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le_short hc0 hKy hKτ
  obtain ⟨C_dec, hCdec_pos, hCdec⟩ := exists_good_ordinates_shiftedZetaZeroSum_decomp hKy K_τ
  obtain ⟨C_int, hCint_pos, hCint⟩ := norm_zetaZeroOrdIntervalIntegral_le_high_freq hc0 hKy
  obtain ⟨C_tail, hCtail_pos, hCtail⟩ := exists_norm_modeTail_le K_τ
  obtain ⟨C_mid, hCmid_pos, hCmid⟩ := exists_norm_sum_Mid_sub_primeMainTerm_le hc0 hKy hKτ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_diff : ℝ := 4 * ((Real.exp (K_τ / 2) / (c * Real.log 2) ^ (1 / 2 : ℝ)) / Real.log 2 +
    Real.exp (K_τ / 2) * (1 + (c * Real.log 2)⁻¹))
  let C_main : ℝ := C_dec * ((Real.log 2)⁻¹ + (c * Real.log 2)⁻¹) +
    C_int / Real.log 2 + C_tail / Real.log 2 + C_mid + C_diff
  refine ⟨max (max C_cmp C_shr) C_main + 1, by dsimp [C_main, C_diff]; positivity,
    fun x y τ hx hxy hyK hτc hτK ↦ ?_⟩
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτc
  have herr_nn : 0 ≤ shiftedZetaZeroErrorBound x y τ :=
    shiftedZetaZeroErrorBound_nonneg (by linarith) hτ0.le
  by_cases hxX₀ : x < X₀
  · calc ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖
        ≤ C_cmp * shiftedZetaZeroErrorBound x y τ :=
          hCcmp x y τ hx hxX₀.le hxy hyK hτc hτK hτ0
      _ ≤ (max (max C_cmp C_shr) C_main + 1) * shiftedZetaZeroErrorBound x y τ := by
          gcongr; linarith [le_max_left C_cmp C_shr, le_max_left (max C_cmp C_shr) C_main]
  · push Not at hxX₀
    have hx10 : 10 ≤ x := hX₀_10.trans hxX₀
    by_cases hy2 : y < x + 2
    · calc ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖
          ≤ C_shr * shiftedZetaZeroErrorBound x y τ :=
            hCshr x y τ hx10 hxy hyK hy2 hτc hτK
        _ ≤ (max (max C_cmp C_shr) C_main + 1) * shiftedZetaZeroErrorBound x y τ := by
            gcongr; linarith [le_max_right C_cmp C_shr, le_max_left (max C_cmp C_shr) C_main]
    · push Not at hy2
      have h4τ : 4 * τ ≤ x ^ 2 :=
        four_tau_le_sq_of_ge hKτ ((le_max_right 10 _).trans hxX₀) hτK
      obtain ⟨x', y', hxx', hx'1, hyy', hy'1, hx'y', hdec⟩ :=
        hCdec x y τ hx10 (by linarith) hyK hτ0.le hτK h4τ
      set η : ℝ := 1 / Real.log x
      set d : ℝ := 1 / 2 + η
      set Mid : Finset ℕ := Finset.Icc (max 2 ⌈Real.exp (τ / y' - 1)⌉₊) ⌊Real.exp (τ / x' + 1)⌋₊
      set S' : Finset ℕ := Finset.Icc ⌈Real.exp (τ / y')⌉₊ ⌊Real.exp (τ / x')⌋₊
      let f_mode : ℕ → ℂ := fun n ↦
        (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (1 + η) : ℝ) : ℂ) *
          leftVerticalModeIntegral x' y' d τ n
      have hsumm_mode : Summable f_mode := summable_mode_terms hx10 hxx' hx'y' hτ0.le
      have hsplit_fun : f_mode = fun n ↦
          (if n ∈ Mid then f_mode n else 0) + (if n ∈ Mid then 0 else f_mode n) := by
        ext n; split_ifs <;> ring
      have hsumm_in : Summable (fun n : ℕ ↦ if n ∈ Mid then f_mode n else 0) :=
        summable_of_ne_finset_zero (s := Mid) fun n hn ↦ by simp [hn]
      have hsumm_out : Summable (fun n : ℕ ↦ if n ∈ Mid then 0 else f_mode n) :=
        Summable.of_norm_bounded hsumm_mode.norm fun n ↦ by
          split_ifs
          · rw [norm_zero]; exact norm_nonneg _
          · exact le_rfl
      have htsum_split : (∑' n : ℕ, f_mode n) =
          ∑ n ∈ Mid, f_mode n + ∑' n : ℕ, (if n ∈ Mid then 0 else f_mode n) := by
        conv_lhs => rw [hsplit_fun]
        rw [hsumm_in.tsum_add hsumm_out, tsum_eq_sum (s := Mid) fun n hn ↦
          ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
        congr 1; exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ (h hn).elim
      let S_mode : ℂ := (1 / (2 * (π : ℂ))) * ∑' n : ℕ, f_mode n
      let S_mid : ℂ := (1 / (2 * (π : ℂ))) * ∑ n ∈ Mid, f_mode n
      let S_tail : ℂ := (1 / (2 * (π : ℂ))) * ∑' n : ℕ, (if n ∈ Mid then 0 else f_mode n)
      have hS_mode_eq : S_mode = S_mid + S_tail := by
        dsimp [S_mode, S_mid, S_tail]; rw [htsum_split]; ring
      have hdec_bd : ‖shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)‖ ≤
          C_dec * ((Real.log 2)⁻¹ + (c * Real.log 2)⁻¹) * shiftedZetaZeroErrorBound x y τ := by
        have hadd := add_le_add
          (exp_half_mul_log_sq_le_errorBound (y := y) (τ := τ) hx hτ0.le)
          (exp_half_mul_tau_div_mul_log_le_errorBound (y := y) hc0 hx hτc)
        have h1 : Real.exp (τ / (2 * x)) * (Real.log x) ^ 2 +
              Real.exp (τ / (2 * x)) * ((τ / x) * Real.log x) ≤
            ((Real.log 2)⁻¹ + (c * Real.log 2)⁻¹) * shiftedZetaZeroErrorBound x y τ := by
          have hlog2_le1 : (1 : ℝ) ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2_pos).mpr log_two_lt_one.le
          have := mul_le_mul_of_nonneg_right hlog2_le1 herr_nn
          linarith
        calc ‖shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)‖
            ≤ C_dec * Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) * Real.log x) := hdec
          _ = C_dec * (Real.exp (τ / (2 * x)) * (Real.log x) ^ 2 +
                Real.exp (τ / (2 * x)) * ((τ / x) * Real.log x)) := by ring
          _ ≤ C_dec * (((Real.log 2)⁻¹ + (c * Real.log 2)⁻¹) * shiftedZetaZeroErrorBound x y τ) :=
              mul_le_mul_of_nonneg_left h1 hCdec_pos.le
          _ = C_dec * ((Real.log 2)⁻¹ + (c * Real.log 2)⁻¹) * shiftedZetaZeroErrorBound x y τ := by
              ring
      have hint_bd : ‖zetaZeroOrdIntervalIntegral x y τ‖ ≤
          (C_int / Real.log 2) * shiftedZetaZeroErrorBound x y τ := by
        calc ‖zetaZeroOrdIntervalIntegral x y τ‖
            ≤ C_int * Real.log x := hCint x y τ hx10 hxy hyK hτc
          _ ≤ C_int * ((Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ) :=
              mul_le_mul_of_nonneg_left (log_le_errorBound hx hτ0.le) hCint_pos.le
          _ = (C_int / Real.log 2) * shiftedZetaZeroErrorBound x y τ := by ring
      have htail_bd : ‖S_tail‖ ≤ (C_tail / Real.log 2) * shiftedZetaZeroErrorBound x y τ := by
        calc ‖S_tail‖ ≤ C_tail * (Real.exp (τ / (2 * x)) * Real.log x) :=
              (hCtail x x' y' τ hx10 hxx' hx'y' hτ0.le hτK).trans_eq (mul_assoc _ _ _)
          _ ≤ C_tail * ((Real.log 2)⁻¹ * shiftedZetaZeroErrorBound x y τ) :=
              mul_le_mul_of_nonneg_left (exp_half_mul_log_le_errorBound (y := y) (τ := τ) hx hτ0.le)
                hCtail_pos.le
          _ = (C_tail / Real.log 2) * shiftedZetaZeroErrorBound x y τ := by ring
      have hmid_bd : ‖S_mid - ∑ n ∈ S', primeMainTermSummand τ n‖ ≤
          C_mid * shiftedZetaZeroErrorBound x y τ :=
        hCmid x y x' y' τ hx10 hy2 hyK hxx' hx'1 hyy' hy'1 hτc hτK h4τ
      have hdiff_bd :
          ‖∑ n ∈ S', primeMainTermSummand τ n - shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
            C_diff * shiftedZetaZeroErrorBound x y τ :=
        norm_sum_S'_sub_S_le hc0 hKτ hx10 hy2 hxx' hx'1 hyy' hy'1 hτc hτK
      have hcomb_eq : shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ =
          (shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)) +
          zetaZeroOrdIntervalIntegral x y τ - S_tail -
          (S_mid - ∑ n ∈ S', primeMainTermSummand τ n) -
          (∑ n ∈ S', primeMainTermSummand τ n - shiftedZetaZeroPrimeMainTerm x y τ) := by
        rw [hS_mode_eq]; ring
      have hmain_le :
          ‖(shiftedZetaZeroSum x y τ - (zetaZeroOrdIntervalIntegral x y τ - S_mode)) +
              zetaZeroOrdIntervalIntegral x y τ - S_tail -
              (S_mid - ∑ n ∈ S', primeMainTermSummand τ n) -
              (∑ n ∈ S', primeMainTermSummand τ n - shiftedZetaZeroPrimeMainTerm x y τ)‖ ≤
            C_main * shiftedZetaZeroErrorBound x y τ := by
        have htri1 := norm_sub_le ((shiftedZetaZeroSum x y τ -
          (zetaZeroOrdIntervalIntegral x y τ - S_mode)) + zetaZeroOrdIntervalIntegral x y τ -
          S_tail - (S_mid - ∑ n ∈ S', primeMainTermSummand τ n))
          (∑ n ∈ S', primeMainTermSummand τ n - shiftedZetaZeroPrimeMainTerm x y τ)
        have htri2 := norm_sub_le ((shiftedZetaZeroSum x y τ -
          (zetaZeroOrdIntervalIntegral x y τ - S_mode)) + zetaZeroOrdIntervalIntegral x y τ -
          S_tail) (S_mid - ∑ n ∈ S', primeMainTermSummand τ n)
        have htri3 := norm_sub_le ((shiftedZetaZeroSum x y τ -
          (zetaZeroOrdIntervalIntegral x y τ - S_mode)) + zetaZeroOrdIntervalIntegral x y τ)
          S_tail
        have htri4 := norm_add_le (shiftedZetaZeroSum x y τ -
          (zetaZeroOrdIntervalIntegral x y τ - S_mode)) (zetaZeroOrdIntervalIntegral x y τ)
        dsimp [C_main]; linarith
      rw [hcomb_eq]
      exact hmain_le.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_max_right (max C_cmp C_shr) C_main]) herr_nn)

/-- Full unconditional Theorem 2 (`arXiv:2505.14228v1`, Section 1
lines 135–149): for fixed `c ∈ (0, 1)`, `K_y ≥ 1`, and `K_τ > 0`, uniformly on
`2 ≤ x ≤ y ≤ K_y * x`:
1. For `0 ≤ τ ≤ c * x * log 2`,
   `‖shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ‖ ≤ C₁ * (Real.log x) ^ 2`.
2. For `c * x * log 2 ≤ τ ≤ K_τ * x * log x`,
   `‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤`
   `C₂ * shiftedZetaZeroErrorBound x y τ`. -/
theorem theorem2_unconditional
    {c K_y K_τ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hKy : 1 ≤ K_y) (hKτ : 0 < K_τ) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x y τ : ℝ,
      2 ≤ x → x ≤ y → y ≤ K_y * x → 0 ≤ τ → τ ≤ c * x * Real.log 2 →
        ‖shiftedZetaZeroSum x y τ - zetaZeroOrdIntervalIntegral x y τ‖ ≤
          C₁ * (Real.log x) ^ 2) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x y τ : ℝ,
      2 ≤ x → x ≤ y → y ≤ K_y * x →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x →
        ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
          C₂ * shiftedZetaZeroErrorBound x y τ) :=
  ⟨exists_norm_shiftedZetaZeroSum_sub_intervalIntegral_le hc0 hc1 hKy,
    exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le hc0 hKy hKτ⟩

end Papers.arxiv_2505_14228
