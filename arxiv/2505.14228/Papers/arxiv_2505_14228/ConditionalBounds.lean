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

public import Papers.arxiv_2505_14228.PrimeAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2505_14228.StieltjesIntegration

/-!
# Conditional Dyadic Bounds under the Riemann Hypothesis (Corollary 1)

This module proves the high-frequency conditional estimate of Corollary 1 (Corollary 1,
`arXiv:2505.14228v1`, Section 1, lines 153–162) from Theorem 2 (`PrimeAsymptotics`) and the
trivial bound on the prime-power sum `shiftedZetaZeroPrimeMainTerm`, combines it with Part 1
(`ContourDecomp`) into `corollary1_conditional`, and verifies joint compatibility on the boundary
overlap `|τ| = c * x * log 2`.

## Main declarations

* `Papers.arxiv_2505_14228.norm_shiftedZetaZeroPrimeMainTerm_le`:
  unconditional trivial upper bound
  `‖shiftedZetaZeroPrimeMainTerm x y τ‖ ≤ 3 * τ ^ (1 / 2) * exp (τ / (2 * x))` for `0 < x ≤ y`
  and `τ > 0`.
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau`,
  `Papers.arxiv_2505_14228.exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau`:
  uniform `(ε, δ)` and threshold (`≤ x ^ (1 / 2 + ε)`) conditional estimates on
  `c * x * log 2 ≤ |τ| ≤ δ * x * log x` under `RiemannHypothesis`.
* `Papers.arxiv_2505_14228.norm_zetaZeroOrdDyadicSum_le_rpow_eventually_of_rh_isLittleO`,
  `Papers.arxiv_2505_14228.exists_littleO_exponent_zetaZeroOrdDyadicSum_of_rh`:
  asymptotic $x^{1/2 + o(1)}$ formulations along any family `τ` with
  `c * x * log 2 ≤ |τ x| = o(x * log x)`.
* `Papers.arxiv_2505_14228.corollary1_conditional`:
  full Corollary 1 combining the low-frequency and high-frequency conditional
  estimates under `RiemannHypothesis`.
* `Papers.arxiv_2505_14228.corollary1_overlap_compatible`,
  `Papers.arxiv_2505_14228.corollary1_overlap_concrete`:
  boundary overlap compatibility and concrete non-vacuous witness at `|τ| = c * x * log 2`.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 1, Corollary 1 (lines 151–162).
-/

public section

namespace Papers.arxiv_2505_14228

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Elementary Helpers and Trivial Prime-Sum Bound -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  exact (Real.lt_log_iff_exp_lt two_pos).mpr
    (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]) |>.le

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp two_pos).mpr (by linarith [Real.exp_one_gt_d9])

private lemma norm_zetaZeroOrdDyadicSum_eq_shifted_abs
    (hRH : RiemannHypothesis) {x y : ℝ} (hx : 0 < x) (τ : ℝ) :
    ‖zetaZeroOrdDyadicSum x y τ‖ = ‖shiftedZetaZeroSum x y |τ|‖ := by
  rcases le_or_gt 0 τ with hpos | hneg
  · rw [abs_of_nonneg hpos, shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh hRH x y τ]
  · rw [abs_of_neg hneg, shiftedZetaZeroSum_eq_zetaZeroOrdDyadicSum_of_rh hRH x y (-τ),
      zetaZeroOrdDyadicSum_neg_right hx τ, Complex.norm_conj]

/-- Unconditional trivial bound on the stationary-phase prime-power main term: for `0 < x ≤ y`
and `0 < τ`, `‖shiftedZetaZeroPrimeMainTerm x y τ‖ ≤ 3 * τ ^ (1 / 2) * Real.exp (τ / (2 * x))`.
-/
theorem norm_shiftedZetaZeroPrimeMainTerm_le
    {x y τ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hτ : 0 < τ) :
    ‖shiftedZetaZeroPrimeMainTerm x y τ‖ ≤ 3 * τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) := by
  have hy : 0 < y := hx.trans_le hxy
  let a : ℝ := Real.exp (τ / y)
  let b : ℝ := Real.exp (τ / x)
  have ha_pos : 0 < a := Real.exp_pos _
  have h1_lt_a : 1 < a := Real.one_lt_exp_iff.mpr (div_pos hτ hy)
  have hab : a ≤ b := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hτ.le hx hxy)
  have h2pi_ge1 : (1 : ℝ) ≤ (2 * π) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
  have hinv_2pi : ((2 * π) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi_ge1
  have hpt : ∀ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊,
      ‖primeMainTermSummand τ n‖ ≤ τ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hna : a ≤ (n : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hn.1)
    have hn2 : 2 ≤ n := by
      by_contra hlt; push Not at hlt
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith
    refine (norm_primeMainTermSummand_le hτ hn2).trans ?_
    rw [div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le _)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hinv_2pi)
  let g : ℝ → ℝ := fun u ↦ u ^ (-(1 / 2 : ℝ))
  have hg_anti : AntitoneOn g (Set.Icc a b) := fun u hu v _ huv ↦
    Real.rpow_le_rpow_of_nonpos (ha_pos.trans_le hu.1) huv (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun u hu ↦
    (Real.continuousAt_rpow_const u (-(1 / 2 : ℝ))
      (Or.inl (ha_pos.trans_le hu.1).ne')).continuousWithinAt
  have hg_nn : ∀ u ∈ Set.Icc a b, 0 ≤ g u := fun u hu ↦
    Real.rpow_nonneg (ha_pos.trans_le hu.1).le _
  have hsum_le : ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n ≤ g a + ∫ u in a..b, g u :=
    sum_Icc_le_left_add_integral_of_antitoneOn hab (Nat.le_ceil a)
      (Nat.floor_le (Real.exp_pos _).le) hg_anti hg_cont hg_nn
  have hga_le1 : g a ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1_lt_a.le (by norm_num)
  have hint_le : ∫ u in a..b, g u ≤ 2 * Real.exp (τ / (2 * x)) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    have hb_eq : b ^ (1 / 2 : ℝ) = Real.exp (τ / (2 * x)) := by
      dsimp [b]
      rw [← Real.exp_mul]
      congr 1; ring
    have ha_nn : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha_pos.le _
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hb_eq]
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (τ / (2 * x)) :=
    Real.one_le_exp (div_nonneg hτ.le (by positivity))
  have hsum_g : ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n ≤ 3 * Real.exp (τ / (2 * x)) := by
    linarith
  rw [shiftedZetaZeroPrimeMainTerm_eq_sum]
  calc ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, primeMainTermSummand τ n‖
      ≤ ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ‖primeMainTermSummand τ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, τ ^ (1 / 2 : ℝ) * g n := Finset.sum_le_sum hpt
    _ = τ ^ (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n := (Finset.mul_sum _ _ _).symm
    _ ≤ τ ^ (1 / 2 : ℝ) * (3 * Real.exp (τ / (2 * x))) :=
        mul_le_mul_of_nonneg_left hsum_g (Real.rpow_nonneg hτ.le _)
    _ = 3 * τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) := by ring

private lemma dyadic_errorScale_le_of_le_x_log {C₂ x τ : ℝ} (hx : 2 ≤ x) (hτ0 : 0 < τ)
    (hτK : τ ≤ x * Real.log x) :
    3 * τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) +
        C₂ * shiftedZetaZeroErrorBound x (2 * x) τ ≤
      (24 + 7 * max C₂ 0) * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log x := half_le_log_two.trans (Real.log_le_log two_pos hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_sqrt_ge1 : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (τ / (2 * x)) :=
    Real.one_le_exp (div_nonneg hτ0.le (by positivity))
  have hsqrt_logx : (Real.log x) ^ (1 / 2 : ℝ) ≤ 2 * Real.log x := by
    have hsq : ((Real.log x) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hlogx_pos.le]
      nlinarith [hlogx_ge]
    exact le_of_sq_le_sq hsq (by positivity)
  have hτ_sqrt : τ ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x := by
    calc τ ^ (1 / 2 : ℝ) ≤ (x * Real.log x) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hτ0.le hτK (by norm_num)
      _ = x ^ (1 / 2 : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow hx0.le hlogx_pos.le
      _ ≤ x ^ (1 / 2 : ℝ) * (2 * Real.log x) :=
          mul_le_mul_of_nonneg_left hsqrt_logx (Real.rpow_nonneg hx0.le _)
      _ = 2 * x ^ (1 / 2 : ℝ) * Real.log x := by ring
  have hτx_le : τ / x ≤ Real.log x := (div_le_iff₀ hx0).mpr (by linarith)
  have hlog_sq_le : (Real.log x) ^ 2 ≤ 2 * (Real.log x) ^ 3 := by
    nlinarith [hlogx_ge, sq_nonneg (Real.log x)]
  have hlog_le_cube : Real.log x ≤ 4 * (Real.log x) ^ 3 := by
    nlinarith [hlogx_ge, hlog_sq_le]
  have hmain_le : 3 * τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) ≤
      24 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by
    calc 3 * τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x))
        ≤ 3 * (2 * x ^ (1 / 2 : ℝ) * Real.log x) * Real.exp (τ / (2 * x)) := by gcongr
      _ = 6 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * Real.log x := by ring
      _ ≤ 6 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (4 * (Real.log x) ^ 3) := by gcongr
      _ = 24 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by ring
  have herr_le : shiftedZetaZeroErrorBound x (2 * x) τ ≤
      7 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by
    rw [shiftedZetaZeroErrorBound_def, show τ / (2 * x) - τ / (2 * x) = 0 by ring, Real.exp_zero,
      mul_one]
    have ht1 : Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x) ≤
        3 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by
      have hpoly : (Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x ≤ 3 * (Real.log x) ^ 3 := by
        have hsq : (τ / x) ^ 2 ≤ (Real.log x) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hτ0.le hx0.le) hτx_le 2
        calc (Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x
            ≤ 2 * (Real.log x) ^ 3 + (Real.log x) ^ 2 * Real.log x := by gcongr
          _ = 3 * (Real.log x) ^ 3 := by ring
      calc Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x)
          ≤ Real.exp (τ / (2 * x)) * (3 * (Real.log x) ^ 3) := by gcongr
        _ = 3 * 1 * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by ring
        _ ≤ 3 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by gcongr
    have ht2 : τ ^ (1 / 2 : ℝ) * (τ / x) ≤
        4 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by
      calc τ ^ (1 / 2 : ℝ) * (τ / x)
          ≤ (2 * x ^ (1 / 2 : ℝ) * Real.log x) * Real.log x :=
            mul_le_mul hτ_sqrt hτx_le (div_nonneg hτ0.le hx0.le) (by positivity)
        _ = 2 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
        _ ≤ 2 * x ^ (1 / 2 : ℝ) * (2 * (Real.log x) ^ 3) := by gcongr
        _ = 4 * x ^ (1 / 2 : ℝ) * 1 * (Real.log x) ^ 3 := by ring
        _ ≤ 4 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3 := by gcongr
    linarith
  have herr_nn : 0 ≤ shiftedZetaZeroErrorBound x (2 * x) τ := by
    rw [shiftedZetaZeroErrorBound_def]
    positivity
  have hC2_le : C₂ * shiftedZetaZeroErrorBound x (2 * x) τ ≤
      max C₂ 0 * (7 * x ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x)) * (Real.log x) ^ 3) :=
    mul_le_mul (le_max_left C₂ 0) herr_le herr_nn (le_max_right C₂ 0)
  linarith

/-! ### 2. High-Frequency Conditional Bounds and $x^{1/2 + o(1)}$ Asymptotic -/

/-- Uniform `(ε, δ)` form of Corollary 1 (Part 2): assuming `RiemannHypothesis`,
for fixed `c > 0` and any `ε > 0`, there exist `δ > 0` and `C > 0` such that for all `x, τ : ℝ`
with `2 ≤ x`, `c * x * log 2 ≤ |τ|`, and `|τ| ≤ δ * x * log x`,
`‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C * x ^ (1 / 2 + ε)`. -/
theorem exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C * x ^ (1 / 2 + ε) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le (c := c) (K_y := 2) (K_τ := 1)
      hc0 (by norm_num) zero_lt_one
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  have hδ_le_1 : δ ≤ 1 := min_le_right ε 1
  let C : ℝ := (24 + 7 * max C₂ 0) * (6 / ε) ^ 3
  refine ⟨δ, C, hδ_pos, by dsimp [C]; positivity, fun x τ hx hτc hτδ ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hτ_pos : 0 < |τ| := lt_of_lt_of_le (by positivity) hτc
  have hτ_le1 : |τ| ≤ 1 * x * Real.log x :=
    hτδ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_le_1 hx0.le) hlogx_nn)
  have htri : ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
      ‖shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ +
        ‖shiftedZetaZeroSum x (2 * x) |τ| + shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ := by
    rw [norm_zetaZeroOrdDyadicSum_eq_shifted_abs hRH hx0 τ]
    have heq : shiftedZetaZeroSum x (2 * x) |τ| =
        (shiftedZetaZeroSum x (2 * x) |τ| + shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|) -
          shiftedZetaZeroPrimeMainTerm x (2 * x) |τ| := by ring
    calc ‖shiftedZetaZeroSum x (2 * x) |τ|‖
        = ‖(shiftedZetaZeroSum x (2 * x) |τ| + shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|) -
            shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ := by rw [← heq]
      _ ≤ ‖shiftedZetaZeroSum x (2 * x) |τ| + shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ +
            ‖shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ := norm_sub_le _ _
      _ = ‖shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ +
            ‖shiftedZetaZeroSum x (2 * x) |τ| + shiftedZetaZeroPrimeMainTerm x (2 * x) |τ|‖ :=
          add_comm _ _
  have hprime := norm_shiftedZetaZeroPrimeMainTerm_le hx0 (by linarith : x ≤ 2 * x) hτ_pos
  have herr := hC₂ x (2 * x) |τ| hx (by linarith) le_rfl hτc hτ_le1
  have hscale := dyadic_errorScale_le_of_le_x_log (C₂ := C₂) hx hτ_pos
    (by simpa only [one_mul] using hτ_le1)
  have hexp_le : Real.exp (|τ| / (2 * x)) ≤ x ^ (ε / 2) := by
    have h1 : |τ| / (2 * x) ≤ (δ / 2) * Real.log x := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h2 : Real.exp (|τ| / (2 * x)) ≤ Real.exp ((δ / 2) * Real.log x) :=
      Real.exp_le_exp.mpr h1
    rw [mul_comm (δ / 2), ← Real.rpow_def_of_pos hx0] at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hlog_cube : (Real.log x) ^ 3 ≤ (6 / ε) ^ 3 * x ^ (ε / 2) := by
    have h1 : Real.log x ≤ (6 / ε) * x ^ (ε / 6) := by
      simpa [div_eq_inv_mul, show (ε / 6)⁻¹ = 6 / ε by ring] using
        log_le_rpow_div hx1 (div_pos hε (by norm_num))
    calc (Real.log x) ^ 3 ≤ ((6 / ε) * x ^ (ε / 6)) ^ 3 :=
          pow_le_pow_left₀ hlogx_nn h1 3
      _ = (6 / ε) ^ 3 * (x ^ (ε / 6)) ^ (3 : ℕ) := by rw [mul_pow]
      _ = (6 / ε) ^ 3 * x ^ (ε / 2) := by
          rw [← Real.rpow_natCast (x ^ (ε / 6)) 3, ← Real.rpow_mul hx0.le,
            show ε / 6 * ((3 : ℕ) : ℝ) = ε / 2 by push_cast; ring]
  have hx_pow : x ^ (1 / 2 : ℝ) * x ^ (ε / 2) * x ^ (ε / 2) = x ^ (1 / 2 + ε) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  calc ‖zetaZeroOrdDyadicSum x (2 * x) τ‖
      ≤ 3 * |τ| ^ (1 / 2 : ℝ) * Real.exp (|τ| / (2 * x)) +
          C₂ * shiftedZetaZeroErrorBound x (2 * x) |τ| := by linarith
    _ ≤ (24 + 7 * max C₂ 0) * x ^ (1 / 2 : ℝ) * Real.exp (|τ| / (2 * x)) * (Real.log x) ^ 3 :=
        hscale
    _ ≤ (24 + 7 * max C₂ 0) * x ^ (1 / 2 : ℝ) * x ^ (ε / 2) *
          ((6 / ε) ^ 3 * x ^ (ε / 2)) := by
        gcongr
    _ = C * (x ^ (1 / 2 : ℝ) * x ^ (ε / 2) * x ^ (ε / 2)) := by dsimp [C]; ring
    _ = C * x ^ (1 / 2 + ε) := by rw [hx_pow]

/-- Threshold form of Corollary 1 (Part 2): assuming `RiemannHypothesis`, for fixed
`c > 0` and any `ε > 0`, there exist `δ > 0` and `X₀ ≥ 2` such that for all `x ≥ X₀` and `τ`
with `c * x * log 2 ≤ |τ| ≤ δ * x * log x`,
`‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε)`. -/
theorem exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε) := by
  obtain ⟨δ, C, hδ_pos, _, hC⟩ :=
    exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau hRH hc0 (ε / 2) (half_pos hε)
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  let X₀ : ℝ := max 2 (M ^ (2 / ε))
  have hX₀_2 : 2 ≤ X₀ := le_max_left 2 _
  refine ⟨δ, X₀, hδ_pos, hX₀_2, fun x τ hx hτc hτδ ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀_2.trans hx
  have hx0 : 0 < x := by linarith
  have hCM : C ≤ M := le_max_left C 1
  have hM_le : M ≤ x ^ (ε / 2) := by
    have hpow : M ^ (2 / ε) ≤ x := (le_max_right 2 _).trans hx
    have hr := Real.rpow_le_rpow (by positivity) hpow (half_pos hε).le
    rw [← Real.rpow_mul (by positivity),
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at hr
    exact hr
  calc ‖zetaZeroOrdDyadicSum x (2 * x) τ‖
      ≤ C * x ^ (1 / 2 + ε / 2) := hC x τ hx2 hτc hτδ
    _ ≤ M * x ^ (1 / 2 + ε / 2) := mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg hx0.le _)
    _ ≤ x ^ (ε / 2) * x ^ (1 / 2 + ε / 2) :=
        mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 / 2 + ε) := by
        rw [← Real.rpow_add hx0]; congr 1; ring

/-- Filter / `IsLittleO` formulation of Corollary 1 (Part 2): along any family
`τ : ℝ → ℝ` with `c * x * log 2 ≤ |τ x|` eventually and `τ =o[atTop] (fun x ↦ x * log x)`,
assuming `RiemannHypothesis` gives `‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + ε)`
eventually as `x → atTop` for every `ε > 0`. -/
theorem norm_zetaZeroOrdDyadicSum_le_rpow_eventually_of_rh_isLittleO
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[atTop] fun x ↦ x * Real.log x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨δ, X₀, hδ_pos, hX₀_2, hbd⟩ :=
    exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau hRH hc0 ε hε
  have hev_hi : ∀ᶠ x in atTop, |τ x| ≤ δ * ‖x * Real.log x‖ := by
    simpa [Real.norm_eq_abs] using hτ_hi.bound hδ_pos
  filter_upwards [eventually_ge_atTop X₀, hτ_lo, hev_hi] with x hx hlo hhi
  have hx2 : 2 ≤ x := hX₀_2.trans hx
  have hxlog_nn : 0 ≤ x * Real.log x :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  rw [Real.norm_eq_abs, abs_of_nonneg hxlog_nn, ← mul_assoc] at hhi
  exact hbd x (τ x) hx hlo hhi

/-- Explicit `x ^ (1 / 2 + o(1))` exponent formulation of Corollary 1 (Part 2):
under `RiemannHypothesis`, for any `τ : ℝ → ℝ` satisfying `c * x * log 2 ≤ |τ x|` eventually and
`τ =o[atTop] (fun x ↦ x * log x)`, there exists `η : ℝ → ℝ` with `Tendsto η atTop (𝓝 0)` such
that `‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + η x)` eventually as `x → atTop`. -/
theorem exists_littleO_exponent_zetaZeroOrdDyadicSum_of_rh
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) {τ : ℝ → ℝ}
    (hτ_lo : ∀ᶠ x in atTop, c * x * Real.log 2 ≤ |τ x|)
    (hτ_hi : τ =o[atTop] fun x ↦ x * Real.log x) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖ ≤ x ^ (1 / 2 + η x) := by
  let S : ℝ → ℝ := fun x ↦ ‖zetaZeroOrdDyadicSum x (2 * x) (τ x)‖
  let η : ℝ → ℝ := fun x ↦ max 0 (Real.log (max 1 (S x)) / Real.log x - 1 / 2)
  refine ⟨η, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X₁, hX₁⟩ :=
      eventually_atTop.mp (norm_zetaZeroOrdDyadicSum_le_rpow_eventually_of_rh_isLittleO
        hRH hc0 hτ_lo hτ_hi (ε / 2) (half_pos hε))
    refine ⟨max 2 X₁, fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_left 2 X₁).trans hx
    have hx0 : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hS_le : S x ≤ x ^ (1 / 2 + ε / 2) := hX₁ x ((le_max_right 2 X₁).trans hx)
    have h1_le : 1 ≤ x ^ (1 / 2 + ε / 2) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hmax_le : max 1 (S x) ≤ x ^ (1 / 2 + ε / 2) := max_le h1_le hS_le
    have hmax_pos : 0 < max 1 (S x) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hlog_le : Real.log (max 1 (S x)) ≤ (1 / 2 + ε / 2) * Real.log x := by
      calc Real.log (max 1 (S x)) ≤ Real.log (x ^ (1 / 2 + ε / 2)) :=
            Real.log_le_log hmax_pos hmax_le
        _ = (1 / 2 + ε / 2) * Real.log x := Real.log_rpow hx0 _
    have hdiv_le : Real.log (max 1 (S x)) / Real.log x - 1 / 2 ≤ ε / 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hlogx_pos]
      linarith
    have hη_nn : 0 ≤ η x := le_max_left 0 _
    have hη_ub : η x ≤ ε / 2 := max_le (half_pos hε).le hdiv_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hη_nn]
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hmax_pos : 0 < max 1 (S x) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hdiv_le : Real.log (max 1 (S x)) / Real.log x - 1 / 2 ≤ η x := le_max_right 0 _
    have hlog_le : Real.log (max 1 (S x)) ≤ (1 / 2 + η x) * Real.log x := by
      have h1 : Real.log (max 1 (S x)) / Real.log x ≤ 1 / 2 + η x := by linarith
      exact (div_le_iff₀ hlogx_pos).mp h1
    calc S x ≤ max 1 (S x) := le_max_right 1 _
      _ = Real.exp (Real.log (max 1 (S x))) := (Real.exp_log hmax_pos).symm
      _ ≤ Real.exp ((1 / 2 + η x) * Real.log x) := Real.exp_le_exp.mpr hlog_le
      _ = x ^ (1 / 2 + η x) := by rw [mul_comm, ← Real.rpow_def_of_pos hx0]

/-! ### 3. Combined Corollary 1 and Boundary Overlap Check -/

/-- Combined Corollary 1 (`arXiv:2505.14228v1`, Section 1, lines 153–162) under
`RiemannHypothesis` for fixed `c ∈ (0, 1)`:
1. For `1 ≤ |τ| ≤ c * x * log 2`,
   `‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₁ * (x * log x / |τ| + (log x) ^ 2)`.
2. For every `ε > 0`, there exist `δ > 0`, `C₂ > 0`, and `X₀ ≥ 2` such that on
   `c * x * log 2 ≤ |τ| ≤ δ * x * log x`, the dyadic sum is bounded by `C₂ * x ^ (1 / 2 + ε)` on
   `2 ≤ x` and by `x ^ (1 / 2 + ε)` on `X₀ ≤ x`. -/
theorem corollary1_conditional
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| → |τ| ≤ c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤
          C₁ * (x * Real.log x / |τ| + (Real.log x) ^ 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ C₂ : ℝ, 0 < δ ∧ 0 < C₂ ∧ ∀ x τ : ℝ,
      2 ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₂ * x ^ (1 / 2 + ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ X₀ : ℝ, 0 < δ ∧ 2 ≤ X₀ ∧ ∀ x τ : ℝ,
      X₀ ≤ x → c * x * Real.log 2 ≤ |τ| → |τ| ≤ δ * x * Real.log x →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ x ^ (1 / 2 + ε)) :=
  ⟨exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau hRH hc0 hc1,
    fun ε hε ↦ exists_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau hRH hc0 ε hε,
    fun ε hε ↦ exists_threshold_norm_zetaZeroOrdDyadicSum_le_of_rh_large_tau hRH hc0 ε hε⟩

private lemma overlap_errorScale_le_log_sq
    {c x τ : ℝ} (hc0 : 0 < c) (hx : 2 ≤ x) (hτ_eq : |τ| = c * x * Real.log 2) :
    x * Real.log x / |τ| + (Real.log x) ^ 2 ≤
      (1 / (c * (Real.log 2) ^ 2) + 1) * (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  rw [hτ_eq]
  have h1 : x * Real.log x / (c * x * Real.log 2) = Real.log x / (c * Real.log 2) := by
    field_simp [hx0.ne', hc0.ne', hlog2_pos.ne']
  have h2 : Real.log x / (c * Real.log 2) ≤
      (1 / (c * (Real.log 2) ^ 2)) * (Real.log x) ^ 2 := by
    calc Real.log x / (c * Real.log 2)
        = (Real.log 2 * Real.log x) / (c * (Real.log 2) ^ 2) := by
          field_simp [hc0.ne', hlog2_pos.ne']
      _ ≤ (Real.log x * Real.log x) / (c * (Real.log 2) ^ 2) := by
          gcongr; exact (hlog2_pos.trans_le hlog_ge).le
      _ = (1 / (c * (Real.log 2) ^ 2)) * (Real.log x) ^ 2 := by ring
  linarith

/-- Overlap compatibility at `|τ| = c * x * log 2`: for any `0 < c < 1` and `δ > 0`, all
sufficiently large `x` and `τ` with `|τ| = c * x * log 2` lie simultaneously in the hypotheses of
both Part 1 and Part 2 of Corollary 1, and Part 1's error bound is `O((log x) ^ 2)` there. -/
theorem corollary1_overlap_compatible
    (hRH : RiemannHypothesis) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      (∀ x τ : ℝ, X₀ ≤ x → |τ| = c * x * Real.log 2 →
        2 ≤ x ∧ 1 ≤ |τ| ∧ |τ| ≤ c * x * Real.log 2 ∧ |τ| ≤ δ * x * Real.log x ∧
        x * Real.log x / |τ| + (Real.log x) ^ 2 ≤
          (1 / (c * (Real.log 2) ^ 2) + 1) * (Real.log x) ^ 2) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x τ : ℝ, X₀ ≤ x → |τ| = c * x * Real.log 2 →
        ‖zetaZeroOrdDyadicSum x (2 * x) τ‖ ≤ C₁ * (Real.log x) ^ 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_zetaZeroOrdDyadicSum_le_of_rh_small_tau hRH hc0 hc1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let X₀ : ℝ := max 2 (max (c * Real.log 2)⁻¹ (Real.exp (c * Real.log 2 / δ)))
  have hX₀_2 : 2 ≤ X₀ := le_max_left 2 _
  refine ⟨X₀, hX₀_2, ?_, C₁ * (1 / (c * (Real.log 2) ^ 2) + 1), by positivity, ?_⟩
  · intro x τ hx hτ_eq
    have hx2 : 2 ≤ x := hX₀_2.trans hx
    have hx0 : 0 < x := by linarith
    have hx_inv : (c * Real.log 2)⁻¹ ≤ x := (le_max_left _ _).trans ((le_max_right 2 _).trans hx)
    have hx_exp : Real.exp (c * Real.log 2 / δ) ≤ x :=
      (le_max_right _ _).trans ((le_max_right 2 _).trans hx)
    have hτ1 : 1 ≤ |τ| := by
      rw [hτ_eq, mul_right_comm]
      exact (inv_le_iff_one_le_mul₀' (mul_pos hc0 hlog2_pos)).mp hx_inv
    have hτδ : |τ| ≤ δ * x * Real.log x := by
      have hlog_ge : c * Real.log 2 / δ ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
      rw [hτ_eq, div_le_iff₀ hδ] at *
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hx0.le
      nlinarith
    exact ⟨hx2, hτ1, hτ_eq.le, hτδ, overlap_errorScale_le_log_sq hc0 hx2 hτ_eq⟩
  · intro x τ hx hτ_eq
    have hx2 : 2 ≤ x := hX₀_2.trans hx
    have hx_inv : (c * Real.log 2)⁻¹ ≤ x := (le_max_left _ _).trans ((le_max_right 2 _).trans hx)
    have hτ1 : 1 ≤ |τ| := by
      rw [hτ_eq, mul_right_comm]
      exact (inv_le_iff_one_le_mul₀' (mul_pos hc0 hlog2_pos)).mp hx_inv
    calc ‖zetaZeroOrdDyadicSum x (2 * x) τ‖
        ≤ C₁ * (x * Real.log x / |τ| + (Real.log x) ^ 2) := hC₁ x τ hx2 hτ1 hτ_eq.le
      _ ≤ C₁ * ((1 / (c * (Real.log 2) ^ 2) + 1) * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (overlap_errorScale_le_log_sq hc0 hx2 hτ_eq) hC₁_pos.le
      _ = C₁ * (1 / (c * (Real.log 2) ^ 2) + 1) * (Real.log x) ^ 2 := by ring

/-- Concrete non-vacuous witness showing both regimes of `corollary1_conditional` are jointly
inhabited on the boundary `|τ| = c * x * log 2` at `c = 1 / 2`, `x = 10`, `τ = 5 * log 2`,
`δ = 1`. -/
theorem corollary1_overlap_concrete :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (2 : ℝ) ≤ 10 ∧
      (1 : ℝ) ≤ |5 * Real.log 2| ∧
      |5 * Real.log 2| ≤ (1 / 2 : ℝ) * 10 * Real.log 2 ∧
      (1 / 2 : ℝ) * 10 * Real.log 2 ≤ |5 * Real.log 2| ∧
      |5 * Real.log 2| ≤ 1 * 10 * Real.log 10 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h5_eq : |5 * Real.log 2| = 5 * Real.log 2 := abs_of_pos (by positivity)
  have hlog2_le_10 : Real.log 2 ≤ Real.log 10 := Real.log_le_log two_pos (by norm_num)
  rw [h5_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · linarith [half_le_log_two]
  · linarith
  · linarith
  · nlinarith [log_two_lt_one]

end Papers.arxiv_2505_14228
