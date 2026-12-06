module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15364.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Short-Interval $L^2$ Tail Bound for Truncated Euler Prime Logarithms

This module formalizes the short-interval Dirichlet-polynomial mean-square tail bound
(`\eqref{eqn:mean square c4}`, Section 3, lines 254–266) of Yoonbok Lee and Łukasz Pańkowski,
*Universality of the zeta function in short intervals* (`arXiv:2502.15364v1`,
*The Ramanujan Journal*, 2025):

* **Short-interval prime-tail mean square**:
  `Papers.«arxiv-2502.15364».exists_integral_norm_prime_eulerLog_tail_sq_le` bounds
  $\int_T^{T+H} \left\|\sum_{y^* < p \le Y} -\log(1 - p^{-(s + i\tau)})\right\|^2 \,\mathrm{d}\tau
  \ll_{\sigma'_1} H (y^*)^{1 - 2\sigma'_1}$ for $1 \le H$, $Y \le H$, $y^* \ge 2$, and
  $\mathrm{Re}(s) \ge \sigma'_1 > \frac{1}{2}$, splitting into the $k = 1$ prime Dirichlet
  polynomial bounded by the continuous Montgomery–Vaughan inequality
  (`RiemannZeta.integral_norm_dirichletSum_sq_le`) and the $k \ge 2$ higher-power tail.
* **Phase-aligned disc-averaged mean square (`\eqref{eqn:mean square c4}`)**:
  `Papers.«arxiv-2502.15364».exists_setIntegral_phaseAlignSet_closedBall_prime_eulerLog_tail_sq_le`
  bounds
  $\int_{C(\delta, M, T)} \iint_{D_R(s_0)}
  \left\|\sum_{y^* < p \le Y} -\log(1 - p^{-(s + i\tau)})\right\|^2 \,\mathrm{d}A(s)\,\mathrm{d}\tau
  \le c_4 \delta^{|M|} y^{1 - 2\sigma'_1} H$ when $y^* \ge y \delta^{|M|(1 - 2\sigma'_1)^{-1}}$.

## Main declarations

* `Papers.«arxiv-2502.15364».exists_integral_norm_prime_eulerLog_tail_sq_le`
* `Papers.«arxiv-2502.15364».exists_setIntegral_phaseAlignSet_closedBall_prime_eulerLog_tail_sq_le`

## Source correspondence

* `main.tex`, Section 3 (lines 254–266,
  `\eqref{eqn:mean square c4}`):
  `exists_integral_norm_prime_eulerLog_tail_sq_le` and
  `exists_setIntegral_phaseAlignSet_closedBall_prime_eulerLog_tail_sq_le`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Elementary Tail Bounds for Prime Power Series and Reciprocal Powers -/

private lemma integral_rpow_neg_two_mul_le {a b σ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσ : 1 / 2 < σ) :
    ∫ u in a..b, u ^ (-2 * σ) ≤ a ^ (1 - 2 * σ) / (2 * σ - 1) := by
  have h1m2σ_ne : 1 - 2 * σ ≠ 0 := by linarith
  have h2σm1_pos : 0 < 2 * σ - 1 := by linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-2 * σ)) (Set.uIcc a b) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
      (by rw [Set.uIcc_of_le hab] at hu; linarith [hu.1])
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - 2 * σ) / (1 - 2 * σ)) (u ^ (-2 * σ)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hd := (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hu.1).ne')
      (p := 1 - 2 * σ)).div_const (1 - 2 * σ)
    rwa [show 1 - 2 * σ - 1 = -2 * σ by ring, mul_div_cancel_left₀ _ h1m2σ_ne] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  calc b ^ (1 - 2 * σ) / (1 - 2 * σ) - a ^ (1 - 2 * σ) / (1 - 2 * σ)
      = a ^ (1 - 2 * σ) / (2 * σ - 1) - b ^ (1 - 2 * σ) / (2 * σ - 1) := by
        rw [show 1 - 2 * σ = -(2 * σ - 1) by ring, div_neg, div_neg]; ring
    _ ≤ a ^ (1 - 2 * σ) / (2 * σ - 1) :=
        sub_le_self _ (div_nonneg (Real.rpow_nonneg (ha.trans_le hab).le _) h2σm1_pos.le)

private lemma sum_Icc_one_div_rpow_le {K M : ℕ} (hK : 1 ≤ K) {y σ : ℝ}
    (hy : 0 < y) (hyK : y < (K : ℝ)) (hσ : 1 / 2 < σ) :
    ∑ m ∈ Finset.Icc K M, 1 / (m : ℝ) ^ (2 * σ) ≤
      (2 * σ / (2 * σ - 1)) * y ^ (1 - 2 * σ) := by
  have h2σ_pos : 0 < 2 * σ := by linarith
  have h2σm1_pos : 0 < 2 * σ - 1 := by linarith
  have h1m2σ_neg : 1 - 2 * σ < 0 := by linarith
  by_cases hKM : M < K
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by positivity) h2σm1_pos.le) (Real.rpow_nonneg hy.le _)
  push Not at hKM
  rw [show Finset.Icc K M = insert K (Finset.Icc (K + 1) M) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have htermK : 1 / (K : ℝ) ^ (2 * σ) ≤ y ^ (1 - 2 * σ) := by
    have h1 : 1 / (K : ℝ) ^ (2 * σ) ≤ 1 / y ^ (2 * σ) := by gcongr
    have h2 : 1 / y ^ (2 * σ) = y ^ (-2 * σ) := by
      rw [one_div, ← Real.rpow_neg hy.le, show -(2 * σ) = -2 * σ by ring]
    rcases le_or_gt 1 y with hy1 | hy1
    · exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
    · have hle : 1 / (K : ℝ) ^ (2 * σ) ≤ 1 :=
        div_le_one_of_le₀ (Real.one_le_rpow (by exact_mod_cast hK) h2σ_pos.le) (by positivity)
      exact hle.trans
        (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1.le h1m2σ_neg.le)
  have htail : ∑ m ∈ Finset.Icc (K + 1) M, 1 / (m : ℝ) ^ (2 * σ) ≤
      y ^ (1 - 2 * σ) / (2 * σ - 1) := by
    by_cases hK1M : M < K + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg hy.le _) h2σm1_pos.le
    push Not at hK1M
    set L : ℕ := M - K
    have hsum_range : ∑ m ∈ Finset.Icc (K + 1) M, 1 / (m : ℝ) ^ (2 * σ) =
        ∑ j ∈ Finset.range L, 1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ) := by
      rw [show M = K + L by omega]; symm
      refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.range L) ↦ K + j + 1)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; exact ⟨m - K - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ by push_cast; ring)
    have hstep_le : ∀ j : ℕ, 1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ) ≤
        ∫ u in ((K + j : ℕ) : ℝ)..(((K + j : ℕ) + 1 : ℕ) : ℝ), u ^ (-2 * σ) := fun j ↦ by
      set a : ℝ := ((K + j : ℕ) : ℝ)
      set b : ℝ := (((K + j : ℕ) + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      have hb_pos : 0 < b := by dsimp only [b]; positivity
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-2 * σ)) (Set.uIcc a b) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
          ((ha_pos.trans_le (Set.uIcc_of_le hab ▸ hu).1).ne')
      rw [show (1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ)) = ∫ _u in a..b, (1 / b ^ (2 * σ)) by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show b - a = 1 by dsimp only [a, b]; push_cast; ring, one_mul]
            dsimp only [b]; push_cast; ring]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hcont.intervalIntegrable
        fun u hu ↦ ?_
      have hu_pos : 0 < u := ha_pos.trans_le hu.1
      rw [one_div, ← Real.rpow_neg hb_pos.le, show -(2 * σ) = -2 * σ by ring]
      exact Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (by linarith)
    have hsum_int : ∑ j ∈ Finset.range L,
        (∫ u in ((K + j : ℕ) : ℝ)..(((K + j : ℕ) + 1 : ℕ) : ℝ), u ^ (-2 * σ)) =
        ∫ u in (K : ℝ)..((K + L : ℕ) : ℝ), u ^ (-2 * σ) := by
      simpa [Nat.add_assoc] using intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ u ^ (-2 * σ)) (a := fun j : ℕ ↦ ((K + j : ℕ) : ℝ)) (n := L) fun j _ ↦ by
          have ha_pos : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by positivity
          have hab : ((K + j : ℕ) : ℝ) ≤ ((K + (j + 1) : ℕ) : ℝ) := by push_cast; linarith
          exact (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
            ((ha_pos.trans_le (Set.uIcc_of_le hab ▸ hu).1).ne')).intervalIntegrable
    have hKy_rpow : (K : ℝ) ^ (1 - 2 * σ) ≤ y ^ (1 - 2 * σ) := by
      rw [show 1 - 2 * σ = -(2 * σ - 1) by ring, Real.rpow_neg hK_pos.le, Real.rpow_neg hy.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_le_rpow hy.le hyK.le h2σm1_pos.le)
    rw [hsum_range]
    calc ∑ j ∈ Finset.range L, 1 / (((K + j : ℕ) + 1 : ℝ)) ^ (2 * σ)
        ≤ ∫ u in (K : ℝ)..((K + L : ℕ) : ℝ), u ^ (-2 * σ) :=
          (Finset.sum_le_sum fun j _ ↦ hstep_le j).trans_eq hsum_int
      _ ≤ (K : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) :=
          integral_rpow_neg_two_mul_le hK_pos (by push_cast; linarith) hσ
      _ ≤ y ^ (1 - 2 * σ) / (2 * σ - 1) :=
          div_le_div_of_nonneg_right hKy_rpow h2σm1_pos.le
  calc 1 / (K : ℝ) ^ (2 * σ) + ∑ m ∈ Finset.Icc (K + 1) M, 1 / (m : ℝ) ^ (2 * σ)
      ≤ y ^ (1 - 2 * σ) + y ^ (1 - 2 * σ) / (2 * σ - 1) := add_le_add htermK htail
    _ = (2 * σ / (2 * σ - 1)) * y ^ (1 - 2 * σ) := by
        have hne : 2 * σ - 1 ≠ 0 := h2σm1_pos.ne'; field_simp [hne]; ring

private lemma norm_eulerLog_sub_cpow_neg_le {p : ℕ} (hp : 2 ≤ p) {σ₁' : ℝ}
    (hσ₁' : 1 / 2 < σ₁') {s : ℂ} (hs : σ₁' ≤ s.re) (τ : ℝ) :
    ‖-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
        (p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ ≤
      (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * (1 / (p : ℝ) ^ (2 * σ₁')) := by
  set z : ℂ := s + (τ : ℂ) * I
  have hz_re : 0 < z.re := by
    have : z.re = s.re := by simp [z]
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsum0 := hasSum_prime_eulerLog hp (0 : ℝ) hz_re
  have hterm_eq : ∀ k : ℕ,
      CircleMethod.stdExp (-(((k + 1 : ℕ) : ℝ) * 0)) /
          (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * z)) =
        1 / (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * z)) := fun k ↦ by
    simp [CircleMethod.stdExp_def]
  have hval_eq : -Complex.log (1 - CircleMethod.stdExp (-(0 : ℝ)) / (p : ℂ) ^ z) =
      -Complex.log (1 - (p : ℂ) ^ (-z)) := by
    simp [CircleMethod.stdExp_def, Complex.cpow_neg, one_div]
  simp_rw [hterm_eq, hval_eq] at hsum0
  rw [← hasSum_nat_add_iff' 1] at hsum0
  have h0 : 1 / (((0 + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((0 + 1 : ℕ) : ℂ) * z)) = (p : ℂ) ^ (-z) := by
    simp [Complex.cpow_neg, one_div]
  simp only [Finset.sum_range_one, h0] at hsum0
  set r : ℝ := (2 : ℝ) ^ (-σ₁')
  have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ (1 / (p : ℝ) ^ (2 * σ₁')) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  have hdom : ∀ k : ℕ,
      ‖1 / (((k + 1 + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 + 1 : ℕ) : ℂ) * z))‖ ≤
        (1 / (p : ℝ) ^ (2 * σ₁')) * r ^ k := fun k ↦ by
    have hnorm : ‖1 / (((k + 1 + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 + 1 : ℕ) : ℂ) * z))‖ =
        1 / (((k : ℝ) + 2) * (p : ℝ) ^ (((k : ℝ) + 2) * s.re)) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hre : (((k + 1 + 1 : ℕ) : ℂ) * z).re = ((k : ℝ) + 2) * s.re := by
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.add_re,
          Complex.natCast_re, Complex.natCast_im, z, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        ring
      rw [hre]; push_cast; ring
    rw [hnorm]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hexp_ge : ((k : ℝ) + 2) * σ₁' ≤ ((k : ℝ) + 2) * s.re :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have hpow_ge1 : (p : ℝ) ^ (((k : ℝ) + 2) * σ₁') ≤ (p : ℝ) ^ (((k : ℝ) + 2) * s.re) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hexp_ge
    have hsplit : (p : ℝ) ^ (((k : ℝ) + 2) * σ₁') =
        (p : ℝ) ^ (2 * σ₁') * ((p : ℝ) ^ σ₁') ^ k := by
      rw [show ((k : ℝ) + 2) * σ₁' = 2 * σ₁' + (k : ℝ) * σ₁' by ring,
        Real.rpow_add hp_pos, mul_comm (k : ℝ) σ₁', Real.rpow_mul_natCast hp_pos.le]
    have hbase_ge : (2 : ℝ) ^ σ₁' ≤ (p : ℝ) ^ σ₁' :=
      Real.rpow_le_rpow zero_le_two hp2 (by linarith)
    have hpow_k : ((2 : ℝ) ^ σ₁') ^ k ≤ ((p : ℝ) ^ σ₁') ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) hbase_ge k
    have hprod_ge : (p : ℝ) ^ (2 * σ₁') * ((2 : ℝ) ^ σ₁') ^ k ≤
        ((k : ℝ) + 2) * (p : ℝ) ^ (((k : ℝ) + 2) * s.re) := by
      calc (p : ℝ) ^ (2 * σ₁') * ((2 : ℝ) ^ σ₁') ^ k
          ≤ (p : ℝ) ^ (2 * σ₁') * ((p : ℝ) ^ σ₁') ^ k :=
            mul_le_mul_of_nonneg_left hpow_k (Real.rpow_nonneg hp_pos.le _)
        _ = 1 * (p : ℝ) ^ (((k : ℝ) + 2) * σ₁') := by rw [one_mul, ← hsplit]
        _ ≤ ((k : ℝ) + 2) * (p : ℝ) ^ (((k : ℝ) + 2) * s.re) :=
            mul_le_mul hk_ge1 hpow_ge1 (Real.rpow_nonneg hp_pos.le _) (by linarith)
    calc 1 / (((k : ℝ) + 2) * (p : ℝ) ^ (((k : ℝ) + 2) * s.re))
        ≤ 1 / ((p : ℝ) ^ (2 * σ₁') * ((2 : ℝ) ^ σ₁') ^ k) := by gcongr
      _ = (1 / (p : ℝ) ^ (2 * σ₁')) * r ^ k := by
          dsimp only [r]
          rw [Real.rpow_neg zero_le_two, inv_pow, one_div, one_div, mul_inv]
  have hsummable_norm : Summable (fun k : ℕ ↦
      ‖1 / (((k + 1 + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 + 1 : ℕ) : ℂ) * z))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hgeom
  rw [← hsum0.tsum_eq]
  calc ‖∑' k : ℕ, 1 / (((k + 1 + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 + 1 : ℕ) : ℂ) * z))‖
      ≤ ∑' k : ℕ, ‖1 / (((k + 1 + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 + 1 : ℕ) : ℂ) * z))‖ :=
        norm_tsum_le_tsum_norm hsummable_norm
    _ ≤ ∑' k : ℕ, (1 / (p : ℝ) ^ (2 * σ₁')) * r ^ k :=
        Summable.tsum_le_tsum hdom hsummable_norm hgeom
    _ = (1 / (p : ℝ) ^ (2 * σ₁')) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
    _ = (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * (1 / (p : ℝ) ^ (2 * σ₁')) := by ring

/-! ### 2. Short-Interval Mean-Square Bounds for the Linear and Higher-Power Parts -/

private lemma integral_Icc_norm_prime_cpow_neg_sq_le {σ₁' : ℝ} (hσ₁' : 1 / 2 < σ₁')
    {T H Y yStar : ℝ} (hH : 1 ≤ H) (hYH : Y ≤ H) (hyStar : 2 ≤ yStar)
    {s : ℂ} (hs : σ₁' ≤ s.re) :
    (∫ τ in Icc T (T + H),
      ‖∑ p ∈ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime,
        (p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ ^ 2) ≤
      (20 * (2 * σ₁' / (2 * σ₁' - 1))) * H * yStar ^ (1 - 2 * σ₁') := by
  have hyStar_pos : 0 < yStar := by linarith
  have h2σ₁'_pos : 0 < 2 * σ₁' := by linarith
  have h2σ₁'m1_pos : 0 < 2 * σ₁' - 1 := by linarith
  set S : Finset ℕ := (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime
  by_cases hS : S = ∅
  · simp only [hS, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hyStar_pos.le _)
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  obtain ⟨p₀, hp₀⟩ := hSne
  have hp₀_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1
  set N : ℕ := ⌊Y⌋₊
  have hN1 : 1 ≤ N := by omega
  have hY_pos : 0 < Y := (Nat.floor_pos.mp hN1).trans_lt' zero_lt_one
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  set t₀ : ℝ := T + H / 2
  set a : ℕ → ℂ := fun n ↦ if n ∈ S then (n : ℂ) ^ (-(s + (t₀ : ℂ) * I)) else 0
  have hS_sub_Icc : S ⊆ Finset.Icc 1 N := fun p hp ↦ by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsum_dir : ∀ u : ℝ,
      (∑ p ∈ S, (p : ℂ) ^ (-(s + ((u + t₀ : ℝ) : ℂ) * I))) =
        ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I) := fun u ↦ by
    rw [← Finset.sum_subset hS_sub_Icc
      (fun n _ hn ↦ by simp only [a, hn, ↓reduceIte, zero_mul])]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    simp only [a, hp, ↓reduceIte]
    rw [← Complex.cpow_add _ _ hp_ne]
    congr 1; push_cast; ring
  have hshift :
      (∫ τ in Icc T (T + H),
        ‖∑ p ∈ S, (p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ ^ 2) =
      ∫ u in (-(H / 2))..(H / 2),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun τ : ℝ ↦ ‖∑ p ∈ S, (p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ ^ 2) t₀ (a := -(H / 2)) (b := H / 2)
    have ha_eq : -(H / 2) + t₀ = T := by dsimp only [t₀]; ring
    have hb_eq : H / 2 + t₀ = T + H := by dsimp only [t₀]; ring
    rw [ha_eq, hb_eq] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp only [hsum_dir u]
  have hcont_dir : Continuous (fun u : ℝ ↦
      ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) := by
    refine (continuous_pow 2).comp (Continuous.norm (continuous_finsetSum _ fun n hn ↦ ?_))
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne))
  have hhalf_le_full :
      (∫ u in (-(H / 2))..(H / 2),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2) ≤
      ∫ u in (-H)..H,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set
      (hcont_dir.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have ha_sq_sum : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤
      (2 * σ₁' / (2 * σ₁' - 1)) * yStar ^ (1 - 2 * σ₁') := by
    rw [← Finset.sum_subset hS_sub_Icc
      (fun n _ hn ↦ by simp only [a, hn, ↓reduceIte, norm_zero, sq, mul_zero])]
    calc ∑ p ∈ S, ‖a p‖ ^ 2
        ≤ ∑ p ∈ S, 1 / (p : ℝ) ^ (2 * σ₁') := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_prime := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
          simp only [a, hp, ↓reduceIte]
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
          have hre : (-(s + (t₀ : ℂ) * I)).re = -s.re := by simp
          rw [hre, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, one_div,
            ← Real.rpow_neg hp_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
      _ ≤ ∑ m ∈ Finset.Icc (⌊yStar⌋₊ + 1) N, 1 / (m : ℝ) ^ (2 * σ₁') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ ≤ (2 * σ₁' / (2 * σ₁' - 1)) * yStar ^ (1 - 2 * σ₁') :=
          sum_Icc_one_div_rpow_le (Nat.succ_le_succ (Nat.zero_le _)) hyStar_pos
            (by push_cast; exact Nat.lt_floor_add_one yStar) hσ₁'
  have hmv := RiemannZeta.integral_norm_dirichletSum_sq_le N a hH
  calc (∫ τ in Icc T (T + H), ‖∑ p ∈ S, (p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ ^ 2)
      = ∫ u in (-(H / 2))..(H / 2),
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := hshift
    _ ≤ ∫ u in (-H)..H,
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := hhalf_le_full
    _ ≤ 10 * (H + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hmv
    _ ≤ 10 * (H + H) * ((2 * σ₁' / (2 * σ₁' - 1)) * yStar ^ (1 - 2 * σ₁')) :=
        mul_le_mul (by linarith) ha_sq_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)
    _ = (20 * (2 * σ₁' / (2 * σ₁' - 1))) * H * yStar ^ (1 - 2 * σ₁') := by ring

private lemma one_sub_cpow_neg_mem_slitPlane {p : ℕ} (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re)
    (τ : ℝ) :
    1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : (-(s + (τ : ℂ) * I)).re = -s.re := by simp
  have hnorm_lt : ‖(p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ < 1 := by
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos), hre]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have habs := Complex.abs_re_le_norm ((p : ℂ) ^ (-(s + (τ : ℂ) * I)))
  rw [sub_re, one_re]; linarith [abs_le.mp habs]

private lemma integral_Icc_norm_prime_eulerLog_higher_sq_le {σ₁' : ℝ} (hσ₁' : 1 / 2 < σ₁')
    {T H Y yStar : ℝ} (hH : 1 ≤ H) (hyStar : 2 ≤ yStar)
    {s : ℂ} (hs : σ₁' ≤ s.re) :
    (∫ τ in Icc T (T + H),
      ‖∑ p ∈ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime,
        (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
          (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
      (((1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * (2 * σ₁' / (2 * σ₁' - 1))) ^ 2) *
        H * yStar ^ (1 - 2 * σ₁') := by
  have hyStar_pos : 0 < yStar := by linarith
  have h2σ₁'_pos : 0 < 2 * σ₁' := by linarith
  have h2σ₁'m1_pos : 0 < 2 * σ₁' - 1 := by linarith
  have hr_lt1 : (2 : ℝ) ^ (-σ₁') < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom_pos : 0 < (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ := inv_pos.mpr (by linarith)
  set S : Finset ℕ := (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime
  set C₀ : ℝ := (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * (2 * σ₁' / (2 * σ₁' - 1))
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hpt : ∀ τ : ℝ,
      ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
          (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2 ≤
        C₀ ^ 2 * yStar ^ (1 - 2 * σ₁') := fun τ ↦ by
    have hnorm_le :
        ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
            (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ≤
          C₀ * yStar ^ (1 - 2 * σ₁') :=
      calc ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
              (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖
          ≤ ∑ p ∈ S, ‖-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
              (p : ℂ) ^ (-(s + (τ : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S, (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * (1 / (p : ℝ) ^ (2 * σ₁')) :=
            Finset.sum_le_sum fun p hp ↦
              norm_eulerLog_sub_cpow_neg_le (Finset.mem_filter.mp hp).2.two_le hσ₁' hs τ
        _ = (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * ∑ p ∈ S, 1 / (p : ℝ) ^ (2 * σ₁') :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ *
              ∑ m ∈ Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊, 1 / (m : ℝ) ^ (2 * σ₁') :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ by positivity)) hgeom_pos.le
        _ ≤ C₀ * yStar ^ (1 - 2 * σ₁') :=
            (mul_le_mul_of_nonneg_left
              (sum_Icc_one_div_rpow_le (Nat.succ_le_succ (Nat.zero_le _)) hyStar_pos
                (by push_cast; exact Nat.lt_floor_add_one yStar) hσ₁') hgeom_pos.le).trans_eq
              (by dsimp only [C₀]; ring)
    have hsq :
        ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
            (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2 ≤
          C₀ ^ 2 * (yStar ^ (1 - 2 * σ₁')) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring)
    have hrpow_sq : (yStar ^ (1 - 2 * σ₁')) ^ 2 ≤ yStar ^ (1 - 2 * σ₁') := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hyStar_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    exact hsq.trans (mul_le_mul_of_nonneg_left hrpow_sq (sq_nonneg C₀))
  have hcont_f : Continuous (fun τ : ℝ ↦
      ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
          (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) := by
    refine (continuous_pow 2).comp (Continuous.norm (continuous_finsetSum _ fun p hp ↦ ?_))
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hcp : Continuous (fun τ : ℝ ↦ (p : ℂ) ^ (-(s + (τ : ℂ) * I))) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hp_ne)
    have hlog : Continuous (fun τ : ℝ ↦
        Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) :=
      Continuous.clog (continuous_const.sub hcp) fun τ ↦
        one_sub_cpow_neg_mem_slitPlane hp_prime (by linarith) τ
    exact hlog.neg.sub hcp
  have hvol : volume.real (Icc T (T + H)) = H := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  calc (∫ τ in Icc T (T + H),
        ‖∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
            (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2)
      ≤ ∫ _τ in Icc T (T + H), C₀ ^ 2 * yStar ^ (1 - 2 * σ₁') :=
        setIntegral_mono_on hcont_f.continuousOn.integrableOn_Icc
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun τ _ ↦ hpt τ
    _ = C₀ ^ 2 * H * yStar ^ (1 - 2 * σ₁') := by
        rw [setIntegral_const, smul_eq_mul, hvol]; ring

/-! ### 3. Main Short-Interval Mean-Square Tail Theorems -/

/-- **Short-interval prime-tail mean-square bound**: for every $\sigma'_1 > \frac{1}{2}$, there
exists $C > 0$ such that for all $T, H, Y, y^* \in \mathbb{R}$ with $1 \le H$, $Y \le H$,
$2 \le y^*$, and all $s \in \mathbb{C}$ with $\sigma'_1 \le \mathrm{Re}(s)$,
$\int_T^{T+H} \left\|\sum_{y^* < p \le Y} -\log(1 - p^{-(s + i\tau)})\right\|^2 \,\mathrm{d}\tau
\le C \cdot H \cdot (y^*)^{1 - 2\sigma'_1}$. -/
theorem exists_integral_norm_prime_eulerLog_tail_sq_le {σ₁' : ℝ} (hσ₁' : 1 / 2 < σ₁') :
    ∃ C : ℝ, 0 < C ∧ ∀ {T H Y yStar : ℝ} {s : ℂ},
      1 ≤ H → Y ≤ H → 2 ≤ yStar → σ₁' ≤ s.re →
      (∫ τ in Icc T (T + H),
        ‖∑ p ∈ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime,
          -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
        C * H * yStar ^ (1 - 2 * σ₁') := by
  have h2σ₁'_pos : 0 < 2 * σ₁' := by linarith
  have h2σ₁'m1_pos : 0 < 2 * σ₁' - 1 := by linarith
  have hr_lt1 : (2 : ℝ) ^ (-σ₁') < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom_pos : 0 < (1 - (2 : ℝ) ^ (-σ₁'))⁻¹ := inv_pos.mpr (by linarith)
  set C₁ : ℝ := 20 * (2 * σ₁' / (2 * σ₁' - 1))
  set C₂ : ℝ := ((1 - (2 : ℝ) ^ (-σ₁'))⁻¹ * (2 * σ₁' / (2 * σ₁' - 1))) ^ 2
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun {T H Y yStar s} hH hYH hyStar hs ↦ ?_⟩
  set S : Finset ℕ := (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime
  let f₁ : ℝ → ℂ := fun τ ↦ ∑ p ∈ S, (p : ℂ) ^ (-(s + (τ : ℂ) * I))
  let f₂ : ℝ → ℂ := fun τ ↦
    ∑ p ∈ S, (-Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I))) -
      (p : ℂ) ^ (-(s + (τ : ℂ) * I)))
  have hsum_split : ∀ τ : ℝ,
      (∑ p ∈ S, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) = f₁ τ + f₂ τ := fun τ ↦ by
    dsimp only [f₁, f₂]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcont_elem : ∀ p ∈ S, Continuous (fun τ : ℝ ↦ (p : ℂ) ^ (-(s + (τ : ℂ) * I))) :=
    fun p hp ↦ Continuous.const_cpow (by fun_prop)
      (Or.inl (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero))
  have hcont_f₁ : Continuous f₁ := continuous_finsetSum _ hcont_elem
  have hcont_f₂ : Continuous f₂ := by
    refine continuous_finsetSum _ fun p hp ↦ ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    refine (Continuous.clog (continuous_const.sub (hcont_elem p hp)) fun τ ↦ ?_).neg.sub
      (hcont_elem p hp)
    simpa only [Pi.sub_apply] using one_sub_cpow_neg_mem_slitPlane hp_prime (by linarith) τ
  have hint1 : IntegrableOn (fun τ : ℝ ↦ ‖f₁ τ‖ ^ 2) (Icc T (T + H)) :=
    ((continuous_pow 2).comp hcont_f₁.norm).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun τ : ℝ ↦ ‖f₂ τ‖ ^ 2) (Icc T (T + H)) :=
    ((continuous_pow 2).comp hcont_f₂.norm).continuousOn.integrableOn_Icc
  have hint_tot : IntegrableOn (fun τ : ℝ ↦ ‖f₁ τ + f₂ τ‖ ^ 2) (Icc T (T + H)) :=
    ((continuous_pow 2).comp (hcont_f₁.add hcont_f₂).norm).continuousOn.integrableOn_Icc
  have hint_sum : IntegrableOn (fun τ : ℝ ↦ 2 * ‖f₁ τ‖ ^ 2 + 2 * ‖f₂ τ‖ ^ 2) (Icc T (T + H)) :=
    (hint1.const_mul 2).add (hint2.const_mul 2)
  have hpt : ∀ τ : ℝ, ‖f₁ τ + f₂ τ‖ ^ 2 ≤ 2 * ‖f₁ τ‖ ^ 2 + 2 * ‖f₂ τ‖ ^ 2 := fun τ ↦ by
    have htri := norm_add_le (f₁ τ) (f₂ τ)
    nlinarith [norm_nonneg (f₁ τ), norm_nonneg (f₂ τ), norm_nonneg (f₁ τ + f₂ τ),
      sq_nonneg (‖f₁ τ‖ - ‖f₂ τ‖)]
  calc (∫ τ in Icc T (T + H),
        ‖∑ p ∈ S, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2)
      = ∫ τ in Icc T (T + H), ‖f₁ τ + f₂ τ‖ ^ 2 := by
        simp_rw [hsum_split]
    _ ≤ ∫ τ in Icc T (T + H), (2 * ‖f₁ τ‖ ^ 2 + 2 * ‖f₂ τ‖ ^ 2) :=
        setIntegral_mono_on hint_tot hint_sum measurableSet_Icc fun τ _ ↦ hpt τ
    _ = 2 * (∫ τ in Icc T (T + H), ‖f₁ τ‖ ^ 2) + 2 * (∫ τ in Icc T (T + H), ‖f₂ τ‖ ^ 2) := by
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C₁ * H * yStar ^ (1 - 2 * σ₁')) + 2 * (C₂ * H * yStar ^ (1 - 2 * σ₁')) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (integral_Icc_norm_prime_cpow_neg_sq_le hσ₁' hH hYH hyStar hs) zero_le_two)
          (mul_le_mul_of_nonneg_left
            (integral_Icc_norm_prime_eulerLog_higher_sq_le hσ₁' hH hyStar hs) zero_le_two)
    _ = (2 * C₁ + 2 * C₂) * H * yStar ^ (1 - 2 * σ₁') := by ring

/-- Phase-aligned disc-averaged prime-tail mean-square bound: for $s_0 \in \mathbb{C}$, $r \ge 0$
with $\overline{B}(s_0, r) \subseteq \mathcal{U}$, $R = \mathrm{enlargedDiscRadius}(s_0, r)$, and
$\sigma'_1 = \mathrm{Re}(s_0) - R > \frac{1}{2}$, there exists $c_4 > 0$ such that for all
$\delta \in (0, 1]$, $M : \mathrm{Finset}\ \mathbb{N}$, $\theta : \mathbb{N} \to \mathbb{R}$,
$y > 0$, $y^* \ge 2$ with $y^* \ge y \cdot \delta^{|M| (1 - 2\sigma'_1)^{-1}}$, and $1 \le H$,
$Y \le H$,
$\int_{C(\delta, M, T)} \iint_{\overline{B}(s_0, R)}
\left\|\sum_{y^* < p \le Y} -\log(1 - p^{-(s + i\tau)})\right\|^2 \,\mathrm{d}A(s)\,\mathrm{d}\tau
\le c_4 \delta^{|M|} y^{1 - 2\sigma'_1} H$. -/
theorem exists_setIntegral_phaseAlignSet_closedBall_prime_eulerLog_tail_sq_le
    {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r) (hD : closedBall s₀ r ⊆ critStrip) :
    let R := enlargedDiscRadius s₀ r
    let σ₁' := s₀.re - R
    ∃ c₄ : ℝ, 0 < c₄ ∧
      ∀ {δ y yStar T H Y : ℝ} {M : Finset ℕ} {θ : ℕ → ℝ},
        0 < δ → δ ≤ 1 → 0 < y → 2 ≤ yStar →
        y * δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹) ≤ yStar →
        1 ≤ H → Y ≤ H →
        (∫ τ in phaseAlignSet δ M θ T H,
          ∫ s in closedBall s₀ R,
            ‖∑ p ∈ (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime,
              -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2) ≤
          c₄ * δ ^ M.card * y ^ (1 - 2 * σ₁') * H := by
  dsimp only
  set R : ℝ := enlargedDiscRadius s₀ r
  set σ₁' : ℝ := s₀.re - R
  have hR_pos : 0 < R := enlargedDiscRadius_pos hr hD
  have hDR : closedBall s₀ R ⊆ critStrip := closedBall_enlargedDiscRadius_subset_critStrip hr hD
  have hσ₁' : 1 / 2 < σ₁' := ((closedBall_subset_critStrip_iff hR_pos.le).mp hDR).1
  obtain ⟨C, hC_pos, htail⟩ := exists_integral_norm_prime_eulerLog_tail_sq_le hσ₁'
  refine ⟨(volume.real (closedBall s₀ R) + 1) * C, by positivity,
    fun {δ y yStar T H Y M θ} hδ0 hδ1 hy hyStar hyStar_ge hH hYH ↦ ?_⟩
  set S : Finset ℕ := (Finset.Icc (⌊yStar⌋₊ + 1) ⌊Y⌋₊).filter Nat.Prime
  let F : ℂ → ℝ → ℝ := fun s τ ↦
    ‖∑ p ∈ S, -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ^ 2
  have hs_re_ge : ∀ s ∈ closedBall s₀ R, σ₁' ≤ s.re := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm] at hs
    have habs : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa only [sub_re] using Complex.abs_re_le_norm (s - s₀)
    have hle := habs.trans hs
    dsimp only [σ₁']; linarith [(abs_le.mp hle).1]
  have hF_cont : ContinuousOn (fun q : ℂ × ℝ ↦ F q.1 q.2)
      (closedBall s₀ R ×ˢ Icc T (T + H)) := by
    refine (continuous_pow 2).comp_continuousOn (ContinuousOn.norm
      (continuousOn_finsetSum _ fun p hp ↦ ?_))
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hcp : Continuous (fun q : ℂ × ℝ ↦ (p : ℂ) ^ (-(q.1 + (q.2 : ℂ) * I))) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hp_ne)
    refine ContinuousOn.neg (ContinuousOn.clog (continuousOn_const.sub hcp.continuousOn) ?_)
    rintro ⟨s, τ⟩ ⟨hs, _⟩
    exact one_sub_cpow_neg_mem_slitPlane hp_prime (by linarith [hs_re_ge s hs]) τ
  have hF_prod_int : Integrable (fun q : ℂ × ℝ ↦ F q.1 q.2)
      ((volume.restrict (closedBall s₀ R)).prod (volume.restrict (Icc T (T + H)))) := by
    rw [Measure.prod_restrict]
    exact hF_cont.integrableOn_compact ((isCompact_closedBall s₀ R).prod isCompact_Icc)
  have hF_prod_int_symm : Integrable (fun q : ℝ × ℂ ↦ F q.2 q.1)
      ((volume.restrict (Icc T (T + H))).prod (volume.restrict (closedBall s₀ R))) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun q hq ↦ ⟨(Set.mem_prod.mp hq).2, (Set.mem_prod.mp hq).1⟩)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall s₀ R))
  have : IsFiniteMeasure (volume.restrict (closedBall s₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Icc T (T + H))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have houter_int : IntegrableOn (fun τ : ℝ ↦ ∫ s in closedBall s₀ R, F s τ)
      (Icc T (T + H)) := hF_prod_int_symm.integral_prod_left
  have hsub_Icc : phaseAlignSet δ M θ T H ⊆ Icc T (T + H) := fun _ h ↦ (mem_phaseAlignSet.mp h).1
  have hstep1 :
      (∫ τ in phaseAlignSet δ M θ T H, ∫ s in closedBall s₀ R, F s τ) ≤
        ∫ τ in Icc T (T + H), ∫ s in closedBall s₀ R, F s τ :=
    setIntegral_mono_set houter_int
      (Eventually.of_forall fun τ ↦ setIntegral_nonneg measurableSet_closedBall
        fun _ _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub_Icc)
  have hswap :
      (∫ τ in Icc T (T + H), ∫ s in closedBall s₀ R, F s τ) =
        ∫ s in closedBall s₀ R, ∫ τ in Icc T (T + H), F s τ :=
    MeasureTheory.integral_integral_swap hF_prod_int_symm
  have hinner_int : IntegrableOn (fun s : ℂ ↦ ∫ τ in Icc T (T + H), F s τ)
      (closedBall s₀ R) := hF_prod_int.integral_prod_left
  have hstep2 :
      (∫ s in closedBall s₀ R, ∫ τ in Icc T (T + H), F s τ) ≤
        volume.real (closedBall s₀ R) * (C * H * yStar ^ (1 - 2 * σ₁')) := by
    calc (∫ s in closedBall s₀ R, ∫ τ in Icc T (T + H), F s τ)
        ≤ ∫ _s in closedBall s₀ R, (C * H * yStar ^ (1 - 2 * σ₁')) :=
          setIntegral_mono_on hinner_int (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            measurableSet_closedBall fun s hs ↦ htail hH hYH hyStar (hs_re_ge s hs)
      _ = volume.real (closedBall s₀ R) * (C * H * yStar ^ (1 - 2 * σ₁')) := by
          rw [setIntegral_const, smul_eq_mul]
  have hrpow_yStar : yStar ^ (1 - 2 * σ₁') ≤ δ ^ M.card * y ^ (1 - 2 * σ₁') := by
    have hbase_pos : 0 < y * δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹) :=
      mul_pos hy (Real.rpow_pos_of_pos hδ0 _)
    have h1m2σ₁'_ne : 1 - 2 * σ₁' ≠ 0 := by linarith
    calc yStar ^ (1 - 2 * σ₁')
        ≤ (y * δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹)) ^ (1 - 2 * σ₁') :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hyStar_ge (by linarith)
      _ = y ^ (1 - 2 * σ₁') * (δ ^ ((M.card : ℝ) * (1 - 2 * σ₁')⁻¹)) ^ (1 - 2 * σ₁') :=
          Real.mul_rpow hy.le (Real.rpow_nonneg hδ0.le _)
      _ = y ^ (1 - 2 * σ₁') * δ ^ ((M.card : ℝ) * ((1 - 2 * σ₁')⁻¹ * (1 - 2 * σ₁'))) := by
          rw [← Real.rpow_mul hδ0.le, mul_assoc]
      _ = δ ^ M.card * y ^ (1 - 2 * σ₁') := by
          rw [inv_mul_cancel₀ h1m2σ₁'_ne, mul_one, Real.rpow_natCast, mul_comm]
  have hvol_le : volume.real (closedBall s₀ R) ≤ volume.real (closedBall s₀ R) + 1 := by linarith
  calc (∫ τ in phaseAlignSet δ M θ T H, ∫ s in closedBall s₀ R, F s τ)
      ≤ ∫ τ in Icc T (T + H), ∫ s in closedBall s₀ R, F s τ := hstep1
    _ = ∫ s in closedBall s₀ R, ∫ τ in Icc T (T + H), F s τ := hswap
    _ ≤ volume.real (closedBall s₀ R) * (C * H * yStar ^ (1 - 2 * σ₁')) := hstep2
    _ ≤ (volume.real (closedBall s₀ R) + 1) * (C * H * (δ ^ M.card * y ^ (1 - 2 * σ₁'))) :=
        mul_le_mul hvol_le (mul_le_mul_of_nonneg_left hrpow_yStar (by positivity))
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) (by positivity)
    _ = ((volume.real (closedBall s₀ R) + 1) * C) * δ ^ M.card * y ^ (1 - 2 * σ₁') * H := by
        ring

end Papers.arxiv_2502_15364
