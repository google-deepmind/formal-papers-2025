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

public import Papers.arxiv_2502_15364.ShortDirichletPoly
public import Papers.arxiv_2502_15364.ZeroDensity

import Mathlib.Analysis.Complex.Exponential

/-!
# Unconditional Short-Interval Dirichlet Polynomial Approximation

This module formalizes Lemma 2.3 (`\label{lem:shortDirichletpoly uncond}`, lines 134–138 and
160–167) from Yoonbok Lee and Łukasz Pańkowski, *Universality of the zeta function in short
intervals* (`arXiv:2502.15364v1`, *The Ramanujan Journal*, 2025), under standard Lean axioms.

Using the Ingham–Titchmarsh zero-density estimate `exists_zetaZeroCountUpper_le` together with
a slowly varying abscissa $\sigma_0(T) = \frac{1}{2} + (\log T)^{-1/2}$, every sufficiently
large scale $T$ contains a zero-free short-interval block $[T_j, T_j + H_j]$ on which
`riemannZetaLog` admits the short Dirichlet polynomial approximation
$$
\mathcal{L}_\zeta(\sigma + it) = -\sum_{p \le Y_j} \log\left(1 - p^{-(\sigma + it)}\right)
  + O\left((\log T_j)^{1 + A(\frac{1}{2} - \sigma_1)} (\log \log T_j)^2\right)
$$
uniformly for $\sigma_1 \le \sigma \le 1$ and $T_j - 1 \le t - \widetilde{T} \le T_j + H_j + 1$,
where $Y_j = (\log T_j)^A$ and $H_j = (\log T_j)^B$.

## Main declarations

* `Papers.«arxiv-2502.15364».exists_zeroFree_block_shortDirichletPoly`: zero-free short-interval
  block version for an arbitrary center shift $t_0 \in \mathbb{R}$, also providing zero-freeness
  for `exp_riemannZetaLog_of_zeroFree` in Section 4.
* `Papers.«arxiv-2502.15364».exists_riemannZetaLog_shortDirichletPoly_uncond`: **Lemma 2.3**
  (`\label{lem:shortDirichletpoly uncond}`, generalized to $\widetilde{T} \in \mathbb{R}$).

## Formalization notes

None. (In the proof of Lemma 2.3 in `arXiv:2502.15364v1`, choosing $\sigma_0(T) = \frac{1}{2}
+ (\log T)^{-1/2}$ rather than fixed $\frac{1}{4} + \frac{\sigma_1}{2}$ preserves the exact
exponent $1 + A(\frac{1}{2} - \sigma_1)$ stated in Lemma 2.3.)
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Zero-Free Short-Interval Blocks via Ingham–Titchmarsh Zero Density -/

private lemma rpow_le_nat_pow_of_le {x a : ℝ} {K : ℕ} (hx : 1 ≤ x) (haK : a ≤ (K : ℝ)) :
    x ^ a ≤ x ^ K :=
  (Real.rpow_le_rpow_of_exponent_le hx haK).trans_eq (Real.rpow_natCast x K)

private lemma mul_pow_lt_exp_of_factorial_bound {C u : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hu : 0 < u) (hfac : C * (((n + 1).factorial : ℕ) : ℝ) < u) :
    C * u ^ n < Real.exp u := by
  have h1 := Real.pow_div_factorial_le_exp u hu.le (n + 1)
  have hfac_pos : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) := by positivity
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have h2 : u ^ (n + 1) ≤ (((n + 1).factorial : ℕ) : ℝ) * Real.exp u := by
    simpa [mul_comm] using (div_le_iff₀ hfac_pos).mp h1
  have h3 : (C * u ^ n) * u = C * u ^ (n + 1) := by rw [pow_succ]; ring
  have h4 : C * u ^ (n + 1) ≤ (C * (((n + 1).factorial : ℕ) : ℝ)) * Real.exp u := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hC
  have h5 : (C * (((n + 1).factorial : ℕ) : ℝ)) * Real.exp u < u * Real.exp u :=
    mul_lt_mul_of_pos_right hfac hexp_pos
  exact lt_of_mul_lt_mul_right (by linarith only [h3, h4, h5]) hu.le

private lemma exists_zeroFree_block_window {C_ZD σ₁ t₀ T u L : ℝ} {K : ℕ}
    (hC_ZD : 0 < C_ZD)
    (hZD : ∀ (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCountUpper σ T : ℝ) ≤ C_ZD * T ^ (3 / 2 - σ) * (Real.log T) ^ 5)
    (hσ₁_hi : σ₁ < 1) (hT_pos : 0 < T) (hlogT_eq : Real.log T = u ^ 2)
    (hu_ge10 : 10 ≤ u) (ht₀_bd : 4 * |t₀| + 100 ≤ T)
    (hL_ge4 : 4 ≤ L) (h6L_lt_T : 6 * L < T)
    (hlog3T_le : Real.log (3 * T) ≤ 2 * u ^ 2)
    (hL_le : L ≤ ((2 : ℝ) ^ (K + 1) + 4) * u ^ (2 * K))
    (hu_inv_le : u⁻¹ ≤ (σ₁ - 1 / 2) / 4)
    (hfac : 18 * C_ZD * ((2 : ℝ) ^ (K + 1) + 4) * 32 *
      ((((2 * K + 10) + 1).factorial : ℕ) : ℝ) < u) :
    ∃ T_blk ∈ Set.Icc T (2 * T),
      10 < T_blk + t₀ - L ∧ T_blk + t₀ + L < 3 * T ∧
      (∀ z : ℂ, 1 / 2 + u⁻¹ < z.re → z.re ≤ 1 →
        (T_blk + t₀ - L ≤ z.im ∧ z.im ≤ T_blk + t₀ + L) → riemannZeta z ≠ 0) := by
  have hu_pos : 0 < u := by linarith only [hu_ge10]
  set σ₀ : ℝ := 1 / 2 + u⁻¹
  have hσ₀_lo : 1 / 2 < σ₀ := by dsimp only [σ₀]; linarith only [inv_pos.mpr hu_pos]
  have hσ₀_hi : σ₀ < σ₁ := by dsimp only [σ₀]; linarith only [hu_inv_le, inv_pos.mpr hu_pos]
  have hσ₀_lt1 : σ₀ < 1 := hσ₀_hi.trans hσ₁_hi
  set M : ℕ := Nat.floor (T / (2 * L + 1))
  let c : ℕ → ℝ := fun k ↦ T + (k : ℝ) * (2 * L + 1) + L
  have hc_Icc : ∀ k ∈ Finset.range M, c k ∈ Set.Icc T (2 * T) := fun k hk ↦ by
    have hk_lt : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hM_le : (M : ℝ) ≤ T / (2 * L + 1) := Nat.floor_le (by positivity)
    have hprod : ((k : ℝ) + 1) * (2 * L + 1) ≤ T :=
      (mul_le_mul_of_nonneg_right hk_lt (by positivity)).trans
        ((le_div_iff₀ (by positivity)).mp hM_le)
    refine ⟨by dsimp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp only [c]; nlinarith⟩
  have hc_disj : ∀ k₁ k₂ : ℕ, k₁ < k₂ → c k₁ + t₀ + L < c k₂ + t₀ - L := fun k₁ k₂ hk ↦ by
    have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk
    dsimp only [c]; nlinarith
  have hc_im_bounds : ∀ k ∈ Finset.range M,
      10 < c k + t₀ - L ∧ c k + t₀ + L < 3 * T := fun k hk ↦ by
    have hk_Icc := hc_Icc k hk
    have ht₀_abs := abs_le.mp (show |t₀| ≤ (T - 100) / 4 by linarith only [ht₀_bd])
    refine ⟨?_, ?_⟩
    · have hlo : T ≤ c k - L := by dsimp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith only [hlo, ht₀_abs.1, hT_pos]
    · linarith only [hk_Icc.2, ht₀_abs.2, ht₀_bd, h6L_lt_T, hL_ge4]
  have hexists_zf : ∃ k ∈ Finset.range M, ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 →
      (c k + t₀ - L ≤ z.im ∧ z.im ≤ c k + t₀ + L) → riemannZeta z ≠ 0 := by
    by_contra hno; push Not at hno
    have hno' : ∀ k : ℕ, ∃ z : ℂ, k ∈ Finset.range M →
        σ₀ < z.re ∧ z.re ≤ 1 ∧ (c k + t₀ - L ≤ z.im ∧ z.im ≤ c k + t₀ + L) ∧
          riemannZeta z = 0 := fun k ↦ by
      by_cases hk : k ∈ Finset.range M
      · obtain ⟨z, hz1, hz2, hzim, hz0⟩ := hno k hk
        exact ⟨z, fun _ ↦ ⟨hz1, hz2, hzim, hz0⟩⟩
      · exact ⟨0, fun h ↦ absurd h hk⟩
    choose φ hφ using hno'
    have hφ_mem : ∀ k ∈ Finset.range M, φ k ∈ zetaZerosUpperOpen σ₀ (3 * T) := fun k hk ↦ by
      have hbd := hc_im_bounds k hk
      obtain ⟨hre1, _, hzim, hzeta⟩ := hφ k hk
      exact mem_zetaZerosUpperOpen.mpr
        ⟨hzeta, hre1, by linarith only [hbd.1, hzim.1], by linarith only [hbd.2, hzim.2]⟩
    have hφ_inj : Set.InjOn φ (Finset.range M) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := (hφ k₁ hk₁).2.2.1.2; have h2 := (hφ k₂ hk₂).2.2.1.1
        rw [heq] at h1; linarith only [h1, h2, hc_disj k₁ k₂ hlt]
      · have h1 := (hφ k₁ hk₁).2.2.1.1; have h2 := (hφ k₂ hk₂).2.2.1.2
        rw [heq] at h1; linarith only [h1, h2, hc_disj k₂ k₁ hgt]
    have hM_le_cnt : (M : ℝ) ≤ (zetaZeroCountUpper σ₀ (3 * T) : ℝ) := by
      exact_mod_cast (by
        simpa [Finset.card_range] using
          (Finset.card_le_card_of_injOn φ hφ_mem hφ_inj).trans
            (card_zetaZerosUpperOpen_le_zetaZeroCountUpper σ₀ (3 * T)))
    have hM_gt : T / (6 * L) < (M : ℝ) := by
      have h1 : T / (3 * L) ≤ T / (2 * L + 1) :=
        div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith only [hL_ge4])
      have h2 : T / (2 * L + 1) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : T / (6 * L) + 1 ≤ T / (3 * L) := by
        rw [← sub_nonneg, show T / (3 * L) - (T / (6 * L) + 1) = (T - 6 * L) / (6 * L) by
          field_simp; ring]
        exact div_nonneg (by linarith only [h6L_lt_T]) (by positivity)
      linarith only [h1, h2, h3]
    have hZD_bd : (zetaZeroCountUpper σ₀ (3 * T) : ℝ) ≤
        3 * C_ZD * T * Real.exp (-u) * (32 * u ^ 10) := by
      have h0 := hZD σ₀ (3 * T) hσ₀_lo.le hσ₀_lt1.le (by linarith only [h6L_lt_T, hL_ge4])
      have h3T_rpow : (3 * T) ^ (3 / 2 - σ₀) ≤ 3 * T * Real.exp (-u) := by
        have hexp_eq : 3 / 2 - σ₀ = 1 - u⁻¹ := by dsimp only [σ₀]; ring
        rw [hexp_eq, Real.mul_rpow (by norm_num) hT_pos.le]
        have h3_le : (3 : ℝ) ^ (1 - u⁻¹) ≤ 3 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (sub_le_self 1 (inv_pos.mpr hu_pos).le)).trans_eq (Real.rpow_one 3)
        have hT_eq : T ^ (1 - u⁻¹) = T * Real.exp (-u) := by
          rw [sub_eq_add_neg, Real.rpow_add hT_pos, Real.rpow_one, Real.rpow_def_of_pos hT_pos,
            hlogT_eq, show u ^ 2 * -u⁻¹ = -u by field_simp [hu_pos.ne']]
        rw [hT_eq]
        exact (mul_le_mul_of_nonneg_right h3_le (by positivity)).trans_eq (by ring)
      have hlog3T_nn : 0 ≤ Real.log (3 * T) :=
        Real.log_nonneg (by linarith only [h6L_lt_T, hL_ge4])
      have hlog_pow : (Real.log (3 * T)) ^ 5 ≤ 32 * u ^ 10 := by
        calc (Real.log (3 * T)) ^ 5 ≤ (2 * u ^ 2) ^ 5 := pow_le_pow_left₀ hlog3T_nn hlog3T_le 5
          _ = 32 * u ^ 10 := by ring
      calc (zetaZeroCountUpper σ₀ (3 * T) : ℝ)
          ≤ C_ZD * (3 * T) ^ (3 / 2 - σ₀) * (Real.log (3 * T)) ^ 5 := h0
        _ ≤ C_ZD * (3 * T * Real.exp (-u)) * (32 * u ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3T_rpow hC_ZD.le) hlog_pow
              (pow_nonneg hlog3T_nn 5) (by positivity)
        _ = 3 * C_ZD * T * Real.exp (-u) * (32 * u ^ 10) := by ring
    have hexp_lt : Real.exp u < (18 * C_ZD * ((2 : ℝ) ^ (K + 1) + 4) * 32) * u ^ (2 * K + 10) := by
      have hcomb : T / (6 * L) < 3 * C_ZD * T * Real.exp (-u) * (32 * u ^ 10) :=
        hM_gt.trans_le (hM_le_cnt.trans hZD_bd)
      have hmul : T / (6 * L) * (6 * L * Real.exp u / T) <
          (3 * C_ZD * T * Real.exp (-u) * (32 * u ^ 10)) * (6 * L * Real.exp u / T) :=
        mul_lt_mul_of_pos_right hcomb (by positivity)
      have hlhs : T / (6 * L) * (6 * L * Real.exp u / T) = Real.exp u := by
        field_simp [hT_pos.ne', (by linarith only [hL_ge4] : L ≠ 0)]
      have hrhs : (3 * C_ZD * T * Real.exp (-u) * (32 * u ^ 10)) * (6 * L * Real.exp u / T) =
          18 * C_ZD * L * 32 * u ^ 10 := by
        rw [Real.exp_neg]; field_simp [hT_pos.ne', (Real.exp_pos u).ne']; ring
      rw [hlhs, hrhs] at hmul
      calc Real.exp u < 18 * C_ZD * L * 32 * u ^ 10 := hmul
        _ ≤ 18 * C_ZD * (((2 : ℝ) ^ (K + 1) + 4) * u ^ (2 * K)) * 32 * u ^ 10 := by gcongr
        _ = (18 * C_ZD * ((2 : ℝ) ^ (K + 1) + 4) * 32) * u ^ (2 * K + 10) := by
            rw [pow_add]; ring
    exact absurd (mul_pow_lt_exp_of_factorial_bound (by positivity) hu_pos hfac)
      (not_lt.mpr hexp_lt.le)
  obtain ⟨k, hk_range, hk_zf⟩ := hexists_zf
  exact ⟨c k, hc_Icc k hk_range, (hc_im_bounds k hk_range).1, (hc_im_bounds k hk_range).2, hk_zf⟩

private lemma zeroFree_block_shortDirichletPoly_bound {C₁ C₂ σ₁ A B t₀ T T_blk u L : ℝ}
    (hC₁ : 0 < C₁)
    (hGS : ∀ {y t σ₀ σ : ℝ}, 2 ≤ y → y + 3 ≤ |t| → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      (∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0) →
      σ₀ < σ → σ ≤ 1 →
      let σ₁ := min (σ₀ + (Real.log y)⁻¹) ((σ + σ₀) / 2);
      ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))‖ ≤
        C₁ * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ))
    (hC₂ : 0 < C₂)
    (htail : ∀ {Y σ : ℝ}, 4 ≤ Y → σ₁ ≤ σ → σ ≤ 1 → ∀ t : ℝ,
      ‖(∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
          -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor Y), ((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))‖ ≤
        C₂ * (Y ^ (1 / 2 - σ) / Real.log Y))
    (hσ₁_lo : 1 / 2 < σ₁) (hσ₁_hi : σ₁ < 1) (hA : 0 < A) (hB : 0 < B)
    (hT_ge4 : 4 ≤ T) (hlogT_eq : Real.log T = u ^ 2) (hu_ge10 : 10 ≤ u)
    (hT_blk_lo : T ≤ T_blk) (hT_blk_hi : T_blk ≤ 2 * T) (hL_eq : L = (Real.log (2 * T)) ^ A +
      (Real.log (2 * T)) ^ B + 4)
    (hblk_im_lo : 10 < T_blk + t₀ - L) (hblk_im_hi : T_blk + t₀ + L < 3 * T)
    (hu_inv_le : u⁻¹ ≤ (σ₁ - 1 / 2) / 4)
    (hlogY_ge : 4 / (σ₁ - 1 / 2) ≤ A * Real.log (Real.log T_blk))
    (hY4 : 4 ≤ (Real.log T_blk) ^ A) (hlogll_ge3 : 3 ≤ Real.log (Real.log T_blk))
    (hzf : ∀ z : ℂ, 1 / 2 + u⁻¹ < z.re → z.re ≤ 1 →
      (T_blk + t₀ - L ≤ z.im ∧ z.im ≤ T_blk + t₀ + L) → riemannZeta z ≠ 0)
    {σ t : ℝ} (hσ_lo : σ₁ ≤ σ) (hσ_hi : σ ≤ 1)
    (ht_lo : T_blk - 1 ≤ t - t₀) (ht_hi : t - t₀ ≤ T_blk + (Real.log T_blk) ^ B + 1) :
    let Y := (Real.log T_blk) ^ A;
    ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
      ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
        -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
      (6 * C₁ * A ^ 2 * Real.exp (3 * A) + C₂ + 1) *
        (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log T_blk)) ^ 2 := by
  dsimp only
  have hu_pos : 0 < u := by linarith only [hu_ge10]
  have hT_pos : 0 < T := by linarith only [hT_ge4]
  have hT_blk_pos : 0 < T_blk := by linarith only [hT_pos, hT_blk_lo]
  have hlogT_blk_ge : Real.log T ≤ Real.log T_blk := Real.log_le_log hT_pos hT_blk_lo
  have hlogT_blk_le : Real.log T_blk ≤ Real.log (2 * T) :=
    Real.log_le_log hT_blk_pos hT_blk_hi
  have hlogT_ge100 : 100 ≤ Real.log T := by rw [hlogT_eq]; nlinarith only [hu_ge10]
  have hlogT_blk_pos : 0 < Real.log T_blk := by linarith only [hlogT_ge100, hlogT_blk_ge]
  have hlog2T_pos : 0 < Real.log (2 * T) := by linarith only [hlogT_blk_pos, hlogT_blk_le]
  set Y : ℝ := (Real.log T_blk) ^ A
  set H : ℝ := (Real.log T_blk) ^ B
  have hY_le_pow : Y ≤ (Real.log (2 * T)) ^ A :=
    Real.rpow_le_rpow hlogT_blk_pos.le hlogT_blk_le hA.le
  have hH_le_pow : H ≤ (Real.log (2 * T)) ^ B :=
    Real.rpow_le_rpow hlogT_blk_pos.le hlogT_blk_le hB.le
  have hY_nn : 0 ≤ (Real.log (2 * T)) ^ A := Real.rpow_nonneg hlog2T_pos.le _
  have hH_nn : 0 ≤ (Real.log (2 * T)) ^ B := Real.rpow_nonneg hlog2T_pos.le _
  have hL_ge4 : 4 ≤ L := by rw [hL_eq]; linarith only [hY_nn, hH_nn]
  have hYL : Y + 3 ≤ L := by rw [hL_eq]; linarith only [hY_le_pow, hH_nn]
  have hHL : H ≤ L := by rw [hL_eq]; linarith only [hH_le_pow, hY_nn]
  set σ₀ : ℝ := 1 / 2 + u⁻¹
  have hσ₀_lo : 1 / 2 < σ₀ := by dsimp only [σ₀]; linarith only [inv_pos.mpr hu_pos]
  have hσ₀_hi : σ₀ < σ₁ := by dsimp only [σ₀]; linarith only [hu_inv_le, hσ₁_lo]
  have hσ₀_lt1 : σ₀ < 1 := hσ₀_hi.trans hσ₁_hi
  have hlogY_eq : Real.log Y = A * Real.log (Real.log T_blk) := Real.log_rpow hlogT_blk_pos A
  have hlogY_ge' : 4 / (σ₁ - 1 / 2) ≤ Real.log Y := by rw [hlogY_eq]; exact hlogY_ge
  have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hlogY_ge'
  have ht_ge : T_blk + t₀ - 1 ≤ t := by linarith only [ht_lo]
  have ht_pos : 0 < t := by linarith only [ht_ge, hblk_im_lo, hL_ge4]
  have ht_gt_Y3 : Y + 3 ≤ |t| := by
    rw [abs_of_pos ht_pos]; linarith only [ht_ge, hblk_im_lo, hYL]
  have hzf_t : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ Y + 2 → riemannZeta z ≠ 0 := by
    intro z hz1 hz2 hzim
    obtain ⟨hzim1, hzim2⟩ := abs_le.mp hzim
    exact hzf z hz1 hz2
      ⟨by rw [hL_eq]; linarith only [hzim1, ht_lo, hY_le_pow, hH_nn],
       by rw [hL_eq]; linarith only [hzim2, ht_hi, hY_le_pow, hH_le_pow]⟩
  have hgs := hGS (by linarith only [hY4] : 2 ≤ Y) ht_gt_Y3 hσ₀_lo.le hσ₀_lt1 hzf_t
    (lt_of_lt_of_le hσ₀_hi hσ_lo) hσ_hi
  dsimp only at hgs
  have hσ_mid_eq : min (σ₀ + (Real.log Y)⁻¹) ((σ + σ₀) / 2) = σ₀ + (Real.log Y)⁻¹ := by
    refine min_eq_left ?_
    have hinv_Y : (Real.log Y)⁻¹ ≤ (σ₁ - 1 / 2) / 4 := by
      rw [inv_le_comm₀ hlogY_pos (by positivity)]
      calc ((σ₁ - 1 / 2) / 4)⁻¹ = 4 / (σ₁ - 1 / 2) := by field_simp
        _ ≤ Real.log Y := hlogY_ge'
    dsimp only [σ₀]
    linarith only [hu_inv_le, hσ_lo, hinv_Y, hσ₁_lo]
  rw [hσ_mid_eq] at hgs
  have hlog2T_le : Real.log (2 * T) ≤ 2 * u ^ 2 := by
    have h2T : 2 * T ≤ T ^ (2 : ℕ) := by rw [sq]; nlinarith only [hT_ge4]
    exact (Real.log_le_log (by positivity) h2T).trans_eq
      (by rw [Real.log_pow, hlogT_eq]; push_cast; ring)
  have hlogt_le : Real.log |t| ≤ 2 * Real.log T_blk := by
    rw [abs_of_pos ht_pos]
    have ht_le_sq : t ≤ T_blk ^ (2 : ℕ) := by
      have h3T_le : 3 * T + 1 ≤ T_blk ^ (2 : ℕ) := by rw [sq]; nlinarith only [hT_ge4, hT_blk_lo]
      linarith only [ht_hi, hblk_im_hi, hHL, h3T_le]
    exact (Real.log_le_log ht_pos ht_le_sq).trans_eq (by rw [Real.log_pow]; norm_num)
  have hYu_le : Y ^ u⁻¹ ≤ Real.exp (3 * A) := by
    rw [Real.rpow_def_of_pos (by linarith only [hY4]), hlogY_eq]
    refine Real.exp_le_exp.mpr ?_
    have hll_le : Real.log (Real.log T_blk) ≤ 3 * u := by
      have hl_le : Real.log T_blk ≤ 2 * u ^ 2 := hlogT_blk_le.trans hlog2T_le
      have hl_2u2 : Real.log (Real.log T_blk) ≤ Real.log (2 * u ^ 2) :=
        Real.log_le_log hlogT_blk_pos hl_le
      have hlog_mul : Real.log (2 * u ^ 2) = Real.log 2 + 2 * Real.log u := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      have hlogu : Real.log u ≤ u := Real.log_le_self hu_pos.le
      linarith only [hu_ge10, hl_2u2, hlog_mul, hlog2, hlogu]
    calc A * Real.log (Real.log T_blk) * u⁻¹ ≤ A * (3 * u) * u⁻¹ := by gcongr
      _ = 3 * A := by field_simp [hu_pos.ne']
  have hY_mono : Y ^ (1 / 2 - σ) ≤ (Real.log T_blk) ^ (A * (1 / 2 - σ₁)) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hY4] : 1 ≤ Y)
      (by linarith only [hσ_lo] : 1 / 2 - σ ≤ 1 / 2 - σ₁)).trans_eq
      (by dsimp only [Y]; rw [← Real.rpow_mul hlogT_blk_pos.le])
  have hlogT_split : (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) =
      Real.log T_blk * (Real.log T_blk) ^ (A * (1 / 2 - σ₁)) := by
    rw [Real.rpow_add hlogT_blk_pos, Real.rpow_one]
  have hgs_bd : C₁ * (Real.log |t| / (σ₀ + (Real.log Y)⁻¹ - σ₀) ^ 2) *
      Y ^ (σ₀ + (Real.log Y)⁻¹ - σ) ≤
      6 * C₁ * A ^ 2 * Real.exp (3 * A) * (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) *
        (Real.log (Real.log T_blk)) ^ 2 := by
    have hpow_split : Y ^ (σ₀ + (Real.log Y)⁻¹ - σ) =
        Real.exp 1 * (Y ^ u⁻¹ * Y ^ (1 / 2 - σ)) := by
      have hexp_eq : σ₀ + (Real.log Y)⁻¹ - σ = (Real.log Y)⁻¹ + (u⁻¹ + (1 / 2 - σ)) := by
        dsimp only [σ₀]; ring
      rw [hexp_eq, Real.rpow_add (by positivity), Real.rpow_add (by positivity),
        Real.rpow_def_of_pos (by positivity), mul_inv_cancel₀ hlogY_pos.ne']
    rw [show σ₀ + (Real.log Y)⁻¹ - σ₀ = (Real.log Y)⁻¹ by ring, inv_pow, div_inv_eq_mul,
      hpow_split, hlogY_eq, hlogT_split]
    have hexp1_le : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hl_le : C₁ * (Real.log |t| * (A * Real.log (Real.log T_blk)) ^ 2) *
        (Real.exp 1 * (Y ^ u⁻¹ * Y ^ (1 / 2 - σ))) ≤
        C₁ * ((2 * Real.log T_blk) * (A * Real.log (Real.log T_blk)) ^ 2) *
          (3 * (Real.exp (3 * A) * (Real.log T_blk) ^ (A * (1 / 2 - σ₁)))) := by
      gcongr
    exact hl_le.trans_eq (by ring)
  have htl := htail hY4 hσ_lo hσ_hi t
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    have : (1 : ℝ) < 4 / (σ₁ - 1 / 2) := (one_lt_div (by linarith only [hσ₁_lo])).mpr
      (by linarith only [hσ₁_hi])
    linarith only [hlogY_ge', this]
  have hlogT_sq_ge1 : 1 ≤ Real.log T_blk * (Real.log (Real.log T_blk)) ^ 2 := by
    nlinarith only [hlogT_blk_ge, hlogT_ge100, hlogll_ge3]
  have hrpow_nn : 0 ≤ (Real.log T_blk) ^ (A * (1 / 2 - σ₁)) :=
    Real.rpow_nonneg hlogT_blk_pos.le _
  have htl_bd : C₂ * (Y ^ (1 / 2 - σ) / Real.log Y) ≤
      C₂ * (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log T_blk)) ^ 2 := by
    have h1 : C₂ * (Y ^ (1 / 2 - σ) / Real.log Y) ≤
        C₂ * (Real.log T_blk) ^ (A * (1 / 2 - σ₁)) := by
      simpa [div_one] using (by gcongr : C₂ * (Y ^ (1 / 2 - σ) / Real.log Y) ≤
        C₂ * ((Real.log T_blk) ^ (A * (1 / 2 - σ₁)) / 1))
    refine h1.trans ?_; rw [hlogT_split]
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hrpow_nn hlogT_sq_ge1) hC₂.le).trans_eq
      (by ring)
  set S_vm : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor Y),
    ((ArithmeticFunction.vonMangoldt n : ℂ) /
      ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))
  set S_pr : ℂ := ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
    -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))
  have htri : ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - S_pr‖ ≤
      ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - S_vm‖ + ‖S_pr - S_vm‖ := by
    rw [← norm_neg (S_pr - S_vm)]
    simpa [sub_eq_add_neg, add_assoc] using
      norm_add_le (riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - S_vm) (S_vm - S_pr)
  have hterm_nn : 0 ≤ (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) *
      (Real.log (Real.log T_blk)) ^ 2 := by positivity
  linarith only [htri, hgs, hgs_bd, htl, htl_bd, hterm_nn]

private lemma exists_zeroFree_block_ge {σ₁ A B : ℝ} (hσ₁_lo : 1 / 2 < σ₁) (hσ₁_hi : σ₁ < 1)
    (hA : 0 < A) (hB : 0 < B) (t₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T_min : ℝ, Real.exp 100 ≤ T_min ∧ ∀ T : ℝ, T_min ≤ T →
      ∃ T_blk ∈ Set.Icc T (2 * T), ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ σ₀ < σ₁ ∧
        10 ≤ T_blk + t₀ - 1 ∧
        (∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 →
          (T_blk + t₀ - 1 ≤ z.im ∧
            z.im ≤ T_blk + t₀ + (Real.log T_blk) ^ B + 1) →
          riemannZeta z ≠ 0) ∧
        (∀ {σ t : ℝ}, σ₁ ≤ σ → σ ≤ 1 →
          T_blk - 1 ≤ t - t₀ → t - t₀ ≤ T_blk + (Real.log T_blk) ^ B + 1 →
          let Y := (Real.log T_blk) ^ A;
          ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
            ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
              -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
            C * (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) *
              (Real.log (Real.log T_blk)) ^ 2) := by
  obtain ⟨C_ZD, hC_ZD, hZD⟩ := exists_zetaZeroCountUpper_le
  obtain ⟨C₁, hC₁, hGS⟩ := exists_norm_riemannZetaLog_sub_vonMangoldt_sum_le
  obtain ⟨C₂, hC₂, htail⟩ := exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le_of_le hσ₁_lo
  set K : ℕ := Nat.ceil (max A B) + 1
  have hAK : A ≤ (K : ℝ) := (le_max_left A B).trans ((Nat.le_ceil _).trans (by
    dsimp only [K]; push_cast; linarith))
  have hBK : B ≤ (K : ℝ) := (le_max_right A B).trans ((Nat.le_ceil _).trans (by
    dsimp only [K]; push_cast; linarith))
  set C_poly : ℝ := 18 * C_ZD * ((2 : ℝ) ^ (K + 1) + 4) * 32
  let U₁ : ℝ := max 10 (4 / (σ₁ - 1 / 2))
  let U₂ : ℝ := max (Real.exp (2 / (A * (σ₁ - 1 / 2)))) ((4 : ℝ) ^ ((2 * A)⁻¹))
  let U₃ : ℝ := max (C_poly * (((2 * K + 11).factorial : ℕ) : ℝ) + 1)
    (6 * ((2 : ℝ) ^ (K + 1) + 4) * (((2 * K + 1).factorial : ℕ) : ℝ) + 1)
  let U₀ : ℝ := max U₁ (max U₂ U₃)
  let T_min : ℝ := max (Real.exp (U₀ ^ 2)) (4 * |t₀| + 100)
  have hU₀_ge10 : 10 ≤ U₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT_min_exp : Real.exp 100 ≤ T_min :=
    (Real.exp_le_exp.mpr (by nlinarith only [hU₀_ge10])).trans (le_max_left _ _)
  refine ⟨6 * C₁ * A ^ 2 * Real.exp (3 * A) + C₂ + 1, by positivity, T_min, hT_min_exp,
    fun T hT ↦ ?_⟩
  have hT_expU : Real.exp (U₀ ^ 2) ≤ T := (le_max_left _ _).trans hT
  have ht₀_bd : 4 * |t₀| + 100 ≤ T := (le_max_right _ _).trans hT
  have hT_exp100 : Real.exp 100 ≤ T := hT_min_exp.trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 100) hT_exp100
  have hT_ge4 : 4 ≤ T := by linarith only [Real.add_one_le_exp 100, hT_exp100]
  have hlogT_ge_sq : U₀ ^ 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_expU
  set u : ℝ := Real.sqrt (Real.log T)
  have hu_ge_U₀ : U₀ ≤ u := Real.le_sqrt_of_sq_le hlogT_ge_sq
  have hu_ge10 : 10 ≤ u := hU₀_ge10.trans hu_ge_U₀
  have hu_pos : 0 < u := by linarith only [hu_ge10]
  have hlogT_nn : 0 ≤ Real.log T := le_trans (sq_nonneg U₀) hlogT_ge_sq
  have hlogT_eq : Real.log T = u ^ 2 := (Real.sq_sqrt hlogT_nn).symm
  have hlogT_ge100 : 100 ≤ Real.log T := by rw [hlogT_eq]; nlinarith only [hu_ge10]
  have hlog2T_gt1 : 1 ≤ Real.log (2 * T) :=
    (by linarith only [hlogT_ge100] : (1 : ℝ) ≤ Real.log T).trans
      (Real.log_le_log hT_pos (by linarith only [hT_pos]))
  have hlog3T_le : Real.log (3 * T) ≤ 2 * u ^ 2 := by
    have h3T : 3 * T ≤ T ^ (2 : ℕ) := by rw [sq]; nlinarith only [hT_ge4]
    exact (Real.log_le_log (by positivity) h3T).trans_eq
      (by rw [Real.log_pow, hlogT_eq]; push_cast; ring)
  have hlog2T_le : Real.log (2 * T) ≤ 2 * u ^ 2 :=
    (Real.log_le_log (by positivity) (by linarith only [hT_pos])).trans hlog3T_le
  set L : ℝ := (Real.log (2 * T)) ^ A + (Real.log (2 * T)) ^ B + 4
  have hL_ge4 : 4 ≤ L := by
    have h1 := Real.rpow_nonneg (by linarith only [hlog2T_gt1]) A
    have h2 := Real.rpow_nonneg (by linarith only [hlog2T_gt1]) B
    dsimp only [L]; linarith only [h1, h2]
  have hL_le : L ≤ ((2 : ℝ) ^ (K + 1) + 4) * u ^ (2 * K) := by
    have hA_le : (Real.log (2 * T)) ^ A ≤ (2 * u ^ 2) ^ K :=
      (rpow_le_nat_pow_of_le hlog2T_gt1 hAK).trans
        (pow_le_pow_left₀ (by linarith only [hlog2T_gt1]) hlog2T_le K)
    have hB_le : (Real.log (2 * T)) ^ B ≤ (2 * u ^ 2) ^ K :=
      (rpow_le_nat_pow_of_le hlog2T_gt1 hBK).trans
        (pow_le_pow_left₀ (by linarith only [hlog2T_gt1]) hlog2T_le K)
    have hu_pow_ge1 : (1 : ℝ) ≤ u ^ (2 * K) := one_le_pow₀ (by linarith only [hu_ge10])
    have hpow_split : (2 * u ^ 2) ^ K = (2 : ℝ) ^ K * u ^ (2 * K) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 K]
    rw [hpow_split] at hA_le hB_le
    calc L ≤ (2 : ℝ) ^ K * u ^ (2 * K) + (2 : ℝ) ^ K * u ^ (2 * K) + 4 * u ^ (2 * K) := by
            dsimp only [L]; linarith only [hA_le, hB_le, hu_pow_ge1]
      _ = ((2 : ℝ) ^ (K + 1) + 4) * u ^ (2 * K) := by rw [pow_succ]; ring
  have hU₃_le : U₃ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
  have h6L_lt_T : 6 * L < T := by
    have hfac1 : (6 * ((2 : ℝ) ^ (K + 1) + 4)) * (((2 * K + 1).factorial : ℕ) : ℝ) < u := by
      have h1 : 6 * ((2 : ℝ) ^ (K + 1) + 4) * (((2 * K + 1).factorial : ℕ) : ℝ) + 1 ≤ u :=
        (le_max_right _ _).trans hU₃_le
      linarith only [h1]
    have hexp_u : 6 * L < Real.exp u :=
      (mul_le_mul_of_nonneg_left hL_le (by norm_num)).trans_lt
        ((mul_pow_lt_exp_of_factorial_bound (by positivity) hu_pos hfac1).trans_eq' (by ring))
    have hexp_T : Real.exp u ≤ T := by
      calc Real.exp u ≤ Real.exp (u ^ 2) := Real.exp_le_exp.mpr (by nlinarith only [hu_ge10])
        _ = T := by rw [← hlogT_eq, Real.exp_log hT_pos]
    exact hexp_u.trans_le hexp_T
  have hu_inv_le : u⁻¹ ≤ (σ₁ - 1 / 2) / 4 := by
    have hU : 4 / (σ₁ - 1 / 2) ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu_ge_U₀)
    rw [inv_le_comm₀ hu_pos (by linarith only [hσ₁_lo]),
      show ((σ₁ - 1 / 2) / 4)⁻¹ = 4 / (σ₁ - 1 / 2) by field_simp]
    exact hU
  have hfac2 : C_poly * ((((2 * K + 10) + 1).factorial : ℕ) : ℝ) < u := by
    have h1 : C_poly * (((2 * K + 11).factorial : ℕ) : ℝ) + 1 ≤ u :=
      (le_max_left _ _).trans hU₃_le
    linarith only [h1]
  obtain ⟨T_blk, hk_Icc, hblk_im_lo, hblk_im_hi, hzf⟩ := exists_zeroFree_block_window hC_ZD hZD
    hσ₁_hi hT_pos hlogT_eq hu_ge10 ht₀_bd hL_ge4 h6L_lt_T hlog3T_le hL_le hu_inv_le hfac2
  have hlogT_blk_ge : Real.log T ≤ Real.log T_blk := Real.log_le_log hT_pos hk_Icc.1
  have hlogT_blk_le : Real.log T_blk ≤ Real.log (2 * T) :=
    Real.log_le_log (lt_of_lt_of_le hT_pos hk_Icc.1) hk_Icc.2
  have hlogT_blk_pos : 0 < Real.log T_blk := by linarith only [hlogT_ge100, hlogT_blk_ge]
  have hU₂_le : U₂ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu_ge_U₀)
  have hY4 : 4 ≤ (Real.log T_blk) ^ A := by
    have h4A : (4 : ℝ) = ((4 : ℝ) ^ ((2 * A)⁻¹)) ^ (2 * A) := by
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hU4 : (4 : ℝ) ^ ((2 * A)⁻¹) ≤ u := (le_max_right _ _).trans hU₂_le
    calc (4 : ℝ) = ((4 : ℝ) ^ ((2 * A)⁻¹)) ^ (2 * A) := h4A
      _ ≤ u ^ (2 * A) := Real.rpow_le_rpow (by positivity) hU4 (by positivity)
      _ = (Real.log T) ^ A := by
          rw [Real.rpow_mul hu_pos.le,
            show u ^ (2 : ℝ) = u ^ (2 : ℕ) by norm_cast, ← hlogT_eq]
      _ ≤ (Real.log T_blk) ^ A := Real.rpow_le_rpow (by linarith only [hlogT_ge100])
          hlogT_blk_ge hA.le
  have hlogll_ge3 : 3 ≤ Real.log (Real.log T_blk) := by
    have hexp3 : Real.exp 3 < 100 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 100 := by norm_num
    exact (Real.le_log_iff_exp_le hlogT_blk_pos).mpr
      (hexp3.le.trans (by linarith only [hlogT_ge100, hlogT_blk_ge]))
  have hlogY_ge : 4 / (σ₁ - 1 / 2) ≤ A * Real.log (Real.log T_blk) := by
    have hU_exp : Real.exp (2 / (A * (σ₁ - 1 / 2))) ≤ u := (le_max_left _ _).trans hU₂_le
    have hsq : Real.exp (4 / (A * (σ₁ - 1 / 2))) ≤ Real.log T := by
      calc Real.exp (4 / (A * (σ₁ - 1 / 2))) = (Real.exp (2 / (A * (σ₁ - 1 / 2)))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hU_exp 2
        _ = Real.log T := hlogT_eq.symm
    have hll := (Real.le_log_iff_exp_le hlogT_blk_pos).mpr (hsq.trans hlogT_blk_ge)
    rw [div_le_iff₀ (by linarith only [hσ₁_lo])]
    rw [div_le_iff₀ (by positivity)] at hll
    linarith only [hll]
  have hH_le_L : (Real.log T_blk) ^ B + 1 ≤ L := by
    have h1 := Real.rpow_le_rpow hlogT_blk_pos.le hlogT_blk_le hB.le
    have h2 := Real.rpow_nonneg (by linarith only [hlog2T_gt1]) A
    dsimp only [L]; linarith only [h1, h2]
  refine ⟨T_blk, hk_Icc, 1 / 2 + u⁻¹, by linarith only [inv_pos.mpr hu_pos],
    by linarith only [hu_inv_le, hσ₁_lo], by linarith only [hblk_im_lo, hL_ge4],
    fun z hz1 hz2 hzim ↦ hzf z hz1 hz2 ⟨by linarith only [hzim.1, hL_ge4],
      by linarith only [hzim.2, hH_le_L]⟩, ?_⟩
  intro σ t hσ_lo hσ_hi ht_lo ht_hi
  exact zeroFree_block_shortDirichletPoly_bound hC₁ hGS hC₂ htail hσ₁_lo hσ₁_hi hA hB hT_ge4
    hlogT_eq hu_ge10 hk_Icc.1 hk_Icc.2 rfl hblk_im_lo hblk_im_hi hu_inv_le
    hlogY_ge hY4 hlogll_ge3 hzf hσ_lo hσ_hi ht_lo ht_hi

/-! ### 2. Main Unconditional Short Dirichlet Polynomial Theorems (Lemma 2.3) -/

/-- Unconditional zero-free short-interval block Dirichlet polynomial approximation for
`riemannZetaLog` with an arbitrary real imaginary shift $t_0 \in \mathbb{R}$, providing an
explicit increasing sequence $T_j \to \infty$ together with zero-free horizontal rectangles around
$[T_j + t_0 - 1,\, T_j + t_0 + H_j + 1]$ so that $\exp(\mathcal{L}_\zeta(z)) = \zeta(z)$ holds on
shifted closed discs. -/
theorem exists_zeroFree_block_shortDirichletPoly {σ₁ A B : ℝ}
    (hσ₁_lo : 1 / 2 < σ₁) (hσ₁_hi : σ₁ < 1) (hA : 0 < A) (hB : 0 < B) (t₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ → ℝ, StrictMono T ∧ Tendsto T atTop atTop ∧
      (∀ j : ℕ, Real.exp 10 ≤ T j) ∧
      (∀ j : ℕ, 10 ≤ T j + t₀ - 1) ∧
      (∀ j : ℕ, ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ σ₀ < σ₁ ∧
        ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 →
          (T j + t₀ - 1 ≤ z.im ∧ z.im ≤ T j + t₀ + (Real.log (T j)) ^ B + 1) →
          riemannZeta z ≠ 0) ∧
      (∀ j : ℕ, ∀ {σ t : ℝ}, σ₁ ≤ σ → σ ≤ 1 →
        T j - 1 ≤ t - t₀ → t - t₀ ≤ T j + (Real.log (T j)) ^ B + 1 →
        let Y := (Real.log (T j)) ^ A;
        ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
          ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
            -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
          C * (Real.log (T j)) ^ (1 + A * (1 / 2 - σ₁)) *
            (Real.log (Real.log (T j))) ^ 2) := by
  classical
  obtain ⟨C, hC, T_min, hT_min, hblk⟩ :=
    exists_zeroFree_block_ge hσ₁_lo hσ₁_hi hA hB t₀
  let P : ℝ → Prop := fun T_blk ↦
    ∃ σ₀ : ℝ, 1 / 2 < σ₀ ∧ σ₀ < σ₁ ∧ 10 ≤ T_blk + t₀ - 1 ∧
      (∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 →
        (T_blk + t₀ - 1 ≤ z.im ∧ z.im ≤ T_blk + t₀ + (Real.log T_blk) ^ B + 1) →
        riemannZeta z ≠ 0) ∧
      (∀ {σ t : ℝ}, σ₁ ≤ σ → σ ≤ 1 →
        T_blk - 1 ≤ t - t₀ → t - t₀ ≤ T_blk + (Real.log T_blk) ^ B + 1 →
        let Y := (Real.log T_blk) ^ A;
        ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
          ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
            -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
          C * (Real.log T_blk) ^ (1 + A * (1 / 2 - σ₁)) *
            (Real.log (Real.log T_blk)) ^ 2)
  have hstep : ∀ M : ℝ, ∃ T_blk : ℝ, M ≤ T_blk ∧ P T_blk := fun M ↦ by
    obtain ⟨T_blk, hIcc, σ₀, hσ₀_lo, hσ₀_hi, h10, hzf, happrox⟩ :=
      hblk (max T_min M) (le_max_left _ _)
    exact ⟨T_blk, (le_max_right T_min M).trans hIcc.1, σ₀, hσ₀_lo, hσ₀_hi, h10, hzf,
      fun h1 h2 h3 h4 ↦ happrox h1 h2 h3 h4⟩
  choose f hf_ge hf_P using hstep
  let Tseq : ℕ → ℝ := Nat.rec (f (max T_min 100)) fun _ prev ↦ f (max T_min (2 * prev + 1))
  have hTseq_min : ∀ j : ℕ, T_min ≤ Tseq j := fun j ↦ by
    cases j with
    | zero => exact (le_max_left T_min 100).trans (hf_ge _)
    | succ k => exact (le_max_left T_min _).trans (hf_ge _)
  have hTseq_P : ∀ j : ℕ, P (Tseq j) := fun j ↦ by
    cases j with
    | zero => exact hf_P _
    | succ k => exact hf_P _
  have hTseq_succ : ∀ j : ℕ, 2 * Tseq j + 1 ≤ Tseq (j + 1) := fun j ↦
    (le_max_right T_min (2 * Tseq j + 1)).trans (hf_ge _)
  have hTseq_pos : ∀ j : ℕ, 100 ≤ Tseq j := fun j ↦ by
    have := hT_min.trans (hTseq_min j); linarith [Real.add_one_le_exp 100]
  have hTseq_strict : StrictMono Tseq := strictMono_nat_of_lt_succ fun j ↦ by
    linarith [hTseq_pos j, hTseq_succ j]
  have hTseq_ge_lin : ∀ j : ℕ, (j : ℝ) + 100 ≤ Tseq j := fun j ↦ by
    induction j with
    | zero => simpa using hTseq_pos 0
    | succ k ih =>
      have := hTseq_succ k
      have hk := hTseq_pos k
      push_cast; linarith
  have hTseq_tendsto : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge_lin (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨C, hC, Tseq, hTseq_strict, hTseq_tendsto,
    fun j ↦ ((Real.exp_le_exp.mpr (by norm_num)).trans hT_min).trans (hTseq_min j),
    fun j ↦ (hTseq_P j).choose_spec.2.2.1,
    fun j ↦ let ⟨σ₀, h1, h2, _, h3, _⟩ := hTseq_P j; ⟨σ₀, h1, h2, h3⟩,
    fun j {σ t} h1 h2 h3 h4 ↦ (hTseq_P j).choose_spec.2.2.2.2 h1 h2 h3 h4⟩

/-- Unconditional short-interval Dirichlet polynomial approximation: for fixed
$\frac{1}{2} < \sigma_1 < 1$, $A, B > 0$, and $\widetilde{T} \in \mathbb{R}$, there exists a
strictly increasing sequence $T_j \to \infty$ such that
$$
\mathcal{L}_\zeta(\sigma + it) = -\sum_{p \le Y_j} \log\left(1 - p^{-(\sigma + it)}\right)
  + O\left((\log T_j)^{1 + A(\frac{1}{2} - \sigma_1)} (\log \log T_j)^2\right)
$$
for $\sigma_1 \le \sigma \le 1$, $Y_j = (\log T_j)^A$, $H_j = (\log T_j)^B$, and
$T_j - 1 \le t - \widetilde{T} \le T_j + H_j + 1$. -/
theorem exists_riemannZetaLog_shortDirichletPoly_uncond {σ₁ A B Ttilde : ℝ}
    (hσ₁_lo : 1 / 2 < σ₁) (hσ₁_hi : σ₁ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ → ℝ, StrictMono T ∧ Tendsto T atTop atTop ∧
      ∀ j : ℕ, ∀ {σ t : ℝ}, σ₁ ≤ σ → σ ≤ 1 →
        T j - 1 ≤ t - Ttilde → t - Ttilde ≤ T j + (Real.log (T j)) ^ B + 1 →
        let Y := (Real.log (T j)) ^ A;
        ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
          ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
            -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
          C * (Real.log (T j)) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log (T j))) ^ 2 := by
  obtain ⟨C, hC, T, hmono, htend, _, _, _, happrox⟩ :=
    exists_zeroFree_block_shortDirichletPoly hσ₁_lo hσ₁_hi hA hB Ttilde
  exact ⟨C, hC, T, hmono, htend, fun j {σ t} h1 h2 h3 h4 ↦ happrox j h1 h2 h3 h4⟩

end Papers.arxiv_2502_15364
