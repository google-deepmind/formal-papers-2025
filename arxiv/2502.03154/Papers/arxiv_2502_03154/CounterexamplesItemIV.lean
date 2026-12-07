module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Papers.arxiv_2502_03154.Theorem2Phase

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Papers.arxiv_2502_03154.Defs

/-!
# Counterexample to Lemma 17 Item IV (`lem:Re>`) Under `X * R < 1`

This module formalizes `Papers.arxiv_2502_03154.not_lemma_Re_gt_of_mul_lt_one`, showing that the
conclusions of `Papers.arxiv_2502_03154.lemma_Re_gt` (formalizing Lemma 17 `lem:Re>`,
`main.tex:864–875`, without the Theorem 2 hypotheses `hprod_house` at `main.tex:160` and
`hlimsup = ⊤` at `main.tex:169`) fail when the Cauchy–Schwarz condition `X * √(1 + R^2) < 1` is
replaced by `X * R < 1` (`main.tex:871`), even with `Re(α_{n,m}/b_{n,m}) ≤ -1/(2(1 - X*R))` and
`|Im(α_{n,m})| ≤ R |Re(α_{n,m})|`. The witness below uses `8^n` denominators on antidiagonals and
therefore omits and violates `hprod_house` and `hlimsup`; for the full-hypothesis refutations of
both Lemma 17 Item IV and Theorem 2 Remark Bullet 3 satisfying **all** standing hypotheses
(including `hprod_house` and `∀ D ≥ 1, hlimsup = ⊤`), see `CounterexamplesItemIVFull.lean`
(`not_lemma_Re_gt_full_of_mul_lt_one` and `not_thm_main2_remark_bullet3_of_mul_lt_one`).

With `X = 3/4` and `R = 1` (`X * R = 3/4 < 1 < (3/4)√2 = X √(1 + R^2)`), rows `1` and `2` are
complex conjugates from antidiagonal `5` onward with increasing partial-sum modulus, rows `m ≥ 3`
for `n ≥ 2` are negative integers, and `(b_{1, N+1}, α_{1, N+1})` on antidiagonal `N + 2` is
chosen inductively in `ℚ` so that `diagPartialProd α b (N + 1) = diagPartialProd α b N` for every
`N ≥ 4`. Hence `diagPartialProd α b N = diagPartialProd α b 4 = doubleProd α b` for all `N ≥ 4`,
refuting both the finite-fiber and eventual-separation conclusions of `lemma_Re_gt`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

private lemma four_pow_gt_sq_iv {n : ℕ} (hn : 1 ≤ n) : n ^ 2 < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by
      have hk1 : 1 ≤ k := hk
      nlinarith
    calc (k + 1) ^ 2 ≤ 4 * k ^ 2 := h1
      _ < 4 * 4 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 4 ^ (k + 1) := by ring

private lemma eight_pow_ge_add_sixteen_iv (k : ℕ) : k + 16 ≤ 8 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ j ih =>
    have hpos : 1 ≤ 8 ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
    calc j + 1 + 16 ≤ 8 * (j + 16) := by omega
      _ ≤ 8 * 8 ^ (j + 2) := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (j + 3) := by ring

private lemma norm_one_add_I_eq_sqrt_two_iv : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

private lemma norm_one_sub_I_eq_sqrt_two_iv : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

private lemma isIntegral_gaussian_iv (x y : ℤ) :
    IsIntegral ℤ ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hI : IsIntegral ℤ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp [Complex.I_sq]⟩
  exact (isIntegral_intCast (R := ℤ) (B := ℂ) x).add
    ((isIntegral_intCast (R := ℤ) (B := ℂ) y).mul hI)

private lemma two_nat_le_rpow_loglog_of_eight_pow {n : ℕ} {y : ℝ}
    (hn : 720 * 6 ^ 4 * 2 + 5 ≤ n)
    (hy_ge : ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) ≤ y) (hy_le : y ≤ (2 : ℝ) ^ (8 ^ (n + 1) + 1)) :
    ((2 * n : ℕ) : ℝ) ≤ y ^ (1 / (Real.log (Real.log y)) ^ (3 + (1 : ℝ))) := by
  have hn5 : 5 ≤ n := by omega
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  set u : ℝ := Real.log y
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two h2_le_exp1 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp1_le_8 : Real.exp 1 ≤ 8 := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hpow : (2 / 3 : ℝ) ^ 3 ≤ (Real.exp 1)⁻¹ := by
      calc (2 / 3 : ℝ) ^ 3 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hinv := inv_anti₀ (by norm_num) hpow
    rw [inv_inv] at hinv
    linarith [show ((2 / 3 : ℝ) ^ 3)⁻¹ < 8 by norm_num]
  have hu_ge : (1 / 2 : ℝ) * (8 : ℝ) ^ (n + 1) ≤ u := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hinv := inv_anti₀ (by norm_num) h1
        rw [Real.exp_neg, inv_inv] at hinv; linarith
      have hl := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at hl
    have hlu : ((8 ^ (n + 1) : ℕ) : ℝ) * Real.log 2 ≤ u := by
      have h := Real.log_le_log (by positivity) hy_ge
      simpa [u, Real.log_pow] using h
    push_cast at hlu
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) (n + 1)]
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hu_le : u ≤ Real.exp (6 * (n : ℝ)) := by
    have hlu : u ≤ ((8 ^ (n + 1) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_le_log hy_pos hy_le
      simpa [u, Real.log_pow] using h
    have hlog2_lt1 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have h1 : u ≤ (8 : ℝ) ^ (n + 2) := by
      push_cast at hlu
      have h8pos : (1 : ℝ) ≤ (8 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      have hpow_succ : (8 : ℝ) ^ (n + 2) = 8 * (8 : ℝ) ^ (n + 1) := by rw [pow_succ']
      nlinarith
    have h2 : (8 : ℝ) ^ (n + 2) ≤ Real.exp (3 * ((n : ℝ) + 2)) := by
      calc (8 : ℝ) ^ (n + 2) ≤ (Real.exp 3) ^ (n + 2) :=
            pow_le_pow_left₀ (by norm_num) h8_le_exp3 (n + 2)
        _ = Real.exp (3 * ((n : ℝ) + 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hnR5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr (by linarith)))
  have hlogu_pos : 0 < Real.log u := by
    have h4 : (4 : ℝ) ≤ u := by
      have : (8 : ℝ) ≤ (8 : ℝ) ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega : 1 ≤ n + 1)
      linarith
    exact lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      (Real.log_le_log (by norm_num) h4)
  have hlogu_le : Real.log u ≤ 6 * (n : ℝ) := by
    have h := Real.log_le_log hu_pos hu_le
    rwa [Real.log_exp] at h
  have h2n_le_div : ((2 * n : ℕ) : ℝ) ≤ u / (Real.log u) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hlogu_pos 4)]
    have hn6_le_u : (n : ℝ) ^ 6 / 720 ≤ u := by
      have hfact := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) 6
      have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [h6] at hfact
      have hexp_le : Real.exp (n : ℝ) ≤ (8 : ℝ) ^ n := by
        calc Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_le_8 n
      have h8_step : (8 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (8 : ℝ) ^ (n + 1) := by
        rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 8) n]
      exact hfact.trans (hexp_le.trans (h8_step.trans hu_ge))
    have hpow4 : (Real.log u) ^ 4 ≤ (6 * (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlogu_pos.le hlogu_le 4
    have hn_big : (720 * 6 ^ 4 * 2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 720 * 6 ^ 4 * 2 ≤ n)
    have hn5_nn : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
    have hdeg5 : 2 * 6 ^ 4 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 / 720 := by
      have hmul := mul_le_mul_of_nonneg_right hn_big hn5_nn
      linarith [show (n : ℝ) * (n : ℝ) ^ 5 = (n : ℝ) ^ 6 by ring]
    push_cast
    calc ((2 : ℝ) * (n : ℝ)) * (Real.log u) ^ 4
        ≤ ((2 : ℝ) * (n : ℝ)) * (6 * (n : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (mul_nonneg zero_le_two (Nat.cast_nonneg n))
      _ = 2 * 6 ^ 4 * (n : ℝ) ^ 5 := by ring
      _ ≤ (n : ℝ) ^ 6 / 720 := hdeg5
      _ ≤ u := hn6_le_u
  have hexp_le : u / (Real.log u) ^ 4 ≤ Real.exp (u / (Real.log u) ^ 4) := by
    linarith [Real.add_one_le_exp (u / (Real.log u) ^ 4)]
  rw [Real.rpow_def_of_pos hy_pos, mul_one_div]
  exact h2n_le_div.trans hexp_le

private def scaleIV (n : ℕ) : ℕ :=
  if n ≤ 3 then 3
  else if n = 4 then 100
  else 2 ^ (8 ^ (n + 1))

private lemma scaleIV_pos (n : ℕ) : 0 < scaleIV n := by
  dsimp only [scaleIV]; split_ifs <;> positivity

private def row1Re : ℕ → ℚ
  | 0 => 1
  | k + 1 => row1Re k - 1 / (2 * (scaleIV (k + 1) : ℚ))

private def row1Im : ℕ → ℚ
  | 0 => 0
  | k + 1 => row1Im k + 1 / (2 * (scaleIV (k + 1) : ℚ))

private def normSq1 (k : ℕ) : ℚ :=
  row1Re k ^ 2 + row1Im k ^ 2

private lemma row1Re_four : row1Re 4 = 99 / 200 := by
  norm_num [row1Re, scaleIV]

private lemma row1Im_four : row1Im 4 = 101 / 200 := by
  norm_num [row1Im, scaleIV]

private lemma sum_range_half_pow_lt (j : ℕ) :
    (∑ i ∈ Finset.range j, (1 / 2 : ℚ) ^ i) ≤ 2 := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have h : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℚ) ^ i =
        1 + (1 / 2 : ℚ) * ∑ i ∈ Finset.range k, (1 / 2 : ℚ) ^ i := by
      rw [Finset.sum_range_succ']
      simp [pow_succ', Finset.mul_sum, add_comm]
    rw [h]; linarith

private lemma row1_tail_sum_lt (j : ℕ) :
    (∑ i ∈ Finset.range j, (1 : ℚ) / (2 * (scaleIV (5 + i) : ℚ))) ≤ 1 / 200 := by
  have hterm : ∀ i ∈ Finset.range j,
      (1 : ℚ) / (2 * (scaleIV (5 + i) : ℚ)) ≤ (1 / 2 ^ 17 : ℚ) * (1 / 2 : ℚ) ^ i := by
    intro i _
    have hsc : scaleIV (5 + i) = 2 ^ (8 ^ (6 + i)) := by
      dsimp only [scaleIV]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show 5 + i + 1 = 6 + i by omega]
    have hexp : i + 16 ≤ 8 ^ (6 + i) := by
      have h1 := eight_pow_ge_add_sixteen_iv (4 + i)
      rw [show 4 + i + 2 = 6 + i by omega] at h1
      omega
    have hden : (2 : ℚ) ^ (i + 17) ≤ 2 * (scaleIV (5 + i) : ℚ) := by
      rw [hsc]
      have hp : (2 : ℕ) ^ (i + 16) ≤ 2 ^ (8 ^ (6 + i)) := Nat.pow_le_pow_right zero_lt_two hexp
      have hpQ : (2 : ℚ) ^ (i + 16) ≤ ((2 ^ (8 ^ (6 + i)) : ℕ) : ℚ) := by exact_mod_cast hp
      calc (2 : ℚ) ^ (i + 17) = 2 * (2 : ℚ) ^ (i + 16) := by rw [pow_succ]; ring
        _ ≤ 2 * ((2 ^ (8 ^ (6 + i)) : ℕ) : ℚ) := mul_le_mul_of_nonneg_left hpQ zero_le_two
    calc (1 : ℚ) / (2 * (scaleIV (5 + i) : ℚ))
        ≤ 1 / (2 : ℚ) ^ (i + 17) := one_div_le_one_div_of_le (by positivity) hden
      _ = (1 / 2 ^ 17 : ℚ) * (1 / 2 : ℚ) ^ i := by rw [pow_add, one_div_pow]; ring
  calc ∑ i ∈ Finset.range j, (1 : ℚ) / (2 * (scaleIV (5 + i) : ℚ))
      ≤ ∑ i ∈ Finset.range j, (1 / 2 ^ 17 : ℚ) * (1 / 2 : ℚ) ^ i := Finset.sum_le_sum hterm
    _ = (1 / 2 ^ 17 : ℚ) * ∑ i ∈ Finset.range j, (1 / 2 : ℚ) ^ i := (Finset.mul_sum ..).symm
    _ ≤ (1 / 2 ^ 17 : ℚ) * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_range_half_pow_lt j) (by norm_num)
    _ ≤ 1 / 200 := by norm_num

private lemma row1_re_im_bounds {k : ℕ} (hk : 4 ≤ k) :
    (98 / 200 : ℚ) ≤ row1Re k ∧ row1Re k ≤ 99 / 200 ∧
      (101 / 200 : ℚ) ≤ row1Im k ∧ row1Im k ≤ 102 / 200 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hre : row1Re (4 + j) =
      99 / 200 - ∑ i ∈ Finset.range j, 1 / (2 * (scaleIV (5 + i) : ℚ)) := by
    clear hk
    induction j with
    | zero => simp [row1Re_four]
    | succ m ih =>
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, row1Re, ih, Finset.sum_range_succ]
      have heq : 4 + m + 1 = 5 + m := by omega
      rw [heq]; ring
  have him : row1Im (4 + j) =
      101 / 200 + ∑ i ∈ Finset.range j, 1 / (2 * (scaleIV (5 + i) : ℚ)) := by
    clear hk hre
    induction j with
    | zero => simp [row1Im_four]
    | succ m ih =>
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, row1Im, ih, Finset.sum_range_succ]
      have heq : 4 + m + 1 = 5 + m := by omega
      rw [heq]; ring
  have hnn : 0 ≤ ∑ i ∈ Finset.range j, (1 : ℚ) / (2 * (scaleIV (5 + i) : ℚ)) :=
    Finset.sum_nonneg fun i _ ↦ by have := scaleIV_pos (5 + i); positivity
  have hle := row1_tail_sum_lt j
  rw [hre, him]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma normSq1_bounds {k : ℕ} (hk : 4 ≤ k) :
    (1 / 4 : ℚ) ≤ normSq1 k ∧ normSq1 k ≤ 1 := by
  obtain ⟨hre1, hre2, him1, him2⟩ := row1_re_im_bounds hk
  dsimp only [normSq1]
  have hsq1 : (98 / 200 : ℚ) ^ 2 + (101 / 200 : ℚ) ^ 2 ≤ row1Re k ^ 2 + row1Im k ^ 2 :=
    add_le_add (pow_le_pow_left₀ (by norm_num) hre1 2) (pow_le_pow_left₀ (by norm_num) him1 2)
  have hsq2 : row1Re k ^ 2 + row1Im k ^ 2 ≤ (99 / 200 : ℚ) ^ 2 + (102 / 200 : ℚ) ^ 2 :=
    add_le_add (pow_le_pow_left₀ (by linarith) hre2 2) (pow_le_pow_left₀ (by linarith) him2 2)
  exact ⟨by linarith, by linarith⟩

private lemma one_sub_normSq1_ratio_bounds {k : ℕ} (hk : 4 ≤ k) :
    (1 : ℚ) / (100 * (2 ^ (8 ^ (k + 2)) : ℚ)) ≤ 1 - normSq1 k / normSq1 (k + 1) ∧
      1 - normSq1 k / normSq1 (k + 1) ≤ (1 : ℚ) / (6 * (2 ^ (8 ^ (k + 2)) : ℚ)) := by
  have hsc : scaleIV (k + 1) = 2 ^ (8 ^ (k + 2)) := by
    dsimp only [scaleIV]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      show k + 1 + 1 = k + 2 by omega]
  set S : ℚ := (2 : ℚ) ^ (8 ^ (k + 2))
  have hS_ge : (1000 : ℚ) ≤ S := by
    have hp : 10 ≤ 8 ^ (k + 2) := by
      have : 8 ^ 2 ≤ 8 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : 1000 ≤ 2 ^ (8 ^ (k + 2)) :=
      (by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right zero_lt_two hp)
    dsimp only [S]
    exact_mod_cast h2
  have hS_pos : 0 < S := by linarith
  set d : ℚ := 1 / (2 * S)
  have hd_eq : (1 : ℚ) / (2 * (scaleIV (k + 1) : ℚ)) = d := by
    rw [hsc]; dsimp only [d, S]; push_cast; rfl
  have hd_pos : 0 < d := by positivity
  have hd_le : d ≤ 1 / 2000 := by
    dsimp only [d]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hre1, hre2, him1, him2⟩ := row1_re_im_bounds hk
  obtain ⟨hns1, hns2⟩ := normSq1_bounds (k := k + 1) (by omega)
  have hdiff_eq : normSq1 (k + 1) - normSq1 k =
      2 * d * (row1Im k - row1Re k) + 2 * d ^ 2 := by
    dsimp only [normSq1]; rw [row1Re, row1Im, hd_eq]; ring
  have him_sub_lo : (1 / 100 : ℚ) ≤ row1Im k - row1Re k := by linarith
  have him_sub_hi : row1Im k - row1Re k ≤ 1 / 50 := by linarith
  have hdiff_lo : (1 : ℚ) / (100 * S) ≤ normSq1 (k + 1) - normSq1 k := by
    have h1 : 2 * d * (1 / 100 : ℚ) ≤ 2 * d * (row1Im k - row1Re k) :=
      mul_le_mul_of_nonneg_left him_sub_lo (by positivity)
    have h2 : 2 * d * (1 / 100 : ℚ) = 1 / (100 * S) := by dsimp [d]; field_simp
    linarith [sq_nonneg d]
  have hdiff_hi : normSq1 (k + 1) - normSq1 k ≤ (1 : ℚ) / (24 * S) := by
    have h1 : 2 * d * (row1Im k - row1Re k) ≤ 2 * d * (1 / 50 : ℚ) :=
      mul_le_mul_of_nonneg_left him_sub_hi (by positivity)
    have h2 : 2 * d ^ 2 ≤ 2 * d * (1 / 2000 : ℚ) := by
      have := mul_le_mul_of_nonneg_left hd_le hd_pos.le; linarith
    have h3 : 2 * d * (1 / 50 : ℚ) + 2 * d * (1 / 2000 : ℚ) ≤ 1 / (24 * S) := by
      dsimp [d]; field_simp; norm_num
    linarith
  have hrat_eq : 1 - normSq1 k / normSq1 (k + 1) =
      (normSq1 (k + 1) - normSq1 k) / normSq1 (k + 1) := by
    field_simp [show normSq1 (k + 1) ≠ 0 by linarith]
  rw [hrat_eq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    calc (1 : ℚ) * normSq1 (k + 1) ≤ 1 * 1 := mul_le_mul_of_nonneg_left hns2 zero_le_one
      _ ≤ (normSq1 (k + 1) - normSq1 k) * (100 * S) := by
          have := mul_le_mul_of_nonneg_right hdiff_lo (by positivity : 0 ≤ 100 * S)
          rw [one_div_mul_cancel (by positivity)] at this
          linarith
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]
    calc (normSq1 (k + 1) - normSq1 k) * (6 * S)
        ≤ (1 / (24 * S)) * (6 * S) := mul_le_mul_of_nonneg_right hdiff_hi (by positivity)
      _ = 1 / 4 := by field_simp; norm_num
      _ ≤ 1 * normSq1 (k + 1) := by linarith

private def rowRealSumVal (pq : ℕ × ℕ) (m K : ℕ) : ℚ :=
  if K = 0 then 1
  else 1 - (pq.1 : ℚ) / (pq.2 : ℚ) -
    ∑ n ∈ Finset.Icc 2 K, (1 : ℚ) / (2 ^ (8 ^ (n + m + 1)) : ℚ)

private def col1Entry (m : ℕ) : ℕ × ℕ :=
  if _ : m ≤ 4 then (1, 2 ^ (8 ^ (m + 2)))
  else
    let R : ℚ := (normSq1 (m - 1) / normSq1 m) *
      ∏ j ∈ (Finset.Icc 3 (m - 1)).attach,
        (rowRealSumVal (col1Entry j.1) j.1 (m - j.1) /
         rowRealSumVal (col1Entry j.1) j.1 (m + 1 - j.1))
    if 0 < 1 - R then ((1 - R).num.natAbs, (1 - R).den)
    else (1, 2 ^ (8 ^ (m + 2)))
decreasing_by
  obtain ⟨_, hjm⟩ := Finset.mem_Icc.mp j.2
  omega

private lemma one_add_pow_le_one_add_two_mul {t : ℚ} {k : ℕ} (ht0 : 0 ≤ t)
    (htk : (k : ℚ) * t ≤ 1 / 2) :
    (1 + t) ^ k ≤ 1 + 2 * (k : ℚ) * t := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have htm : (m : ℚ) * t ≤ 1 / 2 := by
      have : (m : ℚ) ≤ (m + 1 : ℕ) := by push_cast; linarith
      nlinarith
    have ihm := ih htm
    have hmul : (1 + t) ^ (m + 1) = (1 + t) ^ m * (1 + t) := pow_succ _ m
    rw [hmul]
    have h1 : (1 + t) ^ m * (1 + t) ≤ (1 + 2 * (m : ℚ) * t) * (1 + t) :=
      mul_le_mul_of_nonneg_right ihm (by linarith)
    have h2 : (1 + 2 * (m : ℚ) * t) * (1 + t) =
        1 + (2 * (m : ℚ) + 1) * t + 2 * ((m : ℚ) * t) * t := by ring
    have h3 : 2 * ((m : ℚ) * t) * t ≤ t := by nlinarith
    have h4 : 1 + (2 * (m : ℚ) + 1) * t + t = 1 + 2 * ((m + 1 : ℕ) : ℚ) * t := by
      push_cast; ring
    linarith

private lemma sum_Icc_tail_real_le (m K : ℕ) :
    (∑ n ∈ Finset.Icc 2 K, (1 : ℚ) / (2 ^ (8 ^ (n + m + 1)) : ℚ)) ≤ 1 / 1000 := by
  have hsub : ∑ n ∈ Finset.Icc 2 K, (1 : ℚ) / (2 ^ (8 ^ (n + m + 1)) : ℚ) ≤
      ∑ i ∈ Finset.range K, (1 / 2 ^ 16 : ℚ) * (1 / 2 : ℚ) ^ i := by
    by_cases hK : K ≤ 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · have hbij : ∑ n ∈ Finset.Icc 2 K, (1 : ℚ) / (2 ^ (8 ^ (n + m + 1)) : ℚ) =
          ∑ i ∈ Finset.range (K - 1), (1 : ℚ) / (2 ^ (8 ^ (i + 2 + m + 1)) : ℚ) := by
        refine Finset.sum_nbij' (· - 2) (· + 2) ?_ ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; omega
        · intro _ _; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; congr 3; omega
      rw [hbij]
      calc ∑ i ∈ Finset.range (K - 1), (1 : ℚ) / (2 ^ (8 ^ (i + 2 + m + 1)) : ℚ)
          ≤ ∑ i ∈ Finset.range (K - 1), (1 / 2 ^ 16 : ℚ) * (1 / 2 : ℚ) ^ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hexp : i + 16 ≤ 8 ^ (i + 2 + m + 1) := by
              have h1 := eight_pow_ge_add_sixteen_iv (i + m + 1)
              rw [show i + m + 1 + 2 = i + 2 + m + 1 by omega] at h1
              omega
            have hden : (2 : ℚ) ^ (i + 16) ≤ (2 ^ (8 ^ (i + 2 + m + 1)) : ℚ) := by
              exact_mod_cast Nat.pow_le_pow_right zero_lt_two hexp
            calc (1 : ℚ) / (2 ^ (8 ^ (i + 2 + m + 1)) : ℚ)
                ≤ 1 / (2 : ℚ) ^ (i + 16) := one_div_le_one_div_of_le (by positivity) hden
              _ = (1 / 2 ^ 16 : ℚ) * (1 / 2 : ℚ) ^ i := by rw [pow_add, one_div_pow]; ring
        _ ≤ ∑ i ∈ Finset.range K, (1 / 2 ^ 16 : ℚ) * (1 / 2 : ℚ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ by positivity
  calc ∑ n ∈ Finset.Icc 2 K, (1 : ℚ) / (2 ^ (8 ^ (n + m + 1)) : ℚ)
      ≤ ∑ i ∈ Finset.range K, (1 / 2 ^ 16 : ℚ) * (1 / 2 : ℚ) ^ i := hsub
    _ = (1 / 2 ^ 16 : ℚ) * ∑ i ∈ Finset.range K, (1 / 2 : ℚ) ^ i := (Finset.mul_sum ..).symm
    _ ≤ (1 / 2 ^ 16 : ℚ) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_half_pow_lt K) (by norm_num)
    _ ≤ 1 / 1000 := by norm_num

private lemma col1Entry_spec (m : ℕ) (hm : 3 ≤ m) :
    1 ≤ (col1Entry m).1 ∧ 1 ≤ (col1Entry m).2 ∧
      ((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) ≤ 1 / (5 * (2 ^ (8 ^ (m + 1)) : ℚ)) ∧
      (5 ≤ m →
        let N := m - 1
        let R : ℚ := (normSq1 N / normSq1 (N + 1)) *
          ∏ j ∈ Finset.Icc 3 N,
            (rowRealSumVal (col1Entry j) j (N + 1 - j) /
             rowRealSumVal (col1Entry j) j (N + 2 - j))
        ((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) = 1 - R) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm4 : m ≤ 4
    · have hcol : col1Entry m = (1, 2 ^ (8 ^ (m + 2))) := by
        rw [col1Entry]; simp [hm4]
      rw [hcol]
      refine ⟨le_rfl, Nat.one_le_pow _ _ zero_lt_two, ?_, fun h5 ↦ by omega⟩
      have hexp : 8 ^ (m + 1) + 3 ≤ 8 ^ (m + 2) := by
        have h1 : 8 ^ (m + 1) * 8 = 8 ^ (m + 2) := (pow_succ 8 (m + 1)).symm
        have h2 : 1 ≤ 8 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hden : (5 : ℚ) * (2 ^ (8 ^ (m + 1)) : ℚ) ≤ (2 ^ (8 ^ (m + 2)) : ℚ) := by
        have hp : 2 ^ (8 ^ (m + 1) + 3) ≤ 2 ^ (8 ^ (m + 2)) :=
          Nat.pow_le_pow_right zero_lt_two hexp
        have hpQ : (2 : ℚ) ^ (8 ^ (m + 1) + 3) ≤ (2 ^ (8 ^ (m + 2)) : ℚ) := by exact_mod_cast hp
        calc (5 : ℚ) * (2 ^ (8 ^ (m + 1)) : ℚ)
            ≤ 8 * (2 ^ (8 ^ (m + 1)) : ℚ) := by
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ (8 ^ (m + 1) + 3) := by rw [pow_add]; norm_num; ring
          _ ≤ (2 ^ (8 ^ (m + 2)) : ℚ) := hpQ
      dsimp only
      push_cast
      exact one_div_le_one_div_of_le (by positivity) hden
    · have hm5 : 5 ≤ m := by omega
      set N : ℕ := m - 1
      have hN4 : 4 ≤ N := by omega
      have hm_eq : m = N + 1 := by omega
      set R : ℚ := (normSq1 N / normSq1 (N + 1)) *
        ∏ j ∈ Finset.Icc 3 N,
          (rowRealSumVal (col1Entry j) j (N + 1 - j) /
           rowRealSumVal (col1Entry j) j (N + 2 - j))
      have hfac_bounds : ∀ j ∈ Finset.Icc 3 N,
          1 ≤ rowRealSumVal (col1Entry j) j (N + 1 - j) /
            rowRealSumVal (col1Entry j) j (N + 2 - j) ∧
          rowRealSumVal (col1Entry j) j (N + 1 - j) /
            rowRealSumVal (col1Entry j) j (N + 2 - j) ≤
            1 + 2 / (2 ^ (8 ^ (N + 3)) : ℚ) := by
        intro j hj
        obtain ⟨hj3, hjN⟩ := Finset.mem_Icc.mp hj
        obtain ⟨_, hq_pos, hpq_le, _⟩ := ih j (by omega) hj3
        have hK1 : N + 1 - j ≠ 0 := by omega
        have hK2 : N + 2 - j ≠ 0 := by omega
        have hden_ge : (1 / 2 : ℚ) ≤ rowRealSumVal (col1Entry j) j (N + 2 - j) := by
          dsimp only [rowRealSumVal]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK2)]
          have hpq_small : ((col1Entry j).1 : ℚ) / ((col1Entry j).2 : ℚ) ≤ 1 / 10 := by
            have h1 : (2 : ℚ) ≤ (2 ^ (8 ^ (j + 1)) : ℚ) := by
              exact_mod_cast (by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 8) (by omega : 1 ≤ j + 1)
                have : 2 ≤ 2 ^ (8 ^ (j + 1)) := Nat.le_self_pow (by omega) 2
                exact this)
            exact hpq_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
          have htail := sum_Icc_tail_real_le j (N + 2 - j)
          linarith
        have hdiff : rowRealSumVal (col1Entry j) j (N + 1 - j) -
            rowRealSumVal (col1Entry j) j (N + 2 - j) = 1 / (2 ^ (8 ^ (N + 3)) : ℚ) := by
          dsimp only [rowRealSumVal]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hK2),
            show N + 2 - j = (N + 1 - j) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1 - j + 1),
            show N + 1 - j + 1 + j + 1 = N + 3 by omega]
          ring
        have hden_pos : 0 < rowRealSumVal (col1Entry j) j (N + 2 - j) := by linarith
        have hnum_ge : rowRealSumVal (col1Entry j) j (N + 2 - j) ≤
            rowRealSumVal (col1Entry j) j (N + 1 - j) := by
          have : 0 ≤ (1 : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ) := by positivity
          linarith
        constructor
        · exact (one_le_div hden_pos).mpr hnum_ge
        · have hrat : rowRealSumVal (col1Entry j) j (N + 1 - j) /
              rowRealSumVal (col1Entry j) j (N + 2 - j) =
              1 + (1 / (2 ^ (8 ^ (N + 3)) : ℚ)) /
                rowRealSumVal (col1Entry j) j (N + 2 - j) := by
            rw [← hdiff]; field_simp [hden_pos.ne']; ring
          rw [hrat]
          have hstep : (1 / (2 ^ (8 ^ (N + 3)) : ℚ)) /
              rowRealSumVal (col1Entry j) j (N + 2 - j) ≤
              2 / (2 ^ (8 ^ (N + 3)) : ℚ) := by
            rw [div_le_div_iff₀ hden_pos (by positivity)]
            calc (1 / (2 ^ (8 ^ (N + 3)) : ℚ)) * (2 ^ (8 ^ (N + 3)) : ℚ) = 1 :=
                  one_div_mul_cancel (by positivity)
              _ ≤ 2 * rowRealSumVal (col1Entry j) j (N + 2 - j) := by linarith
          linarith
      have hprod_ge : 1 ≤ ∏ j ∈ Finset.Icc 3 N,
          (rowRealSumVal (col1Entry j) j (N + 1 - j) /
           rowRealSumVal (col1Entry j) j (N + 2 - j)) :=
        Finset.one_le_prod₀ fun j hj ↦ (hfac_bounds j hj).1
      have hprod_le : (∏ j ∈ Finset.Icc 3 N,
          (rowRealSumVal (col1Entry j) j (N + 1 - j) /
           rowRealSumVal (col1Entry j) j (N + 2 - j))) ≤
          1 + 4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ) := by
        have hle1 : (∏ j ∈ Finset.Icc 3 N,
            (rowRealSumVal (col1Entry j) j (N + 1 - j) /
             rowRealSumVal (col1Entry j) j (N + 2 - j))) ≤
            (1 + 2 / (2 ^ (8 ^ (N + 3)) : ℚ)) ^ (N - 2) := by
          calc _ ≤ ∏ _j ∈ Finset.Icc 3 N, (1 + 2 / (2 ^ (8 ^ (N + 3)) : ℚ)) :=
                Finset.prod_le_prod₀ (fun j hj ↦ (by linarith [(hfac_bounds j hj).1]))
                  (fun j hj ↦ (hfac_bounds j hj).2)
            _ = (1 + 2 / (2 ^ (8 ^ (N + 3)) : ℚ)) ^ (N - 2) := by
                rw [Finset.prod_const, Nat.card_Icc, show N + 1 - 3 = N - 2 by omega]
        have hNt : ((N - 2 : ℕ) : ℚ) * (2 / (2 ^ (8 ^ (N + 3)) : ℚ)) ≤ 1 / 2 := by
          have h4N : 4 * N ≤ 2 ^ (8 ^ (N + 3)) := by
            have h1 : 4 * N ≤ 2 ^ (N + 2) := by
              have hlt : N < 2 ^ N := Nat.lt_two_pow_self
              calc 4 * N = 2 ^ 2 * N := by norm_num
                _ ≤ 2 ^ 2 * 2 ^ N := Nat.mul_le_mul_left _ hlt.le
                _ = 2 ^ (N + 2) := by rw [← pow_add, add_comm]
            have h2 : N + 2 ≤ 8 ^ (N + 3) := by
              have := eight_pow_ge_add_sixteen_iv (N + 1)
              rw [show N + 1 + 2 = N + 3 by omega] at this
              omega
            exact h1.trans (Nat.pow_le_pow_right zero_lt_two h2)
          have h4NQ : 4 * (N : ℚ) ≤ (2 ^ (8 ^ (N + 3)) : ℚ) := by exact_mod_cast h4N
          have hNm : ((N - 2 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.sub_le N 2
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        have hpow_le := one_add_pow_le_one_add_two_mul
          (by positivity : 0 ≤ 2 / (2 ^ (8 ^ (N + 3)) : ℚ)) hNt
        have hNm2 : 2 * ((N - 2 : ℕ) : ℚ) * (2 / (2 ^ (8 ^ (N + 3)) : ℚ)) ≤
            4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ) := by
          have hNm : ((N - 2 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.sub_le N 2
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      obtain ⟨hR1, hR2⟩ := one_sub_normSq1_ratio_bounds hN4
      have hNR_pos : 0 < normSq1 N / normSq1 (N + 1) := by
        obtain ⟨ha1, _⟩ := normSq1_bounds hN4
        obtain ⟨_, hb2⟩ := normSq1_bounds (k := N + 1) (by omega)
        positivity
      have hR_lo : 1 - 1 / (6 * (2 ^ (8 ^ (N + 2)) : ℚ)) ≤ R := by
        calc 1 - 1 / (6 * (2 ^ (8 ^ (N + 2)) : ℚ)) ≤ normSq1 N / normSq1 (N + 1) := by linarith
          _ = (normSq1 N / normSq1 (N + 1)) * 1 := (mul_one _).symm
          _ ≤ R := mul_le_mul_of_nonneg_left hprod_ge hNR_pos.le
      have hR_hi : R ≤ 1 - 1 / (200 * (2 ^ (8 ^ (N + 2)) : ℚ)) := by
        have hge1 : (1 : ℚ) ≤ (2 ^ (8 ^ (N + 2)) : ℚ) := by
          exact_mod_cast Nat.one_le_pow _ _ zero_lt_two
        have h100_pos : (1 : ℚ) ≤ 100 * (2 ^ (8 ^ (N + 2)) : ℚ) := by linarith
        have hsub_nn : 0 ≤ 1 - 1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ)) :=
          sub_nonneg.mpr (div_le_one_of_le₀ h100_pos (by positivity))
        have hmul_le : R ≤ (1 - 1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ))) *
            (1 + 4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ)) :=
          mul_le_mul (by linarith) hprod_le (by linarith) hsub_nn
        have hcross : 4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ) ≤
            1 / (200 * (2 ^ (8 ^ (N + 2)) : ℚ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow_eq : (2 ^ (8 ^ (N + 3)) : ℚ) = ((2 ^ (8 ^ (N + 2)) : ℚ)) ^ 8 := by
            norm_cast; rw [← pow_mul, pow_succ]
          have h800 : 800 * (N : ℚ) ≤ ((2 ^ (8 ^ (N + 2)) : ℚ)) ^ 7 := by
            have h1 : 800 * N ≤ 2 ^ (8 ^ (N + 2)) := by
              have hN_pow : 800 * N ≤ 2 ^ (N + 10) := by
                have hlt : N < 2 ^ N := Nat.lt_two_pow_self
                calc 800 * N ≤ 2 ^ 10 * N := Nat.mul_le_mul_right N (by decide)
                  _ ≤ 2 ^ 10 * 2 ^ N := Nat.mul_le_mul_left _ hlt.le
                  _ = 2 ^ (N + 10) := by rw [← pow_add, add_comm]
              have hexp : N + 10 ≤ 8 ^ (N + 2) := by
                have := eight_pow_ge_add_sixteen_iv N
                omega
              exact hN_pow.trans (Nat.pow_le_pow_right zero_lt_two hexp)
            have h1Q : 800 * (N : ℚ) ≤ (2 ^ (8 ^ (N + 2)) : ℚ) := by exact_mod_cast h1
            calc 800 * (N : ℚ) ≤ (2 ^ (8 ^ (N + 2)) : ℚ) := h1Q
              _ = (2 ^ (8 ^ (N + 2)) : ℚ) * 1 ^ 6 := by ring
              _ ≤ (2 ^ (8 ^ (N + 2)) : ℚ) * ((2 ^ (8 ^ (N + 2)) : ℚ)) ^ 6 :=
                  mul_le_mul_of_nonneg_left (one_le_pow₀ hge1) (by positivity)
              _ = ((2 ^ (8 ^ (N + 2)) : ℚ)) ^ 7 := by ring
          rw [hpow_eq]
          calc 4 * (N : ℚ) * (200 * (2 ^ (8 ^ (N + 2)) : ℚ))
              = (800 * (N : ℚ)) * (2 ^ (8 ^ (N + 2)) : ℚ) := by ring
            _ ≤ ((2 ^ (8 ^ (N + 2)) : ℚ)) ^ 7 * (2 ^ (8 ^ (N + 2)) : ℚ) :=
                mul_le_mul_of_nonneg_right h800 (by positivity)
            _ = 1 * ((2 ^ (8 ^ (N + 2)) : ℚ)) ^ 8 := by ring
        have hpos_eps : 0 ≤ (1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ))) *
            (4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ)) := by positivity
        have hexpand : (1 - 1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ))) *
              (1 + 4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ)) =
            1 - 1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ)) +
              4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ) -
              (1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ))) *
                (4 * (N : ℚ) / (2 ^ (8 ^ (N + 3)) : ℚ)) := by ring
        have h200 : 1 / (100 * (2 ^ (8 ^ (N + 2)) : ℚ)) =
            2 * (1 / (200 * (2 ^ (8 ^ (N + 2)) : ℚ))) := by ring
        linarith
      have h1R_pos : 0 < 1 - R := by
        have : 0 < 1 / (200 * (2 ^ (8 ^ (N + 2)) : ℚ)) := by positivity
        linarith
      have hR_eq : (normSq1 (m - 1) / normSq1 m) *
          ∏ j ∈ (Finset.Icc 3 (m - 1)).attach,
            (rowRealSumVal (col1Entry j.1) j.1 (m - j.1) /
             rowRealSumVal (col1Entry j.1) j.1 (m + 1 - j.1)) = R := by
        have hattach :
            (∏ j ∈ (Finset.Icc 3 (m - 1)).attach,
              (rowRealSumVal (col1Entry j.1) j.1 (m - j.1) /
               rowRealSumVal (col1Entry j.1) j.1 (m + 1 - j.1))) =
            ∏ j ∈ Finset.Icc 3 N,
              (rowRealSumVal (col1Entry j) j (N + 1 - j) /
               rowRealSumVal (col1Entry j) j (N + 2 - j)) := by
          rw [show m - 1 = N by rfl, Finset.prod_attach (Finset.Icc 3 N)
            (fun j ↦ rowRealSumVal (col1Entry j) j (m - j) /
              rowRealSumVal (col1Entry j) j (m + 1 - j))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [show m - j = N + 1 - j by omega, show m + 1 - j = N + 2 - j by omega]
        rw [hattach]
        dsimp only [R]
        rw [show m - 1 = N by rfl, show m = N + 1 by omega]
      have hcol_eq : col1Entry m = ((1 - R).num.natAbs, (1 - R).den) := by
        rw [col1Entry]
        simp only [hm4, ↓reduceDIte]
        rw [hR_eq]
        simp [h1R_pos]
      rw [hcol_eq]
      have hnum_pos : 0 < (1 - R).num := Rat.num_pos.mpr h1R_pos
      have hrat_eq : (((1 - R).num.natAbs : ℚ) / ((1 - R).den : ℚ)) = 1 - R := by
        have hcastZ : ((1 - R).num.natAbs : ℤ) = (1 - R).num := Int.natAbs_of_nonneg hnum_pos.le
        have hcast : ((1 - R).num.natAbs : ℚ) = ((1 - R).num : ℚ) := by
          rw [← Int.cast_natCast ((1 - R).num.natAbs), hcastZ]
        calc (((1 - R).num.natAbs : ℚ) / ((1 - R).den : ℚ))
            = ((1 - R).num : ℚ) / ((1 - R).den : ℚ) := by rw [hcast]
          _ = 1 - R := Rat.num_div_den (1 - R)
      refine ⟨by omega, (1 - R).pos, ?_, fun _ ↦ ?_⟩
      · rw [hrat_eq, show m + 1 = N + 2 by omega]
        have h6 : 1 / (6 * (2 ^ (8 ^ (N + 2)) : ℚ)) ≤ 1 / (5 * (2 ^ (8 ^ (N + 2)) : ℚ)) :=
          one_div_le_one_div_of_le (by positivity) (by
            have : (0 : ℚ) ≤ (2 ^ (8 ^ (N + 2)) : ℚ) := by positivity
            linarith)
        linarith
      · exact hrat_eq

/-- Explicit counterexample in the Cauchy–Schwarz gap `X * R < 1 < X * √(1 + R^2)` refuting the
conclusions of the `hprod_house`/`hlimsup`-free theorem `lemma_Re_gt` (formalizing Lemma 17 Item IV
`lem:Re>`, `main.tex:864–875`, without `hprod_house` or `hlimsup`): with `X = 3/4` and `R = 1`
(`X * R = 3/4 < 1 < (3/4)√2`), every integrality, non-vanishing, monotonicity, polynomial growth,
antidiagonal sum, row-sum, real-part, and sector hypothesis of `lemma_Re_gt` holds, yet
`diagPartialProd α b N = diagPartialProd α b 4 = doubleProd α b` for all `N ≥ 4`. Note that this
`8^n`-scaled witness omits and violates `hprod_house` (`main.tex:160`) and `hlimsup = ⊤`
(`main.tex:169`); for full-hypothesis counterexamples satisfying both `hprod_house` and
`∀ D ≥ 1, hlimsup = ⊤`, see `Papers.arxiv_2502_03154.not_lemma_Re_gt_full_of_mul_lt_one` and
`Papers.arxiv_2502_03154.not_thm_main2_remark_bullet3_of_mul_lt_one`. -/
theorem not_lemma_Re_gt_of_mul_lt_one :
    ∃ (X R : ℝ) (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ),
      0 ≤ X ∧ X < 1 ∧ 1 ≤ R ∧ R < 1 / X ∧ 1 < X * Real.sqrt (1 + R ^ 2) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - X * R)) ∧
          |(α n m).im| ≤ R * |(α n m).re|) ∧
      (∀ N : ℕ, 4 ≤ N → diagPartialProd α b N = diagPartialProd α b 4) ∧
      doubleProd α b = diagPartialProd α b 4 ∧
      ¬ (∀ z : ℂ, {N : ℕ | 1 ≤ N ∧ diagPartialProd α b N = z}.Finite) ∧
      ¬ (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → diagPartialProd α b N ≠ doubleProd α b) := by
  let b : ℕ → ℕ → ℕ := fun n m ↦
    if m = 2 ∧ n = 3 then 103
    else if 3 ≤ m ∧ n = 1 then (col1Entry m).1
    else 1
  let α : ℕ → ℕ → ℂ := fun n m ↦
    if m = 1 then -((scaleIV n : ℂ) * (1 + Complex.I))
    else if m = 2 then
      if n ≤ 2 then -((3 : ℂ) * (1 - Complex.I))
      else if n = 3 then -((300 : ℂ) * (1 - Complex.I))
      else -(((2 ^ (8 ^ (n + 2)) : ℕ) : ℂ) * (1 - Complex.I))
    else if n = 1 then -(((col1Entry m).2 : ℕ) : ℂ)
    else -(((2 ^ (8 ^ (n + m + 1)) : ℕ) : ℂ))
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb1 : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m := by
    intro n m _ hm
    dsimp only [b]
    split_ifs with h1 h2
    · omega
    · exact (col1Entry_spec m (by omega)).1
    · exact le_rfl
  have hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m) := by
    intro n m _ hm
    dsimp only [α]
    split_ifs with h1 h2 h3 h4
    · have heq : -((scaleIV n : ℂ) * (1 + Complex.I)) =
          ((-(scaleIV n : ℤ) : ℤ) : ℂ) + ((-(scaleIV n : ℤ) : ℤ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact isIntegral_gaussian_iv _ _
    · have heq : -((3 : ℂ) * (1 - Complex.I)) =
          ((-3 : ℤ) : ℂ) + ((3 : ℤ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]; exact isIntegral_gaussian_iv _ _
    · have heq : -((300 : ℂ) * (1 - Complex.I)) =
          ((-300 : ℤ) : ℂ) + ((300 : ℤ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]; exact isIntegral_gaussian_iv _ _
    · have heq : -(((2 ^ (8 ^ (n + 2)) : ℕ) : ℂ) * (1 - Complex.I)) =
          ((-(2 ^ (8 ^ (n + 2)) : ℤ) : ℤ) : ℂ) +
            (((2 ^ (8 ^ (n + 2)) : ℤ) : ℤ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]; exact isIntegral_gaussian_iv _ _
    · have heq : -(((col1Entry m).2 : ℕ) : ℂ) = ((-(col1Entry m).2 : ℤ) : ℂ) := by push_cast; ring
      rw [heq]; exact isIntegral_intCast _
    · have heq : -(((2 ^ (8 ^ (n + m + 1)) : ℕ) : ℂ)) =
          ((-(2 ^ (8 ^ (n + m + 1)) : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [heq]; exact isIntegral_intCast _
  have hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0 := by
    intro n m hn hm h0
    have hre := congrArg Complex.re h0
    dsimp only [α] at hre
    split_ifs at hre with h1 h2 h3 h4
    · simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.add_re,
        Complex.one_re, Complex.I_re, add_zero, Complex.natCast_im, Complex.add_im,
        Complex.one_im, Complex.I_im, zero_mul, sub_zero, mul_one, Complex.zero_re] at hre
      have := scaleIV_pos n; linarith [show (scaleIV n : ℝ) = 0 by linarith,
        show (0 : ℝ) < scaleIV n by exact_mod_cast this]
    · simp at hre
    · simp at hre
    · simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.sub_re,
        Complex.one_re, Complex.I_re, sub_zero, Complex.natCast_im, Complex.sub_im,
        Complex.one_im, Complex.I_im, zero_mul, sub_zero, mul_one, Complex.zero_re] at hre
      have : (0 : ℝ) < ((2 ^ (8 ^ (n + 2)) : ℕ) : ℝ) := by positivity
      linarith
    · simp only [Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
      have hpos := (col1Entry_spec m (by omega)).2.1
      have : (0 : ℝ) < ((col1Entry m).2 : ℝ) := by exact_mod_cast hpos
      linarith
    · simp only [Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
      have : (0 : ℝ) < ((2 ^ (8 ^ (n + m + 1)) : ℕ) : ℝ) := by positivity
      linarith
  have hα1_norm (n : ℕ) : ‖α n 1‖ = (scaleIV n : ℝ) * Real.sqrt 2 := by
    simp [α, norm_one_add_I_eq_sqrt_two_iv]
  have hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖ := by
    intro n _
    rw [hα1_norm, hα1_norm]
    refine mul_le_mul_of_nonneg_right ?_ hsq2.le
    exact_mod_cast (show scaleIV n ≤ scaleIV (n + 1) by
      by_cases h3 : n ≤ 2
      · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [scaleIV]
      · by_cases h3' : n = 3
        · subst h3'; simp [scaleIV]
        · by_cases h4 : n = 4
          · subst h4
            have hs4 : scaleIV 4 = 100 := by simp [scaleIV]
            have hs5 : scaleIV (4 + 1) = 2 ^ (8 ^ (4 + 1 + 1)) := by
              dsimp only [scaleIV]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            have hmono45 : ∀ k : ℕ, 7 ≤ k → 100 ≤ 2 ^ k := fun k hk ↦
              (by decide : 100 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right zero_lt_two hk)
            have h7_8 : 7 ≤ 8 ^ (4 + 1 + 1) :=
              (by decide : 7 ≤ 8).trans (Nat.le_self_pow (by decide) 8)
            rw [hs4, hs5]
            exact hmono45 _ h7_8
          · simp only [scaleIV, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega,
              show ¬(n + 1 ≤ 3) by omega, show ¬(n + 1 = 4) by omega, ↓reduceIte]
            exact Nat.pow_le_pow_right zero_lt_two (Nat.pow_le_pow_right (by omega) (by omega)))
  have hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖ := by
    refine ⟨5, by omega, fun n hn ↦ ?_⟩
    rw [hα1_norm, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsc : scaleIV n = 2 ^ (8 ^ (n + 1)) := by
      simp [scaleIV, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]
    rw [hsc]
    have hpow : (n : ℝ) ^ 2 < (4 : ℝ) ^ n := by exact_mod_cast four_pow_gt_sq_iv (by omega)
    have hle : 2 * n ≤ 8 ^ (n + 1) := by
      have h8 : 8 ^ n ≤ 8 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2n : 2 * n ≤ 4 ^ n := by nlinarith [four_pow_gt_sq_iv (n := n) (by omega)]
      exact h2n.trans ((Nat.pow_le_pow_left (by omega) n).trans h8)
    calc (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := hpow.le
      _ = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by push_cast; exact pow_le_pow_right₀ one_le_two hle
      _ ≤ ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) * Real.sqrt 2 :=
          le_mul_of_one_le_right (by positivity) hsq2_gt1.le
  have hdiag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
    refine ⟨720 * 6 ^ 4 * 2 + 5, by omega, fun n hn ↦ ?_⟩
    have hn5 : 5 ≤ n := by omega
    have hsc_n : scaleIV n = 2 ^ (8 ^ (n + 1)) := by
      simp [scaleIV, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]
    have hterm_le : ∀ j ∈ Finset.Icc 1 n,
        ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖ ≤ 1 / ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · rw [show n - 1 + 1 = n by omega, norm_div]
        have hb_eq : b n 1 = 1 := by simp [b]
        rw [hb_eq, Nat.cast_one, norm_one, hα1_norm, hsc_n]
        exact one_div_le_one_div_of_le (by positivity)
          (le_mul_of_one_le_right (by positivity) hsq2_gt1.le)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with rfl | hj3
        · have hn_sub : 4 ≤ n - 2 + 1 := by omega
          have hb_eq : b (n - 2 + 1) 2 = 1 := by dsimp [b]; split_ifs <;> omega
          have hα_eq : α (n - 2 + 1) 2 =
              -(((2 ^ (8 ^ (n + 1)) : ℕ) : ℂ) * (1 - Complex.I)) := by
            dsimp only [α]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              show n - 2 + 1 + 2 = n + 1 by omega]
          rw [norm_div, hb_eq, Nat.cast_one, norm_one, hα_eq, norm_neg, norm_mul,
            Complex.norm_natCast, norm_one_sub_I_eq_sqrt_two_iv]
          exact one_div_le_one_div_of_le (by positivity)
            (le_mul_of_one_le_right (by positivity) hsq2_gt1.le)
        · rcases eq_or_lt_of_le hjn with rfl | hjlt
          · rw [Nat.sub_self, zero_add, norm_div, Complex.norm_natCast]
            have hb_eq : b 1 j = (col1Entry j).1 := by
              dsimp [b]; split_ifs <;> omega
            have hα_eq : α 1 j = -(((col1Entry j).2 : ℕ) : ℂ) := by
              dsimp only [α]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            rw [hb_eq, hα_eq, norm_neg, Complex.norm_natCast]
            have hspecQ : ((col1Entry j).1 : ℚ) / ((col1Entry j).2 : ℚ) ≤
                1 / (5 * (2 ^ (8 ^ (j + 1)) : ℚ)) := (col1Entry_spec j (by omega)).2.2.1
            have h2Q : (2 : ℚ) ≤ (2 ^ (8 ^ (j + 1)) : ℚ) := by
              exact_mod_cast Nat.le_self_pow (by positivity) 2
            have h15Q : ((col1Entry j).1 : ℚ) / ((col1Entry j).2 : ℚ) ≤
                1 / (2 ^ (8 ^ (j + 1)) : ℚ) := by
              refine hspecQ.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
            have h15R : ((((col1Entry j).1 : ℚ) / ((col1Entry j).2 : ℚ) : ℚ) : ℝ) ≤
                ((1 / (2 ^ (8 ^ (j + 1)) : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr h15Q
            push_cast at h15R ⊢
            exact h15R
          · have hidx1 : 2 ≤ n - j + 1 := by omega
            have hb_eq : b (n - j + 1) j = 1 := by dsimp [b]; split_ifs <;> omega
            have hα_eq : α (n - j + 1) j = -(((2 ^ (8 ^ (n + 2)) : ℕ) : ℂ)) := by
              dsimp only [α]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_right_iff.mpr (by omega), show n - j + 1 + j + 1 = n + 2 by omega]
            rw [norm_div, hb_eq, Nat.cast_one, norm_one, hα_eq, norm_neg, Complex.norm_natCast]
            have hp : 2 ^ (8 ^ (n + 1)) ≤ 2 ^ (8 ^ (n + 2)) :=
              Nat.pow_le_pow_right zero_lt_two (Nat.pow_le_pow_right (by omega) (by omega))
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp)
    have hsum_le : (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ((2 * n : ℕ) : ℝ) / ‖α n 1‖ := by
      have h1 : (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          (n : ℝ) / ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by
        calc _ ≤ ∑ _j ∈ Finset.Icc 1 n, (1 / ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm_le
          _ = (n : ℝ) / ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
      have hnorm_le2 : ‖α n 1‖ ≤ 2 * ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by
        rw [hα1_norm, hsc_n]
        calc ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) * Real.sqrt 2
            ≤ ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left hsq2_le2 (by positivity)
          _ = 2 * ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by ring
      have h2 : (n : ℝ) / ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / ‖α n 1‖ := by
        have hy_pos : 0 < ‖α n 1‖ := by rw [hα1_norm, hsc_n]; positivity
        rw [div_le_div_iff₀ (by positivity) hy_pos]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        calc (n : ℝ) * ‖α n 1‖ ≤ (n : ℝ) * (2 * ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hnorm_le2 (Nat.cast_nonneg n)
          _ = 2 * (n : ℝ) * ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) := by ring
      exact h1.trans h2
    set y : ℝ := ‖α n 1‖
    have hy_pos : 0 < y := by dsimp only [y]; rw [hα1_norm, hsc_n]; positivity
    have hy_ge : ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) ≤ y := by
      dsimp only [y]; rw [hα1_norm, hsc_n]
      exact le_mul_of_one_le_right (by positivity) hsq2_gt1.le
    have hy_le : y ≤ (2 : ℝ) ^ (8 ^ (n + 1) + 1) := by
      dsimp only [y]; rw [hα1_norm, hsc_n, pow_succ]; push_cast
      exact mul_le_mul_of_nonneg_left
        (by rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)) (by positivity)
    have hbound := two_nat_le_rpow_loglog_of_eight_pow hn hy_ge hy_le
    rw [add_comm (-1 : ℝ), Real.rpow_add hy_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact hsum_le.trans (div_le_div_of_nonneg_right hbound hy_pos.le)
  have htail_geom {f : ℕ → ℝ} (hf_nn : ∀ j : ℕ, 0 ≤ f j)
      (hf_le : ∀ j : ℕ, f j ≤ (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j) :
      Summable f ∧ (∑' j : ℕ, f j) ≤ 1 / 1000 := by
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum : Summable f := hgeom.of_nonneg_of_le hf_nn hf_le
    refine ⟨hsum, ?_⟩
    calc (∑' j : ℕ, f j) ≤ ∑' j : ℕ, (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j :=
          hsum.tsum_le_tsum hf_le hgeom
      _ = (1 / 2 ^ 16 : ℝ) * (1 - 1 / 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ 1 / 1000 := by norm_num
  have hrow_le : ∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ 3 / 4 := by
    intro m hm1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · obtain ⟨ht_sum, ht_le⟩ := htail_geom
        (f := fun j ↦ (b (5 + j) 1 : ℝ) / ‖α (5 + j) 1‖)
        (fun _ ↦ by positivity) (fun j ↦ by
          have hb_eq : b (5 + j) 1 = 1 := by simp [b]
          have hsc : scaleIV (5 + j) = 2 ^ (8 ^ (6 + j)) := by
            dsimp only [scaleIV]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              show 5 + j + 1 = 6 + j by omega]
          have hexp : j + 16 ≤ 8 ^ (6 + j) := by
            have h1 := eight_pow_ge_add_sixteen_iv (4 + j)
            rw [show 4 + j + 2 = 6 + j by omega] at h1; omega
          rw [hb_eq, Nat.cast_one, hα1_norm, hsc]
          have hden : (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (8 ^ (6 + j)) : ℕ) : ℝ) * Real.sqrt 2 := by
            calc (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (8 ^ (6 + j)) : ℕ) : ℝ) := by
                  exact_mod_cast Nat.pow_le_pow_right zero_lt_two hexp
              _ ≤ ((2 ^ (8 ^ (6 + j)) : ℕ) : ℝ) * Real.sqrt 2 :=
                  le_mul_of_one_le_right (by positivity) hsq2_gt1.le
          calc (1 : ℝ) / (((2 ^ (8 ^ (6 + j)) : ℕ) : ℝ) * Real.sqrt 2)
              ≤ 1 / (2 : ℝ) ^ (j + 16) := one_div_le_one_div_of_le (by positivity) hden
            _ = (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [pow_add, one_div_pow]; ring)
      have hfull : Summable (fun k : ℕ ↦ (b (k + 1) 1 : ℝ) / ‖α (k + 1) 1‖) := by
        rw [← summable_nat_add_iff 4]
        exact ht_sum.congr fun j ↦ by rw [show j + 4 + 1 = 5 + j by omega]
      rw [← hfull.sum_add_tsum_nat_add 4,
        tsum_congr (fun j ↦ by rw [show j + 4 + 1 = 5 + j by omega])]
      have hfin4 : (∑ k ∈ Finset.range 4, (b (k + 1) 1 : ℝ) / ‖α (k + 1) 1‖) =
          101 / (100 * Real.sqrt 2) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hb' (k : ℕ) : b k 1 = 1 := by simp [b]
        have hs1 : scaleIV 1 = 3 := by simp [scaleIV]
        have hs2 : scaleIV 2 = 3 := by simp [scaleIV]
        have hs3 : scaleIV 3 = 3 := by simp [scaleIV]
        have hs4 : scaleIV 4 = 100 := by simp [scaleIV]
        simp only [hb', hα1_norm, hs1, hs2, hs3, hs4, Nat.cast_one, Nat.cast_ofNat]
        field_simp [hsq2.ne']; ring
      have hfin4_lt : 101 / (100 * Real.sqrt 2) ≤ 72 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : (101 : ℝ) ^ 2 ≤ ((72 / 100 : ℝ) * (100 * Real.sqrt 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith
      linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
      · obtain ⟨ht_sum, ht_le⟩ := htail_geom
          (f := fun j ↦ (b (4 + j) 2 : ℝ) / ‖α (4 + j) 2‖)
          (fun _ ↦ by positivity) (fun j ↦ by
            have hb_eq : b (4 + j) 2 = 1 := by dsimp [b]; split_ifs <;> omega
            have hα_eq : α (4 + j) 2 =
                -(((2 ^ (8 ^ (4 + j + 2)) : ℕ) : ℂ) * (1 - Complex.I)) := by
              dsimp only [α]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            have hexp : j + 16 ≤ 8 ^ (4 + j + 2) := by
              have h1 := eight_pow_ge_add_sixteen_iv (4 + j)
              rw [show 4 + j + 2 = 4 + j + 2 by rfl] at h1; omega
            rw [hb_eq, Nat.cast_one, hα_eq, norm_neg, norm_mul, Complex.norm_natCast,
              norm_one_sub_I_eq_sqrt_two_iv]
            have hden : (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (8 ^ (4 + j + 2)) : ℕ) : ℝ) * Real.sqrt 2 := by
              calc (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (8 ^ (4 + j + 2)) : ℕ) : ℝ) := by
                    exact_mod_cast Nat.pow_le_pow_right zero_lt_two hexp
                _ ≤ ((2 ^ (8 ^ (4 + j + 2)) : ℕ) : ℝ) * Real.sqrt 2 :=
                    le_mul_of_one_le_right (by positivity) hsq2_gt1.le
            calc (1 : ℝ) / (((2 ^ (8 ^ (4 + j + 2)) : ℕ) : ℝ) * Real.sqrt 2)
                ≤ 1 / (2 : ℝ) ^ (j + 16) := one_div_le_one_div_of_le (by positivity) hden
              _ = (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [pow_add, one_div_pow]; ring)
        have hfull : Summable (fun k : ℕ ↦ (b (k + 1) 2 : ℝ) / ‖α (k + 1) 2‖) := by
          rw [← summable_nat_add_iff 3]
          exact ht_sum.congr fun j ↦ by rw [show j + 3 + 1 = 4 + j by omega]
        rw [← hfull.sum_add_tsum_nat_add 3,
          tsum_congr (fun j ↦ by rw [show j + 3 + 1 = 4 + j by omega])]
        have hfin3 : (∑ k ∈ Finset.range 3, (b (k + 1) 2 : ℝ) / ‖α (k + 1) 2‖) =
            101 / (100 * Real.sqrt 2) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have hb12 : b 1 2 = 1 := by simp [b]
          have hb22 : b 2 2 = 1 := by simp [b]
          have hb32 : b 3 2 = 103 := by simp [b]
          have hα12 : ‖α 1 2‖ = 3 * Real.sqrt 2 := by
            have : α 1 2 = -((3 : ℂ) * (1 - Complex.I)) := by simp [α]
            rw [this, norm_neg, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
              norm_one_sub_I_eq_sqrt_two_iv]
          have hα22 : ‖α 2 2‖ = 3 * Real.sqrt 2 := by
            have : α 2 2 = -((3 : ℂ) * (1 - Complex.I)) := by simp [α]
            rw [this, norm_neg, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
              norm_one_sub_I_eq_sqrt_two_iv]
          have hα32 : ‖α 3 2‖ = 300 * Real.sqrt 2 := by
            have : α 3 2 = -((300 : ℂ) * (1 - Complex.I)) := by simp [α]
            rw [this, norm_neg, norm_mul, show ‖(300 : ℂ)‖ = 300 by norm_num,
              norm_one_sub_I_eq_sqrt_two_iv]
          rw [hb12, hb22, hb32, hα12, hα22, hα32]
          push_cast; field_simp [hsq2.ne']; ring
        have hfin3_lt : 101 / (100 * Real.sqrt 2) ≤ 72 / 100 := by
          rw [div_le_iff₀ (by positivity)]
          have hsq : (101 : ℝ) ^ 2 ≤ ((72 / 100 : ℝ) * (100 * Real.sqrt 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith
        linarith
      · obtain ⟨ht_sum, ht_le⟩ := htail_geom
          (f := fun j ↦ (b (2 + j) m : ℝ) / ‖α (2 + j) m‖)
          (fun _ ↦ by positivity) (fun j ↦ by
            have hb_eq : b (2 + j) m = 1 := by dsimp [b]; split_ifs <;> omega
            have hα_eq : α (2 + j) m = -(((2 ^ (8 ^ (2 + j + m + 1)) : ℕ) : ℂ)) := by
              dsimp only [α]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_right_iff.mpr (by omega)]
            have hexp : j + 16 ≤ 8 ^ (2 + j + m + 1) := by
              have h1 := eight_pow_ge_add_sixteen_iv (j + m + 1)
              rw [show j + m + 1 + 2 = 2 + j + m + 1 by omega] at h1; omega
            rw [hb_eq, Nat.cast_one, hα_eq, norm_neg, Complex.norm_natCast]
            have hden : (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (8 ^ (2 + j + m + 1)) : ℕ) : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right zero_lt_two hexp
            calc (1 : ℝ) / ((2 ^ (8 ^ (2 + j + m + 1)) : ℕ) : ℝ)
                ≤ 1 / (2 : ℝ) ^ (j + 16) := one_div_le_one_div_of_le (by positivity) hden
              _ = (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [pow_add, one_div_pow]; ring)
        have hfull : Summable (fun k : ℕ ↦ (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) := by
          rw [← summable_nat_add_iff 1]
          exact ht_sum.congr fun j ↦ by rw [show j + 1 + 1 = 2 + j by omega]
        rw [← hfull.sum_add_tsum_nat_add 1, Finset.sum_range_one, zero_add,
          tsum_congr (fun j ↦ by rw [show j + 1 + 1 = 2 + j by omega])]
        have h1m : (b 1 m : ℝ) / ‖α 1 m‖ ≤ 1 / 10 := by
          have hb1m : b 1 m = 1 * (col1Entry m).1 := by
            dsimp [b]
            rw [ite_eq_right_iff.mpr (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm3, rfl⟩ h)]
            ring
          have hα1m : α 1 m = -(((col1Entry m).2 : ℕ) : ℂ) := by
            dsimp only [α]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [hb1m, one_mul, hα1m, norm_neg, Complex.norm_natCast]
          have hspecQ : ((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) ≤
              1 / (5 * (2 ^ (8 ^ (m + 1)) : ℚ)) := (col1Entry_spec m hm3).2.2.1
          have h2Q : (2 : ℚ) ≤ (2 ^ (8 ^ (m + 1)) : ℚ) := by
            exact_mod_cast Nat.le_self_pow (by positivity) 2
          have h10Q : ((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) ≤ 1 / 10 :=
            hspecQ.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
          have h10R : ((((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) : ℚ) : ℝ) ≤
              ((1 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr h10Q
          push_cast at h10R ⊢
          exact h10R
        linarith
  have hIV_angle : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - (3 / 4 : ℝ) * 1)) ∧
        |(α n m).im| ≤ 1 * |(α n m).re| := by
    intro n m hn hm
    have htarget : -(1 : ℝ) / (2 * (1 - (3 / 4 : ℝ) * 1)) = -2 := by norm_num
    rw [htarget, one_mul]
    by_cases hm1 : m = 1
    · subst hm1
      have hbm : b n 1 = 1 := by simp [b]
      have hαm : α n 1 = -((scaleIV n : ℂ) * (1 + Complex.I)) := by simp [α]
      have hsc : (3 : ℝ) ≤ scaleIV n := by
        dsimp only [scaleIV]
        split_ifs
        · norm_num
        · norm_num
        · exact_mod_cast (by
            have h2exp : 2 ≤ 8 ^ (n + 1) := by
              have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 8) (by omega : 1 ≤ n + 1)
              omega
            exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right zero_lt_two h2exp))
      rw [hbm, Nat.cast_one, div_one, hαm]
      simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.add_re,
        Complex.one_re, Complex.I_re, add_zero, Complex.natCast_im, Complex.add_im,
        Complex.one_im, Complex.I_im, sub_zero, mul_one,
        Complex.neg_im, Complex.mul_im, zero_add, abs_neg]
      exact ⟨by linarith, le_rfl⟩
    · by_cases hm2 : m = 2
      · subst hm2
        by_cases hn2 : n ≤ 2
        · have hbm : b n 2 = 1 := by dsimp [b]; split_ifs <;> omega
          have hαm : α n 2 = -((3 : ℂ) * (1 - Complex.I)) := by
            dsimp [α]; simp [hn2]
          rw [hbm, Nat.cast_one, div_one, hαm]
          norm_num
        · by_cases hn3 : n = 3
          · subst hn3
            have hbm : b 3 2 = 103 := by simp [b]
            have hαm : α 3 2 = -((300 : ℂ) * (1 - Complex.I)) := by simp [α]
            rw [hbm, hαm, Complex.div_natCast_re]
            norm_num
          · have hbm : b n 2 = 1 := by dsimp [b]; split_ifs <;> omega
            have hαm : α n 2 = -(((2 ^ (8 ^ (n + 2)) : ℕ) : ℂ) * (1 - Complex.I)) := by
              dsimp [α]; simp [hn2, hn3]
            have hge : (2 : ℝ) ≤ ((2 ^ (8 ^ (n + 2)) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_self_pow (by positivity) 2
            rw [hbm, Nat.cast_one, div_one, hαm]
            simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.sub_re,
              Complex.one_re, Complex.I_re, sub_zero, Complex.natCast_im, Complex.sub_im,
              Complex.one_im, Complex.I_im, sub_zero, mul_one,
              Complex.neg_im, Complex.mul_im, zero_sub, mul_neg, sub_neg_eq_add, add_zero, abs_neg]
            exact ⟨by linarith, le_rfl⟩
      · have hm3 : 3 ≤ m := by omega
        by_cases hn1 : n = 1
        · subst hn1
          have hbm : b 1 m = (col1Entry m).1 := by
            dsimp [b]; rw [ite_eq_right_iff.mpr (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm3, rfl⟩ h)]
          have hαm : α 1 m = -(((col1Entry m).2 : ℕ) : ℂ) := by
            dsimp only [α]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have hspec := (col1Entry_spec m hm3).2.2.1
          have hq_pos := (col1Entry_spec m hm3).2.1
          have hp_pos := (col1Entry_spec m hm3).1
          have h2_ge : (2 : ℚ) ≤ (2 ^ (8 ^ (m + 1)) : ℚ) := by
            exact_mod_cast Nat.le_self_pow (by positivity) 2
          have h10 : ((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) ≤ 1 / 10 :=
            hspec.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
          have hratQ : (10 : ℚ) ≤ ((col1Entry m).2 : ℚ) / ((col1Entry m).1 : ℚ) := by
            rw [le_div_iff₀ (by exact_mod_cast hp_pos)]
            rw [div_le_iff₀ (by exact_mod_cast hq_pos)] at h10
            linarith
          have hrat : (10 : ℝ) ≤ ((col1Entry m).2 : ℝ) / ((col1Entry m).1 : ℝ) := by
            have hratR : ((10 : ℚ) : ℝ) ≤
                ((((col1Entry m).2 : ℚ) / ((col1Entry m).1 : ℚ) : ℚ) : ℝ) :=
              Rat.cast_le.mpr hratQ
            push_cast at hratR ⊢
            exact hratR
          rw [hbm, hαm, Complex.div_natCast_re]
          simp only [Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im,
            neg_zero, abs_zero, abs_neg, abs_nonneg, and_true, neg_div]
          linarith
        · have hbm : b n m = 1 := by dsimp [b]; split_ifs <;> omega
          have hαm : α n m = -(((2 ^ (8 ^ (n + m + 1)) : ℕ) : ℂ)) := by
            dsimp only [α]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega)]
          have hge : (2 : ℝ) ≤ ((2 ^ (8 ^ (n + m + 1)) : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_self_pow (by positivity) 2
          rw [hbm, Nat.cast_one, div_one, hαm]
          simp only [Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im,
            neg_zero, abs_zero, abs_neg, abs_nonneg, and_true]
          linarith
  have hrow1_eq (K : ℕ) : 1 + rowPartialSum α b 1 K =
      ((row1Re K : ℚ) : ℂ) + ((row1Im K : ℚ) : ℂ) * Complex.I := by
    induction K with
    | zero => simp [rowPartialSum_zero, row1Re, row1Im]
    | succ k ih =>
      rw [rowPartialSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos k), ← rowPartialSum_def,
        ← add_assoc, ih]
      have hb_eq : b (k + 1) 1 = 1 := by simp [b]
      have hα_eq : α (k + 1) 1 = -((scaleIV (k + 1) : ℂ) * (1 + Complex.I)) := by simp [α]
      have hsc_ne : (scaleIV (k + 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (scaleIV_pos _))
      have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hdiv : (1 : ℂ) / -((scaleIV (k + 1) : ℂ) * (1 + Complex.I)) =
          -(1 / (2 * (scaleIV (k + 1) : ℂ))) + (1 / (2 * (scaleIV (k + 1) : ℂ))) * Complex.I := by
        rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero hsc_ne h1I_ne))]
        symm
        calc (-(1 / (2 * (scaleIV (k + 1) : ℂ))) +
                (1 / (2 * (scaleIV (k + 1) : ℂ))) * Complex.I) *
              -((scaleIV (k + 1) : ℂ) * (1 + Complex.I))
            = (1 / 2 : ℂ) * ((1 - Complex.I) * (1 + Complex.I)) := by
                field_simp [hsc_ne]; ring
          _ = 1 := by
                calc (1 / 2 : ℂ) * ((1 - Complex.I) * (1 + Complex.I))
                    = (1 / 2 : ℂ) * (1 - Complex.I ^ 2) := by ring
                  _ = 1 := by rw [Complex.I_sq]; norm_num
      rw [hb_eq, Nat.cast_one, hα_eq, hdiv, row1Re, row1Im]
      push_cast; ring
  have hrow2_eq (K : ℕ) (hK : 3 ≤ K) : 1 + rowPartialSum α b 2 K =
      ((row1Re (K + 1) : ℚ) : ℂ) - ((row1Im (K + 1) : ℚ) : ℂ) * Complex.I := by
    induction K, hK using Nat.le_induction with
    | base =>
      have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [rowPartialSum_def, hIcc3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, not_false_eq_true, or_self, show (2 : ℕ) ≠ 3 by decide]
      have hb12 : b 1 2 = 1 := by simp [b]
      have hb22 : b 2 2 = 1 := by simp [b]
      have hb32 : b 3 2 = 103 := by simp [b]
      have hα12 : α 1 2 = -((3 : ℂ) * (1 - Complex.I)) := by simp [α]
      have hα22 : α 2 2 = -((3 : ℂ) * (1 - Complex.I)) := by simp [α]
      have hα32 : α 3 2 = -((300 : ℂ) * (1 - Complex.I)) := by simp [α]
      rw [hb12, hb22, hb32, hα12, hα22, hα32, row1Re_four, row1Im_four]
      have hinv3 : (1 : ℂ) / -((3 : ℂ) * (1 - Complex.I)) = (-1 - Complex.I) / 6 := by
        rw [div_eq_div_iff
          (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
        apply Complex.ext <;> simp; norm_num
      have hinv300 : (103 : ℂ) / -((300 : ℂ) * (1 - Complex.I)) =
          103 * (-1 - Complex.I) / 600 := by
        rw [div_eq_div_iff
          (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
        apply Complex.ext <;> simp; norm_num
      push_cast; rw [hinv3, hinv300]
      apply Complex.ext
      · simp; norm_num
      · simp; norm_num
    | succ k hk ih =>
      rw [rowPartialSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos k), ← rowPartialSum_def,
        ← add_assoc, ih]
      have hb_eq : b (k + 1) 2 = 1 := by dsimp [b]; split_ifs <;> omega
      have hα_eq : α (k + 1) 2 = -(((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ) * (1 - Complex.I)) := by
        dsimp only [α]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hsc_eq : scaleIV (k + 1 + 1) = 2 ^ (8 ^ (k + 3)) := by
        dsimp only [scaleIV]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          show k + 1 + 1 + 1 = k + 3 by omega]
      have hp_ne : (((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ)) ≠ 0 := by
        exact_mod_cast (pow_pos zero_lt_two _).ne'
      have h1I_ne : (1 : ℂ) - Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hdiv : (1 : ℂ) / -(((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ) * (1 - Complex.I)) =
          -(1 / (2 * ((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ))) -
            (1 / (2 * ((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ))) * Complex.I := by
        rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero hp_ne h1I_ne))]
        symm
        calc (-(1 / (2 * ((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ))) -
                (1 / (2 * ((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ))) * Complex.I) *
              -(((2 ^ (8 ^ (k + 3)) : ℕ) : ℂ) * (1 - Complex.I))
            = (1 / 2 : ℂ) * ((1 + Complex.I) * (1 - Complex.I)) := by
                field_simp [hp_ne]; ring
          _ = 1 := by
                calc (1 / 2 : ℂ) * ((1 + Complex.I) * (1 - Complex.I))
                    = (1 / 2 : ℂ) * (1 - Complex.I ^ 2) := by ring
                  _ = 1 := by rw [Complex.I_sq]; norm_num
      have hre_step : row1Re (k + 1 + 1) =
          row1Re (k + 1) - 1 / (2 * (scaleIV (k + 1 + 1) : ℚ)) := rfl
      have him_step : row1Im (k + 1 + 1) =
          row1Im (k + 1) + 1 / (2 * (scaleIV (k + 1 + 1) : ℚ)) := rfl
      rw [hb_eq, Nat.cast_one, hα_eq, hdiv, hre_step, him_step, hsc_eq]
      push_cast; ring
  have hrow_real_eq (m K : ℕ) (hm : 3 ≤ m) :
      1 + rowPartialSum α b m K = ((rowRealSumVal (col1Entry m) m K : ℚ) : ℂ) := by
    induction K with
    | zero => simp [rowPartialSum_zero, rowRealSumVal]
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have hIcc1 : Finset.Icc 1 1 = {1} := by decide
        have hb1m : b 1 m = (col1Entry m).1 := by
          dsimp [b]; rw [ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm, rfl⟩ h)]
        have hα1m : α 1 m = -(((col1Entry m).2 : ℕ) : ℂ) := by
          dsimp only [α]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rw [rowPartialSum_def, hIcc1, Finset.sum_singleton, hb1m, hα1m, rowRealSumVal]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Finset.Icc_eq_empty (by omega : ¬(2 ≤ 1)), Finset.sum_empty, sub_zero]
        push_cast; ring
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [rowPartialSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos k), ← rowPartialSum_def,
          ← add_assoc, ih]
        have hbk : b (k + 1) m = 1 := by dsimp [b]; split_ifs <;> omega
        have hαk : α (k + 1) m = -(((2 ^ (8 ^ (k + 1 + m + 1)) : ℕ) : ℂ)) := by
          dsimp only [α]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega)]
        rw [hbk, Nat.cast_one, hαk]
        dsimp only [rowRealSumVal]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
        push_cast; ring
  have hconst_step : ∀ N : ℕ, 4 ≤ N → diagPartialProd α b (N + 1) = diagPartialProd α b N := by
    intro N hN4
    rw [diagPartialProd_def, diagPartialProd_def]
    have hprod_N : (∏ m ∈ Finset.Icc 1 N, (1 + rowPartialSum α b m (N - m + 1))) =
        ((normSq1 N : ℚ) : ℂ) *
          ∏ m ∈ Finset.Icc 3 N, ((rowRealSumVal (col1Entry m) m (N + 1 - m) : ℚ) : ℂ) := by
      have h12 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h12, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]
      congr 1
      · rw [show N - 1 + 1 = N by omega, show N - 2 + 1 = N - 1 by omega,
          hrow1_eq N, hrow2_eq (N - 1) (by omega), show N - 1 + 1 = N by omega]
        dsimp only [normSq1]; push_cast
        calc (((row1Re N : ℚ) : ℂ) + ((row1Im N : ℚ) : ℂ) * Complex.I) *
              (((row1Re N : ℚ) : ℂ) - ((row1Im N : ℚ) : ℂ) * Complex.I)
            = ((row1Re N : ℚ) : ℂ) ^ 2 - (((row1Im N : ℚ) : ℂ) ^ 2 * Complex.I ^ 2) := by ring
          _ = ((row1Re N : ℚ) : ℂ) ^ 2 + ((row1Im N : ℚ) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        obtain ⟨hm3, hmN⟩ := Finset.mem_Icc.mp hm
        rw [show N - m + 1 = N + 1 - m by omega, hrow_real_eq m _ hm3]
    have hprod_N1 : (∏ m ∈ Finset.Icc 1 (N + 1), (1 + rowPartialSum α b m (N + 1 - m + 1))) =
        ((normSq1 (N + 1) : ℚ) : ℂ) *
          (∏ m ∈ Finset.Icc 3 N, ((rowRealSumVal (col1Entry m) m (N + 2 - m) : ℚ) : ℂ)) *
          (1 + rowPartialSum α b (N + 1) 1) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.sub_self, zero_add]
      congr 1
      have h12 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h12, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]
      congr 1
      · rw [show N + 1 - 1 + 1 = N + 1 by omega, show N + 1 - 2 + 1 = N by omega,
          hrow1_eq (N + 1), hrow2_eq N (by omega)]
        dsimp only [normSq1]; push_cast
        calc (((row1Re (N + 1) : ℚ) : ℂ) + ((row1Im (N + 1) : ℚ) : ℂ) * Complex.I) *
              (((row1Re (N + 1) : ℚ) : ℂ) - ((row1Im (N + 1) : ℚ) : ℂ) * Complex.I)
            = ((row1Re (N + 1) : ℚ) : ℂ) ^ 2 -
                (((row1Im (N + 1) : ℚ) : ℂ) ^ 2 * Complex.I ^ 2) := by ring
          _ = ((row1Re (N + 1) : ℚ) : ℂ) ^ 2 +
                ((row1Im (N + 1) : ℚ) : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        obtain ⟨hm3, hmN⟩ := Finset.mem_Icc.mp hm
        rw [show N + 1 - m + 1 = N + 2 - m by omega, hrow_real_eq m _ hm3]
    rw [hprod_N, hprod_N1]
    have hR_spec := (col1Entry_spec (N + 1) (by omega)).2.2.2 (by omega)
    rw [show N + 1 - 1 = N by omega] at hR_spec
    set R : ℚ := (normSq1 N / normSq1 (N + 1)) *
      ∏ j ∈ Finset.Icc 3 N,
        (rowRealSumVal (col1Entry j) j (N + 1 - j) /
         rowRealSumVal (col1Entry j) j (N + 2 - j))
    have h1R : 1 - ((col1Entry (N + 1)).1 : ℚ) / ((col1Entry (N + 1)).2 : ℚ) = R := by
      rw [hR_spec]; ring
    have hlast_eq : 1 + rowPartialSum α b (N + 1) 1 = ((R : ℚ) : ℂ) := by
      rw [hrow_real_eq (N + 1) 1 (by omega)]
      dsimp only [rowRealSumVal]
      simp only [one_ne_zero, ↓reduceIte, Finset.Icc_eq_empty (by omega : ¬(2 ≤ 1)),
        Finset.sum_empty, sub_zero]
      exact congrArg (fun q : ℚ ↦ (q : ℂ)) h1R
    have hns_ne : ((normSq1 (N + 1) : ℚ) : ℂ) ≠ 0 := by
      have := (normSq1_bounds (k := N + 1) (by omega)).1
      exact Rat.cast_ne_zero.mpr (by linarith)
    have hden_ne : ∀ m ∈ Finset.Icc 3 N,
        ((rowRealSumVal (col1Entry m) m (N + 2 - m) : ℚ) : ℂ) ≠ 0 := by
      intro m hm
      obtain ⟨hm3, hmN⟩ := Finset.mem_Icc.mp hm
      have hpq := (col1Entry_spec m hm3).2.2.1
      have h2 : (2 : ℚ) ≤ (2 ^ (8 ^ (m + 1)) : ℚ) := by
        exact_mod_cast Nat.le_self_pow (by positivity) 2
      have h5 : (10 : ℚ) ≤ 5 * (2 ^ (8 ^ (m + 1)) : ℚ) := by linarith
      have htail := sum_Icc_tail_real_le m (N + 2 - m)
      have hpos : (1 / 2 : ℚ) ≤ rowRealSumVal (col1Entry m) m (N + 2 - m) := by
        dsimp only [rowRealSumVal]
        rw [ite_eq_right_iff.mpr (by omega)]
        have hpq10 : ((col1Entry m).1 : ℚ) / ((col1Entry m).2 : ℚ) ≤ 1 / 10 :=
          hpq.trans (one_div_le_one_div_of_le (by norm_num) h5)
        linarith
      exact Rat.cast_ne_zero.mpr (by linarith)
    rw [hlast_eq]
    have hR_cast : ((R : ℚ) : ℂ) = (((normSq1 N : ℚ) : ℂ) / ((normSq1 (N + 1) : ℚ) : ℂ)) *
        ((∏ x ∈ Finset.Icc 3 N, ((rowRealSumVal (col1Entry x) x (N + 1 - x) : ℚ) : ℂ)) /
         (∏ x ∈ Finset.Icc 3 N, ((rowRealSumVal (col1Entry x) x (N + 2 - x) : ℚ) : ℂ))) := by
      dsimp only [R]
      rw [Finset.prod_div_distrib]
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_prod]
    rw [hR_cast]
    have hprod_ne :
        (∏ x ∈ Finset.Icc 3 N, ((rowRealSumVal (col1Entry x) x (N + 2 - x) : ℚ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hden_ne
    field_simp [hns_ne, hprod_ne]
  have hconst_all : ∀ N : ℕ, 4 ≤ N → diagPartialProd α b N = diagPartialProd α b 4 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hconst_step k hk, ih]
  have htend := tendsto_diagPartialProd zero_lt_one hmono hgrow hdiag
  have htend_const : Tendsto (diagPartialProd α b) atTop (𝓝 (diagPartialProd α b 4)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨4, fun N hN ↦ (hconst_all N hN).symm⟩)
  have hdouble_eq : doubleProd α b = diagPartialProd α b 4 :=
    tendsto_nhds_unique htend htend_const
  have hgap : 1 < (3 / 4 : ℝ) * Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num]
    have hsq : (1 : ℝ) ^ 2 < ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  refine ⟨3 / 4, 1, α, b, by norm_num, by norm_num, le_rfl, by norm_num, hgap,
    hb1, hα_int, hα_ne, hmono, hgrow, hdiag, hrow_le, hIV_angle, hconst_all, hdouble_eq, ?_, ?_⟩
  · intro hfin
    have hinf : ({N : ℕ | 1 ≤ N ∧ diagPartialProd α b N = diagPartialProd α b 4}).Infinite :=
      Set.infinite_of_forall_exists_gt fun M ↦
        ⟨max M 4 + 1, ⟨by omega, hconst_all _ (by omega)⟩, by omega⟩
    exact hinf (hfin (diagPartialProd α b 4))
  · rintro ⟨N₁, hN₁⟩
    exact hN₁ (max N₁ 4) (le_max_left _ _) (by rw [hdouble_eq, hconst_all _ (le_max_right _ _)])

end Papers.arxiv_2502_03154
