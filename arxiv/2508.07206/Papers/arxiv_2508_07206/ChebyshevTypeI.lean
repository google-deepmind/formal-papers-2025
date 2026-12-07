/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2508_07206.FilterFamilies

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.BigOperators

/-!
# Chebyshev Type I Filters (`arXiv:2508.07206v2`)

Analytic and algebraic properties of Chebyshev Type I low-pass and high-pass filters from
Section 4.3 of Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method for
Modeling Linear Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters*
(`arXiv:2508.07206v2`), proved under standard Lean axioms.

## Main declarations

* `chebLambda_pos`, `chebAlpha_pos`, `one_lt_chebBeta`, `chebBeta_sq_sub_chebAlpha_sq`,
  `exp_chebLambda_eq`, `sinh_n_mul_chebLambda`: hyperbolic semi-axis identities.
* `re_chebIPole_neg`, `chebIPole_ellipse`, `chebIPole_joukowsky_sub`,
  `neg_I_mul_chebIPole_eq_joukowsky`, `chebIPole_root_chebyshevT`, `chebIPole_root_radicals`,
  `exp_chebLambda_mul_neg_I_bwPole_iff_uhp_root`, `chebIPole_iff_lhp_root`: Hurwitz stability,
  ellipse locus, Joukowski parametrization, radical root characterization, and Chebyshev root
  equation $\varepsilon^2 T_n^2(-\mathrm{i} s_k^{\mathrm{CI}}) = -1$.
* `chebIPole_mirror_conj`, `chebIPole_odd_mid_eq_neg_alpha`, `chebIPole_pair_quadratic`,
  `chebyshevIH_eq_quad`, `chebyshevIW_eq_quad`, `normSq_chebyshevIH_I_mul`,
  `normSq_lowPass_chebyshevIH_I_mul`, `normSq_highPass_chebyshevIH_I_mul`, and
  `chebyshevI_order_five_poles`: quadratic factorization, exact squared magnitude responses,
  and fifth-order pole witness.

## Source correspondence

* `Article_arXiv_v2.tex`, `\label{secFilterExamples}`
  (lines 389--460) and Figure `\label{picChebyshevIPoly}`.
-/

public section

namespace Papers.arxiv_2508_07206

open Complex Polynomial Set
open scoped Real

/-! ### Chebyshev Type I filters (Section 4.3) -/

/-- For $n \ge 1$ and $\varepsilon > 0$, the Chebyshev parameter
$\lambda = \frac{1}{n}\mathrm{arsinh}(1/\varepsilon)$ is strictly positive. -/
theorem chebLambda_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < chebLambda n ε := by
  rw [chebLambda_def]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have harsinh : 0 < Real.arsinh (1 / ε) := Real.arsinh_pos_iff.mpr (by positivity)
  positivity

/-- For $n \ge 1$ and $\varepsilon > 0$, the Chebyshev real semi-axis $\alpha = \sinh \lambda$ is
strictly positive. -/
theorem chebAlpha_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < chebAlpha n ε := by
  rw [chebAlpha_def]
  exact Real.sinh_pos_iff.mpr (chebLambda_pos hn hε)

/-- For $n \ge 1$ and $\varepsilon > 0$, the Chebyshev imaginary semi-axis $\beta = \cosh \lambda$
strictly exceeds $1$. -/
theorem one_lt_chebBeta {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    1 < chebBeta n ε := by
  rw [chebBeta_def]
  exact Real.one_lt_cosh.mpr (chebLambda_pos hn hε).ne'

/-- Hyperbolic semi-axis identity $\beta^2 - \alpha^2 = 1$. -/
@[simp]
theorem chebBeta_sq_sub_chebAlpha_sq (n : ℕ) (ε : ℝ) :
    chebBeta n ε ^ 2 - chebAlpha n ε ^ 2 = 1 := by
  rw [chebBeta_def, chebAlpha_def]
  exact Real.cosh_sq_sub_sinh_sq (chebLambda n ε)

/-- For $\varepsilon > 0$, the Chebyshev Type I normalizing factor $\gamma = 2^{n-1} \varepsilon$
is strictly positive. -/
theorem chebGamma_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < chebGamma n ε := by
  rw [chebGamma_def]
  positivity

/-- Identity $\sinh(n \lambda) = 1 / \varepsilon$ for $n \ge 1$. -/
theorem sinh_n_mul_chebLambda {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    Real.sinh ((n : ℝ) * chebLambda n ε) = 1 / ε := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chebLambda_def, mul_div_cancel₀ _ hn0, Real.sinh_arsinh]

/-- Identity $\mathrm{e}^{n \lambda} = 1 / \varepsilon + \sqrt{1 + 1 / \varepsilon^2}$ for
$n \ge 1$. -/
theorem exp_n_mul_chebLambda {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    Real.exp ((n : ℝ) * chebLambda n ε) = 1 / ε + Real.sqrt (1 + 1 / ε ^ 2) := by
  have hsinh : Real.sinh ((n : ℝ) * chebLambda n ε) = 1 / ε := sinh_n_mul_chebLambda hn ε
  have hcosh : Real.cosh ((n : ℝ) * chebLambda n ε) = Real.sqrt (1 + 1 / ε ^ 2) := by
    have hnonneg : 0 ≤ 1 + 1 / ε ^ 2 :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (sq_nonneg ε))
    refine ((Real.sqrt_eq_iff_mul_self_eq hnonneg (Real.cosh_pos _).le).mpr ?_).symm
    have hcs := Real.cosh_sq_sub_sinh_sq ((n : ℝ) * chebLambda n ε)
    rw [hsinh] at hcs
    nlinarith [show (1 / ε) ^ 2 = 1 / ε ^ 2 by ring]
  rw [← Real.sinh_add_cosh, hsinh, hcosh]

/-- Exponential radical representation
$\mathrm{e}^\lambda = (1/\varepsilon + \sqrt{1 + 1/\varepsilon^2})^{1/n}$ for $n \ge 1$ and
$\varepsilon > 0$. -/
theorem exp_chebLambda_eq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (chebLambda n ε) =
      (1 / ε + Real.sqrt (1 + 1 / ε ^ 2)) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← exp_n_mul_chebLambda hn ε, ← Real.exp_mul]
  congr 1
  field_simp [hn0, hε0]

/-- Real part of the $k$-th Chebyshev Type I pole:
$\mathrm{Re}(s_k^{\mathrm{CI}}) = -\alpha A_k$. -/
@[simp]
theorem re_chebIPole_eq (n : ℕ) (ε : ℝ) (k : ℕ) :
    (chebIPole n ε k).re = -chebAlpha n ε * bwA n k := by
  rw [chebIPole_def]
  simp

/-- Imaginary part of the $k$-th Chebyshev Type I pole:
$\mathrm{Im}(s_k^{\mathrm{CI}}) = \beta B_k$. -/
@[simp]
theorem im_chebIPole_eq (n : ℕ) (ε : ℝ) (k : ℕ) :
    (chebIPole n ε k).im = chebBeta n ε * bwB n k := by
  rw [chebIPole_def]
  simp

/-- Hurwitz stability of Chebyshev Type I poles: for $1 \le k \le n$ and $\varepsilon > 0$,
$\mathrm{Re}(s_k^{\mathrm{CI}}) < 0$. -/
theorem re_chebIPole_neg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (chebIPole n ε k).re < 0 := by
  rw [re_chebIPole_eq]
  have hα := chebAlpha_pos (by omega : 1 ≤ n) hε
  have hA := bwA_pos hk1 hkn
  nlinarith

/-- Every Chebyshev Type I pole for $1 \le k \le n$ and $\varepsilon > 0$ is nonzero. -/
theorem chebIPole_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    chebIPole n ε k ≠ 0 := by
  intro h0
  have hre := re_chebIPole_neg hk1 hkn hε
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Squared modulus $\mathrm{normSq}(s_k^{\mathrm{CI}}) = \rho_k^2$. -/
@[simp]
theorem normSq_chebIPole (n : ℕ) (ε : ℝ) (k : ℕ) :
    Complex.normSq (chebIPole n ε k) = chebRhoSq n ε k := by
  rw [chebIPole_def, chebRhoSq_def, Complex.normSq_apply]
  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, add_zero, add_im, neg_im, mul_im, one_mul, zero_add]
  ring

/-- For $1 \le k \le n$ and $\varepsilon > 0$, $\rho_k^2 = |s_k^{\mathrm{CI}}|^2 > 0$. -/
theorem chebRhoSq_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < chebRhoSq n ε k := by
  rw [← normSq_chebIPole]
  exact Complex.normSq_pos.mpr (chebIPole_ne_zero hk1 hkn hε)

/-- Ellipse equation $(\mathrm{Re}(s_k^{\mathrm{CI}}) / \alpha)^2 +
(\mathrm{Im}(s_k^{\mathrm{CI}}) / \beta)^2 = 1$ for $n \ge 1$ and $\varepsilon > 0$. -/
theorem chebIPole_ellipse {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ((chebIPole n ε k).re / chebAlpha n ε) ^ 2 +
      ((chebIPole n ε k).im / chebBeta n ε) ^ 2 = 1 := by
  have hα : chebAlpha n ε ≠ 0 := (chebAlpha_pos hn hε).ne'
  have hβ : chebBeta n ε ≠ 0 := (zero_lt_one.trans (one_lt_chebBeta hn hε)).ne'
  rw [re_chebIPole_eq, im_chebIPole_eq, neg_mul, neg_div, mul_div_cancel_left₀ _ hα,
    mul_div_cancel_left₀ _ hβ, neg_sq]
  exact bwA_sq_add_bwB_sq n k

/-- Joukowski parametrization of Chebyshev Type I poles:
$s_k^{\mathrm{CI}} = \frac{1}{2}(\mathrm{e}^\lambda s_k^{\mathrm{BW}} -
(\mathrm{e}^\lambda s_k^{\mathrm{BW}})^{-1})$. -/
theorem chebIPole_joukowsky_sub (n : ℕ) (ε : ℝ) (k : ℕ) :
    chebIPole n ε k =
      ((Complex.exp (chebLambda n ε) * bwPole n k) -
        (Complex.exp (chebLambda n ε) * bwPole n k)⁻¹) / 2 := by
  have hbw_inv : (bwPole n k)⁻¹ = -(bwA n k : ℂ) - Complex.I * (bwB n k : ℂ) := by
    have hmul : bwPole n k * (-(bwA n k : ℂ) - Complex.I * (bwB n k : ℂ)) = 1 := by
      rw [bwPole_def]
      have hsq : ((bwA n k : ℂ) ^ 2 + (bwB n k : ℂ) ^ 2) = 1 := by
        exact_mod_cast bwA_sq_add_bwB_sq n k
      linear_combination -(bwB n k : ℂ) ^ 2 * Complex.I_sq + hsq
    exact inv_eq_of_mul_eq_one_right hmul
  rw [chebIPole_def, chebAlpha_def, chebBeta_def, Real.sinh_eq, Real.cosh_eq,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg, mul_inv,
    hbw_inv, bwPole_def]
  push_cast
  ring

/-- Relation to `Complex.joukowsky`:
$-\mathrm{i} s_k^{\mathrm{CI}} = \mathrm{Complex.joukowsky}(\mathrm{e}^\lambda
(-\mathrm{i} s_k^{\mathrm{BW}}))$. -/
theorem neg_I_mul_chebIPole_eq_joukowsky (n : ℕ) (ε : ℝ) (k : ℕ) :
    -Complex.I * chebIPole n ε k =
      Complex.joukowsky (Complex.exp (chebLambda n ε) * (-Complex.I * bwPole n k)) := by
  rw [chebIPole_joukowsky_sub, Complex.joukowsky_def]
  set z : ℂ := Complex.exp (chebLambda n ε) * bwPole n k
  have hz : z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by
    intro h0
    have hn1 := norm_bwPole_eq_one n k
    rw [h0, norm_zero] at hn1
    norm_num at hn1)
  have h1 : Complex.exp (chebLambda n ε) * (-Complex.I * bwPole n k) = -Complex.I * z := by
    simp only [z]
    ring
  have hinv : (-Complex.I * z)⁻¹ = Complex.I * z⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      (-Complex.I * z) * (Complex.I * z⁻¹) = (-Complex.I ^ 2) * (z * z⁻¹) := by ring
      _ = 1 := by rw [Complex.I_sq, mul_inv_cancel₀ hz]; norm_num
  rw [h1, hinv]
  ring

/-- Characteristic root equation $\varepsilon^2 (T_n(-\mathrm{i} s_k^{\mathrm{CI}}))^2 = -1$
for Chebyshev Type I poles ($n \ge 1$, $\varepsilon > 0$). -/
theorem chebIPole_root_chebyshevT {n k : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) ^ 2 *
      ((Polynomial.Chebyshev.T ℂ n).eval (-Complex.I * chebIPole n ε k)) ^ 2 = -1 := by
  set ζ : ℂ := Complex.exp (chebLambda n ε) * (-Complex.I * bwPole n k)
  set y : ℂ := (((n : ℝ) * chebLambda n ε : ℝ) : ℂ)
  have hζ0 : ζ ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (by
        intro h0
        have hn1 := norm_bwPole_eq_one n k
        rw [h0, norm_zero] at hn1
        norm_num at hn1))
  have hζn : ζ ^ (2 * n) = -(Complex.exp y ^ 2) := by
    have hpow : ζ ^ (2 * n) =
        Complex.exp (chebLambda n ε) ^ (2 * n) * (-Complex.I * bwPole n k) ^ (2 * n) :=
      mul_pow _ _ _
    rw [hpow, neg_I_mul_bwPole_pow_two_mul hn, mul_neg_one, ← Complex.exp_nat_mul]
    have harg : ((2 * n : ℕ) : ℂ) * (chebLambda n ε : ℂ) = 2 * y := by
      simp only [y, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    rw [harg, two_mul, Complex.exp_add, sq]
  rw [neg_I_mul_chebIPole_eq_joukowsky, Complex.eval_chebyshevT_joukowsky hζ0 n]
  have hsq : ((ζ ^ (n : ℤ) + ζ ^ (-(n : ℤ))) / 2) ^ 2 =
      (ζ ^ (2 * n) + 2 + (ζ ^ (2 * n))⁻¹) / 4 := by
    have h1 : ζ ^ (n : ℤ) = ζ ^ n := zpow_natCast ζ n
    have h2 : ζ ^ (-(n : ℤ)) = (ζ ^ n)⁻¹ := zpow_neg_coe_of_pos ζ (by omega)
    have h3 : ζ ^ (2 * n) = (ζ ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h1, h2, h3]
    have hzn : ζ ^ n ≠ 0 := pow_ne_zero n hζ0
    field_simp [hzn]
    ring
  rw [hsq, hζn, inv_neg, ← inv_pow, ← Complex.exp_neg]
  have hsinh : ((Complex.exp y - Complex.exp (-y)) / 2 : ℂ) = ((1 / ε : ℝ) : ℂ) := by
    have hs := sinh_n_mul_chebLambda hn ε
    rw [Real.sinh_eq] at hs
    have hsc : (((Real.exp ((n : ℝ) * chebLambda n ε) -
        Real.exp (-((n : ℝ) * chebLambda n ε))) / 2 : ℝ) : ℂ) = ((1 / ε : ℝ) : ℂ) :=
      congr_arg Complex.ofReal hs
    simpa only [y, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using hsc
  have hquad : (-(Complex.exp y ^ 2) + 2 + -(Complex.exp (-y) ^ 2)) / 4 =
      -(((Complex.exp y - Complex.exp (-y)) / 2) ^ 2) := by
    have hexp_mul : Complex.exp y * Complex.exp (-y) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -(1 / 2 : ℂ) * hexp_mul
  rw [hquad, hsinh]
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  push_cast
  field_simp [hε0]

/-- Radical root equation $(e^\lambda (-\mathrm{i} s_k^{\mathrm{BW}}))^{2n} =
-(1/\varepsilon + \sqrt{1 + 1/\varepsilon^2})^2$ (Section 4.3, line 420). -/
theorem chebIPole_root_radicals {n k : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    (Complex.exp (chebLambda n ε) * (-Complex.I * bwPole n k)) ^ (2 * n) =
      -(((1 / ε + Real.sqrt (1 + 1 / ε ^ 2) : ℝ) : ℂ) ^ 2) := by
  rw [mul_pow, neg_I_mul_bwPole_pow_two_mul hn, mul_neg_one, ← Complex.exp_nat_mul]
  have harg : ((2 * n : ℕ) : ℂ) * (chebLambda n ε : ℂ) =
      (((2 : ℝ) * ((n : ℝ) * chebLambda n ε) : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, ← Complex.ofReal_exp, two_mul, Real.exp_add, ← sq, exp_n_mul_chebLambda hn ε,
    ← Complex.ofReal_pow]

/-- For $n \ge 1$, the points $e^\lambda (-\mathrm{i} s_k^{\mathrm{BW}})$ ($1 \le k \le n$) are
precisely the upper half-plane roots of
$z^{2n} = -(1/\varepsilon + \sqrt{1 + 1/\varepsilon^2})^2$ (Section 4.3, line 420). -/
theorem exp_chebLambda_mul_neg_I_bwPole_iff_uhp_root {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (z : ℂ) :
    z ^ (2 * n) = -(((1 / ε + Real.sqrt (1 + 1 / ε ^ 2) : ℝ) : ℂ) ^ 2) ∧ 0 < z.im ↔
      ∃ k ∈ Finset.Icc 1 n,
        z = Complex.exp (chebLambda n ε) * (-Complex.I * bwPole n k) := by
  set r : ℝ := Real.exp (chebLambda n ε)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_pow : (r : ℂ) ^ (2 * n) =
      ((1 / ε + Real.sqrt (1 + 1 / ε ^ 2) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    have harg : ((2 * n : ℕ) : ℝ) * chebLambda n ε =
        2 * ((n : ℝ) * chebLambda n ε) := by
      push_cast; ring
    rw [harg, two_mul, Real.exp_add, ← sq, exp_n_mul_chebLambda hn ε, Complex.ofReal_pow]
  have hiff := exp_I_mul_bwAngle_iff_uhp_root hn (z / (r : ℂ))
  have him : (z / (r : ℂ)).im = z.im / r := Complex.div_ofReal_im z r
  have him_pos : 0 < (z / (r : ℂ)).im ↔ 0 < z.im := by
    rw [him, div_pos_iff_of_pos_right hr_pos]
  have hdiv_pow : (z / (r : ℂ)) ^ (2 * n) = -1 ↔
      z ^ (2 * n) = -(((1 / ε + Real.sqrt (1 + 1 / ε ^ 2) : ℝ) : ℂ) ^ 2) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hr_ne), neg_one_mul, hr_pow]
  rw [hdiv_pow, him_pos] at hiff
  constructor
  · intro hz
    rcases hiff.mp hz with ⟨k, hk, hquot⟩
    refine ⟨k, hk, ?_⟩
    have hrot : Complex.exp (Complex.I * (bwAngle n k : ℂ)) = -Complex.I * bwPole n k := by
      rw [bwPole_eq_I_mul_exp, ← mul_assoc, neg_mul, ← sq, Complex.I_sq, neg_neg, one_mul]
    rw [← hrot, ← hquot, ← Complex.ofReal_exp]
    exact (mul_div_cancel₀ z hr_ne).symm
  · rintro ⟨k, hk, rfl⟩
    refine hiff.mpr ⟨k, hk, ?_⟩
    have hrot : Complex.exp (Complex.I * (bwAngle n k : ℂ)) = -Complex.I * bwPole n k := by
      rw [bwPole_eq_I_mul_exp, ← mul_assoc, neg_mul, ← sq, Complex.I_sq, neg_neg, one_mul]
    rw [← Complex.ofReal_exp, mul_div_cancel_left₀ _ hr_ne, hrot]

/-- Complex-conjugate pairing $s_{n + 1 - k}^{\mathrm{CI}} = \overline{s_k^{\mathrm{CI}}}$. -/
theorem chebIPole_mirror_conj {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) (ε : ℝ) :
    chebIPole n ε (n + 1 - k) = starRingEnd ℂ (chebIPole n ε k) := by
  rw [chebIPole_def, chebIPole_def, bwA_mirror hn hkn, bwB_mirror hn hkn]
  simp

/-- Odd-order real pole $s_{m+1}^{\mathrm{CI}} = -\alpha$ for $n = 2m + 1$. -/
theorem chebIPole_odd_mid_eq_neg_alpha (m : ℕ) (ε : ℝ) :
    chebIPole (2 * m + 1) ε (m + 1) = -(chebAlpha (2 * m + 1) ε : ℂ) := by
  rw [chebIPole_def, bwA_odd_mid, bwB_odd_mid]
  simp

/-- Quadratic real-coefficient factor $(s - s_k^{\mathrm{CI}})(s - s_{n + 1 - k}^{\mathrm{CI}}) =
s^2 + 2 \alpha A_k s + \rho_k^2$. -/
theorem chebIPole_pair_quadratic {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) (ε : ℝ) (s : ℂ) :
    (s - chebIPole n ε k) * (s - chebIPole n ε (n + 1 - k)) =
      s ^ 2 + 2 * (chebAlpha n ε * bwA n k : ℂ) * s + (chebRhoSq n ε k : ℂ) := by
  rw [chebIPole_def, chebIPole_def, chebRhoSq_def, bwA_mirror hn hkn, bwB_mirror hn hkn]
  push_cast
  linear_combination -(chebBeta n ε * bwB n k : ℂ) ^ 2 * Complex.I_sq

private lemma chebIPoly_pair_quadratic {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) (ε : ℝ) :
    (Polynomial.X - Polynomial.C (chebIPole n ε k)) *
      (Polynomial.X - Polynomial.C (chebIPole n ε (n + 1 - k))) =
      Polynomial.X ^ 2 + Polynomial.C (2 * (chebAlpha n ε * bwA n k : ℂ)) * Polynomial.X +
        Polynomial.C (chebRhoSq n ε k : ℂ) := by
  have hsum : chebIPole n ε k + chebIPole n ε (n + 1 - k) =
      -(2 * (chebAlpha n ε * bwA n k : ℂ)) := by
    rw [chebIPole_def, chebIPole_def, bwA_mirror hn hkn, bwB_mirror hn hkn]
    push_cast
    ring
  have hprod : chebIPole n ε k * chebIPole n ε (n + 1 - k) = (chebRhoSq n ε k : ℂ) := by
    have h0 := chebIPole_pair_quadratic hn hkn ε 0
    simpa using h0
  calc
    (Polynomial.X - Polynomial.C (chebIPole n ε k)) *
        (Polynomial.X - Polynomial.C (chebIPole n ε (n + 1 - k)))
        = Polynomial.X ^ 2 -
            Polynomial.C (chebIPole n ε k + chebIPole n ε (n + 1 - k)) * Polynomial.X +
            Polynomial.C (chebIPole n ε k * chebIPole n ε (n + 1 - k)) := by
          simp only [map_add, map_mul]
          ring
    _ = Polynomial.X ^ 2 + Polynomial.C (2 * (chebAlpha n ε * bwA n k : ℂ)) * Polynomial.X +
          Polynomial.C (chebRhoSq n ε k : ℂ) := by
          rw [hsum, hprod, map_neg]
          ring

private lemma chebIPoly_prod_eq_quad (n : ℕ) (ε : ℝ) :
    ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (chebIPole n ε k)) =
      if Even n then
        ∏ k ∈ Finset.Icc 1 (n / 2),
          (Polynomial.X ^ 2 + Polynomial.C (2 * (chebAlpha n ε * bwA n k : ℂ)) * Polynomial.X +
            Polynomial.C (chebRhoSq n ε k : ℂ))
      else
        (Polynomial.X + Polynomial.C (chebAlpha n ε : ℂ)) *
          ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
            (Polynomial.X ^ 2 +
              Polynomial.C (2 * (chebAlpha n ε * bwA n k : ℂ)) * Polynomial.X +
              Polynomial.C (chebRhoSq n ε k : ℂ)) := by
  have h := prod_Icc_linear_eq_quad n (chebIPole n ε)
    (fun k ↦ Polynomial.X ^ 2 +
      Polynomial.C (2 * (chebAlpha n ε * bwA n k : ℂ)) * Polynomial.X +
      Polynomial.C (chebRhoSq n ε k : ℂ))
    (-(chebAlpha n ε : ℂ))
    (fun k hk1 hkm ↦ chebIPoly_pair_quadratic (by omega) (by omega) ε)
    (fun m hm ↦ by subst hm; exact chebIPole_odd_mid_eq_neg_alpha m ε)
  simpa only [map_neg, sub_neg_eq_add] using h

/-- Equivalence between the pole-product and quadratic-factor forms of the Chebyshev Type I
transfer function $H^{\mathrm{CI}}(s)$. -/
theorem chebyshevIH_eq_quad (n : ℕ) (ε : ℝ) (s : ℂ) :
    chebyshevIH n ε s = chebyshevIHQuad n ε s := by
  rw [chebyshevIH_def, chebyshevIHQuad_def]
  have heval := congr_arg (Polynomial.eval s) (chebIPoly_prod_eq_quad n ε)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at heval
  rw [heval]
  split_ifs with hev <;>
    simp [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, mul_assoc]

/-- Equivalence between the linear-factor and quadratic-factor spectral Chebyshev Type I
operators $W^{\mathrm{CI}}(P)$ in any unital $\mathbb{C}$-algebra `A`. -/
theorem chebyshevIW_eq_quad {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (ε : ℝ) (P : A) (invOp : A → A) :
    let _ : Algebra ℝ A := Algebra.compHom A (algebraMap ℝ ℂ)
    chebyshevIW n ε P invOp = chebyshevIWQuad n ε P invOp := by
  dsimp only
  rw [chebyshevIW_def, chebyshevIWQuad_def]
  have hlin : ((List.range' 1 n).map (fun k ↦ P - chebIPole n ε k • (1 : A))).prod =
      aeval P (∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (chebIPole n ε k))) := by
    rw [← aeval_range'_prod]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp [Algebra.smul_def]
  rw [hlin, chebIPoly_prod_eq_quad]
  split_ifs with hev
  · congr 1
    · simp
    · congr 1
      rw [← aeval_range'_prod]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      simp only [aeval_X, aeval_C, map_add, map_pow, map_mul, map_ofNat, Algebra.smul_def,
        mul_assoc, mul_one]
      rfl
  · congr 1
    · simp
    · congr 1
      rw [map_mul, ← aeval_range'_prod]
      congr 1
      · simp only [aeval_X, aeval_C, map_add, Algebra.smul_def, mul_one]
        rfl
      · congr 1
        refine List.map_congr_left fun k _ ↦ ?_
        simp only [aeval_X, aeval_C, map_add, map_pow, map_mul, map_ofNat, Algebra.smul_def,
          mul_assoc, mul_one]
        rfl

private lemma chebIPole_inj {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (chebIPole n ε) (Finset.Icc 1 n : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have him : (chebIPole n ε a).im = (chebIPole n ε b).im := congr_arg Complex.im hab
  rw [im_chebIPole_eq, im_chebIPole_eq] at him
  have hβ : chebBeta n ε ≠ 0 := (zero_lt_one.trans (one_lt_chebBeta hn hε)).ne'
  have hB : bwB n a = bwB n b := mul_left_cancel₀ hβ him
  rw [bwB_def, bwB_def] at hB
  have ha_mem : bwAngle n a ∈ Set.Icc 0 Real.pi :=
    ⟨(bwAngle_pos ha.1 ha.2).le, (bwAngle_lt_pi ha.1 ha.2).le⟩
  have hb_mem : bwAngle n b ∈ Set.Icc 0 Real.pi :=
    ⟨(bwAngle_pos hb.1 hb.2).le, (bwAngle_lt_pi hb.1 hb.2).le⟩
  have hang : bwAngle n a = bwAngle n b := Real.strictAntiOn_cos.injOn ha_mem hb_mem hB
  rw [bwAngle_def, bwAngle_def] at hang
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : -Real.pi + 2 * Real.pi * (a : ℝ) = -Real.pi + 2 * Real.pi * (b : ℝ) :=
    (div_left_inj₀ (by positivity)).mp hang
  have h2 : (a : ℝ) = (b : ℝ) := by nlinarith [Real.pi_pos]
  exact Nat.cast_injective h2

private lemma chebI_denom_poly_identity {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ((chebGamma n ε : ℂ) ^ 2 * (-1 : ℂ) ^ n) *
      ∏ k ∈ Finset.Icc 1 n, (z ^ 2 - chebIPole n ε k ^ 2) =
      1 + (ε : ℂ) ^ 2 * ((Polynomial.Chebyshev.T ℂ n).eval (-Complex.I * z)) ^ 2 := by
  have hγ0 : (chebGamma n ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chebGamma_pos n hε).ne'
  set c : ℂ := (chebGamma n ε : ℂ) ^ 2 * (-1 : ℂ) ^ n
  have hc0 : c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hγ0) (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
  set Trot : ℂ[X] :=
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).comp (Polynomial.C (-Complex.I) * Polynomial.X)
  have hlin_deg : (Polynomial.C (-Complex.I) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hlin_lc : (Polynomial.C (-Complex.I) * Polynomial.X).leadingCoeff = -Complex.I :=
    Polynomial.leadingCoeff_C_mul_X _
  have hT_deg : (Polynomial.Chebyshev.T ℂ (n : ℤ)).natDegree = n := by
    simp [Polynomial.Chebyshev.natDegree_T]
  have hT_lc : (Polynomial.Chebyshev.T ℂ (n : ℤ)).leadingCoeff = 2 ^ (n - 1) := by
    simp [Polynomial.Chebyshev.leadingCoeff_T]
  have hTrot_deg : Trot.natDegree = n := by
    rw [Polynomial.natDegree_comp, hT_deg, hlin_deg, mul_one]
  have hTrot_lc : Trot.leadingCoeff = 2 ^ (n - 1) * (-Complex.I) ^ n := by
    rw [Polynomial.leadingCoeff_comp
        (by omega : (Polynomial.C (-Complex.I) * Polynomial.X).natDegree ≠ 0),
      hT_lc, hlin_lc, hT_deg]
  have hTrot_sq_deg : (Trot ^ 2).natDegree = 2 * n := by
    rw [Polynomial.natDegree_pow, hTrot_deg, mul_comm]
  have hTrot_sq_lc : (Trot ^ 2).leadingCoeff = (2 ^ (n - 1) : ℂ) ^ 2 * (-1 : ℂ) ^ n := by
    rw [Polynomial.leadingCoeff_pow, hTrot_lc, mul_pow]
    congr 1
    rw [← pow_mul, mul_comm n 2, pow_mul]
    have hI2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by linear_combination Complex.I_sq
    rw [hI2]
  set R : ℂ[X] := 1 + Polynomial.C ((ε : ℂ) ^ 2) * Trot ^ 2
  have hε2 : (ε : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hε.ne')
  have hterm_deg : (Polynomial.C ((ε : ℂ) ^ 2) * Trot ^ 2).natDegree = 2 * n := by
    rw [Polynomial.natDegree_C_mul hε2, hTrot_sq_deg]
  have hterm_lc : (Polynomial.C ((ε : ℂ) ^ 2) * Trot ^ 2).leadingCoeff = c := by
    dsimp only [c]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hTrot_sq_lc, chebGamma_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hR_deg : R.natDegree = 2 * n := by
    dsimp only [R]
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hterm_deg
    · simp only [Polynomial.natDegree_one]
      rw [hterm_deg]
      omega
  have hR_lc : R.leadingCoeff = c := by
    rw [Polynomial.leadingCoeff, hR_deg]
    dsimp only [R]
    rw [Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add, ← hterm_deg,
      ← Polynomial.leadingCoeff, hterm_lc]
  set P : ℂ[X] := ∏ k ∈ Finset.Icc 1 n, (Polynomial.X ^ 2 - Polynomial.C (chebIPole n ε k ^ 2))
  set Q : ℂ[X] := Polynomial.C c⁻¹ * R
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hP_deg : P.natDegree = 2 * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
      Polynomial.monic_X_pow_sub_C _ two_ne_zero]
    simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, mul_comm]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hR_lc,
      inv_mul_cancel₀ hc0]
  have hQ_deg : Q.natDegree = 2 * n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc0), hR_deg]
  let fpos : ℕ → ℂ := fun k ↦ chebIPole n ε k
  let fneg : ℕ → ℂ := fun k ↦ -chebIPole n ε k
  let S : Finset ℂ := (Finset.Icc 1 n).image fpos ∪ (Finset.Icc 1 n).image fneg
  have hdisj : Disjoint ((Finset.Icc 1 n).image fpos) ((Finset.Icc 1 n).image fneg) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_Icc] at hw1 hw2
    rcases hw1 with ⟨k1, hk1, rfl⟩
    rcases hw2 with ⟨k2, hk2, heq⟩
    have hre : (fpos k1).re = (fneg k2).re := congr_arg Complex.re heq.symm
    simp only [fneg, neg_re] at hre
    have h1 := re_chebIPole_neg hk1.1 hk1.2 hε
    have h2 := re_chebIPole_neg hk2.1 hk2.2 hε
    linarith
  have hneg_inj : Set.InjOn fneg (Finset.Icc 1 n : Set ℕ) :=
    fun a ha b hb hab ↦ chebIPole_inj hn hε ha hb (neg_inj.mp hab)
  have hcardS : S.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn (chebIPole_inj hn hε),
      Finset.card_image_of_injOn hneg_inj, Nat.card_Icc]
    omega
  have hPQ : P = Q := by
    refine monic_prod_Icc_eq_of_roots (2 * n) P Q hP_monic hQ_monic hP_deg hQ_deg S hcardS
      fun w hw ↦ ?_
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hw
    rcases hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨?_, ?_⟩
      · simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_Icc.mpr hk) (by simp [fpos])
      · simp only [Q, R, Trot, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X, fpos]
        rw [chebIPole_root_chebyshevT hn hε, add_neg_cancel, mul_zero]
    · refine ⟨?_, ?_⟩
      · simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_Icc.mpr hk) (by simp [fneg])
      · simp only [Q, R, Trot, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X, fneg]
        have hneg_arg : -Complex.I * -chebIPole n ε k = -(-Complex.I * chebIPole n ε k) := by
          ring
        have hneg1 : ((((n : ℤ).negOnePow : ℤ) : ℂ)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> simp [h]
        rw [hneg_arg, Polynomial.Chebyshev.T_eval_neg, mul_pow, hneg1, one_mul,
          chebIPole_root_chebyshevT hn hε, add_neg_cancel, mul_zero]
  have hev := congr_arg (Polynomial.eval z) hPQ
  have hev' : c * P.eval z = R.eval z := by
    rw [hev]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hc0,
      one_mul]
  simpa [c, P, R, Trot, Polynomial.eval_prod] using hev'

/-- For $n \ge 1$ and $\varepsilon > 0$, the Chebyshev Type I poles $s_k^{\mathrm{CI}}$
($1 \le k \le n$) are precisely the left half-plane roots of
$\varepsilon^2 (T_n(-\mathrm{i} s))^2 = -1$ (Section 4.3, line 404). -/
theorem chebIPole_iff_lhp_root {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    (ε : ℂ) ^ 2 * ((Polynomial.Chebyshev.T ℂ n).eval (-Complex.I * s)) ^ 2 = -1 ∧
      s.re < 0 ↔
      ∃ k ∈ Finset.Icc 1 n, s = chebIPole n ε k := by
  constructor
  · rintro ⟨hroot, hre⟩
    have hid := chebI_denom_poly_identity hn hε s
    rw [hroot, add_neg_cancel] at hid
    have hγ0 : (chebGamma n ε : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (chebGamma_pos n hε).ne'
    have hc0 : (chebGamma n ε : ℂ) ^ 2 * (-1 : ℂ) ^ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hγ0) (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    have hprod : ∏ k ∈ Finset.Icc 1 n, (s ^ 2 - chebIPole n ε k ^ 2) = 0 :=
      (mul_eq_zero.mp hid).resolve_left hc0
    rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨k, hk, hzero⟩
    have hsq : (s - chebIPole n ε k) * (s + chebIPole n ε k) = 0 := by
      linear_combination hzero
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · exact ⟨k, hk, sub_eq_zero.mp hpos⟩
    · have hs_neg : s = -chebIPole n ε k := eq_neg_of_add_eq_zero_left hneg
      simp only [Finset.mem_Icc] at hk
      have hk_re := re_chebIPole_neg hk.1 hk.2 hε
      have hs_re : s.re = -(chebIPole n ε k).re := by rw [hs_neg, Complex.neg_re]
      linarith
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    exact ⟨chebIPole_root_chebyshevT hn hε, re_chebIPole_neg hk.1 hk.2 hε⟩

/-- Exact squared magnitude response of the $n$-th order Chebyshev Type I filter on the imaginary
axis: $|H^{\mathrm{CI}}(\mathrm{i}\omega)|^2 = (1 + \varepsilon^2 (T_n(\omega))^2)^{-1}$ for all
$n \ge 1$, $\varepsilon > 0$, and $\omega \in \mathbb{R}$. -/
theorem normSq_chebyshevIH_I_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    Complex.normSq (chebyshevIH n ε (Complex.I * (ω : ℂ))) =
      (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω) ^ 2)⁻¹ := by
  rw [chebyshevIH_def, map_inv₀, map_mul, Complex.normSq_ofReal]
  congr 1
  have hconj_prod :
      starRingEnd ℂ (∏ k ∈ Finset.Icc 1 n, (Complex.I * (ω : ℂ) - chebIPole n ε k)) =
        ∏ k ∈ Finset.Icc 1 n, (-Complex.I * (ω : ℂ) - chebIPole n ε k) := by
    rw [map_prod]
    have hperm : ∏ k ∈ Finset.Icc 1 n, starRingEnd ℂ (Complex.I * (ω : ℂ) - chebIPole n ε k) =
        ∏ k ∈ Finset.Icc 1 n,
          starRingEnd ℂ (Complex.I * (ω : ℂ) - chebIPole n ε (n + 1 - k)) := by
      refine Finset.prod_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        exact ⟨n + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hidx : n + 1 - (n + 1 - k) = k := by omega
        rw [hidx]
    rw [hperm]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
      chebIPole_mirror_conj hn (by omega) ε, starRingEnd_self_apply]
  have hmul :
      ((chebGamma n ε ^ 2 *
        Complex.normSq (∏ k ∈ Finset.Icc 1 n, (Complex.I * (ω : ℂ) - chebIPole n ε k)) : ℝ) : ℂ) =
        ((1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj, hconj_prod,
      ← Finset.prod_mul_distrib]
    have hconst : (-1 : ℂ) ^ n = ∏ _k ∈ Finset.Icc 1 n, (-1 : ℂ) := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hterm : ∏ k ∈ Finset.Icc 1 n,
        ((Complex.I * (ω : ℂ) - chebIPole n ε k) * (-Complex.I * (ω : ℂ) - chebIPole n ε k)) =
        (-1 : ℂ) ^ n * ∏ k ∈ Finset.Icc 1 n, ((Complex.I * (ω : ℂ)) ^ 2 - chebIPole n ε k ^ 2) := by
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      ring
    rw [hterm, ← mul_assoc, chebI_denom_poly_identity hn hε (Complex.I * (ω : ℂ))]
    have harg : -Complex.I * (Complex.I * (ω : ℂ)) = (ω : ℂ) := by
      linear_combination -(ω : ℂ) * Complex.I_sq
    have hT_cast : (Polynomial.Chebyshev.T ℂ n).eval (ω : ℂ) =
        (((Polynomial.Chebyshev.T ℝ n).eval ω : ℝ) : ℂ) := by
      rw [← Polynomial.Chebyshev.map_T Complex.ofRealHom (n : ℤ), Polynomial.eval_map]
      change _ = Complex.ofRealHom _
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
      rfl
    rw [harg, hT_cast]
    push_cast
    ring
  rw [← sq]
  exact Complex.ofReal_inj.mp hmul

/-- Squared magnitude response of the low-pass cutoff-scaled Chebyshev Type I filter on the
imaginary axis:
$|\hat H^{\mathrm{CI}}(\mathrm{i}\omega)|^2 =
(1 + \varepsilon^2 (T_n(\omega / \hat\Omega))^2)^{-1}$
($n \ge 1$, $\varepsilon > 0$, $\hat\Omega \ne 0$). -/
theorem normSq_lowPass_chebyshevIH_I_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {cutoff : ℝ} (hΩ : cutoff ≠ 0) (ω : ℝ) :
    Complex.normSq
        (lowPassScaleFun (chebyshevIH n ε) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval (ω / cutoff)) ^ 2)⁻¹ := by
  have harg : Complex.I * (ω : ℂ) / (cutoff : ℂ) =
      Complex.I * ((ω / cutoff : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hΩ]
  rw [lowPassScaleFun_def, harg, normSq_chebyshevIH_I_mul hn hε]

/-- Squared magnitude response of the high-pass cutoff-scaled Chebyshev Type I filter on the
imaginary axis:
$|\check H^{\mathrm{CI}}(\mathrm{i}\omega)|^2 =
(1 + \varepsilon^2 (T_n(\hat\Omega / \omega))^2)^{-1}$
($n \ge 1$, $\varepsilon > 0$, $\omega \ne 0$). -/
theorem normSq_highPass_chebyshevIH_I_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (cutoff : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.normSq
        (highPassScaleFun (chebyshevIH n ε) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval (cutoff / ω)) ^ 2)⁻¹ := by
  have harg : (cutoff : ℂ) / (Complex.I * (ω : ℂ)) =
      Complex.I * ((-(cutoff / ω) : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
    linear_combination (cutoff : ℂ) * Complex.I_sq
  have hT_neg_sq : ((Polynomial.Chebyshev.T ℝ n).eval (-(cutoff / ω))) ^ 2 =
      ((Polynomial.Chebyshev.T ℝ n).eval (cutoff / ω)) ^ 2 := by
    have hneg1 : ((((n : ℤ).negOnePow : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> simp [h]
    change ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (-(cutoff / ω))) ^ 2 = _
    rw [Polynomial.Chebyshev.T_eval_neg, mul_pow, hneg1, one_mul]
  rw [highPassScaleFun_def, harg, normSq_chebyshevIH_I_mul hn hε, hT_neg_sq]

/-- Fifth-order Chebyshev Type I poles witness: for $\varepsilon > 0$, the five poles
$s_1^{\mathrm{CI}}, \dots, s_5^{\mathrm{CI}}$ are distinct Hurwitz-stable points on the
ellipse $(\mathrm{Re}\,s / \alpha)^2 + (\mathrm{Im}\,s / \beta)^2 = 1$, with real middle pole
$s_3^{\mathrm{CI}} = -\alpha$. -/
theorem chebyshevI_order_five_poles {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (chebIPole 5 ε) (Finset.Icc 1 5 : Set ℕ) ∧
      (∀ k ∈ Finset.Icc 1 5, (chebIPole 5 ε k).re < 0) ∧
      (∀ k : ℕ, ((chebIPole 5 ε k).re / chebAlpha 5 ε) ^ 2 +
        ((chebIPole 5 ε k).im / chebBeta 5 ε) ^ 2 = 1) ∧
      chebIPole 5 ε 3 = -(chebAlpha 5 ε : ℂ) := by
  refine ⟨chebIPole_inj (by omega) hε, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact re_chebIPole_neg hk.1 hk.2 hε
  · intro k
    exact chebIPole_ellipse (by omega) hε k
  · exact chebIPole_odd_mid_eq_neg_alpha 2 ε

end Papers.arxiv_2508_07206
