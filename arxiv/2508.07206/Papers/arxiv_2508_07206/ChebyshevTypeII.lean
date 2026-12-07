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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2508_07206.ChebyshevTypeI

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Chebyshev Type II Filters and Concrete Spectral Matrix Witness (`arXiv:2508.07206v2`)

Analytic and algebraic properties of Chebyshev Type II (inverse Chebyshev) filters from Section 4.4
of Konstantin A. Rybakov and Egor D. Shermatov, *Applying the Spectral Method for Modeling Linear
Filters: Butterworth, Linkwitz--Riley, and Chebyshev Filters* (`arXiv:2508.07206v2`), together with
a concrete $4 \times 4$ non-degenerate spectral matrix instantiation witness, proved under standard
Lean axioms.

## Main declarations

* `bwB_ne_zero_of_two_mul_sub_one_ne`, `chebIIPole_eq_cart`, `re_chebIIPole_neg`,
  `chebIIPole_joukowsky`, `chebIIZero_root_chebyshevT`, `chebIIZero_iff_root`,
  `chebIIPole_root_chebyshevT`, `chebIIPole_iff_lhp_root`: inversion coordinates, Hurwitz
  stability, inverted Joukowski representation, imaginary-axis zeros, and characteristic root
  equations $T_n(\mathrm{i}/\nu) = 0$ and $\varepsilon^2 T_n^2(-\mathrm{i}/s) = -1$.
* `chebIIPole_mirror_conj`, `chebIIZero_mirror_conj`, `chebIIPole_odd_mid_eq_neg_inv_alpha`,
  `chebyshevIIH_one`, `chebyshevIIH_eq_quad`, `chebyshevIIW_eq_quad`,
  `normSq_chebyshevIIH_zero`, `normSq_chebyshevIIH_I_mul`, `normSq_lowPass_chebyshevIIH_I_mul`,
  `normSq_highPass_chebyshevIIH_I_mul`, `chebyshevII_order_two_poles`,
  `chebyshevII_order_two_witness`: quadratic factorizations, exact squared magnitude responses for
  even and odd orders, and second-order filter witnesses.
* `cosineDiffMatrix4`, `isUnit_cosineDiffMatrix4`, `isUnit_butterworth3_denom_matrix4`,
  `isUnit_chebyshevI2_denom_matrix4`, `concrete_spectral_filter_witness4`: non-degenerate
  $4 \times 4$ cosine derivative matrix $P_4$ and invertible Butterworth / Chebyshev denominators.

## Source correspondence

* `Article_arXiv_v2.tex`, `\label{secFilterExamples}`
  (lines 463--533) and Figure `\label{picChebyshevIIPoly}`.
-/

public section

namespace Papers.arxiv_2508_07206

open Complex Polynomial Set
open scoped Real

/-! ### Chebyshev Type II filters (Section 4.4) -/

/-- For $1 \le k \le n$ with $2k - 1 \ne n$, the cosine coefficient $B_k$ is nonzero so that
$\nu_k^{\mathrm{CII}} = \mathrm{i} / B_k$ is well-defined and finite. -/
theorem bwB_ne_zero_of_two_mul_sub_one_ne {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hkmid : 2 * k - 1 ≠ n) : bwB n k ≠ 0 := by
  rw [bwB_def]
  intro hcos
  have h1 := bwAngle_pos hk1 hkn
  have h2 := bwAngle_lt_pi hk1 hkn
  have heq : bwAngle n k = Real.pi / 2 := by
    rcases lt_trichotomy (bwAngle n k) (Real.pi / 2) with hlt | heq | hgt
    · have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    · exact heq
    · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
      linarith
  rw [bwAngle_def] at heq
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : (2 * (k : ℝ) - 1) * Real.pi = (n : ℝ) * Real.pi := by
    field_simp [hn0] at heq
    linear_combination Real.pi * heq
  have hreal' : 2 * (k : ℝ) - 1 = (n : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hreal
  have hreal'' : 2 * (k : ℝ) = (n : ℝ) + 1 := by linarith
  have hnat'' : 2 * k = n + 1 := by exact_mod_cast hreal''
  exact hkmid (by omega)

/-- Explicit Cartesian coordinates of the $k$-th Chebyshev Type II pole:
$s_k^{\mathrm{CII}} = -\frac{\alpha A_k}{\rho_k^2} - \mathrm{i} \frac{\beta B_k}{\rho_k^2}$. -/
theorem chebIIPole_eq_cart {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    chebIIPole n ε k =
      -((chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) -
        Complex.I * ((chebBeta n ε * bwB n k / chebRhoSq n ε k : ℝ) : ℂ) := by
  have hρ0 : (chebRhoSq n ε k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chebRhoSq_pos hk1 hkn hε).ne'
  rw [chebIIPole_def]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [chebIPole_def]
  have hρ_def : (chebRhoSq n ε k : ℂ) =
      (chebAlpha n ε * bwA n k : ℂ) ^ 2 + (chebBeta n ε * bwB n k : ℂ) ^ 2 := by
    rw [chebRhoSq_def]
    push_cast
    ring
  push_cast
  field_simp [hρ0]
  rw [hρ_def]
  linear_combination -(chebBeta n ε * bwB n k : ℂ) ^ 2 * Complex.I_sq

/-- Inverted Joukowski representation of Chebyshev Type II poles:
$s_k^{\mathrm{CII}} = 2 (\mathrm{e}^\lambda s_k^{\mathrm{BW}} -
(\mathrm{e}^\lambda s_k^{\mathrm{BW}})^{-1})^{-1}$. -/
theorem chebIIPole_joukowsky {n : ℕ} (ε : ℝ) (k : ℕ) :
    chebIIPole n ε k =
      2 * ((Complex.exp (chebLambda n ε) * bwPole n k) -
        (Complex.exp (chebLambda n ε) * bwPole n k)⁻¹)⁻¹ := by
  rw [chebIIPole_def, chebIPole_joukowsky_sub, inv_div]
  ring

/-- Hurwitz stability of Chebyshev Type II poles: for $1 \le k \le n$ and $\varepsilon > 0$,
$\mathrm{Re}(s_k^{\mathrm{CII}}) < 0$. -/
theorem re_chebIIPole_neg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (chebIIPole n ε k).re < 0 := by
  rw [chebIIPole_eq_cart hk1 hkn hε]
  simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, sub_zero]
  have hα := chebAlpha_pos (by omega : 1 ≤ n) hε
  have hA := bwA_pos hk1 hkn
  have hρ := chebRhoSq_pos hk1 hkn hε
  have hdiv : 0 < chebAlpha n ε * bwA n k / chebRhoSq n ε k := by positivity
  linarith

/-- Chebyshev Type II zeros satisfy $T_n(\mathrm{i} / \nu_k^{\mathrm{CII}}) = 0$ for
$1 \le k \le n$ with $2k - 1 \ne n$. -/
theorem chebIIZero_root_chebyshevT {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hkmid : 2 * k - 1 ≠ n) :
    (Polynomial.Chebyshev.T ℂ n).eval (Complex.I / chebIIZero n k) = 0 := by
  have hB : (bwB n k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bwB_ne_zero_of_two_mul_sub_one_ne hk1 hkn hkmid)
  have harg_inv : Complex.I / chebIIZero n k = (bwB n k : ℂ) := by
    rw [chebIIZero_def]
    field_simp [Complex.I_ne_zero, hB]
  rw [harg_inv, bwB_def, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos, bwAngle_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℝ) * ((-Real.pi + 2 * Real.pi * (k : ℝ)) / (2 * (n : ℝ))) =
      (k : ℝ) * Real.pi - Real.pi / 2 := by
    field_simp [hn0]
    ring
  have harg_c : ((n : ℤ) : ℂ) *
      (((-Real.pi + 2 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ) =
      (((k : ℝ) * Real.pi - Real.pi / 2 : ℝ) : ℂ) := by
    have hc := congr_arg Complex.ofReal harg
    simpa using hc
  rw [harg_c, ← Complex.ofReal_cos, Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi,
    Complex.ofReal_zero]

/-- Chebyshev Type II poles satisfy
$\varepsilon^2 (T_n(-\mathrm{i} / s_k^{\mathrm{CII}}))^2 = -1$ for $1 \le k \le n$ and
$\varepsilon > 0$. -/
theorem chebIIPole_root_chebyshevT {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) ^ 2 *
      ((Polynomial.Chebyshev.T ℂ n).eval (-Complex.I / chebIIPole n ε k)) ^ 2 = -1 := by
  rw [chebIIPole_def, div_inv_eq_mul]
  exact chebIPole_root_chebyshevT (by omega) hε

/-- For $n \ge 1$ and $\varepsilon > 0$, the Chebyshev Type II poles $s_k^{\mathrm{CII}}$
($1 \le k \le n$) are precisely the left half-plane roots of
$\varepsilon^2 (T_n(-\mathrm{i} / s))^2 = -1$ (Section 4.4, line 485). -/
theorem chebIIPole_iff_lhp_root {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    (ε : ℂ) ^ 2 * ((Polynomial.Chebyshev.T ℂ n).eval (-Complex.I / s)) ^ 2 = -1 ∧
      s.re < 0 ↔
      ∃ k ∈ Finset.Icc 1 n, s = chebIIPole n ε k := by
  constructor
  · rintro ⟨hroot, hre⟩
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hinv_re : (s⁻¹).re < 0 := by
      rw [Complex.inv_re]
      exact div_neg_of_neg_of_pos hre (Complex.normSq_pos.mpr hs0)
    have hroot' : (ε : ℂ) ^ 2 *
        ((Polynomial.Chebyshev.T ℂ n).eval (-Complex.I * s⁻¹)) ^ 2 = -1 := by
      rwa [← div_eq_mul_inv]
    rcases (chebIPole_iff_lhp_root hn hε s⁻¹).mp ⟨hroot', hinv_re⟩ with ⟨k, hk, hinv⟩
    refine ⟨k, hk, ?_⟩
    rw [chebIIPole_def, ← hinv, inv_inv]
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    exact ⟨chebIIPole_root_chebyshevT hk.1 hk.2 hε, re_chebIIPole_neg hk.1 hk.2 hε⟩

/-- Complex-conjugate pairing $s_{n + 1 - k}^{\mathrm{CII}} = \overline{s_k^{\mathrm{CII}}}$. -/
theorem chebIIPole_mirror_conj {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) (ε : ℝ) :
    chebIIPole n ε (n + 1 - k) = starRingEnd ℂ (chebIIPole n ε k) := by
  rw [chebIIPole_def, chebIIPole_def, chebIPole_mirror_conj hn hkn ε, map_inv₀]

/-- Complex-conjugate pairing $\nu_{n + 1 - k}^{\mathrm{CII}} = \overline{\nu_k^{\mathrm{CII}}}$. -/
theorem chebIIZero_mirror_conj {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) :
    chebIIZero n (n + 1 - k) = starRingEnd ℂ (chebIIZero n k) := by
  rw [chebIIZero_def, chebIIZero_def, bwB_mirror hn hkn]
  simp [div_neg, neg_div]

/-- Odd-order real pole $s_{m+1}^{\mathrm{CII}} = -1 / \alpha$ for $n = 2m + 1$ and
$\varepsilon > 0$. -/
theorem chebIIPole_odd_mid_eq_neg_inv_alpha (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    chebIIPole (2 * m + 1) ε (m + 1) = -((1 / chebAlpha (2 * m + 1) ε : ℝ) : ℂ) := by
  have hα : (chebAlpha (2 * m + 1) ε : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chebAlpha_pos (by omega) hε).ne'
  rw [chebIIPole_def, chebIPole_odd_mid_eq_neg_alpha]
  refine inv_eq_of_mul_eq_one_right ?_
  push_cast
  rw [neg_mul_neg, one_div, mul_inv_cancel₀ hα]

/-- For order $n = 1$, the Chebyshev Type II zero index set is empty and $H^{\mathrm{CII}}(s) =
\varepsilon / (s + 1 / \alpha)$. -/
private lemma chebII_filter_Icc_one :
    (Finset.Icc 1 1).filter (fun k ↦ 2 * k - 1 ≠ 1) = ∅ := by
  decide

/-- Explicit first-order Chebyshev Type II transfer function ($n = 1$). -/
theorem chebyshevIIH_one (ε : ℝ) {s : ℂ} (hs : s + ((1 / chebAlpha 1 ε : ℝ) : ℂ) ≠ 0) :
    chebyshevIIH 1 ε s = (ε : ℂ) / (s + ((1 / chebAlpha 1 ε : ℝ) : ℂ)) := by
  rw [chebyshevIIH_def, chebII_filter_Icc_one, Finset.prod_empty, mul_one, chebKappa_def]
  have h1 : ¬ Even 1 := by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), Nat.cast_one, one_mul, Finset.Icc_self,
    Finset.prod_singleton]
  have hmid : chebIIPole 1 ε 1 = -((1 / chebAlpha 1 ε : ℝ) : ℂ) := by
    have h0 := chebIIPole_def 1 ε 1
    rw [h0, show chebIPole 1 ε 1 = -(chebAlpha 1 ε : ℂ) from chebIPole_odd_mid_eq_neg_alpha 0 ε]
    push_cast
    rw [inv_neg, one_div]
  rw [hmid, sub_neg_eq_add]
  exact (eq_div_iff hs).mpr (by rw [mul_assoc, inv_mul_cancel₀ hs, mul_one])

/-- Quadratic real-coefficient pole factor
$(s - s_k^{\mathrm{CII}})(s - s_{n + 1 - k}^{\mathrm{CII}}) =
s^2 + \frac{2 \alpha A_k}{\rho_k^2} s + \frac{1}{\rho_k^2}$. -/
theorem chebIIPole_pair_quadratic {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    (s - chebIIPole n ε k) * (s - chebIIPole n ε (n + 1 - k)) =
      s ^ 2 + ((2 * chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * s +
        ((1 / chebRhoSq n ε k : ℝ) : ℂ) := by
  have hn : 1 ≤ n := by omega
  have hρ0 : (chebRhoSq n ε k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chebRhoSq_pos hk1 hkn hε).ne'
  rw [chebIIPole_eq_cart hk1 hkn hε, chebIIPole_eq_cart (by omega) (by omega) hε,
    bwA_mirror hn (by omega), bwB_mirror hn (by omega),
    show chebRhoSq n ε (n + 1 - k) = chebRhoSq n ε k by
      rw [chebRhoSq_def, chebRhoSq_def, bwA_mirror hn (by omega), bwB_mirror hn (by omega)]; ring]
  have hρ_def : (chebRhoSq n ε k : ℂ) =
      (chebAlpha n ε * bwA n k : ℂ) ^ 2 + (chebBeta n ε * bwB n k : ℂ) ^ 2 := by
    rw [chebRhoSq_def]; push_cast; ring
  push_cast
  field_simp [hρ0]
  rw [hρ_def]
  linear_combination -(chebBeta n ε * bwB n k : ℂ) ^ 2 * Complex.I_sq

/-- Quadratic real-coefficient zero factor
$(s - \nu_k^{\mathrm{CII}})(s - \nu_{n + 1 - k}^{\mathrm{CII}}) = s^2 + 1 / B_k^2$. -/
theorem chebIIZero_pair_quadratic {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hkmid : 2 * k - 1 ≠ n) (s : ℂ) :
    (s - chebIIZero n k) * (s - chebIIZero n (n + 1 - k)) =
      s ^ 2 + ((1 / (bwB n k) ^ 2 : ℝ) : ℂ) := by
  have hn : 1 ≤ n := by omega
  have hB : (bwB n k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bwB_ne_zero_of_two_mul_sub_one_ne hk1 hkn hkmid)
  rw [chebIIZero_def, chebIIZero_def, bwB_mirror hn (by omega)]
  push_cast
  field_simp [hB]
  linear_combination -Complex.I_sq

private lemma chebIIPolePoly_pair_quadratic {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    (Polynomial.X - Polynomial.C (chebIIPole n ε k)) *
      (Polynomial.X - Polynomial.C (chebIIPole n ε (n + 1 - k))) =
      Polynomial.X ^ 2 +
        Polynomial.C ((2 * chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((1 / chebRhoSq n ε k : ℝ) : ℂ) := by
  have h0 := chebIIPole_pair_quadratic hk1 hkn hε 0
  have hsum : chebIIPole n ε k + chebIIPole n ε (n + 1 - k) =
      -((2 * chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) := by
    have h1 := chebIIPole_pair_quadratic hk1 hkn hε 1
    linear_combination h0 - h1
  have hprod : chebIIPole n ε k * chebIIPole n ε (n + 1 - k) =
      ((1 / chebRhoSq n ε k : ℝ) : ℂ) := by
    simpa using h0
  calc
    (Polynomial.X - Polynomial.C (chebIIPole n ε k)) *
        (Polynomial.X - Polynomial.C (chebIIPole n ε (n + 1 - k)))
        = Polynomial.X ^ 2 -
            Polynomial.C (chebIIPole n ε k + chebIIPole n ε (n + 1 - k)) * Polynomial.X +
            Polynomial.C (chebIIPole n ε k * chebIIPole n ε (n + 1 - k)) := by
          simp only [map_add, map_mul]; ring
    _ = Polynomial.X ^ 2 +
          Polynomial.C ((2 * chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((1 / chebRhoSq n ε k : ℝ) : ℂ) := by
          rw [hsum, hprod, map_neg]; ring

private lemma chebIIZeroPoly_pair_quadratic {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hkmid : 2 * k - 1 ≠ n) :
    (Polynomial.X - Polynomial.C (chebIIZero n k)) *
      (Polynomial.X - Polynomial.C (chebIIZero n (n + 1 - k))) =
      Polynomial.X ^ 2 + Polynomial.C ((1 / (bwB n k) ^ 2 : ℝ) : ℂ) := by
  have h0 := chebIIZero_pair_quadratic hk1 hkn hkmid 0
  have hsum : chebIIZero n k + chebIIZero n (n + 1 - k) = 0 := by
    have h1 := chebIIZero_pair_quadratic hk1 hkn hkmid 1
    linear_combination h0 - h1
  have hprod : chebIIZero n k * chebIIZero n (n + 1 - k) =
      ((1 / (bwB n k) ^ 2 : ℝ) : ℂ) := by
    simpa using h0
  calc
    (Polynomial.X - Polynomial.C (chebIIZero n k)) *
        (Polynomial.X - Polynomial.C (chebIIZero n (n + 1 - k)))
        = Polynomial.X ^ 2 -
            Polynomial.C (chebIIZero n k + chebIIZero n (n + 1 - k)) * Polynomial.X +
            Polynomial.C (chebIIZero n k * chebIIZero n (n + 1 - k)) := by
          simp only [map_add, map_mul]; ring
    _ = Polynomial.X ^ 2 + Polynomial.C ((1 / (bwB n k) ^ 2 : ℝ) : ℂ) := by
          rw [hsum, hprod, map_zero]; ring

private lemma chebIIPolePoly_prod_eq_quad {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (chebIIPole n ε k)) =
      if Even n then
        ∏ k ∈ Finset.Icc 1 (n / 2),
          (Polynomial.X ^ 2 +
            Polynomial.C ((2 * chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) * Polynomial.X +
            Polynomial.C ((1 / chebRhoSq n ε k : ℝ) : ℂ))
      else
        (Polynomial.X + Polynomial.C ((1 / chebAlpha n ε : ℝ) : ℂ)) *
          ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
            (Polynomial.X ^ 2 +
              Polynomial.C ((2 * chebAlpha n ε * bwA n k / chebRhoSq n ε k : ℝ) : ℂ) *
                Polynomial.X +
              Polynomial.C ((1 / chebRhoSq n ε k : ℝ) : ℂ)) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, h2m, Nat.mul_div_right _ two_pos,
      prod_Icc_even_pair]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h := chebIIPolePoly_pair_quadratic (n := m + m) hk.1 (by omega) hε
    simpa only [h2m] using h
  · have hodd : ¬ Even (2 * m + 1) := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, Nat.add_sub_cancel,
      Nat.mul_div_right _ two_pos, prod_Icc_odd_pair]
    have hmid : Polynomial.X - Polynomial.C (chebIIPole (2 * m + 1) ε (m + 1)) =
        Polynomial.X + Polynomial.C ((1 / chebAlpha (2 * m + 1) ε : ℝ) : ℂ) := by
      rw [chebIIPole_odd_mid_eq_neg_inv_alpha m hε, map_neg, sub_neg_eq_add]
    rw [hmid]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h := chebIIPolePoly_pair_quadratic (n := 2 * m + 1) hk.1 (by omega) hε
    simpa only [show 2 * m + 1 + 1 - k = 2 * m + 2 - k by omega] using h

private lemma chebIIZeroPoly_prod_eq_quad (n : ℕ) :
    ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n),
      (Polynomial.X - Polynomial.C (chebIIZero n k)) =
      if Even n then
        ∏ k ∈ Finset.Icc 1 (n / 2),
          (Polynomial.X ^ 2 + Polynomial.C ((1 / (bwB n k) ^ 2 : ℝ) : ℂ))
      else
        ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
          (Polynomial.X ^ 2 + Polynomial.C ((1 / (bwB n k) ^ 2 : ℝ) : ℂ)) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    have hfilt : (Finset.Icc 1 (m + m)).filter (fun k ↦ 2 * k - 1 ≠ m + m) =
        Finset.Icc 1 (2 * m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, h2m, Nat.mul_div_right _ two_pos, prod_Icc_even_pair]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h := chebIIZeroPoly_pair_quadratic (n := m + m) hk.1 (by omega) (by omega)
    simpa only [h2m] using h
  · have hodd : ¬ Even (2 * m + 1) := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
    have hfilt : (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ 2 * k - 1 ≠ 2 * m + 1) =
        (Finset.Icc 1 (2 * m + 1)).erase (m + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
      omega
    have hprod_all :=
      prod_Icc_odd_pair m (fun k ↦ Polynomial.X - Polynomial.C (chebIIZero (2 * m + 1) k))
    have hmem : m + 1 ∈ Finset.Icc 1 (2 * m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.mul_prod_erase _ _ hmem] at hprod_all
    have hzero_mid :
        Polynomial.X - Polynomial.C (chebIIZero (2 * m + 1) (m + 1)) = Polynomial.X := by
      rw [chebIIZero_def, bwB_odd_mid, Complex.ofReal_zero, div_zero, map_zero, sub_zero]
    rw [hzero_mid] at hprod_all
    have hX_reg : IsRegular (Polynomial.X : ℂ[X]) := Polynomial.monic_X.isRegular
    have herase_eq : ∏ k ∈ (Finset.Icc 1 (2 * m + 1)).erase (m + 1),
        (Polynomial.X - Polynomial.C (chebIIZero (2 * m + 1) k)) =
        ∏ k ∈ Finset.Icc 1 m,
          ((Polynomial.X - Polynomial.C (chebIIZero (2 * m + 1) k)) *
            (Polynomial.X - Polynomial.C (chebIIZero (2 * m + 1) (2 * m + 2 - k)))) :=
      hX_reg.left hprod_all
    rw [hfilt, herase_eq, Nat.add_sub_cancel, Nat.mul_div_right _ two_pos]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h := chebIIZeroPoly_pair_quadratic (n := 2 * m + 1) hk.1 (by omega) (by omega)
    simpa only [show 2 * m + 1 + 1 - k = 2 * m + 2 - k by omega] using h

/-- Equivalence between the pole-zero and quadratic-factor forms of the Chebyshev Type II
transfer function $H^{\mathrm{CII}}(s)$ for $n \ge 1$ and $\varepsilon > 0$. -/
theorem chebyshevIIH_eq_quad {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    chebyshevIIH n ε s = chebyshevIIHQuad n ε s := by
  rw [chebyshevIIH_def, chebyshevIIHQuad_def]
  have hpole := congr_arg (Polynomial.eval s) (chebIIPolePoly_prod_eq_quad hn hε)
  have hzero := congr_arg (Polynomial.eval s) (chebIIZeroPoly_prod_eq_quad n)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at hpole hzero
  rw [hpole, hzero]
  split_ifs with hev <;>
    simp [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]

/-- Equivalence between the linear-factor and quadratic-factor spectral Chebyshev Type II
operators $W^{\mathrm{CII}}(P)$ in any unital $\mathbb{C}$-algebra `A`. -/
theorem chebyshevIIW_eq_quad {A : Type*} [Ring A] [Algebra ℂ A]
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (P : A) (invOp : A → A) :
    let _ : Algebra ℝ A := Algebra.compHom A (algebraMap ℝ ℂ)
    chebyshevIIW n ε P invOp = chebyshevIIWQuad n ε P invOp := by
  dsimp only
  rw [chebyshevIIW_def, chebyshevIIWQuad_def]
  have hden : ((List.range' 1 n).map (fun k ↦ P - chebIIPole n ε k • (1 : A))).prod =
      aeval P (∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (chebIIPole n ε k))) := by
    rw [← aeval_range'_prod]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp [Algebra.smul_def]
  have hnum : (((List.range' 1 n).filter (fun k ↦ 2 * k - 1 ≠ n)).map
      (fun k ↦ P - chebIIZero n k • (1 : A))).prod =
      aeval P (∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n),
        (Polynomial.X - Polynomial.C (chebIIZero n k))) := by
    have hrange : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
      ext k
      simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · rintro ⟨hk1, hkn⟩
        exact ⟨k - 1, by omega, by omega⟩
    have htoFinset : ((List.range' 1 n).filter (fun k ↦ 2 * k - 1 ≠ n)).toFinset =
        (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n) := by
      rw [List.toFinset_filter, hrange]
      ext k
      simp only [Finset.mem_filter, decide_eq_true_eq]
    have hnodup : ((List.range' 1 n).filter (fun k ↦ 2 * k - 1 ≠ n)).Nodup :=
      List.Nodup.filter _ List.nodup_range'
    rw [← htoFinset,
      List.prod_toFinset (fun k ↦ Polynomial.X - Polynomial.C (chebIIZero n k)) hnodup,
      map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp [Algebra.smul_def]
  rw [hden, hnum, chebIIPolePoly_prod_eq_quad hn hε, chebIIZeroPoly_prod_eq_quad]
  split_ifs with hev
  · congr 1
    congr 1
    · congr 1
      rw [← aeval_range'_prod]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      simp only [aeval_X, aeval_C, map_add, map_pow, map_mul,
        Algebra.smul_def, mul_assoc, mul_one]
      rfl
    · rw [← aeval_range'_prod]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      simp only [aeval_X, aeval_C, map_add, map_pow, Algebra.smul_def, mul_one]
      rfl
  · congr 1
    congr 1
    · congr 1
      rw [map_mul, ← aeval_range'_prod]
      congr 1
      · simp only [aeval_X, aeval_C, map_add, Algebra.smul_def, mul_one]
        rfl
      · congr 1
        refine List.map_congr_left fun k _ ↦ ?_
        simp only [aeval_X, aeval_C, map_add, map_pow, map_mul,
          Algebra.smul_def, mul_assoc, mul_one]
        rfl
    · rw [← aeval_range'_prod]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      simp only [aeval_X, aeval_C, map_add, map_pow, Algebra.smul_def, mul_one]
      rfl

private lemma chebII_chebyshevT_real_poly_eq {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.Chebyshev.T ℝ (n : ℤ) =
      Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (bwB n k)) := by
  set P : ℝ[X] := ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (bwB n k))
  set Q : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (n - 1))⁻¹ * Polynomial.Chebyshev.T ℝ (n : ℤ)
  have hc0 : ((2 : ℝ) ^ (n - 1))⁻¹ ≠ 0 := by positivity
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hT_deg : (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree = n := by
    simp [Polynomial.Chebyshev.natDegree_T]
  have hT_lc : (Polynomial.Chebyshev.T ℝ (n : ℤ)).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
    simp [Polynomial.Chebyshev.leadingCoeff_T]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT_lc,
      inv_mul_cancel₀ (by positivity)]
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_C_mul hc0, hT_deg]
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hcoeff : (P - Q).coeff n = 0 := by
      rw [Polynomial.coeff_sub, ← hP_deg, hP_monic.coeff_natDegree, hP_deg,
        ← hQ_deg, hQ_monic.coeff_natDegree, sub_self]
    have hle_deg : (P - Q).natDegree ≤ n :=
      (Polynomial.natDegree_sub_le P Q).trans (by omega)
    have hne_deg : (P - Q).natDegree ≠ n := by
      intro heq
      exact hsub_ne (Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, heq, hcoeff]))
    let S : Finset ℝ := (Finset.Icc 1 n).image (bwB n)
    have hinjB : Set.InjOn (bwB n) (Finset.Icc 1 n : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      rw [bwB_def, bwB_def] at hab
      have ha_mem : bwAngle n a ∈ Set.Icc 0 Real.pi :=
        ⟨(bwAngle_pos ha.1 ha.2).le, (bwAngle_lt_pi ha.1 ha.2).le⟩
      have hb_mem : bwAngle n b ∈ Set.Icc 0 Real.pi :=
        ⟨(bwAngle_pos hb.1 hb.2).le, (bwAngle_lt_pi hb.1 hb.2).le⟩
      have hang : bwAngle n a = bwAngle n b := Real.strictAntiOn_cos.injOn ha_mem hb_mem hab
      rw [bwAngle_def, bwAngle_def] at hang
      have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : -Real.pi + 2 * Real.pi * (a : ℝ) = -Real.pi + 2 * Real.pi * (b : ℝ) :=
        (div_left_inj₀ (by positivity)).mp hang
      have h2 : (a : ℝ) = (b : ℝ) := by nlinarith [Real.pi_pos]
      exact Nat.cast_injective h2
    have hcardS : S.card = n := by
      rw [Finset.card_image_of_injOn hinjB, Nat.card_Icc]
      omega
    have hsub_roots : S ⊆ (P - Q).roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, sub_eq_zero]
      simp only [S, Finset.mem_image, Finset.mem_Icc] at hw
      rcases hw with ⟨k, hk, rfl⟩
      have hPk : P.eval (bwB n k) = 0 := by
        simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_Icc.mpr hk) (by simp)
      have hQk : Q.eval (bwB n k) = 0 := by
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, bwB_def,
          Polynomial.Chebyshev.T_real_cos]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [bwAngle_def]
        push_cast
        have harg : (n : ℝ) * ((-Real.pi + 2 * Real.pi * (k : ℝ)) / (2 * (n : ℝ))) =
            (k : ℝ) * Real.pi - Real.pi / 2 := by
          field_simp [hn0]; ring
        rw [harg, Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi, mul_zero]
      rw [hPk, hQk]
    have hle : S.card ≤ (P - Q).natDegree :=
      (Finset.card_le_card hsub_roots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  calc
    Polynomial.Chebyshev.T ℝ (n : ℤ)
        = Polynomial.C ((2 : ℝ) ^ (n - 1)) * Q := by
          simp only [Q, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h2, map_one, one_mul]
    _ = Polynomial.C ((2 : ℝ) ^ (n - 1)) * P := by rw [← hPQ]

private lemma chebII_chebyshevT_eval_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ n).eval x =
      (2 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, (x - bwB n k) := by
  have hev := congr_arg (Polynomial.eval x) (chebII_chebyshevT_real_poly_eq hn)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X] using hev

private lemma chebII_chebyshevT_complex_eval_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Polynomial.Chebyshev.T ℂ n).eval z =
      (2 : ℂ) ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, (z - (bwB n k : ℂ)) := by
  have hmap := congr_arg (Polynomial.map Complex.ofRealHom) (chebII_chebyshevT_real_poly_eq hn)
  rw [Polynomial.Chebyshev.map_T, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    at hmap
  have hev := congr_arg (Polynomial.eval z) hmap
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev
  rw [hev]
  congr 1
  · simp [Complex.ofRealHom]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [Complex.ofRealHom]

/-- For $n \ge 1$ and $\nu \neq 0$, the roots of $T_n(\mathrm{i}/\nu) = 0$ are precisely the
Chebyshev Type II zeros $\nu_k^{\mathrm{CII}}$ ($1 \le k \le n$, $2k - 1 \neq n$)
(Section 4.4, line 481). -/
theorem chebIIZero_iff_root {n : ℕ} (hn : 1 ≤ n) {ν : ℂ} (hν : ν ≠ 0) :
    (Polynomial.Chebyshev.T ℂ n).eval (Complex.I / ν) = 0 ↔
      ∃ k ∈ Finset.Icc 1 n, 2 * k - 1 ≠ n ∧ ν = chebIIZero n k := by
  constructor
  · intro hroot
    rw [chebII_chebyshevT_complex_eval_eq hn] at hroot
    have h2 : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hprod := (mul_eq_zero.mp hroot).resolve_left h2
    rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨k, hk, hk0⟩
    simp only [Finset.mem_Icc] at hk
    have hdiv : Complex.I / ν = (bwB n k : ℂ) := sub_eq_zero.mp hk0
    have hdiv0 : Complex.I / ν ≠ 0 := div_ne_zero Complex.I_ne_zero hν
    have hBc0 : (bwB n k : ℂ) ≠ 0 := hdiv ▸ hdiv0
    have hB0 : bwB n k ≠ 0 := fun h ↦ hBc0 (by rw [h, Complex.ofReal_zero])
    have hkmid : 2 * k - 1 ≠ n := by
      intro heq
      set m : ℕ := k - 1
      have hn_eq : n = 2 * m + 1 := by omega
      have hk_eq : k = m + 1 := by omega
      rw [hn_eq, hk_eq, bwB_odd_mid] at hB0
      exact hB0 rfl
    refine ⟨k, Finset.mem_Icc.mpr hk, hkmid, ?_⟩
    rw [chebIIZero_def]
    have hmul : Complex.I = (bwB n k : ℂ) * ν := (div_eq_iff hν).mp hdiv
    exact (eq_div_iff hBc0).mpr (by rw [mul_comm, ← hmul])
  · rintro ⟨k, hk, hkmid, rfl⟩
    simp only [Finset.mem_Icc] at hk
    exact chebIIZero_root_chebyshevT hk.1 hk.2 hkmid

/-- Exact DC squared magnitude of the Chebyshev Type II filter at $\omega = 0$:
$|H^{\mathrm{CII}}(0)|^2 = 1 + \varepsilon^2$ for even $n \ge 2$ and
$|H^{\mathrm{CII}}(0)|^2 = 1$ for odd $n \ge 1$. -/
theorem normSq_chebyshevIIH_zero {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Complex.normSq (chebyshevIIH n ε 0) = if Even n then 1 + ε ^ 2 else 1 := by
  have hprod_ipole :
      (chebGamma n ε) ^ 2 * ∏ k ∈ Finset.Icc 1 n, chebRhoSq n ε k =
        if Even n then 1 + ε ^ 2 else 1 := by
    have h0 := normSq_chebyshevIH_I_mul hn hε 0
    rw [chebyshevIH_def, Complex.ofReal_zero, mul_zero, map_inv₀, map_mul,
      Complex.normSq_ofReal, map_prod] at h0
    have hprod_eq : ∏ k ∈ Finset.Icc 1 n, Complex.normSq (0 - chebIPole n ε k) =
        ∏ k ∈ Finset.Icc 1 n, chebRhoSq n ε k := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zero_sub, Complex.normSq_neg, normSq_chebIPole]
    rw [hprod_eq, ← sq] at h0
    have h_eq : (chebGamma n ε) ^ 2 * ∏ k ∈ Finset.Icc 1 n, chebRhoSq n ε k =
        1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval 0) ^ 2 :=
      inv_inj.mp h0
    have hT0 : (Polynomial.Chebyshev.T ℝ n).eval 0 =
        if Even n then (((n / 2 : ℤ).negOnePow : ℤ) : ℝ) else 0 := by
      have ht := Polynomial.Chebyshev.T_eval_zero (R := ℝ) (n : ℤ)
      simp only [Int.even_natCast] at ht
      simpa using ht
    rw [hT0] at h_eq
    split_ifs at h_eq ⊢ with hev
    · rw [h_eq]
      have hsq1 : (((n / 2 : ℤ).negOnePow : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (n / 2 : ℤ).negOnePow with h | h <;> simp [h]
      rw [hsq1, mul_one]
    · rw [h_eq]
      ring
  rw [chebyshevIIH_def, chebKappa_def]
  simp only [zero_sub, map_mul, map_inv₀, map_prod, Complex.normSq_neg, chebIIPole_def,
    normSq_chebIPole, chebIIZero_def, Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal]
  have hB_sq_prod :
      ((2 : ℝ) ^ (n - 1)) ^ 2 *
        ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), bwB n k ^ 2 =
        if Even n then 1 else (n : ℝ) ^ 2 := by
    split_ifs with hev
    · obtain ⟨m, rfl⟩ := hev
      have hfilt : (Finset.Icc 1 (m + m)).filter (fun k ↦ 2 * k - 1 ≠ m + m) =
          Finset.Icc 1 (m + m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt]
      have h0 := chebII_chebyshevT_eval_eq hn 0
      simp only [zero_sub] at h0
      have hT0 : ((Polynomial.Chebyshev.T ℝ (m + m)).eval 0) ^ 2 = 1 := by
        have ht := Polynomial.Chebyshev.T_eval_zero (R := ℝ) ((m + m : ℕ) : ℤ)
        have hev_z : Even ((m + m : ℕ) : ℤ) := ⟨m, by push_cast; ring⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev_z h)] at ht
        have ht' : (Polynomial.Chebyshev.T ℝ (m + m : ℕ)).eval 0 =
            ((((((m + m : ℕ) : ℤ) / 2).negOnePow : ℤ) : ℝ)) := by
          simp only [Nat.cast_add] at ht ⊢
          exact ht
        change ((Polynomial.Chebyshev.T ℝ (m + m : ℕ)).eval 0) ^ 2 = 1
        rw [ht']
        have hneg1 : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ^ 2 = 1 := fun u ↦ by
          rcases Int.units_eq_one_or u with h | h <;> simp [h]
        exact hneg1 _
      have hsq0 : ((2 : ℝ) ^ (m + m - 1) * ∏ k ∈ Finset.Icc 1 (m + m), -bwB (m + m) k) ^ 2 =
          ((2 : ℝ) ^ (m + m - 1)) ^ 2 * ∏ k ∈ Finset.Icc 1 (m + m), bwB (m + m) k ^ 2 := by
        rw [mul_pow, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ neg_sq _
      change ((2 : ℝ) ^ (m + m - 1)) ^ 2 * ∏ k ∈ Finset.Icc 1 (m + m), bwB (m + m) k ^ 2 = 1
      rw [← hsq0, ← h0]
      exact hT0
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
      have hfilt : (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ 2 * k - 1 ≠ 2 * m + 1) =
          (Finset.Icc 1 (2 * m + 1)).erase (m + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
        omega
      rw [hfilt]
      have hpoly : Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ) =
          Polynomial.X * (Polynomial.C ((2 : ℝ) ^ (2 * m)) *
            ∏ k ∈ (Finset.Icc 1 (2 * m + 1)).erase (m + 1),
              (Polynomial.X - Polynomial.C (bwB (2 * m + 1) k))) := by
        refine Polynomial.funext fun x ↦ ?_
        have hx := chebII_chebyshevT_eval_eq hn x
        have hmem : m + 1 ∈ Finset.Icc 1 (2 * m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.mul_prod_erase _ _ hmem, bwB_odd_mid, sub_zero] at hx
        simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub] at hx ⊢
        linarith
      have hderiv := congr_arg Polynomial.derivative hpoly
      rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul] at hderiv
      have hev0 := congr_arg (Polynomial.eval 0) hderiv
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_sub_cancel_right,
        Polynomial.eval_mul, Polynomial.eval_intCast, Polynomial.eval_add, Polynomial.eval_X,
        zero_mul, add_zero, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        zero_sub] at hev0
      have hU0 : ((Polynomial.Chebyshev.U ℝ (2 * (m : ℤ))).eval 0) ^ 2 = 1 := by
        rw [Polynomial.Chebyshev.U_eval_two_mul_zero]
        rcases Int.units_eq_one_or (m : ℤ).negOnePow with h | h <;> simp [h]
      have hsq_d := congr_arg (fun y : ℝ ↦ y ^ 2) hev0
      rw [mul_pow, hU0, mul_one, mul_pow, ← Finset.prod_pow] at hsq_d
      have hneg : ∏ x ∈ (Finset.Icc 1 (2 * m + 1)).erase (m + 1), (-bwB (2 * m + 1) x) ^ 2 =
          ∏ x ∈ (Finset.Icc 1 (2 * m + 1)).erase (m + 1), bwB (2 * m + 1) x ^ 2 :=
        Finset.prod_congr rfl fun k _ ↦ neg_sq _
      rw [hneg] at hsq_d
      push_cast at hsq_d ⊢
      linarith
  have hinv_B :
      ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), (1 / (bwB n k * bwB n k)) =
        (∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), bwB n k ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [one_div, sq]
  rw [hinv_B, Finset.prod_inv_distrib, inv_inv]
  split_ifs at hprod_ipole hB_sq_prod ⊢ with hev
  · rw [chebGamma_def] at hprod_ipole
    have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hε0 : ε ≠ 0 := hε.ne'
    have h3 : (∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), bwB n k ^ 2)⁻¹ =
        ((2 : ℝ) ^ (n - 1)) ^ 2 := by
      rw [inv_eq_iff_eq_inv]
      field_simp [h2] at hB_sq_prod ⊢
      linarith
    rw [h3]
    field_simp [h2, hε0] at hprod_ipole ⊢
    linarith
  · rw [chebGamma_def] at hprod_ipole
    have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hε0 : ε ≠ 0 := hε.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 : (∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n), bwB n k ^ 2)⁻¹ =
        ((2 : ℝ) ^ (n - 1)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [inv_eq_iff_eq_inv]
      field_simp [h2, hn0] at hB_sq_prod ⊢
      linarith
    rw [h3]
    field_simp [h2, hε0, hn0] at hprod_ipole ⊢
    linarith

/-- Exact squared magnitude response of the $n$-th order Chebyshev Type II filter on the imaginary
axis for $\omega \ne 0$:
$|H^{\mathrm{CII}}(\mathrm{i}\omega)|^2 =
\frac{(1 + \varepsilon^2)\varepsilon^2 T_n(\omega^{-1})^2}{1 + \varepsilon^2 T_n(\omega^{-1})^2}$
for even $n \ge 2$ and
$|H^{\mathrm{CII}}(\mathrm{i}\omega)|^2 =
\frac{\varepsilon^2 T_n(\omega^{-1})^2}{1 + \varepsilon^2 T_n(\omega^{-1})^2}$ for odd $n \ge 1$. -/
theorem normSq_chebyshevIIH_I_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {ω : ℝ} (hω : ω ≠ 0) :
    Complex.normSq (chebyshevIIH n ε (Complex.I * (ω : ℂ))) =
      (if Even n then 1 + ε ^ 2 else 1) *
        (ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2) /
        (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hden_rel :
      Complex.normSq (∏ k ∈ Finset.Icc 1 n, (Complex.I * (ω : ℂ) - chebIIPole n ε k)) =
        (ω ^ (2 * n) / ∏ k ∈ Finset.Icc 1 n, chebRhoSq n ε k) *
          Complex.normSq
            (∏ k ∈ Finset.Icc 1 n, (Complex.I * ((-ω⁻¹ : ℝ) : ℂ) - chebIPole n ε k)) := by
    rw [map_prod, map_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_assoc,
      ← Finset.prod_mul_distrib]
    have hcard : (ω : ℝ) ^ (2 * n) = ∏ _k ∈ Finset.Icc 1 n, ω ^ 2 := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, mul_comm]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hp0 : chebIPole n ε k ≠ 0 := chebIPole_ne_zero hk.1 hk.2 hε
    have hfac : Complex.I * (ω : ℂ) - chebIIPole n ε k =
        (chebIPole n ε k)⁻¹ * (-Complex.I * (ω : ℂ)) *
          (Complex.I * ((-ω⁻¹ : ℝ) : ℂ) - chebIPole n ε k) := by
      rw [chebIIPole_def]
      push_cast
      field_simp [hp0, hωc]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, map_mul, map_mul, map_inv₀, normSq_chebIPole, map_mul, Complex.normSq_neg,
      Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    ring
  have hzero_rel :
      (chebKappa n ε) ^ 2 *
        Complex.normSq (∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n),
          (Complex.I * (ω : ℂ) - chebIIZero n k)) =
        (if Even n then 1 + ε ^ 2 else 1) *
          (ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2) *
          ((chebGamma n ε) ^ 2 * ∏ k ∈ Finset.Icc 1 n, chebRhoSq n ε k)⁻¹ *
          ω ^ (2 * n) := by
    have h0 := normSq_chebyshevIIH_zero hn hε
    rw [chebyshevIIH_def] at h0
    simp only [zero_sub, map_mul, map_inv₀, map_prod, Complex.normSq_neg, chebIIPole_def,
      normSq_chebIPole, Finset.prod_inv_distrib, inv_inv] at h0
    have hstep : ∀ k ∈ (Finset.Icc 1 n).filter (fun k ↦ 2 * k - 1 ≠ n),
        Complex.normSq (Complex.I * (ω : ℂ) - chebIIZero n k) =
          ω ^ 2 * (ω⁻¹ - bwB n k) ^ 2 * Complex.normSq (chebIIZero n k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hB : bwB n k ≠ 0 := bwB_ne_zero_of_two_mul_sub_one_ne hk.1.1 hk.1.2 hk.2
      rw [chebIIZero_def, Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal]
      have hdiff : Complex.I * (ω : ℂ) - Complex.I / (bwB n k : ℂ) =
          Complex.I * ((ω - (bwB n k)⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hdiff, map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
      field_simp [hω, hB]
      ring
    rw [map_prod, Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const]
    have hT_inv : ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2 =
        ((2 : ℝ) ^ (n - 1)) ^ 2 *
          ∏ k ∈ Finset.Icc 1 n, (ω⁻¹ - bwB n k) ^ 2 := by
      rw [chebII_chebyshevT_eval_eq hn ω⁻¹, mul_pow, ← Finset.prod_pow]
    rw [hT_inv, chebGamma_def]
    split_ifs at h0 ⊢ with hev
    · obtain ⟨m, rfl⟩ := hev
      have hfilt : (Finset.Icc 1 (m + m)).filter (fun k ↦ 2 * k - 1 ≠ m + m) =
          Finset.Icc 1 (m + m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt] at h0 ⊢
      rw [Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
      have hρ0 : ∏ k ∈ Finset.Icc 1 (m + m), chebRhoSq (m + m) ε k ≠ 0 :=
        (Finset.prod_pos fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          exact chebRhoSq_pos hk.1 hk.2 hε).ne'
      rw [← h0]
      have hsqk : Complex.normSq (chebKappa (m + m) ε : ℂ) = (chebKappa (m + m) ε) ^ 2 := by
        rw [Complex.normSq_ofReal, sq]
      rw [hsqk]
      have hpow : (2 : ℝ) ^ (m + m - 1) ≠ 0 := by positivity
      field_simp [hρ0, hpow]
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
      have hfilt : (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ 2 * k - 1 ≠ 2 * m + 1) =
          (Finset.Icc 1 (2 * m + 1)).erase (m + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]; omega
      rw [hfilt] at h0 ⊢
      have hmem : m + 1 ∈ Finset.Icc 1 (2 * m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_er : ((Finset.Icc 1 (2 * m + 1)).erase (m + 1)).card = 2 * m := by
        rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]; omega
      rw [hcard_er, ← pow_mul]
      have hsplit_B : ∏ k ∈ Finset.Icc 1 (2 * m + 1), (ω⁻¹ - bwB (2 * m + 1) k) ^ 2 =
          (ω⁻¹) ^ 2 *
            ∏ k ∈ (Finset.Icc 1 (2 * m + 1)).erase (m + 1), (ω⁻¹ - bwB (2 * m + 1) k) ^ 2 := by
        rw [← Finset.mul_prod_erase _ _ hmem, bwB_odd_mid, sub_zero]
      rw [hsplit_B]
      have hρ0 : ∏ k ∈ Finset.Icc 1 (2 * m + 1), chebRhoSq (2 * m + 1) ε k ≠ 0 :=
        (Finset.prod_pos fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          exact chebRhoSq_pos hk.1 hk.2 hε).ne'
      rw [← h0]
      have hsqk : Complex.normSq (chebKappa (2 * m + 1) ε : ℂ) =
          (chebKappa (2 * m + 1) ε) ^ 2 := by
        rw [Complex.normSq_ofReal, sq]
      rw [hsqk]
      have hpow : (2 : ℝ) ^ (2 * m + 1 - 1) ≠ 0 := by positivity
      field_simp [hρ0, hω, hpow]
      ring
  have hCI_mag := normSq_chebyshevIH_I_mul hn hε (-ω⁻¹)
  have hT_neg_sq : ((Polynomial.Chebyshev.T ℝ n).eval (-ω⁻¹)) ^ 2 =
      ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2 := by
    have hneg1 : ((((n : ℤ).negOnePow : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> simp [h]
    change ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (-ω⁻¹)) ^ 2 = _
    rw [Polynomial.Chebyshev.T_eval_neg, mul_pow, hneg1, one_mul]
  rw [chebyshevIH_def, map_inv₀, map_mul, Complex.normSq_ofReal, ← sq, hT_neg_sq] at hCI_mag
  have hpos_rhs : 0 < 1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2 := by positivity
  have hγ0 : (chebGamma n ε) ^ 2 ≠ 0 := pow_ne_zero 2 (chebGamma_pos n hε).ne'
  have hCI_denom :
      Complex.normSq (∏ k ∈ Finset.Icc 1 n, (Complex.I * ((-ω⁻¹ : ℝ) : ℂ) - chebIPole n ε k)) =
        (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval ω⁻¹) ^ 2) / (chebGamma n ε) ^ 2 :=
    eq_div_of_mul_eq hγ0 ((mul_comm _ _).trans (inv_inj.mp hCI_mag))
  rw [chebyshevIIH_def, map_mul, map_mul, map_inv₀, Complex.normSq_ofReal, ← sq, hden_rel,
    hCI_denom, ← mul_assoc, mul_right_comm (chebKappa n ε ^ 2), hzero_rel]
  have hρ0 : ∏ k ∈ Finset.Icc 1 n, chebRhoSq n ε k ≠ 0 :=
    (Finset.prod_pos fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk
      exact chebRhoSq_pos hk.1 hk.2 hε).ne'
  have hωn0 : ω ^ (2 * n) ≠ 0 := pow_ne_zero _ hω
  field_simp [(chebGamma_pos n hε).ne', hρ0, hωn0, hpos_rhs.ne']

/-- Squared magnitude response of the low-pass cutoff-scaled Chebyshev Type II filter on the
imaginary axis ($n \ge 1$, $\varepsilon > 0$, $\hat\Omega \ne 0$, $\omega \ne 0$). -/
theorem normSq_lowPass_chebyshevIIH_I_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {cutoff : ℝ} (hΩ : cutoff ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.normSq
        (lowPassScaleFun (chebyshevIIH n ε) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      (if Even n then 1 + ε ^ 2 else 1) *
        (ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval (cutoff / ω)) ^ 2) /
        (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval (cutoff / ω)) ^ 2) := by
  have hdiv_ne : ω / cutoff ≠ 0 := div_ne_zero hω hΩ
  have harg : Complex.I * (ω : ℂ) / (cutoff : ℂ) =
      Complex.I * ((ω / cutoff : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hΩ]
  rw [lowPassScaleFun_def, harg, normSq_chebyshevIIH_I_mul hn hε hdiv_ne, inv_div]

/-- Squared magnitude response of the high-pass cutoff-scaled Chebyshev Type II filter on the
imaginary axis ($n \ge 1$, $\varepsilon > 0$, $\hat\Omega \ne 0$, $\omega \ne 0$). -/
theorem normSq_highPass_chebyshevIIH_I_mul {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {cutoff : ℝ} (hΩ : cutoff ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.normSq
        (highPassScaleFun (chebyshevIIH n ε) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      (if Even n then 1 + ε ^ 2 else 1) *
        (ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval (ω / cutoff)) ^ 2) /
        (1 + ε ^ 2 * ((Polynomial.Chebyshev.T ℝ n).eval (ω / cutoff)) ^ 2) := by
  have hdiv_ne : -(cutoff / ω) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hΩ hω)
  have harg : (cutoff : ℂ) / (Complex.I * (ω : ℂ)) =
      Complex.I * ((-(cutoff / ω) : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
    linear_combination (cutoff : ℂ) * Complex.I_sq
  have hT_neg_sq : ((Polynomial.Chebyshev.T ℝ n).eval (-(cutoff / ω))⁻¹) ^ 2 =
      ((Polynomial.Chebyshev.T ℝ n).eval (ω / cutoff)) ^ 2 := by
    rw [inv_neg, inv_div]
    have hneg1 : ((((n : ℤ).negOnePow : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> simp [h]
    change ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (-(ω / cutoff))) ^ 2 = _
    rw [Polynomial.Chebyshev.T_eval_neg, mul_pow, hneg1, one_mul]
  rw [highPassScaleFun_def, harg, normSq_chebyshevIIH_I_mul hn hε hdiv_ne, hT_neg_sq]

/-- Second-order Chebyshev Type II poles and zeros (Figure 4, $n = 2$): distinct Hurwitz-stable
conjugate poles $s_2^{\mathrm{CII}} = \overline{s_1^{\mathrm{CII}}}$ and imaginary-axis zeros
$\nu_1^{\mathrm{CII}} = \mathrm{i} \sqrt{2}$, $\nu_2^{\mathrm{CII}} = -\mathrm{i} \sqrt{2}$. -/
theorem chebyshevII_order_two_poles {ε : ℝ} (hε : 0 < ε) :
    chebIIPole 2 ε 1 ≠ chebIIPole 2 ε 2 ∧
      ((chebIIPole 2 ε 1).re < 0 ∧ (chebIIPole 2 ε 2).re < 0) ∧
      chebIIPole 2 ε 2 = starRingEnd ℂ (chebIIPole 2 ε 1) ∧
      (chebIIZero 2 1 = Complex.I * (Real.sqrt 2 : ℂ) ∧
        chebIIZero 2 2 = -(Complex.I * (Real.sqrt 2 : ℂ))) := by
  have ha1 : bwAngle 2 1 = Real.pi / 4 := by rw [bwAngle_def]; push_cast; ring
  have hB1 : bwB 2 1 = Real.sqrt 2 / 2 := by
    rw [bwB_def, ha1, Real.cos_pi_div_four]
  have hZ1 : chebIIZero 2 1 = Complex.I * (Real.sqrt 2 : ℂ) := by
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    rw [chebIIZero_def, hB1]
    push_cast
    field_simp [hsq2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hZ2 : chebIIZero 2 2 = -(Complex.I * (Real.sqrt 2 : ℂ)) := by
    have hm := chebIIZero_mirror_conj (n := 2) (k := 1) (by omega) (by omega)
    rw [show (2 + 1 - 1 : ℕ) = 2 by omega, hZ1] at hm
    simpa using hm
  have hconj : chebIIPole 2 ε 2 = starRingEnd ℂ (chebIIPole 2 ε 1) := by
    have hm := chebIIPole_mirror_conj (n := 2) (k := 1) (by omega) (by omega) ε
    simpa [show (2 + 1 - 1 : ℕ) = 2 by omega] using hm
  have him1 : (chebIIPole 2 ε 1).im < 0 := by
    rw [chebIIPole_eq_cart (n := 2) (k := 1) (by omega) (by omega) hε]
    simp only [sub_im, neg_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul]
    have hβ : 0 < chebBeta 2 ε := zero_lt_one.trans (one_lt_chebBeta (by omega) hε)
    have hB1_pos : 0 < bwB 2 1 := by rw [hB1]; positivity
    have hρ : 0 < chebRhoSq 2 ε 1 := chebRhoSq_pos (by omega) (by omega) hε
    have hpos : 0 < chebBeta 2 ε * bwB 2 1 / chebRhoSq 2 ε 1 := by positivity
    linarith
  have hne : chebIIPole 2 ε 1 ≠ chebIIPole 2 ε 2 := by
    intro heq
    have him := congr_arg Complex.im heq
    rw [hconj, Complex.conj_im] at him
    linarith
  exact ⟨hne,
    ⟨re_chebIIPole_neg (by omega) (by omega) hε, re_chebIIPole_neg (by omega) (by omega) hε⟩,
    hconj, ⟨hZ1, hZ2⟩⟩

/-- Second-order Chebyshev Type II filter ($n = 2$): explicit quadratic transfer function and
Hurwitz-stable conjugate poles. -/
theorem chebyshevII_order_two_witness {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    chebyshevIIH 2 ε s =
      (ε : ℂ) * (s ^ 2 + 2) /
        (s ^ 2 + ((2 * chebAlpha 2 ε * bwA 2 1 / chebRhoSq 2 ε 1 : ℝ) : ℂ) * s +
          ((1 / chebRhoSq 2 ε 1 : ℝ) : ℂ)) := by
  rw [chebyshevIIH_eq_quad (by omega) hε, chebyshevIIHQuad_def, chebKappa_def]
  have hev : Even 2 := ⟨1, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
  simp only [Nat.div_self two_pos, Finset.Icc_self, Finset.prod_singleton]
  have ha1 : bwAngle 2 1 = Real.pi / 4 := by rw [bwAngle_def]; push_cast; ring
  have hBsq : (bwB 2 1) ^ 2 = 1 / 2 := by
    rw [bwB_def, ha1, Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [hBsq]
  norm_num [div_eq_mul_inv]
  ring

/-! ### Concrete non-degenerate spectral matrix witness (`Fin 4`) -/

/-- The explicit $4 \times 4$ cosine-basis differentiation matrix $P_4$ on $[0, 1]$. -/
noncomputable def cosineDiffMatrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun i j : Fin 4 ↦ diffBlockFormula 1 i.val j.val)

theorem cosineDiffMatrix4_def :
    cosineDiffMatrix4 = Matrix.of (fun i j : Fin 4 ↦ diffBlockFormula 1 i.val j.val) := by
  rw [cosineDiffMatrix4]

private noncomputable def scaleDiag4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.sqrt 2, 1, 1, 1]

private noncomputable def scaleDiagInv4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(Real.sqrt 2)⁻¹, 1, 1, 1]

private lemma scaleDiag4_mul_inv : scaleDiag4 * scaleDiagInv4 = 1 := by
  have hsq : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [scaleDiag4, scaleDiagInv4, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hsq]

private lemma scaleDiagInv4_mul : scaleDiagInv4 * scaleDiag4 = 1 := by
  have hsq : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [scaleDiag4, scaleDiagInv4, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hsq]

private noncomputable def rationalDiffMatrix4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![ ![1, -2, 2, -2],
       ![1, 2, -10 / 3, 2],
       ![1, 10 / 3, 2, -26 / 5],
       ![1, 2, 26 / 5, 2] ]

private lemma conj_cosineDiffMatrix4 :
    scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4 = rationalDiffMatrix4 := by
  have hsq : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [scaleDiag4, scaleDiagInv4, cosineDiffMatrix4_def, rationalDiffMatrix4,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, diffBlockFormula_def,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num [hsq, h2]

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, Fin.succAbove_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [hs2, hv3, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  ring

private lemma det_rationalDiffMatrix4 : rationalDiffMatrix4.det = 65536 / 225 := by
  rw [rationalDiffMatrix4, det_fin_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.isValue]
  norm_num

/-- Invertibility witness: the $4 \times 4$ cosine derivative matrix $P_4$ has nonzero
determinant $\det(P_4) = 65536 / 225$ and is a unit in `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem isUnit_cosineDiffMatrix4 : IsUnit cosineDiffMatrix4 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : cosineDiffMatrix4.det = rationalDiffMatrix4.det := by
    have hconj := congr_arg Matrix.det conj_cosineDiffMatrix4
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, scaleDiag4_mul_inv,
      Matrix.det_one, one_mul] at hconj
    exact hconj
  rw [hdet, det_rationalDiffMatrix4]
  norm_num

/-- Non-degeneracy witness for the $3$rd-order Butterworth spectral denominator
$(P_4 + E)(P_4^2 + 2 A_1 P_4 + E)$ on `Fin 4`. -/
theorem isUnit_butterworth3_denom_matrix4 :
    IsUnit ((cosineDiffMatrix4 + 1) *
      (cosineDiffMatrix4 ^ 2 + (2 * bwA 3 1) • cosineDiffMatrix4 + 1)) := by
  have ha1 : 2 * bwA 3 1 = 1 := by
    rw [bwA_def, bwAngle_def]
    have hang : (-Real.pi + 2 * Real.pi * ((1 : ℕ) : ℝ)) / (2 * ((3 : ℕ) : ℝ)) =
        Real.pi / 6 := by
      push_cast; ring
    rw [hang, Real.sin_pi_div_six]
    norm_num
  rw [ha1, one_smul, Matrix.isUnit_iff_isUnit_det]
  have hconj_poly :
      scaleDiag4 * ((cosineDiffMatrix4 + 1) * (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1)) *
        scaleDiagInv4 =
        (rationalDiffMatrix4 + 1) * (rationalDiffMatrix4 ^ 2 + rationalDiffMatrix4 + 1) := by
    have hc := conj_cosineDiffMatrix4
    have h1 : scaleDiag4 * (cosineDiffMatrix4 + 1) * scaleDiagInv4 = rationalDiffMatrix4 + 1 := by
      calc
        scaleDiag4 * (cosineDiffMatrix4 + 1) * scaleDiagInv4
            = scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4 + scaleDiag4 * scaleDiagInv4 := by
              noncomm_ring
        _ = rationalDiffMatrix4 + 1 := by rw [hc, scaleDiag4_mul_inv]
    have h2 : scaleDiag4 * (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1) * scaleDiagInv4 =
        rationalDiffMatrix4 ^ 2 + rationalDiffMatrix4 + 1 := by
      calc
        scaleDiag4 * (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1) * scaleDiagInv4
            = (scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4) *
                (scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4) +
              scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4 +
              scaleDiag4 * scaleDiagInv4 -
              scaleDiag4 * cosineDiffMatrix4 * (scaleDiagInv4 * scaleDiag4 - 1) *
                cosineDiffMatrix4 * scaleDiagInv4 := by
              noncomm_ring
        _ = rationalDiffMatrix4 ^ 2 + rationalDiffMatrix4 + 1 := by
              rw [hc, scaleDiag4_mul_inv, scaleDiagInv4_mul, sub_self]
              noncomm_ring
    calc
      scaleDiag4 * ((cosineDiffMatrix4 + 1) * (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1)) *
          scaleDiagInv4
          = (scaleDiag4 * (cosineDiffMatrix4 + 1) * scaleDiagInv4) *
              (scaleDiag4 * (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1) * scaleDiagInv4) -
            scaleDiag4 * (cosineDiffMatrix4 + 1) * (scaleDiagInv4 * scaleDiag4 - 1) *
              (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1) * scaleDiagInv4 := by
            noncomm_ring
      _ = (rationalDiffMatrix4 + 1) * (rationalDiffMatrix4 ^ 2 + rationalDiffMatrix4 + 1) := by
            rw [h1, h2, scaleDiagInv4_mul, sub_self]
            noncomm_ring
  have hdet :
      ((cosineDiffMatrix4 + 1) * (cosineDiffMatrix4 ^ 2 + cosineDiffMatrix4 + 1)).det =
        ((rationalDiffMatrix4 + 1) * (rationalDiffMatrix4 ^ 2 + rationalDiffMatrix4 + 1)).det := by
    have hd := congr_arg Matrix.det hconj_poly
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, scaleDiag4_mul_inv,
      Matrix.det_one, one_mul] at hd
    exact hd
  rw [hdet, rationalDiffMatrix4, det_fin_four]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, sq,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.isValue]
  norm_num

private lemma rationalDiffMatrix4_sq :
    rationalDiffMatrix4 ^ 2 =
      Matrix.of
        ![ ![-1, -10 / 3, 34 / 15, -102 / 5],
           ![5 / 3, -46 / 9, -14 / 15, 70 / 3],
           ![17 / 15, 14 / 15, -7234 / 225, -242 / 15],
           ![51 / 5, 70 / 3, 242 / 15, -526 / 25] ] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rationalDiffMatrix4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue] <;>
    norm_num

/-- Non-degeneracy witness for the $2$nd-order Chebyshev Type I spectral denominator
$P_4^2 + 2 \alpha A_1 P_4 + \rho_1^2 E$ on `Fin 4` for every ripple factor $\varepsilon > 0$
(in particular $\varepsilon = 1 / 10$). -/
theorem isUnit_chebyshevI2_denom_matrix4 {ε : ℝ} (hε : 0 < ε) :
    IsUnit (cosineDiffMatrix4 ^ 2 + (2 * chebAlpha 2 ε * bwA 2 1) • cosineDiffMatrix4 +
      chebRhoSq 2 ε 1 • 1) := by
  set c : ℝ := 2 * chebAlpha 2 ε * bwA 2 1
  set d : ℝ := chebRhoSq 2 ε 1
  have hc : 0 < c := by
    have hα := chebAlpha_pos (by omega : 1 ≤ 2) hε
    have hA := bwA_pos (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)
    positivity
  have hd : 0 < d := chebRhoSq_pos (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) hε
  rw [Matrix.isUnit_iff_isUnit_det]
  have hconj_poly :
      scaleDiag4 * (cosineDiffMatrix4 ^ 2 + c • cosineDiffMatrix4 + d • 1) * scaleDiagInv4 =
        rationalDiffMatrix4 ^ 2 + c • rationalDiffMatrix4 + d • 1 := by
    have h2 : scaleDiag4 * cosineDiffMatrix4 ^ 2 * scaleDiagInv4 = rationalDiffMatrix4 ^ 2 := by
      calc
        scaleDiag4 * cosineDiffMatrix4 ^ 2 * scaleDiagInv4
            = (scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4) *
                (scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4) -
              scaleDiag4 * cosineDiffMatrix4 * (scaleDiagInv4 * scaleDiag4 - 1) *
                cosineDiffMatrix4 * scaleDiagInv4 := by
              noncomm_ring
        _ = rationalDiffMatrix4 ^ 2 := by
              rw [conj_cosineDiffMatrix4, scaleDiagInv4_mul, sub_self]
              noncomm_ring
    calc
      scaleDiag4 * (cosineDiffMatrix4 ^ 2 + c • cosineDiffMatrix4 + d • 1) * scaleDiagInv4
          = scaleDiag4 * cosineDiffMatrix4 ^ 2 * scaleDiagInv4 +
              c • (scaleDiag4 * cosineDiffMatrix4 * scaleDiagInv4) +
              d • (scaleDiag4 * scaleDiagInv4) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
      _ = rationalDiffMatrix4 ^ 2 + c • rationalDiffMatrix4 + d • 1 := by
            rw [h2, conj_cosineDiffMatrix4, scaleDiag4_mul_inv]
  have hdet :
      (cosineDiffMatrix4 ^ 2 + c • cosineDiffMatrix4 + d • 1).det =
        (rationalDiffMatrix4 ^ 2 + c • rationalDiffMatrix4 + d • 1).det := by
    have hd_eq := congr_arg Matrix.det hconj_poly
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, scaleDiag4_mul_inv,
      Matrix.det_one, one_mul] at hd_eq
    exact hd_eq
  rw [hdet]
  clear_value c d
  have hpos_det : 0 < (rationalDiffMatrix4 ^ 2 + c • rationalDiffMatrix4 + d • 1).det := by
    have hexpand : (rationalDiffMatrix4 ^ 2 + c • rationalDiffMatrix4 + d • 1).det =
        65536 / 225 * c ^ 4 + 4608 / 25 * c ^ 3 * d + 458752 / 225 * c ^ 3 +
          12184 / 225 * c ^ 2 * d ^ 2 + 5632 / 45 * c ^ 2 * d + 798490624 / 50625 * c ^ 2 +
          33554432 / 625 * c + 122945536 / 50625 * d + 4294967296 / 50625 +
          d ^ 2 * (d - 13343 / 450) ^ 2 + 3313 / 60 * d ^ 2 +
          7 * c * d * (d - 19564 / 1575) ^ 2 + 197342128 / 70875 * c * d := by
      rw [rationalDiffMatrix4_sq, rationalDiffMatrix4, det_fin_four]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
      norm_num
      ring
    rw [hexpand]
    positivity
  exact Ne.isUnit hpos_det.ne'

/-- Explicit concrete evaluation of `butterworthWQuad` ($n = 3$) and `chebyshevIWQuad`
($n = 2$, $\varepsilon = 1/10$) on `cosineDiffMatrix4` with genuine matrix inverse. -/
theorem concrete_spectral_filter_witness4 :
    butterworthWQuad 3 cosineDiffMatrix4 (fun M ↦ M⁻¹) *
      ((cosineDiffMatrix4 + 1) *
        (cosineDiffMatrix4 ^ 2 + (2 * bwA 3 1) • cosineDiffMatrix4 + 1)) = 1 ∧
    chebyshevIWQuad 2 (1 / 10) cosineDiffMatrix4 (fun M ↦ M⁻¹) *
      (cosineDiffMatrix4 ^ 2 + (2 * chebAlpha 2 (1 / 10) * bwA 2 1) • cosineDiffMatrix4 +
        chebRhoSq 2 (1 / 10) 1 • 1) =
      (chebGamma 2 (1 / 10))⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [butterworthWQuad_def]
    have hodd : ¬ Even 3 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    simp only [Nat.reduceSub, Nat.reduceDiv, List.range'_one, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp isUnit_butterworth3_denom_matrix4)
  · rw [chebyshevIWQuad_def]
    have hev : Even 2 := ⟨1, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    simp only [Nat.div_self two_pos, List.range'_one, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, smul_mul_assoc]
    congr 1
    exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_chebyshevI2_denom_matrix4 (by norm_num)))

end Papers.arxiv_2508_07206

