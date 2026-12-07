module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Tribonacci
public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Tribonacci Numbers, the Tribonacci Constant, and Spickerman's Binet Formula

This module formalizes Section 2 ("The Tribonacci numbers") of Jeffrey Shallit,
*The Tribonacci constant and finite automata* (`arXiv:2510.10834v2`), building directly on the
canonical shared carriers `Nat.trib` (`PaperLib.Data.Nat.Tribonacci`) and
`Real.tribonacciConstant`, `Complex.tribonacciConj`
(`PaperLib.NumberTheory.KBonacci.TribonacciRatio`):

1. **The Tribonacci sequence** (`tribonacci := Nat.trib`): $T_0 = 0$, $T_1 = 1$, $T_2 = 1$, and
   $T_i = T_{i-1} + T_{i-2} + T_{i-3}$ for $i \ge 3$.
2. **The Tribonacci constant** (`psi := Real.tribonacciConstant`): unique real zero
   $\psi = 1.839286755\cdots$ of $X^3 - X^2 - X - 1$, rational bounds
   $1.83928 < \psi < 1.83929$, $\mathbb{Z}$-linear independence of $\{1, \psi, \psi^2\}$,
   and irrationality of $\psi$ (`irrational_psi`).
3. **Complex conjugate zeros and Spickerman's Binet formula** (`alpha`, `beta`, `c1`, `c2`, `c3`,
   `tribonacci_binet`): the complex conjugate roots $\alpha, \beta$ with
   $|\alpha| = |\beta| = 0.7373527\cdots < 3/4 < 1$, the closed-form Binet identity
   $T_n = c_1 \psi^n + c_2 \alpha^n + c_3 \beta^n$, and the asymptotic relation
   $T_n = c_1 \psi^n + o(1)$ (`tendsto_tribonacci_sub_c1_psi_pow`).

## Main declarations

* `Papers.arxiv_2510_10834.tribonacci`: transparent alias for `Nat.trib`.
* `Papers.arxiv_2510_10834.psi`: transparent alias for `Real.tribonacciConstant`.
* `Papers.arxiv_2510_10834.beta`, `Papers.arxiv_2510_10834.alpha`: transparent aliases for
  `Complex.tribonacciConj` and `starRingEnd ℂ Complex.tribonacciConj`.
* `Papers.arxiv_2510_10834.c1`, `Papers.arxiv_2510_10834.c2`, `Papers.arxiv_2510_10834.c3`:
  the Binet coefficients $c_1, c_2, c_3$.
* `Papers.arxiv_2510_10834.tribonacci_binet`, `Papers.arxiv_2510_10834.tribonacci_binet_real`,
  `Papers.arxiv_2510_10834.tendsto_tribonacci_sub_c1_psi_pow`: Spickerman's Binet formula and
  $T_n = c_1 \psi^n + o(1)$.

## Source correspondence

* `trib2.tex`, Section 2 (lines 108–133, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

open Filter Topology PaperLib

/-! ### 1. The Tribonacci Sequence $T_n$ -/

/-- The Tribonacci numbers $T_n$ ($T_0 = 0$, $T_1 = 1$, $T_2 = 1$,
$T_{n+3} = T_{n+2} + T_{n+1} + T_n$), reusing the canonical shared carrier `Nat.trib`. -/
abbrev tribonacci : ℕ → ℕ := Nat.trib

theorem tribonacci_def (n : ℕ) : tribonacci n = Nat.trib n := by rfl

theorem tribonacci_zero : tribonacci 0 = 0 := Nat.trib_zero
theorem tribonacci_one : tribonacci 1 = 1 := Nat.trib_one
theorem tribonacci_two : tribonacci 2 = 1 := Nat.trib_two

/-- Three-term recurrence $T_{n+3} = T_{n+2} + T_{n+1} + T_n$. -/
theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n :=
  Nat.trib_add_three n

theorem tribonacci_three : tribonacci 3 = 2 := Nat.trib_three
theorem tribonacci_four : tribonacci 4 = 4 := Nat.trib_four
theorem tribonacci_five : tribonacci 5 = 7 := Nat.trib_five
theorem tribonacci_six : tribonacci 6 = 13 := Nat.trib_six
theorem tribonacci_seven : tribonacci 7 = 24 := Nat.trib_seven
theorem tribonacci_eight : tribonacci 8 = 44 := Nat.trib_eight
theorem tribonacci_nine : tribonacci 9 = 81 := Nat.trib_nine
theorem tribonacci_ten : tribonacci 10 = 149 := Nat.trib_ten

/-- Every Tribonacci number $T_n$ with $n \ge 1$ is strictly positive. -/
theorem tribonacci_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tribonacci n :=
  Nat.trib_pos hn

/-- One-step growth $T_n \le T_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem tribonacci_le_succ (n : ℕ) : tribonacci n ≤ tribonacci (n + 1) :=
  Nat.trib_le_succ n

/-- The Tribonacci sequence is monotone on $\mathbb{N}$. -/
theorem tribonacci_mono : Monotone tribonacci := Nat.trib_mono

/-- Strict growth $T_n < T_{n+1}$ for all $n \ge 2$. -/
theorem tribonacci_lt_succ {n : ℕ} (hn : 2 ≤ n) : tribonacci n < tribonacci (n + 1) :=
  Nat.trib_lt_succ hn

/-- Strict monotonicity of $T_n$ on $\{n \in \mathbb{N} \mid 2 \le n\}$. -/
theorem tribonacci_strictMonoOn : StrictMonoOn tribonacci (Set.Ici 2) :=
  Nat.trib_strictMonoOn

/-! ### 2. The Tribonacci Constant $\psi$ -/

/-- The Tribonacci constant $\psi = 1.839286755\cdots$, unique real zero of
$X^3 - X^2 - X - 1$, reusing the canonical shared carrier `Real.tribonacciConstant`. -/
noncomputable abbrev psi : ℝ := Real.tribonacciConstant

/-- Fixed-point cubic identity $\psi^3 = \psi^2 + \psi + 1$. -/
theorem psi_cubed : psi ^ 3 = psi ^ 2 + psi + 1 := by
  have h := Real.tribonacciConstant_pow_add_three 0
  simp only [zero_add, pow_zero, pow_one] at h
  exact h

/-- Defining cubic relation $\psi^3 - \psi^2 - \psi - 1 = 0$. -/
theorem psi_cubed_sub : psi ^ 3 - psi ^ 2 - psi - 1 = 0 := by
  linarith [psi_cubed]

/-- Strict lower bound $1 < \psi$. -/
theorem one_lt_psi : 1 < psi := Real.one_lt_tribonacciConstant

/-- Strict upper bound $\psi < 2$. -/
theorem psi_lt_two : psi < 2 := Real.tribonacciConstant_lt_two

/-- Strict positivity $0 < \psi$. -/
theorem psi_pos : 0 < psi := Real.tribonacciConstant_pos

/-- Reciprocal identity $\psi^2 - \psi - 1 = \psi⁻¹$. -/
theorem psi_sq_sub_psi_sub_one : psi ^ 2 - psi - 1 = psi⁻¹ :=
  Real.tribonacciConstant_sq_sub_self_sub_one

/-- Product identity $\psi (\psi^2 - \psi - 1) = 1$. -/
theorem psi_mul_sq_sub : psi * (psi ^ 2 - psi - 1) = 1 := by
  linear_combination psi_cubed_sub

/-- Positivity of $\psi^2 - \psi - 1 = \psi⁻¹$. -/
theorem psi_sq_sub_psi_sub_one_pos : 0 < psi ^ 2 - psi - 1 := by
  rw [psi_sq_sub_psi_sub_one]
  exact inv_pos.mpr psi_pos

/-- Strict lower bound $1.83928 < \psi$. -/
theorem psi_gt_183928 : (183928 : ℝ) / 100000 < psi :=
  Real.lt_tribonacciConstant_iff.mpr (by norm_num)

/-- Strict upper bound $\psi < 1.83929$. -/
theorem psi_lt_183929 : psi < (183929 : ℝ) / 100000 :=
  Real.tribonacciConstant_lt_iff.mpr (by norm_num)

/-- Positivity of $3\psi^2 - 2\psi - 5$, the negative discriminant of the quadratic cofactor
$X^2 + (\psi - 1)X + (\psi^2 - \psi - 1)$. -/
theorem three_mul_psi_sq_sub_two_psi_sub_five_pos : 0 < 3 * psi ^ 2 - 2 * psi - 5 := by
  have h1 := psi_gt_183928
  nlinarith

/-- Factorization $x^3 - x^2 - x - 1 = (x - \psi)(x^2 + (\psi - 1)x + (\psi^2 - \psi - 1))$. -/
theorem tribPoly_factor (x : ℝ) :
    x ^ 3 - x ^ 2 - x - 1 = (x - psi) * (x ^ 2 + (psi - 1) * x + (psi ^ 2 - psi - 1)) := by
  linear_combination psi_cubed_sub

/-- $\psi$ is the unique real zero of $X^3 - X^2 - X - 1$. -/
theorem real_root_tribPoly_iff (x : ℝ) : x ^ 3 - x ^ 2 - x - 1 = 0 ↔ x = psi := by
  rw [tribPoly_factor, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (sub_eq_zero.mpr h)⟩
  rcases h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hd := three_mul_psi_sq_sub_two_psi_sub_five_pos
    have hsq : 0 ≤ (2 * x + (psi - 1)) ^ 2 := sq_nonneg _
    linarith

/-- Three-term power recurrence $\psi^{n+3} = \psi^{n+2} + \psi^{n+1} + \psi^n$. -/
theorem psi_pow_add_three (n : ℕ) : psi ^ (n + 3) = psi ^ (n + 2) + psi ^ (n + 1) + psi ^ n :=
  Real.tribonacciConstant_pow_add_three n

/-- The shifted constant $t = \psi - 1$ satisfies the Eisenstein-at-$2$ cubic
$t^3 + 2t^2 - 2 = 0$. -/
theorem psi_sub_one_cubed : (psi - 1) ^ 3 + 2 * (psi - 1) ^ 2 - 2 = 0 := by
  linear_combination psi_cubed_sub

/-- The powers $1, \psi, \psi^2$ are $\mathbb{Z}$-linearly independent. -/
theorem int_quad_psi_eq_zero {A B C : ℤ}
    (h : (A : ℝ) * psi ^ 2 + (B : ℝ) * psi + (C : ℝ) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  let P : Polynomial ℤ :=
    Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hP0 : Polynomial.aeval psi P = 0 := by
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact h
  have hdvd : Polynomial.tribonacciPoly ∣ P := by
    rw [← Real.minpoly_int_tribonacciConstant]
    exact minpoly.isIntegrallyClosed_dvd Real.isIntegral_tribonacciConstant hP0
  have hPzero : P = 0 := by
    by_contra hne
    have hdeg_le : Polynomial.tribonacciPoly.natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_tribonacciPoly] at hdeg_le
    have hPdeg : P.natDegree ≤ 2 := by
      dsimp only [P]
      compute_degree!
    omega
  have hc0 : P.coeff 0 = 0 := by rw [hPzero, Polynomial.coeff_zero]
  have hc1 : P.coeff 1 = 0 := by rw [hPzero, Polynomial.coeff_zero]
  have hc2 : P.coeff 2 = 0 := by rw [hPzero, Polynomial.coeff_zero]
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  exact ⟨hc2, hc1, hc0⟩

/-- The Tribonacci constant $\psi$ is irrational. -/
theorem irrational_psi : Irrational psi := Real.irrational_tribonacciConstant

/-! ### 3. Complex Conjugate Zeros $\alpha, \beta$ and Spickerman's Binet Formula -/

/-- The complex conjugate zero $\beta = -0.41964\cdots + 0.60629\cdots i$ of
$X^3 - X^2 - X - 1$ with positive imaginary part, reusing `Complex.tribonacciConj`. -/
noncomputable abbrev beta : ℂ := Complex.tribonacciConj

/-- The complex zero $\alpha = -0.41964\cdots - 0.60629\cdots i$ of $X^3 - X^2 - X - 1$ with
negative imaginary part, defined as the complex conjugate of `beta`. -/
noncomputable abbrev alpha : ℂ := starRingEnd ℂ Complex.tribonacciConj

/-- Square root $\sqrt{3\psi^2 - 2\psi - 5} > 0$ of the absolute discriminant of the quadratic
cofactor of $X^3 - X^2 - X - 1$. -/
noncomputable def tribDiscSqrt : ℝ := Real.sqrt (3 * psi ^ 2 - 2 * psi - 5)

/-- Definitional unfolding of `tribDiscSqrt`. -/
theorem tribDiscSqrt_def : tribDiscSqrt = Real.sqrt (3 * psi ^ 2 - 2 * psi - 5) := by rfl

/-- Strict positivity of `tribDiscSqrt`. -/
theorem tribDiscSqrt_pos : 0 < tribDiscSqrt :=
  Real.sqrt_pos.mpr three_mul_psi_sq_sub_two_psi_sub_five_pos

/-- Square identity `tribDiscSqrt ^ 2 = 3 * psi ^ 2 - 2 * psi - 5`. -/
theorem tribDiscSqrt_sq : tribDiscSqrt ^ 2 = 3 * psi ^ 2 - 2 * psi - 5 :=
  Real.sq_sqrt three_mul_psi_sq_sub_two_psi_sub_five_pos.le

theorem beta_re : beta.re = -(psi - 1) / 2 := Complex.tribonacciConj_re

theorem beta_im : beta.im = tribDiscSqrt / 2 := by
  rw [Complex.tribonacciConj_im, tribDiscSqrt_def]
  congr 2
  ring

theorem alpha_re : alpha.re = -(psi - 1) / 2 := by
  rw [Complex.conj_re, beta_re]

theorem alpha_im : alpha.im = -tribDiscSqrt / 2 := by
  rw [Complex.conj_im, beta_im, neg_div]

/-- $\beta$ is the complex conjugate of $\alpha$. -/
theorem conj_alpha : starRingEnd ℂ alpha = beta := by
  simp [alpha, beta]

/-- $\alpha$ is the complex conjugate of $\beta$. -/
theorem conj_beta : starRingEnd ℂ beta = alpha := rfl

/-- Sum of the complex conjugate zeros: $\alpha + \beta = 1 - \psi$. -/
theorem alpha_add_beta : alpha + beta = 1 - (psi : ℂ) := by
  have h := Complex.tribonacciConj_add_conj
  rw [add_comm] at h
  rw [h]
  push_cast
  ring

/-- Difference of the complex conjugate zeros: $\alpha - \beta = -i \sqrt{3\psi^2 - 2\psi - 5}$. -/
theorem alpha_sub_beta : alpha - beta = ⟨0, -tribDiscSqrt⟩ := by
  apply Complex.ext
  · rw [Complex.sub_re, alpha_re, beta_re, sub_self]
  · rw [Complex.sub_im, alpha_im, beta_im]
    ring

/-- Squared norm of $\beta$: $\mathrm{normSq}(\beta) = \psi^2 - \psi - 1$. -/
theorem normSq_beta : Complex.normSq beta = psi ^ 2 - psi - 1 := by
  rw [Complex.normSq_apply, beta_re, beta_im]
  linear_combination (1 / 4 : ℝ) * tribDiscSqrt_sq

/-- Squared norm of $\alpha$: $\mathrm{normSq}(\alpha) = \psi^2 - \psi - 1$. -/
theorem normSq_alpha : Complex.normSq alpha = psi ^ 2 - psi - 1 := by
  rw [Complex.normSq_conj, normSq_beta]

/-- Product of the complex conjugate zeros: $\alpha \beta = \psi^2 - \psi - 1$. -/
theorem alpha_mul_beta : alpha * beta = ((psi ^ 2 - psi - 1 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, normSq_beta]

/-- Full product of the three zeros: $\psi \alpha \beta = 1$. -/
theorem psi_mul_alpha_mul_beta : (psi : ℂ) * alpha * beta = 1 := by
  rw [mul_assoc, alpha_mul_beta]
  exact_mod_cast psi_mul_sq_sub

/-- Quadratic relation satisfied by $\beta$:
$\beta^2 + (\psi - 1)\beta + (\psi^2 - \psi - 1) = 0$. -/
theorem beta_quad_eq_zero :
    beta ^ 2 + ((psi - 1 : ℝ) : ℂ) * beta + ((psi ^ 2 - psi - 1 : ℝ) : ℂ) = 0 := by
  have hsum := alpha_add_beta
  have hprod := alpha_mul_beta
  push_cast at hprod ⊢
  linear_combination beta * hsum - hprod

/-- Quadratic relation satisfied by $\alpha$:
$\alpha^2 + (\psi - 1)\alpha + (\psi^2 - \psi - 1) = 0$. -/
theorem alpha_quad_eq_zero :
    alpha ^ 2 + ((psi - 1 : ℝ) : ℂ) * alpha + ((psi ^ 2 - psi - 1 : ℝ) : ℂ) = 0 := by
  have h := congrArg (starRingEnd ℂ) beta_quad_eq_zero
  simpa [map_add, map_mul, map_pow, Complex.conj_ofReal] using h

/-- $\alpha$ is a zero of $X^3 - X^2 - X - 1$. -/
theorem alpha_cubed_sub : alpha ^ 3 - alpha ^ 2 - alpha - 1 = 0 := by
  have hpsi_c : (psi : ℂ) ^ 3 - (psi : ℂ) ^ 2 - (psi : ℂ) - 1 = 0 := by
    exact_mod_cast psi_cubed_sub
  have hq := alpha_quad_eq_zero
  push_cast at hq
  linear_combination (alpha - (psi : ℂ)) * hq + hpsi_c

/-- Fixed-point cubic identity $\alpha^3 = \alpha^2 + \alpha + 1$. -/
theorem alpha_cubed : alpha ^ 3 = alpha ^ 2 + alpha + 1 := by
  linear_combination alpha_cubed_sub

/-- Three-term power recurrence $\alpha^{n+3} = \alpha^{n+2} + \alpha^{n+1} + \alpha^n$. -/
theorem alpha_pow_add_three (n : ℕ) :
    alpha ^ (n + 3) = alpha ^ (n + 2) + alpha ^ (n + 1) + alpha ^ n := by
  calc
    alpha ^ (n + 3) = alpha ^ n * alpha ^ 3 := by ring
    _ = alpha ^ n * (alpha ^ 2 + alpha + 1) := by rw [alpha_cubed]
    _ = alpha ^ (n + 2) + alpha ^ (n + 1) + alpha ^ n := by ring

/-- $\beta$ is a zero of $X^3 - X^2 - X - 1$. -/
theorem beta_cubed_sub : beta ^ 3 - beta ^ 2 - beta - 1 = 0 := by
  have h := congrArg (starRingEnd ℂ) alpha_cubed_sub
  simpa [map_sub, map_pow, map_one] using h

/-- Fixed-point cubic identity $\beta^3 = \beta^2 + \beta + 1$. -/
theorem beta_cubed : beta ^ 3 = beta ^ 2 + beta + 1 := by
  linear_combination beta_cubed_sub

/-- Three-term power recurrence $\beta^{n+3} = \beta^{n+2} + \beta^{n+1} + \beta^n$. -/
theorem beta_pow_add_three (n : ℕ) :
    beta ^ (n + 3) = beta ^ (n + 2) + beta ^ (n + 1) + beta ^ n := by
  calc
    beta ^ (n + 3) = beta ^ n * beta ^ 3 := by ring
    _ = beta ^ n * (beta ^ 2 + beta + 1) := by rw [beta_cubed]
    _ = beta ^ (n + 2) + beta ^ (n + 1) + beta ^ n := by ring

/-- The complex zeros $\alpha$ and $\beta$ are distinct. -/
theorem alpha_ne_beta : alpha ≠ beta := by
  intro h
  have him : alpha.im = beta.im := congrArg Complex.im h
  rw [alpha_im, beta_im] at him
  linarith [tribDiscSqrt_pos]

/-- $\beta \ne \psi$. -/
theorem beta_ne_psi : beta ≠ (psi : ℂ) := by
  intro h
  have him : beta.im = (psi : ℂ).im := congrArg Complex.im h
  simp only [beta_im, Complex.ofReal_im] at him
  linarith [tribDiscSqrt_pos]

/-- $\alpha \ne \psi$. -/
theorem alpha_ne_psi : alpha ≠ (psi : ℂ) := by
  intro h
  have him : alpha.im = (psi : ℂ).im := congrArg Complex.im h
  simp only [alpha_im, Complex.ofReal_im] at him
  linarith [tribDiscSqrt_pos]

/-- Norm of $\alpha$: $\|\alpha\| = \sqrt{\psi^2 - \psi - 1}$. -/
theorem norm_alpha : ‖alpha‖ = Real.sqrt (psi ^ 2 - psi - 1) := by
  rw [Complex.norm_def, normSq_alpha]

/-- $\|\beta\| = \|\alpha\|$. -/
theorem norm_beta : ‖beta‖ = ‖alpha‖ := by
  rw [← conj_alpha, Complex.norm_conj]

/-- Strict positivity of $\|\alpha\|$. -/
theorem norm_alpha_pos : 0 < ‖alpha‖ := by
  rw [norm_alpha]
  exact Real.sqrt_pos.mpr psi_sq_sub_psi_sub_one_pos

/-- $\alpha \ne 0$. -/
theorem alpha_ne_zero : alpha ≠ 0 := norm_pos_iff.mp norm_alpha_pos

/-- $\beta \ne 0$. -/
theorem beta_ne_zero : beta ≠ 0 := by
  rw [← norm_pos_iff, norm_beta]
  exact norm_alpha_pos

/-- Explicit upper bound $\|\alpha\| < 3/4$ (in fact $\|\alpha\| = 0.7373527\cdots$). -/
theorem norm_alpha_lt_three_fourths : ‖alpha‖ < 3 / 4 := by
  rw [norm_alpha]
  have hlt : psi ^ 2 - psi - 1 < (3 / 4 : ℝ) ^ 2 := by
    have h1 := psi_gt_183928
    have h2 := psi_lt_183929
    nlinarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hlt

/-- $\|\alpha\| < 1$. -/
theorem norm_alpha_lt_one : ‖alpha‖ < 1 :=
  norm_alpha_lt_three_fourths.trans (by norm_num)

/-- $\|\beta\| < 1$. -/
theorem norm_beta_lt_one : ‖beta‖ < 1 := by
  rw [norm_beta]
  exact norm_alpha_lt_one

/-- First Binet coefficient $c_1 = \frac{\psi}{(\psi - \alpha)(\psi - \beta)}$. -/
noncomputable def c1 : ℂ := (psi : ℂ) / (((psi : ℂ) - alpha) * ((psi : ℂ) - beta))

/-- Second Binet coefficient $c_2 = \frac{\alpha}{(\alpha - \psi)(\alpha - \beta)}$. -/
noncomputable def c2 : ℂ := alpha / ((alpha - (psi : ℂ)) * (alpha - beta))

/-- Third Binet coefficient $c_3 = \frac{\beta}{(\beta - \psi)(\beta - \alpha)}$. -/
noncomputable def c3 : ℂ := beta / ((beta - (psi : ℂ)) * (beta - alpha))

theorem c1_def : c1 = (psi : ℂ) / (((psi : ℂ) - alpha) * ((psi : ℂ) - beta)) := by rfl
theorem c2_def : c2 = alpha / ((alpha - (psi : ℂ)) * (alpha - beta)) := by rfl
theorem c3_def : c3 = beta / ((beta - (psi : ℂ)) * (beta - alpha)) := by rfl

/-- Conjugation fixes $c_1$. -/
@[simp]
theorem conj_c1 : starRingEnd ℂ c1 = c1 := by
  rw [c1_def]
  simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, conj_alpha, conj_beta]
  rw [mul_comm ((psi : ℂ) - beta) ((psi : ℂ) - alpha)]

/-- $c_1$ has zero imaginary part. -/
@[simp]
theorem c1_im : c1.im = 0 := Complex.conj_eq_iff_im.mp conj_c1

/-- Explicit real formula $(\psi - \alpha)(\psi - \beta) = 3\psi^2 - 2\psi - 1$. -/
theorem psi_sub_alpha_mul_psi_sub_beta :
    ((psi : ℂ) - alpha) * ((psi : ℂ) - beta) = ((3 * psi ^ 2 - 2 * psi - 1 : ℝ) : ℂ) := by
  have hsum := alpha_add_beta
  have hprod := alpha_mul_beta
  push_cast at hprod ⊢
  linear_combination -(psi : ℂ) * hsum + hprod

/-- Explicit real formula for $c_1.re$: $c_1 = \frac{\psi}{3\psi^2 - 2\psi - 1} > 0$. -/
theorem c1_re_eq : c1.re = psi / (3 * psi ^ 2 - 2 * psi - 1) := by
  have hc : c1 = ((psi / (3 * psi ^ 2 - 2 * psi - 1) : ℝ) : ℂ) := by
    rw [c1_def, psi_sub_alpha_mul_psi_sub_beta]
    push_cast
    rfl
  exact congrArg Complex.re hc

/-- Strict positivity $0 < c_1.re$. -/
theorem c1_re_pos : 0 < c1.re := by
  rw [c1_re_eq]
  have h1 := psi_gt_183928
  exact div_pos psi_pos (by nlinarith)

/-- $c_3$ is the complex conjugate of $c_2$. -/
@[simp]
theorem conj_c2 : starRingEnd ℂ c2 = c3 := by
  rw [c2_def, c3_def]
  simp [map_div₀, map_mul, map_sub, Complex.conj_ofReal, conj_beta]

/-- $c_2$ is the complex conjugate of $c_3$. -/
@[simp]
theorem conj_c3 : starRingEnd ℂ c3 = c2 := by
  rw [← conj_c2, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma binet_denoms_ne_zero :
    (psi : ℂ) - alpha ≠ 0 ∧ (psi : ℂ) - beta ≠ 0 ∧ alpha - beta ≠ 0 ∧
      alpha - (psi : ℂ) ≠ 0 ∧ beta - (psi : ℂ) ≠ 0 ∧ beta - alpha ≠ 0 :=
  ⟨sub_ne_zero.mpr alpha_ne_psi.symm, sub_ne_zero.mpr beta_ne_psi.symm,
    sub_ne_zero.mpr alpha_ne_beta, sub_ne_zero.mpr alpha_ne_psi,
    sub_ne_zero.mpr beta_ne_psi, sub_ne_zero.mpr alpha_ne_beta.symm⟩

/-- Lagrange sum identity $c_1 + c_2 + c_3 = 0 = T_0$. -/
theorem c1_add_c2_add_c3 : c1 + c2 + c3 = 0 := by
  rw [c1_def, c2_def, c3_def]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := binet_denoms_ne_zero
  field_simp
  ring

/-- Lagrange first-moment identity $c_1 \psi + c_2 \alpha + c_3 \beta = 1 = T_1$. -/
theorem c1_mul_psi_add_c2_mul_alpha_add_c3_mul_beta :
    c1 * (psi : ℂ) + c2 * alpha + c3 * beta = 1 := by
  rw [c1_def, c2_def, c3_def]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := binet_denoms_ne_zero
  field_simp
  ring

/-- Lagrange second-moment identity $c_1 \psi^2 + c_2 \alpha^2 + c_3 \beta^2 = 1 = T_2$. -/
theorem c1_mul_psi_sq_add_c2_mul_alpha_sq_add_c3_mul_beta_sq :
    c1 * (psi : ℂ) ^ 2 + c2 * alpha ^ 2 + c3 * beta ^ 2 = 1 := by
  rw [c1_def, c2_def, c3_def]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := binet_denoms_ne_zero
  have hsum : (psi : ℂ) + alpha + beta = 1 := by
    linear_combination alpha_add_beta
  field_simp
  linear_combination
    (((psi : ℂ) - alpha) * ((psi : ℂ) - beta) * (beta - alpha) *
      (alpha - (psi : ℂ)) * (beta - (psi : ℂ)) * (alpha - beta)) * hsum

/-- **Spickerman's Binet formula for the Tribonacci numbers**:
$T_n = c_1 \psi^n + c_2 \alpha^n + c_3 \beta^n$ for all $n \in \mathbb{N}$. -/
theorem tribonacci_binet (n : ℕ) :
    (tribonacci n : ℂ) = c1 * (psi : ℂ) ^ n + c2 * alpha ^ n + c3 * beta ^ n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simpa [tribonacci_zero] using c1_add_c2_add_c3.symm
    · simpa [tribonacci_one] using c1_mul_psi_add_c2_mul_alpha_add_c3_mul_beta.symm
    · simpa [tribonacci_two] using c1_mul_psi_sq_add_c2_mul_alpha_sq_add_c3_mul_beta_sq.symm
    · rw [tribonacci_add_three, Nat.cast_add, Nat.cast_add,
        ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have hp : (psi : ℂ) ^ (m + 3) =
          (psi : ℂ) ^ (m + 2) + (psi : ℂ) ^ (m + 1) + (psi : ℂ) ^ m := by
        exact_mod_cast psi_pow_add_three m
      have ha := alpha_pow_add_three m
      have hb := beta_pow_add_three m
      linear_combination -c1 * hp - c2 * ha - c3 * hb

/-- Real form of Binet's formula: $T_n = c_1 \psi^n + 2 \mathrm{Re}(c_2 \alpha^n)$. -/
theorem tribonacci_binet_real (n : ℕ) :
    (tribonacci n : ℝ) = c1.re * psi ^ n + 2 * (c2 * alpha ^ n).re := by
  have hb := congrArg Complex.re (tribonacci_binet n)
  have hconj : (c3 * beta ^ n).re = (c2 * alpha ^ n).re := by
    have : starRingEnd ℂ (c2 * alpha ^ n) = c3 * beta ^ n := by
      simp [map_mul, map_pow]
    rw [← this, Complex.conj_re]
  have hc1 : (c1 * (psi : ℂ) ^ n).re = c1.re * psi ^ n := by
    have hpow : ((psi : ℂ) ^ n).re = psi ^ n := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hpim : ((psi : ℂ) ^ n).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simp [Complex.mul_re, hpow, hpim]
  simp only [Complex.natCast_re, Complex.add_re] at hb
  linarith

/-- Since $|\alpha| = |\beta| < 1$, the oscillatory error $T_n - c_1 \psi^n$ converges to $0$
as $n \to \infty$, i.e., $T_n = c_1 \psi^n + o(1)$. -/
theorem tendsto_tribonacci_sub_c1_psi_pow :
    Tendsto (fun n : ℕ ↦ (tribonacci n : ℝ) - c1.re * psi ^ n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ ‖alpha‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one norm_alpha_pos.le norm_alpha_lt_one
  have hbound : Tendsto (fun n : ℕ ↦ 2 * ‖c2‖ * ‖alpha‖ ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (2 * ‖c2‖)
  refine squeeze_zero_norm (fun n ↦ ?_) hbound
  have hre : (tribonacci n : ℝ) - c1.re * psi ^ n = 2 * (c2 * alpha ^ n).re := by
    linarith [tribonacci_binet_real n]
  rw [hre, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
  gcongr
  exact (Complex.abs_re_le_norm (c2 * alpha ^ n)).trans_eq (by rw [norm_mul, norm_pow])

end Papers.arxiv_2510_10834
