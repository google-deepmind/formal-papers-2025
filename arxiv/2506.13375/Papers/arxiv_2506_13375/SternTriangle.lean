module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlong Tang, Guoce Xin, "Meeting a
   Challenge raised by Ekhad and Zeilberger related to Stern's Triangle", arXiv:2506.13375,
   https://arxiv.org/abs/2506.13375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateLaurent
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Stern's Triangle, Constant Term Recurrences, and Modified Stern Polynomials

This module formalizes the foundational definitions and results of Jinlong Tang and Guoce Xin on
Stern's triangle, the constant-term derivation of Stanley's rational generating function for the
row sum of squares $\nu(n)$, higher row moments, the modified Stern polynomials $G_n(x)$ and their
sum of squares $\omega(n)$, generalized two-parameter Stern products, and the five-component
Laurent state vector and transfer matrix used in the conditional transfer matrix method, proved in
Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2506.13375».sternPoly`, `Papers.«arxiv-2506.13375».sternCoeff`: the $n$-th row
  polynomial $F_n(x) = \prod_{i=0}^{n-1} (1 + x^{2^i} + x^{2^{i+1}})$ of Stern's triangle and its
  nonnegative coefficient sequence $a(n, k)$, with left/right recurrences, monicity, and degree
  $2^{n+1} - 2$.
* `Papers.«arxiv-2506.13375».sternCoeff_eq_fusc_succ`, `Papers.«arxiv-2506.13375».sternSeries`,
  `Papers.«arxiv-2506.13375».existsUnique_fusc_ratio`: stabilization of $a(n, k)$ to
  $\mathrm{fusc}(k + 1)$ for $k < 2^n$, the limiting power series $F(x)$, consecutive coprimality,
  and the Calkin-Wilf unique ratio representation of positive rationals.
* `Papers.«arxiv-2506.13375».nu`, `Papers.«arxiv-2506.13375».sternMoment`,
  `Papers.«arxiv-2506.13375».sternMoment_three_eq_bivar_constTerm`: the row sum of squares
  $\nu(n) = \sum_k a(n, k)^2$, moments $u_\alpha(n)$, and the bivariate constant-term identity
  $u_{(3)}(n) = \mathrm{CT}_{x, y} F_n(x) F_n(y) F_n(x^{-1} y^{-1})$.
* `Papers.«arxiv-2506.13375».constTerm`, `Papers.«arxiv-2506.13375».laurentLdeg`,
  `Papers.«arxiv-2506.13375».laurentDegree_eq_coe_iff`,
  `Papers.«arxiv-2506.13375».exists_laurentDegree_of_ne_zero`,
  `Papers.«arxiv-2506.13375».constTerm_mul_invert`, `Papers.«arxiv-2506.13375».constTerm_invert`,
  `Papers.«arxiv-2506.13375».constTerm_eq_zero_of_degree_lt_zero`,
  `Papers.«arxiv-2506.13375».constTerm_eq_zero_of_laurentLdeg_gt_zero`: the constant-term linear
  operator $\mathrm{CT}_x$, `LaurentPolynomial.degree` and least degree, sum of squares, and P1/P2.
* `Papers.«arxiv-2506.13375».sternLaurent`, `Papers.«arxiv-2506.13375».nuAux`,
  `Papers.«arxiv-2506.13375».gammaVec`, `Papers.«arxiv-2506.13375».nuTransMatrix`,
  `Papers.«arxiv-2506.13375».nuResolventMatrix`, `Papers.«arxiv-2506.13375».nuGenSeries`,
  `Papers.«arxiv-2506.13375».nuGenSeries_eq`: constant-term recurrences for
  $(\nu(n), \nu^{(1)}(n))$, transition matrix $M$, resolvent expansion, and Stanley's rational
  generating function.
* `Papers.«arxiv-2506.13375».modSternPoly`, `Papers.«arxiv-2506.13375».modSternCoeff`,
  `Papers.«arxiv-2506.13375».omegaSeq`, `Papers.«arxiv-2506.13375».modSternLaurent`,
  `Papers.«arxiv-2506.13375».genModSternLaurent`: modified Stern polynomials $G_n(x)$ of degree
  $2^{n+1} - 2 + n$, $\omega(n)$, Laurent embedding, and $(\epsilon_1, \epsilon_2)$ product.
* `Papers.«arxiv-2506.13375».psiIdx`, `Papers.«arxiv-2506.13375».psiState`,
  `Papers.«arxiv-2506.13375».transferMatrixB`: five-state vector $\Psi_n$ and $5 \times 5$ Laurent
  transfer matrix $B$.

## Source correspondence

* Section 1 (`stern_s_triangle6.tex`, lines 108-141): `sternPoly`, `sternCoeff`,
  `sternPoly_succ_left`, `sternPoly_succ_right`, `sternCoeff_eq_fusc_succ`, `sternSeries`,
  `existsUnique_fusc_ratio`, `nu`, `sternMoment`, `modSternPoly`, `modSternCoeff`, `omegaSeq`.
* Section 2 (`stern_s_triangle6.tex`, lines 162-226, 234): `constTerm`,
  `laurentDegree_eq_coe_iff`, `exists_laurentDegree_of_ne_zero`, `laurentLdeg`,
  `constTerm_mul_invert`, `constTerm_invert`, `constTerm_eq_zero_of_degree_lt_zero`,
  `constTerm_eq_zero_of_laurentLdeg_gt_zero`, `laurentLdeg_sternLaurent_shift`,
  `nu_succ_eq_constTerm`, `nuAux`, `nu_succ`, `nuAux_succ`, `gammaVec`, `nuTransMatrix`,
  `nuResolventMatrix`, `nuGenSeries_eq`, `natDegree_modSternPoly`.
* Section 3 (`stern_s_triangle6.tex`, lines 355-365): `psiIdx`, `psiState`,
  `constTerm_psiState_two`, `transferMatrixB`.
* Section 6 (`stern_s_triangle6.tex`, lines 536-544): `genModSternLaurent`, `sternBivarX`,
  `sternBivarY`, `sternBivarInvXY`, `sternMoment_three_eq_bivar_constTerm`.

-/

public section

namespace Papers.arxiv_2506_13375

set_option linter.style.longFile 1700

open scoped Matrix
open PaperLib

/-! ### Section 1: Stern's triangle row polynomials, diatomic limit, and moments -/

/-- Generating polynomial $F_n(x) = \prod_{i=0}^{n-1} (1 + x^{2^i} + x^{2^{i+1}})$ for the $n$-th
row of Stern's triangle over $\mathbb{Z}$. -/
noncomputable def sternPoly (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (1 + Polynomial.X ^ (2 ^ i) + Polynomial.X ^ (2 ^ (i + 1)))

/-- Definitional unfolding of `sternPoly`. -/
theorem sternPoly_def (n : ℕ) : sternPoly n =
    ∏ i ∈ Finset.range n, (1 + Polynomial.X ^ (2 ^ i) + Polynomial.X ^ (2 ^ (i + 1))) := by rfl
/-- At $n = 0$, the Stern row polynomial is $F_0(x) = 1$. -/
@[simp, grind =] theorem sternPoly_zero : sternPoly 0 = 1 := by simp [sternPoly]
/-- Right-factor recurrence $F_{n+1}(x) = F_n(x)(1 + x^{2^n} + x^{2^{n+1}})$. -/
theorem sternPoly_succ_right (n : ℕ) : sternPoly (n + 1) =
    sternPoly n * (1 + Polynomial.X ^ (2 ^ n) + Polynomial.X ^ (2 ^ (n + 1))) := by
  simp [sternPoly, Finset.prod_range_succ]

/-- Left-substitution recurrence $F_{n+1}(x) = (1 + x + x^2) F_n(x^2)$. -/
theorem sternPoly_succ_left (n : ℕ) : sternPoly (n + 1) =
    (1 + Polynomial.X + Polynomial.X ^ 2) * (sternPoly n).comp (Polynomial.X ^ 2) := by
  induction n with
  | zero => simp [sternPoly_succ_right]
  | succ n ih =>
    conv_lhs => rw [sternPoly_succ_right (n + 1), ih]
    conv_rhs => rw [sternPoly_succ_right n, Polynomial.mul_comp]
    have hcomp :
        ((1 : Polynomial ℤ) + Polynomial.X ^ (2 ^ n) + Polynomial.X ^ (2 ^ (n + 1))).comp
          (Polynomial.X ^ 2) =
          1 + Polynomial.X ^ (2 ^ (n + 1)) + Polynomial.X ^ (2 ^ (n + 2)) := by
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_pow_comp, ← pow_mul]
      rw [show 2 * 2 ^ n = 2 ^ (n + 1) from (pow_succ' 2 n).symm,
        show 2 * 2 ^ (n + 1) = 2 ^ (n + 2) from (pow_succ' 2 (n + 1)).symm]
    rw [hcomp, mul_assoc]

private lemma monic_trinomial_factor {a b : ℕ} (h0 : 0 < a) (hab : a < b) :
    ((1 : Polynomial ℤ) + Polynomial.X ^ a + Polynomial.X ^ b).Monic ∧
      ((1 : Polynomial ℤ) + Polynomial.X ^ a + Polynomial.X ^ b).natDegree = b := by
  set p : Polynomial ℤ := 1 + Polynomial.X ^ a + Polynomial.X ^ b
  have hle : p.natDegree ≤ b := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    simp [p, Polynomial.coeff_one, Polynomial.coeff_X_pow, show k ≠ 0 by omega,
      show k ≠ a by omega, show k ≠ b by omega]
  have hcb : p.coeff b = 1 := by
    simp [p, Polynomial.coeff_one, Polynomial.coeff_X_pow, show b ≠ 0 by omega, show b ≠ a by omega]
  have hdeg : p.natDegree = b := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hcb])
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcb], hdeg⟩

/-- Every Stern row polynomial $F_n(x)$ is monic. -/
theorem monic_sternPoly (n : ℕ) : (sternPoly n).Monic := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    rw [sternPoly_succ_right]; exact ih.mul (monic_trinomial_factor (Nat.two_pow_pos n)
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))).1

/-- The constant coefficient of $F_n(x)$ is $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_zero_sternPoly (n : ℕ) : (sternPoly n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sternPoly_succ_right, Polynomial.mul_coeff_zero, ih, one_mul]
    simp [Polynomial.coeff_X_pow, (Nat.two_pow_pos n).ne, (Nat.two_pow_pos (n + 1)).ne]

/-- All coefficients of $F_n(x)$ are nonnegative integers. -/
theorem coeff_sternPoly_nonneg (n k : ℕ) : 0 ≤ (sternPoly n).coeff k := by
  induction n generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [hk, Polynomial.coeff_one]
  | succ n ih =>
    rw [sternPoly_succ_right]
    have hexp : sternPoly n * (1 + Polynomial.X ^ (2 ^ n) + Polynomial.X ^ (2 ^ (n + 1))) =
        sternPoly n + sternPoly n * Polynomial.X ^ (2 ^ n) +
          sternPoly n * Polynomial.X ^ (2 ^ (n + 1)) := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_X_pow']
    have h1 : 0 ≤ if 2 ^ n ≤ k then (sternPoly n).coeff (k - 2 ^ n) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    have h2 : 0 ≤ if 2 ^ (n + 1) ≤ k then (sternPoly n).coeff (k - 2 ^ (n + 1)) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    linarith [ih k]

/-- Every Stern row polynomial $F_n(x)$ is nonzero. -/
theorem sternPoly_ne_zero (n : ℕ) : sternPoly n ≠ 0 :=
  fun h ↦ by simpa [h] using coeff_zero_sternPoly n

/-- Exact degree formula $\deg F_n(x) = 2^{n+1} - 2$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem natDegree_sternPoly (n : ℕ) :
    (sternPoly n).natDegree = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf := monic_trinomial_factor (Nat.two_pow_pos n)
      (Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self n))
    rw [sternPoly_succ_right, (monic_sternPoly n).natDegree_mul hf.1, ih, hf.2]
    have hpow : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
    have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ']; ring
    omega

/-- The leading coefficient of $F_n(x)$ is $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem leadingCoeff_sternPoly (n : ℕ) : (sternPoly n).leadingCoeff = 1 :=
  (monic_sternPoly n).leadingCoeff

/-- The $(n, k)$-entry $a(n, k) \in \mathbb{N}$ of Stern's triangle. -/
noncomputable def sternCoeff (n k : ℕ) : ℕ := ((sternPoly n).coeff k).toNat
/-- Definitional unfolding of `sternCoeff`. -/
theorem sternCoeff_def (n k : ℕ) : sternCoeff n k = ((sternPoly n).coeff k).toNat := by rfl
/-- Integer cast of `sternCoeff n k` recovers `(sternPoly n).coeff k`. -/
@[simp, grind =] theorem coe_sternCoeff (n k : ℕ) :
    (sternCoeff n k : ℤ) = (sternPoly n).coeff k :=
  Int.toNat_of_nonneg (coeff_sternPoly_nonneg n k)
/-- At $k = 0$, the Stern triangle entry is $a(n, 0) = 1$. -/
@[simp, grind =] theorem sternCoeff_zero_right (n : ℕ) : sternCoeff n 0 = 1 := by
  exact_mod_cast (by simp : (sternCoeff n 0 : ℤ) = 1)

/-- At $k = 2^{n+1} - 2$, the top Stern triangle entry in row $n$ is $1$. -/
theorem sternCoeff_top (n : ℕ) : sternCoeff n (2 ^ (n + 1) - 2) = 1 := by
  have h : (sternCoeff n (2 ^ (n + 1) - 2) : ℤ) = 1 := by
    rw [coe_sternCoeff, ← natDegree_sternPoly n, ← Polynomial.leadingCoeff, leadingCoeff_sternPoly]
  exact_mod_cast h

/-- Entries $a(n, k)$ vanish strictly above the row degree $2^{n+1} - 2$. -/
theorem sternCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 ^ (n + 1) - 2 < k) : sternCoeff n k = 0 := by
  have h : (sternCoeff n k : ℤ) = 0 := by
    rw [coe_sternCoeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_sternPoly])
  exact_mod_cast h

/-- Monomial expansion $F_n(x) = \sum_{k=0}^{2^{n+1}-2} a(n, k) x^k$. -/
theorem sternPoly_eq_sum (n : ℕ) : sternPoly n =
    ∑ k ∈ Finset.range (2 ^ (n + 1) - 1),
      Polynomial.C (sternCoeff n k : ℤ) * Polynomial.X ^ k := by
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  rw [show 2 ^ (n + 1) - 1 = (sternPoly n).natDegree + 1 by rw [natDegree_sternPoly]; omega]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (sternPoly n)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coe_sternCoeff]

private lemma coeff_comp_X_sq (p : Polynomial ℤ) (k : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff k = if k % 2 = 0 then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial m a =>
    rw [Polynomial.monomial_comp, Polynomial.coeff_monomial, ← pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hev : k % 2 = 0
    · rw [ite_eq_left hev]
      by_cases hm : k = 2 * m
      · subst hm; simp [show 2 * m / 2 = m by omega]
      · simp [hm, show m ≠ k / 2 by omega]
    · rw [ite_eq_right hev]; simp [show k ≠ 2 * m by omega]

/-- Stern's diatomic sequence $\mathrm{fusc}(n)$ defined by
$\mathrm{fusc}(0) = 0$, $\mathrm{fusc}(1) = 1$, $\mathrm{fusc}(2n) = \mathrm{fusc}(n)$, and
$\mathrm{fusc}(2n + 1) = \mathrm{fusc}(n) + \mathrm{fusc}(n + 1)$. -/
def fusc : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then fusc ((n + 2) / 2)
    else fusc ((n + 2) / 2) + fusc ((n + 2) / 2 + 1)
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem fusc_zero : fusc 0 = 0 := by rw [fusc]
@[simp] theorem fusc_one : fusc 1 = 1 := by rw [fusc]
theorem fusc_two_mul (n : ℕ) : fusc (2 * n) = fusc n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, fusc]
    simp [show (2 * n + 2) % 2 = 0 by omega, show (2 * n + 2) / 2 = n + 1 by omega]
@[simp] theorem fusc_two : fusc 2 = 1 := by simpa using fusc_two_mul 1
theorem fusc_two_mul_add_one (n : ℕ) : fusc (2 * n + 1) = fusc n + fusc (n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, fusc]
    simp [show (2 * n + 1 + 2) % 2 = 1 by omega, show (2 * n + 1 + 2) / 2 = n + 1 by omega]
theorem fusc_pos {n : ℕ} (hn : 0 < n) : 0 < fusc n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [fusc_two_mul]; exact ih k (by omega) (by omega)
    · cases k with
      | zero => simp
      | succ k =>
        rw [fusc_two_mul_add_one]
        exact Nat.add_pos_left (ih (k + 1) (by omega) (by omega)) _
theorem fusc_coprime_succ (n : ℕ) : Nat.Coprime (fusc n) (fusc (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp
      | succ k =>
        rw [fusc_two_mul, fusc_two_mul_add_one, Nat.Coprime, Nat.gcd_self_add_right]
        exact ih (k + 1) (by omega)
    · rw [fusc_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, fusc_two_mul,
        Nat.Coprime, Nat.gcd_add_self_left]
      exact ih k (by omega)

/-- Stabilization of Stern's triangle to Stern's diatomic sequence: for every $k < 2^n$,
$a(n, k) = \mathrm{fusc}(k + 1)$. -/
theorem sternCoeff_eq_fusc_succ {n k : ℕ} (hk : k < 2 ^ n) :
    sternCoeff n k = fusc (k + 1) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simp
  | succ n ih =>
    suffices hZ : (sternPoly (n + 1)).coeff k = (fusc (k + 1) : ℤ) by
      exact_mod_cast (coe_sternCoeff (n + 1) k).trans hZ
    rw [sternPoly_succ_left]
    set q := (sternPoly n).comp (Polynomial.X ^ 2)
    have hexp : (1 + Polynomial.X + Polynomial.X ^ 2) * q =
        q + q * Polynomial.X ^ 1 + q * Polynomial.X ^ 2 := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_X_pow']
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases m with _ | j
      · simp [q, coeff_comp_X_sq]
      · have hj1 : j + 1 < 2 ^ n := by rw [pow_succ'] at hk; omega
        have hj0 : j < 2 ^ n := by omega
        have hq0 : q.coeff (2 * (j + 1)) = (sternPoly n).coeff (j + 1) := by
          simp [q, coeff_comp_X_sq, show 2 * (j + 1) / 2 = j + 1 by omega]
        have hq1 : q.coeff (2 * (j + 1) - 1) = 0 := by
          simp [q, coeff_comp_X_sq, show (2 * (j + 1) - 1) % 2 = 1 by omega]
        have hq2 : q.coeff (2 * (j + 1) - 2) = (sternPoly n).coeff j := by
          simp [q, coeff_comp_X_sq, show (2 * (j + 1) - 2) % 2 = 0 by omega,
            show (2 * (j + 1) - 2) / 2 = j by omega]
        rw [ite_eq_left (by omega : 1 ≤ 2 * (j + 1)), ite_eq_left (by omega : 2 ≤ 2 * (j + 1)),
          hq0, hq1, hq2, ← coe_sternCoeff, ← coe_sternCoeff, ih hj1, ih hj0,
          fusc_two_mul_add_one]
        push_cast; ring
    · have hm : m < 2 ^ n := by rw [pow_succ'] at hk; omega
      have hq0 : q.coeff (2 * m + 1) = 0 := by
        simp [q, coeff_comp_X_sq, show (2 * m + 1) % 2 = 1 by omega]
      have hq1 : q.coeff (2 * m + 1 - 1) = (sternPoly n).coeff m := by
        simp [q, show 2 * m + 1 - 1 = 2 * m by omega, coeff_comp_X_sq]
      have hq2 : (if 2 ≤ 2 * m + 1 then q.coeff (2 * m + 1 - 2) else 0) = 0 := by
        split_ifs with h2
        · rw [coeff_comp_X_sq, ite_eq_right (by omega)]
        · rfl
      rw [hq0, ite_eq_left (by omega : 1 ≤ 2 * m + 1), hq1, hq2, ← coe_sternCoeff, ih hm,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega, fusc_two_mul]
      ring

/-- The limiting Stern diatomic formal power series
$F(x) = \sum_{k \ge 0} \mathrm{fusc}(k + 1) x^k \in \mathbb{Z}[\![x]\!]$. -/
def sternSeries : PowerSeries ℤ := PowerSeries.mk fun k ↦ (fusc (k + 1) : ℤ)

/-- Definitional unfolding of `sternSeries`. -/
theorem sternSeries_def : sternSeries = PowerSeries.mk fun k ↦ (fusc (k + 1) : ℤ) := by rfl

/-- The $k$-th coefficient of `sternSeries` is $\mathrm{fusc}(k + 1)$. -/
@[simp, grind =]
theorem coeff_sternSeries (k : ℕ) : PowerSeries.coeff k sternSeries = (fusc (k + 1) : ℤ) := by
  simp [sternSeries]

/-- Coefficient stabilization: for $k < 2^n$, the $x^k$-coefficient of $F_n(x)$ agrees with that of
the limiting Stern power series $F(x)$. -/
theorem coeff_sternPoly_eq_coeff_sternSeries {n k : ℕ} (hk : k < 2 ^ n) :
    (sternPoly n).coeff k = PowerSeries.coeff k sternSeries := by
  rw [← coe_sternCoeff, sternCoeff_eq_fusc_succ hk, coeff_sternSeries]

/-- Consecutive coefficients $\mathrm{fusc}(k + 1)$ and $\mathrm{fusc}(k + 2)$ of $F(x)$ are
coprime for every $k \in \mathbb{N}$. -/
theorem sternSeries_coprime_succ (k : ℕ) : Nat.Coprime (fusc (k + 1)) (fusc (k + 2)) :=
  fusc_coprime_succ (k + 1)

private lemma fusc_even_succ (j : ℕ) :
    fusc (2 * (j + 1) + 1) = fusc (j + 1) + fusc (j + 2) ∧
      fusc (2 * (j + 1) + 2) = fusc (j + 2) :=
  ⟨fusc_two_mul_add_one (j + 1), by
    rw [show 2 * (j + 1) + 2 = 2 * (j + 2) by omega, fusc_two_mul]⟩

private lemma fusc_odd (j : ℕ) :
    fusc (2 * j + 1 + 1) = fusc (j + 1) ∧
      fusc (2 * j + 1 + 2) = fusc (j + 1) + fusc (j + 2) :=
  ⟨by rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, fusc_two_mul],
    by rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, fusc_two_mul_add_one]⟩

private theorem existsUnique_fusc_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    ∃! k : ℕ, fusc (k + 1) = a ∧ fusc (k + 2) = b := by
  have hmain : ∀ s : ℕ, ∀ {a b : ℕ}, a + b = s → 0 < a → 0 < b → Nat.Coprime a b →
      ∃! k : ℕ, fusc (k + 1) = a ∧ fusc (k + 2) = b := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hs ha hb hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hcop' : Nat.Coprime a (b - a) := by
          rw [show b = a + (b - a) by omega, Nat.Coprime, Nat.gcd_self_add_right] at hab; exact hab
        obtain ⟨m, ⟨hm1, hm2⟩, hmu⟩ := ih (a + (b - a)) (by omega) rfl ha (by omega) hcop'
        refine ⟨2 * m + 1, ?_, ?_⟩
        · dsimp only; rw [(fusc_odd m).1, (fusc_odd m).2, hm1, hm2]; exact ⟨rfl, by omega⟩
        · rintro k ⟨hk1, hk2⟩
          rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
          · rcases j with _ | j
            · simp at hk1 hk2; omega
            · rw [(fusc_even_succ j).1] at hk1; rw [(fusc_even_succ j).2] at hk2
              have := fusc_pos (by omega : 0 < j + 1); omega
          · rw [(fusc_odd j).1] at hk1; rw [(fusc_odd j).2] at hk2
            have hj := hmu j ⟨hk1, by omega⟩; omega
      · have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
        subst ha1; refine ⟨0, by simp, ?_⟩
        rintro k ⟨hk1, hk2⟩
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · rcases j with _ | j
          · rfl
          · rw [(fusc_even_succ j).1] at hk1; rw [(fusc_even_succ j).2] at hk2
            have := fusc_pos (by omega : 0 < j + 1); omega
        · rw [(fusc_odd j).1] at hk1; rw [(fusc_odd j).2] at hk2
          have := fusc_pos (by omega : 0 < j + 2); omega
      · have hcop' : Nat.Coprime (a - b) b := by
          rw [show a = (a - b) + b by omega, Nat.Coprime, Nat.gcd_add_self_left] at hab; exact hab
        obtain ⟨j, ⟨hj1, hj2⟩, hju⟩ := ih ((a - b) + b) (by omega) rfl (by omega) hb hcop'
        refine ⟨2 * (j + 1), ?_, ?_⟩
        · dsimp only; rw [(fusc_even_succ j).1, (fusc_even_succ j).2, hj1, hj2]
          exact ⟨by omega, rfl⟩
        · rintro k ⟨hk1, hk2⟩
          rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · rcases m with _ | m
            · simp at hk1 hk2; omega
            · rw [(fusc_even_succ m).1] at hk1; rw [(fusc_even_succ m).2] at hk2
              have hm := hju m ⟨by omega, hk2⟩; omega
          · rw [(fusc_odd m).1] at hk1; rw [(fusc_odd m).2] at hk2
            have := fusc_pos (by omega : 0 < m + 2); omega
  exact hmain (a + b) rfl ha hb hab

/-- Calkin-Wilf enumeration property of Stern's diatomic sequence: every positive rational number
$q > 0$ appears for a unique index $k \in \mathbb{N}$ as the consecutive ratio
$\mathrm{fusc}(k + 1) / \mathrm{fusc}(k + 2)$. -/
theorem existsUnique_fusc_ratio {q : ℚ} (hq : 0 < q) :
    ∃! k : ℕ, (fusc (k + 1) : ℚ) / (fusc (k + 2) : ℚ) = q := by
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have ha_coe : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have ha : 0 < a := by omega
  have hb : 0 < b := q.den_pos
  have hab : Nat.Coprime a b := q.reduced
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q, ← ha_coe]
    simp [b]
  suffices hiff : ∀ k : ℕ,
      (fusc (k + 1) : ℚ) / (fusc (k + 2) : ℚ) = q ↔
        fusc (k + 1) = a ∧ fusc (k + 2) = b by
    simpa only [hiff] using existsUnique_fusc_pair ha hb hab
  intro k
  have hf2 : (fusc (k + 2) : ℚ) ≠ 0 :=
    by exact_mod_cast (fusc_pos (by omega : 0 < k + 2)).ne'
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hq_eq, div_eq_div_iff hf2 hb0]
  norm_cast
  refine ⟨fun hmul ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hdvd1 : fusc (k + 1) ∣ a :=
    (sternSeries_coprime_succ k).dvd_of_dvd_mul_right ⟨b, hmul.symm⟩
  have hdvd2 : a ∣ fusc (k + 1) :=
    hab.dvd_of_dvd_mul_right ⟨fusc (k + 2), by linarith⟩
  have heq1 : fusc (k + 1) = a := Nat.dvd_antisymm hdvd1 hdvd2
  rw [heq1] at hmul ⊢
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha hmul.symm⟩

/-- Row sum of squares $\nu(n) = \sum_{k=0}^{2^{n+1}-2} a(n, k)^2$ of Stern's triangle. -/
noncomputable def nu (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ (n + 1) - 1), sternCoeff n k ^ 2
/-- Definitional unfolding of `nu`. -/
theorem nu_def (n : ℕ) : nu n = ∑ k ∈ Finset.range (2 ^ (n + 1) - 1), sternCoeff n k ^ 2 := by rfl

/-- Unconditional infinite-sum representation $\nu(n) = \sum_{k=0}^{\infty} a(n, k)^2$. -/
theorem nu_eq_tsum (n : ℕ) : nu n = ∑' k : ℕ, sternCoeff n k ^ 2 := by
  symm; refine tsum_eq_sum fun k hk ↦ ?_; rw [Finset.mem_range, not_lt] at hk
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  rw [sternCoeff_eq_zero_of_gt (by omega), sq, zero_mul]

/-- Generalized Stern row moment
$u_\alpha(n) = \sum_{k=0}^{\infty} \prod_{j=0}^{m-1} a(n, k + j)^{\alpha_j}$ for
$\alpha \in \mathbb{N}^m$. -/
noncomputable def sternMoment {m : ℕ} (α : Fin m → ℕ) (n : ℕ) : ℕ :=
  ∑' k : ℕ, ∏ j : Fin m, sternCoeff n (k + j.1) ^ α j
/-- Definitional unfolding of `sternMoment`. -/
theorem sternMoment_def {m : ℕ} (α : Fin m → ℕ) (n : ℕ) :
    sternMoment α n = ∑' k : ℕ, ∏ j : Fin m, sternCoeff n (k + j.1) ^ α j := by rfl

/-- Whenever $\alpha$ has at least one positive exponent, $u_\alpha(n)$ reduces to the finite sum
over $0 \le k \le 2^{n+1} - 2$. -/
theorem sternMoment_eq_sum_range {m : ℕ} (α : Fin m → ℕ) (hα : ∃ j : Fin m, 0 < α j) (n : ℕ) :
    sternMoment α n =
      ∑ k ∈ Finset.range (2 ^ (n + 1) - 1), ∏ j : Fin m, sternCoeff n (k + j.1) ^ α j := by
  rcases hα with ⟨j₀, hj₀⟩
  rw [sternMoment_def]; refine tsum_eq_sum fun k hk ↦ ?_; rw [Finset.mem_range, not_lt] at hk
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  exact Finset.prod_eq_zero (Finset.mem_univ j₀)
    (by rw [sternCoeff_eq_zero_of_gt (by omega), zero_pow hj₀.ne'])

/-- For $\alpha = (2)$, the generalized moment $u_{(2)}(n)$ reduces to $\nu(n)$. -/
@[simp, grind =] theorem sternMoment_two (n : ℕ) : sternMoment ![2] n = nu n := by
  rw [sternMoment_eq_sum_range ![2] ⟨0, by simp⟩ n, nu_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Embedding $F_n(x)$ of `sternPoly n` in the first variable $x$ of `BivariateLaurent ℤ`. -/
noncomputable def sternBivarX (n : ℕ) : LaurentPolynomial.BivariateLaurent ℤ :=
  Polynomial.aeval (LaurentPolynomial.varX ℤ) (sternPoly n)
/-- Embedding $F_n(y)$ of `sternPoly n` in the second variable $y$ of `BivariateLaurent ℤ`. -/
noncomputable def sternBivarY (n : ℕ) : LaurentPolynomial.BivariateLaurent ℤ :=
  Polynomial.aeval (LaurentPolynomial.varY ℤ) (sternPoly n)
/-- Embedding $F_n(x^{-1} y^{-1})$ of `sternPoly n` at $x^{-1} y^{-1}$ in `BivariateLaurent ℤ`. -/
noncomputable def sternBivarInvXY (n : ℕ) : LaurentPolynomial.BivariateLaurent ℤ :=
  Polynomial.aeval (LaurentPolynomial.monomial ℤ (-1) (-1)) (sternPoly n)
/-- Definitional unfolding of `sternBivarX`. -/
theorem sternBivarX_def (n : ℕ) :
    sternBivarX n = Polynomial.aeval (LaurentPolynomial.varX ℤ) (sternPoly n) := by rfl
/-- Definitional unfolding of `sternBivarY`. -/
theorem sternBivarY_def (n : ℕ) :
    sternBivarY n = Polynomial.aeval (LaurentPolynomial.varY ℤ) (sternPoly n) := by rfl
/-- Definitional unfolding of `sternBivarInvXY`. -/
theorem sternBivarInvXY_def (n : ℕ) : sternBivarInvXY n =
    Polynomial.aeval (LaurentPolynomial.monomial ℤ (-1) (-1)) (sternPoly n) := by rfl

/-- Bivariate constant-term representation for the cubic Stern row moment:
$u_{(3)}(n) = \mathrm{CT}_{x, y} F_n(x) F_n(y) F_n(x^{-1} y^{-1})$. -/
theorem sternMoment_three_eq_bivar_constTerm (n : ℕ) :
    (sternMoment ![3] n : ℤ) =
      ((sternBivarX n * sternBivarY n * sternBivarInvXY n).coeff 0).coeff 0 := by
  set N := 2 ^ (n + 1) - 1
  have halg : ∀ m : ℤ,
      (algebraMap ℤ (LaurentPolynomial.BivariateLaurent ℤ) m) =
        LaurentPolynomial.C (LaurentPolynomial.C m) := fun _ ↦ rfl
  have hX : sternBivarX n = ∑ i ∈ Finset.range N,
      LaurentPolynomial.C (LaurentPolynomial.C (sternCoeff n i : ℤ)) *
        LaurentPolynomial.monomial ℤ (i : ℤ) 0 := by
    rw [sternBivarX_def, sternPoly_eq_sum n, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, halg, map_pow, Polynomial.aeval_X, LaurentPolynomial.varX_pow]
  have hY : sternBivarY n = ∑ j ∈ Finset.range N,
      LaurentPolynomial.C (LaurentPolynomial.C (sternCoeff n j : ℤ)) *
        LaurentPolynomial.monomial ℤ 0 (j : ℤ) := by
    rw [sternBivarY_def, sternPoly_eq_sum n, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, halg, map_pow, Polynomial.aeval_X, LaurentPolynomial.varY_pow]
  have hXY : sternBivarInvXY n = ∑ k ∈ Finset.range N,
      LaurentPolynomial.C (LaurentPolynomial.C (sternCoeff n k : ℤ)) *
        LaurentPolynomial.monomial ℤ (-(k : ℤ)) (-(k : ℤ)) := by
    rw [sternBivarInvXY_def, sternPoly_eq_sum n, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, halg, map_pow, Polynomial.aeval_X,
      LaurentPolynomial.monomial_pow, mul_neg_one]
  have hXYprod : sternBivarX n * sternBivarY n =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        LaurentPolynomial.C (LaurentPolynomial.C
          ((sternCoeff n i : ℤ) * (sternCoeff n j : ℤ))) *
          LaurentPolynomial.monomial ℤ (i : ℤ) (j : ℤ) := by
    rw [hX, hY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc _ = LaurentPolynomial.C (LaurentPolynomial.C
              ((sternCoeff n i : ℤ) * (sternCoeff n j : ℤ))) *
            (LaurentPolynomial.monomial ℤ (i : ℤ) 0 * LaurentPolynomial.monomial ℤ 0 (j : ℤ)) := by
          simp only [map_mul]; ring
      _ = _ := by rw [LaurentPolynomial.monomial_mul_monomial, add_zero, zero_add]
  have hprod : sternBivarX n * sternBivarY n * sternBivarInvXY n =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        LaurentPolynomial.C (LaurentPolynomial.C
          ((sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ))) *
          LaurentPolynomial.monomial ℤ ((i : ℤ) - (k : ℤ)) ((j : ℤ) - (k : ℤ)) := by
    rw [hXYprod, hXY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc _ = LaurentPolynomial.C (LaurentPolynomial.C
              ((sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ))) *
            (LaurentPolynomial.monomial ℤ (i : ℤ) (j : ℤ) *
              LaurentPolynomial.monomial ℤ (-(k : ℤ)) (-(k : ℤ))) := by simp only [map_mul]; ring
      _ = _ := by
          rw [LaurentPolynomial.monomial_mul_monomial, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [hprod]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N,
      (if (j : ℤ) - (k : ℤ) = 0 ∧ (i : ℤ) - (k : ℤ) = 0 then
        (sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ) else 0) =
      (if j = k ∧ i = k then
        (sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ) else 0) := by
    intro i _ j _ k _
    have hcond : ((j : ℤ) - (k : ℤ) = 0 ∧ (i : ℤ) - (k : ℤ) = 0) ↔ (j = k ∧ i = k) := by omega
    by_cases hjk : j = k ∧ i = k
    · rw [ite_eq_left (hcond.mpr hjk), ite_eq_left hjk]
    · rw [ite_eq_right (mt hcond.mp hjk), ite_eq_right hjk]
  have hsum_eq :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if (j : ℤ) - (k : ℤ) = 0 ∧ (i : ℤ) - (k : ℤ) = 0 then
          (sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ) else 0) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if j = k ∧ i = k then
          (sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
      Finset.sum_congr rfl fun k hk ↦ hterm i hi j hj k hk
  rw [hsum_eq, sternMoment_eq_sum_range ![3] ⟨0, by simp⟩ n]
  push_cast; symm
  calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (if j = k ∧ i = k then
          (sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n k : ℤ) else 0)
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if i = j then (sternCoeff n i : ℤ) * (sternCoeff n j : ℤ) * (sternCoeff n j : ℤ)
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_single j]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hkj; simp [hkj.symm]
        · intro hj'; exact absurd hj hj'
    _ = ∑ i ∈ Finset.range N, (sternCoeff n i : ℤ) ^ 3 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [pow_three, mul_assoc]
        · intro j _ hji; simp [hji.symm]
        · intro hi'; exact absurd hi hi'
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by simp

/-! ### Section 2: Constant term operator and rational generating function of $\nu(n)$ -/

/-- The Laurent constant-term operator $\mathrm{CT}_x : R[x, x^{-1}] \to R$ as an $R$-linear map. -/
noncomputable def constTerm (R : Type*) [Semiring R] : LaurentPolynomial R →ₗ[R] R where
  toFun L := L.coeff 0
  map_add' L₁ L₂ := by simp
  map_smul' r L := by simp [LaurentPolynomial.smul_eq_C_mul]

/-- Definitional unfolding of `constTerm`. -/
theorem constTerm_def (R : Type*) [Semiring R] :
    ⇑(constTerm R) = fun L : LaurentPolynomial R ↦ L.coeff 0 := by rfl
/-- Applying `constTerm R` extracts the degree-$0$ coefficient `L.coeff 0`. -/
@[simp, grind =] theorem constTerm_apply {R : Type*} [Semiring R] (L : LaurentPolynomial R) :
    constTerm R L = L.coeff 0 := by rfl
/-- Constant term of a constant Laurent polynomial `C r`. -/
@[grind =] theorem constTerm_C {R : Type*} [Semiring R] (r : R) :
    constTerm R (LaurentPolynomial.C r) = r := by simp
/-- Constant term of a Laurent monomial `T k`. -/
@[grind =] theorem constTerm_T {R : Type*} [Semiring R] (k : ℤ) :
    constTerm R (LaurentPolynomial.T k) = if k = 0 then 1 else 0 := by simp
/-- Constant term of `1 : LaurentPolynomial R`. -/
@[grind =] theorem constTerm_one {R : Type*} [Semiring R] : constTerm R 1 = 1 := by simp

/-- Least degree $\mathrm{ldeg}\, L(x) \in \mathbb{Z} \cup \{\top\}$ of a Laurent polynomial. -/
def laurentLdeg {R : Type*} [Semiring R] (L : LaurentPolynomial R) : WithTop ℤ :=
  L.coeff.support.min

/-- Definitional unfolding of `laurentLdeg`. -/
theorem laurentLdeg_def {R : Type*} [Semiring R] (L : LaurentPolynomial R) :
    laurentLdeg L = L.coeff.support.min := by rfl

/-- Characterization of `LaurentPolynomial.degree L = N` for an integer $N$. -/
theorem laurentDegree_eq_coe_iff {R : Type*} [Semiring R] {L : LaurentPolynomial R} {N : ℤ} :
    L.degree = (N : WithBot ℤ) ↔ L.coeff N ≠ 0 ∧ ∀ i : ℤ, L.coeff i ≠ 0 → i ≤ N := by
  change L.coeff.support.max = (N : WithBot ℤ) ↔ _
  refine ⟨fun h ↦ ⟨Finsupp.mem_support_iff.mp (Finset.mem_of_max h), fun i hi ↦ ?_⟩,
    fun ⟨hN, hle⟩ ↦ le_antisymm
      (Finset.max_le fun i hi ↦ WithBot.coe_le_coe.mpr (hle i (Finsupp.mem_support_iff.mp hi)))
      (Finset.le_max (Finsupp.mem_support_iff.mpr hN))⟩
  exact WithBot.coe_le_coe.mp (h ▸ Finset.le_max (Finsupp.mem_support_iff.mpr hi))

/-- Every nonzero Laurent polynomial $L \ne 0$ attains an integer degree $\deg L(x) = N$. -/
theorem exists_laurentDegree_of_ne_zero {R : Type*} [Semiring R] {L : LaurentPolynomial R}
    (hL : L ≠ 0) :
    ∃ N : ℤ, L.degree = N ∧ L.coeff N ≠ 0 ∧ ∀ i : ℤ, L.coeff i ≠ 0 → i ≤ N := by
  obtain ⟨N, hN⟩ := Finset.max_of_nonempty
    (Finsupp.support_nonempty_iff.mpr fun hc ↦ hL (AddMonoidAlgebra.coeff_injective hc))
  exact ⟨N, hN, (laurentDegree_eq_coe_iff.mp hN).1, (laurentDegree_eq_coe_iff.mp hN).2⟩

/-- Characterization of `laurentLdeg L = M` for an integer $M$. -/
theorem laurentLdeg_eq_coe_iff {R : Type*} [Semiring R] {L : LaurentPolynomial R} {M : ℤ} :
    laurentLdeg L = (M : WithTop ℤ) ↔ L.coeff M ≠ 0 ∧ ∀ i : ℤ, L.coeff i ≠ 0 → M ≤ i := by
  rw [laurentLdeg_def]
  refine ⟨fun h ↦ ⟨Finsupp.mem_support_iff.mp (Finset.mem_of_min h), fun i hi ↦ ?_⟩,
    fun ⟨hM, hle⟩ ↦ le_antisymm
      (Finset.min_le (Finsupp.mem_support_iff.mpr hM))
      (Finset.le_min fun i hi ↦ WithTop.coe_le_coe.mpr (hle i (Finsupp.mem_support_iff.mp hi)))⟩
  exact WithTop.coe_le_coe.mp (h ▸ Finset.min_le (Finsupp.mem_support_iff.mpr hi))

/-- Every nonzero Laurent polynomial $L \ne 0$ attains an integer least degree
$\mathrm{ldeg}\, L(x) = M$. -/
theorem exists_laurentLdeg_of_ne_zero {R : Type*} [Semiring R] {L : LaurentPolynomial R}
    (hL : L ≠ 0) :
    ∃ M : ℤ, laurentLdeg L = M ∧ L.coeff M ≠ 0 ∧ ∀ i : ℤ, L.coeff i ≠ 0 → M ≤ i := by
  obtain ⟨M, hM⟩ := Finset.min_of_nonempty
    (Finsupp.support_nonempty_iff.mpr fun hc ↦ hL (AddMonoidAlgebra.coeff_injective hc))
  exact ⟨M, hM, (laurentLdeg_eq_coe_iff.mp hM).1, (laurentLdeg_eq_coe_iff.mp hM).2⟩

private lemma laurent_eq_sum_support {R : Type*} [Semiring R] (L : LaurentPolynomial R) :
    L = ∑ i ∈ L.coeff.support, LaurentPolynomial.C (L.coeff i) * LaurentPolynomial.T i := by
  ext a; simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply', Finset.sum_eq_single a]
  · simp
  · intro b _ hb; exact Finsupp.single_eq_of_ne' hb
  · intro ha; rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha]

/-- Sum-of-squares constant-term identity $\mathrm{CT}_x L(x) L(x^{-1}) = \sum_i a_i^2$ for any
Laurent polynomial $L$ over a commutative ring. -/
theorem constTerm_mul_invert {R : Type*} [CommRing R] (L : LaurentPolynomial R) :
    constTerm R (L * LaurentPolynomial.invert L) = ∑ i ∈ L.coeff.support, L.coeff i ^ 2 := by
  set S := L.coeff.support; set c := L.coeff
  have hL : L = ∑ i ∈ S, LaurentPolynomial.C (c i) * LaurentPolynomial.T i :=
    laurent_eq_sum_support L
  have hinv : LaurentPolynomial.invert L =
      ∑ j ∈ S, LaurentPolynomial.C (c j) * LaurentPolynomial.T (-j) := by
    conv_lhs => rw [hL]
    simp [map_sum]
  rw [hinv]; conv_lhs => rw [hL]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ j ∈ S,
      constTerm R (LaurentPolynomial.C (c i) * LaurentPolynomial.T i *
        (LaurentPolynomial.C (c j) * LaurentPolynomial.T (-j))) =
        if j = i then c i ^ 2 else 0 := fun j _ ↦ by
    have hmul : LaurentPolynomial.C (c i) * LaurentPolynomial.T i *
        (LaurentPolynomial.C (c j) * LaurentPolynomial.T (-j)) =
        LaurentPolynomial.C (c i * c j) * LaurentPolynomial.T (i - j) := by
      rw [LaurentPolynomial.T_sub]; simp only [map_mul]; ring
    rw [hmul, constTerm_apply, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
    by_cases hji : j = i
    · subst hji; simp [sq]
    · simp [hji, sub_ne_zero.mpr (Ne.symm hji)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S i]; simp [hi]

/-- Inversion invariance $\mathrm{CT}_x L(x^{-1}) = \mathrm{CT}_x L(x)$ for any Laurent
polynomial $L$. -/
theorem constTerm_invert {R : Type*} [CommRing R] (L : LaurentPolynomial R) :
    constTerm R (LaurentPolynomial.invert L) = constTerm R L := by simp

/-- Vanishing $\mathrm{CT}_x L(x) = 0$ whenever $\deg L(x) < 0$. -/
theorem constTerm_eq_zero_of_degree_lt_zero {R : Type*} [Semiring R]
    {L : LaurentPolynomial R} (h : L.degree < 0) : constTerm R L = 0 := by
  by_contra h0
  exact not_lt_of_ge (Finset.le_max (Finsupp.mem_support_iff.mpr h0) : (0 : WithBot ℤ) ≤ _) h

/-- Vanishing $\mathrm{CT}_x L(x) = 0$ whenever $\mathrm{ldeg}\, L(x) > 0$. -/
theorem constTerm_eq_zero_of_laurentLdeg_gt_zero {R : Type*} [Semiring R]
    {L : LaurentPolynomial R} (h : 0 < laurentLdeg L) : constTerm R L = 0 := by
  by_contra h0
  exact not_lt_of_ge (Finset.min_le (Finsupp.mem_support_iff.mpr h0) : _ ≤ (0 : WithTop ℤ)) h

private lemma coeff_natCast_toLaurent {R : Type*} [Semiring R] (p : Polynomial R) (k : ℕ) :
    p.toLaurent.coeff (k : ℤ) = p.coeff k := by
  rw [LaurentPolynomial.coeff_toLaurent, ← Nat.castEmbedding_apply,
    Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective]

/-- Embedding of the $n$-th Stern row polynomial $F_n(x)$ into $\mathbb{Z}[x, x^{-1}]$. -/
noncomputable def sternLaurent (n : ℕ) : LaurentPolynomial ℤ := (sternPoly n).toLaurent
/-- Definitional unfolding of `sternLaurent`. -/
theorem sternLaurent_def (n : ℕ) : sternLaurent n = (sternPoly n).toLaurent := by rfl
/-- At $n = 0$, `sternLaurent 0 = 1`. -/
@[simp, grind =] theorem sternLaurent_zero : sternLaurent 0 = 1 := by simp [sternLaurent]

/-- Right-factor Laurent recurrence
$F_{n+1}(x) = F_n(x)(1 + x^{2^n} + x^{2^{n+1}})$ in $\mathbb{Z}[x, x^{-1}]$. -/
theorem sternLaurent_succ_right (n : ℕ) : sternLaurent (n + 1) =
    sternLaurent n *
      (1 + LaurentPolynomial.T (2 ^ n : ℤ) + LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) := by
  rw [sternLaurent_def, sternPoly_succ_right, map_mul, map_add, map_add, map_one,
    Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, ← sternLaurent_def]
  push_cast; rfl

/-- Nonnegative integer coefficients of `sternLaurent n` match `(sternPoly n).coeff k`. -/
@[simp, grind =] theorem coeff_natCast_sternLaurent (n k : ℕ) :
    (sternLaurent n).coeff (k : ℤ) = (sternPoly n).coeff k :=
  coeff_natCast_toLaurent (sternPoly n) k

/-- Constant-term representation $\nu(n) = \mathrm{CT}_x F_n(x) F_n(x^{-1})$. -/
theorem nu_eq_constTerm (n : ℕ) :
    (nu n : ℤ) = constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n)) := by
  rw [constTerm_mul_invert, sternLaurent_def, LaurentPolynomial.support_coeff_toLaurent,
    Finset.sum_map]
  simp_rw [Nat.castEmbedding_apply, coeff_natCast_toLaurent, ← coe_sternCoeff]
  rw [nu_def]; push_cast; symm
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
  · have hpow : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
    have hle := Polynomial.le_natDegree_of_mem_supp k hk
    rw [natDegree_sternPoly] at hle; exact Finset.mem_range.mpr (by omega)
  · rw [Polynomial.mem_support_iff, not_not, ← coe_sternCoeff] at hk; simp [hk]

/-- Least-degree identity $\mathrm{ldeg}[F_n(x) F_n(x^{-1}) x^{2^{n+1}}] = 2$ deduced from
$\deg F_n(x) = 2^{n+1} - 2$. -/
theorem laurentLdeg_sternLaurent_shift (n : ℕ) :
    laurentLdeg
      (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
        LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) = (2 : ℤ) := by
  set D := 2 ^ (n + 1) - 2
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  have hP : sternLaurent n =
      ∑ k ∈ Finset.range (D + 1),
        LaurentPolynomial.C (sternCoeff n k : ℤ) * LaurentPolynomial.T (k : ℤ) := by
    rw [sternLaurent_def, sternPoly_eq_sum n, show 2 ^ (n + 1) - 1 = D + 1 by omega, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  have hQ : LaurentPolynomial.invert (sternLaurent n) =
      ∑ l ∈ Finset.range (D + 1),
        LaurentPolynomial.C (sternCoeff n l : ℤ) * LaurentPolynomial.T (-(l : ℤ)) := by
    rw [hP, map_sum]; simp
  set R := sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
    LaurentPolynomial.T (2 ^ (n + 1) : ℤ)
  have hR_coeff : ∀ m : ℤ, R.coeff m =
      ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
        if (k : ℤ) - (l : ℤ) + (2 ^ (n + 1) : ℤ) = m then
          (sternCoeff n k : ℤ) * (sternCoeff n l : ℤ) else 0 := fun m ↦ by
    have hR : R =
        ∑ k ∈ Finset.range (D + 1), ∑ l ∈ Finset.range (D + 1),
          LaurentPolynomial.C ((sternCoeff n k : ℤ) * (sternCoeff n l : ℤ)) *
            LaurentPolynomial.T ((k : ℤ) - (l : ℤ) + (2 ^ (n + 1) : ℤ)) := by
      dsimp [R]; rw [hQ, hP, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hT : (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial ℤ) *
          LaurentPolynomial.T (-(l : ℤ)) * LaurentPolynomial.T (2 ^ (n + 1) : ℤ) =
          LaurentPolynomial.T ((k : ℤ) - (l : ℤ) + (2 ^ (n + 1) : ℤ)) := by
        rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, sub_eq_add_neg]
      calc LaurentPolynomial.C (sternCoeff n k : ℤ) * LaurentPolynomial.T (k : ℤ) *
              (LaurentPolynomial.C (sternCoeff n l : ℤ) * LaurentPolynomial.T (-(l : ℤ))) *
              LaurentPolynomial.T (2 ^ (n + 1) : ℤ)
          = (LaurentPolynomial.C (sternCoeff n k : ℤ) * LaurentPolynomial.C (sternCoeff n l : ℤ)) *
              (LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T (-(l : ℤ)) *
                LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) := by ring
        _ = _ := by rw [← map_mul, hT]
    rw [hR]
    simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]
  have h2pow : ((2 ^ (n + 1) : ℕ) : ℤ) = (2 ^ (n + 1) : ℤ) := by push_cast; rfl
  have hD_int : (D : ℤ) = (2 ^ (n + 1) : ℤ) - 2 := by dsimp [D]; rw [← h2pow]; omega
  rw [laurentLdeg_eq_coe_iff]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have hc2 : R.coeff 2 = 1 := by
      rw [hR_coeff 2, Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single D]
        · rw [ite_eq_left (by omega), sternCoeff_zero_right, sternCoeff_top]; norm_num
        · intro l hl hlD
          have hl_le : l ≤ D := by rw [Finset.mem_range] at hl; omega
          exact ite_eq_right (by omega)
        · intro hD_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hD_mem
      · intro k _ hk0
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl_le : l ≤ D := by rw [Finset.mem_range] at hl; omega
        exact ite_eq_right (by omega)
      · intro h0_mem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ D)) h0_mem
    simp [hc2]
  · by_contra hlt; push Not at hlt; apply hm; rw [hR_coeff m]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hl_le : l ≤ D := by rw [Finset.mem_range] at hl; omega
    exact ite_eq_right (by omega)

/-- Vanishing of $\mathrm{CT}_x [F_n(x) F_n(x^{-1}) x^s]$ for every shift $s \ge 2^{n+1}$. -/
theorem constTerm_sternLaurent_shift_eq_zero {n : ℕ} {s : ℤ} (hs : (2 ^ (n + 1) : ℤ) ≤ s) :
    constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
      LaurentPolynomial.T s) = 0 := by
  set R := sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
    LaurentPolynomial.T (2 ^ (n + 1) : ℤ)
  have hldeg := laurentLdeg_eq_coe_iff.mp (laurentLdeg_sternLaurent_shift n)
  have hsplit : sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
      LaurentPolynomial.T s = LaurentPolynomial.T (s - (2 ^ (n + 1) : ℤ)) * R := by
    dsimp [R]
    rw [LaurentPolynomial.T_mul, mul_assoc (sternLaurent n * _), ← LaurentPolynomial.T_add]
    congr 2; ring
  rw [hsplit, constTerm_apply, LaurentPolynomial.coeff_T_mul]
  by_contra hne; have := hldeg.2 (0 - (s - (2 ^ (n + 1) : ℤ))) hne; omega

/-- Expansion of $F_{n+1}(x) F_{n+1}(x^{-1})$ in terms of $F_n(x) F_n(x^{-1})$. -/
theorem sternLaurent_succ_mul_invert (n : ℕ) :
    sternLaurent (n + 1) * LaurentPolynomial.invert (sternLaurent (n + 1)) =
      sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
        (LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)) + 2 * LaurentPolynomial.T (-(2 ^ n : ℤ)) + 3 +
          2 * LaurentPolynomial.T (2 ^ n : ℤ) + LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) := by
  rw [sternLaurent_succ_right]; simp only [map_mul, map_add, map_one, LaurentPolynomial.invert_T]
  have hmul : sternLaurent n *
      (1 + LaurentPolynomial.T (2 ^ n : ℤ) + LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) *
      (LaurentPolynomial.invert (sternLaurent n) *
        (1 + LaurentPolynomial.T (-(2 ^ n : ℤ)) + LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)))) =
      sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
        ((1 + LaurentPolynomial.T (2 ^ n : ℤ) + LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) *
          (1 + LaurentPolynomial.T (-(2 ^ n : ℤ)) + LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)))) := by
    ring
  rw [hmul]; congr 1
  have hpos : LaurentPolynomial.T (2 ^ (n + 1) : ℤ) =
      (LaurentPolynomial.T (2 ^ n : ℤ) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T (2 ^ n : ℤ) := by
    rw [← LaurentPolynomial.T_add, pow_succ']; congr 1; ring
  have hneg : LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)) =
      (LaurentPolynomial.T (-(2 ^ n : ℤ)) : LaurentPolynomial ℤ) *
        LaurentPolynomial.T (-(2 ^ n : ℤ)) := by
    rw [← LaurentPolynomial.T_add, pow_succ']; congr 1; ring
  have hcancel : (LaurentPolynomial.T (2 ^ n : ℤ) : LaurentPolynomial ℤ) *
      LaurentPolynomial.T (-(2 ^ n : ℤ)) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  rw [hpos, hneg]
  calc (1 + LaurentPolynomial.T (2 ^ n : ℤ) +
          LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (2 ^ n : ℤ)) *
        (1 + LaurentPolynomial.T (-(2 ^ n : ℤ)) +
          LaurentPolynomial.T (-(2 ^ n : ℤ)) * LaurentPolynomial.T (-(2 ^ n : ℤ)))
      = LaurentPolynomial.T (-(2 ^ n : ℤ)) * LaurentPolynomial.T (-(2 ^ n : ℤ)) +
        (1 + LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (-(2 ^ n : ℤ))) *
          LaurentPolynomial.T (-(2 ^ n : ℤ)) +
        (1 + LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (-(2 ^ n : ℤ)) +
          (LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (-(2 ^ n : ℤ))) *
            (LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (-(2 ^ n : ℤ)))) +
        (1 + LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (-(2 ^ n : ℤ))) *
          LaurentPolynomial.T (2 ^ n : ℤ) +
        LaurentPolynomial.T (2 ^ n : ℤ) * LaurentPolynomial.T (2 ^ n : ℤ) := by ring
    _ = _ := by rw [hcancel]; ring

private lemma constTerm_sternLaurent_neg_shift (n : ℕ) (k : ℤ) :
    constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
      LaurentPolynomial.T (-k)) =
      constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
        LaurentPolynomial.T k) := by
  rw [← constTerm_invert]; simp only [map_mul, LaurentPolynomial.involutive_invert (sternLaurent n),
    LaurentPolynomial.invert_T, neg_neg]; congr 2; exact mul_comm _ _

private lemma constTerm_smul_int (c : ℤ) (L : LaurentPolynomial ℤ) :
    constTerm ℤ (LaurentPolynomial.C c * L) = c * constTerm ℤ L := by
  rw [constTerm_apply, constTerm_apply, LaurentPolynomial.coeff_C_mul]

/-- Symmetry-folded constant-term step
$\nu(n + 1) = \mathrm{CT}_x [F_n(x) F_n(x^{-1}) (3 + 4 x^{2^n} + 2 x^{2^{n+1}})]$. -/
theorem nu_succ_eq_constTerm_with_top (n : ℕ) :
    (nu (n + 1) : ℤ) =
      constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
        (3 + 4 * LaurentPolynomial.T (2 ^ n : ℤ) + 2 * LaurentPolynomial.T (2 ^ (n + 1) : ℤ))) := by
  rw [nu_eq_constTerm (n + 1), sternLaurent_succ_mul_invert]
  set A := sternLaurent n * LaurentPolynomial.invert (sternLaurent n)
  have h1 := constTerm_sternLaurent_neg_shift n (2 ^ (n + 1) : ℤ)
  have h2 := constTerm_sternLaurent_neg_shift n (2 ^ n : ℤ)
  have hlhs : A * (LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)) +
      2 * LaurentPolynomial.T (-(2 ^ n : ℤ)) + 3 +
      2 * LaurentPolynomial.T (2 ^ n : ℤ) + LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) =
      A * LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)) +
      LaurentPolynomial.C 2 * (A * LaurentPolynomial.T (-(2 ^ n : ℤ))) +
      LaurentPolynomial.C 3 * A + LaurentPolynomial.C 2 * (A * LaurentPolynomial.T (2 ^ n : ℤ)) +
      A * LaurentPolynomial.T (2 ^ (n + 1) : ℤ) := by simp only [map_ofNat]; ring
  have hrhs : A * (3 + 4 * LaurentPolynomial.T (2 ^ n : ℤ) +
      2 * LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) =
      LaurentPolynomial.C 3 * A + LaurentPolynomial.C 4 * (A * LaurentPolynomial.T (2 ^ n : ℤ)) +
      LaurentPolynomial.C 2 * (A * LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) := by
    simp only [map_ofNat]; ring
  rw [hlhs, hrhs]; simp only [map_add, constTerm_smul_int]; dsimp [A] at h1 h2 ⊢; linarith

/-- Constant-term formula $\nu(n + 1) = \mathrm{CT}_x [F_n(x) F_n(x^{-1}) (3 + 4 x^{2^n})]$
after eliminating the $x^{2^{n+1}}$ shift via positive least degree. -/
theorem nu_succ_eq_constTerm (n : ℕ) :
    (nu (n + 1) : ℤ) =
      constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
        (3 + 4 * LaurentPolynomial.T (2 ^ n : ℤ))) := by
  rw [nu_succ_eq_constTerm_with_top n]
  set A := sternLaurent n * LaurentPolynomial.invert (sternLaurent n)
  have hexp : A * (3 + 4 * LaurentPolynomial.T (2 ^ n : ℤ) +
      2 * LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) =
      A * (3 + 4 * LaurentPolynomial.T (2 ^ n : ℤ)) +
      LaurentPolynomial.C 2 * (A * LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) := by
    simp only [map_ofNat]; ring
  rw [hexp, map_add, constTerm_smul_int,
    show A = sternLaurent n * LaurentPolynomial.invert (sternLaurent n) from rfl,
    constTerm_sternLaurent_shift_eq_zero le_rfl]; ring

/-- Auxiliary shifted constant-term state
$\nu^{(1)}(n) = \mathrm{CT}_x [F_n(x) F_n(x^{-1}) x^{2^n}]$. -/
noncomputable def nuAux (n : ℕ) : ℤ :=
  constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
    LaurentPolynomial.T (2 ^ n : ℤ))

/-- Definitional unfolding of `nuAux`. -/
theorem nuAux_def (n : ℕ) : nuAux n =
    constTerm ℤ (sternLaurent n * LaurentPolynomial.invert (sternLaurent n) *
      LaurentPolynomial.T (2 ^ n : ℤ)) := by rfl

/-- Initial value $\nu(0) = 1$. -/
@[simp, grind =] theorem nu_zero : nu 0 = 1 := by simp [nu_def]
/-- Initial value $\nu^{(1)}(0) = 0$. -/
@[simp, grind =] theorem nuAux_zero : nuAux 0 = 0 := by simp [nuAux_def]

/-- Primary linear recurrence $\nu(n + 1) = 3 \nu(n) + 4 \nu^{(1)}(n)$. -/
theorem nu_succ (n : ℕ) : (nu (n + 1) : ℤ) = 3 * (nu n : ℤ) + 4 * nuAux n := by
  rw [nu_succ_eq_constTerm n, nu_eq_constTerm n, nuAux_def]
  set A := sternLaurent n * LaurentPolynomial.invert (sternLaurent n)
  have hexp : A * (3 + 4 * LaurentPolynomial.T (2 ^ n : ℤ)) =
      LaurentPolynomial.C 3 * A +
        LaurentPolynomial.C 4 * (A * LaurentPolynomial.T (2 ^ n : ℤ)) := by
    simp only [map_ofNat]; ring
  rw [hexp, map_add, constTerm_smul_int, constTerm_smul_int]

/-- Secondary linear recurrence $\nu^{(1)}(n + 1) = \nu(n) + 2 \nu^{(1)}(n)$. -/
theorem nuAux_succ (n : ℕ) : nuAux (n + 1) = (nu n : ℤ) + 2 * nuAux n := by
  rw [nuAux_def, sternLaurent_succ_mul_invert n]
  set A := sternLaurent n * LaurentPolynomial.invert (sternLaurent n)
  have h2 : (2 ^ (n + 1) : ℤ) = 2 * (2 ^ n : ℤ) := by rw [pow_succ']
  have hshift :
      ((LaurentPolynomial.T (-(2 ^ (n + 1) : ℤ)) : LaurentPolynomial ℤ) +
        2 * LaurentPolynomial.T (-(2 ^ n : ℤ)) + 3 +
        2 * LaurentPolynomial.T (2 ^ n : ℤ) + LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) *
        LaurentPolynomial.T (2 ^ (n + 1) : ℤ) =
        1 + 2 * LaurentPolynomial.T (2 ^ n : ℤ) + 3 * LaurentPolynomial.T (2 ^ (n + 1) : ℤ) +
          2 * LaurentPolynomial.T (3 * (2 ^ n : ℤ)) + LaurentPolynomial.T (4 * (2 ^ n : ℤ)) := by
    simp only [add_mul, mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero]
    rw [neg_add_cancel, show -(2 ^ n : ℤ) + 2 ^ (n + 1) = 2 ^ n by omega,
      show (2 ^ n : ℤ) + 2 ^ (n + 1) = 3 * 2 ^ n by omega,
      show (2 ^ (n + 1) : ℤ) + 2 ^ (n + 1) = 4 * 2 ^ n by omega]
  rw [mul_assoc A, hshift]
  have hexp : A * (1 + 2 * LaurentPolynomial.T (2 ^ n : ℤ) +
      3 * LaurentPolynomial.T (2 ^ (n + 1) : ℤ) +
      2 * LaurentPolynomial.T (3 * (2 ^ n : ℤ)) + LaurentPolynomial.T (4 * (2 ^ n : ℤ))) =
      A + LaurentPolynomial.C 2 * (A * LaurentPolynomial.T (2 ^ n : ℤ)) +
      LaurentPolynomial.C 3 * (A * LaurentPolynomial.T (2 ^ (n + 1) : ℤ)) +
      LaurentPolynomial.C 2 * (A * LaurentPolynomial.T (3 * (2 ^ n : ℤ))) +
      A * LaurentPolynomial.T (4 * (2 ^ n : ℤ)) := by simp only [map_ofNat]; ring
  have hpow_pos : (0 : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast Nat.two_pow_pos n
  rw [hexp, nu_eq_constTerm n, nuAux_def n]; simp only [map_add, constTerm_smul_int]; dsimp [A]
  rw [constTerm_sternLaurent_shift_eq_zero (n := n) le_rfl,
    constTerm_sternLaurent_shift_eq_zero (n := n)
      (by omega : (2 ^ (n + 1) : ℤ) ≤ 3 * (2 ^ n : ℤ)),
    constTerm_sternLaurent_shift_eq_zero (n := n)
      (by omega : (2 ^ (n + 1) : ℤ) ≤ 4 * (2 ^ n : ℤ))]
  ring

/-- Initial value $\nu(1) = 3$. -/
@[simp, grind =] theorem nu_one : nu 1 = 3 := by
  exact_mod_cast (by rw [nu_succ 0, nu_zero, nuAux_zero]; norm_num : (nu 1 : ℤ) = 3)
/-- Initial value $\nu^{(1)}(1) = 1$. -/
@[simp, grind =] theorem nuAux_one : nuAux 1 = 1 := by simpa using nuAux_succ 0

/-- Two-component state vector $\Gamma(n) = (\nu(n), \nu^{(1)}(n))^{\mathsf{T}} \in \mathbb{Z}^2$.
-/
noncomputable def gammaVec (n : ℕ) : Fin 2 → ℤ := ![(nu n : ℤ), nuAux n]

/-- Definitional unfolding of `gammaVec`. -/
theorem gammaVec_def (n : ℕ) : gammaVec n = ![(nu n : ℤ), nuAux n] := by rfl
/-- First entry of `gammaVec n`. -/
@[simp, grind =] theorem gammaVec_apply_zero (n : ℕ) : gammaVec n 0 = (nu n : ℤ) := by rfl
/-- Second entry of `gammaVec n`. -/
@[simp, grind =] theorem gammaVec_apply_one (n : ℕ) : gammaVec n 1 = nuAux n := by rfl
/-- Initial state vector $\Gamma(0) = (1, 0)^{\mathsf{T}}$. -/
@[simp, grind =] theorem gammaVec_zero : gammaVec 0 = ![1, 0] := by ext i; fin_cases i <;> simp
/-- The $2 \times 2$ transition matrix $M = \begin{pmatrix} 3 & 4 \\ 1 & 2 \end{pmatrix}$. -/
def nuTransMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, 4], ![1, 2]]
/-- Definitional unfolding of `nuTransMatrix`. -/
theorem nuTransMatrix_def : nuTransMatrix = Matrix.of ![![3, 4], ![1, 2]] := by rfl
/-- Entry $(0, 0)$ of `nuTransMatrix`. -/
@[simp, grind =] theorem nuTransMatrix_zero_zero : nuTransMatrix 0 0 = 3 := by rfl
/-- Entry $(0, 1)$ of `nuTransMatrix`. -/
@[simp, grind =] theorem nuTransMatrix_zero_one : nuTransMatrix 0 1 = 4 := by rfl
/-- Entry $(1, 0)$ of `nuTransMatrix`. -/
@[simp, grind =] theorem nuTransMatrix_one_zero : nuTransMatrix 1 0 = 1 := by rfl
/-- Entry $(1, 1)$ of `nuTransMatrix`. -/
@[simp, grind =] theorem nuTransMatrix_one_one : nuTransMatrix 1 1 = 2 := by rfl

/-- Matrix recurrence $\Gamma(n + 1) = M \Gamma(n)$. -/
theorem gammaVec_succ (n : ℕ) : gammaVec (n + 1) = nuTransMatrix *ᵥ gammaVec n := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nu_succ]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nuAux_succ, one_mul]

/-- Closed-form matrix power formula $\Gamma(n) = M^n \Gamma(0)$. -/
theorem gammaVec_eq_pow_mulVec (n : ℕ) : gammaVec n = (nuTransMatrix ^ n) *ᵥ gammaVec 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [gammaVec_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Ordinary generating series $\sum_{n \ge 0} \nu(n) x^n \in \mathbb{Q}[\![x]\!]$. -/
noncomputable def nuGenSeries : PowerSeries ℚ := PowerSeries.mk fun n ↦ (nu n : ℚ)
/-- Ordinary generating series $\sum_{n \ge 0} \nu^{(1)}(n) x^n \in \mathbb{Q}[\![x]\!]$. -/
noncomputable def nuAuxGenSeries : PowerSeries ℚ := PowerSeries.mk fun n ↦ (nuAux n : ℚ)

/-- Definitional unfolding of `nuGenSeries`. -/
theorem nuGenSeries_def : nuGenSeries = PowerSeries.mk fun n ↦ (nu n : ℚ) := by rfl
/-- Definitional unfolding of `nuAuxGenSeries`. -/
theorem nuAuxGenSeries_def : nuAuxGenSeries = PowerSeries.mk fun n ↦ (nuAux n : ℚ) := by rfl
/-- The $n$-th coefficient of `nuGenSeries` is $\nu(n)$. -/
@[simp, grind =] theorem coeff_nuGenSeries (n : ℕ) :
    PowerSeries.coeff n nuGenSeries = (nu n : ℚ) := by simp [nuGenSeries]
/-- The $n$-th coefficient of `nuAuxGenSeries` is $\nu^{(1)}(n)$. -/
@[simp, grind =] theorem coeff_nuAuxGenSeries (n : ℕ) :
    PowerSeries.coeff n nuAuxGenSeries = (nuAux n : ℚ) := by simp [nuAuxGenSeries]

/-- Matrix resolvent $I - x M$ over $\mathbb{Q}[\![x]\!]$. -/
noncomputable def nuResolventMatrix : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) :=
  1 - (PowerSeries.X : PowerSeries ℚ) • nuTransMatrix.map (algebraMap ℤ (PowerSeries ℚ))

/-- Definitional unfolding of `nuResolventMatrix`. -/
theorem nuResolventMatrix_def : nuResolventMatrix =
    1 - (PowerSeries.X : PowerSeries ℚ) • nuTransMatrix.map (algebraMap ℤ (PowerSeries ℚ)) := by rfl

/-- Determinant $\det(I - x M) = 1 - 5 x + 2 x^2$ in $\mathbb{Q}[\![x]\!]$. -/
theorem det_nuResolventMatrix :
    nuResolventMatrix.det = 1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
  rw [Matrix.det_fin_two, nuResolventMatrix_def]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, Matrix.map_apply,
    nuTransMatrix_zero_zero, nuTransMatrix_zero_one, nuTransMatrix_one_zero, nuTransMatrix_one_one,
    smul_eq_mul, map_ofNat, map_one]; ring

/-- The determinant $\det(I - x M)$ is a unit in $\mathbb{Q}[\![x]\!]$. -/
theorem isUnit_det_nuResolventMatrix : IsUnit nuResolventMatrix.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, det_nuResolventMatrix]; simp

/-- Adjugate inverse formula $(I - x M)^{-1} = \det(I - x M)^{-1} (I - x M)^*$ over
$\mathbb{Q}[\![x]\!]$. -/
theorem inv_nuResolventMatrix_eq_adjugate :
    nuResolventMatrix⁻¹ = (nuResolventMatrix.det)⁻¹ • nuResolventMatrix.adjugate := by
  rw [Matrix.inv_def]; congr 1
  have hu := isUnit_det_nuResolventMatrix
  have hconst : PowerSeries.constantCoeff nuResolventMatrix.det ≠ 0 := by
    rw [det_nuResolventMatrix]; simp
  exact hu.mul_left_cancel
    ((Ring.mul_inverse_cancel _ hu).trans (PowerSeries.mul_inv_cancel _ hconst).symm)

/-- Entrywise power-series expansion of $(I - x M)^{-1}$: the $x^n$-coefficient of entry $(i, j)$
equals $(M^n)_{i, j}$. -/
theorem coeff_inv_nuResolventMatrix (n : ℕ) (i j : Fin 2) :
    PowerSeries.coeff n (nuResolventMatrix⁻¹ i j) = ((nuTransMatrix ^ n) i j : ℚ) := by
  set S : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ) :=
    Matrix.of fun r c ↦ PowerSeries.mk fun m ↦ ((nuTransMatrix ^ m) r c : ℚ)
  suffices hinv : nuResolventMatrix⁻¹ = S by rw [hinv]; simp [S]
  have hmul : nuResolventMatrix * S = 1 := by
    ext r c n'; rw [nuResolventMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    simp only [map_sub]
    have hsmul : ((PowerSeries.X : PowerSeries ℚ) •
        nuTransMatrix.map (algebraMap ℤ (PowerSeries ℚ)) * S) r c =
        ∑ k : Fin 2, (PowerSeries.X : PowerSeries ℚ) *
          (algebraMap ℤ (PowerSeries ℚ) (nuTransMatrix r k) * S k c) := by
      simp [Matrix.mul_apply, mul_assoc]
    rw [hsmul, map_sum]
    cases n' with
    | zero =>
      simp only [S, Matrix.of_apply, PowerSeries.coeff_mk, pow_zero,
        PowerSeries.coeff_zero_X_mul, Finset.sum_const_zero, sub_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
    | succ m =>
      have halg : ∀ z : ℤ, algebraMap ℤ (PowerSeries ℚ) z = PowerSeries.C (z : ℚ) :=
        fun z ↦ by simp [PowerSeries.C]
      simp only [PowerSeries.coeff_succ_X_mul, halg, PowerSeries.coeff_C_mul, S, Matrix.of_apply,
        PowerSeries.coeff_mk]
      have hpow_step : ((nuTransMatrix ^ (m + 1)) r c : ℚ) =
          ∑ k : Fin 2, (nuTransMatrix r k : ℚ) * ((nuTransMatrix ^ m) k c : ℚ) := by
        rw [pow_succ', Matrix.mul_apply]; push_cast; rfl
      rw [hpow_step, sub_self]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
  calc nuResolventMatrix⁻¹
      = nuResolventMatrix⁻¹ * (nuResolventMatrix * S) := by rw [hmul, Matrix.mul_one]
    _ = (nuResolventMatrix⁻¹ * nuResolventMatrix) * S := (Matrix.mul_assoc _ _ _).symm
    _ = S := by rw [Matrix.nonsing_inv_mul _ isUnit_det_nuResolventMatrix, Matrix.one_mul]

/-- Explicit rational formula for $(I - x M)^{-1} \Gamma(0)$ over $\mathbb{Q}[\![x]\!]$. -/
theorem inv_nuResolventMatrix_mulVec_init :
    nuResolventMatrix⁻¹ *ᵥ ![1, 0] =
      ![(1 - 2 * PowerSeries.X) * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹,
        PowerSeries.X * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹] := by
  have hm0 : ∀ A : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ), (A *ᵥ ![1, 0]) 0 = A 0 0 := fun A ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : ∀ A : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ), (A *ᵥ ![1, 0]) 1 = A 1 0 := fun A ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine funext fun i ↦ ?_; fin_cases i
  · change (nuResolventMatrix⁻¹ *ᵥ ![1, 0]) 0 =
      (1 - 2 * PowerSeries.X) * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹
    rw [hm0, inv_nuResolventMatrix_eq_adjugate, det_nuResolventMatrix, Matrix.adjugate_fin_two,
      nuResolventMatrix_def]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.map_apply, nuTransMatrix_one_one, smul_eq_mul, map_ofNat]; ring
  · change (nuResolventMatrix⁻¹ *ᵥ ![1, 0]) 1 =
      PowerSeries.X * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹
    rw [hm1, inv_nuResolventMatrix_eq_adjugate, det_nuResolventMatrix, Matrix.adjugate_fin_two,
      nuResolventMatrix_def]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.sub_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.map_apply,
      nuTransMatrix_one_zero, smul_eq_mul, map_one]; ring

/-- Identification of $(I - x M)^{-1} \Gamma(0)$ with the vector generating series
$(\sum_{n \ge 0} \nu(n) x^n, \sum_{n \ge 0} \nu^{(1)}(n) x^n)^{\mathsf{T}}$. -/
theorem inv_nuResolventMatrix_mulVec_eq_genSeries :
    nuResolventMatrix⁻¹ *ᵥ ![1, 0] = ![nuGenSeries, nuAuxGenSeries] := by
  refine funext fun i ↦ PowerSeries.ext fun n ↦ ?_
  have hmul : (nuResolventMatrix⁻¹ *ᵥ ![1, 0]) i = nuResolventMatrix⁻¹ i 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmul, coeff_inv_nuResolventMatrix]
  have hgamma : (gammaVec n i : ℚ) = ((nuTransMatrix ^ n) i 0 : ℚ) := by
    rw [gammaVec_eq_pow_mulVec n, gammaVec_zero]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simpa using hgamma.symm

/-- Stanley's rational generating function
$\sum_{n \ge 0} \nu(n) x^n = \frac{1 - 2x}{1 - 5x + 2x^2}$ in $\mathbb{Q}[\![x]\!]$. -/
theorem nuGenSeries_eq : nuGenSeries =
    (1 - 2 * PowerSeries.X) * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹ := by
  simpa using congr_fun
    (Eq.trans inv_nuResolventMatrix_mulVec_eq_genSeries.symm inv_nuResolventMatrix_mulVec_init) 0

/-- Rational generating function
$\sum_{n \ge 0} \nu^{(1)}(n) x^n = \frac{x}{1 - 5x + 2x^2}$ in $\mathbb{Q}[\![x]\!]$. -/
theorem nuAuxGenSeries_eq : nuAuxGenSeries =
    PowerSeries.X * (1 - 5 * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹ := by
  simpa using congr_fun
    (Eq.trans inv_nuResolventMatrix_mulVec_eq_genSeries.symm inv_nuResolventMatrix_mulVec_init) 1

/-! ### Modified Stern polynomials $G_n(x)$, $\omega(n)$, generalized products, and Section 3 API -/

/-- Modified Stern row polynomial
$G_n(x) = \prod_{i=0}^{n-1} (1 + x^{2^i + 1} + x^{2^{i+1} + 1})$ over $\mathbb{Z}$. -/
noncomputable def modSternPoly (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (1 + Polynomial.X ^ (2 ^ i + 1) + Polynomial.X ^ (2 ^ (i + 1) + 1))

/-- Definitional unfolding of `modSternPoly`. -/
theorem modSternPoly_def (n : ℕ) : modSternPoly n =
    ∏ i ∈ Finset.range n,
      (1 + Polynomial.X ^ (2 ^ i + 1) + Polynomial.X ^ (2 ^ (i + 1) + 1)) := by rfl
/-- At $n = 0$, the modified Stern polynomial is $G_0(x) = 1$. -/
@[simp, grind =] theorem modSternPoly_zero : modSternPoly 0 = 1 := by simp [modSternPoly]
/-- Multiplicative step $G_{n+1}(x) = G_n(x)(1 + x^{2^n + 1} + x^{2^{n+1} + 1})$. -/
theorem modSternPoly_succ (n : ℕ) : modSternPoly (n + 1) =
    modSternPoly n * (1 + Polynomial.X ^ (2 ^ n + 1) + Polynomial.X ^ (2 ^ (n + 1) + 1)) := by
  simp [modSternPoly, Finset.prod_range_succ]

/-- Every modified Stern polynomial $G_n(x)$ is monic. -/
theorem monic_modSternPoly (n : ℕ) : (modSternPoly n).Monic := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    rw [modSternPoly_succ]; exact ih.mul (monic_trinomial_factor (Nat.succ_pos _)
      (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)) 1)).1

/-- Constant coefficient $G_n(0) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_zero_modSternPoly (n : ℕ) : (modSternPoly n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [modSternPoly_succ, Polynomial.mul_coeff_zero, ih, one_mul]
    simp [Polynomial.coeff_X_pow]

/-- All coefficients of $G_n(x)$ are nonnegative integers. -/
theorem coeff_modSternPoly_nonneg (n k : ℕ) : 0 ≤ (modSternPoly n).coeff k := by
  induction n generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [hk, Polynomial.coeff_one]
  | succ n ih =>
    rw [modSternPoly_succ]
    have hexp : modSternPoly n *
        (1 + Polynomial.X ^ (2 ^ n + 1) + Polynomial.X ^ (2 ^ (n + 1) + 1)) =
        modSternPoly n + modSternPoly n * Polynomial.X ^ (2 ^ n + 1) +
          modSternPoly n * Polynomial.X ^ (2 ^ (n + 1) + 1) := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_X_pow']
    have h1 : 0 ≤ if 2 ^ n + 1 ≤ k then (modSternPoly n).coeff (k - (2 ^ n + 1)) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    have h2 :
        0 ≤ if 2 ^ (n + 1) + 1 ≤ k then (modSternPoly n).coeff (k - (2 ^ (n + 1) + 1)) else 0 := by
      split_ifs <;> [exact ih _; exact le_rfl]
    linarith [ih k]

/-- Every modified Stern polynomial $G_n(x)$ is nonzero. -/
theorem modSternPoly_ne_zero (n : ℕ) : modSternPoly n ≠ 0 :=
  fun h ↦ by simpa [h] using coeff_zero_modSternPoly n

/-- Exact degree formula $\deg G_n(x) = 2^{n+1} - 2 + n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem natDegree_modSternPoly (n : ℕ) : (modSternPoly n).natDegree = 2 ^ (n + 1) - 2 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf := monic_trinomial_factor (Nat.succ_pos _)
      (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self n)) 1)
    rw [modSternPoly_succ, (monic_modSternPoly n).natDegree_mul hf.1, ih, hf.2]
    have hpow : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
    have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ']; ring
    omega

/-- Leading coefficient of $G_n(x)$ equals $1$. -/
@[simp, grind =] theorem leadingCoeff_modSternPoly (n : ℕ) : (modSternPoly n).leadingCoeff = 1 :=
  (monic_modSternPoly n).leadingCoeff

/-- Nonnegative coefficient $b(n, k)$ of $x^k$ in $G_n(x)$. -/
noncomputable def modSternCoeff (n k : ℕ) : ℕ := ((modSternPoly n).coeff k).toNat
/-- Definitional unfolding of `modSternCoeff`. -/
theorem modSternCoeff_def (n k : ℕ) : modSternCoeff n k = ((modSternPoly n).coeff k).toNat := by
  rfl
/-- Integer cast of `modSternCoeff n k` recovers `(modSternPoly n).coeff k`. -/
@[simp, grind =] theorem coe_modSternCoeff (n k : ℕ) :
    (modSternCoeff n k : ℤ) = (modSternPoly n).coeff k :=
  Int.toNat_of_nonneg (coeff_modSternPoly_nonneg n k)

/-- Coefficients $b(n, k)$ vanish strictly above $\deg G_n(x) = 2^{n+1} - 2 + n$. -/
theorem modSternCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 ^ (n + 1) - 2 + n < k) :
    modSternCoeff n k = 0 := by
  have h : (modSternCoeff n k : ℤ) = 0 := by
    rw [coe_modSternCoeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_modSternPoly])
  exact_mod_cast h

/-- Sum of squared coefficients $\omega(n) = \sum_{k=0}^{2^{n+1}+n-1} b(n, k)^2$ of $G_n(x)$. -/
noncomputable def omegaSeq (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ (n + 1) + n), modSternCoeff n k ^ 2
/-- Definitional unfolding of `omegaSeq`. -/
theorem omegaSeq_def (n : ℕ) :
    omegaSeq n = ∑ k ∈ Finset.range (2 ^ (n + 1) + n), modSternCoeff n k ^ 2 := by rfl

/-- Unconditional infinite-sum representation $\omega(n) = \sum_{k=0}^{\infty} b(n, k)^2$. -/
theorem omegaSeq_eq_tsum (n : ℕ) : omegaSeq n = ∑' k : ℕ, modSternCoeff n k ^ 2 := by
  symm; refine tsum_eq_sum fun k hk ↦ ?_; rw [Finset.mem_range, not_lt] at hk
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  rw [modSternCoeff_eq_zero_of_gt (by omega), sq, zero_mul]

/-- Embedding of the modified Stern polynomial $G_n(x)$ into $\mathbb{Z}[x, x^{-1}]$. -/
noncomputable def modSternLaurent (n : ℕ) : LaurentPolynomial ℤ := (modSternPoly n).toLaurent
/-- Definitional unfolding of `modSternLaurent`. -/
theorem modSternLaurent_def (n : ℕ) : modSternLaurent n = (modSternPoly n).toLaurent := by rfl
/-- At $n = 0$, `modSternLaurent 0 = 1`. -/
@[simp, grind =] theorem modSternLaurent_zero : modSternLaurent 0 = 1 := by simp [modSternLaurent]

/-- Multiplicative Laurent recurrence
$G_{n+1}(x) = G_n(x)(1 + x^{2^n + 1} + x^{2^{n+1} + 1})$ in $\mathbb{Z}[x, x^{-1}]$. -/
theorem modSternLaurent_succ (n : ℕ) : modSternLaurent (n + 1) = modSternLaurent n *
    (1 + LaurentPolynomial.T ((2 ^ n : ℤ) + 1) + LaurentPolynomial.T ((2 ^ (n + 1) : ℤ) + 1)) := by
  rw [modSternLaurent_def, modSternPoly_succ, map_mul, map_add, map_add, map_one,
    Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, ← modSternLaurent_def]
  push_cast; rfl

/-- Nonnegative integer coefficients of `modSternLaurent n` match `(modSternPoly n).coeff k`. -/
@[simp, grind =] theorem coeff_natCast_modSternLaurent (n k : ℕ) :
    (modSternLaurent n).coeff (k : ℤ) = (modSternPoly n).coeff k :=
  coeff_natCast_toLaurent (modSternPoly n) k

/-- Negative-degree coefficients of $G_n(x)$ vanish in $\mathbb{Z}[x, x^{-1}]$. -/
theorem coeff_modSternLaurent_eq_zero_of_lt_zero {n : ℕ} {k : ℤ} (hk : k < 0) :
    (modSternLaurent n).coeff k = 0 :=
  TauCeti.exists_toLaurent_eq_iff.mp ⟨modSternPoly n, rfl⟩ k hk

/-- Coefficients of $G_n(x)$ in $\mathbb{Z}[x, x^{-1}]$ vanish strictly above $2^{n+1} - 2 + n$. -/
theorem coeff_modSternLaurent_eq_zero_of_gt {n : ℕ} {k : ℤ}
    (hk : (2 ^ (n + 1) - 2 + n : ℤ) < k) : (modSternLaurent n).coeff k = 0 := by
  have hpow_nat : 2 ≤ 2 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  have hcast : ((2 ^ (n + 1) : ℕ) : ℤ) = (2 ^ (n + 1) : ℤ) := by push_cast; rfl
  rw [← hcast] at hk; lift k to ℕ using (by omega)
  rw [coeff_natCast_modSternLaurent, ← coe_modSternCoeff, modSternCoeff_eq_zero_of_gt (by omega),
    Nat.cast_zero]

/-- Constant-term representation $\omega(n) = \mathrm{CT}_x G_n(x) G_n(x^{-1})$. -/
theorem omegaSeq_eq_constTerm (n : ℕ) : (omegaSeq n : ℤ) =
    constTerm ℤ (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)) := by
  rw [constTerm_mul_invert, modSternLaurent_def, LaurentPolynomial.support_coeff_toLaurent,
    Finset.sum_map]
  simp_rw [Nat.castEmbedding_apply, coeff_natCast_toLaurent, ← coe_modSternCoeff]
  rw [omegaSeq_def]; push_cast; symm
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
  · have hpow : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
    have hle := Polynomial.le_natDegree_of_mem_supp k hk
    rw [natDegree_modSternPoly] at hle; exact Finset.mem_range.mpr (by omega)
  · rw [Polynomial.mem_support_iff, not_not, ← coe_modSternCoeff] at hk; simp [hk]

/-- Initial value $\omega(0) = 1$. -/
@[simp, grind =] theorem omegaSeq_zero : omegaSeq 0 = 1 := by
  exact_mod_cast (by simp [omegaSeq_eq_constTerm] : (omegaSeq 0 : ℤ) = 1)

/-- Two-parameter generalized modified Stern Laurent polynomial
$\prod_{i=0}^{n-1} (1 + x^{2^i + \epsilon_1} + x^{2^{i+1} + \epsilon_2}) \in \mathbb{Z}[x, x^{-1}]$.
-/
noncomputable def genModSternLaurent (ε₁ ε₂ : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  ∏ i ∈ Finset.range n,
    (1 + LaurentPolynomial.T ((2 ^ i : ℤ) + ε₁) + LaurentPolynomial.T ((2 ^ (i + 1) : ℤ) + ε₂))

/-- Definitional unfolding of `genModSternLaurent`. -/
theorem genModSternLaurent_def (ε₁ ε₂ : ℤ) (n : ℕ) : genModSternLaurent ε₁ ε₂ n =
    ∏ i ∈ Finset.range n,
      (1 + LaurentPolynomial.T ((2 ^ i : ℤ) + ε₁) +
        LaurentPolynomial.T ((2 ^ (i + 1) : ℤ) + ε₂)) := by rfl
/-- At $n = 0$, `genModSternLaurent ε₁ ε₂ 0 = 1`. -/
@[simp, grind =] theorem genModSternLaurent_zero (ε₁ ε₂ : ℤ) :
    genModSternLaurent ε₁ ε₂ 0 = 1 := by simp [genModSternLaurent]
/-- Multiplicative step of `genModSternLaurent`. -/
theorem genModSternLaurent_succ (ε₁ ε₂ : ℤ) (n : ℕ) : genModSternLaurent ε₁ ε₂ (n + 1) =
    genModSternLaurent ε₁ ε₂ n * (1 + LaurentPolynomial.T ((2 ^ n : ℤ) + ε₁) +
      LaurentPolynomial.T ((2 ^ (n + 1) : ℤ) + ε₂)) := by
  simp [genModSternLaurent, Finset.prod_range_succ]
/-- Specializing $(\epsilon_1, \epsilon_2) = (1, 1)$ recovers `modSternLaurent n`. -/
@[simp, grind =] theorem genModSternLaurent_one_one (n : ℕ) :
    genModSternLaurent 1 1 n = modSternLaurent n := by
  induction n with
  | zero => simp
  | succ n ih => rw [genModSternLaurent_succ, modSternLaurent_succ, ih]
/-- Specializing $(\epsilon_1, \epsilon_2) = (0, 0)$ recovers `sternLaurent n`. -/
@[simp, grind =] theorem genModSternLaurent_zero_zero (n : ℕ) :
    genModSternLaurent 0 0 n = sternLaurent n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genModSternLaurent_succ, sternLaurent_succ_right, ih, add_zero, add_zero]

/-- Shift-exponent table $(-2, -1, 0, 1, 2)$ indexing the five components of $\Psi_n$ and $\Phi_n$.
-/
def psiIdx : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]
/-- Definitional unfolding of `psiIdx`. -/
theorem psiIdx_def : psiIdx = ![-2, -1, 0, 1, 2] := by rfl
/-- Value of `psiIdx` at index `0`. -/
@[simp, grind =] theorem psiIdx_zero : psiIdx 0 = -2 := by rfl
/-- Value of `psiIdx` at index `1`. -/
@[simp, grind =] theorem psiIdx_one : psiIdx 1 = -1 := by rfl
/-- Value of `psiIdx` at index `2`. -/
@[simp, grind =] theorem psiIdx_two : psiIdx 2 = 0 := by rfl
/-- Value of `psiIdx` at index `3`. -/
@[simp, grind =] theorem psiIdx_three : psiIdx 3 = 1 := by rfl
/-- Value of `psiIdx` at index `4`. -/
@[simp, grind =] theorem psiIdx_four : psiIdx 4 = 2 := by rfl
/-- Uniform affine formula `psiIdx i = (i : ℤ) - 2` for $i \in \mathrm{Fin}\, 5$. -/
theorem psiIdx_val (i : Fin 5) : psiIdx i = (i.1 : ℤ) - 2 := by fin_cases i <;> rfl

/-- Five-component Laurent state vector $\Psi_n$ with entries
$\psi_n^{(k)} = x^{k \cdot 2^n} G_n(x) G_n(x^{-1})$ for $k \in \{-2, -1, 0, 1, 2\}$. -/
noncomputable def psiState (n : ℕ) : Fin 5 → LaurentPolynomial ℤ := fun i ↦
  LaurentPolynomial.T (psiIdx i * (2 ^ n : ℤ)) *
    (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n))

/-- Definitional unfolding of `psiState`. -/
theorem psiState_def (n : ℕ) : psiState n = fun i ↦
    LaurentPolynomial.T (psiIdx i * (2 ^ n : ℤ)) *
      (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)) := by rfl

/-- Evaluation of `psiState n` at component $i \in \mathrm{Fin}\, 5$. -/
@[simp, grind =] theorem psiState_apply (n : ℕ) (i : Fin 5) : psiState n i =
    LaurentPolynomial.T (psiIdx i * (2 ^ n : ℤ)) *
      (modSternLaurent n * LaurentPolynomial.invert (modSternLaurent n)) := by rfl

/-- Extracting the constant term of the middle component $\psi_n^{(0)} = (\Psi_n)_2$ recovers
$\omega(n)$. -/
theorem constTerm_psiState_two (n : ℕ) : constTerm ℤ (psiState n 2) = (omegaSeq n : ℤ) := by
  simp [omegaSeq_eq_constTerm]

/-- The $5 \times 5$ Laurent transfer matrix $B = A|_{u=x, v=x}$ over $\mathbb{Z}[x, x^{-1}]$. -/
noncomputable def transferMatrixB : Matrix (Fin 5) (Fin 5) (LaurentPolynomial ℤ) :=
  Matrix.of
    ![![LaurentPolynomial.T 1, 0, 0, 0, 0],
      ![3, LaurentPolynomial.T 1 + 1, LaurentPolynomial.T 1, 0, 0],
      ![LaurentPolynomial.T (-1), LaurentPolynomial.T (-1) + 1, 3,
        LaurentPolynomial.T 1 + 1, LaurentPolynomial.T 1],
      ![0, 0, LaurentPolynomial.T (-1), LaurentPolynomial.T (-1) + 1, 3],
      ![0, 0, 0, 0, LaurentPolynomial.T (-1)]]

/-- Definitional unfolding of `transferMatrixB`. -/
theorem transferMatrixB_def : transferMatrixB = Matrix.of
    ![![LaurentPolynomial.T 1, 0, 0, 0, 0],
      ![3, LaurentPolynomial.T 1 + 1, LaurentPolynomial.T 1, 0, 0],
      ![LaurentPolynomial.T (-1), LaurentPolynomial.T (-1) + 1, 3,
        LaurentPolynomial.T 1 + 1, LaurentPolynomial.T 1],
      ![0, 0, LaurentPolynomial.T (-1), LaurentPolynomial.T (-1) + 1, 3],
      ![0, 0, 0, 0, LaurentPolynomial.T (-1)]] := by rfl

/-- Row `0` of `transferMatrixB`. -/
@[simp, grind =] theorem transferMatrixB_zero :
    transferMatrixB 0 = ![LaurentPolynomial.T 1, 0, 0, 0, 0] := by rfl
/-- Row `1` of `transferMatrixB`. -/
@[simp, grind =] theorem transferMatrixB_one :
    transferMatrixB 1 = ![3, LaurentPolynomial.T 1 + 1, LaurentPolynomial.T 1, 0, 0] := by rfl
/-- Row `2` of `transferMatrixB`. -/
@[simp, grind =] theorem transferMatrixB_two : transferMatrixB 2 =
    ![LaurentPolynomial.T (-1), LaurentPolynomial.T (-1) + 1, 3,
      LaurentPolynomial.T 1 + 1, LaurentPolynomial.T 1] := by rfl
/-- Row `3` of `transferMatrixB`. -/
@[simp, grind =] theorem transferMatrixB_three :
    transferMatrixB 3 =
      ![0, 0, LaurentPolynomial.T (-1), LaurentPolynomial.T (-1) + 1, 3] := by rfl
/-- Row `4` of `transferMatrixB`. -/
@[simp, grind =] theorem transferMatrixB_four :
    transferMatrixB 4 = ![0, 0, 0, 0, LaurentPolynomial.T (-1)] := by rfl

/-- Inversion symmetry $B_{i, j}(x^{-1}) = B_{4 - i, 4 - j}(x)$ of the transfer matrix $B$. -/
theorem invert_transferMatrixB (i j : Fin 5) :
    LaurentPolynomial.invert (transferMatrixB i j) = transferMatrixB i.rev j.rev := by
  fin_cases i <;> fin_cases j <;> simp [map_ofNat]

end Papers.arxiv_2506_13375
