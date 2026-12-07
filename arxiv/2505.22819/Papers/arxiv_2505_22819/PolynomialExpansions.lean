module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhay Benmoussa, "A New Identity Linking
   Bernoulli Numbers, Stirling Numbers of the First Kind, and Bessel Numbers of the First Kind",
   arXiv:2505.22819 (v5), https://arxiv.org/abs/2505.22819. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BesselNumber.SignedBesselFirst
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Expansions and Operational Monomial Identities

This module formalizes the classical Stirling--Bernoulli relation, the scaled falling-factorial
lemma, and the operational-identity monomial expansion from Abdelhay Benmoussa,
*A New Identity Linking Bernoulli Numbers, Stirling Numbers of the First Kind, and Bessel Numbers
of the First Kind* (`arXiv:2505.22819v5`).

## Main declarations

- `Papers.arxiv_2505_22819.bernoulli_eq_sum_stirlingSecond`: the classical Stirling--Bernoulli
  identity $B_n = \sum_{k=0}^{n} S(n, k) \frac{(-1)^k k!}{k + 1}$.
- `Papers.arxiv_2505_22819.prod_X_sub_two_mul_eq_sum_signedStirlingFirst` and
  `Papers.arxiv_2505_22819.prod_sub_two_mul_eq_sum_signedStirlingFirst`: the scaled falling
  factorial expansion $\prod_{j=0}^{n-1} (t - 2j) = \sum_{k=0}^{n} 2^{n - k} s(n, k) t^k$,
  proved via the rescaling $2^n (t / 2)_n$.
- `Papers.arxiv_2505_22819.iteratedDeriv_rpow_const`,
  `Papers.arxiv_2505_22819.iter_invMulDeriv_rpow_const`,
  `Papers.arxiv_2505_22819.prod_sub_two_mul_eq_sum_signedBesselFirst_real`,
  `Papers.arxiv_2505_22819.prod_X_sub_two_mul_eq_sum_signedBesselFirst`, and
  `Papers.arxiv_2505_22819.prod_sub_two_mul_eq_sum_signedBesselFirst`: applying the operational
  identity $(x^{-1} D)^n = \sum_{k=0}^{n} b(n, k) x^{k - 2n} D^k$ to the power function $x^t$
  yields $\prod_{j=0}^{n-1} (t - 2j) = \sum_{k=0}^{n} b(n, k) (t)_k$.
- `Papers.arxiv_2505_22819.sum_two_pow_signedStirlingFirst_X_pow_eq_sum_signedBesselFirst` and
  `Papers.arxiv_2505_22819.sum_two_pow_signedStirlingFirst_pow_eq_sum_signedBesselFirst`:
  equating the two expansions gives
  $\sum_{k=0}^{n} 2^{n - k} s(n, k) t^k = \sum_{k=0}^{n} b(n, k) (t)_k$.

## Source correspondence

Source file: `bernoulli-bessel-stirling.tex` (`arXiv:2505.22819v5`):

- Equation (1): `bernoulli_eq_sum_stirlingSecond`.
- Lemma 1 (Equation (6)):
  `prod_X_sub_two_mul_eq_sum_signedStirlingFirst` and
  `prod_sub_two_mul_eq_sum_signedStirlingFirst`.
- Proof of Theorem 2, operational monomial step (Equation (5) applied to $x^t$):
  `iteratedDeriv_rpow_const`, `iter_invMulDeriv_rpow_const`,
  `prod_sub_two_mul_eq_sum_signedBesselFirst_real`,
  `prod_X_sub_two_mul_eq_sum_signedBesselFirst`, and
  `prod_sub_two_mul_eq_sum_signedBesselFirst`.
- Equation (8):
  `sum_two_pow_signedStirlingFirst_X_pow_eq_sum_signedBesselFirst` and
  `sum_two_pow_signedStirlingFirst_pow_eq_sum_signedBesselFirst`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22819

open Finset PaperLib Polynomial

/-! ### Classical Stirling--Bernoulli relation -/

/-- Classical expansion of Bernoulli numbers in terms of Stirling numbers of the second kind:
$B_n = \sum_{k=0}^{n} S(n, k) \frac{(-1)^k k!}{k + 1}$ for every $n \in \mathbb{N}$
(with $B_1 = -1/2$). -/
theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    _root_.bernoulli n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℚ) * ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) := by
  rw [_root_.bernoulli, ← Bernoulli.polyBernoulli_one_left n, Bernoulli.polyBernoulli_def 1 n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ k := by
    rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]
    norm_num
  rw [pow_one]
  calc
    (-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n - k) * (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) /
        (k + 1 : ℚ))
      = (Nat.stirlingSecond n k : ℚ) *
          (((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k)) * (k.factorial : ℚ) / (k + 1 : ℚ)) := by ring
    _ = (Nat.stirlingSecond n k : ℚ) * ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) := by
        rw [hpow]

/-! ### Scaled falling-factorial expansion -/

private lemma descPochhammer_eq_prod_range (R : Type*) [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ j ∈ Finset.range n, ((X : R[X]) - C (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ih, C_eq_natCast]

private lemma prod_X_sub_two_mul_rat (n : ℕ) :
    ∏ j ∈ Finset.range n, ((X : ℚ[X]) - C (2 * (j : ℚ))) =
      ∑ k ∈ Finset.range (n + 1),
        C ((2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ)) * (X : ℚ[X]) ^ k := by
  have hfactor :
      ∏ j ∈ Finset.range n, ((X : ℚ[X]) - C (2 * (j : ℚ))) =
        C ((2 : ℚ) ^ n) * (descPochhammer ℚ n).comp (C (2⁻¹ : ℚ) * X) := by
    have h2 : C ((2 : ℚ) ^ n) = ∏ _j ∈ Finset.range n, C (2 : ℚ) := by simp
    rw [descPochhammer_eq_prod_range ℚ n, Polynomial.prod_comp, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ two_ne_zero, map_one, one_mul, ← map_mul]
  rw [hfactor, descPochhammer_eq_sum_C_signedStirlingFirst ℚ n, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow]
  have hpow : (2 : ℚ) ^ n * (2⁻¹ : ℚ) ^ k = (2 : ℚ) ^ (n - k) := by
    conv_lhs => rw [← Nat.sub_add_cancel hkn]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  calc
    C ((2 : ℚ) ^ n) * (C (Nat.signedStirlingFirst n k : ℚ) * (C ((2⁻¹ : ℚ) ^ k) * X ^ k))
      = C ((2 : ℚ) ^ n * (2⁻¹ : ℚ) ^ k * (Nat.signedStirlingFirst n k : ℚ)) * X ^ k := by
        simp only [map_mul]
        ring
    _ = C ((2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ)) * X ^ k := by rw [hpow]

private lemma prod_X_sub_two_mul_int (n : ℕ) :
    ∏ j ∈ Finset.range n, ((X : ℤ[X]) - C (2 * (j : ℤ))) =
      ∑ k ∈ Finset.range (n + 1),
        C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k) * (X : ℤ[X]) ^ k := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hlhs :
      (∏ j ∈ Finset.range n, ((X : ℤ[X]) - C (2 * (j : ℤ)))).map (Int.castRingHom ℚ) =
        ∏ j ∈ Finset.range n, ((X : ℚ[X]) - C (2 * (j : ℚ))) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
          C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k) * (X : ℤ[X]) ^ k).map
          (Int.castRingHom ℚ) =
        ∑ k ∈ Finset.range (n + 1),
          C ((2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ)) * (X : ℚ[X]) ^ k := by
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp
  rw [hlhs, hrhs]
  exact prod_X_sub_two_mul_rat n

/-- Polynomial form of the scaled falling-factorial expansion over an arbitrary commutative ring
`R`: $\prod_{j=0}^{n-1} (X - 2j) = \sum_{k=0}^{n} 2^{n - k} s(n, k) X^k$. -/
theorem prod_X_sub_two_mul_eq_sum_signedStirlingFirst (R : Type*) [CommRing R] (n : ℕ) :
    ∏ j ∈ Finset.range n, ((X : R[X]) - C (2 * (j : R))) =
      ∑ k ∈ Finset.range (n + 1),
        C ((2 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R)) * (X : R[X]) ^ k := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (prod_X_sub_two_mul_int n)
  rw [Polynomial.map_prod, Polynomial.map_sum] at h
  have hlhs :
      (∏ j ∈ Finset.range n, (((X : ℤ[X]) - C (2 * (j : ℤ))).map (Int.castRingHom R))) =
        ∏ j ∈ Finset.range n, ((X : R[X]) - C (2 * (j : R))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
          (C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k) * (X : ℤ[X]) ^ k).map
            (Int.castRingHom R)) =
        ∑ k ∈ Finset.range (n + 1),
          C ((2 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R)) * (X : R[X]) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp
  rw [hlhs, hrhs] at h
  exact h

/-- Scaled falling-factorial expansion over any commutative ring `R`: for every $n \in \mathbb{N}$
and $t \in R$, $\prod_{j=0}^{n-1} (t - 2j) = \sum_{k=0}^{n} 2^{n - k} s(n, k) t^k$. -/
theorem prod_sub_two_mul_eq_sum_signedStirlingFirst {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    ∏ j ∈ Finset.range n, (t - 2 * (j : R)) =
      ∑ k ∈ Finset.range (n + 1),
        (2 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R) * t ^ k := by
  have h := congrArg (Polynomial.eval t) (prod_X_sub_two_mul_eq_sum_signedStirlingFirst R n)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h

/-! ### Applying the operational identity to power functions $x^t$ -/

/-- Iterated derivative of the real power function $y \mapsto y^t$ at $x > 0$:
$D^k (y \mapsto y^t)(x) = (t)_k \, x^{t - k}$. -/
theorem iteratedDeriv_rpow_const (k : ℕ) {t x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun y : ℝ ↦ y ^ t) x = (descPochhammer ℝ k).eval t * x ^ (t - (k : ℝ)) := by
  induction k generalizing t x with
  | zero => simp
  | succ k ih =>
    have hpos : ∀ᶠ y in nhds x, (0 : ℝ) < y := isOpen_Ioi.mem_nhds hx
    have hderiv : deriv (fun y : ℝ ↦ y ^ t) =ᶠ[nhds x] fun y : ℝ ↦ t * y ^ (t - 1) := by
      filter_upwards [hpos] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      ih hx, descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have hexp : t - 1 - (k : ℝ) = t - ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, mul_assoc]

/-- Action of the iterated operator $(x^{-1} D)^n$ on the real power function $y \mapsto y^t$ at
$x > 0$: $((x^{-1} D)^n (y \mapsto y^t))(x) = \bigl(\prod_{j=0}^{n-1} (t - 2j)\bigr) x^{t - 2n}$. -/
theorem iter_invMulDeriv_rpow_const (n : ℕ) {t x : ℝ} (hx : 0 < x) :
    (fun g y ↦ y⁻¹ * deriv g y)^[n] (fun y : ℝ ↦ y ^ t) x =
      (∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) * x ^ (t - 2 * (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hpos : ∀ᶠ y in nhds x, (0 : ℝ) < y := isOpen_Ioi.mem_nhds hx
    have hev : (fun g y ↦ y⁻¹ * deriv g y)^[n] (fun y : ℝ ↦ y ^ t) =ᶠ[nhds x]
        fun y : ℝ ↦ (∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) * y ^ (t - 2 * (n : ℝ)) := by
      filter_upwards [hpos] with y hy
      exact ih hy
    have hd : HasDerivAt
        (fun y : ℝ ↦ (∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) * y ^ (t - 2 * (n : ℝ)))
        ((∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) *
          ((t - 2 * (n : ℝ)) * x ^ (t - 2 * (n : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
    rw [Function.iterate_succ_apply', hev.deriv_eq, hd.deriv, Finset.prod_range_succ]
    have hpow : x⁻¹ * x ^ (t - 2 * (n : ℝ) - 1) = x ^ (t - 2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    calc
      x⁻¹ * ((∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) *
          ((t - 2 * (n : ℝ)) * x ^ (t - 2 * (n : ℝ) - 1)))
        = (∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) * (t - 2 * (n : ℝ)) *
            (x⁻¹ * x ^ (t - 2 * (n : ℝ) - 1)) := by ring
      _ = (∏ j ∈ Finset.range n, (t - 2 * (j : ℝ))) * (t - 2 * (n : ℝ)) *
            x ^ (t - 2 * ((n + 1 : ℕ) : ℝ)) := by rw [hpow]

/-- Real-variable falling-factorial expansion obtained by applying the differential operational
identity $(x^{-1} D)^n = \sum_{k=0}^{n} b(n, k) x^{k - 2n} D^k$ to $x^t$ at $x = 1$:
$\prod_{j=0}^{n-1} (t - 2j) = \sum_{k=0}^{n} b(n, k) (t)_k$ for all $n \in \mathbb{N}$ and
$t \in \mathbb{R}$. -/
theorem prod_sub_two_mul_eq_sum_signedBesselFirst_real (n : ℕ) (t : ℝ) :
    ∏ j ∈ Finset.range n, (t - 2 * (j : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.signedBesselFirst n k : ℝ) * (descPochhammer ℝ k).eval t := by
  have hcd : ContDiffAt ℝ (n : ℕ) (fun y : ℝ ↦ y ^ t) 1 :=
    contDiffAt_id.rpow contDiffAt_const one_ne_zero
  have hop := BesselNumber.iter_invMulDeriv_eq_sum_signedBesselFirst_scalar one_ne_zero n hcd
  rw [iter_invMulDeriv_rpow_const n zero_lt_one, Real.one_rpow, mul_one] at hop
  rw [hop]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_rpow_const k zero_lt_one, one_zpow, Real.one_rpow, mul_one, mul_one]

private lemma prod_X_sub_two_mul_eq_sum_signedBesselFirst_int (n : ℕ) :
    ∏ j ∈ Finset.range n, ((X : ℤ[X]) - C (2 * (j : ℤ))) =
      ∑ k ∈ Finset.range (n + 1),
        C (Nat.signedBesselFirst n k) * descPochhammer ℤ k := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  have hlhs :
      (∏ j ∈ Finset.range n, ((X : ℤ[X]) - C (2 * (j : ℤ)))).map (Int.castRingHom ℝ) =
        ∏ j ∈ Finset.range n, ((X : ℝ[X]) - C (2 * (j : ℝ))) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
          C (Nat.signedBesselFirst n k) * descPochhammer ℤ k).map (Int.castRingHom ℝ) =
        ∑ k ∈ Finset.range (n + 1),
          C (Nat.signedBesselFirst n k : ℝ) * descPochhammer ℝ k := by
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map]
    simp
  rw [hlhs, hrhs]
  apply Polynomial.funext
  intro t
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using
    prod_sub_two_mul_eq_sum_signedBesselFirst_real n t

/-- Polynomial falling-factorial expansion over any commutative ring `R`:
$\prod_{j=0}^{n-1} (X - 2j) = \sum_{k=0}^{n} b(n, k) (X)_k$. -/
theorem prod_X_sub_two_mul_eq_sum_signedBesselFirst (R : Type*) [CommRing R] (n : ℕ) :
    ∏ j ∈ Finset.range n, ((X : R[X]) - C (2 * (j : R))) =
      ∑ k ∈ Finset.range (n + 1),
        C (Nat.signedBesselFirst n k : R) * descPochhammer R k := by
  have h := congrArg (Polynomial.map (Int.castRingHom R))
    (prod_X_sub_two_mul_eq_sum_signedBesselFirst_int n)
  rw [Polynomial.map_prod, Polynomial.map_sum] at h
  have hlhs :
      (∏ j ∈ Finset.range n, (((X : ℤ[X]) - C (2 * (j : ℤ))).map (Int.castRingHom R))) =
        ∏ j ∈ Finset.range n, ((X : R[X]) - C (2 * (j : R))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
          (C (Nat.signedBesselFirst n k) * descPochhammer ℤ k).map (Int.castRingHom R)) =
        ∑ k ∈ Finset.range (n + 1),
          C (Nat.signedBesselFirst n k : R) * descPochhammer R k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map]
    simp
  rw [hlhs, hrhs] at h
  exact h

/-- Pointwise falling-factorial expansion over any commutative ring `R`:
$\prod_{j=0}^{n-1} (t - 2j) = \sum_{k=0}^{n} b(n, k) (t)_k$. -/
theorem prod_sub_two_mul_eq_sum_signedBesselFirst {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    ∏ j ∈ Finset.range n, (t - 2 * (j : R)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.signedBesselFirst n k : R) * (descPochhammer R k).eval t := by
  have h := congrArg (Polynomial.eval t) (prod_X_sub_two_mul_eq_sum_signedBesselFirst R n)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h

/-! ### Equating the monomial and falling-factorial expansions -/

/-- Polynomial identity equating the scaled Stirling-first monomial expansion and the signed
Bessel-first falling-factorial expansion over any commutative ring `R`:
$\sum_{k=0}^{n} 2^{n - k} s(n, k) X^k = \sum_{k=0}^{n} b(n, k) (X)_k$. -/
theorem sum_two_pow_signedStirlingFirst_X_pow_eq_sum_signedBesselFirst
    (R : Type*) [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        C ((2 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R)) * (X : R[X]) ^ k =
      ∑ k ∈ Finset.range (n + 1),
        C (Nat.signedBesselFirst n k : R) * descPochhammer R k :=
  (prod_X_sub_two_mul_eq_sum_signedStirlingFirst R n).symm.trans
    (prod_X_sub_two_mul_eq_sum_signedBesselFirst R n)

/-- Pointwise identity equating the monomial and falling-factorial expansions over any commutative
ring `R`: $\sum_{k=0}^{n} 2^{n - k} s(n, k) t^k = \sum_{k=0}^{n} b(n, k) (t)_k$. -/
theorem sum_two_pow_signedStirlingFirst_pow_eq_sum_signedBesselFirst
    {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : R) ^ (n - k) * (Nat.signedStirlingFirst n k : R) * t ^ k =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.signedBesselFirst n k : R) * (descPochhammer R k).eval t :=
  (prod_sub_two_mul_eq_sum_signedStirlingFirst n t).symm.trans
    (prod_sub_two_mul_eq_sum_signedBesselFirst n t)

end Papers.arxiv_2505_22819

end
