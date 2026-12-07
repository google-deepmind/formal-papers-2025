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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2505_22819.PolynomialExpansions

import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Main Identity and Stirling--Bessel Convolution Corollary

This module completes the formalization of Section 3 of Abdelhay Benmoussa,
*A New Identity Linking Bernoulli Numbers, Stirling Numbers of the First Kind, and Bessel Numbers
of the First Kind* (`arXiv:2505.22819v5`).

## Main declarations

- `Papers.arxiv_2505_22819.faulhaberPoly`, `Papers.arxiv_2505_22819.faulhaberPoly_def`,
  `Papers.arxiv_2505_22819.eval_faulhaberPoly_natCast`,
  `Papers.arxiv_2505_22819.coeff_one_faulhaberPoly`: the Faulhaber summation polynomial
  $\frac{1}{k+1} \sum_{j=0}^{k} \binom{k+1}{j} B_j X^{k+1-j} \in \mathbb{Q}[X]$ and its $X^1$
  coefficient $B_k$.
- `Papers.arxiv_2505_22819.descPochhammer_eval_add_one_sub`,
  `Papers.arxiv_2505_22819.sum_range_descPochhammer_eval`,
  `Papers.arxiv_2505_22819.coeff_one_inv_mul_descPochhammer_succ`: discrete forward-difference
  telescoping $\Delta (t)_{k+1} = (k + 1)(t)_k$, summation
  $\sum_{t=0}^{m-1} (t)_k = \frac{(m)_{k+1}}{k + 1}$, and the $X^1$ coefficient
  $\frac{(-1)^k k!}{k + 1}$.
- `Papers.arxiv_2505_22819.sum_two_pow_signedStirlingFirst_faulhaberPoly_eq_sum_signedBesselFirst`
  and `Papers.arxiv_2505_22819.sum_two_pow_signedStirlingFirst_bernoulli`: the main identity
  $\sum_{k=0}^{n} 2^{n - k} s(n, k) B_k = \sum_{k=0}^{n} b(n, k) \frac{(-1)^k k!}{k + 1}$ for all
  $n \in \mathbb{N}$, together with concrete evaluations at $n = 0, 1, 2, 3$.
- `Papers.arxiv_2505_22819.sum_two_pow_signedStirlingFirst_stirlingSecond`: the Stirling--Bessel
  convolution identity $\sum_{k=i}^{n} 2^{n - k} s(n, k) S(k, i) = b(n, i)$, proved via linear
  independence of the falling-factorial polynomial basis $\{(X)_i\}$.
- `Papers.arxiv_2505_22819.sum_bernoulli_weight_mul_stirling_conv`,
  `Papers.arxiv_2505_22819.not_linearIndependent_bernoulli_weights`,
  `Papers.arxiv_2505_22819.exists_distinct_int_sequences_same_bernoulli_weight_sum`:
  the intermediate double-sum identity in the proof of the corollary and counterexamples showing
  that the rational weights $\frac{(-1)^i i!}{i + 1}$ are not linearly independent over
  $\mathbb{Q}$ or $\mathbb{Z}$ for $n \ge 1$.

## Source correspondence

Source file: `bernoulli-bessel-stirling.tex` (`arXiv:2505.22819v5`):

- Proof of Theorem 2, summation, Faulhaber, telescoping, and $m^1$ coefficient steps:
  `faulhaberPoly`, `eval_faulhaberPoly_natCast`, `coeff_one_faulhaberPoly`,
  `descPochhammer_eval_add_one_sub`, `sum_range_descPochhammer_eval`,
  `coeff_one_inv_mul_descPochhammer_succ`, and
  `sum_two_pow_signedStirlingFirst_faulhaberPoly_eq_sum_signedBesselFirst`.
- Theorem 2 (Equations (2), (7)):
  `sum_two_pow_signedStirlingFirst_bernoulli` (and small-$n$ evaluations
  `sum_two_pow_signedStirlingFirst_bernoulli_zero` through
  `sum_two_pow_signedStirlingFirst_bernoulli_three`).
- Corollary 3 (Equation (9)): `sum_two_pow_signedStirlingFirst_stirlingSecond`.
- Proof of Corollary 3 intermediate identity and proof-step counterexamples:
  `sum_bernoulli_weight_mul_stirling_conv`, `not_linearIndependent_bernoulli_weights`,
  `exists_distinct_int_sequences_same_bernoulli_weight_sum`.

## Formalization notes

In `arXiv:2505.22819v5` (`bernoulli-bessel-stirling.tex`, line 224), the proof of Corollary 3
deduces termwise equality of coefficients from the scalar rational equality
`sum_bernoulli_weight_mul_stirling_conv` by claiming that the rational weights
$\frac{(-1)^i i!}{i + 1}$ are independent. That inference step is invalid for $n \ge 1$
(`not_linearIndependent_bernoulli_weights`,
`exists_distinct_int_sequences_same_bernoulli_weight_sum`). The statement of Corollary 3
itself is true and is proved here directly from the polynomial identity (8) via linear
independence of the falling-factorial polynomials $(X)_i$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22819

open Finset PaperLib Polynomial

/-! ### Faulhaber polynomial and falling-factorial telescoping -/

/-- The Faulhaber summation polynomial
$\frac{1}{k + 1} \sum_{j=0}^{k} \binom{k + 1}{j} B_j X^{k + 1 - j} \in \mathbb{Q}[X]$,
whose evaluation at $m \in \mathbb{N}$ equals $\sum_{t=0}^{m-1} t^k$. -/
noncomputable def faulhaberPoly (k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    C (_root_.bernoulli j * ((k + 1).choose j : ℚ) / (k + 1 : ℚ)) * (X : ℚ[X]) ^ (k + 1 - j)

/-- Definitional unfolding lemma for `faulhaberPoly`. -/
theorem faulhaberPoly_def (k : ℕ) :
    faulhaberPoly k =
      ∑ j ∈ Finset.range (k + 1),
        C (_root_.bernoulli j * ((k + 1).choose j : ℚ) / (k + 1 : ℚ)) * (X : ℚ[X]) ^ (k + 1 - j) :=
  rfl

/-- Evaluation of the Faulhaber polynomial at a natural number $m$ recovers the power sum
$\sum_{t=0}^{m-1} t^k$. -/
theorem eval_faulhaberPoly_natCast (m k : ℕ) :
    (faulhaberPoly k).eval (m : ℚ) = ∑ t ∈ Finset.range m, (t : ℚ) ^ k := by
  rw [sum_range_pow m k, faulhaberPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_mul_eq_mul_div]

/-- The linear coefficient (coefficient of $X^1$) of the Faulhaber polynomial `faulhaberPoly k`
is exactly the Bernoulli number $B_k$. -/
@[simp]
theorem coeff_one_faulhaberPoly (k : ℕ) : (faulhaberPoly k).coeff 1 = _root_.bernoulli k := by
  rw [faulhaberPoly_def, finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (C (_root_.bernoulli j * ((k + 1).choose j : ℚ) / (k + 1 : ℚ)) *
          (X : ℚ[X]) ^ (k + 1 - j)).coeff 1 =
        if j = k then _root_.bernoulli k else 0 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_C_mul, coeff_X_pow]
    have hiff : k + 1 - j = 1 ↔ j = k := by omega
    by_cases h : j = k
    · subst h
      have hj1 : (j + 1 : ℚ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel_left, ↓reduceIte, mul_one, Nat.choose_succ_self_right,
        Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel_right₀ (_root_.bernoulli j) hj1
    · have hne : 1 ≠ k + 1 - j := by omega
      simp [hne, h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Discrete forward-difference identity for falling factorials over any commutative ring `R`:
$\Delta (t)_{k + 1} = (t + 1)_{k + 1} - (t)_{k + 1} = (k + 1) (t)_k$. -/
theorem descPochhammer_eval_add_one_sub {R : Type*} [CommRing R] (k : ℕ) (t : R) :
    (descPochhammer R (k + 1)).eval (t + 1) - (descPochhammer R (k + 1)).eval t =
      ((k + 1 : ℕ) : R) * (descPochhammer R k).eval t := by
  have h1 : (descPochhammer R (k + 1)).eval (t + 1) = (t + 1) * (descPochhammer R k).eval t := by
    rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, add_sub_cancel_right]
  rw [h1, descPochhammer_succ_eval]
  push_cast
  ring

/-- Telescoping summation identity for falling factorials:
$\sum_{t=0}^{m-1} (t)_k = \frac{(m)_{k + 1}}{k + 1}$ for all $m, k \in \mathbb{N}$. -/
theorem sum_range_descPochhammer_eval (m k : ℕ) :
    ∑ t ∈ Finset.range m, (descPochhammer ℚ k).eval (t : ℚ) =
      (descPochhammer ℚ (k + 1)).eval (m : ℚ) / (k + 1 : ℚ) := by
  have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hk1, mul_comm, Finset.mul_sum]
  have hstep :
      ∑ t ∈ Finset.range m, (k + 1 : ℚ) * (descPochhammer ℚ k).eval (t : ℚ) =
        ∑ t ∈ Finset.range m,
          ((descPochhammer ℚ (k + 1)).eval ((t + 1 : ℕ) : ℚ) -
            (descPochhammer ℚ (k + 1)).eval (t : ℚ)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h := descPochhammer_eval_add_one_sub (R := ℚ) k (t : ℚ)
    push_cast at h ⊢
    exact h.symm
  rw [hstep, Finset.sum_range_sub (fun t : ℕ ↦ (descPochhammer ℚ (k + 1)).eval (t : ℚ)) m,
    Nat.cast_zero, descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero k), sub_zero]

/-- The linear coefficient (coefficient of $X^1$) of $\frac{(X)_{k + 1}}{k + 1}$ in $\mathbb{Q}[X]$
is $\frac{(-1)^k k!}{k + 1}$. -/
theorem coeff_one_inv_mul_descPochhammer_succ (k : ℕ) :
    (C ((k + 1 : ℚ)⁻¹) * descPochhammer ℚ (k + 1)).coeff 1 =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ) := by
  rw [coeff_C_mul, coeff_descPochhammer, Nat.signedStirlingFirst_one_right]
  push_cast
  ring

/-! ### Main identity linking Bernoulli, Stirling, and Bessel numbers -/

private lemma poly_eq_of_eval_natCast {p q : ℚ[X]}
    (h : ∀ m : ℕ, p.eval (m : ℚ) = q.eval (m : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨x, ⟨m, rfl⟩, hxnot⟩ := hinf.exists_notMem_finset (p - q).roots.toFinset
  have hroot : (p - q).IsRoot (m : ℚ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, h m, sub_self]
  exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr hroot))

/-- Polynomial summation identity in $\mathbb{Q}[X]$ obtained by summing the monomial and
falling-factorial expansions over $t = 0, \dots, m - 1$:
$\sum_{k=0}^{n} 2^{n - k} s(n, k) F_k(X) = \sum_{k=0}^{n} \frac{b(n, k)}{k + 1} (X)_{k + 1}$,
where $F_k$ is the Faulhaber polynomial `faulhaberPoly k`. -/
theorem sum_two_pow_signedStirlingFirst_faulhaberPoly_eq_sum_signedBesselFirst (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        C ((2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ)) * faulhaberPoly k =
      ∑ k ∈ Finset.range (n + 1),
        C ((Nat.signedBesselFirst n k : ℚ) * (k + 1 : ℚ)⁻¹) * descPochhammer ℚ (k + 1) := by
  apply poly_eq_of_eval_natCast
  intro m
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_faulhaberPoly_natCast]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
          ∑ t ∈ Finset.range m, (t : ℚ) ^ k
      = ∑ t ∈ Finset.range m,
          ∑ k ∈ Finset.range (n + 1),
            (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) * (t : ℚ) ^ k := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ t ∈ Finset.range m,
          ∑ k ∈ Finset.range (n + 1),
            (Nat.signedBesselFirst n k : ℚ) * (descPochhammer ℚ k).eval (t : ℚ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          exact sum_two_pow_signedStirlingFirst_pow_eq_sum_signedBesselFirst n (t : ℚ)
    _ = ∑ k ∈ Finset.range (n + 1),
          (Nat.signedBesselFirst n k : ℚ) *
            ∑ t ∈ Finset.range m, (descPochhammer ℚ k).eval (t : ℚ) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (n + 1),
          (Nat.signedBesselFirst n k : ℚ) * (k + 1 : ℚ)⁻¹ *
            (descPochhammer ℚ (k + 1)).eval (m : ℚ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_range_descPochhammer_eval m k]
          ring

/-- Main identity linking Bernoulli numbers, signed Stirling numbers of the first kind, and signed
Bessel numbers of the first kind: for every $n \in \mathbb{N}$,
$\sum_{k=0}^{n} 2^{n - k} s(n, k) B_k = \sum_{k=0}^{n} b(n, k) \frac{(-1)^k k!}{k + 1}$. -/
theorem sum_two_pow_signedStirlingFirst_bernoulli (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) * _root_.bernoulli k =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.signedBesselFirst n k : ℚ) *
          ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ)) := by
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff 1)
    (sum_two_pow_signedStirlingFirst_faulhaberPoly_eq_sum_signedBesselFirst n)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_faulhaberPoly] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := coeff_one_inv_mul_descPochhammer_succ k
  rw [coeff_C_mul] at h1
  rw [mul_assoc, h1]

/-- Concrete check of the main identity at $n = 0$: both sides equal $1$. -/
theorem sum_two_pow_signedStirlingFirst_bernoulli_zero :
    (∑ k ∈ Finset.range 1,
        (2 : ℚ) ^ (0 - k) * (Nat.signedStirlingFirst 0 k : ℚ) * _root_.bernoulli k) = 1 ∧
      (∑ k ∈ Finset.range 1,
        (Nat.signedBesselFirst 0 k : ℚ) *
          ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ))) = 1 := by
  constructor <;> simp

/-- Concrete check of the main identity at $n = 1$: both sides equal $-1/2$. -/
theorem sum_two_pow_signedStirlingFirst_bernoulli_one :
    (∑ k ∈ Finset.range 2,
        (2 : ℚ) ^ (1 - k) * (Nat.signedStirlingFirst 1 k : ℚ) * _root_.bernoulli k) = -1 / 2 ∧
      (∑ k ∈ Finset.range 2,
        (Nat.signedBesselFirst 1 k : ℚ) *
          ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ))) = -1 / 2 := by
  constructor
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ]
    norm_num

/-- Concrete check of the main identity at $n = 2$: both sides equal $7/6$. -/
theorem sum_two_pow_signedStirlingFirst_bernoulli_two :
    (∑ k ∈ Finset.range 3,
        (2 : ℚ) ^ (2 - k) * (Nat.signedStirlingFirst 2 k : ℚ) * _root_.bernoulli k) = 7 / 6 ∧
      (∑ k ∈ Finset.range 3,
        (Nat.signedBesselFirst 2 k : ℚ) *
          ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ))) = 7 / 6 := by
  have hs21 : Nat.signedStirlingFirst 2 1 = -1 := by
    simpa using Nat.signedStirlingFirst_one_right 1
  have hb21 : Nat.signedBesselFirst 2 1 = -1 := by
    simpa [Nat.doubleFactorial] using Nat.signedBesselFirst_succ_one 1
  constructor
  · simp [Finset.sum_range_succ, hs21]
    norm_num
  · simp [Finset.sum_range_succ, hb21]
    norm_num

/-- Concrete check of the main identity at $n = 3$: both sides equal $-5$. -/
theorem sum_two_pow_signedStirlingFirst_bernoulli_three :
    (∑ k ∈ Finset.range 4,
        (2 : ℚ) ^ (3 - k) * (Nat.signedStirlingFirst 3 k : ℚ) * _root_.bernoulli k) = -5 ∧
      (∑ k ∈ Finset.range 4,
        (Nat.signedBesselFirst 3 k : ℚ) *
          ((-1 : ℚ) ^ k * (k.factorial : ℚ) / (k + 1 : ℚ))) = -5 := by
  have hs21 : Nat.signedStirlingFirst 2 1 = -1 := by
    simpa using Nat.signedStirlingFirst_one_right 1
  have hs31 : Nat.signedStirlingFirst 3 1 = 2 := by
    simpa [Nat.factorial] using Nat.signedStirlingFirst_one_right 2
  have hs32 : Nat.signedStirlingFirst 3 2 = -3 := by
    rw [Nat.signedStirlingFirst_succ_succ 2 1, hs21, Nat.signedStirlingFirst_self]
    norm_num
  have hb21 : Nat.signedBesselFirst 2 1 = -1 := by
    simpa [Nat.doubleFactorial] using Nat.signedBesselFirst_succ_one 1
  have hb31 : Nat.signedBesselFirst 3 1 = 3 := by
    simpa [Nat.doubleFactorial] using Nat.signedBesselFirst_succ_one 2
  have hb32 : Nat.signedBesselFirst 3 2 = -3 := by
    rw [Nat.signedBesselFirst_succ_succ 2 1, hb21, Nat.signedBesselFirst_self]
    norm_num
  have hB3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  constructor
  · simp [Finset.sum_range_succ, hs31, hs32, hB3]
    norm_num
  · simp [Finset.sum_range_succ, hb31, hb32]
    norm_num

/-! ### Stirling--Bessel convolution corollary -/

private lemma eq_of_sum_C_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, C (a j) * descPochhammer ℤ j =
        ∑ j ∈ Finset.range N, C (b j) * descPochhammer ℤ j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
      have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
      simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
        coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_id, mul_one] at hcoeff
      have hlow : ∀ c : ℕ → ℤ,
          ∑ j ∈ Finset.range N, c j * Nat.signedStirlingFirst j N = 0 := by
        intro c
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero]
      rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
        exact eq_of_sum_C_descPochhammer_eq N a b (add_right_cancel h) m hlt
      · exact hcoeff

/-- Stirling--Bessel convolution identity: for all $n, i \in \mathbb{N}$ (in particular for
$0 \le i \le n$), $\sum_{k=i}^{n} 2^{n - k} s(n, k) S(k, i) = b(n, i)$. Proved directly from
the polynomial identity $\sum_{k=0}^{n} 2^{n - k} s(n, k) X^k = \sum_{j=0}^{n} b(n, j) (X)_j$
and linear independence of the falling-factorial polynomial basis $\{(X)_j\}$. -/
theorem sum_two_pow_signedStirlingFirst_stirlingSecond (n i : ℕ) :
    ∑ k ∈ Finset.Icc i n,
        (2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k * (Nat.stirlingSecond k i : ℤ) =
      Nat.signedBesselFirst n i := by
  by_cases hin : i ≤ n
  · have hpoly :
        ∑ j ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.Icc j n,
              (2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k *
                (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j =
          ∑ j ∈ Finset.range (n + 1),
            C (Nat.signedBesselFirst n j) * descPochhammer ℤ j := by
      have hbase :
          ∑ k ∈ Finset.range (n + 1),
              C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k) * (X : ℤ[X]) ^ k =
            ∑ j ∈ Finset.range (n + 1),
              C (Nat.signedBesselFirst n j) * descPochhammer ℤ j := by
        simpa using sum_two_pow_signedStirlingFirst_X_pow_eq_sum_signedBesselFirst ℤ n
      rw [← hbase]
      calc
        ∑ j ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.Icc j n,
              (2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k *
                (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j
          = ∑ j ∈ Finset.range (n + 1),
              ∑ k ∈ Finset.range (n + 1),
                C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k *
                  (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hk_not ↦ ?_)
              · rw [Finset.mem_Icc] at hk
                exact Finset.mem_range.mpr (by omega)
              · rw [Finset.mem_range] at hk
                rw [Finset.mem_Icc, not_and_or] at hk_not
                have hkj : k < j := by omega
                rw [Nat.stirlingSecond_eq_zero_of_lt hkj]
                simp
        _ = ∑ k ∈ Finset.range (n + 1),
              ∑ j ∈ Finset.range (n + 1),
                C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k *
                  (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j := Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k) * (X : ℤ[X]) ^ k := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [X_pow_eq_sum_stirlingSecond_descPochhammer ℤ k, Finset.mul_sum]
              have hsub :
                  ∑ j ∈ Finset.range (k + 1),
                      C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k *
                        (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j =
                    ∑ j ∈ Finset.range (n + 1),
                      C ((2 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k *
                        (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j := by
                refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_
                rw [Finset.mem_range] at hj_not
                rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : k < j)]
                simp
              rw [← hsub]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]
    exact eq_of_sum_C_descPochhammer_eq (n + 1) _ _ hpoly i (Nat.lt_succ_of_le hin)
  · have hni : n < i := not_le.mp hin
    rw [Finset.Icc_eq_empty_of_lt hni, Finset.sum_empty, Nat.signedBesselFirst_eq_zero_of_lt hni]

/-! ### Intermediate double-sum identity and proof-step counterexamples -/

/-- Valid intermediate double-sum identity obtained by substituting the classical
Stirling--Bernoulli expansion into the main identity and interchanging summation order:
$\sum_{i=0}^{n} \frac{(-1)^i i!}{i + 1} \sum_{k=i}^{n} 2^{n - k} s(n, k) S(k, i) =
\sum_{i=0}^{n} b(n, i) \frac{(-1)^i i!}{i + 1}$. -/
theorem sum_bernoulli_weight_mul_stirling_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) *
          (∑ k ∈ Finset.Icc i n,
            (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
              (Nat.stirlingSecond k i : ℚ)) =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.signedBesselFirst n i : ℚ) *
          ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) := by
  rw [← sum_two_pow_signedStirlingFirst_bernoulli n]
  calc
    ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) *
          (∑ k ∈ Finset.Icc i n,
            (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
              (Nat.stirlingSecond k i : ℚ))
      = ∑ i ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
              ((Nat.stirlingSecond k i : ℚ) *
                ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          have hsub :
              ∑ k ∈ Finset.Icc i n,
                  ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) *
                    ((2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
                      (Nat.stirlingSecond k i : ℚ)) =
                ∑ k ∈ Finset.range (n + 1),
                  ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) *
                    ((2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
                      (Nat.stirlingSecond k i : ℚ)) := by
            refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hk_not ↦ ?_)
            · rw [Finset.mem_Icc] at hk
              exact Finset.mem_range.mpr (by omega)
            · rw [Finset.mem_range] at hk
              rw [Finset.mem_Icc, not_and_or] at hk_not
              rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
              simp
          rw [hsub]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n + 1),
            (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) *
              ((Nat.stirlingSecond k i : ℚ) *
                ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ))) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (n + 1),
          (2 : ℚ) ^ (n - k) * (Nat.signedStirlingFirst n k : ℚ) * _root_.bernoulli k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [bernoulli_eq_sum_stirlingSecond k, Finset.mul_sum]
          symm
          refine Finset.sum_subset (Finset.range_mono (by
            have := Finset.mem_range.mp hk; omega)) fun i _ hi_not ↦ ?_
          rw [Finset.mem_range] at hi_not
          rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
          simp

/-- Counterexample to the scalar-independence inference in the proof of the corollary: for every
$n \ge 1$, the rational weights $i \mapsto \frac{(-1)^i i!}{i + 1}$ on $\{0, \dots, n\}$ are not
$\mathbb{Q}$-linearly independent (already $1 \cdot 1 + 2 \cdot (-\frac{1}{2}) = 0$). -/
theorem not_linearIndependent_bernoulli_weights {n : ℕ} (hn : 1 ≤ n) :
    ¬ LinearIndependent ℚ
        (fun i : Fin (n + 1) ↦
          (-1 : ℚ) ^ (i : ℕ) * ((i : ℕ).factorial : ℚ) / ((i : ℕ) + 1 : ℚ)) := by
  intro hli
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hzero :
      (1 : ℚ) • (((-1 : ℚ) ^ (i0 : ℕ) * ((i0 : ℕ).factorial : ℚ) / ((i0 : ℕ) + 1 : ℚ))) +
        (2 : ℚ) • (((-1 : ℚ) ^ (i1 : ℕ) * ((i1 : ℕ).factorial : ℚ) / ((i1 : ℕ) + 1 : ℚ))) = 0 := by
    simp [i0, i1]
    norm_num
  have hcomb :
      ∑ i ∈ ({i0, i1} : Finset (Fin (n + 1))),
        (if i = i0 then (1 : ℚ) else 2) •
          ((-1 : ℚ) ^ (i : ℕ) * ((i : ℕ).factorial : ℚ) / ((i : ℕ) + 1 : ℚ)) = 0 := by
    rw [Finset.sum_pair hne]
    simpa [hne.symm] using hzero
  have h0 := (linearIndependent_iff'.mp hli {i0, i1} (fun i ↦ if i = i0 then (1 : ℚ) else 2)
    hcomb) i0 (Finset.mem_insert_self i0 {i1})
  simp only [↓reduceIte] at h0
  exact one_ne_zero h0

/-- Explicit integer counterexample showing that even under the zero-column constraint
$a(0) = b(0) = 0$ satisfied by both sides of the corollary for $n \ge 1$, equality of the
$\frac{(-1)^i i!}{i + 1}$-weighted sums does not imply termwise equality of integer coefficients
for any $n \ge 2$ (witnessed by $4 \cdot (-\frac{1}{2}) + 3 \cdot \frac{2}{3} = 0$). -/
theorem exists_distinct_int_sequences_same_bernoulli_weight_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : ℕ → ℤ,
      a 0 = 0 ∧ b 0 = 0 ∧
      (∃ i, 1 ≤ i ∧ i ≤ n ∧ a i ≠ b i) ∧
      ∑ i ∈ Finset.range (n + 1),
          (a i : ℚ) * ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) =
        ∑ i ∈ Finset.range (n + 1),
          (b i : ℚ) * ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) := by
  let a : ℕ → ℤ := fun i ↦ if i = 1 then 4 else if i = 2 then 3 else 0
  let b : ℕ → ℤ := fun _ ↦ 0
  refine ⟨a, b, rfl, rfl, ⟨1, le_refl 1, by omega, by decide⟩, ?_⟩
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  have ha_sum :
      ∑ i ∈ Finset.range (n + 1),
          (a i : ℚ) * ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) =
        ∑ i ∈ ({1, 2} : Finset ℕ),
          (a i : ℚ) * ((-1 : ℚ) ^ i * (i.factorial : ℚ) / (i + 1 : ℚ)) := by
    symm
    refine Finset.sum_subset hsub fun i _ hi_not ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not
    simp [a, hi_not.1, hi_not.2]
  rw [ha_sum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [b, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  norm_num [a, Nat.factorial]

end Papers.arxiv_2505_22819

end
