module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhay Benmoussa, "Normal Ordering and
   Bessel Numbers with Integral Operators", arXiv:2511.09817, https://arxiv.org/abs/2511.09817v2.
   Original paper copyright (c) 2025-2026 Abdelhay Benmoussa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2511_09817.Defs

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normal Ordering of $(x I)^n$ for the Volterra Integral Operator

This module formalizes the analytic operator calculus and normal ordering identity for powers of
the coordinate-multiplied Volterra integral operator $(x I)^n$ from Sections 1, 2, and 4 of
Abdelhay Benmoussa, *Normal Ordering and Bessel Numbers with Integral Operators*
(`arXiv:2511.09817`), strictly inside `namespace Papers.arxiv_2511_09817` and building on the
shared operators `volterraIntegral`, `mulCoord`, `iteratedCoordSimplex`, `volterraEnd`, and
`mulXEnd` defined in `Papers.arxiv_2511_09817.Defs`.

Given a scalar field `𝕜` satisfying `[RCLike 𝕜]`, we evaluate the iterated coordinate simplex
integral over $t \le x_1 \le \cdots \le x_{n-1} \le x$, expand $(x + t)^{n-1}$ in powers of $2x$
and $x - t$, and combine with Cauchy's repeated integration formula to obtain the signed Bessel
normal-ordered expansion
$$(x I)^n = \sum_{k=0}^{n-1} (-1)^k a(n - 1, k)\, x^{n - k} I^{n + k}$$
for every $n \ge 1$ in `Module.End 𝕜 C(ℝ, 𝕜)`, together with the commutation relation
$I x - x I = -I^2$.

## Main declarations

- `iteratedCoordSimplex_eq`: closed-form evaluation $(x^2 - t^2)^m / (2^m m!)$ of the $m$-fold
  coordinate-weighted simplex integral `iteratedCoordSimplex m t x` over
  $t \le x_1 \le \cdots \le x_m \le x$.
- `coeff_besselPoly_eq_factorial_div`: factorial quotient formula
  $(n + k)! / (2^k k! (n - k)!)$ for the $k$-th coefficient of the $n$-th Krall–Frink Bessel
  polynomial over a characteristic-zero field.
- `add_pow_eq_sum_sub`: shifted binomial expansion of $(x + t)^m$ in powers of $2x$ and $x - t$.
- `mulXEnd_pow_apply`, `coe_volterraEnd_pow`, `coe_mulXEnd_mul_volterraEnd_pow`: iterated pointwise
  and coercion-level actions of `mulXEnd 𝕜 ^ m`, `volterraEnd 𝕜 ^ m`, and
  `(mulXEnd 𝕜 * volterraEnd 𝕜) ^ n` on `C(ℝ, 𝕜)`.
- `volterraEnd_pow_eq_cauchy`: Cauchy's formula for $n$-fold repeated Volterra integration.
- `mulXEnd_mul_volterraEnd_pow_eq_iteratedCoordSimplex`, `mulXEnd_mul_volterraEnd_pow_eq_kernel`,
  `mulXEnd_mul_volterraEnd_pow_eq_factored_kernel`: simplex, polynomial-kernel, and
  factored-kernel integral representations of `(((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f) x`.
- `mulXEnd_mul_volterraEnd_pow_apply`, `mulXEnd_mul_volterraEnd_pow`: normal ordering of $(x I)^n$
  pointwise on `C(ℝ, 𝕜)` and in `Module.End 𝕜 C(ℝ, 𝕜)` with signed Bessel number coefficients.
- `volterraEnd_mul_mulXEnd_sub`, `volterraEnd_mul_mulXEnd_ne`: fundamental commutation relation
  $I x - x I = -I^2$ and non-commutativity of `volterraEnd 𝕜` and `mulXEnd 𝕜`.

## Source correspondence

- `bnmssa3.tex`:
  - Section 1, Volterra operator display (line 66): `volterraIntegral`, `volterraEnd` (defined in
    `Defs.lean`).
  - Section 1, Bessel polynomial coefficient formula (line 70):
    `coeff_besselPoly_eq_factorial_div`.
  - Section 2, Theorem 2.1 (`\label{th}`, Eq. `\label{000}`, lines 79–84):
    `mulXEnd_mul_volterraEnd_pow`.
  - Section 2, iterated simplex integral and closed form (lines 88–97):
    `coe_mulXEnd_mul_volterraEnd_pow`, `iteratedCoordSimplex` (defined in `Defs.lean`),
    `iteratedCoordSimplex_eq`, `mulXEnd_mul_volterraEnd_pow_eq_iteratedCoordSimplex`.
  - Section 2, kernel and factored-kernel displays (lines 101–102):
    `mulXEnd_mul_volterraEnd_pow_eq_kernel`, `mulXEnd_mul_volterraEnd_pow_eq_factored_kernel`.
  - Section 2, shifted binomial expansion (line 106): `add_pow_eq_sum_sub`.
  - Section 2, Cauchy repeated integration formula (line 110): `volterraEnd_pow_eq_cauchy`.
  - Section 2, pointwise normal-ordered evaluation (line 114):
    `mulXEnd_mul_volterraEnd_pow_apply`.
  - Section 4, Volterra–coordinate commutator display (line 205):
    `volterraEnd_mul_mulXEnd_sub`, `volterraEnd_mul_mulXEnd_ne`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2511_09817

open PaperLib

public section

section SimplexAndCombinatorics

/-- Closed-form evaluation of the `m`-fold coordinate-weighted simplex integral: for all `m : ℕ`
and `t x : ℝ`, `iteratedCoordSimplex m t x = (x ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ))`. -/
theorem iteratedCoordSimplex_eq (m : ℕ) (t x : ℝ) :
    iteratedCoordSimplex m t x = (x ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedCoordSimplex_succ]
    have hcongr : (fun u : ℝ ↦ u * iteratedCoordSimplex m t u) =
        fun u : ℝ ↦ u * ((u ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ))) := by
      ext u
      rw [ih u]
    rw [hcongr]
    have hderiv (u : ℝ) :
        HasDerivAt
          (fun u : ℝ ↦ (u ^ 2 - t ^ 2) ^ (m + 1) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ)))
          (u * ((u ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ)))) u := by
      have hquad : HasDerivAt (fun u : ℝ ↦ u ^ 2 - t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).sub_const (t ^ 2)
      have hpow := (hquad.fun_pow (m + 1)).div_const (2 ^ (m + 1) * ((m + 1).factorial : ℝ))
      convert hpow using 1
      have hm1 : ((m + 1 : ℝ)) ≠ 0 := by positivity
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ u * ((u ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ))))
        MeasureTheory.volume t x :=
      (by fun_prop : Continuous _).intervalIntegrable t x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint,
      sub_self, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero]

/-- Over any characteristic-zero field `F`, for `k ≤ n` the `k`-th coefficient of the `n`-th
Krall–Frink Bessel polynomial equals `(n + k)! / (2 ^ k * k! * (n - k)!)`. -/
theorem coeff_besselPoly_eq_factorial_div {F : Type*} [Field F] [CharZero F] {n k : ℕ}
    (hk : k ≤ n) :
    (Polynomial.besselPoly F n).coeff k =
      ((n + k).factorial : F) / (2 ^ k * (k.factorial : F) * ((n - k).factorial : F)) := by
  rw [Polynomial.coeff_besselPoly]
  have hden : (2 ^ k * (k.factorial : F) * ((n - k).factorial : F)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (pow_ne_zero k two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  rw [eq_div_iff hden, mul_comm]
  have h := congr_arg (Nat.cast (R := F))
    (Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber hk)
  push_cast at h
  exact h

/-- Shifted binomial expansion of `(x + t) ^ m` in powers of `2 * x` and `x - t`. -/
theorem add_pow_eq_sum_sub (m : ℕ) (x t : ℝ) :
    (x + t) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (2 * x) ^ (m - k) * (x - t) ^ k := by
  have hsplit : x + t = -(x - t) + 2 * x := by ring
  rw [hsplit, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul (x - t), mul_pow]
  ring

end SimplexAndCombinatorics

section Operators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pointwise evaluation of the `m`-th power of `mulXEnd`. -/
@[simp, grind =]
theorem mulXEnd_pow_apply (m : ℕ) (f : C(ℝ, 𝕜)) (x : ℝ) :
    ((mulXEnd 𝕜 ^ m) f) x = (x : 𝕜) ^ m * f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mulXEnd_apply, ih, pow_succ', mul_assoc]

/-- Coercion of `(volterraEnd 𝕜 ^ m) f` agrees with the `m`-fold iterate of
`volterraIntegral`. -/
theorem coe_volterraEnd_pow (m : ℕ) (f : C(ℝ, 𝕜)) :
    ⇑((volterraEnd 𝕜 ^ m) f) = volterraIntegral^[m] ⇑f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, volterraEnd_def, ih, Function.iterate_succ_apply']

/-- Coercion of `((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f` agrees with the `n`-fold iterate of
`mulCoord ∘ volterraIntegral`. -/
theorem coe_mulXEnd_mul_volterraEnd_pow (n : ℕ) (f : C(ℝ, 𝕜)) :
    ⇑(((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f) =
      (mulCoord ∘ volterraIntegral)^[n] ⇑f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mulXEnd_def, volterraEnd_def, ih,
      Function.iterate_succ_apply', Function.comp_apply]

/-! ### Kernel differentiation and Cauchy repeated integration -/

private lemma integral_sub_pow_eq_sum {φ : ℝ → 𝕜} (hφ : Continuous φ) (k : ℕ) (f : C(ℝ, 𝕜))
    (y : ℝ) :
    (∫ t in (0 : ℝ)..y, (φ y - φ t) ^ k * f t) =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : 𝕜) * φ y ^ j) * ∫ t in (0 : ℝ)..y, (-φ t) ^ (k - j) * f t := by
  have hfun : (fun t : ℝ ↦ (φ y - φ t) ^ k * f t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : 𝕜) * φ y ^ j) * ((-φ t) ^ (k - j) * f t) := by
    ext t
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  · intro j _
    exact (((hφ.neg.pow (k - j)).mul f.continuous).const_mul _).intervalIntegrable 0 y

private lemma hasDerivAt_integral_sub_pow_succ {φ φ' : ℝ → 𝕜}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (m : ℕ) (f : C(ℝ, 𝕜)) (u : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, (φ y - φ t) ^ (m + 1) * f t)
      (((m + 1 : ℕ) : 𝕜) * φ' u * ∫ t in (0 : ℝ)..u, (φ u - φ t) ^ m * f t) u := by
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun z ↦ (hφ z).continuousAt
  have hg_cont (k : ℕ) : Continuous (fun t : ℝ ↦ (-φ t) ^ k * f t) :=
    (hφ_cont.neg.pow k).mul f.continuous
  have hexp : (fun y ↦ ∫ t in (0 : ℝ)..y, (φ y - φ t) ^ (m + 1) * f t) =
      ∑ j ∈ Finset.range (m + 2),
        fun y ↦ ((m + 1).choose j : 𝕜) * φ y ^ j *
          ∫ t in (0 : ℝ)..y, (-φ t) ^ (m + 1 - j) * f t := by
    ext y
    rw [Finset.sum_apply, integral_sub_pow_eq_sum hφ_cont (m + 1) f y]
  rw [hexp]
  have hterm (j : ℕ) :
      HasDerivAt
        (fun y ↦ ((m + 1).choose j : 𝕜) * φ y ^ j *
          ∫ t in (0 : ℝ)..y, (-φ t) ^ (m + 1 - j) * f t)
        ((((m + 1).choose j : 𝕜) * ((j : 𝕜) * φ u ^ (j - 1) * φ' u)) *
            (∫ t in (0 : ℝ)..u, (-φ t) ^ (m + 1 - j) * f t) +
          (((m + 1).choose j : 𝕜) * φ u ^ j) * ((-φ u) ^ (m + 1 - j) * f u)) u := by
    have hA : HasDerivAt (fun y ↦ ((m + 1).choose j : 𝕜) * φ y ^ j)
        (((m + 1).choose j : 𝕜) * ((j : 𝕜) * φ u ^ (j - 1) * φ' u)) u :=
      ((hφ u).fun_pow j).const_mul ((m + 1).choose j : 𝕜)
    have hB : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, (-φ t) ^ (m + 1 - j) * f t)
        ((-φ u) ^ (m + 1 - j) * f u) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont (m + 1 - j)).intervalIntegrable 0 u)
        (hg_cont (m + 1 - j)).aestronglyMeasurable.stronglyMeasurableAtFilter
        (hg_cont (m + 1 - j)).continuousAt
    exact hA.mul hB
  convert HasDerivAt.sum (fun j _ ↦ hterm j) using 1
  rw [Finset.sum_add_distrib]
  have hbound : ∑ x ∈ Finset.range (m + 2),
      (((m + 1).choose x : 𝕜) * φ u ^ x) * ((-φ u) ^ (m + 1 - x) * f u) = 0 := by
    have h0 : (φ u + -φ u) ^ (m + 1) * f u = 0 := by
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero m), zero_mul]
    rw [add_pow, Finset.sum_mul] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hbound, add_zero, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub]
  rw [integral_sub_pow_eq_sum hφ_cont m f u, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm
  have hchoose : ((m + 1).choose (k + 1) : 𝕜) * ((k + 1 : ℕ) : 𝕜) =
      ((m + 1 : ℕ) : 𝕜) * (m.choose k : 𝕜) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  calc
    (((m + 1).choose (k + 1) : 𝕜) * (((k + 1 : ℕ) : 𝕜) * φ u ^ k * φ' u)) *
        (∫ t in (0 : ℝ)..u, (-φ t) ^ (m - k) * f t)
      = (((m + 1).choose (k + 1) : 𝕜) * ((k + 1 : ℕ) : 𝕜)) *
          (φ' u * (φ u ^ k * ∫ t in (0 : ℝ)..u, (-φ t) ^ (m - k) * f t)) := by ring
    _ = (((m + 1 : ℕ) : 𝕜) * (m.choose k : 𝕜)) *
          (φ' u * (φ u ^ k * ∫ t in (0 : ℝ)..u, (-φ t) ^ (m - k) * f t)) := by rw [hchoose]
    _ = (((m + 1 : ℕ) : 𝕜) * φ' u) *
          (((m.choose k : 𝕜) * φ u ^ k) * ∫ t in (0 : ℝ)..u, (-φ t) ^ (m - k) * f t) := by
          ring

private lemma hasDerivAt_ofReal_rclike (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : 𝕜)) 1 u := by
  simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := u)

private lemma volterraEnd_pow_succ_eq_cauchy (m : ℕ) (f : C(ℝ, 𝕜)) (x : ℝ) :
    ((volterraEnd 𝕜 ^ (m + 1)) f) x =
      (1 / (m.factorial : 𝕜)) * ∫ t in (0 : ℝ)..x, ((x - t : ℝ) : 𝕜) ^ m * f t := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, volterraEnd_apply]
    have hcongr : (fun u : ℝ ↦ ((volterraEnd 𝕜 ^ (m + 1)) f) u) =
        fun u : ℝ ↦ (1 / (m.factorial : 𝕜)) * ∫ t in (0 : ℝ)..u, ((u - t : ℝ) : 𝕜) ^ m * f t := by
      ext u
      exact ih u
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ (1 / (m.factorial : 𝕜)) * ∫ t in (0 : ℝ)..u, ((u - t : ℝ) : 𝕜) ^ m * f t)
        MeasureTheory.volume 0 x := by
      rw [← hcongr]
      exact ((volterraEnd 𝕜 ^ (m + 1)) f).continuous.intervalIntegrable 0 x
    rw [hcongr]
    have hderiv (u : ℝ) :
        HasDerivAt
          (fun y : ℝ ↦ (1 / ((m + 1).factorial : 𝕜)) *
            ∫ t in (0 : ℝ)..y, ((y - t : ℝ) : 𝕜) ^ (m + 1) * f t)
          ((1 / (m.factorial : 𝕜)) * ∫ t in (0 : ℝ)..u, ((u - t : ℝ) : 𝕜) ^ m * f t) u := by
      simp_rw [RCLike.ofReal_sub]
      have hd := (hasDerivAt_integral_sub_pow_succ hasDerivAt_ofReal_rclike m f u).const_mul
        (1 / ((m + 1).factorial : 𝕜))
      convert hd using 1
      have hm1 : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint,
      intervalIntegral.integral_same, mul_zero, sub_zero]

/-- Cauchy's formula for repeated integration: for `1 ≤ n`, `f : C(ℝ, 𝕜)`, and `x : ℝ`,
`((volterraEnd 𝕜 ^ n) f) x = (1 / (n - 1)!) * ∫ t in (0 : ℝ)..x, (x - t) ^ (n - 1) * f t`. -/
theorem volterraEnd_pow_eq_cauchy {n : ℕ} (hn : 1 ≤ n) (f : C(ℝ, 𝕜)) (x : ℝ) :
    ((volterraEnd 𝕜 ^ n) f) x =
      (1 / ((n - 1).factorial : 𝕜)) * ∫ t in (0 : ℝ)..x, ((x - t : ℝ) : 𝕜) ^ (n - 1) * f t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using volterraEnd_pow_succ_eq_cauchy m f x

/-! ### Kernel representations and Bessel normal ordering of `(x I) ^ n` -/

private lemma mulXEnd_mul_volterraEnd_pow_succ_eq_kernel (m : ℕ) (f : C(ℝ, 𝕜)) (x : ℝ) :
    (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ (m + 1)) f) x =
      (x : 𝕜) * ∫ t in (0 : ℝ)..x,
        (((x ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ)) : ℝ) : 𝕜) * f t := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mulXEnd_apply, volterraEnd_apply]
    congr 1
    have hcongr : (fun u : ℝ ↦ (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ (m + 1)) f) u) =
        fun u : ℝ ↦ (u : 𝕜) * ∫ t in (0 : ℝ)..u,
          (((u ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ)) : ℝ) : 𝕜) * f t := by
      ext u
      exact ih u
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ (u : 𝕜) * ∫ t in (0 : ℝ)..u,
          (((u ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ)) : ℝ) : 𝕜) * f t)
        MeasureTheory.volume 0 x := by
      rw [← hcongr]
      exact (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ (m + 1)) f).continuous.intervalIntegrable 0 x
    rw [hcongr]
    have hpull (k : ℕ) (y : ℝ) :
        (∫ t in (0 : ℝ)..y, (((y ^ 2 - t ^ 2) ^ k / (2 ^ k * (k.factorial : ℝ)) : ℝ) : 𝕜) * f t) =
          (1 / (2 ^ k * (k.factorial : 𝕜))) *
            ∫ t in (0 : ℝ)..y, ((y : 𝕜) ^ 2 - (t : 𝕜) ^ 2) ^ k * f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      push_cast
      ring
    have hderiv (u : ℝ) :
        HasDerivAt
          (fun y : ℝ ↦ (1 / (2 ^ (m + 1) * ((m + 1).factorial : 𝕜))) *
            ∫ t in (0 : ℝ)..y, ((y : 𝕜) ^ 2 - (t : 𝕜) ^ 2) ^ (m + 1) * f t)
          ((u : 𝕜) * ∫ t in (0 : ℝ)..u,
            (((u ^ 2 - t ^ 2) ^ m / (2 ^ m * (m.factorial : ℝ)) : ℝ) : 𝕜) * f t) u := by
      have hsq : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ (y : 𝕜) ^ 2) (2 * (z : 𝕜)) z := fun z ↦ by
        simpa using (hasDerivAt_ofReal_rclike (𝕜 := 𝕜) z).fun_pow 2
      have hd := (hasDerivAt_integral_sub_pow_succ hsq m f u).const_mul
        (1 / (2 ^ (m + 1) * ((m + 1).factorial : 𝕜)))
      convert hd using 1
      rw [hpull m u, Nat.factorial_succ, pow_succ]
      have hm1 : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
      push_cast
      field_simp
      ring
    rw [hpull (m + 1) x,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint,
      intervalIntegral.integral_same, mul_zero, sub_zero]

/-- Representation of `((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f` for `1 ≤ n` via the
coordinate-weighted simplex integral `iteratedCoordSimplex`. -/
theorem mulXEnd_mul_volterraEnd_pow_eq_iteratedCoordSimplex {n : ℕ} (hn : 1 ≤ n) (f : C(ℝ, 𝕜))
    (x : ℝ) :
    (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f) x =
      (x : 𝕜) * ∫ t in (0 : ℝ)..x, (iteratedCoordSimplex (n - 1) t x : 𝕜) * f t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp_rw [Nat.add_sub_cancel, iteratedCoordSimplex_eq]
  exact mulXEnd_mul_volterraEnd_pow_succ_eq_kernel m f x

/-- Explicit polynomial-kernel integral representation of `((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f`
for `1 ≤ n`. -/
theorem mulXEnd_mul_volterraEnd_pow_eq_kernel {n : ℕ} (hn : 1 ≤ n) (f : C(ℝ, 𝕜)) (x : ℝ) :
    (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f) x =
      (x : 𝕜) * ∫ t in (0 : ℝ)..x,
        (((x ^ 2 - t ^ 2) ^ (n - 1) / (2 ^ (n - 1) * ((n - 1).factorial : ℝ)) : ℝ) : 𝕜) * f t := by
  rw [mulXEnd_mul_volterraEnd_pow_eq_iteratedCoordSimplex hn]
  simp_rw [iteratedCoordSimplex_eq]

/-- Factored kernel integral representation of `((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f` for `1 ≤ n`,
expressing `(x ^ 2 - t ^ 2) ^ (n - 1)` as `(x - t) ^ (n - 1) * (x + t) ^ (n - 1)`. -/
theorem mulXEnd_mul_volterraEnd_pow_eq_factored_kernel {n : ℕ} (hn : 1 ≤ n) (f : C(ℝ, 𝕜))
    (x : ℝ) :
    (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f) x =
      ((x : 𝕜) / (2 ^ (n - 1) * ((n - 1).factorial : 𝕜))) *
        ∫ t in (0 : ℝ)..x,
          ((x - t : ℝ) : 𝕜) ^ (n - 1) * ((x + t : ℝ) : 𝕜) ^ (n - 1) * f t := by
  rw [mulXEnd_mul_volterraEnd_pow_eq_kernel hn]
  have hpull :
      (x : 𝕜) * (∫ t in (0 : ℝ)..x,
        (((x ^ 2 - t ^ 2) ^ (n - 1) / (2 ^ (n - 1) * ((n - 1).factorial : ℝ)) : ℝ) : 𝕜) * f t) =
        (x : 𝕜) * ((1 / (2 ^ (n - 1) * ((n - 1).factorial : 𝕜))) *
          ∫ t in (0 : ℝ)..x,
            ((x - t : ℝ) : 𝕜) ^ (n - 1) * ((x + t : ℝ) : 𝕜) ^ (n - 1) * f t) := by
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hfac_real : (x ^ 2 - t ^ 2) ^ (n - 1) = (x - t) ^ (n - 1) * (x + t) ^ (n - 1) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hfac_real]
    push_cast
    ring
  rw [hpull, ← mul_assoc, mul_one_div]

private lemma choose_mul_two_pow_mul_factorial_eq {m k : ℕ} (hk : k ≤ m) :
    m.choose k * 2 ^ (m - k) * (m + k).factorial =
      2 ^ m * m.factorial * Nat.besselNumber m k := by
  have hpos : 0 < k.factorial * (m - k).factorial := by positivity
  apply Nat.mul_left_cancel hpos
  calc
    k.factorial * (m - k).factorial * (m.choose k * 2 ^ (m - k) * (m + k).factorial)
      = (m.choose k * k.factorial * (m - k).factorial) * 2 ^ (m - k) * (m + k).factorial := by
          ring
    _ = m.factorial * 2 ^ (m - k) * (m + k).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hk]
    _ = m.factorial * 2 ^ (m - k) *
          (2 ^ k * k.factorial * (m - k).factorial * Nat.besselNumber m k) := by
          rw [Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber hk]
    _ = k.factorial * (m - k).factorial *
          ((2 ^ (m - k) * 2 ^ k) * m.factorial * Nat.besselNumber m k) := by ring
    _ = k.factorial * (m - k).factorial *
          (2 ^ m * m.factorial * Nat.besselNumber m k) := by
          rw [← pow_add, Nat.sub_add_cancel hk]

/-- Pointwise Bessel normal-ordered expansion of `((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f` at `x : ℝ`
for `1 ≤ n`. -/
theorem mulXEnd_mul_volterraEnd_pow_apply {n : ℕ} (hn : 1 ≤ n) (f : C(ℝ, 𝕜)) (x : ℝ) :
    (((mulXEnd 𝕜 * volterraEnd 𝕜) ^ n) f) x =
      ∑ k ∈ Finset.range n,
        (-1 : 𝕜) ^ k * (Nat.besselNumber (n - 1) k : 𝕜) * (x : 𝕜) ^ (n - k) *
          ((volterraEnd 𝕜 ^ (n + k)) f) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mulXEnd_mul_volterraEnd_pow_eq_factored_kernel hn]
  simp only [Nat.add_sub_cancel]
  have hfun :
      (fun t : ℝ ↦ ((x - t : ℝ) : 𝕜) ^ m * ((x + t : ℝ) : 𝕜) ^ m * f t) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          ((-1 : 𝕜) ^ k * (m.choose k : 𝕜) * (2 * (x : 𝕜)) ^ (m - k)) *
            (((x - t : ℝ) : 𝕜) ^ (m + k) * f t) := by
    ext t
    have hbinom := congr_arg (RCLike.ofReal (K := 𝕜)) (add_pow_eq_sum_sub m x t)
    push_cast at hbinom
    simp_rw [RCLike.ofReal_add, RCLike.ofReal_sub]
    rw [hbinom, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  rw [hfun, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul]
    have hcauchy := volterraEnd_pow_succ_eq_cauchy (m + k) f x
    have hfac_ne : ((m + k).factorial : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    have hint_eq :
        (∫ t in (0 : ℝ)..x, ((x - t : ℝ) : 𝕜) ^ (m + k) * f t) =
          ((m + k).factorial : 𝕜) * ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x := by
      rw [show m + 1 + k = m + k + 1 by omega, hcauchy, ← mul_assoc,
        mul_one_div_cancel hfac_ne, one_mul]
    rw [hint_eq]
    have hbessel :
        (m.choose k : 𝕜) * (2 : 𝕜) ^ (m - k) * ((m + k).factorial : 𝕜) =
          (2 ^ m * (m.factorial : 𝕜)) * (Nat.besselNumber m k : 𝕜) := by
      exact_mod_cast choose_mul_two_pow_mul_factorial_eq hkm
    have hden_ne : (2 ^ m * (m.factorial : 𝕜)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hxpow : (x : 𝕜) * (2 * (x : 𝕜)) ^ (m - k) =
        (2 : 𝕜) ^ (m - k) * (x : 𝕜) ^ (m + 1 - k) := by
      rw [mul_pow, show m + 1 - k = 1 + (m - k) by omega, pow_add, pow_one]
      ring
    calc
      ((x : 𝕜) / (2 ^ m * (m.factorial : 𝕜))) *
          (((-1 : 𝕜) ^ k * (m.choose k : 𝕜) * (2 * (x : 𝕜)) ^ (m - k)) *
            (((m + k).factorial : 𝕜) * ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x))
        = ((-1 : 𝕜) ^ k * ((x : 𝕜) * (2 * (x : 𝕜)) ^ (m - k)) *
            ((m.choose k : 𝕜) * ((m + k).factorial : 𝕜)) *
              ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x) /
            (2 ^ m * (m.factorial : 𝕜)) := by ring
      _ = ((-1 : 𝕜) ^ k * (x : 𝕜) ^ (m + 1 - k) *
            ((m.choose k : 𝕜) * (2 : 𝕜) ^ (m - k) * ((m + k).factorial : 𝕜)) *
              ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x) /
            (2 ^ m * (m.factorial : 𝕜)) := by
            rw [hxpow]
            ring
      _ = ((-1 : 𝕜) ^ k * (x : 𝕜) ^ (m + 1 - k) *
            ((2 ^ m * (m.factorial : 𝕜)) * (Nat.besselNumber m k : 𝕜)) *
              ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x) /
            (2 ^ m * (m.factorial : 𝕜)) := by rw [hbessel]
      _ = (-1 : 𝕜) ^ k * (Nat.besselNumber m k : 𝕜) * (x : 𝕜) ^ (m + 1 - k) *
            ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x := by
            rw [show (-1 : 𝕜) ^ k * (x : 𝕜) ^ (m + 1 - k) *
                ((2 ^ m * (m.factorial : 𝕜)) * (Nat.besselNumber m k : 𝕜)) *
                  ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x =
              ((-1 : 𝕜) ^ k * (Nat.besselNumber m k : 𝕜) * (x : 𝕜) ^ (m + 1 - k) *
                ((volterraEnd 𝕜 ^ (m + 1 + k)) f) x) *
                  (2 ^ m * (m.factorial : 𝕜)) by ring]
            exact mul_div_cancel_right₀ _ hden_ne
  · intro k _
    have hcont : Continuous (fun t : ℝ ↦ ((x - t : ℝ) : 𝕜) ^ (m + k) * f t) :=
      ((RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow (m + k)).mul
        f.continuous
    exact (hcont.const_mul _).intervalIntegrable 0 x

/-- Normal-ordered expansion of `(mulXEnd 𝕜 * volterraEnd 𝕜) ^ n` in `Module.End 𝕜 C(ℝ, 𝕜)` for
`1 ≤ n`, with signed Bessel number coefficients `(-1) ^ k * Nat.besselNumber (n - 1) k`. -/
theorem mulXEnd_mul_volterraEnd_pow {n : ℕ} (hn : 1 ≤ n) :
    (mulXEnd 𝕜 * volterraEnd 𝕜) ^ n =
      ∑ k ∈ Finset.range n,
        ((-1 : 𝕜) ^ k * (Nat.besselNumber (n - 1) k : 𝕜)) •
          (mulXEnd 𝕜 ^ (n - k) * volterraEnd 𝕜 ^ (n + k)) := by
  ext f x
  rw [mulXEnd_mul_volterraEnd_pow_apply hn f x, LinearMap.sum_apply, ContinuousMap.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_assoc]

/-! ### Commutation relation `I x - x I = -I ^ 2` -/

/-- Fundamental commutation identity `I * x - x * I = -(I ^ 2)` in `Module.End 𝕜 C(ℝ, 𝕜)`. -/
theorem volterraEnd_mul_mulXEnd_sub :
    volterraEnd 𝕜 * mulXEnd 𝕜 - mulXEnd 𝕜 * volterraEnd 𝕜 = -(volterraEnd 𝕜 ^ 2) := by
  ext f x
  simp only [LinearMap.sub_apply, ContinuousMap.sub_apply, LinearMap.neg_apply,
    ContinuousMap.neg_apply, mul_apply_eq_comp, volterraEnd_apply, mulXEnd_apply]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (t : 𝕜) * f t) MeasureTheory.volume 0 x :=
    (RCLike.continuous_ofReal.mul f.continuous).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (x : 𝕜) * f t) MeasureTheory.volume 0 x :=
    (continuous_const.mul f.continuous).intervalIntegrable 0 x
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2,
    volterraEnd_pow_eq_cauchy (by decide : 1 ≤ 2) f x]
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
    div_self, pow_one, one_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RCLike.ofReal_sub]
  ring

/-- The Volterra operator `volterraEnd 𝕜` and coordinate multiplication `mulXEnd 𝕜` do not commute
in `Module.End 𝕜 C(ℝ, 𝕜)`. -/
theorem volterraEnd_mul_mulXEnd_ne :
    volterraEnd 𝕜 * mulXEnd 𝕜 ≠ mulXEnd 𝕜 * volterraEnd 𝕜 := by
  intro hcomm
  have hsub : volterraEnd 𝕜 * mulXEnd 𝕜 - mulXEnd 𝕜 * volterraEnd 𝕜 = 0 :=
    sub_eq_zero.mpr hcomm
  rw [volterraEnd_mul_mulXEnd_sub] at hsub
  have heval : ((-(volterraEnd 𝕜 ^ 2 : Module.End 𝕜 C(ℝ, 𝕜))) 1) 1 = 0 := by
    rw [hsub]
    rfl
  simp only [LinearMap.neg_apply, ContinuousMap.neg_apply,
    volterraEnd_pow_eq_cauchy (by decide : 1 ≤ 2) (1 : C(ℝ, 𝕜)) 1, Nat.reduceSub,
    Nat.factorial_one, Nat.cast_one, div_self one_ne_zero, pow_one, ContinuousMap.one_apply,
    mul_one, one_mul] at heval
  have hderiv (u : ℝ) :
      HasDerivAt (fun y : ℝ ↦ (y : 𝕜) - (y : 𝕜) ^ 2 / 2) (((1 - u : ℝ) : 𝕜)) u := by
    have hd1 := hasDerivAt_ofReal_rclike (𝕜 := 𝕜) u
    have hd2 := (hd1.fun_pow 2).div_const (2 : 𝕜)
    convert hd1.sub hd2 using 1
    have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
    rw [RCLike.ofReal_sub, RCLike.ofReal_one]
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((1 - t : ℝ) : 𝕜)) MeasureTheory.volume 0 1 :=
    (RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint] at heval
  norm_num at heval

end Operators

end

end Papers.arxiv_2511_09817
