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

public import Papers.arxiv_2511_09817.VolterraNormalOrder
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Volterra Normal Ordering Applied to the Exponential Function

This module formalizes Section 3.2 (*Exponential function*) of Abdelhay Benmoussa, *Normal
Ordering and Bessel Numbers with Integral Operators* (`arXiv:2511.09817`), strictly inside
`namespace Papers.arxiv_2511_09817`.

Bundling `Real.exp` as `expMap : C(ℝ, ℝ)`, we specialize the Bessel normal-ordered expansion of
$(x I)^{n+1}$ to $t \mapsto e^t$, evaluate the resulting repeated Volterra integrals both via
Cauchy's kernel formula and the lower incomplete Gamma function $\gamma(n + k + 1, x)$ on
$0 \le x$, expand into the truncated exponential double sum on all of $\mathbb{R}$, establish
Rosengren's double-factorial collapse (`sum_besselNumber_div_factorial_eq_sum_doubleFactorial`),
derive the closed form in terms of the Krall–Frink Bessel polynomial $y_n(-1 / x)$ for
$x \neq 0$, and specialize at $x = 1$ to obtain the Dobiński-type identity for the OEIS A000806
sequence $a(n) = y_n(-1)$.

## Main declarations

- `integral_sub_pow_mul_exp`: evaluation $\int_0^x (x - t)^m e^t\,dt = e^x \gamma(m + 1, x)$ for
  `0 ≤ x`.
- `expMap`, `expMap_def`, `expMap_apply`: `Real.exp` bundled as a continuous map in `C(ℝ, ℝ)`.
- `volterraEnd_pow_expMap_apply`: iterated Volterra action
  $(I^m e^t)(x) = e^x - \sum_{j < m} x^j / j!$.
- `mulXEnd_mul_volterraEnd_pow_expMap_apply`, `mulXEnd_mul_volterraEnd_pow_expMap_eq_cauchy`,
  `mulXEnd_mul_volterraEnd_pow_expMap_eq_lowerIncompleteGamma`,
  `mulXEnd_mul_volterraEnd_pow_expMap_eq_sum_sub_exp_neg`,
  `mulXEnd_mul_volterraEnd_pow_expMap_eq_double_sum`: Bessel normal-ordered, Cauchy-integral, lower
  incomplete Gamma, truncated exponential series, and double-sum representations of
  `(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x`.
- `mulXEnd_mul_volterraEnd_pow_expMap_eq_doubleFactorial`,
  `mulXEnd_mul_volterraEnd_pow_expMap_eq_besselPoly`: double-factorial odd-polynomial and
  Krall–Frink Bessel polynomial $y_n(-1 / x)$ closed forms of $((x I)^{n+1} e^t)(x)$.
- `sum_besselNumber_div_factorial_eq_sum_doubleFactorial`: Rosengren's double-sum identity
  collapsing $\sum_{k=0}^n \sum_{j=0}^{n+k} (-1)^k a(n, k) x^{n+j+1-k} / j!$ to
  $\sum_{k=0}^n (-1)^{n-k} \frac{(2(n-k)-1)!!}{(2k)!!} x^{2k+1}$.
- `signedBesselValue`, `signedBesselValue_def`, `signedBesselValue_eq_sum`,
  `cast_signedBesselValue`, `map_signedBesselValue_range_five`, `eval_neg_one_besselPoly_eq`,
  `signedBesselValue_eq_inv_exp_mul`: the sequence $a(n) = y_n(-1)$ (OEIS A000806), its first
  five values `[1, 0, 1, -5, 36]`, and its Dobiński-type Volterra identity at $x = 1$.

## Source correspondence

- `bnmssa3.tex`:
  - Section 3.2, Bessel normal-ordered and Cauchy-integral displays (lines 158–163):
    `mulXEnd_mul_volterraEnd_pow_expMap_apply`, `mulXEnd_mul_volterraEnd_pow_expMap_eq_cauchy`.
  - Section 3.2, lower incomplete Gamma integral display (lines 165–167):
    `integral_sub_pow_mul_exp`.
  - Section 3.2, lower incomplete Gamma, truncated exponential, double-sum, and Bessel/double-
    factorial chain (lines 170–183):
    `mulXEnd_mul_volterraEnd_pow_expMap_eq_lowerIncompleteGamma`,
    `mulXEnd_mul_volterraEnd_pow_expMap_eq_sum_sub_exp_neg`,
    `mulXEnd_mul_volterraEnd_pow_expMap_eq_double_sum`,
    `mulXEnd_mul_volterraEnd_pow_expMap_eq_doubleFactorial`,
    `mulXEnd_mul_volterraEnd_pow_expMap_eq_besselPoly`.
  - Section 3.2, Rosengren's double-sum collapse (line 184, citing Rosengren):
    `sum_besselNumber_div_factorial_eq_sum_doubleFactorial`.
  - Section 3.2, sequence $a(n) = y_n(-1)$ and Dobiński-type equation (lines 185–196):
    `signedBesselValue`, `map_signedBesselValue_range_five`, `eval_neg_one_besselPoly_eq`,
    `signedBesselValue_eq_inv_exp_mul`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2511_09817

open PaperLib
open scoped Nat

public section

section ExponentialApplication

/-- For `m : ℕ` and `0 ≤ x`, the Cauchy exponential integral `∫ t in 0..x, (x - t)^m * exp t`
evaluates to `exp x * γ(m + 1, x)` in terms of the lower incomplete Gamma function. -/
theorem integral_sub_pow_mul_exp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, (x - t) ^ m * Real.exp t) =
      Real.exp x * TauCeti.lowerIncompleteGamma (m + 1) x := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := x) (fun u ↦ u ^ m * Real.exp (x - u)) x
  simp only [sub_sub_cancel, sub_self, sub_zero] at hsub
  rw [hsub, TauCeti.lowerIncompleteGamma_eq_integral hx, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [sub_eq_add_neg x u, Real.exp_add, add_sub_cancel_right, Real.rpow_natCast]
  ring

/-- The real exponential function bundled as a continuous map in `C(ℝ, ℝ)`. -/
@[expose] noncomputable def expMap : C(ℝ, ℝ) :=
  ⟨Real.exp, Real.continuous_exp⟩

/-- Definitional unfolding lemma for `expMap`. -/
theorem expMap_def : expMap = ⟨Real.exp, Real.continuous_exp⟩ :=
  rfl

/-- Pointwise evaluation of `expMap` is `Real.exp`. -/
@[simp, grind =]
theorem expMap_apply (x : ℝ) : expMap x = Real.exp x :=
  rfl

/-- For every `m : ℕ` and `x : ℝ`, the `m`-th Volterra power of `expMap` subtracts the degree-`< m`
Taylor polynomial of `Real.exp` from `Real.exp x`. -/
theorem volterraEnd_pow_expMap_apply (m : ℕ) (x : ℝ) :
    ((volterraEnd ℝ ^ m) expMap) x =
      Real.exp x - ∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, volterraEnd_apply]
    have hcongr :
        (fun t : ℝ ↦ ((volterraEnd ℝ ^ m) expMap) t) =
          fun t : ℝ ↦ Real.exp t - ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ) := by
      ext t
      exact ih t
    rw [hcongr]
    let F : ℝ → ℝ :=
      fun y ↦ Real.exp y - ∑ j ∈ Finset.range (m + 1), y ^ j / (j.factorial : ℝ)
    have hF0 : F 0 = 0 := by
      simp only [F, Real.exp_zero, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
      have hzero : (∑ k ∈ Finset.range m, (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [hzero, zero_add, sub_self]
    have hderiv (u : ℝ) :
        HasDerivAt F (Real.exp u - ∑ j ∈ Finset.range m, u ^ j / (j.factorial : ℝ)) u := by
      have hsum :
          HasDerivAt
            (fun y ↦ ∑ j ∈ Finset.range (m + 1), y ^ j / (j.factorial : ℝ))
            (∑ j ∈ Finset.range m, u ^ j / (j.factorial : ℝ)) u := by
        have hsplit :
            (fun y : ℝ ↦ ∑ j ∈ Finset.range (m + 1), y ^ j / (j.factorial : ℝ)) =
              fun y ↦ (∑ j ∈ Finset.range m, y ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 := by
          ext y
          simp [Finset.sum_range_succ']
        rw [hsplit]
        have hsum' :
            HasDerivAt
              (fun y ↦ ∑ j ∈ Finset.range m, y ^ (j + 1) / ((j + 1).factorial : ℝ))
              (∑ j ∈ Finset.range m, u ^ j / (j.factorial : ℝ)) u := by
          refine HasDerivAt.fun_sum fun j _ ↦ ?_
          have hp := (hasDerivAt_pow (j + 1) u).div_const ((j + 1).factorial : ℝ)
          convert hp using 1
          have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [Nat.add_sub_cancel, Nat.factorial_succ]
          push_cast
          field_simp
        exact hsum'.add_const (1 : ℝ)
      exact (Real.hasDerivAt_exp u).fun_sub hsum
    have hint :
        IntervalIntegrable
          (fun t : ℝ ↦ Real.exp t - ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ))
          MeasureTheory.volume 0 x :=
      (by fun_prop : Continuous _).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint, hF0, sub_zero]

/-- Normal-ordered Bessel expansion of `(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x`. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_apply (n : ℕ) (x : ℝ) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
          ((volterraEnd ℝ ^ (n + 1 + k)) expMap) x := by
  simpa using mulXEnd_mul_volterraEnd_pow_apply (Nat.succ_pos n) expMap x

/-- Cauchy repeated-integral expansion of `(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x`. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_eq_cauchy (n : ℕ) (x : ℝ) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
          ∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) / ((n + k).factorial : ℝ) * Real.exp t := by
  rw [mulXEnd_mul_volterraEnd_pow_expMap_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [volterraEnd_pow_eq_cauchy (by omega : 1 ≤ n + 1 + k) expMap x,
    show n + 1 + k - 1 = n + k by omega, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, expMap_apply]
  ring

/-- Lower incomplete Gamma representation of
`(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x` for `0 ≤ x`. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_eq_lowerIncompleteGamma (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      Real.exp x *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
            (TauCeti.lowerIncompleteGamma (n + k + 1) x / ((n + k).factorial : ℝ)) := by
  rw [mulXEnd_mul_volterraEnd_pow_expMap_eq_cauchy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull :
      (∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) / ((n + k).factorial : ℝ) * Real.exp t) =
        (∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) * Real.exp t) / ((n + k).factorial : ℝ) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hpull, integral_sub_pow_mul_exp (n + k) hx, Nat.cast_add]
  ring

/-- Factored truncated-exponential series representation of
`(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x`, valid for all `x : ℝ`. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_eq_sum_sub_exp_neg (n : ℕ) (x : ℝ) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      Real.exp x *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
            (1 - Real.exp (-x) * ∑ j ∈ Finset.range (n + k + 1), x ^ j / (j.factorial : ℝ)) := by
  rw [mulXEnd_mul_volterraEnd_pow_expMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n + 1 + k = n + k + 1 by omega, volterraEnd_pow_expMap_apply]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination
    ((-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
      ∑ j ∈ Finset.range (n + k + 1), x ^ j / (j.factorial : ℝ)) * hexp

/-- Expanded exponential-polynomial and double-sum representation of
`(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x`, valid for all `x : ℝ`. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_eq_double_sum (n : ℕ) (x : ℝ) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      Real.exp x *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k)) -
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + k + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) *
              (x ^ (n + j + 1 - k) / (j.factorial : ℝ)) := by
  rw [mulXEnd_mul_volterraEnd_pow_expMap_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 + k = n + k + 1 by omega, volterraEnd_pow_expMap_apply, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxpow : x ^ (n + 1 - k) * x ^ j = x ^ (n + j + 1 - k) := by
      rw [← pow_add, show n + 1 - k + j = n + j + 1 - k by omega]
    calc
      (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) * (x ^ j / (j.factorial : ℝ))
        = (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) *
            ((x ^ (n + 1 - k) * x ^ j) / (j.factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) *
            (x ^ (n + j + 1 - k) / (j.factorial : ℝ)) := by rw [hxpow]

private def besselExpAux (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.besselNumber m k : ℝ) * u ^ (m - k)

private noncomputable def doubleFactorialPolyAux (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ (m - k) * (((2 * (m - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) * u ^ (2 * k)

private lemma hasDerivAt_exp_mul_besselExpAux (n : ℕ) (u : ℝ) :
    HasDerivAt (fun y ↦ Real.exp y * besselExpAux (n + 1) y)
      (Real.exp u *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * u ^ (n + 1 - k)) u := by
  have hexp_split :
      besselExpAux (n + 1) =
        fun y ↦
          (∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) * y ^ (n + 1 - k)) +
            (-1 : ℝ) ^ (n + 1) * (Nat.besselNumber (n + 1) (n + 1) : ℝ) := by
    ext y
    simp [besselExpAux, Finset.sum_range_succ]
  have hP_deriv :
      HasDerivAt (besselExpAux (n + 1))
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) *
            (((n + 1 - k : ℕ) : ℝ) * u ^ (n - k))) u := by
    rw [hexp_split]
    have hsum_deriv :
        HasDerivAt
          (fun y ↦ ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) * y ^ (n + 1 - k))
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) *
              (((n + 1 - k : ℕ) : ℝ) * u ^ (n - k))) u := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (n + 1 - k))
          (((n + 1 - k : ℕ) : ℝ) * u ^ (n - k)) u := by
        simpa [show n + 1 - k - 1 = n - k by omega] using hasDerivAt_pow (n + 1 - k) u
      exact hpow.const_mul ((-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ))
    exact hsum_deriv.add_const ((-1 : ℝ) ^ (n + 1) * (Nat.besselNumber (n + 1) (n + 1) : ℝ))
  convert (Real.hasDerivAt_exp u).mul hP_deriv using 1
  have hcomb :
      besselExpAux (n + 1) u +
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) *
              (((n + 1 - k : ℕ) : ℝ) * u ^ (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * u ^ (n + 1 - k) := by
    have hP0 :
        besselExpAux (n + 1) u =
          u ^ (n + 1) +
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (k + 1) * (Nat.besselNumber (n + 1) (k + 1) : ℝ) * u ^ (n - k) := by
      rw [besselExpAux, Finset.sum_range_succ']
      simp [add_comm]
    rw [hP0, add_assoc, ← Finset.sum_add_distrib]
    have hsum_rec :
        (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ (k + 1) * (Nat.besselNumber (n + 1) (k + 1) : ℝ) * u ^ (n - k) +
              (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) *
                (((n + 1 - k : ℕ) : ℝ) * u ^ (n - k)))) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.besselNumber n (k + 1) : ℝ) * u ^ (n - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.besselNumber_succ_succ hkn, pow_succ (-1 : ℝ)]
      push_cast
      ring
    rw [hsum_rec, Finset.sum_range_succ,
      Nat.besselNumber_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.besselNumber_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show n + 1 - (k + 1) = n - k by omega]
  have hprod :
      Real.exp u *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * u ^ (n + 1 - k)) =
        Real.exp u * besselExpAux (n + 1) u +
          Real.exp u *
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) *
                (((n + 1 - k : ℕ) : ℝ) * u ^ (n - k)) := by
    rw [← mul_add, hcomb]
  exact hprod

private lemma hasDerivAt_doubleFactorialPolyAux (n : ℕ) (u : ℝ) :
    HasDerivAt (doubleFactorialPolyAux (n + 1))
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (((2 * (n - j) - 1)‼ : ℝ) / ((2 * j)‼ : ℝ)) * u ^ (2 * j + 1)) u := by
  have hsplit :
      doubleFactorialPolyAux (n + 1) =
        fun y ↦
          (-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) - 1)‼ : ℝ) +
            ∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (n - j) *
                (((2 * (n - j) - 1)‼ : ℝ) / ((2 * (j + 1))‼ : ℝ)) * y ^ (2 * j + 2) := by
    ext y
    rw [doubleFactorialPolyAux, Finset.sum_range_succ', add_comm]
    have hd0 : 0‼ = 1 := rfl
    simp only [Nat.sub_zero, mul_zero, hd0, Nat.cast_one, div_one, pow_zero, mul_one,
      Nat.succ_sub_succ_eq_sub]
    congr 1
  rw [hsplit]
  have hsum :
      HasDerivAt
        (fun y ↦ ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) *
            (((2 * (n - j) - 1)‼ : ℝ) / ((2 * (j + 1))‼ : ℝ)) * y ^ (2 * j + 2))
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) * (((2 * (n - j) - 1)‼ : ℝ) / ((2 * j)‼ : ℝ)) *
            u ^ (2 * j + 1)) u := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * j + 2))
        (((2 * j + 2 : ℕ) : ℝ) * u ^ (2 * j + 1)) u := by
      simpa using hasDerivAt_pow (2 * j + 2) u
    convert hpow.const_mul
      ((-1 : ℝ) ^ (n - j) * (((2 * (n - j) - 1)‼ : ℝ) / ((2 * (j + 1))‼ : ℝ))) using 1
    have hdf : ((2 * (j + 1))‼ : ℝ) = ((2 * j + 2 : ℕ) : ℝ) * ((2 * j)‼ : ℝ) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast
      rfl
    have hne : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdf_ne : ((2 * j)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * j)).ne'
    rw [hdf]
    field_simp
  exact hsum.const_add ((-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) - 1)‼ : ℝ))

/-- Closed-form series evaluation of `(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x` as the
difference of the signed Bessel exponential polynomial and an odd polynomial with double-factorial
coefficients, valid for all `x : ℝ`. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_eq_doubleFactorial (n : ℕ) (x : ℝ) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      Real.exp x *
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k)) -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) * x ^ (2 * k + 1) := by
  induction n generalizing x with
  | zero =>
    have hd0 : 0‼ = 1 := rfl
    rw [zero_add, pow_one, mul_apply_eq_comp, mulXEnd_apply,
      show volterraEnd ℝ expMap = (volterraEnd ℝ ^ 1) expMap by rw [pow_one],
      volterraEnd_pow_expMap_apply 1 x]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.sub_zero,
      mul_zero, Nat.zero_sub, hd0, Nat.cast_one, div_one, Nat.besselNumber_zero_right, one_mul,
      pow_one, RCLike.ofReal_real_eq_id, id_eq]
    ring
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, mulXEnd_apply, volterraEnd_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hcongr :
        (fun u : ℝ ↦ (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) u) =
          fun u : ℝ ↦
            Real.exp u *
                (∑ k ∈ Finset.range (n + 1),
                  (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * u ^ (n + 1 - k)) -
              ∑ k ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) *
                  u ^ (2 * k + 1) := by
      ext u
      exact ih u
    rw [hcongr]
    let H : ℝ → ℝ := fun u ↦ Real.exp u * besselExpAux (n + 1) u - doubleFactorialPolyAux (n + 1) u
    have hH0 : H 0 = 0 := by
      have hP0 : besselExpAux (n + 1) 0 = (-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) - 1)‼ : ℝ) := by
        rw [besselExpAux, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          Nat.besselNumber_self]
        have hzero :
            (∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * (Nat.besselNumber (n + 1) k : ℝ) * (0 : ℝ) ^ (n + 1 - k)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkn : k < n + 1 := Finset.mem_range.mp hk
          rw [zero_pow (by omega), mul_zero]
        rw [hzero, zero_add]
      have hQ0 :
          doubleFactorialPolyAux (n + 1) 0 = (-1 : ℝ) ^ (n + 1) * ((2 * (n + 1) - 1)‼ : ℝ) := by
        rw [doubleFactorialPolyAux, Finset.sum_range_succ']
        have hd0 : 0‼ = 1 := rfl
        have hzero :
            (∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (n + 1 - (k + 1)) *
                (((2 * (n + 1 - (k + 1)) - 1)‼ : ℝ) / ((2 * (k + 1))‼ : ℝ)) *
                  (0 : ℝ) ^ (2 * (k + 1))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [zero_pow (by omega), mul_zero]
        rw [hzero, zero_add, Nat.sub_zero, mul_zero, hd0, Nat.cast_one, div_one, pow_zero, mul_one]
      simp [H, hP0, hQ0]
    have hderiv (u : ℝ) :
        HasDerivAt H
          (Real.exp u *
              (∑ k ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * u ^ (n + 1 - k)) -
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) *
                u ^ (2 * k + 1)) u :=
      (hasDerivAt_exp_mul_besselExpAux n u).fun_sub (hasDerivAt_doubleFactorialPolyAux n u)
    have hint :
        IntervalIntegrable
          (fun u : ℝ ↦
            Real.exp u *
                (∑ k ∈ Finset.range (n + 1),
                  (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * u ^ (n + 1 - k)) -
              ∑ k ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) *
                  u ^ (2 * k + 1))
          MeasureTheory.volume 0 x :=
      (by fun_prop : Continuous _).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint, hH0, sub_zero]
    simp only [H, besselExpAux, doubleFactorialPolyAux, mul_sub]
    congr 1
    · rw [mul_left_comm x (Real.exp x), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 + 1 - k = (n + 1 - k) + 1 by omega, pow_succ]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring

/-- Closed-form evaluation of `(((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x` for `x ≠ 0`
in terms of the Krall–Frink Bessel polynomial `y_n(-1 / x)` and the alternating double-factorial
odd polynomial. -/
theorem mulXEnd_mul_volterraEnd_pow_expMap_eq_besselPoly (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) x =
      x ^ (n + 1) * Real.exp x * (Polynomial.besselPoly ℝ n).eval (-1 / x) -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) * x ^ (2 * k + 1) := by
  rw [mulXEnd_mul_volterraEnd_pow_expMap_eq_doubleFactorial]
  congr 1
  rw [mul_right_comm (x ^ (n + 1)) (Real.exp x), mul_comm _ (Real.exp x)]
  congr 1
  rw [Polynomial.besselPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hx_ne : x ^ k ≠ 0 := pow_ne_zero k hx
  have hx_split : x ^ (n + 1) = x ^ (n + 1 - k) * x ^ k := by
    rw [← pow_add, show n + 1 - k + k = n + 1 by omega]
  rw [hx_split, div_pow]
  field_simp

/-- Rosengren's double-sum identity: for all `n : ℕ` and `x : ℝ`, the signed Bessel factorial
double sum `∑_{k=0}^n ∑_{j=0}^{n+k} (-1)^k a(n, k) x^{n+j+1-k} / j!` collapses to the alternating
double-factorial odd polynomial `∑_{k=0}^n (-1)^{n-k} ((2(n-k)-1)‼ / (2k)‼) x^{2k+1}`. -/
theorem sum_besselNumber_div_factorial_eq_sum_doubleFactorial (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + k + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * (x ^ (n + j + 1 - k) / (j.factorial : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ)) * x ^ (2 * k + 1) := by
  have h1 := mulXEnd_mul_volterraEnd_pow_expMap_eq_double_sum n x
  have h2 := mulXEnd_mul_volterraEnd_pow_expMap_eq_doubleFactorial n x
  linarith

/-- The integer sequence `a(n) = y_n(-1)` (OEIS A000806), given by evaluating the `n`-th
Krall–Frink Bessel polynomial over `ℤ` at `-1`. -/
@[expose] noncomputable def signedBesselValue (n : ℕ) : ℤ :=
  (Polynomial.besselPoly ℤ n).eval (-1)

/-- Definitional unfolding lemma for `signedBesselValue`. -/
theorem signedBesselValue_def (n : ℕ) :
    signedBesselValue n = (Polynomial.besselPoly ℤ n).eval (-1) :=
  rfl

/-- Explicit alternating Bessel-number sum formula for `signedBesselValue`:
`a(n) = ∑_{k=0}^n (-1)^k a(n, k)`. -/
theorem signedBesselValue_eq_sum (n : ℕ) :
    signedBesselValue n =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.besselNumber n k : ℤ) := by
  rw [signedBesselValue_def, Polynomial.besselPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Casting `signedBesselValue n` into any ring `R` agrees with evaluating
`Polynomial.besselPoly R n` at `-1`. -/
@[simp, grind =]
theorem cast_signedBesselValue (R : Type*) [Ring R] (n : ℕ) :
    (signedBesselValue n : R) = (Polynomial.besselPoly R n).eval (-1) := by
  rw [signedBesselValue_def, Polynomial.besselPoly_def, Polynomial.eval_finsetSum,
    Polynomial.besselPoly_def, Polynomial.eval_finsetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Initial five terms of `signedBesselValue` (OEIS A000806):
`[a(0), a(1), a(2), a(3), a(4)] = [1, 0, 1, -5, 36]`. -/
theorem map_signedBesselValue_range_five :
    (List.range 5).map signedBesselValue = [1, 0, 1, -5, 36] := by
  have h : (List.range 5).map signedBesselValue =
      (List.range 5).map (fun n ↦
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.besselNumber n k : ℤ)) :=
    List.map_congr_left fun n _ ↦ signedBesselValue_eq_sum n
  rw [h]
  decide

/-- Dobiński-type Volterra operator identity for `(Polynomial.besselPoly ℝ n).eval (-1)` obtained
by evaluating the exponential normal-ordering closed form at `x = 1`. -/
theorem eval_neg_one_besselPoly_eq (n : ℕ) :
    (Polynomial.besselPoly ℝ n).eval (-1) =
      (1 / Real.exp 1) *
        ((((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) 1 +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ))) := by
  have h := mulXEnd_mul_volterraEnd_pow_expMap_eq_besselPoly n one_ne_zero
  simp only [one_pow, one_mul, div_one, mul_one] at h
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  rw [eq_sub_iff_add_eq] at h
  rw [h, one_div, inv_mul_cancel_left₀ hexp]

/-- Dobiński-type Volterra operator identity for the OEIS A000806 sequence
`a(n) = signedBesselValue n` cast to `ℝ`. -/
theorem signedBesselValue_eq_inv_exp_mul (n : ℕ) :
    (signedBesselValue n : ℝ) =
      (1 / Real.exp 1) *
        ((((mulXEnd ℝ * volterraEnd ℝ) ^ (n + 1)) expMap) 1 +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - k) * (((2 * (n - k) - 1)‼ : ℝ) / ((2 * k)‼ : ℝ))) := by
  rw [cast_signedBesselValue, eval_neg_one_besselPoly_eq]

end ExponentialApplication

end

end Papers.arxiv_2511_09817
