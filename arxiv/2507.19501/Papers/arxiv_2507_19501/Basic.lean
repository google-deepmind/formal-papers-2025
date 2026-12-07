module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Preliminaries for Dual Real Numbers

This module formalizes Section 2 (`Basic definitions and preliminaries`) of Dwivedi and Cortés,
*On the dual valued generalized hypergeometric function and its special cases*
(`arXiv:2507.19501v1`), using Mathlib's `DualNumber ℝ` (`ℝ[ε]`) with nilpotent generator
`DualNumber.eps` (`ε`, `ε ^ 2 = 0`).

## Main declarations

* `Papers.«arxiv-2507.19501».dualDiv`: quotient of two dual real numbers `x * y⁻¹`.
* `Papers.«arxiv-2507.19501».dualAbs`: dual absolute value (seminorm) `|x.fst|`.
* `Papers.«arxiv-2507.19501».dualExp`: dual exponential `e ^ (x₁ + ε x₂) = e ^ x₁ (1 + ε x₂)`.
* `Papers.«arxiv-2507.19501».dualLog`: dual logarithm `log (a₁ + ε a₂) = log a₁ + ε (a₂ / a₁)`.
* `Papers.«arxiv-2507.19501».rpowDual`: real-base dual-exponent power `a ^ (b₁ + ε b₂)`.
* `Papers.«arxiv-2507.19501».dualPowDual`: dual-base dual-exponent power
  `(a₁ + ε a₂) ^ (b₁ + ε b₂)`.
* `Papers.«arxiv-2507.19501».dualPowReal`: dual-base real-exponent power `(a₁ + ε a₂) ^ b`.
* `Papers.«arxiv-2507.19501».dualLift`: first-order Taylor lift `f(x₁) + ε x₂ f'(x₁)` of a real
  function `f : ℝ → ℝ`.

## Source correspondence

* Section 2 (`Basic definitions and preliminaries`, `arXiv:2507.19501v1`):
  - Eqs. (2.1)–(2.4): `dual_eq_inl_add_smul_eps`, `dual_fst_add`,
    `dual_snd_add`, `dual_fst_sub`, `dual_snd_sub`, `dual_fst_mul`, `dual_snd_mul`, `dual_fst_inv`,
    `dual_snd_inv`, `dual_mul_inv`, `dual_div`, `dual_fst_div`, `dual_snd_div`,
    `mul_inv_of_fst_ne_zero`, `inv_mul_of_fst_ne_zero`, `div_mul_cancel_of_fst_ne_zero`.
  - Seminorm `|x| = |Re(x)|`: `dualAbs`, `dualAbs_def`, `dualAbs_mul`, `dualAbs_pow`.
  - Eqs. (2.5)–(2.7): `dualExp`, `rpowDual`,
    `rpowDual_eq_mul_dualExp`.
  - Eqs. (2.8)–(2.13):
    `dualLog`, `dualPowDual`, `dualPowDual_eq_dualExp`, `dualPowReal`.
  - First-order Taylor lift `f(x₁) + ε x₂ f'(x₁)`: `dualLift`.
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt
open scoped DualNumber

/-! ### 1. Arithmetic, Inverse, Quotient, and Seminorm on `DualNumber ℝ` -/

/-- Canonical representation of a dual real number `x : DualNumber ℝ` as `inl x.fst + inr x.snd`. -/
theorem dual_eq_inl_add_inr (x : DualNumber ℝ) : x = inl x.fst + inr x.snd :=
  (inl_fst_add_inr_snd_eq x).symm

/-- Canonical representation `x = inl x.fst + x.snd • ε`. -/
theorem dual_eq_inl_add_smul_eps (x : DualNumber ℝ) :
    x = inl x.fst + x.snd • (ε : DualNumber ℝ) := by
  rw [← DualNumber.inr_eq_smul_eps, inl_fst_add_inr_snd_eq]

@[simp]
theorem dual_fst_add (x y : DualNumber ℝ) : (x + y).fst = x.fst + y.fst :=
  fst_add x y

@[simp]
theorem dual_snd_add (x y : DualNumber ℝ) : (x + y).snd = x.snd + y.snd :=
  snd_add x y

@[simp]
theorem dual_fst_sub (x y : DualNumber ℝ) : (x - y).fst = x.fst - y.fst :=
  fst_sub x y

@[simp]
theorem dual_snd_sub (x y : DualNumber ℝ) : (x - y).snd = x.snd - y.snd :=
  snd_sub x y

@[simp]
theorem dual_fst_mul (x y : DualNumber ℝ) : (x * y).fst = x.fst * y.fst :=
  fst_mul x y

@[simp]
theorem dual_snd_mul (x y : DualNumber ℝ) : (x * y).snd = x.fst * y.snd + x.snd * y.fst :=
  DualNumber.snd_mul x y

/-- Real part of the multiplicative inverse `x⁻¹` on `DualNumber ℝ`. -/
@[simp]
theorem dual_fst_inv (x : DualNumber ℝ) : x⁻¹.fst = x.fst⁻¹ :=
  fst_inv x

/-- Dual part of the multiplicative inverse `x⁻¹`: `- x₂ / x₁ ^ 2` for `x = x₁ + ε x₂`. -/
theorem dual_snd_inv (x : DualNumber ℝ) : x⁻¹.snd = -(x.snd / x.fst ^ 2) := by
  rw [snd_inv, smul_eq_mul, op_smul_eq_mul]
  ring

/-- Right inverse identity `x * x⁻¹ = 1` when `x.fst ≠ 0`. -/
theorem mul_inv_of_fst_ne_zero {x : DualNumber ℝ} (hx : x.fst ≠ 0) : x * x⁻¹ = 1 :=
  TrivSqZeroExt.mul_inv_cancel hx

/-- Left inverse identity `x⁻¹ * x = 1` when `x.fst ≠ 0`. -/
theorem inv_mul_of_fst_ne_zero {x : DualNumber ℝ} (hx : x.fst ≠ 0) : x⁻¹ * x = 1 :=
  TrivSqZeroExt.inv_mul_cancel hx

/-- Multiplicative inverse of a product `(x * y)⁻¹ = x⁻¹ * y⁻¹` in the commutative ring
`DualNumber ℝ`. -/
theorem dual_mul_inv (x y : DualNumber ℝ) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  rw [TrivSqZeroExt.mul_inv_rev, mul_comm]

/-- Quotient of two dual real numbers `x / y = x * y⁻¹`. -/
@[expose] noncomputable def dualDiv (x y : DualNumber ℝ) : DualNumber ℝ :=
  x * y⁻¹

theorem dualDiv_def (x y : DualNumber ℝ) : dualDiv x y = x * y⁻¹ :=
  rfl

/-- Real part of the dual quotient `dualDiv x y`. -/
@[simp]
theorem dual_fst_div (x y : DualNumber ℝ) : (dualDiv x y).fst = x.fst / y.fst := by
  simp [dualDiv, div_eq_mul_inv]

/-- Dual part of the dual quotient `dualDiv x y`: `(x₂ y₁ - x₁ y₂) / y₁ ^ 2`. -/
@[simp]
theorem dual_snd_div (x y : DualNumber ℝ) :
    (dualDiv x y).snd = (x.snd * y.fst - x.fst * y.snd) / y.fst ^ 2 := by
  simp only [dualDiv, dual_snd_mul, dual_fst_inv, dual_snd_inv]
  by_cases hy : y.fst = 0
  · simp [hy]
  · field_simp [hy]
    ring

/-- Cancellation `dualDiv x y * y = x` when `y.fst ≠ 0`. -/
theorem div_mul_cancel_of_fst_ne_zero (x : DualNumber ℝ) {y : DualNumber ℝ} (hy : y.fst ≠ 0) :
    dualDiv x y * y = x := by
  rw [dualDiv, mul_assoc, inv_mul_of_fst_ne_zero hy, mul_one]

/-- Cancellation `dualDiv (x * y) y = x` when `y.fst ≠ 0`. -/
theorem mul_div_cancel_of_fst_ne_zero (x : DualNumber ℝ) {y : DualNumber ℝ} (hy : y.fst ≠ 0) :
    dualDiv (x * y) y = x := by
  rw [dualDiv, mul_assoc, mul_inv_of_fst_ne_zero hy, mul_one]

/-- Natural-number power of a dual real number:
`(x₁ + ε x₂) ^ n = x₁ ^ n + ε (n x₁ ^ (n - 1) x₂)`. -/
@[simp]
theorem dual_fst_pow (x : DualNumber ℝ) (n : ℕ) : (x ^ n).fst = x.fst ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Dual part of a natural-number power `(x₁ + ε x₂) ^ n`. -/
theorem dual_snd_pow (x : DualNumber ℝ) (n : ℕ) :
    (x ^ n).snd = (n : ℝ) * x.fst ^ (n - 1) * x.snd := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, dual_snd_mul, dual_fst_pow, ih]
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

/-- The dual absolute value (seminorm) `|x| = |Re(x)| = |x.fst|`. -/
@[expose] def dualAbs (x : DualNumber ℝ) : ℝ :=
  |x.fst|

theorem dualAbs_def (x : DualNumber ℝ) : dualAbs x = |x.fst| :=
  rfl

@[simp]
theorem dualAbs_nonneg (x : DualNumber ℝ) : 0 ≤ dualAbs x :=
  abs_nonneg x.fst

@[simp]
theorem dualAbs_zero : dualAbs 0 = 0 :=
  abs_zero

@[simp]
theorem dualAbs_one : dualAbs 1 = 1 :=
  abs_one

@[simp]
theorem dualAbs_eps : dualAbs (ε : DualNumber ℝ) = 0 :=
  abs_zero

@[simp]
theorem dualAbs_neg (x : DualNumber ℝ) : dualAbs (-x) = dualAbs x :=
  abs_neg x.fst

@[simp]
theorem dualAbs_inl (r : ℝ) : dualAbs (inl r) = |r| :=
  rfl

/-- Multiplicativity of the dual seminorm `|x * y| = |x| * |y|`. -/
@[simp]
theorem dualAbs_mul (x y : DualNumber ℝ) : dualAbs (x * y) = dualAbs x * dualAbs y := by
  simp [dualAbs, abs_mul]

/-- Power compatibility of the dual seminorm `|x ^ n| = |x| ^ n`. -/
@[simp]
theorem dualAbs_pow (x : DualNumber ℝ) (n : ℕ) : dualAbs (x ^ n) = dualAbs x ^ n := by
  simp [dualAbs, abs_pow]

/-! ### 2. Dual Exponential, Logarithm, Powers, and Taylor Lift -/

/-- Dual exponential `exp(x₁ + ε x₂) = exp(x₁) + ε (exp(x₁) * x₂)`. -/
noncomputable def dualExp (x : DualNumber ℝ) : DualNumber ℝ :=
  inl (Real.exp x.fst) + inr (Real.exp x.fst * x.snd)

@[simp]
theorem dualExp_fst (x : DualNumber ℝ) : (dualExp x).fst = Real.exp x.fst := by
  simp [dualExp]

@[simp]
theorem dualExp_snd (x : DualNumber ℝ) : (dualExp x).snd = Real.exp x.fst * x.snd := by
  simp [dualExp]

@[simp]
theorem dualExp_zero : dualExp 0 = 1 := by
  ext <;> simp [dualExp]

@[simp]
theorem dualExp_inl (r : ℝ) : dualExp (inl r) = inl (Real.exp r) := by
  ext <;> simp [dualExp]

theorem dualExp_inr (r : ℝ) : dualExp (inr r) = 1 + inr r := by
  ext <;> simp [dualExp]

/-- Exponential addition law `dualExp (x + y) = dualExp x * dualExp y`. -/
theorem dualExp_add (x y : DualNumber ℝ) : dualExp (x + y) = dualExp x * dualExp y := by
  ext
  · simp [Real.exp_add]
  · simp only [dualExp_snd, dual_fst_add, dual_snd_add, dual_snd_mul, dualExp_fst, Real.exp_add]
    ring

/-- Inverse of dual exponential `dualExp (-x) = (dualExp x)⁻¹`. -/
theorem dualExp_neg (x : DualNumber ℝ) : dualExp (-x) = (dualExp x)⁻¹ := by
  ext
  · simp [Real.exp_neg]
  · simp only [dualExp_snd, fst_neg, snd_neg, dual_snd_inv, dualExp_fst, Real.exp_neg]
    have hexp : Real.exp x.fst ≠ 0 := Real.exp_ne_zero x.fst
    field_simp [hexp]

/-- Product `dualExp x * dualExp (-x) = 1`. -/
theorem dualExp_mul_dualExp_neg (x : DualNumber ℝ) : dualExp x * dualExp (-x) = 1 := by
  rw [← dualExp_add, add_neg_cancel, dualExp_zero]

/-- Dual logarithm `log(a₁ + ε a₂) = log(a₁) + ε (a₂ / a₁)` for `a₁ > 0`. -/
noncomputable def dualLog (a : DualNumber ℝ) : DualNumber ℝ :=
  inl (Real.log a.fst) + inr (a.snd / a.fst)

@[simp]
theorem dualLog_fst (a : DualNumber ℝ) : (dualLog a).fst = Real.log a.fst := by
  simp [dualLog]

@[simp]
theorem dualLog_snd (a : DualNumber ℝ) : (dualLog a).snd = a.snd / a.fst := by
  simp [dualLog]

@[simp]
theorem dualLog_one : dualLog 1 = 0 := by
  ext <;> simp [dualLog]

/-- `dualLog` is the left inverse of `dualExp` on all of `DualNumber ℝ`. -/
theorem dualLog_dualExp (x : DualNumber ℝ) : dualLog (dualExp x) = x := by
  ext
  · simp
  · simp [mul_div_cancel_left₀ _ (Real.exp_ne_zero x.fst)]

/-- `dualLog` is the right inverse of `dualExp` whenever `0 < a.fst`. -/
theorem dualExp_dualLog {a : DualNumber ℝ} (ha : 0 < a.fst) : dualExp (dualLog a) = a := by
  ext
  · simp [Real.exp_log ha]
  · simp [Real.exp_log ha, mul_div_cancel₀ _ ha.ne']

/-- Real-base dual-exponent power `a ^ (b₁ + ε b₂) = a ^ b₁ (1 + ε b₂ log a)` for `a > 0`. -/
noncomputable def rpowDual (a : ℝ) (b : DualNumber ℝ) : DualNumber ℝ :=
  inl (a ^ b.fst) + inr (a ^ b.fst * b.snd * Real.log a)

@[simp]
theorem rpowDual_fst (a : ℝ) (b : DualNumber ℝ) : (rpowDual a b).fst = a ^ b.fst := by
  simp [rpowDual]

@[simp]
theorem rpowDual_snd (a : ℝ) (b : DualNumber ℝ) :
    (rpowDual a b).snd = a ^ b.fst * b.snd * Real.log a := by
  simp [rpowDual]

/-- Decomposition `a ^ (b₁ + ε b₂) = a ^ b₁ * exp(ε b₂ log a)`. -/
theorem rpowDual_eq_mul_dualExp (a : ℝ) (b : DualNumber ℝ) :
    rpowDual a b = inl (a ^ b.fst) * dualExp (inr (b.snd * Real.log a)) := by
  ext
  · simp [rpowDual, dualExp]
  · simp [rpowDual, dualExp, mul_assoc]

/-- Exponential representation `a ^ b = dualExp (b * inl (Real.log a))` for `a > 0`. -/
theorem rpowDual_eq_dualExp {a : ℝ} (ha : 0 < a) (b : DualNumber ℝ) :
    rpowDual a b = dualExp (b * inl (Real.log a)) := by
  ext
  · simp [Real.rpow_def_of_pos ha, mul_comm]
  · simp [Real.rpow_def_of_pos ha, mul_comm, mul_left_comm]

/-- Dual-base dual-exponent power `(a₁ + ε a₂) ^ (b₁ + ε b₂)` for `a₁ > 0`. -/
noncomputable def dualPowDual (a b : DualNumber ℝ) : DualNumber ℝ :=
  inl (a.fst ^ b.fst) + inr (a.fst ^ b.fst * (a.snd * b.fst / a.fst + b.snd * Real.log a.fst))

@[simp]
theorem dualPowDual_fst (a b : DualNumber ℝ) : (dualPowDual a b).fst = a.fst ^ b.fst := by
  simp [dualPowDual]

@[simp]
theorem dualPowDual_snd (a b : DualNumber ℝ) :
    (dualPowDual a b).snd = a.fst ^ b.fst * (a.snd * b.fst / a.fst + b.snd * Real.log a.fst) := by
  simp [dualPowDual]

/-- Exponential identity `a ^ b = dualExp (b * dualLog a)` for `0 < a.fst`. -/
theorem dualPowDual_eq_dualExp {a : DualNumber ℝ} (ha : 0 < a.fst) (b : DualNumber ℝ) :
    dualPowDual a b = dualExp (b * dualLog a) := by
  ext
  · simp [Real.rpow_def_of_pos ha, mul_comm]
  · simp only [dualPowDual_snd, dualExp_snd, dual_fst_mul, dualLog_fst, dual_snd_mul, dualLog_snd,
      Real.rpow_def_of_pos ha, mul_comm (Real.log a.fst)]
    ring

/-- Dual-base real-exponent power `(a₁ + ε a₂) ^ b = a₁ ^ b (1 + ε b (a₂ / a₁))`. -/
noncomputable def dualPowReal (a : DualNumber ℝ) (b : ℝ) : DualNumber ℝ :=
  inl (a.fst ^ b) + inr (a.fst ^ b * (b * (a.snd / a.fst)))

@[simp]
theorem dualPowReal_fst (a : DualNumber ℝ) (b : ℝ) : (dualPowReal a b).fst = a.fst ^ b := by
  simp [dualPowReal]

@[simp]
theorem dualPowReal_snd (a : DualNumber ℝ) (b : ℝ) :
    (dualPowReal a b).snd = a.fst ^ b * (b * (a.snd / a.fst)) := by
  simp [dualPowReal]

/-- Specialization `dualPowDual a (inl b) = dualPowReal a b`. -/
theorem dualPowDual_inl (a : DualNumber ℝ) (b : ℝ) :
    dualPowDual a (inl b) = dualPowReal a b := by
  ext
  · simp [dualPowDual, dualPowReal]
  · simp only [dualPowDual_snd, fst_inl, snd_inl, zero_mul, add_zero, dualPowReal_snd]
    ring

/-- First-order Taylor lift `f_d(x₁ + ε x₂) = f(x₁) + ε x₂ f'(x₁)` of a real function
`f : ℝ → ℝ`. -/
@[expose] noncomputable def dualLift (f : ℝ → ℝ) (x : DualNumber ℝ) : DualNumber ℝ :=
  inl (f x.fst) + inr (x.snd * deriv f x.fst)

/-- Unfolding lemma for `dualLift`. -/
theorem dualLift_def (f : ℝ → ℝ) (x : DualNumber ℝ) :
    dualLift f x = inl (f x.fst) + inr (x.snd * deriv f x.fst) :=
  rfl

@[simp]
theorem dualLift_fst (f : ℝ → ℝ) (x : DualNumber ℝ) : (dualLift f x).fst = f x.fst := by
  simp [dualLift]

@[simp]
theorem dualLift_snd (f : ℝ → ℝ) (x : DualNumber ℝ) :
    (dualLift f x).snd = x.snd * deriv f x.fst := by
  simp [dualLift]

@[simp]
theorem dualLift_id (x : DualNumber ℝ) : dualLift id x = x := by
  ext <;> simp [dualLift]

@[simp]
theorem dualLift_const (c : ℝ) (x : DualNumber ℝ) : dualLift (fun _ ↦ c) x = inl c := by
  ext <;> simp [dualLift]

/-- `dualLift Real.exp` coincides with `dualExp`. -/
theorem dualLift_exp_eq (x : DualNumber ℝ) : dualLift Real.exp x = dualExp x := by
  ext <;> simp [dualLift, dualExp, mul_comm]

/-- `dualLift Real.log` coincides with `dualLog`. -/
theorem dualLift_log_eq (x : DualNumber ℝ) : dualLift Real.log x = dualLog x := by
  ext
  · simp [dualLift, dualLog]
  · simp [dualLift, dualLog, Real.deriv_log, div_eq_mul_inv, mul_comm]

end Papers.arxiv_2507_19501
