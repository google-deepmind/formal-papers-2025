module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Bijections Between
   Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs", arXiv:2510.26597,
   https://arxiv.org/abs/2510.26597v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laguerre Generating Series, Laplace Functional, and 1D Fourier Representations

This module develops the Laguerre-type run-refinement polynomials `lagP`, `lagQ`, `lagR`, and
`lagFactor` over `ℚ[X]`, the Laplace polynomial linear functional `laplaceFunctional : ℚ[X] →ₗ[ℚ] ℚ`
mapping `X ^ k ↦ k!`, integer-scaled polynomials `intLagP`, `intLagQ` with integer Laplace
evaluation `intLaplaceEval`, the real Laplace integral identification on `Set.Ioi 0`, and the
1D Fourier integral representations with the Mobius circle bound.

## Main declarations

* `Papers.arxiv_2510_26597.lagP`, `Papers.arxiv_2510_26597.lagQ`,
  `Papers.arxiv_2510_26597.lagR`, `Papers.arxiv_2510_26597.lagFactor`: rational
  Laguerre/Smirnov block polynomials and full derivative/sum API.
* `Papers.arxiv_2510_26597.laplaceFunctional`,
  `Papers.arxiv_2510_26597.laplaceFunctional_prod_lagFactor`: Laplace linear functional and exact
  multi-sum evaluation on products of block polynomials.
* `Papers.arxiv_2510_26597.intLagP`, `Papers.arxiv_2510_26597.intLagQ`,
  `Papers.arxiv_2510_26597.intLaplaceEval`,
  `Papers.arxiv_2510_26597.intLaplaceEval_prod_eq_laplaceFunctional`: cleared-factorial integer
  polynomials and computable list bridge for fast exact table verification.
* `Papers.arxiv_2510_26597.lagPReal`, `Papers.arxiv_2510_26597.lagQReal`,
  `Papers.arxiv_2510_26597.laplaceFunctional_eq_integral`: real evaluations and Laplace integral
  identity.
* `Papers.arxiv_2510_26597.lagPReal_eq_fourierIntegral`,
  `Papers.arxiv_2510_26597.lagQReal_eq_fourierIntegral`,
  `Papers.arxiv_2510_26597.mobiusCircle`,
  `Papers.arxiv_2510_26597.re_mobius_circle`,
  `Papers.arxiv_2510_26597.norm_mobius_circle_le`,
  `Papers.arxiv_2510_26597.abs_lagPReal_le_fourierBound`,
  `Papers.arxiv_2510_26597.abs_lagQReal_le_fourierBound`: 1D Fourier integral representations and
  circle bounds.

## Source correspondence

* Supports exact inclusion-exclusion enumeration in Section 3, Section 6.1, and Tables 1--2, as
  well as the analytic integral framework for
  Section 5 of `arXiv:2510.26597v2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat BigOperators

namespace Papers.arxiv_2510_26597

/-! ### Section 1: Rational Laguerre/Smirnov Block Polynomials -/

/-- Run-refinement polynomial `lagP n` for interior/unconstrained colors, having zero constant term
for `n ≥ 1` and coefficients `(-1) ^ (n - 1 - j) * (n - 1).choose j / (j + 1)!`. -/
noncomputable def lagP (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C (((-1 : ℚ) ^ (n - 1 - j)) * ((n - 1).choose j : ℚ) /
      ((j + 1).factorial : ℚ)) * Polynomial.X ^ (j + 1)

/-- Run-refinement polynomial `lagQ n` for endpoint-constrained colors, equal to `(lagP n)'`. -/
noncomputable def lagQ (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C (((-1 : ℚ) ^ (n - 1 - j)) * ((n - 1).choose j : ℚ) / (j.factorial : ℚ)) *
      Polynomial.X ^ j

/-- Second-order run-refinement polynomial `lagR n = (lagQ n).derivative`. -/
noncomputable def lagR (n : ℕ) : Polynomial ℚ :=
  Polynomial.derivative (lagQ n)

/-- Block polynomial `lagFactor n c` for a color of multiplicity `n` occurring `c` times at the
two prescribed word endpoints. -/
noncomputable def lagFactor (n c : ℕ) : Polynomial ℚ :=
  if n = 0 then (if c = 0 then 1 else 0)
  else if c = 0 then lagP n else if c = 1 then lagQ n else if c = 2 then lagR n else 0

/-- Definitional expansion of `lagP`. -/
theorem lagP_def (n : ℕ) :
    lagP n = ∑ j ∈ Finset.range n,
      Polynomial.C (((-1 : ℚ) ^ (n - 1 - j)) * ((n - 1).choose j : ℚ) /
        ((j + 1).factorial : ℚ)) * Polynomial.X ^ (j + 1) :=
  rfl

/-- Definitional expansion of `lagQ`. -/
theorem lagQ_def (n : ℕ) :
    lagQ n = ∑ j ∈ Finset.range n,
      Polynomial.C (((-1 : ℚ) ^ (n - 1 - j)) * ((n - 1).choose j : ℚ) / (j.factorial : ℚ)) *
        Polynomial.X ^ j :=
  rfl

/-- Definitional expansion of `lagR`. -/
theorem lagR_def (n : ℕ) : lagR n = Polynomial.derivative (lagQ n) :=
  rfl

/-- Definitional expansion of `lagFactor`. -/
theorem lagFactor_def (n c : ℕ) :
    lagFactor n c =
      if n = 0 then (if c = 0 then 1 else 0)
      else if c = 0 then lagP n else if c = 1 then lagQ n else if c = 2 then lagR n else 0 :=
  rfl

/-- Closed-form `k`-th coefficient of `lagP n`. -/
@[simp, grind =]
theorem coeff_lagP (n k : ℕ) :
    (lagP n).coeff k = if 1 ≤ k ∧ k ≤ n then
      (-1 : ℚ) ^ (n - k) * ((n - 1).choose (k - 1) : ℚ) / (k.factorial : ℚ) else 0 := by
  rw [lagP_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [ite_eq_left hk, Finset.sum_eq_single (k - 1)]
    · simp [Nat.sub_add_cancel hk.1, show n - 1 - (k - 1) = n - k by omega]
    · intro j _ hjk; simp [show k ≠ j + 1 by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega : k - 1 < n)) hnot
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show k ≠ j + 1 by omega]

/-- Closed-form `k`-th coefficient of `lagQ n`. -/
@[simp, grind =]
theorem coeff_lagQ (n k : ℕ) :
    (lagQ n).coeff k = if k < n then
      (-1 : ℚ) ^ (n - 1 - k) * ((n - 1).choose k : ℚ) / (k.factorial : ℚ) else 0 := by
  rw [lagQ_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]

/-- Closed-form `k`-th coefficient of `lagR n`. -/
@[simp, grind =]
theorem coeff_lagR (n k : ℕ) :
    (lagR n).coeff k = if k + 1 < n then
      (-1 : ℚ) ^ (n - 2 - k) * ((n - 1).choose (k + 1) : ℚ) / (k.factorial : ℚ) else 0 := by
  rw [lagR_def, Polynomial.coeff_derivative, coeff_lagQ]
  by_cases hk : k + 1 < n
  · rw [ite_eq_left hk, ite_eq_left hk, show n - 1 - (k + 1) = n - 2 - k by omega,
      Nat.factorial_succ]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  · rw [ite_eq_right hk, ite_eq_right hk, zero_mul]

/-- Value of `lagP 0`. -/
@[simp] theorem lagP_zero : lagP 0 = 0 := by simp [lagP_def]
/-- Value of `lagP 1`. -/
@[simp] theorem lagP_one : lagP 1 = Polynomial.X := by simp [lagP_def]
/-- Value of `lagQ 0`. -/
@[simp] theorem lagQ_zero : lagQ 0 = 0 := by simp [lagQ_def]
/-- Value of `lagQ 1`. -/
@[simp] theorem lagQ_one : lagQ 1 = 1 := by simp [lagQ_def]
/-- Value of `lagR 0`. -/
@[simp] theorem lagR_zero : lagR 0 = 0 := by simp [lagR_def]
/-- Value of `lagR 1`. -/
@[simp] theorem lagR_one : lagR 1 = 0 := by simp [lagR_def]
/-- Value of `lagFactor 0 c`. -/
@[simp] theorem lagFactor_zero (c : ℕ) : lagFactor 0 c = if c = 0 then 1 else 0 := by
  rw [lagFactor_def, ite_eq_left rfl]
/-- Value of `lagFactor 1 0`. -/
@[simp] theorem lagFactor_one_zero : lagFactor 1 0 = Polynomial.X := by simp [lagFactor_def]
/-- Value of `lagFactor 1 1`. -/
@[simp] theorem lagFactor_one_one : lagFactor 1 1 = 1 := by simp [lagFactor_def]
/-- Value of `lagFactor 1 2`. -/
@[simp] theorem lagFactor_one_two : lagFactor 1 2 = 0 := by simp [lagFactor_def]

/-- Characterization of `lagFactor n 0` for `n ≠ 0`. -/
theorem lagFactor_zero_of_ne_zero {n : ℕ} (hn : n ≠ 0) : lagFactor n 0 = lagP n := by
  simp [lagFactor_def, hn]

/-- Characterization of `lagFactor n 1` for `n ≠ 0`. -/
theorem lagFactor_one_of_ne_zero {n : ℕ} (hn : n ≠ 0) : lagFactor n 1 = lagQ n := by
  simp [lagFactor_def, hn]

/-- Characterization of `lagFactor n 2` for `n ≠ 0`. -/
theorem lagFactor_two_of_ne_zero {n : ℕ} (hn : n ≠ 0) : lagFactor n 2 = lagR n := by
  simp [lagFactor_def, hn]

/-- Vanishing of `lagFactor n c` for `2 < c`. -/
theorem lagFactor_of_two_lt {n c : ℕ} (hc : 2 < c) : lagFactor n c = 0 := by
  simp [lagFactor_def, show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega]

/-- The formal derivative of `lagP n` is `lagQ n`. -/
theorem derivative_lagP (n : ℕ) : Polynomial.derivative (lagP n) = lagQ n := by
  ext k
  rw [Polynomial.coeff_derivative, coeff_lagP, coeff_lagQ]
  by_cases hk : k < n
  · rw [ite_eq_left ⟨Nat.succ_pos k, hk⟩, ite_eq_left hk, show n - (k + 1) = n - 1 - k by omega,
      Nat.add_sub_cancel, Nat.factorial_succ]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  · rw [ite_eq_right (by omega), ite_eq_right hk, zero_mul]

/-- The formal derivative of `lagQ n` is `lagR n`. -/
theorem derivative_lagQ (n : ℕ) : Polynomial.derivative (lagQ n) = lagR n :=
  rfl

/-- The formal derivative of `lagFactor n 0` is `lagFactor n 1`. -/
theorem derivative_lagFactor_zero (n : ℕ) :
    Polynomial.derivative (lagFactor n 0) = lagFactor n 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [lagFactor_zero_of_ne_zero hn, lagFactor_one_of_ne_zero hn, derivative_lagP]

/-- The formal derivative of `lagFactor n 1` is `lagFactor n 2`. -/
theorem derivative_lagFactor_one (n : ℕ) :
    Polynomial.derivative (lagFactor n 1) = lagFactor n 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [lagFactor_one_of_ne_zero hn, lagFactor_two_of_ne_zero hn, derivative_lagQ]

/-- Every `lagP n` evaluates to `0` at `0`. -/
@[simp] theorem eval_zero_lagP (n : ℕ) : (lagP n).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_lagP]; simp

/-- Constant-term evaluation of `lagQ n` at `0`. -/
@[simp] theorem eval_zero_lagQ (n : ℕ) :
    (lagQ n).eval 0 = if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_lagQ]
  by_cases hn : n = 0 <;> simp [hn, Nat.pos_of_ne_zero]

/-- For `n ≥ 1`, `lagFactor n 0` vanishes at `0`. -/
@[simp] theorem eval_zero_lagFactor_zero {n : ℕ} (hn : 1 ≤ n) : (lagFactor n 0).eval 0 = 0 := by
  rw [lagFactor_zero_of_ne_zero (by omega), eval_zero_lagP]

/-- Recurrence `lagQ (n + 1) = lagP n - lagQ n` for `1 ≤ n`. -/
theorem lagQ_succ {n : ℕ} (hn : 1 ≤ n) : lagQ (n + 1) = lagP n - lagQ n := by
  ext k
  rw [Polynomial.coeff_sub, coeff_lagQ, coeff_lagP, coeff_lagQ]
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : n ≠ 0 := by omega
    have hneg : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      ring
    simp [Nat.pos_of_ne_zero hn0, Nat.succ_pos n, hneg]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hkn : k < n
    · rw [ite_eq_left (Nat.lt_succ_of_lt hkn), ite_eq_left ⟨hk1, hkn.le⟩, ite_eq_left hkn]
      have hch : ((n + 1 - 1).choose k : ℚ) =
          ((n - 1).choose (k - 1) : ℚ) + ((n - 1).choose k : ℚ) := by
        rw [Nat.add_sub_cancel]; exact_mod_cast Nat.choose_eq_choose_pred_add hn hk1
      have hpow : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ (n - 1 - k)) := by
        rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ']; ring
      rw [show n + 1 - 1 - k = n - k by omega, hch, hpow]; ring
    · rcases eq_or_ne k n with rfl | _
      · rw [ite_eq_left (Nat.lt_succ_self k), ite_eq_left ⟨hk1, le_rfl⟩,
          ite_eq_right (lt_irrefl k)]
        simp [Nat.choose_self]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hkn, sub_zero]

/-- Recurrence `lagR (n + 1) = lagQ n - lagR n` for `1 ≤ n`. -/
theorem lagR_succ {n : ℕ} (hn : 1 ≤ n) : lagR (n + 1) = lagQ n - lagR n := by
  rw [lagR_def, lagQ_succ hn, Polynomial.derivative_sub, derivative_lagP, derivative_lagQ]

/-- Alternating binomial-factorial expansion of `lagFactor n c` for `1 ≤ n` and `c ≤ 2`. -/
theorem lagFactor_eq_sum_choose {n c : ℕ} (hn : 1 ≤ n) (hc : c ≤ 2) :
    lagFactor n c =
      ∑ k ∈ Finset.range n,
        if k + c ≤ n then
          Polynomial.C ((-1 : ℚ) ^ k * ((n - 1).choose k : ℚ) /
            ((n - c - k).factorial : ℚ)) * Polynomial.X ^ (n - c - k)
        else 0 := by
  have hn0 : n ≠ 0 := by omega
  conv_rhs => rw [← Finset.sum_range_reflect _ n]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · rw [lagFactor_zero_of_ne_zero hn0, lagP_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [ite_eq_left (by omega), show n - 0 - (n - 1 - j) = j + 1 by omega,
      Nat.choose_symm (by omega)]
  · rw [lagFactor_one_of_ne_zero hn0, lagQ_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [ite_eq_left (by omega), show n - 1 - (n - 1 - j) = j by omega,
      Nat.choose_symm (by omega)]
  · rw [lagFactor_two_of_ne_zero hn0, lagR_def, lagQ_def, Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [Polynomial.derivative_C_mul_X_pow]
    by_cases hj0 : j = 0
    · subst hj0; rw [ite_eq_right (by omega)]; simp
    · rw [ite_eq_left (by omega), show n - 2 - (n - 1 - j) = j - 1 by omega,
        Nat.choose_symm (by omega)]
      congr 2
      have hjf : ((j - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hjq : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
      rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]; push_cast; field_simp

/-! ### Section 2: Laplace Linear Functional and Integer-Scaled Polynomial Evaluation -/

/-- The Laplace linear functional on `ℚ[X]` sending `X ^ k ↦ k!`. -/
noncomputable def laplaceFunctional : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun p := p.sum fun k a ↦ a * (k.factorial : ℚ)
  map_add' p q := by rw [Polynomial.sum_add_index] <;> simp [add_mul]
  map_smul' c p := by
    dsimp
    rw [Polynomial.sum_smul_index _ _ _ (fun _ ↦ by simp)]
    simp_rw [Polynomial.sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Definitional expansion of `laplaceFunctional`. -/
theorem laplaceFunctional_def (p : Polynomial ℚ) :
    laplaceFunctional p = p.sum fun k a ↦ a * (k.factorial : ℚ) :=
  rfl

/-- `laplaceFunctional` evaluated on `C c * X ^ k`. -/
@[simp]
theorem laplaceFunctional_C_mul_X_pow (c : ℚ) (k : ℕ) :
    laplaceFunctional (Polynomial.C c * Polynomial.X ^ k) = c * (k.factorial : ℚ) := by
  rw [laplaceFunctional_def, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
  simp

/-- `laplaceFunctional` maps `X ^ k` to `k!`. -/
@[simp, grind =]
theorem laplaceFunctional_X_pow (k : ℕ) :
    laplaceFunctional (Polynomial.X ^ k) = (k.factorial : ℚ) := by
  simpa using laplaceFunctional_C_mul_X_pow 1 k

/-- `laplaceFunctional` maps constant polynomials `C c` to `c`. -/
@[simp] theorem laplaceFunctional_C (c : ℚ) : laplaceFunctional (Polynomial.C c) = c := by
  simpa using laplaceFunctional_C_mul_X_pow c 0

/-- `laplaceFunctional` maps `X` to `1`. -/
@[simp] theorem laplaceFunctional_X : laplaceFunctional Polynomial.X = 1 := by
  simpa using laplaceFunctional_X_pow 1

/-- Range-sum formula for `laplaceFunctional p`. -/
theorem laplaceFunctional_eq_sum_range (p : Polynomial ℚ) :
    laplaceFunctional p =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (k.factorial : ℚ) := by
  rw [laplaceFunctional_def, Polynomial.sum]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)))) ?_
  exact fun k _ hkn ↦ by rw [Polynomial.notMem_support_iff.mp hkn, zero_mul]

/-- Integration-by-parts identity for `laplaceFunctional` on polynomial derivatives. -/
theorem laplaceFunctional_derivative (p : Polynomial ℚ) :
    laplaceFunctional (Polynomial.derivative p) = laplaceFunctional p - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add]; linarith
  | monomial k a =>
    rw [Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, laplaceFunctional_C_mul_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero j), mul_zero, sub_zero, Nat.factorial_succ]
      push_cast; ring

/-- Vanishing of `laplaceFunctional (lagQ n)` for `n ≥ 2`. -/
theorem laplaceFunctional_lagQ_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    laplaceFunctional (lagQ n) = 0 := by
  rw [lagQ_def, map_sum]
  have hterm : ∀ j ∈ Finset.range n,
      laplaceFunctional (Polynomial.C (((-1 : ℚ) ^ (n - 1 - j)) * ((n - 1).choose j : ℚ) /
        (j.factorial : ℚ)) * Polynomial.X ^ j) =
      (-1 : ℚ) ^ (n - 1 - j) * ((n - 1).choose j : ℚ) := fun j _ ↦ by
    rw [laplaceFunctional_C_mul_X_pow]
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hbinom := add_pow (1 : ℚ) (-1 : ℚ) (n - 1)
  simp only [add_neg_cancel, zero_pow (by omega : n - 1 ≠ 0), one_pow, one_mul] at hbinom
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq]
  rw [Finset.sum_congr rfl (fun j _ ↦ by rw [Nat.add_sub_cancel]), ← hbinom]

/-- Vanishing of `laplaceFunctional (lagP n)` for `n ≥ 2`. -/
theorem laplaceFunctional_lagP_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    laplaceFunctional (lagP n) = 0 := by
  have h := laplaceFunctional_derivative (lagP n)
  rwa [derivative_lagP, eval_zero_lagP, sub_zero, laplaceFunctional_lagQ_eq_zero hn, eq_comm] at h

/-- Exact alternating multi-sum formula for `laplaceFunctional (∏ i, lagFactor (a i) (c i))`
when `1 ≤ a i` and `c i ≤ 2` for every `i : Fin m`. -/
theorem laplaceFunctional_prod_lagFactor {m : ℕ} {a c : Fin m → ℕ}
    (ha : ∀ i, 1 ≤ a i) (hc : ∀ i, c i ≤ 2) :
    (laplaceFunctional (∏ i, lagFactor (a i) (c i)) : ℚ) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i)),
        if ∀ i, k i + c i ≤ a i then
          (-1 : ℚ) ^ (∑ i, k i) * (∏ i, ((a i - 1).choose (k i) : ℚ)) *
            ((∑ i, (a i - c i - k i)).factorial : ℚ) /
            (∏ i, ((a i - c i - k i).factorial : ℚ))
        else 0 := by
  let term : Fin m → ℕ → Polynomial ℚ := fun i k ↦
    if k + c i ≤ a i then Polynomial.C ((-1 : ℚ) ^ k * ((a i - 1).choose k : ℚ) /
      ((a i - c i - k).factorial : ℚ)) * Polynomial.X ^ (a i - c i - k) else 0
  have hprod : (∏ i : Fin m, lagFactor (a i) (c i)) =
      ∑ k ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.range (a i)), ∏ i, term i (k i) := by
    calc ∏ i : Fin m, lagFactor (a i) (c i)
        = ∏ i : Fin m, ∑ k ∈ Finset.range (a i), term i k :=
          Finset.prod_congr rfl fun i _ ↦ lagFactor_eq_sum_choose (ha i) (hc i)
      _ = _ := Finset.prod_univ_sum (fun i ↦ Finset.range (a i)) term
  rw [hprod, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : ∀ i, k i + c i ≤ a i
  · rw [ite_eq_left hk]
    have hfactor : ∀ i : Fin m, term i (k i) =
        Polynomial.C ((-1 : ℚ) ^ k i * ((a i - 1).choose (k i) : ℚ) /
          ((a i - c i - k i).factorial : ℚ)) * Polynomial.X ^ (a i - c i - k i) :=
      fun i ↦ ite_eq_left (hk i)
    simp_rw [hfactor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      laplaceFunctional_C_mul_X_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  · rw [ite_eq_right hk]
    push Not at hk; obtain ⟨i₀, hi₀⟩ := hk
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (Nat.not_le.mpr hi₀)), map_zero]

/-- Integer-scaled polynomial `intLagP n` representing `n! * lagP n` in `ℤ[X]`. -/
noncomputable def intLagP (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C ((-1 : ℤ) ^ (n - 1 - j) *
      (((n.factorial / (j + 1).factorial) * (n - 1).choose j : ℕ) : ℤ)) *
      Polynomial.X ^ (j + 1)

/-- Integer-scaled polynomial `intLagQ n` representing `n! * lagQ n` in `ℤ[X]`. -/
noncomputable def intLagQ (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C ((-1 : ℤ) ^ (n - 1 - j) *
      (((n.factorial / j.factorial) * (n - 1).choose j : ℕ) : ℤ)) *
      Polynomial.X ^ j

/-- Integer Laplace evaluation functional on `ℤ[X]` sending `X ^ k ↦ (k! : ℤ)`. -/
noncomputable def intLaplaceEval (p : Polynomial ℤ) : ℤ :=
  p.sum fun k a ↦ a * (k.factorial : ℤ)

/-- Definitional expansion of `intLagP`. -/
theorem intLagP_def (n : ℕ) :
    intLagP n = ∑ j ∈ Finset.range n,
      Polynomial.C ((-1 : ℤ) ^ (n - 1 - j) *
        (((n.factorial / (j + 1).factorial) * (n - 1).choose j : ℕ) : ℤ)) *
        Polynomial.X ^ (j + 1) :=
  rfl

/-- Definitional expansion of `intLagQ`. -/
theorem intLagQ_def (n : ℕ) :
    intLagQ n = ∑ j ∈ Finset.range n,
      Polynomial.C ((-1 : ℤ) ^ (n - 1 - j) *
        (((n.factorial / j.factorial) * (n - 1).choose j : ℕ) : ℤ)) *
        Polynomial.X ^ j :=
  rfl

/-- Definitional expansion of `intLaplaceEval`. -/
theorem intLaplaceEval_def (p : Polynomial ℤ) :
    intLaplaceEval p = p.sum fun k a ↦ a * (k.factorial : ℤ) :=
  rfl

/-- Rational scalar cast of `intLagP n` equals `C (n! : ℚ) * lagP n`. -/
theorem map_intLagP (n : ℕ) :
    (intLagP n).map (Int.castRingHom ℚ) = Polynomial.C (n.factorial : ℚ) * lagP n := by
  rw [intLagP_def, lagP_def, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdvd : (j + 1).factorial ∣ n.factorial :=
    Nat.factorial_dvd_factorial (Finset.mem_range.mp hj)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eq_intCast,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_div_charZero hdvd, ← mul_assoc (Polynomial.C (n.factorial : ℚ)), ← Polynomial.C_mul]
  congr 2; ring

/-- Rational scalar cast of `intLagQ n` equals `C (n! : ℚ) * lagQ n`. -/
theorem map_intLagQ (n : ℕ) :
    (intLagQ n).map (Int.castRingHom ℚ) = Polynomial.C (n.factorial : ℚ) * lagQ n := by
  rw [intLagQ_def, lagQ_def, Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdvd : j.factorial ∣ n.factorial :=
    Nat.factorial_dvd_factorial (Finset.mem_range.mp hj).le
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eq_intCast,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_div_charZero hdvd, ← mul_assoc (Polynomial.C (n.factorial : ℚ)), ← Polynomial.C_mul]
  congr 2; ring

/-- Compatibility of `intLaplaceEval` with `laplaceFunctional` under `Int.castRingHom ℚ`. -/
theorem intLaplaceEval_map_intCast (p : Polynomial ℤ) :
    (intLaplaceEval p : ℚ) = laplaceFunctional (p.map (Int.castRingHom ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : intLaplaceEval (p + q) = intLaplaceEval p + intLaplaceEval q := by
      rw [intLaplaceEval_def, Polynomial.sum_add_index] <;> simp [add_mul, intLaplaceEval_def]
    rw [hadd, Int.cast_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k a =>
    rw [intLaplaceEval_def, Polynomial.sum_monomial_index a _ (by simp),
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eq_intCast, laplaceFunctional_C_mul_X_pow]
    push_cast; rfl

/-- General factorial-cleared integer Laplace identity for `lagQ n ^ a * lagP n ^ b`. -/
theorem intLaplaceEval_pow_mul_pow_eq_laplaceFunctional (n a b : ℕ) :
    ((n.factorial : ℚ) ^ (a + b)) * laplaceFunctional (lagQ n ^ a * lagP n ^ b) =
      (intLaplaceEval (intLagQ n ^ a * intLagP n ^ b) : ℚ) := by
  rw [intLaplaceEval_map_intCast, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    map_intLagQ, map_intLagP, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
  have hring : (Polynomial.C ((n.factorial : ℚ) ^ a) * lagQ n ^ a) *
      (Polynomial.C ((n.factorial : ℚ) ^ b) * lagP n ^ b) =
      ((n.factorial : ℚ) ^ (a + b)) • (lagQ n ^ a * lagP n ^ b) := by
    rw [Polynomial.smul_eq_C_mul, pow_add, Polynomial.C_mul]; ring
  rw [hring, map_smul, smul_eq_mul]

/-- Factorial-cleared integer Laplace identity for `lagQ n ^ 2 * lagP n ^ (m - 2)` (`2 ≤ m`). -/
theorem intLaplaceEval_prod_eq_laplaceFunctional (n m : ℕ) (hm : 2 ≤ m) :
    ((n.factorial : ℚ) ^ m) * laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2)) =
      (intLaplaceEval (intLagQ n ^ 2 * intLagP n ^ (m - 2)) : ℚ) := by
  have h := intLaplaceEval_pow_mul_pow_eq_laplaceFunctional n 2 (m - 2)
  rwa [show 2 + (m - 2) = m by omega] at h

/-- Evaluates an integer coefficient list `[a₀, a₁, ...]` to a polynomial in `ℤ[X]`. -/
noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * polyOfList l

/-- Computable addition of coefficient lists over `ℤ`. -/
def listAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

/-- Computable multiplication of coefficient lists over `ℤ`. -/
def listMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => listAdd (ys.map (x * ·)) (0 :: listMul xs ys)

/-- Computable exponentiation of a coefficient list over `ℤ`. -/
def listPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => listMul xs (listPow xs k)

/-- Computable shifted Laplace evaluation on a coefficient list over `ℤ`. -/
def listLaplaceEvalAux (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a * (k.factorial : ℤ) + listLaplaceEvalAux (k + 1) as

/-- Computable Laplace evaluation on a coefficient list over `ℤ`. -/
def listLaplaceEval (l : List ℤ) : ℤ := listLaplaceEvalAux 0 l

/-- Computable coefficient list for `intLagP n`. -/
def intLagPList (n : ℕ) : List ℤ :=
  0 :: List.ofFn (fun j : Fin n ↦ (-1 : ℤ) ^ (n - 1 - j.1) *
    (((n.factorial / (j.1 + 1).factorial) * (n - 1).choose j.1 : ℕ) : ℤ))

/-- Computable coefficient list for `intLagQ n`. -/
def intLagQList (n : ℕ) : List ℤ :=
  List.ofFn (fun j : Fin n ↦ (-1 : ℤ) ^ (n - 1 - j.1) *
    (((n.factorial / j.1.factorial) * (n - 1).choose j.1 : ℕ) : ℤ))

private lemma polyOfList_listAdd (xs ys : List ℤ) :
    polyOfList (listAdd xs ys) = polyOfList xs + polyOfList ys := by
  induction xs generalizing ys with
  | nil => simp [listAdd, polyOfList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listAdd, polyOfList]
    | cons y ys => simp only [listAdd, polyOfList, map_add, ih]; ring

private lemma polyOfList_map_mul (c : ℤ) (xs : List ℤ) :
    polyOfList (xs.map (c * ·)) = Polynomial.C c * polyOfList xs := by
  induction xs with
  | nil => simp [polyOfList]
  | cons x xs ih => simp only [List.map_cons, polyOfList, map_mul, ih]; ring

private lemma polyOfList_listMul (xs ys : List ℤ) :
    polyOfList (listMul xs ys) = polyOfList xs * polyOfList ys := by
  induction xs with
  | nil => simp [listMul, polyOfList]
  | cons x xs ih =>
    simp only [listMul, polyOfList_listAdd, polyOfList_map_mul, polyOfList, map_zero, zero_add,
      ih]; ring

private lemma polyOfList_listPow (xs : List ℤ) (k : ℕ) :
    polyOfList (listPow xs k) = polyOfList xs ^ k := by
  induction k with
  | zero => simp [listPow, polyOfList]
  | succ k ih => simp [listPow, polyOfList_listMul, ih, pow_succ']

private lemma intLaplaceEval_X_pow_mul_polyOfList (k : ℕ) (l : List ℤ) :
    intLaplaceEval (Polynomial.X ^ k * polyOfList l) = listLaplaceEvalAux k l := by
  induction l generalizing k with
  | nil => simp [polyOfList, listLaplaceEvalAux, intLaplaceEval_def]
  | cons a as ih =>
    have hadd : ∀ p q : Polynomial ℤ,
        intLaplaceEval (p + q) = intLaplaceEval p + intLaplaceEval q := fun p q ↦ by
      apply Int.cast_injective (α := ℚ)
      simp only [intLaplaceEval_map_intCast, Polynomial.map_add, map_add, Int.cast_add]
    have h1 : intLaplaceEval (Polynomial.X ^ k * Polynomial.C a) = a * (k.factorial : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      rw [intLaplaceEval_map_intCast, mul_comm (Polynomial.X ^ k), Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eq_intCast,
        laplaceFunctional_C_mul_X_pow]
      push_cast; rfl
    simp only [polyOfList, mul_add, hadd, listLaplaceEvalAux, h1,
      show Polynomial.X ^ k * (Polynomial.X * polyOfList as) =
        Polynomial.X ^ (k + 1) * polyOfList as by rw [pow_succ, mul_assoc], ih (k + 1)]

private lemma polyOfList_ofFn (n : ℕ) (f : ℕ → ℤ) :
    polyOfList (List.ofFn (fun j : Fin n ↦ f j.1)) =
      ∑ j ∈ Finset.range n, Polynomial.C (f j) * Polynomial.X ^ j := by
  induction n generalizing f with
  | zero => simp [polyOfList]
  | succ n ih =>
    rw [List.ofFn_succ, polyOfList]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [ih (fun k ↦ f (k + 1)), Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, add_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring

/-- Exact reduction of `intLaplaceEval (intLagQ n ^ a * intLagP n ^ b)` to computable `List ℤ`
arithmetic. -/
theorem intLaplaceEval_pow_mul_pow_eq_list (n a b : ℕ) :
    intLaplaceEval (intLagQ n ^ a * intLagP n ^ b) =
      listLaplaceEval (listMul (listPow (intLagQList n) a) (listPow (intLagPList n) b)) := by
  let fP : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (n - 1 - j) *
    (((n.factorial / (j + 1).factorial) * (n - 1).choose j : ℕ) : ℤ)
  let fQ : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (n - 1 - j) *
    (((n.factorial / j.factorial) * (n - 1).choose j : ℕ) : ℤ)
  have hp : intLagP n = polyOfList (intLagPList n) := by
    rw [intLagPList, polyOfList, map_zero, zero_add, show (List.ofFn fun j : Fin n ↦
      (-1 : ℤ) ^ (n - 1 - j.1) *
        (((n.factorial / (j.1 + 1).factorial) * (n - 1).choose j.1 : ℕ) : ℤ)) =
      List.ofFn fun j : Fin n ↦ fP j.1 from rfl, polyOfList_ofFn, intLagP_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [fP]; rw [pow_succ']; ring
  have hq : intLagQ n = polyOfList (intLagQList n) := by
    rw [intLagQList, show (List.ofFn fun j : Fin n ↦ (-1 : ℤ) ^ (n - 1 - j.1) *
      (((n.factorial / j.1.factorial) * (n - 1).choose j.1 : ℕ) : ℤ)) =
      List.ofFn fun j : Fin n ↦ fQ j.1 from rfl, polyOfList_ofFn, intLagQ_def]
  rw [hq, hp, ← polyOfList_listPow, ← polyOfList_listPow, ← polyOfList_listMul,
    ← one_mul (polyOfList _), ← pow_zero Polynomial.X, intLaplaceEval_X_pow_mul_polyOfList,
    listLaplaceEval]

/-! ### Section 3: Real Laplace Integral Connection -/

/-- Real evaluation of `lagP n` at `t : ℝ`. -/
noncomputable def lagPReal (n : ℕ) (t : ℝ) : ℝ :=
  Polynomial.eval t ((lagP n).map (Rat.castHom ℝ))

/-- Real evaluation of `lagQ n` at `t : ℝ`. -/
noncomputable def lagQReal (n : ℕ) (t : ℝ) : ℝ :=
  Polynomial.eval t ((lagQ n).map (Rat.castHom ℝ))

/-- Definitional expansion of `lagPReal`. -/
theorem lagPReal_def (n : ℕ) (t : ℝ) :
    lagPReal n t = Polynomial.eval t ((lagP n).map (Rat.castHom ℝ)) := rfl

/-- Definitional expansion of `lagQReal`. -/
theorem lagQReal_def (n : ℕ) (t : ℝ) :
    lagQReal n t = Polynomial.eval t ((lagQ n).map (Rat.castHom ℝ)) := rfl

/-- Explicit sum representation of `lagPReal n t`. -/
theorem lagPReal_eq_sum (n : ℕ) (t : ℝ) :
    lagPReal n t = ∑ j ∈ Finset.range n,
      ((-1 : ℝ) ^ (n - 1 - j) * ((n - 1).choose j : ℝ) / ((j + 1).factorial : ℝ)) *
        t ^ (j + 1) := by
  rw [lagPReal_def, lagP_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Rat.coe_castHom]
  push_cast; rfl

/-- Explicit sum representation of `lagQReal n t`. -/
theorem lagQReal_eq_sum (n : ℕ) (t : ℝ) :
    lagQReal n t = ∑ j ∈ Finset.range n,
      ((-1 : ℝ) ^ (n - 1 - j) * ((n - 1).choose j : ℝ) / (j.factorial : ℝ)) * t ^ j := by
  rw [lagQReal_def, lagQ_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Rat.coe_castHom]
  push_cast; rfl

/-- Value of `lagPReal 0 t`. -/
@[simp] theorem lagPReal_zero (t : ℝ) : lagPReal 0 t = 0 := by simp [lagPReal_def]
/-- Value of `lagPReal 1 t`. -/
@[simp] theorem lagPReal_one (t : ℝ) : lagPReal 1 t = t := by simp [lagPReal_def]
/-- Value of `lagQReal 0 t`. -/
@[simp] theorem lagQReal_zero (t : ℝ) : lagQReal 0 t = 0 := by simp [lagQReal_def]
/-- Value of `lagQReal 1 t`. -/
@[simp] theorem lagQReal_one (t : ℝ) : lagQReal 1 t = 1 := by simp [lagQReal_def]

/-- `lagPReal n` vanishes at `0`. -/
@[simp] theorem lagPReal_eval_zero (n : ℕ) : lagPReal n 0 = 0 := by
  rw [lagPReal_def]; simp

/-- Continuity of `lagPReal n`. -/
theorem continuous_lagPReal (n : ℕ) : Continuous (lagPReal n) := by
  rw [show lagPReal n = fun t ↦ Polynomial.eval t ((lagP n).map (Rat.castHom ℝ)) from rfl]
  exact ((lagP n).map (Rat.castHom ℝ)).continuous

/-- Continuity of `lagQReal n`. -/
theorem continuous_lagQReal (n : ℕ) : Continuous (lagQReal n) := by
  rw [show lagQReal n = fun t ↦ Polynomial.eval t ((lagQ n).map (Rat.castHom ℝ)) from rfl]
  exact ((lagQ n).map (Rat.castHom ℝ)).continuous

private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ k) (Set.Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  dsimp only; rw [Real.rpow_one, Real.rpow_natCast, mul_comm]

private lemma integral_exp_neg_mul_pow (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ k = (k.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 1) (q := (k : ℝ)) one_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have heq : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ k =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (k : ℝ) * Real.exp (-t ^ (1 : ℝ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Real.rpow_one, Real.rpow_natCast, mul_comm]
  rw [heq, h]
  simp_rw [div_one]
  rw [one_mul, Real.Gamma_nat_eq_factorial]

private lemma integrableOn_exp_neg_mul_eval_Ioi (p : Polynomial ℚ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * Polynomial.eval t (p.map (Rat.castHom ℝ))) (Set.Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, Polynomial.map_add, Polynomial.eval_add, mul_add]
  | monomial k a =>
    refine ((integrableOn_exp_neg_mul_pow k).const_mul (a : ℝ)).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Rat.coe_castHom]; ring

/-- Exact identification of `laplaceFunctional p` with the real Laplace integral on `(0, ∞)`. -/
theorem laplaceFunctional_eq_integral (p : Polynomial ℚ) :
    (laplaceFunctional p : ℝ) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Polynomial.eval t (p.map (Rat.castHom ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) * Polynomial.eval t ((p + q).map (Rat.castHom ℝ)) =
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) * Polynomial.eval t (p.map (Rat.castHom ℝ)) +
            Real.exp (-t) * Polynomial.eval t (q.map (Rat.castHom ℝ))) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp only [Polynomial.map_add, Polynomial.eval_add, mul_add]
    rw [map_add, Rat.cast_add, hp, hq, hcongr,
      MeasureTheory.integral_add (integrableOn_exp_neg_mul_eval_Ioi p)
        (integrableOn_exp_neg_mul_eval_Ioi q)]
  | monomial k a =>
    have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) * Polynomial.eval t ((Polynomial.monomial k a).map (Rat.castHom ℝ)) =
        ∫ t in Set.Ioi (0 : ℝ), (a : ℝ) * (Real.exp (-t) * t ^ k) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Rat.coe_castHom]; ring
    rw [← Polynomial.C_mul_X_pow_eq_monomial, laplaceFunctional_C_mul_X_pow,
      Polynomial.C_mul_X_pow_eq_monomial, hcongr, MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_pow]
    push_cast; rfl

/-- Integrability of `t ↦ Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)` on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sq_lagQReal_mul_pow_lagPReal (m n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2)) (Set.Ioi 0) :=
  (integrableOn_exp_neg_mul_eval_Ioi (lagQ n ^ 2 * lagP n ^ (m - 2))).congr_fun
    (fun t _ ↦ by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
        lagPReal_def, lagQReal_def]; ring)
    measurableSet_Ioi

/-- General Laplace integral representation for `laplaceFunctional (lagQ n ^ a * lagP n ^ b)`. -/
theorem laplaceFunctional_pow_lagQ_mul_pow_lagP_eq_integral (a b n : ℕ) :
    (laplaceFunctional (lagQ n ^ a * lagP n ^ b) : ℝ) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * lagQReal n t ^ a * lagPReal n t ^ b := by
  rw [laplaceFunctional_eq_integral]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
    lagPReal_def, lagQReal_def]
  ring

/-- Laplace integral representation for `lagQ n ^ 2 * lagP n ^ (m - 2)` (`2 ≤ m`). -/
theorem laplaceFunctional_sq_lagQ_mul_pow_lagP_eq_integral (m n : ℕ) (hm : 2 ≤ m) :
    (laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2)) : ℝ) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * lagQReal n t ^ 2 * lagPReal n t ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Nat.add_sub_cancel_left]
  exact laplaceFunctional_pow_lagQ_mul_pow_lagP_eq_integral 2 k n

/-! ### Section 4: 1D Fourier Integral Representations and Mobius Circle Bounds -/

private lemma norm_r_mul_cexp {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma one_sub_le_norm_one_add_r_cexp {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    1 - r ≤ ‖1 + (r : ℂ) * Complex.exp (θ * Complex.I)‖ := by
  simpa only [norm_one, norm_neg, norm_r_mul_cexp hr0 θ, sub_neg_eq_add] using
    norm_sub_norm_le (1 : ℂ) (-((r : ℂ) * Complex.exp (θ * Complex.I)))

private lemma one_add_r_cexp_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 + (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
  norm_ne_zero_iff.mp
    (lt_of_lt_of_le (sub_pos.mpr hr1) (one_sub_le_norm_one_add_r_cexp hr0 θ)).ne'

private lemma continuous_mobiusCircle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : ℝ ↦
      ((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) :=
  (continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))).div
    (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))))
    (one_add_r_cexp_ne_zero hr0 hr1)

private lemma geom_neg_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    (Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * z ^ k‖) ∧
      (1 + z)⁻¹ = ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k := by
  have hnorm : Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * z ^ k‖ := by
    have : (fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * z ^ k‖) = fun k : ℕ ↦ ‖z‖ ^ k := by
      ext k; simp [norm_pow]
    rw [this]; exact summable_geometric_of_lt_one (norm_nonneg z) hz
  have hsum := tsum_geometric_of_norm_lt_one (by simpa only [norm_neg] using hz : ‖-z‖ < 1)
  rw [sub_neg_eq_add] at hsum
  refine ⟨hnorm, ?_⟩
  rw [← hsum]
  exact tsum_congr fun k ↦ by rw [neg_eq_neg_one_mul, mul_pow]

private lemma inv_one_add_pow_hasSum (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * ((j + k).choose k : ℂ) * z ^ k‖) ∧
      (1 + z)⁻¹ ^ (j + 1) = ∑' k : ℕ, (-1 : ℂ) ^ k * ((j + k).choose k : ℂ) * z ^ k := by
  obtain ⟨h0_norm, h0_sum⟩ := geom_neg_hasSum hz
  induction j with
  | zero => refine ⟨by simpa using h0_norm, by simpa using h0_sum⟩
  | succ j ih =>
    rcases ih with ⟨ih_norm, ih_sum⟩
    have hcauchy : ∀ k : ℕ, ∑ ab ∈ Finset.antidiagonal k,
        ((-1 : ℂ) ^ ab.1 * ((j + ab.1).choose ab.1 : ℂ) * z ^ ab.1) *
          ((-1 : ℂ) ^ ab.2 * z ^ ab.2) =
        (-1 : ℂ) ^ k * (((j + 1 + k).choose k : ℕ) : ℂ) * z ^ k := by
      intro k
      have hterm : ∀ ab ∈ Finset.antidiagonal k,
          ((-1 : ℂ) ^ ab.1 * ((j + ab.1).choose ab.1 : ℂ) * z ^ ab.1) *
            ((-1 : ℂ) ^ ab.2 * z ^ ab.2) =
          ((-1 : ℂ) ^ k * z ^ k) * ((j + ab.1).choose j : ℂ) := by
        intro ab hab
        have hsum_ab : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
        have hch : (j + ab.1).choose ab.1 = (j + ab.1).choose j := by
          rw [← Nat.choose_symm (Nat.le_add_right j ab.1), Nat.add_sub_cancel_left]
        rw [hch]
        calc ((-1 : ℂ) ^ ab.1 * ((j + ab.1).choose j : ℂ) * z ^ ab.1) *
              ((-1 : ℂ) ^ ab.2 * z ^ ab.2)
            = ((-1 : ℂ) ^ (ab.1 + ab.2) * z ^ (ab.1 + ab.2)) * ((j + ab.1).choose j : ℂ) := by
              rw [pow_add, pow_add]; ring
          _ = _ := by rw [hsum_ab]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum,
        ← Finset.Nat.sum_antidiagonal_swap]
      dsimp only [Prod.swap]
      rw [Finset.sum_antidiagonal_choose_add,
        Nat.choose_symm_of_eq_add (show j + k + 1 = (j + 1) + k by omega),
        show j + k + 1 = j + 1 + k by omega]
      ring
    refine ⟨?_, ?_⟩
    · refine (summable_norm_sum_mul_antidiagonal_of_summable_norm ih_norm h0_norm).congr fun k ↦ ?_
      rw [hcauchy]
    · rw [pow_succ, ih_sum, h0_sum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        ih_norm h0_norm]
      exact tsum_congr hcauchy

private lemma intervalIntegral_cexp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast; ring
  · rw [ite_eq_right hk]
    have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * θ * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * θ) := funext fun θ ↦ by ring_nf
    rw [heq, integral_exp_mul_complex hc, Complex.ofReal_neg,
      show ((k : ℂ) * Complex.I) * Real.pi =
        ((k : ℂ) * Complex.I) * (-Real.pi) + (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma integral_eq_tsum_of_norm_le_const {a b : ℝ} {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    {C : ℕ → ℝ} (hF_cont : ∀ k, Continuous (F k)) (h_bound : ∀ k θ, ‖F k θ‖ ≤ C k)
    (hC_sum : Summable C) (h_lim : ∀ θ, HasSum (fun k ↦ F k θ) (f θ)) :
    ∫ θ in a..b, f θ = ∑' k : ℕ, ∫ θ in a..b, F k θ :=
  ((intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ C k)
    (fun k ↦ (hF_cont k).aestronglyMeasurable)
    (fun k ↦ Filter.Eventually.of_forall fun θ _ ↦ h_bound k θ)
    (Filter.Eventually.of_forall fun _ _ ↦ hC_sum) intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ ↦ h_lim θ)).tsum_eq).symm

private lemma fourierIntegral_mobius_pow (j : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in (-Real.pi)..Real.pi,
        (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
          (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I) =
      if j < n then
        (-1 : ℂ) ^ (n - 1 - j) * ((n - 1).choose j : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ)
      else 0 := by
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    (-1 : ℂ) ^ k * ((j + k).choose k : ℂ) * (r : ℂ) ^ (j + 1 + k) *
      Complex.exp ((((j : ℤ) + 1 + (k : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ * Complex.I)
  have hF_cont : ∀ k, Continuous (F k) := fun k ↦
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have h_bound : ∀ k θ, ‖F k θ‖ ≤ r ^ (j + 1) * (((j + k).choose k : ℝ) * r ^ k) := fun k θ ↦ by
    have hre : ((((j : ℤ) + 1 + (k : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ * Complex.I).re = 0 := by simp
    simp only [F, Complex.norm_mul, Complex.norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp, hre, Real.exp_zero, mul_one, pow_add]
    ring_nf; exact le_rfl
  have hC_sum : Summable fun k ↦ r ^ (j + 1) * (((j + k).choose k : ℝ) * r ^ k) := by
    have hz : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
    refine ((inv_one_add_pow_hasSum j hz).1.congr fun k ↦ ?_).mul_left _
    simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have h_lim : ∀ θ : ℝ, HasSum (fun k ↦ F k θ)
      ((((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
        (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I)) := by
    intro θ
    set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
    have hz : ‖z‖ < 1 := by rw [norm_r_mul_cexp hr0.le θ]; exact hr1
    rcases inv_one_add_pow_hasSum j hz with ⟨hnorm_s, hsum_s⟩
    have hmul := (hsum_s ▸ hnorm_s.of_norm.hasSum).mul_right
      (z ^ (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I))
    have hlhs : (fun k : ℕ ↦ ((-1 : ℂ) ^ k * ((j + k).choose k : ℂ) * z ^ k) *
        (z ^ (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I))) = fun k ↦ F k θ := by
      ext k; dsimp only [F, z]
      simp only [mul_pow, ← Complex.exp_nat_mul]
      calc (-1 : ℂ) ^ k * ↑((j + k).choose k) *
            ((r : ℂ) ^ k * Complex.exp (↑k * (↑θ * Complex.I))) *
            ((r : ℂ) ^ (j + 1) * Complex.exp (↑(j + 1) * (↑θ * Complex.I)) *
              Complex.exp (-↑n * ↑θ * Complex.I))
          = (-1 : ℂ) ^ k * ↑((j + k).choose k) * (r : ℂ) ^ (j + 1 + k) *
              (Complex.exp (↑k * (↑θ * Complex.I)) * Complex.exp (↑(j + 1) * (↑θ * Complex.I)) *
                Complex.exp (-↑n * ↑θ * Complex.I)) := by rw [pow_add]; ring
        _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 3; push_cast; ring
    have hrhs : (1 + z)⁻¹ ^ (j + 1) * (z ^ (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I)) =
        (z / (1 + z)) ^ (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I) := by
      rw [← mul_assoc, ← mul_pow, mul_comm (1 + z)⁻¹, div_eq_mul_inv]
    rwa [hlhs, hrhs] at hmul
  rw [integral_eq_tsum_of_norm_le_const hF_cont h_bound hC_sum h_lim]
  have hint_k : ∀ k : ℕ, ∫ θ in (-Real.pi)..Real.pi, F k θ =
      (-1 : ℂ) ^ k * ((j + k).choose k : ℂ) * (r : ℂ) ^ (j + 1 + k) *
        (if ((j : ℤ) + 1 + (k : ℤ) - (n : ℤ) = 0) then (2 * Real.pi : ℂ) else 0) := fun k ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_int_mul_I]
  rw [tsum_congr hint_k]
  by_cases hj : j < n
  · rw [ite_eq_left hj, tsum_eq_single (n - 1 - j)]
    · have hch : (j + (n - 1 - j)).choose (n - 1 - j) = (n - 1).choose j := by
        rw [show j + (n - 1 - j) = n - 1 by omega]; exact Nat.choose_symm (by omega)
      rw [ite_eq_left (by omega : (j : ℤ) + 1 + ↑(n - 1 - j) - ↑n = 0),
        show j + 1 + (n - 1 - j) = n by omega, hch]
    · exact fun k hk ↦ by simp [show (j : ℤ) + 1 + (k : ℤ) - (n : ℤ) ≠ 0 by omega]
  · rw [ite_eq_right hj]
    have hz_all : ∀ k : ℕ, (-1 : ℂ) ^ k * ((j + k).choose k : ℂ) * (r : ℂ) ^ (j + 1 + k) *
        (if ((j : ℤ) + 1 + (k : ℤ) - (n : ℤ) = 0) then (2 * Real.pi : ℂ) else 0) = 0 :=
      fun k ↦ by simp [show (j : ℤ) + 1 + (k : ℤ) - (n : ℤ) ≠ 0 by omega]
    simp [hz_all]

private lemma lagReal_fourier_core (n : ℕ) (t : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (extra : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
        (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
          extra *
          Complex.exp ((t : ℂ) * (((r : ℂ) * Complex.exp (θ * Complex.I)) /
            (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) - (n : ℂ) * θ * Complex.I) =
      ∑' j : ℕ, ((t : ℂ) ^ j / (j.factorial : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
            (j + extra) * Complex.exp (-(n : ℂ) * θ * Complex.I) := by
  let w : ℝ → ℂ := fun θ ↦
    ((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))
  have hw_cont : Continuous w := continuous_mobiusCircle hr0.le hr1
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ ≤ r / (1 - r) := fun θ ↦ by
    dsimp only [w]; rw [Complex.norm_div, norm_r_mul_cexp hr0.le θ]
    exact div_le_div_of_nonneg_left hr0.le (sub_pos.mpr hr1)
      (one_sub_le_norm_one_add_r_cexp hr0.le θ)
  let F : ℕ → ℝ → ℂ := fun j θ ↦
    ((t : ℂ) ^ j / (j.factorial : ℂ)) * (w θ ^ (j + extra) * Complex.exp (-(n : ℂ) * θ * Complex.I))
  have hF_cont : ∀ j, Continuous (F j) := fun j ↦
    continuous_const.mul ((hw_cont.pow _).mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
  have h_bound : ∀ j θ, ‖F j θ‖ ≤ (r / (1 - r)) ^ extra *
      ((|t| * (r / (1 - r))) ^ j / (j.factorial : ℝ)) := fun j θ ↦ by
    have hre : (-(n : ℂ) * θ * Complex.I).re = 0 := by simp
    simp only [F, Complex.norm_mul, Complex.norm_div, Complex.norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_exp, hre, Real.exp_zero, mul_one,
      pow_add, mul_pow]
    have h1 : (|t| ^ j / (j.factorial : ℝ)) * (‖w θ‖ ^ j * ‖w θ‖ ^ extra) ≤
        (|t| ^ j / (j.factorial : ℝ)) * ((r / (1 - r)) ^ j * (r / (1 - r)) ^ extra) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw_norm θ) j)
        (pow_le_pow_left₀ (norm_nonneg _) (hw_norm θ) extra) (by positivity) (by positivity))
        (by positivity)
    exact h1.trans_eq (by ring)
  have h_lim : ∀ θ : ℝ, HasSum (fun j ↦ F j θ)
      (w θ ^ extra * Complex.exp ((t : ℂ) * w θ - (n : ℂ) * θ * Complex.I)) := fun θ ↦ by
    have hexp : HasSum (fun j : ℕ ↦ ((t : ℂ) * w θ) ^ j / (j.factorial : ℂ))
        (Complex.exp ((t : ℂ) * w θ)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * w θ)
    have hmul := hexp.mul_right (w θ ^ extra * Complex.exp (-(n : ℂ) * θ * Complex.I))
    have hlhs : (fun j : ℕ ↦ (((t : ℂ) * w θ) ^ j / (j.factorial : ℂ)) *
        (w θ ^ extra * Complex.exp (-(n : ℂ) * θ * Complex.I))) = fun j ↦ F j θ := by
      ext j; dsimp only [F]; rw [mul_pow, pow_add]; ring
    have hrhs : Complex.exp ((t : ℂ) * w θ) *
        (w θ ^ extra * Complex.exp (-(n : ℂ) * θ * Complex.I)) =
        w θ ^ extra * Complex.exp ((t : ℂ) * w θ - (n : ℂ) * θ * Complex.I) := by
      calc Complex.exp ((t : ℂ) * w θ) * (w θ ^ extra * Complex.exp (-(n : ℂ) * θ * Complex.I))
          = w θ ^ extra * (Complex.exp ((t : ℂ) * w θ) *
              Complex.exp (-(n : ℂ) * θ * Complex.I)) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; ring
    rwa [hlhs, hrhs] at hmul
  rw [integral_eq_tsum_of_norm_le_const hF_cont h_bound
    ((Real.summable_pow_div_factorial _).mul_left _) h_lim]
  exact tsum_congr fun j ↦ by dsimp only [F]; rw [intervalIntegral.integral_const_mul]

private lemma fourier_tsum_range_cancel {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (term c : ℕ → ℂ)
    (hterm : ∀ j, term j = if j < n then (2 * Real.pi * r ^ n : ℂ) * c j else 0) :
    (1 / (2 * Real.pi * r ^ n : ℂ)) * (∑' j : ℕ, term j) = ∑ j ∈ Finset.range n, c j := by
  rw [tsum_congr hterm, tsum_eq_sum (s := Finset.range n) (fun j hj ↦ by
    rw [ite_eq_right (Finset.mem_range.not.mp hj)])]
  have hsum : ∑ j ∈ Finset.range n, (if j < n then (2 * Real.pi * r ^ n : ℂ) * c j else 0) =
      (2 * Real.pi * r ^ n : ℂ) * ∑ j ∈ Finset.range n, c j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  have hden : (2 * Real.pi * r ^ n : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero n hr0.ne')
  rw [hsum, ← mul_assoc, one_div_mul_cancel hden, one_mul]

/-- 1D Fourier integral representation of `lagPReal n t` for `1 ≤ n` and `0 < r < 1`. -/
theorem lagPReal_eq_fourierIntegral {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (lagPReal n t : ℂ) =
      (1 / (2 * Real.pi * r ^ n : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((t : ℂ) * ((r * Complex.exp (θ * Complex.I)) /
            (1 + r * Complex.exp (θ * Complex.I))) - (n : ℂ) * θ * Complex.I) := by
  have hcore := lagReal_fourier_core n t hr0 hr1 0
  simp only [pow_zero, one_mul, add_zero] at hcore
  have hsumm : Summable fun j : ℕ ↦ ((t : ℂ) ^ j / (j.factorial : ℂ)) *
      ∫ θ in (-Real.pi)..Real.pi,
        (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
          j * Complex.exp (-(n : ℂ) * θ * Complex.I) := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
    have hj_ge : n + 1 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    rw [fourierIntegral_mobius_pow m hn hr0 hr1, ite_eq_right (by omega), mul_zero]
  have h0 : ∫ θ in (-Real.pi)..Real.pi,
      (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^ 0 *
        Complex.exp (-(n : ℂ) * θ * Complex.I) = 0 := by
    simp only [pow_zero, one_mul]
    have heq : (fun θ : ℝ ↦ Complex.exp (-(n : ℂ) * θ * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (((-n : ℤ) : ℂ) * θ * Complex.I) := by
      ext θ; push_cast; ring_nf
    rw [heq, intervalIntegral_cexp_int_mul_I, ite_eq_right (by omega : (-n : ℤ) ≠ 0)]
  rw [hcore, hsumm.tsum_eq_zero_add, h0, mul_zero, zero_add]
  have hfin := fourier_tsum_range_cancel hr0
      (fun j ↦ ((t : ℂ) ^ (j + 1) / ((j + 1).factorial : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
            (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I))
      (fun j ↦ ((-1 : ℂ) ^ (n - 1 - j) * ((n - 1).choose j : ℂ) / ((j + 1).factorial : ℂ)) *
        (t : ℂ) ^ (j + 1)) fun j ↦ by
    rw [fourierIntegral_mobius_pow j hn hr0 hr1]
    by_cases hj : j < n
    · rw [ite_eq_left hj, ite_eq_left hj]; ring
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  rw [hfin, lagPReal_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

/-- 1D Fourier integral representation of `lagQReal n t` for `1 ≤ n` and `0 < r < 1`. -/
theorem lagQReal_eq_fourierIntegral {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (lagQReal n t : ℂ) =
      (1 / (2 * Real.pi * r ^ n : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((r * Complex.exp (θ * Complex.I)) / (1 + r * Complex.exp (θ * Complex.I))) *
            Complex.exp ((t : ℂ) * ((r * Complex.exp (θ * Complex.I)) /
              (1 + r * Complex.exp (θ * Complex.I))) - (n : ℂ) * θ * Complex.I) := by
  have hcore := lagReal_fourier_core n t hr0 hr1 1
  simp only [pow_one] at hcore
  rw [hcore]
  have hfin := fourier_tsum_range_cancel hr0 (fun j ↦ ((t : ℂ) ^ j / (j.factorial : ℂ)) *
      ∫ θ in (-Real.pi)..Real.pi,
        (((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))) ^
          (j + 1) * Complex.exp (-(n : ℂ) * θ * Complex.I))
      (fun j ↦ ((-1 : ℂ) ^ (n - 1 - j) * ((n - 1).choose j : ℂ) / (j.factorial : ℂ)) *
        (t : ℂ) ^ j) fun j ↦ by
    rw [fourierIntegral_mobius_pow j hn hr0 hr1]
    by_cases hj : j < n
    · rw [ite_eq_left hj, ite_eq_left hj]; ring
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  rw [hfin, lagQReal_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

/-- Mobius circle map `θ ↦ (r * e^{iθ}) / (1 + r * e^{iθ})`. -/
noncomputable def mobiusCircle (r θ : ℝ) : ℂ :=
  ((r : ℂ) * Complex.exp (θ * Complex.I)) / (1 + (r : ℂ) * Complex.exp (θ * Complex.I))

/-- Definitional expansion of `mobiusCircle`. -/
theorem mobiusCircle_def (r θ : ℝ) :
    mobiusCircle r θ =
      ((r : ℂ) * Complex.exp (θ * Complex.I)) /
        (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) := by
  rfl

/-- Exact real part of `mobiusCircle r θ` on the circle of radius `r ∈ (0, 1)`. -/
theorem re_mobius_circle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    (mobiusCircle r θ).re =
      r / (1 + r) - r * (1 - r) * (1 - Real.cos θ) /
        ((1 + r) * Complex.normSq (1 + r * Complex.exp (θ * Complex.I))) := by
  rw [mobiusCircle_def]
  let z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hns_pos : 0 < Complex.normSq (1 + z) :=
    Complex.normSq_pos.mpr (one_add_r_cexp_ne_zero hr0.le hr1 θ)
  have h1r_pos : 0 < 1 + r := by linarith
  have hz_re : z.re = r * Real.cos θ := by
    simp only [z, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im = r * Real.sin θ := by
    simp only [z, Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hns_eq : Complex.normSq (1 + z) = 1 + 2 * r * Real.cos θ + r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    rw [hz_re, hz_im]
    linear_combination (r ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [Complex.div_re]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  have hze1 : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := hz_re
  have hze2 : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := hz_im
  rw [hze1, hze2]
  have hns_ne : Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 := hns_pos.ne'
  field_simp [hns_ne, h1r_pos.ne']
  rw [show Complex.normSq (1 + (r : ℂ) * Complex.exp (θ * Complex.I)) =
    1 + 2 * r * Real.cos θ + r ^ 2 from hns_eq]
  rw [Real.sin_sq θ]
  ring

private lemma re_mobius_circle_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ((r * Complex.exp (θ * Complex.I)) / (1 + r * Complex.exp (θ * Complex.I))).re ≤
      r / (1 + r) := by
  rw [← mobiusCircle_def, re_mobius_circle hr0 hr1 θ]
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  have hcos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hns : 0 ≤ Complex.normSq (1 + r * Complex.exp (θ * Complex.I)) := Complex.normSq_nonneg _
  have hsub : 0 ≤ r * (1 - r) * (1 - Real.cos θ) /
      ((1 + r) * Complex.normSq (1 + r * Complex.exp (θ * Complex.I))) := by positivity
  linarith

/-- Modulus bound `‖mobiusCircle r θ‖ ≤ r / (1 - r)` for `0 < r < 1`. -/
theorem norm_mobius_circle_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖mobiusCircle r θ‖ ≤ r / (1 - r) := by
  rw [mobiusCircle_def, Complex.norm_div, norm_r_mul_cexp hr0.le θ]
  exact div_le_div_of_nonneg_left hr0.le (sub_pos.mpr hr1)
    (one_sub_le_norm_one_add_r_cexp hr0.le θ)

private lemma norm_cexp_mobius {t : ℝ} {n : ℕ} (w : ℂ) (θ : ℝ) :
    ‖Complex.exp ((t : ℂ) * w - (n : ℂ) * θ * Complex.I)‖ = Real.exp (t * w.re) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.natCast_re, Complex.natCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero]

private lemma fourier_norm_prefactor {n : ℕ} {r : ℝ} (hr0 : 0 < r) (x : ℝ) (f : ℝ → ℂ)
    (hx : (x : ℂ) = (1 / (2 * Real.pi * r ^ n : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, f θ) :
    |x| ≤ (1 / (2 * Real.pi * r ^ n)) * ∫ θ in (-Real.pi)..Real.pi, ‖f θ‖ := by
  have hnorm : |x| = ‖(x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hden_pos : 0 < 2 * Real.pi * r ^ n := by positivity
  have hden : (2 * Real.pi * r ^ n : ℂ) = ((2 * Real.pi * r ^ n : ℝ) : ℂ) := by
    push_cast; rfl
  have hpref : ‖1 / (2 * Real.pi * r ^ n : ℂ)‖ = 1 / (2 * Real.pi * r ^ n) := by
    rw [hden, Complex.norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  rw [hnorm, hx, Complex.norm_mul, hpref]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])) (by positivity)

private lemma fourier_const_bound {n : ℕ} {r : ℝ} (hr0 : 0 < r) {g : ℝ → ℝ} (M : ℝ)
    (hg : Continuous g) (hle : ∀ θ, g θ ≤ M) :
    (1 / (2 * Real.pi * r ^ n)) * ∫ θ in (-Real.pi)..Real.pi, g θ ≤ M / r ^ n := by
  have hint : ∫ θ in (-Real.pi)..Real.pi, g θ ≤ (2 * Real.pi) * M := by
    refine (intervalIntegral.integral_mono (by linarith [Real.pi_pos]) (hg.intervalIntegrable _ _)
      intervalIntegrable_const hle).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (1 / (2 * Real.pi * r ^ n)) * ∫ θ in (-Real.pi)..Real.pi, g θ ≤
        (1 / (2 * Real.pi * r ^ n)) * ((2 * Real.pi) * M) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M / r ^ n := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hr_ne : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
      field_simp

/-- Integral Fourier modulus bound for `|lagPReal n t|` valid for all `t : ℝ`. -/
theorem abs_lagPReal_le_fourierIntegral {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    |lagPReal n t| ≤
      (1 / (2 * Real.pi * r ^ n)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
            (1 + r * Complex.exp (θ * Complex.I))).re) := by
  refine (fourier_norm_prefactor hr0 _ _ (lagPReal_eq_fourierIntegral hn t hr0 hr1)).trans_eq ?_
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ norm_cexp_mobius _ θ

/-- Integral Fourier modulus bound for `|lagQReal n t|` valid for all `t : ℝ`. -/
theorem abs_lagQReal_le_fourierIntegral {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    |lagQReal n t| ≤
      (1 / (2 * Real.pi * r ^ n)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖(r * Complex.exp (θ * Complex.I)) / (1 + r * Complex.exp (θ * Complex.I))‖ *
            Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
              (1 + r * Complex.exp (θ * Complex.I))).re) := by
  refine (fourier_norm_prefactor hr0 _ _ (lagQReal_eq_fourierIntegral hn t hr0 hr1)).trans_eq ?_
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [Complex.norm_mul, norm_cexp_mobius _ θ]

/-- Pointwise Fourier circle bound for `|lagPReal n t|` when `1 ≤ n`, `0 ≤ t`, and `0 < r < 1`. -/
theorem abs_lagPReal_le_fourierBound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    |lagPReal n t| ≤ Real.exp (t * (r / (1 + r))) / r ^ n := by
  refine (abs_lagPReal_le_fourierIntegral hn t hr0 hr1).trans ?_
  have hcont : Continuous fun θ : ℝ ↦
      Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
        (1 + r * Complex.exp (θ * Complex.I))).re) :=
    Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_mobiusCircle hr0.le hr1)))
  exact fourier_const_bound hr0 (Real.exp (t * (r / (1 + r)))) hcont fun θ ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (re_mobius_circle_le hr0 hr1 θ) ht)

/-- Pointwise Fourier circle bound for `|lagQReal n t|` when `1 ≤ n`, `0 ≤ t`, and `0 < r < 1`. -/
theorem abs_lagQReal_le_fourierBound {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    |lagQReal n t| ≤ (r / (1 - r)) * (Real.exp (t * (r / (1 + r))) / r ^ n) := by
  refine (abs_lagQReal_le_fourierIntegral hn t hr0 hr1).trans ?_
  have hw_cont := continuous_mobiusCircle hr0.le hr1
  have hcont : Continuous fun θ : ℝ ↦
      ‖(r * Complex.exp (θ * Complex.I)) / (1 + r * Complex.exp (θ * Complex.I))‖ *
        Real.exp (t * ((r * Complex.exp (θ * Complex.I)) /
          (1 + r * Complex.exp (θ * Complex.I))).re) :=
    hw_cont.norm.mul (Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp hw_cont)))
  have h := fourier_const_bound (n := n) hr0 ((r / (1 - r)) * Real.exp (t * (r / (1 + r)))) hcont
    fun θ ↦ mul_le_mul (by rw [← mobiusCircle_def]; exact norm_mobius_circle_le hr0 hr1 θ)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (re_mobius_circle_le hr0 hr1 θ) ht))
      (Real.exp_pos _).le (by positivity)
  simpa only [mul_div_assoc] using h

end Papers.arxiv_2510_26597
