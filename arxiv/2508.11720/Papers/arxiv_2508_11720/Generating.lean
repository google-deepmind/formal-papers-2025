module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "New type degenerate Simsek
   numbers and related aspects", arXiv:2508.11720 (v2), https://arxiv.org/abs/2508.11720v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2508_11720.Numbers

import PaperLib.Combinatorics.Enumerative.DegenerateBell
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating Functions, Recurrences, and First-Order Differential Equations

This module formalizes the generating functions $\phi_n^*(x \mid \alpha, \lambda)$ of the new
type degenerate Simsek numbers $y_{1, \alpha}^*(n, k; \lambda)$ and their algebraic and analytic
properties in Section 2 of Lahcen Oussi, *"New type degenerate Simsek numbers and related
aspects"* (`arXiv:2508.11720v2`), under standard Lean axioms. Integral formulas, higher-order
derivatives, and Boyadzhiev transformations are developed in
`Papers.arxiv_2508_11720.GeneratingTransform`.

## Main declarations

- `degSimsekPolySeries`, `degSimsekPolySeries_def`, `coeff_degSimsekPolySeries`,
  `constantCoeff_degSimsekPolySeries`, `map_degSimsekPolySeries`, `degSimsekPolySeries_eq`:
  formal generating series $\phi_n^*(X \mid \alpha, \lambda) = \sum_{k=0}^{\infty}
  y_{1, \alpha}^*(n, k; \lambda) X^k$ in $R\llbracket X \rrbracket$ and its closed-form
  factorization $e_\alpha^{\lambda + 1}(X) \sum_{m=0}^{n} S_2(n, m) \lambda^m L_\alpha(X)^m$.
- `realDegSimsekLog`, `realDegSimsekPolyFun`, `hasSum_degSimsek_mul_pow_real`,
  `tsum_degSimsek_mul_pow_real`: closed-form real generating function and convergent series on
  $\lvert \alpha x \rvert < 1$.
- `degSimsekPolySeries_egf`, `coeff_coeff_degExp_exp_eq_degSimsekPolySeries`,
  `hasSum_degSimsekPolyFun_div_factorial_real`, `tsum_degSimsekPolyFun_div_factorial_real`,
  `hasSum_tsum_degSimsek_div_factorial_real`: formal and real exponential generating functions
  $\sum_{n=0}^{\infty} \phi_n^*(x \mid \alpha, \lambda) \frac{t^n}{n!} =
  e_\alpha^{\lambda e^t + 1}(x)$.
- `subst_degSimsekPolySeries_zero_deg`, `realDegSimsekPolyFun_eq_zero_deg_log_div`,
  `hasSum_simsekNumber_mul_log_div_pow_real`, `tsum_simsekNumber_mul_log_div_pow_real`,
  `tsum_degSimsek_eq_tsum_simsekNumber_log_div`: relation with classical Simsek generating
  functions $\phi_n^*(\frac{\log(1 + \alpha x)}{\alpha} \mid 0, \lambda)$.
- `degSimsekPolySeries_succ`, `realDegSimsekPolyFun_succ_eq_mul_log`,
  `realDegSimsekPolyFun_succ`, `tsum_degSimsek_succ_mul_pow_real`: recurrence relation for
  $\phi_{n+1}^*$.
- `one_add_C_mul_X_mul_derivative_degSimsekPolySeries`, `hasDerivAt_realDegSimsekPolyFun`,
  `deriv_realDegSimsekPolyFun`, `hasDerivAt_tsum_degSimsek_mul_pow_real`,
  `deriv_tsum_degSimsek_mul_pow_real`: first-order differential equation.
- `sum_choose_apostolEulerNumber_mul_derivative_degSimsekPolySeries`,
  `sum_choose_apostolEulerNumber_mul_deriv_realDegSimsekPolyFun`,
  `sum_choose_apostolEulerNumber_mul_deriv_tsum_degSimsek`: Apostol--Euler differential relation.

## Source correspondence

- `arXiv:2508.11720v2`, Section 2 (generating functions $\phi_n^*$ and related identities):
  - Generating function $\phi_n^*(x \mid \alpha, \lambda)$: `degSimsekPolySeries`,
    `degSimsekPolySeries_eq`, `realDegSimsekPolyFun`, `hasSum_degSimsek_mul_pow_real`,
    `tsum_degSimsek_mul_pow_real`.
  - Exponential generating function of $\phi_n^*$: `degSimsekPolySeries_egf`,
    `coeff_coeff_degExp_exp_eq_degSimsekPolySeries`,
    `hasSum_degSimsekPolyFun_div_factorial_real`, `tsum_degSimsekPolyFun_div_factorial_real`,
    `hasSum_tsum_degSimsek_div_factorial_real`.
  - Relation with $\phi_n^*(u \mid 0, \lambda)$ and $y_1(n, k; \lambda)$:
    `subst_degSimsekPolySeries_zero_deg`, `realDegSimsekPolyFun_eq_zero_deg_log_div`,
    `hasSum_simsekNumber_mul_log_div_pow_real`, `tsum_simsekNumber_mul_log_div_pow_real`,
    `tsum_degSimsek_eq_tsum_simsekNumber_log_div`.
  - Recurrence formula: `degSimsekPolySeries_succ`, `realDegSimsekPolyFun_succ_eq_mul_log`,
    `realDegSimsekPolyFun_succ`, `tsum_degSimsek_succ_mul_pow_real`.
  - First-order derivative formula: `one_add_C_mul_X_mul_derivative_degSimsekPolySeries`,
    `hasDerivAt_realDegSimsekPolyFun`, `deriv_realDegSimsekPolyFun`,
    `hasDerivAt_tsum_degSimsek_mul_pow_real`, `deriv_tsum_degSimsek_mul_pow_real`.
  - Apostol--Euler relation: `sum_choose_apostolEulerNumber_mul_derivative_degSimsekPolySeries`,
    `sum_choose_apostolEulerNumber_mul_deriv_realDegSimsekPolyFun`,
    `sum_choose_apostolEulerNumber_mul_deriv_tsum_degSimsek`.

## Formalization Notes

None in the results formalized in this module (see
`Papers.arxiv_2508_11720.GeneratingTransform` for the Section 2 integral and higher-derivative
errata).
-/

@[expose] public section

namespace Papers.arxiv_2508_11720

open Combinatorics Finset
open scoped ENNReal NNReal PowerSeries Topology

/-! ### 1. Generating series and closed-form real generating function -/

section GeneratingFunction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal generating series
$\phi_n^*(X \mid \alpha, \lambda) = \sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) X^k
\in R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
def degSimsekPolySeries (n : ℕ) (α lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ degSimsek n k α lam

variable {R}

/-- Definitional unfolding of `degSimsekPolySeries`. -/
theorem degSimsekPolySeries_def (n : ℕ) (α lam : R) :
    degSimsekPolySeries R n α lam = PowerSeries.mk fun k ↦ degSimsek n k α lam :=
  rfl

/-- Extracting the $k$-th coefficient of `degSimsekPolySeries R n α lam`. -/
@[simp, grind =]
theorem coeff_degSimsekPolySeries (n k : ℕ) (α lam : R) :
    PowerSeries.coeff k (degSimsekPolySeries R n α lam) = degSimsek n k α lam :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degSimsekPolySeries R n α lam`. -/
@[simp]
theorem constantCoeff_degSimsekPolySeries (n : ℕ) (α lam : R) :
    PowerSeries.constantCoeff (degSimsekPolySeries R n α lam) = if n = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degSimsekPolySeries,
    degSimsek_zero_right]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degSimsekPolySeries`. -/
@[simp]
theorem map_degSimsekPolySeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n : ℕ) (α lam : R) :
    PowerSeries.map f (degSimsekPolySeries R n α lam) =
      degSimsekPolySeries S n (f α) (f lam) := by
  ext k
  simp [map_degSimsek]

/-- The real degenerate logarithm helper
$L_\alpha(x) = \frac{\log(1 + \alpha x)}{\alpha}$ for $\alpha \neq 0$, extended continuously at
$\alpha = 0$ by $L_0(x) = x$. -/
noncomputable def realDegSimsekLog (α x : ℝ) : ℝ :=
  if α = 0 then x else Real.log (1 + α * x) / α

/-- Definitional unfolding of `realDegSimsekLog`. -/
theorem realDegSimsekLog_def (α x : ℝ) :
    realDegSimsekLog α x = if α = 0 then x else Real.log (1 + α * x) / α :=
  rfl

/-- Specialization of `realDegSimsekLog` at $\alpha = 0$. -/
@[simp, grind =]
theorem realDegSimsekLog_zero_left (x : ℝ) : realDegSimsekLog 0 x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `realDegSimsekLog` for $\alpha \neq 0$. -/
theorem realDegSimsekLog_of_ne_zero {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    realDegSimsekLog α x = Real.log (1 + α * x) / α :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Evaluation of `realDegSimsekLog` at $x = 0$. -/
@[simp, grind =]
theorem realDegSimsekLog_zero_right (α : ℝ) : realDegSimsekLog α 0 = 0 := by
  by_cases h : α = 0 <;> simp [realDegSimsekLog_def, h]

/-- Closed-form real generating function
$\phi_n^*(x \mid \alpha, \lambda) = e_\alpha^{\lambda + 1}(x) \sum_{m=0}^{n}
\genfrac{\{}{\}}{0pt}{}{n}{m} \lambda^m L_\alpha(x)^m$ on $1 + \alpha x > 0$. -/
noncomputable def realDegSimsekPolyFun (n : ℕ) (α lam x : ℝ) : ℝ :=
  Real.degenerateExp α (lam + 1) x *
    ∑ m ∈ Finset.range (n + 1),
      (n.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α x ^ m

/-- Definitional unfolding of `realDegSimsekPolyFun`. -/
theorem realDegSimsekPolyFun_def (n : ℕ) (α lam x : ℝ) :
    realDegSimsekPolyFun n α lam x =
      Real.degenerateExp α (lam + 1) x *
        ∑ m ∈ Finset.range (n + 1),
          (n.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α x ^ m :=
  rfl

/-- Evaluation of `realDegSimsekPolyFun` at $x = 0$:
$\phi_n^*(0 \mid \alpha, \lambda) = \delta_{n, 0}$. -/
@[simp]
theorem realDegSimsekPolyFun_zero_arg (n : ℕ) (α lam : ℝ) :
    realDegSimsekPolyFun n α lam 0 = if n = 0 then 1 else 0 := by
  rw [realDegSimsekPolyFun_def, Real.degenerateExp_zero_arg, one_mul,
    realDegSimsekLog_zero_right, Finset.sum_range_succ']
  have hzero :
      ∑ m ∈ Finset.range n,
          (n.stirlingSecond (m + 1) : ℝ) * lam ^ (m + 1) * (0 : ℝ) ^ (m + 1) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by simp
  rw [hzero, zero_add]
  cases n <;> simp

private lemma inv_factorial_mul_inj_gen (n : ℕ) {a b : R}
    (h : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * a =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * b) : a = b := by
  have hmul := congrArg ((n.factorial : R) * ·) h
  have h1 : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  simpa [← mul_assoc, h1] using hmul

private lemma inv_rat_algebraMap_mul_natCast (m : ℕ) :
    algebraMap ℚ R (1 / ((m : ℚ) + 1)) * ((m : R) + 1) = 1 := by
  have hcast : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
  rw [hcast, ← map_mul, one_div_mul_cancel (by positivity : ((m : ℚ) + 1) ≠ 0), map_one]

private lemma one_add_C_mul_X_mul_derivative_degLog (α : R) :
    (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX (PowerSeries.degLog α) = 1 := by
  have hterm : ∀ m : ℕ,
      PowerSeries.coeff (m + 1) (PowerSeries.degLog α) * ((m : R) + 1) = (-α) ^ m := by
    intro m
    rw [PowerSeries.coeff_degLog_succ, mul_assoc, inv_rat_algebraMap_mul_natCast, mul_one]
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative,
      PowerSeries.coeff_one]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_one, hterm (n + 1), hterm n, pow_succ]
    simp
    ring

private lemma one_add_C_mul_X_mul_derivative_degExp (α c : R) :
    (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX (PowerSeries.degExp α c) =
      PowerSeries.C c * PowerSeries.degExp α c := by
  have hterm : ∀ m : ℕ,
      PowerSeries.coeff (m + 1) (PowerSeries.degExp α c) * ((m : R) + 1) =
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ * degenerateDescFactorial α c (m + 1) := by
    intro m
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, mul_right_comm]
    congr 1
    have hcast : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [hcast, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_degExp, mul_one]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      hterm (n + 1), hterm n, degenerateDescFactorial_succ α c (n + 1)]
    have hfac :
        algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * ((n : R) + 1) =
          algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
      have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [hcast, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp, Algebra.smul_def]
    calc
      algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
            (degenerateDescFactorial α c (n + 1) * (c - ((n + 1 : ℕ) : R) * α)) +
          α * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateDescFactorial α c (n + 1))
        = algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
              (degenerateDescFactorial α c (n + 1) * c) -
            (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * ((n : R) + 1)) *
              (α * degenerateDescFactorial α c (n + 1)) +
            α * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateDescFactorial α c (n + 1)) := by
          push_cast
          ring
      _ = c * (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
            degenerateDescFactorial α c (n + 1)) := by
          rw [hfac]
          ring

private lemma eq_zero_of_one_add_C_mul_X_mul_derivative_eq {α c : R} {h : R⟦X⟧}
    (hd : (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX h = PowerSeries.C c * h)
    (hc : PowerSeries.constantCoeff h = 0) :
    h = 0 := by
  ext n
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    have ih0 : PowerSeries.coeff n h = 0 := by simpa using ih
    have hcoeff := congrArg (PowerSeries.coeff n) hd
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      ih0, mul_zero] at hcoeff
    have hx : PowerSeries.coeff n (PowerSeries.X * d⁄dX h) = 0 := by
      cases n with
      | zero => exact PowerSeries.coeff_zero_X_mul _
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ih0, zero_mul]
    rw [hx, mul_zero, add_zero, PowerSeries.coeff_derivative] at hcoeff
    have hmul := congrArg (· * algebraMap ℚ R (1 / ((n : ℚ) + 1))) hcoeff
    rw [mul_assoc, mul_comm ((n : R) + 1), inv_rat_algebraMap_mul_natCast, mul_one, zero_mul]
      at hmul
    simpa using hmul

private lemma degExp_eq_subst_exp_C_mul_degLog (α c : R) :
    PowerSeries.degExp α c =
      (PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.degLog α) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.C c * PowerSeries.degLog α) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  set f : R⟦X⟧ := (PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.degLog α)
  have hf_deriv : (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX f = PowerSeries.C c * f := by
    dsimp [f]
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    calc
      (1 + PowerSeries.C α * PowerSeries.X) *
          ((PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.degLog α) *
            (PowerSeries.C c * d⁄dX (PowerSeries.degLog α)))
        = PowerSeries.C c * (PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.degLog α) *
            ((1 + PowerSeries.C α * PowerSeries.X) * d⁄dX (PowerSeries.degLog α)) := by ring
      _ = PowerSeries.C c *
            (PowerSeries.exp R).subst (PowerSeries.C c * PowerSeries.degLog α) := by
          rw [one_add_C_mul_X_mul_derivative_degLog, mul_one]
  have hdiff :
      (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX (PowerSeries.degExp α c - f) =
        PowerSeries.C c * (PowerSeries.degExp α c - f) := by
    rw [map_sub, mul_sub, one_add_C_mul_X_mul_derivative_degExp, hf_deriv, mul_sub]
  have hconst : PowerSeries.constantCoeff (PowerSeries.degExp α c - f) = 0 := by
    have h0 : MvPowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.degLog α) = 0 := by
      rw [← PowerSeries.constantCoeff_eq, map_mul, PowerSeries.constantCoeff_degLog, mul_zero]
    rw [map_sub, PowerSeries.constantCoeff_degExp]
    dsimp [f]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
      PowerSeries.constantCoeff_exp, map_one, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_one_add_C_mul_X_mul_derivative_eq hdiff hconst)

private lemma coeff_pow_eq_zero_of_constantCoeff_zero_of_lt {A : Type*} [CommRing A]
    {u : A⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) :
    ∀ {m k : ℕ}, k < m → PowerSeries.coeff k (u ^ m) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, 0, _ => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hu,
      zero_pow (Nat.succ_ne_zero m)]
  | m + 1, k + 1, hk => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpadd : p.1 + p.2 = k + 1 := Finset.mem_antidiagonal.mp hp
    cases h1 : p.1 with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, zero_mul]
    | succ j =>
      have hp2 : p.2 < m := by omega
      rw [coeff_pow_eq_zero_of_constantCoeff_zero_of_lt hu hp2, mul_zero]

/-- Bivariate coefficient correspondence between `degSimsekPolySeries R n α lam` and
`PowerSeries.degExp (PowerSeries.C α) (PowerSeries.C lam * PowerSeries.exp R + 1)` in
$(R\llbracket T \rrbracket)\llbracket X \rrbracket$. -/
theorem coeff_coeff_degExp_exp_eq_degSimsekPolySeries (n k : ℕ) (α lam : R) :
    PowerSeries.coeff n
        (PowerSeries.coeff k
          (PowerSeries.degExp (PowerSeries.C α)
            (PowerSeries.C lam * PowerSeries.exp R + 1))) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
        PowerSeries.coeff k (degSimsekPolySeries R n α lam) := by
  have hk_eq :
      PowerSeries.coeff k
          (PowerSeries.degExp (PowerSeries.C α)
            (PowerSeries.C lam * PowerSeries.exp R + 1)) =
        degSimsekGenSeries R k α lam := by
    rw [PowerSeries.coeff_degExp, degSimsekGenSeries_eq, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℚ R R⟦X⟧]
  rw [hk_eq, coeff_degSimsekGenSeries, coeff_degSimsekPolySeries]

/-- Closed-form algebraic factorization of `degSimsekPolySeries`:
$\phi_n^*(X \mid \alpha, \lambda) = e_\alpha^{\lambda + 1}(X) \sum_{m=0}^{n}
\genfrac{\{}{\}}{0pt}{}{n}{m} \lambda^m L_\alpha(X)^m$ in $R\llbracket X \rrbracket$. -/
theorem degSimsekPolySeries_eq (n : ℕ) (α lam : R) :
    degSimsekPolySeries R n α lam =
      PowerSeries.degExp α (lam + 1) *
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.C ((n.stirlingSecond m : R) * lam ^ m) * PowerSeries.degLog α ^ m := by
  let S := R⟦X⟧
  let C₁ : R →+* S := PowerSeries.C
  let C₂ : S →+* S⟦X⟧ := PowerSeries.C
  let u : S⟦X⟧ := C₂ (C₁ lam) * PowerSeries.map C₁ (PowerSeries.degLog α)
  let w : S⟦X⟧ := C₂ (PowerSeries.exp R - 1) * u
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w, hu0]
  have hw_sub : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
  have hsplit :
      PowerSeries.degExp (C₁ α) (C₁ lam * PowerSeries.exp R + 1) =
        PowerSeries.map C₁ (PowerSeries.degExp α (lam + 1)) *
          (PowerSeries.exp S).subst w := by
    have hadd :
        C₁ lam * PowerSeries.exp R + 1 =
          C₁ (lam + 1) + C₁ lam * (PowerSeries.exp R - 1) := by
      rw [map_add, map_one]
      ring
    have hlog : PowerSeries.degLog (C₁ α) = PowerSeries.map C₁ (PowerSeries.degLog α) :=
      (PowerSeries.map_degLog C₁ α).symm
    rw [hadd, PowerSeries.degExp_add, ← PowerSeries.map_degExp C₁ α (lam + 1)]
    congr 1
    rw [degExp_eq_subst_exp_C_mul_degLog (C₁ α) (C₁ lam * (PowerSeries.exp R - 1)), hlog]
    congr 1
    simp only [w, u, C₂, C₁, map_mul, map_sub, map_one]
    ring
  have hsubst_coeff : ∀ k : ℕ,
      PowerSeries.coeff n (PowerSeries.coeff k ((PowerSeries.exp S).subst w)) =
        algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          PowerSeries.coeff k
            (∑ m ∈ Finset.range (n + 1),
              PowerSeries.C ((n.stirlingSecond m : R) * lam ^ m) * PowerSeries.degLog α ^ m) := by
    intro k
    rw [PowerSeries.coeff_subst' hw_sub]
    have hsupp :
        (fun m : ℕ ↦
            PowerSeries.coeff m (PowerSeries.exp S) • PowerSeries.coeff k (w ^ m)).support ⊆
          (Finset.range (max k n + 1) : Set ℕ) := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hmk
      have hlt : k < m := by omega
      exact hm (by simp [coeff_pow_eq_zero_of_constantCoeff_zero_of_lt hw0 hlt])
    rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum, map_sum]
    have hterm : ∀ m : ℕ,
        PowerSeries.coeff n
            (PowerSeries.coeff m (PowerSeries.exp S) • PowerSeries.coeff k (w ^ m)) =
          if m ≤ n then
            algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
              ((n.stirlingSecond m : R) * lam ^ m *
                PowerSeries.coeff k (PowerSeries.degLog α ^ m))
          else 0 := by
      intro m
      have hwm :
          PowerSeries.coeff k (w ^ m) =
            (PowerSeries.exp R - 1) ^ m *
              C₁ (lam ^ m * PowerSeries.coeff k (PowerSeries.degLog α ^ m)) := by
        have hpow :
            w ^ m =
              C₂ ((PowerSeries.exp R - 1) ^ m) *
                (C₂ (C₁ (lam ^ m)) * PowerSeries.map C₁ (PowerSeries.degLog α ^ m)) := by
          calc
            (C₂ (PowerSeries.exp R - 1) *
                (C₂ (C₁ lam) * PowerSeries.map C₁ (PowerSeries.degLog α))) ^ m
              = C₂ (PowerSeries.exp R - 1) ^ m *
                  (C₂ (C₁ lam) ^ m * PowerSeries.map C₁ (PowerSeries.degLog α) ^ m) := by ring
            _ = C₂ ((PowerSeries.exp R - 1) ^ m) *
                  (C₂ (C₁ (lam ^ m)) * PowerSeries.map C₁ (PowerSeries.degLog α ^ m)) := by
                simp only [← map_pow]
        rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
          ← map_mul]
      rw [smul_eq_mul, hwm, PowerSeries.coeff_exp, PowerSeries.algebraMap_apply]
      have hfac_prod :
          C₁ (algebraMap ℚ R (1 / (m.factorial : ℚ))) * (PowerSeries.exp R - 1) ^ m =
            PowerSeries.stirlingSecondPow R m := by
        rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
          PowerSeries.smul_eq_C_mul, ← mul_assoc]
        change C₁ (algebraMap ℚ R (1 / (m.factorial : ℚ))) * C₁ (m.factorial : R) *
            PowerSeries.stirlingSecondPow R m =
          PowerSeries.stirlingSecondPow R m
        rw [← map_mul, ← map_natCast (algebraMap ℚ R), ← map_mul,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, map_one,
          one_mul]
      rw [← mul_assoc, hfac_prod, mul_comm (PowerSeries.stirlingSecondPow R m),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_stirlingSecondPow, div_eq_mul_inv]
      split_ifs with hmn
      · rw [map_mul, map_natCast]
        ring
      · have hnm : n < m := by omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hnm]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt :
        (Finset.range (max k n + 1)).filter (fun m ↦ m ≤ n) = Finset.range (n + 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_C_mul]
  ext k
  refine inv_factorial_mul_inj_gen n ?_
  rw [coeff_degSimsekPolySeries, ← coeff_degSimsekPolySeries n k α lam,
    ← coeff_coeff_degExp_exp_eq_degSimsekPolySeries n k α lam, hsplit,
    PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, hsubst_coeff p.2]
  ring

private lemma hasSum_realDegSimsekLog {α x : ℝ} (hx : |α * x| < 1) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.degLog α) * x ^ k)
      (realDegSimsekLog α x) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simp only [PowerSeries.coeff_degLog_zero, pow_zero, mul_one, sub_zero]
  by_cases hα : α = 0
  · subst hα
    rw [realDegSimsekLog_zero_left]
    have hsingle :
        HasSum (fun k : ℕ ↦ PowerSeries.coeff (k + 1) (PowerSeries.degLog (0 : ℝ)) * x ^ (k + 1))
          (PowerSeries.coeff (0 + 1) (PowerSeries.degLog (0 : ℝ)) * x ^ (0 + 1)) :=
      hasSum_single 0 fun k hk ↦ by
        rw [PowerSeries.coeff_degLog_succ]
        simp [zero_pow hk]
    simpa using hsingle
  · rw [realDegSimsekLog_of_ne_zero hα]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [mul_zero, add_zero, Real.log_one, zero_div]
      refine (hasSum_zero (α := ℝ)).congr_fun fun k ↦ ?_
      simp
    · have hax : α * x ≠ 0 := mul_ne_zero hα hx0
      have hlog := (Real.hasSum_daeheeNumber_div_factorial hx hax).mul_right x
      have hlim : (Real.log (1 + α * x) / (α * x)) * x = Real.log (1 + α * x) / α := by
        field_simp [hα, hx0]
      rw [hlim] at hlog
      refine hlog.congr_fun fun k ↦ ?_
      have hdiv :
          (daeheeNumber k : ℝ) * ((α * x) ^ k / (k.factorial : ℝ)) * x =
            ((daeheeNumber k / (k.factorial : ℚ) : ℚ) : ℝ) * (α * x) ^ k * x := by
        push_cast
        ring
      rw [hdiv, daeheeNumber_div_factorial, PowerSeries.coeff_degLog_succ, eq_ratCast]
      push_cast
      rw [mul_pow, pow_succ]
      ring

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum_real {b : ℕ → ℝ} {g : ℝ → ℝ} {r : ℝ}
    (hg : ∀ y : ℝ, |y| < r → HasSum (fun m : ℕ ↦ b m * y ^ m) (g y)) (hr : 0 < r) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ b) 0 (ENNReal.ofReal r) where
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum {y} hy := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hr] at hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hg y hy
  r_le := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r' hr'0 hr' ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hr'
    have hr'0' : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mpr hr'0
    have hy_abs : |((r' : ℝ) + r) / 2| = ((r' : ℝ) + r) / 2 := abs_of_pos (by linarith)
    have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖b m * (((r' : ℝ) + r) / 2) ^ m‖)
        Filter.atTop (𝓝 0) :=
      tendsto_norm_zero.comp (hg _ (by rw [hy_abs]; linarith)).summable.tendsto_atTop_zero
    refine (FormalMultilinearSeries.ofScalars ℝ b).le_radius_of_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun m ↦ by positivity) fun m ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_pow, hy_abs]
    gcongr
    linarith

private lemma summable_norm_coeff_mul_pow_of_hasSum {F : ℝ⟦X⟧} {f : ℝ → ℝ} {r x : ℝ}
    (hf : ∀ y : ℝ, |y| < r → HasSum (fun k : ℕ ↦ PowerSeries.coeff k F * y ^ k) (f y))
    (hx : |x| < r) :
    Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k F * x ^ k‖) := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg x) hx
  have hp := hasFPowerSeriesOnBall_ofScalars_of_hasSum_real hf hr
  have hx_eb : x ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ
      (fun k ↦ PowerSeries.coeff k F)).radius := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hx) hp.r_le
  have hs := (FormalMultilinearSeries.ofScalars ℝ
    (fun k ↦ PowerSeries.coeff k F)).summable_norm_apply hx_eb
  refine hs.congr fun k ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_pow, mul_comm]

private lemma hasSum_coeff_mul_pow_of_hasSum {F G : ℝ⟦X⟧} {f g : ℝ → ℝ} {r : ℝ}
    (hf : ∀ y : ℝ, |y| < r → HasSum (fun k : ℕ ↦ PowerSeries.coeff k F * y ^ k) (f y))
    (hg : ∀ y : ℝ, |y| < r → HasSum (fun k : ℕ ↦ PowerSeries.coeff k G * y ^ k) (g y))
    {y : ℝ} (hy : |y| < r) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k (F * G) * y ^ k) (f y * g y) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_coeff_mul_pow_of_hasSum hf hy)
    (summable_norm_coeff_mul_pow_of_hasSum hg hy)
  rw [(hf y hy).tsum_eq, (hg y hy).tsum_eq] at hprod
  refine hprod.congr_fun fun k ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  dsimp only
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    PowerSeries.coeff i F * y ^ i * (PowerSeries.coeff (k - i) G * y ^ (k - i))
      = PowerSeries.coeff i F * PowerSeries.coeff (k - i) G * (y ^ i * y ^ (k - i)) := by ring
    _ = PowerSeries.coeff i F * PowerSeries.coeff (k - i) G * y ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hik]

private lemma hasSum_coeff_pow_of_hasSum {F : ℝ⟦X⟧} {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ y : ℝ, |y| < r → HasSum (fun k : ℕ ↦ PowerSeries.coeff k F * y ^ k) (f y))
    (m : ℕ) {y : ℝ} (hy : |y| < r) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k (F ^ m) * y ^ k) (f y ^ m) := by
  induction m generalizing y with
  | zero =>
    rw [pow_zero, pow_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun k ↦ ?_
    cases k <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact hasSum_coeff_mul_pow_of_hasSum (fun z hz ↦ ih hz) hf hy

/-- Real convergence of the generating series
$\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k = \phi_n^*(x \mid \alpha, \lambda)$
for all $\alpha, \lambda, x \in \mathbb{R}$ with $\lvert \alpha x \rvert < 1$ (`HasSum` form). -/
theorem hasSum_degSimsek_mul_pow_real (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    HasSum (fun k : ℕ ↦ degSimsek n k α lam * x ^ k) (realDegSimsekPolyFun n α lam x) := by
  let r : ℝ := if α = 0 then |x| + 1 else 1 / |α|
  have hrx : |x| < r := by
    by_cases hα : α = 0
    · simp only [r, hα, ↓reduceIte]
      linarith
    · simp only [r, hα, ↓reduceIte]
      rw [lt_div_iff₀' (abs_pos.mpr hα), ← abs_mul]
      exact hx
  have hy_bound : ∀ y : ℝ, |y| < r → |α * y| < 1 := by
    intro y hy
    by_cases hα : α = 0
    · simp [hα]
    · simp only [r, hα, ↓reduceIte, lt_div_iff₀' (abs_pos.mpr hα), ← abs_mul] at hy
      exact hy
  have hexp : ∀ y : ℝ, |y| < r →
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.degExp α (lam + 1)) * y ^ k)
        (Real.degenerateExp α (lam + 1) y) := fun y hy ↦ by
    refine (Real.hasSum_degenerateExp (hy_bound y hy)).congr_fun fun k ↦ ?_
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
    push_cast
    ring
  have hlog : ∀ y : ℝ, |y| < r →
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.degLog α) * y ^ k)
        (realDegSimsekLog α y) := fun y hy ↦
    hasSum_realDegSimsekLog (hy_bound y hy)
  let S : ℝ⟦X⟧ :=
    ∑ m ∈ Finset.range (n + 1),
      PowerSeries.C ((n.stirlingSecond m : ℝ) * lam ^ m) * PowerSeries.degLog α ^ m
  have hS : ∀ y : ℝ, |y| < r →
      HasSum (fun k : ℕ ↦ PowerSeries.coeff k S * y ^ k)
        (∑ m ∈ Finset.range (n + 1),
          (n.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α y ^ m) := by
    intro y hy
    have hterm : ∀ m ∈ Finset.range (n + 1),
        HasSum (fun k : ℕ ↦
            PowerSeries.coeff k
              (PowerSeries.C ((n.stirlingSecond m : ℝ) * lam ^ m) * PowerSeries.degLog α ^ m) *
              y ^ k)
          ((n.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α y ^ m) := by
      intro m _
      refine ((hasSum_coeff_pow_of_hasSum hlog m hy).mul_left
        ((n.stirlingSecond m : ℝ) * lam ^ m)).congr_fun fun k ↦ ?_
      rw [PowerSeries.coeff_C_mul]
      ring
    refine (hasSum_sum hterm).congr_fun fun k ↦ ?_
    simp only [S, map_sum, Finset.sum_mul]
  have hprod := hasSum_coeff_mul_pow_of_hasSum hexp hS hrx
  dsimp only [S] at hprod
  rw [← degSimsekPolySeries_eq, ← realDegSimsekPolyFun_def] at hprod
  simpa only [coeff_degSimsekPolySeries] using hprod

/-- Real convergence of the generating series
$\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k = \phi_n^*(x \mid \alpha, \lambda)$
for all $\alpha, \lambda, x \in \mathbb{R}$ with $\lvert \alpha x \rvert < 1$ (`tsum` form). -/
theorem tsum_degSimsek_mul_pow_real (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    ∑' k : ℕ, degSimsek n k α lam * x ^ k = realDegSimsekPolyFun n α lam x :=
  (hasSum_degSimsek_mul_pow_real n α lam hx).tsum_eq

end GeneratingFunction

/-! ### 2. Exponential generating function of phi_n^* -/

section ExponentialGeneratingFunction

/-- Formal exponential generating series of `degSimsekPolySeries`:
$\sum_{n=0}^{\infty} \phi_n^*(X \mid \alpha, \lambda) \frac{T^n}{n!} =
e_\alpha^{\lambda + 1}(X) \exp\!\bigl(\lambda L_\alpha(X) (e^T - 1)\bigr)$
in $(R\llbracket X \rrbracket)\llbracket T \rrbracket$. -/
theorem degSimsekPolySeries_egf {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    PowerSeries.mk (fun n : ℕ ↦
        algebraMap ℚ (R⟦X⟧) (n.factorial : ℚ)⁻¹ * degSimsekPolySeries R n α lam) =
      PowerSeries.C (PowerSeries.degExp α (lam + 1)) *
        (PowerSeries.exp (R⟦X⟧)).subst
          (PowerSeries.C (PowerSeries.C lam * PowerSeries.degLog α) *
            (PowerSeries.exp (R⟦X⟧) - 1)) := by
  have hbell := PowerSeries.exp_C_mul_degExp_sub_one (0 : R⟦X⟧)
    (PowerSeries.C lam * PowerSeries.degLog α)
  rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply] at hbell
  rw [hbell]
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, degSimsekPolySeries_eq,
    one_div]
  have hsum :
      degenerateBellPoly (0 : R⟦X⟧) (PowerSeries.C lam * PowerSeries.degLog α) n =
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.C ((n.stirlingSecond m : R) * lam ^ m) * PowerSeries.degLog α ^ m := by
    rw [degenerateBellPoly_zero_left]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, ← map_pow, ← map_natCast (PowerSeries.C : R →+* R⟦X⟧), ← mul_assoc, ← map_mul]
  rw [hsum, mul_left_comm]

private lemma realDegSimsekPolyFun_eq_degenerateExp_mul_degenerateBellPoly
    (n : ℕ) (α lam x : ℝ) :
    realDegSimsekPolyFun n α lam x =
      Real.degenerateExp α (lam + 1) x *
        degenerateBellPoly (0 : ℝ) (lam * realDegSimsekLog α x) n := by
  rw [realDegSimsekPolyFun_def, degenerateBellPoly_zero_left]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma degenerateExp_add_one_mul_exp_log_mul_exp_sub_one
    (α lam x t : ℝ) (hx : 0 < 1 + α * x) :
    Real.degenerateExp α (lam + 1) x *
        Real.exp (lam * realDegSimsekLog α x * (Real.exp t - 1)) =
      Real.degenerateExp α (lam * Real.exp t + 1) x := by
  by_cases hα : α = 0
  · subst hα
    simp only [Real.degenerateExp_zero_left, realDegSimsekLog_zero_left, ← Real.exp_add]
    congr 1
    ring
  · rw [Real.degenerateExp_of_ne_zero hα, Real.degenerateExp_of_ne_zero hα,
      realDegSimsekLog_of_ne_zero hα, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
      ← Real.exp_add]
    congr 1
    field_simp [hα]
    ring

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \phi_n^*(x \mid \alpha, \lambda) \frac{t^n}{n!} =
e_\alpha^{\lambda e^t + 1}(x)$ for all $\alpha, \lambda, x, t \in \mathbb{R}$ with
$0 < 1 + \alpha x$ (`HasSum` form). -/
theorem hasSum_degSimsekPolyFun_div_factorial_real (α lam x t : ℝ) (hx : 0 < 1 + α * x) :
    HasSum (fun n : ℕ ↦ realDegSimsekPolyFun n α lam x * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp α (lam * Real.exp t + 1) x) := by
  have ht : |(0 : ℝ) * t| < 1 := by simp
  have hbell := (Real.hasSum_degenerateBellPoly (lam := (0 : ℝ))
    (lam * realDegSimsekLog α x) ht).mul_left (Real.degenerateExp α (lam + 1) x)
  simp only [Real.degenerateExp_zero_left, one_mul] at hbell
  rw [degenerateExp_add_one_mul_exp_log_mul_exp_sub_one α lam x t hx] at hbell
  refine hbell.congr_fun fun n ↦ ?_
  rw [realDegSimsekPolyFun_eq_degenerateExp_mul_degenerateBellPoly]
  ring

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \phi_n^*(x \mid \alpha, \lambda) \frac{t^n}{n!} =
e_\alpha^{\lambda e^t + 1}(x)$ for all $\alpha, \lambda, x, t \in \mathbb{R}$ with
$0 < 1 + \alpha x$ (`tsum` form). -/
theorem tsum_degSimsekPolyFun_div_factorial_real (α lam x t : ℝ) (hx : 0 < 1 + α * x) :
    ∑' n : ℕ, realDegSimsekPolyFun n α lam x * (t ^ n / (n.factorial : ℝ)) =
      Real.degenerateExp α (lam * Real.exp t + 1) x :=
  (hasSum_degSimsekPolyFun_div_factorial_real α lam x t hx).tsum_eq

/-- Convergent double-series real exponential generating identity
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k\right)
\frac{t^n}{n!} = e_\alpha^{\lambda e^t + 1}(x)$ for all $\alpha, \lambda, x, t \in \mathbb{R}$
with $\lvert \alpha x \rvert < 1$. -/
theorem hasSum_tsum_degSimsek_div_factorial_real (α lam x t : ℝ) (hx : |α * x| < 1) :
    HasSum (fun n : ℕ ↦
        (∑' k : ℕ, degSimsek n k α lam * x ^ k) * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp α (lam * Real.exp t + 1) x) := by
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  refine (hasSum_degSimsekPolyFun_div_factorial_real α lam x t hpos).congr_fun fun n ↦ ?_
  rw [tsum_degSimsek_mul_pow_real n α lam hx]

end ExponentialGeneratingFunction

/-! ### 3. Relation with classical Simsek numbers and generating functions -/

section RelationWithClassicalSimsek

/-- Formal power-series substitution relation:
$\phi_n^*(L_\alpha(X) \mid 0, \lambda) = \phi_n^*(X \mid \alpha, \lambda)$
in $R\llbracket X \rrbracket$. -/
theorem subst_degSimsekPolySeries_zero_deg {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (α lam : R) :
    (degSimsekPolySeries R n 0 lam).subst (PowerSeries.degLog α) =
      degSimsekPolySeries R n α lam := by
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog α) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_degLog α)
  have hexp :
      (PowerSeries.degExp (0 : R) (lam + 1)).subst (PowerSeries.degLog α) =
        PowerSeries.degExp α (lam + 1) := by
    have hsub0 : PowerSeries.HasSubst (PowerSeries.C (lam + 1) * PowerSeries.degLog (0 : R)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [degExp_eq_subst_exp_C_mul_degLog (0 : R) (lam + 1),
      PowerSeries.subst_comp_subst_apply hsub0 hsub, PowerSeries.degLog_zero,
      PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_X hsub]
    exact (degExp_eq_subst_exp_C_mul_degLog α (lam + 1)).symm
  rw [degSimsekPolySeries_eq n 0 lam, degSimsekPolySeries_eq n α lam,
    PowerSeries.subst_mul hsub, hexp]
  congr 1
  rw [← PowerSeries.coe_substAlgHom hsub, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, PowerSeries.coe_substAlgHom hsub, PowerSeries.subst_C,
    PowerSeries.degLog_zero, PowerSeries.subst_X hsub]
  rfl

/-- Real specialization relation for $\alpha \neq 0$ and $0 < 1 + \alpha x$:
$\phi_n^*(x \mid \alpha, \lambda) =
\phi_n^*\!\left(\frac{\log(1 + \alpha x)}{\alpha} \;\middle|\; 0, \lambda\right)$. -/
theorem realDegSimsekPolyFun_eq_zero_deg_log_div (n : ℕ) {α : ℝ} (hα : α ≠ 0)
    (lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    realDegSimsekPolyFun n α lam x =
      realDegSimsekPolyFun n 0 lam (Real.log (1 + α * x) / α) := by
  simp only [realDegSimsekPolyFun_def, Real.degenerateExp_of_ne_zero hα,
    realDegSimsekLog_of_ne_zero hα, Real.degenerateExp_zero_left, realDegSimsekLog_zero_left]
  rw [Real.rpow_def_of_pos hx]
  congr 1
  congr 1
  ring

/-- Convergent classical Simsek series representation for $\alpha \neq 0$ and $0 < 1 + \alpha x$:
$\sum_{k=0}^{\infty} y_1(n, k; \lambda) \left(\frac{\log(1 + \alpha x)}{\alpha}\right)^k =
\phi_n^*(x \mid \alpha, \lambda)$ (`HasSum` form). -/
theorem hasSum_simsekNumber_mul_log_div_pow_real (n : ℕ) {α : ℝ} (hα : α ≠ 0)
    (lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    HasSum (fun k : ℕ ↦ simsekNumber n k lam * (Real.log (1 + α * x) / α) ^ k)
      (realDegSimsekPolyFun n α lam x) := by
  rw [realDegSimsekPolyFun_eq_zero_deg_log_div n hα lam hx]
  refine (hasSum_degSimsek_mul_pow_real n 0 lam
    (by simp : |(0 : ℝ) * (Real.log (1 + α * x) / α)| < 1)).congr_fun fun k ↦ ?_
  rw [degSimsek_zero_deg]

/-- Convergent classical Simsek series representation for $\alpha \neq 0$ and $0 < 1 + \alpha x$:
$\sum_{k=0}^{\infty} y_1(n, k; \lambda) \left(\frac{\log(1 + \alpha x)}{\alpha}\right)^k =
\phi_n^*(x \mid \alpha, \lambda)$ (`tsum` form). -/
theorem tsum_simsekNumber_mul_log_div_pow_real (n : ℕ) {α : ℝ} (hα : α ≠ 0)
    (lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    ∑' k : ℕ, simsekNumber n k lam * (Real.log (1 + α * x) / α) ^ k =
      realDegSimsekPolyFun n α lam x :=
  (hasSum_simsekNumber_mul_log_div_pow_real n hα lam hx).tsum_eq

/-- Generating-series equality between $y_{1, \alpha}^*$ and classical Simsek numbers $y_1$
for $\alpha \neq 0$ and $\lvert \alpha x \rvert < 1$:
$\sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k =
\sum_{k=0}^{\infty} y_1(n, k; \lambda) \left(\frac{\log(1 + \alpha x)}{\alpha}\right)^k$. -/
theorem tsum_degSimsek_eq_tsum_simsekNumber_log_div (n : ℕ) {α : ℝ} (hα : α ≠ 0)
    (lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    ∑' k : ℕ, degSimsek n k α lam * x ^ k =
      ∑' k : ℕ, simsekNumber n k lam * (Real.log (1 + α * x) / α) ^ k := by
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  rw [tsum_degSimsek_mul_pow_real n α lam hx,
    tsum_simsekNumber_mul_log_div_pow_real n hα lam hpos]

end RelationWithClassicalSimsek

/-! ### 4. Recurrence formula for phi_n^* -/

section RecurrenceFormula

private lemma stirlingSecond_succ_right_sum (n m : ℕ) :
    (n + 1).stirlingSecond (m + 1) =
      ∑ l ∈ Finset.range (n + 1), n.choose l * l.stirlingSecond m := by
  have hderiv :
      d⁄dX (PowerSeries.stirlingSecondPow ℚ (m + 1)) =
        PowerSeries.stirlingSecondPow ℚ m * PowerSeries.exp ℚ := by
    rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel, map_sub,
      PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    simp only [eq_ratCast, Rat.cast_eq_id, id_eq]
    rw [Nat.factorial_succ]
    push_cast
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hq :
        PowerSeries.C (1 / (((m : ℚ) + 1) * (m.factorial : ℚ))) *
            ((m : ℚ⟦X⟧) + 1) =
          PowerSeries.C (1 / (m.factorial : ℚ)) := by
      rw [← map_natCast PowerSeries.C m, ← map_one PowerSeries.C, ← map_add, ← map_mul]
      congr 1
      field_simp
    calc
      PowerSeries.C (1 / (((m : ℚ) + 1) * (m.factorial : ℚ))) *
          (((m : ℚ⟦X⟧) + 1) * (PowerSeries.exp ℚ - 1) ^ m * PowerSeries.exp ℚ)
        = (PowerSeries.C (1 / (((m : ℚ) + 1) * (m.factorial : ℚ))) *
              ((m : ℚ⟦X⟧) + 1)) *
            (PowerSeries.exp ℚ - 1) ^ m * PowerSeries.exp ℚ := by ring
      _ = PowerSeries.C (1 / (m.factorial : ℚ)) *
            (PowerSeries.exp ℚ - 1) ^ m * PowerSeries.exp ℚ := by rw [hq]
  have hcoeff := congrArg (PowerSeries.coeff n) hderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_exp, eq_ratCast,
    Rat.cast_eq_id, id_eq] at hcoeff
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq :
      ((n + 1).stirlingSecond (m + 1) : ℚ) =
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℚ) * (l.stirlingSecond m : ℚ) := by
    have hlhs :
        (n.factorial : ℚ) *
            (((n + 1).stirlingSecond (m + 1) : ℚ) / ((n + 1).factorial : ℚ) *
              ((n : ℚ) + 1)) =
          ((n + 1).stirlingSecond (m + 1) : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [← hlhs, hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hch : (n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
    have hlf : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hnlf : ((n - l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    field_simp [hlf, hnlf]
    rw [← hch]
    ring
  exact_mod_cast hq

private lemma sum_choose_smul_stirlingSecond_eq {A M : Type*} [CommRing A] [AddCommMonoid M]
    [Module A M] (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (n + 1),
        (n.choose l : A) • ∑ m ∈ Finset.range (l + 1), (l.stirlingSecond m : A) • f m =
      ∑ m ∈ Finset.range (n + 1), ((n + 1).stirlingSecond (m + 1) : A) • f m := by
  have hrect :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : A) • ∑ m ∈ Finset.range (l + 1), (l.stirlingSecond m : A) • f m =
        ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          ((n.choose l * l.stirlingSecond m : ℕ) : A) • f m := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Finset.smul_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hln))
      (fun m hm ↦ ?_) (fun m _ ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hm
      simp [Nat.stirlingSecond_eq_zero_of_lt hm.2]
    · rw [smul_smul, ← Nat.cast_mul]
  rw [hrect, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_smul, ← Nat.cast_sum, stirlingSecond_succ_right_sum n m]

/-- Formal recurrence formula for `degSimsekPolySeries`:
$\phi_{n+1}^*(X \mid \alpha, \lambda) =
\lambda L_\alpha(X) \sum_{\ell=0}^{n} \binom{n}{\ell} \phi_\ell^*(X \mid \alpha, \lambda)$
in $R\llbracket X \rrbracket$. -/
theorem degSimsekPolySeries_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (α lam : R) :
    degSimsekPolySeries R (n + 1) α lam =
      PowerSeries.C lam * PowerSeries.degLog α *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : R) • degSimsekPolySeries R l α lam := by
  rw [degSimsekPolySeries_eq (n + 1) α lam, Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, map_zero, add_zero]
  have hst :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : R) •
            ∑ m ∈ Finset.range (l + 1),
              PowerSeries.C ((l.stirlingSecond m : R) * lam ^ m) * PowerSeries.degLog α ^ m =
        ∑ m ∈ Finset.range (n + 1),
          ((n + 1).stirlingSecond (m + 1) : R) •
            (PowerSeries.C (lam ^ m) * PowerSeries.degLog α ^ m) := by
    have h := sum_choose_smul_stirlingSecond_eq (A := R) n
      (fun m ↦ PowerSeries.C (lam ^ m) * PowerSeries.degLog α ^ m)
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ congrArg ((n.choose l : R) • ·)
      (Finset.sum_congr rfl fun m _ ↦ ?_)) h
    rw [PowerSeries.smul_eq_C_mul, map_mul, mul_assoc]
  have hpoly :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : R) • degSimsekPolySeries R l α lam =
        PowerSeries.degExp α (lam + 1) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : R) •
              ∑ m ∈ Finset.range (l + 1),
                PowerSeries.C ((l.stirlingSecond m : R) * lam ^ m) *
                  PowerSeries.degLog α ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [degSimsekPolySeries_eq, Algebra.mul_smul_comm]
  rw [hpoly, hst, Finset.mul_sum, mul_comm (PowerSeries.C lam * PowerSeries.degLog α),
    mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.smul_eq_C_mul]
  simp only [map_mul, map_pow, pow_succ]
  ring

/-- General real recurrence formula for `realDegSimsekPolyFun`:
$\phi_{n+1}^*(x \mid \alpha, \lambda) =
\lambda L_\alpha(x) \sum_{\ell=0}^{n} \binom{n}{\ell} \phi_\ell^*(x \mid \alpha, \lambda)$
for all $\alpha, \lambda, x \in \mathbb{R}$. -/
theorem realDegSimsekPolyFun_succ_eq_mul_log (n : ℕ) (α lam x : ℝ) :
    realDegSimsekPolyFun (n + 1) α lam x =
      lam * realDegSimsekLog α x *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x := by
  rw [realDegSimsekPolyFun_def, Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
  have hst :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) *
            ∑ m ∈ Finset.range (l + 1),
              (l.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α x ^ m =
        ∑ m ∈ Finset.range (n + 1),
          ((n + 1).stirlingSecond (m + 1) : ℝ) * (lam ^ m * realDegSimsekLog α x ^ m) := by
    have h := sum_choose_smul_stirlingSecond_eq (A := ℝ) n
      (fun m ↦ lam ^ m * realDegSimsekLog α x ^ m)
    simpa only [smul_eq_mul, mul_assoc] using h
  have hpoly :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x =
        Real.degenerateExp α (lam + 1) x *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) *
              ∑ m ∈ Finset.range (l + 1),
                (l.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α x ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [realDegSimsekPolyFun_def]
    ring
  rw [hpoly, hst, Finset.mul_sum, mul_comm (lam * realDegSimsekLog α x),
    mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pow_succ, pow_succ]
  ring

/-- Real recurrence formula for `realDegSimsekPolyFun` when $\alpha \neq 0$ and $0 < 1 + \alpha x$:
$\phi_{n+1}^*(x \mid \alpha, \lambda) =
\frac{\lambda}{\alpha} \log(1 + \alpha x) \sum_{\ell=0}^{n} \binom{n}{\ell}
\phi_\ell^*(x \mid \alpha, \lambda)$. -/
theorem realDegSimsekPolyFun_succ (n : ℕ) {α : ℝ} (hα : α ≠ 0)
    (lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    realDegSimsekPolyFun (n + 1) α lam x =
      (lam / α) * Real.log (1 + α * x) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x := by
  rw [realDegSimsekPolyFun_eq_zero_deg_log_div (n + 1) hα lam hx,
    realDegSimsekPolyFun_succ_eq_mul_log, realDegSimsekLog_zero_left]
  simp_rw [← realDegSimsekPolyFun_eq_zero_deg_log_div _ hα lam hx]
  ring

/-- Real `tsum` recurrence formula on $\lvert \alpha x \rvert < 1$ for $\alpha \neq 0$. -/
theorem tsum_degSimsek_succ_mul_pow_real (n : ℕ) {α : ℝ} (hα : α ≠ 0)
    (lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    ∑' k : ℕ, degSimsek (n + 1) k α lam * x ^ k =
      (lam / α) * Real.log (1 + α * x) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * ∑' k : ℕ, degSimsek l k α lam * x ^ k := by
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  rw [tsum_degSimsek_mul_pow_real (n + 1) α lam hx, realDegSimsekPolyFun_succ n hα lam hpos]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [tsum_degSimsek_mul_pow_real l α lam hx]

end RecurrenceFormula

/-! ### 5. First-order derivative formula for phi_n^* -/

section FirstDerivative

private lemma one_add_C_mul_X_mul_derivative_eq {R : Type*} [CommRing R]
    (α : R) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.C α * PowerSeries.X) * d⁄dX f) =
      PowerSeries.coeff (k + 1) f * ((k + 1 : ℕ) : R) +
        α * (PowerSeries.coeff k f * (k : R)) := by
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
  cases k with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Formal first-order differential equation satisfied by `degSimsekPolySeries`:
$(1 + \alpha X) \frac{\mathrm{d}}{\mathrm{d}X} \phi_n^*(X \mid \alpha, \lambda) =
\lambda \sum_{\ell=0}^{n} \binom{n}{\ell} \phi_\ell^*(X \mid \alpha, \lambda) +
\phi_n^*(X \mid \alpha, \lambda)$ in $R\llbracket X \rrbracket$. -/
theorem one_add_C_mul_X_mul_derivative_degSimsekPolySeries
    {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (α lam : R) :
    (1 + PowerSeries.C α * PowerSeries.X) * d⁄dX (degSimsekPolySeries R n α lam) =
      PowerSeries.C lam *
          ∑ l ∈ Finset.range (n + 1), (n.choose l : R) • degSimsekPolySeries R l α lam +
        degSimsekPolySeries R n α lam := by
  ext k
  rw [one_add_C_mul_X_mul_derivative_eq, coeff_degSimsekPolySeries, degSimsek_succ_right n k α lam,
    inv_eq_one_div]
  push_cast
  rw [mul_right_comm _ _ ((k : R) + 1), inv_rat_algebraMap_mul_natCast, one_mul]
  simp only [map_add, map_sum, PowerSeries.coeff_C_mul, LinearMap.map_smul_of_tower,
    coeff_degSimsekPolySeries, smul_eq_mul]
  ring

private lemma hasDerivAt_degenerateExp_real (α c : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    HasDerivAt (Real.degenerateExp α c) ((c / (1 + α * x)) * Real.degenerateExp α c x) x := by
  by_cases hα : α = 0
  · subst hα
    rw [show Real.degenerateExp (0 : ℝ) c = fun y : ℝ ↦ Real.exp (c * y) from
      funext (Real.degenerateExp_zero_left c)]
    simp only [zero_mul, add_zero, div_one]
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  · have hlin : HasDerivAt (fun y : ℝ ↦ 1 + α * y) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).const_add 1
    have hrpow := hlin.rpow_const (Or.inl hx.ne') (p := c / α)
    rw [show Real.degenerateExp α c = fun y : ℝ ↦ (1 + α * y) ^ (c / α) from
      funext (Real.degenerateExp_of_ne_zero hα c)]
    refine hrpow.congr_deriv ?_
    rw [Real.rpow_sub_one hx.ne' (c / α)]
    field_simp [hα, hx.ne']

private lemma hasDerivAt_realDegSimsekLog (α : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    HasDerivAt (realDegSimsekLog α) (1 / (1 + α * x)) x := by
  by_cases hα : α = 0
  · subst hα
    rw [show realDegSimsekLog (0 : ℝ) = fun y : ℝ ↦ y from funext realDegSimsekLog_zero_left]
    simp only [zero_mul, add_zero, div_one]
    exact hasDerivAt_id x
  · have hlin : HasDerivAt (fun y : ℝ ↦ 1 + α * y) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).const_add 1
    rw [show realDegSimsekLog α = fun y : ℝ ↦ Real.log (1 + α * y) / α from
      funext (realDegSimsekLog_of_ne_zero hα)]
    refine ((hlin.log hx.ne').div_const α).congr_deriv ?_
    field_simp [hα, hx.ne']

private lemma sum_stirlingSecond_mul_nat_cast_pow (n : ℕ) (lam L : ℝ) :
    ∑ m ∈ Finset.range (n + 1),
        (n.stirlingSecond m : ℝ) * lam ^ m * (m : ℝ) * L ^ (m - 1) =
      lam * ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) *
            ∑ k ∈ Finset.range (l + 1), (l.stirlingSecond k : ℝ) * lam ^ k * L ^ k -
        lam * ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * lam ^ k * L ^ k := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  have hext :
      ∑ k ∈ Finset.range n,
          (n.stirlingSecond (k + 1) : ℝ) * lam ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * L ^ k =
        ∑ k ∈ Finset.range (n + 1),
          (((n + 1).stirlingSecond (k + 1) : ℝ) - (n.stirlingSecond k : ℝ)) *
            lam ^ (k + 1) * L ^ k := by
    rw [Finset.sum_range_succ _ n]
    have htop :
        (((n + 1).stirlingSecond (n + 1) : ℝ) - (n.stirlingSecond n : ℝ)) *
            lam ^ (n + 1) * L ^ n = 0 := by
      simp [Nat.stirlingSecond_self]
    rw [htop, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrec :
        ((n + 1).stirlingSecond (k + 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (n.stirlingSecond (k + 1) : ℝ) + (n.stirlingSecond k : ℝ) := by
      exact_mod_cast Nat.stirlingSecond_succ_succ n k
    linear_combination -lam ^ (k + 1) * L ^ k * hrec
  rw [hext]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
          (((n + 1).stirlingSecond (k + 1) : ℝ) - (n.stirlingSecond k : ℝ)) *
            lam ^ (k + 1) * L ^ k =
        (lam * ∑ k ∈ Finset.range (n + 1),
            ((n + 1).stirlingSecond (k + 1) : ℝ) * (lam ^ k * L ^ k)) -
          lam * ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * lam ^ k * L ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  have hst := sum_choose_smul_stirlingSecond_eq (A := ℝ) n (fun k ↦ lam ^ k * L ^ k)
  simp only [smul_eq_mul] at hst
  have hassoc :
      ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) *
            ∑ k ∈ Finset.range (l + 1), (l.stirlingSecond k : ℝ) * (lam ^ k * L ^ k) =
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) *
            ∑ k ∈ Finset.range (l + 1), (l.stirlingSecond k : ℝ) * lam ^ k * L ^ k :=
    Finset.sum_congr rfl fun l _ ↦ congrArg ((n.choose l : ℝ) * ·)
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hsplit, ← hst, hassoc]

/-- Analytic first-order derivative of `realDegSimsekPolyFun` on $0 < 1 + \alpha x$:
$\frac{d}{dx} \phi_n^*(x \mid \alpha, \lambda) = \frac{1}{1 + \alpha x} \left(
\lambda \sum_{\ell=0}^{n} \binom{n}{\ell} \phi_\ell^*(x \mid \alpha, \lambda) +
\phi_n^*(x \mid \alpha, \lambda) \right)$ (`HasDerivAt` form). -/
theorem hasDerivAt_realDegSimsekPolyFun (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    HasDerivAt (realDegSimsekPolyFun n α lam)
      ((1 / (1 + α * x)) *
        (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x +
          realDegSimsekPolyFun n α lam x)) x := by
  have hexp := hasDerivAt_degenerateExp_real α (lam + 1) hx
  have hlog := hasDerivAt_realDegSimsekLog α hx
  let S : ℕ → ℝ → ℝ := fun m y ↦
    ∑ k ∈ Finset.range (m + 1),
      (m.stirlingSecond k : ℝ) * lam ^ k * realDegSimsekLog α y ^ k
  have hS :
      HasDerivAt (S n)
        ((1 / (1 + α * x)) *
          ∑ m ∈ Finset.range (n + 1),
            (n.stirlingSecond m : ℝ) * lam ^ m * (m : ℝ) *
              realDegSimsekLog α x ^ (m - 1)) x := by
    have hterm : ∀ m ∈ Finset.range (n + 1),
        HasDerivAt (fun y : ℝ ↦ (n.stirlingSecond m : ℝ) * lam ^ m * realDegSimsekLog α y ^ m)
          ((1 / (1 + α * x)) *
            ((n.stirlingSecond m : ℝ) * lam ^ m * (m : ℝ) *
              realDegSimsekLog α x ^ (m - 1))) x := by
      intro m _
      refine ((hlog.pow m).const_mul ((n.stirlingSecond m : ℝ) * lam ^ m)).congr_deriv ?_
      ring
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.mul_sum]
  have hprod := hexp.mul hS
  change HasDerivAt (fun y : ℝ ↦ Real.degenerateExp α (lam + 1) y * S n y) _ x
  refine hprod.congr_deriv ?_
  rw [sum_stirlingSecond_mul_nat_cast_pow n lam (realDegSimsekLog α x)]
  set E : ℝ := Real.degenerateExp α (lam + 1) x
  have hsum_eq :
      (1 / (1 + α * x)) *
          (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x) =
        E * ((1 / (1 + α * x)) *
          (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * S l x)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (1 / (1 + α * x)) * (lam * ((n.choose l : ℝ) * (E * S l x))) =
      E * ((1 / (1 + α * x)) * (lam * ((n.choose l : ℝ) * S l x)))
    ring
  change ((lam + 1) / (1 + α * x)) * E * S n x +
      E * ((1 / (1 + α * x)) *
        (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * S l x - lam * S n x)) =
    (1 / (1 + α * x)) *
      (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x +
        E * S n x)
  rw [mul_add (1 / (1 + α * x)), hsum_eq]
  ring

/-- Analytic first-order derivative of `realDegSimsekPolyFun` on $0 < 1 + \alpha x$
(`deriv` form). -/
theorem deriv_realDegSimsekPolyFun (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : 0 < 1 + α * x) :
    deriv (realDegSimsekPolyFun n α lam) x =
      (1 / (1 + α * x)) *
        (lam * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x +
          realDegSimsekPolyFun n α lam x) :=
  (hasDerivAt_realDegSimsekPolyFun n α lam hx).deriv

private lemma tsum_degSimsek_eventuallyEq_realDegSimsekPolyFun
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    (fun y : ℝ ↦ ∑' k : ℕ, degSimsek n k α lam * y ^ k) =ᶠ[𝓝 x]
      realDegSimsekPolyFun n α lam := by
  have hopen : IsOpen {y : ℝ | |α * y| < 1} :=
    isOpen_Iio.preimage (by fun_prop : Continuous fun y : ℝ ↦ |α * y|)
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact tsum_degSimsek_mul_pow_real n α lam hy

/-- Analytic first-order derivative of the convergent power series
$x \mapsto \sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k$ on $\lvert \alpha x \rvert < 1$
(`HasDerivAt` form). -/
theorem hasDerivAt_tsum_degSimsek_mul_pow_real
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, degSimsek n k α lam * y ^ k)
      ((1 / (1 + α * x)) *
        (lam * ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * ∑' k : ℕ, degSimsek l k α lam * x ^ k +
          ∑' k : ℕ, degSimsek n k α lam * x ^ k)) x := by
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  have hd := (hasDerivAt_realDegSimsekPolyFun n α lam hpos).congr_of_eventuallyEq
    (tsum_degSimsek_eventuallyEq_realDegSimsekPolyFun n α lam hx)
  refine hd.congr_deriv ?_
  rw [tsum_degSimsek_mul_pow_real n α lam hx]
  have hsum :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * realDegSimsekPolyFun l α lam x =
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * ∑' k : ℕ, degSimsek l k α lam * x ^ k :=
    Finset.sum_congr rfl fun l _ ↦ by rw [tsum_degSimsek_mul_pow_real l α lam hx]
  rw [hsum]

/-- Analytic first-order derivative of the convergent power series
$x \mapsto \sum_{k=0}^{\infty} y_{1, \alpha}^*(n, k; \lambda) x^k$ on $\lvert \alpha x \rvert < 1$
(`deriv` form). -/
theorem deriv_tsum_degSimsek_mul_pow_real
    (n : ℕ) (α lam : ℝ) {x : ℝ} (hx : |α * x| < 1) :
    deriv (fun y : ℝ ↦ ∑' k : ℕ, degSimsek n k α lam * y ^ k) x =
      (1 / (1 + α * x)) *
        (lam * ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * ∑' k : ℕ, degSimsek l k α lam * x ^ k +
          ∑' k : ℕ, degSimsek n k α lam * x ^ k) :=
  (hasDerivAt_tsum_degSimsek_mul_pow_real n α lam hx).deriv

end FirstDerivative

/-! ### 6. Relation with Apostol-Euler numbers -/

section ApostolEulerRelation

private lemma apostolEulerNumber_binomial_recurrence_gen
    {K : Type*} [Field K] [CharZero K] {lam : K} (hlam : lam ≠ -1) (k : ℕ) :
    lam * ∑ r ∈ Finset.range (k + 1), (k.choose r : K) * apostolEulerNumber lam r +
      apostolEulerNumber lam k = if k = 0 then 2 else 0 := by
  have h := Polynomial.eval_apostolEuler_add_one_add hlam k (0 : K)
  rw [zero_add, Polynomial.eval_apostolEuler, Polynomial.eval_apostolEuler_zero] at h
  simp only [one_pow, mul_one] at h
  cases k with
  | zero => simpa using h
  | succ k => simpa [zero_pow (Nat.succ_ne_zero k)] using h

private lemma sum_choose_smul_binomial_rec_gen {A M : Type*} [CommRing A] [AddCommMonoid M]
    [Module A M] (n : ℕ) (c : A) (g : ℕ → A) (f : ℕ → M) :
    ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : A) * g (n - m)) •
          (c • ∑ l ∈ Finset.range (m + 1), (m.choose l : A) • f l + f m) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : A) *
          (c * ∑ r ∈ Finset.range (n - l + 1), ((n - l).choose r : A) * g r + g (n - l))) •
          f l := by
  simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  have hrect :
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
          ((n.choose m : A) * g (n - m)) • (c • (m.choose l : A) • f l) =
        ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          ((n.choose m : A) * (m.choose l : A) * g (n - m) * c) • f l := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hmn))
      (fun l hl ↦ ?_) (fun l _ ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hl
      simp [Nat.choose_eq_zero_of_lt hl.2]
    · rw [smul_smul, smul_smul]
      congr 1
      ring
  rw [hrect, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hzero :
      ∑ m ∈ Finset.range l,
          ((n.choose m : A) * (m.choose l : A) * g (n - m) * c) • f l = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm), Nat.cast_zero, mul_zero,
        zero_mul, zero_mul, zero_smul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hln), hzero, zero_add,
    Finset.sum_Ico_eq_sum_range, ← Finset.sum_smul]
  have hrefl :
      ∑ r ∈ Finset.range (n + 1 - l),
          (n.choose (l + r) : A) * ((l + r).choose l : A) * g (n - (l + r)) * c =
        (n.choose l : A) *
          (c * ∑ r ∈ Finset.range (n - l + 1), ((n - l).choose r : A) * g r) := by
    rw [show n + 1 - l = (n - l) + 1 by omega]
    have hterm :
        ∑ r ∈ Finset.range ((n - l) + 1),
            (n.choose (l + r) : A) * ((l + r).choose l : A) * g (n - (l + r)) * c =
          (n.choose l : A) *
            (c * ∑ r ∈ Finset.range ((n - l) + 1),
              ((n - l).choose r : A) * g ((n - l) - r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrnl : r ≤ n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsl : l ≤ l + r := Nat.le_add_right l r
      have hnat : n.choose (l + r) * (l + r).choose l = n.choose l * (n - l).choose r := by
        simpa [Nat.add_sub_cancel_left] using @Nat.choose_mul n (l + r) l hsl
      have hch : (n.choose (l + r) : A) * ((l + r).choose l : A) =
          (n.choose l : A) * ((n - l).choose r : A) := by
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → A) hnat
      rw [hch, show n - (l + r) = (n - l) - r by omega]
      ring
    rw [hterm]
    congr 2
    rw [← Finset.sum_range_reflect (fun r ↦ ((n - l).choose r : A) * g ((n - l) - r))
      (n - l + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrnl : r ≤ n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.add_sub_cancel, Nat.choose_symm hrnl, show n - l - (n - l - r) = r by omega]
  rw [hrefl, ← add_smul]
  congr 1
  ring

/-- Formal Apostol--Euler differential relation for `degSimsekPolySeries` over any
characteristic-zero field $K$ with $\lambda \neq -1$:
$(1 + \alpha X) \sum_{m=0}^{n} \binom{n}{m} \mathfrak{E}_{n - m}(\lambda)
\frac{\mathrm{d}}{\mathrm{d}X} \phi_m^*(X \mid \alpha, \lambda) =
2 \phi_n^*(X \mid \alpha, \lambda)$. -/
theorem sum_choose_apostolEulerNumber_mul_derivative_degSimsekPolySeries
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (α : K) {lam : K} (hlam : lam ≠ -1) :
    (1 + PowerSeries.C α * PowerSeries.X) *
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.C ((n.choose m : K) * apostolEulerNumber lam (n - m)) *
            d⁄dX (degSimsekPolySeries K m α lam) =
      (2 : K⟦X⟧) * degSimsekPolySeries K n α lam := by
  rw [Finset.mul_sum]
  have hterm :
      ∑ m ∈ Finset.range (n + 1),
          (1 + PowerSeries.C α * PowerSeries.X) *
            (PowerSeries.C ((n.choose m : K) * apostolEulerNumber lam (n - m)) *
              d⁄dX (degSimsekPolySeries K m α lam)) =
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : K) * apostolEulerNumber lam (n - m)) •
            (lam • ∑ l ∈ Finset.range (m + 1),
                (m.choose l : K) • degSimsekPolySeries K l α lam +
              degSimsekPolySeries K m α lam) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_left_comm, one_add_C_mul_X_mul_derivative_degSimsekPolySeries,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  rw [hterm, sum_choose_smul_binomial_rec_gen]
  have hsingle :
      ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : K) *
            (lam * ∑ r ∈ Finset.range (n - l + 1),
                ((n - l).choose r : K) * apostolEulerNumber lam r +
              apostolEulerNumber lam (n - l))) •
            degSimsekPolySeries K l α lam =
        ((n.choose n : K) *
          (lam * ∑ r ∈ Finset.range (n - n + 1),
              ((n - n).choose r : K) * apostolEulerNumber lam r +
            apostolEulerNumber lam (n - n))) •
          degSimsekPolySeries K n α lam := by
    refine Finset.sum_eq_single n (fun l hl hln ↦ ?_) (fun hmem ↦ ?_)
    · have hlt : l < n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl) |>.lt_of_ne hln
      rw [apostolEulerNumber_binomial_recurrence_gen hlam (n - l),
        ite_eq_right_iff.mpr (by omega), mul_zero, zero_smul]
    · exact absurd (Finset.self_mem_range_succ n) hmem
  rw [hsingle, Nat.sub_self, apostolEulerNumber_binomial_recurrence_gen hlam 0]
  simp [← map_ofNat PowerSeries.C 2, PowerSeries.smul_eq_C_mul]

/-- Real Apostol--Euler differential relation for `realDegSimsekPolyFun` on $0 < 1 + \alpha x$
with $\lambda \neq -1$:
$\sum_{m=0}^{n} \binom{n}{m} \mathfrak{E}_{n - m}(\lambda)
\frac{d}{dx} \phi_m^*(x \mid \alpha, \lambda) =
\frac{2}{1 + \alpha x} \phi_n^*(x \mid \alpha, \lambda)$. -/
theorem sum_choose_apostolEulerNumber_mul_deriv_realDegSimsekPolyFun
    (n : ℕ) (α : ℝ) {lam : ℝ} (hlam : lam ≠ -1) {x : ℝ} (hx : 0 < 1 + α * x) :
    ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * apostolEulerNumber lam (n - m) *
          deriv (realDegSimsekPolyFun m α lam) x =
      (2 / (1 + α * x)) * realDegSimsekPolyFun n α lam x := by
  have hterm :
      ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * apostolEulerNumber lam (n - m) *
            deriv (realDegSimsekPolyFun m α lam) x =
        (1 / (1 + α * x)) *
          ∑ m ∈ Finset.range (n + 1),
            ((n.choose m : ℝ) * apostolEulerNumber lam (n - m)) •
              (lam • ∑ l ∈ Finset.range (m + 1),
                  (m.choose l : ℝ) • realDegSimsekPolyFun l α lam x +
                realDegSimsekPolyFun m α lam x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [deriv_realDegSimsekPolyFun m α lam hx]
    simp_rw [smul_eq_mul]
    ring
  rw [hterm, sum_choose_smul_binomial_rec_gen]
  have hsingle :
      ∑ l ∈ Finset.range (n + 1),
          ((n.choose l : ℝ) *
            (lam * ∑ r ∈ Finset.range (n - l + 1),
                ((n - l).choose r : ℝ) * apostolEulerNumber lam r +
              apostolEulerNumber lam (n - l))) •
            realDegSimsekPolyFun l α lam x =
        ((n.choose n : ℝ) *
          (lam * ∑ r ∈ Finset.range (n - n + 1),
              ((n - n).choose r : ℝ) * apostolEulerNumber lam r +
            apostolEulerNumber lam (n - n))) •
          realDegSimsekPolyFun n α lam x := by
    refine Finset.sum_eq_single n (fun l hl hln ↦ ?_) (fun hmem ↦ ?_)
    · have hlt : l < n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl) |>.lt_of_ne hln
      rw [apostolEulerNumber_binomial_recurrence_gen hlam (n - l),
        ite_eq_right_iff.mpr (by omega), mul_zero, zero_smul]
    · exact absurd (Finset.self_mem_range_succ n) hmem
  rw [hsingle, Nat.sub_self, apostolEulerNumber_binomial_recurrence_gen hlam 0]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, ↓reduceIte, smul_eq_mul]
  ring

/-- Real Apostol--Euler differential relation on the convergent power series
$y \mapsto \sum_{k=0}^{\infty} y_{1, \alpha}^*(m, k; \lambda) y^k$ for $\lvert \alpha x \rvert < 1$
and $\lambda \neq -1$. -/
theorem sum_choose_apostolEulerNumber_mul_deriv_tsum_degSimsek
    (n : ℕ) (α : ℝ) {lam : ℝ} (hlam : lam ≠ -1) {x : ℝ} (hx : |α * x| < 1) :
    ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * apostolEulerNumber lam (n - m) *
          deriv (fun y : ℝ ↦ ∑' k : ℕ, degSimsek m k α lam * y ^ k) x =
      (2 / (1 + α * x)) * ∑' k : ℕ, degSimsek n k α lam * x ^ k := by
  have hpos : 0 < 1 + α * x := by linarith [(abs_lt.mp hx).1]
  rw [tsum_degSimsek_mul_pow_real n α lam hx,
    ← sum_choose_apostolEulerNumber_mul_deriv_realDegSimsekPolyFun n α hlam hpos]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(tsum_degSimsek_eventuallyEq_realDegSimsekPolyFun m α lam hx).deriv_eq]

end ApostolEulerRelation

end Papers.arxiv_2508_11720
