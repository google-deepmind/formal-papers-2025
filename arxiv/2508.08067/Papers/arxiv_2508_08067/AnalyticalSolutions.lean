module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Filomena Di Tommaso,
   Ilde Ferrara, "The univariate multinode Shepard method for the Caputo fractional derivatives:
   from Approximation to the solution of Bagley-Torvik equation", arXiv:2508.08067,
   https://arxiv.org/abs/2508.08067v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Bagley–Torvik Equations and Exact Analytical Benchmark Solutions

This module formalizes the continuous Bagley–Torvik differential operators, boundary value problem
(BVP), variable-coefficient BVP, and initial value problem (IVP) formulations, polynomial solution
uniqueness at fractional order $\alpha = 3/2$, and all nine exact analytical benchmark solutions
(plus formal discrepancy witnesses for compiled-source typographical inconsistencies) in Lean with
standard axioms:

1. **Operators and problem formulations (`bagleyTorvikOp`, `bagleyTorvikVarOp`, `BagleyTorvikBVP`,
   `BagleyTorvikVarBVP`, `BagleyTorvikIVP`)**: constant- and variable-coefficient operators using
   `MeasureTheory.caputoDerivOrder`, with two-point BVP and Cauchy IVP solution predicates.
2. **Order-$2$ Caputo power rules and polynomial uniqueness (`caputoDerivOrder_two_rpow`,
   `caputoDerivOrder_two_three_halves_pow`, `BagleyTorvikBVP.poly_solution_unique`,
   `BagleyTorvikIVP.poly_solution_unique`)**: Beta/Gamma Caputo formulas for real powers and
   monomials $t^k$, and polynomial uniqueness for $\alpha = 3/2, \lambda \ne 0, T > 0$ via degree
   parity of $\pi (\rho \Delta'' + \sigma \Delta)^2 = \lambda^2 X Q^2$.
3. **Exact BVP benchmark solutions (`bvpExample1`–`bvpExample6`, `ivpUnitLinear`)**: verified
   solutions (and polynomial uniqueness) for all six BVP benchmarks, including $x^{\alpha + 1} /
   \Gamma(\alpha + 1)$ and the variable-coefficient benchmark $(1 + x)^{-2}$.
4. **Exact IVP benchmark solutions and discrepancy witnesses (`ivpExample1Repaired`,
   `ivpExample1Literal`, `dawsonReal`, `dawsonImag`, `ivpExample2`, `paperFresnelS`,
   `paperFresnelC`, `ivpExample3Normalized`, `ivpExample3Repaired`, `ivpExample3Literal`)**:
   verified solutions for $x^{5/2}$, $e^x$ (with imaginary-axis Dawson bridge), and $\sin(\omega x)$
   (with Fresnel rescaling bridges), plus pointwise discrepancy counterexamples.

## Main declarations

* `Papers.arxiv_2508_08067.bagleyTorvikOp`, `Papers.arxiv_2508_08067.bagleyTorvikVarOp`,
  `Papers.arxiv_2508_08067.BagleyTorvikBVP`, `Papers.arxiv_2508_08067.BagleyTorvikVarBVP`,
  `Papers.arxiv_2508_08067.BagleyTorvikIVP`.
* `Papers.arxiv_2508_08067.caputoDerivOrder_two_rpow`,
  `Papers.arxiv_2508_08067.caputoDerivOrder_two_three_halves_pow`,
  `Papers.arxiv_2508_08067.BagleyTorvikBVP.poly_solution_unique`,
  `Papers.arxiv_2508_08067.BagleyTorvikIVP.poly_solution_unique`.
* `Papers.arxiv_2508_08067.bvpExample1_isSolution_poly_iff`–`bvpExample5_isSolution_poly_iff`,
  `Papers.arxiv_2508_08067.ivpUnitLinear_isSolution_poly_iff`,
  `Papers.arxiv_2508_08067.bvpExample4_isSolution`,
  `Papers.arxiv_2508_08067.bvpExample6_isSolution`.
* `Papers.arxiv_2508_08067.ivpExample1Repaired_isSolution`,
  `Papers.arxiv_2508_08067.ivpExample1Literal_op_ne`,
  `Papers.arxiv_2508_08067.ivpExample2_isSolution_exp`,
  `Papers.arxiv_2508_08067.ivpExample3Normalized_isSolution`,
  `Papers.arxiv_2508_08067.ivpExample3Repaired_isSolution`,
  `Papers.arxiv_2508_08067.ivpExample3Literal_op_ne_at_one_half`.

## Source correspondence

`paper.tex`:
* Section 4:
  `bagleyTorvikOp`, `bagleyTorvikVarOp`, `BagleyTorvikBVP`, `BagleyTorvikVarBVP`, `BagleyTorvikIVP`.
* Section 6.2: Example 4 (`bvpExample1`, `ivpUnitLinear`),
  Example 5 (`bvpExample2`, `bvpExample2Poly`), Example 6
  (`bvpExample3`, `bvpExample3Poly`), Example 7 (`bvpExample5`, `bvpExample5Poly`),
  Example 8 (`bvpExample4`, `bvpExample4Sol`), Example 9 (`bvpExample6`,
  `bvpExample6Sol`, `bvpExample6Literal`, `not_bvpExample6Literal_isSolution`).
* Section 6.3: Example 10 (`ivpExample1Sol`, `ivpExample1Repaired`,
  `ivpExample1Literal`, `ivpExample1Literal_op_ne`), Example 11 (`dawsonReal`,
  `dawsonImag`, `dawsonImag_div_I_sqrt_pi`, `ivpExample2`), Example 12 (`paperFresnelS`,
  `paperFresnelC`, `ivpExample3Normalized`, `ivpExample3Repaired`, `ivpExample3Literal`,
  `ivpExample3Literal_op_ne_at_one_half`).

## Formalization Notes

* Section 6.2: prints $y(0) = 0$ for $y(x) = (1 + x)^{-2}$, whereas
  $y(0) = 1$; see `bvpExample6` ($\gamma_1 = 1$) and `not_bvpExample6Literal_isSolution`.
* Section 6.3: prints $\frac{3}{40\sqrt{\pi}} x$ instead of
  $\frac{3\sqrt{\pi}}{160} x$ for $y(x) = x^{5/2}$; see `ivpExample1Literal_op_ne` and
  `ivpExample1Repaired_isSolution`.
* Section 6.3: combines normalized-Fresnel prefactor/arguments with
  unnormalized $S(x) = \int_0^x \sin(t^2)\,\mathrm{d}t$, $C(x) = \int_0^x \cos(t^2)\,\mathrm{d}t$;
  see `ivpExample3Literal_op_ne_at_one_half`, `ivpExample3Normalized_isSolution`, and
  `ivpExample3Repaired_isSolution`.
-/

public section

open Set
open scoped Polynomial Topology

namespace Papers.arxiv_2508_08067

/-! ### 1. Continuous Bagley–Torvik Operators, BVP, and IVP Formulations -/

/-- Constant-coefficient continuous Bagley–Torvik differential operator
$\rho y''(x) + \lambda ({}^C D_{0^+}^{m, \alpha} y)(x) + \sigma y(x)$. -/
@[expose] noncomputable def bagleyTorvikOp (ρ lam σ : ℝ) (m : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρ * iteratedDeriv 2 y x + lam * MeasureTheory.caputoDerivOrder m α 0 y x + σ * y x

/-- Definitional unfolding of `bagleyTorvikOp`. -/
theorem bagleyTorvikOp_def (ρ lam σ : ℝ) (m : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    bagleyTorvikOp ρ lam σ m α y x =
      ρ * iteratedDeriv 2 y x + lam * MeasureTheory.caputoDerivOrder m α 0 y x + σ * y x := rfl

/-- Variable-coefficient continuous Bagley–Torvik differential operator
$\rho y''(x) + \lambda ({}^C D_{0^+}^{m, \alpha} y)(x) + \sigma(x) y(x)$. -/
@[expose] noncomputable def bagleyTorvikVarOp (ρ lam : ℝ) (σ : ℝ → ℝ) (m : ℕ) (α : ℝ)
    (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  ρ * iteratedDeriv 2 y x + lam * MeasureTheory.caputoDerivOrder m α 0 y x + σ x * y x

/-- Definitional unfolding of `bagleyTorvikVarOp`. -/
theorem bagleyTorvikVarOp_def (ρ lam : ℝ) (σ : ℝ → ℝ) (m : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    bagleyTorvikVarOp ρ lam σ m α y x =
      ρ * iteratedDeriv 2 y x + lam * MeasureTheory.caputoDerivOrder m α 0 y x + σ x * y x := rfl

/-- Constant $\sigma(x) \equiv \sigma_0$ reduces `bagleyTorvikVarOp` to `bagleyTorvikOp`. -/
@[simp]
theorem bagleyTorvikVarOp_const (ρ lam σ₀ : ℝ) (m : ℕ) (α : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    bagleyTorvikVarOp ρ lam (fun _ ↦ σ₀) m α y x = bagleyTorvikOp ρ lam σ₀ m α y x := rfl

/-- Continuous two-point Bagley–Torvik boundary value problem on $(0, T)$ with Dirichlet boundary
values $y(0) = \gamma_1$ and $y(T) = \gamma_2$. -/
@[ext] structure BagleyTorvikBVP where
  /-- Differential-equation coefficients, endpoint $T$, and boundary values $\gamma_1, \gamma_2$. -/
  (ρ lam σ T γ₁ γ₂ : ℝ)
  /-- Integer ceiling $m$ of the Caputo fractional order. -/
  m : ℕ
  /-- Fractional differentiation order $\alpha$. -/
  α : ℝ
  /-- Right-hand side forcing function $h : \mathbb{R} \to \mathbb{R}$. -/
  h : ℝ → ℝ

/-- Solution predicate for a constant-coefficient Bagley–Torvik BVP on $(0, T)$. -/
@[expose] def BagleyTorvikBVP.IsSolution (P : BagleyTorvikBVP) (y : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧ y 0 = P.γ₁ ∧ y P.T = P.γ₂

/-- Definitional unfolding of `BagleyTorvikBVP.IsSolution`. -/
theorem BagleyTorvikBVP.isSolution_def (P : BagleyTorvikBVP) (y : ℝ → ℝ) : P.IsSolution y =
    ((∀ x ∈ Ioo 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
      y 0 = P.γ₁ ∧ y P.T = P.γ₂) := rfl

/-- Equivalence characterization of `BagleyTorvikBVP.IsSolution`. -/
@[simp, grind =] theorem BagleyTorvikBVP.isSolution_iff (P : BagleyTorvikBVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔ (∀ x ∈ Ioo 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
      y 0 = P.γ₁ ∧ y P.T = P.γ₂ := Iff.rfl

/-- Continuous two-point variable-coefficient Bagley–Torvik boundary value problem on $(0, T)$ with
Dirichlet boundary values $y(0) = \gamma_1$ and $y(T) = \gamma_2$. -/
@[ext] structure BagleyTorvikVarBVP where
  /-- Leading and fractional coefficients $\rho, \lambda$. -/
  (ρ lam : ℝ)
  /-- Variable zeroth-order coefficient $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  σ : ℝ → ℝ
  /-- Endpoint $T$ and boundary values $\gamma_1, \gamma_2$. -/
  (T γ₁ γ₂ : ℝ)
  /-- Integer ceiling $m$ of the Caputo fractional order. -/
  m : ℕ
  /-- Fractional differentiation order $\alpha$. -/
  α : ℝ
  /-- Right-hand side forcing function $h : \mathbb{R} \to \mathbb{R}$. -/
  h : ℝ → ℝ

/-- Solution predicate for a variable-coefficient Bagley–Torvik BVP on $(0, T)$. -/
@[expose] def BagleyTorvikVarBVP.IsSolution (P : BagleyTorvikVarBVP) (y : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo 0 P.T, bagleyTorvikVarOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
    y 0 = P.γ₁ ∧ y P.T = P.γ₂

/-- Definitional unfolding of `BagleyTorvikVarBVP.IsSolution`. -/
theorem BagleyTorvikVarBVP.isSolution_def (P : BagleyTorvikVarBVP) (y : ℝ → ℝ) : P.IsSolution y =
    ((∀ x ∈ Ioo 0 P.T, bagleyTorvikVarOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
      y 0 = P.γ₁ ∧ y P.T = P.γ₂) := rfl

/-- Equivalence characterization of `BagleyTorvikVarBVP.IsSolution`. -/
@[simp, grind =] theorem BagleyTorvikVarBVP.isSolution_iff (P : BagleyTorvikVarBVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔ (∀ x ∈ Ioo 0 P.T, bagleyTorvikVarOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
      y 0 = P.γ₁ ∧ y P.T = P.γ₂ := Iff.rfl

/-- Continuous Bagley–Torvik Cauchy initial value problem on $(0, T]$ with initial conditions
$y(0) = \gamma_1$ and $y'(0) = \gamma_2$. -/
@[ext] structure BagleyTorvikIVP where
  /-- Differential-equation coefficients, endpoint $T$, and initial data $\gamma_1, \gamma_2$. -/
  (ρ lam σ T γ₁ γ₂ : ℝ)
  /-- Integer ceiling $m$ of the Caputo fractional order. -/
  m : ℕ
  /-- Fractional differentiation order $\alpha$. -/
  α : ℝ
  /-- Right-hand side forcing function $h : \mathbb{R} \to \mathbb{R}$. -/
  h : ℝ → ℝ

/-- Solution predicate for a Bagley–Torvik IVP on $(0, T]$. -/
@[expose] def BagleyTorvikIVP.IsSolution (P : BagleyTorvikIVP) (y : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioc 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
    y 0 = P.γ₁ ∧ deriv y 0 = P.γ₂

/-- Definitional unfolding of `BagleyTorvikIVP.IsSolution`. -/
theorem BagleyTorvikIVP.isSolution_def (P : BagleyTorvikIVP) (y : ℝ → ℝ) : P.IsSolution y =
    ((∀ x ∈ Ioc 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
      y 0 = P.γ₁ ∧ deriv y 0 = P.γ₂) := rfl

/-- Equivalence characterization of `BagleyTorvikIVP.IsSolution`. -/
@[simp, grind =] theorem BagleyTorvikIVP.isSolution_iff (P : BagleyTorvikIVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔ (∀ x ∈ Ioc 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ P.m P.α y x = P.h x) ∧
      y 0 = P.γ₁ ∧ deriv y 0 = P.γ₂ := Iff.rfl

/-! ### 2. Power/Monomial Caputo Evaluations (`m = 2`) and Polynomial Solution Uniqueness -/

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

private lemma gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]; ring

private lemma gamma_seven_halves : Real.Gamma (7 / 2 : ℝ) = 15 * Real.sqrt Real.pi / 8 := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    gamma_five_halves]; ring

private lemma gamma_nine_halves : Real.Gamma (9 / 2 : ℝ) = 105 * Real.sqrt Real.pi / 16 := by
  rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    gamma_seven_halves]; ring

private lemma caputoDerivOrder_two_const_mul (α c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    MeasureTheory.caputoDerivOrder 2 α 0 (fun t ↦ c * f t) x =
      c * MeasureTheory.caputoDerivOrder 2 α 0 f x := by
  simpa only [Pi.smul_def, smul_eq_mul] using
    MeasureTheory.caputoDerivOrder_const_smul 2 α 0 c f x

private lemma caputoDerivOrder_two_add {α : ℝ} (hα : α < 2) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    MeasureTheory.caputoDerivOrder 2 α 0 (fun t ↦ f t + g t) x =
      MeasureTheory.caputoDerivOrder 2 α 0 f x + MeasureTheory.caputoDerivOrder 2 α 0 g x := by
  simp only [MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
  rw [show iteratedDeriv 2 (fun t ↦ f t + g t) = iteratedDeriv 2 f + iteratedDeriv 2 g from
      funext fun t ↦ iteratedDeriv_add hf.contDiffAt hg.contDiffAt,
    MeasureTheory.riemannLiouvilleIntegral_add
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn)
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn)]

private lemma caputoDerivOrder_two_sub {α : ℝ} (hα : α < 2) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    MeasureTheory.caputoDerivOrder 2 α 0 (fun t ↦ f t - g t) x =
      MeasureTheory.caputoDerivOrder 2 α 0 f x - MeasureTheory.caputoDerivOrder 2 α 0 g x := by
  simp only [MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
  rw [show iteratedDeriv 2 (fun t ↦ f t - g t) = iteratedDeriv 2 f - iteratedDeriv 2 g from
      funext fun t ↦ iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,
    MeasureTheory.riemannLiouvilleIntegral_sub
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        (hf.continuous_iteratedDeriv 2 le_rfl).continuousOn)
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn)]

/-- Order-$2$ left-sided Caputo power rule anchored at $0$: for $\alpha < 2$, $\beta > 1$, and
$x > 0$, $({}^C D_{0^+}^{2, \alpha}(t \mapsto t^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \alpha)} x^{\beta - \alpha}$. -/
theorem caputoDerivOrder_two_rpow {α β x : ℝ} (hα : α < 2) (hβ : 1 < β) (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 α 0 (fun t : ℝ ↦ t ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (β + 1 - α)) * x ^ (β - α) := by
  rw [MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        (iteratedDeriv 2 (fun t : ℝ ↦ t ^ β)) x =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) 0
        ((β * (β - 1)) • fun t : ℝ ↦ (t - 0) ^ (β - 2)) x := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    rw [show (fun s : ℝ ↦ s ^ β) = fun s : ℝ ↦ (s - 0) ^ β from funext fun s ↦ by simp,
      MeasureTheory.iteratedDeriv_sub_rpow 2 β ht.1]
    simp [Finset.prod_range_succ, smul_eq_mul]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hx, sub_zero,
    show 2 - α + (β - 2) + 1 = β + 1 - α by ring, show 2 - α + (β - 2) = β - α by ring,
    Real.Gamma_add_one (by linarith : β ≠ 0), show β - 2 + 1 = β - 1 by ring,
    show Real.Gamma β = (β - 1) * Real.Gamma (β - 1) from by
      simpa [sub_add_cancel] using Real.Gamma_add_one (s := β - 1) (by linarith)]
  ring

/-- Order-$2$ Caputo fractional derivative of a low-degree monomial $t^k$ ($k < 2$) vanishes
identically. -/
theorem caputoDerivOrder_two_pow_of_lt {k : ℕ} (hk : k < 2) (α x : ℝ) :
    MeasureTheory.caputoDerivOrder 2 α 0 (fun t : ℝ ↦ t ^ k) x = 0 := by
  interval_cases k
  · simpa using MeasureTheory.caputoDerivOrder_const (by omega) α 0 (1 : ℝ) x
  · rw [MeasureTheory.caputoDerivOrder_def,
      show iteratedDeriv 2 (fun t : ℝ ↦ t ^ 1) = 0 from
        funext fun t ↦ by simp [iteratedDeriv_succ],
      MeasureTheory.riemannLiouvilleIntegral_zero]

/-- Specialization of `caputoDerivOrder_two_pow_of_lt` to order $\alpha = 3/2$. -/
theorem caputoDerivOrder_two_three_halves_pow_of_lt {k : ℕ} (hk : k < 2) (x : ℝ) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ k) x = 0 :=
  caputoDerivOrder_two_pow_of_lt hk (3 / 2) x

/-- Order-$2$ Caputo fractional derivative of $t^k$ at $\alpha = 3/2$ for $k \ge 2$ and $x > 0$:
$({}^C D_{0^+}^{2, 3/2}(t \mapsto t^k))(x) =
\frac{\Gamma(k + 1)}{\Gamma(k - 1/2)} x^{k - 3/2}$. -/
theorem caputoDerivOrder_two_three_halves_pow {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ k) x =
      (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) - 1 / 2)) * x ^ ((k : ℝ) - 3 / 2) := by
  rw [MeasureTheory.caputoDerivOrder_congr (g := fun t : ℝ ↦ t ^ (k : ℝ))
      (fun t _ ↦ (Real.rpow_natCast t k).symm),
    caputoDerivOrder_two_rpow (by norm_num) (by exact_mod_cast (by omega : 1 < k)) hx,
    show (k : ℝ) + 1 - 3 / 2 = (k : ℝ) - 1 / 2 by ring]

/-- Explicit Caputo derivative of $t^2$ at order $\alpha = 3/2$ for $x > 0$:
$({}^C D_{0^+}^{2, 3/2}(t \mapsto t^2))(x) = \frac{4}{\sqrt{\pi}} \sqrt{x}$. -/
theorem caputoDerivOrder_two_three_halves_sq {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 2) x =
      (4 / Real.sqrt Real.pi) * Real.sqrt x := by
  rw [caputoDerivOrder_two_three_halves_pow (by omega) hx, Nat.cast_ofNat,
    show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.Gamma_ofNat_eq_factorial, Nat.factorial_two,
    Nat.cast_ofNat, gamma_three_halves, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Equivalent $\Gamma(3/2)$ form of `caputoDerivOrder_two_three_halves_sq` for $x > 0$:
$({}^C D_{0^+}^{2, 3/2}(t \mapsto t^2))(x) = \frac{2 x^{1/2}}{\Gamma(3/2)}$. -/
theorem caputoDerivOrder_two_three_halves_sq_gamma {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 2) x =
      2 * x ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
  rw [caputoDerivOrder_two_three_halves_sq hx, gamma_three_halves, Real.sqrt_eq_rpow x]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Explicit Caputo derivative of $t^3$ at order $\alpha = 3/2$ for $x > 0$:
$({}^C D_{0^+}^{2, 3/2}(t \mapsto t^3))(x) = \frac{8}{\sqrt{\pi}} x \sqrt{x}$. -/
theorem caputoDerivOrder_two_three_halves_cube {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 3) x =
      (8 / Real.sqrt Real.pi) * x * Real.sqrt x := by
  rw [caputoDerivOrder_two_three_halves_pow (by omega) hx, Nat.cast_ofNat,
    show (3 : ℝ) + 1 = 4 by norm_num, show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num,
    show (3 : ℝ) - 3 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.Gamma_ofNat_eq_factorial,
    show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat, gamma_five_halves]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Explicit Caputo derivative of $t^4$ at order $\alpha = 3/2$ for $x > 0$:
$({}^C D_{0^+}^{2, 3/2}(t \mapsto t^4))(x) = \frac{64}{5\sqrt{\pi}} x^2 \sqrt{x}$. -/
theorem caputoDerivOrder_two_three_halves_pow_four {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 4) x =
      (64 / (5 * Real.sqrt Real.pi)) * x ^ 2 * Real.sqrt x := by
  rw [caputoDerivOrder_two_three_halves_pow (by omega) hx, Nat.cast_ofNat,
    show (4 : ℝ) + 1 = 5 by norm_num, show (4 : ℝ) - 1 / 2 = 7 / 2 by norm_num,
    show (4 : ℝ) - 3 / 2 = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.Gamma_ofNat_eq_factorial,
    show Nat.factorial 4 = 24 by decide, Nat.cast_ofNat, gamma_seven_halves]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Explicit Caputo derivative of $t^5$ at order $\alpha = 3/2$ for $x > 0$:
$({}^C D_{0^+}^{2, 3/2}(t \mapsto t^5))(x) = \frac{128}{7\sqrt{\pi}} x^3 \sqrt{x}$. -/
theorem caputoDerivOrder_two_three_halves_pow_five {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 5) x =
      (128 / (7 * Real.sqrt Real.pi)) * x ^ 3 * Real.sqrt x := by
  rw [caputoDerivOrder_two_three_halves_pow (by omega) hx, Nat.cast_ofNat,
    show (5 : ℝ) + 1 = 6 by norm_num, show (5 : ℝ) - 1 / 2 = 9 / 2 by norm_num,
    show (5 : ℝ) - 3 / 2 = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.Gamma_ofNat_eq_factorial,
    show Nat.factorial 5 = 120 by decide, Nat.cast_ofNat, gamma_nine_halves]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

private lemma iteratedDeriv_two_eval_poly (P : ℝ[X]) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ P.eval t) x = P.derivative.derivative.eval x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.derivative.eval t from
      funext fun t ↦ P.deriv, P.derivative.deriv]

private lemma riemannLiouvilleIntegral_half_sum_pow (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun t : ℝ ↦ ∑ i ∈ Finset.range n, c i * t ^ i) x =
      ∑ i ∈ Finset.range n,
        c i * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t ^ i) x := by
  induction n with
  | zero =>
    rw [show (fun t : ℝ ↦ ∑ i ∈ Finset.range 0, c i * t ^ i) = 0 from
      funext fun _ ↦ Finset.sum_range_zero _,
      MeasureTheory.riemannLiouvilleIntegral_zero, Finset.sum_range_zero]
  | succ n ih =>
    have hsum : (fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 1), c i * t ^ i) =
        (fun t : ℝ ↦ ∑ i ∈ Finset.range n, c i * t ^ i) + fun t : ℝ ↦ c n * t ^ n :=
      funext fun t ↦ Finset.sum_range_succ (fun i ↦ c i * t ^ i) n
    have hint1 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 2) 0
        (fun t : ℝ ↦ ∑ i ∈ Finset.range n, c i * t ^ i) x :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) (by fun_prop)
    have hint2 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 2) 0
        (fun t : ℝ ↦ c n * t ^ n) x :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) (by fun_prop)
    have hsmul : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ c n * t ^ n) x =
        c n * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t ^ n) x := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        MeasureTheory.riemannLiouvilleIntegral_const_smul (1 / 2) 0 (c n) (fun t : ℝ ↦ t ^ n) x
    rw [hsum, MeasureTheory.riemannLiouvilleIntegral_add hint1 hint2, ih, hsmul,
      Finset.sum_range_succ]

private noncomputable def polyCaputoQuot (P : ℝ[X]) : ℝ[X] :=
  let R := P.derivative.derivative
  ∑ i ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff i *
      (Real.Gamma ((i : ℝ) + 1) * Real.sqrt Real.pi / Real.Gamma ((i : ℝ) + 3 / 2))) *
      Polynomial.X ^ i

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom t) f s

private lemma contDiff_eval_poly (P : ℝ[X]) : ContDiff ℝ 2 fun t : ℝ ↦ P.eval t := by
  rw [show (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i from
    funext fun t ↦ by conv_lhs => rw [P.as_sum_range]; simp [eval_finset_sum_real]]
  fun_prop

private lemma caputoDerivOrder_two_three_halves_eval_poly (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ P.eval t) x =
      (1 / Real.sqrt Real.pi) * Real.sqrt x * (polyCaputoQuot P).eval x := by
  set R : ℝ[X] := P.derivative.derivative
  rw [MeasureTheory.caputoDerivOrder_def, show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num,
    show iteratedDeriv 2 (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ R.eval t from
      funext (iteratedDeriv_two_eval_poly P),
    show (fun t : ℝ ↦ R.eval t) =
        fun t : ℝ ↦ ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * t ^ i from
      funext fun t ↦ by conv_lhs => rw [R.as_sum_range]; simp [eval_finset_sum_real],
    riemannLiouvilleIntegral_half_sum_pow]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hterm : ∀ i : ℕ, MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t ^ i) x =
      (1 / Real.sqrt Real.pi) * Real.sqrt x *
        ((Real.Gamma ((i : ℝ) + 1) * Real.sqrt Real.pi / Real.Gamma ((i : ℝ) + 3 / 2)) *
          x ^ i) := fun i ↦ by
    rw [MeasureTheory.riemannLiouvilleIntegral_congr (g := fun t : ℝ ↦ (t - 0) ^ (i : ℝ))
        (fun t _ ↦ by simp [Real.rpow_natCast]),
      MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) i]) hx, sub_zero,
      show (1 / 2 : ℝ) + (i : ℝ) + 1 = (i : ℝ) + 3 / 2 by ring,
      Real.rpow_add hx, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    field_simp [hpi]
  simp_rw [hterm]; dsimp only [polyCaputoQuot]; rw [eval_finset_sum_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

private lemma derivative_derivative_eq_zero_of_polyCaputoQuot_eq_zero {P : ℝ[X]}
    (hQ : polyCaputoQuot P = 0) : P.derivative.derivative = 0 := by
  ext j; rw [Polynomial.coeff_zero]
  by_cases hj : j < P.derivative.derivative.natDegree + 1
  · have hcj : (polyCaputoQuot P).coeff j = 0 := by rw [hQ, Polynomial.coeff_zero]
    dsimp only [polyCaputoQuot] at hcj
    rw [← Polynomial.lcoeff_apply (R := ℝ), map_sum] at hcj
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hj, ↓reduceIte] at hcj
    have hpos : 0 < Real.Gamma ((j : ℝ) + 1) * Real.sqrt Real.pi /
        Real.Gamma ((j : ℝ) + 3 / 2) := by
      have : 0 < (j : ℝ) + 1 := by positivity
      have : 0 < (j : ℝ) + 3 / 2 := by positivity
      positivity
    exact (mul_eq_zero.mp hcj).resolve_right hpos.ne'
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma eq_affine_of_derivative_derivative_eq_zero {Δ : ℝ[X]}
    (hΔ : Δ.derivative.derivative = 0) :
    Δ = Polynomial.C (Δ.coeff 0) + Polynomial.C (Δ.coeff 1) * Polynomial.X := by
  ext n; rcases n with _ | _ | k
  · simp
  · simp
  · have hk : Δ.derivative.derivative.coeff k = 0 := by rw [hΔ, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hk
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k + 1 : ℝ) + 1 ≠ 0 := by positivity
    have hk' : Δ.coeff (k + 2) * ((k + 1 : ℝ) + 1) * ((k : ℝ) + 1) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hk
    have hc := ((mul_eq_zero.mp hk').resolve_right h1 |> mul_eq_zero.mp).resolve_right h2
    simp [hc]

private lemma bagleyTorvikOp_eval_poly_sub (ρ lam σ : ℝ) (P₁ P₂ : ℝ[X]) (x : ℝ) :
    bagleyTorvikOp ρ lam σ 2 (3 / 2) (fun t ↦ (P₁ - P₂).eval t) x =
      bagleyTorvikOp ρ lam σ 2 (3 / 2) (fun t ↦ P₁.eval t) x -
        bagleyTorvikOp ρ lam σ 2 (3 / 2) (fun t ↦ P₂.eval t) x := by
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ (P₁ - P₂).eval t) x =
      iteratedDeriv 2 (fun t : ℝ ↦ P₁.eval t) x - iteratedDeriv 2 (fun t : ℝ ↦ P₂.eval t) x := by
    rw [iteratedDeriv_two_eval_poly, iteratedDeriv_two_eval_poly, iteratedDeriv_two_eval_poly]
    simp
  have hcap : MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ (P₁ - P₂).eval t) x =
      MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ P₁.eval t) x -
        MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ P₂.eval t) x := by
    rw [show (fun t : ℝ ↦ (P₁ - P₂).eval t) = fun t ↦ P₁.eval t - P₂.eval t from
      funext fun t ↦ Polynomial.eval_sub P₁ P₂ t]
    exact caputoDerivOrder_two_sub (by norm_num) (contDiff_eval_poly P₁) (contDiff_eval_poly P₂) x
  rw [bagleyTorvikOp_def, bagleyTorvikOp_def, bagleyTorvikOp_def, h2, hcap, Polynomial.eval_sub]
  ring

private lemma derivative_derivative_eq_zero_of_op_eq_zero {ρ lam σ T : ℝ} {Δ : ℝ[X]}
    (hlam : lam ≠ 0) (hT : 0 < T)
    (hop : ∀ x ∈ Ioo 0 T, bagleyTorvikOp ρ lam σ 2 (3 / 2) (fun t ↦ Δ.eval t) x = 0) :
    Δ.derivative.derivative = 0 := by
  let A : ℝ[X] := Polynomial.C ρ * Δ.derivative.derivative + Polynomial.C σ * Δ
  let Q : ℝ[X] := polyCaputoQuot Δ
  have hsq_eval : ∀ x ∈ Ioo 0 T, (Polynomial.C Real.pi * A ^ 2).eval x =
      (Polynomial.C (lam ^ 2) * Polynomial.X * Q ^ 2).eval x := fun x hx ↦ by
    have hx0 := hop x hx
    rw [bagleyTorvikOp_def, iteratedDeriv_two_eval_poly,
      caputoDerivOrder_two_three_halves_eval_poly Δ hx.1] at hx0
    have hA : A.eval x = -(lam * ((1 / Real.sqrt Real.pi) * Real.sqrt x * Q.eval x)) := by
      simp only [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; linarith
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1.le
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hA]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hpi_sq, hx_sq]; ring
  have hpoly_eq : Polynomial.C Real.pi * A ^ 2 =
      Polynomial.C (lam ^ 2) * Polynomial.X * Q ^ 2 :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Ioo_infinite hT).mono fun x hx ↦ hsq_eval x hx)
  have hQ0 : Q = 0 := by
    by_contra hQ_ne
    have hlam2 : Polynomial.C (lam ^ 2) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hlam)
    have hX_ne : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
    have hQ2_ne : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ_ne
    have hrhs_ne := mul_ne_zero (mul_ne_zero hlam2 hX_ne) hQ2_ne
    have hCpi_ne : Polynomial.C Real.pi ≠ 0 := Polynomial.C_ne_zero.mpr Real.pi_pos.ne'
    have hA2_ne : A ^ 2 ≠ 0 := right_ne_zero_of_mul (hpoly_eq ▸ hrhs_ne)
    have hdeg := congrArg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_mul hCpi_ne hA2_ne, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_pow, Polynomial.natDegree_mul (mul_ne_zero hlam2 hX_ne) hQ2_ne,
      Polynomial.natDegree_mul hlam2 hX_ne, Polynomial.natDegree_C, Polynomial.natDegree_X,
      Polynomial.natDegree_pow] at hdeg
    omega
  exact derivative_derivative_eq_zero_of_polyCaputoQuot_eq_zero hQ0

/-- **Polynomial solution uniqueness for Bagley–Torvik BVPs at $\alpha = 3/2$**: if $m = 2$,
$\alpha = 3/2$, $\lambda \ne 0$, and $T > 0$, then at most one polynomial $P \in \mathbb{R}[X]$
solves `P.IsSolution (fun x ↦ P_i.eval x)`. -/
theorem BagleyTorvikBVP.poly_solution_unique {P : BagleyTorvikBVP} {P₁ P₂ : ℝ[X]}
    (hm : P.m = 2) (hα : P.α = 3 / 2) (hlam : P.lam ≠ 0) (hT : 0 < P.T)
    (h₁ : P.IsSolution (fun x ↦ P₁.eval x)) (h₂ : P.IsSolution (fun x ↦ P₂.eval x)) :
    P₁ = P₂ := by
  let Δ : ℝ[X] := P₁ - P₂
  have hop : ∀ x ∈ Ioo 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ 2 (3 / 2) (fun t ↦ Δ.eval t) x = 0 :=
    fun x hx ↦ by
      have heq₁ : bagleyTorvikOp P.ρ P.lam P.σ 2 (3 / 2) (fun t ↦ P₁.eval t) x = P.h x := by
        simpa only [hm, hα] using h₁.1 x hx
      have heq₂ : bagleyTorvikOp P.ρ P.lam P.σ 2 (3 / 2) (fun t ↦ P₂.eval t) x = P.h x := by
        simpa only [hm, hα] using h₂.1 x hx
      rw [bagleyTorvikOp_eval_poly_sub, heq₁, heq₂, sub_self]
  have haff := eq_affine_of_derivative_derivative_eq_zero
    (derivative_derivative_eq_zero_of_op_eq_zero hlam hT hop)
  have h0 : Δ.eval 0 = 0 := by simp [Δ, h₁.2.1, h₂.2.1]
  have hT_ev : Δ.eval P.T = 0 := by simp [Δ, h₁.2.2, h₂.2.2]
  rw [haff] at h0 hT_ev
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, add_zero] at h0 hT_ev
  rw [h0, zero_add] at hT_ev
  have hc1 : Δ.coeff 1 = 0 := (mul_eq_zero.mp hT_ev).resolve_right hT.ne'
  exact sub_eq_zero.mp (by rw [haff, h0, hc1]; simp : Δ = 0)

/-- **Polynomial solution uniqueness for Bagley–Torvik IVPs at $\alpha = 3/2$**: if $m = 2$,
$\alpha = 3/2$, $\lambda \ne 0$, and $T > 0$, then at most one polynomial $P \in \mathbb{R}[X]$
solves `P.IsSolution (fun x ↦ P_i.eval x)`. -/
theorem BagleyTorvikIVP.poly_solution_unique {P : BagleyTorvikIVP} {P₁ P₂ : ℝ[X]}
    (hm : P.m = 2) (hα : P.α = 3 / 2) (hlam : P.lam ≠ 0) (hT : 0 < P.T)
    (h₁ : P.IsSolution (fun x ↦ P₁.eval x)) (h₂ : P.IsSolution (fun x ↦ P₂.eval x)) :
    P₁ = P₂ := by
  let Δ : ℝ[X] := P₁ - P₂
  have hop : ∀ x ∈ Ioo 0 P.T, bagleyTorvikOp P.ρ P.lam P.σ 2 (3 / 2) (fun t ↦ Δ.eval t) x = 0 :=
    fun x hx ↦ by
      have heq₁ : bagleyTorvikOp P.ρ P.lam P.σ 2 (3 / 2) (fun t ↦ P₁.eval t) x = P.h x := by
        simpa only [hm, hα] using h₁.1 x ⟨hx.1, hx.2.le⟩
      have heq₂ : bagleyTorvikOp P.ρ P.lam P.σ 2 (3 / 2) (fun t ↦ P₂.eval t) x = P.h x := by
        simpa only [hm, hα] using h₂.1 x ⟨hx.1, hx.2.le⟩
      rw [bagleyTorvikOp_eval_poly_sub, heq₁, heq₂, sub_self]
  have haff := eq_affine_of_derivative_derivative_eq_zero
    (derivative_derivative_eq_zero_of_op_eq_zero hlam hT hop)
  have h0 : Δ.eval 0 = 0 := by simp [Δ, h₁.2.1, h₂.2.1]
  have hd0 : Δ.derivative.eval 0 = 0 := by
    have hd₁ := h₁.2.2; have hd₂ := h₂.2.2
    rw [P₁.deriv] at hd₁; rw [P₂.deriv] at hd₂
    simp [Δ, Polynomial.derivative_sub, hd₁, hd₂]
  have hc0 : Δ.coeff 0 = 0 := by rw [haff] at h0; simpa using h0
  have hc1 : Δ.coeff 1 = 0 := by rw [haff] at hd0; simpa using hd0
  exact sub_eq_zero.mp (by rw [haff, hc0, hc1]; simp : Δ = 0)

/-! ### 3. General Order-$3/2$ Caputo Fundamental-Theorem Helper -/

private lemma caputoDerivOrder_two_three_halves_eq_of_antideriv {y y₂ F : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hy₂_eq : ∀ t ∈ Ioo 0 x, iteratedDeriv 2 y t = y₂ t)
    (hy₂_cont : ContinuousOn y₂ (Icc 0 x)) (hF_cont : ContinuousOn F (Icc 0 x))
    (hF_deriv : ∀ t ∈ Ioo 0 x,
      HasDerivAt F (y₂ t / (Real.sqrt Real.pi * Real.sqrt (x - t))) t) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 y x = F x - F 0 := by
  rw [MeasureTheory.caputoDerivOrder_def, show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num,
    MeasureTheory.riemannLiouvilleIntegral_congr hy₂_eq]
  have hker : ∀ t ∈ Ioo 0 x,
      (((x - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • y₂ t) =
        y₂ t / (Real.sqrt Real.pi * Real.sqrt (x - t)) := fun t ht ↦ by
    rw [smul_eq_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (sub_pos.mpr ht.2).le, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq]; ring
  have hint_rl := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable
    (α := 1 / 2) (a := 0) (x := x) (by norm_num) hy₂_cont
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint_rl
  have hint_iv : IntervalIntegrable
      (fun t ↦ y₂ t / (Real.sqrt Real.pi * Real.sqrt (x - t))) MeasureTheory.volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mpr
      (hint_rl.congr_fun hker measurableSet_Ioo)
  rw [MeasureTheory.riemannLiouvilleIntegral_def,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hker,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hF_cont hF_deriv hint_iv

/-! ### 4. Exact Analytical Solutions of All Six BVP Benchmarks -/

private lemma bagleyTorvikOp_one_add_X (x : ℝ) :
    bagleyTorvikOp 1 1 1 2 (3 / 2) (fun t ↦ (1 + Polynomial.X : ℝ[X]).eval t) x = 1 + x := by
  rw [bagleyTorvikOp_def, iteratedDeriv_two_eval_poly,
    show (1 + Polynomial.X : ℝ[X]).derivative.derivative = 0 by simp, Polynomial.eval_zero,
    show (fun t : ℝ ↦ (1 + Polynomial.X : ℝ[X]).eval t) =
      fun t : ℝ ↦ (1 : ℝ) * t ^ 0 + (1 : ℝ) * t ^ 1 from funext fun t ↦ by simp,
    caputoDerivOrder_two_add (by norm_num) (by fun_prop) (by fun_prop),
    caputoDerivOrder_two_const_mul, caputoDerivOrder_two_const_mul,
    caputoDerivOrder_two_three_halves_pow_of_lt (by omega),
    caputoDerivOrder_two_three_halves_pow_of_lt (by omega)]; simp

/-- First constant-coefficient Bagley–Torvik BVP benchmark:
$y'' + D^{3/2} y + y = 1 + x$ on $(0, 1)$ with $y(0) = 1, y(1) = 2$. -/
@[expose] noncomputable def bvpExample1 : BagleyTorvikBVP :=
  { ρ := 1, lam := 1, σ := 1, T := 1, γ₁ := 1, γ₂ := 2, m := 2, α := 3 / 2, h := fun x ↦ 1 + x }

/-- The affine polynomial $1 + X$ solves `bvpExample1`. -/
theorem bvpExample1_isSolution :
    bvpExample1.IsSolution (fun x ↦ (1 + Polynomial.X : ℝ[X]).eval x) :=
  ⟨fun x _ ↦ bagleyTorvikOp_one_add_X x, by norm_num [bvpExample1], by norm_num [bvpExample1]⟩

/-- Exact characterization of all polynomial solutions of `bvpExample1`. -/
theorem bvpExample1_isSolution_poly_iff (P : ℝ[X]) :
    bvpExample1.IsSolution (fun x ↦ P.eval x) ↔ P = 1 + Polynomial.X :=
  ⟨fun h ↦ BagleyTorvikBVP.poly_solution_unique rfl rfl one_ne_zero zero_lt_one h
    bvpExample1_isSolution, fun h ↦ h ▸ bvpExample1_isSolution⟩

/-- Unique polynomial solvability of `bvpExample1`. -/
theorem bvpExample1_existsUnique_poly :
    ∃! P : ℝ[X], bvpExample1.IsSolution (fun x ↦ P.eval x) :=
  ⟨1 + Polynomial.X, bvpExample1_isSolution, fun _ h ↦ (bvpExample1_isSolution_poly_iff _).mp h⟩

/-- Companion constant-coefficient Bagley–Torvik IVP on $(0, 1]$ with $y'' + D^{3/2} y + y = 1 + x$
and $y(0) = 1, y'(0) = 1$. -/
@[expose] noncomputable def ivpUnitLinear : BagleyTorvikIVP :=
  { ρ := 1, lam := 1, σ := 1, T := 1, γ₁ := 1, γ₂ := 1, m := 2, α := 3 / 2, h := fun x ↦ 1 + x }

/-- The affine polynomial $1 + X$ solves `ivpUnitLinear`. -/
theorem ivpUnitLinear_isSolution :
    ivpUnitLinear.IsSolution (fun x ↦ (1 + Polynomial.X : ℝ[X]).eval x) :=
  ⟨fun x _ ↦ bagleyTorvikOp_one_add_X x, by norm_num [ivpUnitLinear],
    by rw [(1 + Polynomial.X : ℝ[X]).deriv]; simp [ivpUnitLinear]⟩

/-- Exact characterization of all polynomial solutions of `ivpUnitLinear`. -/
theorem ivpUnitLinear_isSolution_poly_iff (P : ℝ[X]) :
    ivpUnitLinear.IsSolution (fun x ↦ P.eval x) ↔ P = 1 + Polynomial.X :=
  ⟨fun h ↦ BagleyTorvikIVP.poly_solution_unique rfl rfl one_ne_zero zero_lt_one h
    ivpUnitLinear_isSolution, fun h ↦ h ▸ ivpUnitLinear_isSolution⟩

/-- Unique polynomial solvability of `ivpUnitLinear`. -/
theorem ivpUnitLinear_existsUnique_poly :
    ∃! P : ℝ[X], ivpUnitLinear.IsSolution (fun x ↦ P.eval x) :=
  ⟨1 + Polynomial.X, ivpUnitLinear_isSolution,
    fun _ h ↦ (ivpUnitLinear_isSolution_poly_iff _).mp h⟩

/-- Second constant-coefficient Bagley–Torvik BVP benchmark:
$y'' + \frac{8}{17} D^{3/2} y + \frac{13}{51} y = h(x)$ on $(0, 1)$ with $y(0) = y(1) = 0$. -/
@[expose] noncomputable def bvpExample2 : BagleyTorvikBVP where
  ρ := 1; lam := 8 / 17; σ := 13 / 51; T := 1; γ₁ := 0; γ₂ := 0; m := 2; α := 3 / 2
  h x := (1 / (89250 * Real.sqrt Real.pi)) *
    (96 * Real.sqrt x * (-2373 + 10640 * x - 16240 * x ^ 2 + 8000 * x ^ 3) +
      7 * Real.sqrt Real.pi *
        (-34578 + 233262 * x - 448107 * x ^ 2 + 264880 * x ^ 3 - 9425 * x ^ 4 + 3250 * x ^ 5))

/-- Exact degree-$5$ polynomial solution of `bvpExample2`:
$\frac{27}{125} X - \frac{339}{250} X^2 + \frac{76}{25} X^3 - \frac{29}{10} X^4 + X^5$. -/
@[expose] noncomputable def bvpExample2Poly : ℝ[X] :=
  Polynomial.C (27 / 125) * Polynomial.X - Polynomial.C (339 / 250) * Polynomial.X ^ 2 +
    Polynomial.C (76 / 25) * Polynomial.X ^ 3 - Polynomial.C (29 / 10) * Polynomial.X ^ 4 +
    Polynomial.X ^ 5

/-- `bvpExample2Poly` solves `bvpExample2`. -/
theorem bvpExample2_isSolution :
    bvpExample2.IsSolution (fun x ↦ bvpExample2Poly.eval x) := by
  refine ⟨fun x hx ↦ ?_, by simp [bvpExample2, bvpExample2Poly],
    by simp [bvpExample2, bvpExample2Poly]; norm_num⟩
  have hev : (fun t : ℝ ↦ bvpExample2Poly.eval t) = fun t : ℝ ↦
      (((((27 / 125 : ℝ) * t ^ 1 - (339 / 250 : ℝ) * t ^ 2) + (76 / 25 : ℝ) * t ^ 3) -
        (29 / 10 : ℝ) * t ^ 4) + (1 : ℝ) * t ^ 5) := funext fun t ↦ by simp [bvpExample2Poly]
  have hcap : MeasureTheory.caputoDerivOrder 2 (3 / 2) 0
        (fun t : ℝ ↦ bvpExample2Poly.eval t) x =
      -(339 / 250 : ℝ) * ((4 / Real.sqrt Real.pi) * Real.sqrt x) +
        (76 / 25 : ℝ) * ((8 / Real.sqrt Real.pi) * x * Real.sqrt x) -
        (29 / 10 : ℝ) * ((64 / (5 * Real.sqrt Real.pi)) * x ^ 2 * Real.sqrt x) +
        (128 / (7 * Real.sqrt Real.pi)) * x ^ 3 * Real.sqrt x := by
    rw [hev, caputoDerivOrder_two_add (by norm_num) (by fun_prop) (by fun_prop),
      caputoDerivOrder_two_sub (by norm_num) (by fun_prop) (by fun_prop),
      caputoDerivOrder_two_add (by norm_num) (by fun_prop) (by fun_prop),
      caputoDerivOrder_two_sub (by norm_num) (by fun_prop) (by fun_prop),
      caputoDerivOrder_two_const_mul, caputoDerivOrder_two_const_mul,
      caputoDerivOrder_two_const_mul, caputoDerivOrder_two_const_mul,
      caputoDerivOrder_two_const_mul, caputoDerivOrder_two_three_halves_pow_of_lt (by omega),
      caputoDerivOrder_two_three_halves_sq hx.1, caputoDerivOrder_two_three_halves_cube hx.1,
      caputoDerivOrder_two_three_halves_pow_four hx.1,
      caputoDerivOrder_two_three_halves_pow_five hx.1]; ring
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ bvpExample2Poly.eval t) x =
      -(339 / 125 : ℝ) + (456 / 25 : ℝ) * x - (174 / 5 : ℝ) * x ^ 2 + 20 * x ^ 3 := by
    rw [iteratedDeriv_two_eval_poly]; simp [bvpExample2Poly, Polynomial.derivative_pow]; ring
  dsimp only [bvpExample2]
  rw [bagleyTorvikOp_def, h2, hcap]
  simp only [bvpExample2Poly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Exact characterization of all polynomial solutions of `bvpExample2`. -/
theorem bvpExample2_isSolution_poly_iff (P : ℝ[X]) :
    bvpExample2.IsSolution (fun x ↦ P.eval x) ↔ P = bvpExample2Poly :=
  ⟨fun h ↦ BagleyTorvikBVP.poly_solution_unique rfl rfl (by norm_num [bvpExample2]) zero_lt_one h
    bvpExample2_isSolution, fun h ↦ h ▸ bvpExample2_isSolution⟩

/-- Unique polynomial solvability of `bvpExample2`. -/
theorem bvpExample2_existsUnique_poly : ∃! P : ℝ[X], bvpExample2.IsSolution (fun x ↦ P.eval x) :=
  ⟨bvpExample2Poly, bvpExample2_isSolution, fun _ h ↦ (bvpExample2_isSolution_poly_iff _).mp h⟩

/-- Third constant-coefficient Bagley–Torvik BVP benchmark:
$D^{3/2} y + y = \frac{2 x^{1/2}}{\Gamma(3/2)} + x^2 - x$ on $(0, 1)$ with $y(0) = y(1) = 0$. -/
@[expose] noncomputable def bvpExample3 : BagleyTorvikBVP where
  ρ := 0; lam := 1; σ := 1; T := 1; γ₁ := 0; γ₂ := 0; m := 2; α := 3 / 2
  h x := 2 * x ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) + x ^ 2 - x

/-- Exact quadratic polynomial solution $X^2 - X$ of `bvpExample3`. -/
@[expose] noncomputable def bvpExample3Poly : ℝ[X] := Polynomial.X ^ 2 - Polynomial.X

/-- `bvpExample3Poly` solves `bvpExample3`. -/
theorem bvpExample3_isSolution : bvpExample3.IsSolution (fun x ↦ bvpExample3Poly.eval x) := by
  refine ⟨fun x hx ↦ ?_, by simp [bvpExample3, bvpExample3Poly],
    by simp [bvpExample3, bvpExample3Poly]⟩
  simp only [bvpExample3, bagleyTorvikOp_def, zero_mul, zero_add, one_mul]
  rw [show (fun t : ℝ ↦ bvpExample3Poly.eval t) = fun t : ℝ ↦ t ^ 2 - t ^ 1 from
      funext fun t ↦ by simp [bvpExample3Poly],
    caputoDerivOrder_two_sub (by norm_num) (by fun_prop) (by fun_prop),
    caputoDerivOrder_two_three_halves_sq_gamma hx.1,
    caputoDerivOrder_two_three_halves_pow_of_lt (by omega)]; simp [bvpExample3Poly]; ring

/-- Exact characterization of all polynomial solutions of `bvpExample3`. -/
theorem bvpExample3_isSolution_poly_iff (P : ℝ[X]) :
    bvpExample3.IsSolution (fun x ↦ P.eval x) ↔ P = bvpExample3Poly :=
  ⟨fun h ↦ BagleyTorvikBVP.poly_solution_unique rfl rfl one_ne_zero zero_lt_one h
    bvpExample3_isSolution, fun h ↦ h ▸ bvpExample3_isSolution⟩

/-- Unique polynomial solvability of `bvpExample3`. -/
theorem bvpExample3_existsUnique_poly : ∃! P : ℝ[X], bvpExample3.IsSolution (fun x ↦ P.eval x) :=
  ⟨bvpExample3Poly, bvpExample3_isSolution, fun _ h ↦ (bvpExample3_isSolution_poly_iff _).mp h⟩

/-- Polynomial Bagley–Torvik BVP benchmark with transcendental zeroth-order coefficient
$\sigma = e^{-3\pi}/\sqrt{\pi}$ on $(0, 1)$ and boundary conditions $y(0) = 0, y(1) = -1/40$. -/
@[expose] noncomputable def bvpExample5 : BagleyTorvikBVP where
  ρ := 0; lam := 1; σ := Real.exp (-3 * Real.pi) / Real.sqrt Real.pi
  T := 1; γ₁ := 0; γ₂ := -1 / 40; m := 2; α := 3 / 2
  h x := (Real.exp (-3 * Real.pi) / (40 * Real.sqrt Real.pi)) * x ^ 2 * (40 * x ^ 3 - 74 * x + 33) +
    (Real.sqrt x / (70 * Real.sqrt Real.pi)) * (1280 * x ^ 3 - 1036 * x + 231)

/-- Exact degree-$5$ polynomial solution $(X^3 - \frac{37}{20} X + \frac{33}{40}) X^2$ of
`bvpExample5`. -/
@[expose] noncomputable def bvpExample5Poly : ℝ[X] :=
  (Polynomial.X ^ 3 - Polynomial.C (37 / 20) * Polynomial.X + Polynomial.C (33 / 40)) *
    Polynomial.X ^ 2

/-- `bvpExample5Poly` solves `bvpExample5`. -/
theorem bvpExample5_isSolution : bvpExample5.IsSolution (fun x ↦ bvpExample5Poly.eval x) := by
  refine ⟨fun x hx ↦ ?_, by simp [bvpExample5, bvpExample5Poly],
    by simp [bvpExample5, bvpExample5Poly]; norm_num⟩
  have hcap : MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ bvpExample5Poly.eval t) x =
      (128 / (7 * Real.sqrt Real.pi)) * x ^ 3 * Real.sqrt x -
        (37 / 20 : ℝ) * ((8 / Real.sqrt Real.pi) * x * Real.sqrt x) +
        (33 / 40 : ℝ) * ((4 / Real.sqrt Real.pi) * Real.sqrt x) := by
    rw [show (fun t : ℝ ↦ bvpExample5Poly.eval t) =
        fun t : ℝ ↦ (t ^ 5 - (37 / 20 : ℝ) * t ^ 3) + (33 / 40 : ℝ) * t ^ 2 from
        funext fun t ↦ by simp [bvpExample5Poly]; ring,
      caputoDerivOrder_two_add (by norm_num) (by fun_prop) (by fun_prop),
      caputoDerivOrder_two_sub (by norm_num) (by fun_prop) (by fun_prop),
      caputoDerivOrder_two_const_mul, caputoDerivOrder_two_const_mul,
      caputoDerivOrder_two_three_halves_pow_five hx.1, caputoDerivOrder_two_three_halves_cube hx.1,
      caputoDerivOrder_two_three_halves_sq hx.1]
  dsimp only [bvpExample5]; rw [bagleyTorvikOp_def, hcap]
  simp only [zero_mul, zero_add, one_mul, bvpExample5Poly, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Exact characterization of all polynomial solutions of `bvpExample5`. -/
theorem bvpExample5_isSolution_poly_iff (P : ℝ[X]) :
    bvpExample5.IsSolution (fun x ↦ P.eval x) ↔ P = bvpExample5Poly :=
  ⟨fun h ↦ BagleyTorvikBVP.poly_solution_unique rfl rfl one_ne_zero zero_lt_one h
    bvpExample5_isSolution, fun h ↦ h ▸ bvpExample5_isSolution⟩

/-- Unique polynomial solvability of `bvpExample5`. -/
theorem bvpExample5_existsUnique_poly : ∃! P : ℝ[X], bvpExample5.IsSolution (fun x ↦ P.eval x) :=
  ⟨bvpExample5Poly, bvpExample5_isSolution, fun _ h ↦ (bvpExample5_isSolution_poly_iff _).mp h⟩

/-- Parametric fractional-order Bagley–Torvik BVP benchmark for $1 < \alpha < 2$:
$D^\alpha y + \frac{3}{57} y = (\alpha + 1) x +
\frac{3}{57} \frac{x^{\alpha + 1}}{\Gamma(\alpha + 1)}$ on $(0, 1)$ with $y(0) = 0$ and
$y(1) = \frac{1}{\Gamma(\alpha + 1)}$. -/
@[expose] noncomputable def bvpExample4 (α : ℝ) : BagleyTorvikBVP where
  ρ := 0; lam := 1; σ := 3 / 57; T := 1; γ₁ := 0; γ₂ := 1 / Real.Gamma (α + 1); m := 2; α := α
  h x := (α + 1) * x + (3 / 57) * (x ^ (α + 1) / Real.Gamma (α + 1))

/-- Exact non-polynomial solution $y(x) = \frac{x^{\alpha + 1}}{\Gamma(\alpha + 1)}$ of
`bvpExample4 α`. -/
@[expose] noncomputable def bvpExample4Sol (α x : ℝ) : ℝ := x ^ (α + 1) / Real.Gamma (α + 1)

/-- For $1 < \alpha < 2$, `bvpExample4Sol α` solves `bvpExample4 α`. -/
theorem bvpExample4_isSolution {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    (bvpExample4 α).IsSolution (bvpExample4Sol α) := by
  refine ⟨fun x hx ↦ ?_,
    by simp [bvpExample4, bvpExample4Sol, Real.zero_rpow (by linarith : α + 1 ≠ 0)],
    by simp [bvpExample4, bvpExample4Sol]⟩
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : Real.Gamma (α + 1 + 1) = (α + 1) * Real.Gamma (α + 1) :=
    Real.Gamma_add_one (by linarith)
  simp only [bvpExample4, bagleyTorvikOp_def, zero_mul, zero_add, one_mul]
  rw [show bvpExample4Sol α = fun t : ℝ ↦ (Real.Gamma (α + 1))⁻¹ * t ^ (α + 1) from
      funext fun t ↦ div_eq_inv_mul _ _, caputoDerivOrder_two_const_mul,
    caputoDerivOrder_two_rpow hα₂ (by linarith) hx.1, show α + 1 + 1 - α = 2 by ring,
    show α + 1 - α = 1 by ring, Real.rpow_one, Real.Gamma_ofNat_eq_factorial, Nat.factorial_one,
    Nat.cast_one, div_one, hG1]
  dsimp only [bvpExample4Sol]; field_simp [hG_pos.ne']

private noncomputable def bvpExample6PrimAux (u : ℝ) : ℝ :=
  u * Real.sqrt (1 + u ^ 2) * (8 * u ^ 4 + 26 * u ^ 2 + 33) / 48 +
    (5 / 16) * Real.log (u + Real.sqrt (1 + u ^ 2))

private lemma add_sqrt_one_add_sq_pos (u : ℝ) : 0 < u + Real.sqrt (1 + u ^ 2) := by
  have hlt : -u < Real.sqrt (1 + u ^ 2) := by
    rcases le_or_gt (-u) 0 with h | h
    · exact h.trans_lt (Real.sqrt_pos.mpr (by positivity))
    · rw [Real.lt_sqrt h.le]; nlinarith
  linarith

private lemma hasDerivAt_bvpExample6PrimAux (u : ℝ) :
    HasDerivAt bvpExample6PrimAux ((1 + u ^ 2) ^ 2 * Real.sqrt (1 + u ^ 2)) u := by
  set s : ℝ := Real.sqrt (1 + u ^ 2)
  have hs_pos : 0 < 1 + u ^ 2 := by positivity
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hsq : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hs_pos.le
  have hlog_pos : 0 < u + s := add_sqrt_one_add_sq_pos u
  have hd_sq : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  have hd_s : HasDerivAt (fun v : ℝ ↦ Real.sqrt (1 + v ^ 2)) ((2 * u) / (2 * s)) u :=
    hd_sq.sqrt hs_pos.ne'
  have hd_us : HasDerivAt (fun v : ℝ ↦ v * Real.sqrt (1 + v ^ 2)) ((1 + 2 * u ^ 2) / s) u :=
    ((hasDerivAt_id' u).mul hd_s).congr_deriv (by field_simp [hs_ne]; linear_combination hsq)
  have hd_poly : HasDerivAt (fun v : ℝ ↦ 8 * v ^ 4 + 26 * v ^ 2 + 33) (32 * u ^ 3 + 52 * u) u :=
    ((((hasDerivAt_pow 4 u).const_mul 8).fun_add ((hasDerivAt_pow 2 u).const_mul 26)).add_const
      33).congr_deriv (by ring)
  have hd_g1 := (hd_us.mul hd_poly).div_const 48
  have hd_log : HasDerivAt (fun v : ℝ ↦ (5 / 16 : ℝ) * Real.log (v + Real.sqrt (1 + v ^ 2)))
      (5 / (16 * s)) u :=
    ((((hasDerivAt_id' u).fun_add hd_s).log hlog_pos.ne').const_mul (5 / 16)).congr_deriv
      (by dsimp only [s] at hs_ne hlog_pos ⊢; field_simp [hs_ne, hlog_pos.ne']; ring)
  refine (hd_g1.fun_add hd_log).congr_deriv ?_
  calc ((1 + 2 * u ^ 2) / s * (8 * u ^ 4 + 26 * u ^ 2 + 33) + u * s * (32 * u ^ 3 + 52 * u)) /
          48 + 5 / (16 * s)
      = ((1 + 2 * u ^ 2) * (8 * u ^ 4 + 26 * u ^ 2 + 33) +
          u * s ^ 2 * (32 * u ^ 3 + 52 * u) + 15) / (48 * s) := by field_simp [hs_ne]; ring
    _ = (1 + u ^ 2) ^ 3 / s := by rw [hsq]; ring
    _ = (1 + u ^ 2) ^ 2 * s ^ 2 / s := by rw [hsq]; ring
    _ = (1 + u ^ 2) ^ 2 * s := by field_simp [hs_ne]

/-- Exact closed-form order-$3/2$ Caputo fractional derivative of $(1 + t)^{-2}$ for $x > 0$. -/
theorem caputoDerivOrder_two_three_halves_inv_one_add_sq {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ 1 / (1 + t) ^ 2) x =
      (Real.sqrt x * Real.sqrt (1 + x) * (33 + 26 * x + 8 * x ^ 2) +
          15 * Real.log (Real.sqrt x + Real.sqrt (x + 1))) /
        (4 * Real.sqrt Real.pi * (1 + x) ^ (7 / 2 : ℝ)) := by
  let c : ℝ := -(12 / (Real.sqrt Real.pi * (1 + x) ^ (7 / 2 : ℝ)))
  let F : ℝ → ℝ := fun t ↦ c * bvpExample6PrimAux (Real.sqrt ((x - t) / (1 + t)))
  have hy₂ : ∀ t ∈ Ioo 0 x,
      iteratedDeriv 2 (fun s : ℝ ↦ 1 / (1 + s) ^ 2) t = 6 / (1 + t) ^ 4 := fun t ht ↦ by
    have hd1 : ∀ s ∈ Ioo (0 : ℝ) x,
        HasDerivAt (fun u : ℝ ↦ 1 / (1 + u) ^ 2) (-2 / (1 + s) ^ 3) s := fun s hs ↦ by
      have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
      have hp2 := (hasDerivAt_pow 2 (1 + s)).comp s ((hasDerivAt_id' s).const_add 1)
      exact ((hasDerivAt_const s (1 : ℝ)).div hp2 (pow_ne_zero 2 hs1)).congr_deriv
        (by dsimp only [Function.comp_def]; field_simp [hs1]; ring)
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hp3 := (hasDerivAt_pow 3 (1 + t)).comp t ((hasDerivAt_id' t).const_add 1)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -2 / (1 + s) ^ 3) (6 / (1 + t) ^ 4) t :=
      ((hasDerivAt_const t (-2 : ℝ)).div hp3 (pow_ne_zero 3 ht1)).congr_deriv
        (by dsimp only [Function.comp_def]; field_simp [ht1]; ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun u : ℝ ↦ 1 / (1 + u) ^ 2) =ᶠ[𝓝 t] fun s ↦ -2 / (1 + s) ^ 3 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (hd1 s hs).deriv
    exact (hd2.congr_of_eventuallyEq hev).deriv
  have hy₂_cont : ContinuousOn (fun t : ℝ ↦ 6 / (1 + t) ^ 4) (Icc 0 x) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 4)
      fun t ht ↦ pow_ne_zero 4 (by change 1 + t ≠ 0; linarith [ht.1])
  have hG_cont : Continuous bvpExample6PrimAux :=
    (((continuous_id.mul (continuous_const.add (continuous_id.pow 2)).sqrt).mul
      (by fun_prop)).div_const 48).add (continuous_const.mul
        ((continuous_id.add (continuous_const.add (continuous_id.pow 2)).sqrt).log
          fun u ↦ (add_sqrt_one_add_sq_pos u).ne'))
  have hF_cont : ContinuousOn F (Icc 0 x) :=
    continuousOn_const.mul (hG_cont.comp_continuousOn
      (((continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by change 1 + t ≠ 0; linarith [ht.1]).sqrt))
  have hF_deriv : ∀ t ∈ Ioo 0 x,
      HasDerivAt F ((6 / (1 + t) ^ 4) / (Real.sqrt Real.pi * Real.sqrt (x - t))) t := fun t ht ↦ by
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hx1 : 0 < 1 + x := by linarith
    have hq_pos : 0 < (x - t) / (1 + t) := div_pos hxt ht1
    have hd_q : HasDerivAt (fun s : ℝ ↦ (x - s) / (1 + s)) (-(1 + x) / (1 + t) ^ 2) t :=
      (((hasDerivAt_id t).const_sub x).div ((hasDerivAt_id t).const_add 1) ht1.ne').congr_deriv
        (by simp only [id_eq]; field_simp [ht1.ne']; ring)
    have hd_u := hd_q.sqrt hq_pos.ne'
    refine (((hasDerivAt_bvpExample6PrimAux
      (Real.sqrt ((x - t) / (1 + t)))).comp t hd_u).const_mul c).congr_deriv ?_
    have hu_sq : Real.sqrt ((x - t) / (1 + t)) ^ 2 = (x - t) / (1 + t) := Real.sq_sqrt hq_pos.le
    have h1u : 1 + (x - t) / (1 + t) = (1 + x) / (1 + t) := by field_simp [ht1.ne']; ring
    have h72 : (1 + x) ^ (7 / 2 : ℝ) = (1 + x) ^ 3 * Real.sqrt (1 + x) := by
      rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx1, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    dsimp only [c]
    rw [hu_sq, h1u, Real.sqrt_div hx1.le, Real.sqrt_div hxt.le, h72]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hxt).ne',
      (Real.sqrt_pos.mpr ht1).ne', (Real.sqrt_pos.mpr hx1).ne', ht1.ne', hx1.ne']; ring
  rw [caputoDerivOrder_two_three_halves_eq_of_antideriv hx hy₂ hy₂_cont hF_cont hF_deriv]
  have hFx : F x = 0 := by simp [F, bvpExample6PrimAux]
  have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hx_p4 : Real.sqrt x ^ 4 = x ^ 2 := by
    calc Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [hx_sq]
  rw [hFx, zero_sub]; dsimp only [F, c, bvpExample6PrimAux]
  rw [sub_zero, add_zero, div_one, hx_sq, hx_p4, show x + 1 = 1 + x by ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + x) (7 / 2 : ℝ)).ne']; ring

/-- Variable-coefficient Bagley–Torvik BVP benchmark on $(0, 1)$ with exact solution
$y(x) = (1 + x)^{-2}$ and repaired left boundary value $y(0) = 1$. -/
@[expose] noncomputable def bvpExample6 : BagleyTorvikVarBVP where
  ρ := 0; lam := 1; σ x := -(1 - x) / (1 + x) ^ 2; T := 1; γ₁ := 1; γ₂ := 1 / 4; m := 2; α := 3 / 2
  h x := (x - 1) / (1 + x) ^ 4 +
    (Real.sqrt x * Real.sqrt (1 + x) * (33 + 26 * x + 8 * x ^ 2) +
        15 * Real.log (Real.sqrt x + Real.sqrt (x + 1))) /
      (4 * Real.sqrt Real.pi * (1 + x) ^ (7 / 2 : ℝ))

/-- Exact rational solution $y(x) = (1 + x)^{-2}$ of `bvpExample6`. -/
@[expose] noncomputable def bvpExample6Sol (x : ℝ) : ℝ := 1 / (1 + x) ^ 2

/-- `bvpExample6Sol` solves `bvpExample6`. -/
theorem bvpExample6_isSolution : bvpExample6.IsSolution bvpExample6Sol := by
  refine ⟨fun x hx ↦ ?_, by norm_num [bvpExample6, bvpExample6Sol],
    by norm_num [bvpExample6, bvpExample6Sol]⟩
  simp only [bvpExample6, bagleyTorvikVarOp_def, zero_mul, zero_add, one_mul]
  change MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t ↦ 1 / (1 + t) ^ 2) x +
    -(1 - x) / (1 + x) ^ 2 * (1 / (1 + x) ^ 2) = _
  rw [caputoDerivOrder_two_three_halves_inv_one_add_sq hx.1]
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  field_simp [hx1, (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.rpow_pos_of_pos (by linarith [hx.1] : 0 < 1 + x) (7 / 2 : ℝ)).ne']; ring

/-- Literal variable-coefficient BVP with the printed left boundary condition $y(0) = 0$. -/
@[expose] noncomputable def bvpExample6Literal : BagleyTorvikVarBVP := { bvpExample6 with γ₁ := 0 }

/-- Discrepancy witness for `bvpExample6Literal`: $(1 + x)^{-2}$ evaluates to $1 \ne 0$ at $x = 0$,
so `bvpExample6Sol` does not solve `bvpExample6Literal`. -/
theorem not_bvpExample6Literal_isSolution : ¬ bvpExample6Literal.IsSolution bvpExample6Sol :=
  fun h ↦ by have h0 := h.2.1; norm_num [bvpExample6Literal, bvpExample6Sol] at h0

/-! ### 5. Exact Analytical Solutions & Discrepancy Witnesses of All Three IVP Benchmarks -/

/-- Exact $C^2$ extension $y(x) = \max(x, 0)^{5/2}$ for the first IVP benchmark. -/
noncomputable def ivpExample1Sol (x : ℝ) : ℝ := max x 0 ^ (5 / 2 : ℝ)

/-- On $[0, \infty)$, `ivpExample1Sol x` coincides with $x^{5/2}$. -/
theorem ivpExample1Sol_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ivpExample1Sol x = x ^ (5 / 2 : ℝ) := by rw [ivpExample1Sol, max_eq_left hx]

/-- Global coincidence `ivpExample1Sol x = x ^ (5 / 2)` on all of $\mathbb{R}$. -/
theorem ivpExample1Sol_eq_rpow (x : ℝ) : ivpExample1Sol x = x ^ (5 / 2 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact ivpExample1Sol_of_nonneg hx
  · rw [ivpExample1Sol, max_eq_right hx.le, Real.zero_rpow (by norm_num), Real.rpow_def_of_neg hx,
      show (5 / 2 : ℝ) * Real.pi = Real.pi / 2 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two, mul_zero]

/-- Exact Caputo fractional derivative of `ivpExample1Sol` at $\alpha = 3/2$ for $x > 0$:
$({}^C D_{0^+}^{2, 3/2} \mathrm{ivpExample1Sol})(x) = \frac{15\sqrt{\pi}}{8} x$. -/
theorem caputoDerivOrder_two_three_halves_ivpExample1Sol {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 ivpExample1Sol x =
      (15 * Real.sqrt Real.pi / 8) * x := by
  rw [MeasureTheory.caputoDerivOrder_congr (g := fun t : ℝ ↦ t ^ (5 / 2 : ℝ))
      (fun t ht ↦ ivpExample1Sol_of_nonneg ht.1.le),
    caputoDerivOrder_two_rpow (by norm_num) (by norm_num) hx,
    show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num, show (7 / 2 : ℝ) - 3 / 2 = 2 by norm_num,
    show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_ofNat_eq_factorial,
    Nat.factorial_one, Nat.cast_one, div_one, gamma_seven_halves]

/-- Repaired first IVP benchmark on $(0, 1]$ with exact forcing term
$\frac{1}{200} x^{5/2} + \frac{3\sqrt{\pi}}{160} x + \frac{15}{4}\sqrt{x}$. -/
@[expose] noncomputable def ivpExample1Repaired : BagleyTorvikIVP where
  ρ := 1; lam := 1 / 100; σ := 1 / 200; T := 1; γ₁ := 0; γ₂ := 0; m := 2; α := 3 / 2
  h x := (1 / 200) * x ^ (5 / 2 : ℝ) + (3 * Real.sqrt Real.pi / 160) * x + (15 / 4) * Real.sqrt x

/-- `ivpExample1Sol` solves `ivpExample1Repaired`. -/
theorem ivpExample1Repaired_isSolution : ivpExample1Repaired.IsSolution ivpExample1Sol := by
  refine ⟨fun x hx ↦ ?_, by simp [ivpExample1Repaired, ivpExample1Sol], ?_⟩
  · have h2 : iteratedDeriv 2 ivpExample1Sol x = (15 / 4) * Real.sqrt x := by
      have hev : ivpExample1Sol =ᶠ[𝓝 x] fun t : ℝ ↦ (t - 0) ^ (5 / 2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx.1] with t ht
        rw [ivpExample1Sol_of_nonneg (mem_Ioi.mp ht).le, sub_zero]
      rw [hev.iteratedDeriv_eq 2, MeasureTheory.iteratedDeriv_sub_rpow 2 (5 / 2 : ℝ) hx.1]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, sub_zero,
        Nat.cast_one, one_mul, Nat.cast_ofNat, show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]; ring
    simp only [ivpExample1Repaired, bagleyTorvikOp_def, h2,
      caputoDerivOrder_two_three_halves_ivpExample1Sol hx.1, ivpExample1Sol_of_nonneg hx.1.le]
    ring
  · rw [show ivpExample1Sol = fun t : ℝ ↦ t ^ (5 / 2 : ℝ) from funext ivpExample1Sol_eq_rpow,
      Real.deriv_rpow_const, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) - 1 ≠ 0)]
    simp [ivpExample1Repaired]

/-- Literal first IVP benchmark with the printed coefficient $\frac{3}{40\sqrt{\pi}} x$. -/
@[expose] noncomputable def ivpExample1Literal : BagleyTorvikIVP where
  ρ := 1; lam := 1 / 100; σ := 1 / 200; T := 1; γ₁ := 0; γ₂ := 0; m := 2; α := 3 / 2
  h x := (1 / 200) * x ^ (5 / 2 : ℝ) + (3 / (40 * Real.sqrt Real.pi)) * x + (15 / 4) * Real.sqrt x

/-- Discrepancy witness for `ivpExample1Literal`: at every $x \in (0, 1]$, `ivpExample1Sol` fails
the literal differential equation because $\frac{3\sqrt{\pi}}{160} \ne \frac{3}{40\sqrt{\pi}}$
($\pi \ne 4$). -/
theorem ivpExample1Literal_op_ne {x : ℝ} (hx : x ∈ Ioc 0 1) :
    bagleyTorvikOp 1 (1 / 100) (1 / 200) 2 (3 / 2) ivpExample1Sol x ≠
      ivpExample1Literal.h x := by
  have hrep := ivpExample1Repaired_isSolution.1 x hx
  simp only [ivpExample1Repaired] at hrep; rw [hrep]; simp only [ivpExample1Literal]
  intro heq
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmul : (3 * Real.sqrt Real.pi / 160 - 3 / (40 * Real.sqrt Real.pi)) * x = 0 := by linarith
  have hcoeff := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx.1.ne')
  have hsq : Real.sqrt Real.pi ^ 2 = 4 := by field_simp [hpi_ne] at hcoeff; linarith
  rw [Real.sq_sqrt Real.pi_pos.le] at hsq; linarith [Real.pi_lt_d2]

/-- `ivpExample1Sol` does not solve `ivpExample1Literal`. -/
theorem not_ivpExample1Literal_isSolution : ¬ ivpExample1Literal.IsSolution ivpExample1Sol :=
  fun h ↦ ivpExample1Literal_op_ne ⟨by norm_num, le_rfl⟩ (h.1 1 ⟨by norm_num, le_rfl⟩)

/-- Real Dawson function $D(x) = e^{-x^2} \int_0^x e^{t^2}\,\mathrm{d}t$. -/
@[expose] noncomputable def dawsonReal (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

/-- Definitional unfolding of `dawsonReal`. -/
theorem dawsonReal_def (x : ℝ) :
    dawsonReal x = Real.exp (-x ^ 2) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := rfl

/-- Complex Dawson evaluation along the positive imaginary axis $z = \mathrm{i} u$ ($u \ge 0$):
$D(\mathrm{i} u) = e^{-(\mathrm{i} u)^2} \mathrm{i} \int_0^u e^{-s^2}\,\mathrm{d}s$. -/
@[expose] noncomputable def dawsonImag (u : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (u : ℂ)) ^ 2) * Complex.I * ↑(∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2))

/-- Definitional unfolding of `dawsonImag`. -/
theorem dawsonImag_def (u : ℝ) : dawsonImag u =
    Complex.exp (-(Complex.I * (u : ℂ)) ^ 2) * Complex.I *
      ↑(∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2)) := rfl

/-- Imaginary-axis Dawson identity matching $D(\sqrt{-x})/\sqrt{-\pi}$ for $x \ge 0$:
$\frac{D(\mathrm{i}\sqrt{x})}{\mathrm{i}\sqrt{\pi}} =
\frac{e^x}{\sqrt{\pi}} \int_0^{\sqrt{x}} e^{-s^2}\,\mathrm{d}s$. -/
theorem dawsonImag_div_I_sqrt_pi {x : ℝ} (hx : 0 ≤ x) :
    dawsonImag (Real.sqrt x) / (Complex.I * ↑(Real.sqrt Real.pi)) =
      ↑((Real.exp x / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..Real.sqrt x, Real.exp (-s ^ 2)) := by
  rw [dawsonImag_def]
  have hsq : -((Complex.I * (Real.sqrt x : ℂ)) ^ 2) = (x : ℂ) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, neg_neg]; exact_mod_cast Real.sq_sqrt hx
  have hpi := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsq, ← Complex.ofReal_exp]; push_cast; field_simp [Complex.I_ne_zero, hpi]

/-- Exact order-$3/2$ Caputo fractional derivative of $e^t$ for $x > 0$:
$({}^C D_{0^+}^{2, 3/2} \exp)(x) =
\frac{2}{\sqrt{\pi}} e^x \int_0^{\sqrt{x}} e^{-s^2}\,\mathrm{d}s$. -/
theorem caputoDerivOrder_two_three_halves_exp {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 Real.exp x =
      (2 / Real.sqrt Real.pi) * Real.exp x * ∫ s in (0 : ℝ)..Real.sqrt x, Real.exp (-s ^ 2) := by
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (-s ^ 2)
  let F : ℝ → ℝ := fun t ↦ -(2 / Real.sqrt Real.pi) * Real.exp x * G (Real.sqrt (x - t))
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (Real.exp (-u ^ 2)) u := fun u ↦
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2)).integral_hasStrictDerivAt
      0 u).hasDerivAt
  have hG_cont : Continuous G := Differentiable.continuous fun u ↦ (hG_deriv u).differentiableAt
  have hy₂ : ∀ t ∈ Ioo 0 x, iteratedDeriv 2 Real.exp t = Real.exp t := fun t _ ↦ by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hF_cont : ContinuousOn F (Icc 0 x) :=
    continuousOn_const.mul (hG_cont.comp_continuousOn
      (continuousOn_const.sub continuousOn_id).sqrt)
  have hF_deriv : ∀ t ∈ Ioo 0 x,
      HasDerivAt F (Real.exp t / (Real.sqrt Real.pi * Real.sqrt (x - t))) t := fun t ht ↦ by
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have hd_u : HasDerivAt (fun s : ℝ ↦ Real.sqrt (x - s)) ((-1 : ℝ) / (2 * Real.sqrt (x - t))) t :=
      by simpa using ((hasDerivAt_id t).const_sub x).sqrt hxt.ne'
    refine (((hG_deriv (Real.sqrt (x - t))).comp t hd_u).const_mul
      (-(2 / Real.sqrt Real.pi) * Real.exp x)).congr_deriv ?_
    have hexp : Real.exp x * Real.exp (-(x - t)) = Real.exp t := by
      rw [← Real.exp_add, show x + -(x - t) = t by ring]
    rw [Real.sq_sqrt hxt.le]
    calc -(2 / Real.sqrt Real.pi) * Real.exp x *
          (Real.exp (-(x - t)) * (-1 / (2 * Real.sqrt (x - t))))
        = (Real.exp x * Real.exp (-(x - t))) *
            ((2 / Real.sqrt Real.pi) / (2 * Real.sqrt (x - t))) := by ring
      _ = Real.exp t / (Real.sqrt Real.pi * Real.sqrt (x - t)) := by
          rw [hexp]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hxt).ne']
  rw [caputoDerivOrder_two_three_halves_eq_of_antideriv hx hy₂ Real.continuous_exp.continuousOn
    hF_cont hF_deriv]; simp [F, G]

/-- Second IVP benchmark on $(0, 1]$:
$y'' + \frac{1}{2} D^{3/2} y + \frac{1}{2} y =
\frac{3}{2} e^x + \frac{e^x}{\sqrt{\pi}} \int_0^{\sqrt{x}} e^{-s^2}\,\mathrm{d}s$
with $y(0) = 1, y'(0) = 1$. -/
@[expose] noncomputable def ivpExample2 : BagleyTorvikIVP where
  ρ := 1; lam := 1 / 2; σ := 1 / 2; T := 1; γ₁ := 1; γ₂ := 1; m := 2; α := 3 / 2
  h x := (3 / 2) * Real.exp x +
    (Real.exp x / Real.sqrt Real.pi) * ∫ s in (0 : ℝ)..Real.sqrt x, Real.exp (-s ^ 2)

/-- `Real.exp` solves `ivpExample2`. -/
theorem ivpExample2_isSolution_exp : ivpExample2.IsSolution Real.exp := by
  refine ⟨fun x hx ↦ ?_, Real.exp_zero, by simp [ivpExample2]⟩
  have h2 : iteratedDeriv 2 Real.exp x = Real.exp x := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  simp only [ivpExample2, bagleyTorvikOp_def, h2, caputoDerivOrder_two_three_halves_exp hx.1]; ring

/-- Unnormalized Fresnel sine integral $S_{\mathrm{unnorm}}(x) = \int_0^x \sin(t^2)\,\mathrm{d}t$.
-/
@[expose] noncomputable def paperFresnelS (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin (t ^ 2)

/-- Definitional unfolding of `paperFresnelS`. -/
theorem paperFresnelS_def (x : ℝ) : paperFresnelS x = ∫ t in (0 : ℝ)..x, Real.sin (t ^ 2) := rfl

/-- Unnormalized Fresnel cosine integral $C_{\mathrm{unnorm}}(x) = \int_0^x \cos(t^2)\,\mathrm{d}t$.
-/
@[expose] noncomputable def paperFresnelC (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.cos (t ^ 2)

/-- Definitional unfolding of `paperFresnelC`. -/
theorem paperFresnelC_def (x : ℝ) : paperFresnelC x = ∫ t in (0 : ℝ)..x, Real.cos (t ^ 2) := rfl

private lemma hasDerivAt_paperFresnelS (x : ℝ) : HasDerivAt paperFresnelS (Real.sin (x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (t ^ 2)).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma hasDerivAt_paperFresnelC (x : ℝ) : HasDerivAt paperFresnelC (Real.cos (x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t ^ 2)).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- Exact rescaling bridge from `Real.fresnelS` to `paperFresnelS`:
$S_{\mathrm{unnorm}}(\sqrt{\pi / 2}\,u) = \sqrt{\pi / 2}\,S(u)$. -/
theorem paperFresnelS_sqrt_pi_div_two_mul (u : ℝ) :
    paperFresnelS (Real.sqrt (Real.pi / 2) * u) = Real.sqrt (Real.pi / 2) * Real.fresnelS u := by
  set c : ℝ := Real.sqrt (Real.pi / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hmul := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.sin (t ^ 2))
    (a := (0 : ℝ)) (b := u) hc_pos.ne'
  simp only [mul_zero, smul_eq_mul] at hmul
  have hsq : ∀ s : ℝ, (c * s) ^ 2 = Real.pi / 2 * s ^ 2 := fun s ↦ by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)]
  rw [Real.fresnelS_def]; simp_rw [← hsq]
  rw [hmul, ← paperFresnelS_def, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Exact rescaling bridge from `Real.fresnelC` to `paperFresnelC`:
$C_{\mathrm{unnorm}}(\sqrt{\pi / 2}\,u) = \sqrt{\pi / 2}\,C(u)$. -/
theorem paperFresnelC_sqrt_pi_div_two_mul (u : ℝ) :
    paperFresnelC (Real.sqrt (Real.pi / 2) * u) = Real.sqrt (Real.pi / 2) * Real.fresnelC u := by
  set c : ℝ := Real.sqrt (Real.pi / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hmul := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.cos (t ^ 2))
    (a := (0 : ℝ)) (b := u) hc_pos.ne'
  simp only [mul_zero, smul_eq_mul] at hmul
  have hsq : ∀ s : ℝ, (c * s) ^ 2 = Real.pi / 2 * s ^ 2 := fun s ↦ by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)]
  rw [Real.fresnelC_def]; simp_rw [← hsq]
  rw [hmul, ← paperFresnelC_def, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- Inverse rescaling expressing `paperFresnelS` in terms of `Real.fresnelS`. -/
theorem paperFresnelS_eq_fresnelS (x : ℝ) :
    paperFresnelS x = Real.sqrt (Real.pi / 2) * Real.fresnelS (Real.sqrt (2 / Real.pi) * x) := by
  have hmul : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
  rw [← paperFresnelS_sqrt_pi_div_two_mul, ← mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2), hmul, Real.sqrt_one, one_mul]

/-- Inverse rescaling expressing `paperFresnelC` in terms of `Real.fresnelC`. -/
theorem paperFresnelC_eq_fresnelC (x : ℝ) :
    paperFresnelC x = Real.sqrt (Real.pi / 2) * Real.fresnelC (Real.sqrt (2 / Real.pi) * x) := by
  have hmul : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
  rw [← paperFresnelC_sqrt_pi_div_two_mul, ← mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2), hmul, Real.sqrt_one, one_mul]

private lemma iteratedDeriv_two_sin_mul (ω t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.sin (ω * s)) t = -ω ^ 2 * Real.sin (ω * t) := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sin (ω * r)) (ω * Real.cos (ω * s)) s :=
    fun s ↦ (((hasDerivAt_id' s).const_mul ω).sin).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s)) (-ω ^ 2 * Real.sin (ω * t)) t :=
    ((((hasDerivAt_id' t).const_mul ω).cos).const_mul ω).congr_deriv (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun r : ℝ ↦ Real.sin (ω * r)) = fun s ↦ ω * Real.cos (ω * s) from
      funext fun s ↦ (hd1 s).deriv, hd2.deriv]

/-- Exact order-$3/2$ Caputo fractional derivative of $\sin(\omega t)$ ($\omega \ge 0, x > 0$) in
terms of the unnormalized Fresnel integrals `paperFresnelS` and `paperFresnelC`. -/
theorem caputoDerivOrder_two_three_halves_sin_paperFresnel {ω x : ℝ} (hω : 0 ≤ ω) (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ Real.sin (ω * t)) x =
      (2 / Real.sqrt Real.pi) * ω ^ (3 / 2 : ℝ) *
        (Real.cos (ω * x) * paperFresnelS ((ω * x) ^ (1 / 2 : ℝ)) -
          Real.sin (ω * x) * paperFresnelC ((ω * x) ^ (1 / 2 : ℝ))) := by
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · rw [show (fun t : ℝ ↦ Real.sin (0 * t)) = 0 from funext fun t ↦ by simp,
      MeasureTheory.caputoDerivOrder_zero, Real.zero_rpow (by norm_num)]; simp
  · let H : ℝ → ℝ := fun u ↦ Real.cos (ω * x) * paperFresnelS u -
      Real.sin (ω * x) * paperFresnelC u
    let c : ℝ := -(2 / Real.sqrt Real.pi) * ω ^ (3 / 2 : ℝ)
    let F : ℝ → ℝ := fun t ↦ c * H (Real.sqrt (ω * (x - t)))
    have hH_deriv : ∀ u : ℝ, HasDerivAt H (-Real.sin (ω * x - u ^ 2)) u := fun u ↦
      (((hasDerivAt_paperFresnelS u).const_mul (Real.cos (ω * x))).fun_sub
        ((hasDerivAt_paperFresnelC u).const_mul (Real.sin (ω * x)))).congr_deriv
          (by rw [Real.sin_sub]; ring)
    have hH_cont : Continuous H := Differentiable.continuous fun u ↦ (hH_deriv u).differentiableAt
    have hy₂ : ∀ t ∈ Ioo 0 x,
        iteratedDeriv 2 (fun s : ℝ ↦ Real.sin (ω * s)) t = -ω ^ 2 * Real.sin (ω * t) :=
      fun t _ ↦ iteratedDeriv_two_sin_mul ω t
    have hF_cont : ContinuousOn F (Icc 0 x) :=
      continuousOn_const.mul (hH_cont.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sqrt)
    have hF_deriv : ∀ t ∈ Ioo 0 x,
        HasDerivAt F ((-ω ^ 2 * Real.sin (ω * t)) / (Real.sqrt Real.pi * Real.sqrt (x - t))) t :=
      fun t ht ↦ by
        have hxt : 0 < x - t := sub_pos.mpr ht.2
        have hωxt : 0 < ω * (x - t) := mul_pos hω_pos hxt
        have hd_in : HasDerivAt (fun s : ℝ ↦ ω * (x - s)) (-ω) t := by
          simpa using ((hasDerivAt_id t).const_sub x).const_mul ω
        have hd_u := hd_in.sqrt hωxt.ne'
        refine (((hH_deriv (Real.sqrt (ω * (x - t)))).comp t hd_u).const_mul c).congr_deriv ?_
        have hω32 : ω ^ (3 / 2 : ℝ) = ω * Real.sqrt ω := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hω_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        dsimp only [c]
        rw [Real.sq_sqrt hωxt.le, show ω * x - ω * (x - t) = ω * t by ring,
          Real.sqrt_mul hω_pos.le, hω32]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hω_pos).ne',
          (Real.sqrt_pos.mpr hxt).ne']
    rw [caputoDerivOrder_two_three_halves_eq_of_antideriv hx hy₂ (by fun_prop) hF_cont hF_deriv,
      show F x = 0 by simp [F, H, paperFresnelS, paperFresnelC], zero_sub]
    dsimp only [F, c, H]; rw [sub_zero, Real.sqrt_eq_rpow (ω * x)]; ring

/-- Exact order-$3/2$ Caputo fractional derivative of $\sin(\omega t)$ ($\omega \ge 0, x > 0$) in
terms of the standard normalized Fresnel integrals `Real.fresnelS` and `Real.fresnelC`. -/
theorem caputoDerivOrder_two_three_halves_sin_fresnel {ω x : ℝ} (hω : 0 ≤ ω) (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ Real.sin (ω * t)) x =
      Real.sqrt 2 * ω ^ (3 / 2 : ℝ) *
        (Real.cos (ω * x) * Real.fresnelS (Real.sqrt (2 / Real.pi) * (ω * x) ^ (1 / 2 : ℝ)) -
          Real.sin (ω * x) * Real.fresnelC (Real.sqrt (2 / Real.pi) * (ω * x) ^ (1 / 2 : ℝ))) := by
  rw [caputoDerivOrder_two_three_halves_sin_paperFresnel hω hx, paperFresnelS_eq_fresnelS,
    paperFresnelC_eq_fresnelC, Real.sqrt_div Real.pi_pos.le]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [hs2]; ring

/-- Third IVP benchmark on $(0, 1]$ using the standard normalized Fresnel integrals `Real.fresnelS`
and `Real.fresnelC`. -/
@[expose] noncomputable def ivpExample3Normalized (ω : ℝ) : BagleyTorvikIVP where
  ρ := 1; lam := 1; σ := 1; T := 1; γ₁ := 0; γ₂ := ω; m := 2; α := 3 / 2
  h x := Real.sin (ω * x) - ω ^ 2 * Real.sin (ω * x) +
    Real.sqrt 2 * ω ^ (3 / 2 : ℝ) *
      (Real.cos (ω * x) * Real.fresnelS (Real.sqrt (2 / Real.pi) * (ω * x) ^ (1 / 2 : ℝ)) -
        Real.sin (ω * x) * Real.fresnelC (Real.sqrt (2 / Real.pi) * (ω * x) ^ (1 / 2 : ℝ)))

/-- Repaired third IVP benchmark on $(0, 1]$ using `paperFresnelS` and `paperFresnelC` with the
consistent prefactor $\frac{2}{\sqrt{\pi}} \omega^{3/2}$ and argument $(\omega x)^{1/2}$. -/
@[expose] noncomputable def ivpExample3Repaired (ω : ℝ) : BagleyTorvikIVP where
  ρ := 1; lam := 1; σ := 1; T := 1; γ₁ := 0; γ₂ := ω; m := 2; α := 3 / 2
  h x := Real.sin (ω * x) - ω ^ 2 * Real.sin (ω * x) +
    (2 / Real.sqrt Real.pi) * ω ^ (3 / 2 : ℝ) *
      (Real.cos (ω * x) * paperFresnelS ((ω * x) ^ (1 / 2 : ℝ)) -
        Real.sin (ω * x) * paperFresnelC ((ω * x) ^ (1 / 2 : ℝ)))

/-- For $\omega \ge 0$, $t \mapsto \sin(\omega t)$ solves `ivpExample3Repaired ω`. -/
theorem ivpExample3Repaired_isSolution {ω : ℝ} (hω : 0 ≤ ω) :
    (ivpExample3Repaired ω).IsSolution (fun t ↦ Real.sin (ω * t)) :=
  ⟨fun x hx ↦ by
    simp only [ivpExample3Repaired, bagleyTorvikOp_def, one_mul, iteratedDeriv_two_sin_mul,
      caputoDerivOrder_two_three_halves_sin_paperFresnel hω hx.1]; ring,
    by simp [ivpExample3Repaired],
    by simpa [ivpExample3Repaired] using
      ((((hasDerivAt_id' (0 : ℝ)).const_mul ω).sin).congr_deriv (by simp)).deriv⟩

/-- For $\omega \ge 0$, $t \mapsto \sin(\omega t)$ solves `ivpExample3Normalized ω`. -/
theorem ivpExample3Normalized_isSolution {ω : ℝ} (hω : 0 ≤ ω) :
    (ivpExample3Normalized ω).IsSolution (fun t ↦ Real.sin (ω * t)) :=
  ⟨fun x hx ↦ by
    simp only [ivpExample3Normalized, bagleyTorvikOp_def, one_mul, iteratedDeriv_two_sin_mul,
      caputoDerivOrder_two_three_halves_sin_fresnel hω hx.1]; ring,
    by simp [ivpExample3Normalized],
    by simpa [ivpExample3Normalized] using
      ((((hasDerivAt_id' (0 : ℝ)).const_mul ω).sin).congr_deriv (by simp)).deriv⟩

/-- Literal third IVP benchmark combining the normalized-Fresnel formula with the unnormalized
integrals `paperFresnelS` and `paperFresnelC`. -/
@[expose] noncomputable def ivpExample3Literal (ω : ℝ) : BagleyTorvikIVP where
  ρ := 1; lam := 1; σ := 1; T := 1; γ₁ := 0; γ₂ := ω; m := 2; α := 3 / 2
  h x := Real.sin (ω * x) - ω ^ 2 * Real.sin (ω * x) +
    Real.sqrt 2 * ω ^ (3 / 2 : ℝ) *
      (Real.cos (ω * x) * paperFresnelS (Real.sqrt (2 / Real.pi) * (ω * x) ^ (1 / 2 : ℝ)) -
        Real.sin (ω * x) * paperFresnelC (Real.sqrt (2 / Real.pi) * (ω * x) ^ (1 / 2 : ℝ)))

private lemma cos_le_quartic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h2 := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring : 2 * t ^ (2 - 1) / 2 = t)
    have h4 := ((hasDerivAt_pow 4 t).div_const 24).congr_deriv
      (by ring : 4 * t ^ (4 - 1) / 24 = t ^ 3 / 6)
    exact ((((hasDerivAt_const t (1 : ℝ)).fun_sub h2).fun_add h4).fun_sub
      (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (by fun_prop)
    (fun t _ ↦ hg_deriv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin t - (t - t ^ 3 / 6)).intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.sin t - (t - t ^ 3 / 6)) := by
    rw [intervalIntegral.integral_of_le hx]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
      linarith [Real.sin_gt_sub_cube ht.1]
  dsimp only [g] at hint; norm_num at hint; linarith

private lemma sin_le_quintic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦ by
    have h3 := ((hasDerivAt_pow 3 t).div_const 6).congr_deriv
      (by ring : 3 * t ^ (3 - 1) / 6 = t ^ 2 / 2)
    have h5 := ((hasDerivAt_pow 5 t).div_const 120).congr_deriv
      (by ring : 5 * t ^ (5 - 1) / 120 = t ^ 4 / 24)
    exact ((((hasDerivAt_id t).fun_sub h3).fun_add h5).fun_sub
      (Real.hasDerivAt_sin t)).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (by fun_prop)
    (fun t _ ↦ hg_deriv t)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t).intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) := by
    rw [intervalIntegral.integral_of_le hx]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht ↦ by
      linarith [cos_le_quartic_of_nonneg ht.1.le]
  dsimp only [g] at hint; norm_num [Real.sin_zero] at hint; linarith

private lemma paperFresnelS_bounds {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 / 3 - u ^ 7 / 42 ≤ paperFresnelS u ∧ paperFresnelS u ≤ u ^ 3 / 3 := by
  rw [paperFresnelS_def]
  have hi_sin : IntervalIntegrable (fun t : ℝ ↦ Real.sin (t ^ 2)) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hi_lo : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 - t ^ 6 / 6) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hi_hi : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have h_hi_val : (∫ t in (0 : ℝ)..u, t ^ 2) = u ^ 3 / 3 := by simp [integral_pow]; norm_num
  have h_lo_val : (∫ t in (0 : ℝ)..u, (t ^ 2 - t ^ 6 / 6)) = u ^ 3 / 3 - u ^ 7 / 42 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 7 / 42) (t ^ 2 - t ^ 6 / 6) t :=
      fun t ↦ (((hasDerivAt_pow 3 t).div_const 3).fun_sub
        ((hasDerivAt_pow 7 t).div_const 42)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi_lo]; ring
  refine ⟨h_lo_val ▸ intervalIntegral.integral_mono_on hu hi_lo hi_sin fun t _ ↦ ?_,
    h_hi_val ▸ intervalIntegral.integral_mono_on hu hi_sin hi_hi fun t _ ↦ ?_⟩
  · rcases eq_or_lt_of_le (sq_nonneg t) with h0 | hpos
    · have ht0 := sq_eq_zero_iff.mp h0.symm; subst ht0; norm_num
    · linarith [Real.sin_gt_sub_cube hpos, show (t ^ 2) ^ 3 = t ^ 6 by ring]
  · rcases eq_or_lt_of_le (sq_nonneg t) with h0 | hpos
    · have ht0 := sq_eq_zero_iff.mp h0.symm; subst ht0; norm_num
    · exact (Real.sin_lt hpos).le

private lemma paperFresnelC_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 5 / 10 ≤ paperFresnelC u ∧ paperFresnelC u ≤ u - u ^ 5 / 10 + u ^ 9 / 216 := by
  rw [paperFresnelC_def]
  have hi_cos : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t ^ 2)) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hi_lo : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 4 / 2) MeasureTheory.volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hi_hi : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 4 / 2 + t ^ 8 / 24)
      MeasureTheory.volume 0 u := Continuous.intervalIntegrable (by fun_prop) 0 u
  have h_lo_val : (∫ t in (0 : ℝ)..u, (1 - t ^ 4 / 2)) = u - u ^ 5 / 10 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - s ^ 5 / 10) (1 - t ^ 4 / 2) t := fun t ↦
      ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 5 t).div_const 10)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi_lo]; ring
  have h_hi_val : (∫ t in (0 : ℝ)..u, (1 - t ^ 4 / 2 + t ^ 8 / 24)) =
      u - u ^ 5 / 10 + u ^ 9 / 216 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - s ^ 5 / 10 + s ^ 9 / 216)
        (1 - t ^ 4 / 2 + t ^ 8 / 24) t := fun t ↦
      (((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 5 t).div_const 10)).fun_add
        ((hasDerivAt_pow 9 t).div_const 216)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi_hi]; ring
  refine ⟨h_lo_val ▸ intervalIntegral.integral_mono_on hu hi_lo hi_cos fun t _ ↦ ?_,
    h_hi_val ▸ intervalIntegral.integral_mono_on hu hi_cos hi_hi fun t _ ↦ ?_⟩
  · linarith [Real.one_sub_sq_div_two_le_cos (x := t ^ 2), show (t ^ 2) ^ 2 = t ^ 4 by ring]
  · linarith [cos_le_quartic_of_nonneg (sq_nonneg t), show (t ^ 2) ^ 2 = t ^ 4 by ring,
      show (t ^ 2) ^ 4 = t ^ 8 by ring]

/-- Discrepancy witness for `ivpExample3Literal`: at $\omega = 1$ and $x = 1/2 \in (0, 1]$,
substituting the unnormalized `paperFresnelS` and `paperFresnelC` directly into the literal
forcing display disagrees with
`bagleyTorvikOp 1 1 1 2 (3 / 2) (fun t ↦ Real.sin (1 * t)) (1 / 2)`. -/
theorem ivpExample3Literal_op_ne_at_one_half :
    bagleyTorvikOp 1 1 1 2 (3 / 2) (fun t : ℝ ↦ Real.sin (1 * t)) (1 / 2) ≠
      (ivpExample3Literal 1).h (1 / 2) := by
  have hrep := (ivpExample3Repaired_isSolution (ω := 1) zero_le_one).1 (1 / 2)
    ⟨by norm_num, by norm_num [ivpExample3Repaired]⟩
  simp only [ivpExample3Repaired] at hrep; rw [hrep]
  simp only [ivpExample3Literal, one_mul, one_pow, Real.one_rpow, ← Real.sqrt_eq_rpow]
  have hu1_eq : Real.sqrt (2 / Real.pi) * Real.sqrt (1 / 2) = Real.sqrt (1 / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / Real.pi)]; congr 1; ring
  rw [hu1_eq]
  set u₁ : ℝ := Real.sqrt (1 / Real.pi)
  set u₂ : ℝ := Real.sqrt (1 / 2 : ℝ)
  set T_true : ℝ := (2 / Real.sqrt Real.pi) *
    (Real.cos (1 / 2) * paperFresnelS u₂ - Real.sin (1 / 2) * paperFresnelC u₂)
  set T_lit : ℝ := Real.sqrt 2 *
    (Real.cos (1 / 2) * paperFresnelS u₁ - Real.sin (1 / 2) * paperFresnelC u₁)
  suffices hlt : T_lit < T_true by intro heq; linarith
  have hcos_lo : (7 / 8 : ℝ) ≤ Real.cos (1 / 2) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))]
  have hcos_hi : Real.cos (1 / 2) ≤ 88 / 100 := by
    linarith [cos_le_quartic_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num)]
  have hsin_lo : (23 / 48 : ℝ) < Real.sin (1 / 2) := by
    linarith [Real.sin_gt_sub_cube (x := (1 / 2 : ℝ)) (by norm_num)]
  have hsin_hi : Real.sin (1 / 2) ≤ 48 / 100 := by
    linarith [sin_le_quintic_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num)]
  have hu1_nn : 0 ≤ u₁ := Real.sqrt_nonneg _
  have hu1_lo : (56 / 100 : ℝ) < u₁ := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]
  have hu1_hi : u₁ < 57 / 100 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
  have hu2_nn : 0 ≤ u₂ := Real.sqrt_nonneg _
  have hu2_lo : (707 / 1000 : ℝ) < u₂ := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hu2_hi : u₂ < 708 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hspi_lo : (1771 / 1000 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d2]
  obtain ⟨hS1_lo, hS1_hi⟩ := paperFresnelS_bounds hu1_nn
  obtain ⟨hC1_lo, _⟩ := paperFresnelC_bounds hu1_nn
  obtain ⟨hS2_lo, _⟩ := paperFresnelS_bounds hu2_nn
  obtain ⟨hC2_lo, hC2_hi⟩ := paperFresnelC_bounds hu2_nn
  have hS1_num : paperFresnelS u₁ < 62 / 1000 := by
    linarith [pow_lt_pow_left₀ hu1_hi hu1_nn (show 3 ≠ 0 by omega)]
  have hC1_num : (553 / 1000 : ℝ) < paperFresnelC u₁ := by
    linarith [pow_lt_pow_left₀ hu1_hi hu1_nn (show 5 ≠ 0 by omega)]
  have hS2_num : (115 / 1000 : ℝ) < paperFresnelS u₂ := by
    linarith [pow_lt_pow_left₀ hu2_lo (by norm_num) (show 3 ≠ 0 by omega),
      pow_lt_pow_left₀ hu2_hi hu2_nn (show 7 ≠ 0 by omega)]
  have hC2_num : paperFresnelC u₂ < 691 / 1000 := by
    linarith [pow_lt_pow_left₀ hu2_lo (by norm_num) (show 5 ≠ 0 by omega),
      pow_lt_pow_left₀ hu2_hi hu2_nn (show 9 ≠ 0 by omega)]
  have hS1_nn : 0 ≤ paperFresnelS u₁ := by
    nlinarith [pow_nonneg hu1_nn 3,
      pow_le_pow_of_le_one hu1_nn (by linarith : u₁ ≤ 1) (show 3 ≤ 7 by omega)]
  have hC2_nn : 0 ≤ paperFresnelC u₂ := by
    linarith [pow_le_of_le_one hu2_nn (by linarith : u₂ ≤ 1) (show 5 ≠ 0 by omega)]
  have h_lit_bound : T_lit < -28 / 100 := by
    have : Real.cos (1 / 2) * paperFresnelS u₁ - Real.sin (1 / 2) * paperFresnelC u₁ < -1 / 5 := by
      nlinarith
    dsimp only [T_lit]; nlinarith [Real.sqrt_nonneg 2]
  have h_true_bound : (-27 / 100 : ℝ) < T_true := by
    have : (-232 / 1000 : ℝ) <
        Real.cos (1 / 2) * paperFresnelS u₂ - Real.sin (1 / 2) * paperFresnelC u₂ := by nlinarith
    have : 2 / Real.sqrt Real.pi < 2000 / 1771 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]; linarith
    dsimp only [T_true]; nlinarith [div_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos)]
  linarith

/-- `t ↦ Real.sin (1 * t)` does not solve `ivpExample3Literal 1`. -/
theorem not_ivpExample3Literal_one_isSolution :
    ¬ (ivpExample3Literal 1).IsSolution (fun t : ℝ ↦ Real.sin (1 * t)) :=
  fun h ↦ ivpExample3Literal_op_ne_at_one_half
    (h.1 (1 / 2) ⟨by norm_num, by norm_num [ivpExample3Literal]⟩)

end Papers.arxiv_2508_08067
