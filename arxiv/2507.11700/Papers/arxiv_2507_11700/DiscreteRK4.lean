module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stylianos Savva, "Norm-Stabilized
   Imaginary-Time Evolution via Feedback Control", arXiv:2507.11700,
   https://arxiv.org/abs/2507.11700. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Spatial Finite-Difference Discretization and RK4 Time Integration for Stabilized ITE

This module formalizes the spatial finite-difference discretization, semi-discrete norm and
energy dynamics, classical fourth-order Runge–Kutta (RK4) time integration, adaptive feedback
controller, and spatial truncation error analysis for the one-dimensional nonlinear Schrödinger
equation (NLSE) under standard Lean axioms.

## Main declarations

* `gridSpacing`, `gridPoint`, `discreteLaplacian`, `discreteNLSEHamiltonian`,
  `discreteL2NormSq`, `discreteNLSEEnergy`, `discreteL2ErrorSq`, `discreteFeedbackRHS`,
  `discreteRealFeedbackRHS`: uniform periodic grid on `ZMod N`, second-order central finite
  difference Laplacian, discrete NLSE Hamiltonian, trapezoidal/periodic `L²` norm squared,
  discrete NLSE energy, discrete `L²` error squared, imaginary phase-feedback vector field, and
  repaired real chemical-potential feedback vector field.
* `discreteLaplacian_eq_neg_periodicLaplacian`, `sum_conj_mul_discreteLaplacian`,
  `re_sum_conj_mul_discreteNLSEHamiltonian`: matrix bridge to `Matrix.periodicLaplacian` and
  discrete summation by parts on `ZMod N`.
* `hasDerivAt_discreteL2NormSq_of_semiDiscreteFeedback`,
  `semiDiscrete_gaugeTransform_solves_baseline`,
  `hasDerivAt_discreteL2NormSq_of_semiDiscreteRealFeedback`,
  `discreteL2NormSq_eq_const_of_semiDiscreteLagrange`,
  `hasDerivAt_discreteNLSEEnergy_of_semiDiscreteRealFeedback`,
  `deriv_discreteNLSEEnergy_nonpos_of_semiDiscreteLagrange`: semi-discrete norm evolution,
  `U(1)`-gauge equivalence between imaginary phase feedback and baseline semi-discrete ITE,
  and exact norm preservation with nonpositive energy derivative under real Lagrange-multiplier
  feedback.
* `discreteRK4Step`, `discreteRealRK4Step`, `discreteAdaptiveMu`, `discreteAdaptiveStepPair`,
  `discreteRK4Step_eq_stages`, `discreteRK4Step_smul_cexp`, `star_discreteRK4Step`,
  `discreteL2NormSq_discreteRK4Step_neg_mu_of_real`, `rk4StabilityPolyComplex`,
  `norm_sq_rk4StabilityPolyComplex_I_mul`, `discreteRK4Step_const_linear`,
  `discreteL2NormSq_discreteRK4Step_const_linear_lt`, `discreteRealRK4Step_const_linear`:
  RK4 time-stepping operators, adaptive controller, `U(1)`-equivariance, conjugation symmetry
  showing norm invariance under `μ ↦ -μ` from real states, complex RK4 stability polynomial
  analysis, and strict norm dissipation on spatially constant linear modes.
* `norm_discreteLaplacian_sub_iteratedDeriv_two_le`: second-order `O(Δx²)` spatial consistency
  bound `(M₄ / 12) Δx²` for `discreteLaplacian` on periodic `C⁴` wavefunctions.

## Source correspondence

* `main.tex`, Section 4 (Eqs. 11–12) and Appendix A.2: spatial
  discretization `Δx = L / N`, periodic central-difference Laplacian, and discrete NLSE
  Hamiltonian `H[ψ]`.
* `main.tex`, Section 4 (Eqs. 13–20) and Appendix A.3: classical
  four-stage RK4 time integrator, piecewise-constant `μ(τ)` evaluation per RK4 step,
  trapezoidal-rule norm `∑_j |ψ_j|² Δx`, and adaptive update
  `μ_n = α (‖ψ_n‖² - ‖ψ_{n-1}‖²) / Δτ`.

## Formalization Notes

In `main.tex` (Section 4, Eqs. 13–20, and Appendix A.3), the
discretized feedback equation `f(ψ) = -H[ψ] + i μ(τ) ψ` with real `μ(τ)` is integrated with
classical RK4 using outer-level updates `μ_n = α (‖ψ_n‖² - ‖ψ_{n-1}‖²) / Δτ`. At the
semi-discrete level, `+ i μ(τ) ψ` drops out of `d/dτ ‖ψ‖²` and is `U(1)`-gauge equivalent to
baseline semi-discrete ITE (`semiDiscrete_gaugeTransform_solves_baseline`), whereas real
chemical-potential feedback `+ μ(τ) ψ` (`discreteRealFeedbackRHS`) yields exact semi-discrete
norm conservation (`discreteL2NormSq_eq_const_of_semiDiscreteLagrange`) and nonpositive discrete
energy derivative (`deriv_discreteNLSEEnergy_nonpos_of_semiDiscreteLagrange`). At the fully
discrete RK4 level, for any real-valued grid state `ψ` (`∀ j, (ψ j).im = 0`, including the
discretized bright soliton initial profile `sech(x_j)`), `discreteRK4Step` satisfies conjugation
symmetry `star (discreteRK4Step L N g μ dt ψ j) = discreteRK4Step L N g (-μ) dt ψ j`, so the
post-step `L²` norm is invariant under `μ ↦ -μ`
(`discreteL2NormSq_discreteRK4Step_neg_mu_of_real`). On spatially constant linear modes (`g = 0`),
one RK4 step multiplies by `rk4StabilityPolyComplex (I * dt * μ)`, whose squared modulus
`1 - (dt * μ)^6 (8 - (dt * μ)^2) / 576` is strictly less than `1` for `0 < |dt * μ| < √8`
(`discreteL2NormSq_discreteRK4Step_const_linear_lt`), producing numerical norm dissipation rather
than norm stabilization.
-/

@[expose] public section

namespace Papers.arxiv_2507_11700

open scoped Matrix

/-! ### 1. Periodic Grid & Finite-Difference Operators on `ZMod N` -/

section DiscreteOperators

/-- Uniform spatial grid spacing `Δx = L / N` on `[-L / 2, L / 2]`. -/
noncomputable def gridSpacing (L : ℝ) (N : ℕ) : ℝ :=
  L / N

/-- Definitional unfolding of `gridSpacing`. -/
theorem gridSpacing_def (L : ℝ) (N : ℕ) :
    gridSpacing L N = L / N :=
  rfl

/-- Evaluation of `gridSpacing`. -/
@[simp, grind =]
theorem gridSpacing_apply (L : ℝ) (N : ℕ) :
    gridSpacing L N = L / N :=
  rfl

/-- Positivity of `gridSpacing` when `0 < L` and `N ≠ 0`. -/
theorem gridSpacing_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : N ≠ 0) :
    0 < gridSpacing L N :=
  div_pos hL (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

/-- Nonnegativity of `gridSpacing` when `0 ≤ L`. -/
theorem gridSpacing_nonneg {L : ℝ} (hL : 0 ≤ L) (N : ℕ) :
    0 ≤ gridSpacing L N :=
  div_nonneg hL (Nat.cast_nonneg N)

/-- Uniform periodic grid node `x_j = -L / 2 + j Δx` indexed by `j : ZMod N`. -/
noncomputable def gridPoint (L : ℝ) (N : ℕ) (j : ZMod N) : ℝ :=
  -L / 2 + (j.val : ℝ) * gridSpacing L N

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (L : ℝ) (N : ℕ) (j : ZMod N) :
    gridPoint L N j = -L / 2 + (j.val : ℝ) * gridSpacing L N :=
  rfl

/-- Evaluation of `gridPoint`. -/
@[simp, grind =]
theorem gridPoint_apply (L : ℝ) (N : ℕ) (j : ZMod N) :
    gridPoint L N j = -L / 2 + (j.val : ℝ) * gridSpacing L N :=
  rfl

/-- Second-order central finite-difference Laplacian `(ψ_{j+1} - 2 ψ_j + ψ_{j-1}) / Δx²` with
periodic wraparound on `ZMod N`. -/
noncomputable def discreteLaplacian (L : ℝ) (N : ℕ) (ψ : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) / ((gridSpacing L N ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `discreteLaplacian`. -/
theorem discreteLaplacian_def (L : ℝ) (N : ℕ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteLaplacian L N ψ j =
      (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) / ((gridSpacing L N ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Evaluation of `discreteLaplacian`. -/
@[simp, grind =]
theorem discreteLaplacian_apply (L : ℝ) (N : ℕ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteLaplacian L N ψ j =
      (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) / ((gridSpacing L N ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Spatially discretized 1D NLSE Hamiltonian
`H[ψ]_j = -(1 / 2) (∇²_h ψ)_j + g |ψ_j|² ψ_j`. -/
noncomputable def discreteNLSEHamiltonian (L : ℝ) (N : ℕ) (g : ℝ) (ψ : ZMod N → ℂ)
    (j : ZMod N) : ℂ :=
  -(1 / 2 : ℂ) * discreteLaplacian L N ψ j + (g : ℂ) * ((‖ψ j‖ ^ 2 : ℝ) : ℂ) * ψ j

/-- Definitional unfolding of `discreteNLSEHamiltonian`. -/
theorem discreteNLSEHamiltonian_def (L : ℝ) (N : ℕ) (g : ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteNLSEHamiltonian L N g ψ j =
      -(1 / 2 : ℂ) * discreteLaplacian L N ψ j + (g : ℂ) * ((‖ψ j‖ ^ 2 : ℝ) : ℂ) * ψ j :=
  rfl

/-- Evaluation of `discreteNLSEHamiltonian`. -/
@[simp, grind =]
theorem discreteNLSEHamiltonian_apply (L : ℝ) (N : ℕ) (g : ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteNLSEHamiltonian L N g ψ j =
      -(1 / 2 : ℂ) * discreteLaplacian L N ψ j + (g : ℂ) * ((‖ψ j‖ ^ 2 : ℝ) : ℂ) * ψ j :=
  rfl

/-- Periodic trapezoidal squared `L²` norm `Δx ∑_j |ψ_j|²` on `ZMod N`. -/
noncomputable def discreteL2NormSq (L : ℝ) (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) : ℝ :=
  gridSpacing L N * ∑ j : ZMod N, ‖ψ j‖ ^ 2

/-- Definitional unfolding of `discreteL2NormSq`. -/
theorem discreteL2NormSq_def (L : ℝ) (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) :
    discreteL2NormSq L N ψ = gridSpacing L N * ∑ j : ZMod N, ‖ψ j‖ ^ 2 :=
  rfl

/-- Evaluation of `discreteL2NormSq`. -/
@[simp, grind =]
theorem discreteL2NormSq_apply (L : ℝ) (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) :
    discreteL2NormSq L N ψ = gridSpacing L N * ∑ j : ZMod N, ‖ψ j‖ ^ 2 :=
  rfl

/-- Nonnegativity of `discreteL2NormSq` when `0 ≤ L`. -/
theorem discreteL2NormSq_nonneg {L : ℝ} (hL : 0 ≤ L) (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) :
    0 ≤ discreteL2NormSq L N ψ := by
  rw [discreteL2NormSq_apply]
  exact mul_nonneg (gridSpacing_nonneg hL N) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Discrete NLSE energy functional
`(Δx / 2) ∑_j |(ψ_{j+1} - ψ_j) / Δx|² + (g Δx / 2) ∑_j |ψ_j|⁴`. -/
noncomputable def discreteNLSEEnergy (L : ℝ) (N : ℕ) [NeZero N] (g : ℝ) (ψ : ZMod N → ℂ) : ℝ :=
  (gridSpacing L N / 2) * ∑ j : ZMod N, ‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 +
    (g * gridSpacing L N / 2) * ∑ j : ZMod N, ‖ψ j‖ ^ 4

/-- Definitional unfolding of `discreteNLSEEnergy`. -/
theorem discreteNLSEEnergy_def (L : ℝ) (N : ℕ) [NeZero N] (g : ℝ) (ψ : ZMod N → ℂ) :
    discreteNLSEEnergy L N g ψ =
      (gridSpacing L N / 2) * ∑ j : ZMod N, ‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 +
        (g * gridSpacing L N / 2) * ∑ j : ZMod N, ‖ψ j‖ ^ 4 :=
  rfl

/-- Evaluation of `discreteNLSEEnergy`. -/
@[simp, grind =]
theorem discreteNLSEEnergy_apply (L : ℝ) (N : ℕ) [NeZero N] (g : ℝ) (ψ : ZMod N → ℂ) :
    discreteNLSEEnergy L N g ψ =
      (gridSpacing L N / 2) * ∑ j : ZMod N, ‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 +
        (g * gridSpacing L N / 2) * ∑ j : ZMod N, ‖ψ j‖ ^ 4 :=
  rfl

/-- Discrete squared `L²` error `Δx ∑_j |ψ_j - ψ_{ref,j}|²` between two grid wavefunctions. -/
noncomputable def discreteL2ErrorSq (L : ℝ) (N : ℕ) [NeZero N] (ψ ψRef : ZMod N → ℂ) : ℝ :=
  gridSpacing L N * ∑ j : ZMod N, ‖ψ j - ψRef j‖ ^ 2

/-- Definitional unfolding of `discreteL2ErrorSq`. -/
theorem discreteL2ErrorSq_def (L : ℝ) (N : ℕ) [NeZero N] (ψ ψRef : ZMod N → ℂ) :
    discreteL2ErrorSq L N ψ ψRef = gridSpacing L N * ∑ j : ZMod N, ‖ψ j - ψRef j‖ ^ 2 :=
  rfl

/-- Evaluation of `discreteL2ErrorSq`. -/
@[simp, grind =]
theorem discreteL2ErrorSq_apply (L : ℝ) (N : ℕ) [NeZero N] (ψ ψRef : ZMod N → ℂ) :
    discreteL2ErrorSq L N ψ ψRef = gridSpacing L N * ∑ j : ZMod N, ‖ψ j - ψRef j‖ ^ 2 :=
  rfl

/-- Nonnegativity of `discreteL2ErrorSq` when `0 ≤ L`. -/
theorem discreteL2ErrorSq_nonneg {L : ℝ} (hL : 0 ≤ L) (N : ℕ) [NeZero N]
    (ψ ψRef : ZMod N → ℂ) :
    0 ≤ discreteL2ErrorSq L N ψ ψRef := by
  rw [discreteL2ErrorSq_apply]
  exact mul_nonneg (gridSpacing_nonneg hL N) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero self-error for `discreteL2ErrorSq`. -/
theorem discreteL2ErrorSq_self (L : ℝ) (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) :
    discreteL2ErrorSq L N ψ ψ = 0 := by
  simp [discreteL2ErrorSq_apply]

/-- Semi-discrete right-hand side `f(ψ) = -H[ψ] + i μ ψ` with imaginary phase feedback. -/
noncomputable def discreteFeedbackRHS (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ) :
    ZMod N → ℂ :=
  fun j ↦ -discreteNLSEHamiltonian L N g ψ j + Complex.I * (μ : ℂ) * ψ j

/-- Function-level unfolding of `discreteFeedbackRHS`. -/
theorem discreteFeedbackRHS_def (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ) :
    discreteFeedbackRHS L N g μ ψ =
      fun j ↦ -discreteNLSEHamiltonian L N g ψ j + Complex.I * (μ : ℂ) * ψ j :=
  rfl

/-- Pointwise evaluation of `discreteFeedbackRHS`. -/
@[simp, grind =]
theorem discreteFeedbackRHS_apply (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteFeedbackRHS L N g μ ψ j =
      -discreteNLSEHamiltonian L N g ψ j + Complex.I * (μ : ℂ) * ψ j :=
  rfl

/-- Repaired semi-discrete right-hand side `f_{real}(ψ) = -H[ψ] + μ ψ` with real
chemical-potential feedback. -/
noncomputable def discreteRealFeedbackRHS (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ) :
    ZMod N → ℂ :=
  fun j ↦ -discreteNLSEHamiltonian L N g ψ j + (μ : ℂ) * ψ j

/-- Function-level unfolding of `discreteRealFeedbackRHS`. -/
theorem discreteRealFeedbackRHS_def (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ) :
    discreteRealFeedbackRHS L N g μ ψ =
      fun j ↦ -discreteNLSEHamiltonian L N g ψ j + (μ : ℂ) * ψ j :=
  rfl

/-- Pointwise evaluation of `discreteRealFeedbackRHS`. -/
@[simp, grind =]
theorem discreteRealFeedbackRHS_apply (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ)
    (j : ZMod N) :
    discreteRealFeedbackRHS L N g μ ψ j =
      -discreteNLSEHamiltonian L N g ψ j + (μ : ℂ) * ψ j :=
  rfl

end DiscreteOperators

/-! ### 2. Bridge to `Matrix.periodicLaplacian` & Discrete Summation by Parts -/

section DiscreteSummationByParts

private theorem conj_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem normSq_div_ofReal_eq (z : ℂ) (h : ℝ) :
    ((‖z / (h : ℂ)‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ z * z) / ((h ^ 2 : ℝ) : ℂ) := by
  by_cases hh : h = 0
  · subst hh
    simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, Complex.ofReal_div,
      conj_mul_self_eq_normSq]

private theorem sum_conj_sub_mul_sub (N : ℕ) [NeZero N] (φ ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, starRingEnd ℂ (φ (j + 1) - φ j) * (ψ (j + 1) - ψ j) =
      -∑ j : ZMod N, starRingEnd ℂ (φ (j + 1) - 2 * φ j + φ (j - 1)) * ψ j := by
  have h1 :
      ∑ j : ZMod N, starRingEnd ℂ (φ (j + 1)) * ψ (j + 1) =
        ∑ j : ZMod N, starRingEnd ℂ (φ j) * ψ j :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
      (fun j ↦ starRingEnd ℂ (φ (j + 1)) * ψ (j + 1))
      (fun j ↦ starRingEnd ℂ (φ j) * ψ j) (fun _ ↦ rfl)
  have h2 :
      ∑ j : ZMod N, starRingEnd ℂ (φ j) * ψ (j + 1) =
        ∑ j : ZMod N, starRingEnd ℂ (φ (j - 1)) * ψ j :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
      (fun j ↦ starRingEnd ℂ (φ j) * ψ (j + 1))
      (fun j ↦ starRingEnd ℂ (φ (j - 1)) * ψ j)
      (fun j ↦ by dsimp; rw [add_sub_cancel_right])
  have hexp :
      ∀ j : ZMod N,
        starRingEnd ℂ (φ (j + 1) - φ j) * (ψ (j + 1) - ψ j) =
          starRingEnd ℂ (φ (j + 1)) * ψ (j + 1) - starRingEnd ℂ (φ j) * ψ (j + 1) -
            starRingEnd ℂ (φ (j + 1)) * ψ j + starRingEnd ℂ (φ j) * ψ j := fun j ↦ by
    simp only [map_sub]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

/-- Bridge between `discreteLaplacian` and `Matrix.periodicLaplacian`:
`(∇²_h ψ)_j = -((L_N *ᵥ ψ)_j) / Δx²`. -/
theorem discreteLaplacian_eq_neg_periodicLaplacian (L : ℝ) (N : ℕ) [NeZero N]
    (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteLaplacian L N ψ j =
      -(((Matrix.periodicLaplacian N).map Complex.ofReal *ᵥ ψ) j) /
        ((gridSpacing L N ^ 2 : ℝ) : ℂ) := by
  rw [discreteLaplacian_apply, Matrix.periodicLaplacian_map_ofReal_mulVec]
  ring

/-- Discrete summation by parts for `discreteLaplacian` on `ZMod N`:
`∑_j ψ_j* (∇²_h ψ)_j = -∑_j |(ψ_{j+1} - ψ_j) / Δx|²`. -/
theorem sum_conj_mul_discreteLaplacian (L : ℝ) (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, starRingEnd ℂ (ψ j) * discreteLaplacian L N ψ j =
      -∑ j : ZMod N,
        ((‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 :
      ∑ j : ZMod N, starRingEnd ℂ (ψ j) * discreteLaplacian L N ψ j =
        (∑ j : ZMod N, starRingEnd ℂ (ψ j) * (ψ (j + 1) - 2 * ψ j + ψ (j - 1))) /
          ((gridSpacing L N ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discreteLaplacian_apply]
    ring
  have h2 :
      ∑ j : ZMod N, starRingEnd ℂ (ψ j) * (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) =
        ∑ j : ZMod N, starRingEnd ℂ (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) * ψ j := by
    have hshift1 :
        ∑ j : ZMod N, starRingEnd ℂ (ψ j) * ψ (j + 1) =
          ∑ j : ZMod N, starRingEnd ℂ (ψ (j - 1)) * ψ j :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
        (fun j ↦ starRingEnd ℂ (ψ j) * ψ (j + 1))
        (fun j ↦ starRingEnd ℂ (ψ (j - 1)) * ψ j)
        (fun j ↦ by dsimp; rw [add_sub_cancel_right])
    have hshift2 :
        ∑ j : ZMod N, starRingEnd ℂ (ψ j) * ψ (j - 1) =
          ∑ j : ZMod N, starRingEnd ℂ (ψ (j + 1)) * ψ j :=
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod N))
        (fun j ↦ starRingEnd ℂ (ψ j) * ψ (j - 1))
        (fun j ↦ starRingEnd ℂ (ψ (j + 1)) * ψ j)
        (fun j ↦ by simp only [Equiv.subRight_apply, sub_add_cancel])
    have hexpL :
        ∀ j : ZMod N,
          starRingEnd ℂ (ψ j) * (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) =
            starRingEnd ℂ (ψ j) * ψ (j + 1) - 2 * (starRingEnd ℂ (ψ j) * ψ j) +
              starRingEnd ℂ (ψ j) * ψ (j - 1) := fun j ↦ by ring
    have hexpR :
        ∀ j : ZMod N,
          starRingEnd ℂ (ψ (j + 1) - 2 * ψ j + ψ (j - 1)) * ψ j =
            starRingEnd ℂ (ψ (j + 1)) * ψ j - 2 * (starRingEnd ℂ (ψ j) * ψ j) +
              starRingEnd ℂ (ψ (j - 1)) * ψ j := fun j ↦ by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    simp_rw [hexpL, hexpR, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift1, hshift2]
    ring
  rw [h1, h2, ← neg_eq_iff_eq_neg.mpr (sum_conj_sub_mul_sub N ψ ψ), neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (normSq_div_ofReal_eq (ψ (j + 1) - ψ j) (gridSpacing L N)).symm

/-- Discrete Rayleigh quotient identity for `discreteNLSEHamiltonian` via summation by parts. -/
theorem re_sum_conj_mul_discreteNLSEHamiltonian (L : ℝ) (N : ℕ) [NeZero N] (g : ℝ)
    (ψ : ZMod N → ℂ) :
    gridSpacing L N *
        (∑ j : ZMod N, starRingEnd ℂ (ψ j) * discreteNLSEHamiltonian L N g ψ j).re =
      (gridSpacing L N / 2) *
          ∑ j : ZMod N, ‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 +
        g * gridSpacing L N * ∑ j : ZMod N, ‖ψ j‖ ^ 4 := by
  have hsplit :
      ∑ j : ZMod N, starRingEnd ℂ (ψ j) * discreteNLSEHamiltonian L N g ψ j =
        -(1 / 2 : ℂ) * (∑ j : ZMod N, starRingEnd ℂ (ψ j) * discreteLaplacian L N ψ j) +
          (g : ℂ) * ∑ j : ZMod N, ((‖ψ j‖ ^ 4 : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discreteNLSEHamiltonian_apply]
    calc
      starRingEnd ℂ (ψ j) *
          (-(1 / 2 : ℂ) * discreteLaplacian L N ψ j + (g : ℂ) * ((‖ψ j‖ ^ 2 : ℝ) : ℂ) * ψ j)
        = -(1 / 2 : ℂ) * (starRingEnd ℂ (ψ j) * discreteLaplacian L N ψ j) +
            (g : ℂ) * ((‖ψ j‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (ψ j) * ψ j) := by ring
      _ = -(1 / 2 : ℂ) * (starRingEnd ℂ (ψ j) * discreteLaplacian L N ψ j) +
            (g : ℂ) * ((‖ψ j‖ ^ 4 : ℝ) : ℂ) := by
          rw [conj_mul_self_eq_normSq]
          push_cast
          ring
  rw [hsplit, sum_conj_mul_discreteLaplacian]
  have hcast :
      -(1 / 2 : ℂ) *
          (-∑ j : ZMod N, ((‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 : ℝ) : ℂ)) +
        (g : ℂ) * ∑ j : ZMod N, ((‖ψ j‖ ^ 4 : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * ∑ j : ZMod N, ‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 +
        g * ∑ j : ZMod N, ‖ψ j‖ ^ 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  ring

/-- Nonnegativity of the discrete Hamiltonian quadratic form when `0 ≤ L` and `0 ≤ g`. -/
theorem re_sum_conj_mul_discreteNLSEHamiltonian_nonneg {L g : ℝ} (hL : 0 ≤ L) (hg : 0 ≤ g)
    (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) :
    0 ≤ gridSpacing L N *
      (∑ j : ZMod N, starRingEnd ℂ (ψ j) * discreteNLSEHamiltonian L N g ψ j).re := by
  rw [re_sum_conj_mul_discreteNLSEHamiltonian]
  have hdx := gridSpacing_nonneg hL N
  have hkin : 0 ≤ ∑ j : ZMod N, ‖(ψ (j + 1) - ψ j) / (gridSpacing L N : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpot : 0 ≤ ∑ j : ZMod N, ‖ψ j‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  exact add_nonneg (mul_nonneg (by positivity) hkin) (mul_nonneg (mul_nonneg hg hdx) hpot)

end DiscreteSummationByParts

/-! ### 3. Semi-Discrete Flow, $U(1)$-Gauge Equivalence & Real-Feedback Repair -/

section SemiDiscreteFlow

private theorem hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re ^ 2 + (f s).im ^ 2 := by
    ext s
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hsq]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  simp [Complex.mul_re]
  ring

private theorem hasDerivAt_discreteL2NormSq (L : ℝ) (N : ℕ) [NeZero N]
    {ψ : ℝ → ZMod N → ℂ} {W : ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j, HasDerivAt (fun s ↦ ψ s j) (W j) τ) :
    HasDerivAt (fun s ↦ discreteL2NormSq L N (ψ s))
      (2 * gridSpacing L N * (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * W j).re) τ := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ j : ZMod N, ‖ψ s j‖ ^ 2)
        (∑ j : ZMod N, 2 * (starRingEnd ℂ (ψ τ j) * W j).re) τ :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_normSq_complex (hψ j)
  refine (hsum.const_mul (gridSpacing L N)).congr_deriv ?_
  rw [← Finset.mul_sum, ← Complex.re_sum]
  ring

/-- Time derivative of `discreteL2NormSq` along the semi-discrete feedback ITE ODE: the
imaginary phase feedback `+ i μ(τ) ψ` drops out identically. -/
theorem hasDerivAt_discreteL2NormSq_of_semiDiscreteFeedback (L : ℝ) (N : ℕ) [NeZero N]
    (g : ℝ) {μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j, HasDerivAt (fun s ↦ ψ s j) (discreteFeedbackRHS L N g (μ τ) (ψ τ) j) τ) :
    HasDerivAt (fun s ↦ discreteL2NormSq L N (ψ s))
      (-2 * gridSpacing L N *
        (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re) τ := by
  refine (hasDerivAt_discreteL2NormSq L N hψ).congr_deriv ?_
  have hsum :
      (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteFeedbackRHS L N g (μ τ) (ψ τ) j).re =
        -(∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re := by
    have hterm :
        ∀ j : ZMod N,
          starRingEnd ℂ (ψ τ j) * discreteFeedbackRHS L N g (μ τ) (ψ τ) j =
            -(starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j) +
              Complex.I * ((μ τ * ‖ψ τ j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
      rw [discreteFeedbackRHS_apply]
      calc
        starRingEnd ℂ (ψ τ j) *
            (-discreteNLSEHamiltonian L N g (ψ τ) j + Complex.I * (μ τ : ℂ) * ψ τ j)
          = -(starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j) +
              Complex.I * (μ τ : ℂ) * (starRingEnd ℂ (ψ τ j) * ψ τ j) := by ring
        _ = -(starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j) +
              Complex.I * ((μ τ * ‖ψ τ j‖ ^ 2 : ℝ) : ℂ) := by
            rw [conj_mul_self_eq_normSq]
            push_cast
            ring
    simp_rw [hterm, Complex.re_sum, Complex.add_re, Complex.neg_re, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, add_zero, Finset.sum_neg_distrib]
  rw [hsum]
  ring

/-- Nonpositivity of `deriv (fun s ↦ discreteL2NormSq L N (ψ s)) τ` along the semi-discrete
feedback ITE ODE when `0 ≤ L` and `0 ≤ g`. -/
theorem deriv_discreteL2NormSq_nonpos_of_semiDiscreteFeedback {L g : ℝ} (hL : 0 ≤ L) (hg : 0 ≤ g)
    (N : ℕ) [NeZero N] {μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j, HasDerivAt (fun s ↦ ψ s j) (discreteFeedbackRHS L N g (μ τ) (ψ τ) j) τ) :
    deriv (fun s ↦ discreteL2NormSq L N (ψ s)) τ ≤ 0 := by
  rw [(hasDerivAt_discreteL2NormSq_of_semiDiscreteFeedback L N g hψ).deriv]
  have hnonneg := re_sum_conj_mul_discreteNLSEHamiltonian_nonneg hL hg N (ψ τ)
  linarith

private theorem discreteNLSEHamiltonian_smul_unit (L : ℝ) (N : ℕ) (g : ℝ) {c : ℂ}
    (hc : ‖c‖ = 1) (ψ : ZMod N → ℂ) (j : ZMod N) :
    discreteNLSEHamiltonian L N g (fun k ↦ c * ψ k) j =
      c * discreteNLSEHamiltonian L N g ψ j := by
  have hlap :
      discreteLaplacian L N (fun k ↦ c * ψ k) j = c * discreteLaplacian L N ψ j := by
    simp only [discreteLaplacian_apply]
    ring
  have hnorm : ‖c * ψ j‖ = ‖ψ j‖ := by
    rw [norm_mul, hc, one_mul]
  rw [discreteNLSEHamiltonian_apply, discreteNLSEHamiltonian_apply, hlap, hnorm]
  ring

/-- Semi-discrete `U(1)`-gauge equivalence: if `θ'(τ) = μ(τ)` and `ψ` solves the semi-discrete
feedback ITE ODE, then `φ(τ, j) = exp(-i θ(τ)) ψ(τ, j)` solves the baseline semi-discrete ITE
ODE `∂_τ φ = -H[φ]` and has identical `discreteL2NormSq`. -/
theorem semiDiscrete_gaugeTransform_solves_baseline (L : ℝ) (N : ℕ) [NeZero N] (g : ℝ)
    {θ μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ}
    (hθ : ∀ τ, HasDerivAt θ (μ τ) τ)
    (hψ : ∀ τ j, HasDerivAt (fun s ↦ ψ s j) (discreteFeedbackRHS L N g (μ τ) (ψ τ) j) τ) :
    let φ : ℝ → ZMod N → ℂ := fun τ j ↦ Complex.exp (-Complex.I * (θ τ : ℂ)) * ψ τ j
    (∀ τ j, HasDerivAt (fun s ↦ φ s j) (-discreteNLSEHamiltonian L N g (φ τ) j) τ) ∧
      (∀ τ, discreteL2NormSq L N (φ τ) = discreteL2NormSq L N (ψ τ)) := by
  intro φ
  have hunit : ∀ τ, ‖Complex.exp (-Complex.I * (θ τ : ℂ))‖ = 1 := fun τ ↦ by
    rw [show -Complex.I * (θ τ : ℂ) = ((-θ τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨fun τ j ↦ ?_, fun τ ↦ ?_⟩
  · set c : ℂ := Complex.exp (-Complex.I * (θ τ : ℂ))
    have hθc : HasDerivAt (fun s ↦ -Complex.I * (θ s : ℂ)) (-Complex.I * (μ τ : ℂ)) τ := by
      have h1 : HasDerivAt (fun s ↦ (θ s : ℂ)) (μ τ : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hθ τ)
      simpa using h1.const_mul (-Complex.I)
    have hexp :
        HasDerivAt (fun s ↦ Complex.exp (-Complex.I * (θ s : ℂ)))
          (c * (-Complex.I * (μ τ : ℂ))) τ :=
      hθc.cexp
    refine (hexp.mul (hψ τ j)).congr_deriv ?_
    have hham :
        discreteNLSEHamiltonian L N g (φ τ) j = c * discreteNLSEHamiltonian L N g (ψ τ) j :=
      discreteNLSEHamiltonian_smul_unit L N g (hunit τ) (ψ τ) j
    rw [discreteFeedbackRHS_apply, hham]
    ring
  · simp only [discreteL2NormSq_apply, φ, norm_mul, hunit τ, one_mul]

/-- Time derivative of `discreteL2NormSq` along the repaired semi-discrete real-feedback ODE
`∂_τ ψ = -H[ψ] + μ(τ) ψ`. -/
theorem hasDerivAt_discreteL2NormSq_of_semiDiscreteRealFeedback (L : ℝ) (N : ℕ) [NeZero N]
    (g : ℝ) {μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j,
      HasDerivAt (fun s ↦ ψ s j) (discreteRealFeedbackRHS L N g (μ τ) (ψ τ) j) τ) :
    HasDerivAt (fun s ↦ discreteL2NormSq L N (ψ s))
      (-2 * gridSpacing L N *
        (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re +
        2 * μ τ * discreteL2NormSq L N (ψ τ)) τ := by
  refine (hasDerivAt_discreteL2NormSq L N hψ).congr_deriv ?_
  have hterm :
      ∀ j : ZMod N,
        starRingEnd ℂ (ψ τ j) * discreteRealFeedbackRHS L N g (μ τ) (ψ τ) j =
          -(starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j) +
            ((μ τ * ‖ψ τ j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
    rw [discreteRealFeedbackRHS_apply]
    calc
      starRingEnd ℂ (ψ τ j) *
          (-discreteNLSEHamiltonian L N g (ψ τ) j + (μ τ : ℂ) * ψ τ j)
        = -(starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j) +
            (μ τ : ℂ) * (starRingEnd ℂ (ψ τ j) * ψ τ j) := by ring
      _ = -(starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j) +
            ((μ τ * ‖ψ τ j‖ ^ 2 : ℝ) : ℂ) := by
          rw [conj_mul_self_eq_normSq]
          push_cast
          ring
  simp_rw [hterm, Complex.re_sum, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, discreteL2NormSq_apply]
  ring

/-- Exact semi-discrete `L²` norm conservation under `discreteRealFeedbackRHS` when `μ(τ)` is
chosen as the discrete Lagrange multiplier. -/
theorem discreteL2NormSq_eq_const_of_semiDiscreteLagrange (L : ℝ) (N : ℕ) [NeZero N]
    (g : ℝ) {μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ}
    (hψ : ∀ τ j,
      HasDerivAt (fun s ↦ ψ s j) (discreteRealFeedbackRHS L N g (μ τ) (ψ τ) j) τ)
    {T : ℝ} (hT : 0 ≤ T)
    (hne : ∀ τ ∈ Set.Icc 0 T, discreteL2NormSq L N (ψ τ) ≠ 0)
    (hμ : ∀ τ ∈ Set.Icc 0 T,
      μ τ = gridSpacing L N *
        (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re /
        discreteL2NormSq L N (ψ τ)) :
    discreteL2NormSq L N (ψ T) = discreteL2NormSq L N (ψ 0) := by
  set normFn : ℝ → ℝ := fun s ↦ discreteL2NormSq L N (ψ s)
  have hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt normFn 0 τ := by
    intro τ hτ
    refine (hasDerivAt_discreteL2NormSq_of_semiDiscreteRealFeedback L N g (hψ τ)).congr_deriv ?_
    rw [hμ τ hτ, mul_div_assoc', div_mul_cancel₀ _ (hne τ hτ)]
    ring
  have hcont : Continuous normFn :=
    continuous_iff_continuousAt.2 fun τ ↦
      (hasDerivAt_discreteL2NormSq_of_semiDiscreteRealFeedback L N g (hψ τ)).continuousAt
  have hanti1 : AntitoneOn normFn (Set.Icc (0 : ℝ) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hcont.continuousOn
      (fun τ hτ ↦ (hderiv τ (Set.Ioo_subset_Icc_self
        (interior_Icc (a := (0 : ℝ)) (b := T) ▸ hτ))).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hanti2 : AntitoneOn (fun s ↦ -normFn s) (Set.Icc (0 : ℝ) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hcont.neg.continuousOn
      (fun τ hτ ↦ (hderiv τ (Set.Ioo_subset_Icc_self
        (interior_Icc (a := (0 : ℝ)) (b := T) ▸ hτ))).neg.hasDerivWithinAt)
      (fun _ _ ↦ by norm_num)
  exact le_antisymm (hanti1 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
    (neg_le_neg_iff.mp (hanti2 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT))

private theorem hasDerivAt_discreteNLSEEnergy (L : ℝ) (N : ℕ) [NeZero N] (g : ℝ)
    {ψ : ℝ → ZMod N → ℂ} {W : ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j, HasDerivAt (fun s ↦ ψ s j) (W j) τ) :
    HasDerivAt (fun s ↦ discreteNLSEEnergy L N g (ψ s))
      (2 * gridSpacing L N *
        (∑ j : ZMod N, starRingEnd ℂ (discreteNLSEHamiltonian L N g (ψ τ) j) * W j).re) τ := by
  have hdiffDeriv :
      ∀ j : ZMod N,
        HasDerivAt (fun s ↦ ‖(ψ s (j + 1) - ψ s j) / (gridSpacing L N : ℂ)‖ ^ 2)
          (2 * (starRingEnd ℂ ((ψ τ (j + 1) - ψ τ j) / (gridSpacing L N : ℂ)) *
            ((W (j + 1) - W j) / (gridSpacing L N : ℂ))).re) τ := fun j ↦
    hasDerivAt_normSq_complex (((hψ (j + 1)).sub (hψ j)).div_const (gridSpacing L N : ℂ))
  have hkinDeriv :
      HasDerivAt
        (fun s ↦ (gridSpacing L N / 2) *
          ∑ j : ZMod N, ‖(ψ s (j + 1) - ψ s j) / (gridSpacing L N : ℂ)‖ ^ 2)
        ((gridSpacing L N / 2) * ∑ j : ZMod N,
          2 * (starRingEnd ℂ ((ψ τ (j + 1) - ψ τ j) / (gridSpacing L N : ℂ)) *
            ((W (j + 1) - W j) / (gridSpacing L N : ℂ))).re) τ :=
    (HasDerivAt.fun_sum fun j _ ↦ hdiffDeriv j).const_mul (gridSpacing L N / 2)
  have hpow4Deriv :
      ∀ j : ZMod N,
        HasDerivAt (fun s ↦ ‖ψ s j‖ ^ 4)
          (4 * (((‖ψ τ j‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ j) * W j).re) τ := by
    intro j
    have h4 : (fun s ↦ ‖ψ s j‖ ^ 4) = fun s ↦ (‖ψ s j‖ ^ 2) ^ 2 := by
      ext s
      ring
    rw [h4]
    refine ((hasDerivAt_normSq_complex (hψ j)).pow 2).congr_deriv ?_
    rw [mul_assoc ((‖ψ τ j‖ ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hpotDeriv :
      HasDerivAt (fun s ↦ (g * gridSpacing L N / 2) * ∑ j : ZMod N, ‖ψ s j‖ ^ 4)
        ((g * gridSpacing L N / 2) * ∑ j : ZMod N,
          4 * (((‖ψ τ j‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ j) * W j).re) τ :=
    (HasDerivAt.fun_sum fun j _ ↦ hpow4Deriv j).const_mul (g * gridSpacing L N / 2)
  refine (hkinDeriv.add hpotDeriv).congr_deriv ?_
  have hkinSum :
      (∑ j : ZMod N,
        starRingEnd ℂ ((ψ τ (j + 1) - ψ τ j) / (gridSpacing L N : ℂ)) *
          ((W (j + 1) - W j) / (gridSpacing L N : ℂ))) =
        -∑ j : ZMod N, starRingEnd ℂ (discreteLaplacian L N (ψ τ) j) * W j := by
    have hterm :
        ∀ j : ZMod N,
          starRingEnd ℂ ((ψ τ (j + 1) - ψ τ j) / (gridSpacing L N : ℂ)) *
            ((W (j + 1) - W j) / (gridSpacing L N : ℂ)) =
            (starRingEnd ℂ (ψ τ (j + 1) - ψ τ j) * (W (j + 1) - W j)) /
              ((gridSpacing L N ^ 2 : ℝ) : ℂ) := fun j ↦ by
      simp only [map_div₀, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hterm, ← Finset.sum_div, sum_conj_sub_mul_sub, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discreteLaplacian_apply, map_div₀, Complex.conj_ofReal]
    ring
  have hkinRe :
      (∑ j : ZMod N,
        (starRingEnd ℂ ((ψ τ (j + 1) - ψ τ j) / (gridSpacing L N : ℂ)) *
          ((W (j + 1) - W j) / (gridSpacing L N : ℂ))).re) =
        -(∑ j : ZMod N, starRingEnd ℂ (discreteLaplacian L N (ψ τ) j) * W j).re := by
    rw [← Complex.re_sum, hkinSum, Complex.neg_re]
  have hhamSum :
      (∑ j : ZMod N, starRingEnd ℂ (discreteNLSEHamiltonian L N g (ψ τ) j) * W j).re =
        -(1 / 2 : ℝ) *
            (∑ j : ZMod N, starRingEnd ℂ (discreteLaplacian L N (ψ τ) j) * W j).re +
          g * (∑ j : ZMod N,
            (((‖ψ τ j‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ j) * W j).re) := by
    have hterm :
        ∀ j : ZMod N,
          starRingEnd ℂ (discreteNLSEHamiltonian L N g (ψ τ) j) * W j =
            -(1 / 2 : ℂ) * (starRingEnd ℂ (discreteLaplacian L N (ψ τ) j) * W j) +
              (g : ℂ) * (((‖ψ τ j‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ τ j) * W j) := fun j ↦ by
      rw [discreteNLSEHamiltonian_apply]
      simp only [map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
      ring
    simp_rw [hterm, Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul,
      show (-(1 / 2 : ℂ)) = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  simp_rw [← Finset.mul_sum]
  rw [hkinRe, hhamSum]
  ring

/-- Time derivative of `discreteNLSEEnergy` along the repaired semi-discrete real-feedback ODE
`∂_τ ψ = -H[ψ] + μ(τ) ψ`. -/
theorem hasDerivAt_discreteNLSEEnergy_of_semiDiscreteRealFeedback (L : ℝ) (N : ℕ) [NeZero N]
    (g : ℝ) {μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j,
      HasDerivAt (fun s ↦ ψ s j) (discreteRealFeedbackRHS L N g (μ τ) (ψ τ) j) τ) :
    HasDerivAt (fun s ↦ discreteNLSEEnergy L N g (ψ s))
      (-2 * gridSpacing L N *
        (∑ j : ZMod N, ‖discreteNLSEHamiltonian L N g (ψ τ) j - (μ τ : ℂ) * ψ τ j‖ ^ 2) -
        2 * μ τ * gridSpacing L N *
          (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re +
        2 * μ τ ^ 2 * discreteL2NormSq L N (ψ τ)) τ := by
  refine (hasDerivAt_discreteNLSEEnergy L N g hψ).congr_deriv ?_
  have hpt :
      ∀ j : ZMod N,
        (starRingEnd ℂ (discreteNLSEHamiltonian L N g (ψ τ) j) *
          discreteRealFeedbackRHS L N g (μ τ) (ψ τ) j).re =
          -‖discreteNLSEHamiltonian L N g (ψ τ) j - (μ τ : ℂ) * ψ τ j‖ ^ 2 -
            μ τ * (starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re +
            μ τ ^ 2 * ‖ψ τ j‖ ^ 2 := by
    intro j
    set H := discreteNLSEHamiltonian L N g (ψ τ) j
    set z := ψ τ j
    set m := μ τ
    have hreSymm : (starRingEnd ℂ H * z).re = (starRingEnd ℂ z * H).re := by
      simp [Complex.mul_re]
      ring
    have h1 :
        starRingEnd ℂ H * discreteRealFeedbackRHS L N g m (ψ τ) j =
          -((‖H‖ ^ 2 : ℝ) : ℂ) + (m : ℂ) * (starRingEnd ℂ H * z) := by
      rw [discreteRealFeedbackRHS_apply]
      calc
        starRingEnd ℂ H * (-H + (m : ℂ) * z)
          = -(starRingEnd ℂ H * H) + (m : ℂ) * (starRingEnd ℂ H * z) := by ring
        _ = -((‖H‖ ^ 2 : ℝ) : ℂ) + (m : ℂ) * (starRingEnd ℂ H * z) := by
            rw [conj_mul_self_eq_normSq]
    have h2 :
        ((‖H - (m : ℂ) * z‖ ^ 2 : ℝ) : ℂ) =
          ((‖H‖ ^ 2 : ℝ) : ℂ) - (m : ℂ) * (starRingEnd ℂ H * z) -
            (m : ℂ) * (starRingEnd ℂ z * H) + ((m ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← conj_mul_self_eq_normSq]
      simp only [map_sub, map_mul, Complex.conj_ofReal]
      calc
        (starRingEnd ℂ H - (m : ℂ) * starRingEnd ℂ z) * (H - (m : ℂ) * z)
          = starRingEnd ℂ H * H - (m : ℂ) * (starRingEnd ℂ H * z) -
              (m : ℂ) * (starRingEnd ℂ z * H) +
              (m : ℂ) * (m : ℂ) * (starRingEnd ℂ z * z) := by ring
        _ = ((‖H‖ ^ 2 : ℝ) : ℂ) - (m : ℂ) * (starRingEnd ℂ H * z) -
              (m : ℂ) * (starRingEnd ℂ z * H) + ((m ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [conj_mul_self_eq_normSq H, conj_mul_self_eq_normSq z]
            push_cast
            ring
    have h1re :
        (starRingEnd ℂ H * discreteRealFeedbackRHS L N g m (ψ τ) j).re =
          -‖H‖ ^ 2 + m * (starRingEnd ℂ z * H).re := by
      rw [h1, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul, hreSymm]
    have h2re :
        ‖H - (m : ℂ) * z‖ ^ 2 =
          ‖H‖ ^ 2 - 2 * m * (starRingEnd ℂ z * H).re + m ^ 2 * ‖z‖ ^ 2 := by
      have hre := congrArg Complex.re h2
      simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
        hreSymm] at hre
      linarith
    linarith
  rw [Complex.re_sum]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Complex.re_sum, discreteL2NormSq_apply]
  ring

/-- Nonpositivity of the semi-discrete energy derivative under `discreteRealFeedbackRHS` when
`μ(τ)` is the discrete Lagrange multiplier. -/
theorem deriv_discreteNLSEEnergy_nonpos_of_semiDiscreteLagrange (L : ℝ) (N : ℕ) [NeZero N]
    (g : ℝ) (hL : 0 ≤ L) {μ : ℝ → ℝ} {ψ : ℝ → ZMod N → ℂ} {τ : ℝ}
    (hψ : ∀ j,
      HasDerivAt (fun s ↦ ψ s j) (discreteRealFeedbackRHS L N g (μ τ) (ψ τ) j) τ)
    (hne : discreteL2NormSq L N (ψ τ) ≠ 0)
    (hμ : μ τ = gridSpacing L N *
      (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re /
      discreteL2NormSq L N (ψ τ)) :
    deriv (fun s ↦ discreteNLSEEnergy L N g (ψ s)) τ ≤ 0 := by
  rw [(hasDerivAt_discreteNLSEEnergy_of_semiDiscreteRealFeedback L N g hψ).deriv]
  set A : ℝ := gridSpacing L N *
    (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re
  set Nsq : ℝ := discreteL2NormSq L N (ψ τ)
  have hcancel : -(2 * (A / Nsq) * A) + 2 * (A / Nsq) ^ 2 * Nsq = 0 := by
    field_simp [hne]
    ring
  have hdx := gridSpacing_nonneg hL N
  have hsum :
      0 ≤ ∑ j : ZMod N, ‖discreteNLSEHamiltonian L N g (ψ τ) j - (μ τ : ℂ) * ψ τ j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnonneg :
      0 ≤ 2 * gridSpacing L N *
        ∑ j : ZMod N, ‖discreteNLSEHamiltonian L N g (ψ τ) j - (μ τ : ℂ) * ψ τ j‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hdx) hsum
  have hrew :
      -2 * gridSpacing L N *
        (∑ j : ZMod N, ‖discreteNLSEHamiltonian L N g (ψ τ) j - (μ τ : ℂ) * ψ τ j‖ ^ 2) -
        2 * μ τ * gridSpacing L N *
          (∑ j : ZMod N, starRingEnd ℂ (ψ τ j) * discreteNLSEHamiltonian L N g (ψ τ) j).re +
        2 * μ τ ^ 2 * discreteL2NormSq L N (ψ τ) =
        -(2 * gridSpacing L N *
          ∑ j : ZMod N, ‖discreteNLSEHamiltonian L N g (ψ τ) j - (μ τ : ℂ) * ψ τ j‖ ^ 2) +
          (-(2 * (A / Nsq) * A) + 2 * (A / Nsq) ^ 2 * Nsq) := by
    dsimp only [A, Nsq]
    rw [hμ]
    ring
  rw [hrew, hcancel, add_zero]
  linarith

end SemiDiscreteFlow

/-! ### 4. Classical RK4 Time Integration & Adaptive `μ_n` Controller -/

section DiscreteRK4

/-- One classical RK4 time step of size `Δτ` for the semi-discrete feedback ITE system
`∂_τ ψ = -H[ψ] + i μ ψ`. -/
noncomputable def discreteRK4Step (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    ZMod N → ℂ :=
  rk4Step (fun _ ↦ discreteFeedbackRHS L N g μ) dt 0 ψ

/-- Definitional unfolding of `discreteRK4Step`. -/
theorem discreteRK4Step_def (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    discreteRK4Step L N g μ dt ψ =
      rk4Step (fun _ ↦ discreteFeedbackRHS L N g μ) dt 0 ψ :=
  rfl

/-- Evaluation of `discreteRK4Step`. -/
@[simp, grind =]
theorem discreteRK4Step_apply (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    discreteRK4Step L N g μ dt ψ =
      rk4Step (fun _ ↦ discreteFeedbackRHS L N g μ) dt 0 ψ :=
  rfl

/-- One classical RK4 time step of size `Δτ` for the repaired semi-discrete real-feedback ITE
system `∂_τ ψ = -H[ψ] + μ ψ`. -/
noncomputable def discreteRealRK4Step (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    ZMod N → ℂ :=
  rk4Step (fun _ ↦ discreteRealFeedbackRHS L N g μ) dt 0 ψ

/-- Definitional unfolding of `discreteRealRK4Step`. -/
theorem discreteRealRK4Step_def (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    discreteRealRK4Step L N g μ dt ψ =
      rk4Step (fun _ ↦ discreteRealFeedbackRHS L N g μ) dt 0 ψ :=
  rfl

/-- Evaluation of `discreteRealRK4Step`. -/
@[simp, grind =]
theorem discreteRealRK4Step_apply (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    discreteRealRK4Step L N g μ dt ψ =
      rk4Step (fun _ ↦ discreteRealFeedbackRHS L N g μ) dt 0 ψ :=
  rfl

/-- Outer-level adaptive feedback controller `μ_n = α (‖ψ_n‖² - ‖ψ_{n-1}‖²) / Δτ`. -/
noncomputable def discreteAdaptiveMu (L : ℝ) (N : ℕ) [NeZero N] (α dt : ℝ)
    (ψPrev ψCurr : ZMod N → ℂ) : ℝ :=
  α * ((discreteL2NormSq L N ψCurr - discreteL2NormSq L N ψPrev) / dt)

/-- Definitional unfolding of `discreteAdaptiveMu`. -/
theorem discreteAdaptiveMu_def (L : ℝ) (N : ℕ) [NeZero N] (α dt : ℝ)
    (ψPrev ψCurr : ZMod N → ℂ) :
    discreteAdaptiveMu L N α dt ψPrev ψCurr =
      α * ((discreteL2NormSq L N ψCurr - discreteL2NormSq L N ψPrev) / dt) :=
  rfl

/-- Evaluation of `discreteAdaptiveMu`. -/
@[simp, grind =]
theorem discreteAdaptiveMu_apply (L : ℝ) (N : ℕ) [NeZero N] (α dt : ℝ)
    (ψPrev ψCurr : ZMod N → ℂ) :
    discreteAdaptiveMu L N α dt ψPrev ψCurr =
      α * ((discreteL2NormSq L N ψCurr - discreteL2NormSq L N ψPrev) / dt) :=
  rfl

/-- One coupled two-level step `(ψ_{n-1}, ψ_n) ↦ (ψ_n, ψ_{n+1})` of the adaptive RK4 feedback
solver. -/
noncomputable def discreteAdaptiveStepPair (L : ℝ) (N : ℕ) [NeZero N] (g α dt : ℝ)
    (state : (ZMod N → ℂ) × (ZMod N → ℂ)) : (ZMod N → ℂ) × (ZMod N → ℂ) :=
  (state.2, discreteRK4Step L N g (discreteAdaptiveMu L N α dt state.1 state.2) dt state.2)

/-- Definitional unfolding of `discreteAdaptiveStepPair`. -/
theorem discreteAdaptiveStepPair_def (L : ℝ) (N : ℕ) [NeZero N] (g α dt : ℝ)
    (state : (ZMod N → ℂ) × (ZMod N → ℂ)) :
    discreteAdaptiveStepPair L N g α dt state =
      (state.2, discreteRK4Step L N g (discreteAdaptiveMu L N α dt state.1 state.2) dt state.2) :=
  rfl

/-- Evaluation of `discreteAdaptiveStepPair`. -/
@[simp, grind =]
theorem discreteAdaptiveStepPair_apply (L : ℝ) (N : ℕ) [NeZero N] (g α dt : ℝ)
    (state : (ZMod N → ℂ) × (ZMod N → ℂ)) :
    discreteAdaptiveStepPair L N g α dt state =
      (state.2, discreteRK4Step L N g (discreteAdaptiveMu L N α dt state.1 state.2) dt state.2) :=
  rfl

/-- Explicit four-stage expansion of `discreteRK4Step`. -/
theorem discreteRK4Step_eq_stages (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) :
    let f := discreteFeedbackRHS L N g μ
    let k₁ := f ψ
    let k₂ := f (ψ + (dt / 2 : ℝ) • k₁)
    let k₃ := f (ψ + (dt / 2 : ℝ) • k₂)
    let k₄ := f (ψ + dt • k₃)
    discreteRK4Step L N g μ dt ψ =
      ψ + (dt / 6 : ℝ) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  rw [discreteRK4Step_apply, rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]

private theorem discreteFeedbackRHS_smul_unit (L : ℝ) (N : ℕ) (g μ : ℝ) {u : ℂ}
    (hu : ‖u‖ = 1) (ψ : ZMod N → ℂ) :
    discreteFeedbackRHS L N g μ (fun j ↦ u * ψ j) =
      fun j ↦ u * discreteFeedbackRHS L N g μ ψ j := by
  ext j
  rw [discreteFeedbackRHS_apply, discreteFeedbackRHS_apply,
    discreteNLSEHamiltonian_smul_unit L N g hu ψ j]
  ring

private theorem smul_real_fun_mul (N : ℕ) (r : ℝ) (u : ℂ) (φ : ZMod N → ℂ) :
    (r : ℝ) • (fun j ↦ u * φ j) = fun j ↦ u * ((r : ℝ) • φ) j := by
  ext j
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

/-- Global `U(1)`-phase equivariance of `discreteRK4Step`: multiplying the input state by a
constant unit-modulus phase `exp(i θ)` multiplies the RK4 output by `exp(i θ)`. -/
theorem discreteRK4Step_smul_cexp (L : ℝ) (N : ℕ) (g μ dt θ : ℝ) (ψ : ZMod N → ℂ) :
    discreteRK4Step L N g μ dt (fun j ↦ Complex.exp (Complex.I * (θ : ℂ)) * ψ j) =
      fun j ↦ Complex.exp (Complex.I * (θ : ℂ)) * discreteRK4Step L N g μ dt ψ j := by
  set u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hrhs := discreteFeedbackRHS_smul_unit L N g μ hu
  have hadd : ∀ φ₁ φ₂ : ZMod N → ℂ,
      (fun j ↦ u * φ₁ j) + (fun j ↦ u * φ₂ j) = fun j ↦ u * (φ₁ + φ₂) j := fun _ _ ↦ by
    ext j
    simp only [Pi.add_apply]
    ring
  rw [discreteRK4Step_eq_stages, discreteRK4Step_eq_stages]
  rw [hrhs ψ, smul_real_fun_mul N (dt / 2) u, hadd, hrhs, smul_real_fun_mul N (dt / 2) u,
    hadd, hrhs, smul_real_fun_mul N dt u, hadd, hrhs, smul_real_fun_mul N 2 u,
    smul_real_fun_mul N 2 u, hadd, hadd, hadd, smul_real_fun_mul N (dt / 6) u, hadd]

private theorem star_discreteFeedbackRHS (L : ℝ) (N : ℕ) (g μ : ℝ) (ψ : ZMod N → ℂ) :
    (fun j ↦ star (discreteFeedbackRHS L N g μ ψ j)) =
      discreteFeedbackRHS L N g (-μ) (fun k ↦ star (ψ k)) := by
  ext j
  simp only [discreteFeedbackRHS_apply, discreteNLSEHamiltonian_apply, discreteLaplacian_apply,
    Complex.star_def, map_add, map_sub, map_mul, map_div₀, map_neg, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.norm_conj]
  push_cast
  ring

private theorem star_smul_real (N : ℕ) (r : ℝ) (φ : ZMod N → ℂ) :
    (fun j ↦ star (((r : ℝ) • φ) j)) = (r : ℝ) • (fun j ↦ star (φ j)) := by
  ext j
  simp only [Pi.smul_apply, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Complex conjugation symmetry of `discreteRK4Step`: conjugating the input state and negating
`μ` conjugates the RK4 step output. -/
theorem star_discreteRK4Step (L : ℝ) (N : ℕ) (g μ dt : ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    star (discreteRK4Step L N g μ dt ψ j) =
      discreteRK4Step L N g (-μ) dt (fun k ↦ star (ψ k)) j := by
  have hadd : ∀ φ₁ φ₂ : ZMod N → ℂ,
      (fun k ↦ star ((φ₁ + φ₂) k)) = (fun k ↦ star (φ₁ k)) + (fun k ↦ star (φ₂ k)) :=
    fun _ _ ↦ by ext k; simp
  have hfun :
      (fun k ↦ star (discreteRK4Step L N g μ dt ψ k)) =
        discreteRK4Step L N g (-μ) dt (fun k ↦ star (ψ k)) := by
    rw [discreteRK4Step_eq_stages, discreteRK4Step_eq_stages]
    simp only [hadd, star_smul_real, star_discreteFeedbackRHS]
  exact congrFun hfun j

/-- Invariance of the post-step `L²` norm under `μ ↦ -μ` for real-valued grid states
(`∀ j, (ψ j).im = 0`), such as the discretized bright soliton initial condition. -/
theorem discreteL2NormSq_discreteRK4Step_neg_mu_of_real (L : ℝ) (N : ℕ) [NeZero N]
    (g μ dt : ℝ) (ψ : ZMod N → ℂ) (hreal : ∀ j, (ψ j).im = 0) :
    discreteL2NormSq L N (discreteRK4Step L N g (-μ) dt ψ) =
      discreteL2NormSq L N (discreteRK4Step L N g μ dt ψ) := by
  have hstar_id : (fun k ↦ star (ψ k)) = ψ := by
    ext k
    exact Complex.ext (by simp) (by simp [hreal k])
  simp only [discreteL2NormSq_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconj := star_discreteRK4Step L N g μ dt ψ j
  rw [hstar_id] at hconj
  rw [← hconj, norm_star]

/-- Complex fourth-order Runge–Kutta stability polynomial
`R_4(z) = 1 + z + z² / 2 + z³ / 6 + z⁴ / 24`. -/
noncomputable def rk4StabilityPolyComplex (z : ℂ) : ℂ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24

/-- Definitional unfolding of `rk4StabilityPolyComplex`. -/
theorem rk4StabilityPolyComplex_def (z : ℂ) :
    rk4StabilityPolyComplex z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 :=
  rfl

/-- Evaluation of `rk4StabilityPolyComplex`. -/
@[simp, grind =]
theorem rk4StabilityPolyComplex_apply (z : ℂ) :
    rk4StabilityPolyComplex z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 :=
  rfl

/-- Restriction of `rk4StabilityPolyComplex` to real arguments agrees with `rk4StabilityPoly`. -/
theorem rk4StabilityPolyComplex_ofReal (x : ℝ) :
    rk4StabilityPolyComplex (x : ℂ) = (rk4StabilityPoly x : ℂ) := by
  rw [rk4StabilityPolyComplex_apply, rk4StabilityPoly_apply]
  push_cast
  ring

/-- Exact squared modulus of the complex RK4 stability polynomial on the imaginary axis:
`‖R_4(i y)‖² = 1 - y⁶ (8 - y²) / 576`. -/
theorem norm_sq_rk4StabilityPolyComplex_I_mul (y : ℝ) :
    ‖rk4StabilityPolyComplex (Complex.I * (y : ℂ))‖ ^ 2 =
      1 - y ^ 6 * (8 - y ^ 2) / 576 := by
  rw [rk4StabilityPolyComplex_apply, Complex.sq_norm, Complex.normSq_apply]
  have hpow2 : (Complex.I * (y : ℂ)) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by
    calc
      (Complex.I * (y : ℂ)) ^ 2 = Complex.I ^ 2 * (y : ℂ) ^ 2 := by ring
      _ = -1 * (y : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = ((-y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hpow3 : (Complex.I * (y : ℂ)) ^ 3 = Complex.I * ((-y ^ 3 : ℝ) : ℂ) := by
    calc
      (Complex.I * (y : ℂ)) ^ 3 = (Complex.I * (y : ℂ)) ^ 2 * (Complex.I * (y : ℂ)) := by ring
      _ = ((-y ^ 2 : ℝ) : ℂ) * (Complex.I * (y : ℂ)) := by rw [hpow2]
      _ = Complex.I * ((-y ^ 3 : ℝ) : ℂ) := by push_cast; ring
  have hpow4 : (Complex.I * (y : ℂ)) ^ 4 = ((y ^ 4 : ℝ) : ℂ) := by
    calc
      (Complex.I * (y : ℂ)) ^ 4 = ((Complex.I * (y : ℂ)) ^ 2) ^ 2 := by ring
      _ = ((-y ^ 2 : ℝ) : ℂ) ^ 2 := by rw [hpow2]
      _ = ((y ^ 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hpow2, hpow3, hpow4]
  have hre :
      (1 + Complex.I * (y : ℂ) + ((-y ^ 2 : ℝ) : ℂ) / 2 +
        Complex.I * ((-y ^ 3 : ℝ) : ℂ) / 6 + ((y ^ 4 : ℝ) : ℂ) / 24).re =
        1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re]
    ring
  have him :
      (1 + Complex.I * (y : ℂ) + ((-y ^ 2 : ℝ) : ℂ) / 2 +
        Complex.I * ((-y ^ 3 : ℝ) : ℂ) / 6 + ((y ^ 4 : ℝ) : ℂ) / 24).im =
        y - y ^ 3 / 6 := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im]
    ring
  rw [hre, him]
  ring

private noncomputable def linearScalarEnd (L : ℝ) (N : ℕ) (a : ℂ) :
    Module.End ℝ (ZMod N → ℂ) where
  toFun ψ j := -discreteNLSEHamiltonian L N 0 ψ j + a * ψ j
  map_add' ψ₁ ψ₂ := by
    ext j
    simp only [discreteNLSEHamiltonian_apply, discreteLaplacian_apply, Pi.add_apply,
      Complex.ofReal_zero, zero_mul, add_zero]
    ring
  map_smul' r ψ := by
    ext j
    simp only [discreteNLSEHamiltonian_apply, discreteLaplacian_apply, Pi.smul_apply,
      Complex.real_smul, RingHom.id_apply, Complex.ofReal_zero, zero_mul, add_zero]
    ring

private theorem linearScalarEnd_pow_const (L : ℝ) (N : ℕ) (a c : ℂ) (k : ℕ) :
    (linearScalarEnd L N a ^ k) (fun _ ↦ c) = fun _ ↦ a ^ k * c := by
  induction k with
  | zero =>
    ext j
    simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext j
    change -discreteNLSEHamiltonian L N 0 (fun _ ↦ a ^ n * c) j + a * (a ^ n * c) = _
    simp only [discreteNLSEHamiltonian_apply, discreteLaplacian_apply, Complex.ofReal_zero,
      zero_mul, add_zero]
    ring

private theorem rk4Step_linearScalarEnd_const (L : ℝ) (N : ℕ) (dt : ℝ) (b c : ℂ)
    (j : ZMod N) :
    rk4Step (fun _ ↦ ⇑(linearScalarEnd L N b)) dt 0 (fun _ ↦ c) j =
      rk4StabilityPolyComplex ((dt : ℂ) * b) * c := by
  have hstep :=
    rk4Step_of_linear (linearScalarEnd L N b) dt 0 (fun _ ↦ c) (fun _ _ ↦ rfl)
  have h1 : (linearScalarEnd L N b) (fun _ ↦ c) = fun _ ↦ b * c := by
    simpa using linearScalarEnd_pow_const L N b c 1
  rw [hstep, h1]
  simp only [linearScalarEnd_pow_const, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    rk4StabilityPolyComplex_apply]
  push_cast
  ring

/-- Action of `discreteRK4Step` on a spatially constant linear state (`g = 0`): one step scales
the constant value `c` by `rk4StabilityPolyComplex (I * dt * μ)`. -/
theorem discreteRK4Step_const_linear (L : ℝ) (N : ℕ) (μ dt : ℝ) (c : ℂ) (j : ZMod N) :
    discreteRK4Step L N 0 μ dt (fun _ ↦ c) j =
      rk4StabilityPolyComplex (Complex.I * ((dt * μ : ℝ) : ℂ)) * c := by
  change rk4Step (fun _ ↦ ⇑(linearScalarEnd L N (Complex.I * (μ : ℂ)))) dt 0 (fun _ ↦ c) j = _
  rw [rk4Step_linearScalarEnd_const L N dt (Complex.I * (μ : ℂ)) c j]
  have harg : (dt : ℂ) * (Complex.I * (μ : ℂ)) = Complex.I * ((dt * μ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]

/-- Strict `L²` norm dissipation of `discreteRK4Step` on nonzero spatially constant linear states
(`g = 0`) whenever `0 < |dt * μ|` and `(dt * μ) ^ 2 < 8`. -/
theorem discreteL2NormSq_discreteRK4Step_const_linear_lt (L : ℝ) (N : ℕ) [NeZero N]
    (μ dt : ℝ) (c : ℂ) (hL : 0 < L) (hc : c ≠ 0) (hym : 0 < |dt * μ|)
    (hy8 : (dt * μ) ^ 2 < 8) :
    discreteL2NormSq L N (discreteRK4Step L N 0 μ dt (fun _ ↦ c)) <
      discreteL2NormSq L N (fun _ ↦ c) := by
  set y : ℝ := dt * μ
  have hy_ne : y ≠ 0 := abs_pos.mp hym
  have hy6_pos : 0 < y ^ 6 := by
    have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
    have h6 : y ^ 6 = (y ^ 2) ^ 3 := by ring
    rw [h6]
    exact pow_pos hsq 3
  have h8_pos : 0 < 8 - y ^ 2 := sub_pos.mpr hy8
  have hdecay : 0 < y ^ 6 * (8 - y ^ 2) / 576 := by positivity
  have hpoly_lt : ‖rk4StabilityPolyComplex (Complex.I * (y : ℂ))‖ ^ 2 < 1 := by
    rw [norm_sq_rk4StabilityPolyComplex_I_mul]
    linarith
  have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)
  have hpt_lt :
      ‖discreteRK4Step L N 0 μ dt (fun _ ↦ c) (0 : ZMod N)‖ ^ 2 < ‖c‖ ^ 2 := by
    rw [discreteRK4Step_const_linear, norm_mul, mul_pow]
    exact mul_lt_of_lt_one_left hc_pos hpoly_lt
  have hpt_le :
      ∀ j : ZMod N, ‖discreteRK4Step L N 0 μ dt (fun _ ↦ c) j‖ ^ 2 ≤ ‖c‖ ^ 2 := fun j ↦ by
    rw [discreteRK4Step_const_linear, norm_mul, mul_pow]
    exact mul_le_of_le_one_left hc_pos.le hpoly_lt.le
  have hsum_lt :
      ∑ j : ZMod N, ‖discreteRK4Step L N 0 μ dt (fun _ ↦ c) j‖ ^ 2 <
        ∑ _j : ZMod N, ‖c‖ ^ 2 :=
    Finset.sum_lt_sum (fun j _ ↦ hpt_le j) ⟨0, Finset.mem_univ _, hpt_lt⟩
  rw [discreteL2NormSq_apply, discreteL2NormSq_apply]
  exact mul_lt_mul_of_pos_left hsum_lt (gridSpacing_pos hL (NeZero.ne N))

/-- Action of `discreteRealRK4Step` on a spatially constant linear state (`g = 0`): one step
scales the constant value `c` by the real RK4 stability polynomial `rk4StabilityPoly (dt * μ)`. -/
theorem discreteRealRK4Step_const_linear (L : ℝ) (N : ℕ) (μ dt : ℝ) (c : ℂ) (j : ZMod N) :
    discreteRealRK4Step L N 0 μ dt (fun _ ↦ c) j =
      (rk4StabilityPoly (dt * μ) : ℂ) * c := by
  change rk4Step (fun _ ↦ ⇑(linearScalarEnd L N (μ : ℂ))) dt 0 (fun _ ↦ c) j = _
  rw [rk4Step_linearScalarEnd_const L N dt (μ : ℂ) c j, ← Complex.ofReal_mul,
    rk4StabilityPolyComplex_ofReal]

end DiscreteRK4

/-! ### 5. Spatial Second-Order Consistency of `discreteLaplacian` -/

section SpatialConsistency

private theorem gridPoint_succ_add_one_cases (L : ℝ) (m : ℕ) (k : ZMod (m + 1)) :
    gridPoint L (m + 1) (k + 1) = gridPoint L (m + 1) k + gridSpacing L (m + 1) ∨
      (gridPoint L (m + 1) (k + 1) = -L / 2 ∧
        gridPoint L (m + 1) k + gridSpacing L (m + 1) = -L / 2 + L) := by
  have hk_lt : k.val < m + 1 := ZMod.val_lt k
  have hval : (k + 1 : ZMod (m + 1)).val = (k.val + 1) % (m + 1) := by
    have h1 : (1 : ZMod (m + 1)).val = 1 % (m + 1) := ZMod.val_natCast (m + 1) 1
    change (k + (1 : ZMod (m + 1))).val = _
    rw [ZMod.val_add, h1, Nat.add_mod_mod]
  by_cases hlt : k.val + 1 < m + 1
  · left
    rw [gridPoint_apply, gridPoint_apply, hval, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    ring
  · right
    have heq : k.val + 1 = m + 1 := by omega
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    refine ⟨?_, ?_⟩
    · rw [gridPoint_apply, hval, heq, Nat.mod_self, Nat.cast_zero, zero_mul, add_zero]
    · rw [gridPoint_apply, gridSpacing_apply]
      have hcast : (k.val : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast heq
      calc
        -L / 2 + (k.val : ℝ) * (L / ((m + 1 : ℕ) : ℝ)) + L / ((m + 1 : ℕ) : ℝ)
          = -L / 2 + ((k.val : ℝ) + 1) * (L / ((m + 1 : ℕ) : ℝ)) := by ring
        _ = -L / 2 + ((m + 1 : ℕ) : ℝ) * (L / ((m + 1 : ℕ) : ℝ)) := by rw [hcast]
        _ = -L / 2 + L := by rw [mul_div_cancel₀ _ hm_ne]

private theorem eval_gridPoint_add_one {L : ℝ} {N : ℕ} (hN : N ≠ 0) {φ : ℝ → ℂ}
    (hper : Function.Periodic φ L) (j : ZMod N) :
    φ (gridPoint L N (j + 1)) = φ (gridPoint L N j + gridSpacing L N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rcases gridPoint_succ_add_one_cases L m j with h | ⟨h1, h2⟩
  · rw [h]
  · rw [h1, h2]
    exact (hper (-L / 2)).symm

private theorem eval_gridPoint_sub_one {L : ℝ} {N : ℕ} (hN : N ≠ 0) {φ : ℝ → ℂ}
    (hper : Function.Periodic φ L) (j : ZMod N) :
    φ (gridPoint L N (j - 1)) = φ (gridPoint L N j - gridSpacing L N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hsub : (j - 1 : ZMod (m + 1)) + 1 = j := sub_add_cancel j 1
  rcases gridPoint_succ_add_one_cases L m (j - 1) with h | ⟨h1, h2⟩
  · rw [hsub] at h
    have hpt : gridPoint L (m + 1) (j - 1) =
        gridPoint L (m + 1) j - gridSpacing L (m + 1) := by linarith
    rw [hpt]
  · rw [hsub] at h1
    have hpt : gridPoint L (m + 1) (j - 1) =
        (gridPoint L (m + 1) j - gridSpacing L (m + 1)) + L := by linarith
    rw [hpt]
    exact hper (gridPoint L (m + 1) j - gridSpacing L (m + 1))

private noncomputable def taylorPoly3 (φ : ℝ → ℂ) (x₀ x : ℝ) : ℂ :=
  φ x₀ + (x - x₀) • iteratedDeriv 1 φ x₀ +
    ((x - x₀) ^ 2 / 2 : ℝ) • iteratedDeriv 2 φ x₀ +
    ((x - x₀) ^ 3 / 6 : ℝ) • iteratedDeriv 3 φ x₀

private theorem iteratedDerivWithin_uIcc_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ)
    {x₀ x t : ℝ} (hne : x₀ ≠ x) (ht : t ∈ Set.uIcc x₀ x) {k : ℕ} (hk : k ≤ 4) :
    iteratedDerivWithin k φ (Set.uIcc x₀ x) t = iteratedDeriv k φ t := by
  have hu : UniqueDiffOn ℝ (Set.uIcc x₀ x) := uniqueDiffOn_uIcc hne
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv hu (hφ.contDiffAt.of_le (by exact_mod_cast hk)) ht,
    ← iteratedDeriv_eq_iteratedFDeriv]

private theorem taylorWithinEval_three_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ 4 φ)
    {x₀ x : ℝ} (hne : x₀ ≠ x) :
    taylorWithinEval φ 3 (Set.uIcc x₀ x) x₀ x = taylorPoly3 φ x₀ x := by
  rw [taylor_within_apply]
  have hmem : x₀ ∈ Set.uIcc x₀ x := Set.left_mem_uIcc
  have h0 : iteratedDerivWithin 0 φ (Set.uIcc x₀ x) x₀ = φ x₀ := by
    rw [iteratedDerivWithin_zero]
  have h1 : iteratedDerivWithin 1 φ (Set.uIcc x₀ x) x₀ = iteratedDeriv 1 φ x₀ :=
    iteratedDerivWithin_uIcc_eq hφ hne hmem (by norm_num)
  have h2 : iteratedDerivWithin 2 φ (Set.uIcc x₀ x) x₀ = iteratedDeriv 2 φ x₀ :=
    iteratedDerivWithin_uIcc_eq hφ hne hmem (by norm_num)
  have h3 : iteratedDerivWithin 3 φ (Set.uIcc x₀ x) x₀ = iteratedDeriv 3 φ x₀ :=
    iteratedDerivWithin_uIcc_eq hφ hne hmem (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, one_mul, one_smul]
  have h3f : ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ = (6 : ℝ)⁻¹ := by norm_num
  rw [h3f, taylorPoly3]
  module

private theorem norm_sub_taylorPoly3_add_le {φ : ℝ → ℂ} {M₄ : ℝ} (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ t, ‖iteratedDeriv 4 φ t‖ ≤ M₄) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖φ (x₀ + h) - taylorPoly3 φ x₀ (x₀ + h)‖ ≤ M₄ * h ^ 4 / 24 := by
  have hab : x₀ ≤ x₀ + h := by linarith
  have hne : x₀ ≠ x₀ + h := by linarith
  have hrem := taylor_integral_remainder (n := 3) (x₀ := x₀) (x := x₀ + h) hφ.contDiffOn
  rw [taylorWithinEval_three_eq hφ hne] at hrem
  rw [hrem]
  have h3f : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  simp_rw [h3f]
  have hbound :
      ∀ t ∈ Set.Ioc x₀ (x₀ + h),
        ‖((x₀ + h - t) ^ 3 / 6) • iteratedDerivWithin 4 φ (Set.uIcc x₀ (x₀ + h)) t‖ ≤
          ((x₀ + h - t) ^ 3 / 6) * M₄ := by
    intro t ht
    have ht_uIcc : t ∈ Set.uIcc x₀ (x₀ + h) :=
      Set.uIcc_of_le hab ▸ Set.Ioc_subset_Icc_self ht
    rw [iteratedDerivWithin_uIcc_eq hφ hne ht_uIcc le_rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by have := ht.2; positivity)]
    exact mul_le_mul_of_nonneg_left (hM t) (by have := ht.2; positivity)
  have hint_g :
      IntervalIntegrable (fun t ↦ ((x₀ + h - t) ^ 3 / 6) * M₄) MeasureTheory.volume x₀
        (x₀ + h) :=
    (by fun_prop : Continuous fun t ↦ ((x₀ + h - t) ^ 3 / 6) * M₄).intervalIntegrable _ _
  have hle :=
    intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hbound) hint_g
  let G : ℝ → ℝ := fun t ↦ (-M₄ / 24) * (x₀ + h - t) ^ 4
  have hftc : (∫ t in x₀..(x₀ + h), ((x₀ + h - t) ^ 3 / 6) * M₄) = G (x₀ + h) - G x₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun t _ ↦ ?_) hint_g
    have hinner : HasDerivAt (fun s ↦ x₀ + h - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (x₀ + h)
    exact ((hinner.pow 4).const_mul (-M₄ / 24)).congr_deriv (by ring)
  refine hle.trans (le_of_eq ?_)
  rw [hftc]
  dsimp only [G]
  ring

private theorem norm_sub_taylorPoly3_sub_le {φ : ℝ → ℂ} {M₄ : ℝ} (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ t, ‖iteratedDeriv 4 φ t‖ ≤ M₄) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖φ (x₀ - h) - taylorPoly3 φ x₀ (x₀ - h)‖ ≤ M₄ * h ^ 4 / 24 := by
  have hab : x₀ - h ≤ x₀ := by linarith
  have hne : x₀ ≠ x₀ - h := by linarith
  have hrem := taylor_integral_remainder (n := 3) (x₀ := x₀) (x := x₀ - h) hφ.contDiffOn
  rw [taylorWithinEval_three_eq hφ hne, intervalIntegral.integral_symm] at hrem
  rw [hrem, norm_neg]
  have h3f : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  simp_rw [h3f]
  have hbound :
      ∀ t ∈ Set.Ioc (x₀ - h) x₀,
        ‖((x₀ - h - t) ^ 3 / 6) • iteratedDerivWithin 4 φ (Set.uIcc x₀ (x₀ - h)) t‖ ≤
          ((t - (x₀ - h)) ^ 3 / 6) * M₄ := by
    intro t ht
    have ht_uIcc : t ∈ Set.uIcc x₀ (x₀ - h) := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hab]
      exact Set.Ioc_subset_Icc_self ht
    have hnonpos : (x₀ - h - t) ^ 3 / 6 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) (by linarith [ht.1]))
        (by norm_num)
    have habs : |(x₀ - h - t) ^ 3 / 6| = (t - (x₀ - h)) ^ 3 / 6 := by
      rw [abs_of_nonpos hnonpos]
      ring
    rw [iteratedDerivWithin_uIcc_eq hφ hne ht_uIcc le_rfl, norm_smul, Real.norm_eq_abs, habs]
    exact mul_le_mul_of_nonneg_left (hM t) (by have := ht.1; positivity)
  have hint_g :
      IntervalIntegrable (fun t ↦ ((t - (x₀ - h)) ^ 3 / 6) * M₄) MeasureTheory.volume (x₀ - h)
        x₀ :=
    (by fun_prop : Continuous fun t ↦ ((t - (x₀ - h)) ^ 3 / 6) * M₄).intervalIntegrable _ _
  have hle :=
    intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hbound) hint_g
  let G : ℝ → ℝ := fun t ↦ (M₄ / 24) * (t - (x₀ - h)) ^ 4
  have hftc : (∫ t in (x₀ - h)..x₀, ((t - (x₀ - h)) ^ 3 / 6) * M₄) = G x₀ - G (x₀ - h) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun t _ ↦ ?_) hint_g
    have hinner : HasDerivAt (fun s ↦ s - (x₀ - h)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (x₀ - h)
    exact ((hinner.pow 4).const_mul (M₄ / 24)).congr_deriv (by ring)
  refine hle.trans (le_of_eq ?_)
  rw [hftc]
  dsimp only [G]
  ring

/-- Second-order `O(Δx²)` spatial consistency of `discreteLaplacian`: for any `L`-periodic
`C⁴` function `φ : ℝ → ℂ` with `‖φ⁽⁴⁾(x)‖ ≤ M₄`, the discrete central difference Laplacian
approximates `φ''(x_j)` with error at most `(M₄ / 12) Δx²`. -/
theorem norm_discreteLaplacian_sub_iteratedDeriv_two_le
    {L M₄ : ℝ} {N : ℕ} (hL : 0 < L) (hN : N ≠ 0) {φ : ℝ → ℂ}
    (hper : Function.Periodic φ L) (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ x, ‖iteratedDeriv 4 φ x‖ ≤ M₄) (j : ZMod N) :
    ‖discreteLaplacian L N (fun k ↦ φ (gridPoint L N k)) j -
        iteratedDeriv 2 φ (gridPoint L N j)‖ ≤
      M₄ / 12 * gridSpacing L N ^ 2 := by
  set x₀ : ℝ := gridPoint L N j
  set h : ℝ := gridSpacing L N
  have hh : 0 < h := gridSpacing_pos hL hN
  have hlap :
      discreteLaplacian L N (fun k ↦ φ (gridPoint L N k)) j - iteratedDeriv 2 φ x₀ =
        ((φ (x₀ + h) - taylorPoly3 φ x₀ (x₀ + h)) +
          (φ (x₀ - h) - taylorPoly3 φ x₀ (x₀ - h))) / ((h ^ 2 : ℝ) : ℂ) := by
    rw [discreteLaplacian_apply, eval_gridPoint_add_one hN hper j,
      eval_gridPoint_sub_one hN hper j]
    change (φ (x₀ + h) - 2 * φ x₀ + φ (x₀ - h)) / ((h ^ 2 : ℝ) : ℂ) - iteratedDeriv 2 φ x₀ = _
    simp only [taylorPoly3, Complex.real_smul]
    have hsub1 : x₀ + h - x₀ = h := by ring
    have hsub2 : x₀ - h - x₀ = -h := by ring
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    rw [hsub1, hsub2]
    push_cast
    field_simp
    ring
  rw [hlap, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh)]
  have h1 := norm_sub_taylorPoly3_add_le hφ hM x₀ hh
  have h2 := norm_sub_taylorPoly3_sub_le hφ hM x₀ hh
  have hnum :
      ‖(φ (x₀ + h) - taylorPoly3 φ x₀ (x₀ + h)) +
          (φ (x₀ - h) - taylorPoly3 φ x₀ (x₀ - h))‖ ≤
        M₄ * h ^ 4 / 12 := by
    calc
      ‖(φ (x₀ + h) - taylorPoly3 φ x₀ (x₀ + h)) +
          (φ (x₀ - h) - taylorPoly3 φ x₀ (x₀ - h))‖
        ≤ ‖φ (x₀ + h) - taylorPoly3 φ x₀ (x₀ + h)‖ +
            ‖φ (x₀ - h) - taylorPoly3 φ x₀ (x₀ - h)‖ := norm_add_le _ _
      _ ≤ M₄ * h ^ 4 / 24 + M₄ * h ^ 4 / 24 := add_le_add h1 h2
      _ = M₄ * h ^ 4 / 12 := by ring
  calc
    ‖(φ (x₀ + h) - taylorPoly3 φ x₀ (x₀ + h)) +
        (φ (x₀ - h) - taylorPoly3 φ x₀ (x₀ - h))‖ / h ^ 2
      ≤ (M₄ * h ^ 4 / 12) / h ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg h)
    _ = M₄ / 12 * h ^ 2 := by
        have hh_ne : h ≠ 0 := hh.ne'
        field_simp

end SpatialConsistency

end Papers.arxiv_2507_11700
