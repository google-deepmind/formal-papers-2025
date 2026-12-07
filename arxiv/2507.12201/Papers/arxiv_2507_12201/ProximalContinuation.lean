module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tian, Pengfei Jin, Mingze Yuan, Na Li,
   Bo Zeng, Quanzheng Li, "RODS: Robust Optimization Inspired Diffusion Sampling for Detecting
   and Reducing Hallucination in Generative Models", arXiv:2507.12201 (v2),
   https://arxiv.org/abs/2507.12201v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Extrema

/-!
# Continuation Method, Proximal Subproblems, and Euler Equivalence

This module formalizes the optimization-theoretic foundations of diffusion sampling from
`arXiv:2507.12201v2`:

1. **Continuation method (`continuationSubproblem`, `continuationSchedule`)**:
   * Regularized continuation objective `f x + lam * R x` and geometric penalty decay schedule
     `lam₀ * α ^ k`, with nonnegativity, antitonicity, and convergence to zero for `0 ≤ α < 1`.
   * Monotonicity of regularizer and objective values along decreasing continuation weights
     (`continuation_regularizer_antitone`, `continuation_objective_le`) and suboptimality /
     convergence guarantees (`continuation_suboptimality_bound`, `tendsto_continuation_objective`).
2. **Local proximal subproblem and Euler equivalence (`proxSubproblem`, `eulerStep`, `proxPoint`)**:
   * Exact gradient computation `hasGradientAt_proxSubproblem` and stationarity equivalence
     `gradient_proxSubproblem_eq_zero_iff` (`∇_y (f y + (1 / (2 * η)) * ‖y - x‖²) = 0` iff
     `y = x - η • ∇ f y`).
   * Necessary first-order optimality for arbitrary differentiable functions and nonzero step sizes
     (`eq_sub_smul_gradient_of_isLocalMin_proxSubproblem`,
     `eq_sub_smul_gradient_of_isMinOn_proxSubproblem`), and necessary-and-sufficient global
     optimality under convexity (`isMinOn_proxSubproblem_iff_of_convexOn`).
   * Convexity (`convexOn_proxSubproblem_of_convexOn`, `convexOn_proxSubproblem_of_lipschitzGrad`),
     strong and strict convexity (`strongConvexOn_proxSubproblem_of_lipschitzGrad`,
     `strictConvexOn_proxSubproblem_of_lipschitzGrad`), and unique global minimizer `proxPoint`
     via Banach contraction (`existsUnique_isMinOn_proxSubproblem_of_lipschitzGrad`) for
     `L`-Lipschitz gradient with `(L : ℝ) * η < 1`.
   * Quantitative Euler-to-proximal approximation error and descent inequalities
     (`prox_sub_eulerStep_eq`, `norm_prox_sub_le`, `norm_prox_sub_eulerStep_le`,
     `apply_eulerStep_sub_le`).
3. **Continuation-method proximal, Euler, and EDM-scaled diffusion trajectories**:
   * One-step updates `continuationProxStep`, `continuationEulerStep`, and `edmScaledEulerStep`
     and trajectories `continuationProxIter`, `continuationEulerIter`, and `edmScaledEulerIter`,
     with `O((tCurr - tNext)^2)` proximal-to-Euler error bounds
     (`norm_continuationProxStep_sub_continuationEulerStep_le`), noise-prediction
     parameterizations (`continuationEulerStep_of_eps_eq`, `edmScaledEulerStep_of_eps_eq`), and
     exact potential-rescaling identities (`continuationEulerStep_eq_edmScaledEulerStep`,
     `edmScaledEulerStep_inv_eq_continuationEulerStep`, `continuationEulerStep_inv_eq_eulerStep`,
     `continuationEulerIter_eq_edmScaledEulerIter`).
4. **Non-vacuity and step-size sharpness**:
   * Non-degenerate quadratic witness, step-size sharpness counterexamples at `(L : ℝ) * η = 1`
     and `(L : ℝ) * η > 1`, and rescaling necessity counterexample
     (`exists_continuationEulerStep_ne_edmScaledEulerStep`).

## Source correspondence (`ArXiv_2.tex`, `arXiv:2507.12201v2`)

* Section 2.2 (`Continuation Equation`) and Appendix A.1 (`Continuation Algorithm`):
  `continuationSubproblem`, `continuationSchedule`, `exists_continuationSchedule_lt`,
  `continuation_regularizer_antitone`, `continuation_objective_le`,
  `continuation_suboptimality_bound`, `tendsto_continuation_objective`.
* Section 3 Theorem 2 (`thm:euler-prox`: `eq:local-subproblem`, `eq:euler-step`) and Appendix A.1
  Theorem 2 Proof: `proxSubproblem`, `eulerStep`, `hasGradientAt_proxSubproblem`,
  `gradient_proxSubproblem_eq_zero_iff`, `eq_sub_smul_gradient_of_isLocalMin_proxSubproblem`,
  `isMinOn_proxSubproblem_iff_of_convexOn`, `convexOn_proxSubproblem_of_lipschitzGrad`,
  `strictConvexOn_proxSubproblem_of_lipschitzGrad`,
  `existsUnique_isMinOn_proxSubproblem_of_lipschitzGrad`, `proxPoint`,
  `prox_sub_eulerStep_eq`, `norm_prox_sub_le`, `norm_prox_sub_eulerStep_le`,
  `apply_eulerStep_sub_le`.
* Section 2.1 (`eq:PFODE`) and Section 3 Algorithm 1 (`alg:diffusion_optimization`):
  `continuationProxStep`, `continuationProxIter`, `continuationEulerStep`, `edmScaledEulerStep`,
  `continuationEulerIter`, `edmScaledEulerIter`,
  `norm_continuationProxStep_sub_continuationEulerStep_le`,
  `continuationEulerStep_of_eps_eq`, `edmScaledEulerStep_of_eps_eq`,
  `edmScaledEulerStep_eq_eulerStep`, `continuationEulerStep_eq_edmScaledEulerStep`,
  `edmScaledEulerStep_inv_eq_continuationEulerStep`, `continuationEulerStep_inv_eq_eulerStep`,
  `continuationEulerIter_eq_edmScaledEulerIter`.

## Formalization Notes

* In Section 3 Theorem 2 (`thm:euler-prox`) and Appendix A.1, the paper states an unguarded
  equivalence `y* = prox_{Δt f}(x) ↔ y* = x - Δt ∇ f(y*)`. For general differentiable `f` and
  `η ≠ 0`, global or local minimality implies the stationarity equation
  (`eq_sub_smul_gradient_of_isLocalMin_proxSubproblem`), whereas the converse requires convexity of
  `proxSubproblem f η x` (`isMinOn_proxSubproblem_iff_of_convexOn`, guaranteed when `f` is convex
  and `η > 0`, or when `∇ f` is `L`-Lipschitz with `(L : ℝ) * η ≤ 1`, with uniqueness for
  `(L : ℝ) * η < 1`). For `(L : ℝ) * η > 1`, stationary points need not be local minima
  (`not_isLocalMin_proxSubproblem_of_stepSize_gt`).
* In Section 3 Algorithm 1 (`alg:diffusion_optimization`), the ODE `dx/dt = -ε_θ(x, t)` with
  `∇ f_t(x) = -ε_θ(x, t) / t` yields the EDM-scaled Euler update
  `x - (tCurr - tNext) • (tCurr • ∇ f_{tCurr}(x))` (`edmScaledEulerStep`), which matches
  `continuationEulerStep` when applied to the `s`-rescaled potential `s ↦ s * f s`
  (`continuationEulerStep_eq_edmScaledEulerStep`) or equivalently with step size
  `(tCurr - tNext) * tCurr` (`edmScaledEulerStep_eq_eulerStep`).
-/

@[expose] public section

namespace Papers.arxiv_2507_12201

open Filter Set InnerProductSpace
open scoped Topology Gradient NNReal

/-! ### 1. Continuation Method -/

section ContinuationMethod

/-- Regularized objective `f x + lam * R x` for the continuation subproblem at weight `lam`. -/
def continuationSubproblem {E : Type*} (f R : E → ℝ) (lam : ℝ) (x : E) : ℝ :=
  f x + lam * R x

/-- Definitional unfolding of `continuationSubproblem`. -/
theorem continuationSubproblem_def {E : Type*} (f R : E → ℝ) (lam : ℝ) (x : E) :
    continuationSubproblem f R lam x = f x + lam * R x := rfl

/-- Evaluation of `continuationSubproblem`. -/
@[simp]
theorem continuationSubproblem_apply {E : Type*} (f R : E → ℝ) (lam : ℝ) (x : E) :
    continuationSubproblem f R lam x = f x + lam * R x := rfl

/-- At `lam = 0`, `continuationSubproblem` reduces to the original objective `f`. -/
theorem continuationSubproblem_zero {E : Type*} (f R : E → ℝ) (x : E) :
    continuationSubproblem f R 0 x = f x := by
  simp [continuationSubproblem]

/-- Geometric decay schedule `lam₀ * α ^ k` for the continuation penalty parameter. -/
def continuationSchedule (lam₀ α : ℝ) (k : ℕ) : ℝ :=
  lam₀ * α ^ k

/-- Definitional unfolding of `continuationSchedule`. -/
theorem continuationSchedule_def (lam₀ α : ℝ) (k : ℕ) :
    continuationSchedule lam₀ α k = lam₀ * α ^ k := rfl

/-- Evaluation of `continuationSchedule`. -/
@[simp]
theorem continuationSchedule_apply (lam₀ α : ℝ) (k : ℕ) :
    continuationSchedule lam₀ α k = lam₀ * α ^ k := rfl

/-- At step `0`, the continuation schedule equals `lam₀`. -/
theorem continuationSchedule_zero (lam₀ α : ℝ) :
    continuationSchedule lam₀ α 0 = lam₀ := by
  simp [continuationSchedule]

/-- Recurrence relation `λ_{k+1} = α * λ_k` for the continuation schedule. -/
theorem continuationSchedule_succ (lam₀ α : ℝ) (k : ℕ) :
    continuationSchedule lam₀ α (k + 1) = α * continuationSchedule lam₀ α k := by
  simp only [continuationSchedule_apply, pow_succ]
  ring

/-- Nonnegativity of `continuationSchedule` when `0 ≤ lam₀` and `0 ≤ α`. -/
theorem continuationSchedule_nonneg {lam₀ α : ℝ} (hlam : 0 ≤ lam₀) (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ continuationSchedule lam₀ α k := by
  rw [continuationSchedule_apply]
  positivity

/-- Monotone decay of `continuationSchedule` when `0 ≤ lam₀` and `0 ≤ α ≤ 1`. -/
theorem continuationSchedule_antitone {lam₀ α : ℝ} (hlam : 0 ≤ lam₀) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : Antitone (continuationSchedule lam₀ α) := by
  intro m n hmn
  simp only [continuationSchedule_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0 hα1 hmn) hlam

/-- Convergence of `continuationSchedule` to `0` as `k → ∞` when `0 ≤ α < 1`. -/
theorem tendsto_continuationSchedule_zero (lam₀ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (continuationSchedule lam₀ α) atTop (𝓝 0) := by
  change Tendsto (fun k ↦ lam₀ * α ^ k) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).const_mul lam₀

/-- Finite termination of the continuation loop below any positive threshold `ε`. -/
theorem exists_continuationSchedule_le {lam₀ α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 < ε) : ∃ K : ℕ, ∀ k, K ≤ k → continuationSchedule lam₀ α k ≤ ε := by
  have ht := (tendsto_continuationSchedule_zero lam₀ hα0 hα1).eventually (Iic_mem_nhds hε)
  exact eventually_atTop.mp ht

/-- Strict finite termination of the continuation loop below any positive threshold `ε`,
matching the stopping criterion `While λ_k > ε` in Appendix A.1 Algorithm 2. -/
theorem exists_continuationSchedule_lt {lam₀ α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 < ε) : ∃ K : ℕ, ∀ k, K ≤ k → continuationSchedule lam₀ α k < ε := by
  have ht := (tendsto_continuationSchedule_zero lam₀ hα0 hα1).eventually (Iio_mem_nhds hε)
  exact eventually_atTop.mp ht

/-- Larger regularization weight enforces a smaller or equal regularizer value at minimizers. -/
theorem continuation_regularizer_antitone {E : Type*} {f R : E → ℝ} {S : Set E}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : E}
    (hmin₁ : IsMinOn (continuationSubproblem f R lam₁) S x₁)
    (hmin₂ : IsMinOn (continuationSubproblem f R lam₂) S x₂)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hlam : lam₂ < lam₁) :
    R x₁ ≤ R x₂ := by
  have h1 : f x₁ + lam₁ * R x₁ ≤ f x₂ + lam₁ * R x₂ := hmin₁ hx₂
  have h2 : f x₂ + lam₂ * R x₂ ≤ f x₁ + lam₂ * R x₁ := hmin₂ hx₁
  have hmul : (lam₁ - lam₂) * R x₁ ≤ (lam₁ - lam₂) * R x₂ := by linarith
  exact le_of_mul_le_mul_left hmul (sub_pos.mpr hlam)

/-- Smaller nonnegative regularization weight yields a smaller or equal objective value `f`. -/
theorem continuation_objective_le {E : Type*} {f R : E → ℝ} {S : Set E}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : E}
    (hmin₁ : IsMinOn (continuationSubproblem f R lam₁) S x₁)
    (hmin₂ : IsMinOn (continuationSubproblem f R lam₂) S x₂)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hlam₂ : 0 ≤ lam₂) (hlam : lam₂ < lam₁) :
    f x₂ ≤ f x₁ := by
  have hR := continuation_regularizer_antitone hmin₁ hmin₂ hx₁ hx₂ hlam
  have h2 : f x₂ + lam₂ * R x₂ ≤ f x₁ + lam₂ * R x₁ := hmin₂ hx₁
  have hmul : lam₂ * R x₁ ≤ lam₂ * R x₂ := mul_le_mul_of_nonneg_left hR hlam₂
  linarith

/-- Suboptimality upper bound `f x_lam ≤ f xStar + lam * R xStar` for a continuation minimizer. -/
theorem continuation_suboptimality_bound {E : Type*} {f R : E → ℝ} {S : Set E}
    {lam : ℝ} {x_lam xStar : E}
    (hmin : IsMinOn (continuationSubproblem f R lam) S x_lam)
    (hx_lam : x_lam ∈ S) (hxStar : xStar ∈ S)
    (hlam : 0 ≤ lam) (hR : ∀ y ∈ S, 0 ≤ R y) :
    f x_lam ≤ f xStar + lam * R xStar := by
  have h : f x_lam + lam * R x_lam ≤ f xStar + lam * R xStar := hmin hxStar
  have hnonneg : 0 ≤ lam * R x_lam := mul_nonneg hlam (hR x_lam hx_lam)
  linarith

/-- Two-sided optimality sandwich `f xStar ≤ f x_lam ≤ f xStar + lam * R xStar`. -/
theorem continuation_suboptimality_sandwich {E : Type*} {f R : E → ℝ} {S : Set E}
    {lam : ℝ} {x_lam xStar : E}
    (hmin : IsMinOn (continuationSubproblem f R lam) S x_lam)
    (hminStar : IsMinOn f S xStar) (hx_lam : x_lam ∈ S) (hxStar : xStar ∈ S)
    (hlam : 0 ≤ lam) (hR : ∀ y ∈ S, 0 ≤ R y) :
    f xStar ≤ f x_lam ∧ f x_lam ≤ f xStar + lam * R xStar :=
  ⟨hminStar hx_lam, continuation_suboptimality_bound hmin hx_lam hxStar hlam hR⟩

/-- Convergence of objective values `f (x k)` to the optimal value `f xStar` along a continuation
schedule `lam₀ * α ^ k` with `0 ≤ α < 1`. -/
theorem tendsto_continuation_objective {E : Type*} {f R : E → ℝ} {S : Set E}
    {lam₀ α : ℝ} {x : ℕ → E} {xStar : E}
    (hlam₀ : 0 ≤ lam₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : ∀ k, x k ∈ S)
    (hmin : ∀ k, IsMinOn (continuationSubproblem f R (continuationSchedule lam₀ α k)) S (x k))
    (hminStar : IsMinOn f S xStar) (hxStar : xStar ∈ S) (hR : ∀ y ∈ S, 0 ≤ R y) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := by
  have hlo : ∀ k, f xStar ≤ f (x k) := fun k ↦ hminStar (hx k)
  have hhi : ∀ k, f (x k) ≤ f xStar + continuationSchedule lam₀ α k * R xStar := fun k ↦
    continuation_suboptimality_bound (hmin k) (hx k) hxStar
      (continuationSchedule_nonneg hlam₀ hα0 k) hR
  have ht : Tendsto (fun k ↦ f xStar + continuationSchedule lam₀ α k * R xStar)
      atTop (𝓝 (f xStar)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_continuationSchedule_zero lam₀ hα0 hα1).mul_const (R xStar))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hlo hhi

/-- Finite termination and final-iterate suboptimality sandwich for the Appendix A.1 Continuation
Algorithm (`while λ_k > ε`, outputting `x (K + 1)` at the least index `K` with
`continuationSchedule lam₀ α K ≤ ε`, where each `x (k + 1)` minimizes
`continuationSubproblem f R (continuationSchedule lam₀ α k)` on `S`). -/
theorem continuation_while_loop_termination_and_bound {E : Type*} {f R : E → ℝ} {S : Set E}
    {lam₀ α ε : ℝ} {x : ℕ → E} {xStar : E}
    (hlam₀ : 0 ≤ lam₀) (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    (hx : ∀ k, x (k + 1) ∈ S)
    (hmin : ∀ k, IsMinOn (continuationSubproblem f R (continuationSchedule lam₀ α k)) S
      (x (k + 1)))
    (hminStar : IsMinOn f S xStar) (hxStar : xStar ∈ S) (hR : ∀ y ∈ S, 0 ≤ R y) :
    ∃ K : ℕ, continuationSchedule lam₀ α K ≤ ε ∧
      (∀ j < K, ε < continuationSchedule lam₀ α j) ∧
      f xStar ≤ f (x (K + 1)) ∧ f (x (K + 1)) ≤ f xStar + ε * R xStar := by
  classical
  have hex := exists_continuationSchedule_le (lam₀ := lam₀) hα0 hα1 hε
  let K := Nat.find hex
  have hK_le : continuationSchedule lam₀ α K ≤ ε := Nat.find_spec hex K le_rfl
  have hK_min : ∀ j < K, ε < continuationSchedule lam₀ α j := by
    intro j hj
    have hnot : ¬ ∀ k, j ≤ k → continuationSchedule lam₀ α k ≤ ε := Nat.find_min hex hj
    push Not at hnot
    obtain ⟨k, hjk, hk⟩ := hnot
    exact hk.trans_le (continuationSchedule_antitone hlam₀ hα0 hα1.le hjk)
  have hsand := continuation_suboptimality_sandwich (hmin K) hminStar (hx K) hxStar
    (continuationSchedule_nonneg hlam₀ hα0 K) hR
  have hmul : continuationSchedule lam₀ α K * R xStar ≤ ε * R xStar :=
    mul_le_mul_of_nonneg_right hK_le (hR xStar hxStar)
  exact ⟨K, hK_le, hK_min, hsand.1, by linarith [hsand.2]⟩

end ContinuationMethod

/-! ### 2. Local Proximal Subproblem and Euler Equivalence -/

section ProximalSubproblem

/-- Local quadratic proximal subproblem `f y + (1 / (2 * η)) * ‖y - x‖ ^ 2`. -/
noncomputable def proxSubproblem {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (η : ℝ) (x y : E) : ℝ :=
  f y + (1 / (2 * η)) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `proxSubproblem`. -/
theorem proxSubproblem_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (η : ℝ) (x y : E) :
    proxSubproblem f η x y = f y + (1 / (2 * η)) * ‖y - x‖ ^ 2 := rfl

/-- Evaluation of `proxSubproblem`. -/
@[simp]
theorem proxSubproblem_apply {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (η : ℝ) (x y : E) :
    proxSubproblem f η x y = f y + (1 / (2 * η)) * ‖y - x‖ ^ 2 := rfl

/-- At the base point `y = x`, the quadratic penalty vanishes. -/
theorem proxSubproblem_self {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (η : ℝ) (x : E) :
    proxSubproblem f η x x = f x := by
  simp [proxSubproblem]

/-- One-step explicit Euler / gradient descent update `x - η • gradient f x`. -/
noncomputable def eulerStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (η : ℝ) (x : E) : E :=
  x - η • gradient f x

/-- Definitional unfolding of `eulerStep`. -/
theorem eulerStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (η : ℝ) (x : E) :
    eulerStep f η x = x - η • gradient f x := rfl

/-- Evaluation of `eulerStep`. -/
@[simp]
theorem eulerStep_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (η : ℝ) (x : E) :
    eulerStep f η x = x - η • gradient f x := rfl

/-- An Euler step of size `0` leaves `x` unchanged. -/
theorem eulerStep_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    eulerStep f 0 x = x := by
  simp [eulerStep]

/-- Gradient of `proxSubproblem f η x` at `y` when `f` has gradient `g` at `y` and `η ≠ 0`. -/
theorem hasGradientAt_proxSubproblem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x y : E} {η : ℝ}
    (hf : HasGradientAt f g y) (hη : η ≠ 0) :
    HasGradientAt (proxSubproblem f η x) (g + (1 / η) • (y - x)) y := by
  have hq : HasFDerivAt (fun z : E ↦ (1 / (2 * η)) * ‖z - x‖ ^ 2)
      ((toDual ℝ E) ((1 / η) • (y - x))) y := by
    refine ((TauCeti.hasGradientAt_norm_sq_sub x y).hasFDerivAt.const_mul
      (1 / (2 * η))).congr_fderiv ?_
    ext z
    simp only [FunLike.coe_smul, Pi.smul_apply, toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    have hcoeff : (1 / (2 * η)) * 2 = 1 / η := by field_simp [hη]
    rw [← mul_assoc, hcoeff]
  have hsum : HasFDerivAt (fun z : E ↦ f z + (1 / (2 * η)) * ‖z - x‖ ^ 2)
      ((toDual ℝ E) g + (toDual ℝ E) ((1 / η) • (y - x))) y :=
    hf.hasFDerivAt.add hq
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hsum

/-- Formula for `gradient (proxSubproblem f η x) y` when `f` is differentiable at `y` and
`η ≠ 0`. -/
theorem gradient_proxSubproblem_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x y : E} {η : ℝ}
    (hf : DifferentiableAt ℝ f y) (hη : η ≠ 0) :
    gradient (proxSubproblem f η x) y = gradient f y + (1 / η) • (y - x) :=
  (hasGradientAt_proxSubproblem hf.hasGradientAt hη).gradient

/-- First-order stationarity equivalence: `gradient (proxSubproblem f η x) y = 0` iff
`y = x - η • gradient f y`. -/
theorem gradient_proxSubproblem_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x y : E} {η : ℝ}
    (hf : DifferentiableAt ℝ f y) (hη : η ≠ 0) :
    gradient (proxSubproblem f η x) y = 0 ↔ y = x - η • gradient f y := by
  rw [gradient_proxSubproblem_eq hf hη]
  constructor
  · intro h
    have h1 : (1 / η) • (y - x) = -gradient f y := eq_neg_of_add_eq_zero_right h
    have h2 : η • ((1 / η) • (y - x)) = η • (-gradient f y) := congrArg (η • ·) h1
    rw [smul_smul, mul_one_div_cancel hη, one_smul, smul_neg] at h2
    rw [sub_eq_iff_eq_add] at h2
    conv_lhs => rw [h2]
    rw [add_comm, ← sub_eq_add_neg]
  · intro hy
    have hyx : y - x = -(η • gradient f y) := by
      conv_lhs => rw [hy]
      rw [sub_sub_cancel_left]
    rw [hyx, smul_neg, smul_smul, one_div_mul_cancel hη, one_smul, add_neg_cancel]

/-- Necessary first-order condition at a local minimizer of `proxSubproblem f η x`. -/
theorem eq_sub_smul_gradient_of_isLocalMin_proxSubproblem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x yStar : E} {η : ℝ}
    (hmin : IsLocalMin (proxSubproblem f η x) yStar)
    (hf : DifferentiableAt ℝ f yStar) (hη : η ≠ 0) :
    yStar = x - η • gradient f yStar := by
  have hgrad := hasGradientAt_proxSubproblem (x := x) hf.hasGradientAt hη
  have hfderiv : (toDual ℝ E) (gradient f yStar + (1 / η) • (yStar - x)) = 0 :=
    hmin.hasFDerivAt_eq_zero hgrad.hasFDerivAt
  have hzero : gradient (proxSubproblem f η x) yStar = 0 := by
    rw [gradient_proxSubproblem_eq hf hη]
    exact (toDual ℝ E).injective (by simpa using hfderiv)
  exact (gradient_proxSubproblem_eq_zero_iff hf hη).mp hzero

/-- Necessary first-order condition at a global minimizer of `proxSubproblem f η x`. -/
theorem eq_sub_smul_gradient_of_isMinOn_proxSubproblem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x yStar : E} {η : ℝ}
    (hmin : IsMinOn (proxSubproblem f η x) Set.univ yStar)
    (hf : DifferentiableAt ℝ f yStar) (hη : η ≠ 0) :
    yStar = x - η • gradient f yStar :=
  eq_sub_smul_gradient_of_isLocalMin_proxSubproblem (hmin.isLocalMin Filter.univ_mem) hf hη

/-- Global optimality equivalence `IsMinOn (proxSubproblem f η x) Set.univ yStar ↔
yStar = x - η • gradient f yStar` whenever `proxSubproblem f η x` is convex. -/
theorem isMinOn_proxSubproblem_iff_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x yStar : E} {η : ℝ}
    (hconv : ConvexOn ℝ Set.univ (proxSubproblem f η x))
    (hf : DifferentiableAt ℝ f yStar) (hη : η ≠ 0) :
    IsMinOn (proxSubproblem f η x) Set.univ yStar ↔ yStar = x - η • gradient f yStar := by
  refine ⟨fun hmin ↦ eq_sub_smul_gradient_of_isMinOn_proxSubproblem hmin hf hη, fun hy ↦ ?_⟩
  have hgrad := hasGradientAt_proxSubproblem (x := x) hf.hasGradientAt hη
  have hzero : gradient (proxSubproblem f η x) yStar = 0 :=
    (gradient_proxSubproblem_eq_zero_iff hf hη).mpr hy
  intro y _
  change proxSubproblem f η x yStar ≤ proxSubproblem f η x y
  have hineq := hconv.inner_gradient_sub_le hgrad.differentiableAt y
  rw [hzero, inner_zero_left] at hineq
  linarith

private lemma norm_sq_convex_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • u + b • v) - x‖ ^ 2 =
      a * ‖u - x‖ ^ 2 + b * ‖v - x‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have hcomb : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
    calc (a • u + b • v) - x
        = (a • u + b • v) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdiff : (u - x) - (v - x) = u - v := by abel
  have hsubsq : ‖(u - x) - (v - x)‖ ^ 2 =
      ‖u - x‖ ^ 2 - 2 * ⟪u - x, v - x⟫_ℝ + ‖v - x‖ ^ 2 :=
    norm_sub_sq_real (u - x) (v - x)
  rw [hcomb, norm_add_sq_real (a • (u - x)) (b • (v - x)), ← hdiff, hsubsq,
    norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- The shifted squared norm `y ↦ ‖y - x‖ ^ 2` is `2`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : StrongConvexOn Set.univ 2 (fun y : E ↦ ‖y - x‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [norm_sq_convex_comb x u v ha hb hab]
  have htwo : (2 : ℝ) / 2 = 1 := by norm_num
  rw [htwo, one_mul]

/-- The shifted squared norm `y ↦ ‖y - x‖ ^ 2` is convex on `Set.univ`. -/
theorem convexOn_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y - x‖ ^ 2) :=
  (strongConvexOn_norm_sq_sub x).convexOn fun _ ↦ by positivity

/-- Convexity of `proxSubproblem f η x` when `f` is convex on `Set.univ` and `0 < η`. -/
theorem convexOn_proxSubproblem_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {η : ℝ} (hη : 0 < η) (x : E) :
    ConvexOn ℝ Set.univ (proxSubproblem f η x) := by
  have hq : ConvexOn ℝ Set.univ (fun y : E ↦ (1 / (2 * η)) * ‖y - x‖ ^ 2) :=
    (convexOn_norm_sq_sub x).smul (by positivity)
  exact hf.add hq

/-- Strict convexity of `proxSubproblem f η x` when `f` is convex on `Set.univ` and `0 < η`. -/
theorem strictConvexOn_proxSubproblem_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {η : ℝ} (hη : 0 < η) (x : E) :
    StrictConvexOn ℝ Set.univ (proxSubproblem f η x) := by
  have hq : StrongConvexOn Set.univ (1 / η) (fun y : E ↦ (1 / (2 * η)) * ‖y - x‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [norm_sq_convex_comb x u v ha hb hab]
    have hcoeff : (1 / η) / 2 = 1 / (2 * η) := by ring
    rw [hcoeff]
    ring_nf
    exact le_rfl
  exact hf.add_strictConvexOn (hq.strictConvexOn (by positivity))

/-- Two-sided first-order Taylor remainder bound for a differentiable function `f` with
`L`-Lipschitz gradient: `|f v - f u - ⟪gradient f u, v - u⟫_ℝ| ≤ ((L : ℝ) / 2) * ‖v - u‖ ^ 2`. -/
theorem abs_sub_sub_inner_gradient_le_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f)) (u v : E) :
    |f v - f u - ⟪gradient f u, v - u⟫_ℝ| ≤ ((L : ℝ) / 2) * ‖v - u‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (u + t • (v - u)) - t * ⟪gradient f u, v - u⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (u + t • (v - u)) - gradient f u, v - u⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • (v - u)) (v - u) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
    have hfline : HasDerivAt (fun s : ℝ ↦ f (u + s • (v - u)))
        ⟪gradient f (u + t • (v - u)), v - u⟫_ℝ t := by
      have hcomp := (hf (u + t • (v - u))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, toDual_apply_apply] using hcomp
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f u, v - u⟫_ℝ)
        ⟪gradient f u, v - u⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f u, v - u⟫_ℝ
    have hsub : HasDerivAt (fun s : ℝ ↦ f (u + s • (v - u)) - s * ⟪gradient f u, v - u⟫_ℝ)
        (⟪gradient f (u + t • (v - u)), v - u⟫_ℝ - ⟪gradient f u, v - u⟫_ℝ) t :=
      hfline.sub hlin
    simpa only [φ, φ', inner_sub_left] using hsub
  have hcont : Continuous φ' := by
    refine Continuous.inner ?_ continuous_const
    exact (hL.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hφ : φ 1 - φ 0 = f v - f u - ⟪gradient f u, v - u⟫_ℝ := by
    simp only [φ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖φ' t‖ ≤ t * ((L : ℝ) * ‖v - u‖ ^ 2) := by
    intro t ht
    rw [Real.norm_eq_abs]
    have h1 : |⟪gradient f (u + t • (v - u)) - gradient f u, v - u⟫_ℝ| ≤
        ‖gradient f (u + t • (v - u)) - gradient f u‖ * ‖v - u‖ :=
      abs_real_inner_le_norm _ _
    have h2 : ‖gradient f (u + t • (v - u)) - gradient f u‖ ≤
        (L : ℝ) * ‖(u + t • (v - u)) - u‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul (u + t • (v - u)) u
    have h3 : ‖(u + t • (v - u)) - u‖ = t * ‖v - u‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [h3] at h2
    calc |φ' t|
        ≤ ‖gradient f (u + t • (v - u)) - gradient f u‖ * ‖v - u‖ := h1
      _ ≤ ((L : ℝ) * (t * ‖v - u‖)) * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = t * ((L : ℝ) * ‖v - u‖ ^ 2) := by ring
  have hint : ‖∫ t in (0 : ℝ)..1, φ' t‖ ≤ ∫ t in (0 : ℝ)..1, t * ((L : ℝ) * ‖v - u‖ ^ 2) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hbound)
      ((by fun_prop : Continuous fun t : ℝ ↦ t * ((L : ℝ) * ‖v - u‖ ^ 2)).intervalIntegrable
        0 1)
  have hrhs : ∫ t in (0 : ℝ)..1, t * ((L : ℝ) * ‖v - u‖ ^ 2) = ((L : ℝ) / 2) * ‖v - u‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
    ring
  rw [hftc, hφ, Real.norm_eq_abs, hrhs] at hint
  exact hint

/-- Descent lemma (quadratic upper bound) for a differentiable function `f` with `L`-Lipschitz
gradient: `f v - f u - ⟪gradient f u, v - u⟫_ℝ ≤ ((L : ℝ) / 2) * ‖v - u‖ ^ 2`. -/
theorem sub_sub_inner_gradient_le_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f)) (u v : E) :
    f v - f u - ⟪gradient f u, v - u⟫_ℝ ≤ ((L : ℝ) / 2) * ‖v - u‖ ^ 2 :=
  (abs_le.mp (abs_sub_sub_inner_gradient_le_of_lipschitzGrad hf hL u v)).2

/-- Quadratic lower bound for a differentiable function `f` with `L`-Lipschitz gradient:
`-(((L : ℝ) / 2) * ‖v - u‖ ^ 2) ≤ f v - f u - ⟪gradient f u, v - u⟫_ℝ`. -/
theorem neg_le_sub_sub_inner_gradient_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f)) (u v : E) :
    -(((L : ℝ) / 2) * ‖v - u‖ ^ 2) ≤ f v - f u - ⟪gradient f u, v - u⟫_ℝ :=
  (abs_le.mp (abs_sub_sub_inner_gradient_le_of_lipschitzGrad hf hL u v)).1

private lemma proxSubproblem_sub_sub_inner_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : η ≠ 0) (x u v : E) :
    ((1 - (L : ℝ) * η) / (2 * η)) * ‖v - u‖ ^ 2 ≤
      proxSubproblem f η x v - proxSubproblem f η x u -
        ⟪gradient (proxSubproblem f η x) u, v - u⟫_ℝ := by
  have hlow := neg_le_sub_sub_inner_gradient_of_lipschitzGrad hf hL u v
  rw [gradient_proxSubproblem_eq (hf u) hη, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  simp only [proxSubproblem_apply]
  have hnorm : ‖v - x‖ ^ 2 - ‖u - x‖ ^ 2 - 2 * ⟪u - x, v - u⟫_ℝ = ‖v - u‖ ^ 2 := by
    have hvx : v - x = (u - x) + (v - u) := by abel
    rw [hvx, norm_add_sq_real]
    ring
  have hquad : (1 / (2 * η)) * ‖v - x‖ ^ 2 - (1 / (2 * η)) * ‖u - x‖ ^ 2 -
      (1 / η) * ⟪u - x, v - u⟫_ℝ = (1 / (2 * η)) * ‖v - u‖ ^ 2 := by
    calc (1 / (2 * η)) * ‖v - x‖ ^ 2 - (1 / (2 * η)) * ‖u - x‖ ^ 2 -
          (1 / η) * ⟪u - x, v - u⟫_ℝ
        = (1 / (2 * η)) * (‖v - x‖ ^ 2 - ‖u - x‖ ^ 2 - 2 * ⟪u - x, v - u⟫_ℝ) := by ring
      _ = (1 / (2 * η)) * ‖v - u‖ ^ 2 := by rw [hnorm]
  have hcoeff : ((1 - (L : ℝ) * η) / (2 * η)) * ‖v - u‖ ^ 2 =
      -(((L : ℝ) / 2) * ‖v - u‖ ^ 2) + (1 / (2 * η)) * ‖v - u‖ ^ 2 := by
    field_simp [hη]
    ring
  rw [hcoeff, ← hquad]
  linarith

/-- Strong convexity of `proxSubproblem f η x` with modulus `(1 - L * η) / η` when `∇ f` is
`L`-Lipschitz and `0 < η`. -/
theorem strongConvexOn_proxSubproblem_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (x : E) :
    StrongConvexOn Set.univ ((1 - (L : ℝ) * η) / η) (proxSubproblem f η x) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let w : E := a • u + b • v
  have hwu := proxSubproblem_sub_sub_inner_ge hf hL hη.ne' x w u
  have hwv := proxSubproblem_sub_sub_inner_ge hf hL hη.ne' x w v
  have hlin : a * ⟪gradient (proxSubproblem f η x) w, u - w⟫_ℝ +
      b * ⟪gradient (proxSubproblem f η x) w, v - w⟫_ℝ = 0 := by
    have hcomb : a • (u - w) + b • (v - w) = 0 := by
      calc a • (u - w) + b • (v - w)
          = (a • u + b • v) - (a + b) • w := by rw [smul_sub, smul_sub, add_smul]; abel
        _ = w - (1 : ℝ) • w := by rw [hab]
        _ = 0 := by rw [one_smul, sub_self]
    calc a * ⟪gradient (proxSubproblem f η x) w, u - w⟫_ℝ +
          b * ⟪gradient (proxSubproblem f η x) w, v - w⟫_ℝ
        = ⟪gradient (proxSubproblem f η x) w, a • (u - w) + b • (v - w)⟫_ℝ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have huw : u - w = b • (u - v) := by
    calc u - (a • u + b • v)
        = (a + b) • u - (a • u + b • v) := by rw [hab, one_smul]
      _ = b • (u - v) := by rw [add_smul, smul_sub]; abel
  have hvw : v - w = -a • (u - v) := by
    calc v - (a • u + b • v)
        = (a + b) • v - (a • u + b • v) := by rw [hab, one_smul]
      _ = -a • (u - v) := by rw [add_smul, neg_smul, smul_sub]; abel
  have hnorm_sum : a * ‖u - w‖ ^ 2 + b * ‖v - w‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [huw, hvw, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]
    calc a * (b ^ 2 * ‖u - v‖ ^ 2) + b * (a ^ 2 * ‖u - v‖ ^ 2)
        = a * b * (a + b) * ‖u - v‖ ^ 2 := by ring
      _ = a * b * 1 * ‖u - v‖ ^ 2 := by rw [hab]
      _ = a * b * ‖u - v‖ ^ 2 := by ring
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hwu ha) (mul_le_mul_of_nonneg_left hwv hb)
  have hlhs : a * (((1 - (L : ℝ) * η) / (2 * η)) * ‖u - w‖ ^ 2) +
      b * (((1 - (L : ℝ) * η) / (2 * η)) * ‖v - w‖ ^ 2) =
      a * b * (((1 - (L : ℝ) * η) / η) / 2 * ‖u - v‖ ^ 2) := by
    calc a * (((1 - (L : ℝ) * η) / (2 * η)) * ‖u - w‖ ^ 2) +
          b * (((1 - (L : ℝ) * η) / (2 * η)) * ‖v - w‖ ^ 2)
        = ((1 - (L : ℝ) * η) / (2 * η)) * (a * ‖u - w‖ ^ 2 + b * ‖v - w‖ ^ 2) := by ring
      _ = ((1 - (L : ℝ) * η) / (2 * η)) * (a * b * ‖u - v‖ ^ 2) := by rw [hnorm_sum]
      _ = a * b * (((1 - (L : ℝ) * η) / η) / 2 * ‖u - v‖ ^ 2) := by ring
  have hrhs : a * (proxSubproblem f η x u - proxSubproblem f η x w -
        ⟪gradient (proxSubproblem f η x) w, u - w⟫_ℝ) +
      b * (proxSubproblem f η x v - proxSubproblem f η x w -
        ⟪gradient (proxSubproblem f η x) w, v - w⟫_ℝ) =
      a * proxSubproblem f η x u + b * proxSubproblem f η x v -
        proxSubproblem f η x w := by
    calc a * (proxSubproblem f η x u - proxSubproblem f η x w -
            ⟪gradient (proxSubproblem f η x) w, u - w⟫_ℝ) +
          b * (proxSubproblem f η x v - proxSubproblem f η x w -
            ⟪gradient (proxSubproblem f η x) w, v - w⟫_ℝ)
        = a * proxSubproblem f η x u + b * proxSubproblem f η x v -
            (a + b) * proxSubproblem f η x w -
            (a * ⟪gradient (proxSubproblem f η x) w, u - w⟫_ℝ +
              b * ⟪gradient (proxSubproblem f η x) w, v - w⟫_ℝ) := by ring
      _ = a * proxSubproblem f η x u + b * proxSubproblem f η x v -
            1 * proxSubproblem f η x w - 0 := by rw [hab, hlin]
      _ = a * proxSubproblem f η x u + b * proxSubproblem f η x v -
            proxSubproblem f η x w := by ring
  rw [hlhs, hrhs] at hsum
  change proxSubproblem f η x w ≤ _
  linarith

/-- Convexity of `proxSubproblem f η x` when `∇ f` is `L`-Lipschitz, `0 < η`, and
`(L : ℝ) * η ≤ 1`. -/
theorem convexOn_proxSubproblem_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η ≤ 1) (x : E) :
    ConvexOn ℝ Set.univ (proxSubproblem f η x) := by
  have hm : 0 ≤ (1 - (L : ℝ) * η) / η := div_nonneg (sub_nonneg.mpr hLη) hη.le
  exact (strongConvexOn_proxSubproblem_of_lipschitzGrad hf hL hη x).convexOn fun r ↦ by
    positivity

/-- Strict convexity of `proxSubproblem f η x` when `∇ f` is `L`-Lipschitz, `0 < η`, and
`(L : ℝ) * η < 1`. -/
theorem strictConvexOn_proxSubproblem_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x : E) :
    StrictConvexOn ℝ Set.univ (proxSubproblem f η x) := by
  have hm : 0 < (1 - (L : ℝ) * η) / η := div_pos (sub_pos.mpr hLη) hη
  exact (strongConvexOn_proxSubproblem_of_lipschitzGrad hf hL hη x).strictConvexOn hm

/-- Proximal point `proxPoint f η x`, defined as a global minimizer of `proxSubproblem f η x`
when one exists. -/
noncomputable def proxPoint {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (η : ℝ) (x : E) : E :=
  Classical.epsilon (fun y ↦ IsMinOn (proxSubproblem f η x) Set.univ y)

/-- Definitional unfolding of `proxPoint`. -/
theorem proxPoint_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (η : ℝ) (x : E) :
    proxPoint f η x = Classical.epsilon (fun y ↦ IsMinOn (proxSubproblem f η x) Set.univ y) :=
  rfl

private lemma eq_of_isMinOn_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} (hg : StrictConvexOn ℝ Set.univ g)
    {y₁ y₂ : E} (h₁ : IsMinOn g Set.univ y₁) (h₂ : IsMinOn g Set.univ y₂) :
    y₁ = y₂ := by
  by_contra hne
  have hmid := hg.2 (Set.mem_univ y₁) (Set.mem_univ y₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : g y₁ ≤ g ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) := h₁ (Set.mem_univ _)
  have heq : g y₁ = g y₂ := le_antisymm (h₁ (Set.mem_univ y₂)) (h₂ (Set.mem_univ y₁))
  simp only [smul_eq_mul, ← heq] at hmid
  linarith

/-- Existence and uniqueness of the global minimizer of `proxSubproblem f η x` when `∇ f` is
`L`-Lipschitz, `0 < η`, and `(L : ℝ) * η < 1`. -/
theorem existsUnique_isMinOn_proxSubproblem_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x : E) :
    ∃! yStar, IsMinOn (proxSubproblem f η x) Set.univ yStar := by
  let T : E → E := fun y ↦ x - η • gradient f y
  let K : ℝ≥0 := η.toNNReal * L
  have hK_coe : (K : ℝ) = η * L := by
    rw [NNReal.coe_mul, Real.coe_toNNReal η hη.le]
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, hK_coe, mul_comm]
    exact hLη
  have hLip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : T y₁ - T y₂ = -(η • (gradient f y₁ - gradient f y₂)) := by
      simp only [T]
      module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
    have hgrad := hL.dist_le_mul y₁ y₂
    rw [dist_eq_norm, dist_eq_norm] at hgrad
    rw [hK_coe, mul_assoc]
    exact mul_le_mul_of_nonneg_left hgrad hη.le
  have hContr : ContractingWith K T := ⟨hK_lt, hLip⟩
  obtain ⟨yStar, hyStar, _⟩ := hContr.exists_fixedPoint x (edist_ne_top x (T x))
  have hconv := convexOn_proxSubproblem_of_lipschitzGrad hf hL hη hLη.le x
  have hsconv := strictConvexOn_proxSubproblem_of_lipschitzGrad hf hL hη hLη x
  refine ⟨yStar, ?_, fun y hy ↦ eq_of_isMinOn_strictConvexOn hsconv hy ?_⟩
  · exact (isMinOn_proxSubproblem_iff_of_convexOn hconv (hf yStar) hη.ne').mpr hyStar.symm
  · exact (isMinOn_proxSubproblem_iff_of_convexOn hconv (hf yStar) hη.ne').mpr hyStar.symm

/-- `proxPoint f η x` is a global minimizer of `proxSubproblem f η x` when `∇ f` is
`L`-Lipschitz, `0 < η`, and `(L : ℝ) * η < 1`. -/
theorem isMinOn_proxPoint_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x : E) :
    IsMinOn (proxSubproblem f η x) Set.univ (proxPoint f η x) := by
  obtain ⟨yStar, hyStar, _⟩ :=
    existsUnique_isMinOn_proxSubproblem_of_lipschitzGrad hf hL hη hLη x
  exact Classical.epsilon_spec ⟨yStar, hyStar⟩

/-- Characterization `proxPoint f η x = y ↔ IsMinOn (proxSubproblem f η x) Set.univ y`. -/
theorem proxPoint_eq_iff_isMinOn_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x y : E) :
    proxPoint f η x = y ↔ IsMinOn (proxSubproblem f η x) Set.univ y := by
  have hsconv := strictConvexOn_proxSubproblem_of_lipschitzGrad hf hL hη hLη x
  have hmin := isMinOn_proxPoint_of_lipschitzGrad hf hL hη hLη x
  constructor
  · rintro rfl
    exact hmin
  · intro hy
    exact eq_of_isMinOn_strictConvexOn hsconv hmin hy

/-- Fixed-point characterization `proxPoint f η x = y ↔ y = x - η • gradient f y`. -/
theorem proxPoint_eq_iff_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x y : E) :
    proxPoint f η x = y ↔ y = x - η • gradient f y := by
  rw [proxPoint_eq_iff_isMinOn_of_lipschitzGrad hf hL hη hLη x y]
  exact isMinOn_proxSubproblem_iff_of_convexOn
    (convexOn_proxSubproblem_of_lipschitzGrad hf hL hη hLη.le x) (hf y) hη.ne'

/-- Resolvent equation `proxPoint f η x = x - η • gradient f (proxPoint f η x)`. -/
theorem proxPoint_eq_sub_smul_gradient_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x : E) :
    proxPoint f η x = x - η • gradient f (proxPoint f η x) :=
  (proxPoint_eq_iff_of_lipschitzGrad hf hL hη hLη x (proxPoint f η x)).mp rfl

/-- The proximal point of a constant function is the base point `x`. -/
@[simp]
theorem proxPoint_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {η : ℝ} (hη : 0 < η) (x : E) :
    proxPoint (fun _ : E ↦ c) η x = x := by
  have hf : ∀ u : E, DifferentiableAt ℝ (fun _ : E ↦ c) u := fun u ↦ differentiableAt_const c
  have hL : LipschitzWith 0 (gradient fun _ : E ↦ c) := by
    simpa only [gradient_fun_const'] using LipschitzWith.const (0 : E)
  have hLη : ((0 : ℝ≥0) : ℝ) * η < 1 := by simp
  rw [proxPoint_eq_iff_of_lipschitzGrad hf hL hη hLη]
  simp

/-- For a convex function `f` on `Set.univ` and `0 < η`, any fixed point
`yStar = x - η • gradient f yStar` equals `proxPoint f η x`. -/
theorem proxPoint_eq_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {η : ℝ} (hη : 0 < η) {x yStar : E} (hd : DifferentiableAt ℝ f yStar)
    (hy : yStar = x - η • gradient f yStar) :
    proxPoint f η x = yStar := by
  have hconv := convexOn_proxSubproblem_of_convexOn hf hη x
  have hsconv := strictConvexOn_proxSubproblem_of_convexOn hf hη x
  have hmin : IsMinOn (proxSubproblem f η x) Set.univ yStar :=
    (isMinOn_proxSubproblem_iff_of_convexOn hconv hd hη.ne').mpr hy
  have hprox : IsMinOn (proxSubproblem f η x) Set.univ (proxPoint f η x) :=
    Classical.epsilon_spec ⟨yStar, hmin⟩
  exact eq_of_isMinOn_strictConvexOn hsconv hprox hmin

/-! #### Euler Approximation Error and Descent Bounds -/

/-- Exact discrepancy `yStar - eulerStep f η x = -η • (gradient f yStar - gradient f x)`
between an implicit proximal solution `yStar` and an explicit Euler step. -/
theorem prox_sub_eulerStep_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x yStar : E} {η : ℝ}
    (hy : yStar = x - η • gradient f yStar) :
    yStar - eulerStep f η x = -η • (gradient f yStar - gradient f x) := by
  conv_lhs => rw [eulerStep_apply, hy]
  simp only [sub_sub_sub_cancel_left, ← smul_sub, neg_smul, ← smul_neg, neg_sub]

/-- Step-displacement bound `‖yStar - x‖ ≤ (η / (1 - L * η)) * ‖gradient f x‖` for an implicit
proximal point under `L`-Lipschitz gradient and `(L : ℝ) * η < 1`. -/
theorem norm_prox_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0} {x yStar : E} {η : ℝ}
    (hy : yStar = x - η • gradient f yStar) (hL : LipschitzWith L (gradient f))
    (hη : 0 ≤ η) (hLη : (L : ℝ) * η < 1) :
    ‖yStar - x‖ ≤ (η / (1 - (L : ℝ) * η)) * ‖gradient f x‖ := by
  have hyx : yStar - x = -(η • gradient f yStar) := by
    conv_lhs => rw [hy]
    rw [sub_sub_cancel_left]
  have hnorm_yx : ‖yStar - x‖ = η * ‖gradient f yStar‖ := by
    rw [hyx, norm_neg, norm_smul, Real.norm_of_nonneg hη]
  have htri : ‖gradient f yStar‖ ≤ ‖gradient f yStar - gradient f x‖ + ‖gradient f x‖ :=
    norm_le_norm_sub_add (gradient f yStar) (gradient f x)
  have hgrad_lip : ‖gradient f yStar - gradient f x‖ ≤ (L : ℝ) * ‖yStar - x‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul yStar x
  have h1 : ‖yStar - x‖ ≤ (L : ℝ) * η * ‖yStar - x‖ + η * ‖gradient f x‖ := by
    calc ‖yStar - x‖
        = η * ‖gradient f yStar‖ := hnorm_yx
      _ ≤ η * ((L : ℝ) * ‖yStar - x‖ + ‖gradient f x‖) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hgrad_lip le_rfl)) hη
      _ = (L : ℝ) * η * ‖yStar - x‖ + η * ‖gradient f x‖ := by ring
  have hpos : 0 < 1 - (L : ℝ) * η := sub_pos.mpr hLη
  have hmul : (1 - (L : ℝ) * η) * ‖yStar - x‖ ≤ η * ‖gradient f x‖ := by linarith
  calc ‖yStar - x‖
      ≤ (η * ‖gradient f x‖) / (1 - (L : ℝ) * η) := (le_div_iff₀' hpos).mpr hmul
    _ = (η / (1 - (L : ℝ) * η)) * ‖gradient f x‖ := by ring

/-- Quadratic approximation bound `‖yStar - eulerStep f η x‖ ≤
((L : ℝ) * η ^ 2 / (1 - (L : ℝ) * η)) * ‖gradient f x‖` between the proximal point and the
explicit Euler step. -/
theorem norm_prox_sub_eulerStep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0} {x yStar : E} {η : ℝ}
    (hy : yStar = x - η • gradient f yStar) (hL : LipschitzWith L (gradient f))
    (hη : 0 ≤ η) (hLη : (L : ℝ) * η < 1) :
    ‖yStar - eulerStep f η x‖ ≤ ((L : ℝ) * η ^ 2 / (1 - (L : ℝ) * η)) * ‖gradient f x‖ := by
  rw [prox_sub_eulerStep_eq hy, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hη]
  have hgrad_lip : ‖gradient f yStar - gradient f x‖ ≤ (L : ℝ) * ‖yStar - x‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul yStar x
  have hdisp := norm_prox_sub_le hy hL hη hLη
  calc η * ‖gradient f yStar - gradient f x‖
      ≤ η * ((L : ℝ) * ‖yStar - x‖) := mul_le_mul_of_nonneg_left hgrad_lip hη
    _ ≤ η * ((L : ℝ) * ((η / (1 - (L : ℝ) * η)) * ‖gradient f x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdisp L.coe_nonneg) hη
    _ = ((L : ℝ) * η ^ 2 / (1 - (L : ℝ) * η)) * ‖gradient f x‖ := by ring

/-- Combined step-displacement and Euler-approximation bounds under `L`-Lipschitz gradient and
`(L : ℝ) * η < 1`. -/
theorem norm_prox_sub_and_eulerStep_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0} {x yStar : E} {η : ℝ}
    (hy : yStar = x - η • gradient f yStar) (hL : LipschitzWith L (gradient f))
    (hη : 0 ≤ η) (hLη : (L : ℝ) * η < 1) :
    ‖yStar - x‖ ≤ (η / (1 - (L : ℝ) * η)) * ‖gradient f x‖ ∧
      ‖yStar - eulerStep f η x‖ ≤ ((L : ℝ) * η ^ 2 / (1 - (L : ℝ) * η)) * ‖gradient f x‖ :=
  ⟨norm_prox_sub_le hy hL hη hLη, norm_prox_sub_eulerStep_le hy hL hη hLη⟩

/-- Specialization of `norm_prox_sub_eulerStep_le` to `proxPoint f η x`. -/
theorem norm_proxPoint_sub_eulerStep_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη : 0 < η) (hLη : (L : ℝ) * η < 1) (x : E) :
    ‖proxPoint f η x - eulerStep f η x‖ ≤
      ((L : ℝ) * η ^ 2 / (1 - (L : ℝ) * η)) * ‖gradient f x‖ :=
  norm_prox_sub_eulerStep_le
    (proxPoint_eq_sub_smul_gradient_of_lipschitzGrad hf hL hη hLη x) hL hη.le hLη

/-- One-step descent inequality for `eulerStep`: when `∇ f` is `L`-Lipschitz,
`f (eulerStep f η x) ≤ f x - η * (1 - ((L : ℝ) * η) / 2) * ‖gradient f x‖ ^ 2`. -/
theorem apply_eulerStep_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    (η : ℝ) (x : E) :
    f (eulerStep f η x) ≤ f x - η * (1 - ((L : ℝ) * η) / 2) * ‖gradient f x‖ ^ 2 := by
  have hdesc := sub_sub_inner_gradient_le_of_lipschitzGrad hf hL x (eulerStep f η x)
  have hdiff : eulerStep f η x - x = -(η • gradient f x) := by
    rw [eulerStep_apply, sub_sub_cancel_left]
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
  linarith

/-- Monotonicity of `f` along `eulerStep` whenever `0 ≤ η` and `(L : ℝ) * η ≤ 2`. -/
theorem apply_eulerStep_le_of_stepSize_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {η : ℝ} (hη0 : 0 ≤ η) (hηL : (L : ℝ) * η ≤ 2) (x : E) :
    f (eulerStep f η x) ≤ f x := by
  have h := apply_eulerStep_sub_le hf hL η x
  have hfac : 0 ≤ 1 - ((L : ℝ) * η) / 2 := by linarith
  have hnonneg : 0 ≤ η * (1 - ((L : ℝ) * η) / 2) * ‖gradient f x‖ ^ 2 := by positivity
  linarith

end ProximalSubproblem

/-! ### 3. Continuation-Method Euler and EDM-Scaled Diffusion Trajectories -/

section DiffusionTrajectories

/-- Continuation-method proximal step `proxPoint (f tCurr) (tCurr - tNext) x` from noise level
`tCurr` to `tNext` on potential `f`, matching `x_{t_{i-1}} = prox_{Δt f_{t_i}}(x_{t_i})` with
`Δt = tCurr - tNext`. -/
noncomputable def continuationProxStep {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) : E :=
  proxPoint (f tCurr) (tCurr - tNext) x

/-- Definitional unfolding of `continuationProxStep`. -/
theorem continuationProxStep_def {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    continuationProxStep f tCurr tNext x = proxPoint (f tCurr) (tCurr - tNext) x := rfl

/-- Evaluation of `continuationProxStep`. -/
@[simp]
theorem continuationProxStep_apply {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    continuationProxStep f tCurr tNext x = proxPoint (f tCurr) (tCurr - tNext) x := rfl

/-- Iterative trajectory of `continuationProxStep` along a time schedule `t : ℕ → ℝ`. -/
noncomputable def continuationProxIter {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => continuationProxStep f (t k) (t (k + 1)) (continuationProxIter f t x₀ k)

/-- Initial iterate of `continuationProxIter`. -/
@[simp]
theorem continuationProxIter_zero {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) :
    continuationProxIter f t x₀ 0 = x₀ := rfl

/-- Step recurrence of `continuationProxIter`. -/
theorem continuationProxIter_succ {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    continuationProxIter f t x₀ (k + 1) =
      continuationProxStep f (t k) (t (k + 1)) (continuationProxIter f t x₀ k) := rfl

/-- Expanded step evaluation of `continuationProxIter`. -/
@[simp]
theorem continuationProxIter_succ_apply {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    continuationProxIter f t x₀ (k + 1) =
      proxPoint (f (t k)) (t k - t (k + 1)) (continuationProxIter f t x₀ k) := rfl

/-- Continuation-method Euler step from noise level `tCurr` to `tNext` on potential `f`. -/
noncomputable def continuationEulerStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) : E :=
  eulerStep (f tCurr) (tCurr - tNext) x

/-- Definitional unfolding of `continuationEulerStep`. -/
theorem continuationEulerStep_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    continuationEulerStep f tCurr tNext x = eulerStep (f tCurr) (tCurr - tNext) x := rfl

/-- Evaluation of `continuationEulerStep`. -/
@[simp]
theorem continuationEulerStep_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    continuationEulerStep f tCurr tNext x = x - (tCurr - tNext) • gradient (f tCurr) x := rfl

/-- EDM-scaled Euler step `x + (tNext - tCurr) • (tCurr • gradient (f tCurr) x)` for the
probability-flow ODE `dx/dt = t • ∇ f_t(x)`. -/
noncomputable def edmScaledEulerStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) : E :=
  x + (tNext - tCurr) • (tCurr • gradient (f tCurr) x)

/-- Definitional unfolding of `edmScaledEulerStep`. -/
theorem edmScaledEulerStep_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    edmScaledEulerStep f tCurr tNext x =
      x + (tNext - tCurr) • (tCurr • gradient (f tCurr) x) := rfl

/-- Evaluation of `edmScaledEulerStep`. -/
@[simp]
theorem edmScaledEulerStep_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    edmScaledEulerStep f tCurr tNext x =
      x + (tNext - tCurr) • (tCurr • gradient (f tCurr) x) := rfl

/-- Iterative trajectory of `continuationEulerStep` along a time schedule `t : ℕ → ℝ`. -/
noncomputable def continuationEulerIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => continuationEulerStep f (t k) (t (k + 1)) (continuationEulerIter f t x₀ k)

/-- Initial iterate of `continuationEulerIter`. -/
@[simp]
theorem continuationEulerIter_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) :
    continuationEulerIter f t x₀ 0 = x₀ := rfl

/-- Step recurrence of `continuationEulerIter`. -/
theorem continuationEulerIter_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    continuationEulerIter f t x₀ (k + 1) =
      continuationEulerStep f (t k) (t (k + 1)) (continuationEulerIter f t x₀ k) := rfl

/-- Expanded step evaluation of `continuationEulerIter`. -/
@[simp]
theorem continuationEulerIter_succ_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    continuationEulerIter f t x₀ (k + 1) =
      continuationEulerIter f t x₀ k -
        (t k - t (k + 1)) • gradient (f (t k)) (continuationEulerIter f t x₀ k) := rfl

/-- Iterative trajectory of `edmScaledEulerStep` along a time schedule `t : ℕ → ℝ`. -/
noncomputable def edmScaledEulerIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => edmScaledEulerStep f (t k) (t (k + 1)) (edmScaledEulerIter f t x₀ k)

/-- Initial iterate of `edmScaledEulerIter`. -/
@[simp]
theorem edmScaledEulerIter_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) :
    edmScaledEulerIter f t x₀ 0 = x₀ := rfl

/-- Step recurrence of `edmScaledEulerIter`. -/
theorem edmScaledEulerIter_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    edmScaledEulerIter f t x₀ (k + 1) =
      edmScaledEulerStep f (t k) (t (k + 1)) (edmScaledEulerIter f t x₀ k) := rfl

/-- Expanded step evaluation of `edmScaledEulerIter`. -/
@[simp]
theorem edmScaledEulerIter_succ_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    edmScaledEulerIter f t x₀ (k + 1) =
      edmScaledEulerIter f t x₀ k +
        (t (k + 1) - t k) • (t k • gradient (f (t k)) (edmScaledEulerIter f t x₀ k)) := rfl

/-- `edmScaledEulerStep` equals `eulerStep` on `f tCurr` with effective step size
`(tCurr - tNext) * tCurr`. -/
theorem edmScaledEulerStep_eq_eulerStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    edmScaledEulerStep f tCurr tNext x = eulerStep (f tCurr) ((tCurr - tNext) * tCurr) x := by
  simp only [edmScaledEulerStep_apply, eulerStep_apply]
  module

/-- Algorithm 1 noise-prediction parameterization (`∇ f_{tCurr}(x) = -ε_θ(x, tCurr) / tCurr`)
for `continuationEulerStep` when `tCurr ≠ 0`. -/
theorem continuationEulerStep_of_eps_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (eps : E → ℝ → E) {tCurr : ℝ} (ht : tCurr ≠ 0)
    (tNext : ℝ) (x : E)
    (heps : gradient (f tCurr) x = -(1 / tCurr) • eps x tCurr) :
    continuationEulerStep f tCurr tNext x =
      x + ((tCurr - tNext) / tCurr) • eps x tCurr := by
  rw [continuationEulerStep_apply, heps, smul_smul, mul_neg, neg_smul, sub_neg_eq_add]
  have hcoeff : (tCurr - tNext) * (1 / tCurr) = (tCurr - tNext) / tCurr := by field_simp [ht]
  rw [hcoeff]

/-- Algorithm 1 noise-prediction parameterization (`∇ f_{tCurr}(x) = -ε_θ(x, tCurr) / tCurr`)
for `edmScaledEulerStep` when `tCurr ≠ 0`, recovering the probability-flow ODE Euler update
`x - (tNext - tCurr) • eps x tCurr` (`dx/dt = -ε_θ(x, t)`). -/
theorem edmScaledEulerStep_of_eps_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (eps : E → ℝ → E) {tCurr : ℝ} (ht : tCurr ≠ 0)
    (tNext : ℝ) (x : E)
    (heps : gradient (f tCurr) x = -(1 / tCurr) • eps x tCurr) :
    edmScaledEulerStep f tCurr tNext x =
      x - (tNext - tCurr) • eps x tCurr := by
  rw [edmScaledEulerStep_apply, heps, smul_smul, smul_smul]
  have hcoeff : (tNext - tCurr) * tCurr * -(1 / tCurr) = -(tNext - tCurr) := by
    field_simp [ht]
  rw [hcoeff, neg_smul, ← sub_eq_add_neg]

/-- `continuationEulerStep` on the `s`-scaled potential `s ↦ s * f s` equals
`edmScaledEulerStep f`. -/
theorem continuationEulerStep_eq_edmScaledEulerStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (tCurr tNext : ℝ) (x : E) :
    continuationEulerStep (fun s y ↦ s * f s y) tCurr tNext x =
      edmScaledEulerStep f tCurr tNext x := by
  have hgrad : gradient (fun y ↦ tCurr * f tCurr y) x = tCurr • gradient (f tCurr) x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := f tCurr) (x := x) tCurr
  simp only [continuationEulerStep_apply, edmScaledEulerStep_apply, hgrad]
  module

/-- When `tCurr ≠ 0`, `edmScaledEulerStep` on `s ↦ (1 / s) * f s` equals
`continuationEulerStep f`. -/
theorem edmScaledEulerStep_inv_eq_continuationEulerStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) {tCurr : ℝ} (ht : tCurr ≠ 0) (tNext : ℝ) (x : E) :
    edmScaledEulerStep (fun s y ↦ (1 / s) * f s y) tCurr tNext x =
      continuationEulerStep f tCurr tNext x := by
  have hgrad : gradient (fun y ↦ (1 / tCurr) * f tCurr y) x =
      (1 / tCurr) • gradient (f tCurr) x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := f tCurr) (x := x) (1 / tCurr)
  simp only [edmScaledEulerStep_apply, continuationEulerStep_apply, hgrad, smul_smul,
    mul_one_div_cancel ht, one_smul]
  module

/-- When `tCurr ≠ 0` and `tCurr - tNext = Δt * tCurr`, `continuationEulerStep` on
`s ↦ (1 / s) * f s` reduces to `eulerStep (f tCurr) Δt x`. -/
theorem continuationEulerStep_inv_eq_eulerStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) {tCurr tNext Δt : ℝ} (ht : tCurr ≠ 0)
    (hstep : tCurr - tNext = Δt * tCurr) (x : E) :
    continuationEulerStep (fun s y ↦ (1 / s) * f s y) tCurr tNext x =
      eulerStep (f tCurr) Δt x := by
  have hgrad : gradient (fun y ↦ (1 / tCurr) * f tCurr y) x =
      (1 / tCurr) • gradient (f tCurr) x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := f tCurr) (x := x) (1 / tCurr)
  simp only [continuationEulerStep_apply, eulerStep_apply, hgrad, smul_smul, hstep]
  have hcoeff : Δt * tCurr * (1 / tCurr) = Δt := by field_simp [ht]
  rw [hcoeff]

/-- Trajectory equivalence between `continuationEulerIter` on `s ↦ s * f s` and
`edmScaledEulerIter f`. -/
theorem continuationEulerIter_eq_edmScaledEulerIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) (t : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    continuationEulerIter (fun s y ↦ s * f s y) t x₀ k =
      edmScaledEulerIter f t x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [continuationEulerIter_succ, edmScaledEulerIter_succ, ih,
      continuationEulerStep_eq_edmScaledEulerStep]

/-- Trajectory equivalence between `edmScaledEulerIter` on `s ↦ (1 / s) * f s` and
`continuationEulerIter f` when all schedule times are nonzero. -/
theorem edmScaledEulerIter_inv_eq_continuationEulerIter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → ℝ) {t : ℕ → ℝ} (ht : ∀ j, t j ≠ 0) (x₀ : E) (k : ℕ) :
    edmScaledEulerIter (fun s y ↦ (1 / s) * f s y) t x₀ k =
      continuationEulerIter f t x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [edmScaledEulerIter_succ, continuationEulerIter_succ, ih,
      edmScaledEulerStep_inv_eq_continuationEulerStep f (ht k)]

/-- Single-step `O((tCurr - tNext) ^ 2)` approximation bound between `continuationProxStep`
and `continuationEulerStep` when `∇ (f tCurr)` is `L`-Lipschitz, `0 < tCurr - tNext`, and
`(L : ℝ) * (tCurr - tNext) < 1`. -/
theorem norm_continuationProxStep_sub_continuationEulerStep_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → ℝ} {L : ℝ≥0} {tCurr tNext : ℝ}
    (hf : ∀ u, DifferentiableAt ℝ (f tCurr) u) (hL : LipschitzWith L (gradient (f tCurr)))
    (ht : 0 < tCurr - tNext) (hLt : (L : ℝ) * (tCurr - tNext) < 1) (x : E) :
    ‖continuationProxStep f tCurr tNext x - continuationEulerStep f tCurr tNext x‖ ≤
      ((L : ℝ) * (tCurr - tNext) ^ 2 / (1 - (L : ℝ) * (tCurr - tNext))) *
        ‖gradient (f tCurr) x‖ := by
  rw [continuationProxStep_def, continuationEulerStep_def]
  exact norm_proxPoint_sub_eulerStep_le hf hL ht hLt x

/-- Proximal approximation error bound for an EDM-scaled Euler step with effective step size
`η = (tCurr - tNext) * tCurr`. -/
theorem norm_proxPoint_sub_edmScaledEulerStep_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℝ → E → ℝ} {L : ℝ≥0} {tCurr tNext : ℝ}
    (hf : ∀ u, DifferentiableAt ℝ (f tCurr) u) (hL : LipschitzWith L (gradient (f tCurr)))
    (hη : 0 < (tCurr - tNext) * tCurr)
    (hLη : (L : ℝ) * ((tCurr - tNext) * tCurr) < 1) (x : E) :
    ‖proxPoint (f tCurr) ((tCurr - tNext) * tCurr) x - edmScaledEulerStep f tCurr tNext x‖ ≤
      ((L : ℝ) * ((tCurr - tNext) * tCurr) ^ 2 /
        (1 - (L : ℝ) * ((tCurr - tNext) * tCurr))) * ‖gradient (f tCurr) x‖ := by
  rw [edmScaledEulerStep_eq_eulerStep]
  exact norm_proxPoint_sub_eulerStep_le hf hL hη hLη x

end DiffusionTrajectories

/-! ### 4. Non-Vacuity and Step-Size Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on a non-degenerate quadratic objective `f y = (1 / 2) * ‖y‖ ^ 2 -
⟪c, y⟫_ℝ` with `c ≠ 0` and step size `η = 1 / 2`: `proxPoint` and `eulerStep` are distinct and
satisfy the `O(η^2)` approximation bound. -/
theorem proxSubproblem_nonvacuous_witness :
    let f : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ 2 - y
    proxPoint f (1 / 2) 0 = 1 / 3 ∧
      eulerStep f (1 / 2) 0 = 1 / 2 ∧
      ‖proxPoint f (1 / 2) 0 - eulerStep f (1 / 2) 0‖ = 1 / 6 := by
  intro f
  have hf : ∀ u : ℝ, DifferentiableAt ℝ f u := fun u ↦ by
    change DifferentiableAt ℝ (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 - y) u
    fun_prop
  have hgrad : ∀ u : ℝ, gradient f u = u - 1 := fun u ↦ by
    rw [gradient_eq_deriv']
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
    have hd : HasDerivAt f ((1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1)) - 1) u :=
      h1.sub (hasDerivAt_id u)
    rw [hd.deriv]
    ring
  have hL : LipschitzWith 1 (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [hgrad u, hgrad v, Real.dist_eq, Real.dist_eq]
    norm_num
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hLη : ((1 : ℝ≥0) : ℝ) * (1 / 2) < 1 := by norm_num
  have hprox : proxPoint f (1 / 2) 0 = 1 / 3 := by
    rw [proxPoint_eq_iff_of_lipschitzGrad hf hL hη hLη, hgrad (1 / 3)]
    norm_num
  have heuler : eulerStep f (1 / 2) 0 = 1 / 2 := by
    rw [eulerStep_apply, hgrad 0]
    norm_num
  refine ⟨hprox, heuler, ?_⟩
  rw [hprox, heuler, Real.norm_eq_abs]
  norm_num

/-- Sharpness counterexample for `(L : ℝ) * η > 1`: for `f y = -y ^ 2` (`2`-Lipschitz gradient)
and `η = 1` (`L * η = 2 > 1`), `yStar = 0` solves the stationarity equation
`yStar = 0 - 1 • gradient f yStar`, yet `0` is neither a local nor a global minimizer of
`proxSubproblem f 1 0`. -/
theorem not_isLocalMin_proxSubproblem_of_stepSize_gt :
    let f : ℝ → ℝ := fun y ↦ -y ^ 2
    (0 : ℝ) = 0 - (1 : ℝ) • gradient f 0 ∧
      ¬ IsLocalMin (proxSubproblem f 1 0) 0 ∧
      ¬ IsMinOn (proxSubproblem f 1 0) Set.univ 0 := by
  intro f
  have hgrad0 : gradient f 0 = 0 := by
    rw [gradient_eq_deriv']
    have hd : HasDerivAt f (-((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).neg
    rw [hd.deriv]
    norm_num
  have hval : ∀ y : ℝ, proxSubproblem f 1 0 y = -(1 / 2 : ℝ) * y ^ 2 := fun y ↦ by
    simp only [proxSubproblem_apply, f, sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨by simp [hgrad0], fun hloc ↦ ?_, fun hmin ↦ ?_⟩
  · rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
    obtain ⟨δ, hδ, hle⟩ := hloc
    have hy : dist (δ / 2) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have h1 := hle hy
    rw [hval 0, hval (δ / 2)] at h1
    have hsq : 0 < (δ / 2) ^ 2 := sq_pos_of_pos (by positivity)
    linarith
  · have h1 : proxSubproblem f 1 0 0 ≤ proxSubproblem f 1 0 1 := hmin (Set.mem_univ (1 : ℝ))
    rw [hval 0, hval 1] at h1
    norm_num at h1

/-- Sharpness counterexample at the boundary `(L : ℝ) * η = 1`: for `f y = -y ^ 2`
(`2`-Lipschitz gradient) and `η = 1 / 2` (`L * η = 1`), `proxSubproblem f (1 / 2) 0` is convex
and every point is a global minimizer, so strict convexity and uniqueness fail. -/
theorem not_strictConvexOn_proxSubproblem_of_stepSize_eq :
    let f : ℝ → ℝ := fun y ↦ -y ^ 2
    ConvexOn ℝ Set.univ (proxSubproblem f (1 / 2) 0) ∧
      ¬ StrictConvexOn ℝ Set.univ (proxSubproblem f (1 / 2) 0) ∧
      IsMinOn (proxSubproblem f (1 / 2) 0) Set.univ 0 ∧
      IsMinOn (proxSubproblem f (1 / 2) 0) Set.univ 1 := by
  intro f
  have hzero : proxSubproblem f (1 / 2) 0 = fun _ : ℝ ↦ 0 := by
    ext y
    simp only [proxSubproblem_apply, f, sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  rw [hzero]
  refine ⟨convexOn_const 0 convex_univ, fun hsconv ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have h := hsconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  norm_num at h

/-- Concrete counterexample on `ℝ` (`tCurr = 2`, `tNext = 1`) showing that
`continuationEulerStep f 2 1 x ≠ edmScaledEulerStep f 2 1 x`, illustrating why rescaling
`s ↦ s * f s` in `continuationEulerStep_eq_edmScaledEulerStep` is needed when `tCurr ≠ 1`. -/
theorem exists_continuationEulerStep_ne_edmScaledEulerStep :
    ∃ (f : ℝ → ℝ → ℝ) (x : ℝ),
      continuationEulerStep f 2 1 x ≠ edmScaledEulerStep f 2 1 x := by
  refine ⟨fun _ y ↦ y, 0, ?_⟩
  have hgrad : gradient (fun y : ℝ ↦ y) 0 = 1 := by
    rw [gradient_eq_deriv']
    exact (hasDerivAt_id (0 : ℝ)).deriv
  rw [continuationEulerStep_apply, edmScaledEulerStep_apply, hgrad]
  norm_num

end Witnesses

end Papers.arxiv_2507_12201
