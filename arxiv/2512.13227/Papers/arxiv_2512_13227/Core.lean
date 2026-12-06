module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Abdurakhmon Sadiev, Yury
   Demidovich, Peter Richtárik, "Better LMO-based Momentum Methods with Second-Order
   Information", arXiv:2512.13227 (v1), https://arxiv.org/abs/2512.13227. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.NormedRelaxedSmoothness
public import PaperLib.Optimization.FirstOrder.MeanSquaredSmoothness
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Variance

/-!
# Shared Core Framework for LMO-Based Second-Order Momentum Methods

Probabilistic, geometric, and analytic core for LMO momentum methods under relaxed smoothness
for `arXiv:2512.13227v1`.

## Main declarations

* Assumptions & norm comparison: `IsUnbiasedBoundedVarGrad`, `IsUnbiasedBoundedVarHessian`,
  `IsBoundedBelowBy`, `IsNormComparison`.
* Adapted i.i.d. sampling & Carathéodory freezing: `IsIndependentSampleSeq`,
  `condExp_independent_eval_ae_eq`, `caratheodory_freezing_L2`, `exists_independentSampleSeq`.
* LMO descent & rate aggregation: `IsLmoStep`, `IsMeasurableLmo`, `descentCoeff`,
  `lmo_one_step_descent`, `lmo_sum_descent_le`, `lmo_expected_sum_descent_le`,
  `minExpectedGradNorm`, `continuous_gradient_of_isRelaxedGradLipschitz`,
  `norm_dualOfInner_gradient_iterate_le`.
* Linear unrolling & martingale bounds: `prodOneSub`, `error_unroll`,
  `expected_norm_weighted_mds_le`, `expected_norm_peelback_mds_le`.
* Nonconvex witness: `welschTerm`, `logisticWitnessVec`, `logisticWelschSample`,
  `fairBoolMeasure`, `logisticWelschObj`, `exists_logisticWelsch_witness`.

## Source correspondence

* Eq. (1) (`L216`): stochastic objective setup and `logisticWelschObj`.
* Assumption 1 (`L225`): `IsUnbiasedBoundedVarGrad`,
  `IsUnbiasedBoundedVarHessian`.
* Assumption 2 (`L241`): `IsBoundedBelowBy`.
* Eq. (2) (`L273`): `IsNormComparison`.
* Eq. (8) (`L719`): `lmo_sum_descent_le`, `lmo_expected_sum_descent_le`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_13227

open Filter MeasureTheory NonsmoothOptimization Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Problem Assumptions & Norm Comparison -/

section Assumptions
variable {Ξ E : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Unbiased stochastic gradient `∇ f_ξ(x)` with continuous sample gradients, variance `≤ σ_g²`. -/
@[expose, nolint defsWithUnderscore]
def IsUnbiasedBoundedVarGrad (μD : Measure Ξ) (f : E → ℝ) (f_ξ : Ξ → E → ℝ)
    (σ_g : ℝ) : Prop :=
  0 ≤ σ_g ∧ (∀ ξ, Continuous (gradient (f_ξ ξ))) ∧
  (∀ x, AEStronglyMeasurable (fun ξ ↦ gradient (f_ξ ξ) x) μD) ∧
  (∀ x, Integrable (fun ξ ↦ gradient (f_ξ ξ) x) μD) ∧
  (∀ x, ∫ ξ, gradient (f_ξ ξ) x ∂μD = gradient f x) ∧
  (∀ x, Integrable (fun ξ ↦ ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2) μD) ∧
  (∀ x, ∫ ξ, ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2 ∂μD ≤ σ_g ^ 2)
theorem isUnbiasedBoundedVarGrad_def (μD : Measure Ξ) (f : E → ℝ) (f_ξ : Ξ → E → ℝ) (σ_g : ℝ) :
    IsUnbiasedBoundedVarGrad μD f f_ξ σ_g = (0 ≤ σ_g ∧ (∀ ξ, Continuous (gradient (f_ξ ξ))) ∧
      (∀ x, AEStronglyMeasurable (fun ξ ↦ gradient (f_ξ ξ) x) μD) ∧
      (∀ x, Integrable (fun ξ ↦ gradient (f_ξ ξ) x) μD) ∧ (∀ x, ∫ ξ, gradient (f_ξ ξ) x ∂μD =
        gradient f x) ∧ (∀ x, Integrable (fun ξ ↦ ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2) μD) ∧
      (∀ x, ∫ ξ, ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2 ∂μD ≤ σ_g ^ 2)) := rfl
@[simp, grind =] theorem isUnbiasedBoundedVarGrad_iff {μD : Measure Ξ} {f : E → ℝ}
    {f_ξ : Ξ → E → ℝ} {σ_g : ℝ} : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g ↔
      0 ≤ σ_g ∧ (∀ ξ, Continuous (gradient (f_ξ ξ))) ∧
      (∀ x, AEStronglyMeasurable (fun ξ ↦ gradient (f_ξ ξ) x) μD) ∧
      (∀ x, Integrable (fun ξ ↦ gradient (f_ξ ξ) x) μD) ∧
      (∀ x, ∫ ξ, gradient (f_ξ ξ) x ∂μD = gradient f x) ∧
      (∀ x, Integrable (fun ξ ↦ ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2) μD) ∧
      (∀ x, ∫ ξ, ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2 ∂μD ≤ σ_g ^ 2) := Iff.rfl
section GradProj
variable {μD : Measure Ξ} {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {σ : ℝ}
  (h : IsUnbiasedBoundedVarGrad μD f f_ξ σ)
include h
theorem IsUnbiasedBoundedVarGrad.nonneg : 0 ≤ σ := h.1
theorem IsUnbiasedBoundedVarGrad.continuous_grad (ξ : Ξ) :
    Continuous (gradient (f_ξ ξ)) := h.2.1 ξ
theorem IsUnbiasedBoundedVarGrad.aestronglyMeasurable (x : E) :
    AEStronglyMeasurable (fun ξ ↦ gradient (f_ξ ξ) x) μD := h.2.2.1 x
theorem IsUnbiasedBoundedVarGrad.integrable (x : E) :
    Integrable (fun ξ ↦ gradient (f_ξ ξ) x) μD := h.2.2.2.1 x
theorem IsUnbiasedBoundedVarGrad.unbiased (x : E) :
    ∫ ξ, gradient (f_ξ ξ) x ∂μD = gradient f x := h.2.2.2.2.1 x
theorem IsUnbiasedBoundedVarGrad.integrable_sq_sub (x : E) :
    Integrable (fun ξ ↦ ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2) μD := h.2.2.2.2.2.1 x
theorem IsUnbiasedBoundedVarGrad.var_le (x : E) :
    ∫ ξ, ‖gradient (f_ξ ξ) x - gradient f x‖ ^ 2 ∂μD ≤ σ ^ 2 := h.2.2.2.2.2.2 x
end GradProj
/-- Unbiased stochastic Hessian `∇² f_ξ(x) w` with operator variance `≤ σ_H² ‖w‖²`. -/
@[expose, nolint defsWithUnderscore]
def IsUnbiasedBoundedVarHessian (μD : Measure Ξ) (f : E → ℝ) (f_ξ : Ξ → E → ℝ)
    (σ_H : ℝ) : Prop :=
  0 ≤ σ_H ∧ (∀ ξ, Continuous (TauCeti.hessianOperator (f_ξ ξ))) ∧
  (∀ x w, Integrable (fun ξ ↦ TauCeti.hessianOperator (f_ξ ξ) x w) μD) ∧
  (∀ x w, ∫ ξ, TauCeti.hessianOperator (f_ξ ξ) x w ∂μD = TauCeti.hessianOperator f x w) ∧
  (∀ x w, Integrable (fun ξ ↦ ‖(TauCeti.hessianOperator (f_ξ ξ) x -
    TauCeti.hessianOperator f x) w‖ ^ 2) μD) ∧ (∀ x w, ∫ ξ, ‖(TauCeti.hessianOperator (f_ξ ξ) x -
    TauCeti.hessianOperator f x) w‖ ^ 2 ∂μD ≤ σ_H ^ 2 * ‖w‖ ^ 2)
theorem isUnbiasedBoundedVarHessian_def (μD : Measure Ξ) (f : E → ℝ) (f_ξ : Ξ → E → ℝ)
    (σ_H : ℝ) : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H = (0 ≤ σ_H ∧ (∀ ξ, Continuous
      (TauCeti.hessianOperator (f_ξ ξ))) ∧ (∀ x w, Integrable (fun ξ ↦ TauCeti.hessianOperator
        (f_ξ ξ) x w) μD) ∧ (∀ x w, ∫ ξ, TauCeti.hessianOperator (f_ξ ξ) x w ∂μD =
        TauCeti.hessianOperator f x w) ∧ (∀ x w, Integrable (fun ξ ↦ ‖(TauCeti.hessianOperator
          (f_ξ ξ) x - TauCeti.hessianOperator f x) w‖ ^ 2) μD) ∧ (∀ x w, ∫ ξ,
          ‖(TauCeti.hessianOperator (f_ξ ξ) x - TauCeti.hessianOperator f x) w‖ ^ 2 ∂μD ≤
          σ_H ^ 2 * ‖w‖ ^ 2)) := rfl
@[simp, grind =] theorem isUnbiasedBoundedVarHessian_iff {μD : Measure Ξ} {f : E → ℝ}
    {f_ξ : Ξ → E → ℝ} {σ_H : ℝ} : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H ↔ 0 ≤ σ_H ∧
      (∀ ξ, Continuous (TauCeti.hessianOperator (f_ξ ξ))) ∧ (∀ x w, Integrable (fun ξ ↦
        TauCeti.hessianOperator (f_ξ ξ) x w) μD) ∧ (∀ x w, ∫ ξ, TauCeti.hessianOperator
        (f_ξ ξ) x w ∂μD = TauCeti.hessianOperator f x w) ∧ (∀ x w, Integrable (fun ξ ↦
        ‖(TauCeti.hessianOperator (f_ξ ξ) x - TauCeti.hessianOperator f x) w‖ ^ 2) μD) ∧ (∀ x w,
        ∫ ξ, ‖(TauCeti.hessianOperator (f_ξ ξ) x - TauCeti.hessianOperator f x) w‖ ^ 2 ∂μD ≤
        σ_H ^ 2 * ‖w‖ ^ 2) := Iff.rfl
section HessProj
variable {μD : Measure Ξ} {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {σ : ℝ}
  (h : IsUnbiasedBoundedVarHessian μD f f_ξ σ)
include h
theorem IsUnbiasedBoundedVarHessian.nonneg : 0 ≤ σ := h.1
theorem IsUnbiasedBoundedVarHessian.continuous_hessian (ξ : Ξ) :
    Continuous (TauCeti.hessianOperator (f_ξ ξ)) := h.2.1 ξ
theorem IsUnbiasedBoundedVarHessian.integrable (x w : E) :
    Integrable (fun ξ ↦ TauCeti.hessianOperator (f_ξ ξ) x w) μD := h.2.2.1 x w
theorem IsUnbiasedBoundedVarHessian.unbiased (x w : E) :
    ∫ ξ, TauCeti.hessianOperator (f_ξ ξ) x w ∂μD = TauCeti.hessianOperator f x w := h.2.2.2.1 x w
theorem IsUnbiasedBoundedVarHessian.integrable_sq_sub (x w : E) : Integrable (fun ξ ↦
    ‖(TauCeti.hessianOperator (f_ξ ξ) x - TauCeti.hessianOperator f x) w‖ ^ 2) μD :=
  h.2.2.2.2.1 x w
theorem IsUnbiasedBoundedVarHessian.var_le (x w : E) :
    ∫ ξ, ‖(TauCeti.hessianOperator (f_ξ ξ) x - TauCeti.hessianOperator f x) w‖ ^ 2 ∂μD ≤
      σ ^ 2 * ‖w‖ ^ 2 := h.2.2.2.2.2 x w
end HessProj
end Assumptions
section LowerBound
variable {E : Type*}
/-- Uniform lower bound condition `f_inf ≤ f x` for all `x`. -/
@[expose, nolint defsWithUnderscore]
def IsBoundedBelowBy (f : E → ℝ) (f_inf : ℝ) : Prop := ∀ x : E, f_inf ≤ f x
theorem isBoundedBelowBy_def (f : E → ℝ) (f_inf : ℝ) :
    IsBoundedBelowBy f f_inf = ∀ x : E, f_inf ≤ f x := rfl
@[simp, grind =] theorem isBoundedBelowBy_iff {f : E → ℝ} {f_inf : ℝ} :
    IsBoundedBelowBy f f_inf ↔ ∀ x : E, f_inf ≤ f x := Iff.rfl
theorem IsBoundedBelowBy.le {f : E → ℝ} {f_inf : ℝ} (h : IsBoundedBelowBy f f_inf) (x : E) :
    f_inf ≤ f x := h x
end LowerBound
section NormComparison
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Norm-comparison constants between the Euclidean norm, `‖e x‖`, and `‖dualOfInner e x‖`. -/
@[expose, nolint defsWithUnderscore]
def IsNormComparison (e : E ≃L[ℝ] F) (ρ₁ ρ₂ θ₁ θ₂ : ℝ) : Prop :=
  0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < θ₁ ∧ 0 < θ₂ ∧ (∀ x : E, ρ₁ * ‖x‖ ≤ ‖dualOfInner e x‖ ∧
    ‖dualOfInner e x‖ ≤ ρ₂ * ‖x‖) ∧ (∀ x : E, θ₁ * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ θ₂ * ‖x‖)
theorem isNormComparison_def (e : E ≃L[ℝ] F) (ρ₁ ρ₂ θ₁ θ₂ : ℝ) :
    IsNormComparison e ρ₁ ρ₂ θ₁ θ₂ = (0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
      (∀ x : E, ρ₁ * ‖x‖ ≤ ‖dualOfInner e x‖ ∧ ‖dualOfInner e x‖ ≤ ρ₂ * ‖x‖) ∧
      (∀ x : E, θ₁ * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ θ₂ * ‖x‖)) := rfl
@[simp, grind =] theorem isNormComparison_iff {e : E ≃L[ℝ] F} {ρ₁ ρ₂ θ₁ θ₂ : ℝ} :
    IsNormComparison e ρ₁ ρ₂ θ₁ θ₂ ↔ 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
      (∀ x : E, ρ₁ * ‖x‖ ≤ ‖dualOfInner e x‖ ∧ ‖dualOfInner e x‖ ≤ ρ₂ * ‖x‖) ∧
      (∀ x : E, θ₁ * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ θ₂ * ‖x‖) := Iff.rfl
section NormCompProj
variable {e : E ≃L[ℝ] F} {ρ₁ ρ₂ θ₁ θ₂ : ℝ} (h : IsNormComparison e ρ₁ ρ₂ θ₁ θ₂)
include h
theorem IsNormComparison.rho_low_pos : 0 < ρ₁ := h.1
theorem IsNormComparison.rho_high_pos : 0 < ρ₂ := h.2.1
theorem IsNormComparison.theta_low_pos : 0 < θ₁ := h.2.2.1
theorem IsNormComparison.theta_high_pos : 0 < θ₂ := h.2.2.2.1
theorem IsNormComparison.rho_low_mul_le (x : E) :
    ρ₁ * ‖x‖ ≤ ‖dualOfInner e x‖ := (h.2.2.2.2.1 x).1
theorem IsNormComparison.dual_le_rho_high_mul (x : E) :
    ‖dualOfInner e x‖ ≤ ρ₂ * ‖x‖ := (h.2.2.2.2.1 x).2
theorem IsNormComparison.theta_low_mul_le (x : E) : θ₁ * ‖x‖ ≤ ‖e x‖ := (h.2.2.2.2.2 x).1
theorem IsNormComparison.primal_le_theta_high_mul (x : E) : ‖e x‖ ≤ θ₂ * ‖x‖ := (h.2.2.2.2.2 x).2
theorem IsNormComparison.norm_le_dual_div (x : E) : ‖x‖ ≤ ‖dualOfInner e x‖ / ρ₁ :=
  (le_div_iff₀ h.rho_low_pos).mpr ((mul_comm _ _).trans_le (h.rho_low_mul_le x))
theorem IsNormComparison.norm_sq_le_dual_sq_div (x : E) :
    ‖x‖ ^ 2 ≤ ‖dualOfInner e x‖ ^ 2 / ρ₁ ^ 2 := by
  simpa [sq, div_mul_div_comm] using mul_self_le_mul_self (norm_nonneg x) (h.norm_le_dual_div x)
theorem IsNormComparison.norm_le_primal_div (x : E) : ‖x‖ ≤ ‖e x‖ / θ₁ :=
  (le_div_iff₀ h.theta_low_pos).mpr ((mul_comm _ _).trans_le (h.theta_low_mul_le x))
theorem IsNormComparison.norm_sq_le_primal_sq_div (x : E) : ‖x‖ ^ 2 ≤ ‖e x‖ ^ 2 / θ₁ ^ 2 := by
  simpa [sq, div_mul_div_comm] using mul_self_le_mul_self (norm_nonneg x) (h.norm_le_primal_div x)
theorem IsNormComparison.rho_le [Nontrivial E] : ρ₁ ≤ ρ₂ := let ⟨x, hx⟩ := exists_ne (0 : E)
  le_of_mul_le_mul_right ((h.rho_low_mul_le x).trans (h.dual_le_rho_high_mul x))
    (norm_pos_iff.mpr hx)
theorem IsNormComparison.theta_le [Nontrivial E] : θ₁ ≤ θ₂ := let ⟨x, hx⟩ := exists_ne (0 : E)
  le_of_mul_le_mul_right ((h.theta_low_mul_le x).trans (h.primal_le_theta_high_mul x))
    (norm_pos_iff.mpr hx)
end NormCompProj
/-- Norm comparison constants `(1, 1, 1, 1)` for the identity equivalence `refl`. -/
theorem isNormComparison_refl : IsNormComparison (ContinuousLinearEquiv.refl ℝ E) 1 1 1 1 :=
  ⟨one_pos, one_pos, one_pos, one_pos, fun _ ↦ by simp [norm_dualOfInner_refl], fun _ ↦ by simp⟩
/-- Norm comparison constants derived from operator norms of a continuous linear equivalence. -/
theorem isNormComparison_of_equiv [Nontrivial E] (e : E ≃L[ℝ] F) :
    IsNormComparison e ‖(e : E →L[ℝ] F)‖⁻¹ ‖(e.symm : F →L[ℝ] E)‖
      ‖(e.symm : F →L[ℝ] E)‖⁻¹ ‖(e : E →L[ℝ] F)‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have he : 0 < ‖(e : E →L[ℝ] F)‖ := norm_pos_iff.mpr fun h0 ↦
    hx₀ (e.injective (by simpa using DFunLike.congr_fun h0 x₀))
  have hs : 0 < ‖(e.symm : F →L[ℝ] E)‖ := norm_pos_iff.mpr fun h0 ↦
    hx₀ (by simpa using DFunLike.congr_fun h0 (e x₀))
  exact ⟨inv_pos.mpr he, hs, inv_pos.mpr hs, he,
    fun x ↦ ⟨(inv_mul_le_iff₀ he).mpr (norm_le_opNorm_mul_dualOfInner e x),
      norm_dualOfInner_le e x⟩,
    fun x ↦ ⟨(inv_mul_le_iff₀ hs).mpr (norm_le_opNorm_symm_mul e x), (e : E →L[ℝ] F).le_opNorm x⟩⟩
end NormComparison

/-! ### Section 2: Independent Sample Sequences & Conditional Freezing -/

section Sampling
variable {Ω Ξ α G : Type*} {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]
/-- Adapted i.i.d. sample sequence: `ξ k` is `ℱ (k + 1)`-measurable, indep. of `ℱ k`, `~ μD`. -/
@[expose, nolint defsWithUnderscore]
def IsIndependentSampleSeq (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μD : Measure Ξ)
    (ξ : ℕ → Ω → Ξ) : Prop :=
  ∀ k : ℕ, Measurable[ℱ (k + 1)] (ξ k) ∧ Indep (ℱ k) (mΞ.comap (ξ k)) P ∧ Measure.map (ξ k) P = μD
theorem isIndependentSampleSeq_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μD : Measure Ξ)
    (ξ : ℕ → Ω → Ξ) : IsIndependentSampleSeq ℱ P μD ξ = ∀ k : ℕ, Measurable[ℱ (k + 1)] (ξ k) ∧
      Indep (ℱ k) (mΞ.comap (ξ k)) P ∧ Measure.map (ξ k) P = μD := rfl
@[simp, grind =] theorem isIndependentSampleSeq_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {μD : Measure Ξ} {ξ : ℕ → Ω → Ξ} : IsIndependentSampleSeq ℱ P μD ξ ↔ ∀ k : ℕ,
      Measurable[ℱ (k + 1)] (ξ k) ∧ Indep (ℱ k) (mΞ.comap (ξ k)) P ∧ Measure.map (ξ k) P = μD :=
  Iff.rfl
section SampleProj
variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {μD : Measure Ξ} {ξ : ℕ → Ω → Ξ}
  (h : IsIndependentSampleSeq ℱ P μD ξ)
include h
theorem IsIndependentSampleSeq.measurable_succ (k : ℕ) : Measurable[ℱ (k + 1)] (ξ k) := (h k).1
theorem IsIndependentSampleSeq.measurable (k : ℕ) :
    Measurable (ξ k) := (h k).1.mono (ℱ.le (k + 1)) le_rfl
theorem IsIndependentSampleSeq.indep (k : ℕ) : Indep (ℱ k) (mΞ.comap (ξ k)) P := (h k).2.1
theorem IsIndependentSampleSeq.map_eq (k : ℕ) : Measure.map (ξ k) P = μD := (h k).2.2
end SampleProj
/-- **Conditional freezing lemma**: `P[Φ (X, ξ k) | ℱ k] =ᵐ[P] fun ω ↦ ∫ z, Φ (X ω, z) ∂μD`. -/
theorem condExp_independent_eval_ae_eq [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {μD : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ) {k : ℕ} {X : Ω → α}
    (hX : Measurable[ℱ k] X) {Φ : α × Ξ → G} (hΦ : StronglyMeasurable Φ)
    (hint : Integrable (fun ω ↦ Φ (X ω, ξ k ω)) P) :
    P[fun ω ↦ Φ (X ω, ξ k ω) | ℱ k] =ᵐ[P] fun ω ↦ ∫ z, Φ (X ω, z) ∂μD := by
  simpa [hξ.map_eq k] using TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le k) hX (hξ.measurable k) (hξ.indep k).symm hΦ hint
/-- Almost-everywhere upper bound on conditional expectation via independent sample freezing. -/
theorem condExp_independent_eval_le_ae [MeasurableSpace α]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {μD : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ) {k : ℕ} {X : Ω → α}
    (hX : Measurable[ℱ k] X) {Φ : α × Ξ → ℝ} (hΦ : StronglyMeasurable Φ)
    (hint : Integrable (fun ω ↦ Φ (X ω, ξ k ω)) P) {ψ : α → ℝ}
    (hψ : ∀ a : α, ∫ z, Φ (a, z) ∂μD ≤ ψ a) :
    P[fun ω ↦ Φ (X ω, ξ k ω) | ℱ k] ≤ᵐ[P] fun ω ↦ ψ (X ω) :=
  (condExp_independent_eval_ae_eq hξ hX hΦ hint).mono fun ω hω ↦ hω.le.trans (hψ (X ω))
/-- Iterated expectation of `Φ (X, ξ k)` for an `ℱ k`-measurable `X` and independent `ξ k`. -/
theorem integral_independent_eval_eq [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {μD : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ) {k : ℕ} {X : Ω → α}
    (hX : Measurable[ℱ k] X) {Φ : α × Ξ → G} (hΦ : StronglyMeasurable Φ)
    (hint : Integrable (fun ω ↦ Φ (X ω, ξ k ω)) P) :
    ∫ ω, Φ (X ω, ξ k ω) ∂P = ∫ ω, (∫ z, Φ (X ω, z) ∂μD) ∂P :=
  (integral_condExp (ℱ.le k)).symm.trans
    (integral_congr_ae (condExp_independent_eval_ae_eq hξ hX hΦ hint))
/-- Canonical infinite-product realization of `IsIndependentSampleSeq`. -/
theorem exists_independentSampleSeq (μD : Measure Ξ) [IsProbabilityMeasure μD] :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Ξ))) (P : Measure (ℕ → Ξ)),
      IsProbabilityMeasure P ∧ IsIndependentSampleSeq ℱ P μD (fun k (ω : ℕ → Ξ) ↦ ω k) := by
  let Z : ℕ → (ℕ → Ξ) → Ξ := fun k ω ↦ ω k
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Ξ)) :=
    { seq := fun n ↦ TauCeti.Probability.blockSigma Z (Set.Iio n)
      mono' := fun _ _ hmn ↦ TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hmn)
      le' := fun n ↦ TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k }
  exact ⟨ℱ, Measure.infinitePi (fun _ ↦ μD), inferInstance, fun k ↦ ⟨
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
      (Set.mem_Iio.mpr (Nat.lt_succ_self k)),
    by simpa [ℱ, TauCeti.Probability.blockSigma_def] using
      TauCeti.Probability.indep_blockSigma_of_disjoint
        (iIndepFun_infinitePi fun _ ↦ measurable_id) (fun k ↦ measurable_pi_apply k)
        (by simp : Disjoint (Set.Iio k) ({k} : Set ℕ)),
    Measure.infinitePi_map_eval (μ := fun _ ↦ μD) k⟩⟩

private lemma aestronglyMeasurable_of_continuous_pointwise
    [TopologicalSpace α] [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup G] [CompleteSpace G] {μD : Measure Ξ}
    {g : Ξ → α → G} (hg_cont : ∀ ξ, Continuous (g ξ))
    (hg_meas : ∀ a : α, AEStronglyMeasurable (fun ξ ↦ g ξ a) μD) :
    ∃ Φ : α × Ξ → G, StronglyMeasurable Φ ∧ ∃ N : Set Ξ, MeasurableSet N ∧ μD N = 0 ∧
      ∀ ξ ∉ N, ∀ a : α, g ξ a = Φ (a, ξ) := by
  classical
  have h_id : StronglyMeasurable (id : α → α) := stronglyMeasurable_id
  let D : Set α := ⋃ n : ℕ, ↑(h_id.approx n).range
  have hD_cnt : D.Countable := Set.countable_iUnion fun n ↦ (Finset.countable_toSet _)
  have : Countable D := hD_cnt.to_subtype
  choose h hh_sm hh_ae using fun a : D ↦ hg_meas a.1
  have hae_all : ∀ᵐ ξ ∂μD, ∀ a : D, g ξ a.1 = h a ξ := ae_all_iff.mpr hh_ae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_all)
  let U : ℕ → α × Ξ → G := fun n p ↦
    if p.2 ∈ N then 0 else h ⟨h_id.approx n p.1,
      Set.mem_iUnion.mpr ⟨n, SimpleFunc.mem_range_self _ _⟩⟩ p.2
  have hU_sm : ∀ n, StronglyMeasurable (U n) := fun n ↦ by
    have hsub : StronglyMeasurable fun q : (h_id.approx n).range × Ξ ↦
        h ⟨q.1.1, Set.mem_iUnion.mpr ⟨n, q.1.2⟩⟩ q.2 :=
      stronglyMeasurable_uncurry_of_countable (ι := (h_id.approx n).range)
        fun i ↦ hh_sm ⟨i.1, Set.mem_iUnion.mpr ⟨n, i.2⟩⟩
    have hcomp_eq : (fun p : α × Ξ ↦
        h ⟨h_id.approx n p.1, Set.mem_iUnion.mpr ⟨n, SimpleFunc.mem_range_self _ _⟩⟩ p.2) =
        (fun q : (h_id.approx n).range × Ξ ↦
          h ⟨q.1.1, Set.mem_iUnion.mpr ⟨n, q.1.2⟩⟩ q.2) ∘
          fun p : α × Ξ ↦ (⟨h_id.approx n p.1, SimpleFunc.mem_range_self _ _⟩, p.2) := rfl
    have hcomp : StronglyMeasurable fun p : α × Ξ ↦
        h ⟨h_id.approx n p.1, Set.mem_iUnion.mpr ⟨n, SimpleFunc.mem_range_self _ _⟩⟩ p.2 := by
      rw [hcomp_eq]
      exact hsub.comp_measurable (Measurable.prodMk
        (((h_id.approx n).measurable.comp measurable_fst).subtype_mk) measurable_snd)
    exact .ite (measurable_snd hN_meas) stronglyMeasurable_const hcomp
  let C : Set (α × Ξ) := {p | CauchySeq (fun n ↦ U n p)}
  have hC_eq : C = ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m ≥ M,
      {p : α × Ξ | ‖U m p - U M p‖ < (1 : ℝ) / ((k : ℝ) + 1)} := by
    ext p; simp only [C, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Metric.cauchySeq_iff', dist_eq_norm]
    refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := h k
    exact ⟨M, fun m hm ↦ (hM m hm).trans hk⟩
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.biInter (Set.to_countable _) fun m _ ↦ ?_
    exact (((hU_sm m).sub (hU_sm M)).norm.measurable) measurableSet_Iio
  let Φm : ℕ → α × Ξ → G := fun n p ↦ if p ∈ C then U n p else 0
  let Φ : α × Ξ → G := fun p ↦ if p ∈ C then limUnder atTop (fun n ↦ U n p) else 0
  have hΦ_tendsto : Tendsto Φm atTop (𝓝 Φ) := by
    rw [tendsto_pi_nhds]; intro p; dsimp only [Φm, Φ]
    split_ifs with hp
    · exact hp.tendsto_limUnder
    · exact tendsto_const_nhds
  refine ⟨Φ, stronglyMeasurable_of_tendsto atTop
    (fun n ↦ (hU_sm n).ite hC_meas stronglyMeasurable_const) hΦ_tendsto, N, hN_meas, hN_zero, ?_⟩
  intro ξ hξN a
  have ha_mem : ∀ n : ℕ, U n (a, ξ) = g ξ (h_id.approx n a) := fun n ↦ by
    have hnot : ∀ b : D, g ξ b.1 = h b ξ := fun b ↦ by
      by_contra hne
      exact hξN (hN_sub fun hall ↦ hne (hall b))
    rw [show U n (a, ξ) = h ⟨h_id.approx n a,
        Set.mem_iUnion.mpr ⟨n, SimpleFunc.mem_range_self _ _⟩⟩ ξ from ite_eq_right_iff.mpr
        (fun hmem ↦ False.elim (hξN hmem))]
    exact (hnot ⟨h_id.approx n a, Set.mem_iUnion.mpr ⟨n, SimpleFunc.mem_range_self _ _⟩⟩).symm
  have hlim : Tendsto (fun n ↦ U n (a, ξ)) atTop (𝓝 (g ξ a)) := by
    simp_rw [ha_mem]; exact ((hg_cont ξ).tendsto a).comp (h_id.tendsto_approx a)
  have hpC : (a, ξ) ∈ C := hlim.cauchySeq
  have hΦ_eq : Φ (a, ξ) = limUnder atTop (fun n ↦ U n (a, ξ)) :=
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hpC))
  exact (hΦ_eq.trans (hlim.limUnder_eq)).symm

/-- **Carathéodory joint measurability**: a function continuous in `a : α` and
`AEStronglyMeasurable` in `ξ : Ξ` agrees `μD`-a.e. in `ξ` (uniformly for all `a`) with a
`StronglyMeasurable` map on `α × Ξ`. -/
theorem caratheodory_stronglyMeasurable_ae_eq
    [TopologicalSpace α] [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup G] [CompleteSpace G] {μD : Measure Ξ}
    {g : Ξ → α → G} (hg_cont : ∀ ξ, Continuous (g ξ))
    (hg_meas : ∀ a : α, AEStronglyMeasurable (fun ξ ↦ g ξ a) μD) :
    ∃ Φ : α × Ξ → G, StronglyMeasurable Φ ∧ ∀ᵐ ξ ∂μD, ∀ a : α, g ξ a = Φ (a, ξ) := by
  obtain ⟨Φ, hΦ, N, hN_meas, hN0, hN⟩ :=
    aestronglyMeasurable_of_continuous_pointwise hg_cont hg_meas
  refine ⟨Φ, hΦ, ?_⟩
  have hNc : Nᶜ ∈ ae μD := mem_ae_iff.mpr (by simpa using hN0)
  filter_upwards [hNc] with ξ hξ using hN ξ hξ

/-- **Carathéodory `L²` conditional freezing**: extracts a `StronglyMeasurable` surrogate `Φ`,
almost-everywhere equal along `(X ω, ξ k ω)`, in `L²(P)` with matching conditional expectation,
conditional second moment bounded by `ψ ∘ X`, and expected squared norm bound. -/
theorem caratheodory_freezing_L2
    [TopologicalSpace α] [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {μD : Measure Ξ}
    [IsProbabilityMeasure μD] {ξ : ℕ → Ω → Ξ} (hξ : IsIndependentSampleSeq ℱ P μD ξ)
    {k : ℕ} {X : Ω → α} (hX : Measurable[ℱ k] X) {g : Ξ → α → G}
    (hg_cont : ∀ ξ, Continuous (g ξ))
    (hg_meas : ∀ a : α, AEStronglyMeasurable (fun ξ ↦ g ξ a) μD)
    (hg_int_sq : ∀ a : α, Integrable (fun ξ ↦ ‖g ξ a‖ ^ 2) μD)
    {ψ : α → ℝ} (hψ_int : Integrable (fun ω ↦ ψ (X ω)) P)
    (hψ : ∀ a : α, ∫ z, ‖g z a‖ ^ 2 ∂μD ≤ ψ a) :
    ∃ Φ : α × Ξ → G, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ a : α, g (ξ k ω) a = Φ (a, ξ k ω)) ∧
      MemLp (fun ω ↦ Φ (X ω, ξ k ω)) 2 P ∧
      P[fun ω ↦ Φ (X ω, ξ k ω) | ℱ k] =ᵐ[P] (fun ω ↦ ∫ z, g z (X ω) ∂μD) ∧
      P[fun ω ↦ ‖Φ (X ω, ξ k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] (fun ω ↦ ψ (X ω)) ∧
      ∫ ω, ‖Φ (X ω, ξ k ω)‖ ^ 2 ∂P ≤ ∫ ω, ψ (X ω) ∂P := by
  obtain ⟨Φ, hΦ, N, hN_meas, hN_zero, hN⟩ :=
    aestronglyMeasurable_of_continuous_pointwise hg_cont hg_meas
  have hX' : Measurable X := hX.mono (ℱ.le k) le_rfl
  have hprod : P.map (fun ω ↦ (X ω, ξ k ω)) = (P.map X).prod μD := by
    simpa [Measure.restrict_univ, hξ.map_eq k] using
      TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
        (ℱ.le k) hX (hξ.measurable k) (hξ.indep k).symm MeasurableSet.univ
  have hNc_D : Nᶜ ∈ ae μD := mem_ae_iff.mpr (by simpa using hN_zero)
  have hae_z : ∀ a : α, (fun z ↦ Φ (a, z)) =ᵐ[μD] (fun z ↦ g z a) := fun a ↦ by
    filter_upwards [hNc_D] with z hz using (hN z hz a).symm
  have hae_ω : ∀ᵐ ω ∂P, ∀ a : α, g (ξ k ω) a = Φ (a, ξ k ω) := by
    have hP0 : P ((ξ k) ⁻¹' N) = 0 := by
      rw [← Measure.map_apply (hξ.measurable k) hN_meas, hξ.map_eq k, hN_zero]
    have hNc_P : ((ξ k) ⁻¹' N)ᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using hP0)
    filter_upwards [hNc_P] with ω hω using hN (ξ k ω) hω
  have hΦ_comp : StronglyMeasurable (fun ω ↦ Φ (X ω, ξ k ω)) :=
    hΦ.comp_measurable (hX'.prodMk (hξ.measurable k))
  have h_eLp_lt : ∫⁻ ω, ENNReal.ofReal (‖Φ (X ω, ξ k ω)‖ ^ 2) ∂P < ⊤ := by
    have hF_meas : Measurable (fun p : α × Ξ ↦ ENNReal.ofReal (‖Φ p‖ ^ 2)) :=
      (hΦ.norm.pow 2).measurable.ennreal_ofReal
    have hG_meas : Measurable (fun a : α ↦ ∫⁻ z : Ξ, ENNReal.ofReal (‖Φ (a, z)‖ ^ 2) ∂μD) :=
      hF_meas.lintegral_prod_right'
    rw [← lintegral_map hF_meas (hX'.prodMk (hξ.measurable k)), hprod,
      lintegral_prod _ hF_meas.aemeasurable, lintegral_map hG_meas hX']
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hψ_int.2
    have hae_en : (fun z ↦ ENNReal.ofReal (‖Φ (X ω, z)‖ ^ 2)) =ᵐ[μD]
        (fun z ↦ ENNReal.ofReal (‖g z (X ω)‖ ^ 2)) :=
      (hae_z (X ω)).mono fun z hz ↦ by simp [hz]
    rw [lintegral_congr_ae hae_en, ← ofReal_integral_eq_lintegral_ofReal (hg_int_sq (X ω))
      (.of_forall fun _ ↦ sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (hψ (X ω))).trans ?_
    change ENNReal.ofReal (ψ (X ω)) ≤ ‖ψ (X ω)‖ₑ
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hint_sq : Integrable (fun ω ↦ ‖Φ (X ω, ξ k ω)‖ ^ 2) P := by
    refine ⟨(hΦ_comp.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (‖Φ (X _, ξ k _)‖))] using
      h_eLp_lt
  have hmem : MemLp (fun ω ↦ Φ (X ω, ξ k ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hΦ_comp.aestronglyMeasurable).mpr hint_sq
  have hint_Φ : Integrable (fun ω ↦ Φ (X ω, ξ k ω)) P := hmem.integrable one_le_two
  have hce_g : P[fun ω ↦ Φ (X ω, ξ k ω) | ℱ k] =ᵐ[P] fun ω ↦ ∫ z, g z (X ω) ∂μD := by
    refine (condExp_independent_eval_ae_eq hξ hX hΦ hint_Φ).trans (.of_forall fun ω ↦ ?_)
    exact integral_congr_ae (hae_z (X ω))
  have hce_sq : P[fun ω ↦ ‖Φ (X ω, ξ k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ ψ (X ω) := by
    refine condExp_independent_eval_le_ae hξ hX (Φ := fun p ↦ ‖Φ p‖ ^ 2)
      (hΦ.norm.pow 2) hint_sq fun a ↦ ?_
    rw [integral_congr_ae ((hae_z a).mono fun z hz ↦ congr_arg (· ^ 2) (congr_arg norm hz))]
    exact hψ a
  have hint_le : ∫ ω, ‖Φ (X ω, ξ k ω)‖ ^ 2 ∂P ≤ ∫ ω, ψ (X ω) ∂P :=
    (integral_condExp (ℱ.le k)).symm.trans_le (integral_mono_ae integrable_condExp hψ_int hce_sq)
  exact ⟨Φ, hΦ, hae_ω, hmem, hce_g, hce_sq, hint_le⟩
end Sampling

/-! ### Section 3: LMO Momentum Steps & Step-1 Descent Inequality -/

section LmoSteps
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Single LMO momentum iterate update `x_next - x ∈ argmin_{‖e d‖ ≤ η} ⟪m, d⟫`. -/
@[expose, nolint defsWithUnderscore]
def IsLmoStep (e : E ≃L[ℝ] F) (η : ℝ) (x m x_next : E) : Prop :=
  IsLinearMinOracle {d : E | ‖e d‖ ≤ η} m (x_next - x)
theorem isLmoStep_def (e : E ≃L[ℝ] F) (η : ℝ) (x m x_next : E) :
    IsLmoStep e η x m x_next = IsLinearMinOracle {d : E | ‖e d‖ ≤ η} m (x_next - x) := rfl
@[simp, grind =] theorem isLmoStep_iff {e : E ≃L[ℝ] F} {η : ℝ} {x m x_next : E} :
    IsLmoStep e η x m x_next ↔ IsLinearMinOracle {d : E | ‖e d‖ ≤ η} m (x_next - x) := Iff.rfl
theorem IsLmoStep.norm_sub_le {e : E ≃L[ℝ] F} {η : ℝ} {x m x_next : E}
    (h : IsLmoStep e η x m x_next) : ‖e (x_next - x)‖ ≤ η := (isLinearMinOracle_iff.mp h).1
theorem IsLmoStep.inner_sub_eq {e : E ≃L[ℝ] F} {η : ℝ} (hη : 0 ≤ η) {x m x_next : E}
    (h : IsLmoStep e η x m x_next) : ⟪m, x_next - x⟫ = -η * ‖dualOfInner e m‖ :=
  (lmo_closedBall_preimage_inner_eq e hη h).2
/-- Measurable selection `lmo : E → E` of LMO over `{d | ‖e d‖ ≤ η}`. -/
@[expose, nolint defsWithUnderscore]
def IsMeasurableLmo [MeasurableSpace E] (e : E ≃L[ℝ] F) (η : ℝ) (lmo : E → E) : Prop :=
  Measurable lmo ∧ ∀ u : E, IsLinearMinOracle {d : E | ‖e d‖ ≤ η} u (lmo u)
theorem isMeasurableLmo_def [MeasurableSpace E] (e : E ≃L[ℝ] F) (η : ℝ) (lmo : E → E) :
    IsMeasurableLmo e η lmo =
      (Measurable lmo ∧ ∀ u : E, IsLinearMinOracle {d : E | ‖e d‖ ≤ η} u (lmo u)) := rfl
@[simp, grind =] theorem isMeasurableLmo_iff [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ}
    {lmo : E → E} : IsMeasurableLmo e η lmo ↔
      Measurable lmo ∧ ∀ u : E, IsLinearMinOracle {d : E | ‖e d‖ ≤ η} u (lmo u) := Iff.rfl
theorem IsMeasurableLmo.measurable [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ} {lmo : E → E}
    (h : IsMeasurableLmo e η lmo) : Measurable lmo := h.1
theorem IsMeasurableLmo.isLmoStep [MeasurableSpace E] {e : E ≃L[ℝ] F} {η : ℝ} {lmo : E → E}
    (h : IsMeasurableLmo e η lmo) (x m : E) : IsLmoStep e η x m (x + lmo m) := by
  simpa [isLmoStep_iff, add_sub_cancel_left] using h.2 m
/-- Canonical measurable Euclidean `ℓ₂`-ball LMO selector `u ↦ (-η / ‖u‖) • u`. -/
theorem isMeasurableLmo_l2 [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {η : ℝ} (hη : 0 ≤ η) :
    IsMeasurableLmo (ContinuousLinearEquiv.refl ℝ E) η (fun u : E ↦ (-η / ‖u‖) • u) :=
  ⟨(measurable_const.div continuous_norm.measurable).smul measurable_id,
    isLinearMinOracle_closedBall_l2 hη⟩
private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 from
    funext fun r ↦ by rcases lt_trichotomy r 0 with h | rfl | h <;>
      simp [*, Real.sign_of_neg, Real.sign_of_pos, not_lt_of_gt]]
  exact .ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
/-- Canonical measurable `ℓ_∞`-ball LMO selector on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMeasurableLmo_linfty_fin2 {η : ℝ} (hη : 0 ≤ η) :
    IsMeasurableLmo (PiLp.idCLE ℝ (Fin 2) 2 ⊤) η
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i))) :=
  ⟨(PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
    measurable_const.mul (measurable_real_sign.comp (PiLp.continuous_apply 2 _ i).measurable)),
    isLinearMinOracle_closedBall_linfty hη⟩
end LmoSteps

section Descent
/-- The effective gradient-descent coefficient `φ(L₁, η) = 1 - exp(L₁ η) * (L₁ η / 2)`. -/
@[expose, nolint defsWithUnderscore]
def descentCoeff (L₁ η : ℝ) : ℝ := 1 - Real.exp (L₁ * η) * (L₁ * η / 2)
theorem descentCoeff_def (L₁ η : ℝ) :
    descentCoeff L₁ η = 1 - Real.exp (L₁ * η) * (L₁ * η / 2) := rfl
@[simp, grind =] theorem descentCoeff_apply (L₁ η : ℝ) :
    descentCoeff L₁ η = 1 - Real.exp (L₁ * η) * (L₁ * η / 2) := rfl
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- One-step pointwise descent inequality for an LMO step under `(L₀, L₁)`-smoothness. -/
theorem lmo_one_step_descent {e : E ≃L[ℝ] F} {L₀ L₁ η : ℝ} {f : E → ℝ} {x m x_next : E}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (hη : 0 ≤ η) (hstep : IsLmoStep e η x m x_next) :
    η * descentCoeff L₁ η * ‖dualOfInner e (gradient f x)‖ ≤
      (f x - f x_next) + 2 * η * ‖dualOfInner e (m - gradient f x)‖ +
        (L₀ / 2) * Real.exp (L₁ * η) * η ^ 2 := by
  have hnorm := hstep.norm_sub_le; have hinner := hstep.inner_sub_eq hη
  have hgrad := hf.grad_sub_le_exp x_next x
  have hsym : ‖dualOfInner e (gradient f x - m)‖ = ‖dualOfInner e (m - gradient f x)‖ := by
    rw [← neg_sub m (gradient f x), dualOfInner_neg, norm_neg]
  have hcs_eta : ⟪gradient f x - m, x_next - x⟫ ≤ η * ‖dualOfInner e (m - gradient f x)‖ := by
    rw [← dualOfInner_apply_equiv e (gradient f x - m) (x_next - x)]
    exact (le_abs_self _).trans (((dualOfInner e (gradient f x - m)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (by rw [hsym, mul_comm])))
  have hsplit : ⟪gradient f x, x_next - x⟫ =
      ⟪gradient f x - m, x_next - x⟫ + ⟪m, x_next - x⟫ := by rw [inner_sub_left]; ring
  have htri : ‖dualOfInner e (gradient f x)‖ - ‖dualOfInner e (m - gradient f x)‖ ≤
      ‖dualOfInner e m‖ := by
    have hadd : dualOfInner e (gradient f x) =
        dualOfInner e m + dualOfInner e (gradient f x - m) := by
      rw [← dualOfInner_add, add_sub_cancel]
    linarith [hadd ▸ norm_add_le (dualOfInner e m) (dualOfInner e (gradient f x - m)), hsym]
  have hcoeff_nn : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f x)‖ :=
    add_nonneg hf.nonneg_left (mul_nonneg hf.nonneg_right (norm_nonneg _))
  have hquad : ((L₀ + L₁ * ‖dualOfInner e (gradient f x)‖) *
        Real.exp (L₁ * ‖e (x_next - x)‖) / 2) * ‖e (x_next - x)‖ ^ 2 ≤
      ((L₀ + L₁ * ‖dualOfInner e (gradient f x)‖) * Real.exp (L₁ * η) / 2) * η ^ 2 :=
    mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hnorm hf.nonneg_right)) hcoeff_nn) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
      (div_nonneg (mul_nonneg hcoeff_nn (Real.exp_nonneg _)) (by norm_num))
  have hη_tri := mul_le_mul_of_nonneg_left htri hη
  rw [descentCoeff_apply]; linarith [show η * (1 - Real.exp (L₁ * η) * (L₁ * η / 2)) *
      ‖dualOfInner e (gradient f x)‖ = η * ‖dualOfInner e (gradient f x)‖ -
        L₁ * ‖dualOfInner e (gradient f x)‖ * Real.exp (L₁ * η) / 2 * η ^ 2 by ring,
    show ((L₀ + L₁ * ‖dualOfInner e (gradient f x)‖) * Real.exp (L₁ * η) / 2) * η ^ 2 =
      L₀ / 2 * Real.exp (L₁ * η) * η ^ 2 +
        L₁ * ‖dualOfInner e (gradient f x)‖ * Real.exp (L₁ * η) / 2 * η ^ 2 by ring]
/-- Summed deterministic LMO descent inequality over iterations `k = 0, ..., K`. -/
theorem lmo_sum_descent_le {e : E ≃L[ℝ] F} {L₀ L₁ f_inf : ℝ} {f : E → ℝ} {η : ℕ → ℝ} {x m : ℕ → E}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (hbdd : IsBoundedBelowBy f f_inf)
    (hη : ∀ k : ℕ, 0 ≤ η k) (hstep : ∀ k : ℕ, IsLmoStep e (η k) (x k) (m k) (x (k + 1))) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), η k * descentCoeff L₁ (η k) * ‖dualOfInner e (gradient f (x k))‖ ≤
      (f (x 0) - f_inf) +
        2 * ∑ k ∈ Finset.range (K + 1), η k * ‖dualOfInner e (m k - gradient f (x k))‖ +
        (L₀ / 2) * ∑ k ∈ Finset.range (K + 1), Real.exp (L₁ * η k) * (η k) ^ 2 := by
  have hsum := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ ↦
    lmo_one_step_descent hf (hη k) (hstep k)
  have htele : ∑ k ∈ Finset.range (K + 1), (f (x k) - f (x (k + 1))) =
      f (x 0) - f (x (K + 1)) := by
    simpa [sub_eq_add_neg] using Finset.sum_range_sub' (fun k ↦ f (x k)) (K + 1)
  have hlow := sub_le_sub_left (hbdd.le (x (K + 1))) (f (x 0))
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] at hsum ⊢; linarith
/-- Expected LMO descent inequality over iterations `k = 0, ..., K`. -/
theorem lmo_expected_sum_descent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : E ≃L[ℝ] F} {L₀ L₁ f_inf : ℝ} {f : E → ℝ}
    {η : ℕ → ℝ} {x m : ℕ → Ω → E}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) (hbdd : IsBoundedBelowBy f f_inf)
    (hη : ∀ k : ℕ, 0 ≤ η k) (hstep : ∀ k ω, IsLmoStep e (η k) (x k ω) (m k ω) (x (k + 1) ω))
    (K : ℕ) (h_int_f0 : Integrable (fun ω ↦ f (x 0 ω)) P)
    (h_int_grad : ∀ k ≤ K, Integrable (fun ω ↦ ‖dualOfInner e (gradient f (x k ω))‖) P)
    (h_int_err : ∀ k ≤ K, Integrable (fun ω ↦ ‖dualOfInner e (m k ω - gradient f (x k ω))‖) P) :
    ∑ k ∈ Finset.range (K + 1),
        η k * descentCoeff L₁ (η k) * ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P ≤
      (∫ ω, (f (x 0 ω) - f_inf) ∂P) +
        2 * ∑ k ∈ Finset.range (K + 1),
          η k * ∫ ω, ‖dualOfInner e (m k ω - gradient f (x k ω))‖ ∂P +
        (L₀ / 2) * ∑ k ∈ Finset.range (K + 1), Real.exp (L₁ * η k) * (η k) ^ 2 := by
  have hgrad_k : ∀ k ∈ Finset.range (K + 1), Integrable (fun ω ↦
      η k * descentCoeff L₁ (η k) * ‖dualOfInner e (gradient f (x k ω))‖) P := fun k hk ↦
    (h_int_grad k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  have herr_k : ∀ k ∈ Finset.range (K + 1), Integrable (fun ω ↦
      η k * ‖dualOfInner e (m k ω - gradient f (x k ω))‖) P := fun k hk ↦
    (h_int_err k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  have hsub := h_int_f0.sub (integrable_const f_inf)
  have herr2 := (integrable_finsetSum _ herr_k).const_mul 2
  set c : ℝ := (L₀ / 2) * ∑ k ∈ Finset.range (K + 1), Real.exp (L₁ * η k) * (η k) ^ 2
  have hint_le := integral_mono (integrable_finsetSum _ hgrad_k)
    ((hsub.add herr2).add (integrable_const c)) fun ω ↦
      lmo_sum_descent_le hf hbdd hη (fun k ↦ hstep k ω) K
  have h1 := integral_add (hsub.add herr2) (integrable_const c)
  have h2 := integral_add hsub herr2; simp only [Pi.add_apply] at h1 hint_le
  rw [integral_finsetSum _ hgrad_k, h1, h2, integral_const_mul, integral_finsetSum _ herr_k,
    integral_const, probReal_univ, one_smul] at hint_le
  simpa only [integral_const_mul, Pi.sub_apply] using hint_le
/-- Minimum expected dual gradient norm `min_{k ∈ {0, ..., K}} E[‖∇ f(x_k)‖_*]`. -/
@[expose, nolint defsWithUnderscore]
def minExpectedGradNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : E ≃L[ℝ] F) (f : E → ℝ) (x : ℕ → Ω → E) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
    (fun k ↦ ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P)
theorem minExpectedGradNorm_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : E ≃L[ℝ] F) (f : E → ℝ) (x : ℕ → Ω → E) (K : ℕ) :
    minExpectedGradNorm P e f x K = (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P) := rfl
@[simp, grind =] theorem minExpectedGradNorm_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : E ≃L[ℝ] F) (f : E → ℝ) (x : ℕ → Ω → E) (K : ℕ) :
    minExpectedGradNorm P e f x K = (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P) := rfl
theorem minExpectedGradNorm_le_avg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : E ≃L[ℝ] F) (f : E → ℝ) (x : ℕ → Ω → E) (K : ℕ) :
    minExpectedGradNorm P e f x K ≤ ((K : ℝ) + 1)⁻¹ *
      ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P := by
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsum := Finset.sum_le_sum (s := Finset.range (K + 1)) (f := fun _ ↦
    minExpectedGradNorm P e f x K) fun _ hk ↦ Finset.inf'_le _ hk
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  simpa [← mul_assoc, inv_mul_cancel₀ hpos.ne'] using
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)

/-- Every `(L₀, L₁)`-relaxed smooth function has a continuous gradient. -/
theorem continuous_gradient_of_isRelaxedGradLipschitz {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) : Continuous (gradient f) := by
  rw [continuous_iff_continuousAt]; intro y
  rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ := ‖(e : E →L[ℝ] F)‖ * (L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) *
    Real.exp (L₁ * ‖(e : E →L[ℝ] F)‖) * ‖(e : E →L[ℝ] F)‖ + 1
  have hM : 0 < M := by
    have := hf.nonneg_left; have := hf.nonneg_right; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun {x} hx ↦ ?_⟩
  have hxy1 : dist x y < 1 := hx.trans_le (min_le_left _ _)
  have hxyε : dist x y < ε / M := hx.trans_le (min_le_right _ _)
  have hex : ‖e (x - y)‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖x - y‖ := (e : E →L[ℝ] F).le_opNorm _
  have hex1 : ‖e (x - y)‖ ≤ ‖(e : E →L[ℝ] F)‖ := hex.trans (mul_le_of_le_one_right
    (norm_nonneg _) (by simpa [dist_eq_norm] using hxy1.le))
  have hC : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f y)‖ :=
    add_nonneg hf.nonneg_left (mul_nonneg hf.nonneg_right (norm_nonneg _))
  have hgrad : ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖ := by
    calc ‖gradient f x - gradient f y‖
        ≤ ‖(e : E →L[ℝ] F)‖ * ‖dualOfInner e (gradient f x - gradient f y)‖ :=
          norm_le_opNorm_mul_dualOfInner e _
      _ ≤ ‖(e : E →L[ℝ] F)‖ * ((L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) *
            Real.exp (L₁ * ‖e (x - y)‖) * ‖e (x - y)‖) := by
          gcongr; exact hf.norm_dualOfInner_gradient_sub_le_exp x y
      _ ≤ ‖(e : E →L[ℝ] F)‖ * ((L₀ + L₁ * ‖dualOfInner e (gradient f y)‖) *
            Real.exp (L₁ * ‖(e : E →L[ℝ] F)‖) * (‖(e : E →L[ℝ] F)‖ * ‖x - y‖)) := by
          gcongr
          exact hf.nonneg_right
      _ = (M - 1) * ‖x - y‖ := by dsimp only [M]; ring
      _ ≤ M * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  rw [dist_eq_norm] at hxyε ⊢
  exact hgrad.trans_lt (by rwa [← lt_div_iff₀' hM])

/-- Deterministic growth bound on `‖dualOfInner e (gradient f (x k))‖` when consecutive steps
satisfy `‖e (x (j + 1) - x j)‖ ≤ η`. -/
theorem norm_dualOfInner_gradient_iterate_le {e : E ≃L[ℝ] F} {L₀ L₁ η : ℝ} {f : E → ℝ}
    (hf : IsRelaxedGradLipschitz e L₀ L₁ f) {x : ℕ → E}
    (hstep : ∀ j : ℕ, ‖e (x (j + 1) - x j)‖ ≤ η) (k : ℕ) :
    ‖dualOfInner e (gradient f (x k))‖ ≤ ‖dualOfInner e (gradient f (x 0))‖ +
      (L₀ + L₁ * ‖dualOfInner e (gradient f (x 0))‖) *
        Real.exp (L₁ * ((k : ℝ) * η)) * ((k : ℝ) * η) := by
  have hdist : ‖e (x k - x 0)‖ ≤ (k : ℝ) * η := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show x (k + 1) - x 0 = (x (k + 1) - x k) + (x k - x 0) by module, map_add]
      refine (norm_add_le _ _).trans ?_
      push_cast; linarith [hstep k]
  have hsub := hf.norm_dualOfInner_gradient_sub_le_exp (x k) (x 0)
  have htri : ‖dualOfInner e (gradient f (x k))‖ ≤
      ‖dualOfInner e (gradient f (x 0))‖ +
        ‖dualOfInner e (gradient f (x k) - gradient f (x 0))‖ := by
    rw [show dualOfInner e (gradient f (x k)) = dualOfInner e (gradient f (x 0)) +
      dualOfInner e (gradient f (x k) - gradient f (x 0)) by rw [← dualOfInner_add]; simp]
    exact norm_add_le _ _
  have hC : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f (x 0))‖ :=
    add_nonneg hf.nonneg_left (mul_nonneg hf.nonneg_right (norm_nonneg _))
  refine htri.trans (add_le_add_right (hsub.trans ?_) _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hdist hf.nonneg_right)) hC) hdist (norm_nonneg _)
    (mul_nonneg hC (Real.exp_nonneg _))
end Descent

/-! ### Section 4: Linear Recurrence Unrolling & Geometric Sum Bounds -/

section RecurrenceAndGeomSums
/-- Product `∏_{j=i}^{k-1} (1 - α_j)` (with `prodOneSub α i k = 1` whenever `k ≤ i`). -/
@[expose, nolint defsWithUnderscore]
def prodOneSub (α : ℕ → ℝ) (i k : ℕ) : ℝ := ∏ j ∈ Finset.Ico i k, (1 - α j)
theorem prodOneSub_def (α : ℕ → ℝ) (i k : ℕ) :
    prodOneSub α i k = ∏ j ∈ Finset.Ico i k, (1 - α j) := rfl
@[simp, grind =] theorem prodOneSub_apply (α : ℕ → ℝ) (i k : ℕ) :
    prodOneSub α i k = ∏ j ∈ Finset.Ico i k, (1 - α j) := rfl
theorem prodOneSub_self (α : ℕ → ℝ) (k : ℕ) : prodOneSub α k k = 1 := by simp
theorem prodOneSub_succ_right (α : ℕ → ℝ) {i k : ℕ} (hik : i ≤ k) :
    prodOneSub α i (k + 1) = prodOneSub α i k * (1 - α k) := Finset.prod_Ico_succ_top hik _
theorem prodOneSub_const (α : ℝ) (i k : ℕ) :
    prodOneSub (fun _ ↦ α) i k = (1 - α) ^ (k - i) := by simp
theorem prodOneSub_nonneg {α : ℕ → ℝ} (hα : ∀ j, α j ≤ 1) (i k : ℕ) :
    0 ≤ prodOneSub α i k := Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα j)
/-- Unrolling of a linear recursion `e_{k+1} = (1 - α_k) • e_k + r_k` in any real vector space. -/
theorem error_unroll {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (e r : ℕ → E) (hrec : ∀ k : ℕ, e (k + 1) = (1 - α k) • e k + r k) (k : ℕ) :
    e k = prodOneSub α 0 k • e 0 + ∑ t ∈ Finset.range k, prodOneSub α (t + 1) k • r t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k, ih, smul_add, smul_smul, mul_comm (1 - α k),
      ← prodOneSub_succ_right α (Nat.zero_le k), Finset.smul_sum, Finset.sum_range_succ,
      prodOneSub_self, one_smul, add_assoc]
    congr 2; refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [smul_smul, mul_comm (1 - α k),
      ← prodOneSub_succ_right α (Nat.succ_le_of_lt (Finset.mem_range.mp ht))]
/-- Geometric sum bound `∑_{t < k} (1 - α)^t ≤ 1 / α` for `0 < α ≤ 1`. -/
theorem sum_one_sub_pow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1 - α) ^ t ≤ 1 / α := by
  have h := geom_sum_mul (1 - α) k; rw [show (1 - α) - 1 = -α by ring] at h
  rw [le_div_iff₀ hα0]; linarith [pow_nonneg (sub_nonneg.mpr hα1) k]
/-- Squared geometric sum bound `∑_{t < k} ((1 - α)^2)^t ≤ 1 / α` for `0 < α ≤ 1`. -/
theorem sum_one_sub_sq_pow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, ((1 - α) ^ 2) ^ t ≤ 1 / α :=
  (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) t).trans
    (sum_one_sub_pow_le hα0 hα1 k)
private lemma sum_range_one_sub_sq_pow (α : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1 - α) ^ (2 * (k - 1 - t)) = ∑ j ∈ Finset.range k, ((1 - α) ^ 2) ^ j :=
  (Finset.sum_range_reflect (fun j ↦ ((1 - α) ^ 2) ^ j) k).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm) |> Eq.symm
/-- Weighted variance geometric sum bound `∑_{t < k} (1 - α)^{2(k - 1 - t)} α² ≤ α`. -/
theorem sum_one_sub_sq_pow_mul_sq_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1 - α) ^ (2 * (k - 1 - t)) * α ^ 2 ≤ α := by
  rw [← Finset.sum_mul, sum_range_one_sub_sq_pow]
  exact (mul_le_mul_of_nonneg_right (sum_one_sub_sq_pow_le hα0 hα1 k)
    (sq_nonneg _)).trans_eq (by field_simp [hα0.ne'])
/-- Shifted squared geometric sum bound `∑_{t < k} (1 - α)^{2(k - t)} ≤ 1 / α`. -/
theorem sum_one_sub_sq_pow_shift_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1 - α) ^ (2 * (k - t)) ≤ 1 / α := by
  refine (Finset.sum_le_sum (g := fun t ↦ (1 - α) ^ (2 * (k - 1 - t))) fun t ht ↦ ?_).trans
    ((sum_range_one_sub_sq_pow α k).symm ▸ sum_one_sub_sq_pow_le hα0 hα1 k)
  have := Finset.mem_range.mp ht; rw [show 2 * (k - t) = 2 * (k - 1 - t) + 2 by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα1) _) (by nlinarith)
private lemma sum_Ico_one_sub_pow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (a b c : ℕ)
    (hca : c ≤ a) : ∑ k ∈ Finset.Ico a b, (1 - α) ^ (k - c) ≤ 1 / α := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_one_sub_pow_le hα0 hα1 (b - a))
  rw [show a + j - c = j + (a - c) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα1) _)
    (pow_le_one₀ (sub_nonneg.mpr hα1) (by linarith))
/-- Double geometric sum bound `∑_{k ≤ K} ∑_{t < k} (1 - α)^{k - t} a t ≤ (1 / α) ∑_{k ≤ K} a k`. -/
theorem double_sum_one_sub_pow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * a t ≤
      (1 / α) * ∑ k ∈ Finset.range (K + 1), a k := by
  have hswap : ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * a t =
      ∑ t ∈ Finset.range (K + 1),
        (∑ k ∈ Finset.Ico (t + 1) (K + 1), (1 - α) ^ (k - t)) * a t := by
    rw [Finset.sum_congr rfl fun k hk ↦ show ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * a t =
        ∑ t ∈ Finset.range (K + 1), if t < k then (1 - α) ^ (k - t) * a t else 0 from by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; have := Finset.mem_range.mp hk; simp only [Finset.mem_range, Finset.mem_filter]
      omega]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hswap, Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
    (sum_Ico_one_sub_pow_le hα0 hα1 (t + 1) (K + 1) t (by omega)) (ha t)
/-- Shifted double geometric sum bound for `a (t + 1)` over `t < k ≤ K`. -/
theorem double_sum_one_sub_pow_succ_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * a (t + 1) ≤
      (1 / α) * ∑ k ∈ Finset.range (K + 1), a k := by
  let b : ℕ → ℝ := fun t ↦ if t < K then a (t + 1) else 0
  have hb : ∀ t, 0 ≤ b t := fun t ↦ by dsimp [b]; split_ifs <;> [exact ha _; exact le_rfl]
  have hlhs : (∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * a (t + 1)) =
      ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) * b t :=
    Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun t ht ↦ by
      have := Finset.mem_range.mp hk; have := Finset.mem_range.mp ht
      dsimp [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t < K) h]
  have hrhs : ∑ t ∈ Finset.range (K + 1), b t ≤ ∑ k ∈ Finset.range (K + 1), a k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' a K, Finset.sum_congr rfl fun t ht ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) h, show b K = 0 by simp [b]]
    linarith [ha 0]
  rw [hlhs]; exact (double_sum_one_sub_pow_le hα0 hα1 hb K).trans
    (mul_le_mul_of_nonneg_left hrhs (by positivity))
end RecurrenceAndGeomSums

/-! ### Section 5: Martingale `L²` & Conditional Peel-Back Bounds -/

section MartingaleBounds
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma integrable_sq_of_memLp {P : Measure Ω} {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  simpa using hX.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
/-- Expected Euclidean norm of a deterministically weighted martingale difference sum. -/
theorem expected_norm_weighted_mds_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ P)
    (hd_L2 : ∀ k, MemLp (d k) 2 P) (w v : ℕ → ℝ) (hv : ∀ k, ∫ ω, ‖d k ω‖ ^ 2 ∂P ≤ v k) (n : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range n, w t • d t ω‖ ∂P ≤
      Real.sqrt (∑ t ∈ Finset.range n, (w t) ^ 2 * v t) := by
  let w' : ℕ → Ω → ℝ := fun k _ ↦ w k
  have hw_L2 : ∀ k, MemLp (fun ω ↦ w' k ω • d k ω) 2 P := fun k ↦ (hd_L2 k).const_smul (w k)
  have h1 := integral_le_sqrt_integral_sq (memLp_weightedNoiseSum hw_L2 n).norm
  have h2 := hd.integral_norm_weightedNoiseSum_sq_eq (fun _ ↦ stronglyMeasurable_const) hw_L2 n
  have h3 : ∑ t ∈ Finset.range n, ∫ ω, (w' t ω) ^ 2 * ‖d t ω‖ ^ 2 ∂P ≤
      ∑ t ∈ Finset.range n, (w t) ^ 2 * v t := Finset.sum_le_sum fun t _ ↦ by
    rw [show (fun ω ↦ (w' t ω) ^ 2 * ‖d t ω‖ ^ 2) = fun ω ↦ (w t) ^ 2 * ‖d t ω‖ ^ 2 from rfl,
      integral_const_mul]; exact mul_le_mul_of_nonneg_left (hv t) (sq_nonneg _)
  rw [show (fun ω ↦ ‖∑ t ∈ Finset.range n, w t • d t ω‖) = fun ω ↦ ‖weightedNoiseSum w' d n ω‖
    by ext ω; simp [weightedNoiseSum_def, w']]
  exact h1.trans (Real.sqrt_le_sqrt (h2 ▸ h3))
private lemma integrable_sqrt_of_integrable_real {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) : Integrable (fun ω ↦ Real.sqrt (Z ω)) P := by
  refine (hZ.norm.add (integrable_const 1)).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h0 : 0 ≤ Z ω
  · rw [Real.norm_of_nonneg h0]; nlinarith [sq_nonneg (Real.sqrt (Z ω) - 1), Real.sq_sqrt h0]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]; linarith [norm_nonneg (Z ω)]
private lemma integral_sqrt_le_integral_sqrt_condExp {m : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Z : Ω → ℝ} (hZ_int : Integrable Z P) (hZ_nn : ∀ ω, 0 ≤ Z ω) :
    ∫ ω, Real.sqrt (Z ω) ∂P ≤ ∫ ω, Real.sqrt (P[Z | m] ω) ∂P := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hle := Real.strictConcaveOn_sqrt.concaveOn.condExp_map_le hm
    Real.continuous_sqrt.continuousOn.upperSemicontinuousOn (.of_forall hZ_nn)
    isClosed_Ici hZ_int (integrable_sqrt_of_integrable_real hZ_int)
  exact (integral_condExp hm).symm.trans_le (integral_mono_ae integrable_condExp
    (integrable_sqrt_of_integrable_real integrable_condExp) hle)
/-- **Conditional variance peel-back lemma**: if `P[‖d_t‖² | ℱ t] ≤ᵐ[P] A_t² + (B_t)²` with
`B_t ≥ 0` integrable, then `E[‖∑_{t < n} w_t • d_t‖] ≤ √(∑ w_t² A_t²) + ∑ |w_t| E[B_t]`. -/
theorem expected_norm_peelback_mds_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ P)
    (hd_L2 : ∀ k, MemLp (d k) 2 P) (w A : ℕ → ℝ) (B : ℕ → Ω → ℝ)
    (hB_nn : ∀ k ω, 0 ≤ B k ω) (hB_int : ∀ k, Integrable (B k) P)
    (hcond : ∀ k, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ (A k) ^ 2 + (B k ω) ^ 2) (n : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range n, w t • d t ω‖ ∂P ≤
      Real.sqrt (∑ t ∈ Finset.range n, (w t) ^ 2 * (A t) ^ 2) +
        ∑ t ∈ Finset.range n, |w t| * ∫ ω, B t ω ∂P := by
  let w' : ℕ → Ω → ℝ := fun k _ ↦ w k
  have hw_L2 : ∀ k, MemLp (fun ω ↦ w' k ω • d k ω) 2 P := fun k ↦ (hd_L2 k).const_smul (w k)
  have hgen : ∀ (m : ℕ) (C : ℝ), 0 ≤ C →
      ∫ ω, Real.sqrt (‖weightedNoiseSum w' d m ω‖ ^ 2 + C) ∂P ≤
        Real.sqrt ((∑ t ∈ Finset.range m, (w t) ^ 2 * (A t) ^ 2) + C) +
          ∑ t ∈ Finset.range m, |w t| * ∫ ω, B t ω ∂P := by
    intro m; induction m with
    | zero => intro C _; simp [weightedNoiseSum_zero]
    | succ m ih =>
      intro C hC
      have hS_sq_int := integrable_sq_of_memLp (memLp_weightedNoiseSum hw_L2 (m + 1))
      have hstep1 := integral_sqrt_le_integral_sqrt_condExp (m := ℱ m) (ℱ.le m)
        (hS_sq_int.add (integrable_const C)) (fun _ ↦ add_nonneg (sq_nonneg _) hC)
      have hcond_add : P[fun ω ↦ ‖weightedNoiseSum w' d (m + 1) ω‖ ^ 2 + C | ℱ m] =ᵐ[P]
          fun ω ↦ P[fun ω' ↦ ‖weightedNoiseSum w' d (m + 1) ω'‖ ^ 2 | ℱ m] ω + C := by
        have hconst : P[fun _ : Ω ↦ C | ℱ m] = fun _ ↦ C := condExp_const (μ := P) (ℱ.le m) C
        change P[(fun ω ↦ ‖weightedNoiseSum w' d (m + 1) ω‖ ^ 2) + (fun _ ↦ C) | ℱ m] =ᵐ[P] _
        filter_upwards [condExp_add hS_sq_int (integrable_const C) (ℱ m)] with ω h1ω
        simpa [Pi.add_apply, congrFun hconst ω] using h1ω
      have hcond_orth := hd.condExp_norm_weightedNoiseSum_succ_sq_ae_eq hd_L2
        (fun _ ↦ stronglyMeasurable_const) hw_L2 m
      set C' := (w m) ^ 2 * (A m) ^ 2 + C
      have hsqrt_ae : (fun ω ↦ Real.sqrt (P[fun ω' ↦
          ‖weightedNoiseSum w' d (m + 1) ω'‖ ^ 2 + C | ℱ m] ω)) ≤ᵐ[P]
            fun ω ↦ Real.sqrt (‖weightedNoiseSum w' d m ω‖ ^ 2 + C') + |w m| * B m ω := by
        filter_upwards [hcond_add, hcond_orth, hcond m] with ω h1ω h2ω h3ω
        have h2 := Real.sqrt_add_le_add_sqrt (‖weightedNoiseSum w' d m ω‖ ^ 2 + C')
          ((|w m| * B m ω) ^ 2)
        rw [Real.sqrt_sq (mul_nonneg (abs_nonneg _) (hB_nn m ω))] at h2
        refine (Real.sqrt_le_sqrt ?_).trans h2
        rw [h1ω, h2ω, mul_pow, sq_abs]
        have hmul := mul_le_mul_of_nonneg_left h3ω (sq_nonneg (w m))
        dsimp [w', C'] at h2ω ⊢; linarith
      have hSm_sqrt_int := integrable_sqrt_of_integrable_real
        ((integrable_sq_of_memLp (memLp_weightedNoiseSum hw_L2 m)).add (integrable_const C'))
      have hstep2 := (integral_mono_ae (integrable_sqrt_of_integrable_real integrable_condExp)
        (hSm_sqrt_int.add ((hB_int m).const_mul |w m|)) hsqrt_ae).trans_eq (by
          simpa [Pi.add_apply, integral_const_mul] using
            integral_add hSm_sqrt_int ((hB_int m).const_mul |w m|))
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show (∑ t ∈ Finset.range m, (w t) ^ 2 * (A t) ^ 2) + (w m) ^ 2 * (A m) ^ 2 + C =
          (∑ t ∈ Finset.range m, (w t) ^ 2 * (A t) ^ 2) + C' by dsimp [C']; ring]
      exact hstep1.trans (hstep2.trans ((add_le_add_left (ih C' (by positivity)) _).trans_eq
        (add_assoc _ _ _)))
  simpa [weightedNoiseSum_def, w', Real.sqrt_sq (norm_nonneg _)] using hgen n 0 le_rfl
end MartingaleBounds

/-! ### Section 6: Concrete Non-Degenerate Intended-Domain Witness -/

section Witness
/-- Nonconvex Welsch regularizer scalar term `t ↦ t² / (1 + t²)`. -/
@[expose, nolint defsWithUnderscore]
def welschTerm (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2)
theorem welschTerm_def (t : ℝ) : welschTerm t = t ^ 2 / (1 + t ^ 2) := rfl
@[simp, grind =] theorem welschTerm_apply (t : ℝ) : welschTerm t = t ^ 2 / (1 + t ^ 2) := rfl
private def welschDeriv (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2) ^ 2
private def welschDeriv2 (t : ℝ) : ℝ := 2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3
private lemma abs_sub_le_of_deriv_le {g g' : ℝ → ℝ} {C : ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, |g' t| ≤ C) (x y : ℝ) : |g x - g y| ≤ C * |x - y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦
    (hd u).differentiableAt) (fun u _ ↦ by rw [(hd u).deriv, Real.norm_eq_abs]; exact hb u)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
private lemma hasDerivAt_welschTerm (t : ℝ) : HasDerivAt welschTerm (welschDeriv t) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  rw [show welschTerm = fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2) from funext welschTerm_apply]
  convert h1.fun_div ((hasDerivAt_const t (1 : ℝ)).fun_add h1) hden using 1
  simp only [welschDeriv]; field_simp [hden]; ring
private lemma hasDerivAt_welschDeriv (t : ℝ) : HasDerivAt welschDeriv (welschDeriv2 t) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hb := (hasDerivAt_const t (1 : ℝ)).fun_add (by simpa using hasDerivAt_pow 2 t)
  convert ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_div (hb.fun_pow 2) (pow_ne_zero 2 hden)
    using 2 <;> [rfl; (simp only [welschDeriv2, id_eq]; field_simp [hden]; ring)]
private lemma hasDerivAt_welschDeriv2 (t : ℝ) :
    HasDerivAt welschDeriv2 (24 * t * (t ^ 2 - 1) / (1 + t ^ 2) ^ 4) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  rw [show welschDeriv2 = fun s : ℝ ↦ 2 * (1 - 3 * s ^ 2) / (1 + s ^ 2) ^ 3 from rfl]
  convert (((hasDerivAt_const t (1 : ℝ)).fun_sub (hsq.const_mul 3)).const_mul 2).fun_div
    (((hasDerivAt_const t (1 : ℝ)).fun_add hsq).fun_pow 3) (pow_ne_zero 3 hden) using 1
  field_simp [hden]; ring
private lemma abs_welschDeriv2_le (t : ℝ) : |welschDeriv2 t| ≤ 2 := by
  rw [welschDeriv2, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3),
    div_le_iff₀ (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_le.mpr (⟨by nlinarith, by nlinarith⟩ : -(1 + 3 * t ^ 2) ≤ 1 - 3 * t ^ 2 ∧ _)
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
private lemma abs_welschDeriv3_le (t : ℝ) : |24 * t * (t ^ 2 - 1) / (1 + t ^ 2) ^ 4| ≤ 12 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 4), div_le_iff₀ (by positivity),
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have : |t ^ 2 - 1| ≤ 1 + t ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith⟩
  have : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith [abs_nonneg t, abs_nonneg (t ^ 2 - 1), sq_nonneg (1 + t ^ 2)]
private lemma abs_sigmoid_deriv_le (s : ℝ) : |Real.sigmoid s * (1 - Real.sigmoid s)| ≤ 1 := by
  rw [abs_of_pos (mul_pos (Real.sigmoid_pos s) (sub_pos.mpr (Real.sigmoid_lt_one s)))]
  nlinarith [Real.sigmoid_pos s, Real.sigmoid_lt_one s]
private lemma hasDerivAt_sigmoid_deriv2 (s : ℝ) : HasDerivAt (fun u ↦ Real.sigmoid u *
    (1 - Real.sigmoid u)) (Real.sigmoid s * (1 - Real.sigmoid s) * (1 - 2 * Real.sigmoid s)) s :=
  by convert (Real.hasDerivAt_sigmoid s).fun_mul ((hasDerivAt_const s (1 : ℝ)).fun_sub
    (Real.hasDerivAt_sigmoid s)) using 1; ring
private lemma abs_sigmoid_deriv2_le (s : ℝ) :
    |Real.sigmoid s * (1 - Real.sigmoid s) * (1 - 2 * Real.sigmoid s)| ≤ 1 := by
  have h0 := Real.sigmoid_pos s; have h1 := Real.sigmoid_lt_one s
  rw [abs_mul, abs_of_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h1.le))]
  exact (mul_le_mul (by nlinarith : Real.sigmoid s * (1 - Real.sigmoid s) ≤ 1) (abs_le.mpr
    ⟨by linarith, by linarith⟩ : |1 - 2 * Real.sigmoid s| ≤ 1) (abs_nonneg _) zero_le_one).trans
    (by norm_num)
/-- Signed feature vector `c_b = -y_b • a_b ∈ ℝ²` (`c_false = -e_0`, `c_true = e_1`). -/
@[expose, nolint defsWithUnderscore]
def logisticWitnessVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then EuclideanSpace.single 1 1 else -EuclideanSpace.single 0 1
theorem logisticWitnessVec_def (b : Bool) : logisticWitnessVec b =
    if b then EuclideanSpace.single 1 1 else -EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem logisticWitnessVec_apply (b : Bool) : logisticWitnessVec b =
    if b then EuclideanSpace.single 1 1 else -EuclideanSpace.single 0 1 := rfl
private lemma norm_logisticWitnessVec (b : Bool) : ‖logisticWitnessVec b‖ = 1 := by
  cases b <;> simp [logisticWitnessVec_apply, EuclideanSpace.single, PiLp.norm_single]
/-- Stochastic sample objective for Welsch-regularized binary logistic regression on `ℝ²`. -/
@[expose, nolint defsWithUnderscore]
def logisticWelschSample (lam : ℝ) (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (1 + Real.exp ⟪logisticWitnessVec b, x⟫) + lam * ∑ j : Fin 2, welschTerm (x j)
theorem logisticWelschSample_def (lam : ℝ) (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    logisticWelschSample lam b x = Real.log (1 + Real.exp ⟪logisticWitnessVec b, x⟫) +
      lam * ∑ j : Fin 2, welschTerm (x j) := rfl
@[simp, grind =] theorem logisticWelschSample_apply (lam : ℝ) (b : Bool)
    (x : EuclideanSpace ℝ (Fin 2)) : logisticWelschSample lam b x =
      Real.log (1 + Real.exp ⟪logisticWitnessVec b, x⟫) +
        lam * ∑ j : Fin 2, welschTerm (x j) := rfl
/-- Fair Bernoulli probability distribution on `Bool`. -/
@[expose, nolint defsWithUnderscore]
def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num, by norm_num⟩
theorem fairBoolMeasure_def : fairBoolMeasure =
    ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
theorem isProbabilityMeasure_fairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by rw [fairBoolMeasure_def]; infer_instance
private lemma integral_fairBoolMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (g : Bool → G) :
    ∫ b, g b ∂fairBoolMeasure = (1 / 2 : ℝ) • g false + (1 / 2 : ℝ) • g true := by
  rw [fairBoolMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]; norm_num
private lemma integral_fairBool_sub_mean_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : Bool → V) :
    ∫ b, ‖u b - ((1 / 2 : ℝ) • u false + (1 / 2 : ℝ) • u true)‖ ^ 2 ∂fairBoolMeasure =
      (1 / 4 : ℝ) * ‖u false - u true‖ ^ 2 := by
  rw [integral_fairBoolMeasure, show u false - ((1 / 2 : ℝ) • u false + (1 / 2 : ℝ) • u true) =
      (1 / 2 : ℝ) • (u false - u true) by module,
    show u true - ((1 / 2 : ℝ) • u false + (1 / 2 : ℝ) • u true) =
      (-(1 / 2 : ℝ)) • (u false - u true) by module, norm_smul, norm_smul]; norm_num; ring
/-- Population Welsch-regularized logistic regression objective `f(x) = E[f_b(x)]`. -/
@[expose, nolint defsWithUnderscore]
def logisticWelschObj (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ b, logisticWelschSample lam b x ∂fairBoolMeasure
theorem logisticWelschObj_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    logisticWelschObj lam x = ∫ b, logisticWelschSample lam b x ∂fairBoolMeasure := rfl
@[simp, grind =] theorem logisticWelschObj_apply (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    logisticWelschObj lam x = ∫ b, logisticWelschSample lam b x ∂fairBoolMeasure := rfl
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def rankVec (b : Bool) : E2 →L[ℝ] E2 :=
  (InnerProductSpace.toDual ℝ E2 (logisticWitnessVec b)).smulRight (logisticWitnessVec b)
private def rankCoord (j : Fin 2) : E2 →L[ℝ] E2 :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j).smulRight (EuclideanSpace.single j (1 : ℝ))
private lemma eq_toDual_vec (b : Bool) : inner ℝ (logisticWitnessVec b) =
    ⇑(InnerProductSpace.toDual ℝ E2 (logisticWitnessVec b)) := by
  ext y; simp [InnerProductSpace.toDual_apply_apply]
private lemma logisticWelschObj_eq_half_add (lam : ℝ) : logisticWelschObj lam =
    (1 / 2 : ℝ) • logisticWelschSample lam false + (1 / 2 : ℝ) • logisticWelschSample lam true :=
  funext fun y ↦ by simpa [logisticWelschObj_apply] using
    integral_fairBoolMeasure (logisticWelschSample lam · y)
private lemma contDiff_logisticWelschSample (lam : ℝ) (b : Bool) :
    ContDiff ℝ ⊤ (logisticWelschSample lam b) := by
  have hlin : ContDiff ℝ ⊤ (fun y : E2 ↦ ⟪logisticWitnessVec b, y⟫) :=
    eq_toDual_vec b ▸ (InnerProductSpace.toDual ℝ E2 (logisticWitnessVec b)).contDiff
  have hwt : ContDiff ℝ ⊤ welschTerm := by
    rw [show welschTerm = fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2) from funext welschTerm_apply]
    exact (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun _ ↦ by positivity
  rw [show logisticWelschSample lam b = fun y ↦ Real.log (1 + Real.exp ⟪logisticWitnessVec b, y⟫)
    + lam * ∑ j : Fin 2, welschTerm (y j) from funext (logisticWelschSample_apply lam b)]
  exact ((contDiff_const.add (Real.contDiff_exp.comp hlin)).log fun _ ↦
    ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))).add (contDiff_const.mul
      (ContDiff.sum fun j _ ↦ hwt.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : E2 →L[ℝ] ℝ).contDiff))
private lemma hasGradientAt_logisticWelschSample (lam : ℝ) (b : Bool) (x : E2) :
    HasGradientAt (logisticWelschSample lam b) (Real.sigmoid ⟪logisticWitnessVec b, x⟫ •
      logisticWitnessVec b + lam • WithLp.toLp 2 (fun j : Fin 2 ↦ welschDeriv (x j))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show logisticWelschSample lam b = fun y : E2 ↦
      Real.log (1 + Real.exp ⟪logisticWitnessVec b, y⟫) + lam * ∑ j : Fin 2, welschTerm (y j)
    from funext (logisticWelschSample_apply lam b)]
  rw [show InnerProductSpace.toDual ℝ E2 (Real.sigmoid ⟪logisticWitnessVec b, x⟫ •
        logisticWitnessVec b + lam • WithLp.toLp 2 (fun j : Fin 2 ↦ welschDeriv (x j))) =
      Real.sigmoid ⟪logisticWitnessVec b, x⟫ • InnerProductSpace.toDual ℝ E2
        (logisticWitnessVec b) + lam • ∑ j : Fin 2, welschDeriv (x j) •
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : E2 →L[ℝ] ℝ) by
      ext v; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        InnerProductSpace.toDual_apply_apply, PiLp.proj_apply, map_add, map_smul,
        RCLike.conj_to_real, smul_eq_mul, Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply]
      ring]
  have hsum : HasFDerivAt (fun y : E2 ↦ ∑ j : Fin 2, welschTerm (y j))
      (∑ j : Fin 2, welschDeriv (x j) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : E2 →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      simpa [Function.comp_def] using (hasDerivAt_welschTerm (x j)).comp_hasFDerivAt x
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : E2 →L[ℝ] ℝ).hasFDerivAt
  exact ((Real.hasDerivAt_log_one_add_exp _).comp_hasFDerivAt x
    (eq_toDual_vec b ▸ (InnerProductSpace.toDual ℝ E2 (logisticWitnessVec b)).hasFDerivAt)).add
    (hsum.const_mul lam)
private lemma gradient_logisticWelschSample (lam : ℝ) (b : Bool) (x : E2) :
    gradient (logisticWelschSample lam b) x = Real.sigmoid ⟪logisticWitnessVec b, x⟫ •
      logisticWitnessVec b + lam • WithLp.toLp 2 (fun j : Fin 2 ↦ welschDeriv (x j)) :=
  (hasGradientAt_logisticWelschSample lam b x).gradient
private lemma gradient_logisticWelschObj (lam : ℝ) (x : E2) :
    gradient (logisticWelschObj lam) x = (1 / 2 : ℝ) • gradient (logisticWelschSample lam false) x
      + (1 / 2 : ℝ) • gradient (logisticWelschSample lam true) x := by
  rw [logisticWelschObj_eq_half_add]; refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul,
    gradient_logisticWelschSample, gradient_logisticWelschSample]
  exact ((hasGradientAt_logisticWelschSample lam false x).hasFDerivAt.const_smul (1 / 2 : ℝ)).add
    ((hasGradientAt_logisticWelschSample lam true x).hasFDerivAt.const_smul (1 / 2 : ℝ))
private lemma hasFDerivAt_gradient_logisticWelschSample (lam : ℝ) (b : Bool) (x : E2) :
    HasFDerivAt (gradient (logisticWelschSample lam b))
      ((Real.sigmoid ⟪logisticWitnessVec b, x⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec b, x⟫)) •
        rankVec b + lam • ∑ j : Fin 2, welschDeriv2 (x j) • rankCoord j) x := by
  rw [show gradient (logisticWelschSample lam b) = fun y ↦
      Real.sigmoid ⟪logisticWitnessVec b, y⟫ • logisticWitnessVec b +
        lam • ∑ j : Fin 2, welschDeriv (y j) • EuclideanSpace.single j (1 : ℝ) by
    ext y j; rw [gradient_logisticWelschSample]
    fin_cases j <;> simp [Fin.sum_univ_two, EuclideanSpace.single]]
  rw [show (Real.sigmoid ⟪logisticWitnessVec b, x⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec b, x⟫))
        • rankVec b + lam • ∑ j : Fin 2, welschDeriv2 (x j) • rankCoord j =
      ((Real.sigmoid ⟪logisticWitnessVec b, x⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec b, x⟫)) •
          InnerProductSpace.toDual ℝ E2 (logisticWitnessVec b)).smulRight (logisticWitnessVec b) +
        lam • ∑ j : Fin 2, (welschDeriv2 (x j) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : E2 →L[ℝ] ℝ)).smulRight (EuclideanSpace.single j 1)
      by ext v j; fin_cases j <;> simp [rankVec, rankCoord, Fin.sum_univ_two, smul_smul] <;> ring]
  exact (((Real.hasDerivAt_sigmoid _).comp_hasFDerivAt x (eq_toDual_vec b ▸
      (InnerProductSpace.toDual ℝ E2 (logisticWitnessVec b)).hasFDerivAt)).smul_const
    (logisticWitnessVec b)).add ((HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.smul_const (by
      simpa [Function.comp_def] using (hasDerivAt_welschDeriv (x j)).comp_hasFDerivAt x
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : E2 →L[ℝ] ℝ).hasFDerivAt) _).const_smul lam)
private lemma hessianOperator_logisticWelschSample (lam : ℝ) (b : Bool) (x : E2) :
    TauCeti.hessianOperator (logisticWelschSample lam b) x =
      (Real.sigmoid ⟪logisticWitnessVec b, x⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec b, x⟫)) •
        rankVec b + lam • ∑ j : Fin 2, welschDeriv2 (x j) • rankCoord j := by
  rw [← TauCeti.fderiv_gradient]; exact (hasFDerivAt_gradient_logisticWelschSample lam b x).fderiv
private lemma hessianOperator_logisticWelschObj (lam : ℝ) (x : E2) :
    TauCeti.hessianOperator (logisticWelschObj lam) x =
      (1 / 2 : ℝ) • TauCeti.hessianOperator (logisticWelschSample lam false) x +
        (1 / 2 : ℝ) • TauCeti.hessianOperator (logisticWelschSample lam true) x := by
  have hg : gradient (logisticWelschObj lam) = (1 / 2 : ℝ) •
      gradient (logisticWelschSample lam false) + (1 / 2 : ℝ) •
      gradient (logisticWelschSample lam true) := funext (gradient_logisticWelschObj lam)
  rw [← TauCeti.fderiv_gradient, hg,
    (((hasFDerivAt_gradient_logisticWelschSample lam false x).const_smul (1 / 2 : ℝ)).add
      ((hasFDerivAt_gradient_logisticWelschSample lam true x).const_smul (1 / 2 : ℝ))).fderiv,
    hessianOperator_logisticWelschSample, hessianOperator_logisticWelschSample]
private lemma opNorm_rank_le (b : Bool) (j : Fin 2) : ‖rankVec b‖ ≤ 1 ∧ ‖rankCoord j‖ ≤ 1 :=
  ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [rankVec, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        norm_smul, Real.norm_eq_abs, norm_logisticWitnessVec, mul_one, one_mul]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_logisticWitnessVec, one_mul]),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [rankCoord, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, norm_smul,
        Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, one_mul]
      exact PiLp.norm_apply_le v j⟩
private lemma norm_smul_op_le {c B : ℝ} {T : E2 →L[ℝ] E2} (hc : |c| ≤ B) (hT : ‖T‖ ≤ 1) :
    ‖c • T‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul hc hT (norm_nonneg _) ((abs_nonneg c).trans hc)
private lemma opNorm_sum_rank_le {c d0 d1 B0 B1 B2 : ℝ} (hc : |c| ≤ B0) (h0 : |d0| ≤ B1)
    (h1 : |d1| ≤ B2) (b : Bool) :
    ‖c • rankVec b + (d0 • rankCoord 0 + d1 • rankCoord 1)‖ ≤ B0 + B1 + B2 := by
  linarith [norm_add_le (c • rankVec b) (d0 • rankCoord 0 + d1 • rankCoord 1),
    norm_add_le (d0 • rankCoord 0) (d1 • rankCoord 1),
    norm_smul_op_le hc (opNorm_rank_le b 0).1,
    norm_smul_op_le h0 (opNorm_rank_le b 0).2, norm_smul_op_le h1 (opNorm_rank_le b 1).2]
private lemma opNorm_hessian_sample_one_le (b : Bool) (x : E2) :
    ‖TauCeti.hessianOperator (logisticWelschSample 1 b) x‖ ≤ 5 := by
  rw [hessianOperator_logisticWelschSample, one_smul, Fin.sum_univ_two]
  exact (opNorm_sum_rank_le (abs_sigmoid_deriv_le ⟪logisticWitnessVec b, x⟫)
    (abs_welschDeriv2_le (x 0)) (abs_welschDeriv2_le (x 1)) b).trans_eq (by norm_num)
private lemma opNorm_hessian_sample_one_sub_le (b : Bool) (x y : E2) :
    ‖TauCeti.hessianOperator (logisticWelschSample 1 b) x -
        TauCeti.hessianOperator (logisticWelschSample 1 b) y‖ ≤ 25 * ‖x - y‖ := by
  set sx := Real.sigmoid ⟪logisticWitnessVec b, x⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec b, x⟫)
  set sy := Real.sigmoid ⟪logisticWitnessVec b, y⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec b, y⟫)
  have hsig_lip : |sx - sy| ≤ ‖x - y‖ :=
    (abs_sub_le_of_deriv_le hasDerivAt_sigmoid_deriv2 abs_sigmoid_deriv2_le _ _).trans
      ((one_mul _).trans_le (by rw [← inner_sub_right]; exact
        (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_logisticWitnessVec, one_mul])))
  have hw_lip : ∀ j : Fin 2, |welschDeriv2 (x j) - welschDeriv2 (y j)| ≤ 12 * ‖x - y‖ := fun j ↦
    (abs_sub_le_of_deriv_le hasDerivAt_welschDeriv2 abs_welschDeriv3_le (x j) (y j)).trans
      (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j)
        (by norm_num))
  rw [hessianOperator_logisticWelschSample, hessianOperator_logisticWelschSample, one_smul,
    one_smul, Fin.sum_univ_two, Fin.sum_univ_two, show (sx • rankVec b + (welschDeriv2 (x 0) •
      rankCoord 0 + welschDeriv2 (x 1) • rankCoord 1)) - (sy • rankVec b + (welschDeriv2 (y 0) •
      rankCoord 0 + welschDeriv2 (y 1) • rankCoord 1)) = (sx - sy) • rankVec b +
      ((welschDeriv2 (x 0) - welschDeriv2 (y 0)) • rankCoord 0 +
        (welschDeriv2 (x 1) - welschDeriv2 (y 1)) • rankCoord 1) by module]
  exact (opNorm_sum_rank_le hsig_lip (hw_lip 0) (hw_lip 1) b).trans_eq (by ring)
private lemma dual_sub_le_of_nc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : E2 ≃L[ℝ] F} {ρ_l ρ_h θ_l θ_h L L' : ℝ} (hnc : IsNormComparison e ρ_l ρ_h θ_l θ_h)
    {g : E2 → E2} (hlip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (hL' : ρ_h * L / θ_l ≤ L') (x y : E2) : ‖dualOfInner e (g x - g y)‖ ≤ L' * ‖e (x - y)‖ :=
  (hnc.dual_le_rho_high_mul _).trans ((mul_le_mul_of_nonneg_left ((hlip x y).trans
    (mul_le_mul_of_nonneg_left (hnc.norm_le_primal_div _) hL)) hnc.rho_high_pos.le).trans
    (by rw [show ρ_h * (L * (‖e (x - y)‖ / θ_l)) = (ρ_h * L / θ_l) * ‖e (x - y)‖ by ring]; exact
      mul_le_mul_of_nonneg_right hL' (norm_nonneg _)))
private lemma lip_half_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F0 F1 : E2 → G} {L : ℝ} (h0 : ∀ x y, ‖F0 x - F0 y‖ ≤ L * ‖x - y‖)
    (h1 : ∀ x y, ‖F1 x - F1 y‖ ≤ L * ‖x - y‖) (x y : E2) : ‖((1 / 2 : ℝ) • F0 x +
      (1 / 2 : ℝ) • F1 x) - ((1 / 2 : ℝ) • F0 y + (1 / 2 : ℝ) • F1 y)‖ ≤ L * ‖x - y‖ := by
  rw [show ((1 / 2 : ℝ) • F0 x + (1 / 2 : ℝ) • F1 x) - ((1 / 2 : ℝ) • F0 y + (1 / 2 : ℝ) • F1 y) =
    (1 / 2 : ℝ) • (F0 x - F0 y) + (1 / 2 : ℝ) • (F1 x - F1 y) by module]
  have hadd := norm_add_le ((1 / 2 : ℝ) • (F0 x - F0 y)) ((1 / 2 : ℝ) • (F1 x - F1 y))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at hadd; linarith [h0 x y, h1 x y]
/-- Norm comparison for the `ℓ_∞` equivalence `PiLp.idCLE ℝ (Fin 2) 2 ⊤`. -/
theorem isNormComparison_piLp_two_top_fin2 :
    IsNormComparison (PiLp.idCLE ℝ (Fin 2) 2 ⊤) 1 (Real.sqrt 2) (Real.sqrt 2)⁻¹ 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨one_pos, hs2, inv_pos.mpr hs2, one_pos, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul, norm_dualOfInner_piLp_idCLE_two_top_eq]; nlinarith
      [show ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two],
      norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]
  · rw [norm_dualOfInner_piLp_idCLE_two_top_eq]
    have hsq : (Real.sqrt 2 * ‖x‖) ^ 2 = 2 * (|x 0| ^ 2 + |x 1| ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [sq_nonneg (|x 0| - |x 1|), abs_nonneg (x 0), abs_nonneg (x 1),
      mul_nonneg hs2.le (norm_nonneg x)]
  · rw [inv_mul_le_iff₀ hs2]
    have hc : ∀ i : Fin 2, |x i| ≤ ‖PiLp.idCLE ℝ (Fin 2) 2 ⊤ x‖ := fun i ↦ by
      simpa [Real.norm_eq_abs, PiLp.idCLE_apply] using
        PiLp.norm_apply_le (PiLp.idCLE ℝ (Fin 2) 2 ⊤ x) i
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * ‖PiLp.idCLE ℝ (Fin 2) 2 ⊤ x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2,
        pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2]
    nlinarith [norm_nonneg x, mul_nonneg hs2.le (norm_nonneg (PiLp.idCLE ℝ (Fin 2) 2 ⊤ x))]
  · rw [one_mul, PiLp.norm_eq_ciSup]
    exact ciSup_le fun i ↦ by simpa [PiLp.idCLE_apply] using PiLp.norm_apply_le x i
private lemma logisticWelschSample_cont_grad (b : Bool) :
    Continuous (gradient (logisticWelschSample 1 b)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasFDerivAt_gradient_logisticWelschSample 1 b x).differentiableAt.continuousAt
private lemma logisticWelschSample_grad_lip (b : Bool) (x y : E2) :
    ‖gradient (logisticWelschSample 1 b) x - gradient (logisticWelschSample 1 b) y‖ ≤
      5 * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_gradient_logisticWelschSample 1 b z).differentiableAt)
    (fun z _ ↦ by rw [TauCeti.fderiv_gradient]; exact opNorm_hessian_sample_one_le b z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
private lemma relaxedTriple_of_nc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : E2 ≃L[ℝ] F} {ρ_l ρ_h θ_l θ_h : ℝ} (L' M' : ℝ) (hnc : IsNormComparison e ρ_l ρ_h θ_l θ_h)
    (hf : Differentiable ℝ (logisticWelschObj 1))
    (hgf : Differentiable ℝ (gradient (logisticWelschObj 1)))
    (hL' : ρ_h * 5 / θ_l ≤ L') (hM' : ρ_h * 25 / θ_l ^ 2 ≤ M') :
    IsRelaxedGradLipschitz e L' 1 (logisticWelschObj 1) ∧
    IsRelaxedHessianLipschitz e M' 1 (logisticWelschObj 1) ∧
    IsMeanSquaredRelaxedGradLipschitz e fairBoolMeasure L' 1
      (fun b x ↦ gradient (logisticWelschSample 1 b) x) := by
  have hL'0 : 0 ≤ L' :=
    (div_nonneg (mul_nonneg hnc.rho_high_pos.le (by norm_num)) hnc.theta_low_pos.le).trans hL'
  have hM'0 : 0 ≤ M' := (div_nonneg (mul_nonneg hnc.rho_high_pos.le (by norm_num))
    (sq_pos_of_pos hnc.theta_low_pos).le).trans hM'
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  refine ⟨isRelaxedGradLipschitz_of_lipschitz_grad e hL'0 zero_le_one hf (dual_sub_le_of_nc hnc
      (g := gradient (logisticWelschObj 1)) (fun x y ↦ by
        rw [gradient_logisticWelschObj, gradient_logisticWelschObj]
        exact lip_half_add (logisticWelschSample_grad_lip false)
          (logisticWelschSample_grad_lip true) x y) (by norm_num) hL'), ?_,
    isMeanSquaredRelaxedGradLipschitz_of_lipschitz e hL'0 zero_le_one
      logisticWelschSample_cont_grad (fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
      (fun _ _ ↦ MemLp.of_discrete) fun x y ↦ ?_⟩
  · rw [isRelaxedHessianLipschitz_iff]; refine ⟨hM'0, zero_le_one, hf, hgf, fun x y ↦ ?_⟩
    have hdual : ‖dualOpCLM e (TauCeti.hessianOperator (logisticWelschObj 1) x -
        TauCeti.hessianOperator (logisticWelschObj 1) y)‖ ≤ M' * ‖e (x - y)‖ := by
      rw [norm_dualOpCLM_le_iff _ _ (mul_nonneg hM'0 (norm_nonneg _))]; intro v
      have hlip_h : ‖TauCeti.hessianOperator (logisticWelschObj 1) x -
          TauCeti.hessianOperator (logisticWelschObj 1) y‖ ≤ 25 * ‖x - y‖ := by
        rw [hessianOperator_logisticWelschObj, hessianOperator_logisticWelschObj]
        exact lip_half_add (opNorm_hessian_sample_one_sub_le false)
          (opNorm_hessian_sample_one_sub_le true) x y
      exact (hnc.dual_le_rho_high_mul _).trans ((mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul (hlip_h.trans
          (mul_le_mul_of_nonneg_left (hnc.norm_le_primal_div _) (by norm_num)))
          (hnc.norm_le_primal_div v) (norm_nonneg _)
          (mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _) hnc.theta_low_pos.le))))
        hnc.rho_high_pos.le).trans (by
          rw [show ρ_h * (25 * (‖e (x - y)‖ / θ_l) * (‖e v‖ / θ_l)) =
              (ρ_h * 25 / θ_l ^ 2) * ‖e (x - y)‖ * ‖e v‖ by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM' (norm_nonneg _)) (norm_nonneg _)))
    have hsup : 0 ≤ sSup ((fun u ↦ ‖dualOfInner e (gradient (logisticWelschObj 1) u)‖) ''
        segment ℝ x y) := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    exact hdual.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [integral_fairBoolMeasure]
    have hb : ∀ b, ‖dualOfInner e (gradient (logisticWelschSample 1 b) x -
        gradient (logisticWelschSample 1 b) y)‖ ^ 2 ≤ L' ^ 2 * ‖e (x - y)‖ ^ 2 := fun b ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (dual_sub_le_of_nc hnc (logisticWelschSample_grad_lip b) (by norm_num) hL' x y) 2
    simp only [smul_eq_mul]; linarith [hb false, hb true]
/-- **Concrete non-degenerate intended-domain witness**: the nonconvex Welsch-regularized
stochastic binary logistic regression objective on `EuclideanSpace ℝ (Fin 2)` over
`fairBoolMeasure` is `C^∞` and satisfies all bounded-below, unbiased/variance-bounded,
norm-comparison, and relaxed gradient/Hessian/mean-squared smoothness conditions simultaneously for
both `ℓ₂` and `ℓ_∞` norms, with strictly positive gradient variance at `0` and strictly negative
Hessian curvature at `(2, 2)`. -/
theorem exists_logisticWelsch_witness :
    let μD := fairBoolMeasure
    let f_ξ := logisticWelschSample 1
    let f := logisticWelschObj 1
    IsProbabilityMeasure μD ∧ (∀ x, f x = ∫ b, f_ξ b x ∂μD) ∧ ContDiff ℝ ⊤ f ∧
    IsBoundedBelowBy f 0 ∧ IsUnbiasedBoundedVarGrad μD f f_ξ 1 ∧
    IsUnbiasedBoundedVarHessian μD f f_ξ 1 ∧
    0 < ∫ b, ‖gradient (f_ξ b) 0 - gradient f 0‖ ^ 2 ∂μD ∧
    ⟪TauCeti.hessianOperator f (WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ)))
        (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫ < 0 ∧
    IsNormComparison (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1 1 ∧
    IsNormComparison (PiLp.idCLE ℝ (Fin 2) 2 ⊤) 1 (Real.sqrt 2) (Real.sqrt 2)⁻¹ 1 ∧
    IsRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) 5 1 f ∧
    IsRelaxedHessianLipschitz (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) 25 1 f ∧
    IsMeanSquaredRelaxedGradLipschitz (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      μD 5 1 (fun b x ↦ gradient (f_ξ b) x) ∧
    IsRelaxedGradLipschitz (PiLp.idCLE ℝ (Fin 2) 2 ⊤) 10 1 f ∧
    IsRelaxedHessianLipschitz (PiLp.idCLE ℝ (Fin 2) 2 ⊤) 100 1 f ∧
    IsMeanSquaredRelaxedGradLipschitz (PiLp.idCLE ℝ (Fin 2) 2 ⊤)
      μD 10 1 (fun b x ↦ gradient (f_ξ b) x) := by
  dsimp only; have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hsmooth_f : ContDiff ℝ ⊤ (logisticWelschObj 1) := by
    rw [logisticWelschObj_eq_half_add]; exact ((contDiff_logisticWelschSample 1 false).const_smul
      (1 / 2 : ℝ)).add ((contDiff_logisticWelschSample 1 true).const_smul (1 / 2 : ℝ))
  have hdiff_f := hsmooth_f.differentiable (by decide)
  have hdiff_gf : Differentiable ℝ (gradient (logisticWelschObj 1)) := fun x ↦ by
    rw [show gradient (logisticWelschObj 1) = (1 / 2 : ℝ) • gradient (logisticWelschSample 1
      false) + (1 / 2 : ℝ) • gradient (logisticWelschSample 1 true) from
      funext (gradient_logisticWelschObj 1)]
    exact (((hasFDerivAt_gradient_logisticWelschSample 1 false x).differentiableAt).const_smul
      _).add (((hasFDerivAt_gradient_logisticWelschSample 1 true x).differentiableAt).const_smul
      _)
  have hL2 := relaxedTriple_of_nc 5 25 isNormComparison_refl hdiff_f hdiff_gf
    (by norm_num) (by norm_num)
  have hLinf := relaxedTriple_of_nc 10 100 isNormComparison_piLp_two_top_fin2 hdiff_f hdiff_gf
    (by rw [div_inv_eq_mul]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    (by rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; nlinarith
      [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  refine ⟨this, fun _ ↦ rfl, hsmooth_f, ?_, ?_, ?_, ?_, ?_, isNormComparison_refl,
    isNormComparison_piLp_two_top_fin2, hL2.1, hL2.2.1, hL2.2.2, hLinf.1, hLinf.2.1, hLinf.2.2⟩
  · intro x; rw [logisticWelschObj_apply, integral_fairBoolMeasure]
    have hnn : ∀ b, 0 ≤ logisticWelschSample 1 b x := fun b ↦ add_nonneg
      (Real.log_nonneg (by linarith [Real.exp_pos ⟪logisticWitnessVec b, x⟫]))
      (mul_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ by rw [welschTerm_apply]; positivity))
    simp only [smul_eq_mul]; nlinarith [hnn false, hnn true]
  · refine ⟨zero_le_one, logisticWelschSample_cont_grad,
      fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable, fun _ ↦ Integrable.of_finite,
      fun x ↦ by rw [integral_fairBoolMeasure, gradient_logisticWelschObj],
      fun _ ↦ Integrable.of_finite, fun x ↦ ?_⟩
    simp only [gradient_logisticWelschObj, integral_fairBool_sub_mean_sq,
      gradient_logisticWelschSample, add_sub_add_right_eq_sub, one_pow]
    have htri : ‖Real.sigmoid ⟪logisticWitnessVec false, x⟫ • logisticWitnessVec false -
        Real.sigmoid ⟪logisticWitnessVec true, x⟫ • logisticWitnessVec true‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        have hs : ∀ b, ‖Real.sigmoid ⟪logisticWitnessVec b, x⟫ • logisticWitnessVec b‖ ≤ 1 :=
          fun b ↦ by rw [norm_smul, norm_logisticWitnessVec, mul_one, Real.norm_of_nonneg
            (Real.sigmoid_pos _).le]; exact (Real.sigmoid_lt_one _).le
        linarith [hs false, hs true])
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
  · refine ⟨zero_le_one, fun b ↦ (LipschitzWith.of_dist_le_mul (K := (25 : ℝ≥0)) fun x y ↦ by
        simpa [dist_eq_norm] using opNorm_hessian_sample_one_sub_le b x y).continuous,
      fun _ _ ↦ Integrable.of_finite, fun x w ↦ by
        rw [integral_fairBoolMeasure, hessianOperator_logisticWelschObj]; simp,
      fun _ _ ↦ Integrable.of_finite, fun x w ↦ ?_⟩
    simp only [hessianOperator_logisticWelschObj, sub_apply, add_apply, smul_apply]
    rw [integral_fairBool_sub_mean_sq
      (fun b ↦ TauCeti.hessianOperator (logisticWelschSample 1 b) x w)]
    have hterm : ∀ b', ‖((Real.sigmoid ⟪logisticWitnessVec b', x⟫ *
        (1 - Real.sigmoid ⟪logisticWitnessVec b', x⟫)) • rankVec b') w‖ ≤ ‖w‖ := fun b' ↦
      ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
        (norm_smul_op_le (abs_sigmoid_deriv_le _) (opNorm_rank_le b' 0).1)
        (norm_nonneg w))).trans_eq (one_mul _)
    have htri : ‖TauCeti.hessianOperator (logisticWelschSample 1 false) x w -
        TauCeti.hessianOperator (logisticWelschSample 1 true) x w‖ ≤ 2 * ‖w‖ := by
      simp only [hessianOperator_logisticWelschSample, one_smul, add_apply]
      rw [add_sub_add_right_eq_sub]
      linarith [(norm_sub_le _ _).trans (add_le_add (hterm false) (hterm true))]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
  · simp only [gradient_logisticWelschObj, integral_fairBool_sub_mean_sq,
      gradient_logisticWelschSample, add_sub_add_right_eq_sub, inner_zero_right,
      Real.sigmoid_zero]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr fun heq ↦ by
      have hc := congr_arg (fun v : E2 ↦ v 0) heq; simp [EuclideanSpace.single] at hc))
  · set x₂ : E2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ))
    have hsig_le : Real.sigmoid ⟪logisticWitnessVec false, x₂⟫ *
        (1 - Real.sigmoid ⟪logisticWitnessVec false, x₂⟫) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Real.sigmoid ⟪logisticWitnessVec false, x₂⟫ - 1 / 2)]
    rw [show ⟪TauCeti.hessianOperator (logisticWelschObj 1) x₂ (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫ = (1 / 2 : ℝ) * (Real.sigmoid ⟪logisticWitnessVec false,
          x₂⟫ * (1 - Real.sigmoid ⟪logisticWitnessVec false, x₂⟫)) + welschDeriv2 2 by
      simp [hessianOperator_logisticWelschObj, hessianOperator_logisticWelschSample, rankVec,
        rankCoord, Fin.sum_univ_two, inner_add_left, inner_smul_left, EuclideanSpace.single,
        PiLp.inner_apply, PiLp.single_apply, x₂]; ring]
    simp only [welschDeriv2]; norm_num at hsig_le ⊢; linarith
end Witness
end Papers.arxiv_2512_13227
end
