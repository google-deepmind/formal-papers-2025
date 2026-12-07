module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Theoretical Foundations: Policy Gradient Convergence with Clipped Importance Weights

This module formalizes Section 2 ("Theoretical Foundation") of Hongze Tan and Yuchen Li,
*Improving DAPO from a Mixed-Policy Perspective*, `arXiv:2507.12931v3` (`main.tex`, lines 67–82),
under standard Lean axioms:

1. **Finite-sum Lipschitz-smooth objectives and bounded gradients**: `finiteSumObjective`,
   `IsLipschitzSmooth` (defined via the canonical `TauCeti.HasLipschitzGrad` carrier), the class
   $\mathcal{J}_n$ (`finiteSumLipschitzSmooth`), quadratic Taylor and ascent bounds
   (`abs_sub_sub_inner_le_of_isLipschitzSmooth`, `ascent_lower_bound_of_isLipschitzSmooth`), and
   `HasBoundedGradient`.
2. **Clipped importance weights and off-policy second moments**: `clipInterval`,
   `importanceRatio`, `clippedImportanceWeight`, and the finite-support change-of-measure bounds
   `sum_offPolicy_second_moment_le`, `sum_clipped_offPolicy_second_moment_le`,
   `sum_clippedImportanceWeight_second_moment_le_of_le_ratio`, and
   `sum_clippedImportanceWeight_second_moment_le`.
3. **Learning rate schedule and convergence guarantee**: `rateConstant`, `constantLearningRate`,
   `stochPolicyGradAscent`, `policyGradientIterates`,
   `one_step_expected_ascent_stochPolicyGradAscent`,
   `sum_expected_grad_norm_sq_stochPolicyGradAscent_le`,
   `avg_expected_grad_norm_sq_stochPolicyGradAscent_le`,
   `min_expected_grad_norm_sq_le_repaired`,
   `min_expected_grad_norm_sq_le_paper_of_one_le_w_low`, and deterministic specializations
   `one_step_ascent_policyGradientIterates`, `min_grad_norm_sq_le_repaired_of_w_high_le_one`,
   and `min_grad_norm_sq_le_repaired_sq`.

## Main declarations

- **Objectives and smoothness**: `Papers.arxiv_2507_12931.finiteSumObjective`,
  `Papers.arxiv_2507_12931.gradient_finiteSumObjective`,
  `Papers.arxiv_2507_12931.IsLipschitzSmooth` (via `TauCeti.HasLipschitzGrad`),
  `Papers.arxiv_2507_12931.isLipschitzSmooth_eq_hasLipschitzGrad`,
  `Papers.arxiv_2507_12931.finiteSumLipschitzSmooth`,
  `Papers.arxiv_2507_12931.isLipschitzSmooth_of_mem_finiteSumLipschitzSmooth`,
  `Papers.arxiv_2507_12931.ascent_lower_bound_of_isLipschitzSmooth`,
  `Papers.arxiv_2507_12931.HasBoundedGradient`,
  `Papers.arxiv_2507_12931.hasBoundedGradient_finiteSumObjective`.
- **Clipped importance weights**: `Papers.arxiv_2507_12931.clipInterval`,
  `Papers.arxiv_2507_12931.importanceRatio`,
  `Papers.arxiv_2507_12931.clippedImportanceWeight`,
  `Papers.arxiv_2507_12931.sum_offPolicy_second_moment_le`,
  `Papers.arxiv_2507_12931.sum_clipped_offPolicy_second_moment_le`,
  `Papers.arxiv_2507_12931.sum_clippedImportanceWeight_second_moment_le_of_le_ratio`,
  `Papers.arxiv_2507_12931.sum_clippedImportanceWeight_second_moment_le`.
- **Policy gradient convergence**: `Papers.arxiv_2507_12931.rateConstant`,
  `Papers.arxiv_2507_12931.constantLearningRate`,
  `Papers.arxiv_2507_12931.stochPolicyGradAscent`,
  `Papers.arxiv_2507_12931.policyGradientIterates`,
  `Papers.arxiv_2507_12931.one_step_expected_ascent_stochPolicyGradAscent`,
  `Papers.arxiv_2507_12931.sum_expected_grad_norm_sq_stochPolicyGradAscent_le`,
  `Papers.arxiv_2507_12931.avg_expected_grad_norm_sq_stochPolicyGradAscent_le`,
  `Papers.arxiv_2507_12931.min_expected_grad_norm_sq_le_repaired`,
  `Papers.arxiv_2507_12931.min_expected_grad_norm_sq_le_paper_of_one_le_w_low`,
  `Papers.arxiv_2507_12931.one_step_ascent_policyGradientIterates`,
  `Papers.arxiv_2507_12931.min_grad_norm_sq_le_repaired_of_w_high_le_one`,
  `Papers.arxiv_2507_12931.min_grad_norm_sq_le_repaired_sq`.

## Source correspondence

Against `main.tex` (Section 2, lines 67–82): lines 71–72 give
`finiteSumObjective`, `IsLipschitzSmooth`, `finiteSumLipschitzSmooth`, `HasBoundedGradient`,
`clipInterval`, `importanceRatio`, `clippedImportanceWeight`, `sum_offPolicy_second_moment_le`,
and `sum_clipped_offPolicy_second_moment_le`; lines 72–75 give `rateConstant` and
`constantLearningRate`; lines 76–80 (Theorem 1) give `min_expected_grad_norm_sq_le_repaired`,
`min_expected_grad_norm_sq_le_paper_of_one_le_w_low`, and the deterministic specializations.

## Formalization Notes

In `arXiv:2507.12931v3`, Section 2, Theorem 1 (`main.tex`, lines 71–80), the displayed bound
places $\underline{w}$ inside the square root ($\sqrt{2(J(\theta^*) - J(\theta^0)) L \bar{w} /
(K \underline{w})}\,\sigma$). Telescoping expected ascent with $\alpha = c / \sqrt{K}$ and
$c = \sqrt{2(J(\theta^*) - J(\theta^0)) / (L \sigma^2 \bar{w})}$ places $\underline{w}^{-1}$
outside the square root (`min_expected_grad_norm_sq_le_repaired`); when $\underline{w} \ge 1$,
$\underline{w}^{-1} \le \underline{w}^{-1/2}$ recovers the literal displayed bound
(`min_expected_grad_norm_sq_le_paper_of_one_le_w_low`). See `Papers/arxiv_2507_12931/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open Filter Set MeasureTheory InnerProductSpace
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2507_12931

/-! ### 1. Finite-sum Lipschitz-smooth objectives and bounded gradients -/

section SmoothObjectives

/-- Empirical average objective $J(\theta) = \frac{1}{n} \sum_{i=0}^{n-1} J_i(\theta)$. -/
noncomputable def finiteSumObjective {E : Type*} {n : ℕ} (J_comp : Fin n → E → ℝ) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, J_comp i θ

/-- Definitional unfolding of `finiteSumObjective`. -/
theorem finiteSumObjective_def {E : Type*} {n : ℕ} (J_comp : Fin n → E → ℝ) :
    finiteSumObjective J_comp = fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, J_comp i θ := rfl

@[simp, grind =]
theorem finiteSumObjective_apply {E : Type*} {n : ℕ} (J_comp : Fin n → E → ℝ) (θ : E) :
    finiteSumObjective J_comp θ = (n : ℝ)⁻¹ * ∑ i : Fin n, J_comp i θ := rfl

/-- When all $n > 0$ component functions equal $J$, `finiteSumObjective` coincides with $J$. -/
theorem finiteSumObjective_const {E : Type*} {n : ℕ} (hn : 0 < n) (J : E → ℝ) :
    finiteSumObjective (fun _ : Fin n ↦ J) = J := by
  funext θ
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [finiteSumObjective_apply, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn']

section NormedDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Fréchet differentiability of `finiteSumObjective`. -/
theorem differentiableAt_finiteSumObjective {n : ℕ} {J_comp : Fin n → E → ℝ} {θ : E}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (J_comp i) θ) :
    DifferentiableAt ℝ (finiteSumObjective J_comp) θ :=
  differentiableAt_const _ |>.mul (DifferentiableAt.fun_sum fun i _ ↦ hdiff i)

/-- Global Fréchet differentiability of `finiteSumObjective`. -/
theorem differentiable_finiteSumObjective {n : ℕ} {J_comp : Fin n → E → ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (J_comp i)) :
    Differentiable ℝ (finiteSumObjective J_comp) :=
  fun θ ↦ differentiableAt_finiteSumObjective fun i ↦ hdiff i θ

end NormedDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hilbert-space gradient of `finiteSumObjective J_comp` at $\theta$ is the average of the
component gradients $\frac{1}{n} \sum_{i=0}^{n-1} \nabla J_i(\theta)$. -/
theorem hasGradientAt_finiteSumObjective {n : ℕ} {J_comp : Fin n → E → ℝ} {θ : E}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (J_comp i) θ) :
    HasGradientAt (finiteSumObjective J_comp) ((n : ℝ)⁻¹ • ∑ i : Fin n, ∇ (J_comp i) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
  have hsum : HasFDerivAt (fun x : E ↦ ∑ i : Fin n, J_comp i x)
      (∑ i : Fin n, (toDual ℝ E) (∇ (J_comp i) θ)) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasGradientAt.hasFDerivAt
  simpa [finiteSumObjective_def] using hsum.const_mul (n : ℝ)⁻¹

/-- Explicit gradient formula for `finiteSumObjective J_comp` at $\theta$. -/
theorem gradient_finiteSumObjective {n : ℕ} {J_comp : Fin n → E → ℝ} {θ : E}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (J_comp i) θ) :
    ∇ (finiteSumObjective J_comp) θ = (n : ℝ)⁻¹ • ∑ i : Fin n, ∇ (J_comp i) θ :=
  (hasGradientAt_finiteSumObjective hdiff).gradient

/-- An objective $J : E \to \mathbb{R}$ is $L$-Lipschitz smooth if $0 \le L$, $J$ is everywhere
Fréchet differentiable, and its gradient $\nabla J$ is $L$-Lipschitz continuous, formalized via
`TauCeti.HasLipschitzGrad L J (∇ J)`. -/
abbrev IsLipschitzSmooth (J : E → ℝ) (L : ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L J (∇ J)

/-- Definitional identification of `IsLipschitzSmooth` with `TauCeti.HasLipschitzGrad`. -/
theorem isLipschitzSmooth_eq_hasLipschitzGrad (J : E → ℝ) (L : ℝ) :
    IsLipschitzSmooth J L = TauCeti.HasLipschitzGrad L J (∇ J) := rfl

/-- Characterization of `IsLipschitzSmooth` as nonnegativity of $L$, Fréchet differentiability
of $J$, and $L$-Lipschitz continuity of $\nabla J$. -/
@[grind =]
theorem isLipschitzSmooth_iff (J : E → ℝ) (L : ℝ) :
    IsLipschitzSmooth J L ↔
      0 ≤ L ∧ Differentiable ℝ J ∧ ∀ θ₁ θ₂ : E, ‖∇ J θ₁ - ∇ J θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  rw [isLipschitzSmooth_eq_hasLipschitzGrad, TauCeti.hasLipschitzGrad_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hf θ ↦ ?_, fun hd θ ↦ ?_⟩
  · exact (hasGradientAt_iff_hasFDerivAt.mpr (hf θ)).differentiableAt
  · exact hasGradientAt_iff_hasFDerivAt.mp (hd θ).hasGradientAt

/-- Propositional unfolding of `IsLipschitzSmooth`. -/
theorem isLipschitzSmooth_def (J : E → ℝ) (L : ℝ) :
    IsLipschitzSmooth J L =
      (0 ≤ L ∧ Differentiable ℝ J ∧ ∀ θ₁ θ₂ : E, ‖∇ J θ₁ - ∇ J θ₂‖ ≤ L * ‖θ₁ - θ₂‖) :=
  propext (isLipschitzSmooth_iff J L)

/-- The class $\mathcal{J}_n(L)$ of $n$-component finite-sum $L$-Lipschitz-smooth objectives. -/
def finiteSumLipschitzSmooth (n : ℕ) (L : ℝ) : Set (E → ℝ) :=
  {J | 0 < n ∧ ∃ J_comp : Fin n → E → ℝ,
    J = finiteSumObjective J_comp ∧ ∀ i : Fin n, IsLipschitzSmooth (J_comp i) L}

/-- Definitional unfolding of `finiteSumLipschitzSmooth`. -/
theorem finiteSumLipschitzSmooth_def (n : ℕ) (L : ℝ) :
    finiteSumLipschitzSmooth (E := E) n L =
      {J | 0 < n ∧ ∃ J_comp : Fin n → E → ℝ,
        J = finiteSumObjective J_comp ∧ ∀ i : Fin n, IsLipschitzSmooth (J_comp i) L} := rfl

@[simp, grind =]
theorem mem_finiteSumLipschitzSmooth_iff {n : ℕ} {L : ℝ} {J : E → ℝ} :
    J ∈ finiteSumLipschitzSmooth n L ↔
      0 < n ∧ ∃ J_comp : Fin n → E → ℝ,
        J = finiteSumObjective J_comp ∧ ∀ i : Fin n, IsLipschitzSmooth (J_comp i) L := Iff.rfl

/-- Every objective in `finiteSumLipschitzSmooth n L` is itself $L$-Lipschitz smooth. -/
theorem isLipschitzSmooth_of_mem_finiteSumLipschitzSmooth {n : ℕ} {L : ℝ} {J : E → ℝ}
    (hJ : J ∈ finiteSumLipschitzSmooth n L) : IsLipschitzSmooth J L := by
  rcases hJ with ⟨hn, J_comp, rfl, hcomp⟩
  have hL : 0 ≤ L := (hcomp ⟨0, hn⟩).nonneg
  have hdiff : ∀ i : Fin n, Differentiable ℝ (J_comp i) :=
    fun i ↦ ((isLipschitzSmooth_iff (J_comp i) L).mp (hcomp i)).2.1
  have hlip : ∀ i : Fin n, ∀ θ₁ θ₂ : E, ‖∇ (J_comp i) θ₁ - ∇ (J_comp i) θ₂‖ ≤ L * ‖θ₁ - θ₂‖ :=
    fun i ↦ (hcomp i).lipschitz
  rw [isLipschitzSmooth_iff]
  refine ⟨hL, differentiable_finiteSumObjective hdiff, fun θ₁ θ₂ ↦ ?_⟩
  rw [gradient_finiteSumObjective fun i ↦ hdiff i θ₁,
    gradient_finiteSumObjective fun i ↦ hdiff i θ₂,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ i : Fin n, (∇ (J_comp i) θ₁ - ∇ (J_comp i) θ₂)‖ ≤ (n : ℝ) * (L * ‖θ₁ - θ₂‖) := by
    calc ‖∑ i : Fin n, (∇ (J_comp i) θ₁ - ∇ (J_comp i) θ₂)‖
        ≤ ∑ i : Fin n, ‖∇ (J_comp i) θ₁ - ∇ (J_comp i) θ₂‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, L * ‖θ₁ - θ₂‖ := Finset.sum_le_sum fun i _ ↦ hlip i θ₁ θ₂
      _ = (n : ℝ) * (L * ‖θ₁ - θ₂‖) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (∇ (J_comp i) θ₁ - ∇ (J_comp i) θ₂)‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖θ₁ - θ₂‖)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = L * ‖θ₁ - θ₂‖ := by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Every $L$-Lipschitz-smooth objective belongs to `finiteSumLipschitzSmooth n L` for $n > 0$. -/
theorem mem_finiteSumLipschitzSmooth_of_isLipschitzSmooth {n : ℕ} {L : ℝ} {J : E → ℝ}
    (hn : 0 < n) (hJ : IsLipschitzSmooth J L) : J ∈ finiteSumLipschitzSmooth n L :=
  ⟨hn, fun _ ↦ J, (finiteSumObjective_const hn J).symm, fun _ ↦ hJ⟩

/-- Two-sided quadratic Taylor bound for an $L$-Lipschitz-smooth objective $J$. -/
theorem abs_sub_sub_inner_le_of_isLipschitzSmooth {J : E → ℝ} {L : ℝ}
    (hJ : IsLipschitzSmooth J L) (θ θ' : E) :
    |J θ' - J θ - ⟪∇ J θ, θ' - θ⟫_ℝ| ≤ (L / 2) * ‖θ' - θ‖ ^ 2 :=
  hJ.abs_sub_sub_inner_le θ θ'

/-- Quadratic ascent lower bound for an $L$-Lipschitz-smooth objective $J$. -/
theorem ascent_lower_bound_of_isLipschitzSmooth {J : E → ℝ} {L : ℝ}
    (hJ : IsLipschitzSmooth J L) (θ θ' : E) :
    J θ + ⟪∇ J θ, θ' - θ⟫_ℝ - (L / 2) * ‖θ' - θ‖ ^ 2 ≤ J θ' := by
  have h := (abs_le.mp (abs_sub_sub_inner_le_of_isLipschitzSmooth hJ θ θ')).1
  linarith

/-- Quadratic ascent lower bound for $J \in \mathrm{finiteSumLipschitzSmooth}\; n\; L$. -/
theorem ascent_lower_bound_of_mem_finiteSumLipschitzSmooth {n : ℕ} {L : ℝ} {J : E → ℝ}
    (hJ : J ∈ finiteSumLipschitzSmooth n L) (θ θ' : E) :
    J θ + ⟪∇ J θ, θ' - θ⟫_ℝ - (L / 2) * ‖θ' - θ‖ ^ 2 ≤ J θ' :=
  ascent_lower_bound_of_isLipschitzSmooth (isLipschitzSmooth_of_mem_finiteSumLipschitzSmooth hJ)
    θ θ'

/-- An objective $J : E \to \mathbb{R}$ has $\sigma$-bounded gradients if $\|\nabla J(\theta)\|
\le \sigma$ everywhere. -/
def HasBoundedGradient (J : E → ℝ) (σ : ℝ) : Prop := ∀ θ : E, ‖∇ J θ‖ ≤ σ

/-- Definitional unfolding of `HasBoundedGradient`. -/
theorem hasBoundedGradient_def (J : E → ℝ) (σ : ℝ) :
    HasBoundedGradient J σ = (∀ θ : E, ‖∇ J θ‖ ≤ σ) := rfl

@[simp, grind =]
theorem hasBoundedGradient_iff (J : E → ℝ) (σ : ℝ) :
    HasBoundedGradient J σ ↔ ∀ θ : E, ‖∇ J θ‖ ≤ σ := Iff.rfl

/-- If $J$ has $\sigma$-bounded gradients, then $\|\nabla J(\theta)\|^2 \le \sigma^2$. -/
theorem norm_gradient_sq_le_of_hasBoundedGradient {J : E → ℝ} {σ : ℝ}
    (hJ : HasBoundedGradient J σ) (θ : E) : ‖∇ J θ‖ ^ 2 ≤ σ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (hJ θ) 2

/-- Componentwise $\sigma$-bounded gradients ($\sigma \ge 0$) transfer to `finiteSumObjective`. -/
theorem hasBoundedGradient_finiteSumObjective {n : ℕ} {J_comp : Fin n → E → ℝ} {σ : ℝ}
    (hdiff : ∀ i : Fin n, Differentiable ℝ (J_comp i))
    (hbdd : ∀ i : Fin n, HasBoundedGradient (J_comp i) σ) (hσ : 0 ≤ σ) :
    HasBoundedGradient (finiteSumObjective J_comp) σ := by
  intro θ
  rw [gradient_finiteSumObjective fun i ↦ hdiff i θ, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hσ]
  · have hsum : ‖∑ i : Fin n, ∇ (J_comp i) θ‖ ≤ (n : ℝ) * σ := by
      calc ‖∑ i : Fin n, ∇ (J_comp i) θ‖
          ≤ ∑ i : Fin n, ‖∇ (J_comp i) θ‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, σ := Finset.sum_le_sum fun i _ ↦ hbdd i θ
        _ = (n : ℝ) * σ := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, ∇ (J_comp i) θ‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * σ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = σ := by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

end SmoothObjectives

/-! ### 2. Clipped importance sampling weights and off-policy second moments -/

section ClippedImportanceWeights

/-- Interval clipping $\mathrm{clip}(x, \underline{w}, \bar{w}) =
\max(\underline{w}, \min(\bar{w}, x))$. -/
def clipInterval (w_low w_high x : ℝ) : ℝ := max w_low (min w_high x)

/-- Definitional unfolding of `clipInterval`. -/
theorem clipInterval_def (w_low w_high x : ℝ) :
    clipInterval w_low w_high x = max w_low (min w_high x) := rfl

@[simp, grind =]
theorem clipInterval_apply (w_low w_high x : ℝ) :
    clipInterval w_low w_high x = max w_low (min w_high x) := rfl

/-- Lower bound $\underline{w} \le \mathrm{clipInterval}\; \underline{w}\; \bar{w}\; x$. -/
theorem le_clipInterval (w_low w_high x : ℝ) : w_low ≤ clipInterval w_low w_high x :=
  le_max_left _ _

/-- Upper bound $\mathrm{clipInterval}\; \underline{w}\; \bar{w}\; x \le \bar{w}$ for
$\underline{w} \le \bar{w}$. -/
theorem clipInterval_le {w_low w_high : ℝ} (hw : w_low ≤ w_high) (x : ℝ) :
    clipInterval w_low w_high x ≤ w_high := max_le hw (min_le_left _ _)

/-- Interval membership $\mathrm{clipInterval}\; \underline{w}\; \bar{w}\; x \in
[\underline{w}, \bar{w}]$ for $\underline{w} \le \bar{w}$. -/
theorem clipInterval_mem_Icc {w_low w_high : ℝ} (hw : w_low ≤ w_high) (x : ℝ) :
    clipInterval w_low w_high x ∈ Icc w_low w_high :=
  ⟨le_clipInterval w_low w_high x, clipInterval_le hw x⟩

/-- Interval clipping fixes every point $x \in [\underline{w}, \bar{w}]$. -/
theorem clipInterval_eq_self {w_low w_high x : ℝ} (hx : x ∈ Icc w_low w_high) :
    clipInterval w_low w_high x = x := by
  rw [clipInterval_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Positivity of `clipInterval w_low w_high x` whenever $0 < \underline{w}$. -/
theorem clipInterval_pos {w_low w_high : ℝ} (hlow : 0 < w_low) (x : ℝ) :
    0 < clipInterval w_low w_high x := hlow.trans_le (le_clipInterval w_low w_high x)

/-- Interval clipping is $1$-Lipschitz. -/
theorem abs_clipInterval_sub_clipInterval_le (w_low w_high x y : ℝ) :
    |clipInterval w_low w_high x - clipInterval w_low w_high y| ≤ |x - y| := by
  simp only [clipInterval_apply, max_def, min_def]
  split_ifs <;>
    (rw [abs_le]; constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)])

/-- Importance sampling ratio $r(v) = \pi_\theta(v) / \pi_\phi(v)$. -/
noncomputable def importanceRatio {α : Type*} (π_θ π_φ : α → ℝ) (v : α) : ℝ := π_θ v / π_φ v

/-- Definitional unfolding of `importanceRatio`. -/
theorem importanceRatio_def {α : Type*} (π_θ π_φ : α → ℝ) :
    importanceRatio π_θ π_φ = fun v ↦ π_θ v / π_φ v := rfl

@[simp, grind =]
theorem importanceRatio_apply {α : Type*} (π_θ π_φ : α → ℝ) (v : α) :
    importanceRatio π_θ π_φ v = π_θ v / π_φ v := rfl

/-- Clipped importance sampling weight $w(v) = \mathrm{clip}(\pi_\theta(v)/\pi_\phi(v),
\underline{w}, \bar{w})$. -/
noncomputable def clippedImportanceWeight {α : Type*} (w_low w_high : ℝ)
    (π_θ π_φ : α → ℝ) (v : α) : ℝ :=
  clipInterval w_low w_high (importanceRatio π_θ π_φ v)

/-- Definitional unfolding of `clippedImportanceWeight`. -/
theorem clippedImportanceWeight_def {α : Type*} (w_low w_high : ℝ) (π_θ π_φ : α → ℝ) :
    clippedImportanceWeight w_low w_high π_θ π_φ =
      fun v ↦ clipInterval w_low w_high (importanceRatio π_θ π_φ v) := rfl

@[simp, grind =]
theorem clippedImportanceWeight_apply {α : Type*} (w_low w_high : ℝ)
    (π_θ π_φ : α → ℝ) (v : α) :
    clippedImportanceWeight w_low w_high π_θ π_φ v =
      clipInterval w_low w_high (importanceRatio π_θ π_φ v) := rfl

/-- Lower bound $\underline{w} \le \mathrm{clippedImportanceWeight}\; \underline{w}\; \bar{w}\;
\pi_\theta\; \pi_\phi\; v$. -/
theorem le_clippedImportanceWeight {α : Type*} (w_low w_high : ℝ)
    (π_θ π_φ : α → ℝ) (v : α) : w_low ≤ clippedImportanceWeight w_low w_high π_θ π_φ v :=
  le_clipInterval w_low w_high _

/-- Upper bound for `clippedImportanceWeight` whenever $\underline{w} \le \bar{w}$. -/
theorem clippedImportanceWeight_le {α : Type*} {w_low w_high : ℝ} (hw : w_low ≤ w_high)
    (π_θ π_φ : α → ℝ) (v : α) : clippedImportanceWeight w_low w_high π_θ π_φ v ≤ w_high :=
  clipInterval_le hw _

/-- Interval membership for `clippedImportanceWeight` whenever $\underline{w} \le \bar{w}$. -/
theorem clippedImportanceWeight_mem_Icc {α : Type*} {w_low w_high : ℝ} (hw : w_low ≤ w_high)
    (π_θ π_φ : α → ℝ) (v : α) :
    clippedImportanceWeight w_low w_high π_θ π_φ v ∈ Icc w_low w_high :=
  clipInterval_mem_Icc hw _

/-- Positivity of `clippedImportanceWeight` whenever $0 < \underline{w}$. -/
theorem clippedImportanceWeight_pos {α : Type*} {w_low w_high : ℝ} (hlow : 0 < w_low)
    (π_θ π_φ : α → ℝ) (v : α) : 0 < clippedImportanceWeight w_low w_high π_θ π_φ v :=
  clipInterval_pos hlow _

/-- Exact change-of-measure identity for the off-policy second moment on finite support. -/
theorem sum_offPolicy_second_moment_eq {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {π_θ π_φ : α → ℝ} (hφ : ∀ v : α, π_φ v ≠ 0) (g : α → E) :
    ∑ v : α, π_φ v * ‖importanceRatio π_θ π_φ v • g v‖ ^ 2 =
      ∑ v : α, π_θ v * importanceRatio π_θ π_φ v * ‖g v‖ ^ 2 := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hφv : π_φ v ≠ 0 := hφ v
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, importanceRatio_apply]
  field_simp [hφv]

/-- Off-policy second-moment bound under bounded density ratio
$\pi_\theta(v)/\pi_\phi(v) \le \bar{w}$ and $\sum_v \pi_\theta(v) \|g(v)\|^2 \le \sigma^2$. -/
theorem sum_offPolicy_second_moment_le {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {π_θ π_φ : α → ℝ} {w_high σ : ℝ} {g : α → E}
    (hθ : ∀ v : α, 0 ≤ π_θ v) (hφ : ∀ v : α, 0 < π_φ v)
    (hratio : ∀ v : α, importanceRatio π_θ π_φ v ≤ w_high) (hw_high : 0 ≤ w_high)
    (hsecond : ∑ v : α, π_θ v * ‖g v‖ ^ 2 ≤ σ ^ 2) :
    ∑ v : α, π_φ v * ‖importanceRatio π_θ π_φ v • g v‖ ^ 2 ≤ w_high * σ ^ 2 := by
  rw [sum_offPolicy_second_moment_eq (fun v ↦ (hφ v).ne') g]
  calc ∑ v : α, π_θ v * importanceRatio π_θ π_φ v * ‖g v‖ ^ 2
      ≤ ∑ v : α, w_high * (π_θ v * ‖g v‖ ^ 2) := Finset.sum_le_sum fun v _ ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hratio v) (hθ v)
        linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g v‖)]
    _ = w_high * ∑ v : α, π_θ v * ‖g v‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ w_high * σ ^ 2 := mul_le_mul_of_nonneg_left hsecond hw_high

/-- Off-policy second-moment bound for any clipped importance weight $w_c(v)$ satisfying
$0 \le w_c(v) \le \pi_\theta(v)/\pi_\phi(v)$ and $w_c(v) \le \bar{w}$. -/
theorem sum_clipped_offPolicy_second_moment_le {α E : Type*} [Fintype α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {π_θ π_φ w_c : α → ℝ} {w_high σ : ℝ}
    {g : α → E} (hθ : ∀ v : α, 0 ≤ π_θ v) (hφ : ∀ v : α, 0 < π_φ v)
    (hw_nonneg : ∀ v : α, 0 ≤ w_c v) (hw_le_ratio : ∀ v : α, w_c v ≤ importanceRatio π_θ π_φ v)
    (hw_le_high : ∀ v : α, w_c v ≤ w_high) (hw_high : 0 ≤ w_high)
    (hsecond : ∑ v : α, π_θ v * ‖g v‖ ^ 2 ≤ σ ^ 2) :
    ∑ v : α, π_φ v * ‖w_c v • g v‖ ^ 2 ≤ w_high * σ ^ 2 := by
  calc ∑ v : α, π_φ v * ‖w_c v • g v‖ ^ 2
      ≤ ∑ v : α, w_high * (π_θ v * ‖g v‖ ^ 2) := Finset.sum_le_sum fun v _ ↦ by
        have hφv : 0 < π_φ v := hφ v
        have hw_sq : w_c v ^ 2 ≤ importanceRatio π_θ π_φ v * w_high := by
          rw [sq]
          exact mul_le_mul (hw_le_ratio v) (hw_le_high v) (hw_nonneg v)
            (div_nonneg (hθ v) hφv.le)
        have hφ_mul : π_φ v * w_c v ^ 2 ≤ w_high * π_θ v := by
          have hmul := mul_le_mul_of_nonneg_left hw_sq hφv.le
          have heq : π_φ v * (importanceRatio π_θ π_φ v * w_high) = w_high * π_θ v := by
            rw [importanceRatio_apply]; field_simp [hφv.ne']
          linarith
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        linarith [mul_le_mul_of_nonneg_right hφ_mul (sq_nonneg ‖g v‖)]
    _ = w_high * ∑ v : α, π_θ v * ‖g v‖ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ w_high * σ ^ 2 := mul_le_mul_of_nonneg_left hsecond hw_high

/-- Off-policy second-moment bound directly for `clippedImportanceWeight` when
$\underline{w} \le \pi_\theta(v)/\pi_\phi(v)$ everywhere on finite support. -/
theorem sum_clippedImportanceWeight_second_moment_le_of_le_ratio {α E : Type*} [Fintype α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {π_θ π_φ : α → ℝ} {w_low w_high σ : ℝ}
    {g : α → E} (hθ : ∀ v : α, 0 ≤ π_θ v) (hφ : ∀ v : α, 0 < π_φ v)
    (hw_low : 0 ≤ w_low) (hw : w_low ≤ w_high)
    (hlow_le : ∀ v : α, w_low ≤ importanceRatio π_θ π_φ v)
    (hsecond : ∑ v : α, π_θ v * ‖g v‖ ^ 2 ≤ σ ^ 2) :
    ∑ v : α, π_φ v * ‖clippedImportanceWeight w_low w_high π_θ π_φ v • g v‖ ^ 2 ≤
      w_high * σ ^ 2 :=
  sum_clipped_offPolicy_second_moment_le hθ hφ
    (fun v ↦ hw_low.trans (le_clippedImportanceWeight w_low w_high π_θ π_φ v))
    (fun v ↦ max_le (hlow_le v) (min_le_right _ _))
    (fun v ↦ clippedImportanceWeight_le hw π_θ π_φ v)
    (hw_low.trans hw) hsecond

/-- Unconditional off-policy second-moment bound for `clippedImportanceWeight` whenever
$0 \le \underline{w} \le \bar{w}$ and both $\pi_\theta$ and $\pi_\phi$ have second moments
bounded by $\sigma^2$. -/
theorem sum_clippedImportanceWeight_second_moment_le {α E : Type*} [Fintype α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {π_θ π_φ : α → ℝ} {w_low w_high σ : ℝ}
    {g : α → E} (hθ : ∀ v : α, 0 ≤ π_θ v) (hφ : ∀ v : α, 0 < π_φ v)
    (hw_low : 0 ≤ w_low) (hw : w_low ≤ w_high)
    (hsecond_θ : ∑ v : α, π_θ v * ‖g v‖ ^ 2 ≤ σ ^ 2)
    (hsecond_φ : ∑ v : α, π_φ v * ‖g v‖ ^ 2 ≤ σ ^ 2) :
    ∑ v : α, π_φ v * ‖clippedImportanceWeight w_low w_high π_θ π_φ v • g v‖ ^ 2 ≤
      (w_low ^ 2 + w_high) * σ ^ 2 := by
  have hw_high : 0 ≤ w_high := hw_low.trans hw
  calc ∑ v : α, π_φ v * ‖clippedImportanceWeight w_low w_high π_θ π_φ v • g v‖ ^ 2
      ≤ ∑ v : α, (w_low ^ 2 * (π_φ v * ‖g v‖ ^ 2) + w_high * (π_θ v * ‖g v‖ ^ 2)) :=
        Finset.sum_le_sum fun v _ ↦ by
          have hφv : 0 < π_φ v := hφ v
          have hr_nonneg : 0 ≤ importanceRatio π_θ π_φ v := div_nonneg (hθ v) hφv.le
          have hw_nonneg : 0 ≤ clippedImportanceWeight w_low w_high π_θ π_φ v :=
            hw_low.trans (le_clippedImportanceWeight w_low w_high π_θ π_φ v)
          have hw_sq :
              clippedImportanceWeight w_low w_high π_θ π_φ v ^ 2 ≤
                w_low ^ 2 + w_high * importanceRatio π_θ π_φ v := by
            rcases le_or_gt (importanceRatio π_θ π_φ v) w_low with hle | hgt
            · have hw_le_low : clippedImportanceWeight w_low w_high π_θ π_φ v ≤ w_low :=
                max_le le_rfl ((min_le_right _ _).trans hle)
              have hsq : clippedImportanceWeight w_low w_high π_θ π_φ v ^ 2 ≤ w_low ^ 2 :=
                pow_le_pow_left₀ hw_nonneg hw_le_low 2
              linarith [mul_nonneg hw_high hr_nonneg]
            · have hw_le_r :
                  clippedImportanceWeight w_low w_high π_θ π_φ v ≤
                    importanceRatio π_θ π_φ v :=
                max_le hgt.le (min_le_right _ _)
              have hsq :
                  clippedImportanceWeight w_low w_high π_θ π_φ v ^ 2 ≤
                    w_high * importanceRatio π_θ π_φ v := by
                rw [sq]
                exact mul_le_mul (clippedImportanceWeight_le hw π_θ π_φ v) hw_le_r
                  hw_nonneg hw_high
              linarith [sq_nonneg w_low]
          have hφ_mul :
              π_φ v * clippedImportanceWeight w_low w_high π_θ π_φ v ^ 2 ≤
                w_low ^ 2 * π_φ v + w_high * π_θ v := by
            have hmul := mul_le_mul_of_nonneg_left hw_sq hφv.le
            have heq :
                π_φ v * (w_low ^ 2 + w_high * importanceRatio π_θ π_φ v) =
                  w_low ^ 2 * π_φ v + w_high * π_θ v := by
              rw [importanceRatio_apply]; field_simp [hφv.ne']
            linarith
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hg_mul := mul_le_mul_of_nonneg_right hφ_mul (sq_nonneg ‖g v‖)
          linarith
    _ = w_low ^ 2 * ∑ v : α, π_φ v * ‖g v‖ ^ 2 + w_high * ∑ v : α, π_θ v * ‖g v‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ w_low ^ 2 * σ ^ 2 + w_high * σ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsecond_φ (sq_nonneg w_low))
          (mul_le_mul_of_nonneg_left hsecond_θ hw_high)
    _ = (w_low ^ 2 + w_high) * σ ^ 2 := by ring

end ClippedImportanceWeights

/-! ### 3. Learning rate schedule, policy gradient iterates, and convergence guarantee -/

section PolicyGradientConvergence

/-- Step-size scale constant $c = \sqrt{2(J(\theta^*) - J(\theta^0)) / (L \sigma^2 \bar{w})}$. -/
noncomputable def rateConstant (J_star J_zero L σ w_high : ℝ) : ℝ :=
  Real.sqrt (2 * (J_star - J_zero) / (L * σ ^ 2 * w_high))

/-- Definitional unfolding of `rateConstant`. -/
theorem rateConstant_def (J_star J_zero L σ w_high : ℝ) :
    rateConstant J_star J_zero L σ w_high =
      Real.sqrt (2 * (J_star - J_zero) / (L * σ ^ 2 * w_high)) := rfl

/-- Nonnegativity of `rateConstant`. -/
theorem rateConstant_nonneg (J_star J_zero L σ w_high : ℝ) :
    0 ≤ rateConstant J_star J_zero L σ w_high := Real.sqrt_nonneg _

/-- Constant learning rate $\alpha_k = \alpha = c / \sqrt{K}$ over $K$ steps. -/
noncomputable def constantLearningRate (J_star J_zero L σ w_high : ℝ) (K : ℕ) : ℝ :=
  rateConstant J_star J_zero L σ w_high / Real.sqrt (K : ℝ)

/-- Definitional unfolding of `constantLearningRate`. -/
theorem constantLearningRate_def (J_star J_zero L σ w_high : ℝ) (K : ℕ) :
    constantLearningRate J_star J_zero L σ w_high K =
      rateConstant J_star J_zero L σ w_high / Real.sqrt (K : ℝ) := rfl

/-- Nonnegativity of `constantLearningRate`. -/
theorem constantLearningRate_nonneg (J_star J_zero L σ w_high : ℝ) (K : ℕ) :
    0 ≤ constantLearningRate J_star J_zero L σ w_high K :=
  div_nonneg (rateConstant_nonneg J_star J_zero L σ w_high) (Real.sqrt_nonneg _)

/-- Stochastic policy gradient ascent trajectory
$\theta^{k+1}(\omega) = \theta^k(\omega) + \alpha G_k(\theta^k(\omega), \omega)$. -/
def stochPolicyGradAscent {Ω E : Type*} [Add E] [SMul ℝ E]
    (G : ℕ → E → Ω → E) (α : ℝ) (θ₀ : E) : ℕ → Ω → E
  | 0, _ => θ₀
  | k + 1, ω =>
      let θ_k := stochPolicyGradAscent G α θ₀ k ω
      θ_k + α • G k θ_k ω

/-- Definitional unfolding of `stochPolicyGradAscent` at step $0$. -/
@[simp, grind =]
theorem stochPolicyGradAscent_zero {Ω E : Type*} [Add E] [SMul ℝ E]
    (G : ℕ → E → Ω → E) (α : ℝ) (θ₀ : E) (ω : Ω) :
    stochPolicyGradAscent G α θ₀ 0 ω = θ₀ := rfl

/-- Definitional unfolding of `stochPolicyGradAscent` at step $k + 1$. -/
@[simp, grind =]
theorem stochPolicyGradAscent_succ {Ω E : Type*} [Add E] [SMul ℝ E]
    (G : ℕ → E → Ω → E) (α : ℝ) (θ₀ : E) (k : ℕ) (ω : Ω) :
    stochPolicyGradAscent G α θ₀ (k + 1) ω =
      stochPolicyGradAscent G α θ₀ k ω + α • G k (stochPolicyGradAscent G α θ₀ k ω) ω := rfl

/-- At learning rate $\alpha = 0$, every stochastic gradient ascent iterate equals $\theta_0$. -/
@[simp, grind =]
theorem stochPolicyGradAscent_zero_lr {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : ℕ → E → Ω → E) (θ₀ : E) (k : ℕ) (ω : Ω) :
    stochPolicyGradAscent G 0 θ₀ k ω = θ₀ := by
  induction k with | zero => rfl | succ k ih => simp [ih]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Deterministic policy gradient trajectory
$\theta^{k+1} = \theta^k + \alpha w_k \nabla J(\theta^k)$. -/
noncomputable def policyGradientIterates (J : E → ℝ) (α : ℝ) (w : ℕ → ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 =>
      let θ_k := policyGradientIterates J α w θ₀ k
      θ_k + (α * w k) • ∇ J θ_k

/-- Definitional unfolding of `policyGradientIterates` at step $0$. -/
@[simp, grind =]
theorem policyGradientIterates_zero (J : E → ℝ) (α : ℝ) (w : ℕ → ℝ) (θ₀ : E) :
    policyGradientIterates J α w θ₀ 0 = θ₀ := rfl

/-- Definitional unfolding of `policyGradientIterates` at step $k + 1$. -/
@[simp, grind =]
theorem policyGradientIterates_succ (J : E → ℝ) (α : ℝ) (w : ℕ → ℝ) (θ₀ : E) (k : ℕ) :
    policyGradientIterates J α w θ₀ (k + 1) =
      policyGradientIterates J α w θ₀ k +
        (α * w k) • ∇ J (policyGradientIterates J α w θ₀ k) := rfl

/-- At learning rate $\alpha = 0$, every deterministic iterate equals $\theta_0$. -/
theorem policyGradientIterates_zero_lr (J : E → ℝ) (w : ℕ → ℝ) (θ₀ : E) (k : ℕ) :
    policyGradientIterates J 0 w θ₀ k = θ₀ := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Expected one-step ascent inequality for `stochPolicyGradAscent` on an $L$-Lipschitz-smooth
objective $J$. -/
theorem one_step_expected_ascent_stochPolicyGradAscent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {J : E → ℝ} {L α : ℝ} {G : ℕ → E → Ω → E} {θ₀ : E} {k : ℕ}
    (hJ : IsLipschitzSmooth J L) (hα : 0 ≤ α)
    (hint_Jk : Integrable (fun ω ↦ J (stochPolicyGradAscent G α θ₀ k ω)) μ)
    (hint_Jnext : Integrable (fun ω ↦ J (stochPolicyGradAscent G α θ₀ (k + 1) ω)) μ)
    (hint_inner : Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G α θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G α θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ) :
    let θ := stochPolicyGradAscent G α θ₀
    α * ∫ ω, ⟪∇ J (θ k ω), G k (θ k ω) ω⟫_ℝ ∂μ ≤
      (∫ ω, J (θ (k + 1) ω) ∂μ - ∫ ω, J (θ k ω) ∂μ) +
        (L * α ^ 2 / 2) * ∫ ω, ‖G k (θ k ω) ω‖ ^ 2 ∂μ := by
  intro θ
  have hpt : ∀ ω : Ω,
      α * ⟪∇ J (θ k ω), G k (θ k ω) ω⟫_ℝ ≤
        (J (θ (k + 1) ω) - J (θ k ω)) + (L * α ^ 2 / 2) * ‖G k (θ k ω) ω‖ ^ 2 := fun ω ↦ by
    have hstep : θ (k + 1) ω - θ k ω = α • G k (θ k ω) ω := by simp [θ, stochPolicyGradAscent_succ]
    have hasc := ascent_lower_bound_of_isLipschitzSmooth hJ (θ k ω) (θ (k + 1) ω)
    rw [hstep, inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow] at hasc
    linarith
  have hlhs : Integrable (fun ω ↦ α * ⟪∇ J (θ k ω), G k (θ k ω) ω⟫_ℝ) μ := hint_inner.const_mul α
  have hsub : Integrable (fun ω ↦ J (θ (k + 1) ω) - J (θ k ω)) μ := hint_Jnext.sub hint_Jk
  have hnorm' : Integrable (fun ω ↦ (L * α ^ 2 / 2) * ‖G k (θ k ω) ω‖ ^ 2) μ :=
    hint_norm.const_mul (L * α ^ 2 / 2)
  have hrhs : Integrable (fun ω ↦
      (J (θ (k + 1) ω) - J (θ k ω)) + (L * α ^ 2 / 2) * ‖G k (θ k ω) ω‖ ^ 2) μ :=
    hsub.add hnorm'
  have hmono := integral_mono hlhs hrhs hpt
  rw [integral_const_mul, integral_add hsub hnorm', integral_sub hint_Jnext hint_Jk,
    integral_const_mul] at hmono
  exact hmono

/-- Telescoping expected gradient-norm sum inequality over $K$ steps of
`stochPolicyGradAscent`. -/
theorem sum_expected_grad_norm_sq_stochPolicyGradAscent_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {J : E → ℝ} {L σ α w_low w_high : ℝ}
    {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ}
    (hJ : IsLipschitzSmooth J L) (hL : 0 ≤ L) (hopt : ∀ θ : E, J θ ≤ J θ_star) (hα : 0 ≤ α)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦ J (stochPolicyGradAscent G α θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G α θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G α θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let θ_k := stochPolicyGradAscent G α θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let θ_k := stochPolicyGradAscent G α θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let θ := stochPolicyGradAscent G α θ₀
    w_low * α * ∑ k ∈ Finset.range K, ∫ ω, ‖∇ J (θ k ω)‖ ^ 2 ∂μ ≤
      (J θ_star - J θ₀) + (K : ℝ) * ((L * α ^ 2 / 2) * (w_high * σ ^ 2)) := by
  intro θ
  have hterm : ∀ k ∈ Finset.range K,
      w_low * α * ∫ ω, ‖∇ J (θ k ω)‖ ^ 2 ∂μ ≤
        (∫ ω, J (θ (k + 1) ω) ∂μ - ∫ ω, J (θ k ω) ∂μ) +
          (L * α ^ 2 / 2) * (w_high * σ ^ 2) := fun k hk ↦ by
    have hkK : k < K := Finset.mem_range.mp hk
    have hstep := one_step_expected_ascent_stochPolicyGradAscent (G := G) (θ₀ := θ₀) (k := k)
      hJ hα (hint_J k hkK.le) (hint_J (k + 1) hkK) (hint_inner k hkK) (hint_norm k hkK)
    have hmul_align := mul_le_mul_of_nonneg_left (halign k hkK) hα
    have hquad := mul_le_mul_of_nonneg_left (hsecond k hkK) (by positivity : 0 ≤ L * α ^ 2 / 2)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k ↦ ∫ ω, J (θ k ω) ∂μ) K,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h0 : ∫ ω, J (θ 0 ω) ∂μ = J θ₀ := by simp [θ, stochPolicyGradAscent_zero]
  have hK : ∫ ω, J (θ K ω) ∂μ ≤ J θ_star := by
    simpa using integral_mono (hint_J K le_rfl) (integrable_const (J θ_star)) (fun ω ↦ hopt _)
  linarith

/-- At a global maximizer of an $L$-Lipschitz-smooth function ($L > 0$), the gradient vanishes. -/
private theorem norm_gradient_sq_eq_zero_of_isMax {J : E → ℝ} {L : ℝ} {θ₀ θ_star : E}
    (hJ : IsLipschitzSmooth J L) (hL : 0 < L)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hmax : J θ_star ≤ J θ₀) :
    ‖∇ J θ₀‖ ^ 2 = 0 := by
  have hasc := ascent_lower_bound_of_isLipschitzSmooth hJ θ₀ (θ₀ + L⁻¹ • ∇ J θ₀)
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (by positivity), mul_pow] at hasc
  have htop : J (θ₀ + L⁻¹ • ∇ J θ₀) ≤ J θ₀ := (hopt _).trans hmax
  have hcoef : L⁻¹ * ‖∇ J θ₀‖ ^ 2 - L / 2 * (L⁻¹ ^ 2 * ‖∇ J θ₀‖ ^ 2) =
      (2 * L)⁻¹ * ‖∇ J θ₀‖ ^ 2 := by field_simp [hL.ne']; ring
  nlinarith [sq_nonneg ‖∇ J θ₀‖, (by positivity : 0 < (2 * L)⁻¹)]

/-- Algebraic simplification of the telescoped bound at the scheduled learning rate. -/
private theorem rate_schedule_telescoped_eq {Δ L σ w_low w_high : ℝ} {K : ℕ} [NeZero K]
    (hΔ : 0 ≤ Δ) (hL : 0 < L) (hσ : 0 < σ) (hw_low : 0 < w_low) (hw_high : 0 < w_high) :
    let α := constantLearningRate Δ 0 L σ w_high K
    Δ + (K : ℝ) * ((L * α ^ 2 / 2) * (w_high * σ ^ 2)) =
      (K : ℝ) * (w_low * α) * (w_low⁻¹ * Real.sqrt (2 * Δ * L * w_high / (K : ℝ)) * σ) := by
  intro α
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have harg_nonneg : 0 ≤ 2 * Δ / (L * σ ^ 2 * w_high) := by positivity
  have hα_sq : α ^ 2 = (2 * Δ / (L * σ ^ 2 * w_high)) / (K : ℝ) := by
    dsimp [α, constantLearningRate, rateConstant]
    rw [sub_zero, div_pow, Real.sq_sqrt harg_nonneg, Real.sq_sqrt hK_pos.le]
  have h_lhs : Δ + (K : ℝ) * ((L * α ^ 2 / 2) * (w_high * σ ^ 2)) = 2 * Δ := by
    rw [hα_sq]; field_simp [hK_ne, hL.ne', hσ.ne', hw_high.ne']; ring
  have h_rhs :
      (K : ℝ) * (w_low * α) * (w_low⁻¹ * Real.sqrt (2 * Δ * L * w_high / (K : ℝ)) * σ) =
        2 * Δ := by
    dsimp [α, constantLearningRate, rateConstant]
    rw [sub_zero, Real.sqrt_div (by positivity : 0 ≤ 2 * Δ * L * w_high)]
    have hmul_cancel :
        (K : ℝ) * (w_low * (Real.sqrt (2 * Δ / (L * σ ^ 2 * w_high)) / Real.sqrt (K : ℝ))) *
          (w_low⁻¹ * (Real.sqrt (2 * Δ * L * w_high) / Real.sqrt (K : ℝ)) * σ) =
        ((K : ℝ) / (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ))) * (w_low * w_low⁻¹) *
          (Real.sqrt (2 * Δ / (L * σ ^ 2 * w_high)) * Real.sqrt (2 * Δ * L * w_high)) * σ := by
      ring
    rw [hmul_cancel, Real.mul_self_sqrt hK_pos.le, div_self hK_ne,
      mul_inv_cancel₀ hw_low.ne', one_mul, one_mul, ← Real.sqrt_mul harg_nonneg]
    have h_inside :
        2 * Δ / (L * σ ^ 2 * w_high) * (2 * Δ * L * w_high) = (2 * Δ / σ) ^ 2 := by
      field_simp [hL.ne', hσ.ne', hw_high.ne']
    rw [h_inside, Real.sqrt_sq (by positivity : 0 ≤ 2 * Δ / σ), div_mul_cancel₀ _ hσ.ne']
  rw [h_lhs, h_rhs]

/-- Average expected squared gradient norm bound over $K$ iterations of `stochPolicyGradAscent`
at the scheduled learning rate $\alpha = c / \sqrt{K}$. -/
theorem avg_expected_grad_norm_sq_stochPolicyGradAscent_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {J : E → ℝ} {L σ w_low w_high : ℝ}
    {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : IsLipschitzSmooth J L) (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦ J (stochPolicyGradAscent G
      (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  intro α
  let Δ := J θ_star - J θ₀
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hopt θ₀)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  by_cases hgap : J θ_star ≤ J θ₀
  · have hΔ0 : J θ_star - J θ₀ = 0 := le_antisymm (sub_nonpos.mpr hgap) hΔ
    have hα0 : α = 0 := by dsimp [α, constantLearningRate, rateConstant]; rw [hΔ0]; simp
    have hgrad0 : ‖∇ J θ₀‖ ^ 2 = 0 := norm_gradient_sq_eq_zero_of_isMax hJ hL hopt hgap
    have hsum0 : ∑ k : Fin K, ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hα0, hgrad0]
    rw [hsum0, mul_zero]; positivity
  · push Not at hgap
    have hΔ_pos : 0 < Δ := sub_pos.mpr hgap
    have hα_pos : 0 < α := by
      dsimp [α, constantLearningRate, rateConstant]
      have : 0 < 2 * Δ / (L * σ ^ 2 * w_high) := by positivity
      positivity
    have hsum := sum_expected_grad_norm_sq_stochPolicyGradAscent_le (G := G) (θ₀ := θ₀)
      hJ hL.le hopt hα_pos.le hint_J hint_inner hint_norm halign hsecond
    dsimp only at hsum
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) K] at hsum
    have hα_eq : α = constantLearningRate Δ 0 L σ w_high K := by
      dsimp [α, Δ, constantLearningRate, rateConstant]; rw [sub_zero]
    have htele := rate_schedule_telescoped_eq (K := K) hΔ hL hσ hw_low hw_high
    rw [← hα_eq] at htele
    change w_low * α * ∑ k : Fin K,
        ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ ≤
      Δ + (K : ℝ) * ((L * α ^ 2 / 2) * (w_high * σ ^ 2)) at hsum
    rw [htele] at hsum
    have hmul :
        ((K : ℝ) * (w_low * α)) *
          ((K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) =
        w_low * α * ∑ k : Fin K, ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ := by
      field_simp [hK_pos.ne']
    rw [← hmul] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)

/-- Minimum-iterate bound from an average bound over `Fin K`. -/
private theorem inf'_le_avg_of_nonempty {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty x ≤
      (K : ℝ)⁻¹ * ∑ k : Fin K, x k := by
  let m := (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty x
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsum : (K : ℝ) * m ≤ ∑ k : Fin K, x k := by
    calc (K : ℝ) * m = ∑ _k : Fin K, m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : Fin K, x k := Finset.sum_le_sum fun k hk ↦ Finset.inf'_le x hk
  calc m = (K : ℝ)⁻¹ * ((K : ℝ) * m) := by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    _ ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, x k := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Sharp expected convergence guarantee on any probability space $(\Omega, \mu)$ for
`stochPolicyGradAscent` on $J \in \mathrm{finiteSumLipschitzSmooth}\; n\; L$ for all
$0 < \underline{w}$ and $0 < \bar{w}$:
$$\min_{0 \le k \le K-1} \mathbb{E}\left[\|\nabla J(\theta^k)\|^2\right]
  \le \frac{1}{\underline{w}} \sqrt{\frac{2(J(\theta^*) - J(\theta^0)) L \bar{w}}{K}}\,\sigma.$$ -/
theorem min_expected_grad_norm_sq_le_repaired {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {J : E → ℝ}
    {L σ w_low w_high : ℝ} {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : J ∈ finiteSumLipschitzSmooth n L) (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hw_low : 0 < w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦ J (stochPolicyGradAscent G
      (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  intro α
  exact (inf'_le_avg_of_nonempty _).trans
    (avg_expected_grad_norm_sq_stochPolicyGradAscent_le
      (isLipschitzSmooth_of_mem_finiteSumLipschitzSmooth hJ)
      hL hσ hopt hw_low hw_high hint_J hint_inner hint_norm halign hsecond)

/-- Comparison $\underline{w}^{-1} \sqrt{A}\,\sigma \le \sqrt{A / \underline{w}}\,\sigma$ for
$1 \le \underline{w}$. -/
private theorem inv_mul_sqrt_le_sqrt_div_of_one_le {A w_low σ : ℝ}
    (hA : 0 ≤ A) (hw_low : 1 ≤ w_low) (hσ : 0 ≤ σ) :
    w_low⁻¹ * Real.sqrt A * σ ≤ Real.sqrt (A / w_low) * σ := by
  have hw_pos : 0 < w_low := zero_lt_one.trans_le hw_low
  have hsqrt_pos : 0 < Real.sqrt w_low := Real.sqrt_pos.mpr hw_pos
  have h_one_le_sqrt : 1 ≤ Real.sqrt w_low := by simpa using Real.sqrt_le_sqrt hw_low
  have h_sqrt_le : Real.sqrt w_low ≤ w_low := by
    calc Real.sqrt w_low = 1 * Real.sqrt w_low := (one_mul _).symm
      _ ≤ Real.sqrt w_low * Real.sqrt w_low :=
          mul_le_mul_of_nonneg_right h_one_le_sqrt hsqrt_pos.le
      _ = w_low := Real.mul_self_sqrt hw_pos.le
  rw [Real.sqrt_div hA, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (inv_anti₀ hsqrt_pos h_sqrt_le) (Real.sqrt_nonneg A)) hσ

/-- When $1 \le \underline{w}$ and $0 < \bar{w}$, $\underline{w}^{-1} \le \underline{w}^{-1/2}$
yields the literal square-root-denominator expected bound:
$$\min_{0 \le k \le K-1} \mathbb{E}\left[\|\nabla J(\theta^k)\|^2\right]
  \le \sqrt{\frac{2(J(\theta^*) - J(\theta^0)) L \bar{w}}{K \underline{w}}}\,\sigma.$$ -/
theorem min_expected_grad_norm_sq_le_paper_of_one_le_w_low {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {J : E → ℝ}
    {L σ w_low w_high : ℝ} {G : ℕ → E → Ω → E} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : J ∈ finiteSumLipschitzSmooth n L) (hL : 0 < L) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hw_low : 1 ≤ w_low) (hw_high : 0 < w_high)
    (hint_J : ∀ k ≤ K, Integrable (fun ω ↦ J (stochPolicyGradAscent G
      (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω)) μ)
    (hint_inner : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω
      ⟪∇ J θ_k, G k θ_k ω⟫_ℝ) μ)
    (hint_norm : ∀ k < K, Integrable (fun ω ↦
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k ω
      ‖G k θ_k ω‖ ^ 2) μ)
    (halign : ∀ k < K,
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k
      w_low * ∫ ω, ‖∇ J (θ_k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ⟪∇ J (θ_k ω), G k (θ_k ω) ω⟫_ℝ ∂μ)
    (hsecond : ∀ k < K,
      let θ_k := stochPolicyGradAscent G
        (constantLearningRate (J θ_star) (J θ₀) L σ w_high K) θ₀ k
      ∫ ω, ‖G k (θ_k ω) ω‖ ^ 2 ∂μ ≤ w_high * σ ^ 2) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ∫ ω, ‖∇ J (stochPolicyGradAscent G α θ₀ k ω)‖ ^ 2 ∂μ) ≤
      Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / ((K : ℝ) * w_low)) * σ := by
  intro α
  have hΔ : 0 ≤ J θ_star - J θ₀ := sub_nonneg.mpr (hopt θ₀)
  have hrep := min_expected_grad_norm_sq_le_repaired (G := G) (θ₀ := θ₀)
    hJ hL hσ hopt (zero_lt_one.trans_le hw_low) hw_high hint_J hint_inner hint_norm halign hsecond
  have hcomp := inv_mul_sqrt_le_sqrt_div_of_one_le
    (A := 2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) (by positivity) hw_low hσ.le
  rw [div_div] at hcomp
  exact hrep.trans hcomp

/-- One-step ascent inequality for deterministic `policyGradientIterates` on an
$L$-Lipschitz-smooth objective. -/
theorem one_step_ascent_policyGradientIterates {J : E → ℝ} {L α : ℝ} {w : ℕ → ℝ} {θ₀ : E}
    {k : ℕ} (hJ : IsLipschitzSmooth J L) :
    w k * α * ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2 ≤
      (J (policyGradientIterates J α w θ₀ (k + 1)) - J (policyGradientIterates J α w θ₀ k)) +
        (L * α ^ 2 / 2) * (w k ^ 2 * ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) := by
  let θ_k := policyGradientIterates J α w θ₀ k
  let θ_next := policyGradientIterates J α w θ₀ (k + 1)
  have hstep : θ_next - θ_k = (α * w k) • ∇ J θ_k := by simp [θ_next, θ_k]
  have hasc := ascent_lower_bound_of_isLipschitzSmooth hJ θ_k θ_next
  rw [hstep, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hasc
  linarith

/-- Embedding of `policyGradientIterates` into `stochPolicyGradAscent` over `Unit`. -/
private theorem stochPolicyGradAscent_eq_policyGradientIterates (J : E → ℝ) (α : ℝ)
    (w : ℕ → ℝ) (θ₀ : E) (k : ℕ) (u : Unit) :
    stochPolicyGradAscent (fun t θ (_ : Unit) ↦ w t • ∇ J θ) α θ₀ k u =
      policyGradientIterates J α w θ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stochPolicyGradAscent_succ, policyGradientIterates_succ, ih, smul_smul]

/-- Private Dirac-measure specialization of `min_expected_grad_norm_sq_le_repaired`. -/
private theorem min_grad_norm_sq_policyGradientIterates_of_bound {n : ℕ} {J : E → ℝ}
    {L σ w_low W : ℝ} {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : J ∈ finiteSumLipschitzSmooth n L) (hL : 0 < L)
    (hbdd : HasBoundedGradient J σ) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hw_low : 0 < w_low) (hW : 0 < W)
    (hw_ge : ∀ k < K, w_low ≤ w k) (hw_sq : ∀ k < K, w k ^ 2 ≤ W) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ W K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * W / (K : ℝ)) * σ := by
  intro α
  let G : ℕ → E → Unit → E := fun t θ _ ↦ w t • ∇ J θ
  have hres := min_expected_grad_norm_sq_le_repaired (μ := Measure.dirac ()) (G := G)
    (θ₀ := θ₀) (K := K) hJ hL hσ hopt hw_low hW
    (fun k _ ↦ (funext fun u ↦ by rw [stochPolicyGradAscent_eq_policyGradientIterates] :
      (fun u : Unit ↦ J (stochPolicyGradAscent G α θ₀ k u)) =
        fun _ ↦ J (policyGradientIterates J α w θ₀ k)) ▸ integrable_const _)
    (fun k _ ↦ (funext fun u ↦ by
      dsimp only [G]; rw [stochPolicyGradAscent_eq_policyGradientIterates] :
      (fun u : Unit ↦ let θ_k := stochPolicyGradAscent G α θ₀ k u; ⟪∇ J θ_k, G k θ_k u⟫_ℝ) =
        fun _ ↦ ⟪∇ J (policyGradientIterates J α w θ₀ k),
          w k • ∇ J (policyGradientIterates J α w θ₀ k)⟫_ℝ) ▸ integrable_const _)
    (fun k _ ↦ (funext fun u ↦ by
      dsimp only [G]; rw [stochPolicyGradAscent_eq_policyGradientIterates] :
      (fun u : Unit ↦ let θ_k := stochPolicyGradAscent G α θ₀ k u; ‖G k θ_k u‖ ^ 2) =
        fun _ ↦ ‖w k • ∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ▸ integrable_const _)
    (fun k hk ↦ by
      simp only [G, stochPolicyGradAscent_eq_policyGradientIterates, integral_const,
        probReal_univ, one_smul, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hw_ge k hk) (sq_nonneg _))
    (fun k hk ↦ by
      simp only [G, stochPolicyGradAscent_eq_policyGradientIterates, integral_const,
        probReal_univ, one_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      calc w k ^ 2 * ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2
          ≤ W * ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hw_sq k hk) (sq_nonneg _)
        _ ≤ W * σ ^ 2 :=
            mul_le_mul_of_nonneg_left (norm_gradient_sq_le_of_hasBoundedGradient hbdd _) hW.le)
  simpa only [G, stochPolicyGradAscent_eq_policyGradientIterates, integral_const,
    probReal_univ, one_smul] using hres

/-- Deterministic convergence specialization when $0 < \underline{w} \le w_k \le \bar{w} \le 1$. -/
theorem min_grad_norm_sq_le_repaired_of_w_high_le_one {n : ℕ} {J : E → ℝ} {L σ w_low w_high : ℝ}
    {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : J ∈ finiteSumLipschitzSmooth n L) (hL : 0 < L)
    (hbdd : HasBoundedGradient J σ) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hw_low : 0 < w_low) (hw_le_one : w_high ≤ 1)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ w_high K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high / (K : ℝ)) * σ := by
  have hw_high : 0 < w_high :=
    hw_low.trans_le (hw_mem 0 (NeZero.pos K)).1 |>.trans_le (hw_mem 0 (NeZero.pos K)).2
  refine min_grad_norm_sq_policyGradientIterates_of_bound hJ hL hbdd hσ hopt hw_low hw_high
    (fun k hk ↦ (hw_mem k hk).1) (fun k hk ↦ ?_)
  have hwk_nonneg : 0 ≤ w k := hw_low.le.trans (hw_mem k hk).1
  have hwk_le : w k ≤ w_high := (hw_mem k hk).2
  calc w k ^ 2 = w k * w k := sq (w k)
    _ ≤ 1 * w_high := mul_le_mul (hwk_le.trans hw_le_one) hwk_le hwk_nonneg zero_le_one
    _ = w_high := one_mul w_high

/-- General deterministic convergence specialization for clipped weights
$w_k \in [\underline{w}, \bar{w}]$ with step size calibrated to $\bar{w}^2$. -/
theorem min_grad_norm_sq_le_repaired_sq {n : ℕ} {J : E → ℝ} {L σ w_low w_high : ℝ}
    {w : ℕ → ℝ} {θ₀ θ_star : E} {K : ℕ} [NeZero K]
    (hJ : J ∈ finiteSumLipschitzSmooth n L) (hL : 0 < L)
    (hbdd : HasBoundedGradient J σ) (hσ : 0 < σ)
    (hopt : ∀ θ : E, J θ ≤ J θ_star) (hw_low : 0 < w_low)
    (hw_mem : ∀ k < K, w k ∈ Icc w_low w_high) :
    let α := constantLearningRate (J θ_star) (J θ₀) L σ (w_high ^ 2) K
    (Finset.univ : Finset (Fin K)).inf' Finset.univ_nonempty
        (fun k ↦ ‖∇ J (policyGradientIterates J α w θ₀ k)‖ ^ 2) ≤
      w_low⁻¹ * Real.sqrt (2 * (J θ_star - J θ₀) * L * w_high ^ 2 / (K : ℝ)) * σ := by
  have hw_high : 0 < w_high :=
    hw_low.trans_le (hw_mem 0 (NeZero.pos K)).1 |>.trans_le (hw_mem 0 (NeZero.pos K)).2
  exact min_grad_norm_sq_policyGradientIterates_of_bound hJ hL hbdd hσ hopt hw_low
    (sq_pos_of_pos hw_high) (fun k hk ↦ (hw_mem k hk).1)
    (fun k hk ↦ pow_le_pow_left₀ (hw_low.le.trans (hw_mem k hk).1) (hw_mem k hk).2 2)

end PolicyGradientConvergence

end Papers.arxiv_2507_12931
