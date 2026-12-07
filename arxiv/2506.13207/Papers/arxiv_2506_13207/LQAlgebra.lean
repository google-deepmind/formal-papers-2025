module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2506_13207.HJBOptimalPolicy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Linear-Quadratic Gaussian Policies, Riccati Algebra, and Knightian Sensitivity

This module develops the deterministic and measure-theoretic linear-quadratic (LQ) core of
entropy-regularized randomized optimal control under Knightian uncertainty from
`arXiv:2506.13207v2`, proved under standard Lean axioms:
LQ drift/volatility/reward and policy mean/variance reductions; Gaussian optimal feedback reduction,
closed-form softmax LQ HJB characterization, and Knightian volatility-bound variance sensitivity;
and quadratic value functions, concave Riccati-linear systems, the Lyapunov-Riccati stability
identity, global existence/uniqueness of the concave Riccati root, and discount-rate sensitivity.

## Main declarations

* **LQ coefficients & policy moments**: `lqDrift`, `lqVol`, `lqReward`, `policyMean`, `policyVar`,
  `policyVar_eq_integral_sub_sq`, `policyVar_nonneg`, `integrable_mul_gaussianPDFReal`,
  `integrable_sq_mul_gaussianPDFReal`, `policyMean_gaussianPDFReal`, `policyVar_gaussianPDFReal`,
  `exploratoryDrift_lqDrift`, `exploratoryVar_lqVol`, `exploratoryVol_lqVol`,
  `exploratoryReward_lqReward`, `lqRunningReturn`, `lqRunningReturn_gaussianPDFReal`.
* **Gaussian HJB reduction & Knightian sensitivity**: `lqHjbEffectiveCurv`, `lqFeedbackMean`,
  `lqFeedbackVar`, `lqPotentialPeak`, `hjbPotential_lq_eq_quad`,
  `optimalFeedbackDensity_lq_eq_gaussianPDFReal`, `mul_log_gibbsPartition_hjbPotential_lq`,
  `hjb_equation_lq_iff`, `lqHjbEffectiveCurv_zero`, `lqHjbEffectiveCurv_of_pos`,
  `lqFeedbackVar_strictMono_σLow_of_pos`, `lqHjbEffectiveCurv_of_neg`,
  `lqHjbEffectiveCurv_pos_of_neg`, `lqFeedbackVar_strictAnti_σHigh_of_neg`.
* **Quadratic value functions, Riccati system, existence & sensitivity**: `quadValue`,
  `contDiff_quadValue`, `deriv_quadValue`, `deriv_deriv_quadValue`, `lqConcaveCurv`,
  `lqFeedbackGain`, `lqFeedbackIntercept`, `lqOptimalPolicyMean`, `lqOptimalPolicyVar`,
  `closedLoopA1`–`closedLoopC1`, `IsNonExploratoryLQHJBRoot`, `IsExploratoryLQHJBRoot`,
  `isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot`, `forall_exploratory_hjb_quadValue_iff`,
  `forall_isGreatest_exploratory_hjb_quadValue_iff`, `nonExploratoryHjbObjective`,
  `isGreatest_nonExploratory_hjb_u`, `forall_nonExploratory_hjb_quadValue_iff`,
  `riccati_lyapunov_identity`, `closedLoop_discount_dominance_of_pos_def`,
  `closedLoopA1_lt_of_discount_dominance`, `existsUnique_concave_riccati_root`,
  `existsUnique_stabilizing_riccati_root`, `riccati_root_strictMono_ρ`,
  `lqOptimalPolicyVar_strictMono_ρ`, `not_hjb_of_literal_displayed_eq18`.

## Source correspondence

Formalizes Section 4, Section 5.1, Section 5.2, and Appendix A algebraic structures of
`document.tex` (`arXiv:2506.13207v2`):
* `\label{eq:12}`–`\label{eq:14}` (`document.tex`, lines 434–471): `lqDrift`, `lqVol`, `lqReward`,
  `policyMean`, `policyVar`, `exploratoryDrift_lqDrift`, `exploratoryVar_lqVol`,
  `exploratoryVol_lqVol`, `exploratoryReward_lqReward`, `lqRunningReturn`.
* `\label{eq:16}`, and Knightian variance-modulation laws (`document.tex`, lines
  497–545): `lqHjbEffectiveCurv`, `lqFeedbackMean`, `lqFeedbackVar`, `lqPotentialPeak`,
  `hjbPotential_lq_eq_quad`, `optimalFeedbackDensity_lq_eq_gaussianPDFReal`, `hjb_equation_lq_iff`,
  `lqFeedbackVar_strictMono_σLow_of_pos`, `lqFeedbackVar_strictAnti_σHigh_of_neg`.
* `\label{eq:18}`–`\label{eq:22}`, Remark 2, Proposition 2 HJB equivalence, and Appendix A
  closed-loop coefficients (`document.tex`, lines 547–608, 702–704, 719–760, 898–918): `quadValue`,
  `lqConcaveCurv`, `lqFeedbackGain`, `lqFeedbackIntercept`, `lqOptimalPolicyMean`,
  `lqOptimalPolicyVar`, `closedLoopA1`–`closedLoopC1`, `IsNonExploratoryLQHJBRoot`,
  `IsExploratoryLQHJBRoot`, `isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot`,
  `riccati_lyapunov_identity`, `existsUnique_stabilizing_riccati_root`,
  `riccati_root_strictMono_ρ`, `lqOptimalPolicyVar_strictMono_ρ`.

## Formalization Notes

1. **Completion-of-square `1 / 2` factor and `1 / ρ` division in `\eqref{eq:17}`,
   `\eqref{eq:18}`–`\eqref{eq:20}`, `\eqref{eq:22}`, and Table II (`arXiv:2506.13207v2`)**:
   Completing `-(S / 2) * u ^ 2 + B * u` gives `B ^ 2 / (2 * S)` rather than `B ^ 2 / S`, and
   dividing by `ρ > 0` in `\eqref{eq:18}`–`\eqref{eq:19}` and Table II requires `(1 / ρ)` rather
   than `ρ` on the linear terms (`exists_root_literal_displayed_eq18`,
   `not_hjb_of_literal_displayed_eq18`).
2. **Discount-rate variance modulation in Remark 2 (`document.tex`, lines 702–704)**:
   Under `IsExploratoryLQHJBRoot` with `0 < K` and `I ^ 2 / K < M`, `ρ₁ < ρ₂` implies
   `k₂(ρ₁) < k₂(ρ₂) < 0` (`riccati_root_strictMono_ρ`), so `lam / (K - k₂ * D ^ 2 * σHigh ^ 2)`
   strictly increases with `ρ` when `D ≠ 0` and `σHigh ≠ 0` (`lqOptimalPolicyVar_strictMono_ρ`).
-/

public section

noncomputable section

open ProbabilityTheory MeasureTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. LQ coefficients, policy moments, and exploratory moment identities -/

section LQCoefficientsAndMoments

/-- Linear state-action drift `b(x, u) = A * x + F * u` of the one-dimensional LQ model. -/
def lqDrift (A F x u : ℝ) : ℝ := A * x + F * u
/-- Definitional unfolding of `lqDrift`. -/
theorem lqDrift_def (A F x u : ℝ) : lqDrift A F x u = A * x + F * u := by rfl
@[simp, grind =] theorem lqDrift_apply (A F x u : ℝ) : lqDrift A F x u = A * x + F * u := by rfl

/-- Linear state-action volatility `σ(x, u) = C * x + D * u` of the one-dimensional LQ model. -/
def lqVol (C D x u : ℝ) : ℝ := C * x + D * u
/-- Definitional unfolding of `lqVol`. -/
theorem lqVol_def (C D x u : ℝ) : lqVol C D x u = C * x + D * u := by rfl
@[simp, grind =] theorem lqVol_apply (C D x u : ℝ) : lqVol C D x u = C * x + D * u := by rfl

/-- Quadratic state-action running reward
`r(x, u) = -((M / 2) * x ^ 2 + I * x * u + (K / 2) * u ^ 2 + P * x + Q * u)`. -/
def lqReward (M I K P Q x u : ℝ) : ℝ :=
  -((M / 2) * x ^ 2 + I * x * u + (K / 2) * u ^ 2 + P * x + Q * u)
/-- Definitional unfolding of `lqReward`. -/
theorem lqReward_def (M I K P Q x u : ℝ) :
    lqReward M I K P Q x u =
      -((M / 2) * x ^ 2 + I * x * u + (K / 2) * u ^ 2 + P * x + Q * u) := by rfl
@[simp, grind =] theorem lqReward_apply (M I K P Q x u : ℝ) :
    lqReward M I K P Q x u =
      -((M / 2) * x ^ 2 + I * x * u + (K / 2) * u ^ 2 + P * x + Q * u) := by rfl

/-- Mean action `∫ u, u * θ u` of an unconstrained randomized policy density `θ : ℝ → ℝ`. -/
def policyMean (θ : ℝ → ℝ) : ℝ := ∫ u, u * θ u
/-- Definitional unfolding of `policyMean`. -/
theorem policyMean_def (θ : ℝ → ℝ) : policyMean θ = ∫ u, u * θ u := by rfl
@[simp, grind =] theorem policyMean_zero : policyMean 0 = 0 := by simp [policyMean_def]

/-- Action variance `(∫ u, u ^ 2 * θ u) - (policyMean θ) ^ 2` of an unconstrained policy `θ`. -/
def policyVar (θ : ℝ → ℝ) : ℝ := (∫ u, u ^ 2 * θ u) - (policyMean θ) ^ 2
/-- Definitional unfolding of `policyVar`. -/
theorem policyVar_def (θ : ℝ → ℝ) : policyVar θ = (∫ u, u ^ 2 * θ u) - (policyMean θ) ^ 2 := by rfl
@[simp, grind =] theorem policyVar_zero : policyVar 0 = 0 := by simp [policyVar_def]

/-- Centered second-moment representation `policyVar θ = ∫ u, (u - policyMean θ) ^ 2 * θ u` for any
unconstrained action density `θ` with integrable first and second moments. -/
theorem policyVar_eq_integral_sub_sq {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    policyVar θ = ∫ u, (u - policyMean θ) ^ 2 * θ u := by
  obtain ⟨_, h0, hone⟩ := isActionDensity_univ_iff.mp hθ
  let μ := policyMean θ
  have h1c : Integrable (fun u ↦ (2 * μ) * (u * θ u)) volume := h1.const_mul (2 * μ)
  have hsub : Integrable (fun u ↦ u ^ 2 * θ u - (2 * μ) * (u * θ u)) volume := h2.sub h1c
  have h0c : Integrable (fun u ↦ μ ^ 2 * θ u) volume := h0.const_mul (μ ^ 2)
  have heq : (fun u ↦ (u - μ) ^ 2 * θ u) =
      fun u ↦ (u ^ 2 * θ u - (2 * μ) * (u * θ u)) + μ ^ 2 * θ u := by ext u; ring
  rw [heq, integral_add hsub h0c, integral_sub h2 h1c, integral_const_mul, integral_const_mul, hone,
    ← policyMean_def, policyVar_def]
  ring

/-- Nonnegativity of `policyVar θ` for any unconstrained action density `θ` with integrable first
and second moments. -/
theorem policyVar_nonneg {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    0 ≤ policyVar θ := by
  rw [policyVar_eq_integral_sub_sq hθ h1 h2]
  exact integral_nonneg_of_ae ((isActionDensity_univ_iff.mp hθ).1.mono fun u hu ↦
    mul_nonneg (sq_nonneg (u - policyMean θ)) hu)

private lemma integrable_centered_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun u ↦ (u - μ) ^ 2 * gaussianPDFReal μ v u) volume := by
  have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.mpr hv).symm
  have hint_cent : Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      (x ^ (2 : ℝ) * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2))) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr (mul_pos two_pos hv_pos))
      (by norm_num : (-1 : ℝ) < 2)).const_mul _
  refine (hint_cent.comp_sub_right μ).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [gaussianPDFReal_def, Real.rpow_two]
  have hexp : -(2 * (v : ℝ))⁻¹ * (u - μ) ^ 2 = -(u - μ) ^ 2 / (2 * (v : ℝ)) := by
    field_simp [hv_pos.ne']
  rw [hexp]; ring

/-- Second-moment Lebesgue integrability `Integrable (fun u ↦ u ^ 2 * gaussianPDFReal μ v u)` for
every `μ : ℝ` and `v : ℝ≥0`. -/
theorem integrable_sq_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun u ↦ u ^ 2 * gaussianPDFReal μ v u) volume := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianPDFReal_zero_var]
  · have hdom : Integrable (fun u ↦ 2 * ((u - μ) ^ 2 * gaussianPDFReal μ v u) +
        (2 * μ ^ 2) * gaussianPDFReal μ v u) volume :=
      ((integrable_centered_sq_mul_gaussianPDFReal μ hv).const_mul 2).add
        ((integrable_gaussianPDFReal μ v).const_mul (2 * μ ^ 2))
    refine hdom.mono'
      (((measurable_id.pow_const 2).mul (measurable_gaussianPDFReal μ v)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    have hg0 : 0 ≤ gaussianPDFReal μ v u := gaussianPDFReal_nonneg μ v u
    have hsq : u ^ 2 ≤ 2 * (u - μ) ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg (u - 2 * μ)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) hg0)]
    nlinarith

/-- First-moment Lebesgue integrability `Integrable (fun u ↦ u * gaussianPDFReal μ v u)` for every
`μ : ℝ` and `v : ℝ≥0`. -/
theorem integrable_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun u ↦ u * gaussianPDFReal μ v u) volume := by
  have hdom : Integrable (fun u ↦ (1 / 2 : ℝ) * (u ^ 2 * gaussianPDFReal μ v u) +
      (1 / 2 : ℝ) * gaussianPDFReal μ v u) volume :=
    ((integrable_sq_mul_gaussianPDFReal μ v).const_mul (1 / 2 : ℝ)).add
      ((integrable_gaussianPDFReal μ v).const_mul (1 / 2 : ℝ))
  refine hdom.mono' ((measurable_id.mul (measurable_gaussianPDFReal μ v)).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  have hg0 : 0 ≤ gaussianPDFReal μ v u := gaussianPDFReal_nonneg μ v u
  have habs : |u| ≤ (1 / 2 : ℝ) * u ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
  nlinarith

/-- Policy mean of `gaussianPDFReal μ ⟨v, hv⟩` with strictly positive variance `0 < v` equals `μ`.
-/
theorem policyMean_gaussianPDFReal (μ : ℝ) {v : ℝ} {hv : 0 ≤ v} (hv_pos : 0 < v) :
    policyMean (gaussianPDFReal μ ⟨v, hv⟩) = μ := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hid := integral_id_gaussianReal (μ := μ) (v := vNN)
  rw [integral_gaussianReal_eq_integral_smul hv_ne] at hid
  have heq : (fun u ↦ u * gaussianPDFReal μ vNN u) = fun x ↦ gaussianPDFReal μ vNN x • x := by
    ext u; simp [smul_eq_mul, mul_comm]
  rw [policyMean_def, heq, hid]

/-- Policy variance of `gaussianPDFReal μ ⟨v, hv⟩` with strictly positive variance `0 < v` equals
`v`. -/
theorem policyVar_gaussianPDFReal (μ : ℝ) {v : ℝ} {hv : 0 ≤ v} (hv_pos : 0 < v) :
    policyVar (gaussianPDFReal μ ⟨v, hv⟩) = v := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hcoe : (vNN : ℝ) = v := rfl
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hsq := TauCeti.Probability.integral_sq_gaussianReal μ vNN
  rw [integral_gaussianReal_eq_integral_smul hv_ne, hcoe] at hsq
  have heq : (fun u ↦ u ^ 2 * gaussianPDFReal μ vNN u) =
      fun x ↦ gaussianPDFReal μ vNN x • x ^ 2 := by ext u; simp [smul_eq_mul, mul_comm]
  rw [policyVar_def, policyMean_gaussianPDFReal μ hv_pos, heq, hsq]
  ring

/-- Integrability of `u ↦ lqDrift A F y u * θ u` on `Set.univ` for any unconstrained action density
with integrable first moment. -/
theorem integrableOn_lqDrift_mul (A F y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) :
    IntegrableOn (fun u ↦ lqDrift A F y u * θ u) Set.univ volume := by
  rw [integrableOn_univ]
  have h0 := (isActionDensity_univ_iff.mp hθ).2.1
  have heq : (fun u ↦ lqDrift A F y u * θ u) = fun u ↦ (A * y) * θ u + F * (u * θ u) := by
    ext u; rw [lqDrift_def]; ring
  rw [heq]; exact (h0.const_mul (A * y)).add (h1.const_mul F)

/-- Integrability of `u ↦ (lqVol C D y u) ^ 2 * θ u` on `Set.univ` for any unconstrained action
density with integrable first and second moments. -/
theorem integrableOn_lqVol_sq_mul (C D y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    IntegrableOn (fun u ↦ (lqVol C D y u) ^ 2 * θ u) Set.univ volume := by
  rw [integrableOn_univ]
  have h0 := (isActionDensity_univ_iff.mp hθ).2.1
  have heq : (fun u ↦ (lqVol C D y u) ^ 2 * θ u) =
      fun u ↦ ((C * y) ^ 2 * θ u + (2 * C * D * y) * (u * θ u)) + D ^ 2 * (u ^ 2 * θ u) := by
    ext u; rw [lqVol_def]; ring
  rw [heq]; exact ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)

/-- Integrability of `u ↦ lqReward M I K P Q y u * θ u` on `Set.univ` for any unconstrained action
density with integrable first and second moments. -/
theorem integrableOn_lqReward_mul (M I K P Q y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    IntegrableOn (fun u ↦ lqReward M I K P Q y u * θ u) Set.univ volume := by
  rw [integrableOn_univ]
  have h0 := (isActionDensity_univ_iff.mp hθ).2.1
  have heq : (fun u ↦ lqReward M I K P Q y u * θ u) =
      fun u ↦ (-((M / 2) * y ^ 2 + P * y) * θ u - (I * y + Q) * (u * θ u)) -
        (K / 2) * (u ^ 2 * θ u) := by ext u; rw [lqReward_def]; ring
  rw [heq]; exact ((h0.const_mul _).sub (h1.const_mul _)).sub (h2.const_mul _)

/-- Exploratory LQ drift identity `exploratoryDrift Set.univ (lqDrift A F) y θ =
A * y + F * policyMean θ`. -/
theorem exploratoryDrift_lqDrift (A F y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) :
    exploratoryDrift Set.univ (lqDrift A F) y θ = A * y + F * policyMean θ := by
  obtain ⟨_, h0, hone⟩ := isActionDensity_univ_iff.mp hθ
  have heq : (fun u ↦ lqDrift A F y u * θ u) = fun u ↦ (A * y) * θ u + F * (u * θ u) := by
    ext u; rw [lqDrift_def]; ring
  rw [exploratoryDrift_univ, heq, integral_add (h0.const_mul _) (h1.const_mul _),
    integral_const_mul, integral_const_mul, hone, ← policyMean_def]
  ring

/-- Exploratory LQ squared-volatility identity `exploratoryVar Set.univ (lqVol C D) y θ =
(C * y + D * policyMean θ) ^ 2 + D ^ 2 * policyVar θ`. -/
theorem exploratoryVar_lqVol (C D y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    exploratoryVar Set.univ (lqVol C D) y θ =
      (C * y + D * policyMean θ) ^ 2 + D ^ 2 * policyVar θ := by
  obtain ⟨_, h0, hone⟩ := isActionDensity_univ_iff.mp hθ
  have h0c : Integrable (fun u ↦ (C * y) ^ 2 * θ u) volume := h0.const_mul ((C * y) ^ 2)
  have h1c : Integrable (fun u ↦ (2 * C * D * y) * (u * θ u)) volume :=
    h1.const_mul (2 * C * D * y)
  have h01 : Integrable (fun u ↦ (C * y) ^ 2 * θ u + (2 * C * D * y) * (u * θ u)) volume :=
    h0c.add h1c
  have h2c : Integrable (fun u ↦ D ^ 2 * (u ^ 2 * θ u)) volume := h2.const_mul (D ^ 2)
  have heq : (fun u ↦ (lqVol C D y u) ^ 2 * θ u) =
      fun u ↦ ((C * y) ^ 2 * θ u + (2 * C * D * y) * (u * θ u)) + D ^ 2 * (u ^ 2 * θ u) := by
    ext u; rw [lqVol_def]; ring
  rw [exploratoryVar_univ, heq, integral_add h01 h2c, integral_add h0c h1c, integral_const_mul,
    integral_const_mul, integral_const_mul, hone, policyVar_def, ← policyMean_def]
  ring

/-- Exploratory LQ volatility identity `exploratoryVol Set.univ (lqVol C D) y θ =
√((C * y + D * policyMean θ) ^ 2 + D ^ 2 * policyVar θ)`. -/
theorem exploratoryVol_lqVol (C D y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    exploratoryVol Set.univ (lqVol C D) y θ =
      Real.sqrt ((C * y + D * policyMean θ) ^ 2 + D ^ 2 * policyVar θ) := by
  rw [exploratoryVol_def, exploratoryVar_lqVol C D y hθ h1 h2]

/-- Exploratory LQ running reward identity `exploratoryReward Set.univ (lqReward M I K P Q) y θ =
lqReward M I K P Q y (policyMean θ) - (K / 2) * policyVar θ`. -/
theorem exploratoryReward_lqReward (M I K P Q y : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity Set.univ θ)
    (h1 : Integrable (fun u ↦ u * θ u) volume) (h2 : Integrable (fun u ↦ u ^ 2 * θ u) volume) :
    exploratoryReward Set.univ (lqReward M I K P Q) y θ =
      lqReward M I K P Q y (policyMean θ) - (K / 2) * policyVar θ := by
  obtain ⟨_, h0, hone⟩ := isActionDensity_univ_iff.mp hθ
  have h0c : Integrable (fun u ↦ -((M / 2) * y ^ 2 + P * y) * θ u) volume :=
    h0.const_mul (-((M / 2) * y ^ 2 + P * y))
  have h1c : Integrable (fun u ↦ (I * y + Q) * (u * θ u)) volume := h1.const_mul (I * y + Q)
  have h01 : Integrable (fun u ↦ -((M / 2) * y ^ 2 + P * y) * θ u - (I * y + Q) * (u * θ u))
      volume := h0c.sub h1c
  have h2c : Integrable (fun u ↦ (K / 2) * (u ^ 2 * θ u)) volume := h2.const_mul (K / 2)
  have heq : (fun u ↦ lqReward M I K P Q y u * θ u) =
      fun u ↦ (-((M / 2) * y ^ 2 + P * y) * θ u - (I * y + Q) * (u * θ u)) -
        (K / 2) * (u ^ 2 * θ u) := by ext u; rw [lqReward_def]; ring
  rw [exploratoryReward_univ, heq, integral_sub h01 h2c, integral_sub h0c h1c, integral_const_mul,
    integral_const_mul, integral_const_mul, hone, lqReward_def, policyVar_def, ← policyMean_def]
  ring

/-- Entropy-regularized running LQ return
`exploratoryReward Set.univ (lqReward M I K P Q) y θ + lam * actionEntropy Set.univ θ`. -/
def lqRunningReturn (M I K P Q lam y : ℝ) (θ : ℝ → ℝ) : ℝ :=
  exploratoryReward Set.univ (lqReward M I K P Q) y θ + lam * actionEntropy Set.univ θ
/-- Definitional unfolding of `lqRunningReturn`. -/
theorem lqRunningReturn_def (M I K P Q lam y : ℝ) (θ : ℝ → ℝ) :
    lqRunningReturn M I K P Q lam y θ =
      exploratoryReward Set.univ (lqReward M I K P Q) y θ + lam * actionEntropy Set.univ θ := by
  rfl
@[simp, grind =] theorem lqRunningReturn_apply (M I K P Q lam y : ℝ) (θ : ℝ → ℝ) :
    lqRunningReturn M I K P Q lam y θ =
      exploratoryReward Set.univ (lqReward M I K P Q) y θ + lam * actionEntropy Set.univ θ := by
  rfl

/-- Closed-form evaluation of `lqRunningReturn` on a Gaussian policy `gaussianPDFReal μ ⟨v, hv⟩`
with strictly positive variance `0 < v`. -/
theorem lqRunningReturn_gaussianPDFReal (M I K P Q lam y μ : ℝ) {v : ℝ} {hv : 0 ≤ v}
    (hv_pos : 0 < v) :
    lqRunningReturn M I K P Q lam y (gaussianPDFReal μ ⟨v, hv⟩) =
      lqReward M I K P Q y μ - (K / 2) * v +
        (lam / 2) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  rw [lqRunningReturn_def,
    exploratoryReward_lqReward M I K P Q y (isActionDensity_gaussianPDFReal μ hv_pos)
      (integrable_mul_gaussianPDFReal μ vNN) (integrable_sq_mul_gaussianPDFReal μ vNN),
    policyMean_gaussianPDFReal μ hv_pos, policyVar_gaussianPDFReal μ hv_pos,
    actionEntropy_gaussianPDFReal μ hv_pos]
  ring

end LQCoefficientsAndMoments

/-! ### 2. Gaussian feedback reduction, LQ HJB equation, and Knightian sensitivity -/

section GaussianFeedbackAndSensitivity

/-- Effective LQ HJB curvature `K - 2 * D ^ 2 * gLowerGen σLow σHigh v''` governing concavity of
the action Hamiltonian in `u`. -/
def lqHjbEffectiveCurv (K D σLow σHigh v'' : ℝ) : ℝ :=
  K - 2 * D ^ 2 * gLowerGen σLow σHigh v''
/-- Definitional unfolding of `lqHjbEffectiveCurv`. -/
theorem lqHjbEffectiveCurv_def (K D σLow σHigh v'' : ℝ) :
    lqHjbEffectiveCurv K D σLow σHigh v'' = K - 2 * D ^ 2 * gLowerGen σLow σHigh v'' := by rfl
@[simp, grind =] theorem lqHjbEffectiveCurv_apply (K D σLow σHigh v'' : ℝ) :
    lqHjbEffectiveCurv K D σLow σHigh v'' = K - 2 * D ^ 2 * gLowerGen σLow σHigh v'' := by rfl

/-- Optimal LQ Gaussian feedback mean
`(2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) / lqHjbEffectiveCurv ...`. -/
def lqFeedbackMean (F C D I Q K σLow σHigh v' v'' x : ℝ) : ℝ :=
  (2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) /
    lqHjbEffectiveCurv K D σLow σHigh v''
/-- Definitional unfolding of `lqFeedbackMean`. -/
theorem lqFeedbackMean_def (F C D I Q K σLow σHigh v' v'' x : ℝ) :
    lqFeedbackMean F C D I Q K σLow σHigh v' v'' x =
      (2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) /
        lqHjbEffectiveCurv K D σLow σHigh v'' := by rfl
@[simp, grind =] theorem lqFeedbackMean_apply (F C D I Q K σLow σHigh v' v'' x : ℝ) :
    lqFeedbackMean F C D I Q K σLow σHigh v' v'' x =
      (2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) /
        lqHjbEffectiveCurv K D σLow σHigh v'' := by rfl

/-- Optimal LQ Gaussian feedback variance `lam / lqHjbEffectiveCurv K D σLow σHigh v''`. -/
def lqFeedbackVar (lam K D σLow σHigh v'' : ℝ) : ℝ :=
  lam / lqHjbEffectiveCurv K D σLow σHigh v''
/-- Definitional unfolding of `lqFeedbackVar`. -/
theorem lqFeedbackVar_def (lam K D σLow σHigh v'' : ℝ) :
    lqFeedbackVar lam K D σLow σHigh v'' = lam / lqHjbEffectiveCurv K D σLow σHigh v'' := by rfl
@[simp, grind =] theorem lqFeedbackVar_apply (lam K D σLow σHigh v'' : ℝ) :
    lqFeedbackVar lam K D σLow σHigh v'' = lam / lqHjbEffectiveCurv K D σLow σHigh v'' := by rfl

/-- Strict positivity of `lqFeedbackVar` when `0 < lam` and `0 < lqHjbEffectiveCurv`. -/
theorem lqFeedbackVar_pos {lam K D σLow σHigh v'' : ℝ} (hlam : 0 < lam)
    (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh v'') :
    0 < lqFeedbackVar lam K D σLow σHigh v'' := by
  rw [lqFeedbackVar_def]; exact div_pos hlam hS

/-- Completed-square peak value of the LQ HJB action Hamiltonian `u ↦ hjbPotential ... x u`. -/
def lqPotentialPeak (A F C D M I K P Q σLow σHigh v' v'' x : ℝ) : ℝ :=
  (2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) ^ 2 /
      (2 * lqHjbEffectiveCurv K D σLow σHigh v'') +
    (1 / 2 : ℝ) * (2 * C ^ 2 * gLowerGen σLow σHigh v'' - M) * x ^ 2 + (A * v' - P) * x
/-- Definitional unfolding of `lqPotentialPeak`. -/
theorem lqPotentialPeak_def (A F C D M I K P Q σLow σHigh v' v'' x : ℝ) :
    lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x =
      (2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) ^ 2 /
          (2 * lqHjbEffectiveCurv K D σLow σHigh v'') +
        (1 / 2 : ℝ) * (2 * C ^ 2 * gLowerGen σLow σHigh v'' - M) * x ^ 2 +
        (A * v' - P) * x := by rfl
@[simp, grind =] theorem lqPotentialPeak_apply (A F C D M I K P Q σLow σHigh v' v'' x : ℝ) :
    lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x =
      (2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q) ^ 2 /
          (2 * lqHjbEffectiveCurv K D σLow σHigh v'') +
        (1 / 2 : ℝ) * (2 * C ^ 2 * gLowerGen σLow σHigh v'' - M) * x ^ 2 +
        (A * v' - P) * x := by rfl

private lemma completed_sq_div {S B u : ℝ} (hS : S ≠ 0) :
    -S * (u - B / S) ^ 2 + B ^ 2 / S = -S * u ^ 2 + 2 * B * u := by
  have hmul : S * (B / S) = B := mul_div_cancel₀ B hS
  have hb2 : B ^ 2 / S = B * (B / S) := by rw [sq, mul_div_assoc]
  calc -S * (u - B / S) ^ 2 + B ^ 2 / S
      = -S * u ^ 2 + 2 * (S * (B / S)) * u - (S * (B / S)) * (B / S) + B ^ 2 / S := by ring
    _ = -S * u ^ 2 + 2 * B * u := by rw [hmul, hb2]; ring

/-- Exact completion of the square for the LQ HJB potential `hjbPotential` whenever
`lqHjbEffectiveCurv K D σLow σHigh v'' ≠ 0`. -/
theorem hjbPotential_lq_eq_quad (A F C D M I K P Q σLow σHigh v' : ℝ) {v'' : ℝ}
    (hS : lqHjbEffectiveCurv K D σLow σHigh v'' ≠ 0) (x u : ℝ) :
    hjbPotential σLow σHigh (lqDrift A F) (lqVol C D) (lqReward M I K P Q) v' v'' x u =
      -(1 / 2 : ℝ) * lqHjbEffectiveCurv K D σLow σHigh v'' *
          (u - lqFeedbackMean F C D I Q K σLow σHigh v' v'' x) ^ 2 +
        lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x := by
  let S := lqHjbEffectiveCurv K D σLow σHigh v''
  let B := 2 * C * D * x * gLowerGen σLow σHigh v'' + F * v' - I * x - Q
  have hcs := completed_sq_div (B := B) (u := u) hS
  have hcs2 : -(1 / 2 : ℝ) * S * (u - B / S) ^ 2 + B ^ 2 / (2 * S) =
      -(1 / 2 : ℝ) * S * u ^ 2 + B * u := by
    have hdiv : B ^ 2 / (2 * S) = (1 / 2 : ℝ) * (B ^ 2 / S) := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [hdiv]; linarith
  rw [hjbPotential_def, lqDrift_def, lqVol_def, lqReward_def, lqFeedbackMean_def,
    lqPotentialPeak_def]
  change _ = -(1 / 2 : ℝ) * S * (u - B / S) ^ 2 +
    (B ^ 2 / (2 * S) + (1 / 2 : ℝ) * (2 * C ^ 2 * gLowerGen σLow σHigh v'' - M) * x ^ 2 +
      (A * v' - P) * x)
  have hlin : -(1 / 2 : ℝ) * S * (u - B / S) ^ 2 +
      (B ^ 2 / (2 * S) + (1 / 2 : ℝ) * (2 * C ^ 2 * gLowerGen σLow σHigh v'' - M) * x ^ 2 +
        (A * v' - P) * x) =
      (-(1 / 2 : ℝ) * S * (u - B / S) ^ 2 + B ^ 2 / (2 * S)) +
        (1 / 2 : ℝ) * (2 * C ^ 2 * gLowerGen σLow σHigh v'' - M) * x ^ 2 +
        (A * v' - P) * x := by ring
  rw [hlin, hcs2]
  dsimp only [S, B]; rw [lqHjbEffectiveCurv_def]; ring

/-- Integrability of `u ↦ exp (hjbPotential ... x u / lam)` on `Set.univ` when `0 < lam` and
`0 < lqHjbEffectiveCurv K D σLow σHigh v''`. -/
theorem integrableOn_exp_hjbPotential_lq (A F C D M I K P Q σLow σHigh : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (v' : ℝ) {v'' : ℝ} (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh v'')
    (x : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (hjbPotential σLow σHigh (lqDrift A F) (lqVol C D)
      (lqReward M I K P Q) v' v'' x u / lam)) Set.univ volume :=
  integrableOn_exp_quadPotential hlam hS (lqFeedbackMean F C D I Q K σLow σHigh v' v'' x)
    (lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x)
    (hjbPotential_lq_eq_quad A F C D M I K P Q σLow σHigh v' hS.ne' x)

/-- Integrability of `u ↦ hjbPotential ... x u * exp (hjbPotential ... x u / lam)` on `Set.univ`
when `0 < lam` and `0 < lqHjbEffectiveCurv K D σLow σHigh v''`. -/
theorem integrableOn_mul_exp_hjbPotential_lq (A F C D M I K P Q σLow σHigh : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (v' : ℝ) {v'' : ℝ} (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh v'')
    (x : ℝ) :
    IntegrableOn (fun u ↦ hjbPotential σLow σHigh (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) v' v'' x u * Real.exp (hjbPotential σLow σHigh (lqDrift A F)
        (lqVol C D) (lqReward M I K P Q) v' v'' x u / lam)) Set.univ volume :=
  integrableOn_mul_exp_quadPotential hlam hS (lqFeedbackMean F C D I Q K σLow σHigh v' v'' x)
    (lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x)
    (hjbPotential_lq_eq_quad A F C D M I K P Q σLow σHigh v' hS.ne' x)

/-- Reduction of `optimalFeedbackDensity` in the LQ model to the canonical Gaussian density
`gaussianPDFReal (lqFeedbackMean ...) ⟨lqFeedbackVar ..., _⟩` when `0 < lam` and
`0 < lqHjbEffectiveCurv K D σLow σHigh v''`. -/
theorem optimalFeedbackDensity_lq_eq_gaussianPDFReal (A F C D M I K P Q σLow σHigh : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (v' : ℝ) {v'' : ℝ}
    (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh v'') (x u : ℝ) :
    optimalFeedbackDensity Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) v' v'' x u =
      gaussianPDFReal (lqFeedbackMean F C D I Q K σLow σHigh v' v'' x)
        ⟨lqFeedbackVar lam K D σLow σHigh v'', (lqFeedbackVar_pos hlam hS).le⟩ u := by
  rw [optimalFeedbackDensity_def]
  exact gibbsFeedbackDensity_quadPotential hlam hS (lqFeedbackMean F C D I Q K σLow σHigh v' v'' x)
    (lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x)
    (hjbPotential_lq_eq_quad A F C D M I K P Q σLow σHigh v' hS.ne' x) u

/-- Closed-form softmax log-partition value for the LQ HJB potential when `0 < lam` and
`0 < lqHjbEffectiveCurv K D σLow σHigh v''`. -/
theorem mul_log_gibbsPartition_hjbPotential_lq (A F C D M I K P Q σLow σHigh : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (v' : ℝ) {v'' : ℝ} (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh v'')
    (x : ℝ) :
    lam * Real.log (gibbsPartition Set.univ lam
        (hjbPotential σLow σHigh (lqDrift A F) (lqVol C D) (lqReward M I K P Q) v' v'' x)) =
      lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x + (lam / 2) *
        (Real.log (2 * Real.pi * Real.exp 1 * lam / lqHjbEffectiveCurv K D σLow σHigh v'') - 1) :=
  mul_log_gibbsPartition_quadPotential hlam hS (lqFeedbackMean F C D I Q K σLow σHigh v' v'' x)
    (lqPotentialPeak A F C D M I K P Q σLow σHigh v' v'' x)
    (hjbPotential_lq_eq_quad A F C D M I K P Q σLow σHigh v' hS.ne' x)

/-- Exact characterization of the unconstrained exploratory LQ HJB equation at state `x` when
`0 < lam` and `0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) x)`. -/
theorem hjb_equation_lq_iff (A F C D M I K P Q σLow σHigh ρ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (v : ℝ → ℝ) (x : ℝ)
    (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) x)) :
    IsGreatest
        (hjbObjectiveIntegral Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
            (lqReward M I K P Q) (deriv v x) (deriv (deriv v) x) x ''
          {θ : ℝ → ℝ | IsActionDensity Set.univ θ ∧
            IntegrableOn (fun u ↦ hjbPotential σLow σHigh (lqDrift A F) (lqVol C D)
              (lqReward M I K P Q) (deriv v x) (deriv (deriv v) x) x u * θ u) Set.univ volume ∧
            IntegrableOn (fun u ↦ θ u * Real.log (θ u)) Set.univ volume})
        (ρ * v x) ↔
      ρ * v x =
        lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv v x) (deriv (deriv v) x) x +
          (lam / 2) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam /
              lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) x)) - 1) := by
  have hvol : volume (Set.univ : Set ℝ) ≠ 0 := by simp
  rw [hjb_equation_iff_eq_log_gibbsPartition hvol σLow σHigh ρ hlam v x
    (integrableOn_exp_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam _ hS x)
    (integrableOn_mul_exp_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam _ hS x),
    mul_log_gibbsPartition_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam _ hS x]

/-- At `v'' = 0`, the effective LQ HJB curvature reduces to `K`, independent of `[σLow, σHigh]`. -/
theorem lqHjbEffectiveCurv_zero (K D σLow σHigh : ℝ) :
    lqHjbEffectiveCurv K D σLow σHigh 0 = K := by simp

/-- In a convex value region (`0 < v''`), `lqHjbEffectiveCurv` evaluates to
`K - D ^ 2 * σLow ^ 2 * v''`. -/
theorem lqHjbEffectiveCurv_of_pos (K D σLow σHigh : ℝ) {v'' : ℝ} (hv'' : 0 < v'') :
    lqHjbEffectiveCurv K D σLow σHigh v'' = K - D ^ 2 * σLow ^ 2 * v'' := by
  rw [lqHjbEffectiveCurv_def, gLowerGen_of_pos σLow σHigh hv'']; ring

/-- In a convex value region (`0 < v''`), narrowing Knightian ambiguity from below via a larger
lower volatility estimate `0 ≤ σLow₁ < σLow₂` strictly increases the Gaussian exploration variance
`lqFeedbackVar`. -/
theorem lqFeedbackVar_strictMono_σLow_of_pos {lam K D σLow₁ σLow₂ : ℝ} (σHigh : ℝ)
    {v'' : ℝ} (hv'' : 0 < v'') (hlam : 0 < lam) (hD : D ≠ 0) (hLow₁ : 0 ≤ σLow₁)
    (h12 : σLow₁ < σLow₂) (hcurv₂ : 0 < K - D ^ 2 * σLow₂ ^ 2 * v'') :
    lqFeedbackVar lam K D σLow₁ σHigh v'' < lqFeedbackVar lam K D σLow₂ σHigh v'' := by
  rw [lqFeedbackVar_def, lqFeedbackVar_def, lqHjbEffectiveCurv_of_pos K D σLow₁ σHigh hv'',
    lqHjbEffectiveCurv_of_pos K D σLow₂ σHigh hv'']
  have hsq : σLow₁ ^ 2 < σLow₂ ^ 2 := by nlinarith
  have hprod : D ^ 2 * σLow₁ ^ 2 * v'' < D ^ 2 * σLow₂ ^ 2 * v'' :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq (sq_pos_of_ne_zero hD)) hv''
  exact div_lt_div_of_pos_left hlam hcurv₂ (by linarith)

/-- In a concave value region (`v'' < 0`), `lqHjbEffectiveCurv` evaluates to
`K - D ^ 2 * σHigh ^ 2 * v''`. -/
theorem lqHjbEffectiveCurv_of_neg (K D σLow σHigh : ℝ) {v'' : ℝ} (hv'' : v'' < 0) :
    lqHjbEffectiveCurv K D σLow σHigh v'' = K - D ^ 2 * σHigh ^ 2 * v'' := by
  rw [lqHjbEffectiveCurv_def, gLowerGen_of_neg σLow σHigh hv'']; ring

/-- Automatic strict positivity of `lqHjbEffectiveCurv` in any concave value region (`v'' < 0`)
whenever `0 < K`. -/
theorem lqHjbEffectiveCurv_pos_of_neg {K : ℝ} (hK : 0 < K) (D σLow σHigh : ℝ) {v'' : ℝ}
    (hv'' : v'' < 0) :
    0 < lqHjbEffectiveCurv K D σLow σHigh v'' := by
  rw [lqHjbEffectiveCurv_of_neg K D σLow σHigh hv'']
  have hnn : 0 ≤ D ^ 2 * σHigh ^ 2 * (-v'') :=
    mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg σHigh)) (neg_nonneg.mpr hv''.le)
  linarith

/-- In a concave value region (`v'' < 0`) with `0 < K`, elevated Knightian ambiguity via a larger
upper volatility bound `0 ≤ σHigh₁ < σHigh₂` strictly decreases the Gaussian exploration variance
`lqFeedbackVar`. -/
theorem lqFeedbackVar_strictAnti_σHigh_of_neg {lam K D : ℝ} (σLow : ℝ) {σHigh₁ σHigh₂ v'' : ℝ}
    (hv'' : v'' < 0) (hK : 0 < K) (hlam : 0 < lam) (hD : D ≠ 0) (hHigh₁ : 0 ≤ σHigh₁)
    (h12 : σHigh₁ < σHigh₂) :
    lqFeedbackVar lam K D σLow σHigh₂ v'' < lqFeedbackVar lam K D σLow σHigh₁ v'' := by
  have hcurv₁ : 0 < lqHjbEffectiveCurv K D σLow σHigh₁ v'' :=
    lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh₁ hv''
  rw [lqFeedbackVar_def, lqFeedbackVar_def]
  refine div_lt_div_of_pos_left hlam hcurv₁ ?_
  rw [lqHjbEffectiveCurv_of_neg K D σLow σHigh₁ hv'',
    lqHjbEffectiveCurv_of_neg K D σLow σHigh₂ hv'']
  have hsq : σHigh₁ ^ 2 < σHigh₂ ^ 2 := by nlinarith
  have hprod : D ^ 2 * σHigh₁ ^ 2 * (-v'') < D ^ 2 * σHigh₂ ^ 2 * (-v'') :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq (sq_pos_of_ne_zero hD)) (neg_pos.mpr hv'')
  linarith

end GaussianFeedbackAndSensitivity

/-! ### 3. Quadratic value functions, concave Riccati system, stability, existence & sensitivity -/

section RiccatiAlgebraAndSensitivity

/-- Quadratic candidate value function `v(x) = (1 / 2) * k₂ * x ^ 2 + k₁ * x + k₀`. -/
def quadValue (k₂ k₁ k₀ x : ℝ) : ℝ := (1 / 2 : ℝ) * k₂ * x ^ 2 + k₁ * x + k₀
/-- Definitional unfolding of `quadValue`. -/
theorem quadValue_def (k₂ k₁ k₀ x : ℝ) :
    quadValue k₂ k₁ k₀ x = (1 / 2 : ℝ) * k₂ * x ^ 2 + k₁ * x + k₀ := by rfl
@[simp, grind =] theorem quadValue_apply (k₂ k₁ k₀ x : ℝ) :
    quadValue k₂ k₁ k₀ x = (1 / 2 : ℝ) * k₂ * x ^ 2 + k₁ * x + k₀ := by rfl

/-- Twice continuous differentiability `ContDiff ℝ 2 (quadValue k₂ k₁ k₀)` of any quadratic
value function. -/
theorem contDiff_quadValue (k₂ k₁ k₀ : ℝ) : ContDiff ℝ 2 (quadValue k₂ k₁ k₀) := by
  rw [funext (quadValue_def k₂ k₁ k₀)]
  exact ((contDiff_const.mul (contDiff_id.pow 2)).add
    (contDiff_const.mul contDiff_id)).add contDiff_const

private lemma hasDerivAt_quadValue (k₂ k₁ k₀ x : ℝ) :
    HasDerivAt (quadValue k₂ k₁ k₀) (k₂ * x + k₁) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * k₂ * y ^ 2)
      ((1 / 2 : ℝ) * k₂ * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * k₂)
  have h2 : HasDerivAt (fun y : ℝ ↦ k₁ * y) (k₁ * 1) x := (hasDerivAt_id' x).const_mul k₁
  have h3 := (h1.add h2).add_const k₀
  have hd_eq : (1 / 2 : ℝ) * k₂ * ((2 : ℕ) * x ^ (2 - 1)) + k₁ * 1 = k₂ * x + k₁ := by
    push_cast; ring
  rw [hd_eq] at h3
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ quadValue_def k₂ k₁ k₀ y)

/-- First derivative `deriv (quadValue k₂ k₁ k₀) x = k₂ * x + k₁` of `quadValue`. -/
@[simp, grind =] theorem deriv_quadValue (k₂ k₁ k₀ x : ℝ) :
    deriv (quadValue k₂ k₁ k₀) x = k₂ * x + k₁ :=
  (hasDerivAt_quadValue k₂ k₁ k₀ x).deriv

/-- Second derivative `deriv (deriv (quadValue k₂ k₁ k₀)) x = k₂` of `quadValue`. -/
@[simp, grind =] theorem deriv_deriv_quadValue (k₂ k₁ k₀ x : ℝ) :
    deriv (deriv (quadValue k₂ k₁ k₀)) x = k₂ := by
  rw [funext (deriv_quadValue k₂ k₁ k₀)]
  have hd : HasDerivAt (fun y : ℝ ↦ k₂ * y + k₁) k₂ x := by
    simpa using ((hasDerivAt_id' x).const_mul k₂).add_const k₁
  exact hd.deriv

/-- Concave-regime effective curvature `K - α₂ * D ^ 2 * σHigh ^ 2`. -/
def lqConcaveCurv (K D σHigh α₂ : ℝ) : ℝ := K - α₂ * D ^ 2 * σHigh ^ 2
/-- Definitional unfolding of `lqConcaveCurv`. -/
theorem lqConcaveCurv_def (K D σHigh α₂ : ℝ) :
    lqConcaveCurv K D σHigh α₂ = K - α₂ * D ^ 2 * σHigh ^ 2 := by rfl
@[simp, grind =] theorem lqConcaveCurv_apply (K D σHigh α₂ : ℝ) :
    lqConcaveCurv K D σHigh α₂ = K - α₂ * D ^ 2 * σHigh ^ 2 := by rfl

/-- Strict positivity of `lqConcaveCurv K D σHigh α₂` whenever `0 < K` and `α₂ ≤ 0`. -/
theorem lqConcaveCurv_pos_of_nonpos {K : ℝ} (hK : 0 < K) (D σHigh : ℝ) {α₂ : ℝ} (hα₂ : α₂ ≤ 0) :
    0 < lqConcaveCurv K D σHigh α₂ := by
  rw [lqConcaveCurv_def]
  have hnn : 0 ≤ (-α₂) * (D ^ 2 * σHigh ^ 2) :=
    mul_nonneg (neg_nonneg.mpr hα₂) (mul_nonneg (sq_nonneg D) (sq_nonneg σHigh))
  linarith

/-- Strict positivity of `lqConcaveCurv K D σHigh α₂` whenever `0 < K` and `α₂ < 0`. -/
theorem lqConcaveCurv_pos {K : ℝ} (hK : 0 < K) (D σHigh : ℝ) {α₂ : ℝ} (hα₂ : α₂ < 0) :
    0 < lqConcaveCurv K D σHigh α₂ :=
  lqConcaveCurv_pos_of_nonpos hK D σHigh hα₂.le

/-- Coincidence of `lqHjbEffectiveCurv` with `lqConcaveCurv` for `α₂ ≤ 0`. -/
theorem lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos (K D σLow σHigh : ℝ) {α₂ : ℝ}
    (hα₂ : α₂ ≤ 0) :
    lqHjbEffectiveCurv K D σLow σHigh α₂ = lqConcaveCurv K D σHigh α₂ := by
  rw [lqHjbEffectiveCurv_def, gLowerGen_of_nonpos σLow σHigh hα₂, lqConcaveCurv_def]; ring

/-- Linear state-feedback gain `(α₂ * (F + C * D * σHigh ^ 2) - I) / lqConcaveCurv K D σHigh α₂`.
-/
def lqFeedbackGain (F C D I K σHigh α₂ : ℝ) : ℝ :=
  (α₂ * (F + C * D * σHigh ^ 2) - I) / lqConcaveCurv K D σHigh α₂
/-- Definitional unfolding of `lqFeedbackGain`. -/
theorem lqFeedbackGain_def (F C D I K σHigh α₂ : ℝ) :
    lqFeedbackGain F C D I K σHigh α₂ =
      (α₂ * (F + C * D * σHigh ^ 2) - I) / lqConcaveCurv K D σHigh α₂ := by rfl
@[simp, grind =] theorem lqFeedbackGain_apply (F C D I K σHigh α₂ : ℝ) :
    lqFeedbackGain F C D I K σHigh α₂ =
      (α₂ * (F + C * D * σHigh ^ 2) - I) / lqConcaveCurv K D σHigh α₂ := by rfl

/-- Affine state-feedback intercept `(α₁ * F - Q) / lqConcaveCurv K D σHigh α₂`. -/
def lqFeedbackIntercept (F D Q K σHigh α₂ α₁ : ℝ) : ℝ :=
  (α₁ * F - Q) / lqConcaveCurv K D σHigh α₂
/-- Definitional unfolding of `lqFeedbackIntercept`. -/
theorem lqFeedbackIntercept_def (F D Q K σHigh α₂ α₁ : ℝ) :
    lqFeedbackIntercept F D Q K σHigh α₂ α₁ = (α₁ * F - Q) / lqConcaveCurv K D σHigh α₂ := by rfl
@[simp, grind =] theorem lqFeedbackIntercept_apply (F D Q K σHigh α₂ α₁ : ℝ) :
    lqFeedbackIntercept F D Q K σHigh α₂ α₁ = (α₁ * F - Q) / lqConcaveCurv K D σHigh α₂ := by rfl

/-- Optimal feedback action mean `((α₂ * (F + C * D * σHigh ^ 2) - I) * x + α₁ * F - Q) /
lqConcaveCurv K D σHigh α₂`. -/
def lqOptimalPolicyMean (F C D I Q K σHigh α₂ α₁ x : ℝ) : ℝ :=
  ((α₂ * (F + C * D * σHigh ^ 2) - I) * x + α₁ * F - Q) / lqConcaveCurv K D σHigh α₂
/-- Definitional unfolding of `lqOptimalPolicyMean`. -/
theorem lqOptimalPolicyMean_def (F C D I Q K σHigh α₂ α₁ x : ℝ) :
    lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x =
      ((α₂ * (F + C * D * σHigh ^ 2) - I) * x + α₁ * F - Q) / lqConcaveCurv K D σHigh α₂ := by rfl
@[simp, grind =] theorem lqOptimalPolicyMean_apply (F C D I Q K σHigh α₂ α₁ x : ℝ) :
    lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x =
      ((α₂ * (F + C * D * σHigh ^ 2) - I) * x + α₁ * F - Q) / lqConcaveCurv K D σHigh α₂ := by rfl

/-- Decomposition of `lqOptimalPolicyMean` into `lqFeedbackGain * x + lqFeedbackIntercept`. -/
theorem lqOptimalPolicyMean_eq_gain_add_intercept (F C D I Q K σHigh α₂ α₁ x : ℝ) :
    lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x =
      lqFeedbackGain F C D I K σHigh α₂ * x + lqFeedbackIntercept F D Q K σHigh α₂ α₁ := by
  rw [lqOptimalPolicyMean_def, lqFeedbackGain_def, lqFeedbackIntercept_def]; ring

/-- Evaluation of `lqFeedbackMean` on `quadValue α₂ α₁ α₀` in the concave regime `α₂ ≤ 0`. -/
theorem lqFeedbackMean_quadValue_of_nonpos (F C D I Q K σLow σHigh : ℝ) {α₂ : ℝ}
    (hα₂ : α₂ ≤ 0) (α₁ α₀ x : ℝ) :
    lqFeedbackMean F C D I Q K σLow σHigh (deriv (quadValue α₂ α₁ α₀) x)
        (deriv (deriv (quadValue α₂ α₁ α₀)) x) x =
      lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x := by
  rw [deriv_quadValue, deriv_deriv_quadValue, lqFeedbackMean_def,
    lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos K D σLow σHigh hα₂,
    gLowerGen_of_nonpos σLow σHigh hα₂, lqOptimalPolicyMean_def]
  congr 1; ring

/-- State-independent optimal Gaussian policy variance `lam / lqConcaveCurv K D σHigh α₂` in the
concave value regime. -/
def lqOptimalPolicyVar (lam K D σHigh α₂ : ℝ) : ℝ := lam / lqConcaveCurv K D σHigh α₂
/-- Definitional unfolding of `lqOptimalPolicyVar`. -/
theorem lqOptimalPolicyVar_def (lam K D σHigh α₂ : ℝ) :
    lqOptimalPolicyVar lam K D σHigh α₂ = lam / lqConcaveCurv K D σHigh α₂ := by rfl
@[simp, grind =] theorem lqOptimalPolicyVar_apply (lam K D σHigh α₂ : ℝ) :
    lqOptimalPolicyVar lam K D σHigh α₂ = lam / lqConcaveCurv K D σHigh α₂ := by rfl

/-- Strict positivity of `lqOptimalPolicyVar` when `0 < lam`, `0 < K`, and `α₂ ≤ 0`. -/
theorem lqOptimalPolicyVar_pos {lam K : ℝ} (hlam : 0 < lam) (hK : 0 < K) (D σHigh : ℝ)
    {α₂ : ℝ} (hα₂ : α₂ ≤ 0) :
    0 < lqOptimalPolicyVar lam K D σHigh α₂ := by
  rw [lqOptimalPolicyVar_def]; exact div_pos hlam (lqConcaveCurv_pos_of_nonpos hK D σHigh hα₂)

/-- Coincidence of `lqFeedbackVar` with `lqOptimalPolicyVar` for `α₂ ≤ 0`. -/
theorem lqFeedbackVar_eq_lqOptimalPolicyVar_of_nonpos (lam K D σLow σHigh : ℝ) {α₂ : ℝ}
    (hα₂ : α₂ ≤ 0) :
    lqFeedbackVar lam K D σLow σHigh α₂ = lqOptimalPolicyVar lam K D σHigh α₂ := by
  rw [lqFeedbackVar_def, lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos K D σLow σHigh hα₂,
    lqOptimalPolicyVar_def]

/-- Closed-loop drift slope `A₁ = A + F * lqFeedbackGain F C D I K σHigh α₂`. -/
def closedLoopA1 (A F C D I K σHigh α₂ : ℝ) : ℝ := A + F * lqFeedbackGain F C D I K σHigh α₂
/-- Definitional unfolding of `closedLoopA1`. -/
theorem closedLoopA1_def (A F C D I K σHigh α₂ : ℝ) :
    closedLoopA1 A F C D I K σHigh α₂ = A + F * lqFeedbackGain F C D I K σHigh α₂ := by rfl
@[simp, grind =] theorem closedLoopA1_apply (A F C D I K σHigh α₂ : ℝ) :
    closedLoopA1 A F C D I K σHigh α₂ = A + F * lqFeedbackGain F C D I K σHigh α₂ := by rfl

/-- Closed-loop drift intercept `A₂ = F * lqFeedbackIntercept F D Q K σHigh α₂ α₁`. -/
def closedLoopA2 (F D Q K σHigh α₂ α₁ : ℝ) : ℝ := F * lqFeedbackIntercept F D Q K σHigh α₂ α₁
/-- Definitional unfolding of `closedLoopA2`. -/
theorem closedLoopA2_def (F D Q K σHigh α₂ α₁ : ℝ) :
    closedLoopA2 F D Q K σHigh α₂ α₁ = F * lqFeedbackIntercept F D Q K σHigh α₂ α₁ := by rfl
@[simp, grind =] theorem closedLoopA2_apply (F D Q K σHigh α₂ α₁ : ℝ) :
    closedLoopA2 F D Q K σHigh α₂ α₁ = F * lqFeedbackIntercept F D Q K σHigh α₂ α₁ := by rfl

/-- Closed-loop volatility slope `B₁ = C + D * lqFeedbackGain F C D I K σHigh α₂`. -/
def closedLoopB1 (F C D I K σHigh α₂ : ℝ) : ℝ := C + D * lqFeedbackGain F C D I K σHigh α₂
/-- Definitional unfolding of `closedLoopB1`. -/
theorem closedLoopB1_def (F C D I K σHigh α₂ : ℝ) :
    closedLoopB1 F C D I K σHigh α₂ = C + D * lqFeedbackGain F C D I K σHigh α₂ := by rfl
@[simp, grind =] theorem closedLoopB1_apply (F C D I K σHigh α₂ : ℝ) :
    closedLoopB1 F C D I K σHigh α₂ = C + D * lqFeedbackGain F C D I K σHigh α₂ := by rfl

/-- Closed-loop volatility intercept `B₂ = D * lqFeedbackIntercept F D Q K σHigh α₂ α₁`. -/
def closedLoopB2 (F D Q K σHigh α₂ α₁ : ℝ) : ℝ := D * lqFeedbackIntercept F D Q K σHigh α₂ α₁
/-- Definitional unfolding of `closedLoopB2`. -/
theorem closedLoopB2_def (F D Q K σHigh α₂ α₁ : ℝ) :
    closedLoopB2 F D Q K σHigh α₂ α₁ = D * lqFeedbackIntercept F D Q K σHigh α₂ α₁ := by rfl
@[simp, grind =] theorem closedLoopB2_apply (F D Q K σHigh α₂ α₁ : ℝ) :
    closedLoopB2 F D Q K σHigh α₂ α₁ = D * lqFeedbackIntercept F D Q K σHigh α₂ α₁ := by rfl

/-- Exploratory closed-loop variance shift `C₁ = lam * D ^ 2 / lqConcaveCurv K D σHigh α₂`. -/
def closedLoopC1 (lam K D σHigh α₂ : ℝ) : ℝ := lam * D ^ 2 / lqConcaveCurv K D σHigh α₂
/-- Definitional unfolding of `closedLoopC1`. -/
theorem closedLoopC1_def (lam K D σHigh α₂ : ℝ) :
    closedLoopC1 lam K D σHigh α₂ = lam * D ^ 2 / lqConcaveCurv K D σHigh α₂ := by rfl
@[simp, grind =] theorem closedLoopC1_apply (lam K D σHigh α₂ : ℝ) :
    closedLoopC1 lam K D σHigh α₂ = lam * D ^ 2 / lqConcaveCurv K D σHigh α₂ := by rfl

/-- Factorization `closedLoopC1 lam K D σHigh α₂ = D ^ 2 * lqOptimalPolicyVar lam K D σHigh α₂`. -/
theorem closedLoopC1_eq_sq_mul_lqOptimalPolicyVar (lam K D σHigh α₂ : ℝ) :
    closedLoopC1 lam K D σHigh α₂ = D ^ 2 * lqOptimalPolicyVar lam K D σHigh α₂ := by
  rw [closedLoopC1_def, lqOptimalPolicyVar_def]; ring

/-- Closed-loop deterministic drift identity under `lqOptimalPolicyMean`. -/
theorem lqDrift_lqOptimalPolicyMean (A F C D I Q K σHigh α₂ α₁ x : ℝ) :
    lqDrift A F x (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x) =
      closedLoopA1 A F C D I K σHigh α₂ * x + closedLoopA2 F D Q K σHigh α₂ α₁ := by
  rw [lqDrift_def, lqOptimalPolicyMean_eq_gain_add_intercept, closedLoopA1_def, closedLoopA2_def]
  ring

/-- Closed-loop deterministic volatility identity under `lqOptimalPolicyMean`. -/
theorem lqVol_lqOptimalPolicyMean (F C D I Q K σHigh α₂ α₁ x : ℝ) :
    lqVol C D x (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x) =
      closedLoopB1 F C D I K σHigh α₂ * x + closedLoopB2 F D Q K σHigh α₂ α₁ := by
  rw [lqVol_def, lqOptimalPolicyMean_eq_gain_add_intercept, closedLoopB1_def, closedLoopB2_def]
  ring

/-- Closed-loop exploratory drift identity under the optimal Gaussian policy. -/
theorem exploratoryDrift_optimalGaussian (A F C D I Q : ℝ) {K lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (σHigh : ℝ) {α₂ : ℝ} (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) :
    exploratoryDrift Set.univ (lqDrift A F) x
        (gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
          ⟨lqOptimalPolicyVar lam K D σHigh α₂,
            (lqOptimalPolicyVar_pos hlam hK D σHigh hα₂).le⟩) =
      closedLoopA1 A F C D I K σHigh α₂ * x + closedLoopA2 F D Q K σHigh α₂ α₁ := by
  have hv := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  rw [exploratoryDrift_lqDrift A F x (isActionDensity_gaussianPDFReal _ hv)
      (integrable_mul_gaussianPDFReal _ _),
    policyMean_gaussianPDFReal _ hv, ← lqDrift_def, lqDrift_lqOptimalPolicyMean]

/-- Closed-loop exploratory squared-volatility identity under the optimal Gaussian policy. -/
theorem exploratoryVar_optimalGaussian (F C D I Q : ℝ) {K lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (σHigh : ℝ) {α₂ : ℝ} (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) :
    exploratoryVar Set.univ (lqVol C D) x
        (gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
          ⟨lqOptimalPolicyVar lam K D σHigh α₂,
            (lqOptimalPolicyVar_pos hlam hK D σHigh hα₂).le⟩) =
      (closedLoopB1 F C D I K σHigh α₂ * x + closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
        closedLoopC1 lam K D σHigh α₂ := by
  have hv := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  rw [exploratoryVar_lqVol C D x (isActionDensity_gaussianPDFReal _ hv)
      (integrable_mul_gaussianPDFReal _ _) (integrable_sq_mul_gaussianPDFReal _ _),
    policyMean_gaussianPDFReal _ hv, policyVar_gaussianPDFReal _ hv, ← lqVol_def,
    lqVol_lqOptimalPolicyMean, closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]

/-- Closed-loop exploratory volatility identity under the optimal Gaussian policy. -/
theorem exploratoryVol_optimalGaussian (F C D I Q : ℝ) {K lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (σHigh : ℝ) {α₂ : ℝ} (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) :
    exploratoryVol Set.univ (lqVol C D) x
        (gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
          ⟨lqOptimalPolicyVar lam K D σHigh α₂,
            (lqOptimalPolicyVar_pos hlam hK D σHigh hα₂).le⟩) =
      Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * x + closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
        closedLoopC1 lam K D σHigh α₂) := by
  rw [exploratoryVol_def, exploratoryVar_optimalGaussian F C D I Q hK hlam σHigh hα₂ α₁ x]

/-- Concave (`k₂ < 0`) algebraic Riccati-linear system characterizing a quadratic solution
`quadValue k₂ k₁ k₀` of the non-exploratory LQ HJB equation under upper volatility `σHigh`. -/
def IsNonExploratoryLQHJBRoot (A F C D M I K P Q σHigh ρ k₂ k₁ k₀ : ℝ) : Prop :=
  k₂ < 0 ∧
    ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M ∧
    ρ * k₁ = (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
      A * k₁ - P ∧
    ρ * k₀ = (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂)
/-- Definitional unfolding of `IsNonExploratoryLQHJBRoot`. -/
theorem isNonExploratoryLQHJBRoot_def (A F C D M I K P Q σHigh ρ k₂ k₁ k₀ : ℝ) :
    IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀ =
      (k₂ < 0 ∧
        ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
          (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M ∧
        ρ * k₁ = (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
          A * k₁ - P ∧
        ρ * k₀ = (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂)) := by rfl
@[simp, grind =] theorem isNonExploratoryLQHJBRoot_iff
    {A F C D M I K P Q σHigh ρ k₂ k₁ k₀ : ℝ} :
    IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀ ↔
      k₂ < 0 ∧
        ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
          (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M ∧
        ρ * k₁ = (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
          A * k₁ - P ∧
        ρ * k₀ = (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) := by rfl

/-- Concave (`k₂ < 0`) algebraic Riccati-linear system characterizing a quadratic solution
`quadValue k₂ k₁ k₀` of the entropy-regularized exploratory LQ HJB equation under upper volatility
`σHigh`. -/
def IsExploratoryLQHJBRoot (A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ : ℝ) : Prop :=
  k₂ < 0 ∧
    ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M ∧
    ρ * k₁ = (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
      A * k₁ - P ∧
    ρ * k₀ = (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) +
      (lam / 2) * (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh k₂) - 1)
/-- Definitional unfolding of `IsExploratoryLQHJBRoot`. -/
theorem isExploratoryLQHJBRoot_def (A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ : ℝ) :
    IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ =
      (k₂ < 0 ∧
        ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
          (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M ∧
        ρ * k₁ = (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
          A * k₁ - P ∧
        ρ * k₀ = (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) +
          (lam / 2) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh k₂) - 1)) := by
  rfl
@[simp, grind =] theorem isExploratoryLQHJBRoot_iff
    {A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ : ℝ} :
    IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ ↔
      k₂ < 0 ∧
        ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
          (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M ∧
        ρ * k₁ = (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
          A * k₁ - P ∧
        ρ * k₀ = (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) +
          (lam / 2) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh k₂) - 1) := by
  rfl

/-- Exact algebraic equivalence between exploratory and non-exploratory concave LQ HJB roots via
the constant entropy shift `(lam / (2 * ρ)) * (log (2 * π * e * lam / lqConcaveCurv ...) - 1)` when
`0 < ρ`. -/
theorem isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot
    (A F C D M I K P Q σHigh : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (lam α₂ α₁ α₀ : ℝ) :
    IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam α₂ α₁
        (α₀ + (lam / (2 * ρ)) *
          (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)) ↔
      IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ := by
  let L := Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1
  have hshift : ρ * (α₀ + (lam / (2 * ρ)) * L) = ρ * α₀ + (lam / 2) * L := by
    field_simp [hρ.ne']
  rw [isExploratoryLQHJBRoot_iff, isNonExploratoryLQHJBRoot_iff]
  change (α₂ < 0 ∧ _ ∧ _ ∧ ρ * (α₀ + (lam / (2 * ρ)) * L) = _ + (lam / 2) * L) ↔ _
  rw [hshift]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma quad_poly_eq_iff {a₂ a₁ a₀ b₂ b₁ b₀ : ℝ} :
    (∀ x : ℝ, (1 / 2 : ℝ) * a₂ * x ^ 2 + a₁ * x + a₀ =
        (1 / 2 : ℝ) * b₂ * x ^ 2 + b₁ * x + b₀) ↔
      a₂ = b₂ ∧ a₁ = b₁ ∧ a₀ = b₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨h2, h1, h0⟩ x ↦ by rw [h2, h1, h0]⟩
  have h0 := h 0; have hpos := h 1; have hneg := h (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma lqPotentialPeak_quadValue_of_neg (A F C D M I K P Q σLow σHigh : ℝ) {k₂ : ℝ}
    (hk₂ : k₂ < 0) (k₁ k₀ x : ℝ) :
    lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv (quadValue k₂ k₁ k₀) x)
        (deriv (deriv (quadValue k₂ k₁ k₀)) x) x =
      (1 / 2 : ℝ) *
          ((k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
            (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M) * x ^ 2 +
        ((k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
          A * k₁ - P) * x +
        (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) := by
  rw [deriv_quadValue, deriv_deriv_quadValue, lqPotentialPeak_def,
    lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos K D σLow σHigh hk₂.le,
    gLowerGen_of_neg σLow σHigh hk₂]
  have hdiv : ∀ a S : ℝ, a / (2 * S) = (1 / 2 : ℝ) * (a / S) := fun a S ↦ by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  rw [hdiv _ (lqConcaveCurv K D σHigh k₂)]; ring

/-- Polynomial characterization of the exploratory LQ HJB right-hand side for a concave quadratic
candidate `quadValue k₂ k₁ k₀` (`k₂ < 0`). -/
theorem forall_exploratory_hjb_quadValue_iff (A F C D M I K P Q σLow σHigh ρ lam : ℝ)
    {k₂ : ℝ} (hk₂ : k₂ < 0) (k₁ k₀ : ℝ) :
    (∀ x : ℝ, ρ * quadValue k₂ k₁ k₀ x =
        lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv (quadValue k₂ k₁ k₀) x)
            (deriv (deriv (quadValue k₂ k₁ k₀)) x) x +
          (lam / 2) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam /
              lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv (quadValue k₂ k₁ k₀)) x)) - 1)) ↔
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ := by
  let b₂ := (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
    (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M
  let b₁ := (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
    A * k₁ - P
  let b₀ := (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) +
    (lam / 2) * (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh k₂) - 1)
  have heq : ∀ x : ℝ,
      (ρ * quadValue k₂ k₁ k₀ x =
        lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv (quadValue k₂ k₁ k₀) x)
            (deriv (deriv (quadValue k₂ k₁ k₀)) x) x +
          (lam / 2) * (Real.log (2 * Real.pi * Real.exp 1 * lam /
            lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv (quadValue k₂ k₁ k₀)) x)) - 1)) ↔
      (1 / 2 : ℝ) * (ρ * k₂) * x ^ 2 + (ρ * k₁) * x + ρ * k₀ =
        (1 / 2 : ℝ) * b₂ * x ^ 2 + b₁ * x + b₀ := fun x ↦ by
    rw [lqPotentialPeak_quadValue_of_neg A F C D M I K P Q σLow σHigh hk₂ k₁ k₀ x,
      deriv_deriv_quadValue,
      lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos K D σLow σHigh hk₂.le, quadValue_def]
    dsimp only [b₂, b₁, b₀]; constructor <;> intro h <;> linarith
  rw [forall_congr' heq, quad_poly_eq_iff, isExploratoryLQHJBRoot_iff]
  exact ⟨fun h ↦ ⟨hk₂, h⟩, fun h ↦ h.2⟩

/-- Full variational characterization of `quadValue k₂ k₁ k₀` (`k₂ < 0`) solving the unconstrained
exploratory LQ HJB maximization at all states `x : ℝ` when `0 < K` and `0 < lam`. -/
theorem forall_isGreatest_exploratory_hjb_quadValue_iff
    (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K) (P Q σLow σHigh ρ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {k₂ : ℝ} (hk₂ : k₂ < 0) (k₁ k₀ : ℝ) :
    (∀ x : ℝ,
      IsGreatest
        (hjbObjectiveIntegral Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
            (lqReward M I K P Q) (deriv (quadValue k₂ k₁ k₀) x)
            (deriv (deriv (quadValue k₂ k₁ k₀)) x) x ''
          {θ : ℝ → ℝ | IsActionDensity Set.univ θ ∧
            IntegrableOn (fun u ↦ hjbPotential σLow σHigh (lqDrift A F) (lqVol C D)
              (lqReward M I K P Q) (deriv (quadValue k₂ k₁ k₀) x)
              (deriv (deriv (quadValue k₂ k₁ k₀)) x) x u * θ u) Set.univ volume ∧
            IntegrableOn (fun u ↦ θ u * Real.log (θ u)) Set.univ volume})
        (ρ * quadValue k₂ k₁ k₀ x)) ↔
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀ := by
  have hS : ∀ x : ℝ,
      0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv (quadValue k₂ k₁ k₀)) x) := fun x ↦ by
    rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hk₂
  rw [forall_congr' fun x ↦
    hjb_equation_lq_iff A F C D M I K P Q σLow σHigh ρ hlam (quadValue k₂ k₁ k₀) x (hS x)]
  exact forall_exploratory_hjb_quadValue_iff A F C D M I K P Q σLow σHigh ρ lam hk₂ k₁ k₀

/-- Pointwise action objective `r(x, u) + σ(x, u) ^ 2 * gLowerGen σLow σHigh w'' + b(x, u) * w'`
of the non-exploratory HJB equation under Knightian uncertainty. -/
def nonExploratoryHjbObjective (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ) (w' w'' x u : ℝ) : ℝ :=
  r x u + (σ x u) ^ 2 * gLowerGen σLow σHigh w'' + b x u * w'
/-- Definitional unfolding of `nonExploratoryHjbObjective`. -/
theorem nonExploratoryHjbObjective_def (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ) (w' w'' x u : ℝ) :
    nonExploratoryHjbObjective σLow σHigh b σ r w' w'' x u =
      r x u + (σ x u) ^ 2 * gLowerGen σLow σHigh w'' + b x u * w' := by rfl
@[simp, grind =] theorem nonExploratoryHjbObjective_apply (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (w' w'' x u : ℝ) :
    nonExploratoryHjbObjective σLow σHigh b σ r w' w'' x u =
      r x u + (σ x u) ^ 2 * gLowerGen σLow σHigh w'' + b x u * w' := by rfl

/-- Identification of `nonExploratoryHjbObjective` with `hjbPotential`. -/
theorem nonExploratoryHjbObjective_eq_hjbPotential (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (w' w'' x u : ℝ) :
    nonExploratoryHjbObjective σLow σHigh b σ r w' w'' x u =
      hjbPotential σLow σHigh b σ r w' w'' x u := by
  rw [nonExploratoryHjbObjective_def, hjbPotential_def]

/-- Pointwise upper bound and unique global maximizer `u = lqFeedbackMean ... x` of
`nonExploratoryHjbObjective` in the LQ model whenever `0 < lqHjbEffectiveCurv K D σLow σHigh w''`.
-/
theorem isGreatest_nonExploratory_hjb_u (A F C D M I K P Q σLow σHigh w' : ℝ) {w'' : ℝ}
    (hS : 0 < lqHjbEffectiveCurv K D σLow σHigh w'') (x : ℝ) :
    IsGreatest
        (Set.range (nonExploratoryHjbObjective σLow σHigh (lqDrift A F) (lqVol C D)
          (lqReward M I K P Q) w' w'' x))
        (lqPotentialPeak A F C D M I K P Q σLow σHigh w' w'' x) ∧
      ∀ u : ℝ,
        nonExploratoryHjbObjective σLow σHigh (lqDrift A F) (lqVol C D)
            (lqReward M I K P Q) w' w'' x u =
          lqPotentialPeak A F C D M I K P Q σLow σHigh w' w'' x ↔
          u = lqFeedbackMean F C D I Q K σLow σHigh w' w'' x := by
  have hquad : ∀ u : ℝ,
      nonExploratoryHjbObjective σLow σHigh (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) w' w'' x u =
      -(1 / 2 : ℝ) * lqHjbEffectiveCurv K D σLow σHigh w'' *
          (u - lqFeedbackMean F C D I Q K σLow σHigh w' w'' x) ^ 2 +
        lqPotentialPeak A F C D M I K P Q σLow σHigh w' w'' x := fun u ↦ by
    rw [nonExploratoryHjbObjective_eq_hjbPotential]
    exact hjbPotential_lq_eq_quad A F C D M I K P Q σLow σHigh w' hS.ne' x u
  refine ⟨⟨⟨lqFeedbackMean F C D I Q K σLow σHigh w' w'' x, by rw [hquad]; ring⟩, ?_⟩, fun u ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩; rw [hquad u]
    nlinarith [sq_nonneg (u - lqFeedbackMean F C D I Q K σLow σHigh w' w'' x)]
  · rw [hquad u]
    refine ⟨fun h ↦ ?_, fun hu ↦ by rw [hu]; ring⟩
    have hsq0 : (u - lqFeedbackMean F C D I Q K σLow σHigh w' w'' x) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq0]

/-- Polynomial characterization of the non-exploratory LQ HJB equation for a concave quadratic
candidate `quadValue k₂ k₁ k₀` (`k₂ < 0`). -/
theorem forall_nonExploratory_hjb_quadValue_iff (A F C D M I K P Q σLow σHigh ρ : ℝ)
    {k₂ : ℝ} (hk₂ : k₂ < 0) (k₁ k₀ : ℝ) :
    (∀ x : ℝ, ρ * quadValue k₂ k₁ k₀ x =
        lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv (quadValue k₂ k₁ k₀) x)
          (deriv (deriv (quadValue k₂ k₁ k₀)) x) x) ↔
      IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀ := by
  let b₂ := (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
    (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M
  let b₁ := (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
    A * k₁ - P
  let b₀ := (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂)
  have heq : ∀ x : ℝ,
      (ρ * quadValue k₂ k₁ k₀ x =
        lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv (quadValue k₂ k₁ k₀) x)
          (deriv (deriv (quadValue k₂ k₁ k₀)) x) x) ↔
      (1 / 2 : ℝ) * (ρ * k₂) * x ^ 2 + (ρ * k₁) * x + ρ * k₀ =
        (1 / 2 : ℝ) * b₂ * x ^ 2 + b₁ * x + b₀ := fun x ↦ by
    rw [lqPotentialPeak_quadValue_of_neg A F C D M I K P Q σLow σHigh hk₂ k₁ k₀ x, quadValue_def]
    dsimp only [b₂, b₁, b₀]; constructor <;> intro h <;> linarith
  rw [forall_congr' heq, quad_poly_eq_iff, isNonExploratoryLQHJBRoot_iff]
  exact ⟨fun h ↦ ⟨hk₂, h⟩, fun h ↦ h.2⟩

private def riccatiQuadForm (A F C D M I K σHigh ρ k u : ℝ) : ℝ :=
  k * (2 * (A + F * u) + σHigh ^ 2 * (C + D * u) ^ 2 - ρ) - (M + 2 * I * u + K * u ^ 2)

private def riccatiResidual (A F C D M I K σHigh ρ k : ℝ) : ℝ :=
  (k * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k +
    (C ^ 2 * σHigh ^ 2 + 2 * A) * k - M - ρ * k

private lemma riccatiQuadForm_eq_completed_sq (A F C D M I K σHigh ρ : ℝ) {k : ℝ}
    (hS : lqConcaveCurv K D σHigh k ≠ 0) (u : ℝ) :
    riccatiQuadForm A F C D M I K σHigh ρ k u =
      -lqConcaveCurv K D σHigh k * (u - lqFeedbackGain F C D I K σHigh k) ^ 2 +
        riccatiResidual A F C D M I K σHigh ρ k := by
  let S := lqConcaveCurv K D σHigh k
  let α := k * (F + C * D * σHigh ^ 2) - I
  have hcs := completed_sq_div (B := α) (u := u) hS
  dsimp only [riccatiQuadForm, riccatiResidual]
  rw [lqFeedbackGain_def]
  change _ = -S * (u - α / S) ^ 2 + (α ^ 2 / S + (C ^ 2 * σHigh ^ 2 + 2 * A) * k - M - ρ * k)
  have hlin : -S * (u - α / S) ^ 2 + (α ^ 2 / S + (C ^ 2 * σHigh ^ 2 + 2 * A) * k - M - ρ * k) =
      (-S * (u - α / S) ^ 2 + α ^ 2 / S) + (C ^ 2 * σHigh ^ 2 + 2 * A) * k - M - ρ * k := by ring
  rw [hlin, hcs]
  dsimp only [S, α]; rw [lqConcaveCurv_def]; ring

private lemma riccatiQuadForm_gain_eq_residual (A F C D M I K σHigh ρ : ℝ) {k : ℝ}
    (hS : lqConcaveCurv K D σHigh k ≠ 0) :
    riccatiQuadForm A F C D M I K σHigh ρ k (lqFeedbackGain F C D I K σHigh k) =
      riccatiResidual A F C D M I K σHigh ρ k := by
  rw [riccatiQuadForm_eq_completed_sq A F C D M I K σHigh ρ hS]; ring

private lemma riccatiQuadForm_le_residual (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K)
    (σHigh ρ : ℝ) {k : ℝ} (hk : k ≤ 0) (u : ℝ) :
    riccatiQuadForm A F C D M I K σHigh ρ k u ≤
      riccatiResidual A F C D M I K σHigh ρ k := by
  have hS : 0 < lqConcaveCurv K D σHigh k := lqConcaveCurv_pos_of_nonpos hK D σHigh hk
  rw [riccatiQuadForm_eq_completed_sq A F C D M I K σHigh ρ hS.ne' u]
  nlinarith [sq_nonneg (u - lqFeedbackGain F C D I K σHigh k)]

/-- Exact Lyapunov-Riccati identity for any concave Riccati solution `k₂ < 0` with `0 < K`. -/
theorem riccati_lyapunov_identity (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K) (σHigh ρ : ℝ)
    {k₂ : ℝ} (hk₂ : k₂ < 0)
    (hric : ρ * k₂ =
      (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
        (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M) :
    k₂ * (2 * closedLoopA1 A F C D I K σHigh k₂ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 - ρ) =
      (M - I ^ 2 / K) + K * (lqFeedbackGain F C D I K σHigh k₂ + I / K) ^ 2 := by
  have hS : 0 < lqConcaveCurv K D σHigh k₂ := lqConcaveCurv_pos hK D σHigh hk₂
  have hres0 : riccatiResidual A F C D M I K σHigh ρ k₂ = 0 := by
    dsimp only [riccatiResidual]; linarith
  have hqf0 := (riccatiQuadForm_gain_eq_residual A F C D M I K σHigh ρ hS.ne').trans hres0
  dsimp only [riccatiQuadForm] at hqf0
  rw [← closedLoopA1_def, ← closedLoopB1_def] at hqf0
  have hquad : M + 2 * I * lqFeedbackGain F C D I K σHigh k₂ +
      K * (lqFeedbackGain F C D I K σHigh k₂) ^ 2 =
      (M - I ^ 2 / K) + K * (lqFeedbackGain F C D I K σHigh k₂ + I / K) ^ 2 := by
    field_simp [hK.ne']; ring
  linarith

/-- Automatic closed-loop discount dominance `2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ` for any concave
Riccati solution `k₂ < 0` when `0 < K` and `I ^ 2 / K < M`. -/
theorem closedLoop_discount_dominance_of_pos_def (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K)
    (hMI : I ^ 2 / K < M) (σHigh ρ : ℝ) {k₂ : ℝ} (hk₂ : k₂ < 0)
    (hric : ρ * k₂ =
      (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
        (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M) :
    2 * closedLoopA1 A F C D I K σHigh k₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 < ρ := by
  have hlyap := riccati_lyapunov_identity A F C D M I hK σHigh ρ hk₂ hric
  have hrhs_pos : 0 < (M - I ^ 2 / K) +
      K * (lqFeedbackGain F C D I K σHigh k₂ + I / K) ^ 2 := by
    nlinarith [sq_nonneg (lqFeedbackGain F C D I K σHigh k₂ + I / K)]
  nlinarith

/-- Closed-loop drift stability `closedLoopA1 ... k₂ < ρ` and explicit `k₁` formula from closed-loop
discount dominance when `0 < ρ`. -/
theorem closedLoopA1_lt_of_discount_dominance (A F C D I P Q K σHigh : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) {k₂ k₁ : ℝ}
    (hdom : 2 * closedLoopA1 A F C D I K σHigh k₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 < ρ) :
    closedLoopA1 A F C D I K σHigh k₂ < ρ ∧
      (ρ * k₁ =
          (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
            A * k₁ - P ↔
        k₁ = -(lqFeedbackGain F C D I K σHigh k₂ * Q + P) /
          (ρ - closedLoopA1 A F C D I K σHigh k₂)) := by
  have hBnn : 0 ≤ σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 :=
    mul_nonneg (sq_nonneg σHigh) (sq_nonneg _)
  have hA1 : closedLoopA1 A F C D I K σHigh k₂ < ρ := by linarith
  have hsub_ne : ρ - closedLoopA1 A F C D I K σHigh k₂ ≠ 0 := sub_ne_zero.mpr hA1.ne'
  refine ⟨hA1, ?_⟩
  have hrhs_eq :
      (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
        A * k₁ - P =
      closedLoopA1 A F C D I K σHigh k₂ * k₁ -
        (lqFeedbackGain F C D I K σHigh k₂ * Q + P) := by
    rw [closedLoopA1_def, lqFeedbackGain_def]; ring
  rw [hrhs_eq]
  refine ⟨fun hk₁ ↦ (eq_div_iff hsub_ne).mpr (by linarith), fun hk₁ ↦ ?_⟩
  have hlin := (eq_div_iff hsub_ne).mp hk₁
  linarith

private lemma riccati_root_sub_ineq (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K) (σHigh ρ₁ ρ₂ : ℝ)
    {k₁ k₂ : ℝ} (hk₁ : k₁ < 0) (hk₂ : k₂ ≤ 0)
    (hric₁ : ρ₁ * k₁ = (k₁ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₁ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₁ - M)
    (hric₂ : ρ₂ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M) :
    (2 * closedLoopA1 A F C D I K σHigh k₁ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₁) ^ 2 - ρ₂) * (k₂ - k₁) ≤
      (ρ₂ - ρ₁) * k₁ := by
  let L₁ := lqFeedbackGain F C D I K σHigh k₁
  have hS₁ : 0 < lqConcaveCurv K D σHigh k₁ := lqConcaveCurv_pos hK D σHigh hk₁
  have hres₁ : riccatiResidual A F C D M I K σHigh ρ₁ k₁ = 0 := by
    dsimp only [riccatiResidual]; linarith
  have hres₂ : riccatiResidual A F C D M I K σHigh ρ₂ k₂ = 0 := by
    dsimp only [riccatiResidual]; linarith
  have hq₁ := (riccatiQuadForm_gain_eq_residual A F C D M I K σHigh ρ₁ hS₁.ne').trans hres₁
  have hq₂ := (riccatiQuadForm_le_residual A F C D M I hK σHigh ρ₂ hk₂ L₁).trans_eq hres₂
  have hdiff_eq : riccatiQuadForm A F C D M I K σHigh ρ₂ k₂ L₁ -
      riccatiQuadForm A F C D M I K σHigh ρ₁ k₁ L₁ =
      (2 * closedLoopA1 A F C D I K σHigh k₁ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₁) ^ 2 - ρ₂) * (k₂ - k₁) -
      (ρ₂ - ρ₁) * k₁ := by
    dsimp only [riccatiQuadForm, L₁]; rw [closedLoopA1_def, closedLoopB1_def]; ring
  linarith

/-- Global uniqueness of a concave Riccati root `k₂ < 0` whenever `0 < K` and `I ^ 2 / K < M`. -/
theorem concave_riccati_root_unique (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K)
    (hMI : I ^ 2 / K < M) (σHigh ρ : ℝ) {k₂ k₂' : ℝ} (hk₂ : k₂ < 0) (hk₂' : k₂' < 0)
    (hric : ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M)
    (hric' : ρ * k₂' = (k₂' * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂' +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂' - M) :
    k₂ = k₂' := by
  have h1 := riccati_root_sub_ineq A F C D M I hK σHigh ρ ρ hk₂ hk₂'.le hric hric'
  have h2 := riccati_root_sub_ineq A F C D M I hK σHigh ρ ρ hk₂' hk₂.le hric' hric
  have hd1 := closedLoop_discount_dominance_of_pos_def A F C D M I hK hMI σHigh ρ hk₂ hric
  have hd2 := closedLoop_discount_dominance_of_pos_def A F C D M I hK hMI σHigh ρ hk₂' hric'
  exact le_antisymm (by nlinarith) (by nlinarith)

/-- Existence and uniqueness of a concave Riccati root `k₂ < 0` when `0 < K`, `I ^ 2 / K < M`, and
`2 * A + C ^ 2 * σHigh ^ 2 < ρ`. -/
theorem existsUnique_concave_riccati_root (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K)
    (hMI : I ^ 2 / K < M) (σHigh ρ : ℝ) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃! k₂ : ℝ, k₂ < 0 ∧
      ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
        (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M := by
  let δ := ρ - (2 * A + C ^ 2 * σHigh ^ 2)
  have hδ : 0 < δ := sub_pos.mpr hopen
  have hM_pos : 0 < M := lt_of_le_of_lt (div_nonneg (sq_nonneg I) hK.le) hMI
  let kLow := -(M + 1) / δ
  have hkLow_neg : kLow < 0 := div_neg_of_neg_of_pos (by linarith) hδ
  let f : ℝ → ℝ := riccatiResidual A F C D M I K σHigh ρ
  have hf_cont : ContinuousOn f (Set.Icc kLow 0) := by
    have hnum : Continuous (fun k : ℝ ↦ (k * (F + C * D * σHigh ^ 2) - I) ^ 2) :=
      ((continuous_id.mul continuous_const).sub continuous_const).pow 2
    have hden : Continuous (fun k : ℝ ↦ lqConcaveCurv K D σHigh k) := by
      rw [funext (lqConcaveCurv_def K D σHigh)]
      exact continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)
    have hlin : Continuous (fun k : ℝ ↦ (C ^ 2 * σHigh ^ 2 + 2 * A) * k - M - ρ * k) :=
      ((continuous_const.mul continuous_id).sub continuous_const).sub
        (continuous_const.mul continuous_id)
    have hdiv : ContinuousOn
        (fun k : ℝ ↦ (k * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k)
        (Set.Icc kLow 0) :=
      hnum.continuousOn.div hden.continuousOn fun k hk ↦
        (lqConcaveCurv_pos_of_nonpos hK D σHigh hk.2).ne'
    have hfeq : f = fun k : ℝ ↦
        (k * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k +
          ((C ^ 2 * σHigh ^ 2 + 2 * A) * k - M - ρ * k) := by
      ext k; dsimp only [f, riccatiResidual]; ring
    rw [hfeq]; exact hdiv.add hlin.continuousOn
  have hf0 : f 0 < 0 := by
    dsimp only [f, riccatiResidual]; rw [lqConcaveCurv_def]
    have h0eq : ((0 : ℝ) * (F + C * D * σHigh ^ 2) - I) ^ 2 / (K - 0 * D ^ 2 * σHigh ^ 2) +
        (C ^ 2 * σHigh ^ 2 + 2 * A) * 0 - M - ρ * 0 = I ^ 2 / K - M := by ring
    linarith
  have hfkLow : 0 < f kLow := by
    have hle := riccatiQuadForm_le_residual A F C D M I hK σHigh ρ hkLow_neg.le 0
    have hqf0 : riccatiQuadForm A F C D M I K σHigh ρ kLow 0 = 1 := by
      dsimp only [riccatiQuadForm, kLow, δ]; field_simp [hδ.ne']; ring
    linarith
  obtain ⟨k₂, hk₂_mem, hfk₂⟩ := intermediate_value_Icc' hkLow_neg.le hf_cont ⟨hf0.le, hfkLow.le⟩
  have hk₂_neg : k₂ < 0 := lt_of_le_of_ne hk₂_mem.2 fun h0 ↦ by subst h0; exact hf0.ne hfk₂
  have hric : ρ * k₂ = (k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M := by
    dsimp only [f, riccatiResidual] at hfk₂; linarith
  exact ⟨k₂, ⟨hk₂_neg, hric⟩, fun k₂' ⟨hk₂'_neg, hric'⟩ ↦
    concave_riccati_root_unique A F C D M I hK hMI σHigh ρ hk₂'_neg hk₂_neg hric' hric⟩

/-- Existence and uniqueness of the stabilizing concave exploratory LQ HJB solution triple
`(k₂, k₁, k₀)` when `0 < K`, `0 < ρ`, `I ^ 2 / K < M`, and `2 * A + C ^ 2 * σHigh ^ 2 < ρ`. -/
theorem existsUnique_stabilizing_riccati_root (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K)
    (P Q σHigh : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) (hMI : I ^ 2 / K < M)
    (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃! p : ℝ × ℝ × ℝ,
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam p.1 p.2.1 p.2.2 ∧
        2 * closedLoopA1 A F C D I K σHigh p.1 +
          σHigh ^ 2 * (closedLoopB1 F C D I K σHigh p.1) ^ 2 < ρ := by
  obtain ⟨k₂, ⟨hk₂, hric⟩, hk₂_uniq⟩ :=
    existsUnique_concave_riccati_root A F C D M I hK hMI σHigh ρ hopen
  have hdom := closedLoop_discount_dominance_of_pos_def A F C D M I hK hMI σHigh ρ hk₂ hric
  let k₁ := -(lqFeedbackGain F C D I K σHigh k₂ * Q + P) /
    (ρ - closedLoopA1 A F C D I K σHigh k₂)
  have hk₁_eq : ρ * k₁ =
      (k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
        A * k₁ - P :=
    ((closedLoopA1_lt_of_discount_dominance A F C D I P Q K σHigh hρ hdom).2).mpr rfl
  let rhs₀ := (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) +
    (lam / 2) * (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh k₂) - 1)
  let k₀ := rhs₀ / ρ
  have hk₀_eq : ρ * k₀ = rhs₀ := mul_div_cancel₀ rhs₀ hρ.ne'
  refine ⟨(k₂, k₁, k₀), ⟨isExploratoryLQHJBRoot_iff.mpr ⟨hk₂, hric, hk₁_eq, hk₀_eq⟩, hdom⟩, ?_⟩
  rintro ⟨k₂', k₁', k₀'⟩ ⟨hroot', _⟩
  obtain ⟨hk₂', hric', hk₁', hk₀'⟩ := isExploratoryLQHJBRoot_iff.mp hroot'
  dsimp only at hk₂' hric' hk₁' hk₀'
  have heq₂ : k₂' = k₂ := hk₂_uniq k₂' ⟨hk₂', hric'⟩
  subst heq₂
  have heq₁ : k₁' = k₁ :=
    ((closedLoopA1_lt_of_discount_dominance A F C D I P Q K σHigh hρ hdom).2).mp hk₁'
  subst heq₁
  have heq₀ : k₀' = k₀ := (eq_div_iff hρ.ne').mpr (by dsimp only [rhs₀]; linarith)
  subst heq₀; rfl

/-- Strict monotonicity `k₂₁ < k₂₂` of the concave Riccati root with respect to the discount rate
`ρ₁ < ρ₂` whenever `0 < K` and `I ^ 2 / K < M`. -/
theorem riccati_root_strictMono_ρ (A F C D M I : ℝ) {K : ℝ} (hK : 0 < K)
    (hMI : I ^ 2 / K < M) (σHigh : ℝ) {ρ₁ ρ₂ k₂₁ k₂₂ : ℝ} (hρ : ρ₁ < ρ₂)
    (hk₁ : k₂₁ < 0) (hk₂ : k₂₂ < 0)
    (hric₁ : ρ₁ * k₂₁ = (k₂₁ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂₁ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂₁ - M)
    (hric₂ : ρ₂ * k₂₂ = (k₂₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂₂ - M) :
    k₂₁ < k₂₂ := by
  have hineq := riccati_root_sub_ineq A F C D M I hK σHigh ρ₁ ρ₂ hk₁ hk₂.le hric₁ hric₂
  have hdom₁ := closedLoop_discount_dominance_of_pos_def A F C D M I hK hMI σHigh ρ₁ hk₁ hric₁
  have hrhs_neg : (ρ₂ - ρ₁) * k₂₁ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hρ) hk₁
  nlinarith

/-- Strict monotonicity of the optimal Gaussian policy variance `lqOptimalPolicyVar` with respect
to the discount rate `ρ₁ < ρ₂` along concave Riccati solutions when `0 < lam`, `0 < K`, `D ≠ 0`,
`σHigh ≠ 0`, and `I ^ 2 / K < M`. -/
theorem lqOptimalPolicyVar_strictMono_ρ (A F C : ℝ) {D : ℝ} (hD : D ≠ 0) (M I : ℝ) {K : ℝ}
    (hK : 0 < K) (hMI : I ^ 2 / K < M) {σHigh : ℝ} (hσ : σHigh ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {ρ₁ ρ₂ k₂₁ k₂₂ : ℝ} (hρ : ρ₁ < ρ₂) (hk₁ : k₂₁ < 0) (hk₂ : k₂₂ < 0)
    (hric₁ : ρ₁ * k₂₁ =
      (k₂₁ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂₁ +
        (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂₁ - M)
    (hric₂ : ρ₂ * k₂₂ =
      (k₂₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂₂ +
        (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂₂ - M) :
    lqOptimalPolicyVar lam K D σHigh k₂₁ < lqOptimalPolicyVar lam K D σHigh k₂₂ := by
  have hk_lt := riccati_root_strictMono_ρ A F C D M I hK hMI σHigh hρ hk₁ hk₂ hric₁ hric₂
  have hS₂ : 0 < lqConcaveCurv K D σHigh k₂₂ := lqConcaveCurv_pos hK D σHigh hk₂
  have hDσ : 0 < D ^ 2 * σHigh ^ 2 := mul_pos (sq_pos_of_ne_zero hD) (sq_pos_of_ne_zero hσ)
  rw [lqOptimalPolicyVar_def, lqOptimalPolicyVar_def]
  refine div_lt_div_of_pos_left hlam hS₂ ?_
  rw [lqConcaveCurv_def, lqConcaveCurv_def]
  nlinarith

/-- Non-vacuity witness for the literal displayed `k₂` formula on concrete admissible LQ parameters
(`A = 0, F = 0, C = 0, D = 1, M = 2, I = 1, K = 1, σHigh = 1, ρ = 2`): a negative root
`k₂ ∈ (-4, -3)` exists. -/
theorem exists_root_literal_displayed_eq18 :
    ∃ k₂ : ℝ, k₂ < 0 ∧
      k₂ = 2 * ((0 * 1 * 1 ^ 2 + 0) * k₂ - 1) ^ 2 / (2 * (1 - k₂ * 1 ^ 2 * 1 ^ 2)) +
        2 * ((0 ^ 2 * 1 ^ 2 + 2 * 0) * k₂ - 2) := by
  let g : ℝ → ℝ := fun k ↦ k - (1 / (1 - k) - 4)
  have hg_cont : ContinuousOn g (Set.Icc (-4 : ℝ) (-3 : ℝ)) := by
    have hden : Continuous (fun k : ℝ ↦ 1 - k) := continuous_const.sub continuous_id
    have hinv : ContinuousOn (fun k : ℝ ↦ (1 : ℝ) / (1 - k)) (Set.Icc (-4 : ℝ) (-3 : ℝ)) :=
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).continuousOn.div hden.continuousOn
        fun k hk ↦ by linarith [hk.2]
    exact continuous_id.continuousOn.sub
      (hinv.sub (continuous_const : Continuous fun _ : ℝ ↦ (4 : ℝ)).continuousOn)
  have hg_left : g (-4) < 0 := by norm_num [g]
  have hg_right : 0 < g (-3) := by norm_num [g]
  obtain ⟨k₂, hk₂_mem, hgk₂⟩ := intermediate_value_Icc (by norm_num : (-4 : ℝ) ≤ -3) hg_cont
    ⟨hg_left.le, hg_right.le⟩
  refine ⟨k₂, by linarith [hk₂_mem.2], ?_⟩
  have h1k : 1 - k₂ ≠ 0 := by linarith [hk₂_mem.2]
  dsimp only [g] at hgk₂
  field_simp [h1k] at hgk₂ ⊢
  linarith

/-- Concrete counterexample on admissible LQ parameters (`A = 0, F = 0, C = 0, D = 1, M = 2,
I = 1, K = 1, P = 0, Q = 0, σLow = 1 / 2, σHigh = 1, ρ = 2, lam = 1`) showing that no concave root
`k₂ < 0` of the literal displayed equation can satisfy the exploratory LQ HJB equation. -/
theorem not_hjb_of_literal_displayed_eq18 {k₂ k₁ k₀ : ℝ} (hk₂ : k₂ < 0)
    (hlit : k₂ =
      2 * ((0 * 1 * 1 ^ 2 + 0) * k₂ - 1) ^ 2 / (2 * (1 - k₂ * 1 ^ 2 * 1 ^ 2)) +
        2 * ((0 ^ 2 * 1 ^ 2 + 2 * 0) * k₂ - 2)) :
    ¬ ∀ x : ℝ,
      IsGreatest
        (hjbObjectiveIntegral Set.univ (1 / 2) 1 1 (lqDrift 0 0) (lqVol 0 1)
            (lqReward 2 1 1 0 0) (deriv (quadValue k₂ k₁ k₀) x)
            (deriv (deriv (quadValue k₂ k₁ k₀)) x) x ''
          {θ : ℝ → ℝ | IsActionDensity Set.univ θ ∧
            IntegrableOn (fun u ↦ hjbPotential (1 / 2) 1 (lqDrift 0 0) (lqVol 0 1)
              (lqReward 2 1 1 0 0) (deriv (quadValue k₂ k₁ k₀) x)
              (deriv (deriv (quadValue k₂ k₁ k₀)) x) x u * θ u) Set.univ volume ∧
            IntegrableOn (fun u ↦ θ u * Real.log (θ u)) Set.univ volume})
        (2 * quadValue k₂ k₁ k₀ x) := by
  intro hhjb
  have hroot := (forall_isGreatest_exploratory_hjb_quadValue_iff 0 0 0 1 2 1 one_pos 0 0
    (1 / 2) 1 2 one_pos hk₂ k₁ k₀).mp hhjb
  obtain ⟨_, hric, _, _⟩ := isExploratoryLQHJBRoot_iff.mp hroot
  rw [lqConcaveCurv_def] at hric
  have hdenom_gt : 1 < 1 - k₂ := by linarith
  have hdiv_pos : 0 < 1 / (1 - k₂) := div_pos one_pos (by linarith)
  have hdiv_lt : 1 / (1 - k₂) < 1 := (div_lt_one (by linarith)).mpr hdenom_gt
  have hne : 1 - k₂ ≠ 0 := by linarith
  have hlit' : k₂ = 1 / (1 - k₂) - 4 := by field_simp [hne] at hlit ⊢; linarith
  have hric' : 2 * k₂ = 1 / (1 - k₂) - 2 := by field_simp [hne] at hric ⊢; linarith
  linarith

end RiccatiAlgebraAndSensitivity

end Papers.arxiv_2506_13207
