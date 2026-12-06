module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16882.HybridForms

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Hybridized Nitsche Forms Analysis, Optimality, Stability, and Best Approximation

This module proves the Section 3.1 form estimates, variational optimality equivalence, exact
Rockafellar consistency, Galerkin orthogonality, and stability bounds (Proposition 3.1 stability
estimate) under standard Lean axioms. Existence and uniqueness (Proposition 3.1) and the
best-approximation estimate (Theorem 3.1) are proved in `HybridConvergence.lean`.

## Main declarations

* Section 3.1 form estimates & inverse bound: `formBi_monotonicity`, `abs_formBi_sub_le`,
  `formB_monotonicity`, `abs_formB_sub_le`, `abs_formC_le`, `formBi_self_lower_bound`,
  `formB_self_lower_bound`, `stressSeminormSq_le_activeEnergyNormSq`,
  `formA_monotone_on_discrete`.
* Optimality & consistency: `isMinOn_augmentedLagrangian_iff_forall_formA_eq`,
  `exact_consistency_formA`, `galerkin_orthogonality`.
* Proposition 3.1 stability estimates: `discrete_stability_estimate`,
  `discrete_stability_estimate_uniform`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 2.2--2.3 (`\label{eq:fem}`, lines 271--348):
  `isMinOn_augmentedLagrangian_iff_forall_formA_eq`.
* Section 3.1 (`\label{eq:b-coer-i}`--`\label{eq:c-cont-b}`, lines 388--436):
  `formBi_monotonicity`, `abs_formBi_sub_le`, `formB_monotonicity`, `abs_formB_sub_le`,
  `abs_formC_le`, `formBi_self_lower_bound`, `formB_self_lower_bound`,
  `stressSeminormSq_le_activeEnergyNormSq`.
* Section 3.2 (Proposition 3.1 stability, `\label{eq:galort}`, lines 441--588):
  `exact_consistency_formA`, `galerkin_orthogonality`, `discrete_stability_estimate`,
  `discrete_stability_estimate_uniform`.

## Formalization notes

In `arXiv:2501.16882v1` Section 3.2, Proposition 3.1 (lines 441--451) omits the quantitative
threshold hypothesis `C_1 < \gamma_0` (using only qualitative "\gamma_0 large enough" inside the
proof at line 466), and line 491 writes `\| DS_i(\bfv) \|^2_{H_h^{-1/2}}` with a spurious square
(corrected on line 494). The formalized stability estimates take the explicit hypothesis
`C_1 < \gamma_0` (with counterexamples at `\gamma_0 = C_1` in `ContactCounterexamples.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter MeasureTheory Metric Module Set Submodule WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

section Section3FormsAndStability

variable {V₀ : Type*} {V : Fin 2 → Type*}
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)] (μC : ∀ i, Measure (α i))

/-! ### 1. Section 3.1 — Properties of the Forms, Inverse Bound, and Optimality Equivalence -/

/-- Componentwise monotonicity of `b_i` with exact constant `1`:
`γ₀⁻¹ * ‖S_i(v) - S_i(w)‖_{H_h^{-1/2}}^2 ≤ b_i(v, v - w) - b_i(w, v - w)`. -/
theorem formBi_monotonicity (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w : ProductDisp V₀ V) :
    γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
        (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w) ≤
      formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v (v - w) -
        formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i w (v - w) := by
  have hmono := norm_lpConstraintOp_sub_sq_le_inner (mode i)
    (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v)
    (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i w)
  rw [nitscheNormalStress_sub_eq_deriv] at hmono
  have hpos : 0 ≤ γ₀⁻¹ * h i := mul_nonneg (inv_nonneg.mpr hγ.le) (hh i).le
  have hmul := mul_le_mul_of_nonneg_left hmono hpos
  rw [meshBoundaryNormSq_neg_half, formBi_def, formBi_def, nitscheStressOp_def,
    nitscheStressOp_def]
  have hlin : inner ℝ (lpConstraintOp (mode i)
        (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v) -
      lpConstraintOp (mode i) (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i w))
      (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i (v - w)) =
    inner ℝ (lpConstraintOp (mode i) (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v))
        (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i (v - w)) -
      inner ℝ (lpConstraintOp (mode i) (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i w))
        (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i (v - w)) :=
    inner_sub_left _ _ _
  rw [hlin] at hmul
  linarith

/-- Componentwise continuity of `b_i` with exact constant `1`:
`|b_i(v, r) - b_i(w, r)| ≤ γ₀⁻¹ * ‖S_i(v) - S_i(w)‖_{H_h^{-1/2}} * ‖DS_i(r)‖_{H_h^{-1/2}}`. -/
theorem abs_formBi_sub_le (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w r : ProductDisp V₀ V) :
    |formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v r -
        formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i w r| ≤
      γ₀⁻¹ *
        meshBoundaryNorm (h i) (-1 / 2)
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w) *
        meshBoundaryNorm (h i) (-1 / 2)
          (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i r) := by
  have hsub :
      formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v r -
          formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i w r =
        γ₀⁻¹ * meshBoundaryInner (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w)
          (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i r) := by
    simp only [formBi_eq_meshBoundaryInner, meshBoundaryInner_def, inner_sub_left, mul_sub]
  rw [hsub, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, abs_mul, abs_of_pos (inv_pos.mpr hγ),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (abs_meshBoundaryInner_le (hh i) _ _ _) (inv_nonneg.mpr hγ.le)

/-- Monotonicity of `b` with exact constant `1`:
`∑ i, γ₀⁻¹ * ‖S_i(v) - S_i(w)‖_{H_h^{-1/2}}^2 ≤ b(v, v - w) - b(w, v - w)`. -/
theorem formB_monotonicity (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (mode : Fin 2 → ConstraintMode) (v w : ProductDisp V₀ V) :
    ∑ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w) ≤
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v (v - w) -
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode w (v - w) := by
  rw [formB_def, formB_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    formBi_monotonicity μC σn jumpHybrid jumpBody ρ hγ hh mode i v w

/-- Continuity of `b` with exact constant `1`:
`|b(v, r) - b(w, r)| ≤ ∑ i, γ₀⁻¹ * ‖S_i(v) - S_i(w)‖_{H_h^{-1/2}} * ‖DS_i(r)‖_{H_h^{-1/2}}`. -/
theorem abs_formB_sub_le (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (mode : Fin 2 → ConstraintMode) (v w r : ProductDisp V₀ V) :
    |formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v r -
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode w r| ≤
      ∑ i : Fin 2,
        γ₀⁻¹ *
          meshBoundaryNorm (h i) (-1 / 2)
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w) *
          meshBoundaryNorm (h i) (-1 / 2)
            (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i r) := by
  rw [formB_def, formB_def, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦
      abs_formBi_sub_le μC σn jumpHybrid jumpBody ρ hγ hh mode i v w r)

/-- Continuity of `c` with exact constant `1`:
`|c(v, w)| ≤ ‖v‖_c * ‖w‖_c`. -/
theorem abs_formC_le (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (v w : ProductDisp V₀ V) :
    |formC μC σn γ₀ h v w| ≤ stressSeminorm μC σn γ₀ h v * stressSeminorm μC σn γ₀ h w :=
  cauchy_schwarz_of_symm_bilin
    (formC_add_left μC σn γ₀ h) (formC_add_right μC σn γ₀ h)
    (formC_smul_left μC σn γ₀ h) (formC_smul_right μC σn γ₀ h)
    (formC_symm μC σn γ₀ h)
    (stressSeminormSq_nonneg μC hγ.le (fun i ↦ (hh i).le) σn) v w

/-- Componentwise kick-back lower bound for `b_i(v, v)`. -/
theorem formBi_self_lower_bound (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v : ProductDisp V₀ V) :
    (1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) -
        (1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
      formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v v := by
  have hkick := half_norm_sub_sq_le_inner_lpConstraintOp (mode i)
    (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v)
    (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i 0)
  rw [nitscheNormalStress_sub_eq_deriv, sub_zero] at hkick
  have hpos : 0 ≤ γ₀⁻¹ * h i := mul_nonneg (inv_nonneg.mpr hγ.le) (hh i).le
  have hmul := mul_le_mul_of_nonneg_left hkick hpos
  rw [meshBoundaryNormSq_neg_half, meshBoundaryNormSq_neg_half, formBi_def,
    nitscheStressOp_def, nitscheStressOp_def]
  linarith

/-- Total kick-back lower bound for `b(v, v)`. -/
theorem formB_self_lower_bound (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (mode : Fin 2 → ConstraintMode) (v : ProductDisp V₀ V) :
    ∑ i : Fin 2,
        (1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) -
      ∑ i : Fin 2,
        (1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v v := by
  rw [← Finset.sum_sub_distrib, formB_def]
  exact Finset.sum_le_sum fun i _ ↦
    formBi_self_lower_bound μC σn jumpHybrid jumpBody ρ hγ hh mode i v

/-- Discrete inverse bound `‖v‖_c^2 ≤ (C_inv / α_coer) * γ₀⁻¹ * ‖v‖_a^2` on `W_h` in both
`HybridCase.case1` and `HybridCase.case2`. -/
theorem stressSeminormSq_le_activeEnergyNormSq (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i)) {γ₀ C_inv α_coer : ℝ}
    (hγ : 0 < γ₀) (hC : 0 ≤ C_inv) (hα : 0 < α_coer) {h : Fin 2 → ℝ}
    (hinv : ∀ i (w : V i), w ∈ Vh i → h i * ‖σn i w‖ ^ 2 ≤ C_inv * ‖w‖ ^ 2)
    (ha₀_nonneg : hc = .case2 → ∀ v₀ : V₀, 0 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    {v : ProductDisp V₀ V} (hv : v ∈ discreteProductSubmodule Vh₀ Vh) :
    stressSeminormSq μC σn γ₀ h v ≤
      (C_inv / α_coer) * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody v := by
  rw [stressSeminormSq_def]
  have hstep : ∀ i : Fin 2,
      γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (v.snd i)) ≤
        (C_inv / α_coer) * γ₀⁻¹ * aBody i (v.snd i) (v.snd i) := by
    intro i
    rw [meshBoundaryNormSq_neg_half]
    have h1 := hinv i (v.snd i) (hv.2 i)
    have h2 := haBody_coer i (v.snd i)
    have h3 : h i * ‖σn i (v.snd i)‖ ^ 2 ≤ (C_inv / α_coer) * aBody i (v.snd i) (v.snd i) := by
      calc
        h i * ‖σn i (v.snd i)‖ ^ 2 ≤ C_inv * ‖v.snd i‖ ^ 2 := h1
        _ = (C_inv / α_coer) * (α_coer * ‖v.snd i‖ ^ 2) := by field_simp [hα.ne']
        _ ≤ (C_inv / α_coer) * aBody i (v.snd i) (v.snd i) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hC hα.le)
    calc
      γ₀⁻¹ * (h i * ‖σn i (v.snd i)‖ ^ 2) ≤
          γ₀⁻¹ * ((C_inv / α_coer) * aBody i (v.snd i) (v.snd i)) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hγ.le)
      _ = (C_inv / α_coer) * γ₀⁻¹ * aBody i (v.snd i) (v.snd i) := by ring
  have hsum :
      ∑ i : Fin 2, γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (v.snd i)) ≤
        (C_inv / α_coer) * γ₀⁻¹ * ∑ i : Fin 2, aBody i (v.snd i) (v.snd i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hstep i
  cases hc
  · simpa [activeEnergyNormSq_def] using hsum
  · have ha0 := ha₀_nonneg rfl v.fst
    have hm : 0 ≤ (C_inv / α_coer) * γ₀⁻¹ * a₀ v.fst v.fst :=
      mul_nonneg (mul_nonneg (div_nonneg hC hα.le) (inv_nonneg.mpr hγ.le)) ha0
    rw [activeEnergyNormSq_def, activeFormA_case2, mul_add]
    linarith

/-- Discrete monotonicity of `formA` on `W_h`:
`(1 - C₁ * γ₀⁻¹) * ‖u - v‖_a^2 + ∑ i, γ₀⁻¹ * ‖S_i(u) - S_i(v)‖_{H_h^{-1/2}}^2 ≤
  A(u, u - v) - A(v, u - v)`. -/
theorem formA_monotone_on_discrete (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ}
    (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (hC₁ : C₁ ≤ γ₀)
    (ha₀_nonneg : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u)
    (haBody_nonneg : ∀ i u, 0 ≤ aBody i u u)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u v : ProductDisp V₀ V}
    (hu : u ∈ discreteProductSubmodule Vh₀ Vh) (hv : v ∈ discreteProductSubmodule Vh₀ Vh) :
    (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u - v) +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v) ≤
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u (u - v) -
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v (u - v) := by
  have huv : u - v ∈ discreteProductSubmodule Vh₀ Vh :=
    (discreteProductSubmodule Vh₀ Vh).sub_mem hu hv
  have ha_sub : activeFormA hc a₀ aBody u (u - v) - activeFormA hc a₀ aBody v (u - v) =
      activeEnergyNormSq hc a₀ aBody (u - v) := by
    rw [← activeFormA_sub_left hc a₀ aBody]; rfl
  have hc_sub : formC μC σn γ₀ h u (u - v) - formC μC σn γ₀ h v (u - v) =
      stressSeminormSq μC σn γ₀ h (u - v) := by
    rw [← formC_sub_left]; rfl
  have hb_mono := formB_monotonicity μC σn jumpHybrid jumpBody ρ hγ hh mode u v
  have hinv_uv := hinv (u - v) huv
  have hC₁_le : C₁ ≤ γ₀ := hC₁
  have hE_nn : 0 ≤ activeEnergyNormSq hc a₀ aBody (u - v) :=
    activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nonneg haBody_nonneg (u - v)
  rw [formA_def, formA_def]
  linarith

/-- Variational optimality equivalence linking the discrete minimization problem `argmin_{W_h} L_A`
and the optimality equations `A(u_h, v) = l(v) ∀ v ∈ W_h` when `a₀, aBody` are symmetric and
positive semidefinite and `A` is monotone on `W_h` (`C₁ ≤ γ₀`). -/
theorem isMinOn_augmentedLagrangian_iff_forall_formA_eq (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ}
    (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (ha₀_symm : hc = .case2 → ∀ x y : V₀, a₀ x y = a₀ y x)
    (ha₀_nonneg : hc = .case2 → ∀ x : V₀, 0 ≤ a₀ x x)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (haBody_nonneg : ∀ i x, 0 ≤ aBody i x x)
    (hC₁ : C₁ ≤ γ₀)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u_h : ProductDisp V₀ V} (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh) :
    IsMinOn (augmentedLagrangian μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h mode)
        (discreteProductSubmodule Vh₀ Vh : Set (ProductDisp V₀ V)) u_h ↔
      ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  let LA := augmentedLagrangian μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h mode
  let A := formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode
  let l := formL l₀ lBody
  constructor
  · intro hmin v hv
    let φ : ℝ → ℝ := fun t ↦ LA (u_h + t • v)
    have hderiv0 : HasDerivAt φ (A u_h v - l v) 0 := by
      simpa [φ, zero_smul, add_zero] using
        hasDerivAt_augmentedLagrangian_line μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h
          mode ha₀_symm haBody_symm u_h v 0
    have hlocalmin : IsLocalMin φ 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        have ht := hmin (Wh.add_mem hu_h (Wh.smul_mem t hv))
        simpa [φ, zero_smul, add_zero] using ht
    exact sub_eq_zero.mp (hlocalmin.hasDerivAt_eq_zero hderiv0)
  · intro hopt w hw
    let d := w - u_h
    have hd : d ∈ Wh := Wh.sub_mem hw hu_h
    let φ : ℝ → ℝ := fun t ↦ LA (u_h + t • d)
    have hderiv_all : ∀ t : ℝ, HasDerivAt φ (A (u_h + t • d) d - l d) t := fun t ↦
      hasDerivAt_augmentedLagrangian_line μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h
        mode ha₀_symm haBody_symm u_h d t
    have hnonneg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A (u_h + t • d) d - l d := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have h0 : A (u_h + (0 : ℝ) • d) d - l d = 0 := by
          simp only [zero_smul, add_zero, sub_eq_zero]
          exact hopt d hd
        exact h0.ge
      · have hutd : u_h + t • d ∈ Wh := Wh.add_mem hu_h (Wh.smul_mem t hd)
        have hmono := formA_monotone_on_discrete μC hc a₀ aBody Vh₀ Vh σn jumpHybrid jumpBody ρ
          hγ hh mode hC₁ ha₀_nonneg haBody_nonneg hinv hutd hu_h
        have hdiff : (u_h + t • d) - u_h = t • d := by abel
        rw [hdiff, formA_smul_right, formA_smul_right, hopt d hd] at hmono
        have hcoeff : 0 ≤ 1 - C₁ * γ₀⁻¹ := by
          have : C₁ * γ₀⁻¹ ≤ 1 := by
            calc
              C₁ * γ₀⁻¹ ≤ γ₀ * γ₀⁻¹ := mul_le_mul_of_nonneg_right hC₁ (inv_nonneg.mpr hγ.le)
              _ = 1 := mul_inv_cancel₀ hγ.ne'
          linarith
        have hlow_nn : 0 ≤ (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (t • d) +
            ∑ i : Fin 2,
              γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
                (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i (u_h + t • d) -
                  nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) :=
          add_nonneg
            (mul_nonneg hcoeff (activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nonneg haBody_nonneg _))
            (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _))
        have hmul : 0 ≤ t * (A (u_h + t • d) d - l d) := by linarith
        exact nonneg_of_mul_nonneg_right hmul ht_pos
    have hcont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t _ ↦ (hderiv_all t).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (A (u_h + t • d) d - l d) t :=
      fun t _ ↦ hderiv_all t
    obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ A (u_h + t • d) d - l d)
      zero_lt_one hcont hdiff
    have hc_nonneg : 0 ≤ A (u_h + c • d) d - l d := hnonneg_deriv c (Ioo_subset_Icc_self hc_mem)
    rw [sub_zero, div_one] at hc_mvt
    have hle : φ 0 ≤ φ 1 := by linarith
    simpa [φ, d] using hle

/-! ### 2. Section 3.2 — Consistency, Galerkin Orthogonality, and Stability (Proposition 3.1) -/

/-- Exact Rockafellar consistency: if `u` satisfies the exact boundary constraints
`SatisfiesLpConstraint (mode i) (σn i (u.snd i)) (ρ i) (jumpDisp ... i u)` for each `i`, then
`nitscheStressOp ... i u = σn i (u.snd i)` and `b(u, v) - c(u, v) = -∑ i, ⟪σ_n(u_i), [v_n]_i⟫_ℝ`.
Hence if `u` satisfies the weak equilibrium identity `a(u, v) - ∑ i, ⟪σ_n(u_i), [v_n]_i⟫_ℝ = l(v)`
for `v ∈ W_h`, then `A(u, v) = l(v)` for `v ∈ W_h`. -/
theorem exact_consistency_formA (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ}
    (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode) {u : ProductDisp V₀ V}
    (hconst : ∀ i : Fin 2,
      SatisfiesLpConstraint (mode i) (σn i (u.snd i)) (ρ i)
        (jumpDisp μC jumpHybrid jumpBody i u))
    (heq : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      activeFormA hc a₀ aBody u v -
        ∑ i : Fin 2, inner ℝ (σn i (u.snd i)) (jumpDisp μC jumpHybrid jumpBody i v) =
      formL l₀ lBody v) :
    (∀ i : Fin 2,
      nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u = σn i (u.snd i)) ∧
    (∀ v : ProductDisp V₀ V,
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u v - formC μC σn γ₀ h u v =
        -∑ i : Fin 2, inner ℝ (σn i (u.snd i)) (jumpDisp μC jumpHybrid jumpBody i v)) ∧
    (∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u v = formL l₀ lBody v) := by
  have hS : ∀ i : Fin 2,
      nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u = σn i (u.snd i) := by
    intro i
    have hpen : 0 < nitschePenalty γ₀ (h i) := div_pos hγ (hh i)
    rw [nitscheStressOp_def, nitscheNormalStress_def]
    exact (satisfiesLpConstraint_iff_lpConstraintOp_eq hpen (mode i)
      (σn i (u.snd i)) (ρ i) (jumpDisp μC jumpHybrid jumpBody i u)).mp (hconst i)
  have hbc : ∀ v : ProductDisp V₀ V,
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u v - formC μC σn γ₀ h u v =
        -∑ i : Fin 2, inner ℝ (σn i (u.snd i)) (jumpDisp μC jumpHybrid jumpBody i v) := by
    intro v
    rw [formB_def, formC_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [formBi_def, formCi_def, hS i, nitscheStressDeriv_def, inner_sub_right,
      real_inner_smul_right, nitschePenalty_def]
    have hhi : (h i) ≠ 0 := (hh i).ne'
    have hγi : γ₀ ≠ 0 := hγ.ne'
    field_simp [hhi, hγi]
    ring
  refine ⟨hS, hbc, fun v hv ↦ ?_⟩
  rw [formA_def, add_sub_assoc, hbc v]
  exact heq v hv

/-- Galerkin orthogonality: if `A(u, v) = l(v)` and `A(u_h, v) = l(v)` for all `v ∈ W_h`, then
`a(u - u_h, v) + b(u, v) - b(u_h, v) - c(u - u_h, v) = 0` for all `v ∈ W_h`. -/
theorem galerkin_orthogonality (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) {u u_h : ProductDisp V₀ V}
    (hu : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u v = formL l₀ lBody v)
    (huh : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v) :
    ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      activeFormA hc a₀ aBody (u - u_h) v +
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u v -
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h v -
          formC μC σn γ₀ h (u - u_h) v = 0 := by
  intro v hv
  have hdiff := sub_eq_zero.mpr ((hu v hv).trans (huh v hv).symm)
  simp only [formA_def] at hdiff
  rw [activeFormA_sub_left, formC_sub_left]
  linarith

private theorem discrete_coercive_lower_bound (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (hl₀_case1 : hc = .case1 → l₀ = 0)
    (ha₀_coer : hc = .case2 → ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {v : ProductDisp V₀ V} (hv : v ∈ discreteProductSubmodule Vh₀ Vh) :
    (1 / 2 : ℝ) * (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody v +
        (1 / 2 : ℝ) * ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) -
        ((1 / 2 : ℝ) * ((1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer)) +
          ∑ i : Fin 2,
            (1 / 2 : ℝ) * γ₀⁻¹ *
              meshBoundaryNormSq (h i) (-(1 / 2))
                (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0)) ≤
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v v - formL l₀ lBody v := by
  have h1c : 0 < 1 - C₁ * γ₀⁻¹ := by
    have hlt : C₁ * γ₀⁻¹ < 1 := by
      calc
        C₁ * γ₀⁻¹ < γ₀ * γ₀⁻¹ := mul_lt_mul_of_pos_right hC₁ (inv_pos.mpr hγ)
        _ = 1 := mul_inv_cancel₀ hγ.ne'
    linarith
  have ha₀_nn : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u := fun hcase u ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (ha₀_coer hcase u)
  have haB_nn : ∀ i u, 0 ≤ aBody i u u := fun i u ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (haBody_coer i u)
  have hE_nn := activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nn haB_nn v
  have hca : (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody v ≤
      activeEnergyNormSq hc a₀ aBody v - stressSeminormSq μC σn γ₀ h v := by
    linarith [hinv v hv]
  have hb := formB_self_lower_bound μC σn jumpHybrid jumpBody ρ hγ hh mode v
  have hl_bound :
      formL l₀ lBody v ≤
        (1 / 2 : ℝ) * (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody v +
          (1 / 2 : ℝ) * ((1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer)) := by
    have hcs := (le_abs_self (formL l₀ lBody v)).trans
      (abs_formL_le_activeDualNorm_mul_activeEnergyNorm hc a₀ aBody l₀ lBody hα hl₀_case1
        ha₀_coer haBody_coer v)
    set R := Real.sqrt (activeDualNormSq hc l₀ lBody / α_coer)
    set E := activeEnergyNorm hc a₀ aBody v
    have hR2 : R ^ 2 = activeDualNormSq hc l₀ lBody / α_coer :=
      Real.sq_sqrt (div_nonneg (activeDualNormSq_nonneg hc l₀ lBody) hα.le)
    have hE2 : E ^ 2 = activeEnergyNormSq hc a₀ aBody v :=
      activeEnergyNorm_sq hc a₀ aBody ha₀_nn haB_nn v
    have hyoung : 2 * (1 - C₁ * γ₀⁻¹) * (R * E) ≤
        (1 - C₁ * γ₀⁻¹) ^ 2 * E ^ 2 + R ^ 2 := by
      nlinarith [sq_nonneg ((1 - C₁ * γ₀⁻¹) * E - R)]
    have hdiv : R * E ≤
        (1 / 2 : ℝ) * (1 - C₁ * γ₀⁻¹) * E ^ 2 +
          (1 / 2 : ℝ) * ((1 - C₁ * γ₀⁻¹)⁻¹ * R ^ 2) := by
      have hpos2 : 0 < 2 * (1 - C₁ * γ₀⁻¹) := by positivity
      have heq : (1 / 2 : ℝ) * (1 - C₁ * γ₀⁻¹) * E ^ 2 +
            (1 / 2 : ℝ) * ((1 - C₁ * γ₀⁻¹)⁻¹ * R ^ 2) =
          ((1 - C₁ * γ₀⁻¹) ^ 2 * E ^ 2 + R ^ 2) / (2 * (1 - C₁ * γ₀⁻¹)) := by
        field_simp [h1c.ne']
      rw [heq, le_div_iff₀ hpos2]
      linarith
    rw [← hR2, ← hE2]
    exact hcs.trans hdiv
  have hsum_b :
      ∑ i : Fin 2,
          (1 / 2 : ℝ) * γ₀⁻¹ *
            meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) =
        (1 / 2 : ℝ) * ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [formA_def]
  change (1 / 2 : ℝ) * (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody v +
      (1 / 2 : ℝ) * ∑ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) -
      ((1 / 2 : ℝ) * ((1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer)) +
        ∑ i : Fin 2,
          (1 / 2 : ℝ) * γ₀⁻¹ *
            meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0)) ≤
    activeEnergyNormSq hc a₀ aBody v + formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v v -
      stressSeminormSq μC σn γ₀ h v - formL l₀ lBody v
  linarith [hca, hb, hl_bound, hsum_b]

/-- General discrete stability estimate: any solution `u_h ∈ W_h` of `A(u_h, v) = l(v)` in
either `case1` (`l₀ = 0`) or `case2` satisfies
`‖u_h‖_a^2 + ∑ i, γ₀⁻¹ * ‖S_i(u_h) - S_i(0)‖_{H_h^{-1/2}}^2 ≤
  (max (1 - C₁ * γ₀⁻¹)⁻¹ 1) * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 *
    (activeDualNormSq hc l₀ lBody + ∑ i, γ₀⁻¹ * h_i * ‖S_i(0)‖^2)`. -/
theorem discrete_stability_estimate (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (hl₀_case1 : hc = .case1 → l₀ = 0)
    (ha₀_coer : hc = .case2 → ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u_h : ProductDisp V₀ V} (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hsol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v) :
    activeEnergyNormSq hc a₀ aBody u_h +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
      max (1 - C₁ * γ₀⁻¹)⁻¹ 1 * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 *
        (activeDualNormSq hc l₀ lBody +
          ∑ i : Fin 2,
            γ₀⁻¹ * h i *
              ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2) := by
  have h1c : 0 < 1 - C₁ * γ₀⁻¹ := by
    have hlt : C₁ * γ₀⁻¹ < 1 := by
      calc
        C₁ * γ₀⁻¹ < γ₀ * γ₀⁻¹ := mul_lt_mul_of_pos_right hC₁ (inv_pos.mpr hγ)
        _ = 1 := mul_inv_cancel₀ hγ.ne'
    linarith
  have hlow := discrete_coercive_lower_bound μC hc a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC₁ hα hh mode hl₀_case1 ha₀_coer haBody_coer hinv hu_h
  have h0 : formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h u_h -
      formL l₀ lBody u_h = 0 := sub_eq_zero.mpr (hsol u_h hu_h)
  rw [h0] at hlow
  have hmin_le : min (1 - C₁ * γ₀⁻¹) 1 *
      (activeEnergyNormSq hc a₀ aBody u_h +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0)) ≤
      (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody u_h +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) := by
    have ha_nn : 0 ≤ activeEnergyNormSq hc a₀ aBody u_h :=
      activeEnergyNormSq_nonneg hc a₀ aBody
        (fun hc2 v₀ ↦ le_trans (mul_nonneg hα.le (sq_nonneg _)) (ha₀_coer hc2 v₀))
        (fun i w ↦ le_trans (mul_nonneg hα.le (sq_nonneg _)) (haBody_coer i w)) u_h
    have hb_nn : 0 ≤ ∑ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ha_nn)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hb_nn).trans_eq (one_mul _))
  have hmin_pos : 0 < min (1 - C₁ * γ₀⁻¹) 1 := lt_min h1c zero_lt_one
  have hsum0 :
      (∑ i : Fin 2,
        (1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0)) =
        (1 / 2 : ℝ) * ∑ i : Fin 2,
          γ₀⁻¹ * h i *
            ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [meshBoundaryNormSq_neg_half]; ring
  have hrhs_bound :
      (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody u_h +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
        (1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer) +
          ∑ i : Fin 2,
            γ₀⁻¹ * h i *
              ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2 := by
    linarith [hlow, hsum0]
  have hinv_min : (min (1 - C₁ * γ₀⁻¹) 1)⁻¹ = max (1 - C₁ * γ₀⁻¹)⁻¹ 1 := by
    rcases le_total (1 - C₁ * γ₀⁻¹) 1 with hle | hle
    · rw [min_eq_left hle, max_eq_left ((one_le_inv₀ h1c).mpr hle)]
    · rw [min_eq_right hle, inv_one, max_eq_right (inv_le_one_of_one_le₀ hle)]
  have hdiv :
      activeEnergyNormSq hc a₀ aBody u_h +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
        max (1 - C₁ * γ₀⁻¹)⁻¹ 1 *
          ((1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer) +
            ∑ i : Fin 2,
              γ₀⁻¹ * h i *
                ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2) := by
    rw [← hinv_min, ← div_eq_inv_mul]
    exact (le_div_iff₀' hmin_pos).mpr (hmin_le.trans hrhs_bound)
  have hinner_rhs :
      (1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer) +
          ∑ i : Fin 2,
            γ₀⁻¹ * h i *
              ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2 ≤
        max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 *
          (activeDualNormSq hc l₀ lBody +
            ∑ i : Fin 2,
              γ₀⁻¹ * h i *
                ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2) := by
    have h1 : (1 - C₁ * γ₀⁻¹)⁻¹ * (activeDualNormSq hc l₀ lBody / α_coer) =
        (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) * activeDualNormSq hc l₀ lBody := by ring
    have hsum_nn : 0 ≤ ∑ i : Fin 2,
        γ₀⁻¹ * h i *
          ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hγ.le) (hh i).le)
        (sq_nonneg _)
    rw [h1, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (activeDualNormSq_nonneg hc l₀ lBody))
      ((le_mul_of_one_le_left hsum_nn (le_max_right _ _)))
  have hmax_nn : 0 ≤ max (1 - C₁ * γ₀⁻¹)⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
  exact hdiv.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinner_rhs hmax_nn)

/-- Uniform stability bound when `0 ≤ C₁` and `2 * C₁ ≤ γ₀`: the stability constant simplifies to
`2 * max (2 * α_coer⁻¹) 1 ≤ max (4 / α_coer) 2`. -/
theorem discrete_stability_estimate_uniform (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁_nn : 0 ≤ C₁) (hC₁ : 2 * C₁ ≤ γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (hl₀_case1 : hc = .case1 → l₀ = 0)
    (ha₀_coer : hc = .case2 → ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u_h : ProductDisp V₀ V} (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hsol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v) :
    activeEnergyNormSq hc a₀ aBody u_h +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
      max (4 / α_coer) 2 *
        (activeDualNormSq hc l₀ lBody +
          ∑ i : Fin 2,
            γ₀⁻¹ * h i *
              ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2) := by
  have hC₁_lt : C₁ < γ₀ := by linarith
  have hstab := discrete_stability_estimate μC hc a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid jumpBody
    ρ hγ hC₁_lt hα hh mode hl₀_case1 ha₀_coer haBody_coer hinv hu_h hsol
  have hhalf : (1 / 2 : ℝ) ≤ 1 - C₁ * γ₀⁻¹ := by
    have : C₁ * γ₀⁻¹ ≤ 1 / 2 := by
      calc
        C₁ * γ₀⁻¹ ≤ (γ₀ / 2) * γ₀⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hγ.le)
        _ = 1 / 2 := by field_simp [hγ.ne']
    linarith
  have hle1 : 1 - C₁ * γ₀⁻¹ ≤ 1 := by
    linarith [mul_nonneg hC₁_nn (inv_nonneg.mpr hγ.le)]
  have hinv_le2 : (1 - C₁ * γ₀⁻¹)⁻¹ ≤ 2 := by
    calc
      (1 - C₁ * γ₀⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
      _ = 2 := by norm_num
  have hinv_ge1 : 1 ≤ (1 - C₁ * γ₀⁻¹)⁻¹ := (one_le_inv₀ (by linarith)).mpr hle1
  have hmax1 : max (1 - C₁ * γ₀⁻¹)⁻¹ 1 ≤ 2 := max_le hinv_le2 (by norm_num)
  have hmax2 : max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 ≤ max (2 * α_coer⁻¹) 1 := by
    refine max_le_max ?_ le_rfl
    nlinarith [inv_nonneg.mpr hα.le]
  have hprod : max (1 - C₁ * γ₀⁻¹)⁻¹ 1 * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 ≤
      max (4 / α_coer) 2 := by
    calc
      max (1 - C₁ * γ₀⁻¹)⁻¹ 1 * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 ≤
          2 * max (2 * α_coer⁻¹) 1 := by
        refine mul_le_mul hmax1 hmax2 (le_trans zero_le_one (le_max_right _ _)) (by positivity)
      _ = max (4 / α_coer) 2 := by
        rw [mul_max_of_nonneg _ _ (by norm_num)]
        ring_nf
  have hrhs_nn : 0 ≤ activeDualNormSq hc l₀ lBody +
      ∑ i : Fin 2,
        γ₀⁻¹ * h i * ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2 :=
    add_nonneg (activeDualNormSq_nonneg hc l₀ lBody)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hγ.le) (hh i).le)
        (sq_nonneg _))
  exact hstab.trans (mul_le_mul_of_nonneg_right hprod hrhs_nn)

end Section3FormsAndStability

end Papers.arxiv_2501_16882
