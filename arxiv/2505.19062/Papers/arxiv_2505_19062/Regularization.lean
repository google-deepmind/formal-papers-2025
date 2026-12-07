module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062v1, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Papers.arxiv_2505_19062.Defs

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Abstract Regularization Error Estimates and Asymptotics

This module formalizes Section 2.1 (Lemma 1, Corollary 1, and variable regularization operators
`D_ρ`) of Langer, Löscher, Steinbach, and Yang (`arXiv:2505.19062`, `LLSY2024MCRF.tex`, lines
904–1099):

* **Lemma 1** (`regularizationError_unconstrained`): unconstrained regularization error and
  stability bounds for `y_ρ = stateSolution ι_Y D hD ρ hρ yBar` in `H_Y` and the `D`-energy norm
  under three regularity levels (`ȳ ∈ H_Y`, `ȳ ∈ Y`, and `D ȳ ∈ H_Y`).
* **Corollary 1**: `H_Y`-norm bounds on `D y_ρ = ρ⁻¹ (ȳ - y_ρ)`, control cost bounds
  `‖u_ρ‖_{A⁻¹} = ‖B y_ρ‖_{A⁻¹}`, exact `ρ → 0⁺` convergence `y_ρ → ȳ` in `Y` and `B y_ρ → B ȳ`
  in `X*` when `ȳ ∈ Y`, and blowup `‖y_ρ‖_D → ∞` and `‖B y_ρ‖_{A⁻¹} → ∞` as `ρ → 0⁺` when
  `ȳ ∉ range ι_Y`, proved purely from completeness of `Y` and an exact `(ρ₁ + ρ₂) / 2` energy
  monotonicity identity under standard Lean axioms.
* **Variable regularization operator `D_ρ`**: variational formulation
  Eq. (2.8) and error estimates
  Eq. (2.9).

## Main declarations

* `Papers.arxiv_2505_19062.regularizationError_unconstrained`: Lemma 1.
* `Papers.arxiv_2505_19062.stateSolution_energyNorm_sub_sq_identity`: exact two-parameter energy
  identity underlying monotonicity and completeness-based `ρ → 0⁺` asymptotics.
* `Papers.arxiv_2505_19062.tendsto_stateSolutionAt_Y`,
  `Papers.arxiv_2505_19062.tendsto_control_stateSolutionAt`: strong convergence as `ρ → 0⁺` for
  targets in `Y`.
* `Papers.arxiv_2505_19062.tendsto_energyNorm_stateSolutionAt_atTop`,
  `Papers.arxiv_2505_19062.tendsto_dualEnergyNorm_control_atTop`: blowup as `ρ → 0⁺` for
  targets outside `range ι_Y`.
* `Papers.arxiv_2505_19062.regularizationError_variableOp`: variable-operator bounds
  Eq. (2.9).

## Source correspondence

* `LLSY2024MCRF.tex` (`arXiv:2505.19062`), Section 2.1:
  Lemma 1 (lines 904–1024),
  Corollary 1 (lines 1033–1074), and variable `D_ρ` (Eq. (2.8),
  Eq. (2.9), lines 1079–1098).

## Formalization Notes

In the proof of Lemma 1 (line 979 of `LLSY2024MCRF.tex`), the bound on
`⟨D ȳ, ȳ - y_ρ⟩` is printed with `‖ȳ‖_S` instead of `‖ȳ‖_D` (and the pairing subscript on line
977 is printed as `H_Y` instead of `Y*, Y`); by Cauchy–Schwarz for symmetric elliptic `D`,
`⟨D ȳ, ȳ - y_ρ⟩_{Y*, Y} ≤ ‖ȳ‖_D ‖y_ρ - ȳ‖_D` directly yields the claimed Lemma 1 conclusion.
-/

public section

noncomputable section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2505_19062

private lemma rpow_half_eq_sqrt (x : ℝ) :
    x ^ (1 / 2 : ℝ) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm

private lemma rpow_neg_half_eq_sqrt_inv {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = Real.sqrt x⁻¹ := by
  rw [Real.rpow_neg hx, rpow_half_eq_sqrt, Real.sqrt_inv]

section Lemma1

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Fundamental energy identity for `stateSolution` tested against `y_ρ`:
`‖ι_Y y_ρ‖² + ρ ‖y_ρ‖_D² = ⟨yBar, ι_Y y_ρ⟩_{H_Y}`. -/
theorem stateSolution_norm_sq_add_energyNorm_sq (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar)‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ^ 2 =
        ⟪yBar, ι_Y (stateSolution ι_Y D hD ρ hρ yBar)⟫_ℝ := by
  have hvf := stateSolution_vf ι_Y D hD ρ hρ yBar (stateSolution ι_Y D hD ρ hρ yBar)
  rwa [real_inner_self_eq_norm_sq, ← energyNorm_sq_of_isCoercive hD] at hvf

/-- Stability in `H_Y`: `‖ι_Y y_ρ‖_{H_Y} ≤ ‖yBar‖_{H_Y}` for `yBar ∈ H_Y`. -/
theorem norm_stateSolution_le (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar)‖ ≤ ‖yBar‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  have hid := stateSolution_norm_sq_add_energyNorm_sq ι_Y hD hρ yBar
  have hcs : ⟪yBar, ι_Y y_ρ⟫_ℝ ≤ ‖yBar‖ * ‖ι_Y y_ρ‖ := real_inner_le_norm _ _
  have hpen : 0 ≤ ρ * energyNorm D y_ρ ^ 2 := by positivity
  have hsq : ‖ι_Y y_ρ‖ ^ 2 ≤ ‖yBar‖ * ‖ι_Y y_ρ‖ := by linarith
  by_cases h0 : ‖ι_Y y_ρ‖ = 0
  · rw [h0]; exact norm_nonneg yBar
  · have hpos : 0 < ‖ι_Y y_ρ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Energy-norm stability (square-root form): `‖y_ρ‖_D ≤ √(ρ⁻¹) * ‖yBar‖_{H_Y}` for `yBar ∈ H_Y`.
-/
theorem energyNorm_stateSolution_le_sqrt (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ≤ Real.sqrt ρ⁻¹ * ‖yBar‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  have hid := stateSolution_norm_sq_add_energyNorm_sq ι_Y hD hρ yBar
  have hcs : ⟪yBar, ι_Y y_ρ⟫_ℝ ≤ ‖yBar‖ * ‖ι_Y y_ρ‖ := real_inner_le_norm _ _
  have hle : ‖ι_Y y_ρ‖ ≤ ‖yBar‖ := norm_stateSolution_le ι_Y hD hρ yBar
  have hpen : ρ * energyNorm D y_ρ ^ 2 ≤ ‖yBar‖ ^ 2 := by
    have hmul : ‖yBar‖ * ‖ι_Y y_ρ‖ ≤ ‖yBar‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg yBar)
    nlinarith [sq_nonneg ‖ι_Y y_ρ‖]
  have hsq : energyNorm D y_ρ ^ 2 ≤ (Real.sqrt ρ⁻¹ * ‖yBar‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hρ.le)]
    have hdiv : energyNorm D y_ρ ^ 2 ≤ ‖yBar‖ ^ 2 / ρ :=
      (le_div_iff₀ hρ).mpr (by linarith)
    simpa [div_eq_inv_mul] using hdiv
  nlinarith [energyNorm_nonneg D y_ρ, show 0 ≤ Real.sqrt ρ⁻¹ * ‖yBar‖ by positivity]

/-- Energy-norm stability (power form): `‖y_ρ‖_D ≤ ρ^(-1/2) * ‖yBar‖_{H_Y}` for `yBar ∈ H_Y`. -/
theorem energyNorm_stateSolution_le (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ≤ ρ ^ (-(1 / 2 : ℝ)) * ‖yBar‖ := by
  rw [rpow_neg_half_eq_sqrt_inv hρ.le]
  exact energyNorm_stateSolution_le_sqrt ι_Y hD hρ yBar

/-- Residual-energy identity for `stateSolution`:
`‖ι_Y y_ρ - yBar‖² + ρ ‖y_ρ‖_D² = ⟨yBar - ι_Y y_ρ, yBar⟩_{H_Y}`. -/
theorem stateSolution_sub_norm_sq_add_energyNorm_sq (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar) - yBar‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ^ 2 =
        ⟪yBar - ι_Y (stateSolution ι_Y D hD ρ hρ yBar), yBar⟫_ℝ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  have hvf : ⟪ι_Y y_ρ, ι_Y y_ρ⟫_ℝ + ρ * D y_ρ y_ρ = ⟪yBar, ι_Y y_ρ⟫_ℝ :=
    stateSolution_vf ι_Y D hD ρ hρ yBar y_ρ
  have hDsq : D y_ρ y_ρ = energyNorm D y_ρ ^ 2 := (energyNorm_sq_of_isCoercive hD y_ρ).symm
  have hinner : ⟪yBar - ι_Y y_ρ, ι_Y y_ρ⟫_ℝ =
      ⟪yBar - ι_Y y_ρ, yBar⟫_ℝ - ⟪yBar - ι_Y y_ρ, yBar - ι_Y y_ρ⟫_ℝ := by
    rw [inner_sub_right]
    ring
  have hsub : ⟪yBar - ι_Y y_ρ, ι_Y y_ρ⟫_ℝ = ⟪yBar, ι_Y y_ρ⟫_ℝ - ⟪ι_Y y_ρ, ι_Y y_ρ⟫_ℝ :=
    inner_sub_left _ _ _
  have hnorm : ⟪yBar - ι_Y y_ρ, yBar - ι_Y y_ρ⟫_ℝ = ‖ι_Y y_ρ - yBar‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev]
  rw [hDsq] at hvf
  linarith

/-- Regularization residual bound in `H_Y`: `‖ι_Y y_ρ - yBar‖_{H_Y} ≤ ‖yBar‖_{H_Y}`. -/
theorem norm_stateSolution_sub_le (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar) - yBar‖ ≤ ‖yBar‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  have hid := stateSolution_sub_norm_sq_add_energyNorm_sq ι_Y hD hρ yBar
  have hcs : ⟪yBar - ι_Y y_ρ, yBar⟫_ℝ ≤ ‖ι_Y y_ρ - yBar‖ * ‖yBar‖ := by
    simpa only [norm_sub_rev] using real_inner_le_norm (yBar - ι_Y y_ρ) yBar
  have hpen : 0 ≤ ρ * energyNorm D y_ρ ^ 2 := by positivity
  have hsq : ‖ι_Y y_ρ - yBar‖ ^ 2 ≤ ‖ι_Y y_ρ - yBar‖ * ‖yBar‖ := by linarith
  by_cases h0 : ‖ι_Y y_ρ - yBar‖ = 0
  · rw [h0]; exact norm_nonneg yBar
  · have hpos : 0 < ‖ι_Y y_ρ - yBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Error identity for a target `yBar = ι_Y yBar₀` in `Y`:
`‖ι_Y y_ρ - ι_Y yBar₀‖² + ρ ‖y_ρ - yBar₀‖_D² = ρ ⟨D yBar₀, yBar₀ - y_ρ⟩`. -/
theorem stateSolution_sub_energy_identity (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ^ 2 +
      ρ * energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀) - yBar₀) ^ 2 =
        ρ * D yBar₀ (yBar₀ - stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hvf : ⟪ι_Y y_ρ, ι_Y (yBar₀ - y_ρ)⟫_ℝ + ρ * D y_ρ (yBar₀ - y_ρ) =
      ⟪ι_Y yBar₀, ι_Y (yBar₀ - y_ρ)⟫_ℝ :=
    stateSolution_vf ι_Y D hD ρ hρ (ι_Y yBar₀) (yBar₀ - y_ρ)
  have hnorm : ⟪ι_Y yBar₀, ι_Y (yBar₀ - y_ρ)⟫_ℝ - ⟪ι_Y y_ρ, ι_Y (yBar₀ - y_ρ)⟫_ℝ =
      ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 := by
    rw [← inner_sub_left, map_sub, real_inner_self_eq_norm_sq, norm_sub_rev]
  have hDsub : D y_ρ (yBar₀ - y_ρ) = D yBar₀ (yBar₀ - y_ρ) - D (yBar₀ - y_ρ) (yBar₀ - y_ρ) := by
    simp only [map_sub, sub_apply]
    ring
  have hDsq : D (yBar₀ - y_ρ) (yBar₀ - y_ρ) = energyNorm D (y_ρ - yBar₀) ^ 2 := by
    rw [energyNorm_sq_of_isCoercive hD, ← neg_sub yBar₀ y_ρ, map_neg, map_neg, neg_apply, neg_neg]
  rw [hDsub, hDsq] at hvf
  linarith

/-- Energy-norm error bound for `yBar = ι_Y yBar₀`: `‖y_ρ - yBar₀‖_D ≤ ‖yBar₀‖_D`. -/
theorem energyNorm_stateSolution_sub_le (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀) - yBar₀) ≤ energyNorm D yBar₀ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hid := stateSolution_sub_energy_identity ι_Y hD hρ yBar₀
  have hcs : D yBar₀ (yBar₀ - y_ρ) ≤ energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀) := by
    simpa only [energyNorm_sub_comm D yBar₀ y_ρ] using
      apply_le_energyNorm_mul hDsym hD.apply_self_nonneg yBar₀ (yBar₀ - y_ρ)
  have hle : ρ * energyNorm D (y_ρ - yBar₀) ^ 2 ≤
      ρ * (energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀)) := by
    nlinarith [sq_nonneg ‖ι_Y y_ρ - ι_Y yBar₀‖]
  have hsq : energyNorm D (y_ρ - yBar₀) ^ 2 ≤
      energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀) :=
    le_of_mul_le_mul_left hle hρ
  by_cases h0 : energyNorm D (y_ρ - yBar₀) = 0
  · rw [h0]; exact energyNorm_nonneg D yBar₀
  · have hpos : 0 < energyNorm D (y_ρ - yBar₀) :=
      lt_of_le_of_ne (energyNorm_nonneg _ _) (Ne.symm h0)
    nlinarith

/-- Regularization error in `H_Y` for `yBar = ι_Y yBar₀` (square-root form):
`‖ι_Y y_ρ - ι_Y yBar₀‖_{H_Y} ≤ √ρ * ‖yBar₀‖_D`. -/
theorem norm_stateSolution_sub_le_sqrt_mul_energyNorm (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
      Real.sqrt ρ * energyNorm D yBar₀ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hid := stateSolution_sub_energy_identity ι_Y hD hρ yBar₀
  have hcs : D yBar₀ (yBar₀ - y_ρ) ≤ energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀) := by
    simpa only [energyNorm_sub_comm D yBar₀ y_ρ] using
      apply_le_energyNorm_mul hDsym hD.apply_self_nonneg yBar₀ (yBar₀ - y_ρ)
  have hsub := energyNorm_stateSolution_sub_le ι_Y hD hDsym hρ yBar₀
  have hmul : energyNorm D yBar₀ * energyNorm D (y_ρ - yBar₀) ≤ energyNorm D yBar₀ ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hsub (energyNorm_nonneg D yBar₀)
  have hsq : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 ≤ (Real.sqrt ρ * energyNorm D yBar₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ.le]
    nlinarith [sq_nonneg (energyNorm D (y_ρ - yBar₀))]
  nlinarith [norm_nonneg (ι_Y y_ρ - ι_Y yBar₀),
    mul_nonneg (Real.sqrt_nonneg ρ) (energyNorm_nonneg D yBar₀)]

/-- Regularization error in `H_Y` for `yBar = ι_Y yBar₀` (power form):
`‖ι_Y y_ρ - ι_Y yBar₀‖_{H_Y} ≤ ρ^(1/2) * ‖yBar₀‖_D`. -/
theorem norm_stateSolution_sub_le_rpow_mul_energyNorm (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
      ρ ^ (1 / 2 : ℝ) * energyNorm D yBar₀ := by
  rw [rpow_half_eq_sqrt]
  exact norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD hDsym hρ yBar₀

/-- Energy-norm stability for `yBar = ι_Y yBar₀`: `‖y_ρ‖_D ≤ ‖yBar₀‖_D`. -/
theorem energyNorm_stateSolution_le_target (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) ≤ energyNorm D yBar₀ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hvf : ⟪ι_Y y_ρ, ι_Y (yBar₀ - y_ρ)⟫_ℝ + ρ * D y_ρ (yBar₀ - y_ρ) =
      ⟪ι_Y yBar₀, ι_Y (yBar₀ - y_ρ)⟫_ℝ :=
    stateSolution_vf ι_Y D hD ρ hρ (ι_Y yBar₀) (yBar₀ - y_ρ)
  have hnorm : ⟪ι_Y yBar₀, ι_Y (yBar₀ - y_ρ)⟫_ℝ - ⟪ι_Y y_ρ, ι_Y (yBar₀ - y_ρ)⟫_ℝ =
      ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 := by
    rw [← inner_sub_left, map_sub, real_inner_self_eq_norm_sq, norm_sub_rev]
  have hDsub : D y_ρ (yBar₀ - y_ρ) = D y_ρ yBar₀ - energyNorm D y_ρ ^ 2 := by
    rw [map_sub, energyNorm_sq_of_isCoercive hD]
  have hid : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 + ρ * energyNorm D y_ρ ^ 2 = ρ * D y_ρ yBar₀ := by
    rw [hDsub] at hvf
    linarith
  have hcs : D y_ρ yBar₀ ≤ energyNorm D y_ρ * energyNorm D yBar₀ :=
    apply_le_energyNorm_mul hDsym hD.apply_self_nonneg y_ρ yBar₀
  have hle : ρ * energyNorm D y_ρ ^ 2 ≤ ρ * (energyNorm D y_ρ * energyNorm D yBar₀) := by
    nlinarith [sq_nonneg ‖ι_Y y_ρ - ι_Y yBar₀‖]
  have hsq : energyNorm D y_ρ ^ 2 ≤ energyNorm D y_ρ * energyNorm D yBar₀ :=
    le_of_mul_le_mul_left hle hρ
  by_cases h0 : energyNorm D y_ρ = 0
  · rw [h0]; exact energyNorm_nonneg D yBar₀
  · have hpos : 0 < energyNorm D y_ρ := lt_of_le_of_ne (energyNorm_nonneg _ _) (Ne.symm h0)
    nlinarith

/-- High-regularity `H_Y` error bound: if `D yBar₀ = ι_Y.gelfandDual wBar`, then
`‖ι_Y y_ρ - ι_Y yBar₀‖_{H_Y} ≤ ρ * ‖wBar‖_{H_Y}`. -/
theorem norm_stateSolution_sub_le_mul_norm_of_gelfandDual (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ)
    {yBar₀ : Y} {wBar : H_Y} (hw : D yBar₀ = ι_Y.gelfandDual wBar) :
    ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤ ρ * ‖wBar‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hid := stateSolution_sub_energy_identity ι_Y hD hρ yBar₀
  have hdual : D yBar₀ (yBar₀ - y_ρ) = ⟪wBar, ι_Y (yBar₀ - y_ρ)⟫_ℝ := by
    rw [hw, ContinuousLinearMap.gelfandDual_apply]
  have hcs : ⟪wBar, ι_Y (yBar₀ - y_ρ)⟫_ℝ ≤ ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ := by
    simpa only [map_sub, norm_sub_rev] using real_inner_le_norm wBar (ι_Y (yBar₀ - y_ρ))
  have hpen : 0 ≤ ρ * energyNorm D (y_ρ - yBar₀) ^ 2 := by positivity
  have hsq : ‖ι_Y y_ρ - ι_Y yBar₀‖ ^ 2 ≤ ρ * ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ := by
    nlinarith
  by_cases h0 : ‖ι_Y y_ρ - ι_Y yBar₀‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖ι_Y y_ρ - ι_Y yBar₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- High-regularity energy error bound (square-root form): if `D yBar₀ = ι_Y.gelfandDual wBar`,
then `‖y_ρ - yBar₀‖_D ≤ √ρ * ‖wBar‖_{H_Y}`. -/
theorem energyNorm_stateSolution_sub_le_sqrt_mul_norm_of_gelfandDual (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ)
    {yBar₀ : Y} {wBar : H_Y} (hw : D yBar₀ = ι_Y.gelfandDual wBar) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀) - yBar₀) ≤
      Real.sqrt ρ * ‖wBar‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  have hid := stateSolution_sub_energy_identity ι_Y hD hρ yBar₀
  have hdual : D yBar₀ (yBar₀ - y_ρ) = ⟪wBar, ι_Y (yBar₀ - y_ρ)⟫_ℝ := by
    rw [hw, ContinuousLinearMap.gelfandDual_apply]
  have hcs : ⟪wBar, ι_Y (yBar₀ - y_ρ)⟫_ℝ ≤ ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ := by
    simpa only [map_sub, norm_sub_rev] using real_inner_le_norm wBar (ι_Y (yBar₀ - y_ρ))
  have hle := norm_stateSolution_sub_le_mul_norm_of_gelfandDual ι_Y hD hρ hw
  have hmul : ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ ρ * ‖wBar‖ ^ 2 := by
    calc
      ‖wBar‖ * ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ ‖wBar‖ * (ρ * ‖wBar‖) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg wBar)
      _ = ρ * ‖wBar‖ ^ 2 := by ring
  have hpen : ρ * energyNorm D (y_ρ - yBar₀) ^ 2 ≤ ρ * (ρ * ‖wBar‖ ^ 2) := by
    nlinarith [sq_nonneg ‖ι_Y y_ρ - ι_Y yBar₀‖]
  have hsq : energyNorm D (y_ρ - yBar₀) ^ 2 ≤ (Real.sqrt ρ * ‖wBar‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ.le]
    exact le_of_mul_le_mul_left hpen hρ
  nlinarith [energyNorm_nonneg D (y_ρ - yBar₀), show 0 ≤ Real.sqrt ρ * ‖wBar‖ by positivity]

/-- High-regularity energy error bound (power form): if `D yBar₀ = ι_Y.gelfandDual wBar`, then
`‖y_ρ - yBar₀‖_D ≤ ρ^(1/2) * ‖wBar‖_{H_Y}`. -/
theorem energyNorm_stateSolution_sub_le_rpow_mul_norm_of_gelfandDual (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ)
    {yBar₀ : Y} {wBar : H_Y} (hw : D yBar₀ = ι_Y.gelfandDual wBar) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀) - yBar₀) ≤
      ρ ^ (1 / 2 : ℝ) * ‖wBar‖ := by
  rw [rpow_half_eq_sqrt]
  exact energyNorm_stateSolution_sub_le_sqrt_mul_norm_of_gelfandDual ι_Y hD hρ hw

/-- Combined unconstrained regularization error and stability bounds for `stateSolution` across
targets in `H_Y`, targets in `Y`, and regular targets with `D ȳ ∈ H_Y`. -/
theorem regularizationError_unconstrained (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ yBar : H_Y,
      ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar)‖ ≤ ‖yBar‖ ∧
      energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ≤ ρ ^ (-(1 / 2 : ℝ)) * ‖yBar‖ ∧
      ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar) - yBar‖ ≤ ‖yBar‖) ∧
    (∀ yBar₀ : Y,
      energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀) - yBar₀) ≤ energyNorm D yBar₀ ∧
      ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
        ρ ^ (1 / 2 : ℝ) * energyNorm D yBar₀ ∧
      energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) ≤ energyNorm D yBar₀) ∧
    (∀ (yBar₀ : Y) (wBar : H_Y), D yBar₀ = ι_Y.gelfandDual wBar →
      ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤ ρ * ‖wBar‖ ∧
      energyNorm D (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀) - yBar₀) ≤
        ρ ^ (1 / 2 : ℝ) * ‖wBar‖) :=
  ⟨fun yBar ↦ ⟨norm_stateSolution_le ι_Y hD hρ yBar,
      energyNorm_stateSolution_le ι_Y hD hρ yBar,
      norm_stateSolution_sub_le ι_Y hD hρ yBar⟩,
    fun yBar₀ ↦ ⟨energyNorm_stateSolution_sub_le ι_Y hD hDsym hρ yBar₀,
      norm_stateSolution_sub_le_rpow_mul_energyNorm ι_Y hD hDsym hρ yBar₀,
      energyNorm_stateSolution_le_target ι_Y hD hDsym hρ yBar₀⟩,
    fun _ _ hw ↦ ⟨norm_stateSolution_sub_le_mul_norm_of_gelfandDual ι_Y hD hρ hw,
      energyNorm_stateSolution_sub_le_rpow_mul_norm_of_gelfandDual ι_Y hD hρ hw⟩⟩

end Lemma1

section Corollary1

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- When `ι_Y` has dense range, any `H_Y`-representative `z` of `D y_ρ` equals the scaled residual
`ρ⁻¹ • (yBar - ι_Y y_ρ)`. -/
theorem eq_inv_smul_sub_of_gelfandDual_stateSolution {ι_Y : Y →L[ℝ] H_Y}
    (hι_dense : DenseRange ι_Y) {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D)
    {ρ : ℝ} (hρ : 0 < ρ) {yBar z : H_Y}
    (hz : D (stateSolution ι_Y D hD ρ hρ yBar) = ι_Y.gelfandDual z) :
    z = ρ⁻¹ • (yBar - ι_Y (stateSolution ι_Y D hD ρ hρ yBar)) := by
  apply ι_Y.gelfandDual_injective hι_dense
  rw [← hz, operator_stateSolution_eq_gelfandDual]

/-- Scaled residual bound in `H_Y` for `yBar ∈ H_Y`:
`‖ρ⁻¹ • (yBar - ι_Y y_ρ)‖_{H_Y} ≤ ρ⁻¹ * ‖yBar‖_{H_Y}`. -/
theorem norm_inv_smul_sub_stateSolution_le_HY (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    ‖ρ⁻¹ • (yBar - ι_Y (stateSolution ι_Y D hD ρ hρ yBar))‖ ≤ ρ⁻¹ * ‖yBar‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (norm_stateSolution_sub_le ι_Y hD hρ yBar)
    (inv_nonneg.mpr hρ.le)

/-- Scaled residual bound in `H_Y` for `yBar = ι_Y yBar₀`:
`‖ρ⁻¹ • (ι_Y yBar₀ - ι_Y y_ρ)‖_{H_Y} ≤ ρ^(-1/2) * ‖yBar₀‖_D`. -/
theorem norm_inv_smul_sub_stateSolution_le_Y (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    ‖ρ⁻¹ • (ι_Y yBar₀ - ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)))‖ ≤
      ρ ^ (-(1 / 2 : ℝ)) * energyNorm D yBar₀ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), norm_sub_rev]
  have h1 := norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD hDsym hρ yBar₀
  have hmul : ρ⁻¹ * ‖ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
      ρ⁻¹ * (Real.sqrt ρ * energyNorm D yBar₀) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  have hcoef : ρ⁻¹ * Real.sqrt ρ = ρ ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_neg_half_eq_sqrt_inv hρ.le, Real.sqrt_inv]
    have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
    have hpos : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
    field_simp [hρ.ne', hpos]
    linarith
  rw [← mul_assoc, hcoef] at hmul
  exact hmul

/-- Scaled residual bound in `H_Y` when `D yBar₀ = ι_Y.gelfandDual wBar`:
`‖ρ⁻¹ • (ι_Y yBar₀ - ι_Y y_ρ)‖_{H_Y} ≤ ‖wBar‖_{H_Y}`. -/
theorem norm_inv_smul_sub_stateSolution_le_of_gelfandDual (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ)
    {yBar₀ : Y} {wBar : H_Y} (hw : D yBar₀ = ι_Y.gelfandDual wBar) :
    ‖ρ⁻¹ • (ι_Y yBar₀ - ι_Y (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)))‖ ≤ ‖wBar‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), norm_sub_rev]
  have h1 := norm_stateSolution_sub_le_mul_norm_of_gelfandDual ι_Y hD hρ hw
  have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  simpa [inv_mul_cancel_left₀ hρ.ne'] using hmul

/-- Control cost bound for `yBar ∈ H_Y` under `c₁^D ‖y‖_S ≤ ‖y‖_D`:
`‖B y_ρ‖_{A⁻¹} ≤ (c₁^D)⁻¹ * ρ^(-1/2) * ‖yBar‖_{H_Y}`. -/
theorem dualEnergyNorm_control_le_HY {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (ι_Y : Y →L[ℝ] H_Y)
    {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A) (B : Y →L[ℝ] StrongDual ℝ X)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) {c₁D : ℝ} (hc₁D : 0 < c₁D)
    (hD_lower : ∀ y : Y, c₁D * energyNorm (reducedOperator A hA B) y ≤ energyNorm D y)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) :
    dualEnergyNorm A hA (B (stateSolution ι_Y D hD ρ hρ yBar)) ≤
      c₁D⁻¹ * (ρ ^ (-(1 / 2 : ℝ)) * ‖yBar‖) := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  rw [← energyNorm_reducedOperator_eq_dualEnergyNorm]
  have h1 : energyNorm (reducedOperator A hA B) y_ρ ≤ c₁D⁻¹ * energyNorm D y_ρ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₁D]
    exact hD_lower y_ρ
  exact h1.trans (mul_le_mul_of_nonneg_left (energyNorm_stateSolution_le ι_Y hD hρ yBar)
    (inv_nonneg.mpr hc₁D.le))

/-- Uniform control cost bound for `yBar = ι_Y yBar₀`:
`‖B y_ρ‖_{A⁻¹} ≤ (c₁^D)⁻¹ * ‖yBar₀‖_D` for every `ρ > 0`. -/
theorem dualEnergyNorm_control_le_Y {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (ι_Y : Y →L[ℝ] H_Y)
    {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A) (B : Y →L[ℝ] StrongDual ℝ X)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {c₁D : ℝ} (hc₁D : 0 < c₁D)
    (hD_lower : ∀ y : Y, c₁D * energyNorm (reducedOperator A hA B) y ≤ energyNorm D y)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : Y) :
    dualEnergyNorm A hA (B (stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀))) ≤
      c₁D⁻¹ * energyNorm D yBar₀ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  rw [← energyNorm_reducedOperator_eq_dualEnergyNorm]
  have h1 : energyNorm (reducedOperator A hA B) y_ρ ≤ c₁D⁻¹ * energyNorm D y_ρ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc₁D]
    exact hD_lower y_ρ
  exact h1.trans (mul_le_mul_of_nonneg_left
    (energyNorm_stateSolution_le_target ι_Y hD hDsym hρ yBar₀) (inv_nonneg.mpr hc₁D.le))

/-- Exact two-parameter energy monotonicity identity for symmetric coercive `D`:
`‖ι_Y (y_{ρ₁} - y_{ρ₂})‖² + ((ρ₁ + ρ₂) / 2) ‖y_{ρ₁} - y_{ρ₂}‖_D² =`
`((ρ₂ - ρ₁) / 2) (‖y_{ρ₁}‖_D² - ‖y_{ρ₂}‖_D²)`. -/
theorem stateSolution_energyNorm_sub_sq_identity (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D hD ρ₁ hρ₁ yBar - stateSolution ι_Y D hD ρ₂ hρ₂ yBar)‖ ^ 2 +
      ((ρ₁ + ρ₂) / 2) *
        energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar -
          stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 =
      ((ρ₂ - ρ₁) / 2) *
        (energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar) ^ 2 -
          energyNorm D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2) := by
  set y₁ := stateSolution ι_Y D hD ρ₁ hρ₁ yBar
  set y₂ := stateSolution ι_Y D hD ρ₂ hρ₂ yBar
  have h1 : ⟪ι_Y y₁, ι_Y (y₁ - y₂)⟫_ℝ + ρ₁ * D y₁ (y₁ - y₂) = ⟪yBar, ι_Y (y₁ - y₂)⟫_ℝ :=
    stateSolution_vf ι_Y D hD ρ₁ hρ₁ yBar (y₁ - y₂)
  have h2 : ⟪ι_Y y₂, ι_Y (y₁ - y₂)⟫_ℝ + ρ₂ * D y₂ (y₁ - y₂) = ⟪yBar, ι_Y (y₁ - y₂)⟫_ℝ :=
    stateSolution_vf ι_Y D hD ρ₂ hρ₂ yBar (y₁ - y₂)
  have hinner : ⟪ι_Y y₁, ι_Y (y₁ - y₂)⟫_ℝ - ⟪ι_Y y₂, ι_Y (y₁ - y₂)⟫_ℝ =
      ‖ι_Y (y₁ - y₂)‖ ^ 2 := by
    rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
  have hdiff : ‖ι_Y (y₁ - y₂)‖ ^ 2 + ρ₁ * D y₁ (y₁ - y₂) - ρ₂ * D y₂ (y₁ - y₂) = 0 := by
    linarith
  have hDsub : D (y₁ - y₂) (y₁ - y₂) = D y₁ y₁ - 2 * D y₁ y₂ + D y₂ y₂ := by
    have hsym := hDsym y₂ y₁
    simp only [map_sub, sub_apply, hsym]
    ring
  have hD1 : D y₁ (y₁ - y₂) = D y₁ y₁ - D y₁ y₂ := by simp
  have hD2 : D y₂ (y₁ - y₂) = D y₁ y₂ - D y₂ y₂ := by
    simp only [map_sub, hDsym y₂ y₁]
  rw [energyNorm_sq_of_isCoercive hD, energyNorm_sq_of_isCoercive hD,
    energyNorm_sq_of_isCoercive hD, hDsub]
  rw [hD1, hD2] at hdiff
  linear_combination hdiff

/-- Monotonicity of `ρ ↦ ‖y_ρ‖_D`: for `0 < ρ₁ ≤ ρ₂`, `‖y_{ρ₂}‖_D ≤ ‖y_{ρ₁}‖_D`. -/
theorem energyNorm_stateSolution_antitone (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hle : ρ₁ ≤ ρ₂) (yBar : H_Y) :
    energyNorm D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ≤
      energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hid := stateSolution_energyNorm_sub_sq_identity ι_Y hD hDsym hρ₁ hρ₂ yBar
    have hlhs : 0 ≤ ‖ι_Y (stateSolution ι_Y D hD ρ₁ hρ₁ yBar -
        stateSolution ι_Y D hD ρ₂ hρ₂ yBar)‖ ^ 2 +
        ((ρ₁ + ρ₂) / 2) * energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar -
          stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 := by positivity
    have hpos : 0 < (ρ₂ - ρ₁) / 2 := by linarith
    have hsq : energyNorm D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 ≤
        energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar) ^ 2 := by
      nlinarith
    nlinarith [energyNorm_nonneg D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar),
      energyNorm_nonneg D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar)]

/-- Cauchy energy difference bound: for `0 < ρ₁ ≤ ρ₂`,
`‖y_{ρ₁} - y_{ρ₂}‖_D² ≤ ‖y_{ρ₁}‖_D² - ‖y_{ρ₂}‖_D²`. -/
theorem energyNorm_stateSolution_sub_sq_le (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hle : ρ₁ ≤ ρ₂) (yBar : H_Y) :
    energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar -
        stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 ≤
      energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar) ^ 2 -
        energyNorm D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 := by
  have hid := stateSolution_energyNorm_sub_sq_identity ι_Y hD hDsym hρ₁ hρ₂ yBar
  have hmono := energyNorm_stateSolution_antitone ι_Y hD hDsym hρ₁ hρ₂ hle yBar
  have hdiff_nn : 0 ≤ energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar) ^ 2 -
      energyNorm D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 := by
    nlinarith [energyNorm_nonneg D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar),
      energyNorm_nonneg D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar)]
  have hsum_pos : 0 < (ρ₁ + ρ₂) / 2 := by linarith
  have hstep : ((ρ₁ + ρ₂) / 2) *
      energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar -
        stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2 ≤
      ((ρ₁ + ρ₂) / 2) *
        (energyNorm D (stateSolution ι_Y D hD ρ₁ hρ₁ yBar) ^ 2 -
          energyNorm D (stateSolution ι_Y D hD ρ₂ hρ₂ yBar) ^ 2) := by
    have hnorm_nn : 0 ≤ ‖ι_Y (stateSolution ι_Y D hD ρ₁ hρ₁ yBar -
        stateSolution ι_Y D hD ρ₂ hρ₂ yBar)‖ ^ 2 := sq_nonneg _
    have hcoeff : (ρ₂ - ρ₁) / 2 ≤ (ρ₁ + ρ₂) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hdiff_nn
    linarith
  exact le_of_mul_le_mul_left hstep hsum_pos

/-- Regularization family `ρ ↦ y_ρ` extended by `0` on `ρ ≤ 0` so `Filter.Tendsto ... (𝓝[>] 0)`
statements operate directly on `ℝ`. -/
def stateSolutionAt (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (yBar : H_Y) (ρ : ℝ) : Y :=
  if hρ : 0 < ρ then stateSolution ι_Y D hD ρ hρ yBar else 0

/-- Definitional unfolding of `stateSolutionAt`. -/
theorem stateSolutionAt_def (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (yBar : H_Y) (ρ : ℝ) :
    stateSolutionAt ι_Y D hD yBar ρ =
      if hρ : 0 < ρ then stateSolution ι_Y D hD ρ hρ yBar else 0 := by
  rfl

/-- Evaluation of `stateSolutionAt` on positive `ρ > 0`. -/
@[simp]
theorem stateSolutionAt_of_pos (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (yBar : H_Y) {ρ : ℝ} (hρ : 0 < ρ) :
    stateSolutionAt ι_Y D hD yBar ρ = stateSolution ι_Y D hD ρ hρ yBar := by
  rw [stateSolutionAt_def]
  split_ifs
  rfl

/-- Completeness criterion for `ρ → 0⁺`: if `‖y_ρ‖_D` stays uniformly bounded for `ρ > 0`, then
`y_ρ` converges strongly in `Y` as `ρ → 0⁺` to a limit `y_∞` satisfying
`⟨ι_Y y_∞ - yBar, ι_Y v⟩_{H_Y} = 0` for all `v ∈ Y`. -/
theorem exists_tendsto_stateSolutionAt_of_bddAbove (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (yBar : H_Y) {M : ℝ}
    (hbdd : ∀ (ρ : ℝ) (hρ : 0 < ρ), energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ≤ M) :
    ∃ y_inf : Y,
      Filter.Tendsto (stateSolutionAt ι_Y D hD yBar) (𝓝[>] 0) (𝓝 y_inf) ∧
      ∀ v : Y, ⟪ι_Y y_inf - yBar, ι_Y v⟫_ℝ = 0 := by
  have ⟨c₁, hc₁, hcoer⟩ := hD
  have hcoer' : ∀ v : Y, c₁ * ‖v‖ ^ 2 ≤ energyNorm D v ^ 2 := fun v ↦ by
    rw [energyNorm_sq_of_isCoercive hD]
    simpa [sq, mul_assoc] using hcoer v
  let Sset : Set ℝ := { r : ℝ | ∃ (ρ : ℝ) (hρ : 0 < ρ),
    r = energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ^ 2 }
  have hSne : Sset.Nonempty := ⟨_, 1, one_pos, rfl⟩
  have hSbdd : BddAbove Sset := by
    refine ⟨max M 0 ^ 2, ?_⟩
    rintro r ⟨ρ, hρ, rfl⟩
    have h1 : energyNorm D (stateSolution ι_Y D hD ρ hρ yBar) ≤ max M 0 :=
      (hbdd ρ hρ).trans (le_max_left M 0)
    exact pow_le_pow_left₀ (energyNorm_nonneg _ _) h1 2
  set L := sSup Sset
  have hCauchy : Cauchy (Filter.map (stateSolutionAt ι_Y D hD yBar) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hδpos : 0 < c₁ * ε ^ 2 := by positivity
    obtain ⟨r₀, ⟨ρ₀, hρ₀, rfl⟩, hr₀⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self L hδpos)
    refine ⟨stateSolutionAt ι_Y D hD yBar '' Set.Ioo 0 ρ₀,
      Filter.image_mem_map (Ioo_mem_nhdsGT hρ₀), ?_⟩
    rintro _ ⟨ρ₁, hρ₁, rfl⟩ _ ⟨ρ₂, hρ₂, rfl⟩
    rw [stateSolutionAt_of_pos _ _ _ _ hρ₁.1, stateSolutionAt_of_pos _ _ _ _ hρ₂.1, dist_eq_norm]
    have hbound : ∀ {a b : ℝ} (ha : a ∈ Set.Ioo 0 ρ₀) (hb : b ∈ Set.Ioo 0 ρ₀), a ≤ b →
        ‖stateSolution ι_Y D hD a ha.1 yBar - stateSolution ι_Y D hD b hb.1 yBar‖ < ε := by
      intro a b ha hb hab
      have hsub := energyNorm_stateSolution_sub_sq_le ι_Y hD hDsym ha.1 hb.1 hab yBar
      have ha_le : energyNorm D (stateSolution ι_Y D hD a ha.1 yBar) ^ 2 ≤ L :=
        le_csSup hSbdd ⟨a, ha.1, rfl⟩
      have hb_ge : energyNorm D (stateSolution ι_Y D hD ρ₀ hρ₀ yBar) ^ 2 ≤
          energyNorm D (stateSolution ι_Y D hD b hb.1 yBar) ^ 2 := by
        have hmono := energyNorm_stateSolution_antitone ι_Y hD hDsym hb.1 hρ₀ hb.2.le yBar
        exact pow_le_pow_left₀ (energyNorm_nonneg _ _) hmono 2
      have hlt : c₁ * ‖stateSolution ι_Y D hD a ha.1 yBar -
          stateSolution ι_Y D hD b hb.1 yBar‖ ^ 2 < c₁ * ε ^ 2 := by
        calc
          c₁ * ‖stateSolution ι_Y D hD a ha.1 yBar - stateSolution ι_Y D hD b hb.1 yBar‖ ^ 2 ≤
              energyNorm D (stateSolution ι_Y D hD a ha.1 yBar -
                stateSolution ι_Y D hD b hb.1 yBar) ^ 2 := hcoer' _
          _ ≤ energyNorm D (stateSolution ι_Y D hD a ha.1 yBar) ^ 2 -
                energyNorm D (stateSolution ι_Y D hD b hb.1 yBar) ^ 2 := hsub
          _ < c₁ * ε ^ 2 := by linarith
      have hsq : ‖stateSolution ι_Y D hD a ha.1 yBar -
          stateSolution ι_Y D hD b hb.1 yBar‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hlt hc₁.le
      nlinarith [norm_nonneg (stateSolution ι_Y D hD a ha.1 yBar -
        stateSolution ι_Y D hD b hb.1 yBar)]
    rcases le_total ρ₁ ρ₂ with hle | hle
    · exact hbound hρ₁ hρ₂ hle
    · rw [norm_sub_rev]
      exact hbound hρ₂ hρ₁ hle
  obtain ⟨y_inf, hy_inf⟩ := CompleteSpace.complete hCauchy
  refine ⟨y_inf, hy_inf, fun v ↦ ?_⟩
  have h1 : Filter.Tendsto (fun ρ ↦ ⟪ι_Y (stateSolutionAt ι_Y D hD yBar ρ), ι_Y v⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪ι_Y y_inf, ι_Y v⟫_ℝ) :=
    ((continuous_inner.comp ((ι_Y.continuous).prodMk continuous_const)).tendsto y_inf).comp hy_inf
  have h2 : Filter.Tendsto (fun ρ ↦ ρ * D (stateSolutionAt ι_Y D hD yBar ρ) v)
      (𝓝[>] 0) (𝓝 (0 * D y_inf v)) := by
    have hρ0 : Filter.Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have hD_cont : Continuous (fun y : Y ↦ D y v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp D.continuous
    exact hρ0.mul ((hD_cont.tendsto y_inf).comp hy_inf)
  have hsum : Filter.Tendsto
      (fun ρ ↦ ⟪ι_Y (stateSolutionAt ι_Y D hD yBar ρ), ι_Y v⟫_ℝ +
        ρ * D (stateSolutionAt ι_Y D hD yBar ρ) v)
      (𝓝[>] 0) (𝓝 (⟪ι_Y y_inf, ι_Y v⟫_ℝ + 0 * D y_inf v)) := h1.add h2
  have hev : (fun ρ ↦ ⟪ι_Y (stateSolutionAt ι_Y D hD yBar ρ), ι_Y v⟫_ℝ +
      ρ * D (stateSolutionAt ι_Y D hD yBar ρ) v) =ᶠ[𝓝[>] 0] fun _ ↦ ⟪yBar, ι_Y v⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [stateSolutionAt_of_pos _ _ _ _ hρ]
    exact stateSolution_vf ι_Y D hD ρ hρ yBar v
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ ⟪yBar, ι_Y v⟫_ℝ) (𝓝[>] 0)
      (𝓝 (⟪ι_Y y_inf, ι_Y v⟫_ℝ + 0 * D y_inf v)) := hsum.congr' hev
  have heq : ⟪ι_Y y_inf, ι_Y v⟫_ℝ + 0 * D y_inf v = ⟪yBar, ι_Y v⟫_ℝ :=
    tendsto_nhds_unique hconst tendsto_const_nhds
  rw [inner_sub_left]
  linarith

/-- Convergence in `H_Y` as `ρ → 0⁺`: for `yBar = ι_Y yBar₀`, `ι_Y y_ρ → ι_Y yBar₀`. -/
theorem tendsto_stateSolutionAt_HY (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (yBar₀ : Y) :
    Filter.Tendsto (fun ρ ↦ ι_Y (stateSolutionAt ι_Y D hD (ι_Y yBar₀) ρ))
      (𝓝[>] 0) (𝓝 (ι_Y yBar₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Real.sqrt ρ * energyNorm D yBar₀ < ε := by
    have hcont : Filter.Tendsto (fun ρ : ℝ ↦ Real.sqrt ρ * energyNorm D yBar₀)
        (𝓝[>] 0) (𝓝 (Real.sqrt 0 * energyNorm D yBar₀)) :=
      ((Real.continuous_sqrt.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero, zero_mul] at hcont
    exact hcont.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hbound] with ρ (hρ : 0 < ρ) hlt
  rw [stateSolutionAt_of_pos _ _ _ _ hρ, dist_eq_norm]
  exact (norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD hDsym hρ yBar₀).trans_lt hlt

/-- Strong convergence in `Y` as `ρ → 0⁺`: for `yBar = ι_Y yBar₀` and injective `ι_Y`,
`y_ρ → yBar₀`. -/
theorem tendsto_stateSolutionAt_Y {ι_Y : Y →L[ℝ] H_Y} (hι : Function.Injective ι_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (yBar₀ : Y) :
    Filter.Tendsto (stateSolutionAt ι_Y D hD (ι_Y yBar₀)) (𝓝[>] 0) (𝓝 yBar₀) := by
  obtain ⟨y_inf, htend, horth⟩ := exists_tendsto_stateSolutionAt_of_bddAbove ι_Y hD hDsym
    (ι_Y yBar₀) (M := energyNorm D yBar₀)
    (fun ρ hρ ↦ energyNorm_stateSolution_le_target ι_Y hD hDsym hρ yBar₀)
  have hzero : ‖ι_Y (y_inf - yBar₀)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [map_sub] using horth (y_inf - yBar₀)
  have heq : y_inf = yBar₀ := by
    have hnorm : ‖ι_Y (y_inf - yBar₀)‖ = 0 := by nlinarith [norm_nonneg (ι_Y (y_inf - yBar₀))]
    have hsub : ι_Y y_inf - ι_Y yBar₀ = 0 := by
      simpa only [map_sub] using norm_eq_zero.mp hnorm
    exact hι (sub_eq_zero.mp hsub)
  rwa [heq] at htend

/-- Strong control convergence in `X*` as `ρ → 0⁺`: for `yBar = ι_Y yBar₀` and injective `ι_Y`,
`B y_ρ → B yBar₀`. -/
theorem tendsto_control_stateSolutionAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι_Y : Y →L[ℝ] H_Y} (hι : Function.Injective ι_Y)
    (B : Y →L[ℝ] StrongDual ℝ X) {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D)
    (hDsym : ∀ u v : Y, D u v = D v u) (yBar₀ : Y) :
    Filter.Tendsto (fun ρ ↦ B (stateSolutionAt ι_Y D hD (ι_Y yBar₀) ρ))
      (𝓝[>] 0) (𝓝 (B yBar₀)) :=
  (B.continuous.tendsto yBar₀).comp (tendsto_stateSolutionAt_Y hι hD hDsym yBar₀)

/-- Energy blowup as `ρ → 0⁺`: when `ι_Y` has dense range and `yBar ∉ Set.range ι_Y`,
`‖y_ρ‖_D → ∞`. -/
theorem tendsto_energyNorm_stateSolutionAt_atTop {ι_Y : Y →L[ℝ] H_Y}
    (hι_dense : DenseRange ι_Y) {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D)
    (hDsym : ∀ u v : Y, D u v = D v u) {yBar : H_Y} (hyBar : yBar ∉ Set.range ι_Y) :
    Filter.Tendsto (fun ρ ↦ energyNorm D (stateSolutionAt ι_Y D hD yBar ρ))
      (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hex : ∃ (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀),
      M ≤ energyNorm D (stateSolution ι_Y D hD ρ₀ hρ₀ yBar) := by
    by_contra hno
    push Not at hno
    obtain ⟨y_inf, _, horth⟩ := exists_tendsto_stateSolutionAt_of_bddAbove ι_Y hD hDsym yBar
      (M := M) (fun ρ hρ ↦ (hno ρ hρ).le)
    have hzero_all : ∀ z : H_Y, ⟪ι_Y y_inf - yBar, z⟫_ℝ = 0 := by
      have hcont : Continuous (fun z : H_Y ↦ ⟪ι_Y y_inf - yBar, z⟫_ℝ) :=
        continuous_const.inner continuous_id
      exact hι_dense.equalizer hcont continuous_const (funext horth) |> congrFun
    have hself := hzero_all (ι_Y y_inf - yBar)
    rw [real_inner_self_eq_norm_sq] at hself
    have hnorm : ‖ι_Y y_inf - yBar‖ = 0 := by nlinarith [norm_nonneg (ι_Y y_inf - yBar)]
    exact hyBar ⟨y_inf, sub_eq_zero.mp (norm_eq_zero.mp hnorm)⟩
  obtain ⟨ρ₀, hρ₀, hM⟩ := hex
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
  rw [stateSolutionAt_of_pos _ _ _ _ hρ.1]
  exact hM.trans (energyNorm_stateSolution_antitone ι_Y hD hDsym hρ.1 hρ₀ hρ.2.le yBar)

/-- Control cost blowup as `ρ → 0⁺`: when `ι_Y` has dense range, `yBar ∉ Set.range ι_Y`, and
`‖y‖_D ≤ c₂^D ‖y‖_S`, the control cost `‖B y_ρ‖_{A⁻¹} → ∞`. -/
theorem tendsto_dualEnergyNorm_control_atTop {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {ι_Y : Y →L[ℝ] H_Y}
    (hι_dense : DenseRange ι_Y) {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A)
    (B : Y →L[ℝ] StrongDual ℝ X) {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D)
    (hDsym : ∀ u v : Y, D u v = D v u) {c₂D : ℝ} (hc₂D : 0 < c₂D)
    (hD_upper : ∀ y : Y, energyNorm D y ≤ c₂D * energyNorm (reducedOperator A hA B) y)
    {yBar : H_Y} (hyBar : yBar ∉ Set.range ι_Y) :
    Filter.Tendsto (fun ρ ↦ dualEnergyNorm A hA (B (stateSolutionAt ι_Y D hD yBar ρ)))
      (𝓝[>] 0) Filter.atTop := by
  have hD_top := tendsto_energyNorm_stateSolutionAt_atTop hι_dense hD hDsym hyBar
  rw [Filter.tendsto_atTop] at hD_top ⊢
  intro M
  filter_upwards [hD_top (c₂D * M)] with ρ hρ
  rw [← energyNorm_reducedOperator_eq_dualEnergyNorm]
  have hle := hD_upper (stateSolutionAt ι_Y D hD yBar ρ)
  exact le_of_mul_le_mul_left (hρ.trans hle) hc₂D

end Corollary1

section VariableRegularizationOperator

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Variational identity for a parameter-dependent coercive operator `D_ρ`:
`⟨ι_Y y_ρ, ι_Y y⟩_{H_Y} + ⟨D_ρ y_ρ, y⟩_{Y*, Y} = ⟨yBar, ι_Y y⟩_{H_Y}` for all `y ∈ Y`. -/
theorem stateSolution_variableOp_vf (ι_Y : Y →L[ℝ] H_Y)
    {D_ρ : Y →L[ℝ] StrongDual ℝ Y} (hD_ρ : IsCoercive D_ρ) (yBar : H_Y) (y : Y) :
    ⟪ι_Y (stateSolution ι_Y D_ρ hD_ρ 1 one_pos yBar), ι_Y y⟫_ℝ +
      D_ρ (stateSolution ι_Y D_ρ hD_ρ 1 one_pos yBar) y = ⟪yBar, ι_Y y⟫_ℝ := by
  simpa only [one_mul] using stateSolution_vf ι_Y D_ρ hD_ρ 1 one_pos yBar y

/-- Regularization error bound for a variable operator `D_ρ` and target `yBar ∈ H_Y`:
`‖ι_Y y_ρ - yBar‖_{H_Y} ≤ ‖yBar‖_{H_Y}`. -/
theorem regularizationError_variableOp_HY (ι_Y : Y →L[ℝ] H_Y)
    {D_ρ : Y →L[ℝ] StrongDual ℝ Y} (hD_ρ : IsCoercive D_ρ) (yBar : H_Y) :
    ‖ι_Y (stateSolution ι_Y D_ρ hD_ρ 1 one_pos yBar) - yBar‖ ≤ ‖yBar‖ :=
  norm_stateSolution_sub_le ι_Y hD_ρ one_pos yBar

/-- Regularization error bound for a symmetric coercive variable operator `D_ρ` and target
`yBar = ι_Y yBar₀`: `‖ι_Y y_ρ - ι_Y yBar₀‖_{H_Y} ≤ ‖yBar₀‖_{D_ρ}`. -/
theorem regularizationError_variableOp_Y (ι_Y : Y →L[ℝ] H_Y)
    {D_ρ : Y →L[ℝ] StrongDual ℝ Y} (hD_ρ : IsCoercive D_ρ)
    (hD_ρ_sym : ∀ u v : Y, D_ρ u v = D_ρ v u) (yBar₀ : Y) :
    ‖ι_Y (stateSolution ι_Y D_ρ hD_ρ 1 one_pos (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
      energyNorm D_ρ yBar₀ := by
  simpa only [Real.sqrt_one, one_mul] using
    norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD_ρ hD_ρ_sym one_pos yBar₀

/-- Combined regularization error bounds for a symmetric coercive variable operator `D_ρ` on
targets in `H_Y` and targets in `Y`. -/
theorem regularizationError_variableOp (ι_Y : Y →L[ℝ] H_Y)
    {D_ρ : Y →L[ℝ] StrongDual ℝ Y} (hD_ρ : IsCoercive D_ρ)
    (hD_ρ_sym : ∀ u v : Y, D_ρ u v = D_ρ v u) :
    (∀ yBar : H_Y, ‖ι_Y (stateSolution ι_Y D_ρ hD_ρ 1 one_pos yBar) - yBar‖ ≤ ‖yBar‖) ∧
    (∀ yBar₀ : Y,
      ‖ι_Y (stateSolution ι_Y D_ρ hD_ρ 1 one_pos (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
        energyNorm D_ρ yBar₀) :=
  ⟨regularizationError_variableOp_HY ι_Y hD_ρ,
    regularizationError_variableOp_Y ι_Y hD_ρ hD_ρ_sym⟩

end VariableRegularizationOperator

end Papers.arxiv_2505_19062
