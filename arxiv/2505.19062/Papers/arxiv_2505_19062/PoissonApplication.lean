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

public import Papers.arxiv_2505_19062.Defs
public import Papers.arxiv_2505_19062.GalerkinError
public import Papers.arxiv_2505_19062.Regularization
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Distributed Control of the Poisson Equation (Sections 3.1–3.4)

This module specializes and instantiates the abstract optimal control theory of Langer, Löscher,
Steinbach, and Yang (`arXiv:2505.19062`, Sections 3.1–3.4) on canonical Sobolev spaces
`TauCeti.W1p0 volume Omega 2` and `MeasureTheory.Lp ℝ 2 (volume.restrict Omega)` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_19062.dirichletLaplacianOp`,
  `Papers.arxiv_2505_19062.poissonEnergyState`,
  `Papers.arxiv_2505_19062.existsUnique_poissonEnergyState`,
  `Papers.arxiv_2505_19062.poissonEnergy_reg_error_L2`,
  `Papers.arxiv_2505_19062.poissonEnergy_reg_error_H10`,
  `Papers.arxiv_2505_19062.poissonEnergy_reg_error_H10Delta`,
  `Papers.arxiv_2505_19062.poissonEnergy_fem_error_H10`,
  `Papers.arxiv_2505_19062.poissonEnergy_interpolation_bound`,
  `Papers.arxiv_2505_19062.isCoercive_dirichletLaplacianOp_of_isBounded`: Section 3.1
  `H⁻¹(Ω)` energy regularization and Poincaré coercivity.
* `Papers.arxiv_2505_19062.variableLaplacianOp`,
  `Papers.arxiv_2505_19062.isCoercive_variableLaplacianOp_of_subset_ball`,
  `Papers.arxiv_2505_19062.variablePoisson_reg_bounds`,
  `Papers.arxiv_2505_19062.variablePoisson_fem_error_bound`: Section 3.2 variable `H⁻¹`
  regularization.
* `Papers.arxiv_2505_19062.h10DeltaSubmodule`, `Papers.arxiv_2505_19062.poissonL2State`,
  `Papers.arxiv_2505_19062.existsUnique_poissonL2State`,
  `Papers.arxiv_2505_19062.poissonL2_regularization_bounds`,
  `Papers.arxiv_2505_19062.isCoupledBiLaplaceSolution_iff`,
  `Papers.arxiv_2505_19062.existsUnique_coupledBiLaplaceSolution`,
  `Papers.arxiv_2505_19062.variableL2ControlOperator`,
  `Papers.arxiv_2505_19062.poissonVariableL2State`,
  `Papers.arxiv_2505_19062.existsUnique_poissonVariableL2State`,
  `Papers.arxiv_2505_19062.poissonVariableL2_regularization_bounds`,
  `Papers.arxiv_2505_19062.isCoupledVariableBiLaplaceSolution_iff`,
  `Papers.arxiv_2505_19062.existsUnique_coupledVariableBiLaplaceSolution`,
  `Papers.arxiv_2505_19062.discreteBlockSystem_iff_schur`,
  `Papers.arxiv_2505_19062.discreteConstantL2System_iff_schur`: Sections 3.3–3.4 `L²`
  and variable `L²` regularization, BiLaplace problems, coupled mixed systems, and discrete Schur
  complement.

## Formalization Notes

1. In Section 3.4 (`LLSY2024MCRF.tex`, line 2771), eliminating `p_{ρh}` from the variable-`L²`
   coupled block system `(M_{1/ρ_h,h} p + K_h y = 0, -K_h p + M_h y = yBar_h)` yields
   `(M_h + K_h M_{1/ρ_h,h}⁻¹ K_h) y = yBar_h` (matching Section 3.6, line 3024); line 2771
   prints a stray leading scalar `ρ` copied from the constant-`ρ` Schur complement.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2505_19062

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Distributed Poisson Control with `H⁻¹(Ω)` Energy Regularization (Section 3.1) -/

section EnergyRegularization

section GeneralDomain

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
  (Omega : Opens E)

/-- The canonical continuous linear weak gradient operator on `H¹₀(Ω) = W^{1,2}_0(Ω)`. -/
def w1p0GradientL : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp E 2 (mu.restrict Omega) :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule mu Omega 2).toSubmodule.subtypeL

/-- Evaluation of `w1p0GradientL` as `TauCeti.W1p.gradient`. -/
@[simp]
theorem w1p0GradientL_apply (u : TauCeti.W1p0 mu Omega 2) :
    w1p0GradientL mu Omega u = TauCeti.W1p.gradient u.1 := by
  simp [w1p0GradientL]

/-- Injectivity of the canonical Gelfand embedding `W1p0.valueL : H¹₀(Ω) →L[ℝ] L²(Ω)`. -/
theorem w1p0_valueL_injective :
    Function.Injective (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) :=
  fun _ _ huv ↦ Subtype.ext (TauCeti.W1p.ext_value
    (by simpa only [TauCeti.W1p0.valueL_apply] using huv))

/-- Dense range of the canonical Gelfand embedding `W1p0.valueL : H¹₀(Ω) →L[ℝ] L²(Ω)`. -/
theorem w1p0_valueL_denseRange :
    DenseRange (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)) :=
  TauCeti.W1p0.denseRange_valueL_two

/-- Weak Dirichlet Laplacian `-Δ : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)` (Eq. (3.3)).
-/
def dirichletLaplacianOp :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 mu Omega 2) :=
  (innerSL ℝ).bilinearComp (w1p0GradientL mu Omega) (w1p0GradientL mu Omega)

/-- Definitional unfolding of `dirichletLaplacianOp`. -/
theorem dirichletLaplacianOp_def :
    dirichletLaplacianOp mu Omega =
      (innerSL ℝ).bilinearComp (w1p0GradientL mu Omega) (w1p0GradientL mu Omega) := by
  unfold dirichletLaplacianOp; rfl

/-- Evaluation formula `⟨-Δ u, v⟩ = ⟪∇u, ∇v⟫_{L²(Ω)}` for `dirichletLaplacianOp`. -/
@[simp]
theorem dirichletLaplacianOp_apply (u v : TauCeti.W1p0 mu Omega 2) :
    dirichletLaplacianOp mu Omega u v =
      ⟪w1p0GradientL mu Omega u, w1p0GradientL mu Omega v⟫_ℝ := by
  rw [dirichletLaplacianOp_def, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

/-- Evaluation formula of `dirichletLaplacianOp` in terms of `TauCeti.W1p.gradient`. -/
theorem dirichletLaplacianOp_apply_gradient (u v : TauCeti.W1p0 mu Omega 2) :
    dirichletLaplacianOp mu Omega u v =
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫_ℝ := by
  rw [dirichletLaplacianOp_apply, w1p0GradientL_apply, w1p0GradientL_apply]

/-- Symmetry of the weak Dirichlet Laplacian `dirichletLaplacianOp`. -/
theorem dirichletLaplacianOp_symm (u v : TauCeti.W1p0 mu Omega 2) :
    dirichletLaplacianOp mu Omega u v = dirichletLaplacianOp mu Omega v u := by
  rw [dirichletLaplacianOp_apply, dirichletLaplacianOp_apply, real_inner_comm]

/-- Diagonal evaluation `⟨-Δ u, u⟩ = ‖∇u‖_{L²(Ω)}²`. -/
theorem dirichletLaplacianOp_self (u : TauCeti.W1p0 mu Omega 2) :
    dirichletLaplacianOp mu Omega u u = ‖w1p0GradientL mu Omega u‖ ^ 2 := by
  rw [dirichletLaplacianOp_apply, real_inner_self_eq_norm_sq]

/-- Operator norm bound `‖dirichletLaplacianOp mu Omega u‖ ≤ ‖u‖` in the `H¹` graph norm. -/
theorem norm_dirichletLaplacianOp_apply_le (u : TauCeti.W1p0 mu Omega 2) :
    ‖dirichletLaplacianOp mu Omega u‖ ≤ ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
  rw [dirichletLaplacianOp_apply, Real.norm_eq_abs]
  have hu : ‖w1p0GradientL mu Omega u‖ ≤ ‖u‖ := by
    rw [w1p0GradientL_apply]; exact TauCeti.W1p.norm_gradient_le u.1
  have hv : ‖w1p0GradientL mu Omega v‖ ≤ ‖v‖ := by
    rw [w1p0GradientL_apply]; exact TauCeti.W1p.norm_gradient_le v.1
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hv (norm_nonneg _) (norm_nonneg u))

/-- The operator norm of `dirichletLaplacianOp mu Omega` is at most `1`. -/
theorem norm_dirichletLaplacianOp_le_one : ‖dirichletLaplacianOp mu Omega‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_dirichletLaplacianOp_apply_le mu Omega u

/-- The energy seminorm of `dirichletLaplacianOp` is the `H¹₀(Ω)` gradient norm `‖∇y‖_{L²(Ω)}`. -/
@[simp]
theorem energyNorm_dirichletLaplacianOp (y : TauCeti.W1p0 mu Omega 2) :
    energyNorm (dirichletLaplacianOp mu Omega) y = ‖w1p0GradientL mu Omega y‖ := by
  rw [energyNorm_def, dirichletLaplacianOp_self, Real.sqrt_sq (norm_nonneg _)]

end GeneralDomain

section GeneralSolutions

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

local notation "W10" => TauCeti.W1p0 mu Omega 2
local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)
local notation "val₀" => TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)
local notation "grad₀" => w1p0GradientL mu Omega
local notation "Δ₀" => dirichletLaplacianOp mu Omega

/-- For `A = B = -Δ` on `H¹₀(Ω)`, `S = B* A⁻¹ B` coincides with `-Δ` (Section 3.1, L2247). -/
@[simp]
theorem reducedOperator_dirichletLaplacianOp (hLap : IsCoercive Δ₀) :
    reducedOperator Δ₀ hLap Δ₀ = Δ₀ := by
  ext y z
  rw [reducedOperator_apply, dirichletLaplacianOp_symm mu Omega z _]
  exact hLap.apply_solutionOfFunctional_eq (Δ₀ y) z

/-- Energy norm identity `‖y‖_S = ‖∇y‖_{L²(Ω)}` for `S = reducedOperator (-Δ) hLap (-Δ)`. -/
theorem energyNorm_reducedOperator_dirichletLaplacianOp (hLap : IsCoercive Δ₀) (y : W10) :
    energyNorm (reducedOperator Δ₀ hLap Δ₀) y = ‖grad₀ y‖ := by
  rw [reducedOperator_dirichletLaplacianOp, energyNorm_dirichletLaplacianOp]

/-- Dual `H⁻¹(Ω)` energy norm identity `‖u‖_{(-Δ)⁻¹} = ‖∇((-Δ)⁻¹ u)‖_{L²(Ω)}`. -/
theorem dualEnergyNorm_dirichletLaplacianOp (hLap : IsCoercive Δ₀) (u : StrongDual ℝ W10) :
    dualEnergyNorm Δ₀ hLap u = ‖grad₀ (hLap.solutionOfFunctional u)‖ := by
  rw [dualEnergyNorm_eq_energyNorm_solution, energyNorm_dirichletLaplacianOp]

/-- Unique weak state solution `y_ρ ∈ H¹₀(Ω)` of Eq. (3.4). -/
def poissonEnergyState (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ) (yBar : L2Ω) : W10 :=
  stateSolution val₀ Δ₀ hLap ρ hρ yBar

/-- Definitional unfolding of `poissonEnergyState`. -/
theorem poissonEnergyState_def (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ) (yBar : L2Ω) :
    poissonEnergyState hLap ρ hρ yBar = stateSolution val₀ Δ₀ hLap ρ hρ yBar := by
  unfold poissonEnergyState; rfl

/-- Variational equation Eq. (3.4) satisfied by `poissonEnergyState`. -/
theorem poissonEnergyState_vf (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ)
    (yBar : L2Ω) (y : W10) :
    ⟪val₀ (poissonEnergyState hLap ρ hρ yBar), val₀ y⟫_ℝ +
      ρ * ⟪grad₀ (poissonEnergyState hLap ρ hρ yBar), grad₀ y⟫_ℝ = ⟪yBar, val₀ y⟫_ℝ := by
  have h := stateSolution_vf val₀ Δ₀ hLap ρ hρ yBar y
  rwa [← poissonEnergyState_def, dirichletLaplacianOp_apply] at h

/-- Existence and uniqueness of the weak solution to Eq. (3.4). -/
theorem existsUnique_poissonEnergyState (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ)
    (yBar : L2Ω) :
    ∃! y_ρ : W10, ∀ y : W10,
      ⟪val₀ y_ρ, val₀ y⟫_ℝ + ρ * ⟪grad₀ y_ρ, grad₀ y⟫_ℝ = ⟪yBar, val₀ y⟫_ℝ := by
  simpa only [dirichletLaplacianOp_apply] using existsUnique_stateSolution val₀ Δ₀ hLap ρ hρ yBar

/-- `L²(Ω)` regularization error bound for general target `yBar ∈ L²(Ω)` (L2268). -/
theorem poissonEnergy_reg_error_L2 (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ) (yBar : L2Ω) :
    ‖val₀ (poissonEnergyState hLap ρ hρ yBar) - yBar‖ ≤ ‖yBar‖ := by
  rw [poissonEnergyState_def]
  exact norm_stateSolution_sub_le val₀ hLap hρ yBar

/-- `H¹₀(Ω)` target regularization error bounds in `L²(Ω)` and `H¹₀(Ω)` (L2270, L2283). -/
theorem poissonEnergy_reg_error_H10 (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ) (yBar₀ : W10) :
    ‖val₀ (poissonEnergyState hLap ρ hρ (val₀ yBar₀)) - val₀ yBar₀‖ ≤
        ρ ^ (1 / 2 : ℝ) * ‖grad₀ yBar₀‖ ∧
      ‖grad₀ (poissonEnergyState hLap ρ hρ (val₀ yBar₀) - yBar₀)‖ ≤ ‖grad₀ yBar₀‖ := by
  rw [poissonEnergyState_def]
  have h1 := norm_stateSolution_sub_le_rpow_mul_energyNorm val₀ hLap
    (dirichletLaplacianOp_symm mu Omega) hρ yBar₀
  have h2 := energyNorm_stateSolution_sub_le val₀ hLap
    (dirichletLaplacianOp_symm mu Omega) hρ yBar₀
  simp only [energyNorm_dirichletLaplacianOp] at h1 h2
  exact ⟨h1, h2⟩

/-- Smooth `H¹₀(Ω, Δ)` target regularization error bounds (L2272, L2285). -/
theorem poissonEnergy_reg_error_H10Delta (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ)
    {yBar₀ : W10} {wBar : L2Ω} (hw : Δ₀ yBar₀ = (val₀).gelfandDual wBar) :
    ‖val₀ (poissonEnergyState hLap ρ hρ (val₀ yBar₀)) - val₀ yBar₀‖ ≤ ρ * ‖wBar‖ ∧
      ‖grad₀ (poissonEnergyState hLap ρ hρ (val₀ yBar₀) - yBar₀)‖ ≤ ρ ^ (1 / 2 : ℝ) * ‖wBar‖ := by
  rw [poissonEnergyState_def]
  have h1 := norm_stateSolution_sub_le_mul_norm_of_gelfandDual val₀ hLap hρ hw
  have h2 := energyNorm_stateSolution_sub_le_rpow_mul_norm_of_gelfandDual val₀ hLap hρ hw
  rw [energyNorm_dirichletLaplacianOp] at h2
  exact ⟨h1, h2⟩

/-- Discrete Galerkin solution `y_{ρh} ∈ Y_h` of Eq. (3.5). -/
def poissonEnergyGalerkinState (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ)
    (Y_h : Submodule ℝ W10) [CompleteSpace Y_h] (yBar : L2Ω) : Y_h :=
  galerkinStateSolution val₀ Δ₀ hLap ρ hρ Y_h yBar

/-- Definitional unfolding of `poissonEnergyGalerkinState`. -/
theorem poissonEnergyGalerkinState_def (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ)
    (Y_h : Submodule ℝ W10) [CompleteSpace Y_h] (yBar : L2Ω) :
    poissonEnergyGalerkinState hLap ρ hρ Y_h yBar =
      galerkinStateSolution val₀ Δ₀ hLap ρ hρ Y_h yBar := by
  unfold poissonEnergyGalerkinState; rfl

private lemma galerkinStateSolution_congr_param (hLap : IsCoercive Δ₀) (Y_h : Submodule ℝ W10)
    [CompleteSpace Y_h] {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (heq : ρ₁ = ρ₂) (yBar : L2Ω) :
    galerkinStateSolution val₀ Δ₀ hLap ρ₁ h₁ Y_h yBar =
      galerkinStateSolution val₀ Δ₀ hLap ρ₂ h₂ Y_h yBar := by
  subst heq; rfl

/-- FEM target error bound on `L²(Ω)` for `ρ = h²` (L2345). -/
theorem poissonEnergy_fem_error_L2 (hLap : IsCoercive Δ₀) (Y_h : Submodule ℝ W10)
    [CompleteSpace Y_h] {h : ℝ} (hh : 0 < h) (yBar : L2Ω) :
    ‖val₀ (poissonEnergyGalerkinState hLap (h ^ 2) (sq_pos_of_pos hh) Y_h yBar).1 - yBar‖ ≤
      ‖yBar‖ := by
  rw [poissonEnergyGalerkinState_def]
  exact norm_galerkinStateSolution_sub_le_HY val₀ hLap (sq_pos_of_pos hh) Y_h yBar

/-- FEM target error bound on `H¹₀(Ω)` for `ρ = h²` (`α = 1`, L2347). -/
theorem poissonEnergy_fem_error_H10 (hLap : IsCoercive Δ₀) (Y_h : Submodule ℝ W10)
    [CompleteSpace Y_h] {h c₁ c₂ : ℝ} (hh : 0 < h) {P_h : W10 → W10}
    (hP_mem : ∀ y, P_h y ∈ Y_h)
    (hP_H : ∀ y, ‖val₀ (y - P_h y)‖ ≤ c₁ * h * ‖grad₀ y‖)
    (hP_D : ∀ y, ‖grad₀ (y - P_h y)‖ ≤ c₂ * ‖grad₀ y‖) (yBar₀ : W10) :
    ‖val₀ (poissonEnergyGalerkinState hLap (h ^ 2) (sq_pos_of_pos hh) Y_h (val₀ yBar₀)).1 -
        val₀ yBar₀‖ ≤
      (Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * h * ‖grad₀ yBar₀‖ := by
  have hr1 : h ^ (1 : ℝ) = h := Real.rpow_one h
  have hr2 : h ^ (2 * (1 : ℝ)) = h ^ 2 := by rw [mul_one, Real.rpow_two]
  have hmain := targetError_optimal_Y val₀ hLap (dirichletLaplacianOp_symm mu Omega) Y_h (α := 1)
    hh hP_mem (fun y ↦ (hP_H y).trans_eq (by rw [hr1, energyNorm_dirichletLaplacianOp]))
    (fun y ↦ by simpa only [energyNorm_dirichletLaplacianOp] using hP_D y) yBar₀
  have heq := (poissonEnergyGalerkinState_def hLap (h ^ 2) (sq_pos_of_pos hh) Y_h
    (val₀ yBar₀)).trans (galerkinStateSolution_congr_param hLap Y_h
      (sq_pos_of_pos hh) (Real.rpow_pos_of_pos hh (2 * (1 : ℝ))) hr2.symm _)
  exact ((congrArg (fun z : Y_h ↦ ‖val₀ z.1 - val₀ yBar₀‖) heq).trans_le hmain).trans_eq
    (by rw [hr1, energyNorm_dirichletLaplacianOp])

/-- FEM target error bound on `H¹₀(Ω, Δ)` for `ρ = h²` (`α = 1`, L2349). -/
theorem poissonEnergy_fem_error_H10Delta (hLap : IsCoercive Δ₀) (Y_h : Submodule ℝ W10)
    [CompleteSpace Y_h] {h c₃ c₄ : ℝ} (hh : 0 < h) {P_h : W10 → W10}
    (hP_mem : ∀ y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : W10) (w : L2Ω), Δ₀ y = (val₀).gelfandDual w →
      ‖val₀ (y - P_h y)‖ ≤ c₃ * h ^ 2 * ‖w‖)
    (hP_D2 : ∀ (y : W10) (w : L2Ω), Δ₀ y = (val₀).gelfandDual w →
      ‖grad₀ (y - P_h y)‖ ≤ c₄ * h * ‖w‖)
    {yBar₀ : W10} {wBar : L2Ω} (hw : Δ₀ yBar₀ = (val₀).gelfandDual wBar) :
    ‖val₀ (poissonEnergyGalerkinState hLap (h ^ 2) (sq_pos_of_pos hh) Y_h (val₀ yBar₀)).1 -
        val₀ yBar₀‖ ≤
      (Real.sqrt (2 * c₃ ^ 2 + 4 + 2 * c₄ ^ 2) + 1) * h ^ 2 * ‖wBar‖ := by
  have hr1 : h ^ (1 : ℝ) = h := Real.rpow_one h
  have hr2 : h ^ (2 * (1 : ℝ)) = h ^ 2 := by rw [mul_one, Real.rpow_two]
  have hmain := targetError_optimal_of_gelfandDual val₀ hLap (dirichletLaplacianOp_symm mu Omega)
    Y_h (α := 1) hh hP_mem (fun y w hw' ↦ (hP_H2 y w hw').trans_eq (by rw [hr2]))
    (fun y w hw' ↦ by simpa only [energyNorm_dirichletLaplacianOp, hr1] using hP_D2 y w hw') hw
  have heq := (poissonEnergyGalerkinState_def hLap (h ^ 2) (sq_pos_of_pos hh) Y_h
    (val₀ yBar₀)).trans (galerkinStateSolution_congr_param hLap Y_h
      (sq_pos_of_pos hh) (Real.rpow_pos_of_pos hh (2 * (1 : ℝ))) hr2.symm _)
  exact ((congrArg (fun z : Y_h ↦ ‖val₀ z.1 - val₀ yBar₀‖) heq).trans_le hmain).trans_eq
    (by rw [hr2])

/-- Real-interpolation target error estimate Eq. (3.6) on
`H^s_0(Ω) = [L²(Ω), H¹₀(Ω)]_{|s}` for `ρ = h²` (`α = 1`, `s ∈ (0, 1)`). -/
theorem poissonEnergy_interpolation_bound (hLap : IsCoercive Δ₀) (Y_h : Submodule ℝ W10)
    [CompleteSpace Y_h] {h c₁ c₂ s : ℝ} (hh : 0 < h) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {P_h : W10 → W10} (hP_mem : ∀ y, P_h y ∈ Y_h)
    (hP_H : ∀ y, ‖val₀ (y - P_h y)‖ ≤ c₁ * h * ‖grad₀ y‖)
    (hP_D : ∀ y, ‖grad₀ (y - P_h y)‖ ≤ c₂ * ‖grad₀ y‖)
    (u : (gelfandCouple val₀ (w1p0_valueL_injective mu Omega)).KMethodSpace s 2) :
    ‖val₀ (poissonEnergyGalerkinState hLap (h ^ 2) (sq_pos_of_pos hh) Y_h
        ((gelfandCouple val₀ (w1p0_valueL_injective mu Omega)).sumSpaceEmbed
          (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u))).1 -
      (gelfandCouple val₀ (w1p0_valueL_injective mu Omega)).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)‖ ≤
      (TauCeti.CompatibleCouple.kMethodConst s 2).toReal⁻¹ *
        ((Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) + 1) * Real.sqrt ‖Δ₀‖) ^ s *
        h ^ s * ‖u‖ := by
  have hr1 : h ^ (1 : ℝ) = h := Real.rpow_one h
  have hr2 : h ^ (2 * (1 : ℝ)) = h ^ 2 := by rw [mul_one, Real.rpow_two]
  have hmain := targetError_interpolation (w1p0_valueL_injective mu Omega) hLap
    (dirichletLaplacianOp_symm mu Omega) Y_h (α := 1) hh hP_mem
    (fun y ↦ (hP_H y).trans_eq (by rw [hr1, energyNorm_dirichletLaplacianOp]))
    (fun y ↦ by simpa only [energyNorm_dirichletLaplacianOp] using hP_D y) hs u
  have heq := (poissonEnergyGalerkinState_def hLap (h ^ 2) (sq_pos_of_pos hh) Y_h
    ((gelfandCouple val₀ (w1p0_valueL_injective mu Omega)).sumSpaceEmbed
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u))).trans
    (galerkinStateSolution_congr_param hLap Y_h
      (sq_pos_of_pos hh) (Real.rpow_pos_of_pos hh (2 * (1 : ℝ))) hr2.symm _)
  exact ((congrArg (fun z : Y_h ↦ ‖val₀ z.1 - (gelfandCouple val₀
    (w1p0_valueL_injective mu Omega)).sumSpaceEmbed
      (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)‖) heq).trans_le hmain).trans_eq
    (by rw [one_mul])

end GeneralSolutions

section EuclideanPoincare

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- Identification of `dirichletLaplacianOp` with `TauCeti.PDE.energyFormH1 1 0 0`. -/
theorem dirichletLaplacianOp_eq_energyFormH1 (Omega : Opens Ed)
    (u v : TauCeti.W1p0 volume Omega 2) :
    (dirichletLaplacianOp (E := Ed) volume Omega u) v =
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u.1 v.1 := by
  rw [dirichletLaplacianOp_apply_gradient, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]

/-- Poincaré lower bound `((2 R)² + 1)⁻¹ * ‖u‖² ≤ ⟨-Δ u, u⟩` on `H¹₀(Ω)` when `Ω ⊆ B(z, R)`. -/
theorem poincare_le_dirichletLaplacianOp {Omega : Opens Ed} {z : Ed} {R : ℝ} (hR : 0 < R)
    (hball : (Omega : Set Ed) ⊆ Metric.ball z R) (u : TauCeti.W1p0 volume Omega 2) :
    ((2 * R) ^ 2 + 1)⁻¹ * ‖u‖ ^ 2 ≤
      (dirichletLaplacianOp (E := Ed) volume Omega u) u := by
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.2
  have hval_sq : ‖TauCeti.W1p.value u.1‖ ^ 2 ≤ (2 * R) ^ 2 * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
  have hnorm : ‖u‖ ^ 2 = ‖TauCeti.W1p.value u.1‖ ^ 2 + ‖TauCeti.W1p.gradient u.1‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1
  have hden : 0 < (2 * R) ^ 2 + 1 := by positivity
  rw [dirichletLaplacianOp_self, w1p0GradientL_apply, inv_mul_eq_div, div_le_iff₀ hden]
  nlinarith

/-- Coercivity (`IsCoercive`) of `dirichletLaplacianOp` on `H¹₀(Ω)` whenever `Ω ⊆ B(z, R)`. -/
theorem isCoercive_dirichletLaplacianOp_of_subset_ball {Omega : Opens Ed} {z : Ed} {R : ℝ}
    (hR : 0 < R) (hball : (Omega : Set Ed) ⊆ Metric.ball z R) :
    IsCoercive (dirichletLaplacianOp (E := Ed) volume Omega) := by
  refine ⟨((2 * R) ^ 2 + 1)⁻¹, by positivity, fun u ↦ ?_⟩
  simpa only [sq, mul_assoc] using poincare_le_dirichletLaplacianOp hR hball u

/-- Coercivity of `dirichletLaplacianOp` on any bounded open domain `Ω ⊆ ℝ^{d+1}`. -/
theorem isCoercive_dirichletLaplacianOp_of_isBounded {Omega : Opens Ed}
    (hOmega : Bornology.IsBounded (Omega : Set Ed)) :
    IsCoercive (dirichletLaplacianOp (E := Ed) volume Omega) := by
  obtain ⟨R, hball⟩ := hOmega.subset_ball (0 : Ed)
  exact isCoercive_dirichletLaplacianOp_of_subset_ball
    (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    (hball.trans (Metric.ball_subset_ball (le_max_left R 1)))

end EuclideanPoincare

end EnergyRegularization

/-! ### 2. Variable `H⁻¹(Ω)` Regularization (Section 3.2) -/

section VariableEnergyRegularization

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))
local notation "W10v" => TauCeti.W1p0 (E := Ed) volume Omega 2
local notation "val_v" => TauCeti.W1p0.valueL (E := Ed) (mu := volume) (Omega := Omega) (p := 2)

section VariableOpDef

attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

/-- Essential boundedness of the variable diffusion energy integrand `ρ_fn(x) I_{d+1}` on `Ω`. -/
theorem memLp_variableLaplacian_integrand {ρ_fn : Ed → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (volume.restrict Omega))
    (hρ_nonneg : ∀ x ∈ (Omega : Set Ed), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set Ed), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      (ρ_fn x • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
      ((0 : Ed → Ed) x) ((0 : Ed → ℝ) x)) ⊤ (volume.restrict Omega) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hmax
    (hρ_meas.smul_const _) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x hx η ξ ↦ TauCeti.PDE.abs_dotProduct_smul_one_mulVec_le_of_abs_le
      (by rw [abs_of_nonneg (hρ_nonneg x hx)]; exact hρ_upper x hx) η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Variable-weight Dirichlet operator `D_{ρ_h} : H¹₀(Ω) →L[ℝ] H⁻¹(Ω)`
(Eq. (3.8)). -/
def variableLaplacianOp {ρ_fn : Ed → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (volume.restrict Omega))
    (hρ_nonneg : ∀ x ∈ (Omega : Set Ed), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set Ed), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) :
    W10v →L[ℝ] StrongDual ℝ W10v :=
  TauCeti.PDE.energyFormH1L0 (memLp_variableLaplacian_integrand hρ_meas hρ_nonneg hρ_upper hmax)

/-- Integral formula `⟨D_{ρ_h} u, v⟩ = ∫_Ω ρ_fn(x) (∇v(x) · ∇u(x)) dx`. -/
@[simp]
theorem variableLaplacianOp_apply {ρ_fn : Ed → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (volume.restrict Omega))
    (hρ_nonneg : ∀ x ∈ (Omega : Set Ed), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set Ed), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) (u v : W10v) :
    variableLaplacianOp hρ_meas hρ_nonneg hρ_upper hmax u v =
      ∫ x in (Omega : Set Ed),
        ρ_fn x * (TauCeti.W1p.gradient v.1 x ⬝ᵥ TauCeti.W1p.gradient u.1 x) := by
  unfold variableLaplacianOp
  rw [TauCeti.PDE.energyFormH1L0_apply, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    TauCeti.PDE.matrixBilinearForm_smul_one_apply (ρ_fn x) _ _)

/-- Symmetry of `variableLaplacianOp`. -/
theorem variableLaplacianOp_symm {ρ_fn : Ed → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (volume.restrict Omega))
    (hρ_nonneg : ∀ x ∈ (Omega : Set Ed), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set Ed), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) (u v : W10v) :
    variableLaplacianOp hρ_meas hρ_nonneg hρ_upper hmax u v =
      variableLaplacianOp hρ_meas hρ_nonneg hρ_upper hmax v u := by
  unfold variableLaplacianOp
  refine TauCeti.PDE.energyFormH1L0_comm _ (fun w z ↦ ?_) u v
  exact TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
    (Filter.Eventually.of_forall fun x ↦ Matrix.isSymm_one.smul (ρ_fn x)) w.1 z.1

/-- Operator norm bound `‖variableLaplacianOp‖ ≤ ρ_max`. -/
theorem norm_variableLaplacianOp_le {ρ_fn : Ed → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (volume.restrict Omega))
    (hρ_nonneg : ∀ x ∈ (Omega : Set Ed), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set Ed), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) :
    ‖variableLaplacianOp hρ_meas hρ_nonneg hρ_upper hmax‖ ≤ ρ_max := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hmax fun u v ↦ ?_
  unfold variableLaplacianOp
  rw [TauCeti.PDE.energyFormH1L0_apply, mul_assoc]
  have h1 := TauCeti.PDE.norm_energyFormH1_le_of_bounds
    (a := fun x ↦ ρ_fn x • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ))
    (b := 0) (c := 0) (beta := 0) (gamma := 0) hmax
    ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx η ξ ↦
      TauCeti.PDE.abs_dotProduct_smul_one_mulVec_le_of_abs_le
        (by rw [abs_of_nonneg (hρ_nonneg x hx)]; exact hρ_upper x hx) η ξ)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
    (Filter.Eventually.of_forall fun _ ↦ by simp) u.1 v.1
  have hu : ‖(u : TauCeti.W1p volume Omega 2)‖ = ‖u‖ := rfl
  have hv : ‖(v : TauCeti.W1p volume Omega 2)‖ = ‖v‖ := rfl
  simpa only [add_zero, hu, hv] using h1

/-- Coercivity of `variableLaplacianOp` on `H¹₀(Ω)` when `0 < ρ_min ≤ ρ_fn x ≤ ρ_max` on
`Ω ⊆ B(z, R)`. -/
theorem isCoercive_variableLaplacianOp_of_subset_ball {ρ_fn : Ed → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (volume.restrict Omega))
    (hρ_lower : ∀ x ∈ (Omega : Set Ed), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set Ed), ρ_fn x ≤ ρ_max)
    {z : Ed} {R : ℝ} (hball : (Omega : Set Ed) ⊆ Metric.ball z R) :
    IsCoercive (variableLaplacianOp hρ_meas
      (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle)) := by
  have hell := TauCeti.PDE.uniformlyEllipticOn_smul_one
    (n := Fin (d + 1)) (Omega : Set Ed) ρ_fn hmin hle
    (fun {x} hx ↦ ⟨hρ_lower x hx, hρ_upper x hx⟩)
  exact TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball
    hell (hρ_meas.smul_const _) aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    hball (by linarith) _

end VariableOpDef

/-- Continuous regularization and Céa `√2 ‖yBar‖_{L²}` bounds for variable `H⁻¹` regularization
Eq. (3.8)–Eq. (3.9) (L2413–2460). -/
theorem variablePoisson_reg_bounds {D_ρh : W10v →L[ℝ] StrongDual ℝ W10v}
    (hD : IsCoercive D_ρh) (hDsym : ∀ u v, D_ρh u v = D_ρh v u)
    (Y_h : Submodule ℝ W10v) [CompleteSpace Y_h] :
    (∀ yBar : Lp ℝ 2 (volume.restrict (Omega : Set Ed)),
      ‖val_v (stateSolution val_v D_ρh hD 1 one_pos yBar) - yBar‖ ≤ ‖yBar‖ ∧
      ‖val_v (stateSolution val_v D_ρh hD 1 one_pos yBar)‖ ≤ ‖yBar‖ ∧
      energyNorm D_ρh (stateSolution val_v D_ρh hD 1 one_pos yBar) ≤ ‖yBar‖ ∧
      ‖val_v (stateSolution val_v D_ρh hD 1 one_pos yBar -
        (galerkinStateSolution val_v D_ρh hD 1 one_pos Y_h yBar).1)‖ ≤ Real.sqrt 2 * ‖yBar‖ ∧
      ‖val_v (galerkinStateSolution val_v D_ρh hD 1 one_pos Y_h yBar).1 - yBar‖ ≤ ‖yBar‖) ∧
    (∀ yBar₀ : W10v,
      energyNorm D_ρh (stateSolution val_v D_ρh hD 1 one_pos (val_v yBar₀) - yBar₀) ≤
        energyNorm D_ρh yBar₀ ∧
      ‖val_v (stateSolution val_v D_ρh hD 1 one_pos (val_v yBar₀)) - val_v yBar₀‖ ≤
        energyNorm D_ρh yBar₀ ∧
      energyNorm D_ρh (stateSolution val_v D_ρh hD 1 one_pos (val_v yBar₀)) ≤
        energyNorm D_ρh yBar₀) := by
  refine ⟨fun yBar ↦ ?_, fun yBar₀ ↦ ?_⟩
  · refine ⟨regularizationError_variableOp_HY val_v hD yBar,
      norm_stateSolution_le val_v hD one_pos yBar,
      by simpa using energyNorm_stateSolution_le_sqrt val_v hD one_pos yBar, ?_,
      norm_galerkinStateSolution_sub_le_HY val_v hD one_pos Y_h yBar⟩
    have htwo := galerkinError_energy_le_two_mul_HY val_v hD hDsym one_pos Y_h yBar
    have hpen : 0 ≤ 1 * energyNorm D_ρh (stateSolution val_v D_ρh hD 1 one_pos yBar -
        (galerkinStateSolution val_v D_ρh hD 1 one_pos Y_h yBar).1) ^ 2 :=
      mul_nonneg zero_le_one (sq_nonneg _)
    have hsr : (Real.sqrt 2 * ‖yBar‖) ^ 2 = 2 * ‖yBar‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hsq : ‖val_v (stateSolution val_v D_ρh hD 1 one_pos yBar -
        (galerkinStateSolution val_v D_ρh hD 1 one_pos Y_h yBar).1)‖ ^ 2 ≤
        (Real.sqrt 2 * ‖yBar‖) ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  · exact ⟨energyNorm_stateSolution_sub_le val_v hD hDsym one_pos yBar₀,
      regularizationError_variableOp_Y val_v hD hDsym yBar₀,
      energyNorm_stateSolution_le_target val_v hD hDsym one_pos yBar₀⟩

private lemma variableOp_fem_error_bound_abstract {Y H_Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
    (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] {c₁ c₂ : ℝ} {P_h : Y → Y}
    (hP_mem : ∀ y, P_h y ∈ Y_h) (hP_H : ∀ y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * energyNorm D y)
    (hP_D : ∀ y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar₀ : Y) :
    ‖ι_Y (galerkinStateSolution ι_Y D hD 1 one_pos Y_h (ι_Y yBar₀)).1 - ι_Y yBar₀‖ ≤
      (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) + 1) * energyNorm D yBar₀ := by
  let y_ρ : Y := stateSolution ι_Y D hD 1 one_pos (ι_Y yBar₀)
  let y_h : Y := (galerkinStateSolution ι_Y D hD 1 one_pos Y_h (ι_Y yBar₀)).1
  have hcea : ‖ι_Y (y_ρ - y_h)‖ ^ 2 + 1 * energyNorm D (y_ρ - y_h) ^ 2 ≤
      (c₁ ^ 2 * (1 : ℝ) ^ (2 * (1 : ℝ)) + c₂ ^ 2 * 1) * energyNorm D y_ρ ^ 2 :=
    galerkinError_energy_le_state ι_Y hD hDsym one_pos Y_h (h := 1) (α := 1) one_pos
      hP_mem (fun y ↦ by simpa using hP_H y) hP_D (ι_Y yBar₀)
  have h1 : energyNorm D y_ρ ^ 2 ≤ energyNorm D yBar₀ ^ 2 :=
    pow_le_pow_left₀ (energyNorm_nonneg _ _)
      (energyNorm_stateSolution_le_target ι_Y hD hDsym one_pos yBar₀) 2
  have hc_nn : 0 ≤ c₁ ^ 2 + c₂ ^ 2 := add_nonneg (sq_nonneg c₁) (sq_nonneg c₂)
  have h2 : (c₁ ^ 2 * (1 : ℝ) ^ (2 * (1 : ℝ)) + c₂ ^ 2 * 1) * energyNorm D y_ρ ^ 2 ≤
      (c₁ ^ 2 + c₂ ^ 2) * energyNorm D yBar₀ ^ 2 := by
    rw [Real.one_rpow, mul_one, mul_one]; exact mul_le_mul_of_nonneg_left h1 hc_nn
  have hpen : 0 ≤ 1 * energyNorm D (y_ρ - y_h) ^ 2 := mul_nonneg zero_le_one (sq_nonneg _)
  have hsr : (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * energyNorm D yBar₀) ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * energyNorm D yBar₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_nn]
  have hgal_sq : ‖ι_Y (y_ρ - y_h)‖ ^ 2 ≤
      (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * energyNorm D yBar₀) ^ 2 := by linarith
  have hgal : ‖ι_Y y_h - ι_Y y_ρ‖ ≤ Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * energyNorm D yBar₀ := by
    simpa only [map_sub, norm_sub_rev] using (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))).mp hgal_sq
  have hreg := regularizationError_variableOp_Y ι_Y hD hDsym yBar₀
  exact (norm_sub_le_norm_sub_add_norm_sub (ι_Y y_h) (ι_Y y_ρ) (ι_Y yBar₀)).trans (by linarith)

/-- Combined discretization error bound `(√(c₁² + c₂²) + 1) ‖yBar₀‖_{D_{ρ_h}}` (L2474–2482). -/
theorem variablePoisson_fem_error_bound {D_ρh : W10v →L[ℝ] StrongDual ℝ W10v}
    (hD : IsCoercive D_ρh) (hDsym : ∀ u v, D_ρh u v = D_ρh v u)
    (Y_h : Submodule ℝ W10v) [CompleteSpace Y_h] {c₁ c₂ : ℝ} {P_h : W10v → W10v}
    (hP_mem : ∀ y, P_h y ∈ Y_h) (hP_H : ∀ y, ‖val_v (y - P_h y)‖ ≤ c₁ * energyNorm D_ρh y)
    (hP_D : ∀ y, energyNorm D_ρh (y - P_h y) ≤ c₂ * energyNorm D_ρh y) (yBar₀ : W10v) :
    ‖val_v (galerkinStateSolution val_v D_ρh hD 1 one_pos Y_h (val_v yBar₀)).1 - val_v yBar₀‖ ≤
      (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) + 1) * energyNorm D_ρh yBar₀ :=
  variableOp_fem_error_bound_abstract val_v hD hDsym Y_h hP_mem hP_H hP_D yBar₀

end VariableEnergyRegularization

/-! ### 3. `L²(Ω)` Regularization, BiLaplace Problem, and Coupled Mixed / Schur Systems
(Sections 3.3 & 3.4) -/

section L2RegularizationAndMixedSystem

section L2ControlForm

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (mu : Measure E) (Omega : Opens E)
local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)

/-- BiLaplace operator `S = B* B` in `u = -Δ y` coordinates on `L²(Ω)` (`c₁^S = c₂^S = 1`). -/
def l2ControlOperator : L2Ω →L[ℝ] StrongDual ℝ L2Ω := innerSL ℝ

/-- Evaluation of `l2ControlOperator`. -/
@[simp]
theorem l2ControlOperator_apply (u v : L2Ω) : l2ControlOperator mu Omega u v = ⟪u, v⟫_ℝ := by
  unfold l2ControlOperator; rfl

/-- Symmetry of `l2ControlOperator`. -/
theorem l2ControlOperator_symm (u v : L2Ω) :
    l2ControlOperator mu Omega u v = l2ControlOperator mu Omega v u := by
  rw [l2ControlOperator_apply, l2ControlOperator_apply, real_inner_comm]

/-- Exact coercivity `1 * ‖u‖ * ‖u‖ ≤ l2ControlOperator u u` (`c₁^S = 1`, L2546). -/
theorem isCoercive_l2ControlOperator : IsCoercive (l2ControlOperator mu Omega) :=
  ⟨1, one_pos, fun u ↦ by rw [l2ControlOperator_apply, real_inner_self_eq_norm_sq]; linarith⟩

/-- Energy norm identity `energyNorm l2ControlOperator (-Δ y) = ‖Δ y‖_{L²(Ω)}` (L2528). -/
@[simp]
theorem energyNorm_l2ControlOperator (u : L2Ω) :
    energyNorm (l2ControlOperator mu Omega) u = ‖u‖ := by
  rw [energyNorm_def, l2ControlOperator_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg u)]

end L2ControlForm

section GraphSpaceAndMixedVF

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

local notation "W10" => TauCeti.W1p0 mu Omega 2
local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)
local notation "val₀" => TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)
local notation "grad₀" => w1p0GradientL mu Omega
local notation "Δ₀" => dirichletLaplacianOp mu Omega

/-- Continuous inverse `(-Δ)⁻¹ : L²(Ω) →L[ℝ] H¹₀(Ω)` of the weak Dirichlet Laplacian. -/
def dirichletPoissonSolver (hLap : IsCoercive Δ₀) : L2Ω →L[ℝ] W10 :=
  hLap.solutionOfFunctional.comp (val₀).gelfandDual

/-- Weak Poisson equation `-Δ (dirichletPoissonSolver hLap u) = ι_Y.gelfandDual u`. -/
@[simp]
theorem dirichletLaplacianOp_dirichletPoissonSolver (hLap : IsCoercive Δ₀) (u : L2Ω) :
    Δ₀ (dirichletPoissonSolver hLap u) = (val₀).gelfandDual u := by
  ext v; exact hLap.apply_solutionOfFunctional_eq ((val₀).gelfandDual u) v

/-- Injectivity of `dirichletPoissonSolver hLap : L²(Ω) →L[ℝ] H¹₀(Ω)`. -/
theorem dirichletPoissonSolver_injective (hLap : IsCoercive Δ₀) :
    Function.Injective (dirichletPoissonSolver hLap) := by
  intro u₁ u₂ h12
  have hg : (val₀).gelfandDual u₁ = (val₀).gelfandDual u₂ := by
    rw [← dirichletLaplacianOp_dirichletPoissonSolver hLap u₁,
      ← dirichletLaplacianOp_dirichletPoissonSolver hLap u₂, h12]
  exact ContinuousLinearMap.gelfandDual_injective val₀ (w1p0_valueL_denseRange mu Omega) hg

/-- The graph subspace `H¹₀(Ω, Δ) = {y ∈ H¹₀(Ω) : -Δ y ∈ L²(Ω)}` (Section 3.3, L2521). -/
def h10DeltaSubmodule (hLap : IsCoercive Δ₀) : Submodule ℝ W10 :=
  LinearMap.range (dirichletPoissonSolver hLap).toLinearMap

/-- Membership in `h10DeltaSubmodule`: `y ∈ H¹₀(Ω, Δ)` iff
`∃ u ∈ L²(Ω), -Δ y = ι_Y.gelfandDual u`. -/
theorem mem_h10DeltaSubmodule_iff (hLap : IsCoercive Δ₀) (y : W10) :
    y ∈ h10DeltaSubmodule hLap ↔ ∃ u : L2Ω, Δ₀ y = (val₀).gelfandDual u := by
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, dirichletLaplacianOp_dirichletPoissonSolver hLap u⟩
  · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩; symm
    exact hLap.eq_solutionOfFunctional (fun v ↦ by rw [hu]; rfl)

/-- Helper membership lemma `dirichletPoissonSolver hLap u ∈ h10DeltaSubmodule hLap`. -/
theorem dirichletPoissonSolver_mem_h10DeltaSubmodule (hLap : IsCoercive Δ₀) (u : L2Ω) :
    dirichletPoissonSolver hLap u ∈ h10DeltaSubmodule hLap :=
  ⟨u, rfl⟩

/-- Linear isomorphism `B = -Δ : H¹₀(Ω, Δ) ≃ₗ[ℝ] L²(Ω)` (L2524–2530). -/
def h10DeltaNegLapEquiv (hLap : IsCoercive Δ₀) : h10DeltaSubmodule hLap ≃ₗ[ℝ] L2Ω :=
  (LinearEquiv.ofInjective (dirichletPoissonSolver hLap).toLinearMap
    (dirichletPoissonSolver_injective hLap)).symm

/-- Applying `h10DeltaNegLapEquiv` to `dirichletPoissonSolver hLap u` recovers `u = -Δ y`. -/
@[simp]
theorem h10DeltaNegLapEquiv_solver (hLap : IsCoercive Δ₀) (u : L2Ω) :
    h10DeltaNegLapEquiv hLap
      (⟨dirichletPoissonSolver hLap u, dirichletPoissonSolver_mem_h10DeltaSubmodule hLap u⟩ :
        h10DeltaSubmodule hLap) = u := by
  unfold h10DeltaNegLapEquiv; exact LinearEquiv.symm_apply_apply _ u

/-- Underlying `H¹₀(Ω)` element of `(h10DeltaNegLapEquiv hLap).symm u` is `(-Δ)⁻¹ u`. -/
@[simp]
theorem h10DeltaNegLapEquiv_symm_coe (hLap : IsCoercive Δ₀) (u : L2Ω) :
    ((h10DeltaNegLapEquiv hLap).symm u : W10) = dirichletPoissonSolver hLap u := by
  unfold h10DeltaNegLapEquiv; rfl

/-- Applying `dirichletPoissonSolver hLap` to `h10DeltaNegLapEquiv hLap y` recovers `y.1`. -/
@[simp]
theorem dirichletPoissonSolver_h10DeltaNegLapEquiv (hLap : IsCoercive Δ₀)
    (y : h10DeltaSubmodule hLap) :
    dirichletPoissonSolver hLap (h10DeltaNegLapEquiv hLap y) = y.1 := by
  rw [← h10DeltaNegLapEquiv_symm_coe hLap, LinearEquiv.symm_apply_apply]

/-- Weak Laplacian identity `dirichletLaplacianOp y = ι_Y.gelfandDual (h10DeltaNegLapEquiv y)`. -/
theorem dirichletLaplacianOp_eq_h10DeltaNegLapEquiv (hLap : IsCoercive Δ₀)
    (y : h10DeltaSubmodule hLap) :
    Δ₀ y.1 = (val₀).gelfandDual (h10DeltaNegLapEquiv hLap y) := by
  rw [← dirichletPoissonSolver_h10DeltaNegLapEquiv hLap y,
    dirichletLaplacianOp_dirichletPoissonSolver]

/-- Continuous map `ι_Δ : L²(Ω) →L[ℝ] L²(Ω)` sending `u = -Δ y` to `value ((-Δ)⁻¹ u)`. -/
def poissonL2ToStateL2 (hLap : IsCoercive Δ₀) : L2Ω →L[ℝ] L2Ω :=
  (val₀).comp (dirichletPoissonSolver hLap)

/-- Evaluation of `poissonL2ToStateL2`. -/
@[simp]
theorem poissonL2ToStateL2_apply (hLap : IsCoercive Δ₀) (u : L2Ω) :
    poissonL2ToStateL2 hLap u = val₀ (dirichletPoissonSolver hLap u) := by
  unfold poissonL2ToStateL2; rfl

/-- Unique weak solution `y_ρ ∈ H¹₀(Ω, Δ)` of Eq. (3.12). -/
def poissonL2State (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ) (yBar : L2Ω) :
    h10DeltaSubmodule hLap :=
  (h10DeltaNegLapEquiv hLap).symm (stateSolution (poissonL2ToStateL2 hLap)
    (l2ControlOperator mu Omega) (isCoercive_l2ControlOperator mu Omega) ρ hρ yBar)

/-- Applying `h10DeltaNegLapEquiv` to `poissonL2State` yields the `L²` control `u_ρ = -Δ y_ρ`. -/
@[simp]
theorem h10DeltaNegLapEquiv_poissonL2State (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ)
    (yBar : L2Ω) :
    h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ yBar) =
      stateSolution (poissonL2ToStateL2 hLap) (l2ControlOperator mu Omega)
        (isCoercive_l2ControlOperator mu Omega) ρ hρ yBar := by
  unfold poissonL2State; exact LinearEquiv.apply_symm_apply _ _

/-- Underlying `H¹₀(Ω)` element of `poissonL2State`. -/
theorem poissonL2State_coe (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ) (yBar : L2Ω) :
    (poissonL2State hLap ρ hρ yBar : W10) =
      dirichletPoissonSolver hLap (stateSolution (poissonL2ToStateL2 hLap)
        (l2ControlOperator mu Omega) (isCoercive_l2ControlOperator mu Omega) ρ hρ yBar) := by
  unfold poissonL2State; exact h10DeltaNegLapEquiv_symm_coe hLap _

/-- BiLaplace variational equation Eq. (3.12) for `poissonL2State`. -/
theorem poissonL2State_vf (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ) (yBar : L2Ω)
    (y : h10DeltaSubmodule hLap) :
    ⟪val₀ (poissonL2State hLap ρ hρ yBar).1, val₀ y.1⟫_ℝ +
      ρ * ⟪h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ yBar),
        h10DeltaNegLapEquiv hLap y⟫_ℝ = ⟪yBar, val₀ y.1⟫_ℝ := by
  have hvf := stateSolution_vf (poissonL2ToStateL2 hLap) (l2ControlOperator mu Omega)
    (isCoercive_l2ControlOperator mu Omega) ρ hρ yBar (h10DeltaNegLapEquiv hLap y)
  rw [h10DeltaNegLapEquiv_poissonL2State, poissonL2State_coe]
  have hy : val₀ y.1 = poissonL2ToStateL2 hLap (h10DeltaNegLapEquiv hLap y) := by
    simp only [poissonL2ToStateL2_apply, dirichletPoissonSolver_h10DeltaNegLapEquiv]
  rw [hy]
  simpa only [poissonL2ToStateL2_apply, l2ControlOperator_apply] using hvf

/-- Existence and uniqueness for the BiLaplace problem Eq. (3.12). -/
theorem existsUnique_poissonL2State (hLap : IsCoercive Δ₀) (ρ : ℝ) (hρ : 0 < ρ) (yBar : L2Ω) :
    ∃! y_ρ : h10DeltaSubmodule hLap, ∀ y : h10DeltaSubmodule hLap,
      ⟪val₀ y_ρ.1, val₀ y.1⟫_ℝ +
        ρ * ⟪h10DeltaNegLapEquiv hLap y_ρ, h10DeltaNegLapEquiv hLap y⟫_ℝ =
        ⟪yBar, val₀ y.1⟫_ℝ := by
  refine ⟨poissonL2State hLap ρ hρ yBar, poissonL2State_vf hLap ρ hρ yBar, fun y_ρ hy ↦ ?_⟩
  apply (h10DeltaNegLapEquiv hLap).injective
  rw [h10DeltaNegLapEquiv_poissonL2State]
  refine eq_stateSolution (poissonL2ToStateL2 hLap) (l2ControlOperator mu Omega)
    (isCoercive_l2ControlOperator mu Omega) ρ hρ (fun u ↦ ?_)
  have hyu := hy ((h10DeltaNegLapEquiv hLap).symm u)
  rw [LinearEquiv.apply_symm_apply, h10DeltaNegLapEquiv_symm_coe] at hyu
  simpa only [poissonL2ToStateL2_apply, l2ControlOperator_apply,
    dirichletPoissonSolver_h10DeltaNegLapEquiv] using hyu

/-- Regularization error bounds for `L²`-regularized Poisson control (L2574–2588). -/
theorem poissonL2_regularization_bounds (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ yBar : L2Ω, ‖val₀ (poissonL2State hLap ρ hρ yBar).1 - yBar‖ ≤ ‖yBar‖) ∧
    (∀ yBar₀ : h10DeltaSubmodule hLap,
      ‖val₀ (poissonL2State hLap ρ hρ (val₀ yBar₀.1)).1 - val₀ yBar₀.1‖ ≤
        ρ ^ (1 / 2 : ℝ) * ‖h10DeltaNegLapEquiv hLap yBar₀‖ ∧
      ‖h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ (val₀ yBar₀.1) - yBar₀)‖ ≤
        ‖h10DeltaNegLapEquiv hLap yBar₀‖) := by
  refine ⟨fun yBar ↦ ?_, fun yBar₀ ↦ ?_⟩
  · rw [poissonL2State_coe]
    simpa only [poissonL2ToStateL2_apply] using norm_stateSolution_sub_le
      (poissonL2ToStateL2 hLap) (isCoercive_l2ControlOperator mu Omega) hρ yBar
  · set uBar := h10DeltaNegLapEquiv hLap yBar₀
    have hyBar : val₀ yBar₀.1 = poissonL2ToStateL2 hLap uBar := by
      simp only [poissonL2ToStateL2_apply, uBar, dirichletPoissonSolver_h10DeltaNegLapEquiv]
    have h1 := norm_stateSolution_sub_le_rpow_mul_energyNorm (poissonL2ToStateL2 hLap)
      (isCoercive_l2ControlOperator mu Omega) (l2ControlOperator_symm mu Omega) hρ uBar
    have h2 := energyNorm_stateSolution_sub_le (poissonL2ToStateL2 hLap)
      (isCoercive_l2ControlOperator mu Omega) (l2ControlOperator_symm mu Omega) hρ uBar
    simp only [energyNorm_l2ControlOperator] at h1 h2
    exact ⟨by rw [poissonL2State_coe, hyBar]; simpa only [poissonL2ToStateL2_apply] using h1,
      by rw [map_sub, h10DeltaNegLapEquiv_poissonL2State, hyBar]; exact h2⟩

/-- Coupled `H¹₀(Ω) × H¹₀(Ω)` mixed formulation Eq. (3.15)
(L2663–2669). -/
def IsCoupledBiLaplaceSolution (ρ : ℝ) (yBar : L2Ω) (p_ρ y_ρ : W10) : Prop :=
  (∀ q : W10, (1 / ρ) * ⟪val₀ p_ρ, val₀ q⟫_ℝ + ⟪grad₀ y_ρ, grad₀ q⟫_ℝ = 0) ∧
  (∀ y : W10, ⟪grad₀ p_ρ, grad₀ y⟫_ℝ = ⟪val₀ y_ρ - yBar, val₀ y⟫_ℝ)

private lemma valueL_adjoint_poissonL2State (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar : L2Ω) :
    val₀ (dirichletPoissonSolver hLap (val₀ (poissonL2State hLap ρ hρ yBar).1 - yBar)) =
      (-ρ) • h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ yBar) := by
  set y_sol := poissonL2State hLap ρ hρ yBar
  set p_sol := dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar)
  apply ext_inner_right ℝ
  intro v
  let z : h10DeltaSubmodule hLap :=
    ⟨dirichletPoissonSolver hLap v, dirichletPoissonSolver_mem_h10DeltaSubmodule hLap v⟩
  have hvf := poissonL2State_vf hLap ρ hρ yBar z
  rw [h10DeltaNegLapEquiv_solver] at hvf
  have hL : Δ₀ z.1 p_sol = ⟪v, val₀ p_sol⟫_ℝ := by
    rw [dirichletLaplacianOp_dirichletPoissonSolver, ContinuousLinearMap.gelfandDual_apply]
  have hR : Δ₀ p_sol z.1 = ⟪val₀ y_sol.1 - yBar, val₀ z.1⟫_ℝ := by
    rw [dirichletLaplacianOp_dirichletPoissonSolver, ContinuousLinearMap.gelfandDual_apply]
  have h1 : ⟪val₀ p_sol, v⟫_ℝ = ⟪val₀ y_sol.1, val₀ z.1⟫_ℝ - ⟪yBar, val₀ z.1⟫_ℝ :=
    (real_inner_comm _ _).trans <| hL.symm.trans <|
      (dirichletLaplacianOp_symm mu Omega z.1 p_sol).trans <| hR.trans (inner_sub_left _ _ _)
  have h2 : ⟪(-ρ) • h10DeltaNegLapEquiv hLap y_sol, v⟫_ℝ =
      (-ρ) * ⟪h10DeltaNegLapEquiv hLap y_sol, v⟫_ℝ := real_inner_smul_left _ _ _
  linarith

private lemma isCoupledBiLaplaceSolution_mp (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar : L2Ω) (p_ρ y_ρ : W10) (hsol : IsCoupledBiLaplaceSolution ρ yBar p_ρ y_ρ) :
    y_ρ = (poissonL2State hLap ρ hρ yBar).1 ∧
      val₀ p_ρ = (-ρ) • h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ yBar) := by
  rcases hsol with ⟨heq1, heq2⟩
  have hLap_y : Δ₀ y_ρ = (val₀).gelfandDual ((-(1 / ρ)) • val₀ p_ρ) := by
    ext q
    have hL : Δ₀ y_ρ q = ⟪grad₀ y_ρ, grad₀ q⟫_ℝ := dirichletLaplacianOp_apply mu Omega y_ρ q
    have hR : (val₀).gelfandDual ((-(1 / ρ)) • val₀ p_ρ) q =
        (-(1 / ρ)) * ⟪val₀ p_ρ, val₀ q⟫_ℝ :=
      (ContinuousLinearMap.gelfandDual_apply _ _ _).trans (real_inner_smul_left _ _ _)
    linarith [heq1 q]
  let y_sub : h10DeltaSubmodule hLap :=
    ⟨y_ρ, (mem_h10DeltaSubmodule_iff hLap y_ρ).mpr ⟨(-(1 / ρ)) • val₀ p_ρ, hLap_y⟩⟩
  have hu_eq : h10DeltaNegLapEquiv hLap y_sub = (-(1 / ρ)) • val₀ p_ρ :=
    ContinuousLinearMap.gelfandDual_injective val₀ (w1p0_valueL_denseRange mu Omega)
      ((dirichletLaplacianOp_eq_h10DeltaNegLapEquiv hLap y_sub).symm.trans hLap_y)
  have hvf : ∀ y : h10DeltaSubmodule hLap,
      ⟪val₀ y_sub.1, val₀ y.1⟫_ℝ +
        ρ * ⟪h10DeltaNegLapEquiv hLap y_sub, h10DeltaNegLapEquiv hLap y⟫_ℝ =
        ⟪yBar, val₀ y.1⟫_ℝ := fun y ↦ by
    have hpy : ⟪grad₀ p_ρ, grad₀ y.1⟫_ℝ = ⟪val₀ y_ρ, val₀ y.1⟫_ℝ - ⟪yBar, val₀ y.1⟫_ℝ :=
      (heq2 y.1).trans (inner_sub_left _ _ _)
    have hsym : ⟪grad₀ p_ρ, grad₀ y.1⟫_ℝ = ⟪h10DeltaNegLapEquiv hLap y, val₀ p_ρ⟫_ℝ :=
      (real_inner_comm _ _).trans <| (dirichletLaplacianOp_apply mu Omega y.1 p_ρ).symm.trans <|
        (congrArg (fun f : StrongDual ℝ W10 ↦ f p_ρ)
          (dirichletLaplacianOp_eq_h10DeltaNegLapEquiv hLap y)).trans
          (ContinuousLinearMap.gelfandDual_apply _ _ _)
    have hterm : ⟪h10DeltaNegLapEquiv hLap y_sub, h10DeltaNegLapEquiv hLap y⟫_ℝ =
        (-(1 / ρ)) * ⟪h10DeltaNegLapEquiv hLap y, val₀ p_ρ⟫_ℝ :=
      (congrArg (fun u ↦ ⟪u, h10DeltaNegLapEquiv hLap y⟫_ℝ) hu_eq).trans <|
        (real_inner_smul_left _ _ _).trans
          (congrArg ((-(1 / ρ)) * ·) (real_inner_comm _ _))
    have hρ_c : ρ * (-(1 / ρ) * ⟪h10DeltaNegLapEquiv hLap y, val₀ p_ρ⟫_ℝ) =
        -⟪h10DeltaNegLapEquiv hLap y, val₀ p_ρ⟫_ℝ := by field_simp [hρ.ne']
    have hsub1 : val₀ y_sub.1 = val₀ y_ρ := rfl
    rw [hsub1, hterm, hρ_c]
    linarith
  have hy_sol : y_sub = poissonL2State hLap ρ hρ yBar :=
    (existsUnique_poissonL2State hLap ρ hρ yBar).unique hvf (poissonL2State_vf hLap ρ hρ yBar)
  refine ⟨congrArg Subtype.val hy_sol, ?_⟩
  rw [← hy_sol, hu_eq, smul_smul]
  have hc : (-ρ) * (-(1 / ρ)) = 1 := by field_simp [hρ.ne']
  rw [hc, one_smul]

private lemma isCoupledBiLaplaceSolution_mpr (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar : L2Ω) (p_ρ y_ρ : W10)
    (hsol : y_ρ = (poissonL2State hLap ρ hρ yBar).1 ∧
      val₀ p_ρ = (-ρ) • h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ yBar)) :
    IsCoupledBiLaplaceSolution ρ yBar p_ρ y_ρ := by
  rcases hsol with ⟨rfl, hp_val⟩
  let y_sol := poissonL2State hLap ρ hρ yBar
  let u_sol := h10DeltaNegLapEquiv hLap y_sol
  constructor
  · intro q
    have hq : ⟪grad₀ y_sol.1, grad₀ q⟫_ℝ = ⟪u_sol, val₀ q⟫_ℝ :=
      (dirichletLaplacianOp_apply mu Omega y_sol.1 q).symm.trans <|
        (congrArg (fun f : StrongDual ℝ W10 ↦ f q)
          (dirichletLaplacianOp_eq_h10DeltaNegLapEquiv hLap y_sol)).trans
          (ContinuousLinearMap.gelfandDual_apply _ _ _)
    have hpq : ⟪val₀ p_ρ, val₀ q⟫_ℝ = (-ρ) * ⟪u_sol, val₀ q⟫_ℝ :=
      (congrArg (fun u ↦ ⟪u, val₀ q⟫_ℝ) hp_val).trans (real_inner_smul_left _ _ _)
    have hc : (1 / ρ) * (-ρ * ⟪u_sol, val₀ q⟫_ℝ) = -⟪u_sol, val₀ q⟫_ℝ := by field_simp [hρ.ne']
    rw [hpq, hc, hq]
    ring
  · intro y
    have hp_eq : p_ρ = dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar) :=
      w1p0_valueL_injective mu Omega
        (hp_val.trans (valueL_adjoint_poissonL2State hLap hρ yBar).symm)
    rw [hp_eq, ← dirichletLaplacianOp_apply mu Omega,
      dirichletLaplacianOp_dirichletPoissonSolver, ContinuousLinearMap.gelfandDual_apply]

/-- Equivalence between the coupled `H¹₀(Ω) × H¹₀(Ω)` mixed system
Eq. (3.15) and the BiLaplace problem Eq. (3.12)
(L2648–2670). -/
theorem isCoupledBiLaplaceSolution_iff (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ) (yBar : L2Ω)
    (p_ρ y_ρ : W10) :
    IsCoupledBiLaplaceSolution ρ yBar p_ρ y_ρ ↔
      y_ρ = (poissonL2State hLap ρ hρ yBar).1 ∧
      val₀ p_ρ = (-ρ) • h10DeltaNegLapEquiv hLap (poissonL2State hLap ρ hρ yBar) :=
  ⟨isCoupledBiLaplaceSolution_mp hLap hρ yBar p_ρ y_ρ,
    isCoupledBiLaplaceSolution_mpr hLap hρ yBar p_ρ y_ρ⟩

/-- Existence and uniqueness of the coupled `H¹₀(Ω) × H¹₀(Ω)` mixed solution `(p_ρ, y_ρ)`. -/
theorem existsUnique_coupledBiLaplaceSolution (hLap : IsCoercive Δ₀) {ρ : ℝ} (hρ : 0 < ρ)
    (yBar : L2Ω) : ∃! py : W10 × W10, IsCoupledBiLaplaceSolution ρ yBar py.1 py.2 := by
  let y_sol := poissonL2State hLap ρ hρ yBar
  let p_sol := dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar)
  have hp_val := valueL_adjoint_poissonL2State hLap hρ yBar
  refine ⟨(p_sol, y_sol.1), (isCoupledBiLaplaceSolution_iff hLap hρ yBar p_sol y_sol.1).mpr
    ⟨rfl, hp_val⟩, ?_⟩
  rintro ⟨p', y'⟩ hpy
  obtain ⟨hy', hp'⟩ := (isCoupledBiLaplaceSolution_iff hLap hρ yBar p' y').mp hpy
  exact Prod.ext (w1p0_valueL_injective mu Omega (hp'.trans hp_val.symm)) hy'

end GraphSpaceAndMixedVF

section DiscreteSchurComplement

/-- Equivalence between the discrete coupled block system (L2680–2699 & L2741–2760)
`(M_inv_ρ *ᵥ p + K_h *ᵥ y = 0, -K_h *ᵥ p + M_h *ᵥ y = yBar_h)` and the Schur complement system
`(M_h + K_h * M_inv_ρ⁻¹ * K_h) *ᵥ y = yBar_h` with `p = -M_inv_ρ⁻¹ *ᵥ (K_h *ᵥ y)` (L2701–2704 &
L2770–2773). -/
theorem discreteBlockSystem_iff_schur {M : ℕ}
    (M_inv_ρ M_h K_h : Matrix (Fin M) (Fin M) ℝ) (hM : IsUnit M_inv_ρ.det)
    (yBar_h p y : Fin M → ℝ) :
    (M_inv_ρ *ᵥ p + K_h *ᵥ y = 0 ∧ -(K_h *ᵥ p) + M_h *ᵥ y = yBar_h) ↔
      (M_h + K_h * M_inv_ρ⁻¹ * K_h) *ᵥ y = yBar_h ∧ p = -(M_inv_ρ⁻¹ *ᵥ (K_h *ᵥ y)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hp : p = -(M_inv_ρ⁻¹ *ᵥ (K_h *ᵥ y)) := by
      have hp0 := congrArg (M_inv_ρ⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left h1)
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
        Matrix.mulVec_neg] at hp0
    have hk : (K_h * M_inv_ρ⁻¹ * K_h) *ᵥ y = -(K_h *ᵥ p) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_neg, neg_neg]
    exact ⟨by rw [Matrix.add_mulVec, hk, add_comm, h2], hp⟩
  · rintro ⟨hschur, rfl⟩
    exact ⟨by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
        Matrix.one_mulVec, neg_add_cancel],
      by rw [Matrix.mulVec_neg, neg_neg, ← hschur, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, add_comm]⟩

/-- Specialization to constant `L²` regularization `M_inv_ρ = (1 / ρ) • M_h` (`ρ > 0`,
L2680–2704). -/
theorem discreteConstantL2System_iff_schur {M : ℕ}
    (M_h K_h : Matrix (Fin M) (Fin M) ℝ) (hM : IsUnit M_h.det)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar_h p y : Fin M → ℝ) :
    (((1 / ρ) • M_h) *ᵥ p + K_h *ᵥ y = 0 ∧ -(K_h *ᵥ p) + M_h *ᵥ y = yBar_h) ↔
      (M_h + ρ • (K_h * M_h⁻¹ * K_h)) *ᵥ y = yBar_h ∧ p = -ρ • (M_h⁻¹ *ᵥ (K_h *ᵥ y)) := by
  have hdet_scaled : IsUnit (((1 / ρ) • M_h).det) := by
    rw [Matrix.det_smul]; exact ((Ne.isUnit (one_div_ne_zero hρ.ne')).pow _).mul hM
  have hinv_scaled : ((1 / ρ) • M_h)⁻¹ = ρ • M_h⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_cancel hρ.ne', one_smul,
      Matrix.mul_nonsing_inv _ hM])
  rw [discreteBlockSystem_iff_schur ((1 / ρ) • M_h) M_h K_h hdet_scaled yBar_h p y,
    hinv_scaled, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, neg_smul]

end DiscreteSchurComplement

section VariableL2Op

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} {Omega : Opens E}

local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)

private lemma memLp_weight_mul {w : E → ℝ} {w_max : ℝ}
    (hw_meas : AEStronglyMeasurable w (mu.restrict (Omega : Set E)))
    (hw_bound : ∀ x ∈ (Omega : Set E), |w x| ≤ w_max) (hw_max : 0 ≤ w_max) (u : L2Ω) :
    MemLp (fun x ↦ w x * u x) 2 (mu.restrict (Omega : Set E)) := by
  refine ((Lp.memLp u).const_mul w_max).mono (hw_meas.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_max]
  exact mul_le_mul_of_nonneg_right (hw_bound x hx) (abs_nonneg _)

/-- Bounded linear multiplication operator `u ↦ w · u` on `L²(Ω)` for an essentially bounded
measurable weight `w` on `Ω`. -/
def lpMulWeight {w : E → ℝ} {w_max : ℝ}
    (hw_meas : AEStronglyMeasurable w (mu.restrict (Omega : Set E)))
    (hw_bound : ∀ x ∈ (Omega : Set E), |w x| ≤ w_max) (hw_max : 0 ≤ w_max) :
    L2Ω →L[ℝ] L2Ω :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_weight_mul hw_meas hw_bound hw_max u).toLp (fun x ↦ w x * u x)
      map_add' := fun u v ↦ by
        rw [← (memLp_weight_mul hw_meas hw_bound hw_max u).toLp_add
          (memLp_weight_mul hw_meas hw_bound hw_max v), MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [Pi.add_apply, hx, mul_add]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← (memLp_weight_mul hw_meas hw_bound hw_max u).toLp_const_smul c,
          MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [Pi.smul_apply, smul_eq_mul, hx]; ring }
    w_max fun u ↦ by
      change ‖(memLp_weight_mul hw_meas hw_bound hw_max u).toLp (fun x ↦ w x * u x)‖ ≤ w_max * ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hw_max, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_lt_top.ne) ?_
      have hle : eLpNorm (fun x ↦ w x * u x) 2 (mu.restrict (Omega : Set E)) ≤
          eLpNorm (w_max • (u : E → ℝ)) 2 (mu.restrict (Omega : Set E)) := by
        refine eLpNorm_mono_ae (hw_meas.mul (Lp.aestronglyMeasurable u)) ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_max]
        exact mul_le_mul_of_nonneg_right (hw_bound x hx) (abs_nonneg _)
      exact hle.trans_eq <| by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hw_max]

/-- Almost-everywhere evaluation of `lpMulWeight`. -/
theorem lpMulWeight_ae {w : E → ℝ} {w_max : ℝ}
    (hw_meas : AEStronglyMeasurable w (mu.restrict (Omega : Set E)))
    (hw_bound : ∀ x ∈ (Omega : Set E), |w x| ≤ w_max) (hw_max : 0 ≤ w_max) (u : L2Ω) :
    (lpMulWeight hw_meas hw_bound hw_max u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)]
      fun x ↦ w x * u x :=
  (memLp_weight_mul hw_meas hw_bound hw_max u).coeFn_toLp

private lemma lpMulWeight_inner {w : E → ℝ} {w_max : ℝ}
    (hw_meas : AEStronglyMeasurable w (mu.restrict (Omega : Set E)))
    (hw_bound : ∀ x ∈ (Omega : Set E), |w x| ≤ w_max) (hw_max : 0 ≤ w_max) (u v : L2Ω) :
    ⟪lpMulWeight hw_meas hw_bound hw_max u, v⟫_ℝ =
      ∫ x in (Omega : Set E), w x * (u x * v x) ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpMulWeight_ae hw_meas hw_bound hw_max u] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx]; ring

/-- Variable `L²(Ω)` control-weight operator `D_{ρ_h} : L²(Ω) →L[ℝ] (L²(Ω))*` induced by a
bounded positive regularization function `ρ_fn` on `Ω` (Section 3.4, L2711–2722). -/
def variableL2ControlOperator {ρ_fn : E → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_nonneg : ∀ x ∈ (Omega : Set E), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) :
    L2Ω →L[ℝ] StrongDual ℝ L2Ω :=
  (innerSL ℝ).comp (lpMulWeight hρ_meas
    (fun x hx ↦ (abs_of_nonneg (hρ_nonneg x hx)).symm ▸ hρ_upper x hx) hmax)

/-- Integral evaluation `⟨D_{ρ_h} u, v⟩ = ∫_Ω ρ_fn(x) u(x) v(x) dx`. -/
@[simp]
theorem variableL2ControlOperator_apply {ρ_fn : E → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_nonneg : ∀ x ∈ (Omega : Set E), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) (u v : L2Ω) :
    variableL2ControlOperator hρ_meas hρ_nonneg hρ_upper hmax u v =
      ∫ x in (Omega : Set E), ρ_fn x * (u x * v x) ∂mu := by
  rw [variableL2ControlOperator, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  exact lpMulWeight_inner hρ_meas
    (fun x hx ↦ (abs_of_nonneg (hρ_nonneg x hx)).symm ▸ hρ_upper x hx) hmax u v

/-- Symmetry of `variableL2ControlOperator`. -/
theorem variableL2ControlOperator_symm {ρ_fn : E → ℝ} {ρ_max : ℝ}
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_nonneg : ∀ x ∈ (Omega : Set E), 0 ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (hmax : 0 ≤ ρ_max) (u v : L2Ω) :
    variableL2ControlOperator hρ_meas hρ_nonneg hρ_upper hmax u v =
      variableL2ControlOperator hρ_meas hρ_nonneg hρ_upper hmax v u := by
  simp only [variableL2ControlOperator_apply]
  refine integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Coercivity of `variableL2ControlOperator` when `0 < ρ_min ≤ ρ_fn x ≤ ρ_max` on `Ω`. -/
theorem isCoercive_variableL2ControlOperator {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) :
    IsCoercive (variableL2ControlOperator hρ_meas
      (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle)) := by
  refine ⟨ρ_min, hmin, fun u ↦ ?_⟩
  rw [variableL2ControlOperator_apply]
  have hnorm : ‖u‖ ^ 2 = ∫ x in (Omega : Set E), u x * u x ∂mu := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
  have hint_l : IntegrableOn (fun x ↦ ρ_min * (u x * u x)) (Omega : Set E) mu :=
    ((Lp.memLp u).integrable_sq.const_mul ρ_min).congr (.of_forall fun x ↦ by simp [sq])
  have hint_r : IntegrableOn (fun x ↦ ρ_fn x * (u x * u x)) (Omega : Set E) mu := by
    have hb : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max :=
      fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx
    refine (L2.integrable_inner (𝕜 := ℝ)
      (lpMulWeight hρ_meas hb (hmin.le.trans hle) u) u).congr ?_
    filter_upwards [lpMulWeight_ae hρ_meas hb (hmin.le.trans hle) u] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]; ring
  have hle_int : ∫ x in (Omega : Set E), ρ_min * (u x * u x) ∂mu ≤
      ∫ x in (Omega : Set E), ρ_fn x * (u x * u x) ∂mu := by
    refine integral_mono_ae hint_l hint_r ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hρ_lower x hx) (mul_self_nonneg _)
  calc ρ_min * ‖u‖ * ‖u‖ = ρ_min * ‖u‖ ^ 2 := by ring
    _ = ∫ x in (Omega : Set E), ρ_min * (u x * u x) ∂mu := by rw [hnorm, ← integral_const_mul]
    _ ≤ ∫ x in (Omega : Set E), ρ_fn x * (u x * u x) ∂mu := hle_int

private lemma lpMulWeight_inv_cancel {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hmax : 0 ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hw_bound : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max)
    (hw_inv_meas : AEStronglyMeasurable (fun x ↦ (ρ_fn x)⁻¹) (mu.restrict (Omega : Set E)))
    (hw_inv_bound : ∀ x ∈ (Omega : Set E), |(ρ_fn x)⁻¹| ≤ ρ_min⁻¹) :
    (∀ u : L2Ω, lpMulWeight hρ_meas hw_bound hmax
      (lpMulWeight hw_inv_meas hw_inv_bound (inv_nonneg.mpr hmin.le) u) = u) ∧
    (∀ u : L2Ω, lpMulWeight hw_inv_meas hw_inv_bound (inv_nonneg.mpr hmin.le)
      (lpMulWeight hρ_meas hw_bound hmax u) = u) := by
  refine ⟨fun u ↦ Lp.ext ?_, fun u ↦ Lp.ext ?_⟩
  · filter_upwards [lpMulWeight_ae hρ_meas hw_bound hmax _,
      lpMulWeight_ae hw_inv_meas hw_inv_bound (inv_nonneg.mpr hmin.le) u,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx1 hx2 hxΩ
    rw [hx1, hx2, ← mul_assoc, mul_inv_cancel₀ (hmin.trans_le (hρ_lower x hxΩ)).ne', one_mul]
  · filter_upwards [lpMulWeight_ae hw_inv_meas hw_inv_bound (inv_nonneg.mpr hmin.le) _,
      lpMulWeight_ae hρ_meas hw_bound hmax u,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx1 hx2 hxΩ
    rw [hx1, hx2, ← mul_assoc, inv_mul_cancel₀ (hmin.trans_le (hρ_lower x hxΩ)).ne', one_mul]

private lemma lpMulWeight_inv_neg_fwd_inner {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hmax : 0 ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hw_bound : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max)
    (hw_inv_meas : AEStronglyMeasurable (fun x ↦ (ρ_fn x)⁻¹) (mu.restrict (Omega : Set E)))
    (hw_inv_bound : ∀ x ∈ (Omega : Set E), |(ρ_fn x)⁻¹| ≤ ρ_min⁻¹)
    {p u q : L2Ω} (hp : p = -(lpMulWeight hρ_meas hw_bound hmax u)) :
    ∫ x in (Omega : Set E), (ρ_fn x)⁻¹ * (p x * q x) ∂mu = -⟪u, q⟫_ℝ := by
  have h1 := lpMulWeight_inner hw_inv_meas hw_inv_bound (inv_nonneg.mpr hmin.le) p q
  have h2 := (lpMulWeight_inv_cancel hmin hmax hρ_meas hρ_lower hw_bound hw_inv_meas
    hw_inv_bound).2 u
  rw [← h1, hp, map_neg, h2, inner_neg_left]

private lemma lpMulWeight_fwd_neg_inv_inner {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hmax : 0 ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hw_bound : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max)
    (hw_inv_meas : AEStronglyMeasurable (fun x ↦ (ρ_fn x)⁻¹) (mu.restrict (Omega : Set E)))
    (hw_inv_bound : ∀ x ∈ (Omega : Set E), |(ρ_fn x)⁻¹| ≤ ρ_min⁻¹)
    {u p v : L2Ω} (hu : u = -(lpMulWeight hw_inv_meas hw_inv_bound (inv_nonneg.mpr hmin.le) p)) :
    ∫ x in (Omega : Set E), ρ_fn x * (u x * v x) ∂mu = -⟪p, v⟫_ℝ := by
  have h1 := lpMulWeight_inner hρ_meas hw_bound hmax u v
  have h2 := (lpMulWeight_inv_cancel hmin hmax hρ_meas hρ_lower hw_bound hw_inv_meas
    hw_inv_bound).1 p
  rw [← h1, hu, map_neg, h2, inner_neg_left]

end VariableL2Op

section VariableL2RegularizationAndMixedSystem

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

local notation "W10" => TauCeti.W1p0 mu Omega 2
local notation "L2Ω" => Lp ℝ 2 (mu.restrict Omega)
local notation "val₀" => TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)
local notation "grad₀" => w1p0GradientL mu Omega
local notation "Δ₀" => dirichletLaplacianOp mu Omega

/-- Unique weak solution `y_{ρ_h} ∈ H¹₀(Ω, Δ)` of the variable `L²`-regularized BiLaplace
problem (Section 3.4, L2711–2722). -/
def poissonVariableL2State (hLap : IsCoercive Δ₀) {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) :
    h10DeltaSubmodule hLap :=
  (h10DeltaNegLapEquiv hLap).symm (stateSolution (poissonL2ToStateL2 hLap)
    (variableL2ControlOperator hρ_meas
      (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle))
    (isCoercive_variableL2ControlOperator hmin hle hρ_meas hρ_lower hρ_upper) 1 one_pos yBar)

/-- Applying `h10DeltaNegLapEquiv` to `poissonVariableL2State` recovers `-Δ y_{ρ_h}`. -/
@[simp]
theorem h10DeltaNegLapEquiv_poissonVariableL2State (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) :
    h10DeltaNegLapEquiv hLap
        (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar) =
      stateSolution (poissonL2ToStateL2 hLap)
        (variableL2ControlOperator hρ_meas
          (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle))
        (isCoercive_variableL2ControlOperator hmin hle hρ_meas hρ_lower hρ_upper)
        1 one_pos yBar := by
  unfold poissonVariableL2State; exact LinearEquiv.apply_symm_apply _ _

/-- Underlying `H¹₀(Ω)` element of `poissonVariableL2State`. -/
theorem poissonVariableL2State_coe (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) :
    (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar : W10) =
      dirichletPoissonSolver hLap (stateSolution (poissonL2ToStateL2 hLap)
        (variableL2ControlOperator hρ_meas
          (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle))
        (isCoercive_variableL2ControlOperator hmin hle hρ_meas hρ_lower hρ_upper)
        1 one_pos yBar) := by
  unfold poissonVariableL2State; exact h10DeltaNegLapEquiv_symm_coe hLap _

/-- Variational equation (L2713–2718) satisfied by `poissonVariableL2State` in `H¹₀(Ω, Δ)`. -/
theorem poissonVariableL2State_vf (hLap : IsCoercive Δ₀) {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ}
    (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω)
    (y : h10DeltaSubmodule hLap) :
    ⟪val₀ (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).1,
        val₀ y.1⟫_ℝ +
      ∫ x in (Omega : Set E),
        ρ_fn x * (h10DeltaNegLapEquiv hLap
            (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar) x *
          h10DeltaNegLapEquiv hLap y x) ∂mu =
      ⟪yBar, val₀ y.1⟫_ℝ := by
  have hvf := stateSolution_variableOp_vf (poissonL2ToStateL2 hLap)
    (isCoercive_variableL2ControlOperator hmin hle hρ_meas hρ_lower hρ_upper)
    yBar (h10DeltaNegLapEquiv hLap y)
  have hy : val₀ y.1 = poissonL2ToStateL2 hLap (h10DeltaNegLapEquiv hLap y) := by
    simp only [poissonL2ToStateL2_apply, dirichletPoissonSolver_h10DeltaNegLapEquiv]
  rw [h10DeltaNegLapEquiv_poissonVariableL2State, poissonVariableL2State_coe, hy]
  simpa only [poissonL2ToStateL2_apply, variableL2ControlOperator_apply] using hvf

/-- Existence and uniqueness for the variable `L²`-regularized BiLaplace problem
(Section 3.4, L2711–2718). -/
theorem existsUnique_poissonVariableL2State (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) :
    ∃! y_ρ : h10DeltaSubmodule hLap, ∀ y : h10DeltaSubmodule hLap,
      ⟪val₀ y_ρ.1, val₀ y.1⟫_ℝ +
        ∫ x in (Omega : Set E),
          ρ_fn x * (h10DeltaNegLapEquiv hLap y_ρ x * h10DeltaNegLapEquiv hLap y x) ∂mu =
        ⟪yBar, val₀ y.1⟫_ℝ := by
  refine ⟨poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar,
    poissonVariableL2State_vf hLap hmin hle hρ_meas hρ_lower hρ_upper yBar, fun y' hy' ↦ ?_⟩
  apply (h10DeltaNegLapEquiv hLap).injective
  rw [h10DeltaNegLapEquiv_poissonVariableL2State]
  refine eq_stateSolution (poissonL2ToStateL2 hLap)
    (variableL2ControlOperator hρ_meas
      (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle))
    (isCoercive_variableL2ControlOperator hmin hle hρ_meas hρ_lower hρ_upper)
    1 one_pos fun u ↦ ?_
  have hyu := hy' ((h10DeltaNegLapEquiv hLap).symm u)
  rw [LinearEquiv.apply_symm_apply, h10DeltaNegLapEquiv_symm_coe] at hyu
  simpa only [one_mul, poissonL2ToStateL2_apply, variableL2ControlOperator_apply,
    dirichletPoissonSolver_h10DeltaNegLapEquiv] using hyu

/-- Regularization error bounds for variable `L²`-regularized Poisson control (L2711–2718). -/
theorem poissonVariableL2_regularization_bounds (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) :
    (∀ yBar : L2Ω,
      ‖val₀ (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).1 - yBar‖ ≤
        ‖yBar‖) ∧
    (∀ yBar₀ : h10DeltaSubmodule hLap,
      ‖val₀ (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper
          (val₀ yBar₀.1)).1 - val₀ yBar₀.1‖ ≤
        Real.sqrt (∫ x in (Omega : Set E),
          ρ_fn x * (h10DeltaNegLapEquiv hLap yBar₀ x *
            h10DeltaNegLapEquiv hLap yBar₀ x) ∂mu)) := by
  have hreg := regularizationError_variableOp (poissonL2ToStateL2 hLap)
    (isCoercive_variableL2ControlOperator hmin hle hρ_meas hρ_lower hρ_upper)
    (variableL2ControlOperator_symm hρ_meas
      (fun x hx ↦ hmin.le.trans (hρ_lower x hx)) hρ_upper (hmin.le.trans hle))
  refine ⟨fun yBar ↦ ?_, fun yBar₀ ↦ ?_⟩
  · rw [poissonVariableL2State_coe]
    simpa only [poissonL2ToStateL2_apply] using hreg.1 yBar
  · set uBar := h10DeltaNegLapEquiv hLap yBar₀
    have hyBar : val₀ yBar₀.1 = poissonL2ToStateL2 hLap uBar := by
      simp only [poissonL2ToStateL2_apply, uBar, dirichletPoissonSolver_h10DeltaNegLapEquiv]
    rw [poissonVariableL2State_coe, hyBar]
    simpa only [poissonL2ToStateL2_apply, energyNorm_def,
      variableL2ControlOperator_apply] using hreg.2 uBar

/-- Coupled `H¹₀(Ω) × H¹₀(Ω)` mixed formulation for variable `L²` regularization
(Section 3.4, L2724–2738):
`∫_Ω ρ_fn(x)⁻¹ p_{ρh}(x) q(x) dx + ⟨∇y_{ρh}, ∇q⟩_{L²(Ω)} = 0` and
`⟨∇p_{ρh}, ∇y⟩_{L²(Ω)} = ⟨y_{ρh} - ȳ, y⟩_{L²(Ω)}` for all `q, y ∈ H¹₀(Ω)`. -/
def IsCoupledVariableBiLaplaceSolution (ρ_fn : E → ℝ) (yBar : L2Ω) (p_ρ y_ρ : W10) : Prop :=
  (∀ q : W10,
    ∫ x in (Omega : Set E), (ρ_fn x)⁻¹ * (val₀ p_ρ x * val₀ q x) ∂mu +
      ⟪grad₀ y_ρ, grad₀ q⟫_ℝ = 0) ∧
  (∀ y : W10, ⟪grad₀ p_ρ, grad₀ y⟫_ℝ = ⟪val₀ y_ρ - yBar, val₀ y⟫_ℝ)

private lemma valueL_adjoint_poissonVariableL2State (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) :
    val₀ (dirichletPoissonSolver hLap
        (val₀ (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).1 - yBar)) =
      -(lpMulWeight hρ_meas
        (fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx)
        (hmin.le.trans hle)
        (h10DeltaNegLapEquiv hLap
          (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar))) := by
  have hw_b : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max :=
    fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx
  set y_sol := poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar
  set p_sol := dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar)
  apply ext_inner_right ℝ
  intro v
  let z : h10DeltaSubmodule hLap :=
    ⟨dirichletPoissonSolver hLap v, dirichletPoissonSolver_mem_h10DeltaSubmodule hLap v⟩
  have hz : h10DeltaNegLapEquiv hLap z = v := h10DeltaNegLapEquiv_solver hLap v
  have hvf : ⟪val₀ y_sol.1, val₀ z.1⟫_ℝ +
      ∫ x in (Omega : Set E), ρ_fn x * (h10DeltaNegLapEquiv hLap y_sol x * v x) ∂mu =
      ⟪yBar, val₀ z.1⟫_ℝ :=
    (congrArg (fun (w : L2Ω) ↦ ⟪val₀ y_sol.1, val₀ z.1⟫_ℝ +
      ∫ x in (Omega : Set E), ρ_fn x * (h10DeltaNegLapEquiv hLap y_sol x * w x) ∂mu =
      ⟪yBar, val₀ z.1⟫_ℝ) hz).mp
      (poissonVariableL2State_vf hLap hmin hle hρ_meas hρ_lower hρ_upper yBar z)
  have hL : Δ₀ z.1 p_sol = ⟪v, val₀ p_sol⟫_ℝ :=
    (dirichletLaplacianOp_dirichletPoissonSolver hLap v).symm ▸
      ContinuousLinearMap.gelfandDual_apply val₀ v p_sol
  have hR : Δ₀ p_sol z.1 = ⟪val₀ y_sol.1 - yBar, val₀ z.1⟫_ℝ :=
    (dirichletLaplacianOp_dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar)).symm ▸
      ContinuousLinearMap.gelfandDual_apply val₀ (val₀ y_sol.1 - yBar) z.1
  have h1 : ⟪val₀ p_sol, v⟫_ℝ = ⟪val₀ y_sol.1, val₀ z.1⟫_ℝ - ⟪yBar, val₀ z.1⟫_ℝ :=
    (real_inner_comm _ _).trans <| hL.symm.trans <|
      (dirichletLaplacianOp_symm mu Omega z.1 p_sol).trans <| hR.trans (inner_sub_left _ _ _)
  have h2 : ⟪-(lpMulWeight hρ_meas hw_b (hmin.le.trans hle)
        (h10DeltaNegLapEquiv hLap y_sol)), v⟫_ℝ =
      -(∫ x in (Omega : Set E), ρ_fn x * (h10DeltaNegLapEquiv hLap y_sol x * v x) ∂mu) :=
    (inner_neg_left _ v).trans <| congrArg Neg.neg <|
      lpMulWeight_inner hρ_meas hw_b (hmin.le.trans hle) (h10DeltaNegLapEquiv hLap y_sol) v
  linarith only [h1, hvf, h2]

private lemma isCoupledVariableBiLaplaceSolution_mp (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) (p_ρ y_ρ : W10)
    (hsol : IsCoupledVariableBiLaplaceSolution ρ_fn yBar p_ρ y_ρ) :
    y_ρ = (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).1 ∧
      val₀ p_ρ = -(lpMulWeight hρ_meas
        (fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx)
        (hmin.le.trans hle)
        (h10DeltaNegLapEquiv hLap
          (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar))) := by
  have hw_fwd_b : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max :=
    fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx
  have hw_inv_m : AEStronglyMeasurable (fun x ↦ (ρ_fn x)⁻¹) (mu.restrict (Omega : Set E)) :=
    hρ_meas.aemeasurable.inv.aestronglyMeasurable
  have hw_inv_b : ∀ x ∈ (Omega : Set E), |(ρ_fn x)⁻¹| ≤ ρ_min⁻¹ := fun x hx ↦ by
    rw [abs_inv, abs_of_pos (hmin.trans_le (hρ_lower x hx))]
    exact inv_anti₀ hmin (hρ_lower x hx)
  rcases hsol with ⟨heq1, heq2⟩
  let u_inv := -(lpMulWeight hw_inv_m hw_inv_b (inv_nonneg.mpr hmin.le) (val₀ p_ρ))
  have hLap_y : Δ₀ y_ρ = (val₀).gelfandDual u_inv := by
    ext q
    have hL : Δ₀ y_ρ q = ⟪grad₀ y_ρ, grad₀ q⟫_ℝ := dirichletLaplacianOp_apply mu Omega y_ρ q
    have hR : (val₀).gelfandDual u_inv q =
        -⟪lpMulWeight hw_inv_m hw_inv_b (inv_nonneg.mpr hmin.le) (val₀ p_ρ), val₀ q⟫_ℝ :=
      (ContinuousLinearMap.gelfandDual_apply val₀ _ q).trans (inner_neg_left _ _)
    have hi := lpMulWeight_inner hw_inv_m hw_inv_b (inv_nonneg.mpr hmin.le) (val₀ p_ρ) (val₀ q)
    linarith only [hL, hR, hi, heq1 q]
  let y_sub : h10DeltaSubmodule hLap :=
    ⟨y_ρ, (mem_h10DeltaSubmodule_iff hLap y_ρ).mpr ⟨u_inv, hLap_y⟩⟩
  have hu_eq : h10DeltaNegLapEquiv hLap y_sub = u_inv :=
    ContinuousLinearMap.gelfandDual_injective val₀ (w1p0_valueL_denseRange mu Omega)
      ((dirichletLaplacianOp_eq_h10DeltaNegLapEquiv hLap y_sub).symm.trans hLap_y)
  have hvf : ∀ y : h10DeltaSubmodule hLap,
      ⟪val₀ y_sub.1, val₀ y.1⟫_ℝ +
        ∫ x in (Omega : Set E),
          ρ_fn x * (h10DeltaNegLapEquiv hLap y_sub x * h10DeltaNegLapEquiv hLap y x) ∂mu =
        ⟪yBar, val₀ y.1⟫_ℝ := fun y ↦ by
    have hpy : ⟪grad₀ p_ρ, grad₀ y.1⟫_ℝ = ⟪val₀ y_ρ, val₀ y.1⟫_ℝ - ⟪yBar, val₀ y.1⟫_ℝ :=
      (heq2 y.1).trans (inner_sub_left _ _ _)
    have hsym : ⟪grad₀ p_ρ, grad₀ y.1⟫_ℝ = ⟪h10DeltaNegLapEquiv hLap y, val₀ p_ρ⟫_ℝ :=
      (real_inner_comm _ _).trans <| (dirichletLaplacianOp_apply mu Omega y.1 p_ρ).symm.trans <|
        (congrArg (fun f : StrongDual ℝ W10 ↦ f p_ρ)
          (dirichletLaplacianOp_eq_h10DeltaNegLapEquiv hLap y)).trans
          (ContinuousLinearMap.gelfandDual_apply _ _ _)
    have hterm : ∫ x in (Omega : Set E),
          ρ_fn x * (h10DeltaNegLapEquiv hLap y_sub x * h10DeltaNegLapEquiv hLap y x) ∂mu =
        -⟪h10DeltaNegLapEquiv hLap y, val₀ p_ρ⟫_ℝ :=
      (lpMulWeight_fwd_neg_inv_inner hmin (hmin.le.trans hle) hρ_meas hρ_lower hw_fwd_b
        hw_inv_m hw_inv_b hu_eq).trans (congrArg Neg.neg (real_inner_comm _ _))
    have hsub1 : val₀ y_sub.1 = val₀ y_ρ := rfl
    linarith only [hpy, hsym, hterm, hsub1]
  have hy_sol : y_sub = poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar :=
    (existsUnique_poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).unique
      hvf (poissonVariableL2State_vf hLap hmin hle hρ_meas hρ_lower hρ_upper yBar)
  refine ⟨congrArg Subtype.val hy_sol, ?_⟩
  have hinv_fwd := (lpMulWeight_inv_cancel hmin (hmin.le.trans hle) hρ_meas hρ_lower
    hw_fwd_b hw_inv_m hw_inv_b).1 (val₀ p_ρ)
  have hu_neg : lpMulWeight hw_inv_m hw_inv_b (inv_nonneg.mpr hmin.le) (val₀ p_ρ) =
      -(h10DeltaNegLapEquiv hLap y_sub) := neg_eq_iff_eq_neg.mp hu_eq.symm
  rw [← hinv_fwd, hu_neg, map_neg, hy_sol]

private lemma isCoupledVariableBiLaplaceSolution_mpr (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) (p_ρ y_ρ : W10)
    (hy_eq : y_ρ = (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).1)
    (hp_val : val₀ p_ρ = -(lpMulWeight hρ_meas
      (fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx)
      (hmin.le.trans hle)
      (h10DeltaNegLapEquiv hLap
        (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar)))) :
    IsCoupledVariableBiLaplaceSolution ρ_fn yBar p_ρ y_ρ := by
  have hw_fwd_b : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max :=
    fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx
  have hw_inv_m : AEStronglyMeasurable (fun x ↦ (ρ_fn x)⁻¹) (mu.restrict (Omega : Set E)) :=
    hρ_meas.aemeasurable.inv.aestronglyMeasurable
  have hw_inv_b : ∀ x ∈ (Omega : Set E), |(ρ_fn x)⁻¹| ≤ ρ_min⁻¹ := fun x hx ↦ by
    rw [abs_inv, abs_of_pos (hmin.trans_le (hρ_lower x hx))]
    exact inv_anti₀ hmin (hρ_lower x hx)
  subst hy_eq
  set y_sol := poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar
  constructor
  · intro q
    have hq : ⟪grad₀ y_sol.1, grad₀ q⟫_ℝ = ⟪h10DeltaNegLapEquiv hLap y_sol, val₀ q⟫_ℝ :=
      (dirichletLaplacianOp_apply mu Omega y_sol.1 q).symm.trans <|
        (congrArg (fun f : StrongDual ℝ W10 ↦ f q)
          (dirichletLaplacianOp_eq_h10DeltaNegLapEquiv hLap y_sol)).trans
          (ContinuousLinearMap.gelfandDual_apply _ _ _)
    have hp_in := lpMulWeight_inv_neg_fwd_inner hmin (hmin.le.trans hle) hρ_meas hρ_lower
      hw_fwd_b hw_inv_m hw_inv_b (q := val₀ q) hp_val
    linarith only [hp_in, hq]
  · intro y
    have hp_eq : p_ρ = dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar) :=
      w1p0_valueL_injective mu Omega
        (hp_val.trans (valueL_adjoint_poissonVariableL2State hLap hmin hle hρ_meas hρ_lower
          hρ_upper yBar).symm)
    rw [hp_eq, ← dirichletLaplacianOp_apply mu Omega,
      dirichletLaplacianOp_dirichletPoissonSolver, ContinuousLinearMap.gelfandDual_apply]

/-- Equivalence between the variable `L²` coupled `H¹₀(Ω) × H¹₀(Ω)` mixed system
(Section 3.4, L2724–2738) and the variable `L²` BiLaplace problem (L2711–2718). -/
theorem isCoupledVariableBiLaplaceSolution_iff (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) (p_ρ y_ρ : W10) :
    IsCoupledVariableBiLaplaceSolution ρ_fn yBar p_ρ y_ρ ↔
      y_ρ = (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar).1 ∧
      val₀ p_ρ = -(lpMulWeight hρ_meas
        (fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx)
        (hmin.le.trans hle)
        (h10DeltaNegLapEquiv hLap
          (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar))) :=
  ⟨isCoupledVariableBiLaplaceSolution_mp hLap hmin hle hρ_meas hρ_lower hρ_upper yBar p_ρ y_ρ,
    fun h ↦ isCoupledVariableBiLaplaceSolution_mpr hLap hmin hle hρ_meas hρ_lower hρ_upper
      yBar p_ρ y_ρ h.1 h.2⟩

/-- Almost-everywhere identification `p_{ρ_h} = -ρ_fn · (-Δ y_{ρ_h}) = ρ_fn Δ y_{ρ_h}` (L2724)
for any solution of `IsCoupledVariableBiLaplaceSolution`. -/
theorem isCoupledVariableBiLaplaceSolution_ae_eq (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) {yBar : L2Ω} {p_ρ y_ρ : W10}
    (hsol : IsCoupledVariableBiLaplaceSolution ρ_fn yBar p_ρ y_ρ) :
    (val₀ p_ρ : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] fun x ↦
      -(ρ_fn x * h10DeltaNegLapEquiv hLap
        (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar) x) := by
  have hb : ∀ x ∈ (Omega : Set E), |ρ_fn x| ≤ ρ_max :=
    fun x hx ↦ (abs_of_nonneg (hmin.le.trans (hρ_lower x hx))).symm ▸ hρ_upper x hx
  set u_sol := h10DeltaNegLapEquiv hLap
    (poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar)
  have hp := ((isCoupledVariableBiLaplaceSolution_iff hLap hmin hle hρ_meas hρ_lower hρ_upper
    yBar p_ρ y_ρ).mp hsol).2
  rw [hp]
  filter_upwards [Lp.coeFn_neg (lpMulWeight hρ_meas hb (hmin.le.trans hle) u_sol),
    lpMulWeight_ae hρ_meas hb (hmin.le.trans hle) u_sol] with x hx1 hx2
  simp only [Pi.neg_apply] at hx1; rw [hx1, hx2]

/-- Existence and uniqueness of the variable `L²` coupled `H¹₀(Ω) × H¹₀(Ω)` mixed solution
`(p_{ρ_h}, y_{ρ_h})` (Section 3.4, L2724–2738). -/
theorem existsUnique_coupledVariableBiLaplaceSolution (hLap : IsCoercive Δ₀)
    {ρ_fn : E → ℝ} {ρ_min ρ_max : ℝ} (hmin : 0 < ρ_min) (hle : ρ_min ≤ ρ_max)
    (hρ_meas : AEStronglyMeasurable ρ_fn (mu.restrict (Omega : Set E)))
    (hρ_lower : ∀ x ∈ (Omega : Set E), ρ_min ≤ ρ_fn x)
    (hρ_upper : ∀ x ∈ (Omega : Set E), ρ_fn x ≤ ρ_max) (yBar : L2Ω) :
    ∃! py : W10 × W10, IsCoupledVariableBiLaplaceSolution ρ_fn yBar py.1 py.2 := by
  let y_sol := poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar
  let p_sol := dirichletPoissonSolver hLap (val₀ y_sol.1 - yBar)
  have hp_val := valueL_adjoint_poissonVariableL2State hLap hmin hle hρ_meas hρ_lower hρ_upper yBar
  refine ⟨(p_sol, y_sol.1), (isCoupledVariableBiLaplaceSolution_iff hLap hmin hle hρ_meas
    hρ_lower hρ_upper yBar p_sol y_sol.1).mpr ⟨rfl, hp_val⟩, fun ⟨p', y'⟩ hpy ↦ ?_⟩
  obtain ⟨hy', hp'⟩ := (isCoupledVariableBiLaplaceSolution_iff hLap hmin hle hρ_meas hρ_lower
    hρ_upper yBar p' y').mp hpy
  exact Prod.ext (w1p0_valueL_injective mu Omega (hp'.trans hp_val.symm)) hy'

end VariableL2RegularizationAndMixedSystem

end L2RegularizationAndMixedSystem

end Papers.arxiv_2505_19062

end
