module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Peskov, T. M. Lysak, "Simple
   numerical scheme for solving the impregnation equations in a porous pellet",
   arXiv:2501.18939, https://arxiv.org/abs/2501.18939. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.EquidistributedMesh.NonuniformStencil
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2501_18939.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Euler Picard Scheme, Nonuniform Radial Stencils, and Conservative Mass Balance

Formalization of the time-stepping and spatial discretization building blocks for the coupled
impregnation system (`arXiv:2501.18939`, Section 3):

1. **Implicit Euler adsorption update and Picard iteration**: residual and closed-form update
   for the Langmuir adsorption-desorption kinetics equation, strict denominator positivity,
   unit-interval positive invariance, monotonicity in both liquid and previous adsorbed
   concentrations, sharp Lipschitz bound in the liquid iterate, and first-time-plane
   initialization.
2. **Nonuniform radial spatial operator and truncation consistency**: expanded variable-step
   three-point finite-difference spatial operator using `NumericalAnalysis.varCentralDiff1` and
   `NumericalAnalysis.varCentralDiff2` and quantitative consistency on `C³` radial profiles.
3. **Conservative finite-volume cell weights and discrete mass conservation**: inverted-radius
   spherical shell weights, integral identification, positivity, grid telescoping, and exact
   discrete mass conservation under Danckwerts outer-surface and zero-flux front boundary
   conditions.
4. **Coupled Picard stage contraction**: entrywise and uniform-norm Lipschitz estimates for a
   coupled Picard stage and strict contraction verification on the numerical benchmark parameter
   sets for `dt ≤ 1 / 25000`.

## Main declarations

- `thetaImplicitResidual`, `thetaImplicitUpdate`, `thetaImplicitDenom_pos`,
  `thetaImplicitResidual_eq_zero_iff`, `thetaImplicitUpdate_mem_Icc`,
  `thetaImplicitUpdate_mono_u`, `thetaImplicitUpdate_mono_theta`,
  `abs_thetaImplicitUpdate_sub_le`, `abs_thetaImplicitUpdate_sub_le_mul`,
  `firstLayerAdsorption_eq`, `firstLayerAdsorption_mem_Icc`.
- `nonuniformRadialDiffOp`, `nonuniformRadialDiffOp_eval`,
  `nonuniformRadialDiffOp_consistency`, `nonuniformRadialDiffOp_consistency_of_contDiff`.
- `sphericalShellWeight`, `sphericalShellWeight_eq_integral`, `sphericalShellWeight_pos`,
  `sum_sphericalShellWeight`, `discreteConservativeBalance`, `sum_discreteConservativeBalance`,
  `sum_discreteConservativeBalance_danckwerts`.
- `picardStageMap`, `picardStageMap_lipschitz`, `picardStageMap_supNorm_lipschitz`,
  `exampleOneParams_contraction_lt_one`, `exampleTwoParams_contraction_lt_one`,
  `picardStageMap_exampleOne_contraction`, `picardStageMap_exampleTwo_contraction`.

## Source correspondence

- Section 3 (implicit Euler discretization and Picard iteration for `\label{theq}`, plus
  first-layer initialization `θ_1^1 = 0`, `u_1^1 = 1`): `thetaImplicitResidual`,
  `thetaImplicitUpdate`, `thetaImplicitResidual_eq_zero_iff`, `thetaImplicitUpdate_mem_Icc`,
  `thetaImplicitUpdate_mono_u`, `thetaImplicitUpdate_mono_theta`,
  `abs_thetaImplicitUpdate_sub_le`, `abs_thetaImplicitUpdate_sub_le_mul`,
  `firstLayerAdsorption_eq`, `firstLayerAdsorption_mem_Icc`.
- Section 3 (nonuniform radial finite-difference discretization of `\label{ueq}`):
  `nonuniformRadialDiffOp`, `nonuniformRadialDiffOp_eval`, `nonuniformRadialDiffOp_consistency`,
  `nonuniformRadialDiffOp_consistency_of_contDiff`.
- Section 3 & Section 4 (spherical shell volume weights and discrete solute mass conservation
  with `\label{bc0}` and `\label{bc1}`): `sphericalShellWeight`,
  `sphericalShellWeight_eq_integral`, `sphericalShellWeight_pos`, `sum_sphericalShellWeight`,
  `discreteConservativeBalance`, `sum_discreteConservativeBalance`,
  `sum_discreteConservativeBalance_danckwerts`.
- Section 3 & Section 4 (Picard iteration contraction and numerical benchmark time-step
  bounds): `picardStageMap`, `picardStageMap_lipschitz`, `picardStageMap_supNorm_lipschitz`,
  `exampleOneParams_contraction_lt_one`, `exampleTwoParams_contraction_lt_one`,
  `picardStageMap_exampleOne_contraction`, `picardStageMap_exampleTwo_contraction`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2501_18939

/-! ### 1. Implicit Euler Adsorption Update and Picard Iteration -/

section ImplicitAdsorption

/-- Residual of the implicit Euler Picard step for the surface adsorption kinetics equation
at step size `dt`, previous adsorbed concentration `θPrev`, current liquid iterate `uIter`,
and candidate adsorbed concentration `θNew`. -/
noncomputable def thetaImplicitResidual
    (p : ImpregnationParams) (dt θPrev uIter θNew : ℝ) : ℝ :=
  (θNew - θPrev) / dt - (p.kPlus * uIter * (1 - θNew) - p.kMinus * θNew)

/-- Definitional unfolding of `thetaImplicitResidual`. -/
@[grind =]
theorem thetaImplicitResidual_def
    (p : ImpregnationParams) (dt θPrev uIter θNew : ℝ) :
    thetaImplicitResidual p dt θPrev uIter θNew =
      (θNew - θPrev) / dt - (p.kPlus * uIter * (1 - θNew) - p.kMinus * θNew) :=
  rfl

/-- Closed-form implicit Euler Picard update for the adsorbed surface concentration given
previous adsorbed concentration `θPrev` and liquid solute iterate `uIter`. -/
noncomputable def thetaImplicitUpdate
    (p : ImpregnationParams) (dt θPrev uIter : ℝ) : ℝ :=
  (θPrev + dt * p.kPlus * uIter) / (1 + dt * (p.kPlus * uIter + p.kMinus))

/-- Definitional unfolding of `thetaImplicitUpdate`. -/
@[grind =]
theorem thetaImplicitUpdate_def (p : ImpregnationParams) (dt θPrev uIter : ℝ) :
    thetaImplicitUpdate p dt θPrev uIter =
      (θPrev + dt * p.kPlus * uIter) / (1 + dt * (p.kPlus * uIter + p.kMinus)) :=
  rfl

/-- Strict positivity of the denominator `1 + dt * (p.kPlus * uIter + p.kMinus)` in the
implicit Euler adsorption update for positive time step `dt` and nonnegative rates and
concentration. -/
theorem thetaImplicitDenom_pos (p : ImpregnationParams) (dt uIter : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus) (hu : 0 ≤ uIter) :
    0 < 1 + dt * (p.kPlus * uIter + p.kMinus) := by
  positivity

/-- Equivalence between vanishing of `thetaImplicitResidual` and equality with
`thetaImplicitUpdate` for positive step `dt`, nonnegative rate constants, and `0 ≤ uIter`. -/
theorem thetaImplicitResidual_eq_zero_iff
    (p : ImpregnationParams) (dt θPrev uIter θNew : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus) (hu : 0 ≤ uIter) :
    thetaImplicitResidual p dt θPrev uIter θNew = 0 ↔
      θNew = thetaImplicitUpdate p dt θPrev uIter := by
  have hden : 0 < 1 + dt * (p.kPlus * uIter + p.kMinus) :=
    thetaImplicitDenom_pos p dt uIter hdt hkPlus hkMinus hu
  rw [thetaImplicitResidual_def, thetaImplicitUpdate_def, sub_eq_zero, div_eq_iff hdt.ne',
    eq_div_iff hden.ne']
  constructor <;> intro h <;> linear_combination h

/-- Positive invariance of the physical unit interval `[0, 1]` under the implicit Euler
adsorption update. -/
theorem thetaImplicitUpdate_mem_Icc (p : ImpregnationParams) (dt θPrev uIter : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hθ : θPrev ∈ Set.Icc 0 1) (hu : uIter ∈ Set.Icc 0 1) :
    thetaImplicitUpdate p dt θPrev uIter ∈ Set.Icc 0 1 := by
  have hden : 0 < 1 + dt * (p.kPlus * uIter + p.kMinus) :=
    thetaImplicitDenom_pos p dt uIter hdt hkPlus hkMinus hu.1
  have hθ0 : 0 ≤ θPrev := hθ.1
  have hu0 : 0 ≤ uIter := hu.1
  rw [thetaImplicitUpdate_def]
  refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
  linarith [hθ.2, mul_nonneg hdt.le hkMinus]

private theorem thetaImplicitUpdate_sub_eq
    (p : ImpregnationParams) (dt θPrev u₁ u₂ : ℝ)
    (hD₁ : 1 + dt * (p.kPlus * u₁ + p.kMinus) ≠ 0)
    (hD₂ : 1 + dt * (p.kPlus * u₂ + p.kMinus) ≠ 0) :
    thetaImplicitUpdate p dt θPrev u₁ - thetaImplicitUpdate p dt θPrev u₂ =
      (dt * p.kPlus * (1 - θPrev + dt * p.kMinus) * (u₁ - u₂)) /
        ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus))) := by
  rw [thetaImplicitUpdate_def, thetaImplicitUpdate_def]
  field_simp [hD₁, hD₂]
  ring

/-- Monotonicity of `thetaImplicitUpdate` in the liquid solute iterate `uIter` whenever
`θPrev ≤ 1` and `0 ≤ u₁ ≤ u₂`. -/
theorem thetaImplicitUpdate_mono_u (p : ImpregnationParams) (dt θPrev u₁ u₂ : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hθ : θPrev ≤ 1) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    thetaImplicitUpdate p dt θPrev u₁ ≤ thetaImplicitUpdate p dt θPrev u₂ := by
  have hu₂ : 0 ≤ u₂ := hu₁.trans hu₁₂
  have hD₁ : 0 < 1 + dt * (p.kPlus * u₁ + p.kMinus) :=
    thetaImplicitDenom_pos p dt u₁ hdt hkPlus hkMinus hu₁
  have hD₂ : 0 < 1 + dt * (p.kPlus * u₂ + p.kMinus) :=
    thetaImplicitDenom_pos p dt u₂ hdt hkPlus hkMinus hu₂
  rw [← sub_nonneg, thetaImplicitUpdate_sub_eq p dt θPrev u₂ u₁ hD₂.ne' hD₁.ne']
  have h1 : 0 ≤ 1 - θPrev := sub_nonneg.mpr hθ
  have h2 : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hu₁₂
  positivity

/-- Monotonicity of `thetaImplicitUpdate` in the previous-step adsorbed concentration `θPrev`. -/
theorem thetaImplicitUpdate_mono_theta (p : ImpregnationParams) (dt θ₁ θ₂ uIter : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hu : 0 ≤ uIter) (hθ₁₂ : θ₁ ≤ θ₂) :
    thetaImplicitUpdate p dt θ₁ uIter ≤ thetaImplicitUpdate p dt θ₂ uIter := by
  have hden : 0 < 1 + dt * (p.kPlus * uIter + p.kMinus) :=
    thetaImplicitDenom_pos p dt uIter hdt hkPlus hkMinus hu
  rw [thetaImplicitUpdate_def, thetaImplicitUpdate_def]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Sharp Lipschitz estimate for `thetaImplicitUpdate` with respect to the liquid iterate
`uIter` on `θPrev ∈ Set.Icc 0 1` and `0 ≤ u₁, u₂`, with constant
`dt * p.kPlus / (1 + dt * p.kMinus)`. -/
theorem abs_thetaImplicitUpdate_sub_le (p : ImpregnationParams) (dt θPrev u₁ u₂ : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hθ : θPrev ∈ Set.Icc 0 1) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    |thetaImplicitUpdate p dt θPrev u₁ - thetaImplicitUpdate p dt θPrev u₂| ≤
      (dt * p.kPlus / (1 + dt * p.kMinus)) * |u₁ - u₂| := by
  have hD₁ : 0 < 1 + dt * (p.kPlus * u₁ + p.kMinus) :=
    thetaImplicitDenom_pos p dt u₁ hdt hkPlus hkMinus hu₁
  have hD₂ : 0 < 1 + dt * (p.kPlus * u₂ + p.kMinus) :=
    thetaImplicitDenom_pos p dt u₂ hdt hkPlus hkMinus hu₂
  rw [thetaImplicitUpdate_sub_eq p dt θPrev u₁ u₂ hD₁.ne' hD₂.ne']
  have hnum_nn : 0 ≤ dt * p.kPlus * (1 - θPrev + dt * p.kMinus) := by
    have h1 : 0 ≤ 1 - θPrev := sub_nonneg.mpr hθ.2
    positivity
  have habs :
      |(dt * p.kPlus * (1 - θPrev + dt * p.kMinus) * (u₁ - u₂)) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus)))| =
        (dt * p.kPlus * (1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus)))) *
          |u₁ - u₂| := by
    rw [abs_div, abs_mul, abs_of_nonneg hnum_nn, abs_of_pos (mul_pos hD₁ hD₂)]
    ring
  rw [habs]
  have hB : 0 < 1 + dt * p.kMinus := by positivity
  have hnum_le : 1 - θPrev + dt * p.kMinus ≤ 1 + dt * p.kMinus := by linarith [hθ.1]
  have hB1 : 1 + dt * p.kMinus ≤ 1 + dt * (p.kPlus * u₁ + p.kMinus) := by
    have : 0 ≤ dt * p.kPlus * u₁ := by positivity
    linarith
  have hB2 : 1 + dt * p.kMinus ≤ 1 + dt * (p.kPlus * u₂ + p.kMinus) := by
    have : 0 ≤ dt * p.kPlus * u₂ := by positivity
    linarith
  have hden_le :
      (1 + dt * p.kMinus) * (1 + dt * p.kMinus) ≤
        (1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus)) :=
    mul_le_mul hB1 hB2 hB.le hD₁.le
  have hfrac :
      (1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus))) ≤
        1 / (1 + dt * p.kMinus) := by
    calc
      (1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus)))
          ≤ (1 + dt * p.kMinus) / ((1 + dt * p.kMinus) * (1 + dt * p.kMinus)) := by
        rw [div_le_div_iff₀ (mul_pos hD₁ hD₂) (mul_pos hB hB)]
        nlinarith [hB.le]
      _ = 1 / (1 + dt * p.kMinus) := by field_simp [hB.ne']
  have hcoef :
      dt * p.kPlus * (1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus))) ≤
        dt * p.kPlus / (1 + dt * p.kMinus) := by
    have hmul : dt * p.kPlus *
        ((1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus)))) ≤
        dt * p.kPlus * (1 / (1 + dt * p.kMinus)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    linarith [show dt * p.kPlus *
        ((1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus)))) =
        dt * p.kPlus * (1 - θPrev + dt * p.kMinus) /
          ((1 + dt * (p.kPlus * u₁ + p.kMinus)) * (1 + dt * (p.kPlus * u₂ + p.kMinus))) by ring,
      show dt * p.kPlus * (1 / (1 + dt * p.kMinus)) =
        dt * p.kPlus / (1 + dt * p.kMinus) by ring]
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

/-- Simplified `dt * p.kPlus` Lipschitz bound for `thetaImplicitUpdate` in the liquid iterate
`uIter`. -/
theorem abs_thetaImplicitUpdate_sub_le_mul (p : ImpregnationParams) (dt θPrev u₁ u₂ : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hθ : θPrev ∈ Set.Icc 0 1) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    |thetaImplicitUpdate p dt θPrev u₁ - thetaImplicitUpdate p dt θPrev u₂| ≤
      dt * p.kPlus * |u₁ - u₂| := by
  have hsharp := abs_thetaImplicitUpdate_sub_le p dt θPrev u₁ u₂ hdt hkPlus hkMinus hθ hu₁ hu₂
  have hden : 1 ≤ 1 + dt * p.kMinus := by linarith [mul_nonneg hdt.le hkMinus]
  have hcoef : dt * p.kPlus / (1 + dt * p.kMinus) ≤ dt * p.kPlus :=
    div_le_self (mul_nonneg hdt.le hkPlus) hden
  exact hsharp.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))

/-- Closed-form formula for the implicit Euler adsorption update from the first-time-plane
initialization `θPrev = 0`, `uIter = 1`. -/
theorem firstLayerAdsorption_eq (p : ImpregnationParams) (dt : ℝ) :
    thetaImplicitUpdate p dt 0 1 = (dt * p.kPlus) / (1 + dt * (p.kPlus + p.kMinus)) := by
  rw [thetaImplicitUpdate_def]
  ring

/-- Unit-interval membership of the implicit Euler adsorption update from the first-time-plane
initialization `θPrev = 0`, `uIter = 1`. -/
theorem firstLayerAdsorption_mem_Icc (p : ImpregnationParams) (dt : ℝ)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus) :
    thetaImplicitUpdate p dt 0 1 ∈ Set.Icc 0 1 :=
  thetaImplicitUpdate_mem_Icc p dt 0 1 hdt hkPlus hkMinus
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

end ImplicitAdsorption

/-! ### 2. Nonuniform Radial Spatial Operators and Consistency -/

section SpatialDiscretization

/-- Expanded variable-step three-point finite-difference spatial operator approximating
`p.d * (1 - ρC) ^ 2 * u_ρρ - (qVal + 2 * p.d * (1 - ρC)) * u_ρ` at an interior radial
node `ρC` with left spacing `hL`, right spacing `hR`, and nodal values `uL, uC, uR`. -/
noncomputable def nonuniformRadialDiffOp
    (p : ImpregnationParams) (qVal ρC hL hR uL uC uR : ℝ) : ℝ :=
  p.d * (1 - ρC) ^ 2 *
      (NumericalAnalysis.varDiff2Left hL hR * uL +
        NumericalAnalysis.varDiff2Center hL hR * uC +
        NumericalAnalysis.varDiff2Right hL hR * uR) -
    (qVal + 2 * p.d * (1 - ρC)) *
      (NumericalAnalysis.varDiff1Left hL hR * uL +
        NumericalAnalysis.varDiff1Center hL hR * uC +
        NumericalAnalysis.varDiff1Right hL hR * uR)

/-- Definitional unfolding of `nonuniformRadialDiffOp`. -/
@[grind =]
theorem nonuniformRadialDiffOp_def
    (p : ImpregnationParams) (qVal ρC hL hR uL uC uR : ℝ) :
    nonuniformRadialDiffOp p qVal ρC hL hR uL uC uR =
      p.d * (1 - ρC) ^ 2 *
          (NumericalAnalysis.varDiff2Left hL hR * uL +
            NumericalAnalysis.varDiff2Center hL hR * uC +
            NumericalAnalysis.varDiff2Right hL hR * uR) -
        (qVal + 2 * p.d * (1 - ρC)) *
          (NumericalAnalysis.varDiff1Left hL hR * uL +
            NumericalAnalysis.varDiff1Center hL hR * uC +
            NumericalAnalysis.varDiff1Right hL hR * uR) :=
  rfl

/-- Evaluation of `nonuniformRadialDiffOp` on nodal samples `f (ρC - hL), f ρC, f (ρC + hR)`
in terms of `NumericalAnalysis.varCentralDiff2` and `NumericalAnalysis.varCentralDiff1`. -/
@[simp]
theorem nonuniformRadialDiffOp_eval
    (p : ImpregnationParams) (qVal ρC hL hR : ℝ) (f : ℝ → ℝ) :
    nonuniformRadialDiffOp p qVal ρC hL hR (f (ρC - hL)) (f ρC) (f (ρC + hR)) =
      p.d * (1 - ρC) ^ 2 * NumericalAnalysis.varCentralDiff2 hL hR f ρC -
        (qVal + 2 * p.d * (1 - ρC)) * NumericalAnalysis.varCentralDiff1 hL hR f ρC := by
  rw [nonuniformRadialDiffOp_def, NumericalAnalysis.varCentralDiff1_def,
    NumericalAnalysis.varCentralDiff2_def]

/-- Quantitative truncation error bound for `nonuniformRadialDiffOp` on `C³` radial profiles
with nonuniform spacings `0 < hL, hR ≤ hMax` and third-derivative bound `M₃`. -/
theorem nonuniformRadialDiffOp_consistency
    (p : ImpregnationParams) (qVal ρC hL hR hMax M₃ : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hLhMax : hL ≤ hMax) (hRhMax : hR ≤ hMax)
    (hM : ∀ t ∈ Set.Ioo (ρC - hL) (ρC + hR), |iteratedDeriv 3 f t| ≤ M₃) :
    |nonuniformRadialDiffOp p qVal ρC hL hR (f (ρC - hL)) (f ρC) (f (ρC + hR)) -
        (p.d * (1 - ρC) ^ 2 * deriv (deriv f) ρC -
          (qVal + 2 * p.d * (1 - ρC)) * deriv f ρC)| ≤
      (|p.d| * (1 - ρC) ^ 2 * (hMax / 3) +
        |qVal + 2 * p.d * (1 - ρC)| * (hMax ^ 2 / 6)) * M₃ := by
  have hM_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM ρC ⟨by linarith, by linarith⟩)
  have h1_raw := NumericalAnalysis.abs_varCentralDiff1_sub_deriv_le
    hLpos hRpos hf.contDiffOn hM
  have h2_raw := NumericalAnalysis.abs_varCentralDiff2_sub_deriv2_le_three
    hLpos hRpos hf.contDiffOn hM
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2_raw
  have hstep1 : hL * hR / 6 ≤ hMax ^ 2 / 6 := by nlinarith
  have hstep2 : (hL ^ 2 + hR ^ 2) / (3 * (hL + hR)) ≤ hMax / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have h1 : |NumericalAnalysis.varCentralDiff1 hL hR f ρC - deriv f ρC| ≤
      (hMax ^ 2 / 6) * M₃ :=
    h1_raw.trans (mul_le_mul_of_nonneg_right hstep1 hM_nn)
  have h2 : |NumericalAnalysis.varCentralDiff2 hL hR f ρC - deriv (deriv f) ρC| ≤
      (hMax / 3) * M₃ :=
    h2_raw.trans (mul_le_mul_of_nonneg_right hstep2 hM_nn)
  rw [nonuniformRadialDiffOp_eval]
  have halg :
      (p.d * (1 - ρC) ^ 2 * NumericalAnalysis.varCentralDiff2 hL hR f ρC -
          (qVal + 2 * p.d * (1 - ρC)) * NumericalAnalysis.varCentralDiff1 hL hR f ρC) -
        (p.d * (1 - ρC) ^ 2 * deriv (deriv f) ρC -
          (qVal + 2 * p.d * (1 - ρC)) * deriv f ρC) =
      p.d * (1 - ρC) ^ 2 *
          (NumericalAnalysis.varCentralDiff2 hL hR f ρC - deriv (deriv f) ρC) -
        (qVal + 2 * p.d * (1 - ρC)) *
          (NumericalAnalysis.varCentralDiff1 hL hR f ρC - deriv f ρC) := by
    ring
  rw [halg]
  calc
    |p.d * (1 - ρC) ^ 2 *
          (NumericalAnalysis.varCentralDiff2 hL hR f ρC - deriv (deriv f) ρC) -
        (qVal + 2 * p.d * (1 - ρC)) *
          (NumericalAnalysis.varCentralDiff1 hL hR f ρC - deriv f ρC)|
        ≤ |p.d * (1 - ρC) ^ 2 *
            (NumericalAnalysis.varCentralDiff2 hL hR f ρC - deriv (deriv f) ρC)| +
          |(qVal + 2 * p.d * (1 - ρC)) *
            (NumericalAnalysis.varCentralDiff1 hL hR f ρC - deriv f ρC)| := abs_sub _ _
    _ = |p.d| * (1 - ρC) ^ 2 *
          |NumericalAnalysis.varCentralDiff2 hL hR f ρC - deriv (deriv f) ρC| +
        |qVal + 2 * p.d * (1 - ρC)| *
          |NumericalAnalysis.varCentralDiff1 hL hR f ρC - deriv f ρC| := by
        simp_rw [abs_mul]
        rw [abs_of_nonneg (sq_nonneg (1 - ρC))]
    _ ≤ |p.d| * (1 - ρC) ^ 2 * ((hMax / 3) * M₃) +
        |qVal + 2 * p.d * (1 - ρC)| * ((hMax ^ 2 / 6) * M₃) := by gcongr
    _ = (|p.d| * (1 - ρC) ^ 2 * (hMax / 3) +
        |qVal + 2 * p.d * (1 - ρC)| * (hMax ^ 2 / 6)) * M₃ := by ring

/-- Existential consistency estimate for `nonuniformRadialDiffOp` on any `C³` function
without pre-specifying an explicit third-derivative bound `M₃`. -/
theorem nonuniformRadialDiffOp_consistency_of_contDiff
    (p : ImpregnationParams) (qVal ρC hMax : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 3 f) :
    ∃ C ≥ 0, ∀ {hL hR : ℝ}, 0 < hL → 0 < hR → hL ≤ hMax → hR ≤ hMax →
      |nonuniformRadialDiffOp p qVal ρC hL hR (f (ρC - hL)) (f ρC) (f (ρC + hR)) -
          (p.d * (1 - ρC) ^ 2 * deriv (deriv f) ρC -
            (qVal + 2 * p.d * (1 - ρC)) * deriv f ρC)| ≤
        C * (hMax / 3 + hMax ^ 2 / 6) := by
  by_cases hhMax : hMax ≤ 0
  · refine ⟨0, le_rfl, fun {hL hR} hLpos _ hLhMax _ ↦ ?_⟩
    linarith
  · push Not at hhMax
    have hcont3 : Continuous (iteratedDeriv 3 f) :=
      hf.continuous_iteratedDeriv (m := 3) (by norm_num)
    have hcont : ContinuousOn (fun t ↦ |iteratedDeriv 3 f t|)
        (Set.Icc (ρC - hMax) (ρC + hMax)) :=
      hcont3.abs.continuousOn
    obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hM₃_nn : 0 ≤ M₃ := by
      have hρ_mem : ρC ∈ Set.Icc (ρC - hMax) (ρC + hMax) := ⟨by linarith, by linarith⟩
      exact (abs_nonneg _).trans (by simpa using hM₃ ρC hρ_mem)
    let A : ℝ := max (|p.d| * (1 - ρC) ^ 2) |qVal + 2 * p.d * (1 - ρC)|
    have hA_nn : 0 ≤ A := le_trans (abs_nonneg _) (le_max_right _ _)
    refine ⟨A * M₃, mul_nonneg hA_nn hM₃_nn, fun {hL hR} hLpos hRpos hLhMax hRhMax ↦ ?_⟩
    have hM_sub : ∀ t ∈ Set.Ioo (ρC - hL) (ρC + hR), |iteratedDeriv 3 f t| ≤ M₃ :=
      fun t ht ↦ by
        have ht_mem : t ∈ Set.Icc (ρC - hMax) (ρC + hMax) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa using hM₃ t ht_mem
    have hcons := nonuniformRadialDiffOp_consistency p qVal ρC hL hR hMax M₃ f
      hf hLpos hRpos hLhMax hRhMax hM_sub
    have h1 : |p.d| * (1 - ρC) ^ 2 ≤ A := le_max_left _ _
    have h2 : |qVal + 2 * p.d * (1 - ρC)| ≤ A := le_max_right _ _
    have h3 :
        (|p.d| * (1 - ρC) ^ 2 * (hMax / 3) +
            |qVal + 2 * p.d * (1 - ρC)| * (hMax ^ 2 / 6)) * M₃ ≤
          (A * (hMax / 3) + A * (hMax ^ 2 / 6)) * M₃ := by
      gcongr
    exact hcons.trans (le_of_le_of_eq h3 (by ring))

end SpatialDiscretization

/-! ### 3. Conservative Finite-Volume Cell Weights and Discrete Mass Balance -/

section ConservativeBalance

/-- Inverted-radius spherical shell cell weight
`∫ ξ in ρL..ρR, (1 - ξ)^2 = ((1 - ρL)^3 - (1 - ρR)^3) / 3`. -/
noncomputable def sphericalShellWeight (ρL ρR : ℝ) : ℝ :=
  ((1 - ρL) ^ 3 - (1 - ρR) ^ 3) / 3

/-- Definitional unfolding of `sphericalShellWeight`. -/
@[grind =]
theorem sphericalShellWeight_def (ρL ρR : ℝ) :
    sphericalShellWeight ρL ρR = ((1 - ρL) ^ 3 - (1 - ρR) ^ 3) / 3 :=
  rfl

/-- Exact integral representation of `sphericalShellWeight` as the spherical shell integral
`∫ ξ in ρL..ρR, (1 - ξ)^2`. -/
theorem sphericalShellWeight_eq_integral (ρL ρR : ℝ) :
    sphericalShellWeight ρL ρR = ∫ ξ in ρL..ρR, (1 - ξ) ^ 2 := by
  rw [sphericalShellWeight_def]
  have hsub : ∫ ξ in ρL..ρR, (1 - ξ) ^ 2 = ∫ r in (1 - ρR)..(1 - ρL), r ^ 2 := by
    simpa using intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ 2) (1 : ℝ)
      (a := ρL) (b := ρR)
  have hderiv : ∀ r ∈ Set.uIcc (1 - ρR) (1 - ρL),
      HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (r ^ 2) r := fun r _ ↦ by
    simpa using (hasDerivAt_pow 3 r).div_const (3 : ℝ)
  have hint :
      IntervalIntegrable (fun r : ℝ ↦ r ^ 2) MeasureTheory.volume (1 - ρR) (1 - ρL) :=
    (continuous_pow 2).intervalIntegrable _ _
  rw [hsub, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Strict positivity of `sphericalShellWeight ρL ρR` whenever `ρL < ρR` and `ρR ≤ 1`. -/
theorem sphericalShellWeight_pos {ρL ρR : ℝ} (hLR : ρL < ρR) (hR : ρR ≤ 1) :
    0 < sphericalShellWeight ρL ρR := by
  rw [sphericalShellWeight_def]
  have hfac : (1 - ρL) ^ 3 - (1 - ρR) ^ 3 =
      (ρR - ρL) * ((1 - ρL) ^ 2 + (1 - ρL) * (1 - ρR) + (1 - ρR) ^ 2) := by ring
  rw [hfac]
  have h1 : 0 < ρR - ρL := sub_pos.mpr hLR
  have h2 : 0 < 1 - ρL := by linarith
  have h3 : 0 ≤ 1 - ρR := sub_nonneg.mpr hR
  positivity

private theorem sum_fin_succ_sub {m : ℕ} (F : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (F j.succ - F j.castSucc) = F (Fin.last m) - F 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev :
        ∑ j : Fin k, (F j.castSucc.succ - F j.castSucc.castSucc) =
          F (Fin.last k).castSucc - F 0 := by
      have hcongr :
          (∑ j : Fin k, (F j.castSucc.succ - F j.castSucc.castSucc)) =
            ∑ j : Fin k, (F j.succ.castSucc - F j.castSucc.castSucc) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
      rw [hcongr]
      simpa [Fin.castSucc_zero] using ih (fun i ↦ F i.castSucc)
    rw [hprev, Fin.succ_last]
    ring

/-- Telescoping sum of `sphericalShellWeight` across consecutive radial grid nodes
`ρ : Fin (m + 1) → ℝ`. -/
theorem sum_sphericalShellWeight {m : ℕ} (ρ : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, sphericalShellWeight (ρ j.castSucc) (ρ j.succ) =
      ((1 - ρ 0) ^ 3 - (1 - ρ (Fin.last m)) ^ 3) / 3 := by
  let F : Fin (m + 1) → ℝ := fun i ↦ -((1 - ρ i) ^ 3) / 3
  have hterm : ∀ j : Fin m,
      sphericalShellWeight (ρ j.castSucc) (ρ j.succ) = F j.succ - F j.castSucc := fun j ↦ by
    rw [sphericalShellWeight_def]
    dsimp [F]
    ring
  simp_rw [hterm, sum_fin_succ_sub F]
  dsimp [F]
  ring

/-- Cell-wise conservative finite-volume balance equating the weighted time increment of total
solute concentration `(u + η * θ)` in radial cell `j` to the net conservative interface flux
difference `totalFlux j.succ - totalFlux j.castSucc`. -/
def discreteConservativeBalance {m : ℕ} (p : ImpregnationParams) (dt : ℝ)
    (w uNew θNew uPrev θPrev : Fin (m + 1) → ℝ) (totalFlux : Fin (m + 2) → ℝ) : Prop :=
  ∀ j : Fin (m + 1),
    w j * ((uNew j + p.η * θNew j) - (uPrev j + p.η * θPrev j)) / dt =
      totalFlux j.succ - totalFlux j.castSucc

/-- Definitional equivalence for `discreteConservativeBalance`. -/
@[simp, grind =]
theorem discreteConservativeBalance_iff {m : ℕ} (p : ImpregnationParams) (dt : ℝ)
    (w uNew θNew uPrev θPrev : Fin (m + 1) → ℝ) (totalFlux : Fin (m + 2) → ℝ) :
    discreteConservativeBalance p dt w uNew θNew uPrev θPrev totalFlux ↔
      ∀ j : Fin (m + 1),
        w j * ((uNew j + p.η * θNew j) - (uPrev j + p.η * θPrev j)) / dt =
          totalFlux j.succ - totalFlux j.castSucc :=
  Iff.rfl

/-- Exact discrete mass conservation on an expanding radial grid: under
`discreteConservativeBalance`, Danckwerts-adjusted outer surface total flux
`totalFlux 0 = -qVal * p.u0`, and zero moving-front flux `totalFlux (Fin.last (m + 1)) = 0`,
the weighted wet-pellet solute mass increment over step `dt` equals `dt * p.u0 * qVal`. -/
theorem sum_discreteConservativeBalance {m : ℕ} (p : ImpregnationParams) (dt qVal : ℝ)
    (hdt : dt ≠ 0) (w uNew θNew uPrev θPrev : Fin (m + 1) → ℝ)
    (totalFlux : Fin (m + 2) → ℝ)
    (hbal : discreteConservativeBalance p dt w uNew θNew uPrev θPrev totalFlux)
    (h0 : totalFlux 0 = -qVal * p.u0)
    (hLast : totalFlux (Fin.last (m + 1)) = 0) :
    ∑ j : Fin (m + 1), w j * ((uNew j + p.η * θNew j) - (uPrev j + p.η * θPrev j)) =
      dt * p.u0 * qVal := by
  have hcell : ∀ j : Fin (m + 1),
      w j * ((uNew j + p.η * θNew j) - (uPrev j + p.η * θPrev j)) =
        dt * (totalFlux j.succ - totalFlux j.castSucc) := fun j ↦ by
    rw [(div_eq_iff hdt).mp (hbal j), mul_comm]
  simp_rw [hcell, ← Finset.mul_sum]
  rw [sum_fin_succ_sub totalFlux, hLast, h0]
  ring

/-- Discrete mass conservation stated directly in terms of diffusive interface fluxes
`diffFlux` and convective interface fluxes `convFlux`, showing explicit cancellation of
`qVal * uNew 0` at the outer Danckwerts boundary. -/
theorem sum_discreteConservativeBalance_danckwerts
    {m : ℕ} (p : ImpregnationParams) (dt qVal : ℝ)
    (hdt : dt ≠ 0) (w uNew θNew uPrev θPrev : Fin (m + 1) → ℝ)
    (diffFlux convFlux : Fin (m + 2) → ℝ)
    (hbal : ∀ j : Fin (m + 1),
      w j * ((uNew j + p.η * θNew j) - (uPrev j + p.η * θPrev j)) / dt =
        (diffFlux j.succ - convFlux j.succ) - (diffFlux j.castSucc - convFlux j.castSucc))
    (hDiff0 : diffFlux 0 = qVal * (uNew 0 - p.u0))
    (hConv0 : convFlux 0 = qVal * uNew 0)
    (hDiffLast : diffFlux (Fin.last (m + 1)) = 0)
    (hConvLast : convFlux (Fin.last (m + 1)) = 0) :
    ∑ j : Fin (m + 1), w j * ((uNew j + p.η * θNew j) - (uPrev j + p.η * θPrev j)) =
      dt * p.u0 * qVal := by
  let totalFlux : Fin (m + 2) → ℝ := fun k ↦ diffFlux k - convFlux k
  have h0 : totalFlux 0 = -qVal * p.u0 := by
    dsimp [totalFlux]
    rw [hDiff0, hConv0]
    ring
  have hLast : totalFlux (Fin.last (m + 1)) = 0 := by
    dsimp [totalFlux]
    rw [hDiffLast, hConvLast, sub_zero]
  exact sum_discreteConservativeBalance p dt qVal hdt w uNew θNew uPrev θPrev totalFlux
    hbal h0 hLast

end ConservativeBalance

/-! ### 4. Coupled Picard Iteration Contraction Theorem -/

section PicardContraction

/-- One coupled Picard iteration stage at time step `dt`: updates the adsorbed concentration
via `thetaImplicitUpdate` using `u` and applies the spatial solver `stepSolve`. -/
noncomputable def picardStageMap {m : ℕ} (p : ImpregnationParams) (dt : ℝ)
    (θPrev : Fin m → ℝ) (stepSolve : (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) : Fin m → ℝ :=
  stepSolve (fun j ↦ thetaImplicitUpdate p dt (θPrev j) (u j))

/-- Definitional unfolding of `picardStageMap`. -/
@[grind =]
theorem picardStageMap_def {m : ℕ} (p : ImpregnationParams) (dt : ℝ)
    (θPrev : Fin m → ℝ) (stepSolve : (Fin m → ℝ) → (Fin m → ℝ))
    (u : Fin m → ℝ) :
    picardStageMap p dt θPrev stepSolve u =
      stepSolve (fun j ↦ thetaImplicitUpdate p dt (θPrev j) (u j)) :=
  rfl

/-- Entrywise Lipschitz estimate for `picardStageMap` when `stepSolve` satisfies an entrywise
Lipschitz condition with constant `C ≥ 0`. -/
theorem picardStageMap_lipschitz {m : ℕ} (p : ImpregnationParams) (dt C : ℝ)
    (θPrev : Fin m → ℝ) (stepSolve : (Fin m → ℝ) → (Fin m → ℝ))
    (u₁ u₂ : Fin m → ℝ)
    (hC : 0 ≤ C)
    (hStep : ∀ θ₁ θ₂ : Fin m → ℝ, ∀ j : Fin m,
      |stepSolve θ₁ j - stepSolve θ₂ j| ≤ C * |θ₁ j - θ₂ j|)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hθ : ∀ j : Fin m, θPrev j ∈ Set.Icc 0 1)
    (hu₁ : ∀ j : Fin m, 0 ≤ u₁ j) (hu₂ : ∀ j : Fin m, 0 ≤ u₂ j)
    (j : Fin m) :
    |picardStageMap p dt θPrev stepSolve u₁ j -
        picardStageMap p dt θPrev stepSolve u₂ j| ≤
      (C * dt * p.kPlus / (1 + dt * p.kMinus)) * |u₁ j - u₂ j| := by
  rw [picardStageMap_def, picardStageMap_def]
  have h1 := hStep
    (fun i ↦ thetaImplicitUpdate p dt (θPrev i) (u₁ i))
    (fun i ↦ thetaImplicitUpdate p dt (θPrev i) (u₂ i)) j
  have h2 := abs_thetaImplicitUpdate_sub_le p dt (θPrev j) (u₁ j) (u₂ j)
    hdt hkPlus hkMinus (hθ j) (hu₁ j) (hu₂ j)
  calc
    |stepSolve (fun i ↦ thetaImplicitUpdate p dt (θPrev i) (u₁ i)) j -
        stepSolve (fun i ↦ thetaImplicitUpdate p dt (θPrev i) (u₂ i)) j|
        ≤ C * |thetaImplicitUpdate p dt (θPrev j) (u₁ j) -
            thetaImplicitUpdate p dt (θPrev j) (u₂ j)| := h1
    _ ≤ C * ((dt * p.kPlus / (1 + dt * p.kMinus)) * |u₁ j - u₂ j|) := by gcongr
    _ = (C * dt * p.kPlus / (1 + dt * p.kMinus)) * |u₁ j - u₂ j| := by ring

/-- Uniform-norm (`ℓ^∞`) Lipschitz estimate for `picardStageMap` when `stepSolve` is
`C`-Lipschitz from the uniform norm to each nodal component. -/
theorem picardStageMap_supNorm_lipschitz {m : ℕ} (p : ImpregnationParams) (dt C : ℝ)
    (θPrev : Fin m → ℝ) (stepSolve : (Fin m → ℝ) → (Fin m → ℝ))
    (u₁ u₂ : Fin m → ℝ)
    (hC : 0 ≤ C)
    (hStep : ∀ θ₁ θ₂ : Fin m → ℝ, ∀ j : Fin m,
      |stepSolve θ₁ j - stepSolve θ₂ j| ≤ C * ‖θ₁ - θ₂‖)
    (hdt : 0 < dt) (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hθ : ∀ j : Fin m, θPrev j ∈ Set.Icc 0 1)
    (hu₁ : ∀ j : Fin m, 0 ≤ u₁ j) (hu₂ : ∀ j : Fin m, 0 ≤ u₂ j) :
    ‖picardStageMap p dt θPrev stepSolve u₁ -
        picardStageMap p dt θPrev stepSolve u₂‖ ≤
      (C * dt * p.kPlus / (1 + dt * p.kMinus)) * ‖u₁ - u₂‖ := by
  let Lθ : ℝ := dt * p.kPlus / (1 + dt * p.kMinus)
  have hLθ_nn : 0 ≤ Lθ := by positivity
  let θ₁ : Fin m → ℝ := fun i ↦ thetaImplicitUpdate p dt (θPrev i) (u₁ i)
  let θ₂ : Fin m → ℝ := fun i ↦ thetaImplicitUpdate p dt (θPrev i) (u₂ i)
  have hθ_norm : ‖θ₁ - θ₂‖ ≤ Lθ * ‖u₁ - u₂‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLθ_nn (norm_nonneg _))]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hi := abs_thetaImplicitUpdate_sub_le p dt (θPrev i) (u₁ i) (u₂ i)
      hdt hkPlus hkMinus (hθ i) (hu₁ i) (hu₂ i)
    have hnorm : |u₁ i - u₂ i| ≤ ‖u₁ - u₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) i
    exact hi.trans (mul_le_mul_of_nonneg_left hnorm hLθ_nn)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs, picardStageMap_def, picardStageMap_def]
  have hj := hStep θ₁ θ₂ j
  calc
    |stepSolve θ₁ j - stepSolve θ₂ j|
        ≤ C * ‖θ₁ - θ₂‖ := hj
    _ ≤ C * (Lθ * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left hθ_norm hC
    _ = (C * dt * p.kPlus / (1 + dt * p.kMinus)) * ‖u₁ - u₂‖ := by
        dsimp [Lθ]
        ring

private theorem exampleOneParams_kPlus : exampleOneParams.kPlus = 10 := rfl
private theorem exampleOneParams_kMinus : exampleOneParams.kMinus = 1 / 10 := rfl
private theorem exampleTwoParams_kPlus : exampleTwoParams.kPlus = 100 := rfl
private theorem exampleTwoParams_kMinus : exampleTwoParams.kMinus = 1 / 10 := rfl

private theorem benchmark_contraction_lt_one {dt C kPlus kMinus : ℝ}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 25000)
    (hkPlus0 : 0 ≤ kPlus) (hkPlus1 : kPlus ≤ 100) (hkMinus : 0 ≤ kMinus) :
    C * dt * kPlus / (1 + dt * kMinus) < 1 := by
  have hden : 1 ≤ 1 + dt * kMinus := by nlinarith
  have hCDt : C * dt ≤ 1 / 25000 := by nlinarith
  have hnum : C * dt * kPlus ≤ (1 / 25000 : ℝ) * 100 := by nlinarith
  have hdiv : C * dt * kPlus / (1 + dt * kMinus) ≤ C * dt * kPlus :=
    div_le_self (by positivity) hden
  linarith

/-- Strict contraction factor `< 1` for the first numerical benchmark parameter set
whenever `0 ≤ C ≤ 1` and `0 < dt ≤ 1 / 25000`. -/
theorem exampleOneParams_contraction_lt_one {dt C : ℝ}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 25000) :
    C * dt * exampleOneParams.kPlus / (1 + dt * exampleOneParams.kMinus) < 1 := by
  rw [exampleOneParams_kPlus, exampleOneParams_kMinus]
  exact benchmark_contraction_lt_one hC0 hC1 hdt0 hdt1
    (by norm_num) (by norm_num) (by norm_num)

/-- Strict contraction factor `< 1` for the second numerical benchmark parameter set
whenever `0 ≤ C ≤ 1` and `0 < dt ≤ 1 / 25000`. -/
theorem exampleTwoParams_contraction_lt_one {dt C : ℝ}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 25000) :
    C * dt * exampleTwoParams.kPlus / (1 + dt * exampleTwoParams.kMinus) < 1 := by
  rw [exampleTwoParams_kPlus, exampleTwoParams_kMinus]
  exact benchmark_contraction_lt_one hC0 hC1 hdt0 hdt1
    (by norm_num) (by norm_num) (by norm_num)

/-- Strict Picard contraction bound on the first numerical benchmark parameter set for
`0 ≤ C ≤ 1` and `0 < dt ≤ 1 / 25000`. -/
theorem picardStageMap_exampleOne_contraction {m : ℕ} (dt C : ℝ)
    (θPrev : Fin m → ℝ) (stepSolve : (Fin m → ℝ) → (Fin m → ℝ))
    (u₁ u₂ : Fin m → ℝ)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hStep : ∀ θ₁ θ₂ : Fin m → ℝ, ∀ j : Fin m,
      |stepSolve θ₁ j - stepSolve θ₂ j| ≤ C * |θ₁ j - θ₂ j|)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 25000)
    (hθ : ∀ j : Fin m, θPrev j ∈ Set.Icc 0 1)
    (hu₁ : ∀ j : Fin m, 0 ≤ u₁ j) (hu₂ : ∀ j : Fin m, 0 ≤ u₂ j) :
    ∃ L < (1 : ℝ), 0 ≤ L ∧ ∀ j : Fin m,
      |picardStageMap exampleOneParams dt θPrev stepSolve u₁ j -
          picardStageMap exampleOneParams dt θPrev stepSolve u₂ j| ≤
        L * |u₁ j - u₂ j| := by
  refine ⟨C * dt * exampleOneParams.kPlus / (1 + dt * exampleOneParams.kMinus),
    exampleOneParams_contraction_lt_one hC0 hC1 hdt0 hdt1, ?_, ?_⟩
  · rw [exampleOneParams_kPlus, exampleOneParams_kMinus]
    positivity
  · have hkPlus : 0 ≤ exampleOneParams.kPlus := by rw [exampleOneParams_kPlus]; norm_num
    have hkMinus : 0 ≤ exampleOneParams.kMinus := by rw [exampleOneParams_kMinus]; norm_num
    exact picardStageMap_lipschitz exampleOneParams dt C θPrev stepSolve u₁ u₂
      hC0 hStep hdt0 hkPlus hkMinus hθ hu₁ hu₂

/-- Strict Picard contraction bound on the second numerical benchmark parameter set for
`0 ≤ C ≤ 1` and `0 < dt ≤ 1 / 25000`. -/
theorem picardStageMap_exampleTwo_contraction {m : ℕ} (dt C : ℝ)
    (θPrev : Fin m → ℝ) (stepSolve : (Fin m → ℝ) → (Fin m → ℝ))
    (u₁ u₂ : Fin m → ℝ)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hStep : ∀ θ₁ θ₂ : Fin m → ℝ, ∀ j : Fin m,
      |stepSolve θ₁ j - stepSolve θ₂ j| ≤ C * |θ₁ j - θ₂ j|)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 25000)
    (hθ : ∀ j : Fin m, θPrev j ∈ Set.Icc 0 1)
    (hu₁ : ∀ j : Fin m, 0 ≤ u₁ j) (hu₂ : ∀ j : Fin m, 0 ≤ u₂ j) :
    ∃ L < (1 : ℝ), 0 ≤ L ∧ ∀ j : Fin m,
      |picardStageMap exampleTwoParams dt θPrev stepSolve u₁ j -
          picardStageMap exampleTwoParams dt θPrev stepSolve u₂ j| ≤
        L * |u₁ j - u₂ j| := by
  refine ⟨C * dt * exampleTwoParams.kPlus / (1 + dt * exampleTwoParams.kMinus),
    exampleTwoParams_contraction_lt_one hC0 hC1 hdt0 hdt1, ?_, ?_⟩
  · rw [exampleTwoParams_kPlus, exampleTwoParams_kMinus]
    positivity
  · have hkPlus : 0 ≤ exampleTwoParams.kPlus := by rw [exampleTwoParams_kPlus]; norm_num
    have hkMinus : 0 ≤ exampleTwoParams.kMinus := by rw [exampleTwoParams_kMinus]; norm_num
    exact picardStageMap_lipschitz exampleTwoParams dt C θPrev stepSolve u₁ u₂
      hC0 hStep hdt0 hkPlus hkMinus hθ hu₁ hu₂

end PicardContraction

end Papers.arxiv_2501_18939

end
