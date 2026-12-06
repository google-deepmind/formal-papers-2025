module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Apetrii, Emilian Bulgariu,
   Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, "Propagation of Love waves in linear
   elastic isotropic Cosserat materials", arXiv:2505.11103, https://arxiv.org/abs/2505.11103,
   DOI: https://doi.org/10.1098/rspa.2025.0433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11103.CosseratModel
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Space Love Wave Setup and Stress/PDE Reduction

Formalization of Section 3 (Eqs. (3.1)–(3.9)) of `arXiv:2505.11103v2`, proved under standard
Lean axioms.

## Main declarations

- **Half-space geometry, traction-free BC & depth decay (Section 3, Eqs. (3.1), (3.2))**:
  `loveHalfSpace`, `loveBoundary`, `loveOutwardNormal`, `SatisfiesTractionFreeBC`,
  `SatisfiesLoveAsymptoticDecay`.
- **Love antiplane ansatz & reduced `3 × 3` stress/couple-stress tensors (Eqs. (3.4), (3.5))**:
  `loveDisplacementField`, `loveMicrorotationField`, `loveForceStress`, `loveCoupleStress`,
  `loveForceStress_eq_forceStress_transpose`, `loveCoupleStress_eq_coupleStress_transpose`,
  `loveForceStress_transpose_eq_forceStress_cosseratStrain`,
  `loveCoupleStress_transpose_eq_neg_coupleStress_cosseratCurvature`.
- **Reduced equations of motion, boundary conditions & 3D Cosserat equivalence (Eqs. (3.6)–(3.9))**:
  `SatisfiesLoveStressBalance`, `satisfiesTractionFreeBC_love_iff_satisfiesLoveBC`,
  `satisfiesLovePDE_iff_satisfiesCosseratPDE`, `satisfiesLoveStressBalance_iff_satisfiesLovePDE`.

## Formalization Notes

- **Section 3 gradient transpose convention (`arXiv:2505.11103v2`, Eq. (3.4))**:
  Section 3 displays `Du` as the transpose `(∂u_j/∂x_i)` of the row-gradient Jacobian
  `(∂u_i/∂x_l)` used in Section 2.1 (Eq. (2.6)) and Appendix A, reversing the relative sign of
  `Anti(ϑ)` and transposing the stress and couple-stress matrices (`σᵀ n = 0`, `mᵀ n = 0`).
  Accordingly, `(loveForceStress M u₃ ϑ₁ ϑ₂ x t)ᵀ` equals
  `forceStress M (cosseratStrain u (-ϑ) x)`, `(loveCoupleStress M ϑ₁ ϑ₂ x t)ᵀ` equals
  `-coupleStress M (cosseratCurvature (-ϑ) x)`, and `(u₃, ϑ₁, ϑ₂)` satisfies the reduced Love
  PDE (Eq. (3.8)) if and only if `(u₃, -ϑ₁, -ϑ₂)` satisfies the 3D Cosserat PDE (Eq. (2.6)) on
  `x₂ ≥ 0` (`satisfiesLovePDE_iff_satisfiesCosseratPDE`).
-/

public section

namespace Papers.arxiv_2505_11103

open Matrix Filter
open TauCeti (crossProductMatrix_apply)

/-! ### Section 3: Half-Space Geometry, Boundary & Asymptotic Decay -/

/-- Elastic half-space `Σ = {(x₁, x₂, x₃) ∈ ℝ³ | x₂ ≥ 0}`. -/
@[nolint defsWithUnderscore]
def loveHalfSpace : Set (Fin 3 → ℝ) := {x | 0 ≤ x 1}
theorem loveHalfSpace_def : loveHalfSpace = {x : Fin 3 → ℝ | 0 ≤ x 1} := by rfl
@[simp, grind =] theorem mem_loveHalfSpace_iff (x : Fin 3 → ℝ) :
    x ∈ loveHalfSpace ↔ 0 ≤ x 1 := by rfl

/-- Free surface `∂Σ = {(x₁, 0, x₃) ∈ ℝ³}` at depth `x₂ = 0`. -/
@[nolint defsWithUnderscore]
def loveBoundary : Set (Fin 3 → ℝ) := {x | x 1 = 0}
theorem loveBoundary_def : loveBoundary = {x : Fin 3 → ℝ | x 1 = 0} := by rfl
@[simp, grind =] theorem mem_loveBoundary_iff (x : Fin 3 → ℝ) :
    x ∈ loveBoundary ↔ x 1 = 0 := by rfl

/-- Outward unit normal `n = (0, -1, 0)ᵀ` to the half-space `x₂ ≥ 0`. -/
@[nolint defsWithUnderscore]
def loveOutwardNormal : Fin 3 → ℝ := ![0, -1, 0]
theorem loveOutwardNormal_def : loveOutwardNormal = ![0, -1, 0] := by rfl
@[simp, grind =] theorem loveOutwardNormal_apply_zero : loveOutwardNormal 0 = 0 := by rfl
@[simp, grind =] theorem loveOutwardNormal_apply_one : loveOutwardNormal 1 = -1 := by rfl
@[simp, grind =] theorem loveOutwardNormal_apply_two : loveOutwardNormal 2 = 0 := by rfl

/-- Traction-free surface boundary condition (Eqs. (3.1), (3.7)): `σᵀ n = 0` and
`mᵀ n = 0` on `x₂ = 0`. -/
@[nolint defsWithUnderscore]
def SatisfiesTractionFreeBC
    (σ m : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ x ∈ loveBoundary, ∀ t : ℝ,
    (σ x t)ᵀ *ᵥ loveOutwardNormal = 0 ∧ (m x t)ᵀ *ᵥ loveOutwardNormal = 0

theorem satisfiesTractionFreeBC_def (σ m : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesTractionFreeBC σ m = ∀ x ∈ loveBoundary, ∀ t : ℝ,
      (σ x t)ᵀ *ᵥ loveOutwardNormal = 0 ∧ (m x t)ᵀ *ᵥ loveOutwardNormal = 0 := by rfl

@[simp, grind =] theorem satisfiesTractionFreeBC_iff
    (σ m : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesTractionFreeBC σ m ↔ ∀ x ∈ loveBoundary, ∀ t : ℝ,
      (σ x t)ᵀ *ᵥ loveOutwardNormal = 0 ∧ (m x t)ᵀ *ᵥ loveOutwardNormal = 0 := by rfl

/-- Asymptotic depth decay condition (Eq. (3.2)) as `x₂ → +∞` for all `x₁ ∈ ℝ` and `t ≥ 0`. -/
@[nolint defsWithUnderscore]
def SatisfiesLoveAsymptoticDecay (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x₁ t : ℝ, 0 ≤ t →
    Tendsto (fun x₂ : ℝ ↦ u₃ x₁ x₂ t) atTop (nhds 0) ∧
    Tendsto (fun x₂ : ℝ ↦ ϑ₁ x₁ x₂ t) atTop (nhds 0) ∧
    Tendsto (fun x₂ : ℝ ↦ ϑ₂ x₁ x₂ t) atTop (nhds 0) ∧
    Tendsto (fun x₂ : ℝ ↦ (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ s x₂ t) x₁ -
      2 * M.μ_c * ϑ₂ x₁ x₂ t) atTop (nhds 0) ∧
    Tendsto (fun x₂ : ℝ ↦ (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) x₂ +
      2 * M.μ_c * ϑ₁ x₁ x₂ t) atTop (nhds 0) ∧
    Tendsto (fun x₂ : ℝ ↦ M.μ_e * M.L_c ^ 2 *
      (M.α₃ * deriv (fun s ↦ ϑ₁ s x₂ t) x₁ + M.α₃ * deriv (fun s ↦ ϑ₂ x₁ s t) x₂)) atTop (nhds 0)

theorem satisfiesLoveAsymptoticDecay_def (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLoveAsymptoticDecay M u₃ ϑ₁ ϑ₂ = ∀ x₁ t : ℝ, 0 ≤ t →
      Tendsto (fun x₂ : ℝ ↦ u₃ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ ϑ₁ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ ϑ₂ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ s x₂ t) x₁ -
        2 * M.μ_c * ϑ₂ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) x₂ +
        2 * M.μ_c * ϑ₁ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ M.μ_e * M.L_c ^ 2 *
        (M.α₃ * deriv (fun s ↦ ϑ₁ s x₂ t) x₁ + M.α₃ * deriv (fun s ↦ ϑ₂ x₁ s t) x₂))
        atTop (nhds 0) := by rfl

@[simp, grind =] theorem satisfiesLoveAsymptoticDecay_iff (M : CosseratMaterial)
    (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLoveAsymptoticDecay M u₃ ϑ₁ ϑ₂ ↔ ∀ x₁ t : ℝ, 0 ≤ t →
      Tendsto (fun x₂ : ℝ ↦ u₃ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ ϑ₁ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ ϑ₂ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ s x₂ t) x₁ -
        2 * M.μ_c * ϑ₂ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) x₂ +
        2 * M.μ_c * ϑ₁ x₁ x₂ t) atTop (nhds 0) ∧
      Tendsto (fun x₂ : ℝ ↦ M.μ_e * M.L_c ^ 2 *
        (M.α₃ * deriv (fun s ↦ ϑ₁ s x₂ t) x₁ + M.α₃ * deriv (fun s ↦ ϑ₂ x₁ s t) x₂))
        atTop (nhds 0) := by rfl

/-! ### Section 3 (Eqs. (3.4), (3.5)): Love Ansatz & Stresses -/

/-- Antiplane 3D displacement field `u(x, t) = (0, 0, u₃(x₁, x₂, t))ᵀ` for Love waves. -/
@[nolint defsWithUnderscore]
def loveDisplacementField (u₃ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![0, 0, u₃ (x 0) (x 1) t]
theorem loveDisplacementField_def (u₃ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    loveDisplacementField u₃ x t = ![0, 0, u₃ (x 0) (x 1) t] := by rfl
@[simp, grind =] theorem loveDisplacementField_apply_zero (u₃ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : loveDisplacementField u₃ x t 0 = 0 := by rfl
@[simp, grind =] theorem loveDisplacementField_apply_one (u₃ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : loveDisplacementField u₃ x t 1 = 0 := by rfl
@[simp, grind =] theorem loveDisplacementField_apply_two (u₃ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : loveDisplacementField u₃ x t 2 = u₃ (x 0) (x 1) t := by rfl

/-- In-plane 3D microrotation field `ϑ(x, t) = (ϑ₁(x₁, x₂, t), ϑ₂(x₁, x₂, t), 0)ᵀ`. -/
@[nolint defsWithUnderscore]
def loveMicrorotationField (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![ϑ₁ (x 0) (x 1) t, ϑ₂ (x 0) (x 1) t, 0]
theorem loveMicrorotationField_def (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    loveMicrorotationField ϑ₁ ϑ₂ x t = ![ϑ₁ (x 0) (x 1) t, ϑ₂ (x 0) (x 1) t, 0] := by rfl
@[simp, grind =] theorem loveMicrorotationField_apply_zero (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : loveMicrorotationField ϑ₁ ϑ₂ x t 0 = ϑ₁ (x 0) (x 1) t := by rfl
@[simp, grind =] theorem loveMicrorotationField_apply_one (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : loveMicrorotationField ϑ₁ ϑ₂ x t 1 = ϑ₂ (x 0) (x 1) t := by rfl
@[simp, grind =] theorem loveMicrorotationField_apply_two (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : loveMicrorotationField ϑ₁ ϑ₂ x t 2 = 0 := by rfl

/-- Explicit `3 × 3` Love-wave force-stress tensor (Eq. (3.4)). -/
@[nolint defsWithUnderscore]
noncomputable def loveForceStress (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, 0,
        (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ s (x 1) t) (x 0) - 2 * M.μ_c * ϑ₂ (x 0) (x 1) t],
      ![0, 0,
        (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ (x 0) s t) (x 1) + 2 * M.μ_c * ϑ₁ (x 0) (x 1) t],
      ![(M.μ_e - M.μ_c) * deriv (fun s ↦ u₃ s (x 1) t) (x 0) + 2 * M.μ_c * ϑ₂ (x 0) (x 1) t,
        (M.μ_e - M.μ_c) * deriv (fun s ↦ u₃ (x 0) s t) (x 1) - 2 * M.μ_c * ϑ₁ (x 0) (x 1) t, 0]]

theorem loveForceStress_def (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    loveForceStress M u₃ ϑ₁ ϑ₂ x t = Matrix.of
      ![![0, 0, (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ s (x 1) t) (x 0) -
          2 * M.μ_c * ϑ₂ (x 0) (x 1) t],
        ![0, 0, (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ (x 0) s t) (x 1) +
          2 * M.μ_c * ϑ₁ (x 0) (x 1) t],
        ![(M.μ_e - M.μ_c) * deriv (fun s ↦ u₃ s (x 1) t) (x 0) + 2 * M.μ_c * ϑ₂ (x 0) (x 1) t,
          (M.μ_e - M.μ_c) * deriv (fun s ↦ u₃ (x 0) s t) (x 1) - 2 * M.μ_c * ϑ₁ (x 0) (x 1) t,
          0]] := by rfl

/-- Explicit `3 × 3` Love-wave couple-stress tensor (Eq. (3.5)). -/
@[nolint defsWithUnderscore]
noncomputable def loveCoupleStress (M : CosseratMaterial) (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![M.μ_e * M.L_c ^ 2 * ((2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₁ s (x 1) t) (x 0) +
          M.α₃ * deriv (fun s ↦ ϑ₂ (x 0) s t) (x 1)),
        M.μ_e * M.L_c ^ 2 * ((M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₁ (x 0) s t) (x 1) +
          (M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₂ s (x 1) t) (x 0)), 0],
      ![M.μ_e * M.L_c ^ 2 * ((M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₁ (x 0) s t) (x 1) +
          (M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₂ s (x 1) t) (x 0)),
        M.μ_e * M.L_c ^ 2 * (M.α₃ * deriv (fun s ↦ ϑ₁ s (x 1) t) (x 0) +
          (2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₂ (x 0) s t) (x 1)), 0],
      ![0, 0, M.μ_e * M.L_c ^ 2 * (M.α₃ * deriv (fun s ↦ ϑ₁ s (x 1) t) (x 0) +
          M.α₃ * deriv (fun s ↦ ϑ₂ (x 0) s t) (x 1))]]

theorem loveCoupleStress_def (M : CosseratMaterial) (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    loveCoupleStress M ϑ₁ ϑ₂ x t = Matrix.of
      ![![M.μ_e * M.L_c ^ 2 * ((2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₁ s (x 1) t) (x 0) +
            M.α₃ * deriv (fun s ↦ ϑ₂ (x 0) s t) (x 1)),
          M.μ_e * M.L_c ^ 2 * ((M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₁ (x 0) s t) (x 1) +
            (M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₂ s (x 1) t) (x 0)), 0],
        ![M.μ_e * M.L_c ^ 2 * ((M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₁ (x 0) s t) (x 1) +
            (M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₂ s (x 1) t) (x 0)),
          M.μ_e * M.L_c ^ 2 * (M.α₃ * deriv (fun s ↦ ϑ₁ s (x 1) t) (x 0) +
            (2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₂ (x 0) s t) (x 1)), 0],
        ![0, 0, M.μ_e * M.L_c ^ 2 * (M.α₃ * deriv (fun s ↦ ϑ₁ s (x 1) t) (x 0) +
            M.α₃ * deriv (fun s ↦ ϑ₂ (x 0) s t) (x 1))]] := by rfl

/-- Under Section 3's transposed gradient convention `(Du)ᵀ`, `loveForceStress` coincides
entry-for-entry with `forceStress M ((spatialGrad u)ᵀ - Anti(ϑ))`. -/
theorem loveForceStress_eq_forceStress_transpose (M : CosseratMaterial)
    (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    loveForceStress M u₃ ϑ₁ ϑ₂ x t =
      forceStress M ((spatialGrad (fun y ↦ loveDisplacementField u₃ y t) x)ᵀ -
        TauCeti.crossProductMatrix ℝ (loveMicrorotationField ϑ₁ ϑ₂ x t)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [loveForceStress_def, forceStress_apply, spatialGrad_apply,
      crossProductMatrix_apply, Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Under Section 3's transposed gradient convention `(Dϑ)ᵀ`, `loveCoupleStress` coincides
entry-for-entry with `coupleStress M (spatialGrad ϑ)ᵀ`. -/
theorem loveCoupleStress_eq_coupleStress_transpose (M : CosseratMaterial)
    (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    loveCoupleStress M ϑ₁ ϑ₂ x t =
      coupleStress M (spatialGrad (fun y ↦ loveMicrorotationField ϑ₁ ϑ₂ y t) x)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [loveCoupleStress_def, coupleStress_apply, spatialGrad_apply, Matrix.trace,
      Fin.sum_univ_three, -mul_eq_mul_left_iff] <;> ring

/-- Exact transpose relation connecting `loveForceStress` to the Section 2.1 force-stress tensor
on `(loveDisplacementField u₃, loveMicrorotationField (-ϑ₁) (-ϑ₂))`. -/
theorem loveForceStress_transpose_eq_forceStress_cosseratStrain (M : CosseratMaterial)
    (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    (loveForceStress M u₃ ϑ₁ ϑ₂ x t)ᵀ =
      forceStress M (cosseratStrain (fun y ↦ loveDisplacementField u₃ y t)
        (fun y ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t) x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [loveForceStress_def, forceStress_apply, cosseratStrain_def, spatialGrad_apply,
      crossProductMatrix_apply, Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Exact transpose relation connecting `loveCoupleStress` to the negated Section 2.1
couple-stress tensor on `loveMicrorotationField (-ϑ₁) (-ϑ₂)`. -/
theorem loveCoupleStress_transpose_eq_neg_coupleStress_cosseratCurvature (M : CosseratMaterial)
    (ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    (loveCoupleStress M ϑ₁ ϑ₂ x t)ᵀ =
      -coupleStress M (cosseratCurvature (fun y ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t) x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [loveCoupleStress_def, coupleStress_apply, cosseratCurvature_apply, spatialGrad_apply,
      Matrix.trace, Fin.sum_univ_three] <;> ring

/-! ### Section 3 (Eqs. (3.6)–(3.9)): Reduced Balance, Boundary & 3D PDE Equivalence -/

private lemma forall_fin3_iff {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Traction-free surface boundary condition (Eqs. (3.1), (3.7)) for `loveForceStress` and
`loveCoupleStress` is equivalent to `SatisfiesLoveBC` (Eq. (3.9)). -/
theorem satisfiesTractionFreeBC_love_iff_satisfiesLoveBC (M : CosseratMaterial)
    (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesTractionFreeBC (loveForceStress M u₃ ϑ₁ ϑ₂) (loveCoupleStress M ϑ₁ ϑ₂) ↔
      SatisfiesLoveBC M u₃ ϑ₁ ϑ₂ := by
  rw [satisfiesTractionFreeBC_iff, satisfiesLoveBC_iff]
  have hrow_σ : ∀ x₁ t : ℝ,
      ((loveForceStress M u₃ ϑ₁ ϑ₂ ![x₁, 0, 0] t)ᵀ *ᵥ loveOutwardNormal = 0) ↔
        (M.μ_e + M.μ_c) * deriv (fun s ↦ u₃ x₁ s t) 0 + 2 * M.μ_c * ϑ₁ x₁ 0 t = 0 := by
    intro x₁ t; rw [funext_iff, forall_fin3_iff]
    simp only [loveForceStress_def, loveOutwardNormal_def, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, mul_zero, mul_neg, mul_one,
      zero_add, add_zero, neg_zero, true_and]
    constructor <;> intro h <;> linear_combination -h
  have hrow_m : ∀ x₁ t : ℝ,
      ((loveCoupleStress M ϑ₁ ϑ₂ ![x₁, 0, 0] t)ᵀ *ᵥ loveOutwardNormal = 0) ↔
        (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂) * deriv (fun s ↦ ϑ₁ x₁ s t) 0 +
            M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) * deriv (fun s ↦ ϑ₂ s 0 t) x₁ = 0 ∧
          M.μ_e * M.L_c ^ 2 * M.α₃ * deriv (fun s ↦ ϑ₁ s 0 t) x₁ +
            M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃) * deriv (fun s ↦ ϑ₂ x₁ s t) 0 = 0) := by
    intro x₁ t; rw [funext_iff, forall_fin3_iff]
    simp only [loveCoupleStress_def, loveOutwardNormal_def, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, mul_zero, mul_neg, mul_one,
      zero_add, add_zero, neg_zero, and_true]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination -h0, by linear_combination -h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linear_combination -h0, by linear_combination -h1⟩⟩
  constructor
  · intro h x₁ t; obtain ⟨hσ, hm⟩ := h ![x₁, 0, 0] rfl t
    exact ⟨(hrow_σ x₁ t).mp hσ, (hrow_m x₁ t).mp hm⟩
  · intro h x hx t; rw [mem_loveBoundary_iff] at hx
    have hσ_i : loveForceStress M u₃ ϑ₁ ϑ₂ x t = loveForceStress M u₃ ϑ₁ ϑ₂ ![x 0, 0, 0] t := by
      simp [loveForceStress_def, hx]
    have hm_i : loveCoupleStress M ϑ₁ ϑ₂ x t = loveCoupleStress M ϑ₁ ϑ₂ ![x 0, 0, 0] t := by
      simp [loveCoupleStress_def, hx]
    rw [hσ_i, hm_i]; obtain ⟨h1, h2, h3⟩ := h (x 0) t
    exact ⟨(hrow_σ (x 0) t).mpr h1, (hrow_m (x 0) t).mpr ⟨h2, h3⟩⟩

private lemma deriv_neg_fun (f : ℝ → ℝ) (t : ℝ) : deriv (fun s : ℝ ↦ -f s) t = -deriv f t := by
  simp

private lemma deriv_deriv_neg_at (f : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ -f τ)) t = -deriv (deriv f) t := by
  have h1 : deriv (fun τ : ℝ ↦ -f τ) = fun τ ↦ -deriv f τ := funext fun τ ↦ deriv_neg_fun f τ
  rw [h1, deriv_neg_fun]

private lemma partialDeriv_zero_fun (l : Fin 3) :
    partialDeriv l (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
  funext fun x ↦ by simp [partialDeriv_apply]

private lemma partialDeriv_neg_fun (l : Fin 3) (g : (Fin 3 → ℝ) → ℝ) :
    partialDeriv l (fun y ↦ -g y) = fun y ↦ -partialDeriv l g y :=
  funext fun y ↦ by rw [partialDeriv_apply, partialDeriv_apply, deriv_neg_fun]

/-- Exact equivalence between the reduced 2D Love-wave PDE (Eq. (3.8)) and the full 3D
Cosserat PDE (Eq. (2.6)) on `loveHalfSpace` for `(u₃, -ϑ₁, -ϑ₂)` when `ϑ₂` has continuous
second spatial derivatives. -/
theorem satisfiesLovePDE_iff_satisfiesCosseratPDE (M : CosseratMaterial)
    {u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ}
    (hϑ₂ : ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₂ p.1 p.2 t) (x₁, x₂)) :
    SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ ↔
      SatisfiesCosseratPDE M (loveDisplacementField u₃)
        (loveMicrorotationField (-ϑ₁) (-ϑ₂)) loveHalfSpace := by
  rw [satisfiesLovePDE_iff, satisfiesCosseratPDE_iff]
  have hproj0 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hproj1 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  have hu01 : ∀ (z : Fin 3 → ℝ) (s : ℝ), Function.update z 0 s 1 = z 1 :=
    fun z s ↦ Function.update_of_ne (by decide) s z
  have hu10 : ∀ (z : Fin 3 → ℝ) (s : ℝ), Function.update z 1 s 0 = z 0 :=
    fun z s ↦ Function.update_of_ne (by decide) s z
  have hu20 : ∀ (z : Fin 3 → ℝ) (s : ℝ), Function.update z 2 s 0 = z 0 :=
    fun z s ↦ Function.update_of_ne (by decide) s z
  have hu21 : ∀ (z : Fin 3 → ℝ) (s : ℝ), Function.update z 2 s 1 = z 1 :=
    fun z s ↦ Function.update_of_ne (by decide) s z
  have hpt : ∀ (x : Fin 3 → ℝ) (t : ℝ), 0 ≤ x 1 →
      ((∀ i : Fin 3,
        M.ρ * deriv (deriv (fun τ ↦ loveDisplacementField u₃ x τ i)) t =
          (M.μ_e + M.μ_c) * (∑ l : Fin 3, partialDeriv l
            (partialDeriv l (fun y ↦ loveDisplacementField u₃ y t i)) x) +
          (M.μ_e - M.μ_c + M.«λ_e») * (∑ l : Fin 3, partialDeriv l
            (partialDeriv i (fun y ↦ loveDisplacementField u₃ y t l)) x) +
          2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
            Matrix.leviCivita3 i l s *
              partialDeriv l (fun y ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t s) x) ∧
        M.ρ * M.j * M.μ_e * M.τ_c ^ 2 *
            deriv (deriv (fun τ ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) x τ i)) t =
          M.μ_e * M.L_c ^ 2 *
            ((M.α₁ + M.α₂) * (∑ l : Fin 3, partialDeriv l
              (partialDeriv l (fun y ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t i)) x) +
            (M.α₁ - M.α₂ + M.α₃) * (∑ l : Fin 3, partialDeriv l
              (partialDeriv i (fun y ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t l)) x)) +
          2 * M.μ_c * (∑ l : Fin 3, ∑ s : Fin 3,
            Matrix.leviCivita3 i s l * partialDeriv s (fun y ↦ loveDisplacementField u₃ y t l) x) -
          4 * M.μ_c * loveMicrorotationField (-ϑ₁) (-ϑ₂) x t i) ↔
      (M.ρ * deriv (deriv (fun τ ↦ u₃ (x 0) (x 1) τ)) t =
        (M.μ_e + M.μ_c) *
          (deriv (deriv (fun s ↦ u₃ s (x 1) t)) (x 0) +
            deriv (deriv (fun s ↦ u₃ (x 0) s t)) (x 1)) -
        2 * M.μ_c * deriv (fun s ↦ ϑ₂ s (x 1) t) (x 0) +
        2 * M.μ_c * deriv (fun s ↦ ϑ₁ (x 0) s t) (x 1) ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ (x 0) (x 1) τ)) t =
        M.μ_e * M.L_c ^ 2 *
          ((2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₁ s (x 1) t)) (x 0) +
            (M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₁ (x 0) s t)) (x 1) +
            (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₂ s₁ s₂ t) (x 1)) (x 0)) -
        2 * M.μ_c * deriv (fun s ↦ u₃ (x 0) s t) (x 1) - 4 * M.μ_c * ϑ₁ (x 0) (x 1) t ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ (x 0) (x 1) τ)) t =
        M.μ_e * M.L_c ^ 2 *
          ((M.α₁ + M.α₂) * deriv (deriv (fun s ↦ ϑ₂ s (x 1) t)) (x 0) +
            (2 * M.α₁ + M.α₃) * deriv (deriv (fun s ↦ ϑ₂ (x 0) s t)) (x 1) +
            (M.α₁ - M.α₂ + M.α₃) * deriv (fun s₁ ↦ deriv (fun s₂ ↦ ϑ₁ s₁ s₂ t) (x 1)) (x 0)) +
        2 * M.μ_c * deriv (fun s ↦ u₃ s (x 1) t) (x 0) - 4 * M.μ_c * ϑ₂ (x 0) (x 1) t)) := by
    intro x t hx
    have hc2 := partialDeriv_comm
      ((hϑ₂ (x 0) (x 1) t hx).comp₂ hproj0.contDiffAt hproj1.contDiffAt) 1 0
    dsimp only at hc2
    rw [forall_fin3_iff]
    simp only [loveDisplacementField_apply_zero, loveDisplacementField_apply_one,
      loveDisplacementField_apply_two, loveMicrorotationField_apply_zero,
      loveMicrorotationField_apply_one, loveMicrorotationField_apply_two,
      Pi.neg_apply, Fin.sum_univ_three, Fin.isValue, deriv_const', deriv_deriv_neg_at,
      partialDeriv_zero_fun, partialDeriv_neg_fun, hc2,
      Matrix.leviCivita3_012, Matrix.leviCivita3_120, Matrix.leviCivita3_201,
      Matrix.leviCivita3_021, Matrix.leviCivita3_210, Matrix.leviCivita3_102,
      Matrix.leviCivita3_self_left, Matrix.leviCivita3_self_right, Matrix.leviCivita3_self_outer,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    simp only [partialDeriv_apply, Function.update_self, hu01, hu10, hu20, hu21, deriv_const',
      neg_zero, mul_zero, add_zero, true_and, and_true]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦
        ⟨by linear_combination h2, by linear_combination -h0, by linear_combination -h1⟩,
      fun ⟨he1, he2, he3⟩ ↦
        ⟨by linear_combination -he2, by linear_combination -he3, by linear_combination he1⟩⟩
  constructor
  · intro h x hx t; rw [mem_loveHalfSpace_iff] at hx
    exact (hpt x t hx).mpr (h (x 0) (x 1) t hx)
  · intro h x₁ x₂ t hx; let x : Fin 3 → ℝ := ![x₁, x₂, 0]
    simpa [x] using (hpt x t hx).mp (h x hx t)

/-- Reduced stress-balance equations of motion (Eq. (3.6)) on `loveHalfSpace` in terms of the
`3 × 3` stress and couple-stress tensors `σ` and `m`. -/
@[nolint defsWithUnderscore]
def SatisfiesLoveStressBalance (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (σ m : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ x ∈ loveHalfSpace, ∀ t : ℝ,
    M.ρ * deriv (deriv (fun τ ↦ u₃ (x 0) (x 1) τ)) t =
      partialDeriv 0 (fun y ↦ σ y t 0 2) x + partialDeriv 1 (fun y ↦ σ y t 1 2) x ∧
    M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ (x 0) (x 1) τ)) t =
      partialDeriv 0 (fun y ↦ m y t 0 0) x + partialDeriv 1 (fun y ↦ m y t 1 0) x -
        σ x t 1 2 + σ x t 2 1 ∧
    M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ (x 0) (x 1) τ)) t =
      partialDeriv 0 (fun y ↦ m y t 0 1) x + partialDeriv 1 (fun y ↦ m y t 1 1) x +
        σ x t 0 2 - σ x t 2 0

theorem satisfiesLoveStressBalance_def (M : CosseratMaterial) (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ)
    (σ m : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesLoveStressBalance M u₃ ϑ₁ ϑ₂ σ m = ∀ x ∈ loveHalfSpace, ∀ t : ℝ,
      M.ρ * deriv (deriv (fun τ ↦ u₃ (x 0) (x 1) τ)) t =
        partialDeriv 0 (fun y ↦ σ y t 0 2) x + partialDeriv 1 (fun y ↦ σ y t 1 2) x ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ (x 0) (x 1) τ)) t =
        partialDeriv 0 (fun y ↦ m y t 0 0) x + partialDeriv 1 (fun y ↦ m y t 1 0) x -
          σ x t 1 2 + σ x t 2 1 ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ (x 0) (x 1) τ)) t =
        partialDeriv 0 (fun y ↦ m y t 0 1) x + partialDeriv 1 (fun y ↦ m y t 1 1) x +
          σ x t 0 2 - σ x t 2 0 := by rfl

@[simp, grind =] theorem satisfiesLoveStressBalance_iff (M : CosseratMaterial)
    (u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ) (σ m : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesLoveStressBalance M u₃ ϑ₁ ϑ₂ σ m ↔ ∀ x ∈ loveHalfSpace, ∀ t : ℝ,
      M.ρ * deriv (deriv (fun τ ↦ u₃ (x 0) (x 1) τ)) t =
        partialDeriv 0 (fun y ↦ σ y t 0 2) x + partialDeriv 1 (fun y ↦ σ y t 1 2) x ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₁ (x 0) (x 1) τ)) t =
        partialDeriv 0 (fun y ↦ m y t 0 0) x + partialDeriv 1 (fun y ↦ m y t 1 0) x -
          σ x t 1 2 + σ x t 2 1 ∧
      M.ρ * M.j * M.μ_e * M.τ_c ^ 2 * deriv (deriv (fun τ ↦ ϑ₂ (x 0) (x 1) τ)) t =
        partialDeriv 0 (fun y ↦ m y t 0 1) x + partialDeriv 1 (fun y ↦ m y t 1 1) x +
          σ x t 0 2 - σ x t 2 0 := by rfl

/-- Under spatial `C²` regularity of `(u₃, ϑ₁, ϑ₂)`, the reduced stress-balance system
(Eq. (3.6)) for `(loveForceStress, loveCoupleStress)` is equivalent to `SatisfiesLovePDE`
(Eq. (3.8)). -/
theorem satisfiesLoveStressBalance_iff_satisfiesLovePDE (M : CosseratMaterial)
    {u₃ ϑ₁ ϑ₂ : ℝ → ℝ → ℝ → ℝ}
    (hu₃ : ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u₃ p.1 p.2 t) (x₁, x₂))
    (hϑ₁ : ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₁ p.1 p.2 t) (x₁, x₂))
    (hϑ₂ : ∀ x₁ x₂ t : ℝ, 0 ≤ x₂ →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ϑ₂ p.1 p.2 t) (x₁, x₂)) :
    SatisfiesLoveStressBalance M u₃ ϑ₁ ϑ₂ (loveForceStress M u₃ ϑ₁ ϑ₂)
        (loveCoupleStress M ϑ₁ ϑ₂) ↔
      SatisfiesLovePDE M u₃ ϑ₁ ϑ₂ := by
  have hproj0 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hproj1 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  let e0 : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let e1 : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let e2 : ℝ →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hu_cd : ∀ x ∈ loveHalfSpace, ∀ t : ℝ,
      ContDiffAt ℝ 2 (fun y ↦ loveDisplacementField u₃ y t) x := by
    intro x hx t
    have hfun : (fun y : Fin 3 → ℝ ↦ loveDisplacementField u₃ y t) =
        fun y ↦ e2 (u₃ (y 0) (y 1) t) := by ext y i; fin_cases i <;> simp [e2]
    rw [hfun]
    exact (e2.contDiff (n := 2)).contDiffAt.comp x
      ((hu₃ (x 0) (x 1) t hx).comp₂ hproj0.contDiffAt hproj1.contDiffAt)
  have hϑ_cd : ∀ x ∈ loveHalfSpace, ∀ t : ℝ,
      ContDiffAt ℝ 2 (fun y ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t) x := by
    intro x hx t
    have hfun : (fun y : Fin 3 → ℝ ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) y t) =
        fun y ↦ (-e0) (ϑ₁ (y 0) (y 1) t) + (-e1) (ϑ₂ (y 0) (y 1) t) := by
      ext y i; fin_cases i <;> simp [e0, e1]
    rw [hfun]
    have ht1 : ContDiffAt ℝ 2 (fun y ↦ (-e0) (ϑ₁ (y 0) (y 1) t)) x :=
      ((-e0).contDiff (n := 2)).contDiffAt.comp x
        ((hϑ₁ (x 0) (x 1) t hx).comp₂ hproj0.contDiffAt hproj1.contDiffAt)
    have ht2 : ContDiffAt ℝ 2 (fun y ↦ (-e1) (ϑ₂ (y 0) (y 1) t)) x :=
      ((-e1).contDiff (n := 2)).contDiffAt.comp x
        ((hϑ₂ (x 0) (x 1) t hx).comp₂ hproj0.contDiffAt hproj1.contDiffAt)
    exact ht1.add ht2
  rw [satisfiesLovePDE_iff_satisfiesCosseratPDE M hϑ₂,
    satisfiesCosseratPDE_iff_tensorDiv M hu_cd hϑ_cd, satisfiesLoveStressBalance_iff]
  have hu20 : ∀ (z : Fin 3 → ℝ) (s : ℝ), Function.update z 2 s 0 = z 0 :=
    fun z s ↦ Function.update_of_ne (by decide) s z
  have hu21 : ∀ (z : Fin 3 → ℝ) (s : ℝ), Function.update z 2 s 1 = z 1 :=
    fun z s ↦ Function.update_of_ne (by decide) s z
  have hσ_eq : ∀ y t, forceStress M (cosseratStrain (fun z ↦ loveDisplacementField u₃ z t)
      (fun z ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) z t) y) = (loveForceStress M u₃ ϑ₁ ϑ₂ y t)ᵀ :=
    fun y t ↦ (loveForceStress_transpose_eq_forceStress_cosseratStrain M u₃ ϑ₁ ϑ₂ y t).symm
  have hm_eq : ∀ y t, coupleStress M (cosseratCurvature
      (fun z ↦ loveMicrorotationField (-ϑ₁) (-ϑ₂) z t) y) = -(loveCoupleStress M ϑ₁ ϑ₂ y t)ᵀ :=
    fun y t ↦ by rw [loveCoupleStress_transpose_eq_neg_coupleStress_cosseratCurvature, neg_neg]
  refine forall₂_congr fun x hx ↦ forall_congr' fun t ↦ ?_
  rw [forall_fin3_iff]
  simp only [hσ_eq, hm_eq, tensorDiv_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.neg_apply, Matrix.transpose_apply, deriv_neg_fun, CosseratMaterial.microInertia_def,
    loveDisplacementField_apply_zero, loveDisplacementField_apply_one,
    loveDisplacementField_apply_two, loveMicrorotationField_apply_zero,
    loveMicrorotationField_apply_one, loveMicrorotationField_apply_two,
    Pi.neg_apply, deriv_deriv_neg_at, axlVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    loveForceStress_def, loveCoupleStress_def, Matrix.of_apply,
    partialDeriv_apply, hu20, hu21, deriv_const', neg_zero, add_zero, sub_self,
    zero_div, mul_zero, true_and, and_true]
  exact ⟨fun ⟨eq1, eq2, eq3⟩ ↦
      ⟨by linear_combination -eq2, by linear_combination -eq3, by linear_combination eq1⟩,
    fun ⟨h0, h1, h2⟩ ↦
      ⟨by linear_combination h2, by linear_combination -h0, by linear_combination -h1⟩⟩

end Papers.arxiv_2505_11103
