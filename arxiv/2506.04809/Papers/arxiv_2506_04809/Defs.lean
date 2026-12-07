module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Geometric Carriers and Coordinate Definitions

Thin shared definitions for three-dimensional Euclidean space `E3`, unit sphere `S2`, point-pair
kinematics (`dispVec`, `dispDist`, `unitDir`, `retardedTime`), field-point-aligned orthonormal
frames `RotatedSphereFrame`, rotated spherical coordinates, and the geometric direction factors
$f_0, f_1, f_2, f_3$ from Section 2 (Eq. (1), `Manuscript.tex:164–184`) and Section 2.3
(Eqs. (16a)–(16c), `Manuscript.tex:567–611`) of `Manuscript.tex`.
-/

public section

noncomputable section

open Metric
open scoped Real

namespace Papers.arxiv_2506_04809

/-- Three-dimensional Euclidean ambient space $\mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Alias for three-dimensional Euclidean ambient space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := E3

/-! ### Point-pair kinematics -/

/-- Displacement vector $\mathbf{r} = \mathbf{x} - \mathbf{y}$ from source point $\mathbf{y}$
to field point $\mathbf{x}$. -/
@[expose] def dispVec (x y : E3) : E3 := x - y

theorem dispVec_def (x y : E3) : dispVec x y = x - y := rfl

@[simp, grind =]
theorem dispVec_apply (x y : E3) : dispVec x y = x - y := rfl

/-- Euclidean distance $R = \|\mathbf{x} - \mathbf{y}\|$ between source and field points. -/
@[expose] def dispDist (x y : E3) : ℝ := ‖x - y‖

theorem dispDist_def (x y : E3) : dispDist x y = ‖x - y‖ := rfl

@[simp, grind =]
theorem dispDist_apply (x y : E3) : dispDist x y = ‖x - y‖ := rfl

/-- Unit radiation vector
$\hat{\mathbf{r}} = (\mathbf{x} - \mathbf{y}) / \|\mathbf{x} - \mathbf{y}\|$
(totalized to `0` when $\mathbf{x} = \mathbf{y}$). -/
@[expose] def unitDir (x y : E3) : E3 := ‖x - y‖⁻¹ • (x - y)

theorem unitDir_def (x y : E3) : unitDir x y = ‖x - y‖⁻¹ • (x - y) := rfl

@[simp, grind =]
theorem unitDir_apply (x y : E3) : unitDir x y = ‖x - y‖⁻¹ • (x - y) := rfl

/-- Retarded source emission time $\tau = t - \|\mathbf{x} - \mathbf{y}\| / c$. -/
@[expose] def retardedTime (c : ℝ) (x y : E3) (t : ℝ) : ℝ := t - ‖x - y‖ / c

theorem retardedTime_def (c : ℝ) (x y : E3) (t : ℝ) :
    retardedTime c x y t = t - ‖x - y‖ / c := rfl

@[simp, grind =]
theorem retardedTime_apply (c : ℝ) (x y : E3) (t : ℝ) :
    retardedTime c x y t = t - ‖x - y‖ / c := rfl

/-! ### Field-point-aligned orthonormal frames and rotated spherical geometry -/

/-- Orthonormal basis $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3)$ of $\mathbb{R}^3$ adapted
to a field point $\mathbf{x} = \rho \mathbf{e}_3$. -/
structure RotatedSphereFrame (x : E3) where
  /-- First transverse unit axis in the rotated coordinate system. -/
  e₁ : E3
  /-- Second transverse unit axis in the rotated coordinate system. -/
  e₂ : E3
  /-- Polar unit axis aligned with the field point $\mathbf{x}$. -/
  e₃ : E3
  /-- Radial coordinate $\rho$ such that $\mathbf{x} = \rho \mathbf{e}_3$. -/
  ρ : ℝ
  /-- Unit norm of `e₁`. -/
  norm_e₁ : ‖e₁‖ = 1
  /-- Unit norm of `e₂`. -/
  norm_e₂ : ‖e₂‖ = 1
  /-- Unit norm of `e₃`. -/
  norm_e₃ : ‖e₃‖ = 1
  /-- Orthogonality of `e₁` and `e₂`. -/
  inner_e₁_e₂ : inner ℝ e₁ e₂ = 0
  /-- Orthogonality of `e₁` and `e₃`. -/
  inner_e₁_e₃ : inner ℝ e₁ e₃ = 0
  /-- Orthogonality of `e₂` and `e₃`. -/
  inner_e₂_e₃ : inner ℝ e₂ e₃ = 0
  /-- Alignment $\mathbf{x} = \rho \mathbf{e}_3$. -/
  x_eq : x = ρ • e₃

/-- Canonical field-point-aligned orthonormal frame for $\mathbf{x} = (0, 0, \rho)$ using the
standard basis $(\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3)$ of $\mathbb{R}^3$. -/
@[expose] def standardRotatedSphereFrame (ρ : ℝ) :
    RotatedSphereFrame (ρ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) where
  e₁ := EuclideanSpace.single 0 1
  e₂ := EuclideanSpace.single 1 1
  e₃ := EuclideanSpace.single 2 1
  ρ := ρ
  norm_e₁ := by simp
  norm_e₂ := by simp
  norm_e₃ := by simp
  inner_e₁_e₂ := by simp [EuclideanSpace.inner_single_left]
  inner_e₁_e₃ := by simp [EuclideanSpace.inner_single_left]
  inner_e₂_e₃ := by simp [EuclideanSpace.inner_single_left]
  x_eq := rfl

@[simp]
theorem standardRotatedSphereFrame_e₁ (ρ : ℝ) :
    (standardRotatedSphereFrame ρ).e₁ = EuclideanSpace.single 0 1 := rfl

@[simp]
theorem standardRotatedSphereFrame_e₂ (ρ : ℝ) :
    (standardRotatedSphereFrame ρ).e₂ = EuclideanSpace.single 1 1 := rfl

@[simp]
theorem standardRotatedSphereFrame_e₃ (ρ : ℝ) :
    (standardRotatedSphereFrame ρ).e₃ = EuclideanSpace.single 2 1 := rfl

@[simp]
theorem standardRotatedSphereFrame_ρ (ρ : ℝ) :
    (standardRotatedSphereFrame ρ).ρ = ρ := rfl

/-- Unit sphere point $\hat{\mathbf{u}}(\psi, \gamma) = \sin\psi\cos\gamma\,\mathbf{e}_1 +
\sin\psi\sin\gamma\,\mathbf{e}_2 + \cos\psi\,\mathbf{e}_3$ in `RotatedSphereFrame x`. -/
@[expose] def rotatedUnitVec {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) : E3 :=
  (Real.sin ψ * Real.cos γ) • F.e₁ + (Real.sin ψ * Real.sin γ) • F.e₂ + Real.cos ψ • F.e₃

theorem rotatedUnitVec_def {x : E3} (F : RotatedSphereFrame x) (ψ γ : ℝ) :
    rotatedUnitVec F ψ γ =
      (Real.sin ψ * Real.cos γ) • F.e₁ + (Real.sin ψ * Real.sin γ) • F.e₂ +
        Real.cos ψ • F.e₃ := rfl

/-- Point on the sphere of radius `a` in `RotatedSphereFrame x`:
$\mathbf{x}_1(\psi, \gamma) = a\,\hat{\mathbf{u}}(\psi, \gamma)$. -/
@[expose] def rotatedSpherePoint {x : E3} (F : RotatedSphereFrame x) (a ψ γ : ℝ) : E3 :=
  a • rotatedUnitVec F ψ γ

theorem rotatedSpherePoint_def {x : E3} (F : RotatedSphereFrame x) (a ψ γ : ℝ) :
    rotatedSpherePoint F a ψ γ = a • rotatedUnitVec F ψ γ := rfl

/-- Closed-form distance $R(\psi) = \sqrt{\rho^2 + a^2 - 2\rho a\cos\psi}$ along latitude $\psi$
(Eq. (14), `Manuscript.tex:479-499`). -/
@[expose] def rotatedDist (a ρ ψ : ℝ) : ℝ :=
  Real.sqrt (ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos ψ)

theorem rotatedDist_def (a ρ ψ : ℝ) :
    rotatedDist a ρ ψ = Real.sqrt (ρ ^ 2 + a ^ 2 - 2 * ρ * a * Real.cos ψ) := rfl

/-- Geometric factor $f_0(\psi) = (\rho\cos\psi - a) / R(\psi)$
(Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
@[expose] def geomFactorF0 (a ρ ψ : ℝ) : ℝ :=
  (ρ * Real.cos ψ - a) / rotatedDist a ρ ψ

theorem geomFactorF0_def (a ρ ψ : ℝ) :
    geomFactorF0 a ρ ψ = (ρ * Real.cos ψ - a) / rotatedDist a ρ ψ := rfl

/-- Geometric factor $f_1(\psi) = n_x a \sin\psi / R(\psi)$
(Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
@[expose] def geomFactorF1 (a ρ nx ψ : ℝ) : ℝ :=
  nx * (a * Real.sin ψ / rotatedDist a ρ ψ)

theorem geomFactorF1_def (a ρ nx ψ : ℝ) :
    geomFactorF1 a ρ nx ψ = nx * (a * Real.sin ψ / rotatedDist a ρ ψ) := rfl

/-- Geometric factor $f_2(\psi) = n_y a \sin\psi / R(\psi)$
(Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
@[expose] def geomFactorF2 (a ρ ny ψ : ℝ) : ℝ :=
  ny * (a * Real.sin ψ / rotatedDist a ρ ψ)

theorem geomFactorF2_def (a ρ ny ψ : ℝ) :
    geomFactorF2 a ρ ny ψ = ny * (a * Real.sin ψ / rotatedDist a ρ ψ) := rfl

/-- Geometric factor $f_3(\psi) = n_z (a\cos\psi - \rho) / R(\psi)$
(Eqs. (16a)-(16c), `Manuscript.tex:567-611`). -/
@[expose] def geomFactorF3 (a ρ nz ψ : ℝ) : ℝ :=
  nz * ((a * Real.cos ψ - ρ) / rotatedDist a ρ ψ)

theorem geomFactorF3_def (a ρ nz ψ : ℝ) :
    geomFactorF3 a ρ nz ψ = nz * ((a * Real.cos ψ - ρ) / rotatedDist a ρ ψ) := rfl

end Papers.arxiv_2506_04809
