module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Core Definitions for the Schrödinger Operator Ground State Bound on a Loop

This module defines the fundamental mathematical objects appearing throughout
Helmut Linde's paper *An improved bound for the ground state energy of a Schrödinger operator
on a loop* (`arXiv:2504.20229v2`):

1. **Auxiliary elementary functions** `G`, `B1`, `B2` and the variational infimum
   `mainLowerBound` on `[0, 1] × (0, π / 2)` from Section 2 (`eq:def_G`, `eq:def_B1`,
   `eq:def_B2`, `eq:main_result`).
2. **Smooth strictly convex closed planar curves of length `2π`** (`IsSmoothStrictlyConvexLoop`)
   modeled directly on canonical planar maps `γ : ℝ → ℂ` with signed curvature
   `curvature γ := TauCeti.angleDeriv (deriv γ)`, together with the oriented tangent-angle
   parametrization `IsTangentAngle` (`\phi : ℝ → ℝ` with `\phi' = \kappa > 0`, closure conditions,
   and `\phi(s + 2π) = \phi(s) + 2π`).
3. **Schrödinger operator and Rayleigh quotient** (`energyFunctional`, `groundStateEnergy`,
   `IsPeriodicEigenfunction`) for $H_\Gamma = -d^2/ds^2 + \kappa(s)^2$ on $2\pi$-periodic functions
   (Section 1, `eq:HGamma`, and Section 3.1).
4. **The `\phi^{-1}` view** (`evenComponent`, `oddComponent`, `totalVariation`, `IsCriticalPoint`,
   `IsCriticalAngle`) decomposing $\phi^{-1}(t) = C + t + g(t) + f(t)$ into its $\pi$-periodic part
   $g$ and $\pi$-anti-periodic part $f$ (Section 3.2–3.4).
5. **The `x`/`y` coordinates view and `ℝ³` shorthand** (`coordX`, `coordY`, `projH`, `energyProj`,
   `xyEnergy`, `vecX`, `vecXHat`, `vecV`, `vecN`, `dot3`) from Section 3.5–3.6.

## Main declarations

* `Papers.arxiv_2504_20229.G`, `B1`, `B2`, `mainLowerBound`
* `Papers.arxiv_2504_20229.curvature`, `IsSmoothStrictlyConvexLoop`, `IsTangentAngle`
* `Papers.arxiv_2504_20229.energyFunctional`, `groundStateEnergy`, `IsPeriodicEigenfunction`
* `Papers.arxiv_2504_20229.evenComponent`, `oddComponent`, `totalVariation`
* `Papers.arxiv_2504_20229.IsCriticalPoint`, `IsCriticalAngle`
* `Papers.arxiv_2504_20229.coordX`, `coordY`, `projH`, `energyProj`, `xyEnergy`
* `Papers.arxiv_2504_20229.vecX`, `vecXHat`, `vecV`, `vecN`, `dot3`

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Section 1 (`eq:HGamma`): `energyFunctional`, `groundStateEnergy`, `IsPeriodicEigenfunction`.
  * Section 2 (`eq:def_G`, `eq:def_B1`, `eq:def_B2`, `eq:main_result`): `G`, `B1`, `B2`,
    `mainLowerBound`.
  * Section 3.1–3.4 (`eq:closure_condition`, `EqPhi`, `eq:DefOfG`, `eq:DefOfF`, `EqImparityOfF`,
    `eq:upper_bound_variation_f`): `IsSmoothStrictlyConvexLoop`, `IsTangentAngle`,
    `evenComponent`, `oddComponent`, `totalVariation`, `IsCriticalPoint`, `IsCriticalAngle`.
  * Section 3.5–3.6 (`eq:def_of_x_and_y`, `EqLambda`, `eq:def_h`, `eq:def_I`,
    `eq:def_Vt_and_N`, `eq:NX_and_VX`): `coordX`, `coordY`, `projH`, `energyProj`, `xyEnergy`,
    `vecX`, `vecXHat`, `vecV`, `vecN`, `dot3`.

## Formalization Notes

None in this definitions module.
-/

public section

open Real Set MeasureTheory Filter Topology

namespace Papers.arxiv_2504_20229

/-! ### 1. Elementary Bound Functions `G`, `B1`, `B2` -/

/-- Auxiliary elementary function $G(\Delta) = (1 + \cot(\Delta / 4))^{-2}$. -/
noncomputable def G (Δ : ℝ) : ℝ :=
  (1 + (Real.tan (Δ / 4))⁻¹) ^ (-2 : ℤ)

theorem G_def (Δ : ℝ) : G Δ = (1 + (Real.tan (Δ / 4))⁻¹) ^ (-2 : ℤ) := by rfl

@[simp]
theorem G_eq_inv_sq (Δ : ℝ) : G Δ = ((1 + (Real.tan (Δ / 4))⁻¹) ^ 2)⁻¹ := by
  simp [G, zpow_neg]

/-- First lower-bound function $B_1(\tilde\nu, \Delta) = (1 + 2\tilde\nu G(\Delta))^{-2}$. -/
noncomputable def B1 (νt Δ : ℝ) : ℝ :=
  (1 + 2 * νt * G Δ) ^ (-2 : ℤ)

theorem B1_def (νt Δ : ℝ) : B1 νt Δ = (1 + 2 * νt * G Δ) ^ (-2 : ℤ) := by rfl

@[simp]
theorem B1_eq_inv_sq (νt Δ : ℝ) : B1 νt Δ = ((1 + 2 * νt * G Δ) ^ 2)⁻¹ := by
  simp [B1, zpow_neg]

/-- Second lower-bound function
$B_2(\tilde\nu, \Delta) = 1 - (2 - \sec^2(\Delta/2))
(1 - (2 + 2\tilde\nu G(\Delta) - \tilde\nu)^{-2})$. -/
noncomputable def B2 (νt Δ : ℝ) : ℝ :=
  1 - (2 - (Real.cos (Δ / 2))⁻¹ ^ 2) * (1 - (2 + 2 * νt * G Δ - νt) ^ (-2 : ℤ))

theorem B2_def (νt Δ : ℝ) :
    B2 νt Δ = 1 - (2 - (Real.cos (Δ / 2))⁻¹ ^ 2) *
      (1 - (2 + 2 * νt * G Δ - νt) ^ (-2 : ℤ)) := by rfl

@[simp]
theorem B2_eq_inv_sq (νt Δ : ℝ) :
    B2 νt Δ = 1 - (2 - (Real.cos (Δ / 2))⁻¹ ^ 2) *
      (1 - ((2 + 2 * νt * G Δ - νt) ^ 2)⁻¹) := by
  simp [B2, zpow_neg]

/-- The domain $[0, 1] \times (0, \pi / 2)$ for $(\tilde\nu, \Delta)$ in the main theorem. -/
noncomputable def boundDomain : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 2)

theorem boundDomain_def : boundDomain = Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 2) := by rfl

@[simp]
theorem mem_boundDomain {p : ℝ × ℝ} :
    p ∈ boundDomain ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 < Real.pi / 2) := by
  simp [boundDomain]

/-- Variational lower bound $\inf_{(\tilde\nu, \Delta) \in [0, 1] \times (0, \pi / 2)}
\max(B_1(\tilde\nu, \Delta), B_2(\tilde\nu, \Delta))$. -/
noncomputable def mainLowerBound : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ max (B1 p.1 p.2) (B2 p.1 p.2)) '' boundDomain)

theorem mainLowerBound_def :
    mainLowerBound =
      sInf ((fun p : ℝ × ℝ ↦ max (B1 p.1 p.2) (B2 p.1 p.2)) '' boundDomain) := by rfl

/-! ### 2. Smooth Strictly Convex Closed Curves of Length `2π` -/

/-- Signed curvature $\kappa(s)$ of a planar curve $\gamma : \mathbb{R} \to \mathbb{C}$, given by
`TauCeti.angleDeriv (deriv γ) s`. For unit-speed curves this equals the signed scalar curvature. -/
noncomputable def curvature (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  TauCeti.angleDeriv (deriv γ) s

theorem curvature_def (γ : ℝ → ℂ) : curvature γ = TauCeti.angleDeriv (deriv γ) := by rfl

@[simp]
theorem curvature_apply (γ : ℝ → ℂ) (s : ℝ) :
    curvature γ s = TauCeti.angleDeriv (deriv γ) s := by rfl

/-- A planar curve $\gamma : \mathbb{R} \to \mathbb{C}$ is a smooth, strictly convex, closed loop
of length $2\pi$ (parametrized by arc length) when it is $C^\infty$, $2\pi$-periodic, unit-speed,
injective on $[0, 2\pi)$, and has everywhere nonvanishing signed curvature. -/
def IsSmoothStrictlyConvexLoop (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧
  Function.Periodic γ (2 * Real.pi) ∧
  (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
  Set.InjOn γ (Ico 0 (2 * Real.pi)) ∧
  (∀ s : ℝ, curvature γ s ≠ 0)

theorem isSmoothStrictlyConvexLoop_def (γ : ℝ → ℂ) :
    IsSmoothStrictlyConvexLoop γ =
      (ContDiff ℝ (⊤ : ℕ∞) γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
      Set.InjOn γ (Ico 0 (2 * Real.pi)) ∧
      (∀ s : ℝ, curvature γ s ≠ 0)) := by rfl

@[simp]
theorem isSmoothStrictlyConvexLoop_iff {γ : ℝ → ℂ} :
    IsSmoothStrictlyConvexLoop γ ↔
      ContDiff ℝ (⊤ : ℕ∞) γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ s : ℝ, ‖deriv γ s‖ = 1) ∧
      Set.InjOn γ (Ico 0 (2 * Real.pi)) ∧
      (∀ s : ℝ, curvature γ s ≠ 0) := by rfl

/-- An oriented tangent-angle function $\phi : \mathbb{R} \to \mathbb{R}$ representing a smooth,
strictly convex, closed loop of length $2\pi$ with positive curvature $\phi'(s) > 0$. -/
def IsTangentAngle (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧
  (∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
  (∀ s : ℝ, 0 < deriv φ s) ∧
  (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (φ s) = 0) ∧
  (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (φ s) = 0)

theorem isTangentAngle_def (φ : ℝ → ℝ) :
    IsTangentAngle φ =
      (ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      (∀ s : ℝ, 0 < deriv φ s) ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (φ s) = 0) ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (φ s) = 0)) := by rfl

@[simp]
theorem isTangentAngle_iff {φ : ℝ → ℝ} :
    IsTangentAngle φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      (∀ s : ℝ, 0 < deriv φ s) ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (φ s) = 0) ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (φ s) = 0) := by rfl

/-! ### 3. Periodic 1D Schrödinger Operator and Rayleigh Quotient -/

/-- The Rayleigh quotient
$E(V, \psi) = \frac{\int_0^{2\pi} (\psi'(s)^2 + V(s)\psi(s)^2)\,ds}{\int_0^{2\pi} \psi(s)^2\,ds}$
for the periodic Schrödinger operator $-d^2/ds^2 + V(s)$ on $[0, 2\pi)$. -/
noncomputable def energyFunctional (V ψ : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), (deriv ψ s ^ 2 + V s * ψ s ^ 2)) /
    (∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2)

theorem energyFunctional_def (V ψ : ℝ → ℝ) :
    energyFunctional V ψ =
      (∫ s in (0 : ℝ)..(2 * Real.pi), (deriv ψ s ^ 2 + V s * ψ s ^ 2)) /
        (∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2) := by rfl

/-- Admissible smooth $2\pi$-periodic test functions with nonzero $L^2$-norm on $[0, 2\pi)$. -/
def IsAdmissibleTest (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧
  Function.Periodic ψ (2 * Real.pi) ∧
  0 < ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2

theorem isAdmissibleTest_def (ψ : ℝ → ℝ) :
    IsAdmissibleTest ψ =
      (ContDiff ℝ 1 ψ ∧
      Function.Periodic ψ (2 * Real.pi) ∧
      0 < ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2) := by rfl

@[simp]
theorem isAdmissibleTest_iff {ψ : ℝ → ℝ} :
    IsAdmissibleTest ψ ↔
      ContDiff ℝ 1 ψ ∧
      Function.Periodic ψ (2 * Real.pi) ∧
      0 < ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s ^ 2 := by rfl

/-- The ground state energy $\lambda_V = \inf \{ E(V, \psi) \mid \psi \text{ admissible} \}$
of the periodic Schrödinger operator $-d^2/ds^2 + V(s)$ on $[0, 2\pi)$. -/
noncomputable def groundStateEnergy (V : ℝ → ℝ) : ℝ :=
  sInf (energyFunctional V '' {ψ : ℝ → ℝ | IsAdmissibleTest ψ})

theorem groundStateEnergy_def (V : ℝ → ℝ) :
    groundStateEnergy V =
      sInf (energyFunctional V '' {ψ : ℝ → ℝ | IsAdmissibleTest ψ}) := by rfl

/-- The ground state eigenvalue $\lambda_\Gamma$ of $H_\Gamma = -\Delta + \kappa^2(s)$
associated to a planar loop $\gamma$. -/
noncomputable def loopGroundEnergy (γ : ℝ → ℂ) : ℝ :=
  groundStateEnergy (fun s ↦ curvature γ s ^ 2)

theorem loopGroundEnergy_def (γ : ℝ → ℂ) :
    loopGroundEnergy γ = groundStateEnergy (fun s ↦ curvature γ s ^ 2) := by rfl

/-- Classical $C^2$ $2\pi$-periodic eigenfunction predicate for $-d^2/ds^2 + V(s)$
with eigenvalue $\lambda$. -/
def IsPeriodicEigenfunction (V : ℝ → ℝ) (lam : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧
  Function.Periodic ψ (2 * Real.pi) ∧
  (∃ s : ℝ, ψ s ≠ 0) ∧
  ∀ s : ℝ, -deriv (deriv ψ) s + V s * ψ s = lam * ψ s

theorem isPeriodicEigenfunction_def (V : ℝ → ℝ) (lam : ℝ) (ψ : ℝ → ℝ) :
    IsPeriodicEigenfunction V lam ψ =
      (ContDiff ℝ 2 ψ ∧
      Function.Periodic ψ (2 * Real.pi) ∧
      (∃ s : ℝ, ψ s ≠ 0) ∧
      ∀ s : ℝ, -deriv (deriv ψ) s + V s * ψ s = lam * ψ s) := by rfl

@[simp]
theorem isPeriodicEigenfunction_iff {V : ℝ → ℝ} {lam : ℝ} {ψ : ℝ → ℝ} :
    IsPeriodicEigenfunction V lam ψ ↔
      ContDiff ℝ 2 ψ ∧
      Function.Periodic ψ (2 * Real.pi) ∧
      (∃ s : ℝ, ψ s ≠ 0) ∧
      ∀ s : ℝ, -deriv (deriv ψ) s + V s * ψ s = lam * ψ s := by rfl

/-! ### 4. The `\phi^{-1}` View, Total Variation, and Critical Points -/

/-- The $\pi$-periodic part of $\phi^{-1}(t) - t$, defined as
$\frac{1}{2}((\phi^{-1}(t) - t) + (\phi^{-1}(t + \pi) - (t + \pi)))$ (including the constant $C$).
-/
noncomputable def evenComponent (φInv : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((φInv t - t) + (φInv (t + Real.pi) - (t + Real.pi))) / 2

theorem evenComponent_def (φInv : ℝ → ℝ) :
    evenComponent φInv =
      fun t ↦ ((φInv t - t) + (φInv (t + Real.pi) - (t + Real.pi))) / 2 := by rfl

@[simp]
theorem evenComponent_apply (φInv : ℝ → ℝ) (t : ℝ) :
    evenComponent φInv t = ((φInv t - t) + (φInv (t + Real.pi) - (t + Real.pi))) / 2 := by rfl

/-- The $\pi$-anti-periodic part $f(t)$ of $\phi^{-1}(t) - t$, defined as
$\frac{1}{2}((\phi^{-1}(t) - t) - (\phi^{-1}(t + \pi) - (t + \pi)))$. -/
noncomputable def oddComponent (φInv : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((φInv t - t) - (φInv (t + Real.pi) - (t + Real.pi))) / 2

theorem oddComponent_def (φInv : ℝ → ℝ) :
    oddComponent φInv =
      fun t ↦ ((φInv t - t) - (φInv (t + Real.pi) - (t + Real.pi))) / 2 := by rfl

@[simp]
theorem oddComponent_apply (φInv : ℝ → ℝ) (t : ℝ) :
    oddComponent φInv t = ((φInv t - t) - (φInv (t + Real.pi) - (t + Real.pi))) / 2 := by rfl

theorem evenComponent_add_oddComponent (φInv : ℝ → ℝ) (t : ℝ) :
    t + evenComponent φInv t + oddComponent φInv t = φInv t := by
  simp only [evenComponent_apply, oddComponent_apply]
  ring

theorem oddComponent_eq_half_sub (φInv : ℝ → ℝ) (t : ℝ) :
    oddComponent φInv t = (φInv t - φInv (t + Real.pi) + Real.pi) / 2 := by
  simp only [oddComponent_apply]
  ring

theorem oddComponent_add_pi {φInv : ℝ → ℝ}
    (hper : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi) (t : ℝ) :
    oddComponent φInv (t + Real.pi) = -oddComponent φInv t := by
  have h2 : φInv (t + Real.pi + Real.pi) = φInv t + 2 * Real.pi := by
    have : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
    rw [this, hper]
  simp only [oddComponent_apply, h2]
  ring

theorem evenComponent_add_pi {φInv : ℝ → ℝ}
    (hper : ∀ t : ℝ, φInv (t + 2 * Real.pi) = φInv t + 2 * Real.pi) (t : ℝ) :
    evenComponent φInv (t + Real.pi) = evenComponent φInv t := by
  have h2 : φInv (t + Real.pi + Real.pi) = φInv t + 2 * Real.pi := by
    have : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
    rw [this, hper]
  simp only [evenComponent_apply, h2]
  ring

/-- Total variation $V(f) = \int_0^{2\pi} |f'(t)|\,dt$ of an absolutely continuous
$2\pi$-periodic function on $\Omega = \mathbb{R} / 2\pi\mathbb{Z}$. -/
noncomputable def totalVariation (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv f t|

theorem totalVariation_def (f : ℝ → ℝ) :
    totalVariation f = ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv f t| := by rfl

/-- A point $s \in \mathbb{R}$ is a critical point of $\phi$ if $\phi(s + \pi) = \phi(s) + \pi$
(modulo $2\pi$, which for strictly increasing $\phi$ with $\phi(s + 2\pi) = \phi(s) + 2\pi$ is
equivalent to the exact identity $\phi(s + \pi) = \phi(s) + \pi$). -/
def IsCriticalPoint (φ : ℝ → ℝ) (s : ℝ) : Prop :=
  φ (s + Real.pi) = φ s + Real.pi

theorem isCriticalPoint_def (φ : ℝ → ℝ) (s : ℝ) :
    IsCriticalPoint φ s = (φ (s + Real.pi) = φ s + Real.pi) := by rfl

@[simp]
theorem isCriticalPoint_iff {φ : ℝ → ℝ} {s : ℝ} :
    IsCriticalPoint φ s ↔ φ (s + Real.pi) = φ s + Real.pi := by rfl

/-- An angle $t \in \mathbb{R}$ is a critical angle of $\phi$ if $t = \phi(s)$ for some
critical point $s$ of $\phi$. -/
def IsCriticalAngle (φ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ s : ℝ, IsCriticalPoint φ s ∧ φ s = t

theorem isCriticalAngle_def (φ : ℝ → ℝ) (t : ℝ) :
    IsCriticalAngle φ t = (∃ s : ℝ, IsCriticalPoint φ s ∧ φ s = t) := by rfl

@[simp]
theorem isCriticalAngle_iff {φ : ℝ → ℝ} {t : ℝ} :
    IsCriticalAngle φ t ↔ ∃ s : ℝ, IsCriticalPoint φ s ∧ φ s = t := by rfl

/-! ### 5. The `x`/`y` Coordinates View and `ℝ³` Vector Shorthand -/

/-- First planar coordinate $x(s) = \psi(s) \cos \phi(s)$ in the $x$/$y$ view. -/
noncomputable def coordX (φ ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ψ s * Real.cos (φ s)

theorem coordX_def (φ ψ : ℝ → ℝ) : coordX φ ψ = fun s ↦ ψ s * Real.cos (φ s) := by rfl

@[simp]
theorem coordX_apply (φ ψ : ℝ → ℝ) (s : ℝ) : coordX φ ψ s = ψ s * Real.cos (φ s) := by rfl

/-- Second planar coordinate $y(s) = \psi(s) \sin \phi(s)$ in the $x$/$y$ view. -/
noncomputable def coordY (φ ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ψ s * Real.sin (φ s)

theorem coordY_def (φ ψ : ℝ → ℝ) : coordY φ ψ = fun s ↦ ψ s * Real.sin (φ s) := by rfl

@[simp]
theorem coordY_apply (φ ψ : ℝ → ℝ) (s : ℝ) : coordY φ ψ s = ψ s * Real.sin (φ s) := by rfl

/-- Orthogonal projection $h_t(s) = x(s) \sin t - y(s) \cos t$ onto a line at angle $t$. -/
noncomputable def projH (x y : ℝ → ℝ) (t s : ℝ) : ℝ :=
  x s * Real.sin t - y s * Real.cos t

theorem projH_def (x y : ℝ → ℝ) (t : ℝ) :
    projH x y t = fun s ↦ x s * Real.sin t - y s * Real.cos t := by rfl

@[simp]
theorem projH_apply (x y : ℝ → ℝ) (t s : ℝ) :
    projH x y t s = x s * Real.sin t - y s * Real.cos t := by rfl

/-- Energy functional $E(x, y) = \frac{\int_0^{2\pi} (x'(s)^2 + y'(s)^2)\,ds}
{\int_0^{2\pi} (x(s)^2 + y(s)^2)\,ds}$ in the $x$/$y$ coordinates view. -/
noncomputable def xyEnergy (x y : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), (deriv x s ^ 2 + deriv y s ^ 2)) /
    (∫ s in (0 : ℝ)..(2 * Real.pi), (x s ^ 2 + y s ^ 2))

theorem xyEnergy_def (x y : ℝ → ℝ) :
    xyEnergy x y =
      (∫ s in (0 : ℝ)..(2 * Real.pi), (deriv x s ^ 2 + deriv y s ^ 2)) /
        (∫ s in (0 : ℝ)..(2 * Real.pi), (x s ^ 2 + y s ^ 2)) := by rfl

/-- Energy projection $I(t) = \frac{\int_0^{2\pi} h_t'(s)^2\,ds}{\int_0^{2\pi} h_t(s)^2\,ds}$
at angle $t$. -/
noncomputable def energyProj (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), deriv (projH x y t) s ^ 2) /
    (∫ s in (0 : ℝ)..(2 * Real.pi), projH x y t s ^ 2)

theorem energyProj_def (x y : ℝ → ℝ) (t : ℝ) :
    energyProj x y t =
      (∫ s in (0 : ℝ)..(2 * Real.pi), deriv (projH x y t) s ^ 2) /
        (∫ s in (0 : ℝ)..(2 * Real.pi), projH x y t s ^ 2) := by rfl

/-- Standard inner product on $\mathbb{R}^3$ represented as `ℝ × ℝ × ℝ`. -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

theorem dot3_def (u v : ℝ × ℝ × ℝ) :
    dot3 u v = u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 := by rfl

@[simp]
theorem dot3_mk (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    dot3 (a₁, a₂, a₃) (b₁, b₂, b₃) = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by rfl

/-- The vector $X = \int_0^{2\pi} (x(s)^2, -2 x(s) y(s), y(s)^2)\,ds \in \mathbb{R}^3$. -/
noncomputable def vecX (x y : ℝ → ℝ) : ℝ × ℝ × ℝ :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), x s ^ 2,
   ∫ s in (0 : ℝ)..(2 * Real.pi), (-2 * x s * y s),
   ∫ s in (0 : ℝ)..(2 * Real.pi), y s ^ 2)

theorem vecX_def (x y : ℝ → ℝ) :
    vecX x y =
      (∫ s in (0 : ℝ)..(2 * Real.pi), x s ^ 2,
       ∫ s in (0 : ℝ)..(2 * Real.pi), (-2 * x s * y s),
       ∫ s in (0 : ℝ)..(2 * Real.pi), y s ^ 2) := by rfl

/-- The derivative vector $\hat X = \int_0^{2\pi} (x'(s)^2, -2 x'(s) y'(s), y'(s)^2)\,ds$. -/
noncomputable def vecXHat (x y : ℝ → ℝ) : ℝ × ℝ × ℝ :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), deriv x s ^ 2,
   ∫ s in (0 : ℝ)..(2 * Real.pi), (-2 * deriv x s * deriv y s),
   ∫ s in (0 : ℝ)..(2 * Real.pi), deriv y s ^ 2)

theorem vecXHat_def (x y : ℝ → ℝ) :
    vecXHat x y =
      (∫ s in (0 : ℝ)..(2 * Real.pi), deriv x s ^ 2,
       ∫ s in (0 : ℝ)..(2 * Real.pi), (-2 * deriv x s * deriv y s),
       ∫ s in (0 : ℝ)..(2 * Real.pi), deriv y s ^ 2) := by rfl

/-- The angle vector $V_t = (\sin^2 t, \sin t \cos t, \cos^2 t) \in \mathbb{R}^3$. -/
noncomputable def vecV (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin t ^ 2, Real.sin t * Real.cos t, Real.cos t ^ 2)

theorem vecV_def (t : ℝ) :
    vecV t = (Real.sin t ^ 2, Real.sin t * Real.cos t, Real.cos t ^ 2) := by rfl

/-- The constant vector $N = (1, 0, 1) \in \mathbb{R}^3$. -/
def vecN : ℝ × ℝ × ℝ := (1, 0, 1)

theorem vecN_def : vecN = (1, 0, 1) := by rfl

/-! ### 6. Basic Coordinate Identities -/

theorem projH_coordX_coordY (φ ψ : ℝ → ℝ) (t s : ℝ) :
    projH (coordX φ ψ) (coordY φ ψ) t s = ψ s * Real.sin (t - φ s) := by
  simp only [projH_apply, coordX_apply, coordY_apply, Real.sin_sub]
  ring

theorem hasDerivAt_coordX {φ ψ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hψ : DifferentiableAt ℝ ψ s) :
    HasDerivAt (coordX φ ψ)
      (deriv ψ s * Real.cos (φ s) - ψ s * Real.sin (φ s) * deriv φ s) s := by
  have h1 := hψ.hasDerivAt
  have h2 := (Real.hasDerivAt_cos (φ s)).comp s hφ.hasDerivAt
  have h3 := h1.mul h2
  have heq : coordX φ ψ = fun u ↦ ψ u * (Real.cos ∘ φ) u := rfl
  rw [heq]
  convert h3 using 1
  simp only [Function.comp_apply]
  ring

theorem hasDerivAt_coordY {φ ψ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hψ : DifferentiableAt ℝ ψ s) :
    HasDerivAt (coordY φ ψ)
      (deriv ψ s * Real.sin (φ s) + ψ s * Real.cos (φ s) * deriv φ s) s := by
  have h1 := hψ.hasDerivAt
  have h2 := (Real.hasDerivAt_sin (φ s)).comp s hφ.hasDerivAt
  have h3 := h1.mul h2
  have heq : coordY φ ψ = fun u ↦ ψ u * (Real.sin ∘ φ) u := rfl
  rw [heq]
  convert h3 using 1
  simp only [Function.comp_apply]
  ring

theorem coordX_sq_add_coordY_sq (φ ψ : ℝ → ℝ) (s : ℝ) :
    coordX φ ψ s ^ 2 + coordY φ ψ s ^ 2 = ψ s ^ 2 := by
  simp only [coordX_apply, coordY_apply]
  calc
    (ψ s * Real.cos (φ s)) ^ 2 + (ψ s * Real.sin (φ s)) ^ 2
        = ψ s ^ 2 * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by ring
    _ = ψ s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem deriv_coordX_sq_add_deriv_coordY_sq {φ ψ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hψ : DifferentiableAt ℝ ψ s) :
    deriv (coordX φ ψ) s ^ 2 + deriv (coordY φ ψ) s ^ 2 =
      deriv ψ s ^ 2 + deriv φ s ^ 2 * ψ s ^ 2 := by
  rw [(hasDerivAt_coordX hφ hψ).deriv, (hasDerivAt_coordY hφ hψ).deriv]
  have hcs : Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ s)
  nlinarith [sq_nonneg (deriv ψ s), sq_nonneg (deriv φ s * ψ s)]

theorem xyEnergy_eq_energyFunctional {φ ψ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) :
    xyEnergy (coordX φ ψ) (coordY φ ψ) = energyFunctional (fun s ↦ deriv φ s ^ 2) ψ := by
  rw [xyEnergy_def, energyFunctional_def]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact deriv_coordX_sq_add_deriv_coordY_sq (hφ s) (hψ s)
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact coordX_sq_add_coordY_sq φ ψ s

theorem hasDerivAt_projH {x y : ℝ → ℝ} {t s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) :
    HasDerivAt (projH x y t) (deriv x s * Real.sin t - deriv y s * Real.cos t) s := by
  have h := (hx.hasDerivAt.mul_const (Real.sin t)).sub (hy.hasDerivAt.mul_const (Real.cos t))
  have heq : projH x y t = (fun u ↦ x u * Real.sin t) - fun u ↦ y u * Real.cos t := rfl
  rwa [heq]

theorem deriv_projH {x y : ℝ → ℝ} {t s : ℝ}
    (hx : DifferentiableAt ℝ x s) (hy : DifferentiableAt ℝ y s) :
    deriv (projH x y t) s = deriv x s * Real.sin t - deriv y s * Real.cos t :=
  (hasDerivAt_projH hx hy).deriv

theorem dot3_vecN_vecX {x y : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) :
    dot3 vecN (vecX x y) = ∫ s in (0 : ℝ)..(2 * Real.pi), (x s ^ 2 + y s ^ 2) := by
  rw [vecN_def, vecX_def, dot3_mk, one_mul, zero_mul, add_zero, one_mul]
  have hx2 : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 (2 * Real.pi) :=
    (hx.pow 2).intervalIntegrable _ _
  have hy2 : IntervalIntegrable (fun s ↦ y s ^ 2) volume 0 (2 * Real.pi) :=
    (hy.pow 2).intervalIntegrable _ _
  exact (intervalIntegral.integral_add hx2 hy2).symm

theorem dot3_vecN_vecXHat {x y : ℝ → ℝ}
    (hx : Continuous (deriv x)) (hy : Continuous (deriv y)) :
    dot3 vecN (vecXHat x y) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), (deriv x s ^ 2 + deriv y s ^ 2) := by
  rw [vecN_def, vecXHat_def, dot3_mk, one_mul, zero_mul, add_zero, one_mul]
  have hx2 : IntervalIntegrable (fun s ↦ deriv x s ^ 2) volume 0 (2 * Real.pi) :=
    (hx.pow 2).intervalIntegrable _ _
  have hy2 : IntervalIntegrable (fun s ↦ deriv y s ^ 2) volume 0 (2 * Real.pi) :=
    (hy.pow 2).intervalIntegrable _ _
  exact (intervalIntegral.integral_add hx2 hy2).symm

theorem dot3_vecV_vecX {x y : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) (t : ℝ) :
    dot3 (vecV t) (vecX x y) = ∫ s in (0 : ℝ)..(2 * Real.pi), projH x y t s ^ 2 := by
  rw [vecV_def, vecX_def, dot3_mk]
  have h1 : IntervalIntegrable (fun s ↦ x s ^ 2) volume 0 (2 * Real.pi) :=
    (hx.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s ↦ -2 * x s * y s) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hx).mul hy).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun s ↦ y s ^ 2) volume 0 (2 * Real.pi) :=
    (hy.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    ← intervalIntegral.integral_add ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [projH_apply]
  ring

theorem dot3_vecV_vecXHat {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (t : ℝ) :
    dot3 (vecV t) (vecXHat x y) = ∫ s in (0 : ℝ)..(2 * Real.pi), deriv (projH x y t) s ^ 2 := by
  rw [vecV_def, vecXHat_def, dot3_mk]
  have hdx : Continuous (deriv x) := hx.continuous_deriv (by decide)
  have hdy : Continuous (deriv y) := hy.continuous_deriv (by decide)
  have h1 : IntervalIntegrable (fun s ↦ deriv x s ^ 2) volume 0 (2 * Real.pi) :=
    (hdx.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s ↦ -2 * deriv x s * deriv y s) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul hdx).mul hdy).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun s ↦ deriv y s ^ 2) volume 0 (2 * Real.pi) :=
    (hdy.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    ← intervalIntegral.integral_add ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [deriv_projH (hx.differentiable (by decide) s) (hy.differentiable (by decide) s)]
  ring

theorem xyEnergy_eq_dot3 {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) :
    xyEnergy x y = dot3 vecN (vecXHat x y) / dot3 vecN (vecX x y) := by
  rw [xyEnergy_def, dot3_vecN_vecX hx.continuous hy.continuous,
    dot3_vecN_vecXHat (hx.continuous_deriv (by decide)) (hy.continuous_deriv (by decide))]

theorem energyProj_eq_dot3 {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (t : ℝ) :
    energyProj x y t = dot3 (vecV t) (vecXHat x y) / dot3 (vecV t) (vecX x y) := by
  rw [energyProj_def, dot3_vecV_vecX hx.continuous hy.continuous t, dot3_vecV_vecXHat hx hy t]

end Papers.arxiv_2504_20229
