module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijun Ye, Chen-Song Zhang, Wansheng Wang,
   "Recurrent Neural Operators: Stable Long-Term PDE Prediction", arXiv:2505.20721 (v1),
   https://arxiv.org/abs/2505.20721v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_20721.Architecture

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark PDE Problems and Periodic Gaussian Process Covariance Kernel

This module formalizes Appendix C of `arXiv:2505.20721v1`:

1. **2D periodic differential calculus (`Periodic2DDiffOps`, `coordDiffOps`, `trigMode2D`)**:
   spatial partial derivatives $\partial_{x_0}, \partial_{x_1}$, gradient $\nabla u$, Laplacian
   $\Delta u = \partial_{x_0}^2 u + \partial_{x_1}^2 u$, and skew-gradient / Biot–Savart
   operator $\nabla^\perp \psi = (-\partial_{x_1}\psi, \partial_{x_0}\psi)$ on $\Omega = [0,1]^2$,
   instantiated via coordinate derivatives on smooth 2D trigonometric modes.
2. **Benchmark evolution PDEs (Appendix C.1–C.4)**:
   - Transient heat conduction: $\partial_t u = \alpha \Delta u + f$ (`heatConductionRHS`,
     `heatConductionProblem`).
   - Allen–Cahn equation: $\partial_t u = d_1 \Delta u + d_2 u(1 - u^2)$ (`allenCahnRHS`,
     `allenCahnProblem`).
   - Cahn–Hilliard equation: $\partial_t u = \Delta w$ with $w = -d_1 \Delta u + d_2(u^3 - u)$
     (`cahnHilliardChemicalPotential`, `cahnHilliardRHS`, `cahnHilliardProblem`, and zero-mean
     mass-conservation property `cahnHilliard_zero_mean_mode`).
   - 2D incompressible Navier–Stokes in vorticity form: $\partial_t w + u \cdot \nabla w =
     \nu \Delta w + f$ with $\Delta \psi = w$ and $u = \nabla^\perp \psi$
     (`navierStokesVorticityRHS`, `IsStreamFunction`, `IsDivergenceFree2D`, `curl2D`,
     `isDivergenceFree2D_perpGrad`, `curl2D_perpGrad_eq_of_isStreamFunction`,
     `navierStokesVorticityProblem`).
3. **Periodic Gaussian process covariance kernel (Appendix C.5, Eq. 15)**:
   $k(x, y) = \exp\bigl(-\frac{1}{2\ell^2} \sum_{d=0}^{1} \sin^2(\pi(x_d - y_d))\bigr)$
   (`periodicGPKernel`), with symmetry, unit diagonal, strict positivity, upper bound $1$,
   $\mathbb{Z}^2$-periodicity, and positive semidefiniteness (`periodicGPKernel_posSemidef`).

## Main declarations

- `Papers.arxiv_2505_20721.IsPeriodic2D`,
  `Papers.arxiv_2505_20721.periodicBoundaryResidual`,
  `Papers.arxiv_2505_20721.Periodic2DDiffOps`,
  `Papers.arxiv_2505_20721.coordPartial`,
  `Papers.arxiv_2505_20721.coordDiffOps`,
  `Papers.arxiv_2505_20721.trigMode2D`.
- `Papers.arxiv_2505_20721.heatConductionRHS`,
  `Papers.arxiv_2505_20721.heatConductionProblem`,
  `Papers.arxiv_2505_20721.allenCahnRHS`,
  `Papers.arxiv_2505_20721.allenCahnProblem`,
  `Papers.arxiv_2505_20721.cahnHilliardChemicalPotential`,
  `Papers.arxiv_2505_20721.cahnHilliardRHS`,
  `Papers.arxiv_2505_20721.cahnHilliardProblem`,
  `Papers.arxiv_2505_20721.cahnHilliard_zero_mean_mode`,
  `Papers.arxiv_2505_20721.advection2D`,
  `Papers.arxiv_2505_20721.navierStokesVorticityRHS`,
  `Papers.arxiv_2505_20721.IsStreamFunction`,
  `Papers.arxiv_2505_20721.IsDivergenceFree2D`,
  `Papers.arxiv_2505_20721.curl2D`,
  `Papers.arxiv_2505_20721.isDivergenceFree2D_perpGrad`,
  `Papers.arxiv_2505_20721.curl2D_perpGrad`,
  `Papers.arxiv_2505_20721.curl2D_perpGrad_eq_of_isStreamFunction`,
  `Papers.arxiv_2505_20721.navierStokesVorticityProblem`.
- `Papers.arxiv_2505_20721.periodicGPKernel`,
  `Papers.arxiv_2505_20721.periodicGPKernel_symm`,
  `Papers.arxiv_2505_20721.periodicGPKernel_self`,
  `Papers.arxiv_2505_20721.periodicGPKernel_pos`,
  `Papers.arxiv_2505_20721.periodicGPKernel_le_one`,
  `Papers.arxiv_2505_20721.periodicGPKernel_periodic_left`,
  `Papers.arxiv_2505_20721.periodicGPKernel_periodic_right`,
  `Papers.arxiv_2505_20721.periodicGPKernel_posSemidef`.

## Source correspondence

From `RNO.tex` (`arXiv:2505.20721v1`), Appendix C:

- Appendix C.1 (`RNO.tex:554-565`, Transient Heat Conduction Problem): `heatConductionRHS`,
  `heatConductionProblem`.
- Appendix C.2 (`RNO.tex:566-577`, Allen–Cahn Equation): `allenCahnRHS`, `allenCahnProblem`.
- Appendix C.3 (`RNO.tex:578-590`, Cahn–Hilliard Equation): `cahnHilliardChemicalPotential`,
  `cahnHilliardRHS`, `cahnHilliardProblem`, `cahnHilliard_zero_mean_mode`.
- Appendix C.4 (`RNO.tex:591-603`, Navier–Stokes Equation, Vorticity Form): `advection2D`,
  `navierStokesVorticityRHS`, `IsStreamFunction`, `IsDivergenceFree2D`, `curl2D`,
  `isDivergenceFree2D_perpGrad`, `curl2D_perpGrad_eq_of_isStreamFunction`,
  `navierStokesVorticityProblem`.
- Appendix C.5 (`RNO.tex:620-627`, Initial Condition Generation, Eq. 15): `periodicGPKernel` and
  its kernel properties (`periodicGPKernel_symm`, `periodicGPKernel_self`, `periodicGPKernel_pos`,
  `periodicGPKernel_le_one`, `periodicGPKernel_periodic_left`, `periodicGPKernel_periodic_right`,
  `periodicGPKernel_posSemidef`).

## Formalization Notes

- **Navier–Stokes Biot–Savart / stream-function convention (Appendix C.4, `RNO.tex:591-603`)**:
  `RNO.tex` specifies the vorticity equation $\partial_t w + u \cdot \nabla w = \nu \Delta w + f$
  with $\nabla \cdot u = 0$ and the Biot–Savart relation between $u$ and $w$ without picking a
  stream-function sign convention. We formalize the skew-gradient velocity as
  $u = \nabla^\perp \psi = (-\partial_{x_1}\psi, \partial_{x_0}\psi)$ (`ops.perpGrad ψ`) paired
  with $\Delta \psi = w$ (`IsStreamFunction ops w ψ`), so both $\nabla \cdot u = 0$
  (`isDivergenceFree2D_perpGrad`) and $\nabla \times u = \partial_{x_0} u_1 - \partial_{x_1} u_0 =
  \Delta \psi = w$ (`curl2D_perpGrad_eq_of_isStreamFunction`) hold coherently.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20721

open scoped BigOperators

/-! ### 1. 2D Periodic Functions and Spatial Differential Calculus -/

section Periodic2DCalculus

/-- A scalar field `u : (Fin 2 → ℝ) → ℝ` is $\mathbb{Z}^2$-periodic on $\Omega = [0,1]^2$. -/
def IsPeriodic2D (u : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), u (fun d ↦ x d + (m d : ℝ)) = u x

@[simp, grind =]
lemma isPeriodic2D_iff (u : (Fin 2 → ℝ) → ℝ) :
    IsPeriodic2D u ↔ ∀ (x : Fin 2 → ℝ) (m : Fin 2 → ℤ), u (fun d ↦ x d + (m d : ℝ)) = u x :=
  by rfl

/-- Periodic boundary residual `(u(x + e_i) - u(x))` measuring unit-lattice translation defect. -/
def periodicBoundaryResidual (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x i ↦ u (fun d ↦ x d + if d = i then 1 else 0) - u x

lemma periodicBoundaryResidual_def (u : (Fin 2 → ℝ) → ℝ) :
    periodicBoundaryResidual u = fun x i ↦ u (fun d ↦ x d + if d = i then 1 else 0) - u x :=
  by rfl

@[simp, grind =]
lemma periodicBoundaryResidual_apply (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    periodicBoundaryResidual u x i = u (fun d ↦ x d + if d = i then 1 else 0) - u x :=
  by rfl

/-- Every $\mathbb{Z}^2$-periodic field has zero periodic boundary residual. -/
lemma periodicBoundaryResidual_eq_zero_of_isPeriodic2D {u : (Fin 2 → ℝ) → ℝ}
    (hu : IsPeriodic2D u) : periodicBoundaryResidual u = 0 := by
  ext x i
  rw [periodicBoundaryResidual_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero]
  let m : Fin 2 → ℤ := fun d ↦ if d = i then 1 else 0
  have hm : (fun d ↦ x d + if d = i then (1 : ℝ) else 0) = fun d ↦ x d + (m d : ℝ) := by
    ext d
    by_cases hdi : d = i <;> simp [m, hdi]
  rw [hm, hu x m]

/-- First- and second-order spatial differential operators on 2D scalar fields
`(Fin 2 → ℝ) → ℝ`, providing partial derivatives $\partial_{x_i}$, gradient $\nabla u$,
Laplacian $\Delta u = \partial_{x_0}^2 u + \partial_{x_1}^2 u$, and skew-gradient / Biot–Savart
operator $\nabla^\perp \psi = (-\partial_{x_1}\psi, \partial_{x_0}\psi)$. -/
structure Periodic2DDiffOps where
  /-- Coordinate partial derivative $\partial_{x_i} u$. -/
  partialDeriv : Fin 2 → ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ)
  /-- Spatial Laplacian $\Delta u$. -/
  laplacian : ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ)
  /-- Spatial gradient $\nabla u = (\partial_{x_0} u, \partial_{x_1} u)$. -/
  grad : ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → (Fin 2 → ℝ))
  /-- Skew-gradient / Biot–Savart operator $\nabla^\perp \psi = (-\partial_{x_1}\psi,
  \partial_{x_0}\psi)$. -/
  perpGrad : ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → (Fin 2 → ℝ))
  /-- Compatibility of `grad` with `partialDeriv`. -/
  grad_eq : ∀ u x i, grad u x i = partialDeriv i u x
  /-- Compatibility of `laplacian` with iterated `partialDeriv`. -/
  laplacian_eq : ∀ u x,
    laplacian u x = partialDeriv 0 (partialDeriv 0 u) x + partialDeriv 1 (partialDeriv 1 u) x
  /-- First component $(\nabla^\perp \psi)_0 = -(\nabla \psi)_1$. -/
  perpGrad_zero : ∀ ψ x, perpGrad ψ x 0 = -(grad ψ x 1)
  /-- Second component $(\nabla^\perp \psi)_1 = (\nabla \psi)_0$. -/
  perpGrad_one : ∀ ψ x, perpGrad ψ x 1 = grad ψ x 0
  /-- Sign linearity of `partialDeriv` under pointwise negation. -/
  partialDeriv_neg : ∀ i u x, partialDeriv i (fun y ↦ -u y) x = -(partialDeriv i u x)

/-- Concrete coordinate partial derivative along axis `i : Fin 2` using Mathlib's `deriv`. -/
def coordPartial (i : Fin 2) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ u (Function.update x i s)) (x i)

lemma coordPartial_def (i : Fin 2) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    coordPartial i u x = deriv (fun s : ℝ ↦ u (Function.update x i s)) (x i) :=
  by rfl

/-- Concrete instantiation of `Periodic2DDiffOps` via coordinate derivatives `coordPartial`. -/
def coordDiffOps : Periodic2DDiffOps where
  partialDeriv := coordPartial
  laplacian := fun u x ↦ coordPartial 0 (coordPartial 0 u) x + coordPartial 1 (coordPartial 1 u) x
  grad := fun u x i ↦ coordPartial i u x
  perpGrad := fun ψ x i ↦ if i = 0 then -(coordPartial 1 ψ x) else coordPartial 0 ψ x
  grad_eq := fun _ _ _ ↦ rfl
  laplacian_eq := fun _ _ ↦ rfl
  perpGrad_zero := fun _ _ ↦ rfl
  perpGrad_one := fun _ _ ↦ rfl
  partialDeriv_neg := fun _ _ _ ↦ deriv.neg

@[simp]
lemma coordDiffOps_partialDeriv (i : Fin 2) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    coordDiffOps.partialDeriv i u x = coordPartial i u x := by rfl

@[simp]
lemma coordDiffOps_laplacian (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    coordDiffOps.laplacian u x =
      coordPartial 0 (coordPartial 0 u) x + coordPartial 1 (coordPartial 1 u) x := by rfl

@[simp]
lemma coordDiffOps_grad (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    coordDiffOps.grad u x i = coordPartial i u x := by rfl

@[simp]
lemma coordDiffOps_perpGrad (ψ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    coordDiffOps.perpGrad ψ x i =
      if i = 0 then -(coordPartial 1 ψ x) else coordPartial 0 ψ x := by rfl

/-- Smooth 2D cosine Fourier mode
$\phi_{k_0, k_1, c}(x) = c \cos(2\pi k_0 x_0) \cos(2\pi k_1 x_1)$ on $\Omega = [0,1]^2$. -/
def trigMode2D (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  c * Real.cos (2 * Real.pi * (k₀ : ℝ) * x 0) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x 1)

lemma trigMode2D_def (k₀ k₁ : ℤ) (c : ℝ) :
    trigMode2D k₀ k₁ c = fun x ↦
      c * Real.cos (2 * Real.pi * (k₀ : ℝ) * x 0) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x 1) :=
  by rfl

@[simp, grind =]
lemma trigMode2D_apply (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) :
    trigMode2D k₀ k₁ c x =
      c * Real.cos (2 * Real.pi * (k₀ : ℝ) * x 0) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x 1) :=
  by rfl

/-- Every 2D cosine mode `trigMode2D k₀ k₁ c` is $\mathbb{Z}^2$-periodic. -/
lemma isPeriodic2D_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) : IsPeriodic2D (trigMode2D k₀ k₁ c) := by
  intro x m
  simp only [trigMode2D_apply]
  have h0 : 2 * Real.pi * (k₀ : ℝ) * (x 0 + (m 0 : ℝ)) =
      2 * Real.pi * (k₀ : ℝ) * x 0 + ((2 * k₀ * m 0 : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  have h1 : 2 * Real.pi * (k₁ : ℝ) * (x 1 + (m 1 : ℝ)) =
      2 * Real.pi * (k₁ : ℝ) * x 1 + ((2 * k₁ * m 1 : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [h0, h1, Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi]
  have he0 : (-1 : ℝ) ^ (2 * k₀ * m 0) = 1 := by
    rw [show 2 * k₀ * m 0 = 2 * (k₀ * m 0) by ring, zpow_mul]
    norm_num
  have he1 : (-1 : ℝ) ^ (2 * k₁ * m 1) = 1 := by
    rw [show 2 * k₁ * m 1 = 2 * (k₁ * m 1) by ring, zpow_mul]
    norm_num
  rw [he0, he1]
  ring

private lemma hasDerivAt_cos_linear (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * s)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * s) * a) s :=
    (Real.hasDerivAt_cos (a * s)).comp s hlin
  convert hcomp using 1
  ring

private lemma hasDerivAt_sin_linear (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * s)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * s) * a) s :=
    (Real.hasDerivAt_sin (a * s)).comp s hlin
  convert hcomp using 1
  ring

/-- First partial derivative $\partial_{x_0} \phi_{k_0, k_1, c}$ under `coordPartial`. -/
lemma coordPartial_zero_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) :
    coordPartial 0 (trigMode2D k₀ k₁ c) x =
      -c * (2 * Real.pi * (k₀ : ℝ)) * Real.sin (2 * Real.pi * (k₀ : ℝ) * x 0) *
        Real.cos (2 * Real.pi * (k₁ : ℝ) * x 1) := by
  rw [coordPartial_def]
  have hfn : (fun s : ℝ ↦ trigMode2D k₀ k₁ c (Function.update x 0 s)) =
      fun s : ℝ ↦ (c * Real.cos (2 * Real.pi * (k₁ : ℝ) * x 1)) *
        Real.cos (2 * Real.pi * (k₀ : ℝ) * s) := by
    ext s
    simp only [trigMode2D_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  rw [hfn, deriv_const_mul_field,
    (hasDerivAt_cos_linear (2 * Real.pi * (k₀ : ℝ)) (x 0)).deriv]
  ring

/-- First partial derivative $\partial_{x_1} \phi_{k_0, k_1, c}$ under `coordPartial`. -/
lemma coordPartial_one_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) :
    coordPartial 1 (trigMode2D k₀ k₁ c) x =
      -c * (2 * Real.pi * (k₁ : ℝ)) * Real.cos (2 * Real.pi * (k₀ : ℝ) * x 0) *
        Real.sin (2 * Real.pi * (k₁ : ℝ) * x 1) := by
  rw [coordPartial_def]
  have hfn : (fun s : ℝ ↦ trigMode2D k₀ k₁ c (Function.update x 1 s)) =
      fun s : ℝ ↦ (c * Real.cos (2 * Real.pi * (k₀ : ℝ) * x 0)) *
        Real.cos (2 * Real.pi * (k₁ : ℝ) * s) := by
    ext s
    simp only [trigMode2D_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [hfn, deriv_const_mul_field,
    (hasDerivAt_cos_linear (2 * Real.pi * (k₁ : ℝ)) (x 1)).deriv]
  ring

/-- Mixed second partial derivatives of `trigMode2D k₀ k₁ c` commute under `coordDiffOps`. -/
lemma coordDiffOps_mixed_partials_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) :
    coordDiffOps.partialDeriv 0 (coordDiffOps.partialDeriv 1 (trigMode2D k₀ k₁ c)) x =
      coordDiffOps.partialDeriv 1 (coordDiffOps.partialDeriv 0 (trigMode2D k₀ k₁ c)) x := by
  change coordPartial 0 (coordPartial 1 (trigMode2D k₀ k₁ c)) x =
    coordPartial 1 (coordPartial 0 (trigMode2D k₀ k₁ c)) x
  have h01 : (fun s : ℝ ↦ coordPartial 1 (trigMode2D k₀ k₁ c) (Function.update x 0 s)) =
      fun s : ℝ ↦ (-c * (2 * Real.pi * (k₁ : ℝ)) * Real.sin (2 * Real.pi * (k₁ : ℝ) * x 1)) *
        Real.cos (2 * Real.pi * (k₀ : ℝ) * s) := by
    ext s
    rw [coordPartial_one_trigMode2D]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have h10 : (fun s : ℝ ↦ coordPartial 0 (trigMode2D k₀ k₁ c) (Function.update x 1 s)) =
      fun s : ℝ ↦ (-c * (2 * Real.pi * (k₀ : ℝ)) * Real.sin (2 * Real.pi * (k₀ : ℝ) * x 0)) *
        Real.cos (2 * Real.pi * (k₁ : ℝ) * s) := by
    ext s
    rw [coordPartial_zero_trigMode2D]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [coordPartial_def, h01, deriv_const_mul_field,
    (hasDerivAt_cos_linear (2 * Real.pi * (k₀ : ℝ)) (x 0)).deriv]
  rw [coordPartial_def, h10, deriv_const_mul_field,
    (hasDerivAt_cos_linear (2 * Real.pi * (k₁ : ℝ)) (x 1)).deriv]
  ring

/-- Eigenfunction identity $-\Delta \phi_{k_0, k_1, c} = 4\pi^2(k_0^2 + k_1^2)\phi_{k_0, k_1, c}$
for `coordDiffOps` on `trigMode2D k₀ k₁ c`. -/
lemma coordDiffOps_laplacian_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) :
    coordDiffOps.laplacian (trigMode2D k₀ k₁ c) x =
      -((2 * Real.pi * (k₀ : ℝ)) ^ 2 + (2 * Real.pi * (k₁ : ℝ)) ^ 2) *
        trigMode2D k₀ k₁ c x := by
  change coordPartial 0 (coordPartial 0 (trigMode2D k₀ k₁ c)) x +
    coordPartial 1 (coordPartial 1 (trigMode2D k₀ k₁ c)) x = _
  have h00 : (fun s : ℝ ↦ coordPartial 0 (trigMode2D k₀ k₁ c) (Function.update x 0 s)) =
      fun s : ℝ ↦ (-c * (2 * Real.pi * (k₀ : ℝ)) * Real.cos (2 * Real.pi * (k₁ : ℝ) * x 1)) *
        Real.sin (2 * Real.pi * (k₀ : ℝ) * s) := by
    ext s
    rw [coordPartial_zero_trigMode2D]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have h11 : (fun s : ℝ ↦ coordPartial 1 (trigMode2D k₀ k₁ c) (Function.update x 1 s)) =
      fun s : ℝ ↦ (-c * (2 * Real.pi * (k₁ : ℝ)) * Real.cos (2 * Real.pi * (k₀ : ℝ) * x 0)) *
        Real.sin (2 * Real.pi * (k₁ : ℝ) * s) := by
    ext s
    rw [coordPartial_one_trigMode2D]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [coordPartial_def, h00, deriv_const_mul_field,
    (hasDerivAt_sin_linear (2 * Real.pi * (k₀ : ℝ)) (x 0)).deriv]
  rw [coordPartial_def, h11, deriv_const_mul_field,
    (hasDerivAt_sin_linear (2 * Real.pi * (k₁ : ℝ)) (x 1)).deriv]
  simp only [trigMode2D_apply]
  ring

end Periodic2DCalculus

/-! ### 2. Benchmark Evolution PDEs (Appendix C.1–C.4) -/

section BenchmarkPDEOperators

/-- Right-hand side $\alpha \Delta u + f$ of the 2D transient heat conduction equation
(Appendix C.1). -/
def heatConductionRHS (ops : Periodic2DDiffOps) (α : ℝ)
    (u f : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ α * ops.laplacian u x + f x

lemma heatConductionRHS_def (ops : Periodic2DDiffOps) (α : ℝ) (u f : (Fin 2 → ℝ) → ℝ) :
    heatConductionRHS ops α u f = fun x ↦ α * ops.laplacian u x + f x :=
  by rfl

@[simp, grind =]
lemma heatConductionRHS_apply (ops : Periodic2DDiffOps) (α : ℝ)
    (u f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    heatConductionRHS ops α u f x = α * ops.laplacian u x + f x :=
  by rfl

/-- Periodic boundary value problem formulation of the 2D transient heat conduction equation
$\partial_t u = \alpha \Delta u + f$ as an `EvolutionProblem`. -/
def heatConductionProblem (ops : Periodic2DDiffOps) (α : ℝ) :
    EvolutionProblem ((Fin 2 → ℝ) → ℝ) ((Fin 2 → ℝ) → ℝ) ((Fin 2 → ℝ) → ℝ)
      ((Fin 2 → ℝ) → (Fin 2 → ℝ)) ((Fin 2 → ℝ) → ℝ) where
  diffOp := heatConductionRHS ops α
  boundaryOp := periodicBoundaryResidual

lemma heatConductionProblem_def (ops : Periodic2DDiffOps) (α : ℝ) :
    heatConductionProblem ops α =
      { diffOp := heatConductionRHS ops α, boundaryOp := periodicBoundaryResidual } :=
  by rfl

/-- Modal action of the unforced heat operator on a cosine eigenmode `trigMode2D k₀ k₁ c`. -/
lemma heatConductionRHS_trigMode2D (α : ℝ) (k₀ k₁ : ℤ) (c : ℝ) (x : Fin 2 → ℝ) :
    heatConductionRHS coordDiffOps α (trigMode2D k₀ k₁ c) 0 x =
      -α * ((2 * Real.pi * (k₀ : ℝ)) ^ 2 + (2 * Real.pi * (k₁ : ℝ)) ^ 2) *
        trigMode2D k₀ k₁ c x := by
  rw [heatConductionRHS_apply, coordDiffOps_laplacian_trigMode2D]
  simp only [Pi.zero_apply, add_zero]
  ring

/-- Right-hand side $d_1 \Delta u + d_2 u(1 - u^2)$ of the 2D Allen–Cahn equation
(Appendix C.2). -/
def allenCahnRHS (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ d₁ * ops.laplacian u x + d₂ * u x * (1 - u x ^ 2)

lemma allenCahnRHS_def (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    allenCahnRHS ops d₁ d₂ u = fun x ↦ d₁ * ops.laplacian u x + d₂ * u x * (1 - u x ^ 2) :=
  by rfl

@[simp, grind =]
lemma allenCahnRHS_apply (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    allenCahnRHS ops d₁ d₂ u x = d₁ * ops.laplacian u x + d₂ * u x * (1 - u x ^ 2) :=
  by rfl

/-- Periodic boundary value problem formulation of the 2D Allen–Cahn equation
$\partial_t u = d_1 \Delta u + d_2 u(1 - u^2)$ as an `EvolutionProblem`. -/
def allenCahnProblem (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ) :
    EvolutionProblem ((Fin 2 → ℝ) → ℝ) Unit ((Fin 2 → ℝ) → ℝ)
      ((Fin 2 → ℝ) → (Fin 2 → ℝ)) ((Fin 2 → ℝ) → ℝ) where
  diffOp := fun u _ ↦ allenCahnRHS ops d₁ d₂ u
  boundaryOp := periodicBoundaryResidual

lemma allenCahnProblem_def (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ) :
    allenCahnProblem ops d₁ d₂ =
      { diffOp := fun u _ ↦ allenCahnRHS ops d₁ d₂ u,
        boundaryOp := periodicBoundaryResidual } :=
  by rfl

/-- Homogeneous equilibria $u \equiv c$ with $c \in \{0, 1, -1\}$ are steady states of the
Allen–Cahn operator under `coordDiffOps`. -/
lemma allenCahnRHS_const_equilibria (d₁ d₂ c : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    allenCahnRHS coordDiffOps d₁ d₂ (fun _ ↦ c) = 0 := by
  ext x
  rw [allenCahnRHS_apply, Pi.zero_apply]
  have hlap : coordDiffOps.laplacian (fun _ ↦ c) x = 0 := by
    change coordPartial 0 (coordPartial 0 (fun _ ↦ c)) x +
      coordPartial 1 (coordPartial 1 (fun _ ↦ c)) x = 0
    have h0 : coordPartial 0 (fun _ ↦ c) = fun _ ↦ 0 := by
      ext y; rw [coordPartial_def, deriv_const]
    have h1 : coordPartial 1 (fun _ ↦ c) = fun _ ↦ 0 := by
      ext y; rw [coordPartial_def, deriv_const]
    rw [h0, h1]
    simp [coordPartial_def]
  rw [hlap]
  rcases hc with rfl | rfl | rfl <;> ring

/-- Chemical potential $w = -d_1 \Delta u + d_2 (u^3 - u)$ of the Cahn–Hilliard equation
(Appendix C.3). -/
def cahnHilliardChemicalPotential (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ -d₁ * ops.laplacian u x + d₂ * (u x ^ 3 - u x)

lemma cahnHilliardChemicalPotential_def (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) :
    cahnHilliardChemicalPotential ops d₁ d₂ u =
      fun x ↦ -d₁ * ops.laplacian u x + d₂ * (u x ^ 3 - u x) :=
  by rfl

@[simp, grind =]
lemma cahnHilliardChemicalPotential_apply (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    cahnHilliardChemicalPotential ops d₁ d₂ u x =
      -d₁ * ops.laplacian u x + d₂ * (u x ^ 3 - u x) :=
  by rfl

/-- Fourth-order right-hand side $\Delta w = \Delta(-d_1 \Delta u + d_2 (u^3 - u))$ of the
Cahn–Hilliard equation (Appendix C.3). -/
def cahnHilliardRHS (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  ops.laplacian (cahnHilliardChemicalPotential ops d₁ d₂ u)

lemma cahnHilliardRHS_def (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    cahnHilliardRHS ops d₁ d₂ u = ops.laplacian (cahnHilliardChemicalPotential ops d₁ d₂ u) :=
  by rfl

@[simp, grind =]
lemma cahnHilliardRHS_apply (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    cahnHilliardRHS ops d₁ d₂ u x =
      ops.laplacian (cahnHilliardChemicalPotential ops d₁ d₂ u) x :=
  by rfl

/-- Periodic boundary value problem formulation of the Cahn–Hilliard equation
$\partial_t u = \Delta w$ as an `EvolutionProblem`. -/
def cahnHilliardProblem (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ) :
    EvolutionProblem ((Fin 2 → ℝ) → ℝ) Unit ((Fin 2 → ℝ) → ℝ)
      ((Fin 2 → ℝ) → (Fin 2 → ℝ)) ((Fin 2 → ℝ) → ℝ) where
  diffOp := fun u _ ↦ cahnHilliardRHS ops d₁ d₂ u
  boundaryOp := periodicBoundaryResidual

lemma cahnHilliardProblem_def (ops : Periodic2DDiffOps) (d₁ d₂ : ℝ) :
    cahnHilliardProblem ops d₁ d₂ =
      { diffOp := fun u _ ↦ cahnHilliardRHS ops d₁ d₂ u,
        boundaryOp := periodicBoundaryResidual } :=
  by rfl

private lemma integral_cos_two_pi_int_mul_zero_one (k : ℤ) (hk : k ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * s) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h2pi : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
        (Real.cos (2 * Real.pi * (k : ℝ) * s)) s := by
    intro s _
    have hs := (hasDerivAt_sin_linear (2 * Real.pi * (k : ℝ)) s).div_const
      (2 * Real.pi * (k : ℝ))
    refine hs.congr_deriv ?_
    exact mul_div_cancel_left₀ _ h2pi
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * s))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    have heq : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_int_mul_pi]
  simp [hsin]

/-- Zero-frequency Fourier orthogonality (mass conservation identity) of the Laplacian on any 2D
cosine mode `trigMode2D k₀ k₁ c` over $\Omega = [0,1]^2$:
$\int_0^1 \int_0^1 \Delta \phi_{k_0, k_1, c}(x_0, x_1)\,dx_1\,dx_0 = 0$. -/
theorem cahnHilliard_zero_mean_mode (k₀ k₁ : ℤ) (c : ℝ) :
    ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
      coordDiffOps.laplacian (trigMode2D k₀ k₁ c) ![x₀, x₁] = 0 := by
  simp only [coordDiffOps_laplacian_trigMode2D, trigMode2D_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases hk1 : k₁ = 0
  · subst hk1
    by_cases hk0 : k₀ = 0
    · subst hk0
      simp
    · simp [integral_cos_two_pi_int_mul_zero_one k₀ hk0]
  · simp [integral_cos_two_pi_int_mul_zero_one k₁ hk1]

/-- 2D advection term $(u \cdot \nabla w)(x) = u_0(x) \partial_{x_0} w(x) +
u_1(x) \partial_{x_1} w(x)$. -/
def advection2D (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (w : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ u x 0 * ops.grad w x 0 + u x 1 * ops.grad w x 1

lemma advection2D_def (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (w : (Fin 2 → ℝ) → ℝ) :
    advection2D ops u w = fun x ↦ u x 0 * ops.grad w x 0 + u x 1 * ops.grad w x 1 :=
  by rfl

@[simp, grind =]
lemma advection2D_apply (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (w : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    advection2D ops u w x = u x 0 * ops.grad w x 0 + u x 1 * ops.grad w x 1 :=
  by rfl

/-- Right-hand side $\nu \Delta w - (\nabla^\perp \psi) \cdot \nabla w + f$ of the 2D
incompressible Navier–Stokes equation in vorticity formulation (Appendix C.4). -/
def navierStokesVorticityRHS (ops : Periodic2DDiffOps) (ν : ℝ)
    (w ψ f : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ ν * ops.laplacian w x - advection2D ops (ops.perpGrad ψ) w x + f x

lemma navierStokesVorticityRHS_def (ops : Periodic2DDiffOps) (ν : ℝ)
    (w ψ f : (Fin 2 → ℝ) → ℝ) :
    navierStokesVorticityRHS ops ν w ψ f =
      fun x ↦ ν * ops.laplacian w x - advection2D ops (ops.perpGrad ψ) w x + f x :=
  by rfl

@[simp, grind =]
lemma navierStokesVorticityRHS_apply (ops : Periodic2DDiffOps) (ν : ℝ)
    (w ψ f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    navierStokesVorticityRHS ops ν w ψ f x =
      ν * ops.laplacian w x - advection2D ops (ops.perpGrad ψ) w x + f x :=
  by rfl

/-- Stream-function relation $\Delta \psi = w$ connecting vorticity $w$ to the Biot–Savart
velocity $u = \nabla^\perp \psi = (-\partial_{x_1}\psi, \partial_{x_0}\psi)$. -/
def IsStreamFunction (ops : Periodic2DDiffOps) (w ψ : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ x : Fin 2 → ℝ, ops.laplacian ψ x = w x

@[simp, grind =]
lemma isStreamFunction_iff (ops : Periodic2DDiffOps) (w ψ : (Fin 2 → ℝ) → ℝ) :
    IsStreamFunction ops w ψ ↔ ∀ x : Fin 2 → ℝ, ops.laplacian ψ x = w x :=
  by rfl

/-- 2D scalar curl (vorticity) $(\nabla \times u)(x) = \partial_{x_0} u_1(x) -
\partial_{x_1} u_0(x)$ on 2D velocity fields. -/
def curl2D (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ ops.partialDeriv 0 (fun y ↦ u y 1) x - ops.partialDeriv 1 (fun y ↦ u y 0) x

lemma curl2D_def (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    curl2D ops u =
      fun x ↦ ops.partialDeriv 0 (fun y ↦ u y 1) x - ops.partialDeriv 1 (fun y ↦ u y 0) x :=
  by rfl

@[simp, grind =]
lemma curl2D_apply (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) :
    curl2D ops u x =
      ops.partialDeriv 0 (fun y ↦ u y 1) x - ops.partialDeriv 1 (fun y ↦ u y 0) x :=
  by rfl

/-- 2D curl of the skew-gradient velocity $u = \nabla^\perp \psi = (-\partial_{x_1}\psi,
\partial_{x_0}\psi)$ equals the Laplacian $\Delta \psi$. -/
theorem curl2D_perpGrad (ops : Periodic2DDiffOps) (ψ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    curl2D ops (ops.perpGrad ψ) x = ops.laplacian ψ x := by
  have h0 : (fun y ↦ ops.perpGrad ψ y 0) = fun y ↦ -(ops.partialDeriv 1 ψ y) := by
    ext y
    rw [ops.perpGrad_zero, ops.grad_eq]
  have h1 : (fun y ↦ ops.perpGrad ψ y 1) = fun y ↦ ops.partialDeriv 0 ψ y := by
    ext y
    rw [ops.perpGrad_one, ops.grad_eq]
  rw [curl2D_apply, h0, h1, ops.partialDeriv_neg, sub_neg_eq_add, ops.laplacian_eq]

/-- Biot–Savart vorticity recovery: if $\psi$ satisfies $\Delta \psi = w$ (`IsStreamFunction`),
then the skew-gradient velocity $u = \nabla^\perp \psi$ has vorticity $\nabla \times u = w$. -/
theorem curl2D_perpGrad_eq_of_isStreamFunction (ops : Periodic2DDiffOps)
    {w ψ : (Fin 2 → ℝ) → ℝ} (hψ : IsStreamFunction ops w ψ) (x : Fin 2 → ℝ) :
    curl2D ops (ops.perpGrad ψ) x = w x := by
  rw [curl2D_perpGrad, hψ x]

/-- Incompressibility (divergence-free) predicate $\nabla \cdot u = \partial_{x_0} u_0 +
\partial_{x_1} u_1 = 0$ on 2D velocity fields. -/
def IsDivergenceFree2D (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ x : Fin 2 → ℝ,
    ops.partialDeriv 0 (fun y ↦ u y 0) x + ops.partialDeriv 1 (fun y ↦ u y 1) x = 0

@[simp, grind =]
lemma isDivergenceFree2D_iff (ops : Periodic2DDiffOps) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    IsDivergenceFree2D ops u ↔
      ∀ x : Fin 2 → ℝ,
        ops.partialDeriv 0 (fun y ↦ u y 0) x + ops.partialDeriv 1 (fun y ↦ u y 1) x = 0 :=
  by rfl

/-- The Biot–Savart velocity field $u = \nabla^\perp \psi$ is divergence-free whenever the
mixed second partial derivatives of $\psi$ commute. -/
theorem isDivergenceFree2D_perpGrad (ops : Periodic2DDiffOps) (ψ : (Fin 2 → ℝ) → ℝ)
    (hcomm : ∀ x : Fin 2 → ℝ,
      ops.partialDeriv 0 (ops.partialDeriv 1 ψ) x =
        ops.partialDeriv 1 (ops.partialDeriv 0 ψ) x) :
    IsDivergenceFree2D ops (ops.perpGrad ψ) := by
  intro x
  have h0 : (fun y ↦ ops.perpGrad ψ y 0) = fun y ↦ -(ops.partialDeriv 1 ψ y) := by
    ext y
    rw [ops.perpGrad_zero, ops.grad_eq]
  have h1 : (fun y ↦ ops.perpGrad ψ y 1) = fun y ↦ ops.partialDeriv 0 ψ y := by
    ext y
    rw [ops.perpGrad_one, ops.grad_eq]
  rw [h0, h1, ops.partialDeriv_neg, hcomm x, neg_add_cancel]

/-- Every Biot–Savart velocity field generated by a cosine stream function `trigMode2D k₀ k₁ c`
is divergence-free under `coordDiffOps`. -/
lemma isDivergenceFree2D_coordDiffOps_perpGrad_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) :
    IsDivergenceFree2D coordDiffOps (coordDiffOps.perpGrad (trigMode2D k₀ k₁ c)) :=
  isDivergenceFree2D_perpGrad coordDiffOps (trigMode2D k₀ k₁ c)
    (coordDiffOps_mixed_partials_trigMode2D k₀ k₁ c)

/-- Concrete Biot–Savart witness: for any cosine stream function `ψ = trigMode2D k₀ k₁ c`,
the induced vorticity `w = coordDiffOps.laplacian ψ` satisfies `IsStreamFunction`,
`IsDivergenceFree2D`, and `curl2D` recovery simultaneously. -/
lemma isStreamFunction_coordDiffOps_trigMode2D (k₀ k₁ : ℤ) (c : ℝ) :
    let ψ := trigMode2D k₀ k₁ c
    let w := coordDiffOps.laplacian ψ
    IsStreamFunction coordDiffOps w ψ ∧
      IsDivergenceFree2D coordDiffOps (coordDiffOps.perpGrad ψ) ∧
      (∀ x : Fin 2 → ℝ, curl2D coordDiffOps (coordDiffOps.perpGrad ψ) x = w x) := by
  intro ψ w
  refine ⟨fun _ ↦ rfl, isDivergenceFree2D_coordDiffOps_perpGrad_trigMode2D k₀ k₁ c, fun x ↦ ?_⟩
  exact curl2D_perpGrad_eq_of_isStreamFunction coordDiffOps (fun _ ↦ rfl) x

/-- Periodic boundary value problem formulation of the 2D Navier–Stokes vorticity equation
$\partial_t w = \nu \Delta w - (\nabla^\perp \psi) \cdot \nabla w + f$ parameterized by forcing
$f$ and Biot–Savart stream-function solver $w \mapsto \psi$. -/
def navierStokesVorticityProblem (ops : Periodic2DDiffOps) (ν : ℝ) :
    EvolutionProblem ((Fin 2 → ℝ) → ℝ)
      (((Fin 2 → ℝ) → ℝ) × (((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ)))
      ((Fin 2 → ℝ) → ℝ) ((Fin 2 → ℝ) → (Fin 2 → ℝ)) ((Fin 2 → ℝ) → ℝ) where
  diffOp := fun w p ↦ navierStokesVorticityRHS ops ν w (p.2 w) p.1
  boundaryOp := periodicBoundaryResidual

lemma navierStokesVorticityProblem_def (ops : Periodic2DDiffOps) (ν : ℝ) :
    navierStokesVorticityProblem ops ν =
      { diffOp := fun w p ↦ navierStokesVorticityRHS ops ν w (p.2 w) p.1,
        boundaryOp := periodicBoundaryResidual } :=
  by rfl

end BenchmarkPDEOperators

/-! ### 3. Periodic Gaussian Process Covariance Kernel (Appendix C.5, Eq. 15) -/

section PeriodicGPKernel

/-- Periodic Gaussian process covariance kernel from Appendix C.5, Eq. (15):
$k(x, y) = \exp\left(-\frac{1}{2\ell^2} \sum_{d=0}^{1} \sin^2(\pi (x_d - y_d))\right)$. -/
def periodicGPKernel (ℓ : ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  Real.exp (-(1 / (2 * ℓ ^ 2)) * ∑ d : Fin 2, (Real.sin (Real.pi * (x d - y d))) ^ 2)

lemma periodicGPKernel_def (ℓ : ℝ) (x y : Fin 2 → ℝ) :
    periodicGPKernel ℓ x y =
      Real.exp (-(1 / (2 * ℓ ^ 2)) * ∑ d : Fin 2, (Real.sin (Real.pi * (x d - y d))) ^ 2) :=
  by rfl

@[simp, grind =]
lemma periodicGPKernel_apply (ℓ : ℝ) (x y : Fin 2 → ℝ) :
    periodicGPKernel ℓ x y =
      Real.exp (-(1 / (2 * ℓ ^ 2)) * ∑ d : Fin 2, (Real.sin (Real.pi * (x d - y d))) ^ 2) :=
  by rfl

/-- Symmetry $k(x, y) = k(y, x)$ of the periodic Gaussian process covariance kernel. -/
theorem periodicGPKernel_symm (ℓ : ℝ) (x y : Fin 2 → ℝ) :
    periodicGPKernel ℓ x y = periodicGPKernel ℓ y x := by
  simp only [periodicGPKernel_apply]
  congr 2
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have harg : Real.pi * (x d - y d) = -(Real.pi * (y d - x d)) := by ring
  rw [harg, Real.sin_neg, neg_sq]

/-- Unit diagonal $k(x, x) = 1$ of the periodic Gaussian process covariance kernel. -/
theorem periodicGPKernel_self (ℓ : ℝ) (x : Fin 2 → ℝ) :
    periodicGPKernel ℓ x x = 1 := by
  simp [periodicGPKernel_apply]

/-- Strict positivity $0 < k(x, y)$ of the periodic Gaussian process covariance kernel. -/
theorem periodicGPKernel_pos (ℓ : ℝ) (x y : Fin 2 → ℝ) :
    0 < periodicGPKernel ℓ x y := by
  rw [periodicGPKernel_apply]
  exact Real.exp_pos _

/-- Upper bound $k(x, y) \le 1$ of the periodic Gaussian process covariance kernel. -/
theorem periodicGPKernel_le_one (ℓ : ℝ) (x y : Fin 2 → ℝ) :
    periodicGPKernel ℓ x y ≤ 1 := by
  rw [periodicGPKernel_apply, Real.exp_le_one_iff]
  have hnonneg :
      0 ≤ (1 / (2 * ℓ ^ 2)) * ∑ d : Fin 2, (Real.sin (Real.pi * (x d - y d))) ^ 2 := by
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun d _ ↦ sq_nonneg _
  linarith

/-- Left $\mathbb{Z}^2$-periodicity $k(x + m, y) = k(x, y)$ for $m \in \mathbb{Z}^2$. -/
theorem periodicGPKernel_periodic_left (ℓ : ℝ) (x y : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    periodicGPKernel ℓ (fun d ↦ x d + (m d : ℝ)) y = periodicGPKernel ℓ x y := by
  simp only [periodicGPKernel_apply]
  congr 2
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have harg : Real.pi * ((x d + (m d : ℝ)) - y d) =
      Real.pi * (x d - y d) + (m d : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
    show m d * ↑(2 : ℕ) = 2 * m d by ring, zpow_mul]
  norm_num

/-- Right $\mathbb{Z}^2$-periodicity $k(x, y + m) = k(x, y)$ for $m \in \mathbb{Z}^2$. -/
theorem periodicGPKernel_periodic_right (ℓ : ℝ) (x y : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    periodicGPKernel ℓ x (fun d ↦ y d + (m d : ℝ)) = periodicGPKernel ℓ x y := by
  rw [periodicGPKernel_symm, periodicGPKernel_periodic_left, periodicGPKernel_symm]

private def periodicGPFeature (x : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => Real.cos (2 * Real.pi * x 0)
  | 1 => Real.sin (2 * Real.pi * x 0)
  | 2 => Real.cos (2 * Real.pi * x 1)
  | 3 => Real.sin (2 * Real.pi * x 1)

private lemma periodicGPFeature_inner (x y : Fin 2 → ℝ) :
    ∑ α : Fin 4, periodicGPFeature x α * periodicGPFeature y α =
      Real.cos (2 * Real.pi * (x 0 - y 0)) + Real.cos (2 * Real.pi * (x 1 - y 1)) := by
  simp only [Fin.sum_univ_four, periodicGPFeature]
  have h0 : Real.cos (2 * Real.pi * (x 0 - y 0)) =
      Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * y 0) +
        Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * y 0) := by
    rw [show 2 * Real.pi * (x 0 - y 0) = 2 * Real.pi * x 0 - 2 * Real.pi * y 0 by ring,
      Real.cos_sub]
  have h1 : Real.cos (2 * Real.pi * (x 1 - y 1)) =
      Real.cos (2 * Real.pi * x 1) * Real.cos (2 * Real.pi * y 1) +
        Real.sin (2 * Real.pi * x 1) * Real.sin (2 * Real.pi * y 1) := by
    rw [show 2 * Real.pi * (x 1 - y 1) = 2 * Real.pi * x 1 - 2 * Real.pi * y 1 by ring,
      Real.cos_sub]
  linarith

private lemma sin_sq_eq_half_one_sub_cos (θ : ℝ) :
    (Real.sin θ) ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
  have hc := Real.cos_two_mul' θ
  have hpyth := Real.sin_sq_add_cos_sq θ
  linarith

private lemma periodicGPKernel_eq_exp_feature (ℓ : ℝ) (x y : Fin 2 → ℝ) :
    periodicGPKernel ℓ x y =
      Real.exp (-2 * (1 / (4 * ℓ ^ 2))) *
        Real.exp ((1 / (4 * ℓ ^ 2)) *
          ∑ α : Fin 4, periodicGPFeature x α * periodicGPFeature y α) := by
  rw [periodicGPKernel_apply, periodicGPFeature_inner, ← Real.exp_add]
  congr 1
  simp only [Fin.sum_univ_two, sin_sq_eq_half_one_sub_cos]
  have h0 : 2 * (Real.pi * (x 0 - y 0)) = 2 * Real.pi * (x 0 - y 0) := by ring
  have h1 : 2 * (Real.pi * (x 1 - y 1)) = 2 * Real.pi * (x 1 - y 1) := by ring
  rw [h0, h1]
  ring

private lemma exp_inner_posSemidef {N d : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (Φ : Fin N → Fin d → ℝ) (c : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      c i * c j * Real.exp (r * ∑ α : Fin d, Φ i α * Φ j α) := by
  have hexp : ∀ i j : Fin N,
      c i * c j * Real.exp (r * ∑ α : Fin d, Φ i α * Φ j α) =
        ∑' m : ℕ, (r ^ m / (m.factorial : ℝ)) *
          (c i * c j * (∑ α : Fin d, Φ i α * Φ j α) ^ m) := by
    intro i j
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_pow]
    ring
  have hsumm : ∀ i j : Fin N,
      Summable (fun m : ℕ ↦ (r ^ m / (m.factorial : ℝ)) *
        (c i * c j * (∑ α : Fin d, Φ i α * Φ j α) ^ m)) := by
    intro i j
    have hs := (NormedSpace.expSeries_div_summable
      (r * ∑ α : Fin d, Φ i α * Φ j α)).mul_left (c i * c j)
    refine hs.congr fun m ↦ ?_
    rw [mul_pow]
    ring
  simp_rw [hexp]
  have hswap : (∑ i : Fin N, ∑ j : Fin N,
      ∑' m : ℕ, (r ^ m / (m.factorial : ℝ)) *
        (c i * c j * (∑ α : Fin d, Φ i α * Φ j α) ^ m)) =
      ∑' m : ℕ, ∑ i : Fin N, ∑ j : Fin N,
        (r ^ m / (m.factorial : ℝ)) *
          (c i * c j * (∑ α : Fin d, Φ i α * Φ j α) ^ m) := by
    simp_rw [← Fintype.sum_prod_type']
    exact (Summable.tsum_finsetSum fun (p : Fin N × Fin N) _ ↦ hsumm p.1 p.2).symm
  rw [hswap]
  refine tsum_nonneg fun m ↦ ?_
  have hfact :
      (∑ i : Fin N, ∑ j : Fin N,
        (r ^ m / (m.factorial : ℝ)) *
          (c i * c j * (∑ α : Fin d, Φ i α * Φ j α) ^ m)) =
      (r ^ m / (m.factorial : ℝ)) *
        ∑ σ : Fin m → Fin d, (∑ i : Fin N, c i * ∏ t : Fin m, Φ i (σ t)) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have hpow : ∀ i j : Fin N,
        c i * c j * (∑ α : Fin d, Φ i α * Φ j α) ^ m =
          ∑ σ : Fin m → Fin d,
            (c i * ∏ t : Fin m, Φ i (σ t)) * (c j * ∏ t : Fin m, Φ j (σ t)) := by
      intro i j
      rw [Fintype.sum_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hpow]
    calc (∑ i : Fin N, ∑ j : Fin N, ∑ σ : Fin m → Fin d,
          (c i * ∏ t : Fin m, Φ i (σ t)) * (c j * ∏ t : Fin m, Φ j (σ t)))
        = ∑ i : Fin N, ∑ σ : Fin m → Fin d, ∑ j : Fin N,
            (c i * ∏ t : Fin m, Φ i (σ t)) * (c j * ∏ t : Fin m, Φ j (σ t)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_comm
      _ = ∑ σ : Fin m → Fin d, ∑ i : Fin N, ∑ j : Fin N,
            (c i * ∏ t : Fin m, Φ i (σ t)) * (c j * ∏ t : Fin m, Φ j (σ t)) :=
          Finset.sum_comm
      _ = ∑ σ : Fin m → Fin d, (∑ i : Fin N, c i * ∏ t : Fin m, Φ i (σ t)) ^ 2 := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← sq]
  rw [hfact]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun σ _ ↦ sq_nonneg _

/-- Positive semidefiniteness of the periodic Gaussian process covariance kernel:
for any finite set of spatial points $x_1, \dots, x_N \in \mathbb{R}^2$ and weights
$c_1, \dots, c_N \in \mathbb{R}$, $\sum_{i,j} c_i c_j k(x_i, x_j) \ge 0$. -/
theorem periodicGPKernel_posSemidef (ℓ : ℝ) (N : ℕ)
    (x : Fin N → (Fin 2 → ℝ)) (c : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * periodicGPKernel ℓ (x i) (x j) := by
  have hrewrite :
      (∑ i : Fin N, ∑ j : Fin N, c i * c j * periodicGPKernel ℓ (x i) (x j)) =
        Real.exp (-2 * (1 / (4 * ℓ ^ 2))) *
          ∑ i : Fin N, ∑ j : Fin N,
            c i * c j * Real.exp ((1 / (4 * ℓ ^ 2)) *
              ∑ α : Fin 4, periodicGPFeature (x i) α * periodicGPFeature (x j) α) := by
    simp_rw [periodicGPKernel_eq_exp_feature]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrewrite]
  refine mul_nonneg (Real.exp_nonneg _) ?_
  exact exp_inner_posSemidef (1 / (4 * ℓ ^ 2)) (by positivity)
    (fun i ↦ periodicGPFeature (x i)) c

end PeriodicGPKernel

attribute [nolint defsWithUnderscore]
  IsPeriodic2D periodicBoundaryResidual
  Periodic2DDiffOps.partialDeriv Periodic2DDiffOps.laplacian
  Periodic2DDiffOps.grad Periodic2DDiffOps.perpGrad
  coordPartial coordDiffOps trigMode2D
  heatConductionRHS heatConductionProblem
  allenCahnRHS allenCahnProblem
  cahnHilliardChemicalPotential cahnHilliardRHS cahnHilliardProblem
  advection2D navierStokesVorticityRHS IsStreamFunction curl2D
  IsDivergenceFree2D navierStokesVorticityProblem periodicGPKernel

end Papers.arxiv_2505_20721
