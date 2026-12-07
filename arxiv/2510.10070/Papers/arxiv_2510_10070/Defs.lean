module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rendon Restrepo, O. Gressel, "An
   efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with
   vertical vacuum boundary conditions", arXiv:2510.10070 (v2),
   https://arxiv.org/abs/2510.10070v2, DOI: https://doi.org/10.1051/0004-6361/202557659. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Core Definitions for Shearing-Box Spectral Poisson Solvers (`arXiv:2510.10070v2`)

Core mathematical definitions from S. Rendon Restrepo and O. Gressel, *"An efficient spectral
Poisson solver for the nirvana-III code: the shearing-box case with vertical vacuum boundary
conditions"* (`arXiv:2510.10070v2`, `A&A` 706, A65, 2026), covering differential operators,
shearing-box coordinate and wave-vector transformations, the SASHA decomposition, the 1D and
screened 3D Green's functions and their truncated Fourier transform, and the analytic test
profiles and Jeans instability formulas.

## Main declarations

* `deriv2`, `laplacian3D`, `shearedLaplacian3D`: 1D second derivative, 3D Cartesian Laplacian,
  and sheared-coordinate Laplacian.
* `shearOffset`, `shearedWaveVector`, `unshearedWaveVector`, `fromPeriodicCoords`,
  `toPeriodicCoords`, `IsShearPeriodicX`, `IsPeriodicXY`, `IsPeriodicXYZ`, `boxFourierCoeff`:
  shearing-box coordinate and Fourier wave-vector transformations, periodicity predicates, and
  3D box Fourier coefficients (`aa57659-25.tex`, Sect. 1–2.2, Eqs. (2)–(3), (6)).
* `boxMean`, `verticalCenterOfMass`, `sashaBackgroundPotential`, `sashaPotential`: SASHA
  volume average, center of mass, parabolic background potential, and superposition
  (`aa57659-25.tex`, Sect. 2.2, Eqs. (4)–(5)).
* `green1D`, `helmholtzGreen1D`, `rectWindow`, `truncatedGreen1D`, `fourierGreen1D`,
  `fourierGreenFormula`, `greenConvolution1D`, `truncatedGreenConvolution1D`: 1D and screened
  Green's functions, rectangular truncation, and regularized Fourier kernel (`aa57659-25.tex`,
  Sect. 2.3, Eqs. (8)–(14), Appendix A Eqs. (A.1)–(A.4)).
* `gaussianDensity1D`, `gaussianSlope1D`, `gaussianPotential1D`, `gaussianDensity3D`,
  `gaussianModePlus`, `gaussianModeMinus`, `gaussianCoeff3D`, `gaussianVerticalProfile3D`,
  `gaussianPotential3D`, `relError`, `l2RelError`, `jeansDensity`, `jeansLength`,
  `jeansOscPeriod`, `jeansCollapseTime`: analytic test profiles, error norms, and Jeans
  instability parameters (`aa57659-25.tex`, Sect. 3, Eqs. (16)–(25)).

## Source correspondence

Compiled source `aa57659-25.tex` (`arXiv:2510.10070v2`), Sections 1–3
and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Real

/-! ### Differential Operators -/

/-- Second derivative `f''(z)` of a scalar function `f : ℝ → ℝ`. -/
noncomputable def deriv2 (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv f) z

/-- Unfolding lemma for `deriv2`. -/
theorem deriv2_def (f : ℝ → ℝ) :
    deriv2 f = fun z ↦ deriv (deriv f) z := by
  unfold deriv2; rfl

/-- Evaluation lemma for `deriv2`. -/
@[simp]
theorem deriv2_apply (f : ℝ → ℝ) (z : ℝ) :
    deriv2 f z = deriv (deriv f) z := by
  unfold deriv2; rfl

/-- Three-dimensional Cartesian Laplacian `∂²Φ/∂x² + ∂²Φ/∂y² + ∂²Φ/∂z²` at `(x, y, z)`. -/
noncomputable def laplacian3D (Φ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ deriv (fun x' ↦ Φ (x', p.2.1, p.2.2)) x) p.1 +
    deriv (fun y ↦ deriv (fun y' ↦ Φ (p.1, y', p.2.2)) y) p.2.1 +
    deriv (fun z ↦ deriv (fun z' ↦ Φ (p.1, p.2.1, z')) z) p.2.2

/-- Unfolding lemma for `laplacian3D`. -/
theorem laplacian3D_def (Φ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    laplacian3D Φ p =
      deriv (fun x ↦ deriv (fun x' ↦ Φ (x', p.2.1, p.2.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ Φ (p.1, y', p.2.2)) y) p.2.1 +
        deriv (fun z ↦ deriv (fun z' ↦ Φ (p.1, p.2.1, z')) z) p.2.2 := by
  unfold laplacian3D; rfl

/-- First-order sheared horizontal derivative `∂_{x'} f + s ∂_{y'} f` in periodic coordinates. -/
noncomputable def shearedDerivX (s : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x' ↦ f (x', p.2.1, p.2.2)) p.1 +
    s * deriv (fun y' ↦ f (p.1, y', p.2.2)) p.2.1

/-- Unfolding lemma for `shearedDerivX`. -/
theorem shearedDerivX_def (s : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    shearedDerivX s f p =
      deriv (fun x' ↦ f (x', p.2.1, p.2.2)) p.1 +
        s * deriv (fun y' ↦ f (p.1, y', p.2.2)) p.2.1 := by
  unfold shearedDerivX; rfl

/-- Three-dimensional Laplacian expressed in sheared periodic coordinates `(x', y', z')` with
shear slope `s = Δy₀(t) / L_x`: `(∂_{x'} + s ∂_{y'})² + ∂_{y'}² + ∂_{z'}²`. -/
noncomputable def shearedLaplacian3D (s : ℝ) (Φtilde : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  shearedDerivX s (shearedDerivX s Φtilde) p +
    deriv (fun y ↦ deriv (fun y' ↦ Φtilde (p.1, y', p.2.2)) y) p.2.1 +
    deriv (fun z ↦ deriv (fun z' ↦ Φtilde (p.1, p.2.1, z')) z) p.2.2

/-- Unfolding lemma for `shearedLaplacian3D`. -/
theorem shearedLaplacian3D_def (s : ℝ) (Φtilde : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    shearedLaplacian3D s Φtilde p =
      shearedDerivX s (shearedDerivX s Φtilde) p +
        deriv (fun y ↦ deriv (fun y' ↦ Φtilde (p.1, y', p.2.2)) y) p.2.1 +
        deriv (fun z ↦ deriv (fun z' ↦ Φtilde (p.1, p.2.1, z')) z) p.2.2 := by
  unfold shearedLaplacian3D; rfl

/-! ### Section 2.1: Shearing-Box Mapping to Fully Periodic Points -/

/-- Azimuthal shear offset `Δy₀(t) = mod(3/2 · Ω · L_x · t, L_y)` in `[0, L_y)` (`aa57659-25.tex`,
Sect. 2.1, Eq. (3)). -/
noncomputable def shearOffset (Ω Lx Ly t : ℝ) : ℝ :=
  Int.fract ((3 / 2 * Ω * Lx * t) / Ly) * Ly

/-- Unfolding lemma for `shearOffset`. -/
theorem shearOffset_def (Ω Lx Ly t : ℝ) :
    shearOffset Ω Lx Ly t = Int.fract ((3 / 2 * Ω * Lx * t) / Ly) * Ly := by
  unfold shearOffset; rfl

/-- Wave-vector `k(t) = (K_x + (Δy₀(t) / L_x) K_y, K_y, K_z)` in the horizontally periodic frame
(`aa57659-25.tex`, Sect. 2.1, Eq. (3)). -/
noncomputable def shearedWaveVector (Δy0 Lx : ℝ) (K : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (K.1 + (Δy0 / Lx) * K.2.1, K.2.1, K.2.2)

/-- Unfolding lemma for `shearedWaveVector`. -/
theorem shearedWaveVector_def (Δy0 Lx : ℝ) (K : ℝ × ℝ × ℝ) :
    shearedWaveVector Δy0 Lx K = (K.1 + (Δy0 / Lx) * K.2.1, K.2.1, K.2.2) := by
  unfold shearedWaveVector; rfl

/-- Evaluation lemma for `shearedWaveVector`. -/
@[simp]
theorem shearedWaveVector_apply (Δy0 Lx Kx Ky Kz : ℝ) :
    shearedWaveVector Δy0 Lx (Kx, Ky, Kz) = (Kx + (Δy0 / Lx) * Ky, Ky, Kz) := by
  unfold shearedWaveVector; rfl

/-- Inverse wave-vector mapping `K = (k_x - (Δy₀ / L_x) k_y, k_y, k_z)` recovering initial-frame
wave-vectors from periodic-frame wave-vectors (`aa57659-25.tex`, Sect. 2.1). -/
noncomputable def unshearedWaveVector (Δy0 Lx : ℝ) (k : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (k.1 - (Δy0 / Lx) * k.2.1, k.2.1, k.2.2)

/-- Unfolding lemma for `unshearedWaveVector`. -/
theorem unshearedWaveVector_def (Δy0 Lx : ℝ) (k : ℝ × ℝ × ℝ) :
    unshearedWaveVector Δy0 Lx k = (k.1 - (Δy0 / Lx) * k.2.1, k.2.1, k.2.2) := by
  unfold unshearedWaveVector; rfl

/-- Evaluation lemma for `unshearedWaveVector`. -/
@[simp]
theorem unshearedWaveVector_apply (Δy0 Lx kx ky kz : ℝ) :
    unshearedWaveVector Δy0 Lx (kx, ky, kz) = (kx - (Δy0 / Lx) * ky, ky, kz) := by
  unfold unshearedWaveVector; rfl

/-- Map from sheared periodic coordinates `(x', y', z')` to physical shearing-box coordinates
`(x', y' - (Δy₀ / L_x) x', z')` (`aa57659-25.tex`, Sect. 2.1). -/
noncomputable def fromPeriodicCoords (Δy0 Lx : ℝ) (p' : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p'.1, p'.2.1 - (Δy0 / Lx) * p'.1, p'.2.2)

/-- Unfolding lemma for `fromPeriodicCoords`. -/
theorem fromPeriodicCoords_def (Δy0 Lx : ℝ) (p' : ℝ × ℝ × ℝ) :
    fromPeriodicCoords Δy0 Lx p' = (p'.1, p'.2.1 - (Δy0 / Lx) * p'.1, p'.2.2) := by
  unfold fromPeriodicCoords; rfl

/-- Evaluation lemma for `fromPeriodicCoords`. -/
@[simp]
theorem fromPeriodicCoords_apply (Δy0 Lx x' y' z' : ℝ) :
    fromPeriodicCoords Δy0 Lx (x', y', z') = (x', y' - (Δy0 / Lx) * x', z') := by
  unfold fromPeriodicCoords; rfl

/-- Map from physical shearing-box coordinates `(x, y, z)` to sheared periodic coordinates
`(x, y + (Δy₀ / L_x) x, z)` (`aa57659-25.tex`, Sect. 2.1). -/
noncomputable def toPeriodicCoords (Δy0 Lx : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + (Δy0 / Lx) * p.1, p.2.2)

/-- Unfolding lemma for `toPeriodicCoords`. -/
theorem toPeriodicCoords_def (Δy0 Lx : ℝ) (p : ℝ × ℝ × ℝ) :
    toPeriodicCoords Δy0 Lx p = (p.1, p.2.1 + (Δy0 / Lx) * p.1, p.2.2) := by
  unfold toPeriodicCoords; rfl

/-- Evaluation lemma for `toPeriodicCoords`. -/
@[simp]
theorem toPeriodicCoords_apply (Δy0 Lx x y z : ℝ) :
    toPeriodicCoords Δy0 Lx (x, y, z) = (x, y + (Δy0 / Lx) * x, z) := by
  unfold toPeriodicCoords; rfl

/-- Shear-periodicity along `x`: `f(x + L_x, y, z) = f(x, y + Δy₀, z)` (`aa57659-25.tex`,
Sect. 2.1). -/
def IsShearPeriodicX (Lx Δy0 : ℝ) (f : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, f (x + Lx, y, z) = f (x, y + Δy0, z)

/-- Unfolding lemma for `IsShearPeriodicX`. -/
theorem isShearPeriodicX_iff (Lx Δy0 : ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    IsShearPeriodicX Lx Δy0 f ↔ ∀ x y z : ℝ, f (x + Lx, y, z) = f (x, y + Δy0, z) := by
  unfold IsShearPeriodicX; rfl

/-- Strict horizontal `(L_x, L_y)`-periodicity in `(x, y)` (`aa57659-25.tex`, Sect. 2.1). -/
def IsPeriodicXY (Lx Ly : ℝ) (f : ℝ × ℝ × ℝ → ℝ) : Prop :=
  (∀ x y z : ℝ, f (x + Lx, y, z) = f (x, y, z)) ∧
    (∀ x y z : ℝ, f (x, y + Ly, z) = f (x, y, z))

/-- Unfolding lemma for `IsPeriodicXY`. -/
theorem isPeriodicXY_iff (Lx Ly : ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    IsPeriodicXY Lx Ly f ↔
      (∀ x y z : ℝ, f (x + Lx, y, z) = f (x, y, z)) ∧
        (∀ x y z : ℝ, f (x, y + Ly, z) = f (x, y, z)) := by
  unfold IsPeriodicXY; rfl

/-- Strict triple `(L_x, L_y, L_z)`-periodicity in `(x, y, z)` (`aa57659-25.tex`, Sect. 1–2.2,
Eqs. (2), (6)). -/
def IsPeriodicXYZ (Lx Ly Lz : ℝ) (f : ℝ × ℝ × ℝ → ℝ) : Prop :=
  (∀ x y z : ℝ, f (x + Lx, y, z) = f (x, y, z)) ∧
    (∀ x y z : ℝ, f (x, y + Ly, z) = f (x, y, z)) ∧
    (∀ x y z : ℝ, f (x, y, z + Lz) = f (x, y, z))

/-- Unfolding lemma for `IsPeriodicXYZ`. -/
theorem isPeriodicXYZ_iff (Lx Ly Lz : ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    IsPeriodicXYZ Lx Ly Lz f ↔
      (∀ x y z : ℝ, f (x + Lx, y, z) = f (x, y, z)) ∧
        (∀ x y z : ℝ, f (x, y + Ly, z) = f (x, y, z)) ∧
        (∀ x y z : ℝ, f (x, y, z + Lz) = f (x, y, z)) := by
  unfold IsPeriodicXYZ; rfl

/-- Three-dimensional box Fourier coefficient
`f̂(k) = ∫_0^{L_x} ∫_0^{L_y} ∫_{-L_z/2}^{L_z/2} f(x, y, z) exp(i (k · r)) dz dy dx`
(`aa57659-25.tex`, Sect. 1, Eq. (2)). -/
noncomputable def boxFourierCoeff (Lx Ly Lz : ℝ) (k : ℝ × ℝ × ℝ)
    (f : ℝ × ℝ × ℝ → ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
    (f (x, y, z) : ℂ) * Complex.exp (Complex.I * ((k.1 * x + k.2.1 * y + k.2.2 * z : ℝ) : ℂ))

/-- Unfolding lemma for `boxFourierCoeff`. -/
theorem boxFourierCoeff_def (Lx Ly Lz : ℝ) (k : ℝ × ℝ × ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    boxFourierCoeff Lx Ly Lz k f =
      ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2),
        (f (x, y, z) : ℂ) *
          Complex.exp (Complex.I * ((k.1 * x + k.2.1 * y + k.2.2 * z : ℝ) : ℂ)) := by
  unfold boxFourierCoeff; rfl

/-! ### Section 2.2: Superposition Analytical-Spectral Hybrid Approach (SASHA) -/

/-- Volume-averaged quantity `⟨f⟩` over `[0, L_x] × [0, L_y] × [-L_z/2, L_z/2]` (`aa57659-25.tex`,
Sect. 2.2, Eq. (4)). -/
noncomputable def boxMean (Lx Ly Lz : ℝ) (f : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  (1 / (Lx * Ly * Lz)) *
    ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z)

/-- Unfolding lemma for `boxMean`. -/
theorem boxMean_def (Lx Ly Lz : ℝ) (f : ℝ × ℝ × ℝ → ℝ) :
    boxMean Lx Ly Lz f =
      (1 / (Lx * Ly * Lz)) *
        ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-Lz / 2)..(Lz / 2), f (x, y, z) := by
  unfold boxMean; rfl

/-- Vertical coordinate of the center of mass `z₀ = ⟨z ρ⟩ / ⟨ρ⟩` (`aa57659-25.tex`, Sect. 2.2,
Eq. (5)). -/
noncomputable def verticalCenterOfMass (Lx Ly Lz : ℝ) (ρ : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  boxMean Lx Ly Lz (fun p ↦ p.2.2 * ρ p) / boxMean Lx Ly Lz ρ

/-- Unfolding lemma for `verticalCenterOfMass`. -/
theorem verticalCenterOfMass_def (Lx Ly Lz : ℝ) (ρ : ℝ × ℝ × ℝ → ℝ) :
    verticalCenterOfMass Lx Ly Lz ρ =
      boxMean Lx Ly Lz (fun p ↦ p.2.2 * ρ p) / boxMean Lx Ly Lz ρ := by
  unfold verticalCenterOfMass; rfl

/-- Zeroth-order parabolic vertical potential `Φ₀(z) = 4 π G ⟨ρ⟩ z (z / 2 - z₀)` for the uniform
mean-density subproblem (`aa57659-25.tex`, Sect. 2.2, Eq. (5)). -/
noncomputable def sashaBackgroundPotential (G ρMean z0 z : ℝ) : ℝ :=
  4 * π * G * ρMean * z * (z / 2 - z0)

/-- Unfolding lemma for `sashaBackgroundPotential`. -/
theorem sashaBackgroundPotential_def (G ρMean z0 z : ℝ) :
    sashaBackgroundPotential G ρMean z0 z = 4 * π * G * ρMean * z * (z / 2 - z0) := by
  unfold sashaBackgroundPotential; rfl

/-- Full SASHA gravitational potential `Φ(x, y, z) = Φ₀(z) + Φ_P(x, y, z)` (`aa57659-25.tex`,
Sect. 2.2). -/
noncomputable def sashaPotential (G ρMean z0 : ℝ) (ΦP : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  sashaBackgroundPotential G ρMean z0 p.2.2 + ΦP p

/-- Unfolding lemma for `sashaPotential`. -/
theorem sashaPotential_def (G ρMean z0 : ℝ) (ΦP : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sashaPotential G ρMean z0 ΦP p = sashaBackgroundPotential G ρMean z0 p.2.2 + ΦP p := by
  unfold sashaPotential; rfl

/-! ### Section 2.3 & Appendix A: VGF-HybridBC Green's Functions and Fourier Kernel -/

/-- One-dimensional free-space Green's function `𝒢_{1D}(z, z') = (1 / 2) |z - z'|`
(`aa57659-25.tex`, Sect. 2.3, Eq. (8)). -/
noncomputable def green1D (z z' : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |z - z'|

/-- Unfolding lemma for `green1D`. -/
theorem green1D_def (z z' : ℝ) :
    green1D z z' = (1 / 2 : ℝ) * |z - z'| := by
  unfold green1D; rfl

/-- Evaluation lemma for `green1D`. -/
@[simp]
theorem green1D_apply (z z' : ℝ) :
    green1D z z' = (1 / 2 : ℝ) * |z - z'| := by
  unfold green1D; rfl

/-- Screened 1D Helmholtz Green's function `𝒢_k(r)` (`(1/2)|r|` for `k = 0`, `-(1/(2k)) exp(-k|r|)`
for `k ≠ 0`) (`aa57659-25.tex`, Sect. 2.3, Eq. (10)). -/
noncomputable def helmholtzGreen1D (k r : ℝ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) * |r| else -(1 / (2 * k)) * Real.exp (-k * |r|)

/-- Unfolding lemma for `helmholtzGreen1D`. -/
theorem helmholtzGreen1D_def (k r : ℝ) :
    helmholtzGreen1D k r =
      if k = 0 then (1 / 2 : ℝ) * |r| else -(1 / (2 * k)) * Real.exp (-k * |r|) := by
  unfold helmholtzGreen1D; rfl

/-- Evaluation of `helmholtzGreen1D` at `k = 0`. -/
@[simp]
theorem helmholtzGreen1D_zero (r : ℝ) :
    helmholtzGreen1D 0 r = (1 / 2 : ℝ) * |r| := by
  rw [helmholtzGreen1D_def]; simp

/-- Evaluation of `helmholtzGreen1D` for `k ≠ 0`. -/
theorem helmholtzGreen1D_of_ne_zero {k : ℝ} (hk : k ≠ 0) (r : ℝ) :
    helmholtzGreen1D k r = -(1 / (2 * k)) * Real.exp (-k * |r|) := by
  rw [helmholtzGreen1D_def]; simp [hk]

/-- Symmetric unit rectangular window `rect(u) = 1` on `[-1/2, 1/2]` and `0` outside
(`aa57659-25.tex`, Sect. 2.3, Eq. (12)). -/
noncomputable def rectWindow (u : ℝ) : ℝ :=
  if |u| ≤ 1 / 2 then 1 else 0

/-- Unfolding lemma for `rectWindow`. -/
theorem rectWindow_def (u : ℝ) :
    rectWindow u = if |u| ≤ 1 / 2 then 1 else 0 := by
  unfold rectWindow; rfl

/-- Truncated 1D Green's function `𝒢^L(r) = rect(r / (2L)) · 𝒢_k(r)` (`aa57659-25.tex`,
Sect. 2.3, Eq. (12)). -/
noncomputable def truncatedGreen1D (L k r : ℝ) : ℝ :=
  rectWindow (r / (2 * L)) * helmholtzGreen1D k r

/-- Unfolding lemma for `truncatedGreen1D`. -/
theorem truncatedGreen1D_def (L k r : ℝ) :
    truncatedGreen1D L k r = rectWindow (r / (2 * L)) * helmholtzGreen1D k r := by
  unfold truncatedGreen1D; rfl

/-- Vertical Fourier integral `𝒢̂^L(k, k_z) = ∫_{-∞}^∞ 𝒢^L(z) exp(i k_z z) dz`
(`aa57659-25.tex`, Sect. 2.3, Eq. (13), Appendix A Eq. (A.1)). -/
noncomputable def fourierGreen1D (L k kz : ℝ) : ℂ :=
  ∫ z : ℝ, (truncatedGreen1D L k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))

/-- Unfolding lemma for `fourierGreen1D`. -/
theorem fourierGreen1D_def (L k kz : ℝ) :
    fourierGreen1D L k kz =
      ∫ z : ℝ, (truncatedGreen1D L k z : ℂ) * Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) := by
  unfold fourierGreen1D; rfl

/-- Closed-form regularized Fourier-space Green's function `𝒢̂^L(k, k_z)` (`aa57659-25.tex`,
Sect. 2.3, Eq. (14), Appendix A Eqs. (A.2)–(A.4)). -/
noncomputable def fourierGreenFormula (L k kz : ℝ) : ℝ :=
  if k = 0 then
    if kz = 0 then L ^ 2 / 2
    else (kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1) / kz ^ 2
  else
    -((Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1) /
      (k ^ 2 + kz ^ 2))

/-- Unfolding lemma for `fourierGreenFormula`. -/
theorem fourierGreenFormula_def (L k kz : ℝ) :
    fourierGreenFormula L k kz =
      if k = 0 then
        if kz = 0 then L ^ 2 / 2
        else (kz * L * Real.sin (kz * L) + Real.cos (kz * L) - 1) / kz ^ 2
      else
        -((Real.exp (-k * L) * ((kz / k) * Real.sin (kz * L) - Real.cos (kz * L)) + 1) /
          (k ^ 2 + kz ^ 2)) := by
  unfold fourierGreenFormula; rfl

/-- Vertical Green's function convolution `4 π G ∫_{-L_z/2}^{L_z/2} 𝒢_k(z - z') ρ̃(z') dz'`
(`aa57659-25.tex`, Sect. 2.3, line 220 & Eq. (11)). -/
noncomputable def greenConvolution1D (G Lz k : ℝ) (ρtilde : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z'

/-- Unfolding lemma for `greenConvolution1D`. -/
theorem greenConvolution1D_def (G Lz k : ℝ) (ρtilde : ℝ → ℝ) (z : ℝ) :
    greenConvolution1D G Lz k ρtilde z =
      4 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z' := by
  unfold greenConvolution1D; rfl

/-- Truncated vertical Green's function convolution
`4 π G ∫_{-L_z/2}^{L_z/2} 𝒢^L(z - z') ρ̃(z') dz'` (`aa57659-25.tex`, Sect. 2.3, Eq. (12)). -/
noncomputable def truncatedGreenConvolution1D (G Lz L k : ℝ) (ρtilde : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * π * G * ∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z'

/-- Unfolding lemma for `truncatedGreenConvolution1D`. -/
theorem truncatedGreenConvolution1D_def (G Lz L k : ℝ) (ρtilde : ℝ → ℝ) (z : ℝ) :
    truncatedGreenConvolution1D G Lz L k ρtilde z =
      4 * π * G *
        ∫ z' in (-Lz / 2)..(Lz / 2), truncatedGreen1D L k (z - z') * ρtilde z' := by
  unfold truncatedGreenConvolution1D; rfl

/-! ### Section 3: Analytic Test Solutions, Error Norms, and Jeans Instability -/

/-- One-dimensional shifted Gaussian density profile supported on `[-L_z/2, L_z/2]`
(`aa57659-25.tex`, Sect. 3.1, Eq. (16)). -/
noncomputable def gaussianDensity1D (Lz z0 z : ℝ) : ℝ :=
  if z ∈ Icc (-Lz / 2) (Lz / 2) then Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2) else 0

/-- Unfolding lemma for `gaussianDensity1D`. -/
theorem gaussianDensity1D_def (Lz z0 z : ℝ) :
    gaussianDensity1D Lz z0 z =
      if z ∈ Icc (-Lz / 2) (Lz / 2) then Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2) else 0 := by
  unfold gaussianDensity1D; rfl

/-- Boundary slope coefficient `a` for the 1D shifted Gaussian potential (`aa57659-25.tex`,
Sect. 3.1, Eq. (18)). -/
noncomputable def gaussianSlope1D (Lz z0 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * √(π / 2) *
    (TauCeti.Real.erf ((-Lz / 2 - z0) / √2) + TauCeti.Real.erf ((Lz / 2 - z0) / √2))

/-- Unfolding lemma for `gaussianSlope1D`. -/
theorem gaussianSlope1D_def (Lz z0 : ℝ) :
    gaussianSlope1D Lz z0 =
      -(1 / 2 : ℝ) * √(π / 2) *
        (TauCeti.Real.erf ((-Lz / 2 - z0) / √2) + TauCeti.Real.erf ((Lz / 2 - z0) / √2)) := by
  unfold gaussianSlope1D; rfl

/-- Exact analytic gravitational potential `Φ(z)` for the 1D shifted Gaussian slab on
`[-L_z/2, L_z/2]` (`aa57659-25.tex`, Sect. 3.1, Eq. (17)). -/
noncomputable def gaussianPotential1D (G Lz z0 z : ℝ) : ℝ :=
  4 * π * G *
    (√(π / 2) * (z - z0) * TauCeti.Real.erf ((z - z0) / √2) +
      Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2) +
      gaussianSlope1D Lz z0 * z)

/-- Unfolding lemma for `gaussianPotential1D`. -/
theorem gaussianPotential1D_def (G Lz z0 z : ℝ) :
    gaussianPotential1D G Lz z0 z =
      4 * π * G *
        (√(π / 2) * (z - z0) * TauCeti.Real.erf ((z - z0) / √2) +
          Real.exp (-(1 / 2 : ℝ) * (z - z0) ^ 2) +
          gaussianSlope1D Lz z0 * z) := by
  unfold gaussianPotential1D; rfl

/-- Three-dimensional density profile `cos(k_x x) cos(k_y y) exp(-(1/2)(z/H)²)` supported on
`z ∈ [-L_z/2, L_z/2]` (`aa57659-25.tex`, Sect. 3.2, Eq. (20)). -/
noncomputable def gaussianDensity3D (Lz kx ky H : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if p.2.2 ∈ Icc (-Lz / 2) (Lz / 2) then
    Real.cos (kx * p.1) * Real.cos (ky * p.2.1) * Real.exp (-(1 / 2 : ℝ) * (p.2.2 / H) ^ 2)
  else 0

/-- Unfolding lemma for `gaussianDensity3D`. -/
theorem gaussianDensity3D_def (Lz kx ky H : ℝ) (p : ℝ × ℝ × ℝ) :
    gaussianDensity3D Lz kx ky H p =
      if p.2.2 ∈ Icc (-Lz / 2) (Lz / 2) then
        Real.cos (kx * p.1) * Real.cos (ky * p.2.1) * Real.exp (-(1 / 2 : ℝ) * (p.2.2 / H) ^ 2)
      else 0 := by
  unfold gaussianDensity3D; rfl

/-- Particular vertical mode function `F_+(z)` for the 3D mixed-BC Gaussian test
(`aa57659-25.tex`, Sect. 3.2, Eq. (22)). -/
noncomputable def gaussianModePlus (k H z : ℝ) : ℝ :=
  √(π / 2) * (H / (2 * k)) *
    Real.exp ((k * H / 2) * (k * H + 2 * z / H)) *
    TauCeti.Real.erf ((k * H + z / H) / √2)

/-- Unfolding lemma for `gaussianModePlus`. -/
theorem gaussianModePlus_def (k H z : ℝ) :
    gaussianModePlus k H z =
      √(π / 2) * (H / (2 * k)) *
        Real.exp ((k * H / 2) * (k * H + 2 * z / H)) *
        TauCeti.Real.erf ((k * H + z / H) / √2) := by
  unfold gaussianModePlus; rfl

/-- Particular vertical mode function `F_-(z)` for the 3D mixed-BC Gaussian test
(`aa57659-25.tex`, Sect. 3.2, Eq. (22)). -/
noncomputable def gaussianModeMinus (k H z : ℝ) : ℝ :=
  √(π / 2) * (H / (2 * k)) *
    Real.exp ((k * H / 2) * (k * H - 2 * z / H)) *
    TauCeti.Real.erf ((k * H - z / H) / √2)

/-- Unfolding lemma for `gaussianModeMinus`. -/
theorem gaussianModeMinus_def (k H z : ℝ) :
    gaussianModeMinus k H z =
      √(π / 2) * (H / (2 * k)) *
        Real.exp ((k * H / 2) * (k * H - 2 * z / H)) *
        TauCeti.Real.erf ((k * H - z / H) / √2) := by
  unfold gaussianModeMinus; rfl

/-- Homogeneous boundary coefficient `a` enforcing vacuum decay at `z = ±L_z/2` in the 3D
mixed-BC Gaussian test (`aa57659-25.tex`, Sect. 3.2, Eq. (22)). -/
noncomputable def gaussianCoeff3D (Lz k H : ℝ) : ℝ :=
  -√(π / 2) * (H / (2 * k)) *
    Real.exp ((k * H) ^ 2 / 2) *
    TauCeti.Real.erf ((k * H + Lz / (2 * H)) / √2)

/-- Unfolding lemma for `gaussianCoeff3D`. -/
theorem gaussianCoeff3D_def (Lz k H : ℝ) :
    gaussianCoeff3D Lz k H =
      -√(π / 2) * (H / (2 * k)) *
        Real.exp ((k * H) ^ 2 / 2) *
        TauCeti.Real.erf ((k * H + Lz / (2 * H)) / √2) := by
  unfold gaussianCoeff3D; rfl

/-- Vertical profile `2 a cosh(k z) + F_+(z) + F_-(z)` of the 3D mixed-BC Gaussian potential
(`aa57659-25.tex`, Sect. 3.2, Eq. (21)). -/
noncomputable def gaussianVerticalProfile3D (Lz k H z : ℝ) : ℝ :=
  2 * gaussianCoeff3D Lz k H * Real.cosh (k * z) +
    gaussianModePlus k H z + gaussianModeMinus k H z

/-- Unfolding lemma for `gaussianVerticalProfile3D`. -/
theorem gaussianVerticalProfile3D_def (Lz k H z : ℝ) :
    gaussianVerticalProfile3D Lz k H z =
      2 * gaussianCoeff3D Lz k H * Real.cosh (k * z) +
        gaussianModePlus k H z + gaussianModeMinus k H z := by
  unfold gaussianVerticalProfile3D; rfl

/-- Exact analytic 3D gravitational potential `Φ(x, y, z)` for the mixed-BC Gaussian test on
`z ∈ [-L_z/2, L_z/2]` (`aa57659-25.tex`, Sect. 3.2, Eq. (21)). -/
noncomputable def gaussianPotential3D (G Lz kx ky H : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
    gaussianVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H p.2.2

/-- Unfolding lemma for `gaussianPotential3D`. -/
theorem gaussianPotential3D_def (G Lz kx ky H : ℝ) (p : ℝ × ℝ × ℝ) :
    gaussianPotential3D G Lz kx ky H p =
      4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
        gaussianVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H p.2.2 := by
  unfold gaussianPotential3D; rfl

/-- Pointwise relative error `ε = |Φ_num - Φ_a| / |Φ_a|` (`aa57659-25.tex`, Sect. 3.1,
Eq. (19)). -/
noncomputable def relError (Φnum Φa : ℝ) : ℝ :=
  |Φnum - Φa| / |Φa|

/-- Unfolding lemma for `relError`. -/
theorem relError_def (Φnum Φa : ℝ) :
    relError Φnum Φa = |Φnum - Φa| / |Φa| := by
  unfold relError; rfl

/-- Normalized discrete `L₂` relative error norm `‖ε‖₂ = (1 / N) √(∑_i ε_i²)`
(`aa57659-25.tex`, Sect. 3.3, Eq. (23)). -/
noncomputable def l2RelError {ι : Type*} [Fintype ι] (N : ℝ) (ε : ι → ℝ) : ℝ :=
  (1 / N) * √(∑ i, (ε i) ^ 2)

/-- Unfolding lemma for `l2RelError`. -/
theorem l2RelError_def {ι : Type*} [Fintype ι] (N : ℝ) (ε : ι → ℝ) :
    l2RelError N ε = (1 / N) * √(∑ i, (ε i) ^ 2) := by
  unfold l2RelError; rfl

/-- Sinusoidally perturbed uniform density `ρ(x) = ρ₀ (1 + A cos(2 π x / λ))` for the 1D Jeans
instability test (`aa57659-25.tex`, Sect. 3.4, Eq. (24)). -/
noncomputable def jeansDensity (ρ0 A lam x : ℝ) : ℝ :=
  ρ0 * (1 + A * Real.cos (2 * π * x / lam))

/-- Unfolding lemma for `jeansDensity`. -/
theorem jeansDensity_def (ρ0 A lam x : ℝ) :
    jeansDensity ρ0 A lam x = ρ0 * (1 + A * Real.cos (2 * π * x / lam)) := by
  unfold jeansDensity; rfl

/-- Jeans critical wavelength `λ_J = √(π c_s² / (G ρ₀))` (`aa57659-25.tex`, Sect. 3.4,
inline after Eq. (25), line 482). -/
noncomputable def jeansLength (G ρ0 cs : ℝ) : ℝ :=
  √(π * cs ^ 2 / (G * ρ0))

/-- Unfolding lemma for `jeansLength`. -/
theorem jeansLength_def (G ρ0 cs : ℝ) :
    jeansLength G ρ0 cs = √(π * cs ^ 2 / (G * ρ0)) := by
  unfold jeansLength; rfl

/-- Jeans oscillation period `T_osc = √(π / (G ρ₀)) · λ / √(λ_J² - λ²)` for stable modes
`λ < λ_J` (`aa57659-25.tex`, Sect. 3.4, Eq. (25)). -/
noncomputable def jeansOscPeriod (G ρ0 lam lamJ : ℝ) : ℝ :=
  √(π / (G * ρ0)) * (lam / √(lamJ ^ 2 - lam ^ 2))

/-- Unfolding lemma for `jeansOscPeriod`. -/
theorem jeansOscPeriod_def (G ρ0 lam lamJ : ℝ) :
    jeansOscPeriod G ρ0 lam lamJ = √(π / (G * ρ0)) * (lam / √(lamJ ^ 2 - lam ^ 2)) := by
  unfold jeansOscPeriod; rfl

/-- Jeans gravitational collapse time `T_coll = √(1 / (4 π G ρ₀)) · λ / √(λ² - λ_J²)` for
unstable modes `λ > λ_J` (`aa57659-25.tex`, Sect. 3.4, Eq. (25)). -/
noncomputable def jeansCollapseTime (G ρ0 lam lamJ : ℝ) : ℝ :=
  √(1 / (4 * π * G * ρ0)) * (lam / √(lam ^ 2 - lamJ ^ 2))

/-- Unfolding lemma for `jeansCollapseTime`. -/
theorem jeansCollapseTime_def (G ρ0 lam lamJ : ℝ) :
    jeansCollapseTime G ρ0 lam lamJ =
      √(1 / (4 * π * G * ρ0)) * (lam / √(lam ^ 2 - lamJ ^ 2)) := by
  unfold jeansCollapseTime; rfl

end Papers.arxiv_2510_10070
