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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impregnation Equations and Mass Functionals

Foundational parameter structures, partial differential equations, boundary conditions,
integral mass functionals, and structural calculus identities for the two-phase model of
porous spherical pellet impregnation with a moving liquid front (`arXiv:2501.18939`).

## Main declarations

- `ImpregnationParams`, `IsPhysicalParams`, `exampleOneParams`, `exampleTwoParams`:
  dimensionless physical parameter bundle, admissibility predicate, and numerical benchmark
  parameter choices.
- `imbibitionFlux`, `IsImbibitionFluxLaw`: volumetric liquid imbibition rate determined by
  the moving liquid front position and velocity.
- `IsSoluteTransportEq`, `IsAdsorptionKineticsEq`: dimensionless convection-reaction-diffusion
  solute transport equation and Langmuir-type adsorption-desorption kinetics equation in the
  wet region of the spherical pellet.
- `IsDanckwertsBC`, `IsFrontNeumannBC`, `IsFrontZeroAdsorption`, `IsWetBoxBounded`:
  outer-surface Danckwerts boundary condition, moving-front zero-flux Neumann and zero-adsorption
  conditions, and unit-interval concentration bounds.
- `enteredSoluteMass`, `pelletSoluteMass`: cumulative solute mass entered through the outer
  surface and total solute mass dissolved in liquid and adsorbed on pore surfaces.
- `deriv_weighted_radial_flux`, `isSoluteTransportEq_expanded_iff`,
  `sphericalRadialLaplacian_eq_inverted`, `sphericalShellIntegral_eq_inverted`:
  radial flux differentiation, expanded second-order PDE equivalence, and inverted-radius
  coordinate transformation identities.
- `adsorptionKinetics_steadyState_iff`, `adsorptionSteadyState_mem_Icc`,
  `adsorptionKinetics_inward_zero`, `adsorptionKinetics_inward_one`:
  local adsorption equilibrium characterization and unit-interval positive-invariance signs.

## Source correspondence

- `\label{ueq}` (Section 2, solute transport PDE): `IsSoluteTransportEq`,
  `isSoluteTransportEq_expanded_iff`.
- `\label{theq}` (Section 2, adsorption-desorption kinetics ODE): `IsAdsorptionKineticsEq`,
  `adsorptionKinetics_steadyState_iff`, `adsorptionSteadyState_mem_Icc`,
  `adsorptionKinetics_inward_zero`, `adsorptionKinetics_inward_one`.
- `\label{qrf}` (Section 2, volumetric imbibition flux relation): `imbibitionFlux`,
  `IsImbibitionFluxLaw`.
- `\label{bc0}` (Section 2, outer-surface Danckwerts boundary condition): `IsDanckwertsBC`.
- `\label{bc1}` (Section 2, moving-front Neumann boundary condition): `IsFrontNeumannBC`,
  `IsFrontZeroAdsorption`.
- Section 4 mass functionals $M_1(\tau)$ and $M_2(\tau)$: `enteredSoluteMass`,
  `pelletSoluteMass`.
- Section 4 numerical benchmark parameters: `exampleOneParams`, `exampleTwoParams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18939

/-- Dimensionless physical parameters governing solute transport and surface adsorption
during capillary impregnation of an isotropic spherical porous pellet. -/
@[ext]
structure ImpregnationParams where
  /-- Dimensionless adsorption capacity parameter of the pore surface. -/
  η : ℝ
  /-- Dimensionless diffusivity of the solute in the liquid phase. -/
  d : ℝ
  /-- Dimensionless adsorption rate constant. -/
  kPlus : ℝ
  /-- Dimensionless desorption rate constant. -/
  kMinus : ℝ
  /-- Dimensionless external liquid solute concentration. -/
  u0 : ℝ

/-- Default physical parameter bundle matching the first numerical benchmark. -/
noncomputable instance instInhabitedImpregnationParams : Inhabited ImpregnationParams where
  default :=
    { η := 6
      d := 1 / 10
      kPlus := 10
      kMinus := 1 / 10
      u0 := 1 }

/-- Physical admissibility of dimensionless impregnation parameters: nonnegative adsorption
capacity, strictly positive liquid diffusivity, nonnegative adsorption and desorption rate
constants, and nonnegative external solute concentration. -/
def IsPhysicalParams (p : ImpregnationParams) : Prop :=
  0 ≤ p.η ∧ 0 < p.d ∧ 0 ≤ p.kPlus ∧ 0 ≤ p.kMinus ∧ 0 ≤ p.u0

@[simp, grind =]
theorem isPhysicalParams_iff (p : ImpregnationParams) :
    IsPhysicalParams p ↔ 0 ≤ p.η ∧ 0 < p.d ∧ 0 ≤ p.kPlus ∧ 0 ≤ p.kMinus ∧ 0 ≤ p.u0 :=
  Iff.rfl

/-- First numerical benchmark parameter configuration with moderate adsorption rate. -/
noncomputable def exampleOneParams : ImpregnationParams :=
  { η := 6
    d := 1 / 10
    kPlus := 10
    kMinus := 1 / 10
    u0 := 1 }

/-- Second numerical benchmark parameter configuration with strong adsorption rate. -/
noncomputable def exampleTwoParams : ImpregnationParams :=
  { η := 6
    d := 1 / 10
    kPlus := 100
    kMinus := 1 / 10
    u0 := 1 }

/-- The first numerical benchmark parameter configuration is physically admissible. -/
theorem isPhysicalParams_exampleOneParams : IsPhysicalParams exampleOneParams := by
  rw [isPhysicalParams_iff]
  norm_num [exampleOneParams]

/-- The second numerical benchmark parameter configuration is physically admissible. -/
theorem isPhysicalParams_exampleTwoParams : IsPhysicalParams exampleTwoParams := by
  rw [isPhysicalParams_iff]
  norm_num [exampleTwoParams]

/-- Volumetric liquid imbibition rate at dimensionless time `τ` induced by a moving liquid
front `ρf` in inverted spherical coordinates. -/
noncomputable def imbibitionFlux (ρf : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (1 - ρf τ) ^ 2 * deriv ρf τ

@[simp, grind =]
theorem imbibitionFlux_def (ρf : ℝ → ℝ) (τ : ℝ) :
    imbibitionFlux ρf τ = (1 - ρf τ) ^ 2 * deriv ρf τ :=
  rfl

/-- Hydrodynamic coupling relation equating the volumetric imbibition rate `Q τ` to the
spherical front flux `(1 - ρf τ) ^ 2 * deriv ρf τ`. -/
def IsImbibitionFluxLaw (ρf Q : ℝ → ℝ) (τ : ℝ) : Prop :=
  Q τ = (1 - ρf τ) ^ 2 * deriv ρf τ

@[simp, grind =]
theorem isImbibitionFluxLaw_iff (ρf Q : ℝ → ℝ) (τ : ℝ) :
    IsImbibitionFluxLaw ρf Q τ ↔ Q τ = (1 - ρf τ) ^ 2 * deriv ρf τ :=
  Iff.rfl

/-- Dimensionless convection-reaction-diffusion solute transport equation in inverted
spherical coordinates at position `ρ` and time `τ`. -/
def IsSoluteTransportEq (p : ImpregnationParams) (Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ) : Prop :=
  (1 - ρ) ^ 2 * deriv (fun t ↦ u ρ t + p.η * θ ρ t) τ =
    -Q τ * deriv (fun r ↦ u r τ) ρ +
      p.d * deriv (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ρ

@[simp, grind =]
theorem isSoluteTransportEq_iff (p : ImpregnationParams) (Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ) :
    IsSoluteTransportEq p Q u θ ρ τ ↔
      (1 - ρ) ^ 2 * deriv (fun t ↦ u ρ t + p.η * θ ρ t) τ =
        -Q τ * deriv (fun r ↦ u r τ) ρ +
          p.d * deriv (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ u r' τ) r) ρ :=
  Iff.rfl

/-- Dimensionless Langmuir-type adsorption-desorption kinetics equation for the adsorbed
surface concentration `θ` at position `ρ` and time `τ`. -/
def IsAdsorptionKineticsEq (p : ImpregnationParams)
    (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ) : Prop :=
  deriv (fun t ↦ θ ρ t) τ = p.kPlus * u ρ τ * (1 - θ ρ τ) - p.kMinus * θ ρ τ

@[simp, grind =]
theorem isAdsorptionKineticsEq_iff (p : ImpregnationParams)
    (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ) :
    IsAdsorptionKineticsEq p u θ ρ τ ↔
      deriv (fun t ↦ θ ρ t) τ = p.kPlus * u ρ τ * (1 - θ ρ τ) - p.kMinus * θ ρ τ :=
  Iff.rfl

/-- Danckwerts boundary condition at the outer pellet surface `ρ = 0` balancing diffusive
and convective solute fluxes against the external bath concentration `p.u0`. -/
def IsDanckwertsBC (p : ImpregnationParams) (Q : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (τ : ℝ) : Prop :=
  p.d * deriv (fun r ↦ u r τ) 0 = Q τ * (u 0 τ - p.u0)

@[simp, grind =]
theorem isDanckwertsBC_iff (p : ImpregnationParams) (Q : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (τ : ℝ) :
    IsDanckwertsBC p Q u τ ↔
      p.d * deriv (fun r ↦ u r τ) 0 = Q τ * (u 0 τ - p.u0) :=
  Iff.rfl

/-- Homogeneous Neumann zero-flux boundary condition for the liquid solute concentration at
the moving liquid front `ρf τ`. -/
def IsFrontNeumannBC (ρf : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (τ : ℝ) : Prop :=
  deriv (fun r ↦ u r τ) (ρf τ) = 0

@[simp, grind =]
theorem isFrontNeumannBC_iff (ρf : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (τ : ℝ) :
    IsFrontNeumannBC ρf u τ ↔ deriv (fun r ↦ u r τ) (ρf τ) = 0 :=
  Iff.rfl

/-- Zero adsorbed species concentration condition at the advancing liquid front `ρf τ`. -/
def IsFrontZeroAdsorption (ρf : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (τ : ℝ) : Prop :=
  θ (ρf τ) τ = 0

@[simp, grind =]
theorem isFrontZeroAdsorption_iff (ρf : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (τ : ℝ) :
    IsFrontZeroAdsorption ρf θ τ ↔ θ (ρf τ) τ = 0 :=
  Iff.rfl

/-- Physical unit-interval bounds on both the liquid solute concentration `u` and the
adsorbed species concentration `θ` at position `ρ` and time `τ`. -/
def IsWetBoxBounded (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ) : Prop :=
  u ρ τ ∈ Set.Icc 0 1 ∧ θ ρ τ ∈ Set.Icc 0 1

@[simp, grind =]
theorem isWetBoxBounded_iff (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ) :
    IsWetBoxBounded u θ ρ τ ↔ u ρ τ ∈ Set.Icc 0 1 ∧ θ ρ τ ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Cumulative dimensionless solute mass that has entered the pellet across the outer
surface up to time `τ`. -/
noncomputable def enteredSoluteMass (u0 : ℝ) (Q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  u0 * ∫ ξ in (0 : ℝ)..τ, Q ξ

@[grind =]
theorem enteredSoluteMass_def (u0 : ℝ) (Q : ℝ → ℝ) (τ : ℝ) :
    enteredSoluteMass u0 Q τ = u0 * ∫ ξ in (0 : ℝ)..τ, Q ξ :=
  rfl

@[simp]
theorem enteredSoluteMass_zero (u0 : ℝ) (Q : ℝ → ℝ) :
    enteredSoluteMass u0 Q 0 = 0 := by
  simp [enteredSoluteMass]

/-- Total dimensionless solute mass contained in the wet region of the pellet at time `τ`,
combining solute dissolved in the liquid and solute adsorbed on the pore surface. -/
noncomputable def pelletSoluteMass (η : ℝ) (ρf : ℝ → ℝ) (u θ : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..(ρf τ), (u ξ τ + η * θ ξ τ) * (1 - ξ) ^ 2

@[grind =]
theorem pelletSoluteMass_def (η : ℝ) (ρf : ℝ → ℝ) (u θ : ℝ → ℝ → ℝ) (τ : ℝ) :
    pelletSoluteMass η ρf u θ τ =
      ∫ ξ in (0 : ℝ)..(ρf τ), (u ξ τ + η * θ ξ τ) * (1 - ξ) ^ 2 :=
  rfl

/-- At initial time `τ = 0`, if the liquid front starts at `ρf 0 = 0`, the total solute mass
in the pellet vanishes. -/
theorem pelletSoluteMass_zero (η : ℝ) (ρf : ℝ → ℝ) (u θ : ℝ → ℝ → ℝ)
    (h0 : ρf 0 = 0) :
    pelletSoluteMass η ρf u θ 0 = 0 := by
  simp [pelletSoluteMass, h0]

/-- Product-rule derivative of the radially weighted flux `(1 - r) ^ 2 * deriv f r` when `f`
has derivative `u_ρ` in a neighborhood of `ρ` and `u_ρ` has derivative `u_ρρ` at `ρ`. -/
theorem deriv_weighted_radial_flux {f u_ρ : ℝ → ℝ} {ρ u_ρρ : ℝ}
    (hf : ∀ᶠ r in nhds ρ, HasDerivAt f (u_ρ r) r)
    (hu_ρ : HasDerivAt u_ρ u_ρρ ρ) :
    HasDerivAt (fun r ↦ (1 - r) ^ 2 * deriv f r)
      ((1 - ρ) ^ 2 * u_ρρ - 2 * (1 - ρ) * u_ρ ρ) ρ := by
  have h_lin : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub 1
  have h_prod : HasDerivAt (fun r ↦ (1 - r) ^ 2 * u_ρ r)
      ((1 - ρ) ^ 2 * u_ρρ - 2 * (1 - ρ) * u_ρ ρ) ρ := by
    refine ((h_lin.fun_pow 2).fun_mul hu_ρ).congr_deriv ?_
    ring
  refine h_prod.congr_of_eventuallyEq ?_
  exact hf.mono fun r hr ↦ by dsimp only; rw [hr.deriv]

/-- Equivalence between the divergence form of the solute transport equation and its expanded
second-derivative form when `r ↦ u r τ` is twice differentiable near `ρ`. -/
theorem isSoluteTransportEq_expanded_iff (p : ImpregnationParams) (Q : ℝ → ℝ)
    (u θ : ℝ → ℝ → ℝ) (ρ τ : ℝ)
    (hu1 : ∀ᶠ r in nhds ρ, DifferentiableAt ℝ (fun r' ↦ u r' τ) r)
    (hu2 : DifferentiableAt ℝ (deriv (fun r ↦ u r τ)) ρ) :
    IsSoluteTransportEq p Q u θ ρ τ ↔
      (1 - ρ) ^ 2 * deriv (fun t ↦ u ρ t + p.η * θ ρ t) τ =
        p.d * (1 - ρ) ^ 2 * deriv (deriv (fun r ↦ u r τ)) ρ -
          (Q τ + 2 * p.d * (1 - ρ)) * deriv (fun r ↦ u r τ) ρ := by
  have hf : ∀ᶠ r in nhds ρ,
      HasDerivAt (fun r' ↦ u r' τ) (deriv (fun r' ↦ u r' τ) r) r :=
    hu1.mono fun r hr ↦ hr.hasDerivAt
  have h_flux := deriv_weighted_radial_flux hf hu2.hasDerivAt
  rw [isSoluteTransportEq_iff, h_flux.deriv]
  have h_rhs :
      -Q τ * deriv (fun r ↦ u r τ) ρ +
          p.d * ((1 - ρ) ^ 2 * deriv (deriv (fun r ↦ u r τ)) ρ -
            2 * (1 - ρ) * deriv (fun r ↦ u r τ) ρ) =
        p.d * (1 - ρ) ^ 2 * deriv (deriv (fun r ↦ u r τ)) ρ -
          (Q τ + 2 * p.d * (1 - ρ)) * deriv (fun r ↦ u r τ) ρ := by
    ring
  rw [h_rhs]

/-- Coordinate transformation relating the spherical radial Laplacian in inverted coordinate `ρ`
to the standard spherical radial Laplacian in `s = 1 - ρ` for `ρ ≠ 1`. -/
theorem sphericalRadialLaplacian_eq_inverted (v : ℝ → ℝ) (ρ : ℝ)
    (hv1 : ∀ᶠ s in nhds (1 - ρ), DifferentiableAt ℝ v s)
    (hv2 : DifferentiableAt ℝ (deriv v) (1 - ρ)) (hρ : ρ ≠ 1) :
    ((1 - ρ) ^ 2)⁻¹ *
        deriv (fun r ↦ (1 - r) ^ 2 * deriv (fun r' ↦ v (1 - r')) r) ρ =
      ((1 - ρ) ^ 2)⁻¹ * deriv (fun s ↦ s ^ 2 * deriv v s) (1 - ρ) := by
  have h_tendsto : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (nhds ρ) (nhds (1 - ρ)) :=
    (continuous_const.sub continuous_id).continuousAt
  have hu1 : ∀ᶠ r in nhds ρ,
      HasDerivAt (fun r' ↦ v (1 - r')) (-deriv v (1 - r)) r := by
    refine (h_tendsto.eventually hv1).mono fun r hr ↦ ?_
    have h_lin : HasDerivAt (fun r' : ℝ ↦ 1 - r') (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    rw [← mul_neg_one]
    exact hr.hasDerivAt.comp r h_lin
  have hu2 : HasDerivAt (fun r ↦ -deriv v (1 - r)) (deriv (deriv v) (1 - ρ)) ρ := by
    have h_lin : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub 1
    simpa using (hv2.hasDerivAt.comp ρ h_lin).fun_neg
  have h_lhs := deriv_weighted_radial_flux hu1 hu2
  have h_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (1 - ρ)) (1 - ρ) := by
    simpa using hasDerivAt_pow 2 (1 - ρ)
  have h_rhs := h_sq.fun_mul hv2.hasDerivAt
  rw [mul_left_cancel_iff_of_pos (inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hρ.symm)))]
  rw [h_lhs.deriv, h_rhs.deriv]
  ring

/-- Change of variables `r = 1 - ξ` transforming the inverted radial shell integral over
`0..ρf` into the standard spherical shell integral over `(1 - ρf)..1`. -/
theorem sphericalShellIntegral_eq_inverted (ρf : ℝ) (g : ℝ → ℝ) :
    ∫ ξ in (0 : ℝ)..ρf, g ξ * (1 - ξ) ^ 2 =
      ∫ r in (1 - ρf)..(1 : ℝ), g (1 - r) * r ^ 2 := by
  simpa [sub_sub_cancel] using
    intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ g (1 - r) * r ^ 2) (1 : ℝ)
      (a := 0) (b := ρf)

/-- Algebraic characterization of the local adsorption equilibrium when `p.kPlus * u + p.kMinus`
is nonzero. -/
theorem adsorptionKinetics_steadyState_iff (p : ImpregnationParams) (u θ : ℝ)
    (h : p.kPlus * u + p.kMinus ≠ 0) :
    p.kPlus * u * (1 - θ) - p.kMinus * θ = 0 ↔
      θ = (p.kPlus * u) / (p.kPlus * u + p.kMinus) := by
  rw [eq_div_iff h]
  constructor <;> intro h_eq <;> linarith

/-- Unit-interval containment of the local adsorption equilibrium under nonnegative rate
constants and `u ∈ Set.Icc 0 1`. -/
theorem adsorptionSteadyState_mem_Icc (p : ImpregnationParams) (u : ℝ)
    (hkPlus : 0 ≤ p.kPlus) (hkMinus : 0 ≤ p.kMinus)
    (hpos : 0 < p.kPlus * u + p.kMinus) (hu : u ∈ Set.Icc 0 1) :
    (p.kPlus * u) / (p.kPlus * u + p.kMinus) ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (mul_nonneg hkPlus hu.1) hpos.le, (div_le_one hpos).mpr ?_⟩
  linarith

/-- Inward-pointing nonnegative sign of the adsorption reaction rate at `θ = 0` under
nonnegative adsorption rate constant and `u ∈ Set.Icc 0 1`. -/
theorem adsorptionKinetics_inward_zero (p : ImpregnationParams) (u : ℝ)
    (hkPlus : 0 ≤ p.kPlus) (hu : u ∈ Set.Icc 0 1) :
    0 ≤ p.kPlus * u * (1 - 0) - p.kMinus * 0 := by
  nlinarith [hkPlus, hu.1]

/-- Inward-pointing nonpositive sign of the adsorption reaction rate at `θ = 1` under
nonnegative desorption rate constant. -/
theorem adsorptionKinetics_inward_one (p : ImpregnationParams) (u : ℝ)
    (hkMinus : 0 ≤ p.kMinus) :
    p.kPlus * u * (1 - 1) - p.kMinus * 1 ≤ 0 := by
  linarith

end Papers.arxiv_2501_18939

end
