module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. I. Hurtado, J. J. del Pozo, P. L.
   Garrido, "Scaling laws for stationary Navier-Stokes-Fourier flows and the unreasonable
   effectiveness of hydrodynamics at the molecular level", arXiv:2512.13205 (v1),
   https://arxiv.org/abs/2512.13205v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stationary Uniaxial Navier-Stokes-Fourier Equations and Scaling Definitions

Core mathematical structures and definitions for stationary uniaxial compressible
Navier-Stokes-Fourier (NSF) flows, their first integrals, the kinetic field, master curves and
surfaces, density-temperature separable fluids, and reduced molecular units.

## Main declarations

- `Papers.arxiv_2512_13205.StationaryNSFSystem`: divergence-form stationary uniaxial NSF
  equations for density, transverse velocity, and temperature fields on an interval.
- `Papers.arxiv_2512_13205.IntegratedNSFSystem`: integrated first-order NSF system with
  pressure `P`, shear stress `σ`, and heat current `J`.
- `Papers.arxiv_2512_13205.kineticField`: the local kinetic field
  `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2`.
- `Papers.arxiv_2512_13205.IsIsobaricDensityPrimitive` and
  `Papers.arxiv_2512_13205.IsSpatialKineticPrimitive`: primitives `𝒢_P` and `ℋ_{P,ξ}`
  generating the master curves `ℛ_P, 𝒯_P` and spatial master surface `𝒲_{P,ξ}`.
- `Papers.arxiv_2512_13205.IsHardParticleSeparable` and
  `Papers.arxiv_2512_13205.IsIPLSeparable`: density-temperature separability conditions for
  hard-particle and inverse-power-law fluids.
- `Papers.arxiv_2512_13205.hardParticleDiameter`,
  `Papers.arxiv_2512_13205.lennardJonesPotential`,
  `Papers.arxiv_2512_13205.truncatedShiftedLJ`, and `Papers.arxiv_2512_13205.ReducedUnits`:
  appendix geometric diameter, shifted Lennard-Jones potential, and reduced-unit rescalings.

## Source correspondence

- `NSF-scaling-submitted-arXiv.tex` (`arXiv:2512.13205v1`), lines 119-156, Eqs. (1)-(8),
  and Appendix lines 202-204.

## Formalization Notes

- None in core definitions; see `README.md#formalization-notes` for Appendix reduced-velocity
  exponent sign and monotonicity domain notes.
-/

namespace Papers.arxiv_2512_13205

noncomputable section

public section

/-- Divergence-form stationary uniaxial compressible Navier-Stokes-Fourier (NSF) equations on an
interval `I ⊆ ℝ` for density `ρ`, transverse velocity `v`, and temperature `T`, with local pressure
equation of state `π(ρ, T)`, shear viscosity `η(ρ, T)`, and thermal conductivity `κ(ρ, T)`. -/
structure StationaryNSFSystem (π η κ : ℝ → ℝ → ℝ) (I : Set ℝ) (ρ v T : ℝ → ℝ) : Prop where
  /-- Local pressure balance `∂_x [π(ρ(x), T(x))] = 0` on `I`. -/
  pressure_balance : ∀ x ∈ I, HasDerivAt (fun y ↦ π (ρ y) (T y)) 0 x
  /-- Transverse momentum balance `∂_x [η(ρ(x), T(x)) * ∂_x v(x)] = 0` on `I`. -/
  momentum_balance :
    ∃ dv : ℝ → ℝ,
      (∀ x ∈ I, HasDerivAt v (dv x) x) ∧
      (∀ x ∈ I, HasDerivAt (fun y ↦ η (ρ y) (T y) * dv y) 0 x)
  /-- Energy balance
  `∂_x [κ(ρ(x), T(x)) * ∂_x T(x)] + η(ρ(x), T(x)) * (∂_x v(x)) ^ 2 = 0` on `I`. -/
  energy_balance :
    ∃ dv dT : ℝ → ℝ,
      (∀ x ∈ I, HasDerivAt v (dv x) x) ∧
      (∀ x ∈ I, HasDerivAt T (dT x) x) ∧
      (∀ x ∈ I,
        HasDerivAt (fun y ↦ κ (ρ y) (T y) * dT y) (-(η (ρ x) (T x) * dv x ^ 2)) x)

/-- Integrated first-order stationary uniaxial NSF system with pressure `P`, shear stress `σ`,
and heat current `J` on `I ⊆ ℝ`. -/
structure IntegratedNSFSystem
    (π η κ : ℝ → ℝ → ℝ) (I : Set ℝ) (ρ v T : ℝ → ℝ) (P σ J : ℝ) : Prop where
  /-- Integrated pressure equation `π(ρ(x), T(x)) = P`. -/
  pressure_eq : ∀ x ∈ I, π (ρ x) (T x) = P
  /-- Integrated shear stress equation `η(ρ(x), T(x)) * ∂_x v(x) = σ`. -/
  shear_stress_eq : ∀ x ∈ I, ∃ dv : ℝ, HasDerivAt v dv x ∧ η (ρ x) (T x) * dv = σ
  /-- Integrated heat current equation `-κ(ρ(x), T(x)) * ∂_x T(x) = J + σ * v(x)`. -/
  heat_flux_eq : ∀ x ∈ I, ∃ dT : ℝ, HasDerivAt T dT x ∧ -(κ (ρ x) (T x) * dT) = J + σ * v x

/-- No-slip and thermal wall boundary conditions on `[0, 1]` with `T₀ ≥ T₁`. -/
structure WallBoundaryConditions (v T : ℝ → ℝ) (T₀ T₁ v₀ v₁ : ℝ) : Prop where
  /-- Hot wall temperature ordering `T₀ ≥ T₁`. -/
  temp_order : T₁ ≤ T₀
  /-- Temperature at `x = 0`. -/
  temp_zero : T 0 = T₀
  /-- Temperature at `x = 1`. -/
  temp_one : T 1 = T₁
  /-- Transverse velocity at `x = 0`. -/
  vel_zero : v 0 = v₀
  /-- Transverse velocity at `x = 1`. -/
  vel_one : v 1 = v₁

/-- Isobaric inversion relation `π(ρ, τ_P(ρ)) = P` and `T(x) = τ_P(ρ(x))` on `J_ρ`. -/
structure IsIsobaricTemperature
    (π : ℝ → ℝ → ℝ) (P : ℝ) (J_ρ : Set ℝ) (τ_P dτ_P : ℝ → ℝ) : Prop where
  /-- Equation of state identity `π(ρ, τ_P(ρ)) = P` on `J_ρ`. -/
  eos_inv : ∀ r ∈ J_ρ, π r (τ_P r) = P
  /-- Differentiability of `τ_P` with derivative `dτ_P` on `J_ρ`. -/
  hasDeriv : ∀ r ∈ J_ρ, HasDerivAt τ_P (dτ_P r) r

/-- Isobaric thermal conductivity `κ_P(ρ) = κ(ρ, τ_P(ρ))`. -/
@[expose] def isobaricConductivity (κ : ℝ → ℝ → ℝ) (τ_P : ℝ → ℝ) (r : ℝ) : ℝ :=
  κ r (τ_P r)

lemma isobaricConductivity_def (κ : ℝ → ℝ → ℝ) (τ_P : ℝ → ℝ) :
    isobaricConductivity κ τ_P = fun r ↦ κ r (τ_P r) :=
  rfl

@[simp]
lemma isobaricConductivity_apply (κ : ℝ → ℝ → ℝ) (τ_P : ℝ → ℝ) (r : ℝ) :
    isobaricConductivity κ τ_P r = κ r (τ_P r) :=
  rfl

/-- Isobaric shear viscosity `η_P(ρ) = η(ρ, τ_P(ρ))`. -/
@[expose] def isobaricViscosity (η : ℝ → ℝ → ℝ) (τ_P : ℝ → ℝ) (r : ℝ) : ℝ :=
  η r (τ_P r)

lemma isobaricViscosity_def (η : ℝ → ℝ → ℝ) (τ_P : ℝ → ℝ) :
    isobaricViscosity η τ_P = fun r ↦ η r (τ_P r) :=
  rfl

@[simp]
lemma isobaricViscosity_apply (η : ℝ → ℝ → ℝ) (τ_P : ℝ → ℝ) (r : ℝ) :
    isobaricViscosity η τ_P r = η r (τ_P r) :=
  rfl

/-- Local kinetic field `ω(x) = (1 / 2) * (v(x) + J / σ) ^ 2` measuring the quadratic excess
velocity relative to the ratio of heat current to shear stress. -/
@[expose] def kineticField (v : ℝ → ℝ) (J σ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v x + J / σ) ^ 2

lemma kineticField_def (v : ℝ → ℝ) (J σ : ℝ) :
    kineticField v J σ = fun x ↦ (1 / 2 : ℝ) * (v x + J / σ) ^ 2 :=
  rfl

@[simp]
lemma kineticField_apply (v : ℝ → ℝ) (J σ x : ℝ) :
    kineticField v J σ x = (1 / 2 : ℝ) * (v x + J / σ) ^ 2 :=
  rfl

/-- A primitive `𝒢_P` on `J_ρ` satisfying `𝒢'_P(ρ) = -κ_P(ρ) * τ'_P(ρ) / η_P(ρ)`. -/
@[expose] def IsIsobaricDensityPrimitive
    (κ_P η_P dτ_P : ℝ → ℝ) (J_ρ : Set ℝ) (G_P : ℝ → ℝ) : Prop :=
  ∀ r ∈ J_ρ, η_P r ≠ 0 ∧ HasDerivAt G_P (-(κ_P r * dτ_P r) / η_P r) r

lemma isIsobaricDensityPrimitive_def
    (κ_P η_P dτ_P : ℝ → ℝ) (J_ρ : Set ℝ) (G_P : ℝ → ℝ) :
    IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P =
      ∀ r ∈ J_ρ, η_P r ≠ 0 ∧ HasDerivAt G_P (-(κ_P r * dτ_P r) / η_P r) r :=
  rfl

@[simp]
lemma isIsobaricDensityPrimitive_iff
    (κ_P η_P dτ_P : ℝ → ℝ) (J_ρ : Set ℝ) (G_P : ℝ → ℝ) :
    IsIsobaricDensityPrimitive κ_P η_P dτ_P J_ρ G_P ↔
      ∀ r ∈ J_ρ, η_P r ≠ 0 ∧ HasDerivAt G_P (-(κ_P r * dτ_P r) / η_P r) r :=
  Iff.rfl

/-- A primitive `ℋ_{P,ξ}` on `J_ω` satisfying `ℋ'_{P,ξ}(ω) = (2 * ω) ^ (-1/2) * η_P(ℛ_P(ω + ξ))`. -/
@[expose] def IsSpatialKineticPrimitive
    (η_P R_P : ℝ → ℝ) (ξ : ℝ) (J_ω : Set ℝ) (H_Pξ : ℝ → ℝ) : Prop :=
  ∀ w ∈ J_ω, 0 < w ∧ HasDerivAt H_Pξ ((Real.sqrt (2 * w))⁻¹ * η_P (R_P (w + ξ))) w

lemma isSpatialKineticPrimitive_def
    (η_P R_P : ℝ → ℝ) (ξ : ℝ) (J_ω : Set ℝ) (H_Pξ : ℝ → ℝ) :
    IsSpatialKineticPrimitive η_P R_P ξ J_ω H_Pξ =
      ∀ w ∈ J_ω, 0 < w ∧ HasDerivAt H_Pξ ((Real.sqrt (2 * w))⁻¹ * η_P (R_P (w + ξ))) w :=
  rfl

@[simp]
lemma isSpatialKineticPrimitive_iff
    (η_P R_P : ℝ → ℝ) (ξ : ℝ) (J_ω : Set ℝ) (H_Pξ : ℝ → ℝ) :
    IsSpatialKineticPrimitive η_P R_P ξ J_ω H_Pξ ↔
      ∀ w ∈ J_ω, 0 < w ∧ HasDerivAt H_Pξ ((Real.sqrt (2 * w))⁻¹ * η_P (R_P (w + ξ))) w :=
  Iff.rfl

/-- Master temperature curve `𝒯_P(u) = τ_P(ℛ_P(u))`. -/
@[expose] def masterTemperatureCurve (τ_P R_P : ℝ → ℝ) (u : ℝ) : ℝ :=
  τ_P (R_P u)

lemma masterTemperatureCurve_def (τ_P R_P : ℝ → ℝ) :
    masterTemperatureCurve τ_P R_P = fun u ↦ τ_P (R_P u) :=
  rfl

@[simp]
lemma masterTemperatureCurve_apply (τ_P R_P : ℝ → ℝ) (u : ℝ) :
    masterTemperatureCurve τ_P R_P u = τ_P (R_P u) :=
  rfl

/-- Biparametric master density surface `ℛ̄_P(u₁, u₂) = ℛ_P(u₂)` evaluated along the manifold
`u₂ = 𝒲_{P,ξ}(u₁) + ξ`. -/
@[expose] def masterDensitySurface (R_P : ℝ → ℝ) (_u₁ u₂ : ℝ) : ℝ :=
  R_P u₂

lemma masterDensitySurface_def (R_P : ℝ → ℝ) :
    masterDensitySurface R_P = fun _u₁ u₂ ↦ R_P u₂ :=
  rfl

@[simp]
lemma masterDensitySurface_apply (R_P : ℝ → ℝ) (u₁ u₂ : ℝ) :
    masterDensitySurface R_P u₁ u₂ = R_P u₂ :=
  rfl

/-- Biparametric master temperature surface `𝒯̄_P(u₁, u₂) = τ_P(ℛ_P(u₂))` evaluated along the
manifold `u₂ = 𝒲_{P,ξ}(u₁) + ξ`. -/
@[expose] def masterTemperatureSurface (τ_P R_P : ℝ → ℝ) (_u₁ u₂ : ℝ) : ℝ :=
  τ_P (R_P u₂)

lemma masterTemperatureSurface_def (τ_P R_P : ℝ → ℝ) :
    masterTemperatureSurface τ_P R_P = fun _u₁ u₂ ↦ τ_P (R_P u₂) :=
  rfl

@[simp]
lemma masterTemperatureSurface_apply (τ_P R_P : ℝ → ℝ) (u₁ u₂ : ℝ) :
    masterTemperatureSurface τ_P R_P u₁ u₂ = τ_P (R_P u₂) :=
  rfl

/-- Density-temperature separability for hard-particle systems (`π(ρ, T) = T * π₀(ρ)`,
`κ(ρ, T) = √T * κ₀(ρ)`, `η(ρ, T) = √T * η₀(ρ)`). -/
structure IsHardParticleSeparable (π η κ : ℝ → ℝ → ℝ) (π₀ η₀ κ₀ : ℝ → ℝ) : Prop where
  /-- Separable equation of state `π(ρ, T) = T * π₀(ρ)` for `T > 0`. -/
  eos_sep : ∀ r T, 0 < T → π r T = T * π₀ r
  /-- Separable thermal conductivity `κ(ρ, T) = √T * κ₀(ρ)` for `T > 0`. -/
  cond_sep : ∀ r T, 0 < T → κ r T = Real.sqrt T * κ₀ r
  /-- Separable shear viscosity `η(ρ, T) = √T * η₀(ρ)` for `T > 0`. -/
  visc_sep : ∀ r T, 0 < T → η r T = Real.sqrt T * η₀ r

/-- Density-temperature separability for `d`-dimensional inverse-power-law fluids with pair
potential `V(r) ∝ r ^ (-n)` (`n > 0`), parameterized by the excess-entropy-invariant density
`ρ̃ = ρ * T ^ (-d / n)`. -/
structure IsIPLSeparable
    (d n : ℝ) (π η κ : ℝ → ℝ → ℝ) (π_tilde η_tilde κ_tilde : ℝ → ℝ) : Prop where
  /-- Dimension positivity `0 < d`. -/
  dim_pos : 0 < d
  /-- Exponent positivity `0 < n`. -/
  exp_pos : 0 < n
  /-- IPL equation of state `π(ρ, T) = T ^ (1 + d / n) * π̃(ρ * T ^ (-d / n))` for `T > 0`. -/
  eos_ipl : ∀ r T, 0 < T → π r T = T ^ (1 + d / n) * π_tilde (r * T ^ (-(d / n)))
  /-- IPL thermal conductivity `κ(ρ, T) = T ^ (1/2 + (d - 1) / n) * κ̃(ρ * T ^ (-d / n))`. -/
  cond_ipl :
    ∀ r T, 0 < T → κ r T = T ^ ((1 / 2 : ℝ) + (d - 1) / n) * κ_tilde (r * T ^ (-(d / n)))
  /-- IPL shear viscosity `η(ρ, T) = T ^ (1/2 + (d - 1) / n) * η̃(ρ * T ^ (-d / n))`. -/
  visc_ipl :
    ∀ r T, 0 < T → η r T = T ^ ((1 / 2 : ℝ) + (d - 1) / n) * η_tilde (r * T ^ (-(d / n)))

/-- Particle diameter `ℓ(N) = 2 * [φ * L_⊥ ^ (d - 1) * Γ(d / 2 + 1) / (N * π ^ (d / 2))] ^ (1 / d)`
for `N` hard spheres/disks at volume fraction `φ` in a box with `L_‖ = 1` and transverse width
`L_⊥` (Appendix, line 202). -/
@[expose] def hardParticleDiameter (d φ L_perp N : ℝ) : ℝ :=
  2 * ((φ * L_perp ^ (d - 1) * Real.Gamma (d / 2 + 1)) / (N * Real.pi ^ (d / 2))) ^ (1 / d)

lemma hardParticleDiameter_def (d φ L_perp N : ℝ) :
    hardParticleDiameter d φ L_perp N =
      2 * ((φ * L_perp ^ (d - 1) * Real.Gamma (d / 2 + 1)) / (N * Real.pi ^ (d / 2))) ^ (1 / d) :=
  rfl

/-- Standard 6-12 Lennard-Jones pair potential `V_LJ(r) = 4 * ε * ((ℓ / r) ^ 12 - (ℓ / r) ^ 6)`. -/
@[expose] def lennardJonesPotential (ε ℓ r : ℝ) : ℝ :=
  4 * ε * ((ℓ / r) ^ 12 - (ℓ / r) ^ 6)

lemma lennardJonesPotential_def (ε ℓ r : ℝ) :
    lennardJonesPotential ε ℓ r = 4 * ε * ((ℓ / r) ^ 12 - (ℓ / r) ^ 6) :=
  rfl

/-- Radial derivative `V'_LJ(r) = 4 * ε * (-12 * ℓ ^ 12 / r ^ 13 + 6 * ℓ ^ 6 / r ^ 7)` of the
6-12 Lennard-Jones potential. -/
@[expose] def lennardJonesDeriv (ε ℓ r : ℝ) : ℝ :=
  4 * ε * (-12 * ℓ ^ 12 / r ^ 13 + 6 * ℓ ^ 6 / r ^ 7)

lemma lennardJonesDeriv_def (ε ℓ r : ℝ) :
    lennardJonesDeriv ε ℓ r = 4 * ε * (-12 * ℓ ^ 12 / r ^ 13 + 6 * ℓ ^ 6 / r ^ 7) :=
  rfl

/-- Truncated and linearly-shifted 6-12 Lennard-Jones potential at cutoff distance `ℓ_c`
(Appendix, line 202, where `ℓ_c = 2.5 * ℓ`). -/
@[expose] def truncatedShiftedLJ (ε ℓ ℓ_c r : ℝ) : ℝ :=
  if r < ℓ_c then
    lennardJonesPotential ε ℓ r - lennardJonesPotential ε ℓ ℓ_c -
      (r - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c
  else 0

lemma truncatedShiftedLJ_def (ε ℓ ℓ_c r : ℝ) :
    truncatedShiftedLJ ε ℓ ℓ_c r =
      if r < ℓ_c then
        lennardJonesPotential ε ℓ r - lennardJonesPotential ε ℓ ℓ_c -
          (r - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c
      else 0 :=
  rfl

/-- Radial derivative (negative force) of the truncated and linearly-shifted 6-12 Lennard-Jones
potential at cutoff distance `ℓ_c`:
`V'_{LJ,c}(r) = V'_LJ(r) - V'_LJ(ℓ_c)` for `r < ℓ_c`, and `0` for `ℓ_c ≤ r`. -/
@[expose] def truncatedShiftedLJDeriv (ε ℓ ℓ_c r : ℝ) : ℝ :=
  if r < ℓ_c then lennardJonesDeriv ε ℓ r - lennardJonesDeriv ε ℓ ℓ_c else 0

lemma truncatedShiftedLJDeriv_def (ε ℓ ℓ_c r : ℝ) :
    truncatedShiftedLJDeriv ε ℓ ℓ_c r =
      if r < ℓ_c then lennardJonesDeriv ε ℓ r - lennardJonesDeriv ε ℓ ℓ_c else 0 :=
  rfl

/-- Dimensionless reduced-unit rescaling parameters `(ℓ, ε, m, k_B)` (Appendix, line 204). -/
structure ReducedUnits where
  /-- Characteristic length scale `ℓ > 0`. -/
  lengthScale : ℝ
  /-- Characteristic energy scale `ε > 0`. -/
  energyScale : ℝ
  /-- Particle mass `m > 0`. -/
  particleMass : ℝ
  /-- Boltzmann constant `k_B > 0`. -/
  boltzmannConst : ℝ
  /-- Positivity of `ℓ`. -/
  lengthScale_pos : 0 < lengthScale
  /-- Positivity of `ε`. -/
  energyScale_pos : 0 < energyScale
  /-- Positivity of `m`. -/
  particleMass_pos : 0 < particleMass
  /-- Positivity of `k_B`. -/
  boltzmannConst_pos : 0 < boltzmannConst

/-- Dimensionless reduced spatial coordinate `x* = x / ℓ`. -/
@[expose] def ReducedUnits.position (u : ReducedUnits) (x : ℝ) : ℝ :=
  x / u.lengthScale

lemma ReducedUnits.position_def (u : ReducedUnits) :
    u.position = fun x ↦ x / u.lengthScale :=
  rfl

@[simp]
lemma ReducedUnits.position_apply (u : ReducedUnits) (x : ℝ) :
    u.position x = x / u.lengthScale :=
  rfl

/-- Reduced density `ρ* = ρ * ℓ ^ d`. -/
@[expose] def ReducedUnits.density (u : ReducedUnits) (d ρ : ℝ) : ℝ :=
  ρ * u.lengthScale ^ d

lemma ReducedUnits.density_def (u : ReducedUnits) (d : ℝ) :
    u.density d = fun ρ ↦ ρ * u.lengthScale ^ d :=
  rfl

@[simp]
lemma ReducedUnits.density_apply (u : ReducedUnits) (d ρ : ℝ) :
    u.density d ρ = ρ * u.lengthScale ^ d :=
  rfl

/-- Dimensionally consistent reduced velocity `v* = v * √(m / ε)`. -/
@[expose] def ReducedUnits.velocity (u : ReducedUnits) (v : ℝ) : ℝ :=
  v * Real.sqrt (u.particleMass / u.energyScale)

lemma ReducedUnits.velocity_def (u : ReducedUnits) :
    u.velocity = fun v ↦ v * Real.sqrt (u.particleMass / u.energyScale) :=
  rfl

@[simp]
lemma ReducedUnits.velocity_apply (u : ReducedUnits) (v : ℝ) :
    u.velocity v = v * Real.sqrt (u.particleMass / u.energyScale) :=
  rfl

/-- Reduced temperature `T* = k_B * T / ε`. -/
@[expose] def ReducedUnits.temperature (u : ReducedUnits) (T : ℝ) : ℝ :=
  u.boltzmannConst * T / u.energyScale

lemma ReducedUnits.temperature_def (u : ReducedUnits) :
    u.temperature = fun T ↦ u.boltzmannConst * T / u.energyScale :=
  rfl

@[simp]
lemma ReducedUnits.temperature_apply (u : ReducedUnits) (T : ℝ) :
    u.temperature T = u.boltzmannConst * T / u.energyScale :=
  rfl

/-- Reduced pressure `P* = P * ℓ ^ d / ε`. -/
@[expose] def ReducedUnits.pressure (u : ReducedUnits) (d P : ℝ) : ℝ :=
  P * u.lengthScale ^ d / u.energyScale

lemma ReducedUnits.pressure_def (u : ReducedUnits) (d : ℝ) :
    u.pressure d = fun P ↦ P * u.lengthScale ^ d / u.energyScale :=
  rfl

@[simp]
lemma ReducedUnits.pressure_apply (u : ReducedUnits) (d P : ℝ) :
    u.pressure d P = P * u.lengthScale ^ d / u.energyScale :=
  rfl

/-- Reduced shear stress `σ* = σ * ℓ ^ d / ε`. -/
@[expose] def ReducedUnits.shearStress (u : ReducedUnits) (d σ : ℝ) : ℝ :=
  σ * u.lengthScale ^ d / u.energyScale

lemma ReducedUnits.shearStress_def (u : ReducedUnits) (d : ℝ) :
    u.shearStress d = fun σ ↦ σ * u.lengthScale ^ d / u.energyScale :=
  rfl

@[simp]
lemma ReducedUnits.shearStress_apply (u : ReducedUnits) (d σ : ℝ) :
    u.shearStress d σ = σ * u.lengthScale ^ d / u.energyScale :=
  rfl

/-- Reduced heat current `J* = J * ℓ ^ d * √m / ε ^ (3 / 2)`. -/
@[expose] def ReducedUnits.heatCurrent (u : ReducedUnits) (d J : ℝ) : ℝ :=
  J * u.lengthScale ^ d * Real.sqrt u.particleMass / u.energyScale ^ (3 / 2 : ℝ)

lemma ReducedUnits.heatCurrent_def (u : ReducedUnits) (d : ℝ) :
    u.heatCurrent d = fun J ↦
      J * u.lengthScale ^ d * Real.sqrt u.particleMass / u.energyScale ^ (3 / 2 : ℝ) :=
  rfl

@[simp]
lemma ReducedUnits.heatCurrent_apply (u : ReducedUnits) (d J : ℝ) :
    u.heatCurrent d J =
      J * u.lengthScale ^ d * Real.sqrt u.particleMass / u.energyScale ^ (3 / 2 : ℝ) :=
  rfl

end

end

end Papers.arxiv_2512_13205
