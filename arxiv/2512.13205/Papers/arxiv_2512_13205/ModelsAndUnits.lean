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

public import Papers.arxiv_2512_13205.Defs
public import Papers.arxiv_2512_13205.FirstIntegrals
public import Papers.arxiv_2512_13205.KineticScaling
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Compressible Couette-Fourier Flow Model and Appendix Physical Relations

This module establishes:

1. **Joint consistency and non-vacuity via an explicit compressible Couette-Fourier flow**:
   an analytical stationary uniaxial compressible Navier-Stokes-Fourier (NSF) solution on `[0, 1]`
   with ideal-gas equation of state `π(ρ, T) = ρ * T`, constant transport coefficients
   `η(ρ, T) = 1`, `κ(ρ, T) = 1`, linear transverse velocity `v(x) = 1 + x`, parabolic
   temperature profile `T(x) = 3 - (1 / 2) * (1 + x) ^ 2`, and reciprocal density
   `ρ(x) = (T(x))⁻¹`, satisfying `IntegratedNSFSystem`, `StationaryNSFSystem`,
   `WallBoundaryConditions`, and both the kinetic and spatial master-curve scaling laws.
2. **Appendix geometric and molecular-dynamics identities**:
   - Volume-fraction conservation for `N` hard spheres/disks of diameter
     `hardParticleDiameter d φ L_perp N` in a `d`-dimensional box with `L_‖ = 1`.
   - Full `C^1` regularity (`ContDiffOn ℝ 1`) of the truncated and linearly shifted 6-12
     Lennard-Jones potential `truncatedShiftedLJ ε ℓ ℓ_c` on `(0, ∞)`, including continuity of
     both the potential and its radial derivative (force) at the cutoff `r = ℓ_c`.
   - Invariance of the velocity shift ratio `J / σ`, rescaling of the kinetic field `ω`, and
     invariance of the integrated NSF system under `ReducedUnits` (with spatial coordinate
     `x* = x / ℓ` and standard `ℓ ^ (d - 1)` transport prefactors), together with an explicit
     counterexample showing failure of invariance under the paper's printed `v * √(ε / m)` typo.
-/

namespace Papers.arxiv_2512_13205

noncomputable section

public section

/-! ### Explicit Compressible Couette-Fourier Flow Model -/

/-- Ideal-gas pressure equation of state `π(ρ, T) = ρ * T`. -/
@[expose] def couetteFourierEOS (r T : ℝ) : ℝ :=
  r * T

lemma couetteFourierEOS_def :
    couetteFourierEOS = fun r T ↦ r * T :=
  rfl

@[simp]
lemma couetteFourierEOS_apply (r T : ℝ) :
    couetteFourierEOS r T = r * T :=
  rfl

/-- Constant unit shear viscosity `η(ρ, T) = 1`. -/
@[expose] def couetteFourierVisc (_r _T : ℝ) : ℝ :=
  1

lemma couetteFourierVisc_def :
    couetteFourierVisc = fun _r _T ↦ (1 : ℝ) :=
  rfl

@[simp]
lemma couetteFourierVisc_apply (r T : ℝ) :
    couetteFourierVisc r T = 1 :=
  rfl

/-- Constant unit thermal conductivity `κ(ρ, T) = 1`. -/
@[expose] def couetteFourierCond (_r _T : ℝ) : ℝ :=
  1

lemma couetteFourierCond_def :
    couetteFourierCond = fun _r _T ↦ (1 : ℝ) :=
  rfl

@[simp]
lemma couetteFourierCond_apply (r T : ℝ) :
    couetteFourierCond r T = 1 :=
  rfl

/-- Linear Couette transverse velocity profile `v(x) = 1 + x`. -/
@[expose] def couetteFourierVel (x : ℝ) : ℝ :=
  1 + x

lemma couetteFourierVel_def :
    couetteFourierVel = fun x ↦ 1 + x :=
  rfl

@[simp]
lemma couetteFourierVel_apply (x : ℝ) :
    couetteFourierVel x = 1 + x :=
  rfl

/-- Parabolic Couette-Fourier temperature profile `T(x) = 3 - (1 / 2) * (1 + x) ^ 2`. -/
@[expose] def couetteFourierTemp (x : ℝ) : ℝ :=
  3 - (1 / 2 : ℝ) * (1 + x) ^ 2

lemma couetteFourierTemp_def :
    couetteFourierTemp = fun x ↦ 3 - (1 / 2 : ℝ) * (1 + x) ^ 2 :=
  rfl

@[simp]
lemma couetteFourierTemp_apply (x : ℝ) :
    couetteFourierTemp x = 3 - (1 / 2 : ℝ) * (1 + x) ^ 2 :=
  rfl

/-- Compressible Couette-Fourier density profile `ρ(x) = (T(x))⁻¹` at unit pressure `P = 1`. -/
@[expose] def couetteFourierDensity (x : ℝ) : ℝ :=
  (couetteFourierTemp x)⁻¹

lemma couetteFourierDensity_def :
    couetteFourierDensity = fun x ↦ (couetteFourierTemp x)⁻¹ :=
  rfl

@[simp]
lemma couetteFourierDensity_apply (x : ℝ) :
    couetteFourierDensity x = (couetteFourierTemp x)⁻¹ :=
  rfl

/-- Strict positivity and bounds `1 ≤ T(x) ≤ 5 / 2` of the Couette-Fourier temperature profile on
`[0, 1]`. -/
lemma couetteFourierTemp_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ couetteFourierTemp x ∧ couetteFourierTemp x ≤ 5 / 2 := by
  rcases hx with ⟨hx0, hx1⟩
  rw [couetteFourierTemp_apply]
  have hsq_lo : 1 ≤ (1 + x) ^ 2 := by nlinarith
  have hsq_hi : (1 + x) ^ 2 ≤ 4 := by nlinarith
  constructor <;> linarith

/-- Strict positivity `0 < T(x)` on `[0, 1]`. -/
lemma couetteFourierTemp_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < couetteFourierTemp x := by
  linarith [(couetteFourierTemp_bounds hx).1]

/-- Strict positivity `0 < ρ(x)` on `[0, 1]`. -/
lemma couetteFourierDensity_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < couetteFourierDensity x := by
  rw [couetteFourierDensity_apply]
  exact inv_pos.mpr (couetteFourierTemp_pos hx)

/-- Spatial derivative `v'(x) = 1` of the Couette-Fourier velocity profile. -/
lemma hasDerivAt_couetteFourierVel (x : ℝ) :
    HasDerivAt couetteFourierVel 1 x := by
  rw [couetteFourierVel_def]
  simpa using (hasDerivAt_id x).const_add (1 : ℝ)

/-- Spatial derivative `T'(x) = -(1 + x)` of the Couette-Fourier temperature profile. -/
lemma hasDerivAt_couetteFourierTemp (x : ℝ) :
    HasDerivAt couetteFourierTemp (-(1 + x)) x := by
  rw [couetteFourierTemp_def]
  have hv : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hsq : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2) (2 * (1 + x) ^ (2 - 1) * 1) x :=
    hv.pow 2
  have hhalf :
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (1 + y) ^ 2)
        ((1 / 2 : ℝ) * (2 * (1 + x) ^ (2 - 1) * 1)) x :=
    hsq.const_mul (1 / 2 : ℝ)
  convert (hasDerivAt_const x (3 : ℝ)).sub hhalf using 1
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-- Spatial differentiability of `ρ(x)` at every `x ∈ [0, 1]`. -/
lemma differentiableAt_couetteFourierDensity {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ couetteFourierDensity x := by
  rw [couetteFourierDensity_def]
  exact (hasDerivAt_couetteFourierTemp x).differentiableAt.inv
    (couetteFourierTemp_pos hx).ne'

/-- The explicit compressible Couette-Fourier flow satisfies `IntegratedNSFSystem` on `[0, 1]`
with first integrals `P = 1`, `σ = 1`, and `J = 0`. -/
theorem couetteFourierModel_integratedNSF :
    IntegratedNSFSystem
      couetteFourierEOS couetteFourierVisc couetteFourierCond
      (Set.Icc (0 : ℝ) 1)
      couetteFourierDensity couetteFourierVel couetteFourierTemp 1 1 0 where
  pressure_eq x hx := by
    simp only [couetteFourierEOS_apply, couetteFourierDensity_apply]
    exact inv_mul_cancel₀ (couetteFourierTemp_pos hx).ne'
  shear_stress_eq x _ := by
    refine ⟨1, hasDerivAt_couetteFourierVel x, ?_⟩
    simp only [couetteFourierVisc_apply, mul_one]
  heat_flux_eq x _ := by
    refine ⟨-(1 + x), hasDerivAt_couetteFourierTemp x, ?_⟩
    simp only [couetteFourierCond_apply, couetteFourierVel_apply]
    ring

/-- The explicit compressible Couette-Fourier flow satisfies the divergence-form
`StationaryNSFSystem` across the entire closed interval `[0, 1]`. -/
theorem couetteFourierModel_stationaryNSF :
    StationaryNSFSystem
      couetteFourierEOS couetteFourierVisc couetteFourierCond
      (Set.Icc (0 : ℝ) 1)
      couetteFourierDensity couetteFourierVel couetteFourierTemp where
  pressure_balance x hx := by
    have hcont : ContinuousAt couetteFourierTemp x :=
      (hasDerivAt_couetteFourierTemp x).continuousAt
    have hne : ∀ᶠ y in nhds x, couetteFourierTemp y ≠ 0 :=
      hcont.eventually_ne (couetteFourierTemp_pos hx).ne'
    have hev :
        (fun y ↦ couetteFourierEOS (couetteFourierDensity y) (couetteFourierTemp y)) =ᶠ[nhds x]
          fun _ ↦ (1 : ℝ) := by
      filter_upwards [hne] with y hy
      simp only [couetteFourierEOS_apply, couetteFourierDensity_apply]
      exact inv_mul_cancel₀ hy
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
  momentum_balance := by
    refine ⟨fun _ ↦ 1, fun x _ ↦ hasDerivAt_couetteFourierVel x, fun x _ ↦ ?_⟩
    simp only [couetteFourierVisc_apply, mul_one]
    exact hasDerivAt_const x (1 : ℝ)
  energy_balance := by
    refine ⟨fun _ ↦ 1, fun y ↦ -(1 + y),
      fun x _ ↦ hasDerivAt_couetteFourierVel x,
      fun x _ ↦ hasDerivAt_couetteFourierTemp x,
      fun x _ ↦ ?_⟩
    simp only [couetteFourierCond_apply, couetteFourierVisc_apply, one_mul, one_pow]
    have hd : HasDerivAt (fun y : ℝ ↦ -(1 + y)) (-(0 + 1)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).neg
    convert hd using 1
    ring

/-- The explicit compressible Couette-Fourier flow satisfies `WallBoundaryConditions` on `[0, 1]`
with hot wall temperature `T₀ = 5 / 2`, cold wall temperature `T₁ = 1`, and wall velocities
`v₀ = 1`, `v₁ = 2`. -/
theorem couetteFourierModel_wallBC :
    WallBoundaryConditions couetteFourierVel couetteFourierTemp (5 / 2) 1 1 2 where
  temp_order := by norm_num
  temp_zero := by
    simp only [couetteFourierTemp_apply]
    norm_num
  temp_one := by
    simp only [couetteFourierTemp_apply]
    norm_num
  vel_zero := by
    simp only [couetteFourierVel_apply]
    norm_num
  vel_one := by
    simp only [couetteFourierVel_apply]
    norm_num

/-- Isobaric temperature relation `τ_P(r) = r⁻¹` with derivative `dτ_P(r) = -(r ^ 2)⁻¹` on
`(0, ∞)` for `P = 1`. -/
lemma couetteFourierModel_isIsobaricTemperature :
    IsIsobaricTemperature
      couetteFourierEOS 1 (Set.Ioi (0 : ℝ)) (fun r ↦ r⁻¹) (fun r ↦ -(r ^ 2)⁻¹) where
  eos_inv r hr := by
    simp only [couetteFourierEOS_apply]
    exact mul_inv_cancel₀ hr.ne'
  hasDeriv r hr := hasDerivAt_inv hr.ne'

/-- Isobaric density primitive `𝒢_1(r) = -r⁻¹` on `(0, ∞)`. -/
lemma couetteFourierModel_isIsobaricDensityPrimitive :
    IsIsobaricDensityPrimitive
      (isobaricConductivity couetteFourierCond (fun r ↦ r⁻¹))
      (isobaricViscosity couetteFourierVisc (fun r ↦ r⁻¹))
      (fun r ↦ -(r ^ 2)⁻¹)
      (Set.Ioi (0 : ℝ))
      (fun r ↦ -r⁻¹) := by
  intro r hr
  simp only [isobaricViscosity_apply, isobaricConductivity_apply,
    couetteFourierVisc_apply, couetteFourierCond_apply]
  refine ⟨one_ne_zero, ?_⟩
  convert (hasDerivAt_inv hr.ne').neg using 1
  ring

/-- Spatial kinetic primitive `ℋ_{1, -3}(w) = √(2 * w)` on `(0, ∞)`. -/
lemma couetteFourierModel_isSpatialKineticPrimitive :
    IsSpatialKineticPrimitive
      (isobaricViscosity couetteFourierVisc (fun r ↦ r⁻¹))
      (fun u ↦ -u⁻¹)
      (-3)
      (Set.Ioi (0 : ℝ))
      (fun w ↦ Real.sqrt (2 * w)) := by
  intro w hw
  have hw_pos : 0 < w := hw
  refine ⟨hw_pos, ?_⟩
  simp only [isobaricViscosity_apply, couetteFourierVisc_apply, mul_one]
  have h2w : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) w :=
    (hasDerivAt_id w).const_mul 2
  have h2w_ne : 2 * w ≠ 0 := by linarith
  have hcomp :
      HasDerivAt (fun y : ℝ ↦ Real.sqrt (2 * y)) (1 / (2 * Real.sqrt (2 * w)) * (2 * 1)) w :=
    (Real.hasDerivAt_sqrt h2w_ne).comp w h2w
  convert hcomp using 1
  have hsqrt_ne : Real.sqrt (2 * w) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hsqrt_ne]

/-- Verification of both the kinetic master-curve collapse (`ξ = -3`) and the spatial
master-surface scaling (`s = 1, σ = 1, ζ = 1`) for the explicit compressible Couette-Fourier
flow on `[0, 1]`. -/
theorem couetteFourierModel_kinetic_and_spatial_scaling :
    let τ_P : ℝ → ℝ := fun r ↦ r⁻¹
    let R_P : ℝ → ℝ := fun u ↦ -u⁻¹
    let W_Pξ : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    let ξ : ℝ := -3
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      couetteFourierDensity x = R_P (kineticField couetteFourierVel 0 1 x + ξ) ∧
      couetteFourierTemp x =
        masterTemperatureCurve τ_P R_P (kineticField couetteFourierVel 0 1 x + ξ) ∧
      kineticField couetteFourierVel 0 1 x = W_Pξ (1 * 1 * x + 1) := by
  intro τ_P R_P W_Pξ ξ x hx
  have hT_pos : 0 < couetteFourierTemp x := couetteFourierTemp_pos hx
  have hT_ne : couetteFourierTemp x ≠ 0 := hT_pos.ne'
  have hω : kineticField couetteFourierVel 0 1 x = (1 / 2 : ℝ) * (1 + x) ^ 2 := by
    simp only [kineticField_apply, couetteFourierVel_apply]
    ring
  have hω_shift : kineticField couetteFourierVel 0 1 x + ξ = -couetteFourierTemp x := by
    rw [hω]
    simp only [ξ, couetteFourierTemp_apply]
    ring
  have hρ_eq : couetteFourierDensity x = R_P (kineticField couetteFourierVel 0 1 x + ξ) := by
    rw [hω_shift]
    simp only [R_P, couetteFourierDensity_apply, inv_neg, neg_neg]
  refine ⟨hρ_eq, ?_, ?_⟩
  · rw [masterTemperatureCurve_apply, ← hρ_eq]
    simp only [τ_P, couetteFourierDensity_apply, inv_inv]
  · rw [hω]
    simp only [W_Pξ]
    ring

/-- Direct instantiation of the general kinetic master-curve scaling theorem
`density_temperature_kinetic_scaling` on the explicit compressible Couette-Fourier flow. -/
theorem couetteFourierModel_apply_kineticScaling :
    ∃ ξ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      couetteFourierDensity x = (fun u ↦ -u⁻¹) (kineticField couetteFourierVel 0 1 x + ξ) ∧
      couetteFourierTemp x =
        masterTemperatureCurve (fun r ↦ r⁻¹) (fun u ↦ -u⁻¹)
          (kineticField couetteFourierVel 0 1 x + ξ) :=
  density_temperature_kinetic_scaling
    (R_P := fun u ↦ -u⁻¹)
    (convex_Icc (0 : ℝ) 1)
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    couetteFourierModel_integratedNSF
    one_ne_zero
    (fun _ _ ↦ by simp only [couetteFourierDensity_apply, inv_inv])
    (fun _ hx ↦ differentiableAt_couetteFourierDensity hx)
    couetteFourierModel_isIsobaricTemperature
    couetteFourierModel_isIsobaricDensityPrimitive
    (fun _ hx ↦ couetteFourierDensity_pos hx)
    (fun _ _ ↦ by simp only [inv_neg, neg_neg, inv_inv])

/-! ### Appendix Geometric and Molecular-Dynamics Relations -/

/-- Total `d`-dimensional ball volume identity for `N` hard spheres/disks of diameter
`ℓ = hardParticleDiameter d φ L_perp N` (radius `ℓ / 2`):
`N * (π ^ (d / 2) / Γ(d / 2 + 1)) * (ℓ / 2) ^ d = φ * L_perp ^ (d - 1)`. -/
theorem hardParticleDiameter_volumeFraction
    {d φ L_perp N : ℝ} (hd : 0 < d) (hφ : 0 < φ) (hL_perp : 0 < L_perp) (hN : 0 < N) :
    N * (Real.pi ^ (d / 2) / Real.Gamma (d / 2 + 1)) *
      (hardParticleDiameter d φ L_perp N / 2) ^ d = φ * L_perp ^ (d - 1) := by
  set A : ℝ := (φ * L_perp ^ (d - 1) * Real.Gamma (d / 2 + 1)) / (N * Real.pi ^ (d / 2))
  have hL_pow_pos : 0 < L_perp ^ (d - 1) := Real.rpow_pos_of_pos hL_perp (d - 1)
  have hGamma_pos : 0 < Real.Gamma (d / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpi_pow_pos : 0 < Real.pi ^ (d / 2) := Real.rpow_pos_of_pos Real.pi_pos (d / 2)
  have hA_pos : 0 < A :=
    div_pos (mul_pos (mul_pos hφ hL_pow_pos) hGamma_pos) (mul_pos hN hpi_pow_pos)
  have hdiam_half : hardParticleDiameter d φ L_perp N / 2 = A ^ (1 / d) := by
    rw [hardParticleDiameter_def]
    ring
  have hpow_d : (A ^ (1 / d)) ^ d = A := by
    rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  rw [hdiam_half, hpow_d]
  dsimp only [A]
  have hN_ne : N ≠ 0 := hN.ne'
  have hpi_ne : Real.pi ^ (d / 2) ≠ 0 := hpi_pow_pos.ne'
  have hGamma_ne : Real.Gamma (d / 2 + 1) ≠ 0 := hGamma_pos.ne'
  field_simp [hN_ne, hpi_ne, hGamma_ne]

/-- Radial derivative of the 6-12 Lennard-Jones potential `V'_LJ(r)` for `r ≠ 0`. -/
lemma lennardJonesPotential_hasDerivAt
    {ε ℓ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lennardJonesPotential ε ℓ) (lennardJonesDeriv ε ℓ r) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ ℓ * x⁻¹) (ℓ * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul ℓ
  have h12 :
      HasDerivAt (fun x : ℝ ↦ (ℓ * x⁻¹) ^ 12)
        (12 * (ℓ * r⁻¹) ^ (12 - 1) * (ℓ * (-(r ^ 2)⁻¹))) r :=
    hinv.pow 12
  have h6 :
      HasDerivAt (fun x : ℝ ↦ (ℓ * x⁻¹) ^ 6)
        (6 * (ℓ * r⁻¹) ^ (6 - 1) * (ℓ * (-(r ^ 2)⁻¹))) r :=
    hinv.pow 6
  have hsub :
      HasDerivAt (fun x : ℝ ↦ 4 * ε * ((ℓ / x) ^ 12 - (ℓ / x) ^ 6))
        (4 * ε *
          (12 * (ℓ * r⁻¹) ^ (12 - 1) * (ℓ * (-(r ^ 2)⁻¹)) -
            6 * (ℓ * r⁻¹) ^ (6 - 1) * (ℓ * (-(r ^ 2)⁻¹)))) r := by
    simpa only [div_eq_mul_inv] using (h12.fun_sub h6).const_mul (4 * ε)
  have hfun :
      (fun x : ℝ ↦ 4 * ε * ((ℓ / x) ^ 12 - (ℓ / x) ^ 6)) = lennardJonesPotential ε ℓ := by
    ext x
    rw [lennardJonesPotential_def]
  rw [hfun] at hsub
  convert hsub using 1
  rw [lennardJonesDeriv_def]
  norm_num only [Nat.reduceSub]
  field_simp [hr]
  ring

/-- Differentiability with zero force (`HasDerivAt ... 0 ℓ_c`) of the truncated and linearly
shifted 6-12 Lennard-Jones potential at the cutoff distance `r = ℓ_c > 0`. -/
theorem truncatedShiftedLJ_hasDerivAt_cutoff
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    HasDerivAt (truncatedShiftedLJ ε ℓ ℓ_c) 0 ℓ_c := by
  let f_in : ℝ → ℝ := fun r ↦
    lennardJonesPotential ε ℓ r - lennardJonesPotential ε ℓ ℓ_c -
      (r - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c
  have hf_zero : f_in ℓ_c = 0 := by
    simp only [f_in, sub_self, zero_mul]
  have hf_deriv : HasDerivAt f_in 0 ℓ_c := by
    have h1 := lennardJonesPotential_hasDerivAt (ε := ε) (ℓ := ℓ) hℓ_c.ne'
    have h2 : HasDerivAt (fun _ : ℝ ↦ lennardJonesPotential ε ℓ ℓ_c) 0 ℓ_c :=
      hasDerivAt_const ℓ_c (lennardJonesPotential ε ℓ ℓ_c)
    have h3 :
        HasDerivAt (fun r : ℝ ↦ (r - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c)
          ((1 - 0) * lennardJonesDeriv ε ℓ ℓ_c) ℓ_c :=
      ((hasDerivAt_id ℓ_c).sub (hasDerivAt_const ℓ_c ℓ_c)).mul_const
        (lennardJonesDeriv ε ℓ ℓ_c)
    convert (h1.sub h2).sub h3 using 1
    ring
  have hf_lo : f_in =o[nhds ℓ_c] (fun r : ℝ ↦ r - ℓ_c) := by
    simpa only [hf_zero, sub_zero, smul_zero] using hf_deriv.isLittleO
  have hbound :
      ∀ r : ℝ, ‖truncatedShiftedLJ ε ℓ ℓ_c r‖ ≤ 1 * ‖f_in r‖ := by
    intro r
    rw [one_mul, truncatedShiftedLJ_def]
    split_ifs with hlt
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have htrunc_lo : truncatedShiftedLJ ε ℓ ℓ_c =o[nhds ℓ_c] (fun r : ℝ ↦ r - ℓ_c) :=
    (Asymptotics.isBigO_of_le' (nhds ℓ_c) hbound).trans_isLittleO hf_lo
  have htrunc_zero : truncatedShiftedLJ ε ℓ ℓ_c ℓ_c = 0 := by
    simp only [truncatedShiftedLJ_def, lt_irrefl, ↓reduceIte]
  rw [hasDerivAt_iff_isLittleO]
  simpa only [htrunc_zero, sub_zero, smul_zero] using htrunc_lo

/-- Continuity of the truncated and linearly shifted 6-12 Lennard-Jones potential at the cutoff
distance `r = ℓ_c > 0`. -/
theorem truncatedShiftedLJ_continuousAt_cutoff
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    ContinuousAt (truncatedShiftedLJ ε ℓ ℓ_c) ℓ_c :=
  (truncatedShiftedLJ_hasDerivAt_cutoff hℓ_c).continuousAt

/-- Radial differentiability of `truncatedShiftedLJ ε ℓ ℓ_c` everywhere on `(0, ∞)` with
derivative `truncatedShiftedLJDeriv ε ℓ ℓ_c` (matching the shifted force `-V'_LJ(r) + V'_LJ(ℓ_c)`
for `r < ℓ_c` and `0` for `ℓ_c ≤ r`). -/
theorem truncatedShiftedLJ_hasDerivAt
    {ε ℓ ℓ_c r : ℝ} (hℓ_c : 0 < ℓ_c) (hr : 0 < r) :
    HasDerivAt (truncatedShiftedLJ ε ℓ ℓ_c) (truncatedShiftedLJDeriv ε ℓ ℓ_c r) r := by
  rcases lt_trichotomy r ℓ_c with hlt | heq | hgt
  · have h1 := lennardJonesPotential_hasDerivAt (ε := ε) (ℓ := ℓ) hr.ne'
    have h2 : HasDerivAt (fun _ : ℝ ↦ lennardJonesPotential ε ℓ ℓ_c) 0 r :=
      hasDerivAt_const r (lennardJonesPotential ε ℓ ℓ_c)
    have h3 :
        HasDerivAt (fun y : ℝ ↦ (y - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c)
          ((1 - 0) * lennardJonesDeriv ε ℓ ℓ_c) r :=
      ((hasDerivAt_id r).sub (hasDerivAt_const r ℓ_c)).mul_const (lennardJonesDeriv ε ℓ ℓ_c)
    have hf :
        HasDerivAt
          (fun y : ℝ ↦
            lennardJonesPotential ε ℓ y - lennardJonesPotential ε ℓ ℓ_c -
              (y - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c)
          (truncatedShiftedLJDeriv ε ℓ ℓ_c r) r := by
      rw [truncatedShiftedLJDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
      convert (h1.sub h2).sub h3 using 1
      ring
    have hev :
        truncatedShiftedLJ ε ℓ ℓ_c =ᶠ[nhds r]
          fun y : ℝ ↦
            lennardJonesPotential ε ℓ y - lennardJonesPotential ε ℓ ℓ_c -
              (y - ℓ_c) * lennardJonesDeriv ε ℓ ℓ_c := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy' : y < ℓ_c := hy
      rw [truncatedShiftedLJ_def, ite_eq_left_iff.mpr (fun h ↦ (h hy').elim)]
    exact hf.congr_of_eventuallyEq hev
  · rw [heq, truncatedShiftedLJDeriv_def, ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl ℓ_c h).elim)]
    exact truncatedShiftedLJ_hasDerivAt_cutoff hℓ_c
  · have hev : truncatedShiftedLJ ε ℓ ℓ_c =ᶠ[nhds r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      have hy' : ℓ_c < y := hy
      rw [truncatedShiftedLJ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy'.le))]
    rw [truncatedShiftedLJDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

/-- Explicit formula for `deriv (truncatedShiftedLJ ε ℓ ℓ_c)` on `(0, ∞)`. -/
theorem truncatedShiftedLJ_deriv_eq
    {ε ℓ ℓ_c r : ℝ} (hℓ_c : 0 < ℓ_c) (hr : 0 < r) :
    deriv (truncatedShiftedLJ ε ℓ ℓ_c) r = truncatedShiftedLJDeriv ε ℓ ℓ_c r :=
  (truncatedShiftedLJ_hasDerivAt hℓ_c hr).deriv

/-- Continuity of `V'_LJ(r)` away from `r = 0`. -/
private lemma lennardJonesDeriv_continuousAt {ε ℓ r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (lennardJonesDeriv ε ℓ) r := by
  have hpow13 : ContinuousAt (fun y : ℝ ↦ -12 * ℓ ^ 12 / y ^ 13) r :=
    continuousAt_const.div ((continuous_pow 13).continuousAt) (pow_ne_zero 13 hr)
  have hpow7 : ContinuousAt (fun y : ℝ ↦ 6 * ℓ ^ 6 / y ^ 7) r :=
    continuousAt_const.div ((continuous_pow 7).continuousAt) (pow_ne_zero 7 hr)
  have hfun :
      (fun y : ℝ ↦ 4 * ε * (-12 * ℓ ^ 12 / y ^ 13 + 6 * ℓ ^ 6 / y ^ 7)) =
        lennardJonesDeriv ε ℓ := by
    ext y
    rw [lennardJonesDeriv_def]
  rw [← hfun]
  exact continuousAt_const.mul (hpow13.add hpow7)

/-- Continuity of the radial derivative `truncatedShiftedLJDeriv ε ℓ ℓ_c` at every `r > 0`,
including at the cutoff `r = ℓ_c`. -/
theorem truncatedShiftedLJDeriv_continuousAt
    {ε ℓ ℓ_c r : ℝ} (hℓ_c : 0 < ℓ_c) (hr : 0 < r) :
    ContinuousAt (truncatedShiftedLJDeriv ε ℓ ℓ_c) r := by
  rcases lt_trichotomy r ℓ_c with hlt | heq | hgt
  · have hev :
        truncatedShiftedLJDeriv ε ℓ ℓ_c =ᶠ[nhds r]
          fun y : ℝ ↦ lennardJonesDeriv ε ℓ y - lennardJonesDeriv ε ℓ ℓ_c := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy' : y < ℓ_c := hy
      rw [truncatedShiftedLJDeriv_def, ite_eq_left_iff.mpr (fun h ↦ (h hy').elim)]
    have hcont :
        ContinuousAt (fun y : ℝ ↦ lennardJonesDeriv ε ℓ y - lennardJonesDeriv ε ℓ ℓ_c) r :=
      (lennardJonesDeriv_continuousAt hr.ne').sub continuousAt_const
    exact hcont.congr_of_eventuallyEq hev
  · rw [heq]
    let g : ℝ → ℝ := fun y ↦ lennardJonesDeriv ε ℓ y - lennardJonesDeriv ε ℓ ℓ_c
    have hg_cont : ContinuousAt g ℓ_c :=
      (lennardJonesDeriv_continuousAt hℓ_c.ne').sub continuousAt_const
    have hg_zero : g ℓ_c = 0 := sub_self _
    have hg_tend : Filter.Tendsto (fun y ↦ ‖g y‖) (nhds ℓ_c) (nhds 0) := by
      simpa [hg_zero] using hg_cont.norm.tendsto
    have hnorm :
        Filter.Tendsto (fun y ↦ ‖truncatedShiftedLJDeriv ε ℓ ℓ_c y‖) (nhds ℓ_c) (nhds 0) := by
      refine Filter.Tendsto.squeeze tendsto_const_nhds hg_tend ?_ ?_
      · intro y
        exact norm_nonneg _
      · intro y
        dsimp only
        rw [truncatedShiftedLJDeriv_def]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _
    have h0 : truncatedShiftedLJDeriv ε ℓ ℓ_c ℓ_c = 0 := by
      simp [truncatedShiftedLJDeriv_def]
    rw [ContinuousAt, h0]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have hev : truncatedShiftedLJDeriv ε ℓ ℓ_c =ᶠ[nhds r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      have hy' : ℓ_c < y := hy
      rw [truncatedShiftedLJDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy'.le))]
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) r).congr_of_eventuallyEq hev

/-- Continuity of the radial derivative (force) of `truncatedShiftedLJ` at the cutoff
`r = ℓ_c > 0`. -/
theorem truncatedShiftedLJDeriv_continuousAt_cutoff
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    ContinuousAt (truncatedShiftedLJDeriv ε ℓ ℓ_c) ℓ_c :=
  truncatedShiftedLJDeriv_continuousAt hℓ_c hℓ_c

/-- Continuity of `deriv (truncatedShiftedLJ ε ℓ ℓ_c)` at the cutoff `r = ℓ_c > 0`. -/
theorem truncatedShiftedLJ_continuousAt_deriv_cutoff
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    ContinuousAt (deriv (truncatedShiftedLJ ε ℓ ℓ_c)) ℓ_c := by
  have hev :
      deriv (truncatedShiftedLJ ε ℓ ℓ_c) =ᶠ[nhds ℓ_c] truncatedShiftedLJDeriv ε ℓ ℓ_c := by
    filter_upwards [isOpen_Ioi.mem_nhds hℓ_c] with y hy
    exact truncatedShiftedLJ_deriv_eq hℓ_c hy
  exact (truncatedShiftedLJDeriv_continuousAt_cutoff hℓ_c).congr_of_eventuallyEq hev

/-- Continuity of the radial derivative `truncatedShiftedLJDeriv ε ℓ ℓ_c` on `(0, ∞)`. -/
theorem truncatedShiftedLJDeriv_continuousOn
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    ContinuousOn (truncatedShiftedLJDeriv ε ℓ ℓ_c) (Set.Ioi 0) :=
  fun _ hr ↦ (truncatedShiftedLJDeriv_continuousAt hℓ_c hr).continuousWithinAt

/-- Continuity of the truncated and linearly shifted 6-12 Lennard-Jones potential on `(0, ∞)`. -/
theorem truncatedShiftedLJ_continuousOn
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    ContinuousOn (truncatedShiftedLJ ε ℓ ℓ_c) (Set.Ioi 0) :=
  fun _ hr ↦ (truncatedShiftedLJ_hasDerivAt hℓ_c hr).continuousAt.continuousWithinAt

/-- Full `C^1` regularity (`ContDiffOn ℝ 1`) of the truncated and linearly shifted 6-12
Lennard-Jones potential on `(0, ∞)` (continuous potential and continuous force across `ℓ_c`). -/
theorem truncatedShiftedLJ_contDiffOn_one
    {ε ℓ ℓ_c : ℝ} (hℓ_c : 0 < ℓ_c) :
    ContDiffOn ℝ 1 (truncatedShiftedLJ ε ℓ ℓ_c) (Set.Ioi 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨?_, ?_⟩
  · intro r hr
    exact (truncatedShiftedLJ_hasDerivAt hℓ_c hr).differentiableAt.differentiableWithinAt
  · exact (truncatedShiftedLJDeriv_continuousOn hℓ_c).congr fun r hr ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioi hr, truncatedShiftedLJ_deriv_eq hℓ_c hr]

/-- Rescaling of the ratio `J* / σ* = (J / σ) * √(m / ε)` under `ReducedUnits`. -/
theorem reducedUnits_kineticRatio_invariant
    (u : ReducedUnits) {d J σ : ℝ} (hσ : σ ≠ 0) :
    u.heatCurrent d J / u.shearStress d σ =
      (J / σ) * Real.sqrt (u.particleMass / u.energyScale) := by
  change
    (J * u.lengthScale ^ d * Real.sqrt u.particleMass / u.energyScale ^ (3 / 2 : ℝ)) /
      (σ * u.lengthScale ^ d / u.energyScale) =
    (J / σ) * Real.sqrt (u.particleMass / u.energyScale)
  have hℓ_ne : u.lengthScale ^ d ≠ 0 := (Real.rpow_pos_of_pos u.lengthScale_pos d).ne'
  have hε_ne : u.energyScale ≠ 0 := u.energyScale_pos.ne'
  have hsqrtε_ne : Real.sqrt u.energyScale ≠ 0 :=
    (Real.sqrt_pos.mpr u.energyScale_pos).ne'
  have h32 : u.energyScale ^ (3 / 2 : ℝ) = u.energyScale * Real.sqrt u.energyScale := by
    have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add u.energyScale_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h32, Real.sqrt_div u.particleMass_pos.le]
  field_simp [hσ, hℓ_ne, hε_ne, hsqrtε_ne]

/-- Multiplicative rescaling `ω*(x) = (m / ε) * ω(x)` of the kinetic field under `ReducedUnits`. -/
theorem reducedUnits_kineticField_scaling
    (u : ReducedUnits) {d J σ : ℝ} (hσ : σ ≠ 0) (v : ℝ → ℝ) (x : ℝ) :
    kineticField (fun y ↦ u.velocity (v y)) (u.heatCurrent d J) (u.shearStress d σ) x =
      (u.particleMass / u.energyScale) * kineticField v J σ x := by
  rw [kineticField_apply, kineticField_apply, reducedUnits_kineticRatio_invariant u hσ]
  change
    (1 / 2 : ℝ) *
      (v x * Real.sqrt (u.particleMass / u.energyScale) +
        (J / σ) * Real.sqrt (u.particleMass / u.energyScale)) ^ 2 =
    (u.particleMass / u.energyScale) * ((1 / 2 : ℝ) * (v x + J / σ) ^ 2)
  have hsq :
      Real.sqrt (u.particleMass / u.energyScale) ^ 2 = u.particleMass / u.energyScale :=
    Real.sq_sqrt (div_nonneg u.particleMass_pos.le u.energyScale_pos.le)
  calc
    (1 / 2 : ℝ) *
        (v x * Real.sqrt (u.particleMass / u.energyScale) +
          (J / σ) * Real.sqrt (u.particleMass / u.energyScale)) ^ 2
      = Real.sqrt (u.particleMass / u.energyScale) ^ 2 *
          ((1 / 2 : ℝ) * (v x + J / σ) ^ 2) := by ring
    _ = (u.particleMass / u.energyScale) * ((1 / 2 : ℝ) * (v x + J / σ) ^ 2) := by
          rw [hsq]

/-- Ratio `ω*(x) / P* = (m / ℓ ^ d) * (ω(x) / P)` under `ReducedUnits` (which equals `ω(x) / P`
when `m = 1` and `ℓ = 1`). -/
theorem reducedUnits_kineticField_div_pressure
    (u : ReducedUnits) {d J σ P : ℝ} (hσ : σ ≠ 0) (hP : P ≠ 0) (v : ℝ → ℝ) (x : ℝ) :
    kineticField (fun y ↦ u.velocity (v y)) (u.heatCurrent d J) (u.shearStress d σ) x /
        u.pressure d P =
      (u.particleMass / u.lengthScale ^ d) * (kineticField v J σ x / P) := by
  rw [reducedUnits_kineticField_scaling u hσ]
  change
    ((u.particleMass / u.energyScale) * kineticField v J σ x) /
      (P * u.lengthScale ^ d / u.energyScale) =
    (u.particleMass / u.lengthScale ^ d) * (kineticField v J σ x / P)
  have hℓ_ne : u.lengthScale ^ d ≠ 0 := (Real.rpow_pos_of_pos u.lengthScale_pos d).ne'
  have hε_ne : u.energyScale ≠ 0 := u.energyScale_pos.ne'
  field_simp [hP, hℓ_ne, hε_ne]

/-- Reduced-unit rescaling of the pressure equation of state
`π*(ρ*, T*) = (ℓ ^ d / ε) * π(ρ* / ℓ ^ d, ε * T* / k_B)`. -/
@[expose] def ReducedUnits.eos
    (u : ReducedUnits) (d : ℝ) (π : ℝ → ℝ → ℝ) (r_star T_star : ℝ) : ℝ :=
  (u.lengthScale ^ d / u.energyScale) *
    π (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst)

lemma ReducedUnits.eos_def (u : ReducedUnits) (d : ℝ) (π : ℝ → ℝ → ℝ) :
    u.eos d π = fun r_star T_star ↦
      (u.lengthScale ^ d / u.energyScale) *
        π (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst) :=
  rfl

@[simp]
lemma ReducedUnits.eos_apply
    (u : ReducedUnits) (d : ℝ) (π : ℝ → ℝ → ℝ) (r_star T_star : ℝ) :
    u.eos d π r_star T_star =
      (u.lengthScale ^ d / u.energyScale) *
        π (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst) :=
  rfl

/-- Standard dimensionless Lennard-Jones reduced-unit rescaling of the shear viscosity
`η*(ρ*, T*) = (ℓ ^ (d - 1) / √(m * ε)) * η(ρ* / ℓ ^ d, ε * T* / k_B)`. -/
@[expose] def ReducedUnits.viscosity
    (u : ReducedUnits) (d : ℝ) (η : ℝ → ℝ → ℝ) (r_star T_star : ℝ) : ℝ :=
  (u.lengthScale ^ (d - 1) / Real.sqrt (u.particleMass * u.energyScale)) *
    η (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst)

lemma ReducedUnits.viscosity_def (u : ReducedUnits) (d : ℝ) (η : ℝ → ℝ → ℝ) :
    u.viscosity d η = fun r_star T_star ↦
      (u.lengthScale ^ (d - 1) / Real.sqrt (u.particleMass * u.energyScale)) *
        η (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst) :=
  rfl

@[simp]
lemma ReducedUnits.viscosity_apply
    (u : ReducedUnits) (d : ℝ) (η : ℝ → ℝ → ℝ) (r_star T_star : ℝ) :
    u.viscosity d η r_star T_star =
      (u.lengthScale ^ (d - 1) / Real.sqrt (u.particleMass * u.energyScale)) *
        η (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst) :=
  rfl

/-- Standard dimensionless Lennard-Jones reduced-unit rescaling of the thermal conductivity
`κ*(ρ*, T*) = (ℓ ^ (d - 1) * √m / (k_B * √ε)) * κ(ρ* / ℓ ^ d, ε * T* / k_B)`. -/
@[expose] def ReducedUnits.conductivity
    (u : ReducedUnits) (d : ℝ) (κ : ℝ → ℝ → ℝ) (r_star T_star : ℝ) : ℝ :=
  (u.lengthScale ^ (d - 1) * Real.sqrt u.particleMass /
      (u.boltzmannConst * Real.sqrt u.energyScale)) *
    κ (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst)

lemma ReducedUnits.conductivity_def (u : ReducedUnits) (d : ℝ) (κ : ℝ → ℝ → ℝ) :
    u.conductivity d κ = fun r_star T_star ↦
      (u.lengthScale ^ (d - 1) * Real.sqrt u.particleMass /
          (u.boltzmannConst * Real.sqrt u.energyScale)) *
        κ (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst) :=
  rfl

@[simp]
lemma ReducedUnits.conductivity_apply
    (u : ReducedUnits) (d : ℝ) (κ : ℝ → ℝ → ℝ) (r_star T_star : ℝ) :
    u.conductivity d κ r_star T_star =
      (u.lengthScale ^ (d - 1) * Real.sqrt u.particleMass /
          (u.boltzmannConst * Real.sqrt u.energyScale)) *
        κ (r_star / u.lengthScale ^ d) (u.energyScale * T_star / u.boltzmannConst) :=
  rfl

/-- Invariance of the integrated stationary uniaxial NSF system under the `ReducedUnits`
rescaling of spatial coordinate `x* = x / ℓ`, fields `ρ*(x*), v*(x*), T*(x*)`, equation of state,
transport coefficients `(η*, κ*)`, and first integrals `(P*, σ*, J*)`. -/
theorem reducedUnits_integratedNSF_invariant
    (u : ReducedUnits) {d : ℝ} {π η κ : ℝ → ℝ → ℝ} {I : Set ℝ} {ρ v T : ℝ → ℝ}
    {P σ J : ℝ}
    (hInt : IntegratedNSFSystem π η κ I ρ v T P σ J) :
    IntegratedNSFSystem
      (u.eos d π) (u.viscosity d η) (u.conductivity d κ) (u.position '' I)
      (fun x_star ↦ u.density d (ρ (u.lengthScale * x_star)))
      (fun x_star ↦ u.velocity (v (u.lengthScale * x_star)))
      (fun x_star ↦ u.temperature (T (u.lengthScale * x_star)))
      (u.pressure d P) (u.shearStress d σ) (u.heatCurrent d J) := by
  have hℓ_pos : 0 < u.lengthScale := u.lengthScale_pos
  have hℓ_ne1 : u.lengthScale ≠ 0 := hℓ_pos.ne'
  have hℓ_pow_eq : u.lengthScale ^ (d - 1) * u.lengthScale = u.lengthScale ^ d := by
    calc
      u.lengthScale ^ (d - 1) * u.lengthScale
        = u.lengthScale ^ (d - 1) * u.lengthScale ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u.lengthScale ^ ((d - 1) + 1) := (Real.rpow_add hℓ_pos (d - 1) 1).symm
      _ = u.lengthScale ^ d := by ring_nf
  have hℓ_ne : u.lengthScale ^ d ≠ 0 := (Real.rpow_pos_of_pos hℓ_pos d).ne'
  have hε_ne : u.energyScale ≠ 0 := u.energyScale_pos.ne'
  have hk_ne : u.boltzmannConst ≠ 0 := u.boltzmannConst_pos.ne'
  have hm_ne : Real.sqrt u.particleMass ≠ 0 :=
    (Real.sqrt_pos.mpr u.particleMass_pos).ne'
  have hsqrtε_ne : Real.sqrt u.energyScale ≠ 0 :=
    (Real.sqrt_pos.mpr u.energyScale_pos).ne'
  have hρ_inv : ∀ x, u.density d (ρ x) / u.lengthScale ^ d = ρ x := by
    intro x
    change (ρ x * u.lengthScale ^ d) / u.lengthScale ^ d = ρ x
    exact mul_div_cancel_right₀ (ρ x) hℓ_ne
  have hT_inv : ∀ x, u.energyScale * u.temperature (T x) / u.boltzmannConst = T x := by
    intro x
    change u.energyScale * (u.boltzmannConst * T x / u.energyScale) / u.boltzmannConst = T x
    field_simp [hε_ne, hk_ne]
  have hmem : ∀ {x_star}, x_star ∈ u.position '' I → u.lengthScale * x_star ∈ I := by
    rintro x_star ⟨x, hx, rfl⟩
    change u.lengthScale * (x / u.lengthScale) ∈ I
    rwa [mul_div_cancel₀ x hℓ_ne1]
  refine
    { pressure_eq := fun x_star hx_star ↦ ?_
      shear_stress_eq := fun x_star hx_star ↦ ?_
      heat_flux_eq := fun x_star hx_star ↦ ?_ }
  · simp only [ReducedUnits.eos_apply, hρ_inv, hT_inv]
    rw [hInt.pressure_eq (u.lengthScale * x_star) (hmem hx_star)]
    change (u.lengthScale ^ d / u.energyScale) * P = P * u.lengthScale ^ d / u.energyScale
    ring
  · obtain ⟨dv, hdv, hσ_eq⟩ := hInt.shear_stress_eq (u.lengthScale * x_star) (hmem hx_star)
    refine ⟨dv * u.lengthScale * Real.sqrt (u.particleMass / u.energyScale), ?_, ?_⟩
    · have hlin : HasDerivAt (fun y : ℝ ↦ u.lengthScale * y) u.lengthScale x_star := by
        simpa using (hasDerivAt_id x_star).const_mul u.lengthScale
      have hv_fun :
          (fun y ↦ u.velocity (v (u.lengthScale * y))) =
            fun y ↦ v (u.lengthScale * y) * Real.sqrt (u.particleMass / u.energyScale) :=
        rfl
      rw [hv_fun]
      exact (hdv.comp x_star hlin).mul_const (Real.sqrt (u.particleMass / u.energyScale))
    · simp only [ReducedUnits.viscosity_apply, hρ_inv, hT_inv]
      rw [Real.sqrt_mul u.particleMass_pos.le, Real.sqrt_div u.particleMass_pos.le]
      have hcalc :
          (u.lengthScale ^ (d - 1) / (Real.sqrt u.particleMass * Real.sqrt u.energyScale)) *
              η (ρ (u.lengthScale * x_star)) (T (u.lengthScale * x_star)) *
              (dv * u.lengthScale * (Real.sqrt u.particleMass / Real.sqrt u.energyScale)) =
            (η (ρ (u.lengthScale * x_star)) (T (u.lengthScale * x_star)) * dv) *
              ((u.lengthScale ^ (d - 1) * u.lengthScale) /
                (Real.sqrt u.energyScale * Real.sqrt u.energyScale)) := by
        field_simp [hm_ne, hsqrtε_ne]
      rw [hcalc, hℓ_pow_eq, Real.mul_self_sqrt u.energyScale_pos.le, hσ_eq]
      change σ * (u.lengthScale ^ d / u.energyScale) = σ * u.lengthScale ^ d / u.energyScale
      ring
  · obtain ⟨dT, hdT, hJ_eq⟩ := hInt.heat_flux_eq (u.lengthScale * x_star) (hmem hx_star)
    refine ⟨(u.boltzmannConst / u.energyScale) * (dT * u.lengthScale), ?_, ?_⟩
    · have hlin : HasDerivAt (fun y : ℝ ↦ u.lengthScale * y) u.lengthScale x_star := by
        simpa using (hasDerivAt_id x_star).const_mul u.lengthScale
      have hT_fun :
          (fun y ↦ u.temperature (T (u.lengthScale * y))) =
            fun y ↦ (u.boltzmannConst / u.energyScale) * T (u.lengthScale * y) := by
        ext y
        change u.boltzmannConst * T (u.lengthScale * y) / u.energyScale =
          (u.boltzmannConst / u.energyScale) * T (u.lengthScale * y)
        ring
      rw [hT_fun]
      exact (hdT.comp x_star hlin).const_mul (u.boltzmannConst / u.energyScale)
    · simp only [ReducedUnits.conductivity_apply, hρ_inv, hT_inv]
      have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
      have h32 : u.energyScale ^ (3 / 2 : ℝ) = u.energyScale * Real.sqrt u.energyScale := by
        rw [hsplit, Real.rpow_add u.energyScale_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hcalc :
          -((u.lengthScale ^ (d - 1) * Real.sqrt u.particleMass /
                (u.boltzmannConst * Real.sqrt u.energyScale)) *
              κ (ρ (u.lengthScale * x_star)) (T (u.lengthScale * x_star)) *
              ((u.boltzmannConst / u.energyScale) * (dT * u.lengthScale))) =
            (-(κ (ρ (u.lengthScale * x_star)) (T (u.lengthScale * x_star)) * dT)) *
              ((u.lengthScale ^ (d - 1) * u.lengthScale) * Real.sqrt u.particleMass /
                (u.energyScale * Real.sqrt u.energyScale)) := by
        field_simp [hk_ne, hε_ne, hsqrtε_ne]
      rw [hcalc, hℓ_pow_eq, hJ_eq]
      change
        (J + σ * v (u.lengthScale * x_star)) *
            (u.lengthScale ^ d * Real.sqrt u.particleMass /
              (u.energyScale * Real.sqrt u.energyScale)) =
          J * u.lengthScale ^ d * Real.sqrt u.particleMass / u.energyScale ^ (3 / 2 : ℝ) +
            (σ * u.lengthScale ^ d / u.energyScale) *
              (v (u.lengthScale * x_star) * Real.sqrt (u.particleMass / u.energyScale))
      rw [h32, Real.sqrt_div u.particleMass_pos.le]
      field_simp [hε_ne, hsqrtε_ne]

/-- Counterexample showing that replacing `v* = v * √(m / ε)` by the source paper's printed
formula `v * √(ε / m)` (`NSF-scaling-submitted-arXiv.tex`, line 204) breaks the reduced-unit
invariance of the integrated stationary NSF system. -/
theorem reducedUnits_printedVelocity_not_invariant :
    ∃ (u : ReducedUnits) (d : ℝ) (π η κ : ℝ → ℝ → ℝ) (I : Set ℝ) (ρ v T : ℝ → ℝ)
      (P σ J : ℝ),
      IntegratedNSFSystem π η κ I ρ v T P σ J ∧
      ¬ IntegratedNSFSystem
        (u.eos d π) (u.viscosity d η) (u.conductivity d κ) (u.position '' I)
        (fun x_star ↦ u.density d (ρ (u.lengthScale * x_star)))
        (fun x_star ↦ v (u.lengthScale * x_star) * Real.sqrt (u.energyScale / u.particleMass))
        (fun x_star ↦ u.temperature (T (u.lengthScale * x_star)))
        (u.pressure d P) (u.shearStress d σ) (u.heatCurrent d J) := by
  let u : ReducedUnits :=
    { lengthScale := 1
      energyScale := 4
      particleMass := 1
      boltzmannConst := 1
      lengthScale_pos := by norm_num
      energyScale_pos := by norm_num
      particleMass_pos := by norm_num
      boltzmannConst_pos := by norm_num }
  let π : ℝ → ℝ → ℝ := fun r T ↦ r * T
  let η : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let κ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let v : ℝ → ℝ := fun x ↦ -2 + x
  let T : ℝ → ℝ := fun x ↦ 2 - (1 / 2 : ℝ) * x ^ 2
  let ρ : ℝ → ℝ := fun x ↦ (T x)⁻¹
  refine ⟨u, 3, π, η, κ, I, ρ, v, T, 1, 1, 2, ?_, ?_⟩
  · refine
      { pressure_eq := fun x hx ↦ ?_
        shear_stress_eq := fun x _ ↦ ?_
        heat_flux_eq := fun x _ ↦ ?_ }
    · have hT_pos : 0 < T x := by
        rcases hx with ⟨hx0, hx1⟩
        have hsq : x ^ 2 ≤ 1 := by nlinarith
        dsimp only [T]
        linarith
      dsimp only [π, ρ]
      exact inv_mul_cancel₀ hT_pos.ne'
    · refine ⟨1, ?_, by simp [η]⟩
      simpa using (hasDerivAt_id x).const_add (-2 : ℝ)
    · refine ⟨-x, ?_, ?_⟩
      · have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
        have hhalf : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * (2 * x ^ 1)) x :=
          hsq.const_mul (1 / 2 : ℝ)
        convert (hasDerivAt_const x (2 : ℝ)).sub hhalf using 1
        ring
      · dsimp only [κ, v]
        ring
  · intro hbad
    have h0_mem : (0 : ℝ) ∈ u.position '' I := by
      refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
      simp only [ReducedUnits.position_apply, zero_div]
    obtain ⟨dT, hdT, hflux⟩ := hbad.heat_flux_eq 0 h0_mem
    have hT_deriv :
        HasDerivAt (fun x_star : ℝ ↦ u.temperature (T (u.lengthScale * x_star))) 0 0 := by
      have hT_fun :
          (fun x_star : ℝ ↦ u.temperature (T (u.lengthScale * x_star))) =
            fun x_star : ℝ ↦ (1 / 4 : ℝ) * (2 - (1 / 2 : ℝ) * x_star ^ 2) := by
        ext x_star
        simp only [ReducedUnits.temperature_apply, T, u]
        ring
      rw [hT_fun]
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
      have hsub :
          HasDerivAt (fun y : ℝ ↦ 2 - (1 / 2 : ℝ) * y ^ 2)
            (0 - (1 / 2 : ℝ) * (2 * 0 ^ 1)) 0 :=
        (hasDerivAt_const 0 (2 : ℝ)).sub (hsq.const_mul (1 / 2 : ℝ))
      convert hsub.const_mul (1 / 4 : ℝ) using 1
      ring
    have hdT_zero : dT = 0 := hdT.unique hT_deriv
    rw [hdT_zero, mul_zero, neg_zero] at hflux
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h432 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp only [ReducedUnits.heatCurrent_apply, ReducedUnits.shearStress_apply, u, v,
      Real.one_rpow, div_one, hsqrt4, h432] at hflux
    norm_num at hflux

end

end

end Papers.arxiv_2512_13205
