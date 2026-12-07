module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.RadialNavierStokes
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# 3D Shadow Wave Fields, Weak Residuals, Spherical Integrals, and Hydrostatic Core

Formalization of the 3D spherically symmetric shadow wave ansatz, spacetime weak residuals,
core blowup and dominance relations, Remark 2.1 core-mass identities, 3D spherical and ball
integrals, and hydrostatic core pressure-gravity cancellation from Section 2 of Nedeljkov and
Ružičić (`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 207–445).

## Main declarations

- `Papers.arxiv_2508_12492.spacetimeDomain`, `Papers.arxiv_2508_12492.sdwRho`,
  `Papers.arxiv_2508_12492.sdwU`, `Papers.arxiv_2508_12492.viscousCoreStress`,
  `Papers.arxiv_2508_12492.viscousRadialStress`, `Papers.arxiv_2508_12492.sdwViscStressEntry`,
  `Papers.arxiv_2508_12492.sdwTotalStressEntry`,
  `Papers.arxiv_2508_12492.coreHydrostaticPressure`, `Papers.arxiv_2508_12492.coreGravity`
- `Papers.arxiv_2508_12492.weakMassResidual`, `Papers.arxiv_2508_12492.weakMomentumResidual`,
  `Papers.arxiv_2508_12492.sdwCanonicalMomResidual`, `Papers.arxiv_2508_12492.IsApproxWeakSol`,
  `Papers.arxiv_2508_12492.IsLocallyUniformlyBigO`,
  `Papers.arxiv_2508_12492.IsRadialMassSol`, `Papers.arxiv_2508_12492.IsRadialMomentumSol`,
  `Papers.arxiv_2508_12492.isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn`
- `Papers.arxiv_2508_12492.tendsto_coreRho_atTop`,
  `Papers.arxiv_2508_12492.tendsto_outer_div_coreRho_zero`,
  `Papers.arxiv_2508_12492.alpha_deriv_neg_of_inflow`,
  `Papers.arxiv_2508_12492.coreMass_const_of_alpha_ode`,
  `Papers.arxiv_2508_12492.coreMass_inv_cube_eq`
- `Papers.arxiv_2508_12492.volume_toSphere_fin_three`,
  `Papers.arxiv_2508_12492.integral_toSphere_coord_eq_zero`,
  `Papers.arxiv_2508_12492.integral_toSphere_coord_mul_eq_zero`,
  `Papers.arxiv_2508_12492.integral_toSphere_sq_eq`,
  `Papers.arxiv_2508_12492.integral_ball_radialUnitDir_eq_zero`,
  `Papers.arxiv_2508_12492.integral_ball_coreViscStress_dot_sdw`,
  `Papers.arxiv_2508_12492.coreMass_eq`,
  `Papers.arxiv_2508_12492.hydrostaticCoreCancellation`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- `\label{sdw}`, `\label{assum1}`: `sdwRho`, `sdwU`, `tendsto_coreRho_atTop`,
  `tendsto_outer_div_coreRho_zero`.
- Weak residuals (`I`, `J_i`) and hydrostatic core equilibrium (`∇p = ρ f`):
  `weakMassResidual`, `weakMomentumResidual`, `sdwCanonicalMomResidual`, `IsApproxWeakSol`,
  `coreHydrostaticPressure`, `coreGravity`, `coreGravity_eq_radialGravityForce`,
  `hydrostaticCoreCancellation`.
- Remark 2.1 (core mass and inflow monotonicity): `alpha_deriv_neg_of_inflow`,
  `coreMass_const_of_alpha_ode`, `coreMass_inv_cube_eq`, `coreMass_eq`.
- Core viscous stress volume integral: `integral_ball_coreViscStress_dot`,
  `integral_ball_coreViscStress_dot_sdw`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2508_12492

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Asymptotics
open scoped Real ENNReal Distributions

/-! ### 1. 3D Shadow Wave Fields and Weak Residuals -/

section Definitions

/-- The open upper half spacetime `ℝ³ × (0, ∞)` for weak test functions. -/
def spacetimeDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

theorem spacetimeDomain_def :
    (spacetimeDomain : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) = {p | 0 < p.2} := rfl

@[simp, grind =]
theorem mem_spacetimeDomain_iff (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    p ∈ spacetimeDomain ↔ 0 < p.2 := Iff.rfl

/-- 3D shadow wave density `ρ(x, t)` combining core `ρ_ε(t)` on `‖x‖ < ε t` and outer
`ρ₁(‖x‖, t)` on `‖x‖ ≥ ε t`. -/
def sdwRho (ρEps : ℝ → ℝ) (ρ1 : ℝ → ℝ → ℝ) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  if ‖x‖ < eps * t then ρEps t else ρ1 ‖x‖ t

theorem sdwRho_def (ρEps : ℝ → ℝ) (ρ1 : ℝ → ℝ → ℝ) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sdwRho ρEps ρ1 eps x t = if ‖x‖ < eps * t then ρEps t else ρ1 ‖x‖ t := rfl

/-- 3D shadow wave velocity `u(x, t)` combining core `u_ε(t) ω(x)` and outer `u₁(‖x‖, t) ω(x)`. -/
def sdwU (uEps : ℝ → ℝ) (u1 : ℝ → ℝ → ℝ) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (if ‖x‖ < eps * t then uEps t else u1 ‖x‖ t) • CompressibleEuler.radialUnitDir x

theorem sdwU_def (uEps : ℝ → ℝ) (u1 : ℝ → ℝ → ℝ) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sdwU uEps u1 eps x t =
      (if ‖x‖ < eps * t then uEps t else u1 ‖x‖ t) • CompressibleEuler.radialUnitDir x := rfl

/-- `(i, j)`-entry of the core viscous stress tensor for radial speed `u₀` independent of `r`. -/
def viscousCoreStress (cVisc t ρ₀ u₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  cVisc * t * ρ₀ * (u₀ / ‖x‖) *
    ((if i = j then 1 else 0) -
      (CompressibleEuler.radialUnitDir x).ofLp i * (CompressibleEuler.radialUnitDir x).ofLp j)

theorem viscousCoreStress_def (cVisc t ρ₀ u₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    viscousCoreStress cVisc t ρ₀ u₀ x i j =
      cVisc * t * ρ₀ * (u₀ / ‖x‖) *
        ((if i = j then 1 else 0) -
          (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j) := rfl

/-- `(i, j)`-entry of the radial viscous stress tensor with radial velocity `u₀` and derivative
`ur₀`. -/
def viscousRadialStress (cVisc t ρ₀ u₀ ur₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  cVisc * t * ρ₀ *
    (ur₀ * (CompressibleEuler.radialUnitDir x).ofLp i *
        (CompressibleEuler.radialUnitDir x).ofLp j +
      (u₀ / ‖x‖) *
        ((if i = j then 1 else 0) -
          (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j))

theorem viscousRadialStress_def (cVisc t ρ₀ u₀ ur₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    viscousRadialStress cVisc t ρ₀ u₀ ur₀ x i j =
      cVisc * t * ρ₀ *
        (ur₀ * (CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp j +
          (u₀ / ‖x‖) *
            ((if i = j then 1 else 0) -
              (CompressibleEuler.radialUnitDir x).ofLp i *
                (CompressibleEuler.radialUnitDir x).ofLp j)) := rfl

/-- Exact consistency between `viscousRadialStress` and `viscousStressEntry` from Section 1. -/
theorem viscousRadialStress_eq_viscousStressEntry (cVisc t : ℝ) (ρ1 u1 u1r : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j =
      viscousStressEntry cVisc (t * ρ1 ‖x‖ t) (fun s ↦ u1 s t) x (u1r ‖x‖ t) i j := by
  rw [viscousRadialStress_def, viscousStressEntry_def]
  ring

/-- Exact consistency between `viscousCoreStress` and `viscousStressEntry` for `r`-independent
radial speed `u₀`. -/
theorem viscousCoreStress_eq_viscousStressEntry (cVisc t ρ₀ u₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    viscousCoreStress cVisc t ρ₀ u₀ x i j =
      viscousStressEntry cVisc (t * ρ₀) (fun _ ↦ u₀) x 0 i j := by
  rw [viscousCoreStress_def, viscousStressEntry_def]
  ring

/-- `(i, j)`-entry of the shadow wave viscous stress tensor `S_{ij}(x, t)`. -/
def sdwViscStressEntry (cVisc : ℝ) (ρEps uEps : ℝ → ℝ) (ρ1 u1 u1r : ℝ → ℝ → ℝ)
    (eps : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  if ‖x‖ < eps * t then viscousCoreStress cVisc t (ρEps t) (uEps t) x i j
  else viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j

theorem sdwViscStressEntry_def (cVisc : ℝ) (ρEps uEps : ℝ → ℝ) (ρ1 u1 u1r : ℝ → ℝ → ℝ)
    (eps : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    sdwViscStressEntry cVisc ρEps uEps ρ1 u1 u1r eps x t i j =
      if ‖x‖ < eps * t then viscousCoreStress cVisc t (ρEps t) (uEps t) x i j
      else viscousRadialStress cVisc t (ρ1 ‖x‖ t) (u1 ‖x‖ t) (u1r ‖x‖ t) x i j := rfl

/-- `(i, j)`-entry of the total shadow wave stress tensor `T = S - p I`. -/
def sdwTotalStressEntry (A cVisc : ℝ) (ρEps uEps : ℝ → ℝ) (pEps ρ1 u1 u1r : ℝ → ℝ → ℝ)
    (eps : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  sdwViscStressEntry cVisc ρEps uEps ρ1 u1 u1r eps x t i j -
    (if i = j then (if ‖x‖ < eps * t then pEps ‖x‖ t else A * ρ1 ‖x‖ t) else 0)

theorem sdwTotalStressEntry_def (A cVisc : ℝ) (ρEps uEps : ℝ → ℝ)
    (pEps ρ1 u1 u1r : ℝ → ℝ → ℝ) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    sdwTotalStressEntry A cVisc ρEps uEps pEps ρ1 u1 u1r eps x t i j =
      sdwViscStressEntry cVisc ρEps uEps ρ1 u1 u1r eps x t i j -
        (if i = j then (if ‖x‖ < eps * t then pEps ‖x‖ t else A * ρ1 ‖x‖ t) else 0) := rfl

/-- Hydrostatic core pressure `p_ε(r, t) = (1 / 6) ρ_ε(t)² ((ε t)² - r²)` balancing Newtonian
self-gravity inside the core ball `‖x‖ < ε t` and vanishing on `‖x‖ = ε t`. -/
def coreHydrostaticPressure (ρEps : ℝ → ℝ) (eps r t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (ρEps t) ^ 2 * ((eps * t) ^ 2 - r ^ 2)

theorem coreHydrostaticPressure_def (ρEps : ℝ → ℝ) (eps r t : ℝ) :
    coreHydrostaticPressure ρEps eps r t =
      (1 / 6 : ℝ) * (ρEps t) ^ 2 * ((eps * t) ^ 2 - r ^ 2) := rfl

/-- Newtonian self-gravitational force `f_ε(x, t) = -(1 / 3) ρ_ε(t) x` inside a homogeneous ball
of density `ρ_ε(t)`. -/
def coreGravity (ρEps : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (-(1 / 3 : ℝ) * ρEps t) • x

theorem coreGravity_def (ρEps : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    coreGravity ρEps x t = (-(1 / 3 : ℝ) * ρEps t) • x := rfl

/-- Inside the core `0 < ‖x‖ ≤ ε t`, `coreGravity` coincides with the 3D Newtonian gravitational
force `radialGravityForce` of the shadow wave radial density profile. -/
theorem coreGravity_eq_radialGravityForce (ρEps : ℝ → ℝ) (ρ1 : ℝ → ℝ → ℝ) {eps t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hcore : ‖x‖ ≤ eps * t) :
    coreGravity ρEps x t =
      radialGravityForce (fun s τ ↦ if s < eps * τ then ρEps τ else ρ1 s τ) ‖x‖ t •
        CompressibleEuler.radialUnitDir x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 ‖x‖ →
      s ^ 2 * (if s < eps * t then ρEps t else ρ1 s t) = ρEps t * s ^ 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ‖x‖)] with s hs hmem
    rw [Set.uIoc_of_le hnx_pos.le] at hmem
    have hslt : s < eps * t := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hs) hcore
    simp only [hslt, ↓reduceIte, mul_comm]
  have hint : gravityMass (fun s τ ↦ if s < eps * τ then ρEps τ else ρ1 s τ) ‖x‖ t =
      (1 / 3 : ℝ) * ρEps t * ‖x‖ ^ 3 := by
    rw [gravityMass_def, intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [coreGravity_def, radialGravityForce_def, hint, CompressibleEuler.radialUnitDir_def,
    smul_smul]
  congr 1
  field_simp [hnx]

/-- Weak mass conservation residual `I(ε, φ)` against a test function
`φ ∈ 𝓓(ℝ³ × (0, ∞), ℝ)`. -/
def weakMassResidual (ρEps uEps : ℝ → ℝ) (ρ1 u1 : ℝ → ℝ → ℝ) (eps : ℝ)
    (φ : 𝓓(spacetimeDomain, ℝ)) : ℝ :=
  -(∫ t in Set.Ioi (0 : ℝ), ∫ x : EuclideanSpace ℝ (Fin 3),
    (sdwRho ρEps ρ1 eps x t * fderiv ℝ φ (x, t) (0, 1) +
      sdwRho ρEps ρ1 eps x t * fderiv ℝ φ (x, t) (sdwU uEps u1 eps x t, 0)))

theorem weakMassResidual_def (ρEps uEps : ℝ → ℝ) (ρ1 u1 : ℝ → ℝ → ℝ) (eps : ℝ)
    (φ : 𝓓(spacetimeDomain, ℝ)) :
    weakMassResidual ρEps uEps ρ1 u1 eps φ =
      -(∫ t in Set.Ioi (0 : ℝ), ∫ x : EuclideanSpace ℝ (Fin 3),
        (sdwRho ρEps ρ1 eps x t * fderiv ℝ φ (x, t) (0, 1) +
          sdwRho ρEps ρ1 eps x t *
            fderiv ℝ φ (x, t) (sdwU uEps u1 eps x t, 0))) := rfl

/-- Weak `i`-th momentum conservation residual `J_i(ε, φ)` against a test function
`φ ∈ 𝓓(ℝ³ × (0, ∞), ℝ)`. -/
def weakMomentumResidual (cVisc A : ℝ) (ρEps uEps : ℝ → ℝ) (pEps : ℝ → ℝ → ℝ)
    (fEps : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ρ1 u1 u1r f1 : ℝ → ℝ → ℝ) (eps : ℝ) (i : Fin 3)
    (φ : 𝓓(spacetimeDomain, ℝ)) : ℝ :=
  -(∫ t in Set.Ioi (0 : ℝ), ∫ x : EuclideanSpace ℝ (Fin 3),
    (sdwRho ρEps ρ1 eps x t * (sdwU uEps u1 eps x t).ofLp i * fderiv ℝ φ (x, t) (0, 1) +
      sdwRho ρEps ρ1 eps x t * (sdwU uEps u1 eps x t).ofLp i *
        fderiv ℝ φ (x, t) (sdwU uEps u1 eps x t, 0) -
      (∑ j : Fin 3,
        sdwTotalStressEntry A cVisc ρEps uEps pEps ρ1 u1 u1r eps x t i j *
          fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) +
      sdwRho ρEps ρ1 eps x t *
        (if ‖x‖ < eps * t then (fEps x t).ofLp i
         else f1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) * φ (x, t)))

theorem weakMomentumResidual_def (cVisc A : ℝ) (ρEps uEps : ℝ → ℝ) (pEps : ℝ → ℝ → ℝ)
    (fEps : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ρ1 u1 u1r f1 : ℝ → ℝ → ℝ) (eps : ℝ) (i : Fin 3)
    (φ : 𝓓(spacetimeDomain, ℝ)) :
    weakMomentumResidual cVisc A ρEps uEps pEps fEps ρ1 u1 u1r f1 eps i φ =
      -(∫ t in Set.Ioi (0 : ℝ), ∫ x : EuclideanSpace ℝ (Fin 3),
        (sdwRho ρEps ρ1 eps x t * (sdwU uEps u1 eps x t).ofLp i * fderiv ℝ φ (x, t) (0, 1) +
          sdwRho ρEps ρ1 eps x t * (sdwU uEps u1 eps x t).ofLp i *
            fderiv ℝ φ (x, t) (sdwU uEps u1 eps x t, 0) -
          (∑ j : Fin 3,
            sdwTotalStressEntry A cVisc ρEps uEps pEps ρ1 u1 u1r eps x t i j *
              fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) +
          sdwRho ρEps ρ1 eps x t *
            (if ‖x‖ < eps * t then (fEps x t).ofLp i
             else f1 ‖x‖ t * (CompressibleEuler.radialUnitDir x).ofLp i) * φ (x, t))) := rfl

/-- Canonical shadow wave weak `i`-th momentum residual instantiated on the hydrostatic core
pressure `coreHydrostaticPressure`, core self-gravity `coreGravity`, and outer Newtonian
gravitational force `radialGravityForce ρ1`. -/
def sdwCanonicalMomResidual (cVisc A : ℝ) (ρEps uEps : ℝ → ℝ)
    (ρ1 u1 u1r : ℝ → ℝ → ℝ) (eps : ℝ) (i : Fin 3)
    (φ : 𝓓(spacetimeDomain, ℝ)) : ℝ :=
  weakMomentumResidual cVisc A ρEps uEps (coreHydrostaticPressure ρEps eps)
    (coreGravity ρEps) ρ1 u1 u1r (radialGravityForce ρ1) eps i φ

theorem sdwCanonicalMomResidual_def (cVisc A : ℝ) (ρEps uEps : ℝ → ℝ)
    (ρ1 u1 u1r : ℝ → ℝ → ℝ) (eps : ℝ) (i : Fin 3)
    (φ : 𝓓(spacetimeDomain, ℝ)) :
    sdwCanonicalMomResidual cVisc A ρEps uEps ρ1 u1 u1r eps i φ =
      weakMomentumResidual cVisc A ρEps uEps (coreHydrostaticPressure ρEps eps)
        (coreGravity ρEps) ρ1 u1 u1r (radialGravityForce ρ1) eps i φ := rfl

/-- A residual family is an approximate weak solution if it is `O(ε)` as `ε → 0⁺` for every
smooth compactly supported test function. -/
def IsApproxWeakSol (res : ℝ → 𝓓(spacetimeDomain, ℝ) → ℝ) : Prop :=
  ∀ φ : 𝓓(spacetimeDomain, ℝ), (fun eps ↦ res eps φ) =O[𝓝[>] (0 : ℝ)] id

theorem isApproxWeakSol_def (res : ℝ → 𝓓(spacetimeDomain, ℝ) → ℝ) :
    IsApproxWeakSol res ↔
      ∀ φ : 𝓓(spacetimeDomain, ℝ), (fun eps ↦ res eps φ) =O[𝓝[>] (0 : ℝ)] id := Iff.rfl

@[simp, grind =]
theorem isApproxWeakSol_iff {res : ℝ → 𝓓(spacetimeDomain, ℝ) → ℝ} :
    IsApproxWeakSol res ↔
      ∀ φ : 𝓓(spacetimeDomain, ℝ), (fun eps ↦ res eps φ) =O[𝓝[>] (0 : ℝ)] id := Iff.rfl

/-- Locally uniform asymptotic bound `|g(ε, t)| ≤ C |w(ε)|` on compact subsets of `(0, ∞)` as
`ε → 0⁺`. -/
def IsLocallyUniformlyBigO (g : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C > 0, ∃ ε₀ > 0, ∀ eps ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc a b, |g eps t| ≤ C * |w eps|

theorem isLocallyUniformlyBigO_def (g : ℝ → ℝ → ℝ) (w : ℝ → ℝ) :
    IsLocallyUniformlyBigO g w ↔
      ∀ a b : ℝ, 0 < a → a ≤ b →
        ∃ C > 0, ∃ ε₀ > 0, ∀ eps ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc a b,
          |g eps t| ≤ C * |w eps| := Iff.rfl

/-- Outer radial mass conservation equation on `(0, ∞) × (0, ∞)`. -/
def IsRadialMassSol (ρ1 u1 : ℝ → ℝ → ℝ) : Prop :=
  ∀ r > 0, ∀ t > 0,
    CompressibleEuler.radialConservativeMassResidual 2 r (ρ1 r t) (u1 r t)
      (deriv (fun τ ↦ ρ1 r τ) t) (deriv (fun s ↦ ρ1 s t) r)
      (deriv (fun s ↦ u1 s t) r) = 0

theorem isRadialMassSol_def (ρ1 u1 : ℝ → ℝ → ℝ) :
    IsRadialMassSol ρ1 u1 ↔
      ∀ r > 0, ∀ t > 0,
        CompressibleEuler.radialConservativeMassResidual 2 r (ρ1 r t) (u1 r t)
          (deriv (fun τ ↦ ρ1 r τ) t) (deriv (fun s ↦ ρ1 s t) r)
          (deriv (fun s ↦ u1 s t) r) = 0 := Iff.rfl

/-- Outer radial momentum equation with viscosity factor `cVisc` and isothermal pressure constant
`A` on `(0, ∞) × (0, ∞)`. -/
def IsRadialMomentumSol (cVisc A : ℝ) (ρ1 u1 f1 : ℝ → ℝ → ℝ) : Prop :=
  ∀ r > 0, ∀ t > 0,
    CompressibleEuler.radialConservativeMomentumResidual 2 r (ρ1 r t) (u1 r t)
      (deriv (fun τ ↦ ρ1 r τ) t) (deriv (fun s ↦ ρ1 s t) r)
      (deriv (fun τ ↦ u1 r τ) t) (deriv (fun s ↦ u1 s t) r)
      (A * deriv (fun s ↦ ρ1 s t) r) =
      cVisc * t *
        (deriv (fun s ↦ ρ1 s t) r * deriv (fun s ↦ u1 s t) r +
          ρ1 r t *
            (deriv (fun s ↦ deriv (fun q ↦ u1 q t) s) r +
              (2 / r) * deriv (fun s ↦ u1 s t) r - (2 / r ^ 2) * u1 r t)) +
        ρ1 r t * f1 r t

theorem isRadialMomentumSol_def (cVisc A : ℝ) (ρ1 u1 f1 : ℝ → ℝ → ℝ) :
    IsRadialMomentumSol cVisc A ρ1 u1 f1 ↔
      ∀ r > 0, ∀ t > 0,
        CompressibleEuler.radialConservativeMomentumResidual 2 r (ρ1 r t) (u1 r t)
          (deriv (fun τ ↦ ρ1 r τ) t) (deriv (fun s ↦ ρ1 s t) r)
          (deriv (fun τ ↦ u1 r τ) t) (deriv (fun s ↦ u1 s t) r)
          (A * deriv (fun s ↦ ρ1 s t) r) =
          cVisc * t *
            (deriv (fun s ↦ ρ1 s t) r * deriv (fun s ↦ u1 s t) r +
              ρ1 r t *
                (deriv (fun s ↦ deriv (fun q ↦ u1 q t) s) r +
                  (2 / r) * deriv (fun s ↦ u1 s t) r - (2 / r ^ 2) * u1 r t)) +
            ρ1 r t * f1 r t := Iff.rfl

/-- Bridge from `IsRadialNSPSolOn` on `{ (r, t) | 0 < r ∧ 0 < t }` to `IsRadialMassSol` and
`IsRadialMomentumSol` with `f1 = radialGravityForce ρ1`. -/
theorem isRadialMassSol_and_momentumSol_of_isRadialNSPSolOn {A cVisc : ℝ} {ρ1 u1 : ℝ → ℝ → ℝ}
    (hsol : IsRadialNSPSolOn A cVisc ρ1 u1 {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) :
    IsRadialMassSol ρ1 u1 ∧ IsRadialMomentumSol cVisc A ρ1 u1 (radialGravityForce ρ1) := by
  refine ⟨fun r hr t ht ↦ ?_, fun r hr t ht ↦ ?_⟩
  · obtain ⟨ρt, ρr, _, ur, _, hρt, hρr, _, hur, _, _, hmass, _⟩ := hsol (r, t) ⟨hr, ht⟩
    rw [← hρt.deriv, ← hρr.deriv, ← hur.deriv] at hmass
    rwa [radialNSPMassRes_def, ← CompressibleEuler.radialConservativeMassResidual_def] at hmass
  · obtain ⟨ρt, ρr, ut, ur, urr, hρt, hρr, hut, hur, hurr, _, _, hmom⟩ := hsol (r, t) ⟨hr, ht⟩
    rw [← hρt.deriv, ← hρr.deriv, ← hut.deriv, ← hur.deriv, ← hurr.deriv] at hmom
    rw [radialNSPMomRes_eq_conservative] at hmom
    rw [radialGravityForce_def]
    linarith

/-- For `α(t) > 0`, the core density `ρ_ε(t) = α(t) ε⁻³` blows up to `+∞` as `ε → 0⁺`. -/
theorem tendsto_coreRho_atTop {α : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) :
    Tendsto (fun eps : ℝ ↦ α t * eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop := by
  have hpow : Tendsto (fun eps : ℝ ↦ eps ^ (-3 : ℝ)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun eps : ℝ ↦ (eps ^ (3 : ℕ))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_pow 3 : Continuous fun x : ℝ ↦ x ^ 3).tendsto' 0 0
              (zero_pow three_ne_zero)))
          (by filter_upwards [self_mem_nhdsWithin] with eps heps; exact pow_pos heps 3))
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [Real.rpow_neg heps.le]
    norm_cast
  exact Filter.Tendsto.const_mul_atTop hα hpow

/-- Core dominance relation `lim_{ε → 0⁺} ρ₁(ε t, t) / (α(t) ε⁻³) = 0` whenever
`ρ₁(ε t, t) = O(ε⁻²)` at `t > 0` and `α(t) > 0`. -/
theorem tendsto_outer_div_coreRho_zero {α : ℝ → ℝ} {ρ1 : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hα : 0 < α t)
    (hρ1 : IsLocallyUniformlyBigO (fun eps τ ↦ ρ1 (eps * τ) τ) (fun eps ↦ eps ^ (-2 : ℝ))) :
    Tendsto (fun eps : ℝ ↦ ρ1 (eps * t) t / (α t * eps ^ (-3 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, ε₀, hε₀, hbd⟩ := hρ1 t t ht le_rfl
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
  refine ⟨min ε₀ (δ * α t / (C + 1)), lt_min hε₀ (div_pos (mul_pos hδ hα) (by positivity)),
    fun eps heps_pos heps_lt ↦ ?_⟩
  rw [Real.dist_eq] at heps_lt
  rw [Real.dist_eq]
  rw [sub_zero, abs_of_pos heps_pos] at heps_lt
  rw [sub_zero, abs_div, abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos heps_pos (-3)))]
  have h1 := hbd eps ⟨heps_pos, lt_of_lt_of_le heps_lt (min_le_left _ _)⟩ t ⟨le_rfl, le_rfl⟩
  rw [abs_of_pos (Real.rpow_pos_of_pos heps_pos (-2))] at h1
  have hpow : eps ^ (-2 : ℝ) / eps ^ (-3 : ℝ) = eps := by
    rw [← Real.rpow_sub heps_pos]; norm_num
  have hle : |ρ1 (eps * t) t| / (α t * eps ^ (-3 : ℝ)) ≤ (C / α t) * eps := by
    calc |ρ1 (eps * t) t| / (α t * eps ^ (-3 : ℝ))
        ≤ (C * eps ^ (-2 : ℝ)) / (α t * eps ^ (-3 : ℝ)) :=
          div_le_div_of_nonneg_right h1 (mul_pos hα (Real.rpow_pos_of_pos heps_pos (-3))).le
      _ = (C / α t) * (eps ^ (-2 : ℝ) / eps ^ (-3 : ℝ)) := by ring
      _ = (C / α t) * eps := by rw [hpow]
  have heps_bd : eps < δ * α t / (C + 1) := lt_of_lt_of_le heps_lt (min_le_right _ _)
  have hstrict : (C / α t) * eps < δ := by
    calc (C / α t) * eps < (C / α t) * (δ * α t / (C + 1)) :=
          mul_lt_mul_of_pos_left heps_bd (div_pos hC hα)
      _ = δ * (C / (C + 1)) := by field_simp [hα.ne']
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hδ
      _ = δ := mul_one δ
  exact lt_of_le_of_lt hle hstrict

/-- Remark 2.1 inflow sign: if `(1 / 3) α'(t) t + α(t) (1 - β(t)) = 0` with `t > 0`, `α(t) > 0`,
and `β(t) ≤ 0`, then `α'(t) < 0`. -/
theorem alpha_deriv_neg_of_inflow {t α₀ α' β₀ : ℝ} (ht : 0 < t) (hα : 0 < α₀) (hβ : β₀ ≤ 0)
    (hode : (1 / 3 : ℝ) * α' * t + α₀ * (1 - β₀) = 0) :
    α' < 0 := by
  have hpos : 0 < α₀ * (1 - β₀) := mul_pos hα (by linarith)
  nlinarith

end Definitions

/-! ### 2. 3D Spherical Symmetry and Core Volume Integrals -/

section SphericalIntegrals

private def coordReflect (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 (fun k ↦ if k = i then -x.ofLp k else x.ofLp k)
  map_add' x y := by
    ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  invFun x := WithLp.toLp 2 (fun k ↦ if k = i then -x.ofLp k else x.ofLp k)
  left_inv x := by
    ext k; dsimp; split_ifs <;> ring
  right_inv x := by
    ext k; dsimp; split_ifs <;> ring
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖if k = i then -x.ofLp k else x.ofLp k‖ ^ 2 = ‖x.ofLp k‖ ^ 2
    split_ifs <;> simp

private def coordSwap (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 (fun k ↦ x.ofLp (Equiv.swap i j k))
  map_add' x y := by ext k; simp [PiLp.add_apply]
  map_smul' c x := by ext k; simp [PiLp.smul_apply]
  invFun x := WithLp.toLp 2 (fun k ↦ x.ofLp (Equiv.swap i j k))
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ ‖x.ofLp k‖ ^ 2

private lemma toSphere_map_isometry
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
        (Subtype.map f fun x hx ↦ by simpa using hx) =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rw [f.map_toSphere volume, f.measurePreserving.map_eq]

private lemma toSphere_integral_isometry_congr
    (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3) → ℝ) (hc : Continuous h) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h θ ∂volume.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h (f θ) ∂volume.toSphere := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Subtype.map f fun x hx ↦ by simpa using hx
  have h1 := integral_map (μ := volume.toSphere) (φ := g)
    (f := fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ h θ)
    (f.continuous.measurable.subtype_map _).aemeasurable
    (hc.comp continuous_subtype_val).aestronglyMeasurable
  rw [toSphere_map_isometry f] at h1
  exact h1

private lemma integrable_toSphere_of_continuous (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : Continuous g) :
    Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ g θ)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The unit sphere surface measure on `ℝ³` has total area `4 π`. -/
theorem volume_toSphere_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (R := 1)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hint : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) =
      1 / 3 := by
    rw [hfin, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    norm_num
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) =
      4 * Real.pi / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three 0 1, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hint, hvol] at h
  linarith

/-- Oddness on `S²`: each coordinate `θ_i` integrates to `0` over the unit sphere. -/
theorem integral_toSphere_coord_eq_zero (i : Fin 3) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (θ : EuclideanSpace ℝ (Fin 3)).ofLp i ∂volume.toSphere = 0 := by
  have h1 := toSphere_integral_isometry_congr (LinearIsometryEquiv.neg ℝ)
    (fun x ↦ x.ofLp i) (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
  have hneg : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))) θ).ofLp i =
        -((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) := fun _ ↦ by simp
  simp_rw [hneg, integral_neg] at h1
  linarith

/-- Off-diagonal second moments `θ_i θ_j` (`i ≠ j`) vanish on the unit sphere. -/
theorem integral_toSphere_coord_mul_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
        (θ : EuclideanSpace ℝ (Fin 3)).ofLp j ∂volume.toSphere = 0 := by
  have h1 := toSphere_integral_isometry_congr (coordReflect i)
    (fun x ↦ x.ofLp i * x.ofLp j)
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j))
  have hneg : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (coordReflect i θ).ofLp i * (coordReflect i θ).ofLp j =
        -((θ : EuclideanSpace ℝ (Fin 3)).ofLp i *
          (θ : EuclideanSpace ℝ (Fin 3)).ofLp j) := fun θ ↦ by
    change (if i = i then -((θ : EuclideanSpace ℝ (Fin 3)).ofLp i)
        else (θ : EuclideanSpace ℝ (Fin 3)).ofLp i) *
      (if j = i then -((θ : EuclideanSpace ℝ (Fin 3)).ofLp j)
        else (θ : EuclideanSpace ℝ (Fin 3)).ofLp j) = _
    simp [hij.symm]
  simp_rw [hneg, integral_neg] at h1
  linarith

/-- Diagonal second moments `∫_{S²} θ_i² dS = 4 π / 3`. -/
theorem integral_toSphere_sq_eq (i : Fin 3) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ 2 ∂volume.toSphere = 4 * Real.pi / 3 := by
  have heq : ∀ j : Fin 3,
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((θ : EuclideanSpace ℝ (Fin 3)).ofLp j) ^ 2 ∂volume.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ 2 ∂volume.toSphere := fun j ↦ by
    have h1 := toSphere_integral_isometry_congr (coordSwap i j)
      (fun x ↦ (x.ofLp i) ^ 2) ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).pow 2)
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    change ((θ : EuclideanSpace ℝ (Fin 3)).ofLp j) ^ 2 =
      ((θ : EuclideanSpace ℝ (Fin 3)).ofLp (Equiv.swap i j i)) ^ 2
    simp
  have hint : ∀ k : Fin 3, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ((θ : EuclideanSpace ℝ (Fin 3)).ofLp k) ^ 2) volume.toSphere := fun k ↦
    integrable_toSphere_of_continuous _ ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).pow 2)
  have hsum : (∑ k : Fin 3, ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((θ : EuclideanSpace ℝ (Fin 3)).ofLp k) ^ 2 ∂volume.toSphere) = 4 * Real.pi := by
    rw [← integral_finsetSum _ fun k _ ↦ hint k]
    have h1 : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∑ k : Fin 3, ((θ : EuclideanSpace ℝ (Fin 3)).ofLp k) ^ 2 = 1 := fun θ ↦ by
      have hsq := congrArg (· ^ 2) (norm_eq_of_mem_sphere θ)
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp_rw [h1, integral_const, smul_eq_mul, mul_one]
    exact volume_toSphere_fin_three
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  linarith

/-- Scaling identity `radialUnitDir (s • θ) = θ` for `s > 0` and `θ ∈ S²`. -/
theorem radialUnitDir_smul_of_pos {s : ℝ} (hs : 0 < s)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    CompressibleEuler.radialUnitDir (s • (θ : EuclideanSpace ℝ (Fin 3))) = (θ : _) := by
  rw [CompressibleEuler.radialUnitDir_def, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
    Real.norm_of_nonneg hs.le, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- Every coordinate of the radial unit vector `ω(x) = x / ‖x‖` integrates to `0` over any ball
centered at the origin. -/
theorem integral_ball_radialUnitDir_eq_zero (R : ℝ) (i : Fin 3) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      (CompressibleEuler.radialUnitDir x).ofLp i = 0 := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (CompressibleEuler.radialUnitDir x).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable.comp
      ((continuous_norm.measurable.inv).smul measurable_id)
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (CompressibleEuler.radialUnitDir x).ofLp i) (ball 0 R) volume :=
    IntegrableOn.of_bound measure_ball_lt_top hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [CompressibleEuler.radialUnitDir_zero]
      · exact (PiLp.norm_apply_le _ i).trans_eq (CompressibleEuler.norm_radialUnitDir hx))
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  simp_rw [hfin]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hθ : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (CompressibleEuler.radialUnitDir (s • (θ : EuclideanSpace ℝ (Fin 3)))).ofLp i =
        (θ : EuclideanSpace ℝ (Fin 3)).ofLp i := fun θ ↦ by
    rw [radialUnitDir_smul_of_pos hs.1 θ]
  simp_rw [hθ, integral_toSphere_coord_eq_zero i, smul_zero]

/-- Integrability of `‖x‖⁻¹` over any ball `B(0, R)` in `ℝ³`. -/
theorem integrableOn_ball_inv_norm (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) (ball 0 R) volume := by
  have hrad : IntegrableOn (fun r : ℝ ↦
      r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) • r⁻¹) (Set.Ioo 0 R) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    rw [hfin]
    refine ((continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).mono_set
      (Set.Ioo_subset_Ioo_right (le_max_left R 0))).congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    simp only [Nat.add_one_sub_one, smul_eq_mul, id_eq]; field_simp [hr.1.ne']
  exact (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (c := (0 : _))
    (f := fun r : ℝ ↦ r⁻¹) (r := R)).mpr hrad |>.congr_fun (fun _ _ ↦ by simp) measurableSet_ball

private lemma integrableOn_ball_inv_norm_coord_mul (R : ℝ) (i j : Fin 3) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
        (CompressibleEuler.radialUnitDir x).ofLp j)) (ball 0 R) volume := by
  have hr : Measurable (CompressibleEuler.radialUnitDir (d := 3)) :=
    (continuous_norm.measurable.inv).smul measurable_id
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
        (CompressibleEuler.radialUnitDir x).ofLp j)) :=
    continuous_norm.measurable.inv.mul
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp hr).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp hr))
  refine (integrableOn_ball_inv_norm R).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hbd : ∀ k : Fin 3, |(CompressibleEuler.radialUnitDir x).ofLp k| ≤ 1 := fun k ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [CompressibleEuler.radialUnitDir_zero]
    · rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ k).trans_eq (CompressibleEuler.norm_radialUnitDir hx)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  calc ‖x‖⁻¹ * (|(CompressibleEuler.radialUnitDir x).ofLp i| *
        |(CompressibleEuler.radialUnitDir x).ofLp j|) ≤ ‖x‖⁻¹ * (1 * 1) := by gcongr <;> exact hbd _
    _ = ‖x‖⁻¹ := by ring

private lemma integral_ball_inv_norm_mul_radial {R : ℝ} (hR : 0 ≤ R)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖⁻¹ * g (CompressibleEuler.radialUnitDir x)) (ball 0 R) volume) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖x‖⁻¹ * g (CompressibleEuler.radialUnitDir x) =
      (R ^ 2 / 2) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g θ ∂volume.toSphere := by
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  simp_rw [hfin]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s ^ (3 - 1) • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹ *
          g (CompressibleEuler.radialUnitDir (s • (θ : EuclideanSpace ℝ (Fin 3))))
          ∂volume.toSphere)
      (fun s : ℝ ↦ (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, g θ ∂volume.toSphere) * s)
      (Set.Ioo 0 R) := by
    intro s hs
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin 3))‖⁻¹ *
          g (CompressibleEuler.radialUnitDir (s • (θ : EuclideanSpace ℝ (Fin 3)))) =
          s⁻¹ * g θ := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le,
        radialUnitDir_smul_of_pos hs.1 θ]
    simp_rw [hnorm, integral_const_mul, smul_eq_mul]
    field_simp [hs.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul]
  simp only [integral_id, zero_pow two_ne_zero, sub_zero]
  ring

/-- Volume integral `∫_{B(0, R)} ‖x‖⁻¹ dx = 2 π R²` for `R ≥ 0`. -/
theorem integral_ball_inv_norm_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x‖⁻¹ = 2 * Real.pi * R ^ 2 := by
  have h := integral_ball_inv_norm_mul_radial hR (fun _ ↦ (1 : ℝ))
    (by simpa using integrableOn_ball_inv_norm R)
  simp only [mul_one, integral_const, smul_eq_mul, volume_toSphere_fin_three] at h
  linarith

/-- Volume integral `∫_{B(0, R)} ‖x‖⁻¹ ω_i(x)² dx = (2 π / 3) R²` for `R ≥ 0`. -/
theorem integral_ball_inv_norm_coord_sq {R : ℝ} (hR : 0 ≤ R) (i : Fin 3) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i) ^ 2 =
      (2 * Real.pi / 3) * R ^ 2 := by
  have h := integral_ball_inv_norm_mul_radial hR (fun y ↦ (y.ofLp i) ^ 2)
    (by simpa [sq] using integrableOn_ball_inv_norm_coord_mul R i i)
  rw [integral_toSphere_sq_eq i] at h
  linarith

/-- Off-diagonal viscous kernel integral `∫_{B(0, R)} ‖x‖⁻¹ ω_i ω_j dx = 0` for `i ≠ j`
and `R ≥ 0`. -/
theorem integral_ball_inv_norm_coord_mul {R : ℝ} (hR : 0 ≤ R) {i j : Fin 3} (hij : i ≠ j) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
        (CompressibleEuler.radialUnitDir x).ofLp j) = 0 := by
  have h := integral_ball_inv_norm_mul_radial hR (fun y ↦ y.ofLp i * y.ofLp j)
    (integrableOn_ball_inv_norm_coord_mul R i j)
  rw [integral_toSphere_coord_mul_eq_zero hij, mul_zero] at h
  exact h

/-- Exact ball integral of the core viscous stress contracted with a constant vector `v`:
`∫_{B(0, R)} ∑ j, S_{core, ij}(x) v_j dx = (4 π / 3) cVisc t ρ₀ u₀ R² v_i`. -/
theorem integral_ball_coreViscStress_dot {R : ℝ} (hR : 0 ≤ R) (cVisc t ρ₀ u₀ : ℝ)
    (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∑ j : Fin 3, viscousCoreStress cVisc t ρ₀ u₀ x i j * v.ofLp j =
      (4 * Real.pi / 3) * cVisc * t * ρ₀ * u₀ * R ^ 2 * v.ofLp i := by
  have hfun : ∀ j : Fin 3,
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ viscousCoreStress cVisc t ρ₀ u₀ x i j * v.ofLp j) =
        fun x ↦ (cVisc * t * ρ₀ * u₀ * v.ofLp j) *
          ((if i = j then ‖x‖⁻¹ else 0) -
            ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
              (CompressibleEuler.radialUnitDir x).ofLp j)) := fun j ↦ by
    ext x; rw [viscousCoreStress_def]; split_ifs <;> ring
  have hintj : ∀ j : Fin 3, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      viscousCoreStress cVisc t ρ₀ u₀ x i j * v.ofLp j) (ball 0 R) volume := fun j ↦ by
    rw [hfun j]
    refine Integrable.const_mul (Integrable.sub ?_ (integrableOn_ball_inv_norm_coord_mul R i j)) _
    split_ifs
    · exact integrableOn_ball_inv_norm R
    · exact integrableOn_zero
  rw [integral_finsetSum _ fun j _ ↦ hintj j]
  have hterm : ∀ j : Fin 3,
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        viscousCoreStress cVisc t ρ₀ u₀ x i j * v.ofLp j =
        if i = j then (4 * Real.pi / 3) * cVisc * t * ρ₀ * u₀ * R ^ 2 * v.ofLp i else 0 := by
    intro j
    rw [hfun j, integral_const_mul]
    split_ifs with hij
    · subst hij
      have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i *
            (CompressibleEuler.radialUnitDir x).ofLp i)) =
          fun x ↦ ‖x‖⁻¹ * ((CompressibleEuler.radialUnitDir x).ofLp i) ^ 2 := by ext x; ring
      rw [integral_sub (integrableOn_ball_inv_norm R)
        (integrableOn_ball_inv_norm_coord_mul R i i), heq,
        integral_ball_inv_norm_eq hR, integral_ball_inv_norm_coord_sq hR i]
      ring
    · have hneg : (fun a : EuclideanSpace ℝ (Fin 3) ↦
          0 - ‖a‖⁻¹ * ((CompressibleEuler.radialUnitDir a).ofLp i *
            (CompressibleEuler.radialUnitDir a).ofLp j)) =
          fun a ↦ -(‖a‖⁻¹ * ((CompressibleEuler.radialUnitDir a).ofLp i *
            (CompressibleEuler.radialUnitDir a).ofLp j)) := by ext a; ring
      rw [hneg, integral_neg, integral_ball_inv_norm_coord_mul hR hij, neg_zero, mul_zero]
  simp [hterm]

/-- Core viscous stress integral for the power-law ansatz `ρ_ε = α(t) ε⁻³`, `u_ε = β(t) ε^ν`
on `B(0, ε t)`. -/
theorem integral_ball_coreViscStress_dot_sdw {eps t : ℝ} (heps : 0 < eps) (ht : 0 ≤ t)
    (cVisc ν : ℝ) (α β : ℝ → ℝ) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
      ∑ j : Fin 3, viscousCoreStress cVisc t (α t * eps ^ (-3 : ℝ)) (β t * eps ^ ν) x i j *
        v.ofLp j =
      (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t * eps ^ (ν - 1) * v.ofLp i := by
  rw [integral_ball_coreViscStress_dot (mul_nonneg heps.le ht)]
  have hpow : eps ^ (-3 : ℝ) * eps ^ ν * eps ^ (2 : ℕ) = eps ^ (ν - 1) := by
    rw [← Real.rpow_natCast eps 2, ← Real.rpow_add heps, ← Real.rpow_add heps]
    congr 1; ring
  calc (4 * Real.pi / 3) * cVisc * t * (α t * eps ^ (-3 : ℝ)) * (β t * eps ^ ν) *
        (eps * t) ^ 2 * v.ofLp i
      = (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t *
          (eps ^ (-3 : ℝ) * eps ^ ν * eps ^ (2 : ℕ)) * v.ofLp i := by ring
    _ = (4 * Real.pi / 3) * cVisc * t ^ 3 * α t * β t * eps ^ (ν - 1) * v.ofLp i := by rw [hpow]

/-- Total mass in the core ball `B(0, ε t)` for `ρ_ε(t) = α(t) ε⁻³` is `(4 π / 3) α(t) t³`,
independent of `ε > 0`. -/
theorem coreMass_eq {eps t : ℝ} (heps : 0 < eps) (ht : 0 ≤ t) (α : ℝ → ℝ) :
    ∫ _x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), α t * eps ^ (-3 : ℝ) =
      (4 * Real.pi / 3) * α t * t ^ 3 := by
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, measureReal_def,
    EuclideanSpace.volume_ball_fin_three 0 (eps * t), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg heps.le ht), ENNReal.toReal_ofReal (by positivity)]
  have hpow : eps ^ (3 : ℕ) * eps ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast eps 3, ← Real.rpow_add heps]; norm_num
  calc (eps * t) ^ 3 * (Real.pi * 4 / 3) * (α t * eps ^ (-3 : ℝ))
      = (4 * Real.pi / 3) * α t * t ^ 3 * (eps ^ (3 : ℕ) * eps ^ (-3 : ℝ)) := by ring
    _ = (4 * Real.pi / 3) * α t * t ^ 3 := by rw [hpow, mul_one]

/-- Whenever `(t / 3) α'(t) + α(t) = 0` on `(0, ∞)`, the core mass `(4 π / 3) α(t) t³` is
constant across all `t₁, t₂ > 0`. -/
theorem coreMass_const_of_alpha_ode {α α' : ℝ → ℝ} {eps t₁ t₂ : ℝ}
    (heps : 0 < eps) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hderiv : ∀ t > 0, HasDerivAt α (α' t) t)
    (hode : ∀ t > 0, (t / 3) * α' t + α t = 0) :
    (∫ _x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t₁), α t₁ * eps ^ (-3 : ℝ)) =
      ∫ _x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t₂), α t₂ * eps ^ (-3 : ℝ) := by
  rw [coreMass_eq heps ht₁.le α, coreMass_eq heps ht₂.le α]
  let M : ℝ → ℝ := fun t ↦ (4 * Real.pi / 3) * α t * t ^ 3
  have hM_deriv : ∀ t > 0, HasDerivAt M 0 t := fun t ht ↦ by
    have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    refine ((((hderiv t ht).const_mul (4 * Real.pi / 3)).mul hcube).congr_deriv ?_)
    have h0 := hode t ht
    linear_combination 4 * Real.pi * t ^ 2 * h0
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ ↦ 0) hlt
      (fun t ht ↦ (hM_deriv t (ht₁.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hM_deriv t (ht₁.trans ht.1))
    have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    dsimp [M] at hsub; linarith
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ ↦ 0) hgt
      (fun t ht ↦ (hM_deriv t (ht₂.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hM_deriv t (ht₂.trans ht.1))
    have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    dsimp [M] at hsub; linarith

/-- Explicit Remark 2.1 solution `α(t) = t⁻³`: it satisfies `(t / 3) α'(t) + α(t) = 0` for `t > 0`
and gives constant core mass `4 π / 3`. -/
theorem coreMass_inv_cube_eq {eps t : ℝ} (heps : 0 < eps) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 3)⁻¹) (-3 / t ^ 4) t ∧
      (t / 3) * (-3 / t ^ 4) + (t ^ 3)⁻¹ = 0 ∧
      (∫ _x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t), (t ^ 3)⁻¹ * eps ^ (-3 : ℝ)) =
        4 * Real.pi / 3 := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 3)⁻¹) (-3 / t ^ 4) t := by
    refine ((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht.ne')).congr_deriv ?_
    field_simp [ht.ne']; ring
  refine ⟨hd, by field_simp [ht.ne']; ring, ?_⟩
  rw [coreMass_eq heps ht.le (fun s ↦ (s ^ 3)⁻¹)]
  field_simp [ht.ne']

end SphericalIntegrals

/-! ### 3. Hydrostatic Core Cancellation -/

section CoreCancellation

/-- Every test function `φ ∈ 𝓓(spacetimeDomain, ℝ)` has compact support contained in
`closedBall 0 R₀ ×ˢ Ioo a b` for some `R₀ > 0` and `0 < a < b`. -/
theorem exists_tsupport_subset_closedBall_prod_Ioo (φ : 𝓓(spacetimeDomain, ℝ)) :
    ∃ R₀ > 0, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆ closedBall 0 R₀ ×ˢ Set.Ioo a b := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨R₀, hR₀, hbd⟩ := hK.isBounded.exists_pos_norm_lt
  let K₂ : Set ℝ := Prod.snd '' tsupport φ
  rcases K₂.eq_empty_or_nonempty with hEmp | hNe
  · refine ⟨R₀, hR₀, 1, 2, zero_lt_one, one_lt_two, fun p hp ↦ ?_⟩
    exfalso; have hp2 : p.2 ∈ K₂ := ⟨p, hp, rfl⟩; rw [hEmp] at hp2; exact hp2
  · obtain ⟨tmin, ⟨pmin, hpmin, rfl⟩, htmin⟩ := (hK.image continuous_snd).exists_isLeast hNe
    obtain ⟨tmax, _, htmax⟩ := (hK.image continuous_snd).exists_isGreatest hNe
    have htmin_pos : 0 < pmin.2 := φ.tsupport_subset hpmin
    refine ⟨R₀, hR₀, pmin.2 / 2, tmax + 1, half_pos htmin_pos, by
      linarith [htmin ⟨pmin, hpmin, rfl⟩, htmax ⟨pmin, hpmin, rfl⟩], fun p hp ↦ ?_⟩
    have hp2 : p.2 ∈ K₂ := ⟨p, hp, rfl⟩
    exact ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le p).trans (hbd p hp).le),
      lt_of_lt_of_le (half_lt_self htmin_pos) (htmin hp2),
      lt_of_le_of_lt (htmax hp2) (lt_add_one tmax)⟩

private lemma hasFDerivAt_coreHydrostaticPressure (ρEps : ℝ → ℝ) (eps t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ coreHydrostaticPressure ρEps eps ‖y‖ t)
      ((-(1 / 3 : ℝ) * (ρEps t) ^ 2) • innerSL ℝ x) x := by
  have hsub := ((hasFDerivAt_const ((eps * t) ^ 2) x).sub
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul ((1 / 6 : ℝ) * (ρEps t) ^ 2)
  refine (hsub.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  · ext v; simp; ring
  · dsimp only; rw [coreHydrostaticPressure_def]; rfl

private lemma integral_ball_fderiv_single_eq_zero {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x, ‖x‖ = R → g x = 0) (i : Fin 3) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  rcases hR.eq_or_lt with rfl | hRpos
  · simp
  let e := ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he : MeasurePreserving e volume volume := (PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  let H : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1)
  have hHcont : Continuous H := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_prod : Integrable (fun z ↦ (e ⁻¹' ball 0 R).indicator (fun w ↦ H (e w)) z)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) := by
    rw [← Measure.volume_eq_prod]
    exact ((he.integrableOn_comp_preimage e.measurableEmbedding).mpr
      ((hHcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall)).integrable_indicator (measurableSet_ball.preimage e.measurable)
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding H (ball 0 R),
    ← integral_indicator (measurableSet_ball.preimage e.measurable), Measure.volume_eq_prod,
    integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.zero_apply]
  have he_apply : ∀ u : ℝ,
      e (u, y) = WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) u y) := fun _ ↦ rfl
  have hnorm_sq : ∀ u : ℝ, ‖e (u, y)‖ ^ 2 = u ^ 2 + ∑ j : Fin 2, (y j) ^ 2 := fun u ↦ by
    rw [he_apply u, EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    change ∑ k : Fin 3, (i.insertNth (α := fun _ ↦ ℝ) u y k) ^ 2 = _
    rw [Fin.sum_univ_succAbove (fun k : Fin 3 ↦ (i.insertNth (α := fun _ ↦ ℝ) u y k) ^ 2) i]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  let s : ℝ := ∑ j : Fin 2, (y j) ^ 2
  rcases le_or_gt (R ^ 2) s with hge | hlt
  · have hzero : ∀ u : ℝ, (e ⁻¹' ball 0 R).indicator (fun w ↦ H (e w)) (u, y) = 0 := fun u ↦
      indicator_of_notMem (fun hm ↦ by
        have hsq' : ‖e (u, y)‖ ^ 2 < R ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (e (u, y))]) (mem_ball_zero_iff.mp hm)
        rw [hnorm_sq u] at hsq'; linarith [sq_nonneg u]) _
    simp_rw [hzero, integral_zero]
  · let L : ℝ := Real.sqrt (R ^ 2 - s)
    have hLsq : L ^ 2 = R ^ 2 - s := Real.sq_sqrt (sub_pos.mpr hlt).le
    have hmem : ∀ u : ℝ, (u, y) ∈ e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) R ↔
        u ∈ Set.Ioo (-L) L := fun u ↦ by
      rw [mem_preimage, mem_ball_zero_iff, mem_Ioo]
      constructor
      · intro hu
        have hsq' : u ^ 2 + s < R ^ 2 := by
          rw [← hnorm_sq u]; exact sq_lt_sq' (by linarith [norm_nonneg (e (u, y))]) hu
        exact abs_lt.mp ((sq_lt_sq.mp (by rw [hLsq]; linarith [hsq'])).trans_eq
          (abs_of_nonneg (Real.sqrt_nonneg _)))
      · intro hu
        have hu2 : u ^ 2 < L ^ 2 := sq_lt_sq' hu.1 hu.2
        exact lt_of_pow_lt_pow_left₀ 2 hRpos.le (by rw [hnorm_sq u]; linarith [hLsq, hu2])
    have heq_ind : (fun u : ℝ ↦
        (e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) R).indicator (fun w ↦ H (e w)) (u, y)) =
        (Set.Ioo (-L) L).indicator (fun u ↦ H (e (u, y))) := by
      ext u; by_cases hu : u ∈ Set.Ioo (-L) L
      · rw [indicator_of_mem ((hmem u).mpr hu), indicator_of_mem hu]
      · rw [indicator_of_notMem (mt (hmem u).mp hu), indicator_of_notMem hu]
    have he_line : ∀ u : ℝ, e (u, y) = e (0, y) + u • EuclideanSpace.single i 1 := fun u ↦ by
      ext k; rw [he_apply u, he_apply 0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change i.insertNth (α := fun _ ↦ ℝ) u y k =
        i.insertNth (α := fun _ ↦ ℝ) 0 y k + u * (EuclideanSpace.single i (1 : ℝ)).ofLp k
      rcases eq_or_ne k i with rfl | hki
      · simp [Fin.insertNth_apply_same, EuclideanSpace.single]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [Fin.insertNth_apply_succAbove, EuclideanSpace.single, hki]
    have he_fun : (fun u : ℝ ↦ e (u, y)) =
        fun u ↦ e (0, y) + u • EuclideanSpace.single i 1 := funext he_line
    rw [heq_ind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (R ^ 2 - s)])]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ g (e (τ, y)))
      (fun u _ ↦ ((hg.differentiable one_ne_zero (e (u, y))).hasFDerivAt).comp_hasDerivAt u
        (by simpa [← he_line] using (((hasDerivAt_id u).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add (e (0, y)) :
          HasDerivAt (fun τ : ℝ ↦ e (0, y) + τ • EuclideanSpace.single i (1 : ℝ))
            ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) u)))
      (Continuous.intervalIntegrable (hHcont.comp (by
        rw [he_fun]; exact continuous_const.add (continuous_id.smul continuous_const))) (-L) L)]
    have hL_bd : ‖e (L, y)‖ = R :=
      (sq_eq_sq₀ (norm_nonneg _) hRpos.le).mp (by rw [hnorm_sq L, hLsq]; ring)
    have hmL_bd : ‖e (-L, y)‖ = R :=
      (sq_eq_sq₀ (norm_nonneg _) hRpos.le).mp (by rw [hnorm_sq (-L), neg_sq, hLsq]; ring)
    rw [hb _ hL_bd, hb _ hmL_bd, sub_self]

/-- Exact hydrostatic equilibrium cancellation on the core ball `B(0, ε t)`: for every test
function `φ ∈ 𝓓(ℝ³ × (0, ∞), ℝ)` and `R = ε t ≥ 0`, the core hydrostatic pressure gradient and
self-gravity terms cancel identically. -/
theorem hydrostaticCoreCancellation (ρEps : ℝ → ℝ) {eps t : ℝ} (hR : 0 ≤ eps * t)
    (i : Fin 3) (φ : 𝓓(spacetimeDomain, ℝ)) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        ∑ j : Fin 3,
          (if i = j then coreHydrostaticPressure ρEps eps ‖x‖ t else 0) *
            fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) +
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (eps * t),
        ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t)) = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ coreHydrostaticPressure ρEps eps ‖x‖ t
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ p x * φ (x, t)
  have hp_cd : ContDiff ℝ 1 p := by
    have hinner : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 6 : ℝ) * (ρEps t) ^ 2 * ((eps * t) ^ 2 - ‖y‖ ^ 2)) =
        fun y ↦ (1 / 6 : ℝ) * (ρEps t) ^ 2 * ((eps * t) ^ 2 - inner ℝ y y) := by
      ext y; rw [real_inner_self_eq_norm_sq]
    change ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 6 : ℝ) * (ρEps t) ^ 2 * ((eps * t) ^ 2 - ‖y‖ ^ 2))
    rw [hinner]
    exact contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id))
  have hg_cd : ContDiff ℝ 1 g :=
    hp_cd.mul ((φ.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const))
  have h1 : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ∑ j : Fin 3, (if i = j then p x else 0) *
        fderiv ℝ φ (x, t) (EuclideanSpace.single j 1, 0)) =
      fun x ↦ p x * fderiv ℝ φ (x, t) (EuclideanSpace.single i 1, 0) := by
    ext x; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin 3),
      p x * fderiv ℝ φ (x, t) (EuclideanSpace.single i 1, 0) +
        ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t) =
      fderiv ℝ g x (EuclideanSpace.single i 1) := fun x ↦ by
    have hφ_at : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ φ q) (x, t) :=
      (φ.contDiff.differentiable (by simp)) (x, t)
    have hφ_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ φ (y, t))
        ((fderiv ℝ φ (x, t)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
      hφ_at.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
    change _ = fderiv ℝ ((fun y ↦ coreHydrostaticPressure ρEps eps ‖y‖ t) *
        fun y ↦ φ (y, t)) x (EuclideanSpace.single i 1)
    rw [((hasFDerivAt_coreHydrostaticPressure ρEps eps t x).mul hφ_fd).fderiv]
    simp [coreGravity_def, EuclideanSpace.inner_single_right]; dsimp only [p]; ring
  have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      p x * fderiv ℝ φ (x, t) (EuclideanSpace.single i 1, 0)) (ball 0 (eps * t)) volume :=
    ((hp_cd.continuous.mul (((φ.contDiff.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (eps * t))).mono_set ball_subset_closedBall
  have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ρEps t * (coreGravity ρEps x t).ofLp i * φ (x, t)) (ball 0 (eps * t)) volume := by
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ (coreGravity ρEps x t).ofLp i) := by
      change Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((-(1 / 3 : ℝ) * ρEps t) • x).ofLp i)
      exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        (continuous_const_smul (-(1 / 3 : ℝ) * ρEps t))
    exact (((continuous_const.mul hc1).mul (φ.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (eps * t))).mono_set ball_subset_closedBall
  rw [h1, ← integral_add hint1 hint2]
  simp_rw [hderiv]
  exact integral_ball_fderiv_single_eq_zero hg_cd hR
    (fun x hx ↦ by simp [g, p, coreHydrostaticPressure_def, hx]) i

end CoreCancellation

end

end

end Papers.arxiv_2508_12492
