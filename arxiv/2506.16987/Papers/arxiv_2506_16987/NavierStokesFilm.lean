module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Holroyd, Radu Cimpeanu, Susana N.
   Gomes, "Non-linear estimators for the observation and stabilisation of falling liquid films",
   arXiv:2506.16987 (v1), https://arxiv.org/abs/2506.16987v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dimensional Scaling and 2D Free-Boundary Navier–Stokes Falling-Film Equations

This module formalizes Section 2 (`sec:the_thin_film_problem`) and Section 2.1
(`sub:navier_stokes`, equations `(2.1)`–`(2.11)`) of Oscar Holroyd, Radu Cimpeanu, and
Susana N. Gomes, *Non-linear estimators for the observation and stabilisation of falling liquid
films* (`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `DimensionalFilmParams`, `ThinFilmParams`: dimensional fluid/domain parameters, Nusselt
  velocity scale `u_N`, Reynolds number `Re`, capillary number `Ca`, long-wave parameter
  `ε = 1 / L`, and positivity of `cot θ`.
- `downSlopeFlux`, `SatisfiesNavierStokes2D`, `SatisfiesPrintedNavierStokes2D`: 2D
  incompressible free-boundary Navier–Stokes equations, tangential and normal Cauchy stress
  projection equivalences (`eqn:stress1`, `eqn:stress2`), Nusselt steady-state solution, and
  Leibniz–FTC 1D integrated mass conservation (`eqn:conservation`).

## Source correspondence (`article-arxiv.tex`, Section 2.1, lines 111–171)

- `sec:the_thin_film_problem` (lines 125–135): `DimensionalFilmParams`, `ThinFilmParams`,
  `DimensionalFilmParams.toThinFilmParams`.
- `sub:navier_stokes` (equations `(2.3)`–`(2.11)`): `SatisfiesNavierStokes2D`,
  `tangential_stress_projection_iff`, `normal_stress_projection_iff`,
  `nusselt_satisfiesNavierStokes2D`, `mass_conservation_of_continuity_base_kinematic`.

## Formalization Notes

In `article-arxiv.tex:143` (`eqn:momentum2`), the normal momentum equation is printed with
`+ 2 \cot \theta` rather than the physical hydrostatic `- 2 \cot \theta` required by the upward
normal coordinate `y` from the inclined plate to recover the `- 2 h_x \cot \theta` gravity-slope
term in `eqn:benney` (`article-arxiv.tex:199`) and `eqn:wr` (`article-arxiv.tex:213`). Both the
repaired physical formulation (`SatisfiesNavierStokes2D`) and printed formulation
(`SatisfiesPrintedNavierStokes2D`) are formalized.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2506_16987

/-! ### Dimensional and Dimensionless Film Parameters -/

/-- Dimensional physical and geometric parameters for a liquid film falling down an inclined
plane (`0 < θ < π / 2`), with positive density `ρ`, viscosity `μ`, surface tension `γ`,
gravitational acceleration `g`, Nusselt mean height `hN`, and domain length `LStar`. -/
@[ext]
structure DimensionalFilmParams where
  /-- Fluid density `ρ > 0`. -/
  ρ : ℝ
  /-- Dynamic viscosity `μ > 0`. -/
  μ : ℝ
  /-- Surface tension `γ > 0`. -/
  γ : ℝ
  /-- Gravitational acceleration `g > 0`. -/
  g : ℝ
  /-- Mean Nusselt film thickness `h_N > 0`. -/
  hN : ℝ
  /-- Dimensional periodic domain length `L^* > 0`. -/
  LStar : ℝ
  /-- Plane inclination angle `θ` from the horizontal (`0 < θ < π / 2`). -/
  θ : ℝ
  /-- Positivity of fluid density. -/
  ρ_pos : 0 < ρ
  /-- Positivity of dynamic viscosity. -/
  μ_pos : 0 < μ
  /-- Positivity of surface tension. -/
  γ_pos : 0 < γ
  /-- Positivity of gravitational acceleration. -/
  g_pos : 0 < g
  /-- Positivity of the Nusselt mean height. -/
  hN_pos : 0 < hN
  /-- Positivity of the dimensional domain length. -/
  LStar_pos : 0 < LStar
  /-- Positivity of the inclination angle. -/
  θ_pos : 0 < θ
  /-- Upper bound `θ < π / 2` on the inclination angle. -/
  θ_lt_pi_div_two : θ < Real.pi / 2

/-- Dimensionless parameters `(θ, L, Re, Ca)` governing a falling liquid film on an inclined
plane. -/
@[ext]
structure ThinFilmParams where
  /-- Plane inclination angle `0 < θ < π / 2`. -/
  θ : ℝ
  /-- Dimensionless periodic domain length `L > 0`. -/
  L : ℝ
  /-- Reynolds number `Re > 0`. -/
  Re : ℝ
  /-- Capillary number `Ca > 0`. -/
  Ca : ℝ
  /-- Positivity of the inclination angle. -/
  θ_pos : 0 < θ
  /-- Upper bound `θ < π / 2` on the inclination angle. -/
  θ_lt_pi_div_two : θ < Real.pi / 2
  /-- Positivity of the dimensionless domain length. -/
  L_pos : 0 < L
  /-- Positivity of the Reynolds number. -/
  re_pos : 0 < Re
  /-- Positivity of the capillary number. -/
  ca_pos : 0 < Ca

/-- Nusselt surface velocity scale `u_N = ρ g h_N^2 sin θ / (2 μ)` for dimensional film
parameters. -/
def DimensionalFilmParams.nusseltVelocity (D : DimensionalFilmParams) : ℝ :=
  D.ρ * D.g * D.hN ^ 2 * Real.sin D.θ / (2 * D.μ)

theorem DimensionalFilmParams.nusseltVelocity_def (D : DimensionalFilmParams) :
    D.nusseltVelocity = D.ρ * D.g * D.hN ^ 2 * Real.sin D.θ / (2 * D.μ) := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.nusseltVelocity_apply (D : DimensionalFilmParams) :
    D.nusseltVelocity = D.ρ * D.g * D.hN ^ 2 * Real.sin D.θ / (2 * D.μ) := by rfl

/-- Dimensionless periodic domain length `L = L^* / h_N`. -/
def DimensionalFilmParams.domainLength (D : DimensionalFilmParams) : ℝ :=
  D.LStar / D.hN

theorem DimensionalFilmParams.domainLength_def (D : DimensionalFilmParams) :
    D.domainLength = D.LStar / D.hN := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.domainLength_apply (D : DimensionalFilmParams) :
    D.domainLength = D.LStar / D.hN := by rfl

/-- Long-wave expansion parameter `ε = h_N / L^*`. -/
def DimensionalFilmParams.longWaveParam (D : DimensionalFilmParams) : ℝ :=
  D.hN / D.LStar

theorem DimensionalFilmParams.longWaveParam_def (D : DimensionalFilmParams) :
    D.longWaveParam = D.hN / D.LStar := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.longWaveParam_apply (D : DimensionalFilmParams) :
    D.longWaveParam = D.hN / D.LStar := by rfl

/-- Reynolds number `Re = ρ u_N h_N / μ` constructed from `DimensionalFilmParams`. -/
def DimensionalFilmParams.reynolds (D : DimensionalFilmParams) : ℝ :=
  D.ρ * D.nusseltVelocity * D.hN / D.μ

theorem DimensionalFilmParams.reynolds_def (D : DimensionalFilmParams) :
    D.reynolds = D.ρ * D.nusseltVelocity * D.hN / D.μ := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.reynolds_apply (D : DimensionalFilmParams) :
    D.reynolds = D.ρ * D.nusseltVelocity * D.hN / D.μ := by rfl

/-- Capillary number `Ca = μ u_N / γ` constructed from `DimensionalFilmParams`. -/
def DimensionalFilmParams.capillary (D : DimensionalFilmParams) : ℝ :=
  D.μ * D.nusseltVelocity / D.γ

theorem DimensionalFilmParams.capillary_def (D : DimensionalFilmParams) :
    D.capillary = D.μ * D.nusseltVelocity / D.γ := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.capillary_apply (D : DimensionalFilmParams) :
    D.capillary = D.μ * D.nusseltVelocity / D.γ := by rfl

/-- Positivity of `sin θ` on `0 < θ < π / 2` for dimensional parameters. -/
theorem DimensionalFilmParams.sin_θ_pos (D : DimensionalFilmParams) : 0 < Real.sin D.θ :=
  Real.sin_pos_of_pos_of_lt_pi D.θ_pos (D.θ_lt_pi_div_two.trans (by linarith [Real.pi_pos]))

/-- Positivity of the Nusselt surface velocity `u_N`. -/
theorem DimensionalFilmParams.nusseltVelocity_pos (D : DimensionalFilmParams) :
    0 < D.nusseltVelocity := by
  rw [D.nusseltVelocity_def]
  exact div_pos (mul_pos (mul_pos (mul_pos D.ρ_pos D.g_pos) (pow_pos D.hN_pos 2)) D.sin_θ_pos)
    (mul_pos two_pos D.μ_pos)

/-- Positivity of the dimensionless domain length `L = L^* / h_N`. -/
theorem DimensionalFilmParams.domainLength_pos (D : DimensionalFilmParams) :
    0 < D.domainLength :=
  div_pos D.LStar_pos D.hN_pos

/-- Positivity of the long-wave parameter `ε = h_N / L^*`. -/
theorem DimensionalFilmParams.longWaveParam_pos (D : DimensionalFilmParams) :
    0 < D.longWaveParam :=
  div_pos D.hN_pos D.LStar_pos

/-- Identity `ε = 1 / L` relating the long-wave parameter and dimensionless domain length. -/
theorem DimensionalFilmParams.longWaveParam_eq_inv_domainLength (D : DimensionalFilmParams) :
    D.longWaveParam = 1 / D.domainLength := by
  rw [D.longWaveParam_def, D.domainLength_def, one_div_div]

/-- Positivity of the Reynolds number `Re`. -/
theorem DimensionalFilmParams.reynolds_pos (D : DimensionalFilmParams) : 0 < D.reynolds := by
  rw [D.reynolds_def]
  exact div_pos (mul_pos (mul_pos D.ρ_pos D.nusseltVelocity_pos) D.hN_pos) D.μ_pos

/-- Positivity of the capillary number `Ca`. -/
theorem DimensionalFilmParams.capillary_pos (D : DimensionalFilmParams) : 0 < D.capillary := by
  rw [D.capillary_def]
  exact div_pos (mul_pos D.μ_pos D.nusseltVelocity_pos) D.γ_pos

/-- Closed-form expression `Re = ρ^2 g h_N^3 sin θ / (2 μ^2)`. -/
theorem DimensionalFilmParams.reynolds_eq_closedForm (D : DimensionalFilmParams) :
    D.reynolds = D.ρ ^ 2 * D.g * D.hN ^ 3 * Real.sin D.θ / (2 * D.μ ^ 2) := by
  rw [D.reynolds_def, D.nusseltVelocity_def]
  have hμ : D.μ ≠ 0 := D.μ_pos.ne'
  field_simp [hμ]

/-- Closed-form expression `Ca = ρ g h_N^2 sin θ / (2 γ)`. -/
theorem DimensionalFilmParams.capillary_eq_closedForm (D : DimensionalFilmParams) :
    D.capillary = D.ρ * D.g * D.hN ^ 2 * Real.sin D.θ / (2 * D.γ) := by
  rw [D.capillary_def, D.nusseltVelocity_def]
  have hμ : D.μ ≠ 0 := D.μ_pos.ne'
  have hγ : D.γ ≠ 0 := D.γ_pos.ne'
  field_simp [hμ, hγ]

/-- Positivity of `cot θ` for `0 < θ < π / 2`. -/
theorem ThinFilmParams.cot_pos (P : ThinFilmParams) : 0 < Real.cot P.θ := by
  rw [Real.cot_eq_cos_div_sin]
  have hsin : 0 < Real.sin P.θ :=
    Real.sin_pos_of_pos_of_lt_pi P.θ_pos (P.θ_lt_pi_div_two.trans (by linarith [Real.pi_pos]))
  have hcos : 0 < Real.cos P.θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ_pos, Real.pi_pos], P.θ_lt_pi_div_two⟩
  exact div_pos hcos hsin

/-- Nondimensionalize dimensional fluid and domain parameters into `ThinFilmParams`. -/
def DimensionalFilmParams.toThinFilmParams (D : DimensionalFilmParams) : ThinFilmParams where
  θ := D.θ
  L := D.domainLength
  Re := D.reynolds
  Ca := D.capillary
  θ_pos := D.θ_pos
  θ_lt_pi_div_two := D.θ_lt_pi_div_two
  L_pos := D.domainLength_pos
  re_pos := D.reynolds_pos
  ca_pos := D.capillary_pos

theorem DimensionalFilmParams.toThinFilmParams_def (D : DimensionalFilmParams) :
    D.toThinFilmParams =
      ⟨D.θ, D.domainLength, D.reynolds, D.capillary, D.θ_pos, D.θ_lt_pi_div_two,
        D.domainLength_pos, D.reynolds_pos, D.capillary_pos⟩ := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.toThinFilmParams_θ (D : DimensionalFilmParams) :
    D.toThinFilmParams.θ = D.θ := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.toThinFilmParams_L (D : DimensionalFilmParams) :
    D.toThinFilmParams.L = D.domainLength := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.toThinFilmParams_Re (D : DimensionalFilmParams) :
    D.toThinFilmParams.Re = D.reynolds := by rfl

@[simp, grind =]
theorem DimensionalFilmParams.toThinFilmParams_Ca (D : DimensionalFilmParams) :
    D.toThinFilmParams.Ca = D.capillary := by rfl

/-! ### 2D Incompressible Free-Boundary Navier–Stokes System and Exact Mass Conservation -/

/-- Down-slope volumetric flux `q(x, t) = ∫_0^{h(x, t)} u(x, y, t) dy`. -/
def downSlopeFlux (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..h x t, u x y t

theorem downSlopeFlux_def (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    downSlopeFlux h u x t = ∫ y in (0 : ℝ)..h x t, u x y t := by rfl

@[simp, grind =]
theorem downSlopeFlux_apply (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    downSlopeFlux h u x t = ∫ y in (0 : ℝ)..h x t, u x y t := by rfl

/-- Interior and boundary PDE conditions for the 2D incompressible free-boundary Navier–Stokes
system parameterized by the signed normal gravity factor `gravSign : ℝ` (`-1` for the physical
hydrostatic sign `-2 cot θ` and `+1` for the printed sign `+2 cot θ`). -/
def satisfiesNavierStokes2DSigned (gravSign : ℝ) (P : ThinFilmParams)
    (u v p : ℝ → ℝ → ℝ → ℝ) (h f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, 0 < h x t) ∧
  (∀ y t, Function.Periodic (fun x ↦ u x y t) P.L) ∧
  (∀ y t, Function.Periodic (fun x ↦ v x y t) P.L) ∧
  (∀ y t, Function.Periodic (fun x ↦ p x y t) P.L) ∧
  (∀ t, Function.Periodic (fun x ↦ h x t) P.L) ∧
  (∀ t, Function.Periodic (fun x ↦ f x t) P.L) ∧
  (∀ x y t, 0 ≤ y → y ≤ h x t →
    let ux := deriv (fun ξ ↦ u ξ y t) x
    let uy := deriv (fun η ↦ u x η t) y
    let ut := deriv (fun τ ↦ u x y τ) t
    let uxx := iteratedDeriv 2 (fun ξ ↦ u ξ y t) x
    let uyy := iteratedDeriv 2 (fun η ↦ u x η t) y
    let vx := deriv (fun ξ ↦ v ξ y t) x
    let vy := deriv (fun η ↦ v x η t) y
    let vt := deriv (fun τ ↦ v x y τ) t
    let vxx := iteratedDeriv 2 (fun ξ ↦ v ξ y t) x
    let vyy := iteratedDeriv 2 (fun η ↦ v x η t) y
    let px := deriv (fun ξ ↦ p ξ y t) x
    let py := deriv (fun η ↦ p x η t) y
    P.Re * (ut + u x y t * ux + v x y t * uy) = -px + 2 + uxx + uyy ∧
    P.Re * (vt + u x y t * vx + v x y t * vy) = -py + gravSign * (2 * Real.cot P.θ) + vxx + vyy ∧
    ux + vy = 0) ∧
  (∀ x t, u x 0 t = 0 ∧ v x 0 t = f x t) ∧
  (∀ x t,
    let hx := deriv (fun ξ ↦ h ξ t) x
    let hxx := iteratedDeriv 2 (fun ξ ↦ h ξ t) x
    let ht := deriv (fun τ ↦ h x τ) t
    let ux := deriv (fun ξ ↦ u ξ (h x t) t) x
    let uy := deriv (fun η ↦ u x η t) (h x t)
    let vx := deriv (fun ξ ↦ v ξ (h x t) t) x
    let vy := deriv (fun η ↦ v x η t) (h x t)
    (vx + uy) * (1 - hx ^ 2) + 2 * hx * (vy - ux) = 0 ∧
    p x (h x t) t - 2 * (vy + ux * hx ^ 2 - hx * (vx + uy)) / (1 + hx ^ 2) =
      -(1 / P.Ca) * (hxx / (1 + hx ^ 2) ^ ((3 : ℝ) / 2)) ∧
    ht = v x (h x t) t - u x (h x t) t * hx)

/-- Physical 2D incompressible free-boundary Navier–Stokes equations for a falling liquid film
with inclination `P.θ`, periodic domain `P.L`, Reynolds number `P.Re`, capillary number `P.Ca`,
and basal actuation `f`, using the hydrostatic normal momentum sign `-2 cot θ`. -/
def SatisfiesNavierStokes2D (P : ThinFilmParams) (u v p : ℝ → ℝ → ℝ → ℝ)
    (h f : ℝ → ℝ → ℝ) : Prop :=
  satisfiesNavierStokes2DSigned (-1) P u v p h f

theorem SatisfiesNavierStokes2D_def (P : ThinFilmParams) (u v p : ℝ → ℝ → ℝ → ℝ)
    (h f : ℝ → ℝ → ℝ) :
    SatisfiesNavierStokes2D P u v p h f ↔ satisfiesNavierStokes2DSigned (-1) P u v p h f := by
  change satisfiesNavierStokes2DSigned (-1) P u v p h f ↔ _
  exact Iff.rfl

/-- Printed 2D incompressible free-boundary Navier–Stokes equations from `article-arxiv.tex:143`
using `+2 cot θ` in the normal momentum equation. -/
def SatisfiesPrintedNavierStokes2D (P : ThinFilmParams) (u v p : ℝ → ℝ → ℝ → ℝ)
    (h f : ℝ → ℝ → ℝ) : Prop :=
  satisfiesNavierStokes2DSigned 1 P u v p h f

theorem SatisfiesPrintedNavierStokes2D_def (P : ThinFilmParams) (u v p : ℝ → ℝ → ℝ → ℝ)
    (h f : ℝ → ℝ → ℝ) :
    SatisfiesPrintedNavierStokes2D P u v p h f ↔ satisfiesNavierStokes2DSigned 1 P u v p h f := by
  change satisfiesNavierStokes2DSigned 1 P u v p h f ↔ _
  exact Iff.rfl

/-- Tangential Cauchy stress projection equivalence: for the Newtonian stress tensor
`σ = [[-p + 2 u_x, u_y + v_x], [u_y + v_x, -p + 2 v_y]]`, unit tangent
`t_vec = (1 + h_x^2)^{-1/2} (1, h_x)`, and outward unit normal
`n_vec = (1 + h_x^2)^{-1/2} (-h_x, 1)`, zero tangential traction `t_vec · (σ n_vec) = 0` holds if
and only if `(v_x + u_y) (1 - h_x^2) + 2 h_x (v_y - u_x) = 0`. -/
theorem tangential_stress_projection_iff (p ux uy vx vy hx : ℝ) :
    let scale := (1 + hx ^ 2) ^ (-(1 : ℝ) / 2)
    let tx := scale * 1
    let ty := scale * hx
    let nx := scale * (-hx)
    let ny := scale * 1
    let snx := (-p + 2 * ux) * nx + (uy + vx) * ny
    let sny := (uy + vx) * nx + (-p + 2 * vy) * ny
    tx * snx + ty * sny = 0 ↔ (vx + uy) * (1 - hx ^ 2) + 2 * hx * (vy - ux) = 0 := by
  dsimp only
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hne : (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hmul :
      ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2)) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2)) ≠ 0 :=
    mul_ne_zero hne hne
  have hid :
      (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1 *
          ((-p + 2 * ux) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx)) +
            (uy + vx) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1)) +
        (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * hx *
          ((uy + vx) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx)) +
            (-p + 2 * vy) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1)) =
      ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (1 + hx ^ 2) ^ (-(1 : ℝ) / 2)) *
        ((vx + uy) * (1 - hx ^ 2) + 2 * hx * (vy - ux)) := by
    ring
  rw [hid, mul_eq_zero, or_iff_right hmul]

/-- Normal Cauchy stress projection equivalence: for the Newtonian stress tensor `σ` and outward
unit normal `n_vec = (1 + h_x^2)^{-1/2} (-h_x, 1)`, the capillary jump condition
`n_vec · (σ n_vec) = Ca⁻¹ h_{xx} / (1 + h_x^2)^{3/2}` holds if and only if
`p - 2 (v_y + u_x h_x^2 - h_x (v_x + u_y)) / (1 + h_x^2) = -(1 / Ca) h_{xx} / (1 + h_x^2)^{3/2}`. -/
theorem normal_stress_projection_iff (Ca p ux uy vx vy hx hxx : ℝ) :
    let scale := (1 + hx ^ 2) ^ (-(1 : ℝ) / 2)
    let nx := scale * (-hx)
    let ny := scale * 1
    let snx := (-p + 2 * ux) * nx + (uy + vx) * ny
    let sny := (uy + vx) * nx + (-p + 2 * vy) * ny
    nx * snx + ny * sny = (1 / Ca) * (hxx / (1 + hx ^ 2) ^ ((3 : ℝ) / 2)) ↔
      p - 2 * (vy + ux * hx ^ 2 - hx * (vx + uy)) / (1 + hx ^ 2) =
        -(1 / Ca) * (hxx / (1 + hx ^ 2) ^ ((3 : ℝ) / 2)) := by
  dsimp only
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hne : 1 + hx ^ 2 ≠ 0 := hpos.ne'
  have hsq :
      (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) = (1 + hx ^ 2)⁻¹ := by
    rw [← Real.rpow_add hpos]
    norm_num [Real.rpow_neg_one]
  have hid :
      (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx) *
          ((-p + 2 * ux) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx)) +
            (uy + vx) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1)) +
        (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1 *
          ((uy + vx) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx)) +
            (-p + 2 * vy) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1)) =
      -(p - 2 * (vy + ux * hx ^ 2 - hx * (vx + uy)) / (1 + hx ^ 2)) := by
    calc
      (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx) *
            ((-p + 2 * ux) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx)) +
              (uy + vx) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1)) +
          (1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1 *
            ((uy + vx) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (-hx)) +
              (-p + 2 * vy) * ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * 1))
        = ((1 + hx ^ 2) ^ (-(1 : ℝ) / 2) * (1 + hx ^ 2) ^ (-(1 : ℝ) / 2)) *
            (-p * (1 + hx ^ 2) + 2 * (vy + ux * hx ^ 2 - hx * (vx + uy))) := by ring
      _ = (1 + hx ^ 2)⁻¹ * (-p * (1 + hx ^ 2) + 2 * (vy + ux * hx ^ 2 - hx * (vx + uy))) := by
        rw [hsq]
      _ = -(p - 2 * (vy + ux * hx ^ 2 - hx * (vx + uy)) / (1 + hx ^ 2)) := by
        field_simp [hne]
        ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- The Nusselt parabolic steady state `h = 1`, `u(x, y, t) = 2 y - y^2`, `v = 0`, `f = 0`,
`p(x, y, t) = 2 cot θ (1 - y)` solves the physical 2D free-boundary Navier–Stokes equations,
has surface velocity `1`, and has down-slope flux `2 / 3`. -/
theorem nusselt_satisfiesNavierStokes2D (P : ThinFilmParams) :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ 2 * y - y ^ 2
    let v : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let p : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ 2 * Real.cot P.θ * (1 - y)
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    SatisfiesNavierStokes2D P u v p h f ∧
      (∀ x t, u x 1 t = 1) ∧
      (∀ x t, downSlopeFlux h u x t = 2 / 3) := by
  dsimp only
  refine ⟨?_, fun _ _ ↦ by ring, fun x t ↦ ?_⟩
  · refine ⟨fun _ _ ↦ one_pos, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
    · intro x y t _ _
      have huyy : iteratedDeriv 2 (fun η : ℝ ↦ 2 * η - η ^ 2) y = -2 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hfun : deriv (fun η : ℝ ↦ 2 * η - η ^ 2) = fun η : ℝ ↦ 2 - 2 * η := by
          ext η
          have hd : HasDerivAt (fun η : ℝ ↦ 2 * η - η ^ 2) (2 * 1 - 2 * η ^ 1) η := by
            simpa [Pi.sub_def] using ((hasDerivAt_id η).const_mul (2 : ℝ)).sub
              ((hasDerivAt_id η).pow 2)
          rw [hd.deriv]
          ring
        rw [hfun]
        have hd2 : HasDerivAt (fun η : ℝ ↦ 2 - 2 * η) (0 - 2 * 1) y := by
          simpa [Pi.sub_def] using (hasDerivAt_const y (2 : ℝ)).sub
            ((hasDerivAt_id y).const_mul (2 : ℝ))
        rw [hd2.deriv]
        ring
      have hpy : deriv (fun η : ℝ ↦ 2 * Real.cot P.θ * (1 - η)) y = -(2 * Real.cot P.θ) := by
        have hder :
            HasDerivAt (fun η : ℝ ↦ 2 * Real.cot P.θ * (1 - η)) (-(2 * Real.cot P.θ)) y := by
          have hd : HasDerivAt (fun η : ℝ ↦ 2 * Real.cot P.θ * (1 - η))
              (2 * Real.cot P.θ * (0 - 1)) y := by
            simpa [Pi.sub_def] using ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).const_mul
              (2 * Real.cot P.θ)
          rw [show -(2 * Real.cot P.θ) = 2 * Real.cot P.θ * (0 - 1) by ring]
          exact hd
        exact hder.deriv
      have hzero : ∀ c : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ c) x = 0 := fun c ↦ by
        simp [iteratedDeriv_const]
      refine ⟨?_, ?_, ?_⟩
      · simp [huyy, hzero]
      · simp [hpy, hzero]
      · simp
    · intro x t
      simp
    · intro x t
      have huy1 : deriv (fun η : ℝ ↦ 2 * η - η ^ 2) 1 = 0 := by
        have hder : HasDerivAt (fun η : ℝ ↦ 2 * η - η ^ 2) ((2 : ℝ) * 1 - 2 * (1 : ℝ) ^ 1) 1 := by
          simpa [Pi.sub_def] using ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).sub
            ((hasDerivAt_id (1 : ℝ)).pow 2)
        rw [hder.deriv]
        ring
      have hzero2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
        simp [iteratedDeriv_const]
      simp [huy1, hzero2]
  · rw [downSlopeFlux_def]
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ 2 * y) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num

/-- The Nusselt steady state with negated hydrostatic pressure `p(x, y, t) = 2 cot θ (y - 1)`
satisfies the printed Navier–Stokes sign convention (`+2 cot θ`). -/
theorem nusselt_satisfiesPrintedNavierStokes2D (P : ThinFilmParams) :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ 2 * y - y ^ 2
    let v : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let p : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ 2 * Real.cot P.θ * (y - 1)
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    SatisfiesPrintedNavierStokes2D P u v p h f := by
  dsimp only
  refine ⟨fun _ _ ↦ one_pos, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x y t _ _
    have huyy : iteratedDeriv 2 (fun η : ℝ ↦ 2 * η - η ^ 2) y = -2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfun : deriv (fun η : ℝ ↦ 2 * η - η ^ 2) = fun η : ℝ ↦ 2 - 2 * η := by
        ext η
        have hd : HasDerivAt (fun η : ℝ ↦ 2 * η - η ^ 2) (2 * 1 - 2 * η ^ 1) η := by
          simpa [Pi.sub_def] using ((hasDerivAt_id η).const_mul (2 : ℝ)).sub
            ((hasDerivAt_id η).pow 2)
        rw [hd.deriv]
        ring
      rw [hfun]
      have hd2 : HasDerivAt (fun η : ℝ ↦ 2 - 2 * η) (0 - 2 * 1) y := by
        simpa [Pi.sub_def] using (hasDerivAt_const y (2 : ℝ)).sub
          ((hasDerivAt_id y).const_mul (2 : ℝ))
      rw [hd2.deriv]
      ring
    have hpy : deriv (fun η : ℝ ↦ 2 * Real.cot P.θ * (η - 1)) y = 2 * Real.cot P.θ := by
      have hder : HasDerivAt (fun η : ℝ ↦ 2 * Real.cot P.θ * (η - 1)) (2 * Real.cot P.θ) y := by
        have hd : HasDerivAt (fun η : ℝ ↦ 2 * Real.cot P.θ * (η - 1))
            (2 * Real.cot P.θ * (1 - 0)) y := by
          simpa [Pi.sub_def] using ((hasDerivAt_id y).sub
            (hasDerivAt_const y (1 : ℝ))).const_mul (2 * Real.cot P.θ)
        convert hd using 1
        ring
      exact hder.deriv
    have hzero : ∀ c : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ c) x = 0 := fun c ↦ by
      simp [iteratedDeriv_const]
    refine ⟨?_, ?_, ?_⟩
    · simp [huyy, hzero]
    · simp [hpy, hzero]
    · simp
  · intro x t
    simp
  · intro x t
    have huy1 : deriv (fun η : ℝ ↦ 2 * η - η ^ 2) 1 = 0 := by
      have hder : HasDerivAt (fun η : ℝ ↦ 2 * η - η ^ 2) ((2 : ℝ) * 1 - 2 * (1 : ℝ) ^ 1) 1 := by
        simpa [Pi.sub_def] using ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).sub
          ((hasDerivAt_id (1 : ℝ)).pow 2)
      rw [hder.deriv]
      ring
    have hzero2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
      simp [iteratedDeriv_const]
    simp [huy1, hzero2]

/-- Leibniz differentiation of `x ↦ ∫ y in 0..h x, u x y` for a `C¹` function `u : ℝ × ℝ → ℝ`
and a function `h` differentiable at `x₀`. -/
private lemma hasDerivAt_integral_upper_var {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hh : DifferentiableAt ℝ h x₀) :
    HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..h x, u x y)
      ((∫ y in (0 : ℝ)..h x₀, deriv (fun ξ ↦ u ξ y) x₀) + u x₀ (h x₀) * deriv h x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ u x y
  let b := h x₀
  have hF_contDiff : ContDiff ℝ 1 (Function.uncurry F) := hu
  have h_leib :
      HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..b, F x y)
        (∫ y in (0 : ℝ)..b, deriv (fun ξ ↦ F ξ y) x₀) x₀ := by
    have h_fderiv :=
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
        (E := ℝ) (H := ℝ) (f := F) (x₀ := x₀) (u := Set.univ) Filter.univ_mem (a := 0) (b := b)
        hF_contDiff.contDiffOn
    have h_deriv : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..b, F x y)
        ((∫ y in (0 : ℝ)..b, fderiv ℝ (fun x ↦ F x y) x₀) 1) x₀ :=
      h_fderiv.hasDerivAt
    have h_apply :
        (∫ y in (0 : ℝ)..b, fderiv ℝ (fun x ↦ F x y) x₀) 1 =
          ∫ y in (0 : ℝ)..b, fderiv ℝ (fun x ↦ F x y) x₀ 1 := by
      have hint : IntervalIntegrable (fun y ↦ fderiv ℝ (fun x ↦ F x y) x₀)
          MeasureTheory.volume 0 b := by
        have hcont_fd : Continuous (fun y : ℝ ↦ fderiv ℝ (fun x ↦ F x y) x₀) := by
          have h_eq :
              (fun y : ℝ ↦ fderiv ℝ (fun x ↦ F x y) x₀) =
                fun y ↦ (fderiv ℝ (Function.uncurry F) (x₀, y)).comp
                  (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
            ext y
            have h_pair : HasFDerivAt (fun x : ℝ ↦ (x, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x₀ :=
              (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y x₀)
            have h_comp :
                HasFDerivAt (Function.uncurry F ∘ fun x : ℝ ↦ (x, y))
                  ((fderiv ℝ (Function.uncurry F) (x₀, y)).comp
                    (ContinuousLinearMap.inl ℝ ℝ ℝ)) x₀ :=
              (hF_contDiff.differentiable one_ne_zero (x₀, y)).hasFDerivAt.comp x₀ h_pair
            exact congrArg (· (1 : ℝ)) h_comp.fderiv
          rw [h_eq]
          exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
            (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
            ((hF_contDiff.continuous_fderiv one_ne_zero).comp
              (continuous_const.prodMk continuous_id))
        exact hcont_fd.intervalIntegrable 0 b
      have h_uIoc :
          (∫ y in Set.uIoc 0 b, fderiv ℝ (fun x ↦ F x y) x₀) 1 =
            ∫ y in Set.uIoc 0 b, (fderiv ℝ (fun x ↦ F x y) x₀) 1 :=
        ContinuousLinearMap.integral_apply hint.def' 1
      simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
      split_ifs <;> simp [h_uIoc]
    convert h_deriv using 1
    rw [h_apply]
    refine intervalIntegral.integral_congr (fun y _ ↦ ?_)
    have h_diff : DifferentiableAt ℝ (fun ξ ↦ F ξ y) x₀ := by
      have hp : DifferentiableAt ℝ (fun ξ : ℝ ↦ (ξ, y)) x₀ :=
        ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y x₀)).differentiableAt
      exact (hF_contDiff.differentiable one_ne_zero (x₀, y)).comp x₀ hp
    exact (by simp [h_diff.hasDerivAt.hasFDerivAt.fderiv] :
      fderiv ℝ (fun x ↦ F x y) x₀ 1 = deriv (fun ξ ↦ F ξ y) x₀)
  have h_upper :
      HasDerivAt (fun x ↦ ∫ y in b..h x, u x y) (u x₀ b * deriv h x₀) x₀ := by
    have h_aux1 :
        HasDerivAt (fun z ↦ ∫ y in b..z, u x₀ y) (u x₀ b) b := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      · exact ((hu.continuous.comp
          (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter _ _)
      · exact (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    have h_upper_fixed :
        HasDerivAt (fun x ↦ ∫ y in b..h x, u x₀ y) (u x₀ b * deriv h x₀) x₀ :=
      h_aux1.comp x₀ hh.hasDerivAt
    have h_diff_cont :
        Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p) :=
      hu.continuous_fderiv one_ne_zero
    obtain ⟨U, hU_cpt, hU_mem⟩ := exists_compact_mem_nhds (x₀, b)
    have h_bdd : BddAbove ((fun p ↦ ‖fderiv ℝ (Function.uncurry u) p‖) '' U) :=
      (hU_cpt.image h_diff_cont.norm).bddAbove
    obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ U, ‖fderiv ℝ (Function.uncurry u) p‖ ≤ C := by
      refine ⟨sSup ((fun p ↦ ‖fderiv ℝ (Function.uncurry u) p‖) '' U), fun p hp ↦ ?_⟩
      exact le_csSup h_bdd (Set.mem_image_of_mem _ hp)
    have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_of_mem_nhds hU_mem))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_mem
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    have h_sub :
        ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball b δ, (x, y) ∈ Metric.ball (x₀, b) r := by
      intro x hx y hy
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hx' : dist x x₀ < δ := Metric.mem_ball.mp hx
      have hy' : dist y b < δ := Metric.mem_ball.mp hy
      exact ⟨hx'.trans (half_lt_self hr_pos), hy'.trans (half_lt_self hr_pos)⟩
    have h_hx_tend : Filter.Tendsto h (𝓝 x₀) (𝓝 b) := hh.continuousAt.tendsto
    have h_ev_ball : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ δ ∧ h x ∈ Metric.ball b δ :=
      Filter.Eventually.and (Metric.ball_mem_nhds x₀ hδ_pos)
        (h_hx_tend (Metric.ball_mem_nhds b hδ_pos))
    have h_bound_diff :
        ∀ᶠ x in 𝓝 x₀, ‖(∫ y in b..h x, (u x y - u x₀ y))‖ ≤
          (C * ‖x - x₀‖) * |h x - b| := by
      filter_upwards [h_ev_ball] with x hx
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy ↦ ?_)
      have hy_ball : y ∈ Metric.ball b δ := by
        rw [Set.uIoc_eq_union] at hy
        rw [Metric.mem_ball, Real.dist_eq]
        rcases hy with hy | hy
        · have hy1 : b < y := hy.1
          have hy2 : y ≤ h x := hy.2
          have hbx : |h x - b| < δ := by simpa [Real.dist_eq] using hx.2
          rw [abs_of_pos (sub_pos.mpr hy1)]
          exact lt_of_le_of_lt (by linarith) (abs_lt.mp hbx).2
        · have hy1 : h x < y := hy.1
          have hy2 : y ≤ b := hy.2
          have hbx : |h x - b| < δ := by simpa [Real.dist_eq] using hx.2
          rw [abs_of_nonpos (sub_nonpos.mpr hy2)]
          linarith [(abs_lt.mp hbx).1]
      have h_mvt : ‖u x y - u x₀ y‖ ≤ C * ‖x - x₀‖ := by
        have h_diff_seg :
            ∀ ξ ∈ Set.Icc (min x x₀) (max x x₀),
              DifferentiableAt ℝ (fun ζ ↦ u ζ y) ξ := fun ξ _ ↦ by
          have hp : DifferentiableAt ℝ (fun ζ : ℝ ↦ (ζ, y)) ξ :=
            ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const y ξ)).differentiableAt
          exact (hu.differentiable one_ne_zero (ξ, y)).comp ξ hp
        have h_bound_seg :
            ∀ ξ ∈ Set.Icc (min x x₀) (max x x₀),
              ‖deriv (fun ζ ↦ u ζ y) ξ‖ ≤ C := fun ξ hξ ↦ by
          have hξ_ball : ξ ∈ Metric.ball x₀ δ := by
            rw [Metric.mem_ball, Real.dist_eq]
            have hx_ball : |x - x₀| < δ := by simpa [Real.dist_eq] using hx.1
            have hmin : x₀ - δ < min x x₀ :=
              lt_min (by linarith [(abs_lt.mp hx_ball).1]) (by linarith)
            have hmax : max x x₀ < x₀ + δ :=
              max_lt (by linarith [(abs_lt.mp hx_ball).2]) (by linarith)
            exact abs_lt.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          have hxy_ball : (ξ, y) ∈ Metric.ball (x₀, b) r := h_sub ξ hξ_ball y hy_ball
          have h_fderiv_u :
              deriv (fun ζ ↦ u ζ y) ξ =
                fderiv ℝ (Function.uncurry u) (ξ, y) (1, 0) := by
            have h_pair : HasFDerivAt (fun ζ : ℝ ↦ (ζ, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) ξ :=
              (hasFDerivAt_id ξ).prodMk (hasFDerivAt_const y ξ)
            have h_comp :
                HasFDerivAt (Function.uncurry u ∘ fun ζ : ℝ ↦ (ζ, y))
                  ((fderiv ℝ (Function.uncurry u) (ξ, y)).comp
                    (ContinuousLinearMap.inl ℝ ℝ ℝ)) ξ :=
              (hu.differentiable one_ne_zero (ξ, y)).hasFDerivAt.comp ξ h_pair
            change deriv (Function.uncurry u ∘ fun ζ : ℝ ↦ (ζ, y)) ξ =
              fderiv ℝ (Function.uncurry u) (ξ, y) (1, 0)
            simpa using h_comp.hasDerivAt.deriv
          rw [h_fderiv_u]
          calc
            ‖fderiv ℝ (Function.uncurry u) (ξ, y) (1, 0)‖
                ≤ ‖fderiv ℝ (Function.uncurry u) (ξ, y)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (Function.uncurry u) (ξ, y)‖ := by simp [Prod.norm_def]
            _ ≤ C := hC (ξ, y) (hr_ball hxy_ball)
        have h_mvt_app := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun ζ ↦ u ζ y)
          (s := Set.Icc (min x x₀) (max x x₀))
          (fun ξ hξ ↦ h_diff_seg ξ hξ)
          h_bound_seg (convex_Icc (min x x₀) (max x x₀))
          (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
          (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
        simpa [Real.norm_eq_abs] using h_mvt_app
      exact h_mvt
    have h_o_diff :
        (fun x ↦ ∫ y in b..h x, (u x y - u x₀ y)) =o[𝓝 x₀] (fun x ↦ x - x₀) := by
      have h_o_h : (fun x ↦ |h x - b|) =o[𝓝 x₀] (fun _ ↦ (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff]
        have ht : Filter.Tendsto (fun x ↦ |h x - b|) (𝓝 x₀) (𝓝 |h x₀ - b|) :=
          (hh.continuousAt.sub continuousAt_const).abs.tendsto
        simpa [b] using ht
      have h_o_norm : (fun x ↦ (C * ‖x - x₀‖) * |h x - b|) =o[𝓝 x₀] (fun x ↦ x - x₀) := by
        have h1 : (fun x ↦ C * ‖x - x₀‖) =O[𝓝 x₀] (fun x ↦ x - x₀) :=
          (Asymptotics.isBigO_refl (fun x ↦ x - x₀) (𝓝 x₀)).norm_left.const_mul_left C
        simpa [mul_assoc] using h1.mul_isLittleO h_o_h
      have h_bigO :
          (fun x ↦ ∫ y in b..h x, (u x y - u x₀ y)) =O[𝓝 x₀]
            (fun x ↦ (C * ‖x - x₀‖) * |h x - b|) := by
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [h_bound_diff] with x hx
        simpa [Real.norm_eq_abs, one_mul, abs_of_nonneg hC_nonneg] using hx
      exact h_bigO.trans_isLittleO h_o_norm
    have h_zero_diff :
        HasDerivAt (fun x ↦ ∫ y in b..h x, (u x y - u x₀ y)) 0 x₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [b] using h_o_diff
    have h_eq :
        (fun x ↦ ∫ y in b..h x, u x y) =
          fun x ↦ (∫ y in b..h x, (u x y - u x₀ y)) + ∫ y in b..h x, u x₀ y := by
      ext x
      have hi1 : IntervalIntegrable (fun y ↦ u x y) MeasureTheory.volume b (h x) :=
        (hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y ↦ u x₀ y) MeasureTheory.volume b (h x) :=
        (hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi1 hi2]
      ring
    rw [h_eq]
    simpa [Pi.add_def] using h_zero_diff.add h_upper_fixed
  have h_split :
      (fun x ↦ ∫ y in (0 : ℝ)..h x, u x y) =
        fun x ↦ (∫ y in (0 : ℝ)..b, u x y) + ∫ y in b..h x, u x y := by
    ext x
    have hi1 : IntervalIntegrable (fun y ↦ u x y) MeasureTheory.volume 0 b :=
      (hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y ↦ u x y) MeasureTheory.volume b (h x) :=
      (hu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  rw [h_split]
  exact h_leib.add h_upper

/-- Exact 1D integrated mass conservation (`eqn:conservation`): if `(x, y) ↦ (u x y t, v x y t)`
is `C¹`, `h` is differentiable in `x` at `x₀` and in `t` at `t`, and the continuity equation
`u_x + v_y = 0`, basal condition `v(x₀, 0, t) = f(x₀, t)`, and kinematic boundary condition
`h_t = v - u h_x` at `y = h(x₀, t)` hold, then `h_t + q_x = f` at `(x₀, t)`. -/
theorem mass_conservation_of_continuity_base_kinematic
    {u v : ℝ → ℝ → ℝ → ℝ} {h f : ℝ → ℝ → ℝ} (x₀ t : ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry (fun x y ↦ u x y t)))
    (hv : ContDiff ℝ 1 (Function.uncurry (fun x y ↦ v x y t)))
    (hhx : DifferentiableAt ℝ (fun x ↦ h x t) x₀)
    (hcont : ∀ y ∈ Set.uIcc (0 : ℝ) (h x₀ t),
      deriv (fun ξ ↦ u ξ y t) x₀ + deriv (fun η ↦ v x₀ η t) y = 0)
    (hbase : v x₀ 0 t = f x₀ t)
    (hkin : deriv (fun τ ↦ h x₀ τ) t =
      v x₀ (h x₀ t) t - u x₀ (h x₀ t) t * deriv (fun x ↦ h x t) x₀) :
    deriv (fun τ ↦ h x₀ τ) t + deriv (fun x ↦ downSlopeFlux h u x t) x₀ = f x₀ t := by
  have hflux :
      deriv (fun x ↦ downSlopeFlux h u x t) x₀ =
        (∫ y in (0 : ℝ)..h x₀ t, deriv (fun ξ ↦ u ξ y t) x₀) +
          u x₀ (h x₀ t) t * deriv (fun x ↦ h x t) x₀ := by
    have hd := hasDerivAt_integral_upper_var (u := fun x y ↦ u x y t) (h := fun x ↦ h x t) hu hhx
    simpa [downSlopeFlux] using hd.deriv
  have hint_cont :
      ∫ y in (0 : ℝ)..h x₀ t, deriv (fun ξ ↦ u ξ y t) x₀ =
        -(∫ y in (0 : ℝ)..h x₀ t, deriv (fun η ↦ v x₀ η t) y) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun y hy ↦ ?_)
    have hxy := hcont y hy
    linarith
  have hv_ftc :
      ∫ y in (0 : ℝ)..h x₀ t, deriv (fun η ↦ v x₀ η t) y =
        v x₀ (h x₀ t) t - v x₀ 0 t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η ↦ v x₀ η t)
      (f' := fun η ↦ deriv (fun η ↦ v x₀ η t) η) ?_ ?_
    · intro y _
      have hp : DifferentiableAt ℝ (fun η : ℝ ↦ (x₀, η)) y :=
        ((hasFDerivAt_const x₀ y).prodMk (hasFDerivAt_id y)).differentiableAt
      exact ((hv.differentiable one_ne_zero (x₀, y)).comp y hp).hasDerivAt
    · have hv_der_cont : Continuous (fun y ↦ deriv (fun η ↦ v x₀ η t) y) := by
        have h_eq :
            (fun y ↦ deriv (fun η ↦ v x₀ η t) y) =
              fun y ↦ fderiv ℝ (Function.uncurry (fun x η ↦ v x η t)) (x₀, y) (0, 1) := by
          ext y
          have h_comp :
              HasFDerivAt (fun η : ℝ ↦ v x₀ η t)
                ((fderiv ℝ (Function.uncurry (fun x η ↦ v x η t)) (x₀, y)).comp
                  (ContinuousLinearMap.inr ℝ ℝ ℝ)) y :=
            (hv.differentiable one_ne_zero (x₀, y)).hasFDerivAt.comp y
              ((hasFDerivAt_const x₀ y).prodMk (hasFDerivAt_id y))
          simpa using h_comp.hasDerivAt.deriv
        rw [h_eq]
        exact ((hv.continuous_fderiv one_ne_zero).comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const
      exact hv_der_cont.intervalIntegrable _ _
  rw [hkin, hflux, hint_cont, hv_ftc, hbase]
  ring

end Papers.arxiv_2506_16987
