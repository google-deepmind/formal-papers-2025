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
public import Papers.arxiv_2506_16987.NavierStokesFilm

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Forced Benney and Weighted-Residual Thin-Film PDE Models

This module formalizes Sections 2.2–2.3 (`sub:benney`, `sub:weighted_residual`, equations
`(2.14)`–`(2.15)`) of Oscar Holroyd, Radu Cimpeanu, and Susana N. Gomes, *Non-linear estimators
for the observation and stabilisation of falling liquid films* (`arXiv:2506.16987v1`), in Lean
with standard Lean axioms.

## Main declarations

- `benneyHydrostaticFlux`, `benneyFlux`, `benneyRHS`: forced Benney flux closure `Q(h, f)` and
  evolution operator (`eqn:benney`).
- `wrVelocityProfile`, `weightedResidualRHS`: quadratic weighted-residual horizontal velocity
  profile and forced weighted-residual flux evolution operator (`eqn:wr`).
- `nusselt_benney`, `nusselt_weightedResidual`: Nusselt steady state `(h = 1, q = 2/3, f = 0)`.
- `benney_inertia_integral_derivation`, `wr_galerkin_integral_derivation`: exact vertical
  integration recovering the Benney inertial coefficients `(8/15, -2/3)` and weighted-residual
  rational coefficients `(2/5, 18/35, -34/35, 1/5)`.
- `lubrication_flux_of_normal_pressure_sign`, `lubrication_flux_discrepancy_witness`: lubrication
  derivation and smooth positive periodic counterexample witnessing the normal-gravity sign
  discrepancy in `article-arxiv.tex:143` (`eqn:momentum2`).
- `ThinFilmParams.withRe`, `tendsto_weightedResidualRHS_re_zero`, `tendsto_benneyFlux_re_zero`,
  `tendsto_benneyFlux_sub_weightedResidualRHS_re_zero`, `weightedResidualRHS_re_zero`,
  `weightedResidualRHS_longWave_consistency`: genuine `Re → 0⁺` asymptotic limits and first-order
  long-wave consistency between the weighted-residual and Benney models.

## Source correspondence (`article-arxiv.tex`, Sections 2.2–2.3, lines 191–224)

- `sub:benney` (equation `(2.14)`): `benneyHydrostaticFlux`, `benneyFlux`, `benneyRHS`,
  `nusselt_benney`, `benney_inertia_integral_derivation`, `tendsto_benneyFlux_re_zero`.
- `sub:weighted_residual` (equation `(2.15)`): `wrVelocityProfile`, `weightedResidualRHS`,
  `nusselt_weightedResidual`, `wrVelocityProfile_properties`, `wr_galerkin_integral_derivation`,
  `tendsto_weightedResidualRHS_re_zero`, `weightedResidualRHS_re_zero`,
  `weightedResidualRHS_longWave_consistency`.

## Formalization Notes

In `article-arxiv.tex:143` (`eqn:momentum2`), the normal momentum equation is printed with
`+ 2 \cot \theta` rather than the physical hydrostatic `- 2 \cot \theta`. Theorem
`lubrication_flux_discrepancy_witness` constructs the smooth positive `L`-periodic interface
`h(x) = 1 + (1/4) sin(2π x / L)` showing that the resulting lubrication fluxes strictly differ.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2506_16987

/-! ### Forced Benney and Weighted-Residual Equations -/

/-- Hydrostatic/capillary flux contribution in both the Benney and weighted-residual models:
`(h(x)^3 / 3) * (2 - 2 h_x(x) cot θ + h_{xxx}(x) / Ca)`. -/
def benneyHydrostaticFlux (P : ThinFilmParams) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (h x ^ 3 / 3) * (2 - 2 * deriv h x * Real.cot P.θ + iteratedDeriv 3 h x / P.Ca)

theorem benneyHydrostaticFlux_def (P : ThinFilmParams) (h : ℝ → ℝ) (x : ℝ) :
    benneyHydrostaticFlux P h x =
      (h x ^ 3 / 3) * (2 - 2 * deriv h x * Real.cot P.θ + iteratedDeriv 3 h x / P.Ca) := by rfl

@[simp, grind =]
theorem benneyHydrostaticFlux_apply (P : ThinFilmParams) (h : ℝ → ℝ) (x : ℝ) :
    benneyHydrostaticFlux P h x =
      (h x ^ 3 / 3) * (2 - 2 * deriv h x * Real.cot P.θ + iteratedDeriv 3 h x / P.Ca) := by rfl

/-- Total forced Benney flux closure
`Q(h, f) = benneyHydrostaticFlux + Re (8 h^6 h_x / 15 - 2 h^4 f / 3)`. -/
def benneyFlux (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) : ℝ :=
  benneyHydrostaticFlux P h x + P.Re * (8 * h x ^ 6 * deriv h x / 15 - 2 * h x ^ 4 * f x / 3)

theorem benneyFlux_def (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) :
    benneyFlux P h f x =
      benneyHydrostaticFlux P h x +
        P.Re * (8 * h x ^ 6 * deriv h x / 15 - 2 * h x ^ 4 * f x / 3) :=
  by rfl

@[simp, grind =]
theorem benneyFlux_apply (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) :
    benneyFlux P h f x =
      benneyHydrostaticFlux P h x +
        P.Re * (8 * h x ^ 6 * deriv h x / 15 - 2 * h x ^ 4 * f x / 3) :=
  by rfl

/-- Right-hand side of the forced Benney PDE (`eqn:benney`):
`h_t = - ∂_x (benneyFlux P h f) + f`. -/
def benneyRHS (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (benneyFlux P h f) x + f x

theorem benneyRHS_def (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) :
    benneyRHS P h f x = -deriv (benneyFlux P h f) x + f x := by rfl

@[simp, grind =]
theorem benneyRHS_apply (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) :
    benneyRHS P h f x = -deriv (benneyFlux P h f) x + f x := by rfl

/-- Right-hand side of the forced weighted-residual flux evolution equation (`eqn:wr`), where
`(2 Re / 5) h^2 q_t + q = weightedResidualRHS P h q f`. -/
def weightedResidualRHS (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) : ℝ :=
  benneyHydrostaticFlux P h x +
    P.Re * (18 * q x ^ 2 * deriv h x / 35 - 34 * h x * q x * deriv q x / 35 + h x * q x * f x / 5)

theorem weightedResidualRHS_def (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) :
    weightedResidualRHS P h q f x =
      benneyHydrostaticFlux P h x +
        P.Re *
          (18 * q x ^ 2 * deriv h x / 35 - 34 * h x * q x * deriv q x / 35 +
            h x * q x * f x / 5) :=
  by rfl

@[simp, grind =]
theorem weightedResidualRHS_apply (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) :
    weightedResidualRHS P h q f x =
      benneyHydrostaticFlux P h x +
        P.Re *
          (18 * q x ^ 2 * deriv h x / 35 - 34 * h x * q x * deriv q x / 35 +
            h x * q x * f x / 5) :=
  by rfl

/-- Nusselt steady state `(h = 1, q = 2 / 3, f = 0)` on the forced Benney equation:
`benneyFlux = 2 / 3` and `benneyRHS = 0`. -/
theorem nusselt_benney (P : ThinFilmParams) (x : ℝ) :
    benneyFlux P (fun _ ↦ 1) (fun _ ↦ 0) x = 2 / 3 ∧
      benneyRHS P (fun _ ↦ 1) (fun _ ↦ 0) x = 0 := by
  have hflux : benneyFlux P (fun _ ↦ 1) (fun _ ↦ 0) = fun _ ↦ (2 / 3 : ℝ) := by
    ext ξ
    simp [benneyFlux_apply, benneyHydrostaticFlux_apply, iteratedDeriv_const]
    ring
  refine ⟨congrFun hflux x, ?_⟩
  rw [benneyRHS_apply, hflux, deriv_const]
  ring

/-- Nusselt steady state `(h = 1, q = 2 / 3, f = 0)` on the forced weighted-residual flux equation:
`weightedResidualRHS P (fun _ ↦ 1) (fun _ ↦ 2 / 3) (fun _ ↦ 0) x = 2 / 3`. -/
theorem nusselt_weightedResidual (P : ThinFilmParams) (x : ℝ) :
    weightedResidualRHS P (fun _ ↦ 1) (fun _ ↦ 2 / 3) (fun _ ↦ 0) x = 2 / 3 := by
  simp only [weightedResidualRHS_apply, benneyHydrostaticFlux_apply, deriv_const',
    iteratedDeriv_const]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  ring

/-- Long-wave inertial integral derivation for `benneyFlux`: integrating
`-Re * (H y - y^2 / 2) * (2 H_t y + u_0(y) (2 H_x y) + v_0(y) (2 H - 2 y))` over `y ∈ 0..H`
with `u_0(y) = 2 H y - y^2`, `v_0(y) = F - H_x y^2`, and `H_t = -2 H^2 H_x + F` yields
`Re (8 H^6 H_x / 15 - 2 H^4 F / 3)`. -/
theorem benney_inertia_integral_derivation (Re H Hx F : ℝ) :
    let Ht := -2 * H ^ 2 * Hx + F
    let u₀ : ℝ → ℝ := fun y ↦ 2 * H * y - y ^ 2
    let v₀ : ℝ → ℝ := fun y ↦ F - Hx * y ^ 2
    (∫ y in (0 : ℝ)..H, -Re * (H * y - y ^ 2 / 2) *
      (2 * Ht * y + u₀ y * (2 * Hx * y) + v₀ y * (2 * H - 2 * y))) =
      Re * (8 * H ^ 6 * Hx / 15 - 2 * H ^ 4 * F / 3) := by
  dsimp only
  set Ht := -2 * H ^ 2 * Hx + F
  set a1 : ℝ := -2 * Re * H ^ 2 * F
  set a2 : ℝ := -2 * Re * H * Ht + 3 * Re * H * F
  set a3 : ℝ := Re * Ht - Re * F - 2 * Re * H ^ 2 * Hx
  set a4 : ℝ := Re * H * Hx
  have hpoly :
      (fun y : ℝ ↦ -Re * (H * y - y ^ 2 / 2) *
        (2 * Ht * y + (2 * H * y - y ^ 2) * (2 * Hx * y) + (F - Hx * y ^ 2) * (2 * H - 2 * y))) =
        fun y : ℝ ↦ a1 * y ^ 1 + a2 * y ^ 2 + a3 * y ^ 3 + a4 * y ^ 4 := by
    ext y
    simp only [a1, a2, a3, a4]
    ring
  rw [hpoly]
  have hint : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ ↦ y ^ k) MeasureTheory.volume 0 H :=
    fun k ↦ (continuous_pow k).intervalIntegrable 0 H
  rw [intervalIntegral.integral_add
      (((hint 1).const_mul _).add ((hint 2).const_mul _) |>.add ((hint 3).const_mul _))
      ((hint 4).const_mul _),
    intervalIntegral.integral_add (((hint 1).const_mul _).add ((hint 2).const_mul _))
      ((hint 3).const_mul _),
    intervalIntegral.integral_add ((hint 1).const_mul _) ((hint 2).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, a1, a2, a3, a4, Ht]
  ring

/-- Quadratic weighted-residual horizontal velocity profile
`u_wr(h, q, y) = (3 q / h^3) (h y - y^2 / 2)`. -/
def wrVelocityProfile (h q y : ℝ) : ℝ :=
  (3 * q / h ^ 3) * (h * y - y ^ 2 / 2)

theorem wrVelocityProfile_def (h q y : ℝ) :
    wrVelocityProfile h q y = (3 * q / h ^ 3) * (h * y - y ^ 2 / 2) := by rfl

@[simp, grind =]
theorem wrVelocityProfile_apply (h q y : ℝ) :
    wrVelocityProfile h q y = (3 * q / h ^ 3) * (h * y - y ^ 2 / 2) := by rfl

/-- Boundary and flux normalization properties of the weighted-residual velocity profile `u_wr`:
no-slip at `y = 0`, zero shear at `y = h`, and vertical integral equal to `q` when `h ≠ 0`. -/
theorem wrVelocityProfile_properties {h q : ℝ} (hh : h ≠ 0) :
    wrVelocityProfile h q 0 = 0 ∧
      deriv (wrVelocityProfile h q) h = 0 ∧
      ∫ y in (0 : ℝ)..h, wrVelocityProfile h q y = q := by
  refine ⟨by simp, ?_, ?_⟩
  · have hder : HasDerivAt (wrVelocityProfile h q) ((3 * q / h ^ 3) * (h * 1 - 2 * h / 2)) h := by
      have hid := hasDerivAt_id h
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * h / 2) h := by
        simpa using (hid.pow 2).div_const (2 : ℝ)
      have hlin : HasDerivAt (fun y : ℝ ↦ h * y - y ^ 2 / 2) (h * 1 - 2 * h / 2) h := by
        simpa [Pi.sub_def] using (hid.const_mul h).sub hsq
      exact hlin.const_mul (3 * q / h ^ 3)
    rw [hder.deriv]
    ring
  · have hi1 : IntervalIntegrable (fun y : ℝ ↦ h * y) MeasureTheory.volume 0 h :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 h
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 / 2) MeasureTheory.volume 0 h :=
      ((continuous_pow 2).div_const 2).intervalIntegrable 0 h
    rw [show (fun y ↦ wrVelocityProfile h q y) = fun y ↦ (3 * q / h ^ 3) * (h * y - y ^ 2 / 2) from
      rfl]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id,
      integral_pow]
    field_simp [hh]
    ring

/-- Galerkin weighted-residual integral derivation recovering all rational coefficients
`(2/5, 18/35, -34/35, 1/5)` of `eqn:wr`: integrating
`(h y - y^2 / 2) * Re * (u_t + u u_x + v u_y)` over `y ∈ 0..h` for the parabolic profile
`u(x, y, t) = (3 q / h^3) (h y - y^2 / 2)` and continuity vertical velocity
`v = f - ∫_0^y u_x dη` with `h_t = f - q_x` equals
`(2 Re / 5) h^2 q_t - Re (18 q^2 h_x / 35 - 34 h q q_x / 35 + h q f / 5)`. -/
theorem wr_galerkin_integral_derivation {Re h q hx qx qt f : ℝ} (hh : h ≠ 0) :
    let ht := f - qx
    let u : ℝ → ℝ := fun y ↦ (3 * q / h ^ 3) * (h * y - y ^ 2 / 2)
    let uy : ℝ → ℝ := fun y ↦ (3 * q / h ^ 3) * (h - y)
    let ux : ℝ → ℝ := fun y ↦
      (3 * qx / h ^ 3 - 9 * q * hx / h ^ 4) * (h * y - y ^ 2 / 2) + (3 * q / h ^ 3) * (hx * y)
    let ut : ℝ → ℝ := fun y ↦
      (3 * qt / h ^ 3 - 9 * q * ht / h ^ 4) * (h * y - y ^ 2 / 2) + (3 * q / h ^ 3) * (ht * y)
    let v : ℝ → ℝ := fun y ↦
      f - ((3 * qx / h ^ 3 - 9 * q * hx / h ^ 4) * (h * y ^ 2 / 2 - y ^ 3 / 6) +
        (3 * q / h ^ 3) * (hx * y ^ 2 / 2))
    (∫ y in (0 : ℝ)..h, (h * y - y ^ 2 / 2) * Re * (ut y + u y * ux y + v y * uy y)) =
      (2 * Re / 5) * h ^ 2 * qt -
        Re * (18 * q ^ 2 * hx / 35 - 34 * h * q * qx / 35 + h * q * f / 5) := by
  dsimp only
  set c1 : ℝ := (3 * f * q * Re) / h
  set c2 : ℝ := (-21 / 2 * f * q * Re) / h ^ 2 + (6 * q * qx * Re) / h ^ 2 + (3 * qt * Re) / h
  set c3 : ℝ := (-9 * q ^ 2 * hx * Re) / h ^ 4 + (9 * f * q * Re) / h ^ 3 -
    (3 * q * qx * Re) / h ^ 3 - (3 * qt * Re) / h ^ 2
  set c4 : ℝ := (27 / 2 * q ^ 2 * hx * Re) / h ^ 5 - (9 / 4 * f * q * Re) / h ^ 4 -
    (3 * q * qx * Re) / h ^ 4 + (3 / 4 * qt * Re) / h ^ 3
  set c5 : ℝ := (-27 / 4 * q ^ 2 * hx * Re) / h ^ 6 + (9 / 4 * q * qx * Re) / h ^ 5
  set c6 : ℝ := (9 / 8 * q ^ 2 * hx * Re) / h ^ 7 - (3 / 8 * q * qx * Re) / h ^ 6
  have hpoly :
      (fun y : ℝ ↦ (h * y - y ^ 2 / 2) * Re *
        (((3 * qt / h ^ 3 - 9 * q * (f - qx) / h ^ 4) * (h * y - y ^ 2 / 2) +
            (3 * q / h ^ 3) * ((f - qx) * y)) +
          ((3 * q / h ^ 3) * (h * y - y ^ 2 / 2)) *
            ((3 * qx / h ^ 3 - 9 * q * hx / h ^ 4) * (h * y - y ^ 2 / 2) +
              (3 * q / h ^ 3) * (hx * y)) +
          (f - ((3 * qx / h ^ 3 - 9 * q * hx / h ^ 4) * (h * y ^ 2 / 2 - y ^ 3 / 6) +
            (3 * q / h ^ 3) * (hx * y ^ 2 / 2))) * ((3 * q / h ^ 3) * (h - y)))) =
        fun y : ℝ ↦
          c1 * y ^ 1 + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5 + c6 * y ^ 6 := by
    ext y
    simp only [c1, c2, c3, c4, c5, c6]
    field_simp [hh]
    ring
  rw [hpoly]
  have hint : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ ↦ y ^ k) MeasureTheory.volume 0 h :=
    fun k ↦ (continuous_pow k).intervalIntegrable 0 h
  rw [intervalIntegral.integral_add
      ((((((hint 1).const_mul _).add ((hint 2).const_mul _)).add ((hint 3).const_mul _)).add
        ((hint 4).const_mul _)).add ((hint 5).const_mul _)) ((hint 6).const_mul _),
    intervalIntegral.integral_add
      (((((hint 1).const_mul _).add ((hint 2).const_mul _)).add ((hint 3).const_mul _)).add
        ((hint 4).const_mul _)) ((hint 5).const_mul _),
    intervalIntegral.integral_add
      ((((hint 1).const_mul _).add ((hint 2).const_mul _)).add ((hint 3).const_mul _))
      ((hint 4).const_mul _),
    intervalIntegral.integral_add (((hint 1).const_mul _).add ((hint 2).const_mul _))
      ((hint 3).const_mul _),
    intervalIntegral.integral_add ((hint 1).const_mul _) ((hint 2).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, c1, c2, c3, c4, c5, c6]
  field_simp [hh]
  ring

/-! ### Lubrication Sign Discrepancy Witness (`eqn:momentum2`) and Asymptotic Consistency -/

/-- Integrating the horizontal momentum balance `u_{yy} = p_x - 2` on `y ∈ [0, h(x)]` with
no-slip `u(x, 0) = 0`, zero interfacial shear `u_y(x, h(x)) = 0`, and capillary normal stress
`p(x, h(x)) = -Ca⁻¹ h_{xx}(x)` yields `(h^3 / 3) (2 - 2 h_x cot θ + h_{xxx} / Ca)`
under the physical normal momentum balance `p_y = -2 cot θ`, whereas the printed `p_y = +2 cot θ`
yields `(h^3 / 3) (2 + 2 h_x cot θ + h_{xxx} / Ca)`. -/
theorem lubrication_flux_of_normal_pressure_sign (P : ThinFilmParams) (h : ℝ → ℝ)
    (hh_smooth : ContDiff ℝ 3 h) (gravSign : ℝ) (x : ℝ) :
    let pHydro : ℝ → ℝ → ℝ := fun ξ η ↦
      -(1 / P.Ca) * iteratedDeriv 2 h ξ + gravSign * (2 * Real.cot P.θ) * (η - h ξ)
    let px : ℝ → ℝ := fun ξ ↦ deriv (fun ζ ↦ pHydro ζ 0) ξ
    let uLub : ℝ → ℝ → ℝ := fun ξ η ↦ (px ξ - 2) * (η ^ 2 / 2 - h ξ * η)
    (∀ ξ η, uLub ξ 0 = 0 ∧ deriv (fun ζ ↦ uLub ξ ζ) (h ξ) = 0 ∧
      iteratedDeriv 2 (fun ζ ↦ uLub ξ ζ) η = px ξ - 2 ∧
      deriv (fun ζ ↦ pHydro ξ ζ) η = gravSign * (2 * Real.cot P.θ)) ∧
      (∫ η in (0 : ℝ)..h x, uLub x η) =
        (h x ^ 3 / 3) * (2 + gravSign * (2 * deriv h x * Real.cot P.θ) +
          iteratedDeriv 3 h x / P.Ca) := by
  dsimp only
  set pHydro : ℝ → ℝ → ℝ := fun ξ η ↦
    -(1 / P.Ca) * iteratedDeriv 2 h ξ + gravSign * (2 * Real.cot P.θ) * (η - h ξ)
  set px : ℝ → ℝ := fun ξ ↦ deriv (fun ζ ↦ pHydro ζ 0) ξ
  set uLub : ℝ → ℝ → ℝ := fun ξ η ↦ (px ξ - 2) * (η ^ 2 / 2 - h ξ * η)
  have hpx_eq : ∀ ξ, px ξ = -(1 / P.Ca) * iteratedDeriv 3 h ξ -
      gravSign * (2 * Real.cot P.θ) * deriv h ξ := by
    intro ξ
    have hd2 : DifferentiableAt ℝ (iteratedDeriv 2 h) ξ :=
      (hh_smooth.differentiable_iteratedDeriv 2 (by norm_num)) ξ
    have hd0 : DifferentiableAt ℝ h ξ :=
      (hh_smooth.differentiable (by norm_num)) ξ
    have hfun : (fun ζ ↦ pHydro ζ 0) =
        fun ζ ↦ (-(1 / P.Ca)) * iteratedDeriv 2 h ζ +
          (-(gravSign * (2 * Real.cot P.θ))) * h ζ := by
      ext ζ
      simp only [pHydro]
      ring
    have hder :
        HasDerivAt (fun ζ ↦ pHydro ζ 0)
          ((-(1 / P.Ca)) * deriv (iteratedDeriv 2 h) ξ +
            (-(gravSign * (2 * Real.cot P.θ))) * deriv h ξ) ξ := by
      rw [hfun]
      exact (hd2.hasDerivAt.const_mul _).add (hd0.hasDerivAt.const_mul _)
    rw [show px ξ = deriv (fun ζ ↦ pHydro ζ 0) ξ from rfl, hder.deriv,
      show deriv (iteratedDeriv 2 h) ξ = iteratedDeriv 3 h ξ by
        simpa using congrArg (fun f ↦ f ξ) (iteratedDeriv_succ (n := 2) (f := h)).symm]
    ring
  refine ⟨fun ξ η ↦ ⟨by simp, ?_, ?_, ?_⟩, ?_⟩
  · have hder : HasDerivAt (fun ζ ↦ uLub ξ ζ) ((px ξ - 2) * (2 * h ξ / 2 - h ξ * 1)) (h ξ) := by
      have hid := hasDerivAt_id (h ξ)
      have hsq : HasDerivAt (fun ζ : ℝ ↦ ζ ^ 2 / 2) (2 * h ξ / 2) (h ξ) := by
        simpa using (hid.pow 2).div_const (2 : ℝ)
      have hsub : HasDerivAt (fun ζ : ℝ ↦ ζ ^ 2 / 2 - h ξ * ζ) (2 * h ξ / 2 - h ξ * 1) (h ξ) := by
        simpa [Pi.sub_def] using hsq.sub (hid.const_mul (h ξ))
      exact hsub.const_mul (px ξ - 2)
    rw [hder.deriv]
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun_d1 : deriv (fun ζ ↦ uLub ξ ζ) = fun ζ ↦ (px ξ - 2) * (ζ - h ξ) := by
      ext ζ
      have hid := hasDerivAt_id ζ
      have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) (2 * ζ / 2) ζ := by
        simpa using (hid.pow 2).div_const (2 : ℝ)
      have hsub : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - h ξ * z) (2 * ζ / 2 - h ξ * 1) ζ := by
        simpa [Pi.sub_def] using hsq.sub (hid.const_mul (h ξ))
      have hmul := hsub.const_mul (px ξ - 2)
      rw [show deriv (fun ζ ↦ uLub ξ ζ) ζ = deriv (fun z ↦ (px ξ - 2) * (z ^ 2 / 2 - h ξ * z)) ζ
        from rfl, hmul.deriv]
      ring
    rw [hfun_d1]
    have hder2 : HasDerivAt (fun ζ ↦ (px ξ - 2) * (ζ - h ξ)) (px ξ - 2) η := by
      simpa using ((hasDerivAt_id η).sub (hasDerivAt_const η (h ξ))).const_mul (px ξ - 2)
    exact hder2.deriv
  · have hder_p : HasDerivAt (fun ζ ↦ pHydro ξ ζ) (gravSign * (2 * Real.cot P.θ)) η := by
      have hsub : HasDerivAt (fun ζ : ℝ ↦ ζ - h ξ) (1 - 0) η :=
        (hasDerivAt_id η).sub (hasDerivAt_const η (h ξ))
      have hmul := hsub.const_mul (gravSign * (2 * Real.cot P.θ))
      have hadd := (hasDerivAt_const η (-(1 / P.Ca) * iteratedDeriv 2 h ξ)).add hmul
      convert hadd using 1
      ring
    exact hder_p.deriv
  · have hi1 : IntervalIntegrable (fun η : ℝ ↦ η ^ 2 / 2) MeasureTheory.volume 0 (h x) :=
      ((continuous_pow 2).div_const 2).intervalIntegrable 0 (h x)
    have hi2 : IntervalIntegrable (fun η : ℝ ↦ h x * η) MeasureTheory.volume 0 (h x) :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 (h x)
    rw [show (fun η ↦ uLub x η) = fun η ↦ (px x - 2) * (η ^ 2 / 2 - h x * η) from rfl,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
      integral_id, hpx_eq x]
    ring

/-- Smooth positive `L`-periodic counterexample `h(x) = 1 + (1 / 4) sin (2π x / L)` witnessing
that at `x = 0`, `0 < h(x)` everywhere, `h` is `L`-periodic and smooth, and the physical
lubrication flux (`gravSign = -1`, `benneyHydrostaticFlux`) strictly differs from the printed
normal-momentum lubrication flux (`gravSign = +1`) for every `P : ThinFilmParams`. -/
theorem lubrication_flux_discrepancy_witness (P : ThinFilmParams) :
    let h : ℝ → ℝ := fun x ↦ 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x / P.L)
    (∀ x, 0 < h x) ∧
      Function.Periodic h P.L ∧
      ContDiff ℝ ⊤ h ∧
      (benneyHydrostaticFlux P h 0 ≠
        (h 0 ^ 3 / 3) * (2 + 2 * deriv h 0 * Real.cot P.θ + iteratedDeriv 3 h 0 / P.Ca)) := by
  dsimp only
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have hsin : -1 ≤ Real.sin (2 * Real.pi * x / P.L) := Real.neg_one_le_sin _
    linarith
  · have harg : 2 * Real.pi * (x + P.L) / P.L = 2 * Real.pi * x / P.L + 2 * Real.pi := by
      field_simp [P.L_pos.ne']
    simp [harg, Real.sin_add_two_pi]
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).div_const P.L)))
  · have h0 : 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * 0 / P.L) = 1 := by simp
    have hder : deriv (fun x ↦ 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x / P.L)) 0 =
        Real.pi / (2 * P.L) := by
      have h_lin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x / P.L) (2 * Real.pi / P.L) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).div_const P.L
      have h_sin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x / P.L))
          (Real.cos (2 * Real.pi * 0 / P.L) * (2 * Real.pi / P.L)) 0 :=
        (Real.hasDerivAt_sin _).comp 0 h_lin
      have h_all : HasDerivAt (fun x : ℝ ↦ 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x / P.L))
          (0 + (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * 0 / P.L) * (2 * Real.pi / P.L))) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add (h_sin.const_mul (1 / 4 : ℝ))
      rw [h_all.deriv]
      simp [mul_div_assoc]
      ring
    rw [benneyHydrostaticFlux_apply, h0, hder]
    intro heq
    have hdiff : 4 * (Real.pi / (2 * P.L) * Real.cot P.θ) / 3 = 0 := by linarith
    have hpos : 0 < 4 * (Real.pi / (2 * P.L) * Real.cot P.θ) / 3 := by
      exact div_pos (mul_pos (by norm_num) (mul_pos (div_pos Real.pi_pos
        (mul_pos two_pos P.L_pos)) P.cot_pos)) (by norm_num)
    exact hpos.ne' hdiff

/-- Algebraic separation of the `O(Re)` inertial/flux terms in `weightedResidualRHS` from the
Stokes-flow lubrication flux `benneyHydrostaticFlux`; see `tendsto_weightedResidualRHS_re_zero`
for the genuine `Re → 0⁺` limit (`article-arxiv.tex:204,213`). -/
theorem weightedResidualRHS_re_zero (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) :
    weightedResidualRHS P h q f x -
        P.Re * (18 * q x ^ 2 * deriv h x / 35 - 34 * h x * q x * deriv q x / 35 +
          h x * q x * f x / 5) =
      benneyHydrostaticFlux P h x := by
  simp only [weightedResidualRHS_apply, benneyHydrostaticFlux_apply]
  ring

/-- Replace the Reynolds number of `P : ThinFilmParams` with any positive `re > 0` while keeping
`(θ, L, Ca)` fixed. -/
def ThinFilmParams.withRe (P : ThinFilmParams) (re : ℝ) (hre : 0 < re) : ThinFilmParams where
  θ := P.θ
  L := P.L
  Re := re
  Ca := P.Ca
  θ_pos := P.θ_pos
  θ_lt_pi_div_two := P.θ_lt_pi_div_two
  L_pos := P.L_pos
  re_pos := hre
  ca_pos := P.ca_pos

@[simp, grind =]
theorem ThinFilmParams.withRe_θ (P : ThinFilmParams) (re : ℝ) (hre : 0 < re) :
    (P.withRe re hre).θ = P.θ := by
  unfold ThinFilmParams.withRe; rfl

@[simp, grind =]
theorem ThinFilmParams.withRe_L (P : ThinFilmParams) (re : ℝ) (hre : 0 < re) :
    (P.withRe re hre).L = P.L := by
  unfold ThinFilmParams.withRe; rfl

@[simp, grind =]
theorem ThinFilmParams.withRe_Re (P : ThinFilmParams) (re : ℝ) (hre : 0 < re) :
    (P.withRe re hre).Re = re := by
  unfold ThinFilmParams.withRe; rfl

@[simp, grind =]
theorem ThinFilmParams.withRe_Ca (P : ThinFilmParams) (re : ℝ) (hre : 0 < re) :
    (P.withRe re hre).Ca = P.Ca := by
  unfold ThinFilmParams.withRe; rfl

/-- **Zero-Reynolds limit of `weightedResidualRHS` (`article-arxiv.tex:204,213`).** As `Re → 0⁺`
along valid positive Reynolds parameters `P.withRe re hre`, `weightedResidualRHS` converges to
the Stokes-flow lubrication flux `benneyHydrostaticFlux P h x`. -/
theorem tendsto_weightedResidualRHS_re_zero (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) :
    Filter.Tendsto
      (fun re : ℝ ↦ if hre : 0 < re then
        weightedResidualRHS (P.withRe re hre) h q f x else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (benneyHydrostaticFlux P h x)) := by
  let c : ℝ := 18 * q x ^ 2 * deriv h x / 35 - 34 * h x * q x * deriv q x / 35 +
    h x * q x * f x / 5
  have htend : Filter.Tendsto (fun re : ℝ ↦ benneyHydrostaticFlux P h x + re * c)
      (𝓝[>] (0 : ℝ)) (𝓝 (benneyHydrostaticFlux P h x)) := by
    have h0 : Filter.Tendsto (fun re : ℝ ↦ re) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_id.continuousWithinAt
    simpa [zero_mul, add_zero] using tendsto_const_nhds.add (h0.mul_const c)
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with re hre
  have hre' : 0 < re := hre
  simp [hre', weightedResidualRHS_apply, benneyHydrostaticFlux_apply, c]

/-- **Zero-Reynolds limit of `benneyFlux` (`article-arxiv.tex:204`).** As `Re → 0⁺` along valid
positive Reynolds parameters `P.withRe re hre`, `benneyFlux` converges to the Stokes-flow
lubrication flux `benneyHydrostaticFlux P h x`. -/
theorem tendsto_benneyFlux_re_zero (P : ThinFilmParams) (h f : ℝ → ℝ) (x : ℝ) :
    Filter.Tendsto
      (fun re : ℝ ↦ if hre : 0 < re then
        benneyFlux (P.withRe re hre) h f x else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (benneyHydrostaticFlux P h x)) := by
  let c : ℝ := 8 * h x ^ 6 * deriv h x / 15 - 2 * h x ^ 4 * f x / 3
  have htend : Filter.Tendsto (fun re : ℝ ↦ benneyHydrostaticFlux P h x + re * c)
      (𝓝[>] (0 : ℝ)) (𝓝 (benneyHydrostaticFlux P h x)) := by
    have h0 : Filter.Tendsto (fun re : ℝ ↦ re) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      continuous_id.continuousWithinAt
    simpa [zero_mul, add_zero] using tendsto_const_nhds.add (h0.mul_const c)
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with re hre
  have hre' : 0 < re := hre
  simp [hre', benneyFlux_apply, benneyHydrostaticFlux_apply, c]

/-- **Asymptotic consistency between Benney and weighted-residual fluxes as `Re → 0⁺`
(`article-arxiv.tex:204,213`).** Their difference converges to `0` as `Re → 0⁺`. -/
theorem tendsto_benneyFlux_sub_weightedResidualRHS_re_zero (P : ThinFilmParams)
    (h q f : ℝ → ℝ) (x : ℝ) :
    Filter.Tendsto
      (fun re : ℝ ↦ if hre : 0 < re then
        benneyFlux (P.withRe re hre) h f x -
          weightedResidualRHS (P.withRe re hre) h q f x else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsub := (tendsto_benneyFlux_re_zero P h f x).sub
    (tendsto_weightedResidualRHS_re_zero P h q f x)
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with re hre
  have hre' : 0 < re := hre
  simp [hre']

/-- First-order long-wave asymptotic consistency: substituting the leading-order flux
`q_0 = (2 / 3) h^3` (and `q_{0,t} = 2 h^2 (-2 h^2 h_x + f)`, `q_{0,x} = 2 h^2 h_x`) into
`weightedResidualRHS - (2 Re / 5) h^2 q_{0,t}` recovers `benneyFlux P h f x` identically. -/
theorem weightedResidualRHS_longWave_consistency (P : ThinFilmParams) (h f : ℝ → ℝ)
    (hh_diff : Differentiable ℝ h) (x : ℝ) :
    let q₀ : ℝ → ℝ := fun ξ ↦ (2 / 3 : ℝ) * h ξ ^ 3
    let q₀t : ℝ := 2 * h x ^ 2 * (-2 * h x ^ 2 * deriv h x + f x)
    weightedResidualRHS P h q₀ f x - (2 * P.Re / 5) * h x ^ 2 * q₀t =
      benneyFlux P h f x := by
  dsimp only
  have hq0_deriv : deriv (fun ξ ↦ (2 / 3 : ℝ) * h ξ ^ 3) x = 2 * h x ^ 2 * deriv h x := by
    have hpow : HasDerivAt (fun ξ ↦ h ξ ^ 3) (3 * h x ^ 2 * deriv h x) x := by
      have hp := (hh_diff x).hasDerivAt.pow 3
      exact hp
    have hmul := hpow.const_mul (2 / 3 : ℝ)
    convert hmul.deriv using 1
    ring
  simp only [weightedResidualRHS_apply, benneyFlux_apply, hq0_deriv]
  ring

end Papers.arxiv_2506_16987
