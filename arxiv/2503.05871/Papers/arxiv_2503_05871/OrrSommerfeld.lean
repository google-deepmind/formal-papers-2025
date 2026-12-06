module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v1), https://arxiv.org/abs/2503.05871v1, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Navier–Stokes Perturbation Theory, Orr–Sommerfeld Operator, and Perturbation Energies

This module formalizes the first part of the fluid-dynamical comparison model from Section 2 and
Appendix A of `arXiv:2503.05871v1`, proved under standard Lean axioms:
- the 2D stream-function ansatz $(u_x = U(y) + \partial_y \Phi, u_y = -\partial_x \Phi)$ and
  exact incompressibility $\partial_x u_x + \partial_y u_y = 0$;
- the 2D incompressible Navier–Stokes momentum residuals (`navierStokesX`, `navierStokesY`) and
  the laminar plane-Poiseuille background flow $U(y) = 1 - y^2$;
- the exact $O(\epsilon^1)$ derivation of the Orr–Sommerfeld PDE from the linearized
  Navier–Stokes equations via `HasDerivAt` in $\epsilon$
  and $y$-elimination of the pressure mode $p_1$;
- the time-harmonic eigenvalue equivalence $\alpha O_{\mathrm{OS}} \phi_0 = \omega \phi_0$;
- the exact $O(\epsilon^2)$ streamwise period-averaged derivation of the zero-momentum diffusion
  equation from `navierStokesX` via `HasDerivAt` and Fourier orthogonality;
- the background kinetic energy $16/15$, the $O(\epsilon^2)$ period-averaged energy decomposition
  $E_\phi + \delta E_U$, realness of the zero-momentum source term, and the viscous dissipation
  integrand identity.

## Main declarations

- `Papers.arxiv_2503_05871.poiseuilleProfile`,
  `Papers.arxiv_2503_05871.hasDerivAt_poiseuilleProfileDeriv`: laminar velocity profile
  $U(y) = 1 - y^2$ with $U'(\pm 1)$ boundary values and $U''(y) = -2$.
- `Papers.arxiv_2503_05871.streamFunction_incompressible`: 2D incompressibility
  $\partial_x u_x + \partial_y u_y = 0$ from stream function $\Phi$ with $\Phi_{xy} = \Phi_{yx}$.
- `Papers.arxiv_2503_05871.navierStokesX`, `Papers.arxiv_2503_05871.navierStokesY`,
  `Papers.arxiv_2503_05871.poiseuille_stationary_navierStokes`: exact 2D Navier–Stokes residuals
  and stationary plane-Poiseuille verification.
- `Papers.arxiv_2503_05871.orrSommerfeldNumerator`,
  `Papers.arxiv_2503_05871.orrSommerfeld_of_navierStokes`,
  `Papers.arxiv_2503_05871.orrSommerfeld_timeHarmonic_iff`: $O(\epsilon)$ derivation of the
  Orr–Sommerfeld equation from Navier–Stokes and its time-harmonic eigenvalue equivalence.
- `Papers.arxiv_2503_05871.zero_momentum_diffusion_of_navierStokes`,
  `Papers.arxiv_2503_05871.zero_momentum_diffusion_rhs_deriv`: $O(\epsilon^2)$ streamwise
  period-averaged derivation of `\label{deltaphieq}` from `navierStokesX`, and spatial derivative
  plus exact realness of its source term.
- `Papers.arxiv_2503_05871.poiseuilleModalEnergy`,
  `Papers.arxiv_2503_05871.poiseuilleMeanFlowEnergyShift`,
  `Papers.arxiv_2503_05871.poiseuille_background_energy`,
  `Papers.arxiv_2503_05871.poiseuille_perturbation_energy_period_avg`: kinetic energy integrals
  and $O(\epsilon^2)$ period-averaged energy decomposition.
- `Papers.arxiv_2503_05871.poiseuilleViscousIntegrand`,
  `Papers.arxiv_2503_05871.laplacian_normSq_integral_eq`: viscous dissipation integrand and
  integration-by-parts norm identity on $[-1, 1]$.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v1`), Section 2 & Appendix A:
  - `\label{NS}`: `streamFunction_incompressible`, `navierStokesX`, `navierStokesY`,
    `poiseuille_stationary_navierStokes`.
  - `\label{OSeq}`, `\label{Phiansatz}`: `orrSommerfeldNumerator`,
    `orrSommerfeld_of_navierStokes`, `orrSommerfeld_timeHarmonic_iff`.
  - `\label{deltaphieq}`: `zero_momentum_diffusion_of_navierStokes`,
    `zero_momentum_diffusion_rhs_deriv`.
  - `\label{dEviscous}`: `poiseuille_background_energy`, `integral_exp_I_mul_real_eq_zero`,
    `poiseuille_perturbation_energy_period_avg`, `poiseuilleModalEnergy`,
    `poiseuilleMeanFlowEnergyShift`, `poiseuilleViscousIntegrand`, `laplacian_normSq_integral_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral

/-! ### Stream Function, 2D Navier–Stokes Equations, and Background Poiseuille Flow -/

/-- The laminar plane-Poiseuille velocity profile $U(y) = 1 - y^2$ between parallel plates at
$y = \pm 1$. -/
def poiseuilleProfile (y : ℝ) : ℝ :=
  1 - y ^ 2

theorem poiseuilleProfile_def (y : ℝ) : poiseuilleProfile y = 1 - y ^ 2 := by
  unfold poiseuilleProfile; rfl

@[simp]
theorem poiseuilleProfile_one : poiseuilleProfile 1 = 0 := by
  rw [poiseuilleProfile_def]; ring

@[simp]
theorem poiseuilleProfile_neg_one : poiseuilleProfile (-1) = 0 := by
  rw [poiseuilleProfile_def]; ring

/-- First derivative $U'(y) = -2y$ of the laminar plane-Poiseuille profile. -/
theorem hasDerivAt_poiseuilleProfile (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ poiseuilleProfile s) (-2 * y) y := by
  have hfun : (fun s : ℝ ↦ poiseuilleProfile s) = fun s : ℝ ↦ 1 - s ^ 2 := by
    ext s; exact poiseuilleProfile_def s
  rw [hfun]
  convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1
  ring

/-- Second derivative of the laminar plane-Poiseuille profile $U''(y) = -2$ (`paper.tex`,
Appendix A). -/
theorem hasDerivAt_poiseuilleProfileDeriv (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) y := by
  simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)

/-- Incompressibility $\partial_x u^x + \partial_y u^y = 0$ of the 2D stream-function perturbation
$u^x(x, y) = U(y) + \partial_y \Phi(x, y)$, $u^y(x, y) = -\partial_x \Phi(x, y)$ (`paper.tex`,
Appendix A), derived from `HasDerivAt` in $x$ and $y$ given equality of mixed partial derivatives
$\Phi_{xy} = \Phi_{yx}$. -/
theorem streamFunction_incompressible {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {U : 𝕜 → 𝕜} {Φ_x Φ_y : 𝕜 → 𝕜 → 𝕜} {Φ_xy Φ_yx : 𝕜} {x y : 𝕜}
    (hux : HasDerivAt (fun s ↦ U y + Φ_y s y) Φ_xy x)
    (huy : HasDerivAt (fun s ↦ -Φ_x x s) (-Φ_yx) y)
    (hschwarz : Φ_xy = Φ_yx) :
    deriv (fun s ↦ U y + Φ_y s y) x + deriv (fun s ↦ -Φ_x x s) y = 0 := by
  rw [hux.deriv, huy.deriv, hschwarz]
  ring

/-- Streamwise ($x$-momentum) residual of the 2D incompressible Navier–Stokes equation
(`\label{NS}`, `paper.tex:561`):
$(\partial_t + u_x \partial_x + u_y \partial_y) u_x + \rho^{-1} \partial_x P -
\nu (\partial_x^2 + \partial_y^2) u_x$. -/
def navierStokesX {𝕜 : Type*} [Field 𝕜]
    (u_x u_y u_xt u_xx u_xy u_xxx u_xyy P_x ρ ν : 𝕜) : 𝕜 :=
  u_xt + u_x * u_xx + u_y * u_xy + ρ⁻¹ * P_x - ν * (u_xxx + u_xyy)

theorem navierStokesX_def {𝕜 : Type*} [Field 𝕜]
    (u_x u_y u_xt u_xx u_xy u_xxx u_xyy P_x ρ ν : 𝕜) :
    navierStokesX u_x u_y u_xt u_xx u_xy u_xxx u_xyy P_x ρ ν =
      u_xt + u_x * u_xx + u_y * u_xy + ρ⁻¹ * P_x - ν * (u_xxx + u_xyy) := by
  unfold navierStokesX; rfl

/-- Wall-normal ($y$-momentum) residual of the 2D incompressible Navier–Stokes equation
(`\label{NS}`, `paper.tex:561`):
$(\partial_t + u_x \partial_x + u_y \partial_y) u_y + \rho^{-1} \partial_y P -
\nu (\partial_x^2 + \partial_y^2) u_y$. -/
def navierStokesY {𝕜 : Type*} [Field 𝕜]
    (u_x u_y u_yt u_yx u_yy u_yxx u_yyy P_y ρ ν : 𝕜) : 𝕜 :=
  u_yt + u_x * u_yx + u_y * u_yy + ρ⁻¹ * P_y - ν * (u_yxx + u_yyy)

theorem navierStokesY_def {𝕜 : Type*} [Field 𝕜]
    (u_x u_y u_yt u_yx u_yy u_yxx u_yyy P_y ρ ν : 𝕜) :
    navierStokesY u_x u_y u_yt u_yx u_yy u_yxx u_yyy P_y ρ ν =
      u_yt + u_x * u_yx + u_y * u_yy + ρ⁻¹ * P_y - ν * (u_yxx + u_yyy) := by
  unfold navierStokesY; rfl

/-- Verification that the stationary plane-Poiseuille flow $\vec{u} = (1 - y^2, 0, 0)$ with
constant pressure gradient $\partial_x P = -2 \nu \rho$, $\partial_y P = 0$ solves both components
of the 2D incompressible Navier–Stokes equation (`navierStokesX = 0` and `navierStokesY = 0`) with
no-slip boundary conditions $U(\pm 1) = 0$. -/
theorem poiseuille_stationary_navierStokes (ν ρ y : ℝ) (hρ : ρ ≠ 0) :
    navierStokesX (poiseuilleProfile y) 0 0 0 (-2 * y) 0 (-2) (-2 * ν * ρ) ρ ν = 0 ∧
      navierStokesY (poiseuilleProfile y) 0 0 0 0 0 0 0 ρ ν = 0 ∧
      poiseuilleProfile 1 = 0 ∧ poiseuilleProfile (-1) = 0 ∧
      HasDerivAt (fun s : ℝ ↦ poiseuilleProfile s) (-2 * y) y := by
  refine ⟨?_, ?_, poiseuilleProfile_one, poiseuilleProfile_neg_one, hasDerivAt_poiseuilleProfile y⟩
  · rw [navierStokesX_def]
    field_simp [hρ]
    ring
  · rw [navierStokesY_def]
    ring

/-! ### Exact $O(\epsilon^1)$ Derivation of the Orr–Sommerfeld Equation -/

/-- The numerator $(i \alpha \mathrm{Re})^{-1} \Delta_2^2 \phi - U(y) \Delta_2 \phi + U''(y) \phi$
of the Orr–Sommerfeld operator $O_{\mathrm{OS}} = -\Delta_2^{-1} [\cdots]$ where
$\Delta_2 \phi = \phi'' - \alpha^2 \phi$ and $U''(y) = -2$. -/
def orrSommerfeldNumerator (α Re y : ℝ) (φ φ2 φ4 : ℂ) : ℂ :=
  let Δ2φ := φ2 - (α ^ 2 : ℝ) • φ
  let Δ2sqφ := φ4 - (2 * α ^ 2 : ℝ) • φ2 + (α ^ 4 : ℝ) • φ
  ((Complex.I * (α : ℂ) * (Re : ℂ))⁻¹) * Δ2sqφ - (poiseuilleProfile y : ℂ) * Δ2φ + (-2 : ℂ) * φ

theorem orrSommerfeldNumerator_def (α Re y : ℝ) (φ φ2 φ4 : ℂ) :
    orrSommerfeldNumerator α Re y φ φ2 φ4 =
      ((Complex.I * (α : ℂ) * (Re : ℂ))⁻¹) * (φ4 - (2 * α ^ 2 : ℝ) • φ2 + (α ^ 4 : ℝ) • φ) -
        (poiseuilleProfile y : ℂ) * (φ2 - (α ^ 2 : ℝ) • φ) + (-2 : ℂ) * φ := by
  unfold orrSommerfeldNumerator; rfl

/-- Complex scalar linearity of `orrSommerfeldNumerator`. -/
theorem orrSommerfeldNumerator_mul_left (α Re y : ℝ) (c φ φ2 φ4 : ℂ) :
    orrSommerfeldNumerator α Re y (c * φ) (c * φ2) (c * φ4) =
      c * orrSommerfeldNumerator α Re y φ φ2 φ4 := by
  rw [orrSommerfeldNumerator_def, orrSommerfeldNumerator_def]
  simp only [Complex.real_smul]
  ring

/-- Linearized $O(\epsilon^1)$ $x$-momentum Navier–Stokes residual for the $e^{i \alpha x}$
Fourier mode of $\Phi^{(1)} = \phi e^{i \alpha x} + \overline{\phi} e^{-i \alpha x}$ and
$P^{(1)} = p_1 e^{i \alpha x} + \overline{p_1} e^{-i \alpha x}$ around $U(y) = 1 - y^2$:
$\partial_t \phi_y + i\alpha U(y) \phi_y - i\alpha U'(y) \phi + \rho^{-1} i\alpha p_1 -
\mathrm{Re}^{-1}(\phi_{yyy} - \alpha^2 \phi_y)$. -/
def linearizedNavierStokesX (α Re ρ y : ℝ) (φ φ_y φ_yyy φ_ty p1 : ℂ) : ℂ :=
  φ_ty + Complex.I * (α : ℂ) * (poiseuilleProfile y : ℂ) * φ_y -
    Complex.I * (α : ℂ) * ((-2 * y : ℝ) : ℂ) * φ +
    (ρ : ℂ)⁻¹ * (Complex.I * (α : ℂ) * p1) -
    (Re : ℂ)⁻¹ * (φ_yyy - ((α ^ 2 : ℝ) : ℂ) * φ_y)

theorem linearizedNavierStokesX_def (α Re ρ y : ℝ) (φ φ_y φ_yyy φ_ty p1 : ℂ) :
    linearizedNavierStokesX α Re ρ y φ φ_y φ_yyy φ_ty p1 =
      φ_ty + Complex.I * (α : ℂ) * (poiseuilleProfile y : ℂ) * φ_y -
        Complex.I * (α : ℂ) * ((-2 * y : ℝ) : ℂ) * φ +
        (ρ : ℂ)⁻¹ * (Complex.I * (α : ℂ) * p1) -
        (Re : ℂ)⁻¹ * (φ_yyy - ((α ^ 2 : ℝ) : ℂ) * φ_y) := by
  unfold linearizedNavierStokesX; rfl

/-- Linearized $O(\epsilon^1)$ $y$-momentum Navier–Stokes residual for the $e^{i \alpha x}$
Fourier mode:
$-i\alpha \partial_t \phi + \alpha^2 U(y) \phi + \rho^{-1} \partial_y p_1 -
\mathrm{Re}^{-1}(-i\alpha \phi_{yy} + i\alpha^3 \phi)$. -/
def linearizedNavierStokesY (α Re ρ y : ℝ) (φ φ_yy φ_t p1_y : ℂ) : ℂ :=
  -Complex.I * (α : ℂ) * φ_t + ((α ^ 2 : ℝ) : ℂ) * (poiseuilleProfile y : ℂ) * φ +
    (ρ : ℂ)⁻¹ * p1_y -
    (Re : ℂ)⁻¹ * (-Complex.I * (α : ℂ) * φ_yy + Complex.I * ((α ^ 3 : ℝ) : ℂ) * φ)

theorem linearizedNavierStokesY_def (α Re ρ y : ℝ) (φ φ_yy φ_t p1_y : ℂ) :
    linearizedNavierStokesY α Re ρ y φ φ_yy φ_t p1_y =
      -Complex.I * (α : ℂ) * φ_t + ((α ^ 2 : ℝ) : ℂ) * (poiseuilleProfile y : ℂ) * φ +
        (ρ : ℂ)⁻¹ * p1_y -
        (Re : ℂ)⁻¹ * (-Complex.I * (α : ℂ) * φ_yy + Complex.I * ((α ^ 3 : ℝ) : ℂ) * φ) := by
  unfold linearizedNavierStokesY; rfl

/-- Exact $O(\epsilon^1)$ linearization of `navierStokesX` and `navierStokesY` via `HasDerivAt`
in the perturbation parameter $\epsilon$ at $\epsilon = 0$ for the real single-mode ansatz
$\Phi^{(1)} = \phi e^{i \alpha x} + \overline{\phi} e^{-i \alpha x}$,
$P^{(1)} = p_1 e^{i \alpha x} + \overline{p_1} e^{-i \alpha x}$: the $d/d\epsilon|_{\epsilon=0}$
derivatives of `navierStokesX` and `navierStokesY` equal the $e^{i\alpha x}$ linearized residuals
plus their $e^{-i\alpha x}$ complex conjugates. -/
theorem hasDerivAt_navierStokes_eps_zero
    (α Re ρ y : ℝ) (e : ℂ) (φ φ_y φ_yy φ_yyy φ_t φ_ty p1 p1_y : ℂ) :
    let ux : ℂ → ℂ := fun ε ↦
      (poiseuilleProfile y : ℂ) + ε * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹)
    let uy : ℂ → ℂ := fun ε ↦
      -ε * (Complex.I * (α : ℂ) * (φ * e - starRingEnd ℂ φ * e⁻¹))
    let uxt : ℂ → ℂ := fun ε ↦ ε * (φ_ty * e + starRingEnd ℂ φ_ty * e⁻¹)
    let uxx : ℂ → ℂ := fun ε ↦
      ε * (Complex.I * (α : ℂ) * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹))
    let uxy : ℂ → ℂ := fun ε ↦
      ((-2 * y : ℝ) : ℂ) + ε * (φ_yy * e + starRingEnd ℂ φ_yy * e⁻¹)
    let uxxx : ℂ → ℂ := fun ε ↦
      ε * (-((α ^ 2 : ℝ) : ℂ) * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹))
    let uxyy : ℂ → ℂ := fun ε ↦ (-2 : ℂ) + ε * (φ_yyy * e + starRingEnd ℂ φ_yyy * e⁻¹)
    let Px : ℂ → ℂ := fun ε ↦
      ((-2 * (Re : ℂ)⁻¹ * (ρ : ℂ)) : ℂ) +
        ε * (Complex.I * (α : ℂ) * (p1 * e - starRingEnd ℂ p1 * e⁻¹))
    let uyt : ℂ → ℂ := fun ε ↦
      -ε * (Complex.I * (α : ℂ) * (φ_t * e - starRingEnd ℂ φ_t * e⁻¹))
    let uyx : ℂ → ℂ := fun ε ↦
      ε * (((α ^ 2 : ℝ) : ℂ) * (φ * e + starRingEnd ℂ φ * e⁻¹))
    let uyy : ℂ → ℂ := fun ε ↦
      -ε * (Complex.I * (α : ℂ) * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹))
    let uyxx : ℂ → ℂ := fun ε ↦
      ε * (Complex.I * ((α ^ 3 : ℝ) : ℂ) * (φ * e - starRingEnd ℂ φ * e⁻¹))
    let uyyy : ℂ → ℂ := fun ε ↦
      -ε * (Complex.I * (α : ℂ) * (φ_yy * e - starRingEnd ℂ φ_yy * e⁻¹))
    let Py : ℂ → ℂ := fun ε ↦ ε * (p1_y * e + starRingEnd ℂ p1_y * e⁻¹)
    HasDerivAt
      (fun ε : ℂ ↦ navierStokesX (ux ε) (uy ε) (uxt ε) (uxx ε) (uxy ε)
        (uxxx ε) (uxyy ε) (Px ε) (ρ : ℂ) (Re : ℂ)⁻¹)
      (linearizedNavierStokesX α Re ρ y φ φ_y φ_yyy φ_ty p1 * e +
        starRingEnd ℂ (linearizedNavierStokesX α Re ρ y φ φ_y φ_yyy φ_ty p1) * e⁻¹) 0 ∧
    HasDerivAt
      (fun ε : ℂ ↦ navierStokesY (ux ε) (uy ε) (uyt ε) (uyx ε) (uyy ε)
        (uyxx ε) (uyyy ε) (Py ε) (ρ : ℂ) (Re : ℂ)⁻¹)
      (linearizedNavierStokesY α Re ρ y φ φ_yy φ_t p1_y * e +
        starRingEnd ℂ (linearizedNavierStokesY α Re ρ y φ φ_yy φ_t p1_y) * e⁻¹) 0 := by
  dsimp only
  have h0 := hasDerivAt_id (0 : ℂ)
  have hlin : ∀ a b : ℂ, HasDerivAt (fun ε : ℂ ↦ a + ε * b) b 0 := fun a b ↦ by
    refine (((hasDerivAt_const (0 : ℂ) a).add (h0.mul_const b)).congr_deriv
      ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    ring
  have hneg : ∀ b : ℂ, HasDerivAt (fun ε : ℂ ↦ -ε * b) (-b) 0 := fun b ↦ by
    refine ((h0.neg.mul_const b).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    ring
  have hz : ∀ b : ℂ, HasDerivAt (fun ε : ℂ ↦ ε * b) b 0 := fun b ↦ by
    refine ((h0.mul_const b).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    ring
  have hX_ux := hlin (poiseuilleProfile y : ℂ) (φ_y * e + starRingEnd ℂ φ_y * e⁻¹)
  have hX_uy := hneg (Complex.I * (α : ℂ) * (φ * e - starRingEnd ℂ φ * e⁻¹))
  have hX_uxt := hz (φ_ty * e + starRingEnd ℂ φ_ty * e⁻¹)
  have hX_uxx := hz (Complex.I * (α : ℂ) * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹))
  have hX_uxy := hlin ((-2 * y : ℝ) : ℂ) (φ_yy * e + starRingEnd ℂ φ_yy * e⁻¹)
  have hX_uxxx := hz (-((α ^ 2 : ℝ) : ℂ) * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹))
  have hX_uxyy := hlin (-2 : ℂ) (φ_yyy * e + starRingEnd ℂ φ_yyy * e⁻¹)
  have hX_Px := hlin (-2 * (Re : ℂ)⁻¹ * (ρ : ℂ))
    (Complex.I * (α : ℂ) * (p1 * e - starRingEnd ℂ p1 * e⁻¹))
  have hY_uyt := hneg (Complex.I * (α : ℂ) * (φ_t * e - starRingEnd ℂ φ_t * e⁻¹))
  have hY_uyx := hz (((α ^ 2 : ℝ) : ℂ) * (φ * e + starRingEnd ℂ φ * e⁻¹))
  have hY_uyy := hneg (Complex.I * (α : ℂ) * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹))
  have hY_uyxx := hz (Complex.I * ((α ^ 3 : ℝ) : ℂ) * (φ * e - starRingEnd ℂ φ * e⁻¹))
  have hY_uyyy := hneg (Complex.I * (α : ℂ) * (φ_yy * e - starRingEnd ℂ φ_yy * e⁻¹))
  have hY_Py := hz (p1_y * e + starRingEnd ℂ p1_y * e⁻¹)
  have hNSX : (fun ε : ℂ ↦ navierStokesX ((poiseuilleProfile y : ℂ) + ε * (φ_y * e +
        starRingEnd ℂ φ_y * e⁻¹))
        (-ε * (Complex.I * ↑α * (φ * e - starRingEnd ℂ φ * e⁻¹)))
        (ε * (φ_ty * e + starRingEnd ℂ φ_ty * e⁻¹))
        (ε * (Complex.I * ↑α * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹)))
        (↑(-2 * y) + ε * (φ_yy * e + starRingEnd ℂ φ_yy * e⁻¹))
        (ε * (-↑(α ^ 2) * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹)))
        (-2 + ε * (φ_yyy * e + starRingEnd ℂ φ_yyy * e⁻¹))
        (-2 * (Re : ℂ)⁻¹ * ↑ρ + ε * (Complex.I * ↑α * (p1 * e - starRingEnd ℂ p1 * e⁻¹)))
        ↑ρ (Re : ℂ)⁻¹) =
      fun ε : ℂ ↦ ((poiseuilleProfile y : ℂ) + ε * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹)) *
          (ε * (Complex.I * ↑α * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹))) +
        (-ε * (Complex.I * ↑α * (φ * e - starRingEnd ℂ φ * e⁻¹))) *
          (↑(-2 * y) + ε * (φ_yy * e + starRingEnd ℂ φ_yy * e⁻¹)) +
        (ε * (φ_ty * e + starRingEnd ℂ φ_ty * e⁻¹) +
          (ρ : ℂ)⁻¹ * (-2 * (Re : ℂ)⁻¹ * ↑ρ +
            ε * (Complex.I * ↑α * (p1 * e - starRingEnd ℂ p1 * e⁻¹))) -
          (Re : ℂ)⁻¹ * (ε * (-↑(α ^ 2) * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹)) +
            (-2 + ε * (φ_yyy * e + starRingEnd ℂ φ_yyy * e⁻¹)))) := by
    ext ε; rw [navierStokesX_def]; ring
  have hNSY : (fun ε : ℂ ↦ navierStokesY ((poiseuilleProfile y : ℂ) + ε * (φ_y * e +
        starRingEnd ℂ φ_y * e⁻¹))
        (-ε * (Complex.I * ↑α * (φ * e - starRingEnd ℂ φ * e⁻¹)))
        (-ε * (Complex.I * ↑α * (φ_t * e - starRingEnd ℂ φ_t * e⁻¹)))
        (ε * (↑(α ^ 2) * (φ * e + starRingEnd ℂ φ * e⁻¹)))
        (-ε * (Complex.I * ↑α * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹)))
        (ε * (Complex.I * ↑(α ^ 3) * (φ * e - starRingEnd ℂ φ * e⁻¹)))
        (-ε * (Complex.I * ↑α * (φ_yy * e - starRingEnd ℂ φ_yy * e⁻¹)))
        (ε * (p1_y * e + starRingEnd ℂ p1_y * e⁻¹)) ↑ρ (Re : ℂ)⁻¹) =
      fun ε : ℂ ↦ ((poiseuilleProfile y : ℂ) + ε * (φ_y * e + starRingEnd ℂ φ_y * e⁻¹)) *
          (ε * (↑(α ^ 2) * (φ * e + starRingEnd ℂ φ * e⁻¹))) +
        (-ε * (Complex.I * ↑α * (φ * e - starRingEnd ℂ φ * e⁻¹))) *
          (-ε * (Complex.I * ↑α * (φ_y * e - starRingEnd ℂ φ_y * e⁻¹))) +
        (-ε * (Complex.I * ↑α * (φ_t * e - starRingEnd ℂ φ_t * e⁻¹)) +
          (ρ : ℂ)⁻¹ * (ε * (p1_y * e + starRingEnd ℂ p1_y * e⁻¹)) -
          (Re : ℂ)⁻¹ * (ε * (Complex.I * ↑(α ^ 3) * (φ * e - starRingEnd ℂ φ * e⁻¹)) +
            -ε * (Complex.I * ↑α * (φ_yy * e - starRingEnd ℂ φ_yy * e⁻¹)))) := by
    ext ε; rw [navierStokesY_def]; ring
  constructor
  · rw [hNSX]
    refine ((((hX_ux.mul hX_uxx).add (hX_uy.mul hX_uxy)).add
      ((hX_uxt.add (hX_Px.const_mul (ρ : ℂ)⁻¹)).sub
        ((hX_uxxx.add hX_uxyy).const_mul (Re : ℂ)⁻¹)))).congr_deriv ?_
    rw [linearizedNavierStokesX_def]
    simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
    ring
  · rw [hNSY]
    refine ((((hX_ux.mul hY_uyx).add (hX_uy.mul hY_uyy)).add
      ((hY_uyt.add (hY_Py.const_mul (ρ : ℂ)⁻¹)).sub
        ((hY_uyxx.add hY_uyyy).const_mul (Re : ℂ)⁻¹)))).congr_deriv ?_
    rw [linearizedNavierStokesY_def]
    simp only [map_sub, map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
    ring

/-- Exact $O(\epsilon^1)$ derivation of the Orr–Sommerfeld PDE (`\label{OSeq}`,
`paper.tex:578-587`):
assuming $\alpha \ne 0, \mathrm{Re} \ne 0, \rho \ne 0$, solving the linearized $x$-momentum
equation algebraically for $p_1(y)$ and differentiating $y \mapsto p_1(y)$ via `HasDerivAt` into
the linearized $y$-momentum equation is **equivalent** to the Orr–Sommerfeld PDE
$\partial_t \phi_{yy} - \alpha^2 \partial_t \phi = i \alpha \cdot \mathrm{orrSommerfeldNumerator}$.
-/
theorem orrSommerfeld_of_navierStokes {α Re ρ y : ℝ}
    (hα : α ≠ 0) (hRe : Re ≠ 0) (hρ : ρ ≠ 0)
    (φ φ_y φ_yy φ_yyy φ_yyyy φ_t φ_ty φ_tyy p1 p1_y : ℝ → ℂ)
    (hφ : HasDerivAt φ (φ_y y) y)
    (hφy : HasDerivAt φ_y (φ_yy y) y)
    (hφyyy : HasDerivAt φ_yyy (φ_yyyy y) y)
    (hφty : HasDerivAt φ_ty (φ_tyy y) y)
    (hp1 : HasDerivAt p1 (p1_y y) y)
    (hx_mom : ∀ s, linearizedNavierStokesX α Re ρ s
      (φ s) (φ_y s) (φ_yyy s) (φ_ty s) (p1 s) = 0) :
    linearizedNavierStokesY α Re ρ y (φ y) (φ_yy y) (φ_t y) (p1_y y) = 0 ↔
      φ_tyy y - (α ^ 2 : ℝ) • φ_t y =
        Complex.I * (α : ℂ) * orrSommerfeldNumerator α Re y (φ y) (φ_yy y) (φ_yyyy y) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hRec : (Re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRe
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hIc : Complex.I ≠ 0 := Complex.I_ne_zero
  have hp1_formula : ∀ s, (ρ : ℂ)⁻¹ * p1 s = -(Complex.I * (α : ℂ))⁻¹ *
      (φ_ty s + Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) * φ_y s -
        Complex.I * (α : ℂ) * ((-2 * s : ℝ) : ℂ) * φ s -
        (Re : ℂ)⁻¹ * (φ_yyy s - ((α ^ 2 : ℝ) : ℂ) * φ_y s)) := by
    intro s
    have hs := hx_mom s
    rw [linearizedNavierStokesX_def] at hs
    have hmul : (ρ : ℂ)⁻¹ * (Complex.I * (α : ℂ) * p1 s) =
        -(φ_ty s + Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) * φ_y s -
          Complex.I * (α : ℂ) * ((-2 * s : ℝ) : ℂ) * φ s -
          (Re : ℂ)⁻¹ * (φ_yyy s - ((α ^ 2 : ℝ) : ℂ) * φ_y s)) := by
      linear_combination hs
    calc
      (ρ : ℂ)⁻¹ * p1 s
        = (Complex.I * (α : ℂ))⁻¹ * ((ρ : ℂ)⁻¹ * (Complex.I * (α : ℂ) * p1 s)) := by
            field_simp [hIc, hαc]
      _ = -(Complex.I * (α : ℂ))⁻¹ *
            (φ_ty s + Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) * φ_y s -
              Complex.I * (α : ℂ) * ((-2 * s : ℝ) : ℂ) * φ s -
              (Re : ℂ)⁻¹ * (φ_yyy s - ((α ^ 2 : ℝ) : ℂ) * φ_y s)) := by
            rw [hmul]; ring
  have hd_lhs : HasDerivAt (fun s ↦ (ρ : ℂ)⁻¹ * p1 s) ((ρ : ℂ)⁻¹ * p1_y y) y :=
    hp1.const_mul (ρ : ℂ)⁻¹
  have hU_c : HasDerivAt (fun s : ℝ ↦ (poiseuilleProfile s : ℂ)) ((-2 * y : ℝ) : ℂ) y :=
    (hasDerivAt_poiseuilleProfile y).ofReal_comp
  have hdU_c : HasDerivAt (fun s : ℝ ↦ ((-2 * s : ℝ) : ℂ)) ((-2 : ℝ) : ℂ) y :=
    (hasDerivAt_poiseuilleProfileDeriv y).ofReal_comp
  have hd_term2 : HasDerivAt (fun s ↦ Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) * φ_y s)
      (Complex.I * (α : ℂ) * (((-2 * y : ℝ) : ℂ) * φ_y y +
        (poiseuilleProfile y : ℂ) * φ_yy y)) y := by
    have hd := (hU_c.mul hφy).const_mul (Complex.I * (α : ℂ))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  have hd_term3 : HasDerivAt (fun s ↦ Complex.I * (α : ℂ) * ((-2 * s : ℝ) : ℂ) * φ s)
      (Complex.I * (α : ℂ) * (((-2 : ℝ) : ℂ) * φ y + ((-2 * y : ℝ) : ℂ) * φ_y y)) y := by
    have hd := (hdU_c.mul hφ).const_mul (Complex.I * (α : ℂ))
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  have hd_term4 : HasDerivAt (fun s ↦ (Re : ℂ)⁻¹ * (φ_yyy s - ((α ^ 2 : ℝ) : ℂ) * φ_y s))
      ((Re : ℂ)⁻¹ * (φ_yyyy y - ((α ^ 2 : ℝ) : ℂ) * φ_yy y)) y :=
    (hφyyy.sub (hφy.const_mul ((α ^ 2 : ℝ) : ℂ))).const_mul (Re : ℂ)⁻¹
  have hd_rhs : HasDerivAt
      (fun s ↦ -(Complex.I * (α : ℂ))⁻¹ *
        (φ_ty s + Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) * φ_y s -
          Complex.I * (α : ℂ) * ((-2 * s : ℝ) : ℂ) * φ s -
          (Re : ℂ)⁻¹ * (φ_yyy s - ((α ^ 2 : ℝ) : ℂ) * φ_y s)))
      (-(Complex.I * (α : ℂ))⁻¹ *
        (φ_tyy y + Complex.I * (α : ℂ) * (((-2 * y : ℝ) : ℂ) * φ_y y +
            (poiseuilleProfile y : ℂ) * φ_yy y) -
          Complex.I * (α : ℂ) * (((-2 : ℝ) : ℂ) * φ y + ((-2 * y : ℝ) : ℂ) * φ_y y) -
          (Re : ℂ)⁻¹ * (φ_yyyy y - ((α ^ 2 : ℝ) : ℂ) * φ_yy y))) y :=
    (((hφty.add hd_term2).sub hd_term3).sub hd_term4).const_mul (-(Complex.I * (α : ℂ))⁻¹)
  have hfun : (fun s ↦ (ρ : ℂ)⁻¹ * p1 s) =
      fun s ↦ -(Complex.I * (α : ℂ))⁻¹ *
        (φ_ty s + Complex.I * (α : ℂ) * (poiseuilleProfile s : ℂ) * φ_y s -
          Complex.I * (α : ℂ) * ((-2 * s : ℝ) : ℂ) * φ s -
          (Re : ℂ)⁻¹ * (φ_yyy s - ((α ^ 2 : ℝ) : ℂ) * φ_y s)) :=
    funext hp1_formula
  have hp1y_eq : (ρ : ℂ)⁻¹ * p1_y y =
      -(Complex.I * (α : ℂ))⁻¹ *
        (φ_tyy y + Complex.I * (α : ℂ) * (((-2 * y : ℝ) : ℂ) * φ_y y +
            (poiseuilleProfile y : ℂ) * φ_yy y) -
          Complex.I * (α : ℂ) * (((-2 : ℝ) : ℂ) * φ y + ((-2 * y : ℝ) : ℂ) * φ_y y) -
          (Re : ℂ)⁻¹ * (φ_yyyy y - ((α ^ 2 : ℝ) : ℂ) * φ_yy y)) :=
    hd_lhs.unique (hfun ▸ hd_rhs)
  have hdiff : linearizedNavierStokesY α Re ρ y (φ y) (φ_yy y) (φ_t y) (p1_y y) =
      -(Complex.I * (α : ℂ))⁻¹ *
        ((φ_tyy y - (α ^ 2 : ℝ) • φ_t y) -
          Complex.I * (α : ℂ) * orrSommerfeldNumerator α Re y (φ y) (φ_yy y) (φ_yyyy y)) := by
    rw [linearizedNavierStokesY_def, hp1y_eq, orrSommerfeldNumerator_def]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    field_simp [hIc, hαc, hRec, hρc]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hdiff]
  have hcoeff : -(Complex.I * (α : ℂ))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hIc hαc))
  rw [mul_eq_zero, or_iff_right hcoeff, sub_eq_zero]

/-- Time derivative of a time-harmonic ansatz $t \mapsto e^{-i \omega t} z$. -/
theorem hasDerivAt_timeHarmonic (ω z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ω * (s : ℂ)) * z)
      ((-Complex.I * ω) * (Complex.exp (-Complex.I * ω * (t : ℂ)) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * ω * (s : ℂ)) (-Complex.I * ω * 1) t :=
    Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * ω)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ω * (s : ℂ)))
      (Complex.exp (-Complex.I * ω * (t : ℂ)) * (-Complex.I * ω * 1)) t :=
    (Complex.hasDerivAt_exp _).comp t hlin
  refine (hexp.mul_const z).congr_deriv ?_
  ring

/-- Equivalence between the time-dependent Orr–Sommerfeld PDE
for a time-harmonic ansatz $\phi(t, y) = e^{-i \omega t} \phi_0(y)$ ($\partial_t \phi = -i \omega
\phi$, $\partial_t \partial_y^2 \phi = -i \omega \partial_y^2 \phi$) and the frequency-domain
eigenvalue problem $\alpha \, O_{\mathrm{OS}} \phi_0 = \omega \phi_0$, i.e.,
$\alpha \cdot \mathrm{orrSommerfeldNumerator} = -\omega (\partial_y^2 \phi_0 - \alpha^2 \phi_0)$.
-/
theorem orrSommerfeld_timeHarmonic_iff (α Re t y : ℝ) (ω : ℂ)
    (φ₀ φ₀_yy φ₀_yyyy : ℝ → ℂ) :
    let e := Complex.exp (-Complex.I * ω * (t : ℂ))
    (-Complex.I * ω) * (e * φ₀_yy y) - (α ^ 2 : ℝ) • ((-Complex.I * ω) * (e * φ₀ y)) =
        Complex.I * (α : ℂ) *
          orrSommerfeldNumerator α Re y (e * φ₀ y) (e * φ₀_yy y) (e * φ₀_yyyy y) ↔
      (α : ℂ) * orrSommerfeldNumerator α Re y (φ₀ y) (φ₀_yy y) (φ₀_yyyy y) =
        -ω * (φ₀_yy y - (α ^ 2 : ℝ) • φ₀ y) := by
  dsimp only
  set e := Complex.exp (-Complex.I * ω * (t : ℂ))
  have he : Complex.I * e ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  rw [orrSommerfeldNumerator_mul_left]
  have hlhs : (-Complex.I * ω) * (e * φ₀_yy y) - (α ^ 2 : ℝ) • ((-Complex.I * ω) * (e * φ₀ y)) =
      (Complex.I * e) * (-ω * (φ₀_yy y - (α ^ 2 : ℝ) • φ₀ y)) := by
    simp only [Complex.real_smul]
    ring
  have hrhs : Complex.I * (α : ℂ) *
      (e * orrSommerfeldNumerator α Re y (φ₀ y) (φ₀_yy y) (φ₀_yyyy y)) =
      (Complex.I * e) *
        ((α : ℂ) * orrSommerfeldNumerator α Re y (φ₀ y) (φ₀_yy y) (φ₀_yyyy y)) := by
    ring
  rw [hlhs, hrhs]
  constructor <;> intro h
  · exact (mul_left_cancel₀ he h).symm
  · rw [h]

/-! ### Fourier Orthogonality and $O(\epsilon^2)$ Zero-Momentum Diffusion Equation -/

/-- Orthogonality of non-zero Fourier harmonics over one streamwise period $[0, 2\pi/\alpha]$:
for $\alpha \ne 0$ and $m \in \mathbb{Z} \setminus \{0\}$,
$\int_0^{2\pi/\alpha} e^{i m \alpha x}\, dx = 0$. -/
theorem integral_exp_I_mul_real_eq_zero {α : ℝ} (hα : α ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi / α),
      Complex.exp (Complex.I * ((m : ℂ) * (α : ℂ) * (x : ℂ))) = 0 := by
  let c : ℂ := Complex.I * (m : ℂ) * (α : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm))
      (Complex.ofReal_ne_zero.mpr hα)
  have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * ((m : ℂ) * (α : ℂ) * (x : ℂ)))) =
      fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by ext x; simp only [c, mul_assoc]
  rw [hfun, integral_exp_mul_complex hc]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have harg : c * ((2 * Real.pi / α : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hαc]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]; simp

private lemma integral_fourier8_eq {α : ℝ} (hα : α ≠ 0) (c₀ : ℂ)
    (k : Fin 8 → ℤ) (hk : ∀ i, k i ≠ 0) (w : Fin 8 → ℂ) :
    ((α / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi / α),
          (c₀ + ∑ i : Fin 8, w i * Complex.exp (Complex.I * ((k i : ℂ) * (α : ℂ) * (x : ℂ)))) =
      c₀ := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 (2 * Real.pi / α) :=
    intervalIntegrable_const
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 8)), IntervalIntegrable
      (fun x : ℝ ↦ w i * Complex.exp (Complex.I * ((k i : ℂ) * (α : ℂ) * (x : ℂ))))
      volume 0 (2 * Real.pi / α) := fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 _
  have hm_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ i : Fin 8, w i * Complex.exp (Complex.I * ((k i : ℂ) * (α : ℂ) * (x : ℂ))))
      volume 0 (2 * Real.pi / α) :=
    Continuous.intervalIntegrable (by fun_prop) 0 _
  rw [intervalIntegral.integral_add h0 hm_sum, intervalIntegral.integral_finsetSum hm,
    Finset.sum_eq_zero fun i _ ↦ ?_, add_zero, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul]
  · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hαc, hpi]
  · rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_real_eq_zero hα (hk i), mul_zero]

private lemma deriv_quartic_eq (c₀ c₁ c₂ c₃ c₄ : ℂ) :
    (fun ε : ℂ ↦ deriv (fun ε' : ℂ ↦
        c₀ + ε' * c₁ + ε' ^ 2 * c₂ + ε' ^ 3 * c₃ + ε' ^ 4 * c₄) ε) =
      fun ε : ℂ ↦ c₁ + 2 * ε * c₂ + 3 * ε ^ 2 * c₃ + 4 * ε ^ 3 * c₄ := by
  ext ε
  have hε := hasDerivAt_id ε
  have hd := ((((hasDerivAt_const ε c₀).add (hε.mul_const c₁)).add
    ((hasDerivAt_pow 2 ε).mul_const c₂)).add
    ((hasDerivAt_pow 3 ε).mul_const c₃)).add ((hasDerivAt_pow 4 ε).mul_const c₄)
  refine hd.deriv.trans ?_
  ring

private lemma hasDerivAt_quartic_deriv_zero (c₀ c₁ c₂ c₃ c₄ : ℂ) :
    HasDerivAt (fun ε : ℂ ↦ deriv (fun ε' : ℂ ↦
        c₀ + ε' * c₁ + ε' ^ 2 * c₂ + ε' ^ 3 * c₃ + ε' ^ 4 * c₄) ε)
      (2 * c₂) 0 := by
  rw [deriv_quartic_eq]
  have h0 := hasDerivAt_id (0 : ℂ)
  have hd := (((hasDerivAt_const (0 : ℂ) c₁).add ((h0.const_mul 2).mul_const c₂)).add
    (((hasDerivAt_pow 2 (0 : ℂ)).const_mul 3).mul_const c₃)).add
    (((hasDerivAt_pow 3 (0 : ℂ)).const_mul 4).mul_const c₄)
  refine hd.congr_deriv ?_
  ring

/-- Exact $O(\epsilon^2)$ streamwise period-averaged derivation of the zero-momentum diffusion
equation (`\label{deltaphieq}`, `paper.tex:589-597`):
expanding $\Phi = \epsilon \Phi^{(1)} + \epsilon^2 \Phi^{(2)}$ and
$P = -2\nu\rho x + \epsilon P^{(1)} + \epsilon^2 P^{(2)}$ with $2\pi/\alpha$-periodic $P^{(2)}$ in
$x$, extracting the $\epsilon^2$-coefficient of `navierStokesX` via the second derivative in
$\epsilon$ at $\epsilon = 0$, and averaging over $x \in [0, 2\pi/\alpha]$ cancels the oscillatory
$\pm 2\alpha$ harmonics, the pressure integral $\int \partial_x P^{(2)}\, dx = 0$, and the
self-convective $u_x^{(1)} \partial_x u_x^{(1)}$ term, leaving exactly
$(\partial_t - \nu \partial_y^2) \partial_y \delta\phi_0 = i\alpha(\phi \partial_y^2 \overline{\phi}
- \overline{\phi} \partial_y^2 \phi)$. -/
theorem zero_momentum_diffusion_of_navierStokes {α ν ρ y : ℝ}
    (hα : α ≠ 0)
    (φ φ_y φ_yy φ_yyy φ_ty p1 : ℂ)
    (dφ0_y dφ0_yy dφ0_yyy dφ0_ty : ℝ)
    (dφp dφp_y dφp_yy dφp_yyy dφp_ty dφm dφm_y dφm_yy dφm_yyy dφm_ty : ℂ)
    (P2 P2_x : ℝ → ℂ)
    (hP2_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / α), HasDerivAt P2 (P2_x x) x)
    (hP2_int : IntervalIntegrable P2_x volume 0 (2 * Real.pi / α))
    (hP2_per : P2 (2 * Real.pi / α) = P2 0)
    (nsX2_coeff : ℝ → ℂ)
    (hnsX2_deriv : ∀ x : ℝ,
      let e1 := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
      let e2 := Complex.exp (Complex.I * (2 * (α : ℂ) * (x : ℂ)))
      let em1 := e1⁻¹
      let em2 := e2⁻¹
      let ux : ℂ → ℂ := fun ε ↦
        (poiseuilleProfile y : ℂ) + ε * (φ_y * e1 + starRingEnd ℂ φ_y * em1) +
          ε ^ 2 * ((dφ0_y : ℂ) + dφp_y * e2 + dφm_y * em2)
      let uy : ℂ → ℂ := fun ε ↦
        -ε * (Complex.I * (α : ℂ) * (φ * e1 - starRingEnd ℂ φ * em1)) -
          ε ^ 2 * (2 * Complex.I * (α : ℂ) * (dφp * e2 - dφm * em2))
      let uxt : ℂ → ℂ := fun ε ↦
        ε * (φ_ty * e1 + starRingEnd ℂ φ_ty * em1) +
          ε ^ 2 * ((dφ0_ty : ℂ) + dφp_ty * e2 + dφm_ty * em2)
      let uxx : ℂ → ℂ := fun ε ↦
        ε * (Complex.I * (α : ℂ) * (φ_y * e1 - starRingEnd ℂ φ_y * em1)) +
          ε ^ 2 * (2 * Complex.I * (α : ℂ) * (dφp_y * e2 - dφm_y * em2))
      let uxy : ℂ → ℂ := fun ε ↦
        ((-2 * y : ℝ) : ℂ) + ε * (φ_yy * e1 + starRingEnd ℂ φ_yy * em1) +
          ε ^ 2 * ((dφ0_yy : ℂ) + dφp_yy * e2 + dφm_yy * em2)
      let uxxx : ℂ → ℂ := fun ε ↦
        ε * (-((α ^ 2 : ℝ) : ℂ) * (φ_y * e1 + starRingEnd ℂ φ_y * em1)) +
          ε ^ 2 * (-4 * ((α ^ 2 : ℝ) : ℂ) * (dφp_y * e2 + dφm_y * em2))
      let uxyy : ℂ → ℂ := fun ε ↦
        (-2 : ℂ) + ε * (φ_yyy * e1 + starRingEnd ℂ φ_yyy * em1) +
          ε ^ 2 * ((dφ0_yyy : ℂ) + dφp_yyy * e2 + dφm_yyy * em2)
      let Px : ℂ → ℂ := fun ε ↦
        (-2 * (ν : ℂ) * (ρ : ℂ)) +
          ε * (Complex.I * (α : ℂ) * (p1 * e1 - starRingEnd ℂ p1 * em1)) + ε ^ 2 * P2_x x
      HasDerivAt (fun ε : ℂ ↦ deriv (fun ε' : ℂ ↦
          navierStokesX (ux ε') (uy ε') (uxt ε') (uxx ε') (uxy ε')
            (uxxx ε') (uxyy ε') (Px ε') (ρ : ℂ) (ν : ℂ)) ε)
        (2 * nsX2_coeff x) 0) :
    ((α / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi / α), nsX2_coeff x =
      ((dφ0_ty - ν * dφ0_yyy : ℝ) : ℂ) -
        Complex.I * (α : ℂ) * (φ * starRingEnd ℂ φ_yy - starRingEnd ℂ φ * φ_yy) := by
  have hP2_zero : ∫ x in (0 : ℝ)..(2 * Real.pi / α), P2_x x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP2_deriv hP2_int, hP2_per, sub_self]
  let k : Fin 8 → ℤ := ![1, -1, 2, -2, 3, -3, 4, -4]
  let c₀ : ℂ := ((dφ0_ty - ν * dφ0_yyy : ℝ) : ℂ) -
    Complex.I * (α : ℂ) * (φ * starRingEnd ℂ φ_yy - starRingEnd ℂ φ * φ_yy)
  let w : Fin 8 → ℂ :=
    ![0, 0,
      dφp_ty + 2 * Complex.I * (α : ℂ) * (poiseuilleProfile y : ℂ) * dφp_y -
        2 * Complex.I * (α : ℂ) * ((-2 * y : ℝ) : ℂ) * dφp -
        (ν : ℂ) * (-4 * ((α ^ 2 : ℝ) : ℂ) * dφp_y + dφp_yyy) +
        Complex.I * (α : ℂ) * (φ_y ^ 2 - φ * φ_yy),
      dφm_ty - 2 * Complex.I * (α : ℂ) * (poiseuilleProfile y : ℂ) * dφm_y +
        2 * Complex.I * (α : ℂ) * ((-2 * y : ℝ) : ℂ) * dφm -
        (ν : ℂ) * (-4 * ((α ^ 2 : ℝ) : ℂ) * dφm_y + dφm_yyy) -
        Complex.I * (α : ℂ) * ((starRingEnd ℂ φ_y) ^ 2 -
          starRingEnd ℂ φ * starRingEnd ℂ φ_yy),
      0, 0, 0, 0]
  have hf_eq : ∀ x : ℝ, nsX2_coeff x = (ρ : ℂ)⁻¹ * P2_x x +
      (c₀ + ∑ i : Fin 8, w i * Complex.exp (Complex.I * ((k i : ℂ) * (α : ℂ) * (x : ℂ)))) := by
    intro x
    set e1 := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
    set e2 := Complex.exp (Complex.I * (2 * (α : ℂ) * (x : ℂ)))
    set em1 := e1⁻¹
    set em2 := e2⁻¹
    let ux1 := φ_y * e1 + starRingEnd ℂ φ_y * em1
    let ux2 := (dφ0_y : ℂ) + dφp_y * e2 + dφm_y * em2
    let uy1 := -Complex.I * (α : ℂ) * (φ * e1 - starRingEnd ℂ φ * em1)
    let uy2 := -2 * Complex.I * (α : ℂ) * (dφp * e2 - dφm * em2)
    let uxt1 := φ_ty * e1 + starRingEnd ℂ φ_ty * em1
    let uxt2 := (dφ0_ty : ℂ) + dφp_ty * e2 + dφm_ty * em2
    let uxx1 := Complex.I * (α : ℂ) * (φ_y * e1 - starRingEnd ℂ φ_y * em1)
    let uxx2 := 2 * Complex.I * (α : ℂ) * (dφp_y * e2 - dφm_y * em2)
    let uxy1 := φ_yy * e1 + starRingEnd ℂ φ_yy * em1
    let uxy2 := (dφ0_yy : ℂ) + dφp_yy * e2 + dφm_yy * em2
    let uxxx1 := -((α ^ 2 : ℝ) : ℂ) * (φ_y * e1 + starRingEnd ℂ φ_y * em1)
    let uxxx2 := -4 * ((α ^ 2 : ℝ) : ℂ) * (dφp_y * e2 + dφm_y * em2)
    let uxyy1 := φ_yyy * e1 + starRingEnd ℂ φ_yyy * em1
    let uxyy2 := (dφ0_yyy : ℂ) + dφp_yyy * e2 + dφm_yyy * em2
    let Px1 := Complex.I * (α : ℂ) * (p1 * e1 - starRingEnd ℂ p1 * em1)
    let b₀ : ℂ := -((ρ : ℂ)⁻¹ * (2 * (ν : ℂ) * (ρ : ℂ))) + (ν : ℂ) * 2
    let b₁ : ℂ := uxt1 + (poiseuilleProfile y : ℂ) * uxx1 + uy1 * ((-2 * y : ℝ) : ℂ) +
      (ρ : ℂ)⁻¹ * Px1 - (ν : ℂ) * (uxxx1 + uxyy1)
    let b₂ : ℂ := uxt2 + (poiseuilleProfile y : ℂ) * uxx2 + ux1 * uxx1 +
      uy1 * uxy1 + uy2 * ((-2 * y : ℝ) : ℂ) +
      (ρ : ℂ)⁻¹ * P2_x x - (ν : ℂ) * (uxxx2 + uxyy2)
    let b₃ : ℂ := ux1 * uxx2 + ux2 * uxx1 + uy1 * uxy2 + uy2 * uxy1
    let b₄ : ℂ := ux2 * uxx2 + uy2 * uxy2
    have hpoly : (fun ε' : ℂ ↦ navierStokesX
        ((poiseuilleProfile y : ℂ) + ε' * ux1 + ε' ^ 2 * ux2)
        (-ε' * (Complex.I * ↑α * (φ * e1 - starRingEnd ℂ φ * em1)) -
          ε' ^ 2 * (2 * Complex.I * ↑α * (dφp * e2 - dφm * em2)))
        (ε' * uxt1 + ε' ^ 2 * uxt2) (ε' * uxx1 + ε' ^ 2 * uxx2)
        (((-2 * y : ℝ) : ℂ) + ε' * uxy1 + ε' ^ 2 * uxy2)
        (ε' * uxxx1 + ε' ^ 2 * uxxx2) ((-2 : ℂ) + ε' * uxyy1 + ε' ^ 2 * uxyy2)
        (-2 * (ν : ℂ) * (ρ : ℂ) + ε' * Px1 + ε' ^ 2 * P2_x x) (ρ : ℂ) (ν : ℂ)) =
        fun ε' : ℂ ↦ b₀ + ε' * b₁ + ε' ^ 2 * b₂ + ε' ^ 3 * b₃ + ε' ^ 4 * b₄ := by
      ext ε'; rw [navierStokesX_def]
      simp only [ux1, ux2, uy1, uy2, uxt1, uxt2, uxx1, uxx2, uxy1, uxy2, uxxx1, uxxx2,
        uxyy1, uxyy2, Px1, b₀, b₁, b₂, b₃, b₄]
      ring
    have hd2 := hnsX2_deriv x
    dsimp only at hd2
    rw [hpoly] at hd2
    have hnsX2_coeff : nsX2_coeff x = b₂ :=
      mul_left_cancel₀ (by norm_num) (hd2.unique (hasDerivAt_quartic_deriv_zero b₀ b₁ b₂ b₃ b₄))
    rw [hnsX2_coeff]
    have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
    have hexp2 : Complex.exp (Complex.I * (2 * ((α : ℂ) * (x : ℂ)))) = e1 ^ 2 := by
      rw [show Complex.I * (2 * ((α : ℂ) * (x : ℂ))) = (2 : ℕ) * (Complex.I * ((α : ℂ) * (x : ℂ)))
        by push_cast; ring, Complex.exp_nat_mul]
    have hexp_p2 : Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (α : ℂ) * (x : ℂ)) = e1 ^ 2 := by
      rw [show Complex.I * ((2 : ℤ) : ℂ) * (α : ℂ) * (x : ℂ) =
        (2 : ℕ) * (Complex.I * ((α : ℂ) * (x : ℂ))) by push_cast; ring, Complex.exp_nat_mul]
    have hexp_m2 : Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (α : ℂ) * (x : ℂ)) = e1⁻¹ ^ 2 := by
      rw [show Complex.I * ((-2 : ℤ) : ℂ) * (α : ℂ) * (x : ℂ) =
        (2 : ℕ) * (-(Complex.I * ((α : ℂ) * (x : ℂ)))) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_neg]
    simp only [b₂, uxt2, uxx2, ux1, uxx1, uy1, uxy1, uy2, uxxx2, uxyy2, e2, em1, em2,
      c₀, w, k, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, Complex.ofReal_sub, Complex.ofReal_mul]
    simp only [mul_assoc]
    rw [show Complex.I * ((2 : ℤ) * ((α : ℂ) * (x : ℂ))) =
      Complex.I * ((2 : ℤ) : ℂ) * (α : ℂ) * (x : ℂ) by ring,
      show Complex.I * ((-2 : ℤ) * ((α : ℂ) * (x : ℂ))) =
      Complex.I * ((-2 : ℤ) : ℂ) * (α : ℂ) * (x : ℂ) by ring,
      hexp2, hexp_p2, hexp_m2]
    field_simp [he1]
    ring
  have hint_P : IntervalIntegrable (fun x ↦ (ρ : ℂ)⁻¹ * P2_x x) volume 0 (2 * Real.pi / α) :=
    hP2_int.const_mul (ρ : ℂ)⁻¹
  have hint_F : IntervalIntegrable (fun x ↦
      c₀ + ∑ i : Fin 8, w i * Complex.exp (Complex.I * ((k i : ℂ) * (α : ℂ) * (x : ℂ))))
      volume 0 (2 * Real.pi / α) :=
    (intervalIntegrable_const).add (Continuous.intervalIntegrable (by fun_prop) 0 _)
  rw [intervalIntegral.integral_congr fun x _ ↦ hf_eq x,
    intervalIntegral.integral_add hint_P hint_F, intervalIntegral.integral_const_mul,
    hP2_zero, mul_zero, zero_add]
  exact integral_fourier8_eq hα c₀ k (fun i ↦ by fin_cases i <;> decide) w

/-- Spatial derivative and exact realness of the zero-momentum diffusion source term in
`\label{deltaphieq}` (`paper.tex`, Appendix A):
$\partial_y \big(i \alpha (\phi \partial_y \overline{\phi} - \overline{\phi} \partial_y \phi)\big) =
i \alpha (\phi \partial_y^2 \overline{\phi} - \overline{\phi} \partial_y^2 \phi) \in \mathbb{R}$.
-/
theorem zero_momentum_diffusion_rhs_deriv (α y : ℝ) (φ φ_y φ_yy : ℝ → ℂ)
    (hφ : HasDerivAt φ (φ_y y) y) (hφy : HasDerivAt φ_y (φ_yy y) y) :
    HasDerivAt
      (fun s ↦ Complex.I * (α : ℂ) *
        (φ s * starRingEnd ℂ (φ_y s) - starRingEnd ℂ (φ s) * φ_y s))
      (Complex.I * (α : ℂ) *
        (φ y * starRingEnd ℂ (φ_yy y) - starRingEnd ℂ (φ y) * φ_yy y)) y ∧
      (Complex.I * (α : ℂ) *
        (φ y * starRingEnd ℂ (φ_yy y) - starRingEnd ℂ (φ y) * φ_yy y)).im = 0 := by
  refine ⟨?_, ?_⟩
  · have hd := ((hφ.mul hφy.star).sub (hφ.star.mul hφy)).const_mul (Complex.I * (α : ℂ))
    refine hd.congr_deriv ?_
    simp only [Complex.star_def]
    ring
  · simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-! ### Second-Order Perturbation Energies and Viscous Dissipation Integrand -/

/-- The $O(\epsilon^2)$ modal kinetic energy
$E_\phi = \int_{-1}^1 (|\partial_y \phi(y)|^2 + \alpha^2 |\phi(y)|^2)\, dy$ of a single Fourier
stream-function mode $\phi$ with streamwise wavenumber $\alpha$. -/
def poiseuilleModalEnergy (α : ℝ) (φ φ_y : ℝ → ℂ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, (Complex.normSq (φ_y y) + α ^ 2 * Complex.normSq (φ y))

theorem poiseuilleModalEnergy_def (α : ℝ) (φ φ_y : ℝ → ℂ) :
    poiseuilleModalEnergy α φ φ_y =
      ∫ y in (-1 : ℝ)..1, (Complex.normSq (φ_y y) + α ^ 2 * Complex.normSq (φ y)) := by
  unfold poiseuilleModalEnergy; rfl

/-- The $O(\epsilon^2)$ mean-flow energy modification
$\delta E_U = \int_{-1}^1 (1 - y^2) \, \partial_y \delta\phi_0(y) \, dy$ due to the induced
zero-momentum stream function $\delta\phi_0$. -/
def poiseuilleMeanFlowEnergyShift (dφ0_y : ℝ → ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, poiseuilleProfile y * dφ0_y y

theorem poiseuilleMeanFlowEnergyShift_def (dφ0_y : ℝ → ℝ) :
    poiseuilleMeanFlowEnergyShift dφ0_y = ∫ y in (-1 : ℝ)..1, poiseuilleProfile y * dφ0_y y := by
  unfold poiseuilleMeanFlowEnergyShift; rfl

/-- Non-negativity of the modal perturbation energy $E_\phi \ge 0$. -/
theorem poiseuilleModalEnergy_nonneg (α : ℝ) (φ φ_y : ℝ → ℂ) :
    0 ≤ poiseuilleModalEnergy α φ φ_y := by
  rw [poiseuilleModalEnergy_def]
  refine integral_nonneg_of_forall (by norm_num) fun y ↦ ?_
  have h1 : 0 ≤ Complex.normSq (φ_y y) := Complex.normSq_nonneg _
  have h2 : 0 ≤ α ^ 2 * Complex.normSq (φ y) := mul_nonneg (sq_nonneg α) (Complex.normSq_nonneg _)
  linarith

/-- Background plane-Poiseuille kinetic energy integral $\int_{-1}^1 U(y)^2\, dy = 16/15$
(`paper.tex`, Appendix A). -/
theorem poiseuille_background_energy :
    ∫ y in (-1 : ℝ)..1, (poiseuilleProfile y) ^ 2 = 16 / 15 := by
  let F : ℝ → ℝ := fun y ↦ y - (2 / 3 : ℝ) * y ^ 3 + (1 / 5 : ℝ) * y ^ 5
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((poiseuilleProfile y) ^ 2) y := by
    intro y _
    refine (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).const_mul (2 / 3 : ℝ))).add
      ((hasDerivAt_pow 5 y).const_mul (1 / 5 : ℝ))).congr_deriv ?_
    rw [poiseuilleProfile_def]; ring
  have hint : IntervalIntegrable (fun y ↦ (poiseuilleProfile y) ^ 2) volume (-1) 1 :=
    (Continuous.intervalIntegrable (by
      have h : (fun y : ℝ ↦ (poiseuilleProfile y) ^ 2) = fun y ↦ (1 - y ^ 2) ^ 2 := by
        ext y; rw [poiseuilleProfile_def]
      rw [h]; fun_prop) (-1) 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; norm_num

private lemma integral_laurent2_prod_add {α : ℝ} (hα : α ≠ 0)
    (a₀ a₁ am₁ a₂ am₂ b₀ b₁ bm₁ b₂ bm₂ v₁ vm₁ v₂ vm₂ w₁ wm₁ w₂ wm₂ : ℂ) :
    ((α / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi / α),
          (let z := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
           (a₀ + a₁ * z + am₁ * z⁻¹ + a₂ * z ^ 2 + am₂ * z⁻¹ ^ 2) *
               (b₀ + b₁ * z + bm₁ * z⁻¹ + b₂ * z ^ 2 + bm₂ * z⁻¹ ^ 2) +
             (v₁ * z + vm₁ * z⁻¹ + v₂ * z ^ 2 + vm₂ * z⁻¹ ^ 2) *
               (w₁ * z + wm₁ * z⁻¹ + w₂ * z ^ 2 + wm₂ * z⁻¹ ^ 2)) =
      (a₀ * b₀ + a₁ * bm₁ + am₁ * b₁ + a₂ * bm₂ + am₂ * b₂) +
        (v₁ * wm₁ + vm₁ * w₁ + v₂ * wm₂ + vm₂ * w₂) := by
  let k : Fin 8 → ℤ := ![1, -1, 2, -2, 3, -3, 4, -4]
  let c₀ : ℂ :=
    (a₀ * b₀ + a₁ * bm₁ + am₁ * b₁ + a₂ * bm₂ + am₂ * b₂) +
      (v₁ * wm₁ + vm₁ * w₁ + v₂ * wm₂ + vm₂ * w₂)
  let w : Fin 8 → ℂ :=
    ![(a₀ * b₁ + a₁ * b₀ + a₂ * bm₁ + am₁ * b₂) + (v₂ * wm₁ + vm₁ * w₂),
      (a₀ * bm₁ + am₁ * b₀ + am₂ * b₁ + a₁ * bm₂) + (vm₂ * w₁ + v₁ * wm₂),
      (a₀ * b₂ + a₂ * b₀ + a₁ * b₁) + v₁ * w₁,
      (a₀ * bm₂ + am₂ * b₀ + am₁ * bm₁) + vm₁ * wm₁,
      (a₁ * b₂ + a₂ * b₁) + (v₁ * w₂ + v₂ * w₁),
      (am₁ * bm₂ + am₂ * bm₁) + (vm₁ * wm₂ + vm₂ * wm₁),
      a₂ * b₂ + v₂ * w₂,
      am₂ * bm₂ + vm₂ * wm₂]
  have hcongr : ∀ x : ℝ,
      (let z := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
       (a₀ + a₁ * z + am₁ * z⁻¹ + a₂ * z ^ 2 + am₂ * z⁻¹ ^ 2) *
           (b₀ + b₁ * z + bm₁ * z⁻¹ + b₂ * z ^ 2 + bm₂ * z⁻¹ ^ 2) +
         (v₁ * z + vm₁ * z⁻¹ + v₂ * z ^ 2 + vm₂ * z⁻¹ ^ 2) *
           (w₁ * z + wm₁ * z⁻¹ + w₂ * z ^ 2 + wm₂ * z⁻¹ ^ 2)) =
        c₀ + ∑ i : Fin 8, w i * Complex.exp (Complex.I * ((k i : ℂ) * (α : ℂ) * (x : ℂ))) := by
    intro x
    let e := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
    have hez : e ≠ 0 := Complex.exp_ne_zero _
    have hexp : ∀ m : ℤ, Complex.exp (Complex.I * ((m : ℂ) * (α : ℂ) * (x : ℂ))) = e ^ m := by
      intro m; rw [← Complex.exp_int_mul]; congr 1; ring
    have halg : ∀ z : ℂ, z ≠ 0 →
        (a₀ + a₁ * z + am₁ * z⁻¹ + a₂ * z ^ 2 + am₂ * z⁻¹ ^ 2) *
            (b₀ + b₁ * z + bm₁ * z⁻¹ + b₂ * z ^ 2 + bm₂ * z⁻¹ ^ 2) +
          (v₁ * z + vm₁ * z⁻¹ + v₂ * z ^ 2 + vm₂ * z⁻¹ ^ 2) *
            (w₁ * z + wm₁ * z⁻¹ + w₂ * z ^ 2 + wm₂ * z⁻¹ ^ 2) =
          c₀ + (w 0 * z ^ (1 : ℤ) + w 1 * z ^ (-1 : ℤ) + w 2 * z ^ (2 : ℤ) +
            w 3 * z ^ (-2 : ℤ) + w 4 * z ^ (3 : ℤ) + w 5 * z ^ (-3 : ℤ) +
            w 6 * z ^ (4 : ℤ) + w 7 * z ^ (-4 : ℤ)) := by
      intro z hz
      simp only [c₀, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num [zpow_neg]; field_simp [hz]; ring
    simp only [Fin.sum_univ_eight, k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hexp]
    exact halg e hez
  rw [intervalIntegral.integral_congr fun x _ ↦ hcongr x]
  exact integral_fourier8_eq hα c₀ k (fun i ↦ by fin_cases i <;> decide) w

private def perturbedEnergyDensity (α ε U dφ0_y : ℝ)
    (φ φ_y dφp dφp_y dφm dφm_y : ℂ) (x : ℝ) : ℂ :=
  let e1 := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
  let e2 := Complex.exp (Complex.I * (2 * (α : ℂ) * (x : ℂ)))
  let em1 := Complex.exp (-Complex.I * ((α : ℂ) * (x : ℂ)))
  let em2 := Complex.exp (-Complex.I * (2 * (α : ℂ) * (x : ℂ)))
  let ux := (U : ℂ) + (ε : ℂ) * (φ_y * e1 + starRingEnd ℂ φ_y * em1) +
    (ε : ℂ) ^ 2 * ((dφ0_y : ℂ) + dφp_y * e2 + dφm_y * em2)
  let uy := -(ε : ℂ) * (Complex.I * (α : ℂ) * (φ * e1 - starRingEnd ℂ φ * em1)) -
    (ε : ℂ) ^ 2 * (2 * Complex.I * (α : ℂ) * (dφp * e2 - dφm * em2))
  ux * star ux + uy * star uy

private lemma period_avg_perturbedEnergyDensity {α : ℝ} (hα : α ≠ 0) (ε U dφ0_y : ℝ)
    (φ φ_y dφp dφp_y dφm dφm_y : ℂ) :
    (α / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi / α),
          (perturbedEnergyDensity α ε U dφ0_y φ φ_y dφp dφp_y dφm dφm_y x).re =
      U ^ 2 +
        ε ^ 2 * (2 * (Complex.normSq φ_y + α ^ 2 * Complex.normSq φ) + 2 * (U * dφ0_y)) +
        ε ^ 4 * (dφ0_y ^ 2 + Complex.normSq dφp_y + Complex.normSq dφm_y +
          4 * α ^ 2 * (Complex.normSq dφp + Complex.normSq dφm)) := by
  let a₀ : ℂ := (U : ℂ) + (ε : ℂ) ^ 2 * (dφ0_y : ℂ)
  let a₁ : ℂ := (ε : ℂ) * φ_y
  let am₁ : ℂ := (ε : ℂ) * starRingEnd ℂ φ_y
  let a₂ : ℂ := (ε : ℂ) ^ 2 * dφp_y
  let am₂ : ℂ := (ε : ℂ) ^ 2 * dφm_y
  let b₂ : ℂ := (ε : ℂ) ^ 2 * starRingEnd ℂ dφm_y
  let bm₂ : ℂ := (ε : ℂ) ^ 2 * starRingEnd ℂ dφp_y
  let v₁ : ℂ := -(ε : ℂ) * Complex.I * (α : ℂ) * φ
  let vm₁ : ℂ := (ε : ℂ) * Complex.I * (α : ℂ) * starRingEnd ℂ φ
  let v₂ : ℂ := -(ε : ℂ) ^ 2 * 2 * Complex.I * (α : ℂ) * dφp
  let vm₂ : ℂ := (ε : ℂ) ^ 2 * 2 * Complex.I * (α : ℂ) * dφm
  let w₂ : ℂ := -(ε : ℂ) ^ 2 * 2 * Complex.I * (α : ℂ) * starRingEnd ℂ dφm
  let wm₂ : ℂ := (ε : ℂ) ^ 2 * 2 * Complex.I * (α : ℂ) * starRingEnd ℂ dφp
  have hpt : ∀ x : ℝ,
      perturbedEnergyDensity α ε U dφ0_y φ φ_y dφp dφp_y dφm dφm_y x =
        (let z := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
         (a₀ + a₁ * z + am₁ * z⁻¹ + a₂ * z ^ 2 + am₂ * z⁻¹ ^ 2) *
             (a₀ + a₁ * z + am₁ * z⁻¹ + b₂ * z ^ 2 + bm₂ * z⁻¹ ^ 2) +
           (v₁ * z + vm₁ * z⁻¹ + v₂ * z ^ 2 + vm₂ * z⁻¹ ^ 2) *
             (v₁ * z + vm₁ * z⁻¹ + w₂ * z ^ 2 + wm₂ * z⁻¹ ^ 2)) := by
    intro x
    let z := Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
    have hz : starRingEnd ℂ z = z⁻¹ := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.exp_neg]; congr 1; ring
    have hem1 : Complex.exp (-Complex.I * ((α : ℂ) * (x : ℂ))) = z⁻¹ := by
      rw [show -Complex.I * ((α : ℂ) * (x : ℂ)) = -(Complex.I * ((α : ℂ) * (x : ℂ))) by ring,
        Complex.exp_neg]
    have he2 : Complex.exp (Complex.I * (2 * (α : ℂ) * (x : ℂ))) = z ^ 2 := by
      rw [show Complex.I * (2 * (α : ℂ) * (x : ℂ)) = (2 : ℕ) * (Complex.I * ((α : ℂ) * (x : ℂ)))
        by push_cast; ring, Complex.exp_nat_mul]
    have hem2 : Complex.exp (-Complex.I * (2 * (α : ℂ) * (x : ℂ))) = z⁻¹ ^ 2 := by
      rw [show -Complex.I * (2 * (α : ℂ) * (x : ℂ)) =
        (2 : ℕ) * (-(Complex.I * ((α : ℂ) * (x : ℂ)))) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_neg]
    unfold perturbedEnergyDensity; dsimp only; change _ = _
    rw [show Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ))) = z from rfl, hem1, he2, hem2]
    simp only [Complex.star_def, map_add, map_sub, map_neg, map_mul, map_pow, map_inv₀, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply, hz, inv_inv,
      a₀, a₁, am₁, a₂, am₂, b₂, bm₂, v₁, vm₁, v₂, vm₂, w₂, wm₂]
    ring
  have hint : IntervalIntegrable
      (perturbedEnergyDensity α ε U dφ0_y φ φ_y dφp dφp_y dφm dφm_y) volume 0
      (2 * Real.pi / α) :=
    Continuous.intervalIntegrable (by unfold perturbedEnergyDensity; fun_prop) 0 _
  have hre : (∫ x in (0 : ℝ)..(2 * Real.pi / α),
      (perturbedEnergyDensity α ε U dφ0_y φ φ_y dφp dφp_y dφm dφm_y x).re) =
      (∫ x in (0 : ℝ)..(2 * Real.pi / α),
        perturbedEnergyDensity α ε U dφ0_y φ φ_y dφp dφp_y dφm dφm_y x).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint
  have hmul : ((α / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..(2 * Real.pi / α),
        perturbedEnergyDensity α ε U dφ0_y φ φ_y dφp dφp_y dφm dφm_y x =
      (a₀ * a₀ + a₁ * am₁ + am₁ * a₁ + a₂ * bm₂ + am₂ * b₂) +
        (v₁ * vm₁ + vm₁ * v₁ + v₂ * wm₂ + vm₂ * w₂) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt x]
    exact integral_laurent2_prod_add hα a₀ a₁ am₁ a₂ am₂ a₀ a₁ am₁ b₂ bm₂
      v₁ vm₁ v₂ vm₂ v₁ vm₁ w₂ wm₂
  rw [hre, ← Complex.re_ofReal_mul, hmul]
  simp only [a₀, a₁, am₁, a₂, am₂, b₂, bm₂, v₁, vm₁, v₂, vm₂, w₂, wm₂, pow_two,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Streamwise period-averaged $O(\epsilon^2)$ kinetic energy expansion (`paper.tex`, Appendix A):
for the second-order stream-function ansatz
$\Phi^{(1)}(x, y) = \phi(y) e^{i\alpha x} + \overline{\phi(y)} e^{-i\alpha x}$ and
$\Phi^{(2)}(x, y) = \delta\phi_0(y) + \delta\phi_+(y) e^{2 i\alpha x} + \delta\phi_-(y) e^{-2
i\alpha x}$, averaging $u_x \overline{u_x} + u_y \overline{u_y}$ over $x \in [0, 2\pi/\alpha]$
and integrating over $y \in [-1, 1]$ yields
$\frac{16}{15} + \epsilon^2 (2 E_\phi + 2 \delta E_U) + O(\epsilon^4)$, with vanishing $\epsilon^1$
and $\epsilon^3$ averages. -/
theorem poiseuille_perturbation_energy_period_avg
    {α : ℝ} (hα : α ≠ 0) (ε : ℝ)
    (φ φ_y : ℝ → ℂ) (dφ0_y : ℝ → ℝ) (dφp dφp_y dφm dφm_y : ℝ → ℂ)
    (hφ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1))
    (hφ_y : ContinuousOn φ_y (Set.Icc (-1 : ℝ) 1))
    (hdφ0_y : ContinuousOn dφ0_y (Set.Icc (-1 : ℝ) 1))
    (hdφp : ContinuousOn dφp (Set.Icc (-1 : ℝ) 1))
    (hdφp_y : ContinuousOn dφp_y (Set.Icc (-1 : ℝ) 1))
    (hdφm : ContinuousOn dφm (Set.Icc (-1 : ℝ) 1))
    (hdφm_y : ContinuousOn dφm_y (Set.Icc (-1 : ℝ) 1)) :
    let e1 : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((α : ℂ) * (x : ℂ)))
    let e2 : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (2 * (α : ℂ) * (x : ℂ)))
    let em1 : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ((α : ℂ) * (x : ℂ)))
    let em2 : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (2 * (α : ℂ) * (x : ℂ)))
    let dPhi1_y : ℝ → ℝ → ℂ := fun x y ↦ φ_y y * e1 x + starRingEnd ℂ (φ_y y) * em1 x
    let dPhi1_x : ℝ → ℝ → ℂ := fun x y ↦
      Complex.I * (α : ℂ) * (φ y * e1 x - starRingEnd ℂ (φ y) * em1 x)
    let dPhi2_y : ℝ → ℝ → ℂ := fun x y ↦
      (dφ0_y y : ℂ) + dφp_y y * e2 x + dφm_y y * em2 x
    let dPhi2_x : ℝ → ℝ → ℂ := fun x y ↦
      2 * Complex.I * (α : ℂ) * (dφp y * e2 x - dφm y * em2 x)
    let u_x : ℝ → ℝ → ℂ := fun x y ↦
      (poiseuilleProfile y : ℂ) + (ε : ℂ) * dPhi1_y x y + (ε : ℂ) ^ 2 * dPhi2_y x y
    let u_y : ℝ → ℝ → ℂ := fun x y ↦
      -(ε : ℂ) * dPhi1_x x y - (ε : ℂ) ^ 2 * dPhi2_x x y
    (∫ y in (-1 : ℝ)..1,
      (α / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi / α),
          (u_x x y * star (u_x x y) + u_y x y * star (u_y x y)).re) =
      16 / 15 +
        ε ^ 2 * (2 * poiseuilleModalEnergy α φ φ_y +
          2 * poiseuilleMeanFlowEnergyShift dφ0_y) +
        ε ^ 4 * ∫ y in (-1 : ℝ)..1,
          (dφ0_y y ^ 2 + Complex.normSq (dφp_y y) + Complex.normSq (dφm_y y) +
            4 * α ^ 2 * (Complex.normSq (dφp y) + Complex.normSq (dφm y))) := by
  dsimp only
  have hx_avg : ∀ y : ℝ,
      (α / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi / α),
          ((perturbedEnergyDensity α ε (poiseuilleProfile y) (dφ0_y y) (φ y) (φ_y y)
            (dφp y) (dφp_y y) (dφm y) (dφm_y y) x).re) =
        (poiseuilleProfile y) ^ 2 +
          ε ^ 2 * (2 * (Complex.normSq (φ_y y) + α ^ 2 * Complex.normSq (φ y)) +
            2 * (poiseuilleProfile y * dφ0_y y)) +
          ε ^ 4 * (dφ0_y y ^ 2 + Complex.normSq (dφp_y y) + Complex.normSq (dφm_y y) +
            4 * α ^ 2 * (Complex.normSq (dφp y) + Complex.normSq (dφm y))) :=
    fun y ↦ period_avg_perturbedEnergyDensity hα ε _ _ _ _ _ _ _ _
  unfold perturbedEnergyDensity at hx_avg
  rw [intervalIntegral.integral_congr fun y _ ↦ hx_avg y]
  have hIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hU_cont : Continuous poiseuilleProfile := by
    have h : poiseuilleProfile = fun y : ℝ ↦ 1 - y ^ 2 := funext poiseuilleProfile_def
    rw [h]; fun_prop
  have hint0 : IntervalIntegrable (fun y ↦ (poiseuilleProfile y) ^ 2) volume (-1) 1 :=
    (hU_cont.pow 2).intervalIntegrable (-1) 1
  have hint_mod : IntervalIntegrable
      (fun y ↦ Complex.normSq (φ_y y) + α ^ 2 * Complex.normSq (φ y)) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (hIcc ▸ (Complex.continuous_normSq.comp_continuousOn hφ_y).add
      (continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn hφ)))
  have hint_mean : IntervalIntegrable (fun y ↦ poiseuilleProfile y * dφ0_y y) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (hIcc ▸ hU_cont.continuousOn.mul hdφ0_y)
  have hint_eps4 : IntervalIntegrable (fun y ↦
      dφ0_y y ^ 2 + Complex.normSq (dφp_y y) + Complex.normSq (dφm_y y) +
        4 * α ^ 2 * (Complex.normSq (dφp y) + Complex.normSq (dφm y))) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (hIcc ▸
      (((hdφ0_y.pow 2).add (Complex.continuous_normSq.comp_continuousOn hdφp_y)).add
        (Complex.continuous_normSq.comp_continuousOn hdφm_y)).add
        (continuousOn_const.mul ((Complex.continuous_normSq.comp_continuousOn hdφp).add
          (Complex.continuous_normSq.comp_continuousOn hdφm))))
  have hint_eps2 : IntervalIntegrable (fun y ↦
      ε ^ 2 * (2 * (Complex.normSq (φ_y y) + α ^ 2 * Complex.normSq (φ y)) +
        2 * (poiseuilleProfile y * dφ0_y y))) volume (-1) 1 :=
    ((hint_mod.const_mul 2).add (hint_mean.const_mul 2)).const_mul (ε ^ 2)
  rw [intervalIntegral.integral_add (hint0.add hint_eps2) (hint_eps4.const_mul (ε ^ 4)),
    intervalIntegral.integral_add hint0 hint_eps2, poiseuille_background_energy,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_mod.const_mul 2) (hint_mean.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, poiseuilleModalEnergy_def,
    poiseuilleMeanFlowEnergyShift_def]

/-- Viscous dissipation integrand
$\frac{2}{\mathrm{Re}} (|\partial_y^2 \phi|^2 + 2 \alpha^2 |\partial_y \phi|^2 + \alpha^4
|\phi|^2)$. -/
def poiseuilleViscousIntegrand (α Re : ℝ) (φ φ_y φ_yy : ℝ → ℂ) (y : ℝ) : ℝ :=
  (2 / Re) *
    (Complex.normSq (φ_yy y) + 2 * α ^ 2 * Complex.normSq (φ_y y) + α ^ 4 * Complex.normSq (φ y))

theorem poiseuilleViscousIntegrand_def (α Re : ℝ) (φ φ_y φ_yy : ℝ → ℂ) (y : ℝ) :
    poiseuilleViscousIntegrand α Re φ φ_y φ_yy y =
      (2 / Re) * (Complex.normSq (φ_yy y) + 2 * α ^ 2 * Complex.normSq (φ_y y) +
        α ^ 4 * Complex.normSq (φ y)) := by
  unfold poiseuilleViscousIntegrand; rfl

/-- Non-negativity of the viscous dissipation integrand for $\mathrm{Re} > 0$. -/
theorem poiseuilleViscousIntegrand_nonneg {α Re : ℝ} (hRe : 0 < Re) (φ φ_y φ_yy : ℝ → ℂ) (y : ℝ) :
    0 ≤ poiseuilleViscousIntegrand α Re φ φ_y φ_yy y := by
  rw [poiseuilleViscousIntegrand_def]
  have h1 : 0 ≤ Complex.normSq (φ_yy y) := Complex.normSq_nonneg _
  have h2 : 0 ≤ 2 * α ^ 2 * Complex.normSq (φ_y y) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg α)) (Complex.normSq_nonneg _)
  have h3 : 0 ≤ α ^ 4 * Complex.normSq (φ y) := by
    have hα4 : (0 : ℝ) ≤ α ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      exact sq_nonneg _
    exact mul_nonneg hα4 (Complex.normSq_nonneg _)
  exact mul_nonneg (by positivity) (by linarith)

/-- Integration-by-parts identity relating $\int_{-1}^1 |\Delta_2 \phi|^2\, dy$ to the expanded
fourth-order energy norm
$\int_{-1}^1 (|\partial_y^2 \phi|^2 + 2\alpha^2 |\partial_y \phi|^2 + \alpha^4 |\phi|^2)\, dy$
under no-slip boundary conditions $\phi(\pm 1) = \partial_y \phi(\pm 1) = 0$. -/
theorem laplacian_normSq_integral_eq (α : ℝ) (φ φ_y φ_yy : ℝ → ℂ)
    (hφ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt φ (φ_y y) y)
    (hφy : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt φ_y (φ_yy y) y)
    (hbc0 : φ (-1) = 0 ∧ φ 1 = 0)
    (hbc1 : φ_y (-1) = 0 ∧ φ_y 1 = 0)
    (hint_lap : IntervalIntegrable (fun y ↦ Complex.normSq (φ_yy y - (α ^ 2 : ℝ) • φ y))
      volume (-1) 1)
    (hint_exp : IntervalIntegrable (fun y ↦ Complex.normSq (φ_yy y) +
      2 * α ^ 2 * Complex.normSq (φ_y y) + α ^ 4 * Complex.normSq (φ y)) volume (-1) 1) :
    ∫ y in (-1 : ℝ)..1, Complex.normSq (φ_yy y - (α ^ 2 : ℝ) • φ y) =
      ∫ y in (-1 : ℝ)..1, (Complex.normSq (φ_yy y) + 2 * α ^ 2 * Complex.normSq (φ_y y) +
        α ^ 4 * Complex.normSq (φ y)) := by
  have hIcc : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  let F : ℝ → ℝ := fun y ↦ 2 * α ^ 2 * ((starRingEnd ℂ (φ y)) * φ_y y).re
  have hF_deriv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F
      (2 * α ^ 2 * (Complex.normSq (φ_y y) + ((starRingEnd ℂ (φ y)) * φ_yy y).re)) y := by
    intro y hy
    rw [hIcc] at hy
    have hd1 : HasDerivAt (fun s ↦ star (φ s)) (star (φ_y y)) y := (hφ y hy).star
    have hd2 : HasDerivAt (fun s ↦ star (φ s) * φ_y s)
        (star (φ_y y) * φ_y y + star (φ y) * φ_yy y) y :=
      hd1.mul (hφy y hy)
    have hd3 : HasDerivAt (fun s ↦ 2 * α ^ 2 * (star (φ s) * φ_y s).re)
        (2 * α ^ 2 * (star (φ_y y) * φ_y y + star (φ y) * φ_yy y).re) y :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd2).const_mul (2 * α ^ 2)
    refine hd3.congr_deriv ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  have hdiff : (fun y ↦ 2 * α ^ 2 *
      (Complex.normSq (φ_y y) + ((starRingEnd ℂ (φ y)) * φ_yy y).re)) =
      fun y ↦ (Complex.normSq (φ_yy y) + 2 * α ^ 2 * Complex.normSq (φ_y y) +
        α ^ 4 * Complex.normSq (φ y)) - Complex.normSq (φ_yy y - (α ^ 2 : ℝ) • φ y) := by
    ext y
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.real_smul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hF_int : IntervalIntegrable (fun y ↦ 2 * α ^ 2 *
      (Complex.normSq (φ_y y) + ((starRingEnd ℂ (φ y)) * φ_yy y).re)) volume (-1) 1 := by
    rw [hdiff]
    exact hint_exp.sub hint_lap
  have hftc := integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hF_bdry : F 1 - F (-1) = 0 := by
    simp [F, hbc0.1, hbc0.2, hbc1.1, hbc1.2]
  rw [hF_bdry] at hftc
  have hsub : ∫ y in (-1 : ℝ)..1,
      ((Complex.normSq (φ_yy y) + 2 * α ^ 2 * Complex.normSq (φ_y y) +
        α ^ 4 * Complex.normSq (φ y)) - Complex.normSq (φ_yy y - (α ^ 2 : ℝ) • φ y)) = 0 := by
    rw [← hdiff]
    exact hftc
  rw [integral_sub hint_exp hint_lap] at hsub
  linarith

end Papers.arxiv_2503_05871
