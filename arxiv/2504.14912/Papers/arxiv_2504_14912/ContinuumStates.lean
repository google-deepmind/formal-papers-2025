module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar
   Sar, Dibakar Ghosh, "Dynamics of pulsating swarmalators on a ring", arXiv:2504.14912 (v1),
   https://arxiv.org/abs/2504.14912v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2504_14912.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Limit: Stability of the Static Async State

Formalizes Section III.B.3 of Ghosh, O'Keeffe, Sar, and Ghosh on the continuum limit of the 1D
pulsating swarmalator model on $[0, 2\pi]^2$, under standard Lean axioms. (The continuum
$x$-antiphase sync state of Section III.B.4 is formalized in `XAntiphase.lean`.)

## Main declarations

- `continuumVelocityX`, `continuumVelocityTheta`: continuum velocity functionals
  $(v_x[\rho], v_\theta[\rho])$ (Eq. (30)).
- `asyncDensity₀`, `integral_asyncDensity₀`, `continuumVelocityX_asyncDensity₀`,
  `continuumVelocityTheta_asyncDensity₀`: uniform static async density $\rho_0 = 1/(4\pi^2)$,
  its unit normalization on $[0, 2\pi]^2$, and vanishing base velocity $v_0 = 0$ (Eq. (33)).
- `continuumOrderX`, `continuumOrderTheta`, `continuumOrderPlus`, `continuumOrderMinus`,
  `continuumOrder2X`, `continuumOrder2Theta`: continuum complex order parameters on $[0, 2\pi]^2$,
  all vanishing at `asyncDensity₀` (line 134).
- `perturbedOrderPlus`, `perturbedOrderMinus`, `perturbedOrderX`, `perturbedVelocityX`,
  `perturbedVelocityTheta`, `continuumVelocityX_eq_perturbed`,
  `continuumVelocityTheta_eq_perturbed`: linearized order parameters $W_\pm^1, R_x^1$
  (Eq. (36)), perturbed velocity $v_1 = (v_1^x, v_1^\theta)$ (Eqs. (34)–(35)), and exact
  equivalence with $(v_x[\gamma], v_\theta[\gamma])$.
- `hasDerivAt_perturbedVelocityX`, `hasDerivAt_perturbedVelocityTheta`, `linearizedContinuityRhs`,
  `linearizedContinuityRhs_eq`: spatial and phase derivatives (Eq. (38)) and the
  linearized continuity right-hand side $\dot{\gamma} = -\rho_0 (\nabla \cdot v_1)$
  (Eq. (39)).
- `perturbedOrderPlus_linearizedContinuityRhs`, `perturbedOrderMinus_linearizedContinuityRhs`,
  `perturbedOrderX_linearizedContinuityRhs`, `asyncContinuityJacobian`,
  `perturbedOrder_linearizedContinuityRhs_eq_mulVec`, `charpoly_asyncContinuityJacobian`,
  `isRoot_charpoly_asyncContinuityJacobian_iff`, `asyncContinuityJacobian_stable_iff`,
  `asyncJacobian`, `asyncContinuityJacobian_eq_two_pi_smul`,
  `asyncContinuityJacobian_ne_asyncJacobian`, `not_isRoot_charpoly_asyncJacobian_quarter`,
  `charpoly_asyncJacobian`, `isRoot_charpoly_asyncJacobian_iff`,
  `asyncJacobian_stable_iff`: exact Fourier mode projections onto $(W_+^1, W_-^1, R_x^1)$, the
  exact projected $3 \times 3$ PDE Jacobian $2\pi M_{\mathrm{async}}$ with eigenvalues
  $0, \frac{J}{4}, \frac{J+K}{4}$, the paper's $1/(2\pi)$-rescaled matrix $M_{\mathrm{async}}$
  with eigenvalues $0, \frac{J}{8\pi}, \frac{J+K}{8\pi}$, the $2\pi$ bridge and discrepancy
  counterexamples, and linear stability iff $J < 0 \land K < -J$.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.A
  (line 134, static async order parameters) and Section III.B.3
  (`Stability of the static async state`, lines 340–416, Eqs. (29)–(39)).

## Source clarificatory notes

- Line 348 (Eq. (30)) omits the minus sign from $R(\theta) = -\sin\theta$ (line 84),
  whereas Eqs. (34)–(35) (line 365) and line 435 include it; `continuumVelocityTheta` uses
  `winfreeResponse θ = -Real.sin θ` consistently with `Model.velocityTheta`, Eqs. (34)–(35), and
  the subsequent Fourier stability calculation.
- Line 381 (Eq. (38)) prints $\partial_x v_1^\theta$ for the phase derivative
  $\partial_\theta v_1^\theta$ required by
  $\nabla v_1 = \partial_x v_1^x + \partial_\theta v_1^\theta$.
- Line 393 writes the 2D Fourier series prefactor on $[0, 2\pi]^2$ as $\frac{1}{2\pi}$ rather than
  $\frac{1}{4\pi^2}$, and line 397 writes $W_+^1 = \alpha_{1,1}(t)$ rather than
  $2\pi\,\overline{\alpha_{1,1}(t)}$, rescaling the projected linear operator on
  $(W_+^1, W_-^1, R_x^1)$ by the positive factor $\frac{1}{2\pi}$
  (`asyncContinuityJacobian J K = (2 * Real.pi) • asyncJacobian J K`) without altering the sign
  of the nonzero eigenvalues or the stability region $J < 0 \land K < -J$.
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators
open MeasureTheory

/-! ### Continuum Velocity Functionals and Uniform Static Async State -/

/-- Continuum spatial velocity functional $v_x[\rho](x, \theta)$ (Eq. (30)). -/
noncomputable def continuumVelocityX (J : ℝ) (ρ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  J * ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Real.sin (x' - x) * Real.cos (θ' - θ) * ρ (x', θ')

@[simp]
lemma continuumVelocityX_apply (J : ℝ) (ρ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    continuumVelocityX J ρ x θ =
      J * ∫ x' in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Real.sin (x' - x) * Real.cos (θ' - θ) * ρ (x', θ') := by
  rfl

/-- Continuum phase velocity functional $v_\theta[\rho](x, \theta)$ (Eq. (30) with
$R(\theta) = -\sin\theta$ and $P(\theta') = 1 + \cos\theta'$). -/
noncomputable def continuumVelocityTheta (K : ℝ) (ρ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  K * ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      winfreeResponse θ * winfreePulse θ' * Real.cos (x' - x) * ρ (x', θ')

@[simp]
lemma continuumVelocityTheta_apply (K : ℝ) (ρ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    continuumVelocityTheta K ρ x θ =
      -K * ∫ x' in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ * (1 + Real.cos θ') * Real.cos (x' - x) * ρ (x', θ') := by
  simp only [continuumVelocityTheta, winfreeResponse_apply, winfreePulse_apply, neg_mul,
    intervalIntegral.integral_neg, mul_neg]

/-- Uniform static async equilibrium density $\rho_0(x, \theta) = \frac{1}{4\pi^2}$ on
$[0, 2\pi]^2$ (line 350). -/
noncomputable def asyncDensity₀ : ℝ × ℝ → ℝ := fun _ => 1 / (4 * Real.pi ^ 2)

@[simp]
lemma asyncDensity₀_apply (p : ℝ × ℝ) : asyncDensity₀ p = 1 / (4 * Real.pi ^ 2) := by
  rfl

/-- Unit normalization of $\rho_0$ on $[0, 2\pi]^2$:
$\int_0^{2\pi} \int_0^{2\pi} \rho_0(x, \theta)\,d\theta\,dx = 1$. -/
theorem integral_asyncDensity₀ :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), asyncDensity₀ (x, θ)) = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [asyncDensity₀_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp
  norm_num

private lemma integral_cos_sub_two_pi (a : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (t - a)) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right Real.cos a,
    integral_cos, Real.sin_two_pi_sub, zero_sub, Real.sin_neg, sub_neg_eq_add, neg_add_cancel]

private lemma integral_sin_sub_two_pi (a : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin (t - a)) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right Real.sin a,
    integral_sin, Real.cos_two_pi_sub, zero_sub, Real.cos_neg, sub_self]

/-- In the static async state $\rho_0$, the spatial velocity vanishes identically:
$v_x[\rho_0](x, \theta) = 0$ (Eq. (33)). -/
theorem continuumVelocityX_asyncDensity₀ (J x θ : ℝ) :
    continuumVelocityX J asyncDensity₀ x θ = 0 := by
  rw [continuumVelocityX_apply]
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Real.sin (x' - x) * Real.cos (θ' - θ) * asyncDensity₀ (x', θ')) = 0 := by
    intro x'
    have hpull : (fun θ' : ℝ =>
        Real.sin (x' - x) * Real.cos (θ' - θ) * asyncDensity₀ (x', θ')) =
        fun θ' : ℝ => (Real.sin (x' - x) * (1 / (4 * Real.pi ^ 2))) * Real.cos (θ' - θ) := by
      ext θ'
      simp only [asyncDensity₀_apply]
      ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_cos_sub_two_pi, mul_zero]
  simp_rw [hinner]
  simp only [intervalIntegral.integral_zero, mul_zero]

/-- In the static async state $\rho_0$, the phase velocity vanishes identically:
$v_\theta[\rho_0](x, \theta) = 0$ (Eq. (33)). -/
theorem continuumVelocityTheta_asyncDensity₀ (K x θ : ℝ) :
    continuumVelocityTheta K asyncDensity₀ x θ = 0 := by
  rw [continuumVelocityTheta_apply]
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (1 + Real.cos θ') * Real.cos (x' - x) * asyncDensity₀ (x', θ')) =
        (Real.sin θ * (1 / (4 * Real.pi ^ 2)) *
          ∫ θ' in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos θ')) * Real.cos (x' - x) := by
    intro x'
    have hpull : (fun θ' : ℝ =>
        Real.sin θ * (1 + Real.cos θ') * Real.cos (x' - x) * asyncDensity₀ (x', θ')) =
        fun θ' : ℝ =>
          (Real.sin θ * (1 / (4 * Real.pi ^ 2)) * Real.cos (x' - x)) * (1 + Real.cos θ') := by
      ext θ'
      simp only [asyncDensity₀_apply]
      ring
    rw [hpull, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_cos_sub_two_pi, mul_zero, mul_zero]

/-! ### Continuum Order Parameters and Vanishing in the Static Async State -/

/-- Continuum spatial order parameter
$R_x[\rho] = \int_0^{2\pi}\int_0^{2\pi} e^{i x'} \rho(x', \theta')\,d\theta'\,dx'$. -/
noncomputable def continuumOrderX (ρ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (x' : ℂ)) * (ρ (x', θ') : ℂ)

/-- Continuum phase order parameter
$R_\theta[\rho] = \int_0^{2\pi}\int_0^{2\pi} e^{i \theta'} \rho(x', \theta')\,d\theta'\,dx'$. -/
noncomputable def continuumOrderTheta (ρ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ' : ℂ)) * (ρ (x', θ') : ℂ)

/-- Continuum sum-angle order parameter
$W_+[\rho] = \int_0^{2\pi}\int_0^{2\pi} e^{i(x' + \theta')} \rho(x', \theta')\,d\theta'\,dx'$. -/
noncomputable def continuumOrderPlus (ρ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((x' + θ' : ℝ) : ℂ)) * (ρ (x', θ') : ℂ)

/-- Continuum difference-angle order parameter
$W_-[\rho] = \int_0^{2\pi}\int_0^{2\pi} e^{i(x' - \theta')} \rho(x', \theta')\,d\theta'\,dx'$. -/
noncomputable def continuumOrderMinus (ρ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((x' - θ' : ℝ) : ℂ)) * (ρ (x', θ') : ℂ)

/-- Continuum second-harmonic spatial order parameter
$R_{2x}[\rho] = \int_0^{2\pi}\int_0^{2\pi} e^{2 i x'} \rho(x', \theta')\,d\theta'\,dx'$. -/
noncomputable def continuumOrder2X (ρ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((2 * x' : ℝ) : ℂ)) * (ρ (x', θ') : ℂ)

/-- Continuum second-harmonic phase order parameter
$R_{2\theta}[\rho] =
  \int_0^{2\pi}\int_0^{2\pi} e^{2 i \theta'} \rho(x', \theta')\,d\theta'\,dx'$. -/
noncomputable def continuumOrder2Theta (ρ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((2 * θ' : ℝ) : ℂ)) * (ρ (x', θ') : ℂ)

private lemma integral_exp_I_int_mul_two_pi (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) = 0 := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by
    simp [c, Complex.I_ne_zero, hk]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ => c⁻¹ * Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t :=
      (Complex.hasDerivAt_exp _).comp t h1
    convert h2.const_mul c⁻¹ using 1
    field_simp [hc]
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
    simp
  rw [hexp2pi, hexp0, sub_self]

/-- Vanishing of $R_x[\rho_0]$ in the uniform static async state (line 134). -/
theorem continuumOrderX_asyncDensity₀ : continuumOrderX asyncDensity₀ = 0 := by
  unfold continuumOrderX
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (x' : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) =
        (2 * Real.pi : ℂ) * (1 / (4 * Real.pi ^ 2) : ℂ) *
          Complex.exp (Complex.I * (1 : ℤ) * (x' : ℂ)) := by
    intro x'
    simp only [asyncDensity₀_apply, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Int.cast_one, mul_one]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul_two_pi 1 one_ne_zero, mul_zero]

/-- Vanishing of $R_\theta[\rho_0]$ in the uniform static async state (line 134). -/
theorem continuumOrderTheta_asyncDensity₀ : continuumOrderTheta asyncDensity₀ = 0 := by
  unfold continuumOrderTheta
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ' : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) = 0 := by
    intro x'
    have hpull : (fun θ' : ℝ =>
        Complex.exp (Complex.I * (θ' : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) =
        fun θ' : ℝ => (1 / (4 * Real.pi ^ 2) : ℂ) *
          Complex.exp (Complex.I * (1 : ℤ) * (θ' : ℂ)) := by
      ext θ'
      simp only [asyncDensity₀_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Int.cast_one, mul_one]
      ring
    rw [hpull, intervalIntegral.integral_const_mul,
      integral_exp_I_int_mul_two_pi 1 one_ne_zero, mul_zero]
  simp_rw [hinner]
  simp only [intervalIntegral.integral_zero]

/-- Vanishing of $W_+[\rho_0]$ in the uniform static async state (line 134). -/
theorem continuumOrderPlus_asyncDensity₀ : continuumOrderPlus asyncDensity₀ = 0 := by
  unfold continuumOrderPlus
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((x' + θ' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) = 0 := by
    intro x'
    have hpull : (fun θ' : ℝ =>
        Complex.exp (Complex.I * ((x' + θ' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) =
        fun θ' : ℝ => (Complex.exp (Complex.I * (x' : ℂ)) * (1 / (4 * Real.pi ^ 2) : ℂ)) *
          Complex.exp (Complex.I * (1 : ℤ) * (θ' : ℂ)) := by
      ext θ'
      simp only [asyncDensity₀_apply, Complex.ofReal_add, mul_add, Complex.exp_add,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Int.cast_one, mul_one]
      ring
    rw [hpull, intervalIntegral.integral_const_mul,
      integral_exp_I_int_mul_two_pi 1 one_ne_zero, mul_zero]
  simp_rw [hinner]
  simp only [intervalIntegral.integral_zero]

/-- Vanishing of $W_-[\rho_0]$ in the uniform static async state (line 134). -/
theorem continuumOrderMinus_asyncDensity₀ : continuumOrderMinus asyncDensity₀ = 0 := by
  unfold continuumOrderMinus
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((x' - θ' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) = 0 := by
    intro x'
    have hpull : (fun θ' : ℝ =>
        Complex.exp (Complex.I * ((x' - θ' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) =
        fun θ' : ℝ => (Complex.exp (Complex.I * (x' : ℂ)) * (1 / (4 * Real.pi ^ 2) : ℂ)) *
          Complex.exp (Complex.I * (-1 : ℤ) * (θ' : ℂ)) := by
      ext θ'
      have harg : Complex.I * ((x' - θ' : ℝ) : ℂ) =
          Complex.I * (x' : ℂ) + Complex.I * (-1 : ℤ) * (θ' : ℂ) := by
        push_cast
        ring
      simp only [asyncDensity₀_apply, harg, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    rw [hpull, intervalIntegral.integral_const_mul,
      integral_exp_I_int_mul_two_pi (-1) (by decide), mul_zero]
  simp_rw [hinner]
  simp only [intervalIntegral.integral_zero]

/-- Vanishing of $R_{2x}[\rho_0]$ in the uniform static async state (line 134). -/
theorem continuumOrder2X_asyncDensity₀ : continuumOrder2X asyncDensity₀ = 0 := by
  unfold continuumOrder2X
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((2 * x' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) =
        (2 * Real.pi : ℂ) * (1 / (4 * Real.pi ^ 2) : ℂ) *
          Complex.exp (Complex.I * (2 : ℤ) * (x' : ℂ)) := by
    intro x'
    have harg : Complex.I * ((2 * x' : ℝ) : ℂ) = Complex.I * (2 : ℤ) * (x' : ℂ) := by
      push_cast
      ring
    rw [harg]
    simp only [asyncDensity₀_apply, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    integral_exp_I_int_mul_two_pi 2 (by decide), mul_zero]

/-- Vanishing of $R_{2\theta}[\rho_0]$ in the uniform static async state (line 134). -/
theorem continuumOrder2Theta_asyncDensity₀ : continuumOrder2Theta asyncDensity₀ = 0 := by
  unfold continuumOrder2Theta
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((2 * θ' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) = 0 := by
    intro x'
    have hpull : (fun θ' : ℝ =>
        Complex.exp (Complex.I * ((2 * θ' : ℝ) : ℂ)) * (asyncDensity₀ (x', θ') : ℂ)) =
        fun θ' : ℝ => (1 / (4 * Real.pi ^ 2) : ℂ) *
          Complex.exp (Complex.I * (2 : ℤ) * (θ' : ℂ)) := by
      ext θ'
      have harg : Complex.I * ((2 * θ' : ℝ) : ℂ) = Complex.I * (2 : ℤ) * (θ' : ℂ) := by
        push_cast
        ring
      rw [harg]
      simp only [asyncDensity₀_apply, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    rw [hpull, intervalIntegral.integral_const_mul,
      integral_exp_I_int_mul_two_pi 2 (by decide), mul_zero]
  simp_rw [hinner]
  simp only [intervalIntegral.integral_zero]

/-! ### Linearized Perturbed Order Parameters and Velocities -/

/-- Linearized sum-angle order parameter
$W_+^1[\gamma] = \int_0^{2\pi}\int_0^{2\pi} e^{i(x' + \theta')} \gamma(x', \theta')\,d\theta'\,dx'$
(Eq. (36)). -/
noncomputable def perturbedOrderPlus (γ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((x' + θ' : ℝ) : ℂ)) * (γ (x', θ') : ℂ)

lemma perturbedOrderPlus_def (γ : ℝ × ℝ → ℝ) :
    perturbedOrderPlus γ =
      ∫ x' in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((x' + θ' : ℝ) : ℂ)) * (γ (x', θ') : ℂ) := by
  rfl

/-- Linearized difference-angle order parameter
$W_-^1[\gamma] = \int_0^{2\pi}\int_0^{2\pi} e^{i(x' - \theta')} \gamma(x', \theta')\,d\theta'\,dx'$
(Eq. (36)). -/
noncomputable def perturbedOrderMinus (γ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((x' - θ' : ℝ) : ℂ)) * (γ (x', θ') : ℂ)

lemma perturbedOrderMinus_def (γ : ℝ × ℝ → ℝ) :
    perturbedOrderMinus γ =
      ∫ x' in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((x' - θ' : ℝ) : ℂ)) * (γ (x', θ') : ℂ) := by
  rfl

/-- Linearized spatial order parameter
$R_x^1[\gamma] = \int_0^{2\pi}\int_0^{2\pi} e^{i x'} \gamma(x', \theta')\,d\theta'\,dx'$
(line 397). -/
noncomputable def perturbedOrderX (γ : ℝ × ℝ → ℝ) : ℂ :=
  ∫ x' in (0 : ℝ)..(2 * Real.pi),
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (x' : ℂ)) * (γ (x', θ') : ℂ)

lemma perturbedOrderX_def (γ : ℝ × ℝ → ℝ) :
    perturbedOrderX γ =
      ∫ x' in (0 : ℝ)..(2 * Real.pi),
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (x' : ℂ)) * (γ (x', θ') : ℂ) := by
  rfl

/-- Linearized spatial velocity $v_1^x[\gamma](x, \theta)$ (Eqs. (34)–(35)). -/
noncomputable def perturbedVelocityX (J : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  (J / 2) *
    (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
      perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im

@[simp]
lemma perturbedVelocityX_apply (J : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    perturbedVelocityX J γ x θ =
      (J / 2) *
        (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im := by
  rfl

/-- Linearized phase velocity $v_1^\theta[\gamma](x, \theta)$ (Eqs. (34)–(35)). -/
noncomputable def perturbedVelocityTheta (K : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  -(K / 4) *
    (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) -
      perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
      perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) -
      perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
      2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) -
      2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im

@[simp]
lemma perturbedVelocityTheta_apply (K : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    perturbedVelocityTheta K γ x θ =
      -(K / 4) *
        (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) -
          perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) -
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) -
          2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im := by
  rfl

private lemma im_exp_I_mul_sub_ofReal (a b r : ℝ) :
    (Complex.exp (Complex.I * (a : ℂ)) * (r : ℂ) *
      Complex.exp (-Complex.I * (b : ℂ))).im = Real.sin (a - b) * r := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) * (r : ℂ) *
      Complex.exp (-Complex.I * (b : ℂ)) =
      (r : ℂ) * Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) := by
    rw [mul_right_comm, ← Complex.exp_add]
    have harg : Complex.I * (a : ℂ) + -Complex.I * (b : ℂ) =
        ((a - b : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, mul_comm]
  rw [h1, Complex.im_ofReal_mul, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
    add_zero]
  norm_cast
  simp [mul_comm]

private noncomputable abbrev box2Pi : Set (ℝ × ℝ) :=
  Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)

private lemma integrableOn_exp_I_mul_ofReal {α : ℝ × ℝ → ℝ} (hα : Continuous α)
    {γ : ℝ × ℝ → ℝ} (hγ : IntegrableOn γ box2Pi) :
    IntegrableOn (fun z : ℝ × ℝ => Complex.exp (Complex.I * (α z : ℂ)) * (γ z : ℂ)) box2Pi := by
  have hγC : Integrable (fun z : ℝ × ℝ => (γ z : ℂ)) (volume.restrict box2Pi) :=
    hγ.ofReal
  have hexp_meas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => Complex.exp (Complex.I * (α z : ℂ))) (volume.restrict box2Pi) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hα))).aestronglyMeasurable
  refine hγC.bdd_mul hexp_meas (c := 1) (ae_of_all _ fun z => ?_)
  rw [mul_comm]
  exact (Complex.norm_exp_ofReal_mul_I (α z)).le

private lemma doubleIntervalIntegral_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} (hf : IntegrableOn f box2Pi) :
    (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), f (x', θ')) =
      ∫ z in box2Pi, f z := by
  have h0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le h0]
  exact (MeasureTheory.setIntegral_prod f hf).symm

private lemma perturbedOrder_mul_exp_im {α : ℝ × ℝ → ℝ} (hα : Continuous α)
    {γ : ℝ × ℝ → ℝ} (hγ : IntegrableOn γ box2Pi) (β : ℝ) :
    ((∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (α (x', θ') : ℂ)) * (γ (x', θ') : ℂ)) *
      Complex.exp (-Complex.I * (β : ℂ))).im =
      ∫ z in box2Pi, Real.sin (α z - β) * γ z := by
  have hint := integrableOn_exp_I_mul_ofReal hα hγ
  rw [doubleIntervalIntegral_eq_setIntegral hint,
    ← MeasureTheory.integral_mul_const,
    ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (hint.mul_const _)]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Complex.imCLM_apply]
  exact im_exp_I_mul_sub_ofReal (α z) β (γ z)

private lemma integrableOn_sin_sub_mul {α : ℝ × ℝ → ℝ} (hα : Continuous α) (β : ℝ)
    {γ : ℝ × ℝ → ℝ} (hγ : IntegrableOn γ box2Pi) :
    IntegrableOn (fun z : ℝ × ℝ => Real.sin (α z - β) * γ z) box2Pi := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => Real.sin (α z - β))
      (volume.restrict box2Pi) :=
    (Real.continuous_sin.comp (hα.sub continuous_const)).aestronglyMeasurable
  exact hγ.bdd_mul hmeas (c := 1) (ae_of_all _ fun z => (Real.abs_sin_le_one _))

private lemma integrableOn_sin_mul_cos_mul (x θ : ℝ)
    {γ : ℝ × ℝ → ℝ} (hγ : IntegrableOn γ box2Pi) :
    IntegrableOn (fun z : ℝ × ℝ =>
      Real.sin (z.1 - x) * Real.cos (z.2 - θ) * γ z) box2Pi := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => Real.sin (z.1 - x) * Real.cos (z.2 - θ))
      (volume.restrict box2Pi) :=
    ((Real.continuous_sin.comp (continuous_fst.sub continuous_const)).mul
      (Real.continuous_cos.comp (continuous_snd.sub continuous_const))).aestronglyMeasurable
  refine hγ.bdd_mul hmeas (c := 1) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |Real.sin (z.1 - x)| * |Real.cos (z.2 - θ)|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma integrableOn_winfree_kernel_mul (x θ : ℝ)
    {γ : ℝ × ℝ → ℝ} (hγ : IntegrableOn γ box2Pi) :
    IntegrableOn (fun z : ℝ × ℝ =>
      Real.sin θ * (1 + Real.cos z.2) * Real.cos (z.1 - x) * γ z) box2Pi := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ => Real.sin θ * (1 + Real.cos z.2) * Real.cos (z.1 - x))
      (volume.restrict box2Pi) :=
    ((continuous_const.mul (continuous_const.add
      (Real.continuous_cos.comp continuous_snd))).mul
      (Real.continuous_cos.comp (continuous_fst.sub continuous_const))).aestronglyMeasurable
  refine hγ.bdd_mul hmeas (c := 2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have h2 : |1 + Real.cos z.2| ≤ 2 := by
    calc |1 + Real.cos z.2| ≤ |1| + |Real.cos z.2| := abs_add_le _ _
      _ ≤ 1 + 1 := by simp [Real.abs_cos_le_one]
      _ = 2 := by norm_num
  have h3 : |Real.cos (z.1 - x)| ≤ 1 := Real.abs_cos_le_one _
  calc |Real.sin θ| * |1 + Real.cos z.2| * |Real.cos (z.1 - x)|
      ≤ 1 * 2 * 1 := by gcongr
    _ = 2 := by norm_num

private lemma sin_mul_cos_diff_eq (x' θ' x θ : ℝ) :
    Real.sin (x' - x) * Real.cos (θ' - θ) =
      (Real.sin ((x' + θ') - (x + θ)) + Real.sin ((x' - θ') - (x - θ))) / 2 := by
  simp only [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
  ring

/-- Exact order-parameter identity $v_x[\gamma](x, \theta) = v_1^x[\gamma](x, \theta)$ for
every integrable perturbation $\gamma$ on $[0, 2\pi]^2$. -/
theorem continuumVelocityX_eq_perturbed (J : ℝ) (γ : ℝ × ℝ → ℝ)
    (hγ : IntegrableOn γ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) (x θ : ℝ) :
    continuumVelocityX J γ x θ = perturbedVelocityX J γ x θ := by
  have hαp : Continuous (fun z : ℝ × ℝ => z.1 + z.2) := continuous_fst.add continuous_snd
  have hαm : Continuous (fun z : ℝ × ℝ => z.1 - z.2) := continuous_fst.sub continuous_snd
  rw [continuumVelocityX_apply, perturbedVelocityX_apply, Complex.add_im,
    perturbedOrderPlus_def, perturbedOrderMinus_def,
    perturbedOrder_mul_exp_im hαp hγ (x + θ),
    perturbedOrder_mul_exp_im hαm hγ (x - θ),
    ← MeasureTheory.integral_add (integrableOn_sin_sub_mul hαp (x + θ) hγ)
      (integrableOn_sin_sub_mul hαm (x - θ) hγ),
    doubleIntervalIntegral_eq_setIntegral (integrableOn_sin_mul_cos_mul x θ hγ),
    ← MeasureTheory.integral_const_mul (J / 2),
    ← MeasureTheory.integral_const_mul J]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [sin_mul_cos_diff_eq z.1 z.2 x θ]
  ring

/-- Exact order-parameter identity $v_\theta[\gamma](x, \theta) = v_1^\theta[\gamma](x, \theta)$
for every integrable perturbation $\gamma$ on $[0, 2\pi]^2$. -/
theorem continuumVelocityTheta_eq_perturbed (K : ℝ) (γ : ℝ × ℝ → ℝ)
    (hγ : IntegrableOn γ (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi))) (x θ : ℝ) :
    continuumVelocityTheta K γ x θ = perturbedVelocityTheta K γ x θ := by
  have hαp : Continuous (fun z : ℝ × ℝ => z.1 + z.2) := continuous_fst.add continuous_snd
  have hαm : Continuous (fun z : ℝ × ℝ => z.1 - z.2) := continuous_fst.sub continuous_snd
  have hαx : Continuous (fun z : ℝ × ℝ => z.1) := continuous_fst
  have h2x : (2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im =
      2 * (perturbedOrderX γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [this, mul_assoc, Complex.im_ofReal_mul]
  have h2x' : (2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im =
      2 * (perturbedOrderX γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im := by
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [this, mul_assoc, Complex.im_ofReal_mul]
  rw [continuumVelocityTheta_apply, perturbedVelocityTheta_apply]
  simp only [Complex.add_im, Complex.sub_im, h2x, h2x']
  rw [perturbedOrderPlus_def, perturbedOrderMinus_def, perturbedOrderX_def,
    perturbedOrder_mul_exp_im hαp hγ (x - θ),
    perturbedOrder_mul_exp_im hαp hγ (x + θ),
    perturbedOrder_mul_exp_im hαm hγ (x - θ),
    perturbedOrder_mul_exp_im hαm hγ (x + θ),
    perturbedOrder_mul_exp_im hαx hγ (x - θ),
    perturbedOrder_mul_exp_im hαx hγ (x + θ)]
  have hi1 := integrableOn_sin_sub_mul hαp (x - θ) hγ
  have hi2 := integrableOn_sin_sub_mul hαp (x + θ) hγ
  have hi3 := integrableOn_sin_sub_mul hαm (x - θ) hγ
  have hi4 := integrableOn_sin_sub_mul hαm (x + θ) hγ
  have hi5 := integrableOn_sin_sub_mul hαx (x - θ) hγ
  have hi6 := integrableOn_sin_sub_mul hαx (x + θ) hγ
  have h123 := MeasureTheory.integral_add (hi1.sub hi2) hi3
  have h1234 := MeasureTheory.integral_sub ((hi1.sub hi2).add hi3) hi4
  have h12345 := MeasureTheory.integral_add (((hi1.sub hi2).add hi3).sub hi4) (hi5.const_mul 2)
  have h123456 := MeasureTheory.integral_sub
    ((((hi1.sub hi2).add hi3).sub hi4).add (hi5.const_mul 2)) (hi6.const_mul 2)
  dsimp only [Pi.sub_apply, Pi.add_apply] at h123 h1234 h12345 h123456
  rw [← MeasureTheory.integral_const_mul 2, ← MeasureTheory.integral_const_mul 2,
    ← MeasureTheory.integral_sub hi1 hi2,
    ← h123, ← h1234, ← h12345, ← h123456,
    doubleIntervalIntegral_eq_setIntegral (integrableOn_winfree_kernel_mul x θ hγ),
    ← MeasureTheory.integral_const_mul (-K),
    ← MeasureTheory.integral_const_mul (-(K / 4))]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have htrig : Real.sin θ * (1 + Real.cos z.2) * Real.cos (z.1 - x) =
      ((Real.sin ((z.1 + z.2) - (x - θ)) - Real.sin ((z.1 + z.2) - (x + θ))) +
        (Real.sin ((z.1 - z.2) - (x - θ)) - Real.sin ((z.1 - z.2) - (x + θ)))) / 4 +
      (Real.sin (z.1 - (x - θ)) - Real.sin (z.1 - (x + θ))) / 2 := by
    simp only [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
    ring
  rw [htrig]
  ring

/-! ### Derivatives, Linearized Continuity Equation, and Fourier Mode Projections -/

private lemma hasDerivAt_im_mul_exp_neg_I_add (W : ℂ) (θ x : ℝ) :
    HasDerivAt (fun x' : ℝ => (W * Complex.exp (-Complex.I * ((x' + θ : ℝ) : ℂ))).im)
      (-(W * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re) x := by
  have harg : HasDerivAt (fun x' : ℝ => -Complex.I * ((x' + θ : ℝ) : ℂ)) (-Complex.I) x := by
    have h1 : HasDerivAt (fun x' : ℝ => ((x' + θ : ℝ) : ℂ)) 1 x := by
      simpa using ((hasDerivAt_id x).add_const θ).ofReal_comp
    simpa using h1.const_mul (-Complex.I)
  have hexp := (Complex.hasDerivAt_exp _).comp x harg
  have hmul := hexp.const_mul W
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hmul
  convert him using 1
  · ext x'
    rfl
  · simp only [Complex.imCLM_apply]
    set Z : ℂ := W * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))
    have hZ : W * (Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) * -Complex.I) =
        -Complex.I * Z := by
      dsimp [Z]
      ring
    rw [hZ]
    simp [Complex.mul_im]

private lemma hasDerivAt_im_mul_exp_neg_I_sub_theta (W : ℂ) (x θ : ℝ) :
    HasDerivAt (fun θ' : ℝ => (W * Complex.exp (-Complex.I * ((x - θ' : ℝ) : ℂ))).im)
      ((W * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re) θ := by
  have harg : HasDerivAt (fun θ' : ℝ => -Complex.I * ((x - θ' : ℝ) : ℂ)) Complex.I θ := by
    have h1 : HasDerivAt (fun θ' : ℝ => ((x - θ' : ℝ) : ℂ)) (-1) θ := by
      simpa using ((hasDerivAt_const θ x).sub (hasDerivAt_id θ)).ofReal_comp
    simpa using h1.const_mul (-Complex.I)
  have hexp := (Complex.hasDerivAt_exp _).comp θ harg
  have hmul := hexp.const_mul W
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hmul
  convert him using 1
  · ext θ'
    rfl
  · simp only [Complex.imCLM_apply]
    set Z : ℂ := W * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))
    have hZ : W * (Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) * Complex.I) =
        Complex.I * Z := by
      dsimp [Z]
      ring
    rw [hZ]
    simp [Complex.mul_im]

private lemma hasDerivAt_im_mul_exp_neg_I_add_theta (W : ℂ) (x θ : ℝ) :
    HasDerivAt (fun θ' : ℝ => (W * Complex.exp (-Complex.I * ((x + θ' : ℝ) : ℂ))).im)
      (-(W * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re) θ := by
  have harg : HasDerivAt (fun θ' : ℝ => -Complex.I * ((x + θ' : ℝ) : ℂ)) (-Complex.I) θ := by
    have h1 : HasDerivAt (fun θ' : ℝ => ((x + θ' : ℝ) : ℂ)) 1 θ := by
      simpa using ((hasDerivAt_const θ x).add (hasDerivAt_id θ)).ofReal_comp
    simpa using h1.const_mul (-Complex.I)
  have hexp := (Complex.hasDerivAt_exp _).comp θ harg
  have hmul := hexp.const_mul W
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hmul
  convert him using 1
  · ext θ'
    rfl
  · simp only [Complex.imCLM_apply]
    set Z : ℂ := W * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))
    have hZ : W * (Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) * -Complex.I) =
        -Complex.I * Z := by
      dsimp [Z]
      ring
    rw [hZ]
    simp [Complex.mul_im]

/-- Spatial derivative $\partial_x v_1^x$ (Eq. (38)):
$\partial_x v_1^x = -\frac{J}{2} \mathrm{Re}\big(W_+^1 e^{-i(x+\theta)}
  + W_-^1 e^{-i(x-\theta)}\big)$. -/
theorem hasDerivAt_perturbedVelocityX (J : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    HasDerivAt (fun x' : ℝ => perturbedVelocityX J γ x' θ)
      (-(J / 2) *
        (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re) x := by
  have h1 := hasDerivAt_im_mul_exp_neg_I_add (perturbedOrderPlus γ) θ x
  have h2 := hasDerivAt_im_mul_exp_neg_I_add (perturbedOrderMinus γ) (-θ) x
  have h2' : HasDerivAt (fun x' : ℝ =>
      (perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x' - θ : ℝ) : ℂ))).im)
      (-(perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re) x := by
    simpa [sub_eq_add_neg] using h2
  have hcomb := (h1.add h2').const_mul (J / 2)
  convert hcomb using 1
  · ext x'
    simp [perturbedVelocityX_apply, Complex.add_im]
  · simp only [Complex.add_re]
    ring

/-- Phase derivative $\partial_\theta v_1^\theta$ (Eq. (38)):
$\partial_\theta v_1^\theta = -\frac{K}{4} \mathrm{Re}\big(W_+^1 e^{-i(x-\theta)}
  + W_+^1 e^{-i(x+\theta)} + W_-^1 e^{-i(x-\theta)} + W_-^1 e^{-i(x+\theta)}
  + 2 R_x^1 e^{-i(x-\theta)} + 2 R_x^1 e^{-i(x+\theta)}\big)$. -/
theorem hasDerivAt_perturbedVelocityTheta (K : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    HasDerivAt (fun θ' : ℝ => perturbedVelocityTheta K γ x θ')
      (-(K / 4) *
        (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) +
          perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) +
          2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re) θ := by
  have h1 := hasDerivAt_im_mul_exp_neg_I_sub_theta (perturbedOrderPlus γ) x θ
  have h2 := hasDerivAt_im_mul_exp_neg_I_add_theta (perturbedOrderPlus γ) x θ
  have h3 := hasDerivAt_im_mul_exp_neg_I_sub_theta (perturbedOrderMinus γ) x θ
  have h4 := hasDerivAt_im_mul_exp_neg_I_add_theta (perturbedOrderMinus γ) x θ
  have h5 := hasDerivAt_im_mul_exp_neg_I_sub_theta (2 * perturbedOrderX γ) x θ
  have h6 := hasDerivAt_im_mul_exp_neg_I_add_theta (2 * perturbedOrderX γ) x θ
  have hcomb := (((((h1.sub h2).add h3).sub h4).add h5).sub h6).const_mul (-(K / 4))
  convert hcomb using 1
  · ext θ'
    simp [perturbedVelocityTheta_apply, Complex.add_im, Complex.sub_im]
  · simp only [Complex.add_re, sub_neg_eq_add]

/-- Linearized continuity right-hand side
$\dot{\gamma}(x, \theta) = -\rho_0 (\partial_x v_1^x + \partial_\theta v_1^\theta)$
(Eq. (39)). -/
noncomputable def linearizedContinuityRhs (J K : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) : ℝ :=
  -asyncDensity₀ (x, θ) *
    (deriv (fun x' : ℝ => perturbedVelocityX J γ x' θ) x +
      deriv (fun θ' : ℝ => perturbedVelocityTheta K γ x θ') θ)

/-- Explicit formula for $\dot{\gamma}(x, \theta)$ in terms of $W_+^1, W_-^1, R_x^1$
(Eq. (39)). -/
theorem linearizedContinuityRhs_eq (J K : ℝ) (γ : ℝ × ℝ → ℝ) (x θ : ℝ) :
    linearizedContinuityRhs J K γ x θ =
      ((2 * J + K) / (16 * Real.pi ^ 2)) *
        (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
      (K / (16 * Real.pi ^ 2)) *
        (perturbedOrderPlus γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) +
          perturbedOrderMinus γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ)) +
          2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ)) +
          2 * perturbedOrderX γ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re := by
  rw [linearizedContinuityRhs, (hasDerivAt_perturbedVelocityX J γ x θ).deriv,
    (hasDerivAt_perturbedVelocityTheta K γ x θ).deriv, asyncDensity₀_apply]
  simp only [Complex.add_re]
  ring

private lemma ofReal_re_eq_half_add_star (z : ℂ) :
    ((z.re : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (z + star z) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.add_re,
      Complex.star_def, Complex.conj_re, zero_mul, sub_zero]
    ring
  · simp [Complex.add_im, Complex.conj_im]

private lemma ofReal_re_mul_exp_neg_I (Z : ℂ) (φ : ℝ) :
    (((Z * Complex.exp (-Complex.I * (φ : ℂ))).re : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * (Z * Complex.exp (-Complex.I * (φ : ℂ)) +
        star Z * Complex.exp (Complex.I * (φ : ℂ))) := by
  rw [ofReal_re_eq_half_add_star, star_mul', Complex.star_def, ← Complex.exp_conj]
  simp

private lemma doubleIntegral_exp_I_linear (a b : ℤ) :
    (∫ x' in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((a : ℂ) * (x' : ℂ) + (b : ℂ) * (θ' : ℂ)))) =
      if a = 0 ∧ b = 0 then ((4 * Real.pi ^ 2 : ℝ) : ℂ) else 0 := by
  have hsplit : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((a : ℂ) * (x' : ℂ) + (b : ℂ) * (θ' : ℂ)))) =
        Complex.exp (Complex.I * (a : ℂ) * (x' : ℂ)) *
          ∫ θ' in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (b : ℂ) * (θ' : ℂ)) := by
    intro x'
    have hfun : (fun θ' : ℝ =>
        Complex.exp (Complex.I * ((a : ℂ) * (x' : ℂ) + (b : ℂ) * (θ' : ℂ)))) =
        fun θ' : ℝ => Complex.exp (Complex.I * (a : ℂ) * (x' : ℂ)) *
          Complex.exp (Complex.I * (b : ℂ) * (θ' : ℂ)) := by
      ext θ'
      have harg : Complex.I * ((a : ℂ) * (x' : ℂ) + (b : ℂ) * (θ' : ℂ)) =
          Complex.I * (a : ℂ) * (x' : ℂ) + Complex.I * (b : ℂ) * (θ' : ℂ) := by ring
      rw [harg, Complex.exp_add]
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_mul_const]
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, mul_zero, zero_mul]
    rw [Complex.exp_zero, intervalIntegral.integral_const]
    by_cases ha : a = 0
    · subst ha
      simp only [Int.cast_zero, mul_zero, zero_mul, ↓reduceIte, and_self]
      rw [Complex.exp_zero, intervalIntegral.integral_const]
      simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow]
      ring
    · simp only [ha, false_and, ↓reduceIte,
        integral_exp_I_int_mul_two_pi a ha, zero_mul]
  · simp only [hb, and_false, ↓reduceIte,
      integral_exp_I_int_mul_two_pi b hb, mul_zero]

private lemma fourier_proj_re_mode (a₀ b₀ a₁ b₁ : ℤ) (ha_ne : a₀ + a₁ ≠ 0) (Z : ℂ) :
    (∫ x' in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
          (((Z * Complex.exp (-Complex.I *
            (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ)) =
      if a₀ = a₁ ∧ b₀ = b₁ then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * Z else 0 := by
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
          (((Z * Complex.exp (-Complex.I *
            (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) * Z *
          (∫ θ' in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((a₀ - a₁ : ℤ) : ℂ) * (x' : ℂ) +
              ((b₀ - b₁ : ℤ) : ℂ) * (θ' : ℂ)))) +
        ((1 / 2 : ℝ) : ℂ) * star Z *
          (∫ θ' in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((a₀ + a₁ : ℤ) : ℂ) * (x' : ℂ) +
              ((b₀ + b₁ : ℤ) : ℂ) * (θ' : ℂ)))) := by
    intro x'
    have h1 : IntervalIntegrable (fun θ' : ℝ =>
        ((1 / 2 : ℝ) : ℂ) * Z *
          Complex.exp (Complex.I * (((a₀ - a₁ : ℤ) : ℂ) * (x' : ℂ) +
            ((b₀ - b₁ : ℤ) : ℂ) * (θ' : ℂ)))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    have h2 : IntervalIntegrable (fun θ' : ℝ =>
        ((1 / 2 : ℝ) : ℂ) * star Z *
          Complex.exp (Complex.I * (((a₀ + a₁ : ℤ) : ℂ) * (x' : ℂ) +
            ((b₀ + b₁ : ℤ) : ℂ) * (θ' : ℂ)))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    have hcongr : (fun θ' : ℝ =>
        Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
          (((Z * Complex.exp (-Complex.I *
            (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ)) =
        fun θ' : ℝ =>
          ((1 / 2 : ℝ) : ℂ) * Z *
            Complex.exp (Complex.I * (((a₀ - a₁ : ℤ) : ℂ) * (x' : ℂ) +
              ((b₀ - b₁ : ℤ) : ℂ) * (θ' : ℂ))) +
          ((1 / 2 : ℝ) : ℂ) * star Z *
            Complex.exp (Complex.I * (((a₀ + a₁ : ℤ) : ℂ) * (x' : ℂ) +
              ((b₀ + b₁ : ℤ) : ℂ) * (θ' : ℂ))) := by
      ext θ'
      rw [ofReal_re_mul_exp_neg_I]
      have he1 : Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
          Complex.exp (-Complex.I * (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((a₀ - a₁ : ℤ) : ℂ) * (x' : ℂ) +
            ((b₀ - b₁ : ℤ) : ℂ) * (θ' : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have he2 : Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
          Complex.exp (Complex.I * (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((a₀ + a₁ : ℤ) : ℂ) * (x' : ℂ) +
            ((b₀ + b₁ : ℤ) : ℂ) * (θ' : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
            (((1 / 2 : ℝ) : ℂ) * (Z * Complex.exp (-Complex.I *
              (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ)) +
              star Z * Complex.exp (Complex.I *
                (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))))
          = ((1 / 2 : ℝ) : ℂ) * Z *
              (Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
                Complex.exp (-Complex.I * (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))) +
            ((1 / 2 : ℝ) : ℂ) * star Z *
              (Complex.exp (Complex.I * ((a₀ : ℂ) * (x' : ℂ) + (b₀ : ℂ) * (θ' : ℂ))) *
                Complex.exp (Complex.I * (((a₁ : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))) := by ring
        _ = _ := by rw [he1, he2]
    rw [hcongr, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  have ho1 : IntervalIntegrable (fun x' : ℝ =>
      ((1 / 2 : ℝ) : ℂ) * Z *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((a₀ - a₁ : ℤ) : ℂ) * (x' : ℂ) +
            ((b₀ - b₁ : ℤ) : ℂ) * (θ' : ℂ)))) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have ho2 : IntervalIntegrable (fun x' : ℝ =>
      ((1 / 2 : ℝ) : ℂ) * star Z *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((a₀ + a₁ : ℤ) : ℂ) * (x' : ℂ) +
            ((b₀ + b₁ : ℤ) : ℂ) * (θ' : ℂ)))) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add ho1 ho2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    doubleIntegral_exp_I_linear (a₀ - a₁) (b₀ - b₁),
    doubleIntegral_exp_I_linear (a₀ + a₁) (b₀ + b₁)]
  simp only [ha_ne, false_and, ↓reduceIte, mul_zero, add_zero]
  by_cases hres : a₀ = a₁ ∧ b₀ = b₁
  · rcases hres with ⟨rfl, rfl⟩
    simp only [sub_self, and_self, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · have hsub_ne : ¬(a₀ - a₁ = 0 ∧ b₀ - b₁ = 0) := by
      rintro ⟨ha, hb⟩
      exact hres ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
    simp [hres, hsub_ne]

private lemma fourier_proj_re_mode_one (b₀ b₁ : ℤ) (Z : ℂ) :
    (∫ x' in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
          (((Z * Complex.exp (-Complex.I *
            (((1 : ℝ) * x' + (b₁ : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ)) =
      if b₀ = b₁ then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * Z else 0 := by
  simpa using fourier_proj_re_mode 1 b₀ 1 b₁ (by decide) Z

private lemma fourier_proj_linearizedContinuityRhs (J K : ℝ) (γ : ℝ × ℝ → ℝ) (b₀ : ℤ) :
    (∫ x' in (0 : ℝ)..(2 * Real.pi),
      ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
          (linearizedContinuityRhs J K γ x' θ' : ℂ)) =
      (if b₀ = 1 then ((J / 4 + K / 8 : ℝ) : ℂ) else if b₀ = -1 then ((K / 8 : ℝ) : ℂ) else 0) *
        perturbedOrderPlus γ +
      (if b₀ = 1 then ((K / 8 : ℝ) : ℂ) else if b₀ = -1 then
        ((J / 4 + K / 8 : ℝ) : ℂ) else 0) *
        perturbedOrderMinus γ +
      (if b₀ = 1 ∨ b₀ = -1 then ((K / 4 : ℝ) : ℂ) else 0) *
        perturbedOrderX γ := by
  let c₁ : ℂ := (((2 * J + K) / (16 * Real.pi ^ 2) : ℝ) : ℂ)
  let c₂ : ℂ := ((K / (16 * Real.pi ^ 2) : ℝ) : ℂ)
  let t₁ (x' θ' : ℝ) : ℂ :=
    c₁ * (Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
      (((perturbedOrderPlus γ * Complex.exp (-Complex.I *
        (((1 : ℝ) * x' + (1 : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ))
  let t₂ (x' θ' : ℝ) : ℂ :=
    c₁ * (Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
      (((perturbedOrderMinus γ * Complex.exp (-Complex.I *
        (((1 : ℝ) * x' + (-1 : ℤ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ))
  let t₃ (x' θ' : ℝ) : ℂ :=
    c₂ * (Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
      (((perturbedOrderPlus γ * Complex.exp (-Complex.I *
        (((1 : ℝ) * x' + (-1 : ℤ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ))
  let t₄ (x' θ' : ℝ) : ℂ :=
    c₂ * (Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
      (((perturbedOrderMinus γ * Complex.exp (-Complex.I *
        (((1 : ℝ) * x' + (1 : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ))
  let t₅ (x' θ' : ℝ) : ℂ :=
    c₂ * (Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
      ((((2 * perturbedOrderX γ) * Complex.exp (-Complex.I *
        (((1 : ℝ) * x' + (-1 : ℤ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ))
  let t₆ (x' θ' : ℝ) : ℂ :=
    c₂ * (Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
      ((((2 * perturbedOrderX γ) * Complex.exp (-Complex.I *
        (((1 : ℝ) * x' + (1 : ℝ) * θ' : ℝ) : ℂ))).re : ℝ) : ℂ))
  have hpoint : ∀ x' θ' : ℝ,
      Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
        (linearizedContinuityRhs J K γ x' θ' : ℂ) =
      t₁ x' θ' + t₂ x' θ' + t₃ x' θ' + t₄ x' θ' + t₅ x' θ' + t₆ x' θ' := by
    intro x' θ'
    rw [linearizedContinuityRhs_eq]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.add_re, Int.cast_one,
      Int.cast_neg, one_mul, neg_one_mul, ← sub_eq_add_neg, t₁, t₂, t₃, t₄, t₅, t₆, c₁, c₂]
    ring
  have hinner : ∀ x' : ℝ,
      (∫ θ' in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((1 : ℤ) * (x' : ℂ) + (b₀ : ℤ) * (θ' : ℂ))) *
          (linearizedContinuityRhs J K γ x' θ' : ℂ)) =
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), t₁ x' θ') +
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), t₂ x' θ') +
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), t₃ x' θ') +
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), t₄ x' θ') +
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), t₅ x' θ') +
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), t₆ x' θ') := by
    intro x'
    have hi1 : IntervalIntegrable (t₁ x') volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold t₁; fun_prop) 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (t₂ x') volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold t₂; fun_prop) 0 (2 * Real.pi)
    have hi3 : IntervalIntegrable (t₃ x') volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold t₃; fun_prop) 0 (2 * Real.pi)
    have hi4 : IntervalIntegrable (t₄ x') volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold t₄; fun_prop) 0 (2 * Real.pi)
    have hi5 : IntervalIntegrable (t₅ x') volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold t₅; fun_prop) 0 (2 * Real.pi)
    have hi6 : IntervalIntegrable (t₆ x') volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by unfold t₆; fun_prop) 0 (2 * Real.pi)
    simp_rw [hpoint x']
    rw [intervalIntegral.integral_add ((((hi1.add hi2).add hi3).add hi4).add hi5) hi6,
      intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2]
  simp_rw [hinner]
  have ho1 : IntervalIntegrable (fun x' => ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₁ x' θ')
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold t₁; fun_prop) 0 (2 * Real.pi)
  have ho2 : IntervalIntegrable (fun x' => ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₂ x' θ')
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold t₂; fun_prop) 0 (2 * Real.pi)
  have ho3 : IntervalIntegrable (fun x' => ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₃ x' θ')
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold t₃; fun_prop) 0 (2 * Real.pi)
  have ho4 : IntervalIntegrable (fun x' => ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₄ x' θ')
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold t₄; fun_prop) 0 (2 * Real.pi)
  have ho5 : IntervalIntegrable (fun x' => ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₅ x' θ')
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold t₅; fun_prop) 0 (2 * Real.pi)
  have ho6 : IntervalIntegrable (fun x' => ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₆ x' θ')
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold t₆; fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add ((((ho1.add ho2).add ho3).add ho4).add ho5) ho6,
    intervalIntegral.integral_add (((ho1.add ho2).add ho3).add ho4) ho5,
    intervalIntegral.integral_add ((ho1.add ho2).add ho3) ho4,
    intervalIntegral.integral_add (ho1.add ho2) ho3,
    intervalIntegral.integral_add ho1 ho2]
  have hp1 : (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₁ x' θ') =
      c₁ * (if b₀ = 1 then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * perturbedOrderPlus γ else 0) := by
    simpa only [t₁, intervalIntegral.integral_const_mul, Int.cast_one] using
      congr_arg (c₁ * ·) (fourier_proj_re_mode_one b₀ 1 (perturbedOrderPlus γ))
  have hp2 : (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₂ x' θ') =
      c₁ * (if b₀ = -1 then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * perturbedOrderMinus γ else 0) := by
    simpa only [t₂, intervalIntegral.integral_const_mul] using
      congr_arg (c₁ * ·) (fourier_proj_re_mode_one b₀ (-1) (perturbedOrderMinus γ))
  have hp3 : (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₃ x' θ') =
      c₂ * (if b₀ = -1 then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * perturbedOrderPlus γ else 0) := by
    simpa only [t₃, intervalIntegral.integral_const_mul] using
      congr_arg (c₂ * ·) (fourier_proj_re_mode_one b₀ (-1) (perturbedOrderPlus γ))
  have hp4 : (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₄ x' θ') =
      c₂ * (if b₀ = 1 then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * perturbedOrderMinus γ else 0) := by
    simpa only [t₄, intervalIntegral.integral_const_mul, Int.cast_one] using
      congr_arg (c₂ * ·) (fourier_proj_re_mode_one b₀ 1 (perturbedOrderMinus γ))
  have hp5 : (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₅ x' θ') =
      c₂ * (if b₀ = -1 then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * (2 * perturbedOrderX γ) else 0) := by
    simpa only [t₅, intervalIntegral.integral_const_mul] using
      congr_arg (c₂ * ·) (fourier_proj_re_mode_one b₀ (-1) (2 * perturbedOrderX γ))
  have hp6 : (∫ x' in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi), t₆ x' θ') =
      c₂ * (if b₀ = 1 then ((2 * Real.pi ^ 2 : ℝ) : ℂ) * (2 * perturbedOrderX γ) else 0) := by
    simpa only [t₆, intervalIntegral.integral_const_mul, Int.cast_one] using
      congr_arg (c₂ * ·) (fourier_proj_re_mode_one b₀ 1 (2 * perturbedOrderX γ))
  rw [hp1, hp2, hp3, hp4, hp5, hp6]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1m1 : (1 : ℤ) ≠ -1 := by decide
  have hm11 : (-1 : ℤ) ≠ 1 := by decide
  by_cases hb1 : b₀ = 1
  · subst hb1
    simp only [↓reduceIte, h1m1, mul_zero, add_zero, or_false,
      c₁, c₂, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp [hpi]
    ring
  · by_cases hbm1 : b₀ = -1
    · subst hbm1
      simp only [hm11, ↓reduceIte, mul_zero, zero_add, add_zero, or_true,
        c₁, c₂, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      field_simp [hpi]
      ring
    · simp [hb1, hbm1]

/-- Exact projection of $\dot{\gamma}$ onto the $W_+^1$ Fourier mode $e^{i(x+\theta)}$
(line 400, with the $2\pi$ factor from the $\frac{1}{2\pi}$ Fourier prefactor in line 393). -/
theorem perturbedOrderPlus_linearizedContinuityRhs (J K : ℝ) (γ : ℝ × ℝ → ℝ) :
    perturbedOrderPlus (Function.uncurry (linearizedContinuityRhs J K γ)) =
      ((J / 4 + K / 8 : ℝ) : ℂ) * perturbedOrderPlus γ +
        ((K / 8 : ℝ) : ℂ) * perturbedOrderMinus γ +
        ((K / 4 : ℝ) : ℂ) * perturbedOrderX γ := by
  have h := fourier_proj_linearizedContinuityRhs J K γ 1
  simp only [Int.cast_one, one_mul, ↓reduceIte, true_or] at h
  rw [perturbedOrderPlus_def]
  convert h using 3
  simp [mul_add]

/-- Exact projection of $\dot{\gamma}$ onto the $W_-^1$ Fourier mode $e^{i(x-\theta)}$
(line 400, with the $2\pi$ factor from the $\frac{1}{2\pi}$ Fourier prefactor in line 393). -/
theorem perturbedOrderMinus_linearizedContinuityRhs (J K : ℝ) (γ : ℝ × ℝ → ℝ) :
    perturbedOrderMinus (Function.uncurry (linearizedContinuityRhs J K γ)) =
      ((K / 8 : ℝ) : ℂ) * perturbedOrderPlus γ +
        ((J / 4 + K / 8 : ℝ) : ℂ) * perturbedOrderMinus γ +
        ((K / 4 : ℝ) : ℂ) * perturbedOrderX γ := by
  have h := fourier_proj_linearizedContinuityRhs J K γ (-1)
  have hne : (-1 : ℤ) ≠ 1 := by decide
  simp only [hne, ↓reduceIte, or_true] at h
  rw [perturbedOrderMinus_def]
  convert h using 4
  ext θ'
  simp only [Function.uncurry_apply_pair, mul_eq_mul_right_iff, Complex.ofReal_eq_zero]
  left
  congr 1
  push_cast
  ring

/-- Exact projection of $\dot{\gamma}$ onto the $R_x^1$ Fourier mode $e^{i x}$ (line 401):
$\dot{R}_x^1 = 0$. -/
theorem perturbedOrderX_linearizedContinuityRhs (J K : ℝ) (γ : ℝ × ℝ → ℝ) :
    perturbedOrderX (Function.uncurry (linearizedContinuityRhs J K γ)) = 0 := by
  have h := fourier_proj_linearizedContinuityRhs J K γ 0
  have hne1 : (0 : ℤ) ≠ 1 := by decide
  have hnem1 : (0 : ℤ) ≠ -1 := by decide
  simp only [hne1, hnem1, ↓reduceIte, or_self, zero_mul, add_zero] at h
  rw [perturbedOrderX_def]
  convert h using 4
  ext θ'
  simp only [Function.uncurry_apply_pair, mul_eq_mul_right_iff, Complex.ofReal_eq_zero]
  left
  congr 1
  push_cast
  ring

/-! ### Async Stability Matrix, Characteristic Polynomial, and Linear Stability -/

/-- Exact $3 \times 3$ Fourier-projected continuity Jacobian on $(W_+^1, W_-^1, R_x^1)$
obtained directly from Eq. (39) without the $\frac{1}{2\pi}$ prefactor slip of line 393. -/
noncomputable def asyncContinuityJacobian (J K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![J / 4 + K / 8, K / 8, K / 4],
    ![K / 8, J / 4 + K / 8, K / 4],
    ![0, 0, 0]]

@[simp]
lemma asyncContinuityJacobian_apply (J K : ℝ) (i j : Fin 3) :
    asyncContinuityJacobian J K i j =
      ![![J / 4 + K / 8, K / 8, K / 4],
        ![K / 8, J / 4 + K / 8, K / 4],
        ![0, 0, 0]] i j := by
  rfl

/-- Exact matrix bridge linking the Fourier projections of `linearizedContinuityRhs`
(`perturbedOrderPlus_linearizedContinuityRhs`, `perturbedOrderMinus_linearizedContinuityRhs`,
`perturbedOrderX_linearizedContinuityRhs`) to `asyncContinuityJacobian J K`. -/
theorem perturbedOrder_linearizedContinuityRhs_eq_mulVec (J K : ℝ) (γ : ℝ × ℝ → ℝ) :
    ![perturbedOrderPlus (Function.uncurry (linearizedContinuityRhs J K γ)),
      perturbedOrderMinus (Function.uncurry (linearizedContinuityRhs J K γ)),
      perturbedOrderX (Function.uncurry (linearizedContinuityRhs J K γ))] =
      Matrix.mulVec ((asyncContinuityJacobian J K).map (fun r : ℝ => (r : ℂ)))
        ![perturbedOrderPlus γ, perturbedOrderMinus γ, perturbedOrderX γ] := by
  ext i
  match i with
  | 0 =>
    rw [perturbedOrderPlus_linearizedContinuityRhs]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 1 =>
    rw [perturbedOrderMinus_linearizedContinuityRhs]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 2 =>
    rw [perturbedOrderX_linearizedContinuityRhs]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- $3 \times 3$ continuum static async Jacobian $M_{\mathrm{async}}$ printed in lines 404–410,
which differs from `asyncContinuityJacobian J K` by the positive factor $\frac{1}{2\pi}$. -/
noncomputable def asyncJacobian (J K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![J / (8 * Real.pi) + K / (16 * Real.pi), K / (16 * Real.pi), K / (8 * Real.pi)],
    ![K / (16 * Real.pi), J / (8 * Real.pi) + K / (16 * Real.pi), K / (8 * Real.pi)],
    ![0, 0, 0]]

@[simp]
lemma asyncJacobian_apply (J K : ℝ) (i j : Fin 3) :
    asyncJacobian J K i j =
      ![![J / (8 * Real.pi) + K / (16 * Real.pi), K / (16 * Real.pi), K / (8 * Real.pi)],
        ![K / (16 * Real.pi), J / (8 * Real.pi) + K / (16 * Real.pi), K / (8 * Real.pi)],
        ![0, 0, 0]] i j := by
  rfl

/-- Exact scaling bridge between the true Fourier-projected continuity Jacobian
`asyncContinuityJacobian J K` and the printed matrix `asyncJacobian J K` (lines 393–410):
`asyncContinuityJacobian J K = (2 * Real.pi) • asyncJacobian J K`. -/
theorem asyncContinuityJacobian_eq_two_pi_smul (J K : ℝ) :
    asyncContinuityJacobian J K = (2 * Real.pi) • asyncJacobian J K := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  ext i j
  rcases i with ⟨_ | _ | _ | k, hk⟩ <;> rcases j with ⟨_ | _ | _ | l, hl⟩ <;>
    simp [asyncContinuityJacobian_apply, asyncJacobian_apply] <;> field_simp <;> ring

/-- Discrepancy theorem: for any $(J, K) \ne (0, 0)$, the printed matrix `asyncJacobian J K`
differs from the exact Fourier-projected PDE Jacobian `asyncContinuityJacobian J K`. -/
theorem asyncContinuityJacobian_ne_asyncJacobian {J K : ℝ} (hJK : J ≠ 0 ∨ K ≠ 0) :
    asyncContinuityJacobian J K ≠ asyncJacobian J K := by
  intro heq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases hJK with hJ | hK
  · have h00 := congr_fun (congr_fun heq 0) 0
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [asyncContinuityJacobian_apply, asyncJacobian_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h01
    have hsub : J / 4 = J / (8 * Real.pi) := by linarith
    field_simp at hsub
    linarith [Real.two_le_pi]
  · have h02 := congr_fun (congr_fun heq 0) 2
    simp only [asyncContinuityJacobian_apply, asyncJacobian_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h02
    field_simp at h02
    linarith [Real.two_le_pi]

/-- Exact characteristic polynomial of the Fourier-projected PDE Jacobian
`asyncContinuityJacobian J K`:
$\chi(X) = X \left(X - \frac{J}{4}\right) \left(X - \frac{J+K}{4}\right)$. -/
theorem charpoly_asyncContinuityJacobian (J K : ℝ) :
    (asyncContinuityJacobian J K).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (J / 4)) *
        (Polynomial.X - Polynomial.C ((J + K) / 4)) := by
  have h1 : K / 4 = 2 * (K / 8) := by ring
  have h2 : (J + K) / 4 = J / 4 + 2 * (K / 8) := by ring
  rw [h2]
  change (Matrix.charmatrix (asyncContinuityJacobian J K)).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, asyncContinuityJacobian_apply, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h1, Polynomial.C_0, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat,
    Fin.reduceEq, ↓reduceIte]
  ring

/-- The eigenvalues (roots of $\chi$ for `asyncContinuityJacobian J K`) are $0$, $\frac{J}{4}$,
and $\frac{J+K}{4}$. -/
theorem isRoot_charpoly_asyncContinuityJacobian_iff (J K lam : ℝ) :
    (asyncContinuityJacobian J K).charpoly.IsRoot lam ↔
      lam = 0 ∨ lam = J / 4 ∨ lam = (J + K) / 4 := by
  rw [charpoly_asyncContinuityJacobian]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, or_assoc]

/-- Exact characteristic polynomial of the paper's $M_{\mathrm{async}}$ (line 411):
$\chi_{M_{\mathrm{async}}}(X) =
  X \left(X - \frac{J}{8\pi}\right) \left(X - \frac{J+K}{8\pi}\right)$. -/
theorem charpoly_asyncJacobian (J K : ℝ) :
    (asyncJacobian J K).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (J / (8 * Real.pi))) *
        (Polynomial.X - Polynomial.C ((J + K) / (8 * Real.pi))) := by
  have h1 : K / (8 * Real.pi) = 2 * (K / (16 * Real.pi)) := by ring
  have h2 : (J + K) / (8 * Real.pi) = J / (8 * Real.pi) + 2 * (K / (16 * Real.pi)) := by ring
  rw [h2]
  change (Matrix.charmatrix (asyncJacobian J K)).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, asyncJacobian_apply, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h1, Polynomial.C_0, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat,
    Fin.reduceEq, ↓reduceIte]
  ring

/-- The eigenvalues (roots of $\chi_{M_{\mathrm{async}}}$) are $0$, $\frac{J}{8\pi}$, and
$\frac{J+K}{8\pi}$ (line 411). -/
theorem isRoot_charpoly_asyncJacobian_iff (J K lam : ℝ) :
    (asyncJacobian J K).charpoly.IsRoot lam ↔
      lam = 0 ∨ lam = J / (8 * Real.pi) ∨ lam = (J + K) / (8 * Real.pi) := by
  rw [charpoly_asyncJacobian]
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, or_assoc]

/-- Spectrum discrepancy counterexample at $K = 0, J \ne 0$: $\frac{J}{4}$ is a nonzero
eigenvalue of the true Fourier-projected PDE operator `asyncContinuityJacobian J 0`, whereas
$\frac{J}{4}$ is not a root of `(asyncJacobian J 0).charpoly`. -/
theorem not_isRoot_charpoly_asyncJacobian_quarter {J : ℝ} (hJ : J ≠ 0) :
    (asyncContinuityJacobian J 0).charpoly.IsRoot (J / 4) ∧
      ¬(asyncJacobian J 0).charpoly.IsRoot (J / 4) := by
  refine ⟨(isRoot_charpoly_asyncContinuityJacobian_iff J 0 (J / 4)).mpr (Or.inr (Or.inl rfl)), ?_⟩
  rw [isRoot_charpoly_asyncJacobian_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rintro (h0 | h1 | h2)
  · exact hJ (by linarith)
  · field_simp at h1
    linarith [Real.two_le_pi]
  · rw [add_zero] at h2
    field_simp at h2
    linarith [Real.two_le_pi]

private lemma charpoly_async_pair_stable_iff (a b : ℝ) :
    (Polynomial.rootMultiplicity 0
        (Polynomial.X * (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) = 1 ∧
      ∀ lam : ℝ,
        (Polynomial.X * (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).IsRoot
          lam → lam ≠ 0 → lam < 0) ↔
      a < 0 ∧ b < 0 := by
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)
  have hX_mult : Polynomial.rootMultiplicity 0 (Polynomial.X : Polynomial ℝ) = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 1
  have hP_eq : Polynomial.X * (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X * Q := by
    dsimp [Q]
    ring
  have hQ_ne : Q ≠ 0 := by
    intro hQ
    have hdeg := congr_arg Polynomial.natDegree hQ
    have ha_monic : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hb_monic : (Polynomial.X - Polynomial.C b).Monic := Polynomial.monic_X_sub_C b
    have hQ_monic : Q.Monic := ha_monic.mul hb_monic
    have hQ_deg : Q.natDegree = 2 := by
      dsimp [Q]
      rw [Polynomial.natDegree_mul ha_monic.ne_zero hb_monic.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    rw [hQ_deg, Polynomial.natDegree_zero] at hdeg
    omega
  have hXQ_ne : Polynomial.X * Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ_ne
  rw [hP_eq]
  constructor
  · rintro ⟨hmult, hneg⟩
    rw [Polynomial.rootMultiplicity_mul hXQ_ne, hX_mult] at hmult
    have hQmult : Polynomial.rootMultiplicity 0 Q = 0 := by omega
    have hQ0 : Q.eval 0 ≠ 0 := by
      intro h0
      have hpos : 0 < Polynomial.rootMultiplicity 0 Q :=
        (Polynomial.rootMultiplicity_pos hQ_ne).mpr h0
      omega
    have ha0 : a ≠ 0 := by
      intro ha
      apply hQ0
      simp [Q, ha]
    have hb0 : b ≠ 0 := by
      intro hb
      apply hQ0
      simp [Q, hb]
    have ha_root : (Polynomial.X * Q).IsRoot a := by
      simp [Polynomial.IsRoot, Q]
    have hb_root : (Polynomial.X * Q).IsRoot b := by
      simp [Polynomial.IsRoot, Q]
    exact ⟨hneg a ha_root ha0, hneg b hb_root hb0⟩
  · rintro ⟨ha, hb⟩
    have ha0 : a ≠ 0 := ha.ne
    have hb0 : b ≠ 0 := hb.ne
    have hQ0 : Q.eval 0 ≠ 0 := by
      dsimp [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C, zero_sub, zero_sub]
      exact mul_ne_zero (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr hb0)
    refine ⟨?_, ?_⟩
    · rw [Polynomial.rootMultiplicity_mul hXQ_ne, hX_mult,
        Polynomial.rootMultiplicity_eq_zero hQ0, add_zero]
    · intro lam hlam hlam0
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X, Q, Polynomial.eval_sub,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hlam
      rcases hlam with hX | hA | hB
      · exact absurd hX hlam0
      · rw [hA]
        exact ha
      · rw [hB]
        exact hb

/-- Linear stability of the true Fourier-projected PDE Jacobian `asyncContinuityJacobian J K`
(lines 412–415): zero is a simple eigenvalue (`rootMultiplicity 0 = 1`) and all nonzero eigenvalues
are strictly negative iff $J < 0$ and $K < -J$. -/
theorem asyncContinuityJacobian_stable_iff (J K : ℝ) :
    (Polynomial.rootMultiplicity 0 (asyncContinuityJacobian J K).charpoly = 1 ∧
      ∀ lam : ℝ, (asyncContinuityJacobian J K).charpoly.IsRoot lam → lam ≠ 0 → lam < 0) ↔
      J < 0 ∧ K < -J := by
  rw [charpoly_asyncContinuityJacobian, charpoly_async_pair_stable_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Linear stability of the continuum static async state (lines 412–415): zero is a simple
eigenvalue (`rootMultiplicity 0 = 1`) and all nonzero eigenvalues of `asyncJacobian J K` are
strictly negative iff $J < 0$ and $K < -J$. -/
theorem asyncJacobian_stable_iff (J K : ℝ) :
    (Polynomial.rootMultiplicity 0 (asyncJacobian J K).charpoly = 1 ∧
      ∀ lam : ℝ, (asyncJacobian J K).charpoly.IsRoot lam → lam ≠ 0 → lam < 0) ↔
      J < 0 ∧ K < -J := by
  rw [charpoly_asyncJacobian, charpoly_async_pair_stable_iff]
  have hpi : 0 < 8 * Real.pi := by positivity
  rw [div_lt_iff₀ hpi, div_lt_iff₀ hpi, zero_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

end Papers.arxiv_2504_14912
