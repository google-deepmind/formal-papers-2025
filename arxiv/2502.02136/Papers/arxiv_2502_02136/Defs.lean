module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Fabry-Perot Lugiato-Lefever Equation

This module defines the fundamental mathematical objects, differential equations, energy norms,
flat-solution cubic maps, and boundary-value conditions for the Lugiato-Lefever equation (LLE)
in ring-shaped (`σ = 0`) and Fabry-Perot (`σ = 1`) optical resonators.

## Main declarations

- `energyNormSq`, `energyNorm`: $L^2$ energy norm over $[-\pi, \pi]$.
- `lleSpatialOperator`, `lleLinearOperator`, `lleNonlinearOperator`: spatial differential and
  nonlocal cubic operators of the LLE.
- `IsTimeDynamicLLE`: $2\pi$-periodic time-dynamic LLE Cauchy problem.
- `IsSteadyStateLLE`, `IsSteadyStateRealLLE`: complex and real-valued steady-state LLE problems.
- `IsFlatSolution`, `flatCubicMap`, `flatCubicPoly`, `flatSolutionOfIntensity`: spatially and
  temporally constant steady-state solutions and their cubic intensity equation.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Equations `\eqref{eq:mod}`,
  `\eqref{eq:LLE}`, `\eqref{eq:BC}`, `\eqref{eq:IC}`, `\eqref{eq:1117}`, `\eqref{eq:mods}`,
  `\eqref{eq:LLEs}`, `\eqref{eq:bcs}`, `\eqref{eq:mods2}`, `\eqref{eq:LLEf}`, `\eqref{eq:1518}`,
  `\eqref{eq:1520}`, `\eqref{eq:1638}`, and Section 3.1.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory

/-- The squared $L^2$ energy norm $\int_{-\pi}^{\pi} \|u(\zeta)\|^2\, d\zeta$ on $[-\pi, \pi]$. -/
@[expose] noncomputable def energyNormSq (u : ℝ → ℂ) : ℝ :=
  ∫ ζ in (-Real.pi)..Real.pi, ‖u ζ‖ ^ 2

/-- The $L^2$ energy norm $\|u\| = \left(\int_{-\pi}^{\pi} \|u(\zeta)\|^2\, d\zeta\right)^{1/2}$
on $[-\pi, \pi]$. -/
@[expose] noncomputable def energyNorm (u : ℝ → ℂ) : ℝ :=
  Real.sqrt (energyNormSq u)

lemma energyNormSq_def (u : ℝ → ℂ) :
    energyNormSq u = ∫ ζ in (-Real.pi)..Real.pi, ‖u ζ‖ ^ 2 := rfl

lemma energyNorm_def (u : ℝ → ℂ) :
    energyNorm u = Real.sqrt (energyNormSq u) := rfl

@[simp]
lemma energyNormSq_nonneg (u : ℝ → ℂ) : 0 ≤ energyNormSq u :=
  integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ sq_nonneg _

@[simp]
lemma energyNorm_nonneg (u : ℝ → ℂ) : 0 ≤ energyNorm u :=
  Real.sqrt_nonneg _

@[simp]
lemma energyNorm_sq (u : ℝ → ℂ) : energyNorm u ^ 2 = energyNormSq u :=
  Real.sq_sqrt (energyNormSq_nonneg u)

/-- The linear spatial differential operator
$\mathcal{D}(\psi)(\theta) = -i \frac{\beta}{2} \psi''(\theta) - (1 + i\alpha)\psi(\theta) + F$
of the Lugiato-Lefever equation. -/
@[expose] noncomputable def lleLinearOperator (β α F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -Complex.I * ((β : ℂ) / 2) * deriv (deriv ψ) θ -
    ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ θ + (F : ℂ)

/-- The nonlocal cubic Kerr operator
$\mathcal{N}(\psi)(\theta) = i \psi(\theta)\left(|\psi(\theta)|^2 +
\frac{\sigma}{\pi}\int_{-\pi}^{\pi} |\psi(\zeta)|^2\, d\zeta\right)$
of the Fabry-Perot Lugiato-Lefever equation. -/
@[expose] noncomputable def lleNonlinearOperator (σ : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  Complex.I * ψ θ *
    (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ : ℝ) : ℂ))

/-- The full spatial right-hand side of the Fabry-Perot Lugiato-Lefever equation:
$-i\frac{\beta}{2}\psi''(\theta) - (1 + i\alpha)\psi(\theta) +
i\psi(\theta)\left(|\psi(\theta)|^2 + \frac{\sigma}{\pi}\|\psi\|^2\right) + F$. -/
@[expose] noncomputable def lleSpatialOperator (β α σ F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -Complex.I * ((β : ℂ) / 2) * deriv (deriv ψ) θ -
    ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ θ +
    Complex.I * ψ θ *
      (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ : ℝ) : ℂ)) +
    (F : ℂ)

lemma lleLinearOperator_def (β α F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    lleLinearOperator β α F ψ θ =
      -Complex.I * ((β : ℂ) / 2) * deriv (deriv ψ) θ -
        ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ θ + (F : ℂ) := rfl

lemma lleNonlinearOperator_def (σ : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    lleNonlinearOperator σ ψ θ =
      Complex.I * ψ θ *
        (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ : ℝ) : ℂ)) := rfl

lemma lleSpatialOperator_def (β α σ F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    lleSpatialOperator β α σ F ψ θ =
      -Complex.I * ((β : ℂ) / 2) * deriv (deriv ψ) θ -
        ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ θ +
        Complex.I * ψ θ *
          (((‖ψ θ‖ ^ 2 : ℝ) : ℂ) + ((σ / Real.pi * energyNormSq ψ : ℝ) : ℂ)) +
        (F : ℂ) := rfl

@[simp]
lemma lleLinearOperator_add_lleNonlinearOperator (β α σ F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    lleLinearOperator β α F ψ θ + lleNonlinearOperator σ ψ θ =
      lleSpatialOperator β α σ F ψ θ := by
  simp only [lleLinearOperator_def, lleNonlinearOperator_def, lleSpatialOperator_def]
  ring

/-- A classical $2\pi$-periodic solution $\psi(\theta, t)$ to the time-dynamic Fabry-Perot
Lugiato-Lefever equation on $\mathbb{R} \times [0, \infty)$ with initial condition $\psi_0$. -/
@[expose] def IsTimeDynamicLLE (β α σ F : ℝ) (ψ₀ : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ t : ℝ, Function.Periodic (fun θ ↦ ψ θ t) (2 * Real.pi)) ∧
  (∀ t : ℝ, ContDiff ℝ 2 (fun θ ↦ ψ θ t)) ∧
  (∀ θ : ℝ, ContDiff ℝ 1 (fun t ↦ ψ θ t)) ∧
  (∀ θ t : ℝ, deriv (fun s ↦ ψ θ s) t = lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t) θ) ∧
  (∀ θ : ℝ, ψ θ 0 = ψ₀ θ)

lemma isTimeDynamicLLE_iff (β α σ F : ℝ) (ψ₀ : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) :
    IsTimeDynamicLLE β α σ F ψ₀ ψ ↔
      (∀ t : ℝ, Function.Periodic (fun θ ↦ ψ θ t) (2 * Real.pi)) ∧
      (∀ t : ℝ, ContDiff ℝ 2 (fun θ ↦ ψ θ t)) ∧
      (∀ θ : ℝ, ContDiff ℝ 1 (fun t ↦ ψ θ t)) ∧
      (∀ θ t : ℝ, deriv (fun s ↦ ψ θ s) t = lleSpatialOperator β α σ F (fun ζ ↦ ψ ζ t) θ) ∧
      (∀ θ : ℝ, ψ θ 0 = ψ₀ θ) := Iff.rfl

/-- Periodic boundary conditions at $\pm\pi$ for a $2\pi$-periodic differentiable function
$\psi$. -/
lemma periodic_boundary_values {ψ : ℝ → ℂ} (hper : Function.Periodic ψ (2 * Real.pi))
    (hdiff : Differentiable ℝ ψ) :
    ψ (-Real.pi) = ψ Real.pi ∧ deriv ψ (-Real.pi) = deriv ψ Real.pi := by
  have h1 : Real.pi = -Real.pi + 2 * Real.pi := by ring
  have hderiv : Function.Periodic (deriv ψ) (2 * Real.pi) := by
    intro x
    have hfun : (fun y ↦ ψ (y + 2 * Real.pi)) = ψ := funext hper
    have hd := (((hdiff _).hasDerivAt).scomp x ((hasDerivAt_id x).add_const (2 * Real.pi))).deriv
    simp only [Function.comp_def, id_eq, one_smul] at hd
    rw [← hd, hfun]
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [h1]
    exact (hper (-Real.pi)).symm
  · conv_rhs => rw [h1]
    exact (hderiv (-Real.pi)).symm

/-- A classical $2\pi$-periodic steady-state solution $\psi : \mathbb{R} \to \mathbb{C}$ to the
Fabry-Perot Lugiato-Lefever equation. -/
@[expose] def IsSteadyStateLLE (β α σ F : ℝ) (ψ : ℝ → ℂ) : Prop :=
  Function.Periodic ψ (2 * Real.pi) ∧
  ContDiff ℝ 2 ψ ∧
  ∀ θ : ℝ, lleSpatialOperator β α σ F ψ θ = 0

lemma isSteadyStateLLE_iff (β α σ F : ℝ) (ψ : ℝ → ℂ) :
    IsSteadyStateLLE β α σ F ψ ↔
      Function.Periodic ψ (2 * Real.pi) ∧
      ContDiff ℝ 2 ψ ∧
      ∀ θ : ℝ, lleSpatialOperator β α σ F ψ θ = 0 := Iff.rfl

/-- The equivalent coupled real-valued steady-state Lugiato-Lefever system for
$\psi = u_1 + i u_2$, with real integral functional
$\mathcal{I}(u_1, u_2) = \int_{-\pi}^{\pi} (u_1(\zeta)^2 + u_2(\zeta)^2)\, d\zeta$. -/
@[expose] def IsSteadyStateRealLLE (β α σ F : ℝ) (u₁ u₂ : ℝ → ℝ) : Prop :=
  Function.Periodic u₁ (2 * Real.pi) ∧
  Function.Periodic u₂ (2 * Real.pi) ∧
  ContDiff ℝ 2 u₁ ∧
  ContDiff ℝ 2 u₂ ∧
  let Ival := ∫ ζ in (-Real.pi)..Real.pi, (u₁ ζ ^ 2 + u₂ ζ ^ 2)
  (∀ θ : ℝ,
    -(β / 2) * deriv (deriv u₁) θ - α * u₁ θ - u₂ θ +
      u₁ θ * (u₁ θ ^ 2 + u₂ θ ^ 2 + (σ / Real.pi) * Ival) = 0) ∧
  (∀ θ : ℝ,
    -(β / 2) * deriv (deriv u₂) θ + u₁ θ - α * u₂ θ +
      u₂ θ * (u₁ θ ^ 2 + u₂ θ ^ 2 + (σ / Real.pi) * Ival) - F = 0)

lemma isSteadyStateRealLLE_iff (β α σ F : ℝ) (u₁ u₂ : ℝ → ℝ) :
    IsSteadyStateRealLLE β α σ F u₁ u₂ ↔
      Function.Periodic u₁ (2 * Real.pi) ∧
      Function.Periodic u₂ (2 * Real.pi) ∧
      ContDiff ℝ 2 u₁ ∧
      ContDiff ℝ 2 u₂ ∧
      let Ival := ∫ ζ in (-Real.pi)..Real.pi, (u₁ ζ ^ 2 + u₂ ζ ^ 2)
      (∀ θ : ℝ,
        -(β / 2) * deriv (deriv u₁) θ - α * u₁ θ - u₂ θ +
          u₁ θ * (u₁ θ ^ 2 + u₂ θ ^ 2 + (σ / Real.pi) * Ival) = 0) ∧
      (∀ θ : ℝ,
        -(β / 2) * deriv (deriv u₂) θ + u₁ θ - α * u₂ θ +
          u₂ θ * (u₁ θ ^ 2 + u₂ θ ^ 2 + (σ / Real.pi) * Ival) - F = 0) := Iff.rfl

/-- A spatially constant ("flat") steady-state profile $\psi(\theta) = \psi_\bullet$. -/
@[expose] def IsFlatSolution (ψ : ℝ → ℂ) : Prop :=
  ∃ ψ_bullet : ℂ, ψ = fun _ ↦ ψ_bullet

@[simp]
lemma isFlatSolution_const (ψ_bullet : ℂ) : IsFlatSolution (fun _ : ℝ ↦ ψ_bullet) :=
  ⟨ψ_bullet, rfl⟩

/-- The cubic mapping $G_\alpha(\rho) = (1 + (\alpha - (1 + 2\sigma)\rho)^2)\rho$ governing the
squared modulus $\rho_\bullet = |\psi_\bullet|^2$ of flat solutions. -/
@[expose] def flatCubicMap (α σ ρ : ℝ) : ℝ :=
  (1 + (α - (1 + 2 * σ) * ρ) ^ 2) * ρ

lemma flatCubicMap_def (α σ ρ : ℝ) :
    flatCubicMap α σ ρ = (1 + (α - (1 + 2 * σ) * ρ) ^ 2) * ρ := rfl

@[simp]
lemma flatCubicMap_zero (α σ : ℝ) : flatCubicMap α σ 0 = 0 := by
  simp [flatCubicMap_def]

/-- The cubic polynomial $P(X) = (1 + 2\sigma)^2 X^3 - 2\alpha(1 + 2\sigma) X^2 +
(1 + \alpha^2) X - F^2$ whose positive roots yield flat solutions. -/
@[expose] noncomputable def flatCubicPoly (α σ F : ℝ) : Polynomial ℝ :=
  Polynomial.C ((1 + 2 * σ) ^ 2) * Polynomial.X ^ 3 -
    Polynomial.C (2 * α * (1 + 2 * σ)) * Polynomial.X ^ 2 +
    Polynomial.C (1 + α ^ 2) * Polynomial.X -
    Polynomial.C (F ^ 2)

@[simp]
lemma eval_flatCubicPoly (α σ F x : ℝ) :
    Polynomial.eval x (flatCubicPoly α σ F) = flatCubicMap α σ x - F ^ 2 := by
  simp only [flatCubicPoly, flatCubicMap_def, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The complex flat amplitude
$\psi_\bullet = \frac{F}{1 + i(\alpha - (1 + 2\sigma)\rho_\bullet)}$
determined by a root $\rho_\bullet$ of `flatCubicMap α σ ρ = F ^ 2`. -/
@[expose] noncomputable def flatSolutionOfIntensity (α σ F ρ : ℝ) : ℂ :=
  (F : ℂ) / ((1 : ℂ) + Complex.I * ((α - (1 + 2 * σ) * ρ : ℝ) : ℂ))

lemma flatSolutionOfIntensity_def (α σ F ρ : ℝ) :
    flatSolutionOfIntensity α σ F ρ =
      (F : ℂ) / ((1 : ℂ) + Complex.I * ((α - (1 + 2 * σ) * ρ : ℝ) : ℂ)) := rfl

/-- Intended-domain non-vacuity sanity check: for any parameters $(\beta, \alpha, \sigma, F)$
with $F > 0$ and $\alpha = (1 + 2\sigma) F^2$, the constant function $\psi(\theta) = F$ is a
non-trivial steady-state solution to the Fabry-Perot Lugiato-Lefever equation. -/
example (β σ F : ℝ) (hF : 0 < F) :
    ∃ ψ : ℝ → ℂ, IsSteadyStateLLE β ((1 + 2 * σ) * F ^ 2) σ F ψ ∧ ψ 0 = (F : ℂ) := by
  refine ⟨fun _ ↦ (F : ℂ), ?_, rfl⟩
  refine ⟨fun _ ↦ rfl, contDiff_const, fun θ ↦ ?_⟩
  simp only [lleSpatialOperator_def, deriv_const', mul_zero, zero_sub, norm_real,
    Real.norm_eq_abs, abs_of_pos hF, energyNormSq_def, intervalIntegral.integral_const,
    sub_neg_eq_add, ← two_mul, smul_eq_mul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

end Papers.arxiv_2502_02136
