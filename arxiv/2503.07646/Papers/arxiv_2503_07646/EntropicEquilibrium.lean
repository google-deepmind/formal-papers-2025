module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Hosseini, I. V. Karlin, "Linear
   stability of lattice Boltzmann models with non-ideal equation of state",
   arXiv:2503.07646 (v1), https://arxiv.org/abs/2503.07646v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2503_07646.ChapmanEnskog
public import Papers.arxiv_2503_07646.DiscreteSchurD1Q3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Velocity-Dependent Equations of State, Fourth-Order Consistency, and Entropic Stability

This module formalizes under standard Lean axioms the velocity-dependent pressure theory,
low-velocity fourth-order consistency condition, generalized hydrodynamic eigen-modes, and
unconditionally stable entropic isothermal equilibrium from S. A. Hosseini and I. V. Karlin,
*Linear stability of lattice Boltzmann models with non-ideal equation of state*
(`arXiv:2503.07646v1`).

We first construct the conservative one-dimensional Euler flux and $2 \times 2$ flux Jacobian for
general density- and velocity-dependent reduced pressures $\pi^*(\rho, u)$, prove its directional
derivative bridge, define the generalized propagation speeds
$c^\pm = u + \frac{1}{2}\partial_u \pi^* \pm \sqrt{(\frac{1}{2}\partial_u \pi^*)^2 +
\partial_\rho(\rho\pi^*)}$, factorize the Euler characteristic polynomial, and prove that the
all-Knudsen discrete $\mathrm{D}1\mathrm{Q}3$ linear stability criterion reduces to the same
eigen-mode box $0 \le c^+ \le 1$, $-1 \le c^- \le 0$.

Next, we formalize the fourth-order low-Mach consistency condition
$\pi^*(\rho, u) = \pi^*(\rho)[1 + O((u / \varsigma_\rho)^4)]$ as $u \to 0$, proving recovery of
the zero-velocity equation of state $\pi^*(\rho, 0) = \pi^*(\rho)$, vanishing first velocity
derivative $\partial_u \pi^*(\rho, 0) = 0$, recovery of the static acoustic speeds
$\pm\varsigma_\rho$ at rest, and sub-quadratic diagonal pressure deviation
$\mathcal{P}^{\mathrm{eq}}(\pi^*(\rho, u), u) - \mathcal{P}^{\mathrm{eq}}(\pi^*(\rho), u) =
o(u^2)$.

Finally, we formalize the Karlin--Ansumali entropic isothermal reduced pressure
$\pi^*(u) = \varsigma^2 (2\sqrt{1 + (u / \varsigma)^2} - 1 - (u / \varsigma)^2)$, establishing its
asymptotic freedom at $|u| = 1$, population positivity on $\mathrm{D}1\mathrm{Q}3$,
$\mathrm{D}2\mathrm{Q}9$, and arbitrary $\mathrm{D}D\mathrm{Q}3^D$ across $[-1, 1]^D$, sharp
fourth-order consistency, closed-form generalized eigen-modes, and unconditional all-Knudsen
discrete linear stability across the entire velocity interval $u \in [-1, 1]$ for all relaxation
parameters $\beta \in [0, 1]$, in direct contrast with the standard isothermal equilibrium.

## Main declarations

* `Papers.arxiv_2503_07646.velDepMomentumFlux1D`, `Papers.arxiv_2503_07646.velDepEulerFlux1D`,
  `Papers.arxiv_2503_07646.velDepEulerJacobian1D`,
  `Papers.arxiv_2503_07646.hasDerivAt_velDepMomentumFlux1D`,
  `Papers.arxiv_2503_07646.velDep_hasDerivAt_eulerFlux1D`:
  conservative one-dimensional momentum flux, Euler flux vector, $2 \times 2$ Jacobian matrix, and
  directional derivative bridges for $\pi^*(\rho, u)$.
* `Papers.arxiv_2503_07646.genHydroModePlus`, `Papers.arxiv_2503_07646.genHydroModeMinus`,
  `Papers.arxiv_2503_07646.velDepEulerJacobian1D_charpoly`,
  `Papers.arxiv_2503_07646.velDepD1Q3EqJacobian`,
  `Papers.arxiv_2503_07646.velDepD1Q3AmplificationMatrix`,
  `Papers.arxiv_2503_07646.IsVelDepD1Q3DiscreteStable`,
  `Papers.arxiv_2503_07646.velDep_hasDerivAt_d1q3ConsEquilibrium_and_stable_iff`:
  generalized hydrodynamic eigen-modes, Euler characteristic-polynomial factorization, conservative
  $\mathrm{D}1\mathrm{Q}3$ Jacobian linearization, and all-Knudsen discrete stability equivalence.
* `Papers.arxiv_2503_07646.IsLowVelocityConsistent`,
  `Papers.arxiv_2503_07646.isLowVelocityConsistent_iff_machFourthOrder`,
  `Papers.arxiv_2503_07646.isLowVelocityConsistent_zero_eq`,
  `Papers.arxiv_2503_07646.isLowVelocityConsistent_hasDerivAt_zero`,
  `Papers.arxiv_2503_07646.isLowVelocityConsistent_eqDiagPressure_isLittleO`:
  fourth-order low-velocity consistency condition and its thermodynamic and pressure consequences.
* `Papers.arxiv_2503_07646.entropicPiStar`, `Papers.arxiv_2503_07646.entropicEquilibriumPop`,
  `Papers.arxiv_2503_07646.entropicEquilibriumPop2D`,
  `Papers.arxiv_2503_07646.isLowVelocityConsistent_entropicPiStar`,
  `Papers.arxiv_2503_07646.entropicModePlus`, `Papers.arxiv_2503_07646.entropicModeMinus`,
  `Papers.arxiv_2503_07646.entropicModes_isHydroModeBounded`,
  `Papers.arxiv_2503_07646.entropic_isD1Q3DiscreteStable_unconditional`,
  `Papers.arxiv_2503_07646.entropic_vs_standard_isothermal_stability`:
  entropic isothermal reduced pressure, factorized positive equilibria, fourth-order consistency,
  closed-form eigen-modes, and unconditional all-Knudsen discrete linear stability on $[-1, 1]$.

## Source correspondence

* Section V, Eq. (55) and stability reduction to Eq. (25) (lines 457--476): Section 1 below.
* Section V, Eq. (54) and sub-quadratic equilibrium pressure discussion (lines 465--470):
  Section 2 below.
* Section V, Eq. (53) and Fig. 14 (lines 458--477): Section 3 below.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_07646

/-! ### 1. Generalized velocity-dependent Euler system, eigen-modes, and discrete stability -/

/-- Conservative one-dimensional Euler momentum flux
$F_j(\rho, j) = \frac{j^2}{\rho} + \rho \pi^*(\rho, j / \rho)$ for a density- and
velocity-dependent reduced pressure $\pi^*(\rho, u)$ in conservative variables $(\rho, j)$. -/
noncomputable def velDepMomentumFlux1D (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) : ℝ :=
  j ^ 2 / ρ + ρ * piStar ρ (j / ρ)

theorem velDepMomentumFlux1D_def (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) :
    velDepMomentumFlux1D piStar ρ j = j ^ 2 / ρ + ρ * piStar ρ (j / ρ) := by rfl

/-- At nonvanishing density $\rho \neq 0$ and momentum $j = \rho u$, the conservative momentum flux
evaluates to $\rho u^2 + \rho \pi^*(\rho, u)$. -/
@[simp]
theorem velDepMomentumFlux1D_mul_vel (piStar : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u : ℝ) :
    velDepMomentumFlux1D piStar ρ (ρ * u) = ρ * u ^ 2 + ρ * piStar ρ u := by
  rw [velDepMomentumFlux1D_def, mul_div_cancel_left₀ u hρ]
  have hsq : (ρ * u) ^ 2 / ρ = ρ * u ^ 2 := by field_simp
  rw [hsq]

/-- For $\rho \neq 0$, the conservative momentum flux `velDepMomentumFlux1D` coincides identically
with the kinetic second velocity moment $\sum_\sigma c_\sigma^2 f_\sigma^{\mathrm{eq}}(\rho, j)$ of
the conservative $\mathrm{D}1\mathrm{Q}3$ equilibrium. -/
theorem velDepMomentumFlux1D_eq_secondMoment (piStar : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (j : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ ^ 2 * d1q3ConsEquilibrium piStar ρ j σ) =
      velDepMomentumFlux1D piStar ρ j := by
  simp only [d1q3ConsEquilibrium_apply]
  rw [secondMoment1D_equilibriumPop1D, velDepMomentumFlux1D_def]
  field_simp

/-- Conservative one-dimensional Euler flux vector
$\bm{F}(\rho, j) = [j,\, \frac{j^2}{\rho} + \rho \pi^*(\rho, j / \rho)]^\top$ on `Fin 2 → ℝ`. -/
noncomputable def velDepEulerFlux1D (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) : Fin 2 → ℝ :=
  ![j, velDepMomentumFlux1D piStar ρ j]

theorem velDepEulerFlux1D_def (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) :
    velDepEulerFlux1D piStar ρ j = ![j, velDepMomentumFlux1D piStar ρ j] := by rfl

@[simp]
theorem velDepEulerFlux1D_zero (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) :
    velDepEulerFlux1D piStar ρ j 0 = j := by rfl

@[simp]
theorem velDepEulerFlux1D_one (piStar : ℝ → ℝ → ℝ) (ρ j : ℝ) :
    velDepEulerFlux1D piStar ρ j 1 = velDepMomentumFlux1D piStar ρ j := by rfl

/-- The $2 \times 2$ conservative one-dimensional Euler flux Jacobian matrix
$\begin{pmatrix} 0 & 1 \\ \partial_\rho(\rho\pi^*) - u\,\partial_u\pi^* - u^2 &
2 u + \partial_u\pi^* \end{pmatrix}$ in conservative variables $(\rho, j)$. -/
def velDepEulerJacobian1D (u dpidu dPdrho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![dPdrho - u * dpidu - u ^ 2, 2 * u + dpidu]]

theorem velDepEulerJacobian1D_def (u dpidu dPdrho : ℝ) :
    velDepEulerJacobian1D u dpidu dPdrho =
      ![![0, 1], ![dPdrho - u * dpidu - u ^ 2, 2 * u + dpidu]] := by rfl

private theorem hasDerivAt_affine_step (a b : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  have h : HasDerivAt ((fun _ : ℝ ↦ a) + fun ε : ℝ ↦ ε * b) (0 + 1 * b) 0 :=
    (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' 0).mul_const b)
  exact h.congr_deriv (by ring)

private theorem fderiv_piStar_partials {piStar : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ρ u : ℝ}
    (hpi : HasFDerivAt (Function.uncurry piStar) L (ρ, u)) :
    HasDerivAt (piStar ρ) (L (0, 1)) u ∧
      HasDerivAt (fun r : ℝ ↦ r * piStar r u) (piStar ρ u + ρ * L (1, 0)) ρ := by
  have hpair_u := (hasDerivAt_const u ρ).hasFDerivAt.prodMk (hasDerivAt_id' u).hasFDerivAt
  have hu : HasDerivAt (piStar ρ) (L (0, 1)) u := by
    simpa [Function.comp_def] using (hpi.comp u hpair_u).hasDerivAt
  have hpair_r := (hasDerivAt_id' ρ).hasFDerivAt.prodMk (hasDerivAt_const ρ u).hasFDerivAt
  have hr_pi : HasDerivAt (fun r : ℝ ↦ piStar r u) (L (1, 0)) ρ := by
    simpa [Function.comp_def] using (hpi.comp ρ hpair_r).hasDerivAt
  exact ⟨hu, ((hasDerivAt_id' ρ).mul hr_pi).congr_deriv (by ring)⟩

/-- Directional derivative of `velDepMomentumFlux1D` at $(\rho, \rho u)$ along $(\delta\rho,
\delta j)$ for $\rho \neq 0$ and Fréchet-differentiable $\pi^*(\rho, u)$. -/
theorem hasDerivAt_velDepMomentumFlux1D
    {piStar : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ρ u dpidu dPdrho : ℝ}
    (hρ : ρ ≠ 0) (hpi : HasFDerivAt (Function.uncurry piStar) L (ρ, u))
    (hdpi : HasDerivAt (piStar ρ) dpidu u)
    (hdP : HasDerivAt (fun r : ℝ ↦ r * piStar r u) dPdrho ρ)
    (drho dj : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ velDepMomentumFlux1D piStar (ρ + ε * drho) (ρ * u + ε * dj))
      ((dPdrho - u * dpidu - u ^ 2) * drho + (2 * u + dpidu) * dj) 0 := by
  obtain ⟨hu_L, hr_L⟩ := fderiv_piStar_partials hpi
  have hdpidu_eq : dpidu = L (0, 1) := hdpi.unique hu_L
  have hdP_eq : dPdrho = piStar ρ u + ρ * L (1, 0) := hdP.unique hr_L
  have hr_deriv := hasDerivAt_affine_step ρ drho
  have hm_deriv := hasDerivAt_affine_step (ρ * u) dj
  have hm2_deriv : HasDerivAt (fun ε : ℝ ↦ (ρ * u + ε * dj) ^ 2) (2 * (ρ * u) * dj) 0 := by
    have hsq : (fun ε : ℝ ↦ (ρ * u + ε * dj) ^ 2) =
        fun ε : ℝ ↦ (ρ * u + ε * dj) * (ρ * u + ε * dj) := by ext ε; ring
    rw [hsq]
    exact (hm_deriv.mul hm_deriv).congr_deriv (by ring)
  have hconv_deriv :
      HasDerivAt (fun ε : ℝ ↦ (ρ * u + ε * dj) ^ 2 / (ρ + ε * drho))
        (2 * u * dj - u ^ 2 * drho) 0 := by
    refine (hm2_deriv.div hr_deriv (by simpa using hρ)).congr_deriv ?_
    rw [show ρ + 0 * drho = ρ by ring]; field_simp; ring
  have hv_deriv :
      HasDerivAt (fun ε : ℝ ↦ (ρ * u + ε * dj) / (ρ + ε * drho)) ((dj - u * drho) / ρ) 0 := by
    refine (hm_deriv.div hr_deriv (by simpa using hρ)).congr_deriv ?_
    rw [show ρ + 0 * drho = ρ by ring, show ρ * u + 0 * dj = ρ * u by ring]; field_simp
  have hpair_fderiv := hr_deriv.hasFDerivAt.prodMk hv_deriv.hasFDerivAt
  have hpi0 : HasFDerivAt (Function.uncurry piStar) L
      (ρ + 0 * drho, (ρ * u + 0 * dj) / (ρ + 0 * drho)) := by
    have hpt : (ρ + 0 * drho, (ρ * u + 0 * dj) / (ρ + 0 * drho)) = (ρ, u) := by
      ext <;> simp [mul_div_cancel_left₀ u hρ]
    rwa [hpt]
  have hpi_comp : HasDerivAt
      (fun ε : ℝ ↦ piStar (ρ + ε * drho) ((ρ * u + ε * dj) / (ρ + ε * drho)))
      (drho * L (1, 0) + ((dj - u * drho) / ρ) * L (0, 1)) 0 := by
    refine (hpi0.comp (0 : ℝ) hpair_fderiv).hasDerivAt.congr_deriv ?_
    have hp : (drho, (dj - u * drho) / ρ) =
        drho • ((1 : ℝ), (0 : ℝ)) + ((dj - u * drho) / ρ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hrpi_deriv : HasDerivAt
      (fun ε : ℝ ↦ (ρ + ε * drho) * piStar (ρ + ε * drho) ((ρ * u + ε * dj) / (ρ + ε * drho)))
      ((dPdrho - u * dpidu) * drho + dpidu * dj) 0 := by
    refine (hr_deriv.mul hpi_comp).congr_deriv ?_
    have hρ0 : ρ + 0 * drho = ρ := by ring
    have hv0 : (ρ * u + 0 * dj) / (ρ + 0 * drho) = u := by
      rw [hρ0]; simp [mul_div_cancel_left₀ u hρ]
    change drho * piStar (ρ + 0 * drho) ((ρ * u + 0 * dj) / (ρ + 0 * drho)) +
        (ρ + 0 * drho) * (drho * L (1, 0) + (dj - u * drho) / ρ * L (0, 1)) = _
    rw [hv0, hρ0, hdpidu_eq, hdP_eq]; field_simp; ring
  have hfn : (fun ε : ℝ ↦ velDepMomentumFlux1D piStar (ρ + ε * drho) (ρ * u + ε * dj)) =
      (fun ε : ℝ ↦ (ρ * u + ε * dj) ^ 2 / (ρ + ε * drho)) +
        fun ε : ℝ ↦ (ρ + ε * drho) * piStar (ρ + ε * drho) ((ρ * u + ε * dj) / (ρ + ε * drho)) :=
    funext fun ε ↦ velDepMomentumFlux1D_def piStar _ _
  rw [hfn]
  exact (hconv_deriv.add hrpi_deriv).congr_deriv (by ring)

/-- Full conservative Euler Jacobian bridge: at $(\rho, \rho u)$ with $\rho \neq 0$, the
directional derivative of `velDepEulerFlux1D` along $(\delta\rho, \delta j)$ equals
`(velDepEulerJacobian1D u dpidu dPdrho).mulVec ![drho, dj]`. -/
theorem velDep_hasDerivAt_eulerFlux1D
    {piStar : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ρ u dpidu dPdrho : ℝ}
    (hρ : ρ ≠ 0) (hpi : HasFDerivAt (Function.uncurry piStar) L (ρ, u))
    (hdpi : HasDerivAt (piStar ρ) dpidu u)
    (hdP : HasDerivAt (fun r : ℝ ↦ r * piStar r u) dPdrho ρ)
    (drho dj : ℝ) (i : Fin 2) :
    HasDerivAt (fun ε : ℝ ↦ velDepEulerFlux1D piStar (ρ + ε * drho) (ρ * u + ε * dj) i)
      ((velDepEulerJacobian1D u dpidu dPdrho).mulVec ![drho, dj] i) 0 := by
  fin_cases i
  · simp only [Fin.zero_eta, velDepEulerFlux1D_zero, velDepEulerJacobian1D_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add]
    exact hasDerivAt_affine_step (ρ * u) dj
  · simp only [Fin.mk_one, velDepEulerFlux1D_one, velDepEulerJacobian1D_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hasDerivAt_velDepMomentumFlux1D hρ hpi hdpi hdP drho dj

/-- Forward generalized one-dimensional hydrodynamic propagation speed
$c^+ = u + \frac{\partial_u \pi^*}{2} +
\sqrt{\left(\frac{\partial_u \pi^*}{2}\right)^2 + \partial_\rho (\rho \pi^*)}$. -/
noncomputable def genHydroModePlus (u dpidu dPdrho : ℝ) : ℝ :=
  u + dpidu / 2 + Real.sqrt ((dpidu / 2) ^ 2 + dPdrho)

theorem genHydroModePlus_def (u dpidu dPdrho : ℝ) :
    genHydroModePlus u dpidu dPdrho =
      u + dpidu / 2 + Real.sqrt ((dpidu / 2) ^ 2 + dPdrho) := by rfl

/-- Backward generalized one-dimensional hydrodynamic propagation speed
$c^- = u + \frac{\partial_u \pi^*}{2} -
\sqrt{\left(\frac{\partial_u \pi^*}{2}\right)^2 + \partial_\rho (\rho \pi^*)}$. -/
noncomputable def genHydroModeMinus (u dpidu dPdrho : ℝ) : ℝ :=
  u + dpidu / 2 - Real.sqrt ((dpidu / 2) ^ 2 + dPdrho)

theorem genHydroModeMinus_def (u dpidu dPdrho : ℝ) :
    genHydroModeMinus u dpidu dPdrho =
      u + dpidu / 2 - Real.sqrt ((dpidu / 2) ^ 2 + dPdrho) := by rfl

/-- Under the nonnegative square-root convention, the backward generalized propagation speed never
exceeds the forward generalized propagation speed. -/
theorem genHydroModeMinus_le_genHydroModePlus (u dpidu dPdrho : ℝ) :
    genHydroModeMinus u dpidu dPdrho ≤ genHydroModePlus u dpidu dPdrho := by
  rw [genHydroModeMinus_def, genHydroModePlus_def]
  linarith [Real.sqrt_nonneg ((dpidu / 2) ^ 2 + dPdrho)]

/-- When the generalized acoustic discriminant $(\partial_u \pi^* / 2)^2 + \partial_\rho(\rho\pi^*)$
is strictly positive, `genHydroModeMinus` is strictly smaller than `genHydroModePlus`. -/
theorem genHydroModeMinus_lt_genHydroModePlus {dpidu dPdrho : ℝ} (u : ℝ)
    (h : 0 < (dpidu / 2) ^ 2 + dPdrho) :
    genHydroModeMinus u dpidu dPdrho < genHydroModePlus u dpidu dPdrho := by
  rw [genHydroModeMinus_def, genHydroModePlus_def]
  linarith [Real.sqrt_pos.mpr h]

/-- When $\partial_u \pi^* = 0$ and $\partial_\rho(\rho\pi^*) = \varsigma_\rho^2$ with
$\varsigma_\rho \ge 0$, `genHydroModePlus` reduces to `hydroModePlus u ςρ`. -/
@[simp]
theorem genHydroModePlus_zero_dpidu {ςρ : ℝ} (u : ℝ) (hς : 0 ≤ ςρ) :
    genHydroModePlus u 0 (ςρ ^ 2) = hydroModePlus u ςρ := by
  rw [genHydroModePlus_def, hydroModePlus_def]
  have hsq : (0 / 2 : ℝ) ^ 2 + ςρ ^ 2 = ςρ ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hς]; ring

/-- When $\partial_u \pi^* = 0$ and $\partial_\rho(\rho\pi^*) = \varsigma_\rho^2$ with
$\varsigma_\rho \ge 0$, `genHydroModeMinus` reduces to `hydroModeMinus u ςρ`. -/
@[simp]
theorem genHydroModeMinus_zero_dpidu {ςρ : ℝ} (u : ℝ) (hς : 0 ≤ ςρ) :
    genHydroModeMinus u 0 (ςρ ^ 2) = hydroModeMinus u ςρ := by
  rw [genHydroModeMinus_def, hydroModeMinus_def]
  have hsq : (0 / 2 : ℝ) ^ 2 + ςρ ^ 2 = ςρ ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hς]; ring

/-- Trace identity $c^+ + c^- = 2 u + \partial_u \pi^*$ for the generalized propagation speeds. -/
theorem genHydroModePlus_add_genHydroModeMinus (u dpidu dPdrho : ℝ) :
    genHydroModePlus u dpidu dPdrho + genHydroModeMinus u dpidu dPdrho = 2 * u + dpidu := by
  rw [genHydroModePlus_def, genHydroModeMinus_def]; ring

/-- Determinant identity $c^+ c^- = u^2 + u\,\partial_u \pi^* - \partial_\rho(\rho\pi^*)$ whenever
the generalized acoustic discriminant is nonnegative. -/
theorem genHydroModePlus_mul_genHydroModeMinus {dpidu dPdrho : ℝ} (u : ℝ)
    (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho) :
    genHydroModePlus u dpidu dPdrho * genHydroModeMinus u dpidu dPdrho =
      u ^ 2 + u * dpidu - dPdrho := by
  rw [genHydroModePlus_def, genHydroModeMinus_def]
  calc (u + dpidu / 2 + Real.sqrt ((dpidu / 2) ^ 2 + dPdrho)) *
        (u + dpidu / 2 - Real.sqrt ((dpidu / 2) ^ 2 + dPdrho))
      = (u + dpidu / 2) ^ 2 - Real.sqrt ((dpidu / 2) ^ 2 + dPdrho) ^ 2 := by ring
    _ = (u + dpidu / 2) ^ 2 - ((dpidu / 2) ^ 2 + dPdrho) := by rw [Real.sq_sqrt hdisc]
    _ = u ^ 2 + u * dpidu - dPdrho := by ring

/-- Exact characteristic-polynomial factorization of the velocity-dependent conservative 1D Euler
flux Jacobian into $(X - c^+)(X - c^-)$ under hyperbolicity
$(\partial_u \pi^* / 2)^2 + \partial_\rho(\rho\pi^*) \ge 0$. -/
theorem velDepEulerJacobian1D_charpoly {dpidu dPdrho : ℝ} (u : ℝ)
    (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho) :
    (velDepEulerJacobian1D u dpidu dPdrho).charpoly =
      (Polynomial.X - Polynomial.C (genHydroModePlus u dpidu dPdrho)) *
        (Polynomial.X - Polynomial.C (genHydroModeMinus u dpidu dPdrho)) := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one]
  simp only [velDepEulerJacobian1D_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsum := genHydroModePlus_add_genHydroModeMinus u dpidu dPdrho
  have hprod := genHydroModePlus_mul_genHydroModeMinus u hdisc
  linear_combination x * hsum - hprod

/-- Conservative $3 \times 3$ linearized $\mathrm{D}1\mathrm{Q}3$ equilibrium Jacobian matrix for a
velocity-dependent equation of state $\pi^*(\rho, u)$, defined directly from the trace
$s = 2 u + \partial_u \pi^*$ and determinant $p = u^2 + u\,\partial_u \pi^* -
\partial_\rho(\rho\pi^*)$ without square roots. -/
noncomputable def velDepD1Q3EqJacobian (u dpidu dPdrho : ℝ) : Matrix Vel1D Vel1D ℝ :=
  let s := 2 * u + dpidu
  let p := u ^ 2 + u * dpidu - dPdrho
  Matrix.of fun σ τ ↦
    (match σ with | .neg => -p / 2 | .zero => 1 + p | .pos => -p / 2) +
      (match σ with | .neg => (s - 1) / 2 | .zero => -s | .pos => (s + 1) / 2) * vel1DVal τ

theorem velDepD1Q3EqJacobian_def (u dpidu dPdrho : ℝ) :
    velDepD1Q3EqJacobian u dpidu dPdrho =
      let s := 2 * u + dpidu
      let p := u ^ 2 + u * dpidu - dPdrho
      Matrix.of fun σ τ ↦
        (match σ with | .neg => -p / 2 | .zero => 1 + p | .pos => -p / 2) +
          (match σ with | .neg => (s - 1) / 2 | .zero => -s | .pos => (s + 1) / 2) *
            vel1DVal τ := by rfl

@[simp]
theorem velDepD1Q3EqJacobian_apply (u dpidu dPdrho : ℝ) (σ τ : Vel1D) :
    velDepD1Q3EqJacobian u dpidu dPdrho σ τ =
      let s := 2 * u + dpidu
      let p := u ^ 2 + u * dpidu - dPdrho
      (match σ with | .neg => -p / 2 | .zero => 1 + p | .pos => -p / 2) +
        (match σ with | .neg => (s - 1) / 2 | .zero => -s | .pos => (s + 1) / 2) *
          vel1DVal τ := by rfl

/-- Linearized $\mathrm{D}1\mathrm{Q}3$ LBGK collision matrix for a velocity-dependent equation of
state $\pi^*(\rho, u)$. -/
noncomputable def velDepD1Q3CollisionMatrix (β u dpidu dPdrho : ℝ) : Matrix Vel1D Vel1D ℝ :=
  (1 - 2 * β) • (1 : Matrix Vel1D Vel1D ℝ) + (2 * β) • velDepD1Q3EqJacobian u dpidu dPdrho

theorem velDepD1Q3CollisionMatrix_def (β u dpidu dPdrho : ℝ) :
    velDepD1Q3CollisionMatrix β u dpidu dPdrho =
      (1 - 2 * β) • (1 : Matrix Vel1D Vel1D ℝ) + (2 * β) • velDepD1Q3EqJacobian u dpidu dPdrho :=
  by rfl

/-- Discrete Fourier amplification matrix on $\mathrm{D}1\mathrm{Q}3$ for a velocity-dependent
equation of state $\pi^*(\rho, u)$, defined without square roots. -/
noncomputable def velDepD1Q3AmplificationMatrix (β u dpidu dPdrho k : ℝ) : Matrix Vel1D Vel1D ℂ :=
  d1q3StreamingDiag k * (velDepD1Q3CollisionMatrix β u dpidu dPdrho).map (algebraMap ℝ ℂ)

theorem velDepD1Q3AmplificationMatrix_def (β u dpidu dPdrho k : ℝ) :
    velDepD1Q3AmplificationMatrix β u dpidu dPdrho k =
      d1q3StreamingDiag k * (velDepD1Q3CollisionMatrix β u dpidu dPdrho).map (algebraMap ℝ ℂ) :=
  by rfl

/-- All-Knudsen discrete spectral stability of the velocity-dependent $\mathrm{D}1\mathrm{Q}3$
LBGK operator across all wavenumbers $k \in \mathbb{R}$. -/
def IsVelDepD1Q3DiscreteStable (β u dpidu dPdrho : ℝ) : Prop :=
  ∀ k : ℝ, ∀ z : ℂ,
    Polynomial.aeval z (velDepD1Q3AmplificationMatrix β u dpidu dPdrho k).charpoly = 0 → ‖z‖ ≤ 1

theorem isVelDepD1Q3DiscreteStable_def (β u dpidu dPdrho : ℝ) :
    IsVelDepD1Q3DiscreteStable β u dpidu dPdrho =
      (∀ k : ℝ, ∀ z : ℂ,
        Polynomial.aeval z (velDepD1Q3AmplificationMatrix β u dpidu dPdrho k).charpoly = 0 →
          ‖z‖ ≤ 1) := by rfl

theorem isVelDepD1Q3DiscreteStable_iff (β u dpidu dPdrho : ℝ) :
    IsVelDepD1Q3DiscreteStable β u dpidu dPdrho ↔
      ∀ k : ℝ, ∀ z : ℂ,
        Polynomial.aeval z (velDepD1Q3AmplificationMatrix β u dpidu dPdrho k).charpoly = 0 →
          ‖z‖ ≤ 1 := Iff.rfl

/-- Under hyperbolicity $(\partial_u \pi^* / 2)^2 + \partial_\rho(\rho\pi^*) \ge 0$, the
$\sqrt{\cdot}$-free Jacobian `velDepD1Q3EqJacobian` coincides with `d1q3EqJacobian` at the
generalized propagation speeds `genHydroModePlus` and `genHydroModeMinus`. -/
theorem velDepD1Q3EqJacobian_eq_d1q3EqJacobian {dpidu dPdrho : ℝ} (u : ℝ)
    (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho) :
    velDepD1Q3EqJacobian u dpidu dPdrho =
      d1q3EqJacobian (genHydroModePlus u dpidu dPdrho) (genHydroModeMinus u dpidu dPdrho) := by
  have hs := (genHydroModePlus_add_genHydroModeMinus u dpidu dPdrho).symm
  have hp := (genHydroModePlus_mul_genHydroModeMinus u hdisc).symm
  ext σ τ
  simp only [velDepD1Q3EqJacobian_apply, d1q3EqJacobian_apply, d1q3EqJacobianRhoCoeff_def,
    d1q3EqJacobianMomCoeff_def, hs, hp]
  cases σ <;> ring

/-- Under hyperbolicity $(\partial_u \pi^* / 2)^2 + \partial_\rho(\rho\pi^*) \ge 0$, discrete
stability of `velDepD1Q3AmplificationMatrix` coincides with `IsD1Q3DiscreteStable` at
`(genHydroModePlus, genHydroModeMinus)`. -/
theorem isVelDepD1Q3DiscreteStable_iff_isD1Q3DiscreteStable {β dpidu dPdrho : ℝ} (u : ℝ)
    (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho) :
    IsVelDepD1Q3DiscreteStable β u dpidu dPdrho ↔
      IsD1Q3DiscreteStable β (genHydroModePlus u dpidu dPdrho)
        (genHydroModeMinus u dpidu dPdrho) := by
  have hamp : ∀ k : ℝ, velDepD1Q3AmplificationMatrix β u dpidu dPdrho k =
      d1q3AmplificationMatrix β (genHydroModePlus u dpidu dPdrho)
        (genHydroModeMinus u dpidu dPdrho) k := fun k ↦ by
    rw [velDepD1Q3AmplificationMatrix_def, d1q3AmplificationMatrix_def,
      velDepD1Q3CollisionMatrix_def, d1q3CollisionMatrix_def,
      velDepD1Q3EqJacobian_eq_d1q3EqJacobian u hdisc]
  simp only [isVelDepD1Q3DiscreteStable_iff, isD1Q3DiscreteStable_iff, isD1Q3DiscreteStableAt_def,
    hamp]

/-- Sufficiency of eigen-mode boundedness `IsHydroModeBounded` for all-Knudsen discrete
$\mathrm{D}1\mathrm{Q}3$ stability of a hyperbolic velocity-dependent equation of state across all
$\beta \in [0, 1]$. -/
theorem velDep_isD1Q3DiscreteStable_of_isHydroModeBounded {β u dpidu dPdrho : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho)
    (hbnd : IsHydroModeBounded (genHydroModePlus u dpidu dPdrho)
      (genHydroModeMinus u dpidu dPdrho)) :
    IsVelDepD1Q3DiscreteStable β u dpidu dPdrho := by
  rw [isVelDepD1Q3DiscreteStable_iff_isD1Q3DiscreteStable u hdisc]
  have hc1 : IsD1Q3SchurCond1 β := (isD1Q3SchurCond1_iff β).mpr hβ
  have hord := genHydroModeMinus_le_genHydroModePlus u dpidu dPdrho
  rw [isHydroModeBounded_iff] at hbnd
  obtain ⟨hc2, hc3⟩ := (isD1Q3SchurCond2_and_forall_cond3_iff_of_le hord).mpr hbnd
  exact isD1Q3DiscreteStable_of_schurConds hc1 hc2 hc3

/-- In the dissipative relaxation regime $0 < \beta < 1$, all-Knudsen discrete
$\mathrm{D}1\mathrm{Q}3$ stability of a hyperbolic velocity-dependent equation of state is
equivalent to `IsHydroModeBounded`. -/
theorem velDep_isD1Q3DiscreteStable_iff_isHydroModeBounded {β u dpidu dPdrho : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho) :
    IsVelDepD1Q3DiscreteStable β u dpidu dPdrho ↔
      IsHydroModeBounded (genHydroModePlus u dpidu dPdrho)
        (genHydroModeMinus u dpidu dPdrho) := by
  rw [isVelDepD1Q3DiscreteStable_iff_isD1Q3DiscreteStable u hdisc,
    isD1Q3DiscreteStable_iff_box hβ0 hβ1 (genHydroModeMinus_le_genHydroModePlus u dpidu dPdrho),
    isHydroModeBounded_iff]

/-- Conservative $\mathrm{D}1\mathrm{Q}3$ equilibrium directional derivative and all-Knudsen
discrete stability theorem for general velocity-dependent reduced pressures $\pi^*(\rho, u)$:
under $\rho \neq 0$, Fréchet differentiability at $(\rho, u)$, and nonnegative acoustic
discriminant $(\partial_u \pi^* / 2)^2 + \partial_\rho(\rho\pi^*) \ge 0$, the conservative
equilibrium linearizes to `velDepD1Q3EqJacobian` and for $0 < \beta < 1$ discrete stability across
all wavenumbers holds iff `IsHydroModeBounded` holds. -/
theorem velDep_hasDerivAt_d1q3ConsEquilibrium_and_stable_iff
    {piStar : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {β ρ u dpidu dPdrho : ℝ}
    (hρ : ρ ≠ 0) (hpi : HasFDerivAt (Function.uncurry piStar) L (ρ, u))
    (hdpi : HasDerivAt (piStar ρ) dpidu u)
    (hdP : HasDerivAt (fun r : ℝ ↦ r * piStar r u) dPdrho ρ)
    (hdisc : 0 ≤ (dpidu / 2) ^ 2 + dPdrho)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ (df : Vel1D → ℝ) (σ : Vel1D),
      HasDerivAt (fun ε : ℝ ↦
          d1q3ConsEquilibrium piStar
            (ρ + ε * macroDensity1D df) (ρ * u + ε * macroMomentum1D df) σ)
        ((velDepD1Q3EqJacobian u dpidu dPdrho).mulVec df σ) 0) ∧
      (IsVelDepD1Q3DiscreteStable β u dpidu dPdrho ↔
        IsHydroModeBounded (genHydroModePlus u dpidu dPdrho)
          (genHydroModeMinus u dpidu dPdrho)) := by
  obtain ⟨hu_L, hr_L⟩ := fderiv_piStar_partials hpi
  have hdpidu_eq : dpidu = L (0, 1) := hdpi.unique hu_L
  have hdP_eq : dPdrho = piStar ρ u + ρ * L (1, 0) := hdP.unique hr_L
  rw [velDepD1Q3EqJacobian_eq_d1q3EqJacobian u hdisc]
  refine ⟨fun df σ ↦ hasDerivAt_d1q3ConsEquilibrium hρ hpi ?_ ?_ df σ,
    velDep_isD1Q3DiscreteStable_iff_isHydroModeBounded hβ0 hβ1 hdisc⟩
  · rw [genHydroModePlus_add_genHydroModeMinus, hdpidu_eq]
  · rw [genHydroModePlus_mul_genHydroModeMinus u hdisc, hdpidu_eq, hdP_eq]

/-! ### 2. Low-velocity fourth-order consistency condition -/

/-- Fourth-order low-velocity consistency condition at density $\rho$: a velocity-dependent reduced
pressure $\pi^*(\rho, u)$ is consistent with the static reduced pressure $\pi^*_0(\rho)$ if
$\pi^*(\rho, u) - \pi^*_0(\rho) = O(u^4)$ as $u \to 0$. -/
def IsLowVelocityConsistent (piStar : ℝ → ℝ → ℝ) (piStar0 : ℝ → ℝ) (ρ : ℝ) : Prop :=
  (fun u : ℝ ↦ piStar ρ u - piStar0 ρ) =O[nhds 0] (fun u : ℝ ↦ u ^ 4)

theorem isLowVelocityConsistent_def (piStar : ℝ → ℝ → ℝ) (piStar0 : ℝ → ℝ) (ρ : ℝ) :
    IsLowVelocityConsistent piStar piStar0 ρ =
      ((fun u : ℝ ↦ piStar ρ u - piStar0 ρ) =O[nhds 0] (fun u : ℝ ↦ u ^ 4)) := by rfl

@[simp]
theorem isLowVelocityConsistent_iff (piStar : ℝ → ℝ → ℝ) (piStar0 : ℝ → ℝ) (ρ : ℝ) :
    IsLowVelocityConsistent piStar piStar0 ρ ↔
      (fun u : ℝ ↦ piStar ρ u - piStar0 ρ) =O[nhds 0] (fun u : ℝ ↦ u ^ 4) := Iff.rfl

/-- Every velocity-independent equation of state $(r, u) \mapsto \pi^*_0(r)$ trivially satisfies
fourth-order low-velocity consistency. -/
theorem isLowVelocityConsistent_const (piStar0 : ℝ → ℝ) (ρ : ℝ) :
    IsLowVelocityConsistent (fun r _ ↦ piStar0 r) piStar0 ρ := by
  rw [isLowVelocityConsistent_iff]
  simpa [sub_self] using Asymptotics.isBigO_zero (fun u : ℝ ↦ u ^ 4) (nhds 0)

/-- Normalized low-Mach-number formulation of fourth-order consistency: for $\pi^*_0(\rho) \neq 0$
and $\varsigma_\rho \neq 0$, `IsLowVelocityConsistent` is equivalent to
$\frac{\pi^*(\rho, u)}{\pi^*_0(\rho)} - 1 = O((u / \varsigma_\rho)^4)$ as $u \to 0$. -/
theorem isLowVelocityConsistent_iff_machFourthOrder
    {piStar : ℝ → ℝ → ℝ} {piStar0 : ℝ → ℝ} {ρ ςρ : ℝ}
    (hpi0 : piStar0 ρ ≠ 0) (hς : ςρ ≠ 0) :
    IsLowVelocityConsistent piStar piStar0 ρ ↔
      (fun u : ℝ ↦ piStar ρ u / piStar0 ρ - 1) =O[nhds 0] (fun u : ℝ ↦ (u / ςρ) ^ 4) := by
  rw [isLowVelocityConsistent_iff]
  have hlhs : (fun u : ℝ ↦ piStar ρ u / piStar0 ρ - 1) =
      fun u : ℝ ↦ (piStar0 ρ)⁻¹ * (piStar ρ u - piStar0 ρ) := by
    ext u; field_simp
  have hrhs : (fun u : ℝ ↦ (u / ςρ) ^ 4) = fun u : ℝ ↦ (ςρ ^ 4)⁻¹ * u ^ 4 := by
    ext u; ring
  rw [hlhs, hrhs, Asymptotics.isBigO_const_mul_left_iff (inv_ne_zero hpi0),
    Asymptotics.isBigO_const_mul_right_iff (inv_ne_zero (pow_ne_zero 4 hς))]

/-- Zero-velocity pressure recovery: `IsLowVelocityConsistent piStar piStar0 ρ` implies
$\pi^*(\rho, 0) = \pi^*_0(\rho)$. -/
theorem isLowVelocityConsistent_zero_eq {piStar : ℝ → ℝ → ℝ} {piStar0 : ℝ → ℝ} {ρ : ℝ}
    (h : IsLowVelocityConsistent piStar piStar0 ρ) :
    piStar ρ 0 = piStar0 ρ := by
  rw [isLowVelocityConsistent_iff, Asymptotics.isBigO_iff] at h
  obtain ⟨c, hc⟩ := h
  have h0 : ‖piStar ρ 0 - piStar0 ρ‖ ≤ c * ‖(0 : ℝ) ^ 4‖ := hc.self_of_nhds
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, mul_zero,
    norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

private theorem pow_four_isLittleO_pow_le {k : ℕ} (hk : k ≤ 3) :
    (fun u : ℝ ↦ u ^ 4) =o[nhds 0] (fun u : ℝ ↦ u ^ k) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hpos : 0 < 4 - k := Nat.sub_pos_of_lt (Nat.lt_succ_of_le hk)
  have hlim : Filter.Tendsto (fun u : ℝ ↦ |u| ^ (4 - k)) (nhds 0) (nhds 0) := by
    simpa [zero_pow hpos.ne'] using (continuous_abs.tendsto (0 : ℝ)).pow (4 - k)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  have hsplit : |u| ^ 4 = |u| ^ (4 - k) * |u| ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_trans hk (by decide))]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hu.le (pow_nonneg (abs_nonneg u) k)

/-- Vanishing first velocity derivative at rest: `IsLowVelocityConsistent piStar piStar0 ρ` implies
$\left.\partial_u \pi^*(\rho, u)\right|_{u = 0} = 0$. -/
theorem isLowVelocityConsistent_hasDerivAt_zero {piStar : ℝ → ℝ → ℝ} {piStar0 : ℝ → ℝ} {ρ : ℝ}
    (h : IsLowVelocityConsistent piStar piStar0 ρ) :
    HasDerivAt (piStar ρ) 0 0 := by
  rw [hasDerivAt_iff_isLittleO, isLowVelocityConsistent_zero_eq h]
  have hlo : (fun u : ℝ ↦ piStar ρ u - piStar0 ρ) =o[nhds 0] (fun u : ℝ ↦ u ^ 1) :=
    h.trans_isLittleO (pow_four_isLittleO_pow_le (by decide))
  simpa using hlo

/-- Corollary: `deriv (piStar ρ) 0 = 0` under fourth-order low-velocity consistency. -/
theorem isLowVelocityConsistent_deriv_zero {piStar : ℝ → ℝ → ℝ} {piStar0 : ℝ → ℝ} {ρ : ℝ}
    (h : IsLowVelocityConsistent piStar piStar0 ρ) :
    deriv (piStar ρ) 0 = 0 :=
  (isLowVelocityConsistent_hasDerivAt_zero h).deriv

/-- At rest ($u = 0$), fourth-order low-velocity consistency implies that the generalized
propagation speeds with $\partial_\rho(\rho\pi^*) = \varsigma_\rho^2$ ($\varsigma_\rho \ge 0$)
recover $\pm \varsigma_\rho$. -/
theorem isLowVelocityConsistent_genHydroModes_at_zero
    {piStar : ℝ → ℝ → ℝ} {piStar0 : ℝ → ℝ} {ρ ςρ : ℝ}
    (h : IsLowVelocityConsistent piStar piStar0 ρ) (hς : 0 ≤ ςρ) :
    genHydroModePlus 0 (deriv (piStar ρ) 0) (ςρ ^ 2) = ςρ ∧
      genHydroModeMinus 0 (deriv (piStar ρ) 0) (ςρ ^ 2) = -ςρ := by
  rw [isLowVelocityConsistent_deriv_zero h, genHydroModePlus_zero_dpidu 0 hς,
    genHydroModeMinus_zero_dpidu 0 hς, hydroModePlus_def, hydroModeMinus_def]
  exact ⟨by ring, by ring⟩

/-- Sub-quadratic equilibrium pressure deviation: fourth-order low-velocity consistency implies
$\mathcal{P}^{\mathrm{eq}}(\pi^*(\rho, u), u) - \mathcal{P}^{\mathrm{eq}}(\pi^*_0(\rho), u) =
o(u^2)$ as $u \to 0$, confirming that velocity dependence is strictly weaker than the $u^2$
convective term in the diagonal equilibrium pressure. -/
theorem isLowVelocityConsistent_eqDiagPressure_isLittleO
    {piStar : ℝ → ℝ → ℝ} {piStar0 : ℝ → ℝ} {ρ : ℝ}
    (h : IsLowVelocityConsistent piStar piStar0 ρ) :
    (fun u : ℝ ↦ eqDiagPressure (piStar ρ u) u - eqDiagPressure (piStar0 ρ) u) =o[nhds 0]
      (fun u : ℝ ↦ u ^ 2) := by
  have heq : (fun u : ℝ ↦ eqDiagPressure (piStar ρ u) u - eqDiagPressure (piStar0 ρ) u) =
      fun u : ℝ ↦ piStar ρ u - piStar0 ρ := by
    ext u; rw [eqDiagPressure_def, eqDiagPressure_def]; ring
  rw [heq]
  exact h.trans_isLittleO (pow_four_isLittleO_pow_le (by decide))

/-! ### 3. Karlin--Ansumali entropic isothermal equilibrium and unconditional stability -/

/-- Karlin--Ansumali entropic isothermal reduced pressure
$\pi^*(u) = \varsigma^2 \left(2\sqrt{1 + (u / \varsigma)^2} - 1 - (u / \varsigma)^2\right)$. -/
noncomputable def entropicPiStar (u : ℝ) : ℝ :=
  latticeSoundSpeed ^ 2 *
    (2 * Real.sqrt (1 + (u / latticeSoundSpeed) ^ 2) - 1 - (u / latticeSoundSpeed) ^ 2)

theorem entropicPiStar_def (u : ℝ) :
    entropicPiStar u =
      latticeSoundSpeed ^ 2 *
        (2 * Real.sqrt (1 + (u / latticeSoundSpeed) ^ 2) - 1 - (u / latticeSoundSpeed) ^ 2) :=
  by rfl

private theorem one_add_three_sq_pos (u : ℝ) : 0 < 1 + 3 * u ^ 2 := by positivity

private theorem one_le_sqrt_one_add_three_sq (u : ℝ) : 1 ≤ Real.sqrt (1 + 3 * u ^ 2) :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + 3 * u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])

private theorem sqrt_one_add_three_sq_pos (u : ℝ) : 0 < Real.sqrt (1 + 3 * u ^ 2) :=
  lt_of_lt_of_le zero_lt_one (one_le_sqrt_one_add_three_sq u)

private theorem sq_sqrt_one_add_three_sq (u : ℝ) :
    Real.sqrt (1 + 3 * u ^ 2) ^ 2 = 1 + 3 * u ^ 2 :=
  Real.sq_sqrt (one_add_three_sq_pos u).le

/-- Simplified radical expression
$\pi^*(u) = \frac{2\sqrt{1 + 3 u^2} - 1 - 3 u^2}{3}$ of `entropicPiStar` using
$\varsigma^2 = 1 / 3$. -/
theorem entropicPiStar_eq (u : ℝ) :
    entropicPiStar u = (2 * Real.sqrt (1 + 3 * u ^ 2) - 1 - 3 * u ^ 2) / 3 := by
  rw [entropicPiStar_def, div_pow, latticeSoundSpeed_sq]
  have h : 1 + u ^ 2 / (1 / 3 : ℝ) = 1 + 3 * u ^ 2 := by ring
  rw [h]; ring

/-- Factored radical form $\pi^*(u) = \frac{s(2 - s)}{3}$ with $s = \sqrt{1 + 3 u^2}$. -/
theorem entropicPiStar_eq_mul_sub (u : ℝ) :
    entropicPiStar u = Real.sqrt (1 + 3 * u ^ 2) * (2 - Real.sqrt (1 + 3 * u ^ 2)) / 3 := by
  rw [entropicPiStar_eq]
  have hs := sq_sqrt_one_add_three_sq u
  linear_combination hs / 3

@[simp]
theorem entropicPiStar_zero : entropicPiStar 0 = latticeSoundSpeed ^ 2 := by
  rw [entropicPiStar_eq, latticeSoundSpeed_sq]; norm_num

/-- Asymptotic freedom at $u = 1$: the entropic reduced pressure vanishes identically at the
positive lattice speed limit. -/
@[simp]
theorem entropicPiStar_one : entropicPiStar 1 = 0 := by
  rw [entropicPiStar_eq, show (1 : ℝ) + 3 * 1 ^ 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Asymptotic freedom at $u = -1$: the entropic reduced pressure vanishes identically at the
negative lattice speed limit. -/
theorem entropicPiStar_neg_one : entropicPiStar (-1) = 0 := by
  rw [entropicPiStar_eq, show (1 : ℝ) + 3 * (-1) ^ 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Even parity $\pi^*(-u) = \pi^*(u)$ of the entropic reduced pressure. -/
@[simp]
theorem entropicPiStar_neg (u : ℝ) : entropicPiStar (-u) = entropicPiStar u := by
  rw [entropicPiStar_eq, entropicPiStar_eq, neg_sq]

/-- Exact sign characterization: `0 ≤ entropicPiStar u` iff $u \in [-1, 1]$. -/
theorem entropicPiStar_nonneg_iff (u : ℝ) :
    0 ≤ entropicPiStar u ↔ u ∈ Set.Icc (-1) 1 := by
  rw [entropicPiStar_eq_mul_sub, Set.mem_Icc]
  have hs_pos := sqrt_one_add_three_sq_pos u
  have hs_sq := sq_sqrt_one_add_three_sq u
  constructor
  · intro h
    have h2 : 0 ≤ 2 - Real.sqrt (1 + 3 * u ^ 2) := by
      by_contra hlt; push Not at hlt
      have hneg : Real.sqrt (1 + 3 * u ^ 2) * (2 - Real.sqrt (1 + 3 * u ^ 2)) / 3 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs_pos hlt) (by norm_num)
      linarith
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    have hu_sq : 1 + 3 * u ^ 2 ≤ 2 ^ 2 := by nlinarith
    have hs_le : Real.sqrt (1 + 3 * u ^ 2) ≤ 2 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_le_sqrt hu_sq
    have h2 : 0 ≤ 2 - Real.sqrt (1 + 3 * u ^ 2) := sub_nonneg.mpr hs_le
    positivity

/-- Exact strict positivity characterization: `0 < entropicPiStar u` iff $u \in (-1, 1)$. -/
theorem entropicPiStar_pos_iff (u : ℝ) :
    0 < entropicPiStar u ↔ u ∈ Set.Ioo (-1) 1 := by
  rw [entropicPiStar_eq_mul_sub, Set.mem_Ioo]
  have hs_pos := sqrt_one_add_three_sq_pos u
  have hs_sq := sq_sqrt_one_add_three_sq u
  constructor
  · intro h
    have h2 : 0 < 2 - Real.sqrt (1 + 3 * u ^ 2) := by
      by_contra hle; push Not at hle
      have hnp : Real.sqrt (1 + 3 * u ^ 2) * (2 - Real.sqrt (1 + 3 * u ^ 2)) / 3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle) (by norm_num)
      linarith
    have hu_sq : u ^ 2 < 1 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    have hu_sq : 1 + 3 * u ^ 2 < 2 ^ 2 := by nlinarith
    have hs_lt : Real.sqrt (1 + 3 * u ^ 2) < 2 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by positivity) hu_sq
    have h2 : 0 < 2 - Real.sqrt (1 + 3 * u ^ 2) := sub_pos.mpr hs_lt
    positivity

/-- The entropic reduced pressure is strictly positive on $(-1, 1)$. -/
theorem entropicPiStar_pos {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) : 0 < entropicPiStar u :=
  (entropicPiStar_pos_iff u).mpr hu

/-- The entropic reduced pressure is nonnegative on $[-1, 1]$. -/
theorem entropicPiStar_nonneg {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) : 0 ≤ entropicPiStar u :=
  (entropicPiStar_nonneg_iff u).mpr hu

/-- Diagonal reduced equilibrium pressure
$\mathcal{P}^{\mathrm{eq}}(u) = \pi^*(u) + u^2 = \frac{2\sqrt{1 + 3 u^2} - 1}{3}$ for the entropic
isothermal equilibrium. -/
theorem entropic_eqDiagPressure_eq (u : ℝ) :
    eqDiagPressure (entropicPiStar u) u = (2 * Real.sqrt (1 + 3 * u ^ 2) - 1) / 3 := by
  rw [eqDiagPressure_def, entropicPiStar_eq]; ring

private theorem entropic_diagPressure_bounds_iff (u : ℝ) :
    (|u| ≤ eqDiagPressure (entropicPiStar u) u ∧ eqDiagPressure (entropicPiStar u) u ≤ 1) ↔
      u ∈ Set.Icc (-1) 1 := by
  rw [entropic_eqDiagPressure_eq, Set.mem_Icc]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_ge : 1 ≤ s := one_le_sqrt_one_add_three_sq u
  have hs_sq : s ^ 2 = 1 + 3 * u ^ 2 := sq_sqrt_one_add_three_sq u
  have hsq_id : (2 * s - 1) ^ 2 - (3 * |u|) ^ 2 = (s - 2) ^ 2 := by
    rw [mul_pow, sq_abs]; linear_combination 3 * hs_sq
  have h_abs_le : |u| ≤ (2 * s - 1) / 3 := by
    have h1 : (3 * |u|) ^ 2 ≤ (2 * s - 1) ^ 2 := by nlinarith [sq_nonneg (s - 2)]
    have h2 : 0 ≤ 2 * s - 1 := by linarith
    have h3 : 3 * |u| ≤ 2 * s - 1 := by nlinarith [abs_nonneg u]
    linarith
  refine ⟨fun ⟨_, hle1⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ⟨h_abs_le, ?_⟩⟩
  · have hs_le2 : s ≤ 2 := by linarith
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · have hu_sq : 1 + 3 * u ^ 2 ≤ 2 ^ 2 := by nlinarith
    have hs_le2 : s ≤ 2 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_le_sqrt hu_sq
    linarith

private theorem entropic_diagPressure_strictBounds_iff (u : ℝ) :
    (|u| < eqDiagPressure (entropicPiStar u) u ∧ eqDiagPressure (entropicPiStar u) u < 1) ↔
      u ∈ Set.Ioo (-1) 1 := by
  rw [entropic_eqDiagPressure_eq, Set.mem_Ioo]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_ge : 1 ≤ s := one_le_sqrt_one_add_three_sq u
  have hs_sq : s ^ 2 = 1 + 3 * u ^ 2 := sq_sqrt_one_add_three_sq u
  have hsq_id : (2 * s - 1) ^ 2 - (3 * |u|) ^ 2 = (s - 2) ^ 2 := by
    rw [mul_pow, sq_abs]; linear_combination 3 * hs_sq
  refine ⟨fun ⟨_, hlt1⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hs_lt2 : s < 2 := by linarith
    have hu_sq : u ^ 2 < 1 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · have hu_sq : 1 + 3 * u ^ 2 < 2 ^ 2 := by nlinarith
    have hs_lt2 : s < 2 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by positivity) hu_sq
    have hpos : 0 < (2 * s - 1) ^ 2 - (3 * |u|) ^ 2 := by
      rw [hsq_id]; exact sq_pos_of_ne_zero (by linarith)
    have h3 : 3 * |u| < 2 * s - 1 := by nlinarith [abs_nonneg u]
    exact ⟨by linarith, by linarith⟩

/-- One-dimensional entropic equilibrium population nonnegativity characterization: for $\rho > 0$,
all three $\mathrm{D}1\mathrm{Q}3$ populations $f_\sigma^{\mathrm{eq}}(\pi^*(u), \rho, u)$ are
nonnegative iff $u \in [-1, 1]$. -/
theorem entropic_equilibriumPop1D_nonneg_iff {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    (∀ σ : Vel1D, 0 ≤ equilibriumPop1D (entropicPiStar u) ρ u σ) ↔ u ∈ Set.Icc (-1) 1 := by
  have hmul : (∀ σ : Vel1D, 0 ≤ equilibriumPop1D (entropicPiStar u) ρ u σ) ↔
      ∀ σ : Vel1D, 0 ≤ psiTriplet σ u (eqDiagPressure (entropicPiStar u) u) := by
    refine ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩
    · have hσ := h σ; rw [equilibriumPop1D_def] at hσ
      exact nonneg_of_mul_nonneg_right hσ hρ
    · rw [equilibriumPop1D_def]; exact mul_nonneg hρ.le (h σ)
  rw [hmul, psiTriplet_nonneg_iff, entropic_diagPressure_bounds_iff]

/-- One-dimensional entropic equilibrium population strict positivity characterization: for
$\rho > 0$, all three $\mathrm{D}1\mathrm{Q}3$ populations are strictly positive iff
$u \in (-1, 1)$. -/
theorem entropic_equilibriumPop1D_pos_iff {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    (∀ σ : Vel1D, 0 < equilibriumPop1D (entropicPiStar u) ρ u σ) ↔ u ∈ Set.Ioo (-1) 1 := by
  have hmul : (∀ σ : Vel1D, 0 < equilibriumPop1D (entropicPiStar u) ρ u σ) ↔
      ∀ σ : Vel1D, 0 < psiTriplet σ u (eqDiagPressure (entropicPiStar u) u) := by
    refine ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩
    · have hσ := h σ; rw [equilibriumPop1D_def] at hσ
      exact pos_of_mul_pos_right hσ hρ.le
    · rw [equilibriumPop1D_def]; exact mul_pos hρ (h σ)
  rw [hmul, psiTriplet_pos_iff, entropic_diagPressure_strictBounds_iff]

/-- Coordinatewise factorized $D$-dimensional entropic isothermal equilibrium population
$f_i^{\mathrm{eq,ent}}(\rho, \bm{u}) = \rho \prod_{\alpha = 1}^D
\Psi_{i\alpha}(u_\alpha, \pi^*(u_\alpha) + u_\alpha^2)$ on $\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def entropicEquilibriumPop {D : ℕ} (ρ : ℝ) (u : Fin D → ℝ) (i : VelDD D) : ℝ :=
  ρ * ∏ α : Fin D, psiTriplet (i α) (u α) (eqDiagPressure (entropicPiStar (u α)) (u α))

theorem entropicEquilibriumPop_def {D : ℕ} (ρ : ℝ) (u : Fin D → ℝ) (i : VelDD D) :
    entropicEquilibriumPop ρ u i =
      ρ * ∏ α : Fin D, psiTriplet (i α) (u α) (eqDiagPressure (entropicPiStar (u α)) (u α)) :=
  by rfl

/-- Coordinatewise factorized two-dimensional ($\mathrm{D}2\mathrm{Q}9$) entropic isothermal
equilibrium population. -/
noncomputable def entropicEquilibriumPop2D (ρ : ℝ) (u : Fin 2 → ℝ) (i : VelDD 2) : ℝ :=
  entropicEquilibriumPop ρ u i

theorem entropicEquilibriumPop2D_def (ρ : ℝ) (u : Fin 2 → ℝ) (i : VelDD 2) :
    entropicEquilibriumPop2D ρ u i =
      ρ * ∏ α : Fin 2, psiTriplet (i α) (u α) (eqDiagPressure (entropicPiStar (u α)) (u α)) :=
  by rfl

private theorem sum_prod_mul_entropicEquilibriumPop {D : ℕ} (ρ : ℝ) (u : Fin D → ℝ)
    (w : Fin D → Vel1D → ℝ) :
    (∑ i : VelDD D, (∏ α : Fin D, w α (i α)) * entropicEquilibriumPop ρ u i) =
      ρ * ∏ α : Fin D,
        ∑ σ : Vel1D,
          w α σ * psiTriplet σ (u α) (eqDiagPressure (entropicPiStar (u α)) (u α)) := by
  have hterm : ∀ i : VelDD D,
      (∏ α : Fin D, w α (i α)) * entropicEquilibriumPop ρ u i =
        ρ * ∏ α : Fin D,
          w α (i α) * psiTriplet (i α) (u α) (eqDiagPressure (entropicPiStar (u α)) (u α)) := by
    intro i; rw [entropicEquilibriumPop_def, Finset.prod_mul_distrib]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun α σ ↦
      w α σ * psiTriplet σ (u α) (eqDiagPressure (entropicPiStar (u α)) (u α)))]

/-- Zeroth moment conservation $\sum_i f_i^{\mathrm{eq,ent}}(\rho, \bm{u}) = \rho$ in arbitrary
dimension $D$. -/
@[simp]
theorem macroDensity_entropicEquilibriumPop {D : ℕ} (ρ : ℝ) (u : Fin D → ℝ) :
    macroDensity (entropicEquilibriumPop ρ u) = ρ := by
  simpa [macroDensity_def] using sum_prod_mul_entropicEquilibriumPop ρ u (fun _ _ ↦ (1 : ℝ))

/-- First moment conservation $\sum_i c_{i\alpha} f_i^{\mathrm{eq,ent}}(\rho, \bm{u}) =
\rho u_\alpha$ in arbitrary dimension $D$. -/
@[simp]
theorem macroMomentum_entropicEquilibriumPop {D : ℕ} (ρ : ℝ) (u : Fin D → ℝ) (α : Fin D) :
    macroMomentum (entropicEquilibriumPop ρ u) α = ρ * u α := by
  rw [macroMomentum_def]
  let w : Fin D → Vel1D → ℝ := fun β σ ↦ if β = α then vel1DVal σ else 1
  have hlhs : ∀ i : VelDD D, (∏ β : Fin D, w β (i β)) = velCoord i α := by
    intro i
    rw [Fintype.prod_eq_single α (fun β hβ ↦ by simp [w, hβ])]
    simp [w]
  have hrhs : (∏ β : Fin D, ∑ σ : Vel1D,
      w β σ * psiTriplet σ (u β) (eqDiagPressure (entropicPiStar (u β)) (u β))) = u α := by
    rw [Fintype.prod_eq_single α (fun β hβ ↦ by simp [w, hβ])]
    simp [w]
  simpa [hlhs, hrhs] using sum_prod_mul_entropicEquilibriumPop ρ u w

/-- Exact density and momentum moments of the two-dimensional $\mathrm{D}2\mathrm{Q}9$ entropic
equilibrium population `entropicEquilibriumPop2D`. -/
theorem entropicEquilibriumPop2D_moments (ρ : ℝ) (u : Fin 2 → ℝ) :
    macroDensity (entropicEquilibriumPop2D ρ u) = ρ ∧
      ∀ α : Fin 2, macroMomentum (entropicEquilibriumPop2D ρ u) α = ρ * u α :=
  ⟨macroDensity_entropicEquilibriumPop ρ u, macroMomentum_entropicEquilibriumPop ρ u⟩

private theorem exists_pos_psiTriplet (v P : ℝ) : ∃ σ : Vel1D, 0 < psiTriplet σ v P := by
  by_contra hall; push Not at hall
  have hsum := sum_psiTriplet v P
  rw [sum_vel1D] at hsum
  linarith [hall .neg, hall .zero, hall .pos]

/-- Exact population nonnegativity characterization of `entropicEquilibriumPop` in arbitrary
dimension $D$: for $\rho > 0$, all $3^D$ discrete populations are nonnegative iff
$\bm{u} \in [-1, 1]^D$. -/
theorem entropicEquilibriumPop_nonneg_iff {D : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : Fin D → ℝ) :
    (∀ i : VelDD D, 0 ≤ entropicEquilibriumPop ρ u i) ↔ ∀ α : Fin D, u α ∈ Set.Icc (-1) 1 := by
  constructor
  · intro h α
    classical
    choose i₀ hi₀ using fun β : Fin D ↦
      exists_pos_psiTriplet (u β) (eqDiagPressure (entropicPiStar (u β)) (u β))
    rw [← entropic_diagPressure_bounds_iff, ← psiTriplet_nonneg_iff]
    intro σ
    have hval := h (Function.update i₀ α σ)
    rw [entropicEquilibriumPop_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)] at hval
    simp only [Function.update_self] at hval
    have hrest_pos : 0 < ∏ x ∈ Finset.univ.erase α,
        psiTriplet (Function.update i₀ α σ x) (u x)
          (eqDiagPressure (entropicPiStar (u x)) (u x)) :=
      Finset.prod_pos fun β hβ ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hβ).1]; exact hi₀ β
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right hval hρ) hrest_pos
  · intro hu i
    rw [entropicEquilibriumPop_def]
    refine mul_nonneg hρ.le (Finset.prod_nonneg fun α _ ↦ ?_)
    exact ((psiTriplet_nonneg_iff _ _).mpr ((entropic_diagPressure_bounds_iff (u α)).mpr (hu α)))
      (i α)

/-- Exact population strict positivity characterization of `entropicEquilibriumPop` in arbitrary
dimension $D$: for $\rho > 0$, all $3^D$ discrete populations are strictly positive iff
$\bm{u} \in (-1, 1)^D$. -/
theorem entropicEquilibriumPop_pos_iff {D : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : Fin D → ℝ) :
    (∀ i : VelDD D, 0 < entropicEquilibriumPop ρ u i) ↔ ∀ α : Fin D, u α ∈ Set.Ioo (-1) 1 := by
  constructor
  · intro h α
    classical
    choose i₀ hi₀ using fun β : Fin D ↦
      exists_pos_psiTriplet (u β) (eqDiagPressure (entropicPiStar (u β)) (u β))
    rw [← entropic_diagPressure_strictBounds_iff, ← psiTriplet_pos_iff]
    intro σ
    have hval := h (Function.update i₀ α σ)
    rw [entropicEquilibriumPop_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)] at hval
    simp only [Function.update_self] at hval
    have hrest_pos : 0 < ∏ x ∈ Finset.univ.erase α,
        psiTriplet (Function.update i₀ α σ x) (u x)
          (eqDiagPressure (entropicPiStar (u x)) (u x)) :=
      Finset.prod_pos fun β hβ ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hβ).1]; exact hi₀ β
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hval hρ.le) hrest_pos.le
  · intro hu i
    rw [entropicEquilibriumPop_def]
    refine mul_pos hρ (Finset.prod_pos fun α _ ↦ ?_)
    exact ((psiTriplet_pos_iff _ _).mpr ((entropic_diagPressure_strictBounds_iff (u α)).mpr (hu α)))
      (i α)

/-- Two-dimensional $\mathrm{D}2\mathrm{Q}9$ entropic equilibrium population nonnegativity and
strict positivity across $[-1, 1]^2$ and $(-1, 1)^2$ for $\rho > 0$. -/
theorem entropicEquilibriumPop2D_nonneg_and_pos {ρ : ℝ} (hρ : 0 < ρ) (u : Fin 2 → ℝ) :
    ((∀ α : Fin 2, u α ∈ Set.Icc (-1) 1) → ∀ i : VelDD 2, 0 ≤ entropicEquilibriumPop2D ρ u i) ∧
      ((∀ α : Fin 2, u α ∈ Set.Ioo (-1) 1) → ∀ i : VelDD 2, 0 < entropicEquilibriumPop2D ρ u i) :=
  ⟨(entropicEquilibriumPop_nonneg_iff hρ u).mpr, (entropicEquilibriumPop_pos_iff hρ u).mpr⟩

/-- Exact velocity derivative $\frac{\mathrm{d}\pi^*}{\mathrm{d}u}(u) =
2 u \left(\frac{1}{\sqrt{1 + 3 u^2}} - 1\right)$ of `entropicPiStar` for all $u \in \mathbb{R}$. -/
theorem hasDerivAt_entropicPiStar (u : ℝ) :
    HasDerivAt entropicPiStar (2 * u * (1 / Real.sqrt (1 + 3 * u ^ 2) - 1)) u := by
  have hfn : entropicPiStar = fun v : ℝ ↦ (2 * Real.sqrt (1 + 3 * v ^ 2) - 1 - 3 * v ^ 2) / 3 :=
    funext entropicPiStar_eq
  rw [hfn]
  have hquad : HasDerivAt (fun v : ℝ ↦ 1 + 3 * v ^ 2) (6 * u) u := by
    have h1 := ((hasDerivAt_id' u).pow 2).const_mul 3
    exact ((hasDerivAt_const u (1 : ℝ)).add h1).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun v : ℝ ↦ Real.sqrt (1 + 3 * v ^ 2))
      (6 * u / (2 * Real.sqrt (1 + 3 * u ^ 2))) u :=
    hquad.sqrt (one_add_three_sq_pos u).ne'
  have hnum : HasDerivAt (fun v : ℝ ↦ 2 * Real.sqrt (1 + 3 * v ^ 2) - 1 - 3 * v ^ 2)
      (2 * (6 * u / (2 * Real.sqrt (1 + 3 * u ^ 2))) - 0 - 3 * (2 * u ^ (2 - 1) * 1)) u :=
    ((hsqrt.const_mul 2).sub (hasDerivAt_const u (1 : ℝ))).sub
      (((hasDerivAt_id' u).pow 2).const_mul 3)
  refine (hnum.div_const 3).congr_deriv ?_
  have hs_ne : Real.sqrt (1 + 3 * u ^ 2) ≠ 0 := (sqrt_one_add_three_sq_pos u).ne'
  field_simp; ring

/-- Closed-form derivative formula for `entropicPiStar` at every velocity $u \in \mathbb{R}$. -/
theorem deriv_entropicPiStar (u : ℝ) :
    deriv entropicPiStar u = 2 * u * (1 / Real.sqrt (1 + 3 * u ^ 2) - 1) :=
  (hasDerivAt_entropicPiStar u).deriv

/-- Global rationalized deviation identity
$\pi^*(u) - \varsigma^2 = -\frac{3 u^4}{(\sqrt{1 + 3 u^2} + 1)^2}$ for all $u \in \mathbb{R}$. -/
theorem entropicPiStar_sub_latticeSoundSpeed_sq (u : ℝ) :
    entropicPiStar u - latticeSoundSpeed ^ 2 =
      -3 * u ^ 4 / (Real.sqrt (1 + 3 * u ^ 2) + 1) ^ 2 := by
  rw [entropicPiStar_eq, latticeSoundSpeed_sq]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_pos : 0 < s + 1 := by linarith [sqrt_one_add_three_sq_pos u]
  have hs_sq : s ^ 2 = 1 + 3 * u ^ 2 := sq_sqrt_one_add_three_sq u
  have hu2 : u ^ 2 = (s ^ 2 - 1) / 3 := by linarith
  have hu4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
  rw [eq_div_iff (pow_ne_zero 2 hs_pos.ne'), hu4, hu2]; ring

/-- The entropic isothermal reduced pressure satisfies the fourth-order low-velocity consistency
condition $\pi^*(u) - \varsigma^2 = O(u^4)$ as $u \to 0$ at every fluid density $\rho$. -/
theorem isLowVelocityConsistent_entropicPiStar (ρ : ℝ) :
    IsLowVelocityConsistent (fun _ v ↦ entropicPiStar v) (fun _ ↦ latticeSoundSpeed ^ 2) ρ := by
  rw [isLowVelocityConsistent_iff]
  refine Asymptotics.IsBigO.of_bound (3 / 4) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [entropicPiStar_sub_latticeSoundSpeed_sq u, Real.norm_eq_abs, Real.norm_eq_abs]
  have hs_ge : 2 ≤ Real.sqrt (1 + 3 * u ^ 2) + 1 := by linarith [one_le_sqrt_one_add_three_sq u]
  have hden_ge : 4 ≤ (Real.sqrt (1 + 3 * u ^ 2) + 1) ^ 2 := by nlinarith
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  rw [abs_div, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, abs_of_nonneg hu4_nn,
    abs_of_pos (by linarith : 0 < (Real.sqrt (1 + 3 * u ^ 2) + 1) ^ 2)]
  exact div_le_of_le_mul₀ (by linarith) (by positivity) (by nlinarith)

/-- Sharpness of fourth-order consistency for `entropicPiStar`: the deviation
$\pi^*(u) - \varsigma^2$ is not $o(u^4)$ as $u \to 0$. -/
theorem entropicPiStar_sub_not_isLittleO_pow_four :
    ¬ ((fun u : ℝ ↦ entropicPiStar u - latticeSoundSpeed ^ 2) =o[nhds 0] (fun u : ℝ ↦ u ^ 4)) := by
  intro hlo
  have hbound := hlo.def (by norm_num : (0 : ℝ) < 1 / 6)
  have hseq : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq.eventually hbound)
  set u : ℝ := 1 / ((N : ℝ) + 2)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le : u ≤ 1 := by
    dsimp [u]; rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N])]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have huN := hN N le_rfl
  rw [entropicPiStar_sub_latticeSoundSpeed_sq u, Real.norm_eq_abs, Real.norm_eq_abs] at huN
  have hs_le : Real.sqrt (1 + 3 * u ^ 2) ≤ 2 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < (Real.sqrt (1 + 3 * u ^ 2) + 1) ^ 2 := by
    positivity [sqrt_one_add_three_sq_pos u]
  have hden_le : (Real.sqrt (1 + 3 * u ^ 2) + 1) ^ 2 ≤ 9 := by
    nlinarith [sqrt_one_add_three_sq_pos u]
  have hu4_pos : 0 < u ^ 4 := pow_pos hu_pos 4
  rw [abs_div, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, abs_of_pos hu4_pos,
    abs_of_pos hden_pos] at huN
  have hge : u ^ 4 / 3 ≤ 3 * u ^ 4 / (Real.sqrt (1 + 3 * u ^ 2) + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
  linarith

/-- Forward generalized propagation speed $c^+_{\mathrm{ent}}(u)$ of the isothermal entropic
equilibrium. -/
noncomputable def entropicModePlus (u : ℝ) : ℝ :=
  genHydroModePlus u (deriv entropicPiStar u) (entropicPiStar u)

theorem entropicModePlus_def (u : ℝ) :
    entropicModePlus u = genHydroModePlus u (deriv entropicPiStar u) (entropicPiStar u) := by rfl

/-- Backward generalized propagation speed $c^-_{\mathrm{ent}}(u)$ of the isothermal entropic
equilibrium. -/
noncomputable def entropicModeMinus (u : ℝ) : ℝ :=
  genHydroModeMinus u (deriv entropicPiStar u) (entropicPiStar u)

theorem entropicModeMinus_def (u : ℝ) :
    entropicModeMinus u = genHydroModeMinus u (deriv entropicPiStar u) (entropicPiStar u) := by rfl

private theorem entropic_discriminant_eq (u : ℝ) :
    (deriv entropicPiStar u / 2) ^ 2 + entropicPiStar u =
      ((2 * Real.sqrt (1 + 3 * u ^ 2) - 1) / 3) / Real.sqrt (1 + 3 * u ^ 2) ^ 2 := by
  rw [deriv_entropicPiStar, entropicPiStar_eq]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_ne : s ≠ 0 := (sqrt_one_add_three_sq_pos u).ne'
  have hs_sq : s ^ 2 = 1 + 3 * u ^ 2 := sq_sqrt_one_add_three_sq u
  have hu2 : u ^ 2 = (s ^ 2 - 1) / 3 := by linarith
  field_simp; rw [hu2]; ring

private theorem entropic_discriminant_pos (u : ℝ) :
    0 < (deriv entropicPiStar u / 2) ^ 2 + entropicPiStar u := by
  rw [entropic_discriminant_eq]
  have hs_ge := one_le_sqrt_one_add_three_sq u
  have hs_pos := sqrt_one_add_three_sq_pos u
  have hnum : 0 < (2 * Real.sqrt (1 + 3 * u ^ 2) - 1) / 3 := by linarith
  exact div_pos hnum (sq_pos_of_pos hs_pos)

/-- Closed-form radical formula
$c^+_{\mathrm{ent}}(u) = \frac{u + \sqrt{(2\sqrt{1 + 3 u^2} - 1) / 3}}{\sqrt{1 + 3 u^2}}$ for all
$u \in \mathbb{R}$. -/
theorem entropicModePlus_eq (u : ℝ) :
    entropicModePlus u =
      (u + Real.sqrt ((2 * Real.sqrt (1 + 3 * u ^ 2) - 1) / 3)) /
        Real.sqrt (1 + 3 * u ^ 2) := by
  rw [entropicModePlus_def, genHydroModePlus_def, entropic_discriminant_eq, deriv_entropicPiStar]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_pos : 0 < s := sqrt_one_add_three_sq_pos u
  have hnum_nn : 0 ≤ (2 * s - 1) / 3 := by linarith [one_le_sqrt_one_add_three_sq u]
  rw [Real.sqrt_div hnum_nn, Real.sqrt_sq hs_pos.le]
  field_simp; ring

/-- Closed-form radical formula
$c^-_{\mathrm{ent}}(u) = \frac{u - \sqrt{(2\sqrt{1 + 3 u^2} - 1) / 3}}{\sqrt{1 + 3 u^2}}$ for all
$u \in \mathbb{R}$. -/
theorem entropicModeMinus_eq (u : ℝ) :
    entropicModeMinus u =
      (u - Real.sqrt ((2 * Real.sqrt (1 + 3 * u ^ 2) - 1) / 3)) /
        Real.sqrt (1 + 3 * u ^ 2) := by
  rw [entropicModeMinus_def, genHydroModeMinus_def, entropic_discriminant_eq, deriv_entropicPiStar]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_pos : 0 < s := sqrt_one_add_three_sq_pos u
  have hnum_nn : 0 ≤ (2 * s - 1) / 3 := by linarith [one_le_sqrt_one_add_three_sq u]
  rw [Real.sqrt_div hnum_nn, Real.sqrt_sq hs_pos.le]
  field_simp; ring

/-- For every velocity $u \in \mathbb{R}$, `entropicModeMinus u < entropicModePlus u`. -/
theorem entropicModeMinus_lt_entropicModePlus (u : ℝ) :
    entropicModeMinus u < entropicModePlus u :=
  genHydroModeMinus_lt_genHydroModePlus u (entropic_discriminant_pos u)

@[simp]
theorem entropicModePlus_zero : entropicModePlus 0 = latticeSoundSpeed := by
  rw [entropicModePlus_eq, latticeSoundSpeed_def]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one, mul_one, zero_add,
    div_one]
  rw [show (2 - 1 : ℝ) / 3 = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

@[simp]
theorem entropicModeMinus_zero : entropicModeMinus 0 = -latticeSoundSpeed := by
  rw [entropicModeMinus_eq, latticeSoundSpeed_def]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one, mul_one, zero_sub,
    div_one]
  rw [show (2 - 1 : ℝ) / 3 = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Asymptotic-freedom endpoint evaluation at $u = 1$: $(c^+_{\mathrm{ent}}(1),
c^-_{\mathrm{ent}}(1)) = (1, 0)$. -/
@[simp]
theorem entropicModes_one : entropicModePlus 1 = 1 ∧ entropicModeMinus 1 = 0 := by
  have hs : Real.sqrt (1 + 3 * (1 : ℝ) ^ 2) = 2 := by
    rw [show (1 : ℝ) + 3 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [entropicModePlus_eq, entropicModeMinus_eq, hs]
  norm_num

/-- Asymptotic-freedom endpoint evaluation at $u = -1$: $(c^+_{\mathrm{ent}}(-1),
c^-_{\mathrm{ent}}(-1)) = (0, -1)$. -/
@[simp]
theorem entropicModes_neg_one : entropicModePlus (-1) = 0 ∧ entropicModeMinus (-1) = -1 := by
  have hs : Real.sqrt (1 + 3 * (-1 : ℝ) ^ 2) = 2 := by
    rw [show (1 : ℝ) + 3 * (-1) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [entropicModePlus_eq, entropicModeMinus_eq, hs]
  norm_num

/-- Exact eigen-mode boundedness characterization for the entropic isothermal equilibrium:
`IsHydroModeBounded (entropicModePlus u) (entropicModeMinus u)` holds iff $u \in [-1, 1]$. -/
theorem entropicModes_isHydroModeBounded_iff (u : ℝ) :
    IsHydroModeBounded (entropicModePlus u) (entropicModeMinus u) ↔ u ∈ Set.Icc (-1) 1 := by
  rw [isHydroModeBounded_iff, entropicModePlus_eq, entropicModeMinus_eq, Set.mem_Icc]
  set s := Real.sqrt (1 + 3 * u ^ 2)
  have hs_ge : 1 ≤ s := one_le_sqrt_one_add_three_sq u
  have hs_pos : 0 < s := sqrt_one_add_three_sq_pos u
  have hs_sq : s ^ 2 = 1 + 3 * u ^ 2 := sq_sqrt_one_add_three_sq u
  have hu2 : u ^ 2 = (s ^ 2 - 1) / 3 := by linarith
  set r := Real.sqrt ((2 * s - 1) / 3)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (2 * s - 1) / 3 := Real.sq_sqrt (by linarith)
  have hr_sub_u : r ^ 2 - u ^ 2 = s * (2 - s) / 3 := by rw [hr_sq, hu2]; ring
  constructor
  · rintro ⟨hp0, _, _, hm0⟩
    have hur0 : 0 ≤ u + r := by
      by_contra hlt; push Not at hlt; linarith [div_neg_of_neg_of_pos hlt hs_pos]
    have hur1 : u - r ≤ 0 := by
      by_contra hgt; push Not at hgt; linarith [div_pos hgt hs_pos]
    have habs : |u| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_nn : 0 ≤ s * (2 - s) / 3 := by
      rw [← hr_sub_u]; nlinarith [sq_abs u, abs_nonneg u]
    have hs_le2 : s ≤ 2 := by
      by_contra hgt; push Not at hgt
      linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs_pos (by linarith : 2 - s < 0))
        (by norm_num : (0 : ℝ) < 3)]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    have hs_le2 : s ≤ 2 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_le_sqrt (by nlinarith)
    have hr_ge_abs : |u| ≤ r := by
      have hnn : 0 ≤ s * (2 - s) / 3 :=
        div_nonneg (mul_nonneg hs_pos.le (by linarith)) (by norm_num)
      have h1 : |u| ^ 2 ≤ r ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg u]
    have h3u_le : 3 * |u| ≤ 2 * s - 1 := by
      have hid : (2 * s - 1) ^ 2 - (3 * |u|) ^ 2 = (s - 2) ^ 2 := by
        rw [mul_pow, sq_abs, hu2]; ring
      nlinarith [sq_nonneg (s - 2), abs_nonneg u]
    have hs_sub_pos : 0 < s - |u| := by linarith
    have hr_le_s : r ≤ s - |u| := by
      have hid : (s - |u|) ^ 2 - r ^ 2 = 2 * s * (2 * s - 1 - 3 * |u|) / 3 := by
        have habs2 : |u| ^ 2 = (s ^ 2 - 1) / 3 := by rw [sq_abs]; exact hu2
        rw [hr_sq]; linear_combination habs2
      have hnn : 0 ≤ (s - |u|) ^ 2 - r ^ 2 :=
        hid ▸ div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      nlinarith
    rcases abs_le.mp hr_ge_abs with ⟨hu_lo, hu_hi⟩
    refine ⟨div_nonneg (by linarith) hs_pos.le,
      (div_le_one hs_pos).mpr (by linarith [le_abs_self u]),
      (le_div_iff₀ hs_pos).mpr (by linarith [neg_abs_le u]),
      div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le⟩

/-- Unconditional hydrodynamic eigen-mode boundedness: for every $u \in [-1, 1]$,
$0 \le c^+_{\mathrm{ent}}(u) \le 1$ and $-1 \le c^-_{\mathrm{ent}}(u) \le 0$. -/
theorem entropicModes_isHydroModeBounded {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    IsHydroModeBounded (entropicModePlus u) (entropicModeMinus u) :=
  (entropicModes_isHydroModeBounded_iff u).mpr hu

/-- Both hydrodynamic acoustic attenuation rates $\mathcal{R}^+$ and $\mathcal{R}^-$ of the
entropic isothermal equilibrium are nonnegative across the entire velocity range $u \in [-1, 1]$. -/
theorem entropicModes_attenuationRates_nonneg {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    0 ≤ attenuationRatePlus latticeSoundSpeed (entropicModePlus u) (entropicModeMinus u) ∧
      0 ≤ attenuationRateMinus latticeSoundSpeed (entropicModePlus u) (entropicModeMinus u) :=
  (attenuationRates_nonneg_iff_isHydroModeBounded (entropicModeMinus_lt_entropicModePlus u)).mpr
    (entropicModes_isHydroModeBounded hu)

/-- Exact conservative $\mathrm{D}1\mathrm{Q}3$ equilibrium directional derivative for the
isothermal entropic equation of state at any state $(\rho, u)$ with $\rho \neq 0$. -/
theorem hasDerivAt_entropic_d1q3ConsEquilibrium {ρ : ℝ} (hρ : ρ ≠ 0) (u : ℝ)
    (df : Vel1D → ℝ) (σ : Vel1D) :
    HasDerivAt (fun ε : ℝ ↦
        d1q3ConsEquilibrium (fun _ v ↦ entropicPiStar v)
          (ρ + ε * macroDensity1D df) (ρ * u + ε * macroMomentum1D df) σ)
      ((d1q3EqJacobian (entropicModePlus u) (entropicModeMinus u)).mulVec df σ) 0 := by
  have hdu : HasDerivAt entropicPiStar (deriv entropicPiStar u) u := by
    rw [deriv_entropicPiStar]; exact hasDerivAt_entropicPiStar u
  let L : ℝ × ℝ →L[ℝ] ℝ := (deriv entropicPiStar u) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpi : HasFDerivAt (Function.uncurry fun _ : ℝ ↦ entropicPiStar) L (ρ, u) := by
    refine (hdu.hasFDerivAt.comp (ρ, u)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    ext <;> simp [L, mul_comm]
  have hdP : HasDerivAt (fun r : ℝ ↦ r * entropicPiStar u) (entropicPiStar u) ρ :=
    ((hasDerivAt_id' ρ).mul_const (entropicPiStar u)).congr_deriv (one_mul _)
  rw [entropicModePlus_def, entropicModeMinus_def,
    ← velDepD1Q3EqJacobian_eq_d1q3EqJacobian u (entropic_discriminant_pos u).le]
  exact (velDep_hasDerivAt_d1q3ConsEquilibrium_and_stable_iff (β := 1 / 2) hρ hpi hdu hdP
    (entropic_discriminant_pos u).le (by norm_num) (by norm_num)).1 df σ

/-- Unconditional all-Knudsen discrete $\mathrm{D}1\mathrm{Q}3$ linear stability of the entropic
isothermal equilibrium across the entire lattice velocity interval $u \in [-1, 1]$ and for every
relaxation parameter $\beta \in [0, 1]$ (independently of kinematic viscosity). -/
theorem entropic_isD1Q3DiscreteStable_unconditional {β u : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc (-1) 1) :
    IsD1Q3DiscreteStable β (entropicModePlus u) (entropicModeMinus u) := by
  rw [entropicModePlus_def, entropicModeMinus_def,
    ← isVelDepD1Q3DiscreteStable_iff_isD1Q3DiscreteStable u (entropic_discriminant_pos u).le]
  exact velDep_isD1Q3DiscreteStable_of_isHydroModeBounded hβ (entropic_discriminant_pos u).le
    (entropicModes_isHydroModeBounded hu)

/-- Sharp all-Knudsen discrete stability characterization for the entropic isothermal equilibrium in
the dissipative regime $0 < \beta < 1$: `IsD1Q3DiscreteStable` holds iff $u \in [-1, 1]$. -/
theorem entropic_isD1Q3DiscreteStable_iff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (u : ℝ) :
    IsD1Q3DiscreteStable β (entropicModePlus u) (entropicModeMinus u) ↔ u ∈ Set.Icc (-1) 1 := by
  rw [entropicModePlus_def, entropicModeMinus_def,
    ← isVelDepD1Q3DiscreteStable_iff_isD1Q3DiscreteStable u (entropic_discriminant_pos u).le,
    velDep_isD1Q3DiscreteStable_iff_isHydroModeBounded hβ0 hβ1 (entropic_discriminant_pos u).le,
    ← entropicModePlus_def, ← entropicModeMinus_def, entropicModes_isHydroModeBounded_iff]

/-- Direct stability comparison between the entropic isothermal equilibrium and the standard
polynomial isothermal equilibrium ($\pi^* = \varsigma^2$): at $u = 1 / 2 \in [-1, 1]$ and
$\beta = 1 / 2 \in (0, 1)$, the entropic LBGK model is all-Knudsen linearly stable whereas the
standard isothermal LBGK model is linearly unstable (since $|u| > 1 - 1 / \sqrt{3}$). -/
theorem entropic_vs_standard_isothermal_stability :
    (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 ∧
      IsD1Q3DiscreteStable (1 / 2) (entropicModePlus (1 / 2)) (entropicModeMinus (1 / 2)) ∧
      ¬ IsD1Q3DiscreteStable (1 / 2)
          (hydroModePlus (1 / 2) latticeSoundSpeed)
          (hydroModeMinus (1 / 2) latticeSoundSpeed) := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    entropic_isD1Q3DiscreteStable_unconditional ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [isD1Q3DiscreteStable_iff_box (by norm_num) (by norm_num)
      (hydroModeMinus_le_hydroModePlus latticeSoundSpeed_pos.le),
    ← isHydroModeBounded_iff, isHydroModeBounded_hydroModes_iff_abs_le_min]
  rcases maxVelocityAtLatticeSoundSpeed_bounds with ⟨hmin, _, hhi⟩
  rw [hmin, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end Papers.arxiv_2503_07646
