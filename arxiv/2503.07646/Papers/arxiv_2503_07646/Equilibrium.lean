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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Lattice Bhatnagar--Gross--Krook Equilibria and Non-Ideal Equations of State

This module formalizes under standard Lean axioms the generic $\mathrm{D}D\mathrm{Q}3^D$
lattice Bhatnagar--Gross--Krook (LBGK) kinetic framework and non-ideal equations of state from
S. A. Hosseini and I. V. Karlin, *Linear stability of lattice Boltzmann models with non-ideal
equation of state* (`arXiv:2503.07646v1`).

We construct the one-dimensional three-velocity stencil $\mathrm{D}1\mathrm{Q}3$ (`Vel1D`) and its
$D$-dimensional tensor-product stencil $\mathrm{D}D\mathrm{Q}3^D$ (`VelDD D`), prove the exact
lattice cubic velocity identity $c_{i\alpha}^3 = c_{i\alpha}$, define macroscopic density,
momentum, and flow velocity moments, construct the equilibrium triplet $\Psi_\sigma(u, \mathcal{P})$
and factorized equilibrium populations $f_i^{\mathrm{eq}}(\rho, \bm{u})$, and prove exact
arbitrary-dimension moments of orders zero through three (exhibiting the $\mathrm{D}D\mathrm{Q}3^D$
diagonal third-moment bias relative to the Maxwell--Boltzmann third moment) together with marginal
fiber projections onto $\mathrm{D}1\mathrm{Q}3$. We then formalize the LBGK collision operator,
discrete spacetime evolution equation, kinematic viscosity relation, and thermodynamic equations of
state (shallow water, van der Waals including critical point and spinodal non-hyperbolicity, and
isothermal ideal gas).

## Main declarations

* `Papers.arxiv_2503_07646.Vel1D`, `Papers.arxiv_2503_07646.vel1DVal`,
  `Papers.arxiv_2503_07646.VelDD`, `Papers.arxiv_2503_07646.velCoord`:
  discrete $\mathrm{D}1\mathrm{Q}3$ and $\mathrm{D}D\mathrm{Q}3^D$ velocity stencils and real
  coordinate embeddings satisfying $c_{i\alpha}^3 = c_{i\alpha}$.
* `Papers.arxiv_2503_07646.macroDensity`, `Papers.arxiv_2503_07646.macroMomentum`,
  `Papers.arxiv_2503_07646.macroVelocity`, `Papers.arxiv_2503_07646.macroDensity1D`,
  `Papers.arxiv_2503_07646.macroMomentum1D`, `Papers.arxiv_2503_07646.macroVelocity1D`:
  hydrodynamic density, momentum, and velocity moments of discrete velocity populations.
* `Papers.arxiv_2503_07646.psiTriplet`, `Papers.arxiv_2503_07646.eqDiagPressure`,
  `Papers.arxiv_2503_07646.equilibriumPop1D`, `Papers.arxiv_2503_07646.equilibriumPop`:
  equilibrium triplet $\Psi_\sigma(u, \mathcal{P})$, reduced diagonal pressure
  $\mathcal{P}_{\alpha\alpha}^{\mathrm{eq}} = \pi^* + u_\alpha^2$, and factorized equilibrium
  populations in one and $D$ dimensions.
* `Papers.arxiv_2503_07646.macroDensity_equilibriumPop`,
  `Papers.arxiv_2503_07646.macroMomentum_equilibriumPop`,
  `Papers.arxiv_2503_07646.secondMoment_equilibriumPop`,
  `Papers.arxiv_2503_07646.thirdMoment_equilibriumPop`,
  `Papers.arxiv_2503_07646.sum_fiber_equilibriumPop`,
  `Papers.arxiv_2503_07646.sum_fiber_transverse_vel_equilibriumPop`:
  exact arbitrary-$D$ hydrodynamic moments (orders $0, 1, 2, 3$) and transverse fiber projections.
* `Papers.arxiv_2503_07646.lbgkCollision`, `Papers.arxiv_2503_07646.SatisfiesLBGK`,
  `Papers.arxiv_2503_07646.kinematicViscosity`:
  LBGK collision operator, discrete evolution equation, conservation laws, and viscosity relation.
* `Papers.arxiv_2503_07646.thermoPressure`, `Papers.arxiv_2503_07646.IsNonIdealAt`,
  `Papers.arxiv_2503_07646.IsHyperbolicEOSAt`, `Papers.arxiv_2503_07646.eosSoundSpeed`,
  `Papers.arxiv_2503_07646.shallowWaterPiStar`, `Papers.arxiv_2503_07646.vanDerWaalsPiStar`,
  `Papers.arxiv_2503_07646.idealGasPiStar`:
  thermodynamic pressure $P(\rho) = \rho\pi^*(\rho)$, thermodynamic speed of sound
  $\varsigma_\rho = \sqrt{\partial_\rho(\rho\pi^*)}$, and concrete equations of state.

## Source correspondence

* Section II, Eqs. (1) and (2): `Vel1D`, `VelDD`,
  `macroDensity`, `macroMomentum`, `macroVelocity`, `lbgkCollision`, `SatisfiesLBGK`.
* Section II, Eqs. (3)--(7): `psiTriplet`, `eqDiagPressure`, `equilibriumPop1D`, `equilibriumPop`,
  and their exact moments `macroDensity_equilibriumPop`, `macroMomentum_equilibriumPop`,
  `secondMoment_equilibriumPop`, `thirdMoment_equilibriumPop`.
* Section II, Eqs. (8), (9), and (10): `kinematicViscosity`, `latticeSoundSpeed`, `IsNonIdealAt`.
* Section II, Eqs. (11), (12), Fig. 1, Section III.A Eqs. (16), (17), (27), (28), Fig. 4, and
  Section IV.D Eq. (51): `thermoPressure`, `IsHyperbolicEOSAt`, `eosSoundSpeed`,
  `shallowWaterPiStar`, `vanDerWaalsPiStar`, `vdwCritDensity`, `vdwCritTemp`, `vdwCritPressure`,
  `not_isHyperbolicEOSAt_vdw_of_lt_critTemp`, `not_isHyperbolicEOSAt_vdw_at_pole`,
  `eosSoundSpeed_vdw_fig4_bounds`, `idealGasPiStar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_07646

/-! ### 1. Discrete $\mathrm{D}1\mathrm{Q}3$ and $\mathrm{D}D\mathrm{Q}3^D$ velocity stencils -/

/-- Discrete one-dimensional three-velocity index $\sigma \in \{-1, 0, +1\}$ for the
$\mathrm{D}1\mathrm{Q}3$ lattice stencil. -/
inductive Vel1D : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

/-- Explicit finite enumeration `{.neg, .zero, .pos}` of the one-dimensional three-velocity
stencil `Vel1D`. -/
instance instFintypeVel1D : Fintype Vel1D where
  elems := {.neg, .zero, .pos}
  complete := by intro σ; cases σ <;> simp

@[simp]
theorem card_vel1D : Fintype.card Vel1D = 3 := by decide

/-- Summation over the three-velocity stencil `Vel1D` expands into the ordered sum over
`.neg`, `.zero`, and `.pos`. -/
theorem sum_vel1D {M : Type*} [AddCommMonoid M] (g : Vel1D → M) :
    (∑ σ : Vel1D, g σ) = g .neg + g .zero + g .pos := by
  change (∑ σ ∈ ({Vel1D.neg, Vel1D.zero, Vel1D.pos} : Finset Vel1D), g σ) =
    g .neg + g .zero + g .pos
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]

/-- Real particle velocity $c_\sigma \in \{-1, 0, 1\}$ associated with each discrete velocity in
`Vel1D`. -/
def vel1DVal : Vel1D → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

theorem vel1DVal_def (σ : Vel1D) :
    vel1DVal σ = match σ with | .neg => -1 | .zero => 0 | .pos => 1 := by rfl

@[simp] theorem vel1DVal_neg : vel1DVal .neg = -1 := by rfl
@[simp] theorem vel1DVal_zero : vel1DVal .zero = 0 := by rfl
@[simp] theorem vel1DVal_pos : vel1DVal .pos = 1 := by rfl

/-- Cubic lattice constraint $c_\sigma^3 = c_\sigma$ on the $\mathrm{D}1\mathrm{Q}3$ velocity
stencil. -/
@[simp]
theorem vel1DVal_pow_three (σ : Vel1D) : vel1DVal σ ^ 3 = vel1DVal σ := by
  cases σ <;> norm_num

/-- Each one-dimensional lattice velocity satisfies $c_\sigma^2 \le 1$. -/
theorem vel1DVal_sq_le_one (σ : Vel1D) : vel1DVal σ ^ 2 ≤ 1 := by
  cases σ <;> norm_num

/-- Each one-dimensional lattice velocity has magnitude $|c_\sigma| \le 1$. -/
theorem abs_vel1DVal_le_one (σ : Vel1D) : |vel1DVal σ| ≤ 1 := by
  cases σ <;> norm_num

/-- The $D$-dimensional tensor-product velocity stencil $\mathrm{D}D\mathrm{Q}3^D$, represented as
coordinate tuples `Fin D → Vel1D`. -/
abbrev VelDD (D : ℕ) : Type := Fin D → Vel1D

/-- The $\mathrm{D}D\mathrm{Q}3^D$ velocity stencil has $3^D$ discrete velocities. -/
theorem card_velDD (D : ℕ) : Fintype.card (VelDD D) = 3 ^ D := by simp

/-- Real $\alpha$-coordinate $c_{i\alpha} \in \{-1, 0, 1\}$ of a discrete velocity
$i \in \mathrm{D}D\mathrm{Q}3^D$. -/
def velCoord {D : ℕ} (i : VelDD D) (α : Fin D) : ℝ := vel1DVal (i α)

theorem velCoord_def {D : ℕ} (i : VelDD D) (α : Fin D) : velCoord i α = vel1DVal (i α) := by rfl

@[simp]
theorem velCoord_apply {D : ℕ} (i : VelDD D) (α : Fin D) : velCoord i α = vel1DVal (i α) := by rfl

/-- Coordinatewise cubic lattice identity $c_{i\alpha}^3 = c_{i\alpha}$ on
$\mathrm{D}D\mathrm{Q}3^D$. -/
theorem velCoord_pow_three {D : ℕ} (i : VelDD D) (α : Fin D) :
    velCoord i α ^ 3 = velCoord i α := by simp

/-! ### 2. Macroscopic hydrodynamic moments -/

/-- Zeroth moment (fluid density) $\rho = \sum_i f_i$ of a discrete population vector on
$\mathrm{D}D\mathrm{Q}3^D$. -/
def macroDensity {D : ℕ} (f : VelDD D → ℝ) : ℝ := ∑ i : VelDD D, f i

theorem macroDensity_def {D : ℕ} (f : VelDD D → ℝ) : macroDensity f = ∑ i : VelDD D, f i := by rfl

@[simp]
theorem macroDensity_zero {D : ℕ} : macroDensity (0 : VelDD D → ℝ) = 0 := by
  simp [macroDensity_def]

@[simp]
theorem macroDensity_add {D : ℕ} (f g : VelDD D → ℝ) :
    macroDensity (f + g) = macroDensity f + macroDensity g := by
  simp [macroDensity_def, Finset.sum_add_distrib]

@[simp]
theorem macroDensity_smul {D : ℕ} (c : ℝ) (f : VelDD D → ℝ) :
    macroDensity (c • f) = c * macroDensity f := by
  simp [macroDensity_def, ← Finset.mul_sum]

/-- First moment ($\alpha$-component of hydrodynamic momentum)
$(\rho \bm{u})_\alpha = \sum_i c_{i\alpha} f_i$ on $\mathrm{D}D\mathrm{Q}3^D$. -/
def macroMomentum {D : ℕ} (f : VelDD D → ℝ) (α : Fin D) : ℝ :=
  ∑ i : VelDD D, velCoord i α * f i

theorem macroMomentum_def {D : ℕ} (f : VelDD D → ℝ) (α : Fin D) :
    macroMomentum f α = ∑ i : VelDD D, velCoord i α * f i := by rfl

@[simp]
theorem macroMomentum_zero {D : ℕ} (α : Fin D) :
    macroMomentum (0 : VelDD D → ℝ) α = 0 := by
  simp [macroMomentum_def]

@[simp]
theorem macroMomentum_add {D : ℕ} (f g : VelDD D → ℝ) (α : Fin D) :
    macroMomentum (f + g) α = macroMomentum f α + macroMomentum g α := by
  simp [macroMomentum_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem macroMomentum_smul {D : ℕ} (c : ℝ) (f : VelDD D → ℝ) (α : Fin D) :
    macroMomentum (c • f) α = c * macroMomentum f α := by
  rw [macroMomentum_def, macroMomentum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [velCoord_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Macroscopic flow velocity $u_\alpha = (\sum_i c_{i\alpha} f_i) / (\sum_i f_i)$ of a discrete
population vector on $\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def macroVelocity {D : ℕ} (f : VelDD D → ℝ) (α : Fin D) : ℝ :=
  macroMomentum f α / macroDensity f

theorem macroVelocity_def {D : ℕ} (f : VelDD D → ℝ) (α : Fin D) :
    macroVelocity f α = macroMomentum f α / macroDensity f := by rfl

/-- For nonvanishing macroscopic density, multiplying density by macroscopic velocity recovers
macroscopic momentum. -/
theorem macroDensity_mul_macroVelocity {D : ℕ} {f : VelDD D → ℝ}
    (hρ : macroDensity f ≠ 0) (α : Fin D) :
    macroDensity f * macroVelocity f α = macroMomentum f α :=
  mul_div_cancel₀ (macroMomentum f α) hρ

/-- Zeroth moment $\rho = \sum_\sigma f_\sigma$ on the one-dimensional stencil `Vel1D`. -/
def macroDensity1D (f : Vel1D → ℝ) : ℝ := ∑ σ : Vel1D, f σ

theorem macroDensity1D_def (f : Vel1D → ℝ) : macroDensity1D f = ∑ σ : Vel1D, f σ := by rfl

/-- Explicit three-term expansion $\rho = f_{-1} + f_0 + f_1$ on `Vel1D`. -/
theorem macroDensity1D_eq (f : Vel1D → ℝ) :
    macroDensity1D f = f .neg + f .zero + f .pos := sum_vel1D f

@[simp]
theorem macroDensity1D_zero : macroDensity1D 0 = 0 := by simp [macroDensity1D_def]

@[simp]
theorem macroDensity1D_add (f g : Vel1D → ℝ) :
    macroDensity1D (f + g) = macroDensity1D f + macroDensity1D g := by
  simp [macroDensity1D_def, Finset.sum_add_distrib]

@[simp]
theorem macroDensity1D_smul (c : ℝ) (f : Vel1D → ℝ) :
    macroDensity1D (c • f) = c * macroDensity1D f := by
  simp [macroDensity1D_def, ← Finset.mul_sum]

/-- First moment $\rho u = \sum_\sigma c_\sigma f_\sigma$ on the one-dimensional stencil `Vel1D`. -/
def macroMomentum1D (f : Vel1D → ℝ) : ℝ := ∑ σ : Vel1D, vel1DVal σ * f σ

theorem macroMomentum1D_def (f : Vel1D → ℝ) :
    macroMomentum1D f = ∑ σ : Vel1D, vel1DVal σ * f σ := by rfl

/-- Explicit expansion $\rho u = -f_{-1} + f_1$ of the one-dimensional momentum on `Vel1D`. -/
theorem macroMomentum1D_eq (f : Vel1D → ℝ) :
    macroMomentum1D f = -f .neg + f .pos := by
  rw [macroMomentum1D_def, sum_vel1D]
  simp

@[simp]
theorem macroMomentum1D_zero : macroMomentum1D 0 = 0 := by simp [macroMomentum1D_def]

@[simp]
theorem macroMomentum1D_add (f g : Vel1D → ℝ) :
    macroMomentum1D (f + g) = macroMomentum1D f + macroMomentum1D g := by
  simp [macroMomentum1D_def, mul_add, Finset.sum_add_distrib]

@[simp]
theorem macroMomentum1D_smul (c : ℝ) (f : Vel1D → ℝ) :
    macroMomentum1D (c • f) = c * macroMomentum1D f := by
  rw [macroMomentum1D_eq, macroMomentum1D_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Macroscopic flow velocity $u = (\sum_\sigma c_\sigma f_\sigma) / (\sum_\sigma f_\sigma)$ on
`Vel1D`. -/
noncomputable def macroVelocity1D (f : Vel1D → ℝ) : ℝ :=
  macroMomentum1D f / macroDensity1D f

theorem macroVelocity1D_def (f : Vel1D → ℝ) :
    macroVelocity1D f = macroMomentum1D f / macroDensity1D f := by rfl

/-- For nonvanishing one-dimensional density, multiplying density by flow velocity recovers
momentum. -/
theorem macroDensity1D_mul_macroVelocity1D {f : Vel1D → ℝ} (hρ : macroDensity1D f ≠ 0) :
    macroDensity1D f * macroVelocity1D f = macroMomentum1D f :=
  mul_div_cancel₀ (macroMomentum1D f) hρ

/-! ### 3. Equilibrium triplet $\Psi_\sigma$, factorized $f_i^{\mathrm{eq}}$, and exact moments -/

/-- One-dimensional equilibrium weight triplet $\Psi_\sigma(u, \mathcal{P})$ parameterized by flow
velocity $u$ and reduced second moment $\mathcal{P}$. -/
noncomputable def psiTriplet (σ : Vel1D) (u P : ℝ) : ℝ :=
  match σ with
  | .neg => (1 / 2) * (-u + P)
  | .zero => 1 - P
  | .pos => (1 / 2) * (u + P)

theorem psiTriplet_def (σ : Vel1D) (u P : ℝ) :
    psiTriplet σ u P =
      match σ with
      | .neg => (1 / 2) * (-u + P)
      | .zero => 1 - P
      | .pos => (1 / 2) * (u + P) := by rfl

@[simp] theorem psiTriplet_neg (u P : ℝ) : psiTriplet .neg u P = (1 / 2) * (-u + P) := by rfl
@[simp] theorem psiTriplet_zero (u P : ℝ) : psiTriplet .zero u P = 1 - P := by rfl
@[simp] theorem psiTriplet_pos (u P : ℝ) : psiTriplet .pos u P = (1 / 2) * (u + P) := by rfl

/-- Zeroth moment normalization $\sum_\sigma \Psi_\sigma(u, \mathcal{P}) = 1$. -/
@[simp]
theorem sum_psiTriplet (u P : ℝ) : (∑ σ : Vel1D, psiTriplet σ u P) = 1 := by
  rw [sum_vel1D]; simp only [psiTriplet_neg, psiTriplet_zero, psiTriplet_pos]; ring

/-- First moment identity $\sum_\sigma c_\sigma \Psi_\sigma(u, \mathcal{P}) = u$. -/
@[simp]
theorem sum_vel1DVal_mul_psiTriplet (u P : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ * psiTriplet σ u P) = u := by
  rw [sum_vel1D]; simp only [vel1DVal_neg, vel1DVal_zero, vel1DVal_pos, psiTriplet_neg,
    psiTriplet_zero, psiTriplet_pos]; ring

/-- Second moment identity $\sum_\sigma c_\sigma^2 \Psi_\sigma(u, \mathcal{P}) = \mathcal{P}$. -/
@[simp]
theorem sum_vel1DVal_sq_mul_psiTriplet (u P : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ ^ 2 * psiTriplet σ u P) = P := by
  rw [sum_vel1D]; simp only [vel1DVal_neg, vel1DVal_zero, vel1DVal_pos, psiTriplet_neg,
    psiTriplet_zero, psiTriplet_pos]; ring

/-- Third moment identity $\sum_\sigma c_\sigma^3 \Psi_\sigma(u, \mathcal{P}) = u$ induced by the
cubic lattice constraint $c_\sigma^3 = c_\sigma$. -/
theorem sum_vel1DVal_cube_mul_psiTriplet (u P : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ ^ 3 * psiTriplet σ u P) = u := by simp

/-- Nonnegativity characterization of the equilibrium triplet: all three weights
$\Psi_\sigma(u, \mathcal{P})$ are nonnegative if and only if $|u| \le \mathcal{P} \le 1$. -/
theorem psiTriplet_nonneg_iff (u P : ℝ) :
    (∀ σ : Vel1D, 0 ≤ psiTriplet σ u P) ↔ |u| ≤ P ∧ P ≤ 1 := by
  rw [abs_le]
  constructor
  · intro h
    have hneg := h .neg; have hzero := h .zero; have hpos := h .pos
    simp only [psiTriplet_neg, psiTriplet_zero, psiTriplet_pos] at hneg hzero hpos
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hu₁, hu₂⟩, hP⟩ σ
    cases σ <;> simp only [psiTriplet_neg, psiTriplet_zero, psiTriplet_pos] <;> linarith

/-- Strict positivity characterization of the equilibrium triplet: all three weights
$\Psi_\sigma(u, \mathcal{P})$ are strictly positive if and only if $|u| < \mathcal{P} < 1$. -/
theorem psiTriplet_pos_iff (u P : ℝ) :
    (∀ σ : Vel1D, 0 < psiTriplet σ u P) ↔ |u| < P ∧ P < 1 := by
  rw [abs_lt]
  constructor
  · intro h
    have hneg := h .neg; have hzero := h .zero; have hpos := h .pos
    simp only [psiTriplet_neg, psiTriplet_zero, psiTriplet_pos] at hneg hzero hpos
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hu₁, hu₂⟩, hP⟩ σ
    cases σ <;> simp only [psiTriplet_neg, psiTriplet_zero, psiTriplet_pos] <;> linarith

/-- Reduced diagonal equilibrium pressure tensor component
$\mathcal{P}_{\alpha\alpha}^{\mathrm{eq}} = \pi^* + u_\alpha^2$. -/
def eqDiagPressure (piStar uα : ℝ) : ℝ := piStar + uα ^ 2

theorem eqDiagPressure_def (piStar uα : ℝ) : eqDiagPressure piStar uα = piStar + uα ^ 2 := by rfl

@[simp]
theorem eqDiagPressure_zero (piStar : ℝ) : eqDiagPressure piStar 0 = piStar := by
  simp [eqDiagPressure_def]

/-- One-dimensional equilibrium population
$f_\sigma^{\mathrm{eq}}(\rho, u) = \rho \Psi_\sigma(u, \pi^* + u^2)$ on `Vel1D`. -/
noncomputable def equilibriumPop1D (piStar ρ u : ℝ) (σ : Vel1D) : ℝ :=
  ρ * psiTriplet σ u (eqDiagPressure piStar u)

theorem equilibriumPop1D_def (piStar ρ u : ℝ) (σ : Vel1D) :
    equilibriumPop1D piStar ρ u σ = ρ * psiTriplet σ u (eqDiagPressure piStar u) := by rfl

@[simp]
theorem macroDensity1D_equilibriumPop1D (piStar ρ u : ℝ) :
    macroDensity1D (equilibriumPop1D piStar ρ u) = ρ := by
  simp [macroDensity1D_def, equilibriumPop1D_def, ← Finset.mul_sum]

@[simp]
theorem macroMomentum1D_equilibriumPop1D (piStar ρ u : ℝ) :
    macroMomentum1D (equilibriumPop1D piStar ρ u) = ρ * u := by
  rw [macroMomentum1D_def]
  have h :
      (∑ σ : Vel1D, vel1DVal σ * equilibriumPop1D piStar ρ u σ) =
        ρ * ∑ σ : Vel1D, vel1DVal σ * psiTriplet σ u (eqDiagPressure piStar u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [equilibriumPop1D_def]; ring
  rw [h, sum_vel1DVal_mul_psiTriplet]

/-- For nonvanishing density, the macroscopic velocity of `equilibriumPop1D` equals $u$. -/
theorem macroVelocity1D_equilibriumPop1D (piStar : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u : ℝ) :
    macroVelocity1D (equilibriumPop1D piStar ρ u) = u := by
  rw [macroVelocity1D_def, macroMomentum1D_equilibriumPop1D, macroDensity1D_equilibriumPop1D,
    mul_div_cancel_left₀ u hρ]

@[simp]
theorem sum_vel1DVal_mul_equilibriumPop1D (piStar ρ u : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ * equilibriumPop1D piStar ρ u σ) = ρ * u :=
  macroMomentum1D_equilibriumPop1D piStar ρ u

/-- Second moment $\sum_\sigma c_\sigma^2 f_\sigma^{\mathrm{eq}} = \rho u^2 + \rho \pi^*$ of the
one-dimensional equilibrium population. -/
@[simp]
theorem secondMoment1D_equilibriumPop1D (piStar ρ u : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ ^ 2 * equilibriumPop1D piStar ρ u σ) = ρ * u ^ 2 + ρ * piStar := by
  have h :
      (∑ σ : Vel1D, vel1DVal σ ^ 2 * equilibriumPop1D piStar ρ u σ) =
        ρ * ∑ σ : Vel1D, vel1DVal σ ^ 2 * psiTriplet σ u (eqDiagPressure piStar u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [equilibriumPop1D_def]; ring
  rw [h, sum_vel1DVal_sq_mul_psiTriplet, eqDiagPressure_def]; ring

/-- Third moment $\sum_\sigma c_\sigma^3 f_\sigma^{\mathrm{eq}} = \rho u$ of the one-dimensional
equilibrium population on `Vel1D`. -/
theorem thirdMoment1D_equilibriumPop1D (piStar ρ u : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ ^ 3 * equilibriumPop1D piStar ρ u σ) = ρ * u := by simp

/-- Factorized $D$-dimensional equilibrium population
$f_i^{\mathrm{eq}}(\rho, \bm{u}) = \rho \prod_{\alpha=1}^D
\Psi_{i\alpha}(u_\alpha, \pi^* + u_\alpha^2)$ on $\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (i : VelDD D) : ℝ :=
  ρ * ∏ α : Fin D, psiTriplet (i α) (u α) (eqDiagPressure piStar (u α))

theorem equilibriumPop_def {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (i : VelDD D) :
    equilibriumPop piStar ρ u i =
      ρ * ∏ α : Fin D, psiTriplet (i α) (u α) (eqDiagPressure piStar (u α)) := by rfl

/-- Dimensionless lattice speed of sound $\varsigma = 1 / \sqrt{3}$ of the
$\mathrm{D}D\mathrm{Q}3^D$ stencil in lattice units. -/
noncomputable def latticeSoundSpeed : ℝ := 1 / Real.sqrt 3

theorem latticeSoundSpeed_def : latticeSoundSpeed = 1 / Real.sqrt 3 := by rfl

/-- The lattice speed of sound $\varsigma = 1 / \sqrt{3}$ is strictly positive. -/
theorem latticeSoundSpeed_pos : 0 < latticeSoundSpeed := by
  rw [latticeSoundSpeed_def]; positivity

@[simp]
theorem latticeSoundSpeed_sq : latticeSoundSpeed ^ 2 = 1 / 3 := by
  rw [latticeSoundSpeed_def, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Three times the squared lattice speed of sound equals unity: $3 \varsigma^2 = 1$. -/
theorem three_mul_latticeSoundSpeed_sq : 3 * latticeSoundSpeed ^ 2 = 1 := by
  rw [latticeSoundSpeed_sq]; norm_num

/-- Isotropic Maxwell--Boltzmann third-order equilibrium moment tensor
$\Pi_{\alpha\gamma\theta}^{\mathrm{MB}} = \rho u_\alpha u_\gamma u_\theta +
\rho \pi^* (u_\alpha \delta_{\gamma\theta} + u_\gamma \delta_{\alpha\theta} +
u_\theta \delta_{\alpha\gamma})$. -/
def maxwellThirdMoment {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (α γ θ : Fin D) : ℝ :=
  ρ * u α * u γ * u θ +
    ρ * piStar *
      ((if γ = θ then u α else 0) + (if α = θ then u γ else 0) + (if α = γ then u θ else 0))

theorem maxwellThirdMoment_def {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (α γ θ : Fin D) :
    maxwellThirdMoment piStar ρ u α γ θ =
      ρ * u α * u γ * u θ +
        ρ * piStar *
          ((if γ = θ then u α else 0) + (if α = θ then u γ else 0) +
            (if α = γ then u θ else 0)) := by rfl

private theorem sum_prod_mul_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ)
    (w : Fin D → Vel1D → ℝ) :
    (∑ i : VelDD D, (∏ α : Fin D, w α (i α)) * equilibriumPop piStar ρ u i) =
      ρ * ∏ α : Fin D,
        ∑ σ : Vel1D, w α σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α)) := by
  have hterm :
      ∀ i : VelDD D,
        (∏ α : Fin D, w α (i α)) * equilibriumPop piStar ρ u i =
          ρ * ∏ α : Fin D, w α (i α) * psiTriplet (i α) (u α) (eqDiagPressure piStar (u α)) := by
    intro i; rw [equilibriumPop_def, Finset.prod_mul_distrib]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun α σ ↦ w α σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α)))]

private theorem prod_eq_of_single {D : ℕ} (α : Fin D) (g : Fin D → ℝ)
    (h1 : ∀ β : Fin D, β ≠ α → g β = 1) :
    (∏ β : Fin D, g β) = g α :=
  Fintype.prod_eq_single α h1

private theorem prod_eq_of_pair {D : ℕ} {α γ : Fin D} (hαγ : α ≠ γ) (g : Fin D → ℝ)
    (h1 : ∀ β : Fin D, β ≠ α → β ≠ γ → g β = 1) :
    (∏ β : Fin D, g β) = g α * g γ := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ α)]
  have hγ : γ ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαγ.symm, Finset.mem_univ γ⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase α) g hγ]
  have hrest : (∏ β ∈ (Finset.univ.erase α).erase γ, g β) = 1 := by
    refine Finset.prod_eq_one fun β hβ ↦ ?_
    rcases Finset.mem_erase.mp hβ with ⟨hβγ, hβ'⟩
    rcases Finset.mem_erase.mp hβ' with ⟨hβα, -⟩
    exact h1 β hβα hβγ
  rw [hrest, mul_one]

private theorem prod_eq_of_triple {D : ℕ} {α γ θ : Fin D}
    (hαγ : α ≠ γ) (hαθ : α ≠ θ) (hγθ : γ ≠ θ) (g : Fin D → ℝ)
    (h1 : ∀ β : Fin D, β ≠ α → β ≠ γ → β ≠ θ → g β = 1) :
    (∏ β : Fin D, g β) = g α * g γ * g θ := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ α)]
  have hγ : γ ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαγ.symm, Finset.mem_univ γ⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase α) g hγ]
  have hθ : θ ∈ (Finset.univ.erase α).erase γ :=
    Finset.mem_erase.mpr ⟨hγθ.symm, Finset.mem_erase.mpr ⟨hαθ.symm, Finset.mem_univ θ⟩⟩
  rw [← Finset.mul_prod_erase ((Finset.univ.erase α).erase γ) g hθ]
  have hrest : (∏ β ∈ ((Finset.univ.erase α).erase γ).erase θ, g β) = 1 := by
    refine Finset.prod_eq_one fun β hβ ↦ ?_
    rcases Finset.mem_erase.mp hβ with ⟨hβθ, hβ₁⟩
    rcases Finset.mem_erase.mp hβ₁ with ⟨hβγ, hβ₂⟩
    rcases Finset.mem_erase.mp hβ₂ with ⟨hβα, -⟩
    exact h1 β hβα hβγ hβθ
  rw [hrest, mul_one, mul_assoc]

private theorem sum_single_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ)
    (α : Fin D) (h : Vel1D → ℝ) :
    (∑ i : VelDD D, h (i α) * equilibriumPop piStar ρ u i) =
      ρ * ∑ σ : Vel1D, h σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α)) := by
  let w : Fin D → Vel1D → ℝ := fun β σ ↦ if β = α then h σ else 1
  have hlhs : ∀ i : VelDD D, (∏ β : Fin D, w β (i β)) = h (i α) := by
    intro i
    rw [prod_eq_of_single α (fun β ↦ w β (i β)) (fun β hβ ↦ by simp [w, hβ])]
    simp [w]
  have hrhs :
      (∏ β : Fin D, ∑ σ : Vel1D, w β σ * psiTriplet σ (u β) (eqDiagPressure piStar (u β))) =
        ∑ σ : Vel1D, h σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α)) := by
    rw [prod_eq_of_single α _ (fun β hβ ↦ by simp [w, hβ])]
    simp [w]
  simpa [hlhs, hrhs] using sum_prod_mul_equilibriumPop piStar ρ u w

private theorem sum_pair_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ)
    {α γ : Fin D} (hαγ : α ≠ γ) (h₁ h₂ : Vel1D → ℝ) :
    (∑ i : VelDD D, h₁ (i α) * h₂ (i γ) * equilibriumPop piStar ρ u i) =
      ρ *
        ((∑ σ : Vel1D, h₁ σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α))) *
          (∑ σ : Vel1D, h₂ σ * psiTriplet σ (u γ) (eqDiagPressure piStar (u γ)))) := by
  let w : Fin D → Vel1D → ℝ := fun β σ ↦ if β = α then h₁ σ else if β = γ then h₂ σ else 1
  have hlhs : ∀ i : VelDD D, (∏ β : Fin D, w β (i β)) = h₁ (i α) * h₂ (i γ) := by
    intro i
    rw [prod_eq_of_pair hαγ (fun β ↦ w β (i β)) (fun β hβα hβγ ↦ by simp [w, hβα, hβγ])]
    simp [w, hαγ.symm]
  have hrhs :
      (∏ β : Fin D, ∑ σ : Vel1D, w β σ * psiTriplet σ (u β) (eqDiagPressure piStar (u β))) =
        (∑ σ : Vel1D, h₁ σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α))) *
          (∑ σ : Vel1D, h₂ σ * psiTriplet σ (u γ) (eqDiagPressure piStar (u γ))) := by
    rw [prod_eq_of_pair hαγ _ (fun β hβα hβγ ↦ by simp [w, hβα, hβγ])]
    simp [w, hαγ.symm]
  simpa [hlhs, hrhs] using sum_prod_mul_equilibriumPop piStar ρ u w

private theorem sum_triple_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ)
    {α γ θ : Fin D} (hαγ : α ≠ γ) (hαθ : α ≠ θ) (hγθ : γ ≠ θ) (h₁ h₂ h₃ : Vel1D → ℝ) :
    (∑ i : VelDD D, h₁ (i α) * h₂ (i γ) * h₃ (i θ) * equilibriumPop piStar ρ u i) =
      ρ *
        ((∑ σ : Vel1D, h₁ σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α))) *
          (∑ σ : Vel1D, h₂ σ * psiTriplet σ (u γ) (eqDiagPressure piStar (u γ))) *
          (∑ σ : Vel1D, h₃ σ * psiTriplet σ (u θ) (eqDiagPressure piStar (u θ)))) := by
  let w : Fin D → Vel1D → ℝ :=
    fun β σ ↦ if β = α then h₁ σ else if β = γ then h₂ σ else if β = θ then h₃ σ else 1
  have hlhs : ∀ i : VelDD D, (∏ β : Fin D, w β (i β)) = h₁ (i α) * h₂ (i γ) * h₃ (i θ) := by
    intro i
    rw [prod_eq_of_triple hαγ hαθ hγθ (fun β ↦ w β (i β))
      (fun β hβα hβγ hβθ ↦ by simp [w, hβα, hβγ, hβθ])]
    simp [w, hαγ.symm, hαθ.symm, hγθ.symm]
  have hrhs :
      (∏ β : Fin D, ∑ σ : Vel1D, w β σ * psiTriplet σ (u β) (eqDiagPressure piStar (u β))) =
        (∑ σ : Vel1D, h₁ σ * psiTriplet σ (u α) (eqDiagPressure piStar (u α))) *
          (∑ σ : Vel1D, h₂ σ * psiTriplet σ (u γ) (eqDiagPressure piStar (u γ))) *
          (∑ σ : Vel1D, h₃ σ * psiTriplet σ (u θ) (eqDiagPressure piStar (u θ))) := by
    rw [prod_eq_of_triple hαγ hαθ hγθ _ (fun β hβα hβγ hβθ ↦ by simp [w, hβα, hβγ, hβθ])]
    simp [w, hαγ.symm, hαθ.symm, hγθ.symm]
  simpa [hlhs, hrhs] using sum_prod_mul_equilibriumPop piStar ρ u w

/-- Zeroth moment identity $\sum_i f_i^{\mathrm{eq}}(\rho, \bm{u}) = \rho$ in arbitrary spatial
dimension $D$. -/
@[simp]
theorem macroDensity_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) :
    macroDensity (equilibriumPop piStar ρ u) = ρ := by
  simpa [macroDensity_def] using sum_prod_mul_equilibriumPop piStar ρ u (fun _ _ ↦ (1 : ℝ))

/-- First moment identity $\sum_i c_{i\alpha} f_i^{\mathrm{eq}}(\rho, \bm{u}) = \rho u_\alpha$ in
arbitrary spatial dimension $D$. -/
@[simp]
theorem macroMomentum_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (α : Fin D) :
    macroMomentum (equilibriumPop piStar ρ u) α = ρ * u α := by
  rw [macroMomentum_def]
  simpa using sum_single_equilibriumPop piStar ρ u α vel1DVal

/-- For nonvanishing density $\rho \neq 0$, the macroscopic velocity of the factorized equilibrium
equals the prescribed velocity vector $\bm{u}$. -/
theorem macroVelocity_equilibriumPop {D : ℕ} (piStar : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u : Fin D → ℝ) :
    macroVelocity (equilibriumPop piStar ρ u) = u := by
  ext α
  rw [macroVelocity_def, macroMomentum_equilibriumPop, macroDensity_equilibriumPop,
    mul_div_cancel_left₀ (u α) hρ]

/-- Exact second-order equilibrium moment tensor
$\sum_i c_{i\alpha} c_{i\gamma} f_i^{\mathrm{eq}}(\rho, \bm{u}) =
\rho u_\alpha u_\gamma + \rho \pi^* \delta_{\alpha\gamma}$ in arbitrary dimension $D$. -/
theorem secondMoment_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (α γ : Fin D) :
    (∑ i : VelDD D, velCoord i α * velCoord i γ * equilibriumPop piStar ρ u i) =
      ρ * u α * u γ + if α = γ then ρ * piStar else 0 := by
  by_cases hαγ : α = γ
  · subst hαγ
    have hsq :
        (∑ i : VelDD D, velCoord i α * velCoord i α * equilibriumPop piStar ρ u i) =
          ∑ i : VelDD D, vel1DVal (i α) ^ 2 * equilibriumPop piStar ρ u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [velCoord_apply]; ring
    rw [hsq, sum_single_equilibriumPop piStar ρ u α (fun σ ↦ vel1DVal σ ^ 2),
      sum_vel1DVal_sq_mul_psiTriplet, eqDiagPressure_def]
    simp only [↓reduceIte]; ring
  · have hpair := sum_pair_equilibriumPop piStar ρ u hαγ vel1DVal vel1DVal
    simp only [sum_vel1DVal_mul_psiTriplet] at hpair
    simp only [velCoord_apply, hαγ, ↓reduceIte]
    rw [hpair]; ring

/-- Exact third-order equilibrium moment tensor on $\mathrm{D}D\mathrm{Q}3^D$, exhibiting the
diagonal lattice anomaly $-\rho (u_\alpha^3 + 3(\pi^* - \varsigma^2) u_\alpha)
\delta_{\alpha\gamma\theta}$ relative to the isotropic Maxwell--Boltzmann third moment. -/
theorem thirdMoment_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ) (α γ θ : Fin D) :
    (∑ i : VelDD D, velCoord i α * velCoord i γ * velCoord i θ * equilibriumPop piStar ρ u i) =
      maxwellThirdMoment piStar ρ u α γ θ -
        if α = γ ∧ γ = θ then
          ρ * (u α ^ 3 + 3 * (piStar - latticeSoundSpeed ^ 2) * u α)
        else 0 := by
  by_cases hαγ : α = γ
  · subst hαγ
    by_cases hαθ : α = θ
    · subst hαθ
      have hcube :
          (∑ i : VelDD D,
              velCoord i α * velCoord i α * velCoord i α * equilibriumPop piStar ρ u i) =
            ∑ i : VelDD D, vel1DVal (i α) ^ 3 * equilibriumPop piStar ρ u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [velCoord_apply]; ring
      rw [hcube, sum_single_equilibriumPop piStar ρ u α (fun σ ↦ vel1DVal σ ^ 3),
        sum_vel1DVal_cube_mul_psiTriplet, maxwellThirdMoment_def, latticeSoundSpeed_sq]
      simp only [and_self, ↓reduceIte]; ring
    · have hsq :
          (∑ i : VelDD D,
              velCoord i α * velCoord i α * velCoord i θ * equilibriumPop piStar ρ u i) =
            ∑ i : VelDD D, vel1DVal (i α) ^ 2 * vel1DVal (i θ) * equilibriumPop piStar ρ u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [velCoord_apply]; ring
      rw [hsq, sum_pair_equilibriumPop piStar ρ u hαθ (fun σ ↦ vel1DVal σ ^ 2) vel1DVal,
        sum_vel1DVal_sq_mul_psiTriplet, sum_vel1DVal_mul_psiTriplet, eqDiagPressure_def,
        maxwellThirdMoment_def]
      simp only [hαθ, and_false, ↓reduceIte]; ring
  · by_cases hαθ : α = θ
    · subst hαθ
      have hsq :
          (∑ i : VelDD D,
              velCoord i α * velCoord i γ * velCoord i α * equilibriumPop piStar ρ u i) =
            ∑ i : VelDD D, vel1DVal (i α) ^ 2 * vel1DVal (i γ) * equilibriumPop piStar ρ u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [velCoord_apply]; ring
      rw [hsq, sum_pair_equilibriumPop piStar ρ u hαγ (fun σ ↦ vel1DVal σ ^ 2) vel1DVal,
        sum_vel1DVal_sq_mul_psiTriplet, sum_vel1DVal_mul_psiTriplet, eqDiagPressure_def,
        maxwellThirdMoment_def]
      simp only [hαγ, Ne.symm hαγ, false_and, ↓reduceIte]; ring
    · by_cases hγθ : γ = θ
      · subst hγθ
        have hsq :
            (∑ i : VelDD D,
                velCoord i α * velCoord i γ * velCoord i γ * equilibriumPop piStar ρ u i) =
              ∑ i : VelDD D,
                vel1DVal (i α) * vel1DVal (i γ) ^ 2 * equilibriumPop piStar ρ u i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [velCoord_apply]; ring
        rw [hsq, sum_pair_equilibriumPop piStar ρ u hαγ vel1DVal (fun σ ↦ vel1DVal σ ^ 2),
          sum_vel1DVal_mul_psiTriplet, sum_vel1DVal_sq_mul_psiTriplet, eqDiagPressure_def,
          maxwellThirdMoment_def]
        simp only [hαγ, false_and, ↓reduceIte]; ring
      · simp only [velCoord_apply]
        rw [sum_triple_equilibriumPop piStar ρ u hαγ hαθ hγθ vel1DVal vel1DVal vel1DVal,
          sum_vel1DVal_mul_psiTriplet, sum_vel1DVal_mul_psiTriplet, sum_vel1DVal_mul_psiTriplet,
          maxwellThirdMoment_def]
        simp only [hαγ, hαθ, hγθ, false_and, ↓reduceIte]; ring

/-- Marginal projection of the $D$-dimensional equilibrium population along coordinate $\alpha$
onto slice $i_\alpha = \sigma$ recovers the one-dimensional equilibrium `equilibriumPop1D`. -/
theorem sum_fiber_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ)
    (α : Fin D) (σ : Vel1D) :
    (∑ i ∈ Finset.univ.filter (fun i : VelDD D ↦ i α = σ), equilibriumPop piStar ρ u i) =
      equilibriumPop1D piStar ρ (u α) σ := by
  rw [Finset.sum_filter]
  have hrew :
      (∑ i : VelDD D, if i α = σ then equilibriumPop piStar ρ u i else 0) =
        ∑ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) * equilibriumPop piStar ρ u i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hrew, sum_single_equilibriumPop piStar ρ u α (fun τ ↦ if τ = σ then (1 : ℝ) else 0),
    equilibriumPop1D_def]
  simp

/-- Transverse velocity marginal projection of the $D$-dimensional equilibrium population over the
coordinate fiber $i_\alpha = \sigma$ for $\alpha \neq \gamma$ equals
$u_\gamma f_\sigma^{\mathrm{eq}, 1\mathrm{D}}(\rho, u_\alpha)$. -/
theorem sum_fiber_transverse_vel_equilibriumPop {D : ℕ} (piStar ρ : ℝ) (u : Fin D → ℝ)
    {α γ : Fin D} (hαγ : α ≠ γ) (σ : Vel1D) :
    (∑ i ∈ Finset.univ.filter (fun i : VelDD D ↦ i α = σ),
        velCoord i γ * equilibriumPop piStar ρ u i) =
      u γ * equilibriumPop1D piStar ρ (u α) σ := by
  rw [Finset.sum_filter]
  have hrew :
      (∑ i : VelDD D, if i α = σ then velCoord i γ * equilibriumPop piStar ρ u i else 0) =
        ∑ i : VelDD D,
          (if i α = σ then (1 : ℝ) else 0) * vel1DVal (i γ) * equilibriumPop piStar ρ u i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [velCoord_apply]; split_ifs <;> ring
  rw [hrew, sum_pair_equilibriumPop piStar ρ u hαγ (fun τ ↦ if τ = σ then (1 : ℝ) else 0) vel1DVal,
    sum_vel1DVal_mul_psiTriplet, equilibriumPop1D_def]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-! ### 4. LBGK collision operator, spacetime evolution, and kinematic viscosity -/

/-- Post-collision LBGK population vector
$f_i^* = f_i + 2\beta (f_i^{\mathrm{eq}}(\rho(f), \bm{u}(f)) - f_i)$ for equation of state
$\pi^*(\rho)$ and relaxation parameter $\beta$. -/
noncomputable def lbgkCollision {D : ℕ} (β : ℝ) (piStar : ℝ → ℝ)
    (f : VelDD D → ℝ) : VelDD D → ℝ :=
  fun i ↦
    f i +
      2 * β *
        (equilibriumPop (piStar (macroDensity f)) (macroDensity f) (macroVelocity f) i - f i)

theorem lbgkCollision_def {D : ℕ} (β : ℝ) (piStar : ℝ → ℝ) (f : VelDD D → ℝ) :
    lbgkCollision β piStar f =
      fun i ↦
        f i +
          2 * β *
            (equilibriumPop (piStar (macroDensity f)) (macroDensity f) (macroVelocity f) i - f i) :=
  by rfl

@[simp]
theorem lbgkCollision_apply {D : ℕ} (β : ℝ) (piStar : ℝ → ℝ) (f : VelDD D → ℝ) (i : VelDD D) :
    lbgkCollision β piStar f i =
      f i +
        2 * β *
          (equilibriumPop (piStar (macroDensity f)) (macroDensity f) (macroVelocity f) i - f i) :=
  by rfl

/-- The LBGK collision operator conserves macroscopic density for every population vector $f$. -/
theorem macroDensity_lbgkCollision {D : ℕ} (β : ℝ) (piStar : ℝ → ℝ) (f : VelDD D → ℝ) :
    macroDensity (lbgkCollision β piStar f) = macroDensity f := by
  have hsum :
      macroDensity (lbgkCollision β piStar f) =
        macroDensity f +
          2 * β *
            (macroDensity
                (equilibriumPop (piStar (macroDensity f)) (macroDensity f) (macroVelocity f)) -
              macroDensity f) := by
    simp only [macroDensity_def, lbgkCollision_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rw [hsum, macroDensity_equilibriumPop]; ring

/-- The LBGK collision operator conserves every component of macroscopic momentum whenever
$\rho(f) \neq 0$. -/
theorem macroMomentum_lbgkCollision {D : ℕ} (β : ℝ) (piStar : ℝ → ℝ) {f : VelDD D → ℝ}
    (hρ : macroDensity f ≠ 0) (α : Fin D) :
    macroMomentum (lbgkCollision β piStar f) α = macroMomentum f α := by
  have hsum :
      macroMomentum (lbgkCollision β piStar f) α =
        macroMomentum f α +
          2 * β *
            (macroMomentum
                (equilibriumPop (piStar (macroDensity f)) (macroDensity f) (macroVelocity f)) α -
              macroMomentum f α) := by
    rw [macroMomentum_def, macroMomentum_def, macroMomentum_def]
    have hpt :
        ∀ i : VelDD D,
          velCoord i α * lbgkCollision β piStar f i =
            velCoord i α * f i +
              2 * β *
                (velCoord i α *
                    equilibriumPop (piStar (macroDensity f)) (macroDensity f) (macroVelocity f) i -
                  velCoord i α * f i) := by
      intro i; rw [lbgkCollision_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum, macroMomentum_equilibriumPop, macroDensity_mul_macroVelocity hρ]; ring

/-- Predicate stating that a spacetime population field $f(\bm{r}, t)_i$ satisfies the discrete
LBGK evolution equation with lattice spacing $\delta r$, time step $\delta t$, relaxation parameter
$\beta$, and equation of state $\pi^*(\rho)$. -/
def SatisfiesLBGK {D : ℕ} (β δr δt : ℝ) (piStar : ℝ → ℝ)
    (f : (Fin D → ℝ) → ℝ → VelDD D → ℝ) : Prop :=
  ∀ (r : Fin D → ℝ) (t : ℝ) (i : VelDD D),
    f (fun α ↦ r α + velCoord i α * δr) (t + δt) i - f r t i =
      2 * β *
        (equilibriumPop (piStar (macroDensity (f r t))) (macroDensity (f r t))
            (macroVelocity (f r t)) i -
          f r t i)

theorem satisfiesLBGK_def {D : ℕ} (β δr δt : ℝ) (piStar : ℝ → ℝ)
    (f : (Fin D → ℝ) → ℝ → VelDD D → ℝ) :
    SatisfiesLBGK β δr δt piStar f =
      ∀ (r : Fin D → ℝ) (t : ℝ) (i : VelDD D),
        f (fun α ↦ r α + velCoord i α * δr) (t + δt) i - f r t i =
          2 * β *
            (equilibriumPop (piStar (macroDensity (f r t))) (macroDensity (f r t))
                (macroVelocity (f r t)) i -
              f r t i) := by rfl

theorem satisfiesLBGK_iff {D : ℕ} (β δr δt : ℝ) (piStar : ℝ → ℝ)
    (f : (Fin D → ℝ) → ℝ → VelDD D → ℝ) :
    SatisfiesLBGK β δr δt piStar f ↔
      ∀ (r : Fin D → ℝ) (t : ℝ) (i : VelDD D),
        f (fun α ↦ r α + velCoord i α * δr) (t + δt) i - f r t i =
          2 * β *
            (equilibriumPop (piStar (macroDensity (f r t))) (macroDensity (f r t))
                (macroVelocity (f r t)) i -
              f r t i) := Iff.rfl

/-- Every spatially and temporally uniform equilibrium state with nonvanishing density $\rho \neq 0$
is an exact stationary solution of the discrete LBGK evolution equation. -/
theorem satisfiesLBGK_const_equilibriumPop {D : ℕ} (β δr δt : ℝ) (piStar : ℝ → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (u : Fin D → ℝ) :
    SatisfiesLBGK β δr δt piStar (fun _ _ ↦ equilibriumPop (piStar ρ) ρ u) := by
  intro r t i
  rw [macroDensity_equilibriumPop, macroVelocity_equilibriumPop (piStar ρ) hρ u]; ring

/-- Kinematic shear viscosity $\nu = \pi^* \delta t \left(\frac{1}{2\beta} - \frac{1}{2}\right)$
associated with reduced pressure $\pi^*$, time step $\delta t$, and relaxation parameter $\beta$. -/
noncomputable def kinematicViscosity (piStar δt β : ℝ) : ℝ :=
  piStar * δt * (1 / (2 * β) - 1 / 2)

theorem kinematicViscosity_def (piStar δt β : ℝ) :
    kinematicViscosity piStar δt β = piStar * δt * (1 / (2 * β) - 1 / 2) := by rfl

/-- For $\beta \neq 0$, the kinematic viscosity equals $\pi^* \delta t \frac{1 - \beta}{2\beta}$. -/
theorem kinematicViscosity_eq_div (piStar δt : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    kinematicViscosity piStar δt β = piStar * δt * ((1 - β) / (2 * β)) := by
  rw [kinematicViscosity_def]; field_simp

/-- In the dissipative relaxation regime $0 < \beta < 1$ with $\delta t > 0$, the kinematic
viscosity is nonnegative if and only if $\pi^* \ge 0$. -/
theorem kinematicViscosity_nonneg_iff {piStar δt β : ℝ}
    (hδt : 0 < δt) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 ≤ kinematicViscosity piStar δt β ↔ 0 ≤ piStar := by
  rw [kinematicViscosity_eq_div piStar δt hβ₀.ne', mul_assoc]
  have hfac : 0 < δt * ((1 - β) / (2 * β)) := by
    have h1 : 0 < 1 - β := sub_pos.mpr hβ₁
    positivity
  exact mul_nonneg_iff_of_pos_right hfac

/-- In the dissipative relaxation regime $0 < \beta < 1$ with $\delta t > 0$, the kinematic
viscosity is strictly positive if and only if $\pi^* > 0$. -/
theorem kinematicViscosity_pos_iff {piStar δt β : ℝ}
    (hδt : 0 < δt) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    0 < kinematicViscosity piStar δt β ↔ 0 < piStar := by
  rw [kinematicViscosity_eq_div piStar δt hβ₀.ne', mul_assoc]
  have hfac : 0 < δt * ((1 - β) / (2 * β)) := by
    have h1 : 0 < 1 - β := sub_pos.mpr hβ₁
    positivity
  exact mul_pos_iff_of_pos_right hfac

@[simp]
theorem kinematicViscosity_one_beta (piStar δt : ℝ) :
    kinematicViscosity piStar δt 1 = 0 := by
  rw [kinematicViscosity_def]; norm_num

/-! ### 5. Thermodynamic pressure, speed of sound, and concrete equations of state -/

/-- Thermodynamic pressure $P(\rho) = \rho \pi^*(\rho)$ induced by the reduced pressure function
$\pi^*(\rho)$. -/
def thermoPressure (piStar : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * piStar ρ

theorem thermoPressure_def (piStar : ℝ → ℝ) (ρ : ℝ) :
    thermoPressure piStar ρ = ρ * piStar ρ := by rfl

@[simp]
theorem thermoPressure_apply (piStar : ℝ → ℝ) (ρ : ℝ) :
    thermoPressure piStar ρ = ρ * piStar ρ := by rfl

/-- Product-rule derivative
$\partial_\rho (\rho \pi^*(\rho)) = \pi^*(\rho) + \rho \pi^{*\prime}(\rho)$ for a reduced pressure
function differentiable at $\rho$. -/
theorem hasDerivAt_thermoPressure {piStar : ℝ → ℝ} {ρ d : ℝ} (h : HasDerivAt piStar d ρ) :
    HasDerivAt (thermoPressure piStar) (piStar ρ + ρ * d) ρ := by
  have hfn : thermoPressure piStar = (fun x : ℝ ↦ x) * piStar := by
    ext x; simp
  rw [hfn]
  exact ((hasDerivAt_id' ρ).mul h).congr_deriv (by ring)

/-- Explicit formula
$\partial_\rho (\rho \pi^*(\rho)) = \pi^*(\rho) + \rho \partial_\rho \pi^*(\rho)$ when $\pi^*$ is
differentiable at $\rho$. -/
theorem deriv_thermoPressure {piStar : ℝ → ℝ} {ρ : ℝ} (h : DifferentiableAt ℝ piStar ρ) :
    deriv (thermoPressure piStar) ρ = piStar ρ + ρ * deriv piStar ρ :=
  (hasDerivAt_thermoPressure h.hasDerivAt).deriv

/-- Predicate stating that an equation of state $\pi^*(\rho)$ is non-ideal at density $\rho$, i.e.,
$\partial_\rho \pi^*(\rho) \neq 0$. -/
def IsNonIdealAt (piStar : ℝ → ℝ) (ρ : ℝ) : Prop := deriv piStar ρ ≠ 0

theorem isNonIdealAt_def (piStar : ℝ → ℝ) (ρ : ℝ) :
    IsNonIdealAt piStar ρ = (deriv piStar ρ ≠ 0) := by rfl

@[simp]
theorem isNonIdealAt_iff (piStar : ℝ → ℝ) (ρ : ℝ) :
    IsNonIdealAt piStar ρ ↔ deriv piStar ρ ≠ 0 := Iff.rfl

/-- Hyperbolicity condition requiring differentiability of $P(\rho) = \rho \pi^*(\rho)$ at density
$\rho$ together with $\partial_\rho (\rho \pi^*(\rho)) \ge 0$, ensuring real acoustic propagation
speeds while excluding non-differentiable poles. -/
def IsHyperbolicEOSAt (piStar : ℝ → ℝ) (ρ : ℝ) : Prop :=
  DifferentiableAt ℝ (thermoPressure piStar) ρ ∧ 0 ≤ deriv (thermoPressure piStar) ρ

theorem isHyperbolicEOSAt_def (piStar : ℝ → ℝ) (ρ : ℝ) :
    IsHyperbolicEOSAt piStar ρ =
      (DifferentiableAt ℝ (thermoPressure piStar) ρ ∧ 0 ≤ deriv (thermoPressure piStar) ρ) := by rfl

theorem isHyperbolicEOSAt_iff (piStar : ℝ → ℝ) (ρ : ℝ) :
    IsHyperbolicEOSAt piStar ρ ↔
      DifferentiableAt ℝ (thermoPressure piStar) ρ ∧ 0 ≤ deriv (thermoPressure piStar) ρ := Iff.rfl

/-- Thermodynamic speed of sound $\varsigma_\rho = \sqrt{\partial_\rho (\rho \pi^*(\rho))}$ using
the nonnegative square root convention. -/
noncomputable def eosSoundSpeed (piStar : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.sqrt (deriv (thermoPressure piStar) ρ)

theorem eosSoundSpeed_def (piStar : ℝ → ℝ) (ρ : ℝ) :
    eosSoundSpeed piStar ρ = Real.sqrt (deriv (thermoPressure piStar) ρ) := by rfl

/-- The thermodynamic speed of sound $\varsigma_\rho$ is nonnegative. -/
theorem eosSoundSpeed_nonneg (piStar : ℝ → ℝ) (ρ : ℝ) :
    0 ≤ eosSoundSpeed piStar ρ := Real.sqrt_nonneg _

/-- Under the hyperbolicity condition $\partial_\rho (\rho \pi^*) \ge 0$, the squared speed of
sound equals $\partial_\rho (\rho \pi^*(\rho))$. -/
theorem eosSoundSpeed_sq {piStar : ℝ → ℝ} {ρ : ℝ} (h : IsHyperbolicEOSAt piStar ρ) :
    eosSoundSpeed piStar ρ ^ 2 = deriv (thermoPressure piStar) ρ := Real.sq_sqrt h.2

/-! #### Shallow water equation of state -/

/-- Shallow water reduced pressure $\pi^*(\rho) = \frac{g}{2} \rho$ for gravitational acceleration
$g$ and water column height $\rho$. -/
noncomputable def shallowWaterPiStar (g ρ : ℝ) : ℝ := (g / 2) * ρ

theorem shallowWaterPiStar_def (g ρ : ℝ) : shallowWaterPiStar g ρ = (g / 2) * ρ := by rfl

/-- The shallow water reduced pressure $\pi^*(\rho) = \frac{g}{2}\rho$ has derivative $g / 2$
everywhere. -/
theorem hasDerivAt_shallowWaterPiStar (g ρ : ℝ) :
    HasDerivAt (shallowWaterPiStar g) (g / 2) ρ := by
  have hfn : shallowWaterPiStar g = fun x : ℝ ↦ (g / 2) * x := rfl
  rw [hfn]
  exact ((hasDerivAt_id' ρ).const_mul (g / 2)).congr_deriv (mul_one (g / 2))

/-- Density derivative $\partial_\rho \pi^*(\rho) = g / 2$ of the shallow water reduced pressure. -/
theorem deriv_shallowWaterPiStar (g ρ : ℝ) :
    deriv (shallowWaterPiStar g) ρ = g / 2 :=
  (hasDerivAt_shallowWaterPiStar g ρ).deriv

/-- The shallow water thermodynamic pressure $P(\rho) = \frac{g}{2} \rho^2$ has derivative $g \rho$
at every $\rho$. -/
theorem hasDerivAt_thermoPressure_shallowWater (g ρ : ℝ) :
    HasDerivAt (thermoPressure (shallowWaterPiStar g)) (g * ρ) ρ := by
  exact (hasDerivAt_thermoPressure (hasDerivAt_shallowWaterPiStar g ρ)).congr_deriv
    (by rw [shallowWaterPiStar_def]; ring)

/-- Derivative $\partial_\rho (\rho \pi^*(\rho)) = g \rho$ for the shallow water equation of
state. -/
theorem deriv_thermoPressure_shallowWater (g ρ : ℝ) :
    deriv (thermoPressure (shallowWaterPiStar g)) ρ = g * ρ :=
  (hasDerivAt_thermoPressure_shallowWater g ρ).deriv

/-- Shallow water speed of sound $\varsigma_\rho = \sqrt{g \rho}$. -/
theorem eosSoundSpeed_shallowWater (g ρ : ℝ) :
    eosSoundSpeed (shallowWaterPiStar g) ρ = Real.sqrt (g * ρ) := by
  rw [eosSoundSpeed_def, deriv_thermoPressure_shallowWater]

/-- The shallow water equation of state is hyperbolic at $\rho$ whenever $g \rho \ge 0$. -/
theorem isHyperbolicEOSAt_shallowWater {g ρ : ℝ} (h : 0 ≤ g * ρ) :
    IsHyperbolicEOSAt (shallowWaterPiStar g) ρ :=
  ⟨(hasDerivAt_thermoPressure_shallowWater g ρ).differentiableAt,
    by rwa [deriv_thermoPressure_shallowWater]⟩

/-- The shallow water equation of state is non-ideal at every $\rho$ whenever $g \neq 0$. -/
theorem isNonIdealAt_shallowWater {g : ℝ} (hg : g ≠ 0) (ρ : ℝ) :
    IsNonIdealAt (shallowWaterPiStar g) ρ := by
  rw [isNonIdealAt_iff, deriv_shallowWaterPiStar]
  exact div_ne_zero hg two_ne_zero

/-! #### Van der Waals equation of state, critical point, and spinodal non-hyperbolicity -/

/-- Van der Waals reduced pressure $\pi^*(\rho) = \frac{R T}{1 - b\rho} - a\rho$ with gas constant
$R$, temperature $T$, attraction parameter $a$, and excluded-volume parameter $b$. -/
noncomputable def vanDerWaalsPiStar (R T a b ρ : ℝ) : ℝ :=
  R * T / (1 - b * ρ) - a * ρ

theorem vanDerWaalsPiStar_def (R T a b ρ : ℝ) :
    vanDerWaalsPiStar R T a b ρ = R * T / (1 - b * ρ) - a * ρ := by rfl

/-- Derivative of the van der Waals reduced pressure $\pi^*(\rho)$ away from the excluded-volume
pole $1 - b\rho = 0$. -/
theorem hasDerivAt_vanDerWaalsPiStar {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0) :
    HasDerivAt (vanDerWaalsPiStar R T a b) (R * T * b / (1 - b * ρ) ^ 2 - a) ρ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - b * x) (-b) ρ := by
    have hfn : (fun x : ℝ ↦ 1 - b * x) = (fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ b * y := by
      ext x; simp
    rw [hfn]
    exact ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id' ρ).const_mul b)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 - b * x)⁻¹) (-(-b) / (1 - b * ρ) ^ 2) ρ :=
    hlin.inv hbρ
  have hdiv : HasDerivAt (fun x : ℝ ↦ R * T / (1 - b * x))
      (R * T * (-(-b) / (1 - b * ρ) ^ 2)) ρ := by
    have hfn : (fun x : ℝ ↦ R * T / (1 - b * x)) = fun x : ℝ ↦ R * T * (1 - b * x)⁻¹ :=
      funext fun x ↦ div_eq_mul_inv (R * T) (1 - b * x)
    rw [hfn]
    exact hinv.const_mul (R * T)
  have hfn2 :
      vanDerWaalsPiStar R T a b = (fun x : ℝ ↦ R * T / (1 - b * x)) - fun y : ℝ ↦ a * y := by
    ext x; simp [vanDerWaalsPiStar_def]
  rw [hfn2]
  exact (hdiv.sub ((hasDerivAt_id' ρ).const_mul a)).congr_deriv (by ring)

/-- Explicit density derivative $\partial_\rho \pi^*(\rho) = \frac{R T b}{(1 - b\rho)^2} - a$ for
the van der Waals equation of state when $1 - b\rho \neq 0$. -/
theorem deriv_vanDerWaalsPiStar {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0) :
    deriv (vanDerWaalsPiStar R T a b) ρ = R * T * b / (1 - b * ρ) ^ 2 - a :=
  (hasDerivAt_vanDerWaalsPiStar hbρ).deriv

/-- Derivative $\partial_\rho (\rho \pi^*(\rho)) = \frac{R T}{(1 - b\rho)^2} - 2 a \rho$ of the
van der Waals thermodynamic pressure when $1 - b\rho \neq 0$. -/
theorem hasDerivAt_thermoPressure_vanDerWaals {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0) :
    HasDerivAt (thermoPressure (vanDerWaalsPiStar R T a b))
      (R * T / (1 - b * ρ) ^ 2 - 2 * a * ρ) ρ := by
  exact (hasDerivAt_thermoPressure
    (hasDerivAt_vanDerWaalsPiStar (R := R) (T := T) (a := a) hbρ)).congr_deriv
      (by rw [vanDerWaalsPiStar_def]; field_simp; ring)

/-- Explicit formula $\partial_\rho (\rho \pi^*(\rho)) = \frac{R T}{(1 - b\rho)^2} - 2 a \rho$ for
the van der Waals thermodynamic pressure derivative when $1 - b\rho \neq 0$. -/
theorem deriv_thermoPressure_vanDerWaals {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0) :
    deriv (thermoPressure (vanDerWaalsPiStar R T a b)) ρ =
      R * T / (1 - b * ρ) ^ 2 - 2 * a * ρ :=
  (hasDerivAt_thermoPressure_vanDerWaals hbρ).deriv

/-- Van der Waals speed of sound
$\varsigma_\rho = \sqrt{\frac{R T}{(1 - b\rho)^2} - 2 a \rho}$ for $1 - b\rho \neq 0$. -/
theorem eosSoundSpeed_vanDerWaals {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0) :
    eosSoundSpeed (vanDerWaalsPiStar R T a b) ρ =
      Real.sqrt (R * T / (1 - b * ρ) ^ 2 - 2 * a * ρ) := by
  rw [eosSoundSpeed_def, deriv_thermoPressure_vanDerWaals hbρ]

/-- Characterization of non-ideality $\partial_\rho \pi^*(\rho) \neq 0$ for the van der Waals
equation of state away from $1 - b\rho = 0$. -/
theorem isNonIdealAt_vanDerWaals {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0)
    (h : R * T * b ≠ a * (1 - b * ρ) ^ 2) :
    IsNonIdealAt (vanDerWaalsPiStar R T a b) ρ := by
  rw [isNonIdealAt_iff, deriv_vanDerWaalsPiStar hbρ, sub_ne_zero]
  intro heq
  exact h ((div_eq_iff (pow_ne_zero 2 hbρ)).mp heq)

/-- Second density derivative
$\partial_\rho^2 (\rho \pi^*(\rho)) = \frac{2 R T b}{(1 - b\rho)^3} - 2 a$ of the van der Waals
thermodynamic pressure when $1 - b\rho \neq 0$. -/
theorem deriv_deriv_thermoPressure_vanDerWaals {R T a b ρ : ℝ} (hbρ : 1 - b * ρ ≠ 0) :
    deriv (deriv (thermoPressure (vanDerWaalsPiStar R T a b))) ρ =
      2 * R * T * b / (1 - b * ρ) ^ 3 - 2 * a := by
  have hopen : IsOpen {x : ℝ | 1 - b * x ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id'))
  have hev :
      deriv (thermoPressure (vanDerWaalsPiStar R T a b)) =ᶠ[nhds ρ]
        fun x : ℝ ↦ R * T / (1 - b * x) ^ 2 - 2 * a * x :=
    Filter.eventually_of_mem (hopen.mem_nhds hbρ) fun x hx ↦
      deriv_thermoPressure_vanDerWaals hx
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - b * x) (-b) ρ := by
    have hfn : (fun x : ℝ ↦ 1 - b * x) = (fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ b * y := by
      ext x; simp
    rw [hfn]
    exact ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id' ρ).const_mul b)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 - b * x) ^ 2) (2 * (1 - b * ρ) ^ (2 - 1) * (-b)) ρ :=
    hlin.pow 2
  have hinv :
      HasDerivAt (fun x : ℝ ↦ ((1 - b * x) ^ 2)⁻¹)
        (-(2 * (1 - b * ρ) ^ (2 - 1) * (-b)) / ((1 - b * ρ) ^ 2) ^ 2) ρ :=
    hsq.inv (pow_ne_zero 2 hbρ)
  have hdiv :
      HasDerivAt (fun x : ℝ ↦ R * T / (1 - b * x) ^ 2)
        (R * T * (-(2 * (1 - b * ρ) ^ (2 - 1) * (-b)) / ((1 - b * ρ) ^ 2) ^ 2)) ρ := by
    have hfn :
        (fun x : ℝ ↦ R * T / (1 - b * x) ^ 2) = fun x : ℝ ↦ R * T * ((1 - b * x) ^ 2)⁻¹ :=
      funext fun x ↦ div_eq_mul_inv (R * T) ((1 - b * x) ^ 2)
    rw [hfn]
    exact hinv.const_mul (R * T)
  have htot :
      HasDerivAt (fun x : ℝ ↦ R * T / (1 - b * x) ^ 2 - 2 * a * x)
        (2 * R * T * b / (1 - b * ρ) ^ 3 - 2 * a) ρ := by
    have hfn :
        (fun x : ℝ ↦ R * T / (1 - b * x) ^ 2 - 2 * a * x) =
          (fun x : ℝ ↦ R * T / (1 - b * x) ^ 2) - fun y : ℝ ↦ 2 * a * y := by
      ext x; simp
    rw [hfn]
    exact (hdiv.sub ((hasDerivAt_id' ρ).const_mul (2 * a))).congr_deriv (by field_simp; ring)
  exact (htot.congr_of_eventuallyEq hev).deriv

/-- Critical density $\rho_c = \frac{1}{3 b}$ of the van der Waals equation of state. -/
noncomputable def vdwCritDensity (b : ℝ) : ℝ := 1 / (3 * b)

theorem vdwCritDensity_def (b : ℝ) : vdwCritDensity b = 1 / (3 * b) := by rfl

/-- Critical temperature $T_c = \frac{8 a}{27 R b}$ of the van der Waals equation of state. -/
noncomputable def vdwCritTemp (R a b : ℝ) : ℝ := 8 * a / (27 * R * b)

theorem vdwCritTemp_def (R a b : ℝ) : vdwCritTemp R a b = 8 * a / (27 * R * b) := by rfl

/-- Critical pressure $P_c = \frac{a}{27 b^2}$ of the van der Waals equation of state. -/
noncomputable def vdwCritPressure (a b : ℝ) : ℝ := a / (27 * b ^ 2)

theorem vdwCritPressure_def (a b : ℝ) : vdwCritPressure a b = a / (27 * b ^ 2) := by rfl

/-- For $R, a, b > 0$, the van der Waals critical temperature $T_c$ is strictly positive. -/
theorem vdwCritTemp_pos {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    0 < vdwCritTemp R a b := by
  rw [vdwCritTemp]; positivity

private theorem one_sub_mul_vdwCritDensity {b : ℝ} (hb : b ≠ 0) :
    1 - b * vdwCritDensity b = 2 / 3 := by
  rw [vdwCritDensity]; field_simp; norm_num

/-- At the critical point $(T_c, \rho_c)$, the van der Waals thermodynamic pressure equals the
critical pressure $P_c = \frac{a}{27 b^2}$. -/
theorem thermoPressure_vdw_at_crit {R a b : ℝ} (hR : R ≠ 0) (hb : b ≠ 0) :
    thermoPressure (vanDerWaalsPiStar R (vdwCritTemp R a b) a b) (vdwCritDensity b) =
      vdwCritPressure a b := by
  rw [thermoPressure_def, vanDerWaalsPiStar_def, one_sub_mul_vdwCritDensity hb,
    vdwCritDensity, vdwCritTemp, vdwCritPressure]
  field_simp; ring

/-- Critical isotherm inflection property (first derivative):
$\left.\partial_\rho (\rho \pi^*)\right|_{(T_c, \rho_c)} = 0$. -/
theorem deriv_thermoPressure_vdw_at_crit {R a b : ℝ} (hR : R ≠ 0) (hb : b ≠ 0) :
    deriv (thermoPressure (vanDerWaalsPiStar R (vdwCritTemp R a b) a b))
        (vdwCritDensity b) = 0 := by
  have hbρ : 1 - b * vdwCritDensity b ≠ 0 := by rw [one_sub_mul_vdwCritDensity hb]; norm_num
  rw [deriv_thermoPressure_vanDerWaals hbρ, one_sub_mul_vdwCritDensity hb, vdwCritDensity,
    vdwCritTemp]
  field_simp; ring

/-- Critical isotherm inflection property (second derivative):
$\left.\partial_\rho^2 (\rho \pi^*)\right|_{(T_c, \rho_c)} = 0$. -/
theorem deriv_deriv_thermoPressure_vdw_at_crit {R a b : ℝ} (hR : R ≠ 0) (hb : b ≠ 0) :
    deriv (deriv (thermoPressure (vanDerWaalsPiStar R (vdwCritTemp R a b) a b)))
        (vdwCritDensity b) = 0 := by
  have hbρ : 1 - b * vdwCritDensity b ≠ 0 := by rw [one_sub_mul_vdwCritDensity hb]; norm_num
  rw [deriv_deriv_thermoPressure_vanDerWaals hbρ, one_sub_mul_vdwCritDensity hb, vdwCritTemp]
  field_simp; ring

/-- Inside the subcritical spinodal region ($T < T_c$ at $\rho = \rho_c$ with $R, b > 0$), the
van der Waals pressure derivative $\partial_\rho (\rho \pi^*)$ is strictly negative. -/
theorem deriv_thermoPressure_vdw_lt_zero_of_lt_critTemp {R T a b : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hT : T < vdwCritTemp R a b) :
    deriv (thermoPressure (vanDerWaalsPiStar R T a b)) (vdwCritDensity b) < 0 := by
  have hbρ : 1 - b * vdwCritDensity b ≠ 0 := by rw [one_sub_mul_vdwCritDensity hb.ne']; norm_num
  have hcrit := deriv_thermoPressure_vdw_at_crit (a := a) hR.ne' hb.ne'
  rw [deriv_thermoPressure_vanDerWaals hbρ] at hcrit ⊢
  have hden : (0 : ℝ) < (1 - b * vdwCritDensity b) ^ 2 := sq_pos_of_ne_zero hbρ
  have hdiv :
      R * T / (1 - b * vdwCritDensity b) ^ 2 <
        R * vdwCritTemp R a b / (1 - b * vdwCritDensity b) ^ 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hT hR) hden
  linarith

/-- Inside the subcritical spinodal region ($T < T_c$ at $\rho = \rho_c$ with $R, b > 0$), the
van der Waals equation of state violates hyperbolicity. -/
theorem not_isHyperbolicEOSAt_vdw_of_lt_critTemp {R T a b : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hT : T < vdwCritTemp R a b) :
    ¬ IsHyperbolicEOSAt (vanDerWaalsPiStar R T a b) (vdwCritDensity b) :=
  not_and_of_not_right _
    (not_le.mpr (deriv_thermoPressure_vdw_lt_zero_of_lt_critTemp hR hb hT))

/-- At the excluded-volume pole $\rho = 1 / b$ (with $R T \neq 0$ and $b \neq 0$), the van der
Waals thermodynamic pressure is non-differentiable and therefore not hyperbolic. -/
theorem not_isHyperbolicEOSAt_vdw_at_pole {R T a b : ℝ} (hRT : R * T ≠ 0) (hb : b ≠ 0) :
    ¬ IsHyperbolicEOSAt (vanDerWaalsPiStar R T a b) (1 / b) := by
  rintro ⟨hdiff, -⟩
  have hcont : ContinuousAt
      (fun x : ℝ ↦ (1 - b * x) * thermoPressure (vanDerWaalsPiStar R T a b) x) (1 / b) :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul hdiff.continuousAt
  have hlim0 : Filter.Tendsto
      (fun x : ℝ ↦ (1 - b * x) * thermoPressure (vanDerWaalsPiStar R T a b) x)
      (nhdsWithin (1 / b) {1 / b}ᶜ) (nhds 0) := by
    have hz : (1 - b * (1 / b)) * thermoPressure (vanDerWaalsPiStar R T a b) (1 / b) = 0 := by
      have : 1 - b * (1 / b) = 0 := by field_simp; ring
      rw [this, zero_mul]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hz ▸ hcont.tendsto)
  have hev :
      (fun x : ℝ ↦ (1 - b * x) * thermoPressure (vanDerWaalsPiStar R T a b) x) =ᶠ[
        nhdsWithin (1 / b) {1 / b}ᶜ]
        fun x : ℝ ↦ x * (R * T) - (1 - b * x) * a * x ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hbx : 1 - b * x ≠ 0 := by
      intro h0
      apply hx
      rw [Set.mem_singleton_iff]
      have hbx1 : b * x = 1 := by linarith
      exact (eq_div_iff_mul_eq hb).mpr (by linarith)
    rw [thermoPressure_def, vanDerWaalsPiStar_def]
    field_simp
  have hpoly : ContinuousAt (fun x : ℝ ↦ x * (R * T) - (1 - b * x) * a * x ^ 2) (1 / b) :=
    (continuousAt_id.mul continuousAt_const).sub
      (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
        continuousAt_const).mul (continuousAt_id.pow 2))
  have hlim1 : Filter.Tendsto
      (fun x : ℝ ↦ x * (R * T) - (1 - b * x) * a * x ^ 2)
      (nhdsWithin (1 / b) {1 / b}ᶜ) (nhds ((1 / b) * (R * T))) := by
    have hv : (1 / b) * (R * T) - (1 - b * (1 / b)) * a * (1 / b) ^ 2 = (1 / b) * (R * T) := by
      have : 1 - b * (1 / b) = 0 := by field_simp; ring
      rw [this]; ring
    exact tendsto_nhdsWithin_of_tendsto_nhds (hv ▸ hpoly.tendsto)
  have hne : (1 / b) * (R * T) ≠ 0 := mul_ne_zero (one_div_ne_zero hb) hRT
  exact hne (tendsto_nhds_unique (hlim1.congr' hev.symm) hlim0)

/-- For any positive van der Waals parameters $R, a, b > 0$, there exists a strictly positive
subcritical temperature $0 < T < T_c$ at which hyperbolicity fails at $\rho = \rho_c$. -/
theorem exists_pos_temp_not_isHyperbolicEOSAt_vdw {R a b : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    ∃ T > 0, T < vdwCritTemp R a b ∧
      ¬ IsHyperbolicEOSAt (vanDerWaalsPiStar R T a b) (vdwCritDensity b) := by
  have hTc : 0 < vdwCritTemp R a b := vdwCritTemp_pos hR ha hb
  refine ⟨vdwCritTemp R a b / 2, half_pos hTc, half_lt_self hTc, ?_⟩
  exact not_isHyperbolicEOSAt_vdw_of_lt_critTemp hR hb (half_lt_self hTc)

/-- At the benchmark subcritical vapor state $R = 1$, $a = 1 / 49$, $b = 2 / 21$,
$T = \frac{4}{5} T_c$, $\rho = \frac{6}{25} \rho_c$, the van der Waals equation of state is
hyperbolic and its speed of sound satisfies $0.1603 < \varsigma_\rho < 0.1605$. -/
theorem eosSoundSpeed_vdw_fig4_bounds :
    let T := (4 / 5 : ℝ) * vdwCritTemp 1 (1 / 49) (2 / 21)
    let ρ := (6 / 25 : ℝ) * vdwCritDensity (2 / 21)
    IsHyperbolicEOSAt (vanDerWaalsPiStar 1 T (1 / 49) (2 / 21)) ρ ∧
      0.1603 < eosSoundSpeed (vanDerWaalsPiStar 1 T (1 / 49) (2 / 21)) ρ ∧
      eosSoundSpeed (vanDerWaalsPiStar 1 T (1 / 49) (2 / 21)) ρ < 0.1605 := by
  dsimp only
  have hbρ : (1 : ℝ) - (2 / 21) * ((6 / 25) * vdwCritDensity (2 / 21)) ≠ 0 := by
    norm_num [vdwCritDensity]
  have hd :
      deriv (thermoPressure
          (vanDerWaalsPiStar 1 ((4 / 5) * vdwCritTemp 1 (1 / 49) (2 / 21)) (1 / 49) (2 / 21)))
          ((6 / 25) * vdwCritDensity (2 / 21)) =
        2000 / 33327 - 6 / 175 := by
    rw [deriv_thermoPressure_vanDerWaals hbρ]
    norm_num [vdwCritTemp, vdwCritDensity]
  refine ⟨⟨(hasDerivAt_thermoPressure_vanDerWaals hbρ).differentiableAt, ?_⟩, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [eosSoundSpeed_def, hd, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1603)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [eosSoundSpeed_def, hd, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1605)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! #### Isothermal ideal gas equation of state -/

/-- Isothermal ideal gas reduced pressure $\pi^*(\rho) = R T$, independent of fluid density
$\rho$. -/
def idealGasPiStar (R T _ρ : ℝ) : ℝ := R * T

theorem idealGasPiStar_def (R T ρ : ℝ) : idealGasPiStar R T ρ = R * T := by rfl

/-- Derivative $\partial_\rho (\rho \pi^*) = R T$ for the isothermal ideal gas equation of state. -/
theorem deriv_thermoPressure_idealGas (R T ρ : ℝ) :
    deriv (thermoPressure (idealGasPiStar R T)) ρ = R * T := by
  have h : HasDerivAt (thermoPressure (idealGasPiStar R T)) (1 * (R * T)) ρ := by
    change HasDerivAt (fun x : ℝ ↦ x * (R * T)) (1 * (R * T)) ρ
    exact (hasDerivAt_id' ρ).mul_const (R * T)
  simpa using h.deriv

/-- Isothermal ideal gas speed of sound $\varsigma_\rho = \sqrt{R T}$. -/
theorem eosSoundSpeed_idealGas (R T ρ : ℝ) :
    eosSoundSpeed (idealGasPiStar R T) ρ = Real.sqrt (R * T) := by
  rw [eosSoundSpeed_def, deriv_thermoPressure_idealGas]

/-- The isothermal ideal gas equation of state satisfies $\partial_\rho \pi^*(\rho) = 0$ and is
therefore never non-ideal. -/
theorem not_isNonIdealAt_idealGas (R T ρ : ℝ) :
    ¬ IsNonIdealAt (idealGasPiStar R T) ρ := by
  rw [isNonIdealAt_iff, not_ne_iff]
  change deriv (fun _ : ℝ ↦ R * T) ρ = 0
  exact deriv_const ρ (R * T)

end Papers.arxiv_2503_07646
