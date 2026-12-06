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

public import Mathlib.Algebra.Group.Pi.Basic
public import Papers.arxiv_2503_07646.ChapmanEnskog
public import Papers.arxiv_2503_07646.DiscreteSchurD1Q3
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathrm{D}1\mathrm{Q}3$ Unification and Higher-Dimensional $\mathrm{D}D\mathrm{Q}3^D$ Stability

This module formalizes under standard Lean axioms the all-Knudsen unification of one-dimensional
linear stability and the higher-dimensional discrete linearized amplification theory on
$\mathrm{D}D\mathrm{Q}3^D$ and $\mathrm{D}2\mathrm{Q}9$ lattices from S. A. Hosseini and
I. V. Karlin, *Linear stability of lattice Boltzmann models with non-ideal equation of state*
(`arXiv:2503.07646v1`).

We first unify the Chapman--Enskog acoustic attenuation conditions with the discrete Schur--Cohn
criteria on $\mathrm{D}1\mathrm{Q}3$, proving that $0 \le c^+ \le 1$, $-1 \le c^- \le 0$ is
necessary and sufficient for discrete linear stability across all wavenumbers when $0 < \beta < 1$.
Next, we construct the exact $3^D \times 3^D$ conservative-variable equilibrium Jacobian, collision
matrix, Fourier streaming matrix, and amplification operator on $\mathrm{D}D\mathrm{Q}3^D$ (and the
$9 \times 9$ $\mathrm{D}2\mathrm{Q}9$ operator at $D = 2$), proving the directional derivative
faithfulness theorem for `ddq3dConsEquilibrium`. Finally, via left and right matrix intertwining,
we establish three spectral reductions:
1. Marginal fiber projection onto `d1q3AmplificationMatrix`, proving that coordinatewise
   eigen-mode boundedness is necessary in all dimensions $D \ge 1$, implying supersonic instability
   for $\varsigma_\rho > 1$, $\bm{u} = \bm{0}$ at $\varsigma_\rho = 1$, and the universal flow
   ceiling $u^{\mathrm{max}} = 1 - 1 / \sqrt{3} \in (0.4226, 0.4227)$ for
   $\varsigma_\rho \ge \varsigma$.
2. Transverse shear lifting in dimensions $D \ge 2$, proving from the small-wavenumber cubic
   Schur--Cohn invariant of `ddq3dShearMatrix` that $\pi^* \ge 0$ is necessary when $0 < \beta < 1$.
3. Exact $2 \times 2$ parity quotient at $\bm{k} = (\pi, \pi)$ on $\mathrm{D}2\mathrm{Q}9$ at rest,
   proving on a concrete subcritical liquid van der Waals state ($R = 1$, $a = 1 / 49$,
   $b = 2 / 21$, $T = \frac{3}{5} T_c$, $\rho = 8.3$, $\bm{u} = \bm{0}$) that the one-dimensional
   stability condition is necessary but not sufficient on $\mathrm{D}2\mathrm{Q}9$.

## Main declarations

* `isD1Q3DiscreteStable_iff_isHydroModeBounded`, `isD1Q3DiscreteStable_of_isHydroModeBounded`,
  `isD1Q3DiscreteStable_iff_attenuationRates_nonneg`, `isDDQ3DDiscreteStable_dim1_iff`,
  `isD1Q3DiscreteStable_eos_iff_isHydroModeBounded`.
* `ddq3dConsEquilibrium`, `ddq3dEqJacobian`, `hasDerivAt_ddq3dConsEquilibrium`,
  `ddq3dCollisionMatrix`, `ddq3dStreamingDiag`, `ddq3dAmplificationMatrix`,
  `d2q9AmplificationMatrix`, `IsDDQ3DDiscreteStable`, `IsD2Q9DiscreteStable`.
* `marginalProj_mul_ddq3dAmplificationMatrix`, `isD1Q3DiscreteStable_of_isDDQ3DDiscreteStable`,
  `isHydroModeBounded_of_isDDQ3DDiscreteStable`, `isHydroModeBounded_of_isD2Q9DiscreteStable`,
  `not_isDDQ3DDiscreteStable_of_one_lt_soundSpeed`, `uMaxLattice`, `uMaxLattice_bounds`,
  `abs_vel_le_uMaxLattice_of_isDDQ3DDiscreteStable`.
* `ddq3dShearMatrix`, `ddq3dAmplificationMatrix_mul_shearLift`,
  `piStar_nonneg_of_isDDQ3DDiscreteStable`, `piStar_nonneg_of_isD2Q9DiscreteStable`.
* `d2q9CheckerboardParam`, `d2q9CheckerboardMatrix`, `checkerboardProj_mul_d2q9AmplificationMatrix`,
  `not_isD2Q9DiscreteStable_of_one_lt_checkerboardParam`, `d2q9_vdw_fig12_not_sufficient`.

## Source correspondence

* Section III.B, unification of Eqs. (25), (24), and (29)--(31): Sections 1 and 3 below.
* Section IV.B, Eq. (48), Section IV.D, Eqs. (49), (50), (52), Figs. 11--13, and Section V:
  Sections 2--5 below.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_07646

/-! ### 1. Unification of $\mathrm{D}1\mathrm{Q}3$ hydrodynamic and all-Knudsen stability -/

/-- For $0 < \beta < 1$ and ordered propagation speeds $c^- \le c^+$, all-Knudsen discrete linear
stability on $\mathrm{D}1\mathrm{Q}3$ is equivalent to `IsHydroModeBounded cPlus cMinus`. -/
theorem isD1Q3DiscreteStable_iff_isHydroModeBounded {β cPlus cMinus : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hord : cMinus ≤ cPlus) :
    IsD1Q3DiscreteStable β cPlus cMinus ↔ IsHydroModeBounded cPlus cMinus := by
  rw [isD1Q3DiscreteStable_iff_box hβ0 hβ1 hord, isHydroModeBounded_iff]

/-- For every $\beta \in [0, 1]$, `IsHydroModeBounded cPlus cMinus` suffices for all-Knudsen
discrete linear stability on $\mathrm{D}1\mathrm{Q}3$. -/
theorem isD1Q3DiscreteStable_of_isHydroModeBounded {β cPlus cMinus : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hbox : IsHydroModeBounded cPlus cMinus) :
    IsD1Q3DiscreteStable β cPlus cMinus := by
  have hc1 : IsD1Q3SchurCond1 β := (isD1Q3SchurCond1_iff β).mpr ⟨hβ0, hβ1⟩
  have hc23 := (isD1Q3SchurCond2_and_forall_cond3_iff cPlus cMinus).mpr
    (Or.inl ((isHydroModeBounded_iff cPlus cMinus).mp hbox))
  exact isD1Q3DiscreteStable_of_schurConds hc1 hc23.1 hc23.2

/-- For $0 < \beta < 1$ and $c^- < c^+$, all-Knudsen discrete stability on $\mathrm{D}1\mathrm{Q}3$
is equivalent to nonnegativity of both acoustic attenuation rates $\mathcal{R}^\pm$ at
$\varsigma = 1 / \sqrt{3}$. -/
theorem isD1Q3DiscreteStable_iff_attenuationRates_nonneg {β cPlus cMinus : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hord : cMinus < cPlus) :
    IsD1Q3DiscreteStable β cPlus cMinus ↔
      0 ≤ attenuationRatePlus latticeSoundSpeed cPlus cMinus ∧
        0 ≤ attenuationRateMinus latticeSoundSpeed cPlus cMinus := by
  rw [isD1Q3DiscreteStable_iff_isHydroModeBounded hβ0 hβ1 hord.le,
    ← attenuationRates_nonneg_iff_isHydroModeBounded hord]

/-! ### 2. Linearized $\mathrm{D}D\mathrm{Q}3^D$ and $\mathrm{D}2\mathrm{Q}9$ operators -/

/-- Conservative-variable $\mathrm{D}D\mathrm{Q}3^D$ equilibrium population
$f_i^{\mathrm{eq}}(\rho, \bm{j}) = f_i^{\mathrm{eq}}(\pi^*(\rho), \rho, \bm{j} / \rho)$. -/
noncomputable def ddq3dConsEquilibrium {D : ℕ} (piStar : ℝ → ℝ) (ρ : ℝ) (j : Fin D → ℝ)
    (i : VelDD D) : ℝ := equilibriumPop (piStar ρ) ρ (fun α ↦ j α / ρ) i
theorem ddq3dConsEquilibrium_def {D : ℕ} (piStar : ℝ → ℝ) (ρ : ℝ) (j : Fin D → ℝ) (i : VelDD D) :
    ddq3dConsEquilibrium piStar ρ j i = equilibriumPop (piStar ρ) ρ (fun α ↦ j α / ρ) i := by rfl
@[simp] theorem ddq3dConsEquilibrium_apply {D : ℕ} (piStar : ℝ → ℝ) (ρ : ℝ) (j : Fin D → ℝ)
    (i : VelDD D) :
    ddq3dConsEquilibrium piStar ρ j i = equilibriumPop (piStar ρ) ρ (fun α ↦ j α / ρ) i := by rfl

/-- Velocity partial derivative $\partial_v \Psi_\sigma(v, \pi^* + v^2)$ at fixed $\pi^*$. -/
noncomputable def psiTripletDerivVel (σ : Vel1D) (v : ℝ) : ℝ :=
  match σ with | .neg => (-1 + 2 * v) / 2 | .zero => -2 * v | .pos => (1 + 2 * v) / 2
theorem psiTripletDerivVel_def (σ : Vel1D) (v : ℝ) :
    psiTripletDerivVel σ v =
      match σ with | .neg => (-1 + 2 * v) / 2 | .zero => -2 * v | .pos => (1 + 2 * v) / 2 := by rfl
@[simp] theorem psiTripletDerivVel_neg (v : ℝ) : psiTripletDerivVel .neg v = (-1 + 2 * v) / 2 :=
  by rfl
@[simp] theorem psiTripletDerivVel_zero (v : ℝ) : psiTripletDerivVel .zero v = -2 * v := by rfl
@[simp] theorem psiTripletDerivVel_pos (v : ℝ) : psiTripletDerivVel .pos v = (1 + 2 * v) / 2 :=
  by rfl

/-- Pressure partial derivative $\partial_{\pi^*} \Psi_\sigma(v, \pi^* + v^2)$ at fixed $v$. -/
noncomputable def psiTripletDerivPi (σ : Vel1D) : ℝ :=
  match σ with | .neg => 1 / 2 | .zero => -1 | .pos => 1 / 2
theorem psiTripletDerivPi_def (σ : Vel1D) :
    psiTripletDerivPi σ = match σ with | .neg => 1 / 2 | .zero => -1 | .pos => 1 / 2 := by rfl
@[simp] theorem psiTripletDerivPi_neg : psiTripletDerivPi .neg = 1 / 2 := by rfl
@[simp] theorem psiTripletDerivPi_zero : psiTripletDerivPi .zero = -1 := by rfl
@[simp] theorem psiTripletDerivPi_pos : psiTripletDerivPi .pos = 1 / 2 := by rfl

@[simp] private theorem sum_psiTripletDerivVel (v : ℝ) :
    (∑ σ : Vel1D, psiTripletDerivVel σ v) = 0 := by
  rw [sum_vel1D]; simp only [psiTripletDerivVel_neg, psiTripletDerivVel_zero,
    psiTripletDerivVel_pos]; ring

@[simp] private theorem sum_psiTripletDerivPi : (∑ σ : Vel1D, psiTripletDerivPi σ) = 0 := by
  rw [sum_vel1D]; simp only [psiTripletDerivPi_neg, psiTripletDerivPi_zero,
    psiTripletDerivPi_pos]; ring

@[simp] private theorem sum_vel1DVal_mul_psiTripletDerivVel (v : ℝ) :
    (∑ σ : Vel1D, vel1DVal σ * psiTripletDerivVel σ v) = 1 := by
  rw [sum_vel1D]; simp only [vel1DVal_neg, vel1DVal_zero, vel1DVal_pos, psiTripletDerivVel_neg,
    psiTripletDerivVel_zero, psiTripletDerivVel_pos]; ring

/-- Momentum-sensitivity coefficient $\partial_{j_\gamma} f_i^{\mathrm{eq}}$ on
$\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def ddq3dEqJacobianMomCoeff {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    (i : VelDD D) (γ : Fin D) : ℝ :=
  psiTripletDerivVel (i γ) (u γ) *
    ∏ α ∈ Finset.univ.erase γ, psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α))
theorem ddq3dEqJacobianMomCoeff_def {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    (i : VelDD D) (γ : Fin D) :
    ddq3dEqJacobianMomCoeff piStarVal u i γ =
      psiTripletDerivVel (i γ) (u γ) *
        ∏ α ∈ Finset.univ.erase γ, psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α)) := by rfl

/-- Density-sensitivity coefficient $\partial_\rho f_i^{\mathrm{eq}}$ on
$\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def ddq3dEqJacobianRhoCoeff {D : ℕ} (piStarVal dPdrho : ℝ) (u : Fin D → ℝ)
    (i : VelDD D) : ℝ :=
  (∏ α : Fin D, psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α))) +
    ∑ γ : Fin D,
      (-u γ * psiTripletDerivVel (i γ) (u γ) + (dPdrho - piStarVal) * psiTripletDerivPi (i γ)) *
        ∏ α ∈ Finset.univ.erase γ, psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α))
theorem ddq3dEqJacobianRhoCoeff_def {D : ℕ} (piStarVal dPdrho : ℝ) (u : Fin D → ℝ) (i : VelDD D) :
    ddq3dEqJacobianRhoCoeff piStarVal dPdrho u i =
      (∏ α : Fin D, psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α))) +
        ∑ γ : Fin D,
          (-u γ * psiTripletDerivVel (i γ) (u γ) +
              (dPdrho - piStarVal) * psiTripletDerivPi (i γ)) *
            ∏ α ∈ Finset.univ.erase γ, psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α)) :=
  by rfl

/-- Exact $3^D \times 3^D$ linearized equilibrium Jacobian matrix on `VelDD D → ℝ`. -/
noncomputable def ddq3dEqJacobian {D : ℕ} (piStarVal dPdrho : ℝ) (u : Fin D → ℝ) :
    Matrix (VelDD D) (VelDD D) ℝ :=
  Matrix.of fun i l ↦
    ddq3dEqJacobianRhoCoeff piStarVal dPdrho u i +
      ∑ γ : Fin D, ddq3dEqJacobianMomCoeff piStarVal u i γ * velCoord l γ
theorem ddq3dEqJacobian_def {D : ℕ} (piStarVal dPdrho : ℝ) (u : Fin D → ℝ) :
    ddq3dEqJacobian piStarVal dPdrho u = Matrix.of fun i l ↦
      ddq3dEqJacobianRhoCoeff piStarVal dPdrho u i +
        ∑ γ : Fin D, ddq3dEqJacobianMomCoeff piStarVal u i γ * velCoord l γ := by rfl
@[simp] theorem ddq3dEqJacobian_apply {D : ℕ} (piStarVal dPdrho : ℝ) (u : Fin D → ℝ)
    (i l : VelDD D) :
    ddq3dEqJacobian piStarVal dPdrho u i l =
      ddq3dEqJacobianRhoCoeff piStarVal dPdrho u i +
        ∑ γ : Fin D, ddq3dEqJacobianMomCoeff piStarVal u i γ * velCoord l γ := by rfl

/-- Action of `ddq3dEqJacobian` on any perturbation $\delta f$ via its density and momentum
moments. -/
theorem ddq3dEqJacobian_mulVec_apply {D : ℕ} (piStarVal dPdrho : ℝ) (u : Fin D → ℝ)
    (df : VelDD D → ℝ) (i : VelDD D) :
    (ddq3dEqJacobian piStarVal dPdrho u).mulVec df i =
      ddq3dEqJacobianRhoCoeff piStarVal dPdrho u i * macroDensity df +
        ∑ γ : Fin D, ddq3dEqJacobianMomCoeff piStarVal u i γ * macroMomentum df γ := by
  change (∑ l : VelDD D, ddq3dEqJacobian piStarVal dPdrho u i l * df l) = _
  simp only [ddq3dEqJacobian_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    macroDensity_def, macroMomentum_def]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g : ι → ℝ → ℝ} {g' : ι → ℝ} {x : ℝ} (hg : ∀ α ∈ s, HasDerivAt (g α) (g' α) x) :
    HasDerivAt (fun t : ℝ ↦ ∏ α ∈ s, g α t) (∑ γ ∈ s, g' γ * ∏ α ∈ s.erase γ, g α x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
      have hga := hg a (Finset.mem_insert_self a s)
      have hgs := ih fun α hα ↦ hg α (Finset.mem_insert_of_mem hα)
      simp_rw [Finset.prod_insert ha]
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      refine (hga.fun_mul hgs).congr_deriv ?_
      rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hne : γ ≠ a := fun h ↦ ha (h ▸ hγ)
      have her : (insert a s).erase γ = insert a (s.erase γ) := by
        ext β; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h1, h⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hne.symm, Or.inl h1⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
      rw [her, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private theorem hasDerivAt_piStar_of_thermoPressure {piStar : ℝ → ℝ} {ρ dPdrho : ℝ}
    (hρ : ρ ≠ 0) (hdP : HasDerivAt (thermoPressure piStar) dPdrho ρ) :
    HasDerivAt piStar ((dPdrho - piStar ρ) / ρ) ρ := by
  have hquot := hdP.div (hasDerivAt_id' ρ) hρ
  have hev : (fun r : ℝ ↦ thermoPressure piStar r / r) =ᶠ[nhds ρ] piStar :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hρ) fun r hr ↦ by
      change thermoPressure piStar r / r = piStar r
      rw [thermoPressure_def, mul_div_cancel_left₀ (piStar r) hr]
  refine (hquot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [thermoPressure_def]; field_simp

/-- Directional derivative faithfulness theorem on $\mathrm{D}D\mathrm{Q}3^D$: for $\rho \neq 0$
and $\partial_\rho(\rho\pi^*)(\rho) = d_P$, the directional derivative of `ddq3dConsEquilibrium`
along any discrete perturbation $\delta f$ equals `(ddq3dEqJacobian (piStar ρ) dPdrho u).mulVec df`.
-/
theorem hasDerivAt_ddq3dConsEquilibrium {D : ℕ} {piStar : ℝ → ℝ} {ρ dPdrho : ℝ}
    (hρ : ρ ≠ 0) (hdP : HasDerivAt (thermoPressure piStar) dPdrho ρ)
    (u : Fin D → ℝ) (df : VelDD D → ℝ) (i : VelDD D) :
    HasDerivAt
      (fun ε : ℝ ↦ ddq3dConsEquilibrium piStar (ρ + ε * macroDensity df)
        (fun γ ↦ ρ * u γ + ε * macroMomentum df γ) i)
      ((ddq3dEqJacobian (piStar ρ) dPdrho u).mulVec df i) 0 := by
  set drho := macroDensity df
  set dj : Fin D → ℝ := macroMomentum df
  have hr : HasDerivAt (fun ε : ℝ ↦ ρ + ε * drho) drho 0 :=
    ((hasDerivAt_const (0 : ℝ) ρ).fun_add ((hasDerivAt_id' 0).mul_const drho)).congr_deriv (by ring)
  have hm : ∀ α : Fin D, HasDerivAt (fun ε : ℝ ↦ ρ * u α + ε * dj α) (dj α) 0 := fun α ↦
    ((hasDerivAt_const (0 : ℝ) (ρ * u α)).fun_add
      ((hasDerivAt_id' 0).mul_const (dj α))).congr_deriv (by ring)
  have hr0 : ρ + 0 * drho = ρ := by ring
  have hv0 : ∀ α : Fin D, (ρ * u α + 0 * dj α) / (ρ + 0 * drho) = u α := fun α ↦ by
    rw [hr0, show ρ * u α + 0 * dj α = ρ * u α by ring, mul_div_cancel_left₀ (u α) hρ]
  have hv : ∀ α : Fin D, HasDerivAt (fun ε : ℝ ↦ (ρ * u α + ε * dj α) / (ρ + ε * drho))
      ((dj α - u α * drho) / ρ) 0 := fun α ↦ by
    refine ((hm α).div hr (by rw [hr0]; exact hρ)).congr_deriv ?_
    rw [hr0, show ρ * u α + 0 * dj α = ρ * u α by ring]; field_simp
  have hpi : HasDerivAt (fun ε : ℝ ↦ piStar (ρ + ε * drho))
      (((dPdrho - piStar ρ) / ρ) * drho) 0 := by
    have hpi0 : HasDerivAt piStar ((dPdrho - piStar ρ) / ρ) (ρ + 0 * drho) := by
      rw [hr0]; exact hasDerivAt_piStar_of_thermoPressure hρ hdP
    exact hpi0.comp 0 hr
  let φ : Fin D → ℝ → ℝ := fun α ε ↦
    psiTriplet (i α) ((ρ * u α + ε * dj α) / (ρ + ε * drho))
      (eqDiagPressure (piStar (ρ + ε * drho)) ((ρ * u α + ε * dj α) / (ρ + ε * drho)))
  let φ' : Fin D → ℝ := fun α ↦
    psiTripletDerivVel (i α) (u α) * ((dj α - u α * drho) / ρ) +
      psiTripletDerivPi (i α) * (((dPdrho - piStar ρ) / ρ) * drho)
  have hφ0 : ∀ α : Fin D, φ α 0 = psiTriplet (i α) (u α) (eqDiagPressure (piStar ρ) (u α)) :=
    fun α ↦ by dsimp [φ]; rw [hv0 α, hr0]
  have hφ_deriv : ∀ α ∈ (Finset.univ : Finset (Fin D)), HasDerivAt (φ α) (φ' α) 0 := by
    intro α _
    have hvsq : HasDerivAt (fun ε : ℝ ↦ ((ρ * u α + ε * dj α) / (ρ + ε * drho)) ^ 2)
        (2 * u α * ((dj α - u α * drho) / ρ)) 0 :=
      ((hv α).fun_pow 2).congr_deriv (by rw [hv0 α]; ring)
    have hPα : HasDerivAt
        (fun ε : ℝ ↦ eqDiagPressure (piStar (ρ + ε * drho))
          ((ρ * u α + ε * dj α) / (ρ + ε * drho)))
        (((dPdrho - piStar ρ) / ρ) * drho + 2 * u α * ((dj α - u α * drho) / ρ)) 0 := by
      simp_rw [eqDiagPressure_def]; exact hpi.fun_add hvsq
    dsimp [φ, φ']
    cases i α
    · simp only [psiTriplet_neg, psiTripletDerivVel_neg, psiTripletDerivPi_neg]
      exact (((hv α).fun_neg.fun_add hPα).const_mul (1 / 2)).congr_deriv (by ring)
    · simp only [psiTriplet_zero, psiTripletDerivVel_zero, psiTripletDerivPi_zero]
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hPα).congr_deriv (by ring)
    · simp only [psiTriplet_pos, psiTripletDerivVel_pos, psiTripletDerivPi_pos]
      exact (((hv α).fun_add hPα).const_mul (1 / 2)).congr_deriv (by ring)
  have htot := hr.fun_mul (hasDerivAt_finset_prod Finset.univ hφ_deriv)
  simp_rw [ddq3dConsEquilibrium_apply, equilibriumPop_def]
  refine htot.congr_deriv ?_
  rw [hr0, ddq3dEqJacobian_mulVec_apply, ddq3dEqJacobianRhoCoeff_def, add_mul, add_assoc]
  simp_rw [hφ0, Finset.mul_sum]; congr 1
  · ring
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    dsimp [φ']; rw [ddq3dEqJacobianMomCoeff_def]; dsimp [drho, dj]; field_simp; ring

/-- Linearized $3^D \times 3^D$ LBGK collision operator
$C = (1 - 2\beta) I + 2\beta J^{\mathrm{eq}}(\pi^*, d_P, \bm{u})$ on $\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def ddq3dCollisionMatrix {D : ℕ} (β piStarVal dPdrho : ℝ) (u : Fin D → ℝ) :
    Matrix (VelDD D) (VelDD D) ℝ :=
  (1 - 2 * β) • (1 : Matrix (VelDD D) (VelDD D) ℝ) + (2 * β) • ddq3dEqJacobian piStarVal dPdrho u
theorem ddq3dCollisionMatrix_def {D : ℕ} (β piStarVal dPdrho : ℝ) (u : Fin D → ℝ) :
    ddq3dCollisionMatrix β piStarVal dPdrho u =
      (1 - 2 * β) • (1 : Matrix (VelDD D) (VelDD D) ℝ) +
        (2 * β) • ddq3dEqJacobian piStarVal dPdrho u := by rfl

/-- Fourier streaming diagonal matrix
$S(\bm{k}) = \mathrm{diag}\!\left(e^{-\mathrm{i} \sum_\alpha k_\alpha c_{i\alpha}}\right)$ on
$\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def ddq3dStreamingDiag {D : ℕ} (k : Fin D → ℝ) : Matrix (VelDD D) (VelDD D) ℂ :=
  Matrix.diagonal fun i : VelDD D ↦
    Complex.exp (-Complex.I * ((∑ α : Fin D, k α * velCoord i α : ℝ) : ℂ))
theorem ddq3dStreamingDiag_def {D : ℕ} (k : Fin D → ℝ) :
    ddq3dStreamingDiag k = Matrix.diagonal fun i : VelDD D ↦
      Complex.exp (-Complex.I * ((∑ α : Fin D, k α * velCoord i α : ℝ) : ℂ)) := by rfl

/-- Discrete $3^D \times 3^D$ Fourier amplification matrix $G = S(\bm{k}) C$ on
$\mathrm{D}D\mathrm{Q}3^D$. -/
noncomputable def ddq3dAmplificationMatrix {D : ℕ} (β piStarVal dPdrho : ℝ) (u k : Fin D → ℝ) :
    Matrix (VelDD D) (VelDD D) ℂ :=
  ddq3dStreamingDiag k * (ddq3dCollisionMatrix β piStarVal dPdrho u).map (algebraMap ℝ ℂ)
theorem ddq3dAmplificationMatrix_def {D : ℕ} (β piStarVal dPdrho : ℝ) (u k : Fin D → ℝ) :
    ddq3dAmplificationMatrix β piStarVal dPdrho u k =
      ddq3dStreamingDiag k * (ddq3dCollisionMatrix β piStarVal dPdrho u).map (algebraMap ℝ ℂ) :=
  by rfl

/-- Discrete $9 \times 9$ Fourier amplification matrix on $\mathrm{D}2\mathrm{Q}9$. -/
noncomputable abbrev d2q9AmplificationMatrix (β piStarVal dPdrho : ℝ) (u k : Fin 2 → ℝ) :
    Matrix (VelDD 2) (VelDD 2) ℂ := ddq3dAmplificationMatrix β piStarVal dPdrho u k

/-- Single wave-vector closed-disk spectral stability of `ddq3dAmplificationMatrix`. -/
def IsDDQ3DDiscreteStableAt {D : ℕ} (β piStarVal dPdrho : ℝ) (u k : Fin D → ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (ddq3dAmplificationMatrix β piStarVal dPdrho u k).charpoly = 0 →
    ‖z‖ ≤ 1
theorem isDDQ3DDiscreteStableAt_def {D : ℕ} (β piStarVal dPdrho : ℝ) (u k : Fin D → ℝ) :
    IsDDQ3DDiscreteStableAt β piStarVal dPdrho u k =
      (∀ z : ℂ, Polynomial.aeval z (ddq3dAmplificationMatrix β piStarVal dPdrho u k).charpoly = 0 →
        ‖z‖ ≤ 1) := by rfl
theorem isDDQ3DDiscreteStableAt_iff {D : ℕ} (β piStarVal dPdrho : ℝ) (u k : Fin D → ℝ) :
    IsDDQ3DDiscreteStableAt β piStarVal dPdrho u k ↔
      ∀ z : ℂ, Polynomial.aeval z (ddq3dAmplificationMatrix β piStarVal dPdrho u k).charpoly = 0 →
        ‖z‖ ≤ 1 := Iff.rfl

/-- All-Knudsen discrete spectral stability of the $\mathrm{D}D\mathrm{Q}3^D$ LBGK system across
all wave-vectors $\bm{k} \in \mathbb{R}^D$. -/
def IsDDQ3DDiscreteStable {D : ℕ} (β piStarVal dPdrho : ℝ) (u : Fin D → ℝ) : Prop :=
  ∀ k : Fin D → ℝ, IsDDQ3DDiscreteStableAt β piStarVal dPdrho u k
theorem isDDQ3DDiscreteStable_def {D : ℕ} (β piStarVal dPdrho : ℝ) (u : Fin D → ℝ) :
    IsDDQ3DDiscreteStable β piStarVal dPdrho u =
      ∀ k : Fin D → ℝ, IsDDQ3DDiscreteStableAt β piStarVal dPdrho u k := by rfl
theorem isDDQ3DDiscreteStable_iff {D : ℕ} (β piStarVal dPdrho : ℝ) (u : Fin D → ℝ) :
    IsDDQ3DDiscreteStable β piStarVal dPdrho u ↔
      ∀ k : Fin D → ℝ, IsDDQ3DDiscreteStableAt β piStarVal dPdrho u k := Iff.rfl

/-- Single wave-vector discrete spectral stability on $\mathrm{D}2\mathrm{Q}9$. -/
abbrev IsD2Q9DiscreteStableAt (β piStarVal dPdrho : ℝ) (u k : Fin 2 → ℝ) : Prop :=
  IsDDQ3DDiscreteStableAt β piStarVal dPdrho u k

/-- All-Knudsen discrete spectral stability on $\mathrm{D}2\mathrm{Q}9$. -/
abbrev IsD2Q9DiscreteStable (β piStarVal dPdrho : ℝ) (u : Fin 2 → ℝ) : Prop :=
  IsDDQ3DDiscreteStable β piStarVal dPdrho u

/-! ### 3. Intertwining eigenvalue inheritance, marginal projection, and $u^{\mathrm{max}}$ -/

private theorem aeval_charpoly_eq_zero_of_right_intertwine
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {L : Matrix m n ℂ} {R : Matrix n m ℂ} {G_big : Matrix n n ℂ} {G_small : Matrix m m ℂ}
    (hLR : L * R = 1) (hint : G_big * R = R * G_small) {z : ℂ}
    (hz : Polynomial.aeval z G_small.charpoly = 0) :
    Polynomial.aeval z G_big.charpoly = 0 := by
  rw [Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly] at hz ⊢
  obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨R.mulVec w, ?_, ?_⟩
  · intro hv0
    have hw0 : L.mulVec (R.mulVec w) = 0 := by rw [hv0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec] at hw0; exact hw_ne hw0
  · have hcomm : (Matrix.scalar n z - G_big) * R = R * (Matrix.scalar m z - G_small) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hint]; congr 1; ext i j
      rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        mul_comm]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hw_zero, Matrix.mulVec_zero]

private theorem aeval_charpoly_eq_zero_of_left_intertwine
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {P : Matrix m n ℂ} {R : Matrix n m ℂ} {G_big : Matrix n n ℂ} {G_small : Matrix m m ℂ}
    (hPR : P * R = 1) (hint : P * G_big = G_small * P) {z : ℂ}
    (hz : Polynomial.aeval z G_small.charpoly = 0) :
    Polynomial.aeval z G_big.charpoly = 0 := by
  have hLR : R.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hPR, Matrix.transpose_one]
  have hintT : G_big.transpose * P.transpose = P.transpose * G_small.transpose := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hint]
  rw [← Matrix.charpoly_transpose G_big]; rw [← Matrix.charpoly_transpose G_small] at hz
  exact aeval_charpoly_eq_zero_of_right_intertwine hLR hintT hz

/-- Coordinate marginal projection $P_\alpha : \mathbb{C}^{\mathrm{VelDD}\,D} \to
\mathbb{C}^{\mathrm{Vel1D}}$ summing over the fiber $i_\alpha = \sigma$. -/
def ddq3dMarginalProj {D : ℕ} (α : Fin D) : Matrix Vel1D (VelDD D) ℂ :=
  Matrix.of fun σ i ↦ if i α = σ then 1 else 0
theorem ddq3dMarginalProj_def {D : ℕ} (α : Fin D) :
    ddq3dMarginalProj α = Matrix.of fun σ i ↦ if i α = σ then 1 else 0 := by rfl
@[simp] theorem ddq3dMarginalProj_apply {D : ℕ} (α : Fin D) (σ : Vel1D) (i : VelDD D) :
    ddq3dMarginalProj α σ i = if i α = σ then 1 else 0 := by rfl

/-- Right-inverse coordinate section $R_\alpha : \mathbb{C}^{\mathrm{Vel1D}} \to
\mathbb{C}^{\mathrm{VelDD}\,D}$ supported on transverse rest velocities. -/
def ddq3dMarginalSection {D : ℕ} (α : Fin D) : Matrix (VelDD D) Vel1D ℂ :=
  Matrix.of fun i τ ↦ if i = Function.update (fun _ : Fin D ↦ Vel1D.zero) α τ then 1 else 0
theorem ddq3dMarginalSection_def {D : ℕ} (α : Fin D) :
    ddq3dMarginalSection α = Matrix.of fun i τ ↦
      if i = Function.update (fun _ : Fin D ↦ Vel1D.zero) α τ then 1 else 0 := by rfl
@[simp] theorem ddq3dMarginalSection_apply {D : ℕ} (α : Fin D) (i : VelDD D) (τ : Vel1D) :
    ddq3dMarginalSection α i τ =
      if i = Function.update (fun _ : Fin D ↦ Vel1D.zero) α τ then 1 else 0 := by rfl

/-- `ddq3dMarginalSection α` is a right inverse to `ddq3dMarginalProj α`. -/
theorem ddq3dMarginalProj_mul_section {D : ℕ} (α : Fin D) :
    ddq3dMarginalProj α * ddq3dMarginalSection α = 1 := by
  ext σ τ; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [ddq3dMarginalProj_apply, ddq3dMarginalSection_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.update_self]
  by_cases h : σ = τ; · subst h; simp
  · simp [h, Ne.symm h]

private theorem sum_fiber_prod_psiTriplet {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    (α : Fin D) (σ : Vel1D) :
    (∑ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) *
        ∏ θ : Fin D, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))) =
      psiTriplet σ (u α) (eqDiagPressure piStarVal (u α)) := by
  let w : Fin D → Vel1D → ℝ := fun θ τ ↦
    (if θ = α then if τ = σ then 1 else 0 else 1) *
      psiTriplet τ (u θ) (eqDiagPressure piStarVal (u θ))
  have hterm : ∀ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) *
      (∏ θ : Fin D, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))) =
      ∏ θ : Fin D, w θ (i θ) := fun i ↦ by
    rw [Finset.prod_mul_distrib]; congr 1
    rw [Fintype.prod_eq_single α (fun θ hθ ↦ by simp [hθ])]; simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum w, Fintype.prod_eq_single α]
  · simp [w]
  · intro θ hθ; simp [w, hθ]

private theorem sum_fiber_mul_prod_erase {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    (α γ : Fin D) (σ : Vel1D) {h : Vel1D → ℝ} (hsum : (∑ τ : Vel1D, h τ) = 0) :
    (∑ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) *
        (h (i γ) * ∏ θ ∈ Finset.univ.erase γ,
          psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ)))) =
      if γ = α then h σ else 0 := by
  let w : Fin D → Vel1D → ℝ := fun θ τ ↦
    (if θ = α then if τ = σ then 1 else 0 else 1) *
      (if θ = γ then h τ else psiTriplet τ (u θ) (eqDiagPressure piStarVal (u θ)))
  have hterm : ∀ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) *
      (h (i γ) * ∏ θ ∈ Finset.univ.erase γ,
        psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))) =
      ∏ θ : Fin D, w θ (i θ) := fun i ↦ by
    rw [Finset.prod_mul_distrib]; congr 1
    · rw [Fintype.prod_eq_single α (fun θ hθ ↦ by simp [hθ])]; simp
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ γ)]
      simp only [↓reduceIte]; congr 1
      refine Finset.prod_congr rfl fun θ hθ ↦ ?_
      have hne : θ ≠ γ := (Finset.mem_erase.mp hθ).1
      simp [hne]
  simp_rw [hterm]; rw [← Fintype.prod_sum w]
  by_cases hγα : γ = α
  · subst hγα; rw [Fintype.prod_eq_single γ]
    · simp [w]
    · intro θ hθ; simp [w, hθ]
  · simp only [hγα, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ γ) (by simpa [w, hγα] using hsum)

/-- Exact marginal intertwining theorem: along any coordinate axis $\alpha$ and axis-aligned
wave-vector $\bm{k} = k_\alpha \bm{e}_\alpha$, `ddq3dMarginalProj α` intertwines
`ddq3dAmplificationMatrix` with `d1q3AmplificationMatrix` at speeds $u_\alpha \pm \varsigma_\rho$.
-/
theorem marginalProj_mul_ddq3dAmplificationMatrix {D : ℕ} (β piStarVal ςρ : ℝ)
    (u : Fin D → ℝ) (α : Fin D) (kα : ℝ) :
    ddq3dMarginalProj α *
        ddq3dAmplificationMatrix β piStarVal (ςρ ^ 2) u (Pi.single α kα : Fin D → ℝ) =
      d1q3AmplificationMatrix β (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) kα *
        ddq3dMarginalProj α := by
  let P_real : Matrix Vel1D (VelDD D) ℝ := Matrix.of fun σ i ↦ if i α = σ then 1 else 0
  have hP_map : P_real.map (algebraMap ℝ ℂ) = ddq3dMarginalProj α := by
    ext σ i; simp only [P_real, Matrix.map_apply, Matrix.of_apply, ddq3dMarginalProj_apply]
    split_ifs <;> simp
  have hJ : P_real * ddq3dEqJacobian piStarVal (ςρ ^ 2) u =
      d1q3EqJacobian (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) * P_real := by
    ext σ l; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hrhs : (∑ τ : Vel1D,
        d1q3EqJacobian (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) σ τ * P_real τ l) =
        d1q3EqJacobianRhoCoeff (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) σ +
          d1q3EqJacobianMomCoeff (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) σ *
            vel1DVal (l α) := by simp [P_real, d1q3EqJacobian_apply]
    rw [hrhs]
    simp only [P_real, Matrix.of_apply, ddq3dEqJacobian_apply, mul_add, Finset.sum_add_distrib]
    have hmom : (∑ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) *
        ∑ γ : Fin D, ddq3dEqJacobianMomCoeff piStarVal u i γ * velCoord l γ) =
        psiTripletDerivVel σ (u α) * vel1DVal (l α) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      have hγ : ∀ γ : Fin D, (∑ i : VelDD D,
          (if i α = σ then (1 : ℝ) else 0) * ddq3dEqJacobianMomCoeff piStarVal u i γ *
            velCoord l γ) =
          (if γ = α then psiTripletDerivVel σ (u α) else 0) * velCoord l γ := fun γ ↦ by
        rw [← Finset.sum_mul]
        simp_rw [ddq3dEqJacobianMomCoeff_def]
        rw [sum_fiber_mul_prod_erase piStarVal u α γ σ (sum_psiTripletDerivVel (u γ))]
        split_ifs with h <;> simp [h]
      simp_rw [hγ]; simp [velCoord_apply]
    have hrho : (∑ i : VelDD D,
        (if i α = σ then (1 : ℝ) else 0) * ddq3dEqJacobianRhoCoeff piStarVal (ςρ ^ 2) u i) =
        psiTriplet σ (u α) (eqDiagPressure piStarVal (u α)) +
          (-u α * psiTripletDerivVel σ (u α) + (ςρ ^ 2 - piStarVal) * psiTripletDerivPi σ) := by
      simp only [ddq3dEqJacobianRhoCoeff_def, mul_add, Finset.sum_add_distrib,
        sum_fiber_prod_psiTriplet]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hγ : ∀ γ : Fin D, (∑ i : VelDD D, (if i α = σ then (1 : ℝ) else 0) *
          ((-u γ * psiTripletDerivVel (i γ) (u γ) +
              (ςρ ^ 2 - piStarVal) * psiTripletDerivPi (i γ)) *
            ∏ θ ∈ Finset.univ.erase γ, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ)))) =
          if γ = α then -u α * psiTripletDerivVel σ (u α) +
            (ςρ ^ 2 - piStarVal) * psiTripletDerivPi σ else 0 := fun γ ↦ by
        have h0 : (∑ τ : Vel1D, (-u γ * psiTripletDerivVel τ (u γ) +
            (ςρ ^ 2 - piStarVal) * psiTripletDerivPi τ)) = 0 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_psiTripletDerivVel,
            sum_psiTripletDerivPi, mul_zero, add_zero]
        rw [sum_fiber_mul_prod_erase piStarVal u α γ σ h0]
        split_ifs with h <;> [subst h; skip] <;> rfl
      simp_rw [hγ]; simp
    rw [hrho, hmom]
    cases σ <;> simp only [psiTriplet_neg, psiTriplet_zero, psiTriplet_pos, eqDiagPressure_def,
      psiTripletDerivVel_neg, psiTripletDerivVel_zero, psiTripletDerivVel_pos,
      psiTripletDerivPi_neg, psiTripletDerivPi_zero, psiTripletDerivPi_pos,
      d1q3EqJacobianRhoCoeff_def, d1q3EqJacobianMomCoeff_def, hydroModePlus_def,
      hydroModeMinus_def] <;> ring
  have hC : P_real * ddq3dCollisionMatrix β piStarVal (ςρ ^ 2) u =
      d1q3CollisionMatrix β (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) * P_real := by
    rw [ddq3dCollisionMatrix_def, d1q3CollisionMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hJ]
  have hC_map : ddq3dMarginalProj α *
      (ddq3dCollisionMatrix β piStarVal (ςρ ^ 2) u).map (algebraMap ℝ ℂ) =
      (d1q3CollisionMatrix β (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ)).map
        (algebraMap ℝ ℂ) * ddq3dMarginalProj α := by
    rw [← hP_map, ← Matrix.map_mul, hC, Matrix.map_mul]
  have hS : ddq3dMarginalProj α * ddq3dStreamingDiag (Pi.single α kα : Fin D → ℝ) =
      d1q3StreamingDiag kα * ddq3dMarginalProj α := by
    ext σ i
    rw [ddq3dStreamingDiag_def, d1q3StreamingDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
      ddq3dMarginalProj_apply]
    have hsum : (∑ θ : Fin D, (Pi.single α kα : Fin D → ℝ) θ * velCoord i θ) =
        kα * vel1DVal (i α) := by
      rw [Fintype.sum_eq_single α]
      · simp [velCoord_apply]
      · intro θ hθ; simp [Pi.single_eq_of_ne hθ]
    rw [hsum]; split_ifs with hi
    · rw [hi]; ring
    · simp
  rw [ddq3dAmplificationMatrix_def, d1q3AmplificationMatrix_def, ← Matrix.mul_assoc, hS,
    Matrix.mul_assoc, hC_map, Matrix.mul_assoc]

/-- Marginal spectral stability inheritance: discrete stability on $\mathrm{D}D\mathrm{Q}3^D$
implies discrete stability of the one-dimensional $\mathrm{D}1\mathrm{Q}3$ system with speeds
$u_\alpha \pm \varsigma_\rho$ along every coordinate axis $\alpha$. -/
theorem isD1Q3DiscreteStable_of_isDDQ3DDiscreteStable {D : ℕ} {β piStarVal ςρ : ℝ}
    {u : Fin D → ℝ} (h : IsDDQ3DDiscreteStable β piStarVal (ςρ ^ 2) u) (α : Fin D) :
    IsD1Q3DiscreteStable β (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) := by
  rw [isD1Q3DiscreteStable_iff]; intro kα; rw [isD1Q3DiscreteStableAt_def]; intro z hz
  exact h (Pi.single α kα) z (aeval_charpoly_eq_zero_of_left_intertwine
    (ddq3dMarginalProj_mul_section α)
    (marginalProj_mul_ddq3dAmplificationMatrix β piStarVal ςρ u α kα) hz)

/-- In dimension $D = 1$, `ddq3dMarginalSection 0` is also a left inverse to
`ddq3dMarginalProj 0`. -/
theorem ddq3dMarginalSection_mul_proj_dim1 :
    ddq3dMarginalSection (0 : Fin 1) * ddq3dMarginalProj (0 : Fin 1) = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [ddq3dMarginalSection_apply, ddq3dMarginalProj_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hj : Function.update (fun _ : Fin 1 ↦ Vel1D.zero) 0 (j 0) = j := by
    ext α; rw [Subsingleton.elim α 0]; simp
  rw [hj]

/-- One-dimensional equivalence between `IsDDQ3DDiscreteStable (D := 1)` and `IsD1Q3DiscreteStable`:
when $\varsigma_\rho^2 = d_P$, the $3^1 \times 3^1$ operator on $\mathrm{D}1\mathrm{Q}3^1$ is
isomorphic to `d1q3AmplificationMatrix` via `ddq3dMarginalProj 0`. -/
theorem isDDQ3DDiscreteStable_dim1_iff {β piStarVal dPdrho ςρ : ℝ}
    (hsq : ςρ ^ 2 = dPdrho) (u : ℝ) :
    IsDDQ3DDiscreteStable (D := 1) β piStarVal dPdrho (fun _ ↦ u) ↔
      IsD1Q3DiscreteStable β (hydroModePlus u ςρ) (hydroModeMinus u ςρ) := by
  subst hsq
  refine ⟨fun h ↦ isD1Q3DiscreteStable_of_isDDQ3DDiscreteStable h 0, fun h k z hz ↦ ?_⟩
  have hk : k = Pi.single 0 (k 0) := by ext α; rw [Subsingleton.elim α 0]; simp
  rw [hk] at hz
  have hint := marginalProj_mul_ddq3dAmplificationMatrix β piStarVal ςρ (fun _ : Fin 1 ↦ u) 0 (k 0)
  have hRG : ddq3dMarginalSection (0 : Fin 1) *
      d1q3AmplificationMatrix β (hydroModePlus u ςρ) (hydroModeMinus u ςρ) (k 0) =
      ddq3dAmplificationMatrix β piStarVal (ςρ ^ 2) (fun _ : Fin 1 ↦ u) (Pi.single 0 (k 0)) *
        ddq3dMarginalSection (0 : Fin 1) := by
    calc ddq3dMarginalSection (0 : Fin 1) *
          d1q3AmplificationMatrix β (hydroModePlus u ςρ) (hydroModeMinus u ςρ) (k 0)
        = ddq3dMarginalSection (0 : Fin 1) *
            (d1q3AmplificationMatrix β (hydroModePlus u ςρ) (hydroModeMinus u ςρ) (k 0) *
              (ddq3dMarginalProj (0 : Fin 1) * ddq3dMarginalSection (0 : Fin 1))) := by
          rw [ddq3dMarginalProj_mul_section, Matrix.mul_one]
      _ = ddq3dMarginalSection (0 : Fin 1) *
            (d1q3AmplificationMatrix β (hydroModePlus u ςρ) (hydroModeMinus u ςρ) (k 0) *
              ddq3dMarginalProj (0 : Fin 1)) * ddq3dMarginalSection (0 : Fin 1) := by
          simp only [Matrix.mul_assoc]
      _ = (ddq3dMarginalSection (0 : Fin 1) * ddq3dMarginalProj (0 : Fin 1)) *
            ddq3dAmplificationMatrix β piStarVal (ςρ ^ 2) (fun _ : Fin 1 ↦ u)
              (Pi.single 0 (k 0)) * ddq3dMarginalSection (0 : Fin 1) := by
          rw [← hint]; simp only [Matrix.mul_assoc]
      _ = ddq3dAmplificationMatrix β piStarVal (ςρ ^ 2) (fun _ : Fin 1 ↦ u)
            (Pi.single 0 (k 0)) * ddq3dMarginalSection (0 : Fin 1) := by
          rw [ddq3dMarginalSection_mul_proj_dim1, Matrix.one_mul]
  have hk := (isD1Q3DiscreteStable_iff _ _ _).mp h (k 0)
  rw [isD1Q3DiscreteStableAt_def] at hk
  exact hk z (aeval_charpoly_eq_zero_of_left_intertwine ddq3dMarginalSection_mul_proj_dim1 hRG hz)

/-- Specialization of the all-Knudsen $\mathrm{D}1\mathrm{Q}3$ stability equivalence to a hyperbolic
equation of state $\pi^*(\rho)$ via the $\sqrt{\cdot}$-free conservative 1D amplification operator
`IsDDQ3DDiscreteStable (D := 1)`. -/
theorem isD1Q3DiscreteStable_eos_iff_isHydroModeBounded {β : ℝ} {piStar : ℝ → ℝ} {ρ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hhyp : IsHyperbolicEOSAt piStar ρ) (u : ℝ) :
    IsDDQ3DDiscreteStable (D := 1) β (piStar ρ) (deriv (thermoPressure piStar) ρ) (fun _ ↦ u) ↔
      IsHydroModeBounded (hydroModePlus u (eosSoundSpeed piStar ρ))
        (hydroModeMinus u (eosSoundSpeed piStar ρ)) := by
  rw [isDDQ3DDiscreteStable_dim1_iff (eosSoundSpeed_sq hhyp),
    isD1Q3DiscreteStable_iff_isHydroModeBounded hβ0 hβ1
      (hydroModeMinus_le_hydroModePlus (eosSoundSpeed_nonneg piStar ρ))]

/-- Flow-velocity characterization $|u| \le \min(\varsigma_\rho, 1 - \varsigma_\rho)$ of
all-Knudsen 1D discrete stability for a hyperbolic equation of state $\pi^*(\rho)$. -/
theorem isD1Q3DiscreteStable_eos_iff_abs_vel_le {β : ℝ} {piStar : ℝ → ℝ} {ρ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hhyp : IsHyperbolicEOSAt piStar ρ) (u : ℝ) :
    IsDDQ3DDiscreteStable (D := 1) β (piStar ρ) (deriv (thermoPressure piStar) ρ) (fun _ ↦ u) ↔
      |u| ≤ min (eosSoundSpeed piStar ρ) (1 - eosSoundSpeed piStar ρ) := by
  rw [isD1Q3DiscreteStable_eos_iff_isHydroModeBounded hβ0 hβ1 hhyp,
    isHydroModeBounded_hydroModes_iff_abs_le_min]

/-- For a strictly hyperbolic state $\partial_\rho(\rho\pi^*)(\rho) > 0$ and $0 < \beta < 1$,
all-Knudsen 1D discrete stability is equivalent to $\mathcal{R}^\pm \ge 0$. -/
theorem isD1Q3DiscreteStable_eos_iff_attenuationRates_nonneg {β : ℝ} {piStar : ℝ → ℝ} {ρ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcs : 0 < deriv (thermoPressure piStar) ρ) (u : ℝ) :
    IsDDQ3DDiscreteStable (D := 1) β (piStar ρ) (deriv (thermoPressure piStar) ρ) (fun _ ↦ u) ↔
      0 ≤ attenuationRatePlus latticeSoundSpeed (hydroModePlus u (eosSoundSpeed piStar ρ))
            (hydroModeMinus u (eosSoundSpeed piStar ρ)) ∧
        0 ≤ attenuationRateMinus latticeSoundSpeed (hydroModePlus u (eosSoundSpeed piStar ρ))
            (hydroModeMinus u (eosSoundSpeed piStar ρ)) := by
  have hhyp : IsHyperbolicEOSAt piStar ρ := (isHyperbolicEOSAt_iff _ _).mpr
    ⟨by by_contra hnd; exact hcs.ne' (deriv_zero_of_not_differentiableAt hnd), hcs.le⟩
  have hpos : 0 < eosSoundSpeed piStar ρ := by
    rw [eosSoundSpeed_def]; exact Real.sqrt_pos.mpr hcs
  rw [isDDQ3DDiscreteStable_dim1_iff (eosSoundSpeed_sq hhyp)]
  exact isD1Q3DiscreteStable_iff_attenuationRates_nonneg hβ0 hβ1
    (hydroModeMinus_lt_hydroModePlus hpos)

/-- Higher-dimensional necessity of the eigen-mode bound: for $0 < \beta < 1$ and
$\varsigma_\rho \ge 0$, discrete stability on $\mathrm{D}D\mathrm{Q}3^D$ implies
`IsHydroModeBounded (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ)` for every $\alpha$. -/
theorem isHydroModeBounded_of_isDDQ3DDiscreteStable {D : ℕ} {β piStarVal ςρ : ℝ} {u : Fin D → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hςρ : 0 ≤ ςρ)
    (h : IsDDQ3DDiscreteStable β piStarVal (ςρ ^ 2) u) (α : Fin D) :
    IsHydroModeBounded (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) :=
  (isD1Q3DiscreteStable_iff_isHydroModeBounded hβ0 hβ1 (hydroModeMinus_le_hydroModePlus hςρ)).mp
    (isD1Q3DiscreteStable_of_isDDQ3DDiscreteStable h α)

/-- Two-dimensional $\mathrm{D}2\mathrm{Q}9$ necessity of the eigen-mode bound along both axes. -/
theorem isHydroModeBounded_of_isD2Q9DiscreteStable {β piStarVal ςρ : ℝ} {u : Fin 2 → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hςρ : 0 ≤ ςρ)
    (h : IsD2Q9DiscreteStable β piStarVal (ςρ ^ 2) u) (α : Fin 2) :
    IsHydroModeBounded (hydroModePlus (u α) ςρ) (hydroModeMinus (u α) ςρ) :=
  isHydroModeBounded_of_isDDQ3DDiscreteStable hβ0 hβ1 hςρ h α

/-- Unconditional supersonic instability for $D \ge 1$, $0 < \beta < 1$, and $\varsigma_\rho > 1$.
-/
theorem not_isDDQ3DDiscreteStable_of_one_lt_soundSpeed {D : ℕ} [Nonempty (Fin D)]
    {β piStarVal ςρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hςρ : 1 < ςρ) (u : Fin D → ℝ) :
    ¬ IsDDQ3DDiscreteStable β piStarVal (ςρ ^ 2) u := fun hst ↦ by
  obtain ⟨α⟩ := ‹Nonempty (Fin D)›
  exact not_isHydroModeBounded_hydroModes_of_one_lt hςρ (u α)
    (isHydroModeBounded_of_isDDQ3DDiscreteStable hβ0 hβ1 (by linarith) hst α)

/-- For $0 < \beta < 1$ and $\varsigma_\rho \ge 1$, discrete stability forces $\bm{u} = \bm{0}$. -/
theorem vel_eq_zero_of_isDDQ3DDiscreteStable_of_one_le_soundSpeed {D : ℕ} {β piStarVal ςρ : ℝ}
    {u : Fin D → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hςρ : 1 ≤ ςρ)
    (hst : IsDDQ3DDiscreteStable β piStarVal (ςρ ^ 2) u) : u = 0 := by
  ext α
  have hbnd := (isHydroModeBounded_hydroModes_iff_abs_le_min (u α) ςρ).mp
    (isHydroModeBounded_of_isDDQ3DDiscreteStable hβ0 hβ1 (by linarith) hst α)
  exact abs_eq_zero.mp (le_antisymm (le_trans hbnd (le_trans (min_le_right _ _) (by linarith)))
    (abs_nonneg _))

/-- Universal maximum flow speed $u^{\mathrm{max}} = 1 - 1 / \sqrt{3}$ at the lattice speed of
sound $\varsigma = 1 / \sqrt{3}$. -/
noncomputable def uMaxLattice : ℝ := 1 - 1 / Real.sqrt 3

theorem uMaxLattice_def : uMaxLattice = 1 - 1 / Real.sqrt 3 := by rfl

/-- Identity $u^{\mathrm{max}} = 1 - \varsigma$ relating `uMaxLattice` to `latticeSoundSpeed`. -/
theorem uMaxLattice_eq_one_sub_latticeSoundSpeed : uMaxLattice = 1 - latticeSoundSpeed := by
  rw [uMaxLattice_def, latticeSoundSpeed_def]

/-- Rational enclosure $0.4226 < u^{\mathrm{max}} < 0.4227$ for `uMaxLattice`. -/
theorem uMaxLattice_bounds : 0.4226 < uMaxLattice ∧ uMaxLattice < 0.4227 := by
  rw [uMaxLattice_eq_one_sub_latticeSoundSpeed]
  exact ⟨maxVelocityAtLatticeSoundSpeed_bounds.2.1, maxVelocityAtLatticeSoundSpeed_bounds.2.2⟩

/-- Universal flow-speed ceiling: whenever $0 < \beta < 1$ and $\varsigma_\rho \ge \varsigma$,
discrete linear stability on $\mathrm{D}D\mathrm{Q}3^D$ implies $|u_\alpha| \le u^{\mathrm{max}}$
for every coordinate $\alpha$. -/
theorem abs_vel_le_uMaxLattice_of_isDDQ3DDiscreteStable {D : ℕ} {β piStarVal ςρ : ℝ}
    {u : Fin D → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hςρ : latticeSoundSpeed ≤ ςρ)
    (hst : IsDDQ3DDiscreteStable β piStarVal (ςρ ^ 2) u) (α : Fin D) :
    |u α| ≤ uMaxLattice := by
  have hbnd := (isHydroModeBounded_hydroModes_iff_abs_le_min (u α) ςρ).mp
    (isHydroModeBounded_of_isDDQ3DDiscreteStable hβ0 hβ1 (le_trans latticeSoundSpeed_pos.le hςρ)
      hst α)
  rw [uMaxLattice_eq_one_sub_latticeSoundSpeed]
  exact le_trans hbnd (le_trans (min_le_right _ _) (by linarith))

/-! ### 4. Discrete transverse shear block and necessity of $\pi^* \ge 0$ in $D \ge 2$ -/

/-- Reduced $3 \times 3$ transverse shear collision matrix on `Vel1D`. -/
noncomputable def ddq3dShearCollisionMatrix (β piStarVal uα : ℝ) : Matrix Vel1D Vel1D ℝ :=
  Matrix.of fun σ τ ↦
    (1 - 2 * β) * (if σ = τ then 1 else 0) + 2 * β * psiTriplet σ uα (eqDiagPressure piStarVal uα)
theorem ddq3dShearCollisionMatrix_def (β piStarVal uα : ℝ) :
    ddq3dShearCollisionMatrix β piStarVal uα = Matrix.of fun σ τ ↦
      (1 - 2 * β) * (if σ = τ then 1 else 0) +
        2 * β * psiTriplet σ uα (eqDiagPressure piStarVal uα) := by rfl
@[simp] theorem ddq3dShearCollisionMatrix_apply (β piStarVal uα : ℝ) (σ τ : Vel1D) :
    ddq3dShearCollisionMatrix β piStarVal uα σ τ =
      (1 - 2 * β) * (if σ = τ then 1 else 0) +
        2 * β * psiTriplet σ uα (eqDiagPressure piStarVal uα) := by rfl

/-- Reduced $3 \times 3$ discrete transverse shear amplification matrix on `Vel1D`. -/
noncomputable def ddq3dShearMatrix (β piStarVal uα kα : ℝ) : Matrix Vel1D Vel1D ℂ :=
  d1q3StreamingDiag kα * (ddq3dShearCollisionMatrix β piStarVal uα).map (algebraMap ℝ ℂ)
theorem ddq3dShearMatrix_def (β piStarVal uα kα : ℝ) :
    ddq3dShearMatrix β piStarVal uα kα =
      d1q3StreamingDiag kα * (ddq3dShearCollisionMatrix β piStarVal uα).map (algebraMap ℝ ℂ) :=
  by rfl

/-- Right-intertwining transverse shear lift $R_{\mathrm{shear}} : \mathbb{C}^{\mathrm{Vel1D}} \to
\mathbb{C}^{\mathrm{VelDD}\,D}$ for distinct axes $\alpha \neq \gamma$. -/
noncomputable def ddq3dShearLift {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    (α γ : Fin D) : Matrix (VelDD D) Vel1D ℂ :=
  (Matrix.of fun (i : VelDD D) (τ : Vel1D) ↦
    if i α = τ then psiTripletDerivVel (i γ) (u γ) *
      ∏ θ ∈ (Finset.univ.erase α).erase γ, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))
    else 0).map (algebraMap ℝ ℂ)
theorem ddq3dShearLift_def {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ) (α γ : Fin D) :
    ddq3dShearLift piStarVal u α γ = (Matrix.of fun (i : VelDD D) (τ : Vel1D) ↦
      if i α = τ then psiTripletDerivVel (i γ) (u γ) *
        ∏ θ ∈ (Finset.univ.erase α).erase γ, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))
      else 0).map (algebraMap ℝ ℂ) := by rfl

/-- Left-inverse transverse momentum projection $L_{\mathrm{shear}} :
\mathbb{C}^{\mathrm{VelDD}\,D} \to \mathbb{C}^{\mathrm{Vel1D}}$. -/
noncomputable def ddq3dShearLeftInv {D : ℕ} (α γ : Fin D) : Matrix Vel1D (VelDD D) ℂ :=
  (Matrix.of fun (σ : Vel1D) (i : VelDD D) ↦
    if i α = σ then velCoord i γ else 0).map (algebraMap ℝ ℂ)
theorem ddq3dShearLeftInv_def {D : ℕ} (α γ : Fin D) :
    ddq3dShearLeftInv α γ = (Matrix.of fun (σ : Vel1D) (i : VelDD D) ↦
      if i α = σ then velCoord i γ else 0).map (algebraMap ℝ ℂ) := by rfl

private theorem sum_shearLift_weighted {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    {α γ : Fin D} (hαγ : α ≠ γ) (τ : Vel1D) (g : Fin D → Vel1D → ℝ) :
    (∑ i : VelDD D, (∏ θ : Fin D, g θ (i θ)) *
        (if i α = τ then psiTripletDerivVel (i γ) (u γ) *
          ∏ θ ∈ (Finset.univ.erase α).erase γ,
            psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))
        else 0)) =
      (g α τ) * (∑ σ : Vel1D, g γ σ * psiTripletDerivVel σ (u γ)) *
        ∏ θ ∈ (Finset.univ.erase α).erase γ,
          ∑ σ : Vel1D, g θ σ * psiTriplet σ (u θ) (eqDiagPressure piStarVal (u θ)) := by
  let w : Fin D → Vel1D → ℝ := fun θ σ ↦ g θ σ *
    if θ = α then (if σ = τ then 1 else 0)
    else if θ = γ then psiTripletDerivVel σ (u γ)
    else psiTriplet σ (u θ) (eqDiagPressure piStarVal (u θ))
  have hγ_mem : γ ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαγ.symm, Finset.mem_univ γ⟩
  have hterm : ∀ i : VelDD D, (∏ θ : Fin D, g θ (i θ)) *
      (if i α = τ then psiTripletDerivVel (i γ) (u γ) *
        ∏ θ ∈ (Finset.univ.erase α).erase γ, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))
      else 0) = ∏ θ : Fin D, w θ (i θ) := fun i ↦ by
    dsimp [w]; rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
      ← Finset.mul_prod_erase (Finset.univ.erase α) _ hγ_mem]
    simp only [↓reduceIte, hαγ.symm]
    have hrest : (∏ θ ∈ (Finset.univ.erase α).erase γ,
        if θ = α then if i θ = τ then (1 : ℝ) else 0
        else if θ = γ then psiTripletDerivVel (i θ) (u γ)
        else psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))) =
        ∏ θ ∈ (Finset.univ.erase α).erase γ,
          psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ)) := by
      refine Finset.prod_congr rfl fun θ hθ ↦ ?_
      rcases Finset.mem_erase.mp hθ with ⟨hθγ, hθ'⟩
      rcases Finset.mem_erase.mp hθ' with ⟨hθα, -⟩
      simp [hθα, hθγ]
    rw [hrest]; split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum w, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
    ← Finset.mul_prod_erase (Finset.univ.erase α) _ hγ_mem, ← mul_assoc]
  refine congr_arg₂ _ (congr_arg₂ _ (by simp [w]) (by simp [w, hαγ.symm])) ?_
  refine Finset.prod_congr rfl fun θ hθ ↦ ?_
  rcases Finset.mem_erase.mp hθ with ⟨hθγ, hθ'⟩
  rcases Finset.mem_erase.mp hθ' with ⟨hθα, -⟩
  simp [w, hθα, hθγ]

/-- For $\alpha \neq \gamma$, `ddq3dShearLeftInv α γ` is a left inverse to `ddq3dShearLift`. -/
theorem ddq3dShearLeftInv_mul_lift {D : ℕ} (piStarVal : ℝ) (u : Fin D → ℝ)
    {α γ : Fin D} (hαγ : α ≠ γ) :
    ddq3dShearLeftInv α γ * ddq3dShearLift piStarVal u α γ = 1 := by
  rw [ddq3dShearLeftInv_def, ddq3dShearLift_def, ← Matrix.map_mul,
    ← Matrix.map_one (algebraMap ℝ ℂ) (by simp) (by simp)]
  congr 1; ext σ τ; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.of_apply]
  let g : Fin D → Vel1D → ℝ := fun θ ν ↦
    (if θ = α then if ν = σ then 1 else 0 else 1) * (if θ = γ then vel1DVal ν else 1)
  have hlhs : ∀ i : VelDD D, (if i α = σ then velCoord i γ else 0) = ∏ θ : Fin D, g θ (i θ) :=
    fun i ↦ by
      dsimp [g]; rw [Finset.prod_mul_distrib, Fintype.prod_eq_single α (fun θ hθ ↦ by simp [hθ]),
        Fintype.prod_eq_single γ (fun θ hθ ↦ by simp [hθ])]
      simp only [↓reduceIte, velCoord_apply]; split_ifs <;> ring
  simp_rw [hlhs]; rw [sum_shearLift_weighted piStarVal u hαγ τ g]
  have hgrest : (∏ θ ∈ (Finset.univ.erase α).erase γ,
      ∑ ν : Vel1D, g θ ν * psiTriplet ν (u θ) (eqDiagPressure piStarVal (u θ))) = 1 := by
    refine Finset.prod_eq_one fun θ hθ ↦ ?_
    rcases Finset.mem_erase.mp hθ with ⟨hθγ, hθ'⟩
    rcases Finset.mem_erase.mp hθ' with ⟨hθα, -⟩
    simp [g, hθα, hθγ]
  rw [show g α τ = if τ = σ then 1 else 0 by simp [g, hαγ],
    show (∑ ν : Vel1D, g γ ν * psiTripletDerivVel ν (u γ)) = 1 by simp [g, hαγ.symm],
    hgrest, mul_one, mul_one]
  by_cases h : σ = τ
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Exact right-intertwining identity for the discrete transverse shear block along
$\bm{k} = k_\alpha \bm{e}_\alpha$ for distinct axes $\alpha \neq \gamma$. -/
theorem ddq3dAmplificationMatrix_mul_shearLift {D : ℕ} (β piStarVal dPdrho : ℝ)
    (u : Fin D → ℝ) {α γ : Fin D} (hαγ : α ≠ γ) (kα : ℝ) :
    ddq3dAmplificationMatrix β piStarVal dPdrho u (Pi.single α kα : Fin D → ℝ) *
        ddq3dShearLift piStarVal u α γ =
      ddq3dShearLift piStarVal u α γ * ddq3dShearMatrix β piStarVal (u α) kα := by
  let R_real : Matrix (VelDD D) Vel1D ℝ := Matrix.of fun i τ ↦
    if i α = τ then psiTripletDerivVel (i γ) (u γ) *
      ∏ θ ∈ (Finset.univ.erase α).erase γ, psiTriplet (i θ) (u θ) (eqDiagPressure piStarVal (u θ))
    else 0
  let J_shear : Matrix Vel1D Vel1D ℝ := Matrix.of fun σ _ ↦
    psiTriplet σ (u α) (eqDiagPressure piStarVal (u α))
  have hsum_zero : ∀ τ : Vel1D, (∑ l : VelDD D, R_real l τ) = 0 := fun τ ↦ by
    have h1 := sum_shearLift_weighted piStarVal u hαγ τ (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.prod_const_one, one_mul, sum_psiTripletDerivVel, mul_zero, zero_mul] at h1
    simpa [R_real] using h1
  have hsum_vel : ∀ (δ : Fin D) (τ : Vel1D),
      (∑ l : VelDD D, velCoord l δ * R_real l τ) = if δ = γ then 1 else 0 := fun δ τ ↦ by
    let g : Fin D → Vel1D → ℝ := fun θ ν ↦ if θ = δ then vel1DVal ν else 1
    have hl : ∀ l : VelDD D, velCoord l δ = ∏ θ : Fin D, g θ (l θ) := fun l ↦ by
      rw [Fintype.prod_eq_single δ (fun θ hθ ↦ by simp [g, hθ])]; simp [g, velCoord_apply]
    simp_rw [hl, R_real, Matrix.of_apply]
    rw [sum_shearLift_weighted piStarVal u hαγ τ g]
    by_cases hδγ : δ = γ
    · subst hδγ
      simp only [↓reduceIte, g, hαγ, one_mul, sum_vel1DVal_mul_psiTripletDerivVel]
      refine Finset.prod_eq_one fun θ hθ ↦ ?_
      simp [(Finset.mem_erase.mp hθ).1]
    · simp only [hδγ, ↓reduceIte]
      rw [show (∑ σ : Vel1D, g γ σ * psiTripletDerivVel σ (u γ)) = 0 by simp [g, Ne.symm hδγ],
        mul_zero, zero_mul]
  have hJR : ddq3dEqJacobian piStarVal dPdrho u * R_real = R_real * J_shear := by
    ext i τ; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [ddq3dEqJacobian_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_zero τ, mul_zero, zero_add]
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum_vel]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (∑ σ : Vel1D, R_real i σ * J_shear σ τ) =
        R_real i (i α) * psiTriplet (i α) (u α) (eqDiagPressure piStarVal (u α)) by
      simp [R_real, J_shear], ddq3dEqJacobianMomCoeff_def]
    simp only [R_real, Matrix.of_apply, ↓reduceIte]
    have hα_mem : α ∈ Finset.univ.erase γ := Finset.mem_erase.mpr ⟨hαγ, Finset.mem_univ α⟩
    have herase : (Finset.univ.erase γ).erase α = (Finset.univ.erase α).erase γ := by
      ext θ; simp [and_comm]
    rw [← Finset.mul_prod_erase (Finset.univ.erase γ) _ hα_mem, herase]; ring
  have hCR : ddq3dCollisionMatrix β piStarVal dPdrho u * R_real =
      R_real * ddq3dShearCollisionMatrix β piStarVal (u α) := by
    have hsplit : ddq3dShearCollisionMatrix β piStarVal (u α) =
        (1 - 2 * β) • (1 : Matrix Vel1D Vel1D ℝ) + (2 * β) • J_shear := by
      ext σ τ; simp [ddq3dShearCollisionMatrix_apply, J_shear, Matrix.one_apply]
    rw [ddq3dCollisionMatrix_def, hsplit, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hJR]
  have hCR_map : (ddq3dCollisionMatrix β piStarVal dPdrho u).map (algebraMap ℝ ℂ) *
      ddq3dShearLift piStarVal u α γ =
      ddq3dShearLift piStarVal u α γ *
        (ddq3dShearCollisionMatrix β piStarVal (u α)).map (algebraMap ℝ ℂ) := by
    rw [ddq3dShearLift_def, ← Matrix.map_mul, hCR, Matrix.map_mul]
  have hSR : ddq3dStreamingDiag (Pi.single α kα : Fin D → ℝ) * ddq3dShearLift piStarVal u α γ =
      ddq3dShearLift piStarVal u α γ * d1q3StreamingDiag kα := by
    ext i τ
    rw [ddq3dStreamingDiag_def, d1q3StreamingDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      ddq3dShearLift_def]
    simp only [Matrix.map_apply, Matrix.of_apply]
    have hsum : (∑ θ : Fin D, (Pi.single α kα : Fin D → ℝ) θ * velCoord i θ) =
        kα * vel1DVal (i α) := by
      rw [Fintype.sum_eq_single α]
      · simp [velCoord_apply]
      · intro θ hθ; simp [Pi.single_eq_of_ne hθ]
    rw [hsum]; split_ifs with hi
    · rw [hi]; ring
    · simp
  rw [ddq3dAmplificationMatrix_def, ddq3dShearMatrix_def, Matrix.mul_assoc, hCR_map,
    ← Matrix.mul_assoc, hSR, Matrix.mul_assoc]

private def vel1DEquivFin3Shear : Vel1D ≃ Fin 3 where
  toFun | .neg => 0 | .zero => 1 | .pos => 2
  invFun | ⟨0, _⟩ => .neg | ⟨1, _⟩ => .zero | ⟨2, _⟩ => .pos
  left_inv σ := by cases σ <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- Quadratic coefficient $a_2$ of `(ddq3dShearMatrix β piStarVal uα k).charpoly`. -/
noncomputable def ddq3dShearCharpolyA2 (β piStarVal uα k : ℝ) : ℂ :=
  let P := eqDiagPressure piStarVal uα
  Complex.I * ((2 * β * uα * Real.sin k : ℝ) : ℂ) -
    (((1 - 2 * β) * (1 + 2 * Real.cos k) + 2 * β * (1 - P + P * Real.cos k) : ℝ) : ℂ)

theorem ddq3dShearCharpolyA2_def (β piStarVal uα k : ℝ) :
    ddq3dShearCharpolyA2 β piStarVal uα k =
      let P := eqDiagPressure piStarVal uα
      Complex.I * ((2 * β * uα * Real.sin k : ℝ) : ℂ) -
        (((1 - 2 * β) * (1 + 2 * Real.cos k) + 2 * β * (1 - P + P * Real.cos k) : ℝ) : ℂ) :=
  by rfl

/-- Linear coefficient $a_1$ of `(ddq3dShearMatrix β piStarVal uα k).charpoly`. -/
noncomputable def ddq3dShearCharpolyA1 (β piStarVal uα k : ℝ) : ℂ :=
  let P := eqDiagPressure piStarVal uα; let lam := 1 - 2 * β
  ((lam * (lam * (1 + 2 * Real.cos k) + 2 * β * (P + (2 - P) * Real.cos k)) : ℝ) : ℂ) -
    Complex.I * ((lam * 2 * β * uα * Real.sin k : ℝ) : ℂ)

theorem ddq3dShearCharpolyA1_def (β piStarVal uα k : ℝ) :
    ddq3dShearCharpolyA1 β piStarVal uα k =
      let P := eqDiagPressure piStarVal uα; let lam := 1 - 2 * β
      ((lam * (lam * (1 + 2 * Real.cos k) + 2 * β * (P + (2 - P) * Real.cos k)) : ℝ) : ℂ) -
        Complex.I * ((lam * 2 * β * uα * Real.sin k : ℝ) : ℂ) :=
  by rfl

/-- Constant coefficient $a_0 = -(1 - 2\beta)^2$ of `(ddq3dShearMatrix β piStarVal uα k).charpoly`.
-/
noncomputable def ddq3dShearCharpolyA0 (β : ℝ) : ℂ := ((-(1 - 2 * β) ^ 2 : ℝ) : ℂ)

theorem ddq3dShearCharpolyA0_def (β : ℝ) :
    ddq3dShearCharpolyA0 β = ((-(1 - 2 * β) ^ 2 : ℝ) : ℂ) := by rfl

/-- Explicit monic cubic expansion of `(ddq3dShearMatrix β piStarVal uα k).charpoly`. -/
theorem ddq3dShearMatrix_charpoly (β piStarVal uα k : ℝ) :
    (ddq3dShearMatrix β piStarVal uα k).charpoly =
      Polynomial.X ^ 3 +
        Polynomial.C (ddq3dShearCharpolyA2 β piStarVal uα k) * Polynomial.X ^ 2 +
        Polynomial.C (ddq3dShearCharpolyA1 β piStarVal uα k) * Polynomial.X +
        Polynomial.C (ddq3dShearCharpolyA0 β) := by
  set M := ddq3dShearMatrix β piStarVal uα k
  rw [← Matrix.charpoly_reindex vel1DEquivFin3Shear M, Matrix.charpoly, Matrix.det_fin_three,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide),
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide),
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide)]
  apply Polynomial.funext; intro z
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Matrix.reindex_apply,
    Matrix.submatrix_apply, show vel1DEquivFin3Shear.symm 0 = .neg from rfl,
    show vel1DEquivFin3Shear.symm 1 = .zero from rfl,
    show vel1DEquivFin3Shear.symm 2 = .pos from rfl]
  have hM : ∀ σ τ : Vel1D, M σ τ = Complex.exp (-Complex.I * ((k * vel1DVal σ : ℝ) : ℂ)) *
      ((ddq3dShearCollisionMatrix β piStarVal uα σ τ : ℝ) : ℂ) := fun σ τ ↦ by
    simp only [M, ddq3dShearMatrix_def, d1q3StreamingDiag_def, Matrix.diagonal_mul,
      Matrix.map_apply]; rfl
  have hexp_neg : Complex.exp (-Complex.I * ((k * vel1DVal .neg : ℝ) : ℂ)) =
      (Real.cos k : ℂ) + Complex.I * (Real.sin k : ℂ) := by
    rw [vel1DVal_neg, show -Complex.I * ((k * (-1) : ℝ) : ℂ) = (k : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_zero : Complex.exp (-Complex.I * ((k * vel1DVal .zero : ℝ) : ℂ)) = 1 := by
    rw [vel1DVal_zero]; simp
  have hexp_pos : Complex.exp (-Complex.I * ((k * vel1DVal .pos : ℝ) : ℂ)) =
      (Real.cos k : ℂ) - Complex.I * (Real.sin k : ℂ) := by
    rw [vel1DVal_pos, show -Complex.I * ((k * 1 : ℝ) : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  simp only [hM, hexp_neg, hexp_zero, hexp_pos, ddq3dShearCollisionMatrix_apply,
    psiTriplet_neg, psiTriplet_zero, psiTriplet_pos, eqDiagPressure_def,
    ddq3dShearCharpolyA2, ddq3dShearCharpolyA1, ddq3dShearCharpolyA0]
  simp only [show (Vel1D.neg = Vel1D.zero) = False by decide,
    show (Vel1D.neg = Vel1D.pos) = False by decide,
    show (Vel1D.zero = Vel1D.neg) = False by decide,
    show (Vel1D.zero = Vel1D.pos) = False by decide,
    show (Vel1D.pos = Vel1D.neg) = False by decide,
    show (Vel1D.pos = Vel1D.zero) = False by decide, ↓reduceIte]
  have hpyth : Real.sin k ^ 2 = 1 - Real.cos k ^ 2 := Real.sin_sq k
  apply Complex.ext
  · simp only [pow_two, pow_three, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linear_combination
      ((1 - 2 * β) * ((1 - 2 * β + 2 * β * (piStarVal + uα ^ 2)) * z.re - (1 - 2 * β))) * hpyth
  · simp only [pow_two, pow_three, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    linear_combination
      ((1 - 2 * β) * (1 - 2 * β + 2 * β * (piStarVal + uα ^ 2)) * z.im) * hpyth

private noncomputable def shearSchurMinor3Poly (β piStarVal uα w : ℝ) : ℝ :=
  let cosk := 1 - 2 * w; let sink2 := 4 * w * (1 - w)
  let lam := 1 - 2 * β; let P := piStarVal + uα ^ 2; let a0 := -lam ^ 2
  let a2_re := -(lam * (1 + 2 * cosk) + 2 * β * (1 - P + P * cosk))
  let a1_re := lam * (lam * (1 + 2 * cosk) + 2 * β * (P + (2 - P) * cosk))
  let b2 := 1 - a0 ^ 2; let b1_re := a2_re - a0 * a1_re; let b0_re := a1_re - a0 * a2_re
  let b1_im_c := 2 * β * uα * (1 + lam ^ 3); let b0_im_c := -2 * β * uα * lam * (1 + lam)
  let m2 := b2 ^ 2 - (b0_re ^ 2 + b0_im_c ^ 2 * sink2)
  let z_re := b2 * b1_re - (b0_re * b1_re + b0_im_c * b1_im_c * sink2)
  let z_im_c := b2 * b1_im_c - (b0_im_c * b1_re - b0_re * b1_im_c)
  m2 ^ 2 - (z_re ^ 2 + z_im_c ^ 2 * sink2)

private theorem shearSchurMinor3_eq_poly (β piStarVal uα k : ℝ) :
    let b₂ := complexCubicSchurB2 (ddq3dShearCharpolyA0 β)
    let b₁ := complexCubicSchurB1 (ddq3dShearCharpolyA2 β piStarVal uα k)
      (ddq3dShearCharpolyA1 β piStarVal uα k) (ddq3dShearCharpolyA0 β)
    let b₀ := complexCubicSchurB0 (ddq3dShearCharpolyA2 β piStarVal uα k)
      (ddq3dShearCharpolyA1 β piStarVal uα k) (ddq3dShearCharpolyA0 β)
    (b₂ ^ 2 - ‖b₀‖ ^ 2) ^ 2 - ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ ^ 2 =
      shearSchurMinor3Poly β piStarVal uα (Real.sin (k / 2) ^ 2) := by
  dsimp only [shearSchurMinor3Poly]
  rw [complexCubicSchurB2_def, complexCubicSchurB1_def, complexCubicSchurB0_def,
    ddq3dShearCharpolyA2, ddq3dShearCharpolyA1, ddq3dShearCharpolyA0, eqDiagPressure_def]
  have hcos : Real.cos k = 1 - 2 * Real.sin (k / 2) ^ 2 := by
    conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.cos_two_mul]
    rw [Real.sin_sq]; ring
  have hsin2 : Real.sin k * Real.sin k =
      4 * Real.sin (k / 2) ^ 2 * (1 - Real.sin (k / 2) ^ 2) := by
    have hs : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by
      conv_lhs => rw [show k = 2 * (k / 2) by ring, Real.sin_two_mul]
    rw [hs]; linear_combination (4 * Real.sin (k / 2) ^ 2) * Real.cos_sq' (k / 2)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos]
  generalize Real.sin (k / 2) ^ 2 = w, Real.sin k = sk at hsin2 ⊢
  let lam := 1 - 2 * β; let P := piStarVal + uα ^ 2; let a0 := -lam ^ 2
  let a2_re := -(lam * (1 + 2 * (1 - 2 * w)) + 2 * β * (1 - P + P * (1 - 2 * w)))
  let a1_re := lam * (lam * (1 + 2 * (1 - 2 * w)) + 2 * β * (P + (2 - P) * (1 - 2 * w)))
  let b2 := 1 - a0 ^ 2; let b1_re := a2_re - a0 * a1_re; let b0_re := a1_re - a0 * a2_re
  let b1_im_c := 2 * β * uα * (1 + lam ^ 3); let b0_im_c := -2 * β * uα * lam * (1 + lam)
  let z_im_c := b2 * b1_im_c - (b0_im_c * b1_re - b0_re * b1_im_c)
  linear_combination
    ((-2 * (b2 ^ 2 - b0_re ^ 2) * b0_im_c ^ 2 + b0_im_c ^ 4 * (sk * sk + 4 * w * (1 - w)) +
        2 * (b2 * b1_re - b0_re * b1_re) * b0_im_c * b1_im_c -
        (b0_im_c * b1_im_c) ^ 2 * (sk * sk + 4 * w * (1 - w)) - z_im_c ^ 2) * hsin2)

private theorem shearSchurMinor3Poly_zero (β piStarVal uα : ℝ) :
    shearSchurMinor3Poly β piStarVal uα 0 = 0 := by dsimp [shearSchurMinor3Poly]; ring

private theorem hasDerivAt_shearSchurMinor3Poly_zero (β piStarVal uα : ℝ) :
    HasDerivAt (shearSchurMinor3Poly β piStarVal uα)
      (65536 * β ^ 8 * (1 - β) ^ 6 * (1 + (1 - 2 * β) ^ 2) * piStarVal) 0 := by
  let lam := 1 - 2 * β; let P := piStarVal + uα ^ 2; let a0 := -lam ^ 2; let b2 := 1 - a0 ^ 2
  let b1_im_c := 2 * β * uα * (1 + lam ^ 3); let b0_im_c := -2 * β * uα * lam * (1 + lam)
  have hcosk : HasDerivAt (fun w : ℝ ↦ 1 - 2 * w) (-2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      ((hasDerivAt_id' 0).const_mul 2)).congr_deriv (by ring)
  have hsink2 : HasDerivAt (fun w : ℝ ↦ 4 * w * (1 - w)) 4 0 :=
    (((hasDerivAt_id' 0).const_mul 4).fun_mul
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' 0))).congr_deriv (by ring)
  have ha2 := ((((hcosk.const_mul 2).const_add 1).const_mul lam).fun_add
    (((hcosk.const_mul P).const_add (1 - P)).const_mul (2 * β))).fun_neg
  have ha1 := ((((hcosk.const_mul 2).const_add 1).const_mul lam).fun_add
    (((hcosk.const_mul (2 - P)).const_add P).const_mul (2 * β))).const_mul lam
  have hb1 := ha2.fun_sub (ha1.const_mul a0); have hb0 := ha1.fun_sub (ha2.const_mul a0)
  have hm2 := (hasDerivAt_const (0 : ℝ) (b2 ^ 2)).fun_sub
    ((hb0.fun_pow 2).fun_add (hsink2.const_mul (b0_im_c ^ 2)))
  have hz_re := (hb1.const_mul b2).fun_sub
    ((hb0.fun_mul hb1).fun_add (hsink2.const_mul (b0_im_c * b1_im_c)))
  have hz_im := (hasDerivAt_const (0 : ℝ) (b2 * b1_im_c)).fun_sub
    ((hb1.const_mul b0_im_c).fun_sub (hb0.const_mul b1_im_c))
  have htot := (hm2.fun_pow 2).fun_sub
    ((hz_re.fun_pow 2).fun_add ((hz_im.fun_pow 2).fun_mul hsink2))
  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    dsimp [shearSchurMinor3Poly, lam, P, a0, b2, b1_im_c, b0_im_c]; ring)).congr_deriv
    (by dsimp [lam, P, a0, b2, b1_im_c, b0_im_c]; ring)

/-- Discrete pressure-positivity necessity in dimensions $D \ge 2$: for $0 < \beta < 1$, if
$D \ge 2$ and `IsDDQ3DDiscreteStable β piStarVal dPdrho u` holds, then $\pi^* \ge 0$. -/
theorem piStar_nonneg_of_isDDQ3DDiscreteStable {D : ℕ} {β piStarVal dPdrho : ℝ} {u : Fin D → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : ∃ α γ : Fin D, α ≠ γ)
    (hst : IsDDQ3DDiscreteStable β piStarVal dPdrho u) : 0 ≤ piStarVal := by
  obtain ⟨α, γ, hαγ⟩ := hD
  have hshear_stable : ∀ k : ℝ, ∀ z : ℂ,
      z ^ 3 + ddq3dShearCharpolyA2 β piStarVal (u α) k * z ^ 2 +
        ddq3dShearCharpolyA1 β piStarVal (u α) k * z + ddq3dShearCharpolyA0 β = 0 → ‖z‖ ≤ 1 := by
    intro k z hroot
    have hz : Polynomial.aeval z (ddq3dShearMatrix β piStarVal (u α) k).charpoly = 0 := by
      rw [ddq3dShearMatrix_charpoly]; simpa using hroot
    exact hst (Pi.single α k) z (aeval_charpoly_eq_zero_of_right_intertwine
      (ddq3dShearLeftInv_mul_lift piStarVal u hαγ)
      (ddq3dAmplificationMatrix_mul_shearLift β piStarVal dPdrho u hαγ k) hz)
  let kn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let wn : ℕ → ℝ := fun n ↦ Real.sin (kn n / 2) ^ 2
  have hwn_pos : ∀ n : ℕ, 0 < wn n := fun n ↦ by
    dsimp [wn, kn]
    have hpos : (0 : ℝ) < (1 / ((n : ℝ) + 2)) / 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.two_le_pi]))
  have hkn_lim : Filter.Tendsto kn Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [kn, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1
  have hwn_lim : Filter.Tendsto wn Filter.atTop (nhds 0) := by
    have hk2 : Filter.Tendsto (fun n ↦ kn n / 2) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hkn_lim.mul_const (2 : ℝ)⁻¹
    simpa [wn] using ((Real.continuous_sin.tendsto 0).comp hk2).pow 2
  have hwn_ne : Filter.Tendsto wn Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within wn hwn_lim
      (Filter.Eventually.of_forall fun n ↦ (hwn_pos n).ne')
  have hslope := (hasDerivAt_shearSchurMinor3Poly_zero β piStarVal (u α)).tendsto_slope_zero.comp
    hwn_ne
  have hFn_nn : ∀ n : ℕ, 0 ≤ (wn n)⁻¹ •
      (shearSchurMinor3Poly β piStarVal (u α) (0 + wn n) -
        shearSchurMinor3Poly β piStarVal (u α) 0) := fun n ↦ by
    rw [zero_add, shearSchurMinor3Poly_zero, sub_zero, smul_eq_mul]
    obtain ⟨_, hb₀_le, hb₁_le⟩ :=
      complexCubic_schur_nonneg_of_forall_norm_le_one (hshear_stable (kn n))
    set b₂ := complexCubicSchurB2 (ddq3dShearCharpolyA0 β)
    set b₁ := complexCubicSchurB1 (ddq3dShearCharpolyA2 β piStarVal (u α) (kn n))
      (ddq3dShearCharpolyA1 β piStarVal (u α) (kn n)) (ddq3dShearCharpolyA0 β)
    set b₀ := complexCubicSchurB0 (ddq3dShearCharpolyA2 β piStarVal (u α) (kn n))
      (ddq3dShearCharpolyA1 β piStarVal (u α) (kn n)) (ddq3dShearCharpolyA0 β)
    have hm3_nn : 0 ≤ (b₂ ^ 2 - ‖b₀‖ ^ 2) ^ 2 - ‖(b₂ : ℂ) * b₁ - b₀ * star b₁‖ ^ 2 := by
      nlinarith [norm_nonneg b₀, norm_nonneg ((b₂ : ℂ) * b₁ - b₀ * star b₁)]
    rw [shearSchurMinor3_eq_poly] at hm3_nn
    exact mul_nonneg (inv_nonneg.mpr (hwn_pos n).le) hm3_nn
  have hL_nn : 0 ≤ 65536 * β ^ 8 * (1 - β) ^ 6 * (1 + (1 - 2 * β) ^ 2) * piStarVal :=
    ge_of_tendsto hslope (Filter.Eventually.of_forall hFn_nn)
  have h1_sub : 0 < 1 - β := sub_pos.mpr hβ1
  exact nonneg_of_mul_nonneg_right hL_nn (by positivity)

/-- Two-dimensional $\mathrm{D}2\mathrm{Q}9$ pressure-positivity necessity: for $0 < \beta < 1$,
all-Knudsen discrete stability on $\mathrm{D}2\mathrm{Q}9$ implies $\pi^* \ge 0$. -/
theorem piStar_nonneg_of_isD2Q9DiscreteStable {β piStarVal dPdrho : ℝ} {u : Fin 2 → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hst : IsD2Q9DiscreteStable β piStarVal dPdrho u) :
    0 ≤ piStarVal :=
  piStar_nonneg_of_isDDQ3DDiscreteStable hβ0 hβ1 ⟨0, 1, by decide⟩ hst

/-! ### 5. Checkerboard $(\pi, \pi)$ quotient and non-sufficiency on $\mathrm{D}2\mathrm{Q}9$ -/

/-- Parity predicate on $\mathrm{D}2\mathrm{Q}9$ velocities identifying the five velocities where
$(-1)^{c_{ix} + c_{iy}} = +1$. -/
def isEvenVel2D (i : VelDD 2) : Bool := (i 0 == .zero) == (i 1 == .zero)
theorem isEvenVel2D_def (i : VelDD 2) : isEvenVel2D i = ((i 0 == .zero) == (i 1 == .zero)) := by rfl

/-- Two-row parity sum matrix $P_{\mathrm{chk}} : \mathbb{C}^{\mathrm{VelDD}\,2} \to \mathbb{C}^2$
summing even-parity velocities in row $0$ and odd-parity velocities in row $1$. -/
def d2q9CheckerboardProj : Matrix (Fin 2) (VelDD 2) ℂ :=
  Matrix.of fun r i ↦ match r with
    | ⟨0, _⟩ => if isEvenVel2D i then 1 else 0
    | ⟨1, _⟩ => if isEvenVel2D i then 0 else 1
theorem d2q9CheckerboardProj_def :
    d2q9CheckerboardProj = Matrix.of fun r i ↦ match r with
      | ⟨0, _⟩ => if isEvenVel2D i then 1 else 0
      | ⟨1, _⟩ => if isEvenVel2D i then 0 else 1 := by rfl

/-- Right-inverse section $R_{\mathrm{chk}} : \mathbb{C}^2 \to \mathbb{C}^{\mathrm{VelDD}\,2}$
picking `(.zero, .zero)` for row $0$ and `(.pos, .zero)` for row $1$. -/
def d2q9CheckerboardSection : Matrix (VelDD 2) (Fin 2) ℂ :=
  Matrix.of fun i c ↦ match c with
    | ⟨0, _⟩ => if i = (fun _ : Fin 2 ↦ Vel1D.zero) then 1 else 0
    | ⟨1, _⟩ => if i = Function.update (fun _ : Fin 2 ↦ Vel1D.zero) 0 Vel1D.pos then 1 else 0
theorem d2q9CheckerboardSection_def :
    d2q9CheckerboardSection = Matrix.of fun i c ↦ match c with
      | ⟨0, _⟩ => if i = (fun _ : Fin 2 ↦ Vel1D.zero) then 1 else 0
      | ⟨1, _⟩ => if i = Function.update (fun _ : Fin 2 ↦ Vel1D.zero) 0 Vel1D.pos then 1 else 0 :=
  by rfl

/-- `d2q9CheckerboardSection` is a right inverse to `d2q9CheckerboardProj`. -/
theorem d2q9CheckerboardProj_mul_section :
    d2q9CheckerboardProj * d2q9CheckerboardSection = 1 := by
  ext ⟨r, hr⟩ ⟨c, hc⟩; rw [Matrix.mul_apply, Matrix.one_apply]
  interval_cases r <;> interval_cases c <;>
    simp [d2q9CheckerboardProj_def, d2q9CheckerboardSection_def, isEvenVel2D_def]

/-- Dimensionless checkerboard coupling parameter $A(\pi^*, d_P) = 2(1 - 2\pi^*) d_P + 2(\pi^*)^2$.
-/
def d2q9CheckerboardParam (piStarVal dPdrho : ℝ) : ℝ :=
  2 * (1 - 2 * piStarVal) * dPdrho + 2 * piStarVal ^ 2
theorem d2q9CheckerboardParam_def (piStarVal dPdrho : ℝ) :
    d2q9CheckerboardParam piStarVal dPdrho =
      2 * (1 - 2 * piStarVal) * dPdrho + 2 * piStarVal ^ 2 := by rfl

/-- Reduced $2 \times 2$ checkerboard amplification matrix at $\bm{k} = (\pi, \pi)$ and
$\bm{u} = \bm{0}$ on $\mathrm{D}2\mathrm{Q}9$. -/
noncomputable def d2q9CheckerboardMatrix (β A : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 - 2 * β * A : ℂ), (2 * β * (1 - A) : ℂ); (-2 * β * A : ℂ), (-1 + 2 * β * (1 - A) : ℂ)]
theorem d2q9CheckerboardMatrix_def (β A : ℝ) :
    d2q9CheckerboardMatrix β A =
      !![(1 - 2 * β * A : ℂ), (2 * β * (1 - A) : ℂ);
         (-2 * β * A : ℂ), (-1 + 2 * β * (1 - A) : ℂ)] := by rfl

private theorem sum_velDD2 {M : Type*} [AddCommMonoid M] (f : VelDD 2 → M) :
    (∑ i : VelDD 2, f i) = ∑ σ₀ : Vel1D, ∑ σ₁ : Vel1D,
      f (fun k : Fin 2 ↦ match k with | ⟨0, _⟩ => σ₀ | ⟨1, _⟩ => σ₁) := by
  let e : (Vel1D × Vel1D) ≃ VelDD 2 :=
    { toFun := fun p k ↦ match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      invFun := fun i ↦ (i 0, i 1), left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun i ↦ by ext ⟨k, hk⟩; interval_cases k <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]; rfl

private theorem streaming_pi_pi_apply (i : VelDD 2) :
    Complex.exp (-Complex.I * ((∑ α : Fin 2, Real.pi * velCoord i α : ℝ) : ℂ)) =
      if isEvenVel2D i then 1 else -1 := by
  rw [Fin.sum_univ_two, velCoord_apply, velCoord_apply, isEvenVel2D_def]
  have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have hmpi : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, hpi, inv_neg, inv_one]
  have hm2pi : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, h2pi, inv_one]
  cases i 0 <;> cases i 1 <;> simp only [vel1DVal_neg, vel1DVal_zero, vel1DVal_pos]
  · rw [show -Complex.I * ((Real.pi * (-1) + Real.pi * (-1) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, h2pi]; rfl
  · rw [show -Complex.I * ((Real.pi * (-1) + Real.pi * 0 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, hpi]; rfl
  · rw [show -Complex.I * ((Real.pi * (-1) + Real.pi * 1 : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]; rfl
  · rw [show -Complex.I * ((Real.pi * 0 + Real.pi * (-1) : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, hpi]; rfl
  · rw [show -Complex.I * ((Real.pi * 0 + Real.pi * 0 : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]; rfl
  · rw [show -Complex.I * ((Real.pi * 0 + Real.pi * 1 : ℝ) : ℂ) =
      -((Real.pi : ℂ) * Complex.I) by push_cast; ring, hmpi]; rfl
  · rw [show -Complex.I * ((Real.pi * 1 + Real.pi * (-1) : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]; rfl
  · rw [show -Complex.I * ((Real.pi * 1 + Real.pi * 0 : ℝ) : ℂ) =
      -((Real.pi : ℂ) * Complex.I) by push_cast; ring, hmpi]; rfl
  · rw [show -Complex.I * ((Real.pi * 1 + Real.pi * 1 : ℝ) : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring, hm2pi]; rfl

/-- Exact checkerboard intertwining identity on $\mathrm{D}2\mathrm{Q}9$ at $\bm{u} = \bm{0}$ and
$\bm{k} = (\pi, \pi)$. -/
theorem checkerboardProj_mul_d2q9AmplificationMatrix (β piStarVal dPdrho : ℝ) :
    d2q9CheckerboardProj *
        d2q9AmplificationMatrix β piStarVal dPdrho 0 (fun _ : Fin 2 ↦ Real.pi) =
      d2q9CheckerboardMatrix β (d2q9CheckerboardParam piStarVal dPdrho) *
        d2q9CheckerboardProj := by
  rw [d2q9AmplificationMatrix, ddq3dAmplificationMatrix_def, ddq3dStreamingDiag_def,
    ddq3dCollisionMatrix_def]
  let A := d2q9CheckerboardParam piStarVal dPdrho
  set J := ddq3dEqJacobian piStarVal dPdrho 0
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hJpar : ∀ (b : Bool) (l : VelDD 2),
      (∑ i : VelDD 2, (if isEvenVel2D i == b then (1 : ℝ) else 0) * J i l) =
      if b then 1 - A else A := fun b l ↦ by
    rw [sum_velDD2]
    cases b <;>
      simp only [J, sum_vel1D, isEvenVel2D_def, ddq3dEqJacobian_apply, ddq3dEqJacobianRhoCoeff_def,
        ddq3dEqJacobianMomCoeff_def, Fin.prod_univ_two, Fin.sum_univ_two, herase0, herase1,
        Finset.prod_singleton, Pi.zero_apply, eqDiagPressure_zero, psiTriplet_neg, psiTriplet_zero,
        psiTriplet_pos, psiTripletDerivVel_neg, psiTripletDerivVel_zero, psiTripletDerivVel_pos,
        psiTripletDerivPi_neg, psiTripletDerivPi_zero, psiTripletDerivPi_pos, A,
        d2q9CheckerboardParam_def] <;> norm_num <;> ring
  have hsplit : ∀ (b : Bool) (l : VelDD 2),
      (∑ x : VelDD 2, (if isEvenVel2D x == b then (1 : ℝ) else 0) *
        ((1 - 2 * β) * (if x = l then 1 else 0) + 2 * β * J x l)) =
      (1 - 2 * β) * (if isEvenVel2D l == b then 1 else 0) +
        2 * β * (if b then 1 - A else A) := fun b l ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    · simp [mul_ite, Finset.sum_ite_eq']
    · rw [← hJpar b l, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext ⟨r, hr⟩ l
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp_rw [Matrix.diagonal_mul, streaming_pi_pi_apply]
  simp only [d2q9CheckerboardProj_def, d2q9CheckerboardMatrix_def, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  interval_cases r
  · have hlhs : (∑ x : VelDD 2, (if isEvenVel2D x = true then (1 : ℂ) else 0) *
        ((if isEvenVel2D x = true then (1 : ℂ) else -1) *
          (algebraMap ℝ ℂ) ((1 - 2 * β) * (if x = l then 1 else 0) + 2 * β * J x l))) =
        ((∑ x : VelDD 2, (if isEvenVel2D x == true then (1 : ℝ) else 0) *
          ((1 - 2 * β) * (if x = l then 1 else 0) + 2 * β * J x l) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases isEvenVel2D x <;> by_cases hxl : x = l <;> simp [hxl]
    rw [hlhs, hsplit true l]
    cases isEvenVel2D l
    · simp [A]
    · simp [A]; ring
  · have hlhs : (∑ x : VelDD 2, (if isEvenVel2D x = true then (0 : ℂ) else 1) *
        ((if isEvenVel2D x = true then (1 : ℂ) else -1) *
          (algebraMap ℝ ℂ) ((1 - 2 * β) * (if x = l then 1 else 0) + 2 * β * J x l))) =
        (-((∑ x : VelDD 2, (if isEvenVel2D x == false then (1 : ℝ) else 0) *
          ((1 - 2 * β) * (if x = l then 1 else 0) + 2 * β * J x l) : ℝ)) : ℂ) := by
      push_cast; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases isEvenVel2D x <;> by_cases hxl : x = l <;> simp [hxl]
    rw [hlhs, hsplit false l]
    cases isEvenVel2D l
    · simp [A]; ring
    · simp [A]

/-- Explicit quadratic evaluation of `(d2q9CheckerboardMatrix β A).charpoly`. -/
theorem aeval_d2q9CheckerboardMatrix_charpoly (β A : ℝ) (z : ℂ) :
    Polynomial.aeval z (d2q9CheckerboardMatrix β A).charpoly =
      z ^ 2 - ((2 * β * (1 - 2 * A) : ℝ) : ℂ) * z - ((1 - 2 * β : ℝ) : ℂ) := by
  rw [Polynomial.coe_aeval_eq_eval, Matrix.eval_charpoly, Matrix.det_fin_two,
    d2q9CheckerboardMatrix_def]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

/-- Whenever $\beta > 0$ and $A > 1$, `d2q9CheckerboardMatrix β A` has a real eigenvalue $r < -1$.
-/
theorem exists_eigenvalue_lt_neg_one_d2q9CheckerboardMatrix {β A : ℝ}
    (hβ0 : 0 < β) (hA : 1 < A) :
    ∃ r : ℝ, r < -1 ∧ Polynomial.aeval (r : ℂ) (d2q9CheckerboardMatrix β A).charpoly = 0 := by
  let disc : ℝ := β ^ 2 * (1 - 2 * A) ^ 2 + 1 - 2 * β
  have hdiff : disc - (1 + β * (1 - 2 * A)) ^ 2 = 4 * β * (A - 1) := by dsimp [disc]; ring
  have h4β : 0 < 4 * β := by positivity
  have hgt_sq : (1 + β * (1 - 2 * A)) ^ 2 < disc := by linarith [mul_pos h4β (sub_pos.mpr hA)]
  have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg _) hgt_sq
  let r : ℝ := β * (1 - 2 * A) - Real.sqrt disc
  have hlt_sqrt : 1 + β * (1 - 2 * A) < Real.sqrt disc :=
    lt_of_le_of_lt (le_abs_self _)
      (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq)
  refine ⟨r, by dsimp [r]; linarith, ?_⟩
  rw [aeval_d2q9CheckerboardMatrix_charpoly]
  have hroot : r ^ 2 - 2 * β * (1 - 2 * A) * r - (1 - 2 * β) = 0 := by
    calc r ^ 2 - 2 * β * (1 - 2 * A) * r - (1 - 2 * β)
        = (r - β * (1 - 2 * A)) ^ 2 - disc := by dsimp [disc]; ring
      _ = (-Real.sqrt disc) ^ 2 - disc := by dsimp [r]; ring
      _ = 0 := by rw [neg_sq, Real.sq_sqrt hdisc_pos.le, sub_self]
  exact_mod_cast hroot

/-- Checkerboard discrete instability criterion on $\mathrm{D}2\mathrm{Q}9$: when $\beta > 0$ and
$A(\pi^*, d_P) > 1$, the resting state $\bm{u} = \bm{0}$ is discretely unstable. -/
theorem not_isD2Q9DiscreteStable_of_one_lt_checkerboardParam {β piStarVal dPdrho : ℝ}
    (hβ0 : 0 < β) (hA : 1 < d2q9CheckerboardParam piStarVal dPdrho) :
    ¬ IsD2Q9DiscreteStable β piStarVal dPdrho 0 := fun hst ↦ by
  obtain ⟨r, hr_lt, hr_root⟩ := exists_eigenvalue_lt_neg_one_d2q9CheckerboardMatrix hβ0 hA
  have hz_big := aeval_charpoly_eq_zero_of_left_intertwine d2q9CheckerboardProj_mul_section
    (checkerboardProj_mul_d2q9AmplificationMatrix β piStarVal dPdrho) hr_root
  have hnorm : ‖(r : ℂ)‖ ≤ 1 := hst (fun _ : Fin 2 ↦ Real.pi) (r : ℂ) hz_big
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hnorm
  linarith

/-- Non-sufficiency of the one-dimensional hydrodynamic stability condition on
$\mathrm{D}2\mathrm{Q}9$: at the subcritical liquid van der Waals state $R = 1$, $a = 1 / 49$,
$b = 2 / 21$, $T = \frac{3}{5} T_c$, $\rho = 83 / 10$, $\bm{u} = \bm{0}$, admissibility, positive
pressure, hyperbolicity ($0.72 < \varsigma_\rho < 0.74$), and coordinate-axis eigen-mode
boundedness all hold, yet `IsD2Q9DiscreteStable` fails for every $\beta \in (0, 1]$. -/
theorem d2q9_vdw_fig12_not_sufficient :
    let R : ℝ := 1
    let a : ℝ := 1 / 49
    let b : ℝ := 2 / 21
    let T : ℝ := (3 / 5) * vdwCritTemp R a b
    let ρ : ℝ := 83 / 10
    let piStar := vanDerWaalsPiStar R T a b
    let ςρ := eosSoundSpeed piStar ρ
    0 < ρ ∧ b * ρ < 1 ∧ 0 < piStar ρ ∧ IsHyperbolicEOSAt piStar ρ ∧
      (0.72 < ςρ ∧ ςρ < 0.74) ∧
      (∀ α : Fin 2, IsHydroModeBounded (hydroModePlus ((0 : Fin 2 → ℝ) α) ςρ)
        (hydroModeMinus ((0 : Fin 2 → ℝ) α) ςρ)) ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 →
        ¬ IsD2Q9DiscreteStable β (piStar ρ) (deriv (thermoPressure piStar) ρ) 0 := by
  dsimp only
  have hbρ : (1 : ℝ) - (2 / 21) * (83 / 10) ≠ 0 := by norm_num
  have hpi : vanDerWaalsPiStar 1 ((3 / 5) * vdwCritTemp 1 (1 / 49) (2 / 21)) (1 / 49) (2 / 21)
      (83 / 10) = 67 / 5390 := by rw [vanDerWaalsPiStar_def, vdwCritTemp_def]; norm_num
  have hdP : deriv (thermoPressure
      (vanDerWaalsPiStar 1 ((3 / 5) * vdwCritTemp 1 (1 / 49) (2 / 21)) (1 / 49) (2 / 21)))
      (83 / 10) = 15682 / 29645 := by
    rw [deriv_thermoPressure_vanDerWaals hbρ, vdwCritTemp_def]; norm_num
  have hcs_lo : 0.72 < eosSoundSpeed
      (vanDerWaalsPiStar 1 ((3 / 5) * vdwCritTemp 1 (1 / 49) (2 / 21)) (1 / 49) (2 / 21))
      (83 / 10) := by
    rw [eosSoundSpeed_def, hdP, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.72)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcs_hi : eosSoundSpeed
      (vanDerWaalsPiStar 1 ((3 / 5) * vdwCritTemp 1 (1 / 49) (2 / 21)) (1 / 49) (2 / 21))
      (83 / 10) < 0.74 := by
    rw [eosSoundSpeed_def, hdP, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.74)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by rw [hpi]; norm_num,
    (isHyperbolicEOSAt_iff _ _).mpr
      ⟨(hasDerivAt_thermoPressure_vanDerWaals hbρ).differentiableAt, by rw [hdP]; norm_num⟩,
    ⟨hcs_lo, hcs_hi⟩, ?_, ?_⟩
  · intro α; rw [isHydroModeBounded_hydroModes_iff_abs_le_min, Pi.zero_apply, abs_zero]
    exact le_min (by linarith) (by linarith)
  · intro β hβ0 _hβ1
    apply not_isD2Q9DiscreteStable_of_one_lt_checkerboardParam hβ0
    rw [hpi, hdP, d2q9CheckerboardParam_def]; norm_num

end Papers.arxiv_2503_07646
