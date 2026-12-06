module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Das, Mahatsab Mandal, "A Study on
   the Specialist Predator with the Allee Effect on the Prey", arXiv:2503.01250 (v1),
   https://arxiv.org/abs/2503.01250. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_01250.Defs

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Stability and Hopf Bifurcation Threshold for the Holling Type-I Model

This module formalizes Section 3.1 of Das and Mandal (`arXiv:2503.01250v1`), carrying out the
equilibrium classification, Jacobian linearization, boundary stability and discriminant analysis,
and interior stability and Hopf bifurcation threshold analysis for the non-dimensional Holling
type-I specialist predator-prey model with exponential Allee effect on the prey.

## Main declarations

* `Papers.arxiv_2503_01250.typeIVectorField_eqZero`,
  `Papers.arxiv_2503_01250.typeIVectorField_eqOne`,
  `Papers.arxiv_2503_01250.typeI_boundary_equilibria`,
  `Papers.arxiv_2503_01250.typeI_no_yAxis_equilibrium`,
  `Papers.arxiv_2503_01250.typeIVectorField_interiorEq`,
  `Papers.arxiv_2503_01250.typeI_interior_equilibrium_coords_pos_iff`,
  `Papers.arxiv_2503_01250.typeI_interior_equilibrium_iff`: complete classification of boundary
  equilibria $E_0 = (0, 0)$, $E_1 = (1, 0)$ and interior coexistence equilibrium
  $E^* = (x^*, y^*)$ (existing in the positive quadrant iff $d < \epsilon$).
* `Papers.arxiv_2503_01250.typeIJacobianE0`,
  `Papers.arxiv_2503_01250.typeIJacobianE1`,
  `Papers.arxiv_2503_01250.typeIJacobianInterior`: explicit $2 \times 2$ Jacobian matrices at
  $E_0$, $E_1$, and $E^*$, together with Fréchet differentiability
  (`hasFDerivAt_typeIVectorField_eqZero`, `hasFDerivAt_typeIVectorField_eqOne`,
  `hasFDerivAt_typeIVectorField_interiorEq`) and exact trace and determinant formulas.
* `Papers.arxiv_2503_01250.typeIJacobianE1_isHurwitzStable_iff`,
  `Papers.arxiv_2503_01250.typeI_eqOne_locallyExpStable`,
  `Papers.arxiv_2503_01250.typeI_eqOne_unstable`,
  `Papers.arxiv_2503_01250.typeIJacobianE1_discriminant_eq`,
  `Papers.arxiv_2503_01250.typeIJacobianE1_discriminant_nonneg`,
  `Papers.arxiv_2503_01250.typeIJacobianE1_discriminant_zero_iff`,
  `Papers.arxiv_2503_01250.typeIJacobianE1_printed_threshold_neg`,
  `Papers.arxiv_2503_01250.typeIJacobianE1_eigenvalues_real`: local exponential asymptotic
  stability of $E_1 = (1, 0)$ for $d > \epsilon$, saddle instability for $d < \epsilon$,
  nonnegative discriminant $(T(E_1))^2 - 4 D(E_1) = ((d - \epsilon) - (1 - e^{-a}))^2 \ge 0$,
  and unconditionally real eigenvalues of $J(E_1)$.
* `Papers.arxiv_2503_01250.typeIJacobianInterior_det_pos`,
  `Papers.arxiv_2503_01250.typeI_trace_zero_iff`,
  `Papers.arxiv_2503_01250.typeI_trace_neg_iff`,
  `Papers.arxiv_2503_01250.typeI_trace_pos_iff`,
  `Papers.arxiv_2503_01250.typeI_hopf_slope_cond_iff`,
  `Papers.arxiv_2503_01250.typeI_interior_locallyExpStable_of_half_le`,
  `Papers.arxiv_2503_01250.existsUnique_hopfThreshold`,
  `Papers.arxiv_2503_01250.typeI_existsUnique_hopfThreshold`: positivity of $D(E^*)$ for
  $d < \epsilon$, unconditional local exponential stability of $E^*$ for $1/2 \le d/\epsilon < 1$,
  and existence, uniqueness, stability exchange, purely imaginary eigenvalues
  $\pm i \sqrt{D(E^*)}$, and strict transversality at the Hopf threshold $a_H > 0$ for
  $0 < d/\epsilon < 1/2$.

## Source correspondence

* Section 3.1.1 (`Allee_effect_in_prey_arxiv.tex`, lines 174–193): boundary equilibria $E_0(0,0)$
  and $E_1(1,0)$, nonexistence of $(0, y_2)$ for $d > 0$, Jacobians $J(E_0)$ and $J(E_1)$, trace
  $T(E_1)$ and determinant $D(E_1)$, stability for $d > \epsilon$, saddle instability for
  $d < \epsilon$, and discriminant $(T(E_1))^2 - 4D(E_1) \ge 0$.
* Section 3.1.2 (`Allee_effect_in_prey_arxiv.tex`, lines 194–236): interior equilibrium
  $E^*(x^*, y^*)$, interior Jacobian $J(E^*(x^*, y^*))$, trace $T(E^*)$, determinant $D(E^*)$,
  transcendental Hopf equation $a_0(1 - d/\epsilon) = e^{a_0 d/\epsilon} - 1$, slope condition
  $d/\epsilon < 1/2$, and stability regime summary.

## Formalization Notes

* In Section 3.1.1 (`Allee_effect_in_prey_arxiv.tex`, line 192), the node-focus threshold where
  $T^2(E_1) = 4 D(E_1)$ is printed as $\tilde{a} = -\ln(1 + d - \epsilon)$ rather than
  $\tilde{a} = -\ln(1 + \epsilon - d)$, which arises from $d - \epsilon = 1 - e^{-a}$ (and for
  $d > \epsilon$ the printed expression $-\ln(1 + d - \epsilon)$ is strictly negative). Moreover,
  `typeIJacobianE1_discriminant_nonneg` and `typeIJacobianE1_eigenvalues_real` prove that
  $(T(E_1))^2 - 4D(E_1) \ge 0$ and all eigenvalues of $J(E_1)$ remain real for all
  $a, \epsilon, d > 0$, precluding any node-to-spiral transition on either side of $\tilde{a}$.
-/

public section

namespace Papers.arxiv_2503_01250

open Filter Matrix Polynomial Topology

/-! ### Section 3.1.1 & 3.1.2: Boundary and Interior Equilibria -/

/-- The origin $E_0 = (0, 0)$ is an equilibrium of the non-dimensional Holling type-I model. -/
theorem typeIVectorField_eqZero (p : TypeIParams) :
    typeIVectorField p eqZero = 0 := by
  ext i
  fin_cases i <;> simp

/-- The predator-free state $E_1 = (1, 0)$ is an equilibrium of the non-dimensional Holling
type-I model. -/
theorem typeIVectorField_eqOne (p : TypeIParams) :
    typeIVectorField p eqOne = 0 := by
  ext i
  fin_cases i <;> simp

/-- Classification of boundary equilibria on the nonnegative $x$-axis ($x \ge 0, y = 0$):
the only equilibria are $E_0 = (0, 0)$ and $E_1 = (1, 0)$. -/
theorem typeI_boundary_equilibria (p : TypeIParams) {z : Fin 2 → ℝ} (hx : 0 ≤ z 0) (hy : z 1 = 0) :
    typeIVectorField p z = 0 ↔ z = eqZero ∨ z = eqOne := by
  constructor
  · intro hz
    have h0 : z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 = 0 := by
      simpa using congrFun hz 0
    rw [hy, mul_zero, sub_zero] at h0
    by_cases hx0 : z 0 = 0
    · left
      ext i
      fin_cases i <;> simp [hx0, hy]
    · right
      have hxpos : 0 < z 0 := lt_of_le_of_ne hx (Ne.symm hx0)
      have hallee : alleeFunc p.a (z 0) ≠ 0 := (alleeFunc_pos p.a_pos hxpos).ne'
      have hmul : z 0 * alleeFunc p.a (z 0) ≠ 0 := mul_ne_zero hx0 hallee
      have hx1 : z 0 = 1 := by
        have hsub : 1 - z 0 = 0 := (mul_eq_zero.mp h0).resolve_left hmul
        linarith
      ext i
      fin_cases i <;> simp [hx1, hy]
  · rintro (rfl | rfl)
    · exact typeIVectorField_eqZero p
    · exact typeIVectorField_eqOne p

/-- Since $d > 0$, there is no predator-only equilibrium $(0, y_2)$ with $y_2 \ne 0$ on the
$y$-axis. -/
theorem typeI_no_yAxis_equilibrium (p : TypeIParams) (y : ℝ) :
    typeIVectorField p ![0, y] = 0 ↔ y = 0 := by
  constructor
  · intro hz
    have h1 : p.eps * 0 * y - p.d * y = 0 := by
      simpa using congrFun hz 1
    have hdy : p.d * y = 0 := by linarith
    exact (mul_eq_zero.mp hdy).resolve_left p.d_pos.ne'
  · rintro rfl
    have heq : (![0, 0] : Fin 2 → ℝ) = eqZero := by
      ext i
      fin_cases i <;> simp
    rw [heq]
    exact typeIVectorField_eqZero p

/-- The interior point $E^* = (x^*, y^*)$ is always an equilibrium of `typeIVectorField p`. -/
theorem typeIVectorField_interiorEq (p : TypeIParams) :
    typeIVectorField p p.interiorEq = 0 := by
  ext i
  fin_cases i
  · simp [TypeIParams.yStar_apply]
    ring
  · simp [TypeIParams.xStar_apply]
    field_simp [p.eps_pos.ne']
    ring

/-- The interior equilibrium coordinates $(x^*, y^*)$ lie in $(0, 1) \times (0, \infty)$ if and
only if $d < \epsilon$. -/
theorem typeI_interior_equilibrium_coords_pos_iff (p : TypeIParams) :
    (0 < p.xStar ∧ p.xStar < 1 ∧ 0 < p.yStar) ↔ p.d < p.eps := by
  have hxpos : 0 < p.xStar := by
    rw [TypeIParams.xStar_apply]
    exact div_pos p.d_pos p.eps_pos
  have hlt1 : p.xStar < 1 ↔ p.d < p.eps := by
    rw [TypeIParams.xStar_apply]
    exact div_lt_one p.eps_pos
  constructor
  · rintro ⟨_, hx1, _⟩
    exact hlt1.mp hx1
  · intro hd
    have hx1 : p.xStar < 1 := hlt1.mpr hd
    have hallee : 0 < alleeFunc p.a p.xStar := alleeFunc_pos p.a_pos hxpos
    refine ⟨hxpos, hx1, ?_⟩
    rw [TypeIParams.yStar_apply]
    exact mul_pos (sub_pos.mpr hx1) hallee

/-- Classification of interior equilibria in the open positive quadrant $x > 0, y > 0$:
an interior equilibrium exists if and only if $d < \epsilon$, in which case it is uniquely
$E^* = (x^*, y^*)$. -/
theorem typeI_interior_equilibrium_iff (p : TypeIParams) {z : Fin 2 → ℝ}
    (hx : 0 < z 0) (hy : 0 < z 1) :
    typeIVectorField p z = 0 ↔ p.d < p.eps ∧ z = p.interiorEq := by
  constructor
  · intro hz
    have h0 : z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 = 0 := by
      simpa using congrFun hz 0
    have h1 : p.eps * z 0 * z 1 - p.d * z 1 = 0 := by
      simpa using congrFun hz 1
    have hx_eq : z 0 = p.xStar := by
      have hfac : (p.eps * z 0 - p.d) * z 1 = 0 := by linarith
      have hepsx : p.eps * z 0 = p.d := by
        linarith [(mul_eq_zero.mp hfac).resolve_right hy.ne']
      rw [TypeIParams.xStar_apply, eq_div_iff p.eps_pos.ne', mul_comm]
      exact hepsx
    have hy_eq : z 1 = p.yStar := by
      have hfac : z 0 * (alleeFunc p.a (z 0) * (1 - z 0) - z 1) = 0 := by linarith
      have hy1 : z 1 = (1 - z 0) * alleeFunc p.a (z 0) := by
        linarith [(mul_eq_zero.mp hfac).resolve_left hx.ne']
      rw [hy1, hx_eq, TypeIParams.yStar_apply]
    have hz_eq : z = p.interiorEq := by
      ext i
      fin_cases i <;> simp [hx_eq, hy_eq]
    have hxStar_pos : 0 < p.xStar := hx_eq ▸ hx
    have hyStar_pos : 0 < p.yStar := hy_eq ▸ hy
    have hxStar_lt1 : p.xStar < 1 := by
      have hallee : 0 < alleeFunc p.a p.xStar := alleeFunc_pos p.a_pos hxStar_pos
      rw [TypeIParams.yStar_apply] at hyStar_pos
      have h1mx : 0 < 1 - p.xStar := pos_of_mul_pos_left hyStar_pos hallee.le
      linarith
    have hd : p.d < p.eps :=
      (typeI_interior_equilibrium_coords_pos_iff p).mp ⟨hxStar_pos, hxStar_lt1, hyStar_pos⟩
    exact ⟨hd, hz_eq⟩
  · rintro ⟨_, rfl⟩
    exact typeIVectorField_interiorEq p

/-! ### Section 3.1.1 & 3.1.2: Jacobian Matrices and Fréchet Derivatives -/

/-- Jacobian matrix $J(E_0)$ of the non-dimensional Holling type-I vector field at $E_0 = (0, 0)$
(Section 3.1.1, eq. 10). -/
noncomputable def typeIJacobianE0 (p : TypeIParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, -p.d]]

theorem typeIJacobianE0_def (p : TypeIParams) :
    typeIJacobianE0 p = Matrix.of ![![0, 0], ![0, -p.d]] := by rfl

/-- Jacobian matrix $J(E_1)$ of the non-dimensional Holling type-I vector field at $E_1 = (1, 0)$
(Section 3.1.1, eq. 11). -/
noncomputable def typeIJacobianE1 (p : TypeIParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(1 - Real.exp (-p.a)), -1], ![0, p.eps - p.d]]

theorem typeIJacobianE1_def (p : TypeIParams) :
    typeIJacobianE1 p = Matrix.of ![![-(1 - Real.exp (-p.a)), -1], ![0, p.eps - p.d]] := by rfl

/-- Jacobian matrix $J(E^*(x^*, y^*))$ of the non-dimensional Holling type-I vector field at the
interior fixed point $E^* = (x^*, y^*)$ (Section 3.1.2, eq. 13). -/
noncomputable def typeIJacobianInterior (p : TypeIParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p.xStar * (Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1), -p.xStar],
    ![p.eps * p.yStar, 0]]

theorem typeIJacobianInterior_def (p : TypeIParams) :
    typeIJacobianInterior p =
      Matrix.of
        ![![p.xStar * (Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1), -p.xStar],
          ![p.eps * p.yStar, 0]] := by rfl

private noncomputable def typeIJacobianAt (p : TypeIParams) (z : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 - 2 * z 0) * alleeFunc p.a (z 0) +
      z 0 * (1 - z 0) * (p.a * Real.exp (-p.a * z 0)) - z 1, -z 0],
    ![p.eps * z 1, p.eps * z 0 - p.d]]

private theorem hasFDerivAt_typeIVectorField (p : TypeIParams) (z : Fin 2 → ℝ) :
    HasFDerivAt (typeIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIJacobianAt p z).mulVecLin) z := by
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) proj0 z := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) proj1 z := proj1.hasFDerivAt
  have hallee : HasFDerivAt (fun w : Fin 2 → ℝ ↦ alleeFunc p.a (w 0))
      ((p.a * Real.exp (-p.a * z 0)) • proj0) z :=
    (hasDerivAt_alleeFunc p.a (z 0)).comp_hasFDerivAt z hp0
  have h1mx : HasFDerivAt (fun w : Fin 2 → ℝ ↦ 1 - w 0) (-proj0) z :=
    ((hasFDerivAt_const (1 : ℝ) z).fun_sub hp0).congr_fderiv (by ext; simp)
  have hxallee : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * alleeFunc p.a (w 0))
      (z 0 • ((p.a * Real.exp (-p.a * z 0)) • proj0) + alleeFunc p.a (z 0) • proj0) z :=
    hp0.mul hallee
  have hprod : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * alleeFunc p.a (w 0) * (1 - w 0))
      ((z 0 * alleeFunc p.a (z 0)) • (-proj0) +
        (1 - z 0) • (z 0 • ((p.a * Real.exp (-p.a * z 0)) • proj0) +
          alleeFunc p.a (z 0) • proj0)) z :=
    hxallee.mul h1mx
  have hxy : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * w 1) (z 0 • proj1 + z 1 • proj0) z :=
    hp0.mul hp1
  have hf0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ typeIVectorField p w 0)
      (((z 0 * alleeFunc p.a (z 0)) • (-proj0) +
        (1 - z 0) • (z 0 • ((p.a * Real.exp (-p.a * z 0)) • proj0) +
          alleeFunc p.a (z 0) • proj0)) - (z 0 • proj1 + z 1 • proj0)) z := by
    simpa only [typeIVectorField_apply_zero] using hprod.fun_sub hxy
  have hf1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ typeIVectorField p w 1)
      ((p.eps • (z 0 • proj1 + z 1 • proj0)) - p.d • proj1) z := by
    have hepsxy : HasFDerivAt (fun w : Fin 2 → ℝ ↦ p.eps * w 0 * w 1)
        (p.eps • (z 0 • proj1 + z 1 • proj0)) z := by
      simpa only [mul_assoc] using hxy.const_mul p.eps
    simpa only [typeIVectorField_apply_one] using hepsxy.fun_sub (hp1.const_mul p.d)
  have hpi : HasFDerivAt (typeIVectorField p)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => ((z 0 * alleeFunc p.a (z 0)) • (-proj0) +
            (1 - z 0) • (z 0 • ((p.a * Real.exp (-p.a * z 0)) • proj0) +
              alleeFunc p.a (z 0) • proj0)) - (z 0 • proj1 + z 1 • proj0)
        | 1 => (p.eps • (z 0 • proj1 + z 1 • proj0)) - p.d • proj1) z :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hf0; exact hf1]
  convert hpi using 1
  ext v i
  fin_cases i
  · simp [typeIJacobianAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, proj0, proj1]
    ring
  · simp [typeIJacobianAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, proj0, proj1]
    ring

/-- Fréchet derivative of `typeIVectorField p` at $E_0 = (0, 0)$ equals `typeIJacobianE0 p`. -/
theorem hasFDerivAt_typeIVectorField_eqZero (p : TypeIParams) :
    HasFDerivAt (typeIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIJacobianE0 p).mulVecLin) eqZero := by
  convert hasFDerivAt_typeIVectorField p eqZero using 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typeIJacobianE0, typeIJacobianAt]

/-- Fréchet derivative of `typeIVectorField p` at $E_1 = (1, 0)$ equals `typeIJacobianE1 p`. -/
theorem hasFDerivAt_typeIVectorField_eqOne (p : TypeIParams) :
    HasFDerivAt (typeIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIJacobianE1 p).mulVecLin) eqOne := by
  convert hasFDerivAt_typeIVectorField p eqOne using 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typeIJacobianE1, typeIJacobianAt, mul_one]; ring

/-- Fréchet derivative of `typeIVectorField p` at $E^* = (x^*, y^*)$ equals
`typeIJacobianInterior p`. -/
theorem hasFDerivAt_typeIVectorField_interiorEq (p : TypeIParams) :
    HasFDerivAt (typeIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIJacobianInterior p).mulVecLin) p.interiorEq := by
  convert hasFDerivAt_typeIVectorField p p.interiorEq using 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [typeIJacobianInterior, typeIJacobianAt, TypeIParams.xStar_apply,
      TypeIParams.yStar_apply] <;> field_simp [p.eps_pos.ne'] <;> ring

/-- Trace of the Jacobian matrix $J(E_1)$: $T(E_1) = \epsilon - d - 1 + e^{-a}$. -/
theorem typeIJacobianE1_trace (p : TypeIParams) :
    (typeIJacobianE1 p).trace = p.eps - p.d - 1 + Real.exp (-p.a) := by
  rw [Matrix.trace_fin_two]
  simp [typeIJacobianE1]
  ring

/-- Determinant of the Jacobian matrix $J(E_1)$: $D(E_1) = (d - \epsilon)(1 - e^{-a})$. -/
theorem typeIJacobianE1_det (p : TypeIParams) :
    (typeIJacobianE1 p).det = (p.d - p.eps) * (1 - Real.exp (-p.a)) := by
  rw [Matrix.det_fin_two]
  simp [typeIJacobianE1]
  ring

/-- Trace of the interior Jacobian matrix $J(E^*)$:
$T(E^*) = x^* [e^{-a x^*}(1 + a - a x^*) - 1]$. -/
theorem typeIJacobianInterior_trace (p : TypeIParams) :
    (typeIJacobianInterior p).trace =
      p.xStar * (Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1) := by
  rw [Matrix.trace_fin_two]
  simp [typeIJacobianInterior]

/-- Determinant of the interior Jacobian matrix $J(E^*)$: $D(E^*) = \epsilon x^* y^*$. -/
theorem typeIJacobianInterior_det (p : TypeIParams) :
    (typeIJacobianInterior p).det = p.eps * p.xStar * p.yStar := by
  rw [Matrix.det_fin_two]
  simp [typeIJacobianInterior]
  ring

/-! ### Section 3.1.1: Stability, Instability, and Discriminant at $E_1(1, 0)$ -/

/-- The Jacobian $J(E_1)$ at $E_1 = (1, 0)$ is Hurwitz stable if and only if $d > \epsilon$. -/
theorem typeIJacobianE1_isHurwitzStable_iff (p : TypeIParams) :
    (typeIJacobianE1 p).IsHurwitzStable ↔ p.d > p.eps := by
  rw [Matrix.isHurwitzStable_fin_two_iff, typeIJacobianE1_trace, typeIJacobianE1_det]
  have hexp_lt : Real.exp (-p.a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p.a_pos)
  have h1m_pos : 0 < 1 - Real.exp (-p.a) := sub_pos.mpr hexp_lt
  constructor
  · rintro ⟨_, hdet⟩
    have hsub : 0 < p.d - p.eps := pos_of_mul_pos_left hdet h1m_pos.le
    linarith
  · intro hd
    exact ⟨by linarith, mul_pos (sub_pos.mpr hd) h1m_pos⟩

/-- For $d > \epsilon$, the predator-free equilibrium $E_1 = (1, 0)$ is locally exponentially
asymptotically stable. -/
theorem typeI_eqOne_locallyExpStable (p : TypeIParams) (hd : p.d > p.eps) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - eqOne‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - eqOne‖ < r ∧
          ‖x t - eqOne‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqOne‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (typeIVectorField_eqOne p) (hasFDerivAt_typeIVectorField_eqOne p)
    ((typeIJacobianE1_isHurwitzStable_iff p).mpr hd)

/-- For $d < \epsilon$, the Jacobian at $E_1 = (1, 0)$ has the strictly positive eigenvalue
$\lambda = \epsilon - d > 0$, so the linearized system at $E_1$ is not uniformly stable. -/
theorem typeI_eqOne_unstable (p : TypeIParams) (hd : p.d < p.eps) (g x : ℝ → Fin 2 → ℝ) :
    ¬ ODE.IsUniformlyStable
      (LinearMap.toContinuousLinearMap (typeIJacobianE1 p).mulVecLin) g x := by
  let v : Fin 2 → ℝ := ![-1, (1 - Real.exp (-p.a)) + (p.eps - p.d)]
  have hexp_lt : Real.exp (-p.a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p.a_pos)
  have hv1_pos : 0 < v 1 := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  have hv : v ≠ 0 := fun h0 ↦ hv1_pos.ne' (by simpa using congrFun h0 1)
  have hAv : (LinearMap.toContinuousLinearMap (typeIJacobianE1 p).mulVecLin) v =
      (p.eps - p.d) • v := by
    ext i
    fin_cases i
    · simp [v, typeIJacobianE1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [v, typeIJacobianE1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ODE.not_isUniformlyStable_of_exists_pos_eigenvalue
    ⟨p.eps - p.d, v, sub_pos.mpr hd, hv, hAv⟩ g x

/-- Exact square-discriminant identity at $E_1$:
$(T(E_1))^2 - 4 D(E_1) = ((d - \epsilon) - (1 - e^{-a}))^2 \ge 0$. -/
theorem typeIJacobianE1_discriminant_eq (p : TypeIParams) :
    (typeIJacobianE1 p).trace ^ 2 - 4 * (typeIJacobianE1 p).det =
      ((p.d - p.eps) - (1 - Real.exp (-p.a))) ^ 2 := by
  rw [typeIJacobianE1_trace, typeIJacobianE1_det]
  ring

/-- The discriminant $(T(E_1))^2 - 4 D(E_1)$ is always nonnegative for all $a, \epsilon, d > 0$,
precluding complex eigenvalues or any node-to-spiral transition at $E_1(1, 0)$ on either side of
$\tilde{a}$ (Section 3.1.1, line 192). -/
theorem typeIJacobianE1_discriminant_nonneg (p : TypeIParams) :
    0 ≤ (typeIJacobianE1 p).trace ^ 2 - 4 * (typeIJacobianE1 p).det := by
  rw [typeIJacobianE1_discriminant_eq]
  exact sq_nonneg _

/-- When $d - \epsilon < 1$, the discriminant $(T(E_1))^2 - 4 D(E_1)$ vanishes if and only
if $a = -\ln(1 + \epsilon - d)$. -/
theorem typeIJacobianE1_discriminant_zero_iff (p : TypeIParams)
    (hsub : p.d - p.eps < 1) :
    (typeIJacobianE1 p).trace ^ 2 = 4 * (typeIJacobianE1 p).det ↔
      p.a = -Real.log (1 + p.eps - p.d) := by
  have hdisc : (typeIJacobianE1 p).trace ^ 2 - 4 * (typeIJacobianE1 p).det = 0 ↔
      (typeIJacobianE1 p).trace ^ 2 = 4 * (typeIJacobianE1 p).det := sub_eq_zero
  rw [← hdisc, typeIJacobianE1_discriminant_eq, sq_eq_zero_iff]
  have hpos : 0 < 1 + p.eps - p.d := by linarith
  constructor
  · intro h0
    have hexp : Real.exp (-p.a) = 1 + p.eps - p.d := by linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    linarith
  · intro ha
    have hneg : -p.a = Real.log (1 + p.eps - p.d) := by linarith
    have hexp : Real.exp (-p.a) = 1 + p.eps - p.d := by
      rw [hneg, Real.exp_log hpos]
    linarith

/-- For $d > \epsilon$, the printed threshold $-\ln(1 + d - \epsilon)$ is strictly negative, so
no parameter $a > 0$ can satisfy $a = -\ln(1 + d - \epsilon)$. -/
theorem typeIJacobianE1_printed_threshold_neg (p : TypeIParams) (hd : p.d > p.eps) :
    -Real.log (1 + p.d - p.eps) < 0 :=
  neg_lt_zero.mpr (Real.log_pos (by linarith))

/-- For all $a, \epsilon, d > 0$, both eigenvalues of $J(E_1)$ are real, namely
$-(1 - e^{-a})$ and $\epsilon - d$. -/
theorem typeIJacobianE1_eigenvalues_real (p : TypeIParams) :
    aeval (-(1 - Real.exp (-p.a))) (typeIJacobianE1 p).charpoly = 0 ∧
      aeval (p.eps - p.d) (typeIJacobianE1 p).charpoly = 0 := by
  have heval (μ : ℝ) : aeval μ (typeIJacobianE1 p).charpoly =
      (μ + (1 - Real.exp (-p.a))) * (μ - (p.eps - p.d)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      map_sub, map_mul, map_neg, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, typeIJacobianE1, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  exact ⟨by rw [heval]; ring, by rw [heval]; ring⟩

/-! ### Section 3.1.2: Interior Stability & Hopf Bifurcation Threshold -/

/-- Whenever $d < \epsilon$, the interior Jacobian determinant $D(E^*) = \epsilon x^* y^*$ is
strictly positive, so $E^*$ is never a saddle. -/
theorem typeIJacobianInterior_det_pos (p : TypeIParams) (hd : p.d < p.eps) :
    0 < (typeIJacobianInterior p).det := by
  obtain ⟨hxpos, _, hypos⟩ := (typeI_interior_equilibrium_coords_pos_iff p).mpr hd
  rw [typeIJacobianInterior_det]
  exact mul_pos (mul_pos p.eps_pos hxpos) hypos

private theorem typeIJacobianInterior_trace_mul_exp (p : TypeIParams) :
    (typeIJacobianInterior p).trace * Real.exp (p.a * p.d / p.eps) =
      (p.d / p.eps) * ((1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps)) := by
  rw [typeIJacobianInterior_trace, TypeIParams.xStar_apply]
  have hexp_mul :
      Real.exp (-p.a * (p.d / p.eps)) * Real.exp (p.a * p.d / p.eps) = 1 := by
    rw [← Real.exp_add]
    have hzero : -p.a * (p.d / p.eps) + p.a * p.d / p.eps = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc (p.d / p.eps) *
        (Real.exp (-p.a * (p.d / p.eps)) * (1 + p.a - p.a * (p.d / p.eps)) - 1) *
        Real.exp (p.a * p.d / p.eps)
      = (p.d / p.eps) * ((Real.exp (-p.a * (p.d / p.eps)) * Real.exp (p.a * p.d / p.eps)) *
          (1 + p.a - p.a * (p.d / p.eps)) - Real.exp (p.a * p.d / p.eps)) := by ring
    _ = (p.d / p.eps) * ((1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps)) := by
          rw [hexp_mul]
          ring

/-- Characterization of $T(E^*) = 0$: the interior Jacobian trace vanishes if and only if
$a(1 - d/\epsilon) = e^{ad/\epsilon} - 1$. -/
theorem typeI_trace_zero_iff (p : TypeIParams) :
    (typeIJacobianInterior p).trace = 0 ↔
      p.a * (1 - p.d / p.eps) = Real.exp (p.a * p.d / p.eps) - 1 := by
  have hr : 0 < p.d / p.eps := div_pos p.d_pos p.eps_pos
  have hexp : 0 < Real.exp (p.a * p.d / p.eps) := Real.exp_pos _
  have hmul := typeIJacobianInterior_trace_mul_exp p
  constructor
  · intro htr
    rw [htr, zero_mul] at hmul
    have hfac := (mul_eq_zero.mp hmul.symm).resolve_left hr.ne'
    linarith
  · intro heq
    have hfac : (1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps) = 0 := by linarith
    rw [hfac, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hexp.ne'

/-- Characterization of $T(E^*) < 0$: the interior Jacobian trace is strictly negative if and
only if $e^{ad/\epsilon} - 1 > a(1 - d/\epsilon)$. -/
theorem typeI_trace_neg_iff (p : TypeIParams) :
    (typeIJacobianInterior p).trace < 0 ↔
      p.a * (1 - p.d / p.eps) < Real.exp (p.a * p.d / p.eps) - 1 := by
  have hr : 0 < p.d / p.eps := div_pos p.d_pos p.eps_pos
  have hexp : 0 < Real.exp (p.a * p.d / p.eps) := Real.exp_pos _
  have hmul := typeIJacobianInterior_trace_mul_exp p
  constructor
  · intro htr
    have hneg : (p.d / p.eps) *
        ((1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps)) < 0 := by
      rw [← hmul]
      exact mul_neg_of_neg_of_pos htr hexp
    have hfac : (1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps) < 0 :=
      neg_of_mul_neg_right hneg hr.le
    linarith
  · intro hlt
    have hfac : (1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps) < 0 := by linarith
    have hneg : (typeIJacobianInterior p).trace * Real.exp (p.a * p.d / p.eps) < 0 := by
      rw [hmul]
      exact mul_neg_of_pos_of_neg hr hfac
    exact neg_of_mul_neg_left hneg hexp.le

/-- Characterization of $T(E^*) > 0$: the interior Jacobian trace is strictly positive if and
only if $e^{ad/\epsilon} - 1 < a(1 - d/\epsilon)$. -/
theorem typeI_trace_pos_iff (p : TypeIParams) :
    0 < (typeIJacobianInterior p).trace ↔
      Real.exp (p.a * p.d / p.eps) - 1 < p.a * (1 - p.d / p.eps) := by
  have hr : 0 < p.d / p.eps := div_pos p.d_pos p.eps_pos
  have hexp : 0 < Real.exp (p.a * p.d / p.eps) := Real.exp_pos _
  have hmul := typeIJacobianInterior_trace_mul_exp p
  constructor
  · intro htr
    have hpos : 0 < (p.d / p.eps) *
        ((1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps)) := by
      rw [← hmul]
      exact mul_pos htr hexp
    have hfac : 0 < (1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps) :=
      pos_of_mul_pos_right hpos hr.le
    linarith
  · intro hlt
    have hfac : 0 < (1 + p.a * (1 - p.d / p.eps)) - Real.exp (p.a * p.d / p.eps) := by linarith
    have hpos : 0 < (typeIJacobianInterior p).trace * Real.exp (p.a * p.d / p.eps) := by
      rw [hmul]
      exact mul_pos hr hfac
    exact pos_of_mul_pos_left hpos hexp.le

/-- The slope condition $\frac{d}{da}(e^{ad/\epsilon})|_{a=0} <
\frac{d}{da}((1 - d/\epsilon)a + 1)|_{a=0}$ simplifies to $d/\epsilon < 1/2$. -/
theorem typeI_hopf_slope_cond_iff (p : TypeIParams) :
    p.d / p.eps < 1 - p.d / p.eps ↔ p.d / p.eps < 1 / 2 := by
  constructor <;> intro h <;> linarith

/-- When $1/2 \le d/\epsilon < 1$, we have $T(E^*) < 0$ and $D(E^*) > 0$ for every Allee
parameter $a > 0$, so $E^*$ is unconditionally locally exponentially asymptotically stable. -/
theorem typeI_interior_locallyExpStable_of_half_le (p : TypeIParams)
    (hhalf : 1 / 2 ≤ p.d / p.eps) (hd : p.d < p.eps) {r : ℝ} (hr : 0 < r) :
    (typeIJacobianInterior p).trace < 0 ∧
      (typeIJacobianInterior p).IsHurwitzStable ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIVectorField p (x t)) (Set.Ici 0) t) →
          ‖x 0 - p.interiorEq‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - p.interiorEq‖ < r ∧
            ‖x t - p.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.interiorEq‖ := by
  have htr : (typeIJacobianInterior p).trace < 0 := by
    rw [typeI_trace_neg_iff]
    have hne : p.a * p.d / p.eps ≠ 0 :=
      div_ne_zero (mul_ne_zero p.a_pos.ne' p.d_pos.ne') p.eps_pos.ne'
    have hexp : p.a * p.d / p.eps + 1 < Real.exp (p.a * p.d / p.eps) :=
      Real.add_one_lt_exp hne
    have hlin : p.a * (1 - p.d / p.eps) ≤ p.a * p.d / p.eps := by
      have h1 : 1 - p.d / p.eps ≤ p.d / p.eps := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 p.a_pos.le
      linarith [show p.a * (p.d / p.eps) = p.a * p.d / p.eps by ring]
    linarith
  have hhur : (typeIJacobianInterior p).IsHurwitzStable :=
    (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr, typeIJacobianInterior_det_pos p hd⟩
  exact ⟨htr, hhur, ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (typeIVectorField_interiorEq p) (hasFDerivAt_typeIVectorField_interiorEq p) hhur⟩

/-- Existence, uniqueness, sign separation, and strict transversality of the nontrivial positive
Hopf threshold $a_H > 0$ solving $a_H (1 - d/\epsilon) = e^{a_H d/\epsilon} - 1$ whenever
$0 < d$, $0 < \epsilon$, and $d/\epsilon < 1/2$. -/
theorem existsUnique_hopfThreshold {eps d : ℝ} (hd : 0 < d) (heps : 0 < eps)
    (hhalf : d / eps < 1 / 2) :
    ∃! aH : ℝ, 0 < aH ∧ aH * (1 - d / eps) = Real.exp (aH * d / eps) - 1 ∧
      (∀ a : ℝ, 0 < a → a < aH → a * (1 - d / eps) > Real.exp (a * d / eps) - 1) ∧
      (∀ a : ℝ, aH < a → a * (1 - d / eps) < Real.exp (a * d / eps) - 1) ∧
      (d / eps) * Real.exp (-aH * d / eps) * (1 - d / eps - (d / eps) * Real.exp (aH * d / eps)) <
        0 := by
  set r : ℝ := d / eps
  have hr_pos : 0 < r := div_pos hd heps
  let phi : ℝ → ℝ := fun a ↦ Real.exp (a * r) - 1 - a * (1 - r)
  let phi' : ℝ → ℝ := fun a ↦ r * Real.exp (a * r) - (1 - r)
  have hphi_deriv : ∀ a : ℝ, HasDerivAt phi (phi' a) a := fun a ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * r) r a := by
      simpa using (hasDerivAt_id a).mul_const r
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * r)) (Real.exp (a * r) * r) a := h1.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * r) - 1) (Real.exp (a * r) * r) a :=
      h2.sub_const 1
    have h4 : HasDerivAt (fun t : ℝ ↦ t * (1 - r)) (1 - r) a := by
      simpa using (hasDerivAt_id a).mul_const (1 - r)
    convert h3.sub h4 using 1
    dsimp only [phi']
    ring
  have hphi'_mono : StrictMono phi' := by
    intro x y hxy
    have hlt : Real.exp (x * r) < Real.exp (y * r) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hxy hr_pos)
    dsimp only [phi']
    nlinarith
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphi'0 : phi' 0 < 0 := by
    dsimp only [phi']
    simp only [zero_mul, Real.exp_zero, mul_one]
    linarith
  let B : ℝ := 2 * (1 - 2 * r) / r ^ 2 + 1
  have hB_pos : 0 < B := by
    dsimp only [B]
    have : 0 < 1 - 2 * r := by linarith
    positivity
  have hphiB_pos : 0 < phi B := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hB_pos.le hr_pos.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hquad : B * (r ^ 2 * B / 2 - (1 - 2 * r)) ≤ phi B := by
      dsimp only [phi]
      linarith [show (B * r) ^ 2 / 2 = B * (r ^ 2 * B / 2) by ring]
    have hfac : r ^ 2 * B / 2 - (1 - 2 * r) = r ^ 2 / 2 := by
      dsimp only [B]
      field_simp [hr_pos.ne']
      ring
    rw [hfac] at hquad
    have hpos_prod : 0 < B * (r ^ 2 / 2) := by positivity
    linarith
  obtain ⟨c, hc_pos, hc_lt_B, hphic_neg⟩ : ∃ c : ℝ, 0 < c ∧ c < B ∧ phi c < 0 := by
    have hslope := (hphi_deriv 0).tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun x hx ↦ ne_of_gt hx)
    rw [hphi0] at hslope
    simp only [zero_add, smul_eq_mul, sub_zero] at hslope
    have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ * phi t < 0 :=
      (tendsto_order.mp hslope).2 0 hphi'0
    have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < B := by
      have hnhds : Set.Iio B ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hB_pos
      exact nhdsWithin_le_nhds hnhds
    have hev3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_slope, ht_lt_B, ht_pos⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨t, ht_pos, ht_lt_B, ?_⟩
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hinv_pos.le hge]
  have hphi_cont : Continuous phi := by
    dsimp only [phi]
    fun_prop
  obtain ⟨aH, haH_mem, haH_zero⟩ := intermediate_value_Icc hc_lt_B.le hphi_cont.continuousOn
    ⟨hphic_neg.le, hphiB_pos.le⟩
  have haH_pos : 0 < aH := lt_of_lt_of_le hc_pos haH_mem.1
  have hbelow : ∀ a : ℝ, 0 < a → a < aH → phi a < 0 := by
    intro a ha0 haaH
    by_contra hge
    push Not at hge
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope phi phi' ha0
      hphi_cont.continuousOn (fun x _ ↦ hphi_deriv x)
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope phi phi' haaH
      hphi_cont.continuousOn (fun x _ ↦ hphi_deriv x)
    have hξ₁_nonneg : 0 ≤ phi' ξ₁ := by
      rw [hslope₁, hphi0, sub_zero, sub_zero]
      exact div_nonneg hge ha0.le
    have hξ₂_nonpos : phi' ξ₂ ≤ 0 := by
      rw [hslope₂, haH_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) (sub_nonneg.mpr haaH.le)
    have hξ_lt : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
    linarith [hphi'_mono hξ_lt]
  have habove : ∀ a : ℝ, aH < a → 0 < phi a := by
    intro a haHa
    by_contra hle
    push Not at hle
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope phi phi' haH_pos
      hphi_cont.continuousOn (fun x _ ↦ hphi_deriv x)
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope phi phi' haHa
      hphi_cont.continuousOn (fun x _ ↦ hphi_deriv x)
    have hξ₁_zero : phi' ξ₁ = 0 := by
      rw [hslope₁, haH_zero, hphi0, sub_self, zero_div]
    have hξ₂_nonpos : phi' ξ₂ ≤ 0 := by
      rw [hslope₂, haH_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr haHa.le)
    have hξ_lt : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
    linarith [hphi'_mono hξ_lt]
  have hphi'_aH_pos : 0 < phi' aH := by
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope phi phi' haH_pos
      hphi_cont.continuousOn (fun x _ ↦ hphi_deriv x)
    have hξ₁_zero : phi' ξ₁ = 0 := by
      rw [hslope₁, haH_zero, hphi0, sub_self, zero_div]
    linarith [hphi'_mono hξ₁.2]
  have htrans : r * Real.exp (-aH * r) * (1 - r - r * Real.exp (aH * r)) < 0 := by
    have hneg_fac : 1 - r - r * Real.exp (aH * r) < 0 := by
      dsimp only [phi'] at hphi'_aH_pos
      linarith
    exact mul_neg_of_pos_of_neg (mul_pos hr_pos (Real.exp_pos _)) hneg_fac
  have haH_eq : aH * (1 - r) = Real.exp (aH * r) - 1 := by
    dsimp only [phi] at haH_zero
    linarith
  refine ⟨aH, ⟨haH_pos, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [r, mul_div_assoc] using haH_eq
  · intro a ha0 haaH
    have hlt := hbelow a ha0 haaH
    dsimp only [phi, r] at hlt
    have hexp_eq : a * (d / eps) = a * d / eps := by ring
    rw [hexp_eq] at hlt
    linarith
  · intro a haHa
    have hgt := habove a haHa
    dsimp only [phi, r] at hgt
    have hexp_eq : a * (d / eps) = a * d / eps := by ring
    rw [hexp_eq] at hgt
    linarith
  · simp only [r, div_eq_mul_inv] at htrans ⊢
    convert htrans using 3 <;> ring
  · rintro a' ⟨ha'_pos, ha'_eq, _, _, _⟩
    have ha'_eq' : a' * (1 - r) = Real.exp (a' * r) - 1 := by
      simpa only [r, mul_div_assoc] using ha'_eq
    rcases lt_trichotomy a' aH with hlt | rfl | hgt
    · have h1 := hbelow a' ha'_pos hlt
      dsimp only [phi] at h1
      linarith
    · rfl
    · have h2 := habove a' hgt
      dsimp only [phi] at h2
      linarith

private theorem hasDerivAt_typeI_trace_param {eps d : ℝ} (a : ℝ) :
    HasDerivAt
      (fun α : ℝ ↦ (d / eps) * (Real.exp (-α * (d / eps)) * (1 + α - α * (d / eps)) - 1))
      ((d / eps) * Real.exp (-a * d / eps) *
        (1 - 2 * (d / eps) - a * (d / eps) * (1 - d / eps))) a := by
  set r : ℝ := d / eps
  have h1 : HasDerivAt (fun α : ℝ ↦ -α * r) (-r) a := by
    simpa using (hasDerivAt_id a).neg.mul_const r
  have h2 : HasDerivAt (fun α : ℝ ↦ Real.exp (-α * r)) (Real.exp (-a * r) * (-r)) a := h1.exp
  have h3 : HasDerivAt (fun α : ℝ ↦ 1 + α - α * r) (1 - r) a := by
    have hlin := ((hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_id a)).fun_sub
      ((hasDerivAt_id a).mul_const r)
    convert hlin using 1
    · ext α
      simp
    · ring
  have hprod := h2.mul h3
  have hsub := (hprod.sub_const 1).const_mul r
  convert hsub using 1
  simp only [r, div_eq_mul_inv]
  ring

private theorem aeval_charpoly_fin_two_of_trace_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (hdet : 0 ≤ M.det) :
    aeval (Complex.I * Real.sqrt M.det) M.charpoly = 0 ∧
      aeval (-(Complex.I * Real.sqrt M.det)) M.charpoly = 0 := by
  have heval (z : ℂ) : aeval z M.charpoly = z ^ 2 + (M.det : ℂ) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      map_sub, map_mul, map_neg, aeval_X, aeval_C]
    have htr' : (M 0 0 : ℂ) + (M 1 1 : ℂ) = 0 := by
      exact_mod_cast (by simpa [Matrix.trace_fin_two] using htr : M 0 0 + M 1 1 = 0)
    have hdet' : (M.det : ℂ) = (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) := by
      rw [Matrix.det_fin_two]
      push_cast
      ring
    rw [hdet']
    linear_combination -z * htr'
  have hsq : (Complex.I * Real.sqrt M.det) ^ 2 = -(M.det : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdet]
    ring
  refine ⟨?_, ?_⟩
  · rw [heval, hsq, neg_add_cancel]
  · rw [heval, neg_sq, hsq, neg_add_cancel]

/-- **Hopf bifurcation threshold dichotomy for `TypeIParams`** (Section 3.1.2, eqs. 15–17):
for $0 < d$, $0 < \epsilon$, and $d/\epsilon < 1/2$, there exists a unique positive threshold
$a_H > 0$ solving $a_H(1 - d/\epsilon) = e^{a_H d/\epsilon} - 1$. For any `p : TypeIParams` with
`p.d = d` and `p.eps = eps`:
1. If $p.a > a_H$, then $T(E^*) < 0$, $J(E^*)$ is Hurwitz stable, and $E^*$ is locally
   exponentially asymptotically stable.
2. If $p.a < a_H$, then $T(E^*) > 0$ and $J(E^*)$ is not Hurwitz stable.
3. At $p.a = a_H$, $T(E^*) = 0$, $D(E^*) > 0$, the characteristic polynomial of $J(E^*)$ has the
   purely imaginary eigenvalues $\pm i\sqrt{D(E^*)}$, and the derivative of $T(E^*)$ with respect
   to $a$ at $a_H$ is strictly negative (transversality). -/
theorem typeI_existsUnique_hopfThreshold {eps d : ℝ} (hd : 0 < d) (heps : 0 < eps)
    (hhalf : d / eps < 1 / 2) :
    ∃! aH : ℝ, 0 < aH ∧ aH * (1 - d / eps) = Real.exp (aH * d / eps) - 1 ∧
      (∀ p : TypeIParams, p.d = d → p.eps = eps → aH < p.a →
        (typeIJacobianInterior p).trace < 0 ∧
        (typeIJacobianInterior p).IsHurwitzStable ∧
        ∀ r > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
          ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (typeIVectorField p (x t)) (Set.Ici 0) t) →
            ‖x 0 - p.interiorEq‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - p.interiorEq‖ < r ∧
              ‖x t - p.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.interiorEq‖) ∧
      (∀ p : TypeIParams, p.d = d → p.eps = eps → p.a < aH →
        0 < (typeIJacobianInterior p).trace ∧ ¬ (typeIJacobianInterior p).IsHurwitzStable) ∧
      (∀ p : TypeIParams, p.d = d → p.eps = eps → p.a = aH →
        (typeIJacobianInterior p).trace = 0 ∧
        0 < (typeIJacobianInterior p).det ∧
        aeval (Complex.I * Real.sqrt (typeIJacobianInterior p).det)
          (typeIJacobianInterior p).charpoly = 0 ∧
        aeval (-(Complex.I * Real.sqrt (typeIJacobianInterior p).det))
          (typeIJacobianInterior p).charpoly = 0) ∧
      ∃ dTrace : ℝ,
        HasDerivAt
          (fun a : ℝ ↦ (d / eps) * (Real.exp (-a * (d / eps)) * (1 + a - a * (d / eps)) - 1))
          dTrace aH ∧ dTrace < 0 := by
  obtain ⟨aH, ⟨haH_pos, haH_eq, hbelow, habove, htrans⟩, _⟩ :=
    existsUnique_hopfThreshold hd heps hhalf
  have hd_lt_eps : d < eps := by
    have hlt1 : d / eps < 1 := by linarith
    exact (div_lt_one heps).mp hlt1
  let dTrace : ℝ :=
    (d / eps) * Real.exp (-aH * d / eps) * (1 - 2 * (d / eps) - aH * (d / eps) * (1 - d / eps))
  have hdTrace_eq : dTrace =
      (d / eps) * Real.exp (-aH * d / eps) *
        (1 - d / eps - (d / eps) * Real.exp (aH * d / eps)) := by
    dsimp only [dTrace]
    have hsub : aH * (d / eps) * (1 - d / eps) = (d / eps) * (aH * (1 - d / eps)) := by ring
    rw [hsub, haH_eq]
    congr 1
    ring
  refine ⟨aH, ⟨haH_pos, haH_eq, ?_, ?_, ?_, ⟨dTrace, hasDerivAt_typeI_trace_param aH,
    hdTrace_eq ▸ htrans⟩⟩, ?_⟩
  · intro p hpd hpeps hpa
    have hgt := habove p.a hpa
    rw [← hpd, ← hpeps] at hgt
    have htr : (typeIJacobianInterior p).trace < 0 := (typeI_trace_neg_iff p).mpr hgt
    have hdet : 0 < (typeIJacobianInterior p).det :=
      typeIJacobianInterior_det_pos p (by linarith)
    have hhur : (typeIJacobianInterior p).IsHurwitzStable :=
      (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr, hdet⟩
    exact ⟨htr, hhur, fun r hr ↦
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
        (typeIVectorField_interiorEq p) (hasFDerivAt_typeIVectorField_interiorEq p) hhur⟩
  · intro p hpd hpeps hpa
    have hlt := hbelow p.a p.a_pos hpa
    rw [← hpd, ← hpeps] at hlt
    have htr : 0 < (typeIJacobianInterior p).trace := (typeI_trace_pos_iff p).mpr hlt
    refine ⟨htr, fun hhur ↦ ?_⟩
    have htr_neg := ((Matrix.isHurwitzStable_fin_two_iff _).mp hhur).1
    linarith
  · intro p hpd hpeps hpa
    have heq := haH_eq
    rw [← hpa, ← hpd, ← hpeps] at heq
    have htr : (typeIJacobianInterior p).trace = 0 := (typeI_trace_zero_iff p).mpr heq
    have hdet : 0 < (typeIJacobianInterior p).det :=
      typeIJacobianInterior_det_pos p (by linarith)
    obtain ⟨hroot1, hroot2⟩ := aeval_charpoly_fin_two_of_trace_zero htr hdet.le
    exact ⟨htr, hdet, hroot1, hroot2⟩
  · rintro a' ⟨ha'_pos, ha'_eq, _, _, _, _⟩
    rcases lt_trichotomy a' aH with hlt | rfl | hgt
    · linarith [hbelow a' ha'_pos hlt]
    · rfl
    · linarith [habove a' hgt]

end Papers.arxiv_2503_01250
