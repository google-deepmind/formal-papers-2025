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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Stability and Hopf Bifurcation Analysis for the Holling Type-II Model

This module formalizes Section 4.1 (`Allee_effect_in_prey_arxiv.tex`, lines 284–354) of Das and
Mandal, establishing the complete equilibrium classification, Jacobian linearization, boundary
transcritical stability switch at $\epsilon_0 = d(1+h)$, critical threshold
$\epsilon_{\mathrm{critical}}$, and unique Hopf threshold $a_H$ for the non-dimensional Holling
type-II specialist predator-prey system with exponential Allee effect.

## Main declarations

* **Equilibrium classification**: `typeIIVectorField_eqZero`, `typeIIVectorField_eqOne`,
  `typeII_boundary_equilibria`, `typeII_no_yAxis_equilibrium`, `typeIIVectorField_interiorEq`,
  and `typeII_interior_equilibrium_iff`.
* **Jacobians and Fréchet derivatives**: `typeIIJacobianE0`, `typeIIJacobianE1`,
  `typeIIJacobianInterior`, `hasFDerivAt_typeIIVectorField_eqZero`,
  `hasFDerivAt_typeIIVectorField_eqOne`, `hasFDerivAt_typeIIVectorField_interiorEq`, together
  with exact trace and determinant identities.
* **Boundary stability at $E_1(1, 0)$**: `typeIIJacobianE1_isHurwitzStable_iff`,
  `typeII_eqOne_locallyExpStable` (for $\epsilon < \epsilon_0$), and `typeII_eqOne_unstable`
  (for $\epsilon > \epsilon_0$).
* **Interior stability, $\epsilon_{\mathrm{critical}}$, and Hopf threshold $a_H$**:
  `typeIIJacobianInterior_det_pos`, `typeII_epsZero_lt_epsCritical`,
  `typeII_trace_zero_raw_iff`, `typeII_trace_zero_iff`,
  `typeII_hopf_slope_cond_iff_epsCritical`, `typeII_hopf_slope_eq_iff_epsCritical`,
  `typeII_trace_pos_of_nonpos_denom`, `typeII_hopfDenom_pos_of_le_one`,
  `typeII_hopfDenom_nonpos_iff`, `typeII_interior_locallyExpStable_of_le_epsCritical`,
  `typeII_existsUnique_hopfThreshold`, and `typeII_hopfThreshold_dichotomy`.

## Source correspondence

* Section 4.1.1 (`Allee_effect_in_prey_arxiv.tex`, lines 286–308): boundary equilibria $E_0, E_1$,
  non-existence of $(0, y_2)$, Jacobians $J(E_0), J(E_1)$, and stability of $E_1$ for
  $\epsilon < \epsilon_0$.
* Section 4.1.2 (`Allee_effect_in_prey_arxiv.tex`, lines 310–354): interior equilibrium
  $E^*(x^*, y^*)$, Jacobian $J(E^*)$, trace-zero equation, critical threshold
  $\epsilon_{\mathrm{critical}}$, and Hopf threshold $a_H$.

## Formalization Notes

* In Section 4.1.2 (`Allee_effect_in_prey_arxiv.tex`, lines 338–354), solving the trace-zero
  equation divides by $1 + 2 h x^* - h$ and treats $x^* \le (1 - x^*)(1 + h x^*)/(1 + 2 h x^* - h)$
  as equivalent to $\epsilon \ge \epsilon_{\mathrm{critical}}$ without noting that for $h > 1$ and
  $\epsilon \ge d h (1 + 2 / (h - 1))$ one has $1 + 2 h x^* - h \le 0$ (in which regime
  $T(E^*) > 0$ for all $a > 0$ and no positive Hopf threshold $a_H$ exists). Accordingly, the
  divided trace-zero equivalence and Hopf threshold existence assume $0 < 1 + 2 h x^* - h$, while
  `typeII_trace_pos_of_nonpos_denom`, `typeII_hopfDenom_pos_of_le_one`, and
  `typeII_hopfDenom_nonpos_iff` characterize the sign of $1 + 2 h x^* - h$ and treat the
  $1 + 2 h x^* - h \le 0$ regime.
-/

public section

namespace Papers.arxiv_2503_01250

open Filter Matrix Topology

/-! ### Section 4.1.1: Equilibrium Classification -/

/-- The origin $E_0 = (0, 0)$ is an equilibrium of the Holling type-II vector field. -/
theorem typeIIVectorField_eqZero (p : TypeIIParams) :
    typeIIVectorField p eqZero = 0 := by
  ext i
  fin_cases i <;> simp

/-- The predator-free state $E_1 = (1, 0)$ is an equilibrium of the Holling type-II vector field. -/
theorem typeIIVectorField_eqOne (p : TypeIIParams) :
    typeIIVectorField p eqOne = 0 := by
  ext i
  fin_cases i <;> simp

/-- On the non-negative $x$-axis ($x \ge 0, y = 0$), the only equilibria of the Holling type-II
system are $E_0 = (0, 0)$ and $E_1 = (1, 0)$. -/
theorem typeII_boundary_equilibria (p : TypeIIParams) {z : Fin 2 → ℝ}
    (hx : 0 ≤ z 0) (hy : z 1 = 0) :
    typeIIVectorField p z = 0 ↔ z = eqZero ∨ z = eqOne := by
  constructor
  · intro hz
    have hz0 : z 0 * alleeFunc p.a (z 0) * (1 - z 0) = 0 := by
      have h0 := congr_fun hz 0
      simpa [hy] using h0
    rcases eq_or_lt_of_le hx with h0 | hpos
    · left
      ext i
      fin_cases i
      · simp [← h0]
      · simp [hy]
    · right
      have hallee : alleeFunc p.a (z 0) ≠ 0 := (alleeFunc_pos p.a_pos hpos).ne'
      have hx1 : z 0 = 1 := by
        rcases mul_eq_zero.mp hz0 with hmul | h1
        · rcases mul_eq_zero.mp hmul with hz0' | hal
          · exact absurd hz0' hpos.ne'
          · exact absurd hal hallee
        · linarith
      ext i
      fin_cases i
      · simp [hx1]
      · simp [hy]
  · rintro (rfl | rfl)
    · exact typeIIVectorField_eqZero p
    · exact typeIIVectorField_eqOne p

/-- Because $d > 0$, there is no non-trivial equilibrium $(0, y)$ on the $y$-axis. -/
theorem typeII_no_yAxis_equilibrium (p : TypeIIParams) (y : ℝ) :
    typeIIVectorField p ![0, y] = 0 ↔ y = 0 := by
  constructor
  · intro hz
    have h1 := congr_fun hz 1
    simp only [typeIIVectorField_apply_one, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_div, mul_zero, zero_sub, neg_eq_zero,
      mul_eq_zero] at h1
    rcases h1 with hd | hy
    · exact absurd hd p.d_pos.ne'
    · exact hy
  · rintro rfl
    have hvec : (![0, 0] : Fin 2 → ℝ) = eqZero := by
      ext i
      fin_cases i <;> simp
    rw [hvec]
    exact typeIIVectorField_eqZero p

/-- Positivity of $\epsilon - d h$ when $\epsilon_0 = d(1 + h) < \epsilon$. -/
theorem TypeIIParams.eps_sub_mul_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < p.eps - p.d * p.h := by
  have hd : 0 < p.d := p.d_pos
  have heq : p.epsZero = p.d + p.d * p.h := by rw [TypeIIParams.epsZero_def]; ring
  linarith

/-- Strict positivity $x^* > 0$ of the interior equilibrium prey coordinate for
$\epsilon > \epsilon_0$. -/
theorem TypeIIParams.xStar_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < p.xStar := by
  rw [TypeIIParams.xStar_def]
  exact div_pos p.d_pos (p.eps_sub_mul_pos heps)

/-- Upper bound $x^* < 1$ of the interior equilibrium prey coordinate for
$\epsilon > \epsilon_0$. -/
theorem TypeIIParams.xStar_lt_one {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    p.xStar < 1 := by
  rw [TypeIIParams.xStar_def, div_lt_one (p.eps_sub_mul_pos heps)]
  have heq : p.epsZero = p.d + p.d * p.h := by rw [TypeIIParams.epsZero_def]; ring
  linarith

/-- Strict positivity $1 + h x^* > 0$ at the interior equilibrium for $\epsilon > \epsilon_0$. -/
theorem TypeIIParams.one_add_h_mul_xStar_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < 1 + p.h * p.xStar := by
  have hh := p.h_pos
  have hx := p.xStar_pos heps
  positivity

/-- Strict positivity $y^* > 0$ of the interior equilibrium predator coordinate for
$\epsilon > \epsilon_0$. -/
theorem TypeIIParams.yStar_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < p.yStar := by
  have ha := alleeFunc_pos p.a_pos (p.xStar_pos heps)
  have hx1 : 0 < 1 - p.xStar := sub_pos.mpr (p.xStar_lt_one heps)
  have hden := p.one_add_h_mul_xStar_pos heps
  rw [TypeIIParams.yStar_def]
  positivity

/-- Combined positivity $0 < x^* < 1$ and $0 < y^*$ for $\epsilon > \epsilon_0$. -/
theorem TypeIIParams.interiorEq_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < p.xStar ∧ p.xStar < 1 ∧ 0 < p.yStar :=
  ⟨p.xStar_pos heps, p.xStar_lt_one heps, p.yStar_pos heps⟩

private lemma eps_mul_xStar_eq {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    p.eps * p.xStar = p.d * (1 + p.h * p.xStar) := by
  have hsub : p.eps - p.d * p.h ≠ 0 := (p.eps_sub_mul_pos heps).ne'
  rw [TypeIIParams.xStar_def]
  field_simp [hsub]
  ring

/-- For $\epsilon > \epsilon_0$, $E^*(x^*, y^*)$ is an equilibrium of `typeIIVectorField p`. -/
theorem typeIIVectorField_interiorEq {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    typeIIVectorField p p.interiorEq = 0 := by
  have hden : 1 + p.h * p.xStar ≠ 0 := (p.one_add_h_mul_xStar_pos heps).ne'
  have hden' : 1 + p.xStar * p.h ≠ 0 := by rw [mul_comm]; exact hden
  have hmul := eps_mul_xStar_eq heps
  ext i
  fin_cases i
  · change typeIIVectorField p p.interiorEq 0 = 0
    simp only [typeIIVectorField_apply_zero, TypeIIParams.interiorEq_zero,
      TypeIIParams.interiorEq_one, TypeIIParams.yStar_apply]
    field_simp [hden, hden']
    ring
  · change typeIIVectorField p p.interiorEq 1 = 0
    simp only [typeIIVectorField_apply_one, TypeIIParams.interiorEq_zero,
      TypeIIParams.interiorEq_one]
    field_simp [hden, hden']
    linear_combination p.yStar * hmul

/-- A strictly positive state $z = (x, y)$ ($x > 0, y > 0$) is an equilibrium of
`typeIIVectorField p` if and only if $\epsilon_0 < \epsilon$ and $z = E^*(x^*, y^*)$. -/
theorem typeII_interior_equilibrium_iff (p : TypeIIParams) {z : Fin 2 → ℝ}
    (hx : 0 < z 0) (hy : 0 < z 1) :
    typeIIVectorField p z = 0 ↔ p.epsZero < p.eps ∧ z = p.interiorEq := by
  constructor
  · intro hz
    have hden_pos : 0 < 1 + p.h * z 0 := by have := p.h_pos; positivity
    have hden : 1 + p.h * z 0 ≠ 0 := hden_pos.ne'
    have h0 : z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 / (1 + p.h * z 0) = 0 := by
      simpa using congr_fun hz 0
    have h1 : p.eps * (z 0 * z 1 / (1 + p.h * z 0)) - p.d * z 1 = 0 := by
      simpa using congr_fun hz 1
    have hmul_den : (z 0 * z 1 / (1 + p.h * z 0)) * (1 + p.h * z 0) = z 0 * z 1 :=
      div_mul_cancel₀ _ hden
    have hmul : (p.eps - p.d * p.h) * z 0 = p.d := by
      have h1' : (p.eps * z 0 - p.d * (1 + p.h * z 0)) * z 1 = 0 := by
        calc (p.eps * z 0 - p.d * (1 + p.h * z 0)) * z 1
            = p.eps * (z 0 * z 1) - p.d * z 1 * (1 + p.h * z 0) := by ring
          _ = p.eps * ((z 0 * z 1 / (1 + p.h * z 0)) * (1 + p.h * z 0)) -
                p.d * z 1 * (1 + p.h * z 0) := by rw [hmul_den]
          _ = (p.eps * (z 0 * z 1 / (1 + p.h * z 0)) - p.d * z 1) * (1 + p.h * z 0) := by ring
          _ = 0 := by rw [h1, zero_mul]
      rcases mul_eq_zero.mp h1' with hlin | hy0
      · linarith
      · exact absurd hy0 hy.ne'
    have hsub_pos : 0 < p.eps - p.d * p.h := by
      by_contra hle
      push Not at hle
      have hnonpos : (p.eps - p.d * p.h) * z 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hx.le
      linarith [p.d_pos]
    have hx_eq : z 0 = p.xStar := by
      rw [TypeIIParams.xStar_def, eq_div_iff hsub_pos.ne']
      linarith
    have hy_eq : z 1 = p.yStar := by
      have h0' : z 0 * (alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) - z 1) = 0 := by
        calc z 0 * (alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) - z 1)
            = z 0 * alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) - z 0 * z 1 := by ring
          _ = z 0 * alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) -
                (z 0 * z 1 / (1 + p.h * z 0)) * (1 + p.h * z 0) := by rw [hmul_den]
          _ = (z 0 * alleeFunc p.a (z 0) * (1 - z 0) - z 0 * z 1 / (1 + p.h * z 0)) *
                (1 + p.h * z 0) := by ring
          _ = 0 := by rw [h0, zero_mul]
      rcases mul_eq_zero.mp h0' with hx0 | hlin
      · exact absurd hx0 hx.ne'
      · rw [TypeIIParams.yStar_def, ← hx_eq]
        linarith
    have heps : p.epsZero < p.eps := by
      have ha_pos := alleeFunc_pos p.a_pos hx
      have hy_eq' : z 1 = alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) := by
        rwa [TypeIIParams.yStar_def, ← hx_eq] at hy_eq
      have hprod_pos : 0 < alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) := by
        rw [← hy_eq']
        exact hy
      have hx_lt_one : z 0 < 1 := by
        by_contra hge
        push Not at hge
        have hnonpos : alleeFunc p.a (z 0) * (1 - z 0) * (1 + p.h * z 0) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by linarith)) hden_pos.le
        linarith
      have hlt : p.d < p.eps - p.d * p.h := by nlinarith
      rw [TypeIIParams.epsZero_def]
      linarith
    refine ⟨heps, ?_⟩
    ext i
    fin_cases i
    · simp [hx_eq]
    · simp [hy_eq]
  · rintro ⟨heps, rfl⟩
    exact typeIIVectorField_interiorEq heps

/-! ### Section 4.1.2: Jacobian Matrices, Fréchet Derivatives, Trace & Determinant -/

/-- Jacobian matrix $J(E_0)$ of the Holling type-II vector field at $E_0 = (0, 0)$
(Section 4.1.1, eq. 22). -/
def typeIIJacobianE0 (p : TypeIIParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, -p.d]]

theorem typeIIJacobianE0_def (p : TypeIIParams) :
    typeIIJacobianE0 p = Matrix.of ![![0, 0], ![0, -p.d]] := by rfl

/-- Jacobian matrix $J(E_1)$ of the Holling type-II vector field at $E_1 = (1, 0)$
(Section 4.1.1, eq. 23). -/
noncomputable def typeIIJacobianE1 (p : TypeIIParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(1 - Real.exp (-p.a)), -(1 / (1 + p.h))], ![0, p.eps / (1 + p.h) - p.d]]

theorem typeIIJacobianE1_def (p : TypeIIParams) :
    typeIIJacobianE1 p =
      Matrix.of
        ![![-(1 - Real.exp (-p.a)), -(1 / (1 + p.h))], ![0, p.eps / (1 + p.h) - p.d]] := by rfl

/-- Jacobian matrix $J(E^*)$ of the Holling type-II vector field at $E^* = (x^*, y^*)$
(Section 4.1.2, eq. 26). -/
noncomputable def typeIIJacobianInterior (p : TypeIIParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![p.xStar * (p.h * p.yStar / (1 + p.h * p.xStar) ^ 2 +
          Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1),
        -(p.xStar / (1 + p.h * p.xStar))],
      ![p.eps * p.yStar / (1 + p.h * p.xStar) ^ 2, 0]]

theorem typeIIJacobianInterior_def (p : TypeIIParams) :
    typeIIJacobianInterior p =
      Matrix.of
        ![![p.xStar * (p.h * p.yStar / (1 + p.h * p.xStar) ^ 2 +
              Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1),
            -(p.xStar / (1 + p.h * p.xStar))],
          ![p.eps * p.yStar / (1 + p.h * p.xStar) ^ 2, 0]] := by rfl

private noncomputable def typeIIJacobianAt (p : TypeIIParams) (z : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![alleeFunc p.a (z 0) * (1 - z 0) +
          z 0 * (p.a * Real.exp (-p.a * z 0)) * (1 - z 0) -
          z 0 * alleeFunc p.a (z 0) - z 1 / (1 + p.h * z 0) ^ 2,
        -(z 0 / (1 + p.h * z 0))],
      ![p.eps * z 1 / (1 + p.h * z 0) ^ 2,
        p.eps * (z 0 / (1 + p.h * z 0)) - p.d]]

private lemma hasFDerivAt_typeIIVectorField_at (p : TypeIIParams) (z : Fin 2 → ℝ)
    (hden : 1 + p.h * z 0 ≠ 0) :
    HasFDerivAt (typeIIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIIJacobianAt p z).mulVecLin) z := by
  let px : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let py : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hx : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) px z := px.hasFDerivAt
  have hy : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) py z := py.hasFDerivAt
  have hallee : HasFDerivAt (fun w : Fin 2 → ℝ ↦ alleeFunc p.a (w 0))
      ((p.a * Real.exp (-p.a * z 0)) • px) z :=
    (hasDerivAt_alleeFunc p.a (z 0)).comp_hasFDerivAt z hx
  have h1mx : HasFDerivAt (fun w : Fin 2 → ℝ ↦ 1 - w 0) (0 - px) z :=
    (hasFDerivAt_const (1 : ℝ) z).fun_sub hx
  have hpoly : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * alleeFunc p.a (w 0) * (1 - w 0))
      ((z 0 * alleeFunc p.a (z 0)) • (0 - px) +
        (1 - z 0) • (z 0 • ((p.a * Real.exp (-p.a * z 0)) • px) +
          (alleeFunc p.a (z 0)) • px)) z :=
    (hx.fun_mul hallee).fun_mul h1mx
  have hxy : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * w 1)
      ((z 0) • py + (z 1) • px) z :=
    hx.fun_mul hy
  have hdenom : HasFDerivAt (fun w : Fin 2 → ℝ ↦ 1 + p.h * w 0) (0 + p.h • px) z :=
    (hasFDerivAt_const (1 : ℝ) z).fun_add (hx.const_mul p.h)
  have hinv : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (1 + p.h * w 0)⁻¹)
      (-((1 + p.h * z 0) ^ 2)⁻¹ • (0 + p.h • px)) z :=
    (hasDerivAt_inv hden).comp_hasFDerivAt z hdenom
  have hfrac : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * w 1 / (1 + p.h * w 0))
      ((z 0 * z 1) • (-((1 + p.h * z 0) ^ 2)⁻¹ • (0 + p.h • px)) +
        (1 + p.h * z 0)⁻¹ • ((z 0) • py + (z 1) • px)) z := by
    change HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w 0 * w 1) * (1 + p.h * w 0)⁻¹) _ z
    exact hxy.fun_mul hinv
  have hden' : 1 + z 0 * p.h ≠ 0 := by rw [mul_comm]; exact hden
  have hden2 : (1 + p.h * z 0) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hden2' : 1 + z 0 * p.h * 2 + z 0 ^ 2 * p.h ^ 2 ≠ 0 := by
    convert hden2 using 1
    ring
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ typeIIVectorField p w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 ∘L
        LinearMap.toContinuousLinearMap (typeIIJacobianAt p z).mulVecLin) z := by
    simp only [typeIIVectorField_apply_zero]
    have h0' :
        ((z 0 * alleeFunc p.a (z 0)) • (0 - px) +
            (1 - z 0) • (z 0 • ((p.a * Real.exp (-p.a * z 0)) • px) +
              (alleeFunc p.a (z 0)) • px)) -
          ((z 0 * z 1) • (-((1 + p.h * z 0) ^ 2)⁻¹ • (0 + p.h • px)) +
            (1 + p.h * z 0)⁻¹ • ((z 0) • py + (z 1) • px)) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 ∘L
          LinearMap.toContinuousLinearMap (typeIIJacobianAt p z).mulVecLin := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, typeIIJacobianAt, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_apply, add_apply, smul_apply, zero_apply, px, py, smul_eq_mul]
      field_simp [hden, hden', hden2']
      ring
    rw [← h0']
    exact hpoly.fun_sub hfrac
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ typeIIVectorField p w 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 ∘L
        LinearMap.toContinuousLinearMap (typeIIJacobianAt p z).mulVecLin) z := by
    simp only [typeIIVectorField_apply_one]
    convert (hfrac.const_mul p.eps).fun_sub (hy.const_mul p.d) using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, typeIIJacobianAt, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_apply, add_apply, smul_apply, zero_apply, px, py, smul_eq_mul]
    field_simp [hden, hden2']
    ring
  have hpi : HasFDerivAt (fun w : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ typeIIVectorField p w i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i ∘L
          LinearMap.toContinuousLinearMap (typeIIJacobianAt p z).mulVecLin) z := by
    refine hasFDerivAt_pi.mpr fun i : Fin 2 ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  convert hpi using 1
  ext v i
  fin_cases i <;> rfl

/-- Fréchet derivative of `typeIIVectorField p` at $E_0 = (0, 0)$ is `typeIIJacobianE0 p`. -/
theorem hasFDerivAt_typeIIVectorField_eqZero (p : TypeIIParams) :
    HasFDerivAt (typeIIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIIJacobianE0 p).mulVecLin) eqZero := by
  have hjac : typeIIJacobianAt p eqZero = typeIIJacobianE0 p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [typeIIJacobianAt, typeIIJacobianE0]
  rw [← hjac]
  exact hasFDerivAt_typeIIVectorField_at p eqZero (by simp)

/-- Fréchet derivative of `typeIIVectorField p` at $E_1 = (1, 0)$ is `typeIIJacobianE1 p`. -/
theorem hasFDerivAt_typeIIVectorField_eqOne (p : TypeIIParams) :
    HasFDerivAt (typeIIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIIJacobianE1 p).mulVecLin) eqOne := by
  have hden : 1 + p.h * eqOne 0 ≠ 0 := by
    have hh := p.h_pos
    simp only [eqOne_zero, mul_one]
    positivity
  have hjac : typeIIJacobianAt p eqOne = typeIIJacobianE1 p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [typeIIJacobianAt, typeIIJacobianE1]
    ring
  rw [← hjac]
  exact hasFDerivAt_typeIIVectorField_at p eqOne hden

/-- Fréchet derivative of `typeIIVectorField p` at $E^*(x^*, y^*)$ is `typeIIJacobianInterior p`
for $\epsilon > \epsilon_0$. -/
theorem hasFDerivAt_typeIIVectorField_interiorEq {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    HasFDerivAt (typeIIVectorField p)
      (LinearMap.toContinuousLinearMap (typeIIJacobianInterior p).mulVecLin) p.interiorEq := by
  have hden : 1 + p.h * p.xStar ≠ 0 := (p.one_add_h_mul_xStar_pos heps).ne'
  have hden' : 1 + p.xStar * p.h ≠ 0 := by rw [mul_comm]; exact hden
  have hmul := eps_mul_xStar_eq heps
  have hjac : typeIIJacobianAt p p.interiorEq = typeIIJacobianInterior p := by
    ext i j
    fin_cases i <;> fin_cases j
    · change typeIIJacobianAt p p.interiorEq 0 0 = typeIIJacobianInterior p 0 0
      simp only [typeIIJacobianAt, typeIIJacobianInterior, Matrix.of_apply,
        Matrix.cons_val_zero, TypeIIParams.interiorEq_zero,
        TypeIIParams.interiorEq_one, TypeIIParams.yStar_apply, alleeFunc_apply]
      field_simp [hden, hden']
      ring
    · change typeIIJacobianAt p p.interiorEq 0 1 = typeIIJacobianInterior p 0 1
      simp [typeIIJacobianAt, typeIIJacobianInterior]
    · change typeIIJacobianAt p p.interiorEq 1 0 = typeIIJacobianInterior p 1 0
      simp [typeIIJacobianAt, typeIIJacobianInterior]
    · change typeIIJacobianAt p p.interiorEq 1 1 = typeIIJacobianInterior p 1 1
      simp only [typeIIJacobianAt, typeIIJacobianInterior, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, TypeIIParams.interiorEq_zero]
      field_simp [hden, hden']
      linarith
  rw [← hjac]
  exact hasFDerivAt_typeIIVectorField_at p p.interiorEq
    (by simpa [TypeIIParams.interiorEq_zero] using hden)

/-- Exact trace formula $T(E_1) = -(1 - e^{-a}) + \frac{\epsilon}{1+h} - d$. -/
theorem typeIIJacobianE1_trace (p : TypeIIParams) :
    (typeIIJacobianE1 p).trace = -(1 - Real.exp (-p.a)) + p.eps / (1 + p.h) - p.d := by
  rw [Matrix.trace_fin_two]
  simp [typeIIJacobianE1]
  ring

/-- Exact determinant formula $D(E_1) = (1 - e^{-a})(d - \frac{\epsilon}{1+h})$. -/
theorem typeIIJacobianE1_det (p : TypeIIParams) :
    (typeIIJacobianE1 p).det = (1 - Real.exp (-p.a)) * (p.d - p.eps / (1 + p.h)) := by
  rw [Matrix.det_fin_two]
  simp [typeIIJacobianE1]
  ring

/-- Exact trace formula $T(E^*)$ at the interior fixed point. -/
theorem typeIIJacobianInterior_trace (p : TypeIIParams) :
    (typeIIJacobianInterior p).trace =
      p.xStar * (p.h * p.yStar / (1 + p.h * p.xStar) ^ 2 +
        Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1) := by
  rw [Matrix.trace_fin_two]
  simp [typeIIJacobianInterior]

/-- Exact determinant formula $D(E^*) = \frac{\epsilon x^* y^*}{(1 + h x^*)^3}$. -/
theorem typeIIJacobianInterior_det (p : TypeIIParams) :
    (typeIIJacobianInterior p).det = p.eps * p.xStar * p.yStar / (1 + p.h * p.xStar) ^ 3 := by
  rw [Matrix.det_fin_two]
  simp only [typeIIJacobianInterior, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_sub, neg_mul, neg_neg]
  rw [div_mul_div_comm, ← pow_succ']
  ring

/-! ### Section 4.1.3: Stability and Instability at Boundary Equilibrium $E_1(1, 0)$ -/

/-- $J(E_1)$ is Hurwitz stable if and only if $\epsilon < \epsilon_0 = d(1 + h)$. -/
theorem typeIIJacobianE1_isHurwitzStable_iff (p : TypeIIParams) :
    (typeIIJacobianE1 p).IsHurwitzStable ↔ p.eps < p.epsZero := by
  rw [Matrix.isHurwitzStable_fin_two_iff, typeIIJacobianE1_trace, typeIIJacobianE1_det]
  have ha : 0 < 1 - Real.exp (-p.a) := by
    have : Real.exp (-p.a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p.a_pos)
    linarith
  have hh : 0 < 1 + p.h := by have := p.h_pos; positivity
  constructor
  · rintro ⟨_, hdet⟩
    have hdiff : 0 < p.d - p.eps / (1 + p.h) := pos_of_mul_pos_right hdet ha.le
    have hdiv : p.eps / (1 + p.h) < p.d := by linarith
    rw [div_lt_iff₀ hh] at hdiv
    rw [TypeIIParams.epsZero_def]
    exact hdiv
  · intro heps
    rw [TypeIIParams.epsZero_def] at heps
    have hdiv : p.eps / (1 + p.h) < p.d := by
      rw [div_lt_iff₀ hh]
      exact heps
    refine ⟨by linarith, mul_pos ha (by linarith)⟩

/-- When $\epsilon < \epsilon_0$, the predator-free equilibrium $E_1 = (1, 0)$ is locally
exponentially asymptotically stable. -/
theorem typeII_eqOne_locallyExpStable {p : TypeIIParams} (heps : p.eps < p.epsZero)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIIVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - eqOne‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - eqOne‖ < r ∧
          ‖x t - eqOne‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqOne‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (typeIIVectorField_eqOne p) (hasFDerivAt_typeIIVectorField_eqOne p)
    ((typeIIJacobianE1_isHurwitzStable_iff p).mpr heps)

/-- When $\epsilon > \epsilon_0$, $J(E_1)$ has the strictly positive real eigenvalue
$\lambda = \frac{\epsilon}{1+h} - d > 0$, so the linearization at $E_1$ is unstable. -/
theorem typeII_eqOne_unstable {p : TypeIIParams} (heps : p.epsZero < p.eps)
    (g z : ℝ → Fin 2 → ℝ) :
    ¬ ODE.IsUniformlyStable
        (LinearMap.toContinuousLinearMap (typeIIJacobianE1 p).mulVecLin) g z := by
  have hh : 0 < 1 + p.h := by have := p.h_pos; positivity
  rw [TypeIIParams.epsZero_def] at heps
  have hlam : 0 < p.eps / (1 + p.h) - p.d := by
    have hdiv : p.d < p.eps / (1 + p.h) := by
      rw [lt_div_iff₀ hh]
      exact heps
    linarith
  have ha : 0 < 1 - Real.exp (-p.a) := by
    have : Real.exp (-p.a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p.a_pos)
    linarith
  let lam : ℝ := p.eps / (1 + p.h) - p.d
  let a₁ : ℝ := -(1 - Real.exp (-p.a))
  let b₁ : ℝ := -(1 / (1 + p.h))
  let v : Fin 2 → ℝ := ![b₁, lam - a₁]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 1
    simp only [v, Pi.zero_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    dsimp [lam, a₁] at h1
    linarith
  have hAv :
      (LinearMap.toContinuousLinearMap (typeIIJacobianE1 p).mulVecLin) v =
        lam • v := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, typeIIJacobianE1, v, a₁, b₁, lam]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, typeIIJacobianE1, v, a₁, b₁, lam]
  exact ODE.not_isUniformlyStable_of_exists_pos_eigenvalue
    ⟨lam, v, hlam, hv_ne, hAv⟩ g z

/-! ### Section 4.1.4: Interior Stability and Hopf Threshold $a_H$ -/

/-- For $\epsilon > \epsilon_0$, the interior Jacobian determinant $D(E^*)$ is strictly positive. -/
theorem typeIIJacobianInterior_det_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < (typeIIJacobianInterior p).det := by
  rw [typeIIJacobianInterior_det]
  have heps_pos := p.eps_pos
  have hx := p.xStar_pos heps
  have hy := p.yStar_pos heps
  have hden := p.one_add_h_mul_xStar_pos heps
  positivity

/-- Ordering $0 < \epsilon_0 < \epsilon_{\mathrm{critical}}$ for all $d, h > 0$. -/
theorem typeII_epsZero_lt_epsCritical (p : TypeIIParams) :
    0 < p.epsZero ∧ p.epsZero < p.epsCritical := by
  have hd := p.d_pos
  have hh := p.h_pos
  have hS_pos : 0 < Real.sqrt (p.h ^ 2 + p.h + 1) := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : Real.sqrt (p.h ^ 2 + p.h + 1) ^ 2 = p.h ^ 2 + p.h + 1 :=
    Real.sq_sqrt (by positivity)
  have hden_pos : 0 < p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1) := by
    nlinarith [sq_nonneg (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))]
  have hS_lt : Real.sqrt (p.h ^ 2 + p.h + 1) < 2 * p.h + 1 := by
    nlinarith [sq_nonneg (2 * p.h + 1 - Real.sqrt (p.h ^ 2 + p.h + 1))]
  refine ⟨by rw [TypeIIParams.epsZero_def]; positivity, ?_⟩
  rw [TypeIIParams.epsZero_def, TypeIIParams.epsCritical_def]
  have hdiv : 1 < 3 * p.h / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith [one_mul (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))]
  have hfactor : 1 + p.h < p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) := by
    have hmul : p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) =
        p.h + 3 * p.h / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by ring
    linarith
  calc p.d * (1 + p.h) <
        p.d * (p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)))) :=
      mul_lt_mul_of_pos_left hfactor hd
    _ = p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) := by ring

/-- Raw trace-zero equivalence at $E^*(x^*, y^*)$ (Section 4.1.2, eq. 28). -/
theorem typeII_trace_zero_raw_iff {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    (typeIIJacobianInterior p).trace = 0 ↔
      1 - Real.exp (-p.a * p.xStar) =
        p.h * p.yStar / (1 + p.h * p.xStar) ^ 2 +
          p.a * Real.exp (-p.a * p.xStar) * (1 - p.xStar) := by
  rw [typeIIJacobianInterior_trace, mul_eq_zero]
  have hx : p.xStar ≠ 0 := (p.xStar_pos heps).ne'
  constructor
  · intro h
    rcases h with hx0 | hlin
    · exact absurd hx0 hx
    · linear_combination -hlin
  · intro heq
    right
    linear_combination -heq

private lemma interior_trace_master_eq {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) * (typeIIJacobianInterior p).trace =
      p.xStar * ((1 - p.xStar) * (1 + p.h * p.xStar) * p.a -
        (1 + 2 * p.h * p.xStar - p.h) * (Real.exp (p.a * p.xStar) - 1)) := by
  have hden : 1 + p.h * p.xStar ≠ 0 := (p.one_add_h_mul_xStar_pos heps).ne'
  have hden' : 1 + p.xStar * p.h ≠ 0 := by rw [mul_comm]; exact hden
  have hexp : Real.exp (p.a * p.xStar) * Real.exp (-p.a * p.xStar) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [typeIIJacobianInterior_trace, TypeIIParams.yStar_def, alleeFunc_apply]
  have h1 : Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) *
      (p.xStar * (p.h * ((1 - Real.exp (-p.a * p.xStar)) * (1 - p.xStar) * (1 + p.h * p.xStar)) /
        (1 + p.h * p.xStar) ^ 2 + Real.exp (-p.a * p.xStar) * (1 + p.a - p.a * p.xStar) - 1)) =
      p.xStar * ((1 - p.xStar) * (1 + p.h * p.xStar) * p.a *
        (Real.exp (p.a * p.xStar) * Real.exp (-p.a * p.xStar)) -
        (1 + 2 * p.h * p.xStar - p.h) *
          (Real.exp (p.a * p.xStar) - Real.exp (p.a * p.xStar) * Real.exp (-p.a * p.xStar))) := by
    field_simp [hden, hden']
    ring
  rw [h1, hexp, mul_one]

/-- Transcendental trace-zero characterization at $E^*(x^*, y^*)$ (Section 4.1.2, eq. 29) when
$1 + 2 h x^* - h > 0$. -/
theorem typeII_trace_zero_iff {p : TypeIIParams} (heps : p.epsZero < p.eps)
    (hden : 0 < 1 + 2 * p.h * p.xStar - p.h) :
    (typeIIJacobianInterior p).trace = 0 ↔
      Real.exp (p.a * p.xStar) - 1 =
        (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h) * p.a := by
  have hpos : 0 < Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) :=
    mul_pos (Real.exp_pos _) (p.one_add_h_mul_xStar_pos heps)
  have hx : p.xStar ≠ 0 := (p.xStar_pos heps).ne'
  have hm := interior_trace_master_eq heps
  constructor
  · intro htr
    rw [htr, mul_zero] at hm
    rcases mul_eq_zero.mp hm.symm with hx0 | hdiff
    · exact absurd hx0 hx
    · rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
      linarith
  · intro heq
    rw [div_mul_eq_mul_div, eq_div_iff hden.ne'] at heq
    have hzero : Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) *
        (typeIIJacobianInterior p).trace = 0 := by
      rw [hm]
      linear_combination -p.xStar * heq
    exact (mul_eq_zero.mp hzero).resolve_left hpos.ne'

private noncomputable def critX (h : ℝ) : ℝ :=
  (h - 1 + Real.sqrt (h ^ 2 + h + 1)) / (3 * h)

private noncomputable def negCritX (h : ℝ) : ℝ :=
  (h - 1 - Real.sqrt (h ^ 2 + h + 1)) / (3 * h)

private lemma critX_factor {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (1 - x) * (1 + h * x) - x * (1 + 2 * h * x - h) =
      3 * h * (critX h - x) * (x - negCritX h) := by
  have hS_sq : Real.sqrt (h ^ 2 + h + 1) ^ 2 = h ^ 2 + h + 1 :=
    Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + h + 1)
  have h3h : 3 * h ≠ 0 := by positivity
  calc (1 - x) * (1 + h * x) - x * (1 + 2 * h * x - h)
      = (Real.sqrt (h ^ 2 + h + 1) ^ 2 - (h - 1 - 3 * h * x) ^ 2) / (3 * h) := by
          rw [hS_sq]
          field_simp [h3h]
          ring
    _ = 3 * h * (critX h - x) * (x - negCritX h) := by
          rw [critX, negCritX]
          field_simp [h3h]
          ring

private lemma xStar_sub_negCritX_pos {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    0 < p.xStar - negCritX p.h := by
  have hh := p.h_pos
  have hx := p.xStar_pos heps
  have hS_pos : 0 < Real.sqrt (p.h ^ 2 + p.h + 1) := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : Real.sqrt (p.h ^ 2 + p.h + 1) ^ 2 = p.h ^ 2 + p.h + 1 :=
    Real.sq_sqrt (by positivity : 0 ≤ p.h ^ 2 + p.h + 1)
  have hneg : negCritX p.h < 0 := by
    rw [negCritX]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    nlinarith [sq_nonneg (p.h - 1 - Real.sqrt (p.h ^ 2 + p.h + 1))]
  linarith

private lemma xStar_lt_critX_iff {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    p.xStar < critX p.h ↔ p.epsCritical < p.eps := by
  have hd := p.d_pos
  have hh := p.h_pos
  have hS_pos : 0 < Real.sqrt (p.h ^ 2 + p.h + 1) := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : Real.sqrt (p.h ^ 2 + p.h + 1) ^ 2 = p.h ^ 2 + p.h + 1 :=
    Real.sq_sqrt (by positivity : 0 ≤ p.h ^ 2 + p.h + 1)
  have hden_pos : 0 < p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1) := by
    nlinarith [sq_nonneg (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))]
  have hsub_pos := p.eps_sub_mul_pos heps
  rw [TypeIIParams.xStar_def, critX, div_lt_div_iff₀ hsub_pos (by positivity),
    TypeIIParams.epsCritical_def]
  constructor
  · intro hlt
    have hmul : 3 * p.h * p.d < (p.eps - p.d * p.h) *
        (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by linarith
    have hdiv : 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) <
        p.eps - p.d * p.h := by
      rwa [div_lt_iff₀ hden_pos]
    have hrel : p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) =
        p.d * p.h + 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by ring
    linarith
  · intro hlt
    have hrel : p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) =
        p.d * p.h + 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by ring
    have hdiv : 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) <
        p.eps - p.d * p.h := by linarith
    rw [div_lt_iff₀ hden_pos] at hdiv
    linarith

private lemma xStar_eq_critX_iff {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    p.xStar = critX p.h ↔ p.eps = p.epsCritical := by
  have hd := p.d_pos
  have hh := p.h_pos
  have hS_pos : 0 < Real.sqrt (p.h ^ 2 + p.h + 1) := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : Real.sqrt (p.h ^ 2 + p.h + 1) ^ 2 = p.h ^ 2 + p.h + 1 :=
    Real.sq_sqrt (by positivity : 0 ≤ p.h ^ 2 + p.h + 1)
  have hden_pos : 0 < p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1) := by
    nlinarith [sq_nonneg (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))]
  have hsub_pos := p.eps_sub_mul_pos heps
  rw [TypeIIParams.xStar_def, critX, div_eq_div_iff hsub_pos.ne' (by positivity),
    TypeIIParams.epsCritical_def]
  constructor
  · intro heq
    have hdiv : 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) =
        p.eps - p.d * p.h := by
      rw [div_eq_iff hden_pos.ne']
      linarith
    have hrel : p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) =
        p.d * p.h + 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by ring
    linarith
  · intro heq
    have hrel : p.d * p.h * (1 + 3 / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1))) =
        p.d * p.h + 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) := by ring
    have hdiv : 3 * p.h * p.d / (p.h - 1 + Real.sqrt (p.h ^ 2 + p.h + 1)) =
        p.eps - p.d * p.h := by linarith
    rw [div_eq_iff hden_pos.ne'] at hdiv
    linarith

private lemma denom_pos_of_critX_le {p : TypeIIParams} (hle : critX p.h ≤ p.xStar) :
    0 < 1 + 2 * p.h * p.xStar - p.h := by
  have hh := p.h_pos
  have hS_pos : 0 < Real.sqrt (p.h ^ 2 + p.h + 1) := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : Real.sqrt (p.h ^ 2 + p.h + 1) ^ 2 = p.h ^ 2 + p.h + 1 :=
    Real.sq_sqrt (by positivity : 0 ≤ p.h ^ 2 + p.h + 1)
  have hcrit_den : 1 + 2 * p.h * critX p.h - p.h =
      (1 - p.h + 2 * Real.sqrt (p.h ^ 2 + p.h + 1)) / 3 := by
    rw [critX]
    field_simp [hh.ne']
    ring
  have hpos_crit : 0 < 1 + 2 * p.h * critX p.h - p.h := by
    rw [hcrit_den]
    have : p.h - 1 < 2 * Real.sqrt (p.h ^ 2 + p.h + 1) := by
      nlinarith [sq_nonneg (p.h - 1 - 2 * Real.sqrt (p.h ^ 2 + p.h + 1))]
    linarith
  nlinarith

/-- When $1 + 2 h x^* - h > 0$, the Hopf slope condition
$x^* < \frac{(1 - x^*)(1 + h x^*)}{1 + 2 h x^* - h}$ holds if and only if
$\epsilon_{\mathrm{critical}} < \epsilon$ (Section 4.1.2, eqs. 30–31). -/
theorem typeII_hopf_slope_cond_iff_epsCritical {p : TypeIIParams} (heps : p.epsZero < p.eps)
    (hden : 0 < 1 + 2 * p.h * p.xStar - p.h) :
    p.xStar < (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h) ↔
      p.epsCritical < p.eps := by
  rw [lt_div_iff₀ hden, ← sub_pos, critX_factor p.h_pos p.xStar, ← xStar_lt_critX_iff heps]
  have hfac_pos : 0 < 3 * p.h * (p.xStar - negCritX p.h) :=
    mul_pos (by have := p.h_pos; positivity) (xStar_sub_negCritX_pos heps)
  constructor
  · intro hpos
    have hdiff : 0 < critX p.h - p.xStar := by nlinarith
    linarith
  · intro hlt
    have hdiff : 0 < critX p.h - p.xStar := by linarith
    nlinarith

/-- Boundary equality $x^* = \frac{(1 - x^*)(1 + h x^*)}{1 + 2 h x^* - h}$ with
$1 + 2 h x^* - h > 0$ holds if and only if $\epsilon = \epsilon_{\mathrm{critical}}$. -/
theorem typeII_hopf_slope_eq_iff_epsCritical {p : TypeIIParams} (heps : p.epsZero < p.eps) :
    (0 < 1 + 2 * p.h * p.xStar - p.h ∧
      p.xStar = (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h)) ↔
      p.eps = p.epsCritical := by
  constructor
  · rintro ⟨hden, heq⟩
    rw [eq_div_iff hden.ne'] at heq
    have hsub0 : (1 - p.xStar) * (1 + p.h * p.xStar) -
        p.xStar * (1 + 2 * p.h * p.xStar - p.h) = 0 := by linarith
    rw [critX_factor p.h_pos p.xStar] at hsub0
    have hdiff : critX p.h - p.xStar = 0 := by
      rcases mul_eq_zero.mp hsub0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · exact absurd h3 (by have := p.h_pos; positivity)
        · exact h4
      · exact absurd h2 (xStar_sub_negCritX_pos heps).ne'
    exact (xStar_eq_critX_iff heps).mp (by linarith)
  · intro heq
    have hxc : p.xStar = critX p.h := (xStar_eq_critX_iff heps).mpr heq
    have hden := denom_pos_of_critX_le hxc.ge
    refine ⟨hden, ?_⟩
    have hsub0 : (1 - p.xStar) * (1 + p.h * p.xStar) -
        p.xStar * (1 + 2 * p.h * p.xStar - p.h) = 0 := by
      rw [critX_factor p.h_pos p.xStar, hxc]
      ring
    rw [eq_div_iff hden.ne']
    linarith

/-- When $\epsilon > \epsilon_0$ and $1 + 2 h x^* - h \le 0$, the interior trace $T(E^*)$ is
strictly positive for every $a > 0$ (so $E^*$ is unstable and no Hopf threshold exists). -/
theorem typeII_trace_pos_of_nonpos_denom {p : TypeIIParams} (heps : p.epsZero < p.eps)
    (hden : 1 + 2 * p.h * p.xStar - p.h ≤ 0) :
    0 < (typeIIJacobianInterior p).trace := by
  have hm := interior_trace_master_eq heps
  have hx := p.xStar_pos heps
  have hx1 : 0 < 1 - p.xStar := sub_pos.mpr (p.xStar_lt_one heps)
  have h1hx := p.one_add_h_mul_xStar_pos heps
  have ha := p.a_pos
  have hexp_pos : 0 < Real.exp (p.a * p.xStar) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hx))
  have hrhs : 0 < p.xStar * ((1 - p.xStar) * (1 + p.h * p.xStar) * p.a -
      (1 + 2 * p.h * p.xStar - p.h) * (Real.exp (p.a * p.xStar) - 1)) := by
    have h1 : 0 < (1 - p.xStar) * (1 + p.h * p.xStar) * p.a := by positivity
    have h2 : (1 + 2 * p.h * p.xStar - p.h) * (Real.exp (p.a * p.xStar) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hden hexp_pos.le
    nlinarith
  have hpre : 0 < Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) :=
    mul_pos (Real.exp_pos _) h1hx
  rw [← hm] at hrhs
  exact pos_of_mul_pos_right hrhs hpre.le

/-- For $h \le 1$ and $\epsilon > \epsilon_0$, the Hopf denominator $1 + 2 h x^* - h$ is always
strictly positive. -/
theorem typeII_hopfDenom_pos_of_le_one {p : TypeIIParams} (hh : p.h ≤ 1)
    (heps : p.epsZero < p.eps) :
    0 < 1 + 2 * p.h * p.xStar - p.h := by
  have hx : 0 < p.xStar := p.xStar_pos heps
  have hhp : 0 < p.h := p.h_pos
  nlinarith

/-- For $h > 1$ and $\epsilon > \epsilon_0$, we have $1 + 2 h x^* - h \le 0$ if and only if
$\epsilon \ge d h (1 + \frac{2}{h - 1})$. -/
theorem typeII_hopfDenom_nonpos_iff {p : TypeIIParams} (hh : 1 < p.h)
    (heps : p.epsZero < p.eps) :
    1 + 2 * p.h * p.xStar - p.h ≤ 0 ↔ p.d * p.h * (1 + 2 / (p.h - 1)) ≤ p.eps := by
  have hsub : 0 < p.eps - p.d * p.h := p.eps_sub_mul_pos heps
  have hh1 : 0 < p.h - 1 := sub_pos.mpr hh
  rw [TypeIIParams.xStar_def]
  have h1 : 1 + 2 * p.h * (p.d / (p.eps - p.d * p.h)) - p.h ≤ 0 ↔
      2 * p.h * p.d / (p.eps - p.d * p.h) ≤ p.h - 1 := by
    rw [mul_div_assoc]
    constructor <;> intro h <;> linarith
  rw [h1, div_le_iff₀ hsub]
  have h2 : p.d * p.h * (1 + 2 / (p.h - 1)) ≤ p.eps ↔
      2 * p.h * p.d / (p.h - 1) ≤ p.eps - p.d * p.h := by
    have hrew : p.d * p.h * (1 + 2 / (p.h - 1)) =
        p.d * p.h + 2 * p.h * p.d / (p.h - 1) := by ring
    rw [hrew]
    constructor <;> intro h <;> linarith
  rw [h2, div_le_iff₀ hh1]
  constructor <;> intro h <;> linarith

private lemma interior_trace_neg_of_slope_lt {p : TypeIIParams} (heps : p.epsZero < p.eps)
    (hden : 0 < 1 + 2 * p.h * p.xStar - p.h)
    (hlt : (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h) * p.a <
      Real.exp (p.a * p.xStar) - 1) :
    (typeIIJacobianInterior p).trace < 0 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden] at hlt
  have hm := interior_trace_master_eq heps
  have hx := p.xStar_pos heps
  have hpre : 0 < Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) :=
    mul_pos (Real.exp_pos _) (p.one_add_h_mul_xStar_pos heps)
  have hrhs : p.xStar * ((1 - p.xStar) * (1 + p.h * p.xStar) * p.a -
      (1 + 2 * p.h * p.xStar - p.h) * (Real.exp (p.a * p.xStar) - 1)) < 0 := by nlinarith
  rw [← hm] at hrhs
  exact neg_of_mul_neg_right hrhs hpre.le

private lemma interior_trace_pos_of_lt_slope {p : TypeIIParams} (heps : p.epsZero < p.eps)
    (hden : 0 < 1 + 2 * p.h * p.xStar - p.h)
    (hlt : Real.exp (p.a * p.xStar) - 1 <
      (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h) * p.a) :
    0 < (typeIIJacobianInterior p).trace := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden] at hlt
  have hm := interior_trace_master_eq heps
  have hx := p.xStar_pos heps
  have hpre : 0 < Real.exp (p.a * p.xStar) * (1 + p.h * p.xStar) :=
    mul_pos (Real.exp_pos _) (p.one_add_h_mul_xStar_pos heps)
  have hrhs : 0 < p.xStar * ((1 - p.xStar) * (1 + p.h * p.xStar) * p.a -
      (1 + 2 * p.h * p.xStar - p.h) * (Real.exp (p.a * p.xStar) - 1)) := by nlinarith
  rw [← hm] at hrhs
  exact pos_of_mul_pos_right hrhs hpre.le

/-- When $\epsilon_0 < \epsilon \le \epsilon_{\mathrm{critical}}$, the interior equilibrium $E^*$
has $T(E^*) < 0$ and $D(E^*) > 0$ for all $a > 0$, hence is locally exponentially asymptotically
stable. -/
theorem typeII_interior_locallyExpStable_of_le_epsCritical {p : TypeIIParams}
    (heps : p.epsZero < p.eps) (hcrit : p.eps ≤ p.epsCritical) {r : ℝ} (hr : 0 < r) :
    (typeIIJacobianInterior p).trace < 0 ∧
    (typeIIJacobianInterior p).IsHurwitzStable ∧
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (typeIIVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - p.interiorEq‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - p.interiorEq‖ < r ∧
          ‖x t - p.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.interiorEq‖ := by
  have hxc : critX p.h ≤ p.xStar := by
    rcases lt_or_eq_of_le hcrit with hlt | heq
    · by_contra hnot
      push Not at hnot
      exact not_lt.mpr hlt.le ((xStar_lt_critX_iff heps).mp hnot)
    · exact ((xStar_eq_critX_iff heps).mpr heq).ge
  have hden := denom_pos_of_critX_le hxc
  have hslope : (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h) ≤ p.xStar := by
    rw [div_le_iff₀ hden, ← sub_nonpos, critX_factor p.h_pos p.xStar]
    have hfac_pos : 0 < 3 * p.h * (p.xStar - negCritX p.h) :=
      mul_pos (by have := p.h_pos; positivity) (xStar_sub_negCritX_pos heps)
    have hdiff : critX p.h - p.xStar ≤ 0 := by linarith
    nlinarith
  have hax : p.a * p.xStar < Real.exp (p.a * p.xStar) - 1 := by
    have h1 := Real.add_one_lt_exp (mul_pos p.a_pos (p.xStar_pos heps)).ne'
    linarith
  have hlt : (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h) * p.a <
      Real.exp (p.a * p.xStar) - 1 := by
    nlinarith [p.a_pos]
  have htr : (typeIIJacobianInterior p).trace < 0 := interior_trace_neg_of_slope_lt heps hden hlt
  have hhurw : (typeIIJacobianInterior p).IsHurwitzStable :=
    (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr, typeIIJacobianInterior_det_pos heps⟩
  exact ⟨htr, hhurw, ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (typeIIVectorField_interiorEq heps) (hasFDerivAt_typeIIVectorField_interiorEq heps) hhurw⟩

/-- When $\epsilon_0 < \epsilon \le \epsilon_{\mathrm{critical}}$, there is no positive parameter
$a > 0$ at which the interior trace $T(E^*)$ vanishes (only the trivial root $a_0 = 0$ solves
eq. 29). -/
theorem typeII_no_positive_trace_zero_of_le_epsCritical {p : TypeIIParams}
    (heps : p.epsZero < p.eps) (hcrit : p.eps ≤ p.epsCritical) :
    (typeIIJacobianInterior p).trace ≠ 0 :=
  (typeII_interior_locallyExpStable_of_le_epsCritical heps hcrit zero_lt_one).1.ne

/-- Interior Jacobian trace $T(E^*)$ viewed as a function of the Allee parameter $a$ at fixed
$(\epsilon, d, h)$. -/
noncomputable def typeIIInteriorTraceOfA (eps d h a : ℝ) : ℝ :=
  let xS := d / (eps - d * h)
  let yS := alleeFunc a xS * (1 - xS) * (1 + h * xS)
  xS * (h * yS / (1 + h * xS) ^ 2 + Real.exp (-a * xS) * (1 + a - a * xS) - 1)

@[simp]
theorem typeIIInteriorTraceOfA_apply (eps d h a : ℝ) :
    typeIIInteriorTraceOfA eps d h a =
      (d / (eps - d * h)) *
        (h * (alleeFunc a (d / (eps - d * h)) * (1 - d / (eps - d * h)) *
          (1 + h * (d / (eps - d * h)))) / (1 + h * (d / (eps - d * h))) ^ 2 +
          Real.exp (-a * (d / (eps - d * h))) * (1 + a - a * (d / (eps - d * h))) - 1) := by
  simp [typeIIInteriorTraceOfA]

theorem typeIIJacobianInterior_trace_eq (p : TypeIIParams) :
    (typeIIJacobianInterior p).trace = typeIIInteriorTraceOfA p.eps p.d p.h p.a := by
  rw [typeIIJacobianInterior_trace, typeIIInteriorTraceOfA_apply, TypeIIParams.xStar_def,
    TypeIIParams.yStar_def, TypeIIParams.xStar_def]

private lemma existsUnique_exp_sub_one_eq_mul {xS m : ℝ} (hx : 0 < xS) (hxm : xS < m) :
    ∃! aH : ℝ, 0 < aH ∧ Real.exp (aH * xS) - 1 = m * aH := by
  let g : ℝ → ℝ := fun a ↦ Real.exp (a * xS) - 1 - m * a
  let dg : ℝ → ℝ := fun a ↦ xS * Real.exp (a * xS) - m
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_deriv : ∀ a : ℝ, HasDerivAt g (dg a) a := fun a ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * xS) xS a := by
      simpa using (hasDerivAt_id a).mul_const xS
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * xS)) (Real.exp (a * xS) * xS) a :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ m * t) m a := by
      simpa using (hasDerivAt_id a).const_mul m
    convert (h2.sub (hasDerivAt_const a (1 : ℝ))).sub h3 using 1
    dsimp [dg]
    ring
  let aStar : ℝ := Real.log (m / xS) / xS
  have hm_pos : 0 < m := hx.trans hxm
  have haStar_pos : 0 < aStar := div_pos (Real.log_pos ((one_lt_div hx).mpr hxm)) hx
  have hdg_aStar : dg aStar = 0 := by
    dsimp [dg, aStar]
    rw [div_mul_cancel₀ _ hx.ne', Real.exp_log (div_pos hm_pos hx)]
    field_simp [hx.ne']
    ring
  have hdg_mono : StrictMono dg := fun a b hab ↦ by
    dsimp [dg]
    have hexp : Real.exp (a * xS) < Real.exp (b * xS) := Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hg_anti : StrictAntiOn g (Set.Icc 0 aStar) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 aStar) hg_cont.continuousOn fun a ha ↦ by
      rw [(hg_deriv a).deriv]
      rw [interior_Icc] at ha
      linarith [hdg_mono ha.2]
  have hg_mono : StrictMonoOn g (Set.Ici aStar) :=
    strictMonoOn_of_deriv_pos (convex_Ici aStar) hg_cont.continuousOn fun a ha ↦ by
      rw [(hg_deriv a).deriv]
      rw [interior_Ici] at ha
      linarith [hdg_mono ha]
  have hg0 : g 0 = 0 := by simp [g]
  have hgaStar_neg : g aStar < 0 := by
    rw [← hg0]
    exact hg_anti ⟨le_rfl, haStar_pos.le⟩ ⟨haStar_pos.le, le_rfl⟩ haStar_pos
  let b : ℝ := max (aStar + 1) (2 * (m - xS) / xS ^ 2 + 1)
  have hb_gt : aStar < b := lt_of_lt_of_le (lt_add_one aStar) (le_max_left _ _)
  have hb_pos : 0 < b := haStar_pos.trans hb_gt
  have hgb_pos : 0 < g b := by
    have hpoly := Real.sum_le_exp_of_nonneg (x := b * xS) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hpoly
    have hquad : 0 < (b * xS) ^ 2 / 2 + b * xS - m * b := by
      have hb_ge : 2 * (m - xS) / xS ^ 2 + 1 ≤ b := le_max_right _ _
      have hx2 : 0 < xS ^ 2 := sq_pos_of_pos hx
      have hmul : 2 * (m - xS) + xS ^ 2 ≤ b * xS ^ 2 := by
        have := (div_le_iff₀ hx2).mp (by linarith : 2 * (m - xS) / xS ^ 2 ≤ b - 1)
        nlinarith
      nlinarith
    dsimp [g]
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g aStar) (g b) := ⟨hgaStar_neg.le, hgb_pos.le⟩
  obtain ⟨aH, haH_mem, haH_eq⟩ := intermediate_value_Icc hb_gt.le hg_cont.continuousOn hmem
  have haH_gt_aStar : aStar < aH := by
    rcases eq_or_lt_of_le haH_mem.1 with rfl | hlt
    · exact absurd haH_eq hgaStar_neg.ne
    · exact hlt
  have haH_pos : 0 < aH := haStar_pos.trans haH_gt_aStar
  refine ⟨aH, ⟨haH_pos, sub_eq_zero.mp haH_eq⟩, ?_⟩
  rintro a ⟨ha_pos, ha_eq⟩
  have hga : g a = 0 := sub_eq_zero.mpr ha_eq
  rcases lt_trichotomy a aH with hlt | rfl | hgt
  · exfalso
    rcases le_or_gt a aStar with hle | hgt'
    · have hneg : g a < g 0 := hg_anti ⟨le_rfl, haStar_pos.le⟩ ⟨ha_pos.le, hle⟩ ha_pos
      linarith [hg0]
    · have hneg : g a < g aH := hg_mono hgt'.le haH_gt_aStar.le hlt
      linarith
  · rfl
  · exfalso
    have hpos : g aH < g a := hg_mono haH_gt_aStar.le (haH_gt_aStar.trans hgt).le hgt
    linarith

private lemma interiorTraceOfA_hasDerivAt_neg {eps d h aH : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hcrit : d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1))) < eps)
    (haH : 0 < aH)
    (heq : Real.exp (aH * (d / (eps - d * h))) - 1 =
      (1 - d / (eps - d * h)) * (1 + h * (d / (eps - d * h))) /
        (1 + 2 * h * (d / (eps - d * h)) - h) * aH) :
    ∃ dtr : ℝ, HasDerivAt (typeIIInteriorTraceOfA eps d h) dtr aH ∧ dtr < 0 := by
  let p0 : TypeIIParams := ⟨aH, eps, d, h, haH, by
    have h1 : 0 < d * (1 + h) := by positivity
    have h2 : d * (1 + h) < d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1))) := by
      have hord := (typeII_epsZero_lt_epsCritical ⟨1, 1, d, h, one_pos, one_pos, hd, hh⟩).2
      rwa [TypeIIParams.epsZero_def, TypeIIParams.epsCritical_def] at hord
    linarith, hd, hh⟩
  have heps0 : p0.epsZero < p0.eps := by
    have h2 : p0.epsZero < p0.epsCritical := (typeII_epsZero_lt_epsCritical p0).2
    rw [TypeIIParams.epsCritical_def] at h2
    exact h2.trans hcrit
  set xS : ℝ := d / (eps - d * h)
  have hx_eq : p0.xStar = xS := by rw [TypeIIParams.xStar_def]
  have hx_pos : 0 < xS := hx_eq ▸ p0.xStar_pos heps0
  have hx_lt_one : xS < 1 := hx_eq ▸ p0.xStar_lt_one heps0
  have h1hx_pos : 0 < 1 + h * xS := hx_eq ▸ p0.one_add_h_mul_xStar_pos heps0
  have h1hx : 1 + h * xS ≠ 0 := h1hx_pos.ne'
  have hfun : typeIIInteriorTraceOfA eps d h =
      fun a : ℝ ↦ xS * ((1 - xS) * a * Real.exp (-a * xS) -
        (1 - Real.exp (-a * xS)) * (1 + 2 * h * xS - h) / (1 + h * xS)) := by
    ext a
    simp only [typeIIInteriorTraceOfA_apply, alleeFunc_apply]
    change xS * (h * ((1 - Real.exp (-a * xS)) * (1 - xS) * (1 + h * xS)) / (1 + h * xS) ^ 2 +
      Real.exp (-a * xS) * (1 + a - a * xS) - 1) =
      xS * ((1 - xS) * a * Real.exp (-a * xS) -
        (1 - Real.exp (-a * xS)) * (1 + 2 * h * xS - h) / (1 + h * xS))
    field_simp [h1hx]
    ring
  let dtr : ℝ := xS * ((1 - xS) * ((1 - aH * xS) * Real.exp (-aH * xS)) -
    (xS * Real.exp (-aH * xS)) * (1 + 2 * h * xS - h) / (1 + h * xS))
  refine ⟨dtr, ?_, ?_⟩
  · rw [hfun]
    have hlin : HasDerivAt (fun a : ℝ ↦ -a * xS) (-xS) aH := by
      simpa using (hasDerivAt_id aH).neg.mul_const xS
    have hexp : HasDerivAt (fun a : ℝ ↦ Real.exp (-a * xS)) (Real.exp (-aH * xS) * (-xS)) aH :=
      hlin.exp
    have hprod : HasDerivAt (fun a : ℝ ↦ (1 - xS) * a * Real.exp (-a * xS))
        (((1 - xS) * 1) * Real.exp (-aH * xS) + (1 - xS) * aH * (Real.exp (-aH * xS) * (-xS))) aH :=
      ((hasDerivAt_id aH).const_mul (1 - xS)).mul hexp
    have hsub : HasDerivAt (fun a : ℝ ↦ 1 - Real.exp (-a * xS))
        (0 - Real.exp (-aH * xS) * (-xS)) aH :=
      (hasDerivAt_const aH (1 : ℝ)).sub hexp
    have hquot :
        HasDerivAt (fun a : ℝ ↦ (1 - Real.exp (-a * xS)) * (1 + 2 * h * xS - h) / (1 + h * xS))
          (((0 - Real.exp (-aH * xS) * (-xS)) * (1 + 2 * h * xS - h)) / (1 + h * xS)) aH :=
      (hsub.mul_const (1 + 2 * h * xS - h)).div_const (1 + h * xS)
    convert (hprod.sub hquot).const_mul xS using 1
    dsimp [dtr]
    ring
  · have hu : 0 < aH * xS := mul_pos haH hx_pos
    have hexp_gt_one : 1 < Real.exp (aH * xS) := Real.one_lt_exp_iff.mpr hu
    have hexp_sub_pos : 0 < Real.exp (aH * xS) - 1 := sub_pos.mpr hexp_gt_one
    have hexp_sub_ne : Real.exp (xS * aH) - 1 ≠ 0 := by
      simpa [mul_comm] using hexp_sub_pos.ne'
    have hratio : (1 + 2 * h * xS - h) / (1 + h * xS) =
        (1 - xS) * aH / (Real.exp (aH * xS) - 1) := by
      have heq' : (Real.exp (aH * xS) - 1) * (1 + 2 * h * xS - h) =
          (1 - xS) * (1 + h * xS) * aH := by
        have hden_ne : 1 + 2 * h * xS - h ≠ 0 := by
          intro h0
          rw [h0, div_zero, zero_mul] at heq
          linarith
        rw [div_mul_eq_mul_div, eq_div_iff hden_ne] at heq
        exact heq
      rw [div_eq_div_iff h1hx hexp_sub_pos.ne']
      linarith
    have hdtr_eq : dtr = xS * Real.exp (-aH * xS) * (1 - xS) *
        ((Real.exp (aH * xS) - 1 - aH * xS * Real.exp (aH * xS)) / (Real.exp (aH * xS) - 1)) := by
      dsimp [dtr]
      rw [mul_div_assoc, hratio]
      field_simp [hexp_sub_pos.ne', hexp_sub_ne]
      ring
    have hnum_neg : Real.exp (aH * xS) - 1 - aH * xS * Real.exp (aH * xS) < 0 := by
      have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
      have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (aH * xS))
      have hexp_inv : Real.exp (aH * xS) * Real.exp (-(aH * xS)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_add, mul_one, mul_neg, hexp_inv] at h2
      linarith
    rw [hdtr_eq]
    have hpref : 0 < xS * Real.exp (-aH * xS) * (1 - xS) := by
      have := Real.exp_pos (-aH * xS)
      have : 0 < 1 - xS := sub_pos.mpr hx_lt_one
      positivity
    exact mul_neg_of_pos_of_neg hpref (div_neg_of_neg_of_pos hnum_neg hexp_sub_pos)

/-- **Existence and uniqueness of the Hopf bifurcation threshold $a_H > 0$**: for
$\epsilon > \epsilon_{\mathrm{critical}}$ and $1 + 2 h x^* - h > 0$, there exists a unique
$a_H > 0$ solving $e^{a_H x^*} - 1 = \frac{(1 - x^*)(1 + h x^*)}{1 + 2 h x^* - h} a_H$
(Section 4.1.2, eqs. 29–31). -/
theorem typeII_existsUnique_hopfThreshold {eps d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hcrit : d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1))) < eps)
    (hden : 0 < 1 + 2 * h * (d / (eps - d * h)) - h) :
    ∃! aH : ℝ, 0 < aH ∧
      Real.exp (aH * (d / (eps - d * h))) - 1 =
        (1 - d / (eps - d * h)) * (1 + h * (d / (eps - d * h))) /
          (1 + 2 * h * (d / (eps - d * h)) - h) * aH := by
  let p0 : TypeIIParams := ⟨1, eps, d, h, one_pos, by
    have h1 : 0 < d * (1 + h) := by positivity
    have h2 : d * (1 + h) < d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1))) := by
      have hord := (typeII_epsZero_lt_epsCritical ⟨1, 1, d, h, one_pos, one_pos, hd, hh⟩).2
      rwa [TypeIIParams.epsZero_def, TypeIIParams.epsCritical_def] at hord
    linarith, hd, hh⟩
  have heps0 : p0.epsZero < p0.eps := by
    have h2 : p0.epsZero < p0.epsCritical := (typeII_epsZero_lt_epsCritical p0).2
    rw [TypeIIParams.epsCritical_def] at h2
    exact h2.trans hcrit
  have hx0 : p0.xStar = d / (eps - d * h) := by rw [TypeIIParams.xStar_def]
  have hden0 : 0 < 1 + 2 * p0.h * p0.xStar - p0.h := by simpa [hx0] using hden
  have hcrit0 : p0.epsCritical < p0.eps := by rwa [TypeIIParams.epsCritical_def]
  have hslope : p0.xStar <
      (1 - p0.xStar) * (1 + p0.h * p0.xStar) / (1 + 2 * p0.h * p0.xStar - p0.h) :=
    (typeII_hopf_slope_cond_iff_epsCritical heps0 hden0).mpr hcrit0
  simpa [hx0] using existsUnique_exp_sub_one_eq_mul (p0.xStar_pos heps0) hslope

/-- **Hopf threshold stability dichotomy and transversality**: at the unique positive root $a_H$ of
the trace-zero equation for $\epsilon > \epsilon_{\mathrm{critical}}$ and $1 + 2 h x^* - h > 0$:
1. The trace derivative $\frac{d}{da}T(E^*)\big|_{a = a_H}$ is strictly negative (transversality).
2. For $a > a_H$, $T(E^*) < 0$ and $E^*$ is locally exponentially asymptotically stable.
3. For $a < a_H$, $T(E^*) > 0$ (oscillatory instability regime).
4. At $a = a_H$, $T(E^*) = 0$, $D(E^*) > 0$, and the characteristic polynomial of $J(E^*)$ has
   the purely imaginary root pair $\pm i\sqrt{D(E^*)}$. -/
theorem typeII_hopfThreshold_dichotomy {eps d h aH : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hcrit : d * h * (1 + 3 / (h - 1 + Real.sqrt (h ^ 2 + h + 1))) < eps)
    (hden : 0 < 1 + 2 * h * (d / (eps - d * h)) - h)
    (haH_pos : 0 < aH)
    (haH_eq : Real.exp (aH * (d / (eps - d * h))) - 1 =
      (1 - d / (eps - d * h)) * (1 + h * (d / (eps - d * h))) /
        (1 + 2 * h * (d / (eps - d * h)) - h) * aH) :
    (∃ dtr : ℝ, HasDerivAt (typeIIInteriorTraceOfA eps d h) dtr aH ∧ dtr < 0) ∧
    ∀ p : TypeIIParams, p.eps = eps → p.d = d → p.h = h →
      (aH < p.a →
        (typeIIJacobianInterior p).trace < 0 ∧
        (typeIIJacobianInterior p).IsHurwitzStable ∧
        ∀ {r : ℝ}, 0 < r →
          ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
            ∀ x : ℝ → Fin 2 → ℝ, ContinuousOn x (Set.Ici 0) →
              (∀ t ∈ Set.Ici (0 : ℝ),
                HasDerivWithinAt x (typeIIVectorField p (x t)) (Set.Ici 0) t) →
              ‖x 0 - p.interiorEq‖ < δ →
              ∀ t ≥ (0 : ℝ), ‖x t - p.interiorEq‖ < r ∧
                ‖x t - p.interiorEq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - p.interiorEq‖) ∧
      (p.a < aH → 0 < (typeIIJacobianInterior p).trace) ∧
      (p.a = aH →
        (typeIIJacobianInterior p).trace = 0 ∧
        0 < (typeIIJacobianInterior p).det ∧
        Polynomial.aeval (Complex.I * ↑(Real.sqrt (typeIIJacobianInterior p).det))
          (typeIIJacobianInterior p).charpoly = 0 ∧
        Polynomial.aeval (-(Complex.I * ↑(Real.sqrt (typeIIJacobianInterior p).det)))
          (typeIIJacobianInterior p).charpoly = 0) := by
  refine ⟨interiorTraceOfA_hasDerivAt_neg hd hh hcrit haH_pos haH_eq, fun p hpe hpd hph ↦ ?_⟩
  have hcrit_p : p.epsCritical < p.eps := by
    rw [TypeIIParams.epsCritical_def, hpe, hpd, hph]
    exact hcrit
  have heps0 : p.epsZero < p.eps := (typeII_epsZero_lt_epsCritical p).2.trans hcrit_p
  have hx_eq : p.xStar = d / (eps - d * h) := by
    rw [TypeIIParams.xStar_def, hpe, hpd, hph]
  have hden_p : 0 < 1 + 2 * p.h * p.xStar - p.h := by
    rw [hx_eq, hph]
    exact hden
  let m : ℝ := (1 - p.xStar) * (1 + p.h * p.xStar) / (1 + 2 * p.h * p.xStar - p.h)
  have hm_eq : Real.exp (aH * p.xStar) - 1 = m * aH := by
    dsimp [m]
    rw [hx_eq, hph]
    exact haH_eq
  have hx_pos := p.xStar_pos heps0
  have hxm : p.xStar < m :=
    (typeII_hopf_slope_cond_iff_epsCritical heps0 hden_p).mpr hcrit_p
  let g : ℝ → ℝ := fun a ↦ Real.exp (a * p.xStar) - 1 - m * a
  let dg : ℝ → ℝ := fun a ↦ p.xStar * Real.exp (a * p.xStar) - m
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_deriv : ∀ a : ℝ, HasDerivAt g (dg a) a := fun a ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * p.xStar) p.xStar a := by
      simpa using (hasDerivAt_id a).mul_const p.xStar
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * p.xStar))
        (Real.exp (a * p.xStar) * p.xStar) a :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ m * t) m a := by
      simpa using (hasDerivAt_id a).const_mul m
    convert (h2.sub (hasDerivAt_const a (1 : ℝ))).sub h3 using 1
    dsimp [dg]
    ring
  let aStar : ℝ := Real.log (m / p.xStar) / p.xStar
  have hm_pos : 0 < m := hx_pos.trans hxm
  have haStar_pos : 0 < aStar := div_pos (Real.log_pos ((one_lt_div hx_pos).mpr hxm)) hx_pos
  have hdg_aStar : dg aStar = 0 := by
    dsimp [dg, aStar]
    rw [div_mul_cancel₀ _ hx_pos.ne', Real.exp_log (div_pos hm_pos hx_pos)]
    field_simp [hx_pos.ne']
    ring
  have hdg_mono : StrictMono dg := fun a b hab ↦ by
    dsimp [dg]
    have hexp : Real.exp (a * p.xStar) < Real.exp (b * p.xStar) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hg_anti : StrictAntiOn g (Set.Icc 0 aStar) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 aStar) hg_cont.continuousOn fun a ha ↦ by
      rw [(hg_deriv a).deriv]
      rw [interior_Icc] at ha
      linarith [hdg_mono ha.2]
  have hg_mono : StrictMonoOn g (Set.Ici aStar) :=
    strictMonoOn_of_deriv_pos (convex_Ici aStar) hg_cont.continuousOn fun a ha ↦ by
      rw [(hg_deriv a).deriv]
      rw [interior_Ici] at ha
      linarith [hdg_mono ha]
  have hgaH : g aH = 0 := sub_eq_zero.mpr hm_eq
  have haStar_lt_aH : aStar < aH := by
    by_contra hle
    push Not at hle
    have hneg : g aH < g 0 := hg_anti ⟨le_rfl, haStar_pos.le⟩ ⟨haH_pos.le, hle⟩ haH_pos
    have hg0 : g 0 = 0 := by simp [g]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    have hpos : g aH < g p.a := hg_mono haStar_lt_aH.le (haStar_lt_aH.trans hgt).le hgt
    have htr : (typeIIJacobianInterior p).trace < 0 :=
      interior_trace_neg_of_slope_lt heps0 hden_p (by dsimp [g, m] at hpos hgaH; linarith)
    have hhurw : (typeIIJacobianInterior p).IsHurwitzStable :=
      (Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr, typeIIJacobianInterior_det_pos heps0⟩
    exact ⟨htr, hhurw, fun hr ↦
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
        (typeIIVectorField_interiorEq heps0) (hasFDerivAt_typeIIVectorField_interiorEq heps0) hhurw⟩
  · intro hlt
    have hneg : g p.a < 0 := by
      rcases le_or_gt p.a aStar with hle | hgt'
      · have h0 : g p.a < g 0 := hg_anti ⟨le_rfl, haStar_pos.le⟩ ⟨p.a_pos.le, hle⟩ p.a_pos
        have hg0 : g 0 = 0 := by simp [g]
        linarith
      · have h1 : g p.a < g aH := hg_mono hgt'.le haStar_lt_aH.le hlt
        linarith
    exact interior_trace_pos_of_lt_slope heps0 hden_p (by dsimp [g, m] at hneg; linarith)
  · intro heq_a
    have htr : (typeIIJacobianInterior p).trace = 0 :=
      (typeII_trace_zero_iff heps0 hden_p).mpr (by simpa [heq_a, m] using hm_eq)
    have hdet_pos : 0 < (typeIIJacobianInterior p).det := typeIIJacobianInterior_det_pos heps0
    let J := typeIIJacobianInterior p
    have hJtr : J.trace = 0 := htr
    let ω : ℝ := Real.sqrt J.det
    have hω_sq : ω ^ 2 = J.det := Real.sq_sqrt hdet_pos.le
    have hchar (z : ℂ) : Polynomial.aeval z J.charpoly = z ^ 2 + (J.det : ℂ) := by
      rw [Matrix.charpoly_fin_two]
      simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hJtr,
        map_zero, zero_mul, sub_zero]
      rfl
    have hroot_pos : Polynomial.aeval (Complex.I * (ω : ℂ)) J.charpoly = 0 := by
      rw [hchar, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hω_sq]
      ring
    have hroot_neg : Polynomial.aeval (-(Complex.I * (ω : ℂ))) J.charpoly = 0 := by
      rw [hchar, neg_sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hω_sq]
      ring
    exact ⟨htr, hdet_pos, hroot_pos, hroot_neg⟩

end Papers.arxiv_2503_01250
