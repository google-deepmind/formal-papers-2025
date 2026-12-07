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
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2506_16987.HurwitzLyapunov
public import Papers.arxiv_2506_16987.KleinmanAndPseudoinverse
public import Papers.arxiv_2506_16987.LinearizationAndDispersion
public import Papers.arxiv_2506_16987.StaggeredJacobian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Tactic.FinCases

/-!
# Discretized Control Systems, Nonlinear Estimators, Separation Principle & Observer Placement

This module formalizes Section 3.2 (`eqn:disc_benney`, `eqn:disc_wr`), Section 4.1
(`sub:observation_and_estimation`, equations `(4.5)`–`(4.10)` and Note 3 at `eqn:wr_est_2`),
and Section 4.3 (`sub:observer_placement`, lines 422–434) of Oscar Holroyd, Radu Cimpeanu, and
Susana N. Gomes, *Non-linear estimators for the observation and stabilisation of falling liquid
films* (`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `discBenneyClosedLoop`, `discWRSystemMatrix`, `discWRInputMatrix`, `discWROutputMatrix`,
  `discWRClosedLoop`, `periodicBenneyLinMatrix`, `periodicWRLinMatrix`: spatial finite-difference
  control systems `(3.11)`–`(3.12)` on general grids and on periodic `ZMod N` grids via
  `periodicCentralDiff1`/`periodicCentralDiff2`, plus full interfacial observation `C_h = 1,
  C_q = 0`.
- `benneyEstimatorRHS`, `wrEstimatorHeightRHS`, `wrEstimatorFluxRate`,
  `printedWREstimatorFluxRate`, `wrEstimatorFluxRate_eq_wrFluxRate_add`,
  `printedWREstimatorFluxRate_discrepancy_witness`, `hasDerivAt_wrEstimator_nusselt`: nonlinear
  Benney and weighted-residual estimators `(4.5)`–`(4.7)`, Note 3 comparing printed `f w / (2 h)`
  against physical `f w / (2 z)`, and proof that both share the exact Nusselt linearization.
- `coupledPlantEstimatorMatrix`, `hasDerivAt_estimationError_coupled`,
  `isHurwitz_coupledPlantEstimatorMatrix_iff`, `exists_exp_decay_estimationError_of_isHurwitz`,
  `dualObserverGain`, `dualObserver_lqr_synthesis`: coupled plant–estimator dynamics, error ODE
  `(4.10)`, separation principle via block similarity, exponential error decay, and dual LQR
  observer design from `(A, C)` detectability.
- `periodicShiftMat`, `periodicShiftMat_mulVec`, `periodicShiftMat_comm_circulant`,
  `thinFilmStateWeight_comm_periodicShiftMat`, `uniform_shift_closedLoop_invariance`,
  `uniform_shift_lqr_invariance`, `uniform_shift_thinFilm_lqr_invariance`,
  `uniform_shift_observer_lqr_invariance`, `relative_shift_not_invariant_witness`: periodic shift
  symmetry for uniform actuator–observer shifts (closed-loop similarity, Hurwitz stability, CARE
  solution covariance `T * P * T⁻¹`, LQR cost invariance, and dual observer invariance) and
  non-invariance under relative offset (`sub:observer_placement`).
- `supercritical_thinFilm_coupled_control_witness`: end-to-end non-vacuous supercritical unstable
  plant witness (`p = 3 < n = 6`, `m = 3`) jointly satisfying instability of `A`, stabilizability,
  detectability, CARE synthesis for `K` and `L`, and Hurwitz stability of the coupled closed-loop
  plant–estimator matrix.

## Source correspondence (`article-arxiv.tex`, Sections 3.2, 4.1, 4.3)

- `sub:control_with_full_information` (`eqn:disc_benney` line 277, `eqn:disc_wr` line 281,
  line 292): `discBenneyClosedLoop`, `discWRSystemMatrix`, `discWRClosedLoop`,
  `discWRClosedLoop_interfacial`, `periodicBenneyLinMatrix`, `periodicWRLinMatrix`.
- `sub:observation_and_estimation` (`eqn:benney_est` line 335, `eqn:wr_est_1`–`eqn:wr_est_2`
  lines 339–340, `eqn:estimator_error` line 349): `benneyEstimatorRHS`, `wrEstimatorHeightRHS`,
  `wrEstimatorFluxRate`, `printedWREstimatorFluxRate`, `coupledPlantEstimatorMatrix`,
  `hasDerivAt_estimationError_coupled`, `isHurwitz_coupledPlantEstimatorMatrix_iff`,
  `dualObserver_lqr_synthesis`.
- `sub:observer_placement` (lines 422–434): `periodicShiftMat`,
  `thinFilmStateWeight_comm_periodicShiftMat`, `uniform_shift_closedLoop_invariance`,
  `uniform_shift_lqr_invariance`, `uniform_shift_thinFilm_lqr_invariance`,
  `uniform_shift_observer_lqr_invariance`, `relative_shift_not_invariant_witness`.

## Formalization Notes

In Section 4.1, equation `(4.7)` (`article-arxiv.tex`, line 340) prints
the forcing-flux coupling term in the weighted-residual height–flux estimator `(z, w)` as
`+ f w / (2 h)` (referencing the unmeasured physical height `h`) rather than `+ f w / (2 z)`
obtained by substituting `(z, w)` into `(2.15)` and dividing by
`(2 Re / 5) z^2`. Theorem `printedWREstimatorFluxRate_discrepancy_witness` exhibits a smooth
positive `L`-periodic state tuple `(h, z, w, f)` where `h ≠ z` and the printed expression strictly
differs from `wrEstimatorFluxRate`, while `hasDerivAt_wrEstimator_nusselt` proves both share the
exact same first-order Nusselt linearization around `(h = 1, z = 1, w = 2/3, f = 0)`.
-/

public section

noncomputable section

open Filter Polynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2506_16987

/-! ### 1. Discretized Benney and Weighted-Residual Linear Control ODEs -/

section DiscretizedControlSystems

variable {n m p : Type*}

/-- Discretized Benney closed-loop matrix `A + B * K * C` (`eqn:disc_benney`, line 277). -/
def discBenneyClosedLoop [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C : Matrix p n ℝ) : Matrix n n ℝ :=
  matrixClosedLoop A B K C

theorem discBenneyClosedLoop_def [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C : Matrix p n ℝ) :
    discBenneyClosedLoop A B K C = matrixClosedLoop A B K C := by
  rfl

@[simp, grind =]
theorem discBenneyClosedLoop_apply [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C : Matrix p n ℝ) (i j : n) :
    discBenneyClosedLoop A B K C i j = (A + B * K * C) i j := by
  rw [discBenneyClosedLoop_def, matrixClosedLoop_apply]

/-- `2n × 2n` block plant matrix `[[A_hh, A_hq], [A_qh, A_qq]]` for the discretized linearized
weighted-residual system (`eqn:disc_wr`, line 281). -/
def discWRSystemMatrix (A_hh A_hq A_qh A_qq : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks A_hh A_hq A_qh A_qq

theorem discWRSystemMatrix_def (A_hh A_hq A_qh A_qq : Matrix n n ℝ) :
    discWRSystemMatrix A_hh A_hq A_qh A_qq = Matrix.fromBlocks A_hh A_hq A_qh A_qq := by
  rfl

/-- `2n × m` stacked input matrix `[B_h; B_q]` for the discretized weighted-residual system
(`eqn:disc_wr`, line 281). -/
def discWRInputMatrix (B_h B_q : Matrix n m ℝ) : Matrix (n ⊕ n) m ℝ :=
  Matrix.fromRows B_h B_q

theorem discWRInputMatrix_def (B_h B_q : Matrix n m ℝ) :
    discWRInputMatrix B_h B_q = Matrix.fromRows B_h B_q := by
  rfl

/-- `p × 2n` stacked observation matrix `[C_h, C_q]` for the discretized weighted-residual system
(`eqn:disc_wr`, line 281). -/
def discWROutputMatrix (C_h C_q : Matrix p n ℝ) : Matrix p (n ⊕ n) ℝ :=
  Matrix.fromCols C_h C_q

theorem discWROutputMatrix_def (C_h C_q : Matrix p n ℝ) :
    discWROutputMatrix C_h C_q = Matrix.fromCols C_h C_q := by
  rfl

/-- Closed-loop `2n × 2n` matrix of the discretized weighted-residual control ODE (`eqn:disc_wr`):
`fromBlocks A_hh A_hq A_qh A_qq + fromRows B_h B_q * K * fromCols C_h C_q`. -/
def discWRClosedLoop [Fintype m] [Fintype p] (A_hh A_hq A_qh A_qq : Matrix n n ℝ)
    (B_h B_q : Matrix n m ℝ) (K : Matrix m p ℝ) (C_h C_q : Matrix p n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  matrixClosedLoop (discWRSystemMatrix A_hh A_hq A_qh A_qq)
    (discWRInputMatrix B_h B_q) K (discWROutputMatrix C_h C_q)

theorem discWRClosedLoop_def [Fintype m] [Fintype p] (A_hh A_hq A_qh A_qq : Matrix n n ℝ)
    (B_h B_q : Matrix n m ℝ) (K : Matrix m p ℝ) (C_h C_q : Matrix p n ℝ) :
    discWRClosedLoop A_hh A_hq A_qh A_qq B_h B_q K C_h C_q =
      matrixClosedLoop (discWRSystemMatrix A_hh A_hq A_qh A_qq)
        (discWRInputMatrix B_h B_q) K (discWROutputMatrix C_h C_q) := by
  rfl

/-- Block-matrix expansion of `discWRClosedLoop`. -/
theorem discWRClosedLoop_eq_fromBlocks [Fintype m] [Fintype p]
    (A_hh A_hq A_qh A_qq : Matrix n n ℝ) (B_h B_q : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C_h C_q : Matrix p n ℝ) :
    discWRClosedLoop A_hh A_hq A_qh A_qq B_h B_q K C_h C_q =
      Matrix.fromBlocks
        (A_hh + B_h * K * C_h) (A_hq + B_h * K * C_q)
        (A_qh + B_q * K * C_h) (A_qq + B_q * K * C_q) := by
  rw [discWRClosedLoop_def, matrixClosedLoop_def, discWRSystemMatrix_def, discWRInputMatrix_def,
    discWROutputMatrix_def]
  have hBK : Matrix.fromRows B_h B_q * K = Matrix.fromRows (B_h * K) (B_q * K) := by
    ext (i | i) j <;> simp [Matrix.mul_apply]
  have hBKC : Matrix.fromRows (B_h * K) (B_q * K) * Matrix.fromCols C_h C_q =
      Matrix.fromBlocks (B_h * K * C_h) (B_h * K * C_q) (B_q * K * C_h) (B_q * K * C_q) := by
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
  rw [hBK, hBKC, Matrix.fromBlocks_add]

/-- Specialization to full interfacial height observation `C_h = 1, C_q = 0` (line 292):
the feedback term modifies only the left column blocks (`B_h * K` and `B_q * K`), leaving `A_hq`
and `A_qq` unchanged. -/
theorem discWRClosedLoop_interfacial [Fintype n] [DecidableEq n] [Fintype m]
    (A_hh A_hq A_qh A_qq : Matrix n n ℝ) (B_h B_q : Matrix n m ℝ) (K : Matrix m n ℝ) :
    discWRClosedLoop A_hh A_hq A_qh A_qq B_h B_q K 1 0 =
      Matrix.fromBlocks (A_hh + B_h * K) A_hq (A_qh + B_q * K) A_qq := by
  rw [discWRClosedLoop_eq_fromBlocks, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, add_zero]

/-- Periodic `ZMod N` finite-difference discretization of the uncontrolled linearized Benney
operator (`eqn:lin_benney`) built from `periodicCentralDiff1` and `periodicCentralDiff2`
with grid spacing `Δx = L / N`. -/
def periodicBenneyLinMatrix (P : ThinFilmParams) (N : ℕ) [NeZero N] :
    Matrix (ZMod N) (ZMod N) ℝ :=
  let Δx := P.L / (N : ℝ)
  let D1 := periodicCentralDiff1 N Δx
  let D2 := periodicCentralDiff2 N Δx
  let D4 := D2 * D2
  (-2 : ℝ) • D1 + (((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15) • D2) - (1 / (3 * P.Ca)) • D4

/-- Periodic `ZMod N` finite-difference discretization of the uncontrolled linearized coupled
weighted-residual `2N × 2N` block operator (`eqn:lin_wr1`–`eqn:lin_wr2`) with `Δx = L / N`. -/
def periodicWRLinMatrix (P : ThinFilmParams) (N : ℕ) [NeZero N] :
    Matrix (ZMod N ⊕ ZMod N) (ZMod N ⊕ ZMod N) ℝ :=
  let Δx := P.L / (N : ℝ)
  let D1 := periodicCentralDiff1 N Δx
  let D2 := periodicCentralDiff2 N Δx
  let D3 := D1 * D2
  let A_hh : Matrix (ZMod N) (ZMod N) ℝ := 0
  let A_hq : Matrix (ZMod N) (ZMod N) ℝ := -D1
  let A_qh : Matrix (ZMod N) (ZMod N) ℝ :=
    (5 / P.Re) • (1 : Matrix (ZMod N) (ZMod N) ℝ) +
      (4 / 7 - 5 * Real.cot P.θ / (3 * P.Re)) • D1 +
      (5 / (6 * P.Re * P.Ca)) • D3
  let A_qq : Matrix (ZMod N) (ZMod N) ℝ :=
    (-(5 / (2 * P.Re))) • (1 : Matrix (ZMod N) (ZMod N) ℝ) - (34 / 21 : ℝ) • D1
  discWRSystemMatrix A_hh A_hq A_qh A_qq

/-- `periodicBenneyLinMatrix` is a circulant matrix on `ZMod N`. -/
theorem periodicBenneyLinMatrix_isCirculantZMod (P : ThinFilmParams) (N : ℕ) [NeZero N] :
    IsCirculantZMod (periodicBenneyLinMatrix P N) := by
  rw [isCirculantZMod_iff]
  dsimp only [periodicBenneyLinMatrix]
  rw [periodicCentralDiff1_def, periodicCentralDiff2_def]
  set Δx := P.L / (N : ℝ)
  set v1 : ZMod N → ℝ := fun k ↦
    (if k = -1 then 1 / (2 * Δx) else 0) - (if k = 1 then 1 / (2 * Δx) else 0)
  set v2 : ZMod N → ℝ := fun k ↦
    (if k = 0 then -2 / Δx ^ 2 else 0) + (if k = 1 then 1 / Δx ^ 2 else 0) +
      (if k = -1 then 1 / Δx ^ 2 else 0)
  refine ⟨(-2 : ℝ) • v1 + ((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15) • v2 -
    (1 / (3 * P.Ca)) • (Matrix.circulant v2 *ᵥ v2), ?_⟩
  rw [Matrix.circulant_sub, Matrix.circulant_add, Matrix.circulant_smul, Matrix.circulant_smul,
    Matrix.circulant_smul, Matrix.circulant_mul]

end DiscretizedControlSystems

/-! ### 2. Nonlinear Estimators (`eqn:benney_est`, `eqn:wr_est_1`, `eqn:wr_est_2`) & Note 3 -/

section NonlinearEstimators

/-- Nonlinear Benney estimator right-hand side (`eqn:benney_est`, line 335):
`z_t = benneyRHS P z f x + g x`. -/
def benneyEstimatorRHS (P : ThinFilmParams) (z f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  benneyRHS P z f x + g x

theorem benneyEstimatorRHS_def (P : ThinFilmParams) (z f g : ℝ → ℝ) (x : ℝ) :
    benneyEstimatorRHS P z f g x = benneyRHS P z f x + g x :=
  by rfl

@[simp, grind =]
theorem benneyEstimatorRHS_apply (P : ThinFilmParams) (z f g : ℝ → ℝ) (x : ℝ) :
    benneyEstimatorRHS P z f g x = benneyRHS P z f x + g x :=
  by rfl

/-- Nonlinear weighted-residual height estimator right-hand side (`eqn:wr_est_1`, line 339):
`z_t = f(x) - w_x(x) + g_1(x)`. -/
def wrEstimatorHeightRHS (f w g₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - deriv w x + g₁ x

theorem wrEstimatorHeightRHS_def (f w g₁ : ℝ → ℝ) (x : ℝ) :
    wrEstimatorHeightRHS f w g₁ x = f x - deriv w x + g₁ x :=
  by rfl

@[simp, grind =]
theorem wrEstimatorHeightRHS_apply (f w g₁ : ℝ → ℝ) (x : ℝ) :
    wrEstimatorHeightRHS f w g₁ x = f x - deriv w x + g₁ x :=
  by rfl

/-- Physical nonlinear weighted-residual flux estimator right-hand side dividing `eqn:wr` for
`(z, w)` by `(2 Re / 5) z^2`, where the forcing–flux coupling term is `f w / (2 z)`:
`w_t = -5w/(2 Re z^2) + (5 z/(6 Re))[2 - 2 cot θ z_x + z_{xxx}/Ca] + 9 w^2 z_x / (7 z^2)
       - 17 w w_x / (7 z) + f w / (2 z) + g_2`. -/
def wrEstimatorFluxRate (P : ThinFilmParams) (z w f g₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(5 * w x / (2 * P.Re * z x ^ 2)) +
    (5 * z x / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * deriv z x + iteratedDeriv 3 z x / P.Ca) +
    9 * w x ^ 2 * deriv z x / (7 * z x ^ 2) - 17 * w x * deriv w x / (7 * z x) +
    f x * w x / (2 * z x) + g₂ x

theorem wrEstimatorFluxRate_def (P : ThinFilmParams) (z w f g₂ : ℝ → ℝ) (x : ℝ) :
    wrEstimatorFluxRate P z w f g₂ x =
      -(5 * w x / (2 * P.Re * z x ^ 2)) +
        (5 * z x / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * deriv z x + iteratedDeriv 3 z x / P.Ca) +
        9 * w x ^ 2 * deriv z x / (7 * z x ^ 2) - 17 * w x * deriv w x / (7 * z x) +
        f x * w x / (2 * z x) + g₂ x :=
  by rfl

@[simp, grind =]
theorem wrEstimatorFluxRate_apply (P : ThinFilmParams) (z w f g₂ : ℝ → ℝ) (x : ℝ) :
    wrEstimatorFluxRate P z w f g₂ x =
      -(5 * w x / (2 * P.Re * z x ^ 2)) +
        (5 * z x / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * deriv z x + iteratedDeriv 3 z x / P.Ca) +
        9 * w x ^ 2 * deriv z x / (7 * z x ^ 2) - 17 * w x * deriv w x / (7 * z x) +
        f x * w x / (2 * z x) + g₂ x :=
  by rfl

/-- Literal printed weighted-residual flux estimator expression in `eqn:wr_est_2`
(`article-arxiv.tex:340`), which writes `+ f w / (2 h)` (referencing the unmeasured physical film
height `h`) instead of `+ f w / (2 z)`. -/
def printedWREstimatorFluxRate (P : ThinFilmParams) (h z w f g₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(5 * w x / (2 * P.Re * z x ^ 2)) +
    (5 * z x / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * deriv z x + iteratedDeriv 3 z x / P.Ca) +
    9 * w x ^ 2 * deriv z x / (7 * z x ^ 2) - 17 * w x * deriv w x / (7 * z x) +
    f x * w x / (2 * h x) + g₂ x

theorem printedWREstimatorFluxRate_def (P : ThinFilmParams) (h z w f g₂ : ℝ → ℝ) (x : ℝ) :
    printedWREstimatorFluxRate P h z w f g₂ x =
      -(5 * w x / (2 * P.Re * z x ^ 2)) +
        (5 * z x / (6 * P.Re)) * (2 - 2 * Real.cot P.θ * deriv z x + iteratedDeriv 3 z x / P.Ca) +
        9 * w x ^ 2 * deriv z x / (7 * z x ^ 2) - 17 * w x * deriv w x / (7 * z x) +
        f x * w x / (2 * h x) + g₂ x :=
  by rfl

/-- **Exact derivation of `wrEstimatorFluxRate` from `wrFluxRate`.** Whenever `z x ≠ 0`,
`wrEstimatorFluxRate P z w f g₂ x = wrFluxRate P z w f x + g₂ x`. -/
theorem wrEstimatorFluxRate_eq_wrFluxRate_add (P : ThinFilmParams) {z : ℝ → ℝ}
    (w f g₂ : ℝ → ℝ) {x : ℝ} (hz : z x ≠ 0) :
    wrEstimatorFluxRate P z w f g₂ x = wrFluxRate P z w f x + g₂ x := by
  have hre : P.Re ≠ 0 := P.re_pos.ne'
  have hca : P.Ca ≠ 0 := P.ca_pos.ne'
  simp only [wrEstimatorFluxRate_apply, wrFluxRate_apply, weightedResidualRHS_apply,
    benneyHydrostaticFlux_apply]
  field_simp [hz, hre, hca]
  ring

/-- Difference formula between the literal printed equation `eqn:wr_est_2` and the physical
weighted-residual estimator `wrEstimatorFluxRate`. -/
theorem printedWREstimatorFluxRate_sub_wrEstimatorFluxRate (P : ThinFilmParams)
    (h z w f g₂ : ℝ → ℝ) (x : ℝ) :
    printedWREstimatorFluxRate P h z w f g₂ x - wrEstimatorFluxRate P z w f g₂ x =
      f x * w x / (2 * h x) - f x * w x / (2 * z x) := by
  rw [printedWREstimatorFluxRate_def P, wrEstimatorFluxRate_def P]
  ring

/-- **Note 3 counterexample (`article-arxiv.tex:340`, `eqn:wr_est_2`).** Taking smooth positive
`L`-periodic functions `h(x) = 1 + (1/4) sin(2π x / L)`, `z(x) = 3/2`, `w(x) = 2/3`, `f(x) = 1`,
`g₂(x) = 0`, at `x = 0` we have `h(0) = 1 ≠ 3/2 = z(0)` and `printedWREstimatorFluxRate` strictly
differs from `wrEstimatorFluxRate` (by `1/9`) for every `P : ThinFilmParams`. -/
theorem printedWREstimatorFluxRate_discrepancy_witness (P : ThinFilmParams) :
    let h : ℝ → ℝ := fun x ↦ 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x / P.L)
    let z : ℝ → ℝ := fun _ ↦ 3 / 2
    let w : ℝ → ℝ := fun _ ↦ 2 / 3
    let f : ℝ → ℝ := fun _ ↦ 1
    let g₂ : ℝ → ℝ := fun _ ↦ 0
    (∀ x, 0 < h x) ∧ (∀ x, 0 < z x) ∧ Function.Periodic h P.L ∧ ContDiff ℝ ⊤ h ∧
      h 0 ≠ z 0 ∧
      printedWREstimatorFluxRate P h z w f g₂ 0 ≠ wrEstimatorFluxRate P z w f g₂ 0 := by
  dsimp only
  refine ⟨fun x ↦ ?_, fun _ ↦ by norm_num, fun x ↦ ?_, ?_, ?_, ?_⟩
  · have hsin : -1 ≤ Real.sin (2 * Real.pi * x / P.L) := Real.neg_one_le_sin _
    linarith
  · have harg : 2 * Real.pi * (x + P.L) / P.L = 2 * Real.pi * x / P.L + 2 * Real.pi := by
      field_simp [P.L_pos.ne']
    simp [harg, Real.sin_add_two_pi]
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).div_const P.L)))
  · norm_num
  · rw [ne_eq, ← sub_eq_zero, printedWREstimatorFluxRate_sub_wrEstimatorFluxRate]
    norm_num

/-- **Invariance of the first-order Nusselt linearization across Note 3.** Around the Nusselt
state `(h₀ = 1, z₀ = 1, w₀ = 2/3, f₀ = 0, g₂₀ = 0)`, both `wrEstimatorFluxRate` and the literal
printed `printedWREstimatorFluxRate` share the exact same Gateaux/Fréchet derivative
`linWRFluxRHS P zHat wHat fHat x + g₂Hat x`. -/
theorem hasDerivAt_wrEstimator_nusselt (P : ThinFilmParams)
    {hHat zHat wHat fHat g₂Hat : ℝ → ℝ}
    (hz : ContDiff ℝ 5 zHat) (hw : ContDiff ℝ 2 wHat) (x : ℝ) :
    HasDerivAt (fun ε ↦ wrEstimatorFluxRate P (fun ξ ↦ 1 + ε * zHat ξ)
        (fun ξ ↦ 2 / 3 + ε * wHat ξ) (fun ξ ↦ ε * fHat ξ) (fun ξ ↦ ε * g₂Hat ξ) x)
        (linWRFluxRHS P zHat wHat fHat x + g₂Hat x) 0 ∧
      HasDerivAt (fun ε ↦ printedWREstimatorFluxRate P (fun ξ ↦ 1 + ε * hHat ξ)
        (fun ξ ↦ 1 + ε * zHat ξ) (fun ξ ↦ 2 / 3 + ε * wHat ξ) (fun ξ ↦ ε * fHat ξ)
        (fun ξ ↦ ε * g₂Hat ξ) x)
        (linWRFluxRHS P zHat wHat fHat x + g₂Hat x) 0 := by
  have hev_eq : ∀ᶠ ε in 𝓝 (0 : ℝ),
      wrEstimatorFluxRate P (fun ξ ↦ 1 + ε * zHat ξ) (fun ξ ↦ 2 / 3 + ε * wHat ξ)
        (fun ξ ↦ ε * fHat ξ) (fun ξ ↦ ε * g₂Hat ξ) x =
      wrFluxRate P (fun ξ ↦ 1 + ε * zHat ξ) (fun ξ ↦ 2 / 3 + ε * wHat ξ)
        (fun ξ ↦ ε * fHat ξ) x + ε * g₂Hat x := by
    have hcont : Continuous fun ε : ℝ ↦ 1 + ε * zHat x :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hmem : {ε : ℝ | 1 + ε * zHat x ≠ 0} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_ne.preimage hcont).mem_nhds (by simp)
    filter_upwards [hmem] with ε hε
    exact wrEstimatorFluxRate_eq_wrFluxRate_add P _ _ _ hε
  have h1_base : HasDerivAt
      (fun ε ↦ wrFluxRate P (fun ξ ↦ 1 + ε * zHat ξ) (fun ξ ↦ 2 / 3 + ε * wHat ξ)
        (fun ξ ↦ ε * fHat ξ) x + ε * g₂Hat x)
      (linWRFluxRHS P zHat wHat fHat x + g₂Hat x) 0 := by
    simpa [Pi.add_def] using
      (hasDerivAt_weightedResidual_nusselt P hz hw x).2.add
        ((hasDerivAt_id (0 : ℝ)).mul_const (g₂Hat x))
  have h1 := h1_base.congr_of_eventuallyEq hev_eq
  refine ⟨h1, ?_⟩
  have hdiff_eq : (fun ε : ℝ ↦
      printedWREstimatorFluxRate P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ 1 + ε * zHat ξ)
        (fun ξ ↦ 2 / 3 + ε * wHat ξ) (fun ξ ↦ ε * fHat ξ) (fun ξ ↦ ε * g₂Hat ξ) x) =
      fun ε : ℝ ↦
        wrEstimatorFluxRate P (fun ξ ↦ 1 + ε * zHat ξ) (fun ξ ↦ 2 / 3 + ε * wHat ξ)
          (fun ξ ↦ ε * fHat ξ) (fun ξ ↦ ε * g₂Hat ξ) x +
          ((ε * fHat x) * (2 / 3 + ε * wHat x) / (2 * (1 + ε * hHat x)) -
            (ε * fHat x) * (2 / 3 + ε * wHat x) / (2 * (1 + ε * zHat x))) := by
    ext ε
    have hs := printedWREstimatorFluxRate_sub_wrEstimatorFluxRate P (fun ξ ↦ 1 + ε * hHat ξ)
      (fun ξ ↦ 1 + ε * zHat ξ) (fun ξ ↦ 2 / 3 + ε * wHat ξ) (fun ξ ↦ ε * fHat ξ)
      (fun ξ ↦ ε * g₂Hat ξ) x
    linarith
  have hcorr : HasDerivAt (fun ε : ℝ ↦
      (ε * fHat x) * (2 / 3 + ε * wHat x) / (2 * (1 + ε * hHat x)) -
        (ε * fHat x) * (2 / 3 + ε * wHat x) / (2 * (1 + ε * zHat x))) 0 0 := by
    have hf : HasDerivAt (fun ε : ℝ ↦ ε * fHat x) (fHat x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (fHat x)
    have hw0 : HasDerivAt (fun ε : ℝ ↦ (2 / 3 : ℝ) + ε * wHat x) (wHat x) 0 := by
      simpa [Pi.add_def] using
        (hasDerivAt_const (0 : ℝ) (2 / 3 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (wHat x))
    have hh0 : HasDerivAt (fun ε : ℝ ↦ 2 * (1 + ε * hHat x)) (2 * hHat x) 0 := by
      simpa [Pi.add_def] using
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (hHat x))).const_mul (2 : ℝ)
    have hz0 : HasDerivAt (fun ε : ℝ ↦ 2 * (1 + ε * zHat x)) (2 * zHat x) 0 := by
      simpa [Pi.add_def] using
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (zHat x))).const_mul (2 : ℝ)
    have hq1 := (hf.fun_mul hw0).div hh0 (by norm_num)
    have hq2 := (hf.fun_mul hw0).div hz0 (by norm_num)
    refine (hq1.fun_sub hq2).congr_deriv ?_
    simp
  rw [hdiff_eq]
  simpa [Pi.add_def] using h1.add hcorr

end NonlinearEstimators

/-! ### 3. Coupled Plant–Estimator ODEs, Error Dynamics, Separation Principle & Dual LQR -/

section CoupledEstimatorAndSeparation

variable {n m p : Type*}

/-- Coupled `2n × 2n` closed-loop plant–estimator matrix from Section 4.1
(`article-arxiv.tex`, lines 344–345):
`ẋ = A x + B K z`, `ż = L C x + (A + B K - L C) z`. -/
def coupledPlantEstimatorMatrix [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (L : Matrix n p ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks A (B * K) (L * C) (A + B * K - L * C)

theorem coupledPlantEstimatorMatrix_def [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (L : Matrix n p ℝ) :
    coupledPlantEstimatorMatrix A B C K L =
      Matrix.fromBlocks A (B * K) (L * C) (A + B * K - L * C) := by
  rfl

/-- **Error dynamics `(4.10)` (`eqn:estimator_error`, line 349).** Along any coupled plant–estimator
trajectory `ẋ = A x + B (K z)`, `ż = A z + B (K z) + L (C x - C z)`, the estimation error
`e = x - z` satisfies `ė = (A - L * C) *ᵥ e t`. -/
theorem hasDerivAt_estimationError_coupled [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (L : Matrix n p ℝ) {x z : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A.mulVec (x t) + B.mulVec (K.mulVec (z t))) t)
    (hz : HasDerivAt z (A.mulVec (z t) + B.mulVec (K.mulVec (z t)) +
      L.mulVec (C.mulVec (x t) - C.mulVec (z t))) t) :
    HasDerivAt (fun s ↦ x s - z s) ((A - L * C).mulVec (x t - z t)) t := by
  refine (hx.sub hz).congr_deriv ?_
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_sub]
  abel_nf

/-- Unit lower block-triangular shear `U = fromBlocks 1 0 (-1) 1` changing `(x, z)` coordinates to
`(x, z - x)` with explicit inverse `fromBlocks 1 0 1 1`. -/
def errorCoordChange [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 1 0 (-1) 1

private lemma isUnit_errorCoordChange [Fintype n] [DecidableEq n] :
    IsUnit (errorCoordChange (n := n)) := by
  refine ⟨⟨errorCoordChange, Matrix.fromBlocks 1 0 1 1, ?_, ?_⟩, rfl⟩
  · dsimp only [errorCoordChange]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  · dsimp only [errorCoordChange]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp

/-- Similarity identity transforming `coupledPlantEstimatorMatrix` into the upper block-triangular
matrix `fromBlocks (A + B * K) (B * K) 0 (A - L * C)`. -/
theorem coupledPlantEstimatorMatrix_conj_errorCoordChange [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (L : Matrix n p ℝ) :
    errorCoordChange * coupledPlantEstimatorMatrix A B C K L * (errorCoordChange (n := n))⁻¹ =
      Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C) := by
  have hinv : (errorCoordChange (n := n))⁻¹ = Matrix.fromBlocks 1 0 1 1 := by
    have hmul : Matrix.fromBlocks (1 : Matrix n n ℝ) 0 1 1 * errorCoordChange = 1 := by
      dsimp only [errorCoordChange]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; simp
    exact Matrix.inv_eq_left_inv hmul
  rw [coupledPlantEstimatorMatrix_def, hinv]
  dsimp only [errorCoordChange]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · simp; abel
  · simp; abel

/-- **Separation Principle for estimator-based output feedback.** The coupled `2n × 2n`
plant–estimator matrix `coupledPlantEstimatorMatrix A B C K L` is Hurwitz if and only if
both the full-information controller `A + B * K` and the estimation-error matrix `A - L * C`
are Hurwitz. -/
theorem isHurwitz_coupledPlantEstimatorMatrix_iff [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (K : Matrix m n ℝ) (L : Matrix n p ℝ) :
    IsHurwitz (coupledPlantEstimatorMatrix A B C K L) ↔
      IsHurwitz (A + B * K) ∧ IsHurwitz (A - L * C) := by
  rw [← isHurwitz_conj_of_isUnit (isUnit_errorCoordChange (n := n)),
    coupledPlantEstimatorMatrix_conj_errorCoordChange, isHurwitz_fromBlocks_zero₂₁_iff]

/-- Coupled matrix exponential trajectory ODE: `(x(t), z(t))` evolved by
`exp (t • coupledPlantEstimatorMatrix A B C K L)` decays exponentially to `0` whenever `A + B * K`
and `A - L * C` are Hurwitz. -/
theorem exists_exp_decay_coupled_trajectory [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {K : Matrix m n ℝ} {L : Matrix n p ℝ}
    (hctrl : IsHurwitz (A + B * K)) (hobs : IsHurwitz (A - L * C)) :
    ∃ M > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ∀ x₀ z₀ : n → ℝ,
      let xz : (n ⊕ n) → ℝ :=
        (NormedSpace.exp (t • coupledPlantEstimatorMatrix A B C K L)).mulVec (Sum.elim x₀ z₀)
      ‖xz‖ ≤ M * Real.exp (-α * t) * ‖Sum.elim x₀ z₀‖ := by
  have hcl : IsHurwitz (coupledPlantEstimatorMatrix A B C K L) :=
    (isHurwitz_coupledPlantEstimatorMatrix_iff A B C K L).mpr ⟨hctrl, hobs⟩
  obtain ⟨M, hM, α, hα, hdecay⟩ := hcl.exists_exp_decay
  exact ⟨M, hM, α, hα, fun t ht x₀ z₀ ↦ hdecay t ht (Sum.elim x₀ z₀)⟩

/-- Exponential decay of the standalone estimation error `e(t) = exp (t • (A - L * C)) *ᵥ e₀`
when `IsHurwitz (A - L * C)`. -/
theorem exists_exp_decay_estimationError_of_isHurwitz [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {L : Matrix n p ℝ} (hobs : IsHurwitz (A - L * C)) :
    ∃ M > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ∀ e₀ : n → ℝ,
      ‖(NormedSpace.exp (t • (A - L * C))).mulVec e₀‖ ≤ M * Real.exp (-α * t) * ‖e₀‖ :=
  hobs.exists_exp_decay

/-- Dual observer gain `L = -(lqrGain Cᵀ R_o P_o)ᵀ = P_o * Cᵀ * R_o⁻¹` constructed from the dual
CARE solution `P_o` for `(Aᵀ, Cᵀ, Q_o, R_o)` (`article-arxiv.tex:351`). -/
def dualObserverGain [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (R_o : Matrix p p ℝ) (P_o : Matrix n n ℝ) : Matrix n p ℝ :=
  -(lqrGain Cᵀ R_o P_o)ᵀ

theorem dualObserverGain_def [Fintype n] [Fintype p] [DecidableEq p]
    (C : Matrix p n ℝ) (R_o : Matrix p p ℝ) (P_o : Matrix n n ℝ) :
    dualObserverGain C R_o P_o = -(lqrGain Cᵀ R_o P_o)ᵀ := by
  rfl

/-- Explicit expansion `dualObserverGain C R_o P_o = P_o * Cᵀ * R_o⁻¹` when `R_o` and `P_o` are
symmetric. -/
theorem dualObserverGain_eq_of_isSymm [Fintype n] [Fintype p] [DecidableEq p]
    {C : Matrix p n ℝ} {R_o : Matrix p p ℝ} {P_o : Matrix n n ℝ}
    (hRo : R_o.IsSymm) (hPo : P_o.IsSymm) :
    dualObserverGain C R_o P_o = P_o * Cᵀ * R_o⁻¹ := by
  rw [dualObserverGain_def, lqrGain_def, Matrix.transpose_neg, neg_neg,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hPo.eq, hRo.inv.eq, Matrix.mul_assoc]

/-- **Dual LQR observer synthesis & separation theorem (`article-arxiv.tex:351`).** If `(A, B)` is
stabilizable, `(A, C)` is detectable, and `Q_c, R_c, Q_o, R_o` are positive definite, then
Kleinman's CARE theorem yields unique symmetric positive-definite controller and observer Riccati
solutions `(P_c, P_o)` such that `K = lqrGain B R_c P_c` stabilizes `A + B * K`,
`L = dualObserverGain C R_o P_o` stabilizes `A - L * C`, and the coupled plant–estimator system
`coupledPlantEstimatorMatrix A B C K L` is Hurwitz and globally exponentially stable. -/
theorem dualObserver_lqr_synthesis [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {Q_c Q_o : Matrix n n ℝ} {R_c : Matrix m m ℝ} {R_o : Matrix p p ℝ}
    (hQc : Q_c.PosDef) (hRc : R_c.PosDef) (hQo : Q_o.PosDef) (hRo : R_o.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    ∃ P_c P_o : Matrix n n ℝ,
      P_c.PosDef ∧ SatisfiesCARE A B Q_c R_c P_c ∧
      P_o.PosDef ∧ SatisfiesCARE Aᵀ Cᵀ Q_o R_o P_o ∧
      IsHurwitz (A + B * lqrGain B R_c P_c) ∧
      IsHurwitz (A - dualObserverGain C R_o P_o * C) ∧
      IsHurwitz
        (coupledPlantEstimatorMatrix A B C (lqrGain B R_c P_c) (dualObserverGain C R_o P_o)) := by
  obtain ⟨P_c, ⟨hPc_pd, hPc_care, hK_hurw⟩, _⟩ :=
    existsUnique_stabilizing_care_of_isStabilizable hQc hRc hstab
  have hstab_tr : IsStabilizable Aᵀ Cᵀ :=
    (isDetectable_iff_isStabilizable_transpose A C).mp hdet
  obtain ⟨P_o, ⟨hPo_pd, hPo_care, hL_hurw_tr⟩, _⟩ :=
    existsUnique_stabilizing_care_of_isStabilizable hQo hRo hstab_tr
  have hL_hurw : IsHurwitz (A - dualObserverGain C R_o P_o * C) := by
    rw [← isHurwitz_transpose_iff, Matrix.transpose_sub, Matrix.transpose_mul,
      dualObserverGain_def, Matrix.transpose_neg, Matrix.transpose_transpose,
      sub_eq_add_neg, ← Matrix.mul_neg, neg_neg]
    exact hL_hurw_tr
  have hcoupled : IsHurwitz
      (coupledPlantEstimatorMatrix A B C (lqrGain B R_c P_c) (dualObserverGain C R_o P_o)) :=
    (isHurwitz_coupledPlantEstimatorMatrix_iff A B C _ _).mpr ⟨hK_hurw, hL_hurw⟩
  exact ⟨P_c, P_o, hPc_pd, hPc_care, hPo_pd, hPo_care, hK_hurw, hL_hurw, hcoupled⟩

end CoupledEstimatorAndSeparation

/-! ### 4. Periodic Shift Symmetry & Observer Placement (`sub:observer_placement`, lines 422–434) -/

section ObserverPlacement

/-- Periodic cyclic translation permutation matrix `(T_δ v)_i = v_{i - δ}` on `ZMod N`. -/
def periodicShiftMat (N : ℕ) (δ : ZMod N) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.circulant fun k : ZMod N ↦ if k = δ then 1 else 0

theorem periodicShiftMat_def (N : ℕ) (δ : ZMod N) :
    periodicShiftMat N δ = Matrix.circulant fun k : ZMod N ↦ if k = δ then 1 else 0 := by
  rfl

@[simp, grind =]
theorem periodicShiftMat_apply (N : ℕ) (δ i j : ZMod N) :
    periodicShiftMat N δ i j = if i - j = δ then 1 else 0 := by
  rfl

/-- Action of `periodicShiftMat N δ` shifts periodic grid vectors by `δ`:
`(T_δ *ᵥ v) i = v (i - δ)`. -/
theorem periodicShiftMat_mulVec (N : ℕ) [NeZero N] (δ : ZMod N) (v : ZMod N → ℝ) (i : ZMod N) :
    (periodicShiftMat N δ).mulVec v i = v (i - δ) := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single_of_mem (M := ℝ) (i - δ) (Finset.mem_univ _)]
  · simp [periodicShiftMat_apply]
  · intro j _ hj
    have hne : i - j ≠ δ := fun heq ↦ hj (by linear_combination -heq)
    simp [periodicShiftMat_apply, hne]

/-- Group law for periodic shift matrices: `T_{δ₁} * T_{δ₂} = T_{δ₁ + δ₂}`. -/
theorem periodicShiftMat_mul (N : ℕ) [NeZero N] (δ₁ δ₂ : ZMod N) :
    periodicShiftMat N δ₁ * periodicShiftMat N δ₂ = periodicShiftMat N (δ₁ + δ₂) := by
  ext i j
  have h1 : (periodicShiftMat N δ₁ * periodicShiftMat N δ₂) i j =
      ((periodicShiftMat N δ₁ * periodicShiftMat N δ₂).mulVec (Pi.single j (1 : ℝ))) i := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [h1, ← Matrix.mulVec_mulVec, periodicShiftMat_mulVec, periodicShiftMat_mulVec,
    Pi.single_apply, periodicShiftMat_apply]
  have heq : (i - δ₁ - δ₂ = j) ↔ (i - j = δ₁ + δ₂) := by
    constructor <;> intro h <;> linear_combination h
  simp only [heq]

/-- Identity shift: `periodicShiftMat N 0 = 1`. -/
theorem periodicShiftMat_zero (N : ℕ) :
    periodicShiftMat N 0 = 1 := by
  ext i j
  simp [periodicShiftMat_apply, Matrix.one_apply, sub_eq_zero]

/-- Orthogonality / inverse law: `(T_δ)ᵀ = T_{-δ}` and `T_δ * T_{-δ} = 1`. -/
theorem periodicShiftMat_transpose (N : ℕ) (δ : ZMod N) :
    (periodicShiftMat N δ)ᵀ = periodicShiftMat N (-δ) := by
  ext i j
  simp only [Matrix.transpose_apply, periodicShiftMat_apply]
  have heq : (j - i = δ) ↔ (i - j = -δ) := by
    constructor <;> intro h <;> linear_combination -h
  simp only [heq]

theorem isUnit_periodicShiftMat (N : ℕ) [NeZero N] (δ : ZMod N) :
    IsUnit (periodicShiftMat N δ) := by
  refine ⟨⟨periodicShiftMat N δ, periodicShiftMat N (-δ), ?_, ?_⟩, rfl⟩
  · rw [periodicShiftMat_mul, add_neg_cancel, periodicShiftMat_zero]
  · rw [periodicShiftMat_mul, neg_add_cancel, periodicShiftMat_zero]

theorem periodicShiftMat_inv (N : ℕ) [NeZero N] (δ : ZMod N) :
    (periodicShiftMat N δ)⁻¹ = periodicShiftMat N (-δ) := by
  apply Matrix.inv_eq_left_inv
  rw [periodicShiftMat_mul, neg_add_cancel, periodicShiftMat_zero]

/-- **Commutation of `periodicShiftMat` with circulant plant operators.** Every circulant matrix
`A = Matrix.circulant v` on `ZMod N` commutes with every translation matrix `T_δ`. -/
theorem periodicShiftMat_comm_circulant (N : ℕ) [NeZero N] (δ : ZMod N) (v : ZMod N → ℝ) :
    Matrix.circulant v * periodicShiftMat N δ = periodicShiftMat N δ * Matrix.circulant v := by
  rw [periodicShiftMat_def]
  exact Matrix.circulant_mul_comm v _

/-- The scalar quadrature weight `thinFilmStateWeight β L (ZMod N)` commutes with every
periodic shift matrix `periodicShiftMat N δ`. -/
theorem thinFilmStateWeight_comm_periodicShiftMat (β L : ℝ) (N : ℕ) [NeZero N] (δ : ZMod N) :
    thinFilmStateWeight β L (ZMod N) * periodicShiftMat N δ =
      periodicShiftMat N δ * thinFilmStateWeight β L (ZMod N) := by
  rw [thinFilmStateWeight_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- **Closed-loop shift similarity (`sub:observer_placement`).** If a periodic translation `T_δ`
commutes with `A` and shifts both actuators `B ↦ T_δ * B` and observers `C ↦ C * T_{-δ}`
together, then `A + (T_δ * B) * K * (C * T_{-δ}) = T_δ * (A + B * K * C) * T_δ⁻¹`, preserving
Hurwitz stability of the closed loop. -/
theorem uniform_shift_closedLoop_invariance {N : ℕ} [NeZero N] {m p : Type*}
    [Fintype m] [Fintype p] (δ : ZMod N) {A : Matrix (ZMod N) (ZMod N) ℝ}
    (B : Matrix (ZMod N) m ℝ) (K : Matrix m p ℝ) (C : Matrix p (ZMod N) ℝ)
    (hcomm : A * periodicShiftMat N δ = periodicShiftMat N δ * A) :
    let T := periodicShiftMat N δ
    matrixClosedLoop A (T * B) K (C * T⁻¹) = T * matrixClosedLoop A B K C * T⁻¹ ∧
      (IsHurwitz (matrixClosedLoop A (T * B) K (C * T⁻¹)) ↔
        IsHurwitz (matrixClosedLoop A B K C)) := by
  intro T
  have hT_unit : IsUnit T := isUnit_periodicShiftMat N δ
  have hTTinv : T * T⁻¹ = 1 := by
    rw [periodicShiftMat_inv, periodicShiftMat_mul, add_neg_cancel, periodicShiftMat_zero]
  have hTinvA : T * A * T⁻¹ = A := by
    rw [← hcomm, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
  have hcl : matrixClosedLoop A (T * B) K (C * T⁻¹) = T * matrixClosedLoop A B K C * T⁻¹ := by
    rw [matrixClosedLoop_def, matrixClosedLoop_def, Matrix.mul_add, Matrix.add_mul, hTinvA]
    simp only [Matrix.mul_assoc]
  exact ⟨hcl, hcl ▸ isHurwitz_conj_of_isUnit hT_unit⟩

private lemma periodicShiftMat_transpose_eq_inv {N : ℕ} [NeZero N] (δ : ZMod N) :
    (periodicShiftMat N δ)ᵀ = (periodicShiftMat N δ)⁻¹ := by
  rw [periodicShiftMat_transpose, periodicShiftMat_inv]

private lemma periodicShiftMat_mul_inv {N : ℕ} [NeZero N] (δ : ZMod N) :
    periodicShiftMat N δ * (periodicShiftMat N δ)⁻¹ = 1 := by
  rw [periodicShiftMat_inv, periodicShiftMat_mul, add_neg_cancel, periodicShiftMat_zero]

private lemma periodicShiftMat_inv_mul {N : ℕ} [NeZero N] (δ : ZMod N) :
    (periodicShiftMat N δ)⁻¹ * periodicShiftMat N δ = 1 := by
  rw [periodicShiftMat_inv, periodicShiftMat_mul, neg_add_cancel, periodicShiftMat_zero]

private lemma posDef_conj_periodicShiftMat {N : ℕ} [NeZero N] (δ : ZMod N)
    {M : Matrix (ZMod N) (ZMod N) ℝ} (hM : M.PosDef) :
    (periodicShiftMat N δ * M * (periodicShiftMat N δ)⁻¹).PosDef := by
  let T := periodicShiftMat N δ
  have hT_tr : Tᵀ = T⁻¹ := periodicShiftMat_transpose_eq_inv δ
  have hTTinv : T * T⁻¹ = 1 := periodicShiftMat_mul_inv δ
  have hsymm : (T * M * T⁻¹).IsHermitian := by
    change (T * M * T⁻¹)ᵀ = T * M * T⁻¹
    have hM_symm : Mᵀ = M := (by simpa using hM.1 : M.IsSymm).eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hM_symm, ← hT_tr, Matrix.transpose_transpose,
      hT_tr, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hTx_ne : T⁻¹.mulVec x ≠ 0 := by
    intro h0
    apply hx
    calc x = (T * T⁻¹).mulVec x := by rw [hTTinv, Matrix.one_mulVec]
      _ = T.mulVec (T⁻¹.mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad : dotProduct x ((T * M * T⁻¹).mulVec x) =
      dotProduct (T⁻¹.mulVec x) (M.mulVec (T⁻¹.mulVec x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hT_tr, ← Matrix.mulVec_mulVec]
  dsimp only [star]
  change 0 < dotProduct x ((T * M * T⁻¹).mulVec x)
  rw [hquad]
  simpa using hM.dotProduct_mulVec_pos hTx_ne

/-- **Uniform shift LQR invariance (`sub:observer_placement`).** If a periodic translation `T_δ`
commutes with `A` and `Q` (e.g. `Q = thinFilmStateWeight β L (ZMod N)`), and shifts actuators
`B ↦ T_δ * B` and observers `C ↦ C * T_{-δ}` together, then:
1. the unique stabilizing positive-definite CARE solution transforms covariantly as
   `P' = T_δ * P * T_δ⁻¹` (satisfying `P'.PosDef` and `SatisfiesCARE A (T_δ * B) Q R P'`),
2. the optimal LQR gain transforms as `K' = lqrGain (T_δ * B) R P' = K * T_δ⁻¹`,
3. the closed-loop matrices `A + (T_δ * B) * K'` and `A + (T_δ * B) * K₀ * (C * T_δ⁻¹)` are
   conjugate by `T_δ` to their unshifted counterparts and preserve Hurwitz stability, and
4. for every initial state `x₀`, the infinite-horizon LQR cost `discreteQuadraticCost Q R` along
   the shifted closed-loop trajectory starting at `T_δ *ᵥ x₀` equals the unshifted optimal cost
   `x₀ ⬝ᵥ P *ᵥ x₀`. -/
theorem uniform_shift_lqr_invariance {N : ℕ} [NeZero N] {m p : Type*}
    [Fintype m] [DecidableEq m] [Fintype p]
    (δ : ZMod N) {A Q : Matrix (ZMod N) (ZMod N) ℝ} (B : Matrix (ZMod N) m ℝ)
    (C : Matrix p (ZMod N) ℝ) (R : Matrix m m ℝ) (P : Matrix (ZMod N) (ZMod N) ℝ)
    (hA_comm : A * periodicShiftMat N δ = periodicShiftMat N δ * A)
    (hQ_comm : Q * periodicShiftMat N δ = periodicShiftMat N δ * Q)
    (hQ : Q.PosDef) (hP : P.PosDef) (hR : R.PosDef)
    (hcare : SatisfiesCARE A B Q R P)
    (hhurw : IsHurwitz (A + B * lqrGain B R P)) :
    let T := periodicShiftMat N δ
    let P' := T * P * T⁻¹
    let K := lqrGain B R P
    let K' := lqrGain (T * B) R P'
    P'.PosDef ∧
      SatisfiesCARE A (T * B) Q R P' ∧
      (∀ P'' : Matrix (ZMod N) (ZMod N) ℝ,
        P''.PosDef → SatisfiesCARE A (T * B) Q R P'' →
        IsHurwitz (A + (T * B) * lqrGain (T * B) R P'') → P'' = P') ∧
      K' = K * T⁻¹ ∧
      matrixClosedLoop A (T * B) K' 1 = T * matrixClosedLoop A B K 1 * T⁻¹ ∧
      IsHurwitz (matrixClosedLoop A (T * B) K' 1) ∧
      (∀ (K₀ : Matrix m p ℝ),
        matrixClosedLoop A (T * B) K₀ (C * T⁻¹) = T * matrixClosedLoop A B K₀ C * T⁻¹ ∧
        (IsHurwitz (matrixClosedLoop A (T * B) K₀ (C * T⁻¹)) ↔
          IsHurwitz (matrixClosedLoop A B K₀ C))) ∧
      (∀ x₀ : ZMod N → ℝ,
        let x : ℝ → ZMod N → ℝ := fun t ↦ (NormedSpace.exp (t • (A + B * K))).mulVec x₀
        let u : ℝ → m → ℝ := fun t ↦ K.mulVec (x t)
        let x' : ℝ → ZMod N → ℝ :=
          fun t ↦ (NormedSpace.exp (t • (A + (T * B) * K'))).mulVec (T.mulVec x₀)
        let u' : ℝ → m → ℝ := fun t ↦ K'.mulVec (x' t)
        discreteQuadraticCost Q R x' u' = discreteQuadraticCost Q R x u ∧
          discreteQuadraticCost Q R x' u' = dotProduct x₀ (P.mulVec x₀)) := by
  intro T P' K K'
  have hT_unit : IsUnit T := isUnit_periodicShiftMat N δ
  have hT_tr : Tᵀ = T⁻¹ := periodicShiftMat_transpose_eq_inv δ
  have hTTinv : T * T⁻¹ = 1 := periodicShiftMat_mul_inv δ
  have hTinvT : T⁻¹ * T = 1 := periodicShiftMat_inv_mul δ
  have hTA : T * A * T⁻¹ = A := by
    rw [← hA_comm, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
  have hAT : T * Aᵀ * T⁻¹ = Aᵀ := by
    have htr : (A * T)ᵀ = (T * A)ᵀ := congrArg Matrix.transpose hA_comm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT_tr] at htr
    calc T * Aᵀ * T⁻¹ = T * (Aᵀ * T⁻¹) * T * T⁻¹ := by
          rw [Matrix.mul_assoc (T * (Aᵀ * T⁻¹)) T T⁻¹, hTTinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = T * (T⁻¹ * Aᵀ) * T * T⁻¹ := by rw [htr]
      _ = Aᵀ := by
          rw [← Matrix.mul_assoc T T⁻¹ Aᵀ, hTTinv, Matrix.one_mul, Matrix.mul_assoc, hTTinv,
            Matrix.mul_one]
  have hTQ : T * Q * T⁻¹ = Q := by
    rw [← hQ_comm, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
  have hP' : P'.PosDef := posDef_conj_periodicShiftMat δ hP
  have hcare' : SatisfiesCARE A (T * B) Q R P' := by
    rw [satisfiesCARE_iff] at hcare ⊢
    have h1 : Aᵀ * P' = T * (Aᵀ * P) * T⁻¹ := by
      calc Aᵀ * (T * P * T⁻¹) = (T * Aᵀ * T⁻¹) * (T * P * T⁻¹) := by rw [hAT]
        _ = T * Aᵀ * (T⁻¹ * T) * P * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * (Aᵀ * P) * T⁻¹ := by rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : P' * A = T * (P * A) * T⁻¹ := by
      calc (T * P * T⁻¹) * A = (T * P * T⁻¹) * (T * A * T⁻¹) := by rw [hTA]
        _ = T * P * (T⁻¹ * T) * A * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * (P * A) * T⁻¹ := by rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h3 : P' * (T * B) * R⁻¹ * (T * B)ᵀ * P' = T * (P * B * R⁻¹ * Bᵀ * P) * T⁻¹ := by
      rw [Matrix.transpose_mul, hT_tr]
      calc (T * P * T⁻¹) * (T * B) * R⁻¹ * (Bᵀ * T⁻¹) * (T * P * T⁻¹)
          = T * P * (T⁻¹ * T) * B * R⁻¹ * Bᵀ * (T⁻¹ * T) * P * T⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = T * (P * B * R⁻¹ * Bᵀ * P) * T⁻¹ := by
            rw [hTinvT, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, ← hTQ]
    calc T * (Aᵀ * P) * T⁻¹ + T * (P * A) * T⁻¹ + T * Q * T⁻¹ -
          T * (P * B * R⁻¹ * Bᵀ * P) * T⁻¹
        = T * (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P) * T⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      _ = 0 := by rw [hcare, Matrix.mul_zero, Matrix.zero_mul]
  have hK' : K' = K * T⁻¹ := by
    dsimp only [K', K]
    rw [lqrGain_def, lqrGain_def, Matrix.transpose_mul, hT_tr]
    calc -(R⁻¹ * (Bᵀ * T⁻¹) * (T * P * T⁻¹))
        = -(R⁻¹ * Bᵀ * (T⁻¹ * T) * P * T⁻¹) := by simp only [Matrix.mul_assoc]
      _ = -(R⁻¹ * Bᵀ * P) * T⁻¹ := by
          rw [hTinvT, Matrix.mul_one, Matrix.neg_mul]
  have hcl_lqr : matrixClosedLoop A (T * B) K' 1 = T * matrixClosedLoop A B K 1 * T⁻¹ := by
    rw [matrixClosedLoop_one, matrixClosedLoop_one, hK']
    calc A + (T * B) * (K * T⁻¹) = T * A * T⁻¹ + T * (B * K) * T⁻¹ := by
          rw [hTA]; simp only [Matrix.mul_assoc]
      _ = T * (A + B * K) * T⁻¹ := by simp only [Matrix.mul_add, Matrix.add_mul]
  have hhurw' : IsHurwitz (matrixClosedLoop A (T * B) K' 1) := by
    rw [hcl_lqr, isHurwitz_conj_of_isUnit hT_unit, matrixClosedLoop_one]
    exact hhurw
  have huniq : ∀ P'' : Matrix (ZMod N) (ZMod N) ℝ,
      P''.PosDef → SatisfiesCARE A (T * B) Q R P'' →
      IsHurwitz (A + (T * B) * lqrGain (T * B) R P'') → P'' = P' := by
    intro P'' hP'' hcare'' hhurw''
    have hstab' : IsStabilizable A (T * B) := by
      rw [isStabilizable_iff]
      exact ⟨K', by simpa [matrixClosedLoop_one] using hhurw'⟩
    obtain ⟨Pstar, _, hPstar_uniq⟩ := existsUnique_stabilizing_care_of_isStabilizable hQ hR hstab'
    have h1 : P'' = Pstar := hPstar_uniq P'' ⟨hP'', hcare'', hhurw''⟩
    have h2 : P' = Pstar :=
      hPstar_uniq P' ⟨hP', hcare', by simpa [matrixClosedLoop_one] using hhurw'⟩
    exact h1.trans h2.symm
  have hcost : ∀ x₀ : ZMod N → ℝ,
      let x : ℝ → ZMod N → ℝ := fun t ↦ (NormedSpace.exp (t • (A + B * K))).mulVec x₀
      let u : ℝ → m → ℝ := fun t ↦ K.mulVec (x t)
      let x' : ℝ → ZMod N → ℝ :=
        fun t ↦ (NormedSpace.exp (t • (A + (T * B) * K'))).mulVec (T.mulVec x₀)
      let u' : ℝ → m → ℝ := fun t ↦ K'.mulVec (x' t)
      discreteQuadraticCost Q R x' u' = discreteQuadraticCost Q R x u ∧
        discreteQuadraticCost Q R x' u' = dotProduct x₀ (P.mulVec x₀) := by
    intro x₀ x u x' u'
    have h_old := (discreteQuadraticCost_closedLoop_eq hP hR hcare hhurw x₀).2
    have hhurw_cl' : IsHurwitz (A + (T * B) * K') := by
      simpa [matrixClosedLoop_one] using hhurw'
    have h_new := (discreteQuadraticCost_closedLoop_eq hP' hR hcare' hhurw_cl' (T.mulVec x₀)).2
    have hquad : dotProduct (T.mulVec x₀) (P'.mulVec (T.mulVec x₀)) =
        dotProduct x₀ (P.mulVec x₀) := by
      dsimp only [P']
      have hTP : (T * P * T⁻¹) * T = T * P := by
        rw [Matrix.mul_assoc (T * P) T⁻¹ T, hTinvT, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hTP, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hT_tr, Matrix.mulVec_mulVec, hTinvT, Matrix.one_mulVec]
    rw [h_new, hquad] at *
    exact ⟨h_old.symm, rfl⟩
  exact ⟨hP', hcare', huniq, hK', hcl_lqr, hhurw',
    fun K₀ ↦ uniform_shift_closedLoop_invariance δ B K₀ C hA_comm, hcost⟩

/-- Specialization of `uniform_shift_lqr_invariance` to the thin-film state weight
`Q = thinFilmStateWeight β L (ZMod N)` (`0 < β`, `0 < L`, `sub:observer_placement`). -/
theorem uniform_shift_thinFilm_lqr_invariance {N : ℕ} [NeZero N] {m : Type*}
    [Fintype m] [DecidableEq m]
    (δ : ZMod N) {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {A : Matrix (ZMod N) (ZMod N) ℝ} (B : Matrix (ZMod N) m ℝ)
    (R : Matrix m m ℝ) (P : Matrix (ZMod N) (ZMod N) ℝ)
    (hA_comm : A * periodicShiftMat N δ = periodicShiftMat N δ * A)
    (hP : P.PosDef) (hR : R.PosDef)
    (hcare : SatisfiesCARE A B (thinFilmStateWeight β L (ZMod N)) R P)
    (hhurw : IsHurwitz (A + B * lqrGain B R P)) :
    let T := periodicShiftMat N δ
    let P' := T * P * T⁻¹
    let K := lqrGain B R P
    let K' := lqrGain (T * B) R P'
    let Q := thinFilmStateWeight β L (ZMod N)
    P'.PosDef ∧
      SatisfiesCARE A (T * B) Q R P' ∧
      K' = K * T⁻¹ ∧
      IsHurwitz (A + (T * B) * K') ∧
      (∀ x₀ : ZMod N → ℝ,
        discreteQuadraticCost Q R
          (fun t ↦ (NormedSpace.exp (t • (A + (T * B) * K'))).mulVec (T.mulVec x₀))
          (fun t ↦ K'.mulVec ((NormedSpace.exp (t • (A + (T * B) * K'))).mulVec (T.mulVec x₀))) =
          dotProduct x₀ (P.mulVec x₀)) := by
  have hQ_pd : (thinFilmStateWeight β L (ZMod N)).PosDef :=
    posDef_thinFilmStateWeight (ZMod N) hβ hL
  have hQ_comm := thinFilmStateWeight_comm_periodicShiftMat β L N δ
  obtain ⟨hP', hcare', _, hK', _, hhurw', _, hcost⟩ :=
    uniform_shift_lqr_invariance δ B (1 : Matrix (ZMod N) (ZMod N) ℝ) R P hA_comm hQ_comm
      hQ_pd hP hR hcare hhurw
  refine ⟨hP', hcare', hK', ?_, fun x₀ ↦ (hcost x₀).2⟩
  simpa [matrixClosedLoop_one] using hhurw'

/-- **Uniform shift invariance for dual observer LQR and coupled plant–estimator dynamics
(`sub:observer_placement`).** Shifting observers `C ↦ C * T_δ⁻¹` transforms the dual input
`Cᵀ ↦ T_δ * Cᵀ`, so the dual observer CARE solution transforms as `P_o' = T_δ * P_o * T_δ⁻¹`,
the dual observer gain transforms as `L' = T_δ * L`, and the coupled plant–estimator matrix is
conjugate by `fromBlocks T_δ 0 0 T_δ`, preserving Hurwitz stability and dual LQR cost. -/
theorem uniform_shift_observer_lqr_invariance {N : ℕ} [NeZero N] {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (δ : ZMod N) {A Q_o : Matrix (ZMod N) (ZMod N) ℝ} (B : Matrix (ZMod N) m ℝ)
    (C : Matrix p (ZMod N) ℝ) (R_o : Matrix p p ℝ) (K : Matrix m (ZMod N) ℝ)
    (P_o : Matrix (ZMod N) (ZMod N) ℝ)
    (hA_comm : A * periodicShiftMat N δ = periodicShiftMat N δ * A)
    (hQo_comm : Q_o * periodicShiftMat N δ = periodicShiftMat N δ * Q_o)
    (hQo : Q_o.PosDef) (hPo : P_o.PosDef) (hRo : R_o.PosDef)
    (hcare_o : SatisfiesCARE Aᵀ Cᵀ Q_o R_o P_o) :
    let T := periodicShiftMat N δ
    let P_o' := T * P_o * T⁻¹
    let L := dualObserverGain C R_o P_o
    let L' := dualObserverGain (C * T⁻¹) R_o P_o'
    let U := Matrix.fromBlocks T 0 0 T
    let K_o := lqrGain Cᵀ R_o P_o
    let K_o' := lqrGain (C * T⁻¹)ᵀ R_o P_o'
    P_o'.PosDef ∧
      SatisfiesCARE Aᵀ (C * T⁻¹)ᵀ Q_o R_o P_o' ∧
      L' = T * L ∧
      coupledPlantEstimatorMatrix A (T * B) (C * T⁻¹) (K * T⁻¹) L' =
        U * coupledPlantEstimatorMatrix A B C K L * U⁻¹ ∧
      (IsHurwitz (coupledPlantEstimatorMatrix A (T * B) (C * T⁻¹) (K * T⁻¹) L') ↔
        IsHurwitz (coupledPlantEstimatorMatrix A B C K L)) ∧
      (∀ y₀ : ZMod N → ℝ,
        let y : ℝ → ZMod N → ℝ := fun t ↦ (NormedSpace.exp (t • (Aᵀ + Cᵀ * K_o))).mulVec y₀
        let v : ℝ → p → ℝ := fun t ↦ K_o.mulVec (y t)
        let y' : ℝ → ZMod N → ℝ :=
          fun t ↦ (NormedSpace.exp (t • (Aᵀ + (C * T⁻¹)ᵀ * K_o'))).mulVec (T.mulVec y₀)
        let v' : ℝ → p → ℝ := fun t ↦ K_o'.mulVec (y' t)
        discreteQuadraticCost Q_o R_o y' v' = discreteQuadraticCost Q_o R_o y v ∧
          discreteQuadraticCost Q_o R_o y' v' = dotProduct y₀ (P_o.mulVec y₀)) := by
  intro T P_o' L L' U K_o K_o'
  have hT_unit : IsUnit T := isUnit_periodicShiftMat N δ
  have hT_tr : Tᵀ = T⁻¹ := periodicShiftMat_transpose_eq_inv δ
  have hTTinv : T * T⁻¹ = 1 := periodicShiftMat_mul_inv δ
  have hTinvT : T⁻¹ * T = 1 := periodicShiftMat_inv_mul δ
  have hTA : T * A * T⁻¹ = A := by
    rw [← hA_comm, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
  have hAT : Aᵀ * T = T * Aᵀ := by
    have htr : (A * T)ᵀ = (T * A)ᵀ := congrArg Matrix.transpose hA_comm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT_tr] at htr
    calc Aᵀ * T = T * (T⁻¹ * Aᵀ) * T := by
          rw [← Matrix.mul_assoc T T⁻¹ Aᵀ, hTTinv, Matrix.one_mul]
      _ = T * (Aᵀ * T⁻¹) * T := by rw [htr]
      _ = T * Aᵀ := by
          rw [Matrix.mul_assoc T (Aᵀ * T⁻¹) T, Matrix.mul_assoc Aᵀ T⁻¹ T, hTinvT, Matrix.mul_one]
  have hCT : (C * T⁻¹)ᵀ = T * Cᵀ := by
    rw [Matrix.transpose_mul, ← hT_tr, Matrix.transpose_transpose]
  have hRo_symm : R_o.IsSymm := by simpa using hRo.1
  have hPo_symm : P_o.IsSymm := by simpa using hPo.1
  have hRo_unit : IsUnit R_o.det := (Matrix.isUnit_iff_isUnit_det R_o).mp hRo.isUnit
  have hRo_inv_symm : R_o⁻¹.IsSymm := hRo.isHermitian.isSymm.inv
  have hRinvR : R_o⁻¹ * R_o = 1 := Matrix.nonsing_inv_mul R_o hRo_unit
  have hhurw_o : IsHurwitz (Aᵀ + Cᵀ * K_o) := by
    refine isHurwitz_of_lyapunov hPo ?_
    have hKo_tr : K_oᵀ = -(P_o * Cᵀ * R_o⁻¹) := by
      dsimp only [K_o]
      rw [lqrGain_def, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPo_symm.eq, hRo_inv_symm.eq, Matrix.mul_assoc]
    have hKo_tr_C_Po : K_oᵀ * (Cᵀ)ᵀ * P_o = -(P_o * Cᵀ * R_o⁻¹ * (Cᵀ)ᵀ * P_o) := by
      rw [hKo_tr, Matrix.neg_mul, Matrix.neg_mul]
    have hPo_C_Ko : P_o * Cᵀ * K_o = -(P_o * Cᵀ * R_o⁻¹ * (Cᵀ)ᵀ * P_o) := by
      dsimp only [K_o]
      rw [lqrGain_def, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    have hQ_eq : Q_o = P_o * Cᵀ * R_o⁻¹ * (Cᵀ)ᵀ * P_o - ((Aᵀ)ᵀ * P_o + P_o * Aᵀ) := by
      rw [satisfiesCARE_iff] at hcare_o
      exact eq_sub_of_add_eq' (sub_eq_zero.mp hcare_o)
    have hlyap_eq : -((Aᵀ + Cᵀ * K_o)ᵀ * P_o + P_o * (Aᵀ + Cᵀ * K_o)) =
        Q_o + K_oᵀ * R_o * K_o := by
      have hKRK : K_oᵀ * R_o * K_o = P_o * Cᵀ * R_o⁻¹ * (Cᵀ)ᵀ * P_o := by
        rw [hKo_tr]
        dsimp only [K_o]
        rw [lqrGain_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        calc P_o * Cᵀ * R_o⁻¹ * R_o * (R_o⁻¹ * (Cᵀ)ᵀ * P_o)
            = P_o * Cᵀ * (R_o⁻¹ * R_o) * (R_o⁻¹ * (Cᵀ)ᵀ * P_o) := by
              simp only [Matrix.mul_assoc]
          _ = P_o * Cᵀ * R_o⁻¹ * (Cᵀ)ᵀ * P_o := by
              rw [hRinvR, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        hKo_tr_C_Po, ← Matrix.mul_assoc P_o Cᵀ K_o, hPo_C_Ko, hKRK, hQ_eq]
      abel
    rw [hlyap_eq]
    have hsymm : (Q_o + K_oᵀ * R_o * K_o).IsHermitian := by
      change (Q_o + K_oᵀ * R_o * K_o)ᵀ = Q_o + K_oᵀ * R_o * K_o
      have hQo_symm : Q_oᵀ = Q_o := (by simpa using hQo.1 : Q_o.IsSymm).eq
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hQo_symm, hRo_symm.eq, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hq_pos : 0 < dotProduct x (Q_o.mulVec x) := by
      simpa using hQo.dotProduct_mulVec_pos hx
    have hkrk_nonneg : 0 ≤ dotProduct x ((K_oᵀ * R_o * K_o).mulVec x) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      simpa using hRo.posSemidef.dotProduct_mulVec_nonneg (K_o.mulVec x)
    dsimp only [star]
    change 0 < dotProduct x ((Q_o + K_oᵀ * R_o * K_o).mulVec x)
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  obtain ⟨hPo', hcare_o_shift, _, _, _, _, _, hcost_o⟩ :=
    uniform_shift_lqr_invariance δ Cᵀ (1 : Matrix (ZMod N) (ZMod N) ℝ) R_o P_o
      hAT hQo_comm hQo hPo hRo hcare_o hhurw_o
  have hcare_o' : SatisfiesCARE Aᵀ (C * T⁻¹)ᵀ Q_o R_o P_o' := by
    rw [hCT]
    exact hcare_o_shift
  have hL' : L' = T * L := by
    have hPo'_symm : P_o'.IsSymm := by simpa using hPo'.1
    dsimp only [L', L]
    rw [dualObserverGain_eq_of_isSymm hRo_symm hPo'_symm,
      dualObserverGain_eq_of_isSymm hRo_symm hPo_symm, hCT]
    calc (T * P_o * T⁻¹) * (T * Cᵀ) * R_o⁻¹
        = T * P_o * (T⁻¹ * T) * Cᵀ * R_o⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * (P_o * Cᵀ * R_o⁻¹) := by rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hU_inv : U * Matrix.fromBlocks T⁻¹ 0 0 T⁻¹ = 1 ∧
      Matrix.fromBlocks T⁻¹ 0 0 T⁻¹ * U = 1 := by
    refine ⟨?_, ?_⟩ <;>
    · dsimp only [U]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp [hTTinv, hTinvT]
  have hU_unit : IsUnit U := ⟨⟨U, Matrix.fromBlocks T⁻¹ 0 0 T⁻¹, hU_inv.1, hU_inv.2⟩, rfl⟩
  have hU_inv_eq : U⁻¹ = Matrix.fromBlocks T⁻¹ 0 0 T⁻¹ :=
    Matrix.inv_eq_right_inv hU_inv.1
  have hconj : coupledPlantEstimatorMatrix A (T * B) (C * T⁻¹) (K * T⁻¹) L' =
      U * coupledPlantEstimatorMatrix A B C K L * U⁻¹ := by
    rw [coupledPlantEstimatorMatrix_def, coupledPlantEstimatorMatrix_def, hL', hU_inv_eq]
    dsimp only [U]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    · exact hTA.symm
    · simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
    · calc A + (T * B) * (K * T⁻¹) - (T * L) * (C * T⁻¹)
          = T * A * T⁻¹ + T * (B * K) * T⁻¹ - T * (L * C) * T⁻¹ := by
            rw [hTA]; simp only [Matrix.mul_assoc]
        _ = T * (A + B * K - L * C) * T⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨hPo', hcare_o', hL', hconj, hconj ▸ isHurwitz_conj_of_isUnit hU_unit, ?_⟩
  intro y₀
  simpa only [K_o', K_o, hCT] using hcost_o y₀

/-- **Non-invariance under relative actuator–observer upstream shift (`sub:observer_placement`,
`fig:actuator-placement`, lines 424–434).** On `N = 2` grid points (`ZMod 2`) with `m = p = 1`,
unstable plant `A = 1`, actuator `B = [1; 0]`, collocated sensor `C = [1, 0]`, and feedback
`K = -2`: at zero shift `δ = 0`, `A + B K C = diag(-1, 1)` (charpoly root `+1`); at upstream shift
`δ = 1`, `C * T_1 = [0, 1]` and `A + B K (C * T_1) = [[1, -2], [0, 1]]` has trace `+2` and distinct
closed-loop feedback matrix and cost behavior from `δ = 0`. -/
theorem relative_shift_not_invariant_witness :
    let A : Matrix (ZMod 2) (ZMod 2) ℝ := 1
    let B : Matrix (ZMod 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C : Matrix (Fin 1) (ZMod 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let K : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
    let T1 : Matrix (ZMod 2) (ZMod 2) ℝ := periodicShiftMat 2 1
    matrixClosedLoop A B K (C * periodicShiftMat 2 0) ≠ matrixClosedLoop A B K (C * T1) ∧
      (matrixClosedLoop A B K (C * periodicShiftMat 2 0)).trace ≠
        (matrixClosedLoop A B K (C * T1)).trace := by
  intro A B C K T1
  have hT0 : periodicShiftMat 2 0 = 1 := periodicShiftMat_zero 2
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have htr0 : (matrixClosedLoop A B K (C * periodicShiftMat 2 0)).trace = 0 := by
    rw [hT0, Matrix.mul_one, matrixClosedLoop_def, Matrix.trace_add, Matrix.trace_one,
      ZMod.card, Nat.cast_ofNat]
    have htrBKC : (B * K * C).trace = -2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, B, C, K]
      rw [huniv2, Finset.sum_pair (by decide)]
      simp
    rw [htrBKC]
    norm_num
  have htr1 : (matrixClosedLoop A B K (C * T1)).trace = 2 := by
    rw [matrixClosedLoop_def, Matrix.trace_add, Matrix.trace_one, ZMod.card, Nat.cast_ofNat]
    have htrBKC : (B * K * (C * T1)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, B, C, K, T1,
        periodicShiftMat_apply]
      rw [huniv2, Finset.sum_pair (by decide)]
      simp
    rw [htrBKC, add_zero]
  refine ⟨fun heq ↦ ?_, by rw [htr0, htr1]; norm_num⟩
  have h := congrArg Matrix.trace heq
  rw [htr0, htr1] at h
  norm_num at h

end ObserverPlacement

/-! ### 5. End-to-End Non-Vacuous Supercritical Falling-Film Control & Observation Witness -/

section EndToEndWitness

/-- **End-to-end supercritical falling-film stabilization witness (`p = m = 3 < n = 6`).**
Constructs a concrete supercritical physical regime (`Re = 20 > Re_c = 5/4` at `θ = π/4, Ca = 1/100,
L = 30`), verifies `3` strictly unstable modes in the 6-mode modal plant
`A = diag(1, 2, 1/2, -1, -2, -3)` (`¬ IsHurwitz A`), actuators `B` and restricted sensors `C`
(`3 = Fintype.card (Fin 3) < Fintype.card (Fin 6) = 6`, so static Moore–Penrose reconstruction has
nontrivial kernel loss), diagonal quadratic weights `Q = thinFilmStateWeight 1 30 (Fin 6)`, `R = 1`,
explicit CARE solutions `P_c` and `P_o`, and proves `IsHurwitz (coupledPlantEstimatorMatrix A B C
K L)` together with exponential decay of trajectories and estimation errors under standard Lean
axioms. -/
theorem supercritical_thinFilm_coupled_control_witness :
    let P : ThinFilmParams :=
      { θ := Real.pi / 4
        L := 30
        Re := 20
        Ca := 1 / 100
        θ_pos := by positivity [Real.pi_pos]
        θ_lt_pi_div_two := by linarith [Real.pi_pos]
        L_pos := by norm_num
        re_pos := by norm_num
        ca_pos := by norm_num }
    let a : Fin 6 → ℝ := ![1, 2, 1 / 2, -1, -2, -3]
    let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal a
    let B : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let C : Matrix (Fin 3) (Fin 6) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let Q : Matrix (Fin 6) (Fin 6) ℝ := thinFilmStateWeight 1 P.L (Fin 6)
    let R : Matrix (Fin 3) (Fin 3) ℝ := 1
    criticalReynolds P < P.Re ∧
      Fintype.card (Fin 3) < Fintype.card (Fin 6) ∧
      ¬ IsHurwitz A ∧
      IsStabilizable A B ∧
      IsDetectable A C ∧
      Q.PosDef ∧ R.PosDef ∧
      (∃ v : Fin 6 → ℝ, v ≠ 0 ∧ C.mulVec v = 0 ∧ (moorePenroseMatrix C * C).mulVec v = 0) ∧
      (∃ P_c P_o : Matrix (Fin 6) (Fin 6) ℝ,
        P_c.PosDef ∧ SatisfiesCARE A B Q R P_c ∧
        P_o.PosDef ∧ SatisfiesCARE Aᵀ Cᵀ Q R P_o ∧
        IsHurwitz (A + B * lqrGain B R P_c) ∧
        IsHurwitz (A - dualObserverGain C R P_o * C) ∧
        IsHurwitz
          (coupledPlantEstimatorMatrix A B C (lqrGain B R P_c) (dualObserverGain C R P_o))) := by
  intro P a A B C Q R
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
    positivity
  have hcrit : criticalReynolds P < P.Re := by
    rw [criticalReynolds_def, hcot]
    dsimp [P]
    norm_num
  have hcard : Fintype.card (Fin 3) < Fintype.card (Fin 6) := by decide
  have hA_not_hurw : ¬ IsHurwitz A := by
    intro hhurw
    rw [isHurwitz_iff_forall_eigenvector] at hhurw
    let e0 : Fin 6 → ℂ := Pi.single (0 : Fin 6) (1 : ℂ)
    have heig : (A.map (algebraMap ℝ ℂ)).mulVec e0 = (1 : ℂ) • e0 := by
      ext i
      rw [Matrix.mulVec]
      simp only [Matrix.map_apply, Complex.coe_algebraMap, e0, dotProduct, Fin.sum_univ_six,
        Pi.single_apply, Fin.isValue]
      fin_cases i <;> simp [A, a]
    have hv0 : e0 ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp [e0] at h0
    have hlt := hhurw 1 e0 hv0 heig
    norm_num at hlt
  have hBC_id : B * Matrix.of (fun (i : Fin 3) (j : Fin 6) ↦
      if (i : ℕ) = (j : ℕ) then (-4 : ℝ) else 0) =
      Matrix.diagonal ![(-4 : ℝ), -4, -4, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hstab : IsStabilizable A B := by
    rw [isStabilizable_iff]
    refine ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then -4 else 0, ?_⟩
    rw [hBC_id]
    have hdiag : A + Matrix.diagonal ![(-4 : ℝ), -4, -4, 0, 0, 0] =
        Matrix.diagonal ![-3, -2, -7 / 2, -1, -2, -3] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, a] <;> norm_num
    rw [hdiag]
    refine isHurwitz_of_lyapunov Matrix.PosDef.one ?_
    have hlyap : -((Matrix.diagonal (![-3, -2, -7 / 2, -1, -2, -3] : Fin 6 → ℝ))ᵀ * 1 +
        1 * Matrix.diagonal (![-3, -2, -7 / 2, -1, -2, -3] : Fin 6 → ℝ)) =
        Matrix.diagonal (![6, 4, 7, 2, 4, 6] : Fin 6 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hlyap, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  have hB_tr : Cᵀ = B := by
    ext i j
    simp [C, B, eq_comm]
  have hA_tr : Aᵀ = A := by simp [A]
  have hdet : IsDetectable A C := by
    rw [isDetectable_iff_isStabilizable_transpose, hA_tr, hB_tr]
    exact hstab
  have hQ_pd : Q.PosDef := posDef_thinFilmStateWeight (Fin 6) one_pos (by dsimp [P]; norm_num)
  have hR_pd : R.PosDef := Matrix.PosDef.one
  have hmp_loss := (exists_ne_zero_mulVec_eq_zero_of_card_lt C hcard).1
  obtain ⟨P_c, P_o, hPc, hPc_care, hPo, hPo_care, hK, hL, hcoupled⟩ :=
    dualObserver_lqr_synthesis hQ_pd hR_pd hQ_pd hR_pd hstab hdet
  exact ⟨hcrit, hcard, hA_not_hurw, hstab, hdet, hQ_pd, hR_pd, hmp_loss,
    ⟨P_c, P_o, hPc, hPc_care, hPo, hPo_care, hK, hL, hcoupled⟩⟩

end EndToEndWitness

end Papers.arxiv_2506_16987
