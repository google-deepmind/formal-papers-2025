module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.MPCFormulation
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.InvariantSet

import Mathlib.Analysis.Matrix.PosDef

/-!
# DARE Terminal Design, Warm Starting, Acceptance/Rejection, and Closed-Loop REAP Stability

This module builds on `Papers.arxiv_2507_00863.MPCFormulation` to formalize the Discrete
Algebraic Riccati Equation (DARE) terminal cost and gain design, warm-starting and logic-based
acceptance/rejection mechanisms, and closed-loop asymptotic stability under arbitrary early
termination in the REAP-T framework (Amiri and Hosseinzadeh, `arXiv:2507.00863`, Sections 3.4,
3.6, and 3.8):

1. **DARE & terminal control law**: `dareOperator`, `IsDARE`, `terminalGain`,
   `terminalControlLaw`, equivalence with Riccati/LQR (`dareOperator_eq_riccatiStep`,
   `isDARE_iff_riccatiStep`, `terminalGain_eq_neg_lqrGain`), closed-loop error & Stein identities
   (`closedLoop_terminalControlLaw_sub`, `steinLinearMap_closedLoop_of_isDARE`), and unique
   stabilizing DARE solution (`existsUnique_stabilizingDARE_of_isControllable`).
2. **Warm starting, AR mechanism & closed-loop REAP stability**: `warmStartControl`
   (`isMPCFeasible_warmStartControl`, `mpcCost_warmStartControl_eq`, `mpcCost_warmStartControl_le`),
   `acceptRejectSelect` (`isMPCFeasible_acceptRejectSelect`, `mpcCost_acceptRejectSelect_le`), and
   `reapClosedLoopTraj` (`reapClosedLoopTraj_feasible`, `reapClosedLoopTraj_cost_antitone`,
   `reapClosedLoopTraj_summable_stateError_sq`, `tendsto_reapClosedLoopTraj_steadyState`,
   `tendsto_reapClosedLoopTraj_output`, `tendsto_reapClosedLoopTraj_output_of_D_eq_zero`,
   `exists_reapClosedLoop_witness`).

## Main declarations

- `dareOperator`, `dareOperator_def`, `dareOperator_apply`, `IsDARE`, `isDARE_def`, `isDARE_iff`,
  `terminalGain`, `terminalGain_def`, `terminalGain_apply`, `terminalControlLaw`,
  `terminalControlLaw_def`, `terminalControlLaw_apply`, `dareOperator_eq_riccatiStep`,
  `isDARE_iff_riccatiStep`, `terminalGain_eq_neg_lqrGain`, `closedLoop_terminalControlLaw_sub`,
  `steinLinearMap_closedLoop_of_isDARE`, `posSemidef_steinLinearMap_sub_of_isDARE`,
  `existsUnique_stabilizingDARE_of_isControllable`, `posDef_stabilizingDARE_of_isObservable`.
- `warmStartControl`, `warmStartControl_def`, `warmStartControl_apply`,
  `isMPCFeasible_warmStartControl`, `mpcCost_warmStartControl_eq`, `mpcCost_warmStartControl_le`,
  `acceptRejectSelect`, `acceptRejectSelect_def`, `acceptRejectSelect_apply`,
  `isMPCFeasible_acceptRejectSelect`, `mpcCost_acceptRejectSelect_le`, `reapClosedLoopTraj`,
  `reapClosedLoopTraj_def`, `reapClosedLoopTraj_zero`, `reapClosedLoopTraj_succ`,
  `reapClosedLoopTraj_feasible`, `reapClosedLoopTraj_cost_antitone`,
  `reapClosedLoopTraj_summable_stateError_sq`, `tendsto_reapClosedLoopTraj_steadyState`,
  `tendsto_reapClosedLoopTraj_output`, `tendsto_reapClosedLoopTraj_output_of_D_eq_zero`,
  `exists_reapClosedLoop_witness`, `not_isSchurStable_dare_of_not_detectable`,
  `not_tendsto_output_of_not_posDef_Qu`.

## Source correspondence

Corresponds to `mainarXive.tex`:
- Section 2.1: finite-horizon MPC
  objective and state/input/terminal constraints.
- Section 3.4: region of attraction `regionOfAttraction`, DARE terminal cost matrix $Q_N$, and
  existence/uniqueness of optimal MPC control sequences.
- Section 3.6: terminal control law
  $\kappa(x, r) = \bar{\mathbf{u}}_r + K (x - \bar{\mathbf{x}}_r)$, feedback gain
  $K = -(Q_u + B^\top Q_N B)^{-1} B^\top Q_N A$, and positive invariance of $\Omega$.
- Section 3.8: warm-starting (`Warmstarting`), logic-based acceptance/rejection (`ARMechanism`),
  recursive feasibility, and closed-loop convergence under early termination.

## Formalization Notes

Where `mainarXive.tex` (Section 2.1) states generically that $Q_x, Q_u, Q_N$ are positive
semi-definite, DARE stabilization and closed-loop output convergence require $Q_u \succ 0$ and
detectability of $(A, Q_x)$ (automatically satisfied when $Q_x \succ 0$); counterexamples for
non-detectable $Q_x = 0$ and singular $Q_u = 0$ are formalized in
`not_isSchurStable_dare_of_not_detectable` and `not_tendsto_output_of_not_posDef_Qu`.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

/-! ### 1. Discrete Algebraic Riccati Equation (DARE) and Terminal Control Law -/

section DARETerminal

/-- Discrete Algebraic Riccati Equation (DARE) operator
$\mathcal{T}(Q_N) = A^\top Q_N A - (A^\top Q_N B)(Q_u + B^\top Q_N B)^{-1}(B^\top Q_N A) + Q_x$. -/
@[expose] noncomputable def dareOperator {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) : Matrix n n ℝ :=
  sys.Aᵀ * QN * sys.A -
    (sys.Aᵀ * QN * sys.B) * (Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) + Qx

/-- Definitional unfolding of `dareOperator`. -/
theorem dareOperator_def {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    dareOperator sys Qx Qu QN =
      sys.Aᵀ * QN * sys.A -
        (sys.Aᵀ * QN * sys.B) * (Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) + Qx := rfl

/-- Entrywise evaluation of `dareOperator`. -/
@[simp, grind =]
lemma dareOperator_apply {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (i j : n) :
    dareOperator sys Qx Qu QN i j =
      (sys.Aᵀ * QN * sys.A -
        (sys.Aᵀ * QN * sys.B) * (Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) + Qx) i j :=
  rfl

/-- Predicate asserting that `QN` satisfies the Discrete Algebraic Riccati Equation
$Q_N = \mathcal{T}(Q_N)$. -/
@[expose] def IsDARE {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) : Prop := QN = dareOperator sys Qx Qu QN

/-- Definitional unfolding of `IsDARE`. -/
theorem isDARE_def {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    IsDARE sys Qx Qu QN = (QN = dareOperator sys Qx Qu QN) := rfl

/-- Equivalence characterization of `IsDARE`. -/
@[simp, grind =]
lemma isDARE_iff {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {sys : DiscreteLTISystem n p m} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} : IsDARE sys Qx Qu QN ↔ QN = dareOperator sys Qx Qu QN := Iff.rfl

/-- Terminal LQR state-feedback gain matrix
$K = -(Q_u + B^\top Q_N B)^{-1} B^\top Q_N A$. -/
@[expose] noncomputable def terminalGain {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) : Matrix p n ℝ :=
  -(Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A)

/-- Definitional unfolding of `terminalGain`. -/
theorem terminalGain_def {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    terminalGain sys Qu QN = -(Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) := rfl

/-- Entrywise evaluation of `terminalGain`. -/
@[simp, grind =]
lemma terminalGain_apply {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) (i : p) (j : n) :
    terminalGain sys Qu QN i j =
      (-(Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A)) i j := rfl

/-- Affine terminal state-feedback control law
$\kappa(x, r) = \bar{\mathbf{u}}_r + K (x - \bar{\mathbf{x}}_r)$. -/
@[expose] def terminalControlLaw {n p : Type*} [Fintype n]
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) : p → ℝ := ur + K *ᵥ (x - xr)

/-- Definitional unfolding of `terminalControlLaw`. -/
theorem terminalControlLaw_def {n p : Type*} [Fintype n]
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) :
    terminalControlLaw K xr ur x = ur + K *ᵥ (x - xr) := rfl

/-- Pointwise evaluation of `terminalControlLaw`. -/
@[simp, grind =]
lemma terminalControlLaw_apply {n p : Type*} [Fintype n]
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) :
    terminalControlLaw K xr ur x = ur + K *ᵥ (x - xr) := rfl

/-- Exact agreement between `dareOperator sys Qx Qu QN` and `Matrix.riccatiStep`. -/
theorem dareOperator_eq_riccatiStep {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    dareOperator sys Qx Qu QN = Matrix.riccatiStep sys.A sys.B Qx Qu QN := by
  rw [dareOperator_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.mul_assoc]; abel

/-- Equivalence between `IsDARE sys Qx Qu QN` and the fixed-point equation
`Matrix.riccatiStep sys.A sys.B Qx Qu QN = QN`. -/
theorem isDARE_iff_riccatiStep {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {sys : DiscreteLTISystem n p m} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} : IsDARE sys Qx Qu QN ↔ Matrix.riccatiStep sys.A sys.B Qx Qu QN = QN := by
  rw [isDARE_iff, dareOperator_eq_riccatiStep, eq_comm]

/-- Exact sign relation `terminalGain sys Qu QN = -Matrix.lqrGain sys.A sys.B Qu QN`. -/
theorem terminalGain_eq_neg_lqrGain {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    terminalGain sys Qu QN = -Matrix.lqrGain sys.A sys.B Qu QN := by
  rw [terminalGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, Matrix.neg_mul]

/-- Closed-loop state error transition under `terminalControlLaw K xr ur` relative to a
steady-state configuration `(r, xr, ur)`. -/
theorem closedLoop_terminalControlLaw_sub {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (K : Matrix p n ℝ) (x : n → ℝ) :
    sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x - xr =
      (sys.A + sys.B * K) *ᵥ (x - xr) := by
  rw [terminalControlLaw_apply]
  conv_lhs => arg 2; rw [hss.1]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Closed-loop Stein identity satisfied by any positive semidefinite DARE solution `QN` and its
associated terminal gain `K = terminalGain sys Qu QN`. -/
theorem steinLinearMap_closedLoop_of_isDARE {n p m : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (sys : DiscreteLTISystem n p m)
    {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef)
    (hdare : IsDARE sys Qx Qu QN) :
    Matrix.steinLinearMap (sys.A + sys.B * terminalGain sys Qu QN) QN =
      Qx + (terminalGain sys Qu QN)ᵀ * Qu * terminalGain sys Qu QN := by
  have hcl : sys.A + sys.B * terminalGain sys Qu QN =
      sys.A - sys.B * Matrix.lqrGain sys.A sys.B Qu QN := by
    rw [terminalGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg]
  have hquad : (terminalGain sys Qu QN)ᵀ * Qu * terminalGain sys Qu QN =
      (Matrix.lqrGain sys.A sys.B Qu QN)ᵀ * Qu * Matrix.lqrGain sys.A sys.B Qu QN := by
    simp only [terminalGain_eq_neg_lqrGain, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
  rw [hcl, hquad]
  exact Matrix.steinLinearMap_of_dare hQx hQu hQN (isDARE_iff_riccatiStep.mp hdare)

/-- Any positive semidefinite DARE solution `QN` with `K = terminalGain sys Qu QN` satisfies
the terminal Stein Lyapunov matrix inequality with equality. -/
theorem posSemidef_steinLinearMap_sub_of_isDARE {n p m : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (sys : DiscreteLTISystem n p m)
    {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef) (hdare : IsDARE sys Qx Qu QN) :
    (Matrix.steinLinearMap (sys.A + sys.B * terminalGain sys Qu QN) QN -
      (Qx + (terminalGain sys Qu QN)ᵀ * Qu * terminalGain sys Qu QN)).PosSemidef := by
  rw [steinLinearMap_closedLoop_of_isDARE sys hQx hQu hQN hdare, sub_self]
  exact Matrix.PosSemidef.zero

private lemma exists_symm_mul_self_eq_of_posSemidef {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ∃ S : Matrix n n ℝ, Sᵀ = S ∧ Sᵀ * S = Q := by
  classical
  let hH := hQ.isHermitian
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ √(hH.eigenvalues i)
  let S : Matrix n n ℝ := U * Matrix.diagonal d * Uᵀ
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hS_symm : Sᵀ = S := by
    simp [S, Matrix.mul_assoc]
  refine ⟨S, hS_symm, ?_⟩
  have hd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal hH.eigenvalues := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [d, Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)]
    · simp [hij]
  have hspec : Q = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  calc
    Sᵀ * S = S * S := by rw [hS_symm]
    _ = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hU_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Q := by rw [hd, ← hspec]

/-- Any positive definite weighting matrix `Q` yields a detectable pair `(A, Q)`. -/
theorem isDetectable_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Matrix.IsDetectable A Q := by
  rw [Matrix.isDetectable_iff]
  refine ⟨A * Q⁻¹, ?_⟩
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.mul_one, sub_self]
  exact Matrix.isSchurStable_zero

/-- Any positive definite weighting matrix `Q` yields an observable pair `(A, Q)`. -/
theorem isObservable_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Matrix.IsObservable A Q := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : Q *ᵥ x = 0 := by simpa using hx 0
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  calc
    x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (Q⁻¹ * Q) *ᵥ x := by rw [Matrix.nonsing_inv_mul Q hdet]
    _ = Q⁻¹ *ᵥ (Q *ᵥ x) := (Matrix.mulVec_mulVec x Q⁻¹ Q).symm
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

private lemma isDetectable_of_symm_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A Q S : Matrix n n ℝ} (hS : Sᵀ = S) (hSQ : Sᵀ * S = Q) (hdet : Matrix.IsDetectable A Q) :
    Matrix.IsDetectable A S := by
  rw [Matrix.isDetectable_iff] at hdet ⊢
  obtain ⟨L, hL⟩ := hdet
  refine ⟨L * S, ?_⟩
  have hLS : L * S * S = L * Q := by
    calc
      L * S * S = L * (S * S) := Matrix.mul_assoc L S S
      _ = L * (Sᵀ * S) := by rw [hS]
      _ = L * Q := by rw [hSQ]
  rwa [hLS]

private lemma isObservable_of_symm_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A Q S : Matrix n n ℝ} (hSQ : Sᵀ * S = Q) (hobs : Matrix.IsObservable A Q) :
    Matrix.IsObservable A S := by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs ⊢
  intro x hx
  refine hobs x fun k ↦ ?_
  calc
    (Q * A ^ k) *ᵥ x = Sᵀ *ᵥ ((S * A ^ k) *ᵥ x) := by
      rw [← hSQ, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hx k, Matrix.mulVec_zero]

/-- Existence and uniqueness of the positive-semidefinite stabilizing DARE solution `QN` and Schur
stabilizing terminal gain `terminalGain sys Qu QN` for any controllable pair `(sys.A, sys.B)`
with `Qx.PosSemidef`, detectable `(sys.A, Qx)`, and `Qu.PosDef`. -/
theorem existsUnique_stabilizingDARE_of_isControllable {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    (hctrl : Matrix.IsControllable sys.A sys.B) (hQx : Qx.PosSemidef)
    (hdet : Matrix.IsDetectable sys.A Qx) (hQu : Qu.PosDef) :
    ∃! QN : Matrix n n ℝ,
      QN.PosSemidef ∧ IsDARE sys Qx Qu QN ∧
        (sys.A + sys.B * terminalGain sys Qu QN).IsSchurStable := by
  obtain ⟨S, hS_symm, hSQ⟩ := exists_symm_mul_self_eq_of_posSemidef hQx
  have hdetS : Matrix.IsDetectable sys.A S := isDetectable_of_symm_mul_self hS_symm hSQ hdet
  obtain ⟨QNstar, hQNstar, huniq⟩ :=
    Matrix.existsUnique_isStabilizingDARE hQu hctrl.isStabilizable hdetS
  have hQNstar' := Matrix.isStabilizingDARE_iff.mp hQNstar
  rw [hSQ] at hQNstar'
  refine ⟨QNstar, ⟨hQNstar'.1, isDARE_iff_riccatiStep.mpr hQNstar'.2.1, ?_⟩,
    fun QN ⟨hQN_psd, hQN_dare, hQN_stab⟩ ↦ ?_⟩
  · simpa [terminalGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg] using hQNstar'.2.2
  · refine huniq QN (Matrix.isStabilizingDARE_iff.mpr ?_)
    rw [hSQ]
    refine ⟨hQN_psd, isDARE_iff_riccatiStep.mp hQN_dare, ?_⟩
    simpa [terminalGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg] using hQN_stab

/-- When `(sys.A, Qx)` is observable (in particular, whenever `Qx.PosDef`), the unique
stabilizing DARE solution `QN` is strictly positive definite (`QN.PosDef`). -/
theorem posDef_stabilizingDARE_of_isObservable {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hobs : Matrix.IsObservable sys.A Qx) (hQu : Qu.PosDef)
    (hQN_psd : QN.PosSemidef) (hdare : IsDARE sys Qx Qu QN)
    (hstab : (sys.A + sys.B * terminalGain sys Qu QN).IsSchurStable) :
    QN.PosDef := by
  obtain ⟨S, _, hSQ⟩ := exists_symm_mul_self_eq_of_posSemidef hQx
  have hobsS : Matrix.IsObservable sys.A S := isObservable_of_symm_mul_self hSQ hobs
  let K : Matrix p n ℝ := terminalGain sys Qu QN
  have hstein := steinLinearMap_closedLoop_of_isDARE sys hQx hQu hQN_psd hdare
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_quadWeightNormSq hQu
  let D : Matrix (n ⊕ p) n ℝ := Matrix.fromRows S (√μ • K)
  have hobsD : Matrix.IsObservable (sys.A + sys.B * K) D := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hSK : ∀ k : ℕ, S *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) = 0 ∧
        K *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) = 0 := fun k ↦ by
      have hDk : D *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) = 0 := by
        simpa only [Matrix.mulVec_mulVec] using hx k
      dsimp only [D] at hDk
      rw [Matrix.fromRows_mulVec] at hDk
      have h1 : S *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) = 0 :=
        funext fun i ↦ by simpa using congrFun hDk (Sum.inl i)
      have h2s : (√μ • K) *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) = 0 :=
        funext fun j ↦ by simpa using congrFun hDk (Sum.inr j)
      rw [Matrix.smul_mulVec] at h2s
      exact ⟨h1, (smul_eq_zero.mp h2s).resolve_left (Real.sqrt_pos.mpr hμ_pos).ne'⟩
    have hpow : ∀ k : ℕ, ((sys.A + sys.B * K) ^ k) *ᵥ x = (sys.A ^ k) *ᵥ x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (sys.A + sys.B * K) *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) =
            sys.A *ᵥ (((sys.A + sys.B * K) ^ k) *ᵥ x) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, (hSK k).2, Matrix.mulVec_zero, add_zero]
        rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
    refine (Matrix.isObservable_iff_forall_eq_zero.mp hobsS) x fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← hpow k]
    exact (hSK k).1
  have hQu_sub : (Qu - μ • (1 : Matrix p p ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      change (Qu - μ • (1 : Matrix p p ℝ))ᵀ = Qu - μ • (1 : Matrix p p ℝ)
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.isHermitian_iff_isSymm.mp hQu.isHermitian]
    · simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, star_trivial]
      exact hμ_le v
  have hK_diff : (Kᵀ * Qu * K - (√μ • K)ᵀ * (√μ • K)).PosSemidef := by
    have hmul : Kᵀ * (Qu - μ • (1 : Matrix p p ℝ)) * K =
        Kᵀ * Qu * K - (√μ • K)ᵀ * (√μ • K) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.transpose_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
    rw [← hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQu_sub.conjTranspose_mul_mul_same K
  have hsteinD :
      (Matrix.steinLinearMap (sys.A + sys.B * K) QN - Dᵀ * D).PosSemidef := by
    have hDD : Dᵀ * D = Qx + (√μ • K)ᵀ * (√μ • K) := by
      dsimp only [D]
      rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, hSQ]
    have heq : Matrix.steinLinearMap (sys.A + sys.B * K) QN - Dᵀ * D =
        Kᵀ * Qu * K - (√μ • K)ᵀ * (√μ • K) := by
      rw [hstein, hDD]
      abel
    rw [heq]
    exact hK_diff
  exact Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable
    hstab hQN_psd hsteinD hobsD

end DARETerminal

/-! ### 3. Warm Starting, Acceptance/Rejection, and Closed-Loop REAP Stability -/

section WarmStartAndAR

/-- Warm-started control sequence obtained by shifting `u` backward by one step on
`0 ≤ s < N - 1` and appending the terminal control law `terminalControlLaw K xr ur xN` at
`s ≥ N - 1`. -/
@[expose] def warmStartControl {n p : Type*} [Fintype n]
    (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ)
    (u : ℕ → p → ℝ) (s : ℕ) : p → ℝ :=
  if s < N - 1 then u (s + 1) else terminalControlLaw K xr ur xN

/-- Definitional unfolding of `warmStartControl`. -/
theorem warmStartControl_def {n p : Type*} [Fintype n]
    (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) :
    warmStartControl N K xr ur xN u =
      fun s ↦ if s < N - 1 then u (s + 1) else terminalControlLaw K xr ur xN := rfl

/-- Pointwise evaluation of `warmStartControl`. -/
@[simp, grind =]
lemma warmStartControl_apply {n p : Type*} [Fintype n]
    (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    warmStartControl N K xr ur xN u s =
      if s < N - 1 then u (s + 1) else terminalControlLaw K xr ur xN := rfl

lemma warmStartControl_of_lt {n p : Type*} [Fintype n] (N : ℕ) (K : Matrix p n ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) {s : ℕ} (hs : s < N - 1) :
    warmStartControl N K xr ur xN u s = u (s + 1) := ite_eq_left_iff.mpr fun h ↦ (h hs).elim

lemma warmStartControl_of_ge {n p : Type*} [Fintype n] (N : ℕ) (K : Matrix p n ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) {s : ℕ} (hs : N - 1 ≤ s) :
    warmStartControl N K xr ur xN u s = terminalControlLaw K xr ur xN :=
  ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt.mpr hs h).elim

private lemma mpcPredState_warmStartControl_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x₀ : n → ℝ) (u : ℕ → p → ℝ) {s : ℕ} (hs : s ≤ N - 1) :
    mpcPredState sys (sys.A *ᵥ x₀ + sys.B *ᵥ u 0)
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) s =
      mpcPredState sys x₀ u (s + 1) := by
  induction s with
  | zero => rw [mpcPredState_zero, zero_add, mpcPredState_succ, mpcPredState_zero]
  | succ s ih =>
    rw [mpcPredState_succ, ih (Nat.le_of_succ_le hs), warmStartControl_of_lt N K xr ur _ u hs]; rfl

private lemma mpcPredState_warmStartControl_terminal {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcPredState sys (sys.A *ᵥ x₀ + sys.B *ᵥ u 0)
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) N =
      sys.A *ᵥ mpcPredState sys x₀ u N +
        sys.B *ᵥ terminalControlLaw K xr ur (mpcPredState sys x₀ u N) := by
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  conv_lhs => arg 4; rw [← hN1]
  rw [mpcPredState_succ,
    mpcPredState_warmStartControl_le sys N K xr ur x₀ u (le_rfl : N - 1 ≤ N - 1), hN1,
    warmStartControl_of_ge N K xr ur _ u (le_rfl : N - 1 ≤ N - 1)]

/-- Recursive feasibility of warm starting: if `u` is feasible from `x₀`, `Ω` is positively
invariant under `x ↦ A x + B κ(x, r)` inside `X`, and `κ(x, r) ∈ U` on `Ω`, then
`warmStartControl` is feasible from the successor state `A x₀ + B u(0)`. -/
theorem isMPCFeasible_warmStartControl {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    {x₀ : n → ℝ} {u : ℕ → p → ℝ} (hfeas : IsMPCFeasible sys X U Ω N x₀ r u) :
    IsMPCFeasible sys X U Ω N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) r
      (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) := by
  rw [isMPCFeasible_iff] at hfeas ⊢
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [mpcPredState_warmStartControl_le sys N K xr ur x₀ u (Nat.le_pred_of_lt hs)]
    by_cases hs_lt : s < N - 1
    · exact (hfeas.1 (s + 1) (by omega)).1
    · have hs_eq : s + 1 = N := by omega
      exact hs_eq ▸ hinv.subset hfeas.2
  · by_cases hs_lt : N - 1 ≤ s
    · rw [warmStartControl_of_ge N K xr ur _ u hs_lt]; exact htermU _ hfeas.2
    · rw [warmStartControl_of_lt N K xr ur _ u (Nat.lt_of_not_le hs_lt)]
      exact (hfeas.1 (s + 1) (by omega)).2
  · change mpcPredState sys (sys.A *ᵥ x₀ + sys.B *ᵥ u 0)
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) N ∈ {x | (x, r) ∈ Ω}
    rw [mpcPredState_warmStartControl_terminal sys hN K xr ur x₀ u]; exact hinv.mapsTo hfeas.2

private lemma mpcCost_warmStartControl_sub_stein {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (K : Matrix p n ℝ) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) xr ur
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) =
      mpcCost sys Qx Qu QN N x₀ xr ur u - quadWeightNormSq Qx (x₀ - xr) -
        quadWeightNormSq Qu (u 0 - ur) -
        quadWeightNormSq
          (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K))
          (mpcPredState sys x₀ u N - xr) := by
  let x₀' : n → ℝ := sys.A *ᵥ x₀ + sys.B *ᵥ u 0
  let xN : n → ℝ := mpcPredState sys x₀ u N
  let uWarm : ℕ → p → ℝ := warmStartControl N K xr ur xN u
  let e : ℕ → n → ℝ := fun s ↦ mpcPredState sys x₀ u s - xr
  let v : ℕ → p → ℝ := fun s ↦ u s - ur
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hstate_sum :
      (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀' uWarm s - xr)) =
        (∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qx (e (s + 1))) +
          quadWeightNormSq Qx (e N) := by
    have hcongr :
        (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀' uWarm s - xr)) =
          ∑ s ∈ Finset.range N, quadWeightNormSq Qx (e (s + 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [mpcPredState_warmStartControl_le sys N K xr ur x₀ u
          (Nat.le_pred_of_lt (Finset.mem_range.mp hs))]
    rw [hcongr]; nth_rw 1 [← hN1]; rw [Finset.sum_range_succ, hN1]
  have hinput_sum :
      (∑ s ∈ Finset.range N, quadWeightNormSq Qu (uWarm s - ur)) =
        (∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (v (s + 1))) +
          quadWeightNormSq Qu (K *ᵥ e N) := by
    nth_rw 1 [← hN1]; rw [Finset.sum_range_succ]
    have hcongr : (∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (uWarm s - ur)) =
        ∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (v (s + 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        dsimp only [uWarm]; rw [warmStartControl_of_lt N K xr ur xN u (Finset.mem_range.mp hs)]
    have hlast : uWarm (N - 1) - ur = K *ᵥ e N := by
      dsimp only [uWarm]
      rw [warmStartControl_of_ge N K xr ur xN u le_rfl, terminalControlLaw_apply,
        add_sub_cancel_left]
    rw [hcongr, hlast]
  have hterm : quadWeightNormSq QN (mpcPredState sys x₀' uWarm N - xr) =
      quadWeightNormSq QN ((sys.A + sys.B * K) *ᵥ e N) := by
    rw [mpcPredState_warmStartControl_terminal sys hN K xr ur x₀ u,
      closedLoop_terminalControlLaw_sub hss K xN]
  have horig_state : (∑ s ∈ Finset.range N, quadWeightNormSq Qx (e s)) =
      quadWeightNormSq Qx (x₀ - xr) +
        ∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qx (e (s + 1)) := by
    nth_rw 1 [← hN1]; rw [Finset.sum_range_succ', add_comm]; dsimp only [e]; rw [mpcPredState_zero]
  have horig_input : (∑ s ∈ Finset.range N, quadWeightNormSq Qu (v s)) =
      quadWeightNormSq Qu (u 0 - ur) +
        ∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (v (s + 1)) := by
    nth_rw 1 [← hN1]; rw [Finset.sum_range_succ', add_comm]
  have hstein_diff :
      quadWeightNormSq Qx (e N) + quadWeightNormSq Qu (K *ᵥ e N) +
          quadWeightNormSq QN ((sys.A + sys.B * K) *ᵥ e N) =
        quadWeightNormSq QN (e N) -
          quadWeightNormSq
            (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)) (e N) := by
    rw [quadWeightNormSq_mulVec Qu K (e N), quadWeightNormSq_mulVec QN (sys.A + sys.B * K) (e N)]
    simp only [quadWeightNormSq_apply, Matrix.steinLinearMap_apply, Matrix.sub_mulVec,
      Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    ring
  rw [mpcCost_def, mpcCost_def]
  change (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀' uWarm s - xr)) +
      (∑ s ∈ Finset.range N, quadWeightNormSq Qu (uWarm s - ur)) +
      quadWeightNormSq QN (mpcPredState sys x₀' uWarm N - xr) =
    (∑ s ∈ Finset.range N, quadWeightNormSq Qx (e s)) +
      (∑ s ∈ Finset.range N, quadWeightNormSq Qu (v s)) +
      quadWeightNormSq QN (e N) - quadWeightNormSq Qx (x₀ - xr) -
      quadWeightNormSq Qu (u 0 - ur) -
      quadWeightNormSq
        (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)) (e N)
  rw [hstate_sum, hinput_sum, hterm, horig_state, horig_input]
  linarith [hstein_diff]

/-- One-step cost decrease inequality for warm starting under the terminal Stein Lyapunov
inequality $\mathcal{L}_{A + B K}(Q_N) \succeq Q_x + K^\top Q_u K$. -/
theorem mpcCost_warmStartControl_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (K : Matrix p n ℝ)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) xr ur
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) ≤
      mpcCost sys Qx Qu QN N x₀ xr ur u - quadWeightNormSq Qx (x₀ - xr) -
        quadWeightNormSq Qu (u 0 - ur) := by
  rw [mpcCost_warmStartControl_sub_stein sys Qx Qu QN hN hss K x₀ u]
  linarith [quadWeightNormSq_nonneg hLyap (mpcPredState sys x₀ u N - xr)]

/-- Exact one-step cost decrease identity for warm starting when `QN` solves the DARE and
`K = terminalGain sys Qu QN`. -/
theorem mpcCost_warmStartControl_eq {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (hQx : Qx.PosSemidef) (hQu : Qu.PosDef)
    (hQN : QN.PosSemidef) (hdare : IsDARE sys Qx Qu QN)
    {K : Matrix p n ℝ} (hK : K = terminalGain sys Qu QN)
    (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) xr ur
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) =
      mpcCost sys Qx Qu QN N x₀ xr ur u - quadWeightNormSq Qx (x₀ - xr) -
        quadWeightNormSq Qu (u 0 - ur) := by
  subst hK
  rw [mpcCost_warmStartControl_sub_stein sys Qx Qu QN hN hss (terminalGain sys Qu QN) x₀ u,
    steinLinearMap_closedLoop_of_isDARE sys hQx hQu hQN hdare, sub_self,
    quadWeightNormSq_zero_matrix, sub_zero]

/-- Logic-based Acceptance/Rejection (`ARMechanism`) selector: accepts candidate `uCand` over the
warm-started sequence `uInit` if and only if `uCand` achieves a strictly smaller MPC cost. -/
@[expose] noncomputable def acceptRejectSelect {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ)
    (uInit uCand : ℕ → p → ℝ) : ℕ → p → ℝ :=
  if mpcCost sys Qx Qu QN N x₀ xr ur uCand < mpcCost sys Qx Qu QN N x₀ xr ur uInit then
    uCand
  else
    uInit

/-- Definitional unfolding of `acceptRejectSelect`. -/
theorem acceptRejectSelect_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (uInit uCand : ℕ → p → ℝ) :
    acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand =
      if mpcCost sys Qx Qu QN N x₀ xr ur uCand < mpcCost sys Qx Qu QN N x₀ xr ur uInit then
        uCand else uInit := rfl

/-- Pointwise evaluation of `acceptRejectSelect`. -/
@[simp, grind =]
lemma acceptRejectSelect_apply {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (uInit uCand : ℕ → p → ℝ) :
    acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand =
      if mpcCost sys Qx Qu QN N x₀ xr ur uCand < mpcCost sys Qx Qu QN N x₀ xr ur uInit then
        uCand else uInit := rfl

/-- Feasibility preservation for `acceptRejectSelect`: if both `uInit` and `uCand` are feasible,
the selected sequence is feasible. -/
theorem isMPCFeasible_acceptRejectSelect {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (r : m → ℝ)
    {uInit uCand : ℕ → p → ℝ} (hInit : IsMPCFeasible sys X U Ω N x₀ r uInit)
    (hCand : IsMPCFeasible sys X U Ω N x₀ r uCand) :
    IsMPCFeasible sys X U Ω N x₀ r
      (acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand) := by
  rw [acceptRejectSelect_apply]
  split_ifs
  · exact hCand
  · exact hInit

/-- Cost monotonicity of `acceptRejectSelect`: the selected sequence never has higher MPC cost
than the warm-started sequence `uInit`. -/
theorem mpcCost_acceptRejectSelect_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (uInit uCand : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N x₀ xr ur
        (acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand) ≤
      mpcCost sys Qx Qu QN N x₀ xr ur uInit := by
  rw [acceptRejectSelect_apply sys]
  split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- Closed-loop REAP trajectory `(x_k, u_k)` driven at each sampling instant `k + 1` by
warm starting `warmStartControl` followed by `acceptRejectSelect` against an arbitrary
early-terminated solver candidate generator `cand`. -/
@[expose] noncomputable def reapClosedLoopTraj {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) : ℕ → (n → ℝ) × (ℕ → p → ℝ)
  | 0 => (x₀, u₀)
  | k + 1 =>
    let prev := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k
    let xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
    let uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
    (xNext, acceptRejectSelect sys Qx Qu QN N xNext xr ur uWarm (cand (k + 1) xNext uWarm))

/-- Structural recursion characterization of `reapClosedLoopTraj`. -/
theorem reapClosedLoopTraj_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ =
      Nat.rec (x₀, u₀) (fun k prev ↦
        let xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
        let uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
        (xNext, acceptRejectSelect sys Qx Qu QN N xNext xr ur uWarm
          (cand (k + 1) xNext uWarm))) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [reapClosedLoopTraj, ih]

/-- Initial state and control sequence of `reapClosedLoopTraj` at `k = 0`. -/
@[simp, grind =]
lemma reapClosedLoopTraj_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ 0 = (x₀, u₀) := rfl

/-- One-step closed-loop transition of `reapClosedLoopTraj` at step `k + 1`. -/
@[simp, grind =]
lemma reapClosedLoopTraj_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) (k : ℕ) :
    reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ (k + 1) =
      let prev := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k
      let xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
      let uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
      (xNext, acceptRejectSelect sys Qx Qu QN N xNext xr ur uWarm
        (cand (k + 1) xNext uWarm)) := rfl

/-- Recursive closed-loop feasibility along `reapClosedLoopTraj` for any feasibility-preserving
early-terminated solver candidate generator `cand`. -/
theorem reapClosedLoopTraj_feasible {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) (k : ℕ) :
    IsMPCFeasible sys X U Ω N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 := by
  induction k with
  | zero => exact hu₀
  | succ k ih =>
    rw [reapClosedLoopTraj_succ]; dsimp only
    have hwarm := isMPCFeasible_warmStartControl sys hN K hinv htermU ih
    exact isMPCFeasible_acceptRejectSelect sys Qx Qu QN N _ xr ur r hwarm
      (hcand (k + 1) _ _ hwarm)

private lemma reapClosedLoopTraj_step_cost_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) (k : ℕ) :
    let traj := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀
    mpcCost sys Qx Qu QN N (traj (k + 1)).1 xr ur (traj (k + 1)).2 ≤
      mpcCost sys Qx Qu QN N (traj k).1 xr ur (traj k).2 -
        quadWeightNormSq Qx ((traj k).1 - xr) - quadWeightNormSq Qu ((traj k).2 0 - ur) := by
  dsimp only; rw [reapClosedLoopTraj_succ]; dsimp only
  set prev := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k
  set xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
  set uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
  exact (mpcCost_acceptRejectSelect_le sys Qx Qu QN N xNext xr ur uWarm
    (cand (k + 1) xNext uWarm)).trans
    (mpcCost_warmStartControl_le sys hN hss K hLyap prev.1 prev.2)

/-- Monotone descent of the MPC Lyapunov cost along `reapClosedLoopTraj`. -/
theorem reapClosedLoopTraj_cost_antitone {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosSemidef) {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    Antitone (fun k ↦ mpcCost sys Qx Qu QN N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 xr ur
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ k
  dsimp only at hstep
  have h1 := quadWeightNormSq_nonneg hQx
    ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 - xr)
  have h2 := quadWeightNormSq_nonneg hQu
    ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0 - ur)
  linarith

private lemma summable_dotProduct_of_step_quad_le {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.PosDef) {V : ℕ → ℝ} (hV_nonneg : ∀ k, 0 ≤ V k)
    {w : ℕ → d → ℝ} (hstep : ∀ k, quadWeightNormSq Q (w k) ≤ V k - V (k + 1)) :
    Summable (fun k ↦ w k ⬝ᵥ w k) := by
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_quadWeightNormSq hQ
  refine summable_of_sum_range_le (c := V 0 / μ)
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w k i)) fun M ↦ ?_
  have htele : (∑ k ∈ Finset.range M, quadWeightNormSq Q (w k)) ≤ V 0 - V M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ]; linarith [hstep M]
  have hmul : μ * ∑ k ∈ Finset.range M, w k ⬝ᵥ w k ≤ V 0 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hμ_le (w k)).trans
      (htele.trans (sub_le_self (V 0) (hV_nonneg M)))
  exact (le_div_iff₀' hμ_pos).mpr hmul

/-- Summability of the squared Euclidean state tracking error `‖x_k - xr‖²` along
`reapClosedLoopTraj`. -/
theorem reapClosedLoopTraj_summable_stateError_sq {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    Summable (fun k ↦
      ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 - xr) ⬝ᵥ
        ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 - xr)) := by
  let traj := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀
  let V : ℕ → ℝ := fun k ↦ mpcCost sys Qx Qu QN N (traj k).1 xr ur (traj k).2
  refine summable_dotProduct_of_step_quad_le hQx
    (fun k ↦ mpcCost_nonneg sys hQx.posSemidef hQu hQN N (traj k).1 xr ur (traj k).2)
    fun k ↦ ?_
  have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ k
  have hu_nn := quadWeightNormSq_nonneg hQu ((traj k).2 0 - ur)
  change quadWeightNormSq Qx ((traj k).1 - xr) ≤ V k - V (k + 1)
  linarith

private lemma tendsto_zero_of_summable_dotProduct {d : Type*} [Fintype d]
    {w : ℕ → d → ℝ} (hsum : Summable (fun k ↦ w k ⬝ᵥ w k)) : Tendsto w atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  have hsq : Tendsto (fun k ↦ (w k i) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum.tendsto_atTop_zero
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w k j)) (Finset.mem_univ i)
  have habs : Tendsto (fun k ↦ |w k i|) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √((w k i) ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs (w k i)
  simpa [Pi.zero_apply] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs))

/-- Closed-loop recursive feasibility and asymptotic convergence of the state trajectory to `xr`
along `reapClosedLoopTraj` under arbitrary early termination. -/
theorem tendsto_reapClosedLoopTraj_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) :
    (∀ k, IsMPCFeasible sys X U Ω N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) ∧
    Tendsto (fun k ↦ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1)
      atTop (𝓝 xr) := by
  refine ⟨reapClosedLoopTraj_feasible sys Qx Qu QN hN K hinv htermU cand hcand hu₀, ?_⟩
  have herr := tendsto_zero_of_summable_dotProduct
    (reapClosedLoopTraj_summable_stateError_sq sys hQx hQu hQN hN K hss hLyap cand x₀ u₀)
  simpa using herr.add_const xr

private lemma linear_rec_eq_pow_add_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (e w : ℕ → n → ℝ)
    (hrec : ∀ k, e (k + 1) = A *ᵥ e k + w k) (k : ℕ) :
    e k = (A ^ k) *ᵥ e 0 + ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ w j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k, ih, Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec, pow_succ',
      ← Matrix.mulVec_mulVec]
    have hsum : ∑ j ∈ Finset.range k, A *ᵥ ((A ^ (k - 1 - j)) *ᵥ w j) =
        ∑ j ∈ Finset.range k, (A ^ (k - j)) *ᵥ w j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hsucc : k - 1 - j + 1 = k - j := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ', hsucc]
    rw [hsum]
    abel

private lemma tendsto_zero_of_isSchurStable_add_forcing {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) {e w : ℕ → n → ℝ}
    (hrec : ∀ k, e (k + 1) = A *ᵥ e k + w k) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, γ, ⟨hγ0, hγ1⟩, hbound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  have hw_norm : Tendsto (fun k ↦ ‖WithLp.toLp 2 (w k)‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖) :=
      continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ))
    have hlim := (hcont.tendsto 0).comp hw
    simpa [Function.comp_def, WithLp.toLp_zero] using hlim
  have he_norm : Tendsto (fun k ↦ ‖WithLp.toLp 2 (e k)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1mg : 0 < 1 - γ := sub_pos.mpr hγ1
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hw_norm
      (ε * (1 - γ) / (3 * M)) (by positivity)
    let C₁ : ℝ := ∑ j ∈ Finset.range K₀, M * ‖WithLp.toLp 2 (w j)‖
    have hpow1 : Tendsto (fun k ↦ M * γ ^ k * ‖WithLp.toLp 2 (e 0)‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul M).mul_const _
    have hpow2 : Tendsto (fun k ↦ γ ^ (k - K₀) * C₁) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k : ℕ ↦ γ ^ (k - K₀)) atTop (𝓝 0) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).comp
          (tendsto_sub_atTop_nat K₀))
      simpa using hshift.mul_const C₁
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hpow1 (ε / 3) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hpow2 (ε / 3) (by positivity)
    refine ⟨max K₀ (max K₁ K₂), fun k hk ↦ ?_⟩
    have hk0 : K₀ ≤ k := (le_max_left _ _).trans hk
    have hk1 : K₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hk2 : K₂ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have he_eq := linear_rec_eq_pow_add_sum A e w hrec k
    have htri : ‖WithLp.toLp 2 (e k)‖ ≤
        ‖WithLp.toLp 2 ((A ^ k) *ᵥ e 0)‖ +
          ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 ((A ^ (k - 1 - j)) *ᵥ w j)‖ := by
      rw [he_eq, WithLp.toLp_add]
      refine (norm_add_le _ _).trans ?_
      gcongr
      rw [WithLp.toLp_sum]
      exact norm_sum_le _ _
    have hterm0 : ‖WithLp.toLp 2 ((A ^ k) *ᵥ e 0)‖ < ε / 3 := by
      refine (hbound k (e 0)).trans_lt ?_
      have hd := hK₁ k hk1
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    have hsum_le : ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 ((A ^ (k - 1 - j)) *ᵥ w j)‖ ≤
        ∑ j ∈ Finset.range K₀, M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖ +
          ∑ j ∈ Finset.Ico K₀ k, M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖ := by
      have hsplit := (Finset.sum_range_add_sum_Ico
        (fun j ↦ ‖WithLp.toLp 2 ((A ^ (k - 1 - j)) *ᵥ w j)‖) hk0).symm
      rw [hsplit]
      exact add_le_add (Finset.sum_le_sum fun j _ ↦ hbound (k - 1 - j) (w j))
        (Finset.sum_le_sum fun j _ ↦ hbound (k - 1 - j) (w j))
    have hhead : ∑ j ∈ Finset.range K₀, M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖ < ε / 3 := by
      have h1 : ∑ j ∈ Finset.range K₀, M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖ ≤
          γ ^ (k - K₀) * C₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < K₀ := Finset.mem_range.mp hj
        have hexp : k - K₀ ≤ k - 1 - j := by omega
        have hpow_le : γ ^ (k - 1 - j) ≤ γ ^ (k - K₀) :=
          pow_le_pow_of_le_one hγ0.le hγ1.le hexp
        calc
          M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖
              = γ ^ (k - 1 - j) * (M * ‖WithLp.toLp 2 (w j)‖) := by ring
          _ ≤ γ ^ (k - K₀) * (M * ‖WithLp.toLp 2 (w j)‖) :=
                mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hM_pos.le (norm_nonneg _))
      have hd := hK₂ k hk2
      rw [Real.dist_eq, sub_zero] at hd
      exact h1.trans_lt ((le_abs_self _).trans_lt hd)
    have htail : ∑ j ∈ Finset.Ico K₀ k, M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖ ≤
        ε / 3 := by
      have hgeom : ∑ j ∈ Finset.Ico K₀ k, γ ^ (k - 1 - j) ≤ 1 / (1 - γ) := by
        let f : ℕ → ℕ := fun j ↦ k - 1 - j
        have hinj : Set.InjOn f (Finset.Ico K₀ k) := fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_Ico.mp ha).2; have hb' := (Finset.mem_Ico.mp hb).2
          dsimp [f] at hab; omega
        have hsub : Finset.image f (Finset.Ico K₀ k) ⊆ Finset.range k := fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          have hj1 := (Finset.mem_Ico.mp hj).2; dsimp [f]; exact Finset.mem_range.mpr (by omega)
        have hsum_le_geom :
            ∑ j ∈ Finset.Ico K₀ k, γ ^ (k - 1 - j) ≤ ∑ m ∈ Finset.range k, γ ^ m := by
          rw [← Finset.sum_image (f := fun m ↦ γ ^ m) (g := f) fun a ha b hb hab ↦ hinj ha hb hab]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ pow_nonneg hγ0.le m
        have hgeom_range : ∀ N : ℕ, ∑ m ∈ Finset.range N, γ ^ m ≤ 1 / (1 - γ) := fun N ↦ by
          induction N with
          | zero => rw [Finset.sum_range_zero]; positivity
          | succ N ih =>
            rw [Finset.sum_range_succ', pow_zero]
            simp_rw [pow_succ']
            rw [← Finset.mul_sum]
            have hstep : γ * ∑ i ∈ Finset.range N, γ ^ i + 1 ≤ γ * (1 / (1 - γ)) + 1 := by
              nlinarith [hγ0]
            exact hstep.trans_eq (by field_simp [h1mg.ne']; ring)
        exact hsum_le_geom.trans (hgeom_range k)
      have hbound_w : ∀ j ∈ Finset.Ico K₀ k,
          M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖ ≤ (ε * (1 - γ) / 3) * γ ^ (k - 1 - j) :=
        fun j hj ↦ by
          have hwj : ‖WithLp.toLp 2 (w j)‖ < ε * (1 - γ) / (3 * M) := by
            have hd := hK₀ j (Finset.mem_Ico.mp hj).1; rw [Real.dist_eq, sub_zero] at hd
            exact (le_abs_self _).trans_lt hd
          have hmul : M * ‖WithLp.toLp 2 (w j)‖ ≤ ε * (1 - γ) / 3 :=
            (mul_lt_mul_of_pos_left hwj hM_pos).le.trans_eq (by field_simp [hM_pos.ne'])
          calc M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖
              = (M * ‖WithLp.toLp 2 (w j)‖) * γ ^ (k - 1 - j) := by ring
            _ ≤ (ε * (1 - γ) / 3) * γ ^ (k - 1 - j) :=
                mul_le_mul_of_nonneg_right hmul (pow_nonneg hγ0.le _)
      calc ∑ j ∈ Finset.Ico K₀ k, M * γ ^ (k - 1 - j) * ‖WithLp.toLp 2 (w j)‖
          ≤ ∑ j ∈ Finset.Ico K₀ k, (ε * (1 - γ) / 3) * γ ^ (k - 1 - j) := Finset.sum_le_sum hbound_w
        _ = (ε * (1 - γ) / 3) * ∑ j ∈ Finset.Ico K₀ k, γ ^ (k - 1 - j) := by rw [Finset.mul_sum]
        _ ≤ (ε * (1 - γ) / 3) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = ε / 3 := by field_simp [h1mg.ne']
    have hnorm_lt : ‖WithLp.toLp 2 (e k)‖ < ε := by linarith [htri, hterm0, hsum_le, hhead, htail]
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hnorm_lt
  have htoLp : Tendsto (fun k ↦ WithLp.toLp 2 (e k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr he_norm
  have hlim := ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).tendsto 0).comp htoLp
  simpa [Function.comp_def, WithLp.ofLp_zero] using hlim

/-- Closed-loop recursive feasibility, state convergence to `xr`, and output convergence to `r`
along `reapClosedLoopTraj` when `Qx.PosSemidef`, `(sys.A, Qx)` is detectable, and `Qu.PosDef`. -/
theorem tendsto_reapClosedLoopTraj_output {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hdet : Matrix.IsDetectable sys.A Qx) (hQu : Qu.PosDef)
    (hQN : QN.PosSemidef) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) :
    (∀ k, IsMPCFeasible sys X U Ω N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) ∧
    Tendsto (fun k ↦ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1)
      atTop (𝓝 xr) ∧
    Tendsto (fun k ↦
      sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0)
      atTop (𝓝 r) := by
  have hfeas := reapClosedLoopTraj_feasible sys Qx Qu QN hN K hinv htermU cand hcand hu₀
  let traj := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀
  let V : ℕ → ℝ := fun k ↦ mpcCost sys Qx Qu QN N (traj k).1 xr ur (traj k).2
  have hV_nn : ∀ k, 0 ≤ V k :=
    fun k ↦ mpcCost_nonneg sys hQx hQu.posSemidef hQN N (traj k).1 xr ur (traj k).2
  have hsum_u : Summable (fun k ↦ ((traj k).2 0 - ur) ⬝ᵥ ((traj k).2 0 - ur)) := by
    refine summable_dotProduct_of_step_quad_le hQu hV_nn fun k ↦ ?_
    have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ k
    have hx_nn := quadWeightNormSq_nonneg hQx ((traj k).1 - xr)
    change quadWeightNormSq Qu ((traj k).2 0 - ur) ≤ V k - V (k + 1)
    linarith
  have hu_err : Tendsto (fun k ↦ (traj k).2 0 - ur) atTop (𝓝 0) :=
    tendsto_zero_of_summable_dotProduct hsum_u
  have hu_lim : Tendsto (fun k ↦ (traj k).2 0) atTop (𝓝 ur) := by
    simpa using hu_err.add_const ur
  obtain ⟨S, hS_symm, hSQ⟩ := exists_symm_mul_self_eq_of_posSemidef hQx
  have hsum_S : Summable (fun k ↦ (S *ᵥ ((traj k).1 - xr)) ⬝ᵥ (S *ᵥ ((traj k).1 - xr))) := by
    refine summable_of_sum_range_le (c := V 0)
      (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun M ↦ ?_
    have htele : (∑ k ∈ Finset.range M, quadWeightNormSq Qx ((traj k).1 - xr)) ≤ V 0 - V M := by
      induction M with
      | zero => simp
      | succ M ih =>
        have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ M
        have hu_nn := quadWeightNormSq_nonneg hQu.posSemidef ((traj M).2 0 - ur)
        rw [Finset.sum_range_succ]
        change ∑ k ∈ Finset.range M, quadWeightNormSq Qx ((traj k).1 - xr) +
            quadWeightNormSq Qx ((traj M).1 - xr) ≤ V 0 - V (M + 1)
        linarith
    have hS_eq : ∀ v : n → ℝ, (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = quadWeightNormSq Qx v := fun v ↦ by
      calc
        (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = (v ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ v)) := (Matrix.dotProduct_mulVec v Sᵀ (S *ᵥ v)).symm
        _ = quadWeightNormSq Qx v := by rw [Matrix.mulVec_mulVec, hSQ, quadWeightNormSq_apply]
    simp_rw [hS_eq]
    exact htele.trans (sub_le_self (V 0) (hV_nn M))
  have hQx_err : Tendsto (fun k ↦ Qx *ᵥ ((traj k).1 - xr)) atTop (𝓝 0) := by
    have hS_err : Tendsto (fun k ↦ S *ᵥ ((traj k).1 - xr)) atTop (𝓝 0) :=
      tendsto_zero_of_summable_dotProduct hsum_S
    have hmul : (fun k ↦ Qx *ᵥ ((traj k).1 - xr)) =
        fun k ↦ Sᵀ *ᵥ (S *ᵥ ((traj k).1 - xr)) := by
      funext k
      rw [← hSQ, Matrix.mulVec_mulVec]
    rw [hmul]
    have hlim := ((continuous_mulVec_comp Sᵀ continuous_id).tendsto 0).comp hS_err
    dsimp only [Function.comp_def, id_eq] at hlim
    rw [Matrix.mulVec_zero] at hlim
    exact hlim
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet
  have herr_rec : ∀ k, (traj (k + 1)).1 - xr =
      (sys.A - L * Qx) *ᵥ ((traj k).1 - xr) +
        (L *ᵥ (Qx *ᵥ ((traj k).1 - xr)) + sys.B *ᵥ ((traj k).2 0 - ur)) := fun k ↦ by
    have hk : (traj (k + 1)).1 = sys.A *ᵥ (traj k).1 + sys.B *ᵥ (traj k).2 0 := rfl
    calc
      (traj (k + 1)).1 - xr = (sys.A *ᵥ (traj k).1 + sys.B *ᵥ (traj k).2 0) -
          (sys.A *ᵥ xr + sys.B *ᵥ ur) := by rw [hk, ← hss.1]
      _ = sys.A *ᵥ ((traj k).1 - xr) + sys.B *ᵥ ((traj k).2 0 - ur) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
      _ = (sys.A - L * Qx) *ᵥ ((traj k).1 - xr) +
            (L *ᵥ (Qx *ᵥ ((traj k).1 - xr)) + sys.B *ᵥ ((traj k).2 0 - ur)) := by
            rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]; abel
  have hw_lim : Tendsto (fun k ↦ L *ᵥ (Qx *ᵥ ((traj k).1 - xr)) +
      sys.B *ᵥ ((traj k).2 0 - ur)) atTop (𝓝 0) := by
    have h1 := (continuous_mulVec_comp L continuous_id).tendsto 0 |>.comp hQx_err
    have h2 := (continuous_mulVec_comp sys.B continuous_id).tendsto 0 |>.comp hu_err
    simpa [Matrix.mulVec_zero] using h1.add h2
  have hx_err : Tendsto (fun k ↦ (traj k).1 - xr) atTop (𝓝 0) :=
    tendsto_zero_of_isSchurStable_add_forcing hL herr_rec hw_lim
  have hx_lim : Tendsto (fun k ↦ (traj k).1) atTop (𝓝 xr) := by
    simpa using hx_err.add_const xr
  refine ⟨hfeas, hx_lim, ?_⟩
  have hout : (fun k ↦ sys.outputTraj (traj k).1 (traj k).2 0) =
      fun k ↦ sys.C *ᵥ (traj k).1 + sys.D *ᵥ (traj k).2 0 := by
    funext k; rw [DiscreteLTISystem.outputTraj_apply, DiscreteLTISystem.stateTraj_zero]
  rw [hout, hss.2]
  exact ((continuous_mulVec_comp sys.C continuous_id).tendsto xr |>.comp hx_lim).add
    ((continuous_mulVec_comp sys.D continuous_id).tendsto ur |>.comp hu_lim)

/-- Closed-loop output convergence to `r` along `reapClosedLoopTraj` for strictly proper systems
(`sys.D = 0`) under positive semidefinite `Qu`. -/
theorem tendsto_reapClosedLoopTraj_output_of_D_eq_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef) (hD : sys.D = 0)
    {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) :
    Tendsto (fun k ↦
      sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0)
      atTop (𝓝 r) := by
  have hx_lim := (tendsto_reapClosedLoopTraj_steadyState sys hQx hQu hQN hN K hss hLyap hinv
    htermU cand hcand hu₀).2
  have hout : (fun k ↦ sys.outputTraj
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0) =
      fun k ↦ sys.C *ᵥ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 := by
    funext k
    rw [DiscreteLTISystem.outputTraj_apply, DiscreteLTISystem.stateTraj_zero, hD,
      Matrix.zero_mulVec, add_zero]
  have hr : r = sys.C *ᵥ xr := by
    have h2 := hss.2; rw [hD, Matrix.zero_mulVec, add_zero] at h2; exact h2
  rw [hout, hr]
  exact (continuous_mulVec_comp sys.C continuous_id).tendsto xr |>.comp hx_lim

end WarmStartAndAR

/-! ### 4. Concrete Benchmark Witness -/

section BenchmarkWitness

private lemma sublevel_isPositiveInvariant {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {QN : Matrix n n ℝ}
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN).PosSemidef)
    (δ : ℝ) (hsub : {x : n → ℝ | quadWeightNormSq QN (x - xr) ≤ δ} ⊆ X) :
    Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x)
      X {x | (x, r) ∈ {p : (n → ℝ) × (m → ℝ) | quadWeightNormSq QN (p.1 - xr) ≤ δ ∧ p.2 = r}} := by
  rw [Dynamics.isPositiveInvariantSet_iff]
  refine ⟨fun x ⟨hx, _⟩ ↦ hsub hx, fun x ⟨hx, _⟩ ↦ ⟨?_, rfl⟩⟩
  change quadWeightNormSq QN (sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x - xr) ≤ δ
  rw [closedLoop_terminalControlLaw_sub hss K x, quadWeightNormSq_mulVec]
  have hstein := quadWeightNormSq_nonneg hLyap (x - xr)
  simp only [quadWeightNormSq_apply, Matrix.steinLinearMap_apply, Matrix.sub_mulVec, dotProduct_sub,
    sub_nonneg] at hstein
  exact hstein.trans hx

/-- Concrete controllable 2-state, 1-input, 1-output discrete-time double-integrator witness
instantiating DARE stabilization, positively invariant terminal set construction, MPC optimal
control existence, and closed-loop state and output convergence under arbitrary early-terminated
candidate generators from a non-equilibrium initial state `x₀ ≠ xr`. -/
theorem exists_reapClosedLoop_witness :
    ∃ (sys : DiscreteLTISystem (Fin 2) (Fin 1) (Fin 1))
      (X : Set (Fin 2 → ℝ)) (U : Set (Fin 1 → ℝ)) (Ω : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))
      (QN : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ)
      (r : Fin 1 → ℝ) (xr : Fin 2 → ℝ) (ur : Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧ QN.PosDef ∧ IsDARE sys 1 1 QN ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω} ∧
      (∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U) ∧
      ∃ x₀ ∈ regionOfAttraction sys X U Ω 2 r, x₀ ≠ xr ∧
        ∃ uStar : ℕ → Fin 1 → ℝ, IsMPCOptimal sys X U Ω 1 1 QN 2 x₀ xr ur r uStar ∧
        ∀ (cand : ℕ → (Fin 2 → ℝ) → (ℕ → Fin 1 → ℝ) → (ℕ → Fin 1 → ℝ)),
          (∀ k x uInit, IsMPCFeasible sys X U Ω 2 x r uInit →
            IsMPCFeasible sys X U Ω 2 x r (cand k x uInit)) →
          Tendsto (fun k ↦ (reapClosedLoopTraj sys 1 1 QN 2 K xr ur cand x₀ uStar k).1)
            atTop (𝓝 xr) ∧
          Tendsto (fun k ↦ sys.outputTraj
            (reapClosedLoopTraj sys 1 1 QN 2 K xr ur cand x₀ uStar k).1
            (reapClosedLoopTraj sys 1 1 QN 2 K xr ur cand x₀ uStar k).2 0)
            atTop (𝓝 r) := by
  let sys : DiscreteLTISystem (Fin 2) (Fin 1) (Fin 1) :=
    { A := !![1, 1; 0, 1], B := !![0; 1], C := !![1, 0], D := 0 }
  have hctrl : Matrix.IsControllable sys.A sys.B := by
    have hA : ∀ x : Fin 2 → ℝ, sys.A *ᵥ x = ![x 0 + x 1, x 1] := fun x ↦ by
      ext i; fin_cases i <;> simp [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB : ∀ u : Fin 1 → ℝ, sys.B *ᵥ u = ![0, u 0] := fun u ↦ by
      ext i; fin_cases i <;> simp [sys, Matrix.mulVec, dotProduct]
    rw [Matrix.isControllable_iff_forall_exists_control]
    intro x₀ x_f
    refine ⟨2, fun k ↦ if k = 0 then ![x_f 0 - x₀ 0 - 2 * x₀ 1] else
      ![x_f 1 - (x_f 0 - x₀ 0 - x₀ 1)], ?_⟩
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      hA, hB, hA, hB]
    ext i; fin_cases i <;> simp <;> ring
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := posDef_one_fin 2
  have hI1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one_fin 1
  obtain ⟨QN, ⟨hQN_psd, hQN_dare, hcl_stab⟩, _⟩ :=
    existsUnique_stabilizingDARE_of_isControllable sys hctrl hI2.posSemidef
      (isDetectable_of_posDef sys.A hI2) hI1
  have hQN_pos : QN.PosDef :=
    posDef_stabilizingDARE_of_isObservable sys hI2.posSemidef (isObservable_of_posDef sys.A hI2)
      hI1 hQN_psd hQN_dare hcl_stab
  let K : Matrix (Fin 1) (Fin 2) ℝ := terminalGain sys 1 QN
  let r : Fin 1 → ℝ := ![1]; let xr : Fin 2 → ℝ := ![1, 0]; let ur : Fin 1 → ℝ := ![0]
  have hss : IsSteadyState sys r xr ur := by
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr, ur]
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_quadWeightNormSq hQN_pos
  let c : ℝ := 1 + |K 0 0| + |K 0 1|
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := μ / (2 * c ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let X : Set (Fin 2 → ℝ) := stateBox ![-10, -10] ![10, 10]
  let U : Set (Fin 1 → ℝ) := inputBox ![-5] ![5]
  let Ω : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) := {p | quadWeightNormSq QN (p.1 - xr) ≤ δ ∧ p.2 = r}
  have hcoord_bd : ∀ x : Fin 2 → ℝ, quadWeightNormSq QN (x - xr) ≤ δ →
      ∀ i : Fin 2, |x i - xr i| ≤ 1 / c := by
    intro x hx i
    have hsq_le : (x i - xr i) ^ 2 ≤ (1 / c) ^ 2 := by
      have hi : (x i - xr i) ^ 2 ≤ (x - xr) ⬝ᵥ (x - xr) := by
        simp only [dotProduct, sq, Pi.sub_apply]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j - xr j)) (Finset.mem_univ i)
      have hdot : (x - xr) ⬝ᵥ (x - xr) ≤ 1 / (2 * c ^ 2) := by
        have hdiv : δ / μ = 1 / (2 * c ^ 2) := by dsimp [δ]; field_simp [hμ_pos.ne', hc_pos.ne']
        exact hdiv ▸ (le_div_iff₀' hμ_pos).mpr ((hμ_le (x - xr)).trans hx)
      have hhalf : (1 : ℝ) / (2 * c ^ 2) ≤ (1 / c) ^ 2 :=
        (one_div_pow c 2).symm ▸ one_div_le_one_div_of_le (sq_pos_of_pos hc_pos)
          (by nlinarith [sq_nonneg c])
      exact hi.trans (hdot.trans hhalf)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  have hsubX : {x : Fin 2 → ℝ | quadWeightNormSq QN (x - xr) ≤ δ} ⊆ X := by
    intro x hx; rw [mem_stateBox_iff]
    have h0 := abs_le.mp (hcoord_bd x hx 0); have h1 := abs_le.mp (hcoord_bd x hx 1)
    have h1c : (1 : ℝ) / c ≤ 1 :=
      div_le_self zero_le_one (by dsimp [c]; linarith [abs_nonneg (K 0 0), abs_nonneg (K 0 1)])
    simp only [xr, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    intro i; fin_cases i <;> simp <;> constructor <;> linarith
  have hLyap0 : (Matrix.steinLinearMap (sys.A + sys.B * K) QN).PosSemidef := by
    rw [steinLinearMap_closedLoop_of_isDARE sys hI2.posSemidef hI1 hQN_pos.posSemidef hQN_dare]
    refine hI2.posSemidef.add ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hI1.posSemidef.conjTranspose_mul_mul_same K
  have hinv := sublevel_isPositiveInvariant sys K hss hLyap0 δ hsubX
  have htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U := by
    intro x ⟨hx, _⟩; rw [mem_inputBox_iff]
    have h0 := hcoord_bd x hx 0; have h1 := hcoord_bd x hx 1
    have habs : |terminalControlLaw K xr ur x 0| ≤ 1 := by
      have hval : terminalControlLaw K xr ur x 0 = K 0 0 * (x 0 - xr 0) + K 0 1 * (x 1 - xr 1) := by
        simp [terminalControlLaw_apply, ur, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]
      calc |K 0 0 * (x 0 - xr 0) + K 0 1 * (x 1 - xr 1)|
          ≤ |K 0 0| * |x 0 - xr 0| + |K 0 1| * |x 1 - xr 1| := by
            simpa [abs_mul] using abs_add_le (K 0 0 * (x 0 - xr 0)) (K 0 1 * (x 1 - xr 1))
        _ ≤ |K 0 0| * (1 / c) + |K 0 1| * (1 / c) := by gcongr
        _ = (|K 0 0| + |K 0 1|) / c := by ring
        _ ≤ c / c := by gcongr; dsimp [c]; linarith
        _ = 1 := div_self hc_pos.ne'
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    intro i; fin_cases i
    change -5 ≤ terminalControlLaw K xr ur x 0 ∧ terminalControlLaw K xr ur x 0 ≤ 5
    constructor <;> linarith
  have hq00_pos : 0 < QN 0 0 := hQN_pos.diag_pos
  let ε : ℝ := √(δ / QN 0 0)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ_pos hq00_pos)
  let x₀ : Fin 2 → ℝ := xr + ![ε, 0]
  have hx₀_ne : x₀ ≠ xr := by
    intro h; have h0 : x₀ 0 = xr 0 := congrFun h 0
    simp only [x₀, Pi.add_apply, Matrix.cons_val_zero] at h0; linarith
  have hx₀_mem : (x₀, r) ∈ Ω := by
    have hsub : x₀ - xr = ![ε, 0] := by simp [x₀]
    refine ⟨?_, rfl⟩
    rw [quadWeightNormSq_apply, hsub]
    have hdot : (![ε, 0] : Fin 2 → ℝ) ⬝ᵥ (QN *ᵥ ![ε, 0]) = (ε * ε) * QN 0 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hdot, Real.mul_self_sqrt (div_pos hδ_pos hq00_pos).le,
      div_mul_cancel₀ δ hq00_pos.ne']
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x
  let uInit : ℕ → Fin 1 → ℝ := fun s ↦ terminalControlLaw K xr ur (g^[s] x₀)
  have hg_mem : ∀ s : ℕ, (g^[s] x₀, r) ∈ Ω := fun s ↦ Nat.rec hx₀_mem
    (fun k ih ↦ by rw [Function.iterate_succ_apply']; exact hinv.mapsTo ih) s
  have hstate_eq : ∀ s : ℕ, mpcPredState sys x₀ uInit s = g^[s] x₀ := fun s ↦ Nat.rec rfl
    (fun k ih ↦ by rw [mpcPredState_succ, ih, Function.iterate_succ_apply']) s
  have hroa : x₀ ∈ regionOfAttraction sys X U Ω 2 r :=
    mem_regionOfAttraction_iff.mpr ⟨uInit, fun s _ ↦ ⟨hstate_eq s ▸ hinv.subset (hg_mem s),
      htermU _ (hg_mem s)⟩, hstate_eq 2 ▸ hg_mem 2⟩
  have hΩ_closed : IsClosed {x : Fin 2 → ℝ | (x, r) ∈ Ω} := by
    simpa [Ω] using isClosed_le
      (continuous_quadWeightNormSq_comp QN (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨uStar, huStar⟩ := exists_mpcOptimal_of_mem_regionOfAttraction sys 1 1 QN 2 xr ur
    (isClosed_stateBox _ _) (isCompact_inputBox _ _) hΩ_closed hroa
  refine ⟨sys, X, U, Ω, QN, K, r, xr, ur, hctrl, hQN_pos, hQN_dare, hcl_stab, hinv, htermU,
    x₀, hroa, hx₀_ne, uStar, huStar, fun cand hcand ↦ ?_⟩
  have hres := tendsto_reapClosedLoopTraj_output sys hI2.posSemidef
    (isDetectable_of_posDef sys.A hI2) hI1 hQN_pos.posSemidef (by norm_num : 0 < 2) K hss
    (posSemidef_steinLinearMap_sub_of_isDARE sys hI2.posSemidef hI1 hQN_pos.posSemidef hQN_dare)
    hinv htermU cand hcand huStar.1
  exact ⟨hres.2.1, hres.2.2⟩

/-- Counterexample showing that `Qx.PosSemidef` without detectability of `(A, Qx)` is
insufficient for DARE stabilization: on the controllable unstable scalar system `A = [2]`,
`B = [1]` with `Qx = 0` and `Qu = [1]`, `QN = 0` solves `IsDARE` and is positive semidefinite,
yet the resulting closed-loop matrix `A + B K = [2]` is not Schur stable. -/
theorem not_isSchurStable_dare_of_not_detectable :
    ∃ (sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1))
      (Qx : Matrix (Fin 1) (Fin 1) ℝ) (Qu QN : Matrix (Fin 1) (Fin 1) ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      Qx.PosSemidef ∧ Qu.PosDef ∧ QN.PosSemidef ∧
      IsDARE sys Qx Qu QN ∧
      ¬ (sys.A + sys.B * terminalGain sys Qu QN).IsSchurStable := by
  let sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1) :=
    { A := !![2], B := !![1], C := !![1], D := 0 }
  refine ⟨sys, 0, 1, 0, ?_, Matrix.PosSemidef.zero, posDef_one_fin 1, Matrix.PosSemidef.zero,
    ?_, ?_⟩
  · rw [Matrix.isControllable_iff_forall_exists_control]
    intro x₀ xf
    refine ⟨1, fun _ ↦ ![xf 0 - 2 * x₀ 0], ?_⟩
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
    ext i; fin_cases i; simp [sys, dotProduct]
  · simp [isDARE_iff, dareOperator]
  · intro hstab
    have hlim := Matrix.isSchurStable_iff.mp hstab
    have hpow : ∀ k : ℕ, ((sys.A + sys.B * terminalGain sys 1 0) ^ k) 0 0 = (2 : ℝ) ^ k := by
      intro k
      have hmat : sys.A + sys.B * terminalGain sys 1 0 = !![(2 : ℝ)] := by
        ext i j; fin_cases i; fin_cases j; simp [sys, terminalGain]
      rw [hmat]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, ih]
        simp [pow_succ]
    have h00 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [hpow] using ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) 0)) 0)
    have hgt : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦ one_le_pow₀ (by norm_num)
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds h00 hgt
    linarith

/-- Counterexample showing that `Qu.PosSemidef` (rather than `Qu.PosDef`) is insufficient for
closed-loop output convergence when `sys.D ≠ 0`: on a 1-state, 2-input, 1-output system with
`Qx = 1`, `QN = 2`, `Qu = 0`, `A = [1/2]`, `B = [1, 0]`, `C = 0`, `D = [0, 1]`, and steady state
`(0, 0, 0)`, an admissible feasibility-preserving early-terminated solver yields constant nonzero
output `y(k) = [1/2]` at every step. -/
theorem not_tendsto_output_of_not_posDef_Qu :
    ∃ (sys : DiscreteLTISystem (Fin 1) (Fin 2) (Fin 1))
      (X : Set (Fin 1 → ℝ)) (U : Set (Fin 2 → ℝ)) (Ω : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)))
      (Qx QN : Matrix (Fin 1) (Fin 1) ℝ) (Qu : Matrix (Fin 2) (Fin 2) ℝ)
      (K : Matrix (Fin 2) (Fin 1) ℝ) (r : Fin 1 → ℝ) (xr : Fin 1 → ℝ) (ur : Fin 2 → ℝ)
      (cand : ℕ → (Fin 1 → ℝ) → (ℕ → Fin 2 → ℝ) → (ℕ → Fin 2 → ℝ))
      (x₀ : Fin 1 → ℝ) (u₀ : ℕ → Fin 2 → ℝ),
      Qx.PosDef ∧ Qu.PosSemidef ∧ QN.PosSemidef ∧
      IsSteadyState sys r xr ur ∧
      (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef ∧
      Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω} ∧
      (∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U) ∧
      IsMPCFeasible sys X U Ω 1 x₀ r u₀ ∧
      (∀ k x uInit, IsMPCFeasible sys X U Ω 1 x r uInit →
        IsMPCFeasible sys X U Ω 1 x r (cand k x uInit)) ∧
      ¬ Tendsto (fun k ↦
        sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN 1 K xr ur cand x₀ u₀ k).1
          (reapClosedLoopTraj sys Qx Qu QN 1 K xr ur cand x₀ u₀ k).2 0)
        atTop (𝓝 r) := by
  let sys : DiscreteLTISystem (Fin 1) (Fin 2) (Fin 1) :=
    { A := !![(1 / 2 : ℝ)], B := !![1, 0], C := 0, D := !![0, 1] }
  let X : Set (Fin 1 → ℝ) := stateBox ![-1] ![1]
  let U : Set (Fin 2 → ℝ) := inputBox ![-1, -1] ![1, 1]
  let Ω : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {p | |p.1 0| ≤ 1 / 2 ∧ p.2 = 0}
  let cand : ℕ → (Fin 1 → ℝ) → (ℕ → Fin 2 → ℝ) → (ℕ → Fin 2 → ℝ) :=
    fun _ x _ _ ↦ ![-(1 / 4) * x 0, 1 / 2]
  let x₀ : Fin 1 → ℝ := ![1 / 2]
  let u₀ : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1 / 2]
  let Qx : Matrix (Fin 1) (Fin 1) ℝ := 1
  let QN : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let Qu0 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let K0 : Matrix (Fin 2) (Fin 1) ℝ := 0
  have hQx : Qx.PosDef := posDef_one_fin 1
  have hQN : QN.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    · simp [QN, dotProduct, Matrix.mulVec]; nlinarith [sq_nonneg (v 0)]
  have hss : IsSteadyState sys 0 0 0 := isSteadyState_iff.mpr ⟨by simp, by simp⟩
  have hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K0) QN -
      (Qx + K0ᵀ * Qu0 * K0)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j
      simp [sys, Qx, QN, K0, Qu0, Matrix.steinLinearMap_apply]
    · simp only [K0, Qu0, Matrix.mul_zero, add_zero, Matrix.transpose_zero,
        Matrix.steinLinearMap_apply, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
      simp [sys, Qx, QN, dotProduct, Matrix.mulVec, Matrix.mul_apply]
      nlinarith [sq_nonneg (v 0)]
  have hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K0 0 0 x) X {x | (x, 0) ∈ Ω} := by
    rw [Dynamics.isPositiveInvariantSet_iff]
    refine ⟨fun x ⟨hx, _⟩ ↦ ?_, fun x ⟨hx, _⟩ ↦ ⟨?_, rfl⟩⟩
    · rw [mem_stateBox_iff]; intro i; fin_cases i
      obtain ⟨hl, hu⟩ := abs_le.mp hx
      constructor <;> simp <;> linarith
    · simp [sys, K0, terminalControlLaw_apply, dotProduct]; linarith [abs_nonneg (x 0)]
  have htermU : ∀ x, (x, 0) ∈ Ω → terminalControlLaw K0 0 0 x ∈ U := by
    intro x _; rw [mem_inputBox_iff]
    intro j; fin_cases j <;> simp [K0, terminalControlLaw_apply]
  have hu₀ : IsMPCFeasible sys X U Ω 1 x₀ 0 u₀ := by
    refine ⟨fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
    · have hs0 : s = 0 := Nat.lt_one_iff.mp hs; subst hs0
      rw [mem_stateBox_iff]; intro i; fin_cases i; simp [x₀]; norm_num
    · rw [mem_inputBox_iff]; intro j; fin_cases j <;> simp [u₀]; norm_num
    · simp [mpcPredState_succ, sys, Ω, x₀, u₀]; norm_num
  have hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω 1 x 0 uInit →
      IsMPCFeasible sys X U Ω 1 x 0 (cand k x uInit) := by
    intro k x uInit hx
    have hx0 : x ∈ X := (hx.1 0 Nat.zero_lt_one).1
    have hx_bd : |x 0| ≤ 1 := by
      have h0 := (mem_stateBox_iff.mp hx0) 0
      exact abs_le.mpr ⟨by simpa using h0.1, by simpa using h0.2⟩
    refine ⟨fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
    · have hs0 : s = 0 := Nat.lt_one_iff.mp hs; subst hs0; exact hx0
    · rw [mem_inputBox_iff]; intro j; fin_cases j
      · simp [cand]; obtain ⟨hl, hu⟩ := abs_le.mp hx_bd; constructor <;> linarith
      · simp [cand]; norm_num
    · refine ⟨?_, rfl⟩
      have hstep : mpcPredState sys x (cand k x uInit) 1 0 = (1 / 4 : ℝ) * x 0 := by
        simp [mpcPredState_succ, sys, cand, dotProduct]; ring
      dsimp only
      rw [hstep, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  have htraj : ∀ k : ℕ,
      0 < (reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k).1 0 ∧
      -(1 / 4 : ℝ) * (reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k).1 0 ≤
        ((reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k).2 0) 0 ∧
      ((reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k).2 0) 1 = 1 / 2 := by
    intro k
    induction k with
    | zero => simp [reapClosedLoopTraj_zero, x₀, u₀]
    | succ k ih =>
      rw [reapClosedLoopTraj_succ]
      set prev := reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k
      set xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
      set uWarm := warmStartControl 1 K0 0 0 (mpcPredState sys prev.1 prev.2 1) prev.2
      have hxNext_pos : 0 < xNext 0 := by
        have hstep : xNext 0 = (1 / 2 : ℝ) * prev.1 0 + (prev.2 0) 0 := by
          simp [xNext, sys, dotProduct]
        linarith [ih.1, ih.2.1]
      have huWarm_zero : uWarm = 0 := by
        funext s i; simp [uWarm, warmStartControl_apply, terminalControlLaw_apply, K0]
      have hcost_lt :
          mpcCost sys Qx Qu0 QN 1 xNext 0 0 (cand (k + 1) xNext uWarm) <
            mpcCost sys Qx Qu0 QN 1 xNext 0 0 uWarm := by
        have hpred1 : mpcPredState sys xNext (cand (k + 1) xNext uWarm) 1 = ![1 / 4 * xNext 0] := by
          ext i; fin_cases i; simp [mpcPredState_succ, sys, cand, dotProduct]; ring
        have hpred2 : mpcPredState sys xNext uWarm 1 = ![1 / 2 * xNext 0] := by
          ext i; fin_cases i; simp [mpcPredState_succ, sys, huWarm_zero, dotProduct]
        simp only [mpcCost_succ, mpcPredState_zero, sub_zero, Qu0, quadWeightNormSq_zero_matrix,
          add_zero, zero_add, hpred1, hpred2]
        simp only [quadWeightNormSq_apply, Qx, QN, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
        norm_num [Matrix.mulVec]
        nlinarith [sq_pos_of_pos hxNext_pos]
      have hsel : acceptRejectSelect sys Qx Qu0 QN 1 xNext 0 0 uWarm (cand (k + 1) xNext uWarm) =
          cand (k + 1) xNext uWarm := by
        simp [acceptRejectSelect_apply, hcost_lt]
      dsimp only
      rw [hsel]
      refine ⟨hxNext_pos, ?_, ?_⟩
      · change -(1 / 4 : ℝ) * xNext 0 ≤ (cand (k + 1) xNext uWarm 0) 0
        simp [cand]
      · simp [cand]
  refine ⟨sys, X, U, Ω, Qx, QN, Qu0, K0, 0, 0, 0, cand, x₀, u₀, hQx, Matrix.PosSemidef.zero,
    hQN, hss, hLyap, hinv, htermU, hu₀, hcand, fun htend ↦ ?_⟩
  have hout : ∀ k : ℕ,
      (sys.outputTraj (reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu0 QN 1 K0 0 0 cand x₀ u₀ k).2 0) 0 = 1 / 2 := fun k ↦ by
    have hC : sys.C = 0 := rfl
    have hD : ∀ v : Fin 2 → ℝ, (sys.D *ᵥ v) 0 = v 1 := fun v ↦ by simp [sys, dotProduct]
    simp only [DiscreteLTISystem.outputTraj_apply, Pi.add_apply, hC, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add]
    rw [hD, (htraj k).2.2]
  have h0 : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hpi := (tendsto_pi_nhds.mp htend) 0
    simp only [Pi.zero_apply] at hpi
    simpa only [hout] using hpi
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at heq

end BenchmarkWitness

end Papers.arxiv_2507_00863

end
