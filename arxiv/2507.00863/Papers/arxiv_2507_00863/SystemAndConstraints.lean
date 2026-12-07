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

public import PaperLib.Optimization.Control.ZeroOrderHold
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.BoxProjection.ExtendedBox

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact

/-!
# System Dynamics, Zero-Order Hold Discretization, Box Constraints, and Steady States

This module formalizes the dynamical system models, zero-order hold (ZOH) discretization,
finite and extended-real hyperrectangle state/input constraints, and steady-state / admissible
reference geometry of the REAP-T framework (Amiri and Hosseinzadeh, `arXiv:2507.00863`, Section 2
and Sections 3.2, 3.3, 3.5):

1. **Continuous- and discrete-time LTI models & ZOH discretization**:
   `ContinuousLTISystem`, `DiscreteLTISystem`, recursive state and output trajectories
   `DiscreteLTISystem.stateTraj` and `DiscreteLTISystem.outputTraj`, ZOH discretization
   `zohDiscretize`, integral and nonsingular inverse formulas `zohDiscretize_B_eq_integral` and
   `zohDiscretize_B_eq_inv_mul`, exact uniform-grid trajectory matching
   `zohDiscretize_exact_trajectory`, and Kalman rank criteria `isControllable_iff_kalmanRank` and
   `isObservable_iff_kalmanRank`.
2. **Finite box constraints (`stateBox`, `inputBox`)**:
   Convexity (`convex_stateBox`, `convex_inputBox`), closedness (`isClosed_stateBox`,
   `isClosed_inputBox`), compactness (`isCompact_stateBox`, `isCompact_inputBox`), nonemptiness
   (`nonempty_stateBox_iff`, `nonempty_inputBox_iff`), and strict-inequality topological interior
   characterizations (`mem_interior_stateBox_iff`, `nonempty_interior_stateBox_iff`,
   `mem_interior_inputBox_iff`, `nonempty_interior_inputBox_iff`).
3. **Extended-real box constraints (`extendedStateBox`, `extendedInputBox`)**:
   Hyperrectangles in `n → ℝ` and `p → ℝ` with bounds in `EReal` (permitting `±∞`), embedding
   finite box constraints (`extendedStateBox_coe_eq_stateBox`, `extendedInputBox_coe_eq_inputBox`),
   convexity, closedness, nonemptiness, and strict-inequality interior characterizations.
4. **Steady-state configurations and admissible references**:
   Equilibrium relation `IsSteadyState`, interior-feasible reference predicate
   `IsAdmissibleReference` and set `admissibleReferenceSet`, invariance of steady-state
   trajectories (`stateTraj_eq_const_of_isSteadyState`, `outputTraj_eq_const_of_isSteadyState`),
   convexity of `admissibleReferenceSet` (`convex_admissibleReferenceSet`), affine difference
   characterization `isSteadyState_sub_iff`, and explicit 2-state, 2-input, 1-output witnesses
   (`exists_distinct_steadyStates_witness`, `exists_continuousLTISystem_zoh_witness`).

## Main declarations

- `ContinuousLTISystem`, `DiscreteLTISystem`.
- `DiscreteLTISystem.stateTraj`, `DiscreteLTISystem.stateTraj_def`,
  `DiscreteLTISystem.stateTraj_zero`, `DiscreteLTISystem.stateTraj_succ`,
  `DiscreteLTISystem.outputTraj`, `DiscreteLTISystem.outputTraj_def`,
  `DiscreteLTISystem.outputTraj_apply`.
- `zohDiscretize`, `zohDiscretize_def`, `zohDiscretize_A`, `zohDiscretize_B`,
  `zohDiscretize_C`, `zohDiscretize_D`, `zohDiscretize_B_eq_integral`,
  `zohDiscretize_B_eq_inv_mul`, `zohDiscretize_exact_trajectory`,
  `zohDiscretize_exact_output_trajectory`.
- `isControllable_iff_kalmanRank`, `isObservable_iff_kalmanRank`.
- `stateBox`, `stateBox_def`, `mem_stateBox_iff`, `convex_stateBox`, `isClosed_stateBox`,
  `isCompact_stateBox`, `nonempty_stateBox_iff`, `mem_interior_stateBox_iff`,
  `nonempty_interior_stateBox_iff`.
- `inputBox`, `inputBox_def`, `mem_inputBox_iff`, `convex_inputBox`, `isClosed_inputBox`,
  `isCompact_inputBox`, `nonempty_inputBox_iff`, `mem_interior_inputBox_iff`,
  `nonempty_interior_inputBox_iff`.
- `extendedStateBox`, `extendedStateBox_def`, `mem_extendedStateBox_iff`,
  `extendedStateBox_coe_eq_stateBox`, `convex_extendedStateBox`, `isClosed_extendedStateBox`,
  `mem_interior_extendedStateBox_iff`, `nonempty_extendedStateBox_iff`.
- `extendedInputBox`, `extendedInputBox_def`, `mem_extendedInputBox_iff`,
  `extendedInputBox_coe_eq_inputBox`, `convex_extendedInputBox`, `isClosed_extendedInputBox`,
  `mem_interior_extendedInputBox_iff`, `nonempty_extendedInputBox_iff`.
- `IsSteadyState`, `isSteadyState_def`, `isSteadyState_iff`, `IsAdmissibleReference`,
  `isAdmissibleReference_def`, `isAdmissibleReference_iff`, `admissibleReferenceSet`,
  `admissibleReferenceSet_def`, `mem_admissibleReferenceSet_iff`.
- `stateTraj_eq_const_of_isSteadyState`, `outputTraj_eq_const_of_isSteadyState`,
  `convex_admissibleReferenceSet`, `isSteadyState_sub_iff`, `isSteadyState_zero_sub_iff`,
  `isAdmissibleReference_stateBox_inputBox_iff`, `exists_distinct_steadyStates_witness`,
  `exists_continuousLTISystem_zoh_witness`.

## Source correspondence

Corresponds to `mainarXive.tex`:
- Section 2 (Continuous- and Discrete-Time LTI Systems, Equations `(1)`–`(2)`) and Section 3.2:
  `ContinuousLTISystem`, `DiscreteLTISystem`, `DiscreteLTISystem.stateTraj`,
  `DiscreteLTISystem.outputTraj`, `zohDiscretize`, `zohDiscretize_B_eq_integral`,
  `zohDiscretize_B_eq_inv_mul`, `zohDiscretize_exact_trajectory`, `isControllable_iff_kalmanRank`.
- Section 2 (State/Input Box Constraints, Equations `(3)`–`(4)`): `stateBox` and `inputBox` with
  convexity, closedness, compactness, nonemptiness, and interior properties.
- Section 3.3 (Extended-Real Constraints, Equations `(8)`–`(9)`): `extendedStateBox` and
  `extendedInputBox` supporting `⊤` (`Inf`) and `⊥` (`-Inf`) bounds.
- Section 2 (Steady State Equation `(5)`) and Section 3.4 (Remarks 3.2 and 3.3):
  `IsSteadyState`, `IsAdmissibleReference`, `admissibleReferenceSet`,
  `stateTraj_eq_const_of_isSteadyState`, `outputTraj_eq_const_of_isSteadyState`,
  `convex_admissibleReferenceSet`, `isSteadyState_sub_iff`, and
  `exists_distinct_steadyStates_witness`.
- Section 3.5: `isObservable_iff_kalmanRank`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_00863

/-! ### 1. Continuous- and Discrete-Time LTI Systems and ZOH Discretization -/

section LTISystems

/-- Continuous-time Linear Time-Invariant (LTI) system
$\dot{x}(t) = A_c x(t) + B_c u(t)$, $y(t) = C_c x(t) + D_c u(t)$ with state index `n`,
input index `p`, and output index `m`. -/
@[ext]
structure ContinuousLTISystem (n p m : Type*) where
  /-- Continuous-time state matrix $A_c \in \mathbb{R}^{n \times n}$. -/
  Ac : Matrix n n ℝ
  /-- Continuous-time input matrix $B_c \in \mathbb{R}^{n \times p}$. -/
  Bc : Matrix n p ℝ
  /-- Continuous-time output matrix $C_c \in \mathbb{R}^{m \times n}$. -/
  Cc : Matrix m n ℝ
  /-- Continuous-time feedthrough matrix $D_c \in \mathbb{R}^{m \times p}$. -/
  Dc : Matrix m p ℝ

/-- Discrete-time Linear Time-Invariant (LTI) system
$x(k + 1) = A x(k) + B u(k)$, $y(k) = C x(k) + D u(k)$ with state index `n`,
input index `p`, and output index `m`. -/
@[ext]
structure DiscreteLTISystem (n p m : Type*) where
  /-- Discrete-time state transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix n n ℝ
  /-- Discrete-time input matrix $B \in \mathbb{R}^{n \times p}$. -/
  B : Matrix n p ℝ
  /-- Discrete-time output matrix $C \in \mathbb{R}^{m \times n}$. -/
  C : Matrix m n ℝ
  /-- Discrete-time feedthrough matrix $D \in \mathbb{R}^{m \times p}$. -/
  D : Matrix m p ℝ

/-- Discrete-time state trajectory $x(k)$ of `sys` starting from initial state `x₀` under
input sequence `u : ℕ → p → ℝ`. -/
@[expose] def DiscreteLTISystem.stateTraj {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x₀ u k

/-- Definitional characterization of `DiscreteLTISystem.stateTraj`. -/
theorem DiscreteLTISystem.stateTraj_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (k : ℕ) :
    sys.stateTraj x₀ u k = Matrix.controlTrajectory sys.A sys.B x₀ u k := rfl

/-- Initial state condition $x(0) = x_0$ for `DiscreteLTISystem.stateTraj`. -/
@[simp, grind =]
lemma DiscreteLTISystem.stateTraj_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    sys.stateTraj x₀ u 0 = x₀ := rfl

/-- One-step recursion $x(k + 1) = A x(k) + B u(k)$ for `DiscreteLTISystem.stateTraj`. -/
@[simp, grind =]
lemma DiscreteLTISystem.stateTraj_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (k : ℕ) :
    sys.stateTraj x₀ u (k + 1) = sys.A *ᵥ sys.stateTraj x₀ u k + sys.B *ᵥ u k := rfl

/-- Discrete-time output trajectory $y(k) = C x(k) + D u(k)$ of `sys` starting from `x₀` under
input sequence `u`. -/
@[expose] def DiscreteLTISystem.outputTraj {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (k : ℕ) : m → ℝ :=
  sys.C *ᵥ sys.stateTraj x₀ u k + sys.D *ᵥ u k

/-- Definitional characterization of `DiscreteLTISystem.outputTraj`. -/
theorem DiscreteLTISystem.outputTraj_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (k : ℕ) :
    sys.outputTraj x₀ u k = sys.C *ᵥ sys.stateTraj x₀ u k + sys.D *ᵥ u k := rfl

/-- Pointwise evaluation $y(k) = C x(k) + D u(k)$ of `DiscreteLTISystem.outputTraj`. -/
@[simp, grind =]
lemma DiscreteLTISystem.outputTraj_apply {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (k : ℕ) :
    sys.outputTraj x₀ u k = sys.C *ᵥ sys.stateTraj x₀ u k + sys.D *ᵥ u k := rfl

/-- Zero-order hold (ZOH) discretization of a continuous-time LTI system `sys` with sampling
period `ΔT`. -/
@[expose] noncomputable def zohDiscretize {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) : DiscreteLTISystem n p m where
  A := Dynamics.zohStateMat sys.Ac ΔT
  B := Dynamics.zohInputMat sys.Ac sys.Bc ΔT
  C := sys.Cc
  D := sys.Dc

/-- Definitional unfolding of `zohDiscretize`. -/
theorem zohDiscretize_def {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) :
    zohDiscretize sys ΔT =
      { A := Dynamics.zohStateMat sys.Ac ΔT
        B := Dynamics.zohInputMat sys.Ac sys.Bc ΔT
        C := sys.Cc
        D := sys.Dc } := rfl

/-- Discrete state matrix $A = \exp(Ac \Delta T)$ of `zohDiscretize sys ΔT`. -/
@[simp, grind =]
lemma zohDiscretize_A {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) :
    (zohDiscretize sys ΔT).A = Dynamics.zohStateMat sys.Ac ΔT := rfl

/-- Discrete input matrix of `zohDiscretize sys ΔT`. -/
@[simp, grind =]
lemma zohDiscretize_B {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) :
    (zohDiscretize sys ΔT).B = Dynamics.zohInputMat sys.Ac sys.Bc ΔT := rfl

/-- Discrete output matrix $C = Cc$ of `zohDiscretize sys ΔT`. -/
@[simp, grind =]
lemma zohDiscretize_C {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) :
    (zohDiscretize sys ΔT).C = sys.Cc := rfl

/-- Discrete feedthrough matrix $D = Dc$ of `zohDiscretize sys ΔT`. -/
@[simp, grind =]
lemma zohDiscretize_D {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) :
    (zohDiscretize sys ΔT).D = sys.Dc := rfl

/-- Integral representation $B = \bigl(\int_0^{\Delta T} e^{\tau Ac}\,d\tau\bigr) Bc$ for
the ZOH-discretized input matrix. -/
theorem zohDiscretize_B_eq_integral {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) :
    (zohDiscretize sys ΔT).B =
      (∫ τ in (0 : ℝ)..ΔT, NormedSpace.exp (τ • sys.Ac)) * sys.Bc := by
  rw [zohDiscretize_B sys ΔT, Dynamics.zohInputMat_eq_integral_exp_mul sys.Ac sys.Bc ΔT]

/-- Closed-form matrix-inverse formula $B = Ac^{-1} (e^{Ac \Delta T} - I) Bc$ when $Ac$
is invertible (`IsUnit sys.Ac`). -/
theorem zohDiscretize_B_eq_inv_mul {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : ContinuousLTISystem n p m) (ΔT : ℝ) (hA : IsUnit sys.Ac) :
    (zohDiscretize sys ΔT).B =
      (sys.Ac)⁻¹ * (Dynamics.zohStateMat sys.Ac ΔT - 1) * sys.Bc := by
  have hdet : IsUnit sys.Ac.det := (Matrix.isUnit_iff_isUnit_det sys.Ac).mp hA
  have hmul := Dynamics.mul_zohInputMat_add sys.Ac sys.Bc ΔT
  have hsub : sys.Ac * Dynamics.zohInputMat sys.Ac sys.Bc ΔT =
      (Dynamics.zohStateMat sys.Ac ΔT - 1) * sys.Bc := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq hmul
  rw [zohDiscretize_B, Matrix.mul_assoc]
  calc
    Dynamics.zohInputMat sys.Ac sys.Bc ΔT
        = 1 * Dynamics.zohInputMat sys.Ac sys.Bc ΔT := (Matrix.one_mul _).symm
    _ = ((sys.Ac)⁻¹ * sys.Ac) * Dynamics.zohInputMat sys.Ac sys.Bc ΔT := by
      rw [Matrix.nonsing_inv_mul sys.Ac hdet]
    _ = (sys.Ac)⁻¹ * (sys.Ac * Dynamics.zohInputMat sys.Ac sys.Bc ΔT) :=
      Matrix.mul_assoc _ _ _
    _ = (sys.Ac)⁻¹ * ((Dynamics.zohStateMat sys.Ac ΔT - 1) * sys.Bc) := by rw [hsub]

/-- Exact state trajectory matching between a continuous-time LTI solution driven by a
piecewise-constant ZOH input on $[0, N \Delta T]$ and `(zohDiscretize sys ΔT).stateTraj` at
every sampling instant $t_k = k \Delta T$ ($k \le N$). -/
theorem zohDiscretize_exact_trajectory {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : ContinuousLTISystem n p m) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (N : ℕ)
    {x : ℝ → n → ℝ} {u : ℕ → p → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 ((N : ℝ) * ΔT)))
    (hderiv : ∀ t ∈ Set.Ioo 0 ((N : ℝ) * ΔT) \
        (Dynamics.gridNodesFinset 0 ((N : ℝ) * ΔT) N : Set ℝ),
      HasDerivAt x
        (sys.Ac *ᵥ x t +
          sys.Bc *ᵥ Dynamics.piecewiseConstFun 0 ((N : ℝ) * ΔT) N u t) t) :
    ∀ k ≤ N, x ((k : ℝ) * ΔT) = (zohDiscretize sys ΔT).stateTraj (x 0) u k := by
  cases N with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  | succ N =>
    have hab : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * ΔT :=
      mul_nonneg (Nat.cast_nonneg (N + 1)) hΔT
    have hne : (((N + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hstep : Dynamics.timeGridStep 0 (((N + 1 : ℕ) : ℝ) * ΔT) (N + 1) = ΔT := by
      rw [Dynamics.timeGridStep_apply, sub_zero, mul_div_cancel_left₀ ΔT hne]
    have hnode : ∀ k : ℕ,
        Dynamics.timeGridNode 0 (((N + 1 : ℕ) : ℝ) * ΔT) (N + 1) k = (k : ℝ) * ΔT := by
      intro k
      rw [Dynamics.timeGridNode_apply, zero_add, hstep]
    have htraj := Dynamics.eq_zoh_trajectory_of_piecewiseConstFun hab hx hderiv
    intro k hk
    have hk' := htraj k hk
    rw [hnode k, hstep] at hk'
    rw [DiscreteLTISystem.stateTraj_def, zohDiscretize_A, zohDiscretize_B]
    exact hk'

/-- Exact output trajectory matching at sampling instants $k \Delta T$ ($k < N$) for strictly
positive sampling period $0 < \Delta T$. -/
theorem zohDiscretize_exact_output_trajectory {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    (sys : ContinuousLTISystem n p m) {ΔT : ℝ} (hΔT : 0 < ΔT) (N : ℕ)
    {x : ℝ → n → ℝ} {y : ℝ → m → ℝ} {u : ℕ → p → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 ((N : ℝ) * ΔT)))
    (hderiv : ∀ t ∈ Set.Ioo 0 ((N : ℝ) * ΔT) \
        (Dynamics.gridNodesFinset 0 ((N : ℝ) * ΔT) N : Set ℝ),
      HasDerivAt x
        (sys.Ac *ᵥ x t +
          sys.Bc *ᵥ Dynamics.piecewiseConstFun 0 ((N : ℝ) * ΔT) N u t) t)
    (hy : ∀ t, y t =
      sys.Cc *ᵥ x t + sys.Dc *ᵥ Dynamics.piecewiseConstFun 0 ((N : ℝ) * ΔT) N u t) :
    ∀ k < N, y ((k : ℝ) * ΔT) = (zohDiscretize sys ΔT).outputTraj (x 0) u k := by
  intro k hk
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hb_pos : (0 : ℝ) < (N : ℝ) * ΔT := mul_pos (Nat.cast_pos.mpr hN) hΔT
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hstep : Dynamics.timeGridStep 0 ((N : ℝ) * ΔT) N = ΔT := by
    rw [Dynamics.timeGridStep_apply, sub_zero, mul_div_cancel_left₀ ΔT hne]
  have hnode : ∀ j : ℕ, Dynamics.timeGridNode 0 ((N : ℝ) * ΔT) N j = (j : ℝ) * ΔT := by
    intro j
    rw [Dynamics.timeGridNode_apply, zero_add, hstep]
  have hmem_Ico : (k : ℝ) * ΔT ∈
      Set.Ico (Dynamics.timeGridNode 0 ((N : ℝ) * ΔT) N k)
        (Dynamics.timeGridNode 0 ((N : ℝ) * ΔT) N (k + 1)) := by
    rw [hnode k, hnode (k + 1)]
    exact ⟨le_rfl, mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hΔT⟩
  have hpc : Dynamics.piecewiseConstFun 0 ((N : ℝ) * ΔT) N u ((k : ℝ) * ΔT) = u k :=
    Dynamics.piecewiseConstFun_apply_of_mem_Ico hb_pos hN u hmem_Ico
  have hx_eq := zohDiscretize_exact_trajectory sys hΔT.le N hx hderiv k hk.le
  rw [hy ((k : ℝ) * ΔT), hpc, hx_eq, DiscreteLTISystem.outputTraj_apply,
    zohDiscretize_C, zohDiscretize_D]

/-- Kalman rank criterion for controllability of a discrete-time LTI system: `(A, B)` is
controllable if and only if its controllability rank equals the state dimension `Fintype.card n`.
-/
theorem isControllable_iff_kalmanRank {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) :
    Matrix.IsControllable sys.A sys.B ↔
      Matrix.controllabilityRank sys.A sys.B = Fintype.card n :=
  (Matrix.controllabilityRank_eq_card_iff_isControllable sys.A sys.B).symm

/-- Kalman rank criterion for observability of a discrete-time LTI system: `(A, C)` is
observable if and only if its observability rank equals the state dimension `Fintype.card n`. -/
theorem isObservable_iff_kalmanRank {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : DiscreteLTISystem n p m) :
    Matrix.IsObservable sys.A sys.C ↔
      Matrix.observabilityRank sys.A sys.C = Fintype.card n :=
  (Matrix.observabilityRank_eq_card_iff_isObservable sys.A sys.C).symm

end LTISystems

/-! ### 2. Finite State and Input Box Constraints -/

section FiniteBoxConstraints

private lemma realBox_eq_univ_pi {ι : Type*} (bMin bMax : ι → ℝ) :
    {v : ι → ℝ | ∀ i, bMin i ≤ v i ∧ v i ≤ bMax i} =
      Set.univ.pi fun i ↦ Set.Icc (bMin i) (bMax i) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]

private lemma convex_realBox {ι : Type*} (bMin bMax : ι → ℝ) :
    Convex ℝ {v : ι → ℝ | ∀ i, bMin i ≤ v i ∧ v i ≤ bMax i} := by
  rw [realBox_eq_univ_pi]
  exact convex_pi fun i _ ↦ convex_Icc (bMin i) (bMax i)

private lemma isClosed_realBox {ι : Type*} (bMin bMax : ι → ℝ) :
    IsClosed {v : ι → ℝ | ∀ i, bMin i ≤ v i ∧ v i ≤ bMax i} := by
  rw [realBox_eq_univ_pi]
  exact isClosed_set_pi fun i _ ↦ isClosed_Icc

private lemma isCompact_realBox {ι : Type*} (bMin bMax : ι → ℝ) :
    IsCompact {v : ι → ℝ | ∀ i, bMin i ≤ v i ∧ v i ≤ bMax i} := by
  rw [realBox_eq_univ_pi]
  exact isCompact_univ_pi fun i ↦ isCompact_Icc

private lemma nonempty_realBox_iff {ι : Type*} (bMin bMax : ι → ℝ) :
    ({v : ι → ℝ | ∀ i, bMin i ≤ v i ∧ v i ≤ bMax i}).Nonempty ↔ ∀ i, bMin i ≤ bMax i := by
  refine ⟨fun ⟨v, hv⟩ i ↦ (hv i).1.trans (hv i).2, fun h ↦ ⟨bMin, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

private lemma mem_interior_realBox_iff {ι : Type*} [Finite ι] (bMin bMax v : ι → ℝ) :
    v ∈ interior {w : ι → ℝ | ∀ i, bMin i ≤ w i ∧ w i ≤ bMax i} ↔
      ∀ i, bMin i < v i ∧ v i < bMax i := by
  rw [realBox_eq_univ_pi, interior_pi_set Set.finite_univ]
  simp [interior_Icc]

private lemma nonempty_interior_realBox_iff {ι : Type*} [Finite ι] (bMin bMax : ι → ℝ) :
    (interior {v : ι → ℝ | ∀ i, bMin i ≤ v i ∧ v i ≤ bMax i}).Nonempty ↔
      ∀ i, bMin i < bMax i := by
  simp_rw [Set.Nonempty, mem_interior_realBox_iff]
  refine ⟨fun ⟨v, hv⟩ i ↦ (hv i).1.trans (hv i).2, fun h ↦
    ⟨fun i ↦ (bMin i + bMax i) / 2, fun i ↦
      ⟨left_lt_add_div_two.mpr (h i), add_div_two_lt_right.mpr (h i)⟩⟩⟩

/-- Finite coordinate-box state constraint set
$\mathcal{X} = \{x \in \mathbb{R}^n : \underline{x}_i \le x_i \le \bar{x}_i\}$. -/
@[expose] def stateBox {n : Type*} (xMin xMax : n → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, xMin i ≤ x i ∧ x i ≤ xMax i}

/-- Definitional unfolding of `stateBox`. -/
theorem stateBox_def {n : Type*} (xMin xMax : n → ℝ) :
    stateBox xMin xMax = {x | ∀ i, xMin i ≤ x i ∧ x i ≤ xMax i} := rfl

/-- Membership characterization for `stateBox`. -/
@[simp, grind =]
lemma mem_stateBox_iff {n : Type*} {xMin xMax : n → ℝ} {x : n → ℝ} :
    x ∈ stateBox xMin xMax ↔ ∀ i, xMin i ≤ x i ∧ x i ≤ xMax i := Iff.rfl

/-- Convexity of `stateBox xMin xMax`. -/
theorem convex_stateBox {n : Type*} (xMin xMax : n → ℝ) :
    Convex ℝ (stateBox xMin xMax) :=
  convex_realBox xMin xMax

/-- Topological closedness of `stateBox xMin xMax`. -/
theorem isClosed_stateBox {n : Type*} (xMin xMax : n → ℝ) :
    IsClosed (stateBox xMin xMax) :=
  isClosed_realBox xMin xMax

/-- Topological compactness of `stateBox xMin xMax`. -/
theorem isCompact_stateBox {n : Type*} (xMin xMax : n → ℝ) :
    IsCompact (stateBox xMin xMax) :=
  isCompact_realBox xMin xMax

/-- Nonemptiness criterion for `stateBox xMin xMax`: nonempty iff `xMin i ≤ xMax i` for all `i`.
-/
theorem nonempty_stateBox_iff {n : Type*} (xMin xMax : n → ℝ) :
    (stateBox xMin xMax).Nonempty ↔ ∀ i, xMin i ≤ xMax i :=
  nonempty_realBox_iff xMin xMax

/-- Characterization of the topological interior of `stateBox xMin xMax` via strict coordinate
inequalities `xMin i < x i ∧ x i < xMax i`. -/
theorem mem_interior_stateBox_iff {n : Type*} [Finite n]
    (xMin xMax : n → ℝ) (x : n → ℝ) :
    x ∈ interior (stateBox xMin xMax) ↔ ∀ i, xMin i < x i ∧ x i < xMax i :=
  mem_interior_realBox_iff xMin xMax x

/-- Nonemptiness criterion for the interior of `stateBox xMin xMax`: nonempty iff `xMin i < xMax i`
for all `i`. -/
theorem nonempty_interior_stateBox_iff {n : Type*} [Finite n] (xMin xMax : n → ℝ) :
    (interior (stateBox xMin xMax)).Nonempty ↔ ∀ i, xMin i < xMax i :=
  nonempty_interior_realBox_iff xMin xMax

/-- Finite coordinate-box control input constraint set
$\mathcal{U} = \{u \in \mathbb{R}^p : \underline{u}_i \le u_i \le \bar{u}_i\}$. -/
@[expose] def inputBox {p : Type*} (uMin uMax : p → ℝ) : Set (p → ℝ) :=
  {u | ∀ i, uMin i ≤ u i ∧ u i ≤ uMax i}

/-- Definitional unfolding of `inputBox`. -/
theorem inputBox_def {p : Type*} (uMin uMax : p → ℝ) :
    inputBox uMin uMax = {u | ∀ i, uMin i ≤ u i ∧ u i ≤ uMax i} := rfl

/-- Membership characterization for `inputBox`. -/
@[simp, grind =]
lemma mem_inputBox_iff {p : Type*} {uMin uMax : p → ℝ} {u : p → ℝ} :
    u ∈ inputBox uMin uMax ↔ ∀ i, uMin i ≤ u i ∧ u i ≤ uMax i := Iff.rfl

/-- Convexity of `inputBox uMin uMax`. -/
theorem convex_inputBox {p : Type*} (uMin uMax : p → ℝ) :
    Convex ℝ (inputBox uMin uMax) :=
  convex_realBox uMin uMax

/-- Topological closedness of `inputBox uMin uMax`. -/
theorem isClosed_inputBox {p : Type*} (uMin uMax : p → ℝ) :
    IsClosed (inputBox uMin uMax) :=
  isClosed_realBox uMin uMax

/-- Topological compactness of `inputBox uMin uMax`. -/
theorem isCompact_inputBox {p : Type*} (uMin uMax : p → ℝ) :
    IsCompact (inputBox uMin uMax) :=
  isCompact_realBox uMin uMax

/-- Nonemptiness criterion for `inputBox uMin uMax`: nonempty iff `uMin i ≤ uMax i` for all `i`.
-/
theorem nonempty_inputBox_iff {p : Type*} (uMin uMax : p → ℝ) :
    (inputBox uMin uMax).Nonempty ↔ ∀ i, uMin i ≤ uMax i :=
  nonempty_realBox_iff uMin uMax

/-- Characterization of the topological interior of `inputBox uMin uMax` via strict coordinate
inequalities `uMin i < u i ∧ u i < uMax i`. -/
theorem mem_interior_inputBox_iff {p : Type*} [Finite p]
    (uMin uMax : p → ℝ) (u : p → ℝ) :
    u ∈ interior (inputBox uMin uMax) ↔ ∀ i, uMin i < u i ∧ u i < uMax i :=
  mem_interior_realBox_iff uMin uMax u

/-- Nonemptiness criterion for the interior of `inputBox uMin uMax`: nonempty iff `uMin i < uMax i`
for all `i`. -/
theorem nonempty_interior_inputBox_iff {p : Type*} [Finite p] (uMin uMax : p → ℝ) :
    (interior (inputBox uMin uMax)).Nonempty ↔ ∀ i, uMin i < uMax i :=
  nonempty_interior_realBox_iff uMin uMax

end FiniteBoxConstraints

/-! ### 3. Extended-Real State and Input Box Constraints -/

section ExtendedBoxConstraints

private lemma mem_preimage_extendedBox_iff {ι : Type*} (bMin bMax : ι → EReal) (v : ι → ℝ) :
    v ∈ (WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox bMin bMax ↔
      ∀ i, bMin i ≤ (v i : EReal) ∧ (v i : EReal) ≤ bMax i := by
  rw [Set.mem_preimage, BoxProjection.mem_extendedBox_iff]
  simp [BoxProjection.mem_extendedScalarInterval_iff]

private lemma preimage_extendedBox_eq_univ_pi {ι : Type*} (bMin bMax : ι → EReal) :
    (WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox bMin bMax =
      Set.univ.pi fun i ↦ BoxProjection.extendedScalarInterval (bMin i) (bMax i) := by
  ext v
  simp only [Set.mem_preimage, BoxProjection.mem_extendedBox_iff, Set.mem_univ_pi]

private lemma convex_preimage_extendedBox {ι : Type*} (bMin bMax : ι → EReal) :
    Convex ℝ ((WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox bMin bMax) := by
  intro x hx y hy a b ha hb hab
  have h := BoxProjection.convex_extendedBox bMin bMax hx hy ha hb hab
  simpa only [Set.mem_preimage, WithLp.toLp_add, WithLp.toLp_smul] using h

private lemma isClosed_preimage_extendedBox {ι : Type*} [Finite ι] (bMin bMax : ι → EReal) :
    IsClosed ((WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox bMin bMax) :=
  (BoxProjection.isClosed_extendedBox bMin bMax).preimage
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

private lemma mem_interior_extendedScalarInterval_iff (a b : EReal) (t : ℝ) :
    t ∈ interior (BoxProjection.extendedScalarInterval a b) ↔
      a < (t : EReal) ∧ (t : EReal) < b := by
  cases a with
  | top =>
    have hempty : BoxProjection.extendedScalarInterval ⊤ b = ∅ := by
      ext s
      simp [EReal.coe_ne_top]
    rw [hempty, interior_empty]
    simp [not_top_lt]
  | bot =>
    cases b with
    | bot =>
      have hempty : BoxProjection.extendedScalarInterval ⊥ ⊥ = ∅ := by
        ext s
        simp [EReal.coe_ne_bot]
      rw [hempty, interior_empty]
      simp [not_lt_bot]
    | top =>
      rw [BoxProjection.extendedScalarInterval_bot_top_eq_univ, interior_univ]
      simp [EReal.bot_lt_coe, EReal.coe_lt_top]
    | coe s =>
      rw [BoxProjection.extendedScalarInterval_bot_coe_eq_Iic, interior_Iic]
      simp [EReal.bot_lt_coe, EReal.coe_lt_coe_iff]
  | coe r =>
    cases b with
    | bot =>
      have hempty : BoxProjection.extendedScalarInterval (r : EReal) ⊥ = ∅ := by
        ext s
        simp [EReal.coe_ne_bot]
      rw [hempty, interior_empty]
      simp [not_lt_bot]
    | top =>
      rw [BoxProjection.extendedScalarInterval_coe_top_eq_Ici, interior_Ici]
      simp [EReal.coe_lt_coe_iff, EReal.coe_lt_top]
    | coe s =>
      rw [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, interior_Icc]
      simp [EReal.coe_lt_coe_iff]

private lemma mem_interior_preimage_extendedBox_iff {ι : Type*} [Finite ι]
    (bMin bMax : ι → EReal) (v : ι → ℝ) :
    v ∈ interior ((WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox bMin bMax) ↔
      ∀ i, bMin i < (v i : EReal) ∧ (v i : EReal) < bMax i := by
  rw [preimage_extendedBox_eq_univ_pi, interior_pi_set Set.finite_univ]
  simp [mem_interior_extendedScalarInterval_iff]

private lemma nonempty_preimage_extendedBox_iff {ι : Type*} (bMin bMax : ι → EReal) :
    ((WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox bMin bMax).Nonempty ↔
      BoxProjection.IsExtendedBox bMin bMax := by
  rw [← BoxProjection.nonempty_extendedBox_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨WithLp.ofLp v, hv⟩⟩

/-- Extended-real state constraint box in `n → ℝ` permitting finite bounds as well as `⊥`
(`-Inf`) and `⊤` (`Inf`) endpoints, defined as the preimage of `BoxProjection.extendedBox` under
`WithLp.toLp 2`. -/
@[expose] def extendedStateBox {n : Type*} (xMin xMax : n → EReal) : Set (n → ℝ) :=
  (WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox xMin xMax

/-- Definitional unfolding of `extendedStateBox`. -/
theorem extendedStateBox_def {n : Type*} (xMin xMax : n → EReal) :
    extendedStateBox xMin xMax = (WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox xMin xMax := rfl

/-- Coordinatewise membership characterization of `extendedStateBox`. -/
@[simp, grind =]
lemma mem_extendedStateBox_iff {n : Type*} {xMin xMax : n → EReal} {x : n → ℝ} :
    x ∈ extendedStateBox xMin xMax ↔
      ∀ i, xMin i ≤ (x i : EReal) ∧ (x i : EReal) ≤ xMax i :=
  mem_preimage_extendedBox_iff xMin xMax x

/-- For real-valued bounds `xMin, xMax : n → ℝ`, `extendedStateBox` coincides with `stateBox`.
-/
theorem extendedStateBox_coe_eq_stateBox {n : Type*} (xMin xMax : n → ℝ) :
    extendedStateBox (fun i ↦ (xMin i : EReal)) (fun i ↦ (xMax i : EReal)) =
      stateBox xMin xMax := by
  ext x
  simp only [mem_extendedStateBox_iff, mem_stateBox_iff, EReal.coe_le_coe_iff]

/-- Convexity of `extendedStateBox xMin xMax`. -/
theorem convex_extendedStateBox {n : Type*} (xMin xMax : n → EReal) :
    Convex ℝ (extendedStateBox xMin xMax) :=
  convex_preimage_extendedBox xMin xMax

/-- Topological closedness of `extendedStateBox xMin xMax` for finite index types `n`. -/
theorem isClosed_extendedStateBox {n : Type*} [Finite n] (xMin xMax : n → EReal) :
    IsClosed (extendedStateBox xMin xMax) :=
  isClosed_preimage_extendedBox xMin xMax

/-- Characterization of the topological interior of `extendedStateBox xMin xMax` via strict
extended-real coordinate inequalities. -/
theorem mem_interior_extendedStateBox_iff {n : Type*} [Finite n]
    (xMin xMax : n → EReal) (x : n → ℝ) :
    x ∈ interior (extendedStateBox xMin xMax) ↔
      ∀ i, xMin i < (x i : EReal) ∧ (x i : EReal) < xMax i :=
  mem_interior_preimage_extendedBox_iff xMin xMax x

/-- Nonemptiness characterization of `extendedStateBox xMin xMax` via
`BoxProjection.IsExtendedBox`. -/
theorem nonempty_extendedStateBox_iff {n : Type*} (xMin xMax : n → EReal) :
    (extendedStateBox xMin xMax).Nonempty ↔ BoxProjection.IsExtendedBox xMin xMax :=
  nonempty_preimage_extendedBox_iff xMin xMax

/-- Extended-real control input constraint box in `p → ℝ` permitting finite bounds as well as `⊥`
(`-Inf`) and `⊤` (`Inf`) endpoints, defined as the preimage of `BoxProjection.extendedBox` under
`WithLp.toLp 2`. -/
@[expose] def extendedInputBox {p : Type*} (uMin uMax : p → EReal) : Set (p → ℝ) :=
  (WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox uMin uMax

/-- Definitional unfolding of `extendedInputBox`. -/
theorem extendedInputBox_def {p : Type*} (uMin uMax : p → EReal) :
    extendedInputBox uMin uMax = (WithLp.toLp 2) ⁻¹' BoxProjection.extendedBox uMin uMax := rfl

/-- Coordinatewise membership characterization of `extendedInputBox`. -/
@[simp, grind =]
lemma mem_extendedInputBox_iff {p : Type*} {uMin uMax : p → EReal} {u : p → ℝ} :
    u ∈ extendedInputBox uMin uMax ↔
      ∀ i, uMin i ≤ (u i : EReal) ∧ (u i : EReal) ≤ uMax i :=
  mem_preimage_extendedBox_iff uMin uMax u

/-- For real-valued bounds `uMin, uMax : p → ℝ`, `extendedInputBox` coincides with `inputBox`.
-/
theorem extendedInputBox_coe_eq_inputBox {p : Type*} (uMin uMax : p → ℝ) :
    extendedInputBox (fun i ↦ (uMin i : EReal)) (fun i ↦ (uMax i : EReal)) =
      inputBox uMin uMax := by
  ext u
  simp only [mem_extendedInputBox_iff, mem_inputBox_iff, EReal.coe_le_coe_iff]

/-- Convexity of `extendedInputBox uMin uMax`. -/
theorem convex_extendedInputBox {p : Type*} (uMin uMax : p → EReal) :
    Convex ℝ (extendedInputBox uMin uMax) :=
  convex_preimage_extendedBox uMin uMax

/-- Topological closedness of `extendedInputBox uMin uMax` for finite index types `p`. -/
theorem isClosed_extendedInputBox {p : Type*} [Finite p] (uMin uMax : p → EReal) :
    IsClosed (extendedInputBox uMin uMax) :=
  isClosed_preimage_extendedBox uMin uMax

/-- Characterization of the topological interior of `extendedInputBox uMin uMax` via strict
extended-real coordinate inequalities. -/
theorem mem_interior_extendedInputBox_iff {p : Type*} [Finite p]
    (uMin uMax : p → EReal) (u : p → ℝ) :
    u ∈ interior (extendedInputBox uMin uMax) ↔
      ∀ i, uMin i < (u i : EReal) ∧ (u i : EReal) < uMax i :=
  mem_interior_preimage_extendedBox_iff uMin uMax u

/-- Nonemptiness characterization of `extendedInputBox uMin uMax` via
`BoxProjection.IsExtendedBox`. -/
theorem nonempty_extendedInputBox_iff {p : Type*} (uMin uMax : p → EReal) :
    (extendedInputBox uMin uMax).Nonempty ↔ BoxProjection.IsExtendedBox uMin uMax :=
  nonempty_preimage_extendedBox_iff uMin uMax

end ExtendedBoxConstraints

/-! ### 4. Steady-State Configurations and Admissible References -/

section SteadyStatesAndReferences

/-- Steady-state equilibrium relation for a discrete-time LTI system `sys` and reference `r`:
$\bar{x}_r = A \bar{x}_r + B \bar{u}_r$ and $r = C \bar{x}_r + D \bar{u}_r$. -/
@[expose] def IsSteadyState {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) : Prop :=
  xr = sys.A *ᵥ xr + sys.B *ᵥ ur ∧ r = sys.C *ᵥ xr + sys.D *ᵥ ur

/-- Definitional unfolding of `IsSteadyState`. -/
theorem isSteadyState_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) :
    IsSteadyState sys r xr ur =
      (xr = sys.A *ᵥ xr + sys.B *ᵥ ur ∧ r = sys.C *ᵥ xr + sys.D *ᵥ ur) := rfl

/-- Equivalence characterization of `IsSteadyState`. -/
@[simp, grind =]
lemma isSteadyState_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} :
    IsSteadyState sys r xr ur ↔
      xr = sys.A *ᵥ xr + sys.B *ᵥ ur ∧ r = sys.C *ᵥ xr + sys.D *ᵥ ur := Iff.rfl

/-- A reference signal `r` is steady-state admissible with respect to state constraints `X` and
input constraints `U` if there exists a steady-state pair `(xr, ur)` for `r` lying strictly in
`interior X × interior U`. -/
@[expose] def IsAdmissibleReference {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ)) (r : m → ℝ) : Prop :=
  ∃ xr ur, IsSteadyState sys r xr ur ∧ xr ∈ interior X ∧ ur ∈ interior U

/-- Definitional unfolding of `IsAdmissibleReference`. -/
theorem isAdmissibleReference_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ)) (r : m → ℝ) :
    IsAdmissibleReference sys X U r =
      (∃ xr ur, IsSteadyState sys r xr ur ∧ xr ∈ interior X ∧ ur ∈ interior U) := rfl

/-- Equivalence characterization of `IsAdmissibleReference`. -/
@[simp, grind =]
lemma isAdmissibleReference_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)} {r : m → ℝ} :
    IsAdmissibleReference sys X U r ↔
      ∃ xr ur, IsSteadyState sys r xr ur ∧ xr ∈ interior X ∧ ur ∈ interior U := Iff.rfl

/-- The set $\mathcal{R} \subset \mathbb{R}^m$ of all steady-state admissible references for
`sys` under state constraints `X` and input constraints `U`. -/
@[expose] def admissibleReferenceSet {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ)) : Set (m → ℝ) :=
  {r | IsAdmissibleReference sys X U r}

/-- Definitional unfolding of `admissibleReferenceSet`. -/
theorem admissibleReferenceSet_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ)) :
    admissibleReferenceSet sys X U = {r | IsAdmissibleReference sys X U r} := rfl

/-- Membership characterization for `admissibleReferenceSet`. -/
@[simp, grind =]
lemma mem_admissibleReferenceSet_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)} {r : m → ℝ} :
    r ∈ admissibleReferenceSet sys X U ↔ IsAdmissibleReference sys X U r := Iff.rfl

/-- Starting at a steady state `xr` and applying the constant steady input `ur`, the discrete-time
state trajectory remains constant at `xr` for all steps `k`. -/
theorem stateTraj_eq_const_of_isSteadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (h : IsSteadyState sys r xr ur) :
    ∀ k : ℕ, sys.stateTraj xr (fun _ ↦ ur) k = xr := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [DiscreteLTISystem.stateTraj_succ, ih]
    exact h.1.symm

/-- Starting at a steady state `xr` and applying the constant steady input `ur`, the discrete-time
output trajectory remains constant at the reference `r` for all steps `k`. -/
theorem outputTraj_eq_const_of_isSteadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (h : IsSteadyState sys r xr ur) :
    ∀ k : ℕ, sys.outputTraj xr (fun _ ↦ ur) k = r := by
  intro k
  rw [DiscreteLTISystem.outputTraj_apply, stateTraj_eq_const_of_isSteadyState h k]
  exact h.2.symm

/-- Whenever `X` and `U` are convex, the admissible reference set `admissibleReferenceSet sys X U`
is convex. -/
theorem convex_admissibleReferenceSet {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    (hX : Convex ℝ X) (hU : Convex ℝ U) :
    Convex ℝ (admissibleReferenceSet sys X U) := by
  rintro r₁ hr₁ r₂ hr₂ a b ha hb hab
  rcases hr₁ with ⟨xr₁, ur₁, ⟨hx₁, hy₁⟩, hxr₁, hur₁⟩
  rcases hr₂ with ⟨xr₂, ur₂, ⟨hx₂, hy₂⟩, hxr₂, hur₂⟩
  refine ⟨a • xr₁ + b • xr₂, a • ur₁ + b • ur₂, ⟨?_, ?_⟩,
    hX.interior hxr₁ hxr₂ ha hb hab, hU.interior hur₁ hur₂ ha hb hab⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      a • xr₁ + b • xr₂
          = a • (sys.A *ᵥ xr₁ + sys.B *ᵥ ur₁) + b • (sys.A *ᵥ xr₂ + sys.B *ᵥ ur₂) := by
            rw [← hx₁, ← hx₂]
      _ = (a • (sys.A *ᵥ xr₁) + b • (sys.A *ᵥ xr₂)) +
            (a • (sys.B *ᵥ ur₁) + b • (sys.B *ᵥ ur₂)) := by
          rw [smul_add, smul_add]
          abel
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      a • r₁ + b • r₂
          = a • (sys.C *ᵥ xr₁ + sys.D *ᵥ ur₁) + b • (sys.C *ᵥ xr₂ + sys.D *ᵥ ur₂) := by
            rw [← hy₁, ← hy₂]
      _ = (a • (sys.C *ᵥ xr₁) + b • (sys.C *ᵥ xr₂)) +
            (a • (sys.D *ᵥ ur₁) + b • (sys.D *ᵥ ur₂)) := by
          rw [smul_add, smul_add]
          abel

/-- Affine shift characterization of `IsSteadyState`: given a reference steady-state triple
`(r₂, xr₂, ur₂)`, the difference `(xr₁ - xr₂, ur₁ - ur₂)` is a steady state for `r₁ - r₂` if and
only if `(xr₁, ur₁)` is a steady state for `r₁`. -/
theorem isSteadyState_sub_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r₁ r₂ : m → ℝ} {xr₁ xr₂ : n → ℝ} {ur₁ ur₂ : p → ℝ}
    (h₂ : IsSteadyState sys r₂ xr₂ ur₂) :
    IsSteadyState sys (r₁ - r₂) (xr₁ - xr₂) (ur₁ - ur₂) ↔ IsSteadyState sys r₁ xr₁ ur₁ := by
  rw [isSteadyState_iff, isSteadyState_iff]
  rcases h₂ with ⟨hx₂, hr₂⟩
  have h1 : sys.A *ᵥ (xr₁ - xr₂) + sys.B *ᵥ (ur₁ - ur₂) =
      (sys.A *ᵥ xr₁ + sys.B *ᵥ ur₁) - xr₂ := by
    calc
      sys.A *ᵥ (xr₁ - xr₂) + sys.B *ᵥ (ur₁ - ur₂)
          = (sys.A *ᵥ xr₁ + sys.B *ᵥ ur₁) - (sys.A *ᵥ xr₂ + sys.B *ᵥ ur₂) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
            abel
      _ = (sys.A *ᵥ xr₁ + sys.B *ᵥ ur₁) - xr₂ := by rw [← hx₂]
  have h2 : sys.C *ᵥ (xr₁ - xr₂) + sys.D *ᵥ (ur₁ - ur₂) =
      (sys.C *ᵥ xr₁ + sys.D *ᵥ ur₁) - r₂ := by
    calc
      sys.C *ᵥ (xr₁ - xr₂) + sys.D *ᵥ (ur₁ - ur₂)
          = (sys.C *ᵥ xr₁ + sys.D *ᵥ ur₁) - (sys.C *ᵥ xr₂ + sys.D *ᵥ ur₂) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
            abel
      _ = (sys.C *ᵥ xr₁ + sys.D *ᵥ ur₁) - r₂ := by rw [← hr₂]
  rw [h1, h2, sub_left_inj, sub_left_inj]

/-- Same-reference difference characterization: given `IsSteadyState sys r xr₂ ur₂`, another pair
`(xr₁, ur₁)` is a steady state for the same reference `r` if and only if
`IsSteadyState sys 0 (xr₁ - xr₂) (ur₁ - ur₂)`. -/
theorem isSteadyState_zero_sub_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr₁ xr₂ : n → ℝ} {ur₁ ur₂ : p → ℝ}
    (h₂ : IsSteadyState sys r xr₂ ur₂) :
    IsSteadyState sys 0 (xr₁ - xr₂) (ur₁ - ur₂) ↔ IsSteadyState sys r xr₁ ur₁ := by
  simpa only [sub_self] using isSteadyState_sub_iff (r₁ := r) h₂

/-- Coordinatewise characterization of `IsAdmissibleReference` for finite state and input boxes.
-/
theorem isAdmissibleReference_stateBox_inputBox_iff {n p m : Type*}
    [Fintype n] [Fintype p] (sys : DiscreteLTISystem n p m)
    (xMin xMax : n → ℝ) (uMin uMax : p → ℝ) (r : m → ℝ) :
    IsAdmissibleReference sys (stateBox xMin xMax) (inputBox uMin uMax) r ↔
      ∃ xr ur, IsSteadyState sys r xr ur ∧
        (∀ i, xMin i < xr i ∧ xr i < xMax i) ∧
        (∀ j, uMin j < ur j ∧ ur j < uMax j) := by
  simp_rw [isAdmissibleReference_iff, mem_interior_stateBox_iff, mem_interior_inputBox_iff]

/-- Concrete controllable 2-state, 2-input, 1-output discrete-time LTI witness demonstrating that
multiple distinct interior steady-state pairs `(xr₁, ur₁) ≠ (xr₂, ur₂)` can share the same
admissible reference `r`. -/
theorem exists_distinct_steadyStates_witness :
    ∃ (sys : DiscreteLTISystem (Fin 2) (Fin 2) (Fin 1))
      (X : Set (Fin 2 → ℝ)) (U : Set (Fin 2 → ℝ))
      (r : Fin 1 → ℝ) (xr₁ xr₂ : Fin 2 → ℝ) (ur₁ ur₂ : Fin 2 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      IsSteadyState sys r xr₁ ur₁ ∧
      IsSteadyState sys r xr₂ ur₂ ∧
      xr₁ ∈ interior X ∧ ur₁ ∈ interior U ∧
      xr₂ ∈ interior X ∧ ur₂ ∈ interior U ∧
      (xr₁, ur₁) ≠ (xr₂, ur₂) := by
  let sys : DiscreteLTISystem (Fin 2) (Fin 2) (Fin 1) :=
    { A := !![1, 1; 0, 1]
      B := !![0, 1 / 2; 1, 1 / 2]
      C := !![1, 0]
      D := 0 }
  let X : Set (Fin 2 → ℝ) := stateBox ![-10, -10] ![10, 10]
  let U : Set (Fin 2 → ℝ) := inputBox ![-5, -5] ![5, 5]
  let r : Fin 1 → ℝ := ![97 / 20]
  let xr₁ : Fin 2 → ℝ := ![97 / 20, 0]
  let ur₁ : Fin 2 → ℝ := ![0, 0]
  let xr₂ : Fin 2 → ℝ := ![97 / 20, 1]
  let ur₂ : Fin 2 → ℝ := ![1, -2]
  refine ⟨sys, X, U, r, xr₁, xr₂, ur₁, ur₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hB : sys.B *ᵥ ![x 1 - x 0, 2 * x 0] = x := by
      ext i
      fin_cases i <;> simp [sys] <;> ring
    rw [← hB]
    exact Matrix.mulVec_mem_reachableSubmodule sys.A sys.B ![x 1 - x 0, 2 * x 0]
  · refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr₁, ur₁]
  · refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [sys, xr₂, ur₂]
    · ext i
      fin_cases i
      simp [sys, r, xr₂]
  · rw [mem_interior_stateBox_iff]
    intro i
    fin_cases i <;> norm_num [xr₁]
  · rw [mem_interior_inputBox_iff]
    intro i
    fin_cases i <;> norm_num [ur₁]
  · rw [mem_interior_stateBox_iff]
    intro i
    fin_cases i <;> norm_num [xr₂]
  · rw [mem_interior_inputBox_iff]
    intro i
    fin_cases i <;> norm_num [ur₂]
  · intro h
    have h1 : xr₁ 1 = xr₂ 1 := congrFun (congrArg Prod.fst h) 1
    norm_num [xr₁, xr₂] at h1

/-- Concrete 2-state, 2-input, 1-output continuous-time LTI witness with invertible `Ac`
instantiating `ContinuousLTISystem`, `zohDiscretize`, and `zohDiscretize_B_eq_inv_mul`. -/
theorem exists_continuousLTISystem_zoh_witness :
    ∃ (sys : ContinuousLTISystem (Fin 2) (Fin 2) (Fin 1)),
      IsUnit sys.Ac ∧
      (zohDiscretize sys 1).B =
        (sys.Ac)⁻¹ * (Dynamics.zohStateMat sys.Ac 1 - 1) * sys.Bc := by
  let sys : ContinuousLTISystem (Fin 2) (Fin 2) (Fin 1) :=
    { Ac := !![-1, 0; 0, -2]
      Bc := !![1, 0; 0, 1]
      Cc := !![1, 1]
      Dc := 0 }
  have hA : IsUnit sys.Ac := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [sys]
  exact ⟨sys, hA, zohDiscretize_B_eq_inv_mul sys 1 hA⟩

end SteadyStatesAndReferences

end Papers.arxiv_2507_00863

end
