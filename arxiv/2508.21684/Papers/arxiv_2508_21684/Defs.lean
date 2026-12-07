module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Dual EnKF Robust Control and Lyapunov Redesign

Core definitions, dynamical systems, optimal and robust controllers, simulator Hamiltonians,
and Algorithm 2 formulas for:
Anant A. Joshi, Saviz Mowlavi, and Mouhacine Benosman, *A Dual Ensemble Kalman Filter Approach to
Robust Control of Nonlinear Systems: An Application to Partial Differential Equations*,
`arXiv:2508.21684`.

## Main declarations

- `euclidNorm`: Euclidean norm on finite coordinate vectors `n → ℝ` via `EuclideanSpace ℝ n`.
- `ControlAffineSystem`, `LTISystem`, `IsControlAffineTrajectory`,
  `IsSlidingControlAffineTrajectory`, `IsUndisturbedTrajectory`: control-affine and LTI
  dynamical systems with bounded unknown disturbances.
- `lqrRunningCost`, `lqrFiniteHorizonCost`, `IsLQROptimalControlSetup`,
  `IsDifferentialRiccatiSolution`: linear-quadratic optimal control objective and Riccati setup.
- `IsLinearRobustAssumptions`, `linearQuadraticLyapunov`, `linearRobustTerm`,
  `linearRegularizedRobustTerm`, `linearRobustControl`: linear Lyapunov-redesign robust
  controller built on `Matrix.pinv`.
- `linearSimulator`, `linearSimHamiltonian`, `algRobustControlKnownB`, `IsAlgRobustSimMinimizer`:
  disturbance-free linear simulator, control Hamiltonian, and Algorithm 1 branches.
- `nonlinearRunningCost`, `nonlinearFiniteHorizonCost`, `nonlinearOptimalControl`,
  `IsHJBValueFunction`, `IsNonlinearRobustAssumptions`, `nonlinearRobustTerm`,
  `nonlinearRobustControl`, `nonlinearSimulator`, `nonlinearSimHamiltonian`,
  `nonlinearAlgRobustControlKnownB`, `IsNonlinearAlgRobustSimMinimizer`: nonlinear control-affine
  HJB and Lyapunov-redesign objects.
- `algHamiltonianMinimizer`, `algHamiltonianMinimizerLiteral`: Algorithm 2 simulator-based
  Hamiltonian minimization formulas.
- `DiscretizedPDEModel`, `DiscretizedPDEModel.toMatchedControlAffine`, `IsDMDcProjection`:
  spatially discretized PDE control-affine model and DMDc orthogonal row-projection predicate.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.21684v1`):
- Eq. (1) (`main.tex:117`), Eq. (2) (`main.tex:173`): `ControlAffineSystem`,
  `LTISystem`, `IsControlAffineTrajectory`, `IsSlidingControlAffineTrajectory`,
  `IsUndisturbedTrajectory`.
- Eq. (3) (`main.tex:183-191`) and Assumption 1 (`main.tex:193-200`): `lqrRunningCost`,
  `lqrFiniteHorizonCost`, `IsLQROptimalControlSetup`, `IsDifferentialRiccatiSolution`.
- Assumption 2 (`main.tex:218-224`) and `main.tex:242-279`: `IsLinearRobustAssumptions`,
  `linearQuadraticLyapunov`, `linearRobustTerm`, `linearRegularizedRobustTerm`,
  `linearRobustControl`.
- Assumption 3 (`main.tex:283-290`), Algorithm 1 (`main.tex:329-343`): `linearSimulator`,
  `linearSimHamiltonian`, `algRobustControlKnownB`, `IsAlgRobustSimMinimizer`.
- Eq. (5) (`main.tex:384-390`), Eq. (6) (`main.tex:463`): `nonlinearRunningCost`,
  `nonlinearFiniteHorizonCost`, `nonlinearOptimalControl`, `IsHJBValueFunction`,
  `IsNonlinearRobustAssumptions`, `nonlinearRobustTerm`, `nonlinearRobustControl`,
  `nonlinearSimulator`, `nonlinearSimHamiltonian`, `nonlinearAlgRobustControlKnownB`,
  `IsNonlinearAlgRobustSimMinimizer`.
- Algorithm 2 (`main.tex:768-781`): `algHamiltonianMinimizer`, `algHamiltonianMinimizerLiteral`.
- Eq. (8) (`main.tex:481`), Eq. (9) (`main.tex:561`): `DiscretizedPDEModel`,
  `DiscretizedPDEModel.toMatchedControlAffine`, `IsDMDcProjection`.

## Formalization notes

See `Papers/arxiv_2508_21684/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2508_21684/Counterexamples.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

/-! ### 1. Euclidean Norm -/

section EuclidNorm

variable {n : Type*}

/-- Euclidean norm on finite-dimensional coordinate vectors `n → ℝ`, defined via the canonical
isometry `WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n`. -/
noncomputable def euclidNorm [Fintype n] (x : n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

/-- Definitional formula for `euclidNorm`. -/
theorem euclidNorm_def [Fintype n] (x : n → ℝ) : euclidNorm x = ‖WithLp.toLp 2 x‖ := by rfl

/-- Evaluation of `euclidNorm`. -/
@[simp] lemma euclidNorm_apply [Fintype n] (x : n → ℝ) : euclidNorm x = ‖WithLp.toLp 2 x‖ := by rfl

end EuclidNorm

/-! ### 2. Control-Affine Dynamical Systems -/

section Systems

variable {n m : Type*}

/-- A nonlinear control-affine dynamical system `x' = a(x) + b(x) u + d(t, x)` on `n → ℝ` with
control space `m → ℝ`. -/
@[ext] structure ControlAffineSystem (n m : Type*) where
  /-- Autonomous drift vector field `a : (n → ℝ) → (n → ℝ)`. -/
  a : (n → ℝ) → (n → ℝ)
  /-- State-dependent input matrix `b : (n → ℝ) → Matrix n m ℝ`. -/
  b : (n → ℝ) → Matrix n m ℝ
  /-- Time- and state-dependent unknown disturbance `d : ℝ → (n → ℝ) → (n → ℝ)`. -/
  d : ℝ → (n → ℝ) → (n → ℝ)

/-- A linear time-invariant (LTI) dynamical system `x' = A x + B u + d(t, x)` on `n → ℝ` with
control space `m → ℝ`. -/
@[ext] structure LTISystem (n m : Type*) where
  /-- State transition matrix `A : Matrix n n ℝ`. -/
  A : Matrix n n ℝ
  /-- Input matrix `B : Matrix n m ℝ`. -/
  B : Matrix n m ℝ
  /-- Time- and state-dependent unknown disturbance `d : ℝ → (n → ℝ) → (n → ℝ)`. -/
  d : ℝ → (n → ℝ) → (n → ℝ)

/-- Views an `LTISystem` as a `ControlAffineSystem` with `a(x) = A *ᵥ x` and `b(x) = B`. -/
def LTISystem.toControlAffine [Fintype n] (sys : LTISystem n m) : ControlAffineSystem n m where
  a x := sys.A *ᵥ x
  b _ := sys.B
  d := sys.d

/-- Definitional unfolding of `LTISystem.toControlAffine`. -/
theorem LTISystem.toControlAffine_def [Fintype n] (sys : LTISystem n m) :
    sys.toControlAffine = { a := fun x ↦ sys.A *ᵥ x, b := fun _ ↦ sys.B, d := sys.d } := by rfl

/-- Evaluation of `LTISystem.toControlAffine.a`. -/
@[simp] lemma LTISystem.toControlAffine_a [Fintype n] (sys : LTISystem n m) (x : n → ℝ) :
    sys.toControlAffine.a x = sys.A *ᵥ x := by rfl

/-- Evaluation of `LTISystem.toControlAffine.b`. -/
@[simp] lemma LTISystem.toControlAffine_b [Fintype n] (sys : LTISystem n m) (x : n → ℝ) :
    sys.toControlAffine.b x = sys.B := by rfl

/-- Evaluation of `LTISystem.toControlAffine.d`. -/
@[simp] lemma LTISystem.toControlAffine_d [Fintype n] (sys : LTISystem n m) :
    sys.toControlAffine.d = sys.d := by rfl

/-- Predicate stating that `x : ℝ → (n → ℝ)` solves the closed-loop control-affine ODE
`x'(t) = a(x(t)) + b(x(t)) u(t, x(t)) + d(t, x(t))` classically for all `t ≥ 0`. -/
def IsControlAffineTrajectory [Fintype m] (sys : ControlAffineSystem n m)
    (u : ℝ → (n → ℝ) → (m → ℝ)) (x : ℝ → (n → ℝ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u t (x t) + sys.d t (x t)) t

/-- Definitional formula for `IsControlAffineTrajectory`. -/
theorem isControlAffineTrajectory_def [Fintype m] (sys : ControlAffineSystem n m)
    (u : ℝ → (n → ℝ) → (m → ℝ)) (x : ℝ → (n → ℝ)) :
    IsControlAffineTrajectory sys u x =
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u t (x t) + sys.d t (x t)) t) := by rfl

/-- Characterization of `IsControlAffineTrajectory`. -/
lemma isControlAffineTrajectory_iff [Fintype m]
    {sys : ControlAffineSystem n m} {u : ℝ → (n → ℝ) → (m → ℝ)} {x : ℝ → (n → ℝ)} :
    IsControlAffineTrajectory sys u x ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u t (x t) + sys.d t (x t)) t := by exact Iff.rfl

/-- Sliding-mode trajectory predicate for discontinuous controllers at the origin: `x` is
continuous on `[0, ∞)` and satisfies the classical control-affine ODE at every time `t ≥ 0`
where `x(t) ≠ 0`. Every classical `IsControlAffineTrajectory` satisfies this predicate, and it
additionally accommodates finite-time arrival at the sliding manifold `x = 0`. -/
def IsSlidingControlAffineTrajectory [Fintype m] (sys : ControlAffineSystem n m)
    (u : ℝ → (n → ℝ) → (m → ℝ)) (x : ℝ → (n → ℝ)) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → x t ≠ 0 →
      HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u t (x t) + sys.d t (x t)) t

/-- Definitional formula for `IsSlidingControlAffineTrajectory`. -/
theorem isSlidingControlAffineTrajectory_def [Fintype m] (sys : ControlAffineSystem n m)
    (u : ℝ → (n → ℝ) → (m → ℝ)) (x : ℝ → (n → ℝ)) :
    IsSlidingControlAffineTrajectory sys u x =
      (ContinuousOn x (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → x t ≠ 0 →
          HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u t (x t) + sys.d t (x t)) t) := by rfl

/-- Characterization of `IsSlidingControlAffineTrajectory`. -/
lemma isSlidingControlAffineTrajectory_iff [Fintype m]
    {sys : ControlAffineSystem n m} {u : ℝ → (n → ℝ) → (m → ℝ)} {x : ℝ → (n → ℝ)} :
    IsSlidingControlAffineTrajectory sys u x ↔
      ContinuousOn x (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → x t ≠ 0 →
          HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u t (x t) + sys.d t (x t)) t := by
            exact Iff.rfl

/-- Predicate stating that `x : ℝ → (n → ℝ)` solves the disturbance-free closed-loop ODE
`x'(t) = a(x(t)) + b(x(t)) u(x(t))` for all `t ≥ 0`. -/
def IsUndisturbedTrajectory [Fintype m] (sys : ControlAffineSystem n m)
    (u : (n → ℝ) → (m → ℝ)) (x : ℝ → (n → ℝ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u (x t)) t

/-- Definitional formula for `IsUndisturbedTrajectory`. -/
theorem isUndisturbedTrajectory_def [Fintype m] (sys : ControlAffineSystem n m)
    (u : (n → ℝ) → (m → ℝ)) (x : ℝ → (n → ℝ)) :
    IsUndisturbedTrajectory sys u x =
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u (x t)) t) := by rfl

/-- Characterization of `IsUndisturbedTrajectory`. -/
lemma isUndisturbedTrajectory_iff [Fintype m]
    {sys : ControlAffineSystem n m} {u : (n → ℝ) → (m → ℝ)} {x : ℝ → (n → ℝ)} :
    IsUndisturbedTrajectory sys u x ↔
      ∀ t : ℝ, 0 ≤ t → HasDerivAt x (sys.a (x t) + sys.b (x t) *ᵥ u (x t)) t := by exact Iff.rfl

end Systems

/-! ### 3. Linear-Quadratic Optimal Control and Linear Lyapunov Redesign -/

section LinearControl

variable {n m n₁ : Type*}

/-- Instantaneous LQR running cost `‖C *ᵥ x‖² + u ⬝ᵥ (R *ᵥ u)`. -/
noncomputable def lqrRunningCost [Fintype n] [Fintype m] [Fintype n₁]
    (C : Matrix n₁ n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  euclidNorm (C *ᵥ x) ^ 2 + u ⬝ᵥ (R *ᵥ u)

/-- Definitional formula for `lqrRunningCost`. -/
theorem lqrRunningCost_def [Fintype n] [Fintype m] [Fintype n₁]
    (C : Matrix n₁ n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    lqrRunningCost C R x u = euclidNorm (C *ᵥ x) ^ 2 + u ⬝ᵥ (R *ᵥ u) := by rfl

/-- Evaluation of `lqrRunningCost`. -/
@[simp] lemma lqrRunningCost_apply [Fintype n] [Fintype m] [Fintype n₁]
    (C : Matrix n₁ n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    lqrRunningCost C R x u = euclidNorm (C *ᵥ x) ^ 2 + u ⬝ᵥ (R *ᵥ u) := by rfl

/-- Finite-horizon LQR objective
`x(T) ⬝ᵥ (G *ᵥ x(T)) + (1/2) ∫₀ᵀ lqrRunningCost C R (x t) (u t)`. -/
noncomputable def lqrFiniteHorizonCost [Fintype n] [Fintype m] [Fintype n₁]
    (C : Matrix n₁ n ℝ) (R : Matrix m m ℝ) (G : Matrix n n ℝ) (T : ℝ)
    (x : ℝ → (n → ℝ)) (u : ℝ → (m → ℝ)) : ℝ :=
  x T ⬝ᵥ (G *ᵥ x T) + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, lqrRunningCost C R (x t) (u t)

/-- Definitional formula for `lqrFiniteHorizonCost`. -/
theorem lqrFiniteHorizonCost_def [Fintype n] [Fintype m] [Fintype n₁]
    (C : Matrix n₁ n ℝ) (R : Matrix m m ℝ) (G : Matrix n n ℝ) (T : ℝ)
    (x : ℝ → (n → ℝ)) (u : ℝ → (m → ℝ)) :
    lqrFiniteHorizonCost C R G T x u =
      x T ⬝ᵥ (G *ᵥ x T) + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, lqrRunningCost C R (x t) (u t) := by rfl

/-- Standard LQR structural assumptions (Assumption 1): `(A, B)` controllable, `(A, C)`
observable, and `R, G` positive definite. -/
structure IsLQROptimalControlSetup [Fintype n] [Fintype m] [Fintype n₁] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix n₁ n ℝ)
    (R : Matrix m m ℝ) (G : Matrix n n ℝ) : Prop where
  /-- The pair `(A, B)` is controllable. -/
  controllable : A.IsControllable B
  /-- The pair `(A, C)` is observable. -/
  observable : A.IsObservable C
  /-- Control penalty weight matrix `R` is positive definite. -/
  posDef_R : R.PosDef
  /-- Terminal state weight matrix `G` is positive definite. -/
  posDef_G : G.PosDef

/-- Differential Riccati equation (DRE) `-P'(t) = Aᵀ P(t) + P(t) A - P(t) B R⁻¹ Bᵀ P(t) + Q` on
`[0, T]` with terminal condition `P(T) = G`. -/
def IsDifferentialRiccatiSolution [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (G : Matrix n n ℝ) (T : ℝ) (P : ℝ → Matrix n n ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, (P t).IsSymm ∧ HasDerivAt P (-Matrix.careResidual A B R⁻¹ Q (P t)) t) ∧
    P T = G

/-- Definitional formula for `IsDifferentialRiccatiSolution`. -/
theorem isDifferentialRiccatiSolution_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (G : Matrix n n ℝ) (T : ℝ) (P : ℝ → Matrix n n ℝ) :
    IsDifferentialRiccatiSolution A B Q R G T P =
      ((∀ t ∈ Set.Icc (0 : ℝ) T,
          (P t).IsSymm ∧ HasDerivAt P (-Matrix.careResidual A B R⁻¹ Q (P t)) t) ∧
        P T = G) := by rfl

/-- Characterization of `IsDifferentialRiccatiSolution`. -/
lemma isDifferentialRiccatiSolution_iff [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {G : Matrix n n ℝ} {T : ℝ} {P : ℝ → Matrix n n ℝ} :
    IsDifferentialRiccatiSolution A B Q R G T P ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        (P t).IsSymm ∧ HasDerivAt P (-Matrix.careResidual A B R⁻¹ Q (P t)) t) ∧
      P T = G := by exact Iff.rfl

/-- Assumption 2: `B` has full row rank `n`, and `0 ≤ ‖d(t, x)‖ < λ(t, x)`
for all `(t, x) ∈ [0, ∞) × ℝⁿ`. -/
structure IsLinearRobustAssumptions [Fintype n] [Fintype m]
    (sys : LTISystem n m) (lam : ℝ → (n → ℝ) → ℝ) : Prop where
  /-- Input matrix `B` has full row rank equal to the state dimension. -/
  rank_B : sys.B.rank = Fintype.card n
  /-- Disturbance norm is strictly dominated by the known bound `λ(t, x)`. -/
  disturbance_bound :
    ∀ t : ℝ, 0 ≤ t → ∀ x : n → ℝ, 0 ≤ euclidNorm (sys.d t x) ∧ euclidNorm (sys.d t x) < lam t x

/-- Quadratic Lyapunov function `V(x) = (1/2) x ⬝ᵥ (P *ᵥ x)`. -/
noncomputable def linearQuadraticLyapunov [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x))

/-- Definitional formula for `linearQuadraticLyapunov`. -/
theorem linearQuadraticLyapunov_def [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    linearQuadraticLyapunov P x = (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) := by rfl

/-- Evaluation of `linearQuadraticLyapunov`. -/
@[simp] lemma linearQuadraticLyapunov_apply [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    linearQuadraticLyapunov P x = (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) := by rfl

/-- Discontinuous Lyapunov-redesign robustifying control term
`u_d(t, x) = -(λ(t, x) / ‖P *ᵥ x‖) • (B.pinv *ᵥ (P *ᵥ x))` (with `0` when `P *ᵥ x = 0`). -/
noncomputable def linearRobustTerm [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P : Matrix n n ℝ) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) : m → ℝ :=
  if P *ᵥ x = 0 then 0
  else -(lam t x / euclidNorm (P *ᵥ x)) • (B.pinv *ᵥ (P *ᵥ x))

/-- Definitional formula for `linearRobustTerm`. -/
theorem linearRobustTerm_def [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P : Matrix n n ℝ) (lam : ℝ → (n → ℝ) → ℝ) (t : ℝ) (x : n → ℝ) :
    linearRobustTerm B P lam t x =
      if P *ᵥ x = 0 then 0
      else -(lam t x / euclidNorm (P *ᵥ x)) • (B.pinv *ᵥ (P *ᵥ x)) := by rfl

/-- Regularized Lyapunov-redesign term
`u_d^{(r)}(t, x) = -(λ(t, x) / max ‖P *ᵥ x‖ r) • (B.pinv *ᵥ (P *ᵥ x))`
from Remark 2 and Algorithm 1. -/
noncomputable def linearRegularizedRobustTerm [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P : Matrix n n ℝ) (lam : ℝ → (n → ℝ) → ℝ)
    (r : ℝ) (t : ℝ) (x : n → ℝ) : m → ℝ :=
  -(lam t x / max (euclidNorm (P *ᵥ x)) r) • (B.pinv *ᵥ (P *ᵥ x))

/-- Definitional formula for `linearRegularizedRobustTerm`. -/
theorem linearRegularizedRobustTerm_def [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P : Matrix n n ℝ) (lam : ℝ → (n → ℝ) → ℝ)
    (r : ℝ) (t : ℝ) (x : n → ℝ) :
    linearRegularizedRobustTerm B P lam r t x =
      -(lam t x / max (euclidNorm (P *ᵥ x)) r) • (B.pinv *ᵥ (P *ᵥ x)) := by rfl

/-- Composite linear robust controller `u(t, x) = -K *ᵥ x + u_d(t, x)` with `K = R⁻¹ Bᵀ P`. -/
noncomputable def linearRobustControl [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) : m → ℝ :=
  -(Matrix.careGain B R P *ᵥ x) + linearRobustTerm B P lam t x

/-- Definitional formula for `linearRobustControl`. -/
theorem linearRobustControl_def [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) :
    linearRobustControl B R P lam t x =
      -(Matrix.careGain B R P *ᵥ x) + linearRobustTerm B P lam t x := by rfl

end LinearControl

/-! ### 4. Simulator-Based Linear Implementation and Algorithm 1 -/

section LinearSimulator

variable {n m : Type*}

/-- Disturbance-free LTI simulator `S(x, u) = A *ᵥ x + B *ᵥ u`. -/
def linearSimulator [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Definitional formula for `linearSimulator`. -/
theorem linearSimulator_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    linearSimulator A B x u = A *ᵥ x + B *ᵥ u := by rfl

/-- Evaluation of `linearSimulator`. -/
@[simp] lemma linearSimulator_apply [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    linearSimulator A B x u = A *ᵥ x + B *ᵥ u := by rfl

/-- Linear simulator control Hamiltonian
`H(x, u) = (P_N *ᵥ x) ⬝ᵥ S(x, u) + (1/2) (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u))`. -/
noncomputable def linearSimHamiltonian [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P_N : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  (P_N *ᵥ x) ⬝ᵥ linearSimulator A B x u + (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u))

/-- Definitional formula for `linearSimHamiltonian`. -/
theorem linearSimHamiltonian_def [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P_N : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    linearSimHamiltonian A B Q R P_N x u =
      (P_N *ᵥ x) ⬝ᵥ linearSimulator A B x u +
        (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) := by rfl

/-- Evaluation of `linearSimHamiltonian`. -/
@[simp] lemma linearSimHamiltonian_apply [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P_N : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    linearSimHamiltonian A B Q R P_N x u =
      (P_N *ᵥ x) ⬝ᵥ linearSimulator A B x u +
        (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) := by rfl

/-- Known-`B` branch of Algorithm 1:
`u_d^{(N)} = -λ * r₁⁻¹ • (B.pinv *ᵥ (P_N *ᵥ x))` with `r₁ = max ‖P_N *ᵥ x‖ r`. -/
noncomputable def algRobustControlKnownB [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P_N : Matrix n n ℝ) (r lam : ℝ) (x : n → ℝ) : m → ℝ :=
  -lam • ((max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (B.pinv *ᵥ (P_N *ᵥ x)))

/-- Definitional formula for `algRobustControlKnownB`. -/
theorem algRobustControlKnownB_def [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P_N : Matrix n n ℝ) (r lam : ℝ) (x : n → ℝ) :
    algRobustControlKnownB B P_N r lam x =
      -lam • ((max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (B.pinv *ᵥ (P_N *ᵥ x))) := by rfl

/-- Simulator-based least-norm optimization condition for the unknown-`B` branch of Algorithm 1
(Algorithm 1, `main.tex:337`): `v` achieves the global minimum of
`w ↦ euclidNorm (S(0, w) - r₁⁻¹ • (P_N *ᵥ x))` and has minimal norm among minimizers. -/
def IsAlgRobustSimMinimizer [Fintype n] [Fintype m]
    (S : (n → ℝ) → (m → ℝ) → (n → ℝ)) (P_N : Matrix n n ℝ) (r : ℝ) (x : n → ℝ)
    (v : m → ℝ) : Prop :=
  let target := (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)
  (∀ w : m → ℝ, euclidNorm (S 0 v - target) ≤ euclidNorm (S 0 w - target)) ∧
    (∀ w : m → ℝ, euclidNorm (S 0 w - target) = euclidNorm (S 0 v - target) →
      euclidNorm v ≤ euclidNorm w)

/-- Definitional formula for `IsAlgRobustSimMinimizer`. -/
theorem isAlgRobustSimMinimizer_def [Fintype n] [Fintype m]
    (S : (n → ℝ) → (m → ℝ) → (n → ℝ)) (P_N : Matrix n n ℝ) (r : ℝ) (x : n → ℝ)
    (v : m → ℝ) :
    IsAlgRobustSimMinimizer S P_N r x v =
      (let target := (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)
      (∀ w : m → ℝ, euclidNorm (S 0 v - target) ≤ euclidNorm (S 0 w - target)) ∧
        (∀ w : m → ℝ, euclidNorm (S 0 w - target) = euclidNorm (S 0 v - target) →
          euclidNorm v ≤ euclidNorm w)) := by rfl

end LinearSimulator

/-! ### 5. Nonlinear Control-Affine Optimal and Robust Control -/

section NonlinearControl

variable {n m : Type*}

/-- Nonlinear optimal control running cost `c(x) + u ⬝ᵥ (R *ᵥ u)`. -/
def nonlinearRunningCost [Fintype m] (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : ℝ :=
  c x + u ⬝ᵥ (R *ᵥ u)

/-- Definitional formula for `nonlinearRunningCost`. -/
theorem nonlinearRunningCost_def [Fintype m] (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    nonlinearRunningCost c R x u = c x + u ⬝ᵥ (R *ᵥ u) := by rfl

/-- Evaluation of `nonlinearRunningCost`. -/
@[simp] lemma nonlinearRunningCost_apply [Fintype m] (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    nonlinearRunningCost c R x u = c x + u ⬝ᵥ (R *ᵥ u) := by rfl

/-- Finite-horizon nonlinear cost-to-go objective from initial time `s` to `T`:
`G(x(T)) + (1/2) ∫_s^T (c(x(t)) + u(t) ⬝ᵥ (R *ᵥ u(t))) dt`. -/
noncomputable def nonlinearFiniteHorizonCost [Fintype m]
    (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (G : (n → ℝ) → ℝ) (s T : ℝ)
    (x : ℝ → (n → ℝ)) (u : ℝ → (m → ℝ)) : ℝ :=
  G (x T) + (1 / 2 : ℝ) * ∫ t in s..T, nonlinearRunningCost c R (x t) (u t)

/-- Definitional formula for `nonlinearFiniteHorizonCost`. -/
theorem nonlinearFiniteHorizonCost_def [Fintype m]
    (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (G : (n → ℝ) → ℝ) (s T : ℝ)
    (x : ℝ → (n → ℝ)) (u : ℝ → (m → ℝ)) :
    nonlinearFiniteHorizonCost c R G s T x u =
      G (x T) + (1 / 2 : ℝ) * ∫ t in s..T, nonlinearRunningCost c R (x t) (u t) := by rfl

/-- HJB optimal feedback law `ū(t, x) = -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ ∇_x φ(t, x)))`. -/
noncomputable def nonlinearOptimalControl [Fintype n] [Fintype m] [DecidableEq m]
    (b : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradPhi : ℝ → (n → ℝ) → (n → ℝ)) (t : ℝ) (x : n → ℝ) : m → ℝ :=
  -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi t x))

/-- Definitional formula for `nonlinearOptimalControl`. -/
theorem nonlinearOptimalControl_def [Fintype n] [Fintype m] [DecidableEq m]
    (b : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradPhi : ℝ → (n → ℝ) → (n → ℝ)) (t : ℝ) (x : n → ℝ) :
    nonlinearOptimalControl b R gradPhi t x = -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi t x)) := by rfl

/-- Classical solution predicate for the nonlinear control-affine Hamilton–Jacobi–Bellman PDE
on `[s, T]` (Eq. (5), `main.tex:391-396`): along any differentiable trajectory `x`,
`d/dt φ(t, x(t)) = dφ_dt t (x t) + gradPhi t (x t) ⬝ᵥ x'(t)`, `φ` satisfies the HJB PDE with
optimal control `nonlinearOptimalControl b R gradPhi`, and `φ(T, z) = G(z)`. -/
structure IsHJBValueFunction [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (G : (n → ℝ) → ℝ) (s T : ℝ)
    (φ : ℝ → (n → ℝ) → ℝ) (dφ_dt : ℝ → (n → ℝ) → ℝ)
    (gradPhi : ℝ → (n → ℝ) → (n → ℝ)) : Prop where
  /-- Chain rule for `t ↦ φ(t, x(t))` along differentiable state trajectories on `[s, T]`. -/
  hasDerivAt_comp :
    ∀ {x : ℝ → (n → ℝ)} {dx : n → ℝ} {t : ℝ}, t ∈ Set.Icc s T → HasDerivAt x dx t →
      HasDerivAt (fun τ ↦ φ τ (x τ)) (dφ_dt t (x t) + gradPhi t (x t) ⬝ᵥ dx) t
  /-- Hamilton–Jacobi–Bellman PDE at every `(t, z) ∈ [s, T] × ℝⁿ`. -/
  hjb_pde :
    ∀ t ∈ Set.Icc s T, ∀ z : n → ℝ,
      let ustar := nonlinearOptimalControl b R gradPhi t z
      dφ_dt t z + gradPhi t z ⬝ᵥ (a z + b z *ᵥ ustar) +
        (1 / 2 : ℝ) * nonlinearRunningCost c R z ustar = 0
  /-- Terminal boundary condition `φ(T, z) = G(z)`. -/
  terminal : ∀ z : n → ℝ, φ T z = G z

/-- Assumption 4: nominal stabilizing law `ū`, strictly positive definite
differentiable Lyapunov function `V` with gradient `gradV` decreasing strictly along undisturbed
trajectories, full row rank `n` of `b(x)` everywhere, and `0 ≤ ‖d(t, x)‖ < λ(t, x)`. -/
structure IsNonlinearRobustAssumptions [Fintype n] [Fintype m]
    (sys : ControlAffineSystem n m) (ubar : (n → ℝ) → (m → ℝ))
    (V : (n → ℝ) → ℝ) (gradV : (n → ℝ) → (n → ℝ)) (lam : ℝ → (n → ℝ) → ℝ) : Prop where
  /-- `V` is differentiable on `EuclideanSpace ℝ n` with Euclidean gradient `gradV`. -/
  hasGradientAt_V :
    ∀ z : n → ℝ,
      HasGradientAt (fun w : EuclideanSpace ℝ n ↦ V w.ofLp)
        (WithLp.toLp 2 (gradV z)) (WithLp.toLp 2 z)
  /-- `V` is strictly positive definite (`V(0) = 0` and `V(x) > 0` for `x ≠ 0`). -/
  posDef_V : V 0 = 0 ∧ ∀ x : n → ℝ, x ≠ 0 → 0 < V x
  /-- `V` decreases strictly along nonzero undisturbed closed-loop trajectories. -/
  strictDecrease_undist :
    ∀ x : n → ℝ, x ≠ 0 → gradV x ⬝ᵥ (sys.a x + sys.b x *ᵥ ubar x) < 0
  /-- Input matrix `b(x)` has full row rank `n` at every state `x`. -/
  rank_b : ∀ x : n → ℝ, (sys.b x).rank = Fintype.card n
  /-- Disturbance norm is strictly dominated by `λ(t, x)` for all `t ≥ 0` and `x`. -/
  disturbance_bound :
    ∀ t : ℝ, 0 ≤ t → ∀ x : n → ℝ, 0 ≤ euclidNorm (sys.d t x) ∧ euclidNorm (sys.d t x) < lam t x

/-- Nonlinear Lyapunov-redesign robustifying control term
`u_d(t, x) = -(λ(t, x) / ‖gradV(x)‖) • ((b x).pinv *ᵥ gradV(x))` (with `0` when
`gradV(x) = 0`). -/
noncomputable def nonlinearRobustTerm [Fintype n] [Fintype m]
    (b : (n → ℝ) → Matrix n m ℝ) (gradV : (n → ℝ) → (n → ℝ)) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) : m → ℝ :=
  if gradV x = 0 then 0
  else -(lam t x / euclidNorm (gradV x)) • ((b x).pinv *ᵥ gradV x)

/-- Definitional formula for `nonlinearRobustTerm`. -/
theorem nonlinearRobustTerm_def [Fintype n] [Fintype m]
    (b : (n → ℝ) → Matrix n m ℝ) (gradV : (n → ℝ) → (n → ℝ)) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) :
    nonlinearRobustTerm b gradV lam t x =
      if gradV x = 0 then 0
      else -(lam t x / euclidNorm (gradV x)) • ((b x).pinv *ᵥ gradV x) := by rfl

/-- Composite nonlinear robust controller `u(t, x) = ū(x) + u_d(t, x)`. -/
noncomputable def nonlinearRobustControl [Fintype n] [Fintype m]
    (b : (n → ℝ) → Matrix n m ℝ) (ubar : (n → ℝ) → (m → ℝ))
    (gradV : (n → ℝ) → (n → ℝ)) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) : m → ℝ :=
  ubar x + nonlinearRobustTerm b gradV lam t x

/-- Definitional formula for `nonlinearRobustControl`. -/
theorem nonlinearRobustControl_def [Fintype n] [Fintype m]
    (b : (n → ℝ) → Matrix n m ℝ) (ubar : (n → ℝ) → (m → ℝ))
    (gradV : (n → ℝ) → (n → ℝ)) (lam : ℝ → (n → ℝ) → ℝ)
    (t : ℝ) (x : n → ℝ) :
    nonlinearRobustControl b ubar gradV lam t x =
      ubar x + nonlinearRobustTerm b gradV lam t x := by rfl

/-- Disturbance-free nonlinear simulator `S(x, u) = a(x) + b(x) *ᵥ u`. -/
def nonlinearSimulator [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  a x + b x *ᵥ u

/-- Definitional formula for `nonlinearSimulator`. -/
theorem nonlinearSimulator_def [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    nonlinearSimulator a b x u = a x + b x *ᵥ u := by rfl

/-- Evaluation of `nonlinearSimulator`. -/
@[simp] lemma nonlinearSimulator_apply [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    nonlinearSimulator a b x u = a x + b x *ᵥ u := by rfl

/-- Nonlinear simulator control Hamiltonian
`H(x, u) = gradPhi_N(x) ⬝ᵥ S(x, u) + (1/2) (c(x) + u ⬝ᵥ (R *ᵥ u))`. -/
noncomputable def nonlinearSimHamiltonian [Fintype n] [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (gradPhi_N : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) (u : m → ℝ) : ℝ :=
  gradPhi_N x ⬝ᵥ nonlinearSimulator a b x u +
    (1 / 2 : ℝ) * nonlinearRunningCost c R x u

/-- Definitional formula for `nonlinearSimHamiltonian`. -/
theorem nonlinearSimHamiltonian_def [Fintype n] [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (gradPhi_N : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) (u : m → ℝ) :
    nonlinearSimHamiltonian a b c R gradPhi_N x u =
      gradPhi_N x ⬝ᵥ nonlinearSimulator a b x u +
        (1 / 2 : ℝ) * nonlinearRunningCost c R x u := by rfl

/-- Evaluation of `nonlinearSimHamiltonian`. -/
@[simp] lemma nonlinearSimHamiltonian_apply [Fintype n] [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (gradPhi_N : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) (u : m → ℝ) :
    nonlinearSimHamiltonian a b c R gradPhi_N x u =
      gradPhi_N x ⬝ᵥ nonlinearSimulator a b x u +
        (1 / 2 : ℝ) * nonlinearRunningCost c R x u := by rfl

/-- Known-`b` branch of the nonlinear Algorithm 1 robust controller (Section III-C, `main.tex:466`):
`u_d^{(N)} = -λ * r₁⁻¹ • ((b x).pinv *ᵥ gradV_N x)` with `r₁ = max ‖gradV_N x‖ r`. -/
noncomputable def nonlinearAlgRobustControlKnownB [Fintype n] [Fintype m]
    (b : (n → ℝ) → Matrix n m ℝ) (gradV_N : (n → ℝ) → (n → ℝ))
    (r lam : ℝ) (x : n → ℝ) : m → ℝ :=
  -lam • ((max (euclidNorm (gradV_N x)) r)⁻¹ • ((b x).pinv *ᵥ gradV_N x))

/-- Definitional formula for `nonlinearAlgRobustControlKnownB`. -/
theorem nonlinearAlgRobustControlKnownB_def [Fintype n] [Fintype m]
    (b : (n → ℝ) → Matrix n m ℝ) (gradV_N : (n → ℝ) → (n → ℝ))
    (r lam : ℝ) (x : n → ℝ) :
    nonlinearAlgRobustControlKnownB b gradV_N r lam x =
      -lam • ((max (euclidNorm (gradV_N x)) r)⁻¹ • ((b x).pinv *ᵥ gradV_N x)) := by rfl

/-- Simulator-based least-norm optimization condition for the nonlinear unknown-`b` branch of
Algorithm 1 (Section III-C, `main.tex:466`), using `S(x, w) - S(x, 0) = b(x) w`. -/
def IsNonlinearAlgRobustSimMinimizer [Fintype n] [Fintype m]
    (S : (n → ℝ) → (m → ℝ) → (n → ℝ)) (gradV_N : (n → ℝ) → (n → ℝ))
    (r : ℝ) (x : n → ℝ) (v : m → ℝ) : Prop :=
  let target := (max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x
  (∀ w : m → ℝ,
    euclidNorm ((S x v - S x 0) - target) ≤ euclidNorm ((S x w - S x 0) - target)) ∧
  (∀ w : m → ℝ,
    euclidNorm ((S x w - S x 0) - target) = euclidNorm ((S x v - S x 0) - target) →
      euclidNorm v ≤ euclidNorm w)

/-- Definitional formula for `IsNonlinearAlgRobustSimMinimizer`. -/
theorem isNonlinearAlgRobustSimMinimizer_def [Fintype n] [Fintype m]
    (S : (n → ℝ) → (m → ℝ) → (n → ℝ)) (gradV_N : (n → ℝ) → (n → ℝ))
    (r : ℝ) (x : n → ℝ) (v : m → ℝ) :
    IsNonlinearAlgRobustSimMinimizer S gradV_N r x v =
      (let target := (max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x
      (∀ w : m → ℝ,
        euclidNorm ((S x v - S x 0) - target) ≤ euclidNorm ((S x w - S x 0) - target)) ∧
      (∀ w : m → ℝ,
        euclidNorm ((S x w - S x 0) - target) = euclidNorm ((S x v - S x 0) - target) →
          euclidNorm v ≤ euclidNorm w)) := by rfl

end NonlinearControl

/-! ### 6. Algorithm 2 Hamiltonian Minimization Formulas -/

section Algorithm2Defs

/-- Sign-corrected simulator-based Hamiltonian minimizer from Algorithm 2:
`(ū^{(N)})_i = -(H(x, R⁻¹ e_i) - H(x, 0) - (1/2) (R⁻¹)_{ii})`. -/
noncomputable def algHamiltonianMinimizer {m : Type*} [Fintype m] [DecidableEq m]
    (H : (m → ℝ) → ℝ) (R : Matrix m m ℝ) : m → ℝ :=
  fun i ↦ -(H (R⁻¹ *ᵥ Pi.single i 1) - H 0 - (1 / 2 : ℝ) * R⁻¹ i i)

/-- Definitional formula for `algHamiltonianMinimizer`. -/
theorem algHamiltonianMinimizer_def {m : Type*} [Fintype m] [DecidableEq m]
    (H : (m → ℝ) → ℝ) (R : Matrix m m ℝ) :
    algHamiltonianMinimizer H R =
      fun i ↦ -(H (R⁻¹ *ᵥ Pi.single i 1) - H 0 - (1 / 2 : ℝ) * R⁻¹ i i) := by rfl

/-- Evaluation of `algHamiltonianMinimizer` at coordinate `i`. -/
@[simp] lemma algHamiltonianMinimizer_apply {m : Type*} [Fintype m] [DecidableEq m]
    (H : (m → ℝ) → ℝ) (R : Matrix m m ℝ) (i : m) :
    algHamiltonianMinimizer H R i =
      -(H (R⁻¹ *ᵥ Pi.single i 1) - H 0 - (1 / 2 : ℝ) * R⁻¹ i i) := by rfl

/-- Literal expression printed in Algorithm 2 (`main.tex:775`), which omits the leading minus
sign and therefore computes `+R⁻¹ Bᵀ P_N x` instead of `-R⁻¹ Bᵀ P_N x`. -/
noncomputable def algHamiltonianMinimizerLiteral {m : Type*} [Fintype m] [DecidableEq m]
    (H : (m → ℝ) → ℝ) (R : Matrix m m ℝ) : m → ℝ :=
  fun i ↦ H (R⁻¹ *ᵥ Pi.single i 1) - H 0 - (1 / 2 : ℝ) * R⁻¹ i i

/-- Definitional formula for `algHamiltonianMinimizerLiteral`. -/
theorem algHamiltonianMinimizerLiteral_def {m : Type*} [Fintype m] [DecidableEq m]
    (H : (m → ℝ) → ℝ) (R : Matrix m m ℝ) :
    algHamiltonianMinimizerLiteral H R =
      fun i ↦ H (R⁻¹ *ᵥ Pi.single i 1) - H 0 - (1 / 2 : ℝ) * R⁻¹ i i := by rfl

/-- Evaluation of `algHamiltonianMinimizerLiteral` at coordinate `i`. -/
@[simp] lemma algHamiltonianMinimizerLiteral_apply {m : Type*} [Fintype m] [DecidableEq m]
    (H : (m → ℝ) → ℝ) (R : Matrix m m ℝ) (i : m) :
    algHamiltonianMinimizerLiteral H R i =
      H (R⁻¹ *ᵥ Pi.single i 1) - H 0 - (1 / 2 : ℝ) * R⁻¹ i i := by rfl

end Algorithm2Defs

/-! ### 7. Spatially Discretized PDE and DMDc Projection Definitions -/

section PDEDefs

/-- Spatially discretized PDE ODE model `z_p' + F(z_p) = B *ᵥ U`. -/
@[ext] structure DiscretizedPDEModel (p m : Type*) where
  /-- Spatial discretization of the differential operator `F : (p → ℝ) → (p → ℝ)`. -/
  F : (p → ℝ) → (p → ℝ)
  /-- Discretized actuator input matrix `B : Matrix p m ℝ`. -/
  B : Matrix p m ℝ

/-- Converts a `DiscretizedPDEModel` with matched input disturbance `U(t) = u(t) + d(t)` into a
`ControlAffineSystem` with `a(z) = -F(z)`, `b(z) = B`, and effective disturbance `B *ᵥ d(t, z)`. -/
def DiscretizedPDEModel.toMatchedControlAffine {p m : Type*} [Fintype m]
    (pde : DiscretizedPDEModel p m) (d : ℝ → (p → ℝ) → (m → ℝ)) : ControlAffineSystem p m where
  a z := -pde.F z
  b _ := pde.B
  d t z := pde.B *ᵥ d t z

/-- Definitional formula for `DiscretizedPDEModel.toMatchedControlAffine`. -/
theorem DiscretizedPDEModel.toMatchedControlAffine_def {p m : Type*} [Fintype m]
    (pde : DiscretizedPDEModel p m) (d : ℝ → (p → ℝ) → (m → ℝ)) :
    pde.toMatchedControlAffine d =
      { a := fun z ↦ -pde.F z, b := fun _ ↦ pde.B, d := fun t z ↦ pde.B *ᵥ d t z } := by rfl

/-- DMDc projection matrix `Φ : Matrix n p ℝ` with orthonormal rows `Φ * Φᵀ = 1`. -/
structure IsDMDcProjection {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Phi : Matrix n p ℝ) : Prop where
  /-- The rows of `Φ` are orthonormal (`Φ * Φᵀ = 1`). -/
  orthonormal_rows : Phi * Phiᵀ = 1

end PDEDefs

end Papers.arxiv_2508_21684
