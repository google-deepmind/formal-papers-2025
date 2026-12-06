module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Core Definitions for Provably-Stable Neural Network-Based Control

Core definitions for discrete-time affine nonlinear control systems, standing linearization and
Lipschitz assumptions, steady-state admissible references, weighted quadratic seminorms, the
one-step-ahead predictive control optimization problem, and regions of attraction.

## Main declarations

- `Papers.arxiv_2502_00248.AffineNonlinearSystem`: discrete-time affine nonlinear control system
  $x(t+1) = f(x(t)) + g(x(t)) u(t)$, $y(t) = h(x(t), u(t))$.
- `Papers.arxiv_2502_00248.IsLinearizationStabilizable`: stabilizability of the linearized
  system $(A^\dagger, B^\dagger)$ throughout an operating region $\mathcal{X}$.
- `Papers.arxiv_2502_00248.HasLinearizationErrorBound`: uniform linearization error bound
  $\Vert f(x^\dagger) - A^\dagger x^\dagger \Vert \le \delta$ on $\mathcal{X}$.
- `Papers.arxiv_2502_00248.HasLipschitzDynamics`: Euclidean Lipschitz continuity of $f$ and $g$
  on $\mathcal{X}$.
- `Papers.arxiv_2502_00248.IsSteadyStateAdmissible` and
  `Papers.arxiv_2502_00248.steadyStateAdmissibleSet`: steady-state admissibility of a reference
  $r \in \mathbb{R}^m$ with equilibrium pair $(\bar{x}_r, \bar{u}_r)$, and the set $\mathcal{R}$ of
  all steady-state admissible references.
- `Papers.arxiv_2502_00248.quadNorm` and `Papers.arxiv_2502_00248.lyapunovFun`: weighted
  quadratic seminorm $\Vert z \Vert_Q = \sqrt{\lvert z^\top Q z \rvert}$ and quadratic Lyapunov
  candidate $V(x, r, P) = \Vert x - \bar{x}_r \Vert_P$.
- `Papers.arxiv_2502_00248.oneStepCost`, `Papers.arxiv_2502_00248.IsOneStepFeasible`, and
  `Papers.arxiv_2502_00248.IsOneStepOptimal`: cost function and feasibility/optimality
  predicates for the one-step-ahead predictive control optimization problem.
- `Papers.arxiv_2502_00248.regionOfAttraction`: set of initial states in $\mathcal{X}$ whose
  closed-loop trajectories remain in $\mathcal{X}$ for all non-negative times.

## Source correspondence

- `main.tex:182` (`Notation`): `quadNorm`.
- `main.tex:188-196` (Eq. (1)): `AffineNonlinearSystem`, `AffineNonlinearSystem.step`,
  `AffineNonlinearSystem.output`, `AffineNonlinearSystem.jacobianAt`,
  `AffineNonlinearSystem.inputMatrixAt`.
- `main.tex:199-211` (Assumptions 1–3): `IsLinearizationStabilizable`,
  `HasLinearizationErrorBound`, `HasLipschitzDynamics`.
- `main.tex:215-224` (Eq. (2)):
  `IsSteadyStateAdmissible`, `steadyStateAdmissibleSet`.
- `main.tex:262-274` (Problem (3), Eqs. (3a)–(3d)): `lyapunovFun`, `oneStepCost`,
  `IsOneStepFeasible`, `IsOneStepOptimal`.
- `main.tex:698-700` (Eq. (29)): `regionOfAttraction`.

## Formalization Notes

See `README.md#formalization-notes` for a statement discrepancy in the recursive feasibility
theorem (`main.tex:311-318`) when $\bar{x}_r \neq 0$.
-/

namespace Papers.arxiv_2502_00248

open scoped Matrix

public section

/-- Euclidean norm on `Fin n → ℝ` via the canonical identification with `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def euclidNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Unapplied definitional equation for `euclidNorm`. -/
theorem euclidNorm_def (n : ℕ) :
    (euclidNorm : (Fin n → ℝ) → ℝ) = fun x ↦ ‖WithLp.toLp 2 x‖ := by
  ext x
  rw [euclidNorm]

/-- Evaluation equation for `euclidNorm`. -/
@[simp]
theorem euclidNorm_apply {n : ℕ} (x : Fin n → ℝ) :
    euclidNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [euclidNorm]

/-- Operator norm of a rectangular real matrix `M : Matrix (Fin m) (Fin n) ℝ` induced by the
Euclidean norms on `Fin n → ℝ` and `Fin m → ℝ`. -/
noncomputable def matrixOpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toLpLin 2 2 M).toContinuousLinearMap‖

/-- Unapplied definitional equation for `matrixOpNorm`. -/
theorem matrixOpNorm_def (m n : ℕ) :
    (matrixOpNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) =
      fun M ↦ ‖(Matrix.toLpLin 2 2 M).toContinuousLinearMap‖ := by
  ext M
  rw [matrixOpNorm]

/-- Evaluation equation for `matrixOpNorm`. -/
@[simp]
theorem matrixOpNorm_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixOpNorm M = ‖(Matrix.toLpLin 2 2 M).toContinuousLinearMap‖ := by
  rw [matrixOpNorm]

/-- Discrete-time affine nonlinear control system
$$x(t+1) = f(x(t)) + g(x(t)) u(t), \qquad y(t) = h(x(t), u(t))$$
with state dimension `n`, input dimension `p`, and output dimension `m`. -/
@[ext]
structure AffineNonlinearSystem (n p m : ℕ) where
  /-- Autonomous drift vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
  f : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Control input matrix field $g : \mathbb{R}^n \to \mathbb{R}^{n \times p}$. -/
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin p) ℝ
  /-- Output map $h : \mathbb{R}^n \times \mathbb{R}^p \to \mathbb{R}^m$. -/
  h : (Fin n → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)

namespace AffineNonlinearSystem

/-- One-step state transition $f(x) + g(x) u$ of the affine nonlinear system. -/
def step {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) (u : Fin p → ℝ) : Fin n → ℝ :=
  sys.f x + sys.g x *ᵥ u

/-- Unapplied definitional equation for `AffineNonlinearSystem.step`. -/
theorem step_def {n p m : ℕ} (sys : AffineNonlinearSystem n p m) :
    sys.step = fun x u ↦ sys.f x + sys.g x *ᵥ u := by cases sys; unfold step; rfl

/-- Evaluation equation for `AffineNonlinearSystem.step`. -/
@[simp]
theorem step_apply {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) (u : Fin p → ℝ) :
    sys.step x u = sys.f x + sys.g x *ᵥ u := by cases sys; rw [step]

/-- System output $y = h(x, u)$. -/
def output {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) (u : Fin p → ℝ) : Fin m → ℝ :=
  sys.h x u

/-- Unapplied definitional equation for `AffineNonlinearSystem.output`. -/
theorem output_def {n p m : ℕ} (sys : AffineNonlinearSystem n p m) :
    sys.output = fun x u ↦ sys.h x u := by cases sys; unfold output; rfl

/-- Evaluation equation for `AffineNonlinearSystem.output`. -/
@[simp]
theorem output_apply {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) (u : Fin p → ℝ) :
    sys.output x u = sys.h x u := by cases sys; rw [output]

/-- Jacobian matrix $A^\dagger = \frac{\partial f(x)}{\partial x}\big|_{x = x^\dagger}$ of the
drift map $f$ at $x^\dagger$. -/
noncomputable def jacobianAt {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ sys.f x).toLinearMap

/-- Unapplied definitional equation for `AffineNonlinearSystem.jacobianAt`. -/
theorem jacobianAt_def {n p m : ℕ} (sys : AffineNonlinearSystem n p m) :
    sys.jacobianAt = fun x ↦ LinearMap.toMatrix' (fderiv ℝ sys.f x).toLinearMap := by
  cases sys; unfold jacobianAt; rfl

/-- Evaluation equation for `AffineNonlinearSystem.jacobianAt`. -/
@[simp]
theorem jacobianAt_apply {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) :
    sys.jacobianAt x = LinearMap.toMatrix' (fderiv ℝ sys.f x).toLinearMap := by
  cases sys; rw [jacobianAt]

/-- Multiplying `sys.jacobianAt x` by a vector `v` evaluates the Fréchet derivative
`fderiv ℝ sys.f x v`. -/
theorem jacobianAt_mulVec {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x v : Fin n → ℝ) :
    sys.jacobianAt x *ᵥ v = fderiv ℝ sys.f x v := by
  rw [jacobianAt_apply sys x, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]

/-- Input matrix $B^\dagger = g(x^\dagger)$ of the linearized system around $x^\dagger$. -/
def inputMatrixAt {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  sys.g x

/-- Unapplied definitional equation for `AffineNonlinearSystem.inputMatrixAt`. -/
theorem inputMatrixAt_def {n p m : ℕ} (sys : AffineNonlinearSystem n p m) :
    sys.inputMatrixAt = fun x ↦ sys.g x := by cases sys; unfold inputMatrixAt; rfl

/-- Evaluation equation for `AffineNonlinearSystem.inputMatrixAt`. -/
@[simp]
theorem inputMatrixAt_apply {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x : Fin n → ℝ) :
    sys.inputMatrixAt x = sys.g x := by cases sys; rw [inputMatrixAt]

/-- Closed-loop state trajectory starting from `x₀` under a time-varying control sequence `u`. -/
def trajectory {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => sys.step (sys.trajectory x₀ u t) (u t)

/-- Initial value of `AffineNonlinearSystem.trajectory`. -/
@[simp]
theorem trajectory_zero {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) :
    sys.trajectory x₀ u 0 = x₀ := by cases sys; rw [trajectory]

/-- Recursive step of `AffineNonlinearSystem.trajectory`. -/
@[simp]
theorem trajectory_succ {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (t : ℕ) :
    sys.trajectory x₀ u (t + 1) = sys.step (sys.trajectory x₀ u t) (u t) := by
  cases sys; rw [trajectory]

end AffineNonlinearSystem

/-- Differentiability of $f$ and stabilizability of the linearized dynamics $(A^\dagger, B^\dagger)$
at every point $x^\dagger \in \mathcal{X}$. -/
def IsLinearizationStabilizable {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ 𝒳, DifferentiableAt ℝ sys.f x ∧
    Matrix.IsStabilizable (sys.jacobianAt x) (sys.inputMatrixAt x)

/-- Unfolding lemma for `IsLinearizationStabilizable`. -/
@[simp]
theorem isLinearizationStabilizable_iff {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) :
    IsLinearizationStabilizable sys 𝒳 ↔
      ∀ x ∈ 𝒳, DifferentiableAt ℝ sys.f x ∧
        Matrix.IsStabilizable (sys.jacobianAt x) (sys.inputMatrixAt x) := Iff.rfl

/-- Differentiability of $f$ on $\mathcal{X}$ together with a uniform upper bound $\delta \ge 0$
on the linearization residual $\Vert f(x^\dagger) - A^\dagger x^\dagger \Vert \le \delta$ for all
$x^\dagger \in \mathcal{X}$. -/
def HasLinearizationErrorBound {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ (∀ x ∈ 𝒳, DifferentiableAt ℝ sys.f x) ∧
    ∀ x ∈ 𝒳, euclidNorm (sys.f x - sys.jacobianAt x *ᵥ x) ≤ δ

/-- Unfolding lemma for `HasLinearizationErrorBound`. -/
@[simp]
theorem hasLinearizationErrorBound_iff {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (δ : ℝ) :
    HasLinearizationErrorBound sys 𝒳 δ ↔
      0 ≤ δ ∧ (∀ x ∈ 𝒳, DifferentiableAt ℝ sys.f x) ∧
        ∀ x ∈ 𝒳, euclidNorm (sys.f x - sys.jacobianAt x *ᵥ x) ≤ δ := Iff.rfl

/-- Lipschitz continuity of $f$ and $g$ throughout the operating region $\mathcal{X}$ with
constants $\mu_f \ge 0$ and $\mu_g \ge 0$. -/
def HasLipschitzDynamics {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (μf μg : ℝ) : Prop :=
  0 ≤ μf ∧ 0 ≤ μg ∧
    (∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, euclidNorm (sys.f x₁ - sys.f x₂) ≤ μf * euclidNorm (x₁ - x₂)) ∧
    (∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, matrixOpNorm (sys.g x₁ - sys.g x₂) ≤ μg * euclidNorm (x₁ - x₂))

/-- Unfolding lemma for `HasLipschitzDynamics`. -/
@[simp]
theorem hasLipschitzDynamics_iff {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (μf μg : ℝ) :
    HasLipschitzDynamics sys 𝒳 μf μg ↔
      0 ≤ μf ∧ 0 ≤ μg ∧
        (∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, euclidNorm (sys.f x₁ - sys.f x₂) ≤ μf * euclidNorm (x₁ - x₂)) ∧
        (∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, matrixOpNorm (sys.g x₁ - sys.g x₂) ≤ μg * euclidNorm (x₁ - x₂)) :=
  Iff.rfl

/-- Steady-state admissibility of a reference signal $r \in \mathbb{R}^m$ with equilibrium state
$\bar{x}_r \in \mathcal{X}$ and steady control input $\bar{u}_r \in \mathbb{R}^p$ satisfying
$\bar{x}_r = f(\bar{x}_r) + g(\bar{x}_r) \bar{u}_r$ and $r = h(\bar{x}_r, \bar{u}_r)$. -/
def IsSteadyStateAdmissible {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (r : Fin m → ℝ) (xr : Fin n → ℝ) (ur : Fin p → ℝ) : Prop :=
  xr ∈ 𝒳 ∧ sys.step xr ur = xr ∧ sys.output xr ur = r

/-- Unfolding lemma for `IsSteadyStateAdmissible`. -/
@[simp]
theorem isSteadyStateAdmissible_iff {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (r : Fin m → ℝ) (xr : Fin n → ℝ) (ur : Fin p → ℝ) :
    IsSteadyStateAdmissible sys 𝒳 r xr ur ↔
      xr ∈ 𝒳 ∧ sys.step xr ur = xr ∧ sys.output xr ur = r := Iff.rfl

/-- Set $\mathcal{R} \subseteq \mathbb{R}^m$ of all steady-state admissible reference signals on
the operating region $\mathcal{X}$. -/
def steadyStateAdmissibleSet {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) : Set (Fin m → ℝ) :=
  {r | ∃ (xr : Fin n → ℝ) (ur : Fin p → ℝ), IsSteadyStateAdmissible sys 𝒳 r xr ur}

/-- Unapplied definitional equation for `steadyStateAdmissibleSet`. -/
theorem steadyStateAdmissibleSet_def {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) :
    steadyStateAdmissibleSet sys 𝒳 =
      {r | ∃ (xr : Fin n → ℝ) (ur : Fin p → ℝ), IsSteadyStateAdmissible sys 𝒳 r xr ur} := by
  cases sys; rw [steadyStateAdmissibleSet]

/-- Membership characterization for `steadyStateAdmissibleSet`. -/
@[simp]
theorem mem_steadyStateAdmissibleSet_iff {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (𝒳 : Set (Fin n → ℝ)) (r : Fin m → ℝ) :
    r ∈ steadyStateAdmissibleSet sys 𝒳 ↔
      ∃ (xr : Fin n → ℝ) (ur : Fin p → ℝ), IsSteadyStateAdmissible sys 𝒳 r xr ur := by
  rw [steadyStateAdmissibleSet]
  rfl

/-- Weighted quadratic seminorm $\Vert z \Vert_Q = \sqrt{\lvert z^\top Q z \rvert}$ for
$z \in \mathbb{R}^n$ and $Q \in \mathbb{R}^{n \times n}$. -/
noncomputable def quadNorm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  Real.sqrt |z ⬝ᵥ (Q *ᵥ z)|

/-- Unapplied definitional equation for `quadNorm`. -/
theorem quadNorm_def (n : ℕ) :
    (quadNorm : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ) =
      fun Q z ↦ Real.sqrt |z ⬝ᵥ (Q *ᵥ z)| := by
  ext Q z
  rw [quadNorm]

/-- Evaluation equation for `quadNorm`. -/
@[simp]
theorem quadNorm_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quadNorm Q z = Real.sqrt |z ⬝ᵥ (Q *ᵥ z)| := by
  rw [quadNorm]

/-- Quadratic Lyapunov function $V(x, r, P) = \Vert x - \bar{x}_r \Vert_P$ parameterized by the
equilibrium state $\bar{x}_r$ and weighting matrix $P$. -/
noncomputable def lyapunovFun {n : ℕ} (xr : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  quadNorm P (x - xr)

/-- Unapplied definitional equation for `lyapunovFun`. -/
theorem lyapunovFun_def (n : ℕ) :
    (lyapunovFun : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ) =
      fun xr P x ↦ quadNorm P (x - xr) := by
  ext xr P x
  rw [lyapunovFun]

/-- Evaluation equation for `lyapunovFun`. -/
@[simp]
theorem lyapunovFun_apply {n : ℕ} (xr : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    lyapunovFun xr P x = quadNorm P (x - xr) := by
  rw [lyapunovFun]

/-- One-step-ahead predictive control objective function
$$J(u, P \mid x, r) = \Vert A x + B u - \bar{x}_r \Vert_{Q_x}^2 +
  \Vert u - \bar{u}_r \Vert_{Q_u}^2 + V(x, r, P)^2.$$ -/
noncomputable def oneStepCost {n p : ℕ}
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin n → ℝ) (u : Fin p → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  quadNorm Qx (A *ᵥ x + B *ᵥ u - xr) ^ 2 +
    quadNorm Qu (u - ur) ^ 2 +
    lyapunovFun xr P x ^ 2

/-- Unapplied definitional equation for `oneStepCost`. -/
theorem oneStepCost_def {n p : ℕ}
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    oneStepCost Qx Qu xr ur A B =
      fun x u P ↦
        quadNorm Qx (A *ᵥ x + B *ᵥ u - xr) ^ 2 +
          quadNorm Qu (u - ur) ^ 2 +
          lyapunovFun xr P x ^ 2 := by
  ext x u P
  rw [oneStepCost]

/-- Evaluation equation for `oneStepCost`. -/
@[simp]
theorem oneStepCost_apply {n p : ℕ}
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin n → ℝ) (u : Fin p → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    oneStepCost Qx Qu xr ur A B x u P =
      quadNorm Qx (A *ᵥ x + B *ᵥ u - xr) ^ 2 +
        quadNorm Qu (u - ur) ^ 2 +
        lyapunovFun xr P x ^ 2 := by
  rw [oneStepCost]

/-- Feasibility of a candidate decision pair $(u, P)$ at state $x$ for the one-step-ahead
predictive control optimization problem: $P \succ 0$ and
$V(A x + B u, r, P) - V(x, r, P) \le -\theta \Vert x - \bar{x}_r \Vert$. -/
def IsOneStepFeasible {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (xr : Fin n → ℝ) (θ : ℝ) (x : Fin n → ℝ)
    (u : Fin p → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧
    lyapunovFun xr P (A *ᵥ x + B *ᵥ u) - lyapunovFun xr P x ≤ -θ * euclidNorm (x - xr)

/-- Unfolding lemma for `IsOneStepFeasible`. -/
@[simp]
theorem isOneStepFeasible_iff {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (xr : Fin n → ℝ) (θ : ℝ) (x : Fin n → ℝ)
    (u : Fin p → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsOneStepFeasible A B xr θ x u P ↔
      P.PosDef ∧
        lyapunovFun xr P (A *ᵥ x + B *ᵥ u) - lyapunovFun xr P x ≤ -θ * euclidNorm (x - xr) := by
  rw [IsOneStepFeasible]

/-- Positive definiteness of the Lyapunov matrix $P$ extracted from `IsOneStepFeasible`. -/
theorem IsOneStepFeasible.posDef {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {xr : Fin n → ℝ} {θ : ℝ} {x : Fin n → ℝ}
    {u : Fin p → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOneStepFeasible A B xr θ x u P) : P.PosDef :=
  h.1

/-- Optimality of $(u^\ast, P^\ast)$ at state $x$ for the one-step-ahead predictive control
optimization problem: $(u^\ast, P^\ast)$ is feasible and achieves minimal cost among all feasible
pairs $(u, P)$. -/
def IsOneStepOptimal {n p : ℕ}
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (θ : ℝ) (x : Fin n → ℝ)
    (uStar : Fin p → ℝ) (PStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOneStepFeasible A B xr θ x uStar PStar ∧
    ∀ u P, IsOneStepFeasible A B xr θ x u P →
      oneStepCost Qx Qu xr ur A B x uStar PStar ≤ oneStepCost Qx Qu xr ur A B x u P

/-- Unfolding lemma for `IsOneStepOptimal`. -/
@[simp]
theorem isOneStepOptimal_iff {n p : ℕ}
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin p) (Fin p) ℝ)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (θ : ℝ) (x : Fin n → ℝ)
    (uStar : Fin p → ℝ) (PStar : Matrix (Fin n) (Fin n) ℝ) :
    IsOneStepOptimal Qx Qu xr ur A B θ x uStar PStar ↔
      IsOneStepFeasible A B xr θ x uStar PStar ∧
        ∀ u P, IsOneStepFeasible A B xr θ x u P →
          oneStepCost Qx Qu xr ur A B x uStar PStar ≤ oneStepCost Qx Qu xr ur A B x u P := by
  rw [IsOneStepOptimal]

/-- Feasibility extracted from `IsOneStepOptimal`. -/
theorem IsOneStepOptimal.isOneStepFeasible {n p : ℕ}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {xr : Fin n → ℝ} {ur : Fin p → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {θ : ℝ} {x : Fin n → ℝ}
    {uStar : Fin p → ℝ} {PStar : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOneStepOptimal Qx Qu xr ur A B θ x uStar PStar) :
    IsOneStepFeasible A B xr θ x uStar PStar :=
  h.1

/-- Positive definiteness of $P^\ast$ extracted from `IsOneStepOptimal`. -/
theorem IsOneStepOptimal.posDef {n p : ℕ}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {xr : Fin n → ℝ} {ur : Fin p → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {θ : ℝ} {x : Fin n → ℝ}
    {uStar : Fin p → ℝ} {PStar : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOneStepOptimal Qx Qu xr ur A B θ x uStar PStar) :
    PStar.PosDef :=
  h.1.1

/-- Region of attraction $\Phi(r) = \{x \in \mathcal{X} \mid \forall k \in \mathbb{N},\,
\psi^k(x) \in \mathcal{X}\}$ of a closed-loop transition map $\psi : \mathbb{R}^n \to \mathbb{R}^n$
inside the operating region $\mathcal{X}$. -/
def regionOfAttraction {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (𝒳 : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ 𝒳 | ∀ k : ℕ, (ψ^[k]) x ∈ 𝒳}

/-- Unapplied definitional equation for `regionOfAttraction`. -/
theorem regionOfAttraction_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) :
    regionOfAttraction ψ = fun 𝒳 ↦ {x ∈ 𝒳 | ∀ k : ℕ, (ψ^[k]) x ∈ 𝒳} := by
  ext 𝒳 x
  rw [regionOfAttraction]

/-- Membership characterization for `regionOfAttraction`. -/
@[simp]
theorem mem_regionOfAttraction_iff {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (𝒳 : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ regionOfAttraction ψ 𝒳 ↔ x ∈ 𝒳 ∧ ∀ k : ℕ, (ψ^[k]) x ∈ 𝒳 := by
  rw [regionOfAttraction]
  rfl

attribute [nolint defsWithUnderscore]
  euclidNorm matrixOpNorm
  AffineNonlinearSystem.f AffineNonlinearSystem.g AffineNonlinearSystem.h
  AffineNonlinearSystem.step AffineNonlinearSystem.output
  AffineNonlinearSystem.jacobianAt AffineNonlinearSystem.inputMatrixAt
  AffineNonlinearSystem.trajectory
  IsLinearizationStabilizable HasLinearizationErrorBound HasLipschitzDynamics
  IsSteadyStateAdmissible steadyStateAdmissibleSet
  quadNorm lyapunovFun oneStepCost IsOneStepFeasible IsOneStepOptimal
  regionOfAttraction

end

end Papers.arxiv_2502_00248
