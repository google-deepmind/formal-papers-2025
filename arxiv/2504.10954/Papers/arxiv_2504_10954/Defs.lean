module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Schimperna, Lea Bold, Karl Worthmann,
   "Offset-free Nonlinear MPC with Koopman-based Surrogate Models", arXiv:2504.10954 (v2),
   https://arxiv.org/abs/2504.10954. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.Tactic

/-!
# Shared Definitions and Canonical Carriers for `arXiv:2504.10954v2`

Foundational carriers, structures, and definitions for Irene Schimperna, Lea Bold, and Karl
Worthmann, *"Offset-free Nonlinear MPC with Koopman-based Surrogate Models"* (`arXiv:2504.10954v2`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

* `EuclideanSpace ℝ (Fin n)` for Euclidean $\mathbb{R}^n$ states, controls, and outputs.
* `Matrix.toQuadraticForm'` (`TauCeti.LinearAlgebra.Matrix.ToQuadraticForm`) for weighted
  quadratic forms $\|v\|_Q^2 = v^\top Q v$.
* `Matrix.toEuclideanLin` for the induced $\ell^2$-operator norm and matrix-vector action.
* `Matrix.frobeniusNormedAddCommGroup` for the Frobenius norm $\|B\|_F$.
* `ODE.controlAffineField` (`PaperLib.Analysis.ODE.ControlBarrier`) for control-affine maps.
* `_root_.rk4Step` (`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`) for
  fourth-order Runge-Kutta sampled-data discretization.

## Main declarations

* `Papers.arxiv_2504_10954.inducedMatrixNorm`, `Papers.arxiv_2504_10954.weightedQuadForm`
* `Papers.arxiv_2504_10954.controlAffineMap`, `Papers.arxiv_2504_10954.IsControlAffine`,
  `Papers.arxiv_2504_10954.IsControlAffineOn`, `Papers.arxiv_2504_10954.IsSystemEquilibrium`,
  `Papers.arxiv_2504_10954.IsSystemTrajectory`, `Papers.arxiv_2504_10954.systemRollout`
* `Papers.arxiv_2504_10954.IsStandardDictionary`, `Papers.arxiv_2504_10954.coordProjMatrix`,
  `Papers.arxiv_2504_10954.edmdDataMatrix`, `Papers.arxiv_2504_10954.edmdGramMatrix`,
  `Papers.arxiv_2504_10954.edmdCrossMatrix`, `Papers.arxiv_2504_10954.edmdKoopmanMatrix`,
  `Papers.arxiv_2504_10954.edmdPaperFormulaMatrix`, `Papers.arxiv_2504_10954.frobeniusNorm`,
  `Papers.arxiv_2504_10954.frobeniusNormSq`, `Papers.arxiv_2504_10954.autonomousEDMDSurrogate`
* `Papers.arxiv_2504_10954.controlKoopmanMatrix`,
  `Papers.arxiv_2504_10954.controlKoopmanMatrixOfBasis`,
  `Papers.arxiv_2504_10954.bilinearEDMDSurrogate`,
  `Papers.arxiv_2504_10954.bilinearEDMDRollout`, `Papers.arxiv_2504_10954.safEDMDMatrixCtrl`,
  `Papers.arxiv_2504_10954.safEDMDMatrix0`, `Papers.arxiv_2504_10954.controlRK4Step`
* `Papers.arxiv_2504_10954.modelingError`, `Papers.arxiv_2504_10954.observerDisturbance`,
  `Papers.arxiv_2504_10954.observerPrediction`, `Papers.arxiv_2504_10954.observerMemoryState`,
  `Papers.arxiv_2504_10954.IsObserverSequence`
* `Papers.arxiv_2504_10954.liftedPredictedState`,
  `Papers.arxiv_2504_10954.liftedFrozenControlPredictedState`,
  `Papers.arxiv_2504_10954.liftedObserverDisturbance`,
  `Papers.arxiv_2504_10954.liftedObserverPrediction`,
  `Papers.arxiv_2504_10954.IsLiftedObserverSequence`
* `Papers.arxiv_2504_10954.augmentedSurrogate`, `Papers.arxiv_2504_10954.mpcPredictedState`,
  `Papers.arxiv_2504_10954.mpcObjective`, `Papers.arxiv_2504_10954.IsAdmissibleControlSeq`,
  `Papers.arxiv_2504_10954.IsOptimalMPCSeq`, `Papers.arxiv_2504_10954.IsReferenceFeasible`,
  `Papers.arxiv_2504_10954.IsOptimalReference`,
  `Papers.arxiv_2504_10954.IsOffsetFreeMPCClosedLoop`

## Source correspondence

* Section 1 (lines 152–155): `inducedMatrixNorm`, `weightedQuadForm`.
* Section 2 (`\label{sec:prob_form}`, lines 156–170): `controlAffineMap`,
  `IsControlAffine`, `IsControlAffineOn`, `IsSystemEquilibrium`, `IsSystemTrajectory`,
  `systemRollout`.
* Section 3.1 (`\label{subsec:EDMD:autonomous}`, lines 177–215): `IsStandardDictionary`,
  `coordProjMatrix`, `edmdDataMatrix`, `edmdGramMatrix`, `edmdCrossMatrix`, `edmdKoopmanMatrix`,
  `edmdPaperFormulaMatrix`, `frobeniusNorm`, `frobeniusNormSq`, `autonomousEDMDSurrogate`.
* Section 3.2 (`\label{subsec:EDMD:control}`, eqs. (3)–(5), lines 218–250):
  `controlKoopmanMatrix`, `controlKoopmanMatrixOfBasis`, `bilinearEDMDSurrogate`,
  `bilinearEDMDRollout`, `safEDMDMatrixCtrl`, `safEDMDMatrix0`.
* Section 4.1 (`\label{eq:observer}`, Remark 2, lines 274–311):
  `observerDisturbance`, `observerPrediction`, `observerMemoryState`, `IsObserverSequence`,
  `augmentedSurrogate`, `mpcPredictedState`, `mpcObjective`, `IsAdmissibleControlSeq`,
  `IsOptimalMPCSeq`, `liftedPredictedState`, `liftedFrozenControlPredictedState`,
  `liftedObserverDisturbance`, `liftedObserverPrediction`, `IsLiftedObserverSequence`.
* Section 4.2 (`\label{eq:ref}`, lines 329–365):
  `IsReferenceFeasible`, `IsOptimalReference`, `IsOffsetFreeMPCClosedLoop`, `modelingError`.
* Section 5 (lines 390–394, 428): `controlRK4Step`.

## Formalization Notes

* Section 3.1 (lines 201–206): `edmdKoopmanMatrix` ($A^\top C^{-1} = (C^{-1} A)^\top$) vs.
  `edmdPaperFormulaMatrix` ($C^{-1} A$).

-/

public section

namespace Papers.arxiv_2504_10954

open Matrix BigOperators

/-! ### Section 1: Induced Matrix Norms and Weighted Quadratic Forms -/

/-- The induced Euclidean operator norm $\|A\|_2 = \sup_{\|v\|_2 = 1} \|A v\|_2$ of a real matrix
$A \in \mathbb{R}^{m \times n}$, realized as the operator norm of `A.toEuclideanLin`. -/
noncomputable def inducedMatrixNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

/-- Unfolding definition of `inducedMatrixNorm`. -/
theorem inducedMatrixNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    inducedMatrixNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rfl

/-- The weighted quadratic form $\|v\|_Q^2 := v^\top Q v$ on Euclidean $\mathbb{R}^n$, backed by
Mathlib's canonical `Matrix.toQuadraticForm'`. -/
def weightedQuadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Q.toQuadraticForm' v.ofLp

/-- Unfolding definition of `weightedQuadForm`. -/
theorem weightedQuadForm_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Q v = Q.toQuadraticForm' v.ofLp := by
  rfl

/-- Evaluation of `weightedQuadForm` as the Euclidean inner product
$\langle v, Q v \rangle_{\mathbb{R}} = v^\top (Q v)$. -/
@[simp, grind =]
theorem weightedQuadForm_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedQuadForm Q v = dotProduct v.ofLp (Q *ᵥ v.ofLp) := by
  rw [weightedQuadForm_def]
  exact Matrix.toQuadraticForm'_apply Q v.ofLp

/-! ### Section 2: Control-Affine Systems, Trajectories, and Equilibria -/

/-- A discrete-time control-affine system transition map
$F(x, u) = G_0(x) + \sum_{i=1}^m u^{(i)} G_i(x)$ on Euclidean state space $\mathbb{R}^n$ and
control space $\mathbb{R}^m$, backed by `ODE.controlAffineField`. -/
noncomputable def controlAffineMap {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ODE.controlAffineField G₀ G u.ofLp x

/-- Unfolding definition of `controlAffineMap`. -/
theorem controlAffineMap_def {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineMap G₀ G x u = ODE.controlAffineField G₀ G u.ofLp x := by
  rfl

/-- Vector expansion of `controlAffineMap` as $G_0(x) + \sum_{i=1}^m u^{(i)} G_i(x)$. -/
theorem controlAffineMap_eq {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineMap G₀ G x u = G₀ x + ∑ i : Fin m, u i • G i x := by
  rw [controlAffineMap_def, ODE.controlAffineField_apply]

/-- Componentwise evaluation of `controlAffineMap`. -/
@[simp, grind =]
theorem controlAffineMap_apply {n m : ℕ}
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    controlAffineMap G₀ G x u j = G₀ x j + ∑ i : Fin m, u i * G i x j := by
  rw [controlAffineMap_eq]
  simp [Finset.sum_apply, smul_eq_mul]

/-- Predicate asserting that a discrete-time control system
$F : \mathbb{R}^n \to \mathbb{R}^m \to \mathbb{R}^n$ is control-affine on all of
$\mathbb{R}^n \times \mathbb{R}^m$. -/
def IsControlAffine {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∃ (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    F = controlAffineMap G₀ G

/-- Unfolding definition of `IsControlAffine`. -/
theorem isControlAffine_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsControlAffine F =
      ∃ (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        F = controlAffineMap G₀ G := by
  rfl

/-- Equivalence characterization of `IsControlAffine`. -/
theorem isControlAffine_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsControlAffine F ↔
      ∃ (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        F = controlAffineMap G₀ G := by
  rfl

/-- Domain-restricted predicate asserting that $F$ coincides with a control-affine map
$G_0(x) + \sum_{i=1}^m u^{(i)} G_i(x)$ on $X \times U$. -/
def IsControlAffineOn {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ∀ x ∈ X, ∀ u ∈ U, F x u = controlAffineMap G₀ G x u

/-- Unfolding definition of `IsControlAffineOn`. -/
theorem isControlAffineOn_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsControlAffineOn F X U =
      ∃ (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ∀ x ∈ X, ∀ u ∈ U, F x u = controlAffineMap G₀ G x u := by
  rfl

/-- Equivalence characterization of `IsControlAffineOn`. -/
theorem isControlAffineOn_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsControlAffineOn F X U ↔
      ∃ (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ∀ x ∈ X, ∀ u ∈ U, F x u = controlAffineMap G₀ G x u := by
  rfl

/-- Predicate asserting that $(\bar{x}, \bar{u})$ is an equilibrium pair of the discrete-time
control system $F$, i.e., $F(\bar{x}, \bar{u}) = \bar{x}$. -/
def IsSystemEquilibrium {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_bar : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) : Prop :=
  F x_bar u_bar = x_bar

/-- Unfolding definition of `IsSystemEquilibrium`. -/
theorem isSystemEquilibrium_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_bar : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    IsSystemEquilibrium F x_bar u_bar = (F x_bar u_bar = x_bar) := by
  rfl

/-- Equivalence characterization of `IsSystemEquilibrium`. -/
@[simp, grind =]
theorem isSystemEquilibrium_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_bar : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    IsSystemEquilibrium F x_bar u_bar ↔ F x_bar u_bar = x_bar := by
  rfl

/-- A state sequence $x$ and control sequence $u$ form a trajectory of the discrete-time control
system $F$ if $x(k + 1) = F(x(k), u(k))$ for all $k \in \mathbb{N}$. -/
def IsSystemTrajectory {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, x (k + 1) = F (x k) (u k)

/-- Unfolding definition of `IsSystemTrajectory`. -/
theorem isSystemTrajectory_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsSystemTrajectory F x u = ∀ k, x (k + 1) = F (x k) (u k) := by
  rfl

/-- Equivalence characterization of `IsSystemTrajectory`. -/
@[simp, grind =]
theorem isSystemTrajectory_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsSystemTrajectory F x u ↔ ∀ k, x (k + 1) = F (x k) (u k) := by
  rfl

/-- Recursive state rollout of $x(k + 1) = F(x(k), u(k))$ from initial state $x_0$ under control
sequence $u$. -/
def systemRollout {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => F (systemRollout F x₀ u k) (u k)

/-- Initial step of `systemRollout`. -/
@[simp, grind =]
theorem systemRollout_zero {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    systemRollout F x₀ u 0 = x₀ := by
  rfl

/-- Recursive step of `systemRollout`. -/
@[simp, grind =]
theorem systemRollout_succ {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    systemRollout F x₀ u (k + 1) = F (systemRollout F x₀ u k) (u k) := by
  rfl

/-! ### Section 3: EDMD Dictionaries, Matrices, and Surrogates -/

/-- An EDMD observable dictionary $\Psi : \mathbb{R}^n \to \mathbb{R}^{M+1}$ satisfies the
standard conventions when $\psi_0(x) \equiv 1$ and $\psi_j(x) = e_j^\top x$ for $j \in [1:n]$. -/
structure IsStandardDictionary {n M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))) (hn : n ≤ M) : Prop where
  /-- The initial observable is identically $1$: $\psi_0(x) = 1$. -/
  zero_eq_one : ∀ x, Ψ x 0 = 1
  /-- The first $n$ non-constant observables are the state coordinates: $\psi_{j+1}(x) = x_j$. -/
  coord_eq : ∀ x (j : Fin n), Ψ x ⟨j.1 + 1, by omega⟩ = x j

/-- The coordinate projection matrix
$P_\Omega = [0_{n \times 1} \ \ I_n \ \ 0_{n \times (M - n)}] \in \mathbb{R}^{n \times (M+1)}$
extracting the state coordinates $(z_1, \dots, z_n)^\top$ from $z \in \mathbb{R}^{M+1}$. -/
def coordProjMatrix (n M : ℕ) (_hn : n ≤ M) : Matrix (Fin n) (Fin (M + 1)) ℝ :=
  Matrix.of fun j k ↦ if k.1 = j.1 + 1 then 1 else 0

/-- Unfolding definition of `coordProjMatrix`. -/
theorem coordProjMatrix_def (n M : ℕ) (hn : n ≤ M) :
    coordProjMatrix n M hn = Matrix.of fun j k ↦ if k.1 = j.1 + 1 then 1 else 0 := by
  rfl

/-- Matrix entry evaluation for `coordProjMatrix`. -/
@[simp, grind =]
theorem coordProjMatrix_apply (n M : ℕ) (hn : n ≤ M) (j : Fin n) (k : Fin (M + 1)) :
    coordProjMatrix n M hn j k = if k.1 = j.1 + 1 then 1 else 0 := by
  rfl

/-- The EDMD lifted data matrix $\Psi_X = [\Psi(x_1) \ \dots \ \Psi(x_d)] \in
\mathbb{R}^{(M+1) \times d}$ whose $i$-th column is $\Psi(x_i)$. -/
def edmdDataMatrix {n M d : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (X : Fin d → EuclideanSpace ℝ (Fin n)) : Matrix (Fin (M + 1)) (Fin d) ℝ :=
  Matrix.of fun j i ↦ Ψ (X i) j

/-- Unfolding definition of `edmdDataMatrix`. -/
theorem edmdDataMatrix_def {n M d : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (X : Fin d → EuclideanSpace ℝ (Fin n)) :
    edmdDataMatrix Ψ X = Matrix.of fun j i ↦ Ψ (X i) j := by
  rfl

/-- Entry evaluation of `edmdDataMatrix`. -/
@[simp, grind =]
theorem edmdDataMatrix_apply {n M d : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (X : Fin d → EuclideanSpace ℝ (Fin n)) (j : Fin (M + 1)) (i : Fin d) :
    edmdDataMatrix Ψ X j i = Ψ (X i) j := by
  rfl

/-- The EDMD empirical Gram matrix $C = \Psi_X \Psi_X^\top \in \mathbb{R}^{(M+1) \times (M+1)}$. -/
def edmdGramMatrix {M d : ℕ} (ΨX : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  ΨX * ΨXᵀ

/-- Unfolding definition of `edmdGramMatrix`. -/
theorem edmdGramMatrix_def {M d : ℕ} (ΨX : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    edmdGramMatrix ΨX = ΨX * ΨXᵀ := by
  rfl

/-- The EDMD cross-covariance matrix $A = \Psi_X \Psi_Y^\top$. -/
def edmdCrossMatrix {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  ΨX * ΨYᵀ

/-- Unfolding definition of `edmdCrossMatrix`. -/
theorem edmdCrossMatrix_def {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    edmdCrossMatrix ΨX ΨY = ΨX * ΨYᵀ := by
  rfl

/-- The least-squares EDMD Koopman approximation matrix
$\widehat{K} = \Psi_Y \Psi_X^\top (\Psi_X \Psi_X^\top)^{-1} = A^\top C^{-1}$. -/
noncomputable def edmdKoopmanMatrix {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (edmdCrossMatrix ΨX ΨY)ᵀ * (edmdGramMatrix ΨX)⁻¹

/-- Unfolding definition of `edmdKoopmanMatrix`. -/
theorem edmdKoopmanMatrix_def {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    edmdKoopmanMatrix ΨX ΨY = (edmdCrossMatrix ΨX ΨY)ᵀ * (edmdGramMatrix ΨX)⁻¹ := by
  rfl

/-- The empirical Galerkin compression matrix $C^{-1} A = (\Psi_X \Psi_X^\top)^{-1}
(\Psi_X \Psi_Y^\top)$ acting on observable coefficient vectors, whose transpose equals
`edmdKoopmanMatrix`. -/
noncomputable def edmdPaperFormulaMatrix {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (edmdGramMatrix ΨX)⁻¹ * edmdCrossMatrix ΨX ΨY

/-- Unfolding definition of `edmdPaperFormulaMatrix`. -/
theorem edmdPaperFormulaMatrix_def {M d : ℕ} (ΨX ΨY : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    edmdPaperFormulaMatrix ΨX ΨY = (edmdGramMatrix ΨX)⁻¹ * edmdCrossMatrix ΨX ΨY := by
  rfl

/-- The Frobenius norm $\|B\|_F$ of a real matrix $B \in \mathbb{R}^{r \times c}$, backed by
Mathlib's `Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable def frobeniusNorm {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  @norm _ Matrix.frobeniusNormedAddCommGroup.toNorm B

/-- Unfolding definition of `frobeniusNorm`. -/
theorem frobeniusNorm_def {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNorm B = @norm _ Matrix.frobeniusNormedAddCommGroup.toNorm B := by
  rfl

/-- The squared Frobenius norm $\|B\|_F^2 = \sum_{i, j} B_{i j}^2$ of a real matrix. -/
def frobeniusNormSq {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin c, (B i j) ^ 2

/-- Unfolding definition of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    frobeniusNormSq B = ∑ i : Fin r, ∑ j : Fin c, (B i j) ^ 2 := by
  rfl

/-- The autonomous EDMD surrogate one-step transition map $x^+ = P_\Omega \widehat{K} \Psi(x)$. -/
noncomputable def autonomousEDMDSurrogate {n M : ℕ} (hn : n ≤ M)
    (K_hat : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (coordProjMatrix n M hn).toEuclideanLin (K_hat.toEuclideanLin (Ψ x))

/-- Unfolding definition of `autonomousEDMDSurrogate`. -/
theorem autonomousEDMDSurrogate_def {n M : ℕ} (hn : n ≤ M)
    (K_hat : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    autonomousEDMDSurrogate hn K_hat Ψ x =
      (coordProjMatrix n M hn).toEuclideanLin (K_hat.toEuclideanLin (Ψ x)) := by
  rfl

/-- The control-interpolated Koopman matrix
$\widehat{K}_u = \widehat{K}_{u_0} + \sum_{i=1}^m \lambda_i (\widehat{K}_{u_i} -
\widehat{K}_{u_0})$. -/
def controlKoopmanMatrix {m M : ℕ} (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (lam : Fin m → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  K₀ + ∑ i : Fin m, lam i • (K i - K₀)

/-- Unfolding definition of `controlKoopmanMatrix`. -/
theorem controlKoopmanMatrix_def {m M : ℕ} (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (lam : Fin m → ℝ) :
    controlKoopmanMatrix K₀ K lam = K₀ + ∑ i : Fin m, lam i • (K i - K₀) := by
  rfl

/-- General-basis control-interpolated Koopman matrix associated with an arbitrary basis
`b` of $\mathbb{R}^m$, where the interpolation coefficients $\lambda_i = b.\mathrm{repr}(u)_i$
solve $\sum_{i=1}^m \lambda_i b_i = u$ (Section 3.2, equation (3)). -/
noncomputable def controlKoopmanMatrixOfBasis {m M : ℕ}
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  controlKoopmanMatrix K₀ K (fun i ↦ b.repr u i)

/-- Unfolding definition of `controlKoopmanMatrixOfBasis`. -/
theorem controlKoopmanMatrixOfBasis_def {m M : ℕ}
    (b : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    controlKoopmanMatrixOfBasis b K₀ K u = controlKoopmanMatrix K₀ K (fun i ↦ b.repr u i) := by
  rfl

/-- The bilinear EDMD one-step surrogate model
$\widehat{F}(x, u) = P_\Omega \widehat{K}_u \Psi(x)$ in the standard control basis $u_i = e_i$. -/
noncomputable def bilinearEDMDSurrogate {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (coordProjMatrix n M hn).toEuclideanLin ((controlKoopmanMatrix K₀ K u.ofLp).toEuclideanLin (Ψ x))

/-- Unfolding definition of `bilinearEDMDSurrogate`. -/
theorem bilinearEDMDSurrogate_def {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    bilinearEDMDSurrogate hn K₀ K Ψ x u =
      (coordProjMatrix n M hn).toEuclideanLin
        ((controlKoopmanMatrix K₀ K u.ofLp).toEuclideanLin (Ψ x)) := by
  rfl

/-- Multi-step state trajectory rollout of `bilinearEDMDSurrogate`. -/
noncomputable def bilinearEDMDRollout {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => bilinearEDMDSurrogate hn K₀ K Ψ (bilinearEDMDRollout hn K₀ K Ψ x₀ u k) (u k)

/-- Initial step of `bilinearEDMDRollout`. -/
@[simp, grind =]
theorem bilinearEDMDRollout_zero {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    bilinearEDMDRollout hn K₀ K Ψ x₀ u 0 = x₀ := by
  rfl

/-- Recursive step of `bilinearEDMDRollout`. -/
@[simp, grind =]
theorem bilinearEDMDRollout_succ {n m M : ℕ} (hn : n ≤ M)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    bilinearEDMDRollout hn K₀ K Ψ x₀ u (k + 1) =
      bilinearEDMDSurrogate hn K₀ K Ψ (bilinearEDMDRollout hn K₀ K Ψ x₀ u k) (u k) := by
  rfl

/-- The SafEDMD control-input Koopman matrix
$\widehat{K}_i = \begin{bmatrix} 1 & 0 \\ b_i & B_i \end{bmatrix} \in
\mathbb{R}^{(M+1) \times (M+1)}$. -/
def safEDMDMatrixCtrl {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases (b i) (fun j ↦ B i j)))

/-- Unfolding definition of `safEDMDMatrixCtrl`. -/
theorem safEDMDMatrixCtrl_def {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ) :
    safEDMDMatrixCtrl b B =
      Matrix.of
        (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases (b i) (fun j ↦ B i j))) := by
  rfl

/-- Top-left entry $(0, 0)$ of `safEDMDMatrixCtrl`. -/
@[simp, grind =]
theorem safEDMDMatrixCtrl_zero_zero {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ) :
    safEDMDMatrixCtrl b B 0 0 = 1 := by
  rfl

/-- Top-row entries $(0, j+1)$ of `safEDMDMatrixCtrl`. -/
@[simp, grind =]
theorem safEDMDMatrixCtrl_zero_succ {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (j : Fin M) :
    safEDMDMatrixCtrl b B 0 j.succ = 0 := by
  rfl

/-- First-column entries $(i+1, 0)$ of `safEDMDMatrixCtrl`. -/
@[simp, grind =]
theorem safEDMDMatrixCtrl_succ_zero {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (i : Fin M) :
    safEDMDMatrixCtrl b B i.succ 0 = b i := by
  rfl

/-- Lower-right block entries $(i+1, j+1)$ of `safEDMDMatrixCtrl`. -/
@[simp, grind =]
theorem safEDMDMatrixCtrl_succ_succ {M : ℕ} (b : Fin M → ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (i j : Fin M) :
    safEDMDMatrixCtrl b B i.succ j.succ = B i j := by
  rfl

/-- The SafEDMD autonomous drift Koopman matrix
$\widehat{K}_0 = \begin{bmatrix} 1 & 0 \\ 0 & A \end{bmatrix} \in
\mathbb{R}^{(M+1) \times (M+1)}$. -/
def safEDMDMatrix0 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  safEDMDMatrixCtrl 0 A

/-- Unfolding identity relating `safEDMDMatrix0` to `safEDMDMatrixCtrl`. -/
theorem safEDMDMatrix0_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    safEDMDMatrix0 A = safEDMDMatrixCtrl 0 A := by
  rfl

/-- Top-left entry $(0, 0)$ of `safEDMDMatrix0`. -/
@[simp, grind =]
theorem safEDMDMatrix0_zero_zero {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    safEDMDMatrix0 A 0 0 = 1 := by
  rfl

/-- Top-row entries $(0, j+1)$ of `safEDMDMatrix0`. -/
@[simp, grind =]
theorem safEDMDMatrix0_zero_succ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (j : Fin M) :
    safEDMDMatrix0 A 0 j.succ = 0 := by
  rfl

/-- First-column entries $(i+1, 0)$ of `safEDMDMatrix0`. -/
@[simp, grind =]
theorem safEDMDMatrix0_succ_zero {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) :
    safEDMDMatrix0 A i.succ 0 = 0 := by
  rfl

/-- Lower-right block entries $(i+1, j+1)$ of `safEDMDMatrix0`. -/
@[simp, grind =]
theorem safEDMDMatrix0_succ_succ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (i j : Fin M) :
    safEDMDMatrix0 A i.succ j.succ = A i j := by
  rfl

/-- One-step discrete-time transition map $F_{\mathrm{RK4}}(x, u)$ obtained by applying
PaperLib's canonical fourth-order Runge-Kutta step `_root_.rk4Step` under zero-order hold
control $u$. -/
noncomputable def controlRK4Step {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (dt : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  _root_.rk4Step (fun _ z ↦ f z u) dt 0 x

/-- Unfolding definition of `controlRK4Step`. -/
theorem controlRK4Step_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (dt : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlRK4Step f dt x u = _root_.rk4Step (fun _ z ↦ f z u) dt 0 x := by
  rfl

/-! ### Section 4: Disturbance Observer, Offset-Free MPC, and Reference Calculator -/

/-- One-step modeling error $w(k) = F(x(k), u(k)) - \widehat{F}(x(k), u(k))$ between the true
plant $F$ and surrogate model $\widehat{F}$ along trajectories $(x, u)$. -/
def modelingError {n m : ℕ}
    (F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  F (x k) (u k) - F_hat (x k) (u k)

/-- Unfolding definition of `modelingError`. -/
theorem modelingError_def {n m : ℕ}
    (F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    modelingError F F_hat x u k = F (x k) (u k) - F_hat (x k) (u k) := by
  rfl

/-- Componentwise evaluation of `modelingError`. -/
@[simp, grind =]
theorem modelingError_apply {n m : ℕ}
    (F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) (i : Fin n) :
    modelingError F F_hat x u k i = F (x k) (u k) i - F_hat (x k) (u k) i := by
  rfl

/-- Recursive disturbance estimate $\hat{d}(k)$ from initial disturbance $d_0$ (eq. (6)):
$\hat{d}(k + 1) = \hat{d}(k) + (x(k + 1) - (\widehat{F}(x(k), u(k)) + \hat{d}(k)))$. -/
def observerDisturbance {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => d₀
  | k + 1 =>
    observerDisturbance F_hat d₀ x u k +
      (x (k + 1) - (F_hat (x k) (u k) + observerDisturbance F_hat d₀ x u k))

/-- Initial disturbance estimate $\hat{d}(0) = d_0$. -/
@[simp, grind =]
theorem observerDisturbance_zero {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    observerDisturbance F_hat d₀ x u 0 = d₀ := by
  rfl

/-- Recursive unfolding of `observerDisturbance` at $k + 1$. -/
theorem observerDisturbance_succ_raw {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    observerDisturbance F_hat d₀ x u (k + 1) =
      observerDisturbance F_hat d₀ x u k +
        (x (k + 1) - (F_hat (x k) (u k) + observerDisturbance F_hat d₀ x u k)) := by
  rfl

/-- One-step corrected prediction $\tilde{x}(k)$ of the disturbance observer (eq. (6)). -/
def observerPrediction {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x 0
  | k + 1 => F_hat (x k) (u k) + observerDisturbance F_hat d₀ x u k

/-- Initial observer prediction $\tilde{x}(0) = x(0)$. -/
@[simp, grind =]
theorem observerPrediction_zero {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    observerPrediction F_hat d₀ x u 0 = x 0 := by
  rfl

/-- One-step prediction equation $\tilde{x}(k + 1) = \widehat{F}(x(k), u(k)) + \hat{d}(k)$. -/
@[simp, grind =]
theorem observerPrediction_succ {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    observerPrediction F_hat d₀ x u (k + 1) =
      F_hat (x k) (u k) + observerDisturbance F_hat d₀ x u k := by
  rfl

/-- Observer memory state $\hat{x}(k) = x(k)$ (eq. (6)). -/
def observerMemoryState {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  x k

/-- Unfolding definition of `observerMemoryState`. -/
theorem observerMemoryState_def {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    observerMemoryState x k = x k := by
  rfl

/-- Componentwise evaluation of `observerMemoryState`. -/
@[simp, grind =]
theorem observerMemoryState_apply {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (i : Fin n) :
    observerMemoryState x k i = x k i := by
  rfl

/-- Relational specification of a triple $(\tilde{x}, \hat{x}, \hat{d})$ satisfying the
disturbance observer equations (eq. (6), lines 275–281) at every step $k \in \mathbb{N}$. -/
structure IsObserverSequence {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- One-step prediction: $\tilde{x}(k + 1) = \widehat{F}(\hat{x}(k), u(k)) + \hat{d}(k)$. -/
  prediction_succ : ∀ k, x_tilde (k + 1) = F_hat (x_hat k) (u k) + d_hat k
  /-- Measured state memory: $\hat{x}(k) = x(k)$. -/
  memory_eq : ∀ k, x_hat k = x k
  /-- Disturbance update: $\hat{d}(k + 1) = \hat{d}(k) + (\hat{x}(k + 1) - \tilde{x}(k + 1))$. -/
  disturbance_succ : ∀ k, d_hat (k + 1) = d_hat k + (x_hat (k + 1) - x_tilde (k + 1))

/-- Lifted-space MPC state prediction in $\mathbb{R}^{M+1}$ using time-varying prediction inputs
$u(k + i)$: $z(k + i + 1) = \widehat{K}_{u(k + i)} z(k + i) + \hat{d}_{\mathrm{lift}}(k)$. -/
noncomputable def liftedPredictedState {m M : ℕ}
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (z_init d_lift : EuclideanSpace ℝ (Fin (M + 1)))
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin (M + 1))
  | 0 => z_init
  | i + 1 =>
    (K_hat (u_seq i)).toEuclideanLin (liftedPredictedState K_hat z_init d_lift u_seq i) + d_lift

/-- Initial state of `liftedPredictedState`. -/
@[simp, grind =]
theorem liftedPredictedState_zero {m M : ℕ}
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (z_init d_lift : EuclideanSpace ℝ (Fin (M + 1)))
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    liftedPredictedState K_hat z_init d_lift u_seq 0 = z_init := by
  rfl

/-- Recursive step of `liftedPredictedState`. -/
@[simp, grind =]
theorem liftedPredictedState_succ {m M : ℕ}
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (z_init d_lift : EuclideanSpace ℝ (Fin (M + 1)))
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    liftedPredictedState K_hat z_init d_lift u_seq (i + 1) =
      (K_hat (u_seq i)).toEuclideanLin (liftedPredictedState K_hat z_init d_lift u_seq i) +
        d_lift := by
  rfl

/-- Literal frozen-control lifted prediction formula from Remark 2 (line 308):
$z(k + i + 1) = \widehat{K}_{u(k)} z(k + i) + \hat{d}_{\mathrm{lift}}(k)$. -/
noncomputable def liftedFrozenControlPredictedState {m M : ℕ}
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (z_init d_lift : EuclideanSpace ℝ (Fin (M + 1))) (u₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin (M + 1))
  | 0 => z_init
  | i + 1 =>
    (K_hat u₀).toEuclideanLin (liftedFrozenControlPredictedState K_hat z_init d_lift u₀ i) +
      d_lift

/-- Initial step of `liftedFrozenControlPredictedState`. -/
@[simp, grind =]
theorem liftedFrozenControlPredictedState_zero {m M : ℕ}
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (z_init d_lift : EuclideanSpace ℝ (Fin (M + 1))) (u₀ : EuclideanSpace ℝ (Fin m)) :
    liftedFrozenControlPredictedState K_hat z_init d_lift u₀ 0 = z_init := by
  rfl

/-- Recursive step of `liftedFrozenControlPredictedState`. -/
@[simp, grind =]
theorem liftedFrozenControlPredictedState_succ {m M : ℕ}
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (z_init d_lift : EuclideanSpace ℝ (Fin (M + 1))) (u₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    liftedFrozenControlPredictedState K_hat z_init d_lift u₀ (i + 1) =
      (K_hat u₀).toEuclideanLin (liftedFrozenControlPredictedState K_hat z_init d_lift u₀ i) +
        d_lift := by
  rfl

/-- Lifted-space disturbance estimate $\hat{d}_{\mathrm{lift}}(k) \in \mathbb{R}^{M+1}$
(Remark 2, line 310). -/
noncomputable def liftedObserverDisturbance {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin (M + 1))
  | 0 => d_lift₀
  | k + 1 =>
    liftedObserverDisturbance Ψ K_hat d_lift₀ x u k +
      (Ψ (x (k + 1)) -
        ((K_hat (u k)).toEuclideanLin (Ψ (x k)) +
          liftedObserverDisturbance Ψ K_hat d_lift₀ x u k))

/-- Initial step of `liftedObserverDisturbance`. -/
@[simp, grind =]
theorem liftedObserverDisturbance_zero {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    liftedObserverDisturbance Ψ K_hat d_lift₀ x u 0 = d_lift₀ := by
  rfl

/-- Recursive unfolding of `liftedObserverDisturbance` at $k + 1$. -/
theorem liftedObserverDisturbance_succ_raw {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    liftedObserverDisturbance Ψ K_hat d_lift₀ x u (k + 1) =
      liftedObserverDisturbance Ψ K_hat d_lift₀ x u k +
        (Ψ (x (k + 1)) -
          ((K_hat (u k)).toEuclideanLin (Ψ (x k)) +
            liftedObserverDisturbance Ψ K_hat d_lift₀ x u k)) := by
  rfl

/-- Lifted-space one-step observer prediction $\tilde{z}(k) \in \mathbb{R}^{M+1}$ (Remark 2). -/
noncomputable def liftedObserverPrediction {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin (M + 1))
  | 0 => Ψ (x 0)
  | k + 1 =>
    (K_hat (u k)).toEuclideanLin (Ψ (x k)) + liftedObserverDisturbance Ψ K_hat d_lift₀ x u k

/-- Initial step of `liftedObserverPrediction`. -/
@[simp, grind =]
theorem liftedObserverPrediction_zero {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    liftedObserverPrediction Ψ K_hat d_lift₀ x u 0 = Ψ (x 0) := by
  rfl

/-- Recursive step of `liftedObserverPrediction`. -/
@[simp, grind =]
theorem liftedObserverPrediction_succ {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    liftedObserverPrediction Ψ K_hat d_lift₀ x u (k + 1) =
      (K_hat (u k)).toEuclideanLin (Ψ (x k)) + liftedObserverDisturbance Ψ K_hat d_lift₀ x u k := by
  rfl

/-- Relational specification of a lifted-space observer sequence $(\tilde{z}, \hat{z},
\hat{d}_{\mathrm{lift}})$ in $\mathbb{R}^{M+1}$ (Remark 2, line 310). -/
structure IsLiftedObserverSequence {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (z_tilde z_hat d_lift : ℕ → EuclideanSpace ℝ (Fin (M + 1))) : Prop where
  /-- One-step lifted prediction: $\tilde{z}(k+1) = \widehat{K}_{u(k)}\hat{z}(k) +
  \hat{d}_{\mathrm{lift}}(k)$. -/
  prediction_succ : ∀ k, z_tilde (k + 1) = (K_hat (u k)).toEuclideanLin (z_hat k) + d_lift k
  /-- Lifted state measurement: $\hat{z}(k) = \Psi(x(k))$. -/
  memory_eq : ∀ k, z_hat k = Ψ (x k)
  /-- Lifted disturbance update: $\hat{d}_{\mathrm{lift}}(k+1) = \hat{d}_{\mathrm{lift}}(k) +
  (\hat{z}(k+1) - \tilde{z}(k+1))$. -/
  disturbance_succ : ∀ k, d_lift (k + 1) = d_lift k + (z_hat (k + 1) - z_tilde (k + 1))

/-- Disturbance-augmented surrogate transition map
$(x, u) \mapsto \widehat{F}(x, u) + \hat{d}$. -/
def augmentedSurrogate {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d_hat x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  F_hat x u + d_hat

/-- Unfolding definition of `augmentedSurrogate`. -/
theorem augmentedSurrogate_def {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d_hat x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    augmentedSurrogate F_hat d_hat x u = F_hat x u + d_hat := by
  rfl

/-- Componentwise evaluation of `augmentedSurrogate`. -/
@[simp, grind =]
theorem augmentedSurrogate_apply {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d_hat x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    augmentedSurrogate F_hat d_hat x u i = F_hat x u i + d_hat i := by
  rfl

/-- Predicted state sequence $x(k + i)$ along the MPC horizon starting from $x_{\mathrm{init}}$
with constant disturbance estimate $\hat{d}$ (eq. (7)). -/
def mpcPredictedState {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat : EuclideanSpace ℝ (Fin n)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x_init
  | i + 1 => F_hat (mpcPredictedState F_hat x_init d_hat u_seq i) (u_seq i) + d_hat

/-- Initial predicted state `mpcPredictedState ... 0 = x_init`. -/
@[simp, grind =]
theorem mpcPredictedState_zero {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat : EuclideanSpace ℝ (Fin n)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    mpcPredictedState F_hat x_init d_hat u_seq 0 = x_init := by
  rfl

/-- Recursive step of `mpcPredictedState` at $i + 1$. -/
@[simp, grind =]
theorem mpcPredictedState_succ {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat : EuclideanSpace ℝ (Fin n)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    mpcPredictedState F_hat x_init d_hat u_seq (i + 1) =
      F_hat (mpcPredictedState F_hat x_init d_hat u_seq i) (u_seq i) + d_hat := by
  rfl

/-- Finite-horizon offset-free MPC objective over horizon $N$:
$\sum_{i=0}^{N-1} \ell(x(k+i) - \bar{x}, u(k+i) - \bar{u})$ (eq. (7)). -/
def mpcObjective {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i ∈ Finset.range N,
    ℓ (mpcPredictedState F_hat x_init d_hat u_seq i - x_bar) (u_seq i - u_bar)

/-- Unfolding definition of `mpcObjective`. -/
theorem mpcObjective_def {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_seq =
      ∑ i ∈ Finset.range N,
        ℓ (mpcPredictedState F_hat x_init d_hat u_seq i - x_bar) (u_seq i - u_bar) := by
  rfl

/-- Control sequence admissibility over $[0 : N - 1]$ with respect to $\mathbb{U}$. -/
def IsAdmissibleControlSeq {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i < N, u_seq i ∈ U

/-- Unfolding definition of `IsAdmissibleControlSeq`. -/
theorem isAdmissibleControlSeq_def {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleControlSeq U N u_seq = ∀ i < N, u_seq i ∈ U := by
  rfl

/-- Equivalence characterization of `IsAdmissibleControlSeq`. -/
@[simp, grind =]
theorem isAdmissibleControlSeq_iff {m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleControlSeq U N u_seq ↔ ∀ i < N, u_seq i ∈ U := by
  rfl

/-- Optimality of a control sequence $u^*$ for the finite-horizon offset-free MPC problem
(eq. (7)). -/
def IsOptimalMPCSeq {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_star : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAdmissibleControlSeq U N u_star ∧
    ∀ u_seq, IsAdmissibleControlSeq U N u_seq →
      mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_star ≤
        mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_seq

/-- Unfolding definition of `IsOptimalMPCSeq`. -/
theorem isOptimalMPCSeq_def {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_star : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalMPCSeq ℓ F_hat U N x_init d_hat x_bar u_bar u_star =
      (IsAdmissibleControlSeq U N u_star ∧
        ∀ u_seq, IsAdmissibleControlSeq U N u_seq →
          mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_star ≤
            mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_seq) := by
  rfl

/-- Equivalence characterization of `IsOptimalMPCSeq`. -/
@[simp, grind =]
theorem isOptimalMPCSeq_iff {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_star : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalMPCSeq ℓ F_hat U N x_init d_hat x_bar u_bar u_star ↔
      IsAdmissibleControlSeq U N u_star ∧
        ∀ u_seq, IsAdmissibleControlSeq U N u_seq →
          mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_star ≤
            mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_seq := by
  rfl

/-- Feasibility for the steady-state reference calculator (Section 4.2, eq. (8b)–(8d)). -/
structure IsReferenceFeasible {n m p : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (y_bar : EuclideanSpace ℝ (Fin p))
    (d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Augmented steady-state equation: $\bar{x} = \widehat{F}(\bar{x}, \bar{u}) + \hat{d}$. -/
  steady_state : x_bar = F_hat x_bar u_bar + d_hat
  /-- Controlled output matches setpoint: $r(\bar{x}) = \bar{y}_\mathrm{c}$. -/
  output_eq : r x_bar = y_bar
  /-- Control admissibility: $\bar{u} \in \mathbb{U}$. -/
  control_mem : u_bar ∈ U

/-- Optimality of a steady-state reference $(\bar{x}, \bar{u})$ for eq. (8). -/
def IsOptimalReference {n m p : ℕ}
    (ℓ_r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (y_bar : EuclideanSpace ℝ (Fin p))
    (d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsReferenceFeasible F_hat r U y_bar d_hat x_bar u_bar ∧
    ∀ x' u', IsReferenceFeasible F_hat r U y_bar d_hat x' u' →
      ℓ_r x_bar u_bar ≤ ℓ_r x' u'

/-- Unfolding definition of `IsOptimalReference`. -/
theorem isOptimalReference_def {n m p : ℕ}
    (ℓ_r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (y_bar : EuclideanSpace ℝ (Fin p))
    (d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) :
    IsOptimalReference ℓ_r F_hat r U y_bar d_hat x_bar u_bar =
      (IsReferenceFeasible F_hat r U y_bar d_hat x_bar u_bar ∧
        ∀ x' u', IsReferenceFeasible F_hat r U y_bar d_hat x' u' →
          ℓ_r x_bar u_bar ≤ ℓ_r x' u') := by
  rfl

/-- Equivalence characterization of `IsOptimalReference`. -/
@[simp, grind =]
theorem isOptimalReference_iff {n m p : ℕ}
    (ℓ_r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (y_bar : EuclideanSpace ℝ (Fin p))
    (d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) :
    IsOptimalReference ℓ_r F_hat r U y_bar d_hat x_bar u_bar ↔
      IsReferenceFeasible F_hat r U y_bar d_hat x_bar u_bar ∧
        ∀ x' u', IsReferenceFeasible F_hat r U y_bar d_hat x' u' →
          ℓ_r x_bar u_bar ≤ ℓ_r x' u' := by
  rfl

/-- Closed-loop execution specification of Algorithm 1 (Offset-free MPC, lines 344–359).
The horizon satisfies $1 \le N$ so that $u^*_k(0)$ belongs to $[0 : N - 1]$. -/
structure IsOffsetFreeMPCClosedLoop {n m p : ℕ}
    (F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ℓ ℓ_r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ) (y_bar : EuclideanSpace ℝ (Fin p))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (x_tilde x_hat d_hat x_bar : ℕ → EuclideanSpace ℝ (Fin n))
    (u_bar : ℕ → EuclideanSpace ℝ (Fin m))
    (u_star : ℕ → ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Nonempty prediction horizon $1 \le N$. -/
  horizon_pos : 1 ≤ N
  /-- Initialization: $\hat{d}(0) = 0$. -/
  init_disturbance : d_hat 0 = 0
  /-- True plant trajectory: $x(k + 1) = F(x(k), u(k))$. -/
  system_trajectory : IsSystemTrajectory F x u
  /-- Step (2): $(\bar{x}(k), \bar{u}(k))$ solves the reference calculator (eq. (8)). -/
  reference_optimal :
    ∀ k, IsOptimalReference ℓ_r F_hat r U y_bar (d_hat k) (x_bar k) (u_bar k)
  /-- Step (3): $u^*_k$ is optimal for the $N$-step MPC problem (eq. (7)). -/
  mpc_optimal :
    ∀ k, IsOptimalMPCSeq ℓ F_hat U N (x k) (d_hat k) (x_bar k) (u_bar k) (u_star k)
  /-- Step (4): receding-horizon feedback law $u(k) = u^*_k(0)$. -/
  feedback_law : ∀ k, u k = u_star k 0
  /-- Step (5): disturbance observer updates $(\tilde{x}, \hat{x}, \hat{d})$ via eq. (6). -/
  observer_seq : IsObserverSequence F_hat x u x_tilde x_hat d_hat

end Papers.arxiv_2504_10954

end
