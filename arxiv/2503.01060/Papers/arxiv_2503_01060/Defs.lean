module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Analysis.AbstractConvexity.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions for Inexact Linearized ADMM (`arXiv:2503.01060v1`)

Core problem formulation, linearizations, augmented Lagrangian, Lyapunov function, stationarity
and constraint qualification predicates, standing smoothness and normal-cone assumptions, and
the inexact linearized ADMM (iL-ADMM) iteration specification for the structured nonsmooth
nonconvex optimization problem with nonlinear equality constraints.

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem`: structured two-block problem
  `min_{x ∈ ℝ^n, y ∈ Y ⊆ ℝ^p} f(x) + g(x) + h(y)` s.t. `F(x) + G y = 0`.
- `Papers.arxiv_2503_01060.PrimalDualSpace`, `Papers.arxiv_2503_01060.LyapunovSpace`:
  Euclidean `L²` product spaces for `(x, y, λ)` and `(x, y, λ, ȳ, γ)`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.psiRho`, `augLag`, `linAugLag`,
  `lyapunovFun`: smooth coupling term `ψ_ρ`, augmented Lagrangian `L_ρ`, linearized augmented
  Lagrangian `L̄_ρ`, and Lyapunov merit function `P`.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.IsFeasible`, `IsKKTPoint`, `IsEpsKKTPoint`,
  `SatisfiesCQ`: feasibility, KKT / `ε`-KKT stationarity, and constraint qualification.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.SatisfiesSmoothAssump`,
  `Papers.arxiv_2503_01060.HasLipschitzNormalCone`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.HasUniformTransversality`: smoothness,
  Lipschitz normal-cone mapping, and uniform normal-cone transversality predicates.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.IsILADMMSeq`: iL-ADMM iterate sequence.

## Source correspondence

Formalizes Section 1 (`eq1`), Section 2 (`firstorder`, `regularity_def`, `assump2`, `normal1`,
`normal2`, `assum_lips`, `def2`), Section 3 (`alg1`, `inexactness`, `eq_assu`, `eq_assu1`,
`assum:bounded_iter`, `optimal`), and the Lyapunov potential (`P`, `lyapunov_function`) of
`arXiv:2503.01060v1` (`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open scoped RealInnerProductSpace

public section

/-- Euclidean `L²` product space for primal-dual triples `(x, y, λ) ∈ ℝ^n × ℝ^p × ℝ^m`,
carrying the Euclidean norm `‖(x, y, λ)‖² = ‖x‖² + ‖y‖² + ‖λ‖²`. -/
abbrev PrimalDualSpace (n p m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))

/-- Euclidean `L²` product space for Lyapunov tuples `(x, y, λ, ȳ, γ)` carrying the
Euclidean norm `‖((x, y, λ), (ȳ, γ))‖² = ‖x‖² + ‖y‖² + ‖λ‖² + ‖ȳ‖² + |γ|²`. -/
abbrev LyapunovSpace (n p m : ℕ) : Type :=
  WithLp 2 (PrimalDualSpace n p m × WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))

/-- Construct a primal-dual point `(x, y, λ)` in `PrimalDualSpace n p m`. -/
@[expose] def pdMk {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin m)) : PrimalDualSpace n p m :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, lam))

/-- First primal component `x` of a point in `PrimalDualSpace n p m`. -/
@[expose] def pdX {n p m : ℕ} (z : PrimalDualSpace n p m) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.ofLp z).1

/-- Second primal component `y` of a point in `PrimalDualSpace n p m`. -/
@[expose] def pdY {n p m : ℕ} (z : PrimalDualSpace n p m) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.ofLp (WithLp.ofLp z).2).1

/-- Dual multiplier component `λ` of a point in `PrimalDualSpace n p m`. -/
@[expose] def pdLam {n p m : ℕ} (z : PrimalDualSpace n p m) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.ofLp (WithLp.ofLp z).2).2

/-- Definitional unfolding of `pdMk`. -/
theorem pdMk_def {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin m)) :
    pdMk x y lam = WithLp.toLp 2 (x, WithLp.toLp 2 (y, lam)) := by rfl

@[simp] theorem pdX_pdMk {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdX (pdMk x y lam) = x := by rfl

@[simp] theorem pdY_pdMk {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdY (pdMk x y lam) = y := by rfl

@[simp] theorem pdLam_pdMk {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdLam (pdMk x y lam) = lam := by rfl

@[simp] theorem pdMk_eta {n p m : ℕ} (z : PrimalDualSpace n p m) :
    pdMk (pdX z) (pdY z) (pdLam z) = z := by rfl

/-- Extensionality for `PrimalDualSpace n p m` via its three coordinate projections. -/
theorem pd_ext {n p m : ℕ} {z₁ z₂ : PrimalDualSpace n p m}
    (hx : pdX z₁ = pdX z₂) (hy : pdY z₁ = pdY z₂) (hl : pdLam z₁ = pdLam z₂) :
    z₁ = z₂ := by
  rw [← pdMk_eta z₁, ← pdMk_eta z₂, hx, hy, hl]

@[simp] theorem pdX_sub {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m) :
    pdX (z₁ - z₂) = pdX z₁ - pdX z₂ := by rfl

@[simp] theorem pdY_sub {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m) :
    pdY (z₁ - z₂) = pdY z₁ - pdY z₂ := by rfl

@[simp] theorem pdLam_sub {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m) :
    pdLam (z₁ - z₂) = pdLam z₁ - pdLam z₂ := by rfl

@[simp] theorem pdX_add {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m) :
    pdX (z₁ + z₂) = pdX z₁ + pdX z₂ := by rfl

@[simp] theorem pdY_add {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m) :
    pdY (z₁ + z₂) = pdY z₁ + pdY z₂ := by rfl

@[simp] theorem pdLam_add {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m) :
    pdLam (z₁ + z₂) = pdLam z₁ + pdLam z₂ := by rfl

@[simp] theorem pdMk_sub_pdMk {n p m : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin p))
    (l₁ l₂ : EuclideanSpace ℝ (Fin m)) :
    pdMk x₁ y₁ l₁ - pdMk x₂ y₂ l₂ = pdMk (x₁ - x₂) (y₁ - y₂) (l₁ - l₂) := by rfl

@[simp] theorem pdMk_add_pdMk {n p m : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin p))
    (l₁ l₂ : EuclideanSpace ℝ (Fin m)) :
    pdMk x₁ y₁ l₁ + pdMk x₂ y₂ l₂ = pdMk (x₁ + x₂) (y₁ + y₂) (l₁ + l₂) := by rfl

@[simp] theorem pdMk_zero {n p m : ℕ} :
    pdMk (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin p))
      (0 : EuclideanSpace ℝ (Fin m)) = 0 := by rfl

/-- Squared Euclidean norm on `PrimalDualSpace n p m`. -/
theorem norm_pdMk_sq {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    ‖pdMk x y lam‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖lam‖ ^ 2 := by
  rw [pdMk_def, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.prod_norm_sq_eq_of_L2, add_assoc]
  rfl

/-- Squared Euclidean norm of any point in `PrimalDualSpace n p m` in terms of coordinates. -/
theorem norm_pd_sq {n p m : ℕ} (z : PrimalDualSpace n p m) :
    ‖z‖ ^ 2 = ‖pdX z‖ ^ 2 + ‖pdY z‖ ^ 2 + ‖pdLam z‖ ^ 2 := by
  simpa using norm_pdMk_sq (pdX z) (pdY z) (pdLam z)

/-- Upper bound on the Euclidean norm of `pdMk x y lam` by the sum of component norms. -/
theorem norm_pdMk_le_add {n p m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    ‖pdMk x y lam‖ ≤ ‖x‖ + ‖y‖ + ‖lam‖ := by
  have hsq : ‖pdMk x y lam‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖lam‖) ^ 2 := by
    rw [norm_pdMk_sq]
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    have hy : 0 ≤ ‖y‖ := norm_nonneg y
    have hl : 0 ≤ ‖lam‖ := norm_nonneg lam
    nlinarith
  have hnonneg : 0 ≤ ‖x‖ + ‖y‖ + ‖lam‖ := by positivity
  nlinarith [norm_nonneg (pdMk x y lam)]

/-- First primal component norm bound on `PrimalDualSpace n p m`. -/
theorem norm_pdX_le {n p m : ℕ} (z : PrimalDualSpace n p m) : ‖pdX z‖ ≤ ‖z‖ := by
  have h := norm_pd_sq z
  nlinarith [norm_nonneg z, norm_nonneg (pdX z), sq_nonneg ‖pdY z‖, sq_nonneg ‖pdLam z‖]

/-- Second primal component norm bound on `PrimalDualSpace n p m`. -/
theorem norm_pdY_le {n p m : ℕ} (z : PrimalDualSpace n p m) : ‖pdY z‖ ≤ ‖z‖ := by
  have h := norm_pd_sq z
  nlinarith [norm_nonneg z, norm_nonneg (pdY z), sq_nonneg ‖pdX z‖, sq_nonneg ‖pdLam z‖]

/-- Dual multiplier component norm bound on `PrimalDualSpace n p m`. -/
theorem norm_pdLam_le {n p m : ℕ} (z : PrimalDualSpace n p m) : ‖pdLam z‖ ≤ ‖z‖ := by
  have h := norm_pd_sq z
  nlinarith [norm_nonneg z, norm_nonneg (pdLam z), sq_nonneg ‖pdX z‖, sq_nonneg ‖pdY z‖]

/-- Inner product formula on `PrimalDualSpace n p m`. -/
theorem inner_pdMk {n p m : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin p))
    (l₁ l₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪pdMk x₁ y₁ l₁, pdMk x₂ y₂ l₂⟫ = ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫ + ⟪l₁, l₂⟫ := by
  rw [pdMk_def, pdMk_def, WithLp.prod_inner_apply]
  simp only [WithLp.prod_inner_apply, add_assoc]

/-- Construct a Lyapunov-space tuple `(z, ȳ, γ)` in `LyapunovSpace n p m`. -/
@[expose] def lyapMk {n p m : ℕ} (z : PrimalDualSpace n p m) (yBar : EuclideanSpace ℝ (Fin p))
    (gamma : ℝ) : LyapunovSpace n p m :=
  WithLp.toLp 2 (z, WithLp.toLp 2 (yBar, gamma))

/-- Primal-dual component `z = (x, y, λ)` of a point in `LyapunovSpace n p m`. -/
@[expose] def lyapZ {n p m : ℕ} (u : LyapunovSpace n p m) : PrimalDualSpace n p m :=
  (WithLp.ofLp u).1

/-- Previous-iterate component `ȳ` of a point in `LyapunovSpace n p m`. -/
@[expose] def lyapYBar {n p m : ℕ} (u : LyapunovSpace n p m) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.ofLp (WithLp.ofLp u).2).1

/-- Dynamic weight component `γ` of a point in `LyapunovSpace n p m`. -/
@[expose] def lyapGamma {n p m : ℕ} (u : LyapunovSpace n p m) : ℝ :=
  (WithLp.ofLp (WithLp.ofLp u).2).2

/-- Definitional unfolding of `lyapMk`. -/
theorem lyapMk_def {n p m : ℕ} (z : PrimalDualSpace n p m)
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    lyapMk z yBar gamma = WithLp.toLp 2 (z, WithLp.toLp 2 (yBar, gamma)) := by rfl

@[simp] theorem lyapZ_lyapMk {n p m : ℕ} (z : PrimalDualSpace n p m)
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    lyapZ (lyapMk z yBar gamma) = z := by rfl

@[simp] theorem lyapYBar_lyapMk {n p m : ℕ} (z : PrimalDualSpace n p m)
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    lyapYBar (lyapMk z yBar gamma) = yBar := by rfl

@[simp] theorem lyapGamma_lyapMk {n p m : ℕ} (z : PrimalDualSpace n p m)
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    lyapGamma (lyapMk z yBar gamma) = gamma := by rfl

@[simp] theorem lyapMk_eta {n p m : ℕ} (u : LyapunovSpace n p m) :
    lyapMk (lyapZ u) (lyapYBar u) (lyapGamma u) = u := by rfl

@[simp] theorem lyapMk_zero {n p m : ℕ} :
    lyapMk (0 : PrimalDualSpace n p m) (0 : EuclideanSpace ℝ (Fin p)) (0 : ℝ) = 0 := by rfl

/-- Extensionality for `LyapunovSpace n p m` via its three coordinate projections. -/
theorem lyap_ext {n p m : ℕ} {u₁ u₂ : LyapunovSpace n p m}
    (hz : lyapZ u₁ = lyapZ u₂) (hy : lyapYBar u₁ = lyapYBar u₂)
    (hg : lyapGamma u₁ = lyapGamma u₂) : u₁ = u₂ := by
  rw [← lyapMk_eta u₁, ← lyapMk_eta u₂, hz, hy, hg]

/-- Squared Euclidean norm on `LyapunovSpace n p m`. -/
theorem norm_lyapMk_sq {n p m : ℕ} (z : PrimalDualSpace n p m)
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    ‖lyapMk z yBar gamma‖ ^ 2 = ‖z‖ ^ 2 + ‖yBar‖ ^ 2 + ‖gamma‖ ^ 2 := by
  rw [lyapMk_def, WithLp.prod_norm_sq_eq_of_L2]
  have h2 : ‖WithLp.toLp 2 (yBar, gamma)‖ ^ 2 = ‖yBar‖ ^ 2 + ‖gamma‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  change ‖z‖ ^ 2 + ‖WithLp.toLp 2 (yBar, gamma)‖ ^ 2 = ‖z‖ ^ 2 + ‖yBar‖ ^ 2 + ‖gamma‖ ^ 2
  rw [h2, add_assoc]

/-- Upper bound on the Euclidean norm of `lyapMk z yBar gamma` by the sum of component norms. -/
theorem norm_lyapMk_le_add {n p m : ℕ} (z : PrimalDualSpace n p m)
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    ‖lyapMk z yBar gamma‖ ≤ ‖z‖ + ‖yBar‖ + |gamma| := by
  have hsq : ‖lyapMk z yBar gamma‖ ^ 2 ≤ (‖z‖ + ‖yBar‖ + |gamma|) ^ 2 := by
    rw [norm_lyapMk_sq, Real.norm_eq_abs]
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    have hy : 0 ≤ ‖yBar‖ := norm_nonneg yBar
    have hg : 0 ≤ |gamma| := abs_nonneg gamma
    nlinarith
  have hnonneg : 0 ≤ ‖z‖ + ‖yBar‖ + |gamma| := by positivity
  nlinarith [norm_nonneg (lyapMk z yBar gamma)]

/-- Inner product formula on `LyapunovSpace n p m`. -/
theorem inner_lyapMk {n p m : ℕ} (z₁ z₂ : PrimalDualSpace n p m)
    (y₁ y₂ : EuclideanSpace ℝ (Fin p)) (g₁ g₂ : ℝ) :
    ⟪lyapMk z₁ y₁ g₁, lyapMk z₂ y₂ g₂⟫ = ⟪z₁, z₂⟫ + ⟪y₁, y₂⟫ + g₁ * g₂ := by
  rw [lyapMk_def, lyapMk_def, WithLp.prod_inner_apply]
  change ⟪z₁, z₂⟫ + ⟪WithLp.toLp 2 (y₁, g₁), WithLp.toLp 2 (y₂, g₂)⟫ =
    ⟪z₁, z₂⟫ + ⟪y₁, y₂⟫ + g₁ * g₂
  rw [WithLp.prod_inner_apply]
  change ⟪z₁, z₂⟫ + (⟪y₁, y₂⟫ + ⟪g₁, g₂⟫) = ⟪z₁, z₂⟫ + ⟪y₁, y₂⟫ + g₁ * g₂
  rw [RCLike.inner_apply, conj_trivial, mul_comm g₂ g₁, add_assoc]

/-- The continuous linear map induced by a real matrix `A : Matrix (Fin m) (Fin p) ℝ`
between Euclidean spaces. -/
noncomputable def matrixCLM {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `matrixCLM`. -/
theorem matrixCLM_def {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    matrixCLM A = A.toEuclideanLin.toContinuousLinearMap := by rfl

@[simp] theorem matrixCLM_apply {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    matrixCLM A y = A.toEuclideanLin y := by rfl

/-- The Hilbert-space adjoint of `matrixCLM A` equals `matrixCLM A.transpose`. -/
theorem adjoint_matrixCLM {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    ContinuousLinearMap.adjoint (matrixCLM A) = matrixCLM A.transpose := by
  apply ContinuousLinearMap.ext
  intro lam
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, matrixCLM_apply, matrixCLM_apply]
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have hct : A.conjTranspose = A.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hct] at h
  rw [h, LinearMap.adjoint_inner_right]

/-- First-order linearization `l_φ(x; x̄) = φ(x̄) + ⟨∇φ(x̄), x - x̄⟩` of a scalar function. -/
noncomputable def linearizeScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x xBar : E) : ℝ :=
  φ xBar + ⟪gradient φ xBar, x - xBar⟫

/-- Definitional unfolding of `linearizeScalar`. -/
theorem linearizeScalar_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x xBar : E) :
    linearizeScalar φ x xBar = φ xBar + ⟪gradient φ xBar, x - xBar⟫ := by rfl

@[simp] theorem linearizeScalar_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (xBar : E) :
    linearizeScalar φ xBar xBar = φ xBar := by
  simp [linearizeScalar_def]

/-- First-order linearization `l_F(x; x̄) = F(x̄) + ∇F(x̄)(x - x̄)` of a vector map. -/
noncomputable def linearizeMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (F : E₁ → E₂) (x xBar : E₁) : E₂ :=
  F xBar + fderiv ℝ F xBar (x - xBar)

/-- Definitional unfolding of `linearizeMap`. -/
theorem linearizeMap_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (F : E₁ → E₂) (x xBar : E₁) :
    linearizeMap F x xBar = F xBar + fderiv ℝ F xBar (x - xBar) := by rfl

@[simp] theorem linearizeMap_self {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (F : E₁ → E₂) (xBar : E₁) :
    linearizeMap F xBar xBar = F xBar := by
  simp [linearizeMap_def]

/-- Structured two-block nonsmooth nonconvex optimization problem with nonlinear equality
constraints:
$$\min_{x \in \mathbb{R}^n,\, y \in \mathcal{Y} \subseteq \mathbb{R}^p} f(x) + g(x) + h(y)
\quad \text{s.t.} \quad F(x) + G y = 0.$$ -/
@[ext]
structure ConstrainedOptProblem (n p m : ℕ) where
  /-- Smooth first-block objective `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonsmooth possibly nonconvex first-block objective `g : ℝ^n → EReal`. -/
  g : EuclideanSpace ℝ (Fin n) → EReal
  /-- Smooth second-block objective `h : ℝ^p → ℝ`. -/
  h : EuclideanSpace ℝ (Fin p) → ℝ
  /-- Nonlinear equality constraint map `F : ℝ^n → ℝ^m`. -/
  F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Linear coupling matrix `G ∈ ℝ^{m × p}`. -/
  G : Matrix (Fin m) (Fin p) ℝ
  /-- Constraint set `Y ⊆ ℝ^p` for the second primal block. -/
  Y : Set (EuclideanSpace ℝ (Fin p))

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-- Full objective value `f(x) + g(x) + h(y)` as an extended real number. -/
noncomputable def objVal (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) : EReal :=
  ((P.f x + P.h y : ℝ) : EReal) + P.g x

/-- Definitional unfolding of `objVal`. -/
theorem objVal_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    P.objVal x y = ((P.f x + P.h y : ℝ) : EReal) + P.g x := by rfl

/-- Constraint residual `F(x) + G y`. -/
noncomputable def residual (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin m) :=
  P.F x + matrixCLM P.G y

/-- Definitional unfolding of `residual`. -/
theorem residual_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    P.residual x y = P.F x + matrixCLM P.G y := by rfl

/-- Smooth coupling term
`ψ_ρ(x, y, λ) = f(x) + ⟨λ, F(x) + G y⟩ + (ρ/2) ‖F(x) + G y‖²`. -/
noncomputable def psiRho (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f x + ⟪lam, P.residual x y⟫ + ρ / 2 * ‖P.residual x y‖ ^ 2

/-- Definitional unfolding of `psiRho`. -/
theorem psiRho_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    P.psiRho ρ x y lam =
      P.f x + ⟪lam, P.residual x y⟫ + ρ / 2 * ‖P.residual x y‖ ^ 2 := by rfl

/-- Explicit partial gradient of `ψ_ρ` with respect to `x`:
`∇_x ψ_ρ(x, y, λ) = ∇f(x) + ∇F(x)ᵀ (λ + ρ (F(x) + G y))`. -/
noncomputable def gradXPsiRho (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient P.f x +
    ContinuousLinearMap.adjoint (fderiv ℝ P.F x) (lam + ρ • P.residual x y)

/-- Definitional unfolding of `gradXPsiRho`. -/
theorem gradXPsiRho_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    P.gradXPsiRho ρ x y lam =
      gradient P.f x +
        ContinuousLinearMap.adjoint (fderiv ℝ P.F x) (lam + ρ • P.residual x y) := by rfl

/-- Explicit partial gradient of `ψ_ρ` with respect to `y`:
`∇_y ψ_ρ(x, y, λ) = Gᵀ (λ + ρ (F(x) + G y))`. -/
noncomputable def gradYPsiRho (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin p) :=
  matrixCLM P.G.transpose (lam + ρ • P.residual x y)

/-- Definitional unfolding of `gradYPsiRho`. -/
theorem gradYPsiRho_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    P.gradYPsiRho ρ x y lam = matrixCLM P.G.transpose (lam + ρ • P.residual x y) := by rfl

/-- First-order linearization of `ψ_ρ(·, ȳ, λ̄)` around `x̄`:
`l_{ψ_ρ}(x, ȳ, λ̄; x̄) = ψ_ρ(x̄, ȳ, λ̄) + ⟨∇_x ψ_ρ(x̄, ȳ, λ̄), x - x̄⟩`. -/
noncomputable def linearizePsi (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin p)) (lamBar : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.psiRho ρ xBar yBar lamBar + ⟪P.gradXPsiRho ρ xBar yBar lamBar, x - xBar⟫

/-- Definitional unfolding of `linearizePsi`. -/
theorem linearizePsi_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin p)) (lamBar : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.linearizePsi ρ x yBar lamBar xBar =
      P.psiRho ρ xBar yBar lamBar + ⟪P.gradXPsiRho ρ xBar yBar lamBar, x - xBar⟫ := by rfl

@[simp] theorem linearizePsi_self (ρ : ℝ) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin p)) (lamBar : EuclideanSpace ℝ (Fin m)) :
    P.linearizePsi ρ xBar yBar lamBar xBar = P.psiRho ρ xBar yBar lamBar := by
  simp [linearizePsi_def]

/-- Extended-real augmented Lagrangian including the indicator of `Y`:
`L_ρ(x, y, λ) = g(x) + δ_Y(y) + h(y) + ψ_ρ(x, y, λ)`. -/
noncomputable def augLag (ρ : ℝ) (z : PrimalDualSpace n p m) : EReal :=
  P.g (pdX z) + VariationalAnalysis.charIndicator P.Y (pdY z) +
    ((P.h (pdY z) + P.psiRho ρ (pdX z) (pdY z) (pdLam z) : ℝ) : EReal)

/-- Definitional unfolding of `augLag`. -/
theorem augLag_def (ρ : ℝ) (z : PrimalDualSpace n p m) :
    P.augLag ρ z =
      P.g (pdX z) + VariationalAnalysis.charIndicator P.Y (pdY z) +
        ((P.h (pdY z) + P.psiRho ρ (pdX z) (pdY z) (pdLam z) : ℝ) : EReal) := by rfl

/-- Real-valued augmented Lagrangian evaluated on `dom g × Y`:
`L_ρ^{real}(x, y, λ) = (g(x)).toReal + h(y) + ψ_ρ(x, y, λ)`. -/
noncomputable def augLagReal (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (P.g x).toReal + P.h y + P.psiRho ρ x y lam

/-- Definitional unfolding of `augLagReal`. -/
theorem augLagReal_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m)) :
    P.augLagReal ρ x y lam = (P.g x).toReal + P.h y + P.psiRho ρ x y lam := by rfl

/-- On `dom g × Y`, `augLag` coerces cleanly from `augLagReal`. -/
theorem augLag_eq_coe_augLagReal (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} (lam : EuclideanSpace ℝ (Fin m))
    (hx : x ∈ Convex.effectiveDomain P.g) (hy : y ∈ P.Y) :
    P.augLag ρ (pdMk x y lam) = (P.augLagReal ρ x y lam : EReal) := by
  have hg : P.g x = ((P.g x).toReal : EReal) := (EReal.coe_toReal hx.2 hx.1).symm
  rw [augLag_def, augLagReal_def, pdX_pdMk, pdY_pdMk, pdLam_pdMk,
    VariationalAnalysis.charIndicator_of_mem hy, add_zero]
  conv_lhs => rw [hg]
  rw [← EReal.coe_add, add_assoc]

/-- Linearized augmented Lagrangian
`L̄_ρ(x, y, λ; x̄, ȳ) = g(x) + l_f(x; x̄) + l_h(y; ȳ) + ⟨λ, l_F(x; x̄) + G y⟩
+ (ρ/2) ‖l_F(x; x̄) + G y‖²`. -/
noncomputable def linAugLag (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin p)) : EReal :=
  P.g x +
    ((linearizeScalar P.f x xBar + linearizeScalar P.h y yBar +
      ⟪lam, linearizeMap P.F x xBar + matrixCLM P.G y⟫ +
      ρ / 2 * ‖linearizeMap P.F x xBar + matrixCLM P.G y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `linAugLag`. -/
theorem linAugLag_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin p)) :
    P.linAugLag ρ x y lam xBar yBar =
      P.g x +
        ((linearizeScalar P.f x xBar + linearizeScalar P.h y yBar +
          ⟪lam, linearizeMap P.F x xBar + matrixCLM P.G y⟫ +
          ρ / 2 * ‖linearizeMap P.F x xBar + matrixCLM P.G y‖ ^ 2 : ℝ) : EReal) := by rfl

/-- At the linearization point `(x̄, ȳ)` with `x̄ ∈ dom g` and `ȳ ∈ Y`, `linAugLag` equals
`augLag`. -/
theorem linAugLag_self (ρ : ℝ) {xBar : EuclideanSpace ℝ (Fin n)}
    {yBar : EuclideanSpace ℝ (Fin p)} (lam : EuclideanSpace ℝ (Fin m))
    (hx : xBar ∈ Convex.effectiveDomain P.g) (hy : yBar ∈ P.Y) :
    P.linAugLag ρ xBar yBar lam xBar yBar = P.augLag ρ (pdMk xBar yBar lam) := by
  have hg : P.g xBar = ((P.g xBar).toReal : EReal) := (EReal.coe_toReal hx.2 hx.1).symm
  rw [linAugLag_def, augLag_eq_coe_augLagReal P ρ lam hx hy, augLagReal_def, psiRho_def,
    residual_def, linearizeScalar_self, linearizeScalar_self, linearizeMap_self]
  conv_lhs => rw [hg]
  rw [← EReal.coe_add]
  congr 1
  ring

/-- Lyapunov merit function
`P(x, y, λ, ȳ, γ) = L_ρ(x, y, λ) + (γ / 2) ‖y - ȳ‖²` as an extended-real functional on
`LyapunovSpace n p m`. -/
noncomputable def lyapunovFun (ρ : ℝ) (u : LyapunovSpace n p m) : EReal :=
  P.augLag ρ (lyapZ u) +
    ((lyapGamma u / 2 * ‖pdY (lyapZ u) - lyapYBar u‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `lyapunovFun`. -/
theorem lyapunovFun_def (ρ : ℝ) (u : LyapunovSpace n p m) :
    P.lyapunovFun ρ u =
      P.augLag ρ (lyapZ u) +
        ((lyapGamma u / 2 * ‖pdY (lyapZ u) - lyapYBar u‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Real-valued Lyapunov merit function evaluated on `dom g × Y`:
`P^{real}(x, y, λ, ȳ, γ) = L_ρ^{real}(x, y, λ) + (γ / 2) ‖y - ȳ‖²`. -/
noncomputable def lyapunovReal (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m))
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) : ℝ :=
  P.augLagReal ρ x y lam + gamma / 2 * ‖y - yBar‖ ^ 2

/-- Definitional unfolding of `lyapunovReal`. -/
theorem lyapunovReal_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : EuclideanSpace ℝ (Fin m))
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ) :
    P.lyapunovReal ρ x y lam yBar gamma =
      P.augLagReal ρ x y lam + gamma / 2 * ‖y - yBar‖ ^ 2 := by rfl

/-- On `dom g × Y`, `lyapunovFun` coerces cleanly from `lyapunovReal`. -/
theorem lyapunovFun_eq_coe_lyapunovReal (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} (lam : EuclideanSpace ℝ (Fin m))
    (yBar : EuclideanSpace ℝ (Fin p)) (gamma : ℝ)
    (hx : x ∈ Convex.effectiveDomain P.g) (hy : y ∈ P.Y) :
    P.lyapunovFun ρ (lyapMk (pdMk x y lam) yBar gamma) =
      (P.lyapunovReal ρ x y lam yBar gamma : EReal) := by
  rw [lyapunovFun_def, lyapunovReal_def, lyapZ_lyapMk, lyapYBar_lyapMk, lyapGamma_lyapMk,
    pdY_pdMk, augLag_eq_coe_augLagReal P ρ lam hx hy, ← EReal.coe_add]

/-- Feasibility predicate: `(x, y) ∈ dom g × Y` and `F(x) + G y = 0`. -/
def IsFeasible (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) : Prop :=
  x ∈ Convex.effectiveDomain P.g ∧ y ∈ P.Y ∧ P.residual x y = 0

/-- Definitional unfolding of `IsFeasible`. -/
theorem isFeasible_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    P.IsFeasible x y = (x ∈ Convex.effectiveDomain P.g ∧ y ∈ P.Y ∧ P.residual x y = 0) := by rfl

theorem isFeasible_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} :
    P.IsFeasible x y ↔ x ∈ Convex.effectiveDomain P.g ∧ y ∈ P.Y ∧ P.residual x y = 0 := by rfl

/-- Feasible set `{(x, y) ∈ ℝ^n × ℝ^p | P.IsFeasible x y}` in the Euclidean `L²` product. -/
def feasibleSet :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))) :=
  {w | P.IsFeasible (WithLp.ofLp w).1 (WithLp.ofLp w).2}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def :
    P.feasibleSet = {w | P.IsFeasible (WithLp.ofLp w).1 (WithLp.ofLp w).2} := by rfl

@[simp] theorem mem_feasibleSet_iff
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))} :
    w ∈ P.feasibleSet ↔ P.IsFeasible (WithLp.ofLp w).1 (WithLp.ofLp w).2 := by rfl

/-- KKT (first-order stationary) condition with explicit dual multiplier `λ*`:
`f, h, F` are differentiable at `x*, y*, x*`, `-∇f(x*) - ∇F(x*)ᵀ λ* ∈ ∂g(x*)`,
`-∇h(y*) - Gᵀ λ* ∈ N_Y(y*)`, and `F(x*) + G y* = 0`. -/
def IsKKTWith (xStar : EuclideanSpace ℝ (Fin n)) (yStar : EuclideanSpace ℝ (Fin p))
    (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  xStar ∈ Convex.effectiveDomain P.g ∧ yStar ∈ P.Y ∧
    DifferentiableAt ℝ P.f xStar ∧ DifferentiableAt ℝ P.h yStar ∧
    DifferentiableAt ℝ P.F xStar ∧
    -gradient P.f xStar - ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lamStar ∈
      VariationalAnalysis.innerLimitingSubdiff P.g xStar ∧
    -gradient P.h yStar - matrixCLM P.G.transpose lamStar ∈
      VariationalAnalysis.innerLimitingNormalCone P.Y yStar ∧
    P.residual xStar yStar = 0

/-- Definitional unfolding of `IsKKTWith`. -/
theorem isKKTWith_def (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin p)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsKKTWith xStar yStar lamStar =
      (xStar ∈ Convex.effectiveDomain P.g ∧ yStar ∈ P.Y ∧
        DifferentiableAt ℝ P.f xStar ∧ DifferentiableAt ℝ P.h yStar ∧
        DifferentiableAt ℝ P.F xStar ∧
        -gradient P.f xStar - ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lamStar ∈
          VariationalAnalysis.innerLimitingSubdiff P.g xStar ∧
        -gradient P.h yStar - matrixCLM P.G.transpose lamStar ∈
          VariationalAnalysis.innerLimitingNormalCone P.Y yStar ∧
        P.residual xStar yStar = 0) := by rfl

theorem isKKTWith_iff {xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin p)} {lamStar : EuclideanSpace ℝ (Fin m)} :
    P.IsKKTWith xStar yStar lamStar ↔
      xStar ∈ Convex.effectiveDomain P.g ∧ yStar ∈ P.Y ∧
        DifferentiableAt ℝ P.f xStar ∧ DifferentiableAt ℝ P.h yStar ∧
        DifferentiableAt ℝ P.F xStar ∧
        -gradient P.f xStar - ContinuousLinearMap.adjoint (fderiv ℝ P.F xStar) lamStar ∈
          VariationalAnalysis.innerLimitingSubdiff P.g xStar ∧
        -gradient P.h yStar - matrixCLM P.G.transpose lamStar ∈
          VariationalAnalysis.innerLimitingNormalCone P.Y yStar ∧
        P.residual xStar yStar = 0 := by rfl

/-- A point `(x*, y*)` is a KKT point (first-order solution) if there exists a multiplier
`λ* ∈ ℝ^m` satisfying `IsKKTWith`. -/
def IsKKTPoint (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∃ lamStar : EuclideanSpace ℝ (Fin m), P.IsKKTWith xStar yStar lamStar

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin p)) :
    P.IsKKTPoint xStar yStar =
      ∃ lamStar : EuclideanSpace ℝ (Fin m), P.IsKKTWith xStar yStar lamStar := by rfl

theorem isKKTPoint_iff {xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin p)} :
    P.IsKKTPoint xStar yStar ↔
      ∃ lamStar : EuclideanSpace ℝ (Fin m), P.IsKKTWith xStar yStar lamStar := by rfl

/-- An `ε`-KKT (`ε`-first-order) solution for `ε > 0`, guarding `gradient`/`fderiv` with
differentiability and `Metric.infDist` against empty subdifferentials or normal cones via
explicit nonemptiness. -/
def IsEpsKKTPoint (ε : ℝ) (xEps : EuclideanSpace ℝ (Fin n))
    (yEps : EuclideanSpace ℝ (Fin p)) : Prop :=
  xEps ∈ Convex.effectiveDomain P.g ∧ yEps ∈ P.Y ∧
    DifferentiableAt ℝ P.f xEps ∧ DifferentiableAt ℝ P.h yEps ∧
    DifferentiableAt ℝ P.F xEps ∧
    ∃ lamEps : EuclideanSpace ℝ (Fin m),
      (VariationalAnalysis.innerLimitingSubdiff P.g xEps).Nonempty ∧
      Metric.infDist
        (-gradient P.f xEps - ContinuousLinearMap.adjoint (fderiv ℝ P.F xEps) lamEps)
        (VariationalAnalysis.innerLimitingSubdiff P.g xEps) ≤ ε ∧
      (VariationalAnalysis.innerLimitingNormalCone P.Y yEps).Nonempty ∧
      Metric.infDist (-gradient P.h yEps - matrixCLM P.G.transpose lamEps)
        (VariationalAnalysis.innerLimitingNormalCone P.Y yEps) ≤ ε ∧
      ‖P.residual xEps yEps‖ ≤ ε

/-- Definitional unfolding of `IsEpsKKTPoint`. -/
theorem isEpsKKTPoint_def (ε : ℝ) (xEps : EuclideanSpace ℝ (Fin n))
    (yEps : EuclideanSpace ℝ (Fin p)) :
    P.IsEpsKKTPoint ε xEps yEps =
      (xEps ∈ Convex.effectiveDomain P.g ∧ yEps ∈ P.Y ∧
        DifferentiableAt ℝ P.f xEps ∧ DifferentiableAt ℝ P.h yEps ∧
        DifferentiableAt ℝ P.F xEps ∧
        ∃ lamEps : EuclideanSpace ℝ (Fin m),
          (VariationalAnalysis.innerLimitingSubdiff P.g xEps).Nonempty ∧
          Metric.infDist
            (-gradient P.f xEps - ContinuousLinearMap.adjoint (fderiv ℝ P.F xEps) lamEps)
            (VariationalAnalysis.innerLimitingSubdiff P.g xEps) ≤ ε ∧
          (VariationalAnalysis.innerLimitingNormalCone P.Y yEps).Nonempty ∧
          Metric.infDist (-gradient P.h yEps - matrixCLM P.G.transpose lamEps)
            (VariationalAnalysis.innerLimitingNormalCone P.Y yEps) ≤ ε ∧
          ‖P.residual xEps yEps‖ ≤ ε) := by rfl

theorem isEpsKKTPoint_iff {ε : ℝ} {xEps : EuclideanSpace ℝ (Fin n)}
    {yEps : EuclideanSpace ℝ (Fin p)} :
    P.IsEpsKKTPoint ε xEps yEps ↔
      xEps ∈ Convex.effectiveDomain P.g ∧ yEps ∈ P.Y ∧
        DifferentiableAt ℝ P.f xEps ∧ DifferentiableAt ℝ P.h yEps ∧
        DifferentiableAt ℝ P.F xEps ∧
        ∃ lamEps : EuclideanSpace ℝ (Fin m),
          (VariationalAnalysis.innerLimitingSubdiff P.g xEps).Nonempty ∧
          Metric.infDist
            (-gradient P.f xEps - ContinuousLinearMap.adjoint (fderiv ℝ P.F xEps) lamEps)
            (VariationalAnalysis.innerLimitingSubdiff P.g xEps) ≤ ε ∧
          (VariationalAnalysis.innerLimitingNormalCone P.Y yEps).Nonempty ∧
          Metric.infDist (-gradient P.h yEps - matrixCLM P.G.transpose lamEps)
            (VariationalAnalysis.innerLimitingNormalCone P.Y yEps) ≤ ε ∧
          ‖P.residual xEps yEps‖ ≤ ε := by rfl

/-- Constraint qualification (CQ) at a feasible point `(x̄, ȳ)` where `F` is differentiable at
`x̄`: (i) `∂^∞ g(x̄) ∩ range(∇F(x̄)ᵀ) ⊆ {0}` and (ii) `N_Y(ȳ) ∩ range(Gᵀ) ⊆ {0}`. -/
def SatisfiesCQ (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin p)) : Prop :=
  P.IsFeasible xBar yBar ∧ DifferentiableAt ℝ P.F xBar ∧
    (∀ v, v ∈ VariationalAnalysis.innerHorizonSubdiff P.g xBar →
      v ∈ Set.range (ContinuousLinearMap.adjoint (fderiv ℝ P.F xBar)) → v = 0) ∧
    (∀ w, w ∈ VariationalAnalysis.innerLimitingNormalCone P.Y yBar →
      w ∈ Set.range (matrixCLM P.G.transpose) → w = 0)

/-- Definitional unfolding of `SatisfiesCQ`. -/
theorem satisfiesCQ_def (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin p)) :
    P.SatisfiesCQ xBar yBar =
      (P.IsFeasible xBar yBar ∧ DifferentiableAt ℝ P.F xBar ∧
        (∀ v, v ∈ VariationalAnalysis.innerHorizonSubdiff P.g xBar →
          v ∈ Set.range (ContinuousLinearMap.adjoint (fderiv ℝ P.F xBar)) → v = 0) ∧
        (∀ w, w ∈ VariationalAnalysis.innerLimitingNormalCone P.Y yBar →
          w ∈ Set.range (matrixCLM P.G.transpose) → w = 0)) := by rfl

theorem satisfiesCQ_iff {xBar : EuclideanSpace ℝ (Fin n)}
    {yBar : EuclideanSpace ℝ (Fin p)} :
    P.SatisfiesCQ xBar yBar ↔
      P.IsFeasible xBar yBar ∧ DifferentiableAt ℝ P.F xBar ∧
        (∀ v, v ∈ VariationalAnalysis.innerHorizonSubdiff P.g xBar →
          v ∈ Set.range (ContinuousLinearMap.adjoint (fderiv ℝ P.F xBar)) → v = 0) ∧
        (∀ w, w ∈ VariationalAnalysis.innerLimitingNormalCone P.Y yBar →
          w ∈ Set.range (matrixCLM P.G.transpose) → w = 0) := by rfl

/-- Smoothness and full-row-rank assumption on compact sets `Sx ⊆ dom g` and `Sy ⊆ Y`
with positive constants `σ, Lf, Lh, LF`: `f`, `h`, `F` are differentiable on `Sx`, `Sy`, `Sx`,
with Lipschitz `∇f`, `∇h`, `∇F`, respectively, and `σ_min(G) = (Gᵀ).minSingularValue ≥ σ`. -/
structure SatisfiesSmoothAssump (Sx : Set (EuclideanSpace ℝ (Fin n)))
    (Sy : Set (EuclideanSpace ℝ (Fin p))) (σ Lf Lh LF : ℝ) : Prop where
  /-- Compactness of `Sx`. -/
  compact_Sx : IsCompact Sx
  /-- Inclusion `Sx ⊆ dom g`. -/
  Sx_sub_dom : Sx ⊆ Convex.effectiveDomain P.g
  /-- Compactness of `Sy`. -/
  compact_Sy : IsCompact Sy
  /-- Inclusion `Sy ⊆ Y`. -/
  Sy_sub_Y : Sy ⊆ P.Y
  /-- Positivity of `σ`. -/
  sigma_pos : 0 < σ
  /-- Positivity of `Lf`. -/
  Lf_pos : 0 < Lf
  /-- Positivity of `Lh`. -/
  Lh_pos : 0 < Lh
  /-- Positivity of `LF`. -/
  LF_pos : 0 < LF
  /-- Differentiability of `f` on `Sx`. -/
  diff_f : ∀ x ∈ Sx, DifferentiableAt ℝ P.f x
  /-- Differentiability of `h` on `Sy`. -/
  diff_h : ∀ y ∈ Sy, DifferentiableAt ℝ P.h y
  /-- Differentiability of `F` on `Sx`. -/
  diff_F : ∀ x ∈ Sx, DifferentiableAt ℝ P.F x
  /-- `Lf`-Lipschitz continuity of `∇f` on `Sx`. -/
  lip_grad_f : ∀ x ∈ Sx, ∀ x' ∈ Sx, ‖gradient P.f x - gradient P.f x'‖ ≤ Lf * ‖x - x'‖
  /-- `Lh`-Lipschitz continuity of `∇h` on `Sy`. -/
  lip_grad_h : ∀ y ∈ Sy, ∀ y' ∈ Sy, ‖gradient P.h y - gradient P.h y'‖ ≤ Lh * ‖y - y'‖
  /-- `LF`-Lipschitz continuity of `∇F` on `Sx`. -/
  lip_fderiv_F : ∀ x ∈ Sx, ∀ x' ∈ Sx, ‖fderiv ℝ P.F x - fderiv ℝ P.F x'‖ ≤ LF * ‖x - x'‖
  /-- Lower bound `σ ≤ σ_min(G) = (Gᵀ).minSingularValue`. -/
  sigma_le : σ ≤ P.G.transpose.minSingularValue

end ConstrainedOptProblem

/-- Truncated normal cone `N̄_Y(y) = N_Y(y) ∩ closedBall 0 r` of radius `r`. -/
noncomputable def boundedNormalConeBall {p : ℕ} (Y : Set (EuclideanSpace ℝ (Fin p))) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  VariationalAnalysis.innerLimitingNormalCone Y y ∩ Metric.closedBall 0 r

/-- Definitional unfolding of `boundedNormalConeBall`. -/
theorem boundedNormalConeBall_def {p : ℕ} (Y : Set (EuclideanSpace ℝ (Fin p))) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    boundedNormalConeBall Y r y =
      VariationalAnalysis.innerLimitingNormalCone Y y ∩ Metric.closedBall 0 r := by rfl

theorem mem_boundedNormalConeBall_iff {p : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {r : ℝ} {y w : EuclideanSpace ℝ (Fin p)} :
    w ∈ boundedNormalConeBall Y r y ↔
      w ∈ VariationalAnalysis.innerLimitingNormalCone Y y ∧ ‖w‖ ≤ r := by
  simp [boundedNormalConeBall_def, Metric.mem_closedBall, dist_zero_right]

/-- Parametric bounded normal cone `{∇H(y)ᵀ λ | λ ∈ closedBall 0 r}` for a manifold
`Y = {y | H(y) = 0}`. -/
noncomputable def boundedNormalConeManifold {p q : ℕ}
    (H : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  ContinuousLinearMap.adjoint (fderiv ℝ H y) '' Metric.closedBall 0 r

/-- Definitional unfolding of `boundedNormalConeManifold`. -/
theorem boundedNormalConeManifold_def {p q : ℕ}
    (H : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    boundedNormalConeManifold H r y =
      ContinuousLinearMap.adjoint (fderiv ℝ H y) '' Metric.closedBall 0 r := by rfl

theorem mem_boundedNormalConeManifold_iff {p q : ℕ}
    {H : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)} {r : ℝ}
    {y w : EuclideanSpace ℝ (Fin p)} :
    w ∈ boundedNormalConeManifold H r y ↔
      ∃ lam : EuclideanSpace ℝ (Fin q), ‖lam‖ ≤ r ∧
        ContinuousLinearMap.adjoint (fderiv ℝ H y) lam = w := by
  simp [boundedNormalConeManifold_def, Metric.mem_closedBall, dist_zero_right]

/-- Lipschitz continuity of a bounded normal-cone mapping `N̄ : ℝ^p → Set ℝ^p` on `Y` with
respect to the Hausdorff distance, with constant `κ > 0`. -/
def HasLipschitzNormalCone {p : ℕ} (Y : Set (EuclideanSpace ℝ (Fin p)))
    (NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))) (κ : ℝ) : Prop :=
  0 < κ ∧
    (∀ y ∈ Y, (NBar y).Nonempty ∧ Bornology.IsBounded (NBar y) ∧
      NBar y ⊆ VariationalAnalysis.innerLimitingNormalCone Y y) ∧
    (∀ y ∈ Y, ∀ y' ∈ Y, Metric.hausdorffDist (NBar y) (NBar y') ≤ κ * ‖y - y'‖)

/-- Definitional unfolding of `HasLipschitzNormalCone`. -/
theorem hasLipschitzNormalCone_def {p : ℕ} (Y : Set (EuclideanSpace ℝ (Fin p)))
    (NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))) (κ : ℝ) :
    HasLipschitzNormalCone Y NBar κ =
      (0 < κ ∧
        (∀ y ∈ Y, (NBar y).Nonempty ∧ Bornology.IsBounded (NBar y) ∧
          NBar y ⊆ VariationalAnalysis.innerLimitingNormalCone Y y) ∧
        (∀ y ∈ Y, ∀ y' ∈ Y,
          Metric.hausdorffDist (NBar y) (NBar y') ≤ κ * ‖y - y'‖)) := by rfl

theorem hasLipschitzNormalCone_iff {p : ℕ} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))} {κ : ℝ} :
    HasLipschitzNormalCone Y NBar κ ↔
      0 < κ ∧
        (∀ y ∈ Y, (NBar y).Nonempty ∧ Bornology.IsBounded (NBar y) ∧
          NBar y ⊆ VariationalAnalysis.innerLimitingNormalCone Y y) ∧
        (∀ y ∈ Y, ∀ y' ∈ Y,
          Metric.hausdorffDist (NBar y) (NBar y') ≤ κ * ‖y - y'‖) := by rfl

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-- Uniform normal-cone transversality on `Sy`: for every `y ∈ Sy`, every `λ ∈ ℝ^m`, and every
pair `v₁, v₂ ∈ N_Y(y)`, `σ ‖λ‖ ≤ ‖Gᵀ λ + (v₁ - v₂)‖`. When `Y = ℝ^p` (so `N_Y(y) = {0}`),
this reduces identically to `σ ‖λ‖ ≤ ‖Gᵀ λ‖`. -/
def HasUniformTransversality (Sy : Set (EuclideanSpace ℝ (Fin p))) (σ : ℝ) : Prop :=
  0 < σ ∧
    ∀ y ∈ Sy, ∀ lam : EuclideanSpace ℝ (Fin m),
      ∀ v₁ ∈ VariationalAnalysis.innerLimitingNormalCone P.Y y,
      ∀ v₂ ∈ VariationalAnalysis.innerLimitingNormalCone P.Y y,
        σ * ‖lam‖ ≤ ‖matrixCLM P.G.transpose lam + (v₁ - v₂)‖

/-- Definitional unfolding of `HasUniformTransversality`. -/
theorem hasUniformTransversality_def (Sy : Set (EuclideanSpace ℝ (Fin p))) (σ : ℝ) :
    P.HasUniformTransversality Sy σ =
      (0 < σ ∧
        ∀ y ∈ Sy, ∀ lam : EuclideanSpace ℝ (Fin m),
          ∀ v₁ ∈ VariationalAnalysis.innerLimitingNormalCone P.Y y,
          ∀ v₂ ∈ VariationalAnalysis.innerLimitingNormalCone P.Y y,
            σ * ‖lam‖ ≤ ‖matrixCLM P.G.transpose lam + (v₁ - v₂)‖) := by rfl

theorem hasUniformTransversality_iff {Sy : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ} :
    P.HasUniformTransversality Sy σ ↔
      0 < σ ∧
        ∀ y ∈ Sy, ∀ lam : EuclideanSpace ℝ (Fin m),
          ∀ v₁ ∈ VariationalAnalysis.innerLimitingNormalCone P.Y y,
          ∀ v₂ ∈ VariationalAnalysis.innerLimitingNormalCone P.Y y,
            σ * ‖lam‖ ≤ ‖matrixCLM P.G.transpose lam + (v₁ - v₂)‖ := by rfl

/-- Specification of a primal-dual sequence `{(x_k, y_k, λ_k)}_{k ≥ 0}` with dynamic proximal
parameters `{β_k, θ_k}` generated by the inexact linearized ADMM (iL-ADMM) algorithm, including
the inexact stationarity, quadratic majorization, descent, exact second-block minimization, and
dual ascent updates, together with positive bounds `β₀ ≤ β_k ≤ βMax` and `θ₀ ≤ θ_k ≤ θMax`. -/
structure IsILADMMSeq (ρ β₀ θ₀ βMax θMax α : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin p))
    (lam : ℕ → EuclideanSpace ℝ (Fin m)) (β θ : ℕ → ℝ) : Prop where
  /-- Positivity of the penalty parameter `ρ`. -/
  rho_pos : 0 < ρ
  /-- Positivity of the lower proximal bound `β₀`. -/
  beta0_pos : 0 < β₀
  /-- Positivity of the lower proximal bound `θ₀`. -/
  theta0_pos : 0 < θ₀
  /-- Positivity of the inexactness tolerance `α`. -/
  alpha_pos : 0 < α
  /-- All first-block iterates lie in `dom g`. -/
  mem_dom : ∀ k, x k ∈ Convex.effectiveDomain P.g
  /-- All second-block iterates lie in `Y`. -/
  mem_Y : ∀ k, y k ∈ P.Y
  /-- Uniform lower and upper bounds `β₀ ≤ β_{k+1} ≤ βMax`. -/
  beta_bounds : ∀ k, β₀ ≤ β (k + 1) ∧ β (k + 1) ≤ βMax
  /-- Uniform lower and upper bounds `θ₀ ≤ θ_{k+1} ≤ θMax`. -/
  theta_bounds : ∀ k, θ₀ ≤ θ (k + 1) ∧ θ (k + 1) ≤ θMax
  /-- Step 4 inexact stationarity: `∃ s ∈ ∂_x (L̄_ρ + (β_{k+1}/2)‖· - x_k‖²)(x_{k+1})` with
  `‖s‖ ≤ α ‖x_{k+1} - x_k‖`. -/
  step4_inexact : ∀ k, ∃ s ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun x' ↦ P.linAugLag ρ x' (y k) (lam k) (x k) (y k) +
        ((β (k + 1) / 2 * ‖x' - x k‖ ^ 2 : ℝ) : EReal)) (x (k + 1)),
      ‖s‖ ≤ α * ‖x (k + 1) - x k‖
  /-- Step 4 smoothness/curvature condition for `ψ_ρ`. -/
  step4_curv : ∀ k, P.psiRho ρ (x (k + 1)) (y k) (lam k) -
      P.linearizePsi ρ (x (k + 1)) (y k) (lam k) (x k) ≤
      β (k + 1) / 4 * ‖x (k + 1) - x k‖ ^ 2
  /-- Step 4 model descent condition relative to `x_k`. -/
  step4_descent : ∀ k, P.linAugLag ρ (x (k + 1)) (y k) (lam k) (x k) (y k) +
      ((β (k + 1) / 2 * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      P.linAugLag ρ (x k) (y k) (lam k) (x k) (y k)
  /-- Step 5 exact minimization over `Y`. -/
  step5_min : ∀ k, IsMinOn
      (fun y' ↦ P.linAugLag ρ (x (k + 1)) y' (lam k) (x (k + 1)) (y k) +
        ((θ (k + 1) / 2 * ‖y' - y k‖ ^ 2 : ℝ) : EReal))
      P.Y (y (k + 1))
  /-- Step 5 smoothness/curvature condition for `h`. -/
  step5_curv : ∀ k, P.h (y (k + 1)) - linearizeScalar P.h (y (k + 1)) (y k) ≤
      θ (k + 1) / 4 * ‖y (k + 1) - y k‖ ^ 2
  /-- Step 6 dual multiplier update `λ_{k+1} = λ_k + ρ (F(x_{k+1}) + G y_{k+1})`. -/
  step6_dual : ∀ k, lam (k + 1) = lam k + ρ • P.residual (x (k + 1)) (y (k + 1))

/-- Critical points of the Lyapunov function `P`: points `u` with `0 ∈ ∂P(u)`. -/
def critLyapunov (ρ : ℝ) : Set (LyapunovSpace n p m) :=
  {u | (0 : LyapunovSpace n p m) ∈ VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ) u}

/-- Definitional unfolding of `critLyapunov`. -/
theorem critLyapunov_def (ρ : ℝ) :
    P.critLyapunov ρ =
      {u | (0 : LyapunovSpace n p m) ∈
        VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ) u} := by rfl

@[simp] theorem mem_critLyapunov_iff {ρ : ℝ} {u : LyapunovSpace n p m} :
    u ∈ P.critLyapunov ρ ↔
      (0 : LyapunovSpace n p m) ∈
        VariationalAnalysis.innerLimitingSubdiff (P.lyapunovFun ρ) u := by rfl

/-- Combined subdifferential-bound constant `c` from the bound on `∂L_ρ`:
`c = Lψ + β + α + ρ M_F² + Lh + θ + ‖G‖ + ρ⁻¹`. -/
noncomputable def subdiffBoundConst (Lψ β α ρ MF Lh θ : ℝ) : ℝ :=
  Lψ + β + α + ρ * MF ^ 2 + Lh + θ + ‖matrixCLM P.G‖ + ρ⁻¹

/-- Definitional unfolding of `subdiffBoundConst`. -/
theorem subdiffBoundConst_def (Lψ β α ρ MF Lh θ : ℝ) :
    P.subdiffBoundConst Lψ β α ρ MF Lh θ =
      Lψ + β + α + ρ * MF ^ 2 + Lh + θ + ‖matrixCLM P.G‖ + ρ⁻¹ := by rfl

end ConstrainedOptProblem

/-- Minimum effective descent weight `ubarGamma β₀ θ₀ = min (4 * β₀) θ₀`. -/
def ubarGamma (β₀ θ₀ : ℝ) : ℝ :=
  min (4 * β₀) θ₀

/-- Definitional unfolding of `ubarGamma`. -/
theorem ubarGamma_def (β₀ θ₀ : ℝ) : ubarGamma β₀ θ₀ = min (4 * β₀) θ₀ := by rfl

/-- Positivity of `ubarGamma` when `0 < β₀` and `0 < θ₀`. -/
theorem ubarGamma_pos {β₀ θ₀ : ℝ} (hβ : 0 < β₀) (hθ : 0 < θ₀) :
    0 < ubarGamma β₀ θ₀ := by
  rw [ubarGamma_def]
  exact lt_min (by linarith) hθ

/-- Penalty threshold `32 * (θ + max Lh κ)² / (θ₀ * σ²)` ensuring Lyapunov descent. -/
noncomputable def rhoThreshold (θ Lh κ θ₀ σ : ℝ) : ℝ :=
  32 * (θ + max Lh κ) ^ 2 / (θ₀ * σ ^ 2)

/-- Definitional unfolding of `rhoThreshold`. -/
theorem rhoThreshold_def (θ Lh κ θ₀ σ : ℝ) :
    rhoThreshold θ Lh κ θ₀ σ = 32 * (θ + max Lh κ) ^ 2 / (θ₀ * σ ^ 2) := by rfl

/-- Coupling factor `2 * ((θ + max Lh κ) / σ)² + 1` relating `‖Δz_{k+1}‖²` to
`‖Δx_{k+1}‖² + ‖Δy_{k+1}‖² + ‖Δy_k‖²`. -/
noncomputable def dualCouplingFactor (θ Lh κ σ : ℝ) : ℝ :=
  2 * ((θ + max Lh κ) / σ) ^ 2 + 1

/-- Definitional unfolding of `dualCouplingFactor`. -/
theorem dualCouplingFactor_def (θ Lh κ σ : ℝ) :
    dualCouplingFactor θ Lh κ σ = 2 * ((θ + max Lh κ) / σ) ^ 2 + 1 := by rfl

/-- Strict positivity of `dualCouplingFactor`. -/
theorem dualCouplingFactor_pos (θ Lh κ σ : ℝ) :
    0 < dualCouplingFactor θ Lh κ σ := by
  rw [dualCouplingFactor_def]
  positivity

/-- Lower bound `1 ≤ dualCouplingFactor`. -/
theorem one_le_dualCouplingFactor (θ Lh κ σ : ℝ) :
    1 ≤ dualCouplingFactor θ Lh κ σ := by
  rw [dualCouplingFactor_def]
  have h : 0 ≤ 2 * ((θ + max Lh κ) / σ) ^ 2 := by positivity
  linarith

end

end Papers.arxiv_2503_01060
