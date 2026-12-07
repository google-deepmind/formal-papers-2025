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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Hilbert-Space Control Formulations, Hurwitz Stability, and Lyapunov's Theorem

This module formalizes Section 3.1 (`sub:general_control_problem`, equations `(3.1)`–`(3.6)`),
the quadratic state-weight matrix of Section 3.2, Hurwitz stability (`IsHurwitz`), exponential
decay of `exp (t • A)`, and Lyapunov's sufficient and necessary criteria for Oscar Holroyd,
Radu Cimpeanu, and Susana N. Gomes, *Non-linear estimators for the observation and stabilisation
of falling liquid films* (`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `HilbertControlSystem`, `hilbertQuadraticCost`, `hilbertQuadraticCost_nonneg`:
  infinite-dimensional Hilbert-space control problem `(3.1)`–`(3.4)`.
- `matrixClosedLoop`, `discreteQuadraticCost`, `thinFilmStateWeight`,
  `posDef_thinFilmStateWeight`: finite-dimensional closed-loop matrix `A + B * K * C`
  (`eqn:compact`), quadratic cost (`eqn:cost`), and thin-film quadrature state weight
  `(β * L / n) • 1`.
- `IsHurwitz`, `isHurwitz_transpose_iff`, `isHurwitz_conj_of_isUnit`,
  `isHurwitz_fromBlocks_zero₂₁_iff`, `isHurwitz_iff_forall_eigenvector`: Hurwitz stability and
  its transpose, similarity, block-triangular, and eigenvector characterizations.
- `IsHurwitz.exists_exp_decay`, `IsHurwitz.exists_linfty_opNorm_exp_le`,
  `IsHurwitz.exists_entrywise_norm_exp_le`, `IsHurwitz.tendsto_exp_atTop_zero`: exponential decay
  of matrix exponentials for Hurwitz matrices.
- `isHurwitz_of_lyapunov`, `isHurwitz_of_dual_lyapunov`, `lyapunovIntegral`,
  `eq_zero_of_sylvester_eq_zero`, `existsUnique_lyapunov_of_isHurwitz`,
  `existsUnique_dual_lyapunov_of_isHurwitz`: Lyapunov's theorem and Sylvester uniqueness.

## Source correspondence (`article-arxiv.tex`, Sections 3.1–3.2, lines 230–284)

- `sub:general_control_problem` (equations `(3.1)`–`(3.6)`): `HilbertControlSystem`,
  `hilbertQuadraticCost`, `matrixClosedLoop`, `discreteQuadraticCost`.
- `sub:control_with_full_information` (line 283): `thinFilmStateWeight`,
  `posDef_thinFilmStateWeight`.
- Section 4.1 (line 351): `IsHurwitz`, `isHurwitz_transpose_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2506_16987

/-! ### 1. General Infinite-Dimensional Hilbert-Space Control Formulation -/

section HilbertControl

variable (X X' U Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Continuous linear operator data `(A, B, C)` for an infinite-dimensional linear control system
`ẋ = A x + B u`, `y = C x` between normed and inner-product spaces over `ℝ`. -/
@[ext]
structure HilbertControlSystem where
  /-- Uncontrolled state-evolution operator `A : X →L[ℝ] X'`. -/
  A : X →L[ℝ] X'
  /-- Control-input operator `B : U →L[ℝ] X'`. -/
  B : U →L[ℝ] X'
  /-- State-observation operator `C : X →L[ℝ] Y`. -/
  C : X →L[ℝ] Y

variable {X X' U Y}

/-- Open-loop right-hand side `A x + B u` of a `HilbertControlSystem`. -/
def HilbertControlSystem.openLoopRHS (sys : HilbertControlSystem X X' U Y) (x : X) (u : U) : X' :=
  sys.A x + sys.B u

theorem HilbertControlSystem.openLoopRHS_def (sys : HilbertControlSystem X X' U Y) (x : X)
    (u : U) : sys.openLoopRHS x u = sys.A x + sys.B u :=
  by rfl

@[simp, grind =]
theorem HilbertControlSystem.openLoopRHS_apply (sys : HilbertControlSystem X X' U Y) (x : X)
    (u : U) : sys.openLoopRHS x u = sys.A x + sys.B u :=
  by rfl

/-- Observation map `C x` of a `HilbertControlSystem`. -/
def HilbertControlSystem.observation (sys : HilbertControlSystem X X' U Y) (x : X) : Y :=
  sys.C x

theorem HilbertControlSystem.observation_def (sys : HilbertControlSystem X X' U Y) (x : X) :
    sys.observation x = sys.C x :=
  by rfl

@[simp, grind =]
theorem HilbertControlSystem.observation_apply (sys : HilbertControlSystem X X' U Y) (x : X) :
    sys.observation x = sys.C x :=
  by rfl

/-- Closed-loop evolution operator `A + B ∘L (K ∘L C)` under static linear output feedback
`u = K y`. -/
def HilbertControlSystem.closedLoopOp (sys : HilbertControlSystem X X' U Y) (K : Y →L[ℝ] U) :
    X →L[ℝ] X' :=
  sys.A + sys.B.comp (K.comp sys.C)

theorem HilbertControlSystem.closedLoopOp_def (sys : HilbertControlSystem X X' U Y)
    (K : Y →L[ℝ] U) : sys.closedLoopOp K = sys.A + sys.B.comp (K.comp sys.C) :=
  by rfl

@[simp, grind =]
theorem HilbertControlSystem.closedLoopOp_apply (sys : HilbertControlSystem X X' U Y)
    (K : Y →L[ℝ] U) (x : X) :
    sys.closedLoopOp K x = sys.A x + sys.B (K (sys.C x)) :=
  by rfl

/-- Under linear output feedback `y = sys.observation x` and `u = K y`, the open-loop dynamics
`sys.openLoopRHS x u` reduces to `sys.closedLoopOp K x`. -/
theorem HilbertControlSystem.openLoopRHS_eq_closedLoopOp (sys : HilbertControlSystem X X' U Y)
    (K : Y →L[ℝ] U) (x : X) {y : Y} {u : U} (hy : y = sys.observation x) (hu : u = K y) :
    sys.openLoopRHS x u = sys.closedLoopOp K x := by
  rw [hu, hy, sys.observation_apply, sys.openLoopRHS_apply, sys.closedLoopOp_apply]

/-- Infinite-horizon quadratic cost functional
`∫ t in [0, ∞), (⟪x t, Q (x t)⟫_ℝ + ⟪u t, R (u t)⟫_ℝ)` on Hilbert-space state and control
trajectories. -/
def hilbertQuadraticCost (Q : X →L[ℝ] X) (R : U →L[ℝ] U) (x : ℝ → X) (u : ℝ → U) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), (inner ℝ (x t) (Q (x t)) + inner ℝ (u t) (R (u t)))

theorem hilbertQuadraticCost_def (Q : X →L[ℝ] X) (R : U →L[ℝ] U) (x : ℝ → X) (u : ℝ → U) :
    hilbertQuadraticCost Q R x u =
      ∫ t in Set.Ici (0 : ℝ), (inner ℝ (x t) (Q (x t)) + inner ℝ (u t) (R (u t))) := by
  rfl

@[simp, grind =]
theorem hilbertQuadraticCost_apply (Q : X →L[ℝ] X) (R : U →L[ℝ] U) (x : ℝ → X) (u : ℝ → U) :
    hilbertQuadraticCost Q R x u =
      ∫ t in Set.Ici (0 : ℝ), (inner ℝ (x t) (Q (x t)) + inner ℝ (u t) (R (u t))) := by
  rfl

/-- The Hilbert-space quadratic cost functional is nonnegative whenever `Q` and `R` have
nonnegative quadratic forms. -/
theorem hilbertQuadraticCost_nonneg {Q : X →L[ℝ] X} {R : U →L[ℝ] U}
    (hQ : ∀ v : X, 0 ≤ inner ℝ v (Q v)) (hR : ∀ w : U, 0 ≤ inner ℝ w (R w))
    (x : ℝ → X) (u : ℝ → U) :
    0 ≤ hilbertQuadraticCost Q R x u := by
  rw [hilbertQuadraticCost_def]
  exact setIntegral_nonneg measurableSet_Ici fun t _ ↦ add_nonneg (hQ (x t)) (hR (u t))

end HilbertControl

/-! ### 2. Finite-Dimensional Matrix Control, Hurwitz Stability, and Lyapunov Theory -/

section MatrixControlAndHurwitz

variable {n m p : Type*}

/-- Closed-loop state matrix `A + B * K * C` under static output feedback `u = K y` with `y = C x`.
-/
def matrixClosedLoop [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C : Matrix p n ℝ) : Matrix n n ℝ :=
  A + B * K * C

theorem matrixClosedLoop_def [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C : Matrix p n ℝ) :
    matrixClosedLoop A B K C = A + B * K * C := by
  rfl

@[simp, grind =]
theorem matrixClosedLoop_apply [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m p ℝ) (C : Matrix p n ℝ) (i j : n) :
    matrixClosedLoop A B K C i j = (A + B * K * C) i j := by
  rfl

/-- Under full-state observation `C = 1`, `matrixClosedLoop A B K 1` simplifies to `A + B * K`. -/
@[simp, grind =]
theorem matrixClosedLoop_one [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    matrixClosedLoop A B K 1 = A + B * K := by
  rw [matrixClosedLoop_def, Matrix.mul_one]

/-- Infinite-horizon quadratic cost functional
`∫ t in [0, ∞), (x t ⬝ᵥ Q *ᵥ x t + u t ⬝ᵥ R *ᵥ u t)` on finite-dimensional state and control
trajectories. -/
def discreteQuadraticCost [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), (dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t)))

theorem discreteQuadraticCost_def [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    discreteQuadraticCost Q R x u =
      ∫ t in Set.Ici (0 : ℝ),
        (dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t))) := by
  rfl

@[simp, grind =]
theorem discreteQuadraticCost_apply [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    discreteQuadraticCost Q R x u =
      ∫ t in Set.Ici (0 : ℝ),
        (dotProduct (x t) (Q.mulVec (x t)) + dotProduct (u t) (R.mulVec (u t))) := by
  rfl

/-- Nonnegativity of `discreteQuadraticCost` for positive-semidefinite cost matrices `Q` and `R`. -/
theorem discreteQuadraticCost_nonneg [Fintype n] [Fintype m] {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    0 ≤ discreteQuadraticCost Q R x u := by
  rw [discreteQuadraticCost_def]
  refine setIntegral_nonneg measurableSet_Ici fun t _ ↦ add_nonneg ?_ ?_
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x t)
  · simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u t)

/-- Discretized thin-film state weight matrix `((β * L) / card n) • 1` on `n` grid points. -/
def thinFilmStateWeight (β L : ℝ) (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℝ :=
  (β * L / (Fintype.card n : ℝ)) • 1

theorem thinFilmStateWeight_def (β L : ℝ) (n : Type*) [Fintype n] [DecidableEq n] :
    thinFilmStateWeight β L n = (β * L / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ) := by
  rfl

@[simp, grind =]
theorem thinFilmStateWeight_apply (β L : ℝ) (n : Type*) [Fintype n] [DecidableEq n] (i j : n) :
    thinFilmStateWeight β L n i j =
      if i = j then β * L / (Fintype.card n : ℝ) else 0 := by
  simp [thinFilmStateWeight_def, Matrix.one_apply]

/-- When `0 < β`, `0 < L`, and `[Nonempty n]`, `thinFilmStateWeight β L n` is positive definite. -/
theorem posDef_thinFilmStateWeight {β L : ℝ} (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    (hβ : 0 < β) (hL : 0 < L) :
    (thinFilmStateWeight β L n).PosDef := by
  rw [thinFilmStateWeight_def]
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  exact Matrix.PosDef.one.smul (div_pos (mul_pos hβ hL) hn)

/-- A real square matrix `A : Matrix n n ℝ` is **Hurwitz** if every complex root of its
characteristic polynomial has strictly negative real part. -/
def IsHurwitz [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z.re < 0

theorem isHurwitz_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsHurwitz A = (∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z.re < 0) := by
  rfl

theorem isHurwitz_iff [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} :
    IsHurwitz A ↔ ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z.re < 0 := by
  rfl

/-- Equivalence between `IsHurwitz A` and `aeval z A.charpoly = 0 → z.re < 0`. -/
theorem isHurwitz_iff_aeval [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} :
    IsHurwitz A ↔ ∀ z : ℂ, aeval z A.charpoly = 0 → z.re < 0 := by
  simp only [isHurwitz_iff, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

/-- Hurwitz stability is invariant under matrix transposition. -/
@[simp, grind =]
theorem isHurwitz_transpose_iff [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsHurwitz Aᵀ ↔ IsHurwitz A := by
  simp only [isHurwitz_iff, Matrix.charpoly_transpose]

/-- Transposing a Hurwitz matrix preserves Hurwitz stability. -/
theorem IsHurwitz.transpose [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsHurwitz A) :
    IsHurwitz Aᵀ :=
  (isHurwitz_transpose_iff A).mpr hA

/-- Hurwitz stability is invariant under similarity conjugation `U * A * U⁻¹` by an invertible
matrix `U`. -/
theorem isHurwitz_conj_of_isUnit [Fintype n] [DecidableEq n] {A U : Matrix n n ℝ} (hU : IsUnit U) :
    IsHurwitz (U * A * U⁻¹) ↔ IsHurwitz A := by
  obtain ⟨u, rfl⟩ := hU
  simp only [isHurwitz_iff, Matrix.charpoly_units_conj]

/-- Hurwitz stability of an upper block-triangular matrix `fromBlocks A₁₁ A₁₂ 0 A₂₂` is equivalent
to Hurwitz stability of both diagonal blocks `A₁₁` and `A₂₂`. -/
@[simp, grind =]
theorem isHurwitz_fromBlocks_zero₂₁_iff {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₂ : Matrix n₂ n₂ ℝ) :
    IsHurwitz (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) ↔ IsHurwitz A₁₁ ∧ IsHurwitz A₂₂ := by
  simp only [isHurwitz_iff, Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul,
    Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨h₁, h₂⟩ z hz ↦ hz.elim (h₁ z) (h₂ z)⟩

/-- **Complex-eigenvector characterization of Hurwitz stability.** A real matrix `A` is Hurwitz if
and only if every nonzero complex eigenvector `v : n → ℂ` with `(A.map (algebraMap ℝ ℂ)) *ᵥ v =
z • v` has eigenvalue satisfying `z.re < 0`. -/
theorem isHurwitz_iff_forall_eigenvector [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsHurwitz A ↔
      ∀ (z : ℂ) (v : n → ℂ), v ≠ 0 → (A.map (algebraMap ℝ ℂ)).mulVec v = z • v → z.re < 0 := by
  have hroot (z : ℂ) :
      (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
        ∃ v : n → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)).mulVec v = z • v := by
    rw [Polynomial.IsRoot.def, ← Matrix.charpoly_map, Matrix.eval_charpoly,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  rw [isHurwitz_iff]
  exact ⟨fun h z v hv hAv ↦ h z ((hroot z).mpr ⟨v, hv, hAv⟩),
    fun h z hz ↦ let ⟨v, hv, hAv⟩ := (hroot z).mp hz; h z v hv hAv⟩

private lemma mulVecLin_clm_aeval [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (q : ℝ[X]) :
    aeval (LinearMap.toContinuousLinearMap A.mulVecLin) q =
      LinearMap.toContinuousLinearMap (aeval A q).mulVecLin := by
  let φ : Matrix n n ℝ →ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    (Module.End.toContinuousLinearMap (n → ℝ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
  have hφ : ∀ M : Matrix n n ℝ, φ M = LinearMap.toContinuousLinearMap M.mulVecLin := fun _ ↦ rfl
  rw [← hφ A, ← hφ (aeval A q), Polynomial.aeval_algHom_apply]

private lemma exp_smul_mulVec_eq_exp_clm [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (t : ℝ)
    (x₀ : n → ℝ) :
    (NormedSpace.exp (t • A)).mulVec x₀ =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap A.mulVecLin) x₀ := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let e₁ : ℝ → n → ℝ := fun s ↦ (NormedSpace.exp (s • A)).mulVec x₀
  have he₁ : ∀ s : ℝ, HasDerivAt e₁ (L (e₁ s)) s := fun s ↦ by
    open scoped Matrix.Norms.L2Operator in
    let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
      { toFun := fun M ↦ M.mulVec x₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₀
        cont := continuous_id.matrix_mulVec continuous_const }
    open scoped Matrix.Norms.L2Operator in
    have hAexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (A * NormedSpace.exp (s • A)) s := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A s
    open scoped Matrix.Norms.L2Operator in
    have hd := ev.hasFDerivAt.comp_hasDerivAt s hAexp
    exact hd.congr_deriv (by simp [ev, L, e₁, Matrix.mulVec_mulVec])
  have hsol := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ ↦ L) continuous_const he₁ t
  rw [TauCeti.dysonSeriesLeft_const] at hsol
  simpa [e₁] using hsol

/-- **Exponential decay of trajectories for Hurwitz matrices.** If `IsHurwitz A`, there exist
`C > 0` and `α > 0` such that `‖(exp (t • A)).mulVec x₀‖ ≤ C * Real.exp (-α * t) * ‖x₀‖` for all
`t ≥ 0` and `x₀ : n → ℝ`. -/
theorem IsHurwitz.exists_exp_decay [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsHurwitz A) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ∀ x₀ : n → ℝ,
      ‖(NormedSpace.exp (t • A)).mulVec x₀‖ ≤ C * Real.exp (-α * t) * ‖x₀‖ := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  have hchar : aeval L A.charpoly = 0 := by
    rw [mulVecLin_clm_aeval, Matrix.aeval_self_charpoly, Matrix.mulVecLin_zero, map_zero]
  obtain ⟨C, α, hC, hα, hbound⟩ :=
    L.exists_norm_exp_smul_le_of_aeval_eq_zero hchar (isHurwitz_iff_aeval.mp hA)
  refine ⟨C, hC, α, hα, fun t ht x₀ ↦ ?_⟩
  rw [exp_smul_mulVec_eq_exp_clm]
  exact (ContinuousLinearMap.le_opNorm _ x₀).trans
    (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x₀))

open scoped Matrix.Norms.Operator in
/-- **Matrix `ℓ∞`-operator norm exponential decay.** If `IsHurwitz A`, there exist `C > 0` and
`α > 0` such that `‖NormedSpace.exp (t • A)‖ ≤ C * Real.exp (-α * t)` for all `t ≥ 0` under
`Matrix.linftyOpNormedAddCommGroup`. -/
theorem IsHurwitz.exists_linfty_opNorm_exp_le [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsHurwitz A) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C * Real.exp (-α * t) := by
  obtain ⟨C, hC, α, hα, hdecay⟩ := hA.exists_exp_decay
  refine ⟨C, hC, α, hα, fun t ht ↦ ?_⟩
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x₀ ↦ ?_
  exact hdecay t ht x₀

open scoped Matrix.Norms.Elementwise in
/-- **Entrywise sup-norm exponential decay.** If `IsHurwitz A`, there exist `C > 0` and `α > 0`
such that `‖NormedSpace.exp (t • A)‖ ≤ C * Real.exp (-α * t)` for all `t ≥ 0` under the entrywise
supremum norm `Matrix.normedAddCommGroup`. -/
theorem IsHurwitz.exists_entrywise_norm_exp_le [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsHurwitz A) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C * Real.exp (-α * t) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨C, hC, α, hα, hdecay⟩ := hA.exists_linfty_opNorm_exp_le
  refine ⟨C, hC, α, hα, fun t ht ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  open scoped Matrix.Norms.Operator in
  exact (Matrix.norm_apply_le_linfty_opNorm (NormedSpace.exp (t • A)) i j).trans (hdecay t ht)

/-- Under Hurwitz stability, `NormedSpace.exp (t • A)` converges to `0` as `t → +∞`. -/
theorem IsHurwitz.tendsto_exp_atTop_zero [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsHurwitz A) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A)) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨C, _, α, hα, hdecay⟩ := hA.exists_linfty_opNorm_exp_le
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    open scoped Matrix.Norms.Operator in
    exact (Matrix.norm_apply_le_linfty_opNorm (NormedSpace.exp (t • A)) i j).trans (hdecay t ht)
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C

/-! #### Lyapunov's Theorem -/

private lemma re_star_dotProduct_map_mulVec [Fintype n] (S : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)).mulVec z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S.mulVec fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S.mulVec fun i ↦ (z i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posDef_re_map_pos [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef)
    {z : n → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)).mulVec z)).re := by
  rw [re_star_dotProduct_map_mulVec]
  set u : n → ℝ := fun i ↦ (z i).re
  set v : n → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hu_nn : 0 ≤ u ⬝ᵥ S.mulVec u := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ S.mulVec v := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (by simpa using hS.dotProduct_mulVec_pos hu) hv_nn
  · exact add_pos_of_nonneg_of_pos hu_nn (by simpa using hS.dotProduct_mulVec_pos hv)

private lemma re_star_dotProduct_lyapunov_eigenvector [Fintype n] {A P : Matrix n n ℝ}
    {μ : ℂ} {z : n → ℂ} (hAz : (A.map (algebraMap ℝ ℂ)).mulVec z = μ • z) :
    (star z ⬝ᵥ (((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)).mulVec z)).re =
      2 * μ.re * (star z ⬝ᵥ ((P.map (algebraMap ℝ ℂ)).mulVec z)).re := by
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let Pℂ : Matrix n n ℂ := P.map (algebraMap ℝ ℂ)
  have hmap_sum : (Aᵀ * P + P * A).map (algebraMap ℝ ℂ) = Aℂᴴ * Pℂ + Pℂ * Aℂ := by
    ext i j
    simp [Aℂ, Pℂ, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : star z ⬝ᵥ ((Pℂ * Aℂ).mulVec z) = μ * (star z ⬝ᵥ (Pℂ.mulVec z)) := by
    rw [← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : star z ⬝ᵥ ((Aℂᴴ * Pℂ).mulVec z) = starRingEnd ℂ μ * (star z ⬝ᵥ (Pℂ.mulVec z)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
      hAz, star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def]
  rw [hmap_sum, Matrix.add_mulVec, dotProduct_add, h1, h2, ← add_mul,
    add_comm (starRingEnd ℂ μ) μ, Complex.add_conj]
  exact Complex.re_ofReal_mul (2 * μ.re) (star z ⬝ᵥ (Pℂ.mulVec z))

/-- **Lyapunov's sufficient condition for Hurwitz stability.** If `P` and `-(Aᵀ * P + P * A)` are
positive definite, then `A` is Hurwitz. -/
theorem isHurwitz_of_lyapunov [Fintype n] [DecidableEq n] {A P : Matrix n n ℝ}
    (hP : P.PosDef) (hlyap : (-(Aᵀ * P + P * A)).PosDef) : IsHurwitz A := by
  rw [isHurwitz_iff_forall_eigenvector]
  intro μ z hz hAz
  have hp : 0 < (star z ⬝ᵥ ((P.map (algebraMap ℝ ℂ)).mulVec z)).re := posDef_re_map_pos hP hz
  have hq : 0 < (star z ⬝ᵥ (((-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ)).mulVec z)).re :=
    posDef_re_map_pos hlyap hz
  have hneg :
      (star z ⬝ᵥ (((-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ)).mulVec z)).re =
        -(star z ⬝ᵥ (((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)).mulVec z)).re := by
    have hm : (-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ) =
        -((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) := by ext i j; simp
    rw [hm, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
  rw [hneg, re_star_dotProduct_lyapunov_eigenvector hAz] at hq
  nlinarith

/-- Dual Lyapunov sufficient condition: if `S` and `-(A * S + S * Aᵀ)` are positive definite,
then `A` is Hurwitz. -/
theorem isHurwitz_of_dual_lyapunov [Fintype n] [DecidableEq n] {A S : Matrix n n ℝ}
    (hS : S.PosDef) (hlyap : (-(A * S + S * Aᵀ)).PosDef) : IsHurwitz A := by
  rw [← isHurwitz_transpose_iff]
  exact isHurwitz_of_lyapunov hS (by simpa [Matrix.transpose_transpose] using hlyap)

/-- Continuous-time Lyapunov integral candidate
`∫ t in [0, ∞), exp (t • Aᵀ) * M * exp (t • A)` associated to `(A, M)`. -/
def lyapunovIntegral [Fintype n] [DecidableEq n] (A M : Matrix n n ℝ) : Matrix n n ℝ := by
  open scoped Matrix.Norms.L2Operator in
  exact ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)

open scoped Matrix.Norms.L2Operator in
theorem lyapunovIntegral_def [Fintype n] [DecidableEq n] (A M : Matrix n n ℝ) :
    lyapunovIntegral A M =
      ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A) := by
  rfl

section LyapunovIntegralTheory

open scoped Matrix.Norms.L2Operator

variable [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_l2 (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma hasDerivAt_exp_smul_l2 (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const A t

private lemma hasDerivAt_exp_smul_l2' (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' A t

private lemma hasDerivAt_exp_conj_outer (A M : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aᵀ) * M * NormedSpace.exp (s • A))
      (Aᵀ * (NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)) +
        (NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)) * A) t := by
  have h := ((hasDerivAt_exp_smul_l2' Aᵀ t).mul_const M).mul (hasDerivAt_exp_smul_l2 A t)
  exact h.congr_deriv (by simp only [Matrix.mul_assoc])

private lemma hasDerivAt_exp_conj_inner (A₁ A₂ D : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₁ᵀ) * D * NormedSpace.exp (s • A₂))
      (NormedSpace.exp (t • A₁ᵀ) * (A₁ᵀ * D + D * A₂) * NormedSpace.exp (t • A₂)) t := by
  have h := ((hasDerivAt_exp_smul_l2 A₁ᵀ t).mul_const D).mul (hasDerivAt_exp_smul_l2' A₂ t)
  exact h.congr_deriv (by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc])

private def lyapunovLeftCLM (A : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  { toFun := fun X ↦ Aᵀ * X + X * A
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
    cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const) }

private def transposeL2CLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  { toFun := fun X ↦ Xᵀ
    map_add' := fun X Y ↦ Matrix.transpose_add X Y
    map_smul' := fun _ _ ↦ by simp
    cont := continuous_id.matrix_transpose }

private def quadFormL2CLM (v : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun X ↦ dotProduct v (X.mulVec v)
    map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }

private def entryL2CLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun X ↦ X i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp (continuous_apply i) }

private lemma exists_l2_opNorm_exp_le {A : Matrix n n ℝ} (hA : IsHurwitz A) :
    ∃ K > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨C₀, hC₀, α, hα, hdecay⟩ := hA.exists_exp_decay
  let K : ℝ := (Real.sqrt (Fintype.card n : ℝ) + 1) * C₀
  refine ⟨K, by positivity, α, hα, fun t ht ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv0 : ‖v.ofLp‖ ≤ ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    exact fun i ↦ PiLp.norm_apply_le v i
  have hbound := hdecay t ht v.ofLp
  have hnorm_sq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v‖ ^ 2 ≤
        (Fintype.card n : ℝ) * ‖(NormedSpace.exp (t • A)).mulVec v.ofLp‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v) i‖ ^ 2
        ≤ ∑ _i : n, ‖(NormedSpace.exp (t • A)).mulVec v.ofLp‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v) i =
              ((NormedSpace.exp (t • A)).mulVec v.ofLp) i := by
            rw [Matrix.ofLp_toEuclideanCLM]
          rw [hi]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
      _ = (Fintype.card n : ℝ) * ‖(NormedSpace.exp (t • A)).mulVec v.ofLp‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hnorm_le :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v‖ ≤
        Real.sqrt (Fintype.card n : ℝ) * ‖(NormedSpace.exp (t • A)).mulVec v.ofLp‖ := by
    have hsq := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hsq
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v‖
      ≤ (Real.sqrt (Fintype.card n : ℝ) + 1) * ‖(NormedSpace.exp (t • A)).mulVec v.ofLp‖ :=
        hnorm_le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ ≤ (Real.sqrt (Fintype.card n : ℝ) + 1) * (C₀ * Real.exp (-α * t) * ‖v.ofLp‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (Real.sqrt (Fintype.card n : ℝ) + 1) * (C₀ * Real.exp (-α * t) * ‖v‖) := by gcongr
    _ = K * Real.exp (-α * t) * ‖v‖ := by dsimp [K]; ring

/-- Bochner integrability of `t ↦ exp (t • Aᵀ) * M * exp (t • A)` on `[0, ∞)` for Hurwitz `A`. -/
theorem IsHurwitz.integrableOn_exp_conj {A : Matrix n n ℝ} (hA : IsHurwitz A)
    (M : Matrix n n ℝ) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A))
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, _, α, hα, hdecay⟩ := exists_l2_opNorm_exp_le hA
  have hcont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A) :=
    ((continuous_exp_smul_l2 Aᵀ).mul continuous_const).mul (continuous_exp_smul_l2 A)
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (K ^ 2 * ‖M‖) * Real.exp (-(2 * α) * t)) (Set.Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      ((integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  have hR : ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t) := hdecay t ht0
  have hL : ‖NormedSpace.exp (t • Aᵀ)‖ ≤ K * Real.exp (-α * t) := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp (t • A))).le.trans hR
  have hexp : Real.exp (-α * t) * Real.exp (-α * t) = Real.exp (-(2 * α) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)‖
      ≤ (‖NormedSpace.exp (t • Aᵀ)‖ * ‖M‖) * ‖NormedSpace.exp (t • A)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ((K * Real.exp (-α * t)) * ‖M‖) * (K * Real.exp (-α * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
          (by positivity)
    _ = (K ^ 2 * ‖M‖) * Real.exp (-(2 * α) * t) := by rw [← hexp]; ring

@[simp, grind =]
theorem IsHurwitz.lyapunovIntegral_apply {A : Matrix n n ℝ} (hA : IsHurwitz A) (M : Matrix n n ℝ)
    (i j : n) :
    lyapunovIntegral A M i j =
      ∫ t in Set.Ici (0 : ℝ), (NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)) i j := by
  rw [lyapunovIntegral_def]
  exact ((entryL2CLM i j).integral_comp_comm (hA.integrableOn_exp_conj M)).symm

/-- Homogeneous Sylvester-Lyapunov uniqueness: if `IsHurwitz A₁`, `IsHurwitz A₂`, and
`A₁ᵀ * D + D * A₂ = 0`, then `D = 0`. -/
theorem eq_zero_of_sylvester_eq_zero {A₁ A₂ D : Matrix n n ℝ} (hA₁ : IsHurwitz A₁)
    (hA₂ : IsHurwitz A₂) (hsylv : A₁ᵀ * D + D * A₂ = 0) : D = 0 := by
  let Φ : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • A₁ᵀ) * D * NormedSpace.exp (t • A₂)
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ 0 s := fun s ↦ by
    have hd := hasDerivAt_exp_conj_inner A₁ A₂ D s
    rwa [hsylv, Matrix.mul_zero, Matrix.zero_mul] at hd
  have hΦ_const : ∀ t : ℝ, Φ t = D := fun t ↦ by
    simpa [Φ] using is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
      (fun s ↦ (hΦ_deriv s).deriv) t 0
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
    simpa [Φ, Matrix.zero_mul, Matrix.mul_zero] using
      (hA₁.transpose.tendsto_exp_atTop_zero.mul tendsto_const_nhds).mul
        hA₂.tendsto_exp_atTop_zero
  exact tendsto_const_nhds_iff.mp (hΦ_lim.congr hΦ_const)

/-- Under `IsHurwitz A`, `lyapunovIntegral A M` solves `Aᵀ * P + P * A + M = 0`. -/
theorem IsHurwitz.lyapunovIntegral_eq {A : Matrix n n ℝ} (hA : IsHurwitz A) (M : Matrix n n ℝ) :
    Aᵀ * lyapunovIntegral A M + lyapunovIntegral A M * A + M = 0 := by
  let f : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)
  have hf_int : IntegrableOn f (Set.Ici 0) := hA.integrableOn_exp_conj M
  have hf_ioi : IntegrableOn f (Set.Ioi 0) := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hf_int
  have hdf_ioi : IntegrableOn (fun t ↦ lyapunovLeftCLM A (f t)) (Set.Ioi 0) :=
    (lyapunovLeftCLM A).integrable_comp hf_ioi
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    simpa [f, Matrix.zero_mul, Matrix.mul_zero] using
      (hA.transpose.tendsto_exp_atTop_zero.mul tendsto_const_nhds).mul hA.tendsto_exp_atTop_zero
  have hftc : ∫ t in Set.Ioi (0 : ℝ), lyapunovLeftCLM A (f t) = 0 - f 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_exp_conj_outer A M t)
      hdf_ioi hf_lim
  have hcomm : lyapunovLeftCLM A (lyapunovIntegral A M) =
      ∫ t in Set.Ici (0 : ℝ), lyapunovLeftCLM A (f t) :=
    ((lyapunovLeftCLM A).integral_comp_comm hf_int).symm
  have hlhs : Aᵀ * lyapunovIntegral A M + lyapunovIntegral A M * A =
      lyapunovLeftCLM A (lyapunovIntegral A M) := rfl
  have hf0 : f 0 = M := by simp [f]
  rw [hlhs, hcomm, integral_Ici_eq_integral_Ioi, hftc, hf0, zero_sub, neg_add_cancel]

/-- Symmetry preservation of `lyapunovIntegral`: if `M.IsSymm`, then
`(lyapunovIntegral A M).IsSymm`. -/
theorem isSymm_lyapunovIntegral {A M : Matrix n n ℝ} (hM : M.IsSymm) :
    (lyapunovIntegral A M).IsSymm := by
  let f : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)
  rcases Classical.em (IntegrableOn f (Set.Ici (0 : ℝ))) with hf | hf
  · rw [Matrix.IsSymm, lyapunovIntegral_def]
    have hcomm := (transposeL2CLM (n := n)).integral_comp_comm hf
    change transposeL2CLM (∫ t in Set.Ici (0 : ℝ), f t) = ∫ t in Set.Ici (0 : ℝ), f t
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    change (NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A))ᵀ =
      NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
      ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_transpose, hM.eq, ← Matrix.mul_assoc]
  · rw [Matrix.IsSymm, lyapunovIntegral_def, integral_undef hf, Matrix.transpose_zero]

/-- If `IsHurwitz A` and `M.PosSemidef`, then `(lyapunovIntegral A M).PosSemidef`. -/
theorem IsHurwitz.posSemidef_lyapunovIntegral {A M : Matrix n n ℝ} (hA : IsHurwitz A)
    (hM : M.PosSemidef) :
    (lyapunovIntegral A M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_lyapunovIntegral hM.isHermitian.isSymm),
    fun v ↦ ?_⟩
  rw [star_trivial]
  have hf := hA.integrableOn_exp_conj M
  have hcomm := (quadFormL2CLM v).integral_comp_comm hf
  change 0 ≤ quadFormL2CLM v (lyapunovIntegral A M)
  rw [lyapunovIntegral_def, ← hcomm]
  refine setIntegral_nonneg measurableSet_Ici fun t _ ↦ ?_
  change 0 ≤ dotProduct v ((NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)).mulVec v)
  have hquad : dotProduct v ((NormedSpace.exp (t • Aᵀ) * M * NormedSpace.exp (t • A)).mulVec v) =
      dotProduct ((NormedSpace.exp (t • A)).mulVec v)
        (M.mulVec ((NormedSpace.exp (t • A)).mulVec v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
      Matrix.transpose_transpose]
  rw [hquad]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg _

/-- If `IsHurwitz A` and `M.PosDef`, then `(lyapunovIntegral A M).PosDef`. -/
theorem IsHurwitz.posDef_lyapunovIntegral {A M : Matrix n n ℝ} (hA : IsHurwitz A)
    (hM : M.PosDef) :
    (lyapunovIntegral A M).PosDef := by
  have hpsd := hA.posSemidef_lyapunovIntegral hM.posSemidef
  refine hpsd.posDef_iff_mulVec_injective.mpr ?_
  intro x y hxy
  rw [← sub_eq_zero]
  set v := x - y
  have hPv : (lyapunovIntegral A M).mulVec v = 0 := by
    simp [v, Matrix.mulVec_sub, hxy]
  have hlyap := hA.lyapunovIntegral_eq M
  have hv0 : dotProduct v ((Aᵀ * lyapunovIntegral A M + lyapunovIntegral A M * A + M).mulVec v) =
      0 := by rw [hlyap, Matrix.zero_mulVec, dotProduct_zero]
  have hAtPv : dotProduct v ((Aᵀ * lyapunovIntegral A M).mulVec v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero, dotProduct_zero]
  have hPAv : dotProduct v ((lyapunovIntegral A M * A).mulVec v) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_lyapunovIntegral hM.isHermitian.isSymm).eq, hPv, zero_dotProduct]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, hAtPv, hPAv,
    zero_add, zero_add] at hv0
  by_contra hv_ne
  have hpos : 0 < dotProduct v (M.mulVec v) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv_ne
  linarith

/-- **Lyapunov's necessary condition and unique integral formula.** If `IsHurwitz A`, then for
every `M : Matrix n n ℝ`, `lyapunovIntegral A M` is the unique matrix `P` satisfying
`Aᵀ * P + P * A + M = 0`; moreover `M.PosSemidef → P.PosSemidef` and `M.PosDef → P.PosDef`. -/
theorem existsUnique_lyapunov_of_isHurwitz {A : Matrix n n ℝ} (hA : IsHurwitz A)
    (M : Matrix n n ℝ) :
    (∃! P : Matrix n n ℝ, Aᵀ * P + P * A + M = 0) ∧
      Aᵀ * lyapunovIntegral A M + lyapunovIntegral A M * A + M = 0 ∧
      (M.PosSemidef → (lyapunovIntegral A M).PosSemidef) ∧
      (M.PosDef → (lyapunovIntegral A M).PosDef) := by
  have hex := hA.lyapunovIntegral_eq M
  refine ⟨⟨lyapunovIntegral A M, hex, fun P hP ↦ ?_⟩, hex,
    hA.posSemidef_lyapunovIntegral, hA.posDef_lyapunovIntegral⟩
  refine sub_eq_zero.mp (eq_zero_of_sylvester_eq_zero hA hA ?_)
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have hdiff : (Aᵀ * P - Aᵀ * lyapunovIntegral A M) + (P * A - lyapunovIntegral A M * A) =
      (Aᵀ * P + P * A + M) - (Aᵀ * lyapunovIntegral A M + lyapunovIntegral A M * A + M) := by abel
  rw [hdiff, hP, hex, sub_self]

/-- **Dual continuous Lyapunov equation `A * S + S * Aᵀ + 1 = 0`.** For any Hurwitz matrix `A`,
there exists a unique `S : Matrix n n ℝ` solving `A * S + S * Aᵀ + 1 = 0`, and that unique `S`
satisfies `S.PosDef` and `IsUnit S`. -/
theorem existsUnique_dual_lyapunov_of_isHurwitz {A : Matrix n n ℝ} (hA : IsHurwitz A) :
    ∃! S : Matrix n n ℝ, A * S + S * Aᵀ + 1 = 0 ∧ S.PosDef ∧ IsUnit S := by
  have hAt : IsHurwitz Aᵀ := hA.transpose
  let S₀ : Matrix n n ℝ := lyapunovIntegral Aᵀ 1
  have hS₀_eq : A * S₀ + S₀ * Aᵀ + 1 = 0 := by
    simpa only [S₀, Matrix.transpose_transpose] using hAt.lyapunovIntegral_eq 1
  have hS₀_pd : S₀.PosDef := hAt.posDef_lyapunovIntegral Matrix.PosDef.one
  refine ⟨S₀, ⟨hS₀_eq, hS₀_pd, hS₀_pd.isUnit⟩, fun S ⟨hS_eq, _, _⟩ ↦ ?_⟩
  refine sub_eq_zero.mp (eq_zero_of_sylvester_eq_zero hAt hAt ?_)
  rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
  have hdiff : (A * S - A * S₀) + (S * Aᵀ - S₀ * Aᵀ) =
      (A * S + S * Aᵀ + 1) - (A * S₀ + S₀ * Aᵀ + 1) := by abel
  rw [hdiff, hS_eq, hS₀_eq, sub_self]

end LyapunovIntegralTheory

end MatrixControlAndHurwitz

end Papers.arxiv_2506_16987
