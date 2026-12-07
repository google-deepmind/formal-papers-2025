module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zilong Cui and Ran Gu, "Heuristic Bundle Upper Bound Based Polyhedral Bundle Method for
Semidefinite Programming", arXiv:2510.12374 (v1), https://arxiv.org/abs/2510.12374.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Conic.DualityGap
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Standard Semidefinite Programming and Exact Dual Penalization

This module formalizes the standard-form primal and dual semidefinite programs (SDPs), Slater's
constraint qualification, Karush–Kuhn–Tucker (KKT) optimality, extreme eigenvalues and the exact
nonsmooth dual penalty function, the `svec` inner-product isometry, the positive-semidefinite
condition number, and the relative KKT termination residuals for the polyhedral bundle method.

## Main declarations

- `Papers.arxiv_2510_12374.sdpConstraintOp`,
  `Papers.arxiv_2510_12374.adjoint_sdpConstraintOp_apply`,
  `Papers.arxiv_2510_12374.sdpConstraintOp_surjective_of_linearIndependent`.
- `Papers.arxiv_2510_12374.sdpSlack`, `Papers.arxiv_2510_12374.IsPrimalFeasible`,
  `Papers.arxiv_2510_12374.IsDualFeasible`, `Papers.arxiv_2510_12374.IsPrimalOptimal`,
  `Papers.arxiv_2510_12374.IsDualOptimal`, `Papers.arxiv_2510_12374.SatisfiesKKT`,
  `Papers.arxiv_2510_12374.HasPrimalSlater`, `Papers.arxiv_2510_12374.HasDualSlater`,
  `Papers.arxiv_2510_12374.exists_kkt_of_slater`.
- `Papers.arxiv_2510_12374.maxEig`, `Papers.arxiv_2510_12374.minEig`,
  `Papers.arxiv_2510_12374.maxEigPos`, `Papers.arxiv_2510_12374.quadForm_le_maxEig`,
  `Papers.arxiv_2510_12374.exists_unit_eigenvector_maxEig`,
  `Papers.arxiv_2510_12374.inner_le_maxEig_mul_trace`,
  `Papers.arxiv_2510_12374.maxEig_neg_eq_neg_minEig`,
  `Papers.arxiv_2510_12374.abs_maxEig_sub_le_opNorm`,
  `Papers.arxiv_2510_12374.minEig_eq_neg_maxEig_neg`,
  `Papers.arxiv_2510_12374.minEig_le_quadForm`,
  `Papers.arxiv_2510_12374.exists_unit_eigenvector_minEig`,
  `Papers.arxiv_2510_12374.posSemidef_iff_minEig_nonneg`,
  `Papers.arxiv_2510_12374.maxEigPos_eq_sSup_trace_le_one`,
  `Papers.arxiv_2510_12374.rho_mul_maxEigPos_eq_sSup_trace_le`,
  `Papers.arxiv_2510_12374.dualPenalty`,
  `Papers.arxiv_2510_12374.dualPenalty_eq_neg_inner_add_sSup`,
  `Papers.arxiv_2510_12374.convexOn_dualPenalty`,
  `Papers.arxiv_2510_12374.dualPenalty_eq_neg_inner_of_isDualFeasible`.
- `Papers.arxiv_2510_12374.inner_eq_dotProduct_svec`, `Papers.arxiv_2510_12374.minPosEig`,
  `Papers.arxiv_2510_12374.conditionNumber`.
- `Papers.arxiv_2510_12374.residualDelta1`, `Papers.arxiv_2510_12374.residualDelta2`,
  `Papers.arxiv_2510_12374.residualDelta3`, `Papers.arxiv_2510_12374.residualDelta4`,
  `Papers.arxiv_2510_12374.residualDelta5`, `Papers.arxiv_2510_12374.residualDelta6`,
  `Papers.arxiv_2510_12374.delta2_eq_zero_of_posSemidef`,
  `Papers.arxiv_2510_12374.delta3_eq_zero_of_sdpSlack`,
  `Papers.arxiv_2510_12374.kkt_iff_residuals_zero`.

## Source correspondence

Formalizes Section 1, Sections 2.2–2.3, and Section 3.2 of `arXiv:2510.12374v1`:
- Equations (1.1)–(1.2) (`jcm_template.tex:60,64`): `sdpConstraintOp`, `sdpSlack`,
  `IsPrimalFeasible`, `IsDualFeasible`, `IsPrimalOptimal`, `IsDualOptimal`, `conditionNumber`.
- Equation (1.3), Assumptions 1.1–1.2 (`jcm_template.tex:73,77–88`): `SatisfiesKKT`,
  `HasPrimalSlater`, `HasDualSlater`, `exists_kkt_of_slater`.
- Section 1.4 (Notation, `jcm_template.tex:141–143`): `inner_eq_dotProduct_svec`.
- Equations (2.7)–(2.8) (`jcm_template.tex:204,229`): `maxEig`, `minEig`, `maxEigPos`,
  `maxEigPos_eq_sSup_trace_le_one`, `rho_mul_maxEigPos_eq_sSup_trace_le`, `dualPenalty`,
  `dualPenalty_eq_neg_inner_add_sSup`, `convexOn_dualPenalty`,
  `dualPenalty_eq_neg_inner_of_isDualFeasible`.
- Section 3.2, Equation (3.6) (`jcm_template.tex:399–421`): `residualDelta1`, `residualDelta2`,
  `residualDelta3`, `residualDelta4`, `residualDelta5`, `residualDelta6`,
  `delta2_eq_zero_of_posSemidef`, `delta3_eq_zero_of_sdpSlack`, `kkt_iff_residuals_zero`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_12374

/-! ### 1. Explicit SDP linear constraint operator -/

section ConstraintOperator

variable {m n : ℕ}

/-- Linear constraint operator $\mathcal{A} : \mathbb{S}^n \to \mathbb{R}^m$ formed from a family
`A : Fin m → Matrix.SymmFrobenius (Fin n)` by `(\mathcal{A} X)_i = ⟪A i, X⟫_ℝ`. -/
noncomputable def sdpConstraintOp (A : Fin m → Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun X := WithLp.toLp 2 fun i ↦ ⟪A i, X⟫_ℝ
  map_add' X Y := by
    ext i
    simp [inner_add_right]
  map_smul' r X := by
    ext i
    simp [inner_smul_right]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)

/-- Definitional formula for `Papers.arxiv_2510_12374.sdpConstraintOp`. -/
lemma sdpConstraintOp_def (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) :
    sdpConstraintOp A X = WithLp.toLp 2 fun i ↦ ⟪A i, X⟫_ℝ := by rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_12374.sdpConstraintOp`:
`(sdpConstraintOp A X).ofLp i = ⟪A i, X⟫_ℝ`. -/
@[simp, grind =] lemma sdpConstraintOp_apply (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (i : Fin m) :
    (sdpConstraintOp A X).ofLp i = ⟪A i, X⟫_ℝ := by rfl

/-- Adjoint formula for `Papers.arxiv_2510_12374.sdpConstraintOp`:
$\mathcal{A}^T y = \sum_{i=1}^m y_i A_i$. -/
@[simp, grind =] theorem adjoint_sdpConstraintOp_apply (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (sdpConstraintOp A).adjoint y = ∑ i : Fin m, y.ofLp i • A i := by
  apply ext_inner_left ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sdpConstraintOp_apply, inner_smul_right, RCLike.inner_apply, RCLike.conj_to_real,
    real_inner_comm]

/-- If the constraint matrices `A : Fin m → Matrix.SymmFrobenius (Fin n)` are linearly independent
over `ℝ`, then `sdpConstraintOp A` is surjective (equivalently, has full rank `m`). -/
theorem sdpConstraintOp_surjective_of_linearIndependent
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} (hA : LinearIndependent ℝ A) :
    Function.Surjective (sdpConstraintOp A) := by
  have hinj : Function.Injective (sdpConstraintOp A).adjoint := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [adjoint_sdpConstraintOp_apply] at hy
    have hcoeff := Fintype.linearIndependent_iff.mp hA y.ofLp hy
    ext i
    exact hcoeff i
  have hker : LinearMap.ker (sdpConstraintOp A).adjoint.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrange : LinearMap.range (sdpConstraintOp A).toLinearMap = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    ext y
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, Submodule.mem_bot,
      ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hy
      have hadj : (sdpConstraintOp A).adjoint y = 0 := by
        apply ext_inner_left ℝ
        intro X
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        exact hy X
      change y ∈ LinearMap.ker (sdpConstraintOp A).adjoint.toLinearMap at hadj
      rw [hker] at hadj
      exact hadj
    · rintro rfl X
      exact inner_zero_right _
  intro y
  have hy : y ∈ LinearMap.range (sdpConstraintOp A).toLinearMap := hrange ▸ Submodule.mem_top
  exact hy

end ConstraintOperator

/-! ### 2. Standard-form primal/dual SDP, Slater conditions, and KKT optimality -/

section StandardSDP

variable {m n : ℕ}

/-- Dual slack matrix $S = C - \mathcal{A}^T y \in \mathbb{S}^n$. -/
noncomputable def sdpSlack
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin n) :=
  C - A.adjoint y

/-- Definitional formula for `Papers.arxiv_2510_12374.sdpSlack`. -/
lemma sdpSlack_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    sdpSlack A C y = C - A.adjoint y := by rfl

@[simp, grind =] lemma sdpSlack_add_adjoint
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    sdpSlack A C y + A.adjoint y = C :=
  by rw [sdpSlack_def]; exact sub_add_cancel C (A.adjoint y)

@[simp, grind =] lemma sdpSlack_zero
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) :
    sdpSlack A C 0 = C := by
  simp [sdpSlack_def]

/-- Primal feasibility for the standard SDP: $\mathcal{A} X = b$ and $X \succeq 0$. -/
@[expose] def IsPrimalFeasible
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (X : Matrix.SymmFrobenius (Fin n)) : Prop :=
  A X = b ∧ X.toMatrix.PosSemidef

/-- Definitional equality for `Papers.arxiv_2510_12374.IsPrimalFeasible`. -/
lemma isPrimalFeasible_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (X : Matrix.SymmFrobenius (Fin n)) :
    IsPrimalFeasible A b X = (A X = b ∧ X.toMatrix.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.IsPrimalFeasible`. -/
@[simp, grind =] lemma isPrimalFeasible_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {X : Matrix.SymmFrobenius (Fin n)} :
    IsPrimalFeasible A b X ↔ A X = b ∧ X.toMatrix.PosSemidef := by rfl

/-- Equivalence between `Papers.arxiv_2510_12374.IsPrimalFeasible` and conic feasibility on
`ProperCone.psdCone (Fin n)`. -/
theorem isPrimalFeasible_iff_mem_psdCone_primalFeasible
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {X : Matrix.SymmFrobenius (Fin n)} :
    IsPrimalFeasible A b X ↔ X ∈ (ProperCone.psdCone (Fin n)).primalFeasible A b := by
  rw [isPrimalFeasible_iff, ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff,
    and_comm]

/-- Dual feasibility for the standard SDP: $S = C - \mathcal{A}^T y$ and $S \succeq 0$. -/
@[expose] def IsDualFeasible
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) : Prop :=
  S = sdpSlack A C y ∧ S.toMatrix.PosSemidef

/-- Definitional equality for `Papers.arxiv_2510_12374.IsDualFeasible`. -/
lemma isDualFeasible_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) :
    IsDualFeasible A C y S = (S = sdpSlack A C y ∧ S.toMatrix.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.IsDualFeasible`. -/
@[simp, grind =] lemma isDualFeasible_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)} :
    IsDualFeasible A C y S ↔ S = sdpSlack A C y ∧ S.toMatrix.PosSemidef := by rfl

/-- Equivalence between `Papers.arxiv_2510_12374.IsDualFeasible` and conic dual feasibility on
`ProperCone.psdCone (Fin n)`. -/
theorem isDualFeasible_iff_mem_psdCone_dualFeasible
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)} :
    IsDualFeasible A C y S ↔
      S = sdpSlack A C y ∧ y ∈ (ProperCone.psdCone (Fin n)).dualFeasible A C := by
  rw [isDualFeasible_iff, ProperCone.mem_dualFeasible_psdCone_iff, sdpSlack_def]
  exact ⟨fun ⟨hS, hpsd⟩ ↦ ⟨hS, hS ▸ hpsd⟩, fun ⟨hS, hpsd⟩ ↦ ⟨hS, hS ▸ hpsd⟩⟩

/-- Primal optimality for the standard SDP: `X` is primal feasible and minimizes `⟪C, X⟫_ℝ` over
all primal feasible matrices. -/
@[expose] def IsPrimalOptimal
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n)) : Prop :=
  IsPrimalFeasible A b X ∧ ∀ X', IsPrimalFeasible A b X' → ⟪C, X⟫_ℝ ≤ ⟪C, X'⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2510_12374.IsPrimalOptimal`. -/
lemma isPrimalOptimal_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n)) :
    IsPrimalOptimal A b C X =
      (IsPrimalFeasible A b X ∧ ∀ X', IsPrimalFeasible A b X' → ⟪C, X⟫_ℝ ≤ ⟪C, X'⟫_ℝ) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.IsPrimalOptimal`. -/
@[simp, grind =] lemma isPrimalOptimal_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)} :
    IsPrimalOptimal A b C X ↔
      IsPrimalFeasible A b X ∧ ∀ X', IsPrimalFeasible A b X' → ⟪C, X⟫_ℝ ≤ ⟪C, X'⟫_ℝ := by rfl

/-- Equivalence between `Papers.arxiv_2510_12374.IsPrimalOptimal` and
`ProperCone.IsPrimalOptimal` on `ProperCone.psdCone (Fin n)`. -/
theorem isPrimalOptimal_iff_psdCone
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)} :
    IsPrimalOptimal A b C X ↔ (ProperCone.psdCone (Fin n)).IsPrimalOptimal A b C X := by
  simp only [isPrimalOptimal_iff, ProperCone.isPrimalOptimal_iff,
    isPrimalFeasible_iff_mem_psdCone_primalFeasible]

/-- Dual optimality for the standard SDP (written in minimization form `-⟪b, y⟫_ℝ`): `(y, S)` is
dual feasible and minimizes `-⟪b, y⟫_ℝ` (equivalently, maximizes `⟪b, y⟫_ℝ`) over all dual
feasible pairs. -/
@[expose] def IsDualOptimal
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) : Prop :=
  IsDualFeasible A C y S ∧ ∀ y' S', IsDualFeasible A C y' S' → -⟪b, y⟫_ℝ ≤ -⟪b, y'⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2510_12374.IsDualOptimal`. -/
lemma isDualOptimal_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) :
    IsDualOptimal A b C y S =
      (IsDualFeasible A C y S ∧
        ∀ y' S', IsDualFeasible A C y' S' → -⟪b, y⟫_ℝ ≤ -⟪b, y'⟫_ℝ) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.IsDualOptimal`. -/
@[simp, grind =] lemma isDualOptimal_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)} :
    IsDualOptimal A b C y S ↔
      IsDualFeasible A C y S ∧ ∀ y' S', IsDualFeasible A C y' S' → -⟪b, y⟫_ℝ ≤ -⟪b, y'⟫_ℝ := by rfl

/-- Equivalence between `Papers.arxiv_2510_12374.IsDualOptimal` and `ProperCone.IsDualOptimal` on
`ProperCone.psdCone (Fin n)`. -/
theorem isDualOptimal_iff_psdCone
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)} :
    IsDualOptimal A b C y S ↔
      S = sdpSlack A C y ∧ (ProperCone.psdCone (Fin n)).IsDualOptimal A b C y := by
  rw [isDualOptimal_iff, isDualFeasible_iff_mem_psdCone_dualFeasible, ProperCone.isDualOptimal_iff]
  constructor
  · rintro ⟨⟨hS, hy⟩, hmin⟩
    refine ⟨hS, hy, fun y' hy' ↦ ?_⟩
    have hle := hmin y' (sdpSlack A C y')
      (isDualFeasible_iff_mem_psdCone_dualFeasible.mpr ⟨rfl, hy'⟩)
    linarith
  · rintro ⟨hS, hy, hmax⟩
    refine ⟨⟨hS, hy⟩, fun y' S' hfeas ↦ ?_⟩
    have hy' := (isDualFeasible_iff_mem_psdCone_dualFeasible.mp hfeas).2
    linarith [hmax y' hy']

/-- KKT optimality conditions for the primal–dual SDP pair:
$\mathcal{A} X - b = 0$, $\mathcal{A}^T y + S - C = 0$, $\langle X, S \rangle = 0$,
$X \succeq 0$, $S \succeq 0$. -/
@[expose] def SatisfiesKKT
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) : Prop :=
  IsPrimalFeasible A b X ∧ IsDualFeasible A C y S ∧ ⟪X, S⟫_ℝ = 0

/-- Definitional equality for `Papers.arxiv_2510_12374.SatisfiesKKT`. -/
lemma satisfiesKKT_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) :
    SatisfiesKKT A b C X y S =
      (IsPrimalFeasible A b X ∧ IsDualFeasible A C y S ∧ ⟪X, S⟫_ℝ = 0) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.SatisfiesKKT`. -/
@[simp, grind =] lemma satisfiesKKT_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)} :
    SatisfiesKKT A b C X y S ↔
      IsPrimalFeasible A b X ∧ IsDualFeasible A C y S ∧ ⟪X, S⟫_ℝ = 0 := by rfl

/-- Primal Slater condition: there exists a strictly positive definite $X_0 \succ 0$ with
$\mathcal{A} X_0 = b$. -/
@[expose] def HasPrimalSlater
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ X₀ : Matrix.SymmFrobenius (Fin n), A X₀ = b ∧ X₀.toMatrix.PosDef

/-- Definitional equality for `Papers.arxiv_2510_12374.HasPrimalSlater`. -/
lemma hasPrimalSlater_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    HasPrimalSlater A b =
      (∃ X₀ : Matrix.SymmFrobenius (Fin n), A X₀ = b ∧ X₀.toMatrix.PosDef) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.HasPrimalSlater`. -/
@[simp, grind =] lemma hasPrimalSlater_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} :
    HasPrimalSlater A b ↔
      ∃ X₀ : Matrix.SymmFrobenius (Fin n), A X₀ = b ∧ X₀.toMatrix.PosDef := by rfl

/-- Equivalence between `Papers.arxiv_2510_12374.HasPrimalSlater` and
`ProperCone.HasPrimalSlater` on `ProperCone.psdCone (Fin n)`. -/
theorem hasPrimalSlater_iff_psdCone
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} :
    HasPrimalSlater A b ↔ (ProperCone.psdCone (Fin n)).HasPrimalSlater A b := by
  rw [hasPrimalSlater_iff, ProperCone.hasPrimalSlater_psdCone_iff]
  exact exists_congr fun _ ↦ and_comm

/-- Dual Slater condition: there exists $(y_0, S_0)$ with $S_0 = C - \mathcal{A}^T y_0$ and
$S_0 \succ 0$. -/
@[expose] def HasDualSlater
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) : Prop :=
  ∃ (y₀ : EuclideanSpace ℝ (Fin m)) (S₀ : Matrix.SymmFrobenius (Fin n)),
    S₀ = sdpSlack A C y₀ ∧ S₀.toMatrix.PosDef

/-- Definitional equality for `Papers.arxiv_2510_12374.HasDualSlater`. -/
lemma hasDualSlater_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n)) :
    HasDualSlater A C =
      (∃ (y₀ : EuclideanSpace ℝ (Fin m)) (S₀ : Matrix.SymmFrobenius (Fin n)),
        S₀ = sdpSlack A C y₀ ∧ S₀.toMatrix.PosDef) := by rfl

/-- Characterization of `Papers.arxiv_2510_12374.HasDualSlater`. -/
@[simp, grind =] lemma hasDualSlater_iff
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} :
    HasDualSlater A C ↔
      ∃ (y₀ : EuclideanSpace ℝ (Fin m)) (S₀ : Matrix.SymmFrobenius (Fin n)),
        S₀ = sdpSlack A C y₀ ∧ S₀.toMatrix.PosDef := by rfl

/-- Equivalence between `Papers.arxiv_2510_12374.HasDualSlater` and
`ProperCone.HasDualSlater` on `ProperCone.psdCone (Fin n)`. -/
theorem hasDualSlater_iff_psdCone
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} :
    HasDualSlater A C ↔ (ProperCone.psdCone (Fin n)).HasDualSlater A C := by
  rw [hasDualSlater_iff, ProperCone.hasDualSlater_psdCone_iff]
  constructor
  · rintro ⟨y₀, S₀, rfl, hpd⟩
    exact ⟨y₀, hpd⟩
  · rintro ⟨y₀, hpd⟩
    exact ⟨y₀, sdpSlack A C y₀, rfl, hpd⟩

/-- Exact duality gap identity: for primal feasible `X` and `S = sdpSlack A C y`,
`⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = ⟪X, S⟫_ℝ`. -/
theorem inner_sub_inner_eq_inner_slack
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)}
    (hX : IsPrimalFeasible A b X) (hS : S = sdpSlack A C y) :
    ⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ = ⟪X, S⟫_ℝ := by
  rw [hS, sdpSlack_def]
  exact ProperCone.sub_inner_eq_inner_dualSlack
    (isPrimalFeasible_iff_mem_psdCone_primalFeasible.mp hX)

/-- Weak SDP duality: for any primal feasible `X` and dual feasible `(y, S)`,
`⟪b, y⟫_ℝ ≤ ⟪C, X⟫_ℝ`. -/
theorem weak_duality
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)}
    (hX : IsPrimalFeasible A b X) (hy : IsDualFeasible A C y S) :
    ⟪b, y⟫_ℝ ≤ ⟪C, X⟫_ℝ :=
  ProperCone.weak_duality_of_mem
    (isPrimalFeasible_iff_mem_psdCone_primalFeasible.mp hX)
    (isDualFeasible_iff_mem_psdCone_dualFeasible.mp hy).2

/-- **Slater strong duality and KKT existence**: under both primal and dual Slater conditions,
there exists a KKT triple `(X, y, S)` such that `X` is primal optimal, `(y, S)` is dual optimal,
strong duality `⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ` holds, and complementary slackness
`X.toMatrix * S.toMatrix = 0` holds. -/
theorem exists_kkt_of_slater
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)}
    (hP : HasPrimalSlater A b) (hD : HasDualSlater A C) :
    ∃ (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m))
      (S : Matrix.SymmFrobenius (Fin n)),
      SatisfiesKKT A b C X y S ∧ IsPrimalOptimal A b C X ∧ IsDualOptimal A b C y S ∧
        ⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ ∧ X.toMatrix * S.toMatrix = 0 := by
  obtain ⟨_, _, _, X, y, hXopt, hyopt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (hasPrimalSlater_iff_psdCone.mp hP) (hasDualSlater_iff_psdCone.mp hD)
  let S : Matrix.SymmFrobenius (Fin n) := sdpSlack A C y
  have hXp : IsPrimalOptimal A b C X := isPrimalOptimal_iff_psdCone.mpr hXopt
  have hYd : IsDualOptimal A b C y S := isDualOptimal_iff_psdCone.mpr ⟨rfl, hyopt⟩
  have hcomplS : ⟪X, S⟫_ℝ = 0 := hcompl
  have hgap : ⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ := by
    have hsub := inner_sub_inner_eq_inner_slack hXp.1 (rfl : S = sdpSlack A C y)
    linarith
  have hmul : X.toMatrix * S.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone
      (ProperCone.mem_psdCone_iff.mpr hXp.1.2)
      (ProperCone.mem_psdCone_iff.mpr hYd.1.2)).mp hcomplS
  exact ⟨X, y, S, ⟨hXp.1, hYd.1, hcomplS⟩, hXp, hYd, hgap, hmul⟩

end StandardSDP

/-! ### 3. Extreme eigenvalues and the exact dual penalty function -/

section EigenvaluesAndPenalty

variable {n : ℕ}

/-- Largest eigenvalue $\lambda_{\max}(M)$ of a symmetric matrix `M : Matrix.SymmFrobenius (Fin n)`
for `n ≠ 0`, defined as the first entry of the antitone eigenvalue vector `eigenvalues₀`. -/
noncomputable def maxEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  M.isHermitian_toMatrix.eigenvalues₀ ⟨0, by simp [NeZero.pos n]⟩

/-- Definitional formula for `Papers.arxiv_2510_12374.maxEig`. -/
lemma maxEig_def [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    maxEig M = M.isHermitian_toMatrix.eigenvalues₀ ⟨0, by simp [NeZero.pos n]⟩ := by rfl

/-- Smallest eigenvalue $\lambda_{\min}(M)$ of a symmetric matrix `M : Matrix.SymmFrobenius (Fin n)`
for `n ≠ 0`, defined as the last entry of the antitone eigenvalue vector `eigenvalues₀`. -/
noncomputable def minEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  M.isHermitian_toMatrix.eigenvalues₀
    ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) zero_lt_one]⟩

/-- Definitional formula for `Papers.arxiv_2510_12374.minEig`. -/
lemma minEig_def [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    minEig M =
      M.isHermitian_toMatrix.eigenvalues₀
        ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) zero_lt_one]⟩ := by rfl

/-- Positive part of the largest eigenvalue $\max\{\lambda_{\max}(M), 0\}$. -/
@[expose] noncomputable def maxEigPos [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  max (maxEig M) 0

/-- Definitional formula for `Papers.arxiv_2510_12374.maxEigPos`. -/
lemma maxEigPos_def [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    maxEigPos M = max (maxEig M) 0 := by rfl

private lemma eigenvalues_le_maxEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    M.isHermitian_toMatrix.eigenvalues i ≤ maxEig M := by
  rw [maxEig_def, Matrix.IsHermitian.eigenvalues]
  exact M.isHermitian_toMatrix.eigenvalues₀_antitone (Fin.zero_le _)

private lemma minEig_le_eigenvalues [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    minEig M ≤ M.isHermitian_toMatrix.eigenvalues i := by
  rw [minEig_def, Matrix.IsHermitian.eigenvalues]
  apply M.isHermitian_toMatrix.eigenvalues₀_antitone
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (by simp)).symm
  let idx : Fin (Fintype.card (Fin n)) := e i
  change idx.val ≤ n - 1
  have hlt : idx.val < Fintype.card (Fin n) := idx.isLt
  simp only [Fintype.card_fin] at hlt
  omega

private lemma quadForm_eq_sum_eigenvalues (M : Matrix.SymmFrobenius (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) =
      ∑ i : Fin n, M.isHermitian_toMatrix.eigenvalues i *
        ((M.isHermitian_toMatrix.eigenvectorBasis.repr v).ofLp i) ^ 2 := by
  let b := M.isHermitian_toMatrix.eigenvectorBasis
  have hinner : v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) =
      ⟪v, Matrix.toEuclideanLin M.toMatrix v⟫_ℝ := by
    rw [← Matrix.SymmFrobenius.inner_outerSelf_left,
      Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
  rw [hinner, ← b.repr.inner_map_map, PiLp.inner_apply]
  have hMv : ∀ i : Fin n,
      (b.repr (Matrix.toEuclideanLin M.toMatrix v)).ofLp i =
        M.isHermitian_toMatrix.eigenvalues i * (b.repr v).ofLp i := by
    intro i
    have hv_sum : v = ∑ j : Fin n, (b.repr v).ofLp j • b j := (b.sum_repr v).symm
    have hT : Matrix.toEuclideanLin M.toMatrix v =
        ∑ j : Fin n, ((b.repr v).ofLp j * M.isHermitian_toMatrix.eigenvalues j) • b j := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      have hbj : Matrix.toEuclideanLin M.toMatrix (b j) =
          M.isHermitian_toMatrix.eigenvalues j • b j := by
        ext k
        simpa [Matrix.toLpLin_apply] using
          congrFun (M.isHermitian_toMatrix.mulVec_eigenvectorBasis j) k
      rw [hbj, smul_smul]
    rw [hT, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, OrthonormalBasis.repr_self, PiLp.ofLp_single, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, hMv i]
  ring

/-- Rayleigh upper bound: for every `v : EuclideanSpace ℝ (Fin n)`,
`vᵀ M v ≤ maxEig M * ‖v‖ ^ 2`. -/
theorem quadForm_le_maxEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) ≤ maxEig M * ‖v‖ ^ 2 := by
  let b := M.isHermitian_toMatrix.eigenvectorBasis
  rw [quadForm_eq_sum_eigenvalues]
  have hnorm : ∑ i : Fin n, ((b.repr v).ofLp i) ^ 2 = ‖v‖ ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq (b.repr v)
    rw [b.repr.norm_map] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  calc ∑ i : Fin n, M.isHermitian_toMatrix.eigenvalues i * ((b.repr v).ofLp i) ^ 2
      ≤ ∑ i : Fin n, maxEig M * ((b.repr v).ofLp i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (eigenvalues_le_maxEig M i) (sq_nonneg _)
    _ = maxEig M * ∑ i : Fin n, ((b.repr v).ofLp i) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = maxEig M * ‖v‖ ^ 2 := by rw [hnorm]

/-- Rayleigh lower bound: for every `v : EuclideanSpace ℝ (Fin n)`,
`minEig M * ‖v‖ ^ 2 ≤ vᵀ M v`. -/
theorem minEig_le_quadForm [NeZero n] (M : Matrix.SymmFrobenius (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    minEig M * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) := by
  let b := M.isHermitian_toMatrix.eigenvectorBasis
  rw [quadForm_eq_sum_eigenvalues]
  have hnorm : ∑ i : Fin n, ((b.repr v).ofLp i) ^ 2 = ‖v‖ ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq (b.repr v)
    rw [b.repr.norm_map] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  calc minEig M * ‖v‖ ^ 2
      = minEig M * ∑ i : Fin n, ((b.repr v).ofLp i) ^ 2 := by rw [hnorm]
    _ = ∑ i : Fin n, minEig M * ((b.repr v).ofLp i) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, M.isHermitian_toMatrix.eigenvalues i * ((b.repr v).ofLp i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (minEig_le_eigenvalues M i) (sq_nonneg _)

/-- Attainment of `maxEig M`: there exists a unit eigenvector `v` of `M` with eigenvalue
`maxEig M` and quadratic form `vᵀ M v = maxEig M`. -/
theorem exists_unit_eigenvector_maxEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp ∧
      v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) = maxEig M := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp)
  let i₀ : Fin n := e ⟨0, by simp [NeZero.pos n]⟩
  let v : EuclideanSpace ℝ (Fin n) := M.isHermitian_toMatrix.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := M.isHermitian_toMatrix.eigenvectorBasis.orthonormal.1 i₀
  have heig : M.isHermitian_toMatrix.eigenvalues i₀ = maxEig M := by
    simp [Matrix.IsHermitian.eigenvalues, maxEig_def, i₀, e]
  have hvec : M.toMatrix *ᵥ v.ofLp = maxEig M • v.ofLp := by
    rw [← heig]
    exact M.isHermitian_toMatrix.mulVec_eigenvectorBasis i₀
  have hquad : v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) = maxEig M := by
    rw [hvec, dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hvv, hv_norm, one_pow, mul_one]
  exact ⟨v, hv_norm, hvec, hquad⟩

/-- Attainment of `minEig M`: there exists a unit eigenvector `v` of `M` with eigenvalue
`minEig M` and quadratic form `vᵀ M v = minEig M`. -/
theorem exists_unit_eigenvector_minEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      M.toMatrix *ᵥ v.ofLp = minEig M • v.ofLp ∧
      v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) = minEig M := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp)
  let i₀ : Fin n := e ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) zero_lt_one]⟩
  let v : EuclideanSpace ℝ (Fin n) := M.isHermitian_toMatrix.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := M.isHermitian_toMatrix.eigenvectorBasis.orthonormal.1 i₀
  have heig : M.isHermitian_toMatrix.eigenvalues i₀ = minEig M := by
    simp [Matrix.IsHermitian.eigenvalues, minEig_def, i₀, e]
  have hvec : M.toMatrix *ᵥ v.ofLp = minEig M • v.ofLp := by
    rw [← heig]
    exact M.isHermitian_toMatrix.mulVec_eigenvectorBasis i₀
  have hquad : v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp) = minEig M := by
    rw [hvec, dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hvv, hv_norm, one_pow, mul_one]
  exact ⟨v, hv_norm, hvec, hquad⟩

/-- Negation duality between largest and smallest eigenvalues:
`maxEig (-M) = -minEig M`. -/
theorem maxEig_neg_eq_neg_minEig [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    maxEig (-M) = -minEig M := by
  apply le_antisymm
  · obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_maxEig (-M)
    have hlow := minEig_le_quadForm M v
    rw [hv1, one_pow, mul_one] at hlow
    have hneg : v.ofLp ⬝ᵥ ((-M).toMatrix *ᵥ v.ofLp) = -(v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp)) := by
      simp [map_neg, Matrix.neg_mulVec, dotProduct_neg]
    linarith
  · obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_minEig M
    have hup := quadForm_le_maxEig (-M) v
    rw [hv1, one_pow, mul_one] at hup
    have hneg : v.ofLp ⬝ᵥ ((-M).toMatrix *ᵥ v.ofLp) = -(v.ofLp ⬝ᵥ (M.toMatrix *ᵥ v.ofLp)) := by
      simp [map_neg, Matrix.neg_mulVec, dotProduct_neg]
    linarith

/-- Negation duality in reverse direction: `minEig M = -maxEig (-M)`. -/
theorem minEig_eq_neg_maxEig_neg [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    minEig M = -maxEig (-M) := by
  rw [maxEig_neg_eq_neg_minEig, neg_neg]

/-- Positive semidefiniteness characterization via the smallest eigenvalue:
`M.toMatrix.PosSemidef ↔ 0 ≤ minEig M`. -/
theorem posSemidef_iff_minEig_nonneg [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    M.toMatrix.PosSemidef ↔ 0 ≤ minEig M := by
  rw [Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
  constructor
  · intro h
    obtain ⟨v, _, _, hvq⟩ := exists_unit_eigenvector_minEig M
    have hv := h v
    rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
      Matrix.SymmFrobenius.inner_outerSelf_left, hvq] at hv
    exact hv
  · intro hmin v
    rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
      Matrix.SymmFrobenius.inner_outerSelf_left]
    exact (mul_nonneg hmin (sq_nonneg ‖v‖)).trans (minEig_le_quadForm M v)

/-- Trace upper bound against positive semidefinite matrices: for any `X ⪰ 0`,
`⟪X, M⟫_ℝ ≤ maxEig M * X.toMatrix.trace`. -/
theorem inner_le_maxEig_mul_trace [NeZero n] {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X.toMatrix.PosSemidef) (M : Matrix.SymmFrobenius (Fin n)) :
    ⟪X, M⟫_ℝ ≤ maxEig M * X.toMatrix.trace := by
  let S : Matrix.SymmFrobenius (Fin n) :=
    Matrix.SymmFrobenius.ofIsSymm (maxEig M • (1 : Matrix (Fin n) (Fin n) ℝ) - M.toMatrix)
      ((Matrix.isSymm_one.smul (maxEig M)).sub M.isSymm_toMatrix)
  have hS_psd : S.toMatrix.PosSemidef := by
    rw [Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
    intro v
    rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp,
      Matrix.SymmFrobenius.inner_outerSelf_left]
    simp only [S, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hvv]
    linarith [quadForm_le_maxEig M v]
  have hnn : 0 ≤ ⟪X, S⟫_ℝ :=
    ProperCone.inner_nonneg_of_mem_psdCone
      (ProperCone.mem_psdCone_iff.mpr hX) (ProperCone.mem_psdCone_iff.mpr hS_psd)
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul] at hnn
  have htr : (X.toMatrix * S.toMatrix).trace =
      maxEig M * X.toMatrix.trace - ⟪X, M⟫_ℝ := by
    simp only [S, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.SymmFrobenius.inner_eq_trace_mul]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Weyl perturbation bound for the largest eigenvalue under the `ℓ₂` operator norm:
`|maxEig M - maxEig N| ≤ ‖(M - N).toMatrix‖`. -/
theorem abs_maxEig_sub_le_opNorm [NeZero n] (M N : Matrix.SymmFrobenius (Fin n)) :
    |maxEig M - maxEig N| ≤ ‖(M - N).toMatrix‖ := by
  have hstep : ∀ A B : Matrix.SymmFrobenius (Fin n),
      maxEig A - maxEig B ≤ ‖(A - B).toMatrix‖ := by
    intro A B
    obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_maxEig A
    have hB := quadForm_le_maxEig B v
    rw [hv1, one_pow, mul_one] at hB
    have hdiff : v.ofLp ⬝ᵥ (A.toMatrix *ᵥ v.ofLp) - v.ofLp ⬝ᵥ (B.toMatrix *ᵥ v.ofLp) =
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B).toMatrix v⟫_ℝ := by
      rw [Matrix.inner_toEuclideanCLM, map_sub, Matrix.sub_mulVec, dotProduct_sub]
    have hbound : ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B).toMatrix v⟫_ℝ ≤
        ‖(A - B).toMatrix‖ := by
      calc ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B).toMatrix v⟫_ℝ
          ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B).toMatrix v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B).toMatrix‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B).toMatrix).le_opNorm v) (norm_nonneg v)
        _ = ‖(A - B).toMatrix‖ := by
            rw [hv1, Matrix.l2_opNorm_toEuclideanCLM]
            ring
    linarith
  rw [abs_le]
  refine ⟨?_, hstep M N⟩
  have h2 := hstep N M
  have hneg : ‖(N - M).toMatrix‖ = ‖(M - N).toMatrix‖ := by
    rw [show (N - M).toMatrix = -(M - N).toMatrix by rw [← map_neg, neg_sub], norm_neg]
  linarith

/-- Variational characterization of $\max\{\lambda_{\max}(M), 0\}$:
`maxEigPos M = sSup {⟪X, M⟫_ℝ | X ⪰ 0, tr(X) ≤ 1}`. -/
theorem maxEigPos_eq_sSup_trace_le_one [NeZero n] (M : Matrix.SymmFrobenius (Fin n)) :
    maxEigPos M =
      sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, M⟫_ℝ) ''
        {X : Matrix.SymmFrobenius (Fin n) | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ 1}) := by
  let S : Set (Matrix.SymmFrobenius (Fin n)) :=
    {X | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ 1}
  have h0S : (0 : Matrix.SymmFrobenius (Fin n)) ∈ S := by
    simp [S, Matrix.PosSemidef.zero]
  have hne : ((fun X ↦ ⟪X, M⟫_ℝ) '' S).Nonempty :=
    ⟨⟪(0 : Matrix.SymmFrobenius (Fin n)), M⟫_ℝ, 0, h0S, rfl⟩
  have hle : ∀ X ∈ S, ⟪X, M⟫_ℝ ≤ maxEigPos M := by
    rintro X ⟨hXpsd, hXtr⟩
    have htr0 : 0 ≤ X.toMatrix.trace := hXpsd.trace_nonneg
    calc ⟪X, M⟫_ℝ
        ≤ maxEig M * X.toMatrix.trace := inner_le_maxEig_mul_trace hXpsd M
      _ ≤ maxEigPos M * X.toMatrix.trace :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) htr0
      _ ≤ maxEigPos M * 1 :=
          mul_le_mul_of_nonneg_left hXtr (le_max_right _ _)
      _ = maxEigPos M := mul_one _
  have hbdd : BddAbove ((fun X ↦ ⟪X, M⟫_ℝ) '' S) :=
    ⟨maxEigPos M, by rintro _ ⟨X, hX, rfl⟩; exact hle X hX⟩
  apply le_antisymm
  · rw [maxEigPos_def]
    refine max_le ?_ ?_
    · obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_maxEig M
      let Xv := Matrix.SymmFrobenius.outerSelf v
      have hXv_tr : Xv.toMatrix.trace = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq v
        rw [hv1, one_pow] at hsq
        simp only [Xv, Matrix.trace, Matrix.diag_apply,
          Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
        simpa [sq, Real.norm_eq_abs, sq_abs] using hsq.symm
      have hXvS : Xv ∈ S :=
        ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf v, hXv_tr.le⟩
      have hinner : ⟪Xv, M⟫_ℝ = maxEig M := by
        rw [Matrix.SymmFrobenius.inner_outerSelf_left, hvq]
      exact hinner ▸ le_csSup hbdd ⟨Xv, hXvS, rfl⟩
    · have h0 : ⟪(0 : Matrix.SymmFrobenius (Fin n)), M⟫_ℝ = 0 := inner_zero_left M
      exact h0 ▸ le_csSup hbdd ⟨0, h0S, rfl⟩
  · exact csSup_le hne (by rintro _ ⟨X, hX, rfl⟩; exact hle X hX)

/-- Scaled variational characterization for any $\rho \ge 0$:
`ρ * maxEigPos M = sSup {⟪X, M⟫_ℝ | X ⪰ 0, tr(X) ≤ ρ}`. -/
theorem rho_mul_maxEigPos_eq_sSup_trace_le [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (M : Matrix.SymmFrobenius (Fin n)) :
    ρ * maxEigPos M =
      sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, M⟫_ℝ) ''
        {X : Matrix.SymmFrobenius (Fin n) | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ ρ}) := by
  let Sρ : Set (Matrix.SymmFrobenius (Fin n)) :=
    {X | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ ρ}
  have h0S : (0 : Matrix.SymmFrobenius (Fin n)) ∈ Sρ := by
    simp [Sρ, Matrix.PosSemidef.zero, hρ]
  have hne : ((fun X ↦ ⟪X, M⟫_ℝ) '' Sρ).Nonempty :=
    ⟨⟪(0 : Matrix.SymmFrobenius (Fin n)), M⟫_ℝ, 0, h0S, rfl⟩
  have hle : ∀ X ∈ Sρ, ⟪X, M⟫_ℝ ≤ ρ * maxEigPos M := by
    rintro X ⟨hXpsd, hXtr⟩
    have htr0 : 0 ≤ X.toMatrix.trace := hXpsd.trace_nonneg
    calc ⟪X, M⟫_ℝ
        ≤ maxEig M * X.toMatrix.trace := inner_le_maxEig_mul_trace hXpsd M
      _ ≤ maxEigPos M * X.toMatrix.trace :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) htr0
      _ ≤ maxEigPos M * ρ := mul_le_mul_of_nonneg_left hXtr (le_max_right _ _)
      _ = ρ * maxEigPos M := mul_comm _ _
  have hbdd : BddAbove ((fun X ↦ ⟪X, M⟫_ℝ) '' Sρ) :=
    ⟨ρ * maxEigPos M, by rintro _ ⟨X, hX, rfl⟩; exact hle X hX⟩
  apply le_antisymm
  · rcases le_or_gt (maxEig M) 0 with hle0 | hpos
    · have hm0 : maxEigPos M = 0 := max_eq_right hle0
      rw [hm0, mul_zero]
      have h0 : ⟪(0 : Matrix.SymmFrobenius (Fin n)), M⟫_ℝ = 0 := inner_zero_left M
      exact h0 ▸ le_csSup hbdd ⟨0, h0S, rfl⟩
    · have hm : maxEigPos M = maxEig M := max_eq_left hpos.le
      rw [hm]
      obtain ⟨v, hv1, _, hvq⟩ := exists_unit_eigenvector_maxEig M
      let Xv := ρ • Matrix.SymmFrobenius.outerSelf v
      have hXv_psd : Xv.toMatrix.PosSemidef := by
        rw [map_smul]
        exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf v).smul hρ
      have hXv_tr : Xv.toMatrix.trace = ρ := by
        have hsq := EuclideanSpace.norm_sq_eq v
        rw [hv1, one_pow] at hsq
        rw [map_smul, Matrix.trace_smul, smul_eq_mul]
        have htr1 : (Matrix.SymmFrobenius.outerSelf v).toMatrix.trace = 1 := by
          simp only [Matrix.trace, Matrix.diag_apply,
            Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
          simpa [sq, Real.norm_eq_abs, sq_abs] using hsq.symm
        rw [htr1, mul_one]
      have hXvS : Xv ∈ Sρ := ⟨hXv_psd, hXv_tr.le⟩
      have hinner : ⟪Xv, M⟫_ℝ = ρ * maxEig M := by
        rw [inner_smul_left, RCLike.conj_to_real, Matrix.SymmFrobenius.inner_outerSelf_left, hvq]
      exact hinner ▸ le_csSup hbdd ⟨Xv, hXvS, rfl⟩
  · exact csSup_le hne (by rintro _ ⟨X, hX, rfl⟩; exact hle X hX)

/-- Exact nonsmooth dual penalty function
$F(y) = -b^T y + \rho \max\{\lambda_{\max}(\mathcal{A}^T y - C), 0\}$. -/
noncomputable def dualPenalty {m : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) (ρ : ℝ) [NeZero n]
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -⟪b, y⟫_ℝ + ρ * maxEigPos (A.adjoint y - C)

/-- Definitional formula for `Papers.arxiv_2510_12374.dualPenalty`. -/
lemma dualPenalty_def {m : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) (ρ : ℝ) [NeZero n]
    (y : EuclideanSpace ℝ (Fin m)) :
    dualPenalty A b C ρ y = -⟪b, y⟫_ℝ + ρ * maxEigPos (A.adjoint y - C) := by rfl

/-- Variational reformulation of the dual penalty function for $\rho \ge 0$:
`dualPenalty A b C ρ y = -⟪b, y⟫_ℝ + sSup {⟪X, A.adjoint y - C⟫_ℝ | X ⪰ 0, tr(X) ≤ ρ}`. -/
theorem dualPenalty_eq_neg_inner_add_sSup {m : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [NeZero n] (y : EuclideanSpace ℝ (Fin m)) :
    dualPenalty A b C ρ y =
      -⟪b, y⟫_ℝ +
        sSup ((fun X : Matrix.SymmFrobenius (Fin n) ↦ ⟪X, A.adjoint y - C⟫_ℝ) ''
          {X : Matrix.SymmFrobenius (Fin n) | X.toMatrix.PosSemidef ∧ X.toMatrix.trace ≤ ρ}) := by
  rw [dualPenalty_def, rho_mul_maxEigPos_eq_sSup_trace_le hρ]

/-- Convexity of the dual penalty function `dualPenalty A b C ρ` on `Set.univ` for $\rho \ge 0$. -/
theorem convexOn_dualPenalty {m : ℕ}
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [NeZero n] :
    ConvexOn ℝ Set.univ (dualPenalty A b C ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b₀ ha hb hab ↦ ?_⟩
  simp only [dualPenalty_def, smul_eq_mul]
  have hlin : -⟪b, a • x + b₀ • y⟫_ℝ = a * (-⟪b, x⟫_ℝ) + b₀ * (-⟪b, y⟫_ℝ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hsub : A.adjoint (a • x + b₀ • y) - C =
      a • (A.adjoint x - C) + b₀ • (A.adjoint y - C) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc a • A.adjoint x + b₀ • A.adjoint y - C
        = a • A.adjoint x + b₀ • A.adjoint y - (a + b₀) • C := by rw [hab, one_smul]
      _ = a • A.adjoint x - a • C + (b₀ • A.adjoint y - b₀ • C) := by rw [add_smul]; abel
  have hmax : maxEigPos (a • (A.adjoint x - C) + b₀ • (A.adjoint y - C)) ≤
      a * maxEigPos (A.adjoint x - C) + b₀ * maxEigPos (A.adjoint y - C) := by
    rw [maxEigPos_def]
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    obtain ⟨v, hv1, _, hvq⟩ :=
      exists_unit_eigenvector_maxEig (a • (A.adjoint x - C) + b₀ • (A.adjoint y - C))
    have hsplit :
        v.ofLp ⬝ᵥ ((a • (A.adjoint x - C) + b₀ • (A.adjoint y - C)).toMatrix *ᵥ v.ofLp) =
          a * (v.ofLp ⬝ᵥ ((A.adjoint x - C).toMatrix *ᵥ v.ofLp)) +
            b₀ * (v.ofLp ⬝ᵥ ((A.adjoint y - C).toMatrix *ᵥ v.ofLp)) := by
      simp [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hx := quadForm_le_maxEig (A.adjoint x - C) v
    have hy := quadForm_le_maxEig (A.adjoint y - C) v
    rw [hv1, one_pow, mul_one] at hx hy
    calc maxEig (a • (A.adjoint x - C) + b₀ • (A.adjoint y - C))
        = a * (v.ofLp ⬝ᵥ ((A.adjoint x - C).toMatrix *ᵥ v.ofLp)) +
            b₀ * (v.ofLp ⬝ᵥ ((A.adjoint y - C).toMatrix *ᵥ v.ofLp)) := by rw [← hvq, hsplit]
      _ ≤ a * maxEig (A.adjoint x - C) + b₀ * maxEig (A.adjoint y - C) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ ≤ a * maxEigPos (A.adjoint x - C) + b₀ * maxEigPos (A.adjoint y - C) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  rw [hlin, hsub]
  nlinarith

/-- On every dual feasible point `(y, S)`, the penalty term vanishes and `dualPenalty` agrees
with the dual objective `-⟪b, y⟫_ℝ`. -/
theorem dualPenalty_eq_neg_inner_of_isDualFeasible {m : ℕ}
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C : Matrix.SymmFrobenius (Fin n)} (ρ : ℝ) [NeZero n]
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)}
    (hfeas : IsDualFeasible A C y S) :
    dualPenalty A b C ρ y = -⟪b, y⟫_ℝ := by
  have hneg : A.adjoint y - C = -S := by
    rw [hfeas.1, sdpSlack_def, neg_sub]
  have hmin : 0 ≤ minEig S := (posSemidef_iff_minEig_nonneg S).mp hfeas.2
  have hmax : maxEig (A.adjoint y - C) ≤ 0 := by
    rw [hneg, maxEig_neg_eq_neg_minEig]
    linarith
  rw [dualPenalty_def, maxEigPos_def, max_eq_right hmax, mul_zero, add_zero]

end EigenvaluesAndPenalty

/-! ### 4. Symmetric vectorization isometry and PSD condition number -/

section SvecAndConditionNumber

variable {n : ℕ}

/-- Frobenius inner product identity via symmetric vectorization `Matrix.svec`:
`⟪A, B⟫_ℝ = A.toMatrix.svec ⬝ᵥ B.toMatrix.svec`. -/
theorem inner_eq_dotProduct_svec (A B : Matrix.SymmFrobenius (Fin n)) :
    ⟪A, B⟫_ℝ = A.toMatrix.svec ⬝ᵥ B.toMatrix.svec := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.dotProduct_svec_eq_trace_mul A.isSymm_toMatrix B.isSymm_toMatrix]

/-- Smallest strictly positive eigenvalue $\lambda_{\min > 0}(S)$ of a symmetric matrix `S`, defined
as `sInf` over `{λ ∈ range eigenvalues | 0 < λ}` (with `0` default when no positive eigenvalue
exists). -/
noncomputable def minPosEig (S : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ i : Fin n, S.isHermitian_toMatrix.eigenvalues i = r ∧ 0 < r}

/-- Definitional formula for `Papers.arxiv_2510_12374.minPosEig`. -/
lemma minPosEig_def (S : Matrix.SymmFrobenius (Fin n)) :
    minPosEig S = sInf {r : ℝ | ∃ i : Fin n, S.isHermitian_toMatrix.eigenvalues i = r ∧ 0 < r} :=
  by rfl

/-- Effective condition number $\bar{\kappa}(S) = \lambda_{\max}(S) / \lambda_{\min > 0}(S)$ of a
symmetric matrix `S` for `n ≠ 0` (intended for nonzero positive semidefinite matrices `S ≠ 0`,
where both `maxEig S > 0` and `minPosEig S > 0`). -/
noncomputable def conditionNumber [NeZero n] (S : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  maxEig S / minPosEig S

/-- Definitional formula for `Papers.arxiv_2510_12374.conditionNumber`. -/
lemma conditionNumber_def [NeZero n] (S : Matrix.SymmFrobenius (Fin n)) :
    conditionNumber S = maxEig S / minPosEig S := by rfl

/-- For any nonzero positive semidefinite matrix `S`, `minPosEig S` is strictly positive and
satisfies `minPosEig S ≤ maxEig S`, hence `1 ≤ conditionNumber S`. -/
theorem one_le_conditionNumber_of_posSemidef_ne_zero [NeZero n]
    {S : Matrix.SymmFrobenius (Fin n)} (hS : S.toMatrix.PosSemidef) (hS0 : S ≠ 0) :
    0 < minPosEig S ∧ minPosEig S ≤ maxEig S ∧ 1 ≤ conditionNumber S := by
  let E : Set ℝ := {r : ℝ | ∃ i : Fin n, S.isHermitian_toMatrix.eigenvalues i = r ∧ 0 < r}
  have hSmat : S.toMatrix ≠ 0 := by simpa using hS0
  have heig_ne : S.isHermitian_toMatrix.eigenvalues ≠ 0 :=
    mt S.isHermitian_toMatrix.eigenvalues_eq_zero_iff.mp hSmat
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heig_ne
  have hi₀_pos : 0 < S.isHermitian_toMatrix.eigenvalues i₀ :=
    lt_of_le_of_ne (hS.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  have hE_ne : E.Nonempty := ⟨S.isHermitian_toMatrix.eigenvalues i₀, i₀, rfl, hi₀_pos⟩
  have hE_fin : E.Finite :=
    (Set.finite_range S.isHermitian_toMatrix.eigenvalues).subset fun r ⟨i, hi, _⟩ ↦ ⟨i, hi⟩
  have hmin_mem : sInf E ∈ E := hE_fin.isCompact.sInf_mem hE_ne
  obtain ⟨j₀, hj₀_eq, hj₀_pos⟩ := hmin_mem
  have hpos : 0 < minPosEig S := hj₀_pos
  have hle : minPosEig S ≤ maxEig S := by
    rw [minPosEig_def, ← hj₀_eq]
    exact eigenvalues_le_maxEig S j₀
  have h1 : 1 ≤ conditionNumber S := by
    rw [conditionNumber_def, one_le_div hpos]
    exact hle
  exact ⟨hpos, hle, h1⟩

end SvecAndConditionNumber

/-! ### 5. Relative KKT termination residuals -/

section TerminationResiduals

variable {m n : ℕ}

/-- Relative primal equality residual $\delta_1 = \|\mathcal{A}(X) - b\|_2 / (1 + \|b\|_2)$. -/
noncomputable def residualDelta1
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  ‖A X - b‖ / (1 + ‖b‖)

/-- Definitional formula for `Papers.arxiv_2510_12374.residualDelta1`. -/
lemma residualDelta1_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (X : Matrix.SymmFrobenius (Fin n)) :
    residualDelta1 A b X = ‖A X - b‖ / (1 + ‖b‖) := by rfl

/-- Primal semidefiniteness residual $\delta_2 = \min\{\lambda_{\min}(X), 0\}$. -/
noncomputable def residualDelta2 [NeZero n] (X : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  min (minEig X) 0

/-- Definitional formula for `Papers.arxiv_2510_12374.residualDelta2`. -/
lemma residualDelta2_def [NeZero n] (X : Matrix.SymmFrobenius (Fin n)) :
    residualDelta2 X = min (minEig X) 0 := by rfl

/-- Relative dual equality residual
$\delta_3 = \|\mathcal{A}^T y - C + S\|_F / (1 + \|C\|_F)$. -/
noncomputable def residualDelta3
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  ‖A.adjoint y - C + S‖ / (1 + ‖C‖)

/-- Definitional formula for `Papers.arxiv_2510_12374.residualDelta3`. -/
lemma residualDelta3_def
    (A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (S : Matrix.SymmFrobenius (Fin n)) :
    residualDelta3 A C y S = ‖A.adjoint y - C + S‖ / (1 + ‖C‖) := by rfl

/-- Dual semidefiniteness residual $\delta_4 = \max\{-\lambda_{\min}(S), 0\}$. -/
noncomputable def residualDelta4 [NeZero n] (S : Matrix.SymmFrobenius (Fin n)) : ℝ :=
  max (-minEig S) 0

/-- Definitional formula for `Papers.arxiv_2510_12374.residualDelta4`. -/
lemma residualDelta4_def [NeZero n] (S : Matrix.SymmFrobenius (Fin n)) :
    residualDelta4 S = max (-minEig S) 0 := by rfl

/-- Relative duality gap residual
$\delta_5 = |\langle C, X \rangle - b^T y| / (1 + |\langle C, X \rangle| + |b^T y|)$. -/
noncomputable def residualDelta5
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  |⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ| / (1 + |⟪C, X⟫_ℝ| + |⟪b, y⟫_ℝ|)

/-- Definitional formula for `Papers.arxiv_2510_12374.residualDelta5`. -/
lemma residualDelta5_def
    (b : EuclideanSpace ℝ (Fin m)) (C X : Matrix.SymmFrobenius (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    residualDelta5 b C X y = |⟪C, X⟫_ℝ - ⟪b, y⟫_ℝ| / (1 + |⟪C, X⟫_ℝ| + |⟪b, y⟫_ℝ|) := by rfl

/-- Relative lower-model approximation residual
$\delta_6 = |F(y_k) - F_k(z_{k+1})| / (1 + |F(y_k)|)$. -/
noncomputable def residualDelta6 (Fy Fkz : ℝ) : ℝ :=
  |Fy - Fkz| / (1 + |Fy|)

/-- Definitional formula for `Papers.arxiv_2510_12374.residualDelta6`. -/
lemma residualDelta6_def (Fy Fkz : ℝ) :
    residualDelta6 Fy Fkz = |Fy - Fkz| / (1 + |Fy|) := by rfl

/-- Whenever `X ⪰ 0`, the primal semidefiniteness residual `residualDelta2 X` vanishes. -/
theorem delta2_eq_zero_of_posSemidef [NeZero n] {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X.toMatrix.PosSemidef) :
    residualDelta2 X = 0 := by
  rw [residualDelta2_def, min_eq_right ((posSemidef_iff_minEig_nonneg X).mp hX)]

/-- Whenever `S = sdpSlack A C y`, the dual equality residual `residualDelta3 A C y S` vanishes. -/
theorem delta3_eq_zero_of_sdpSlack
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)}
    (hS : S = sdpSlack A C y) :
    residualDelta3 A C y S = 0 := by
  rw [residualDelta3_def, hS, sdpSlack_def,
    show A.adjoint y - C + (C - A.adjoint y) = 0 by abel, norm_zero, zero_div]

/-- Exact characterization of KKT optimality by vanishing of the five SDP residuals
$\delta_1 = \delta_2 = \delta_3 = \delta_4 = \delta_5 = 0$. -/
theorem kkt_iff_residuals_zero [NeZero n]
    {A : Matrix.SymmFrobenius (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {C X : Matrix.SymmFrobenius (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {S : Matrix.SymmFrobenius (Fin n)} :
    SatisfiesKKT A b C X y S ↔
      residualDelta1 A b X = 0 ∧ residualDelta2 X = 0 ∧ residualDelta3 A C y S = 0 ∧
        residualDelta4 S = 0 ∧ residualDelta5 b C X y = 0 := by
  have hb_pos : 0 < 1 + ‖b‖ := by positivity
  have hC_pos : 0 < 1 + ‖C‖ := by positivity
  have hgap_pos : 0 < 1 + |⟪C, X⟫_ℝ| + |⟪b, y⟫_ℝ| := by positivity
  have hd1 : residualDelta1 A b X = 0 ↔ A X = b := by
    rw [residualDelta1_def, div_eq_zero_iff, or_iff_left hb_pos.ne', norm_eq_zero, sub_eq_zero]
  have hd2 : residualDelta2 X = 0 ↔ X.toMatrix.PosSemidef := by
    rw [residualDelta2_def, posSemidef_iff_minEig_nonneg]
    exact ⟨fun h ↦ by linarith [min_le_left (minEig X) 0], fun h ↦ min_eq_right h⟩
  have hd3 : residualDelta3 A C y S = 0 ↔ S = sdpSlack A C y := by
    rw [residualDelta3_def, div_eq_zero_iff, or_iff_left hC_pos.ne', norm_eq_zero, sdpSlack_def]
    constructor
    · intro h
      have h' : S = -(A.adjoint y - C) := eq_neg_of_add_eq_zero_right h
      rw [h', neg_sub]
    · intro h
      rw [h]
      abel
  have hd4 : residualDelta4 S = 0 ↔ S.toMatrix.PosSemidef := by
    rw [residualDelta4_def, posSemidef_iff_minEig_nonneg]
    exact ⟨fun h ↦ by linarith [le_max_left (-minEig S) 0],
      fun h ↦ max_eq_right (neg_nonpos.mpr h)⟩
  have hd5 : residualDelta5 b C X y = 0 ↔ ⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ := by
    rw [residualDelta5_def, div_eq_zero_iff, or_iff_left hgap_pos.ne', abs_eq_zero, sub_eq_zero]
  rw [satisfiesKKT_iff, isPrimalFeasible_iff, isDualFeasible_iff, hd1, hd2, hd3, hd4, hd5]
  constructor
  · rintro ⟨⟨hAX, hXpsd⟩, ⟨hS, hSpsd⟩, hcompl⟩
    have hgap : ⟪C, X⟫_ℝ = ⟪b, y⟫_ℝ := by
      have hsub := inner_sub_inner_eq_inner_slack ⟨hAX, hXpsd⟩ hS
      linarith
    exact ⟨hAX, hXpsd, hS, hSpsd, hgap⟩
  · rintro ⟨hAX, hXpsd, hS, hSpsd, hgap⟩
    have hcompl : ⟪X, S⟫_ℝ = 0 := by
      rw [← inner_sub_inner_eq_inner_slack ⟨hAX, hXpsd⟩ hS, hgap, sub_self]
    exact ⟨⟨hAX, hXpsd⟩, ⟨hS, hSpsd⟩, hcompl⟩

end TerminationResiduals

end Papers.arxiv_2510_12374
