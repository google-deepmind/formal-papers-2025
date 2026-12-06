module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Krylov iterative methods for
   linear least squares problems with linear equality constraints", arXiv:2501.01655 (v1),
   https://arxiv.org/abs/2501.01655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.OperatorLSQR
public import Papers.arxiv_2501_01655.NullSpaceDecomposed
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalized LSQR and Null-Space Restricted Golub–Kahan Bidiagonalization

This module formalizes Section 4, Subsections 4.1 and 4.2 through Proposition 4.2 (`manuscript.tex`,
lines 517–680) of Haibo Li, *"Krylov iterative methods for linear least squares problems with
linear equality constraints"* (`arXiv:2501.01655v1`), under standard Lean axioms, developing
operator Golub–Kahan bidiagonalization and `gLSQR` for $C_A^\dagger d$ together with the
null-space restricted Golub–Kahan bidiagonalization (`NSR-GKB`) process for
$A_{\mathcal{N}(C)}^\dagger b$:

1. **Operator GKB and `gLSQR` (`Papers.arxiv_2501_01655.glsqrIterate`,
   `Papers.arxiv_2501_01655.glsqrTerminateStep`)**: adjoint formula
   $(A^{\mathsf{T}} A + C^{\mathsf{T}} C)^\dagger C^{\mathsf{T}}$ for `Matrix.gramRangeOp C A`,
   inner minimum 2-norm least-squares characterizations via $G = A^{\mathsf{T}} A + C^{\mathsf{T}}
   C$ and `Matrix.fromRows C A`, termination bound $\min\{\dim \mathcal{R}(G), p\}$, and exact
   recovery of `Papers.arxiv_2501_01655.lseFirstComp A C d`.
2. **Orthonormal null-space basis reduction
   (`Papers.arxiv_2501_01655.IsOrthonormalNullBasis`)**: linear isometric equivalence
   $\mathbb{R}^t \simeq_{\ell^2} \ker(C)$, projector identity
   $W W^{\mathsf{T}} = \mathcal{P}_{\mathcal{N}(C)}$, and factorization
   $A_{\mathcal{N}(C)}^\dagger = W (A W)^\dagger$.
3. **Null-space restricted GKB (`NSR-GKB`, `Papers.arxiv_2501_01655.nsrGkbState`)**: Euclidean
   recurrence in $\mathbb{R}^m \times \mathbb{R}^n$, inner least-squares splitting, operator GKB
   equivalence on `Papers.arxiv_2501_01655.nullSpaceOp A C`, basis-invariance across all
   2-orthonormal null-space bases $W$, and 2-orthonormal bases of the generated Krylov subspaces.

## Main declarations

- `Papers.arxiv_2501_01655.val_adjoint_gramRangeOp_eq_pinv_add`,
  `Papers.arxiv_2501_01655.gramRangeOp_gkb_recurrence`,
  `Papers.arxiv_2501_01655.eq_pinv_jointGram_mul_transpose_iff_isLeastSquaresSol_min_norm`,
  `Papers.arxiv_2501_01655.pinv_fromRows_inl_eq_pinv_add_mul_transpose`,
  `Papers.arxiv_2501_01655.eq_pinv_add_mul_transpose_iff_fromRows_isLeastSquaresSol_min_norm`,
  `Papers.arxiv_2501_01655.glsqrIterate`, `Papers.arxiv_2501_01655.glsqrTerminateStep`,
  `Papers.arxiv_2501_01655.glsqrTerminateStep_le_min`,
  `Papers.arxiv_2501_01655.isGLSSol_min_norm_glsqrIterate_terminateStep`,
  `Papers.arxiv_2501_01655.glsqrIterate_glsqrTerminateStep`,
  `Papers.arxiv_2501_01655.glsqrIterate_glsqrTerminateStep_eq_lseFirstComp`.
- `Papers.arxiv_2501_01655.IsOrthonormalNullBasis`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.toLinearIsometryEquiv`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.mul_transpose_eq_nullSpaceProj`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.nullSpaceRestrictedPinv_eq`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.toEuclideanLin_nullSpaceRestrictedPinv`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.toEuclideanLin_mul_eq_comp`.
- `Papers.arxiv_2501_01655.nsrGkbState`, `Papers.arxiv_2501_01655.nsrGkbP`,
  `Papers.arxiv_2501_01655.nsrGkbQ`, `Papers.arxiv_2501_01655.nsrGkbDelta`,
  `Papers.arxiv_2501_01655.nsrGkbGamma`,
  `Papers.arxiv_2501_01655.nullSpaceProj_toEuclideanLin_transpose_apply`,
  `Papers.arxiv_2501_01655.eq_pinv_mul_transpose_iff_isLeastSquaresSol_min_norm`,
  `Papers.arxiv_2501_01655.nsrGkbDelta_eq_gkbDelta`,
  `Papers.arxiv_2501_01655.nsrGkbGamma_eq_gkbGamma`,
  `Papers.arxiv_2501_01655.nsrGkbP_eq_gkbU`, `Papers.arxiv_2501_01655.nsrGkbQ_eq_coe_gkbV`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.gkbDelta_mul_eq`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.gkbGamma_mul_eq`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.gkbU_mul_eq`,
  `Papers.arxiv_2501_01655.IsOrthonormalNullBasis.toEuclideanLin_gkbV_mul_eq`.
- `Papers.arxiv_2501_01655.nsrGkbQ_mem_ker`, `Papers.arxiv_2501_01655.orthonormal_nsrGkbQ`,
  `Papers.arxiv_2501_01655.span_nsrGkbQ_eq_krylovSubspace`,
  `Papers.arxiv_2501_01655.nsrGkbQOrthonormalBasis`,
  `Papers.arxiv_2501_01655.orthonormal_nsrGkbP`,
  `Papers.arxiv_2501_01655.span_nsrGkbP_eq_krylovSubspace`,
  `Papers.arxiv_2501_01655.nsrGkbPOrthonormalBasis`.

## Source correspondence

- `manuscript.tex` (`arXiv:2501.01655v1`), Section 4 (lines 517–680):
  - Subsection 4.1: Eqs. (4.1)–(4.2), Algorithm 1, Eq. (4.4) (lines 521–580):
    `val_adjoint_gramRangeOp_eq_pinv_add`, `gramRangeOp_gkb_recurrence`,
    `eq_pinv_jointGram_mul_transpose_iff_isLeastSquaresSol_min_norm`,
    `pinv_fromRows_inl_eq_pinv_add_mul_transpose`,
    `eq_pinv_add_mul_transpose_iff_fromRows_isLeastSquaresSol_min_norm`, `glsqrIterate`,
    `glsqrTerminateStep`, `glsqrTerminateStep_le_min`,
    `isGLSSol_min_norm_glsqrIterate_terminateStep`, `glsqrIterate_glsqrTerminateStep`,
    `glsqrIterate_glsqrTerminateStep_eq_lseFirstComp` (in `Papers.arxiv_2501_01655`).
  - Subsection 4.2: Eqs. (4.5)–(4.7), Proposition 4.1, Algorithm 2, Eq. (4.8) (lines 583–640):
    `IsOrthonormalNullBasis`,
    `IsOrthonormalNullBasis.toLinearIsometryEquiv`,
    `IsOrthonormalNullBasis.mul_transpose_eq_nullSpaceProj`,
    `IsOrthonormalNullBasis.nullSpaceRestrictedPinv_eq`, `nsrGkbState`, `nsrGkbP`, `nsrGkbQ`,
    `nsrGkbDelta`, `nsrGkbGamma`, `nullSpaceProj_toEuclideanLin_transpose_apply`,
    `eq_pinv_mul_transpose_iff_isLeastSquaresSol_min_norm`, `nsrGkbDelta_eq_gkbDelta`,
    `nsrGkbGamma_eq_gkbGamma`, `nsrGkbP_eq_gkbU`, `nsrGkbQ_eq_coe_gkbV`,
    `IsOrthonormalNullBasis.gkbDelta_mul_eq`, `IsOrthonormalNullBasis.gkbGamma_mul_eq`,
    `IsOrthonormalNullBasis.gkbU_mul_eq`, `IsOrthonormalNullBasis.toEuclideanLin_gkbV_mul_eq` (in
    `Papers.arxiv_2501_01655`).
  - Proposition 4.2, Eqs. (4.9)–(4.10) (lines 643–680):
    `nsrGkbQ_mem_ker`, `orthonormal_nsrGkbQ`, `span_nsrGkbQ_eq_krylovSubspace`,
    `nsrGkbQOrthonormalBasis`, `orthonormal_nsrGkbP`, `span_nsrGkbP_eq_krylovSubspace`,
    `nsrGkbPOrthonormalBasis` (in `Papers.arxiv_2501_01655`).

## Formalization notes

- **Subsection 4.1 codomain and adjoint notation (`manuscript.tex` lines 527, 535, 543–544)**:
  for $C \in \mathbb{R}^{p \times n}$, the operator $T : x \mapsto C x$ maps into $\mathbb{R}^p$
  (printed $\mathbb{R}^m$ on lines 527 and 535) with matrix-form adjoint
  $G^\dagger C^{\mathsf{T}}$ (printed $G^\dagger C$ on line 535, matching
  $G^\dagger C^{\mathsf{T}} u_1$ in Algorithm 1 on line 544; line 543 also carries a stray token
  $\beta_1 \tilde{u}_1 = b$).
- **Proposition 4.2 non-breakdown condition (`manuscript.tex` lines 643–652)**:
  `orthonormal_nsrGkbQ`, `span_nsrGkbQ_eq_krylovSubspace`, `nsrGkbQOrthonormalBasis`,
  `orthonormal_nsrGkbP`, `span_nsrGkbP_eq_krylovSubspace`, and `nsrGkbPOrthonormalBasis` make
  explicit the standard non-breakdown hypothesis
  `∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0` (matching $\gamma_i \delta_i \neq 0$
  in `manuscript.tex` lines 682–683).
-/

public section

namespace Papers.arxiv_2501_01655

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Operator GKB and `gLSQR` for Eldén's Weighted Pseudoinverse -/

section PrivateLeastSquaresHelpers
private lemma jointGram_comm_eq_transpose_mul_add {m n p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m n ℝ) (C : Matrix p n ℝ) : C.jointGram A = Aᵀ * A + Cᵀ * C := by
  rw [jointGram_comm, jointGram_def, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial]
private lemma eq_pinv_toEuclideanLin_iff_isLeastSquaresSol_min_norm {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    x = M.pinv.toEuclideanLin v ↔ M.IsLeastSquaresSol v x ∧
      ∀ y : EuclideanSpace ℝ n, M.IsLeastSquaresSol v y → ‖x‖ ≤ ‖y‖ := by
  obtain ⟨_, ⟨hp_ls, hp_min⟩, hp_uniq⟩ := existsUnique_isLeastSquaresSol_norm_eq M v
  have hp_eq : M.pinv.toEuclideanLin v = _ :=
    hp_uniq (M.pinv.toEuclideanLin v) ⟨isLeastSquaresSol_pinv M v, fun _ hy ↦
      norm_pinv_toEuclideanLin_le hy⟩
  exact ⟨fun h ↦ h ▸ hp_eq ▸ ⟨hp_ls, hp_min⟩, fun hx ↦ (hp_uniq x hx).trans hp_eq.symm⟩
end PrivateLeastSquaresHelpers

section OperatorGlsqrAdjointAndInnerLS
variable {m n p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
/-- **Adjoint of `C.gramRangeOp A` in `(Aᵀ * A + Cᵀ * C).pinv * Cᵀ` form.** -/
theorem val_adjoint_gramRangeOp_eq_pinv_add (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (y : EuclideanSpace ℝ p) :
    ((C.gramRangeOp A).adjoint y).val = ((Aᵀ * A + Cᵀ * C).pinv * Cᵀ).toEuclideanLin y := by
  rw [val_adjoint_gramRangeOp, jointGram_comm_eq_transpose_mul_add]
/-- **Unconditional ambient recurrence of operator GKB on `(C.gramRangeOp A, d)`.** -/
theorem gramRangeOp_gkb_recurrence (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) :
    let T := C.gramRangeOp A; let G := Aᵀ * A + Cᵀ * C
    T.gkbDelta d 0 • T.gkbU d 0 = d ∧
      T.gkbGamma d 0 • (T.gkbV d 0).val = (G.pinv * Cᵀ).toEuclideanLin (T.gkbU d 0) ∧
      (∀ i : ℕ, T.gkbDelta d (i + 1) • T.gkbU d (i + 1) =
        C.toEuclideanLin (T.gkbV d i).val - T.gkbGamma d i • T.gkbU d i) ∧
      (∀ i : ℕ, T.gkbGamma d (i + 1) • (T.gkbV d (i + 1)).val =
        (G.pinv * Cᵀ).toEuclideanLin (T.gkbU d (i + 1)) -
          T.gkbDelta d (i + 1) • (T.gkbV d i).val) := by
  refine ⟨(C.gramRangeOp A).gkbDelta_zero_smul_gkbU_zero d, ?_, fun i ↦ by
    simpa only [gramRangeOp_apply] using (C.gramRangeOp A).gkbDelta_succ_smul_gkbU_succ d i, ?_⟩
  · have h := congrArg GramRangeSpace.val ((C.gramRangeOp A).gkbGamma_zero_smul_gkbV_zero d)
    rwa [GramRangeSpace.val_smul, val_adjoint_gramRangeOp_eq_pinv_add] at h
  · intro i
    have h := congrArg GramRangeSpace.val ((C.gramRangeOp A).gkbGamma_succ_smul_gkbV_succ d i)
    rwa [GramRangeSpace.val_smul, GramRangeSpace.val_sub, GramRangeSpace.val_smul,
      val_adjoint_gramRangeOp_eq_pinv_add] at h
/-- **First inner least-squares characterization for `gLSQR`.** -/
theorem eq_pinv_jointGram_mul_transpose_iff_isLeastSquaresSol_min_norm (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (u : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    x = ((Aᵀ * A + Cᵀ * C).pinv * Cᵀ).toEuclideanLin u ↔
      (Aᵀ * A + Cᵀ * C).IsLeastSquaresSol (Cᵀ.toEuclideanLin u) x ∧
        ∀ y : EuclideanSpace ℝ n,
          (Aᵀ * A + Cᵀ * C).IsLeastSquaresSol (Cᵀ.toEuclideanLin u) y → ‖x‖ ≤ ‖y‖ := by
  have hmul : ((Aᵀ * A + Cᵀ * C).pinv * Cᵀ).toEuclideanLin u =
      (Aᵀ * A + Cᵀ * C).pinv.toEuclideanLin (Cᵀ.toEuclideanLin u) := by
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, eq_pinv_toEuclideanLin_iff_isLeastSquaresSol_min_norm]
end OperatorGlsqrAdjointAndInnerLS

section StackedPinvId
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype n]
/-- **Stacked pseudoinverse identity for the `gLSQR` inner iteration.** -/
theorem pinv_fromRows_inl_eq_pinv_add_mul_transpose (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (u : EuclideanSpace ℝ p) :
    (fromRows C A).pinv.toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp 0)) =
      ((Aᵀ * A + Cᵀ * C).pinv * Cᵀ).toEuclideanLin u := by
  rw [pinv_fromRows_inl_eq_pinv_jointGram_mul_transpose, jointGram_comm_eq_transpose_mul_add]
end StackedPinvId

section StackedInnerLS
variable {m n p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
/-- **Stacked least-squares characterization for the `gLSQR` inner iteration.** -/
theorem eq_pinv_add_mul_transpose_iff_fromRows_isLeastSquaresSol_min_norm (A : Matrix m n ℝ)
    (C : Matrix p n ℝ) (u : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ n) :
    x = ((Aᵀ * A + Cᵀ * C).pinv * Cᵀ).toEuclideanLin u ↔
      (fromRows C A).IsLeastSquaresSol (WithLp.toLp 2 (Sum.elim u.ofLp 0)) x ∧
        ∀ y : EuclideanSpace ℝ n,
          (fromRows C A).IsLeastSquaresSol (WithLp.toLp 2 (Sum.elim u.ofLp 0)) y → ‖x‖ ≤ ‖y‖ := by
  classical
  rw [← pinv_fromRows_inl_eq_pinv_add_mul_transpose,
    eq_pinv_toEuclideanLin_iff_isLeastSquaresSol_min_norm]
end StackedInnerLS

section GlsqrAlgorithm
variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]
/-- **Generalized LSQR (`gLSQR`) iterate** `glsqrIterate A C d k : EuclideanSpace ℝ n`. -/
noncomputable def glsqrIterate (A : Matrix m n ℝ) (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p)
    (k : ℕ) : EuclideanSpace ℝ n := ((C.gramRangeOp A).lsqrIterate d k).val
/-- Definitional formula for `glsqrIterate`. -/
theorem glsqrIterate_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p) (k : ℕ) :
    glsqrIterate A C d k = ((C.gramRangeOp A).lsqrIterate d k).val := by rfl
@[simp, grind =] theorem glsqrIterate_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) : glsqrIterate A C d 0 = 0 := by simp [glsqrIterate_def]
/-- **Termination step of `gLSQR`** for `(A, C, d)`. -/
noncomputable def glsqrTerminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) : ℕ := (C.gramRangeOp A).gkbTerminateStep d
/-- Definitional formula for `glsqrTerminateStep`. -/
theorem glsqrTerminateStep_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p) :
    glsqrTerminateStep A C d = (C.gramRangeOp A).gkbTerminateStep d := by rfl
/-- **Dimension bound on `glsqrTerminateStep`.** -/
theorem glsqrTerminateStep_le_min (A : Matrix m n ℝ) (C : Matrix p n ℝ) (d : EuclideanSpace ℝ p) :
    glsqrTerminateStep A C d ≤
      min (Module.finrank ℝ (LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin))
        (Fintype.card p) := by
  have hle := (C.gramRangeOp A).gkbTerminateStep_le_min d
  have hdom : Module.finrank ℝ (C.GramRangeSpace A) =
      Module.finrank ℝ (LinearMap.range (Aᵀ * A + Cᵀ * C).toEuclideanLin) := by
    rw [(GramRangeSpace.equivRange C A).finrank_eq, jointGram_comm_eq_transpose_mul_add]
  rwa [← glsqrTerminateStep_def, hdom, finrank_euclideanSpace] at hle
/-- Minimum 2-norm GLS optimality of `glsqrIterate A C d (glsqrTerminateStep A C d)`. -/
theorem isGLSSol_min_norm_glsqrIterate_terminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) :
    let x₁ := glsqrIterate A C d (glsqrTerminateStep A C d)
    C.IsGLSSol A d x₁ ∧ ∀ y : EuclideanSpace ℝ n, C.IsGLSSol A d y → ‖x₁‖ ≤ ‖y‖ := by
  classical
  have h : glsqrIterate A C d (glsqrTerminateStep A C d) =
      (C.weightedPinv A).toEuclideanLin d := by
    rw [glsqrIterate_def, glsqrTerminateStep_def, (C.gramRangeOp A).lsqrIterate_gkbTerminateStep,
      val_moorePenroseInverse_gramRangeOp]
  exact eq_weightedPinv_iff_isGLSSol_and_forall_norm_le.mp h
end GlsqrAlgorithm

section GlsqrExactness
variable {m n p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
/-- **Exact convergence of `gLSQR` at termination**:
`glsqrIterate A C d (glsqrTerminateStep A C d) = (C.weightedPinv A).toEuclideanLin d`. -/
theorem glsqrIterate_glsqrTerminateStep (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) :
    glsqrIterate A C d (glsqrTerminateStep A C d) = (C.weightedPinv A).toEuclideanLin d := by
  rw [glsqrIterate_def, glsqrTerminateStep_def, (C.gramRangeOp A).lsqrIterate_gkbTerminateStep,
    val_moorePenroseInverse_gramRangeOp]
/-- At termination, `glsqrIterate A C d (glsqrTerminateStep A C d)` equals
`lseFirstComp A C d`. -/
theorem glsqrIterate_glsqrTerminateStep_eq_lseFirstComp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (d : EuclideanSpace ℝ p) :
    glsqrIterate A C d (glsqrTerminateStep A C d) = lseFirstComp A C d := by
  rw [glsqrIterate_glsqrTerminateStep, lseFirstComp_def]
end GlsqrExactness

/-! ### 2. Orthonormal Null-Space Basis Reduction -/

section OrthonormalNullBasisDefs
variable {n p t : Type*} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
/-- A matrix `W : Matrix n t ℝ` is a *2-orthonormal null-space basis matrix* for
`C : Matrix p n ℝ` if `Wᵀ * W = 1` and `range W.toEuclideanLin = ker C.toEuclideanLin`. -/
def IsOrthonormalNullBasis (C : Matrix p n ℝ) (W : Matrix n t ℝ) : Prop :=
  Wᵀ * W = 1 ∧ LinearMap.range W.toEuclideanLin = LinearMap.ker C.toEuclideanLin
/-- Definitional characterization of `IsOrthonormalNullBasis`. -/
theorem isOrthonormalNullBasis_def (C : Matrix p n ℝ) (W : Matrix n t ℝ) :
    IsOrthonormalNullBasis C W ↔
      Wᵀ * W = 1 ∧ LinearMap.range W.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by rfl
@[simp, grind =] theorem isOrthonormalNullBasis_iff {C : Matrix p n ℝ} {W : Matrix n t ℝ} :
    IsOrthonormalNullBasis C W ↔
      Wᵀ * W = 1 ∧ LinearMap.range W.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by rfl

namespace IsOrthonormalNullBasis
/-- Column orthonormality `Wᵀ * W = 1` from `IsOrthonormalNullBasis`. -/
theorem transpose_mul_self {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) : Wᵀ * W = 1 := hW.1
/-- Range-kernel equality `range W.toEuclideanLin = ker C.toEuclideanLin`. -/
theorem range_eq_ker {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W) :
    LinearMap.range W.toEuclideanLin = LinearMap.ker C.toEuclideanLin := hW.2
/-- `W.toEuclideanLin` preserves Euclidean norms under `IsOrthonormalNullBasis C W`. -/
theorem norm_toEuclideanLin {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) (y : EuclideanSpace ℝ t) : ‖W.toEuclideanLin y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hW.1, toLpLin_one,
    LinearMap.id_apply]
/-- **Canonical linear isometric equivalence**
`EuclideanSpace ℝ t ≃ₗᵢ[ℝ] LinearMap.ker C.toEuclideanLin` sending `y ↦ ⟨W y, _⟩` with inverse
`v ↦ Wᵀ v.1`. -/
noncomputable def toLinearIsometryEquiv {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) :
    EuclideanSpace ℝ t ≃ₗᵢ[ℝ] LinearMap.ker C.toEuclideanLin where
  toFun y := ⟨W.toEuclideanLin y, by rw [← hW.2]; exact LinearMap.mem_range_self _ y⟩
  map_add' x y := Subtype.ext (map_add W.toEuclideanLin x y)
  map_smul' r x := Subtype.ext (map_smul W.toEuclideanLin r x)
  invFun v := Wᵀ.toEuclideanLin (v : EuclideanSpace ℝ n)
  left_inv y := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hW.1, toLpLin_one,
      LinearMap.id_apply]
  right_inv v := by
    have hv : (v : EuclideanSpace ℝ n) ∈ LinearMap.range W.toEuclideanLin := by
      rw [hW.2]; exact v.2
    rcases hv with ⟨z, hz⟩
    refine Subtype.ext ?_
    change W.toEuclideanLin (Wᵀ.toEuclideanLin v.1) = v.1
    rw [← hz]; simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hW.1,
      Matrix.mul_one]
  norm_map' y := hW.norm_toEuclideanLin y
/-- Ambient vector formula for `IsOrthonormalNullBasis.toLinearIsometryEquiv`. -/
theorem coe_toLinearIsometryEquiv_apply {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) (y : EuclideanSpace ℝ t) :
    ((hW.toLinearIsometryEquiv y : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) =
      W.toEuclideanLin y := by rfl
/-- Inverse formula for `IsOrthonormalNullBasis.toLinearIsometryEquiv`. -/
theorem toLinearIsometryEquiv_symm_apply {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) (v : LinearMap.ker C.toEuclideanLin) :
    hW.toLinearIsometryEquiv.symm v = Wᵀ.toEuclideanLin (v : EuclideanSpace ℝ n) := by rfl
end IsOrthonormalNullBasis

attribute [scoped simp]
  IsOrthonormalNullBasis.coe_toLinearIsometryEquiv_apply
  IsOrthonormalNullBasis.toLinearIsometryEquiv_symm_apply
end OrthonormalNullBasisDefs

section OrthonormalNullBasisProjectorAndPinv
namespace IsOrthonormalNullBasis
/-- **Null-space projector factorization `W * Wᵀ = C.nullSpaceProj`.** -/
theorem mul_transpose_eq_nullSpaceProj {n p t : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype t] [DecidableEq t] {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) : W * Wᵀ = C.nullSpaceProj := by
  refine (toLpLin 2 2 (R := ℝ)).injective (LinearMap.ext fun x ↦ ?_)
  change (W * Wᵀ).toEuclideanLin x = C.nullSpaceProj.toEuclideanLin x
  rw [toEuclideanLin_nullSpaceProj_eq_starProjection_ker, ContinuousLinearMap.coe_coe]
  let u : EuclideanSpace ℝ n := (LinearMap.ker C.toEuclideanLin).starProjection x
  have hu_mem : u ∈ LinearMap.ker C.toEuclideanLin := Submodule.starProjection_apply_mem _ x
  have hz_orth : x - u ∈ (LinearMap.ker C.toEuclideanLin)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hWu : (W * Wᵀ).toEuclideanLin u = u := by
    have h := congrArg Subtype.val (hW.toLinearIsometryEquiv.apply_symm_apply ⟨u, hu_mem⟩)
    simpa only [coe_toLinearIsometryEquiv_apply, toLinearIsometryEquiv_symm_apply, toEuclideanLin,
      toLpLin_mul_same, LinearMap.comp_apply] using h
  have hWTz : Wᵀ.toEuclideanLin (x - u) = 0 := by
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [inner_zero_right, ← conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hWy : W.toEuclideanLin y ∈ LinearMap.ker C.toEuclideanLin := by
      rw [← hW.2]; exact LinearMap.mem_range_self _ y
    exact Submodule.inner_right_of_mem_orthogonal hWy hz_orth
  have hWz : (W * Wᵀ).toEuclideanLin (x - u) = 0 := by
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin, hWTz, map_zero]
  conv_lhs => rw [show x = u + (x - u) by abel]
  rw [map_add, hWu, hWz, add_zero]
/-- **Basis-reduced formula for `nullSpaceRestrictedPinv`**:
`nullSpaceRestrictedPinv A C = W * (A * W).pinv`. -/
theorem nullSpaceRestrictedPinv_eq {m n p t : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ}
    {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W) :
    nullSpaceRestrictedPinv A C = W * (A * W).pinv := by
  rw [nullSpaceRestrictedPinv_def, ← hW.mul_transpose_eq_nullSpaceProj, ← Matrix.mul_assoc]
  let M := A * W
  have hWH : Wᴴ = Wᵀ := conjTranspose_eq_transpose_of_trivial W
  have hMWW : M * Wᵀ * W = M := by rw [Matrix.mul_assoc, hW.1, Matrix.mul_one]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc M * Wᵀ * (W * M.pinv) * (M * Wᵀ)
        = (M * Wᵀ * W) * M.pinv * M * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = M * Wᵀ := by rw [hMWW, mul_pinv_mul_self]
  · calc W * M.pinv * (M * Wᵀ) * (W * M.pinv)
        = W * (M.pinv * (M * Wᵀ * W) * M.pinv) := by simp only [Matrix.mul_assoc]
      _ = W * M.pinv := by rw [hMWW, pinv_mul_self_mul_pinv]
  · have h1 : M * Wᵀ * (W * M.pinv) = M * M.pinv := by
      calc M * Wᵀ * (W * M.pinv) = (M * Wᵀ * W) * M.pinv := by simp only [Matrix.mul_assoc]
        _ = M * M.pinv := by rw [hMWW]
    rw [h1]; exact isHermitian_mul_pinv M
  · have h2 : W * M.pinv * (M * Wᵀ) = W * (M.pinv * M) * Wᴴ := by
      rw [hWH]; simp only [Matrix.mul_assoc]
    rw [h2]; exact isHermitian_mul_mul_conjTranspose W (isHermitian_pinv_mul M)
/-- **Euclidean vector form of the basis-reduced null-space pseudoinverse.** -/
theorem toEuclideanLin_nullSpaceRestrictedPinv {m n p t : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype t] [DecidableEq t]
    (A : Matrix m n ℝ) {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) (b : EuclideanSpace ℝ m) :
    (nullSpaceRestrictedPinv A C).toEuclideanLin b =
      W.toEuclideanLin ((A * W).pinv.toEuclideanLin b) := by
  rw [hW.nullSpaceRestrictedPinv_eq A, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
/-- Operator factorization `(A * W).toEuclideanLin = (nullSpaceOp A C) ∘ₗ eW.toLinearMap`. -/
theorem toEuclideanLin_mul_eq_comp {m n p t : Type*} [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] (A : Matrix m n ℝ) {C : Matrix p n ℝ} {W : Matrix n t ℝ}
    (hW : IsOrthonormalNullBasis C W) :
    (A * W).toEuclideanLin = (nullSpaceOp A C) ∘ₗ hW.toLinearIsometryEquiv.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  simp [coe_toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_mul_same]
end IsOrthonormalNullBasis
end OrthonormalNullBasisProjectorAndPinv

/-! ### 3. Null-Space Restricted GKB (`NSR-GKB`), Operator Equivalence, and Krylov Subspaces -/

section NsrGkbDefs
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

private lemma norm_smul_inv_norm_euclid {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- **State recursion `(p_i, q_i, δ_i, γ_i)` of 0-indexed `NSR-GKB`.** -/
noncomputable def nsrGkbState (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    ℕ → EuclideanSpace ℝ m × EuclideanSpace ℝ n × ℝ × ℝ
  | 0 =>
      let p₀ := ‖b‖⁻¹ • b; let s₀ := C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin p₀)
      (p₀, ‖s₀‖⁻¹ • s₀, ‖b‖, ‖s₀‖)
  | i + 1 =>
      let st := nsrGkbState A C b i; let r := A.toEuclideanLin st.2.1 - st.2.2.2 • st.1
      let δ' := ‖r‖; let p' := δ'⁻¹ • r
      let s := C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin p') - δ' • st.2.1
      (p', ‖s‖⁻¹ • s, δ', ‖s‖)
/-- Definitional characterization of `nsrGkbState` at `0` and `i + 1`. -/
theorem nsrGkbState_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    (nsrGkbState A C b 0 =
      let p₀ := ‖b‖⁻¹ • b; let s₀ := C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin p₀)
      (p₀, ‖s₀‖⁻¹ • s₀, ‖b‖, ‖s₀‖)) ∧
    (∀ i : ℕ, nsrGkbState A C b (i + 1) =
      let st := nsrGkbState A C b i; let r := A.toEuclideanLin st.2.1 - st.2.2.2 • st.1
      let δ' := ‖r‖; let p' := δ'⁻¹ • r
      let s := C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin p') - δ' • st.2.1
      (p', ‖s‖⁻¹ • s, δ', ‖s‖)) := ⟨by rfl, fun _ ↦ by rfl⟩
@[simp] theorem nsrGkbState_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    nsrGkbState A C b 0 =
      let p₀ := ‖b‖⁻¹ • b; let s₀ := C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin p₀)
      (p₀, ‖s₀‖⁻¹ • s₀, ‖b‖, ‖s₀‖) := by rfl
@[simp] theorem nsrGkbState_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbState A C b (i + 1) =
      let st := nsrGkbState A C b i; let r := A.toEuclideanLin st.2.1 - st.2.2.2 • st.1
      let δ' := ‖r‖; let p' := δ'⁻¹ • r
      let s := C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin p') - δ' • st.2.1
      (p', ‖s‖⁻¹ • s, δ', ‖s‖) := by rfl

/-- Left `NSR-GKB` vector sequence `p_i : EuclideanSpace ℝ m`. -/
noncomputable def nsrGkbP (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    EuclideanSpace ℝ m := (nsrGkbState A C b i).1
/-- Right `NSR-GKB` vector sequence `q_i : EuclideanSpace ℝ n`. -/
noncomputable def nsrGkbQ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    EuclideanSpace ℝ n := (nsrGkbState A C b i).2.1
/-- Left `NSR-GKB` scalar sequence `δ_i : ℝ` (`δ₀ = ‖b‖`, `δ_{i+1}` subdiagonal). -/
noncomputable def nsrGkbDelta (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : ℝ := (nsrGkbState A C b i).2.2.1
/-- Right `NSR-GKB` scalar sequence `γ_i : ℝ` (main diagonal). -/
noncomputable def nsrGkbGamma (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : ℝ := (nsrGkbState A C b i).2.2.2
/-- Definitional projection formula for `nsrGkbP`. -/
theorem nsrGkbP_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbP A C b i = (nsrGkbState A C b i).1 := by rfl
/-- Definitional projection formula for `nsrGkbQ`. -/
theorem nsrGkbQ_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbQ A C b i = (nsrGkbState A C b i).2.1 := by rfl
/-- Definitional projection formula for `nsrGkbDelta`. -/
theorem nsrGkbDelta_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbDelta A C b i = (nsrGkbState A C b i).2.2.1 := by rfl
/-- Definitional projection formula for `nsrGkbGamma`. -/
theorem nsrGkbGamma_def (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbGamma A C b i = (nsrGkbState A C b i).2.2.2 := by rfl
@[simp, grind =] theorem nsrGkbDelta_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbDelta A C b 0 = ‖b‖ := by rfl
@[simp, grind =] theorem nsrGkbP_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbP A C b 0 = ‖b‖⁻¹ • b := by rfl
@[simp] theorem nsrGkbGamma_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    nsrGkbGamma A C b 0 =
      ‖C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (‖b‖⁻¹ • b))‖ := by rfl
@[simp] theorem nsrGkbQ_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) :
    nsrGkbQ A C b 0 = (nsrGkbGamma A C b 0)⁻¹ •
      C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (‖b‖⁻¹ • b)) := by rfl
@[simp] theorem nsrGkbDelta_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbDelta A C b (i + 1) =
      ‖A.toEuclideanLin (nsrGkbQ A C b i) - nsrGkbGamma A C b i • nsrGkbP A C b i‖ := by rfl
@[simp] theorem nsrGkbP_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbP A C b (i + 1) = (nsrGkbDelta A C b (i + 1))⁻¹ •
      (A.toEuclideanLin (nsrGkbQ A C b i) - nsrGkbGamma A C b i • nsrGkbP A C b i) := by rfl
@[simp] theorem nsrGkbGamma_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbGamma A C b (i + 1) =
      ‖C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (nsrGkbP A C b (i + 1))) -
        nsrGkbDelta A C b (i + 1) • nsrGkbQ A C b i‖ := by rfl
@[simp] theorem nsrGkbQ_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbQ A C b (i + 1) = (nsrGkbGamma A C b (i + 1))⁻¹ •
      (C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (nsrGkbP A C b (i + 1))) -
        nsrGkbDelta A C b (i + 1) • nsrGkbQ A C b i) := by rfl

/-- Unconditional initial `NSR-GKB` alignment `δ₀ • p₀ = b`. -/
theorem nsrGkbDelta_zero_smul_nsrGkbP_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbDelta A C b 0 • nsrGkbP A C b 0 = b :=
  norm_smul_inv_norm_euclid b
/-- Unconditional initial projected adjoint relation `γ₀ • q₀ = P_{ker C} Aᵀ p₀`. -/
theorem nsrGkbGamma_zero_smul_nsrGkbQ_zero (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) : nsrGkbGamma A C b 0 • nsrGkbQ A C b 0 =
      C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (nsrGkbP A C b 0)) :=
  norm_smul_inv_norm_euclid _
/-- Unconditional forward `NSR-GKB` recurrence `δ_{i+1} • p_{i+1} = A q_i - γ_i • p_i`. -/
theorem nsrGkbDelta_succ_smul_nsrGkbP_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (i : ℕ) : nsrGkbDelta A C b (i + 1) • nsrGkbP A C b (i + 1) =
      A.toEuclideanLin (nsrGkbQ A C b i) - nsrGkbGamma A C b i • nsrGkbP A C b i :=
  norm_smul_inv_norm_euclid _
/-- Unconditional adjoint `NSR-GKB` recurrence
`γ_{i+1} • q_{i+1} = P_{ker C} Aᵀ p_{i+1} - δ_{i+1} • q_i`. -/
theorem nsrGkbGamma_succ_smul_nsrGkbQ_succ (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (i : ℕ) : nsrGkbGamma A C b (i + 1) • nsrGkbQ A C b (i + 1) =
      C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (nsrGkbP A C b (i + 1))) -
        nsrGkbDelta A C b (i + 1) • nsrGkbQ A C b i :=
  norm_smul_inv_norm_euclid _
end NsrGkbDefs

section NsrGkbInnerLS
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n]
/-- **Inner least-squares decomposition for `NSR-GKB`**:
`P_{ker C} Aᵀ u = Aᵀ u - C⁺ ((C * Aᵀ) u)`. -/
theorem nullSpaceProj_toEuclideanLin_transpose_apply (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (u : EuclideanSpace ℝ m) :
    C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin u) =
      Aᵀ.toEuclideanLin u - C.pinv.toEuclideanLin ((C * Aᵀ).toEuclideanLin u) := by
  rw [nullSpaceProj_def, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply]
  congr 1; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
/-- **Minimum 2-norm least-squares characterization of the `NSR-GKB` inner solve.** -/
theorem eq_pinv_mul_transpose_iff_isLeastSquaresSol_min_norm (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (u : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    x = C.pinv.toEuclideanLin ((C * Aᵀ).toEuclideanLin u) ↔
      C.IsLeastSquaresSol ((C * Aᵀ).toEuclideanLin u) x ∧
        ∀ y : EuclideanSpace ℝ n, C.IsLeastSquaresSol ((C * Aᵀ).toEuclideanLin u) y → ‖x‖ ≤ ‖y‖ :=
  eq_pinv_toEuclideanLin_iff_isLeastSquaresSol_min_norm C ((C * Aᵀ).toEuclideanLin u) x
end NsrGkbInnerLS

section NsrGkbOperatorAgreementAndInvariance
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]
private lemma nsrGkb_eq_operator_gkb_aux (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbP A C b i = (nullSpaceOp A C).gkbU b i ∧
      nsrGkbQ A C b i =
        (((nullSpaceOp A C).gkbV b i : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) ∧
      nsrGkbDelta A C b i = (nullSpaceOp A C).gkbDelta b i ∧
      nsrGkbGamma A C b i = (nullSpaceOp A C).gkbGamma b i := by
  induction i with
  | zero =>
    have hp : nsrGkbP A C b 0 = (nullSpaceOp A C).gkbU b 0 := by
      rw [nsrGkbP_zero, LinearMap.gkbU_zero]
    have hδ : nsrGkbDelta A C b 0 = (nullSpaceOp A C).gkbDelta b 0 := by
      rw [nsrGkbDelta_zero, LinearMap.gkbDelta_zero]
    let w₀ : LinearMap.ker C.toEuclideanLin := (nullSpaceOp A C).adjoint (‖b‖⁻¹ • b)
    have hs0 : C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (‖b‖⁻¹ • b)) =
        (w₀ : EuclideanSpace ℝ n) :=
      (coe_adjoint_nullSpaceOp_eq_nullSpaceProj A C (‖b‖⁻¹ • b)).symm
    have hγ : nsrGkbGamma A C b 0 = (nullSpaceOp A C).gkbGamma b 0 := by
      rw [nsrGkbGamma_zero, hs0, Submodule.norm_coe, LinearMap.gkbGamma_zero]
    have hv0 : (nullSpaceOp A C).gkbV b 0 = ((nullSpaceOp A C).gkbGamma b 0)⁻¹ • w₀ := by
      rw [LinearMap.gkbV_zero, ← LinearMap.gkbGamma_zero]
    exact ⟨hp, by rw [nsrGkbQ_zero, hγ, hs0, hv0, Submodule.coe_smul], hδ, hγ⟩
  | succ i ih =>
    rcases ih with ⟨hp, hq, hδ, hγ⟩
    have hr : A.toEuclideanLin (nsrGkbQ A C b i) - nsrGkbGamma A C b i • nsrGkbP A C b i =
        (nullSpaceOp A C) ((nullSpaceOp A C).gkbV b i) -
          (nullSpaceOp A C).gkbGamma b i • (nullSpaceOp A C).gkbU b i := by
      rw [hq, hγ, hp, nullSpaceOp_apply]
    have hδ' : nsrGkbDelta A C b (i + 1) = (nullSpaceOp A C).gkbDelta b (i + 1) := by
      rw [nsrGkbDelta_succ, LinearMap.gkbDelta_succ, hr]
    have hp' : nsrGkbP A C b (i + 1) = (nullSpaceOp A C).gkbU b (i + 1) := by
      rw [nsrGkbP_succ, hδ', hr, LinearMap.gkbU_succ, ← LinearMap.gkbDelta_succ]
    let w : LinearMap.ker C.toEuclideanLin :=
      (nullSpaceOp A C).adjoint ((nullSpaceOp A C).gkbU b (i + 1)) -
        (nullSpaceOp A C).gkbDelta b (i + 1) • (nullSpaceOp A C).gkbV b i
    have hs : C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (nsrGkbP A C b (i + 1))) -
        nsrGkbDelta A C b (i + 1) • nsrGkbQ A C b i = (w : EuclideanSpace ℝ n) := by
      dsimp only [w]
      rw [hp', hδ', hq, Submodule.coe_sub, Submodule.coe_smul,
        coe_adjoint_nullSpaceOp_eq_nullSpaceProj]
    have hγ' : nsrGkbGamma A C b (i + 1) = (nullSpaceOp A C).gkbGamma b (i + 1) := by
      rw [nsrGkbGamma_succ, hs, Submodule.norm_coe, LinearMap.gkbGamma_succ]
    have hv' : (nullSpaceOp A C).gkbV b (i + 1) =
        ((nullSpaceOp A C).gkbGamma b (i + 1))⁻¹ • w := by
      rw [LinearMap.gkbV_succ, ← LinearMap.gkbGamma_succ]
    exact ⟨hp', by rw [nsrGkbQ_succ, hγ', hs, hv', Submodule.coe_smul], hδ', hγ'⟩
/-- **Agreement of `NSR-GKB` scalars `δ_i` with operator GKB on `nullSpaceOp A C`.** -/
theorem nsrGkbDelta_eq_gkbDelta (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbDelta A C b i = (nullSpaceOp A C).gkbDelta b i :=
  (nsrGkb_eq_operator_gkb_aux A C b i).2.2.1
/-- **Agreement of `NSR-GKB` scalars `γ_i` with operator GKB on `nullSpaceOp A C`.** -/
theorem nsrGkbGamma_eq_gkbGamma (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbGamma A C b i = (nullSpaceOp A C).gkbGamma b i :=
  (nsrGkb_eq_operator_gkb_aux A C b i).2.2.2
/-- **Agreement of left `NSR-GKB` vectors `p_i` with operator GKB vectors `gkbU`.** -/
theorem nsrGkbP_eq_gkbU (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbP A C b i = (nullSpaceOp A C).gkbU b i := (nsrGkb_eq_operator_gkb_aux A C b i).1
/-- **Agreement of right `NSR-GKB` vectors `q_i` with ambient operator GKB vectors `gkbV`.** -/
theorem nsrGkbQ_eq_coe_gkbV (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m)
    (i : ℕ) : nsrGkbQ A C b i =
      (((nullSpaceOp A C).gkbV b i : LinearMap.ker C.toEuclideanLin) : EuclideanSpace ℝ n) :=
  (nsrGkb_eq_operator_gkb_aux A C b i).2.1

namespace IsOrthonormalNullBasis
/-- **Basis-invariance of `δ_i`** for any 2-orthonormal basis `W` of `ker C`. -/
theorem gkbDelta_mul_eq {t : Type*} [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W)
    (b : EuclideanSpace ℝ m) (i : ℕ) :
    ((A * W).toEuclideanLin).gkbDelta b i = nsrGkbDelta A C b i := by
  rw [hW.toEuclideanLin_mul_eq_comp A, LinearMap.gkbDelta_comp_right_linearIsometryEquiv,
    nsrGkbDelta_eq_gkbDelta]
/-- **Basis-invariance of `γ_i`** for any 2-orthonormal basis `W` of `ker C`. -/
theorem gkbGamma_mul_eq {t : Type*} [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W)
    (b : EuclideanSpace ℝ m) (i : ℕ) :
    ((A * W).toEuclideanLin).gkbGamma b i = nsrGkbGamma A C b i := by
  rw [hW.toEuclideanLin_mul_eq_comp A, LinearMap.gkbGamma_comp_right_linearIsometryEquiv,
    nsrGkbGamma_eq_gkbGamma]
/-- **Basis-invariance of `p_i`** for any 2-orthonormal basis `W` of `ker C`. -/
theorem gkbU_mul_eq {t : Type*} [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W)
    (b : EuclideanSpace ℝ m) (i : ℕ) :
    ((A * W).toEuclideanLin).gkbU b i = nsrGkbP A C b i := by
  rw [hW.toEuclideanLin_mul_eq_comp A, LinearMap.gkbU_comp_right_linearIsometryEquiv,
    nsrGkbP_eq_gkbU]
/-- **Basis-invariance of `q_i = W q̃_i`** for any 2-orthonormal basis `W` of `ker C`. -/
theorem toEuclideanLin_gkbV_mul_eq {t : Type*} [Fintype t] [DecidableEq t] (A : Matrix m n ℝ)
    {C : Matrix p n ℝ} {W : Matrix n t ℝ} (hW : IsOrthonormalNullBasis C W)
    (b : EuclideanSpace ℝ m) (i : ℕ) :
    W.toEuclideanLin (((A * W).toEuclideanLin).gkbV b i) = nsrGkbQ A C b i := by
  have h := congrArg Subtype.val
    (LinearMap.map_gkbV_comp_right_linearIsometryEquiv (nullSpaceOp A C) b
      hW.toLinearIsometryEquiv i)
  rw [← hW.toEuclideanLin_mul_eq_comp A, coe_toLinearIsometryEquiv_apply] at h
  exact h.trans (nsrGkbQ_eq_coe_gkbV A C b i).symm
end IsOrthonormalNullBasis
end NsrGkbOperatorAgreementAndInvariance

section NsrGkbKrylovSubspaces
variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]
private noncomputable def orthonormalBasisOfSpanEqEuclid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Submodule ℝ E} {k : ℕ} {f : Fin k → E}
    (hf : Orthonormal ℝ f) (hS : Submodule.span ℝ (Set.range f) = S) :
    OrthonormalBasis (Fin k) ℝ S := by
  let v : Fin k → S := fun i ↦ ⟨f i, hS ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  refine OrthonormalBasis.mk (v := v) (by rwa [← S.subtypeₗᵢ.orthonormal_comp_iff]) ?_
  rintro ⟨x, hx⟩ -
  have hmap :
      Submodule.span ℝ (Set.range f) = (Submodule.span ℝ (Set.range v)).map S.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rcases Submodule.mem_map.mp (hmap ▸ hS ▸ hx) with ⟨y, hy, rfl⟩; exact hy
private lemma nullSpaceOp_comp_adjoint_eq (A : Matrix m n ℝ) (C : Matrix p n ℝ) :
    (nullSpaceOp A C) ∘ₗ (nullSpaceOp A C).adjoint =
      (A * C.nullSpaceProj * Aᵀ).toEuclideanLin := by
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearMap.comp_apply, nullSpaceOp_apply, coe_adjoint_nullSpaceOp_eq_nullSpaceProj]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
private lemma subtype_pow_adjoint_comp_nullSpaceOp (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) :
    ∀ j : ℕ, ((((nullSpaceOp A C).adjoint ∘ₗ nullSpaceOp A C :
        Module.End ℝ (LinearMap.ker C.toEuclideanLin)) ^ j)
        ((nullSpaceOp A C).adjoint b) : EuclideanSpace ℝ n) =
      (((C.nullSpaceProj * Aᵀ * A).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ n)) ^ j)
        ((C.nullSpaceProj * Aᵀ).toEuclideanLin b)
  | 0 => by
      simp only [pow_zero, one_apply_eq_self, coe_adjoint_nullSpaceOp_eq_nullSpaceProj,
        toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  | j + 1 => by
      rw [pow_succ' _ j, mul_apply_eq_comp, LinearMap.comp_apply,
        coe_adjoint_nullSpaceOp_eq_nullSpaceProj, nullSpaceOp_apply,
        subtype_pow_adjoint_comp_nullSpaceOp A C b j, pow_succ' _ j, mul_apply_eq_comp]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
/-- Every right `NSR-GKB` vector `nsrGkbQ A C b i` lies in `LinearMap.ker C.toEuclideanLin`. -/
theorem nsrGkbQ_mem_ker (A : Matrix m n ℝ) (C : Matrix p n ℝ) (b : EuclideanSpace ℝ m) (i : ℕ) :
    nsrGkbQ A C b i ∈ LinearMap.ker C.toEuclideanLin := by
  rw [nsrGkbQ_eq_coe_gkbV]; exact ((nullSpaceOp A C).gkbV b i).2
/-- Prior to termination (`∀ i < k, γ_i * δ_i ≠ 0`), `(fun i : Fin k ↦ nsrGkbQ A C b i)` is
2-orthonormal. -/
theorem orthonormal_nsrGkbQ {A : Matrix m n ℝ} {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    Orthonormal ℝ (fun i : Fin k ↦ nsrGkbQ A C b i) := by
  have hnb' : ∀ i < k, (nullSpaceOp A C).gkbGamma b i * (nullSpaceOp A C).gkbDelta b i ≠ 0 :=
    fun i hi ↦ by rw [← nsrGkbGamma_eq_gkbGamma, ← nsrGkbDelta_eq_gkbDelta]; exact hnb i hi
  have hfun : (fun i : Fin k ↦ nsrGkbQ A C b i) =
      (LinearMap.ker C.toEuclideanLin).subtypeₗᵢ ∘ fun i : Fin k ↦ (nullSpaceOp A C).gkbV b i :=
    funext fun i ↦ nsrGkbQ_eq_coe_gkbV A C b i
  rw [hfun]; exact (LinearMap.ker C.toEuclideanLin).subtypeₗᵢ.orthonormal_comp_iff.mpr
    ((nullSpaceOp A C).orthonormal_gkbV hnb')
/-- **Krylov subspace characterization of right `NSR-GKB` vectors**:
`span {q_0, ..., q_{k-1}} = K_k(P_{ker C} Aᵀ A, P_{ker C} Aᵀ b)`. -/
theorem span_nsrGkbQ_eq_krylovSubspace {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    Submodule.span ℝ (Set.range fun i : Fin k ↦ nsrGkbQ A C b i) =
      Module.End.krylovSubspace (C.nullSpaceProj * Aᵀ * A).toEuclideanLin
        ((C.nullSpaceProj * Aᵀ).toEuclideanLin b) k := by
  have hnb' : ∀ i < k, (nullSpaceOp A C).gkbGamma b i * (nullSpaceOp A C).gkbDelta b i ≠ 0 :=
    fun i hi ↦ by rw [← nsrGkbGamma_eq_gkbGamma, ← nsrGkbDelta_eq_gkbDelta]; exact hnb i hi
  let K := LinearMap.ker C.toEuclideanLin
  have hspan := congrArg (Submodule.map K.subtype)
    ((nullSpaceOp A C).span_gkbV_eq_krylovSubspace hnb')
  have hlhs : (Submodule.span ℝ (Set.range fun i : Fin k ↦ (nullSpaceOp A C).gkbV b i)).map
      K.subtype = Submodule.span ℝ (Set.range fun i : Fin k ↦ nsrGkbQ A C b i) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℝ)
      (congrArg Set.range (funext fun i ↦ (nsrGkbQ_eq_coe_gkbV A C b i).symm))
  have hrhs : (Module.End.krylovSubspace ((nullSpaceOp A C).adjoint ∘ₗ nullSpaceOp A C)
      ((nullSpaceOp A C).adjoint b) k).map K.subtype =
      Module.End.krylovSubspace (C.nullSpaceProj * Aᵀ * A).toEuclideanLin
        ((C.nullSpaceProj * Aᵀ).toEuclideanLin b) k := by
    rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span,
      ← Set.image_comp]
    exact congrArg (Submodule.span ℝ)
      (Set.image_congr fun j _ ↦ subtype_pow_adjoint_comp_nullSpaceOp A C b j)
  exact hlhs.symm.trans (hspan.trans hrhs)
/-- **Orthonormal basis of `K_k(P_{ker C} Aᵀ A, P_{ker C} Aᵀ b)`** formed by `nsrGkbQ`. -/
noncomputable def nsrGkbQOrthonormalBasis (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    OrthonormalBasis (Fin k) ℝ
      (Module.End.krylovSubspace (C.nullSpaceProj * Aᵀ * A).toEuclideanLin
        ((C.nullSpaceProj * Aᵀ).toEuclideanLin b) k) :=
  orthonormalBasisOfSpanEqEuclid (orthonormal_nsrGkbQ hnb) (span_nsrGkbQ_eq_krylovSubspace hnb)
/-- Ambient vector formula for `nsrGkbQOrthonormalBasis`. -/
theorem coe_nsrGkbQOrthonormalBasis_apply (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) (i : Fin k) :
    (nsrGkbQOrthonormalBasis A C b hnb i : EuclideanSpace ℝ n) = nsrGkbQ A C b i := by
  simp [nsrGkbQOrthonormalBasis, orthonormalBasisOfSpanEqEuclid]
/-- Prior to termination (`∀ i < k, γ_i * δ_i ≠ 0`), `(fun i : Fin k ↦ nsrGkbP A C b i)` is
2-orthonormal. -/
theorem orthonormal_nsrGkbP {A : Matrix m n ℝ} {C : Matrix p n ℝ} {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    Orthonormal ℝ (fun i : Fin k ↦ nsrGkbP A C b i) := by
  have hnb' : ∀ i < k, (nullSpaceOp A C).gkbGamma b i * (nullSpaceOp A C).gkbDelta b i ≠ 0 :=
    fun i hi ↦ by rw [← nsrGkbGamma_eq_gkbGamma, ← nsrGkbDelta_eq_gkbDelta]; exact hnb i hi
  have hfun : (fun i : Fin k ↦ nsrGkbP A C b i) = fun i : Fin k ↦ (nullSpaceOp A C).gkbU b i :=
    funext fun i ↦ nsrGkbP_eq_gkbU A C b i
  rw [hfun]; exact (nullSpaceOp A C).orthonormal_gkbU hnb'
/-- **Krylov subspace characterization of left `NSR-GKB` vectors**:
`span {p_0, ..., p_{k-1}} = K_k(A P_{ker C} Aᵀ, b)`. -/
theorem span_nsrGkbP_eq_krylovSubspace {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    {b : EuclideanSpace ℝ m} {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    Submodule.span ℝ (Set.range fun i : Fin k ↦ nsrGkbP A C b i) =
      Module.End.krylovSubspace (A * C.nullSpaceProj * Aᵀ).toEuclideanLin b k := by
  have hnb' : ∀ i < k, (nullSpaceOp A C).gkbGamma b i * (nullSpaceOp A C).gkbDelta b i ≠ 0 :=
    fun i hi ↦ by rw [← nsrGkbGamma_eq_gkbGamma, ← nsrGkbDelta_eq_gkbDelta]; exact hnb i hi
  have hfun : (fun i : Fin k ↦ nsrGkbP A C b i) = fun i : Fin k ↦ (nullSpaceOp A C).gkbU b i :=
    funext fun i ↦ nsrGkbP_eq_gkbU A C b i
  rw [hfun, (nullSpaceOp A C).span_gkbU_eq_krylovSubspace hnb', nullSpaceOp_comp_adjoint_eq]
/-- **Orthonormal basis of `K_k(A P_{ker C} Aᵀ, b)`** formed by `nsrGkbP`. -/
noncomputable def nsrGkbPOrthonormalBasis (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) :
    OrthonormalBasis (Fin k) ℝ
      (Module.End.krylovSubspace (A * C.nullSpaceProj * Aᵀ).toEuclideanLin b k) :=
  orthonormalBasisOfSpanEqEuclid (orthonormal_nsrGkbP hnb) (span_nsrGkbP_eq_krylovSubspace hnb)
/-- Ambient vector formula for `nsrGkbPOrthonormalBasis`. -/
theorem coe_nsrGkbPOrthonormalBasis_apply (A : Matrix m n ℝ) (C : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) {k : ℕ}
    (hnb : ∀ i < k, nsrGkbGamma A C b i * nsrGkbDelta A C b i ≠ 0) (i : Fin k) :
    (nsrGkbPOrthonormalBasis A C b hnb i : EuclideanSpace ℝ m) = nsrGkbP A C b i := by
  simp [nsrGkbPOrthonormalBasis, orthonormalBasisOfSpanEqEuclid]

attribute [scoped simp] coe_nsrGkbQOrthonormalBasis_apply coe_nsrGkbPOrthonormalBasis_apply
end NsrGkbKrylovSubspaces

end Papers.arxiv_2501_01655
