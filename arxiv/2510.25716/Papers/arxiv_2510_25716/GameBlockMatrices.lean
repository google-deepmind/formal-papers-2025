module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v2), https://arxiv.org/abs/2510.25716v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.StableNashEquilibrium
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Finite-Dimensional Block Matrices, Skew Preconditioners, and Spectral Bounds

This module formalizes the finite-dimensional block-matrix formulation of SGA and LRSGA together
with reindexing invariance and smallest singular value bounds used in Vater, Foglia, Colao, and
Borzì, *A Low-Rank Symplectic Gradient Adjustment Method for Computing Nash Equilibria*
(`arXiv:2510.25716v2`, Sections 3 and 4.3):

* Canonical Euclidean equivalences `sumEuclideanEquiv`, `sumEuclideanCLE`, and `finSumEucIso`
  identifying `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)`,
  `EuclideanSpace ℝ (Fin m ⊕ Fin n)`, and `EuclideanSpace ℝ (Fin (m + n))`.
* Mixed partial derivative blocks `mixedHessianXY`, `mixedHessianYX`, skew-symmetric block matrix
  `lrsgaSkewMatrix`, preconditioner matrix `lrsgaPreconditionerMatrix` (`(eq:def_sga)`,
  `(MLRSGA)`–`(eq:def_sga_approx)`), and equivalence with `1 - τ • gameHessianSkew`.
* Reindexing invariance of `Matrix.IsHermitian.minEigenvalue` and smallest singular value positivity
  for invertible square matrices.

## Source correspondence

* Equations `(eq:def_sga)`–`(eq:sga_operator_Form)` (`main.tex:798-835`):
  `mixedHessianXY`, `mixedHessianYX`, `gameHessianSkew_eq_lrsgaSkewMatrix`,
  `lrsgaPreconditionerMatrix_gameHessian_eq`.
* Equations `(MLRSGA)`–`(eq:def_sga_approx)` (`main.tex:875-889`):
  `lrsgaSkewMatrix`, `lrsgaPreconditionerMatrix`, `lrsgaSkewMatrix_transpose`,
  `lrsgaPreconditionerMatrix_eq`.
* Spectral prerequisites for `lma:metricproperties` (`main.tex:2132-2219`):
  `isHermitian_minEigenvalue_reindex_self`, `singularValue_reindex_self`,
  `singularValue_min_pos_of_isUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open scoped InnerProductSpace Matrix

private lemma toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = (A.mulVec v.ofLp) i :=
  rfl

private lemma mul_toEuclideanLin_apply {m n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  exact congrFun (Matrix.one_mulVec v.ofLp) i

section EuclideanBlockMatrices

/-- Canonical linear equivalence identifying
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` with `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def sumEuclideanEquiv (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) where
  toFun w := WithLp.toLp 2 (Sum.elim w.1.ofLp w.2.ofLp)
  invFun z :=
    (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)), WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j)))
  left_inv w := by
    rcases w with ⟨x, y⟩
    ext <;> rfl
  right_inv z := by
    ext k
    cases k <;> rfl
  map_add' w₁ w₂ := by
    ext k
    cases k <;> rfl
  map_smul' c w := by
    ext k
    cases k <;> rfl

@[simp]
theorem sumEuclideanEquiv_apply_inl {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (sumEuclideanEquiv m n w).ofLp (Sum.inl i) = w.1.ofLp i :=
  rfl

@[simp]
theorem sumEuclideanEquiv_apply_inr {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (sumEuclideanEquiv m n w).ofLp (Sum.inr j) = w.2.ofLp j :=
  rfl

@[simp]
theorem sumEuclideanEquiv_symm_apply_fst {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (i : Fin m) :
    ((sumEuclideanEquiv m n).symm z).1.ofLp i = z.ofLp (Sum.inl i) :=
  rfl

@[simp]
theorem sumEuclideanEquiv_symm_apply_snd {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (j : Fin n) :
    ((sumEuclideanEquiv m n).symm z).2.ofLp j = z.ofLp (Sum.inr j) :=
  rfl

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)`
and `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def sumEuclideanCLE (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  (sumEuclideanEquiv m n).toContinuousLinearEquiv

theorem sumEuclideanCLE_def (m n : ℕ) :
    sumEuclideanCLE m n = (sumEuclideanEquiv m n).toContinuousLinearEquiv :=
  rfl

@[simp]
theorem sumEuclideanCLE_apply {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    sumEuclideanCLE m n w = sumEuclideanEquiv m n w :=
  rfl

@[simp]
theorem sumEuclideanCLE_symm_apply {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    (sumEuclideanCLE m n).symm z = (sumEuclideanEquiv m n).symm z :=
  (sumEuclideanCLE m n).injective (by simp)

theorem norm_sumEuclideanEquiv_sq {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖sumEuclideanEquiv m n w‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

theorem inner_sumEuclideanEquiv {m n : ℕ}
    (w₁ w₂ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ⟪sumEuclideanEquiv m n w₁, sumEuclideanEquiv m n w₂⟫_ℝ =
      ⟪w₁.1, w₂.1⟫_ℝ + ⟪w₁.2, w₂.2⟫_ℝ := by
  simp only [PiLp.inner_apply, sumEuclideanEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem norm_fst_le_sumEuclideanEquiv {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖w.1‖ ≤ ‖sumEuclideanEquiv m n w‖ := by
  have hsq : ‖w.1‖ ^ 2 ≤ ‖sumEuclideanEquiv m n w‖ ^ 2 := by
    rw [norm_sumEuclideanEquiv_sq]
    linarith [sq_nonneg ‖w.2‖]
  nlinarith [norm_nonneg w.1, norm_nonneg (sumEuclideanEquiv m n w)]

theorem norm_snd_le_sumEuclideanEquiv {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖w.2‖ ≤ ‖sumEuclideanEquiv m n w‖ := by
  have hsq : ‖w.2‖ ^ 2 ≤ ‖sumEuclideanEquiv m n w‖ ^ 2 := by
    rw [norm_sumEuclideanEquiv_sq]
    linarith [sq_nonneg ‖w.1‖]
  nlinarith [norm_nonneg w.2, norm_nonneg (sumEuclideanEquiv m n w)]

/-- Linear isometry equivalence identifying `EuclideanSpace ℝ (Fin m ⊕ Fin n)` with
`EuclideanSpace ℝ (Fin (m + n))` via `finSumFinEquiv`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def finSumEucIso (m n : ℕ) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + n)) where
  toFun z := WithLp.toLp 2 (fun k ↦ z.ofLp (finSumFinEquiv.symm k))
  invFun z := WithLp.toLp 2 (fun i ↦ z.ofLp (finSumFinEquiv i))
  left_inv z := by ext i; simp
  right_inv z := by ext k; simp
  map_add' z₁ z₂ := by ext k; rfl
  map_smul' c z := by ext k; rfl
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact finSumFinEquiv.symm.sum_comp fun i ↦ ‖z.ofLp i‖ ^ 2

@[simp]
theorem finSumEucIso_apply (m n : ℕ)
    (v : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (k : Fin (m + n)) :
    (finSumEucIso m n v).ofLp k = v.ofLp (finSumFinEquiv.symm k) :=
  rfl

@[simp]
theorem finSumEucIso_symm_apply (m n : ℕ)
    (v : EuclideanSpace ℝ (Fin (m + n))) (k : Fin m ⊕ Fin n) :
    ((finSumEucIso m n).symm v).ofLp k = v.ofLp (finSumFinEquiv k) :=
  rfl

theorem toEuclideanLin_reindex_self {m n : ℕ}
    (H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (m + n))) :
    (H.reindex finSumFinEquiv finSumFinEquiv).toEuclideanLin z =
      finSumEucIso m n (H.toEuclideanLin ((finSumEucIso m n).symm z)) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  ext k
  simp only [Matrix.reindex_apply, toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    finSumEucIso_apply, finSumEucIso_symm_apply]
  refine (e.sum_comp fun j ↦ H (e.symm k) (e.symm j) * z.ofLp j).symm.trans ?_
  simp only [e.symm_apply_apply]
  rfl

theorem spectralNorm_reindex_right {r m n : ℕ}
    (M : Matrix (Fin r) (Fin m ⊕ Fin n) ℝ) :
    (M.reindex (Equiv.refl (Fin r)) finSumFinEquiv).spectralNorm = M.spectralNorm := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let eIso := finSumEucIso m n
  have hlin : ∀ v : EuclideanSpace ℝ (Fin (m + n)),
      (M.reindex (Equiv.refl (Fin r)) e).toEuclideanLin v = M.toEuclideanLin (eIso.symm v) := by
    intro v
    ext i
    simp only [Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
      toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    refine (e.sum_comp fun j ↦ M i (e.symm j) * v.ofLp j).symm.trans ?_
    simp only [e.symm_apply_apply, eIso, finSumEucIso_symm_apply]
    rfl
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]
    intro v
    rw [hlin]
    simpa [eIso.symm.norm_map] using Matrix.norm_toEuclideanLin_le_spectralNorm M (eIso.symm v)
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
    intro v
    have h1 : M.toEuclideanLin v =
        (M.reindex (Equiv.refl (Fin r)) e).toEuclideanLin (eIso v) := by
      rw [hlin, eIso.symm_apply_apply]
    rw [h1]
    simpa [eIso.norm_map] using
      Matrix.norm_toEuclideanLin_le_spectralNorm (M.reindex (Equiv.refl (Fin r)) e) (eIso v)

theorem spectralNorm_reindex_self {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    (M.reindex finSumFinEquiv finSumFinEquiv).spectralNorm = M.spectralNorm := by
  let eIso := finSumEucIso m n
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg M)]
    intro z
    rw [toEuclideanLin_reindex_self, eIso.norm_map]
    simpa [eIso.symm.norm_map] using Matrix.norm_toEuclideanLin_le_spectralNorm M (eIso.symm z)
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
    intro z
    have h1 : M.toEuclideanLin z =
        eIso.symm ((M.reindex finSumFinEquiv finSumFinEquiv).toEuclideanLin (eIso z)) := by
      apply eIso.injective
      rw [eIso.apply_symm_apply, toEuclideanLin_reindex_self, eIso.symm_apply_apply]
    rw [h1, eIso.symm.norm_map]
    simpa [eIso.norm_map] using
      Matrix.norm_toEuclideanLin_le_spectralNorm (M.reindex finSumFinEquiv finSumFinEquiv) (eIso z)

/-- Mixed partial derivative block `∂²_{xy} f(w) ∈ ℝ^{m × n}`, equal to the `(1, 2)` block of
`gameHessian f g w`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def mixedHessianXY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (fderiv ℝ (partialGradX f) w (0, EuclideanSpace.single j 1)).ofLp i

theorem mixedHessianXY_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    mixedHessianXY f w = Matrix.of fun i j ↦
      (fderiv ℝ (partialGradX f) w (0, EuclideanSpace.single j 1)).ofLp i :=
  rfl

@[simp]
theorem mixedHessianXY_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    mixedHessianXY f w i j =
      (fderiv ℝ (partialGradX f) w (0, EuclideanSpace.single j 1)).ofLp i :=
  rfl

/-- Mixed partial derivative block `∂²_{yx} g(w) ∈ ℝ^{n × m}`, equal to the `(2, 1)` block of
`gameHessian f g w`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def mixedHessianYX {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦
    (fderiv ℝ (partialGradY g) w (EuclideanSpace.single i 1, 0)).ofLp j

theorem mixedHessianYX_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    mixedHessianYX g w = Matrix.of fun j i ↦
      (fderiv ℝ (partialGradY g) w (EuclideanSpace.single i 1, 0)).ofLp j :=
  rfl

@[simp]
theorem mixedHessianYX_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin m) :
    mixedHessianYX g w j i =
      (fderiv ℝ (partialGradY g) w (EuclideanSpace.single i 1, 0)).ofLp j :=
  rfl

/-- Skew-symmetric block matrix `α(M, N) = (1/2) [[0, M - Nᵀ], [N - Mᵀ, 0]]` used in SGA and
LRSGA `(eq:def_sga_approx)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lrsgaSkewMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (M - Nᵀ)) ((1 / 2 : ℝ) • (N - Mᵀ)) 0

theorem lrsgaSkewMatrix_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    lrsgaSkewMatrix M N =
      Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (M - Nᵀ)) ((1 / 2 : ℝ) • (N - Mᵀ)) 0 :=
  rfl

@[simp]
theorem lrsgaSkewMatrix_apply₁₁ {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    lrsgaSkewMatrix M N (Sum.inl i) (Sum.inl j) = 0 :=
  rfl

@[simp]
theorem lrsgaSkewMatrix_apply₁₂ {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    lrsgaSkewMatrix M N (Sum.inl i) (Sum.inr j) = (1 / 2 : ℝ) * (M i j - N j i) :=
  rfl

@[simp]
theorem lrsgaSkewMatrix_apply₂₁ {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    lrsgaSkewMatrix M N (Sum.inr i) (Sum.inl j) = (1 / 2 : ℝ) * (N i j - M j i) :=
  rfl

@[simp]
theorem lrsgaSkewMatrix_apply₂₂ {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    lrsgaSkewMatrix M N (Sum.inr i) (Sum.inr j) = 0 :=
  rfl

/-- Preconditioner matrix `M_{LRSGA}(M, N, τ) = [[I_m, -(τ/2)(M - Nᵀ)], [-(τ/2)(N - Mᵀ), I_n]]`
of `(eq:def_sga)` and `(MLRSGA)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lrsgaPreconditionerMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (τ : ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 (-(τ / 2) • (M - Nᵀ)) (-(τ / 2) • (N - Mᵀ)) 1

theorem lrsgaPreconditionerMatrix_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (τ : ℝ) :
    lrsgaPreconditionerMatrix M N τ =
      Matrix.fromBlocks 1 (-(τ / 2) • (M - Nᵀ)) (-(τ / 2) • (N - Mᵀ)) 1 :=
  rfl

theorem lrsgaSkewMatrix_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    (lrsgaSkewMatrix M N)ᵀ = -lrsgaSkewMatrix M N := by
  ext i j
  cases i <;> cases j <;>
    simp [lrsgaSkewMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring

theorem lrsgaPreconditionerMatrix_eq {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (τ : ℝ) :
    lrsgaPreconditionerMatrix M N τ = 1 - τ • lrsgaSkewMatrix M N := by
  ext i j
  cases i <;> cases j <;>
    simp [lrsgaPreconditionerMatrix, lrsgaSkewMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply]
  · ring
  · ring

/-- **Equation `(eq:DefSGAReformulated)`**: for `C²` payoffs `f, g`, the antisymmetric part `A(w)`
of the game Hessian equals `lrsgaSkewMatrix (∂²_{xy} f(w)) (∂²_{yx} g(w))`. -/
theorem gameHessianSkew_eq_lrsgaSkewMatrix {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) :
    gameHessianSkew f g w = lrsgaSkewMatrix (mixedHessianXY f w) (mixedHessianYX g w) := by
  have hf_ev : ∀ᶠ u in nhds w, DifferentiableAt ℝ f u :=
    (hf.eventually (by decide)).mono fun u hu ↦ hu.differentiableAt (by decide)
  have hg_ev : ∀ᶠ u in nhds w, DifferentiableAt ℝ g u :=
    (hg.eventually (by decide)).mono fun u hu ↦ hu.differentiableAt (by decide)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hf_dx : DifferentiableAt ℝ (partialGradX f) w := by
    rw [differentiableAt_piLp]
    intro i₁
    have hev : (fun u ↦ (partialGradX f u).ofLp i₁) =ᶠ[nhds w]
        (fun u ↦ fderiv ℝ f u (EuclideanSpace.single i₁ 1, 0)) :=
      hf_ev.mono fun u hu ↦ partialGradX_ofLp hu i₁
    have happ : DifferentiableAt ℝ
        (fun L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single i₁ 1, 0)) (fderiv ℝ f w) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i₁ 1, 0)).differentiableAt
    exact (happ.comp w hdf).congr_of_eventuallyEq hev
  have hg_dy : DifferentiableAt ℝ (partialGradY g) w := by
    rw [differentiableAt_piLp]
    intro i₂
    have hev : (fun u ↦ (partialGradY g u).ofLp i₂) =ᶠ[nhds w]
        (fun u ↦ fderiv ℝ g u (0, EuclideanSpace.single i₂ 1)) :=
      hg_ev.mono fun u hu ↦ partialGradY_ofLp hu i₂
    have happ : DifferentiableAt ℝ
        (fun L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ ↦
          L (0, EuclideanSpace.single i₂ 1)) (fderiv ℝ g w) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i₂ 1)).differentiableAt
    exact (happ.comp w hdg).congr_of_eventuallyEq hev
  have hdF : DifferentiableAt ℝ (gameGradient f g) w := hf_dx.prodMk hg_dy
  have hd_fst : ∀ ej, (fderiv ℝ (gameGradient f g) w ej).1 = fderiv ℝ (partialGradX f) w ej :=
    fun ej ↦ by
      have h1 : HasFDerivAt (partialGradX f)
          ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ (gameGradient f g) w)) w := by
        change HasFDerivAt (Prod.fst ∘ gameGradient f g) _ w
        exact (hasFDerivAt_fst (𝕜 := ℝ)).comp w hdF.hasFDerivAt
      exact congrArg (fun L ↦ L ej) (hf_dx.hasFDerivAt.unique h1).symm
  have hd_snd : ∀ ej, (fderiv ℝ (gameGradient f g) w ej).2 = fderiv ℝ (partialGradY g) w ej :=
    fun ej ↦ by
      have h1 : HasFDerivAt (partialGradY g)
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (gameGradient f g) w)) w := by
        change HasFDerivAt (Prod.snd ∘ gameGradient f g) _ w
        exact (hasFDerivAt_snd (𝕜 := ℝ)).comp w hdF.hasFDerivAt
      exact congrArg (fun L ↦ L ej) (hg_dy.hasFDerivAt.unique h1).symm
  ext i j
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      simp only [gameHessianSkew_apply, lrsgaSkewMatrix_apply₁₁]
      rw [gameHessian_apply_of_contDiffAt hf hg (Sum.inl i₁) (Sum.inl j₁),
        gameHessian_apply_of_contDiffAt hf hg (Sum.inl j₁) (Sum.inl i₁)]
      simp only [Sum.elim_inl]
      rw [(hf.isSymmSndFDerivAt (by simp)).eq]
      ring
    | inr j₂ =>
      simp only [gameHessianSkew_apply, lrsgaSkewMatrix_apply₁₂, gameHessian_apply,
        mixedHessianXY_apply, mixedHessianYX_apply, Sum.elim_inl, Sum.elim_inr, hd_fst, hd_snd]
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      simp only [gameHessianSkew_apply, lrsgaSkewMatrix_apply₂₁, gameHessian_apply,
        mixedHessianXY_apply, mixedHessianYX_apply, Sum.elim_inl, Sum.elim_inr, hd_fst, hd_snd]
    | inr j₂ =>
      simp only [gameHessianSkew_apply, lrsgaSkewMatrix_apply₂₂]
      rw [gameHessian_apply_of_contDiffAt hf hg (Sum.inr i₂) (Sum.inr j₂),
        gameHessian_apply_of_contDiffAt hf hg (Sum.inr j₂) (Sum.inr i₂)]
      simp only [Sum.elim_inr]
      rw [(hg.isSymmSndFDerivAt (by simp)).eq]
      ring

theorem lrsgaPreconditionerMatrix_gameHessian_eq {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (τ : ℝ) :
    lrsgaPreconditionerMatrix (mixedHessianXY f w) (mixedHessianYX g w) τ =
      1 - τ • gameHessianSkew f g w := by
  rw [lrsgaPreconditionerMatrix_eq, gameHessianSkew_eq_lrsgaSkewMatrix hf hg]

end EuclideanBlockMatrices

section EigenvaluesAndSingularValues

/-- Equivalence invariance of `Matrix.IsHermitian.minEigenvalue` under reindexing by
`finSumFinEquiv`. -/
theorem isHermitian_minEigenvalue_reindex_self {m n : ℕ} (hmn : 1 ≤ m + n)
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.IsHermitian)
    (hS_fin : (S.reindex finSumFinEquiv finSumFinEquiv).IsHermitian) :
    let _instNe_sum : Nonempty (Fin m ⊕ Fin n) :=
      ⟨finSumFinEquiv.symm ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
    let _instNe_fin : Nonempty (Fin (m + n)) :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
    hS_fin.minEigenvalue = hS.minEigenvalue := by
  let _instNe_sum : Nonempty (Fin m ⊕ Fin n) :=
    ⟨finSumFinEquiv.symm ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
  let _instNe_fin : Nonempty (Fin (m + n)) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
  let eIso := finSumEucIso m n
  let S_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := S.reindex finSumFinEquiv finSumFinEquiv
  refine le_antisymm ?_ ?_
  · let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m ⊕ Fin n)))
    let k₁ : Fin (Fintype.card (Fin m ⊕ Fin n)) :=
      ⟨Fintype.card (Fin m ⊕ Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let idx := e₁ k₁
    let v : EuclideanSpace ℝ (Fin m ⊕ Fin n) := hS.eigenvectorBasis idx
    have hv_norm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 idx
    have hSv : S.toEuclideanLin v = hS.minEigenvalue • v := by
      have h1 : S.toEuclideanLin v = (hS.eigenvalues idx : ℝ) • v := by
        ext j
        exact congrFun (hS.mulVec_eigenvectorBasis idx) j
      have h2 : hS.eigenvalues idx = hS.minEigenvalue := by
        rw [hS.eigenvalues_apply_equivOfCardEq k₁, ← hS.minEigenvalue_eq_eigenvalues₀_last]
      rwa [h2] at h1
    have hq := hS_fin.minEigenvalue_mul_norm_sq_le_re_inner (eIso v)
    rw [RCLike.re_to_real, real_inner_comm] at hq
    change hS_fin.minEigenvalue * ‖eIso v‖ ^ 2 ≤ ⟪S_fin.toEuclideanLin (eIso v), eIso v⟫_ℝ at hq
    rw [toEuclideanLin_reindex_self, eIso.symm_apply_apply, eIso.norm_map, hv_norm, one_pow,
      mul_one, hSv, map_smul, real_inner_smul_left, eIso.inner_map_map,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at hq
    exact hq
  · let e₂ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + n))))
    let k₂ : Fin (Fintype.card (Fin (m + n))) :=
      ⟨Fintype.card (Fin (m + n)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let idx := e₂ k₂
    let v : EuclideanSpace ℝ (Fin (m + n)) := hS_fin.eigenvectorBasis idx
    have hv_norm : ‖v‖ = 1 := hS_fin.eigenvectorBasis.orthonormal.1 idx
    have hSv : S_fin.toEuclideanLin v = hS_fin.minEigenvalue • v := by
      have h1 : S_fin.toEuclideanLin v = (hS_fin.eigenvalues idx : ℝ) • v := by
        ext j
        exact congrFun (hS_fin.mulVec_eigenvectorBasis idx) j
      have h2 : hS_fin.eigenvalues idx = hS_fin.minEigenvalue := by
        rw [hS_fin.eigenvalues_apply_equivOfCardEq k₂,
          ← hS_fin.minEigenvalue_eq_eigenvalues₀_last]
      rwa [h2] at h1
    have hq := hS.minEigenvalue_mul_norm_sq_le_re_inner (eIso.symm v)
    rw [RCLike.re_to_real, real_inner_comm] at hq
    have hS_ev : S.toEuclideanLin (eIso.symm v) = eIso.symm (S_fin.toEuclideanLin v) := by
      apply eIso.injective
      rw [eIso.apply_symm_apply, toEuclideanLin_reindex_self]
    rw [eIso.symm.norm_map, hv_norm, one_pow, mul_one, hS_ev, hSv, map_smul,
      real_inner_smul_left, eIso.symm.inner_map_map, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one] at hq
    exact hq

theorem singularValue_reindex_self {m n : ℕ}
    (H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) (k : ℕ) :
    (H.reindex finSumFinEquiv finSumFinEquiv).singularValue k = H.singularValue k := by
  let eIso := finSumEucIso m n
  rw [Matrix.singularValue_def, Matrix.singularValue_def]
  have hlin : (H.reindex finSumFinEquiv finSumFinEquiv).toEuclideanLin =
      eIso.toLinearIsometry.toLinearMap.comp
        (H.toEuclideanLin.comp (eIso.symm : EuclideanSpace ℝ (Fin (m + n)) →ₗ[ℝ] _)) := by
    ext z i
    exact congrArg (fun u : EuclideanSpace ℝ (Fin (m + n)) ↦ u.ofLp i)
      (toEuclideanLin_reindex_self H z)
  rw [hlin, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- For an invertible square matrix `H : Matrix (Fin d) (Fin d) ℝ` with `1 ≤ d`, the smallest
singular value `σ_{\min}(H) = H.singularValue (d - 1)` is strictly positive. -/
theorem singularValue_min_pos_of_isUnit {d : ℕ} (hd : 1 ≤ d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hinv : IsUnit H) :
    0 < H.singularValue (d - 1) := by
  rw [Matrix.singularValue_pos_iff, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hrange_top : LinearMap.range H.toEuclideanLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(H⁻¹).toEuclideanLin y, ?_⟩
    rw [← mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv),
      one_toEuclideanLin_apply]
  rw [hrange_top, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  omega

end EigenvaluesAndSingularValues

end Papers.arxiv_2510_25716
