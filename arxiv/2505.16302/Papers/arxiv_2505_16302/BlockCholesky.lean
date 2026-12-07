module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Besson, "Covariance matrix
   estimation in the singular case using regularized Cholesky factor", arXiv:2505.16302,
   https://arxiv.org/abs/2505.16302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Block Cholesky Decomposition, Schur Complement, and Stein's Loss Foundations

This module provides the shared `(n, p - n)` block-matrix infrastructure, partial and full
Cholesky block decompositions, Schur complement identity, exponential trace, Frobenius norm, and
Stein's loss function from Section 2.1 (equations (1) and (3)–(5)) of Olivier Besson, *"Covariance
matrix estimation in the singular case using regularized Cholesky factor"* (`arXiv:2505.16302v2`).

## Main declarations

* `Papers.«arxiv-2505.16302».splitEquiv`, `assembleBlocks`, `block₁₁`, `block₁₂`, `block₂₁`,
  `block₂₂`: canonical `(n, p - n)` index equivalence and `2 × 2` block extraction/assembly.
* `Papers.«arxiv-2505.16302».partialCholeskyFactor`,
  `Papers.«arxiv-2505.16302».partialCholeskyFactor_mul_transpose`: partial `p × n` Cholesky factor
  `G = [G₁₁; G₂₁]` and outer product `S = G Gᵀ` (equation (1)).
* `Papers.«arxiv-2505.16302».assembleLowerBlock`, `lowerBlock₁₁`, `lowerBlock₂₁`, `lowerBlock₂₂`,
  `cholesky_mul_transpose_blocks`, `schurComplement_cholesky_mul_transpose`: block Cholesky
  decomposition `Σ = L Lᵀ` and Schur complement `Σ₂₂ - Σ₂₁ Σ₁₁⁻¹ Σ₁₂ = L₂₂ L₂₂ᵀ`
  (equations (4)–(5)).
* `Papers.«arxiv-2505.16302».etr`, `frobeniusNormSq`, `steinLoss`, `steinLoss_congruence`:
  exponential trace, squared Frobenius norm, and Stein's loss `L(Σ̂, Σ)` (equation (3)).

## Source correspondence

Corresponds to `reg_chol_singular_arxiv.tex` (`arXiv:2505.16302v2`),
Section 2.1, equations (1) and (3)–(5).
-/

public section

noncomputable section

open TauCeti
open scoped Matrix

namespace Papers.arxiv_2505_16302

/-! ### 1. Index Equivalence and `2 × 2` Block Matrix Operations -/

/-- Canonical index equivalence partitioning `Fin p` into its first `n` coordinates (`Sum.inl`)
and its remaining `p - n` coordinates (`Sum.inr`) whenever `n ≤ p`. -/
def splitEquiv {n p : ℕ} (hnp : n ≤ p) : Fin n ⊕ Fin (p - n) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnp))

@[simp]
theorem splitEquiv_apply_inl {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    splitEquiv hnp (Sum.inl j) = Fin.castLE hnp j := by
  ext
  rfl

@[simp]
theorem splitEquiv_apply_inr {n p : ℕ} (hnp : n ≤ p) (k : Fin (p - n)) :
    splitEquiv hnp (Sum.inr k) = ⟨n + k.1, by omega⟩ := by
  ext
  rfl

@[simp]
theorem splitEquiv_symm_apply_castLE {n p : ℕ} (hnp : n ≤ p) (j : Fin n) :
    (splitEquiv hnp).symm (Fin.castLE hnp j) = Sum.inl j := by
  rw [← splitEquiv_apply_inl hnp j, Equiv.symm_apply_apply]

@[simp]
theorem splitEquiv_symm_apply_add {n p : ℕ} (hnp : n ≤ p) (k : Fin (p - n))
    (hk : n + k.1 < p) :
    (splitEquiv hnp).symm ⟨n + k.1, hk⟩ = Sum.inr k := by
  have h : (⟨n + k.1, hk⟩ : Fin p) = splitEquiv hnp (Sum.inr k) := by
    ext
    rfl
  rw [h, Equiv.symm_apply_apply]

/-- Assemble a `p × p` real matrix from four blocks of sizes `n × n`, `n × (p - n)`,
`(p - n) × n`, and `(p - n) × (p - n)` along `splitEquiv hnp`. -/
def assembleBlocks {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).submatrix (splitEquiv hnp).symm (splitEquiv hnp).symm

/-- Top-left `n × n` block of a `p × p` matrix along `splitEquiv hnp`. -/
def block₁₁ {n p : ℕ} (hnp : n ≤ p) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (M.submatrix (splitEquiv hnp) (splitEquiv hnp)).toBlocks₁₁

/-- Top-right `n × (p - n)` block of a `p × p` matrix along `splitEquiv hnp`. -/
def block₁₂ {n p : ℕ} (hnp : n ≤ p) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (p - n)) ℝ :=
  (M.submatrix (splitEquiv hnp) (splitEquiv hnp)).toBlocks₁₂

/-- Bottom-left `(p - n) × n` block of a `p × p` matrix along `splitEquiv hnp`. -/
def block₂₁ {n p : ℕ} (hnp : n ≤ p) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (p - n)) (Fin n) ℝ :=
  (M.submatrix (splitEquiv hnp) (splitEquiv hnp)).toBlocks₂₁

/-- Bottom-right `(p - n) × (p - n)` block of a `p × p` matrix along `splitEquiv hnp`. -/
def block₂₂ {n p : ℕ} (hnp : n ≤ p) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (p - n)) (Fin (p - n)) ℝ :=
  (M.submatrix (splitEquiv hnp) (splitEquiv hnp)).toBlocks₂₂

@[simp]
theorem assembleBlocks_submatrix {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂).submatrix (splitEquiv hnp) (splitEquiv hnp) =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  ext (i | i) (j | j) <;> simp [assembleBlocks]

@[simp]
theorem block₁₁_assembleBlocks {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    block₁₁ hnp (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂) = A₁₁ := by
  simp [block₁₁]

@[simp]
theorem block₁₂_assembleBlocks {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    block₁₂ hnp (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂) = A₁₂ := by
  simp [block₁₂]

@[simp]
theorem block₂₁_assembleBlocks {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    block₂₁ hnp (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂) = A₂₁ := by
  simp [block₂₁]

@[simp]
theorem block₂₂_assembleBlocks {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    block₂₂ hnp (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂) = A₂₂ := by
  simp [block₂₂]

/-- Reassembling the four extracted blocks of a `p × p` matrix recovers the original matrix. -/
theorem assembleBlocks_blocks {n p : ℕ} (hnp : n ≤ p) (M : Matrix (Fin p) (Fin p) ℝ) :
    assembleBlocks hnp (block₁₁ hnp M) (block₁₂ hnp M) (block₂₁ hnp M) (block₂₂ hnp M) = M := by
  ext i j
  simp only [assembleBlocks, block₁₁, block₁₂, block₂₁, block₂₂, Matrix.submatrix_apply]
  rcases h : (splitEquiv hnp).symm i with i' | i' <;>
    rcases h' : (splitEquiv hnp).symm j with j' | j'
  · have hi : i = splitEquiv hnp (Sum.inl i') := (Equiv.symm_apply_eq _).mp h
    have hj : j = splitEquiv hnp (Sum.inl j') := (Equiv.symm_apply_eq _).mp h'
    subst hi hj
    rfl
  · have hi : i = splitEquiv hnp (Sum.inl i') := (Equiv.symm_apply_eq _).mp h
    have hj : j = splitEquiv hnp (Sum.inr j') := (Equiv.symm_apply_eq _).mp h'
    subst hi hj
    rfl
  · have hi : i = splitEquiv hnp (Sum.inr i') := (Equiv.symm_apply_eq _).mp h
    have hj : j = splitEquiv hnp (Sum.inl j') := (Equiv.symm_apply_eq _).mp h'
    subst hi hj
    rfl
  · have hi : i = splitEquiv hnp (Sum.inr i') := (Equiv.symm_apply_eq _).mp h
    have hj : j = splitEquiv hnp (Sum.inr j') := (Equiv.symm_apply_eq _).mp h'
    subst hi hj
    rfl

/-- Transpose of an assembled `2 × 2` block matrix. -/
theorem assembleBlocks_transpose {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      assembleBlocks hnp A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ := by
  simp [assembleBlocks, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]

/-- Product of two assembled `2 × 2` block matrices. -/
theorem assembleBlocks_mul {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ)
    (B₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (B₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (B₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (B₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ * assembleBlocks hnp B₁₁ B₁₂ B₂₁ B₂₂ =
      assembleBlocks hnp (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  ext i j
  simp only [assembleBlocks, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (splitEquiv hnp).symm
    fun x ↦ Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ((splitEquiv hnp).symm i) x *
      Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ x ((splitEquiv hnp).symm j)]
  rcases (splitEquiv hnp).symm i with i' | i' <;>
    rcases (splitEquiv hnp).symm j with j' | j' <;>
    simp [Fintype.sum_sum_type, Matrix.mul_apply]

/-- Identity matrix written as an assembled `2 × 2` block matrix. -/
theorem assembleBlocks_one {n p : ℕ} (hnp : n ≤ p) :
    assembleBlocks hnp (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1 = 1 := by
  rw [assembleBlocks, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block inverse of a lower-triangular `2 × 2` block matrix with invertible diagonal blocks. -/
theorem assembleBlocks_inv_lower {n p : ℕ} (hnp : n ≤ p)
    {A₁₁ : Matrix (Fin n) (Fin n) ℝ} {A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ}
    (hA₁₁ : IsUnit A₁₁.det) (hA₂₂ : IsUnit A₂₂.det)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    (assembleBlocks hnp A₁₁ 0 A₂₁ A₂₂)⁻¹ =
      assembleBlocks hnp A₁₁⁻¹ 0 (-(A₂₂⁻¹ * A₂₁ * A₁₁⁻¹)) A₂₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [assembleBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, zero_add,
    Matrix.mul_nonsing_inv A₁₁ hA₁₁, Matrix.mul_nonsing_inv A₂₂ hA₂₂,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A₂₂ hA₂₂, Matrix.one_mul, add_neg_cancel, assembleBlocks_one]

/-- Determinant of a block lower-triangular matrix. -/
theorem det_assembleBlocks_zero₁₂ {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    (assembleBlocks hnp A₁₁ 0 A₂₁ A₂₂).det = A₁₁.det * A₂₂.det := by
  rw [assembleBlocks, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]

/-- Trace of an assembled `2 × 2` block matrix. -/
theorem trace_assembleBlocks {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) :
    (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂).trace = A₁₁.trace + A₂₂.trace := by
  change ∑ i : Fin p, (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ((splitEquiv hnp).symm i)
    ((splitEquiv hnp).symm i) = A₁₁.trace + A₂₂.trace
  rw [Equiv.sum_comp (splitEquiv hnp).symm
    fun x ↦ Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ x x]
  simp [Fintype.sum_sum_type, Matrix.trace, Matrix.diag]

/-- Diagonal matrix decomposed into `(n, p - n)` blocks. -/
theorem diagonal_eq_assembleBlocks {n p : ℕ} (hnp : n ≤ p) (d : Fin p → ℝ) :
    Matrix.diagonal d =
      assembleBlocks hnp (Matrix.diagonal fun j : Fin n ↦ d (Fin.castLE hnp j)) 0 0
        (Matrix.diagonal fun k : Fin (p - n) ↦ d ⟨n + k.1, by omega⟩) := by
  rw [assembleBlocks, Matrix.fromBlocks_diagonal]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rcases h : (splitEquiv hnp).symm i with j' | k'
    · have hi : i = splitEquiv hnp (Sum.inl j') := (Equiv.symm_apply_eq _).mp h
      simp [hi]
    · have hi : i = splitEquiv hnp (Sum.inr k') := (Equiv.symm_apply_eq _).mp h
      simp [hi]
  · have hsymm : (splitEquiv hnp).symm i ≠ (splitEquiv hnp).symm j :=
      (splitEquiv hnp).symm.injective.ne hij
    simp [hij, hsymm]

/-! ### 2. Positive-Diagonal Lower-Triangular Block Cholesky Decomposition -/

/-- Determinant of a positive-diagonal lower-triangular matrix is strictly positive. -/
theorem posDiagLower_det_pos {m : ℕ} (L : PosDiagLowerTriangular m) :
    0 < L.1.det := by
  rw [Matrix.det_of_isLowerTriangular L.1 L.2.1]
  exact Finset.prod_pos fun i _ ↦ L.2.2 i

/-- Determinant of a positive-diagonal lower-triangular matrix is a unit. -/
theorem posDiagLower_isUnit_det {m : ℕ} (L : PosDiagLowerTriangular m) :
    IsUnit L.1.det :=
  isUnit_iff_ne_zero.mpr (posDiagLower_det_pos L).ne'

/-- `L * Lᵀ` is symmetric positive definite for `L : PosDiagLowerTriangular m`. -/
theorem posDiagLower_mul_transpose_posDef {m : ℕ} (L : PosDiagLowerTriangular m) :
    (L.1 * L.1ᵀ).PosDef := by
  rw [← TauCeti.choleskyReconstruction_coe L]
  exact (TauCeti.choleskyReconstruction L).2

/-- Partial `p × n` Cholesky factor `G = [G₁₁; G₂₁]` of a rank-`n` sample covariance matrix
`S = G Gᵀ`, where `G₁₁` is `n × n` lower triangular with positive diagonal and `G₂₁` has
dimensions `(p - n) × n` (equation (1)). -/
def partialCholeskyFactor {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Matrix.fromRows G₁₁.1 G₂₁).submatrix (splitEquiv hnp).symm id

/-- Outer product `G Gᵀ` of the partial Cholesky factor `G = [G₁₁; G₂₁]` in block form
(equation (1)). -/
theorem partialCholeskyFactor_mul_transpose {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    partialCholeskyFactor hnp G₁₁ G₂₁ * (partialCholeskyFactor hnp G₁₁ G₂₁)ᵀ =
      assembleBlocks hnp (G₁₁.1 * G₁₁.1ᵀ) (G₁₁.1 * G₂₁ᵀ)
        (G₂₁ * G₁₁.1ᵀ) (G₂₁ * G₂₁ᵀ) := by
  ext i j
  simp only [partialCholeskyFactor, assembleBlocks, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply, id_eq]
  rcases (splitEquiv hnp).symm i with i' | i' <;>
    rcases (splitEquiv hnp).symm j with j' | j' <;>
    simp [Matrix.mul_apply]

private lemma assembleBlocks_isLowerTriangular {n p : ℕ} (hnp : n ≤ p)
    {A₁₁ : Matrix (Fin n) (Fin n) ℝ} {A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ}
    (hA₁₁ : A₁₁.IsLowerTriangular) (hA₂₂ : A₂₂.IsLowerTriangular)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    (assembleBlocks hnp A₁₁ 0 A₂₁ A₂₂).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i.1 < j.1 := OrderDual.toDual_lt_toDual.1 hij
  simp only [assembleBlocks, Matrix.submatrix_apply]
  rcases hx : (splitEquiv hnp).symm i with i' | k₁ <;>
    rcases hy : (splitEquiv hnp).symm j with j' | k₂
  · simp only [Matrix.fromBlocks_apply₁₁]
    refine hA₁₁ (OrderDual.toDual_lt_toDual.2 (show i'.1 < j'.1 from ?_))
    have hi : i = splitEquiv hnp (Sum.inl i') := (Equiv.symm_apply_eq _).mp hx
    have hj : j = splitEquiv hnp (Sum.inl j') := (Equiv.symm_apply_eq _).mp hy
    have hi_val : i.1 = i'.1 := congrArg Fin.val hi
    have hj_val : j.1 = j'.1 := congrArg Fin.val hj
    omega
  · simp
  · exfalso
    have hi : i = splitEquiv hnp (Sum.inr k₁) := (Equiv.symm_apply_eq _).mp hx
    have hj : j = splitEquiv hnp (Sum.inl j') := (Equiv.symm_apply_eq _).mp hy
    have hj_lt : j'.1 < n := j'.isLt
    have hi_val : i.1 = n + k₁.1 := congrArg Fin.val hi
    have hj_val : j.1 = j'.1 := congrArg Fin.val hj
    omega
  · simp only [Matrix.fromBlocks_apply₂₂]
    refine hA₂₂ (OrderDual.toDual_lt_toDual.2 (show k₁.1 < k₂.1 from ?_))
    have hi : i = splitEquiv hnp (Sum.inr k₁) := (Equiv.symm_apply_eq _).mp hx
    have hj : j = splitEquiv hnp (Sum.inr k₂) := (Equiv.symm_apply_eq _).mp hy
    have hi_val : i.1 = n + k₁.1 := congrArg Fin.val hi
    have hj_val : j.1 = n + k₂.1 := congrArg Fin.val hj
    omega

private lemma assembleBlocks_diag_pos {n p : ℕ} (hnp : n ≤ p)
    {A₁₁ : Matrix (Fin n) (Fin n) ℝ} {A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ}
    (hA₁₁ : ∀ j, 0 < A₁₁ j j) (hA₂₂ : ∀ k, 0 < A₂₂ k k)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ) (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (i : Fin p) :
    0 < (assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂) i i := by
  simp only [assembleBlocks, Matrix.submatrix_apply]
  rcases (splitEquiv hnp).symm i with j | k
  · exact hA₁₁ j
  · exact hA₂₂ k

/-- Assemble a `p × p` lower-triangular matrix with positive diagonal from blocks
`L₁₁` (`n × n`), `L₂₁` (`(p - n) × n`), and `L₂₂` (`(p - n) × (p - n)`) for `n ≤ p`. -/
def assembleLowerBlock {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n)
    (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) : PosDiagLowerTriangular p :=
  ⟨assembleBlocks hnp L₁₁.1 0 L₂₁ L₂₂.1,
    assembleBlocks_isLowerTriangular hnp L₁₁.2.1 L₂₂.2.1 L₂₁,
    assembleBlocks_diag_pos hnp L₁₁.2.2 L₂₂.2.2 0 L₂₁⟩

@[simp]
theorem assembleLowerBlock_coe {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n)
    (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) :
    (assembleLowerBlock hnp L₁₁ L₂₁ L₂₂).1 = assembleBlocks hnp L₁₁.1 0 L₂₁ L₂₂.1 := by
  rw [assembleLowerBlock]

/-- Top-left `n × n` lower-triangular Cholesky block `L₁₁` extracted from `L`. -/
def lowerBlock₁₁ {n p : ℕ} (hnp : n ≤ p) (L : PosDiagLowerTriangular p) :
    PosDiagLowerTriangular n :=
  ⟨block₁₁ hnp L.1,
    fun _ _ hij ↦ L.2.1 hij,
    fun j ↦ L.2.2 (splitEquiv hnp (Sum.inl j))⟩

/-- Bottom-left `(p - n) × n` Cholesky block `L₂₁` extracted from `L`. -/
def lowerBlock₂₁ {n p : ℕ} (hnp : n ≤ p) (L : PosDiagLowerTriangular p) :
    Matrix (Fin (p - n)) (Fin n) ℝ :=
  block₂₁ hnp L.1

/-- Bottom-right `(p - n) × (p - n)` lower-triangular Cholesky block `L₂₂` extracted from `L`. -/
def lowerBlock₂₂ {n p : ℕ} (hnp : n ≤ p) (L : PosDiagLowerTriangular p) :
    PosDiagLowerTriangular (p - n) :=
  ⟨block₂₂ hnp L.1,
    fun a b hij ↦ by
      have hab : a.1 < b.1 := OrderDual.toDual_lt_toDual.1 hij
      exact L.2.1 (OrderDual.toDual_lt_toDual.2 (show n + a.1 < n + b.1 by omega)),
    fun k ↦ L.2.2 (splitEquiv hnp (Sum.inr k))⟩

private lemma lowerBlock₁₂_eq_zero {n p : ℕ} (hnp : n ≤ p) (L : PosDiagLowerTriangular p) :
    block₁₂ hnp L.1 = 0 := by
  ext j k
  simp only [block₁₂, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.zero_apply]
  apply L.2.1
  refine OrderDual.toDual_lt_toDual.2 ?_
  have hj := j.isLt
  simp only [splitEquiv_apply_inl, splitEquiv_apply_inr, Fin.lt_def, Fin.val_castLE]
  omega

/-- Reconstruct `L` from its three lower-triangular Cholesky blocks `(L₁₁, L₂₁, L₂₂)`. -/
theorem eq_assembleBlocks_lowerBlocks {n p : ℕ} (hnp : n ≤ p)
    (L : PosDiagLowerTriangular p) :
    L.1 = assembleBlocks hnp (lowerBlock₁₁ hnp L).1 0 (lowerBlock₂₁ hnp L)
      (lowerBlock₂₂ hnp L).1 := by
  calc L.1 = assembleBlocks hnp (block₁₁ hnp L.1) (block₁₂ hnp L.1)
        (block₂₁ hnp L.1) (block₂₂ hnp L.1) := (assembleBlocks_blocks hnp L.1).symm
    _ = assembleBlocks hnp (lowerBlock₁₁ hnp L).1 0 (lowerBlock₂₁ hnp L)
          (lowerBlock₂₂ hnp L).1 := by
        rw [lowerBlock₁₂_eq_zero]
        rfl

/-- Block multiplication identity `Σ = L Lᵀ` expressing the four blocks of `Σ` in terms of
`L₁₁`, `L₂₁`, and `L₂₂` (equations (4)–(5)). -/
theorem cholesky_mul_transpose_blocks {n p : ℕ} (hnp : n ≤ p)
    (L : PosDiagLowerTriangular p) :
    L.1 * L.1ᵀ = assembleBlocks hnp
      ((lowerBlock₁₁ hnp L).1 * (lowerBlock₁₁ hnp L).1ᵀ)
      ((lowerBlock₁₁ hnp L).1 * (lowerBlock₂₁ hnp L)ᵀ)
      ((lowerBlock₂₁ hnp L) * (lowerBlock₁₁ hnp L).1ᵀ)
      ((lowerBlock₂₁ hnp L) * (lowerBlock₂₁ hnp L)ᵀ +
        (lowerBlock₂₂ hnp L).1 * (lowerBlock₂₂ hnp L).1ᵀ) := by
  conv_lhs => rw [eq_assembleBlocks_lowerBlocks hnp L]
  rw [assembleBlocks_transpose, assembleBlocks_mul]
  simp

/-- Schur complement identity `Σ₂₂ - Σ₂₁ Σ₁₁⁻¹ Σ₁₂ = L₂₂ L₂₂ᵀ` for `Σ = L Lᵀ` (equation (5)). -/
theorem schurComplement_cholesky_mul_transpose {n p : ℕ} (hnp : n ≤ p)
    (L : PosDiagLowerTriangular p) :
    let S := L.1 * L.1ᵀ
    block₂₂ hnp S - block₂₁ hnp S * (block₁₁ hnp S)⁻¹ * block₁₂ hnp S =
      (lowerBlock₂₂ hnp L).1 * (lowerBlock₂₂ hnp L).1ᵀ := by
  dsimp only
  set L₁₁ := lowerBlock₁₁ hnp L
  set L₂₁ := lowerBlock₂₁ hnp L
  set L₂₂ := lowerBlock₂₂ hnp L
  have hS : L.1 * L.1ᵀ = assembleBlocks hnp (L₁₁.1 * L₁₁.1ᵀ) (L₁₁.1 * L₂₁ᵀ)
      (L₂₁ * L₁₁.1ᵀ) (L₂₁ * L₂₁ᵀ + L₂₂.1 * L₂₂.1ᵀ) :=
    cholesky_mul_transpose_blocks hnp L
  rw [hS, block₁₁_assembleBlocks, block₁₂_assembleBlocks, block₂₁_assembleBlocks,
    block₂₂_assembleBlocks]
  have hunit : IsUnit L₁₁.1.det := posDiagLower_isUnit_det L₁₁
  have hinv_t : (L₁₁.1ᵀ)⁻¹ = (L₁₁.1⁻¹)ᵀ := (Matrix.transpose_nonsing_inv L₁₁.1).symm
  have hinv₁₁ : (L₁₁.1 * L₁₁.1ᵀ)⁻¹ = (L₁₁.1⁻¹)ᵀ * L₁₁.1⁻¹ := by
    rw [Matrix.mul_inv_rev, hinv_t]
  have hcancel : (L₂₁ * L₁₁.1ᵀ) * ((L₁₁.1⁻¹)ᵀ * L₁₁.1⁻¹) * (L₁₁.1 * L₂₁ᵀ) =
      L₂₁ * L₂₁ᵀ := by
    calc (L₂₁ * L₁₁.1ᵀ) * ((L₁₁.1⁻¹)ᵀ * L₁₁.1⁻¹) * (L₁₁.1 * L₂₁ᵀ)
        = L₂₁ * ((L₁₁.1ᵀ * (L₁₁.1⁻¹)ᵀ) * (L₁₁.1⁻¹ * L₁₁.1)) * L₂₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = L₂₁ * ((1 : Matrix (Fin n) (Fin n) ℝ) * 1) * L₂₁ᵀ := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L₁₁.1 hunit, Matrix.transpose_one]
      _ = L₂₁ * L₂₁ᵀ := by simp
  rw [hinv₁₁, hcancel, add_sub_cancel_left]

/-- Block product `L⁻¹ G` for a full Cholesky factor `L` and a partial Cholesky factor
`G = [G₁₁; G₂₁]`. -/
theorem inv_cholesky_mul_partialCholeskyFactor {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L : PosDiagLowerTriangular p) :
    let L₁₁ := lowerBlock₁₁ hnp L
    let L₂₁ := lowerBlock₂₁ hnp L
    let L₂₂ := lowerBlock₂₂ hnp L
    L.1⁻¹ * partialCholeskyFactor hnp G₁₁ G₂₁ =
      (Matrix.fromRows (L₁₁.1⁻¹ * G₁₁.1)
        (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))).submatrix (splitEquiv hnp).symm id := by
  dsimp only
  set L₁₁ := lowerBlock₁₁ hnp L
  set L₂₁ := lowerBlock₂₁ hnp L
  set L₂₂ := lowerBlock₂₂ hnp L
  have hL : L.1 = assembleBlocks hnp L₁₁.1 0 L₂₁ L₂₂.1 := eq_assembleBlocks_lowerBlocks hnp L
  rw [hL, assembleBlocks_inv_lower hnp (posDiagLower_isUnit_det L₁₁)
    (posDiagLower_isUnit_det L₂₂), assembleBlocks, partialCholeskyFactor]
  have hmul :
      Matrix.fromBlocks L₁₁.1⁻¹ 0 (-(L₂₂.1⁻¹ * L₂₁ * L₁₁.1⁻¹)) L₂₂.1⁻¹ *
        Matrix.fromRows G₁₁.1 G₂₁ =
      Matrix.fromRows (L₁₁.1⁻¹ * G₁₁.1) (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)) := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero]
    congr 1
    rw [Matrix.mul_sub, sub_eq_add_neg, add_comm]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [← hmul]
  ext i c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp (splitEquiv hnp).symm
    fun x ↦ Matrix.fromBlocks L₁₁.1⁻¹ 0 (-(L₂₂.1⁻¹ * L₂₁ * L₁₁.1⁻¹)) L₂₂.1⁻¹
      ((splitEquiv hnp).symm i) x * Matrix.fromRows G₁₁.1 G₂₁ x c

/-! ### 3. Exponential Trace, Frobenius Norm Squared, and Stein's Loss -/

/-- Exponential of the trace of a real square matrix: `\mathrm{etr}(A) = \exp(\mathrm{tr}(A))`. -/
def etr {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.exp A.trace

/-- Unfolding identity for `etr`. -/
theorem etr_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    etr A = Real.exp A.trace := by
  rw [etr]

@[simp]
theorem etr_zero {m : ℕ} : etr (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simp [etr]

theorem etr_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : 0 < etr A := by
  rw [etr_def]
  exact Real.exp_pos A.trace

theorem etr_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    etr (A + B) = etr A * etr B := by
  rw [etr_def, etr_def, etr_def, Matrix.trace_add, Real.exp_add]

/-- Squared Frobenius norm of a real `m × k` matrix: `\|M\|_F^2 = \mathrm{tr}(M^T M)`. -/
def frobeniusNormSq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- Unfolding identity for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq M = (Mᵀ * M).trace := by
  rw [frobeniusNormSq]

theorem frobeniusNormSq_eq_sum_sq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq M = ∑ i, ∑ j, M i j ^ 2 := by
  rw [frobeniusNormSq_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

theorem frobeniusNormSq_nonneg {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_sum_sq]
  exact Fintype.sum_nonneg fun _ ↦ Fintype.sum_nonneg fun _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_zero_iff {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_eq_sum_sq]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hi : ∑ j', M i j' ^ 2 = 0 := congrFun
    ((Fintype.sum_eq_zero_iff_of_nonneg fun _ ↦ Fintype.sum_nonneg fun _ ↦ sq_nonneg _).mp h) i
  have hij : M i j ^ 2 = 0 := congrFun
    ((Fintype.sum_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).mp hi) j
  exact sq_eq_zero_iff.mp hij

@[simp]
theorem frobeniusNormSq_zero {m k : ℕ} :
    frobeniusNormSq (0 : Matrix (Fin m) (Fin k) ℝ) = 0 := by
  simp [frobeniusNormSq]

theorem etr_neg_half_smul_transpose_mul {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    etr (-(1 / 2 : ℝ) • (Mᵀ * M)) = Real.exp (-(1 / 2 : ℝ) * frobeniusNormSq M) := by
  rw [etr_def, Matrix.trace_smul, smul_eq_mul, frobeniusNormSq_def]

/-- Stein's loss function `L(Σ̂, Σ) = tr(Σ̂ Σ⁻¹) - log |Σ̂ Σ⁻¹|` between `p × p` real matrices
(equation (3)). -/
def steinLoss {p : ℕ} (Shat S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Shat * S⁻¹).trace - Real.log (Shat * S⁻¹).det

/-- Congruence invariance of Stein's loss: `L(U A Uᵀ, U B Uᵀ) = L(A, B)` for invertible `U`. -/
theorem steinLoss_congruence {p : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : IsUnit U.det) (A B : Matrix (Fin p) (Fin p) ℝ) :
    steinLoss (U * A * Uᵀ) (U * B * Uᵀ) = steinLoss A B := by
  have hinv_t : (Uᵀ)⁻¹ = (U⁻¹)ᵀ := (Matrix.transpose_nonsing_inv U).symm
  have hinv : (U * B * Uᵀ)⁻¹ = (U⁻¹)ᵀ * B⁻¹ * U⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv_t, Matrix.mul_assoc]
  have hprod : (U * A * Uᵀ) * (U * B * Uᵀ)⁻¹ = U * (A * B⁻¹) * U⁻¹ := by
    calc (U * A * Uᵀ) * (U * B * Uᵀ)⁻¹
        = U * (A * (Uᵀ * (U⁻¹)ᵀ) * B⁻¹) * U⁻¹ := by
          rw [hinv]
          simp only [Matrix.mul_assoc]
      _ = U * (A * 1 * B⁻¹) * U⁻¹ := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul U hU, Matrix.transpose_one]
      _ = U * (A * B⁻¹) * U⁻¹ := by simp
  have htr : ((U * A * Uᵀ) * (U * B * Uᵀ)⁻¹).trace = (A * B⁻¹).trace := by
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  have hdet : ((U * A * Uᵀ) * (U * B * Uᵀ)⁻¹).det = (A * B⁻¹).det := by
    rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have hU0 : U.det ≠ 0 := hU.ne_zero
    field_simp [hU0]
  simp only [steinLoss, htr, hdet]

theorem steinLoss_eq_trace_sub_log_det_one {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    steinLoss A 1 = A.trace - Real.log A.det := by
  simp [steinLoss]

end Papers.arxiv_2505_16302
