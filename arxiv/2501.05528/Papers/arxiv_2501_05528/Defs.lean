module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Anna Yesypenko, James
   Levitt, Per-Gunnar Martinsson, "Randomized Block Low-Rank Matrix Compression by Tagging",
   arXiv:2501.05528v2, https://arxiv.org/abs/2501.05528v2, DOI: https://doi.org/10.1137/25m175857x.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalMatrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Uniform BLR Compression by Tagging

Foundational definitions and algebraic lemmas for randomized compression of strongly admissible
uniform Block Low-Rank (BLR) matrices in `arXiv:2501.05528v2` (*"Randomized Rank-Structured
Matrix Compression by Tagging"* / *"Randomized Block Low-Rank Matrix Compression by Tagging"*
by Katherine J. Pearce, Anna Yesypenko, James Levitt, and Per-Gunnar Martinsson):

1. **Orthonormal column-space and null-space basis extraction (`colBasis`, `nullBasis`)**:
   built on `Matrix.exists_unitary_colBasis` and `Matrix.exists_unitary_rowBasis`, providing `k`
   orthonormal columns spanning `col(B)` whenever `B.rank ≤ k ≤ m`, and `k` orthonormal columns in
   `ker(B)` whenever `B.rank + k ≤ n`.
2. **Block matrix slicing and strong-admissibility neighborhoods (`blockSubmatrix`, `rowBlock`,
   `closedNeighbors`, `farField`, `oneDimNeighborGraph`)**: blockwise matrix multiplication
   identities, closed neighbor sets `𝒩_i` and far-field complements `ℱ_i = [b] \ 𝒩_i` induced by
   a symmetric neighbor graph `G : SimpleGraph (Fin b)`, and the 1D banded neighbor graph on `b`
   blocks with `|𝒩_i| ≤ 3`.
3. **Block-diagonal cluster bases and uniform BLR factorization (`blockDiagMat`,
   `UniformBLRFactors`, `UniformBLRFactors.toMatrix`, `discrepancyMatrix`)**: block-diagonal
   orthonormality equivalences, bridge to `Matrix.h2OneLevelMatrix`, and the near-field discrepancy
   matrix `B = A - U * Ã * Vᴴ` vanishing on far-field blocks.

## Main declarations

- `Papers.arxiv_2501_05528.colBasis`, `Papers.arxiv_2501_05528.colBasis_isUnitaryCols`,
  `Papers.arxiv_2501_05528.colBasis_proj_mul`,
  `Papers.arxiv_2501_05528.range_mulVecLin_le_colBasis`.
- `Papers.arxiv_2501_05528.nullBasis`, `Papers.arxiv_2501_05528.nullBasis_isUnitaryCols`,
  `Papers.arxiv_2501_05528.mul_nullBasis_eq_zero`,
  `Papers.arxiv_2501_05528.range_nullBasis_le_ker`.
- `Papers.arxiv_2501_05528.blockSubmatrix`, `Papers.arxiv_2501_05528.rowBlock`,
  `Papers.arxiv_2501_05528.block_mul_apply`, `Papers.arxiv_2501_05528.rowBlock_mul_apply`.
- `Papers.arxiv_2501_05528.closedNeighbors`, `Papers.arxiv_2501_05528.farField`,
  `Papers.arxiv_2501_05528.sum_univ_eq_closedNeighbors_add_farField`,
  `Papers.arxiv_2501_05528.oneDimNeighborGraph`,
  `Papers.arxiv_2501_05528.card_closedNeighbors_oneDimNeighborGraph_le`.
- `Papers.arxiv_2501_05528.blockDiagMat`,
  `Papers.arxiv_2501_05528.conjTranspose_blockDiagMat_mul_self_eq_one_iff`,
  `Papers.arxiv_2501_05528.UniformBLRFactors`,
  `Papers.arxiv_2501_05528.UniformBLRFactors.toMatrix`,
  `Papers.arxiv_2501_05528.discrepancyMatrix`.

## Source correspondence

- `sec_bg.tex`, Sections 2.3 and 2.5:
  - `\col(\mB, k)` and `\nullsp(\mB, k)`: `colBasis`, `nullBasis`.
  - Neighbor sets `\mathcal{N}_\ell` and far-field
    `\mathcal{F}_\ell = [b] \setminus \mathcal{N}_\ell`: `closedNeighbors`, `farField`.
  - `fig_BLR2_matrix.tex`: `oneDimNeighborGraph`,
    `card_closedNeighbors_oneDimNeighborGraph_le`, `closedNeighbors_oneDim_eight_two`,
    `farField_oneDim_eight_two`.
  - Eq. (2.5) and Eq. (2.9):
    `blockDiagMat`, `UniformBLRFactors`, `UniformBLRFactors.toMatrix`, `discrepancyMatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2501_05528

/-! ### 1. Orthonormal Column-Space and Null-Space Basis Operators (`col` and `null`) -/

section BasisOperators

variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Orthonormal column-space basis operator `col(B, k)`: returns an `m × k` matrix with
orthonormal columns formed from the leading `k` columns of a unitary QR factor of `B`. When
`B.rank ≤ k`, its column space contains the column space of `B`. -/
@[nolint defsWithUnderscore]
noncomputable def colBasis (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    Matrix (Fin m) (Fin k) 𝕜 :=
  ((Matrix.exists_unitary_colBasis B).choose : Matrix (Fin m) (Fin m) 𝕜).submatrix
    id (Fin.castLE hkm)

/-- Definitional expansion of `colBasis` as a column submatrix of the unitary factor from
`Matrix.exists_unitary_colBasis`. -/
theorem colBasis_def (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    colBasis B k hkm =
      ((Matrix.exists_unitary_colBasis B).choose : Matrix (Fin m) (Fin m) 𝕜).submatrix
        id (Fin.castLE hkm) := by rfl

/-- The columns of `colBasis B k hkm` are orthonormal (`Qᴴ * Q = 1`). -/
theorem colBasis_isUnitaryCols (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    (colBasis B k hkm).IsUnitaryCols :=
  Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup
    (Matrix.exists_unitary_colBasis B).choose_spec.1 hkm

/-- Orthonormality in matrix-product form: `(colBasis B k hkm)ᴴ * colBasis B k hkm = 1`. -/
@[simp]
theorem conjTranspose_colBasis_mul_self (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    (colBasis B k hkm)ᴴ * colBasis B k hkm = 1 :=
  Matrix.isUnitaryCols_iff.mp (colBasis_isUnitaryCols B k hkm)

/-- Orthogonal projection identity for `colBasis`: whenever `B.rank ≤ k` and `k ≤ m`,
`colBasis B k hkm * (colBasis B k hkm)ᴴ * B = B`. -/
theorem colBasis_proj_mul (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ)
    (hk : B.rank ≤ k) (hkm : k ≤ m) :
    colBasis B k hkm * (colBasis B k hkm)ᴴ * B = B := by
  classical
  have hspec := (Matrix.exists_unitary_colBasis B).choose_spec
  let Q : Matrix (Fin m) (Fin m) 𝕜 := (Matrix.exists_unitary_colBasis B).choose
  have hQ : Q ∈ Matrix.unitaryGroup (Fin m) 𝕜 := hspec.1
  have hQ₂B : (Q.submatrix id (fun t : Fin (m - B.rank) ↦ (⟨B.rank + t.1, by omega⟩ : Fin m)))ᴴ *
      B = 0 := hspec.2.2.2
  let Q₁ := colBasis B k hkm
  let Qrem : Matrix (Fin m) (Fin (m - k)) 𝕜 :=
    Q.submatrix id (fun t : Fin (m - k) ↦ ⟨k + t.1, by omega⟩)
  have hQremB : Qremᴴ * B = 0 := by
    ext t j
    have hidx : (⟨k + t.1, by omega⟩ : Fin m) =
        ⟨B.rank + ((k - B.rank) + t.1), by omega⟩ := by
      ext
      simp only
      omega
    have h0 : ((Q.submatrix id (fun s : Fin (m - B.rank) ↦
        (⟨B.rank + s.1, by omega⟩ : Fin m)))ᴴ * B) ⟨(k - B.rank) + t.1, by omega⟩ j = 0 := by
      rw [hQ₂B, Matrix.zero_apply]
    rw [Matrix.zero_apply]
    simpa only [Qrem, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, hidx] using h0
  have hsplit : Q₁ * Q₁ᴴ + Qrem * Qremᴴ = 1 := by
    simpa only [Q₁, colBasis_def, Qrem] using
      Matrix.submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup hQ hkm
  calc Q₁ * Q₁ᴴ * B
      = Q₁ * Q₁ᴴ * B + Qrem * (Qremᴴ * B) := by rw [hQremB, Matrix.mul_zero, add_zero]
    _ = (Q₁ * Q₁ᴴ + Qrem * Qremᴴ) * B := by
        rw [Matrix.add_mul, Matrix.mul_assoc Qrem Qremᴴ B]
    _ = (1 : Matrix (Fin m) (Fin m) 𝕜) * B := by rw [hsplit]
    _ = B := Matrix.one_mul B

/-- Range inclusion for `colBasis`: whenever `B.rank ≤ k` and `k ≤ m`, the column space of `B` is
contained in the column space of `colBasis B k hkm`. -/
theorem range_mulVecLin_le_colBasis (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ)
    (hk : B.rank ≤ k) (hkm : k ≤ m) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range (colBasis B k hkm).mulVecLin := by
  rintro y ⟨x, rfl⟩
  refine ⟨(colBasis B k hkm)ᴴ *ᵥ (B *ᵥ x), ?_⟩
  have h : (colBasis B k hkm) *ᵥ ((colBasis B k hkm)ᴴ *ᵥ (B *ᵥ x)) =
      (colBasis B k hkm * (colBasis B k hkm)ᴴ * B) *ᵥ x := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simpa only [Matrix.mulVecLin_apply, colBasis_proj_mul B k hk hkm] using h

/-- Orthonormal null-space basis operator `null(B, k)`: returns an `n × k` matrix whose columns
are the trailing `k` columns of a unitary row-basis factor of `B`. When `B.rank + k ≤ n`, its
columns are orthonormal and lie in `ker(B)`. -/
@[nolint defsWithUnderscore]
noncomputable def nullBasis (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkn : k ≤ n) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  ((Matrix.exists_unitary_rowBasis B).choose : Matrix (Fin n) (Fin n) 𝕜).submatrix
    id (fun t : Fin k ↦ ⟨(n - k) + t.1, by omega⟩)

/-- Definitional expansion of `nullBasis`. -/
theorem nullBasis_def (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkn : k ≤ n) :
    nullBasis B k hkn =
      ((Matrix.exists_unitary_rowBasis B).choose : Matrix (Fin n) (Fin n) 𝕜).submatrix
        id (fun t : Fin k ↦ ⟨(n - k) + t.1, by omega⟩) := by rfl

/-- The columns of `nullBasis B k hkn` are orthonormal (`Zᴴ * Z = 1`). -/
theorem nullBasis_isUnitaryCols (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkn : k ≤ n) :
    (nullBasis B k hkn).IsUnitaryCols := by
  classical
  have hQ : (Matrix.exists_unitary_rowBasis B).choose ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
    (Matrix.exists_unitary_rowBasis B).choose_spec.1
  let Q : Matrix (Fin n) (Fin n) 𝕜 := (Matrix.exists_unitary_rowBasis B).choose
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  have hQQ : (Qᴴ * Q) ⟨(n - k) + i.1, by omega⟩ ⟨(n - k) + j.1, by omega⟩ =
      (1 : Matrix (Fin n) (Fin n) 𝕜) ⟨(n - k) + i.1, by omega⟩ ⟨(n - k) + j.1, by omega⟩ := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQ]
  have hidx : ((⟨(n - k) + i.1, by omega⟩ : Fin n) = ⟨(n - k) + j.1, by omega⟩) ↔ i = j := by
    simp [Fin.ext_iff]
  simpa only [nullBasis_def, Q, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, hidx] using hQQ

/-- Orthonormality in matrix-product form: `(nullBasis B k hkn)ᴴ * nullBasis B k hkn = 1`. -/
@[simp]
theorem conjTranspose_nullBasis_mul_self (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hkn : k ≤ n) :
    (nullBasis B k hkn)ᴴ * nullBasis B k hkn = 1 :=
  Matrix.isUnitaryCols_iff.mp (nullBasis_isUnitaryCols B k hkn)

/-- Null-space annihilation property: whenever `B.rank + k ≤ n`, `B * nullBasis B k _ = 0`. -/
theorem mul_nullBasis_eq_zero (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hk : B.rank + k ≤ n) :
    B * nullBasis B k (by omega) = 0 := by
  have hBQ := (Matrix.exists_unitary_rowBasis B).choose_spec.2.2.2
  let Q : Matrix (Fin n) (Fin n) 𝕜 := (Matrix.exists_unitary_rowBasis B).choose
  ext i t
  have hidx : (⟨(n - k) + t.1, by omega⟩ : Fin n) =
      ⟨B.rank + (((n - k) - B.rank) + t.1), by omega⟩ := by
    ext
    simp only
    omega
  have h0 : (B * Q.submatrix id (fun s : Fin (n - B.rank) ↦
      (⟨B.rank + s.1, by omega⟩ : Fin n))) i ⟨((n - k) - B.rank) + t.1, by omega⟩ = 0 := by
    rw [hBQ, Matrix.zero_apply]
  rw [Matrix.zero_apply]
  simpa only [nullBasis_def, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hidx] using h0

/-- Kernel inclusion for `nullBasis`: whenever `B.rank + k ≤ n`, the column space of
`nullBasis B k _` is contained in `ker(B)`. -/
theorem range_nullBasis_le_ker (B : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) (hk : B.rank + k ≤ n) :
    LinearMap.range (nullBasis B k (by omega)).mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  rintro x ⟨y, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    mul_nullBasis_eq_zero B k hk, Matrix.zero_mulVec]

end BasisOperators

/-! ### 2. Block Matrix Slicing and Strong Admissibility Neighborhoods -/

section BlockStructure

/-- The `(i, j)` subblock of size `m × n` extracted from a `b × b` block-partitioned matrix
`A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜`. -/
@[nolint defsWithUnderscore]
def blockSubmatrix {b m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜) (i j : Fin b) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  A.submatrix (Prod.mk i) (Prod.mk j)

/-- Definitional formula for `blockSubmatrix`. -/
theorem blockSubmatrix_def {b m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜) (i j : Fin b) :
    blockSubmatrix A i j = A.submatrix (Prod.mk i) (Prod.mk j) := by rfl

/-- Entrywise evaluation of `blockSubmatrix`. -/
@[simp, grind =]
theorem blockSubmatrix_apply {b m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜) (i j : Fin b) (r : Fin m) (c : Fin n) :
    blockSubmatrix A i j r c = A (i, r) (j, c) := by rfl

/-- Extensionality for `b × b` block-partitioned matrices: two matrices are equal if and only if
all of their `m × n` subblocks agree. -/
theorem blockSubmatrix_ext {b m n : ℕ} {𝕜 : Type*}
    {A B : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜}
    (h : ∀ i j, blockSubmatrix A i j = blockSubmatrix B i j) : A = B := by
  ext ⟨i, r⟩ ⟨j, c⟩
  exact Matrix.ext_iff.mpr (h i j) r c

/-- The `i`-th block-row `Y(I_i, :)` of size `m × α` extracted from a row-partitioned matrix
`Y : Matrix (Fin b × Fin m) α 𝕜`. -/
@[nolint defsWithUnderscore]
def rowBlock {b m : ℕ} {α 𝕜 : Type*} (Y : Matrix (Fin b × Fin m) α 𝕜) (i : Fin b) :
    Matrix (Fin m) α 𝕜 :=
  Y.submatrix (Prod.mk i) id

/-- Definitional formula for `rowBlock`. -/
theorem rowBlock_def {b m : ℕ} {α 𝕜 : Type*} (Y : Matrix (Fin b × Fin m) α 𝕜) (i : Fin b) :
    rowBlock Y i = Y.submatrix (Prod.mk i) id := by rfl

/-- Entrywise evaluation of `rowBlock`. -/
@[simp, grind =]
theorem rowBlock_apply {b m : ℕ} {α 𝕜 : Type*} (Y : Matrix (Fin b × Fin m) α 𝕜)
    (i : Fin b) (r : Fin m) (c : α) :
    rowBlock Y i r c = Y (i, r) c := by rfl

/-- Extensionality for row-partitioned matrices via `rowBlock`. -/
theorem rowBlock_ext {b m : ℕ} {α 𝕜 : Type*} {Y Z : Matrix (Fin b × Fin m) α 𝕜}
    (h : ∀ i, rowBlock Y i = rowBlock Z i) : Y = Z := by
  ext ⟨i, r⟩ c
  exact Matrix.ext_iff.mpr (h i) r c

@[simp, grind =]
theorem rowBlock_add {b m : ℕ} {α 𝕜 : Type*} [Add 𝕜]
    (Y Z : Matrix (Fin b × Fin m) α 𝕜) (i : Fin b) :
    rowBlock (Y + Z) i = rowBlock Y i + rowBlock Z i := by rfl

@[simp, grind =]
theorem rowBlock_smul {b m : ℕ} {α R 𝕜 : Type*} [SMul R 𝕜]
    (a : R) (Y : Matrix (Fin b × Fin m) α 𝕜) (i : Fin b) :
    rowBlock (a • Y) i = a • rowBlock Y i := by rfl

@[simp, grind =]
theorem rowBlock_sum {b m : ℕ} {α ι 𝕜 : Type*} [AddCommMonoid 𝕜]
    (s : Finset ι) (f : ι → Matrix (Fin b × Fin m) α 𝕜) (i : Fin b) :
    rowBlock (∑ x ∈ s, f x) i = ∑ x ∈ s, rowBlock (f x) i := by
  ext r c
  simp only [rowBlock_apply, Matrix.sum_apply]

@[simp, grind =]
theorem blockSubmatrix_conjTranspose {b m n : ℕ} {𝕜 : Type*} [Star 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜) (i : Fin b) (j : Fin b) :
    blockSubmatrix Aᴴ i j = (blockSubmatrix A j i)ᴴ := by rfl

@[simp, grind =]
theorem blockSubmatrix_add {b m n : ℕ} {𝕜 : Type*} [Add 𝕜]
    (A B : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜) (i : Fin b) (j : Fin b) :
    blockSubmatrix (A + B) i j = blockSubmatrix A i j + blockSubmatrix B i j := by rfl

@[simp, grind =]
theorem blockSubmatrix_one_eq {b m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (i : Fin b) :
    blockSubmatrix (1 : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) i i = 1 := by
  ext r c
  simp only [blockSubmatrix_apply, Matrix.one_apply, Prod.mk.injEq, true_and]

@[simp, grind =]
theorem blockSubmatrix_one_ne {b m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {i j : Fin b}
    (hij : i ≠ j) :
    blockSubmatrix (1 : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) i j = 0 := by
  ext r c
  simp only [blockSubmatrix_apply, Matrix.one_apply, Prod.mk.injEq, hij, false_and,
    ↓reduceIte, Matrix.zero_apply]

/-- Block-matrix multiplication rule: `(A * X)_{i, j} = ∑ l, A_{i, l} * X_{l, j}`. -/
theorem block_mul_apply {b m p q : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin p) 𝕜)
    (X : Matrix (Fin b × Fin p) (Fin b × Fin q) 𝕜) (i j : Fin b) :
    blockSubmatrix (A * X) i j = ∑ l : Fin b, blockSubmatrix A i l * blockSubmatrix X l j := by
  ext r c
  simp only [blockSubmatrix_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Block-row multiplication rule: `(A * Ω)_i = ∑ l, A_{i, l} * Ω_l`. -/
theorem rowBlock_mul_apply {b m p : ℕ} {α 𝕜 : Type*} [Semiring 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin p) 𝕜)
    (Ω : Matrix (Fin b × Fin p) α 𝕜) (i : Fin b) :
    rowBlock (A * Ω) i = ∑ l : Fin b, blockSubmatrix A i l * rowBlock Ω l := by
  ext r c
  simp only [rowBlock_apply, Matrix.mul_apply, Matrix.sum_apply, blockSubmatrix_apply,
    Fintype.sum_prod_type]

/-- Closed neighbor index set `𝒩_i = {i} ∪ {j | G.Adj i j}` of block `i` in a symmetric
block-neighbor graph `G : SimpleGraph (Fin b)`. -/
@[expose, nolint defsWithUnderscore]
def closedNeighbors {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj] (i : Fin b) :
    Finset (Fin b) :=
  insert i (G.neighborFinset i)

/-- Far-field admissible index set `ℱ_i = [b] \ 𝒩_i` of block `i`. -/
@[expose, nolint defsWithUnderscore]
def farField {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj] (i : Fin b) :
    Finset (Fin b) :=
  Finset.univ \ closedNeighbors G i

/-- Definitional formula for `closedNeighbors`. -/
theorem closedNeighbors_def {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj] (i : Fin b) :
    closedNeighbors G i = insert i (G.neighborFinset i) := by rfl

/-- Definitional formula for `farField`. -/
theorem farField_def {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj] (i : Fin b) :
    farField G i = Finset.univ \ closedNeighbors G i := by rfl

/-- Every block is a neighbor of itself (`i ∈ 𝒩_i`). -/
@[simp]
theorem mem_closedNeighbors_self {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i : Fin b) : i ∈ closedNeighbors G i :=
  Finset.mem_insert_self i _

/-- Membership characterization for `closedNeighbors G i`. -/
theorem mem_closedNeighbors_iff {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i j : Fin b) : j ∈ closedNeighbors G i ↔ j = i ∨ G.Adj i j := by
  rw [closedNeighbors_def, Finset.mem_insert, G.mem_neighborFinset]

/-- Symmetry of the closed neighborhood relation (`j ∈ 𝒩_i ↔ i ∈ 𝒩_j`). -/
theorem mem_closedNeighbors_symm {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i j : Fin b) : j ∈ closedNeighbors G i ↔ i ∈ closedNeighbors G j := by
  rw [mem_closedNeighbors_iff, mem_closedNeighbors_iff, eq_comm, G.adj_comm]

/-- Membership characterization for `farField G i`. -/
@[simp]
theorem mem_farField_iff {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i j : Fin b) : j ∈ farField G i ↔ j ∉ closedNeighbors G i := by
  simp only [farField_def, Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- Symmetry of far-field admissibility (`j ∈ ℱ_i ↔ i ∈ ℱ_j`). -/
theorem mem_farField_symm {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i j : Fin b) : j ∈ farField G i ↔ i ∈ farField G j := by
  simp only [mem_farField_iff, mem_closedNeighbors_symm]

/-- Near-field `𝒩_i` and far-field `ℱ_i` are disjoint. -/
theorem disjoint_closedNeighbors_farField {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i : Fin b) : Disjoint (closedNeighbors G i) (farField G i) :=
  disjoint_sdiff_self_right

/-- Near-field `𝒩_i` and far-field `ℱ_i` partition `[b]`. -/
theorem closedNeighbors_union_farField {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (i : Fin b) : closedNeighbors G i ∪ farField G i = Finset.univ := by
  rw [farField_def, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- Splitting a sum over all blocks `j : Fin b` into near-field `𝒩_i` and far-field `ℱ_i`. -/
theorem sum_univ_eq_closedNeighbors_add_farField {b : ℕ} {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj] (i : Fin b) (f : Fin b → M) :
    (∑ j : Fin b, f j) =
      (∑ j ∈ closedNeighbors G i, f j) + ∑ j ∈ farField G i, f j := by
  rw [← Finset.sum_union (disjoint_closedNeighbors_farField G i),
    closedNeighbors_union_farField]

/-- Standard 1D strong-admissibility neighbor graph on `b` ordered blocks, where distinct blocks
`i ≠ j` are neighbors iff `|i - j| ≤ 1` (`|𝒩_i| ≤ 3 = 3^1`). -/
@[expose, nolint defsWithUnderscore]
def oneDimNeighborGraph (b : ℕ) : SimpleGraph (Fin b) where
  Adj i j := i ≠ j ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[nolint defsWithUnderscore]
instance instDecidableRelOneDimNeighborGraphAdj (b : ℕ) :
    DecidableRel (oneDimNeighborGraph b).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1))

/-- Every block in the 1D strongly admissible neighbor graph has at most `3` (`= 3^1`) closed
neighbors. -/
theorem card_closedNeighbors_oneDimNeighborGraph_le (b : ℕ) (i : Fin b) :
    (closedNeighbors (oneDimNeighborGraph b) i).card ≤ 3 := by
  have hsub : closedNeighbors (oneDimNeighborGraph b) i ⊆
      ({⟨i.1 - 1, by omega⟩, i, ⟨min (i.1 + 1) (b - 1), by omega⟩} : Finset (Fin b)) := by
    intro j hj
    rw [mem_closedNeighbors_iff] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases hj with rfl | ⟨hne, hdist⟩
    · right; left; rfl
    · have hj_lt : j.1 < b := j.isLt
      have hi_lt : i.1 < b := i.isLt
      have hdiff : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by omega
      rcases hdiff with h1 | h2
      · left; omega
      · right; right; omega
  calc (closedNeighbors (oneDimNeighborGraph b) i).card
      ≤ ({⟨i.1 - 1, by omega⟩, i, ⟨min (i.1 + 1) (b - 1), by omega⟩} : Finset (Fin b)).card :=
        Finset.card_le_card hsub
    _ ≤ 3 := by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine le_trans (Nat.succ_le_succ (Finset.card_insert_le _ _)) ?_
        simp

/-- In the `b = 8` 1D strongly admissible BLR example, 0-indexed block `2` (1-indexed block `3`)
has closed neighbor set `{1, 2, 3}` (1-indexed `𝒩_3 = {2, 3, 4}`). -/
theorem closedNeighbors_oneDim_eight_two :
    closedNeighbors (oneDimNeighborGraph 8) 2 = {1, 2, 3} := by
  decide

/-- In the `b = 8` 1D strongly admissible BLR example, 0-indexed block `2` (1-indexed block `3`)
has far-field set `{0, 4, 5, 6, 7}` (1-indexed `ℱ_3 = {1, 5, 6, 7, 8}`). -/
theorem farField_oneDim_eight_two :
    farField (oneDimNeighborGraph 8) 2 = {0, 4, 5, 6, 7} := by
  decide

end BlockStructure

/-! ### 3. Block-Diagonal Basis Matrices and Uniform BLR Representation -/

section UniformBLRDefs

/-- Block-diagonal matrix `diag(U_1, ..., U_b)` of size `(b * m) × (b * k)` assembled from
`b` local basis matrices `U i : Matrix (Fin m) (Fin k) 𝕜`. -/
@[nolint defsWithUnderscore]
def blockDiagMat {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) :
    Matrix (Fin b × Fin m) (Fin b × Fin k) 𝕜 :=
  Matrix.of fun (i, r) (j, c) ↦ if i = j then U i r c else 0

/-- Definitional formula for `blockDiagMat`. -/
theorem blockDiagMat_def {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) :
    blockDiagMat U = Matrix.of fun (i, r) (j, c) ↦ if i = j then U i r c else 0 := by rfl

@[simp, grind =]
theorem blockDiagMat_apply_eq {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) (i : Fin b) (r : Fin m) (c : Fin k) :
    blockDiagMat U (i, r) (i, c) = U i r c := by
  simp [blockDiagMat_def]

@[simp, grind =]
theorem blockDiagMat_apply_ne {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) {i j : Fin b} (r : Fin m) (c : Fin k)
    (hij : i ≠ j) :
    blockDiagMat U (i, r) (j, c) = 0 := by
  simp [blockDiagMat_def, hij]

@[simp, grind =]
theorem blockSubmatrix_blockDiagMat_eq {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) (i : Fin b) :
    blockSubmatrix (blockDiagMat U) i i = U i := by
  ext r c
  simp

@[simp, grind =]
theorem blockSubmatrix_blockDiagMat_ne {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) {i j : Fin b} (hij : i ≠ j) :
    blockSubmatrix (blockDiagMat U) i j = 0 := by
  ext r c
  simp [hij]

/-- Conjugate transpose of `blockDiagMat U` is `blockDiagMat (fun i ↦ (U i)ᴴ)`. -/
@[simp, grind =]
theorem conjTranspose_blockDiagMat {b m k : ℕ} {𝕜 : Type*} [AddCommMonoid 𝕜] [StarAddMonoid 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) :
    (blockDiagMat U)ᴴ = blockDiagMat fun i ↦ (U i)ᴴ := by
  ext ⟨i, c⟩ ⟨j, r⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- Identification of `blockDiagMat U` with `Matrix.blockDiagonal' U` via `Equiv.sigmaEquivProd`.
-/
theorem blockDiagMat_eq_reindex_blockDiagonal' {b m k : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) :
    blockDiagMat U =
      (Matrix.blockDiagonal' U).reindex
        (Equiv.sigmaEquivProd (Fin b) (Fin m)) (Equiv.sigmaEquivProd (Fin b) (Fin k)) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  by_cases hij : i = j
  · subst hij
    simp [Matrix.blockDiagonal']
  · simp [hij, Matrix.blockDiagonal']

/-- A block-diagonal basis `blockDiagMat U` has orthonormal columns (`Uᴴ * U = 1`) if and only
if each block basis `U i` has orthonormal columns (`(U i)ᴴ * U i = 1`). -/
theorem conjTranspose_blockDiagMat_mul_self_eq_one_iff {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    [StarRing 𝕜] (U : Fin b → Matrix (Fin m) (Fin k) 𝕜) :
    (blockDiagMat U)ᴴ * blockDiagMat U = 1 ↔ ∀ i, (U i)ᴴ * U i = 1 := by
  constructor
  · intro h i
    have hblk := congrArg (fun M ↦ blockSubmatrix M i i) h
    rw [block_mul_apply, Fintype.sum_eq_single i] at hblk
    · rw [conjTranspose_blockDiagMat, blockSubmatrix_blockDiagMat_eq,
        blockSubmatrix_blockDiagMat_eq, blockSubmatrix_one_eq] at hblk
      exact hblk
    · intro l hl
      rw [blockSubmatrix_blockDiagMat_ne U hl, Matrix.mul_zero]
  · intro h
    apply blockSubmatrix_ext
    intro i j
    rw [block_mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_eq_single i]
      · rw [conjTranspose_blockDiagMat, blockSubmatrix_blockDiagMat_eq,
          blockSubmatrix_blockDiagMat_eq, h i, blockSubmatrix_one_eq]
      · intro l hl
        rw [blockSubmatrix_blockDiagMat_ne U hl, Matrix.mul_zero]
    · rw [Finset.sum_eq_zero, blockSubmatrix_one_ne hij]
      intro l _
      by_cases hli : l = i
      · subst hli
        rw [blockSubmatrix_blockDiagMat_ne U hij, Matrix.mul_zero]
      · rw [conjTranspose_blockDiagMat, blockSubmatrix_blockDiagMat_ne _ (Ne.symm hli),
          Matrix.zero_mul]

/-- Factors of a uniform Block Low-Rank (BLR) representation
`A = blockDiagMat U * Ã * (blockDiagMat V)ᴴ + B` on `b × b` blocks of size `m × m` with uniform
shared rank parameter `k`. -/
@[ext]
structure UniformBLRFactors (b m k : ℕ) (𝕜 : Type*) where
  /-- Shared left orthonormal block bases `U_1, ..., U_b`, each `m × k`. -/
  U : Fin b → Matrix (Fin m) (Fin k) 𝕜
  /-- Shared right orthonormal block bases `V_1, ..., V_b`, each `m × k`. -/
  V : Fin b → Matrix (Fin m) (Fin k) 𝕜
  /-- Compressed `(b * k) × (b * k)` coupling matrix `Ã = Uᴴ * A * V`. -/
  Atilde : Matrix (Fin b × Fin k) (Fin b × Fin k) 𝕜
  /-- Block-sparse near-field discrepancy matrix `B = A - U * Ã * Vᴴ`. -/
  B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜

attribute [nolint defsWithUnderscore]
  UniformBLRFactors.U UniformBLRFactors.V UniformBLRFactors.Atilde UniformBLRFactors.B

/-- Assembled `(b * m) × (b * m)` matrix `blockDiagMat U * Ã * (blockDiagMat V)ᴴ + B` of a
`UniformBLRFactors` decomposition, expressed directly via `Matrix.h2OneLevelMatrix`. -/
@[nolint defsWithUnderscore]
def UniformBLRFactors.toMatrix {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (F : UniformBLRFactors b m k 𝕜) :
    Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜 :=
  Matrix.h2OneLevelMatrix F.B (blockDiagMat F.U) F.Atilde (blockDiagMat F.V)ᴴ

/-- Definitional expansion of `UniformBLRFactors.toMatrix`. -/
theorem UniformBLRFactors.toMatrix_def {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (F : UniformBLRFactors b m k 𝕜) :
    F.toMatrix = blockDiagMat F.U * F.Atilde * (blockDiagMat F.V)ᴴ + F.B := by
  rw [UniformBLRFactors.toMatrix, Matrix.h2OneLevelMatrix_def, add_comm]

/-- Blockwise evaluation of `UniformBLRFactors.toMatrix`. -/
@[simp, grind =]
theorem UniformBLRFactors.blockSubmatrix_toMatrix {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    [StarRing 𝕜] (F : UniformBLRFactors b m k 𝕜) (i j : Fin b) :
    blockSubmatrix F.toMatrix i j =
      F.U i * blockSubmatrix F.Atilde i j * (F.V j)ᴴ + blockSubmatrix F.B i j := by
  rw [UniformBLRFactors.toMatrix_def, blockSubmatrix_add,
    block_mul_apply (blockDiagMat F.U * F.Atilde) (blockDiagMat F.V)ᴴ i j,
    Fintype.sum_eq_single j]
  · rw [block_mul_apply (blockDiagMat F.U) F.Atilde i j, Fintype.sum_eq_single i]
    · simp
    · intro l hl
      rw [blockSubmatrix_blockDiagMat_ne F.U hl.symm, Matrix.zero_mul]
  · intro l hl
    rw [blockSubmatrix_conjTranspose, blockSubmatrix_blockDiagMat_ne F.V hl.symm,
      Matrix.conjTranspose_zero, Matrix.mul_zero]

/-- Near-field discrepancy matrix `B` for `A` with respect to neighbor graph `G` and shared
bases `U, V`: equals `A_{i, j} - U_i * (U_iᴴ * A_{i, j} * V_j) * V_jᴴ` on near-field blocks
`i ∈ 𝒩_j`, and `0` on all far-field blocks `i ∉ 𝒩_j`. -/
@[nolint defsWithUnderscore]
def discrepancyMatrix {b m k : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜) :
    Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜 :=
  Matrix.of fun (i, r) (j, c) ↦
    if i ∈ closedNeighbors G j then
      (blockSubmatrix A i j -
        U i * ((U i)ᴴ * blockSubmatrix A i j * V j) * (V j)ᴴ) r c
    else 0

/-- Near-field block evaluation of `discrepancyMatrix` when `j ∈ closedNeighbors G i` (equivalently
`i ∈ closedNeighbors G j`). -/
@[simp, grind =]
theorem blockSubmatrix_discrepancyMatrix_of_mem {b m k : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    [StarRing 𝕜] (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜) {i j : Fin b} (hij : j ∈ closedNeighbors G i) :
    blockSubmatrix (discrepancyMatrix G A U V) i j =
      blockSubmatrix A i j - U i * ((U i)ᴴ * blockSubmatrix A i j * V j) * (V j)ᴴ := by
  ext r c
  have hji : i ∈ closedNeighbors G j := (mem_closedNeighbors_symm G i j).mp hij
  simp [discrepancyMatrix, hji]

/-- Far-field block vanishing of `discrepancyMatrix` when `j ∈ farField G i` (equivalently
`i ∉ closedNeighbors G j`). -/
@[simp, grind =]
theorem blockSubmatrix_discrepancyMatrix_of_not_mem {b m k : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    [StarRing 𝕜] (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜) {i j : Fin b} (hij : j ∉ closedNeighbors G i) :
    blockSubmatrix (discrepancyMatrix G A U V) i j = 0 := by
  ext r c
  have hji : i ∉ closedNeighbors G j := by
    rw [← mem_closedNeighbors_symm]
    exact hij
  simp [discrepancyMatrix, hji]

end UniformBLRDefs

end Papers.arxiv_2501_05528
