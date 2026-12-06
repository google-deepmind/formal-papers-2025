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

public import Papers.arxiv_2501_05528.BlockNullification
public import Papers.arxiv_2501_05528.PluckerAndAspectRatio
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Uniform BLR Reconstruction, Distance-2 Coloring, and Complexity Tradeoffs

Formalization of Section 6 (Algorithm 3, Type A reconstruction Algorithms A1--A3 in Table 1,
distance-2 graph coloring and sparse structured identity probing in Eq. (6.2)), the matvec
comparisons across Sections 3.2, 4.2, and 6.1, and the storage-sample tradeoff in Section 7 of
`arXiv:2501.05528v2` (*"Randomized Block Low-Rank Matrix Compression by Tagging"* by Katherine J.
Pearce, Anna Yesypenko, James Levitt, and Per-Gunnar Martinsson):

1. **Naive RandSVD Basis Construction and Type A Reconstruction (`naiveRandSVDMaskedTest`,
   `naiveRandSVD_rowSketch_eq`, `reconstructUniformBLR`, `reconstructUniformBLR_toMatrix_eq`,
   `naiveRandSVDBLRFactors`)**:
   - Near-field zeroing mask `naiveRandSVDMaskedTest G Ω i` setting block-rows
     `j ∈ closedNeighbors G i` to `0` while preserving far-field block-rows `j ∈ farField G i`,
     and exact far-field row-sketch identity
     `rowBlock (A * naiveRandSVDMaskedTest G Ω i) i = ∑ j ∈ farField G i, A_{i, j} * Ω_j`.
   - Unified Type A uniform BLR reconstruction `reconstructUniformBLR` forming
     `Ã = U^* (A V)` and assembling `UniformBLRFactors`, with exact reconstruction
     `reconstructUniformBLR_toMatrix_eq` and Algorithm A3 specialization `naiveRandSVDBLRFactors`.
2. **Distance-2 Conflict Graph Coloring and Sparse Identity Probing (`conflictGraph`,
   `sparseIdentityProbe`, `blockSubmatrix_mul_sparseIdentityProbe`,
   `extractDiscrepancyFromProbes`, `extractDiscrepancyFromProbes_eq`,
   `gridNeighborGraph`, `gridConflictColoring`, `figSparseIds_oneDim_eight`)**:
   - Distance-2 conflict graph `conflictGraph G` joining distinct blocks `j₁ ≠ j₂` whose closed
     neighborhoods intersect (`(closedNeighbors G j₁ ∩ closedNeighbors G j₂).Nonempty`).
   - Sparse structured identity probe `sparseIdentityProbe col q` of size `(b * m) × m` placing
     `1` on blocks of color `q`, exact isolation
     `rowBlock (M * sparseIdentityProbe col (col j)) i = blockSubmatrix M i j` for near-field
     supported matrices `M`, and zero-error recovery `extractDiscrepancyFromProbes_eq` of
     `discrepancyMatrix G A U V` and `A - U * Ã * Vᴴ` using `c` probes (`c * m` matvecs).
   - Explicit `3 ^ d`-coloring `gridConflictColoring` of `d`-dimensional Cartesian box grids
     `gridNeighborGraph N` (`Fintype.card (Fin d → Fin 3) = 3 ^ d`) and specialization
     `figSparseIds_oneDim_eight` on `oneDimNeighborGraph 8` whose color `0` selects `{0, 3, 6}`
     (1-indexed `{1, 4, 7}`).
3. **Matvec Comparisons and Storage-Sample Tradeoff (`naiveBasisMatvecs`,
   `blockNull_basisMatvecs_sub_tagging_int`, `taggingBasisMatvecs_lt_blockNull_iff`,
   `taggingBasisMatvecs_lt_naive_iff`, `sampleComplexity_am_gm`,
   `sampleComplexity_optimal_balance`)**:
   - Exact integer difference and strict matvec comparison equivalences comparing tagging against
     block nullification (`r < m`) and naive RandSVD (`3 ^ d + 1 < b`).
   - AM-GM lower bound `2 * √(3 ^ d * k * N) ≤ 3 ^ d * (N / b) + b * k` and optimal block-count
     balancing at `b = √(3 ^ d / k) * √N` yielding `M = N * k + 3 ^ d * k * N + √(3 ^ d * k) *
     N ^ (3 / 2 : ℝ)`.

## Main declarations

- `Papers.arxiv_2501_05528.naiveRandSVDMaskedTest`,
  `Papers.arxiv_2501_05528.rowBlock_naiveRandSVDMaskedTest_eq_zero`,
  `Papers.arxiv_2501_05528.rowBlock_naiveRandSVDMaskedTest_of_mem_farField`,
  `Papers.arxiv_2501_05528.naiveRandSVD_rowSketch_eq`,
  `Papers.arxiv_2501_05528.reconstructUniformBLR`,
  `Papers.arxiv_2501_05528.reconstructUniformBLR_toMatrix_eq`,
  `Papers.arxiv_2501_05528.naiveRandSVDBLRFactors`.
- `Papers.arxiv_2501_05528.conflictGraph`,
  `Papers.arxiv_2501_05528.sparseIdentityProbe`,
  `Papers.arxiv_2501_05528.blockSubmatrix_mul_sparseIdentityProbe`,
  `Papers.arxiv_2501_05528.extractDiscrepancyFromProbes`,
  `Papers.arxiv_2501_05528.extractDiscrepancyFromProbes_eq`,
  `Papers.arxiv_2501_05528.gridNeighborGraph`,
  `Papers.arxiv_2501_05528.gridConflictColoring`,
  `Papers.arxiv_2501_05528.figSparseIds_oneDim_eight`.
- `Papers.arxiv_2501_05528.naiveBasisMatvecs`,
  `Papers.arxiv_2501_05528.blockNull_basisMatvecs_sub_tagging_int`,
  `Papers.arxiv_2501_05528.taggingBasisMatvecs_lt_blockNull_iff`,
  `Papers.arxiv_2501_05528.taggingBasisMatvecs_lt_naive_iff`,
  `Papers.arxiv_2501_05528.sampleComplexity_am_gm`,
  `Papers.arxiv_2501_05528.sampleComplexity_optimal_balance`.

## Source correspondence

- `sec_full_reconstruction.tex`, Section 6:
  - Algorithm 3: `naiveRandSVDMaskedTest`,
    `rowBlock_naiveRandSVDMaskedTest_eq_zero`, `rowBlock_naiveRandSVDMaskedTest_of_mem_farField`,
    `naiveRandSVD_rowSketch_eq`, `naiveRandSVD_colSketch_eq`, `naiveRandSVD_colBasis_proj_mul`,
    `naiveRandSVD_rowBasis_proj_mul`, `naiveRandSVDBLRFactors`.
  - Section 6.1 and Table 1:
    `reconstructUniformBLR`, `reconstructUniformBLR_toMatrix_eq`, `conflictGraph`,
    `sparseIdentityProbe`, `blockSubmatrix_mul_sparseIdentityProbe`,
    `extractDiscrepancyFromProbes`, `extractDiscrepancyFromProbes_eq`.
  - `d`-dimensional distance-2 coloring and the sparse probing diagram in Eq. (6.2):
    `gridNeighborGraph`, `gridConflictColoring`, `card_gridConflictColoring_colors`,
    `colorable_conflictGraph_gridNeighborGraph`, `oneDimConflictColoring`,
    `figSparseIds_oneDim_eight`, `exists_typeAReconstruction_witness_oneDim_eight`.
- Sections 3.2, 4.2, 6.1, Table 1, and Section 7:
  - Matvec counts and comparisons: `naiveBasisMatvecs`, `naiveTotalMatvecs`,
    `typeAReconstructionMatvecs`, `blockNull_basisMatvecs_sub_tagging_int`,
    `taggingBasisMatvecs_lt_blockNull_iff`, `taggingBasisMatvecs_lt_naive_iff`.
  - Storage-sample tradeoff: `uniformBLRStorage`, `reconstructionMatvecBound`,
    `sampleComplexity_am_gm`, `sampleComplexity_optimal_balance`.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2501_05528

/-! ### 1. Naive RandSVD Basis Construction and Type A Reconstruction -/

section NaiveRandSVDAndTypeA

/-- Masked Gaussian test matrix `Ω^{(i)}` in Algorithm 3 (Naive RandSVD): zeros out all
near-field block-rows `j ∈ closedNeighbors G i` while keeping far-field block-rows unchanged. -/
@[nolint defsWithUnderscore]
def naiveRandSVDMaskedTest {b m r : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i : Fin b) :
    Matrix (Fin b × Fin m) (Fin r) 𝕜 :=
  Matrix.of fun (j, row) col ↦ if j ∈ closedNeighbors G i then 0 else rowBlock Ω j row col

/-- Definitional formula for `naiveRandSVDMaskedTest`. -/
theorem naiveRandSVDMaskedTest_def {b m r : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i : Fin b) :
    naiveRandSVDMaskedTest G Ω i =
      Matrix.of fun (j, row) col ↦
        if j ∈ closedNeighbors G i then 0 else rowBlock Ω j row col := by rfl

/-- Entrywise evaluation of `naiveRandSVDMaskedTest`. -/
@[simp, grind =]
theorem naiveRandSVDMaskedTest_apply {b m r : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i j : Fin b) (row : Fin m) (col : Fin r) :
    naiveRandSVDMaskedTest G Ω i (j, row) col =
      if j ∈ closedNeighbors G i then 0 else rowBlock Ω j row col := by rfl

/-- Near-field block-rows (`j ∈ closedNeighbors G i`) of `naiveRandSVDMaskedTest G Ω i` vanish.
-/
@[simp]
theorem rowBlock_naiveRandSVDMaskedTest_eq_zero {b m r : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i : Fin b)
    {j : Fin b} (hj : j ∈ closedNeighbors G i) :
    rowBlock (naiveRandSVDMaskedTest G Ω i) j = 0 := by
  ext row col
  simp [naiveRandSVDMaskedTest_apply, hj]

/-- Far-field block-rows (`j ∈ farField G i`) of `naiveRandSVDMaskedTest G Ω i` agree with
`rowBlock Ω j`. -/
theorem rowBlock_naiveRandSVDMaskedTest_of_mem_farField {b m r : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i : Fin b)
    {j : Fin b} (hj : j ∈ farField G i) :
    rowBlock (naiveRandSVDMaskedTest G Ω i) j = rowBlock Ω j := by
  have hnot : j ∉ closedNeighbors G i := (mem_farField_iff G i j).mp hj
  ext row col
  simp [naiveRandSVDMaskedTest_apply, hnot]

/-- **Naive RandSVD row-sketch filtering**: multiplying `A` on the right by
`naiveRandSVDMaskedTest G Ω i` eliminates all near-field blocks in block-row `i` and leaves only
the far-field sum `∑ j ∈ farField G i, blockSubmatrix A i j * rowBlock Ω j`. -/
theorem naiveRandSVD_rowSketch_eq {b m n r : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin r) 𝕜) (i : Fin b) :
    rowBlock (A * naiveRandSVDMaskedTest G Ω i) i =
      ∑ j ∈ farField G i, blockSubmatrix A i j * rowBlock Ω j := by
  rw [rowBlock_mul_apply, sum_univ_eq_closedNeighbors_add_farField G i]
  have hnear : (∑ j ∈ closedNeighbors G i,
      blockSubmatrix A i j * rowBlock (naiveRandSVDMaskedTest G Ω i) j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [rowBlock_naiveRandSVDMaskedTest_eq_zero G Ω i hj, Matrix.mul_zero]
  rw [hnear, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [rowBlock_naiveRandSVDMaskedTest_of_mem_farField G Ω i hj]

/-- **Dual Naive RandSVD column-sketch filtering**: multiplying `Aᴴ` on the right by
`naiveRandSVDMaskedTest G Ψ i` leaves only the far-field sum
`∑ j ∈ farField G i, (blockSubmatrix A j i)ᴴ * rowBlock Ψ j`. -/
theorem naiveRandSVD_colSketch_eq {b m n r : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i : Fin b) :
    rowBlock (Aᴴ * naiveRandSVDMaskedTest G Ψ i) i =
      ∑ j ∈ farField G i, (blockSubmatrix A j i)ᴴ * rowBlock Ψ j := by
  rw [naiveRandSVD_rowSketch_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockSubmatrix_conjTranspose]

/-- Range containment for the Naive RandSVD row sketch: the column space of
`rowBlock (A * naiveRandSVDMaskedTest G Ω i) i` is contained in the join of the column spaces of
the far-field blocks `blockSubmatrix A i j` (`j ∈ farField G i`). -/
theorem range_naiveRandSVD_rowSketch_le_iSup {b m n r : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin r) 𝕜) (i : Fin b) :
    LinearMap.range (rowBlock (A * naiveRandSVDMaskedTest G Ω i) i).mulVecLin ≤
      ⨆ j ∈ farField G i, LinearMap.range (blockSubmatrix A i j).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, naiveRandSVD_rowSketch_eq G A Ω i, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  exact ⟨rowBlock Ω j *ᵥ x, rfl⟩

private lemma eq_mul_conjTranspose_mul_of_range_le_rc {m n k : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜]
    {U : Matrix (Fin m) (Fin k) 𝕜} {M : Matrix (Fin m) (Fin n) 𝕜}
    (hU : Uᴴ * U = 1)
    (hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range U.mulVecLin) :
    U * Uᴴ * M = M := by
  ext r j
  have hmem : M *ᵥ Pi.single j (1 : 𝕜) ∈ LinearMap.range U.mulVecLin :=
    hrange ⟨Pi.single j 1, rfl⟩
  rcases hmem with ⟨x, hx⟩
  rw [Matrix.mulVecLin_apply] at hx
  have hmul : (U * Uᴴ * M) *ᵥ Pi.single j (1 : 𝕜) = M *ᵥ Pi.single j 1 := by
    calc (U * Uᴴ * M) *ᵥ Pi.single j (1 : 𝕜)
        = (U * Uᴴ) *ᵥ (M *ᵥ Pi.single j 1) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (U * Uᴴ) *ᵥ (U *ᵥ x) := by rw [← hx]
      _ = ((U * Uᴴ) * U) *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = (U * (Uᴴ * U)) *ᵥ x := by rw [Matrix.mul_assoc]
      _ = U *ᵥ x := by rw [hU, Matrix.mul_one]
      _ = M *ᵥ Pi.single j 1 := hx
  have hcol := congrFun hmul r
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hcol

/-- Left cluster basis orthonormality and far-field orthogonal projection identity for
Algorithm 3 (Naive RandSVD). -/
theorem naiveRandSVD_colBasis_proj_mul {b m n r k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin r) 𝕜) (i : Fin b)
    (hk : (rowBlock (A * naiveRandSVDMaskedTest G Ω i) i).rank ≤ k)
    (hkm : k ≤ m)
    (hspan : ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range (rowBlock (A * naiveRandSVDMaskedTest G Ω i) i).mulVecLin) :
    let U_i := colBasis (rowBlock (A * naiveRandSVDMaskedTest G Ω i) i) k hkm
    U_iᴴ * U_i = 1 ∧
      ∀ j ∈ farField G i, U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j := by
  intro U_i
  have hU : U_iᴴ * U_i = 1 := conjTranspose_colBasis_mul_self _ k hkm
  have hcol := range_mulVecLin_le_colBasis
    (rowBlock (A * naiveRandSVDMaskedTest G Ω i) i) k hk hkm
  exact ⟨hU, fun j hj ↦ eq_mul_conjTranspose_mul_of_range_le_rc hU ((hspan j hj).trans hcol)⟩

/-- Dual right cluster basis orthonormality and far-field orthogonal projection identity for
Algorithm 3 (Naive RandSVD). -/
theorem naiveRandSVD_rowBasis_proj_mul {b m n r k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin r) 𝕜) (i : Fin b)
    (hk : (rowBlock (Aᴴ * naiveRandSVDMaskedTest G Ψ i) i).rank ≤ k)
    (hkn : k ≤ n)
    (hspan : ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range (rowBlock (Aᴴ * naiveRandSVDMaskedTest G Ψ i) i).mulVecLin) :
    let V_i := colBasis (rowBlock (Aᴴ * naiveRandSVDMaskedTest G Ψ i) i) k hkn
    V_iᴴ * V_i = 1 ∧
      ∀ j ∈ farField G i, blockSubmatrix A j i * V_i * V_iᴴ = blockSubmatrix A j i := by
  intro V_i
  have hV : V_iᴴ * V_i = 1 := conjTranspose_colBasis_mul_self _ k hkn
  have hcol := range_mulVecLin_le_colBasis
    (rowBlock (Aᴴ * naiveRandSVDMaskedTest G Ψ i) i) k hk hkn
  refine ⟨hV, fun j hj ↦ ?_⟩
  have hproj := eq_mul_conjTranspose_mul_of_range_le_rc hV ((hspan j hj).trans hcol)
  have hconj := congrArg Matrix.conjTranspose hproj
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using hconj

/-- Type A uniform BLR reconstruction (Steps 2 and 3 of Table 1): given shared cluster bases
`U, V` and near-field discrepancy matrix `B`, forms `Ã = (blockDiagMat U)ᴴ * (A * blockDiagMat V)`
via `b * k` matvecs with `A` and packages `⟨U, V, Ã, B⟩` into `UniformBLRFactors`. -/
@[nolint defsWithUnderscore]
def reconstructUniformBLR {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) :
    UniformBLRFactors b m k 𝕜 :=
  ⟨U, V, (blockDiagMat U)ᴴ * (A * blockDiagMat V), B⟩

/-- Definitional formula for `reconstructUniformBLR`. -/
theorem reconstructUniformBLR_def {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) :
    reconstructUniformBLR A U V B =
      ⟨U, V, (blockDiagMat U)ᴴ * (A * blockDiagMat V), B⟩ := by rfl

@[simp, grind =]
theorem reconstructUniformBLR_U {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) :
    (reconstructUniformBLR A U V B).U = U := by rfl

@[simp, grind =]
theorem reconstructUniformBLR_V {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) :
    (reconstructUniformBLR A U V B).V = V := by rfl

@[simp, grind =]
theorem reconstructUniformBLR_Atilde {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) :
    (reconstructUniformBLR A U V B).Atilde = (blockDiagMat U)ᴴ * (A * blockDiagMat V) := by rfl

@[simp, grind =]
theorem reconstructUniformBLR_B {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (B : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) :
    (reconstructUniformBLR A U V B).B = B := by rfl

/-- **Exact Type A uniform BLR reconstruction**: whenever every far-field block `j ∈ farField G i`
satisfies `U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j` and
`blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j`,
`(reconstructUniformBLR A U V (discrepancyMatrix G A U V)).toMatrix = A`. -/
theorem reconstructUniformBLR_toMatrix_eq {b m k : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (hU : ∀ i, ∀ j ∈ farField G i,
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j)
    (hV : ∀ i, ∀ j ∈ farField G i,
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j) :
    (reconstructUniformBLR A U V (discrepancyMatrix G A U V)).toMatrix = A := by
  have hrec : reconstructUniformBLR A U V (discrepancyMatrix G A U V) =
      UniformBLRFactors.mk U V ((blockDiagMat U)ᴴ * A * blockDiagMat V)
        (discrepancyMatrix G A U V) := by
    simp [reconstructUniformBLR, Matrix.mul_assoc]
  rw [hrec]
  exact (uniformBLR_reconstruction_eq G A U V hU hV).1

/-- Algorithm A3 uniform BLR factorization: constructs `U_i` and `V_i` via Naive RandSVD
(Algorithm 3) from per-block test matrices `Ω i, Ψ i` and applies `reconstructUniformBLR`. -/
@[nolint defsWithUnderscore]
noncomputable def naiveRandSVDBLRFactors {b m r k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω Ψ : Fin b → Matrix (Fin b × Fin m) (Fin r) 𝕜) (hkm : k ≤ m) :
    UniformBLRFactors b m k 𝕜 :=
  let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (rowBlock (A * naiveRandSVDMaskedTest G (Ω i) i) i) k hkm
  let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (rowBlock (Aᴴ * naiveRandSVDMaskedTest G (Ψ i) i) i) k hkm
  reconstructUniformBLR A U V (discrepancyMatrix G A U V)

/-- Exact uniform BLR reconstruction for Algorithm A3 (`naiveRandSVDBLRFactors`). -/
theorem toMatrix_naiveRandSVDBLRFactors_eq {b m r k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω Ψ : Fin b → Matrix (Fin b × Fin m) (Fin r) 𝕜) (hkm : k ≤ m)
    (hrow_rank : ∀ i, (rowBlock (A * naiveRandSVDMaskedTest G (Ω i) i) i).rank ≤ k)
    (hrow_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range (rowBlock (A * naiveRandSVDMaskedTest G (Ω i) i) i).mulVecLin)
    (hcol_rank : ∀ i, (rowBlock (Aᴴ * naiveRandSVDMaskedTest G (Ψ i) i) i).rank ≤ k)
    (hcol_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range (rowBlock (Aᴴ * naiveRandSVDMaskedTest G (Ψ i) i) i).mulVecLin) :
    (naiveRandSVDBLRFactors G A Ω Ψ hkm).toMatrix = A := by
  let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (rowBlock (A * naiveRandSVDMaskedTest G (Ω i) i) i) k hkm
  let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (rowBlock (Aᴴ * naiveRandSVDMaskedTest G (Ψ i) i) i) k hkm
  have hU : ∀ i, ∀ j ∈ farField G i,
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j := fun i j hj ↦
    (naiveRandSVD_colBasis_proj_mul G A (Ω i) i (hrow_rank i) hkm (hrow_span i)).2 j hj
  have hV : ∀ i, ∀ j ∈ farField G i,
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j := by
    intro i j hj
    have hi : i ∈ farField G j := (mem_farField_symm G i j).mp hj
    exact (naiveRandSVD_rowBasis_proj_mul G A (Ψ j) j (hcol_rank j) hkm (hcol_span j)).2 i hi
  exact reconstructUniformBLR_toMatrix_eq G A U V hU hV

end NaiveRandSVDAndTypeA

/-! ### 2. Distance-2 Graph Coloring and Sparse Structured Identity Probing -/

section DistanceTwoColoringAndProbes

/-- Distance-2 conflict graph of a neighbor graph `G`: two distinct vertices `j₁ ≠ j₂` are
adjacent if and only if their closed neighborhoods in `G` intersect. -/
@[nolint defsWithUnderscore]
def conflictGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V where
  Adj j₁ j₂ :=
    j₁ ≠ j₂ ∧
      (insert j₁ (G.neighborFinset j₁) ∩ insert j₂ (G.neighborFinset j₂)).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[nolint defsWithUnderscore]
instance instDecidableRelConflictGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (conflictGraph G).Adj :=
  fun j₁ j₂ ↦ inferInstanceAs
    (Decidable
      (j₁ ≠ j₂ ∧
        (insert j₁ (G.neighborFinset j₁) ∩ insert j₂ (G.neighborFinset j₂)).Nonempty))

/-- Adjacency characterization of `conflictGraph G` on `Fin b` in terms of `closedNeighbors`. -/
theorem conflictGraph_adj_iff {b : ℕ} (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (j₁ j₂ : Fin b) :
    (conflictGraph G).Adj j₁ j₂ ↔
      j₁ ≠ j₂ ∧ (closedNeighbors G j₁ ∩ closedNeighbors G j₂).Nonempty :=
  Iff.rfl

/-- General vertex-level characterization of adjacency in `conflictGraph G`: two distinct vertices
`j₁ ≠ j₂` are adjacent iff there exists a common vertex `i` in both closed neighborhoods. -/
theorem conflictGraph_adj_iff_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j₁ j₂ : V) :
    (conflictGraph G).Adj j₁ j₂ ↔
      j₁ ≠ j₂ ∧ ∃ i : V, (i = j₁ ∨ G.Adj j₁ i) ∧ (i = j₂ ∨ G.Adj j₂ i) := by
  simp [conflictGraph, Finset.Nonempty, Finset.mem_inter, Finset.mem_insert,
    G.mem_neighborFinset]

/-- Sparse structured identity probing matrix `Ω_B^{(q)}` of size `(b * m) × m` for color `q`:
places the `m × m` identity matrix in every block-row `j` with `col j = q`, and `0` elsewhere.
-/
@[nolint defsWithUnderscore]
def sparseIdentityProbe {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    {G : SimpleGraph (Fin b)} [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c)) (q : Fin c) :
    Matrix (Fin b × Fin m) (Fin m) 𝕜 :=
  Matrix.of fun (j, r) colIdx ↦
    if col j = q then (1 : Matrix (Fin m) (Fin m) 𝕜) r colIdx else 0

/-- Definitional formula for `sparseIdentityProbe`. -/
theorem sparseIdentityProbe_def {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    {G : SimpleGraph (Fin b)} [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c)) (q : Fin c) :
    sparseIdentityProbe (m := m) (𝕜 := 𝕜) col q =
      Matrix.of fun (j, r) colIdx ↦
        if col j = q then (1 : Matrix (Fin m) (Fin m) 𝕜) r colIdx else 0 := by rfl

/-- Entrywise evaluation of `sparseIdentityProbe`. -/
@[simp, grind =]
theorem sparseIdentityProbe_apply {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    {G : SimpleGraph (Fin b)} [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c)) (q : Fin c)
    (j : Fin b) (r colIdx : Fin m) :
    sparseIdentityProbe (m := m) (𝕜 := 𝕜) col q (j, r) colIdx =
      if col j = q then (1 : Matrix (Fin m) (Fin m) 𝕜) r colIdx else 0 := by rfl

/-- When `col j = q`, the `j`-th block-row of `sparseIdentityProbe col q` is the `m × m` identity
matrix. -/
@[simp]
theorem rowBlock_sparseIdentityProbe_of_eq {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    {G : SimpleGraph (Fin b)} [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c)) {j : Fin b} {q : Fin c} (hq : col j = q) :
    rowBlock (sparseIdentityProbe (m := m) (𝕜 := 𝕜) col q) j = 1 := by
  ext r colIdx
  simp [sparseIdentityProbe_apply, hq]

/-- When `col j ≠ q`, the `j`-th block-row of `sparseIdentityProbe col q` vanishes. -/
@[simp]
theorem rowBlock_sparseIdentityProbe_of_ne {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    {G : SimpleGraph (Fin b)} [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c)) {j : Fin b} {q : Fin c} (hq : col j ≠ q) :
    rowBlock (sparseIdentityProbe (m := m) (𝕜 := 𝕜) col q) j = 0 := by
  ext r colIdx
  simp [sparseIdentityProbe_apply, hq]

/-- **Near-field block isolation via distance-2 coloring**: for any matrix `M` supported on
near-field blocks (`∀ i j, j ∉ closedNeighbors G i → blockSubmatrix M i j = 0`) and any
`j ∈ closedNeighbors G i`, multiplying `M` by `sparseIdentityProbe col (col j)` extracts
`blockSubmatrix M i j` without interference in block-row `i`. -/
theorem blockSubmatrix_mul_sparseIdentityProbe {b m c : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    {G : SimpleGraph (Fin b)} [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (M : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (hM : ∀ i j, j ∉ closedNeighbors G i → blockSubmatrix M i j = 0)
    {i j : Fin b} (hij : j ∈ closedNeighbors G i) :
    rowBlock (M * sparseIdentityProbe col (col j)) i = blockSubmatrix M i j := by
  rw [rowBlock_mul_apply, Fintype.sum_eq_single j]
  · rw [rowBlock_sparseIdentityProbe_of_eq col rfl, Matrix.mul_one]
  · intro l hlj
    by_cases hli : l ∈ closedNeighbors G i
    · have hadj : (conflictGraph G).Adj l j :=
        ⟨hlj, ⟨i, Finset.mem_inter.mpr
          ⟨(mem_closedNeighbors_symm G i l).mp hli, (mem_closedNeighbors_symm G i j).mp hij⟩⟩⟩
      rw [rowBlock_sparseIdentityProbe_of_ne col (col.valid hadj), Matrix.mul_zero]
    · rw [hM i l hli, Matrix.zero_mul]

/-- Reconstructs the block-sparse near-field discrepancy matrix `B` from the `c` sparse identity
probe responses `probes q = (A - U * Ã * Vᴴ) * sparseIdentityProbe col q` (`q : Fin c`): places
`rowBlock (probes (col j)) i` in each near-field block `j ∈ closedNeighbors G i` and `0` in all
far-field blocks. -/
@[nolint defsWithUnderscore]
def extractDiscrepancyFromProbes {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (probes : Fin c → Matrix (Fin b × Fin m) (Fin m) 𝕜) :
    Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜 :=
  Matrix.of fun (i, r) (j, s) ↦
    if j ∈ closedNeighbors G i then rowBlock (probes (col j)) i r s else 0

/-- Definitional formula for `extractDiscrepancyFromProbes`. -/
theorem extractDiscrepancyFromProbes_def {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (probes : Fin c → Matrix (Fin b × Fin m) (Fin m) 𝕜) :
    extractDiscrepancyFromProbes G col probes =
      Matrix.of fun (i, r) (j, s) ↦
        if j ∈ closedNeighbors G i then rowBlock (probes (col j)) i r s else 0 := by rfl

/-- Near-field subblock evaluation of `extractDiscrepancyFromProbes`. -/
@[simp, grind =]
theorem blockSubmatrix_extractDiscrepancyFromProbes_of_mem {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (probes : Fin c → Matrix (Fin b × Fin m) (Fin m) 𝕜)
    {i j : Fin b} (hij : j ∈ closedNeighbors G i) :
    blockSubmatrix (extractDiscrepancyFromProbes G col probes) i j =
      rowBlock (probes (col j)) i := by
  ext r s
  simp [extractDiscrepancyFromProbes_def, hij]

/-- Far-field subblock vanishing of `extractDiscrepancyFromProbes`. -/
@[simp, grind =]
theorem blockSubmatrix_extractDiscrepancyFromProbes_of_not_mem {b m c : ℕ} {𝕜 : Type*} [Zero 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (probes : Fin c → Matrix (Fin b × Fin m) (Fin m) 𝕜)
    {i j : Fin b} (hij : j ∉ closedNeighbors G i) :
    blockSubmatrix (extractDiscrepancyFromProbes G col probes) i j = 0 := by
  ext r s
  simp [extractDiscrepancyFromProbes_def, hij]

/-- Any near-field supported matrix `M` is recovered identically from its `c` sparse identity
probes `fun q ↦ M * sparseIdentityProbe col q`. -/
theorem extractDiscrepancyFromProbes_of_nearFieldSupported {b m c : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (M : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (hM : ∀ i j, j ∉ closedNeighbors G i → blockSubmatrix M i j = 0) :
    extractDiscrepancyFromProbes G col (fun q ↦ M * sparseIdentityProbe col q) = M := by
  apply blockSubmatrix_ext
  intro i j
  by_cases hij : j ∈ closedNeighbors G i
  · rw [blockSubmatrix_extractDiscrepancyFromProbes_of_mem G col _ hij,
      blockSubmatrix_mul_sparseIdentityProbe col M hM hij]
  · rw [blockSubmatrix_extractDiscrepancyFromProbes_of_not_mem G col _ hij, (hM i j hij).symm]

@[simp, grind =]
private theorem blockSubmatrix_sub_apply {b m n : ℕ} {𝕜 : Type*} [Sub 𝕜]
    (A B : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜) (i j : Fin b) :
    blockSubmatrix (A - B) i j = blockSubmatrix A i j - blockSubmatrix B i j := by
  ext r c
  simp [blockSubmatrix_apply]

/-- When `U` and `V` capture all far-field blocks of `A`, the full residual
`A - blockDiagMat U * ((blockDiagMat U)ᴴ * (A * blockDiagMat V)) * (blockDiagMat V)ᴴ` agrees
identically with `discrepancyMatrix G A U V`. -/
theorem residual_eq_discrepancyMatrix {b m k : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (hU : ∀ i, ∀ j ∈ farField G i,
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j)
    (hV : ∀ i, ∀ j ∈ farField G i,
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j) :
    let Atilde := (blockDiagMat U)ᴴ * (A * blockDiagMat V)
    A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ = discrepancyMatrix G A U V := by
  intro Atilde
  apply blockSubmatrix_ext
  intro i j
  have hprod : blockSubmatrix (blockDiagMat U * Atilde * (blockDiagMat V)ᴴ) i j =
      U i * ((U i)ᴴ * blockSubmatrix A i j * V j) * (V j)ᴴ := by
    have h1 : blockSubmatrix (blockDiagMat U * Atilde * (blockDiagMat V)ᴴ) i j =
        U i * blockSubmatrix Atilde i j * (V j)ᴴ := by
      rw [block_mul_apply (blockDiagMat U * Atilde) (blockDiagMat V)ᴴ i j,
        Fintype.sum_eq_single j]
      · rw [block_mul_apply (blockDiagMat U) Atilde i j, Fintype.sum_eq_single i]
        · simp
        · intro l hl
          rw [blockSubmatrix_blockDiagMat_ne U hl.symm, Matrix.zero_mul]
      · intro l hl
        rw [blockSubmatrix_conjTranspose, blockSubmatrix_blockDiagMat_ne V hl.symm,
          Matrix.conjTranspose_zero, Matrix.mul_zero]
    have hAt : Atilde = (blockDiagMat U)ᴴ * A * blockDiagMat V := by
      simp [Atilde, Matrix.mul_assoc]
    rw [h1, hAt, blockSubmatrix_compressed_coupling]
  rw [blockSubmatrix_sub_apply, hprod]
  by_cases hij : j ∈ closedNeighbors G i
  · rw [blockSubmatrix_discrepancyMatrix_of_mem G A U V hij]
  · have hfar : j ∈ farField G i := (mem_farField_iff G i j).mpr hij
    rw [blockSubmatrix_discrepancyMatrix_of_not_mem G A U V hij]
    calc blockSubmatrix A i j - U i * ((U i)ᴴ * blockSubmatrix A i j * V j) * (V j)ᴴ
        = blockSubmatrix A i j -
            (U i * (U i)ᴴ * blockSubmatrix A i j) * V j * (V j)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = blockSubmatrix A i j - blockSubmatrix A i j * V j * (V j)ᴴ := by rw [hU i j hfar]
      _ = blockSubmatrix A i j - blockSubmatrix A i j := by rw [hV i j hfar]
      _ = 0 := sub_self _

/-- **Zero-error recovery of the near-field discrepancy matrix via sparse identity probes**:
given any proper `c`-coloring `col` of `conflictGraph G` (`c * m` matvecs), probing
`A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ` recovers `discrepancyMatrix G A U V` (and
hence `A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ` when far-field blocks vanish) with
zero error. -/
theorem extractDiscrepancyFromProbes_eq {b m c k : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (hU : ∀ i, ∀ j ∈ farField G i,
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j)
    (hV : ∀ i, ∀ j ∈ farField G i,
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j) :
    let Atilde := (blockDiagMat U)ᴴ * (A * blockDiagMat V)
    let probes : Fin c → Matrix (Fin b × Fin m) (Fin m) 𝕜 :=
      fun q ↦ (A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ) *
        sparseIdentityProbe col q
    extractDiscrepancyFromProbes G col probes = discrepancyMatrix G A U V ∧
      extractDiscrepancyFromProbes G col probes =
        A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ := by
  intro Atilde probes
  have hres : A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ = discrepancyMatrix G A U V :=
    residual_eq_discrepancyMatrix G A U V hU hV
  have hprobes : probes = fun q ↦ discrepancyMatrix G A U V * sparseIdentityProbe col q :=
    funext fun q ↦ by simp only [probes, hres]
  have hextract : extractDiscrepancyFromProbes G col probes = discrepancyMatrix G A U V := by
    rw [hprobes]
    exact extractDiscrepancyFromProbes_of_nearFieldSupported G col
      (discrepancyMatrix G A U V) fun i j hij ↦
        blockSubmatrix_discrepancyMatrix_of_not_mem G A U V hij
  exact ⟨hextract, hextract.trans hres.symm⟩

/-- End-to-end Type A reconstruction using `c` sparse identity probes: assembling
`reconstructUniformBLR` with `extractDiscrepancyFromProbes G col probes` yields `A`. -/
theorem reconstructUniformBLR_fromProbes_toMatrix_eq {b m c k : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (col : (conflictGraph G).Coloring (Fin c))
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (hU : ∀ i, ∀ j ∈ farField G i,
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j)
    (hV : ∀ i, ∀ j ∈ farField G i,
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j) :
    let Atilde := (blockDiagMat U)ᴴ * (A * blockDiagMat V)
    let probes : Fin c → Matrix (Fin b × Fin m) (Fin m) 𝕜 :=
      fun q ↦ (A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ) *
        sparseIdentityProbe col q
    (reconstructUniformBLR A U V (extractDiscrepancyFromProbes G col probes)).toMatrix = A := by
  intro Atilde probes
  rw [(extractDiscrepancyFromProbes_eq G col A U V hU hV).1]
  exact reconstructUniformBLR_toMatrix_eq G A U V hU hV

/-- `d`-dimensional Cartesian box grid strong-admissibility neighbor graph on
`∀ r : Fin d, Fin (N r)`: distinct grid boxes `x ≠ y` are neighbors iff their Chebyshev
(`ℓ^∞`) coordinate distance is at most `1`. -/
@[nolint defsWithUnderscore]
def gridNeighborGraph {d : ℕ} (N : Fin d → ℕ) : SimpleGraph (∀ r : Fin d, Fin (N r)) where
  Adj x y := x ≠ y ∧ ∀ r : Fin d, Int.natAbs ((x r : ℤ) - (y r : ℤ)) ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun r ↦ by have := h.2 r; omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[nolint defsWithUnderscore]
instance instDecidableRelGridNeighborGraphAdj {d : ℕ} (N : Fin d → ℕ) :
    DecidableRel (gridNeighborGraph N).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ ∀ r : Fin d, Int.natAbs ((x r : ℤ) - (y r : ℤ)) ≤ 1))

/-- Explicit `(Fin d → Fin 3)`-coloring of `conflictGraph (gridNeighborGraph N)` assigning each
grid point `x` its coordinatewise residue `fun r ↦ ⟨(x r).1 % 3, _⟩`: any two distinct points
with intersecting closed neighborhoods lie within `ℓ^∞`-distance `2` and differ in at least one
coordinate, so their residues modulo `3` cannot all agree. -/
@[nolint defsWithUnderscore]
def gridConflictColoring {d : ℕ} (N : Fin d → ℕ) :
    (conflictGraph (gridNeighborGraph N)).Coloring (Fin d → Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun x r ↦ ⟨(x r).1 % 3, Nat.mod_lt _ (by decide)⟩)
    (by
      intro x y hadj hcol
      rw [conflictGraph_adj_iff_exists] at hadj
      rcases hadj with ⟨hne, ⟨z, hz1, hz2⟩⟩
      obtain ⟨r, hr⟩ : ∃ r : Fin d, x r ≠ y r := Function.ne_iff.mp hne
      have hxz : Int.natAbs ((x r : ℤ) - (z r : ℤ)) ≤ 1 := by
        rcases hz1 with rfl | h
        · simp
        · exact h.2 r
      have hyz : Int.natAbs ((y r : ℤ) - (z r : ℤ)) ≤ 1 := by
        rcases hz2 with rfl | h
        · simp
        · exact h.2 r
      have hmod : (x r).1 % 3 = (y r).1 % 3 := Fin.ext_iff.mp (congrFun hcol r)
      have hr' : (x r).1 ≠ (y r).1 := Fin.val_ne_of_ne hr
      omega)

/-- Entrywise evaluation of `gridConflictColoring`. -/
@[simp, grind =]
theorem gridConflictColoring_apply {d : ℕ} (N : Fin d → ℕ)
    (x : ∀ r : Fin d, Fin (N r)) (r : Fin d) :
    gridConflictColoring N x r = ⟨(x r).1 % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- The color set `Fin d → Fin 3` of `gridConflictColoring` has cardinality `3 ^ d`. -/
theorem card_gridConflictColoring_colors (d : ℕ) :
    Fintype.card (Fin d → Fin 3) = 3 ^ d := by
  simp

/-- Every `d`-dimensional Cartesian grid conflict graph `conflictGraph (gridNeighborGraph N)` is
`3 ^ d`-colorable. -/
theorem colorable_conflictGraph_gridNeighborGraph {d : ℕ} (N : Fin d → ℕ) :
    (conflictGraph (gridNeighborGraph N)).Colorable (3 ^ d) := by
  simpa only [card_gridConflictColoring_colors] using (gridConflictColoring N).colorable

/-- Explicit `3`-coloring of `conflictGraph (oneDimNeighborGraph b)` via modulo-`3` block index
residues `j ↦ j % 3`. -/
@[nolint defsWithUnderscore]
def oneDimConflictColoring (b : ℕ) :
    (conflictGraph (oneDimNeighborGraph b)).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun j : Fin b ↦ ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩)
    (by
      intro j₁ j₂ hadj hcol
      rw [conflictGraph_adj_iff_exists] at hadj
      rcases hadj with ⟨hne, ⟨i, hi1, hi2⟩⟩
      have h1 : Int.natAbs ((j₁ : ℤ) - (i : ℤ)) ≤ 1 := by
        rcases hi1 with rfl | h
        · simp
        · exact h.2
      have h2 : Int.natAbs ((j₂ : ℤ) - (i : ℤ)) ≤ 1 := by
        rcases hi2 with rfl | h
        · simp
        · exact h.2
      have hmod : j₁.1 % 3 = j₂.1 % 3 := Fin.ext_iff.mp hcol
      have hne' : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
      omega)

/-- Entrywise evaluation of `oneDimConflictColoring`. -/
@[simp, grind =]
theorem oneDimConflictColoring_apply (b : ℕ) (j : Fin b) :
    oneDimConflictColoring b j = ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Specialization to `d = 1`, `b = 8` (Figure `fig_sparse_ids`): the explicit 3-coloring
`fun j : Fin 8 ↦ (⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)` is a valid coloring of
`conflictGraph (oneDimNeighborGraph 8)` whose color `0` selects blocks `{0, 3, 6}` (1-indexed
blocks `{1, 4, 7}`). -/
theorem figSparseIds_oneDim_eight :
    (∀ {j₁ j₂ : Fin 8}, (conflictGraph (oneDimNeighborGraph 8)).Adj j₁ j₂ →
      (⟨j₁.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠
        ⟨j₂.1 % 3, Nat.mod_lt _ (by decide)⟩) ∧
    (Finset.univ.filter
      (fun j : Fin 8 ↦ (⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0) = {0, 3, 6}) ∧
    (∀ j : Fin 8,
      (⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 ↔
        j ∈ ({0, 3, 6} : Finset (Fin 8))) := by
  refine ⟨fun hadj ↦ (oneDimConflictColoring 8).valid hadj, by decide, by decide⟩

/-- Block-row profile of the color-`0` sparse identity probe `sparseIdentityProbe
(oneDimConflictColoring 8) 0` from Figure `fig_sparse_ids`: equals `1` on blocks `{0, 3, 6}`
and `0` on `{1, 2, 4, 5, 7}`. -/
theorem figSparseIds_oneDim_eight_probe {m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (j : Fin 8) :
    rowBlock (sparseIdentityProbe (𝕜 := 𝕜) (m := m) (oneDimConflictColoring 8) 0) j =
      if j ∈ ({0, 3, 6} : Finset (Fin 8)) then 1 else 0 := by
  by_cases hj : j ∈ ({0, 3, 6} : Finset (Fin 8))
  · have hcol : oneDimConflictColoring 8 j = 0 :=
      (figSparseIds_oneDim_eight.2.2 j).mpr hj
    rw [rowBlock_sparseIdentityProbe_of_eq (oneDimConflictColoring 8) hcol]
    simp only [hj, ↓reduceIte]
  · have hcol : oneDimConflictColoring 8 j ≠ 0 :=
      fun h ↦ hj ((figSparseIds_oneDim_eight.2.2 j).mp h)
    rw [rowBlock_sparseIdentityProbe_of_ne (oneDimConflictColoring 8) hcol]
    simp only [hj, ↓reduceIte]

end DistanceTwoColoringAndProbes

/-! ### 3. Matvec Comparisons and Storage-Sample Tradeoff -/

section ComplexityAndTradeoff

/-- Number of matrix-vector products `2 * b * r` with `A` and `A^*` required by Algorithm 3
(Naive RandSVD) to construct the left and right cluster bases across `b` blocks. -/
@[nolint defsWithUnderscore]
def naiveBasisMatvecs (b r : ℕ) : ℕ :=
  2 * b * r

/-- Definitional formula for `naiveBasisMatvecs`. -/
theorem naiveBasisMatvecs_def (b r : ℕ) :
    naiveBasisMatvecs b r = 2 * b * r := by rfl

/-- Additional matrix-vector products `k * b + 3 ^ d * m` required by Steps 2 and 3 of Type A
reconstruction (Table 1) to form `Ã = U^* (A V)` (`b * k` matvecs) and extract `B` via `3 ^ d`
sparse identity probes (`3 ^ d * m` matvecs). -/
@[nolint defsWithUnderscore]
def typeAReconstructionMatvecs (d m k b : ℕ) : ℕ :=
  k * b + 3 ^ d * m

/-- Definitional formula for `typeAReconstructionMatvecs`. -/
theorem typeAReconstructionMatvecs_def (d m k b : ℕ) :
    typeAReconstructionMatvecs d m k b = k * b + 3 ^ d * m := by rfl

/-- Total matrix-vector product count `2 * b * r + (3 ^ d * m + k * b)` for Algorithm A3
(Naive RandSVD followed by Type A reconstruction). -/
@[nolint defsWithUnderscore]
def naiveTotalMatvecs (d m r k b : ℕ) : ℕ :=
  2 * b * r + (3 ^ d * m + k * b)

/-- Definitional formula for `naiveTotalMatvecs`. -/
theorem naiveTotalMatvecs_def (d m r k b : ℕ) :
    naiveTotalMatvecs d m r k b = 2 * b * r + (3 ^ d * m + k * b) := by rfl

/-- Decomposition of Algorithm A1 total matvecs into Step 1 (block nullification) plus Type A
Steps 2--3. -/
theorem blockNullTotalMatvecs_eq_basis_add_typeA (d m r k b : ℕ) :
    blockNullTotalMatvecs d m r k b =
      blockNullBasisMatvecs (3 ^ d * m + r) + typeAReconstructionMatvecs d m k b := by
  simp only [blockNullTotalMatvecs_def, blockNullBasisMatvecs_def, typeAReconstructionMatvecs_def]
  ring

/-- Decomposition of Algorithm A2 total matvecs into Step 1 (tagging) plus Type A Steps 2--3. -/
theorem taggingTotalMatvecs_eq_basis_add_typeA (d m r k b : ℕ) :
    taggingTotalMatvecs d m r k b =
      taggingBasisMatvecs d r + typeAReconstructionMatvecs d m k b := by
  simp only [taggingTotalMatvecs_def, taggingBasisMatvecs_def, typeAReconstructionMatvecs_def]
  ring

/-- Decomposition of Algorithm A3 total matvecs into Step 1 (Naive RandSVD) plus Type A
Steps 2--3. -/
theorem naiveTotalMatvecs_eq_basis_add_typeA (d m r k b : ℕ) :
    naiveTotalMatvecs d m r k b =
      naiveBasisMatvecs b r + typeAReconstructionMatvecs d m k b := by
  simp only [naiveTotalMatvecs_def, naiveBasisMatvecs_def, typeAReconstructionMatvecs_def]
  ring

/-- Exact integer matvec savings of tagging over block nullification in basis construction:
`(blockNullBasisMatvecs (3 ^ d * m + r) : ℤ) - taggingBasisMatvecs d r =
2 * 3 ^ d * ((m : ℤ) - r)`. -/
theorem blockNull_basisMatvecs_sub_tagging_int (d m r : ℕ) :
    (blockNullBasisMatvecs (3 ^ d * m + r) : ℤ) - taggingBasisMatvecs d r =
      2 * 3 ^ d * ((m : ℤ) - r) := by
  simp only [blockNullBasisMatvecs_def, taggingBasisMatvecs_def]
  push_cast
  ring

/-- Strict basis-construction matvec comparison between tagging and block nullification:
tagging requires strictly fewer matvecs than block nullification if and only if `r < m`. -/
theorem taggingBasisMatvecs_lt_blockNull_iff (d m r : ℕ) :
    taggingBasisMatvecs d r < blockNullBasisMatvecs (3 ^ d * m + r) ↔ r < m := by
  have hpow : 0 < 2 * 3 ^ d := Nat.mul_pos (by decide) (pow_pos (by decide) d)
  have h1 : taggingBasisMatvecs d r = 2 * 3 ^ d * r + 2 * r := by
    simp only [taggingBasisMatvecs_def]
    ring
  have h2 : blockNullBasisMatvecs (3 ^ d * m + r) = 2 * 3 ^ d * m + 2 * r := by
    simp only [blockNullBasisMatvecs_def]
    ring
  rw [h1, h2, Nat.add_lt_add_iff_right, Nat.mul_lt_mul_left hpow]

/-- Strict total-matvec comparison between Algorithm A2 (tagging) and Algorithm A1 (block
nullification): Algorithm A2 requires strictly fewer total matvecs iff `r < m`. -/
theorem taggingTotalMatvecs_lt_blockNull_iff (d m r k b : ℕ) :
    taggingTotalMatvecs d m r k b < blockNullTotalMatvecs d m r k b ↔ r < m := by
  rw [taggingTotalMatvecs_eq_basis_add_typeA, blockNullTotalMatvecs_eq_basis_add_typeA,
    Nat.add_lt_add_iff_right, taggingBasisMatvecs_lt_blockNull_iff]

/-- Strict basis-construction matvec comparison between tagging and Naive RandSVD: for `0 < r`,
tagging requires strictly fewer matvecs than Naive RandSVD if and only if `3 ^ d + 1 < b`. -/
theorem taggingBasisMatvecs_lt_naive_iff (d b r : ℕ) (hr : 0 < r) :
    taggingBasisMatvecs d r < naiveBasisMatvecs b r ↔ 3 ^ d + 1 < b := by
  have h2r : 0 < 2 * r := Nat.mul_pos (by decide) hr
  have h1 : taggingBasisMatvecs d r = (3 ^ d + 1) * (2 * r) := by
    simp only [taggingBasisMatvecs_def]
    ring
  have h2 : naiveBasisMatvecs b r = b * (2 * r) := by
    simp only [naiveBasisMatvecs_def]
    ring
  rw [h1, h2, Nat.mul_lt_mul_right h2r]

/-- Strict total-matvec comparison between Algorithm A2 (tagging) and Algorithm A3 (Naive
RandSVD): for `0 < r`, Algorithm A2 requires strictly fewer total matvecs iff `3 ^ d + 1 < b`.
-/
theorem taggingTotalMatvecs_lt_naive_iff (d m r k b : ℕ) (hr : 0 < r) :
    taggingTotalMatvecs d m r k b < naiveTotalMatvecs d m r k b ↔ 3 ^ d + 1 < b := by
  rw [taggingTotalMatvecs_eq_basis_add_typeA, naiveTotalMatvecs_eq_basis_add_typeA,
    Nat.add_lt_add_iff_right, taggingBasisMatvecs_lt_naive_iff d b r hr]

/-- Asymptotic storage requirement `M(d, N, b, k) = N * k + b ^ 2 * k ^ 2 + 3 ^ d * (N ^ 2 / b)`
for a `d`-dimensional strongly admissible uniform BLR matrix of size `N` with `b` blocks of
rank `k`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformBLRStorage (d : ℕ) (N b k : ℝ) : ℝ :=
  N * k + b ^ 2 * k ^ 2 + 3 ^ d * (N ^ 2 / b)

/-- Definitional formula for `uniformBLRStorage`. -/
theorem uniformBLRStorage_def (d : ℕ) (N b k : ℝ) :
    uniformBLRStorage d N b k = N * k + b ^ 2 * k ^ 2 + 3 ^ d * (N ^ 2 / b) := by rfl

/-- Asymptotic Type A reconstruction sample/matvec count
`N_matvec(d, N, b, k) = 3 ^ d * (N / b) + b * k` when block size is `m = N / b`. -/
@[nolint defsWithUnderscore]
noncomputable def reconstructionMatvecBound (d : ℕ) (N b k : ℝ) : ℝ :=
  3 ^ d * (N / b) + b * k

/-- Definitional formula for `reconstructionMatvecBound`. -/
theorem reconstructionMatvecBound_def (d : ℕ) (N b k : ℝ) :
    reconstructionMatvecBound d N b k = 3 ^ d * (N / b) + b * k := by rfl

/-- **AM-GM lower bound on Type A reconstruction sample complexity**: for `N > 0`, `b > 0`, and
`k > 0`, `2 * Real.sqrt (3 ^ d * k * N) ≤ 3 ^ d * (N / b) + b * k`. -/
theorem sampleComplexity_am_gm (d : ℕ) (N b k : ℝ)
    (hN : 0 < N) (hb : 0 < b) (hk : 0 < k) :
    2 * Real.sqrt (3 ^ d * k * N) ≤ 3 ^ d * (N / b) + b * k := by
  have hx : 0 ≤ 3 ^ d * (N / b) :=
    mul_nonneg (pow_nonneg (by norm_num) d) (div_nonneg hN.le hb.le)
  have hy : 0 ≤ b * k := mul_nonneg hb.le hk.le
  have hprod : (3 ^ d * (N / b)) * (b * k) = 3 ^ d * k * N := by
    calc (3 ^ d * (N / b)) * (b * k)
        = 3 ^ d * k * ((N / b) * b) := by ring
      _ = 3 ^ d * k * N := by rw [div_mul_cancel₀ N hb.ne']
  have hamgm := two_mul_le_add_sq (Real.sqrt (3 ^ d * (N / b))) (Real.sqrt (b * k))
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_assoc, ← Real.sqrt_mul hx (b * k), hprod] at hamgm
  exact hamgm

/-- **Optimal block-count balancing for the storage-sample tradeoff**: for `N > 0` and `k > 0`,
choosing `b = Real.sqrt (3 ^ d / k) * Real.sqrt N` achieves equality in the AM-GM matvec bound
`3 ^ d * (N / b) + b * k = 2 * Real.sqrt (3 ^ d * k * N)` and yields exact storage
`N * k + b ^ 2 * k ^ 2 + 3 ^ d * (N ^ 2 / b) =
N * k + 3 ^ d * k * N + Real.sqrt (3 ^ d * k) * N ^ (3 / 2 : ℝ)`. -/
theorem sampleComplexity_optimal_balance (d : ℕ) (N k : ℝ)
    (hN : 0 < N) (hk : 0 < k) :
    let b := Real.sqrt (3 ^ d / k) * Real.sqrt N
    3 ^ d * (N / b) + b * k = 2 * Real.sqrt (3 ^ d * k * N) ∧
      N * k + b ^ 2 * k ^ 2 + 3 ^ d * (N ^ 2 / b) =
        N * k + 3 ^ d * k * N + Real.sqrt (3 ^ d * k) * N ^ (3 / 2 : ℝ) := by
  intro b
  have h3d : (0 : ℝ) < 3 ^ d := pow_pos (by norm_num) d
  have hb_pos : 0 < b := mul_pos (Real.sqrt_pos.mpr (div_pos h3d hk)) (Real.sqrt_pos.mpr hN)
  have hbk_sq : (b * k) * (b * k) = 3 ^ d * k * N := by
    calc (b * k) * (b * k)
        = (Real.sqrt (3 ^ d / k) * Real.sqrt (3 ^ d / k)) *
            (Real.sqrt N * Real.sqrt N) * (k * k) := by
            simp only [b]
            ring
      _ = (3 ^ d / k) * N * (k * k) := by
            rw [Real.mul_self_sqrt (div_pos h3d hk).le, Real.mul_self_sqrt hN.le]
      _ = 3 ^ d * k * N := by
            calc (3 ^ d / k) * N * (k * k)
                = 3 ^ d * ((k / k) * k) * N := by ring
              _ = 3 ^ d * k * N := by rw [div_self hk.ne', one_mul]
  have hbk_eq : b * k = Real.sqrt (3 ^ d * k * N) := by
    symm
    exact (Real.sqrt_eq_iff_mul_self_eq (mul_pos (mul_pos h3d hk) hN).le
      (mul_pos hb_pos hk).le).mpr hbk_sq.symm
  have hdiv_eq : 3 ^ d * (N / b) = b * k := by
    rw [mul_div_assoc', div_eq_iff hb_pos.ne']
    calc 3 ^ d * N
        = (3 ^ d / k) * k * N := by rw [div_mul_cancel₀ _ hk.ne']
      _ = (Real.sqrt (3 ^ d / k) * Real.sqrt (3 ^ d / k)) *
            (Real.sqrt N * Real.sqrt N) * k := by
            rw [Real.mul_self_sqrt (div_pos h3d hk).le, Real.mul_self_sqrt hN.le]
            ring
      _ = b * k * b := by
            simp only [b]
            ring
  have h1 : 3 ^ d * (N / b) + b * k = 2 * Real.sqrt (3 ^ d * k * N) := by
    rw [hdiv_eq, hbk_eq]
    ring
  have hbk_sq' : b ^ 2 * k ^ 2 = 3 ^ d * k * N := by
    calc b ^ 2 * k ^ 2
        = (b * k) * (b * k) := by ring
      _ = 3 ^ d * k * N := hbk_sq
  have hrpow : N ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hN, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_prod : Real.sqrt (3 ^ d * k) * Real.sqrt (3 ^ d / k) = 3 ^ d := by
    rw [← Real.sqrt_mul (mul_pos h3d hk).le (3 ^ d / k)]
    have hsq : (3 ^ d * k) * (3 ^ d / k) = (3 ^ d) ^ 2 := by
      calc (3 ^ d * k) * (3 ^ d / k)
          = (3 ^ d) ^ 2 * (k / k) := by ring
        _ = (3 ^ d) ^ 2 := by rw [div_self hk.ne', mul_one]
    rw [hsq, Real.sqrt_sq h3d.le]
  have hterm3 : 3 ^ d * (N ^ 2 / b) = Real.sqrt (3 ^ d * k) * N ^ (3 / 2 : ℝ) := by
    rw [mul_div_assoc', div_eq_iff hb_pos.ne']
    calc 3 ^ d * N ^ 2
        = (Real.sqrt (3 ^ d * k) * Real.sqrt (3 ^ d / k)) *
            (N * (Real.sqrt N * Real.sqrt N)) := by
            rw [hsqrt_prod, Real.mul_self_sqrt hN.le]
            ring
      _ = (Real.sqrt (3 ^ d * k) * (N * Real.sqrt N)) *
            (Real.sqrt (3 ^ d / k) * Real.sqrt N) := by ring
      _ = (Real.sqrt (3 ^ d * k) * N ^ (3 / 2 : ℝ)) * b := by
            rw [← hrpow]
  refine ⟨h1, ?_⟩
  rw [hbk_sq', hterm3]

end ComplexityAndTradeoff

/-! ### 4. End-to-End 1D `b = 8` Type A Probe Reconstruction Witness -/

section Witness

/-- Concrete 1D (`d = 1`, `b = 8`, `m = 2`, `k = 1`, `c = 3`) Type A reconstruction witness over
`ℝ` using `oneDimConflictColoring 8`:
- near-field blocks are `7 * I₂` (non-rank-1) and far-field blocks are nonzero rank-1 outer
  products `![1, 0] ⊗ ![0, 1]`;
- cluster bases `U_i = colBasis ...` and `V_j = colBasis ...` capture every far-field block;
- probing `A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ` with the `3` sparse identity probes
  `sparseIdentityProbe (oneDimConflictColoring 8) q` (`q : Fin 3`, `6` matvecs instead of `16`)
  recovers `discrepancyMatrix G A U V` with zero error and reconstructs `A` identically. -/
theorem exists_typeAReconstruction_witness_oneDim_eight :
    let G := oneDimNeighborGraph 8
    let col := oneDimConflictColoring 8
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let v₀ : Fin 2 → ℝ := ![0, 1]
    let A : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ :=
      Matrix.of fun (i, r) (j, c) ↦
        if j ∈ closedNeighbors G i then (if i = j ∧ r = c then 7 else 0)
        else u₀ r * v₀ c
    ∃ (U V : Fin 8 → Matrix (Fin 2) (Fin 1) ℝ),
      let Atilde := (blockDiagMat U)ᴴ * (A * blockDiagMat V)
      let probes : Fin 3 → Matrix (Fin 8 × Fin 2) (Fin 2) ℝ :=
        fun q ↦ (A - blockDiagMat U * Atilde * (blockDiagMat V)ᴴ) *
          sparseIdentityProbe col q
      extractDiscrepancyFromProbes G col probes = discrepancyMatrix G A U V ∧
        (reconstructUniformBLR A U V (extractDiscrepancyFromProbes G col probes)).toMatrix =
          A := by
  intro G col u₀ v₀ A
  let U : Fin 8 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun r _ ↦ u₀ r
  let V : Fin 8 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun r _ ↦ v₀ r
  have hU : ∀ i, ∀ j ∈ farField G i,
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j := by
    intro i j hj
    have hnot : j ∉ closedNeighbors G i := (mem_farField_iff G i j).mp hj
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [U, u₀, v₀, A, hnot, Matrix.mul_apply]
  have hV : ∀ i, ∀ j ∈ farField G i,
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j := by
    intro i j hj
    have hnot : j ∉ closedNeighbors G i := (mem_farField_iff G i j).mp hj
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [V, u₀, v₀, A, hnot, Matrix.mul_apply]
  refine ⟨U, V, (extractDiscrepancyFromProbes_eq G col A U V hU hV).1,
    reconstructUniformBLR_fromProbes_toMatrix_eq G col A U V hU hV⟩

end Witness

end Papers.arxiv_2501_05528
