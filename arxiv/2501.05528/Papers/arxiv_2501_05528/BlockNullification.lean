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

public import Papers.arxiv_2501_05528.UniformBLR

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block Nullification in Uniform BLR Matrix Compression

Formalization of the block nullification method for strongly admissible uniform Block Low-Rank
(BLR) matrix compression and its asymptotic complexity analysis from `arXiv:2501.05528v2`
(*"Randomized Block Low-Rank Matrix Compression by Tagging"* by Katherine J. Pearce, Anna
Yesypenko, James Levitt, and Per-Gunnar Martinsson):

1. **Neighbor Test Submatrix and Null-Space Projector (`neighborTestSubmatrix`,
   `rank_neighborTestSubmatrix_add_le`, `rank_neighborTestSubmatrix_add_le_of_card_le`,
   `blockNullProjector`, `rowBlock_mul_blockNullProjector_eq_zero`)**:
   - Extraction of the near-field test submatrix `Ω^{(i)} = Ω(𝒩_i, :)` restricting the rows
     of the random test matrix `Ω` to `closedNeighbors G i`.
   - Rank bounds `(neighborTestSubmatrix G Ω i).rank + r ≤ s` under
     `(closedNeighbors G i).card * m + r ≤ s` and under `d`-dimensional strong admissibility
     `(closedNeighbors G i).card ≤ 3 ^ d` with `r + 3 ^ d * m ≤ s`.
   - Orthonormal null-space projector `P^(i) = null(Ω^{(i)}, r)` of size `s × r` and exact
     near-field annihilation `rowBlock Ω j * P^(i) = 0` for every `j ∈ closedNeighbors G i`.
2. **Block Nullification Sketch Filtering and Uniform BLR Reconstruction
   (`blockNullification_rowSketch_eq`, `blockNullification_colSketch_eq`,
   `blockNullification_colBasis_proj_mul`, `blockNullification_colBasis_proj_mul_of_sketch_range`,
   `blockNullificationBLRFactors`, `toMatrix_blockNullificationBLRFactors_eq`)**:
   - Exact elimination of near-field blocks in the right-projected row sketch
     `rowBlock (A * Ω) i * P^(i) = ∑ j ∈ farField G i, A_{i, j} * (rowBlock Ω j * P^(i))`
     and dual column sketch `rowBlock (Aᴴ * Ψ) i * Q^(i)`.
   - Orthonormality and far-field orthogonal projection identities for the extracted cluster
     bases `U_i` and `V_i`, together with exact uniform BLR reconstruction via
     `blockNullificationBLRFactors`.
3. **Asymptotic Complexity Counts and 1D `b = 8` Witness (`blockNullRandomSamples`,
   `blockNullBasisMatvecs`, `blockNullTotalMatvecs`, `blockNullTotalMatvecs_eq`,
   `exists_blockNullification_witness_oneDim_eight`)**:
   - Exact sample and matrix-vector product counts for block nullification, algebraic identity
     `blockNullTotalMatvecs d m r k b = 3 ^ (d + 1) * m + 2 * r + k * b`, and an explicit 1D
     `b = 8` witness on block `i = 2` (1-indexed block `3`) verifying near-field annihilation
     and far-field preservation.

## Main declarations

- `Papers.arxiv_2501_05528.neighborTestSubmatrix`,
  `Papers.arxiv_2501_05528.rank_neighborTestSubmatrix_le`,
  `Papers.arxiv_2501_05528.rank_neighborTestSubmatrix_add_le`,
  `Papers.arxiv_2501_05528.rank_neighborTestSubmatrix_add_le_of_card_le`.
- `Papers.arxiv_2501_05528.blockNullProjector`,
  `Papers.arxiv_2501_05528.blockNullProjector_isUnitaryCols`,
  `Papers.arxiv_2501_05528.conjTranspose_blockNullProjector_mul_self`,
  `Papers.arxiv_2501_05528.rowBlock_mul_blockNullProjector_eq_zero`.
- `Papers.arxiv_2501_05528.blockNullification_rowSketch_eq`,
  `Papers.arxiv_2501_05528.blockNullification_colSketch_eq`,
  `Papers.arxiv_2501_05528.blockNullification_colBasis_proj_mul`,
  `Papers.arxiv_2501_05528.blockNullification_colBasis_proj_mul_of_sketch_range`,
  `Papers.arxiv_2501_05528.blockNullificationBLRFactors`,
  `Papers.arxiv_2501_05528.toMatrix_blockNullificationBLRFactors_eq`.
- `Papers.arxiv_2501_05528.blockNullRandomSamples`,
  `Papers.arxiv_2501_05528.blockNullBasisMatvecs`,
  `Papers.arxiv_2501_05528.blockNullTotalMatvecs`,
  `Papers.arxiv_2501_05528.blockNullTotalMatvecs_eq`,
  `Papers.arxiv_2501_05528.exists_blockNullification_witness_oneDim_eight`.

## Source correspondence

- `sec_blocknull.tex`, Section 3.1 and Algorithm 1:
  - Near-field test submatrix `Ω^{(i)}` and null-space projector `P^{(i)}`:
    `neighborTestSubmatrix`, `rank_neighborTestSubmatrix_le`,
    `rank_neighborTestSubmatrix_add_le`, `rank_neighborTestSubmatrix_add_le_of_card_le`,
    `blockNullProjector`, `blockNullProjector_isUnitaryCols`,
    `conjTranspose_blockNullProjector_mul_self`, `rowBlock_mul_blockNullProjector_eq_zero`.
  - Block nullification sketch filtering and Algorithm 1:
    `blockNullification_rowSketch_eq`, `blockNullification_colSketch_eq`,
    `blockNullification_colBasis_proj_mul`, `blockNullification_colBasis_proj_mul_of_sketch_range`,
    `blockNullificationBLRFactors`, `toMatrix_blockNullificationBLRFactors_eq`,
    `exists_blockNullification_witness_oneDim_eight`.
- `sec_blocknull.tex`, Section 3.2:
  - Sample and matrix-vector product counts: `blockNullRandomSamples`,
    `blockNullBasisMatvecs`, `blockNullTotalMatvecs`, `blockNullTotalMatvecs_eq`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2501_05528

/-! ### 1. Neighbor Test Submatrix and Null-Space Projector -/

section NeighborNullProjector

/-- Near-field test submatrix `Ω^{(i)} = Ω(𝒩_i, :)` of size `(|𝒩_i| * m) × s` restricting
the block-rows of the test matrix `Ω` to the closed neighbor set `closedNeighbors G i`. -/
@[nolint defsWithUnderscore]
def neighborTestSubmatrix {b m s : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) :
    Matrix (↥(closedNeighbors G i) × Fin m) (Fin s) 𝕜 :=
  Matrix.of fun (j, r) c ↦ rowBlock Ω j.1 r c

/-- Definitional formula for `neighborTestSubmatrix`. -/
theorem neighborTestSubmatrix_def {b m s : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) :
    neighborTestSubmatrix G Ω i = Matrix.of fun (j, r) c ↦ rowBlock Ω j.1 r c := by rfl

/-- Entrywise evaluation of `neighborTestSubmatrix`. -/
@[simp, grind =]
theorem neighborTestSubmatrix_apply {b m s : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b)
    (j : ↥(closedNeighbors G i)) (r : Fin m) (c : Fin s) :
    neighborTestSubmatrix G Ω i (j, r) c = rowBlock Ω j.1 r c := by rfl

/-- The rank of `neighborTestSubmatrix G Ω i` is at most `(closedNeighbors G i).card * m`. -/
theorem rank_neighborTestSubmatrix_le {b m s : ℕ} {𝕜 : Type*} [Field 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) :
    (neighborTestSubmatrix G Ω i).rank ≤ (closedNeighbors G i).card * m := by
  refine (neighborTestSubmatrix G Ω i).rank_le_card_height.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

/-- Null-space dimension bound: whenever `(closedNeighbors G i).card * m + r ≤ s`, the
neighbor test submatrix satisfies `(neighborTestSubmatrix G Ω i).rank + r ≤ s`. -/
theorem rank_neighborTestSubmatrix_add_le {b m s r : ℕ} {𝕜 : Type*} [Field 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b)
    (hs : (closedNeighbors G i).card * m + r ≤ s) :
    (neighborTestSubmatrix G Ω i).rank + r ≤ s :=
  le_trans (Nat.add_le_add_right (rank_neighborTestSubmatrix_le G Ω i) r) hs

/-- Null-space dimension bound under `d`-dimensional strong admissibility: whenever
`(closedNeighbors G i).card ≤ 3 ^ d` and `r + 3 ^ d * m ≤ s`, we have
`(neighborTestSubmatrix G Ω i).rank + r ≤ s`. -/
theorem rank_neighborTestSubmatrix_add_le_of_card_le {b d m s r : ℕ} {𝕜 : Type*} [Field 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b)
    (hcard : (closedNeighbors G i).card ≤ 3 ^ d)
    (hs : r + 3 ^ d * m ≤ s) :
    (neighborTestSubmatrix G Ω i).rank + r ≤ s := by
  have h2 : (closedNeighbors G i).card * m ≤ 3 ^ d * m := Nat.mul_le_mul_right m hcard
  exact rank_neighborTestSubmatrix_add_le G Ω i (by omega)

/-- Null-space dimension bound for the 1D strongly admissible neighbor graph (`d = 1`):
whenever `r + 3 * m ≤ s`, `(neighborTestSubmatrix ...).rank + r ≤ s`. -/
theorem rank_neighborTestSubmatrix_add_le_oneDim {b m s r : ℕ} {𝕜 : Type*} [Field 𝕜]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b)
    (hs : r + 3 * m ≤ s) :
    (neighborTestSubmatrix (oneDimNeighborGraph b) Ω i).rank + r ≤ s :=
  rank_neighborTestSubmatrix_add_le_of_card_le (d := 1) (oneDimNeighborGraph b) Ω i
    (by simpa using card_closedNeighbors_oneDimNeighborGraph_le b i) (by simpa using hs)

/-- Orthonormal null-space projector `P^(i) = null(Ω^{(i)}, r)` of size `s × r` for the
near-field test submatrix `neighborTestSubmatrix G Ω i` when `r ≤ s`. -/
@[nolint defsWithUnderscore]
noncomputable def blockNullProjector {b m s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) (hr : r ≤ s) :
    Matrix (Fin s) (Fin r) 𝕜 :=
  nullBasis
    ((neighborTestSubmatrix G Ω i).submatrix (Fintype.equivFin _).symm id) r hr

/-- Definitional formula for `blockNullProjector`. -/
theorem blockNullProjector_def {b m s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) (hr : r ≤ s) :
    blockNullProjector G Ω i hr =
      nullBasis
        ((neighborTestSubmatrix G Ω i).submatrix (Fintype.equivFin _).symm id) r hr := by rfl

/-- The columns of `blockNullProjector G Ω i hr` are orthonormal (`(P^(i))ᴴ * P^(i) = 1`). -/
theorem blockNullProjector_isUnitaryCols {b m s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) (hr : r ≤ s) :
    (blockNullProjector G Ω i hr).IsUnitaryCols :=
  nullBasis_isUnitaryCols _ r hr

/-- Orthonormality of `blockNullProjector` in matrix-product form:
`(blockNullProjector G Ω i hr)ᴴ * blockNullProjector G Ω i hr = 1`. -/
@[simp]
theorem conjTranspose_blockNullProjector_mul_self {b m s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b) (hr : r ≤ s) :
    (blockNullProjector G Ω i hr)ᴴ * blockNullProjector G Ω i hr = 1 :=
  Matrix.isUnitaryCols_iff.mp (blockNullProjector_isUnitaryCols G Ω i hr)

/-- Annihilation of `neighborTestSubmatrix G Ω i` by `blockNullProjector`: whenever
`(neighborTestSubmatrix G Ω i).rank + r ≤ s`,
`neighborTestSubmatrix G Ω i * blockNullProjector G Ω i _ = 0`. -/
theorem neighborTestSubmatrix_mul_blockNullProjector_eq_zero {b m s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b)
    (hr : (neighborTestSubmatrix G Ω i).rank + r ≤ s) :
    neighborTestSubmatrix G Ω i * blockNullProjector G Ω i (r := r) (by omega) = 0 := by
  let B := (neighborTestSubmatrix G Ω i).submatrix (Fintype.equivFin _).symm id
  have hrank_eq : B.rank = (neighborTestSubmatrix G Ω i).rank := by
    refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
    have hback : neighborTestSubmatrix G Ω i = B.submatrix (Fintype.equivFin _) id := by
      ext ⟨j, q⟩ c
      simp [B]
    rw [hback]
    exact Matrix.rank_submatrix_le _ _ _
  have hrank : B.rank + r ≤ s := by
    rw [hrank_eq]
    exact hr
  have hmul : B * blockNullProjector G Ω i (r := r) (by omega) = 0 :=
    mul_nullBasis_eq_zero B r hrank
  ext ⟨j, q⟩ t
  have hentry := congrFun (congrFun hmul (Fintype.equivFin _ (j, q))) t
  simpa only [Matrix.mul_apply, B, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, Matrix.zero_apply] using hentry

/-- Exact near-field zeroing of `Ω * P^(i)`: for every `j ∈ closedNeighbors G i`,
`rowBlock Ω j * blockNullProjector G Ω i _ = 0`. -/
theorem rowBlock_mul_blockNullProjector_eq_zero {b m s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜) (i : Fin b)
    (hr : (neighborTestSubmatrix G Ω i).rank + r ≤ s)
    {j : Fin b} (hj : j ∈ closedNeighbors G i) :
    rowBlock Ω j * blockNullProjector G Ω i (r := r) (by omega) = 0 := by
  have hmul := neighborTestSubmatrix_mul_blockNullProjector_eq_zero G Ω i hr
  ext q t
  have hentry := congrFun (congrFun hmul (⟨j, hj⟩, q)) t
  simpa only [Matrix.mul_apply, neighborTestSubmatrix_apply, Matrix.zero_apply] using hentry

end NeighborNullProjector

/-! ### 2. Block Nullification Sketch Filtering and Uniform BLR Reconstruction -/

section SketchFilteringAndBLR

/-- **Block nullification row-sketch filtering**: right-multiplying the `i`-th block-row of
`Y = A * Ω` by `P^(i) = blockNullProjector G Ω i _` eliminates all near-field blocks
`j ∈ closedNeighbors G i` and leaves only the far-field sum over `j ∈ farField G i`. -/
theorem blockNullification_rowSketch_eq {b m n s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin s) 𝕜) (i : Fin b)
    (hr : (neighborTestSubmatrix G Ω i).rank + r ≤ s) :
    rowBlock (A * Ω) i * blockNullProjector G Ω i (r := r) (by omega) =
      ∑ j ∈ farField G i,
        blockSubmatrix A i j * (rowBlock Ω j * blockNullProjector G Ω i (r := r) (by omega)) := by
  let P := blockNullProjector G Ω i (r := r) (by omega)
  have hsplit : rowBlock (A * Ω) i * P =
      (∑ j ∈ closedNeighbors G i, blockSubmatrix A i j * (rowBlock Ω j * P)) +
        ∑ j ∈ farField G i, blockSubmatrix A i j * (rowBlock Ω j * P) := by
    rw [rowBlock_mul_apply, Matrix.sum_mul, sum_univ_eq_closedNeighbors_add_farField G i]
    simp_rw [Matrix.mul_assoc]
  have hzero : (∑ j ∈ closedNeighbors G i, blockSubmatrix A i j * (rowBlock Ω j * P)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [rowBlock_mul_blockNullProjector_eq_zero G Ω i hr hj, Matrix.mul_zero]
  rw [hsplit, hzero, zero_add]

/-- **Dual block nullification column-sketch filtering**: right-multiplying the `i`-th block-row
of `Z = Aᴴ * Ψ` by `Q^(i) = blockNullProjector G Ψ i _` eliminates all near-field blocks
`j ∈ closedNeighbors G i` and leaves only the far-field sum over `j ∈ farField G i`. -/
theorem blockNullification_colSketch_eq {b m n s' r' : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜) (i : Fin b)
    (hr' : (neighborTestSubmatrix G Ψ i).rank + r' ≤ s') :
    rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i (r := r') (by omega) =
      ∑ j ∈ farField G i,
        (blockSubmatrix A j i)ᴴ *
          (rowBlock Ψ j * blockNullProjector G Ψ i (r := r') (by omega)) := by
  rw [blockNullification_rowSketch_eq G Aᴴ Ψ i hr']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockSubmatrix_conjTranspose]

/-- Range containment for the filtered row sketch: when
`(neighborTestSubmatrix G Ω i).rank + r ≤ s`, the column space of `rowBlock (A * Ω) i * P^(i)`
is contained in the join of the column spaces of the far-field blocks `blockSubmatrix A i j`
(`j ∈ farField G i`). -/
theorem range_blockNullification_rowSketch_le_iSup {b m n s r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin s) 𝕜) (i : Fin b)
    (hr : (neighborTestSubmatrix G Ω i).rank + r ≤ s) :
    LinearMap.range
        (rowBlock (A * Ω) i * blockNullProjector G Ω i (r := r) (by omega)).mulVecLin ≤
      ⨆ j ∈ farField G i, LinearMap.range (blockSubmatrix A i j).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, blockNullification_rowSketch_eq G A Ω i hr, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  exact ⟨(rowBlock Ω j * blockNullProjector G Ω i (r := r) (by omega)) *ᵥ x, rfl⟩

private lemma eq_mul_conjTranspose_mul_of_range_le {m n k : ℕ} {𝕜 : Type*}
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

/-- Left cluster basis orthonormality and far-field projection identity: if
`U_i = colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm` spans
`blockSubmatrix A i j` for every `j ∈ farField G i`, then `U_iᴴ * U_i = 1` and
`U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j` for all `j ∈ farField G i`. -/
theorem blockNullification_colBasis_proj_mul {b m n s r k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin s) 𝕜) (i : Fin b)
    (hr : r ≤ s) (hkm : k ≤ m)
    (hspan : ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range
          (colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm).mulVecLin) :
    let U_i := colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm
    U_iᴴ * U_i = 1 ∧
      ∀ j ∈ farField G i, U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j := by
  intro U_i
  have hU : U_iᴴ * U_i = 1 := conjTranspose_colBasis_mul_self _ k hkm
  refine ⟨hU, fun j hj ↦ eq_mul_conjTranspose_mul_of_range_le hU (hspan j hj)⟩

/-- Sketch-range version of `blockNullification_colBasis_proj_mul`: whenever the filtered row
sketch `S_i = rowBlock (A * Ω) i * blockNullProjector G Ω i hr` has rank at most `k` and its
column space contains the column space of `blockSubmatrix A i j` for every `j ∈ farField G i`,
`U_i = colBasis S_i k hkm` satisfies `U_iᴴ * U_i = 1` and
`U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j` for all `j ∈ farField G i`. -/
theorem blockNullification_colBasis_proj_mul_of_sketch_range {b m n s r k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ω : Matrix (Fin b × Fin n) (Fin s) 𝕜) (i : Fin b)
    (hr : r ≤ s)
    (hk : (rowBlock (A * Ω) i * blockNullProjector G Ω i hr).rank ≤ k)
    (hkm : k ≤ m)
    (hspan : ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range (rowBlock (A * Ω) i * blockNullProjector G Ω i hr).mulVecLin) :
    let U_i := colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm
    U_iᴴ * U_i = 1 ∧
      ∀ j ∈ farField G i, U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j := by
  have hcol := range_mulVecLin_le_colBasis
    (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hk hkm
  exact blockNullification_colBasis_proj_mul G A Ω i hr hkm fun j hj ↦ (hspan j hj).trans hcol

/-- Dual right cluster basis orthonormality and far-field projection identity: if
`V_i = colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkn` spans
`(blockSubmatrix A j i)ᴴ` for every `j ∈ farField G i`, then `V_iᴴ * V_i = 1` and
`blockSubmatrix A j i * V_i * V_iᴴ = blockSubmatrix A j i`. -/
theorem blockNullification_rowBasis_proj_mul {b m n s' r' k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜) (i : Fin b)
    (hr' : r' ≤ s') (hkn : k ≤ n)
    (hspan : ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range
          (colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkn).mulVecLin) :
    let V_i := colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkn
    V_iᴴ * V_i = 1 ∧
      ∀ j ∈ farField G i, blockSubmatrix A j i * V_i * V_iᴴ = blockSubmatrix A j i := by
  intro V_i
  have hV : V_iᴴ * V_i = 1 := conjTranspose_colBasis_mul_self _ k hkn
  refine ⟨hV, fun j hj ↦ ?_⟩
  have hproj := eq_mul_conjTranspose_mul_of_range_le hV (hspan j hj)
  have hconj := congrArg Matrix.conjTranspose hproj
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using hconj

/-- Sketch-range version of `blockNullification_rowBasis_proj_mul`: whenever the filtered column
sketch `T_i = rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr'` has rank at most `k` and its
column space contains the column space of `(blockSubmatrix A j i)ᴴ` for every `j ∈ farField G i`,
`V_i = colBasis T_i k hkn` satisfies `V_iᴴ * V_i = 1` and
`blockSubmatrix A j i * V_i * V_iᴴ = blockSubmatrix A j i` for all `j ∈ farField G i`. -/
theorem blockNullification_rowBasis_proj_mul_of_sketch_range {b m n s' r' k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜) (i : Fin b)
    (hr' : r' ≤ s')
    (hk : (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr').rank ≤ k)
    (hkn : k ≤ n)
    (hspan : ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr').mulVecLin) :
    let V_i := colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkn
    V_iᴴ * V_i = 1 ∧
      ∀ j ∈ farField G i, blockSubmatrix A j i * V_i * V_iᴴ = blockSubmatrix A j i := by
  have hcol := range_mulVecLin_le_colBasis
    (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hk hkn
  exact blockNullification_rowBasis_proj_mul G A Ψ i hr' hkn fun j hj ↦ (hspan j hj).trans hcol

/-- Uniform BLR factorization produced by the block nullification basis-construction algorithm:
for each block `i`, `U_i = colBasis (rowBlock (A * Ω) i * P^(i)) k hkm` and
`V_i = colBasis (rowBlock (Aᴴ * Ψ) i * Q^(i)) k hkm`, coupled via
`Atilde = (blockDiagMat U)ᴴ * A * blockDiagMat V` and `B = discrepancyMatrix G A U V`. -/
@[nolint defsWithUnderscore]
noncomputable def blockNullificationBLRFactors {b m s r s' r' k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜)
    (hr : r ≤ s) (hr' : r' ≤ s') (hkm : k ≤ m) :
    UniformBLRFactors b m k 𝕜 :=
  let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm
  let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkm
  UniformBLRFactors.mk U V ((blockDiagMat U)ᴴ * A * blockDiagMat V) (discrepancyMatrix G A U V)

/-- Definitional formula for `blockNullificationBLRFactors`. -/
theorem blockNullificationBLRFactors_def {b m s r s' r' k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜)
    (hr : r ≤ s) (hr' : r' ≤ s') (hkm : k ≤ m) :
    blockNullificationBLRFactors G A Ω Ψ hr hr' hkm =
      let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
        colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm
      let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
        colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkm
      UniformBLRFactors.mk U V
        ((blockDiagMat U)ᴴ * A * blockDiagMat V) (discrepancyMatrix G A U V) := by rfl

@[simp, grind =]
theorem blockNullificationBLRFactors_U {b m s r s' r' k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜)
    (hr : r ≤ s) (hr' : r' ≤ s') (hkm : k ≤ m) (i : Fin b) :
    (blockNullificationBLRFactors G A Ω Ψ hr hr' hkm).U i =
      colBasis (rowBlock (A * Ω) i * blockNullProjector G Ω i hr) k hkm := by rfl

@[simp, grind =]
theorem blockNullificationBLRFactors_V {b m s r s' r' k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜)
    (hr : r ≤ s) (hr' : r' ≤ s') (hkm : k ≤ m) (i : Fin b) :
    (blockNullificationBLRFactors G A Ω Ψ hr hr' hkm).V i =
      colBasis (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr') k hkm := by rfl

/-- Full specification of `blockNullificationBLRFactors`: whenever the filtered row and column
sketches have rank at most `k` and span the corresponding far-field blocks, `F.toMatrix = A`,
every `F.U i` and `F.V j` has unitary columns, `(blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1`, and
`F.B` vanishes identically on all far-field blocks. -/
theorem blockNullificationBLRFactors_spec {b m s r s' r' k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜)
    (hr : r ≤ s) (hr' : r' ≤ s') (hkm : k ≤ m)
    (hrow_rank : ∀ i, (rowBlock (A * Ω) i * blockNullProjector G Ω i hr).rank ≤ k)
    (hrow_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range (rowBlock (A * Ω) i * blockNullProjector G Ω i hr).mulVecLin)
    (hcol_rank : ∀ i, (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr').rank ≤ k)
    (hcol_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr').mulVecLin) :
    let F := blockNullificationBLRFactors G A Ω Ψ hr hr' hkm
    F.toMatrix = A ∧
      (∀ i, (F.U i).IsUnitaryCols) ∧
      (∀ j, (F.V j).IsUnitaryCols) ∧
      (blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1 ∧
      (∀ i j, j ∈ farField G i → blockSubmatrix F.B i j = 0) := by
  intro F
  have hUcols : ∀ i, (F.U i).IsUnitaryCols := fun i ↦ colBasis_isUnitaryCols _ k hkm
  have hVcols : ∀ j, (F.V j).IsUnitaryCols := fun j ↦ colBasis_isUnitaryCols _ k hkm
  have hUproj : ∀ i j, j ∈ farField G i →
      F.U i * (F.U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j := fun i j hj ↦
    (blockNullification_colBasis_proj_mul_of_sketch_range
      G A Ω i hr (hrow_rank i) hkm (hrow_span i)).2 j hj
  have hVproj : ∀ i j, j ∈ farField G i →
      blockSubmatrix A i j * F.V j * (F.V j)ᴴ = blockSubmatrix A i j := by
    intro i j hj
    have hi : i ∈ farField G j := (mem_farField_symm G i j).mp hj
    exact (blockNullification_rowBasis_proj_mul_of_sketch_range
      G A Ψ j hr' (hcol_rank j) hkm (hcol_span j)).2 i hi
  obtain ⟨htoMat, hB⟩ := uniformBLR_reconstruction_eq G A F.U F.V hUproj hVproj
  exact ⟨htoMat, hUcols, hVcols,
    conjTranspose_blockDiagMat_mul_self_of_isUnitaryCols hUcols, hB⟩

/-- **Exact uniform BLR reconstruction from block nullification**: whenever the filtered row and
column sketches have rank at most `k` and span the corresponding far-field blocks,
`(blockNullificationBLRFactors G A Ω Ψ hr hr' hkm).toMatrix = A`. -/
theorem toMatrix_blockNullificationBLRFactors_eq {b m s r s' r' k : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (Ω : Matrix (Fin b × Fin m) (Fin s) 𝕜)
    (Ψ : Matrix (Fin b × Fin m) (Fin s') 𝕜)
    (hr : r ≤ s) (hr' : r' ≤ s') (hkm : k ≤ m)
    (hrow_rank : ∀ i, (rowBlock (A * Ω) i * blockNullProjector G Ω i hr).rank ≤ k)
    (hrow_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range (rowBlock (A * Ω) i * blockNullProjector G Ω i hr).mulVecLin)
    (hcol_rank : ∀ i, (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr').rank ≤ k)
    (hcol_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range (rowBlock (Aᴴ * Ψ) i * blockNullProjector G Ψ i hr').mulVecLin) :
    (blockNullificationBLRFactors G A Ω Ψ hr hr' hkm).toMatrix = A :=
  (blockNullificationBLRFactors_spec
    G A Ω Ψ hr hr' hkm hrow_rank hrow_span hcol_rank hcol_span).1

end SketchFilteringAndBLR

/-! ### 3. Asymptotic Complexity Counts and 1D `b = 8` Witness -/

section ComplexityAndWitness

/-- Number of scalar random samples `2 * N * s` required to generate the `N × s` Gaussian test
matrices `Ω` and `Ψ`. -/
@[nolint defsWithUnderscore]
def blockNullRandomSamples (N s : ℕ) : ℕ :=
  2 * N * s

/-- Definitional formula for `blockNullRandomSamples`. -/
theorem blockNullRandomSamples_def (N s : ℕ) :
    blockNullRandomSamples N s = 2 * N * s := by rfl

/-- Expanded scalar random sample count `2 * N * (3 ^ d * m + r)` when `s = 3 ^ d * m + r`. -/
theorem blockNullRandomSamples_of_sketch_size (N d m r : ℕ) :
    blockNullRandomSamples N (3 ^ d * m + r) = 2 * N * (3 ^ d * m + r) := by rfl

/-- Number of matrix-vector products `2 * s` with `A` and `A^*` required to form the initial
sketches `Y = A * Ω` and `Z = A^* * Ψ`. -/
@[nolint defsWithUnderscore]
def blockNullBasisMatvecs (s : ℕ) : ℕ :=
  2 * s

/-- Definitional formula for `blockNullBasisMatvecs`. -/
theorem blockNullBasisMatvecs_def (s : ℕ) :
    blockNullBasisMatvecs s = 2 * s := by rfl

/-- Total number of matrix-vector products `2 * (3 ^ d * m + r) + (3 ^ d * m + k * b)` for
basis construction and full uniform BLR reconstruction via block nullification. -/
@[nolint defsWithUnderscore]
def blockNullTotalMatvecs (d m r k b : ℕ) : ℕ :=
  2 * (3 ^ d * m + r) + (3 ^ d * m + k * b)

/-- Definitional formula for `blockNullTotalMatvecs`. -/
theorem blockNullTotalMatvecs_def (d m r k b : ℕ) :
    blockNullTotalMatvecs d m r k b = 2 * (3 ^ d * m + r) + (3 ^ d * m + k * b) := by rfl

/-- Expanded total matrix-vector product count for block nullification:
`blockNullTotalMatvecs d m r k b = 3 ^ (d + 1) * m + 2 * r + k * b`. -/
theorem blockNullTotalMatvecs_eq (d m r k b : ℕ) :
    blockNullTotalMatvecs d m r k b = 3 ^ (d + 1) * m + 2 * r + k * b := by
  simp only [blockNullTotalMatvecs_def, pow_succ']
  ring

/-- When `N = m * b` with `0 < m`, `blockNullTotalMatvecs d m r k b = 3 ^ (d + 1) * m + 2 * r +
k * (N / m)`. -/
theorem blockNullTotalMatvecs_eq_div {d m r k b N : ℕ} (hm : 0 < m) (hN : N = m * b) :
    blockNullTotalMatvecs d m r k b = 3 ^ (d + 1) * m + 2 * r + k * (N / m) := by
  rw [blockNullTotalMatvecs_eq, hN, Nat.mul_div_cancel_left b hm]

/-- Explicit 1D (`d = 1`, `b = 8`, `m = 2`, `k = 1`, `r = 1`, `s = r + 3 * m = 7`)
witness over `ℝ` on block `i = 2` (1-indexed block `3`, `𝒩_2 = {1, 2, 3}`,
`ℱ_2 = {0, 4, 5, 6, 7}`):
1. `closedNeighbors G 2 = {1, 2, 3}` and `farField G 2 = {0, 4, 5, 6, 7}`.
2. `(neighborTestSubmatrix G Ω 2).rank + 1 ≤ 7`.
3. `P^(2) = blockNullProjector G Ω 2 _` annihilates every near-field block `j ∈ closedNeighbors G 2`
   (`rowBlock Ω j * P^(2) = 0`), while `rowBlock (A * Ω) 2 * P^(2)` equals the far-field sum over
   `j ∈ farField G 2`.
4. `U_2 = colBasis (rowBlock (A * Ω) 2 * P^(2)) 1 hkm` has orthonormal columns (`U_2ᴴ * U_2 = 1`)
   and preserves every far-field block `blockSubmatrix A 2 j` (`j ∈ farField G 2`). -/
theorem exists_blockNullification_witness_oneDim_eight :
    let G := oneDimNeighborGraph 8
    let Ω : Matrix (Fin 8 × Fin 2) (Fin 7) ℝ := Matrix.of fun (j, row) col ↦
      if j = 1 then (if (row : ℕ) = (col : ℕ) then 1 else 0)
      else if j = 2 then (if 2 + (row : ℕ) = (col : ℕ) then 1 else 0)
      else if j = 3 then (if 4 + (row : ℕ) = (col : ℕ) then 1 else 0)
      else if row = 0 ∧ (col : ℕ) = 6 then 1 else 0
    let A : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ :=
      Matrix.of fun (i, row) (j, col) ↦
        if j ∈ closedNeighbors G i then (if row = col then 7 else 0)
        else (if row = 0 ∧ col = 0 then 1 else 0)
    closedNeighbors G 2 = {1, 2, 3} ∧
      farField G 2 = {0, 4, 5, 6, 7} ∧
      (neighborTestSubmatrix G Ω 2).rank + 1 ≤ 7 ∧
      ∀ hr : (neighborTestSubmatrix G Ω 2).rank + 1 ≤ 7,
        let P₂ := blockNullProjector G Ω 2 (Nat.le_add_left 1 _ |>.trans hr)
        (∀ j ∈ closedNeighbors G 2, rowBlock Ω j * P₂ = 0) ∧
          rowBlock (A * Ω) 2 * P₂ =
            ∑ j ∈ farField G 2, blockSubmatrix A 2 j * (rowBlock Ω j * P₂) ∧
          ∀ hkm : 1 ≤ 2,
            let U₂ := colBasis (rowBlock (A * Ω) 2 * P₂) 1 hkm
            U₂ᴴ * U₂ = 1 ∧
              ∀ j ∈ farField G 2,
                U₂ * U₂ᴴ * blockSubmatrix A 2 j = blockSubmatrix A 2 j := by
  intro G Ω A
  have hrank : (neighborTestSubmatrix G Ω 2).rank + 1 ≤ 7 :=
    rank_neighborTestSubmatrix_add_le_oneDim Ω 2 (by decide)
  refine ⟨closedNeighbors_oneDim_eight_two, farField_oneDim_eight_two, hrank, fun hr ↦ ?_⟩
  intro P₂
  have hnear : ∀ j ∈ closedNeighbors G 2, rowBlock Ω j * P₂ = 0 := fun j hj ↦
    rowBlock_mul_blockNullProjector_eq_zero G Ω 2 hr hj
  have hfilt : rowBlock (A * Ω) 2 * P₂ =
      ∑ j ∈ farField G 2, blockSubmatrix A 2 j * (rowBlock Ω j * P₂) :=
    blockNullification_rowSketch_eq G A Ω 2 hr
  refine ⟨hnear, hfilt, fun hkm ↦ ?_⟩
  intro U₂
  have hp0 : P₂ 0 0 = 0 := by
    have h := congrFun (congrFun (hnear 1 (by decide)) 0) 0
    simpa [Ω, Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp1 : P₂ 1 0 = 0 := by
    have h := congrFun (congrFun (hnear 1 (by decide)) 1) 0
    simpa [Ω, Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp2 : P₂ 2 0 = 0 := by
    have h := congrFun (congrFun (hnear 2 (by decide)) 0) 0
    simpa [Ω, Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp3 : P₂ 3 0 = 0 := by
    have h := congrFun (congrFun (hnear 2 (by decide)) 1) 0
    simpa [Ω, Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp4 : P₂ 4 0 = 0 := by
    have h := congrFun (congrFun (hnear 3 (by decide)) 0) 0
    simpa [Ω, Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp5 : P₂ 5 0 = 0 := by
    have h := congrFun (congrFun (hnear 3 (by decide)) 1) 0
    simpa [Ω, Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp6_sq : P₂ 6 0 * P₂ 6 0 = 1 := by
    have hunit := congrFun (congrFun
      (conjTranspose_blockNullProjector_mul_self G Ω 2 (Nat.le_add_left 1 _ |>.trans hr)) 0) 0
    change (P₂ᴴ * P₂) 0 0 = 1 at hunit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] at hunit
    rw [Fin.sum_univ_seven, hp0, hp1, hp2, hp3, hp4, hp5] at hunit
    linarith
  have hS₂ : rowBlock (A * Ω) 2 * P₂ = Matrix.of fun row _ ↦
      if row = 0 then 5 * P₂ 6 0 else 0 := by
    rw [hfilt, farField_oneDim_eight_two]
    ext row col
    fin_cases row <;> fin_cases col
    · simp only [A, Ω, G, closedNeighbors_oneDim_eight_two, Fin.isValue, Fin.zero_eta,
        Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, Matrix.add_apply, Matrix.mul_apply,
        blockSubmatrix_apply, rowBlock_apply, Matrix.of_apply, true_and, ↓reduceIte,
        Fin.sum_univ_two, Fin.sum_univ_seven, one_mul, zero_mul, add_zero]
      norm_num
      ring
    · simp only [A, Ω, G, closedNeighbors_oneDim_eight_two, Fin.isValue, Fin.mk_one, Fin.zero_eta,
        Finset.mem_insert, Fin.reduceEq, Finset.mem_singleton, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, Matrix.add_apply, Matrix.mul_apply,
        blockSubmatrix_apply, rowBlock_apply, Matrix.of_apply, one_ne_zero, false_and, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, add_zero]
  have hS₂_rank : (rowBlock (A * Ω) 2 * P₂).rank ≤ 1 := by
    rw [hS₂]
    exact Matrix.rank_le_width _
  refine blockNullification_colBasis_proj_mul_of_sketch_range
    G A Ω 2 (Nat.le_add_left 1 _ |>.trans hr) hS₂_rank hkm fun j hj ↦ ?_
  have hj_not : j ∉ closedNeighbors G 2 := (mem_farField_iff G 2 j).mp hj
  rintro _ ⟨x, rfl⟩
  refine ⟨fun _ ↦ (P₂ 6 0 / 5) * x 0, ?_⟩
  rw [hS₂]
  ext row
  fin_cases row
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Fin.zero_eta, true_and, ↓reduceIte, blockSubmatrix_apply, A, hj_not,
      Fin.sum_univ_two, Fin.isValue, one_ne_zero, one_mul]
    have hmul0 : (5 * P₂ 6 0) * ((P₂ 6 0 / 5) * x 0) = x 0 := by
      calc (5 * P₂ 6 0) * ((P₂ 6 0 / 5) * x 0)
          = (P₂ 6 0 * P₂ 6 0) * x 0 := by ring
        _ = x 0 := by rw [hp6_sq, one_mul]
    rw [hmul0]
    ring
  · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.mk_one, one_ne_zero, ↓reduceIte, blockSubmatrix_apply, A,
      hj_not, false_and, zero_mul, Finset.sum_const_zero]

end ComplexityAndWitness

end Papers.arxiv_2501_05528
