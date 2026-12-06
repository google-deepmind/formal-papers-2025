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

public import Papers.arxiv_2501_05528.Defs

import Mathlib.Tactic.FinCases

/-!
# Randomized Range-Finding and Uniform BLR Matrix Decomposition

Formalization of the randomized range-finding projection and the strongly admissible uniform
Block Low-Rank (BLR) shared-basis decomposition from `arXiv:2501.05528v2` (*"Randomized Block
Low-Rank Matrix Compression by Tagging"* by Katherine J. Pearce, Anna Yesypenko, James Levitt, and
Per-Gunnar Martinsson):

1. **Randomized range-finding (`rangefinderBasis`, `rangefinder_proj_mul`,
   `rangefinder_exact_recovery`)**: orthonormal column-space basis extraction `Q = col(B * G, k)`
   from a randomized sketch `Y = B * G`, orthogonal projection identity `Q * Qᴴ * (B * G) = B * G`,
   and exact recovery `Q * Qᴴ * B = B` whenever `range(B) ≤ range(B * G)`.
2. **Far-field block stacking and shared cluster bases (`farFieldRowBlocks`, `farFieldColBlocks`,
   `colBasis_farFieldRowBlocks_proj_mul`, `colBasis_farFieldColBlocks_proj_mul`,
   `farField_block_factorization`)**: horizontal stacking of admissible off-diagonal blocks
   `A_{i, j}` (`j ∈ ℱ_i`) and their conjugate transposes `(A_{i, j})ᴴ` (`i ∈ ℱ_j`), shared
   left and right orthogonal projection identities across all far-field blocks in each block-row
   and block-column, and two-sided block factorization `A_{i, j} = U_i * (U_iᴴ * A_{i, j} * V_j) *
   V_jᴴ`.
3. **Uniform BLR compression and reconstruction (`blockSubmatrix_compressed_coupling`,
   `uniformBLR_reconstruction_eq`, `uniformBLRCompress`,
   `exists_uniformBLR_of_farField_rank_le`)**: blockwise coupling identity
   `(Uᴴ * A * V)_{i, j} = U_iᴴ * A_{i, j} * V_j`, exact matrix reconstruction
   `A = blockDiagMat U * Ã * (blockDiagMat V)ᴴ + B` with `B` supported on near-field blocks
   `j ∈ 𝒩_i`, existence of an orthonormal uniform BLR factorization whenever far-field block-row
   and block-column stacks have rank at most `k`, and the 1D `b = 8` far-field index verification.

## Main declarations

- `Papers.arxiv_2501_05528.rangefinderBasis`,
  `Papers.arxiv_2501_05528.rangefinderBasis_isUnitaryCols`,
  `Papers.arxiv_2501_05528.rangefinder_proj_mul`,
  `Papers.arxiv_2501_05528.rangefinder_exact_recovery`.
- `Papers.arxiv_2501_05528.farFieldRowBlocks`,
  `Papers.arxiv_2501_05528.farFieldColBlocks`,
  `Papers.arxiv_2501_05528.colBasis_farFieldRowBlocks_proj_mul`,
  `Papers.arxiv_2501_05528.colBasis_farFieldColBlocks_proj_mul`,
  `Papers.arxiv_2501_05528.farField_block_factorization_left`,
  `Papers.arxiv_2501_05528.farField_block_factorization_right`,
  `Papers.arxiv_2501_05528.farField_block_factorization`.
- `Papers.arxiv_2501_05528.blockSubmatrix_compressed_coupling`,
  `Papers.arxiv_2501_05528.uniformBLR_reconstruction_eq`,
  `Papers.arxiv_2501_05528.uniformBLRCompress`,
  `Papers.arxiv_2501_05528.exists_uniformBLR_of_farField_rank_le`,
  `Papers.arxiv_2501_05528.exists_uniformBLR_of_isHermitian_of_farField_rank_le`,
  `Papers.arxiv_2501_05528.unifbasis_block_two_farField_list`.

## Source correspondence

- `sec_bg.tex`, Section 2.4:
  - Sketch-based orthonormal range-finder `Q = \col(B * G, k)`:
    `rangefinderBasis`, `rangefinderBasis_isUnitaryCols`, `rangefinder_proj_mul`,
    `rangefinder_exact_recovery`.
- `sec_bg.tex`, Section 2.5 and Figure 3:
  - Shared row and column far-field stacks Eq. (2.3):
    `farFieldRowBlocks`, `farFieldColBlocks`, `colBasis_farFieldRowBlocks_proj_mul`,
    `colBasis_farFieldColBlocks_proj_mul`.
  - Factorized far-field blocks Eq. (2.2):
    `farField_block_factorization_left`, `farField_block_factorization_right`,
    `farField_block_factorization`.
  - Global uniform BLR decomposition Eq. (2.5) and discrepancy matrix Eq. (2.9):
    `blockSubmatrix_compressed_coupling`, `uniformBLR_reconstruction_eq`,
    `uniformBLRCompress`, `exists_uniformBLR_of_farField_rank_le`.
  - Figure 3 (`b = 8`, 1-indexed block `3` / 0-indexed block `2`):
    `unifbasis_block_two_farField_list`.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2501_05528

/-! ### 1. Randomized Range-Finding Projection -/

section RandomizedRangeFinder

variable {m n l : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Orthonormal range-finding basis `col(B * G, k)` computed from the random sketch `Y = B * G`
of an `m × n` matrix `B` with an `n × l` test matrix `G`. -/
@[nolint defsWithUnderscore]
noncomputable def rangefinderBasis (B : Matrix (Fin m) (Fin n) 𝕜)
    (G : Matrix (Fin n) (Fin l) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    Matrix (Fin m) (Fin k) 𝕜 :=
  colBasis (B * G) k hkm

/-- Definitional formula for `rangefinderBasis`. -/
theorem rangefinderBasis_def (B : Matrix (Fin m) (Fin n) 𝕜)
    (G : Matrix (Fin n) (Fin l) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    rangefinderBasis B G k hkm = colBasis (B * G) k hkm := by rfl

/-- The columns of `rangefinderBasis B G k hkm` are orthonormal (`Qᴴ * Q = 1`). -/
theorem rangefinderBasis_isUnitaryCols (B : Matrix (Fin m) (Fin n) 𝕜)
    (G : Matrix (Fin n) (Fin l) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    (rangefinderBasis B G k hkm).IsUnitaryCols :=
  colBasis_isUnitaryCols (B * G) k hkm

/-- Orthonormality of `rangefinderBasis` in matrix-product form (`Qᴴ * Q = 1`). -/
@[simp]
theorem conjTranspose_rangefinderBasis_mul_self (B : Matrix (Fin m) (Fin n) 𝕜)
    (G : Matrix (Fin n) (Fin l) 𝕜) (k : ℕ) (hkm : k ≤ m) :
    (rangefinderBasis B G k hkm)ᴴ * rangefinderBasis B G k hkm = 1 :=
  conjTranspose_colBasis_mul_self (B * G) k hkm

/-- Range-finding sketch projection identity: whenever `(B * G).rank ≤ k ≤ m`,
`Q * Qᴴ * (B * G) = B * G` for `Q = rangefinderBasis B G k hkm`. -/
theorem rangefinder_proj_mul (B : Matrix (Fin m) (Fin n) 𝕜)
    (G : Matrix (Fin n) (Fin l) 𝕜) (k : ℕ)
    (hk : (B * G).rank ≤ k) (hkm : k ≤ m) :
    rangefinderBasis B G k hkm * (rangefinderBasis B G k hkm)ᴴ * (B * G) = B * G :=
  colBasis_proj_mul (B * G) k hk hkm

/-- Exact range-finding recovery: when `(B * G).rank ≤ k ≤ m` and the column space of `B` is
contained in the column space of the sketch `B * G`, `Q * Qᴴ * B = B`. -/
theorem rangefinder_exact_recovery (B : Matrix (Fin m) (Fin n) 𝕜)
    (G : Matrix (Fin n) (Fin l) 𝕜) (k : ℕ)
    (hk : (B * G).rank ≤ k) (hkm : k ≤ m)
    (hrange : LinearMap.range B.mulVecLin ≤ LinearMap.range (B * G).mulVecLin) :
    rangefinderBasis B G k hkm * (rangefinderBasis B G k hkm)ᴴ * B = B := by
  let Q := rangefinderBasis B G k hkm
  have hproj : Q * Qᴴ * (B * G) = B * G := rangefinder_proj_mul B G k hk hkm
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin l → 𝕜, (B * G) *ᵥ w = B *ᵥ x :=
    hrange ⟨x, rfl⟩
  calc Matrix.toLin' (Q * Qᴴ * B) x
      = (Q * Qᴴ) *ᵥ (B *ᵥ x) := by rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    _ = (Q * Qᴴ) *ᵥ ((B * G) *ᵥ w) := by rw [hw]
    _ = (Q * Qᴴ * (B * G)) *ᵥ w := by rw [Matrix.mulVec_mulVec]
    _ = (B * G) *ᵥ w := by rw [hproj]
    _ = Matrix.toLin' B x := by rw [hw, Matrix.toLin'_apply]

end RandomizedRangeFinder

/-! ### 2. Far-Field Block Stacking and Shared Basis Projection -/

section FarFieldBlocks

private lemma rank_submatrix_equivFin_symm {m : ℕ} {α 𝕜 : Type*} [Fintype α] [Field 𝕜]
    (M : Matrix (Fin m) α 𝕜) :
    (M.submatrix id (Fintype.equivFin α).symm).rank = M.rank := by
  have hsub : M =
      (M.submatrix id (Fintype.equivFin α).symm).submatrix id (Fintype.equivFin α) := by
    ext r c
    simp
  refine le_antisymm (Matrix.rank_submatrix_le M id (Fintype.equivFin α).symm) ?_
  conv_lhs => rw [hsub]
  exact Matrix.rank_submatrix_le _ id (Fintype.equivFin α)

/-- Horizontal concatenation `A(I_i, I_{j ∈ ℱ_i})` of all far-field subblocks `blockSubmatrix A i j`
(`j ∈ farField G i`) in block-row `i`, of size `m × (|ℱ_i| * m)`. -/
@[nolint defsWithUnderscore]
def farFieldRowBlocks {b m : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (i : Fin b) :
    Matrix (Fin m) (↥(farField G i) × Fin m) 𝕜 :=
  Matrix.of fun r (j, c) ↦ blockSubmatrix A i j.1 r c

/-- Definitional formula for `farFieldRowBlocks`. -/
theorem farFieldRowBlocks_def {b m : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (i : Fin b) :
    farFieldRowBlocks G A i =
      Matrix.of fun r (j, c) ↦ blockSubmatrix A i j.1 r c := by rfl

/-- Entrywise evaluation of `farFieldRowBlocks`. -/
@[simp, grind =]
theorem farFieldRowBlocks_apply {b m : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (i : Fin b)
    (r : Fin m) (j : ↥(farField G i)) (c : Fin m) :
    farFieldRowBlocks G A i r (j, c) = blockSubmatrix A i j.1 r c := by rfl

/-- Horizontal concatenation `A^*(I_{i ∈ ℱ_j}, I_j)` of the conjugate transposes
`(blockSubmatrix A i j)ᴴ` across all far-field row indices `i ∈ farField G j` in block-column
`j`, of size `m × (|ℱ_j| * m)`. -/
@[nolint defsWithUnderscore]
def farFieldColBlocks {b m : ℕ} {𝕜 : Type*} [Star 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (j : Fin b) :
    Matrix (Fin m) (↥(farField G j) × Fin m) 𝕜 :=
  Matrix.of fun r (i, c) ↦ (blockSubmatrix A i.1 j)ᴴ r c

/-- Definitional formula for `farFieldColBlocks`. -/
theorem farFieldColBlocks_def {b m : ℕ} {𝕜 : Type*} [Star 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (j : Fin b) :
    farFieldColBlocks G A j =
      Matrix.of fun r (i, c) ↦ (blockSubmatrix A i.1 j)ᴴ r c := by rfl

/-- Entrywise evaluation of `farFieldColBlocks`. -/
@[simp, grind =]
theorem farFieldColBlocks_apply {b m : ℕ} {𝕜 : Type*} [Star 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (j : Fin b)
    (r : Fin m) (i : ↥(farField G j)) (c : Fin m) :
    farFieldColBlocks G A j r (i, c) = (blockSubmatrix A i.1 j)ᴴ r c := by rfl

/-- When `A` is Hermitian (`Aᴴ = A`), `farFieldColBlocks G A j` coincides entrywise with
`farFieldRowBlocks G A j`. -/
theorem farFieldColBlocks_eq_farFieldRowBlocks_of_isHermitian {b m : ℕ} {𝕜 : Type*}
    [AddCommMonoid 𝕜] [StarAddMonoid 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    {A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜} (hA : A.IsHermitian) (j : Fin b) :
    farFieldColBlocks G A j = farFieldRowBlocks G A j := by
  ext r ⟨i, c⟩
  simp only [farFieldColBlocks_apply, farFieldRowBlocks_apply, Matrix.conjTranspose_apply,
    blockSubmatrix_apply]
  exact congrFun (congrFun hA (j, r)) (i.1, c)

/-- Left shared-basis orthogonal projection on far-field blocks: if `U_i` is extracted via
`colBasis` from `farFieldRowBlocks G A i` with `(farFieldRowBlocks G A i).rank ≤ k ≤ m`, then
`U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j` for every `j ∈ farField G i`. -/
theorem colBasis_farFieldRowBlocks_proj_mul {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (i : Fin b) (hk : (farFieldRowBlocks G A i).rank ≤ k) (hkm : k ≤ m)
    {j : Fin b} (hj : j ∈ farField G i) :
    let U_i :=
      colBasis ((farFieldRowBlocks G A i).submatrix id (Fintype.equivFin _).symm) k hkm
    U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j := by
  intro U_i
  have hk' : ((farFieldRowBlocks G A i).submatrix id (Fintype.equivFin _).symm).rank ≤ k := by
    rw [rank_submatrix_equivFin_symm]
    exact hk
  have hproj := colBasis_proj_mul
    ((farFieldRowBlocks G A i).submatrix id (Fintype.equivFin _).symm) k hk' hkm
  ext r c
  have hrc := congrArg (fun M ↦ M r (Fintype.equivFin _ (⟨j, hj⟩, c))) hproj
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, farFieldRowBlocks_apply] using hrc

/-- Right shared-basis orthogonal projection on far-field blocks: if `V_j` is extracted via
`colBasis` from `farFieldColBlocks G A j` with `(farFieldColBlocks G A j).rank ≤ k ≤ m`, then
`blockSubmatrix A i j * V_j * V_jᴴ = blockSubmatrix A i j` for every `j ∈ farField G i`. -/
theorem colBasis_farFieldColBlocks_proj_mul {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (j : Fin b) (hk : (farFieldColBlocks G A j).rank ≤ k) (hkm : k ≤ m)
    {i : Fin b} (hj : j ∈ farField G i) :
    let V_j :=
      colBasis ((farFieldColBlocks G A j).submatrix id (Fintype.equivFin _).symm) k hkm
    blockSubmatrix A i j * V_j * V_jᴴ = blockSubmatrix A i j := by
  intro V_j
  have hi : i ∈ farField G j := (mem_farField_symm G i j).mp hj
  have hk' : ((farFieldColBlocks G A j).submatrix id (Fintype.equivFin _).symm).rank ≤ k := by
    rw [rank_submatrix_equivFin_symm]
    exact hk
  have hproj := colBasis_proj_mul
    ((farFieldColBlocks G A j).submatrix id (Fintype.equivFin _).symm) k hk' hkm
  have hadj : V_j * V_jᴴ * (blockSubmatrix A i j)ᴴ = (blockSubmatrix A i j)ᴴ := by
    ext r c
    have hrc := congrArg (fun M ↦ M r (Fintype.equivFin _ (⟨i, hi⟩, c))) hproj
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      Equiv.symm_apply_apply, farFieldColBlocks_apply] using hrc
  have h := congrArg Matrix.conjTranspose hadj
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using h

/-- Left one-sided factorization of a block `blockSubmatrix A i j` from a left orthogonal
projector `U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j`. -/
theorem farField_block_factorization_left {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U_i : Matrix (Fin m) (Fin k) 𝕜) (i j : Fin b)
    (hU : U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j) :
    blockSubmatrix A i j = U_i * (U_iᴴ * blockSubmatrix A i j) := by
  rw [← Matrix.mul_assoc, hU]

/-- Right one-sided factorization of a block `blockSubmatrix A i j` from a right orthogonal
projector `blockSubmatrix A i j * V_j * V_jᴴ = blockSubmatrix A i j`. -/
theorem farField_block_factorization_right {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (V_j : Matrix (Fin m) (Fin k) 𝕜) (i j : Fin b)
    (hV : blockSubmatrix A i j * V_j * V_jᴴ = blockSubmatrix A i j) :
    blockSubmatrix A i j = (blockSubmatrix A i j * V_j) * V_jᴴ :=
  hV.symm

/-- Two-sided low-rank block factorization: whenever `U_i * U_iᴴ` fixes `blockSubmatrix A i j` on
the left and `V_j * V_jᴴ` fixes `blockSubmatrix A i j` on the right,
`blockSubmatrix A i j = U_i * (U_iᴴ * blockSubmatrix A i j * V_j) * V_jᴴ`. -/
theorem farField_block_factorization {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U_i V_j : Matrix (Fin m) (Fin k) 𝕜) (i j : Fin b)
    (hU : U_i * U_iᴴ * blockSubmatrix A i j = blockSubmatrix A i j)
    (hV : blockSubmatrix A i j * V_j * V_jᴴ = blockSubmatrix A i j) :
    blockSubmatrix A i j = U_i * (U_iᴴ * blockSubmatrix A i j * V_j) * V_jᴴ := by
  calc blockSubmatrix A i j
      = (U_i * U_iᴴ * blockSubmatrix A i j) * V_j * V_jᴴ := by rw [hU, hV]
    _ = U_i * (U_iᴴ * blockSubmatrix A i j * V_j) * V_jᴴ := by
      simp only [Matrix.mul_assoc]

end FarFieldBlocks

/-! ### 3. Uniform BLR Compression and Exact Reconstruction -/

section UniformBLRCompression

/-- Blockwise evaluation of the compressed coupling matrix `Ã = (blockDiagMat U)ᴴ * A *
blockDiagMat V`: its `(i, j)` subblock is `(U i)ᴴ * blockSubmatrix A i j * V j`. -/
@[grind =]
theorem blockSubmatrix_compressed_coupling {b m k : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜) (i j : Fin b) :
    blockSubmatrix ((blockDiagMat U)ᴴ * A * blockDiagMat V) i j =
      (U i)ᴴ * blockSubmatrix A i j * V j := by
  rw [block_mul_apply ((blockDiagMat U)ᴴ * A) (blockDiagMat V) i j,
    Fintype.sum_eq_single j]
  · rw [block_mul_apply (blockDiagMat U)ᴴ A i j, Fintype.sum_eq_single i]
    · simp only [conjTranspose_blockDiagMat, blockSubmatrix_blockDiagMat_eq]
    · intro l hl
      rw [conjTranspose_blockDiagMat, blockSubmatrix_blockDiagMat_ne _ hl.symm, Matrix.zero_mul]
  · intro l hl
    rw [blockSubmatrix_blockDiagMat_ne V hl, Matrix.mul_zero]

/-- **Exact uniform BLR reconstruction**: for any shared basis families `U, V` whose orthogonal
projectors `U_i * U_iᴴ` and `V_j * V_jᴴ` preserve every far-field block `blockSubmatrix A i j`
(`j ∈ farField G i`), setting `Ã := (blockDiagMat U)ᴴ * A * blockDiagMat V` and
`B := discrepancyMatrix G A U V` yields `(UniformBLRFactors.mk U V Ã B).toMatrix = A`, with `B`
vanishing identically on all far-field blocks. -/
theorem uniformBLR_reconstruction_eq {b m k : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜)
    (hU : ∀ i j, j ∈ farField G i →
      U i * (U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j)
    (hV : ∀ i j, j ∈ farField G i →
      blockSubmatrix A i j * V j * (V j)ᴴ = blockSubmatrix A i j) :
    let Atilde := (blockDiagMat U)ᴴ * A * blockDiagMat V
    let B := discrepancyMatrix G A U V
    (UniformBLRFactors.mk U V Atilde B).toMatrix = A ∧
      ∀ i j, j ∈ farField G i → blockSubmatrix B i j = 0 := by
  intro Atilde B
  have hB_far : ∀ i j, j ∈ farField G i → blockSubmatrix B i j = 0 := by
    intro i j hij
    exact blockSubmatrix_discrepancyMatrix_of_not_mem G A U V ((mem_farField_iff G i j).mp hij)
  refine ⟨blockSubmatrix_ext fun i j ↦ ?_, hB_far⟩
  rw [UniformBLRFactors.blockSubmatrix_toMatrix, blockSubmatrix_compressed_coupling]
  by_cases hij : j ∈ closedNeighbors G i
  · rw [blockSubmatrix_discrepancyMatrix_of_mem G A U V hij, add_sub_cancel]
  · have hfar : j ∈ farField G i := (mem_farField_iff G i j).mpr hij
    rw [hB_far i j hfar, add_zero,
      ← farField_block_factorization A (U i) (V j) i j (hU i j hfar) (hV i j hfar)]

/-- Constructive uniform BLR factorization of `A` with respect to neighbor graph `G` and target
block-rank `k ≤ m`, extracting shared orthonormal bases `U_i = col(A(I_i, I_{ℱ_i}), k)` and
`V_j = col(A^*(I_{ℱ_j}, I_j), k)` via `colBasis`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformBLRCompress {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (hkm : k ≤ m) :
    UniformBLRFactors b m k 𝕜 :=
  let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis ((farFieldRowBlocks G A i).submatrix id (Fintype.equivFin _).symm) k hkm
  let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun j ↦
    colBasis ((farFieldColBlocks G A j).submatrix id (Fintype.equivFin _).symm) k hkm
  UniformBLRFactors.mk U V ((blockDiagMat U)ᴴ * A * blockDiagMat V) (discrepancyMatrix G A U V)

/-- Definitional formula for `uniformBLRCompress`. -/
theorem uniformBLRCompress_def {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (hkm : k ≤ m) :
    uniformBLRCompress G A hkm =
      let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
        colBasis ((farFieldRowBlocks G A i).submatrix id (Fintype.equivFin _).symm) k hkm
      let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun j ↦
        colBasis ((farFieldColBlocks G A j).submatrix id (Fintype.equivFin _).symm) k hkm
      UniformBLRFactors.mk U V
        ((blockDiagMat U)ᴴ * A * blockDiagMat V) (discrepancyMatrix G A U V) := by rfl

@[simp, grind =]
theorem uniformBLRCompress_U {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (hkm : k ≤ m) (i : Fin b) :
    (uniformBLRCompress G A hkm).U i =
      colBasis ((farFieldRowBlocks G A i).submatrix id (Fintype.equivFin _).symm) k hkm := by rfl

@[simp, grind =]
theorem uniformBLRCompress_V {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (hkm : k ≤ m) (j : Fin b) :
    (uniformBLRCompress G A hkm).V j =
      colBasis ((farFieldColBlocks G A j).submatrix id (Fintype.equivFin _).symm) k hkm := by rfl

/-- If every cluster basis `U i` has unitary columns, then `blockDiagMat U` has unitary
columns (`(blockDiagMat U)ᴴ * blockDiagMat U = 1`). -/
theorem conjTranspose_blockDiagMat_mul_self_of_isUnitaryCols {b m k : ℕ} {𝕜 : Type*}
    [Semiring 𝕜] [StarRing 𝕜] {U : Fin b → Matrix (Fin m) (Fin k) 𝕜}
    (hU : ∀ i, (U i).IsUnitaryCols) :
    (blockDiagMat U)ᴴ * blockDiagMat U = 1 :=
  (conjTranspose_blockDiagMat_mul_self_eq_one_iff U).mpr fun i ↦
    Matrix.isUnitaryCols_iff.mp (hU i)

/-- **Existence of an exact orthonormal uniform BLR representation**: whenever `k ≤ m` and every
far-field block-row stack `farFieldRowBlocks G A i` and far-field block-column stack
`farFieldColBlocks G A j` has rank at most `k`, `F := uniformBLRCompress G A hkm` satisfies
`F.toMatrix = A`, every `F.U i` and `F.V j` has unitary columns,
`(blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1`, and `F.B` vanishes on all far-field blocks. -/
theorem exists_uniformBLR_of_farField_rank_le {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜) (hkm : k ≤ m)
    (hrow : ∀ i, (farFieldRowBlocks G A i).rank ≤ k)
    (hcol : ∀ j, (farFieldColBlocks G A j).rank ≤ k) :
    ∃ F : UniformBLRFactors b m k 𝕜,
      F.toMatrix = A ∧
        (∀ i, (F.U i).IsUnitaryCols) ∧
        (∀ j, (F.V j).IsUnitaryCols) ∧
        (blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1 ∧
        (∀ i j, j ∈ farField G i → blockSubmatrix F.B i j = 0) := by
  let F := uniformBLRCompress G A hkm
  have hUcols : ∀ i, (F.U i).IsUnitaryCols := fun i ↦
    colBasis_isUnitaryCols _ k hkm
  have hVcols : ∀ j, (F.V j).IsUnitaryCols := fun j ↦
    colBasis_isUnitaryCols _ k hkm
  have hUproj : ∀ i j, j ∈ farField G i →
      F.U i * (F.U i)ᴴ * blockSubmatrix A i j = blockSubmatrix A i j := fun i j hj ↦
    colBasis_farFieldRowBlocks_proj_mul G A i (hrow i) hkm hj
  have hVproj : ∀ i j, j ∈ farField G i →
      blockSubmatrix A i j * F.V j * (F.V j)ᴴ = blockSubmatrix A i j := fun i j hj ↦
    colBasis_farFieldColBlocks_proj_mul G A j (hcol j) hkm hj
  obtain ⟨htoMat, hB⟩ := uniformBLR_reconstruction_eq G A F.U F.V hUproj hVproj
  exact ⟨F, htoMat, hUcols, hVcols,
    conjTranspose_blockDiagMat_mul_self_of_isUnitaryCols hUcols, hB⟩

/-- Hermitian specialization of `exists_uniformBLR_of_farField_rank_le`: when `A` is Hermitian,
the row-stack rank bound `∀ i, (farFieldRowBlocks G A i).rank ≤ k` alone implies the column-stack
rank bound and yields an orthonormal uniform BLR factorization of `A`. -/
theorem exists_uniformBLR_of_isHermitian_of_farField_rank_le {b m k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    {A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜} (hA : A.IsHermitian) (hkm : k ≤ m)
    (hrow : ∀ i, (farFieldRowBlocks G A i).rank ≤ k) :
    ∃ F : UniformBLRFactors b m k 𝕜,
      F.toMatrix = A ∧
        (∀ i, (F.U i).IsUnitaryCols) ∧
        (∀ j, (F.V j).IsUnitaryCols) ∧
        (blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1 ∧
        (∀ i j, j ∈ farField G i → blockSubmatrix F.B i j = 0) := by
  have hcol : ∀ j, (farFieldColBlocks G A j).rank ≤ k := fun j ↦ by
    rw [farFieldColBlocks_eq_farFieldRowBlocks_of_isHermitian G hA j]
    exact hrow j
  exact exists_uniformBLR_of_farField_rank_le G A hkm hrow hcol

end UniformBLRCompression

/-! ### 4. 1D Strongly Admissible Example and Concrete Witness -/

section Examples

/-- In the `b = 8` 1D strongly admissible BLR partition, 0-indexed block `2` (1-indexed block `3`)
has far-field index set `{0, 4, 5, 6, 7}` (1-indexed `{1, 5, 6, 7, 8}`). -/
theorem unifbasis_block_two_farField_list :
    ∀ j : Fin 8, j ∈ farField (oneDimNeighborGraph 8) 2 ↔
      j = 0 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  rw [farField_oneDim_eight_two]
  intro j
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- In the `b = 8` 1D strongly admissible BLR partition, 0-indexed block `4` (1-indexed block `5`)
has far-field row index set `{0, 1, 2, 6, 7}` (1-indexed `{1, 2, 3, 7, 8}`). -/
theorem unifbasis_block_four_farField_list :
    ∀ i : Fin 8, i ∈ farField (oneDimNeighborGraph 8) 4 ↔
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 7 := by
  have h4 : farField (oneDimNeighborGraph 8) 4 = {0, 1, 2, 6, 7} := by decide
  rw [h4]
  intro i
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Concrete non-degenerate witness on a `4 × 4` block matrix of `2 × 2` blocks over `ℝ` with
1D strong admissibility (`oneDimNeighborGraph 4`) and shared rank `k = 1`: near-field blocks are
full-rank (`2 × 2` identity) while far-field blocks are nonzero rank-1 outer products sharing
row and column spaces, admitting an exact orthonormal uniform BLR decomposition. -/
theorem exists_uniformBLR_oneDim_witness :
    let G := oneDimNeighborGraph 4
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let v₀ : Fin 2 → ℝ := ![0, 1]
    let A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
      Matrix.of fun (i, r) (j, c) ↦
        if j ∈ closedNeighbors G i then (if i = j ∧ r = c then 1 else 0)
        else u₀ r * v₀ c
    (∀ i, (farFieldRowBlocks G A i).rank ≤ 1) ∧
      (∀ j, (farFieldColBlocks G A j).rank ≤ 1) ∧
      ∃ F : UniformBLRFactors 4 2 1 ℝ,
        F.toMatrix = A ∧
          (∀ i, (F.U i).IsUnitaryCols) ∧
          (∀ j, (F.V j).IsUnitaryCols) ∧
          (blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1 ∧
          (∀ i j, j ∈ farField G i → blockSubmatrix F.B i j = 0) := by
  intro G u₀ v₀ A
  have hrow : ∀ i, (farFieldRowBlocks G A i).rank ≤ 1 := by
    intro i
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ u₀ r
    let R : Matrix (Fin 1) (↥(farField G i) × Fin 2) ℝ := Matrix.of fun _ (_, c) ↦ v₀ c
    have hfac : farFieldRowBlocks G A i = L * R := by
      ext r ⟨⟨j, hj⟩, c⟩
      have hnot : j ∉ closedNeighbors G i := (mem_farField_iff G i j).mp hj
      simp only [farFieldRowBlocks_apply, blockSubmatrix_apply, A, Matrix.of_apply,
        ite_eq_right hnot, Matrix.mul_apply, Fin.sum_univ_one, L, R]
    rw [hfac]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  have hcol : ∀ j, (farFieldColBlocks G A j).rank ≤ 1 := by
    intro j
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ v₀ r
    let R : Matrix (Fin 1) (↥(farField G j) × Fin 2) ℝ :=
      Matrix.of fun _ (_, c) ↦ u₀ c
    have hfac : farFieldColBlocks G A j = L * R := by
      ext r ⟨⟨i, hi⟩, c⟩
      have hj : j ∈ farField G i := (mem_farField_symm G i j).mpr hi
      have hnot : j ∉ closedNeighbors G i := (mem_farField_iff G i j).mp hj
      simp only [farFieldColBlocks_apply, Matrix.conjTranspose_apply, blockSubmatrix_apply, A,
        Matrix.of_apply, ite_eq_right hnot, star_trivial, Matrix.mul_apply, Fin.sum_univ_one, L, R,
        mul_comm]
    rw [hfac]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  exact ⟨hrow, hcol, exists_uniformBLR_of_farField_rank_le G A (by omega) hrow hcol⟩

end Examples

end Papers.arxiv_2501_05528
