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
import Mathlib.Tactic.Ring

/-!
# Tagging in Uniform BLR Matrix Compression

Formalization of the randomized tagging compression method and its complexity analysis from
`arXiv:2501.05528v2` (*"Randomized Rank-Structured Matrix Compression by Tagging"* / *"Randomized
Block Low-Rank Matrix Compression by Tagging"* by Katherine J. Pearce, Anna Yesypenko, James
Levitt, and Per-Gunnar Martinsson):

1. **Extended test matrices and tagging null-space filtering (`extendedTestMatrix`,
   `taggingSubmatrix`, `taggingNullMatrix`, `taggingNullVec`)**:
   - Construction of the `c`-th block-column slice `Ω_c` of the extended random test matrix `Ω`
     from a tagging matrix `T : Matrix (Fin b) (Fin ℓ) 𝕜` and per-block generator matrices
     `gen i : Matrix (Fin m) (Fin r) 𝕜`, with block-row identity
     `rowBlock (extendedTestMatrix T gen c) i = T i c • gen i`.
   - Near-field tag submatrix `taggingSubmatrix G T i` restricting `T` to `closedNeighbors G i`,
     rank bound `(taggingSubmatrix G T i).rank ≤ (closedNeighbors G i).card`, orthonormal null-space
     basis `taggingNullMatrix`, unit null vector `taggingNullVec`, and existence theorem
     `exists_unit_taggingVec` whenever `(closedNeighbors G i).card < ℓ` (in particular for
     `d`-dimensional strong admissibility `(closedNeighbors G i).card ≤ 3 ^ d` with
     `ℓ = 3 ^ d + 1`).
2. **Near-field annihilation and projected-tag sketch identities (`tagging_rowSketch_eq`,
   `tagging_colSketch_eq`, `tagging_colBasis_proj_mul`, `tagging_rowBasis_proj_mul`)**:
   - Exact annihilation of near-field generator blocks `q ∈ closedNeighbors G i` in the weighted
     sum `∑ c, z c • rowBlock (extendedTestMatrix T gen c) q`.
   - Reduction of the projected-tag sketches
     `∑ c, z c • rowBlock (A * extendedTestMatrix T gen c) i` and
     `∑ c, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i` to far-field sums over
     `q ∈ farField G i` weighted by projected tags `∑ c, T q c * z c`.
   - Orthonormality and orthogonal projection identities for the extracted left and right cluster
     bases `U_i` and `V_i`, together with exact uniform BLR reconstruction via Algorithm 2
     (`taggingBLRFactors`, `taggingBLRFactors_spec`, `toMatrix_taggingBLRFactors_eq`).
3. **Asymptotic complexity counts and exact matvec bound (`taggingTagMatSamples`,
   `taggingGeneratorSamples`, `taggingTestScaleFlops`, `taggingBasisMatvecs`,
   `taggingTotalMatvecs`)**:
   - Exact sample, flop, and matrix-vector product counts for tagging-based compression, algebraic
     expansion `taggingTotalMatvecs_eq`, and strict comparison
     `taggingBasisMatvecs_lt_paper_claimed`.

## Main declarations

- `Papers.arxiv_2501_05528.extendedTestMatrix`,
  `Papers.arxiv_2501_05528.rowBlock_extendedTestMatrix`.
- `Papers.arxiv_2501_05528.taggingSubmatrix`,
  `Papers.arxiv_2501_05528.rank_taggingSubmatrix_le`,
  `Papers.arxiv_2501_05528.taggingNullMatrix`,
  `Papers.arxiv_2501_05528.taggingNullVec`,
  `Papers.arxiv_2501_05528.taggingNullMatrix_isUnitaryCols`,
  `Papers.arxiv_2501_05528.taggingSubmatrix_mul_taggingNullMatrix_eq_zero`,
  `Papers.arxiv_2501_05528.taggingSubmatrix_mulVec_taggingNullVec_eq_zero`,
  `Papers.arxiv_2501_05528.taggingNullVec_norm_sq`,
  `Papers.arxiv_2501_05528.exists_unit_taggingVec`.
- `Papers.arxiv_2501_05528.sum_smul_extendedTestMatrix_rowBlock`,
  `Papers.arxiv_2501_05528.sum_smul_extendedTestMatrix_eq_zero_of_mem_closedNeighbors`,
  `Papers.arxiv_2501_05528.tagging_rowSketch_eq`,
  `Papers.arxiv_2501_05528.tagging_colSketch_eq`,
  `Papers.arxiv_2501_05528.tagging_colBasis_proj_mul`,
  `Papers.arxiv_2501_05528.tagging_rowBasis_proj_mul`,
  `Papers.arxiv_2501_05528.taggingBLRFactors`,
  `Papers.arxiv_2501_05528.taggingBLRFactors_spec`,
  `Papers.arxiv_2501_05528.toMatrix_taggingBLRFactors_eq`.
- `Papers.arxiv_2501_05528.taggingTagMatSamples`,
  `Papers.arxiv_2501_05528.taggingGeneratorSamples`,
  `Papers.arxiv_2501_05528.taggingTestScaleFlops`,
  `Papers.arxiv_2501_05528.taggingBasisMatvecs`,
  `Papers.arxiv_2501_05528.taggingTotalMatvecs`,
  `Papers.arxiv_2501_05528.taggingTotalMatvecs_eq`,
  `Papers.arxiv_2501_05528.taggingBasisMatvecs_lt_paper_claimed`.

## Source correspondence

- `sec_tagging.tex`, Section 4:
  - Section 4.1, Eq. (4.6): `extendedTestMatrix`,
    `rowBlock_extendedTestMatrix`.
  - Eq. (4.12): `taggingSubmatrix`, `rank_taggingSubmatrix_le`, `taggingNullMatrix`,
    `taggingNullVec`, `taggingNullMatrix_isUnitaryCols`,
    `taggingSubmatrix_mul_taggingNullMatrix_eq_zero`,
    `taggingSubmatrix_mulVec_taggingNullVec_eq_zero`, `taggingNullVec_norm_sq`,
    `exists_unit_taggingVec`.
  - Eq. (4.15) and Algorithm 2:
    `sum_smul_extendedTestMatrix_rowBlock`,
    `sum_smul_extendedTestMatrix_eq_zero_of_mem_closedNeighbors`, `tagging_rowSketch_eq`,
    `tagging_colSketch_eq`, `tagging_colBasis_proj_mul`, `tagging_rowBasis_proj_mul`,
    `taggingBLRFactors`, `taggingBLRFactors_spec`, `toMatrix_taggingBLRFactors_eq`.
  - Section 4.2: `taggingTagMatSamples`, `taggingGeneratorSamples`,
    `taggingTestScaleFlops`, `taggingBasisMatvecs`, `taggingTotalMatvecs`,
    `taggingTotalMatvecs_eq`, `taggingBasisMatvecs_lt_paper_claimed`.

## Formalization Notes

- In `sec_tagging.tex`, the sampling step uses
  `2 (3^d + 1) r = 2 \cdot 3^d r + 2 r` matrix-vector products and the reconstruction step uses
  `3^d m + k b` matrix-vector products, giving a total of
  `2 \cdot 3^d r + 2 r + 3^d m + k b` matrix-vector products (`taggingTotalMatvecs_eq`). In the
  combined summary formula and comparison prose at the end of Section 4.2, the
  basis-construction matvec count `2 (3^d + 1) r` is miswritten as `2 \cdot 3^{d+1} r`, which is
  strictly larger whenever `0 < r` (`taggingBasisMatvecs_lt_paper_claimed`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2501_05528

/-! ### 1. Extended Test Matrices and Tagging Null-Space Filtering -/

section ExtendedTestAndNullSpace

/-- The `c`-th block-column slice `Ω_c` of the extended random test matrix `Ω`, whose `i`-th
block-row of size `m × r` is `T i c • gen i`. -/
@[nolint defsWithUnderscore]
def extendedTestMatrix {b m r ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (gen : Fin b → Matrix (Fin m) (Fin r) 𝕜) (c : Fin ℓ) :
    Matrix (Fin b × Fin m) (Fin r) 𝕜 :=
  Matrix.of fun (i, row) col ↦ T i c * gen i row col

/-- Definitional formula for `extendedTestMatrix`. -/
theorem extendedTestMatrix_def {b m r ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (gen : Fin b → Matrix (Fin m) (Fin r) 𝕜) (c : Fin ℓ) :
    extendedTestMatrix T gen c = Matrix.of fun (i, row) col ↦ T i c * gen i row col := by rfl

/-- Entrywise evaluation of `extendedTestMatrix`. -/
@[simp, grind =]
theorem extendedTestMatrix_apply {b m r ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (gen : Fin b → Matrix (Fin m) (Fin r) 𝕜) (c : Fin ℓ)
    (i : Fin b) (row : Fin m) (col : Fin r) :
    extendedTestMatrix T gen c (i, row) col = T i c * gen i row col := by rfl

/-- Block-row evaluation of `extendedTestMatrix`: the `i`-th block-row of `Ω_c` is
`T i c • gen i`. -/
@[simp, grind =]
theorem rowBlock_extendedTestMatrix {b m r ℓ : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (gen : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (c : Fin ℓ) (i : Fin b) :
    rowBlock (extendedTestMatrix T gen c) i = T i c • gen i := by
  ext row col
  simp [rowBlock_apply, extendedTestMatrix_apply, Matrix.smul_apply, smul_eq_mul]

/-- The near-field tag submatrix `T^{(i)} = T(𝒩_i, :)` restricting the rows of `T` to the
closed neighbor set `closedNeighbors G i`. -/
@[nolint defsWithUnderscore]
def taggingSubmatrix {b ℓ : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) :
    Matrix (↥(closedNeighbors G i)) (Fin ℓ) 𝕜 :=
  T.submatrix Subtype.val id

/-- Definitional formula for `taggingSubmatrix`. -/
theorem taggingSubmatrix_def {b ℓ : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) :
    taggingSubmatrix G T i = T.submatrix Subtype.val id := by rfl

/-- Entrywise evaluation of `taggingSubmatrix`. -/
@[simp, grind =]
theorem taggingSubmatrix_apply {b ℓ : ℕ} {𝕜 : Type*}
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b)
    (q : ↥(closedNeighbors G i)) (c : Fin ℓ) :
    taggingSubmatrix G T i q c = T q.1 c := by rfl

/-- The rank of `taggingSubmatrix G T i` is at most `(closedNeighbors G i).card`. -/
theorem rank_taggingSubmatrix_le {b ℓ : ℕ} {𝕜 : Type*} [Field 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) :
    (taggingSubmatrix G T i).rank ≤ (closedNeighbors G i).card :=
  (taggingSubmatrix G T i).rank_le_card_height.trans_eq (Fintype.card_coe _)

/-- Orthonormal null-space basis matrix of size `ℓ × s` for `taggingSubmatrix G T i` when
`s ≤ ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def taggingNullMatrix {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) :
    Matrix (Fin ℓ) (Fin s) 𝕜 :=
  nullBasis
    ((taggingSubmatrix G T i).submatrix (closedNeighbors G i).equivFin.symm id) s hs

/-- Definitional formula for `taggingNullMatrix`. -/
theorem taggingNullMatrix_def {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) :
    taggingNullMatrix G T i hs =
      nullBasis
        ((taggingSubmatrix G T i).submatrix (closedNeighbors G i).equivFin.symm id) s hs := by rfl

/-- Unit-norm null-space tagging vector `z^{(i)}` extracted as the first column of
`taggingNullMatrix` when `0 < s`. -/
@[nolint defsWithUnderscore]
noncomputable def taggingNullVec {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) (hs0 : 0 < s) :
    Fin ℓ → 𝕜 :=
  fun c ↦ taggingNullMatrix G T i hs c ⟨0, hs0⟩

/-- Definitional formula for `taggingNullVec`. -/
theorem taggingNullVec_def {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) (hs0 : 0 < s) :
    taggingNullVec G T i hs hs0 = fun c ↦ taggingNullMatrix G T i hs c ⟨0, hs0⟩ := by rfl

/-- The columns of `taggingNullMatrix G T i hs` are orthonormal. -/
theorem taggingNullMatrix_isUnitaryCols {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) :
    (taggingNullMatrix G T i hs).IsUnitaryCols :=
  nullBasis_isUnitaryCols _ s hs

/-- Orthonormality in matrix-product form:
`(taggingNullMatrix G T i hs)ᴴ * taggingNullMatrix G T i hs = 1`. -/
@[simp]
theorem conjTranspose_taggingNullMatrix_mul_self {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) :
    (taggingNullMatrix G T i hs)ᴴ * taggingNullMatrix G T i hs = 1 :=
  Matrix.isUnitaryCols_iff.mp (taggingNullMatrix_isUnitaryCols G T i hs)

/-- Annihilation of `taggingSubmatrix G T i` by `taggingNullMatrix`: whenever
`(taggingSubmatrix G T i).rank + s ≤ ℓ`, `taggingSubmatrix G T i * taggingNullMatrix ... = 0`. -/
theorem taggingSubmatrix_mul_taggingNullMatrix_eq_zero
    {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b)
    (hs : (taggingSubmatrix G T i).rank + s ≤ ℓ) :
    taggingSubmatrix G T i * taggingNullMatrix G T i (s := s) (by omega) = 0 := by
  let B := (taggingSubmatrix G T i).submatrix (closedNeighbors G i).equivFin.symm id
  have hrank_eq : B.rank = (taggingSubmatrix G T i).rank := by
    refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
    have hback : taggingSubmatrix G T i = B.submatrix (closedNeighbors G i).equivFin id := by
      ext q c
      simp [B]
    rw [hback]
    exact Matrix.rank_submatrix_le _ _ _
  have hrank : B.rank + s ≤ ℓ := by
    rw [hrank_eq]
    exact hs
  have hmul : B * taggingNullMatrix G T i (s := s) (by omega) = 0 :=
    mul_nullBasis_eq_zero B s hrank
  ext q t
  have hentry := congrFun (congrFun hmul ((closedNeighbors G i).equivFin q)) t
  simpa only [Matrix.mul_apply, B, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, Matrix.zero_apply] using hentry

/-- Annihilation of `taggingSubmatrix G T i` by `taggingNullVec`: whenever
`(taggingSubmatrix G T i).rank + s ≤ ℓ` and `0 < s`,
`taggingSubmatrix G T i *ᵥ taggingNullVec ... = 0`. -/
theorem taggingSubmatrix_mulVec_taggingNullVec_eq_zero
    {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b)
    (hs : (taggingSubmatrix G T i).rank + s ≤ ℓ) (hs0 : 0 < s) :
    taggingSubmatrix G T i *ᵥ taggingNullVec G T i (s := s) (by omega) hs0 = 0 := by
  have hmul := taggingSubmatrix_mul_taggingNullMatrix_eq_zero G T i hs
  ext q
  have hentry := congrFun (congrFun hmul q) ⟨0, hs0⟩
  simpa only [Matrix.mulVec, dotProduct, taggingNullVec_def, Matrix.mul_apply,
    Matrix.zero_apply, Pi.zero_apply] using hentry

/-- Unit-norm identity for `taggingNullVec`: `∑ c : Fin ℓ, star (z c) * z c = 1` for `0 < s`. -/
theorem taggingNullVec_norm_sq {b ℓ s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b) (hs : s ≤ ℓ) (hs0 : 0 < s) :
    ∑ c : Fin ℓ,
      star (taggingNullVec G T i hs hs0 c) * taggingNullVec G T i hs hs0 c = 1 := by
  have hunit := conjTranspose_taggingNullMatrix_mul_self G T i hs
  have h00 := congrFun (congrFun hunit ⟨0, hs0⟩) ⟨0, hs0⟩
  simpa only [taggingNullVec_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] using h00

/-- Existence of a unit-norm tagging null vector: whenever `(closedNeighbors G i).card < ℓ`,
there exists `z : Fin ℓ → 𝕜` with `∑ c : Fin ℓ, star (z c) * z c = 1` and
`taggingSubmatrix G T i *ᵥ z = 0`. -/
theorem exists_unit_taggingVec {b ℓ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (i : Fin b)
    (hcard : (closedNeighbors G i).card < ℓ) :
    ∃ z : Fin ℓ → 𝕜,
      (∑ c : Fin ℓ, star (z c) * z c = 1) ∧ taggingSubmatrix G T i *ᵥ z = 0 := by
  have hrank : (taggingSubmatrix G T i).rank + 1 ≤ ℓ :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (rank_taggingSubmatrix_le G T i) hcard)
  refine ⟨taggingNullVec G T i (s := 1) (by omega) Nat.zero_lt_one, ?_, ?_⟩
  · exact taggingNullVec_norm_sq G T i (s := 1) (by omega) Nat.zero_lt_one
  · exact taggingSubmatrix_mulVec_taggingNullVec_eq_zero G T i (s := 1) hrank Nat.zero_lt_one

/-- Existence of a unit-norm tagging null vector for `d`-dimensional strong admissibility:
whenever `(closedNeighbors G i).card ≤ 3 ^ d` and `ℓ = 3 ^ d + 1`, there exists a unit-norm
vector `z : Fin (3 ^ d + 1) → 𝕜` annihilating `taggingSubmatrix G T i`. -/
theorem exists_unit_taggingVec_of_card_le {b d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin (3 ^ d + 1)) 𝕜) (i : Fin b)
    (hcard : (closedNeighbors G i).card ≤ 3 ^ d) :
    ∃ z : Fin (3 ^ d + 1) → 𝕜,
      (∑ c : Fin (3 ^ d + 1), star (z c) * z c = 1) ∧ taggingSubmatrix G T i *ᵥ z = 0 :=
  exists_unit_taggingVec G T i (Nat.lt_succ_of_le hcard)

end ExtendedTestAndNullSpace

/-! ### 2. Near-Field Annihilation and Projected-Tag Sketch Identities -/

section SketchIdentities

/-- Weighted linear combination of block-row `q` across the extended test matrices:
`∑ c, z c • rowBlock (extendedTestMatrix T gen c) q = (∑ c, T q c * z c) • gen q`. -/
theorem sum_smul_extendedTestMatrix_rowBlock {b m r ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (gen : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (z : Fin ℓ → 𝕜) (q : Fin b) :
    (∑ c : Fin ℓ, z c • rowBlock (extendedTestMatrix T gen c) q) =
      (∑ c : Fin ℓ, T q c * z c) • gen q := by
  ext row col
  simp only [Matrix.sum_apply, Matrix.smul_apply, rowBlock_extendedTestMatrix, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Near-field projected-tag vanishing: if `taggingSubmatrix G T i *ᵥ z = 0` and
`q ∈ closedNeighbors G i`, then `∑ c, T q c * z c = 0`. -/
theorem sum_tag_mul_eq_zero_of_mem_closedNeighbors {b ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) {i q : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) (hq : q ∈ closedNeighbors G i) :
    ∑ c : Fin ℓ, T q c * z c = 0 := by
  have h0 := congrFun hz ⟨q, hq⟩
  simpa only [Matrix.mulVec, dotProduct, taggingSubmatrix_apply, Pi.zero_apply] using h0

/-- Near-field annihilation in the weighted extended test matrix: if
`taggingSubmatrix G T i *ᵥ z = 0` and `q ∈ closedNeighbors G i`, then both the projected tag
`∑ c, T q c * z c` and the weighted block-row
`∑ c, z c • rowBlock (extendedTestMatrix T gen c) q` vanish. -/
theorem sum_smul_extendedTestMatrix_eq_zero_of_mem_closedNeighbors
    {b m r ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜) (gen : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    {i q : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) (hq : q ∈ closedNeighbors G i) :
    (∑ c : Fin ℓ, T q c * z c = 0) ∧
      (∑ c : Fin ℓ, z c • rowBlock (extendedTestMatrix T gen c) q = 0) := by
  have hsum : ∑ c : Fin ℓ, T q c * z c = 0 :=
    sum_tag_mul_eq_zero_of_mem_closedNeighbors G T hz hq
  refine ⟨hsum, ?_⟩
  rw [sum_smul_extendedTestMatrix_rowBlock, hsum, zero_smul]

/-- Projected-tag row-sketch identity: when `taggingSubmatrix G T i *ᵥ z = 0`, the `z`-weighted
linear combination of the `i`-th block-rows of `A * extendedTestMatrix T gen c` eliminates all
near-field blocks `closedNeighbors G i` and reduces to the far-field sum over `farField G i`. -/
theorem tagging_rowSketch_eq {b m n r ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (gen : Fin b → Matrix (Fin n) (Fin r) 𝕜)
    {i : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) :
    (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) =
      ∑ q ∈ farField G i, (∑ c : Fin ℓ, T q c * z c) • (blockSubmatrix A i q * gen q) := by
  have h1 : (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) =
      ∑ q : Fin b, (∑ c : Fin ℓ, T q c * z c) • (blockSubmatrix A i q * gen q) := by
    calc (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i)
        = ∑ c : Fin ℓ, z c •
            ∑ q : Fin b, blockSubmatrix A i q * rowBlock (extendedTestMatrix T gen c) q := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [rowBlock_mul_apply]
      _ = ∑ q : Fin b, ∑ c : Fin ℓ,
            blockSubmatrix A i q * (z c • rowBlock (extendedTestMatrix T gen c) q) := by
          simp_rw [Finset.smul_sum, Matrix.mul_smul]
          exact Finset.sum_comm
      _ = ∑ q : Fin b, blockSubmatrix A i q *
            ∑ c : Fin ℓ, z c • rowBlock (extendedTestMatrix T gen c) q := by
          refine Finset.sum_congr rfl fun q _ ↦ (Matrix.mul_sum _ _ _).symm
      _ = ∑ q : Fin b, (∑ c : Fin ℓ, T q c * z c) • (blockSubmatrix A i q * gen q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [sum_smul_extendedTestMatrix_rowBlock, Matrix.mul_smul]
  rw [h1, sum_univ_eq_closedNeighbors_add_farField G i]
  have hzero : (∑ q ∈ closedNeighbors G i,
      (∑ c : Fin ℓ, T q c * z c) • (blockSubmatrix A i q * gen q)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [sum_tag_mul_eq_zero_of_mem_closedNeighbors G T hz hq, zero_smul]
  rw [hzero, zero_add]

/-- Dual projected-tag column-sketch identity for `Aᴴ * extendedTestMatrix T H c`: when
`taggingSubmatrix G T i *ᵥ z = 0`, the `z`-weighted linear combination of the `i`-th block-rows
of `Aᴴ * extendedTestMatrix T H c` eliminates all near-field blocks `closedNeighbors G i` and
reduces to the far-field sum over `farField G i`. -/
theorem tagging_colSketch_eq {b m n r ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    {i : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) :
    (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) =
      ∑ q ∈ farField G i,
        (∑ c : Fin ℓ, T q c * z c) • ((blockSubmatrix A q i)ᴴ * H q) := by
  rw [tagging_rowSketch_eq G T Aᴴ H hz]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [blockSubmatrix_conjTranspose]

/-- Real/trivial-star specialization of `tagging_colSketch_eq` written with `star`. -/
theorem tagging_colSketch_eq_of_trivialStar {b m n r ℓ : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] [TrivialStar 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    {i : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) :
    (∑ c : Fin ℓ, star (z c) • rowBlock (Aᴴ * extendedTestMatrix T H c) i) =
      ∑ q ∈ farField G i,
        star (∑ c : Fin ℓ, T q c * z c) • ((blockSubmatrix A q i)ᴴ * H q) := by
  simp only [star_trivial]
  exact tagging_colSketch_eq G T A H hz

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
`U_i = colBasis (∑ c, z c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm` spans
`blockSubmatrix A i q` for every `q ∈ farField G i`, then `U_iᴴ * U_i = 1` and
`U_i * U_iᴴ * blockSubmatrix A i q = blockSubmatrix A i q`. -/
theorem tagging_colBasis_proj_mul {b m n r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (gen : Fin b → Matrix (Fin n) (Fin r) 𝕜)
    (z : Fin ℓ → 𝕜) (i : Fin b) (hkm : k ≤ m)
    (hspan : ∀ q ∈ farField G i,
      LinearMap.range (blockSubmatrix A i q).mulVecLin ≤
        LinearMap.range
          (colBasis
            (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm).mulVecLin) :
    let U_i := colBasis (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm
    U_iᴴ * U_i = 1 ∧
      ∀ q ∈ farField G i, U_i * U_iᴴ * blockSubmatrix A i q = blockSubmatrix A i q := by
  intro U_i
  have hU : U_iᴴ * U_i = 1 := conjTranspose_colBasis_mul_self _ k hkm
  refine ⟨hU, fun q hq ↦ eq_mul_conjTranspose_mul_of_range_le hU (hspan q hq)⟩

/-- Sketch-range version of `tagging_colBasis_proj_mul`: whenever the projected-tag row sketch
`S_i = ∑ c, z c • rowBlock (A * extendedTestMatrix T gen c) i` has rank at most `k` and its
column space contains the column space of `blockSubmatrix A i q` for all `q ∈ farField G i`,
`U_i = colBasis S_i k hkm` satisfies `U_iᴴ * U_i = 1` and
`U_i * U_iᴴ * blockSubmatrix A i q = blockSubmatrix A i q`. -/
theorem tagging_colBasis_proj_mul_of_sketch_range {b m n r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (gen : Fin b → Matrix (Fin n) (Fin r) 𝕜)
    (z : Fin ℓ → 𝕜) (i : Fin b)
    (hk : (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i).rank ≤ k)
    (hkm : k ≤ m)
    (hspan : ∀ q ∈ farField G i,
      LinearMap.range (blockSubmatrix A i q).mulVecLin ≤
        LinearMap.range
          (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i).mulVecLin) :
    let U_i := colBasis (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm
    U_iᴴ * U_i = 1 ∧
      ∀ q ∈ farField G i, U_i * U_iᴴ * blockSubmatrix A i q = blockSubmatrix A i q := by
  have hcol := range_mulVecLin_le_colBasis
    (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i) k hk hkm
  exact tagging_colBasis_proj_mul G T A gen z i hkm fun q hq ↦ (hspan q hq).trans hcol

/-- Range containment for the projected-tag row sketch: when `taggingSubmatrix G T i *ᵥ z = 0`,
the column space of `∑ c, z c • rowBlock (A * extendedTestMatrix T gen c) i` is contained in the
join of the column spaces of the far-field blocks `blockSubmatrix A i q` (`q ∈ farField G i`). -/
theorem range_tagging_rowSketch_le_iSup {b m n r ℓ : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (gen : Fin b → Matrix (Fin n) (Fin r) 𝕜)
    {i : Fin b} {z : Fin ℓ → 𝕜}
    (hz : taggingSubmatrix G T i *ᵥ z = 0) :
    LinearMap.range
        (∑ c : Fin ℓ, z c • rowBlock (A * extendedTestMatrix T gen c) i).mulVecLin ≤
      ⨆ q ∈ farField G i, LinearMap.range (blockSubmatrix A i q).mulVecLin := by
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, tagging_rowSketch_eq G T A gen hz, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  refine Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq ?_)
  exact ⟨(∑ c : Fin ℓ, T q c * z c) • (gen q *ᵥ x), rfl⟩

/-- Dual right cluster basis orthonormality and far-field projection identity: if
`V_i = colBasis (∑ c, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkn` spans
`(blockSubmatrix A q i)ᴴ` for every `q ∈ farField G i`, then `V_iᴴ * V_i = 1` and
`blockSubmatrix A q i * V_i * V_iᴴ = blockSubmatrix A q i`. -/
theorem tagging_rowBasis_proj_mul {b m n r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (z : Fin ℓ → 𝕜) (i : Fin b) (hkn : k ≤ n)
    (hspan : ∀ q ∈ farField G i,
      LinearMap.range (blockSubmatrix A q i)ᴴ.mulVecLin ≤
        LinearMap.range
          (colBasis
            (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkn).mulVecLin) :
    let V_i := colBasis
      (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkn
    V_iᴴ * V_i = 1 ∧
      ∀ q ∈ farField G i, blockSubmatrix A q i * V_i * V_iᴴ = blockSubmatrix A q i := by
  intro V_i
  have hV : V_iᴴ * V_i = 1 := conjTranspose_colBasis_mul_self _ k hkn
  refine ⟨hV, fun q hq ↦ ?_⟩
  have hproj := eq_mul_conjTranspose_mul_of_range_le hV (hspan q hq)
  have hconj := congrArg Matrix.conjTranspose hproj
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using hconj

/-- Sketch-range version of `tagging_rowBasis_proj_mul`: whenever the projected-tag column sketch
`Z_i = ∑ c, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i` has rank at most `k` and its
column space contains the column space of `(blockSubmatrix A q i)ᴴ` for all `q ∈ farField G i`,
`V_i = colBasis Z_i k hkn` satisfies `V_iᴴ * V_i = 1` and
`blockSubmatrix A q i * V_i * V_iᴴ = blockSubmatrix A q i`. -/
theorem tagging_rowBasis_proj_mul_of_sketch_range {b m n r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (A : Matrix (Fin b × Fin m) (Fin b × Fin n) 𝕜)
    (H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (z : Fin ℓ → 𝕜) (i : Fin b)
    (hk : (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i).rank ≤ k)
    (hkn : k ≤ n)
    (hspan : ∀ q ∈ farField G i,
      LinearMap.range (blockSubmatrix A q i)ᴴ.mulVecLin ≤
        LinearMap.range
          (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i).mulVecLin) :
    let V_i := colBasis
      (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkn
    V_iᴴ * V_i = 1 ∧
      ∀ q ∈ farField G i, blockSubmatrix A q i * V_i * V_iᴴ = blockSubmatrix A q i := by
  have hcol := range_mulVecLin_le_colBasis
    (∑ c : Fin ℓ, z c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hk hkn
  exact tagging_rowBasis_proj_mul G T A H z i hkn fun q hq ↦ (hspan q hq).trans hcol

/-- Uniform BLR factorization produced by the tagging basis-construction algorithm (Algorithm 2):
for each block `i`, computes `z_i = taggingNullVec G T i hℓ Nat.zero_lt_one`, extracts
`U_i = colBasis (∑ c, z_i c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm` and
`V_i = colBasis (∑ c, z_i c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkm`, and couples them
via `Atilde = (blockDiagMat U)ᴴ * A * blockDiagMat V` and `B = discrepancyMatrix G A U V`. -/
@[nolint defsWithUnderscore]
noncomputable def taggingBLRFactors {b m r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (hℓ : 1 ≤ ℓ) (hkm : k ≤ m) :
    UniformBLRFactors b m k 𝕜 :=
  let z : Fin b → Fin ℓ → 𝕜 := fun i ↦ taggingNullVec G T i hℓ Nat.zero_lt_one
  let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (∑ c : Fin ℓ, z i c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm
  let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
    colBasis (∑ c : Fin ℓ, z i c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkm
  UniformBLRFactors.mk U V ((blockDiagMat U)ᴴ * A * blockDiagMat V) (discrepancyMatrix G A U V)

/-- Definitional formula for `taggingBLRFactors`. -/
theorem taggingBLRFactors_def {b m r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (hℓ : 1 ≤ ℓ) (hkm : k ≤ m) :
    taggingBLRFactors G A T gen H hℓ hkm =
      let z : Fin b → Fin ℓ → 𝕜 := fun i ↦ taggingNullVec G T i hℓ Nat.zero_lt_one
      let U : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
        colBasis (∑ c : Fin ℓ, z i c • rowBlock (A * extendedTestMatrix T gen c) i) k hkm
      let V : Fin b → Matrix (Fin m) (Fin k) 𝕜 := fun i ↦
        colBasis (∑ c : Fin ℓ, z i c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkm
      UniformBLRFactors.mk U V
        ((blockDiagMat U)ᴴ * A * blockDiagMat V) (discrepancyMatrix G A U V) := by rfl

@[simp, grind =]
theorem taggingBLRFactors_U {b m r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (hℓ : 1 ≤ ℓ) (hkm : k ≤ m) (i : Fin b) :
    (taggingBLRFactors G A T gen H hℓ hkm).U i =
      colBasis
        (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
          rowBlock (A * extendedTestMatrix T gen c) i) k hkm := by rfl

@[simp, grind =]
theorem taggingBLRFactors_V {b m r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (hℓ : 1 ≤ ℓ) (hkm : k ≤ m) (i : Fin b) :
    (taggingBLRFactors G A T gen H hℓ hkm).V i =
      colBasis
        (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
          rowBlock (Aᴴ * extendedTestMatrix T H c) i) k hkm := by rfl

private theorem blockSubmatrix_compressed_coupling_tagging {b m k : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (U V : Fin b → Matrix (Fin m) (Fin k) 𝕜) (i j : Fin b) :
    blockSubmatrix ((blockDiagMat U)ᴴ * A * blockDiagMat V) i j =
      (U i)ᴴ * blockSubmatrix A i j * V j := by
  rw [block_mul_apply ((blockDiagMat U)ᴴ * A) (blockDiagMat V) i j, Fintype.sum_eq_single j]
  · rw [block_mul_apply (blockDiagMat U)ᴴ A i j, Fintype.sum_eq_single i]
    · simp
    · intro l hl
      rw [conjTranspose_blockDiagMat, blockSubmatrix_blockDiagMat_ne _ hl.symm, Matrix.zero_mul]
  · intro l hl
    rw [blockSubmatrix_blockDiagMat_ne V hl, Matrix.mul_zero]

/-- Near-field elimination for the internal tagged sketches of `taggingBLRFactors`: whenever
`(closedNeighbors G i).card < ℓ`, the internal tagging vector `z_i = taggingNullVec ...`
annihilates `taggingSubmatrix G T i`, so the weighted row and column sketches reduce to pure
far-field sums over `farField G i`. -/
theorem taggingBLRFactors_sketches_eq {b m r ℓ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    {i : Fin b} (hcard : (closedNeighbors G i).card < ℓ) :
    let hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hcard)
    let z_i := taggingNullVec G T i hℓ Nat.zero_lt_one
    (∑ c : Fin ℓ, z_i c • rowBlock (A * extendedTestMatrix T gen c) i) =
      ∑ q ∈ farField G i, (∑ c : Fin ℓ, T q c * z_i c) • (blockSubmatrix A i q * gen q) ∧
    (∑ c : Fin ℓ, z_i c • rowBlock (Aᴴ * extendedTestMatrix T H c) i) =
      ∑ q ∈ farField G i, (∑ c : Fin ℓ, T q c * z_i c) • ((blockSubmatrix A q i)ᴴ * H q) := by
  intro hℓ z_i
  have hrank : (taggingSubmatrix G T i).rank + 1 ≤ ℓ :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (rank_taggingSubmatrix_le G T i) hcard)
  have hz : taggingSubmatrix G T i *ᵥ z_i = 0 :=
    taggingSubmatrix_mulVec_taggingNullVec_eq_zero G T i (s := 1) hrank Nat.zero_lt_one
  exact ⟨tagging_rowSketch_eq G T A gen hz, tagging_colSketch_eq G T A H hz⟩

/-- Full specification of `taggingBLRFactors`: whenever the tagged row and column sketches have
rank at most `k` and span the corresponding far-field blocks, `F.toMatrix = A`, every `F.U i` and
`F.V j` has unitary columns, `(blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1`, and `F.B` vanishes
identically on all far-field blocks. -/
theorem taggingBLRFactors_spec {b m r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (hℓ : 1 ≤ ℓ) (hkm : k ≤ m)
    (hrow_rank : ∀ i,
      (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
        rowBlock (A * extendedTestMatrix T gen c) i).rank ≤ k)
    (hrow_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range
          (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
            rowBlock (A * extendedTestMatrix T gen c) i).mulVecLin)
    (hcol_rank : ∀ i,
      (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
        rowBlock (Aᴴ * extendedTestMatrix T H c) i).rank ≤ k)
    (hcol_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range
          (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
            rowBlock (Aᴴ * extendedTestMatrix T H c) i).mulVecLin) :
    let F := taggingBLRFactors G A T gen H hℓ hkm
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
    (tagging_colBasis_proj_mul_of_sketch_range G T A gen
      (taggingNullVec G T i hℓ Nat.zero_lt_one) i (hrow_rank i) hkm (hrow_span i)).2 j hj
  have hVproj : ∀ i j, j ∈ farField G i →
      blockSubmatrix A i j * F.V j * (F.V j)ᴴ = blockSubmatrix A i j := by
    intro i j hj
    have hi : i ∈ farField G j := (mem_farField_symm G i j).mp hj
    exact (tagging_rowBasis_proj_mul_of_sketch_range G T A H
      (taggingNullVec G T j hℓ Nat.zero_lt_one) j (hcol_rank j) hkm (hcol_span j)).2 i hi
  have htoMat : F.toMatrix = A := by
    apply blockSubmatrix_ext
    intro i j
    rw [UniformBLRFactors.blockSubmatrix_toMatrix]
    change F.U i * blockSubmatrix ((blockDiagMat F.U)ᴴ * A * blockDiagMat F.V) i j * (F.V j)ᴴ +
      blockSubmatrix (discrepancyMatrix G A F.U F.V) i j = blockSubmatrix A i j
    rw [blockSubmatrix_compressed_coupling_tagging]
    by_cases hij : j ∈ closedNeighbors G i
    · rw [blockSubmatrix_discrepancyMatrix_of_mem G A F.U F.V hij]
      abel
    · have hfar : j ∈ farField G i := (mem_farField_iff G i j).mpr hij
      rw [blockSubmatrix_discrepancyMatrix_of_not_mem G A F.U F.V hij, add_zero]
      calc F.U i * ((F.U i)ᴴ * blockSubmatrix A i j * F.V j) * (F.V j)ᴴ
          = (F.U i * (F.U i)ᴴ * blockSubmatrix A i j) * F.V j * (F.V j)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = blockSubmatrix A i j * F.V j * (F.V j)ᴴ := by rw [hUproj i j hfar]
        _ = blockSubmatrix A i j := hVproj i j hfar
  have hdiagU : (blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1 :=
    (conjTranspose_blockDiagMat_mul_self_eq_one_iff F.U).mpr fun i ↦
      Matrix.isUnitaryCols_iff.mp (hUcols i)
  have hB : ∀ i j, j ∈ farField G i → blockSubmatrix F.B i j = 0 := fun i j hj ↦
    blockSubmatrix_discrepancyMatrix_of_not_mem G A F.U F.V ((mem_farField_iff G i j).mp hj)
  exact ⟨htoMat, hUcols, hVcols, hdiagU, hB⟩

/-- **Exact uniform BLR reconstruction from tagging**: whenever the tagged row and column sketches
have rank at most `k` and span the corresponding far-field blocks,
`(taggingBLRFactors G A T gen H hℓ hkm).toMatrix = A`. -/
theorem toMatrix_taggingBLRFactors_eq {b m r ℓ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (G : SimpleGraph (Fin b)) [DecidableRel G.Adj]
    (A : Matrix (Fin b × Fin m) (Fin b × Fin m) 𝕜)
    (T : Matrix (Fin b) (Fin ℓ) 𝕜)
    (gen H : Fin b → Matrix (Fin m) (Fin r) 𝕜)
    (hℓ : 1 ≤ ℓ) (hkm : k ≤ m)
    (hrow_rank : ∀ i,
      (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
        rowBlock (A * extendedTestMatrix T gen c) i).rank ≤ k)
    (hrow_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A i j).mulVecLin ≤
        LinearMap.range
          (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
            rowBlock (A * extendedTestMatrix T gen c) i).mulVecLin)
    (hcol_rank : ∀ i,
      (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
        rowBlock (Aᴴ * extendedTestMatrix T H c) i).rank ≤ k)
    (hcol_span : ∀ i, ∀ j ∈ farField G i,
      LinearMap.range (blockSubmatrix A j i)ᴴ.mulVecLin ≤
        LinearMap.range
          (∑ c : Fin ℓ, taggingNullVec G T i hℓ Nat.zero_lt_one c •
            rowBlock (Aᴴ * extendedTestMatrix T H c) i).mulVecLin) :
    (taggingBLRFactors G A T gen H hℓ hkm).toMatrix = A :=
  (taggingBLRFactors_spec
    G A T gen H hℓ hkm hrow_rank hrow_span hcol_rank hcol_span).1

end SketchIdentities

/-! ### 3. Asymptotic Complexity Counts and Concrete Witness -/

section ComplexityAndWitness

/-- Number of scalar random samples `(3^d + 1) * b` required to form the tagging matrix `T` of
size `b × (3^d + 1)` in `d`-dimensional geometry. -/
@[nolint defsWithUnderscore]
def taggingTagMatSamples (d b : ℕ) : ℕ :=
  (3 ^ d + 1) * b

/-- Definitional formula for `taggingTagMatSamples`. -/
theorem taggingTagMatSamples_def (d b : ℕ) :
    taggingTagMatSamples d b = (3 ^ d + 1) * b := by rfl

/-- When `N = m * b` with `0 < m`, `taggingTagMatSamples d b = (3^d + 1) * (N / m)`. -/
theorem taggingTagMatSamples_eq_div {d m b N : ℕ} (hm : 0 < m) (hN : N = m * b) :
    taggingTagMatSamples d b = (3 ^ d + 1) * (N / m) := by
  rw [taggingTagMatSamples_def, hN, Nat.mul_div_cancel_left b hm]

/-- Number of scalar random samples `2 * N * r` required to draw the per-block generator matrices
`G_i, H_i ∈ ℝ^{m × r}` (`i = 1, ..., b`, `N = m * b`). -/
@[nolint defsWithUnderscore]
def taggingGeneratorSamples (N r : ℕ) : ℕ :=
  2 * N * r

/-- Definitional formula for `taggingGeneratorSamples`. -/
theorem taggingGeneratorSamples_def (N r : ℕ) :
    taggingGeneratorSamples N r = 2 * N * r := by rfl

/-- Floating-point operation count `2 * (3^d + 1) * N * r` for scaling `G_i` and `H_i` by the
entries of `T` to form the extended test matrices `Ω` and `Ψ`. -/
@[nolint defsWithUnderscore]
def taggingTestScaleFlops (d N r : ℕ) : ℕ :=
  2 * (3 ^ d + 1) * N * r

/-- Definitional formula for `taggingTestScaleFlops`. -/
theorem taggingTestScaleFlops_def (d N r : ℕ) :
    taggingTestScaleFlops d N r = 2 * (3 ^ d + 1) * N * r := by rfl

/-- Number of matrix-vector products `2 * (3^d + 1) * r` with `A` and `A^*` required to form the
sketches `Y = A * Ω` and `Z = A^* * Ψ`. -/
@[nolint defsWithUnderscore]
def taggingBasisMatvecs (d r : ℕ) : ℕ :=
  2 * (3 ^ d + 1) * r

/-- Definitional formula for `taggingBasisMatvecs`. -/
theorem taggingBasisMatvecs_def (d r : ℕ) :
    taggingBasisMatvecs d r = 2 * (3 ^ d + 1) * r := by rfl

/-- Total number of matrix-vector products `2 * (3^d + 1) * r + (3^d * m + k * b)` for basis
construction and full uniform BLR reconstruction. -/
@[nolint defsWithUnderscore]
def taggingTotalMatvecs (d m r k b : ℕ) : ℕ :=
  2 * (3 ^ d + 1) * r + (3 ^ d * m + k * b)

/-- Definitional formula for `taggingTotalMatvecs`. -/
theorem taggingTotalMatvecs_def (d m r k b : ℕ) :
    taggingTotalMatvecs d m r k b = 2 * (3 ^ d + 1) * r + (3 ^ d * m + k * b) := by rfl

/-- Expanded total matrix-vector product count:
`taggingTotalMatvecs d m r k b = 2 * 3 ^ d * r + 2 * r + 3 ^ d * m + k * b`. -/
theorem taggingTotalMatvecs_eq (d m r k b : ℕ) :
    taggingTotalMatvecs d m r k b = 2 * 3 ^ d * r + 2 * r + 3 ^ d * m + k * b := by
  simp only [taggingTotalMatvecs_def]
  ring

/-- Exact comparison with the paper's summary expression: for all `d` and all `0 < r`, the true
basis-sampling matvec count `taggingBasisMatvecs d r = 2 * (3^d + 1) * r` is strictly smaller
than `2 * 3 ^ (d + 1) * r`. -/
theorem taggingBasisMatvecs_lt_paper_claimed (d r : ℕ) (hr : 0 < r) :
    taggingBasisMatvecs d r < 2 * 3 ^ (d + 1) * r := by
  have hpow : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  have hcoeff : 2 * (3 ^ d + 1) < 2 * 3 ^ (d + 1) := by
    rw [pow_succ']
    omega
  simpa only [taggingBasisMatvecs_def] using Nat.mul_lt_mul_of_pos_right hcoeff hr

/-- Total matvec strict inequality corresponding to `taggingBasisMatvecs_lt_paper_claimed`. -/
theorem taggingTotalMatvecs_lt_paper_claimed (d m r k b : ℕ) (hr : 0 < r) :
    taggingTotalMatvecs d m r k b < 2 * 3 ^ (d + 1) * r + 3 ^ d * m + k * b := by
  have hlt := taggingBasisMatvecs_lt_paper_claimed d r hr
  rw [taggingBasisMatvecs_def] at hlt
  rw [taggingTotalMatvecs_def]
  omega

/-- Concrete 1D (`d = 1`, `b = 8`, `ℓ = 4`, `m = 2`, `k = 1`) witness over `ℝ` instantiating
`oneDimNeighborGraph 8` at block `2`: `closedNeighbors` has cardinality `3 < 4`, a unit null
vector `z` annihilates `taggingSubmatrix`, near-field blocks vanish in `tagging_rowSketch_eq`,
and `colBasis` extracts a unit-column rank-1 basis projecting onto all far-field blocks. -/
theorem exists_tagging_witness_oneDim_eight :
    let G := oneDimNeighborGraph 8
    let T : Matrix (Fin 8) (Fin 4) ℝ := Matrix.of fun i c ↦
      if (i : ℕ) = (c : ℕ) then 1 else 0
    let gen : Fin 8 → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun r _ ↦ if r = 0 then 1 else 0
    let A : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ :=
      Matrix.of fun (i, r) (j, _) ↦
        if r = 0 then (if j ∈ closedNeighbors G i then 7 else 1) else 0
    (closedNeighbors G 2).card < 4 ∧
      ∃ z : Fin 4 → ℝ,
        (∑ c : Fin 4, star (z c) * z c = 1) ∧
        taggingSubmatrix G T 2 *ᵥ z = 0 ∧
        (∀ q ∈ closedNeighbors G 2,
          ∑ c : Fin 4, z c • rowBlock (extendedTestMatrix T gen c) q = 0) ∧
        ∀ hkm : 1 ≤ 2,
          let U₂ := colBasis
            (∑ c : Fin 4, z c • rowBlock (A * extendedTestMatrix T gen c) 2) 1 hkm
          U₂ᴴ * U₂ = 1 ∧
            ∀ q ∈ farField G 2, U₂ * U₂ᴴ * blockSubmatrix A 2 q = blockSubmatrix A 2 q := by
  intro G T gen A
  have hcard : (closedNeighbors G 2).card < 4 := by
    rw [closedNeighbors_oneDim_eight_two]
    decide
  let z : Fin 4 → ℝ := fun c ↦ if c = 0 then 1 else 0
  have hznorm : ∑ c : Fin 4, star (z c) * z c = 1 := by
    simp [z]
  have hznull : taggingSubmatrix G T 2 *ᵥ z = 0 := by
    ext ⟨q, hq⟩
    have hq' : q ∈ ({1, 2, 3} : Finset (Fin 8)) := by
      simpa only [G, closedNeighbors_oneDim_eight_two] using hq
    fin_cases q <;> simp_all [taggingSubmatrix_apply, T, z, Matrix.mulVec, dotProduct]
  have hnear : ∀ q ∈ closedNeighbors G 2,
      ∑ c : Fin 4, z c • rowBlock (extendedTestMatrix T gen c) q = 0 := fun q hq ↦
    (sum_smul_extendedTestMatrix_eq_zero_of_mem_closedNeighbors G T gen hznull hq).2
  refine ⟨hcard, z, hznorm, hznull, hnear, fun hkm ↦ ?_⟩
  have hS₂ : (∑ c : Fin 4, z c • rowBlock (A * extendedTestMatrix T gen c) 2) =
      Matrix.of fun r _ ↦ if r = 0 then (1 : ℝ) else 0 := by
    rw [tagging_rowSketch_eq G T A gen hznull, farField_oneDim_eight_two]
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [T, A, gen, z, G, closedNeighbors_oneDim_eight_two,
        Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
        Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ↓reduceIte,
        Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, blockSubmatrix_apply]
      norm_num
    · simp [T, A, gen, z, Matrix.mul_apply]
  have hS₂_rank :
      (∑ c : Fin 4, z c • rowBlock (A * extendedTestMatrix T gen c) 2).rank ≤ 1 := by
    rw [hS₂]
    exact Matrix.rank_le_width _
  refine tagging_colBasis_proj_mul_of_sketch_range G T A gen z 2 hS₂_rank hkm fun q _ ↦ ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun _ ↦ (blockSubmatrix A 2 q *ᵥ x) 0, ?_⟩
  rw [hS₂]
  ext r
  fin_cases r
  · simp [Matrix.mulVec, dotProduct]
  · simp [A, Matrix.mulVec, dotProduct]

end ComplexityAndWitness

end Papers.arxiv_2501_05528
