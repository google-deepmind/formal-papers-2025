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

public import Papers.arxiv_2501_05528.Benchmarks
public import Papers.arxiv_2501_05528.BlockNullification
public import Papers.arxiv_2501_05528.PluckerAndAspectRatio

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Intended-Domain Witnesses and Compiled Source Discrepancies

End-to-end non-degenerate intended-domain witnesses across the uniform Block Low-Rank (BLR),
block nullification, tagging, and Grassmannian Plücker pipeline, together with compiling Lean
counterexamples and repaired verifications for the compiled source discrepancies in
`arXiv:2501.05528v2`
(*"Randomized Block Low-Rank Matrix Compression by Tagging"* by Katherine J. Pearce, Anna
Yesypenko, James Levitt, and Per-Gunnar Martinsson):

1. **Non-degenerate 1D strongly admissible uniform BLR witness (`b = 8, m = 2, k = 1, d = 1`)**:
   - `witnessU`: nontrivial alternating unit column basis vectors `![3/5, 4/5]` (even blocks) and
     `![-(4/5), 3/5]` (odd blocks), satisfying `(witnessU i)ᵀ * witnessU i = 1`.
   - `witnessBLRMatrix`: explicit `16 × 16` real matrix with full-rank `2 × 2` near-field blocks
     (`det = 5` on diagonal blocks, `det = 2` on adjacent blocks `|i - j| = 1`) and nontrivial
     rank-1 far-field blocks `witnessU i * witnessCoupling i j * (witnessU j)ᵀ` (`|i - j| ≥ 2`),
     having global rank `≥ 2 > 1` while admitting exact uniform BLR reconstruction via
     `witnessBLRFactors.toMatrix = witnessBLRMatrix` and `exists_uniformBLR_of_farField_rank_le`.
   - `witnessBlockNullOmega` and `witnessTagMatrix`: explicit block-nullification and `8 × 4`
     Vandermonde tagging witnesses on block-row `2`, annihilating all full-rank near-field blocks,
     recovering orthonormal rank-1 far-field bases via `colBasis`, verifying `1 ≤ aspectRatio`
     (`aspectRatio = 20`), and instantiating the Grassmannian Plücker embedding and quadratic
     Plücker relations.
2. **Compiled Source Erratum 1 (`sec_tagmat_selection.tex`, Eq. (5.2) and Eq. (5.12))**:
   - `unsignedCofactorNullVec`: the unsigned `(s × s)` column-deletion determinant formula
     `c ↦ (M.submatrix id c.succAbove).det` written in Eq. (5.2).
   - `erratumTagMatrix`: explicit full-column-rank `8 × 4` real tagging matrix whose `3 × 4`
     neighbor submatrix `M = erratumTagMatrix.submatrix ![1, 2, 3] id` satisfies
     `unsignedCofactorNullVec M = ![1, 1, 0, 0]`, `(M *ᵥ unsignedCofactorNullVec M) 0 = 2 ≠ 0`,
     and `(erratumTagMatrix *ᵥ unsignedCofactorNullVec M) 0 ≠ (Matrix.of (Fin.cases
     (erratumTagMatrix 0) M)).det`, whereas the repaired alternating-cofactor vector
     `cofactorNullVec M = ![1, -1, 0, 0]` satisfies `M *ᵥ cofactorNullVec M = 0` and
     `(erratumTagMatrix *ᵥ cofactorNullVec M) 0 = (Matrix.of (Fin.cases
     (erratumTagMatrix 0) M)).det`.
   - In addition, placing the bottom row `erratumTagMatrix 7` last in Eq. (5.12) yields
     `(Matrix.of (Fin.snoc M (erratumTagMatrix 7))).det = 1` whereas
     `(erratumTagMatrix *ᵥ cofactorNullVec M) 7 = -1`, exhibiting the omitted `(-1)^3 = -1`
     sign factor.
3. **Compiled Source Erratum 2 (`sec_tagging.tex`, Section 4.2)**:
   - `tagging_complexity_exponent_counterexample`: at `d = 1` and `r = 1`, the true basis-sampling
     matvec count is `taggingBasisMatvecs 1 1 = 8`, whereas the summary expression
     `2 * 3 ^ (d + 1) * r` evaluates to `18` (`8 ≠ 18`), and
     `taggingBasisMatvecs d r < 2 * 3 ^ (d + 1) * r` holds for all `d` and all `0 < r`.

## Main declarations

- `Papers.arxiv_2501_05528.witnessU`,
  `Papers.arxiv_2501_05528.witnessU_orthonormal`,
  `Papers.arxiv_2501_05528.witnessBLRMatrix`,
  `Papers.arxiv_2501_05528.witnessBLR_farField_exact`,
  `Papers.arxiv_2501_05528.witnessBLR_nearField_fullRank`,
  `Papers.arxiv_2501_05528.witnessBLRFactors`,
  `Papers.arxiv_2501_05528.witnessBLRFactors_toMatrix_eq`.
- `Papers.arxiv_2501_05528.witnessTagMatrix`,
  `Papers.arxiv_2501_05528.linearIndependent_witnessTagMatrix_col`,
  `Papers.arxiv_2501_05528.witnessTagNullVec`,
  `Papers.arxiv_2501_05528.taggingSubmatrix_witnessTagMatrix_mulVec_eq_zero`,
  `Papers.arxiv_2501_05528.witnessTagging_rowSketch_annihilates_nearField`,
  `Papers.arxiv_2501_05528.one_le_aspectRatio_witnessTagMatrix`,
  `Papers.arxiv_2501_05528.witnessTagging_plucker_relations`.
- `Papers.arxiv_2501_05528.unsignedCofactorNullVec`,
  `Papers.arxiv_2501_05528.erratumTagMatrix`,
  `Papers.arxiv_2501_05528.linearIndependent_erratumTagMatrix_col`,
  `Papers.arxiv_2501_05528.erratum1_cramers_rule_and_4by4_counterexample`.
- `Papers.arxiv_2501_05528.tagging_complexity_exponent_counterexample`.

## Source correspondence

- `sec_bg.tex`, `sec_blocknull.tex`, `sec_tagging.tex`, `sec_tagmat_selection.tex`:
  - `b = 8`, `m = 2`, `k = 1`, `d = 1` strongly admissible uniform BLR, block nullification,
    tagging, aspect-ratio, and Plücker pipeline: `witnessU`, `witnessBLRMatrix`,
    `witnessBLRFactors`, `witnessBlockNullOmega`, `witnessTagMatrix`, `witnessTagNullVec`.
- `sec_tagmat_selection.tex`, Section 5.2, Eq. (5.2) and Eq. (5.12):
  - `unsignedCofactorNullVec`, `erratumTagMatrix`,
    `erratum1_cramers_rule_and_4by4_counterexample`.
- `sec_tagging.tex`, Section 4.2:
  - `tagging_complexity_exponent_counterexample`.

## Formalization Notes

- **Erratum 1 (`sec_tagmat_selection.tex`, Eq. (5.2) and Eq. (5.12))**:
  The Cramer-rule formula omits the alternating signs `(-1)^{c-1}` on the `3 × 3` subdeterminants
  (`unsignedCofactorNullVec`), failing both `M *ᵥ z = 0` and the first entry of Eq. (5.12);
  moreover, placing `t_8^*` as the bottom row in Eq. (5.12) introduces an extra factor
  `(-1)^3 = -1` relative to `(T *ᵥ z)_8` (`erratum1_cramers_rule_and_4by4_counterexample`).
- **Erratum 2 (`sec_tagging.tex`, Section 4.2)**:
  The summary formula and prose write `2 \cdot 3^{d+1} r` instead of `2 (3^d + 1) r` for the
  basis-construction matvec count (`tagging_complexity_exponent_counterexample`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2501_05528

/-! ### 1. Non-Degenerate `b = 8, m = 2, k = 1, d = 1` Uniform BLR Witness -/

section UniformBLRWitness

/-- Alternating nontrivial unit column basis vectors `u_i ∈ ℝ^{2 × 1}` for the `b = 8`, `m = 2`,
`k = 1` uniform BLR witness: `![3/5, 4/5]` for even `i` and `![-(4/5), 3/5]` for odd `i`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessU (i : Fin 8) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦
    if (i : ℕ) % 2 = 0 then (if r = 0 then 3 / 5 else 4 / 5)
    else (if r = 0 then -(4 / 5) else 3 / 5)

/-- Definitional formula for `witnessU`. -/
theorem witnessU_def (i : Fin 8) :
    witnessU i = Matrix.of fun r _ ↦
      if (i : ℕ) % 2 = 0 then (if r = 0 then 3 / 5 else 4 / 5)
      else (if r = 0 then -(4 / 5) else 3 / 5) := by rfl

/-- Entrywise evaluation of `witnessU`. -/
@[simp, grind =]
theorem witnessU_apply (i : Fin 8) (r : Fin 2) (c : Fin 1) :
    witnessU i r c =
      if (i : ℕ) % 2 = 0 then (if r = 0 then 3 / 5 else 4 / 5)
      else (if r = 0 then -(4 / 5) else 3 / 5) := by rfl

/-- Every local cluster basis `witnessU i` has orthonormal columns:
`(witnessU i)ᵀ * witnessU i = 1`. -/
theorem witnessU_orthonormal (i : Fin 8) : (witnessU i)ᵀ * witnessU i = 1 := by
  ext r c
  fin_cases r
  fin_cases c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, witnessU_apply, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply_eq]
  rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi | hi <;> simp [hi] <;> norm_num

/-- Every local cluster basis `witnessU i` satisfies `Matrix.IsUnitaryCols`. -/
theorem witnessU_isUnitaryCols (i : Fin 8) : (witnessU i).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact witnessU_orthonormal i

/-- Nonzero `1 × 1` far-field coupling matrix `σ_{i, j} = [[(i : ℝ) + (j : ℝ) + 1]]` for the
`b = 8` uniform BLR witness. -/
@[nolint defsWithUnderscore]
noncomputable def witnessCoupling (i j : Fin 8) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (i : ℝ) + (j : ℝ) + 1

/-- Definitional formula for `witnessCoupling`. -/
theorem witnessCoupling_def (i j : Fin 8) :
    witnessCoupling i j = Matrix.of fun _ _ ↦ (i : ℝ) + (j : ℝ) + 1 := by rfl

/-- Entrywise evaluation of `witnessCoupling`. -/
@[simp, grind =]
theorem witnessCoupling_apply (i j : Fin 8) (r c : Fin 1) :
    witnessCoupling i j r c = (i : ℝ) + (j : ℝ) + 1 := by rfl

/-- Explicit `16 × 16` real matrix (`8 × 8` blocks of size `2 × 2`) instantiating a 1D strongly
admissible uniform BLR matrix of shared far-field rank `k = 1`:
- diagonal blocks (`i = j`): full-rank `[[2, 1], [1, 3]]` (`det = 5`);
- adjacent neighbor blocks (`|i - j| = 1`): full-rank `[[1, 0], [0, 2]]` (`det = 2`);
- far-field blocks (`|i - j| ≥ 2`): nontrivial rank-1 outer products
  `witnessU i * witnessCoupling i j * (witnessU j)ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessBLRMatrix : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ :=
  Matrix.of fun (i, r) (j, c) ↦
    if i = j then (if r = c then (if r = 0 then 2 else 3) else 1)
    else if (oneDimNeighborGraph 8).Adj i j then
      (if r = c then (if r = 0 then 1 else 2) else 0)
    else (witnessU i * witnessCoupling i j * (witnessU j)ᵀ) r c

/-- Definitional formula for `witnessBLRMatrix`. -/
theorem witnessBLRMatrix_def :
    witnessBLRMatrix = Matrix.of fun (i, r) (j, c) ↦
      if i = j then (if r = c then (if r = 0 then 2 else 3) else 1)
      else if (oneDimNeighborGraph 8).Adj i j then
        (if r = c then (if r = 0 then 1 else 2) else 0)
      else (witnessU i * witnessCoupling i j * (witnessU j)ᵀ) r c := by rfl

/-- Entrywise evaluation of `witnessBLRMatrix`. -/
@[simp, grind =]
theorem witnessBLRMatrix_apply (i : Fin 8) (r : Fin 2) (j : Fin 8) (c : Fin 2) :
    witnessBLRMatrix (i, r) (j, c) =
      if i = j then (if r = c then (if r = 0 then 2 else 3) else 1)
      else if (oneDimNeighborGraph 8).Adj i j then
        (if r = c then (if r = 0 then 1 else 2) else 0)
      else (witnessU i * witnessCoupling i j * (witnessU j)ᵀ) r c := by rfl

/-- Diagonal `2 × 2` subblock of `witnessBLRMatrix` is `[[2, 1], [1, 3]]`. -/
theorem blockSubmatrix_witnessBLRMatrix_diag (i : Fin 8) :
    blockSubmatrix witnessBLRMatrix i i =
      Matrix.of fun r c ↦ if r = c then (if r = 0 then 2 else 3) else 1 := by
  ext r c
  simp only [blockSubmatrix_apply, witnessBLRMatrix_apply, ↓reduceIte, Matrix.of_apply]

/-- Adjacent off-diagonal `2 × 2` subblock of `witnessBLRMatrix` (`|i - j| = 1`) is
`[[1, 0], [0, 2]]`. -/
theorem blockSubmatrix_witnessBLRMatrix_adj {i j : Fin 8}
    (hij : (oneDimNeighborGraph 8).Adj i j) :
    blockSubmatrix witnessBLRMatrix i j =
      Matrix.of fun r c ↦ if r = c then (if r = 0 then 1 else 2) else 0 := by
  have hne : i ≠ j := (oneDimNeighborGraph 8).ne_of_adj hij
  ext r c
  simp only [blockSubmatrix_apply, witnessBLRMatrix_apply, hne, ↓reduceIte, hij, Matrix.of_apply]

/-- Far-field `2 × 2` subblock of `witnessBLRMatrix` (`j ∈ farField (oneDimNeighborGraph 8) i`)
equals `witnessU i * witnessCoupling i j * (witnessU j)ᵀ`. -/
theorem blockSubmatrix_witnessBLRMatrix_farField {i j : Fin 8}
    (hij : j ∈ farField (oneDimNeighborGraph 8) i) :
    blockSubmatrix witnessBLRMatrix i j =
      witnessU i * witnessCoupling i j * (witnessU j)ᵀ := by
  have hnot : j ∉ closedNeighbors (oneDimNeighborGraph 8) i :=
    (mem_farField_iff (oneDimNeighborGraph 8) i j).mp hij
  rw [mem_closedNeighbors_iff, not_or] at hnot
  ext r c
  simp only [blockSubmatrix_apply, witnessBLRMatrix_apply, Ne.symm hnot.1, ↓reduceIte, hnot.2]

/-- Multiplying a far-field subblock of `witnessBLRMatrix` on the right by `witnessU j` yields
`((i : ℝ) + (j : ℝ) + 1) • witnessU i`. -/
theorem blockSubmatrix_witnessBLRMatrix_mul_witnessU {i j : Fin 8}
    (hij : j ∈ farField (oneDimNeighborGraph 8) i) :
    blockSubmatrix witnessBLRMatrix i j * witnessU j =
      ((i : ℝ) + (j : ℝ) + 1) • witnessU i := by
  rw [blockSubmatrix_witnessBLRMatrix_farField hij, Matrix.mul_assoc, Matrix.mul_assoc,
    witnessU_orthonormal j, Matrix.mul_one]
  ext r c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  simp only [Matrix.mul_apply, witnessCoupling_apply, Fin.sum_univ_one, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- Exact far-field shared-basis projection and non-vanishing on `witnessBLRMatrix`: for every
`i, j` with `j ∈ farField (oneDimNeighborGraph 8) i`, the two-sided projection
`witnessU i * ((witnessU i)ᵀ * blockSubmatrix witnessBLRMatrix i j * witnessU j) * (witnessU j)ᵀ`
recovers `blockSubmatrix witnessBLRMatrix i j` and the block is nonzero. -/
theorem witnessBLR_farField_exact (i j : Fin 8)
    (hij : j ∈ farField (oneDimNeighborGraph 8) i) :
    witnessU i * ((witnessU i)ᵀ * blockSubmatrix witnessBLRMatrix i j * witnessU j) *
        (witnessU j)ᵀ = blockSubmatrix witnessBLRMatrix i j ∧
      blockSubmatrix witnessBLRMatrix i j ≠ 0 := by
  rw [blockSubmatrix_witnessBLRMatrix_farField hij]
  refine ⟨?_, ?_⟩
  · calc witnessU i *
          ((witnessU i)ᵀ * (witnessU i * witnessCoupling i j * (witnessU j)ᵀ) * witnessU j) *
          (witnessU j)ᵀ
        = witnessU i *
            (((witnessU i)ᵀ * witnessU i) * witnessCoupling i j *
              ((witnessU j)ᵀ * witnessU j)) * (witnessU j)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = witnessU i * (1 * witnessCoupling i j * 1) * (witnessU j)ᵀ := by
          rw [witnessU_orthonormal i, witnessU_orthonormal j]
      _ = witnessU i * witnessCoupling i j * (witnessU j)ᵀ := by
          simp only [Matrix.one_mul, Matrix.mul_one]
  · intro hzero
    have hmul : (witnessU i)ᵀ * (witnessU i * witnessCoupling i j * (witnessU j)ᵀ) *
        witnessU j = 0 := by
      rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    have hcoup : witnessCoupling i j = 0 := by
      calc witnessCoupling i j
          = 1 * witnessCoupling i j * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
        _ = ((witnessU i)ᵀ * witnessU i) * witnessCoupling i j *
              ((witnessU j)ᵀ * witnessU j) := by
            rw [witnessU_orthonormal i, witnessU_orthonormal j]
        _ = (witnessU i)ᵀ * (witnessU i * witnessCoupling i j * (witnessU j)ᵀ) *
              witnessU j := by
            simp only [Matrix.mul_assoc]
        _ = 0 := hmul
    have h00 : witnessCoupling i j 0 0 = 0 := by rw [hcoup, Matrix.zero_apply]
    rw [witnessCoupling_apply] at h00
    have hpos : (0 : ℝ) < (i : ℝ) + (j : ℝ) + 1 := by positivity
    exact hpos.ne' h00

/-- Every diagonal `2 × 2` near-field block of `witnessBLRMatrix` is full-rank with determinant
`5 ≠ 0`. -/
theorem witnessBLR_nearField_fullRank (i : Fin 8) :
    (blockSubmatrix witnessBLRMatrix i i).det = 5 ∧
      (blockSubmatrix witnessBLRMatrix i i).det ≠ 0 := by
  rw [blockSubmatrix_witnessBLRMatrix_diag i, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  norm_num

/-- Every adjacent `2 × 2` near-field block (`|i - j| = 1`) of `witnessBLRMatrix` is full-rank
with determinant `2 ≠ 0`. -/
theorem witnessBLR_adj_fullRank {i j : Fin 8} (hij : (oneDimNeighborGraph 8).Adj i j) :
    (blockSubmatrix witnessBLRMatrix i j).det = 2 ∧
      (blockSubmatrix witnessBLRMatrix i j).det ≠ 0 := by
  rw [blockSubmatrix_witnessBLRMatrix_adj hij, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  norm_num

/-- Every diagonal `2 × 2` block of `witnessBLRMatrix` has rank `2`, and `witnessBLRMatrix`
itself has rank at least `2 > 1` (so it is not globally rank-1). -/
theorem witnessBLR_nearField_rank_two_and_global_rank (i : Fin 8) :
    (blockSubmatrix witnessBLRMatrix i i).rank = 2 ∧ 1 < witnessBLRMatrix.rank := by
  have hunit : IsUnit (blockSubmatrix witnessBLRMatrix i i) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (witnessBLR_nearField_fullRank i).2)
  have hrank : (blockSubmatrix witnessBLRMatrix i i).rank = 2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ hunit
  have hle : (blockSubmatrix witnessBLRMatrix i i).rank ≤ witnessBLRMatrix.rank := by
    rw [blockSubmatrix_def]
    exact Matrix.rank_submatrix_le witnessBLRMatrix (Prod.mk i) (Prod.mk i)
  exact ⟨hrank, by omega⟩

/-- Explicit `UniformBLRFactors 8 2 1 ℝ` decomposition of `witnessBLRMatrix` using the
alternating nontrivial cluster bases `witnessU`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessBLRFactors : UniformBLRFactors 8 2 1 ℝ :=
  UniformBLRFactors.mk witnessU witnessU
    ((blockDiagMat witnessU)ᴴ * witnessBLRMatrix * blockDiagMat witnessU)
    (discrepancyMatrix (oneDimNeighborGraph 8) witnessBLRMatrix witnessU witnessU)

/-- Definitional formula for `witnessBLRFactors`. -/
theorem witnessBLRFactors_def :
    witnessBLRFactors =
      UniformBLRFactors.mk witnessU witnessU
        ((blockDiagMat witnessU)ᴴ * witnessBLRMatrix * blockDiagMat witnessU)
        (discrepancyMatrix (oneDimNeighborGraph 8) witnessBLRMatrix witnessU witnessU) := by rfl

/-- Left cluster basis of `witnessBLRFactors` is `witnessU`. -/
@[simp, grind =]
theorem witnessBLRFactors_U (i : Fin 8) : witnessBLRFactors.U i = witnessU i := by rfl

/-- Right cluster basis of `witnessBLRFactors` is `witnessU`. -/
@[simp, grind =]
theorem witnessBLRFactors_V (j : Fin 8) : witnessBLRFactors.V j = witnessU j := by rfl

/-- Exact uniform BLR reconstruction on `witnessBLRMatrix`:
`witnessBLRFactors.toMatrix = witnessBLRMatrix`, `(blockDiagMat witnessBLRFactors.U)ᴴ *
blockDiagMat witnessBLRFactors.U = 1`, and the discrepancy matrix vanishes on all far-field
blocks. -/
theorem witnessBLRFactors_toMatrix_eq :
    witnessBLRFactors.toMatrix = witnessBLRMatrix ∧
      (blockDiagMat witnessBLRFactors.U)ᴴ * blockDiagMat witnessBLRFactors.U = 1 ∧
      ∀ i j, j ∈ farField (oneDimNeighborGraph 8) i →
        blockSubmatrix witnessBLRFactors.B i j = 0 := by
  have hU : ∀ i, ∀ j ∈ farField (oneDimNeighborGraph 8) i,
      witnessU i * (witnessU i)ᴴ * blockSubmatrix witnessBLRMatrix i j =
        blockSubmatrix witnessBLRMatrix i j := by
    intro i j hij
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      blockSubmatrix_witnessBLRMatrix_farField hij]
    calc witnessU i * (witnessU i)ᵀ * (witnessU i * witnessCoupling i j * (witnessU j)ᵀ)
        = (witnessU i * ((witnessU i)ᵀ * witnessU i)) *
            witnessCoupling i j * (witnessU j)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (witnessU i * (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            witnessCoupling i j * (witnessU j)ᵀ := by
          rw [witnessU_orthonormal i]
      _ = witnessU i * witnessCoupling i j * (witnessU j)ᵀ := by
          simp only [Matrix.mul_one]
  have hV : ∀ i, ∀ j ∈ farField (oneDimNeighborGraph 8) i,
      blockSubmatrix witnessBLRMatrix i j * witnessU j * (witnessU j)ᴴ =
        blockSubmatrix witnessBLRMatrix i j := by
    intro i j hij
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      blockSubmatrix_witnessBLRMatrix_farField hij]
    calc witnessU i * witnessCoupling i j * (witnessU j)ᵀ * witnessU j * (witnessU j)ᵀ
        = witnessU i * witnessCoupling i j *
            ((witnessU j)ᵀ * witnessU j) * (witnessU j)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = witnessU i * witnessCoupling i j *
            (1 : Matrix (Fin 1) (Fin 1) ℝ) * (witnessU j)ᵀ := by
          rw [witnessU_orthonormal j]
      _ = witnessU i * witnessCoupling i j * (witnessU j)ᵀ := by
          simp only [Matrix.mul_one]
  obtain ⟨htoMat, hB⟩ := uniformBLR_reconstruction_eq
    (oneDimNeighborGraph 8) witnessBLRMatrix witnessU witnessU hU hV
  exact ⟨htoMat, conjTranspose_blockDiagMat_mul_self_of_isUnitaryCols witnessU_isUnitaryCols, hB⟩

/-- Far-field block-row and block-column stacks of `witnessBLRMatrix` each have rank at most
`1`, so `exists_uniformBLR_of_farField_rank_le` yields an orthonormal uniform BLR
factorization. -/
theorem witnessBLR_exists_uniformBLR :
    (∀ i, (farFieldRowBlocks (oneDimNeighborGraph 8) witnessBLRMatrix i).rank ≤ 1) ∧
      (∀ j, (farFieldColBlocks (oneDimNeighborGraph 8) witnessBLRMatrix j).rank ≤ 1) ∧
      ∃ F : UniformBLRFactors 8 2 1 ℝ,
        F.toMatrix = witnessBLRMatrix ∧
          (∀ i, (F.U i).IsUnitaryCols) ∧
          (∀ j, (F.V j).IsUnitaryCols) ∧
          (blockDiagMat F.U)ᴴ * blockDiagMat F.U = 1 ∧
          (∀ i j, j ∈ farField (oneDimNeighborGraph 8) i → blockSubmatrix F.B i j = 0) := by
  have hrow : ∀ i, (farFieldRowBlocks (oneDimNeighborGraph 8) witnessBLRMatrix i).rank ≤ 1 := by
    intro i
    let R : Matrix (Fin 1) (↥(farField (oneDimNeighborGraph 8) i) × Fin 2) ℝ :=
      Matrix.of fun r (j, c) ↦ (witnessCoupling i j.1 * (witnessU j.1)ᵀ) r c
    have hfac : farFieldRowBlocks (oneDimNeighborGraph 8) witnessBLRMatrix i = witnessU i * R := by
      ext r ⟨⟨j, hj⟩, c⟩
      rw [farFieldRowBlocks_apply, blockSubmatrix_witnessBLRMatrix_farField hj, Matrix.mul_assoc]
      rfl
    rw [hfac]
    exact (Matrix.rank_mul_le_left (witnessU i) R).trans
      (by simpa only [Fintype.card_fin] using (witnessU i).rank_le_card_width)
  have hcol : ∀ j, (farFieldColBlocks (oneDimNeighborGraph 8) witnessBLRMatrix j).rank ≤ 1 := by
    intro j
    let R : Matrix (Fin 1) (↥(farField (oneDimNeighborGraph 8) j) × Fin 2) ℝ :=
      Matrix.of fun r (i, c) ↦ ((witnessU i.1 * witnessCoupling i.1 j)ᵀ) r c
    have hfac : farFieldColBlocks (oneDimNeighborGraph 8) witnessBLRMatrix j = witnessU j * R := by
      ext r ⟨⟨i, hi⟩, c⟩
      have hj : j ∈ farField (oneDimNeighborGraph 8) i :=
        (mem_farField_symm (oneDimNeighborGraph 8) i j).mpr hi
      rw [farFieldColBlocks_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
        blockSubmatrix_witnessBLRMatrix_farField hj, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      rfl
    rw [hfac]
    exact (Matrix.rank_mul_le_left (witnessU j) R).trans
      (by simpa only [Fintype.card_fin] using (witnessU j).rank_le_card_width)
  exact ⟨hrow, hcol,
    exists_uniformBLR_of_farField_rank_le (oneDimNeighborGraph 8) witnessBLRMatrix (by decide)
      hrow hcol⟩

end UniformBLRWitness

/-! ### 2. Block Nullification, Tagging, Aspect Ratio, and Plücker Pipeline Witness -/

section TaggingAndPluckerWitness

private lemma succAbove_fin4_one : (Fin.succAbove (1 : Fin 4)) = ![0, 2, 3] := by
  ext i
  fin_cases i <;> decide

private lemma succAbove_fin4_two : (Fin.succAbove (2 : Fin 4)) = ![0, 1, 3] := by
  ext i
  fin_cases i <;> decide

/-- Explicit `16 × 7` block-nullification test matrix `Ω` tailored to block `2` of
`oneDimNeighborGraph 8`: its near-field block-rows `1, 2, 3` span columns `0..5` while its
far-field block-rows align column `6` with `witnessU j`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessBlockNullOmega : Matrix (Fin 8 × Fin 2) (Fin 7) ℝ :=
  Matrix.of fun (j, row) col ↦
    if j = 1 then (if (row : ℕ) = (col : ℕ) then 1 else 0)
    else if j = 2 then (if 2 + (row : ℕ) = (col : ℕ) then 1 else 0)
    else if j = 3 then (if 4 + (row : ℕ) = (col : ℕ) then 1 else 0)
    else if (col : ℕ) = 6 then witnessU j row 0
    else 0

/-- Definitional formula for `witnessBlockNullOmega`. -/
theorem witnessBlockNullOmega_def :
    witnessBlockNullOmega = Matrix.of fun (j, row) col ↦
      if j = 1 then (if (row : ℕ) = (col : ℕ) then 1 else 0)
      else if j = 2 then (if 2 + (row : ℕ) = (col : ℕ) then 1 else 0)
      else if j = 3 then (if 4 + (row : ℕ) = (col : ℕ) then 1 else 0)
      else if (col : ℕ) = 6 then witnessU j row 0
      else 0 := by rfl

/-- Entrywise evaluation of `witnessBlockNullOmega`. -/
@[simp, grind =]
theorem witnessBlockNullOmega_apply (j : Fin 8) (row : Fin 2) (col : Fin 7) :
    witnessBlockNullOmega (j, row) col =
      if j = 1 then (if (row : ℕ) = (col : ℕ) then 1 else 0)
      else if j = 2 then (if 2 + (row : ℕ) = (col : ℕ) then 1 else 0)
      else if j = 3 then (if 4 + (row : ℕ) = (col : ℕ) then 1 else 0)
      else if (col : ℕ) = 6 then witnessU j row 0
      else 0 := by rfl

/-- Block-nullification witness on `witnessBLRMatrix` at block `2`: `blockNullProjector`
annihilates all three full-rank near-field blocks `j ∈ {1, 2, 3}`, reduces the filtered row
sketch to `(37 * P₂ 6 0) • witnessU 2`, and extracts a rank-1 orthonormal basis `U₂` spanning
every far-field block `blockSubmatrix witnessBLRMatrix 2 j`. -/
theorem witnessBLR_blockNullification_witness :
    let G := oneDimNeighborGraph 8
    (neighborTestSubmatrix G witnessBlockNullOmega 2).rank + 1 ≤ 7 ∧
      ∀ hr : (neighborTestSubmatrix G witnessBlockNullOmega 2).rank + 1 ≤ 7,
        let P₂ := blockNullProjector G witnessBlockNullOmega 2 (Nat.le_add_left 1 _ |>.trans hr)
        (∀ j ∈ closedNeighbors G 2, rowBlock witnessBlockNullOmega j * P₂ = 0) ∧
          rowBlock (witnessBLRMatrix * witnessBlockNullOmega) 2 * P₂ =
            ∑ j ∈ farField G 2,
              blockSubmatrix witnessBLRMatrix 2 j * (rowBlock witnessBlockNullOmega j * P₂) ∧
          ∀ hkm : 1 ≤ 2,
            let U₂ := colBasis (rowBlock (witnessBLRMatrix * witnessBlockNullOmega) 2 * P₂) 1 hkm
            U₂ᴴ * U₂ = 1 ∧
              ∀ j ∈ farField G 2,
                U₂ * U₂ᴴ * blockSubmatrix witnessBLRMatrix 2 j =
                  blockSubmatrix witnessBLRMatrix 2 j := by
  intro G
  have hrank : (neighborTestSubmatrix G witnessBlockNullOmega 2).rank + 1 ≤ 7 :=
    rank_neighborTestSubmatrix_add_le_oneDim witnessBlockNullOmega 2 (by decide)
  refine ⟨hrank, fun hr ↦ ?_⟩
  intro P₂
  have hnear : ∀ j ∈ closedNeighbors G 2, rowBlock witnessBlockNullOmega j * P₂ = 0 := fun j hj ↦
    rowBlock_mul_blockNullProjector_eq_zero G witnessBlockNullOmega 2 hr hj
  have hfilt : rowBlock (witnessBLRMatrix * witnessBlockNullOmega) 2 * P₂ =
      ∑ j ∈ farField G 2,
        blockSubmatrix witnessBLRMatrix 2 j * (rowBlock witnessBlockNullOmega j * P₂) :=
    blockNullification_rowSketch_eq G witnessBLRMatrix witnessBlockNullOmega 2 hr
  refine ⟨hnear, hfilt, fun hkm ↦ ?_⟩
  have hp0 : P₂ 0 0 = 0 := by
    have h := congrFun (congrFun (hnear 1 (by decide)) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp1 : P₂ 1 0 = 0 := by
    have h := congrFun (congrFun (hnear 1 (by decide)) 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp2 : P₂ 2 0 = 0 := by
    have h := congrFun (congrFun (hnear 2 (by decide)) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp3 : P₂ 3 0 = 0 := by
    have h := congrFun (congrFun (hnear 2 (by decide)) 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp4 : P₂ 4 0 = 0 := by
    have h := congrFun (congrFun (hnear 3 (by decide)) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp5 : P₂ 5 0 = 0 := by
    have h := congrFun (congrFun (hnear 3 (by decide)) 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_seven] using h
  have hp6_sq : P₂ 6 0 * P₂ 6 0 = 1 := by
    have hunit := congrFun (congrFun (conjTranspose_blockNullProjector_mul_self
      G witnessBlockNullOmega 2 (Nat.le_add_left 1 _ |>.trans hr)) 0) 0
    change (P₂ᴴ * P₂) 0 0 = 1 at hunit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] at hunit
    rw [Fin.sum_univ_seven, hp0, hp1, hp2, hp3, hp4, hp5] at hunit
    linarith
  have hp6_ne : P₂ 6 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp6_sq
    norm_num at hp6_sq
  have hrow_far : ∀ j ∈ farField G 2,
      rowBlock witnessBlockNullOmega j * P₂ = P₂ 6 0 • witnessU j := by
    intro j hj
    have hj_not : j ∉ closedNeighbors G 2 := (mem_farField_iff G 2 j).mp hj
    rw [closedNeighbors_oneDim_eight_two] at hj_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
    ext row col
    obtain rfl : col = 0 := Subsingleton.elim col 0
    simp only [Matrix.mul_apply, rowBlock_apply, witnessBlockNullOmega_apply,
      hj_not.1, hj_not.2.1, hj_not.2.2, ↓reduceIte, Fin.sum_univ_seven, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul]
    rw [hp0, hp1, hp2, hp3, hp4, hp5]
    dsimp
    ring
  have hS₂ : rowBlock (witnessBLRMatrix * witnessBlockNullOmega) 2 * P₂ =
      (37 * P₂ 6 0) • witnessU 2 := by
    rw [hfilt]
    have hcongr : (∑ j ∈ farField G 2,
        blockSubmatrix witnessBLRMatrix 2 j * (rowBlock witnessBlockNullOmega j * P₂)) =
        ∑ j ∈ farField G 2, ((((2 : Fin 8) : ℝ) + (j : ℝ) + 1) * P₂ 6 0) • witnessU 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hrow_far j hj, Matrix.mul_smul, blockSubmatrix_witnessBLRMatrix_mul_witnessU hj,
        smul_smul, mul_comm (P₂ 6 0)]
    rw [hcongr, ← Finset.sum_smul, ← Finset.sum_mul, farField_oneDim_eight_two]
    congr 1
    simp only [Finset.mem_insert, Fin.isValue, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have hS₂_rank : (rowBlock (witnessBLRMatrix * witnessBlockNullOmega) 2 * P₂).rank ≤ 1 := by
    rw [hS₂]
    exact Matrix.rank_le_width _
  refine blockNullification_colBasis_proj_mul_of_sketch_range G witnessBLRMatrix
    witnessBlockNullOmega 2 (Nat.le_add_left 1 _ |>.trans hr) hS₂_rank hkm fun j hj ↦ ?_
  have hα : (37 : ℝ) * P₂ 6 0 ≠ 0 := mul_ne_zero (by norm_num) hp6_ne
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, blockSubmatrix_witnessBLRMatrix_farField hj, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]
  let v := (witnessCoupling 2 j * (witnessU j)ᵀ) *ᵥ x
  refine ⟨(37 * P₂ 6 0)⁻¹ • v, ?_⟩
  rw [Matrix.mulVecLin_apply, hS₂, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hα, one_smul, Matrix.mulVec_mulVec]

/-- Explicit full-rank `8 × 4` Vandermonde tagging matrix `witnessTagMatrix i c = (i : ℝ) ^ c`
over `ℝ`. -/
@[nolint defsWithUnderscore]
def witnessTagMatrix : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of fun i c ↦ (i : ℝ) ^ (c : ℕ)

/-- Definitional formula for `witnessTagMatrix`. -/
theorem witnessTagMatrix_def :
    witnessTagMatrix = Matrix.of fun (i : Fin 8) (c : Fin 4) ↦ (i : ℝ) ^ (c : ℕ) := by rfl

/-- Entrywise evaluation of `witnessTagMatrix`. -/
@[simp, grind =]
theorem witnessTagMatrix_apply (i : Fin 8) (c : Fin 4) :
    witnessTagMatrix i c = (i : ℝ) ^ (c : ℕ) := by rfl

/-- `witnessTagMatrix` has full column rank (`LinearIndependent ℝ witnessTagMatrix.col`). -/
theorem linearIndependent_witnessTagMatrix_col : LinearIndependent ℝ witnessTagMatrix.col := by
  rw [Fintype.linearIndependent_iff]
  intro a ha c
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  have h3 := congrFun ha 3
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
    Fin.sum_univ_four, witnessTagMatrix_apply, Fin.isValue, Fin.val_zero, CharP.cast_eq_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_one, Pi.zero_apply] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  fin_cases c <;> (dsimp; linarith)

/-- Alternating-cofactor null-space tagging vector
`z = cofactorNullVec (witnessTagMatrix.submatrix ![1, 2, 3] id)` for block `2` of
`oneDimNeighborGraph 8`. -/
@[nolint defsWithUnderscore]
def witnessTagNullVec : Fin 4 → ℝ :=
  cofactorNullVec (witnessTagMatrix.submatrix ![1, 2, 3] id)

/-- Definitional formula for `witnessTagNullVec`. -/
theorem witnessTagNullVec_def :
    witnessTagNullVec = cofactorNullVec (witnessTagMatrix.submatrix ![1, 2, 3] id) := by rfl

/-- Explicit coordinates `witnessTagNullVec = ![12, -22, 12, -2]`. -/
@[simp, grind =]
theorem witnessTagNullVec_eq : witnessTagNullVec = ![12, -22, 12, -2] := by
  have hsub : ∀ f : Fin 3 → Fin 4,
      ((witnessTagMatrix.submatrix ![1, 2, 3] id).submatrix id f) =
        Matrix.of fun r c ↦ witnessTagMatrix (![1, 2, 3] r) (f c) := fun _ ↦ rfl
  have hz0 : witnessTagNullVec 0 = 12 := by
    rw [witnessTagNullVec_def, cofactorNullVec_apply, Fin.succAbove_zero, hsub,
      Matrix.det_fin_three]
    simp [witnessTagMatrix_apply]
    norm_num
  have hz1 : witnessTagNullVec 1 = -22 := by
    rw [witnessTagNullVec_def, cofactorNullVec_apply, succAbove_fin4_one, hsub,
      Matrix.det_fin_three]
    simp [witnessTagMatrix_apply]
    norm_num
  have hz2 : witnessTagNullVec 2 = 12 := by
    rw [witnessTagNullVec_def, cofactorNullVec_apply, succAbove_fin4_two, hsub,
      Matrix.det_fin_three]
    simp [witnessTagMatrix_apply]
    norm_num
  have hz3 : witnessTagNullVec 3 = -2 := by
    rw [witnessTagNullVec_def, cofactorNullVec_apply,
      show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last, hsub, Matrix.det_fin_three]
    simp [witnessTagMatrix_apply]
    norm_num
  funext c
  fin_cases c <;> simp [hz0, hz1, hz2, hz3]

/-- `witnessTagNullVec` is nonzero. -/
theorem witnessTagNullVec_ne_zero : witnessTagNullVec ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  rw [witnessTagNullVec_eq] at hval
  norm_num at hval

/-- `witnessTagNullVec` annihilates the near-field tagging submatrix
`taggingSubmatrix (oneDimNeighborGraph 8) witnessTagMatrix 2`. -/
theorem taggingSubmatrix_witnessTagMatrix_mulVec_eq_zero :
    taggingSubmatrix (oneDimNeighborGraph 8) witnessTagMatrix 2 *ᵥ witnessTagNullVec = 0 := by
  refine taggingSubmatrix_mulVec_cofactorNullVec_eq_zero
    (oneDimNeighborGraph 8) witnessTagMatrix 2 ![1, 2, 3] fun q hq ↦ ?_
  rw [closedNeighbors_oneDim_eight_two] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Explicit values of `projectedTags witnessTagMatrix witnessTagNullVec` on the far-field
`{0, 4, 5, 6, 7}` of block `2` (respectively `12, -12, -48, -120, -240`), all nonzero. -/
theorem witnessTagMatrix_farField_projectedTags (j : Fin 8)
    (hj : j ∈ farField (oneDimNeighborGraph 8) 2) :
    projectedTags witnessTagMatrix witnessTagNullVec j ≠ 0 := by
  rw [farField_oneDim_eight_two] at hj
  rw [projectedTags_def, witnessTagNullVec_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, witnessTagMatrix_apply]
    norm_num

/-- The far-field projected-tag aspect ratio of `witnessTagMatrix` and `witnessTagNullVec` at
block `2` satisfies `1 ≤ aspectRatio` (with `maxFarFieldTag = 240`, `minFarFieldTag = 12`, and
`aspectRatio = 20`). -/
theorem one_le_aspectRatio_witnessTagMatrix (hF : (farField (oneDimNeighborGraph 8) 2).Nonempty) :
    1 ≤ aspectRatio (oneDimNeighborGraph 8) witnessTagMatrix witnessTagNullVec 2 hF :=
  one_le_aspectRatio (oneDimNeighborGraph 8) witnessTagMatrix witnessTagNullVec 2 hF
    witnessTagMatrix_farField_projectedTags

/-- Near-field annihilation and far-field basis recovery on `witnessBLRMatrix` via
`tagging_rowSketch_eq`: on block-row `2`, `witnessTagNullVec` zeroes all three full-rank
near-field blocks `q ∈ {1, 2, 3}` in `extendedTestMatrix`, reduces the weighted row sketch of
`witnessBLRMatrix` to `(-3912 : ℝ) • witnessU 2`, and recovers an orthonormal rank-1 basis
`U₂` projecting onto every far-field block `blockSubmatrix witnessBLRMatrix 2 q`. -/
theorem witnessTagging_rowSketch_annihilates_nearField :
    let G := oneDimNeighborGraph 8
    (∀ q ∈ closedNeighbors G 2,
      ∑ c : Fin 4,
        witnessTagNullVec c • rowBlock (extendedTestMatrix witnessTagMatrix witnessU c) q = 0) ∧
      (∑ c : Fin 4,
        witnessTagNullVec c •
          rowBlock (witnessBLRMatrix * extendedTestMatrix witnessTagMatrix witnessU c) 2) =
        ∑ q ∈ farField G 2,
          (∑ c : Fin 4, witnessTagMatrix q c * witnessTagNullVec c) •
            (blockSubmatrix witnessBLRMatrix 2 q * witnessU q) ∧
      ∀ hkm : 1 ≤ 2,
        let U₂ := colBasis
          (∑ c : Fin 4,
            witnessTagNullVec c •
              rowBlock (witnessBLRMatrix * extendedTestMatrix witnessTagMatrix witnessU c) 2)
          1 hkm
        U₂ᴴ * U₂ = 1 ∧
          ∀ q ∈ farField G 2,
            U₂ * U₂ᴴ * blockSubmatrix witnessBLRMatrix 2 q =
              blockSubmatrix witnessBLRMatrix 2 q := by
  intro G
  have hz : taggingSubmatrix G witnessTagMatrix 2 *ᵥ witnessTagNullVec = 0 :=
    taggingSubmatrix_witnessTagMatrix_mulVec_eq_zero
  have hnear : ∀ q ∈ closedNeighbors G 2,
      ∑ c : Fin 4,
        witnessTagNullVec c • rowBlock (extendedTestMatrix witnessTagMatrix witnessU c) q = 0 :=
    fun q hq ↦ (sum_smul_extendedTestMatrix_eq_zero_of_mem_closedNeighbors
      G witnessTagMatrix witnessU hz hq).2
  have hfilt := tagging_rowSketch_eq G witnessTagMatrix witnessBLRMatrix witnessU hz
  refine ⟨hnear, hfilt, fun hkm ↦ ?_⟩
  have hS₂ : (∑ c : Fin 4,
      witnessTagNullVec c •
        rowBlock (witnessBLRMatrix * extendedTestMatrix witnessTagMatrix witnessU c) 2) =
      (-3912 : ℝ) • witnessU 2 := by
    rw [hfilt]
    have hcongr : (∑ q ∈ farField G 2,
        (∑ c : Fin 4, witnessTagMatrix q c * witnessTagNullVec c) •
          (blockSubmatrix witnessBLRMatrix 2 q * witnessU q)) =
        ∑ q ∈ farField G 2,
          ((∑ c : Fin 4, witnessTagMatrix q c * witnessTagNullVec c) *
            (((2 : Fin 8) : ℝ) + (q : ℝ) + 1)) • witnessU 2 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [blockSubmatrix_witnessBLRMatrix_mul_witnessU hq, smul_smul]
    rw [hcongr, ← Finset.sum_smul, farField_oneDim_eight_two, witnessTagNullVec_eq]
    congr 1
    simp only [Finset.mem_insert, Fin.isValue, Fin.reduceEq, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Fin.sum_univ_four,
      witnessTagMatrix_apply]
    norm_num
  have hS₂_rank : (∑ c : Fin 4,
      witnessTagNullVec c •
        rowBlock (witnessBLRMatrix * extendedTestMatrix witnessTagMatrix witnessU c) 2).rank ≤
      1 := by
    rw [hS₂]
    exact Matrix.rank_le_width _
  refine tagging_colBasis_proj_mul_of_sketch_range G witnessTagMatrix witnessBLRMatrix witnessU
    witnessTagNullVec 2 hS₂_rank hkm fun q hq ↦ ?_
  rintro _ ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, blockSubmatrix_witnessBLRMatrix_farField hq, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]
  let v := (witnessCoupling 2 q * (witnessU q)ᵀ) *ᵥ x
  refine ⟨(-3912 : ℝ)⁻¹ • v, ?_⟩
  rw [Matrix.mulVecLin_apply, hS₂, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    Matrix.mulVec_mulVec]
  norm_num

/-- Grassmannian Plücker point and quadratic Plücker relation instantiation on
`witnessTagMatrix`: the Plücker point in `Projectivization ℝ (Set.powersetCard (Fin 8) 4 → ℝ)`
is represented by `TauCeti.plucker witnessTagMatrixᵀ`, every quadratic Plücker relation
`pluckerQuadric` vanishes at `TauCeti.plucker witnessTagMatrixᵀ`, and the far-field projected
tags satisfy the explicit 5-term quadratic Plücker identity for `![1, 2, 3]` and
`![0, 4, 5, 6, 7]`. -/
theorem witnessTagging_plucker_relations :
    let hT := linearIndependent_witnessTagMatrix_col
    let B : Fin 5 → Fin 8 := ![0, 4, 5, 6, 7]
    taggingPluckerPoint witnessTagMatrix hT =
      Projectivization.mk ℝ (TauCeti.plucker witnessTagMatrixᵀ)
        ((TauCeti.plucker_ne_zero_iff witnessTagMatrixᵀ).2 hT) ∧
      (∀ (A : Fin 3 → Fin 8) (C : Fin 5 → Fin 8),
        MvPolynomial.aeval (TauCeti.plucker witnessTagMatrixᵀ)
          (Module.Grassmannian.pluckerQuadric ℝ A C) = 0) ∧
      ∑ r : Fin 5, (-1) ^ (r : ℕ) *
        (witnessTagMatrixᵀ).pluckerMinor (Fin.snoc ![1, 2, 3] (B r)) *
        (witnessTagMatrixᵀ).pluckerMinor (B ∘ r.succAbove) = 0 :=
  ⟨taggingPluckerPoint_eq_mk witnessTagMatrix linearIndependent_witnessTagMatrix_col,
    aeval_tagging_pluckerQuadric witnessTagMatrix,
    sum_pluckerMinor_pluckerQuadric witnessTagMatrix ![1, 2, 3] ![0, 4, 5, 6, 7]⟩

end TaggingAndPluckerWitness

/-! ### 3. Compiled Source Erratum 1 Counterexample and Repaired Verification -/

section ErratumOne

/-- Unsigned column-deletion minor formula for an `s × (s + 1)` matrix `M` over a commutative
ring `R`, mapping column index `c` to `(M.submatrix id c.succAbove).det` without alternating
cofactor signs. -/
@[nolint defsWithUnderscore]
def unsignedCofactorNullVec {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) : Fin (s + 1) → R :=
  fun c ↦ (M.submatrix id c.succAbove).det

/-- Definitional formula for `unsignedCofactorNullVec`. -/
theorem unsignedCofactorNullVec_def {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) :
    unsignedCofactorNullVec M = fun c ↦ (M.submatrix id c.succAbove).det := by rfl

/-- Entrywise evaluation of `unsignedCofactorNullVec`. -/
@[simp, grind =]
theorem unsignedCofactorNullVec_apply {s : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin s) (Fin (s + 1)) R) (c : Fin (s + 1)) :
    unsignedCofactorNullVec M c = (M.submatrix id c.succAbove).det := by rfl

/-- Explicit full-rank `8 × 4` real tagging matrix refuting the unsigned Cramer-rule null-space
formula and row-ordering determinant identity:
- row `0` is `[0, 1, 0, 0]`,
- rows `1, 2, 3` (neighbor submatrix of block `2`) are `[1, 1, 0, 0]`, `[0, 0, 1, 0]`,
  `[0, 0, 0, 1]`,
- rows `4, 5, 6, 7` are `[0, 1, 0, 0]`. -/
@[nolint defsWithUnderscore]
def erratumTagMatrix : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of fun
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 3 => 1
    | 4, 1 => 1
    | 5, 1 => 1
    | 6, 1 => 1
    | 7, 1 => 1
    | _, _ => 0

/-- Definitional formula for `erratumTagMatrix`. -/
theorem erratumTagMatrix_def :
    erratumTagMatrix = Matrix.of fun
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 1
      | 2, 2 => 1
      | 3, 3 => 1
      | 4, 1 => 1
      | 5, 1 => 1
      | 6, 1 => 1
      | 7, 1 => 1
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `erratumTagMatrix`. -/
@[simp, grind =]
theorem erratumTagMatrix_apply (i : Fin 8) (c : Fin 4) :
    erratumTagMatrix i c =
      (match i, c with
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 1
      | 2, 2 => 1
      | 3, 3 => 1
      | 4, 1 => 1
      | 5, 1 => 1
      | 6, 1 => 1
      | 7, 1 => 1
      | _, _ => 0) := by rfl

/-- `erratumTagMatrix` has full column rank (`LinearIndependent ℝ erratumTagMatrix.col`). -/
theorem linearIndependent_erratumTagMatrix_col : LinearIndependent ℝ erratumTagMatrix.col := by
  rw [Fintype.linearIndependent_iff]
  intro a ha c
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  have h3 := congrFun ha 3
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
    Fin.sum_univ_four, erratumTagMatrix_apply, Pi.zero_apply] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  fin_cases c <;> (dsimp; linarith)

/-- Complete counterexample and repaired verification for the Cramer-rule null-space vector and
`4 × 4` determinant identity on `M := erratumTagMatrix.submatrix ![1, 2, 3] id`:
1. `unsignedCofactorNullVec M = ![1, 1, 0, 0]`,
2. `(M *ᵥ unsignedCofactorNullVec M) 0 = 2 ≠ 0` (so `unsignedCofactorNullVec M ∉ ker(M)`),
3. `(erratumTagMatrix *ᵥ unsignedCofactorNullVec M) 0 ≠
   (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det`,
4. the repaired alternating-cofactor vector `cofactorNullVec M = ![1, -1, 0, 0]` satisfies
   `M *ᵥ cofactorNullVec M = 0` and `(erratumTagMatrix *ᵥ cofactorNullVec M) 0 =
   (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det`, and
5. placing the last row `erratumTagMatrix 7` at the bottom of the `4 × 4` matrix yields
   `(Matrix.of (Fin.snoc M (erratumTagMatrix 7))).det = 1` whereas
   `(erratumTagMatrix *ᵥ cofactorNullVec M) 7 = -1`, exhibiting the `(-1)^3 = -1` sign factor. -/
theorem erratum1_cramers_rule_and_4by4_counterexample :
    let M := erratumTagMatrix.submatrix ![1, 2, 3] id
    unsignedCofactorNullVec M = ![1, 1, 0, 0] ∧
      ((M *ᵥ unsignedCofactorNullVec M) 0 = 2 ∧ (M *ᵥ unsignedCofactorNullVec M) 0 ≠ 0) ∧
      (erratumTagMatrix *ᵥ unsignedCofactorNullVec M) 0 ≠
        (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det ∧
      (cofactorNullVec M = ![1, -1, 0, 0] ∧
        M *ᵥ cofactorNullVec M = 0 ∧
        (erratumTagMatrix *ᵥ cofactorNullVec M) 0 =
          (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det) ∧
      ((Matrix.of (Fin.snoc M (erratumTagMatrix 7))).det = 1 ∧
        (erratumTagMatrix *ᵥ cofactorNullVec M) 7 = -1) := by
  intro M
  have hsub : ∀ f : Fin 3 → Fin 4,
      (M.submatrix id f) = Matrix.of fun r c ↦ erratumTagMatrix (![1, 2, 3] r) (f c) :=
    fun _ ↦ rfl
  have hm0 : (M.submatrix id (Fin.succAbove 0)).det = 1 := by
    rw [Fin.succAbove_zero, hsub, Matrix.det_fin_three]
    simp [erratumTagMatrix_apply]
  have hm1 : (M.submatrix id (Fin.succAbove 1)).det = 1 := by
    rw [succAbove_fin4_one, hsub, Matrix.det_fin_three]
    simp [erratumTagMatrix_apply]
  have hm2 : (M.submatrix id (Fin.succAbove 2)).det = 0 := by
    rw [succAbove_fin4_two, hsub, Matrix.det_fin_three]
    simp [erratumTagMatrix_apply]
  have hm3 : (M.submatrix id (Fin.succAbove 3)).det = 0 := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last, hsub, Matrix.det_fin_three]
    simp [erratumTagMatrix_apply]
  have hunsign : unsignedCofactorNullVec M = ![1, 1, 0, 0] := by
    funext c
    fin_cases c
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  have hcof : cofactorNullVec M = ![1, -1, 0, 0] := by
    funext c
    fin_cases c
    · rw [cofactorNullVec_apply]
      change (-1 : ℝ) ^ 0 * (M.submatrix id (Fin.succAbove 0)).det = 1
      rw [hm0]; norm_num
    · rw [cofactorNullVec_apply]
      change (-1 : ℝ) ^ 1 * (M.submatrix id (Fin.succAbove 1)).det = -1
      rw [hm1]; norm_num
    · rw [cofactorNullVec_apply]
      change (-1 : ℝ) ^ 2 * (M.submatrix id (Fin.succAbove 2)).det = 0
      rw [hm2]; norm_num
    · rw [cofactorNullVec_apply]
      change (-1 : ℝ) ^ 3 * (M.submatrix id (Fin.succAbove 3)).det = 0
      rw [hm3]; norm_num
  have hM0 : (M *ᵥ unsignedCofactorNullVec M) 0 = 2 := by
    rw [hunsign]
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.submatrix_apply, id_eq,
      Fin.isValue, Matrix.cons_val_zero, erratumTagMatrix_apply]
    norm_num
  have hdet_top : (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det = -1 := by
    rw [← dotProduct_cofactorNullVec_eq_det, hcof, dotProduct, Fin.sum_univ_four]
    simp [erratumTagMatrix_apply]
  have hT0_unsign : (erratumTagMatrix *ᵥ unsignedCofactorNullVec M) 0 = 1 := by
    rw [hunsign, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [erratumTagMatrix_apply]
  have hT0_cof : (erratumTagMatrix *ᵥ cofactorNullVec M) 0 = -1 := by
    rw [hcof, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [erratumTagMatrix_apply]
  have hdet_bot : (Matrix.of (Fin.snoc M (erratumTagMatrix 7))).det = 1 := by
    rw [det_snoc_fin_three, hcof, dotProduct, Fin.sum_univ_four]
    simp [erratumTagMatrix_apply]
  have hT7_cof : (erratumTagMatrix *ᵥ cofactorNullVec M) 7 = -1 := by
    rw [hcof, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [erratumTagMatrix_apply]
  refine ⟨hunsign, ⟨hM0, by rw [hM0]; norm_num⟩, ?_,
    ⟨hcof, mulVec_cofactorNullVec M, hT0_cof.trans hdet_top.symm⟩, ⟨hdet_bot, hT7_cof⟩⟩
  rw [hT0_unsign, hdet_top]
  norm_num

end ErratumOne

/-! ### 4. Compiled Source Erratum 2 Complexity Counterexample and Verification -/

section ErratumTwo

/-- Concrete counterexample and general strict inequality for the basis-construction matvec
count in the tagging complexity analysis: at `d = 1` and `r = 1`, `taggingBasisMatvecs 1 1 = 8`,
whereas `2 * 3 ^ (1 + 1) * 1 = 18` (`8 ≠ 18`), and
`taggingBasisMatvecs d r < 2 * 3 ^ (d + 1) * r` holds for all `d` and all `0 < r`. -/
theorem tagging_complexity_exponent_counterexample :
    taggingBasisMatvecs 1 1 = 8 ∧
      2 * 3 ^ (1 + 1) * 1 = 18 ∧
      taggingBasisMatvecs 1 1 ≠ 2 * 3 ^ (1 + 1) * 1 ∧
      ∀ d r : ℕ, 0 < r → taggingBasisMatvecs d r < 2 * 3 ^ (d + 1) * r := by
  rw [taggingBasisMatvecs_def]
  exact ⟨rfl, rfl, by decide, taggingBasisMatvecs_lt_paper_claimed⟩

/-- Total matvec counterexample at the witness parameters `d = 1, m = 2, r = 1, k = 1, b = 8`:
`taggingTotalMatvecs 1 2 1 1 8 = 22` whereas `2 * 3 ^ (1 + 1) * 1 + 3 ^ 1 * 2 + 1 * 8 = 32`
(`22 ≠ 32`), and strict inequality holds for all `d, m, r, k, b` with `0 < r`. -/
theorem tagging_total_complexity_exponent_counterexample :
    taggingTotalMatvecs 1 2 1 1 8 = 22 ∧
      2 * 3 ^ (1 + 1) * 1 + 3 ^ 1 * 2 + 1 * 8 = 32 ∧
      taggingTotalMatvecs 1 2 1 1 8 ≠ 2 * 3 ^ (1 + 1) * 1 + 3 ^ 1 * 2 + 1 * 8 ∧
      ∀ d m r k b : ℕ, 0 < r →
        taggingTotalMatvecs d m r k b < 2 * 3 ^ (d + 1) * r + 3 ^ d * m + k * b := by
  rw [taggingTotalMatvecs_def]
  exact ⟨rfl, rfl, by decide, taggingTotalMatvecs_lt_paper_claimed⟩

end ErratumTwo

end Papers.arxiv_2501_05528
