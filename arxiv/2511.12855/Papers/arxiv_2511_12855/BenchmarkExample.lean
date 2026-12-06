module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12855.ProjectorSchemes
public import Papers.arxiv_2511_12855.PseudoinverseScheme

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 2 Benchmark Matrix Example and Non-Vacuity Witnesses

This module formalizes Section 2 ("Example") of Marc Stromberg, *Compact Schemes for $A^+B$,
$A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`), together with non-vacuity witnesses over both
$\mathbb{R}$ and $\mathbb{C}$ under standard Lean axioms:

1. **Real $5 \times 7$ rank-4 benchmark (`benchmarkMatrixA`)**:
   - Exact $PA = LU$ factorization (`benchmarkPerm_mul_benchmarkMatrixA_eq`) with row permutation
     $(0, 1, 2, 3, 4) \mapsto (1, 3, 2, 0, 4)$, lower-trapezoidal $5 \times 4$ factor
     `benchmarkL` of rank $4$, and row-echelon $4 \times 7$ factor `benchmarkU` of rank $4$ with
     pivot columns $(0, 1, 2, 4)$.
   - Exact rational Moore–Penrose pseudoinverse `benchmarkPinv` (`benchmarkMatrixA_pinv_eq`)
     verified via the four Moore–Penrose axioms.
   - End-to-end verification of the three compact in-place schemes on `benchmarkMatrixA`:
     `compactPinvMul` on $B = I_5$ yields `benchmarkPinv`, `compactPinvSelfMul` on $B = A^+$
     yields $A^+ A A^+ = A^+$, and `compactSelfPinvMul` on $B = A$ yields $A A^+ A = A$.
2. **Complex $3 \times 4$ rank-2 non-vacuity witness (`complexBenchmarkMatrix`)**:
   - Joint verification on a genuinely non-real rank-deficient complex matrix (`rank = 2 < 3`)
     that all three compact schemes (`compactPinvMul`, `compactPinvSelfMul`, `compactSelfPinvMul`)
     agree identically with $A^+ B$, $A^+ A B$, and $A A^+ B$.

## Main declarations

- `Papers.«arxiv-2511.12855».benchmarkMatrixA`, `Papers.«arxiv-2511.12855».benchmarkPerm`,
  `Papers.«arxiv-2511.12855».benchmarkL`, `Papers.«arxiv-2511.12855».benchmarkU`,
  `Papers.«arxiv-2511.12855».benchmarkPinv`: exact Section 2 matrices and row permutation.
- `Papers.«arxiv-2511.12855».benchmarkPerm_mul_benchmarkMatrixA_eq`,
  `Papers.«arxiv-2511.12855».rank_benchmarkMatrixA`,
  `Papers.«arxiv-2511.12855».benchmarkMatrixA_pinv_eq`,
  `Papers.«arxiv-2511.12855».benchmark_compactPinvMul_id`,
  `Papers.«arxiv-2511.12855».benchmark_compactPinvSelfMul_pinv`,
  `Papers.«arxiv-2511.12855».benchmark_compactSelfPinvMul_self`: exact verification of all
  Section 2 identities.
- `Papers.«arxiv-2511.12855».complexBenchmarkMatrix`,
  `Papers.«arxiv-2511.12855».exists_complex_rank_deficient_witness`: non-vacuity witness for a
  non-real rank-2 matrix in $\mathbb{C}^{3 \times 4}$.

## Source correspondence

- Section 2 ("Example", `compact.tex`, lines 400–438):
  - $5 \times 7$ matrix $A_{5 \times 7}$ (`compact.tex`, lines 403–407): `benchmarkMatrixA`.
  - Row permutation $(0, 1, 2, 3, 4) \to (1, 3, 2, 0, 4)$ and factors $L, U$
    (`compact.tex`, lines 411–425): `benchmarkPerm`, `benchmarkL`, `benchmarkU`,
    `benchmarkPerm_mul_benchmarkMatrixA_eq`.
  - Moore–Penrose pseudoinverse $A^+$ (`compact.tex`, lines 428–434): `benchmarkPinv`,
    `benchmarkMatrixA_pinv_eq`.
  - Compact schemes 1.1, 1.2, and 1.3 evaluated at $B = I_5$, $B = A^+$, and $B = A$
    (`compact.tex`, lines 426–437): `benchmark_compactPinvMul_id`,
    `benchmark_compactPinvSelfMul_pinv`, `benchmark_compactSelfPinvMul_self`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12855

/-! ### 1. Section 2 Real $5 \times 7$ Rank-4 Matrix and Exact Factors -/

/-- The $5 \times 7$ integer matrix $A_{5 \times 7}$ from Section 2 (`compact.tex`, lines 403–407).
-/
@[nolint defsWithUnderscore]
def benchmarkMatrixA : Matrix (Fin 5) (Fin 7) ℝ :=
  !![1, 2, 3, 4, 5, 6, 7;
     7, 6, 5, 4, 3, 2, 1;
     1, 2, 3, 4, 3, 2, 1;
     1, 7, 1, 7, 1, 7, 1;
     7, 1, 7, 1, 7, 1, 7]

/-- Definitional unfolding of `benchmarkMatrixA`. -/
theorem benchmarkMatrixA_def : benchmarkMatrixA =
    !![1, 2, 3, 4, 5, 6, 7;
       7, 6, 5, 4, 3, 2, 1;
       1, 2, 3, 4, 3, 2, 1;
       1, 7, 1, 7, 1, 7, 1;
       7, 1, 7, 1, 7, 1, 7] := by rfl

/-- The row permutation $(0, 1, 2, 3, 4) \mapsto (1, 3, 2, 0, 4)$ from Section 2
(`compact.tex`, line 425). -/
@[nolint defsWithUnderscore]
def benchmarkPerm : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 0
    | 4 => 4
  invFun
    | 0 => 3
    | 1 => 0
    | 2 => 2
    | 3 => 1
    | 4 => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `benchmarkPerm`. -/
theorem benchmarkPerm_apply (i : Fin 5) :
    benchmarkPerm i = match i with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0 | 4 => 4 := by
  fin_cases i <;> rfl

/-- Evaluation of `benchmarkPerm.symm`. -/
theorem benchmarkPerm_symm_apply (i : Fin 5) :
    benchmarkPerm.symm i = match i with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 4 := by
  fin_cases i <;> rfl

/-- Exact rational $5 \times 4$ lower-trapezoidal factor $L$ of `benchmarkMatrixA`
(`compact.tex`, lines 411–415). -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkL : Matrix (Fin 5) (Fin 4) ℝ :=
  !![7, 0,      0,       0;
     1, 43 / 7, 0,       0;
     1, 8 / 7,  96 / 43, 0;
     1, 8 / 7,  96 / 43, 2;
     7, -5,     96 / 43, 2]

/-- Definitional unfolding of `benchmarkL`. -/
theorem benchmarkL_def : benchmarkL =
    !![7, 0,      0,       0;
       1, 43 / 7, 0,       0;
       1, 8 / 7,  96 / 43, 0;
       1, 8 / 7,  96 / 43, 2;
       7, -5,     96 / 43, 2] := by rfl

/-- Exact rational $4 \times 7$ row-echelon factor $U$ of `benchmarkMatrixA`
(`compact.tex`, lines 420–423). -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkU : Matrix (Fin 4) (Fin 7) ℝ :=
  !![1, 6 / 7, 5 / 7,  4 / 7,   3 / 7,   2 / 7,   1 / 7;
     0, 1,     2 / 43, 45 / 43, 4 / 43,  47 / 43, 6 / 43;
     0, 0,     1,      1,       53 / 48, 5 / 24,  5 / 16;
     0, 0,     0,      0,       1,       2,       3]

/-- Definitional unfolding of `benchmarkU`. -/
theorem benchmarkU_def : benchmarkU =
    !![1, 6 / 7, 5 / 7,  4 / 7,   3 / 7,   2 / 7,   1 / 7;
       0, 1,     2 / 43, 45 / 43, 4 / 43,  47 / 43, 6 / 43;
       0, 0,     1,      1,       53 / 48, 5 / 24,  5 / 16;
       0, 0,     0,      0,       1,       2,       3] := by rfl

/-- Exact rational $7 \times 5$ Moore–Penrose pseudoinverse $A^+$ of `benchmarkMatrixA`
(`compact.tex`, lines 428–434). -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkPinv : Matrix (Fin 7) (Fin 5) ℝ :=
  !![-107 / 4480,  373 / 4480, -3 / 20,  11 / 640,  27 / 640;
     -3 / 280,     17 / 280,   -1 / 10,  7 / 120,  -1 / 120;
     -143 / 4480,  17 / 4480,   3 / 20, -83 / 1920, 29 / 1920;
     -3 / 160,    -3 / 160,     1 / 5,  -1 / 480,  -17 / 480;
      17 / 4480,  -143 / 4480,  3 / 20, -83 / 1920, 29 / 1920;
      17 / 280,   -3 / 280,    -1 / 10,  7 / 120,  -1 / 120;
      373 / 4480, -107 / 4480, -3 / 20,  11 / 640,  27 / 640]

/-- Definitional unfolding of `benchmarkPinv`. -/
theorem benchmarkPinv_def : benchmarkPinv =
    !![-107 / 4480,  373 / 4480, -3 / 20,  11 / 640,  27 / 640;
       -3 / 280,     17 / 280,   -1 / 10,  7 / 120,  -1 / 120;
       -143 / 4480,  17 / 4480,   3 / 20, -83 / 1920, 29 / 1920;
       -3 / 160,    -3 / 160,     1 / 5,  -1 / 480,  -17 / 480;
        17 / 4480,  -143 / 4480,  3 / 20, -83 / 1920, 29 / 1920;
        17 / 280,   -3 / 280,    -1 / 10,  7 / 120,  -1 / 120;
        373 / 4480, -107 / 4480, -3 / 20,  11 / 640,  27 / 640] := by rfl

/-- Exact matrix factorization `benchmarkPerm.permMatrix ℝ * benchmarkMatrixA =
benchmarkL * benchmarkU`. -/
theorem benchmarkPerm_mul_benchmarkMatrixA_eq :
    benchmarkPerm.permMatrix ℝ * benchmarkMatrixA = benchmarkL * benchmarkU := by
  ext i j
  rw [permMatrix_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkPerm, benchmarkMatrixA, benchmarkL, benchmarkU] <;>
    norm_num

/-- `benchmarkL` is lower trapezoidal (`p < q → benchmarkL p q = 0`). -/
theorem isLowerTrapezoidal_benchmarkL : IsLowerTrapezoidal benchmarkL :=
  isLowerTrapezoidal_iff.mpr fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> simp_all [benchmarkL]

/-- `benchmarkU` is in row echelon form (`Matrix.IsRowEchelon`). -/
theorem isRowEchelon_benchmarkU : benchmarkU.IsRowEchelon := by
  intro i₁ i₂ hlt j₂ hzero
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    dsimp only at hlt hzero ⊢ <;>
    simp only [benchmarkU] at hzero ⊢ <;>
    first
    | exact absurd hlt (by decide)
    | rfl
    | exact absurd (hzero ⟨0, by decide⟩ (by decide)) one_ne_zero
    | exact absurd (hzero ⟨1, by decide⟩ (by decide)) one_ne_zero
    | exact absurd (hzero ⟨2, by decide⟩ (by decide)) one_ne_zero

/-- `benchmarkL` has full column rank `4`. -/
theorem rank_benchmarkL : benchmarkL.rank = 4 := by
  have hinj : Function.Injective benchmarkL.mulVec := by
    intro v₁ v₂ hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp only [Matrix.mulVec, dotProduct, benchmarkL, Fin.sum_univ_four,
      Matrix.of_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    ext q
    fin_cases q <;> simp <;> linarith
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective benchmarkL).mpr hinj

/-- `benchmarkU` has full row rank `4`. -/
theorem rank_benchmarkU : benchmarkU.rank = 4 := by
  rw [← Matrix.rank_transpose]
  have hinj : Function.Injective benchmarkUᵀ.mulVec := by
    intro v₁ v₂ hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h4 := congrFun hv 4
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, benchmarkU,
      Fin.sum_univ_four, Matrix.of_apply] at h0 h1 h2 h4
    norm_num at h0 h1 h2 h4
    ext p
    fin_cases p <;> simp <;> linarith
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective benchmarkUᵀ).mpr hinj

/-- `benchmarkMatrixA` has rank `4` (a genuine rank-deficient $5 \times 7$ matrix). -/
theorem rank_benchmarkMatrixA : benchmarkMatrixA.rank = 4 := by
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_permMatrix benchmarkPerm)),
    benchmarkPerm_mul_benchmarkMatrixA_eq]
  have hle : (benchmarkL * benchmarkU).rank ≤ 4 :=
    (Matrix.rank_mul_le_left benchmarkL benchmarkU).trans_eq rank_benchmarkL
  have hsylv := Matrix.rank_add_rank_le_card_add_rank_mul benchmarkL benchmarkU
  rw [rank_benchmarkL, rank_benchmarkU, Fintype.card_fin] at hsylv
  omega

private noncomputable def benchmarkAAp : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 3 / 4, -1 / 4, 0, 1 / 4,  1 / 4;
     -1 / 4,  3 / 4, 0, 1 / 4,  1 / 4;
      0,      0,     1, 0,      0;
      1 / 4,  1 / 4, 0, 3 / 4, -1 / 4;
      1 / 4,  1 / 4, 0, -1 / 4, 3 / 4]

private noncomputable def benchmarkApA : Matrix (Fin 7) (Fin 7) ℝ :=
  !![ 101 / 140,  11 / 35,  29 / 140, -1 / 5,  -1 / 140, -4 / 35,  11 / 140;
       11 / 35,   19 / 35,  -1 / 35,   1 / 5,  -6 / 35,   9 / 35,  -4 / 35;
       29 / 140,  -1 / 35,  61 / 140,  1 / 5,  51 / 140, -6 / 35,  -1 / 140;
       -1 / 5,     1 / 5,    1 / 5,    3 / 5,   1 / 5,    1 / 5,   -1 / 5;
       -1 / 140,  -6 / 35,  51 / 140,  1 / 5,  61 / 140, -1 / 35,  29 / 140;
       -4 / 35,    9 / 35,  -6 / 35,   1 / 5,  -1 / 35,  19 / 35,  11 / 35;
       11 / 140,  -4 / 35,  -1 / 140, -1 / 5,  29 / 140, 11 / 35, 101 / 140]

private lemma benchmarkMatrixA_mul_pinv :
    benchmarkMatrixA * benchmarkPinv = benchmarkAAp := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [benchmarkMatrixA, benchmarkPinv, benchmarkAAp, Matrix.mul_apply,
      Fin.sum_univ_seven]

private lemma benchmarkPinv_mul_matrixA :
    benchmarkPinv * benchmarkMatrixA = benchmarkApA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [benchmarkPinv, benchmarkMatrixA, benchmarkApA, Matrix.mul_apply,
      Fin.sum_univ_five]

/-- Exact Moore–Penrose pseudoinverse `benchmarkMatrixA.pinv = benchmarkPinv` verified directly
via the four Moore–Penrose equations. -/
theorem benchmarkMatrixA_pinv_eq : benchmarkMatrixA.pinv = benchmarkPinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [benchmarkMatrixA_mul_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [benchmarkAAp, benchmarkMatrixA, Matrix.mul_apply, Fin.sum_univ_five]
  · rw [benchmarkPinv_mul_matrixA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [benchmarkApA, benchmarkPinv, Matrix.mul_apply, Fin.sum_univ_seven]
  · rw [benchmarkMatrixA_mul_pinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [benchmarkAAp, Matrix.conjTranspose_apply]
  · rw [benchmarkPinv_mul_matrixA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [benchmarkApA, Matrix.conjTranspose_apply]

/-- Section 2 evaluation of Scheme 1.1 (`compactPinvMul`) on `benchmarkMatrixA` with `B = I₅`
recovers `benchmarkPinv`. -/
theorem benchmark_compactPinvMul_id :
    compactPinvMul (supRowNorm 7 ℝ) benchmarkMatrixA (1 : Matrix (Fin 5) (Fin 5) ℝ) =
      benchmarkPinv := by
  rw [compactPinvMul_eq_pinv_mul, benchmarkMatrixA_pinv_eq, Matrix.mul_one]

/-- Section 2 evaluation of Scheme 1.2 (`compactPinvSelfMul`) on `benchmarkMatrixA` with
`B = A⁺` satisfies `A⁺ A A⁺ = A⁺`. -/
theorem benchmark_compactPinvSelfMul_pinv :
    compactPinvSelfMul (supRowNorm 7 ℝ) benchmarkMatrixA benchmarkMatrixA.pinv =
      benchmarkMatrixA.pinv := by
  rw [compactPinvSelfMul_eq_pinv_mul_self_mul, Matrix.pinv_mul_self_mul_pinv]

/-- Section 2 evaluation of Scheme 1.3 (`compactSelfPinvMul`) on `benchmarkMatrixA` with
`B = A` satisfies `A A⁺ A = A`. -/
theorem benchmark_compactSelfPinvMul_self :
    compactSelfPinvMul (supRowNorm 7 ℝ) benchmarkMatrixA benchmarkMatrixA =
      benchmarkMatrixA := by
  rw [compactSelfPinvMul_eq_self_mul_pinv_mul, Matrix.mul_pinv_mul_self]

/-! ### 2. Non-Real Rank-Deficient Complex Witness -/

/-- A $3 \times 4$ non-real rank-2 complex matrix witness (`row 2 = row 0 + row 1`). -/
@[nolint defsWithUnderscore]
noncomputable def complexBenchmarkMatrix : Matrix (Fin 3) (Fin 4) ℂ :=
  !![1, Complex.I, 0,         1 + Complex.I;
     0, 1,         Complex.I, 1 - Complex.I;
     1, 1 + Complex.I, Complex.I, 2]

/-- Definitional unfolding of `complexBenchmarkMatrix`. -/
theorem complexBenchmarkMatrix_def : complexBenchmarkMatrix =
    !![1, Complex.I, 0,         1 + Complex.I;
       0, 1,         Complex.I, 1 - Complex.I;
       1, 1 + Complex.I, Complex.I, 2] := by rfl

/-- Joint non-vacuity theorem over `ℂ`: `complexBenchmarkMatrix` is nonzero, has genuinely
non-real entries, is rank-deficient (`rank < 3`), and satisfies all three compact in-place
schemes (`compactPinvMul`, `compactPinvSelfMul`, `compactSelfPinvMul`) for arbitrary right-hand
sides `B`. -/
theorem exists_complex_rank_deficient_witness :
    ∃ (A : Matrix (Fin 3) (Fin 4) ℂ),
      A ≠ 0 ∧
      (∃ i j, (A i j).im ≠ 0) ∧
      A.rank < 3 ∧
      (∀ (p : ℕ) (B : Matrix (Fin 3) (Fin p) ℂ),
        compactPinvMul (supRowNorm 4 ℂ) A B = A.pinv * B) ∧
      (∀ (p : ℕ) (B : Matrix (Fin 4) (Fin p) ℂ),
        compactPinvSelfMul (supRowNorm 4 ℂ) A B = A.pinv * A * B) ∧
      (∀ (p : ℕ) (B : Matrix (Fin 3) (Fin p) ℂ),
        compactSelfPinvMul (supRowNorm 4 ℂ) A B = A * A.pinv * B) := by
  refine ⟨complexBenchmarkMatrix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h00 : complexBenchmarkMatrix 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [complexBenchmarkMatrix] at h00
  · refine ⟨0, 1, ?_⟩
    simp [complexBenchmarkMatrix]
  · have hrow2 : complexBenchmarkMatrix.row 2 =
        complexBenchmarkMatrix.row 0 + complexBenchmarkMatrix.row 1 := by
      ext j; fin_cases j <;> simp [complexBenchmarkMatrix] <;> ring
    have hspan : Submodule.span ℂ (Set.range complexBenchmarkMatrix.row) =
        Submodule.span ℂ ({complexBenchmarkMatrix.row 0, complexBenchmarkMatrix.row 1} :
          Set (Fin 4 → ℂ)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · change complexBenchmarkMatrix.row 2 ∈ _
          rw [hrow2]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
    rw [Matrix.rank_eq_finrank_span_row, hspan]
    have hcard : ({complexBenchmarkMatrix.row 0, complexBenchmarkMatrix.row 1} :
        Set (Fin 4 → ℂ)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_insert_le _ _
    exact lt_of_le_of_lt (finrank_span_le_card _) (by omega)
  · intro p B; exact compactPinvMul_eq_pinv_mul (supRowNorm 4 ℂ) complexBenchmarkMatrix B
  · intro p B
    exact compactPinvSelfMul_eq_pinv_mul_self_mul (supRowNorm 4 ℂ) complexBenchmarkMatrix B
  · intro p B
    exact compactSelfPinvMul_eq_self_mul_pinv_mul (supRowNorm 4 ℂ) complexBenchmarkMatrix B

end Papers.arxiv_2511_12855
