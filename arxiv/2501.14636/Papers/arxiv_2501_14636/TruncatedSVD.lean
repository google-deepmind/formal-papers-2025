module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Julianne Chung, Matthias Chung,
   "A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization",
   arXiv:2501.14636 (v1), https://arxiv.org/abs/2501.14636v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Truncated SVD Calculus, Pseudoinverses, and Rank-Constrained Matrix Factorizations

This module develops truncated singular value decomposition (SVD) factor calculus, orthogonal
projector identities, Moore–Penrose pseudoinverse formulas, Eckart–Young–Mirsky optimality and
spectral-gap uniqueness, and rank-factorization equivalences for real matrices
(`arXiv:2501.14636v1`, Sections 3.1–3.2).

## Main declarations

* `leftSingularCols`, `rightSingularCols`, `sigmaTruncMatrix`, `truncatedSVDMatrix`: leading-column
  truncations `U_r`, `V_r`, truncated singular diagonal `Σ_r`, and rank-`r` truncated SVD
  reconstruction `U_r * Σ_r * V_rᵀ`, with `_def`, `@[simp, grind =]` `_apply`, and full-index
  recovery (`leftSingularCols_eq_self`, `rightSingularCols_eq_self`, `truncatedSVDMatrix_eq_eval`).
* `leftSingularCols_transpose_mul_self`, `rightSingularCols_transpose_mul_self`,
  `leftSingularCols_transpose_mul_U`, `V_transpose_mul_rightSingularCols`,
  `isOrthonormalCols_leftSingularCols`, `isOrthonormalCols_rightSingularCols`,
  `leftSingularCols_transpose_mul`, `mul_rightSingularCols`,
  `leftSingularCols_transpose_mul_self_mul_transpose`,
  `leftSingularCols_transpose_mul_self_mul_transpose_left`,
  `mul_transpose_mul_leftSingularCols`, `leftSingularCols_proj_mul`: column orthonormality,
  truncated Gram reductions, and left singular subspace projection identities.
* `singularValues_eq_of_isFullSVD`, `rank_le_min`, `rank_truncatedSVDMatrix_le`,
  `frobenius_norm_sub_truncatedSVDMatrix_sq`,
  `frobenius_norm_sub_truncatedSVDMatrix_sq_eq_truncatedSVD`,
  `frobenius_norm_sub_truncatedSVDMatrix_le_of_rank_le`,
  `frobenius_norm_sub_truncatedSVDMatrix_sq_le_of_rank_le`,
  `truncatedSVDMatrix_eq_truncatedSVD_of_gap`: singular-value identification, Frobenius error
  formula, Eckart–Young optimality, and spectral-gap uniqueness.
* `isUnit_sigmaTruncMatrix_of_pos`, `sigmaTruncMatrix_inv_of_pos`,
  `isUnit_sigmaTruncMatrix_sq_of_pos`, `sigmaTruncMatrix_sq_inv_of_pos`,
  `forall_pos_sigmaTruncMatrix_iff_le_rank`, `eq_truncatedSVDMatrix_rank`,
  `pinv_truncatedSVDMatrix`, `pinv_eq_full_svd`, `truncatedSVDMatrix_mul_pinv`,
  `truncatedSVDMatrix_mul_pinv_of_rank_le`, `leftSingularCols_mul_transpose_eq_of_gap`:
  invertibility of positive singular-value blocks and closed-form Moore–Penrose pseudoinverse
  formulas for full and truncated SVDs.
* `exists_mul_eq_iff_rank_le`, `orthonormal_proj_mul_self`, `orthonormal_proj_transpose`,
  `frobenius_norm_sq_orthonormal_proj`, `frobenius_norm_orthonormal_proj`, `rank_orthonormal_proj`,
  `posDef_mul_posDef_mul_transpose`, `isUnit_mul_posDef_mul_transpose`, `isUnit_of_rank_eq`,
  `exists_truncatedSVDMatrix_fin_two`: encoder–decoder rank factorization equivalence, Frobenius
  norm and rank of orthonormal projectors, positive definiteness and invertibility of full-row-rank
  congruence `E * Γ * Eᵀ`, square full-rank invertibility, and a concrete `Fin 2` witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_14636

open scoped Matrix ComplexOrder

/-! ### 1. Truncated SVD Factors on `Matrix.FullSVD m n` -/

section TruncatedSVDFactors

/-- Leading `r` left singular vectors `U_r : Matrix (Fin m) (Fin r) ℝ` extracted from a full SVD
`D : Matrix.FullSVD m n` for `r ≤ m`. -/
@[expose]
def leftSingularCols {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ m) :
    Matrix (Fin m) (Fin r) ℝ :=
  D.U.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `leftSingularCols`. -/
theorem leftSingularCols_def {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ m) :
    leftSingularCols D hr = D.U.submatrix id (Fin.castLE hr) := rfl

/-- Entrywise evaluation of `leftSingularCols`. -/
@[simp, grind =]
theorem leftSingularCols_apply {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ m)
    (i : Fin m) (j : Fin r) :
    leftSingularCols D hr i j = D.U i (Fin.castLE hr j) := rfl

/-- Leading `r` right singular vectors `V_r : Matrix (Fin n) (Fin r) ℝ` extracted from a full SVD
`D : Matrix.FullSVD m n` for `r ≤ n`. -/
@[expose]
def rightSingularCols {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ n) :
    Matrix (Fin n) (Fin r) ℝ :=
  D.V.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `rightSingularCols`. -/
theorem rightSingularCols_def {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ n) :
    rightSingularCols D hr = D.V.submatrix id (Fin.castLE hr) := rfl

/-- Entrywise evaluation of `rightSingularCols`. -/
@[simp, grind =]
theorem rightSingularCols_apply {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ n)
    (i : Fin n) (j : Fin r) :
    rightSingularCols D hr i j = D.V i (Fin.castLE hr j) := rfl

/-- Leading `r × r` diagonal singular-value matrix `Σ_r` extracted from `D : Matrix.FullSVD m n`
for `r ≤ min m n`. -/
@[expose]
def sigmaTruncMatrix {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ min m n) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (fun i : Fin r ↦ D.s (Fin.castLE hr i))

/-- Definitional expansion of `sigmaTruncMatrix`. -/
theorem sigmaTruncMatrix_def {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ min m n) :
    sigmaTruncMatrix D hr = Matrix.diagonal (fun i : Fin r ↦ D.s (Fin.castLE hr i)) := rfl

/-- Entrywise evaluation of `sigmaTruncMatrix`. -/
@[simp, grind =]
theorem sigmaTruncMatrix_apply {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ min m n)
    (i j : Fin r) :
    sigmaTruncMatrix D hr i j = if i = j then D.s (Fin.castLE hr i) else 0 := rfl

/-- Rank-`r` truncated SVD reconstruction `U_r * Σ_r * V_rᵀ : Matrix (Fin m) (Fin n) ℝ` from a
full SVD `D : Matrix.FullSVD m n` and `r ≤ min m n`. -/
@[expose]
def truncatedSVDMatrix {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ min m n) :
    Matrix (Fin m) (Fin n) ℝ :=
  leftSingularCols D (hr.trans (min_le_left m n)) * sigmaTruncMatrix D hr *
    (rightSingularCols D (hr.trans (min_le_right m n)))ᵀ

/-- Definitional expansion of `truncatedSVDMatrix`. -/
theorem truncatedSVDMatrix_def {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ min m n) :
    truncatedSVDMatrix D hr =
      leftSingularCols D (hr.trans (min_le_left m n)) * sigmaTruncMatrix D hr *
        (rightSingularCols D (hr.trans (min_le_right m n)))ᵀ := rfl

/-- Entrywise evaluation of `truncatedSVDMatrix`. -/
@[simp, grind =]
theorem truncatedSVDMatrix_apply {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ} (hr : r ≤ min m n)
    (i : Fin m) (j : Fin n) :
    truncatedSVDMatrix D hr i j =
      ∑ k : Fin r, D.U i (Fin.castLE (hr.trans (min_le_left m n)) k) *
        D.s (Fin.castLE hr k) * D.V j (Fin.castLE (hr.trans (min_le_right m n)) k) := by
  rw [truncatedSVDMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sigmaTruncMatrix_def, Matrix.mul_diagonal, Matrix.transpose_apply,
    leftSingularCols_apply, rightSingularCols_apply]

/-- When `r = m`, `leftSingularCols D le_rfl` recovers the full orthogonal matrix `D.U`. -/
@[simp]
theorem leftSingularCols_eq_self {m n : ℕ} (D : Matrix.FullSVD m n) :
    leftSingularCols D (le_rfl : m ≤ m) = D.U := by
  ext i j
  simp

/-- When `r = n`, `rightSingularCols D le_rfl` recovers the full orthogonal matrix `D.V`. -/
@[simp]
theorem rightSingularCols_eq_self {m n : ℕ} (D : Matrix.FullSVD m n) :
    rightSingularCols D (le_rfl : n ≤ n) = D.V := by
  ext i j
  simp

/-- When `r = min m n`, `truncatedSVDMatrix D le_rfl` recovers `D.eval`. -/
@[simp]
theorem truncatedSVDMatrix_eq_eval {m n : ℕ} (D : Matrix.FullSVD m n) :
    truncatedSVDMatrix D (le_rfl : min m n ≤ min m n) = D.eval := by
  rw [← Matrix.FullSVD.toThin_eval]
  ext i j
  rw [truncatedSVDMatrix_apply, Matrix.CompactSVD.eval_apply]
  simp [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_V]

end TruncatedSVDFactors

/-! ### 2. Orthonormality, Gram Reduction, and Unitary Action -/

section OrthonormalityAndGram

/-- Cross-Gram entry formula `(U_rᵀ * D.U) i j = if (i : ℕ) = j then 1 else 0` for `r ≤ m`. -/
theorem leftSingularCols_transpose_mul_U {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ m)
    (i : Fin r) (j : Fin m) :
    ((leftSingularCols D hr)ᵀ * D.U) i j = if (i : ℕ) = j then 1 else 0 := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp
    ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).1
  have hij := congrFun (congrFun hU (Fin.castLE hr i)) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij

/-- Cross-Gram entry formula `(D.Vᵀ * V_r) i j = if (i : ℕ) = j then 1 else 0` for `r ≤ n`. -/
theorem V_transpose_mul_rightSingularCols {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ n)
    (i : Fin n) (j : Fin r) :
    (D.Vᵀ * rightSingularCols D hr) i j = if (i : ℕ) = j then 1 else 0 := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.1
  have hij := congrFun (congrFun hV i) (Fin.castLE hr j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij

/-- The leading `r` left singular vectors have orthonormal columns: `U_rᵀ * U_r = 1`. -/
theorem leftSingularCols_transpose_mul_self {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ m) :
    (leftSingularCols D hr)ᵀ * leftSingularCols D hr = 1 := by
  ext i j
  have hij := leftSingularCols_transpose_mul_U hD hr i (Fin.castLE hr j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij

/-- The leading `r` right singular vectors have orthonormal columns: `V_rᵀ * V_r = 1`. -/
theorem rightSingularCols_transpose_mul_self {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ n) :
    (rightSingularCols D hr)ᵀ * rightSingularCols D hr = 1 := by
  ext i j
  have hij := V_transpose_mul_rightSingularCols hD hr (Fin.castLE hr i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij

/-- `leftSingularCols D hr` satisfies `Matrix.IsOrthonormalCols` when `D.IsFullSVD A`. -/
theorem isOrthonormalCols_leftSingularCols {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ m) :
    (leftSingularCols D hr).IsOrthonormalCols :=
  (Matrix.isOrthonormalCols_iff).mpr (leftSingularCols_transpose_mul_self hD hr)

/-- `rightSingularCols D hr` satisfies `Matrix.IsOrthonormalCols` when `D.IsFullSVD A`. -/
theorem isOrthonormalCols_rightSingularCols {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ n) :
    (rightSingularCols D hr).IsOrthonormalCols :=
  (Matrix.isOrthonormalCols_iff).mpr (rightSingularCols_transpose_mul_self hD hr)

/-- Left singular action on `A`: `U_rᵀ * A = Σ_r * V_rᵀ`. -/
theorem leftSingularCols_transpose_mul {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ * A =
      sigmaTruncMatrix D hr * (rightSingularCols D (hr.trans (min_le_right m n)))ᵀ := by
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  have hr_n : r ≤ n := hr.trans (min_le_right m n)
  have hA : A = D.eval := ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.2.2
  rw [hA, Matrix.FullSVD.eval_def]
  ext i l
  have hmid : ∀ j : Fin n,
      (((leftSingularCols D hr_m)ᵀ * D.U) * D.sigmaMatrix) i j =
        if j = Fin.castLE hr_n i then D.s (Fin.castLE hr i) else 0 := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr_m i)]
    · rw [leftSingularCols_transpose_mul_U hD hr_m i (Fin.castLE hr_m i)]
      simp only [Fin.val_castLE, ↓reduceIte, one_mul, Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hij : (i : ℕ) = j
      · have hj : j = Fin.castLE hr_n i := Fin.ext hij.symm
        rw [dite_eq_left_of_eq_true (eq_true hij), ite_eq_left hj]
        rfl
      · have hj : j ≠ Fin.castLE hr_n i := fun h ↦ hij (congrArg Fin.val h).symm
        rw [dite_eq_right_of_eq_false (eq_false hij), ite_eq_right hj]
    · intro k _ hk
      have hne : (i : ℕ) ≠ k := fun h ↦ hk (Fin.ext h.symm)
      rw [leftSingularCols_transpose_mul_U hD hr_m i k, ite_eq_right hne, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [show (leftSingularCols D hr_m)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) =
      (((leftSingularCols D hr_m)ᵀ * D.U) * D.sigmaMatrix) * D.Vᵀ by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr_n i)]
  · rw [hmid (Fin.castLE hr_n i), ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro j _ hj; simp [hmid j, hj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right singular action on `A`: `A * V_r = U_r * Σ_r`. -/
theorem mul_rightSingularCols {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    A * rightSingularCols D (hr.trans (min_le_right m n)) =
      leftSingularCols D (hr.trans (min_le_left m n)) * sigmaTruncMatrix D hr := by
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  have hr_n : r ≤ n := hr.trans (min_le_right m n)
  have hA : A = D.eval := ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.2.2
  rw [hA, Matrix.FullSVD.eval_def]
  ext i l
  have hmid : ∀ a : Fin m,
      (D.sigmaMatrix * (D.Vᵀ * rightSingularCols D hr_n)) a l =
        if a = Fin.castLE hr_m l then D.s (Fin.castLE hr l) else 0 := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr_n l)]
    · rw [V_transpose_mul_rightSingularCols hD hr_n (Fin.castLE hr_n l) l]
      simp only [Fin.val_castLE, ↓reduceIte, mul_one, Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hal : (a : ℕ) = l
      · have ha : a = Fin.castLE hr_m l := Fin.ext hal
        rw [dite_eq_left_of_eq_true (eq_true hal), ite_eq_left ha]
        exact congrArg D.s (Fin.ext hal)
      · have ha : a ≠ Fin.castLE hr_m l := fun h ↦ hal (congrArg Fin.val h)
        rw [dite_eq_right_of_eq_false (eq_false hal), ite_eq_right ha]
    · intro k _ hk
      have hne : (k : ℕ) ≠ l := fun h ↦ hk (Fin.ext h)
      rw [V_transpose_mul_rightSingularCols hD hr_n k l, ite_eq_right hne, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [show (D.U * D.sigmaMatrix * D.Vᵀ) * rightSingularCols D hr_n =
      D.U * (D.sigmaMatrix * (D.Vᵀ * rightSingularCols D hr_n)) by simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr_m l)]
  · rw [hmid (Fin.castLE hr_m l), ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [hmid a, ha]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma transpose_mul_leftSingularCols {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    Aᵀ * leftSingularCols D (hr.trans (min_le_left m n)) =
      rightSingularCols D (hr.trans (min_le_right m n)) * sigmaTruncMatrix D hr := by
  have ht := congrArg Matrix.transpose (leftSingularCols_transpose_mul hD hr)
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose, sigmaTruncMatrix_def,
    Matrix.diagonal_transpose] using ht

/-- Truncated left Gram reduction: `U_rᵀ * (A * Aᵀ) * U_r = Σ_r ^ 2`. -/
theorem leftSingularCols_transpose_mul_self_mul_transpose {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ * (A * Aᵀ) *
        leftSingularCols D (hr.trans (min_le_left m n)) =
      (sigmaTruncMatrix D hr) ^ 2 := by
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  have hr_n : r ≤ n := hr.trans (min_le_right m n)
  calc
    (leftSingularCols D hr_m)ᵀ * (A * Aᵀ) * leftSingularCols D hr_m
        = ((leftSingularCols D hr_m)ᵀ * A) * (Aᵀ * leftSingularCols D hr_m) := by
            simp only [Matrix.mul_assoc]
    _ = sigmaTruncMatrix D hr * ((rightSingularCols D hr_n)ᵀ * rightSingularCols D hr_n) *
          sigmaTruncMatrix D hr := by
          rw [leftSingularCols_transpose_mul hD hr, transpose_mul_leftSingularCols hD hr]
          simp only [Matrix.mul_assoc]
    _ = (sigmaTruncMatrix D hr) ^ 2 := by
          rw [rightSingularCols_transpose_mul_self hD hr_n, Matrix.mul_one, ← sq]

/-- Left covariance action on `U_r`: `(A * Aᵀ) * U_r = U_r * Σ_r ^ 2`. -/
theorem mul_transpose_mul_leftSingularCols {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    (A * Aᵀ) * leftSingularCols D (hr.trans (min_le_left m n)) =
      leftSingularCols D (hr.trans (min_le_left m n)) * (sigmaTruncMatrix D hr) ^ 2 := by
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  calc
    (A * Aᵀ) * leftSingularCols D hr_m
        = (A * rightSingularCols D (hr.trans (min_le_right m n))) * sigmaTruncMatrix D hr := by
            rw [Matrix.mul_assoc, transpose_mul_leftSingularCols hD hr, ← Matrix.mul_assoc]
    _ = leftSingularCols D hr_m * (sigmaTruncMatrix D hr) ^ 2 := by
          rw [mul_rightSingularCols hD hr, Matrix.mul_assoc, ← sq]

/-- Transpose of left covariance action on `U_r`: `U_rᵀ * (A * Aᵀ) = Σ_r ^ 2 * U_rᵀ`. -/
theorem leftSingularCols_transpose_mul_self_mul_transpose_left {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    {r : ℕ} (hr : r ≤ min m n) :
    (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ * (A * Aᵀ) =
      (sigmaTruncMatrix D hr) ^ 2 * (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ := by
  have ht := congrArg Matrix.transpose (mul_transpose_mul_leftSingularCols hD hr)
  have hsym : (A * Aᵀ)ᵀ = A * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdiag : ((sigmaTruncMatrix D hr) ^ 2)ᵀ = (sigmaTruncMatrix D hr) ^ 2 := by
    rw [sq, Matrix.transpose_mul, sigmaTruncMatrix_def, Matrix.diagonal_transpose]
  simpa [Matrix.transpose_mul, hsym, hdiag] using ht

/-- Orthogonal projection onto the leading `r` left singular subspace recovers the rank-`r`
truncated SVD: `(U_r * U_rᵀ) * A = U_r * Σ_r * V_rᵀ`. -/
theorem leftSingularCols_proj_mul {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    (leftSingularCols D (hr.trans (min_le_left m n)) *
        (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ) * A =
      truncatedSVDMatrix D hr := by
  rw [Matrix.mul_assoc, leftSingularCols_transpose_mul hD hr, ← Matrix.mul_assoc,
    ← truncatedSVDMatrix_def]

end OrthonormalityAndGram

/-! ### 3. Singular Spectrum, Frobenius Error, Eckart–Young, and Pseudoinverse -/

section SpectrumAndEckartYoung

/-- Identification of the `i`-th singular value of `Matrix.toEuclideanLin A` with `D.s ⟨i, hi⟩` for
`i < min m n`. -/
theorem singularValues_eq_of_isFullSVD {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {i : ℕ} (hi : i < min m n) :
    (Matrix.toEuclideanLin A).singularValues i = D.s ⟨i, hi⟩ :=
  (hD.toOrderedThinSVD.singularValues_eq ⟨i, hi⟩).symm

/-- Universal rank bound `A.rank ≤ min m n` for `A : Matrix (Fin m) (Fin n) ℝ`. -/
theorem rank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank ≤ min m n :=
  le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)

/-- The rank-`r` truncated SVD reconstruction `truncatedSVDMatrix D hr` has rank at most `r`. -/
theorem rank_truncatedSVDMatrix_le {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ}
    (hr : r ≤ min m n) :
    (truncatedSVDMatrix D hr).rank ≤ r := by
  rw [truncatedSVDMatrix_def]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans ?_)
  simpa using (leftSingularCols D (hr.trans (min_le_left m n))).rank_le_card_width

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma transpose_mul_apply_symm {m n p : ℕ} (P : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    (Pᵀ * Q) i j = (Qᵀ * P) j i := by
  rw [← Matrix.transpose_apply (Qᵀ * P) i j, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma transpose_mul_truncatedSVDMatrix_mul_V {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n)
    (i : Fin m) (j : Fin n) :
    (D.Uᵀ * truncatedSVDMatrix D hr * D.V) i j =
      if h : i.1 = j.1 ∧ i.1 < r then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h.1 ▸ j.2⟩⟩ else 0 := by
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  have hr_n : r ≤ n := hr.trans (min_le_right m n)
  have hleft : ∀ b : Fin r,
      (D.Uᵀ * leftSingularCols D hr_m * sigmaTruncMatrix D hr) i b =
        if (b : ℕ) = i then D.s (Fin.castLE hr b) else 0 := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [transpose_mul_apply_symm, leftSingularCols_transpose_mul_U hD hr_m b i]
      simp
    · intro a _ ha; simp [ha]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [show D.Uᵀ * truncatedSVDMatrix D hr * D.V =
      (D.Uᵀ * leftSingularCols D hr_m * sigmaTruncMatrix D hr) *
        ((rightSingularCols D hr_n)ᵀ * D.V) by
      rw [truncatedSVDMatrix_def]; simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_apply]
  by_cases h : i.1 = j.1 ∧ i.1 < r
  · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single (⟨i.1, h.2⟩ : Fin r)]
    · rw [hleft _, transpose_mul_apply_symm, V_transpose_mul_rightSingularCols hD hr_n j _]
      simp [h.1]
    · intro b _ hb
      simp [hleft b, show (b : ℕ) ≠ i from fun heq ↦ hb (Fin.ext heq)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbi : (b : ℕ) = i
    · have hij : j.1 ≠ b.1 := fun heq ↦ h ⟨hbi.symm.trans heq.symm, hbi ▸ b.2⟩
      rw [transpose_mul_apply_symm, V_transpose_mul_rightSingularCols hD hr_n j b,
        ite_eq_right hij, mul_zero]
    · rw [hleft b, ite_eq_right hbi, zero_mul]

open scoped Matrix.Norms.Frobenius in
/-- Exact squared Frobenius approximation error of `truncatedSVDMatrix D hr`:
`‖A - truncatedSVDMatrix D hr‖ ^ 2 = ∑_{j ≥ r} D.s j ^ 2`. -/
theorem frobenius_norm_sub_truncatedSVDMatrix_sq {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    ‖A - truncatedSVDMatrix D hr‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ r ≤ (j : ℕ)), D.s j ^ 2 := by
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨hU, hV, _, _, hA⟩
  have hUT : D.Uᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  let U_unit : Matrix.unitaryGroup (Fin m) ℝ :=
    ⟨D.Uᵀ, mem_unitaryGroup_of_mem_orthogonalGroup hUT⟩
  let V_unit : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨D.V, mem_unitaryGroup_of_mem_orthogonalGroup hV⟩
  let M : Matrix (Fin m) (Fin n) ℝ := D.Uᵀ * (A - truncatedSVDMatrix D hr) * D.V
  have hnorm : ‖A - truncatedSVDMatrix D hr‖ = ‖M‖ := by
    change ‖A - truncatedSVDMatrix D hr‖ =
      ‖(U_unit : Matrix (Fin m) (Fin m) ℝ) * (A - truncatedSVDMatrix D hr) *
        (V_unit : Matrix (Fin n) (Fin n) ℝ)‖
    rw [Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]
  have hUAV : D.Uᵀ * A * D.V = D.sigmaMatrix := by
    rw [hA, Matrix.FullSVD.eval_def]
    calc
      D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU,
            (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
  have hM_entry : ∀ i : Fin m, ∀ j : Fin n,
      M i j =
        if h : i.1 = j.1 ∧ r ≤ i.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h.1 ▸ j.2⟩⟩ else 0 := by
    intro i j
    rw [show M = D.Uᵀ * A * D.V - D.Uᵀ * truncatedSVDMatrix D hr * D.V by
        simp only [M, Matrix.mul_sub, Matrix.sub_mul],
      Matrix.sub_apply, hUAV, Matrix.FullSVD.sigmaMatrix_apply,
      transpose_mul_truncatedSVDMatrix_mul_V hD hr i j]
    by_cases hij : i.1 = j.1
    · rw [dite_eq_left_of_eq_true (eq_true hij)]
      by_cases hir : i.1 < r
      · rw [dite_eq_left_of_eq_true (eq_true ⟨hij, hir⟩),
          dite_eq_right_of_eq_false (eq_false fun h ↦ absurd h.2 (not_le_of_gt hir)), sub_self]
      · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hir h.2),
          dite_eq_left_of_eq_true (eq_true ⟨hij, not_lt.mp hir⟩), sub_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hij),
        dite_eq_right_of_eq_false (eq_false fun h ↦ hij h.1),
        dite_eq_right_of_eq_false (eq_false fun h ↦ hij h.1), sub_zero]
  rw [hnorm, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hrow : ∀ i : Fin m,
      ∑ j : Fin n, M i j * M i j =
        if h : i.1 < n ∧ r ≤ i.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h.1⟩⟩ ^ 2 else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1, hi.1⟩]
      · rw [hM_entry i ⟨i.1, hi.1⟩, dite_eq_left_of_eq_true (eq_true ⟨rfl, hi.2⟩), sq]
      · intro j _ hj
        rw [hM_entry i j, dite_eq_right_of_eq_false (eq_false fun h ↦ hj (Fin.ext h.1.symm)),
          mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hM_entry i j,
        dite_eq_right_of_eq_false (eq_false fun h : i.1 = j.1 ∧ r ≤ i.1 ↦ hi ⟨h.1 ▸ j.2, h.2⟩),
        mul_zero]
  simp_rw [hrow]
  refine Finset.sum_bij_ne_zero
    (fun i _ hne ↦ ⟨i.1, Nat.lt_min.2 ⟨i.2, by
      by_contra hge
      exact hne (dite_eq_right_of_eq_false (eq_false fun h ↦ hge h.1))⟩⟩)
    ?_ ?_ ?_ ?_
  · intro i _ hne
    have hi' : i.1 < n ∧ r ≤ i.1 := by
      by_contra hnot; exact hne (dite_eq_right_of_eq_false (eq_false hnot))
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi'.2
  · intro _ _ _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hi' : (⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ : Fin m).1 < n ∧
        r ≤ (⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ : Fin m).1 :=
      ⟨lt_of_lt_of_le k.2 (min_le_right m n), hk⟩
    have hne' : (if h : (⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ : Fin m).1 < n ∧
        r ≤ (⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩ : Fin m).1 then
        D.s ⟨k.1, Nat.lt_min.2 ⟨lt_of_lt_of_le k.2 (min_le_left m n), h.1⟩⟩ ^ 2 else 0) ≠ 0 := by
      rwa [dite_eq_left_of_eq_true (eq_true hi')]
    exact ⟨⟨k.1, lt_of_lt_of_le k.2 (min_le_left m n)⟩, Finset.mem_univ _, hne', Fin.ext rfl⟩
  · intro i _ hne
    have hi' : i.1 < n ∧ r ≤ i.1 := by
      by_contra hnot; exact hne (dite_eq_right_of_eq_false (eq_false hnot))
    exact dite_eq_left_of_eq_true (eq_true hi')

open scoped Matrix.Norms.Frobenius in
/-- `truncatedSVDMatrix D hr` has the exact same squared Frobenius approximation error to `A` as
`A.truncatedSVD r`. -/
theorem frobenius_norm_sub_truncatedSVDMatrix_sq_eq_truncatedSVD {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    {r : ℕ} (hr : r ≤ min m n) :
    ‖A - truncatedSVDMatrix D hr‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 := by
  rw [frobenius_norm_sub_truncatedSVDMatrix_sq hD hr, Matrix.frobenius_norm_sub_truncatedSVD_sq A r,
    Finset.sum_filter, Finset.sum_filter]
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  symm
  refine Fintype.sum_equiv (finCongr hcard) _ _ fun j ↦ ?_
  have hj : (j : ℕ) = (finCongr hcard j : ℕ) := rfl
  rw [hj, singularValues_eq_of_isFullSVD hD (finCongr hcard j).2]

open scoped Matrix.Norms.Frobenius in
/-- Eckart–Young–Mirsky Frobenius optimality of `truncatedSVDMatrix D hr`: for any `B` with
`B.rank ≤ r`, `‖A - truncatedSVDMatrix D hr‖ ≤ ‖A - B‖`. -/
theorem frobenius_norm_sub_truncatedSVDMatrix_le_of_rank_le {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    {r : ℕ} (hr : r ≤ min m n) {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.rank ≤ r) :
    ‖A - truncatedSVDMatrix D hr‖ ≤ ‖A - B‖ := by
  have heq : ‖A - truncatedSVDMatrix D hr‖ = ‖A - A.truncatedSVD r‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (frobenius_norm_sub_truncatedSVDMatrix_sq_eq_truncatedSVD hD hr)
  exact heq.trans_le (PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le A hB)

open scoped Matrix.Norms.Frobenius in
/-- Squared Eckart–Young–Mirsky Frobenius optimality of `truncatedSVDMatrix D hr`: for any `B`
with `B.rank ≤ r`, `‖A - truncatedSVDMatrix D hr‖ ^ 2 ≤ ‖A - B‖ ^ 2`. -/
theorem frobenius_norm_sub_truncatedSVDMatrix_sq_le_of_rank_le {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    {r : ℕ} (hr : r ≤ min m n) {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.rank ≤ r) :
    ‖A - truncatedSVDMatrix D hr‖ ^ 2 ≤ ‖A - B‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (frobenius_norm_sub_truncatedSVDMatrix_le_of_rank_le hD hr hB) 2

/-- Spectral-gap uniqueness: when `1 ≤ r < min m n` and `D.s ⟨r, hr_lt⟩ < D.s ⟨r - 1, _⟩`,
`truncatedSVDMatrix D hr_lt.le` coincides with `A.truncatedSVD r`. -/
theorem truncatedSVDMatrix_eq_truncatedSVD_of_gap {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr1 : 1 ≤ r)
    (hr_lt : r < min m n)
    (hgap : D.s ⟨r, hr_lt⟩ < D.s ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_lt⟩) :
    truncatedSVDMatrix D hr_lt.le = A.truncatedSVD r := by
  open scoped Matrix.Norms.Frobenius in
  have hgap_sv :
      (Matrix.toEuclideanLin A).singularValues r <
        (Matrix.toEuclideanLin A).singularValues (r - 1) := by
    rw [singularValues_eq_of_isFullSVD hD hr_lt,
      singularValues_eq_of_isFullSVD hD (Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_lt)]
    exact hgap
  have hnorm_le : ‖A - truncatedSVDMatrix D hr_lt.le‖ ≤ ‖A - A.truncatedSVD r‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (frobenius_norm_sub_truncatedSVDMatrix_sq_eq_truncatedSVD hD hr_lt.le).le
  exact PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le A hr1 hgap_sv
    (rank_truncatedSVDMatrix_le D hr_lt.le) hnorm_le

end SpectrumAndEckartYoung

/-! ### 4. Invertibility of Positive Singular Blocks and Pseudoinverses -/

section PseudoinverseAndInverses

/-- When all leading `r` singular values `D.s (Fin.castLE hr i)` are strictly positive,
`sigmaTruncMatrix D hr` is a unit. -/
theorem isUnit_sigmaTruncMatrix_of_pos {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ}
    (hr : r ≤ min m n) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    IsUnit (sigmaTruncMatrix D hr) := by
  let Sinv : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i : Fin r ↦ (D.s (Fin.castLE hr i))⁻¹)
  have h1 : sigmaTruncMatrix D hr * Sinv = 1 := by
    rw [sigmaTruncMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hpos i).ne')
  have h2 : Sinv * sigmaTruncMatrix D hr = 1 := by
    rw [sigmaTruncMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hpos i).ne')
  exact ⟨⟨sigmaTruncMatrix D hr, Sinv, h1, h2⟩, rfl⟩

/-- Explicit diagonal formula for `(sigmaTruncMatrix D hr)⁻¹` when all leading `r` singular
values are strictly positive. -/
theorem sigmaTruncMatrix_inv_of_pos {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ}
    (hr : r ≤ min m n) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (sigmaTruncMatrix D hr)⁻¹ =
      Matrix.diagonal (fun i : Fin r ↦ (D.s (Fin.castLE hr i))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [sigmaTruncMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hpos i).ne')

/-- When all leading `r` singular values are strictly positive, `(sigmaTruncMatrix D hr) ^ 2` is a
unit. -/
theorem isUnit_sigmaTruncMatrix_sq_of_pos {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ}
    (hr : r ≤ min m n) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    IsUnit (sigmaTruncMatrix D hr ^ 2) :=
  (isUnit_sigmaTruncMatrix_of_pos D hr hpos).pow 2

/-- Explicit diagonal formula for `(sigmaTruncMatrix D hr ^ 2)⁻¹` when all leading `r` singular
values are strictly positive. -/
theorem sigmaTruncMatrix_sq_inv_of_pos {m n : ℕ} (D : Matrix.FullSVD m n) {r : ℕ}
    (hr : r ≤ min m n) (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (sigmaTruncMatrix D hr ^ 2)⁻¹ =
      Matrix.diagonal (fun i : Fin r ↦ (D.s (Fin.castLE hr i) ^ 2)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [sq, sigmaTruncMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  rw [← sq]
  exact mul_inv_cancel₀ (pow_ne_zero 2 (hpos i).ne')

/-- Positivity of all leading `r` singular values is equivalent to `r ≤ A.rank`. -/
theorem forall_pos_sigmaTruncMatrix_iff_le_rank {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n) :
    (∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) ↔ r ≤ A.rank := by
  have hpos_iff := hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
  refine ⟨fun hpos ↦ ?_, fun hr_rank i ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact Nat.zero_le _
    · have hlt : r - 1 < r := Nat.sub_lt hr0 Nat.zero_lt_one
      have h1 : (r - 1 : ℕ) < A.rank := by
        simpa using (hpos_iff (Fin.castLE hr ⟨r - 1, hlt⟩)).mp (hpos ⟨r - 1, hlt⟩)
      omega
  · exact (hpos_iff (Fin.castLE hr i)).mpr (lt_of_lt_of_le i.2 hr_rank)

/-- Exact SVD truncation at `r = A.rank` recovers `A`. -/
theorem eq_truncatedSVDMatrix_rank {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hr_rank : A.rank ≤ min m n) :
    A = truncatedSVDMatrix D hr_rank := by
  have hzero : ∀ j : Fin (min m n), A.rank ≤ (j : ℕ) → D.s j = 0 := by
    intro j hj
    have hnonneg : 0 ≤ D.s j := ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.1 j
    have hpos_iff := hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank j
    rw [Matrix.FullSVD.toThin_s] at hpos_iff
    have hnot : ¬ 0 < D.s j := hpos_iff.not.mpr (not_lt.mpr hj)
    exact le_antisymm (not_lt.mp hnot) hnonneg
  conv_lhs =>
    rw [((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.2.2, ← truncatedSVDMatrix_eq_eval D]
  ext i j
  rw [truncatedSVDMatrix_apply, truncatedSVDMatrix_apply]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ ↦ Fin.castLE hr_rank k) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro _ _ _ _ _ _ h; exact Fin.castLE_injective hr_rank h
  · intro k _ hne
    have hk : (k : ℕ) < A.rank := by
      by_contra hge
      have hsk : D.s k = 0 := hzero k (not_lt.mp hge)
      exact hne (by simp [hsk])
    exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, hne, Fin.ext rfl⟩
  · intro k _ _
    rfl

/-- Closed-form Moore–Penrose pseudoinverse of `truncatedSVDMatrix D hr` when all leading `r`
singular values are strictly positive: `(U_r * Σ_r * V_rᵀ)⁺ = V_r * Σ_r⁻¹ * U_rᵀ`. -/
theorem pinv_truncatedSVDMatrix {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    (truncatedSVDMatrix D hr).pinv =
      rightSingularCols D (hr.trans (min_le_right m n)) * (sigmaTruncMatrix D hr)⁻¹ *
        (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ := by
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  have hr_n : r ≤ n := hr.trans (min_le_right m n)
  let U_r := leftSingularCols D hr_m
  let V_r := rightSingularCols D hr_n
  let S_r := sigmaTruncMatrix D hr
  have hU : U_rᵀ * U_r = 1 := leftSingularCols_transpose_mul_self hD hr_m
  have hV : V_rᵀ * V_r = 1 := rightSingularCols_transpose_mul_self hD hr_n
  have hdet : IsUnit S_r.det :=
    (Matrix.isUnit_iff_isUnit_det S_r).mp (isUnit_sigmaTruncMatrix_of_pos D hr hpos)
  have hSSinv : S_r * S_r⁻¹ = 1 := S_r.mul_nonsing_inv hdet
  have hSinvS : S_r⁻¹ * S_r = 1 := S_r.nonsing_inv_mul hdet
  have hMG : (U_r * S_r * V_rᵀ) * (V_r * S_r⁻¹ * U_rᵀ) = U_r * U_rᵀ := by
    rw [show (U_r * S_r * V_rᵀ) * (V_r * S_r⁻¹ * U_rᵀ) =
        U_r * (S_r * (V_rᵀ * V_r) * S_r⁻¹) * U_rᵀ by simp only [Matrix.mul_assoc],
      hV, Matrix.mul_one, hSSinv, Matrix.mul_one]
  have hGM : (V_r * S_r⁻¹ * U_rᵀ) * (U_r * S_r * V_rᵀ) = V_r * V_rᵀ := by
    rw [show (V_r * S_r⁻¹ * U_rᵀ) * (U_r * S_r * V_rᵀ) =
        V_r * (S_r⁻¹ * (U_rᵀ * U_r) * S_r) * V_rᵀ by simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, hSinvS, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  change (U_r * S_r * V_rᵀ) * (V_r * S_r⁻¹ * U_rᵀ) * (U_r * S_r * V_rᵀ) = U_r * S_r * V_rᵀ ∧
    (V_r * S_r⁻¹ * U_rᵀ) * (U_r * S_r * V_rᵀ) * (V_r * S_r⁻¹ * U_rᵀ) = V_r * S_r⁻¹ * U_rᵀ ∧
    ((U_r * S_r * V_rᵀ) * (V_r * S_r⁻¹ * U_rᵀ)).IsHermitian ∧
    ((V_r * S_r⁻¹ * U_rᵀ) * (U_r * S_r * V_rᵀ)).IsHermitian
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG, show (U_r * U_rᵀ) * (U_r * S_r * V_rᵀ) =
        U_r * (U_rᵀ * U_r) * S_r * V_rᵀ by simp only [Matrix.mul_assoc], hU, Matrix.mul_one]
  · rw [hGM, show (V_r * V_rᵀ) * (V_r * S_r⁻¹ * U_rᵀ) =
        V_r * (V_rᵀ * V_r) * S_r⁻¹ * U_rᵀ by simp only [Matrix.mul_assoc], hV, Matrix.mul_one]
  · rw [hMG]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self U_r
  · rw [hGM]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self V_r

/-- Full-rank SVD pseudoinverse formula `A.pinv = V_k * Σ_k⁻¹ * U_kᵀ` at `k = A.rank`. -/
theorem pinv_eq_full_svd {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hr_rank : A.rank ≤ min m n) :
    A.pinv =
      rightSingularCols D (hr_rank.trans (min_le_right m n)) *
        (sigmaTruncMatrix D hr_rank)⁻¹ *
        (leftSingularCols D (hr_rank.trans (min_le_left m n)))ᵀ := by
  have hpos : ∀ i : Fin A.rank, 0 < D.s (Fin.castLE hr_rank i) :=
    (forall_pos_sigmaTruncMatrix_iff_le_rank hD hr_rank).mpr le_rfl
  conv_lhs => rw [eq_truncatedSVDMatrix_rank hD hr_rank]
  exact pinv_truncatedSVDMatrix hD hr_rank hpos

/-- Multiplying the rank-`r` truncated SVD on the right by `A.pinv` yields the orthogonal
projector `U_r * U_rᵀ` whenever all leading `r` singular values of `A` are strictly positive. -/
theorem truncatedSVDMatrix_mul_pinv {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) :
    truncatedSVDMatrix D hr * A.pinv =
      leftSingularCols D (hr.trans (min_le_left m n)) *
        (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ := by
  have hrk : r ≤ A.rank := (forall_pos_sigmaTruncMatrix_iff_le_rank hD hr).mp hpos
  have hk : A.rank ≤ min m n := rank_le_min A
  have hr_m : r ≤ m := hr.trans (min_le_left m n)
  have hr_n : r ≤ n := hr.trans (min_le_right m n)
  have hk_m : A.rank ≤ m := hk.trans (min_le_left m n)
  have hk_n : A.rank ≤ n := hk.trans (min_le_right m n)
  have hpos_k : ∀ b : Fin A.rank, 0 < D.s (Fin.castLE hk b) :=
    (forall_pos_sigmaTruncMatrix_iff_le_rank hD hk).mpr le_rfl
  rw [pinv_eq_full_svd hD hk, sigmaTruncMatrix_inv_of_pos D hk hpos_k, truncatedSVDMatrix_def]
  have hV_cross : ∀ (a : Fin r) (b : Fin A.rank),
      ((rightSingularCols D hr_n)ᵀ * rightSingularCols D hk_n) a b =
        if b = Fin.castLE hrk a then 1 else 0 := by
    intro a b
    have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
      ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.1
    have hij := congrFun (congrFun hV (Fin.castLE hr_n a)) (Fin.castLE hk_n b)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff, eq_comm]
      using hij
  have hmid :
      sigmaTruncMatrix D hr * ((rightSingularCols D hr_n)ᵀ * rightSingularCols D hk_n) *
          Matrix.diagonal (fun b : Fin A.rank ↦ (D.s (Fin.castLE hk b))⁻¹) *
          (leftSingularCols D hk_m)ᵀ =
        (leftSingularCols D hr_m)ᵀ := by
    ext a i
    have hrow : ∀ b : Fin A.rank,
        (sigmaTruncMatrix D hr * ((rightSingularCols D hr_n)ᵀ * rightSingularCols D hk_n) *
          Matrix.diagonal (fun c : Fin A.rank ↦ (D.s (Fin.castLE hk c))⁻¹)) a b =
          if b = Fin.castLE hrk a then 1 else 0 := by
      intro b
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [sigmaTruncMatrix_apply, ↓reduceIte, hV_cross a b]
        split_ifs with hab
        · subst hab; rw [mul_one]; exact mul_inv_cancel₀ (hpos a).ne'
        · simp
      · intro c _ hc; simp [hc.symm]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hrk a)]
    · rw [hrow (Fin.castLE hrk a)]; simp
    · intro b _ hb; rw [hrow b, ite_eq_right hb, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [show (leftSingularCols D hr_m * sigmaTruncMatrix D hr * (rightSingularCols D hr_n)ᵀ) *
      (rightSingularCols D hk_n *
        Matrix.diagonal (fun b : Fin A.rank ↦ (D.s (Fin.castLE hk b))⁻¹) *
        (leftSingularCols D hk_m)ᵀ) =
      leftSingularCols D hr_m *
        (sigmaTruncMatrix D hr * ((rightSingularCols D hr_n)ᵀ * rightSingularCols D hk_n) *
          Matrix.diagonal (fun b : Fin A.rank ↦ (D.s (Fin.castLE hk b))⁻¹) *
          (leftSingularCols D hk_m)ᵀ) by simp only [Matrix.mul_assoc], hmid]

/-- Rank-hypothesis version of `truncatedSVDMatrix_mul_pinv` for `r ≤ A.rank`. -/
theorem truncatedSVDMatrix_mul_pinv_of_rank_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {r : ℕ} (hr : r ≤ min m n)
    (hr_rank : r ≤ A.rank) :
    truncatedSVDMatrix D hr * A.pinv =
      leftSingularCols D (hr.trans (min_le_left m n)) *
        (leftSingularCols D (hr.trans (min_le_left m n)))ᵀ :=
  truncatedSVDMatrix_mul_pinv hD hr
    ((forall_pos_sigmaTruncMatrix_iff_le_rank hD hr).mpr hr_rank)

/-- Under a strict singular-value gap `D₁.s ⟨r, hr_lt⟩ < D₁.s ⟨r - 1, _⟩` (`1 ≤ r < min m n`),
the orthogonal projector `U_r * U_rᵀ` onto the leading `r` left singular subspace is independent of
the choice of full SVD `D`. -/
theorem leftSingularCols_mul_transpose_eq_of_gap {m n : ℕ} {D₁ D₂ : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD₁ : D₁.IsFullSVD A) (hD₂ : D₂.IsFullSVD A)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r < min m n)
    (hgap : D₁.s ⟨r, hr_lt⟩ < D₁.s ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_lt⟩) :
    leftSingularCols D₁ (hr_lt.le.trans (min_le_left m n)) *
        (leftSingularCols D₁ (hr_lt.le.trans (min_le_left m n)))ᵀ =
      leftSingularCols D₂ (hr_lt.le.trans (min_le_left m n)) *
        (leftSingularCols D₂ (hr_lt.le.trans (min_le_left m n)))ᵀ := by
  have hs : D₁.s = D₂.s := hD₁.toOrderedThinSVD.singularValues_unique hD₂.toOrderedThinSVD
  have hgap₂ : D₂.s ⟨r, hr_lt⟩ < D₂.s ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr_lt⟩ := by
    simpa only [← hs] using hgap
  have hpos₁ : ∀ i : Fin r, 0 < D₁.s (Fin.castLE hr_lt.le i) := by
    intro i
    have hnonneg : 0 ≤ D₁.s ⟨r, hr_lt⟩ := ((Matrix.FullSVD.isFullSVD_iff D₁ A).mp hD₁).2.2.1 _
    have hanti : Antitone D₁.s := ((Matrix.FullSVD.isFullSVD_iff D₁ A).mp hD₁).2.2.2.1
    refine lt_of_lt_of_le (lt_of_le_of_lt hnonneg hgap) (hanti ?_)
    change (i : ℕ) ≤ r - 1
    omega
  have hpos₂ : ∀ i : Fin r, 0 < D₂.s (Fin.castLE hr_lt.le i) := by
    simpa only [← hs] using hpos₁
  rw [← truncatedSVDMatrix_mul_pinv hD₁ hr_lt.le hpos₁,
    ← truncatedSVDMatrix_mul_pinv hD₂ hr_lt.le hpos₂,
    truncatedSVDMatrix_eq_truncatedSVD_of_gap hD₁ hr1 hr_lt hgap,
    truncatedSVDMatrix_eq_truncatedSVD_of_gap hD₂ hr1 hr_lt hgap₂]

end PseudoinverseAndInverses

/-! ### 5. Rank-Factorization Equivalence, Orthogonal Projectors, and Congruence -/

section RankFactorizationAndProjectors

/-- Rank-factorization equivalence for square matrices: `Y : Matrix (Fin n) (Fin n) ℝ` factors as
`Y = D * E` through `Fin r` if and only if `Y.rank ≤ r`. -/
theorem exists_mul_eq_iff_rank_le {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    (∃ (E : Matrix (Fin r) (Fin n) ℝ) (D : Matrix (Fin n) (Fin r) ℝ), Y = D * E) ↔
      Y.rank ≤ r := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  exact ⟨fun ⟨E, D, h⟩ ↦ ⟨D, E, h⟩, fun ⟨D, E, h⟩ ↦ ⟨E, D, h⟩⟩

/-- For `U : Matrix (Fin n) (Fin r) ℝ` with orthonormal columns (`Uᵀ * U = 1`), the orthogonal
projector `U * Uᵀ` is idempotent: `(U * Uᵀ) * (U * Uᵀ) = U * Uᵀ`. -/
theorem orthonormal_proj_mul_self {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) :
    (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  calc
    (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hU, Matrix.mul_one]

/-- For any `U : Matrix (Fin n) (Fin r) ℝ`, `U * Uᵀ` is symmetric: `(U * Uᵀ)ᵀ = U * Uᵀ`. -/
theorem orthonormal_proj_transpose {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    (U * Uᵀ)ᵀ = U * Uᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of an orthogonal projector `U * Uᵀ` with `Uᵀ * U = 1`:
`‖U * Uᵀ‖ ^ 2 = (r : ℝ)`. -/
theorem frobenius_norm_sq_orthonormal_proj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) :
    ‖U * Uᵀ‖ ^ 2 = (r : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, orthonormal_proj_transpose,
    orthonormal_proj_mul_self U hU, Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm of an orthogonal projector `U * Uᵀ` with `Uᵀ * U = 1`: `‖U * Uᵀ‖ = √r`. -/
theorem frobenius_norm_orthonormal_proj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) :
    ‖U * Uᵀ‖ = Real.sqrt r := by
  rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_orthonormal_proj U hU]

/-- Exact rank of an orthogonal projector `U * Uᵀ` with `Uᵀ * U = 1`: `(U * Uᵀ).rank = r`. -/
theorem rank_orthonormal_proj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) :
    (U * Uᵀ).rank = r := by
  have hU_orth : U.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr hU
  have hle : (U * Uᵀ).rank ≤ U.rank := Matrix.rank_mul_le_left U Uᵀ
  have hge : U.rank ≤ (U * Uᵀ).rank := by
    have hmul : (U * Uᵀ) * U = U := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    conv_lhs => rw [← hmul]
    exact Matrix.rank_mul_le_left (U * Uᵀ) U
  exact (le_antisymm hle hge).trans hU_orth.rank_eq

/-- Congruence of a positive definite matrix `Γ : Matrix (Fin n) (Fin n) ℝ` by a full-row-rank
matrix `E : Matrix (Fin r) (Fin n) ℝ` (`E.rank = r`) is positive definite: `(E * Γ * Eᵀ).PosDef`. -/
theorem posDef_mul_posDef_mul_transpose {n r : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.PosDef) {E : Matrix (Fin r) (Fin n) ℝ} (hE : E.rank = r) :
    (E * Γ * Eᵀ).PosDef := by
  have hinj : Function.Injective E.vecMul :=
    E.rank_eq_card_iff_vecMul_injective.mp (by simpa using hE)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.mul_mul_conjTranspose_same hinj

/-- Congruence of a positive definite matrix `Γ : Matrix (Fin n) (Fin n) ℝ` by a full-row-rank
matrix `E : Matrix (Fin r) (Fin n) ℝ` (`E.rank = r`) is invertible: `IsUnit (E * Γ * Eᵀ)`. -/
theorem isUnit_mul_posDef_mul_transpose {n r : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.PosDef) {E : Matrix (Fin r) (Fin n) ℝ} (hE : E.rank = r) :
    IsUnit (E * Γ * Eᵀ) :=
  (posDef_mul_posDef_mul_transpose hΓ hE).isUnit

/-- A full-rank square real matrix `L : Matrix (Fin n) (Fin n) ℝ` (`L.rank = n`) is a unit. -/
theorem isUnit_of_rank_eq {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.rank = n) :
    IsUnit L := by
  have hprod : IsUnit (L * Lᵀ) := by
    simpa only [Matrix.mul_one] using isUnit_mul_posDef_mul_transpose Matrix.PosDef.one hL
  have hdet : IsUnit (L.det * L.det) := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using
      (Matrix.isUnit_iff_isUnit_det (L * Lᵀ)).mp hprod
  exact (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_of_mul_isUnit_left hdet)

/-- Concrete `Fin 2` non-vacuity witness: the rank-`1` truncated SVD of the `2 × 2` identity
matrix is the Hermitian rank-`1` projector `diag(1, 0)`, which equals its own Moore–Penrose
pseudoinverse and has squared Frobenius approximation error `1`. -/
theorem exists_truncatedSVDMatrix_fin_two :
    ∃ D : Matrix.FullSVD 2 2,
      D.IsFullSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (let hr : 1 ≤ min 2 2 := by decide
       truncatedSVDMatrix D hr = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] ∧
       (truncatedSVDMatrix D hr).pinv = truncatedSVDMatrix D hr ∧
       (open scoped Matrix.Norms.Frobenius in
         ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - truncatedSVDMatrix D hr‖ ^ 2 = 1)) := by
  let D : Matrix.FullSVD 2 2 := ⟨1, fun _ ↦ 1, 1⟩
  have hs : ∀ k, D.s k = 1 := fun _ ↦ rfl
  have hD : D.IsFullSVD (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine (Matrix.FullSVD.isFullSVD_iff D 1).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun _ ↦ zero_le_one, antitone_const, ?_⟩
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.sigmaMatrix_apply, hs]
  refine ⟨D, hD, ?_⟩
  intro hr
  have htr : truncatedSVDMatrix D hr = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, truncatedSVDMatrix_apply, Matrix.one_apply, Fin.ext_iff]
  have hpinv : (truncatedSVDMatrix D hr).pinv = truncatedSVDMatrix D hr := by
    rw [pinv_truncatedSVDMatrix hD hr (fun _ ↦ zero_lt_one),
      sigmaTruncMatrix_inv_of_pos D hr (fun _ ↦ zero_lt_one)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, truncatedSVDMatrix_apply, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff]
  refine ⟨htr, hpinv, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sub_truncatedSVDMatrix_sq hD hr]
  simp [hs, show ({j : Fin (min 2 2) | 1 ≤ (j : ℕ)} : Finset (Fin (min 2 2))).card = 1 from
    by decide]

end RankFactorizationAndProjectors

end Papers.arxiv_2501_14636
