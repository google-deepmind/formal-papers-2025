module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Appendix B.1: Matrix Helpers, Fourier Polynomials, and the Case `N = 1` (`arXiv:2511.23257v1`)

Shared `2 × 2` and `3 × 3` symmetric matrix infrastructure, `[0, 1]` Fourier transforms vs.
Lagrange interpolation polynomials on `{-N, ..., N}`, and Appendix B.1 (`N = 1`) of Alain Connes
and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, lines 1695–1747).

## Main declarations

- **Matrix constructors and `2 × 2` / `3 × 3` positivity characterizations**:
  `mat2`, `mat3`, `det_fin2`,
  `det_fin3`, `posSemidef_mat2_iff`,
  `posSemidef_mat2_iff_trace_det`, `posDef_mat2_iff`,
  `minorsSum3`, `minorsSum3_def`,
  `minorsSum3_eq_sum_principal`, `charpoly_fin3`,
  `posSemidef_mat3_iff`, `posDef_mat3_iff`,
  `posDef_mat3_of_sylvester`,
  `complex_sq_eq_real_iff_nonneg`.
- **Fourier transforms and Lagrange polynomials on `Fin (2 * N + 1)`**:
  `lagrangePoly`, `lagrangePoly_def`,
  `lagrangePoly_one_eq`, `intervalFourier`,
  `intervalFourier_def`, `intervalFourier_mul_prod_eq`,
  `intervalFourier_at_grid`,
  `intervalFourier_roots_real_of_lagrange`,
  `intervalFourier_roots_real_iff_lagrange`.
- **Appendix B.1 (`N = 1`)**:
  `matM`, `lamMinus`, `lamPlus`,
  `Xfun`, `Yfun`, `matM_mulVec_one`,
  `matM_mulVec_Xfun`, `matM_mulVec_Yfun`,
  `matM_charpoly_eval`, `Xfun_pos`,
  `Yfun_mem_Ioo_iff`, `lam_order_of_neg`,
  `lam_order_of_pos`, `lam_order_of_zero`,
  `polyM1`, `polyM1_roots_real_iff`,
  `IsFormN1`, `prop_simplest`,
  `not_prop_simplest_of_smul_one`,
  `exists_active_prop_simplest`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1695–1747:
- Eq. (30) and eigenstructure (`lines 1697–1736`): `matM`, `lamMinus`, `lamPlus`, `Xfun`,
  `Yfun`, `matM_mulVec_one`, `matM_mulVec_Xfun`, `matM_mulVec_Yfun`, `Xfun_pos`,
  `Yfun_mem_Ioo_iff`, `lam_order_of_neg`, `lam_order_of_pos`, `lam_order_of_zero`, `polyM1`,
  `polyM1_roots_real_iff`.
- Proposition B.1 (`lines 1738–1747`): `IsFormN1`, `prop_simplest`,
  `not_prop_simplest_of_smul_one`.

## Formalization notes

1. `Y(c)` (`line 1723`): the fraction `-(-√(c²+2c+9) - c + 3) / (√(c²+2c+9) - c - 3)` has a `0/0`
   removable singularity at `c = 0`; `Yfun c` is defined smoothly as `-(√(c²+2c+9) + c + 1) / 2`
   and agrees with the fraction for `c ≠ 0` (`Yfun_eq_frac`, `denomY_ne_zero`).
2. Proposition B.1 (`line 1738`): requires `R ≠ d • 1`; for `R = d • 1`,
   `![1, -1, 1]` is an extremal eigenvector with non-real zeros `±2π i`
   (`not_prop_simplest_of_smul_one`).
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-! ### 0. Matrix helpers, `2 × 2` / `3 × 3` positivity, and Fourier transforms -/

/-- Explicit `2 × 2` matrix constructor avoiding nested `!![...]` notation. -/
@[expose]
def mat2 {α : Type*} (a00 a01 a10 a11 : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => a00 | 0, 1 => a01
    | 1, 0 => a10 | _, _ => a11

/-- Definitional formula for `mat2`. -/
theorem mat2_def {α : Type*} (a00 a01 a10 a11 : α) :
    mat2 a00 a01 a10 a11 = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => a00 | 0, 1 => a01
      | 1, 0 => a10 | _, _ => a11 := rfl

@[simp, grind =] theorem mat2_apply_zero_zero {α : Type*} (a00 a01 a10 a11 : α) :
    mat2 a00 a01 a10 a11 0 0 = a00 := rfl
@[simp, grind =] theorem mat2_apply_zero_one {α : Type*} (a00 a01 a10 a11 : α) :
    mat2 a00 a01 a10 a11 0 1 = a01 := rfl
@[simp, grind =] theorem mat2_apply_one_zero {α : Type*} (a00 a01 a10 a11 : α) :
    mat2 a00 a01 a10 a11 1 0 = a10 := rfl
@[simp, grind =] theorem mat2_apply_one_one {α : Type*} (a00 a01 a10 a11 : α) :
    mat2 a00 a01 a10 a11 1 1 = a11 := rfl

@[simp, grind =]
theorem mat2_transpose {α : Type*} (a00 a01 a10 a11 : α) :
    (mat2 a00 a01 a10 a11)ᵀ = mat2 a00 a10 a01 a11 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem trace_mat2 {R : Type*} [AddCommMonoid R] (a00 a01 a10 a11 : R) :
    (mat2 a00 a01 a10 a11).trace = a00 + a11 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

@[simp, grind =]
theorem det_mat2 {R : Type*} [CommRing R] (a00 a01 a10 a11 : R) :
    (mat2 a00 a01 a10 a11).det = a00 * a11 - a01 * a10 := by
  rw [Matrix.det_fin_two]; rfl

/-- Explicit `3 × 3` matrix constructor avoiding nested `!![...]` notation. -/
@[expose]
def mat3 {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    Matrix (Fin 3) (Fin 3) α :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22

/-- Definitional formula for `mat3`. -/
theorem mat3_def {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
      | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
      | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22 := rfl

@[simp, grind =]
theorem mat3_apply_zero_zero {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl
@[simp, grind =] theorem mat3_apply_zero_one {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl
@[simp, grind =] theorem mat3_apply_zero_two {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl
@[simp, grind =] theorem mat3_apply_one_zero {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl
@[simp, grind =] theorem mat3_apply_one_one {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl
@[simp, grind =] theorem mat3_apply_one_two {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl
@[simp, grind =] theorem mat3_apply_two_zero {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl
@[simp, grind =] theorem mat3_apply_two_one {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl
@[simp, grind =] theorem mat3_apply_two_two {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

@[simp, grind =]
theorem mat3_transpose {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22)ᵀ =
      mat3 a00 a10 a20 a01 a11 a21 a02 a12 a22 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem trace_mat3 {R : Type*} [AddCommMonoid R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).trace = a00 + a11 + a22 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- Explicit `2 × 2` determinant formula `A 0 0 * A 1 1 - A 0 1 * A 1 0`. -/
theorem det_fin2 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

/-- Explicit `3 × 3` cofactor-expansion determinant formula. -/
theorem det_fin3 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.det = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]; ring

@[simp, grind =]
theorem det_mat3 {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det =
      a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
  rw [det_fin3]; simp

/-- A real `2 × 2` matrix is positive semidefinite if and only if it is symmetric, its diagonal
entries are nonnegative, and its determinant is nonnegative. -/
theorem posSemidef_mat2_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A.PosSemidef ↔ Aᵀ = A ∧ 0 ≤ A 0 0 ∧ 0 ≤ A 1 1 ∧ 0 ≤ A.det := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨hs, hq⟩
    exact ⟨hs, by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq ![1, 0],
      by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq ![0, 1],
      (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, hq⟩).det_nonneg⟩
  · rintro ⟨hs, h00, h11, hdet⟩
    refine ⟨hs, fun x ↦ ?_⟩
    have h10 : A 1 0 = A 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hs
    rw [det_fin2, h10] at hdet
    have hquad : star x ⬝ᵥ (A *ᵥ x) =
        A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h10]; ring
    rw [hquad]
    rcases eq_or_lt_of_le h00 with h0 | h0
    · have h01 : A 0 1 = 0 := by nlinarith [sq_nonneg (A 0 1)]
      rw [← h0, h01]; nlinarith [sq_nonneg (x 1)]
    · have hdet' : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by linarith
      have hmul : A 0 0 * (A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2) =
          (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by ring
      exact nonneg_of_mul_nonneg_right (by rw [hmul]; positivity) h0

/-- A real `2 × 2` matrix is positive semidefinite if and only if it is symmetric and its trace
and determinant are nonnegative. -/
theorem posSemidef_mat2_iff_trace_det {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A.PosSemidef ↔ Aᵀ = A ∧ 0 ≤ A.trace ∧ 0 ≤ A.det := by
  rw [posSemidef_mat2_iff]
  constructor
  · rintro ⟨hs, h00, h11, hdet⟩
    exact ⟨hs, by rw [Matrix.trace, Fin.sum_univ_two]; exact add_nonneg h00 h11, hdet⟩
  · rintro ⟨hs, htr, hdet⟩
    have h10 : A 1 0 = A 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hs
    have htr' : 0 ≤ A 0 0 + A 1 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    have hdet' : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by simpa [det_fin2, h10, sq] using hdet
    exact ⟨hs, by nlinarith [sq_nonneg (A 0 1)], by nlinarith [sq_nonneg (A 0 1)], hdet⟩

/-- Sylvester's criterion for real `2 × 2` positive definite matrices. -/
theorem posDef_mat2_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A.PosDef ↔ Aᵀ = A ∧ 0 < A 0 0 ∧ 0 < A.det := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨hs, hq⟩
    have hp : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hs, hq⟩
    have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    exact ⟨hs, by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq hne, hp.det_pos⟩
  · rintro ⟨hs, h00, hdet⟩
    refine ⟨hs, fun x hx ↦ ?_⟩
    have h10 : A 1 0 = A 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hs
    rw [det_fin2, h10] at hdet
    have hdet' : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by linarith
    have hquad : star x ⬝ᵥ (A *ᵥ x) =
        A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, h10]; ring
    rw [hquad]
    have hmul : A 0 0 * (A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2) =
        (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by ring
    refine pos_of_mul_pos_right ?_ h00.le
    rw [hmul]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      rw [hx1]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)]
    · linarith [mul_pos hdet' (sq_pos_of_ne_zero hx1), sq_nonneg (A 0 0 * x 0 + A 0 1 * x 1)]

/-- Sum of the three `2 × 2` principal minors of a `3 × 3` real matrix. -/
@[expose]
def minorsSum3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- Definitional formula for `minorsSum3`. -/
theorem minorsSum3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    minorsSum3 A = (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
      (A 0 0 * A 2 2 - A 0 2 * A 2 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) := rfl

@[simp, grind =]
theorem minorsSum3_mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    minorsSum3 (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) =
      (a00 * a11 - a01 * a10) + (a00 * a22 - a02 * a20) + (a11 * a22 - a12 * a21) := rfl

/-- `minorsSum3 A` equals the sum of the determinants of the three `2 × 2` principal submatrices
obtained by deleting row and column `k` for `k : Fin 3`. -/
theorem minorsSum3_eq_sum_principal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    minorsSum3 A = ∑ k : Fin 3, (A.submatrix k.succAbove k.succAbove).det := by
  rw [minorsSum3_def, Fin.sum_univ_three, det_fin2, det_fin2, det_fin2]
  simp only [Matrix.submatrix_apply]
  have h0 : (0 : Fin 3).succAbove 0 = 1 ∧ (0 : Fin 3).succAbove 1 = 2 := ⟨rfl, rfl⟩
  have h1 : (1 : Fin 3).succAbove 0 = 0 ∧ (1 : Fin 3).succAbove 1 = 2 := ⟨rfl, rfl⟩
  have h2 : (2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1 := ⟨rfl, rfl⟩
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]; ring

/-- For any positive semidefinite `3 × 3` real matrix `A`, `0 ≤ minorsSum3 A`. -/
theorem minorsSum3_nonneg_of_posSemidef {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosSemidef) : 0 ≤ minorsSum3 A := by
  rw [minorsSum3_eq_sum_principal]
  exact Finset.sum_nonneg fun k _ ↦ (hA.submatrix k.succAbove).det_nonneg

/-- Characteristic polynomial expansion of a `3 × 3` real matrix in terms of `trace`,
`minorsSum3`, and `det`. -/
theorem charpoly_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly = Polynomial.X ^ 3 - Polynomial.C A.trace * Polynomial.X ^ 2 +
      Polynomial.C (minorsSum3 A) * Polynomial.X - Polynomial.C A.det := by
  refine Polynomial.funext fun x ↦ ?_
  rw [Matrix.eval_charpoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [det_fin3, det_fin3, minorsSum3_def]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
    Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  norm_num; ring

/-- A real `3 × 3` matrix is positive semidefinite if and only if it is symmetric and its trace,
sum of `2 × 2` principal minors `minorsSum3`, and determinant are nonnegative. -/
theorem posSemidef_mat3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A.PosSemidef ↔ Aᵀ = A ∧ 0 ≤ A.trace ∧ 0 ≤ minorsSum3 A ∧ 0 ≤ A.det := by
  constructor
  · intro hA
    have htr : 0 ≤ A.trace := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i
    exact ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, htr,
      minorsSum3_nonneg_of_posSemidef hA, hA.det_nonneg⟩
  · rintro ⟨hsym, htr, hmin, hdet⟩
    have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
    rw [hA.posSemidef_iff_eigenvalues_nonneg]
    intro i; by_contra hi
    have hlt : hA.eigenvalues i < 0 := not_le.mp hi
    have heval0 : A.charpoly.eval (hA.eigenvalues i) = 0 := by
      rw [hA.charpoly_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [charpoly_fin3] at heval0
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at heval0
    linarith [Odd.pow_neg (by decide : Odd 3) hlt, mul_nonneg htr (sq_nonneg (hA.eigenvalues i)),
      mul_nonpos_of_nonneg_of_nonpos hmin hlt.le]

/-- A real `3 × 3` matrix is positive definite if and only if it is symmetric and its trace,
sum of `2 × 2` principal minors `minorsSum3`, and determinant are strictly positive. -/
theorem posDef_mat3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A.PosDef ↔ Aᵀ = A ∧ 0 < A.trace ∧ 0 < minorsSum3 A ∧ 0 < A.det := by
  constructor
  · intro hA
    have htr : 0 < A.trace := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) Finset.univ_nonempty
    have hmin : 0 < minorsSum3 A := by
      rw [minorsSum3_eq_sum_principal]
      exact Finset.sum_pos
        (fun k _ ↦ (hA.submatrix (Fin.strictMono_succAbove k).injective).det_pos)
        Finset.univ_nonempty
    exact ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, htr, hmin, hA.det_pos⟩
  · rintro ⟨hsym, htr, hmin, hdet⟩
    have hpsd : A.PosSemidef := posSemidef_mat3_iff.mpr ⟨hsym, htr.le, hmin.le, hdet.le⟩
    rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
    intro i
    refine lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun h0 ↦ hdet.ne' ?_
    rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← h0])

/-- Lower-right Sylvester criterion for `3 × 3` real symmetric positive definite matrices. -/
theorem posDef_mat3_of_sylvester {A : Matrix (Fin 3) (Fin 3) ℝ} (hsym : Aᵀ = A)
    (h11 : 0 < A 1 1) (hm12 : 0 < A 1 1 * A 2 2 - A 1 2 * A 2 1) (hdet : 0 < A.det) :
    A.PosDef := by
  have h10 : A 1 0 = A 0 1 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hsym
  have h20 : A 2 0 = A 0 2 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) hsym
  have h21 : A 2 1 = A 1 2 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) hsym
  let m12 := A 1 1 * A 2 2 - A 1 2 * A 2 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := mat2 (A 1 1) (A 1 2) (A 2 1) (A 2 2)
  have hB : B.PosDef := posDef_mat2_iff.mpr ⟨by simp [B, h21], h11, by simpa [B] using hm12⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun x hx ↦ ?_
  let y : Fin 2 → ℝ := ![m12 * x 1 + (A 0 1 * A 2 2 - A 0 2 * A 1 2) * x 0,
    m12 * x 2 + (A 0 2 * A 1 1 - A 0 1 * A 1 2) * x 0]
  have hid : m12 ^ 2 * (star x ⬝ᵥ (A *ᵥ x)) = m12 * A.det * x 0 ^ 2 + star y ⬝ᵥ (B *ᵥ y) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
      B, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mat2_apply_zero_zero,
      mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
    rw [det_fin3]; simp only [m12, h10, h20, h21]; ring
  refine pos_of_mul_pos_right ?_ (sq_nonneg m12)
  rw [hid]
  by_cases hx0 : x 0 = 0
  · have hy_ne : y ≠ 0 := fun hy0 ↦ by
      have hx1 := (mul_eq_zero.mp (by simpa [y, hx0] using congrFun hy0 0)).resolve_left hm12.ne'
      have hx2 := (mul_eq_zero.mp (by simpa [y, hx0] using congrFun hy0 1)).resolve_left hm12.ne'
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
    rw [hx0, sq, mul_zero, mul_zero, zero_add]; exact hB.dotProduct_mulVec_pos hy_ne
  · linarith [mul_pos (mul_pos hm12 hdet) (sq_pos_of_ne_zero hx0),
      hB.posSemidef.dotProduct_mulVec_nonneg y]

/-- For `r : ℝ`, every complex solution of `s ^ 2 = r` is real if and only if `0 ≤ r`. -/
theorem complex_sq_eq_real_iff_nonneg {r : ℝ} :
    (∀ s : ℂ, s ^ 2 = (r : ℂ) → s.im = 0) ↔ 0 ≤ r := by
  constructor
  · intro h; by_contra hr
    have hr' : 0 < -r := by linarith
    let s : ℂ := Real.sqrt (-r) * Complex.I
    have hs : s ^ 2 = (r : ℂ) := by
      simp only [s, mul_pow, Complex.I_sq, mul_neg, mul_one, ← Complex.ofReal_pow,
        Real.sq_sqrt hr'.le]
      push_cast; ring
    have him := h s hs
    simp only [s, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at him
    exact (Real.sqrt_pos.mpr hr').ne' him
  · intro hr s hs
    have hfact : (s - (Real.sqrt r : ℂ)) * (s + (Real.sqrt r : ℂ)) = 0 := by
      have hsq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
      linear_combination hs - hsq
    rcases mul_eq_zero.mp hfact with h1 | h2
    · rw [sub_eq_zero.mp h1]; simp
    · rw [eq_neg_of_add_eq_zero_left h2]; simp

/-- Lagrange interpolation polynomial `∑ k, ξ_k ∏_{j ≠ k} (s - 2 π j)` for `j, k ∈ {-N, ..., N}`
indexed by `Fin (2 * N + 1)`. -/
@[expose]
def lagrangePoly (N : ℕ) (ξ : Fin (2 * N + 1) → ℝ) (s : ℂ) : ℂ :=
  ∑ k : Fin (2 * N + 1),
    (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * Real.pi * ((j : ℤ) - (N : ℤ)))

/-- Definitional formula for `lagrangePoly`. -/
theorem lagrangePoly_def (N : ℕ) (ξ : Fin (2 * N + 1) → ℝ) (s : ℂ) :
    lagrangePoly N ξ s = ∑ k : Fin (2 * N + 1),
      (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * Real.pi * ((j : ℤ) - (N : ℤ))) := rfl

@[simp, grind =]
theorem lagrangePoly_smul (N : ℕ) (α : ℝ) (ξ : Fin (2 * N + 1) → ℝ) (s : ℂ) :
    lagrangePoly N (α • ξ) s = (α : ℂ) * lagrangePoly N ξ s := by
  simp only [lagrangePoly_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Explicit three-term expansion of `lagrangePoly 1 ξ s` for `ξ : Fin 3 → ℝ`. -/
theorem lagrangePoly_one_eq (ξ : Fin 3 → ℝ) (s : ℂ) :
    lagrangePoly 1 ξ s =
      (ξ 0 : ℂ) * s * (s - 2 * Real.pi) +
        (ξ 1 : ℂ) * (s + 2 * Real.pi) * (s - 2 * Real.pi) +
        (ξ 2 : ℂ) * (s + 2 * Real.pi) * s := by
  rw [lagrangePoly_def, Fin.sum_univ_three]
  simp only [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num; ring

/-- Fourier transform `∫_0^1 (∑ k, ξ_k exp(2π i k x)) exp(-i s x) dx` on `[0, 1]` for
`k ∈ {-N, ..., N}` indexed by `Fin (2 * N + 1)`. -/
@[expose]
def intervalFourier (N : ℕ) (ξ : Fin (2 * N + 1) → ℝ) (s : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    (∑ k : Fin (2 * N + 1),
      (ξ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (N : ℤ)) * x)) *
      Complex.exp (-Complex.I * s * x)

/-- Definitional formula for `intervalFourier`. -/
theorem intervalFourier_def (N : ℕ) (ξ : Fin (2 * N + 1) → ℝ) (s : ℂ) :
    intervalFourier N ξ s = ∫ x in (0 : ℝ)..1,
      (∑ k : Fin (2 * N + 1),
        (ξ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (N : ℤ)) * x)) *
        Complex.exp (-Complex.I * s * x) := rfl

@[simp, grind =]
theorem intervalFourier_smul (N : ℕ) (α : ℝ) (ξ : Fin (2 * N + 1) → ℝ) (s : ℂ) :
    intervalFourier N (α • ξ) s = (α : ℂ) * intervalFourier N ξ s := by
  rw [intervalFourier_def, intervalFourier_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma intervalIntegral_exp_freq (k : ℤ) (s : ℂ) :
    (∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * k * x) * Complex.exp (-Complex.I * s * x)) =
      if s = 2 * Real.pi * (k : ℂ) then 1
      else 2 * Complex.exp (-Complex.I * s / 2) * Complex.sin (s / 2) /
        (s - 2 * Real.pi * (k : ℂ)) := by
  have hint : (fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * k * x) * Complex.exp (-Complex.I * s * x)) =
      fun x : ℝ ↦ Complex.exp ((Complex.I * (2 * Real.pi * (k : ℂ) - s)) * x) := by
    ext x; rw [← Complex.exp_add]; congr 1; ring
  rw [hint]
  by_cases hs : s = 2 * Real.pi * (k : ℂ)
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    have hc : Complex.I * (2 * Real.pi * (k : ℂ) - s) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (Ne.symm hs))
    rw [integral_exp_mul_complex hc]
    have hexp_k : Complex.exp (Complex.I * (2 * Real.pi * (k : ℂ) - s)) =
        Complex.exp (-Complex.I * s) := by
      rw [show Complex.I * (2 * Real.pi * (k : ℂ) - s) =
          (k : ℂ) * (2 * Real.pi * Complex.I) + (-Complex.I * s) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hnum : 2 * Complex.exp (-Complex.I * s / 2) * Complex.sin (s / 2) =
        (Complex.exp (-Complex.I * s) - 1) * Complex.I := by
      rw [Complex.sin]
      have h1 : Complex.exp (-Complex.I * s / 2) * Complex.exp (-(s / 2) * Complex.I) =
          Complex.exp (-Complex.I * s) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (-Complex.I * s / 2) * Complex.exp (s / 2 * Complex.I) = 1 := by
        rw [← Complex.exp_add, show -Complex.I * s / 2 + s / 2 * Complex.I = 0 by ring,
          Complex.exp_zero]
      linear_combination Complex.I * h1 - Complex.I * h2
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hexp_k, hnum]
    have hsk : s - 2 * Real.pi * (k : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    rw [div_eq_div_iff hc hsk]
    linear_combination ((Complex.exp (-Complex.I * s) - 1) * (s - 2 * Real.pi * (k : ℂ))) *
      Complex.I_sq

/-- Relationship between `intervalFourier` and `lagrangePoly` off the grid `2 π ℤ`. -/
theorem intervalFourier_mul_prod_eq (N : ℕ) (ξ : Fin (2 * N + 1) → ℝ) {s : ℂ}
    (hs : ∀ j : Fin (2 * N + 1), s ≠ 2 * Real.pi * ((j : ℤ) - (N : ℤ))) :
    intervalFourier N ξ s * ∏ j : Fin (2 * N + 1), (s - 2 * Real.pi * ((j : ℤ) - (N : ℤ))) =
      2 * Complex.exp (-Complex.I * s / 2) * Complex.sin (s / 2) * lagrangePoly N ξ s := by
  have hsum : intervalFourier N ξ s = ∑ k : Fin (2 * N + 1),
      (ξ k : ℂ) * (2 * Complex.exp (-Complex.I * s / 2) * Complex.sin (s / 2) /
        (s - 2 * Real.pi * ((k : ℤ) - (N : ℤ)))) := by
    rw [intervalFourier_def]
    have hfun : (fun x : ℝ ↦ (∑ k : Fin (2 * N + 1), (ξ k : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (N : ℤ)) * x)) *
        Complex.exp (-Complex.I * s * x)) = fun x : ℝ ↦ ∑ k : Fin (2 * N + 1),
        (ξ k : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (N : ℤ)) * x) *
          Complex.exp (-Complex.I * s * x)) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have hk := intervalIntegral_exp_freq ((k : ℤ) - (N : ℤ)) s
      have hne : s ≠ 2 * Real.pi * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) := by simpa using hs k
      simp only [hne, ↓reduceIte] at hk
      simpa using congrArg ((ξ k : ℂ) * ·) hk
    · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsum, Finset.sum_mul, lagrangePoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : (s - 2 * Real.pi * ((k : ℤ) - (N : ℤ))) *
      ∏ j ∈ Finset.univ.erase k, (s - 2 * Real.pi * ((j : ℤ) - (N : ℤ))) =
      ∏ j : Fin (2 * N + 1), (s - 2 * Real.pi * ((j : ℤ) - (N : ℤ))) :=
    Finset.mul_prod_erase Finset.univ
      (fun j : Fin (2 * N + 1) ↦ s - 2 * Real.pi * ((j : ℤ) - (N : ℤ))) (Finset.mem_univ k)
  have hsk : s - 2 * Real.pi * ((k : ℤ) - (N : ℤ)) ≠ 0 := sub_ne_zero.mpr (hs k)
  rw [← hfac]; field_simp

/-- Grid evaluation of `intervalFourier` at `s = 2 π (m - N)`. -/
theorem intervalFourier_at_grid (N : ℕ) (ξ : Fin (2 * N + 1) → ℝ) (m : Fin (2 * N + 1)) :
    intervalFourier N ξ (2 * Real.pi * ((m : ℤ) - (N : ℤ))) = (ξ m : ℂ) := by
  rw [intervalFourier_def]
  have hfun : (fun x : ℝ ↦ (∑ k : Fin (2 * N + 1), (ξ k : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (N : ℤ)) * x)) *
      Complex.exp (-Complex.I * (2 * Real.pi * ((m : ℤ) - (N : ℤ))) * x)) =
      fun x : ℝ ↦ ∑ k : Fin (2 * N + 1),
        (ξ k : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (N : ℤ)) * x) *
          Complex.exp (-Complex.I * (2 * Real.pi * ((m : ℤ) - (N : ℤ))) * x)) := by
    ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single m]
    · rw [intervalIntegral.integral_const_mul]
      have hk := intervalIntegral_exp_freq ((m : ℤ) - (N : ℤ))
        (2 * Real.pi * ((m : ℤ) - (N : ℤ)))
      simp only [Int.cast_sub, Int.cast_natCast, ↓reduceIte] at hk
      rw [show ∫ x in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) - (N : ℤ)) * x) *
            Complex.exp (-Complex.I * (2 * Real.pi * ((m : ℤ) - (N : ℤ))) * x) = 1 from by
        simpa using hk, mul_one]
    · intro k _ hkm
      rw [intervalIntegral.integral_const_mul]
      have hk := intervalIntegral_exp_freq ((k : ℤ) - (N : ℤ))
        (2 * Real.pi * ((m : ℤ) - (N : ℤ)))
      have hne : (2 * Real.pi * ((m : ℤ) - (N : ℤ)) : ℂ) ≠
          2 * Real.pi * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) := by
        intro heq
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (2 : ℝ) * Real.pi ≠ 0)
        have hm' := mul_left_cancel₀ hpi heq
        push_cast at hm'
        have hm'' : (m : ℤ) = (k : ℤ) := Int.cast_injective (by linear_combination hm')
        exact hkm (Fin.ext (by omega)).symm
      simp only [hne, ↓reduceIte] at hk
      have hsin : Complex.sin (2 * Real.pi * ((m : ℤ) - (N : ℤ)) / 2) = 0 := by
        have harg : (2 * Real.pi * ((m : ℤ) - (N : ℤ)) / 2 : ℂ) =
            (((m : ℤ) - (N : ℤ) : ℤ) : ℂ) * Real.pi := by push_cast; ring
        rw [harg, Complex.sin_int_mul_pi]
      rw [hsin, mul_zero, zero_div] at hk
      simpa using congrArg ((ξ k : ℂ) * ·) hk
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- If all complex roots of `lagrangePoly N ξ` are real, then all complex zeros of
`intervalFourier N ξ` are real. -/
theorem intervalFourier_roots_real_of_lagrange {N : ℕ} {ξ : Fin (2 * N + 1) → ℝ}
    (h : ∀ s : ℂ, lagrangePoly N ξ s = 0 → s.im = 0) :
    ∀ s : ℂ, intervalFourier N ξ s = 0 → s.im = 0 := by
  intro s hs
  by_cases hgrid : ∃ j : Fin (2 * N + 1), s = 2 * Real.pi * ((j : ℤ) - (N : ℤ))
  · obtain ⟨j, rfl⟩ := hgrid; simp
  · push Not at hgrid
    have hmul := intervalFourier_mul_prod_eq N ξ hgrid
    rw [hs, zero_mul] at hmul
    have hexp : 2 * Complex.exp (-Complex.I * s / 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
    rcases mul_eq_zero.mp hmul.symm with hsin | hlag
    · rcases mul_eq_zero.mp hsin with h0 | hsin0
      · exact absurd h0 hexp
      · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin0
        rw [show s = 2 * (k : ℂ) * Real.pi by linear_combination 2 * hk]; simp
    · exact h s hlag

/-- Reality of all complex zeros of `intervalFourier N ξ` is equivalent to reality of all complex
roots of `lagrangePoly N ξ`. -/
theorem intervalFourier_roots_real_iff_lagrange {N : ℕ} {ξ : Fin (2 * N + 1) → ℝ} :
    (∀ s : ℂ, intervalFourier N ξ s = 0 → s.im = 0) ↔
      (∀ s : ℂ, lagrangePoly N ξ s = 0 → s.im = 0) := by
  refine ⟨fun h s hs ↦ ?_, intervalFourier_roots_real_of_lagrange⟩
  by_cases hgrid : ∃ j : Fin (2 * N + 1), s = 2 * Real.pi * ((j : ℤ) - (N : ℤ))
  · obtain ⟨j, rfl⟩ := hgrid; simp
  · push Not at hgrid
    have hmul := intervalFourier_mul_prod_eq N ξ hgrid
    rw [hs, mul_zero, mul_eq_zero] at hmul
    have hprod_ne : (∏ j : Fin (2 * N + 1), (s - 2 * Real.pi * ((j : ℤ) - (N : ℤ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hgrid j)
    exact h s (hmul.resolve_right hprod_ne)

/-! ### 1. Appendix B.1: Case `N = 1` (lines 1697–1747) -/

/-- The `3 × 3` symmetric model matrix `M(c)` with diagonal `(0, c, 0)` and off-diagonal entries
`-1`. -/
@[expose]
def matM (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 0 (-1) (-1) (-1) c (-1) (-1) (-1) 0

/-- Definitional formula for `matM`. -/
theorem matM_def (c : ℝ) : matM c = mat3 0 (-1) (-1) (-1) c (-1) (-1) (-1) 0 := rfl

@[simp, grind =]
theorem matM_apply (c : ℝ) (i j : Fin 3) :
    matM c i j = if i = j then (if i = 1 then c else 0) else -1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `matM c` is symmetric for every `c : ℝ`. -/
theorem matM_transpose (c : ℝ) : (matM c)ᵀ = matM c := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `matM c` is Hermitian for every `c : ℝ`. -/
theorem matM_isHermitian (c : ℝ) : (matM c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (matM_transpose c)

/-- The smaller even-subspace eigenvalue `x(c) = (c - 1 - √(c² + 2c + 9)) / 2` of `M(c)`. -/
@[expose]
def lamMinus (c : ℝ) : ℝ := (c - 1 - Real.sqrt (c ^ 2 + 2 * c + 9)) / 2

/-- Definitional formula for `lamMinus`. -/
theorem lamMinus_def (c : ℝ) : lamMinus c = (c - 1 - Real.sqrt (c ^ 2 + 2 * c + 9)) / 2 := rfl

/-- The larger even-subspace eigenvalue `y(c) = (c - 1 + √(c² + 2c + 9)) / 2` of `M(c)`. -/
@[expose]
def lamPlus (c : ℝ) : ℝ := (c - 1 + Real.sqrt (c ^ 2 + 2 * c + 9)) / 2

/-- Definitional formula for `lamPlus`. -/
theorem lamPlus_def (c : ℝ) : lamPlus c = (c - 1 + Real.sqrt (c ^ 2 + 2 * c + 9)) / 2 := rfl

/-- Middle component `X(c)` of the eigenvector `(1, X(c), 1)` of `M(c)` for `lamMinus c`. -/
@[expose]
def Xfun (c : ℝ) : ℝ :=
  -(-Real.sqrt (c ^ 2 + 2 * c + 9) + c - 3) / (Real.sqrt (c ^ 2 + 2 * c + 9) + c + 3)

/-- Definitional formula for `Xfun`. -/
theorem Xfun_def (c : ℝ) :
    Xfun c = -(-Real.sqrt (c ^ 2 + 2 * c + 9) + c - 3) /
      (Real.sqrt (c ^ 2 + 2 * c + 9) + c + 3) := rfl

/-- Middle component `Y(c)` of the eigenvector `(1, Y(c), 1)` of `M(c)` for `lamPlus c`,
extended smoothly across the `0 / 0` removable singularity at `c = 0` (`Yfun 0 = -2`). -/
@[expose]
def Yfun (c : ℝ) : ℝ := -(Real.sqrt (c ^ 2 + 2 * c + 9) + c + 1) / 2

/-- Definitional formula for `Yfun`. -/
theorem Yfun_def (c : ℝ) : Yfun c = -(Real.sqrt (c ^ 2 + 2 * c + 9) + c + 1) / 2 := rfl

private lemma discM_pos (c : ℝ) : 0 < c ^ 2 + 2 * c + 9 := by nlinarith

private lemma discM_sq (c : ℝ) : Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 = c ^ 2 + 2 * c + 9 :=
  Real.sq_sqrt (discM_pos c).le

/-- The denominator `√(c² + 2c + 9) + c + 3` of `X(c)` is strictly positive for all `c : ℝ`. -/
theorem denomX_pos (c : ℝ) : 0 < Real.sqrt (c ^ 2 + 2 * c + 9) + c + 3 := by
  have hsq := discM_sq c
  have hpos : 0 < Real.sqrt (c ^ 2 + 2 * c + 9) := Real.sqrt_pos.mpr (discM_pos c)
  by_cases hc : c + 3 ≥ 0
  · linarith
  · have habs := sq_lt_sq.mp (show (c + 3) ^ 2 < Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 by nlinarith)
    rw [abs_of_pos hpos, abs_of_neg (not_le.mp hc)] at habs; linarith

/-- The denominator `√(c² + 2c + 9) - c - 3` of the rational expression for `Y(c)` is nonzero
for every `c ≠ 0`. -/
theorem denomY_ne_zero {c : ℝ} (hc : c ≠ 0) : Real.sqrt (c ^ 2 + 2 * c + 9) - c - 3 ≠ 0 := by
  intro h
  have heq : Real.sqrt (c ^ 2 + 2 * c + 9) = c + 3 := by linarith
  have hsq : (c + 3) ^ 2 = c ^ 2 + 2 * c + 9 := by rw [← heq, discM_sq c]
  exact hc (by linarith)

/-- Simplified polynomial-radical form `Xfun c = (√(c² + 2c + 9) - c - 1) / 2`. -/
theorem Xfun_eq (c : ℝ) : Xfun c = (Real.sqrt (c ^ 2 + 2 * c + 9) - c - 1) / 2 := by
  rw [Xfun_def, div_eq_div_iff (denomX_pos c).ne' two_ne_zero]
  linear_combination -(discM_sq c)

/-- For `c ≠ 0`, `Yfun c` agrees with `-(-√(c² + 2c + 9) - c + 3) / (√(c² + 2c + 9) - c - 3)`. -/
theorem Yfun_eq_frac {c : ℝ} (hc : c ≠ 0) :
    Yfun c = -(-Real.sqrt (c ^ 2 + 2 * c + 9) - c + 3) /
      (Real.sqrt (c ^ 2 + 2 * c + 9) - c - 3) := by
  rw [Yfun_def, div_eq_div_iff two_ne_zero (denomY_ne_zero hc)]
  linear_combination -(discM_sq c)

/-- `(-1, 0, 1)` is an eigenvector of `M(c)` with eigenvalue `1`. -/
theorem matM_mulVec_one (c : ℝ) : matM c *ᵥ ![-1, 0, 1] = (1 : ℝ) • ![-1, 0, 1] := by
  rw [funext_iff, forall_fin3]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `(1, X(c), 1)` is an eigenvector of `M(c)` with eigenvalue `lamMinus c`. -/
theorem matM_mulVec_Xfun (c : ℝ) :
    matM c *ᵥ ![1, Xfun c, 1] = lamMinus c • ![1, Xfun c, 1] := by
  rw [Xfun_eq, lamMinus_def, funext_iff, forall_fin3]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matM_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  norm_num; exact ⟨by ring, by linear_combination (1 / 4) * discM_sq c, by ring⟩

/-- `(1, Y(c), 1)` is an eigenvector of `M(c)` with eigenvalue `lamPlus c`. -/
theorem matM_mulVec_Yfun (c : ℝ) :
    matM c *ᵥ ![1, Yfun c, 1] = lamPlus c • ![1, Yfun c, 1] := by
  rw [Yfun_def, lamPlus_def, funext_iff, forall_fin3]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matM_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
  norm_num; exact ⟨by ring, by linear_combination (1 / 4) * discM_sq c, by ring⟩

/-- Characteristic polynomial factorization of `M(c)` into `(t - 1)(t - x(c))(t - y(c))`. -/
theorem matM_charpoly_eval (c t : ℝ) :
    (matM c).charpoly.eval t = (t - 1) * (t - lamMinus c) * (t - lamPlus c) := by
  rw [Matrix.eval_charpoly, det_fin3, lamMinus_def, lamPlus_def]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, matM_apply, Fin.isValue]
  norm_num; linear_combination (1 / 4) * (t - 1) * discM_sq c

/-- `X(c) > 0` for every `c : ℝ`. -/
theorem Xfun_pos (c : ℝ) : 0 < Xfun c := by
  rw [Xfun_eq]
  have hsq := discM_sq c
  have hpos : 0 < Real.sqrt (c ^ 2 + 2 * c + 9) := Real.sqrt_pos.mpr (discM_pos c)
  have hlt : (c + 1) ^ 2 < Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 := by nlinarith
  nlinarith [sq_lt_sq.mp hlt, abs_of_pos hpos, le_abs_self (c + 1)]

/-- `-2 < Y(c) < 0` holds if and only if `c < 0`. -/
theorem Yfun_mem_Ioo_iff (c : ℝ) : (-2 < Yfun c ∧ Yfun c < 0) ↔ c < 0 := by
  rw [Yfun_def]
  have hsq := discM_sq c
  have hpos : 0 < Real.sqrt (c ^ 2 + 2 * c + 9) := Real.sqrt_pos.mpr (discM_pos c)
  have hgt : -(c + 1) < Real.sqrt (c ^ 2 + 2 * c + 9) := by
    have ha := sq_lt_sq.mp (show (c + 1) ^ 2 < Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 by nlinarith)
    rw [abs_of_pos hpos] at ha; linarith [neg_le_abs (c + 1)]
  constructor
  · intro ⟨h1, _⟩
    have hsq' := pow_lt_pow_left₀ (show Real.sqrt (c ^ 2 + 2 * c + 9) < 3 - c by linarith)
      hpos.le two_ne_zero
    nlinarith
  · intro hc
    refine ⟨?_, by linarith⟩
    have ha := sq_lt_sq.mp (show Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 < (3 - c) ^ 2 by nlinarith)
    rw [abs_of_pos hpos, abs_of_pos (by linarith)] at ha; linarith

/-- For `c < 0`, the eigenvalues of `M(c)` satisfy `lamMinus c < lamPlus c < 1`. -/
theorem lam_order_of_neg {c : ℝ} (hc : c < 0) :
    lamMinus c < lamPlus c ∧ lamPlus c < 1 := by
  rw [lamMinus_def, lamPlus_def]
  have hpos : 0 < Real.sqrt (c ^ 2 + 2 * c + 9) := Real.sqrt_pos.mpr (discM_pos c)
  refine ⟨by linarith, ?_⟩
  have ha := sq_lt_sq.mp
    (show Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 < (3 - c) ^ 2 by nlinarith [discM_sq c])
  rw [abs_of_pos hpos, abs_of_pos (by linarith)] at ha; linarith

/-- For `0 < c`, the eigenvalues of `M(c)` satisfy `lamMinus c < 1 < lamPlus c`. -/
theorem lam_order_of_pos {c : ℝ} (hc : 0 < c) :
    lamMinus c < 1 ∧ 1 < lamPlus c := by
  rw [lamMinus_def, lamPlus_def]
  have hpos : 0 < Real.sqrt (c ^ 2 + 2 * c + 9) := Real.sqrt_pos.mpr (discM_pos c)
  have hsq := discM_sq c
  constructor
  · have ha := sq_lt_sq.mp (show (c - 3) ^ 2 < Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 by nlinarith)
    rw [abs_of_pos hpos] at ha; linarith [le_abs_self (c - 3)]
  · have ha := sq_lt_sq.mp (show (3 - c) ^ 2 < Real.sqrt (c ^ 2 + 2 * c + 9) ^ 2 by nlinarith)
    rw [abs_of_pos hpos] at ha; linarith [le_abs_self (3 - c)]

/-- At `c = 0`, `lamMinus 0 = -2` and `lamPlus 0 = 1`, so `lamMinus 0 < lamPlus 0`. -/
theorem lam_order_of_zero :
    lamMinus 0 = -2 ∧ lamPlus 0 = 1 ∧ lamMinus 0 < lamPlus 0 := by
  have h9 : Real.sqrt (0 ^ 2 + 2 * 0 + 9) = 3 := by
    rw [show (0 ^ 2 + 2 * 0 + 9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [lamMinus_def, lamPlus_def, h9]; norm_num

/-- The quadratic polynomial `s^2 (-x) - 2 s^2 + 4 π^2 x` associated to `(1, x, 1)`. -/
@[expose]
def polyM1 (x : ℝ) (s : ℂ) : ℂ := s ^ 2 * (-x) - 2 * s ^ 2 + 4 * Real.pi ^ 2 * x

/-- Definitional formula for `polyM1`. -/
theorem polyM1_def (x : ℝ) (s : ℂ) :
    polyM1 x s = s ^ 2 * (-x) - 2 * s ^ 2 + 4 * Real.pi ^ 2 * x := rfl

/-- `lagrangePoly 1 ![1, x, 1] s = -polyM1 x s`. -/
theorem lagrangePoly_one_vec (x : ℝ) (s : ℂ) :
    lagrangePoly 1 ![1, x, 1] s = -polyM1 x s := by
  rw [lagrangePoly_one_eq, polyM1_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one]
  ring

/-- `polyM1 x` has all complex roots on `ℝ` if and only if `0 ≤ x * (x + 2)`. -/
theorem polyM1_roots_real_iff (x : ℝ) :
    (∀ s : ℂ, polyM1 x s = 0 → s.im = 0) ↔ 0 ≤ x * (x + 2) := by
  by_cases hx : x = -2
  · subst hx
    have hpol : ∀ s : ℂ, polyM1 (-2) s = -(8 * (Real.pi : ℂ) ^ 2) := fun s ↦ by
      rw [polyM1_def]; push_cast; ring
    have hne : (8 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2).ne'
    simp [hpol, hne]
  · have hx2 : x + 2 ≠ 0 := fun h ↦ hx (by linarith)
    have hdenC : (x : ℂ) + 2 ≠ 0 := by exact_mod_cast hx2
    have hroots :
        ∀ s : ℂ, polyM1 x s = 0 ↔ s ^ 2 = ((4 * Real.pi ^ 2 * x / (x + 2) : ℝ) : ℂ) := by
      intro s; rw [polyM1_def]
      constructor
      · intro h; push_cast; rw [eq_div_iff hdenC]; linear_combination -h
      · intro h
        have h1 : s ^ 2 * ((x : ℂ) + 2) = 4 * (Real.pi : ℂ) ^ 2 * x := by
          rw [h]; push_cast; field_simp
        linear_combination -h1
    simp_rw [hroots, complex_sq_eq_real_iff_nonneg]
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    rw [show 4 * Real.pi ^ 2 * x / (x + 2) = 4 * Real.pi ^ 2 * (x * (x + 2) / (x + 2) ^ 2) by
      field_simp, mul_nonneg_iff_of_pos_left hpi, div_nonneg_iff]
    exact ⟨fun h ↦ h.elim And.left fun ⟨_, h2⟩ ↦ absurd h2 (not_le.mpr (sq_pos_of_ne_zero hx2)),
      fun h ↦ Or.inl ⟨h, sq_nonneg _⟩⟩

/-- A `3 × 3` real matrix `R` has the `N = 1` even-diagonal constant-off-diagonal spectral-action
form `mat3 d1 a a a d0 a a a d1`. -/
@[expose]
def IsFormN1 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ a d0 d1 : ℝ, R = mat3 d1 a a a d0 a a a d1

/-- Definitional characterization of `IsFormN1`. -/
theorem isFormN1_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    IsFormN1 R ↔ ∃ a d0 d1 : ℝ, R = mat3 d1 a a a d0 a a a d1 := Iff.rfl

@[simp] theorem isFormN1_mat3_same (a d0 d1 : ℝ) : IsFormN1 (mat3 d1 a a a d0 a a a d1) :=
  ⟨a, d0, d1, rfl⟩

@[simp] theorem isFormN1_matM (c : ℝ) : IsFormN1 (matM c) := ⟨-1, c, 0, rfl⟩

/-- Non-tautology witness: a `3 × 3` matrix with distinct corner entries `R 0 0 ≠ R 2 2` does not
satisfy `IsFormN1`. -/
theorem exists_not_isFormN1 : ∃ R : Matrix (Fin 3) (Fin 3) ℝ, ¬ IsFormN1 R := by
  refine ⟨mat3 1 0 0 0 0 0 0 0 0, fun ⟨a, d0, d1, h⟩ ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 2) h
  simp only [mat3_apply_zero_zero, mat3_apply_two_two] at h00 h22; linarith

private lemma lagrangePoly_one_linear (α β : ℝ) (s : ℂ) :
    lagrangePoly 1 ![β - α, -2 * β, β + α] s = 4 * Real.pi * (α * s + 2 * β * Real.pi) := by
  rw [lagrangePoly_one_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

private lemma lagrangePoly_one_diag (u w : ℝ) (s : ℂ) :
    lagrangePoly 1 ![u, 0, w] s = s * ((u + w) * s + 2 * Real.pi * (w - u)) := by
  rw [lagrangePoly_one_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero]
  ring

private lemma linear_complex_roots_real {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    ∀ s : ℂ, (u : ℂ) * s + (v : ℂ) = 0 → s.im = 0 := by
  intro s hs
  by_cases hu : u = 0
  · exfalso; rw [hu, Complex.ofReal_zero, zero_mul, zero_add] at hs
    exact Complex.ofReal_ne_zero.mpr (huv.resolve_left (by simp [hu])) hs
  · have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    rw [show s = ((-v / u : ℝ) : ℂ) by push_cast; rw [eq_div_iff huC]; linear_combination hs]; simp

private lemma matM_eig_of_mulVec {c μ : ℝ} {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0)
    (hξ : matM c *ᵥ ξ = μ • ξ) :
    μ = 1 ∨ μ = lamMinus c ∨ μ = lamPlus c := by
  have hchar : ((matM c).charpoly).eval μ = 0 := by
    rw [Matrix.eval_charpoly]
    have hker : (Matrix.scalar (Fin 3) μ - matM c) *ᵥ ξ = 0 := by
      rw [Matrix.sub_mulVec, hξ, funext_iff, forall_fin3]; simp
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨ξ, hξ_ne, hker⟩
  rw [matM_charpoly_eval] at hchar
  rcases mul_eq_zero.mp hchar with h12 | h3
  · exact (mul_eq_zero.mp h12).elim (Or.inl ∘ sub_eq_zero.mp) (Or.inr ∘ Or.inl ∘ sub_eq_zero.mp)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma matM_eigenspace_eq_of_ne_zero {c μ : ℝ} (hc : c ≠ 0)
    (hμ : μ = 1 ∨ μ = lamMinus c ∨ μ = lamPlus c)
    {ξ : Fin 3 → ℝ} (hξ : matM c *ᵥ ξ = μ • ξ) :
    (μ = 1 ∧ ∃ α : ℝ, ξ = α • ![-1, 0, 1]) ∨
      (μ = lamMinus c ∧ ∃ α : ℝ, ξ = α • ![1, Xfun c, 1]) ∨
      (μ = lamPlus c ∧ ∃ α : ℝ, ξ = α • ![1, Yfun c, 1]) := by
  have h1_ne_m : (1 : ℝ) ≠ lamMinus c := by
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · exact (lt_trans (lam_order_of_neg hc0).1 (lam_order_of_neg hc0).2).ne'
    · exact absurd rfl hc
    · exact (lam_order_of_pos hc0).1.ne'
  have h1_ne_p : (1 : ℝ) ≠ lamPlus c := by
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · exact (lam_order_of_neg hc0).2.ne'
    · exact absurd rfl hc
    · exact (lam_order_of_pos hc0).2.ne
  have h0 := congrFun hξ 0; have h1 := congrFun hξ 1; have h2 := congrFun hξ 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matM_apply, Fin.isValue,
    Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  norm_num at h0 h1 h2
  rcases hμ with rfl | rfl | rfl
  · left; refine ⟨rfl, ξ 2, ?_⟩
    have hxi1 : ξ 1 = 0 := (mul_eq_zero.mp (show c * ξ 1 = 0 by linarith)).resolve_left hc
    have hxi0 : ξ 0 = -ξ 2 := by linarith
    ext i; fin_cases i <;> simp [hxi0, hxi1]
  · right; left; refine ⟨rfl, ξ 0, ?_⟩
    have h02 : (lamMinus c - 1) * (ξ 0 - ξ 2) = 0 := by linarith
    have hxi02 : ξ 0 = ξ 2 := (mul_eq_zero.mp h02).elim
      (fun h ↦ absurd (sub_eq_zero.mp h).symm h1_ne_m) (fun h ↦ by linarith)
    have hxi1 : ξ 1 = ξ 0 * Xfun c := by rw [Xfun_eq, lamMinus_def] at *; linarith
    ext i; fin_cases i <;> simp [hxi02, hxi1]
  · right; right; refine ⟨rfl, ξ 0, ?_⟩
    have h02 : (lamPlus c - 1) * (ξ 0 - ξ 2) = 0 := by linarith
    have hxi02 : ξ 0 = ξ 2 := (mul_eq_zero.mp h02).elim
      (fun h ↦ absurd (sub_eq_zero.mp h).symm h1_ne_p) (fun h ↦ by linarith)
    have hxi1 : ξ 1 = ξ 0 * Yfun c := by rw [Yfun_def, lamPlus_def] at *; linarith
    ext i; fin_cases i <;> simp [hxi02, hxi1]

private lemma prop_simplest_zero_offDiag {d0 d1 μ : ℝ}
    (hR_ns : ¬ ∃ d : ℝ, mat3 d1 0 0 0 d0 0 0 0 d1 = d • 1)
    {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0)
    (hξ_eig : mat3 d1 0 0 0 d0 0 0 0 d1 *ᵥ ξ = μ • ξ) :
    ∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0 := by
  have hd_ne : d0 ≠ d1 := fun h ↦ hR_ns ⟨d1, by
    rw [← Matrix.ext_iff, forall_fin3]; simp [forall_fin3, h]⟩
  have h0 := congrFun hξ_eig 0; have h1 := congrFun hξ_eig 1; have h2 := congrFun hξ_eig 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Pi.smul_apply,
    smul_eq_mul, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
    mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
    mat3_apply_two_one, mat3_apply_two_two] at h0 h1 h2
  norm_num at h0 h1 h2
  by_cases hμ1 : μ = d1
  · have hξ1 : ξ 1 = 0 := h1.resolve_left (by rintro rfl; exact hd_ne hμ1)
    have hξeq : ξ = ![ξ 0, 0, ξ 2] := by ext i; fin_cases i <;> simp [hξ1]
    intro s hs; rw [hξeq, lagrangePoly_one_diag] at hs
    rcases mul_eq_zero.mp hs with hs0 | hlin
    · rw [hs0]; simp
    · have huv : ξ 0 + ξ 2 ≠ 0 ∨ 2 * Real.pi * (ξ 2 - ξ 0) ≠ 0 := by
        by_contra hcon; push Not at hcon
        have hsub := (mul_eq_zero.mp hcon.2).resolve_left (by positivity : 2 * Real.pi ≠ 0)
        exact hξ_ne (by ext i; fin_cases i <;> simp [show ξ 0 = 0 by linarith, hξ1,
          show ξ 2 = 0 by linarith])
      exact linear_complex_roots_real huv s (by push_cast; exact hlin)
  · have hξ0 : ξ 0 = 0 := h0.resolve_left (Ne.symm hμ1)
    have hξ2 : ξ 2 = 0 := h2.resolve_left (Ne.symm hμ1)
    have hξeq : ξ = ξ 1 • ![0, 1, 0] := by ext i; fin_cases i <;> simp [hξ0, hξ2]
    have hxi1 : ξ 1 ≠ 0 := fun h ↦ hξ_ne (by ext i; fin_cases i <;> simp [hξ0, h, hξ2])
    intro s hs
    rw [hξeq, lagrangePoly_smul, show lagrangePoly 1 ![0, 1, 0] s =
        (s + 2 * Real.pi) * (s - 2 * Real.pi) by rw [lagrangePoly_one_eq]; simp,
      mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr hxi1), mul_eq_zero] at hs
    rcases hs with h1' | h2'
    · rw [eq_neg_of_add_eq_zero_left h1']; simp
    · rw [sub_eq_zero.mp h2']; simp

private lemma matM_extremal_pos_of_lamPlus {a d1 c : ℝ} (ha : a ≠ 0) (hc0 : c ≠ 0)
    {R0 : Matrix (Fin 3) (Fin 3) ℝ} (hR_eq : R0 = (-a) • matM c + d1 • 1)
    (hμ_ext : (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (R0 *ᵥ v) ≤
        (d1 - a * lamPlus c) * (star v ⬝ᵥ v)) ∨
      (∀ v : Fin 3 → ℝ, (d1 - a * lamPlus c) * (star v ⬝ᵥ v) ≤
        star v ⬝ᵥ (R0 *ᵥ v))) :
    0 < c := by
  by_contra hc_le
  have hord := lam_order_of_neg (lt_of_le_of_ne (not_lt.mp hc_le) hc0)
  have hvv1 : (0 : ℝ) < star ![-1, 0, 1] ⬝ᵥ ![-1, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
  have hvvm : (0 : ℝ) < star ![1, Xfun c, 1] ⬝ᵥ ![1, Xfun c, 1] := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [mul_self_nonneg (Xfun c)]
  have hq1 : star ![-1, 0, 1] ⬝ᵥ (R0 *ᵥ ![-1, 0, 1]) =
      (d1 - a) * (star ![-1, 0, 1] ⬝ᵥ ![-1, 0, 1]) := by
    have hR1 : R0 *ᵥ ![-1, 0, 1] = (d1 - a) • ![-1, 0, 1] := by
      rw [hR_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, matM_mulVec_one, funext_iff, forall_fin3]
      simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
      exact ⟨by ring, by ring, by ring⟩
    rw [hR1, dotProduct_smul, smul_eq_mul]
  have hqm : star ![1, Xfun c, 1] ⬝ᵥ (R0 *ᵥ ![1, Xfun c, 1]) =
      (d1 - a * lamMinus c) * (star ![1, Xfun c, 1] ⬝ᵥ ![1, Xfun c, 1]) := by
    have hRm : R0 *ᵥ ![1, Xfun c, 1] = (d1 - a * lamMinus c) • ![1, Xfun c, 1] := by
      rw [hR_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, matM_mulVec_Xfun, funext_iff, forall_fin3]
      simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
      exact ⟨by ring, by ring, by ring⟩
    rw [hRm, dotProduct_smul, smul_eq_mul]
  rcases hμ_ext with hmax | hmin
  · have h1 := le_of_mul_le_mul_right (hq1 ▸ hmax ![-1, 0, 1]) hvv1
    have hm := le_of_mul_le_mul_right (hqm ▸ hmax ![1, Xfun c, 1]) hvvm
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · linarith [mul_lt_mul_of_neg_left hord.2 ha_neg]
    · linarith [mul_lt_mul_of_pos_left hord.1 ha_pos]
  · have h1 := le_of_mul_le_mul_right (hq1 ▸ hmin ![-1, 0, 1]) hvv1
    have hm := le_of_mul_le_mul_right (hqm ▸ hmin ![1, Xfun c, 1]) hvvm
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · linarith [mul_lt_mul_of_neg_left hord.1 ha_neg]
    · linarith [mul_lt_mul_of_pos_left hord.2 ha_pos]

/-- For any `3 × 3` matrix `R` satisfying `IsFormN1 R` that is not a scalar multiple of the
identity, every nonzero eigenvector `ξ` for the maximal or minimal eigenvalue of `R` has all
complex roots of its Lagrange polynomial and all complex zeros of its `[0, 1]` Fourier transform
on `ℝ`. -/
theorem prop_simplest {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsFormN1 R)
    (hR_ns : ¬ ∃ d : ℝ, R = d • 1) {μ : ℝ}
    (hμ_ext : (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (R *ᵥ v) ≤ μ * (star v ⬝ᵥ v)) ∨
      (∀ v : Fin 3 → ℝ, μ * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (R *ᵥ v)))
    {ξ : Fin 3 → ℝ} (hξ_ne : ξ ≠ 0) (hξ_eig : R *ᵥ ξ = μ • ξ) :
    (∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) := by
  suffices hlag : ∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0 from
    ⟨hlag, intervalFourier_roots_real_of_lagrange hlag⟩
  obtain ⟨a, d0, d1, rfl⟩ := hR
  set R0 : Matrix (Fin 3) (Fin 3) ℝ := mat3 d1 a a a d0 a a a d1
  by_cases ha : a = 0
  · subst ha; exact prop_simplest_zero_offDiag hR_ns hξ_ne hξ_eig
  · set c : ℝ := (d1 - d0) / a
    set ν : ℝ := (d1 - μ) / a
    have hR_eq : R0 = (-a) • matM c + d1 • 1 := by
      rw [← Matrix.ext_iff, forall_fin3]
      simp only [forall_fin3, R0, matM_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.isValue, smul_eq_mul, mat3_apply_zero_zero, mat3_apply_zero_one,
        mat3_apply_zero_two, mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two,
        mat3_apply_two_zero, mat3_apply_two_one, mat3_apply_two_two, c]
      norm_num; field_simp; ring
    have hξM : matM c *ᵥ ξ = ν • ξ := by
      have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ ξ) hR_eq
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [h1] at hξ_eig; ext i
      have hi := congrFun hξ_eig i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul : -a * ν = μ - d1 := by simp only [ν]; field_simp; ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr ha) (by rw [← mul_assoc, hmul]; linarith)
    have hν_eig := matM_eig_of_mulVec hξ_ne hξM
    have hscale : ∀ α : ℝ, α ≠ 0 → ∀ v : Fin 3 → ℝ,
        (∀ s : ℂ, lagrangePoly 1 v s = 0 → s.im = 0) →
        ∀ s : ℂ, lagrangePoly 1 (α • v) s = 0 → s.im = 0 := fun α hα v hv s hs ↦ by
      rw [lagrangePoly_smul, mul_eq_zero] at hs
      exact hv s (hs.resolve_left (Complex.ofReal_ne_zero.mpr hα))
    have hlin_case : ∀ β α : ℝ, ξ = ![β - α, -2 * β, β + α] →
        ∀ s : ℂ, lagrangePoly 1 ξ s = 0 → s.im = 0 := by
      intro β α hξ_lin s hs
      rw [hξ_lin, lagrangePoly_one_linear] at hs
      rw [mul_eq_zero, or_iff_right (by exact_mod_cast (by positivity : 4 * Real.pi ≠ 0))] at hs
      have hαβ : α ≠ 0 ∨ 2 * β * Real.pi ≠ 0 := by
        by_contra hcon; push Not at hcon
        have hβ : β = 0 := by
          linarith [(mul_eq_zero.mp hcon.2).resolve_right Real.pi_ne_zero]
        exact hξ_ne (by rw [hξ_lin, hcon.1, hβ]; ext i; fin_cases i <;> simp)
      exact linear_complex_roots_real hαβ s (by push_cast; exact hs)
    by_cases hc0 : c = 0
    · rw [hc0] at hξM hν_eig
      rw [lam_order_of_zero.1, lam_order_of_zero.2.1] at hν_eig
      rcases (show ν = 1 ∨ ν = -2 from hν_eig.elim Or.inl
          (fun h ↦ h.elim Or.inr Or.inl)) with hν1 | hνm
      · rw [hν1] at hξM
        have h0 := congrFun hξM 0; have h1 := congrFun hξM 1; have h2 := congrFun hξM 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matM_apply, Fin.isValue,
          Pi.smul_apply, smul_eq_mul] at h0 h1 h2
        norm_num at h0 h1 h2
        refine hlin_case ((ξ 2 + ξ 0) / 2) ((ξ 2 - ξ 0) / 2) ?_
        rw [funext_iff, forall_fin3]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        exact ⟨by ring, by linarith, by ring⟩
      · rw [hνm] at hξM
        have h0 := congrFun hξM 0; have h1 := congrFun hξM 1; have h2 := congrFun hξM 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matM_apply, Fin.isValue,
          Pi.smul_apply, smul_eq_mul] at h0 h1 h2
        norm_num at h0 h1 h2
        have hX0 : Xfun 0 = 1 := by
          have h9 : Real.sqrt (0 ^ 2 + 2 * 0 + 9) = 3 := by
            rw [show (0 ^ 2 + 2 * 0 + 9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Xfun_eq, h9]; norm_num
        have hξeq : ξ = ξ 0 • ![1, Xfun 0, 1] := by
          ext i; fin_cases i <;> simp [hX0, show ξ 0 = ξ 2 by linarith, show ξ 1 = ξ 0 by linarith]
        have hxi0 : ξ 0 ≠ 0 := fun h ↦ hξ_ne (by rw [hξeq, h, zero_smul])
        rw [hξeq]
        refine hscale (ξ 0) hxi0 ![1, Xfun 0, 1] fun s hs ↦ ?_
        rw [lagrangePoly_one_vec, neg_eq_zero] at hs
        exact (polyM1_roots_real_iff (Xfun 0)).mpr
          (mul_nonneg (Xfun_pos 0).le (by linarith [Xfun_pos 0])) s hs
    · rcases matM_eigenspace_eq_of_ne_zero hc0 hν_eig hξM with
        ⟨_, α, hα⟩ | ⟨_, α, hα⟩ | ⟨hνp, α, hα⟩
      · have hα0 : α ≠ 0 := fun h ↦ hξ_ne (by rw [hα, h, zero_smul])
        rw [hα]; refine hscale α hα0 ![-1, 0, 1] fun s hs ↦ ?_
        have hlin : lagrangePoly 1 ![-1, 0, 1] s = 4 * Real.pi * s := by
          rw [lagrangePoly_one_eq]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_neg, Complex.ofReal_one,
            Complex.ofReal_zero]
          ring
        rw [hlin, mul_eq_zero,
          or_iff_right (by exact_mod_cast (by positivity : 4 * Real.pi ≠ 0))] at hs
        rw [hs]; simp
      · have hα0 : α ≠ 0 := fun h ↦ hξ_ne (by rw [hα, h, zero_smul])
        rw [hα]; refine hscale α hα0 ![1, Xfun c, 1] fun s hs ↦ ?_
        rw [lagrangePoly_one_vec, neg_eq_zero] at hs
        exact (polyM1_roots_real_iff (Xfun c)).mpr
          (mul_nonneg (Xfun_pos c).le (by linarith [Xfun_pos c])) s hs
      · have hα0 : α ≠ 0 := fun h ↦ hξ_ne (by rw [hα, h, zero_smul])
        have hμ_val : μ = d1 - a * lamPlus c := by
          have : (d1 - μ) / a = lamPlus c := hνp
          field_simp at this; linarith
        have hc_pos : 0 < c := matM_extremal_pos_of_lamPlus ha hc0 hR_eq (hμ_val ▸ hμ_ext)
        have hY_le : Yfun c ≤ -2 := by
          by_contra hgt; push Not at hgt
          have hneg : Yfun c < 0 := by
            rw [Yfun_def]; linarith [Real.sqrt_pos.mpr (discM_pos c)]
          exact hc_pos.not_gt ((Yfun_mem_Ioo_iff c).mp ⟨hgt, hneg⟩)
        rw [hα]; refine hscale α hα0 ![1, Yfun c, 1] fun s hs ↦ ?_
        rw [lagrangePoly_one_vec, neg_eq_zero] at hs
        exact (polyM1_roots_real_iff (Yfun c)).mpr (by nlinarith) s hs

/-- Sharpness counterexample when `R = d • 1`: `ξ = ![1, -1, 1]` is a nonzero eigenvector for
the extremal eigenvalue `d`, yet `intervalFourier 1 ξ` vanishes at `2 π i` (`Im = 2 π ≠ 0`). -/
theorem not_prop_simplest_of_smul_one (d : ℝ) :
    let R : Matrix (Fin 3) (Fin 3) ℝ := d • 1
    let ξ : Fin 3 → ℝ := ![1, -1, 1]
    IsFormN1 R ∧ ξ ≠ 0 ∧ R *ᵥ ξ = d • ξ ∧
      (∀ v : Fin 3 → ℝ, star v ⬝ᵥ (R *ᵥ v) ≤ d * (star v ⬝ᵥ v)) ∧
      intervalFourier 1 ξ (2 * Real.pi * Complex.I) = 0 ∧
      (2 * Real.pi * Complex.I).im ≠ 0 := by
  refine ⟨⟨0, d, d, by rw [← Matrix.ext_iff, forall_fin3]; simp [forall_fin3]⟩,
    fun h ↦ by simpa using congrFun h 0,
    by rw [Matrix.smul_mulVec, Matrix.one_mulVec],
    fun v ↦ by rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul], ?_,
    by simp [Real.pi_ne_zero]⟩
  have hs : ∀ j : Fin (2 * 1 + 1),
      (2 * Real.pi * Complex.I : ℂ) ≠ 2 * Real.pi * ((j : ℤ) - (1 : ℤ)) := fun j h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hmul := intervalFourier_mul_prod_eq 1 ![1, -1, 1] hs
  have hlag : lagrangePoly 1 ![1, -1, 1] (2 * Real.pi * Complex.I) = 0 := by
    rw [lagrangePoly_one_vec, polyM1_def]; push_cast
    simp only [mul_pow, Complex.I_sq]; ring
  rw [hlag, mul_zero] at hmul
  have hprod_ne :
      (∏ j : Fin (2 * 1 + 1),
        (2 * Real.pi * Complex.I - 2 * Real.pi * ((j : ℤ) - (1 : ℤ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hs j)
  exact (mul_eq_zero.mp hmul).resolve_right hprod_ne

/-- Active non-vacuity witness for `prop_simplest`: `R = matM 0` satisfies `IsFormN1`, is not a
scalar multiple of `1`, and `![1, 1, 1]` is a nonzero eigenvector achieving the minimal
eigenvalue `-2`. -/
theorem exists_active_prop_simplest :
    let R := matM 0
    let ξ : Fin 3 → ℝ := ![1, 1, 1]
    IsFormN1 R ∧ (¬ ∃ d : ℝ, R = d • 1) ∧ ξ ≠ 0 ∧ R *ᵥ ξ = (-2 : ℝ) • ξ ∧
      (∀ v : Fin 3 → ℝ, (-2 : ℝ) * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (R *ᵥ v)) ∧
      (∀ s : ℂ, intervalFourier 1 ξ s = 0 → s.im = 0) := by
  have hns : ¬ ∃ d : ℝ, matM 0 = d • 1 := fun ⟨d, hd⟩ ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hd; simp at h01
  have hne : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have heig : matM 0 *ᵥ ![1, 1, 1] = (-2 : ℝ) • ![1, 1, 1] := by
    rw [funext_iff, forall_fin3]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matM_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    norm_num
  have hmin : ∀ v : Fin 3 → ℝ, (-2 : ℝ) * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (matM 0 *ᵥ v) := fun v ↦ by
    have hdiff : star v ⬝ᵥ (matM 0 *ᵥ v) - (-2 : ℝ) * (star v ⬝ᵥ v) =
        (v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 + (v 1 - v 2) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, matM_apply,
        Fin.isValue]
      norm_num; ring
    linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 1 - v 2)]
  exact ⟨isFormN1_matM 0, hns, hne, heig, hmin,
    (prop_simplest (isFormN1_matM 0) hns (Or.inr hmin) hne heig).2⟩

end Papers.arxiv_2511_23257.AppendixB
