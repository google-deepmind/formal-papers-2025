module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miriam Manoel, Leandro Nery, "On affine
   homogeneous polynomial centrosymmetric matrices", arXiv:2503.20141v1,
   https://arxiv.org/abs/2503.20141. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20141.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Sample DNA Matrices of Orders 2 through 7

This module formalizes Section 2 of Manoel and Nery
(`arXiv:2503.20141v1`), constructing the explicit coefficient matrices `sampleA1` through `sampleA6`
of sizes `2 × 2` through `7 × 7` arising from invariance of binary homogeneous polynomials of
degrees `1` through `6` under the linear plane action `(x, y) ↦ (α x + β y, β x + α y)`.

## Main declarations

* `Papers.arxiv_2503_20141.sampleA1`, `sampleA2`, `sampleA3`, `sampleA4`, `sampleA5`, `sampleA6`:
  explicit entries of `A_1(α, β)` through `A_6(α, β)` over any commutative ring `R`.
* `Papers.arxiv_2503_20141.dnaMatrix_one_eq_sampleA1` through `dnaMatrix_six_eq_sampleA6`:
  entrywise agreement between `dnaMatrix n α β` and `sampleA_n α β` for `1 ≤ n ≤ 6`.
* `Papers.arxiv_2503_20141.sampleA1_isCentrosymmetric` through `sampleA6_isCentrosymmetric`:
  centrosymmetry of `sampleA1` through `sampleA6` for arbitrary parameters `α, β : R`.
* `Papers.arxiv_2503_20141.sampleA1_det`, `sampleA2_det`:
  explicit polynomial factorizations of `det (sampleA_1 α β)` and `det (sampleA_2 α β)` over any
  commutative ring `R`.
* `Papers.arxiv_2503_20141.sampleA1_det_ne_zero_of_hyperbolic`,
  `sampleA2_det_eq_zero_of_hyperbolic`:
  non-singularity of `sampleA1` for `θ ≠ 0` and singularity of `sampleA2` for all `θ : ℝ` when
  `(α, β) = (Real.cosh θ, Real.sinh θ)`.

## Source correspondence

Corresponds to `centrosymetric_matrices.tex` (`arXiv:2503.20141v1`),
Section 2:
* Explicit `2 × 2` matrix `A_1` and its nonsingularity for `θ ≠ 0`: `sampleA1`,
  `dnaMatrix_one_eq_sampleA1`, `sampleA1_isCentrosymmetric`, `sampleA1_det`,
  `sampleA1_det_ne_zero_of_hyperbolic`, `counterexample_sampleA1_alpha_ne_zero`.
* Explicit `3 × 3` through `7 × 7` matrices `A_2` through `A_6`: `sampleA2` through `sampleA6`,
  `dnaMatrix_two_eq_sampleA2` through `dnaMatrix_six_eq_sampleA6`,
  `sampleA2_isCentrosymmetric` through `sampleA6_isCentrosymmetric`.
* Determinant factorization and singularity of `A_2` at `(α, β) = (\cosh θ, \sinh θ)`:
  `sampleA2_det`, `sampleA2_det_eq_zero_of_hyperbolic`.

## Formalization Notes

In Section 2 (line 141 of `centrosymetric_matrices.tex`), the text remarks for `A_1` that
"$\alpha \neq 0$, so it is straightforward that this is a nonsingular matrix"; the actual hypothesis
used throughout Section 2 (line 124) is `θ ≠ 0` (which ensures `\cosh θ > 1`, whereas `\theta = 0`
gives `\cosh 0 = 1 \neq 0` yet `\det A_1(1, 0) = 0`, proved in
`counterexample_sampleA1_alpha_ne_zero`). The hypothesis `hθ : θ ≠ 0` is stated explicitly in
`sampleA1_det_ne_zero_of_hyperbolic`.
-/

public section

namespace Papers.arxiv_2503_20141

/-! ### 1. Explicit sample matrices `A_1` through `A_6` -/

section ExplicitMatrices

variable {R : Type*} [CommRing R]

/-- Explicit `2 × 2` DNA matrix `A_1(α, β)` for degree-`1` bivariate forms (Section 2 of
Manoel–Nery). -/
@[nolint defsWithUnderscore]
def sampleA1 (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0 => ![α - 1, β]
    | _ => ![β, α - 1]) j

/-- Definitional expansion of `sampleA1`. -/
theorem sampleA1_def (α β : R) :
    sampleA1 α β = Matrix.of fun i j ↦
      (match i.1 with
      | 0 => ![α - 1, β]
      | _ => ![β, α - 1]) j := by
  unfold sampleA1; rfl

/-- Entrywise evaluation of `sampleA1`. -/
@[simp]
theorem sampleA1_apply (α β : R) (i j : Fin 2) :
    sampleA1 α β i j =
      (match i.1 with
      | 0 => ![α - 1, β]
      | _ => ![β, α - 1]) j := by
  unfold sampleA1; rfl

/-- Explicit `3 × 3` DNA matrix `A_2(α, β)` for degree-`2` bivariate forms (Section 2 of
Manoel–Nery). -/
@[nolint defsWithUnderscore]
def sampleA2 (α β : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0 => ![α ^ 2 - 1, α * β, β ^ 2]
    | 1 => ![2 * α * β, α ^ 2 + β ^ 2 - 1, 2 * α * β]
    | _ => ![β ^ 2, α * β, α ^ 2 - 1]) j

/-- Definitional expansion of `sampleA2`. -/
theorem sampleA2_def (α β : R) :
    sampleA2 α β = Matrix.of fun i j ↦
      (match i.1 with
      | 0 => ![α ^ 2 - 1, α * β, β ^ 2]
      | 1 => ![2 * α * β, α ^ 2 + β ^ 2 - 1, 2 * α * β]
      | _ => ![β ^ 2, α * β, α ^ 2 - 1]) j := by
  unfold sampleA2; rfl

/-- Entrywise evaluation of `sampleA2`. -/
@[simp]
theorem sampleA2_apply (α β : R) (i j : Fin 3) :
    sampleA2 α β i j =
      (match i.1 with
      | 0 => ![α ^ 2 - 1, α * β, β ^ 2]
      | 1 => ![2 * α * β, α ^ 2 + β ^ 2 - 1, 2 * α * β]
      | _ => ![β ^ 2, α * β, α ^ 2 - 1]) j := by
  unfold sampleA2; rfl

/-- Explicit `4 × 4` DNA matrix `A_3(α, β)` for degree-`3` bivariate forms (Section 2 of
Manoel–Nery). -/
@[nolint defsWithUnderscore]
def sampleA3 (α β : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0 => ![α ^ 3 - 1, α ^ 2 * β, α * β ^ 2, β ^ 3]
    | 1 => ![3 * α ^ 2 * β, α ^ 3 + 2 * α * β ^ 2 - 1, 2 * α ^ 2 * β + β ^ 3, 3 * α * β ^ 2]
    | 2 => ![3 * α * β ^ 2, 2 * α ^ 2 * β + β ^ 3, α ^ 3 + 2 * α * β ^ 2 - 1, 3 * α ^ 2 * β]
    | _ => ![β ^ 3, α * β ^ 2, α ^ 2 * β, α ^ 3 - 1]) j

/-- Definitional expansion of `sampleA3`. -/
theorem sampleA3_def (α β : R) :
    sampleA3 α β = Matrix.of fun i j ↦
      (match i.1 with
      | 0 => ![α ^ 3 - 1, α ^ 2 * β, α * β ^ 2, β ^ 3]
      | 1 => ![3 * α ^ 2 * β, α ^ 3 + 2 * α * β ^ 2 - 1, 2 * α ^ 2 * β + β ^ 3, 3 * α * β ^ 2]
      | 2 => ![3 * α * β ^ 2, 2 * α ^ 2 * β + β ^ 3, α ^ 3 + 2 * α * β ^ 2 - 1, 3 * α ^ 2 * β]
      | _ => ![β ^ 3, α * β ^ 2, α ^ 2 * β, α ^ 3 - 1]) j := by
  unfold sampleA3; rfl

/-- Entrywise evaluation of `sampleA3`. -/
@[simp]
theorem sampleA3_apply (α β : R) (i j : Fin 4) :
    sampleA3 α β i j =
      (match i.1 with
      | 0 => ![α ^ 3 - 1, α ^ 2 * β, α * β ^ 2, β ^ 3]
      | 1 => ![3 * α ^ 2 * β, α ^ 3 + 2 * α * β ^ 2 - 1, 2 * α ^ 2 * β + β ^ 3, 3 * α * β ^ 2]
      | 2 => ![3 * α * β ^ 2, 2 * α ^ 2 * β + β ^ 3, α ^ 3 + 2 * α * β ^ 2 - 1, 3 * α ^ 2 * β]
      | _ => ![β ^ 3, α * β ^ 2, α ^ 2 * β, α ^ 3 - 1]) j := by
  unfold sampleA3; rfl

/-- Explicit `5 × 5` DNA matrix `A_4(α, β)` for degree-`4` bivariate forms (Section 2 of
Manoel–Nery). -/
@[nolint defsWithUnderscore]
def sampleA4 (α β : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0 => ![α ^ 4 - 1, α ^ 3 * β, α ^ 2 * β ^ 2, α * β ^ 3, β ^ 4]
    | 1 => ![4 * α ^ 3 * β, α ^ 4 + 3 * α ^ 2 * β ^ 2 - 1,
        2 * α ^ 3 * β + 2 * α * β ^ 3, 3 * α ^ 2 * β ^ 2 + β ^ 4, 4 * α * β ^ 3]
    | 2 => ![6 * α ^ 2 * β ^ 2, 3 * α ^ 3 * β + 3 * α * β ^ 3,
        α ^ 4 + 4 * α ^ 2 * β ^ 2 + β ^ 4 - 1, 3 * α ^ 3 * β + 3 * α * β ^ 3, 6 * α ^ 2 * β ^ 2]
    | 3 => ![4 * α * β ^ 3, 3 * α ^ 2 * β ^ 2 + β ^ 4,
        2 * α ^ 3 * β + 2 * α * β ^ 3, α ^ 4 + 3 * α ^ 2 * β ^ 2 - 1, 4 * α ^ 3 * β]
    | _ => ![β ^ 4, α * β ^ 3, α ^ 2 * β ^ 2, α ^ 3 * β, α ^ 4 - 1]) j

/-- Definitional expansion of `sampleA4`. -/
theorem sampleA4_def (α β : R) :
    sampleA4 α β = Matrix.of fun i j ↦
      (match i.1 with
      | 0 => ![α ^ 4 - 1, α ^ 3 * β, α ^ 2 * β ^ 2, α * β ^ 3, β ^ 4]
      | 1 => ![4 * α ^ 3 * β, α ^ 4 + 3 * α ^ 2 * β ^ 2 - 1,
          2 * α ^ 3 * β + 2 * α * β ^ 3, 3 * α ^ 2 * β ^ 2 + β ^ 4, 4 * α * β ^ 3]
      | 2 => ![6 * α ^ 2 * β ^ 2, 3 * α ^ 3 * β + 3 * α * β ^ 3,
          α ^ 4 + 4 * α ^ 2 * β ^ 2 + β ^ 4 - 1, 3 * α ^ 3 * β + 3 * α * β ^ 3, 6 * α ^ 2 * β ^ 2]
      | 3 => ![4 * α * β ^ 3, 3 * α ^ 2 * β ^ 2 + β ^ 4,
          2 * α ^ 3 * β + 2 * α * β ^ 3, α ^ 4 + 3 * α ^ 2 * β ^ 2 - 1, 4 * α ^ 3 * β]
      | _ => ![β ^ 4, α * β ^ 3, α ^ 2 * β ^ 2, α ^ 3 * β, α ^ 4 - 1]) j := by
  unfold sampleA4; rfl

/-- Entrywise evaluation of `sampleA4`. -/
@[simp]
theorem sampleA4_apply (α β : R) (i j : Fin 5) :
    sampleA4 α β i j =
      (match i.1 with
      | 0 => ![α ^ 4 - 1, α ^ 3 * β, α ^ 2 * β ^ 2, α * β ^ 3, β ^ 4]
      | 1 => ![4 * α ^ 3 * β, α ^ 4 + 3 * α ^ 2 * β ^ 2 - 1,
          2 * α ^ 3 * β + 2 * α * β ^ 3, 3 * α ^ 2 * β ^ 2 + β ^ 4, 4 * α * β ^ 3]
      | 2 => ![6 * α ^ 2 * β ^ 2, 3 * α ^ 3 * β + 3 * α * β ^ 3,
          α ^ 4 + 4 * α ^ 2 * β ^ 2 + β ^ 4 - 1, 3 * α ^ 3 * β + 3 * α * β ^ 3, 6 * α ^ 2 * β ^ 2]
      | 3 => ![4 * α * β ^ 3, 3 * α ^ 2 * β ^ 2 + β ^ 4,
          2 * α ^ 3 * β + 2 * α * β ^ 3, α ^ 4 + 3 * α ^ 2 * β ^ 2 - 1, 4 * α ^ 3 * β]
      | _ => ![β ^ 4, α * β ^ 3, α ^ 2 * β ^ 2, α ^ 3 * β, α ^ 4 - 1]) j := by
  unfold sampleA4; rfl

/-- Explicit `6 × 6` DNA matrix `A_5(α, β)` for degree-`5` bivariate forms (Section 2 of
Manoel–Nery). -/
@[nolint defsWithUnderscore]
def sampleA5 (α β : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0 => ![α ^ 5 - 1, α ^ 4 * β, α ^ 3 * β ^ 2, α ^ 2 * β ^ 3, α * β ^ 4, β ^ 5]
    | 1 => ![5 * α ^ 4 * β, α ^ 5 + 4 * α ^ 3 * β ^ 2 - 1,
        2 * α ^ 4 * β + 3 * α ^ 2 * β ^ 3, 3 * α ^ 3 * β ^ 2 + 2 * α * β ^ 4,
        4 * α ^ 2 * β ^ 3 + β ^ 5, 5 * α * β ^ 4]
    | 2 => ![10 * α ^ 3 * β ^ 2, 4 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3,
        α ^ 5 + 6 * α ^ 3 * β ^ 2 + 3 * α * β ^ 4 - 1,
        3 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3 + β ^ 5,
        6 * α ^ 3 * β ^ 2 + 4 * α * β ^ 4, 10 * α ^ 2 * β ^ 3]
    | 3 => ![10 * α ^ 2 * β ^ 3, 6 * α ^ 3 * β ^ 2 + 4 * α * β ^ 4,
        3 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3 + β ^ 5,
        α ^ 5 + 6 * α ^ 3 * β ^ 2 + 3 * α * β ^ 4 - 1,
        4 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3, 10 * α ^ 3 * β ^ 2]
    | 4 => ![5 * α * β ^ 4, 4 * α ^ 2 * β ^ 3 + β ^ 5,
        3 * α ^ 3 * β ^ 2 + 2 * α * β ^ 4, 2 * α ^ 4 * β + 3 * α ^ 2 * β ^ 3,
        α ^ 5 + 4 * α ^ 3 * β ^ 2 - 1, 5 * α ^ 4 * β]
    | _ => ![β ^ 5, α * β ^ 4, α ^ 2 * β ^ 3, α ^ 3 * β ^ 2, α ^ 4 * β, α ^ 5 - 1]) j

/-- Definitional expansion of `sampleA5`. -/
theorem sampleA5_def (α β : R) :
    sampleA5 α β = Matrix.of fun i j ↦
      (match i.1 with
      | 0 => ![α ^ 5 - 1, α ^ 4 * β, α ^ 3 * β ^ 2, α ^ 2 * β ^ 3, α * β ^ 4, β ^ 5]
      | 1 => ![5 * α ^ 4 * β, α ^ 5 + 4 * α ^ 3 * β ^ 2 - 1,
          2 * α ^ 4 * β + 3 * α ^ 2 * β ^ 3, 3 * α ^ 3 * β ^ 2 + 2 * α * β ^ 4,
          4 * α ^ 2 * β ^ 3 + β ^ 5, 5 * α * β ^ 4]
      | 2 => ![10 * α ^ 3 * β ^ 2, 4 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3,
          α ^ 5 + 6 * α ^ 3 * β ^ 2 + 3 * α * β ^ 4 - 1,
          3 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3 + β ^ 5,
          6 * α ^ 3 * β ^ 2 + 4 * α * β ^ 4, 10 * α ^ 2 * β ^ 3]
      | 3 => ![10 * α ^ 2 * β ^ 3, 6 * α ^ 3 * β ^ 2 + 4 * α * β ^ 4,
          3 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3 + β ^ 5,
          α ^ 5 + 6 * α ^ 3 * β ^ 2 + 3 * α * β ^ 4 - 1,
          4 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3, 10 * α ^ 3 * β ^ 2]
      | 4 => ![5 * α * β ^ 4, 4 * α ^ 2 * β ^ 3 + β ^ 5,
          3 * α ^ 3 * β ^ 2 + 2 * α * β ^ 4, 2 * α ^ 4 * β + 3 * α ^ 2 * β ^ 3,
          α ^ 5 + 4 * α ^ 3 * β ^ 2 - 1, 5 * α ^ 4 * β]
      | _ => ![β ^ 5, α * β ^ 4, α ^ 2 * β ^ 3, α ^ 3 * β ^ 2, α ^ 4 * β, α ^ 5 - 1]) j := by
  unfold sampleA5; rfl

/-- Entrywise evaluation of `sampleA5`. -/
@[simp]
theorem sampleA5_apply (α β : R) (i j : Fin 6) :
    sampleA5 α β i j =
      (match i.1 with
      | 0 => ![α ^ 5 - 1, α ^ 4 * β, α ^ 3 * β ^ 2, α ^ 2 * β ^ 3, α * β ^ 4, β ^ 5]
      | 1 => ![5 * α ^ 4 * β, α ^ 5 + 4 * α ^ 3 * β ^ 2 - 1,
          2 * α ^ 4 * β + 3 * α ^ 2 * β ^ 3, 3 * α ^ 3 * β ^ 2 + 2 * α * β ^ 4,
          4 * α ^ 2 * β ^ 3 + β ^ 5, 5 * α * β ^ 4]
      | 2 => ![10 * α ^ 3 * β ^ 2, 4 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3,
          α ^ 5 + 6 * α ^ 3 * β ^ 2 + 3 * α * β ^ 4 - 1,
          3 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3 + β ^ 5,
          6 * α ^ 3 * β ^ 2 + 4 * α * β ^ 4, 10 * α ^ 2 * β ^ 3]
      | 3 => ![10 * α ^ 2 * β ^ 3, 6 * α ^ 3 * β ^ 2 + 4 * α * β ^ 4,
          3 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3 + β ^ 5,
          α ^ 5 + 6 * α ^ 3 * β ^ 2 + 3 * α * β ^ 4 - 1,
          4 * α ^ 4 * β + 6 * α ^ 2 * β ^ 3, 10 * α ^ 3 * β ^ 2]
      | 4 => ![5 * α * β ^ 4, 4 * α ^ 2 * β ^ 3 + β ^ 5,
          3 * α ^ 3 * β ^ 2 + 2 * α * β ^ 4, 2 * α ^ 4 * β + 3 * α ^ 2 * β ^ 3,
          α ^ 5 + 4 * α ^ 3 * β ^ 2 - 1, 5 * α ^ 4 * β]
      | _ => ![β ^ 5, α * β ^ 4, α ^ 2 * β ^ 3, α ^ 3 * β ^ 2, α ^ 4 * β, α ^ 5 - 1]) j := by
  unfold sampleA5; rfl

/-- Explicit `7 × 7` DNA matrix `A_6(α, β)` for degree-`6` bivariate forms (Section 2 of
Manoel–Nery). -/
@[nolint defsWithUnderscore]
def sampleA6 (α β : R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of fun i j ↦
    (match i.1 with
    | 0 => ![α ^ 6 - 1, α ^ 5 * β, α ^ 4 * β ^ 2, α ^ 3 * β ^ 3,
        α ^ 2 * β ^ 4, α * β ^ 5, β ^ 6]
    | 1 => ![6 * α ^ 5 * β, α ^ 6 + 5 * α ^ 4 * β ^ 2 - 1, 2 * α ^ 5 * β + 4 * α ^ 3 * β ^ 3,
        3 * α ^ 4 * β ^ 2 + 3 * α ^ 2 * β ^ 4, 4 * α ^ 3 * β ^ 3 + 2 * α * β ^ 5,
        5 * α ^ 2 * β ^ 4 + β ^ 6, 6 * α * β ^ 5]
    | 2 => ![15 * α ^ 4 * β ^ 2, 5 * α ^ 5 * β + 10 * α ^ 3 * β ^ 3,
        α ^ 6 + 8 * α ^ 4 * β ^ 2 + 6 * α ^ 2 * β ^ 4 - 1,
        3 * α ^ 5 * β + 9 * α ^ 3 * β ^ 3 + 3 * α * β ^ 5,
        6 * α ^ 4 * β ^ 2 + 8 * α ^ 2 * β ^ 4 + β ^ 6,
        10 * α ^ 3 * β ^ 3 + 5 * α * β ^ 5, 15 * α ^ 2 * β ^ 4]
    | 3 => ![20 * α ^ 3 * β ^ 3, 10 * α ^ 4 * β ^ 2 + 10 * α ^ 2 * β ^ 4,
        4 * α ^ 5 * β + 12 * α ^ 3 * β ^ 3 + 4 * α * β ^ 5,
        α ^ 6 + 9 * α ^ 4 * β ^ 2 + 9 * α ^ 2 * β ^ 4 + β ^ 6 - 1,
        4 * α ^ 5 * β + 12 * α ^ 3 * β ^ 3 + 4 * α * β ^ 5,
        10 * α ^ 4 * β ^ 2 + 10 * α ^ 2 * β ^ 4, 20 * α ^ 3 * β ^ 3]
    | 4 => ![15 * α ^ 2 * β ^ 4, 10 * α ^ 3 * β ^ 3 + 5 * α * β ^ 5,
        6 * α ^ 4 * β ^ 2 + 8 * α ^ 2 * β ^ 4 + β ^ 6,
        3 * α ^ 5 * β + 9 * α ^ 3 * β ^ 3 + 3 * α * β ^ 5,
        α ^ 6 + 8 * α ^ 4 * β ^ 2 + 6 * α ^ 2 * β ^ 4 - 1,
        5 * α ^ 5 * β + 10 * α ^ 3 * β ^ 3, 15 * α ^ 4 * β ^ 2]
    | 5 => ![6 * α * β ^ 5, 5 * α ^ 2 * β ^ 4 + β ^ 6, 4 * α ^ 3 * β ^ 3 + 2 * α * β ^ 5,
        3 * α ^ 4 * β ^ 2 + 3 * α ^ 2 * β ^ 4, 2 * α ^ 5 * β + 4 * α ^ 3 * β ^ 3,
        α ^ 6 + 5 * α ^ 4 * β ^ 2 - 1, 6 * α ^ 5 * β]
    | _ => ![β ^ 6, α * β ^ 5, α ^ 2 * β ^ 4, α ^ 3 * β ^ 3,
        α ^ 4 * β ^ 2, α ^ 5 * β, α ^ 6 - 1]) j

/-- Definitional expansion of `sampleA6`. -/
theorem sampleA6_def (α β : R) :
    sampleA6 α β = Matrix.of fun i j ↦
      (match i.1 with
      | 0 => ![α ^ 6 - 1, α ^ 5 * β, α ^ 4 * β ^ 2, α ^ 3 * β ^ 3,
          α ^ 2 * β ^ 4, α * β ^ 5, β ^ 6]
      | 1 => ![6 * α ^ 5 * β, α ^ 6 + 5 * α ^ 4 * β ^ 2 - 1, 2 * α ^ 5 * β + 4 * α ^ 3 * β ^ 3,
          3 * α ^ 4 * β ^ 2 + 3 * α ^ 2 * β ^ 4, 4 * α ^ 3 * β ^ 3 + 2 * α * β ^ 5,
          5 * α ^ 2 * β ^ 4 + β ^ 6, 6 * α * β ^ 5]
      | 2 => ![15 * α ^ 4 * β ^ 2, 5 * α ^ 5 * β + 10 * α ^ 3 * β ^ 3,
          α ^ 6 + 8 * α ^ 4 * β ^ 2 + 6 * α ^ 2 * β ^ 4 - 1,
          3 * α ^ 5 * β + 9 * α ^ 3 * β ^ 3 + 3 * α * β ^ 5,
          6 * α ^ 4 * β ^ 2 + 8 * α ^ 2 * β ^ 4 + β ^ 6,
          10 * α ^ 3 * β ^ 3 + 5 * α * β ^ 5, 15 * α ^ 2 * β ^ 4]
      | 3 => ![20 * α ^ 3 * β ^ 3, 10 * α ^ 4 * β ^ 2 + 10 * α ^ 2 * β ^ 4,
          4 * α ^ 5 * β + 12 * α ^ 3 * β ^ 3 + 4 * α * β ^ 5,
          α ^ 6 + 9 * α ^ 4 * β ^ 2 + 9 * α ^ 2 * β ^ 4 + β ^ 6 - 1,
          4 * α ^ 5 * β + 12 * α ^ 3 * β ^ 3 + 4 * α * β ^ 5,
          10 * α ^ 4 * β ^ 2 + 10 * α ^ 2 * β ^ 4, 20 * α ^ 3 * β ^ 3]
      | 4 => ![15 * α ^ 2 * β ^ 4, 10 * α ^ 3 * β ^ 3 + 5 * α * β ^ 5,
          6 * α ^ 4 * β ^ 2 + 8 * α ^ 2 * β ^ 4 + β ^ 6,
          3 * α ^ 5 * β + 9 * α ^ 3 * β ^ 3 + 3 * α * β ^ 5,
          α ^ 6 + 8 * α ^ 4 * β ^ 2 + 6 * α ^ 2 * β ^ 4 - 1,
          5 * α ^ 5 * β + 10 * α ^ 3 * β ^ 3, 15 * α ^ 4 * β ^ 2]
      | 5 => ![6 * α * β ^ 5, 5 * α ^ 2 * β ^ 4 + β ^ 6, 4 * α ^ 3 * β ^ 3 + 2 * α * β ^ 5,
          3 * α ^ 4 * β ^ 2 + 3 * α ^ 2 * β ^ 4, 2 * α ^ 5 * β + 4 * α ^ 3 * β ^ 3,
          α ^ 6 + 5 * α ^ 4 * β ^ 2 - 1, 6 * α ^ 5 * β]
      | _ => ![β ^ 6, α * β ^ 5, α ^ 2 * β ^ 4, α ^ 3 * β ^ 3,
          α ^ 4 * β ^ 2, α ^ 5 * β, α ^ 6 - 1]) j := by
  unfold sampleA6; rfl

/-- Entrywise evaluation of `sampleA6`. -/
@[simp]
theorem sampleA6_apply (α β : R) (i j : Fin 7) :
    sampleA6 α β i j =
      (match i.1 with
      | 0 => ![α ^ 6 - 1, α ^ 5 * β, α ^ 4 * β ^ 2, α ^ 3 * β ^ 3,
          α ^ 2 * β ^ 4, α * β ^ 5, β ^ 6]
      | 1 => ![6 * α ^ 5 * β, α ^ 6 + 5 * α ^ 4 * β ^ 2 - 1, 2 * α ^ 5 * β + 4 * α ^ 3 * β ^ 3,
          3 * α ^ 4 * β ^ 2 + 3 * α ^ 2 * β ^ 4, 4 * α ^ 3 * β ^ 3 + 2 * α * β ^ 5,
          5 * α ^ 2 * β ^ 4 + β ^ 6, 6 * α * β ^ 5]
      | 2 => ![15 * α ^ 4 * β ^ 2, 5 * α ^ 5 * β + 10 * α ^ 3 * β ^ 3,
          α ^ 6 + 8 * α ^ 4 * β ^ 2 + 6 * α ^ 2 * β ^ 4 - 1,
          3 * α ^ 5 * β + 9 * α ^ 3 * β ^ 3 + 3 * α * β ^ 5,
          6 * α ^ 4 * β ^ 2 + 8 * α ^ 2 * β ^ 4 + β ^ 6,
          10 * α ^ 3 * β ^ 3 + 5 * α * β ^ 5, 15 * α ^ 2 * β ^ 4]
      | 3 => ![20 * α ^ 3 * β ^ 3, 10 * α ^ 4 * β ^ 2 + 10 * α ^ 2 * β ^ 4,
          4 * α ^ 5 * β + 12 * α ^ 3 * β ^ 3 + 4 * α * β ^ 5,
          α ^ 6 + 9 * α ^ 4 * β ^ 2 + 9 * α ^ 2 * β ^ 4 + β ^ 6 - 1,
          4 * α ^ 5 * β + 12 * α ^ 3 * β ^ 3 + 4 * α * β ^ 5,
          10 * α ^ 4 * β ^ 2 + 10 * α ^ 2 * β ^ 4, 20 * α ^ 3 * β ^ 3]
      | 4 => ![15 * α ^ 2 * β ^ 4, 10 * α ^ 3 * β ^ 3 + 5 * α * β ^ 5,
          6 * α ^ 4 * β ^ 2 + 8 * α ^ 2 * β ^ 4 + β ^ 6,
          3 * α ^ 5 * β + 9 * α ^ 3 * β ^ 3 + 3 * α * β ^ 5,
          α ^ 6 + 8 * α ^ 4 * β ^ 2 + 6 * α ^ 2 * β ^ 4 - 1,
          5 * α ^ 5 * β + 10 * α ^ 3 * β ^ 3, 15 * α ^ 4 * β ^ 2]
      | 5 => ![6 * α * β ^ 5, 5 * α ^ 2 * β ^ 4 + β ^ 6, 4 * α ^ 3 * β ^ 3 + 2 * α * β ^ 5,
          3 * α ^ 4 * β ^ 2 + 3 * α ^ 2 * β ^ 4, 2 * α ^ 5 * β + 4 * α ^ 3 * β ^ 3,
          α ^ 6 + 5 * α ^ 4 * β ^ 2 - 1, 6 * α ^ 5 * β]
      | _ => ![β ^ 6, α * β ^ 5, α ^ 2 * β ^ 4, α ^ 3 * β ^ 3,
          α ^ 4 * β ^ 2, α ^ 5 * β, α ^ 6 - 1]) j := by
  unfold sampleA6; rfl

end ExplicitMatrices

/-! ### 2. Agreement of `dnaMatrix` with `sampleA1` through `sampleA6` -/

section DNAMatrixEquality

variable {R : Type*} [CommRing R]

private theorem choose_4_2_cast : ((4 : ℕ).choose 2 : R) = 6 := by
  have h : (4 : ℕ).choose 2 = 6 := by decide
  rw [h]; norm_num

private theorem choose_5_2_cast : ((5 : ℕ).choose 2 : R) = 10 := by
  have h : (5 : ℕ).choose 2 = 10 := by decide
  rw [h]; norm_num

private theorem choose_5_3_cast : ((5 : ℕ).choose 3 : R) = 10 := by
  have h : (5 : ℕ).choose 3 = 10 := by decide
  rw [h]; norm_num

private theorem choose_6_2_cast : ((6 : ℕ).choose 2 : R) = 15 := by
  have h : (6 : ℕ).choose 2 = 15 := by decide
  rw [h]; norm_num

private theorem choose_6_3_cast : ((6 : ℕ).choose 3 : R) = 20 := by
  have h : (6 : ℕ).choose 3 = 20 := by decide
  rw [h]; norm_num

private theorem choose_6_4_cast : ((6 : ℕ).choose 4 : R) = 15 := by
  have h : (6 : ℕ).choose 4 = 15 := by decide
  rw [h]; norm_num

private theorem choose_7_2_cast : ((7 : ℕ).choose 2 : R) = 21 := by
  have h : (7 : ℕ).choose 2 = 21 := by decide
  rw [h]; norm_num

private theorem choose_7_3_cast : ((7 : ℕ).choose 3 : R) = 35 := by
  have h : (7 : ℕ).choose 3 = 35 := by decide
  rw [h]; norm_num

private theorem choose_7_4_cast : ((7 : ℕ).choose 4 : R) = 35 := by
  have h : (7 : ℕ).choose 4 = 35 := by decide
  rw [h]; norm_num

private theorem choose_7_5_cast : ((7 : ℕ).choose 5 : R) = 21 := by
  have h : (7 : ℕ).choose 5 = 21 := by decide
  rw [h]; norm_num

private theorem choose_lt_cast {a b : ℕ} (h : a < b) : (a.choose b : R) = 0 := by
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

attribute [local simp] choose_lt_cast choose_4_2_cast choose_5_2_cast choose_5_3_cast
  choose_6_2_cast choose_6_3_cast choose_6_4_cast choose_7_2_cast choose_7_3_cast
  choose_7_4_cast choose_7_5_cast

/-- For `n = 1`, `dnaMatrix 1 α β` equals `sampleA1 α β` for all `α, β : R`. -/
theorem dnaMatrix_one_eq_sampleA1 (α β : R) : dnaMatrix 1 α β = sampleA1 α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

/-- For `n = 2`, `dnaMatrix 2 α β` equals `sampleA2 α β` for all `α, β : R`. -/
theorem dnaMatrix_two_eq_sampleA2 (α β : R) : dnaMatrix 2 α β = sampleA2 α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

/-- For `n = 3`, `dnaMatrix 3 α β` equals `sampleA3 α β` for all `α, β : R`. -/
theorem dnaMatrix_three_eq_sampleA3 (α β : R) : dnaMatrix 3 α β = sampleA3 α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

/-- For `n = 4`, `dnaMatrix 4 α β` equals `sampleA4 α β` for all `α, β : R`. -/
theorem dnaMatrix_four_eq_sampleA4 (α β : R) : dnaMatrix 4 α β = sampleA4 α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

/-- For `n = 5`, `dnaMatrix 5 α β` equals `sampleA5 α β` for all `α, β : R`. -/
theorem dnaMatrix_five_eq_sampleA5 (α β : R) : dnaMatrix 5 α β = sampleA5 α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

private theorem dnaMatrix_six_row0 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 0 j = sampleA6 α β 0 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

private theorem dnaMatrix_six_row1 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 1 j = sampleA6 α β 1 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

private theorem dnaMatrix_six_row2 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 2 j = sampleA6 α β 2 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

private theorem dnaMatrix_six_row3 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 3 j = sampleA6 α β 3 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

private theorem dnaMatrix_six_row4 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 4 j = sampleA6 α β 4 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  all_goals ring

private theorem dnaMatrix_six_row5 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 5 j = sampleA6 α β 5 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  ring

private theorem dnaMatrix_six_row6 (α β : R) (j : Fin 7) :
    dnaMatrix 6 α β 6 j = sampleA6 α β 6 j := by
  fin_cases j <;>
    simp (discharger := decide) [dnaMatrix_apply, dnaFirstSum_eq_sum_filter, dnaSecondSum_def,
      Finset.sum_filter, Finset.sum_range_succ]
  ring

/-- For `n = 6`, `dnaMatrix 6 α β` equals `sampleA6 α β` for all `α, β : R`. -/
theorem dnaMatrix_six_eq_sampleA6 (α β : R) : dnaMatrix 6 α β = sampleA6 α β := by
  ext i j
  fin_cases i
  · exact dnaMatrix_six_row0 α β j
  · exact dnaMatrix_six_row1 α β j
  · exact dnaMatrix_six_row2 α β j
  · exact dnaMatrix_six_row3 α β j
  · exact dnaMatrix_six_row4 α β j
  · exact dnaMatrix_six_row5 α β j
  · exact dnaMatrix_six_row6 α β j

end DNAMatrixEquality

/-! ### 3. Centrosymmetry of `sampleA1` through `sampleA6` -/

section SampleCentrosymmetry

variable {R : Type*} [CommRing R]

/-- `sampleA1 α β` is centrosymmetric for all `α, β : R`. -/
theorem sampleA1_isCentrosymmetric (α β : R) : (sampleA1 α β).IsCentrosymmetric := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `sampleA2 α β` is centrosymmetric for all `α, β : R`. -/
theorem sampleA2_isCentrosymmetric (α β : R) : (sampleA2 α β).IsCentrosymmetric := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `sampleA3 α β` is centrosymmetric for all `α, β : R`. -/
theorem sampleA3_isCentrosymmetric (α β : R) : (sampleA3 α β).IsCentrosymmetric := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `sampleA4 α β` is centrosymmetric for all `α, β : R`. -/
theorem sampleA4_isCentrosymmetric (α β : R) : (sampleA4 α β).IsCentrosymmetric := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `sampleA5 α β` is centrosymmetric for all `α, β : R`. -/
theorem sampleA5_isCentrosymmetric (α β : R) : (sampleA5 α β).IsCentrosymmetric := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `sampleA6 α β` is centrosymmetric for all `α, β : R`. -/
theorem sampleA6_isCentrosymmetric (α β : R) : (sampleA6 α β).IsCentrosymmetric := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

end SampleCentrosymmetry

/-! ### 4. Determinant factorizations and hyperbolic parity behavior -/

section SampleDeterminants

variable {R : Type*} [CommRing R]

/-- Determinant of `sampleA1 α β` over any commutative ring `R`. -/
theorem sampleA1_det (α β : R) :
    (sampleA1 α β).det = (α - 1) ^ 2 - β ^ 2 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Determinant of `sampleA2 α β` over any commutative ring `R`. -/
theorem sampleA2_det (α β : R) :
    (sampleA2 α β).det =
      (α ^ 2 - β ^ 2 - 1) * ((α - 1) ^ 2 - β ^ 2) * ((α + 1) ^ 2 - β ^ 2) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Along the hyperbola `(α, β) = (\cosh θ, \sinh θ)`, `sampleA1` is nonsingular
whenever `θ ≠ 0`. -/
theorem sampleA1_det_ne_zero_of_hyperbolic {θ : ℝ} (hθ : θ ≠ 0) :
    (sampleA1 (Real.cosh θ) (Real.sinh θ)).det ≠ 0 := by
  rw [sampleA1_det]
  have h1 : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have h2 : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ
  linarith [show (Real.cosh θ - 1) ^ 2 - Real.sinh θ ^ 2 =
    (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) + 1 - 2 * Real.cosh θ by ring]

/-- Along the hyperbola `(α, β) = (\cosh θ, \sinh θ)`, `sampleA2` is singular for
every `θ : ℝ`. -/
theorem sampleA2_det_eq_zero_of_hyperbolic (θ : ℝ) :
    (sampleA2 (Real.cosh θ) (Real.sinh θ)).det = 0 := by
  rw [sampleA2_det, Real.cosh_sq_sub_sinh_sq]
  ring

/-- Counterexample showing that `α = \cosh θ ≠ 0` alone (line 141 of `centrosymetric_matrices.tex`)
does not imply nonsingularity of `A_1`: at `θ = 0`, `Real.cosh 0 = 1 ≠ 0`, yet
`(sampleA1 (Real.cosh 0) (Real.sinh 0)).det = 0`. -/
theorem counterexample_sampleA1_alpha_ne_zero :
    Real.cosh 0 ≠ 0 ∧ (sampleA1 (Real.cosh 0) (Real.sinh 0)).det = 0 := by
  refine ⟨by simp, ?_⟩
  rw [sampleA1_det]
  simp

end SampleDeterminants

end Papers.arxiv_2503_20141
