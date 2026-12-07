module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Analog
   Computing for Signal Processing and Communications -- Part I: Computing with Microwave
   Networks", arXiv:2504.06790 (v3), https://arxiv.org/abs/2504.06790v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# 2×2 Block Matrix Inversion Identities

Formalizes Proposition 1 (`pro:2x2`) of Matteo Nerini and Bruno Clerckx, *Analog Computing for
Signal Processing and Communications -- Part I: Computing with Microwave Networks*
(`arXiv:2504.06790v3`), giving the two Schur-complement block inverse representations of an
invertible $2 \times 2$ block matrix
$$
\mathbf{P} = \begin{bmatrix} \mathbf{A} & \mathbf{B} \\ \mathbf{C} & \mathbf{D} \end{bmatrix}
$$
over an arbitrary commutative ring (specialized in the paper to $\mathbb{C}^{P \times P}$ with
$P = N + M$), together with invertibility of the Schur complements
$\mathbf{C}\mathbf{A}^{-1}\mathbf{B} - \mathbf{D}$ and
$\mathbf{B}\mathbf{D}^{-1}\mathbf{C} - \mathbf{A}$ and the equivalence of both forms when
both $\mathbf{A}$ and $\mathbf{D}$ are invertible.

## Main declarations

* `Papers.arxiv_2504_06790.isUnit_schurNeg₁₁`,
  `Papers.arxiv_2504_06790.inv_fromBlocks_eq_of_isUnit₁₁`: Proposition 1, Part 1
  (`eq:inv1-1`–`eq:inv1-4`) when $\mathbf{A}$ and $\mathbf{P}$ are invertible.
* `Papers.arxiv_2504_06790.isUnit_schurNeg₂₂`,
  `Papers.arxiv_2504_06790.inv_fromBlocks_eq_of_isUnit₂₂`: Proposition 1, Part 2
  (`eq:inv2-1`–`eq:inv2-4`) when $\mathbf{D}$ and $\mathbf{P}$ are invertible.
* `Papers.arxiv_2504_06790.blockInv₁₁_eq_blockInv₂₂`: Proposition 1, Part 3 — equivalence of the
  two block-inverse representations when both $\mathbf{A}$ and $\mathbf{D}$ are invertible.

## Source correspondence

* `main.tex`, Section `\label{sec:analysis1}`, Proposition 1:
  * Part 1 (`\label{eq:inv1-1}`–`\label{eq:inv1-4}`): `isUnit_schurNeg₁₁`,
    `inv_fromBlocks_eq_of_isUnit₁₁`, `inv_fromBlocks_toBlocks₁₁_of_isUnit₁₁`,
    `inv_fromBlocks_toBlocks₁₂_of_isUnit₁₁`, `inv_fromBlocks_toBlocks₂₁_of_isUnit₁₁`,
    `inv_fromBlocks_toBlocks₂₂_of_isUnit₁₁`.
  * Part 2 (`\label{eq:inv2-1}`–`\label{eq:inv2-4}`): `isUnit_schurNeg₂₂`,
    `inv_fromBlocks_eq_of_isUnit₂₂`, `inv_fromBlocks_toBlocks₁₁_of_isUnit₂₂`,
    `inv_fromBlocks_toBlocks₁₂_of_isUnit₂₂`, `inv_fromBlocks_toBlocks₂₁_of_isUnit₂₂`,
    `inv_fromBlocks_toBlocks₂₂_of_isUnit₂₂`.
  * Part 3: `blockInv₁₁_eq_blockInv₂₂`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_06790

open Matrix

section BlockMatrixInverse

variable {ιN ιM R : Type*} [CommRing R] [Fintype ιN] [Fintype ιM]
  [DecidableEq ιN] [DecidableEq ιM]

private lemma inv_neg_mat {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m R) : (-M)⁻¹ = -M⁻¹ := by
  by_cases hM : IsUnit M
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
  · have hNegM : ¬ IsUnit (-M) := fun h ↦ hM (by simpa using h.neg)
    rw [Matrix.nonsing_inv_apply_not_isUnit (-M) (mt (Matrix.isUnit_iff_isUnit_det (-M)).mpr hNegM),
      Matrix.nonsing_inv_apply_not_isUnit M (mt (Matrix.isUnit_iff_isUnit_det M).mpr hM), neg_zero]

/-- **Proposition 1, Part 1 (invertibility of negated Schur complement)**: if
$\mathbf{P} = \begin{bmatrix} \mathbf{A} & \mathbf{B} \\ \mathbf{C} & \mathbf{D} \end{bmatrix}$
and $\mathbf{A}$ are invertible, then $\mathbf{C}\mathbf{A}^{-1}\mathbf{B} - \mathbf{D}$ is
invertible. -/
theorem isUnit_schurNeg₁₁ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R) (C : Matrix ιM ιN R)
    (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    IsUnit (C * A⁻¹ * B - D) := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible (fromBlocks A B C D) := hP.invertible
  have hS : IsUnit (D - C * ⅟A * B) :=
    (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := C) (D := D)).mp hP
  simp only [invOf_eq_nonsing_inv] at hS
  have hneg : -(D - C * A⁻¹ * B) = C * A⁻¹ * B - D := by abel
  rw [← hneg]
  exact hS.neg

/-- **Proposition 1, Part 1 (`eq:inv1-1`–`eq:inv1-4`)**: if $\mathbf{P}$ and $\mathbf{A}$ are
invertible, then $\mathbf{P}^{-1}$ equals the $2 \times 2$ block matrix built from
$\mathbf{A}^{-1}$ and $(\mathbf{C}\mathbf{A}^{-1}\mathbf{B} - \mathbf{D})^{-1}$. -/
theorem inv_fromBlocks_eq_of_isUnit₁₁ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R) (C : Matrix ιM ιN R)
    (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks
        (A⁻¹ - A⁻¹ * B * (C * A⁻¹ * B - D)⁻¹ * C * A⁻¹)
        (A⁻¹ * B * (C * A⁻¹ * B - D)⁻¹)
        ((C * A⁻¹ * B - D)⁻¹ * C * A⁻¹)
        (-(C * A⁻¹ * B - D)⁻¹) := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible (fromBlocks A B C D) := hP.invertible
  let _ : Invertible (D - C * ⅟A * B) := Matrix.invertibleOfFromBlocks₁₁Invertible A B C D
  have hinv := Matrix.invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at hinv
  have hsub : D - C * A⁻¹ * B = -(C * A⁻¹ * B - D) := by abel
  have hinv_neg : (-(C * A⁻¹ * B - D))⁻¹ = -(C * A⁻¹ * B - D)⁻¹ := inv_neg_mat _
  rw [hsub, hinv_neg] at hinv
  rw [hinv]
  congr 1 <;> simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_eq_add_neg]

/-- Top-left block of $\mathbf{P}^{-1}$ in Proposition 1, Part 1 (`eq:inv1-1`). -/
theorem inv_fromBlocks_toBlocks₁₁_of_isUnit₁₁ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    (fromBlocks A B C D)⁻¹.toBlocks₁₁ = A⁻¹ - A⁻¹ * B * (C * A⁻¹ * B - D)⁻¹ * C * A⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₁₁ B C D hP hA, toBlocks_fromBlocks₁₁]

/-- Top-right block of $\mathbf{P}^{-1}$ in Proposition 1, Part 1. -/
theorem inv_fromBlocks_toBlocks₁₂_of_isUnit₁₁ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    (fromBlocks A B C D)⁻¹.toBlocks₁₂ = A⁻¹ * B * (C * A⁻¹ * B - D)⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₁₁ B C D hP hA, toBlocks_fromBlocks₁₂]

/-- Bottom-left block of $\mathbf{P}^{-1}$ in Proposition 1, Part 1. -/
theorem inv_fromBlocks_toBlocks₂₁_of_isUnit₁₁ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    (fromBlocks A B C D)⁻¹.toBlocks₂₁ = (C * A⁻¹ * B - D)⁻¹ * C * A⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₁₁ B C D hP hA, toBlocks_fromBlocks₂₁]

/-- Bottom-right block of $\mathbf{P}^{-1}$ in Proposition 1, Part 1 (`eq:inv1-4`). -/
theorem inv_fromBlocks_toBlocks₂₂_of_isUnit₁₁ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    (fromBlocks A B C D)⁻¹.toBlocks₂₂ = -(C * A⁻¹ * B - D)⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₁₁ B C D hP hA, toBlocks_fromBlocks₂₂]

/-- **Proposition 1, Part 2 (invertibility of negated Schur complement)**: if
$\mathbf{P} = \begin{bmatrix} \mathbf{A} & \mathbf{B} \\ \mathbf{C} & \mathbf{D} \end{bmatrix}$
and $\mathbf{D}$ are invertible, then $\mathbf{B}\mathbf{D}^{-1}\mathbf{C} - \mathbf{A}$ is
invertible. -/
theorem isUnit_schurNeg₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R) (C : Matrix ιM ιN R)
    (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    IsUnit (B * D⁻¹ * C - A) := by
  let _ : Invertible D := hD.invertible
  let _ : Invertible (fromBlocks A B C D) := hP.invertible
  have hS : IsUnit (A - B * ⅟D * C) :=
    (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := D)).mp hP
  simp only [invOf_eq_nonsing_inv] at hS
  have hneg : -(A - B * D⁻¹ * C) = B * D⁻¹ * C - A := by abel
  rw [← hneg]
  exact hS.neg

/-- **Proposition 1, Part 2 (`eq:inv2-1`–`eq:inv2-4`)**: if $\mathbf{P}$ and $\mathbf{D}$ are
invertible, then $\mathbf{P}^{-1}$ equals the $2 \times 2$ block matrix built from
$\mathbf{D}^{-1}$ and $(\mathbf{B}\mathbf{D}^{-1}\mathbf{C} - \mathbf{A})^{-1}$. -/
theorem inv_fromBlocks_eq_of_isUnit₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R) (C : Matrix ιM ιN R)
    (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks
        (-(B * D⁻¹ * C - A)⁻¹)
        ((B * D⁻¹ * C - A)⁻¹ * B * D⁻¹)
        (D⁻¹ * C * (B * D⁻¹ * C - A)⁻¹)
        (D⁻¹ - D⁻¹ * C * (B * D⁻¹ * C - A)⁻¹ * B * D⁻¹) := by
  let _ : Invertible D := hD.invertible
  let _ : Invertible (fromBlocks A B C D) := hP.invertible
  let _ : Invertible (A - B * ⅟D * C) := Matrix.invertibleOfFromBlocks₂₂Invertible A B C D
  have hinv := Matrix.invOf_fromBlocks₂₂_eq A B C D
  simp only [invOf_eq_nonsing_inv] at hinv
  have hsub : A - B * D⁻¹ * C = -(B * D⁻¹ * C - A) := by abel
  have hinv_neg : (-(B * D⁻¹ * C - A))⁻¹ = -(B * D⁻¹ * C - A)⁻¹ := inv_neg_mat _
  rw [hsub, hinv_neg] at hinv
  rw [hinv]
  congr 1 <;> simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_eq_add_neg]

/-- Top-left block of $\mathbf{P}^{-1}$ in Proposition 1, Part 2 (`eq:inv2-1`). -/
theorem inv_fromBlocks_toBlocks₁₁_of_isUnit₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    (fromBlocks A B C D)⁻¹.toBlocks₁₁ = -(B * D⁻¹ * C - A)⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₂₂ B C D hP hD, toBlocks_fromBlocks₁₁]

/-- Top-right block of $\mathbf{P}^{-1}$ in Proposition 1, Part 2. -/
theorem inv_fromBlocks_toBlocks₁₂_of_isUnit₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    (fromBlocks A B C D)⁻¹.toBlocks₁₂ = (B * D⁻¹ * C - A)⁻¹ * B * D⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₂₂ B C D hP hD, toBlocks_fromBlocks₁₂]

/-- Bottom-left block of $\mathbf{P}^{-1}$ in Proposition 1, Part 2. -/
theorem inv_fromBlocks_toBlocks₂₁_of_isUnit₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    (fromBlocks A B C D)⁻¹.toBlocks₂₁ = D⁻¹ * C * (B * D⁻¹ * C - A)⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₂₂ B C D hP hD, toBlocks_fromBlocks₂₁]

/-- Bottom-right block of $\mathbf{P}^{-1}$ in Proposition 1, Part 2 (`eq:inv2-4`). -/
theorem inv_fromBlocks_toBlocks₂₂_of_isUnit₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R)
    (C : Matrix ιM ιN R) (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    (fromBlocks A B C D)⁻¹.toBlocks₂₂ = D⁻¹ - D⁻¹ * C * (B * D⁻¹ * C - A)⁻¹ * B * D⁻¹ := by
  rw [inv_fromBlocks_eq_of_isUnit₂₂ B C D hP hD, toBlocks_fromBlocks₂₂]

/-- **Proposition 1, Part 3 (equivalence of the two block-inverse forms)**: when $\mathbf{P}$,
$\mathbf{A}$, and $\mathbf{D}$ are all invertible, the two Schur-complement block inverse
formulas `eq:inv1-1`–`eq:inv1-4` and `eq:inv2-1`–`eq:inv2-4` are identical. -/
theorem blockInv₁₁_eq_blockInv₂₂ {A : Matrix ιN ιN R} (B : Matrix ιN ιM R) (C : Matrix ιM ιN R)
    (D : Matrix ιM ιM R) (hP : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) (hD : IsUnit D) :
    fromBlocks
      (A⁻¹ - A⁻¹ * B * (C * A⁻¹ * B - D)⁻¹ * C * A⁻¹)
      (A⁻¹ * B * (C * A⁻¹ * B - D)⁻¹)
      ((C * A⁻¹ * B - D)⁻¹ * C * A⁻¹)
      (-(C * A⁻¹ * B - D)⁻¹) =
    fromBlocks
      (-(B * D⁻¹ * C - A)⁻¹)
      ((B * D⁻¹ * C - A)⁻¹ * B * D⁻¹)
      (D⁻¹ * C * (B * D⁻¹ * C - A)⁻¹)
      (D⁻¹ - D⁻¹ * C * (B * D⁻¹ * C - A)⁻¹ * B * D⁻¹) := by
  rw [← inv_fromBlocks_eq_of_isUnit₁₁ B C D hP hA, ← inv_fromBlocks_eq_of_isUnit₂₂ B C D hP hD]

end BlockMatrixInverse

end Papers.arxiv_2504_06790
