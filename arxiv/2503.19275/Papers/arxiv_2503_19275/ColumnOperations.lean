module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Column Operations for Cylindrical Boundary Measurement Matrices

This module formalizes the four elementary column operations of Section 3 of David Whiting,
*Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`), together with their basic algebraic properties, invertibility of positive
rescalings and cyclic shifts, and column insertion and deletion helpers.

## Main declarations

- `Papers.arxiv_2503_19275.colJoin`, `Papers.arxiv_2503_19275.colDouble`,
  `Papers.arxiv_2503_19275.colShift`, `Papers.arxiv_2503_19275.colShiftLeft`,
  `Papers.arxiv_2503_19275.colRescale`, `Papers.arxiv_2503_19275.colDelete`:
  elementary column operations on `Matrix (Fin m) (Fin n) ℝ`.
- `Papers.arxiv_2503_19275.ColOpStep`, `Papers.arxiv_2503_19275.IsConstructibleFrom`:
  one-step and reflexive-transitive constructibility relations via Join, Double, Cyclic Shift,
  and nonnegative Re-scale (`a ≥ 0`), with transitivity (`IsConstructibleFrom.trans`), entrywise
  nonnegativity preservation (`IsNonnegMatrix`, `IsConstructibleFrom.isNonnegMatrix`), left
  matrix multiplication compatibility (`IsConstructibleFrom.mul_left`), and column-reversal
  symmetry (`IsConstructibleFrom.submatrix_revPerm`).
- `Papers.arxiv_2503_19275.PosRescaleShiftStep`,
  `Papers.arxiv_2503_19275.IsPosRescaleShiftFrom`,
  `Papers.arxiv_2503_19275.IsPosRescaleShiftFrom.symm`,
  `Papers.arxiv_2503_19275.IsPosRescaleShiftFrom.isConstructibleFrom_iff`,
  `Papers.arxiv_2503_19275.RescaleShiftStep`,
  `Papers.arxiv_2503_19275.IsRescaleShiftFrom`,
  `Papers.arxiv_2503_19275.exists_zero_rescale_not_symm`:
  invertibility and constructibility equivalence for strictly positive rescalings and cyclic
  shifts, plus a counterexample showing that zero rescaling (`a = 0`) is not reversible.
- `Papers.arxiv_2503_19275.cycPrev`, `Papers.arxiv_2503_19275.cycNext`,
  `Papers.arxiv_2503_19275.isConstructibleFrom_colDelete_zero`,
  `Papers.arxiv_2503_19275.isConstructibleFrom_zero_one`,
  `Papers.arxiv_2503_19275.isConstructibleFrom_colDelete_of_cone`,
  `Papers.arxiv_2503_19275.isConstructibleFrom_updateCol_sub_cycNext`,
  `Papers.arxiv_2503_19275.isConstructibleFrom_updateCol_sub_cycPrev`:
  reconstructing a matrix after deleting a zero column, deleting a column in the nonnegative cone
  of its cyclic neighbors, or subtracting a nonnegative multiple of an adjacent column.

## Source correspondence

- `main.tex` (`arXiv:2503.19275`):
  - Section 3:
    - Definition 3.3 (lines 382–391): `colJoin`, `colDouble`,
      `colShift`, `colRescale`, `ColOpStep`, `IsConstructibleFrom`.
    - Remark 3.4 (lines 393–395): `IsConstructibleFrom.trans`.
    - Lemma 3.6 (unlabelled, lines 532–538): `IsPosRescaleShiftFrom.symm`,
      `IsPosRescaleShiftFrom.isConstructibleFrom_iff`, and `exists_zero_rescale_not_symm`.
  - Section 4, equation in proof of Theorem 4.9 (lines 638–641):
    `isConstructibleFrom_one_fin2`.
  - Section 5, equation in proof of Theorem 5.8 (lines 751–756):
    `isConstructibleFrom_one_fin3_monomial`, `isConstructibleFrom_one_fin3_single_zero`.

## Formalization notes

- In Lemma 3.6 (`main.tex`, lines 532–542), Definition 3.3 permits `a = 0` in the Re-scale
  operation (`a ≥ 0`), whereas the proof of Lemma 3.6 asserts that the re-scale operator is
  invertible. At `a = 0`, rescaling `1 : Matrix (Fin 2) (Fin 2) ℝ` produces `0`, from which `1`
  cannot be reconstructed (`exists_zero_rescale_not_symm`). Restricting Re-scale in Lemma 3.6 to
  strictly positive scalars `0 < a` (`IsPosRescaleShiftFrom`) makes both parts (a) and (b) hold.
-/

public section

namespace Papers.arxiv_2503_19275

open Matrix

section Definitions

variable {m n : ℕ}

/-- **Join**: merge adjacent columns `i.castSucc` and `i.succ` of an `m × (n + 2)` matrix `M`
into their sum `M.col i.castSucc + M.col i.succ`, producing an `m × (n + 1)` matrix. -/
@[expose]
def colJoin (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun r j ↦
    if j.val < i.val then M r ⟨j.val, by omega⟩
    else if j.val = i.val then M r ⟨i.val, by omega⟩ + M r ⟨i.val + 1, by omega⟩
    else M r ⟨j.val + 1, by omega⟩

/-- Definitional unfolding of `colJoin`. -/
theorem colJoin_def (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) :
    colJoin M i = Matrix.of fun r j ↦
      if j.val < i.val then M r ⟨j.val, by omega⟩
      else if j.val = i.val then M r ⟨i.val, by omega⟩ + M r ⟨i.val + 1, by omega⟩
      else M r ⟨j.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem colJoin_apply (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) (r : Fin m)
    (j : Fin (n + 1)) :
    colJoin M i r j =
      if j.val < i.val then M r ⟨j.val, by omega⟩
      else if j.val = i.val then M r ⟨i.val, by omega⟩ + M r ⟨i.val + 1, by omega⟩
      else M r ⟨j.val + 1, by omega⟩ := rfl

/-- **Double**: duplicate column `i` of an `m × n` matrix `M` into two adjacent identical columns
at positions `i.castSucc` and `i.succ`, producing an `m × (n + 1)` matrix. -/
@[expose]
def colDouble (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun r j ↦
    if h : j.val ≤ i.val then M r ⟨j.val, lt_of_le_of_lt h i.isLt⟩
    else M r ⟨j.val - 1, by omega⟩

/-- Definitional unfolding of `colDouble`. -/
theorem colDouble_def (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    colDouble M i = Matrix.of fun r j ↦
      if h : j.val ≤ i.val then M r ⟨j.val, lt_of_le_of_lt h i.isLt⟩
      else M r ⟨j.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem colDouble_apply (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (r : Fin m)
    (j : Fin (n + 1)) :
    colDouble M i r j =
      if h : j.val ≤ i.val then M r ⟨j.val, lt_of_le_of_lt h i.isLt⟩
      else M r ⟨j.val - 1, by omega⟩ := rfl

/-- **Cyclic Shift**: cyclically shift columns right by one step,
`[v₁ | v₂ | ⋯ | vₙ] ↦ [vₙ | v₁ | ⋯ | vₙ₋₁]`. -/
@[expose]
def colShift (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  M.submatrix id (finRotate n).symm

/-- Definitional unfolding of `colShift`. -/
theorem colShift_def (M : Matrix (Fin m) (Fin n) ℝ) :
    colShift M = M.submatrix id (finRotate n).symm := rfl

@[simp, grind =]
theorem colShift_apply (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (j : Fin n) :
    colShift M r j = M r ((finRotate n).symm j) := rfl

/-- Inverse cyclic shift of columns: `[v₁ | v₂ | ⋯ | vₙ] ↦ [v₂ | ⋯ | vₙ | v₁]`. -/
@[expose]
def colShiftLeft (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  M.submatrix id (finRotate n)

/-- Definitional unfolding of `colShiftLeft`. -/
theorem colShiftLeft_def (M : Matrix (Fin m) (Fin n) ℝ) :
    colShiftLeft M = M.submatrix id (finRotate n) := rfl

@[simp, grind =]
theorem colShiftLeft_apply (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (j : Fin n) :
    colShiftLeft M r j = M r (finRotate n j) := rfl

/-- **Re-scale**: multiply column `i` of `M` by scalar `a : ℝ` (with `0 ≤ a` enforced in
`ColOpStep`). -/
@[expose]
def colRescale (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (a : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  M.updateCol i (a • fun r ↦ M r i)

/-- Definitional unfolding of `colRescale`. -/
theorem colRescale_def (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (a : ℝ) :
    colRescale M i a = M.updateCol i (a • fun r ↦ M r i) := rfl

@[simp, grind =]
theorem colRescale_apply (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (a : ℝ) (r : Fin m)
    (j : Fin n) :
    colRescale M i a r j = if j = i then a * M r i else M r j := by
  simp [colRescale_def, updateCol_apply]

/-- Delete column `i` of an `m × (n + 1)` matrix `M`, yielding `M.submatrix id i.succAbove`. -/
@[expose]
def colDelete (M : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    Matrix (Fin m) (Fin n) ℝ :=
  M.submatrix id i.succAbove

/-- Definitional unfolding of `colDelete`. -/
theorem colDelete_def (M : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    colDelete M i = M.submatrix id i.succAbove := rfl

@[simp, grind =]
theorem colDelete_apply (M : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) (r : Fin m)
    (j : Fin n) :
    colDelete M i r j = M r (i.succAbove j) := rfl

/-- One elementary column operation step transforming an `m × n₁` matrix `M'` into an
`m × n₂` matrix `M`. -/
inductive ColOpStep {m : ℕ} :
    ∀ {n₁ n₂ : ℕ}, Matrix (Fin m) (Fin n₁) ℝ → Matrix (Fin m) (Fin n₂) ℝ → Prop
  | join {n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) :
      ColOpStep M (colJoin M i)
  | double {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
      ColOpStep M (colDouble M i)
  | shift {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
      ColOpStep M (colShift M)
  | rescale {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
      ColOpStep M (colRescale M i a)

/-- Reflexive-transitive closure of `ColOpStep`: `IsConstructibleFrom M M'` means that `M` can be
obtained from `M'` by applying a finite sequence of elementary column operations. -/
inductive IsConstructibleFrom {m : ℕ} :
    ∀ {n₂ n₁ : ℕ}, Matrix (Fin m) (Fin n₂) ℝ → Matrix (Fin m) (Fin n₁) ℝ → Prop
  | refl {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : IsConstructibleFrom M M
  | step {n₁ n₂ n₃ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ} {M₂ : Matrix (Fin m) (Fin n₂) ℝ}
      {M₃ : Matrix (Fin m) (Fin n₃) ℝ} (h₁₂ : ColOpStep M₁ M₂)
      (h₂₃ : IsConstructibleFrom M₃ M₂) : IsConstructibleFrom M₃ M₁

/-- One-step relation restricted to cyclic shifts and strictly positive column rescalings (`0 < a`),
corresponding to the invertible subgroup of column operations. -/
inductive PosRescaleShiftStep {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop
  | shift (M : Matrix (Fin m) (Fin n) ℝ) : PosRescaleShiftStep M (colShift M)
  | rescale (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) {a : ℝ} (ha : 0 < a) :
      PosRescaleShiftStep M (colRescale M i a)

/-- `IsPosRescaleShiftFrom M M'` holds when `M` can be constructed from `M'` using only cyclic
shifts and strictly positive column rescalings (`0 < a`). -/
@[expose]
def IsPosRescaleShiftFrom {m n : ℕ} (M M' : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Relation.ReflTransGen PosRescaleShiftStep M' M

/-- Definitional unfolding of `IsPosRescaleShiftFrom`. -/
theorem isPosRescaleShiftFrom_def {m n : ℕ} (M M' : Matrix (Fin m) (Fin n) ℝ) :
    IsPosRescaleShiftFrom M M' = Relation.ReflTransGen PosRescaleShiftStep M' M := rfl

end Definitions

section BasicProperties

/-- Every single elementary column operation witnesses constructibility. -/
theorem ColOpStep.toIsConstructibleFrom {m n₁ n₂ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} (h : ColOpStep M₁ M₂) : IsConstructibleFrom M₂ M₁ :=
  IsConstructibleFrom.step h (IsConstructibleFrom.refl M₂)

/-- Constructibility is transitive. -/
theorem IsConstructibleFrom.trans {m n₁ n₂ n₃ : ℕ} {M₃ : Matrix (Fin m) (Fin n₃) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    (h₃₂ : IsConstructibleFrom M₃ M₂) (h₂₁ : IsConstructibleFrom M₂ M₁) :
    IsConstructibleFrom M₃ M₁ := by
  induction h₂₁ with
  | refl => exact h₃₂
  | step h₁₂ _ ih => exact IsConstructibleFrom.step h₁₂ (ih h₃₂)

/-- Prepend or append one step on the target side of constructibility. -/
theorem IsConstructibleFrom.step_left {m n₁ n₂ n₃ : ℕ} {M₃ : Matrix (Fin m) (Fin n₃) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    (h₃₂ : ColOpStep M₂ M₃) (h₂₁ : IsConstructibleFrom M₂ M₁) :
    IsConstructibleFrom M₃ M₁ :=
  h₃₂.toIsConstructibleFrom.trans h₂₁

/-- Entrywise nonnegativity of a real matrix. -/
@[expose]
def IsNonnegMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ r c, 0 ≤ M r c

/-- Definitional unfolding of `IsNonnegMatrix`. -/
theorem isNonnegMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsNonnegMatrix M = ∀ r c, 0 ≤ M r c := rfl

/-- Characterization of entrywise nonnegativity. -/
@[simp, grind =]
theorem isNonnegMatrix_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsNonnegMatrix M ↔ ∀ r c, 0 ≤ M r c := Iff.rfl

/-- The `m × m` identity matrix is entrywise nonnegative. -/
theorem IsNonnegMatrix.one (m : ℕ) : IsNonnegMatrix (1 : Matrix (Fin m) (Fin m) ℝ) := by
  intro r c
  by_cases h : r = c <;> simp [Matrix.one_apply, h]

/-- `colJoin` preserves entrywise nonnegativity. -/
theorem IsNonnegMatrix.colJoin {m n : ℕ} {M : Matrix (Fin m) (Fin (n + 2)) ℝ}
    (hM : IsNonnegMatrix M) (i : Fin (n + 1)) : IsNonnegMatrix (colJoin M i) := by
  intro r j
  simp only [colJoin_apply]
  split_ifs
  · exact hM r _
  · exact add_nonneg (hM r _) (hM r _)
  · exact hM r _

/-- `colDouble` preserves entrywise nonnegativity. -/
theorem IsNonnegMatrix.colDouble {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsNonnegMatrix M) (i : Fin n) : IsNonnegMatrix (colDouble M i) := by
  intro r j
  simp only [colDouble_apply]
  split_ifs <;> exact hM r _

/-- `colShift` preserves entrywise nonnegativity. -/
theorem IsNonnegMatrix.colShift {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsNonnegMatrix M) : IsNonnegMatrix (colShift M) := fun r _ ↦ hM r _

/-- `colShiftLeft` preserves entrywise nonnegativity. -/
theorem IsNonnegMatrix.colShiftLeft {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsNonnegMatrix M) : IsNonnegMatrix (colShiftLeft M) := fun r _ ↦ hM r _

/-- `colRescale` by a nonnegative scalar preserves entrywise nonnegativity. -/
theorem IsNonnegMatrix.colRescale {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsNonnegMatrix M) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    IsNonnegMatrix (colRescale M i a) := by
  intro r j
  simp only [colRescale_apply]
  split_ifs
  · exact mul_nonneg ha (hM r i)
  · exact hM r j

/-- `colDelete` preserves entrywise nonnegativity. -/
theorem IsNonnegMatrix.colDelete {m n : ℕ} {M : Matrix (Fin m) (Fin (n + 1)) ℝ}
    (hM : IsNonnegMatrix M) (i : Fin (n + 1)) : IsNonnegMatrix (colDelete M i) :=
  fun r _ ↦ hM r _

/-- Every `ColOpStep` preserves entrywise nonnegativity. -/
theorem ColOpStep.isNonnegMatrix {m n₁ n₂ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} (h : ColOpStep M₁ M₂) (hM₁ : IsNonnegMatrix M₁) :
    IsNonnegMatrix M₂ := by
  cases h with
  | join M i => exact hM₁.colJoin i
  | double M i => exact hM₁.colDouble i
  | shift M => exact hM₁.colShift
  | rescale M i ha => exact hM₁.colRescale i ha

/-- Every constructible matrix from a nonnegative matrix is entrywise nonnegative. -/
theorem IsConstructibleFrom.isNonnegMatrix {m n₁ n₂ : ℕ} {M : Matrix (Fin m) (Fin n₂) ℝ}
    {M' : Matrix (Fin m) (Fin n₁) ℝ} (h : IsConstructibleFrom M M')
    (hM' : IsNonnegMatrix M') : IsNonnegMatrix M := by
  induction h with
  | refl => exact hM'
  | step h₁₂ _ ih => exact ih (h₁₂.isNonnegMatrix hM')

/-- Left matrix multiplication commutes with `colJoin`. -/
theorem mul_colJoin {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) :
    A * colJoin M i = colJoin (A * M) i := by
  ext r j
  simp only [Matrix.mul_apply, colJoin_apply]
  split_ifs
  · rfl
  · simp [mul_add, Finset.sum_add_distrib]
  · rfl

/-- Left matrix multiplication commutes with `colDouble`. -/
theorem mul_colDouble {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    A * colDouble M i = colDouble (A * M) i := by
  ext r j
  simp only [Matrix.mul_apply, colDouble_apply]
  split_ifs <;> rfl

/-- Left matrix multiplication commutes with `colShift`. -/
theorem mul_colShift {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    A * colShift M = colShift (A * M) := by
  ext r j
  simp [Matrix.mul_apply, colShift_apply]

/-- Left matrix multiplication commutes with `colShiftLeft`. -/
theorem mul_colShiftLeft {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    A * colShiftLeft M = colShiftLeft (A * M) := by
  ext r j
  simp [Matrix.mul_apply, colShiftLeft_apply]

/-- Left matrix multiplication commutes with `colRescale`. -/
theorem mul_colRescale {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (a : ℝ) :
    A * colRescale M i a = colRescale (A * M) i a := by
  ext r j
  simp only [Matrix.mul_apply, colRescale_apply]
  split_ifs with h
  · simp [mul_left_comm, ← Finset.mul_sum]
  · rfl

/-- Left matrix multiplication commutes with `colDelete`. -/
theorem mul_colDelete {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    A * colDelete M i = colDelete (A * M) i := by
  ext r j
  simp [Matrix.mul_apply, colDelete_apply]

/-- Left multiplication preserves single elementary column operations. -/
theorem ColOpStep.mul_left {k m n₁ n₂ : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    {M₁ : Matrix (Fin m) (Fin n₁) ℝ} {M₂ : Matrix (Fin m) (Fin n₂) ℝ}
    (h : ColOpStep M₁ M₂) : ColOpStep (A * M₁) (A * M₂) := by
  cases h with
  | join => rw [mul_colJoin]; exact ColOpStep.join _ _
  | double => rw [mul_colDouble]; exact ColOpStep.double _ _
  | shift => rw [mul_colShift]; exact ColOpStep.shift _
  | rescale _ _ ha => rw [mul_colRescale]; exact ColOpStep.rescale _ _ ha

/-- Left multiplication preserves constructibility. -/
theorem IsConstructibleFrom.mul_left {k m n₁ n₂ : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    {M : Matrix (Fin m) (Fin n₂) ℝ} {M' : Matrix (Fin m) (Fin n₁) ℝ}
    (h : IsConstructibleFrom M M') : IsConstructibleFrom (A * M) (A * M') := by
  induction h with
  | refl => exact IsConstructibleFrom.refl _
  | step h₁₂ _ ih => exact IsConstructibleFrom.step (h₁₂.mul_left A) ih

end BasicProperties

section CyclicShiftsAndLemma36

private theorem finOfNat_zero (n : ℕ) [NeZero n] : Fin.ofNat n 0 = 0 := rfl

private theorem finOfNat_succ (n : ℕ) [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  simp [Fin.ofNat, Fin.val_add]

/-- Entrywise formula for iterating `colShift`. -/
theorem colShift_iterate_apply {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m)
    (j : Fin n) :
    (colShift^[k] M) r j = M r (((finRotate n).symm)^[k] j) := by
  induction k generalizing M j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', colShift_apply, ih M ((finRotate n).symm j)]
    rfl

private theorem finRotate_symm_iterate_eq {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((finRotate n).symm)^[k] j = j - Fin.ofNat n k := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_symm_apply, ih, finOfNat_succ, sub_sub]

/-- Shifting an `m × n` matrix right by `n` columns returns the original matrix. -/
theorem colShift_iterate_eq_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colShift^[n] M = M := by
  rcases n with _ | n
  · rfl
  · ext r j
    rw [colShift_iterate_apply, finRotate_symm_iterate_eq]
    have h0 : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp [Fin.ofNat])
    rw [h0, sub_zero]

/-- Shifting right followed by shifting left returns the original matrix. -/
@[simp]
theorem colShiftLeft_colShift {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colShiftLeft (colShift M) = M := by
  ext r j
  exact congrArg (M r) ((finRotate n).symm_apply_apply j)

/-- Shifting left followed by shifting right returns the original matrix. -/
@[simp]
theorem colShift_colShiftLeft {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colShift (colShiftLeft M) = M := by
  ext r j
  exact congrArg (M r) ((finRotate n).apply_symm_apply j)

/-- `colShiftLeft` equals `n - 1` right cyclic shifts (`colShift`). -/
theorem colShiftLeft_eq_colShift_iterate {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colShiftLeft M = colShift^[n - 1] M := by
  rcases n with _ | n
  · ext r j; exact j.elim0
  · ext r j
    simp only [Nat.add_sub_cancel, colShiftLeft_apply, finRotate_apply,
      colShift_iterate_apply, finRotate_symm_iterate_eq]
    have h0 : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp [Fin.ofNat])
    rw [finOfNat_succ] at h0
    have h1 : (1 : Fin (n + 1)) = -Fin.ofNat (n + 1) n := by
      rw [← add_left_inj (Fin.ofNat (n + 1) n)]
      simp
    rw [h1, ← sub_eq_add_neg]

/-- Any number of cyclic right shifts is constructible from the original matrix. -/
theorem isConstructibleFrom_colShift_iterate {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsConstructibleFrom (colShift^[k] M) M := by
  induction k with
  | zero => exact IsConstructibleFrom.refl M
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step_left (ColOpStep.shift _)

/-- Left cyclic shift is constructible from the original matrix. -/
theorem isConstructibleFrom_colShiftLeft {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsConstructibleFrom (colShiftLeft M) M := by
  rw [colShiftLeft_eq_colShift_iterate]
  exact isConstructibleFrom_colShift_iterate (n - 1) M

/-- Reversing columns commutes with `colJoin` at the reversed merge index. -/
theorem colJoin_submatrix_revPerm {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    (i : Fin (n + 1)) :
    (colJoin M i).submatrix id Fin.revPerm = colJoin (M.submatrix id Fin.revPerm) i.rev := by
  ext r j
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, colJoin_apply, Fin.val_rev]
  split_ifs <;> try omega
  · exact congrArg (M r) (Fin.ext (by simp only [Fin.val_rev]; omega))
  · rw [add_comm]
    congr 1 <;> exact congrArg (M r) (Fin.ext (by simp only [Fin.val_rev]; omega))
  · exact congrArg (M r) (Fin.ext (by simp only [Fin.val_rev]; omega))

/-- Reversing columns commutes with `colDouble` at the reversed column index. -/
theorem colDouble_submatrix_revPerm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    (colDouble M i).submatrix id Fin.revPerm = colDouble (M.submatrix id Fin.revPerm) i.rev := by
  rcases n with _ | n
  · exact i.elim0
  · ext r j
    simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, colDouble_apply, Fin.val_rev]
    split_ifs <;> try omega
    · exact congrArg (M r) (Fin.ext (by simp only [Fin.val_rev]; omega))
    · exact congrArg (M r) (Fin.ext (by simp only [Fin.val_rev]; omega))

private theorem finRotate_symm_rev {n : ℕ} (j : Fin n) :
    (finRotate n).symm j.rev = (finRotate n j).rev := by
  rcases n with _ | n
  · exact j.elim0
  · by_cases hj : j = Fin.last n
    · subst hj
      rw [Fin.rev_last, finRotate_last, Fin.rev_zero]
      exact (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
    · have hjlt : j.val < n := Fin.val_lt_last hj
      have hjrev0 : j.rev ≠ 0 := fun h ↦
        hj (Fin.rev_inj.mp (by simpa [Fin.rev_last] using h))
      rw [finRotate_symm_apply, finRotate_apply]
      apply Fin.ext
      rw [Fin.val_sub_one_of_ne_zero hjrev0, Fin.val_rev, Fin.val_rev,
        Fin.val_add_one_of_lt hjlt]
      omega

/-- Reversing columns turns a right cyclic shift into a left cyclic shift. -/
theorem colShift_submatrix_revPerm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (colShift M).submatrix id Fin.revPerm = colShiftLeft (M.submatrix id Fin.revPerm) := by
  ext r j
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, colShift_apply, colShiftLeft_apply]
  rw [finRotate_symm_rev]

/-- Reversing columns commutes with `colRescale` at the reversed column index. -/
theorem colRescale_submatrix_revPerm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n)
    (a : ℝ) :
    (colRescale M i a).submatrix id Fin.revPerm =
      colRescale (M.submatrix id Fin.revPerm) i.rev a := by
  ext r j
  simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, colRescale_apply, Fin.rev_eq_iff,
    Fin.rev_rev]

/-- Single elementary column operations remain constructible after reversing column order. -/
theorem ColOpStep.submatrix_revPerm {m n₁ n₂ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} (h : ColOpStep M₁ M₂) :
    IsConstructibleFrom (M₂.submatrix id Fin.revPerm) (M₁.submatrix id Fin.revPerm) := by
  cases h with
  | join M i =>
    rw [colJoin_submatrix_revPerm]
    exact (ColOpStep.join _ _).toIsConstructibleFrom
  | double M i =>
    rw [colDouble_submatrix_revPerm]
    exact (ColOpStep.double _ _).toIsConstructibleFrom
  | shift M =>
    rw [colShift_submatrix_revPerm]
    exact isConstructibleFrom_colShiftLeft _
  | rescale M i ha =>
    rw [colRescale_submatrix_revPerm]
    exact (ColOpStep.rescale _ _ ha).toIsConstructibleFrom

/-- Constructibility is invariant under column reversal (`Fin.revPerm`). -/
theorem IsConstructibleFrom.submatrix_revPerm {m n₁ n₂ : ℕ} {M : Matrix (Fin m) (Fin n₂) ℝ}
    {M' : Matrix (Fin m) (Fin n₁) ℝ} (h : IsConstructibleFrom M M') :
    IsConstructibleFrom (M.submatrix id Fin.revPerm) (M'.submatrix id Fin.revPerm) := by
  induction h with
  | refl => exact IsConstructibleFrom.refl _
  | step h₁₂ _ ih => exact ih.trans h₁₂.submatrix_revPerm

/-- Every positive-rescale or cyclic-shift step is an elementary column operation. -/
theorem PosRescaleShiftStep.toColOpStep {m n : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) ℝ}
    (h : PosRescaleShiftStep M₁ M₂) : ColOpStep M₁ M₂ := by
  cases h with
  | shift => exact ColOpStep.shift M₁
  | rescale i ha => exact ColOpStep.rescale M₁ i ha.le

/-- Every single `PosRescaleShiftStep` witnesses `IsPosRescaleShiftFrom`. -/
theorem PosRescaleShiftStep.toIsPosRescaleShiftFrom {m n : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) ℝ}
    (h : PosRescaleShiftStep M₁ M₂) : IsPosRescaleShiftFrom M₂ M₁ :=
  Relation.ReflTransGen.single h

/-- Reflexivity of `IsPosRescaleShiftFrom`. -/
theorem IsPosRescaleShiftFrom.refl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPosRescaleShiftFrom M M :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsPosRescaleShiftFrom`. -/
theorem IsPosRescaleShiftFrom.trans {m n : ℕ} {M₃ M₂ M₁ : Matrix (Fin m) (Fin n) ℝ}
    (h₃₂ : IsPosRescaleShiftFrom M₃ M₂) (h₂₁ : IsPosRescaleShiftFrom M₂ M₁) :
    IsPosRescaleShiftFrom M₃ M₁ :=
  Relation.ReflTransGen.trans h₂₁ h₃₂

/-- Iterated `colShift` belongs to `IsPosRescaleShiftFrom`. -/
theorem isPosRescaleShiftFrom_colShift_iterate {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPosRescaleShiftFrom (colShift^[k] M) M := by
  induction k with
  | zero => exact IsPosRescaleShiftFrom.refl M
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (PosRescaleShiftStep.shift _).toIsPosRescaleShiftFrom.trans ih

/-- Left cyclic shift belongs to `IsPosRescaleShiftFrom`. -/
theorem isPosRescaleShiftFrom_colShiftLeft {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPosRescaleShiftFrom (colShiftLeft M) M := by
  rw [colShiftLeft_eq_colShift_iterate]
  exact isPosRescaleShiftFrom_colShift_iterate (n - 1) M

/-- Constructibility via positive rescalings and shifts implies general constructibility. -/
theorem IsPosRescaleShiftFrom.toIsConstructibleFrom {m n : ℕ} {M M' : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPosRescaleShiftFrom M M') : IsConstructibleFrom M M' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact IsConstructibleFrom.refl M
  | head hstep _ ih => exact IsConstructibleFrom.step hstep.toColOpStep ih

private theorem colRescale_colRescale_inv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n)
    {a : ℝ} (ha : a ≠ 0) : colRescale (colRescale M i a) i a⁻¹ = M := by
  ext r j
  simp only [colRescale_apply]
  split_ifs with h
  · subst h; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · rfl

private theorem PosRescaleShiftStep.symm {m n : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin n) ℝ}
    (h : PosRescaleShiftStep M₁ M₂) : IsPosRescaleShiftFrom M₁ M₂ := by
  cases h with
  | shift =>
    have hs := isPosRescaleShiftFrom_colShiftLeft (colShift M₁)
    rwa [colShiftLeft_colShift] at hs
  | @rescale i a ha =>
    have hinv := colRescale_colRescale_inv M₁ i ha.ne'
    have hs :=
      (PosRescaleShiftStep.rescale (colRescale M₁ i a) i (inv_pos.mpr ha)).toIsPosRescaleShiftFrom
    rwa [hinv] at hs

/-- Positive rescalings and cyclic shifts form a symmetric relation. -/
theorem IsPosRescaleShiftFrom.symm {m n : ℕ} {M M' : Matrix (Fin m) (Fin n) ℝ}
    (h : IsPosRescaleShiftFrom M M') : IsPosRescaleShiftFrom M' M := by
  induction h with
  | refl => exact IsPosRescaleShiftFrom.refl M'
  | tail _ hstep ih => exact ih.trans hstep.symm

/-- Matrices related by positive rescalings and cyclic shifts are constructible from the same
matrices. -/
theorem IsPosRescaleShiftFrom.isConstructibleFrom_iff {m n n'' : ℕ}
    {M M' : Matrix (Fin m) (Fin n) ℝ} {M'' : Matrix (Fin m) (Fin n'') ℝ}
    (h : IsPosRescaleShiftFrom M M') :
    IsConstructibleFrom M M'' ↔ IsConstructibleFrom M' M'' :=
  ⟨fun hM ↦ h.symm.toIsConstructibleFrom.trans hM, fun hM' ↦ h.toIsConstructibleFrom.trans hM'⟩

/-- Unguarded one-step relation allowing nonnegative rescalings (`0 ≤ a`) and cyclic shifts. -/
inductive RescaleShiftStep {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → Prop
  | shift (M : Matrix (Fin m) (Fin n) ℝ) : RescaleShiftStep M (colShift M)
  | rescale (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
      RescaleShiftStep M (colRescale M i a)

/-- Reflexive-transitive closure of `RescaleShiftStep` allowing zero rescalings. -/
@[expose]
def IsRescaleShiftFrom {m n : ℕ} (M M' : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Relation.ReflTransGen RescaleShiftStep M' M

/-- Definitional unfolding of `IsRescaleShiftFrom`. -/
theorem isRescaleShiftFrom_def {m n : ℕ} (M M' : Matrix (Fin m) (Fin n) ℝ) :
    IsRescaleShiftFrom M M' = Relation.ReflTransGen RescaleShiftStep M' M := rfl

private theorem ColOpStep.eq_zero {m n₁ n₂ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} (h : ColOpStep M₁ M₂) (hz : M₁ = 0) : M₂ = 0 := by
  subst hz
  cases h with
  | join _ i => ext r j; simp only [colJoin_apply, Matrix.zero_apply]; split_ifs <;> simp
  | double _ i => ext r j; simp only [colDouble_apply, Matrix.zero_apply]; split_ifs <;> rfl
  | shift _ => ext r j; simp [colShift_apply]
  | rescale _ i ha =>
    ext r j; simp only [colRescale_apply, Matrix.zero_apply]; split_ifs <;> simp

private theorem IsConstructibleFrom.eq_zero {m n₁ n₂ : ℕ} {M : Matrix (Fin m) (Fin n₂) ℝ}
    {M' : Matrix (Fin m) (Fin n₁) ℝ} (h : IsConstructibleFrom M M') (hz : M' = 0) : M = 0 := by
  induction h with
  | refl => exact hz
  | step h₁₂ _ ih => exact ih (h₁₂.eq_zero hz)

/-- Zero rescaling (`a = 0`) maps `1` to `0`, from which `1` cannot be reconstructed. -/
theorem exists_zero_rescale_not_symm :
    IsRescaleShiftFrom (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsConstructibleFrom (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · let M₁ : Matrix (Fin 2) (Fin 2) ℝ := colRescale (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    have hzero : colRescale M₁ 1 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r j
      fin_cases r <;> fin_cases j <;> simp [M₁, colRescale_apply]
    rw [← hzero]
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (RescaleShiftStep.rescale 1 0 le_rfl))
      (Relation.ReflTransGen.single (RescaleShiftStep.rescale M₁ 1 le_rfl))
  · intro h
    have h00 := congrFun (congrFun (h.eq_zero rfl) 0) 0
    simp at h00

end CyclicShiftsAndLemma36

section CyclicNeighborsAndDeletions

/-- Cyclic predecessor in `Fin (n + 1)`. -/
@[expose]
def cycPrev {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  (finRotate (n + 1)).symm i

/-- Definitional unfolding of `cycPrev`. -/
theorem cycPrev_def {n : ℕ} (i : Fin (n + 1)) :
    cycPrev i = (finRotate (n + 1)).symm i := rfl

/-- Cyclic successor in `Fin (n + 1)`. -/
@[expose]
def cycNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  finRotate (n + 1) i

/-- Definitional unfolding of `cycNext`. -/
theorem cycNext_def {n : ℕ} (i : Fin (n + 1)) :
    cycNext i = finRotate (n + 1) i := rfl

/-- Arithmetic characterization of `cycPrev`. -/
theorem cycPrev_eq_sub_one {n : ℕ} (i : Fin (n + 1)) : cycPrev i = i - 1 :=
  finRotate_symm_apply i

/-- Arithmetic characterization of `cycNext`. -/
theorem cycNext_eq_add_one {n : ℕ} (i : Fin (n + 1)) : cycNext i = i + 1 :=
  finRotate_apply i

@[simp]
theorem cycNext_cycPrev {n : ℕ} (i : Fin (n + 1)) : cycNext (cycPrev i) = i :=
  Equiv.apply_symm_apply (finRotate (n + 1)) i

@[simp]
theorem cycPrev_cycNext {n : ℕ} (i : Fin (n + 1)) : cycPrev (cycNext i) = i :=
  Equiv.symm_apply_apply (finRotate (n + 1)) i

@[simp]
theorem cycNext_zero {n : ℕ} : cycNext (0 : Fin (n + 1)) = 1 :=
  finRotate_apply_zero

@[simp]
theorem cycNext_last {n : ℕ} : cycNext (Fin.last n) = 0 :=
  finRotate_last

@[simp]
theorem cycPrev_zero {n : ℕ} : cycPrev (0 : Fin (n + 1)) = Fin.last n :=
  (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm

@[simp]
theorem cycPrev_succ {n : ℕ} (i : Fin n) : cycPrev i.succ = i.castSucc := by
  rw [cycPrev_eq_sub_one]
  apply Fin.ext
  rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero i), Fin.val_succ, Fin.val_castSucc]
  omega

@[simp]
theorem cycNext_castSucc {n : ℕ} (i : Fin n) : cycNext i.castSucc = i.succ := by
  rw [← cycPrev_succ i, cycNext_cycPrev]

theorem cycNext_rev {n : ℕ} (i : Fin (n + 1)) : cycNext i.rev = (cycPrev i).rev := by
  have h := finRotate_symm_rev (n := n + 1) i.rev
  rw [Fin.rev_rev] at h
  exact Fin.rev_inj.mp (by simpa [cycNext_def, cycPrev_def, Fin.rev_rev] using h.symm)

theorem cycPrev_rev {n : ℕ} (i : Fin (n + 1)) : cycPrev i.rev = (cycNext i).rev :=
  finRotate_symm_rev i

theorem finRotate_last_succAbove {n : ℕ} (j : Fin (n + 1)) :
    finRotate (n + 2) ((Fin.last (n + 1)).succAbove j) = (0 : Fin (n + 2)).succAbove j := by
  rw [Fin.succAbove_last, Fin.succAbove_zero]
  exact cycNext_castSucc j

theorem finRotate_castSucc_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 1)) :
    finRotate (n + 2) (k.castSucc.succAbove j) = k.succ.succAbove (finRotate (n + 1) j) := by
  rcases Fin.eq_or_lt_of_le j.le_last with rfl | hj
  · rw [finRotate_last, Fin.succ_succAbove_zero]
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last k).ne, finRotate_last]
  · obtain ⟨l, hl⟩ := Fin.eq_castSucc_of_ne_last hj.ne
    subst hl
    change cycNext (k.castSucc.succAbove l.castSucc) = k.succ.succAbove (cycNext l.castSucc)
    rw [Fin.castSucc_succAbove_castSucc, cycNext_castSucc, cycNext_castSucc,
      Fin.succ_succAbove_succ]

theorem finRotate_symm_zero_succAbove {n : ℕ} (j : Fin (n + 1)) :
    (finRotate (n + 2)).symm ((0 : Fin (n + 2)).succAbove j) =
      (Fin.last (n + 1)).succAbove j := by
  rw [Fin.succAbove_zero, Fin.succAbove_last]
  exact cycPrev_succ j

theorem finRotate_symm_succ_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 1)) :
    (finRotate (n + 2)).symm (k.succ.succAbove j) =
      k.castSucc.succAbove ((finRotate (n + 1)).symm j) := by
  apply (finRotate (n + 2)).symm_apply_eq.mpr
  rw [finRotate_castSucc_succAbove, Equiv.apply_symm_apply]

@[simp]
theorem cycNext_castSucc_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 1)) :
    cycNext (k.castSucc.succAbove j) = k.succ.succAbove (cycNext j) :=
  finRotate_castSucc_succAbove k j

@[simp]
theorem cycPrev_succ_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin (n + 1)) :
    cycPrev (k.succ.succAbove j) = k.castSucc.succAbove (cycPrev j) :=
  finRotate_symm_succ_succAbove k j

@[simp]
theorem colDelete_colShift_zero {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ) :
    colDelete (colShift M) 0 = colDelete M (Fin.last (n + 1)) := by
  ext r j
  simp only [colDelete_apply, colShift_apply]
  rw [finRotate_symm_zero_succAbove]

@[simp]
theorem colDelete_colShift_succ {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    (k : Fin (n + 1)) :
    colDelete (colShift M) k.succ = colShift (colDelete M k.castSucc) := by
  ext r j
  simp only [colDelete_apply, colShift_apply]
  rw [finRotate_symm_succ_succAbove]

@[simp]
theorem colDelete_colShiftLeft_last {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ) :
    colDelete (colShiftLeft M) (Fin.last (n + 1)) = colDelete M 0 := by
  ext r j
  simp only [colDelete_apply, colShiftLeft_apply]
  rw [finRotate_last_succAbove]

@[simp]
theorem colDelete_colShiftLeft_castSucc {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    (k : Fin (n + 1)) :
    colDelete (colShiftLeft M) k.castSucc = colShiftLeft (colDelete M k.succ) := by
  ext r j
  simp only [colDelete_apply, colShiftLeft_apply]
  rw [finRotate_castSucc_succAbove]

private theorem colJoin_apply_lt {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    {i j : Fin (n + 1)} (h : j.val < i.val) (r : Fin m) :
    colJoin M i r j = M r ⟨j.val, by omega⟩ := by
  simp only [colJoin_apply]; split_ifs; rfl

private theorem colJoin_apply_eq {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    {i j : Fin (n + 1)} (h : j = i) (r : Fin m) :
    colJoin M i r j = M r ⟨i.val, by omega⟩ + M r ⟨i.val + 1, by omega⟩ := by
  subst h; simp only [colJoin_apply]; split_ifs <;> first | omega | rfl

private theorem colJoin_apply_gt {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    {i j : Fin (n + 1)} (h : i.val < j.val) (r : Fin m) :
    colJoin M i r j = M r ⟨j.val + 1, by omega⟩ := by
  simp only [colJoin_apply]; split_ifs <;> first | omega | rfl

private theorem colDouble_apply_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin n} {j : Fin (n + 1)} (h : j.val ≤ i.val) (r : Fin m) :
    colDouble M i r j = M r ⟨j.val, lt_of_le_of_lt h i.isLt⟩ := by
  simp only [colDouble_apply]; split_ifs; rfl

private theorem colDouble_apply_gt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin n} {j : Fin (n + 1)} (h : i.val < j.val) (r : Fin m) :
    colDouble M i r j = M r ⟨j.val - 1, by omega⟩ := by
  simp only [colDouble_apply]; split_ifs <;> first | omega | rfl

private theorem colRescale_apply_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (a : ℝ) (r : Fin m) :
    colRescale M i a r i = a * M r i := by
  simp [colRescale_apply]

private theorem colRescale_apply_ne {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {i j : Fin n} (a : ℝ) (h : j ≠ i) (r : Fin m) :
    colRescale M i a r j = M r j := by
  simp [colRescale_apply, h]

private theorem isPosRescaleShiftFrom_colDelete_colShift {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (j : Fin (n + 2)) :
    IsPosRescaleShiftFrom (colDelete (colShift M) j) (colDelete M (cycPrev j)) := by
  induction j using Fin.cases with
  | zero => rw [cycPrev_zero, colDelete_colShift_zero]; exact IsPosRescaleShiftFrom.refl _
  | succ k =>
    rw [cycPrev_succ, colDelete_colShift_succ]
    exact (PosRescaleShiftStep.shift _).toIsPosRescaleShiftFrom

private theorem isPosRescaleShiftFrom_colDelete_colShift_iterate {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 2)) (k : ℕ) :
    IsPosRescaleShiftFrom (colDelete (colShift^[k] M) (i + Fin.ofNat (n + 2) k))
      (colDelete M i) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, finOfNat_zero, add_zero]
    exact IsPosRescaleShiftFrom.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply', finOfNat_succ, ← add_assoc]
    have hprev : cycPrev (i + Fin.ofNat (n + 2) k + 1) = i + Fin.ofNat (n + 2) k := by
      rw [cycPrev_eq_sub_one, add_sub_cancel_right]
    have hstep :
        IsPosRescaleShiftFrom
          (colDelete (colShift (colShift^[k] M)) (i + Fin.ofNat (n + 2) k + 1))
          (colDelete (colShift^[k] M) (i + Fin.ofNat (n + 2) k)) := by
      have h0 := isPosRescaleShiftFrom_colDelete_colShift (colShift^[k] M)
        (i + Fin.ofNat (n + 2) k + 1)
      rwa [hprev] at h0
    exact hstep.trans ih

private theorem colShift_updateCol {m n : ℕ} [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (g : Fin m → ℝ) :
    colShift (M.updateCol i g) = (colShift M).updateCol (i + 1) g := by
  ext r j
  simp only [colShift_apply, updateCol_apply, finRotate_symm_apply]
  have hiff : j - 1 = i ↔ j = i + 1 :=
    ⟨fun h ↦ by rw [← h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
  simp only [hiff]

private theorem colShift_iterate_updateCol {m n : ℕ} [NeZero n] (k : ℕ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (g : Fin m → ℝ) :
    colShift^[k] (M.updateCol i g) = (colShift^[k] M).updateCol (i + Fin.ofNat n k) g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, colShift_updateCol, finOfNat_succ, add_assoc]
    simp only [Function.iterate_succ_apply']

private theorem isConstructibleFrom_colDelete_zero_last {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (hz : ∀ r, M r (Fin.last (n + 1)) = 0) :
    IsConstructibleFrom M (colDelete M (Fin.last (n + 1))) := by
  let D := colDelete M (Fin.last (n + 1))
  let D₁ := colDouble D (Fin.last n)
  let D₂ := colRescale D₁ (Fin.last (n + 1)) 0
  have heq : D₂ = M := by
    ext r j
    by_cases hj : j = Fin.last (n + 1)
    · subst hj; simp [D₂, hz r]
    · have hjlt : j.val < n + 1 := Fin.val_lt_last hj
      have hjle : j.val ≤ (Fin.last n).val := by simp [Fin.val_last]; omega
      simp only [D₂, D₁, D, colRescale_apply, hj, ↓reduceIte, colDouble_apply, hjle,
        colDelete_apply, Fin.succAbove_last]
      rfl
  have hchain : IsConstructibleFrom D₂ D :=
    (ColOpStep.rescale D₁ (Fin.last (n + 1)) le_rfl).toIsConstructibleFrom.trans
      (ColOpStep.double D (Fin.last n)).toIsConstructibleFrom
  rwa [heq] at hchain

/-- Reconstruct a matrix after deleting an all-zero column. -/
theorem isConstructibleFrom_colDelete_zero {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ)
    (i : Fin (n + 2)) (hz : ∀ r, M r i = 0) : IsConstructibleFrom M (colDelete M i) := by
  let k : ℕ := (Fin.last (n + 1) - i).val
  have hk : Fin.ofNat (n + 2) k = Fin.last (n + 1) - i :=
    Fin.ext (Nat.mod_eq_of_lt (Fin.last (n + 1) - i).isLt)
  have hik : i + Fin.ofNat (n + 2) k = Fin.last (n + 1) := by
    rw [hk, add_sub_cancel]
  let M' := colShift^[k] M
  have hz' : ∀ r, M' r (Fin.last (n + 1)) = 0 := by
    intro r
    dsimp [M']
    rw [colShift_iterate_apply, finRotate_symm_iterate_eq, ← hik, add_sub_cancel_right]
    exact hz r
  have hbase := isConstructibleFrom_colDelete_zero_last M' hz'
  have hs1 : IsPosRescaleShiftFrom M' M := isPosRescaleShiftFrom_colShift_iterate k M
  have hs2 : IsPosRescaleShiftFrom (colDelete M' (Fin.last (n + 1))) (colDelete M i) := by
    dsimp only [M']
    rw [← hik]
    exact isPosRescaleShiftFrom_colDelete_colShift_iterate M i k
  exact hs1.symm.toIsConstructibleFrom.trans (hbase.trans hs2.toIsConstructibleFrom)

private theorem isConstructibleFrom_zero_prefix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k ≤ n, IsConstructibleFrom
      (Matrix.of fun r (j : Fin n) ↦ if j.val < k then 0 else M r j) M := by
  intro k hk
  induction k with
  | zero =>
    have h0 : (Matrix.of fun r (j : Fin n) ↦ if j.val < 0 then 0 else M r j) = M := by
      ext r j; simp
    rw [h0]
    exact IsConstructibleFrom.refl M
  | succ k ih =>
    have heq :
        colRescale (Matrix.of fun r (j : Fin n) ↦ if j.val < k then 0 else M r j)
          ⟨k, hk⟩ 0 =
        Matrix.of fun r (j : Fin n) ↦ if j.val < k + 1 then 0 else M r j := by
      ext r j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; simp
      · have hne : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
        rw [colRescale_apply_ne _ 0 hjk]
        simp only [Matrix.of_apply]
        have hiff : j.val < k ↔ j.val < k + 1 := by omega
        simp only [hiff]
    rw [← heq]
    exact (ColOpStep.rescale _ ⟨k, hk⟩ le_rfl).toIsConstructibleFrom.trans
      (ih (Nat.le_of_succ_le hk))

private theorem isConstructibleFrom_zero_add {m a : ℕ} (d : ℕ) :
    IsConstructibleFrom (0 : Matrix (Fin m) (Fin (a + d + 1)) ℝ)
      (0 : Matrix (Fin m) (Fin (a + 1)) ℝ) := by
  induction d with
  | zero => exact IsConstructibleFrom.refl _
  | succ d ih =>
    have hd :
        colDouble (0 : Matrix (Fin m) (Fin (a + d + 1)) ℝ) 0 =
          (0 : Matrix (Fin m) (Fin (a + (d + 1) + 1)) ℝ) := by
      ext r j; simp only [colDouble_apply, Matrix.zero_apply]; split_ifs <;> rfl
    rw [← hd]
    exact (ColOpStep.double _ 0).toIsConstructibleFrom.trans ih

private theorem isConstructibleFrom_zero_sub {m b : ℕ} (d : ℕ) :
    IsConstructibleFrom (0 : Matrix (Fin m) (Fin (b + 1)) ℝ)
      (0 : Matrix (Fin m) (Fin (b + d + 1)) ℝ) := by
  induction d with
  | zero => exact IsConstructibleFrom.refl _
  | succ d ih =>
    have hj :
        colJoin (0 : Matrix (Fin m) (Fin (b + d + 2)) ℝ) 0 =
          (0 : Matrix (Fin m) (Fin (b + d + 1)) ℝ) := by
      ext r j; simp only [colJoin_apply, Matrix.zero_apply]; split_ifs <;> simp
    exact ih.trans (hj ▸ (ColOpStep.join _ 0).toIsConstructibleFrom)

/-- The `m × n` all-zero matrix can be constructed from `1 : Matrix (Fin m) (Fin m) ℝ` whenever
`0 < m` and `0 < n`. -/
theorem isConstructibleFrom_zero_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsConstructibleFrom (0 : Matrix (Fin m) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hzm : IsConstructibleFrom (0 : Matrix (Fin m) (Fin m) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hz := isConstructibleFrom_zero_prefix (1 : Matrix (Fin m) (Fin m) ℝ) m le_rfl
    have heq :
        (Matrix.of fun r (j : Fin m) ↦
          if j.val < m then 0 else (1 : Matrix (Fin m) (Fin m) ℝ) r j) = 0 := by
      ext r j; simp
    rwa [heq] at hz
  rcases le_or_gt m n with hmn | hnm
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
    have hadd := isConstructibleFrom_zero_add (m := m' + 1) (a := m') d
    have heq : m' + d + 1 = n := by omega
    rw [heq] at hadd
    exact hadd.trans hzm
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnm.le
    have hsub := isConstructibleFrom_zero_sub (m := m) (b := n') d
    have heq : n' + d + 1 = m := by omega
    rw [heq] at hsub
    exact hsub.trans hzm

private theorem isConstructibleFrom_colDelete_of_cone_one {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 3)) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcone : ∀ r, M r ⟨1, by omega⟩ =
      a * M r (cycPrev ⟨1, by omega⟩) + b * M r (cycNext ⟨1, by omega⟩)) :
    IsConstructibleFrom M (colDelete M ⟨1, by omega⟩) := by
  let D := colDelete M ⟨1, by omega⟩
  let D₁ := colDouble D ⟨1, by omega⟩
  let D₂ := colDouble D₁ 0
  let D₃ := colRescale D₂ ⟨1, by omega⟩ a
  let D₄ := colRescale D₃ ⟨2, by omega⟩ b
  let D₅ := colJoin D₄ ⟨1, by omega⟩
  have hprev : cycPrev (⟨1, by omega⟩ : Fin (n + 3)) = 0 := by
    rw [cycPrev_eq_sub_one]; exact Fin.ext (by simp)
  have hnext : cycNext (⟨1, by omega⟩ : Fin (n + 3)) = ⟨2, by omega⟩ := by
    rw [cycNext_eq_add_one, Fin.ext_iff, Fin.val_add]
    have h1 : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl
    rw [h1]; dsimp only
    have hmod : (1 + 1) % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    exact hmod
  have heq : D₅ = M := by
    ext r j
    by_cases hj0 : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj0
      dsimp only [D₅]
      rw [colJoin_apply, ite_eq_left (by simp)]
      dsimp only [D₄]
      rw [colRescale_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this)]
      dsimp only [D₃]
      rw [colRescale_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this)]
      dsimp only [D₂]
      rw [colDouble_apply, dite_eq_left (by simp)]
      dsimp only [D₁]
      rw [colDouble_apply, dite_eq_left (by simp)]
      dsimp only [D]
      rw [colDelete_apply]
      exact congrArg (M r) (Fin.succAbove_of_castSucc_lt _ _ (by simp))
    · by_cases hj1 : j.val = 1
      · have hjeq1 : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hjeq1]
        dsimp only [D₅]
        rw [colJoin_apply, ite_eq_right (by simp), ite_eq_left rfl]
        dsimp only [D₄]
        rw [colRescale_apply,
          ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this),
          colRescale_apply, ite_eq_left (Fin.ext (by simp))]
        dsimp only [D₃]
        rw [colRescale_apply, ite_eq_left (Fin.ext (by simp)),
          colRescale_apply,
          ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this)]
        dsimp only [D₂]
        rw [colDouble_apply, dite_eq_right (by simp),
          colDouble_apply, dite_eq_right (by simp)]
        dsimp only [D₁]
        rw [colDouble_apply, dite_eq_left (by simp),
          colDouble_apply, dite_eq_left (by simp)]
        dsimp only [D]
        rw [colDelete_apply, colDelete_apply,
          Fin.succAbove_of_castSucc_lt _ _ (by simp),
          Fin.succAbove_of_le_castSucc _ _ (by simp)]
        have h2eq : (⟨1, by omega⟩ : Fin (n + 2)).succ = ⟨2, by omega⟩ := Fin.ext (by simp)
        rw [h2eq, hcone r, hprev, hnext]
        rfl
      · have hjgt1 : 1 < j.val := by omega
        dsimp only [D₅]
        rw [colJoin_apply, ite_eq_right (by change ¬ j.val < 1; omega),
          ite_eq_right (by change j.val ≠ 1; omega)]
        dsimp only [D₄]
        rw [colRescale_apply,
          ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        dsimp only [D₃]
        rw [colRescale_apply,
          ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; simp [this] at hj0)]
        dsimp only [D₂]
        rw [colDouble_apply, dite_eq_right (by intro h; simp at h)]
        dsimp only [D₁]
        rw [colDouble_apply, dite_eq_right (by intro h; simp at h; omega)]
        dsimp only [D]
        rw [colDelete_apply]
        congr 1
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
        exact Fin.ext (by simp; omega)
  have hchain : IsConstructibleFrom D₅ D :=
    (ColOpStep.join D₄ ⟨1, by omega⟩).toIsConstructibleFrom.trans
      ((ColOpStep.rescale D₃ ⟨2, by omega⟩ hb).toIsConstructibleFrom.trans
      ((ColOpStep.rescale D₂ ⟨1, by omega⟩ ha).toIsConstructibleFrom.trans
      ((ColOpStep.double D₁ 0).toIsConstructibleFrom.trans
        (ColOpStep.double D ⟨1, by omega⟩).toIsConstructibleFrom)))
  rwa [heq] at hchain

/-- Reconstruct a matrix after deleting a column lying in the nonnegative cone of its two
cyclic neighbors. -/
theorem isConstructibleFrom_colDelete_of_cone {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 3)) ℝ)
    (i : Fin (n + 3)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcone : ∀ r, M r i = a * M r (cycPrev i) + b * M r (cycNext i)) :
    IsConstructibleFrom M (colDelete M i) := by
  let i₀ : Fin (n + 3) := ⟨1, by omega⟩
  let k : ℕ := (i₀ - i).val
  have hk : Fin.ofNat (n + 3) k = i₀ - i :=
    Fin.ext (Nat.mod_eq_of_lt (i₀ - i).isLt)
  have hik : i + Fin.ofNat (n + 3) k = i₀ := by
    rw [hk, add_sub_cancel]
  let M' := colShift^[k] M
  have hcone' : ∀ r, M' r i₀ = a * M' r (cycPrev i₀) + b * M' r (cycNext i₀) := by
    intro r
    dsimp [M']
    simp only [colShift_iterate_apply, finRotate_symm_iterate_eq, cycPrev_eq_sub_one,
      cycNext_eq_add_one]
    have h0 : i₀ - Fin.ofNat (n + 3) k = i := by rw [← hik, add_sub_cancel_right]
    have hm1 : i₀ - 1 - Fin.ofNat (n + 3) k = cycPrev i := by
      rw [cycPrev_eq_sub_one, ← h0]; abel
    have hp1 : i₀ + 1 - Fin.ofNat (n + 3) k = cycNext i := by
      rw [cycNext_eq_add_one, ← h0]; abel
    rw [h0, hm1, hp1]
    exact hcone r
  have hbase := isConstructibleFrom_colDelete_of_cone_one M' ha hb hcone'
  have hs1 : IsPosRescaleShiftFrom M' M := isPosRescaleShiftFrom_colShift_iterate k M
  have hs2 : IsPosRescaleShiftFrom (colDelete M' i₀) (colDelete M i) := by
    dsimp only [M']
    rw [← hik]
    exact isPosRescaleShiftFrom_colDelete_colShift_iterate M i k
  exact hs1.symm.toIsConstructibleFrom.trans (hbase.trans hs2.toIsConstructibleFrom)

private theorem isConstructibleFrom_updateCol_sub_cycNext_zero {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConstructibleFrom M (M.updateCol 0 fun r ↦ M r 0 - ε * M r (cycNext 0)) := by
  let M' := M.updateCol 0 fun r ↦ M r 0 - ε * M r (cycNext 0)
  let A₁ := colDouble M' 1
  let A₂ := colRescale A₁ 1 ε
  let A₃ := colJoin A₂ 0
  have heq : A₃ = M := by
    ext r j
    by_cases hj : j = 0
    · subst hj
      dsimp only [A₃]
      rw [colJoin_apply, ite_eq_right (by simp), ite_eq_left rfl]
      dsimp only [A₂]
      rw [colRescale_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this),
        colRescale_apply, ite_eq_left (Fin.ext (by simp))]
      dsimp only [A₁]
      rw [colDouble_apply, dite_eq_left (by simp),
        colDouble_apply, dite_eq_left (by simp)]
      dsimp only [M']
      rw [updateCol_apply, ite_eq_left (Fin.ext (by simp)),
        updateCol_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this)]
      have h1 :
          (⟨(1 : Fin (n + 2 + 1)).val, by simp only [Fin.val_one]; omega⟩ : Fin (n + 2)) = 1 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt])
      rw [cycNext_zero, h1]
      ring
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      dsimp only [A₃]
      rw [colJoin_apply, ite_eq_right (by change ¬ j.val < 0; omega),
        ite_eq_right (by change j.val ≠ 0; omega)]
      dsimp only [A₂]
      rw [colRescale_apply,
        ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      dsimp only [A₁]
      rw [colDouble_apply, dite_eq_right (by simp; omega)]
      dsimp only [M']
      rw [updateCol_apply, ite_eq_right (by
        intro h; apply hj; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]
      congr 1
  have hchain : IsConstructibleFrom A₃ M' :=
    (ColOpStep.join A₂ 0).toIsConstructibleFrom.trans
      ((ColOpStep.rescale A₁ 1 hε).toIsConstructibleFrom.trans
        (ColOpStep.double M' 1).toIsConstructibleFrom)
  rwa [heq] at hchain

/-- Reconstruct a matrix after subtracting a nonnegative multiple of its cyclic successor column
from column `i`. -/
theorem isConstructibleFrom_updateCol_sub_cycNext {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConstructibleFrom M (M.updateCol i fun r ↦ M r i - ε * M r (cycNext i)) := by
  let k : ℕ := (-i).val
  have hk : Fin.ofNat (n + 2) k = -i :=
    Fin.ext (Nat.mod_eq_of_lt (-i).isLt)
  have hik : i + Fin.ofNat (n + 2) k = 0 := by
    rw [hk, add_neg_cancel]
  let M' := colShift^[k] M
  let N := M.updateCol i fun r ↦ M r i - ε * M r (cycNext i)
  have hshiftN :
      colShift^[k] N = M'.updateCol 0 fun r ↦ M' r 0 - ε * M' r (cycNext 0) := by
    dsimp [N, M']
    rw [colShift_iterate_updateCol, hik]
    congr 1
    ext r
    simp only [colShift_iterate_apply, finRotate_symm_iterate_eq, cycNext_eq_add_one]
    have h0 : (0 : Fin (n + 2)) - Fin.ofNat (n + 2) k = i := by
      rw [← hik, add_sub_cancel_right]
    have h1 : (0 : Fin (n + 2)) + 1 - Fin.ofNat (n + 2) k = i + 1 := by rw [← h0]; abel
    rw [h0, h1]
  have hbase : IsConstructibleFrom M' (colShift^[k] N) := by
    rw [hshiftN]; exact isConstructibleFrom_updateCol_sub_cycNext_zero M' hε
  have hs1 : IsPosRescaleShiftFrom M' M := isPosRescaleShiftFrom_colShift_iterate k M
  have hs2 : IsPosRescaleShiftFrom (colShift^[k] N) N := isPosRescaleShiftFrom_colShift_iterate k N
  exact hs1.symm.toIsConstructibleFrom.trans (hbase.trans hs2.toIsConstructibleFrom)

/-- Reconstruct a matrix after subtracting a nonnegative multiple of its cyclic predecessor
column from column `i`. -/
theorem isConstructibleFrom_updateCol_sub_cycPrev {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConstructibleFrom M (M.updateCol i fun r ↦ M r i - ε * M r (cycPrev i)) := by
  let Mr := M.submatrix id Fin.revPerm
  have hsub := (isConstructibleFrom_updateCol_sub_cycNext Mr i.rev hε).submatrix_revPerm
  have hMr : Mr.submatrix id Fin.revPerm = M := by ext r j; simp [Mr]
  have hupd :
      (Mr.updateCol i.rev fun r ↦ Mr r i.rev - ε * Mr r (cycNext i.rev)).submatrix id
          Fin.revPerm =
        M.updateCol i fun r ↦ M r i - ε * M r (cycPrev i) := by
    ext r j
    simp only [Mr, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, updateCol_apply,
      Fin.rev_eq_iff, Fin.rev_rev, cycNext_rev]
  rwa [hMr, hupd] at hsub

end CyclicNeighborsAndDeletions

end Papers.arxiv_2503_19275
