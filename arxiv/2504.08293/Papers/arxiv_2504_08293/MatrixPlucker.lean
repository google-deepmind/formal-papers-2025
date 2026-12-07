module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Mathlib.Tactic.FinCases

/-!
# Matrix Relative Plücker Relations and Block-Determinant Laplace Expansion

This module formalizes the minor determinant framework and matrix relative Plücker relations from
Section 1 of Aokage, Shinkawa, and Yamada ("Skew Plücker Relations", `arXiv:2504.08293v2`), over
an arbitrary commutative ring `R`, under standard Lean axioms.

While the geometric projective-embedding discussion in the paper considers a full-rank
`(n + m) × M` matrix over a field of characteristic `0`, the underlying determinantal identities
hold universally for any `(n + m) × β` matrix over any commutative ring `R` and any positive
integer `n ≥ 1` (so that sequences of length `n - 1` and `n + m + 1` pair into `n`-minors and
`(n + m)`-minors).

## Main declarations

* `matrixMinor`, `matrixMinor_def`, `matrixMinor_apply`, `topMinor`, `topMinor_def`,
  `topMinor_apply`: general minor determinant `\xi^{k_0 \dots k_{p-1}}_{\ell_0 \dots \ell_{p-1}}`
  and top-row minor `\xi_{\ell_0 \dots \ell_{p-1}}`, together with transpose, ring-homomorphism,
  permutation, transposition, and repeated-index vanishing lemmas.
* `snocRow`, `removeRow`, `blockMatrix`, `blockDet`: the `(2n + m) × (2n + m)` block matrix
  `[[A, 0], [B, C]]` and its row-bordered and row-deleted minor building blocks.
* `blockDet_eq_sum`: general Laplace expansion of `blockDet` along the first `n` columns,
  yielding `∑ i, (-1) ^ (i : ℕ) * (snocRow A (B i)).det * (removeRow C i).det`.
* `blockDet_add_mul`, `blockDet_mul_diag`, `blockDet_eq_zero_of_botLeft_eq_zero`,
  `blockDet_eq_zero_of_forall_leftCol_exists_rightCol`, `blockDet_eq_zero_of_eq_leftCols`:
  right-block column-elimination invariance and zero-block vanishing criteria.
* `relativePlucker_matrix`: the general `m`-relative Plücker relation for any matrix
  `Z : Matrix (Fin (n + m)) β R` over a commutative ring `R`.
* `relativePlucker_grassmann24`, `relativePlucker_m1_n2`, `witnessMatrix24`, `witnessMatrix34`:
  the classical `Gr(2, 4)` (`m = 0, n = 2`) and Miura (`m = 1, n = 2`) examples from Section 1,
  together with explicit non-vacuity witnesses having nonvanishing minors over `ℤ`.

## Source correspondence

* Section 1 ("Introduction") of `sigma25-080.tex` (`arXiv:2504.08293v2`):
  - Minor determinants `\xi^{k_0\dots k_{p-1}}_{\ell_0\dots\ell_{p-1}}` and
    `\xi_{\ell_0\dots\ell_{p-1}}` -> `matrixMinor`, `topMinor`.
  - Relative Plücker relation for matrices -> `relativePlucker_matrix`.
  - `(2n + m) × (2n + m)` block-determinant Laplace expansion -> `blockMatrix`, `blockDet`,
    `blockDet_eq_sum`, `blockDet_add_mul`, `blockDet_eq_zero_of_eq_leftCols`.
  - Concrete examples (`m = 0, n = 2` and `m = 1, n = 2`) -> `relativePlucker_grassmann24`,
    `relativePlucker_m1_n2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open Finset
open scoped Matrix

/-! ### 1. Matrix minors and alternating properties -/

section Minors

/-- The `p × p` minor determinant `\xi^{k_0 \dots k_{p-1}}_{\ell_0 \dots \ell_{p-1}}` of
`Z : Matrix α β R` formed from rows `k` and columns `l`. -/
def matrixMinor {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) : R :=
  (Z.submatrix k l).det

/-- Definitional formula for `matrixMinor`. -/
theorem matrixMinor_def {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) :
    matrixMinor Z k l = (Z.submatrix k l).det :=
  rfl

/-- Evaluation formula for `matrixMinor`. -/
@[simp, grind =]
theorem matrixMinor_apply {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) :
    matrixMinor Z k l = (Z.submatrix k l).det :=
  rfl

/-- The empty `0 × 0` minor determinant equals `1`. -/
theorem matrixMinor_zero {α β R : Type*} [CommRing R]
    (Z : Matrix α β R) (k : Fin 0 → α) (l : Fin 0 → β) :
    matrixMinor Z k l = 1 :=
  Matrix.det_isEmpty

/-- Transposing `Z` swaps the row and column index tuples of `matrixMinor`. -/
theorem matrixMinor_transpose {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) :
    matrixMinor Zᵀ l k = matrixMinor Z k l := by
  rw [matrixMinor_apply, matrixMinor_apply, ← Matrix.det_transpose, Matrix.transpose_submatrix,
    Matrix.transpose_transpose]

/-- Ring-homomorphism naturality of `matrixMinor`. -/
theorem map_matrixMinor {α β R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) :
    f (matrixMinor Z k l) = matrixMinor (Z.map f) k l := by
  rw [matrixMinor_apply, matrixMinor_apply, f.map_det_submatrix]

/-- Permuting the row tuple `k` scales `matrixMinor` by `Equiv.Perm.sign σ`. -/
theorem matrixMinor_comp_perm_left {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) (σ : Equiv.Perm (Fin p)) :
    matrixMinor Z (k ∘ σ) l = Equiv.Perm.sign σ * matrixMinor Z k l := by
  rw [matrixMinor_apply, matrixMinor_apply]
  change ((Z.submatrix k l).submatrix σ id).det = _
  exact Matrix.det_permute σ (Z.submatrix k l)

/-- Permuting the column tuple `l` scales `matrixMinor` by `Equiv.Perm.sign σ`. -/
theorem matrixMinor_comp_perm_right {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) (σ : Equiv.Perm (Fin p)) :
    matrixMinor Z k (l ∘ σ) = Equiv.Perm.sign σ * matrixMinor Z k l := by
  rw [matrixMinor_apply, matrixMinor_apply]
  change ((Z.submatrix k l).submatrix id σ).det = _
  exact Matrix.det_permute' σ (Z.submatrix k l)

/-- Swapping two distinct row indices negates `matrixMinor`. -/
theorem matrixMinor_swap_left {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) {i j : Fin p} (hij : i ≠ j) :
    matrixMinor Z (k ∘ Equiv.swap i j) l = -matrixMinor Z k l := by
  rw [matrixMinor_comp_perm_left, Equiv.Perm.sign_swap hij]; simp

/-- Swapping two distinct column indices negates `matrixMinor`. -/
theorem matrixMinor_swap_right {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) {i j : Fin p} (hij : i ≠ j) :
    matrixMinor Z k (l ∘ Equiv.swap i j) = -matrixMinor Z k l := by
  rw [matrixMinor_comp_perm_right, Equiv.Perm.sign_swap hij]; simp

/-- Repeating a row index makes `matrixMinor` vanish. -/
theorem matrixMinor_eq_zero_of_row_eq {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) {i j : Fin p}
    (hij : i ≠ j) (hk : k i = k j) :
    matrixMinor Z k l = 0 := by
  rw [matrixMinor_apply]
  refine Matrix.det_zero_of_row_eq hij ?_
  ext c; simp [Matrix.submatrix_apply, hk]

/-- Repeating a column index makes `matrixMinor` vanish. -/
theorem matrixMinor_eq_zero_of_col_eq {α β R : Type*} [CommRing R] {p : ℕ}
    (Z : Matrix α β R) (k : Fin p → α) (l : Fin p → β) {i j : Fin p}
    (hij : i ≠ j) (hl : l i = l j) :
    matrixMinor Z k l = 0 := by
  rw [matrixMinor_apply]
  refine Matrix.det_zero_of_column_eq hij ?_
  intro r; simp [Matrix.submatrix_apply, hl]

/-- The top-row `p × p` minor determinant `\xi_{\ell_0 \dots \ell_{p-1}}` of
`Z : Matrix (Fin nRows) β R`, using rows `0, …, p - 1` (`p ≤ nRows`) and columns `l`. -/
def topMinor {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β) : R :=
  matrixMinor Z (Fin.castLE hp) l

/-- Definitional formula for `topMinor` in terms of `matrixMinor`. -/
theorem topMinor_def {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β) :
    topMinor Z hp l = matrixMinor Z (Fin.castLE hp) l :=
  rfl

/-- Evaluation formula for `topMinor`. -/
@[simp, grind =]
theorem topMinor_apply {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β) :
    topMinor Z hp l = (Z.submatrix (Fin.castLE hp) l).det :=
  rfl

/-- The empty top-row minor determinant equals `1`. -/
theorem topMinor_zero {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) (l : Fin 0 → β) :
    topMinor Z (Nat.zero_le nRows) l = 1 :=
  Matrix.det_isEmpty

/-- When `p = nRows`, `topMinor Z le_rfl l` is the determinant of `Z.submatrix id l`. -/
theorem topMinor_le_rfl {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) (l : Fin nRows → β) :
    topMinor Z le_rfl l = (Z.submatrix id l).det := by
  rw [topMinor_apply]; simp

/-- Ring-homomorphism naturality of `topMinor`. -/
theorem map_topMinor {nRows : ℕ} {β R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β) :
    f (topMinor Z hp l) = topMinor (Z.map f) hp l :=
  map_matrixMinor f Z (Fin.castLE hp) l

/-- Permuting the column tuple `l` scales `topMinor` by `Equiv.Perm.sign σ`. -/
theorem topMinor_comp_perm {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β)
    (σ : Equiv.Perm (Fin p)) :
    topMinor Z hp (l ∘ σ) = Equiv.Perm.sign σ * topMinor Z hp l :=
  matrixMinor_comp_perm_right Z (Fin.castLE hp) l σ

/-- Swapping two distinct column indices negates `topMinor`. -/
theorem topMinor_swap {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β)
    {i j : Fin p} (hij : i ≠ j) :
    topMinor Z hp (l ∘ Equiv.swap i j) = -topMinor Z hp l :=
  matrixMinor_swap_right Z (Fin.castLE hp) l hij

/-- Repeating a column index makes `topMinor` vanish. -/
theorem topMinor_eq_zero_of_col_eq {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β)
    {i j : Fin p} (hij : i ≠ j) (hl : l i = l j) :
    topMinor Z hp l = 0 :=
  matrixMinor_eq_zero_of_col_eq Z (Fin.castLE hp) l hij hl

/-- If the column tuple `l` is not injective, `topMinor` vanishes. -/
theorem topMinor_eq_zero_of_not_injective {nRows : ℕ} {β R : Type*} [CommRing R]
    (Z : Matrix (Fin nRows) β R) {p : ℕ} (hp : p ≤ nRows) (l : Fin p → β)
    (hl : ¬ Function.Injective l) :
    topMinor Z hp l = 0 := by
  classical
  rw [Function.Injective] at hl
  push Not at hl
  obtain ⟨i, j, heq, hne⟩ := hl
  exact topMinor_eq_zero_of_col_eq Z hp l hne heq

end Minors

/-! ### 2. Block-matrix Laplace expansion and column elimination -/

section BlockMatrix

/-- Append a row `v : Fin n → R` to `A : Matrix (Fin (n - 1)) (Fin n) R`, yielding an `n × n`
matrix (for `1 ≤ n`, row `n - 1` is `v`). -/
def snocRow {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n - 1)) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if hr : r.val < n - 1 then A ⟨r.val, hr⟩ c else v c

/-- Definitional formula for `snocRow`. -/
theorem snocRow_def {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n - 1)) (Fin n) R) (v : Fin n → R) :
    snocRow A v = Matrix.of fun r c ↦ if hr : r.val < n - 1 then A ⟨r.val, hr⟩ c else v c :=
  rfl

/-- Entrywise evaluation of `snocRow`. -/
@[simp, grind =]
theorem snocRow_apply {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n - 1)) (Fin n) R) (v : Fin n → R) (r c : Fin n) :
    snocRow A v r c = if hr : r.val < n - 1 then A ⟨r.val, hr⟩ c else v c :=
  rfl

/-- Evaluation of `snocRow` on the initial `n - 1` rows. -/
theorem snocRow_apply_lt {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n - 1)) (Fin n) R) (v : Fin n → R)
    {r : Fin n} (hr : r.val < n - 1) (c : Fin n) :
    snocRow A v r c = A ⟨r.val, hr⟩ c := by
  simp [hr]

/-- Evaluation of `snocRow` on the final row. -/
theorem snocRow_apply_last {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n - 1)) (Fin n) R) (v : Fin n → R)
    {r : Fin n} (hr : ¬ r.val < n - 1) (c : Fin n) :
    snocRow A v r c = v c := by
  simp [hr]

/-- For `1 ≤ n`, `(snocRow A v).det` agrees with the `Fin.snoc` bordered determinant
reindexed along `(n - 1) + 1 = n`. -/
theorem det_snocRow_eq_finSnoc {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R) (v : Fin n → R) :
    (snocRow A v).det =
      ((Matrix.of (Fin.snoc (fun r ↦ A r) v)).submatrix id
        (finCongr (by omega : (n - 1) + 1 = n))).det := by
  rw [← Matrix.det_submatrix_equiv_self (finCongr (by omega : (n - 1) + 1 = n))]
  congr 1; ext r c
  simp only [Matrix.submatrix_apply, snocRow_apply, Matrix.of_apply, id_eq, finCongr_apply]
  cases r using Fin.lastCases with
  | cast j => simp [Fin.snoc_castSucc]
  | last => simp [Fin.snoc_last]

/-- Delete row `i : Fin (p + 1)` from `C : Matrix (Fin (p + 1)) (Fin q) R`. -/
def removeRow {R : Type*} {p q : ℕ}
    (C : Matrix (Fin (p + 1)) (Fin q) R) (i : Fin (p + 1)) :
    Matrix (Fin p) (Fin q) R :=
  C.submatrix i.succAbove id

/-- Definitional formula for `removeRow`. -/
theorem removeRow_def {R : Type*} {p q : ℕ}
    (C : Matrix (Fin (p + 1)) (Fin q) R) (i : Fin (p + 1)) :
    removeRow C i = C.submatrix i.succAbove id :=
  rfl

/-- Entrywise evaluation of `removeRow`. -/
@[simp, grind =]
theorem removeRow_apply {R : Type*} {p q : ℕ}
    (C : Matrix (Fin (p + 1)) (Fin q) R) (i : Fin (p + 1)) (r : Fin p) (c : Fin q) :
    removeRow C i r c = C (i.succAbove r) c :=
  rfl

/-- The `(2n + m) × (2n + m)` block matrix `[[A, 0], [B, C]]` for `1 ≤ n`, where
`A : Matrix (Fin (n - 1)) (Fin n) R`, `B : Matrix (Fin (n + m + 1)) (Fin n) R`, and
`C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R`. -/
def blockMatrix {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) :
    Matrix (Fin (2 * n + m)) (Fin (2 * n + m)) R :=
  Matrix.of fun r c ↦
    if hr : r.val < n - 1 then
      if hc : c.val < n then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < n then
        B ⟨r.val - (n - 1), by omega⟩ ⟨c.val, hc⟩
      else
        C ⟨r.val - (n - 1), by omega⟩ ⟨c.val - n, by omega⟩

/-- Definitional formula for `blockMatrix`. -/
theorem blockMatrix_def {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) :
    blockMatrix hn A B C = Matrix.of fun r c ↦
      if hr : r.val < n - 1 then
        if hc : c.val < n then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < n then
          B ⟨r.val - (n - 1), by omega⟩ ⟨c.val, hc⟩
        else
          C ⟨r.val - (n - 1), by omega⟩ ⟨c.val - n, by omega⟩ :=
  rfl

/-- Entrywise evaluation of `blockMatrix`. -/
@[simp, grind =]
theorem blockMatrix_apply {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) (r c : Fin (2 * n + m)) :
    blockMatrix hn A B C r c =
      if hr : r.val < n - 1 then
        if hc : c.val < n then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < n then
          B ⟨r.val - (n - 1), by omega⟩ ⟨c.val, hc⟩
        else
          C ⟨r.val - (n - 1), by omega⟩ ⟨c.val - n, by omega⟩ :=
  rfl

/-- Top-left block entry of `blockMatrix`. -/
theorem blockMatrix_apply_topLeft {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    {r c : Fin (2 * n + m)} (hr : r.val < n - 1) (hc : c.val < n) :
    blockMatrix hn A B C r c = A ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
  simp [hr, hc]

/-- Top-right block entry of `blockMatrix` vanishes. -/
theorem blockMatrix_apply_topRight {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    {r c : Fin (2 * n + m)} (hr : r.val < n - 1) (hc : n ≤ c.val) :
    blockMatrix hn A B C r c = 0 := by
  have hnc : ¬ c.val < n := by omega
  simp [hr, hnc]

/-- Bottom-left block entry of `blockMatrix`. -/
theorem blockMatrix_apply_botLeft {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    {r c : Fin (2 * n + m)} (hr : n - 1 ≤ r.val) (hc : c.val < n) :
    blockMatrix hn A B C r c = B ⟨r.val - (n - 1), by omega⟩ ⟨c.val, hc⟩ := by
  have hnr : ¬ r.val < n - 1 := by omega
  simp [hnr, hc]

/-- Bottom-right block entry of `blockMatrix`. -/
theorem blockMatrix_apply_botRight {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    {r c : Fin (2 * n + m)} (hr : n - 1 ≤ r.val) (hc : n ≤ c.val) :
    blockMatrix hn A B C r c = C ⟨r.val - (n - 1), by omega⟩ ⟨c.val - n, by omega⟩ := by
  have hnr : ¬ r.val < n - 1 := by omega
  have hnc : ¬ c.val < n := by omega
  simp [hnr, hnc]

/-- Determinant of the `(2n + m) × (2n + m)` block matrix `blockMatrix hn A B C`. -/
noncomputable def blockDet {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) : R :=
  (blockMatrix hn A B C).det

/-- Definitional formula for `blockDet`. -/
theorem blockDet_def {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) :
    blockDet hn A B C = (blockMatrix hn A B C).det :=
  rfl

private def filterLt {N : ℕ} (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ i.val < k

private theorem mem_filterLt {N : ℕ} (k : ℕ) (i : Fin N) : i ∈ filterLt k ↔ i.val < k := by
  simp [filterLt]

private theorem filterLt_eq_map {N k : ℕ} (hk : k ≤ N) :
    filterLt (N := N) k =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
  ext i
  simp only [filterLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
  exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩

private theorem card_filterLt {N k : ℕ} (hk : k ≤ N) : (filterLt (N := N) k).card = k := by
  rw [filterLt_eq_map hk, Finset.card_map, Finset.card_fin]

private def rowEquiv {n m : ℕ} (hn : 1 ≤ n) :
    Fin (n - 1) ⊕ Fin (n + m + 1) ≃ Fin (2 * n + m) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def colEquiv (n m : ℕ) :
    Fin n ⊕ Fin (n + m) ≃ Fin (2 * n + m) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem rowEquiv_symm_of_lt {n m : ℕ} (hn : 1 ≤ n) {r : Fin (2 * n + m)}
    (hr : r.val < n - 1) :
    (rowEquiv hn).symm r = Sum.inl ⟨r.val, hr⟩ := by
  apply (rowEquiv hn).injective
  simp [rowEquiv]

private theorem rowEquiv_symm_of_ge {n m : ℕ} (hn : 1 ≤ n) {r : Fin (2 * n + m)}
    (hr : ¬ r.val < n - 1) :
    (rowEquiv hn).symm r = Sum.inr ⟨r.val - (n - 1), by omega⟩ := by
  apply (rowEquiv hn).injective
  apply Fin.ext
  simp [rowEquiv]
  omega

private theorem colEquiv_symm_of_lt (n m : ℕ) {c : Fin (2 * n + m)} (hc : c.val < n) :
    (colEquiv n m).symm c = Sum.inl ⟨c.val, hc⟩ := by
  apply (colEquiv n m).injective
  simp [colEquiv]

private theorem colEquiv_symm_of_ge (n m : ℕ) {c : Fin (2 * n + m)} (hc : ¬ c.val < n) :
    (colEquiv n m).symm c = Sum.inr ⟨c.val - n, by omega⟩ := by
  apply (colEquiv n m).injective
  apply Fin.ext
  simp [colEquiv]
  omega

private theorem blockMatrix_eq_fromBlocks {R : Type*} [Zero R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) :
    blockMatrix hn A B C =
      (Matrix.fromBlocks A 0 B C).submatrix (rowEquiv hn).symm (colEquiv n m).symm := by
  ext r c
  rw [blockMatrix_apply, Matrix.submatrix_apply]
  by_cases hr : r.val < n - 1 <;> by_cases hc : c.val < n
  · simp [hr, hc, rowEquiv_symm_of_lt hn hr, colEquiv_symm_of_lt n m hc]
  · simp [hr, hc, rowEquiv_symm_of_lt hn hr, colEquiv_symm_of_ge n m hc]
  · simp [hr, hc, rowEquiv_symm_of_ge hn hr, colEquiv_symm_of_lt n m hc]
  · simp [hr, hc, rowEquiv_symm_of_ge hn hr, colEquiv_symm_of_ge n m hc]

private theorem submatrix_mul_equiv {α β γ β' α' γ' R : Type*}
    [Fintype β] [Fintype β'] [NonUnitalNonAssocSemiring R]
    (M : Matrix α β R) (N : Matrix β γ R)
    (r : α' → α) (e : β' ≃ β) (c : γ' → γ) :
    M.submatrix r e * N.submatrix e c = (M * N).submatrix r c := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun x ↦ M (r i) x * N x (c j))

/-- **Block-matrix Laplace expansion**: expanding `blockMatrix hn A B C` along its first `n`
columns yields an alternating sum over the `n + m + 1` bottom rows, pairing the row-bordered
`n × n` minor `(snocRow A (B i)).det` with the complementary `(n + m) × (n + m)` minor
`(removeRow C i).det`. -/
theorem blockDet_eq_sum {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) :
    blockDet hn A B C =
      ∑ i : Fin (n + m + 1),
        (-1 : R) ^ (i : ℕ) * (snocRow A (B i)).det * (removeRow C i).det := by
  let N := 2 * n + m
  let M := blockMatrix hn A B C
  let H : Finset (Fin N) := filterLt n
  have hH : H.card = n := card_filterLt (by omega : n ≤ N)
  have hinit : ∀ c : Fin N, c ∈ H ↔ c.val < n := mem_filterLt n
  change M.det = _
  rw [Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt M H hH hinit, Matrix.columnMinorSum_def]
  let I₀ : Finset (Fin N) := filterLt (n - 1)
  have hI₀ : I₀.card = n - 1 := card_filterLt (by omega : n - 1 ≤ N)
  let rowIdx : Fin (n + m + 1) → Fin N := fun i ↦ ⟨(n - 1) + i.val, by omega⟩
  have hrowIdx_notMem : ∀ i, rowIdx i ∉ I₀ := fun i hi ↦ by
    rw [mem_filterLt] at hi; simp only [rowIdx] at hi; omega
  have hrowIdx_inj : Function.Injective rowIdx := fun i j h ↦
    Fin.ext (by have := congrArg Fin.val h; simp only [rowIdx] at this; omega)
  have hrowIdx_mono : StrictMono rowIdx := fun i j h ↦ by
    change (n - 1) + i.val < (n - 1) + j.val; omega
  let sOf : Fin (n + m + 1) → Set.powersetCard (Fin N) n := fun i ↦
    ⟨insert (rowIdx i) I₀, by
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem (hrowIdx_notMem i), hI₀]; omega⟩
  let Sset : Finset (Set.powersetCard (Fin N) n) := Finset.univ.filter fun s ↦ I₀ ⊆ s.val
  have hsub :
      ∑ s : Set.powersetCard (Fin N) n,
        Set.powersetCard.sign s •
          ((M.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det *
            (M.submatrix
              (s.valᶜ.orderEmbOfFin (k := N - n)
                (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
              (Hᶜ.orderEmbOfFin (k := N - n)
                (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det) =
      ∑ s ∈ Sset,
        Set.powersetCard.sign s •
          ((M.submatrix (s.val.orderEmbOfFin s.prop) (H.orderEmbOfFin hH)).det *
            (M.submatrix
              (s.valᶜ.orderEmbOfFin (k := N - n)
                (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
              (Hᶜ.orderEmbOfFin (k := N - n)
                (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
    have hnot : ¬ I₀ ⊆ s.val := by
      simpa only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] using hs
    obtain ⟨r, hrI, hrs⟩ := Finset.not_subset.mp hnot
    have hsc : s.valᶜ.card = N - n := by
      rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]
    obtain ⟨k, hk⟩ := (by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hrs :
      r ∈ Set.range (s.valᶜ.orderEmbOfFin hsc))
    have hdet0 :
        (M.submatrix (s.valᶜ.orderEmbOfFin hsc)
          (Hᶜ.orderEmbOfFin (k := N - n)
            (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero k fun c ↦ ?_
      rw [Matrix.submatrix_apply, hk]
      have hrlt : r.val < n - 1 := (mem_filterLt (n - 1) r).mp hrI
      have hcge : n ≤ (Hᶜ.orderEmbOfFin (k := N - n)
          (by rw [Finset.card_compl, Fintype.card_fin, hH]) c).val := by
        have hcmem := Finset.orderEmbOfFin_mem Hᶜ
          (by rw [Finset.card_compl, Fintype.card_fin, hH]) c
        rw [Finset.mem_compl, hinit] at hcmem; omega
      exact blockMatrix_apply_topRight hn A B C hrlt hcge
    simp [hdet0]
  rw [hsub]
  refine (Finset.sum_bij (fun i _ ↦ sOf i) ?_ ?_ ?_ ?_).symm
  · intro i _
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, sOf]
    exact Finset.subset_insert (rowIdx i) I₀
  · intro i _ j _ hij
    have hmem : rowIdx i ∈ (sOf j).val := by
      rw [← hij]; exact Finset.mem_insert_self (rowIdx i) I₀
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hrowIdx_inj h
    · exact absurd h (hrowIdx_notMem i)
  · intro s hs
    have hIsub : I₀ ⊆ s.val := (Finset.mem_filter.mp hs).2
    have hcard : (s.val \ I₀).card = 1 := by
      have hu : (s.val \ I₀) ∪ I₀ = s.val := Finset.sdiff_union_of_subset hIsub
      have hsum := Finset.card_union_of_disjoint
        (disjoint_sdiff_self_left : Disjoint (s.val \ I₀) I₀)
      rw [hu, s.prop, hI₀] at hsum; omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    have hrs : r ∈ s.val \ I₀ := by rw [hr]; exact Finset.mem_singleton_self r
    have hrge : n - 1 ≤ r.val := by
      by_contra hlt
      exact (Finset.mem_sdiff.mp hrs).2 ((mem_filterLt (n - 1) r).mpr (by omega))
    let i : Fin (n + m + 1) := ⟨r.val - (n - 1), by omega⟩
    have hri : rowIdx i = r := Fin.ext (by simp only [rowIdx, i]; omega)
    refine ⟨i, Finset.mem_univ i, Subtype.ext ?_⟩
    change insert (rowIdx i) I₀ = s.val
    rw [hri, ← Finset.singleton_union, ← hr, Finset.sdiff_union_of_subset hIsub]
  · intro i _
    have hsign : Set.powersetCard.sign (sOf i) = (-1 : ℤˣ) ^ (i : ℕ) := by
      rw [Set.powersetCard.sign_eq_neg_one_pow_sum]
      have hsum_s :
          ∑ x ∈ (sOf i).val, (x : ℕ) = (rowIdx i : ℕ) + ∑ a : Fin (n - 1), (a : ℕ) := by
        change ∑ x ∈ insert (rowIdx i) I₀, (x : ℕ) = _
        rw [Finset.sum_insert (hrowIdx_notMem i)]
        change (rowIdx i : ℕ) + ∑ x ∈ filterLt (N := N) (n - 1), (x : ℕ) = _
        rw [filterLt_eq_map (by omega : n - 1 ≤ N), Finset.sum_map]
        simp [Fin.val_castLE]
      have hsum_n : ∑ a : Fin n, (a : ℕ) = (∑ a : Fin (n - 1), (a : ℕ)) + (n - 1) := by
        rw [← Equiv.sum_comp (finCongr (by omega : (n - 1) + 1 = n)) (fun a : Fin n ↦ (a : ℕ)),
          Fin.sum_univ_castSucc]
        simp
      rw [hsum_s, hsum_n]
      have hexp :
          (rowIdx i : ℕ) + ∑ a : Fin (n - 1), (a : ℕ) +
            ((∑ a : Fin (n - 1), (a : ℕ)) + (n - 1)) =
            (i : ℕ) + 2 * (∑ a : Fin (n - 1), (a : ℕ) + (n - 1)) := by
        simp only [rowIdx]; omega
      rw [hexp, pow_add, pow_mul]; norm_num
    have hH_emb : H.orderEmbOfFin hH = Fin.castLE (by omega : n ≤ N) := by
      symm
      refine Finset.orderEmbOfFin_unique hH (fun c ↦ ?_) (fun _ _ hab ↦ hab)
      dsimp only [H]
      rw [mem_filterLt]
      exact c.isLt
    let fs : Fin n → Fin N := fun r ↦ if hr : r.val < n - 1 then ⟨r.val, by omega⟩ else rowIdx i
    have hfs_mono : StrictMono fs := fun a b hab ↦ by
      by_cases hb : b.val < n - 1
      · have ha : a.val < n - 1 := by omega
        change (fs a).val < (fs b).val
        simp only [fs, ha, ↓reduceDIte, hb]; exact hab
      · have ha : a.val < n - 1 := by omega
        change (fs a).val < (fs b).val
        simp only [fs, ha, ↓reduceDIte, hb, rowIdx]; omega
    have hfs_mem : ∀ r : Fin n, fs r ∈ (sOf i).val := fun r ↦ by
      change fs r ∈ insert (rowIdx i) I₀
      by_cases hr : r.val < n - 1
      · simp only [fs, hr, ↓reduceDIte]
        exact Finset.mem_insert_of_mem ((mem_filterLt (n - 1) _).mpr hr)
      · simp [fs, hr]
    have hs_emb : ((sOf i).val.orderEmbOfFin (sOf i).prop : Fin n → Fin N) = fs :=
      (Finset.orderEmbOfFin_unique (sOf i).prop hfs_mem hfs_mono).symm
    have hdet1 :
        (M.submatrix ((sOf i).val.orderEmbOfFin (sOf i).prop) (H.orderEmbOfFin hH)).det =
          (snocRow A (B i)).det := by
      congr 1; ext r c
      rw [Matrix.submatrix_apply, hs_emb, hH_emb, snocRow_apply]
      dsimp only [M]
      by_cases hr : r.val < n - 1
      · simp only [fs, hr, ↓reduceDIte]
        exact blockMatrix_apply_topLeft hn A B C hr c.isLt
      · simp only [fs, hr, ↓reduceDIte]
        have hge : n - 1 ≤ (rowIdx i).val := by simp [rowIdx]
        rw [blockMatrix_apply_botLeft hn A B C hge c.isLt]
        refine congrArg₂ B (Fin.ext (by simp [rowIdx])) (Fin.ext rfl)
    let e : Fin (n + m) ≃ Fin (N - n) := finCongr (by omega)
    let fHc : Fin (N - n) → Fin N := fun c ↦ ⟨n + (e.symm c).val, by omega⟩
    have hfHc_mono : StrictMono fHc := fun a b hab ↦ by
      change n + (e.symm a).val < n + (e.symm b).val
      have : (e.symm a).val < (e.symm b).val := hab
      omega
    have hfHc_mem : ∀ c : Fin (N - n), fHc c ∈ Hᶜ := fun c ↦ by
      rw [Finset.mem_compl, hinit]
      change ¬ n + (e.symm c).val < n; omega
    have hHc_emb :
        (Hᶜ.orderEmbOfFin (k := N - n)
          (by rw [Finset.card_compl, Fintype.card_fin, hH]) : Fin (N - n) → Fin N) = fHc :=
      (Finset.orderEmbOfFin_unique _ hfHc_mem hfHc_mono).symm
    let fsc : Fin (N - n) → Fin N := fun j ↦ rowIdx (i.succAbove (e.symm j))
    have hfsc_mono : StrictMono fsc :=
      hrowIdx_mono.comp ((Fin.strictMono_succAbove i).comp (fun _ _ h ↦ h))
    have hfsc_mem : ∀ j : Fin (N - n), fsc j ∈ (sOf i).valᶜ := fun j ↦ by
      rw [Finset.mem_compl]
      change rowIdx (i.succAbove (e.symm j)) ∉ insert (rowIdx i) I₀
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ Fin.succAbove_ne i (e.symm j) (hrowIdx_inj h), hrowIdx_notMem _⟩
    have hsc_emb :
        ((sOf i).valᶜ.orderEmbOfFin (k := N - n)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq (sOf i)]) :
          Fin (N - n) → Fin N) = fsc :=
      (Finset.orderEmbOfFin_unique _ hfsc_mem hfsc_mono).symm
    have hdet2 :
        (M.submatrix
          ((sOf i).valᶜ.orderEmbOfFin (k := N - n)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq (sOf i)]))
          (Hᶜ.orderEmbOfFin (k := N - n)
            (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det =
          (removeRow C i).det := by
      rw [← Matrix.det_submatrix_equiv_self e]
      congr 1; ext j c
      simp only [Matrix.submatrix_apply, hsc_emb, hHc_emb, removeRow_apply, fsc, fHc,
        Equiv.symm_apply_apply]
      have hge1 : n - 1 ≤ (rowIdx (i.succAbove j)).val := by simp [rowIdx]
      have hge2 : n ≤ n + c.val := Nat.le_add_right n c.val
      dsimp only [M]
      rw [blockMatrix_apply_botRight hn A B C hge1 hge2]
      refine congrArg₂ C (Fin.ext (by simp [rowIdx])) (Fin.ext (by simp))
    rw [hsign, hdet1, hdet2, Units.smul_def, zsmul_eq_mul, mul_assoc]; simp

/-- Adding `C * E` to the bottom-left block `B` does not change `blockDet`. -/
theorem blockDet_add_mul {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    (E : Matrix (Fin (n + m)) (Fin n) R) :
    blockDet hn A (B + C * E) C = blockDet hn A B C := by
  let U : Matrix (Fin (2 * n + m)) (Fin (2 * n + m)) R :=
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 E
      (1 : Matrix (Fin (n + m)) (Fin (n + m)) R)).submatrix (colEquiv n m).symm (colEquiv n m).symm
  have hU : U.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]; simp
  have hmul : blockMatrix hn A B C * U = blockMatrix hn A (B + C * E) C := by
    rw [blockMatrix_eq_fromBlocks hn A B C, blockMatrix_eq_fromBlocks hn A (B + C * E) C,
      submatrix_mul_equiv _ _ (rowEquiv hn).symm (colEquiv n m).symm (colEquiv n m).symm,
      Matrix.fromBlocks_multiply]
    simp
  rw [blockDet_def, blockDet_def, ← hmul, Matrix.det_mul, hU, mul_one]

/-- Subtracting `C * E` from the bottom-left block `B` does not change `blockDet`. -/
theorem blockDet_sub_mul {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    (E : Matrix (Fin (n + m)) (Fin n) R) :
    blockDet hn A (B - C * E) C = blockDet hn A B C := by
  rw [sub_eq_add_neg, ← Matrix.mul_neg]
  exact blockDet_add_mul hn A B C (-E)

/-- Right-multiplying `(A, B)` by `F` and `C` by `G` scales `blockDet` by `F.det * G.det`. -/
theorem blockDet_mul_diag {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    (F : Matrix (Fin n) (Fin n) R)
    (G : Matrix (Fin (n + m)) (Fin (n + m)) R) :
    blockDet hn (A * F) (B * F) (C * G) = blockDet hn A B C * F.det * G.det := by
  let D : Matrix (Fin (2 * n + m)) (Fin (2 * n + m)) R :=
    (Matrix.fromBlocks F 0 0 G).submatrix (colEquiv n m).symm (colEquiv n m).symm
  have hD : D.det = F.det * G.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
  have hmul : blockMatrix hn A B C * D = blockMatrix hn (A * F) (B * F) (C * G) := by
    rw [blockMatrix_eq_fromBlocks hn A B C, blockMatrix_eq_fromBlocks hn (A * F) (B * F) (C * G),
      submatrix_mul_equiv _ _ (rowEquiv hn).symm (colEquiv n m).symm (colEquiv n m).symm,
      Matrix.fromBlocks_multiply]
    simp
  rw [blockDet_def, blockDet_def, ← hmul, Matrix.det_mul, hD, mul_assoc]

/-- If the bottom-left block `B` vanishes, then `blockDet` vanishes. -/
theorem blockDet_eq_zero_of_botLeft_eq_zero {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R) :
    blockDet hn A 0 C = 0 := by
  let I : Finset (Fin (2 * n + m)) := (filterLt (n - 1))ᶜ
  let J : Finset (Fin (2 * n + m)) := filterLt n
  have hI : I.card = n + m + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, card_filterLt (by omega : n - 1 ≤ 2 * n + m)]
    omega
  have hJ : J.card = n := card_filterLt (by omega : n ≤ 2 * n + m)
  refine Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt (blockMatrix hn A 0 C) I J ?_ ?_
  · rw [Fintype.card_fin, hI, hJ]; omega
  · intro r hr c hc
    have hr' : n - 1 ≤ r.val := by
      have h := Finset.mem_compl.mp hr; rw [mem_filterLt] at h; omega
    have hc' : c.val < n := (mem_filterLt n c).mp hc
    rw [blockMatrix_apply_botLeft hn A 0 C hr' hc', Matrix.zero_apply]

/-- If every column of `B` appears as a column of `C`, then `blockDet` vanishes. -/
theorem blockDet_eq_zero_of_forall_leftCol_exists_rightCol {R : Type*} [CommRing R] {n m : ℕ}
    (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    (hcol : ∀ j : Fin n, ∃ j' : Fin (n + m), ∀ i : Fin (n + m + 1), B i j = C i j') :
    blockDet hn A B C = 0 := by
  classical
  choose f hf using hcol
  let E : Matrix (Fin (n + m)) (Fin n) R := Matrix.of fun k j ↦ if k = f j then -1 else 0
  have hzero : B + C * E = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, E]
    have hsum : (∑ k : Fin (n + m), C i k * if k = f j then (-1 : R) else 0) = -C i (f j) := by
      simp [mul_ite]
    rw [hsum, hf j i, add_neg_cancel]
  rw [← blockDet_add_mul hn A B C E, hzero, blockDet_eq_zero_of_botLeft_eq_zero]

/-- If `B` equals the first `n` columns of `C`, then `blockDet` vanishes. -/
theorem blockDet_eq_zero_of_eq_leftCols {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin (n - 1)) (Fin n) R)
    (B : Matrix (Fin (n + m + 1)) (Fin n) R)
    (C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R)
    (hBC : ∀ i j, B i j = C i (Fin.castLE (Nat.le_add_right n m) j)) :
    blockDet hn A B C = 0 :=
  blockDet_eq_zero_of_forall_leftCol_exists_rightCol hn A B C
    fun j ↦ ⟨Fin.castLE (Nat.le_add_right n m) j, fun i ↦ hBC i j⟩

end BlockMatrix

/-! ### 3. General matrix relative Plücker relation and Section 1 examples -/

section RelativePlucker

/-- **Matrix relative Plücker relation**: for any commutative ring `R`, any `n ≥ 1`, `m ≥ 0`,
any matrix `Z : Matrix (Fin (n + m)) β R`, and arbitrary column tuples `k : Fin (n - 1) → β`
and `l : Fin (n + m + 1) → β`,
`∑ i, (-1)^i * ξ_{k_0 … k_{n-2} l_i} * ξ_{l_0 … \widehat{l_i} … l_{n+m}} = 0`. -/
theorem relativePlucker_matrix {R β : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (Z : Matrix (Fin (n + m)) β R) (k : Fin (n - 1) → β) (l : Fin (n + m + 1) → β) :
    ∑ i : Fin (n + m + 1),
      (-1 : R) ^ (i : ℕ) *
        topMinor Z (by omega : (n - 1) + 1 ≤ n + m) (Fin.snoc k (l i)) *
        topMinor Z le_rfl (l ∘ i.succAbove) = 0 := by
  let A : Matrix (Fin (n - 1)) (Fin n) R := Matrix.of fun r c ↦ Z (Fin.castLE (by omega) c) (k r)
  let B : Matrix (Fin (n + m + 1)) (Fin n) R :=
    Matrix.of fun i c ↦ Z (Fin.castLE (by omega) c) (l i)
  let C : Matrix (Fin (n + m + 1)) (Fin (n + m)) R := Matrix.of fun i c ↦ Z c (l i)
  have hvanish : blockDet hn A B C = 0 :=
    blockDet_eq_zero_of_eq_leftCols hn A B C fun _ _ ↦ rfl
  rw [blockDet_eq_sum] at hvanish
  refine Eq.trans ?_ hvanish
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : topMinor Z (by omega : (n - 1) + 1 ≤ n + m) (Fin.snoc k (l i)) =
      (snocRow A (B i)).det := by
    rw [det_snocRow_eq_finSnoc hn A (B i), topMinor_apply, ← Matrix.det_transpose]
    congr 1; ext r c
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply, id_eq,
      finCongr_apply]
    cases r using Fin.lastCases with
    | cast j => simp [Fin.snoc_castSucc, A]; rfl
    | last => simp [Fin.snoc_last, B]; rfl
  have h2 : topMinor Z le_rfl (l ∘ i.succAbove) = (removeRow C i).det := by
    rw [topMinor_apply, ← Matrix.det_transpose]; congr 1
  rw [h1, h2]

/-- Grassmannian `Gr(2, 4)` Plücker relation (`m = 0, n = 2`, `K = (0)`, `L = (1, 2, 3)`):
`\xi_{01}\xi_{23} - \xi_{02}\xi_{13} + \xi_{03}\xi_{12} = 0` in projective space `P^5`. -/
theorem relativePlucker_grassmann24 {R : Type*} [CommRing R]
    (Z : Matrix (Fin 2) (Fin 4) R) :
    topMinor Z le_rfl ![0, 1] * topMinor Z le_rfl ![2, 3] -
      topMinor Z le_rfl ![0, 2] * topMinor Z le_rfl ![1, 3] +
      topMinor Z le_rfl ![0, 3] * topMinor Z le_rfl ![1, 2] = 0 := by
  have h := relativePlucker_matrix (n := 2) (m := 0) (by omega) Z ![0] ![1, 2, 3]
  rw [Fin.sum_univ_three] at h
  have hs0 : Fin.snoc (![0] : Fin 1 → Fin 4) (![1, 2, 3] 0) = ![0, 1] := by
    ext j; fin_cases j <;> rfl
  have hs1 : Fin.snoc (![0] : Fin 1 → Fin 4) (![1, 2, 3] 1) = ![0, 2] := by
    ext j; fin_cases j <;> rfl
  have hs2 : Fin.snoc (![0] : Fin 1 → Fin 4) (![1, 2, 3] 2) = ![0, 3] := by
    ext j; fin_cases j <;> rfl
  have ha0 : (![1, 2, 3] : Fin 3 → Fin 4) ∘ (0 : Fin 3).succAbove = ![2, 3] := by
    ext j; fin_cases j <;> rfl
  have ha1 : (![1, 2, 3] : Fin 3 → Fin 4) ∘ (1 : Fin 3).succAbove = ![1, 3] := by
    ext j; fin_cases j <;> rfl
  have ha2 : (![1, 2, 3] : Fin 3 → Fin 4) ∘ (2 : Fin 3).succAbove = ![1, 2] := by
    ext j; fin_cases j <;> rfl
  rw [hs0, hs1, hs2, ha0, ha1, ha2] at h
  simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 from rfl] at h
  rw [← h]; ring

/-- Miura-type `1`-relative Plücker relation (`m = 1, n = 2`, `K = (0)`, `L = (0, 1, 2, 3)`):
`\xi_{01}\xi_{023} - \xi_{02}\xi_{013} + \xi_{03}\xi_{012} = 0`, corresponding to the Hirota
bilinear equation `(D_1^2 + D_2) \tau^{[0]} \bullet \tau^{[1]} = 0`. -/
theorem relativePlucker_m1_n2 {R : Type*} [CommRing R]
    (Z : Matrix (Fin 3) (Fin 4) R) :
    topMinor Z (by omega : 2 ≤ 3) ![0, 1] * topMinor Z le_rfl ![0, 2, 3] -
      topMinor Z (by omega : 2 ≤ 3) ![0, 2] * topMinor Z le_rfl ![0, 1, 3] +
      topMinor Z (by omega : 2 ≤ 3) ![0, 3] * topMinor Z le_rfl ![0, 1, 2] = 0 := by
  have h := relativePlucker_matrix (n := 2) (m := 1) (by omega) Z ![0] ![0, 1, 2, 3]
  rw [Fin.sum_univ_four] at h
  have h00 : topMinor Z (by omega : 2 ≤ 3) (Fin.snoc (![0] : Fin 1 → Fin 4) (![0, 1, 2, 3] 0)) =
      0 :=
    topMinor_eq_zero_of_col_eq Z (by omega : 2 ≤ 3) _ (by decide : (0 : Fin 2) ≠ 1) rfl
  have hs1 : Fin.snoc (![0] : Fin 1 → Fin 4) (![0, 1, 2, 3] 1) = ![0, 1] := by
    ext j; fin_cases j <;> rfl
  have hs2 : Fin.snoc (![0] : Fin 1 → Fin 4) (![0, 1, 2, 3] 2) = ![0, 2] := by
    ext j; fin_cases j <;> rfl
  have hs3 : Fin.snoc (![0] : Fin 1 → Fin 4) (![0, 1, 2, 3] 3) = ![0, 3] := by
    ext j; fin_cases j <;> rfl
  have ha1 : (![0, 1, 2, 3] : Fin 4 → Fin 4) ∘ (1 : Fin 4).succAbove = ![0, 2, 3] := by
    ext j; fin_cases j <;> rfl
  have ha2 : (![0, 1, 2, 3] : Fin 4 → Fin 4) ∘ (2 : Fin 4).succAbove = ![0, 1, 3] := by
    ext j; fin_cases j <;> rfl
  have ha3 : (![0, 1, 2, 3] : Fin 4 → Fin 4) ∘ (3 : Fin 4).succAbove = ![0, 1, 2] := by
    ext j; fin_cases j <;> rfl
  rw [h00, mul_zero, zero_mul, zero_add, hs1, hs2, hs3, ha1, ha2, ha3] at h
  simp only [Fin.val_one, show ((2 : Fin 4) : ℕ) = 2 from rfl,
    show ((3 : Fin 4) : ℕ) = 3 from rfl] at h
  have hneg : -(topMinor Z (by omega : 2 ≤ 3) ![0, 1] * topMinor Z le_rfl ![0, 2, 3] -
      topMinor Z (by omega : 2 ≤ 3) ![0, 2] * topMinor Z le_rfl ![0, 1, 3] +
      topMinor Z (by omega : 2 ≤ 3) ![0, 3] * topMinor Z le_rfl ![0, 1, 2]) = 0 := by
    rw [← h]; ring
  exact neg_eq_zero.mp hneg

end RelativePlucker

/-! ### 4. Non-vacuity witnesses -/

section Witnesses

/-- Concrete `2 × 4` integer matrix whose `2 × 2` minors are all nonzero. -/
def witnessMatrix24 : Matrix (Fin 2) (Fin 4) ℤ :=
  !![1, 0, 1, 1;
     0, 1, 1, 2]

/-- All six `2 × 2` minors appearing in `relativePlucker_grassmann24` are nonzero on
`witnessMatrix24`, yet satisfy `relativePlucker_grassmann24`. -/
theorem witnessMatrix24_nonvanishing :
    topMinor witnessMatrix24 le_rfl ![0, 1] = 1 ∧
    topMinor witnessMatrix24 le_rfl ![2, 3] = 1 ∧
    topMinor witnessMatrix24 le_rfl ![0, 2] = 1 ∧
    topMinor witnessMatrix24 le_rfl ![1, 3] = -1 ∧
    topMinor witnessMatrix24 le_rfl ![0, 3] = 2 ∧
    topMinor witnessMatrix24 le_rfl ![1, 2] = -1 ∧
    topMinor witnessMatrix24 le_rfl ![0, 1] * topMinor witnessMatrix24 le_rfl ![2, 3] -
      topMinor witnessMatrix24 le_rfl ![0, 2] * topMinor witnessMatrix24 le_rfl ![1, 3] +
      topMinor witnessMatrix24 le_rfl ![0, 3] * topMinor witnessMatrix24 le_rfl ![1, 2] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, relativePlucker_grassmann24 witnessMatrix24⟩
  all_goals
    rw [topMinor_apply, Matrix.det_fin_two]
    decide

/-- Concrete `3 × 4` integer matrix witnessing non-vacuity of `relativePlucker_m1_n2`. -/
def witnessMatrix34 : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 0, 1, 1;
     0, 1, 1, 2;
     0, 0, 1, 3]

/-- All six minors appearing in `relativePlucker_m1_n2` are nonzero on `witnessMatrix34`,
yet satisfy `relativePlucker_m1_n2`. -/
theorem witnessMatrix34_nonvanishing :
    topMinor witnessMatrix34 (by omega : 2 ≤ 3) ![0, 1] = 1 ∧
    topMinor witnessMatrix34 le_rfl ![0, 2, 3] = 1 ∧
    topMinor witnessMatrix34 (by omega : 2 ≤ 3) ![0, 2] = 1 ∧
    topMinor witnessMatrix34 le_rfl ![0, 1, 3] = 3 ∧
    topMinor witnessMatrix34 (by omega : 2 ≤ 3) ![0, 3] = 2 ∧
    topMinor witnessMatrix34 le_rfl ![0, 1, 2] = 1 ∧
    topMinor witnessMatrix34 (by omega : 2 ≤ 3) ![0, 1] *
        topMinor witnessMatrix34 le_rfl ![0, 2, 3] -
      topMinor witnessMatrix34 (by omega : 2 ≤ 3) ![0, 2] *
        topMinor witnessMatrix34 le_rfl ![0, 1, 3] +
      topMinor witnessMatrix34 (by omega : 2 ≤ 3) ![0, 3] *
        topMinor witnessMatrix34 le_rfl ![0, 1, 2] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, relativePlucker_m1_n2 witnessMatrix34⟩
  · rw [topMinor_apply, Matrix.det_fin_two]; decide
  · rw [topMinor_apply, Matrix.det_fin_three]; decide
  · rw [topMinor_apply, Matrix.det_fin_two]; decide
  · rw [topMinor_apply, Matrix.det_fin_three]; decide
  · rw [topMinor_apply, Matrix.det_fin_two]; decide
  · rw [topMinor_apply, Matrix.det_fin_three]; decide

/-- Concrete non-vacuity witness showing `blockDet` is not identically zero (`n = 2, m = 0`). -/
theorem blockDet_witness_ne_zero :
    blockDet (R := ℤ) (n := 2) (m := 0) (by omega)
      !![1, 0] !![0, 1; 0, 0; 0, 0] !![0, 0; 1, 0; 0, 1] = 1 := by
  rw [blockDet_eq_sum, Fin.sum_univ_three]
  have h0 : (snocRow (R := ℤ) !![1, 0] (!![0, 1; 0, 0; 0, 0] 0)).det = 1 := by
    rw [Matrix.det_fin_two]; decide
  have h1 : (snocRow (R := ℤ) !![1, 0] (!![0, 1; 0, 0; 0, 0] 1)).det = 0 := by
    rw [Matrix.det_fin_two]; decide
  have h2 : (snocRow (R := ℤ) !![1, 0] (!![0, 1; 0, 0; 0, 0] 2)).det = 0 := by
    rw [Matrix.det_fin_two]; decide
  have r0 : (removeRow (R := ℤ) !![0, 0; 1, 0; 0, 1] 0).det = 1 := by
    rw [Matrix.det_fin_two]; decide
  rw [h0, h1, h2, r0]
  norm_num

end Witnesses

end Papers.arxiv_2504_08293
