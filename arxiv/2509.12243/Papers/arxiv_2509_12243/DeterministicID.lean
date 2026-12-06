module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Cutforth, Tiffany Fan, Tony Zahtila,
   Alireza Doostan, Eric Darve, "Bi-fidelity Interpolative Decomposition for Multimodal Data",
   arXiv:2509.12243 (v1), https://arxiv.org/abs/2509.12243. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.InterpolativeDecomposition
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Deterministic Bi-Fidelity Interpolative Decomposition and Column-Pivoted QR

This module formalizes under standard Lean axioms the deterministic bi-fidelity interpolative
decomposition (ID) framework and column-pivoted QR skeleton extraction from Cutforth, Fan,
Zahtila, Doostan, and Darve (`arXiv:2509.12243v1`):

1. **Data, skeleton, and deterministic bi-fidelity ID operators**: parametric snapshot assembly
   `dataMatrix`, column extraction `skeletonMatrix`, single-fidelity ID reconstruction `idApprox`,
   bi-fidelity synthesis `bifidelityApprox` and `deterministicBifidelityID`, exact ID predicate
   `IsExactID`, and bounded-coefficient interpolative decomposition predicates `IsInterpRule` and
   `IsInterpolativeDecomp`.
2. **Column-pivoted QR factorization and basis index selection**: column permutation matrices
   `permColMatrix` (via `Equiv.Perm.permMatrix`), strict unique column maximization characterizing
   the selected basis index set, exact partitioned QR skeleton factorization
   `qrSkeleton * qrInterpCoeff`, and approximate column-pivoted QR Frobenius residual identities.

## Main declarations

- Operators & predicates: `Papers.«arxiv-2509.12243».dataMatrix`,
  `Papers.«arxiv-2509.12243».skeletonMatrix`, `Papers.«arxiv-2509.12243».idApprox`,
  `Papers.«arxiv-2509.12243».bifidelityApprox`,
  `Papers.«arxiv-2509.12243».deterministicBifidelityID`, `Papers.«arxiv-2509.12243».IsExactID`,
  `Papers.«arxiv-2509.12243».IsInterpRule`, `Papers.«arxiv-2509.12243».IsInterpolativeDecomp`,
  `Papers.«arxiv-2509.12243».idApprox_submatrix_basis_eq`,
  `Papers.«arxiv-2509.12243».deterministicBifidelityID_col_basis`.
- Column-pivoted QR & basis index set: `Papers.«arxiv-2509.12243».permColMatrix`,
  `Papers.«arxiv-2509.12243».permColMatrix_def`, `Papers.«arxiv-2509.12243».permColMatrix_apply`,
  `Papers.«arxiv-2509.12243».permColMatrix_one`, `Papers.«arxiv-2509.12243».mul_permColMatrix`,
  `Papers.«arxiv-2509.12243».mul_transpose_permColMatrix`,
  `Papers.«arxiv-2509.12243».permColMatrix_mul_transpose`,
  `Papers.«arxiv-2509.12243».transpose_mul_permColMatrix`,
  `Papers.«arxiv-2509.12243».eq_apply_iff_forall_permColMatrix_le`,
  `Papers.«arxiv-2509.12243».setOf_permColMatrix_argmax_eq_image`,
  `Papers.«arxiv-2509.12243».card_filter_permColMatrix_argmax`,
  `Papers.«arxiv-2509.12243».qrSkeleton`, `Papers.«arxiv-2509.12243».qrInterpCoeff`,
  `Papers.«arxiv-2509.12243».qrSkeleton_mul_qrInterpCoeff`,
  `Papers.«arxiv-2509.12243».qrSkeleton_eq_skeletonMatrix`,
  `Papers.«arxiv-2509.12243».idApprox_eq_of_qr_partition`,
  `Papers.«arxiv-2509.12243».qrColEquiv`, `Papers.«arxiv-2509.12243».idApprox_eq_of_colPivotedQR`,
  `Papers.«arxiv-2509.12243».frobenius_norm_mul_permColMatrix`,
  `Papers.«arxiv-2509.12243».qrSkeleton_eq_skeletonMatrix_add`,
  `Papers.«arxiv-2509.12243».sub_idApprox_qr_partition_eq`,
  `Papers.«arxiv-2509.12243».frobenius_sub_idApprox_qr_partition_eq`,
  `Papers.«arxiv-2509.12243».frobenius_sub_idApprox_colPivotedQR_eq`.

## Source correspondence

- `sections/3-method.tex`, Section 3.1 (lines 6–50):
  - Eq. (1): `idApprox`, `col_idApprox_eq_sum`.
  - Eq. (2) and Eq. (6): `bifidelityApprox`, `deterministicBifidelityID`,
    `col_deterministicBifidelityID_eq_sum`, `deterministicBifidelityID_col_basis`.
  - Eqs. (3)–(4) and Frobenius residual `‖L - L_r C_L‖_F` (lines 28–39): `permColMatrix`,
    `qrSkeleton`, `qrInterpCoeff`, `qrSkeleton_mul_qrInterpCoeff`, `idApprox_eq_of_qr_partition`,
    `idApprox_eq_of_colPivotedQR`, `frobenius_norm_mul_permColMatrix`,
    `sub_idApprox_qr_partition_eq`, `frobenius_sub_idApprox_qr_partition_eq`,
    `frobenius_sub_idApprox_colPivotedQR_eq`.
  - Eq. (5): `dataMatrix`, `skeletonMatrix`, `skeletonMatrix_dataMatrix`.
- `sections/3-method.tex`, Section 3.3 (Eq. (11), lines 106–111):
  `eq_apply_iff_forall_permColMatrix_le`, `setOf_permColMatrix_argmax_eq_image`,
  `card_filter_permColMatrix_argmax`.
- `sections/A-appendix.tex`, Appendix A (Algorithm 1,
  lines 4–37): `deterministicBifidelityID`, `IsExactID`, `IsInterpRule`, `IsInterpolativeDecomp`,
  `idApprox_submatrix_basis_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2509_12243

/-! ### 1. Data, Skeleton, and Deterministic Bi-Fidelity ID Operators -/

section Operators

/-- Parametric data matrix whose `j`-th column evaluates the vector-valued quantity of interest
`v : ξ → m → ℝ` at the `j`-th parameter sample `pts j`. -/
@[expose, nolint defsWithUnderscore]
def dataMatrix {ξ m n : Type*} (v : ξ → m → ℝ) (pts : n → ξ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ v (pts j) i

/-- Definitional formula for `dataMatrix`. -/
theorem dataMatrix_def {ξ m n : Type*} (v : ξ → m → ℝ) (pts : n → ξ) :
    dataMatrix v pts = Matrix.of fun i j ↦ v (pts j) i := rfl

/-- Entrywise evaluation of `dataMatrix`. -/
@[simp, grind =]
theorem dataMatrix_apply {ξ m n : Type*} (v : ξ → m → ℝ) (pts : n → ξ) (i : m) (j : n) :
    dataMatrix v pts i j = v (pts j) i := rfl

/-- Column `j` of `dataMatrix v pts` equals `v (pts j)`. -/
@[simp, grind =]
theorem col_dataMatrix {ξ m n : Type*} (v : ξ → m → ℝ) (pts : n → ξ) (j : n) :
    (dataMatrix v pts).col j = v (pts j) := rfl

/-- The data matrix of the identically zero quantity of interest is zero. -/
@[simp, grind =]
theorem dataMatrix_zero {ξ m n : Type*} (pts : n → ξ) :
    dataMatrix (0 : ξ → m → ℝ) pts = 0 := by ext; simp

/-- Column-skeleton submatrix `A(:, J)` obtained by restricting `A : Matrix m n ℝ` to the basis
column map `J : r → n`. -/
@[expose, nolint defsWithUnderscore]
def skeletonMatrix {m n r : Type*} (A : Matrix m n ℝ) (J : r → n) : Matrix m r ℝ :=
  A.submatrix id J

/-- Definitional formula for `skeletonMatrix`. -/
theorem skeletonMatrix_def {m n r : Type*} (A : Matrix m n ℝ) (J : r → n) :
    skeletonMatrix A J = A.submatrix id J := rfl

/-- Entrywise evaluation of `skeletonMatrix`. -/
@[simp, grind =]
theorem skeletonMatrix_apply {m n r : Type*} (A : Matrix m n ℝ) (J : r → n) (i : m) (l : r) :
    skeletonMatrix A J i l = A i (J l) := rfl

/-- Column `l` of `skeletonMatrix A J` is column `J l` of `A`. -/
@[simp, grind =]
theorem col_skeletonMatrix {m n r : Type*} (A : Matrix m n ℝ) (J : r → n) (l : r) :
    (skeletonMatrix A J).col l = A.col (J l) := rfl

/-- Extracting any column skeleton from the zero matrix yields the zero matrix. -/
@[simp, grind =]
theorem skeletonMatrix_zero {m n r : Type*} (J : r → n) :
    skeletonMatrix (0 : Matrix m n ℝ) J = 0 := rfl

/-- Extracting the column skeleton `J` from `dataMatrix v pts` coincides with assembling the data
matrix at the restricted parameter family `pts ∘ J`. -/
@[simp, grind =]
theorem skeletonMatrix_dataMatrix {ξ m n r : Type*} (v : ξ → m → ℝ) (pts : n → ξ) (J : r → n) :
    skeletonMatrix (dataMatrix v pts) J = dataMatrix v (pts ∘ J) := rfl

/-- Left multiplication by a linear operator `T` commutes with column-skeleton extraction:
`T * skeletonMatrix H J = skeletonMatrix (T * H) J`. -/
theorem mul_skeletonMatrix {mL mH n r : Type*} [Fintype mH] (T : Matrix mL mH ℝ)
    (H : Matrix mH n ℝ) (J : r → n) :
    T * skeletonMatrix H J = skeletonMatrix (T * H) J := rfl

/-- Single-fidelity interpolative decomposition approximation `skeletonMatrix A J * C`. -/
@[nolint defsWithUnderscore]
abbrev idApprox {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    Matrix m n ℝ :=
  Matrix.idApprox A J C

/-- Definitional formula for `idApprox`. -/
theorem idApprox_def {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) : idApprox A J C = skeletonMatrix A J * C :=
  Matrix.idApprox_def A J C

/-- Entrywise expansion of `idApprox A J C`. -/
theorem idApprox_apply {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) (i : m) (j : n) :
    idApprox A J C i j = ∑ l : r, A i (J l) * C l j :=
  Matrix.idApprox_apply A J C i j

/-- Column `j` of `idApprox A J C` is the linear combination `∑ l, C l j • A.col (J l)` of the
selected skeleton columns. -/
theorem col_idApprox_eq_sum {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) (j : n) :
    (idApprox A J C).col j = ∑ l : r, C l j • A.col (J l) :=
  Matrix.col_idApprox_eq_sum A J C j

/-- Bi-fidelity matrix synthesis `H_r * C_L` combining high-fidelity basis columns `H_r` with
low-fidelity interpolation coefficients `C_L`. -/
@[expose, nolint defsWithUnderscore]
def bifidelityApprox {mH n r : Type*} [Fintype r] (H_r : Matrix mH r ℝ)
    (C_L : Matrix r n ℝ) : Matrix mH n ℝ :=
  H_r * C_L

/-- Definitional formula for `bifidelityApprox`. -/
theorem bifidelityApprox_def {mH n r : Type*} [Fintype r] (H_r : Matrix mH r ℝ)
    (C_L : Matrix r n ℝ) : bifidelityApprox H_r C_L = H_r * C_L := rfl

/-- Entrywise expansion of `bifidelityApprox H_r C_L`. -/
@[simp, grind =]
theorem bifidelityApprox_apply {mH n r : Type*} [Fintype r] (H_r : Matrix mH r ℝ)
    (C_L : Matrix r n ℝ) (i : mH) (j : n) :
    bifidelityApprox H_r C_L i j = ∑ l : r, H_r i l * C_L l j := rfl

/-- Deterministic bi-fidelity interpolative decomposition operator evaluating the high-fidelity
model `vH` on the selected basis inputs `pts ∘ J` and reconstructing all columns via `C_L`. -/
@[expose, nolint defsWithUnderscore]
def deterministicBifidelityID {ξ mH n r : Type*} [Fintype r] (vH : ξ → mH → ℝ)
    (pts : n → ξ) (J : r → n) (C_L : Matrix r n ℝ) : Matrix mH n ℝ :=
  bifidelityApprox (skeletonMatrix (dataMatrix vH pts) J) C_L

/-- Definitional formula for `deterministicBifidelityID`. -/
theorem deterministicBifidelityID_def {ξ mH n r : Type*} [Fintype r] (vH : ξ → mH → ℝ)
    (pts : n → ξ) (J : r → n) (C_L : Matrix r n ℝ) :
    deterministicBifidelityID vH pts J C_L =
      bifidelityApprox (skeletonMatrix (dataMatrix vH pts) J) C_L := rfl

/-- Entrywise expansion of `deterministicBifidelityID`. -/
@[simp, grind =]
theorem deterministicBifidelityID_apply {ξ mH n r : Type*} [Fintype r] (vH : ξ → mH → ℝ)
    (pts : n → ξ) (J : r → n) (C_L : Matrix r n ℝ) (i : mH) (j : n) :
    deterministicBifidelityID vH pts J C_L i j = ∑ l : r, vH (pts (J l)) i * C_L l j := rfl

/-- Equivalence between `deterministicBifidelityID vH pts J C_L` and `idApprox` applied to the full
high-fidelity data matrix `dataMatrix vH pts`. -/
theorem deterministicBifidelityID_eq_idApprox {ξ mH n r : Type*} [Fintype r] (vH : ξ → mH → ℝ)
    (pts : n → ξ) (J : r → n) (C_L : Matrix r n ℝ) :
    deterministicBifidelityID vH pts J C_L = idApprox (dataMatrix vH pts) J C_L := rfl

/-- Column `j` of `deterministicBifidelityID vH pts J C_L` equals the `C_L`-weighted linear
combination `∑ l, C_L l j • vH (pts (J l))` of high-fidelity basis evaluations. -/
theorem col_deterministicBifidelityID_eq_sum {ξ mH n r : Type*} [Fintype r] (vH : ξ → mH → ℝ)
    (pts : n → ξ) (J : r → n) (C_L : Matrix r n ℝ) (j : n) :
    (deterministicBifidelityID vH pts J C_L).col j = ∑ l : r, C_L l j • vH (pts (J l)) := by
  ext i; simp [Finset.sum_apply, mul_comm]

/-- Predicate asserting that `(J, C)` reconstructs `A` without error: `idApprox A J C = A`. -/
@[nolint defsWithUnderscore]
abbrev IsExactID {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n) (C : Matrix r n ℝ) :
    Prop :=
  Matrix.IsExactID A J C

/-- Definitional characterization of `IsExactID`. -/
theorem isExactID_def {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (J : r → n)
    (C : Matrix r n ℝ) : IsExactID A J C ↔ idApprox A J C = A :=
  Matrix.isExactID_def A J C

/-- Simplification characterization of `IsExactID`. -/
theorem isExactID_iff {m n r : Type*} [Fintype r] {A : Matrix m n ℝ} {J : r → n}
    {C : Matrix r n ℝ} : IsExactID A J C ↔ skeletonMatrix A J * C = A :=
  Matrix.isExactID_iff

/-- Predicate on a column map `J : r → n` and coefficient matrix `C : Matrix r n ℝ` asserting
distinct basis indices, the identity submatrix `C(:, J) = 1`, and bounded entries `|C i j| ≤ 1`. -/
@[nolint defsWithUnderscore]
abbrev IsInterpRule {n r : Type*} [DecidableEq r] (J : r → n) (C : Matrix r n ℝ) : Prop :=
  Matrix.IsInterpRule J C

/-- Definitional characterization of `IsInterpRule`. -/
theorem isInterpRule_def {n r : Type*} [DecidableEq r] (J : r → n) (C : Matrix r n ℝ) :
    IsInterpRule J C ↔ Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1 :=
  Matrix.isInterpRule_def J C

/-- Simplification characterization of `IsInterpRule`. -/
theorem isInterpRule_iff {n r : Type*} [DecidableEq r] {J : r → n} {C : Matrix r n ℝ} :
    IsInterpRule J C ↔ Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1 :=
  Matrix.isInterpRule_iff

/-- Predicate asserting that `(J, C)` is an exact interpolative decomposition of `A` with distinct
basis columns, identity restriction `C(:, J) = 1`, and entrywise bound `|C i j| ≤ 1`. -/
@[nolint defsWithUnderscore]
abbrev IsInterpolativeDecomp {m n r : Type*} [Fintype r] [DecidableEq r] (A : Matrix m n ℝ)
    (J : r → n) (C : Matrix r n ℝ) : Prop :=
  Matrix.IsInterpolativeDecomp A J C

/-- Definitional characterization of `IsInterpolativeDecomp`. -/
theorem isInterpolativeDecomp_def {m n r : Type*} [Fintype r] [DecidableEq r] (A : Matrix m n ℝ)
    (J : r → n) (C : Matrix r n ℝ) :
    IsInterpolativeDecomp A J C ↔
      idApprox A J C = A ∧ Function.Injective J ∧ C.submatrix id J = 1 ∧ ∀ i j, |C i j| ≤ 1 :=
  Matrix.isInterpolativeDecomp_def A J C

/-- Simplification characterization of `IsInterpolativeDecomp`. -/
theorem isInterpolativeDecomp_iff {m n r : Type*} [Fintype r] [DecidableEq r] {A : Matrix m n ℝ}
    {J : r → n} {C : Matrix r n ℝ} :
    IsInterpolativeDecomp A J C ↔
      skeletonMatrix A J * C = A ∧ Function.Injective J ∧ C.submatrix id J = 1 ∧
        ∀ i j, |C i j| ≤ 1 :=
  Matrix.isInterpolativeDecomp_iff

/-- Decomposition of `IsInterpolativeDecomp A J C` into `IsExactID A J C` and `IsInterpRule J C`. -/
theorem isInterpolativeDecomp_iff_exact_and_rule {m n r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {J : r → n} {C : Matrix r n ℝ} :
    IsInterpolativeDecomp A J C ↔ IsExactID A J C ∧ IsInterpRule J C :=
  Matrix.isInterpolativeDecomp_iff_exact_and_rule

/-- Whenever `C` restricts to the identity matrix on `J`, `idApprox A J C` reproduces the exact
skeleton columns of `A` on `J`. -/
theorem idApprox_submatrix_basis_eq {m n r : Type*} [Fintype r] [DecidableEq r] (A : Matrix m n ℝ)
    (J : r → n) {C : Matrix r n ℝ} (hC : C.submatrix id J = 1) :
    (idApprox A J C).submatrix id J = skeletonMatrix A J :=
  Matrix.idApprox_submatrix_basis_eq A J hC

/-- Whenever `C_L` restricts to the identity matrix on `J`, `deterministicBifidelityID` reproduces
each high-fidelity snapshot `vH (pts (J l))` without error at basis index `J l`. -/
theorem deterministicBifidelityID_col_basis {ξ mH n r : Type*} [Fintype r] [DecidableEq r]
    (vH : ξ → mH → ℝ) (pts : n → ξ) (J : r → n) {C_L : Matrix r n ℝ}
    (hC : C_L.submatrix id J = 1) (l : r) :
    (deterministicBifidelityID vH pts J C_L).col (J l) = vH (pts (J l)) := by
  have hsub := idApprox_submatrix_basis_eq (dataMatrix vH pts) J hC
  ext i
  exact congrFun (congrFun hsub i) l

end Operators

/-! ### 2. Column-Pivoted QR Factorization and Basis Index Selection -/

section ColumnPivotedQR

/-- Permutation matrix `P` associated with `π : Equiv.Perm n`, with `(i, j)` entry equal to `1`
when `i = π j` and `0` otherwise, so that `A * permColMatrix π` permutes columns via `π`. -/
@[nolint defsWithUnderscore]
abbrev permColMatrix {n : Type*} [DecidableEq n] (π : Equiv.Perm n) : Matrix n n ℝ :=
  Equiv.Perm.permMatrix ℝ π⁻¹

/-- Definitional formula for `permColMatrix`. -/
theorem permColMatrix_def {n : Type*} [DecidableEq n] (π : Equiv.Perm n) :
    permColMatrix π = Matrix.of fun i j ↦ if i = π j then 1 else 0 := by
  ext i j
  simp [PEquiv.toMatrix_apply, Equiv.eq_symm_apply, eq_comm]

/-- Entrywise evaluation of `permColMatrix`. -/
theorem permColMatrix_apply {n : Type*} [DecidableEq n] (π : Equiv.Perm n) (i j : n) :
    permColMatrix π i j = if i = π j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.eq_symm_apply, eq_comm]

/-- The column permutation matrix of the identity permutation is `1`. -/
theorem permColMatrix_one {n : Type*} [DecidableEq n] :
    permColMatrix (1 : Equiv.Perm n) = 1 := by
  simp [permColMatrix]

/-- Right multiplication by `permColMatrix π` reindexes the columns of `A` along `π`. -/
theorem mul_permColMatrix {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (π : Equiv.Perm n) : A * permColMatrix π = A.submatrix id π :=
  PEquiv.mul_toMatrix_toPEquiv A π⁻¹

/-- Right multiplication by `(permColMatrix π)ᵀ` reindexes the columns of `A` along `π.symm`. -/
theorem mul_transpose_permColMatrix {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (π : Equiv.Perm n) : A * (permColMatrix π)ᵀ = A.submatrix id π.symm := by
  rw [permColMatrix, Matrix.transpose_permMatrix, inv_inv]
  exact PEquiv.mul_toMatrix_toPEquiv A π

/-- Orthogonality identity `permColMatrix π * (permColMatrix π)ᵀ = 1`. -/
theorem permColMatrix_mul_transpose {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm n) :
    permColMatrix π * (permColMatrix π)ᵀ = 1 := by
  rw [permColMatrix, Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Orthogonality identity `(permColMatrix π)ᵀ * permColMatrix π = 1`. -/
theorem transpose_mul_permColMatrix {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm n) :
    (permColMatrix π)ᵀ * permColMatrix π = 1 := by
  rw [permColMatrix, Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Strict uniqueness of the column maximum of `permColMatrix π`: for `i ≠ π j`, entry `(i, j)` is
strictly smaller than the pivot entry `(π j, j)`. -/
theorem permColMatrix_lt_self_of_ne {n : Type*} [DecidableEq n] (π : Equiv.Perm n) {i j : n}
    (hne : i ≠ π j) : permColMatrix π i j < permColMatrix π (π j) j := by
  rw [permColMatrix_apply, permColMatrix_apply]
  simp [hne]

/-- Row index `i` maximizes column `j` of `permColMatrix π` if and only if `i = π j`. -/
theorem eq_apply_iff_forall_permColMatrix_le {n : Type*} [DecidableEq n] (π : Equiv.Perm n)
    (i j : n) :
    (∀ i' : n, permColMatrix π i' j ≤ permColMatrix π i j) ↔ i = π j := by
  refine ⟨fun h ↦ ?_, fun h i' ↦ ?_⟩
  · by_contra hne
    have hle := h (π j)
    rw [permColMatrix_apply, permColMatrix_apply] at hle
    simp [hne] at hle
    norm_num at hle
  · subst h
    rw [permColMatrix_apply, permColMatrix_apply]
    by_cases hi' : i' = π j <;> simp [hi']

/-- For any column permutation `π : Equiv.Perm (Fin N)` and `hr : r ≤ N`, the set of row indices
maximizing one of the first `r` columns of `permColMatrix π` equals the image of `Fin r` under
`j ↦ π (Fin.castLE hr j)`. -/
theorem setOf_permColMatrix_argmax_eq_image {N r : ℕ} (π : Equiv.Perm (Fin N)) (hr : r ≤ N) :
    {i : Fin N | ∃ j : Fin r,
      ∀ i' : Fin N, permColMatrix π i' (Fin.castLE hr j) ≤ permColMatrix π i (Fin.castLE hr j)} =
      ↑(Finset.univ.image fun j : Fin r ↦ π (Fin.castLE hr j)) := by
  ext i
  simp_rw [eq_apply_iff_forall_permColMatrix_le]
  simp [eq_comm]

/-- The finite basis index set of column-maximizers of the first `r` columns of `permColMatrix π`
has cardinality `r`. -/
theorem card_filter_permColMatrix_argmax {N r : ℕ} (π : Equiv.Perm (Fin N)) (hr : r ≤ N)
    [DecidablePred fun i : Fin N ↦ ∃ j : Fin r,
      ∀ i' : Fin N, permColMatrix π i' (Fin.castLE hr j) ≤ permColMatrix π i (Fin.castLE hr j)] :
    (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin r,
      ∀ i' : Fin N,
        permColMatrix π i' (Fin.castLE hr j) ≤ permColMatrix π i (Fin.castLE hr j)).card = r := by
  have heq : (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin r,
      ∀ i' : Fin N, permColMatrix π i' (Fin.castLE hr j) ≤ permColMatrix π i (Fin.castLE hr j)) =
      Finset.univ.image fun j : Fin r ↦ π (Fin.castLE hr j) := by
    ext i
    simp_rw [eq_apply_iff_forall_permColMatrix_le]
    simp [eq_comm]
  rw [heq]
  have hinj : Function.Injective (fun j : Fin r ↦ π (Fin.castLE hr j)) :=
    π.injective.comp (Fin.castLE_injective hr)
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]

/-- Leading `mL × r` skeleton factor `Q_L * R11` of a column-partitioned QR factorization. -/
@[expose, nolint defsWithUnderscore]
def qrSkeleton {mL : Type*} {r : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    (R11 : Matrix (Fin r) (Fin r) ℝ) : Matrix mL (Fin r) ℝ :=
  Q_L * R11

/-- Definitional formula for `qrSkeleton`. -/
theorem qrSkeleton_def {mL : Type*} {r : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    (R11 : Matrix (Fin r) (Fin r) ℝ) : qrSkeleton Q_L R11 = Q_L * R11 := rfl

/-- Entrywise expansion of `qrSkeleton Q_L R11`. -/
@[simp, grind =]
theorem qrSkeleton_apply {mL : Type*} {r : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    (R11 : Matrix (Fin r) (Fin r) ℝ) (i : mL) (j : Fin r) :
    qrSkeleton Q_L R11 i j = ∑ k : Fin r, Q_L i k * R11 k j := rfl

/-- Partitioned QR interpolation matrix `[1 | R11⁻¹ * R12]` reindexed along `e.symm`, where
`e : Fin r ⊕ Fin (N - r) ≃ Fin N` partitions the `N` columns into `r` basis columns and `N - r`
remaining columns. -/
@[expose, nolint defsWithUnderscore]
noncomputable def qrInterpCoeff {r N : ℕ} (R11 : Matrix (Fin r) (Fin r) ℝ)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N) :
    Matrix (Fin r) (Fin N) ℝ :=
  (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (R11⁻¹ * R12)).submatrix id e.symm

/-- Definitional formula for `qrInterpCoeff`. -/
theorem qrInterpCoeff_def {r N : ℕ} (R11 : Matrix (Fin r) (Fin r) ℝ)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N) :
    qrInterpCoeff R11 R12 e =
      (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (R11⁻¹ * R12)).submatrix id e.symm := rfl

/-- Entrywise evaluation of `qrInterpCoeff`. -/
@[simp, grind =]
theorem qrInterpCoeff_apply {r N : ℕ} (R11 : Matrix (Fin r) (Fin r) ℝ)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (i : Fin r) (j : Fin N) :
    qrInterpCoeff R11 R12 e i j =
      Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (R11⁻¹ * R12) i (e.symm j) := rfl

/-- Restriction of `qrInterpCoeff R11 R12 e` to the basis column map `e ∘ Sum.inl` yields the
`r × r` identity matrix. -/
@[simp, grind =]
theorem qrInterpCoeff_submatrix_inl {r N : ℕ} (R11 : Matrix (Fin r) (Fin r) ℝ)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N) :
    (qrInterpCoeff R11 R12 e).submatrix id (e ∘ Sum.inl) = 1 := by
  ext i j; simp

/-- When `R11` is invertible (`IsUnit R11`), multiplying `qrSkeleton Q_L R11` by
`qrInterpCoeff R11 R12 e` recovers `(Q_L * Matrix.fromCols R11 R12).submatrix id e.symm`. -/
theorem qrSkeleton_mul_qrInterpCoeff {mL : Type*} {r N : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    {R11 : Matrix (Fin r) (Fin r) ℝ} (hR11 : IsUnit R11)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N) :
    qrSkeleton Q_L R11 * qrInterpCoeff R11 R12 e =
      (Q_L * Matrix.fromCols R11 R12).submatrix id e.symm := by
  have hdet : IsUnit R11.det := (Matrix.isUnit_iff_isUnit_det R11).mp hR11
  change ((Q_L * R11) * Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (R11⁻¹ * R12)).submatrix
      id e.symm = (Q_L * Matrix.fromCols R11 R12).submatrix id e.symm
  rw [Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_assoc Q_L R11,
    ← Matrix.mul_assoc R11 R11⁻¹ R12, Matrix.mul_nonsing_inv R11 hdet, Matrix.one_mul,
    Matrix.mul_fromCols]

/-- For `L = (Q_L * Matrix.fromCols R11 R12).submatrix id e.symm`, the QR skeleton `Q_L * R11`
coincides with the extracted column skeleton `skeletonMatrix L (e ∘ Sum.inl)`. -/
theorem qrSkeleton_eq_skeletonMatrix {mL : Type*} {r N : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    (R11 : Matrix (Fin r) (Fin r) ℝ) (R12 : Matrix (Fin r) (Fin (N - r)) ℝ)
    (e : Fin r ⊕ Fin (N - r) ≃ Fin N) {L : Matrix mL (Fin N) ℝ}
    (hL : L = (Q_L * Matrix.fromCols R11 R12).submatrix id e.symm) :
    qrSkeleton Q_L R11 = skeletonMatrix L (e ∘ Sum.inl) := by
  subst hL
  ext i j
  simp [Matrix.mul_fromCols, Matrix.mul_apply]

/-- Exact interpolative decomposition identity for a partitioned QR factorization
`L = (Q_L * Matrix.fromCols R11 R12).submatrix id e.symm` with invertible `R11`. -/
theorem idApprox_eq_of_qr_partition {mL : Type*} {r N : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    {R11 : Matrix (Fin r) (Fin r) ℝ} (hR11 : IsUnit R11)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N)
    {L : Matrix mL (Fin N) ℝ}
    (hL : L = (Q_L * Matrix.fromCols R11 R12).submatrix id e.symm) :
    idApprox L (e ∘ Sum.inl) (qrInterpCoeff R11 R12 e) = L := by
  rw [idApprox_def, ← qrSkeleton_eq_skeletonMatrix Q_L R11 R12 e hL,
    qrSkeleton_mul_qrInterpCoeff Q_L hR11 R12 e, ← hL]

/-- Column-partition equivalence `Fin r ⊕ Fin (N - r) ≃ Fin N` induced by `hr : r ≤ N` and a column
pivot permutation `π : Equiv.Perm (Fin N)`, mapping `Sum.inl j` to `π (Fin.castLE hr j)`. -/
@[expose, nolint defsWithUnderscore]
def qrColEquiv {r N : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin N)) :
    Fin r ⊕ Fin (N - r) ≃ Fin N :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).trans π

/-- Definitional formula for `qrColEquiv`. -/
theorem qrColEquiv_def {r N : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin N)) :
    qrColEquiv hr π = (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).trans π := rfl

/-- On the first `r` summands, `qrColEquiv hr π` agrees with the basis index map
`j ↦ π (Fin.castLE hr j)`. -/
@[simp, grind =]
theorem qrColEquiv_inl {r N : ℕ} (hr : r ≤ N) (π : Equiv.Perm (Fin N)) (j : Fin r) :
    qrColEquiv hr π (Sum.inl j) = π (Fin.castLE hr j) := by
  simp only [qrColEquiv, Equiv.trans_apply]
  congr 1

/-- Column-pivoted QR factorization identity: if `L * permColMatrix π` equals the `Fin N`-reindexed
product `Q_L * [R11 | R12]` with `IsUnit R11`, then `L` is reconstructed without error from the
pivoted basis columns `j ↦ π (Fin.castLE hr j)` via `[1 | R11⁻¹ * R12] * (permColMatrix π)ᵀ`. -/
theorem idApprox_eq_of_colPivotedQR {mL : Type*} {r N : ℕ} (hr : r ≤ N)
    (π : Equiv.Perm (Fin N)) (Q_L : Matrix mL (Fin r) ℝ) {R11 : Matrix (Fin r) (Fin r) ℝ}
    (hR11 : IsUnit R11) (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) {L : Matrix mL (Fin N) ℝ}
    (hLP : L * permColMatrix π =
      (Q_L * Matrix.fromCols R11 R12).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm) :
    idApprox L (fun j : Fin r ↦ π (Fin.castLE hr j))
      (qrInterpCoeff R11 R12 (qrColEquiv hr π)) = L ∧
    qrInterpCoeff R11 R12 (qrColEquiv hr π) =
      (Matrix.fromCols (1 : Matrix (Fin r) (Fin r) ℝ) (R11⁻¹ * R12)).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm * (permColMatrix π)ᵀ := by
  have hL : L = (Q_L * Matrix.fromCols R11 R12).submatrix id (qrColEquiv hr π).symm := by
    have hmul := congrArg (· * (permColMatrix π)ᵀ) hLP
    rw [Matrix.mul_assoc, permColMatrix_mul_transpose, Matrix.mul_one,
      mul_transpose_permColMatrix] at hmul
    exact hmul
  have hinl : (qrColEquiv hr π ∘ Sum.inl) = fun j : Fin r ↦ π (Fin.castLE hr j) := by
    ext j; simp
  refine ⟨hinl ▸ idApprox_eq_of_qr_partition Q_L hR11 R12 (qrColEquiv hr π) hL, ?_⟩
  rw [mul_transpose_permColMatrix]
  rfl

private lemma frobenius_norm_submatrix_id {m n n' : Type*} [Fintype m] [Fintype n]
    [Fintype n'] (M : Matrix m n ℝ) (e : n' ≃ n) :
    ‖M.submatrix id e‖ = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Matrix.submatrix_apply] using Equiv.sum_comp e (fun j ↦ ‖M i j‖ ^ (2 : ℝ))

/-- Right multiplication by a column permutation matrix preserves the Frobenius norm:
`‖A * permColMatrix π‖_F = ‖A‖_F`. -/
theorem frobenius_norm_mul_permColMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (π : Equiv.Perm n) :
    ‖A * permColMatrix π‖ = ‖A‖ := by
  rw [mul_permColMatrix]
  exact frobenius_norm_submatrix_id A π

/-- For an approximate partitioned QR factorization
`L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id e.symm` whose residual `E` vanishes on the
first `r` columns (`∀ i (j : Fin r), E i (Sum.inl j) = 0`), the QR skeleton `Q_L * R11` coincides
with the extracted column skeleton `skeletonMatrix L (e ∘ Sum.inl)`. -/
theorem qrSkeleton_eq_skeletonMatrix_add {mL : Type*} {r N : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    (R11 : Matrix (Fin r) (Fin r) ℝ) (R12 : Matrix (Fin r) (Fin (N - r)) ℝ)
    (E : Matrix mL (Fin r ⊕ Fin (N - r)) ℝ) (e : Fin r ⊕ Fin (N - r) ≃ Fin N)
    (hE : ∀ i (j : Fin r), E i (Sum.inl j) = 0) {L : Matrix mL (Fin N) ℝ}
    (hL : L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id e.symm) :
    qrSkeleton Q_L R11 = skeletonMatrix L (e ∘ Sum.inl) := by
  subst hL
  ext i j
  simp [Matrix.mul_fromCols, Matrix.mul_apply, hE i j]

/-- Residual identity for an approximate partitioned QR factorization
`L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id e.symm` with invertible `R11` and vanishing
leading residual `∀ i (j : Fin r), E i (Sum.inl j) = 0`:
`L - idApprox L (e ∘ Sum.inl) (qrInterpCoeff R11 R12 e) = E.submatrix id e.symm`. -/
theorem sub_idApprox_qr_partition_eq {mL : Type*} {r N : ℕ} (Q_L : Matrix mL (Fin r) ℝ)
    {R11 : Matrix (Fin r) (Fin r) ℝ} (hR11 : IsUnit R11)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (E : Matrix mL (Fin r ⊕ Fin (N - r)) ℝ)
    (e : Fin r ⊕ Fin (N - r) ≃ Fin N) (hE : ∀ i (j : Fin r), E i (Sum.inl j) = 0)
    {L : Matrix mL (Fin N) ℝ}
    (hL : L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id e.symm) :
    L - idApprox L (e ∘ Sum.inl) (qrInterpCoeff R11 R12 e) = E.submatrix id e.symm := by
  rw [idApprox_def, ← qrSkeleton_eq_skeletonMatrix_add Q_L R11 R12 E e hE hL,
    qrSkeleton_mul_qrInterpCoeff Q_L hR11 R12 e, hL]
  exact add_sub_cancel_left _ _

/-- Frobenius residual identity for an approximate partitioned QR factorization
`L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id e.symm` with invertible `R11` and vanishing
leading residual `∀ i (j : Fin r), E i (Sum.inl j) = 0`:
`‖L - idApprox L (e ∘ Sum.inl) (qrInterpCoeff R11 R12 e)‖_F = ‖E‖_F`. -/
theorem frobenius_sub_idApprox_qr_partition_eq {mL : Type*} [Fintype mL] {r N : ℕ}
    (Q_L : Matrix mL (Fin r) ℝ) {R11 : Matrix (Fin r) (Fin r) ℝ} (hR11 : IsUnit R11)
    (R12 : Matrix (Fin r) (Fin (N - r)) ℝ) (E : Matrix mL (Fin r ⊕ Fin (N - r)) ℝ)
    (e : Fin r ⊕ Fin (N - r) ≃ Fin N) (hE : ∀ i (j : Fin r), E i (Sum.inl j) = 0)
    {L : Matrix mL (Fin N) ℝ}
    (hL : L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id e.symm) :
    ‖L - idApprox L (e ∘ Sum.inl) (qrInterpCoeff R11 R12 e)‖ = ‖E‖ := by
  rw [sub_idApprox_qr_partition_eq Q_L hR11 R12 E e hE hL]
  exact frobenius_norm_submatrix_id E e.symm

/-- Approximate column-pivoted QR Frobenius residual identity (`L * P ≈ Q_L * [R11 | R12]`):
if `L * permColMatrix π = (Q_L * [R11 | R12] + E).submatrix id e₀.symm` with `IsUnit R11` and
`∀ i (j : Fin r), E i (Sum.inl j) = 0`, then the single-fidelity ID reconstruction on the pivoted
basis columns `j ↦ π (Fin.castLE hr j)` satisfies `‖L - L_r * C_L‖_F = ‖E‖_F`. -/
theorem frobenius_sub_idApprox_colPivotedQR_eq {mL : Type*} [Fintype mL] {r N : ℕ} (hr : r ≤ N)
    (π : Equiv.Perm (Fin N)) (Q_L : Matrix mL (Fin r) ℝ) {R11 : Matrix (Fin r) (Fin r) ℝ}
    (hR11 : IsUnit R11) (R12 : Matrix (Fin r) (Fin (N - r)) ℝ)
    (E : Matrix mL (Fin r ⊕ Fin (N - r)) ℝ) (hE : ∀ i (j : Fin r), E i (Sum.inl j) = 0)
    {L : Matrix mL (Fin N) ℝ}
    (hLP : L * permColMatrix π =
      (Q_L * Matrix.fromCols R11 R12 + E).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm) :
    ‖L - idApprox L (fun j : Fin r ↦ π (Fin.castLE hr j))
      (qrInterpCoeff R11 R12 (qrColEquiv hr π))‖ = ‖E‖ := by
  have hL : L = (Q_L * Matrix.fromCols R11 R12 + E).submatrix id (qrColEquiv hr π).symm := by
    have hmul := congrArg (· * (permColMatrix π)ᵀ) hLP
    rw [Matrix.mul_assoc, permColMatrix_mul_transpose, Matrix.mul_one,
      mul_transpose_permColMatrix] at hmul
    exact hmul
  have hinl : (qrColEquiv hr π ∘ Sum.inl) = fun j : Fin r ↦ π (Fin.castLE hr j) := by
    ext j; simp
  exact hinl ▸ frobenius_sub_idApprox_qr_partition_eq Q_L hR11 R12 E (qrColEquiv hr π) hE hL

end ColumnPivotedQR

end Papers.arxiv_2509_12243
