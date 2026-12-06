module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04698.Basic

/-!
# Double-Cone Truncation Operators, Vectorization, Diagonal Scaling, and QX Perturbation Operators

This module develops the double-cone ("bowtie" / "`X`"-type) matrix truncation operators,
compressed double-cone vectorization, positive centrosymmetric diagonal scalings, and Kronecker
matrix-vector perturbation operators used in the perturbation and conditioning analysis of the
`QX` decomposition for centrosymmetric matrices.

## Main declarations

- **Triangular and double-cone truncation operators**:
  - `upPart`, `utPart`, `lowPart`: standard upper-half (halved diagonal),
    upper-triangular, and complementary lower-half operators on `Matrix (Fin p) (Fin p) ℝ`.
  - `upx`, `utx`, `lowx`: double-cone truncation operators with respect to
    `coneDepth`, preserving centrosymmetry, double-cone structure, and `X`-matrix structure,
    with exact recovery `IsXMatrix.upx_add_transpose`, symmetric splitting
    `Matrix.IsSymm.upx_add_transpose`, and Frobenius norm bounds `frobNorm_upx_le`,
    `frobNorm_upx_le_of_isSymm`, and `frobNorm_upx_add_transpose_le`.
- **Double-cone vectorization and operator matrices**:
  - `DoubleConeIdx`, `card_doubleConeIdx_even`: index subtype of double-cone
    positions (`Fintype.card (DoubleConeIdx (2 * l)) = 2 * l * (2 * l + 2) / 2`).
  - `xvec`, `xvecRightInv`: double-cone vectorization and its canonical zero-padded
    right inverse, isometric between `EuclideanSpace ℝ (DoubleConeIdx n)` and `frobNorm`
    (and between `ℓ_∞` and `Matrix.maxNorm`) on double-cone matrices.
  - `xvecMatrix`, `upxMatrix`, `utxMatrix`: explicit matrix representations of
    `xvec`, `upx`, and `utx` on `Matrix.vec`, with `xvecMatrix n * (xvecMatrix n)ᵀ = 1`,
    `(xvecMatrix n)ᵀ * xvecMatrix n = utxMatrix n`, and spectral norm bounds `≤ 1`.
- **Positive centrosymmetric diagonal scalings and Frobenius commutator bounds**:
  - `CentroPosDiag`, `CentroPosDiag.toMatrix`,
    `CentroPosDiag.centroDiagSpread`: positive centrosymmetric diagonal matrices
    `D_n ∈ 𝔻_n` and their cone-depth ratio spread `ς_{D_n}`.
  - `upx_mul_centroPosDiag`, `centroPosDiag_mul_upx`,
    `lowx_mul_centroPosDiag`, `centroPosDiag_mul_lowx`,
    `frobNorm_upx_add_inv_mul_upx_transpose_mul_le`,
    `frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le`,
    `erratum_lem1_lowx_counterexample`: diagonal equivariance of `upx`/`lowx`, scaled
    Frobenius bounds, and `4 × 4` counterexample to the unscaled typo in Equation `(1.12)`.
- **Kronecker perturbation operators for the `QX` factorization**:
  - `qxGX`, `qxHX`, `qxGQ`, `qxGQPaper`, `qxPsi`: explicit
    linear and nonlinear perturbation operators and their matrix-action identities
    `qxGX_mulVec_vec`, `qxHX_mulVec_vec`, `qxGQ_mulVec_vec`,
    `qxPsi_eq_upx_mul`, and `isXMatrix_qxPsi`.

## Source correspondence

- `arXiv:2502.04698v1`, Section 1 (Introduction, pp. 2–4):
  - Standard and double-cone truncation operators `up`, `ut`, `low`, `upx`, `utx`, `lowx`, and
    `xvec` (`τ_1 = n(n + 2)/2` for `n = 2l`): `upPart`, `utPart`, `lowPart`,
    `upx`, `utx`, `lowx`, `DoubleConeIdx`,
    `card_doubleConeIdx_even`, `xvec`, `xvecRightInv`.
  - Equation `(1.4)`: `xvecMatrix_mulVec_vec`, `upxMatrix_mulVec_vec`,
    `utxMatrix_mulVec_vec`.
  - Equations `(1.5)`–`(1.7)`: `frobNorm_upx_le`, `frobNorm_upx_le_of_isSymm`,
    `frobNorm_upx_add_transpose_le`.
  - Equation `(1.8)`: `xvecMatrix_mul_transpose`, `transpose_xvecMatrix_mul`.
  - Lemma 1.1 (Equations `(1.9)`–`(1.12)`): `CentroPosDiag`,
    `CentroPosDiag.centroDiagSpread`, `upx_mul_centroPosDiag`,
    `centroPosDiag_mul_upx`, `lowx_mul_centroPosDiag`,
    `centroPosDiag_mul_lowx`, `frobNorm_upx_add_inv_mul_upx_transpose_mul_le`,
    `frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le`.
- `arXiv:2502.04698v1`, Section 2.1 (lines 329, 393) and Section 2.2 (lines 453–455, 500–507, 556):
  - Structural identities `upx (Z + Zᵀ) = Z` and `C - upx (C + Cᵀ) = lowx C - (lowx C)ᵀ`:
    `IsXMatrix.upx_add_transpose`, `sub_upx_add_transpose`.
  - Operator matrices `G_X`, `H_X`, `G_Q`, and fixed-point map `Ψ`: `qxGX`, `qxHX`,
    `qxGQ`, `qxGQPaper`, `qxPsi`, `qxGX_mulVec_vec`,
    `qxHX_mulVec_vec`, `qxGQ_mulVec_vec`, `qxPsi_eq_upx_mul`,
    `isXMatrix_qxPsi`.

## Formalization Notes

- **Lemma 1.1, Equation `(1.12)` (`arXiv:2502.04698v1`, Section 1, p. 4, lines 224–228)**:
  Equation `(1.12)` is printed as `‖D_n lowx(A) - D_n⁻¹ lowx(Aᵀ) D_n‖_F ≤ √2 ς_{D_n} ‖A‖_F`,
  omitting the right factor `D_n⁻¹` on the first term (which breaks scaling homogeneity in `D_n`)
  and writing `lowx(Aᵀ)` in place of `upx(Aᵀ) = lowx(A)ᵀ`. For `n = 4`, `D_4 = 10 I_4` (where
  `ς_{D_4} = 1` under both the cone-depth spread `coneDepth α < coneDepth β` and the full index
  spread `1 ≤ α < β ≤ n`), and centrosymmetric `A` with `A 1 0 = A 2 3 = 1` and `0` elsewhere, the
  printed left-hand side exceeds `10` whereas `√2 ς_{D_4} ‖A‖_F = 2`; see
  `erratum_lem1_lowx_counterexample`. The similarity-scaled skew-symmetric form actually
  invoked at line 398 (`‖D_n lowx(A) D_n⁻¹ - (D_n lowx(A) D_n⁻¹)ᵀ‖_F ≤ √2 ς_{D_n} ‖A‖_F`,
  equivalently `D_n lowx(A) D_n⁻¹ - D_n⁻¹ upx(Aᵀ) D_n`) holds for every `D_n ∈ 𝔻_n` and
  centrosymmetric `A`; see `frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le`.
- **Section 2.2 Remark, line 556 (`arXiv:2502.04698v1`, p. 10)**:
  The display for `G_Q` writes `(Xᵀ ⊗ I_m)` for the leading Kronecker term obtained by vectorizing
  `ΔA X⁻¹` in Equation `(2.34)`, whereas Equation `(1.13)` (`vec(ΔA X⁻¹) = (X⁻ᵀ ⊗ I_m) vec(ΔA)`)
  and Equation `(2.35)` require `(X⁻ᵀ ⊗ I_m)`. Both the mathematically intended operator
  `qxGQ` and the literally printed variant `qxGQPaper` are provided.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix

open scoped Kronecker

/-! ### 1. Standard and double-cone truncation operators -/

section StandardTruncation

/-- Standard upper-half truncation operator `up(C)` on `Matrix (Fin p) (Fin p) ℝ`, keeping strict
upper-triangular entries (`i < j`), halving main-diagonal entries (`i = j`), and zeroing strict
lower-triangular entries (`j < i`). -/
noncomputable def upPart {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i < j then C i j else if i = j then (2 : ℝ)⁻¹ * C i j else 0
/-- Definitional expansion of `upPart`. -/
theorem upPart_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    upPart C =
      Matrix.of fun i j ↦ if i < j then C i j else if i = j then (2 : ℝ)⁻¹ * C i j else 0 := by rfl
@[simp, grind =] theorem upPart_apply {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    upPart C i j = if i < j then C i j else if i = j then (2 : ℝ)⁻¹ * C i j else 0 := by rfl

/-- Standard upper-triangular truncation operator `ut(C)` on `Matrix (Fin p) (Fin p) ℝ`, keeping
entries with `i ≤ j` and zeroing entries with `j < i`. -/
def utPart {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then C i j else 0
/-- Definitional expansion of `utPart`. -/
theorem utPart_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    utPart C = Matrix.of fun i j ↦ if i ≤ j then C i j else 0 := by rfl
@[simp, grind =] theorem utPart_apply {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    utPart C i j = if i ≤ j then C i j else 0 := by rfl

/-- Complementary lower-half truncation operator `low(C) = C - up(C)` on
`Matrix (Fin p) (Fin p) ℝ`. -/
noncomputable def lowPart {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  C - upPart C
/-- Definitional expansion of `lowPart`. -/
theorem lowPart_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) : lowPart C = C - upPart C := by rfl
@[simp, grind =] theorem lowPart_apply {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    lowPart C i j = if j < i then C i j else if i = j then (2 : ℝ)⁻¹ * C i j else 0 := by
  rw [lowPart_def, Matrix.sub_apply, upPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, not_lt.mpr hij.le]
  · simp; ring
  · simp [hji, hji.ne', not_lt.mpr hji.le]

@[simp, grind =] theorem upPart_zero {p : ℕ} : upPart (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  ext i j; simp
/-- `upPart` preserves matrix addition. -/
theorem upPart_add {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    upPart (A + B) = upPart A + upPart B := by
  ext i j; simp only [upPart_apply, Matrix.add_apply]; split_ifs <;> ring
@[simp, grind =] theorem upPart_neg {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    upPart (-C) = -upPart C := by
  ext i j; simp only [upPart_apply, Matrix.neg_apply]; split_ifs <;> ring
/-- `upPart` preserves matrix subtraction. -/
theorem upPart_sub {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    upPart (A - B) = upPart A - upPart B := by
  rw [sub_eq_add_neg, upPart_add, upPart_neg, sub_eq_add_neg]
@[simp, grind =] theorem upPart_smul {p : ℕ} (c : ℝ) (C : Matrix (Fin p) (Fin p) ℝ) :
    upPart (c • C) = c • upPart C := by
  ext i j; simp only [upPart_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp, grind =] theorem utPart_zero {p : ℕ} : utPart (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  ext i j; simp
/-- `utPart` preserves matrix addition. -/
theorem utPart_add {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    utPart (A + B) = utPart A + utPart B := by
  ext i j; simp only [utPart_apply, Matrix.add_apply]; split_ifs <;> ring
@[simp, grind =] theorem utPart_neg {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    utPart (-C) = -utPart C := by
  ext i j; simp only [utPart_apply, Matrix.neg_apply]; split_ifs <;> ring
/-- `utPart` preserves matrix subtraction. -/
theorem utPart_sub {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    utPart (A - B) = utPart A - utPart B := by
  rw [sub_eq_add_neg, utPart_add, utPart_neg, sub_eq_add_neg]
@[simp, grind =] theorem utPart_smul {p : ℕ} (c : ℝ) (C : Matrix (Fin p) (Fin p) ℝ) :
    utPart (c • C) = c • utPart C := by
  ext i j; simp only [utPart_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp, grind =] theorem lowPart_zero {p : ℕ} : lowPart (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  rw [lowPart_def, upPart_zero, sub_zero]
/-- `lowPart` preserves matrix addition. -/
theorem lowPart_add {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    lowPart (A + B) = lowPart A + lowPart B := by
  rw [lowPart_def, lowPart_def, lowPart_def, upPart_add]; abel
@[simp, grind =] theorem lowPart_neg {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    lowPart (-C) = -lowPart C := by rw [lowPart_def, lowPart_def, upPart_neg]; abel
/-- `lowPart` preserves matrix subtraction. -/
theorem lowPart_sub {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    lowPart (A - B) = lowPart A - lowPart B := by
  rw [sub_eq_add_neg, lowPart_add, lowPart_neg, sub_eq_add_neg]
@[simp, grind =] theorem lowPart_smul {p : ℕ} (c : ℝ) (C : Matrix (Fin p) (Fin p) ℝ) :
    lowPart (c • C) = c • lowPart C := by rw [lowPart_def, lowPart_def, upPart_smul, smul_sub]

@[simp, grind =] theorem upPart_add_lowPart {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    upPart C + lowPart C = C := by rw [lowPart_def, add_sub_cancel]
/-- Transpose duality `lowPart C = (upPart Cᵀ)ᵀ`. -/
theorem lowPart_eq_upPart_transpose_transpose {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    lowPart C = (upPart Cᵀ)ᵀ := by ext i j; simp [eq_comm]
@[simp, grind =] theorem transpose_lowPart {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    (lowPart C)ᵀ = upPart Cᵀ := by
  rw [lowPart_eq_upPart_transpose_transpose, transpose_transpose]
/-- Skew-part identity `C - upPart (C + Cᵀ) = lowPart C - (lowPart C)ᵀ`. -/
theorem sub_upPart_add_transpose {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) :
    C - upPart (C + Cᵀ) = lowPart C - (lowPart C)ᵀ := by
  rw [upPart_add, ← transpose_lowPart, sub_add_eq_sub_sub, ← lowPart_def]

end StandardTruncation

section DoubleConeTruncation

/-- Double-cone upper-half operator `upx(C)` on `Matrix (Fin n) (Fin n) ℝ`, keeping strictly deeper
column entries (`coneDepth i < coneDepth j`), halving equal-depth cone-diagonal entries
(`coneDepth i = coneDepth j`), and zeroing entries outside the double cone
(`coneDepth j < coneDepth i`). -/
noncomputable def upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if coneDepth i < coneDepth j then C i j
    else if coneDepth i = coneDepth j then (2 : ℝ)⁻¹ * C i j else 0
/-- Definitional expansion of `upx`. -/
theorem upx_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    upx C = Matrix.of fun i j ↦
      if coneDepth i < coneDepth j then C i j
      else if coneDepth i = coneDepth j then (2 : ℝ)⁻¹ * C i j else 0 := by rfl
@[simp, grind =] theorem upx_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    upx C i j =
      if coneDepth i < coneDepth j then C i j
      else if coneDepth i = coneDepth j then (2 : ℝ)⁻¹ * C i j else 0 := by rfl

/-- Double-cone truncation operator `utx(C)` on `Matrix (Fin n) (Fin n) ℝ`, projecting onto the
double-cone support `coneDepth i ≤ coneDepth j`. -/
def utx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if coneDepth i ≤ coneDepth j then C i j else 0
/-- Definitional expansion of `utx`. -/
theorem utx_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    utx C = Matrix.of fun i j ↦ if coneDepth i ≤ coneDepth j then C i j else 0 := by rfl
@[simp, grind =] theorem utx_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    utx C i j = if coneDepth i ≤ coneDepth j then C i j else 0 := by rfl

/-- Complementary double-cone lower operator `lowx(C) = C - upx(C)` on
`Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def lowx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  C - upx C
/-- Definitional expansion of `lowx`. -/
theorem lowx_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : lowx C = C - upx C := by rfl
@[simp, grind =] theorem lowx_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lowx C i j =
      if coneDepth j < coneDepth i then C i j
      else if coneDepth i = coneDepth j then (2 : ℝ)⁻¹ * C i j else 0 := by
  rw [lowx_def, Matrix.sub_apply, upx_apply]
  rcases lt_trichotomy (coneDepth i) (coneDepth j) with hij | heq | hji
  · simp [hij, hij.ne, not_lt.mpr hij.le]
  · simp [heq]; ring
  · simp [hji, hji.ne', not_lt.mpr hji.le]

@[simp, grind =] theorem upx_zero {n : ℕ} : upx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp
/-- `upx` preserves matrix addition. -/
theorem upx_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : upx (A + B) = upx A + upx B := by
  ext i j; simp only [upx_apply, Matrix.add_apply]; split_ifs <;> ring
@[simp, grind =] theorem upx_neg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : upx (-C) = -upx C := by
  ext i j; simp only [upx_apply, Matrix.neg_apply]; split_ifs <;> ring
/-- `upx` preserves matrix subtraction. -/
theorem upx_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : upx (A - B) = upx A - upx B := by
  rw [sub_eq_add_neg, upx_add, upx_neg, sub_eq_add_neg]
@[simp, grind =] theorem upx_smul {n : ℕ} (c : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    upx (c • C) = c • upx C := by
  ext i j; simp only [upx_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp, grind =] theorem utx_zero {n : ℕ} : utx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp
/-- `utx` preserves matrix addition. -/
theorem utx_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : utx (A + B) = utx A + utx B := by
  ext i j; simp only [utx_apply, Matrix.add_apply]; split_ifs <;> ring
@[simp, grind =] theorem utx_neg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : utx (-C) = -utx C := by
  ext i j; simp only [utx_apply, Matrix.neg_apply]; split_ifs <;> ring
/-- `utx` preserves matrix subtraction. -/
theorem utx_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : utx (A - B) = utx A - utx B := by
  rw [sub_eq_add_neg, utx_add, utx_neg, sub_eq_add_neg]
@[simp, grind =] theorem utx_smul {n : ℕ} (c : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    utx (c • C) = c • utx C := by
  ext i j; simp only [utx_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp, grind =] theorem lowx_zero {n : ℕ} : lowx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [lowx_def, upx_zero, sub_zero]
/-- `lowx` preserves matrix addition. -/
theorem lowx_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : lowx (A + B) = lowx A + lowx B := by
  rw [lowx_def, lowx_def, lowx_def, upx_add]; abel
@[simp, grind =] theorem lowx_neg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    lowx (-C) = -lowx C := by rw [lowx_def, lowx_def, upx_neg]; abel
/-- `lowx` preserves matrix subtraction. -/
theorem lowx_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : lowx (A - B) = lowx A - lowx B := by
  rw [sub_eq_add_neg, lowx_add, lowx_neg, sub_eq_add_neg]
@[simp, grind =] theorem lowx_smul {n : ℕ} (c : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    lowx (c • C) = c • lowx C := by rw [lowx_def, lowx_def, upx_smul, smul_sub]

@[simp, grind =] theorem upx_add_lowx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    upx C + lowx C = C := by rw [lowx_def, add_sub_cancel]
/-- Transpose duality `lowx C = (upx Cᵀ)ᵀ`. -/
theorem lowx_eq_upx_transpose_transpose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    lowx C = (upx Cᵀ)ᵀ := by ext i j; simp [eq_comm]
@[simp, grind =] theorem transpose_lowx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (lowx C)ᵀ = upx Cᵀ := by rw [lowx_eq_upx_transpose_transpose, transpose_transpose]
/-- Transposing `upx C` yields `lowx Cᵀ`. -/
theorem transpose_upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : (upx C)ᵀ = lowx Cᵀ := by
  rw [lowx_eq_upx_transpose_transpose, transpose_transpose]
/-- Fundamental skew-part identity `C - upx (C + Cᵀ) = lowx C - (lowx C)ᵀ`. -/
theorem sub_upx_add_transpose {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    C - upx (C + Cᵀ) = lowx C - (lowx C)ᵀ := by
  rw [upx_add, ← transpose_lowx, sub_add_eq_sub_sub, ← lowx_def]

/-- Every matrix in the image of `upx` is double-cone. -/
theorem isDoubleCone_upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : IsDoubleCone (upx C) :=
  (isDoubleCone_def _).mpr fun _ _ hij ↦ by simp [not_lt.mpr hij.le, hij.ne']
/-- Every matrix in the image of `utx` is double-cone. -/
theorem isDoubleCone_utx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : IsDoubleCone (utx C) :=
  (isDoubleCone_def _).mpr fun _ _ hij ↦ by simp [not_le.mpr hij]
/-- `utx` fixes every double-cone matrix (`IsDoubleCone C → utx C = C`). -/
theorem IsDoubleCone.utx_eq_self {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsDoubleCone C) :
    utx C = C := by
  ext i j; by_cases hij : coneDepth i ≤ coneDepth j
  · simp [hij]
  · simp [hij, ((isDoubleCone_def C).mp hC i j (not_le.mp hij)).symm]
@[simp, grind =] theorem utx_utx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : utx (utx C) = utx C :=
  (isDoubleCone_utx C).utx_eq_self
@[simp, grind =] theorem utx_upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : utx (upx C) = upx C :=
  (isDoubleCone_upx C).utx_eq_self

/-- `upx` preserves centrosymmetry. -/
theorem IsCentrosymmetric.upx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCentrosymmetric C) :
    IsCentrosymmetric (upx C) := by
  rw [isCentrosymmetric_iff_apply] at hC ⊢; intro i j; simp [hC i j]
/-- `utx` preserves centrosymmetry. -/
theorem IsCentrosymmetric.utx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCentrosymmetric C) :
    IsCentrosymmetric (utx C) := by
  rw [isCentrosymmetric_iff_apply] at hC ⊢; intro i j; simp [hC i j]
/-- `lowx` preserves centrosymmetry. -/
theorem IsCentrosymmetric.lowx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsCentrosymmetric C) :
    IsCentrosymmetric (lowx C) := hC.sub hC.upx
/-- Applying `upx` to a centrosymmetric matrix produces an `X`-type matrix. -/
theorem IsCentrosymmetric.isXMatrix_upx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCentrosymmetric C) : IsXMatrix (Papers.arxiv_2502_04698.upx C) :=
  (isXMatrix_def _).mpr ⟨hC.upx, isDoubleCone_upx C⟩
/-- Applying `utx` to a centrosymmetric matrix produces an `X`-type matrix. -/
theorem IsCentrosymmetric.isXMatrix_utx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCentrosymmetric C) : IsXMatrix (Papers.arxiv_2502_04698.utx C) :=
  (isXMatrix_def _).mpr ⟨hC.utx, isDoubleCone_utx C⟩

/-- **Exact `X`-matrix recovery from its symmetrization**: for every `X`-type matrix
`Z : Matrix (Fin n) (Fin n) ℝ`, `upx (Z + Zᵀ) = Z`. -/
theorem IsXMatrix.upx_add_transpose {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : IsXMatrix Z) :
    upx (Z + Zᵀ) = Z := by
  ext i j; rw [upx_apply]; simp only [Matrix.add_apply, transpose_apply]
  rcases lt_trichotomy (coneDepth i) (coneDepth j) with hij | heq | hji
  · simp [hij, (isDoubleCone_def Z).mp hZ.isDoubleCone j i hij]
  · simp only [lt_irrefl, heq, ↓reduceIte]
    rcases (coneDepth_eq_iff i j).mp heq with rfl | rfl
    · ring
    · have hrev : Z j j.rev = Z j.rev j := by
        simpa only [Fin.rev_rev] using isCentrosymmetric_iff_apply.mp hZ.isCentrosymmetric j.rev j
      rw [hrev]; ring
  · simp [not_lt.mpr hji.le, hji.ne', ((isDoubleCone_def Z).mp hZ.isDoubleCone i j hji).symm]

/-- **Symmetric double-cone splitting**: for any symmetric matrix `S : Matrix (Fin n) (Fin n) ℝ`
(`S.IsSymm`), `upx S + (upx S)ᵀ = S`. -/
theorem IsSymm.upx_add_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    upx S + (upx S)ᵀ = S := by rw [transpose_upx, hS.eq, upx_add_lowx]

@[simp, grind =] theorem entryAbs_upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (upx C).entryAbs = upx C.entryAbs := by
  ext i j; simp only [entryAbs_apply, upx_apply]; split_ifs <;> simp [abs_mul]
@[simp, grind =] theorem entryAbs_utx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (utx C).entryAbs = utx C.entryAbs := by
  ext i j; by_cases hij : coneDepth i ≤ coneDepth j <;> simp [hij]
@[simp, grind =] theorem entryAbs_lowx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (lowx C).entryAbs = lowx C.entryAbs := by
  ext i j; simp only [entryAbs_apply, lowx_apply]; split_ifs <;> simp [abs_mul]

/-- Entrywise absolute value bound `|(upx C) i j| ≤ |C i j|`. -/
theorem entryAbs_upx_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (upx C).entryAbs i j ≤ C.entryAbs i j := by
  rw [entryAbs_upx, upx_apply]; split_ifs <;> linarith [C.entryAbs_nonneg i j]
/-- Entrywise absolute value bound `|(utx C) i j| ≤ |C i j|`. -/
theorem entryAbs_utx_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (utx C).entryAbs i j ≤ C.entryAbs i j := by
  rw [entryAbs_utx, utx_apply]; split_ifs <;> linarith [C.entryAbs_nonneg i j]
/-- Entrywise absolute value bound `|(lowx C) i j| ≤ |C i j|`. -/
theorem entryAbs_lowx_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (lowx C).entryAbs i j ≤ C.entryAbs i j := by
  rw [entryAbs_lowx, lowx_apply]; split_ifs <;> linarith [C.entryAbs_nonneg i j]

/-- `upx` preserves entrywise nonnegativity. -/
theorem upx_nonneg_of_entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ upx A i j := by
  rw [upx_apply]; split_ifs <;> linarith [hA i j]
/-- `utx` preserves entrywise nonnegativity. -/
theorem utx_nonneg_of_entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ utx A i j := by
  rw [utx_apply]; split_ifs <;> linarith [hA i j]
/-- `upx` is entrywise monotone. -/
theorem upx_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (i j : Fin n) : upx A i j ≤ upx B i j := by
  rw [upx_apply, upx_apply]; split_ifs <;> linarith [hAB i j]
/-- `utx` is entrywise monotone. -/
theorem utx_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (i j : Fin n) : utx A i j ≤ utx B i j := by
  rw [utx_apply, utx_apply]; split_ifs <;> linarith [hAB i j]
/-- `lowx` is entrywise monotone. -/
theorem lowx_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (i j : Fin n) : lowx A i j ≤ lowx B i j := by
  rw [lowx_apply, lowx_apply]; split_ifs <;> linarith [hAB i j]

/-- Frobenius norm contraction `(frobNorm (upx C)) ≤ frobNorm C` for `upx`. -/
theorem frobNorm_upx_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (upx C) ≤ frobNorm C :=
  (frobNorm_mono_of_entryAbs_le (entryAbs_upx_le C)).trans_eq (frobNorm_entryAbs C)
/-- Frobenius norm contraction `(frobNorm (utx C)) ≤ frobNorm C` for `utx`. -/
theorem frobNorm_utx_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (utx C) ≤ frobNorm C :=
  (frobNorm_mono_of_entryAbs_le (entryAbs_utx_le C)).trans_eq (frobNorm_entryAbs C)
/-- Frobenius norm contraction `(frobNorm (lowx C)) ≤ frobNorm C` for `lowx`. -/
theorem frobNorm_lowx_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (lowx C) ≤ frobNorm C :=
  (frobNorm_mono_of_entryAbs_le (entryAbs_lowx_le C)).trans_eq (frobNorm_entryAbs C)

/-- **Symmetric Frobenius norm bound for `upx`**: if `C : Matrix (Fin n) (Fin n) ℝ` is
symmetric (`C.IsSymm`), then `frobNorm (upx C) ≤ (1 / Real.sqrt 2) * frobNorm C`. -/
theorem frobNorm_upx_le_of_isSymm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) :
    frobNorm (upx C) ≤ (1 / Real.sqrt 2) * frobNorm C := by
  have hrhs : 0 ≤ (1 / Real.sqrt 2) * frobNorm C :=
    mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)) (frobNorm_nonneg C)
  refine (sq_le_sq₀ (frobNorm_nonneg (upx C)) hrhs).mp ?_
  have hhalf : (1 / Real.sqrt 2) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]
  rw [mul_pow, hhalf]
  have h2sum : 2 * frobNorm (upx C) ^ 2 ≤ frobNorm C ^ 2 := by
    have htr : frobNorm (upx C) ^ 2 + frobNorm (upx C)ᵀ ^ 2 = 2 * frobNorm (upx C) ^ 2 := by
      rw [frobNorm_transpose]; ring
    rw [← htr, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [transpose_apply, upx_apply, upx_apply]
    have hji_eq : C j i = C i j := by simpa only [transpose_apply] using congr_fun₂ hC.eq i j
    rcases lt_trichotomy (coneDepth i) (coneDepth j) with hij | heq | hji
    · simp [hij, not_lt.mpr hij.le, hij.ne']
    · simp only [heq, lt_irrefl, ↓reduceIte, hji_eq]; nlinarith [sq_nonneg (C i j)]
    · simp [hji, not_lt.mpr hji.le, hji.ne', hji_eq]
  linarith

/-- **Symmetrized Frobenius norm bound for `upx`**: for every `C : Matrix (Fin n) (Fin n) ℝ`,
`frobNorm (upx (C + Cᵀ)) ≤ Real.sqrt 2 * frobNorm C`. -/
theorem frobNorm_upx_add_transpose_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (upx (C + Cᵀ)) ≤ Real.sqrt 2 * frobNorm C := by
  have hsymm : (C + Cᵀ).IsSymm := by simp [IsSymm, add_comm]
  have h1 := frobNorm_upx_le_of_isSymm hsymm
  have h2 : frobNorm (C + Cᵀ) ≤ 2 * frobNorm C := by
    calc (frobNorm (C + Cᵀ)) ≤ frobNorm C + frobNorm Cᵀ := frobNorm_add_le C Cᵀ
      _ = 2 * frobNorm C := by rw [frobNorm_transpose]; ring
  have hsqrt : (1 / Real.sqrt 2) * (2 * frobNorm C) = Real.sqrt 2 * frobNorm C := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    calc (1 / Real.sqrt 2) * (2 * frobNorm C)
        = (1 / Real.sqrt 2) * ((Real.sqrt 2 * Real.sqrt 2) * frobNorm C) := by
            rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 * frobNorm C := by field_simp
  exact h1.trans
    ((mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (Real.sqrt_nonneg 2))).trans_eq hsqrt)

/-- Skew-symmetric Frobenius norm bound `(frobNorm (lowx C - (lowx C)ᵀ)) ≤ Real.sqrt 2 * frobNorm C`
for every `C : Matrix (Fin n) (Fin n) ℝ`. -/
theorem frobNorm_lowx_sub_transpose_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (lowx C - (lowx C)ᵀ) ≤ Real.sqrt 2 * frobNorm C := by
  have hrhs : 0 ≤ Real.sqrt 2 * frobNorm C := mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg C)
  refine (sq_le_sq₀ (frobNorm_nonneg (lowx C - (lowx C)ᵀ)) hrhs).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  have h2sum : 2 * frobNorm (lowx C - (lowx C)ᵀ) ^ 2 ≤ 4 * frobNorm C ^ 2 := by
    have htr : frobNorm (lowx C - (lowx C)ᵀ) ^ 2 + frobNorm ((lowx C - (lowx C)ᵀ)ᵀ) ^ 2 =
        2 * frobNorm (lowx C - (lowx C)ᵀ) ^ 2 := by rw [frobNorm_transpose]; ring
    have hCsum : 2 * (frobNorm C ^ 2 + frobNorm Cᵀ ^ 2) = 4 * frobNorm C ^ 2 := by
      rw [frobNorm_transpose]; ring
    rw [← htr, ← hCsum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum,
      frobNorm_sq_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.sub_apply, transpose_apply, lowx_apply]
    rcases lt_trichotomy (coneDepth i) (coneDepth j) with hij | heq | hji
    · simp only [hij, not_lt.mpr hij.le, hij.ne, ↓reduceIte]
      nlinarith [sq_nonneg (C i j)]
    · simp only [heq, lt_irrefl, ↓reduceIte]
      nlinarith [sq_nonneg (C i j + C j i), sq_nonneg (C i j), sq_nonneg (C j i)]
    · simp only [hji, not_lt.mpr hji.le, hji.ne, ↓reduceIte]
      nlinarith [sq_nonneg (C j i)]
  linarith

end DoubleConeTruncation

/-! ### 2. Double-cone vectorization `xvec`, right inverse, and operator matrices -/

section DoubleConeVectorization

/-- Subtype of column-major matrix index pairs `(j, i) : Fin n × Fin n` lying in the double-cone
support `coneDepth i ≤ coneDepth j` (where `ij.1 = j` is the column index and `ij.2 = i` is the row
index, matching `Matrix.vec`). -/
abbrev DoubleConeIdx (n : ℕ) : Type :=
  { ij : Fin n × Fin n // coneDepth ij.2 ≤ coneDepth ij.1 }

/-- For even dimension `n = 2 * l`, `DoubleConeIdx (2 * l)` has cardinality
`2 * l * (2 * l + 2) / 2` (matching `τ_1 = n(n + 2) / 2`). -/
theorem card_doubleConeIdx_even (l : ℕ) :
    Fintype.card (DoubleConeIdx (2 * l)) = 2 * l * (2 * l + 2) / 2 := by
  let A : Finset (Fin (2 * l) × Fin (2 * l)) :=
    Finset.univ.filter fun p ↦ coneDepth p.2 ≤ coneDepth p.1
  let B : Finset (Fin (2 * l) × Fin (2 * l)) :=
    Finset.univ.filter fun p ↦ coneDepth p.1 ≤ coneDepth p.2
  have hcardA : Fintype.card (DoubleConeIdx (2 * l)) = A.card := Fintype.card_subtype _
  have hBA : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩)
    · simpa [A, B] using hp
    · simpa [A, B] using hp
  have hunion : A ∪ B = Finset.univ := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total (coneDepth p.2) (coneDepth p.1)
  have hinter : (A ∩ B).card = 4 * l := by
    let D₁ : Finset (Fin (2 * l) × Fin (2 * l)) := Finset.univ.image fun j ↦ (j, j)
    let D₂ : Finset (Fin (2 * l) × Fin (2 * l)) := Finset.univ.image fun j ↦ (j, j.rev)
    have hrev_ne : ∀ j : Fin (2 * l), j ≠ j.rev := fun j hj ↦ by
      have hv : (j : ℕ) = (j.rev : ℕ) := congrArg Fin.val hj
      rw [Fin.val_rev] at hv
      have hjlt : (j : ℕ) < 2 * l := j.isLt
      omega
    have hAB_eq : A ∩ B = D₁ ∪ D₂ := by
      ext ⟨j, i⟩
      simp only [A, B, D₁, D₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      rw [← le_antisymm_iff, coneDepth_eq_iff]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨i, rfl, rfl⟩
        · exact Or.inr ⟨j, rfl, rfl⟩
      · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]; rintro ⟨j, i⟩ h₁ h₂
      simp only [D₁, D₂, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨k₁, hk₁j, hk₁i⟩; rcases h₂ with ⟨k₂, hk₂j, hk₂i⟩
      exact hrev_ne k₂ (hk₂j.trans (hk₁j.symm.trans (hk₁i.trans hk₂i.symm)))
    have hc₁ : D₁.card = 2 * l := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Finset.card_fin]
    have hc₂ : D₂.card = 2 * l := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Finset.card_fin]
    rw [hAB_eq, Finset.card_union_of_disjoint hdisj, hc₁, hc₂]; omega
  have htot := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, hBA, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [hcardA]
  have hmul : 2 * A.card = 2 * l * (2 * l + 2) := by nlinarith
  omega

/-- Compressed double-cone vectorization `xvec(C)` extracting entries `C i j` along
`DoubleConeIdx n` (`coneDepth i ≤ coneDepth j`). -/
def xvec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : DoubleConeIdx n → ℝ :=
  fun ij ↦ C ij.1.2 ij.1.1
/-- Definitional expansion of `xvec`. -/
theorem xvec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xvec C = fun ij ↦ C ij.1.2 ij.1.1 := by rfl
@[simp, grind =] theorem xvec_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (ij : DoubleConeIdx n) : xvec C ij = C ij.1.2 ij.1.1 := by rfl
@[simp, grind =] theorem xvec_zero {n : ℕ} : xvec (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by rfl
/-- `xvec` preserves matrix addition. -/
theorem xvec_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : xvec (A + B) = xvec A + xvec B := by
  rfl
@[simp, grind =] theorem xvec_neg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xvec (-C) = -xvec C := by rfl
/-- `xvec` preserves matrix subtraction. -/
theorem xvec_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : xvec (A - B) = xvec A - xvec B := by
  rfl
@[simp, grind =] theorem xvec_smul {n : ℕ} (c : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    xvec (c • C) = c • xvec C := by rfl
@[simp, grind =] theorem xvec_utx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xvec (utx C) = xvec C := by ext ij; simp [ij.2]

/-- Canonical zero-padded right inverse `xvec†` of `xvec`, placing `y ⟨(j, i), h⟩` at
`(i, j)` whenever `coneDepth i ≤ coneDepth j` and `0` outside the double cone. -/
def xvecRightInv {n : ℕ} (y : DoubleConeIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : coneDepth i ≤ coneDepth j then y ⟨(j, i), h⟩ else 0
/-- Definitional expansion of `xvecRightInv`. -/
theorem xvecRightInv_def {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    xvecRightInv y =
      Matrix.of fun i j ↦ if h : coneDepth i ≤ coneDepth j then y ⟨(j, i), h⟩ else 0 := by rfl
@[simp, grind =] theorem xvecRightInv_apply {n : ℕ} (y : DoubleConeIdx n → ℝ) (i j : Fin n) :
    xvecRightInv y i j = if h : coneDepth i ≤ coneDepth j then y ⟨(j, i), h⟩ else 0 := by rfl
@[simp, grind =] theorem xvecRightInv_zero {n : ℕ} :
    xvecRightInv (0 : DoubleConeIdx n → ℝ) = 0 := by ext i j; simp
/-- `xvecRightInv` preserves vector addition. -/
theorem xvecRightInv_add {n : ℕ} (u v : DoubleConeIdx n → ℝ) :
    xvecRightInv (u + v) = xvecRightInv u + xvecRightInv v := by
  ext i j; by_cases h : coneDepth i ≤ coneDepth j <;> simp [h]
@[simp, grind =] theorem xvecRightInv_neg {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    xvecRightInv (-y) = -xvecRightInv y := by
  ext i j; by_cases h : coneDepth i ≤ coneDepth j <;> simp [h]
/-- `xvecRightInv` preserves vector subtraction. -/
theorem xvecRightInv_sub {n : ℕ} (u v : DoubleConeIdx n → ℝ) :
    xvecRightInv (u - v) = xvecRightInv u - xvecRightInv v := by
  rw [sub_eq_add_neg, xvecRightInv_add, xvecRightInv_neg, sub_eq_add_neg]
@[simp, grind =] theorem xvecRightInv_smul {n : ℕ} (c : ℝ) (y : DoubleConeIdx n → ℝ) :
    xvecRightInv (c • y) = c • xvecRightInv y := by
  ext i j; by_cases h : coneDepth i ≤ coneDepth j <;> simp [h]

@[simp, grind =] theorem xvec_xvecRightInv {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    xvec (xvecRightInv y) = y := by ext ⟨⟨j, i⟩, h⟩; simp [h]
@[simp, grind =] theorem xvecRightInv_xvec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xvecRightInv (xvec C) = utx C := by
  ext i j; by_cases h : coneDepth i ≤ coneDepth j <;> simp [h]
/-- For a double-cone matrix `C`, `xvecRightInv (xvec C) = C`. -/
theorem IsDoubleCone.xvecRightInv_xvec {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsDoubleCone C) : xvecRightInv (xvec C) = C := by
  rw [Papers.arxiv_2502_04698.xvecRightInv_xvec, hC.utx_eq_self]
/-- Every matrix reconstructed by `xvecRightInv` is double-cone. -/
theorem isDoubleCone_xvecRightInv {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    IsDoubleCone (xvecRightInv y) :=
  (isDoubleCone_def _).mpr fun _ _ hij ↦ by simp [not_le.mpr hij]

@[simp, grind =] theorem frobNorm_xvecRightInv {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    frobNorm (xvecRightInv y) = ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (frobNorm_nonneg (xvecRightInv y)) (norm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum, PiLp.norm_sq_eq_of_L2, Finset.sum_comm]
  let f : Fin n × Fin n → ℝ :=
    fun c ↦ if h : coneDepth c.2 ≤ coneDepth c.1 then y ⟨c, h⟩ ^ 2 else 0
  have hprod : (∑ j : Fin n, ∑ i : Fin n, xvecRightInv y i j ^ 2) = ∑ c : Fin n × Fin n, f c := by
    rw [← Fintype.sum_prod_type (f := fun c : Fin n × Fin n ↦ xvecRightInv y c.2 c.1 ^ 2)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : coneDepth c.2 ≤ coneDepth c.1 <;> simp [f, h]
  rw [hprod,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : Fin n × Fin n ↦ coneDepth c.2 ≤ coneDepth c.1) f]
  have hzero : (∑ c ∈ Finset.univ.filter (fun c : Fin n × Fin n ↦ ¬ coneDepth c.2 ≤ coneDepth c.1),
      f c) = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by simp [f, (Finset.mem_filter.mp hc).2]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (r : DoubleConeIdx n) _ ↦ r.1)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
    (fun r _ ↦ ?_)
  simp [f, r.2, Real.norm_eq_abs, sq_abs]

/-- Euclidean norm contraction `‖WithLp.toLp 2 (xvec C)‖ ≤ frobNorm C`. -/
theorem norm_toLp_xvec_le_frobNorm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (xvec C)‖ ≤ frobNorm C := by
  rw [← frobNorm_xvecRightInv, xvecRightInv_xvec]; exact frobNorm_utx_le C
/-- On double-cone matrices, `xvec` preserves the Euclidean (`L²` / Frobenius) norm:
`‖WithLp.toLp 2 (xvec C)‖ = frobNorm C`. -/
theorem norm_toLp_xvec_eq_frobNorm_of_isDoubleCone {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsDoubleCone C) : ‖WithLp.toLp 2 (xvec C)‖ = frobNorm C := by
  rw [← frobNorm_xvecRightInv, hC.xvecRightInv_xvec]

@[simp, grind =] theorem maxNorm_xvecRightInv {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    (xvecRightInv y).maxNorm = ‖y‖ := by
  refine le_antisymm ?_ ?_
  · rw [maxNorm_le_iff (norm_nonneg y)]; intro i j
    by_cases h : coneDepth i ≤ coneDepth j
    · simpa only [xvecRightInv_apply, h, ↓reduceDIte, Real.norm_eq_abs] using
        norm_le_pi_norm y ⟨(j, i), h⟩
    · simp [h, norm_nonneg y]
  · rw [pi_norm_le_iff_of_nonneg (xvecRightInv y).maxNorm_nonneg]; intro r
    have hr : y r = xvecRightInv y r.1.2 r.1.1 := by simp [r.2]
    rw [Real.norm_eq_abs, hr]
    exact abs_apply_le_maxNorm (xvecRightInv y) r.1.2 r.1.1

/-- Supremum (`ℓ_∞`) norm contraction `‖xvec C‖ ≤ C.maxNorm`. -/
theorem norm_xvec_le_maxNorm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ‖xvec C‖ ≤ C.maxNorm :=
  (pi_norm_le_iff_of_nonneg C.maxNorm_nonneg).mpr fun ij ↦ by
    simpa only [xvec_apply, Real.norm_eq_abs] using abs_apply_le_maxNorm C ij.1.2 ij.1.1
/-- On double-cone matrices, `xvec` preserves the supremum (`ℓ_∞` / `max`) norm:
`‖xvec C‖ = C.maxNorm`. -/
theorem norm_xvec_eq_maxNorm_of_isDoubleCone {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsDoubleCone C) : ‖xvec C‖ = C.maxNorm := by
  rw [← maxNorm_xvecRightInv, hC.xvecRightInv_xvec]

@[simp, grind =] theorem abs_xvec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    |xvec C| = xvec C.entryAbs := by ext ij; simp [Pi.abs_apply]
/-- Coordinatewise absolute value of `xvec C` agrees with `xvec C.entryAbs`. -/
theorem xvec_entryAbs {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xvec C.entryAbs = fun ij ↦ |xvec C ij| := by ext ij; simp
@[simp, grind =] theorem abs_vec {I J : Type*} (C : Matrix I J ℝ) :
    |C.vec| = C.entryAbs.vec := by ext ij; simp [Pi.abs_apply, vec]

/-- Selection matrix `M_{xvec}` of size `DoubleConeIdx n × (Fin n × Fin n)` representing
`xvec` on column-stacked vectors `Matrix.vec`. -/
def xvecMatrix (n : ℕ) : Matrix (DoubleConeIdx n) (Fin n × Fin n) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c then 1 else 0
/-- Definitional expansion of `xvecMatrix`. -/
theorem xvecMatrix_def (n : ℕ) :
    xvecMatrix n = Matrix.of fun r c ↦ if r.1 = c then 1 else 0 := by rfl
@[simp, grind =] theorem xvecMatrix_apply (n : ℕ) (r : DoubleConeIdx n) (c : Fin n × Fin n) :
    xvecMatrix n r c = if r.1 = c then 1 else 0 := by rfl

/-- Diagonal operator matrix `M_{upx}` on `Fin n × Fin n` representing `upx` on
`Matrix.vec`. -/
noncomputable def upxMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  diagonal fun c ↦
    if coneDepth c.2 < coneDepth c.1 then 1
    else if coneDepth c.2 = coneDepth c.1 then (2 : ℝ)⁻¹ else 0
/-- Definitional expansion of `upxMatrix`. -/
theorem upxMatrix_def (n : ℕ) :
    upxMatrix n = diagonal fun c ↦
      if coneDepth c.2 < coneDepth c.1 then 1
      else if coneDepth c.2 = coneDepth c.1 then (2 : ℝ)⁻¹ else 0 := by rfl
@[simp, grind =] theorem upxMatrix_apply (n : ℕ) (r c : Fin n × Fin n) :
    upxMatrix n r c =
      if r = c then
        (if coneDepth r.2 < coneDepth r.1 then 1
         else if coneDepth r.2 = coneDepth r.1 then (2 : ℝ)⁻¹ else 0)
      else 0 := by
  rw [upxMatrix_def, diagonal_apply]

/-- Diagonal operator matrix `M_{utx}` on `Fin n × Fin n` representing `utx` on
`Matrix.vec`. -/
def utxMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  diagonal fun c ↦ if coneDepth c.2 ≤ coneDepth c.1 then 1 else 0
/-- Definitional expansion of `utxMatrix`. -/
theorem utxMatrix_def (n : ℕ) :
    utxMatrix n = diagonal fun c ↦ if coneDepth c.2 ≤ coneDepth c.1 then 1 else 0 := by rfl
@[simp, grind =] theorem utxMatrix_apply (n : ℕ) (r c : Fin n × Fin n) :
    utxMatrix n r c = if r = c then (if coneDepth r.2 ≤ coneDepth r.1 then 1 else 0) else 0 := by
  rw [utxMatrix_def, diagonal_apply]

@[simp, grind =] theorem xvecMatrix_mulVec_vec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    xvecMatrix n *ᵥ C.vec = xvec C := by ext r; simp [mulVec, dotProduct, vec]

/-- Matrix-vector representation `(xvecRightInv y).vec = (xvecMatrix n)ᵀ *ᵥ y` of
`xvecRightInv`. -/
theorem vec_xvecRightInv {n : ℕ} (y : DoubleConeIdx n → ℝ) :
    (xvecRightInv y).vec = (xvecMatrix n)ᵀ *ᵥ y := by
  ext c
  simp only [vec, xvecRightInv_apply, mulVec, dotProduct, transpose_apply, xvecMatrix_apply]
  by_cases h : coneDepth c.2 ≤ coneDepth c.1
  · simp only [h, ↓reduceDIte]
    have hmem : ∀ r : DoubleConeIdx n,
        (if r.1 = c then (1 : ℝ) else 0) * y r = if r = ⟨c, h⟩ then y ⟨c, h⟩ else 0 := fun r ↦ by
      by_cases hr : r = ⟨c, h⟩
      · subst hr; simp
      · have hne : r.1 ≠ c := fun hc ↦ hr (Subtype.ext hc)
        simp [hr, hne]
    simp_rw [hmem]; simp
  · simp only [h, ↓reduceDIte]; symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : r.1 ≠ c := fun hc ↦ h (hc ▸ r.2)
    simp [hne]

@[simp, grind =] theorem upxMatrix_mulVec_vec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    upxMatrix n *ᵥ C.vec = (upx C).vec := by
  ext c; rw [upxMatrix_def, mulVec_diagonal]; simp only [vec, upx_apply]; split_ifs <;> ring
@[simp, grind =] theorem utxMatrix_mulVec_vec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    utxMatrix n *ᵥ C.vec = (utx C).vec := by
  ext c; rw [utxMatrix_def, mulVec_diagonal]; simp only [vec, utx_apply]; split_ifs <;> ring

@[simp, grind =] theorem xvecMatrix_mul_transpose (n : ℕ) :
    xvecMatrix n * (xvecMatrix n)ᵀ = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, xvecMatrix_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Subtype.ext_iff, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- Projection identity `(xvecMatrix n)ᵀ * xvecMatrix n = utxMatrix n`. -/
theorem transpose_xvecMatrix_mul (n : ℕ) :
    (xvecMatrix n)ᵀ * xvecMatrix n = utxMatrix n := by
  ext c₁ c₂; rw [Matrix.mul_apply, utxMatrix_def]
  by_cases hc : c₁ = c₂
  · subst hc; rw [diagonal_apply_eq]
    by_cases hle : coneDepth c₁.2 ≤ coneDepth c₁.1
    · simp only [hle, ↓reduceIte]
      have hterm : ∀ r : DoubleConeIdx n,
          (xvecMatrix n)ᵀ c₁ r * xvecMatrix n r c₁ = if r = ⟨c₁, hle⟩ then 1 else 0 := fun r ↦ by
        by_cases hr : r = ⟨c₁, hle⟩
        · subst hr; simp
        · have hne : r.1 ≠ c₁ := fun h ↦ hr (Subtype.ext h)
          simp [hr, hne]
      simp_rw [hterm]; simp
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : r.1 ≠ c₁ := fun h ↦ hle (h ▸ r.2)
      simp [hne]
  · rw [diagonal_apply_ne _ hc]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.1 = c₁
    · simp [hr, hc]
    · simp [hr]

/-- The Euclidean spectral norm of `xvecMatrix n` is at most `1`. -/
theorem spectralNorm_xvecMatrix_le_one (n : ℕ) : spectralNorm (xvecMatrix n) ≤ 1 := by
  rw [← spectralNorm_transpose]
  exact spectralNorm_le_one_of_transpose_mul_self
    (by rw [transpose_transpose, xvecMatrix_mul_transpose])

/-- For `0 < n`, `(spectralNorm (xvecMatrix n)) = 1`. -/
theorem spectralNorm_xvecMatrix_eq_one {n : ℕ} (hn : 0 < n) :
    spectralNorm (xvecMatrix n) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let _ : Nonempty (DoubleConeIdx n) := ⟨⟨(i₀, i₀), le_rfl⟩⟩
  rw [← spectralNorm_transpose]
  exact spectralNorm_eq_one_of_transpose_mul_self
    (by rw [transpose_transpose, xvecMatrix_mul_transpose])

/-- The Euclidean spectral norm of `upxMatrix n` is at most `1`. -/
theorem spectralNorm_upxMatrix_le_one (n : ℕ) : spectralNorm (upxMatrix n) ≤ 1 := by
  rw [upxMatrix_def, spectralNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro c; split_ifs <;> norm_num

/-- The Euclidean spectral norm of `utxMatrix n` is at most `1`. -/
theorem spectralNorm_utxMatrix_le_one (n : ℕ) : spectralNorm (utxMatrix n) ≤ 1 := by
  rw [utxMatrix_def, spectralNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro c; split_ifs <;> norm_num

@[simp, grind =] theorem entryAbs_xvecMatrix (n : ℕ) :
    (xvecMatrix n).entryAbs = xvecMatrix n := by
  ext r c; by_cases h : r.1 = c <;> simp [h]
@[simp, grind =] theorem entryAbs_upxMatrix (n : ℕ) :
    (upxMatrix n).entryAbs = upxMatrix n := by
  rw [upxMatrix_def, entryAbs_diagonal]; congr 1; ext c; split_ifs <;> norm_num
@[simp, grind =] theorem entryAbs_utxMatrix (n : ℕ) :
    (utxMatrix n).entryAbs = utxMatrix n := by
  rw [utxMatrix_def, entryAbs_diagonal]; congr 1; ext c; split_ifs <;> norm_num

end DoubleConeVectorization


section DiagonalEquivarianceAndLemmaOneOne

@[simp, grind =] theorem upx_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    upx (A * diagonal d) = upx A * diagonal d := by
  ext i j; rw [upx_apply, mul_diagonal, mul_diagonal, upx_apply]; split_ifs <;> ring
@[simp, grind =] theorem diagonal_mul_upx {n : ℕ} (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    upx (diagonal d * A) = diagonal d * upx A := by
  ext i j; rw [upx_apply, diagonal_mul, diagonal_mul, upx_apply]; split_ifs <;> ring
@[simp, grind =] theorem utx_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    utx (A * diagonal d) = utx A * diagonal d := by
  ext i j; rw [utx_apply, mul_diagonal, mul_diagonal, utx_apply]; split_ifs <;> ring
@[simp, grind =] theorem diagonal_mul_utx {n : ℕ} (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    utx (diagonal d * A) = diagonal d * utx A := by
  ext i j; rw [utx_apply, diagonal_mul, diagonal_mul, utx_apply]; split_ifs <;> ring
@[simp, grind =] theorem lowx_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) : lowx (A * diagonal d) = lowx A * diagonal d := by
  rw [lowx_def, lowx_def, upx_mul_diagonal, Matrix.sub_mul]
@[simp, grind =] theorem diagonal_mul_lowx {n : ℕ} (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : lowx (diagonal d * A) = diagonal d * lowx A := by
  rw [lowx_def, lowx_def, diagonal_mul_upx, Matrix.mul_sub]

/-- Right equivariance `upx (A * D.toMatrix) = upx A * D.toMatrix` for `D : CentroPosDiag n`. -/
@[simp, grind =] theorem upx_mul_centroPosDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : CentroPosDiag n) : upx (A * D.toMatrix) = upx A * D.toMatrix := by
  rw [D.toMatrix_def, upx_mul_diagonal]
/-- Left equivariance `D.toMatrix * upx A = upx (D.toMatrix * A)` for `D : CentroPosDiag n`. -/
theorem centroPosDiag_mul_upx {n : ℕ} (D : CentroPosDiag n) (A : Matrix (Fin n) (Fin n) ℝ) :
    D.toMatrix * upx A = upx (D.toMatrix * A) := by rw [D.toMatrix_def, diagonal_mul_upx]
@[simp, grind =] theorem upx_centroPosDiag_mul {n : ℕ} (D : CentroPosDiag n)
    (A : Matrix (Fin n) (Fin n) ℝ) : upx (D.toMatrix * A) = D.toMatrix * upx A :=
  (centroPosDiag_mul_upx D A).symm
@[simp, grind =] theorem upx_mul_inv_centroPosDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : CentroPosDiag n) : upx (A * D.toMatrix⁻¹) = upx A * D.toMatrix⁻¹ := by
  rw [D.inv_toMatrix, upx_mul_diagonal]
@[simp, grind =] theorem upx_inv_centroPosDiag_mul {n : ℕ} (D : CentroPosDiag n)
    (A : Matrix (Fin n) (Fin n) ℝ) : upx (D.toMatrix⁻¹ * A) = D.toMatrix⁻¹ * upx A := by
  rw [D.inv_toMatrix, diagonal_mul_upx]

/-- Right equivariance `lowx (A * D.toMatrix) = lowx A * D.toMatrix` for `D : CentroPosDiag n`. -/
@[simp, grind =] theorem lowx_mul_centroPosDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : CentroPosDiag n) : lowx (A * D.toMatrix) = lowx A * D.toMatrix := by
  rw [D.toMatrix_def, lowx_mul_diagonal]
/-- Left equivariance `D.toMatrix * lowx A = lowx (D.toMatrix * A)` for `D : CentroPosDiag n`. -/
theorem centroPosDiag_mul_lowx {n : ℕ} (D : CentroPosDiag n) (A : Matrix (Fin n) (Fin n) ℝ) :
    D.toMatrix * lowx A = lowx (D.toMatrix * A) := by rw [D.toMatrix_def, diagonal_mul_lowx]
@[simp, grind =] theorem lowx_centroPosDiag_mul {n : ℕ} (D : CentroPosDiag n)
    (A : Matrix (Fin n) (Fin n) ℝ) : lowx (D.toMatrix * A) = D.toMatrix * lowx A :=
  (centroPosDiag_mul_lowx D A).symm
@[simp, grind =] theorem lowx_mul_inv_centroPosDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : CentroPosDiag n) : lowx (A * D.toMatrix⁻¹) = lowx A * D.toMatrix⁻¹ := by
  rw [D.inv_toMatrix, lowx_mul_diagonal]
@[simp, grind =] theorem lowx_inv_centroPosDiag_mul {n : ℕ} (D : CentroPosDiag n)
    (A : Matrix (Fin n) (Fin n) ℝ) : lowx (D.toMatrix⁻¹ * A) = D.toMatrix⁻¹ * lowx A := by
  rw [D.inv_toMatrix, diagonal_mul_lowx]

/-- **Scaled symmetrized `upx` Frobenius bound**: for every `D : CentroPosDiag n` and
`A : Matrix (Fin n) (Fin n) ℝ`, `frobNorm (upx A + D.toMatrix⁻¹ * upx Aᵀ * D.toMatrix) ≤
Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm A`. -/
theorem frobNorm_upx_add_inv_mul_upx_transpose_mul_le {n : ℕ} (D : CentroPosDiag n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (upx A + D.toMatrix⁻¹ * upx Aᵀ * D.toMatrix) ≤
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm A := by
  let M : Matrix (Fin n) (Fin n) ℝ := upx A + D.toMatrix⁻¹ * upx Aᵀ * D.toMatrix
  have h1s : 0 ≤ 1 + D.centroDiagSpread ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  have hrhs : 0 ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm A :=
    mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg A)
  refine (sq_le_sq₀ (frobNorm_nonneg M) hrhs).mp ?_
  rw [mul_pow, Real.sq_sqrt h1s]
  have hM_apply : ∀ i j : Fin n,
      M i j = upx A i j + (D.diag j / D.diag i) * upx Aᵀ i j := fun i j ↦ by
    dsimp only [M]
    rw [Matrix.add_apply, D.inv_toMatrix, D.toMatrix_def, mul_diagonal, diagonal_mul]
    ring
  have h2sum : 2 * frobNorm M ^ 2 ≤ 2 * ((1 + D.centroDiagSpread ^ 2) * frobNorm A ^ 2) := by
    have hMtr : frobNorm M ^ 2 + frobNorm Mᵀ ^ 2 = 2 * frobNorm M ^ 2 := by
      rw [frobNorm_transpose]; ring
    have hAtr : (1 + D.centroDiagSpread ^ 2) * (frobNorm A ^ 2 + frobNorm Aᵀ ^ 2) =
        2 * ((1 + D.centroDiagSpread ^ 2) * frobNorm A ^ 2) := by
      rw [frobNorm_transpose]; ring
    rw [← hMtr, ← hAtr, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum,
      frobNorm_sq_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [transpose_apply, transpose_apply, hM_apply i j, hM_apply j i]
    simp only [upx_apply, transpose_apply]
    have hsq_nn : 0 ≤ A i j ^ 2 + A j i ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rcases lt_trichotomy (coneDepth i) (coneDepth j) with hij | heq | hji
    · simp only [hij, not_lt.mpr hij.le, hij.ne', ↓reduceIte, mul_zero, add_zero]
      let r : ℝ := D.diag j / D.diag i
      have hr_nn : 0 ≤ r := div_nonneg (D.diag_nonneg j) (D.diag_nonneg i)
      have hr_le : 1 + r ^ 2 ≤ 1 + D.centroDiagSpread ^ 2 :=
        add_le_add_right (pow_le_pow_left₀ hr_nn (D.div_le_centroDiagSpread hij) 2) 1
      have hcs : (A i j + r * A j i) ^ 2 + 0 ^ 2 ≤ (1 + r ^ 2) * (A i j ^ 2 + A j i ^ 2) := by
        nlinarith [sq_nonneg (r * A i j - A j i)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hr_le hsq_nn)
    · simp only [heq, lt_irrefl, ↓reduceIte]
      have h1 : D.diag j / D.diag i = 1 := by
        rw [D.diag_eq_of_coneDepth_eq heq.symm, div_self (D.diag_ne_zero i)]
      have h2 : D.diag i / D.diag j = 1 := by
        rw [D.diag_eq_of_coneDepth_eq heq, div_self (D.diag_ne_zero j)]
      rw [h1, h2]
      have ham : (2⁻¹ * A i j + 1 * (2⁻¹ * A j i)) ^ 2 +
          (2⁻¹ * A j i + 1 * (2⁻¹ * A i j)) ^ 2 ≤ A i j ^ 2 + A j i ^ 2 := by
        nlinarith [sq_nonneg (A i j - A j i)]
      have hle1 : A i j ^ 2 + A j i ^ 2 ≤
          (1 + D.centroDiagSpread ^ 2) * (A i j ^ 2 + A j i ^ 2) :=
        le_mul_of_one_le_left hsq_nn (le_add_of_nonneg_right (sq_nonneg _))
      exact ham.trans hle1
    · simp only [hji, not_lt.mpr hji.le, hji.ne', ↓reduceIte, mul_zero, add_zero]
      let r : ℝ := D.diag i / D.diag j
      have hr_nn : 0 ≤ r := div_nonneg (D.diag_nonneg i) (D.diag_nonneg j)
      have hr_le : 1 + r ^ 2 ≤ 1 + D.centroDiagSpread ^ 2 :=
        add_le_add_right (pow_le_pow_left₀ hr_nn (D.div_le_centroDiagSpread hji) 2) 1
      have hcs : 0 ^ 2 + (A j i + r * A i j) ^ 2 ≤ (1 + r ^ 2) * (A i j ^ 2 + A j i ^ 2) := by
        nlinarith [sq_nonneg (r * A j i - A i j)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hr_le hsq_nn)
  linarith

/-- **Repaired scaled skew-`lowx` Frobenius bound**: for every `D : CentroPosDiag n` and
centrosymmetric `A : Matrix (Fin n) (Fin n) ℝ`,
`frobNorm (D.toMatrix * lowx A * D.toMatrix⁻¹ - (D.toMatrix * lowx A * D.toMatrix⁻¹)ᵀ) ≤
Real.sqrt 2 * D.centroDiagSpread * frobNorm A`. -/
theorem frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le {n : ℕ} (D : CentroPosDiag n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCentrosymmetric A) :
    frobNorm (D.toMatrix * lowx A * D.toMatrix⁻¹ - (D.toMatrix * lowx A * D.toMatrix⁻¹)ᵀ) ≤
      Real.sqrt 2 * D.centroDiagSpread * frobNorm A := by
  let N : Matrix (Fin n) (Fin n) ℝ :=
    D.toMatrix * lowx A * D.toMatrix⁻¹ - (D.toMatrix * lowx A * D.toMatrix⁻¹)ᵀ
  have hspr : 0 ≤ D.centroDiagSpread := D.centroDiagSpread_nonneg
  have hrhs : 0 ≤ Real.sqrt 2 * D.centroDiagSpread * frobNorm A :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hspr) (frobNorm_nonneg A)
  refine (sq_le_sq₀ (frobNorm_nonneg N) hrhs).mp ?_
  have hrhs_sq : (Real.sqrt 2 * D.centroDiagSpread * frobNorm A) ^ 2 =
      D.centroDiagSpread ^ 2 * (frobNorm A ^ 2 + frobNorm Aᵀ ^ 2) := by
    rw [frobNorm_transpose, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hrhs_sq, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hNij : N i j =
      (D.diag i / D.diag j) * lowx A i j - (D.diag j / D.diag i) * lowx A j i := by
    dsimp only [N]
    rw [Matrix.sub_apply, transpose_apply, D.inv_toMatrix, D.toMatrix_def, mul_diagonal,
      diagonal_mul, mul_diagonal, diagonal_mul]
    ring
  rw [hNij, lowx_apply, lowx_apply, transpose_apply]
  rcases lt_trichotomy (coneDepth i) (coneDepth j) with hij | heq | hji
  · simp only [hij, not_lt.mpr hij.le, hij.ne, ↓reduceIte, mul_zero, zero_sub, neg_sq, mul_pow]
    have hdiv_nn : 0 ≤ D.diag j / D.diag i := div_nonneg (D.diag_nonneg j) (D.diag_nonneg i)
    have hdiv_le : (D.diag j / D.diag i) ^ 2 ≤ D.centroDiagSpread ^ 2 :=
      pow_le_pow_left₀ hdiv_nn (D.div_le_centroDiagSpread hij) 2
    calc (D.diag j / D.diag i) ^ 2 * A j i ^ 2
        ≤ D.centroDiagSpread ^ 2 * A j i ^ 2 := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
      _ ≤ D.centroDiagSpread ^ 2 * (A i j ^ 2 + A j i ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  · simp only [heq, lt_irrefl, ↓reduceIte]
    have h1 : D.diag i / D.diag j = 1 := by
      rw [D.diag_eq_of_coneDepth_eq heq, div_self (D.diag_ne_zero j)]
    have h2 : D.diag j / D.diag i = 1 := by
      rw [D.diag_eq_of_coneDepth_eq heq.symm, div_self (D.diag_ne_zero i)]
    have hAij : A i j = A j i := by
      rcases (coneDepth_eq_iff i j).mp heq with rfl | rfl
      · rfl
      · simpa only [Fin.rev_rev] using (isCentrosymmetric_iff_apply.mp hA j.rev j).symm
    rw [h1, h2, hAij, sub_self, sq, mul_zero]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · simp only [hji, not_lt.mpr hji.le, hji.ne, ↓reduceIte, mul_zero, sub_zero, mul_pow]
    have hdiv_nn : 0 ≤ D.diag i / D.diag j := div_nonneg (D.diag_nonneg i) (D.diag_nonneg j)
    have hdiv_le : (D.diag i / D.diag j) ^ 2 ≤ D.centroDiagSpread ^ 2 :=
      pow_le_pow_left₀ hdiv_nn (D.div_le_centroDiagSpread hji) 2
    calc (D.diag i / D.diag j) ^ 2 * A i j ^ 2
        ≤ D.centroDiagSpread ^ 2 * A i j ^ 2 := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
      _ ≤ D.centroDiagSpread ^ 2 * (A i j ^ 2 + A j i ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

/-- Equivalent `upx Aᵀ` form of `frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le`:
`frobNorm (D.toMatrix * lowx A * D.toMatrix⁻¹ - D.toMatrix⁻¹ * upx Aᵀ * D.toMatrix) ≤
Real.sqrt 2 * D.centroDiagSpread * frobNorm A`. -/
theorem frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_inv_mul_upx_transpose_mul_le {n : ℕ}
    (D : CentroPosDiag n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCentrosymmetric A) :
    frobNorm (D.toMatrix * lowx A * D.toMatrix⁻¹ - D.toMatrix⁻¹ * upx Aᵀ * D.toMatrix) ≤
      Real.sqrt 2 * D.centroDiagSpread * frobNorm A := by
  have htr : (D.toMatrix * lowx A * D.toMatrix⁻¹)ᵀ = D.toMatrix⁻¹ * upx Aᵀ * D.toMatrix := by
    rw [transpose_mul, transpose_mul, D.transpose_inv_toMatrix, transpose_lowx,
      D.transpose_toMatrix, Matrix.mul_assoc]
  simpa only [htr] using frobNorm_centroPosDiag_mul_lowx_mul_inv_sub_transpose_le D hA

/-- **Counterexample to the unscaled typo in Equation `(1.12)` on `Fin 4`**: for
`D = ⟨fun _ ↦ 10, ...⟩ : CentroPosDiag 4` and centrosymmetric `A : Matrix (Fin 4) (Fin 4) ℝ` with
`A 1 0 = A 2 3 = 1` and `0` elsewhere, both `D.centroDiagSpread` and the full `i < j` spread equal
`1`, while `frobNorm (D.toMatrix * lowx A - D.toMatrix⁻¹ * lowx Aᵀ * D.toMatrix)` strictly exceeds
`Real.sqrt 2 * D.centroDiagSpread * frobNorm A` (and `Real.sqrt 2 * 1 * frobNorm A`). -/
theorem erratum_lem1_lowx_counterexample :
    let D : CentroPosDiag 4 :=
      ⟨fun _ ↦ 10, fun _ ↦ by norm_num, fun _ ↦ rfl⟩
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(0 : ℝ), 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
    let fullSpread : ℝ :=
      sSup (insert (0 : ℝ) { r : ℝ | ∃ i j : Fin 4, i < j ∧ r = D.diag j / D.diag i })
    IsCentrosymmetric A ∧
      D.centroDiagSpread = 1 ∧
      fullSpread = 1 ∧
      Real.sqrt 2 * D.centroDiagSpread * frobNorm A <
        frobNorm (D.toMatrix * lowx A - D.toMatrix⁻¹ * lowx Aᵀ * D.toMatrix) ∧
      Real.sqrt 2 * fullSpread * frobNorm A <
        frobNorm (D.toMatrix * lowx A - D.toMatrix⁻¹ * lowx Aᵀ * D.toMatrix) := by
  intro D A fullSpread
  have hAC : IsCentrosymmetric A := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> simp [A, Fin.rev]
  have hfull_le : fullSpread ≤ 1 := by
    refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro r (rfl | ⟨i, j, -, rfl⟩) <;> norm_num [D]
  have hspr_ge : 1 ≤ D.centroDiagSpread := by
    have h01 : coneDepth (0 : Fin 4) < coneDepth (1 : Fin 4) := by
      simp [coneDepth_def, Fin.rev]
    simpa [D] using D.div_le_centroDiagSpread h01
  have hspr_eq : D.centroDiagSpread = 1 :=
    le_antisymm ((D.centroDiagSpread_le_fullMax).trans hfull_le) hspr_ge
  have hfull_eq : fullSpread = 1 :=
    le_antisymm hfull_le (hspr_eq ▸ D.centroDiagSpread_le_fullMax)
  have hAfrob : frobNorm A = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (frobNorm_nonneg A) (Real.sqrt_nonneg 2)).mp ?_
    rw [frobNorm_sq_eq_sum, Real.sq_sqrt zero_le_two]
    simp [Fin.sum_univ_four, A]; norm_num
  have hrhs : Real.sqrt 2 * (1 : ℝ) * frobNorm A = 2 := by
    rw [hAfrob, mul_one, Real.mul_self_sqrt zero_le_two]
  let E : Matrix (Fin 4) (Fin 4) ℝ := D.toMatrix * lowx A - D.toMatrix⁻¹ * lowx Aᵀ * D.toMatrix
  have hE10 : E 1 0 = 10 := by
    have hc : coneDepth (0 : Fin 4) < coneDepth (1 : Fin 4) := by
      simp [coneDepth_def, Fin.rev]
    dsimp only [E]
    rw [Matrix.sub_apply, D.inv_toMatrix, D.toMatrix_def, mul_diagonal, diagonal_mul, diagonal_mul,
      lowx_apply, lowx_apply]
    simp [hc, D, A]
  have hEfrob : 10 ≤ frobNorm E := by
    have habs := abs_apply_le_frobNorm E 1 0
    rw [hE10] at habs; norm_num at habs; exact habs
  have hlt : Real.sqrt 2 * (1 : ℝ) * frobNorm A < frobNorm E := by linarith
  exact ⟨hAC, hspr_eq, hfull_eq, by simpa only [hspr_eq] using hlt,
    by simpa only [hfull_eq] using hlt⟩

end DiagonalEquivarianceAndLemmaOneOne

/-! ### 4. Kronecker perturbation operators `qxGX`, `qxHX`, `qxGQ`, `qxGQPaper`, and `qxPsi` -/

section PerturbationOperators

/-- Linear `X`-factor perturbation matrix
`G_X = M_{xvec} (Xᵀ ⊗ I_n) M_{upx} [(X⁻ᵀ ⊗ Qᵀ) + (Qᵀ ⊗ X⁻ᵀ) Π_{m,n}]`. -/
noncomputable def qxGX {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (DoubleConeIdx n) (Fin n × Fin m) ℝ :=
  xvecMatrix n * (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n *
    ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n))
/-- Definitional expansion of `qxGX`. -/
theorem qxGX_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    qxGX Q X =
      xvecMatrix n * (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n *
        ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) := by rfl

/-- Quadratic `X`-factor perturbation matrix `H_X = M_{xvec} (Xᵀ ⊗ I_n) M_{upx} (X⁻ᵀ ⊗ X⁻ᵀ)`. -/
noncomputable def qxHX {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (DoubleConeIdx n) (Fin n × Fin n) ℝ :=
  xvecMatrix n * (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n * (X⁻¹ᵀ ⊗ₖ X⁻¹ᵀ)
/-- Definitional expansion of `qxHX`. -/
theorem qxHX_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    qxHX X =
      xvecMatrix n * (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n * (X⁻¹ᵀ ⊗ₖ X⁻¹ᵀ) := by rfl

/-- Linear `Q`-factor perturbation matrix
`G_Q = (X⁻ᵀ ⊗ I_m) - (I_n ⊗ Q) M_{upx} [(X⁻ᵀ ⊗ Qᵀ) + (Qᵀ ⊗ X⁻ᵀ) Π_{m,n}]`. -/
noncomputable def qxGQ {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) -
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Q) * upxMatrix n *
      ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n))
/-- Definitional expansion of `qxGQ`. -/
theorem qxGQ_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    qxGQ Q X =
      (X⁻¹ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) -
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Q) * upxMatrix n *
          ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) := by rfl

/-- Literally printed variant `(Xᵀ ⊗ I_m) - (I_n ⊗ Q) M_{upx} [(X⁻ᵀ ⊗ Qᵀ) + (Qᵀ ⊗ X⁻ᵀ) Π_{m,n}]`
of `qxGQ`. -/
noncomputable def qxGQPaper {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (Xᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) -
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Q) * upxMatrix n *
      ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n))
/-- Definitional expansion of `qxGQPaper`. -/
theorem qxGQPaper_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    qxGQPaper Q X =
      (Xᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) -
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Q) * upxMatrix n *
          ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) := by rfl

/-- Nonlinear matrix fixed-point operator
`Ψ(Z, ΔA) = xvec†(G_X vec(ΔA) + H_X vec(ΔAᵀ ΔA - Zᵀ Z))` for the perturbed `X` factor. -/
noncomputable def qxPsi {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  xvecRightInv (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec)
/-- Definitional expansion of `qxPsi`. -/
theorem qxPsi_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    qxPsi Q X ΔA Z = xvecRightInv (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec) := by
  rfl

private theorem inner_symm_kronecker_mulVec_vec {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ) :
    ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) *ᵥ ΔA.vec =
      (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q).vec := by
  rw [add_mulVec, ← mulVec_mulVec, kroneckerComm_mulVec_vec,
    ← vec_mul_mul_eq_kronecker Qᵀ ΔA X⁻¹, ← vec_mul_mul_eq_kronecker X⁻¹ᵀ ΔAᵀ Q, ← vec_add]

/-- Matrix-action formula `qxGX Q X *ᵥ ΔA.vec = xvec (upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q) * X)`. -/
theorem qxGX_mulVec_vec {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (ΔA : Matrix (Fin m) (Fin n) ℝ) :
    qxGX Q X *ᵥ ΔA.vec = xvec (upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q) * X) := by
  rw [qxGX_def, ← mulVec_mulVec, inner_symm_kronecker_mulVec_vec, ← mulVec_mulVec,
    upxMatrix_mulVec_vec, ← mulVec_mulVec, ← vec_mul_mul_eq_kronecker 1 _ X, Matrix.one_mul,
    xvecMatrix_mulVec_vec]

/-- Matrix-action formula `qxHX X *ᵥ S.vec = xvec (upx (X⁻¹ᵀ * S * X⁻¹) * X)`. -/
theorem qxHX_mulVec_vec {n : ℕ} (X S : Matrix (Fin n) (Fin n) ℝ) :
    qxHX X *ᵥ S.vec = xvec (upx (X⁻¹ᵀ * S * X⁻¹) * X) := by
  rw [qxHX_def, ← mulVec_mulVec, ← vec_mul_mul_eq_kronecker X⁻¹ᵀ S X⁻¹, ← mulVec_mulVec,
    upxMatrix_mulVec_vec, ← mulVec_mulVec, ← vec_mul_mul_eq_kronecker 1 _ X, Matrix.one_mul,
    xvecMatrix_mulVec_vec]

private theorem one_kronecker_mulVec_vec {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Q) *ᵥ M.vec = (Q * M).vec := by
  simpa only [transpose_one, Matrix.mul_one] using
    (vec_mul_mul_eq_kronecker Q M (1 : Matrix (Fin n) (Fin n) ℝ)).symm

/-- Matrix-action formula
`qxGQ Q X *ᵥ ΔA.vec = (ΔA * X⁻¹ - Q * upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q)).vec`. -/
theorem qxGQ_mulVec_vec {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (ΔA : Matrix (Fin m) (Fin n) ℝ) :
    qxGQ Q X *ᵥ ΔA.vec = (ΔA * X⁻¹ - Q * upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q)).vec := by
  rw [qxGQ_def, sub_mulVec, ← vec_mul_mul_eq_kronecker 1 ΔA X⁻¹, Matrix.one_mul,
    ← mulVec_mulVec, inner_symm_kronecker_mulVec_vec, ← mulVec_mulVec, upxMatrix_mulVec_vec,
    one_kronecker_mulVec_vec, ← vec_sub]

/-- Matrix-action formula for `qxGQPaper`:
`qxGQPaper Q X *ᵥ ΔA.vec = (ΔA * X - Q * upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q)).vec`. -/
theorem qxGQPaper_mulVec_vec {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ) :
    qxGQPaper Q X *ᵥ ΔA.vec = (ΔA * X - Q * upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q)).vec := by
  have hlead : (Xᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ΔA.vec = (ΔA * X).vec := by
    simpa only [Matrix.one_mul] using
      (vec_mul_mul_eq_kronecker (1 : Matrix (Fin m) (Fin m) ℝ) ΔA X).symm
  rw [qxGQPaper_def, sub_mulVec, hlead, ← mulVec_mulVec, inner_symm_kronecker_mulVec_vec,
    ← mulVec_mulVec, upxMatrix_mulVec_vec, one_kronecker_mulVec_vec, ← vec_sub]

/-- Unconditional matrix formula for `qxPsi` via `utx`. -/
theorem qxPsi_eq_utx_upx_mul {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    qxPsi Q X ΔA Z =
      utx (upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zᵀ * Z) * X⁻¹) * X) := by
  rw [qxPsi_def, qxGX_mulVec_vec, qxHX_mulVec_vec, ← xvec_add, ← Matrix.add_mul, ← upx_add,
    xvecRightInv_xvec]

/-- **Matrix formula for `qxPsi` when `X` is double-cone**:
`qxPsi Q X ΔA Z = upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zᵀ * Z) * X⁻¹) * X`. -/
theorem qxPsi_eq_upx_mul {m n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsDoubleCone X)
    (Q : Matrix (Fin m) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    qxPsi Q X ΔA Z =
      upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zᵀ * Z) * X⁻¹) * X := by
  rw [qxPsi_eq_utx_upx_mul, ((isDoubleCone_upx _).mul hX).utx_eq_self]

/-- Every output of `qxPsi` is double-cone. -/
theorem isDoubleCone_qxPsi {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) : IsDoubleCone (qxPsi Q X ΔA Z) :=
  isDoubleCone_xvecRightInv _

/-- **`X`-matrix invariance of `qxPsi`**: when `Q`, `ΔA`, and `Z` are centrosymmetric and
`X` is an `X`-type matrix, `qxPsi Q X ΔA Z` is an `X`-type matrix. -/
theorem isXMatrix_qxPsi {m n : ℕ} {Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X Z : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCentrosymmetric Q) (hX : IsXMatrix X)
    (hΔA : IsCentrosymmetric ΔA) (hZ : IsCentrosymmetric Z) :
    IsXMatrix (qxPsi Q X ΔA Z) := by
  rw [qxPsi_eq_upx_mul hX.isDoubleCone]
  have hXinv : IsCentrosymmetric X⁻¹ := hX.isCentrosymmetric.inv
  have hS :
      IsCentrosymmetric (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zᵀ * Z) * X⁻¹) :=
    ((hQ.transpose.mul hΔA |>.mul hXinv).add
      (hXinv.transpose.mul hΔA.transpose |>.mul hQ)).add
      (hXinv.transpose.mul ((hΔA.transpose.mul hΔA).sub (hZ.transpose.mul hZ)) |>.mul hXinv)
  exact hS.isXMatrix_upx.mul hX

end PerturbationOperators

end Papers.arxiv_2502_04698
