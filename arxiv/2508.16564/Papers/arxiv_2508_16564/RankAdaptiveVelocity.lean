module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Rank-Adaptive Velocity Space Discretization

This module formalizes the rank-adaptive velocity-space representation, the QR-SVD low-rank
addition and truncation algorithm, and the Low-Rank Double Integral (LRDI) contraction on
uniform velocity grids, stated on canonical `PaperLib` SVD, orthonormal-column, thin-QR, and
Eckart–Young–Mirsky interfaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16564.IsSeparableRank`, `Papers.arxiv_2508_16564.maxwellian2D`,
  `Papers.arxiv_2508_16564.isSeparableRank_add`,
  `Papers.arxiv_2508_16564.isSeparableRank_one_maxwellian2D`: continuous rank-`r` separable
  velocity decompositions, additivity, and rank-`1` representation of the 2D Maxwellian.
* `Papers.arxiv_2508_16564.augmentCols`, `Papers.arxiv_2508_16564.blkdiag`,
  `Papers.arxiv_2508_16564.augmentCols_mul_blkdiag_mul_transpose`,
  `Papers.arxiv_2508_16564.isOrthonormalCols_of_isUnitaryCols`: column augmentation, block
  diagonal core matrices, low-rank addition factorization, and real unitary/orthonormal columns.
* `Papers.arxiv_2508_16564.qrSvdCombine`, `Papers.arxiv_2508_16564.qrSvdCombine_isCompactSVD`,
  `Papers.arxiv_2508_16564.exists_qrSvdAddExact`, `Papers.arxiv_2508_16564.svdKeepCount`,
  `Papers.arxiv_2508_16564.qrSvdTruncate`,
  `Papers.arxiv_2508_16564.qrSvdTruncate_frobenius_error_le`,
  `Papers.arxiv_2508_16564.frobenius_norm_sub_truncatedSVD_tol_le`: QR-SVD low-rank addition,
  exact ordered SVD construction, tolerance-based truncation, and Frobenius truncation bounds.
* `Papers.arxiv_2508_16564.gridDoubleIntegral`, `Papers.arxiv_2508_16564.lrdi`,
  `Papers.arxiv_2508_16564.lrdi_eq_gridDoubleIntegral`, `Papers.arxiv_2508_16564.lrdiCompact`,
  `Papers.arxiv_2508_16564.lrdiCompact_eq_gridDoubleIntegral`: equivalence between the full
  velocity-grid double Riemann sum and the factorized low-rank double integral.

## Source correspondence

* `sec_algorithm.tex:104–110`, Eq. (27): `IsSeparableRank`, `isSeparableRank_add`,
  `maxwellian2D`, `isSeparableRank_one_maxwellian2D`.
* `sec_algorithm.tex:110–115`, Eq. (28): `augmentCols`, `blkdiag`,
  `augmentCols_mul_blkdiag_mul_transpose`, `isOrthonormalCols_of_isUnitaryCols`.
* `sec_algorithm.tex:116–135`, Algorithm 1: `qrSvdCombine`,
  `qrSvdCombine_isCompactSVD`, `exists_qrSvdAddExact`, `svdKeepCount`, `truncateCompactSVD`,
  `qrSvdTruncate`, `qrSvdTruncate_frobenius_error_le`, `frobenius_norm_sub_truncatedSVD_tol_le`,
  `frobenius_norm_sub_truncatedSVD_le_qrSvdTruncate`.
* `sec_algorithm.tex:137–150`, Figure 1: `gridDoubleIntegral`, `lrdi`,
  `lrdi_eq_gridDoubleIntegral`, `lrdiCompact`, `lrdiCompact_eq_sum`,
  `lrdiCompact_eq_gridDoubleIntegral`, `lrdiCompact_eq_gridDoubleIntegral_of_isCompactSVD`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16564

open scoped Matrix

/-! ### 1. Continuous Rank-r Separable Decomposition and 2D Maxwellian -/

section SeparableRank

/-- A 2D velocity function `f : ℝ → ℝ → ℝ` has separable rank at most `r` if it is a sum of
`r` weighted separable terms `α l * θ l vx * ψ l vy`. -/
def IsSeparableRank (r : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (α : Fin r → ℝ) (θ ψ : Fin r → ℝ → ℝ),
    ∀ vx vy : ℝ, f vx vy = ∑ l : Fin r, α l * θ l vx * ψ l vy

/-- Definitional characterization of `IsSeparableRank`. -/
theorem isSeparableRank_def (r : ℕ) (f : ℝ → ℝ → ℝ) :
    IsSeparableRank r f ↔
      ∃ (α : Fin r → ℝ) (θ ψ : Fin r → ℝ → ℝ),
        ∀ vx vy : ℝ, f vx vy = ∑ l : Fin r, α l * θ l vx * ψ l vy :=
  Iff.rfl

/-- Characterization of separable rank `0`: `IsSeparableRank 0 f` holds iff `f` vanishes
identically. -/
@[simp, grind =]
theorem isSeparableRank_zero_iff (f : ℝ → ℝ → ℝ) :
    IsSeparableRank 0 f ↔ ∀ vx vy : ℝ, f vx vy = 0 := by
  constructor
  · rintro ⟨_, _, _, hf⟩ vx vy
    simpa using hf vx vy
  · intro hf
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun vx vy ↦ by simp [hf vx vy]⟩

/-- The identically zero function has separable rank `0`. -/
theorem isSeparableRank_zero : IsSeparableRank 0 (fun _ _ ↦ 0) :=
  (isSeparableRank_zero_iff _).mpr fun _ _ ↦ rfl

/-- Any single weighted product `(vx, vy) ↦ a * θ vx * ψ vy` has separable rank `1`. -/
theorem isSeparableRank_one (a : ℝ) (θ ψ : ℝ → ℝ) :
    IsSeparableRank 1 (fun vx vy ↦ a * θ vx * ψ vy) :=
  ⟨fun _ ↦ a, fun _ ↦ θ, fun _ ↦ ψ, fun vx vy ↦ by simp⟩

/-- Sum of separable rank-`r₁` and rank-`r₂` functions has separable rank at most `r₁ + r₂`. -/
theorem isSeparableRank_add {r₁ r₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSeparableRank r₁ f₁) (h₂ : IsSeparableRank r₂ f₂) :
    IsSeparableRank (r₁ + r₂) (fun vx vy ↦ f₁ vx vy + f₂ vx vy) := by
  rcases h₁ with ⟨α₁, θ₁, ψ₁, hf₁⟩
  rcases h₂ with ⟨α₂, θ₂, ψ₂, hf₂⟩
  refine ⟨Fin.addCases α₁ α₂, Fin.addCases θ₁ θ₂, Fin.addCases ψ₁ ψ₂, fun vx vy ↦ ?_⟩
  dsimp only
  rw [hf₁ vx vy, hf₂ vx vy, Fin.sum_univ_add]
  simp

/-- Monotonicity of separable rank: if `r₁ ≤ r₂`, a rank-`r₁` function is also rank-`r₂`. -/
theorem isSeparableRank_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {f : ℝ → ℝ → ℝ}
    (h : IsSeparableRank r₁ f) : IsSeparableRank r₂ f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h0 : IsSeparableRank k (fun _ _ ↦ 0) :=
    ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ by simp⟩
  simpa only [add_zero] using isSeparableRank_add h h0

/-- The 2D velocity Maxwellian distribution with number density `n`, bulk velocity `(ux, uy)`, and
temperature `T`. -/
noncomputable def maxwellian2D (n ux uy T : ℝ) (vx vy : ℝ) : ℝ :=
  (n / (2 * Real.pi * T)) * Real.exp (-((vx - ux) ^ 2 + (vy - uy) ^ 2) / (2 * T))

/-- Definitional expansion of `maxwellian2D`. -/
theorem maxwellian2D_def (n ux uy T : ℝ) :
    maxwellian2D n ux uy T = fun vx vy ↦
      (n / (2 * Real.pi * T)) * Real.exp (-((vx - ux) ^ 2 + (vy - uy) ^ 2) / (2 * T)) := by
  rfl

/-- Pointwise evaluation formula for `maxwellian2D`. -/
@[simp, grind =]
theorem maxwellian2D_apply (n ux uy T vx vy : ℝ) :
    maxwellian2D n ux uy T vx vy =
      (n / (2 * Real.pi * T)) * Real.exp (-((vx - ux) ^ 2 + (vy - uy) ^ 2) / (2 * T)) := by
  rfl

/-- Separable factorization of the 2D Maxwellian across `vx` and `vy`. -/
theorem maxwellian2D_eq_separable (n ux uy T vx vy : ℝ) :
    maxwellian2D n ux uy T vx vy =
      (n / (2 * Real.pi * T)) *
        Real.exp (-(vx - ux) ^ 2 / (2 * T)) *
        Real.exp (-(vy - uy) ^ 2 / (2 * T)) := by
  have hexp : -((vx - ux) ^ 2 + (vy - uy) ^ 2) / (2 * T) =
      -(vx - ux) ^ 2 / (2 * T) + -(vy - uy) ^ 2 / (2 * T) := by ring
  rw [maxwellian2D_apply, hexp, Real.exp_add, ← mul_assoc]

/-- The 2D Maxwellian distribution has separable rank `1`. -/
theorem isSeparableRank_one_maxwellian2D (n ux uy T : ℝ) :
    IsSeparableRank 1 (maxwellian2D n ux uy T) := by
  refine ⟨fun _ ↦ n / (2 * Real.pi * T),
    fun _ vx ↦ Real.exp (-(vx - ux) ^ 2 / (2 * T)),
    fun _ vy ↦ Real.exp (-(vy - uy) ^ 2 / (2 * T)), fun vx vy ↦ ?_⟩
  simpa using maxwellian2D_eq_separable n ux uy T vx vy

end SeparableRank

/-! ### 2. Column Augmentation, Block Diagonal Matrices, and Orthonormality -/

section BlockMatrices

/-- Horizontal concatenation `[A, B]` of two matrices with the same row dimension. -/
def augmentCols {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) : Matrix (Fin m) (Fin (r₁ + r₂)) ℝ :=
  Matrix.of fun i ↦ Fin.addCases (A i) (B i)

/-- Definitional expansion of `augmentCols`. -/
theorem augmentCols_def {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) :
    augmentCols A B = Matrix.of fun i ↦ Fin.addCases (A i) (B i) := by rfl

/-- Entrywise evaluation of `augmentCols`. -/
@[simp, grind =]
theorem augmentCols_apply {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j : Fin (r₁ + r₂)) :
    augmentCols A B i j = Fin.addCases (A i) (B i) j := by rfl

/-- Left-block column evaluation of `augmentCols`. -/
theorem augmentCols_apply_castAdd {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j : Fin r₁) :
    augmentCols A B i (Fin.castAdd r₂ j) = A i j := by
  rw [augmentCols_apply, Fin.addCases_left]

/-- Right-block column evaluation of `augmentCols`. -/
theorem augmentCols_apply_natAdd {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (j : Fin r₂) :
    augmentCols A B i (Fin.natAdd r₁ j) = B i j := by
  rw [augmentCols_apply, Fin.addCases_right]

/-- Block-diagonal direct sum `diag(S₁, S₂)` of two square matrices. -/
def blkdiag {r₁ r₂ : ℕ} (S₁ : Matrix (Fin r₁) (Fin r₁) ℝ)
    (S₂ : Matrix (Fin r₂) (Fin r₂) ℝ) : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℝ :=
  Matrix.of <| Fin.addCases
    (fun i ↦ Fin.addCases (S₁ i) (fun _ ↦ 0))
    (fun i ↦ Fin.addCases (fun _ ↦ 0) (S₂ i))

/-- Definitional expansion of `blkdiag`. -/
theorem blkdiag_def {r₁ r₂ : ℕ} (S₁ : Matrix (Fin r₁) (Fin r₁) ℝ)
    (S₂ : Matrix (Fin r₂) (Fin r₂) ℝ) :
    blkdiag S₁ S₂ = Matrix.of (Fin.addCases
      (fun i ↦ Fin.addCases (S₁ i) (fun _ ↦ 0))
      (fun i ↦ Fin.addCases (fun _ ↦ 0) (S₂ i))) := by rfl

/-- Entrywise evaluation of `blkdiag`. -/
@[simp, grind =]
theorem blkdiag_apply {r₁ r₂ : ℕ} (S₁ : Matrix (Fin r₁) (Fin r₁) ℝ)
    (S₂ : Matrix (Fin r₂) (Fin r₂) ℝ) (i j : Fin (r₁ + r₂)) :
    blkdiag S₁ S₂ i j = Fin.addCases
      (fun a ↦ Fin.addCases (S₁ a) (fun _ ↦ 0))
      (fun a ↦ Fin.addCases (fun _ ↦ 0) (S₂ a)) i j := by rfl

/-- Block-diagonal composition of two diagonal matrices equals the diagonal matrix of the
concatenated diagonal vectors. -/
theorem blkdiag_diagonal {r₁ r₂ : ℕ} (s₁ : Fin r₁ → ℝ) (s₂ : Fin r₂ → ℝ) :
    blkdiag (Matrix.diagonal s₁) (Matrix.diagonal s₂) = Matrix.diagonal (Fin.addCases s₁ s₂) := by
  ext i j
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b => simp [Matrix.diagonal_apply]
    | right b =>
      have hne : Fin.castAdd r₂ a ≠ Fin.natAdd r₁ b := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      simp [hne]
  | right a =>
    induction j using Fin.addCases with
    | left b =>
      have hne : Fin.natAdd r₁ a ≠ Fin.castAdd r₂ b := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simp [hne]
    | right b => simp [Matrix.diagonal_apply]

/-- Right-multiplication of `[U₁, U₂]` by `blkdiag S₁ S₂` acts blockwise as `[U₁ * S₁, U₂ * S₂]`. -/
theorem augmentCols_mul_blkdiag {m r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin m) (Fin r₁) ℝ) (U₂ : Matrix (Fin m) (Fin r₂) ℝ)
    (S₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (S₂ : Matrix (Fin r₂) (Fin r₂) ℝ) :
    augmentCols U₁ U₂ * blkdiag S₁ S₂ = augmentCols (U₁ * S₁) (U₂ * S₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  induction j using Fin.addCases with
  | left k => simp [augmentCols_apply, blkdiag_apply, Matrix.mul_apply]
  | right k => simp [augmentCols_apply, blkdiag_apply, Matrix.mul_apply]

/-- Inner product of two column-augmented matrices splits into the sum of block products:
`[A, B] * [C, D]ᵀ = A * Cᵀ + B * Dᵀ`. -/
theorem augmentCols_mul_transpose {m n r₁ r₂ : ℕ}
    (A : Matrix (Fin m) (Fin r₁) ℝ) (B : Matrix (Fin m) (Fin r₂) ℝ)
    (C : Matrix (Fin n) (Fin r₁) ℝ) (D : Matrix (Fin n) (Fin r₂) ℝ) :
    augmentCols A B * (augmentCols C D)ᵀ = A * Cᵀ + B * Dᵀ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_add]
  simp [augmentCols_apply]

/-- Key low-rank sum identity:
`[U₁, U₂] * blkdiag(S₁, S₂) * [V₁, V₂]ᵀ = U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ`. -/
theorem augmentCols_mul_blkdiag_mul_transpose {m n r₁ r₂ : ℕ}
    (U₁ : Matrix (Fin m) (Fin r₁) ℝ) (U₂ : Matrix (Fin m) (Fin r₂) ℝ)
    (S₁ : Matrix (Fin r₁) (Fin r₁) ℝ) (S₂ : Matrix (Fin r₂) (Fin r₂) ℝ)
    (V₁ : Matrix (Fin n) (Fin r₁) ℝ) (V₂ : Matrix (Fin n) (Fin r₂) ℝ) :
    augmentCols U₁ U₂ * blkdiag S₁ S₂ * (augmentCols V₁ V₂)ᵀ =
      U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ := by
  rw [augmentCols_mul_blkdiag, augmentCols_mul_transpose]

/-- For real matrices, `Q.IsOrthonormalCols` is equivalent to `Q.IsUnitaryCols`. -/
theorem isOrthonormalCols_iff_isUnitaryCols {m n : Type*} [Fintype m] [DecidableEq n]
    (Q : Matrix m n ℝ) : Q.IsOrthonormalCols ↔ Q.IsUnitaryCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isUnitaryCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Extract `Matrix.IsOrthonormalCols` from `Matrix.IsUnitaryCols` for a real matrix. -/
theorem isOrthonormalCols_of_isUnitaryCols {m n : Type*} [Fintype m] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Q.IsUnitaryCols) : Q.IsOrthonormalCols :=
  (isOrthonormalCols_iff_isUnitaryCols Q).mpr hQ

end BlockMatrices

/-! ### 3. QR-SVD Low-Rank Matrix Addition and Truncation -/

section QRSVD

/-- Combine thin QR orthonormal bases `Qx`, `Qy` and a small-core SVD `Dmid` into a compact SVD
in the full ambient dimensions. -/
def qrSvdCombine {m n k₁ k₂ r_mid : ℕ}
    (Qx : Matrix (Fin m) (Fin k₁) ℝ) (Qy : Matrix (Fin n) (Fin k₂) ℝ)
    (Dmid : Matrix.CompactSVD k₁ k₂ r_mid) : Matrix.CompactSVD m n r_mid :=
  ⟨Qx * Dmid.U, Dmid.s, Qy * Dmid.V⟩

/-- Definitional expansion of `qrSvdCombine`. -/
theorem qrSvdCombine_def {m n k₁ k₂ r_mid : ℕ}
    (Qx : Matrix (Fin m) (Fin k₁) ℝ) (Qy : Matrix (Fin n) (Fin k₂) ℝ)
    (Dmid : Matrix.CompactSVD k₁ k₂ r_mid) :
    qrSvdCombine Qx Qy Dmid = ⟨Qx * Dmid.U, Dmid.s, Qy * Dmid.V⟩ := by rfl

/-- Left singular vectors of `qrSvdCombine`. -/
@[simp, grind =]
theorem qrSvdCombine_U {m n k₁ k₂ r_mid : ℕ}
    (Qx : Matrix (Fin m) (Fin k₁) ℝ) (Qy : Matrix (Fin n) (Fin k₂) ℝ)
    (Dmid : Matrix.CompactSVD k₁ k₂ r_mid) :
    (qrSvdCombine Qx Qy Dmid).U = Qx * Dmid.U := by rfl

/-- Singular values of `qrSvdCombine`. -/
@[simp, grind =]
theorem qrSvdCombine_s {m n k₁ k₂ r_mid : ℕ}
    (Qx : Matrix (Fin m) (Fin k₁) ℝ) (Qy : Matrix (Fin n) (Fin k₂) ℝ)
    (Dmid : Matrix.CompactSVD k₁ k₂ r_mid) :
    (qrSvdCombine Qx Qy Dmid).s = Dmid.s := by rfl

/-- Right singular vectors of `qrSvdCombine`. -/
@[simp, grind =]
theorem qrSvdCombine_V {m n k₁ k₂ r_mid : ℕ}
    (Qx : Matrix (Fin m) (Fin k₁) ℝ) (Qy : Matrix (Fin n) (Fin k₂) ℝ)
    (Dmid : Matrix.CompactSVD k₁ k₂ r_mid) :
    (qrSvdCombine Qx Qy Dmid).V = Qy * Dmid.V := by rfl

/-- Reconstructed matrix of `qrSvdCombine`. -/
theorem qrSvdCombine_eval {m n k₁ k₂ r_mid : ℕ}
    (Qx : Matrix (Fin m) (Fin k₁) ℝ) (Qy : Matrix (Fin n) (Fin k₂) ℝ)
    (Dmid : Matrix.CompactSVD k₁ k₂ r_mid) :
    (qrSvdCombine Qx Qy Dmid).eval = Qx * Dmid.eval * Qyᵀ := by
  rw [Matrix.CompactSVD.eval_def, Matrix.CompactSVD.eval_def, qrSvdCombine_U, qrSvdCombine_s,
    qrSvdCombine_V, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Correctness of the QR-SVD addition step for general factorizations `A₁ = U₁ * S₁ * V₁ᵀ` and
`A₂ = U₂ * S₂ * V₂ᵀ`: combining thin QR factorizations of `[U₁, U₂]` and `[V₁, V₂]` with a
compact SVD of `Rx * blkdiag S₁ S₂ * Ryᵀ` produces a compact SVD of `A₁ + A₂`. -/
theorem qrSvdCombine_isCompactSVD_of_factors {m n r₁ r₂ k₁ k₂ r_mid : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin n) ℝ}
    {U₁ : Matrix (Fin m) (Fin r₁) ℝ} {U₂ : Matrix (Fin m) (Fin r₂) ℝ}
    {S₁ : Matrix (Fin r₁) (Fin r₁) ℝ} {S₂ : Matrix (Fin r₂) (Fin r₂) ℝ}
    {V₁ : Matrix (Fin n) (Fin r₁) ℝ} {V₂ : Matrix (Fin n) (Fin r₂) ℝ}
    {Qx : Matrix (Fin m) (Fin k₁) ℝ} {Rx : Matrix (Fin k₁) (Fin (r₁ + r₂)) ℝ}
    {Qy : Matrix (Fin n) (Fin k₂) ℝ} {Ry : Matrix (Fin k₂) (Fin (r₁ + r₂)) ℝ}
    {Dmid : Matrix.CompactSVD k₁ k₂ r_mid}
    (hA₁ : A₁ = U₁ * S₁ * V₁ᵀ) (hA₂ : A₂ = U₂ * S₂ * V₂ᵀ)
    (hQx_orth : Qx.IsOrthonormalCols) (hQx_eq : augmentCols U₁ U₂ = Qx * Rx)
    (hQy_orth : Qy.IsOrthonormalCols) (hQy_eq : augmentCols V₁ V₂ = Qy * Ry)
    (hDmid : Dmid.IsCompactSVD (Rx * blkdiag S₁ S₂ * Ryᵀ)) :
    (qrSvdCombine Qx Qy Dmid).IsCompactSVD (A₁ + A₂) := by
  rw [Matrix.CompactSVD.isCompactSVD_def] at hDmid ⊢
  rcases hDmid with ⟨hUmid, hVmid, hsmid, heval⟩
  refine ⟨hQx_orth.mul hUmid, hQy_orth.mul hVmid, hsmid, ?_⟩
  rw [qrSvdCombine_eval, ← heval, hA₁, hA₂, ← augmentCols_mul_blkdiag_mul_transpose, hQx_eq, hQy_eq,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Correctness of the QR-SVD addition step when both summands are given as `Matrix.CompactSVD`
decompositions. -/
theorem qrSvdCombine_isCompactSVD {m n r₁ r₂ k₁ k₂ r_mid : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin n) ℝ}
    {D₁ : Matrix.CompactSVD m n r₁} {D₂ : Matrix.CompactSVD m n r₂}
    {Qx : Matrix (Fin m) (Fin k₁) ℝ} {Rx : Matrix (Fin k₁) (Fin (r₁ + r₂)) ℝ}
    {Qy : Matrix (Fin n) (Fin k₂) ℝ} {Ry : Matrix (Fin k₂) (Fin (r₁ + r₂)) ℝ}
    {Dmid : Matrix.CompactSVD k₁ k₂ r_mid}
    (hD₁ : D₁.IsCompactSVD A₁) (hD₂ : D₂.IsCompactSVD A₂)
    (hQx_orth : Qx.IsOrthonormalCols) (hQx_eq : augmentCols D₁.U D₂.U = Qx * Rx)
    (hQy_orth : Qy.IsOrthonormalCols) (hQy_eq : augmentCols D₁.V D₂.V = Qy * Ry)
    (hDmid : Dmid.IsCompactSVD (Rx * blkdiag (Matrix.diagonal D₁.s) (Matrix.diagonal D₂.s) * Ryᵀ)) :
    (qrSvdCombine Qx Qy Dmid).IsCompactSVD (A₁ + A₂) := by
  have hA₁ : A₁ = D₁.U * Matrix.diagonal D₁.s * D₁.Vᵀ := by
    simpa only [Matrix.CompactSVD.eval_def] using hD₁.2.2.2
  have hA₂ : A₂ = D₂.U * Matrix.diagonal D₂.s * D₂.Vᵀ := by
    simpa only [Matrix.CompactSVD.eval_def] using hD₂.2.2.2
  exact qrSvdCombine_isCompactSVD_of_factors hA₁ hA₂ hQx_orth hQx_eq hQy_orth hQy_eq hDmid

/-- Existence of the exact QR-SVD sum representation for two compact SVDs `D₁` and `D₂` with
`r₁ + r₂ ≤ nv`: thin QR factorizations of `[D₁.U, D₂.U]` and `[D₁.V, D₂.V]` together with an
ordered thin SVD of `Rx * blkdiag(diag D₁.s, diag D₂.s) * Ryᵀ` yield a compact SVD of `A₁ + A₂`
of inner rank `r₁ + r₂` with nonincreasing singular values. -/
theorem exists_qrSvdAddExact {nv r₁ r₂ : ℕ} (hr : r₁ + r₂ ≤ nv)
    {A₁ A₂ : Matrix (Fin nv) (Fin nv) ℝ}
    {D₁ : Matrix.CompactSVD nv nv r₁} {D₂ : Matrix.CompactSVD nv nv r₂}
    (hD₁ : D₁.IsCompactSVD A₁) (hD₂ : D₂.IsCompactSVD A₂) :
    ∃ (Qx Qy : Matrix (Fin nv) (Fin (r₁ + r₂)) ℝ)
      (Rx Ry : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℝ)
      (Dmid : Matrix.CompactSVD (r₁ + r₂) (r₁ + r₂) (min (r₁ + r₂) (r₁ + r₂))),
      Qx.IsOrthonormalCols ∧ Qy.IsOrthonormalCols ∧
      Rx.IsUpperTriangular ∧ Ry.IsUpperTriangular ∧
      augmentCols D₁.U D₂.U = Qx * Rx ∧
      augmentCols D₁.V D₂.V = Qy * Ry ∧
      Dmid.IsOrderedThinSVD
        (Rx * blkdiag (Matrix.diagonal D₁.s) (Matrix.diagonal D₂.s) * Ryᵀ) ∧
      let D := (qrSvdCombine Qx Qy Dmid).castRank (min_self (r₁ + r₂))
      D.IsCompactSVD (A₁ + A₂) ∧ Antitone D.s := by
  obtain ⟨Qx, Rx, hQx_unit, hRx_tri, _, hQx_eq, _⟩ :=
    Matrix.exists_thin_qr_factorization hr (augmentCols D₁.U D₂.U)
  obtain ⟨Qy, Ry, hQy_unit, hRy_tri, _, hQy_eq, _⟩ :=
    Matrix.exists_thin_qr_factorization hr (augmentCols D₁.V D₂.V)
  have hQx_orth : Qx.IsOrthonormalCols := isOrthonormalCols_of_isUnitaryCols hQx_unit
  have hQy_orth : Qy.IsOrthonormalCols := isOrthonormalCols_of_isUnitaryCols hQy_unit
  obtain ⟨Dmid, hDmid⟩ := Matrix.exists_orderedThinSVD
    (Rx * blkdiag (Matrix.diagonal D₁.s) (Matrix.diagonal D₂.s) * Ryᵀ)
  refine ⟨Qx, Qy, Rx, Ry, Dmid, hQx_orth, hQy_orth, hRx_tri, hRy_tri, hQx_eq, hQy_eq, hDmid, ?_⟩
  have hcomb : (qrSvdCombine Qx Qy Dmid).IsCompactSVD (A₁ + A₂) :=
    qrSvdCombine_isCompactSVD hD₁ hD₂ hQx_orth hQx_eq hQy_orth hQy_eq hDmid.1
  refine ⟨hcomb.castRank (min_self (r₁ + r₂)), fun i j hij ↦ ?_⟩
  exact hDmid.2 (show Fin.cast (min_self (r₁ + r₂)).symm i ≤
    Fin.cast (min_self (r₁ + r₂)).symm j from hij)

/-- When `r₁ + r₂ = nv`, the exact QR-SVD sum construction yields an ordered thin SVD of
`A₁ + A₂` in `Matrix.CompactSVD nv nv (min nv nv)`. -/
theorem exists_qrSvdAddExact_isOrderedThinSVD {nv r₁ r₂ : ℕ} (hr : r₁ + r₂ = nv)
    {A₁ A₂ : Matrix (Fin nv) (Fin nv) ℝ}
    {D₁ : Matrix.CompactSVD nv nv r₁} {D₂ : Matrix.CompactSVD nv nv r₂}
    (hD₁ : D₁.IsCompactSVD A₁) (hD₂ : D₂.IsCompactSVD A₂) :
    ∃ D : Matrix.CompactSVD nv nv (min nv nv), D.IsOrderedThinSVD (A₁ + A₂) := by
  obtain ⟨Qx, Qy, Rx, Ry, Dmid, _, _, _, _, _, _, _, hD, hanti⟩ :=
    exists_qrSvdAddExact hr.le hD₁ hD₂
  have hcast : r₁ + r₂ = min nv nv := hr.trans (min_self nv).symm
  refine ⟨((qrSvdCombine Qx Qy Dmid).castRank (min_self (r₁ + r₂))).castRank hcast,
    hD.castRank hcast, fun i j hij ↦ ?_⟩
  exact hanti (show Fin.cast hcast.symm i ≤ Fin.cast hcast.symm j from hij)

/-- Number of singular values strictly exceeding the truncation tolerance `tol`. -/
noncomputable def svdKeepCount {r : ℕ} (s : Fin r → ℝ) (tol : ℝ) : ℕ :=
  (@Finset.filter (Fin r) (fun i ↦ tol < s i) (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `svdKeepCount`. -/
theorem svdKeepCount_def {r : ℕ} (s : Fin r → ℝ) (tol : ℝ) :
    svdKeepCount s tol =
      (@Finset.filter (Fin r) (fun i ↦ tol < s i) (Classical.decPred _) Finset.univ).card := by
  rfl

/-- `svdKeepCount s tol` never exceeds the ambient rank `r`. -/
theorem svdKeepCount_le {r : ℕ} (s : Fin r → ℝ) (tol : ℝ) :
    svdKeepCount s tol ≤ r := by
  rw [svdKeepCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)

/-- When `s` is antitone, `(i : ℕ) < svdKeepCount s tol` iff `tol < s i`. -/
theorem lt_svdKeepCount_iff {r : ℕ} {s : Fin r → ℝ} (hs : Antitone s) (tol : ℝ) (i : Fin r) :
    (i : ℕ) < svdKeepCount s tol ↔ tol < s i := by
  rw [svdKeepCount_def]
  set S := @Finset.filter (Fin r) (fun j ↦ tol < s j) (Classical.decPred _) Finset.univ
  constructor
  · intro hi
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < (i : ℕ)) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      exact hnot (lt_of_lt_of_le hj.2 (hs (Fin.le_def.mpr (Nat.le_of_not_lt hge))))
    have hle : S.card ≤ (i : ℕ) :=
      (Finset.card_le_card hsub).trans_eq (by rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le])
    exact Nat.not_lt_of_ge hle hi
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) ≤ (i : ℕ)) ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, lt_of_lt_of_le hi (hs (Fin.le_def.mpr hj.2))⟩
    have hcard_le :
        (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) ≤ (i : ℕ))).card = (i : ℕ) + 1 := by
      have heq : (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) ≤ (i : ℕ))) =
          Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < (i : ℕ) + 1) := by
        ext j; simp
      rw [heq, Fin.card_filter_val_lt, min_eq_right i.isLt]
    have hle := Finset.card_le_card hsub
    rw [hcard_le] at hle
    exact hle

/-- When `s` is antitone, `svdKeepCount s tol ≤ (i : ℕ)` iff `s i ≤ tol`. -/
theorem svdKeepCount_le_iff {r : ℕ} {s : Fin r → ℝ} (hs : Antitone s) (tol : ℝ) (i : Fin r) :
    svdKeepCount s tol ≤ (i : ℕ) ↔ s i ≤ tol := by
  rw [← not_lt, ← not_lt]
  exact not_congr (lt_svdKeepCount_iff hs tol i)

/-- Truncate a compact SVD to its leading `k ≤ r` singular triplets. -/
def truncateCompactSVD {m n r : ℕ} (D : Matrix.CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    Matrix.CompactSVD m n k :=
  ⟨D.U.submatrix id (Fin.castLE hk), D.s ∘ Fin.castLE hk, D.V.submatrix id (Fin.castLE hk)⟩

/-- Definitional expansion of `truncateCompactSVD`. -/
theorem truncateCompactSVD_def {m n r : ℕ} (D : Matrix.CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    truncateCompactSVD D k hk =
      ⟨D.U.submatrix id (Fin.castLE hk), D.s ∘ Fin.castLE hk,
        D.V.submatrix id (Fin.castLE hk)⟩ := by rfl

/-- Left singular vectors of `truncateCompactSVD`. -/
@[simp, grind =]
theorem truncateCompactSVD_U {m n r : ℕ} (D : Matrix.CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    (truncateCompactSVD D k hk).U = D.U.submatrix id (Fin.castLE hk) := by rfl

/-- Singular values of `truncateCompactSVD`. -/
@[simp, grind =]
theorem truncateCompactSVD_s {m n r : ℕ} (D : Matrix.CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    (truncateCompactSVD D k hk).s = D.s ∘ Fin.castLE hk := by rfl

/-- Right singular vectors of `truncateCompactSVD`. -/
@[simp, grind =]
theorem truncateCompactSVD_V {m n r : ℕ} (D : Matrix.CompactSVD m n r) (k : ℕ) (hk : k ≤ r) :
    (truncateCompactSVD D k hk).V = D.V.submatrix id (Fin.castLE hk) := by rfl

private lemma isOrthonormalCols_submatrix_castLE {m r k : ℕ} (hk : k ≤ r)
    {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix id (Fin.castLE hk)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext i j
  have hQij := congrArg
    (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M (Fin.castLE hk i) (Fin.castLE hk j)) hQ
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Fin.castLE_inj] using hQij

/-- Truncating a compact SVD preserves `IsCompactSVD` for its evaluated matrix. -/
theorem truncateCompactSVD_isCompactSVD {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k : ℕ) (hk : k ≤ r) :
    (truncateCompactSVD D k hk).IsCompactSVD (truncateCompactSVD D k hk).eval := by
  rw [Matrix.CompactSVD.isCompactSVD_def] at hD ⊢
  refine ⟨isOrthonormalCols_submatrix_castLE hk hD.1,
    isOrthonormalCols_submatrix_castLE hk hD.2.1,
    fun i ↦ hD.2.2.1 (Fin.castLE hk i), rfl⟩

/-- Truncate a compact SVD by keeping only singular values strictly exceeding `tol`. -/
noncomputable def qrSvdTruncate {m n r : ℕ} (D : Matrix.CompactSVD m n r) (tol : ℝ) :
    Matrix.CompactSVD m n (svdKeepCount D.s tol) :=
  truncateCompactSVD D (svdKeepCount D.s tol) (svdKeepCount_le D.s tol)

/-- Definitional expansion of `qrSvdTruncate`. -/
theorem qrSvdTruncate_def {m n r : ℕ} (D : Matrix.CompactSVD m n r) (tol : ℝ) :
    qrSvdTruncate D tol =
      truncateCompactSVD D (svdKeepCount D.s tol) (svdKeepCount_le D.s tol) := by rfl

/-- Left singular vectors of `qrSvdTruncate`. -/
@[simp, grind =]
theorem qrSvdTruncate_U {m n r : ℕ} (D : Matrix.CompactSVD m n r) (tol : ℝ) :
    (qrSvdTruncate D tol).U = D.U.submatrix id (Fin.castLE (svdKeepCount_le D.s tol)) := by rfl

/-- Singular values of `qrSvdTruncate`. -/
@[simp, grind =]
theorem qrSvdTruncate_s {m n r : ℕ} (D : Matrix.CompactSVD m n r) (tol : ℝ) :
    (qrSvdTruncate D tol).s = D.s ∘ Fin.castLE (svdKeepCount_le D.s tol) := by rfl

/-- Right singular vectors of `qrSvdTruncate`. -/
@[simp, grind =]
theorem qrSvdTruncate_V {m n r : ℕ} (D : Matrix.CompactSVD m n r) (tol : ℝ) :
    (qrSvdTruncate D tol).V = D.V.submatrix id (Fin.castLE (svdKeepCount_le D.s tol)) := by rfl

/-- `qrSvdTruncate` yields a valid `CompactSVD` of its own evaluated matrix. -/
theorem qrSvdTruncate_isCompactSVD {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (tol : ℝ) :
    (qrSvdTruncate D tol).IsCompactSVD (qrSvdTruncate D tol).eval :=
  truncateCompactSVD_isCompactSVD hD (svdKeepCount D.s tol) (svdKeepCount_le D.s tol)

/-- When `D.s` is antitone, every retained singular value in `qrSvdTruncate D tol` is strictly
greater than `tol`. -/
theorem qrSvdTruncate_gt_tol {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    (hanti : Antitone D.s) (tol : ℝ) (i : Fin (svdKeepCount D.s tol)) :
    tol < (qrSvdTruncate D tol).s i :=
  (lt_svdKeepCount_iff hanti tol (Fin.castLE (svdKeepCount_le D.s tol) i)).mp i.isLt

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- Exact squared Frobenius error identity for truncating a compact SVD `D` to its first `k ≤ r`
singular triplets. -/
theorem frobenius_norm_sub_truncateCompactSVD_sq {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (k : ℕ) (hk : k ≤ r) :
    ‖A - (truncateCompactSVD D k hk).eval‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), D.s j ^ 2 := by
  let Dtail : Matrix.CompactSVD m n r :=
    ⟨D.U, fun j ↦ if k ≤ (j : ℕ) then D.s j else 0, D.V⟩
  have hDtail : Dtail.IsCompactSVD (A - (truncateCompactSVD D k hk).eval) := by
    refine ⟨hD.1, hD.2.1, fun j ↦ ?_, ?_⟩
    · dsimp [Dtail]
      split_ifs
      · exact hD.2.2.1 j
      · exact le_rfl
    · ext i p
      rw [Matrix.sub_apply, hD.2.2.2, Matrix.CompactSVD.eval_apply,
        Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply]
      have htrunc : (∑ j : Fin k, D.U i (Fin.castLE hk j) * D.s (Fin.castLE hk j) *
            D.V p (Fin.castLE hk j)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k),
            D.U i j * D.s j * D.V p j := by
        refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hab; exact Fin.castLE_injective hk hab
        · intro j hj
          rw [Finset.mem_filter] at hj
          exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro _ _; rfl
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r)))
        (p := fun j : Fin r ↦ (j : ℕ) < k) (f := fun j : Fin r ↦ D.U i j * D.s j * D.V p j)
      rw [← hsplit, truncateCompactSVD_U, truncateCompactSVD_s, truncateCompactSVD_V]
      simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [htrunc, add_sub_cancel_left, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [Dtail]
      split_ifs with hlt hle
      · omega
      · simp
      · simp
      · omega
  rw [frobenius_norm_sq_eq_sum_sq, ← hDtail.sum_sq_eq_sum_sq_entries, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [Dtail]
  split_ifs <;> simp

private lemma card_filter_ge_fin {r k : ℕ} (hk : k ≤ r) :
    (Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ))).card = r - k := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r))) (p := fun j : Fin r ↦ (j : ℕ) < k)
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hk] at hsum
  have hnot : (Finset.univ.filter (fun j : Fin r ↦ ¬ (j : ℕ) < k)) =
      Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)) := by
    ext j; simp [not_lt]
  rw [hnot] at hsum
  omega

open scoped Matrix.Norms.Frobenius in
/-- Frobenius error bound for SVD truncation at tolerance `tol ≥ 0`: dropping all singular values
`≤ tol` from an ordered compact SVD of rank `r` leaves Frobenius error at most
`√((r - r_trunc) * tol ^ 2) ≤ √r * tol`. -/
theorem qrSvdTruncate_frobenius_error_le {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) (hanti : Antitone D.s)
    {tol : ℝ} (htol : 0 ≤ tol) :
    ‖A - (qrSvdTruncate D tol).eval‖ ≤
      Real.sqrt ((r - svdKeepCount D.s tol : ℕ) * tol ^ 2) ∧
    Real.sqrt ((r - svdKeepCount D.s tol : ℕ) * tol ^ 2) ≤ Real.sqrt r * tol := by
  let k := svdKeepCount D.s tol
  have hk : k ≤ r := svdKeepCount_le D.s tol
  have hsq : ‖A - (qrSvdTruncate D tol).eval‖ ^ 2 ≤ ((r - k : ℕ) : ℝ) * tol ^ 2 := by
    rw [qrSvdTruncate_def, frobenius_norm_sub_truncateCompactSVD_sq hD k hk]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), D.s j ^ 2
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), tol ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_filter] at hj
          exact pow_le_pow_left₀ (hD.2.2.1 j) ((svdKeepCount_le_iff hanti tol j).mp hj.2) 2
      _ = ((r - k : ℕ) : ℝ) * tol ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_ge_fin hk]
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  · have hle : ((r - k : ℕ) : ℝ) * tol ^ 2 ≤ (r : ℝ) * tol ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r k)) (sq_nonneg tol)
    calc Real.sqrt (((r - k : ℕ) : ℝ) * tol ^ 2)
        ≤ Real.sqrt ((r : ℝ) * tol ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt r * Real.sqrt (tol ^ 2) := Real.sqrt_mul (Nat.cast_nonneg r) (tol ^ 2)
      _ = Real.sqrt r * tol := by rw [Real.sqrt_sq htol]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius error bound for `Matrix.truncatedSVD` at tolerance `tol ≥ 0` via
`Matrix.frobenius_norm_sub_truncatedSVD`. -/
theorem frobenius_norm_sub_truncatedSVD_tol_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {tol : ℝ} (htol : 0 ≤ tol) :
    let s : Fin (min m n) → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i
    let k : ℕ := svdKeepCount s tol
    ‖A - A.truncatedSVD k‖ ≤ Real.sqrt ((min m n - k : ℕ) * tol ^ 2) ∧
    Real.sqrt ((min m n - k : ℕ) * tol ^ 2) ≤ Real.sqrt (min m n) * tol := by
  intro s k
  have hs_anti : Antitone s := fun i j hij ↦ (Matrix.toEuclideanLin A).singularValues_antitone hij
  have hs_nonneg : ∀ i : Fin (min m n), 0 ≤ s i :=
    fun i ↦ (Matrix.toEuclideanLin A).singularValues_nonneg i
  have hk : k ≤ min m n := svdKeepCount_le s tol
  let r' := min (Fintype.card (Fin n)) (Fintype.card (Fin m))
  have hr' : r' = min m n := by simp [r', min_comm]
  have herr := PaperLib.Matrix.frobenius_norm_sub_truncatedSVD A k
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin r' ↦ k ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin A).singularValues j) ^ 2) ≤ ((min m n - k : ℕ) : ℝ) * tol ^ 2 := by
    have hcard : (Finset.univ.filter (fun j : Fin r' ↦ k ≤ (j : ℕ))).card = min m n - k := by
      rw [card_filter_ge_fin (hr'.symm ▸ hk), hr']
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin r' ↦ k ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin A).singularValues j) ^ 2)
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin r' ↦ k ≤ (j : ℕ)), tol ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_filter] at hj
          let j' : Fin (min m n) := Fin.cast hr' j
          have hle : s j' ≤ tol :=
            (svdKeepCount_le_iff hs_anti tol j').mp (by simpa [j'] using hj.2)
          exact pow_le_pow_left₀ (hs_nonneg j') hle 2
      _ = ((min m n - k : ℕ) : ℝ) * tol ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  constructor
  · rw [herr]
    exact Real.sqrt_le_sqrt hsum
  · have hle : ((min m n - k : ℕ) : ℝ) * tol ^ 2 ≤ ((min m n : ℕ) : ℝ) * tol ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le (min m n) k)) (sq_nonneg tol)
    calc Real.sqrt (((min m n - k : ℕ) : ℝ) * tol ^ 2)
        ≤ Real.sqrt (((min m n : ℕ) : ℝ) * tol ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((min m n : ℕ) : ℝ) * Real.sqrt (tol ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg (min m n)) (tol ^ 2)
      _ = Real.sqrt (min m n) * tol := by rw [Real.sqrt_sq htol, Nat.cast_min]

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.truncatedSVD` at rank `svdKeepCount D.s tol` achieves Frobenius error no larger than
`qrSvdTruncate D tol`. -/
theorem frobenius_norm_sub_truncatedSVD_le_qrSvdTruncate {m n r : ℕ}
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD A) (hanti : Antitone D.s) {tol : ℝ} (htol : 0 ≤ tol) :
    ‖A - A.truncatedSVD (svdKeepCount D.s tol)‖ ≤
      Real.sqrt ((r - svdKeepCount D.s tol : ℕ) * tol ^ 2) := by
  let T := qrSvdTruncate D tol
  have hrank : T.eval.rank ≤ svdKeepCount D.s tol := by
    rw [Matrix.CompactSVD.eval_def]
    calc (T.U * Matrix.diagonal T.s * T.Vᵀ).rank
        ≤ (T.U * Matrix.diagonal T.s).rank := Matrix.rank_mul_le_left _ _
      _ ≤ T.U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin (svdKeepCount D.s tol)) := T.U.rank_le_card_width
      _ = svdKeepCount D.s tol := Fintype.card_fin _
  exact (PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le A hrank).trans
    (qrSvdTruncate_frobenius_error_le hD hanti htol).1

end QRSVD

/-! ### 4. Low-Rank Double Integral (LRDI) -/

section LRDI

/-- Full-grid 2D velocity Riemann sum `hv^2 * ∑ m, ∑ n, C m n`. -/
def gridDoubleIntegral {nv : ℕ} (hv : ℝ) (C : Matrix (Fin nv) (Fin nv) ℝ) : ℝ :=
  hv ^ 2 * ∑ m : Fin nv, ∑ n : Fin nv, C m n

/-- Definitional expansion of `gridDoubleIntegral`. -/
theorem gridDoubleIntegral_def {nv : ℕ} (hv : ℝ) (C : Matrix (Fin nv) (Fin nv) ℝ) :
    gridDoubleIntegral hv C = hv ^ 2 * ∑ m : Fin nv, ∑ n : Fin nv, C m n := by rfl

/-- Low-Rank Double Integral (LRDI) evaluating the 2D velocity Riemann sum of `U * S * Vᵀ` by
integrating each 1D factor column separately before contracting with the core matrix `S`. -/
def lrdi {nv r₁ r₂ : ℕ} (hv : ℝ) (U : Matrix (Fin nv) (Fin r₁) ℝ)
    (S : Matrix (Fin r₁) (Fin r₂) ℝ) (V : Matrix (Fin nv) (Fin r₂) ℝ) : ℝ :=
  ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂,
    (hv * ∑ m : Fin nv, U m l₁) * S l₁ l₂ * (hv * ∑ n : Fin nv, V n l₂)

/-- Definitional expansion of `lrdi`. -/
theorem lrdi_def {nv r₁ r₂ : ℕ} (hv : ℝ) (U : Matrix (Fin nv) (Fin r₁) ℝ)
    (S : Matrix (Fin r₁) (Fin r₂) ℝ) (V : Matrix (Fin nv) (Fin r₂) ℝ) :
    lrdi hv U S V =
      ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂,
        (hv * ∑ m : Fin nv, U m l₁) * S l₁ l₂ * (hv * ∑ n : Fin nv, V n l₂) := by rfl

/-- Factor out `hv^2` from `lrdi`. -/
theorem lrdi_eq_sq_mul {nv r₁ r₂ : ℕ} (hv : ℝ) (U : Matrix (Fin nv) (Fin r₁) ℝ)
    (S : Matrix (Fin r₁) (Fin r₂) ℝ) (V : Matrix (Fin nv) (Fin r₂) ℝ) :
    lrdi hv U S V =
      hv ^ 2 * ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂,
        (∑ m : Fin nv, U m l₁) * S l₁ l₂ * (∑ n : Fin nv, V n l₂) := by
  have hterm (l₁ : Fin r₁) (l₂ : Fin r₂) :
      (hv * ∑ m : Fin nv, U m l₁) * S l₁ l₂ * (hv * ∑ n : Fin nv, V n l₂) =
        hv ^ 2 * ((∑ m : Fin nv, U m l₁) * S l₁ l₂ * (∑ n : Fin nv, V n l₂)) := by ring
  rw [lrdi_def]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Equivalence between `lrdi` and the full-grid velocity double integral `gridDoubleIntegral`. -/
theorem lrdi_eq_gridDoubleIntegral {nv r₁ r₂ : ℕ} (hv : ℝ)
    (U : Matrix (Fin nv) (Fin r₁) ℝ) (S : Matrix (Fin r₁) (Fin r₂) ℝ)
    (V : Matrix (Fin nv) (Fin r₂) ℝ) :
    lrdi hv U S V = gridDoubleIntegral hv (U * S * Vᵀ) := by
  rw [lrdi_eq_sq_mul, gridDoubleIntegral_def]
  congr 1
  calc ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂,
        (∑ m : Fin nv, U m l₁) * S l₁ l₂ * (∑ n : Fin nv, V n l₂)
      = ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂,
          ∑ m : Fin nv, ∑ n : Fin nv, U m l₁ * S l₁ l₂ * V n l₂ := by
        refine Fintype.sum_congr _ _ fun l₁ ↦ Fintype.sum_congr _ _ fun l₂ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Fintype.sum_congr _ _ fun m ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ l₁ : Fin r₁, ∑ m : Fin nv, ∑ l₂ : Fin r₂, ∑ n : Fin nv,
          U m l₁ * S l₁ l₂ * V n l₂ := by
        refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_comm
    _ = ∑ m : Fin nv, ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂, ∑ n : Fin nv,
          U m l₁ * S l₁ l₂ * V n l₂ := Finset.sum_comm
    _ = ∑ m : Fin nv, ∑ l₁ : Fin r₁, ∑ n : Fin nv, ∑ l₂ : Fin r₂,
          U m l₁ * S l₁ l₂ * V n l₂ := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_comm
    _ = ∑ m : Fin nv, ∑ n : Fin nv, ∑ l₁ : Fin r₁, ∑ l₂ : Fin r₂,
          U m l₁ * S l₁ l₂ * V n l₂ := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ m : Fin nv, ∑ n : Fin nv, (U * S * Vᵀ) m n := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact Finset.sum_comm

/-- Low-Rank Double Integral specialized to a `Matrix.CompactSVD`. -/
def lrdiCompact {nv r : ℕ} (hv : ℝ) (D : Matrix.CompactSVD nv nv r) : ℝ :=
  lrdi hv D.U (Matrix.diagonal D.s) D.V

/-- Definitional expansion of `lrdiCompact`. -/
theorem lrdiCompact_def {nv r : ℕ} (hv : ℝ) (D : Matrix.CompactSVD nv nv r) :
    lrdiCompact hv D = lrdi hv D.U (Matrix.diagonal D.s) D.V := by rfl

/-- Diagonal simplification of `lrdiCompact` to a single sum over the rank index. -/
theorem lrdiCompact_eq_sum {nv r : ℕ} (hv : ℝ) (D : Matrix.CompactSVD nv nv r) :
    lrdiCompact hv D =
      ∑ l : Fin r, (hv * ∑ m : Fin nv, D.U m l) * D.s l * (hv * ∑ n : Fin nv, D.V n l) := by
  rw [lrdiCompact_def, lrdi_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [Matrix.diagonal_apply]

/-- `lrdiCompact hv D` equals `gridDoubleIntegral hv D.eval`. -/
theorem lrdiCompact_eq_gridDoubleIntegral {nv r : ℕ} (hv : ℝ)
    (D : Matrix.CompactSVD nv nv r) :
    lrdiCompact hv D = gridDoubleIntegral hv D.eval := by
  rw [lrdiCompact_def, Matrix.CompactSVD.eval_def, lrdi_eq_gridDoubleIntegral]

/-- If `D` is a compact SVD of `C`, then `lrdiCompact hv D = gridDoubleIntegral hv C`. -/
theorem lrdiCompact_eq_gridDoubleIntegral_of_isCompactSVD {nv r : ℕ} (hv : ℝ)
    {D : Matrix.CompactSVD nv nv r} {C : Matrix (Fin nv) (Fin nv) ℝ}
    (hD : D.IsCompactSVD C) :
    lrdiCompact hv D = gridDoubleIntegral hv C := by
  rw [lrdiCompact_eq_gridDoubleIntegral, ← hD.2.2.2]

end LRDI

/-! ### 5. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete nonzero rank-`1` witness for the 2D Maxwellian separable representation. -/
theorem exists_isSeparableRank_one_maxwellian2D_witness :
    ∃ f : ℝ → ℝ → ℝ, IsSeparableRank 1 f ∧ f 0 0 ≠ 0 :=
  ⟨maxwellian2D 1 0 0 1, isSeparableRank_one_maxwellian2D 1 0 0 1, by
    simp [Real.pi_ne_zero]⟩

open scoped Matrix.Norms.Frobenius in
/-- Explicit non-diagonal `Fin 2` witness exercising QR-SVD addition, tolerance-`1`
truncation, Frobenius error bound, and LRDI evaluation via `Matrix.givensFinTwo`. -/
theorem exists_qrSvdAdd_truncate_lrdi_fin_two :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (D₁ D₂ : Matrix.CompactSVD 2 2 1)
      (D : Matrix.CompactSVD 2 2 2),
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₁ + A₂ ≠ 0 ∧
      D₁.IsCompactSVD A₁ ∧ D₂.IsCompactSVD A₂ ∧
      D.IsOrderedThinSVD (A₁ + A₂) ∧
      svdKeepCount D.s 1 = 1 ∧
      (qrSvdTruncate D 1).eval = A₁ ∧
      ‖(A₁ + A₂) - (qrSvdTruncate D 1).eval‖ ≤ Real.sqrt ((2 - 1 : ℕ) * (1 : ℝ) ^ 2) ∧
      lrdiCompact (1 / 2) D = gridDoubleIntegral (1 / 2) (A₁ + A₂) ∧
      lrdiCompact (1 / 2) D ≠ 0 := by
  let Q := Matrix.givensFinTwo
  have hQ_orth : Q.IsOrthonormalCols := Matrix.isOrthonormalCols_givensFinTwo
  let u₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ Q i 0
  let u₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ Q i 1
  let D₁ : Matrix.CompactSVD 2 2 1 := ⟨u₁, fun _ ↦ 2, u₁⟩
  let D₂ : Matrix.CompactSVD 2 2 1 := ⟨u₂, fun _ ↦ 1 / 2, u₂⟩
  have hu₁_orth : u₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    have hQQ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
      (Matrix.isOrthonormalCols_iff.mp hQ_orth)
    simpa [u₁, Matrix.mul_apply, Matrix.transpose_apply] using hQQ
  have hu₂_orth : u₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    have hQQ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1)
      (Matrix.isOrthonormalCols_iff.mp hQ_orth)
    simpa [u₂, Matrix.mul_apply, Matrix.transpose_apply] using hQQ
  have hD₁ : D₁.IsCompactSVD D₁.eval := ⟨hu₁_orth, hu₁_orth, fun _ ↦ by norm_num, rfl⟩
  have hD₂ : D₂.IsCompactSVD D₂.eval := ⟨hu₂_orth, hu₂_orth, fun _ ↦ by norm_num, rfl⟩
  have haug : augmentCols D₁.U D₂.U = Q := by
    ext i j
    fin_cases j
    · exact augmentCols_apply_castAdd D₁.U D₂.U i 0
    · exact augmentCols_apply_natAdd D₁.U D₂.U i 0
  let S_mid : Matrix (Fin 2) (Fin 2) ℝ :=
    1 * blkdiag (Matrix.diagonal D₁.s) (Matrix.diagonal D₂.s) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  let Dmid : Matrix.CompactSVD 2 2 2 := ⟨1, ![2, 1 / 2], 1⟩
  have hS_mid : S_mid = Matrix.diagonal ![2, 1 / 2] := by
    simp only [S_mid, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, blkdiag_diagonal]
    congr 1
    ext j
    fin_cases j <;> rfl
  have hDmid : Dmid.IsCompactSVD S_mid := by
    refine ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [Dmid]
    · rw [hS_mid, Matrix.CompactSVD.eval_def]
      simp [Dmid]
  let D := qrSvdCombine Q Q Dmid
  have hD_compact : D.IsCompactSVD (D₁.eval + D₂.eval) :=
    qrSvdCombine_isCompactSVD hD₁ hD₂ hQ_orth (by rw [haug, Matrix.mul_one])
      hQ_orth (by rw [haug, Matrix.mul_one]) hDmid
  have hD_anti : Antitone D.s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [D, Dmid]; norm_num
  have hD_thin : D.IsOrderedThinSVD (D₁.eval + D₂.eval) := ⟨hD_compact, hD_anti⟩
  have hkeep : svdKeepCount D.s 1 = 1 := by
    rw [svdKeepCount_def]
    have hfilt : @Finset.filter (Fin 2) (fun i ↦ (1 : ℝ) < D.s i)
        (Classical.decPred _) Finset.univ = {0} := by
      ext i
      fin_cases i <;> simp [D, Dmid]; norm_num
    rw [hfilt, Finset.card_singleton]
  have htrunc_eval : (qrSvdTruncate D 1).eval = D₁.eval := by
    ext i j
    rw [Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply]
    have hsum1 : ∀ f : Fin (svdKeepCount D.s 1) → ℝ,
        (∑ k : Fin (svdKeepCount D.s 1), f k) = f ⟨0, by rw [hkeep]; decide⟩ := by
      intro f
      have : ∀ x : Fin (svdKeepCount D.s 1), x = ⟨0, by rw [hkeep]; decide⟩ := by
        intro x; ext; have := x.isLt; omega
      rw [Finset.sum_eq_single ⟨0, by rw [hkeep]; decide⟩ (fun b _ hb ↦ absurd (this b) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hsum1]
    simp [D, Dmid, D₁, u₁, Q]
  have hA₁_ne : D₁.eval ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [D₁, u₁, Q, Matrix.CompactSVD.eval_apply, Matrix.givensFinTwo_def] at h00
  have hA₂_ne : D₂.eval ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [D₂, u₂, Q, Matrix.CompactSVD.eval_apply, Matrix.givensFinTwo_def] at h00
  have hsum_ne : D₁.eval + D₂.eval ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [D₁, D₂, u₁, u₂, Q, Matrix.CompactSVD.eval_apply, Matrix.givensFinTwo_def] at h00
    norm_num at h00
  have herr : ‖(D₁.eval + D₂.eval) - (qrSvdTruncate D 1).eval‖ ≤
      Real.sqrt ((2 - 1 : ℕ) * (1 : ℝ) ^ 2) := by
    simpa only [hkeep] using (qrSvdTruncate_frobenius_error_le hD_compact hD_anti zero_le_one).1
  have hlrdi_eq : lrdiCompact (1 / 2) D = gridDoubleIntegral (1 / 2) (D₁.eval + D₂.eval) :=
    lrdiCompact_eq_gridDoubleIntegral_of_isCompactSVD (1 / 2) hD_compact
  have hlrdi_ne : lrdiCompact (1 / 2) D ≠ 0 := by
    rw [lrdiCompact_eq_sum]
    simp [D, Dmid, Q, Matrix.givensFinTwo_def, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨D₁.eval, D₂.eval, D₁, D₂, D, hA₁_ne, hA₂_ne, hsum_ne, hD₁, hD₂, hD_thin,
    hkeep, htrunc_eval, herr, hlrdi_eq, hlrdi_ne⟩

end Witnesses

end Papers.arxiv_2508_16564
