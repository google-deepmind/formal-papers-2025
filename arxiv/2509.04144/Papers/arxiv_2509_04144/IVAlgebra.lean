module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2509_04144.Arrowhead
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.RingTheory.Polynomial.Roots

/-!
# Instrumental Variables Projection Algebra, Block Reductions, and Spectral Arrowhead Reduction

Finite-sample linear-algebraic and spectral identities connecting the conditional likelihood-ratio
(CLR) statistic `LR(β₀)` in instrumental variables regression to the smallest root `μ_min(λ, q)` of
the arrowhead characteristic polynomial from Malte Londschien, *The exact distribution of the
conditional likelihood-ratio test in instrumental variables regression* (`arXiv:2509.04144v2`).

## Main declarations & source correspondence (`main.tex`)

- `main.tex:81`: `projMat`, `annihilatorMat`, `projMat_add_annihilatorMat`, `projMat_transpose`,
  `annihilatorMat_transpose`, `projMat_isHermitian`, `annihilatorMat_isHermitian`,
  `projMat_mul_self`, `annihilatorMat_mul_self`, `projMat_mul_annihilatorMat`,
  `annihilatorMat_mul_projMat`, `projMat_posSemidef`, `annihilatorMat_posSemidef`.
- `main.tex:88-99`: `arStat`, `limlMinStat`, `clrStat`, `xTilde`, `concMatrix`, `symConcMatrix`,
  `orderedEigenvalues`, `monotone_orderedEigenvalues`, `orderedEigenvalues_nonneg`,
  `orderedEigenvalues_eq_of_charpoly_eq`, `orderedEigenvalues_diagonal_eq`,
  `orderedEigenvalues_orthogonal_conj`, `charpoly_eq_prod_orderedEigenvalues`,
  `det_sub_eq_prod_orderedEigenvalues`.
- `\label{eq:clr1}` (`main.tex:110-121`): `colConcat`, `clrBlockElimLeft`, `clrBlockElimRight`,
  `eq_clr1`.
- `\label{eq:clr2}` (`main.tex:122-133`): `eps_dotProduct_annihilatorMat_mulVec_xTilde_eq_zero`,
  `eq_clr2`.
- `main.tex:105-160`: `sigmaFromWhiten`, `minEigenvalue`, `clrFunctional`,
  `continuousOn_sigmaFromWhiten`, `continuousOn_minEigenvalue`, `continuousOn_clrFunctional`,
  `symConcMatrix_eq_whiten_transpose_mul_whiten`, `concMatrix_similarity`,
  `orderedEigenvalues_concMatrix_eq`, `limlMinStat_eq_minEigenvalue_sigma`,
  `clrStat_eq_clrFunctional`.
- `\label{theorem:1}` & Section 3 (`main.tex:151-175, 271`):
  `exists_orthonormal_spectral_reduction`, `orderedEigenvalues_arrowheadMatrix_interlacing`,
  `orderedEigenvalues_sigmaFromWhiten_interlacing`.
-/

@[expose] public section

open Filter Finset Matrix Real Set Topology WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2509_04144

noncomputable section

/-! ### Section 1: Projection and Annihilator Matrices (`main.tex:81`) -/

/-- Orthogonal projection matrix `P_Z = Z (Zᵀ Z)⁻¹ Zᵀ` (`main.tex:81`). -/
def projMat {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Z * (Zᵀ * Z)⁻¹ * Zᵀ
theorem projMat_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    projMat Z = Z * (Zᵀ * Z)⁻¹ * Zᵀ := rfl
/-- Orthogonal complement annihilator `M_Z = I_n - P_Z` (`main.tex:81`). -/
def annihilatorMat {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - projMat Z
theorem annihilatorMat_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    annihilatorMat Z = 1 - projMat Z := rfl

theorem projMat_add_annihilatorMat {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    projMat Z + annihilatorMat Z = 1 := add_sub_cancel _ _
theorem projMat_transpose {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) : (projMat Z)ᵀ = projMat Z := by
  unfold projMat
  have hinv : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv,
    Matrix.mul_assoc]
theorem annihilatorMat_transpose {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    (annihilatorMat Z)ᵀ = annihilatorMat Z := by
  unfold annihilatorMat; rw [Matrix.transpose_sub, Matrix.transpose_one, projMat_transpose]
theorem projMat_isHermitian {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) : (projMat Z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact projMat_transpose Z
theorem annihilatorMat_isHermitian {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    (annihilatorMat Z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact annihilatorMat_transpose Z
private lemma inv_mul_gram_self {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    (Zᵀ * Z)⁻¹ * (Zᵀ * Z) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit)
theorem projMat_mul_self {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    projMat Z * projMat Z = projMat Z := by
  unfold projMat
  calc Z * (Zᵀ * Z)⁻¹ * Zᵀ * (Z * (Zᵀ * Z)⁻¹ * Zᵀ)
      = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) * (Zᵀ * Z)⁻¹ * Zᵀ := by simp only [Matrix.mul_assoc]
    _ = Z * (Zᵀ * Z)⁻¹ * Zᵀ := by rw [inv_mul_gram_self hZ, Matrix.mul_one]
theorem annihilatorMat_mul_self {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    annihilatorMat Z * annihilatorMat Z = annihilatorMat Z := by
  unfold annihilatorMat
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, projMat_mul_self hZ]; abel
theorem projMat_mul_annihilatorMat {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    projMat Z * annihilatorMat Z = 0 := by
  unfold annihilatorMat; rw [Matrix.mul_sub, Matrix.mul_one, projMat_mul_self hZ, sub_self]
theorem annihilatorMat_mul_projMat {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    annihilatorMat Z * projMat Z = 0 := by
  unfold annihilatorMat; rw [Matrix.sub_mul, Matrix.one_mul, projMat_mul_self hZ, sub_self]
theorem projMat_posSemidef {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    (projMat Z).PosSemidef := by
  unfold projMat; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hZ.inv.posSemidef.mul_mul_conjTranspose_same Z
theorem annihilatorMat_posSemidef {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : (Zᵀ * Z).PosDef) :
    (annihilatorMat Z).PosSemidef := by
  have hidemp : (annihilatorMat Z)ᴴ * annihilatorMat Z = annihilatorMat Z := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, annihilatorMat_transpose,
      annihilatorMat_mul_self hZ]
  rw [← hidemp]; exact Matrix.posSemidef_conjTranspose_mul_self (annihilatorMat Z)

private lemma whiten_transpose_mul_whiten {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : (Zᵀ * Z).PosDef) :
    ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ)ᵀ * ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ) = projMat Z := by
  have hsq : ((CFC.sqrt (Zᵀ * Z))⁻¹)ᵀ * (CFC.sqrt (Zᵀ * Z))⁻¹ = (Zᵀ * Z)⁻¹ := by
    rw [hZ.inv_cfc_sqrt_transpose]
    simpa only [hZ.inv_cfc_sqrt_transpose] using hZ.inv_cfc_sqrt_mul_transpose
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((CFC.sqrt (Zᵀ * Z))⁻¹ᵀ), hsq, ← Matrix.mul_assoc]; rfl

private lemma whiten_mulVec_dotProduct {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : (Zᵀ * Z).PosDef) (u v : Fin n → ℝ) :
    ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec u ⬝ᵥ ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec v =
      u ⬝ᵥ (projMat Z).mulVec v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, whiten_transpose_mul_whiten hZ,
    Matrix.dotProduct_mulVec]

/-! ### Section 2: Sample IV Statistics, Concentration Matrix, and Ordered Eigenvalues -/

/-- Anderson–Rubin statistic `AR(b) = (n - k) (y - X b)ᵀ P_Z (y - X b) / (y - X b)ᵀ M_Z (y - X b)`
(`main.tex:88`). -/
def arStat {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ :=
  ((n : ℝ) - k) * ((y - X.mulVec b) ⬝ᵥ (projMat Z).mulVec (y - X.mulVec b)) /
    ((y - X.mulVec b) ⬝ᵥ (annihilatorMat Z).mulVec (y - X.mulVec b))
theorem arStat_def {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    arStat Z y X b = ((n : ℝ) - k) * ((y - X.mulVec b) ⬝ᵥ (projMat Z).mulVec (y - X.mulVec b)) /
      ((y - X.mulVec b) ⬝ᵥ (annihilatorMat Z).mulVec (y - X.mulVec b)) := rfl
/-- Minimal Anderson–Rubin statistic `inf_b AR(b)` (`main.tex:88, 105`). -/
def limlMinStat {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : ℝ := sInf (Set.range (arStat Z y X))
theorem limlMinStat_def {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) : limlMinStat Z y X = sInf (Set.range (arStat Z y X)) := rfl
/-- Conditional likelihood-ratio (CLR) statistic `LR(β) = AR(β) - inf_b AR(b)` (`main.tex:88`). -/
def clrStat {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) : ℝ :=
  arStat Z y X beta - limlMinStat Z y X
theorem clrStat_def {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) :
    clrStat Z y X beta = arStat Z y X beta - limlMinStat Z y X := rfl
/-- Residualized endogenous regressor matrix
`X̃(β) = X - (y - X β) ((y - X β)ᵀ M_Z X) / ((y - X β)ᵀ M_Z (y - X β))` (`main.tex:91`). -/
def xTilde {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  X - Matrix.vecMulVec (y - X.mulVec beta)
    (fun j ↦ ((y - X.mulVec beta) ⬝ᵥ (annihilatorMat Z).mulVec (X.col j)) /
      ((y - X.mulVec beta) ⬝ᵥ (annihilatorMat Z).mulVec (y - X.mulVec beta)))
theorem xTilde_def {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) :
    xTilde Z y X beta = X - Matrix.vecMulVec (y - X.mulVec beta)
      (fun j ↦ ((y - X.mulVec beta) ⬝ᵥ (annihilatorMat Z).mulVec (X.col j)) /
        ((y - X.mulVec beta) ⬝ᵥ (annihilatorMat Z).mulVec (y - X.mulVec beta))) := rfl
/-- Empirical concentration matrix `(n - k) [X̃(β)ᵀ M_Z X̃(β)]⁻¹ X̃(β)ᵀ P_Z X̃(β)`
(`main.tex:91`). -/
def concMatrix {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((n : ℝ) - k) • ((xTilde Z y X beta)ᵀ * annihilatorMat Z * xTilde Z y X beta)⁻¹ *
    ((xTilde Z y X beta)ᵀ * projMat Z * xTilde Z y X beta)
/-- Symmetric whitened empirical concentration matrix
`[(n - k)⁻¹ X̃(β)ᵀ M_Z X̃(β)]⁻¹/² X̃(β)ᵀ P_Z X̃(β) [(n - k)⁻¹ X̃(β)ᵀ M_Z X̃(β)]⁻¹/²`
(`main.tex:151, 177`). -/
def symConcMatrix {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (CFC.sqrt ((1 / ((n : ℝ) - k)) •
    ((xTilde Z y X beta)ᵀ * annihilatorMat Z * xTilde Z y X beta)))⁻¹ *
    ((xTilde Z y X beta)ᵀ * projMat Z * xTilde Z y X beta) *
    (CFC.sqrt ((1 / ((n : ℝ) - k)) •
      ((xTilde Z y X beta)ᵀ * annihilatorMat Z * xTilde Z y X beta)))⁻¹

theorem symConcMatrix_def {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (beta : Fin m → ℝ) :
    symConcMatrix Z y X beta =
      (CFC.sqrt ((1 / ((n : ℝ) - k)) •
        ((xTilde Z y X beta)ᵀ * annihilatorMat Z * xTilde Z y X beta)))⁻¹ *
        ((xTilde Z y X beta)ᵀ * projMat Z * xTilde Z y X beta) *
        (CFC.sqrt ((1 / ((n : ℝ) - k)) •
          ((xTilde Z y X beta)ᵀ * annihilatorMat Z * xTilde Z y X beta)))⁻¹ := rfl
/-- Increasingly ordered eigenvalues `λ₀ ≤ λ₁ ≤ … ≤ λ_{m-1}` of a real Hermitian `m × m` matrix
(defaulting to `0` when `M` is not Hermitian). -/
def orderedEigenvalues {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Fin m → ℝ :=
  if hM : M.IsHermitian then fun i ↦ hM.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i.rev)
  else 0
theorem monotone_orderedEigenvalues {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Monotone (orderedEigenvalues M) := by
  unfold orderedEigenvalues; split_ifs with hM
  · exact fun i j hij ↦ hM.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)
  · exact monotone_const
theorem orderedEigenvalues_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (i : Fin m) : 0 ≤ orderedEigenvalues M i := by
  simp only [orderedEigenvalues, hM.isHermitian, ↓reduceDIte]; exact hM.eigenvalues₀_nonneg _
private def orderedEigIdx {m : ℕ} : Equiv.Perm (Fin m) :=
  Fin.revPerm.trans ((finCongr (Fintype.card_fin m).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _)))
private lemma eigenvalues_orderedEigIdx {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (i : Fin m) :
    hM.eigenvalues (orderedEigIdx i) = orderedEigenvalues M i := by
  simp only [Matrix.IsHermitian.eigenvalues, orderedEigIdx, Equiv.trans_apply,
    Equiv.symm_apply_apply, orderedEigenvalues, hM, ↓reduceDIte]; rfl
theorem charpoly_eq_prod_orderedEigenvalues {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    M.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (orderedEigenvalues M i)) := by
  rw [hM.charpoly_eq]; simp_rw [← eigenvalues_orderedEigIdx hM]
  exact (Equiv.Perm.prod_comp orderedEigIdx Finset.univ
    (fun j ↦ Polynomial.X - Polynomial.C (hM.eigenvalues j)) (by simp)).symm
theorem det_sub_eq_prod_orderedEigenvalues {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (mu : ℝ) :
    (mu • (1 : Matrix (Fin m) (Fin m) ℝ) - M).det = ∏ i : Fin m, (mu - orderedEigenvalues M i) := by
  have heval : Polynomial.eval mu M.charpoly = (mu • (1 : Matrix (Fin m) (Fin m) ℝ) - M).det := by
    have hmap := RingHom.map_det (Polynomial.evalRingHom mu)
      (Matrix.scalar (Fin m) Polynomial.X - M.map Polynomial.C)
    change Polynomial.eval mu M.charpoly = _ at hmap; rw [hmap]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Polynomial.coe_evalRingHom, map_sub, Polynomial.eval_C,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [← heval, charpoly_eq_prod_orderedEigenvalues hM, Polynomial.eval_prod]; simp

/-! ### Section 3: Block Matrix Reductions (`\label{eq:clr1}`, `\label{eq:clr2}`) -/

/-- Column concatenation `[y X]` of an `n`-vector `y` and an `n × m` matrix `X`. -/
def colConcat {n m : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Unit ⊕ Fin m) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun _ ↦ y i) (X i)
theorem colConcat_def {n m : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    colConcat y X = Matrix.of fun i ↦ Sum.elim (fun _ ↦ y i) (X i) := rfl
@[simp] theorem colConcat_apply_inl {n m : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (u : Unit) : colConcat y X i (Sum.inl u) = y i := rfl
@[simp] theorem colConcat_apply_inr {n m : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : colConcat y X i (Sum.inr j) = X i j := rfl
private lemma colConcat_mulVec {n m : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (v : Unit ⊕ Fin m → ℝ) :
    (colConcat y X).mulVec v = v (Sum.inl ()) • y + X.mulVec (fun j ↦ v (Sum.inr j)) := by
  ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
/-- Unit lower-triangular block transformation mapping `[y X]` to `[ε X]` (`\label{eq:clr1}`). -/
def clrBlockElimLeft {m : ℕ} (beta0 : Fin m → ℝ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i (_ : Unit) ↦ -beta0 i) 1
/-- Unit upper-triangular block transformation mapping `[ε X]` to `[ε X̃]` (`\label{eq:clr1}`). -/
def clrBlockElimRight {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (eps : Fin n → ℝ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (Matrix.of fun (_ : Unit) j ↦
    -(eps ⬝ᵥ (annihilatorMat Z).mulVec (X.col j)) / (eps ⬝ᵥ (annihilatorMat Z).mulVec eps)) 0 1
private lemma det_clrBlockElimLeft {m : ℕ} (beta0 : Fin m → ℝ) :
    (clrBlockElimLeft beta0).det = 1 := by simp [clrBlockElimLeft]
private lemma det_clrBlockElimRight {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (eps : Fin n → ℝ) :
    (clrBlockElimRight Z X eps).det = 1 := by simp [clrBlockElimRight, Matrix.det_fromBlocks_one₂₂]
/-- **First block column elimination (`\label{eq:clr1}`, `main.tex:110-121`)**:
`[y X] R₁ R₂ = [ε X̃(β₀)]` when `y = X β₀ + ε`. -/
theorem eq_clr1 {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) {y : Fin n → ℝ}
    (X : Matrix (Fin n) (Fin m) ℝ) {beta0 : Fin m → ℝ} {eps : Fin n → ℝ}
    (hy : y = X.mulVec beta0 + eps) :
    colConcat y X * clrBlockElimLeft beta0 * clrBlockElimRight Z X eps =
      colConcat eps (xTilde Z y X beta0) := by
  have hstep1 : colConcat y X * clrBlockElimLeft beta0 = colConcat eps X := by
    ext i j; rcases j with ⟨⟩ | c
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, clrBlockElimLeft, hy, Matrix.mulVec, dotProduct]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, clrBlockElimLeft, Matrix.one_apply]
  rw [hstep1]
  have hy_sub : y - X.mulVec beta0 = eps := by simp [hy]
  ext i j; rcases j with ⟨⟩ | c
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, clrBlockElimRight]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, clrBlockElimRight, Matrix.one_apply, xTilde,
      hy_sub, Matrix.vecMulVec_apply, neg_div, sub_eq_add_neg, add_comm]

/-- **Orthogonality of residualized regressors (`main.tex:122`)**: `εᵀ M_Z X̃(β₀) = 0`. -/
theorem eps_dotProduct_annihilatorMat_mulVec_xTilde_eq_zero {n k m : ℕ}
    (Z : Matrix (Fin n) (Fin k) ℝ) {y : Fin n → ℝ} (X : Matrix (Fin n) (Fin m) ℝ)
    {beta0 : Fin m → ℝ} {eps : Fin n → ℝ} (hy : y = X.mulVec beta0 + eps)
    (heps : eps ⬝ᵥ (annihilatorMat Z).mulVec eps ≠ 0) (j : Fin m) :
    eps ⬝ᵥ (annihilatorMat Z).mulVec ((xTilde Z y X beta0).col j) = 0 := by
  have hy_sub : y - X.mulVec beta0 = eps := by simp [hy]
  set c : ℝ :=
    (eps ⬝ᵥ (annihilatorMat Z).mulVec (X.col j)) / (eps ⬝ᵥ (annihilatorMat Z).mulVec eps)
  have hcol : (xTilde Z y X beta0).col j = X.col j - c • eps := by
    ext i; simp only [Matrix.col_apply, xTilde, Matrix.sub_apply, Matrix.vecMulVec_apply, hy_sub,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]; ring
  rw [hcol, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  dsimp only [c]; rw [div_mul_cancel₀ _ heps, sub_self]

/-- **Block diagonalization of the residualized Gram matrix (`\label{eq:clr2}`)**:
`(n - k)⁻¹ [ε X̃]ᵀ M_Z [ε X̃] = diag(σ̂², Ω̂_{V_X})` (`main.tex:123-133`). -/
theorem eq_clr2 {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) {y : Fin n → ℝ}
    (X : Matrix (Fin n) (Fin m) ℝ) {beta0 : Fin m → ℝ} {eps : Fin n → ℝ}
    (hy : y = X.mulVec beta0 + eps) (heps : eps ⬝ᵥ (annihilatorMat Z).mulVec eps ≠ 0) :
    (1 / ((n : ℝ) - k)) • ((colConcat eps (xTilde Z y X beta0))ᵀ * annihilatorMat Z *
        colConcat eps (xTilde Z y X beta0)) =
      Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ (1 / ((n : ℝ) - k)) * (eps ⬝ᵥ (annihilatorMat Z).mulVec eps))
        0 0 ((1 / ((n : ℝ) - k)) •
          ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)) := by
  ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c
  · simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      colConcat_apply_inl, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · have horth := eps_dotProduct_annihilatorMat_mulVec_xTilde_eq_zero Z X hy heps c
    simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.mul_sum, ← mul_assoc] at horth
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      colConcat_apply_inl, colConcat_apply_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm, horth, mul_zero]
  · have horth := eps_dotProduct_annihilatorMat_mulVec_xTilde_eq_zero Z X hy heps r
    simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.mul_sum] at horth
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      colConcat_apply_inl, colConcat_apply_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, smul_eq_mul, Finset.sum_mul]
    have hswap : (∑ j_1 : Fin n, ∑ j_2 : Fin n,
        xTilde Z y X beta0 j_2 r * annihilatorMat Z j_2 j_1 * eps j_1) = 0 := by
      rw [← horth]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have htr : annihilatorMat Z b a = annihilatorMat Z a b :=
        congrFun (congrFun (annihilatorMat_transpose Z) a) b
      rw [htr]; ring
    rw [hswap, mul_zero]
  · simp [Matrix.mul_apply]

/-! ### Section 4: Whitened Matrix `Σ`, Minimum Eigenvalue, and Rayleigh Reduction -/

/-- Whitened `(m + 1) × (m + 1)` matrix `Σ` built from `Ψ_ε`, `W`, and `σ̂` (`main.tex:156-160`). -/
def sigmaFromWhiten {k m : ℕ} (psiEps : Fin k → ℝ) (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases
    (Fin.cases ((psiEps ⬝ᵥ psiEps) / sigmaHat ^ 2) (fun c ↦ (psiEps ⬝ᵥ W.col c) / sigmaHat) j)
    (fun r ↦ Fin.cases ((W.col r ⬝ᵥ psiEps) / sigmaHat) (fun c ↦ (Wᵀ * W) r c) j) i
@[simp] theorem sigmaFromWhiten_zero_zero {k m : ℕ} (psiEps : Fin k → ℝ)
    (W : Matrix (Fin k) (Fin m) ℝ) (sigmaHat : ℝ) :
    sigmaFromWhiten psiEps W sigmaHat 0 0 = (psiEps ⬝ᵥ psiEps) / sigmaHat ^ 2 := rfl
@[simp] theorem sigmaFromWhiten_zero_succ {k m : ℕ} (psiEps : Fin k → ℝ)
    (W : Matrix (Fin k) (Fin m) ℝ) (sigmaHat : ℝ) (j : Fin m) :
    sigmaFromWhiten psiEps W sigmaHat 0 j.succ = (psiEps ⬝ᵥ W.col j) / sigmaHat := rfl
@[simp] theorem sigmaFromWhiten_succ_zero {k m : ℕ} (psiEps : Fin k → ℝ)
    (W : Matrix (Fin k) (Fin m) ℝ) (sigmaHat : ℝ) (i : Fin m) :
    sigmaFromWhiten psiEps W sigmaHat i.succ 0 = (W.col i ⬝ᵥ psiEps) / sigmaHat := rfl
@[simp] theorem sigmaFromWhiten_succ_succ {k m : ℕ} (psiEps : Fin k → ℝ)
    (W : Matrix (Fin k) (Fin m) ℝ) (sigmaHat : ℝ) (i j : Fin m) :
    sigmaFromWhiten psiEps W sigmaHat i.succ j.succ = (Wᵀ * W) i j := rfl
theorem sigmaFromWhiten_transpose {k m : ℕ} (psiEps : Fin k → ℝ) (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) : (sigmaFromWhiten psiEps W sigmaHat)ᵀ = sigmaFromWhiten psiEps W sigmaHat := by
  ext i j; refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j <;>
    simp [dotProduct_comm, Matrix.mul_apply, mul_comm]
theorem sigmaFromWhiten_isHermitian {k m : ℕ} (psiEps : Fin k → ℝ) (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) : (sigmaFromWhiten psiEps W sigmaHat).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact sigmaFromWhiten_transpose psiEps W sigmaHat
theorem sigmaFromWhiten_posSemidef {k m : ℕ} (psiEps : Fin k → ℝ) (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) : (sigmaFromWhiten psiEps W sigmaHat).PosSemidef := by
  let A : Matrix (Fin k) (Fin (m + 1)) ℝ :=
    Matrix.of fun r j ↦ Fin.cases (psiEps r / sigmaHat) (fun c ↦ W r c) j
  have hfac : Aᵀ * A = sigmaFromWhiten psiEps W sigmaHat := by
    ext i j; refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero,
        sigmaFromWhiten_zero_zero, dotProduct, Finset.sum_div, sq]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, sigmaFromWhiten_zero_succ, dotProduct, Finset.sum_div, Matrix.col_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ,
        Fin.cases_zero, sigmaFromWhiten_succ_zero, dotProduct, Finset.sum_div, Matrix.col_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ,
        sigmaFromWhiten_succ_succ]
  rw [← hfac]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A
theorem continuousOn_sigmaFromWhiten {k m : ℕ} :
    ContinuousOn (fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
      sigmaFromWhiten p.1 p.2.1 p.2.2) {p | p.2.2 ≠ 0} := by
  change ContinuousOn (fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
    fun i j ↦ sigmaFromWhiten p.1 p.2.1 p.2.2 i j) {p | p.2.2 ≠ 0}
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun c ↦ ?_) j
  · simp only [sigmaFromWhiten_zero_zero, dotProduct]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hp ↦ pow_ne_zero 2 hp)
  · simp only [sigmaFromWhiten_zero_succ, dotProduct, Matrix.col_apply]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hp ↦ hp)
  · simp only [sigmaFromWhiten_succ_zero, dotProduct, Matrix.col_apply]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hp ↦ hp)
  · simp only [sigmaFromWhiten_succ_succ, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop

/-- Smallest eigenvalue `λ_min(M)` of a real Hermitian `d × d` matrix (`0` if `d = 0` or not
Hermitian). -/
def minEigenvalue {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hd : 0 < d then orderedEigenvalues M ⟨0, hd⟩ else 0

theorem minEigenvalue_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue M = if hd : 0 < d then orderedEigenvalues M ⟨0, hd⟩ else 0 := rfl
theorem minEigenvalue_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    0 ≤ minEigenvalue M := by
  unfold minEigenvalue; split_ifs with hd
  · exact orderedEigenvalues_nonneg hM ⟨0, hd⟩
  · exact le_rfl
theorem minEigenvalue_le_orderedEigenvalues {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    minEigenvalue M ≤ orderedEigenvalues M i := by
  have hd : 0 < d := Fin.pos i; have : NeZero d := ⟨hd.ne'⟩
  simp only [minEigenvalue, hd, ↓reduceDIte]; exact monotone_orderedEigenvalues M (Fin.zero_le i)
theorem continuousOn_minEigenvalue {d : ℕ} :
    ContinuousOn (minEigenvalue : Matrix (Fin d) (Fin d) ℝ → ℝ) {M | M.IsHermitian} := by
  rw [Metric.continuousOn_iff]; intro A (hA : A.IsHermitian) ε hε
  refine ⟨ε / ((d : ℝ) + 1), div_pos hε (by positivity), fun B (hB : B.IsHermitian) hdist ↦ ?_⟩
  rw [Real.dist_eq]; by_cases hd : 0 < d
  · have : NeZero d := ⟨hd.ne'⟩
    simp only [minEigenvalue, hd, ↓reduceDIte, orderedEigenvalues, hA, hB]
    have hweyl := hB.abs_eigenvalues₀_sub_le_of_entry_le hA (ε := ‖B - A‖)
      (fun i j ↦ by
        rw [Real.norm_eq_abs]; let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A)
        have h1 : B i j - A i j =
            ⟪EuclideanSpace.single i (1 : ℝ), T (EuclideanSpace.single j (1 : ℝ))⟫ := by
          rw [Matrix.inner_toEuclideanCLM]; simp [dotProduct]
        have hni : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
        have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
        rw [h1]; calc
          |⟪EuclideanSpace.single i (1 : ℝ), T (EuclideanSpace.single j (1 : ℝ))⟫|
            ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖T (EuclideanSpace.single j (1 : ℝ))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖T‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) := by
              rw [hni]; exact mul_le_mul_of_nonneg_left (T.le_opNorm _) zero_le_one
          _ = ‖B - A‖ := by rw [hnj, Matrix.l2_opNorm_toEuclideanCLM, mul_one, one_mul])
      (Fin.cast (Fintype.card_fin d).symm (⟨0, hd⟩ : Fin d).rev)
    simp only [Fintype.card_fin] at hweyl; rw [dist_eq_norm] at hdist
    have hmul : (d : ℝ) * ‖B - A‖ ≤ (d : ℝ) * (ε / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg d)
    have hlt : (d : ℝ) * (ε / ((d : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact hweyl.trans_lt (hmul.trans_lt hlt)
  · simp [minEigenvalue, hd, hε]

/-- Whitened CLR functional `(Ψ_εᵀ Ψ_ε) / σ̂² - λ_min(Σ(Ψ_ε, W, σ̂))` (`main.tex:99, 175`). -/
def clrFunctional {k m : ℕ} (psiEps : Fin k → ℝ) (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) : ℝ :=
  (psiEps ⬝ᵥ psiEps) / sigmaHat ^ 2 - minEigenvalue (sigmaFromWhiten psiEps W sigmaHat)
theorem clrFunctional_def {k m : ℕ} (psiEps : Fin k → ℝ) (W : Matrix (Fin k) (Fin m) ℝ)
    (sigmaHat : ℝ) :
    clrFunctional psiEps W sigmaHat =
      (psiEps ⬝ᵥ psiEps) / sigmaHat ^ 2 - minEigenvalue (sigmaFromWhiten psiEps W sigmaHat) := rfl

theorem continuousOn_clrFunctional {k m : ℕ} :
    ContinuousOn (fun p : (Fin k → ℝ) × Matrix (Fin k) (Fin m) ℝ × ℝ ↦
      clrFunctional p.1 p.2.1 p.2.2) {p | p.2.2 ≠ 0} := by
  unfold clrFunctional
  refine ContinuousOn.sub ?_ (continuousOn_minEigenvalue.comp continuousOn_sigmaFromWhiten
    (fun p _ ↦ sigmaFromWhiten_isHermitian p.1 p.2.1 p.2.2))
  simp only [dotProduct]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hp ↦ pow_ne_zero 2 hp)

/-- **Identity `W_Xᵀ W_X = symConcMatrix`** (`main.tex:151`). -/
theorem symConcMatrix_eq_whiten_transpose_mul_whiten {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (beta0 : Fin m → ℝ) (hZ : (Zᵀ * Z).PosDef) :
    let hatTildeOmegaVX :=
      (1 / ((n : ℝ) - k)) • ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)
    let W_X := (CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ * xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹
    W_Xᵀ * W_X = symConcMatrix Z y X beta0 := by
  intro hatTildeOmegaVX W_X
  have hsqrt_tr : ((CFC.sqrt hatTildeOmegaVX)⁻¹)ᵀ = (CFC.sqrt hatTildeOmegaVX)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg hatTildeOmegaVX)).isHermitian.eq]
  have h1 : W_Xᵀ * W_X = (CFC.sqrt hatTildeOmegaVX)⁻¹ * (xTilde Z y X beta0)ᵀ *
      (((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ)ᵀ * ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ)) *
      xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹ := by
    dsimp only [W_X]; simp only [Matrix.transpose_mul, hsqrt_tr, Matrix.mul_assoc]
  rw [h1, whiten_transpose_mul_whiten hZ]
  unfold symConcMatrix; dsimp only [hatTildeOmegaVX]; simp only [Matrix.mul_assoc]

/-- **Eigenvalue and characteristic polynomial agreement between `W_Xᵀ W_X` and `concMatrix`**
(`main.tex:91, 151`). -/
theorem orderedEigenvalues_concMatrix_eq {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (beta0 : Fin m → ℝ)
    (hnk : (k : ℝ) < (n : ℝ)) (hZ : (Zᵀ * Z).PosDef)
    (hOmega : ((1 / ((n : ℝ) - k)) •
      ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)).PosDef) :
    let hatTildeOmegaVX :=
      (1 / ((n : ℝ) - k)) • ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)
    let W_X := (CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ * xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹
    orderedEigenvalues (W_Xᵀ * W_X) = orderedEigenvalues (symConcMatrix Z y X beta0) ∧
      (concMatrix Z y X beta0).charpoly =
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (orderedEigenvalues (W_Xᵀ * W_X) i)) := by
  intro hatTildeOmegaVX W_X
  have heq_mat := symConcMatrix_eq_whiten_transpose_mul_whiten Z y X beta0 hZ
  refine ⟨by rw [heq_mat], ?_⟩
  have hnk_ne : (n : ℝ) - k ≠ 0 := sub_ne_zero.mpr hnk.ne'
  set Xtilde := xTilde Z y X beta0; set G := Xtildeᵀ * annihilatorMat Z * Xtilde
  set P := Xtildeᵀ * projMat Z * Xtilde
  have hG_eq : G = ((n : ℝ) - k) • hatTildeOmegaVX := by
    dsimp only [hatTildeOmegaVX]; rw [smul_smul, mul_one_div_cancel hnk_ne, one_smul]
  have hunit_G : IsUnit G := by
    refine isUnit_iff_exists_inv.mpr ⟨((n : ℝ) - k)⁻¹ • hatTildeOmegaVX⁻¹, ?_⟩
    rw [hG_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hnk_ne, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hOmega.isUnit)]
  have hinv_omega : hatTildeOmegaVX⁻¹ = ((n : ℝ) - k) • G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc hatTildeOmegaVX * (((n : ℝ) - k) • G⁻¹)
        = ((1 / ((n : ℝ) - k)) * ((n : ℝ) - k)) • (G * G⁻¹) := by
            dsimp only [hatTildeOmegaVX]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [one_div_mul_cancel hnk_ne, one_smul,
            Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hunit_G)]
  have hconc_eq : concMatrix Z y X beta0 = hatTildeOmegaVX⁻¹ * P := by
    unfold concMatrix; dsimp only [Xtilde, G, P]; rw [hinv_omega, Matrix.smul_mul]
  have hinv_sq :
      hatTildeOmegaVX⁻¹ = (CFC.sqrt hatTildeOmegaVX)⁻¹ * (CFC.sqrt hatTildeOmegaVX)⁻¹ := by
    simpa only [hOmega.inv_cfc_sqrt_transpose] using hOmega.inv_cfc_sqrt_mul_transpose.symm
  have hsym_eq : symConcMatrix Z y X beta0 =
      (CFC.sqrt hatTildeOmegaVX)⁻¹ * P * (CFC.sqrt hatTildeOmegaVX)⁻¹ := by
    simp only [symConcMatrix, hatTildeOmegaVX, P, Xtilde, Matrix.mul_assoc]
  rw [heq_mat, hconc_eq, hsym_eq, hinv_sq, Matrix.mul_assoc (CFC.sqrt hatTildeOmegaVX)⁻¹,
    Matrix.charpoly_mul_comm (CFC.sqrt hatTildeOmegaVX)⁻¹, ← hsym_eq, ← heq_mat]
  exact charpoly_eq_prod_orderedEigenvalues
    (Matrix.posSemidef_conjTranspose_mul_self W_X).isHermitian

private def sumUnitEquivFinSucc {m : ℕ} : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩ | i) <;> rfl
  right_inv := Fin.cases rfl (fun _ ↦ rfl)
private lemma orthonormalBasis_repr_eq_inner {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : b.repr y j = ⟪y, b j⟫ := by
  have h1 : ⟪y, b j⟫ = ∑ i : Fin d, b.repr y i * ⟪b i, b j⟫ := by
    conv_lhs => rw [← b.sum_repr y]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial]
  rw [h1, Finset.sum_eq_single j]
  · simp [b.orthonormal.1 j]
  · intro i _ hij; simp [b.orthonormal.2 hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj
private lemma sum_sq_inner_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    y.ofLp ⬝ᵥ y.ofLp = ∑ j : Fin d, ⟪y, b j⟫ ^ 2 := by
  have hy1 : ⟪y, y⟫ = ⟪∑ i, b.repr y i • b i, y⟫ := by rw [b.sum_repr]
  have hinner : ⟪y, y⟫ = ∑ j : Fin d, ⟪y, b j⟫ ^ 2 := by
    rw [hy1, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial,
      orthonormalBasis_repr_eq_inner b y i, real_inner_comm, sq]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hinner
private lemma minEigenvalue_le_rayleigh {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {x : Fin d → ℝ} (hx : x ≠ 0) :
    minEigenvalue M ≤ (x ⬝ᵥ M.mulVec x) / (x ⬝ᵥ x) := by
  have hd : 0 < d := by
    by_contra h0; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0; subst hd0
    exact hx (funext fun i ↦ Fin.elim0 i)
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  rw [le_div_iff₀ hxx]
  let b := hM.eigenvectorBasis; let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hy_vec : x = ∑ i : Fin d, b.repr y i • (b i).ofLp := by
    ext k
    simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp k) (b.sum_repr y).symm
  have hMy_vec : M.mulVec x = ∑ i : Fin d, (b.repr y i * hM.eigenvalues i) • (b i).ofLp := by
    rw [hy_vec, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul]
  have hMy : WithLp.toLp 2 (M.mulVec x) = ∑ i : Fin d, (b.repr y i * hM.eigenvalues i) • b i := by
    ext k; simpa using congrFun hMy_vec k
  have hquad : x ⬝ᵥ M.mulVec x = ∑ j : Fin d, hM.eigenvalues j * ⟪y, b j⟫ ^ 2 := by
    have hlin : x ⬝ᵥ M.mulVec x = ⟪y, WithLp.toLp 2 (M.mulVec x)⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, y, dotProduct_comm]
    rw [hlin, hMy, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, orthonormalBasis_repr_eq_inner b y j]; ring
  rw [sum_sq_inner_orthonormalBasis b y, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heig : minEigenvalue M ≤ hM.eigenvalues j := by
    have h1 := minEigenvalue_le_orderedEigenvalues M (orderedEigIdx.symm j)
    rwa [← eigenvalues_orderedEigIdx hM, Equiv.apply_symm_apply] at h1
  exact mul_le_mul_of_nonneg_right heig (sq_nonneg _)
private lemma exists_unit_eigenvector_minEigenvalue {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    ∃ v : Fin d → ℝ, v ⬝ᵥ v = 1 ∧ M.mulVec v = minEigenvalue M • v := by
  let j₀ : Fin d := orderedEigIdx ⟨0, hd⟩
  refine ⟨(hM.eigenvectorBasis j₀).ofLp, ?_, ?_⟩
  · have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal j₀ j₀
    simpa only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h1
  · have hev := hM.mulVec_eigenvectorBasis j₀
    have heig : hM.eigenvalues j₀ = minEigenvalue M := by
      simp only [j₀, eigenvalues_orderedEigIdx hM, minEigenvalue, hd, ↓reduceDIte]
    rwa [heig] at hev

/-- **Rayleigh-quotient reduction of `limlMinStat`** (`main.tex:105-160`). -/
theorem limlMinStat_eq_minEigenvalue_sigma {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    {y : Fin n → ℝ} (X : Matrix (Fin n) (Fin m) ℝ) {beta0 : Fin m → ℝ} {eps : Fin n → ℝ}
    (hnk : (k : ℝ) < (n : ℝ)) (hZ : (Zᵀ * Z).PosDef) (hy : y = X.mulVec beta0 + eps)
    (heps : 0 < eps ⬝ᵥ (annihilatorMat Z).mulVec eps)
    (hOmega : ((1 / ((n : ℝ) - k)) •
      ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)).PosDef) :
    let hatTildeOmegaVX :=
      (1 / ((n : ℝ) - k)) • ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)
    let sigmaHat := Real.sqrt ((1 / ((n : ℝ) - k)) * (eps ⬝ᵥ (annihilatorMat Z).mulVec eps))
    let psiEps := ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec eps
    let W_X := (CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ * xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹
    limlMinStat Z y X = minEigenvalue (sigmaFromWhiten psiEps W_X sigmaHat) := by
  intro hatTildeOmegaVX sigmaHat psiEps W_X
  have hnk_pos : 0 < (n : ℝ) - k := sub_pos.mpr hnk
  have hsigSq_pos : 0 < (1 / ((n : ℝ) - k)) * (eps ⬝ᵥ (annihilatorMat Z).mulVec eps) :=
    mul_pos (one_div_pos.mpr hnk_pos) heps
  have hsig_pos : 0 < sigmaHat := Real.sqrt_pos.mpr hsigSq_pos
  have hsig_sq : sigmaHat ^ 2 = (1 / ((n : ℝ) - k)) * (eps ⬝ᵥ (annihilatorMat Z).mulVec eps) :=
    Real.sq_sqrt hsigSq_pos.le
  set Sigma := sigmaFromWhiten psiEps W_X sigmaHat
  have hSigma_herm : Sigma.IsHermitian := sigmaFromWhiten_isHermitian _ _ _
  let YX := colConcat y X; let EX := colConcat eps (xTilde Z y X beta0)
  let R := clrBlockElimLeft beta0 * clrBlockElimRight Z X eps
  have hR_eq : YX * R = EX := by
    dsimp only [YX, R, EX]; rw [← Matrix.mul_assoc]; exact eq_clr1 Z X hy
  let Sinv : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ sigmaHat⁻¹) 0 0 (CFC.sqrt hatTildeOmegaVX)⁻¹
  let S : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ sigmaHat) 0 0 (CFC.sqrt hatTildeOmegaVX)
  have hS_mul_Sinv : S * Sinv = 1 := by
    have hsqrt_inv := hOmega.cfc_sqrt_mul_inv_cfc_sqrt
    dsimp only [S, Sinv]; ext i j
    rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply,
        mul_inv_cancel₀ hsig_pos.ne', mul_zero, zero_mul, add_zero, zero_add,
        Finset.sum_const_zero, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    exact congrFun (congrFun hsqrt_inv r) c
  have hSinv_tr : Sinvᵀ = Sinv := by
    simp only [Sinv, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_inj,
      true_and]
    exact ⟨by ext; rfl, hOmega.inv_cfc_sqrt_transpose⟩
  have hS_tr : Sᵀ = S := by
    simp only [S, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_inj,
      true_and]
    refine ⟨by ext; rfl, ?_⟩
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hOmega.posDef_cfc_sqrt.isHermitian.eq
  have hinvS : Sinv * S = 1 := by
    have := congrArg Matrix.transpose hS_mul_Sinv
    simpa only [Matrix.transpose_mul, hSinv_tr, hS_tr, Matrix.transpose_one] using this
  have hOmegaBlock : (1 / ((n : ℝ) - k)) • (EXᵀ * annihilatorMat Z * EX) = Sᵀ * S := by
    have hsqrt_sq : CFC.sqrt hatTildeOmegaVX * CFC.sqrt hatTildeOmegaVX = hatTildeOmegaVX :=
      CFC.sqrt_mul_sqrt_self hatTildeOmegaVX hOmega.posSemidef.nonneg
    rw [eq_clr2 Z X hy heps.ne', hS_tr]; dsimp only [S]; ext i j
    rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, ← sq, hsig_sq]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · have h22 : ((1 / ((n : ℝ) - k)) • ((xTilde Z y X beta0)ᵀ * annihilatorMat Z *
          xTilde Z y X beta0)) r c = (CFC.sqrt hatTildeOmegaVX * CFC.sqrt hatTildeOmegaVX) r c :=
        congrFun (congrFun hsqrt_sq.symm r) c
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using h22
  have hSigma_block : Sinvᵀ * (EXᵀ * projMat Z * EX) * Sinv =
      Sigma.submatrix sumUnitEquivFinSucc sumUnitEquivFinSucc := by
    rw [hSinv_tr]
    have hEX_proj : EXᵀ * projMat Z * EX = Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ eps ⬝ᵥ (projMat Z).mulVec eps)
        (Matrix.of fun (_ : Unit) j ↦ eps ⬝ᵥ (projMat Z).mulVec ((xTilde Z y X beta0).col j))
        (Matrix.of fun i (_ : Unit) ↦ (xTilde Z y X beta0).col i ⬝ᵥ (projMat Z).mulVec eps)
        ((xTilde Z y X beta0)ᵀ * projMat Z * xTilde Z y X beta0) := by
      rw [Matrix.mul_assoc]; ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c <;>
        simp [EX, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.mul_assoc]
    have hcol_w (c : Fin m) : W_X.col c = ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec
        ((xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹).col c) := by
      have hassoc : W_X = ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ) *
          (xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹) := by
        dsimp only [W_X]; simp only [Matrix.mul_assoc]
      rw [hassoc]; ext t; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hsym_w := symConcMatrix_eq_whiten_transpose_mul_whiten Z y X beta0 hZ
    rw [hEX_proj]; dsimp only [Sinv]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext i j; rcases i with ⟨⟩ | r <;> rcases j with ⟨⟩ | c
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_zero, add_zero, Matrix.zero_mul,
        Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply,
        submatrix_apply, sumUnitEquivFinSucc, Equiv.coe_fn_mk, Sum.elim_inl, Sigma,
        sigmaFromWhiten_zero_zero, whiten_mulVec_dotProduct hZ eps eps, psiEps]; ring
    · have hdot := whiten_mulVec_dotProduct hZ eps
        ((xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹).col c)
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_zero, add_zero, Matrix.zero_mul,
        zero_add, submatrix_apply, sumUnitEquivFinSucc, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Sigma, sigmaFromWhiten_zero_succ, psiEps, hcol_w, hdot]
      simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    · have hdot := whiten_mulVec_dotProduct hZ
        ((xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹).col r) eps
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_zero, add_zero, Matrix.zero_mul,
        zero_add, submatrix_apply, sumUnitEquivFinSucc, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, Sigma, sigmaFromWhiten_succ_zero, psiEps, hcol_w, hdot]
      simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
      have hinv_tr : (CFC.sqrt hatTildeOmegaVX)⁻¹ᵀ = (CFC.sqrt hatTildeOmegaVX)⁻¹ :=
        hOmega.inv_cfc_sqrt_transpose
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by
        have hsym_rd : (CFC.sqrt hatTildeOmegaVX)⁻¹ r d = (CFC.sqrt hatTildeOmegaVX)⁻¹ d r :=
          congrFun (congrFun hinv_tr d) r
        rw [hsym_rd]; ring
    · have hsym_eq : (CFC.sqrt hatTildeOmegaVX)⁻¹ * ((xTilde Z y X beta0)ᵀ * projMat Z *
          xTilde Z y X beta0) * (CFC.sqrt hatTildeOmegaVX)⁻¹ = W_Xᵀ * W_X := by
        rw [hsym_w]; simp only [symConcMatrix, hatTildeOmegaVX, Matrix.mul_assoc]
      simpa only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, zero_add, Matrix.mul_zero,
        add_zero, submatrix_apply, sumUnitEquivFinSucc, Equiv.coe_fn_mk, Sum.elim_inr, Sigma,
        sigmaFromWhiten_succ_succ] using congrFun (congrFun hsym_eq r) c
  have hR_det : R.det = 1 := by simp [R, det_clrBlockElimLeft, det_clrBlockElimRight]
  have hR_unit : IsUnit R.det := by rw [hR_det]; exact isUnit_one
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hvec_eval (v_b : Unit ⊕ Fin m → ℝ) :
      let w : Fin (m + 1) → ℝ := (S.mulVec ((R⁻¹).mulVec v_b)) ∘ sumUnitEquivFinSucc.symm
      ((YX.mulVec v_b) ⬝ᵥ (projMat Z).mulVec (YX.mulVec v_b) = w ⬝ᵥ Sigma.mulVec w) ∧
      ((1 / ((n : ℝ) - k)) * ((YX.mulVec v_b) ⬝ᵥ (annihilatorMat Z).mulVec (YX.mulVec v_b)) =
        w ⬝ᵥ w) := by
    intro w; set z := (R⁻¹).mulVec v_b
    have hYX_z : YX.mulVec v_b = EX.mulVec z := by
      rw [← hR_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
    have hSz : Sinv.mulVec (S.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, hinvS, Matrix.one_mulVec]
    have hquadP : (EX.mulVec z) ⬝ᵥ (projMat Z).mulVec (EX.mulVec z) =
        (S.mulVec z) ⬝ᵥ (Sinvᵀ * (EXᵀ * projMat Z * EX) * Sinv).mulVec (S.mulVec z) := by
      conv_lhs => rw [← hSz]
      simp only [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_mulVec,
        Matrix.transpose_mul, Matrix.mul_assoc]
    have hquadM : (1 / ((n : ℝ) - k)) * ((EX.mulVec z) ⬝ᵥ (annihilatorMat Z).mulVec
        (EX.mulVec z)) = (S.mulVec z) ⬝ᵥ (S.mulVec z) := by
      have h1 : z ⬝ᵥ ((1 / ((n : ℝ) - k)) • (EXᵀ * annihilatorMat Z * EX)).mulVec z =
          (1 / ((n : ℝ) - k)) * ((EX.mulVec z) ⬝ᵥ (annihilatorMat Z).mulVec (EX.mulVec z)) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
        simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.vecMul_vecMul,
          Matrix.mul_assoc]
      rw [← h1, hOmegaBlock]; simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
    rw [hYX_z, hquadP, hquadM, hSigma_block]
    refine ⟨?_, ?_⟩
    · simp only [dotProduct, Matrix.mulVec, submatrix_apply, w, z, Function.comp_apply]
      rw [← sumUnitEquivFinSucc.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Equiv.symm_apply_apply]; congr 1; rw [← sumUnitEquivFinSucc.sum_comp]
      exact Finset.sum_congr rfl fun b _ ↦ by simp only [Equiv.symm_apply_apply]
    · simp only [dotProduct, w, z, Function.comp_apply]; rw [← sumUnitEquivFinSucc.sum_comp]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Equiv.symm_apply_apply]
  have har_formula (b : Fin m → ℝ) :
      let v_b : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 1) (fun j ↦ -b j)
      let w : Fin (m + 1) → ℝ := (S.mulVec ((R⁻¹).mulVec v_b)) ∘ sumUnitEquivFinSucc.symm
      arStat Z y X b = (w ⬝ᵥ Sigma.mulVec w) / (w ⬝ᵥ w) := by
    intro v_b w
    have hvYX : YX.mulVec v_b = y - X.mulVec b := by
      rw [colConcat_mulVec]; ext i; simp [v_b, Matrix.mulVec, dotProduct, sub_eq_add_neg]
    have hve := hvec_eval v_b; unfold arStat; rw [← hvYX, hve.1]
    have hdenom : (YX.mulVec v_b) ⬝ᵥ (annihilatorMat Z).mulVec (YX.mulVec v_b) =
        ((n : ℝ) - k) * (w ⬝ᵥ w) := by
      have := congrArg (((n : ℝ) - k) * ·) hve.2
      dsimp only [w] at this ⊢; rwa [← mul_assoc, mul_one_div_cancel hnk_pos.ne', one_mul] at this
    rw [hdenom, mul_div_mul_left _ _ hnk_pos.ne']
  have har_eq_rayleigh (b : Fin m → ℝ) :
      ∃ w : Fin (m + 1) → ℝ, w ≠ 0 ∧ arStat Z y X b = (w ⬝ᵥ Sigma.mulVec w) / (w ⬝ᵥ w) := by
    let v_b : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 1) (fun j ↦ -b j)
    set w : Fin (m + 1) → ℝ := (S.mulVec ((R⁻¹).mulVec v_b)) ∘ sumUnitEquivFinSucc.symm
    have hvb_ne : v_b ≠ 0 := fun h ↦ by have := congrFun h (Sum.inl ()); simp [v_b] at this
    have hz_ne : (R⁻¹).mulVec v_b ≠ 0 := fun h ↦ by
      have := congrArg R.mulVec h
      rw [Matrix.mulVec_mulVec, hR_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hvb_ne this
    have hSz_ne : S.mulVec ((R⁻¹).mulVec v_b) ≠ 0 := fun h ↦ by
      have := congrArg Sinv.mulVec h
      rw [Matrix.mulVec_mulVec ((R⁻¹).mulVec v_b) Sinv S, hinvS, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this; exact hz_ne this
    exact ⟨w, fun h ↦ hSz_ne (funext fun a ↦ by simpa [w] using congrFun h (sumUnitEquivFinSucc a)),
      har_formula b⟩
  have hlow : minEigenvalue Sigma ≤ limlMinStat Z y X := by
    refine le_csInf ⟨arStat Z y X 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨b, rfl⟩; obtain ⟨w, hw_ne, hw_eq⟩ := har_eq_rayleigh b
    rw [hw_eq]; exact minEigenvalue_le_rayleigh hSigma_herm hw_ne
  have hup : limlMinStat Z y X ≤ minEigenvalue Sigma := by
    obtain ⟨v_min, hv_norm, hv_eig⟩ :=
      exists_unit_eigenvector_minEigenvalue (Nat.succ_pos m) hSigma_herm
    have hray_vmin : (v_min ⬝ᵥ Sigma.mulVec v_min) / (v_min ⬝ᵥ v_min) = minEigenvalue Sigma := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, div_one]
    let gamma : Fin m → ℝ := fun j ↦ (eps ⬝ᵥ (annihilatorMat Z).mulVec (X.col j)) /
      (eps ⬝ᵥ (annihilatorMat Z).mulVec eps)
    let alpha : Fin (m + 1) → ℝ :=
      Fin.cases 1 (fun j ↦ -sigmaHat * ((CFC.sqrt hatTildeOmegaVX)⁻¹.mulVec gamma) j)
    have hw_in_range : ∀ w : Fin (m + 1) → ℝ, alpha ⬝ᵥ w ≠ 0 →
        (w ⬝ᵥ Sigma.mulVec w) / (w ⬝ᵥ w) ∈ Set.range (arStat Z y X) := by
      intro w hw_alpha
      let u : Fin (m + 1) → ℝ := (alpha ⬝ᵥ w)⁻¹ • w
      have hu_alpha : alpha ⬝ᵥ u = 1 := by
        rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hw_alpha]
      let u' : Unit ⊕ Fin m → ℝ := u ∘ sumUnitEquivFinSucc
      let z : Unit ⊕ Fin m → ℝ := Sinv.mulVec u'
      have hz_inl : z (Sum.inl ()) = sigmaHat⁻¹ * u 0 := by
        simp [z, Sinv, u', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sumUnitEquivFinSucc]
      have hz_inr : (fun j : Fin m ↦ z (Sum.inr j)) =
          (CFC.sqrt hatTildeOmegaVX)⁻¹.mulVec (u ∘ Fin.succ) := by
        ext j; simp [z, Sinv, u', Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          sumUnitEquivFinSucc]
      have hgamma_dot : gamma ⬝ᵥ (fun j ↦ z (Sum.inr j)) =
          ((CFC.sqrt hatTildeOmegaVX)⁻¹.mulVec gamma) ⬝ᵥ (u ∘ Fin.succ) := by
        rw [hz_inr, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hOmega.inv_cfc_sqrt_transpose]
      let b : Fin m → ℝ := fun j ↦ beta0 j - sigmaHat * z (Sum.inr j)
      let v_b : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 1) (fun j ↦ -b j)
      have hRz_eq : R.mulVec (sigmaHat • z) = v_b := by
        have hR2 : (clrBlockElimRight Z X eps).mulVec (sigmaHat • z) =
            Sum.elim (fun _ ↦ (1 : ℝ)) (fun j ↦ sigmaHat * z (Sum.inr j)) := by
          ext a; rcases a with _ | j
          · have h1 : (clrBlockElimRight Z X eps).mulVec (sigmaHat • z) (Sum.inl ()) =
                sigmaHat * z (Sum.inl ()) - sigmaHat * (gamma ⬝ᵥ (fun j ↦ z (Sum.inr j))) := by
              simp only [clrBlockElimRight, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
                Matrix.of_apply, Matrix.one_apply_eq, Matrix.mulVec, dotProduct,
                Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, one_mul,
                Pi.smul_apply, smul_eq_mul, gamma, neg_div, neg_mul, sub_eq_add_neg,
                Finset.mul_sum, Finset.sum_neg_distrib]
              congr 2; exact Finset.sum_congr rfl fun c _ ↦ by ring
            rw [Sum.elim_inl, h1, hz_inl, mul_inv_cancel_left₀ hsig_pos.ne', hgamma_dot]
            have halpha_exp : alpha ⬝ᵥ u = u 0 -
                sigmaHat * (((CFC.sqrt hatTildeOmegaVX)⁻¹.mulVec gamma) ⬝ᵥ (u ∘ Fin.succ)) := by
              rw [dotProduct, Fin.sum_univ_succ]
              simp only [alpha, Fin.cases_zero, Fin.cases_succ, one_mul, dotProduct,
                Function.comp_apply, neg_mul, sub_eq_add_neg, Finset.mul_sum,
                Finset.sum_neg_distrib, mul_assoc]
            linarith
          · simp [clrBlockElimRight, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.one_apply]
        dsimp only [R]; rw [← Matrix.mulVec_mulVec, hR2]
        ext a; rcases a with _ | j
        · simp [clrBlockElimLeft, v_b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        · simp [clrBlockElimLeft, v_b, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.one_apply, sub_eq_add_neg, add_comm]
      have hw_recover : ((S.mulVec ((R⁻¹).mulVec v_b)) ∘ sumUnitEquivFinSucc.symm) =
          (sigmaHat * (alpha ⬝ᵥ w)⁻¹) • w := by
        have hRinv : (R⁻¹).mulVec v_b = sigmaHat • z := by
          rw [← hRz_eq, Matrix.mulVec_mulVec, hR_inv_mul, Matrix.one_mulVec]
        ext i; simp only [Function.comp_apply, hRinv, Matrix.mulVec_smul, z, Matrix.mulVec_mulVec,
          hS_mul_Sinv, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, u', u,
          Equiv.apply_symm_apply]; ring
      refine ⟨b, ?_⟩; rw [har_formula b, hw_recover]
      have hc_ne : sigmaHat * (alpha ⬝ᵥ w)⁻¹ ≠ 0 := mul_ne_zero hsig_pos.ne' (inv_ne_zero hw_alpha)
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp [hc_ne]
    let vt : ℝ → Fin (m + 1) → ℝ := fun t i ↦ if i = 0 then v_min 0 + t else v_min i
    have hvt_tendsto : Tendsto vt (𝓝[≠] 0) (𝓝 v_min) := by
      rw [tendsto_pi_nhds]; intro i; by_cases hi : i = 0
      · subst hi
        have h1 : Tendsto (fun t : ℝ ↦ v_min 0 + t) (𝓝 0) (𝓝 (v_min 0 + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        simpa [vt] using h1.mono_left nhdsWithin_le_nhds
      · simp [vt, hi]
    have hray_cont :
        ContinuousAt (fun x : Fin (m + 1) → ℝ ↦ (x ⬝ᵥ Sigma.mulVec x) / (x ⬝ᵥ x)) v_min := by
      refine ContinuousAt.div ?_ ?_ (by rw [hv_norm]; exact one_ne_zero)
      · simp only [dotProduct, Matrix.mulVec]; fun_prop
      · simp only [dotProduct]; fun_prop
    have hray_tendsto : Tendsto (fun t : ℝ ↦ (vt t ⬝ᵥ Sigma.mulVec (vt t)) / (vt t ⬝ᵥ vt t))
        (𝓝[≠] 0) (𝓝 (minEigenvalue Sigma)) := hray_vmin ▸ hray_cont.tendsto.comp hvt_tendsto
    have hev_ge : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        limlMinStat Z y X ≤ (vt t ⬝ᵥ Sigma.mulVec (vt t)) / (vt t ⬝ᵥ vt t) := by
      set c₀ : ℝ := alpha ⬝ᵥ v_min
      have hne_neg : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ -c₀ := by
        by_cases hc0 : c₀ = 0
        · filter_upwards [self_mem_nhdsWithin] with t ht; simpa [hc0] using ht
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds fun h ↦ hc0 (neg_eq_zero.mp h.symm))
      filter_upwards [self_mem_nhdsWithin, hne_neg] with t _ ht_neg
      have hvt_alpha : alpha ⬝ᵥ vt t ≠ 0 := by
        have hsum : alpha ⬝ᵥ vt t = c₀ + t := by
          simp only [c₀, dotProduct, Fin.sum_univ_succ, vt, ↓reduceIte, Fin.succ_ne_zero, alpha,
            Fin.cases_zero, one_mul]; ring
        rw [hsum]; exact fun h0 ↦ ht_neg (eq_neg_of_add_eq_zero_right h0)
      refine csInf_le ⟨minEigenvalue Sigma, ?_⟩ (hw_in_range (vt t) hvt_alpha)
      rintro _ ⟨b, rfl⟩; obtain ⟨w, hw_ne, hw_eq⟩ := har_eq_rayleigh b
      rw [hw_eq]; exact minEigenvalue_le_rayleigh hSigma_herm hw_ne
    exact ge_of_tendsto hray_tendsto hev_ge
  exact le_antisymm hup hlow

/-- **Exact finite-sample identity `clrStat Z y X β₀ = clrFunctional Ψ_ε W_X σ̂`**
(`main.tex:105-160`). -/
theorem clrStat_eq_clrFunctional {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    {y : Fin n → ℝ} (X : Matrix (Fin n) (Fin m) ℝ) {beta0 : Fin m → ℝ} {eps : Fin n → ℝ}
    (hnk : (k : ℝ) < (n : ℝ)) (hZ : (Zᵀ * Z).PosDef) (hy : y = X.mulVec beta0 + eps)
    (heps : 0 < eps ⬝ᵥ (annihilatorMat Z).mulVec eps)
    (hOmega : ((1 / ((n : ℝ) - k)) •
      ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)).PosDef) :
    let hatTildeOmegaVX :=
      (1 / ((n : ℝ) - k)) • ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)
    let sigmaHat := Real.sqrt ((1 / ((n : ℝ) - k)) * (eps ⬝ᵥ (annihilatorMat Z).mulVec eps))
    let psiEps := ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec eps
    let W_X := (CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ * xTilde Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹
    clrStat Z y X beta0 = clrFunctional psiEps W_X sigmaHat := by
  intro hatTildeOmegaVX sigmaHat psiEps W_X
  have hnk_pos : 0 < (n : ℝ) - k := sub_pos.mpr hnk
  have hsig_sq : sigmaHat ^ 2 = (1 / ((n : ℝ) - k)) * (eps ⬝ᵥ (annihilatorMat Z).mulVec eps) :=
    Real.sq_sqrt (mul_pos (one_div_pos.mpr hnk_pos) heps).le
  have har_eq : arStat Z y X beta0 = (psiEps ⬝ᵥ psiEps) / sigmaHat ^ 2 := by
    have hy_sub : y - X.mulVec beta0 = eps := by simp [hy]
    unfold arStat; rw [hy_sub, whiten_mulVec_dotProduct hZ eps eps, hsig_sq]
    field_simp [hnk_pos.ne', heps.ne']
  unfold clrStat clrFunctional
  rw [har_eq, limlMinStat_eq_minEigenvalue_sigma Z X hnk hZ hy heps hOmega]

/-! ### Section 5: Spectral Reduction of `Σ` to `arrowheadCharPoly` (`\label{theorem:1}`) -/

private def finAddSubEquiv {k m : ℕ} (hm : m ≤ k) : Fin m ⊕ Fin (k - m) ≃ Fin k where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨m + j.val, by omega⟩)
  invFun idx := if h : idx.val < m then Sum.inl ⟨idx.val, h⟩ else Sum.inr ⟨idx.val - m, by omega⟩
  left_inv := by
    rintro (i | j)
    · simp
    · simp [show ¬ m + j.val < m by omega]
  right_inv idx := by
    by_cases h : idx.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega

/-- **Spectral reduction of `Σ(Ψ_ε, W, σ̂)` to the arrowhead characteristic polynomial
(`main.tex:151-175`)**: for `0 < m ≤ k` and `W : Matrix (Fin k) (Fin m) ℝ`, there is an
orthonormal basis `B` of `EuclideanSpace ℝ (Fin k)` extending the normalized left singular vectors
of `W` such that for every `Ψ_ε ∈ ℝ^k` and `σ̂ > 0`, with `q₀ = ∑_{j=m}^{k-1} ⟪Ψ_ε, B_j⟫² / σ̂²`
and `q_i = ⟪Ψ_ε, B_{i-1}⟫² / σ̂²`, we have `q ≥ 0`, `∑ qᵢ = ‖Ψ_ε‖² / σ̂²`,
`p_{λ, q}(μ) = det(μ I_{m+1} - Σ(Ψ_ε, W, σ̂))`, and
`clrFunctional Ψ_ε W σ̂ = ∑ qᵢ - μ_min(λ, q)`. -/
theorem exists_orthonormal_spectral_reduction {k m : ℕ} (hm_pos : 0 < m) (hm : m ≤ k)
    (W : Matrix (Fin k) (Fin m) ℝ) :
    ∃ B : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)),
      ∀ (psiEps : EuclideanSpace ℝ (Fin k)) {sigmaHat : ℝ}, 0 < sigmaHat →
        let q : Fin (m + 1) → ℝ :=
          Fin.cases ((∑ j : Fin (k - m), ⟪psiEps, B ⟨m + j, by omega⟩⟫ ^ 2) / sigmaHat ^ 2)
            (fun i : Fin m ↦ ⟪psiEps, B ⟨i, by omega⟩⟫ ^ 2 / sigmaHat ^ 2)
        (∀ i, 0 ≤ q i) ∧ (∑ i, q i = (psiEps.ofLp ⬝ᵥ psiEps.ofLp) / sigmaHat ^ 2) ∧
        (∀ mu : ℝ, arrowheadCharPoly (orderedEigenvalues (Wᵀ * W)) q mu =
          (mu • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
            sigmaFromWhiten psiEps.ofLp W sigmaHat).det) ∧
        (clrFunctional psiEps.ofLp W sigmaHat =
          (∑ i, q i) - muMin (orderedEigenvalues (Wᵀ * W)) q) := by
  let S : Matrix (Fin m) (Fin m) ℝ := Wᵀ * W
  have hS_psd : S.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  have hS : S.IsHermitian := hS_psd.isHermitian
  let lam : Fin m → ℝ := orderedEigenvalues S
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ hS.eigenvectorBasis (orderedEigIdx i)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    have h1 := orthonormal_iff_ite.mp hS.eigenvectorBasis.orthonormal
      (orderedEigIdx i) (orderedEigIdx j)
    by_cases hij : i = j
    · subst hij; simp [v]
    · simp [v, hij, orderedEigIdx.injective.ne hij]
  have hv_eig (i : Fin m) : S *ᵥ (v i).ofLp = lam i • (v i).ofLp := by
    simpa only [eigenvalues_orderedEigIdx hS i] using hS.mulVec_eigenvectorBasis (orderedEigIdx i)
  let wVec : Fin m → EuclideanSpace ℝ (Fin k) := fun i ↦ WithLp.toLp 2 (W *ᵥ (v i).ofLp)
  have hw_inner (i j : Fin m) : ⟪wVec i, wVec j⟫ = if i = j then lam i else 0 := by
    have h1 : ⟪wVec i, wVec j⟫ = (v i).ofLp ⬝ᵥ (S *ᵥ (v j).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp only [wVec, S, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
    have hvij : (v i).ofLp ⬝ᵥ (v j).ofLp = ⟪v i, v j⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [h1, hv_eig j, dotProduct_smul, smul_eq_mul, hvij, orthonormal_iff_ite.mp hv_orth i j]
    split_ifs with hij
    · subst hij; ring
    · ring
  have hw_norm (i : Fin m) : ‖wVec i‖ = √(lam i) := by
    have hsq : ‖wVec i‖ ^ 2 = lam i := by
      rw [← real_inner_self_eq_norm_sq, hw_inner i i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let uCand : Fin m → EuclideanSpace ℝ (Fin k) := fun i ↦ (√(lam i))⁻¹ • wVec i
  let s : Set (Fin k) := {idx : Fin k | ∃ h : idx.val < m, lam ⟨idx.val, h⟩ ≠ 0}
  let uInit : Fin k → EuclideanSpace ℝ (Fin k) :=
    fun idx ↦ if h : idx.val < m then uCand ⟨idx.val, h⟩ else 0
  have hu_orth : Orthonormal ℝ (s.domRestrict uInit) := by
    rw [orthonormal_iff_ite]; rintro ⟨idx1, h1, hne1⟩ ⟨idx2, h2, hne2⟩
    simp only [Set.domRestrict_apply, uInit, h1, h2, ↓reduceDIte, uCand]
    by_cases heq : (⟨idx1, h1, hne1⟩ : s) = ⟨idx2, h2, hne2⟩
    · injection heq with hidx; subst hidx
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hw_norm, Real.sq_sqrt (orderedEigenvalues_nonneg hS_psd _),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (orderedEigenvalues_nonneg hS_psd _), inv_mul_cancel₀ hne1]
    · have hidx_ne : (⟨idx1.val, h1⟩ : Fin m) ≠ ⟨idx2.val, h2⟩ := fun hfin ↦
        heq (Subtype.ext (Fin.ext (Fin.mk.inj hfin)))
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hw_inner _ _,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hidx_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]; ring
  obtain ⟨B, hB⟩ := hu_orth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin k))
  have hw_eq_B (i : Fin m) : wVec i = √(lam i) • B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ := by
    by_cases h0 : lam i = 0
    · have hnorm0 : ‖wVec i‖ = 0 := by rw [hw_norm i, h0, Real.sqrt_zero]
      rw [norm_eq_zero.mp hnorm0, h0, Real.sqrt_zero, zero_smul]
    · have hBi := hB ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨i.isLt, h0⟩
      simp only [uInit, i.isLt, ↓reduceDIte, uCand] at hBi
      have hpos : 0 < √(lam i) :=
        Real.sqrt_pos.mpr ((orderedEigenvalues_nonneg hS_psd i).lt_of_ne' h0)
      rw [hBi, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  refine ⟨B, fun psiEps {sigmaHat} hsig ↦ ?_⟩
  let q : Fin (m + 1) → ℝ :=
    Fin.cases ((∑ j : Fin (k - m), ⟪psiEps, B ⟨m + j, by omega⟩⟫ ^ 2) / sigmaHat ^ 2)
      (fun i : Fin m ↦ ⟪psiEps, B ⟨i, by omega⟩⟫ ^ 2 / sigmaHat ^ 2)
  have hq_nonneg : ∀ i, 0 ≤ q i :=
    Fin.cases (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
      (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hq_sum : ∑ i, q i = (psiEps.ofLp ⬝ᵥ psiEps.ofLp) / sigmaHat ^ 2 := by
    have hsplit : ∑ idx : Fin k, ⟪psiEps, B idx⟫ ^ 2 = (∑ i : Fin m,
        ⟪psiEps, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩⟫ ^ 2) +
        ∑ j : Fin (k - m), ⟪psiEps, B ⟨m + j.val, by omega⟩⟫ ^ 2 := by
      rw [← (finAddSubEquiv hm).sum_comp, Fintype.sum_sum_type]; rfl
    rw [Fin.sum_univ_succ, sum_sq_inner_orthonormalBasis B psiEps, hsplit]
    simp only [q, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div]; ring
  let Qorth : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r c ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun i ↦ Fin.cases 0 (fun j ↦ (v j).ofLp i) c) r
  have hQ_orth : Qorthᵀ * Qorth = 1 := by
    ext r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    · simp [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap,
        Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    · simp [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    · simp only [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, Matrix.one_apply,
        Fin.succ_inj]
      have hvij : ∑ x : Fin m, (v i).ofLp x * (v j).ofLp x = ⟪v i, v j⟫ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hvij, orthonormal_iff_ite.mp hv_orth i j]
  have hQ_det_sq : Qorthᵀ.det * Qorth.det = 1 := by rw [← Matrix.det_mul, hQ_orth, Matrix.det_one]
  let aVec : Fin m → ℝ :=
    fun i ↦ √(lam i) * ⟪psiEps, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩⟫ / sigmaHat
  have hconj_sigma : Qorthᵀ * sigmaFromWhiten psiEps.ofLp W sigmaHat * Qorth =
      arrowheadMatrix (∑ i, q i) lam aVec := by
    ext r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, hq_sum, Function.swap]
    · have hdot : psiEps.ofLp ⬝ᵥ (W *ᵥ (v j).ofLp) =
          √(lam j) * ⟪psiEps, B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩⟫ := by
        have h1 : psiEps.ofLp ⬝ᵥ (W *ᵥ (v j).ofLp) = ⟪psiEps, wVec j⟫ := by
          rw [dotProduct_comm]; simp [wVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [h1, hw_eq_B j, inner_smul_right]
      simp only [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, sigmaFromWhiten_zero_succ,
        arrowheadMatrix_zero_succ, aVec]
      rw [← hdot]; simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.sum_div,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    · have hdot : (W *ᵥ (v i).ofLp) ⬝ᵥ psiEps.ofLp =
          √(lam i) * ⟪psiEps, B ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩⟫ := by
        have h1 : (W *ᵥ (v i).ofLp) ⬝ᵥ psiEps.ofLp = ⟪psiEps, wVec i⟫ := by
          simp [wVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [h1, hw_eq_B i, inner_smul_right]
      simp only [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, sigmaFromWhiten_succ_zero,
        arrowheadMatrix_succ_zero, aVec]
      rw [← hdot]; simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.sum_div,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    · have hquad : (v i).ofLp ⬝ᵥ (S *ᵥ (v j).ofLp) = if i = j then lam i else 0 := by
        have hvij : (v i).ofLp ⬝ᵥ (v j).ofLp = ⟪v i, v j⟫ := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hv_eig j, dotProduct_smul, smul_eq_mul, hvij, orthonormal_iff_ite.mp hv_orth i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      simp only [Qorth, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add,
        sigmaFromWhiten_succ_succ, arrowheadMatrix_succ_succ]
      rw [← hquad]; simp only [dotProduct, Matrix.mulVec, S, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hchar (mu : ℝ) : arrowheadCharPoly lam q mu = (mu •
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - sigmaFromWhiten psiEps.ofLp W sigmaHat).det := by
    set Mmu :=
      mu • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - sigmaFromWhiten psiEps.ofLp W sigmaHat
    have hsub_arr (arm : Fin m → ℝ) : mu • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        arrowheadMatrix (∑ i, q i) lam arm =
        arrowheadMatrix (mu - ∑ i, q i) (fun i ↦ mu - lam i) (fun i ↦ -arm i) := by
      ext r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp
      · simp [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
      · simp [Matrix.one_apply_ne (Fin.succ_ne_zero i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply_ne (Fin.succ_inj.ne.mpr hij)]
    have hmat : Qorthᵀ * Mmu * Qorth =
        arrowheadMatrix (mu - ∑ i, q i) (fun i ↦ mu - lam i) (fun i ↦ -aVec i) := by
      dsimp only [Mmu]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQ_orth, hconj_sigma, hsub_arr]
    have hdet1 : Mmu.det = (Qorthᵀ * Mmu * Qorth).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hQ_det_sq, one_mul]
    rw [arrowheadCharPoly_eq_det_sub_arrowheadMatrix
      (orderedEigenvalues_nonneg hS_psd) hq_nonneg mu, hsub_arr, hdet1, hmat,
      det_arrowheadMatrix, det_arrowheadMatrix]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hasq : (-aVec i) ^ 2 = lam i * q i.succ := by
      dsimp only [aVec, q]; simp only [Fin.cases_succ]
      rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt (orderedEigenvalues_nonneg hS_psd i)]; ring
    rw [neg_sq, Real.sq_sqrt (mul_nonneg (orderedEigenvalues_nonneg hS_psd i) (hq_nonneg i.succ)),
      hasq]
  set Sigma := sigmaFromWhiten psiEps.ofLp W sigmaHat
  have hprod_eq (mu : ℝ) : arrowheadCharPoly lam q mu =
      ∏ i : Fin (m + 1), (mu - orderedEigenvalues Sigma i) :=
    (hchar mu).trans (det_sub_eq_prod_orderedEigenvalues (sigmaFromWhiten_isHermitian _ _ _) mu)
  have hmin_le : minEigenvalue Sigma ≤ muMin lam q := by
    have h0 := arrowheadCharPoly_muMin (orderedEigenvalues_nonneg hS_psd) hq_nonneg
      (monotone_orderedEigenvalues S) hm_pos
    rw [hprod_eq, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i₀, _, hi₀⟩ := h0; rw [sub_eq_zero.mp hi₀]
    exact minEigenvalue_le_orderedEigenvalues Sigma i₀
  have hle_min : muMin lam q ≤ minEigenvalue Sigma := by
    have h0 : arrowheadCharPoly lam q (minEigenvalue Sigma) = 0 := by
      rw [hprod_eq]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp [minEigenvalue])
    have hlam0 : minEigenvalue Sigma ≤ lam ⟨0, hm_pos⟩ :=
      hmin_le.trans (muMin_le_lamZero (orderedEigenvalues_nonneg hS_psd) hq_nonneg hm_pos)
    by_cases hlt : minEigenvalue Sigma < lam ⟨0, hm_pos⟩
    · have hne : ∀ i : Fin m, minEigenvalue Sigma ≠ lam i := fun i ↦ by
        have hli : lam ⟨0, hm_pos⟩ ≤ lam i :=
          monotone_orderedEigenvalues S (Fin.le_def.mpr (Nat.zero_le _)); linarith
      rw [arrowheadCharPoly_eq_secularFun_mul_prod lam q hne] at h0
      have hg0 : secularFun lam q (minEigenvalue Sigma) = 0 := (mul_eq_zero.mp h0).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne i))
      exact (eq_muMin_of_secularFun_eq_zero (orderedEigenvalues_nonneg hS_psd) hq_nonneg
        (monotone_orderedEigenvalues S) hm_pos
        (minEigenvalue_nonneg (sigmaFromWhiten_posSemidef _ _ _)) hlt hg0).ge
    · rw [le_antisymm hlam0 (not_lt.mp hlt)]
      exact muMin_le_lamZero (orderedEigenvalues_nonneg hS_psd) hq_nonneg hm_pos
  refine ⟨hq_nonneg, hq_sum, hchar, ?_⟩
  unfold clrFunctional; rw [hq_sum, le_antisymm hmin_le hle_min]

/-! ### Section 6: Spectral Invariance, Similarity, and Ordered Interlacing (`§3`, `§4`) -/

/-- Off the Hermitian locus, `orderedEigenvalues` returns `0`. -/
theorem orderedEigenvalues_of_not_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ¬ M.IsHermitian) : orderedEigenvalues M = 0 := by
  simp only [orderedEigenvalues, hM, ↓reduceDIte]

private lemma monotone_eq_of_prod_X_sub_C_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (hprod : (∏ i : Fin m, (Polynomial.X - Polynomial.C (f i))) =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (g i))) :
    f = g := by
  have hmult : Finset.univ.val.map f = Finset.univ.val.map g := by
    have hr := congrArg Polynomial.roots hprod
    rwa [Polynomial.roots_prod_X_sub_C_map, Polynomial.roots_prod_X_sub_C_map] at hr
  have hcard_le (t : ℝ) :
      (Finset.univ.filter fun j : Fin m ↦ f j ≤ t).card =
        (Finset.univ.filter fun j : Fin m ↦ g j ≤ t).card := by
    have hc (u : Fin m → ℝ) :
        (Finset.univ.filter fun j : Fin m ↦ u j ≤ t).card =
          (Finset.univ.val.map u).countP (· ≤ t) := by
      rw [Finset.card_def, Finset.filter_val, Multiset.countP_map]
    rw [hc f, hc g, hmult]
  have hnot_lt : ∀ {a b : Fin m → ℝ}, Monotone a → Monotone b →
      (∀ t : ℝ, (Finset.univ.filter fun j : Fin m ↦ a j ≤ t).card =
        (Finset.univ.filter fun j : Fin m ↦ b j ≤ t).card) →
      (∀ i : Fin m, ¬ a i < b i) := by
    intro a b ha hb hce i₀ hlt
    let S₁ := Finset.univ.filter fun j : Fin m ↦ a j ≤ a i₀
    let S₂ := Finset.univ.filter fun j : Fin m ↦ b j ≤ a i₀
    have hsub : S₂ ⊂ S₁ := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i₀, ?_, ?_⟩
        · simp [S₁]
        · simp [S₂, hlt]
      · intro j hj
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_lt : j < i₀ := by
          by_contra! hle
          have := hb hle
          linarith
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha hj_lt.le
    have hlt_card := Finset.card_lt_card hsub
    exact hlt_card.ne (hce (a i₀)).symm
  funext i
  refine le_antisymm ?_ ?_
  · exact not_lt.mp (hnot_lt hg hf (fun t ↦ (hcard_le t).symm) i)
  · exact not_lt.mp (hnot_lt hf hg hcard_le i)

/-- Two real Hermitian matrices with the same characteristic polynomial have the same
`orderedEigenvalues`. -/
theorem orderedEigenvalues_eq_of_charpoly_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    orderedEigenvalues A = orderedEigenvalues B := by
  rw [charpoly_eq_prod_orderedEigenvalues hA, charpoly_eq_prod_orderedEigenvalues hB] at hchar
  exact monotone_eq_of_prod_X_sub_C_eq (monotone_orderedEigenvalues A)
    (monotone_orderedEigenvalues B) hchar

/-- For any monotone vector `d : Fin m → ℝ`, `orderedEigenvalues (diagonal d) = d`. -/
theorem orderedEigenvalues_diagonal_eq {m : ℕ} {d : Fin m → ℝ} (hd : Monotone d) :
    orderedEigenvalues (Matrix.diagonal d) = d := by
  have hchar : (Matrix.diagonal d).charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (d i)) :=
    Matrix.charpoly_diagonal d
  rw [charpoly_eq_prod_orderedEigenvalues (Matrix.isHermitian_diagonal d)] at hchar
  exact monotone_eq_of_prod_X_sub_C_eq (monotone_orderedEigenvalues (Matrix.diagonal d)) hd hchar

/-- **Orthogonal conjugation invariance (`§4`, `main.tex:325`)**: if `A` is Hermitian and
`Uᵀ * U = 1`, then `orderedEigenvalues (Uᵀ * A * U) = orderedEigenvalues A`. -/
theorem orderedEigenvalues_orthogonal_conj {m : ℕ} {A U : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) :
    orderedEigenvalues (Uᵀ * A * U) = orderedEigenvalues A := by
  have hAU : (Uᵀ * A * U).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U hA
  have hU_unit : IsUnit U.det := by
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨U.det, hdet⟩
  have hU' : U * Uᵀ = 1 := by
    have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
    rw [← hinv]
    exact Matrix.mul_nonsing_inv U hU_unit
  have hchar : (Uᵀ * A * U).charpoly = A.charpoly := by
    rw [Matrix.mul_assoc Uᵀ A U, Matrix.charpoly_mul_comm Uᵀ (A * U), Matrix.mul_assoc A U Uᵀ,
      hU', Matrix.mul_one]
  exact orderedEigenvalues_eq_of_charpoly_eq hAU hA hchar

/-- **Similarity between `concMatrix` and `symConcMatrix` (`main.tex:91, 151`)**:
`Ω̂̃_{V_X}^{1/2} * concMatrix * Ω̂̃_{V_X}^{-1/2} = symConcMatrix`. -/
theorem concMatrix_similarity {n k m : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (beta0 : Fin m → ℝ)
    (hnk : (k : ℝ) < (n : ℝ))
    (hOmega : ((1 / ((n : ℝ) - k)) •
      ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)).PosDef) :
    let hatTildeOmegaVX :=
      (1 / ((n : ℝ) - k)) • ((xTilde Z y X beta0)ᵀ * annihilatorMat Z * xTilde Z y X beta0)
    CFC.sqrt hatTildeOmegaVX * concMatrix Z y X beta0 * (CFC.sqrt hatTildeOmegaVX)⁻¹ =
      symConcMatrix Z y X beta0 := by
  intro hatTildeOmegaVX
  have hnk_ne : (n : ℝ) - k ≠ 0 := sub_ne_zero.mpr hnk.ne'
  set Xtilde := xTilde Z y X beta0
  set G := Xtildeᵀ * annihilatorMat Z * Xtilde
  set P := Xtildeᵀ * projMat Z * Xtilde
  have hG_eq : G = ((n : ℝ) - k) • hatTildeOmegaVX := by
    dsimp only [hatTildeOmegaVX]; rw [smul_smul, mul_one_div_cancel hnk_ne, one_smul]
  have hunit_G : IsUnit G := by
    refine isUnit_iff_exists_inv.mpr ⟨((n : ℝ) - k)⁻¹ • hatTildeOmegaVX⁻¹, ?_⟩
    rw [hG_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hnk_ne, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hOmega.isUnit)]
  have hinv_omega : hatTildeOmegaVX⁻¹ = ((n : ℝ) - k) • G⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc hatTildeOmegaVX * (((n : ℝ) - k) • G⁻¹)
        = ((1 / ((n : ℝ) - k)) * ((n : ℝ) - k)) • (G * G⁻¹) := by
            dsimp only [hatTildeOmegaVX]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [one_div_mul_cancel hnk_ne, one_smul,
            Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hunit_G)]
  have hconc_eq : concMatrix Z y X beta0 = hatTildeOmegaVX⁻¹ * P := by
    unfold concMatrix; dsimp only [Xtilde, G, P]; rw [hinv_omega, Matrix.smul_mul]
  have hinv_sq :
      hatTildeOmegaVX⁻¹ = (CFC.sqrt hatTildeOmegaVX)⁻¹ * (CFC.sqrt hatTildeOmegaVX)⁻¹ := by
    simpa only [hOmega.inv_cfc_sqrt_transpose] using hOmega.inv_cfc_sqrt_mul_transpose.symm
  rw [hconc_eq, hinv_sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt hatTildeOmegaVX),
    hOmega.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.one_mul]
  simp only [symConcMatrix, hatTildeOmegaVX, P, Xtilde]

/-- **Increasingly ordered eigenvalue interlacing for arrowhead matrices (`§3`, `main.tex:271`)**:
for `Monotone d`, the increasingly ordered eigenvalues `μ₀ ≤ μ₁ ≤ … ≤ μₘ` of
`arrowheadMatrix d₀ d a` interlace `d`: `μᵢ ≤ dᵢ ≤ μ_{i+1}`. -/
theorem orderedEigenvalues_arrowheadMatrix_interlacing {m : ℕ} (d₀ : ℝ) {d : Fin m → ℝ}
    (hd : Monotone d) (a : Fin m → ℝ) (i : Fin m) :
    orderedEigenvalues (arrowheadMatrix d₀ d a) i.castSucc ≤ d i ∧
      d i ≤ orderedEigenvalues (arrowheadMatrix d₀ d a) i.succ := by
  have hA := arrowheadMatrix_isHermitian d₀ d a
  have hD := Matrix.isHermitian_diagonal d
  obtain ⟨hlo, hup⟩ := arrowhead_eigenvalue_interlacing d₀ d a i.rev
  have hd_eq : hD.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i.rev) = d i := by
    have hdiag := orderedEigenvalues_diagonal_eq hd
    simpa only [orderedEigenvalues, hD, ↓reduceDIte] using congrFun hdiag i
  have hcast_eq : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm i.rev.succ) =
      orderedEigenvalues (arrowheadMatrix d₀ d a) i.castSucc := by
    simp only [orderedEigenvalues, hA, ↓reduceDIte]
    congr 1; ext; simp [Fin.val_rev]; omega
  have hsucc_eq : hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm i.rev.castSucc) =
      orderedEigenvalues (arrowheadMatrix d₀ d a) i.succ := by
    simp only [orderedEigenvalues, hA, ↓reduceDIte]
    congr 1; ext; simp [Fin.val_rev]
  rw [hd_eq, hcast_eq] at hlo
  rw [hd_eq, hsucc_eq] at hup
  exact ⟨hlo, hup⟩

/-- **Sorted roots and interlacing for `Σ(Ψ_ε, W, σ̂)` (`§3`, `main.tex:271`)**: for `0 < m ≤ k`,
`σ̂ > 0`, `λ = orderedEigenvalues (Wᵀ W)`, and `μ = orderedEigenvalues (sigmaFromWhiten Ψ_ε W σ̂)`,
`μ₀ = μ_min(λ, q)` and `μᵢ ≤ λᵢ ≤ μ_{i+1}` for all `i : Fin m`. -/
theorem orderedEigenvalues_sigmaFromWhiten_interlacing {k m : ℕ} (hm_pos : 0 < m) (hm : m ≤ k)
    (W : Matrix (Fin k) (Fin m) ℝ) (psiEps : EuclideanSpace ℝ (Fin k)) {sigmaHat : ℝ}
    (hsig : 0 < sigmaHat) :
    ∃ q : Fin (m + 1) → ℝ, (∀ i, 0 ≤ q i) ∧
      (∑ i, q i = (psiEps.ofLp ⬝ᵥ psiEps.ofLp) / sigmaHat ^ 2) ∧
      (∀ t : ℝ, arrowheadCharPoly (orderedEigenvalues (Wᵀ * W)) q t =
        ∏ j : Fin (m + 1), (t - orderedEigenvalues (sigmaFromWhiten psiEps.ofLp W sigmaHat) j)) ∧
      orderedEigenvalues (sigmaFromWhiten psiEps.ofLp W sigmaHat) 0 =
        muMin (orderedEigenvalues (Wᵀ * W)) q ∧
      ∀ i : Fin m,
        orderedEigenvalues (sigmaFromWhiten psiEps.ofLp W sigmaHat) i.castSucc ≤
          orderedEigenvalues (Wᵀ * W) i ∧
        orderedEigenvalues (Wᵀ * W) i ≤
          orderedEigenvalues (sigmaFromWhiten psiEps.ofLp W sigmaHat) i.succ := by
  obtain ⟨B, hB⟩ := exists_orthonormal_spectral_reduction hm_pos hm W
  obtain ⟨hq_nn, hq_sum, hchar, hclr⟩ := hB psiEps hsig
  let lam := orderedEigenvalues (Wᵀ * W)
  let q : Fin (m + 1) → ℝ :=
    Fin.cases ((∑ j : Fin (k - m), ⟪psiEps, B ⟨m + j, by omega⟩⟫ ^ 2) / sigmaHat ^ 2)
      (fun i : Fin m ↦ ⟪psiEps, B ⟨i, by omega⟩⟫ ^ 2 / sigmaHat ^ 2)
  let A := arrowheadMatrix (∑ i, q i) lam (fun i ↦ √(lam i * q i.succ))
  let Sigma := sigmaFromWhiten psiEps.ofLp W sigmaHat
  have hS_psd : (Wᵀ * W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  have hchar_poly : A.charpoly = Sigma.charpoly := by
    have h1 := charpoly_eq_prod_orderedEigenvalues (arrowheadMatrix_isHermitian (∑ i, q i) lam
      (fun i ↦ √(lam i * q i.succ)))
    have h2 := charpoly_eq_prod_orderedEigenvalues (sigmaFromWhiten_isHermitian psiEps.ofLp W
      sigmaHat)
    have h3 : (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (orderedEigenvalues A j))) =
        ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (orderedEigenvalues Sigma j)) := by
      have hpoly_eq : ∀ t : ℝ, (∏ j : Fin (m + 1), (t - orderedEigenvalues A j)) =
          ∏ j : Fin (m + 1), (t - orderedEigenvalues Sigma j) := fun t ↦ by
        rw [← det_sub_eq_prod_orderedEigenvalues (arrowheadMatrix_isHermitian _ _ _) t,
          ← arrowheadCharPoly_eq_det_sub_arrowheadMatrix (orderedEigenvalues_nonneg hS_psd)
            hq_nn t,
          hchar t, det_sub_eq_prod_orderedEigenvalues (sigmaFromWhiten_isHermitian _ _ _) t]
      exact Polynomial.funext fun t ↦ by
        simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] using hpoly_eq t
    rw [h1, h2, h3]
  have heig_eq : orderedEigenvalues A = orderedEigenvalues Sigma :=
    orderedEigenvalues_eq_of_charpoly_eq (arrowheadMatrix_isHermitian _ _ _)
      (sigmaFromWhiten_isHermitian _ _ _) hchar_poly
  have hmin_eq : orderedEigenvalues Sigma 0 = muMin lam q := by
    have hclr' : clrFunctional psiEps.ofLp W sigmaHat =
        (psiEps.ofLp ⬝ᵥ psiEps.ofLp) / sigmaHat ^ 2 -
          orderedEigenvalues Sigma 0 := rfl
    rw [hclr, hq_sum] at hclr'; linarith
  refine ⟨q, hq_nn, hq_sum, fun t ↦ (hchar t).trans
    (det_sub_eq_prod_orderedEigenvalues (sigmaFromWhiten_isHermitian _ _ _) t), hmin_eq, fun i ↦ ?_⟩
  rw [← heig_eq]
  exact orderedEigenvalues_arrowheadMatrix_interlacing (∑ j, q j) (monotone_orderedEigenvalues _)
    (fun j ↦ √(lam j * q j.succ)) i

end
end Papers.arxiv_2509_04144
