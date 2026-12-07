module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Besson, "Covariance matrix
   estimation in the singular case using regularized Cholesky factor", arXiv:2505.16302,
   https://arxiv.org/abs/2505.16302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2505_16302.BlockCholesky

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Stein's Loss and Finite-Sample Optimal Augmented Cholesky Covariance Estimation

This module formalizes the augmented Cholesky covariance estimator, Stein's loss function, its
link to centered multivariate Gaussian Kullback–Leibler divergence, the block-triangular loss
decomposition, and the finite-sample optimal (FSOPT) covariance estimator from Section 2.1
(equations (2)–(3)) and Section 2.2 (equations (8)–(12)) of Olivier Besson, *"Covariance matrix
estimation in the singular case using regularized Cholesky factor"* (`arXiv:2505.16302v2`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.16302».augmentedCholeskyFactor`,
  `Papers.«arxiv-2505.16302».augmentedCholeskyEstimator`,
  `Papers.«arxiv-2505.16302».augmentedCholeskyEstimator_posDef`,
  `Papers.«arxiv-2505.16302».det_augmentedCholeskyEstimator`: augmented lower-triangular Cholesky
  factor `G̃ = [G₁₁ 0; G₂₁ G̃₂₂]` and positive-definite covariance estimator `Σ̂ = G̃ D G̃ᵀ`
  (equation (2)).
* `Papers.«arxiv-2505.16302».steinLoss_eq_two_mul_toReal_klDiv_add`,
  `Papers.«arxiv-2505.16302».card_le_steinLoss`,
  `Papers.«arxiv-2505.16302».steinLoss_eq_card_iff`: equivalence between Stein's loss `L(Σ̂, Σ)`
  and centered multivariate Gaussian Kullback–Leibler divergence, lower bound `p ≤ L(Σ̂, Σ)`, and
  unique global minimum at `Σ̂ = Σ` (equation (3)).
* `Papers.«arxiv-2505.16302».inv_cholesky_mul_augmentedCholeskyFactor`,
  `Papers.«arxiv-2505.16302».steinLoss_augmentedCholeskyEstimator`,
  `Papers.«arxiv-2505.16302».trace_mul_diagonal_mul_transpose_eq_sum`: block product `L⁻¹ G̃`,
  additive block decomposition of Stein's loss, and quadratic column expansion
  (equations (8)–(10)).
* `Papers.«arxiv-2505.16302».fsoptDiag₁`, `Papers.«arxiv-2505.16302».fsoptDiag₁_pos`,
  `Papers.«arxiv-2505.16302».fsoptDiag`, `Papers.«arxiv-2505.16302».fsoptDiag_pos`,
  `Papers.«arxiv-2505.16302».steinLoss_fsopt_le`,
  `Papers.«arxiv-2505.16302».steinLoss_eq_fsopt_iff`: finite-sample optimal (FSOPT) weights and
  global optimality and uniqueness theorem (equations (11)–(12)).

## Source correspondence

Corresponds to `reg_chol_singular_arxiv.tex` (`arXiv:2505.16302v2`):

* Section 2.1 (`\subsection{Outline}`):
  * Equation (2): `augmentedCholeskyFactor`, `augmentedCholeskyEstimator`,
    `augmentedCholeskyEstimator_blocks`, `augmentedCholeskyEstimator_posDef`,
    `det_augmentedCholeskyEstimator`.
  * Equation (3) (`\label{loss_function}`): `steinLoss_eq_two_mul_toReal_klDiv_add`,
    `card_le_steinLoss`, `steinLoss_eq_card_iff`.
* Section 2.2 (`\subsection{Finite-sample optimum estimator}`):
  * Equation (8): `inv_cholesky_mul_augmentedCholeskyFactor`.
  * Equation (9): `steinLoss_augmentedCholeskyEstimator`.
  * Equation (10): `trace_mul_diagonal_mul_transpose_eq_sum`.
  * Equations (11)–(12): `fsoptDiag₁`, `fsoptDiag₁_pos`, `fsoptDiag`, `fsoptDiag_pos`,
    `steinLoss_fsopt_le`, `steinLoss_eq_fsopt_iff`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped Matrix

namespace Papers.arxiv_2505_16302

/-! ### 1. Augmented Cholesky Factor and Covariance Estimator -/

section AugmentedCholesky

/-- Augmented `p × p` lower-triangular Cholesky factor `G̃ = [G₁₁ 0; G₂₁ G̃₂₂]` with positive
diagonal entries obtained by filling the missing `(p - n) × (p - n)` lower-right block with
`G̃₂₂` (equation (2)). -/
def augmentedCholeskyFactor {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) :
    PosDiagLowerTriangular p :=
  assembleLowerBlock hnp G₁₁ G₂₁ Gtilde₂₂

@[simp]
theorem augmentedCholeskyFactor_coe {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n)) :
    (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1 =
      assembleBlocks hnp G₁₁.1 0 G₂₁ Gtilde₂₂.1 :=
  assembleLowerBlock_coe hnp G₁₁ G₂₁ Gtilde₂₂

/-- Regularized Cholesky covariance estimator `Σ̂ = G̃ D G̃ᵀ` formed from the augmented Cholesky
factor `G̃` and a diagonal matrix `D = diag(d)` (equation (2)). -/
def augmentedCholeskyEstimator {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1 * Matrix.diagonal d *
    ((augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1)ᵀ

/-- Definitional unfolding of `augmentedCholeskyEstimator`. -/
theorem augmentedCholeskyEstimator_def {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    (d : Fin p → ℝ) :
    augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d =
      (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1 * Matrix.diagonal d *
        ((augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1)ᵀ := by
  ext i j
  rw [augmentedCholeskyEstimator]

/-- Block form of the augmented Cholesky covariance estimator `Σ̂ = G̃ D G̃ᵀ` (equation (2)). -/
theorem augmentedCholeskyEstimator_blocks {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    (d : Fin p → ℝ) :
    let D₁ := Matrix.diagonal fun j : Fin n ↦ d (Fin.castLE hnp j)
    let D₂ := Matrix.diagonal fun k : Fin (p - n) ↦ d ⟨n + k.1, by omega⟩
    augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d =
      assembleBlocks hnp
        (G₁₁.1 * D₁ * G₁₁.1ᵀ)
        (G₁₁.1 * D₁ * G₂₁ᵀ)
        (G₂₁ * D₁ * G₁₁.1ᵀ)
        (G₂₁ * D₁ * G₂₁ᵀ + Gtilde₂₂.1 * D₂ * Gtilde₂₂.1ᵀ) := by
  dsimp only
  rw [augmentedCholeskyEstimator_def, augmentedCholeskyFactor_coe,
    diagonal_eq_assembleBlocks hnp d, assembleBlocks_transpose, assembleBlocks_mul,
    assembleBlocks_mul]
  simp [Matrix.mul_assoc]

/-- When all diagonal weights `d j` are strictly positive, the augmented Cholesky covariance
estimator `Σ̂ = G̃ D G̃ᵀ` is symmetric positive definite (equation (2)). -/
theorem augmentedCholeskyEstimator_posDef {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    {d : Fin p → ℝ} (hd : ∀ j, 0 < d j) :
    (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d).PosDef := by
  set Gtilde := augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂
  have hU : IsUnit Gtilde.1 :=
    (Matrix.isUnit_iff_isUnit_det Gtilde.1).mpr (posDiagLower_isUnit_det Gtilde)
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  simpa only [augmentedCholeskyEstimator_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU)

/-- Determinant of the augmented Cholesky covariance estimator `Σ̂ = G̃ D G̃ᵀ` (equation (2)). -/
theorem det_augmentedCholeskyEstimator {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    (d : Fin p → ℝ) :
    (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d).det =
      (∏ j : Fin n, G₁₁.1 j j ^ 2) * (∏ k : Fin (p - n), Gtilde₂₂.1 k k ^ 2) *
        (∏ i : Fin p, d i) := by
  rw [augmentedCholeskyEstimator_def, augmentedCholeskyFactor_coe, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, det_assembleBlocks_zero₁₂,
    Matrix.det_of_isLowerTriangular G₁₁.1 G₁₁.2.1,
    Matrix.det_of_isLowerTriangular Gtilde₂₂.1 Gtilde₂₂.2.1]
  simp only [sq, Finset.prod_mul_distrib]
  ring

end AugmentedCholesky

/-! ### 2. Stein's Loss and Multivariate Gaussian KL Divergence -/

section SteinLossKL

private lemma steinLoss_eq_of_posDef {p : ℕ} (Shat : Matrix (Fin p) (Fin p) ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    steinLoss Shat S = (Shat * S⁻¹).trace - Real.log (Shat * S⁻¹).det := by
  let A : PosDefMatrix p := ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.1 hS.1⟩, hS⟩
  set L : PosDiagLowerTriangular p := TauCeti.cholesky A
  have hL_mul : L.1 * L.1ᵀ = S := TauCeti.cholesky_mul_transpose A
  have hL_unit : IsUnit L.1.det := posDiagLower_isUnit_det L
  have hL_inv_unit : IsUnit L.1⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact hL_unit.inv
  have hS_inv : S⁻¹ = (L.1⁻¹)ᵀ * L.1⁻¹ := by
    rw [← hL_mul, Matrix.mul_inv_rev, (Matrix.transpose_nonsing_inv L.1).symm]
  have hconj_S : L.1⁻¹ * S * (L.1⁻¹)ᵀ = 1 := by
    calc L.1⁻¹ * S * (L.1⁻¹)ᵀ
        = L.1⁻¹ * (L.1 * L.1ᵀ) * (L.1⁻¹)ᵀ := by rw [hL_mul]
      _ = (L.1⁻¹ * L.1) * (L.1ᵀ * (L.1⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
        rw [Matrix.nonsing_inv_mul L.1 hL_unit, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul L.1 hL_unit, Matrix.transpose_one]
      _ = 1 := Matrix.mul_one 1
  have htr : (L.1⁻¹ * Shat * (L.1⁻¹)ᵀ).trace = (Shat * S⁻¹).trace := by
    rw [Matrix.trace_mul_comm (L.1⁻¹ * Shat) (L.1⁻¹)ᵀ,
      ← Matrix.mul_assoc (L.1⁻¹)ᵀ L.1⁻¹ Shat, ← hS_inv, Matrix.trace_mul_comm S⁻¹ Shat]
  have hdet : (L.1⁻¹ * Shat * (L.1⁻¹)ᵀ).det = (Shat * S⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', hS_inv, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    ring
  rw [← steinLoss_congruence hL_inv_unit Shat S, hconj_S, steinLoss_eq_trace_sub_log_det_one,
    htr, hdet]

/-- Relation between Stein's loss `L(Σ̂, Σ)` and the Kullback–Leibler divergence between centered
multivariate Gaussian laws `N(0, Σ̂)` and `N(0, Σ)` on `EuclideanSpace ℝ (Fin p)`:
`L(Σ̂, Σ) = 2 * D_KL(N(0, Σ̂) ‖ N(0, Σ)) + p` (equation (3)). -/
theorem steinLoss_eq_two_mul_toReal_klDiv_add {p : ℕ}
    {Shat S : Matrix (Fin p) (Fin p) ℝ} (hShat : Shat.PosDef) (hS : S.PosDef) :
    steinLoss Shat S =
      2 * (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) Shat)
        (multivariateGaussian 0 S)).toReal + p := by
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hShat hS, Fintype.card_fin]
  have hdet_hat : 0 < Shat.det := hShat.det_pos
  have hdet_sig : 0 < S.det := hS.det_pos
  have hdet_prod : (Shat * S⁻¹).det = Shat.det / S.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]
  have hlog : Real.log (S.det / Shat.det) = -Real.log (Shat * S⁻¹).det := by
    rw [hdet_prod, Real.log_div hdet_sig.ne' hdet_hat.ne', Real.log_div hdet_hat.ne' hdet_sig.ne']
    ring
  rw [hlog, Matrix.trace_mul_comm S⁻¹ Shat, steinLoss_eq_of_posDef Shat hS]
  ring

/-- Stein's loss on symmetric positive-definite `p × p` matrices is bounded below by `p`
(equation (3)). -/
theorem card_le_steinLoss {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    (p : ℝ) ≤ steinLoss Shat S := by
  rw [steinLoss_eq_two_mul_toReal_klDiv_add hShat hS]
  have hnn : 0 ≤ (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) Shat)
      (multivariateGaussian 0 S)).toReal := ENNReal.toReal_nonneg
  linarith

/-- On symmetric positive-definite matrices, Stein's loss `L(Σ̂, Σ)` attains its minimum value `p`
if and only if `Σ̂ = Σ` (equation (3)). -/
theorem steinLoss_eq_card_iff {p : ℕ} {Shat S : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    steinLoss Shat S = p ↔ Shat = S := by
  constructor
  · intro heq
    rw [steinLoss_eq_two_mul_toReal_klDiv_add hShat hS] at heq
    have hkl_zero_real :
        (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) Shat)
          (multivariateGaussian 0 S)).toReal = 0 := by
      linarith
    have hne_top := klDiv_multivariateGaussian_ne_top (m₁ := (0 : EuclideanSpace ℝ (Fin p)))
      (m₂ := 0) hShat hS
    have hkl_zero :
        klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) Shat)
          (multivariateGaussian 0 S) = 0 := by
      rw [← ENNReal.ofReal_toReal hne_top, hkl_zero_real, ENNReal.ofReal_zero]
    have hmeas_eq :
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) Shat =
          multivariateGaussian 0 S :=
      klDiv_eq_zero_iff.mp hkl_zero
    have hcov := congrArg TauCeti.covMatrix hmeas_eq
    simpa only [covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) hShat.posSemidef,
      covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) hS.posSemidef] using hcov
  · intro heq
    rw [heq, steinLoss_eq_of_posDef S hS]
    have hinv : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    simp [hinv]

end SteinLossKL

/-! ### 3. Block Inverse and Stein's Loss Decomposition -/

section LossDecomposition

/-- Block matrix product `L⁻¹ G̃` relating the inverse population Cholesky factor `L⁻¹` and the
augmented sample Cholesky factor `G̃` (equation (8)). -/
theorem inv_cholesky_mul_augmentedCholeskyFactor {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    (L : PosDiagLowerTriangular p) :
    let L₁₁ := lowerBlock₁₁ hnp L
    let L₂₁ := lowerBlock₂₁ hnp L
    let L₂₂ := lowerBlock₂₂ hnp L
    L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1 =
      assembleBlocks hnp (L₁₁.1⁻¹ * G₁₁.1) 0
        (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))
        (L₂₂.1⁻¹ * Gtilde₂₂.1) := by
  dsimp only
  set L₁₁ := lowerBlock₁₁ hnp L
  set L₂₁ := lowerBlock₂₁ hnp L
  set L₂₂ := lowerBlock₂₂ hnp L
  have hL : L.1 = assembleBlocks hnp L₁₁.1 0 L₂₁ L₂₂.1 := eq_assembleBlocks_lowerBlocks hnp L
  rw [hL, assembleBlocks_inv_lower hnp (posDiagLower_isUnit_det L₁₁)
    (posDiagLower_isUnit_det L₂₂), augmentedCholeskyFactor_coe, assembleBlocks_mul]
  congr 1
  · simp
  · simp
  · rw [Matrix.neg_mul, Matrix.mul_sub, neg_add_eq_sub, sub_eq_add_neg, add_comm]
    simp only [Matrix.mul_assoc]
    rw [add_comm, ← sub_eq_add_neg]
  · simp

private lemma assembleBlocks_apply {n p : ℕ} (hnp : n ≤ p)
    (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin (p - n)) ℝ)
    (A₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ) (i j : Fin p) :
    assembleBlocks hnp A₁₁ A₁₂ A₂₁ A₂₂ i j =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ((splitEquiv hnp).symm i) ((splitEquiv hnp).symm j) := by
  have h := congrFun (congrFun (assembleBlocks_submatrix hnp A₁₁ A₁₂ A₂₁ A₂₂)
    ((splitEquiv hnp).symm i)) ((splitEquiv hnp).symm j)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using h

private lemma fromRows_submatrix_mul_diag_mul_transpose {n p : ℕ} (hnp : n ≤ p)
    (M₁ : Matrix (Fin n) (Fin n) ℝ) (M₂ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (d₁ : Fin n → ℝ) :
    (Matrix.fromRows M₁ M₂).submatrix (splitEquiv hnp).symm id * Matrix.diagonal d₁ *
        ((Matrix.fromRows M₁ M₂).submatrix (splitEquiv hnp).symm id)ᵀ =
      assembleBlocks hnp (M₁ * Matrix.diagonal d₁ * M₁ᵀ) (M₁ * Matrix.diagonal d₁ * M₂ᵀ)
        (M₂ * Matrix.diagonal d₁ * M₁ᵀ) (M₂ * Matrix.diagonal d₁ * M₂ᵀ) := by
  ext i j
  rw [assembleBlocks_apply]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases (splitEquiv hnp).symm i with i' | i' <;>
    rcases (splitEquiv hnp).symm j with j' | j' <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']

/-- Additive block decomposition of Stein's loss `L(G̃ D G̃ᵀ, L Lᵀ)` separating the `n`-column
partial Cholesky contribution from the `(p - n) × (p - n)` augmentation block (equation (9)). -/
theorem steinLoss_augmentedCholeskyEstimator {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    let d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
    let d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    let L₁₁ := lowerBlock₁₁ hnp L
    let L₂₂ := lowerBlock₂₂ hnp L
    steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d) (L.1 * L.1ᵀ) =
      ((L.1⁻¹ * G) * Matrix.diagonal d₁ * (L.1⁻¹ * G)ᵀ).trace -
        Real.log (Matrix.diagonal d₁).det -
        Real.log (L₁₁.1⁻¹ * G₁₁.1 * G₁₁.1ᵀ * L₁₁.1⁻¹ᵀ).det +
        steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) := by
  dsimp only
  set d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
  set d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
  set G := partialCholeskyFactor hnp G₁₁ G₂₁
  set L₁₁ := lowerBlock₁₁ hnp L
  set L₂₁ := lowerBlock₂₁ hnp L
  set L₂₂ := lowerBlock₂₂ hnp L
  set B₁₁ : Matrix (Fin n) (Fin n) ℝ := L₁₁.1⁻¹ * G₁₁.1
  set B₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ := L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)
  set B₂₂ : Matrix (Fin (p - n)) (Fin (p - n)) ℝ := L₂₂.1⁻¹ * Gtilde₂₂.1
  have hL_unit : IsUnit L.1.det := posDiagLower_isUnit_det L
  have hL₂₂_unit : IsUnit L₂₂.1.det := posDiagLower_isUnit_det L₂₂
  have hcong₁ :
      steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d) (L.1 * L.1ᵀ) =
        steinLoss ((L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1) *
          Matrix.diagonal d *
          (L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1)ᵀ) 1 := by
    have hL_inv_unit : IsUnit L.1⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact hL_unit.inv
    rw [← steinLoss_congruence hL_inv_unit]
    congr 1
    · simp only [augmentedCholeskyEstimator_def, Matrix.transpose_mul, Matrix.mul_assoc]
    · calc L.1⁻¹ * (L.1 * L.1ᵀ) * L.1⁻¹ᵀ
          = (L.1⁻¹ * L.1) * (L.1ᵀ * L.1⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul L.1 hL_unit, ← Matrix.transpose_mul,
            Matrix.nonsing_inv_mul L.1 hL_unit, Matrix.transpose_one]
        _ = 1 := Matrix.mul_one 1
  have hcong₂ :
      steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) =
        steinLoss (B₂₂ * Matrix.diagonal d₂ * B₂₂ᵀ) 1 := by
    have hL₂₂_inv_unit : IsUnit L₂₂.1⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact hL₂₂_unit.inv
    rw [← steinLoss_congruence hL₂₂_inv_unit]
    congr 1
    · simp only [B₂₂, Matrix.transpose_mul, Matrix.mul_assoc]
    · calc L₂₂.1⁻¹ * (L₂₂.1 * L₂₂.1ᵀ) * L₂₂.1⁻¹ᵀ
          = (L₂₂.1⁻¹ * L₂₂.1) * (L₂₂.1ᵀ * L₂₂.1⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul L₂₂.1 hL₂₂_unit, ← Matrix.transpose_mul,
            Matrix.nonsing_inv_mul L₂₂.1 hL₂₂_unit, Matrix.transpose_one]
        _ = 1 := Matrix.mul_one 1
  have hW : L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1 =
      assembleBlocks hnp B₁₁ 0 B₂₁ B₂₂ :=
    inv_cholesky_mul_augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂ L
  have hW_prod :
      assembleBlocks hnp B₁₁ 0 B₂₁ B₂₂ * Matrix.diagonal d *
          (assembleBlocks hnp B₁₁ 0 B₂₁ B₂₂)ᵀ =
        assembleBlocks hnp
          (B₁₁ * Matrix.diagonal d₁ * B₁₁ᵀ)
          (B₁₁ * Matrix.diagonal d₁ * B₂₁ᵀ)
          (B₂₁ * Matrix.diagonal d₁ * B₁₁ᵀ)
          (B₂₁ * Matrix.diagonal d₁ * B₂₁ᵀ + B₂₂ * Matrix.diagonal d₂ * B₂₂ᵀ) := by
    rw [diagonal_eq_assembleBlocks hnp d, assembleBlocks_transpose, assembleBlocks_mul,
      assembleBlocks_mul]
    simp [d₁, d₂, Matrix.mul_assoc]
  have hG_prod :
      (L.1⁻¹ * G) * Matrix.diagonal d₁ * (L.1⁻¹ * G)ᵀ =
        assembleBlocks hnp
          (B₁₁ * Matrix.diagonal d₁ * B₁₁ᵀ)
          (B₁₁ * Matrix.diagonal d₁ * B₂₁ᵀ)
          (B₂₁ * Matrix.diagonal d₁ * B₁₁ᵀ)
          (B₂₁ * Matrix.diagonal d₁ * B₂₁ᵀ) := by
    rw [inv_cholesky_mul_partialCholeskyFactor hnp G₁₁ G₂₁ L]
    exact fromRows_submatrix_mul_diag_mul_transpose hnp B₁₁ B₂₁ d₁
  have htr :
      ((L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1) * Matrix.diagonal d *
          (L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1)ᵀ).trace =
        ((L.1⁻¹ * G) * Matrix.diagonal d₁ * (L.1⁻¹ * G)ᵀ).trace +
          (B₂₂ * Matrix.diagonal d₂ * B₂₂ᵀ).trace := by
    rw [hW, hW_prod, hG_prod, trace_assembleBlocks, trace_assembleBlocks, Matrix.trace_add]
    ring
  have hdet_eq :
      ((L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1) * Matrix.diagonal d *
          (L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1)ᵀ).det =
        (Matrix.diagonal d₁).det * (B₁₁ * B₁₁ᵀ).det *
          (B₂₂ * Matrix.diagonal d₂ * B₂₂ᵀ).det := by
    dsimp only [d₁, d₂]
    rw [hW, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose (assembleBlocks hnp B₁₁ 0 B₂₁ B₂₂), det_assembleBlocks_zero₁₂,
      diagonal_eq_assembleBlocks hnp d, det_assembleBlocks_zero₁₂]
    simp only [Matrix.det_mul, Matrix.det_transpose]
    ring
  have hpos_d₁ : 0 < (Matrix.diagonal d₁).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun j _ ↦ hd (Fin.castLE hnp j)
  have hpos_d₂ : 0 < (Matrix.diagonal d₂).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun k _ ↦ hd ⟨n + k.1, by omega⟩
  have hB₁₁_det_ne : B₁₁.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (posDiagLower_det_pos L₁₁).ne')
      (posDiagLower_det_pos G₁₁).ne'
  have hB₂₂_det_ne : B₂₂.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (posDiagLower_det_pos L₂₂).ne')
      (posDiagLower_det_pos Gtilde₂₂).ne'
  have hpos_B₁₁ : 0 < (B₁₁ * B₁₁ᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero hB₁₁_det_ne
  have hpos_B₂₂ : 0 < (B₂₂ * Matrix.diagonal d₂ * B₂₂ᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hsq : 0 < B₂₂.det * B₂₂.det := mul_self_pos.mpr hB₂₂_det_ne
    nlinarith [hpos_d₂]
  have hlog :
      Real.log ((L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1) *
          Matrix.diagonal d *
          (L.1⁻¹ * (augmentedCholeskyFactor hnp G₁₁ G₂₁ Gtilde₂₂).1)ᵀ).det =
        Real.log (Matrix.diagonal d₁).det + Real.log (B₁₁ * B₁₁ᵀ).det +
          Real.log (B₂₂ * Matrix.diagonal d₂ * B₂₂ᵀ).det := by
    rw [hdet_eq, Real.log_mul (mul_pos hpos_d₁ hpos_B₁₁).ne' hpos_B₂₂.ne',
      Real.log_mul hpos_d₁.ne' hpos_B₁₁.ne']
  have hB₁₁_prod : B₁₁ * B₁₁ᵀ = L₁₁.1⁻¹ * G₁₁.1 * G₁₁.1ᵀ * L₁₁.1⁻¹ᵀ := by
    simp only [B₁₁, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hcong₁, hcong₂, steinLoss_eq_trace_sub_log_det_one, steinLoss_eq_trace_sub_log_det_one,
    htr, hlog, hB₁₁_prod]
  ring

/-- Quadratic trace identity `tr((L⁻¹ G) D₁ (L⁻¹ G)ᵀ) = ∑ j, d₁ j * (gⱼᵀ Σ⁻¹ gⱼ)` where `gⱼ` is
the `j`-th column of `G` and `Σ = L Lᵀ` (equation (10)). -/
theorem trace_mul_diagonal_mul_transpose_eq_sum {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L : PosDiagLowerTriangular p)
    (d₁ : Fin n → ℝ) :
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    ((L.1⁻¹ * G) * Matrix.diagonal d₁ * (L.1⁻¹ * G)ᵀ).trace =
      ∑ j : Fin n, d₁ j * (Matrix.col G j ⬝ᵥ ((L.1 * L.1ᵀ)⁻¹ *ᵥ Matrix.col G j)) := by
  dsimp only
  set G := partialCholeskyFactor hnp G₁₁ G₂₁
  set A : Matrix (Fin p) (Fin n) ℝ := L.1⁻¹ * G
  have htr : (A * Matrix.diagonal d₁ * Aᵀ).trace =
      ∑ j : Fin n, d₁ j * (Matrix.col A j ⬝ᵥ Matrix.col A j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, dotProduct, Matrix.col_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hcol : Matrix.col A j = L.1⁻¹ *ᵥ Matrix.col G j := by
    ext i
    simp [A, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hinv_t : (L.1ᵀ)⁻¹ = (L.1⁻¹)ᵀ := (Matrix.transpose_nonsing_inv L.1).symm
  have hS_inv : (L.1 * L.1ᵀ)⁻¹ = (L.1⁻¹)ᵀ * L.1⁻¹ := by
    rw [Matrix.mul_inv_rev, hinv_t]
  rw [hcol]
  calc (L.1⁻¹ *ᵥ Matrix.col G j) ⬝ᵥ (L.1⁻¹ *ᵥ Matrix.col G j)
      = ((L.1⁻¹ *ᵥ Matrix.col G j) ᵥ* L.1⁻¹) ⬝ᵥ Matrix.col G j := by
        rw [Matrix.dotProduct_mulVec]
    _ = ((L.1⁻¹)ᵀ *ᵥ (L.1⁻¹ *ᵥ Matrix.col G j)) ⬝ᵥ Matrix.col G j := by
        rw [Matrix.mulVec_transpose]
    _ = (((L.1⁻¹)ᵀ * L.1⁻¹) *ᵥ Matrix.col G j) ⬝ᵥ Matrix.col G j := by
        rw [Matrix.mulVec_mulVec]
    _ = Matrix.col G j ⬝ᵥ (((L.1⁻¹)ᵀ * L.1⁻¹) *ᵥ Matrix.col G j) :=
        dotProduct_comm _ _
    _ = Matrix.col G j ⬝ᵥ ((L.1 * L.1ᵀ)⁻¹ *ᵥ Matrix.col G j) := by
        rw [← hS_inv]

end LossDecomposition

/-! ### 4. Finite-Sample Optimum (FSOPT) Estimator and Global Optimality -/

section FSOPT

/-- Finite-sample optimal (FSOPT) first-block diagonal weight `d₁,ⱼ = (gⱼᵀ Σ⁻¹ gⱼ)⁻¹` for
`j : Fin n`, where `gⱼ` is the `j`-th column of `G` (equation (11)). -/
def fsoptDiag₁ {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (j : Fin n) : ℝ :=
  (Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
    (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j))⁻¹

/-- Definitional unfolding of `fsoptDiag₁`. -/
theorem fsoptDiag₁_def {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (j : Fin n) :
    fsoptDiag₁ hnp G₁₁ G₂₁ S j =
      (Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
        (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j))⁻¹ := by
  rw [fsoptDiag₁]

private lemma partialCholeskyFactor_col_ne_zero {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (j : Fin n) :
    Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ≠ 0 := by
  let L₁ : PosDiagLowerTriangular p :=
    ⟨1, fun _ _ hij ↦ Matrix.one_apply_ne (Fin.ne_of_lt (OrderDual.toDual_lt_toDual.1 hij)),
      fun _ ↦ by simp⟩
  have hG := inv_cholesky_mul_partialCholeskyFactor hnp G₁₁ G₂₁ L₁
  dsimp only at hG
  have hL₁_inv : L₁.1⁻¹ = 1 := inv_one
  rw [hL₁_inv, Matrix.one_mul] at hG
  set L₁₁ := lowerBlock₁₁ hnp L₁
  intro h0
  have hcol_zero : Matrix.col (L₁₁.1⁻¹ * G₁₁.1) j = 0 := by
    ext i
    have hval := congrFun h0 (Fin.castLE hnp i)
    rw [Matrix.col_apply, hG] at hval
    simpa only [Matrix.col_apply, Matrix.submatrix_apply, splitEquiv_symm_apply_castLE,
      Matrix.fromRows_apply_inl, id_eq, Pi.zero_apply] using hval
  have hdet_zero : (L₁₁.1⁻¹ * G₁₁.1).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ congrFun hcol_zero i
  have hdet_ne : (L₁₁.1⁻¹ * G₁₁.1).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (posDiagLower_det_pos L₁₁).ne')
      (posDiagLower_det_pos G₁₁).ne'
  exact hdet_ne hdet_zero

/-- For a positive-definite population covariance matrix `Σ`, every FSOPT first-block weight
`fsoptDiag₁ hnp G₁₁ G₂₁ Σ j` is strictly positive (equation (11)). -/
theorem fsoptDiag₁_pos {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (j : Fin n) :
    0 < fsoptDiag₁ hnp G₁₁ G₂₁ S j := by
  rw [fsoptDiag₁_def]
  have hg := partialCholeskyFactor_col_ne_zero hnp G₁₁ G₂₁ j
  have hquad : 0 < Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
      (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j) := by
    simpa only [star_trivial] using hS.inv.dotProduct_mulVec_pos hg
  exact inv_pos.mpr hquad

/-- Combined finite-sample optimal diagonal weight vector `d* : Fin p → ℝ` taking values
`fsoptDiag₁ hnp G₁₁ G₂₁ Σ` on the first `n` coordinates and `1` on the remaining `p - n`
coordinates (equations (11)–(12)). -/
def fsoptDiag {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ :=
  fun i ↦ if hi : i.1 < n then fsoptDiag₁ hnp G₁₁ G₂₁ S ⟨i.1, hi⟩ else 1

/-- Definitional unfolding of `fsoptDiag`. -/
theorem fsoptDiag_def {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    fsoptDiag hnp G₁₁ G₂₁ S =
      fun i ↦ if hi : i.1 < n then fsoptDiag₁ hnp G₁₁ G₂₁ S ⟨i.1, hi⟩ else 1 :=
  funext fun i ↦ by rw [fsoptDiag]

@[simp]
theorem fsoptDiag_apply_castLE {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (j : Fin n) :
    fsoptDiag hnp G₁₁ G₂₁ S (Fin.castLE hnp j) = fsoptDiag₁ hnp G₁₁ G₂₁ S j := by
  simp [fsoptDiag_def, j.2]

@[simp]
theorem fsoptDiag_apply_add {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (k : Fin (p - n)) (hk : n + k.1 < p) :
    fsoptDiag hnp G₁₁ G₂₁ S ⟨n + k.1, hk⟩ = 1 := by
  simp [fsoptDiag_def]

/-- For a positive-definite population covariance matrix `Σ`, every entry of `fsoptDiag` is
strictly positive (equations (11)–(12)). -/
theorem fsoptDiag_pos {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (i : Fin p) :
    0 < fsoptDiag hnp G₁₁ G₂₁ S i := by
  rw [fsoptDiag_def]
  by_cases hi : i.1 < n
  · simpa [hi] using fsoptDiag₁_pos hnp G₁₁ G₂₁ hS ⟨i.1, hi⟩
  · simp [hi]

private lemma scalar_stein_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 ≤ (c * x - Real.log x) - (c * c⁻¹ - Real.log c⁻¹) := by
  have hcx : 0 < c * x := mul_pos hc hx
  have hlog_bound := Real.log_le_sub_one_of_pos hcx
  rw [Real.log_mul hc.ne' hx.ne'] at hlog_bound
  rw [mul_inv_cancel₀ hc.ne', Real.log_inv]
  linarith

private lemma scalar_stein_eq_zero_iff {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (c * x - Real.log x) - (c * c⁻¹ - Real.log c⁻¹) = 0 ↔ x = c⁻¹ := by
  have hcx : 0 < c * x := mul_pos hc hx
  rw [mul_inv_cancel₀ hc.ne', Real.log_inv]
  have hid : (c * x - Real.log x) - (1 - -Real.log c) =
      (c * x - 1) - Real.log (c * x) := by
    rw [Real.log_mul hc.ne' hx.ne']
    ring
  rw [hid, sub_eq_zero]
  constructor
  · intro heq
    by_contra hne
    have hcx_ne : c * x ≠ 1 := fun h1 ↦ hne (eq_inv_of_mul_eq_one_right h1)
    have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hcx_ne)
    rw [sub_add_cancel] at hexp
    have hlt := Real.log_lt_log hcx hexp
    rw [Real.log_exp] at hlt
    linarith
  · rintro rfl
    rw [mul_inv_cancel₀ hc.ne', Real.log_one, sub_self]

private lemma steinLoss_sub_fsopt_eq {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    let S := L.1 * L.1ᵀ
    let d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
    let d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
    let d₁Opt : Fin n → ℝ := fsoptDiag₁ hnp G₁₁ G₂₁ S
    let L₂₂ := lowerBlock₂₂ hnp L
    let c : Fin n → ℝ := fun j ↦
      Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
        (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)
    steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d) S -
        steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ L₂₂ (fsoptDiag hnp G₁₁ G₂₁ S)) S =
      (∑ j : Fin n, ((c j * d₁ j - Real.log (d₁ j)) - (c j * d₁Opt j - Real.log (d₁Opt j)))) +
        (steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) -
          ((p - n : ℕ) : ℝ)) := by
  dsimp only
  set S := L.1 * L.1ᵀ
  have hS : S.PosDef := posDiagLower_mul_transpose_posDef L
  set d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
  set d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
  set d₁Opt : Fin n → ℝ := fsoptDiag₁ hnp G₁₁ G₂₁ S
  set L₂₂ := lowerBlock₂₂ hnp L
  have hL₂₂_pd : (L₂₂.1 * L₂₂.1ᵀ).PosDef := posDiagLower_mul_transpose_posDef L₂₂
  have hloss₁ := steinLoss_augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ hd L
  have hloss₂ := steinLoss_augmentedCholeskyEstimator hnp G₁₁ G₂₁ L₂₂
    (fsoptDiag_pos hnp G₁₁ G₂₁ hS) L
  have htr₁ := trace_mul_diagonal_mul_transpose_eq_sum hnp G₁₁ G₂₁ L d₁
  have htr₂ := trace_mul_diagonal_mul_transpose_eq_sum hnp G₁₁ G₂₁ L d₁Opt
  have hlog₁ : Real.log (Matrix.diagonal d₁).det = ∑ j : Fin n, Real.log (d₁ j) := by
    rw [Matrix.det_diagonal, Real.log_prod fun j _ ↦ (hd (Fin.castLE hnp j)).ne']
  have hlog₂ : Real.log (Matrix.diagonal d₁Opt).det = ∑ j : Fin n, Real.log (d₁Opt j) := by
    rw [Matrix.det_diagonal, Real.log_prod fun j _ ↦ (fsoptDiag₁_pos hnp G₁₁ G₂₁ hS j).ne']
  have hopt_tail :
      steinLoss (L₂₂.1 * Matrix.diagonal (fun k : Fin (p - n) ↦
          fsoptDiag hnp G₁₁ G₂₁ S ⟨n + k.1, by omega⟩) * L₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) =
        ((p - n : ℕ) : ℝ) := by
    have hdiag1 : Matrix.diagonal (fun k : Fin (p - n) ↦
        fsoptDiag hnp G₁₁ G₂₁ S ⟨n + k.1, by omega⟩) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hdiag1, Matrix.mul_one, (steinLoss_eq_card_iff hL₂₂_pd hL₂₂_pd).mpr rfl]
  have hd_opt₁ : (fun j : Fin n ↦ fsoptDiag hnp G₁₁ G₂₁ S (Fin.castLE hnp j)) = d₁Opt := by
    ext j
    exact fsoptDiag_apply_castLE hnp G₁₁ G₂₁ S j
  dsimp only at hloss₁ hloss₂ htr₁ htr₂
  rw [hloss₁, hloss₂, hd_opt₁, htr₁, htr₂, hlog₁, hlog₂, hopt_tail]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ j : Fin n, (d₁ j * (Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
          (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) - Real.log (d₁ j))) -
        (∑ j : Fin n, (d₁Opt j * (Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
          (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) - Real.log (d₁Opt j))) =
      ∑ j : Fin n,
        (((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
            (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) * d₁ j -
            Real.log (d₁ j)) -
          ((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
            (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) * d₁Opt j -
            Real.log (d₁Opt j))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hsum]

/-- **Finite-sample optimum (FSOPT) global optimality bound**: for any population covariance
matrix `Σ = L Lᵀ` (`L : TauCeti.PosDiagLowerTriangular p`), any positive diagonal vector
`d : Fin p → ℝ`, and any `G̃₂₂ : TauCeti.PosDiagLowerTriangular (p - n)`, Stein's loss
`L(G̃ D G̃ᵀ, Σ)` is minimized by setting `d₁ = fsoptDiag₁` and `(G̃₂₂, d₂) = (L₂₂, 1)`
(equations (11)–(12)). -/
theorem steinLoss_fsopt_le {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ (lowerBlock₂₂ hnp L)
        (fsoptDiag hnp G₁₁ G₂₁ (L.1 * L.1ᵀ))) (L.1 * L.1ᵀ) ≤
      steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d) (L.1 * L.1ᵀ) := by
  set S := L.1 * L.1ᵀ
  have hS : S.PosDef := posDiagLower_mul_transpose_posDef L
  set d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
  set d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
  set L₂₂ := lowerBlock₂₂ hnp L
  have hL₂₂_pd : (L₂₂.1 * L₂₂.1ᵀ).PosDef := posDiagLower_mul_transpose_posDef L₂₂
  have hS₂_pd : (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ).PosDef := by
    have hU : IsUnit Gtilde₂₂.1 :=
      (Matrix.isUnit_iff_isUnit_det Gtilde₂₂.1).mpr (posDiagLower_isUnit_det Gtilde₂₂)
    have hD : (Matrix.diagonal d₂).PosDef :=
      Matrix.PosDef.diagonal fun k ↦ hd ⟨n + k.1, by omega⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU)
  have hdiff := steinLoss_sub_fsopt_eq hnp G₁₁ G₂₁ Gtilde₂₂ hd L
  dsimp only at hdiff
  have hsum_nn :
      0 ≤ ∑ j : Fin n,
        (((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
            (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) * d₁ j -
            Real.log (d₁ j)) -
          ((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
            (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) *
            fsoptDiag₁ hnp G₁₁ G₂₁ S j - Real.log (fsoptDiag₁ hnp G₁₁ G₂₁ S j))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hc : 0 < Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
        (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j) :=
      inv_pos.mp (fsoptDiag₁_pos hnp G₁₁ G₂₁ hS j)
    exact scalar_stein_nonneg hc (hd (Fin.castLE hnp j))
  have htail_nn :
      0 ≤ steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) -
        ((p - n : ℕ) : ℝ) :=
    sub_nonneg.mpr (card_le_steinLoss hS₂_pd hL₂₂_pd)
  linarith

/-- **Uniqueness characterization of the FSOPT estimator**: equality in `steinLoss_fsopt_le` holds
if and only if `d j = (gⱼᵀ Σ⁻¹ gⱼ)⁻¹` for every `j : Fin n` and
`G̃₂₂ D₂ G̃₂₂ᵀ = L₂₂ L₂₂ᵀ = Σ₂₂ - Σ₂₁ Σ₁₁⁻¹ Σ₁₂` (equations (11)–(12)). -/
theorem steinLoss_eq_fsopt_iff {n p : ℕ} (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (Gtilde₂₂ : PosDiagLowerTriangular (p - n))
    {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (L : PosDiagLowerTriangular p) :
    steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ Gtilde₂₂ d) (L.1 * L.1ᵀ) =
        steinLoss (augmentedCholeskyEstimator hnp G₁₁ G₂₁ (lowerBlock₂₂ hnp L)
          (fsoptDiag hnp G₁₁ G₂₁ (L.1 * L.1ᵀ))) (L.1 * L.1ᵀ) ↔
      (∀ j : Fin n, d (Fin.castLE hnp j) = fsoptDiag₁ hnp G₁₁ G₂₁ (L.1 * L.1ᵀ) j) ∧
        Gtilde₂₂.1 * Matrix.diagonal (fun k : Fin (p - n) ↦ d ⟨n + k.1, by omega⟩) *
          Gtilde₂₂.1ᵀ = (lowerBlock₂₂ hnp L).1 * (lowerBlock₂₂ hnp L).1ᵀ := by
  set S := L.1 * L.1ᵀ
  have hS : S.PosDef := posDiagLower_mul_transpose_posDef L
  set d₁ : Fin n → ℝ := fun j ↦ d (Fin.castLE hnp j)
  set d₂ : Fin (p - n) → ℝ := fun k ↦ d ⟨n + k.1, by omega⟩
  set L₂₂ := lowerBlock₂₂ hnp L
  have hL₂₂_pd : (L₂₂.1 * L₂₂.1ᵀ).PosDef := posDiagLower_mul_transpose_posDef L₂₂
  have hS₂_pd : (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ).PosDef := by
    have hU : IsUnit Gtilde₂₂.1 :=
      (Matrix.isUnit_iff_isUnit_det Gtilde₂₂.1).mpr (posDiagLower_isUnit_det Gtilde₂₂)
    have hD : (Matrix.diagonal d₂).PosDef :=
      Matrix.PosDef.diagonal fun k ↦ hd ⟨n + k.1, by omega⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU)
  have hdiff := steinLoss_sub_fsopt_eq hnp G₁₁ G₂₁ Gtilde₂₂ hd L
  dsimp only at hdiff
  have hterm_nn : ∀ j : Fin n,
      0 ≤ ((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
          (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) * d₁ j -
          Real.log (d₁ j)) -
        ((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
          (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) *
          fsoptDiag₁ hnp G₁₁ G₂₁ S j - Real.log (fsoptDiag₁ hnp G₁₁ G₂₁ S j)) := by
    intro j
    have hc : 0 < Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
        (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j) :=
      inv_pos.mp (fsoptDiag₁_pos hnp G₁₁ G₂₁ hS j)
    exact scalar_stein_nonneg hc (hd (Fin.castLE hnp j))
  have hsum_nn :
      0 ≤ ∑ j : Fin n,
        (((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
            (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) * d₁ j -
            Real.log (d₁ j)) -
          ((Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
            (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j)) *
            fsoptDiag₁ hnp G₁₁ G₂₁ S j - Real.log (fsoptDiag₁ hnp G₁₁ G₂₁ S j))) :=
    Finset.sum_nonneg fun j _ ↦ hterm_nn j
  have htail_nn :
      0 ≤ steinLoss (Gtilde₂₂.1 * Matrix.diagonal d₂ * Gtilde₂₂.1ᵀ) (L₂₂.1 * L₂₂.1ᵀ) -
        ((p - n : ℕ) : ℝ) :=
    sub_nonneg.mpr (card_le_steinLoss hS₂_pd hL₂₂_pd)
  rw [← sub_eq_zero, hdiff, add_eq_zero_iff_of_nonneg hsum_nn htail_nn,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j, sub_eq_zero,
    steinLoss_eq_card_iff hS₂_pd hL₂₂_pd]
  simp only [Finset.mem_univ, forall_true_left]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun j ↦ ?_
  dsimp only [d₁]
  have hc : 0 < Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j ⬝ᵥ
      (S⁻¹ *ᵥ Matrix.col (partialCholeskyFactor hnp G₁₁ G₂₁) j) :=
    inv_pos.mp (fsoptDiag₁_pos hnp G₁₁ G₂₁ hS j)
  simpa only [← fsoptDiag₁_def] using scalar_stein_eq_zero_iff hc (hd (Fin.castLE hnp j))

end FSOPT

end Papers.arxiv_2505_16302
