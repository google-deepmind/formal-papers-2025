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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_16302.BlockCholesky

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Block Cholesky Likelihood Factorization and Non-Identifiability

This module formalizes Section 2.1, equations (6)–(7), of Olivier Besson, *"Covariance matrix
estimation in the singular case using regularized Cholesky factor"* (`arXiv:2505.16302v2`),
under standard Lean axioms.

When `n < p` independent zero-mean Gaussian samples of dimension `p` yield a rank-`n` sample
scatter matrix `S = G * Gᵀ` with partial Cholesky factor `G = [G₁₁; G₂₁]`, partitioning the
population Cholesky factor `L` of `Σ = L * Lᵀ` into blocks `(L₁₁, L₂₁, L₂₂)` separates the
Gaussian covariance likelihood factor `\det(\Sigma)^{-n/2} \mathrm{etr}(-\tfrac{1}{2}\Sigma^{-1} S)`
into a term depending on `L₁₁`, a quadratic regression term in `(L₁₁, L₂₁)`, and
`\det(L_{22})^{-n}`. Maximizing over `(L₁₁, L₂₁)` yields the unique profile maximizer
`(n^{-1/2} G₁₁, n^{-1/2} G₂₁)` with profile value proportional to `\det(L_{22})^{-n}`, which is
unbounded above as `L₂₂ → 0` when `n < p`.

## Main declarations

* `Papers.«arxiv-2505.16302».gaussianCovLikelihoodFactor`: scaled Gaussian covariance likelihood
  factor `\det(\Sigma)^{-n/2} \mathrm{etr}(-\tfrac{1}{2} \Sigma^{-1} S)`.
* `Papers.«arxiv-2505.16302».gaussianCovLikelihoodFactor_eq_schur` and
  `Papers.«arxiv-2505.16302».gaussianCovLikelihoodFactor_eq_block_cholesky`: Schur-complement
  and block Cholesky factorizations of the likelihood (equation (6)).
* `Papers.«arxiv-2505.16302».rpow_mul_exp_neg_half_sq_le` and
  `Papers.«arxiv-2505.16302».rpow_mul_exp_neg_half_sq_eq_iff`: scalar maximization bound and
  uniqueness at `x = \sqrt{n}`.
* `Papers.«arxiv-2505.16302».profileMaxL₁₁`, `Papers.«arxiv-2505.16302».profileMaxL₂₁`,
  `Papers.«arxiv-2505.16302».gaussianCovLikelihoodFactor_profileMax_eq`,
  `Papers.«arxiv-2505.16302».gaussianCovLikelihoodFactor_le_profileMax`, and
  `Papers.«arxiv-2505.16302».gaussianCovLikelihoodFactor_eq_profileMax_iff`: unique profile
  likelihood maximizer and closed form (equation (7)).
* `Papers.«arxiv-2505.16302».exists_profileMax_gt_of_lt`: unboundedness of the profile likelihood
  in `L₂₂` when `n < p`.

## Source correspondence

Corresponds to `reg_chol_singular_arxiv.tex` (`arXiv:2505.16302v2`),
Section 2.1, equations (6)–(7).
-/

public section

noncomputable section

open TauCeti
open scoped Matrix

namespace Papers.arxiv_2505_16302

/-! ### 1. Gaussian Covariance Likelihood Factor and Equation (6) -/

/-- Scaled Gaussian covariance likelihood factor for `n` samples of dimension `p` with
population covariance `Cov` and sample scatter matrix `S`:
`\det(\Sigma)^{-n/2} \mathrm{etr}(-\tfrac{1}{2} \Sigma^{-1} S)` (equation (6)). -/
def gaussianCovLikelihoodFactor {p : ℕ} (n : ℕ) (Cov S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Cov.det ^ (-(n : ℝ) / 2) * etr (-(1 / 2 : ℝ) • (Cov⁻¹ * S))

/-- Unfolding identity for `gaussianCovLikelihoodFactor`. -/
theorem gaussianCovLikelihoodFactor_def {p : ℕ} (n : ℕ) (Cov S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianCovLikelihoodFactor n Cov S =
      Cov.det ^ (-(n : ℝ) / 2) * etr (-(1 / 2 : ℝ) • (Cov⁻¹ * S)) := by
  rw [gaussianCovLikelihoodFactor]

private lemma assembleBlocks_lowerBlocks_eq {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n) (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) :
    let L := assembleLowerBlock hnp L₁₁ L₂₁ L₂₂
    assembleBlocks hnp (lowerBlock₁₁ hnp L).1 0 (lowerBlock₂₁ hnp L) (lowerBlock₂₂ hnp L).1 =
      assembleBlocks hnp L₁₁.1 0 L₂₁ L₂₂.1 := by
  intro L
  rw [← eq_assembleBlocks_lowerBlocks hnp L, assembleLowerBlock_coe]

private lemma lowerBlock₁₁_assembleLowerBlock {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n) (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) :
    lowerBlock₁₁ hnp (assembleLowerBlock hnp L₁₁ L₂₁ L₂₂) = L₁₁ := by
  apply Subtype.ext
  have h := congrArg (block₁₁ hnp) (assembleBlocks_lowerBlocks_eq hnp L₁₁ L₂₁ L₂₂)
  simpa only [block₁₁_assembleBlocks] using h

private lemma lowerBlock₂₁_assembleLowerBlock {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n) (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) :
    lowerBlock₂₁ hnp (assembleLowerBlock hnp L₁₁ L₂₁ L₂₂) = L₂₁ := by
  have h := congrArg (block₂₁ hnp) (assembleBlocks_lowerBlocks_eq hnp L₁₁ L₂₁ L₂₂)
  simpa only [block₂₁_assembleBlocks] using h

private lemma lowerBlock₂₂_assembleLowerBlock {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n) (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) :
    lowerBlock₂₂ hnp (assembleLowerBlock hnp L₁₁ L₂₁ L₂₂) = L₂₂ := by
  apply Subtype.ext
  have h := congrArg (block₂₂ hnp) (assembleBlocks_lowerBlocks_eq hnp L₁₁ L₂₁ L₂₂)
  simpa only [block₂₂_assembleBlocks] using h

private lemma frobeniusNormSq_submatrix_fromRows {n p : ℕ} (hnp : n ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin (p - n)) (Fin n) ℝ) :
    frobeniusNormSq ((Matrix.fromRows A B).submatrix (splitEquiv hnp).symm id) =
      frobeniusNormSq A + frobeniusNormSq B := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def]
  have hsub :
      (((Matrix.fromRows A B).submatrix (splitEquiv hnp).symm id)ᵀ *
        (Matrix.fromRows A B).submatrix (splitEquiv hnp).symm id).trace =
        ((Matrix.fromRows A B)ᵀ * Matrix.fromRows A B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact Equiv.sum_comp (splitEquiv hnp).symm
      fun x ↦ Matrix.fromRows A B x c * Matrix.fromRows A B x c
  rw [hsub, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.trace_add]

/-- First equality of equation (6): the Gaussian covariance likelihood factor for `Σ = L * Lᵀ`
and `S = G * Gᵀ` splits into the determinant powers of `Σ₁₁` and the Schur complement
`Σ₂₂ - Σ₂₁ * Σ₁₁⁻¹ * Σ₁₂` times `\mathrm{etr}(-\tfrac{1}{2} (L^{-1} G)^T (L^{-1} G))`. -/
theorem gaussianCovLikelihoodFactor_eq_schur {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n)
    (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n))
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    let L := assembleLowerBlock hnp L₁₁ L₂₁ L₂₂
    let Cov := L.1 * L.1ᵀ
    let Cov₁₁ := block₁₁ hnp Cov
    let Cov₁₂ := block₁₂ hnp Cov
    let Cov₂₁ := block₂₁ hnp Cov
    let Cov₂₂ := block₂₂ hnp Cov
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    gaussianCovLikelihoodFactor n Cov (G * Gᵀ) =
      Cov₁₁.det ^ (-(n : ℝ) / 2) *
        (Cov₂₂ - Cov₂₁ * Cov₁₁⁻¹ * Cov₁₂).det ^ (-(n : ℝ) / 2) *
        etr (-(1 / 2 : ℝ) • ((L.1⁻¹ * G)ᵀ * (L.1⁻¹ * G))) := by
  intro L Cov Cov₁₁ Cov₁₂ Cov₂₁ Cov₂₂ G
  have h11 : Cov₁₁ = L₁₁.1 * L₁₁.1ᵀ := by
    dsimp only [Cov₁₁, Cov, L]
    rw [cholesky_mul_transpose_blocks hnp, block₁₁_assembleBlocks,
      lowerBlock₁₁_assembleLowerBlock]
  have hschur : Cov₂₂ - Cov₂₁ * Cov₁₁⁻¹ * Cov₁₂ = L₂₂.1 * L₂₂.1ᵀ := by
    dsimp only [Cov₁₁, Cov₁₂, Cov₂₁, Cov₂₂, Cov, L]
    rw [schurComplement_cholesky_mul_transpose hnp, lowerBlock₂₂_assembleLowerBlock]
  have hCovdet : Cov.det = Cov₁₁.det * (Cov₂₂ - Cov₂₁ * Cov₁₁⁻¹ * Cov₁₂).det := by
    rw [hschur, h11]
    dsimp only [Cov, L]
    rw [Matrix.det_mul, Matrix.det_transpose, assembleLowerBlock_coe,
      det_assembleBlocks_zero₁₂, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_mul, Matrix.det_transpose]
    ring
  have h11pos : 0 < Cov₁₁.det := by
    rw [h11, Matrix.det_mul, Matrix.det_transpose]
    exact mul_pos (posDiagLower_det_pos L₁₁) (posDiagLower_det_pos L₁₁)
  have hschurpos : 0 < (Cov₂₂ - Cov₂₁ * Cov₁₁⁻¹ * Cov₁₂).det := by
    rw [hschur, Matrix.det_mul, Matrix.det_transpose]
    exact mul_pos (posDiagLower_det_pos L₂₂) (posDiagLower_det_pos L₂₂)
  have htr : (Cov⁻¹ * (G * Gᵀ)).trace = ((L.1⁻¹ * G)ᵀ * (L.1⁻¹ * G)).trace := by
    have hCovinv : Cov⁻¹ = (L.1⁻¹)ᵀ * L.1⁻¹ := by
      dsimp only [Cov]
      rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
    rw [hCovinv, Matrix.transpose_mul]
    calc ((L.1⁻¹)ᵀ * L.1⁻¹ * (G * Gᵀ)).trace
        = (Gᵀ * ((L.1⁻¹)ᵀ * L.1⁻¹ * G)).trace := by
          rw [← Matrix.mul_assoc ((L.1⁻¹)ᵀ * L.1⁻¹), Matrix.trace_mul_comm]
      _ = (Gᵀ * (L.1⁻¹)ᵀ * (L.1⁻¹ * G)).trace := by simp only [Matrix.mul_assoc]
  rw [gaussianCovLikelihoodFactor_def, hCovdet, Real.mul_rpow h11pos.le hschurpos.le,
    etr_def, etr_def, Matrix.trace_smul, Matrix.trace_smul, htr, mul_assoc]

/-- Second equality of equation (6): block Cholesky factorization of the Gaussian covariance
likelihood factor into `L₁₁`, `(L₁₁, L₂₁)`, and `L₂₂` components. -/
theorem gaussianCovLikelihoodFactor_eq_block_cholesky {n p : ℕ} (hnp : n ≤ p)
    (L₁₁ : PosDiagLowerTriangular n)
    (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n))
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    let L := assembleLowerBlock hnp L₁₁ L₂₁ L₂₂
    let Cov := L.1 * L.1ᵀ
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    gaussianCovLikelihoodFactor n Cov (G * Gᵀ) =
      L₁₁.1.det ^ (-(n : ℝ)) * L₂₂.1.det ^ (-(n : ℝ)) *
        etr (-(1 / 2 : ℝ) • ((L₁₁.1⁻¹ * G₁₁.1)ᵀ * (L₁₁.1⁻¹ * G₁₁.1))) *
        etr (-(1 / 2 : ℝ) •
          ((L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))ᵀ *
            (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)))) := by
  intro L Cov G
  have h11 : block₁₁ hnp Cov = L₁₁.1 * L₁₁.1ᵀ := by
    dsimp only [Cov, L]
    rw [cholesky_mul_transpose_blocks hnp, block₁₁_assembleBlocks,
      lowerBlock₁₁_assembleLowerBlock]
  have hschur :
      block₂₂ hnp Cov - block₂₁ hnp Cov * (block₁₁ hnp Cov)⁻¹ * block₁₂ hnp Cov =
        L₂₂.1 * L₂₂.1ᵀ := by
    dsimp only [Cov, L]
    rw [schurComplement_cholesky_mul_transpose hnp, lowerBlock₂₂_assembleLowerBlock]
  have hfro :
      frobeniusNormSq (L.1⁻¹ * G) =
        frobeniusNormSq (L₁₁.1⁻¹ * G₁₁.1) +
          frobeniusNormSq (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)) := by
    dsimp only [L, G]
    rw [inv_cholesky_mul_partialCholeskyFactor, lowerBlock₁₁_assembleLowerBlock,
      lowerBlock₂₁_assembleLowerBlock, lowerBlock₂₂_assembleLowerBlock,
      frobeniusNormSq_submatrix_fromRows]
  have hexp : (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) := by ring
  rw [gaussianCovLikelihoodFactor_eq_schur hnp L₁₁ L₂₁ L₂₂ G₁₁ G₂₁,
    hschur, h11, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose,
    ← sq, ← sq,
    ← Real.rpow_natCast L₁₁.1.det 2, ← Real.rpow_mul (posDiagLower_det_pos L₁₁).le,
    ← Real.rpow_natCast L₂₂.1.det 2, ← Real.rpow_mul (posDiagLower_det_pos L₂₂).le,
    Nat.cast_ofNat, hexp, etr_neg_half_smul_transpose_mul, hfro,
    etr_neg_half_smul_transpose_mul, etr_neg_half_smul_transpose_mul,
    mul_add, Real.exp_add, mul_assoc, mul_assoc, mul_assoc]

/-! ### 2. Profile Likelihood Maximizer and Equation (7) -/

private lemma log_eq_sub_one_iff {y : ℝ} (hy : 0 < y) : Real.log y = y - 1 ↔ y = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  exact (Real.log_lt_sub_one_of_pos hy hne).ne h

/-- Scalar maximization bound: for `0 < n` and `0 < x`,
`x^n \exp(-x^2 / 2) \le n^{n/2} \exp(-n/2)`. -/
theorem rpow_mul_exp_neg_half_sq_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    x ^ (n : ℝ) * Real.exp (-x ^ 2 / 2) ≤
      (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlog : Real.log (x ^ 2 / (n : ℝ)) ≤ x ^ 2 / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hx) hnpos)
  have hmul :
      ((n : ℝ) / 2) * Real.log (x ^ 2 / (n : ℝ)) ≤
        ((n : ℝ) / 2) * (x ^ 2 / (n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hlog_expand : Real.log (x ^ 2 / (n : ℝ)) = 2 * Real.log x - Real.log (n : ℝ) := by
    rw [Real.log_div (sq_pos_of_pos hx).ne' hnpos.ne', Real.log_pow]
    norm_num
  have hlin :
      Real.log x * (n : ℝ) + -x ^ 2 / 2 ≤
        Real.log (n : ℝ) * ((n : ℝ) / 2) + -(n : ℝ) / 2 := by
    rw [hlog_expand] at hmul
    have h1 : ((n : ℝ) / 2) * (2 * Real.log x - Real.log (n : ℝ)) =
        Real.log x * (n : ℝ) - Real.log (n : ℝ) * ((n : ℝ) / 2) := by ring
    have h2 : ((n : ℝ) / 2) * (x ^ 2 / (n : ℝ) - 1) = x ^ 2 / 2 - (n : ℝ) / 2 := by
      field_simp [hnpos.ne']
    linarith
  have hexp := Real.exp_le_exp.2 hlin
  rwa [Real.exp_add, ← Real.rpow_def_of_pos hx, Real.exp_add, ← Real.rpow_def_of_pos hnpos] at hexp

/-- Equality holds in `rpow_mul_exp_neg_half_sq_le` if and only if `x = \sqrt{n}`. -/
theorem rpow_mul_exp_neg_half_sq_eq_iff {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    x ^ (n : ℝ) * Real.exp (-x ^ 2 / 2) =
        (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2) ↔
      x = Real.sqrt n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlog_expand : Real.log (x ^ 2 / (n : ℝ)) = 2 * Real.log x - Real.log (n : ℝ) := by
    rw [Real.log_div (sq_pos_of_pos hx).ne' hnpos.ne', Real.log_pow]
    norm_num
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hnpos, ← Real.exp_add, ← Real.exp_add,
    Real.exp_injective.eq_iff]
  have hiff1 :
      Real.log x * (n : ℝ) + -x ^ 2 / 2 =
          Real.log (n : ℝ) * ((n : ℝ) / 2) + -(n : ℝ) / 2 ↔
        Real.log (x ^ 2 / (n : ℝ)) = x ^ 2 / (n : ℝ) - 1 := by
    rw [hlog_expand]
    constructor <;> intro h
    · have : (n : ℝ) * (2 * Real.log x - Real.log (n : ℝ)) = x ^ 2 - (n : ℝ) := by linarith
      field_simp [hnpos.ne']
      linarith
    · have : (n : ℝ) * (2 * Real.log x - Real.log (n : ℝ)) =
          (n : ℝ) * (x ^ 2 / (n : ℝ) - 1) := congrArg ((n : ℝ) * ·) h
      have h2 : (n : ℝ) * (x ^ 2 / (n : ℝ) - 1) = x ^ 2 - (n : ℝ) := by field_simp [hnpos.ne']
      linarith
  rw [hiff1, log_eq_sub_one_iff (div_pos (sq_pos_of_pos hx) hnpos), div_eq_one_iff_eq hnpos.ne']
  exact ⟨fun hsq ↦ by rw [← hsq, Real.sqrt_sq hx.le], fun h ↦ by rw [h, Real.sq_sqrt hnpos.le]⟩

/-- The profile likelihood maximizer `L₁₁* = n^{-1/2} G₁₁` for `0 < n`. -/
def profileMaxL₁₁ {n : ℕ} (hn : 0 < n) (G₁₁ : PosDiagLowerTriangular n) :
    PosDiagLowerTriangular n :=
  ⟨((n : ℝ) ^ (-(1 / 2 : ℝ))) • G₁₁.1,
    fun _ _ h ↦ by simp [G₁₁.2.1 h],
    fun i ↦ mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _) (G₁₁.2.2 i)⟩

/-- Underlying matrix of `profileMaxL₁₁`. -/
@[simp]
theorem profileMaxL₁₁_coe {n : ℕ} (hn : 0 < n) (G₁₁ : PosDiagLowerTriangular n) :
    (profileMaxL₁₁ hn G₁₁).1 = ((n : ℝ) ^ (-(1 / 2 : ℝ))) • G₁₁.1 := by
  rw [profileMaxL₁₁]

/-- The profile likelihood maximizer `L₂₁* = n^{-1/2} G₂₁`. -/
def profileMaxL₂₁ {n p : ℕ} (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    Matrix (Fin (p - n)) (Fin n) ℝ :=
  ((n : ℝ) ^ (-(1 / 2 : ℝ))) • G₂₁

private lemma profileMaxL₂₁_eq {n p : ℕ} (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    profileMaxL₂₁ G₂₁ = ((n : ℝ) ^ (-(1 / 2 : ℝ))) • G₂₁ := by
  rw [profileMaxL₂₁]

private lemma prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  simpa only [Finset.prod_const_one] using prod_le_prod_of_nonneg s f (fun _ ↦ 1) hf hf1

private lemma prod_eq_prod_iff_of_pos {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i = ∏ i ∈ s, g i) ↔ ∀ i ∈ s, f i = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_pos : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      prod_le_prod_of_nonneg s f g
        (fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).le)
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    constructor
    · intro h
      have ha_eq : f a = g a := by
        by_contra hne
        have hlt : f a < g a := lt_of_le_of_ne hag hne
        exact (mul_lt_mul hlt hsg hs_pos (lt_trans ha_pos hlt).le).ne h
      have hs_eq : ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
        by_contra hne
        have hlt : ∏ i ∈ s, f i < ∏ i ∈ s, g i := lt_of_le_of_ne hsg hne
        rw [ha_eq] at h
        exact (mul_lt_mul_of_pos_left hlt (lt_of_lt_of_le ha_pos hag)).ne h
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact ha_eq
      · exact (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))).1 hs_eq i hi'
    · intro h
      rw [h a (Finset.mem_insert_self a s),
        (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))).2
          (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

private lemma prod_eq_one_iff_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i = 1) ↔ ∀ i ∈ s, f i = 1 := by
  simpa only [Finset.prod_const_one] using prod_eq_prod_iff_of_pos s f (fun _ ↦ 1) hf hf1

private lemma smul_inv_matrix {m : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ hA]

private lemma profile_block_value_factor {n : ℕ} (L₁₁ G₁₁ : PosDiagLowerTriangular n) :
    let M := L₁₁.1⁻¹ * G₁₁.1
    (∀ i : Fin n, 0 < M i i) ∧
      L₁₁.1.det ^ (-(n : ℝ)) * etr (-(1 / 2 : ℝ) • (Mᵀ * M)) =
        G₁₁.1.det ^ (-(n : ℝ)) *
          ((∏ i : Fin n, (M i i) ^ (n : ℝ) * Real.exp (-M i i ^ 2 / 2)) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Real.exp (-M i j ^ 2 / 2)) := by
  intro M
  have hLdetUnit : IsUnit L₁₁.1.det := posDiagLower_isUnit_det L₁₁
  let _ : Invertible L₁₁.1 := Matrix.invertibleOfIsUnitDet L₁₁.1 hLdetUnit
  have hLinv : L₁₁.1⁻¹.IsLowerTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular L₁₁.2.1
  have hMtri : M.IsLowerTriangular := hLinv.mul G₁₁.2.1
  have hMdiag : ∀ i : Fin n, 0 < M i i := by
    intro i
    have hinvdiag : L₁₁.1⁻¹ i i * L₁₁.1 i i = 1 := by
      rw [← Matrix.mul_apply_diag_of_isLowerTriangular hLinv L₁₁.2.1,
        Matrix.nonsing_inv_mul _ hLdetUnit, Matrix.one_apply_eq]
    have hinvpos : 0 < L₁₁.1⁻¹ i i := by nlinarith [L₁₁.2.2 i]
    dsimp only [M]
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hLinv G₁₁.2.1]
    exact mul_pos hinvpos (G₁₁.2.2 i)
  refine ⟨hMdiag, ?_⟩
  have hMdet : M.det = ∏ i : Fin n, M i i := Matrix.det_of_isLowerTriangular M hMtri
  have hMdet_pos : 0 < M.det := by
    rw [hMdet]
    exact Finset.prod_pos fun i _ ↦ hMdiag i
  have hdet_rel : L₁₁.1.det ^ (-(n : ℝ)) = G₁₁.1.det ^ (-(n : ℝ)) * M.det ^ (n : ℝ) := by
    have hmul : L₁₁.1.det * M.det = G₁₁.1.det := by
      dsimp only [M]
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv_cancel_left _ _ hLdetUnit]
    have hLdet : L₁₁.1.det = G₁₁.1.det * M.det⁻¹ := by
      rw [← hmul, mul_assoc, mul_inv_cancel₀ hMdet_pos.ne', mul_one]
    rw [hLdet, Real.mul_rpow (posDiagLower_det_pos G₁₁).le (inv_nonneg.2 hMdet_pos.le),
      Real.inv_rpow hMdet_pos.le, Real.rpow_neg hMdet_pos.le, inv_inv]
  have hMdet_rpow : M.det ^ (n : ℝ) = ∏ i : Fin n, (M i i) ^ (n : ℝ) := by
    rw [hMdet, prod_rpow _ _ _ fun i _ ↦ (hMdiag i).le]
  have hfro_split :
      frobeniusNormSq M =
        (∑ i : Fin n, M i i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, M i j ^ 2 := by
    rw [frobeniusNormSq_eq_sum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hetr_split :
      etr (-(1 / 2 : ℝ) • (Mᵀ * M)) =
        (∏ i : Fin n, Real.exp (-M i i ^ 2 / 2)) *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Real.exp (-M i j ^ 2 / 2) := by
    rw [etr_neg_half_smul_transpose_mul, hfro_split, mul_add, Real.exp_add,
      Finset.mul_sum, Real.exp_sum, Finset.mul_sum, Real.exp_sum]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring_nf
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring_nf
  rw [hdet_rel, hMdet_rpow, hetr_split, ← mul_assoc, mul_assoc (G₁₁.1.det ^ (-(n : ℝ))),
    Finset.prod_mul_distrib.symm, mul_assoc]

private lemma profile_block_value_le {n : ℕ} (hn : 0 < n)
    (L₁₁ G₁₁ : PosDiagLowerTriangular n) :
    L₁₁.1.det ^ (-(n : ℝ)) *
        etr (-(1 / 2 : ℝ) • ((L₁₁.1⁻¹ * G₁₁.1)ᵀ * (L₁₁.1⁻¹ * G₁₁.1))) ≤
      (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
        G₁₁.1.det ^ (-(n : ℝ)) := by
  obtain ⟨hMdiag, hfac⟩ := profile_block_value_factor L₁₁ G₁₁
  set M := L₁₁.1⁻¹ * G₁₁.1
  have hdiag_le :
      (∏ i : Fin n, (M i i) ^ (n : ℝ) * Real.exp (-M i i ^ 2 / 2)) ≤
        (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) := by
    calc (∏ i : Fin n, (M i i) ^ (n : ℝ) * Real.exp (-M i i ^ 2 / 2))
        ≤ ∏ _i : Fin n, ((n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) :=
          prod_le_prod_of_nonneg Finset.univ _ _
            (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hMdiag i).le _) (Real.exp_nonneg _))
            (fun i _ ↦ rpow_mul_exp_neg_half_sq_le hn (hMdiag i))
      _ = ((n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) ^ n := by simp
      _ = (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) := by
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((n : ℝ) / 2)) n,
            ← Real.rpow_mul hnpos.le, ← Real.exp_nat_mul]
          congr 2 <;> ring
  have hoff_le :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Real.exp (-M i j ^ 2 / 2)) ≤ 1 :=
    prod_le_one_of_nonneg Finset.univ _
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ prod_le_one_of_nonneg (Finset.univ.erase i) _
        (fun _ _ ↦ (Real.exp_pos _).le)
        (fun j _ ↦ by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (M i j)]))
  have hGpos : 0 < G₁₁.1.det ^ (-(n : ℝ)) := Real.rpow_pos_of_pos (posDiagLower_det_pos G₁₁) _
  calc L₁₁.1.det ^ (-(n : ℝ)) * etr (-(1 / 2 : ℝ) • (Mᵀ * M))
      = G₁₁.1.det ^ (-(n : ℝ)) *
          ((∏ i : Fin n, (M i i) ^ (n : ℝ) * Real.exp (-M i i ^ 2 / 2)) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Real.exp (-M i j ^ 2 / 2)) := hfac
    _ ≤ G₁₁.1.det ^ (-(n : ℝ)) *
          (((n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2))) * 1) := by gcongr
    _ = (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
          G₁₁.1.det ^ (-(n : ℝ)) := by ring

private lemma profile_block_value_eq_iff {n : ℕ} (hn : 0 < n)
    (L₁₁ G₁₁ : PosDiagLowerTriangular n) :
    L₁₁.1.det ^ (-(n : ℝ)) *
        etr (-(1 / 2 : ℝ) • ((L₁₁.1⁻¹ * G₁₁.1)ᵀ * (L₁₁.1⁻¹ * G₁₁.1))) =
      (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
        G₁₁.1.det ^ (-(n : ℝ)) ↔ L₁₁ = profileMaxL₁₁ hn G₁₁ := by
  obtain ⟨hMdiag, hfac⟩ := profile_block_value_factor L₁₁ G₁₁
  set M := L₁₁.1⁻¹ * G₁₁.1
  have hLdetUnit : IsUnit L₁₁.1.det := posDiagLower_isUnit_det L₁₁
  have hGdetUnit : IsUnit G₁₁.1.det := posDiagLower_isUnit_det G₁₁
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  let D : ℝ := ∏ i : Fin n, (M i i) ^ (n : ℝ) * Real.exp (-M i i ^ 2 / 2)
  let O : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Real.exp (-M i j ^ 2 / 2)
  let DMax : ℝ := (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2))
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦
    mul_pos (Real.rpow_pos_of_pos (hMdiag i) _) (Real.exp_pos _)
  have hOpos : 0 < O := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hDMax_eq :
      DMax = ∏ _i : Fin n, ((n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, DMax, mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ ((n : ℝ) / 2)) n, ← Real.rpow_mul hnpos.le,
      ← Real.exp_nat_mul]
    congr 2 <;> ring
  have hDle : D ≤ DMax := by
    rw [hDMax_eq]
    exact prod_le_prod_of_nonneg Finset.univ _ _
      (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hMdiag i).le _) (Real.exp_nonneg _))
      (fun i _ ↦ rpow_mul_exp_neg_half_sq_le hn (hMdiag i))
  have hOle : O ≤ 1 :=
    prod_le_one_of_nonneg Finset.univ _
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ prod_le_one_of_nonneg (Finset.univ.erase i) _
        (fun _ _ ↦ (Real.exp_pos _).le)
        (fun j _ ↦ by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (M i j)]))
  have hGpos : 0 < G₁₁.1.det ^ (-(n : ℝ)) := Real.rpow_pos_of_pos (posDiagLower_det_pos G₁₁) _
  rw [hfac, show DMax * G₁₁.1.det ^ (-(n : ℝ)) = G₁₁.1.det ^ (-(n : ℝ)) * (DMax * 1) by ring,
    mul_right_inj' hGpos.ne']
  have hDO_iff : D * O = DMax * 1 ↔ D = DMax ∧ O = 1 := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    have hO1 : O = 1 := by
      by_contra hne
      have hlt : O < 1 := lt_of_le_of_ne hOle hne
      have : D * O < DMax * 1 := by nlinarith
      linarith
    rw [hO1, mul_one, mul_one] at h
    exact ⟨h, hO1⟩
  rw [hDO_iff]
  have hD_iff : D = DMax ↔ ∀ i : Fin n, M i i = Real.sqrt n := by
    rw [hDMax_eq, prod_eq_prod_iff_of_pos Finset.univ _ _
      (fun i _ ↦ mul_pos (Real.rpow_pos_of_pos (hMdiag i) _) (Real.exp_pos _))
      (fun i _ ↦ rpow_mul_exp_neg_half_sq_le hn (hMdiag i))]
    simp only [Finset.mem_univ, forall_true_left, rpow_mul_exp_neg_half_sq_eq_iff hn (hMdiag _)]
  have hO_iff : O = 1 ↔ ∀ i j : Fin n, i ≠ j → M i j = 0 := by
    rw [prod_eq_one_iff_of_pos Finset.univ _
      (fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      (fun i _ ↦ prod_le_one_of_nonneg (Finset.univ.erase i) _
        (fun _ _ ↦ (Real.exp_pos _).le)
        (fun j _ ↦ by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (M i j)]))]
    simp only [Finset.mem_univ, forall_true_left]
    refine ⟨fun h i j hij ↦ ?_, fun h i ↦ Finset.prod_eq_one fun j hj ↦ ?_⟩
    · have h1 := (prod_eq_one_iff_of_pos (Finset.univ.erase i) _ (fun _ _ ↦ Real.exp_pos _)
        (fun k _ ↦ by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (M i k)])).1 (h i) j
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
      rw [Real.exp_eq_one_iff] at h1
      exact sq_eq_zero_iff.1 (by linarith)
    · have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
      simp [h i j hij]
  rw [hD_iff, hO_iff]
  have hsqrt : Real.sqrt n = ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hnpos.le, inv_inv]
  constructor
  · rintro ⟨hd, ho⟩
    have hMeq : M = (((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [hd i, hsqrt]
      · simp [ho i j hij, hij]
    apply Subtype.ext
    rw [profileMaxL₁₁_coe]
    have hG : G₁₁.1 = L₁₁.1 * M := by
      dsimp only [M]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hLdetUnit]
    rw [hG, hMeq, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hnpos _).ne', one_smul]
  · rintro rfl
    have hc0 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
    have hMeq : M = (((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      dsimp only [M]
      rw [profileMaxL₁₁_coe, smul_inv_matrix hc0 G₁₁.1 hGdetUnit, Matrix.smul_mul,
        Matrix.nonsing_inv_mul _ hGdetUnit]
    exact ⟨fun i ↦ by simp [hMeq, hsqrt], fun i j hij ↦ by simp [hMeq, hij]⟩

/-- Closed-form value of the Gaussian covariance likelihood factor at the profile maximizer
`(profileMaxL₁₁ hn G₁₁, profileMaxL₂₁ G₂₁)` (equation (7)). -/
theorem gaussianCovLikelihoodFactor_profileMax_eq {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n)) :
    let LStar := assembleLowerBlock hnp (profileMaxL₁₁ hn G₁₁) (profileMaxL₂₁ G₂₁) L₂₂
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    gaussianCovLikelihoodFactor n (LStar.1 * LStar.1ᵀ) (G * Gᵀ) =
      ((n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
        G₁₁.1.det ^ (-(n : ℝ))) * L₂₂.1.det ^ (-(n : ℝ)) := by
  intro LStar G
  have hGdetUnit : IsUnit G₁₁.1.det := posDiagLower_isUnit_det G₁₁
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hc0 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
  have h1 :
      (profileMaxL₁₁ hn G₁₁).1.det ^ (-(n : ℝ)) *
          etr (-(1 / 2 : ℝ) •
            (((profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1)ᵀ * ((profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1))) =
        (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
          G₁₁.1.det ^ (-(n : ℝ)) :=
    (profile_block_value_eq_iff hn (profileMaxL₁₁ hn G₁₁) G₁₁).2 rfl
  have h2 : G₂₁ - profileMaxL₂₁ G₂₁ * (profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1 = 0 := by
    have hprod : (profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1 = (((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) • 1 := by
      rw [profileMaxL₁₁_coe, smul_inv_matrix hc0 G₁₁.1 hGdetUnit, Matrix.smul_mul,
        Matrix.nonsing_inv_mul _ hGdetUnit]
    rw [Matrix.mul_assoc, hprod, profileMaxL₂₁_eq, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc0, one_smul, sub_self]
  rw [gaussianCovLikelihoodFactor_eq_block_cholesky hnp,
    h2, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul, smul_zero, etr_zero, mul_one,
    show (profileMaxL₁₁ hn G₁₁).1.det ^ (-(n : ℝ)) * L₂₂.1.det ^ (-(n : ℝ)) *
        etr (-(1 / 2 : ℝ) •
          (((profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1)ᵀ * ((profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1))) =
      ((profileMaxL₁₁ hn G₁₁).1.det ^ (-(n : ℝ)) *
        etr (-(1 / 2 : ℝ) •
          (((profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1)ᵀ * ((profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1)))) *
        L₂₂.1.det ^ (-(n : ℝ)) by ring, h1]

private lemma profile_likelihood_decomp {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n) (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n))
    (L₁₁ : PosDiagLowerTriangular n) (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    let L := assembleLowerBlock hnp L₁₁ L₂₁ L₂₂
    let LStar := assembleLowerBlock hnp (profileMaxL₁₁ hn G₁₁) (profileMaxL₂₁ G₂₁) L₂₂
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    let A := L₁₁.1.det ^ (-(n : ℝ)) *
      etr (-(1 / 2 : ℝ) • ((L₁₁.1⁻¹ * G₁₁.1)ᵀ * (L₁₁.1⁻¹ * G₁₁.1)))
    let AMax := (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
      G₁₁.1.det ^ (-(n : ℝ))
    let B := etr (-(1 / 2 : ℝ) •
      ((L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))ᵀ *
        (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))))
    let D := L₂₂.1.det ^ (-(n : ℝ))
    0 < A ∧ A ≤ AMax ∧ 0 < B ∧ B ≤ 1 ∧ 0 < D ∧
      gaussianCovLikelihoodFactor n (L.1 * L.1ᵀ) (G * Gᵀ) = (A * B) * D ∧
      gaussianCovLikelihoodFactor n (LStar.1 * LStar.1ᵀ) (G * Gᵀ) = AMax * D := by
  intro L LStar G A AMax B D
  refine ⟨mul_pos (Real.rpow_pos_of_pos (posDiagLower_det_pos L₁₁) _) (etr_pos _),
    profile_block_value_le hn L₁₁ G₁₁, etr_pos _, ?_,
    Real.rpow_pos_of_pos (posDiagLower_det_pos L₂₂) _, ?_, ?_⟩
  · dsimp only [B]
    rw [etr_neg_half_smul_transpose_mul, Real.exp_le_one_iff]
    nlinarith [frobeniusNormSq_nonneg (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))]
  · rw [gaussianCovLikelihoodFactor_eq_block_cholesky hnp]
    dsimp only [A, B, D]
    ring
  · exact gaussianCovLikelihoodFactor_profileMax_eq hn hnp G₁₁ G₂₁ L₂₂

/-- Profile likelihood maximization bound (equation (7)): for fixed `(G₁₁, G₂₁)` and `L₂₂`,
the Gaussian covariance likelihood factor is maximized at
`(profileMaxL₁₁ hn G₁₁, profileMaxL₂₁ G₂₁)`. -/
theorem gaussianCovLikelihoodFactor_le_profileMax {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n))
    (L₁₁ : PosDiagLowerTriangular n)
    (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    let L := assembleLowerBlock hnp L₁₁ L₂₁ L₂₂
    let LStar := assembleLowerBlock hnp (profileMaxL₁₁ hn G₁₁) (profileMaxL₂₁ G₂₁) L₂₂
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    gaussianCovLikelihoodFactor n (L.1 * L.1ᵀ) (G * Gᵀ) ≤
      gaussianCovLikelihoodFactor n (LStar.1 * LStar.1ᵀ) (G * Gᵀ) := by
  obtain ⟨hApos, hAle, hBpos, hBle, hDpos, hL, hLStar⟩ :=
    profile_likelihood_decomp hn hnp G₁₁ G₂₁ L₂₂ L₁₁ L₂₁
  dsimp only
  rw [hL, hLStar]
  exact mul_le_mul_of_nonneg_right
    (le_trans (mul_le_mul_of_nonneg_left hBle hApos.le) (by simpa [mul_one] using hAle))
    hDpos.le

/-- Uniqueness of the profile likelihood maximizer (equation (7)): equality holds in
`gaussianCovLikelihoodFactor_le_profileMax` if and only if
`L₁₁ = profileMaxL₁₁ hn G₁₁` and `L₂₁ = profileMaxL₂₁ G₂₁`. -/
theorem gaussianCovLikelihoodFactor_eq_profileMax_iff {n p : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ)
    (L₂₂ : PosDiagLowerTriangular (p - n))
    (L₁₁ : PosDiagLowerTriangular n)
    (L₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) :
    let L := assembleLowerBlock hnp L₁₁ L₂₁ L₂₂
    let LStar := assembleLowerBlock hnp (profileMaxL₁₁ hn G₁₁) (profileMaxL₂₁ G₂₁) L₂₂
    let G := partialCholeskyFactor hnp G₁₁ G₂₁
    gaussianCovLikelihoodFactor n (L.1 * L.1ᵀ) (G * Gᵀ) =
        gaussianCovLikelihoodFactor n (LStar.1 * LStar.1ᵀ) (G * Gᵀ) ↔
      L₁₁ = profileMaxL₁₁ hn G₁₁ ∧ L₂₁ = profileMaxL₂₁ G₂₁ := by
  obtain ⟨hApos, hAle, hBpos, hBle, hDpos, hL, hLStar⟩ :=
    profile_likelihood_decomp hn hnp G₁₁ G₂₁ L₂₂ L₁₁ L₂₁
  dsimp only
  rw [hL, hLStar, mul_left_inj' hDpos.ne']
  have hAB_iff :
      (L₁₁.1.det ^ (-(n : ℝ)) *
          etr (-(1 / 2 : ℝ) • ((L₁₁.1⁻¹ * G₁₁.1)ᵀ * (L₁₁.1⁻¹ * G₁₁.1)))) *
        etr (-(1 / 2 : ℝ) •
          ((L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))ᵀ *
            (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)))) =
        (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
          G₁₁.1.det ^ (-(n : ℝ)) ↔
      L₁₁.1.det ^ (-(n : ℝ)) *
          etr (-(1 / 2 : ℝ) • ((L₁₁.1⁻¹ * G₁₁.1)ᵀ * (L₁₁.1⁻¹ * G₁₁.1))) =
        (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) *
          G₁₁.1.det ^ (-(n : ℝ)) ∧
      etr (-(1 / 2 : ℝ) •
        ((L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))ᵀ *
          (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)))) = 1 := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩
    have hB1 :
        etr (-(1 / 2 : ℝ) •
          ((L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1))ᵀ *
            (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * L₁₁.1⁻¹ * G₁₁.1)))) = 1 := by
      by_contra hne
      have hlt := lt_of_le_of_ne hBle hne
      nlinarith
    rw [hB1, mul_one] at h
    exact ⟨h, hB1⟩
  rw [hAB_iff, profile_block_value_eq_iff hn L₁₁ G₁₁]
  have hL22detUnit : IsUnit L₂₂.1.det := posDiagLower_isUnit_det L₂₂
  have hG11detUnit : IsUnit G₁₁.1.det := posDiagLower_isUnit_det G₁₁
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hc0 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
  have hprod : (profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1 = (((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) • 1 := by
    rw [profileMaxL₁₁_coe, smul_inv_matrix hc0 G₁₁.1 hG11detUnit, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ hG11detUnit]
  constructor
  · rintro ⟨rfl, hB1⟩
    refine ⟨rfl, ?_⟩
    rw [etr_neg_half_smul_transpose_mul, Real.exp_eq_one_iff] at hB1
    have hfro0 : frobeniusNormSq
        (L₂₂.1⁻¹ * (G₂₁ - L₂₁ * (profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1)) = 0 := by linarith
    rw [frobeniusNormSq_eq_zero_iff] at hfro0
    have hdiff0 : G₂₁ - L₂₁ * (profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1 = 0 := by
      have := congrArg (L₂₂.1 * ·) hfro0
      simpa [Matrix.mul_nonsing_inv_cancel_left _ _ hL22detUnit] using this
    rw [Matrix.mul_assoc, hprod, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at hdiff0
    calc L₂₁ = ((n : ℝ) ^ (-(1 / 2 : ℝ))) • ((((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) • L₂₁) := by
          rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
      _ = profileMaxL₂₁ G₂₁ := by rw [← hdiff0, profileMaxL₂₁_eq]
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hdiff0 : G₂₁ - profileMaxL₂₁ G₂₁ * (profileMaxL₁₁ hn G₁₁).1⁻¹ * G₁₁.1 = 0 := by
      rw [Matrix.mul_assoc, hprod, profileMaxL₂₁_eq, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hc0, one_smul, sub_self]
    rw [hdiff0, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul, smul_zero, etr_zero]

/-! ### 3. Non-Identifiability of `L₂₂` when `n < p` -/

private def scalarDiagLower {m : ℕ} {ε : ℝ} (hε : 0 < ε) : PosDiagLowerTriangular m :=
  ⟨ε • (1 : Matrix (Fin m) (Fin m) ℝ),
    fun i j hij ↦ by
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      simp [hij'.ne],
    fun i ↦ by simp [hε]⟩

/-- Non-identifiability / unboundedness of `L₂₂` when `n < p`: for any `0 < n < p`, any partial
Cholesky factor `(G₁₁, G₂₁)`, and any real threshold `B`, there exists a positive-diagonal
lower-triangular `L₂₂` whose profile likelihood exceeds `B`. -/
theorem exists_profileMax_gt_of_lt {n p : ℕ} (hn : 0 < n) (hnp : n < p)
    (G₁₁ : PosDiagLowerTriangular n)
    (G₂₁ : Matrix (Fin (p - n)) (Fin n) ℝ) (B : ℝ) :
    ∃ L₂₂ : PosDiagLowerTriangular (p - n),
      let LStar := assembleLowerBlock hnp.le (profileMaxL₁₁ hn G₁₁) (profileMaxL₂₁ G₂₁) L₂₂
      let G := partialCholeskyFactor hnp.le G₁₁ G₂₁
      B < gaussianCovLikelihoodFactor n (LStar.1 * LStar.1ᵀ) (G * Gᵀ) := by
  have hkpos : 0 < p - n := Nat.sub_pos_of_lt hnp
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  set C : ℝ :=
    (n : ℝ) ^ ((n : ℝ) ^ 2 / 2) * Real.exp (-((n : ℝ) ^ 2 / 2)) * G₁₁.1.det ^ (-(n : ℝ))
  have hCpos : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hnpos _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos (posDiagLower_det_pos G₁₁) _)
  set t : ℝ := max (B / C) 1 + 1
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith [le_max_right (B / C) 1]
  have htpos : 0 < t := by linarith
  set ε : ℝ := t⁻¹
  have hεpos : 0 < ε := inv_pos.2 htpos
  refine ⟨scalarDiagLower hεpos, ?_⟩
  dsimp only
  rw [gaussianCovLikelihoodFactor_profileMax_eq hn hnp.le G₁₁ G₂₁ (scalarDiagLower hεpos)]
  have hdet22 : (scalarDiagLower (m := p - n) hεpos).1.det = ε ^ (p - n) := by
    simp [scalarDiagLower]
  rw [hdet22, ← Real.rpow_natCast ε (p - n), ← Real.rpow_mul hεpos.le]
  have hexp_eq :
      ε ^ (((p - n : ℕ) : ℝ) * -(n : ℝ)) = t ^ (((p - n : ℕ) : ℝ) * (n : ℝ)) := by
    dsimp only [ε]
    rw [Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le]
    congr 1; ring
  rw [hexp_eq]
  have hge1 : (1 : ℝ) ≤ ((p - n : ℕ) : ℝ) * (n : ℝ) := by
    have hk1 : (1 : ℝ) ≤ ((p - n : ℕ) : ℝ) := Nat.one_le_cast.2 hkpos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    nlinarith
  have htpow : t ≤ t ^ (((p - n : ℕ) : ℝ) * (n : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht1 hge1
  have hBt : B / C < t := by dsimp only [t]; linarith [le_max_left (B / C) 1]
  calc B = C * (B / C) := by field_simp [hCpos.ne']
    _ < C * t := mul_lt_mul_of_pos_left hBt hCpos
    _ ≤ C * t ^ (((p - n : ℕ) : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left htpow hCpos.le

end Papers.arxiv_2505_16302
