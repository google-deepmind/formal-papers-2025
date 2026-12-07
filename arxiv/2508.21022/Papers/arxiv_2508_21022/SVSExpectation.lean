module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2508_21022.CompactSVD
public import Papers.arxiv_2508_21022.Models

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# SVS Expectation Identities, Effective Preconditioner, and Preconditioner Bounds

This module formalizes the Cauchy–Binet spectral partition identity, exact expectation identities
under squared volume sampling (Lemma C.1 and Corollary C.2), the `λ = 0` counterexample on
`ker(Jᵀ)`, the preconditioned exact gradient reduction (Lemma 4.1), and spectral/pseudoinverse
bounds on the effective SNG preconditioner for `arXiv:2508.21022v3` under standard Lean axioms.

## Main declarations

1. **SVS spectral partition identity, key expectation formula, and `λ = 0` counterexample**:
   `svsOrderedEigenvalues`, `svsOrderedEigenvalues_eq_singularValues_sq_add`,
   `mul_transpose_add_smul_eq_fullSVD`, `sum_svsOrderedEigenvalues_eq_trace`,
   `svsPartition_eq_esymm`, `svsDiagEntry`, `svsCompactDiagEntry`,
   `expectedWeight_svsPMF_eq_fullSVD`, `expectedWeight_svsPMF_eq_fullSVD_of_lam_pos`,
   `transpose_mul_expectedWeight_svsPMF_eq_fullSVD`, `errataCounterexampleJ`,
   `not_expectedWeight_svsPMF_eq_fullSVD_lam_zero`.
2. **Compact-SVD expectation formulas, preconditioner bounds, and Lemma 4.1**:
   `transpose_mul_expectedWeight_svsPMF_eq_compactSVD`, `expectedProj_svsPMF_eq_compactSVD`,
   `sngPrecond_svsPMF_eq_compactSVD`, `svsDiagEntry_ge_inv_trace`,
   `svsCompactDiagEntry_ge_inv_trace`, `svsCompactDiagEntry_pos`, `svsDiagEntry_le_inv_lam`,
   `svsCompactDiagEntry_le_inv_lam`, `minEigenvalue_diagonal_svsCompactDiagEntry_ge_inv_trace`,
   `maxEigenvalue_diagonal_svsCompactDiagEntry_le_inv_lam`,
   `inv_trace_mul_norm_sq_le_inner_sngPrecond_svsPMF`,
   `norm_sngPrecond_svsPMF_toEuclideanLin_le_inv_lam`, `pinv_sngPrecond_svsPMF_eq_compactSVD`,
   `pinv_sngPrecond_mul_sngPrecond_eq_compactSVD`, `pinv_sngPrecond_mul_sngPrecond_mul_transpose`,
   `matSeminormSq_pinv_sngPrecond_pos_of_mem_range`,
   `transpose_mul_expectedWeight_svsPMF_eq_sngPrecond_mul_transpose`,
   `integral_svsPMF_regPinv_subVec_eq`, `integral_svsPMF_regPinv_mul_batchSelect_eq`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 4, Lemma 4.1:
  `integral_svsPMF_regPinv_subVec_eq`, `integral_svsPMF_regPinv_mul_batchSelect_eq`.
- `arXiv:2508.21022v3`, Appendix C, Lemma C.1 and
  Corollary C.2: `svsPartition_eq_esymm`,
  `expectedWeight_svsPMF_eq_fullSVD`, `expectedWeight_svsPMF_eq_fullSVD_of_lam_pos`,
  `transpose_mul_expectedWeight_svsPMF_eq_fullSVD`, `sngPrecond_svsPMF_eq_compactSVD`,
  `svsCompactDiagEntry_ge_inv_trace`, `minEigenvalue_diagonal_svsCompactDiagEntry_ge_inv_trace`.
- `arXiv:2508.21022v3`, Appendix D:
  `svsCompactDiagEntry_le_inv_lam`, `maxEigenvalue_diagonal_svsCompactDiagEntry_le_inv_lam`.

## Source notes

In `arXiv:2508.21022v3`, Lemma C.1 states the `m × m` identity
`W̄ = E_S[I_Sᵀ (J_S J_Sᵀ + λ I)⁺ I_S] = U D Uᵀ` unconditionally for `S ∼ SVS(J, k, λ)` using a
full SVD `J = U Σ Vᵀ`. While this identity holds whenever every `k`-row submatrix Gram operator
`J_S J_Sᵀ + λ I` is nonsingular (`expectedWeight_svsPMF_eq_fullSVD`, in particular whenever
`0 < λ` by `expectedWeight_svsPMF_eq_fullSVD_of_lam_pos`), at `λ = 0` it can fail on `ker(Jᵀ)`:
singular mini-batches receive probability `0` on the left-hand side, whereas the adjugate sum
contributing to `D` on the right-hand side can have nonzero components in `ker(Jᵀ)`. Theorem
`not_expectedWeight_svsPMF_eq_fullSVD_lam_zero` exhibits a `3 × 2` matrix `errataCounterexampleJ`
of full column rank `2` with all rows nonzero and `k = 2` for which `Tr(W̄) = 2` while
`Tr(U D Uᵀ) = 3` for every full SVD of `J`. Multiplying on the left by `Jᵀ` annihilates `ker(Jᵀ)`,
so the range-projected identity `Jᵀ W̄ = Jᵀ (U D Uᵀ)`
(`transpose_mul_expectedWeight_svsPMF_eq_fullSVD`) holds unconditionally for all `0 ≤ λ`, and
every downstream result (`sngPrecond_svsPMF_eq_compactSVD`, `integral_svsPMF_regPinv_subVec_eq`)
remains valid for all `0 ≤ λ`.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. SVS Eigenvalues, Partition Function, Key Expectation Formula, and `λ = 0` Witness -/

/-- Descending eigenvalues `q_i = σ_i(J)² + λ` (`0 ≤ i < min m n`) and `λ` (`min m n ≤ i < m`)
of the regularized left Gram matrix `J * Jᵀ + λ I`. -/
noncomputable def svsOrderedEigenvalues {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (i : Fin m) : ℝ :=
  (if i.1 < min m n then J.toEuclideanLin.singularValues i.1 ^ 2 else 0) + lam

/-- Definitional expansion of `svsOrderedEigenvalues`. -/
theorem svsOrderedEigenvalues_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    svsOrderedEigenvalues J lam = fun i : Fin m ↦
      (if i.1 < min m n then J.toEuclideanLin.singularValues i.1 ^ 2 else 0) + lam := by rfl

@[simp]
theorem svsOrderedEigenvalues_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (i : Fin m) :
    svsOrderedEigenvalues J lam i =
      (if i.1 < min m n then J.toEuclideanLin.singularValues i.1 ^ 2 else 0) + lam := by rfl

/-- Uniform expression `svsOrderedEigenvalues J lam i = σ_{i.1}(J)² + lam` using the zero extension
of `LinearMap.singularValues` beyond `J.rank`. -/
theorem svsOrderedEigenvalues_eq_singularValues_sq_add {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (i : Fin m) :
    svsOrderedEigenvalues J lam i = J.toEuclideanLin.singularValues i.1 ^ 2 + lam := by
  rw [svsOrderedEigenvalues_apply]
  split_ifs with h
  · rfl
  · have hr : Module.finrank ℝ (LinearMap.range J.toEuclideanLin) ≤ i.1 := by
      rw [← J.rank_eq_finrank_range_toEuclideanLin]
      exact le_trans (le_min J.rank_le_height J.rank_le_width) (not_lt.mp h)
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range J.toEuclideanLin |>.mpr hr,
      sq, zero_mul]

/-- The ordered eigenvalue vector `svsOrderedEigenvalues J lam` is antitone. -/
theorem antitone_svsOrderedEigenvalues {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    Antitone (svsOrderedEigenvalues J lam) := by
  intro a b hab
  rw [svsOrderedEigenvalues_eq_singularValues_sq_add,
    svsOrderedEigenvalues_eq_singularValues_sq_add]
  have hs := J.toEuclideanLin.singularValues_antitone (Fin.le_def.mp hab)
  have hnn := J.toEuclideanLin.singularValues_nonneg b.1
  have hsq : J.toEuclideanLin.singularValues b.1 ^ 2 ≤ J.toEuclideanLin.singularValues a.1 ^ 2 :=
    pow_le_pow_left₀ hnn hs 2
  gcongr

/-- Nonnegativity of `svsOrderedEigenvalues J lam` when `0 ≤ lam`. -/
theorem svsOrderedEigenvalues_nonneg {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : Fin m) :
    0 ≤ svsOrderedEigenvalues J lam i := by
  rw [svsOrderedEigenvalues_eq_singularValues_sq_add]
  exact add_nonneg (sq_nonneg _) hlam

/-- Lower bound `lam ≤ svsOrderedEigenvalues J lam i`. -/
theorem le_svsOrderedEigenvalues {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (i : Fin m) :
    lam ≤ svsOrderedEigenvalues J lam i := by
  rw [svsOrderedEigenvalues_eq_singularValues_sq_add]
  linarith [sq_nonneg (J.toEuclideanLin.singularValues i.1)]

/-- Orthogonal spectral decomposition `J * Jᵀ + lam • 1 = F.U * diagonal q * F.Uᵀ` for any full
SVD `F` of `J`. -/
theorem mul_transpose_add_smul_eq_fullSVD {m n : ℕ} {F : Matrix.FullSVD m n}
    {J : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsFullSVD J) (lam : ℝ) :
    J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ) =
      F.U * Matrix.diagonal (svsOrderedEigenvalues J lam) * F.Uᵀ := by
  have hU : F.U * F.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hF.1
  have hV : F.Vᵀ * F.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hF.2.1
  have hsig : F.sigmaMatrix * F.sigmaMatrixᵀ =
      Matrix.diagonal (fun i : Fin m ↦
        if i.1 < min m n then J.toEuclideanLin.singularValues i.1 ^ 2 else 0) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases ha : a.1 < min m n
      · have han : a.1 < n := (Nat.lt_min.mp ha).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), Finset.sum_eq_single ⟨a.1, han⟩]
        · simp [Matrix.FullSVD.sigmaMatrix_apply, hF.singularValues_eq ⟨a.1, ha⟩, sq]
        · intro c _ hc
          have hne : a.1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : a.1 ≠ c.1 := fun h ↦ ha (Nat.lt_min.mpr ⟨a.2, h ▸ c.2⟩)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : a.1 = c.1
      · have hbc : b.1 ≠ c.1 := fun h ↦ hab (Fin.ext (hac.trans h.symm))
        simp [Matrix.FullSVD.sigmaMatrix_apply, hbc]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, hac]
  have hJJT : J * Jᵀ = F.U * (F.sigmaMatrix * F.sigmaMatrixᵀ) * F.Uᵀ := by
    rw [hF.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc F.U * F.sigmaMatrix * F.Vᵀ * (F.V * (F.sigmaMatrixᵀ * F.Uᵀ))
        = F.U * F.sigmaMatrix * (F.Vᵀ * F.V) * F.sigmaMatrixᵀ * F.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = F.U * (F.sigmaMatrix * F.sigmaMatrixᵀ) * F.Uᵀ := by
            rw [hV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hlam1 : lam • (1 : Matrix (Fin m) (Fin m) ℝ) =
      F.U * Matrix.diagonal (fun _ : Fin m ↦ lam) * F.Uᵀ := by
    have hdiag : Matrix.diagonal (fun _ : Fin m ↦ lam) =
        lam • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  rw [hJJT, hsig, hlam1, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add,
    ← svsOrderedEigenvalues_def]

/-- Trace identity `∑ i, svsOrderedEigenvalues J lam i = (J * Jᵀ + lam • 1).trace`. -/
theorem sum_svsOrderedEigenvalues_eq_trace {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    ∑ i : Fin m, svsOrderedEigenvalues J lam i =
      (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace := by
  let F := Matrix.canonicalFullSVD J
  have hF := Matrix.isFullSVD_canonicalFullSVD J
  have hUTU : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hF.1
  rw [mul_transpose_add_smul_eq_fullSVD hF lam, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hUTU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma subMat_gram_add_smul_eq_submatrix {m n k : ℕ} (S : RowBatch m k)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ) =
      (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix (batchEmb S) (batchEmb S) := by
  rw [Matrix.submatrix_add, subMat_mul_transpose_eq_submatrix, Matrix.submatrix_smul]
  congr 2
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.one_apply, (batchEmb S).injective.eq_iff]

private def rowBatchSubtypeEquiv (m k : ℕ) :
    RowBatch m k ≃ {S : Finset (Fin m) // S ∈ (Finset.univ : Finset (Fin m)).powersetCard k} where
  toFun S := ⟨S.rows, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.card_eq⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv S := by cases S; rfl
  right_inv S := by ext; rfl

private lemma sum_rowBatch_adjugate_eq_spectral {m n k : ℕ} {F : Matrix.FullSVD m n}
    {J : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsFullSVD J) (lam : ℝ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∑ S : RowBatch m k,
      (batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate * batchSelect S) =
      F.U * Matrix.diagonal (fun i ↦
        ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1)) * F.Uᵀ := by
  let M : Matrix (Fin m) (Fin m) ℝ := J * Jᵀ + lam • 1
  have hUTU : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hF.1
  have hUUT : F.U * F.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hF.1
  have hM := mul_transpose_add_smul_eq_fullSVD hF lam
  rw [← Matrix.sum_rowSelect_adjugate_submatrix_eq_orthogonal_spectral M F.U
    (svsOrderedEigenvalues J lam) hUTU hUUT hM hk1 hkm]
  have hattach : ((Finset.univ : Finset (Fin m)).powersetCard k).attach =
      (Finset.univ : Finset {S : Finset (Fin m) // S ∈ Finset.univ.powersetCard k}) := rfl
  rw [hattach]
  refine Fintype.sum_equiv (rowBatchSubtypeEquiv m k) _ _ fun S ↦ ?_
  have hemb1 : ((rowBatchSubtypeEquiv m k S).1.orderEmbOfFin
      (Finset.mem_powersetCard.mp (rowBatchSubtypeEquiv m k S).2).2).toEmbedding =
      batchEmb S := by
    rw [batchEmb_def]
    rfl
  have hemb2 : ⇑((rowBatchSubtypeEquiv m k S).1.orderEmbOfFin
      (Finset.mem_powersetCard.mp (rowBatchSubtypeEquiv m k S).2).2) =
      ⇑(batchEmb S) := by
    rw [batchEmb_def]
    rfl
  dsimp only [M]
  rw [hemb1, ← batchSelect_def, subMat_gram_add_smul_eq_submatrix S J lam, hemb2]

private lemma sum_mul_esymm_erase_eq {m k : ℕ} (q : Fin m → ℝ) (hk1 : 1 ≤ k) :
    (∑ i : Fin m, q i * ((Finset.univ.erase i).val.map q).esymm (k - 1)) =
      (k : ℝ) * (Finset.univ.val.map q).esymm k := by
  simp_rw [Finset.esymm_map_val, Finset.mul_sum]
  have hinner : ∀ i : Fin m,
      (∑ R ∈ (Finset.univ.erase i : Finset (Fin m)).powersetCard (k - 1), q i * ∏ j ∈ R, q j) =
        ∑ T ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun T ↦ i ∈ T),
          ∏ j ∈ T, q j := by
    intro i
    refine Finset.sum_bij (fun R _ ↦ insert i R) ?_ ?_ ?_ ?_
    · intro R hR
      rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRcard⟩
      have hiR : i ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i R⟩
      rw [Finset.card_insert_of_notMem hiR, hRcard]
      omega
    · intro R₁ hR₁ R₂ hR₂ heq
      have hi₁ : i ∉ R₁ := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR₁).1 h)).1 rfl
      have hi₂ : i ∉ R₂ := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR₂).1 h)).1 rfl
      rw [← Finset.erase_insert hi₁, heq, Finset.erase_insert hi₂]
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTcard, hiT⟩
      refine ⟨T.erase i, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i (Finset.subset_univ T), ?_⟩, Finset.insert_erase hiT⟩
      rw [Finset.card_erase_of_mem hiT, (Finset.mem_powersetCard.mp hTcard).2]
    · intro R hR
      have hiR : i ∉ R := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hR).1 h)).1 rfl
      rw [Finset.prod_insert hiR]
  simp_rw [hinner, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i ↦ i ∈ T) = T := by
    ext i
    simp
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, (Finset.mem_powersetCard.mp hT).2,
    nsmul_eq_mul]

/-- Cauchy–Binet spectral identity for the squared volume sampling normalization constant:
`svsPartition J k lam` equals the `k`-th elementary symmetric polynomial of
`svsOrderedEigenvalues J lam`. -/
theorem svsPartition_eq_esymm {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ) :
    svsPartition J k lam = (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Multiset.esymm_zero, svsPartition_def]
    have huniq : Unique (RowBatch m 0) :=
      ⟨⟨∅, rfl⟩, fun S ↦ RowBatch.ext (Finset.card_eq_zero.mp S.card_eq)⟩
    rw [Fintype.sum_unique]
    simp [svsWeight_def]
  · by_cases hkm : k ≤ m
    · have hk1 : 1 ≤ k := hkpos
      let F := Matrix.canonicalFullSVD J
      have hF := Matrix.isFullSVD_canonicalFullSVD J
      have hUTU : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hF.1
      let M : Matrix (Fin m) (Fin m) ℝ := J * Jᵀ + lam • 1
      let S_adj : Matrix (Fin m) (Fin m) ℝ := ∑ S : RowBatch m k,
        (batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate * batchSelect S
      have htr_batch : (M * S_adj).trace = (k : ℝ) * svsPartition J k lam := by
        dsimp only [S_adj]
        rw [Matrix.mul_sum, Matrix.trace_sum, svsPartition_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hcyc : (M * ((batchSelect S)ᵀ *
            (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate * batchSelect S)).trace =
            ((batchSelect S * M * (batchSelect S)ᵀ) *
              (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate).trace := by
          calc (M * ((batchSelect S)ᵀ *
              (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate * batchSelect S)).trace
              = (((M * (batchSelect S)ᵀ *
                  (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate)) * batchSelect S).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (batchSelect S * (M * (batchSelect S)ᵀ *
                  (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((batchSelect S * M * (batchSelect S)ᵀ) *
                  (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate).trace := by
                  simp only [Matrix.mul_assoc]
        have hsub : batchSelect S * M * (batchSelect S)ᵀ =
            subMat S J * (subMat S J)ᵀ + lam • 1 := by
          rw [batchSelect_def, ← Matrix.submatrix_eq_rowSelect_mul_mul_transpose,
            ← subMat_gram_add_smul_eq_submatrix S J lam]
        rw [hcyc, hsub, Matrix.mul_adjugate, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, mul_comm, svsWeight_def]
      have htr_spec : (M * S_adj).trace =
          (k : ℝ) * (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k := by
        have hS := sum_rowBatch_adjugate_eq_spectral hF lam hk1 hkm
        have hM := mul_transpose_add_smul_eq_fullSVD hF lam
        have hprod : M * S_adj = F.U * Matrix.diagonal (fun i ↦
            svsOrderedEigenvalues J lam i *
              ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1)) *
            F.Uᵀ := by
          dsimp only [M, S_adj]
          rw [hM, hS]
          calc (F.U * Matrix.diagonal (svsOrderedEigenvalues J lam) * F.Uᵀ) *
                (F.U * Matrix.diagonal (fun i ↦
                  ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1)) *
                  F.Uᵀ)
              = F.U * Matrix.diagonal (svsOrderedEigenvalues J lam) * (F.Uᵀ * F.U) *
                  Matrix.diagonal (fun i ↦
                    ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1)) *
                  F.Uᵀ := by simp only [Matrix.mul_assoc]
            _ = F.U * (Matrix.diagonal (svsOrderedEigenvalues J lam) *
                  Matrix.diagonal (fun i ↦
                    ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1))) *
                  F.Uᵀ := by
                  rw [hUTU, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [Matrix.diagonal_mul_diagonal]
        rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUTU, Matrix.one_mul,
          Matrix.trace_diagonal, sum_mul_esymm_erase_eq _ hk1]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      exact mul_left_cancel₀ hk_ne (htr_batch.symm.trans htr_spec)
    · have hempty : ¬ Nonempty (RowBatch m k) := by rwa [nonempty_rowBatch_iff]
      rw [not_nonempty_iff] at hempty
      have hcard : (Finset.univ.val.map (svsOrderedEigenvalues J lam)).card < k := by
        simpa using lt_of_not_ge hkm
      rw [Multiset.esymm_of_card_lt hcard, svsPartition_def]
      exact Finset.sum_eq_zero fun S _ ↦ isEmptyElim S

/-- Diagonal entries `e_{k-1}(q_{-i}) / e_k(q)` of the SVS weight spectrum on `Fin m`. -/
noncomputable def svsDiagEntry {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (k : ℕ)
    (i : Fin m) : ℝ :=
  ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1) /
    (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k

/-- Definitional expansion of `svsDiagEntry`. -/
theorem svsDiagEntry_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (k : ℕ) :
    svsDiagEntry J lam k = fun i : Fin m ↦
      ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1) /
        (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k := by rfl

@[simp]
theorem svsDiagEntry_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (k : ℕ)
    (i : Fin m) :
    svsDiagEntry J lam k i =
      ((Finset.univ.erase i).val.map (svsOrderedEigenvalues J lam)).esymm (k - 1) /
        (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k := by rfl

/-- Leading `J.rank` diagonal entries of `svsDiagEntry J lam k`, governing the effective SNG
preconditioner on `range(Jᵀ)`. -/
noncomputable def svsCompactDiagEntry {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (k : ℕ) (i : Fin J.rank) : ℝ :=
  svsDiagEntry J lam k ⟨i.1, lt_of_lt_of_le i.2 J.rank_le_height⟩

/-- Definitional expansion of `svsCompactDiagEntry`. -/
theorem svsCompactDiagEntry_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (k : ℕ) :
    svsCompactDiagEntry J lam k = fun i : Fin J.rank ↦
      svsDiagEntry J lam k ⟨i.1, lt_of_lt_of_le i.2 J.rank_le_height⟩ := by rfl

@[simp]
theorem svsCompactDiagEntry_apply {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (k : ℕ)
    (i : Fin J.rank) :
    svsCompactDiagEntry J lam k i =
      svsDiagEntry J lam k ⟨i.1, lt_of_lt_of_le i.2 J.rank_le_height⟩ := by rfl

private lemma svsWeight_div_smul_pinv_eq_inv_smul_adjugate {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ} {S : RowBatch m k}
    (hpos : 0 < svsWeight J lam S) :
    (svsWeight J lam S / svsPartition J k lam) •
        (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).pinv =
      (svsPartition J k lam)⁻¹ •
        (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).adjugate := by
  let X : Matrix (Fin k) (Fin k) ℝ := subMat S J * (subMat S J)ᵀ + lam • 1
  have hdet : X.det = svsWeight J lam S := by rw [svsWeight_def]
  have hunit_det : IsUnit X.det := isUnit_iff_ne_zero.mpr (hdet ▸ hpos.ne')
  have hunit : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr hunit_det
  change (svsWeight J lam S / svsPartition J k lam) • X.pinv =
    (svsPartition J k lam)⁻¹ • X.adjugate
  rw [Matrix.IsUnit.pinv_eq_inv hunit, Matrix.inv_def, smul_smul, hdet,
    Ring.inverse_eq_inv', div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Exact `m × m` spectral formula `expectedWeight = F.U * diagonal (svsDiagEntry J lam k) * F.Uᵀ`
under `svsPMF` whenever every `k`-row Gram matrix has strictly positive SVS weight. -/
theorem expectedWeight_svsPMF_eq_fullSVD {m n k : ℕ} {F : Matrix.FullSVD m n}
    {J : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsFullSVD J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    (hpos : ∀ S : RowBatch m k, 0 < svsWeight J lam S) :
    expectedWeight (svsPMF J k lam hlam hpart) J lam =
      F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ := by
  have hkm : k ≤ m := le_of_svsPartition_pos hpart
  rw [expectedWeight_eq_sum]
  have hterm : ∀ S : RowBatch m k,
      (svsPMF J k lam hlam hpart S).toReal •
        ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv * batchSelect S) =
      (svsPartition J k lam)⁻¹ •
        ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate * batchSelect S) := by
    intro S
    rw [toReal_svsPMF_apply, ← Matrix.smul_mul, ← Matrix.mul_smul,
      svsWeight_div_smul_pinv_eq_inv_smul_adjugate (hpos S), Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [sum_rowBatch_adjugate_eq_spectral hF lam hk1 hkm, svsPartition_eq_esymm]
  ext a b
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    svsDiagEntry_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> ring

/-- Exact `m × m` spectral formula for `expectedWeight` under `svsPMF` for any `0 < lam`. -/
theorem expectedWeight_svsPMF_eq_fullSVD_of_lam_pos {m n k : ℕ} {F : Matrix.FullSVD m n}
    {J : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsFullSVD J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) (hpart : 0 < svsPartition J k lam) :
    expectedWeight (svsPMF J k lam hlam.le hpart) J lam =
      F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ :=
  expectedWeight_svsPMF_eq_fullSVD hF hk1 hlam.le hpart (svsWeight_pos_of_lam_pos J hlam)

private lemma eq_zero_of_transpose_mul_self_eq_zero {p q : ℕ} {B : Matrix (Fin p) (Fin q) ℝ}
    (h : Bᵀ * B = 0) : B = 0 := by
  ext r c
  have hcc : (Bᵀ * B) c c = 0 := by rw [h]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hcc
  have hr : B r c ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (B i c)).mp hcc r (Finset.mem_univ r)
  exact sq_eq_zero_iff.mp hr

/-- Unconditional range-projected expectation formula
`Jᵀ * expectedWeight = Jᵀ * (F.U * diagonal (svsDiagEntry J lam k) * F.Uᵀ)` valid for all
`0 ≤ lam` (including `lam = 0` with singular `k`-row submatrices). -/
theorem transpose_mul_expectedWeight_svsPMF_eq_fullSVD {m n k : ℕ} {F : Matrix.FullSVD m n}
    {J : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsFullSVD J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    Jᵀ * expectedWeight (svsPMF J k lam hlam hpart) J lam =
      Jᵀ * (F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ) := by
  have hkm : k ≤ m := le_of_svsPartition_pos hpart
  rw [expectedWeight_eq_sum, Matrix.mul_sum]
  have hterm : ∀ S : RowBatch m k,
      Jᵀ * ((svsPMF J k lam hlam hpart S).toReal •
        ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv * batchSelect S)) =
      (svsPartition J k lam)⁻¹ •
        (Jᵀ * ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate *
          batchSelect S)) := by
    intro S
    rw [toReal_svsPMF_apply]
    rcases eq_or_lt_of_le (svsWeight_nonneg J hlam S) with hzero | hpos
    · have hlam0 : lam = 0 := by
        by_contra hne
        have hpos' := svsWeight_pos_of_lam_pos J (lt_of_le_of_ne hlam (Ne.symm hne)) S
        linarith
      subst hlam0
      rw [← hzero, zero_div, zero_smul, Matrix.mul_zero]
      let X : Matrix (Fin k) (Fin k) ℝ := subMat S J * (subMat S J)ᵀ
      have hXdet : X.det = 0 := by simpa [X, svsWeight_def] using hzero.symm
      let B : Matrix (Fin n) (Fin k) ℝ := (subMat S J)ᵀ * X.adjugate
      have hBTB : Bᵀ * B = 0 := by
        dsimp only [B]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        calc X.adjugateᵀ * subMat S J * ((subMat S J)ᵀ * X.adjugate)
            = X.adjugateᵀ * (X * X.adjugate) := by simp only [X, Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_adjugate, hXdet, zero_smul, Matrix.mul_zero]
      have hB0 : B = 0 := eq_zero_of_transpose_mul_self_eq_zero hBTB
      have hprod0 : Jᵀ * ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + (0 : ℝ) • 1).adjugate *
          batchSelect S) = 0 := by
        simp only [zero_smul, add_zero]
        have hJS : Jᵀ * (batchSelect S)ᵀ = (subMat S J)ᵀ := by
          rw [subMat_def, Matrix.transpose_mul]
        calc Jᵀ * ((batchSelect S)ᵀ * X.adjugate * batchSelect S)
            = (Jᵀ * (batchSelect S)ᵀ) * X.adjugate * batchSelect S := by
                simp only [Matrix.mul_assoc]
          _ = B * batchSelect S := by rw [hJS]
          _ = 0 := by rw [hB0, Matrix.zero_mul]
      rw [hprod0, smul_zero]
    · have hsub : (svsWeight J lam S / svsPartition J k lam) •
          ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv * batchSelect S) =
          (svsPartition J k lam)⁻¹ •
            ((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).adjugate *
              batchSelect S) := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul,
          svsWeight_div_smul_pinv_eq_inv_smul_adjugate hpos, Matrix.mul_smul, Matrix.smul_mul]
      rw [hsub, Matrix.mul_smul]
  simp_rw [hterm, ← Finset.smul_sum, ← Matrix.mul_sum, ← Matrix.mul_smul]
  rw [sum_rowBatch_adjugate_eq_spectral hF lam hk1 hkm, svsPartition_eq_esymm]
  congr 1
  ext a b
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    svsDiagEntry_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> ring

/-- Explicit `3 × 2` matrix of full column rank `2` with all rows nonzero whose `k = 2`, `λ = 0`
squared volume sampling expectation violates the unprojected `m × m` identity on `ker(Jᵀ)`. -/
def errataCounterexampleJ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ 1 then (if j.1 = 0 then 1 else 0) else (if j.1 = 1 then 1 else 0)

/-- Definitional expansion of `errataCounterexampleJ`. -/
theorem errataCounterexampleJ_def :
    errataCounterexampleJ = Matrix.of fun i j ↦
      if i.1 ≤ 1 then (if j.1 = 0 then 1 else 0) else (if j.1 = 1 then 1 else 0) := by rfl

@[simp]
theorem errataCounterexampleJ_apply (i : Fin 3) (j : Fin 2) :
    errataCounterexampleJ i j =
      if i.1 ≤ 1 then (if j.1 = 0 then 1 else 0) else (if j.1 = 1 then 1 else 0) := by rfl

private def finThreeEraseBatchEquiv : Fin 3 ≃ RowBatch 3 2 where
  toFun i := ⟨Finset.univ.erase i, by simp⟩
  invFun S :=
    let compl := (Finset.univ : Finset (Fin 3)) \ S.rows
    have hcard : compl.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.rows), Finset.card_fin, S.card_eq]
    compl.min' (Finset.card_pos.mp (hcard ▸ Nat.one_pos))
  left_inv i := by
    dsimp only
    have hsdiff : (Finset.univ : Finset (Fin 3)) \ Finset.univ.erase i = {i} := by
      ext x
      simp
    simp [hsdiff]
  right_inv S := by
    ext x
    dsimp only
    set compl := (Finset.univ : Finset (Fin 3)) \ S.rows
    have hcard : compl.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.rows), Finset.card_fin, S.card_eq]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have hmin : compl.min' (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) = c := by
      simp [hc]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    change x ≠ compl.min' (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ↔ x ∈ S.rows
    rw [hmin]
    have hmem : ∀ y : Fin 3, y ∈ compl ↔ y = c := fun y ↦ by rw [hc, Finset.mem_singleton]
    have hnot : x ≠ c ↔ x ∉ compl := not_iff_not.mpr (hmem x).symm
    rw [hnot]
    simp [compl]

private lemma batchEmb_finThreeErase_eq {i : Fin 3} (a : Fin 2) :
    batchEmb (finThreeEraseBatchEquiv i) a =
      if i = 0 then (if a = 0 then 1 else 2)
      else if i = 1 then (if a = 0 then 0 else 2)
      else (if a = 0 then 0 else 1) := by
  let S := finThreeEraseBatchEquiv i
  have hmem0 : batchEmb S 0 ∈ S.rows := batchEmb_mem_rows S 0
  have hmem1 : batchEmb S 1 ∈ S.rows := batchEmb_mem_rows S 1
  have hlt : batchEmb S 0 < batchEmb S 1 := by
    rw [batchEmb_apply, batchEmb_apply]
    exact (S.rows.orderEmbOfFin S.card_eq).strictMono (by decide : (0 : Fin 2) < 1)
  have hS0 : batchEmb S 0 ≠ i := by
    intro h
    rw [h] at hmem0
    exact (Finset.mem_erase.mp hmem0).1 rfl
  have hS1 : batchEmb S 1 ≠ i := by
    intro h
    rw [h] at hmem1
    exact (Finset.mem_erase.mp hmem1).1 rfl
  change batchEmb S a = _
  fin_cases i <;> fin_cases a <;>
    simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq] at hS0 hS1 ⊢ <;>
    omega

private lemma subMat_errataCounterexampleJ_erase_zero :
    subMat (finThreeEraseBatchEquiv 0) errataCounterexampleJ = 1 := by
  have hemb0 : batchEmb (finThreeEraseBatchEquiv 0) 0 = 1 := by
    rw [batchEmb_finThreeErase_eq]; decide
  have hemb1 : batchEmb (finThreeEraseBatchEquiv 0) 1 = 2 := by
    rw [batchEmb_finThreeErase_eq]; decide
  ext r c
  fin_cases r <;> fin_cases c <;> simp [subMat_apply, hemb0, hemb1]

private lemma subMat_errataCounterexampleJ_erase_one :
    subMat (finThreeEraseBatchEquiv 1) errataCounterexampleJ = 1 := by
  have hemb0 : batchEmb (finThreeEraseBatchEquiv 1) 0 = 0 := by
    rw [batchEmb_finThreeErase_eq]; decide
  have hemb1 : batchEmb (finThreeEraseBatchEquiv 1) 1 = 2 := by
    rw [batchEmb_finThreeErase_eq]; decide
  ext r c
  fin_cases r <;> fin_cases c <;> simp [subMat_apply, hemb0, hemb1]

private lemma svsWeight_errataCounterexampleJ_erase_two :
    svsWeight errataCounterexampleJ 0 (finThreeEraseBatchEquiv 2) = 0 := by
  have hemb0 : batchEmb (finThreeEraseBatchEquiv 2) 0 = 0 := by
    rw [batchEmb_finThreeErase_eq]; decide
  have hemb1 : batchEmb (finThreeEraseBatchEquiv 2) 1 = 1 := by
    rw [batchEmb_finThreeErase_eq]; decide
  rw [svsWeight_def, zero_smul, add_zero, Matrix.det_fin_two]
  simp [Matrix.mul_apply, subMat_apply, hemb0, hemb1]

/-- Genuine-carrier witness at `λ = 0`, `m = 3`, `n = 2`, `k = 2`: `errataCounterexampleJ` has full
column rank `2`, every row nonzero, and `svsPartition errataCounterexampleJ 2 0 = 2 > 0`, yet
`(expectedWeight ...).trace = 2` while `(F.U * diagonal (svsDiagEntry ...) * F.Uᵀ).trace = 3` for
every full SVD `F` of `errataCounterexampleJ`. -/
theorem not_expectedWeight_svsPMF_eq_fullSVD_lam_zero :
    errataCounterexampleJ.rank = 2 ∧
      (∀ i : Fin 3, (fun j : Fin 2 ↦ errataCounterexampleJ i j) ≠ 0) ∧
      ∃ hpart : 0 < svsPartition errataCounterexampleJ 2 0,
        svsPartition errataCounterexampleJ 2 0 = 2 ∧
        (expectedWeight (svsPMF errataCounterexampleJ 2 0 le_rfl hpart)
          errataCounterexampleJ 0).trace = 2 ∧
        ∀ F : Matrix.FullSVD 3 2, F.IsFullSVD errataCounterexampleJ →
          (F.U * Matrix.diagonal (svsDiagEntry errataCounterexampleJ 0 2) * F.Uᵀ).trace = 3 ∧
          expectedWeight (svsPMF errataCounterexampleJ 2 0 le_rfl hpart)
            errataCounterexampleJ 0 ≠
            F.U * Matrix.diagonal (svsDiagEntry errataCounterexampleJ 0 2) * F.Uᵀ := by
  have hrank : errataCounterexampleJ.rank = 2 := by
    have hle : errataCounterexampleJ.rank ≤ 2 := errataCounterexampleJ.rank_le_width
    have hsub := subMat_errataCounterexampleJ_erase_one
    rw [subMat_def] at hsub
    have hge : 2 ≤ errataCounterexampleJ.rank := by
      calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := Matrix.rank_one.symm
        _ = (batchSelect (finThreeEraseBatchEquiv 1) * errataCounterexampleJ).rank := by rw [hsub]
        _ ≤ errataCounterexampleJ.rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hrows : ∀ i : Fin 3, (fun j : Fin 2 ↦ errataCounterexampleJ i j) ≠ 0 := by
    intro i h0
    fin_cases i
    · have := congrFun h0 0; simp at this
    · have := congrFun h0 0; simp at this
    · have := congrFun h0 1; simp at this
  have hw0 : svsWeight errataCounterexampleJ 0 (finThreeEraseBatchEquiv 0) = 1 := by
    rw [svsWeight_def, subMat_errataCounterexampleJ_erase_zero]
    simp
  have hw1 : svsWeight errataCounterexampleJ 0 (finThreeEraseBatchEquiv 1) = 1 := by
    rw [svsWeight_def, subMat_errataCounterexampleJ_erase_one]
    simp
  have hw2 := svsWeight_errataCounterexampleJ_erase_two
  have hpart_eq : svsPartition errataCounterexampleJ 2 0 = 2 := by
    rw [svsPartition_def, ← Fintype.sum_equiv finThreeEraseBatchEquiv _ _ (fun _ ↦ rfl),
      Fin.sum_univ_three, hw0, hw1, hw2]
    norm_num
  have hpart : 0 < svsPartition errataCounterexampleJ 2 0 := by linarith
  have htr_lhs :
      (expectedWeight (svsPMF errataCounterexampleJ 2 0 le_rfl hpart)
        errataCounterexampleJ 0).trace = 2 := by
    rw [expectedWeight_eq_sum, Matrix.trace_sum,
      ← Fintype.sum_equiv finThreeEraseBatchEquiv _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    have htr_term : ∀ S : RowBatch 3 2,
        ((batchSelect S)ᵀ * (subMat S errataCounterexampleJ *
          (subMat S errataCounterexampleJ)ᵀ + (0 : ℝ) • 1).pinv * batchSelect S).trace =
        (subMat S errataCounterexampleJ * (subMat S errataCounterexampleJ)ᵀ).pinv.trace := by
      intro S
      simp only [zero_smul, add_zero]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, batchSelect_mul_transpose_self, Matrix.one_mul]
    simp_rw [Matrix.trace_smul, toReal_svsPMF_apply, smul_eq_mul, htr_term]
    rw [hpart_eq, hw0, hw1, hw2, subMat_errataCounterexampleJ_erase_zero,
      subMat_errataCounterexampleJ_erase_one]
    simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.pinv_one, Matrix.trace_one,
      Fintype.card_fin]
    norm_num
  refine ⟨hrank, hrows, hpart, hpart_eq, htr_lhs, fun F hF ↦ ?_⟩
  have hUTU : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hF.1
  have htr_J : (errataCounterexampleJ * errataCounterexampleJᵀ +
      (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 := by
    simp only [zero_smul, add_zero, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, errataCounterexampleJ_apply]
    norm_num
  have hsum_q : ∑ i : Fin 3, svsOrderedEigenvalues errataCounterexampleJ 0 i = 3 := by
    rw [sum_svsOrderedEigenvalues_eq_trace, htr_J]
  have hes2 :
      (Finset.univ.val.map (svsOrderedEigenvalues errataCounterexampleJ 0)).esymm 2 = 2 := by
    rw [← svsPartition_eq_esymm, hpart_eq]
  have htr_rhs : (F.U * Matrix.diagonal (svsDiagEntry errataCounterexampleJ 0 2) * F.Uᵀ).trace =
      3 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUTU, Matrix.one_mul, Matrix.trace_diagonal]
    simp_rw [svsDiagEntry_apply, hes2]
    have hsub1 : (2 - 1 : ℕ) = 1 := rfl
    simp_rw [hsub1, ← Finset.sum_div]
    have hnum : (∑ i : Fin 3,
        ((Finset.univ.erase i).val.map
          (svsOrderedEigenvalues errataCounterexampleJ 0)).esymm 1) =
        2 * ∑ i : Fin 3, svsOrderedEigenvalues errataCounterexampleJ 0 i := by
      simp_rw [Multiset.esymm_one, ← Finset.sum_eq_multiset_sum]
      have her0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      have her1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      have her2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [Fin.sum_univ_three, Fin.sum_univ_three, her0, her1, her2]
      simp only [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
        Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
        Finset.sum_singleton]
      ring
    rw [hnum, hsum_q]
    norm_num
  refine ⟨htr_rhs, fun heq ↦ ?_⟩
  have := congrArg Matrix.trace heq
  linarith

/-! ### 2. Compact-SVD Formulas, Effective Preconditioner Bounds, and Lemma 4.1 -/

/-- Compact-SVD formula `Jᵀ * expectedWeight = D.V * diagonal (D.s * d) * D.Uᵀ` under `svsPMF` for
any `0 ≤ lam`. -/
theorem transpose_mul_expectedWeight_svsPMF_eq_compactSVD {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n J.rank}
    (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) :
    Jᵀ * expectedWeight (svsPMF J k lam hlam hpart) J lam =
      D.V * Matrix.diagonal (fun i ↦ D.s i * svsCompactDiagEntry J lam k i) * D.Uᵀ := by
  obtain ⟨F, hF, hUext, _, _⟩ := hD.exists_fullSVD
  have hFTF : F.Uᵀ * F.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hF.1
  rw [transpose_mul_expectedWeight_svsPMF_eq_fullSVD hF hk1 hlam hpart]
  have hJT : Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
    conv_lhs => rw [hD.eq_eval]
    rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  have hblock : D.Uᵀ * (F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ) =
      Matrix.diagonal (svsCompactDiagEntry J lam k) * D.Uᵀ := by
    have hUTF : ∀ (r : Fin J.rank) (a : Fin m),
        (D.Uᵀ * F.U) r a = if r.1 = a.1 then 1 else 0 := by
      intro r a
      let r' : Fin m := ⟨r.1, lt_of_lt_of_le r.2 J.rank_le_height⟩
      have hentry := congrFun (congrFun hFTF r') a
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry ⊢
      have hcol : ∀ i : Fin m, D.U i r = F.U i r' :=
        fun i ↦ (hUext i r (lt_of_lt_of_le r.2 J.rank_le_height)).symm
      simp_rw [hcol]
      have heq_iff : r' = a ↔ r.1 = a.1 := Fin.ext_iff
      simpa only [heq_iff] using hentry
    have hstep1 : D.Uᵀ * (F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ) =
        ((D.Uᵀ * F.U) * Matrix.diagonal (svsDiagEntry J lam k)) * F.Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hstep1]
    ext r j
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.transpose_apply]
    let r' : Fin m := ⟨r.1, lt_of_lt_of_le r.2 J.rank_le_height⟩
    rw [Finset.sum_eq_single r']
    · rw [Matrix.mul_diagonal, hUTF r r', ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
        Matrix.transpose_apply, hUext j r (lt_of_lt_of_le r.2 J.rank_le_height),
        svsCompactDiagEntry_apply, mul_comm]
    · intro a _ ha
      have hne : r.1 ≠ a.1 := fun h ↦ ha (Fin.ext h.symm)
      rw [Matrix.mul_diagonal, hUTF r a, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul,
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ r') h
  rw [hJT]
  calc D.V * Matrix.diagonal D.s * D.Uᵀ *
        (F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ)
      = D.V * Matrix.diagonal D.s *
          (D.Uᵀ * (F.U * Matrix.diagonal (svsDiagEntry J lam k) * F.Uᵀ)) := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal (svsCompactDiagEntry J lam k)) * D.Uᵀ := by
          rw [hblock]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i * svsCompactDiagEntry J lam k i) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

/-- Compact-SVD spectral decomposition `expectedProj = D.V * diagonal (D.s ^ 2 * d) * D.Vᵀ` under
`svsPMF` for any `0 ≤ lam`. -/
theorem expectedProj_svsPMF_eq_compactSVD {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    expectedProj (svsPMF J k lam hlam hpart) J lam =
      D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  rw [expectedProj_eq_transpose_mul_expectedWeight_mul,
    transpose_mul_expectedWeight_svsPMF_eq_compactSVD hD hk1 hlam hpart]
  conv_lhs =>
    arg 2
    rw [hD.eq_eval]
  rw [Matrix.CompactSVD.eval_def]
  calc (D.V * Matrix.diagonal (fun i ↦ D.s i * svsCompactDiagEntry J lam k i) * D.Uᵀ) *
        (D.U * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * Matrix.diagonal (fun i ↦ D.s i * svsCompactDiagEntry J lam k i) * (D.Uᵀ * D.U) *
          Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal (fun i ↦ D.s i * svsCompactDiagEntry J lam k i) *
          Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hfn : (fun i ↦ (D.s i * svsCompactDiagEntry J lam k i) * D.s i) =
              fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i := funext fun i ↦ by ring
          rw [hfn]

/-- Compact-SVD spectral decomposition `sngPrecond = D.V * diagonal d * D.Vᵀ` of the effective SNG
preconditioner under `svsPMF` for any `0 ≤ lam`. -/
theorem sngPrecond_svsPMF_eq_compactSVD {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    sngPrecond (svsPMF J k lam hlam hpart) J lam =
      D.V * Matrix.diagonal (svsCompactDiagEntry J lam k) * D.Vᵀ := by
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  rw [sngPrecond_def, hD.posSemidefRpow_half_pinv_transpose_mul_self,
    expectedProj_svsPMF_eq_compactSVD hD hk1 hlam hpart]
  calc (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ) *
        (D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * D.Vᵀ) *
        (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ)
      = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Vᵀ * D.V) *
          Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) * (D.Vᵀ * D.V) *
          Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) *
          Matrix.diagonal (fun i ↦ D.s i ^ 2 * svsCompactDiagEntry J lam k i) *
          Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) * D.Vᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (svsCompactDiagEntry J lam k) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          have hfn : (fun i ↦ (D.s i)⁻¹ * (D.s i ^ 2 * svsCompactDiagEntry J lam k i) *
              (D.s i)⁻¹) = svsCompactDiagEntry J lam k := funext fun i ↦ by
            have hs_ne : D.s i ≠ 0 := (hD.s_pos i).ne'
            field_simp [hs_ne]
          rw [hfn]

/-- Lower bound `1 / (J * Jᵀ + lam • 1).trace ≤ svsDiagEntry J lam k i` for `1 ≤ k` and
`0 ≤ lam`. -/
theorem svsDiagEntry_ge_inv_trace {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (i : Fin m) :
    1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤ svsDiagEntry J lam k i := by
  have hes : 0 < (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k := by
    rwa [← svsPartition_eq_esymm]
  rw [← sum_svsOrderedEigenvalues_eq_trace, svsDiagEntry_apply]
  exact Matrix.esymm_erase_div_esymm_ge_inv_sum (svsOrderedEigenvalues_nonneg J hlam) hk1 hes i

/-- Lower bound `1 / (J * Jᵀ + lam • 1).trace ≤ svsCompactDiagEntry J lam k i` for `1 ≤ k` and
`0 ≤ lam`. -/
theorem svsCompactDiagEntry_ge_inv_trace {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (i : Fin J.rank) :
    1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤
      svsCompactDiagEntry J lam k i :=
  svsDiagEntry_ge_inv_trace hk1 hlam hpart ⟨i.1, lt_of_lt_of_le i.2 J.rank_le_height⟩

/-- Strict positivity of `(J * Jᵀ + lam • 1).trace` whenever `1 ≤ k`, `0 ≤ lam`, and
`0 < svsPartition J k lam`. -/
theorem trace_mul_transpose_add_smul_pos_of_svsPartition_pos {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) :
    0 < (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace := by
  rw [← sum_svsOrderedEigenvalues_eq_trace]
  by_contra hle
  push Not at hle
  have hzero : ∀ i : Fin m, svsOrderedEigenvalues J lam i = 0 := fun i ↦
    le_antisymm ((Finset.single_le_sum (fun j _ ↦ svsOrderedEigenvalues_nonneg J hlam j)
      (Finset.mem_univ i)).trans hle) (svsOrderedEigenvalues_nonneg J hlam i)
  have hes : 0 < (Finset.univ.val.map (svsOrderedEigenvalues J lam)).esymm k := by
    rwa [← svsPartition_eq_esymm]
  rw [Finset.esymm_map_val] at hes
  have hes0 : (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∏ j ∈ S, svsOrderedEigenvalues J lam j) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨j, hj⟩ := Finset.card_pos.mp ((Finset.mem_powersetCard.mp hS).2 ▸ hk1)
    exact Finset.prod_eq_zero hj (hzero j)
  linarith

/-- Strict positivity of every compact diagonal entry `svsCompactDiagEntry J lam k i` for `1 ≤ k`,
`0 ≤ lam`, and `0 < svsPartition J k lam`. -/
theorem svsCompactDiagEntry_pos {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) (i : Fin J.rank) :
    0 < svsCompactDiagEntry J lam k i :=
  lt_of_lt_of_le
    (one_div_pos.mpr (trace_mul_transpose_add_smul_pos_of_svsPartition_pos hk1 hlam hpart))
    (svsCompactDiagEntry_ge_inv_trace hk1 hlam hpart i)

/-- Upper bound `svsDiagEntry J lam k i ≤ 1 / lam` when `1 ≤ k` and `0 < lam`. -/
theorem svsDiagEntry_le_inv_lam {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (hk1 : 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin m) :
    svsDiagEntry J lam k i ≤ 1 / lam := by
  have hqi : 0 < svsOrderedEigenvalues J lam i :=
    lt_of_lt_of_le hlam (le_svsOrderedEigenvalues J lam i)
  exact (Matrix.esymm_erase_div_esymm_le_inv (svsOrderedEigenvalues_nonneg J hlam.le) hk1 hqi).trans
    (one_div_le_one_div_of_le hlam (le_svsOrderedEigenvalues J lam i))

/-- Upper bound `svsCompactDiagEntry J lam k i ≤ 1 / lam` when `1 ≤ k` and `0 < lam`. -/
theorem svsCompactDiagEntry_le_inv_lam {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (hk1 : 1 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin J.rank) :
    svsCompactDiagEntry J lam k i ≤ 1 / lam :=
  svsDiagEntry_le_inv_lam J hk1 hlam ⟨i.1, lt_of_lt_of_le i.2 J.rank_le_height⟩

private lemma inner_diagonal_self {r : ℕ} (d : Fin r → ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    ⟪u, (Matrix.diagonal d).toEuclideanLin u⟫_ℝ = ∑ i : Fin r, d i * u.ofLp i ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.diagonal d *ᵥ u.ofLp) i * u.ofLp i = d i * u.ofLp i ^ 2
  rw [Matrix.mulVec_diagonal]
  ring

/-- Minimum-eigenvalue lower bound `1 / Tr(J * Jᵀ + lam • 1) ≤ λ_min(diagonal d)` for the compact
diagonal matrix `D = diagonal (svsCompactDiagEntry J lam k)` when `0 < J.rank`. -/
theorem minEigenvalue_diagonal_svsCompactDiagEntry_ge_inv_trace {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hrank : 0 < J.rank) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    have : Nonempty (Fin J.rank) := Fin.pos_iff_nonempty.mp hrank
    1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace ≤
      (Matrix.isHermitian_diagonal (svsCompactDiagEntry J lam k)).minEigenvalue := by
  intro _
  let hH := Matrix.isHermitian_diagonal (svsCompactDiagEntry J lam k)
  obtain ⟨a, ha⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let u : EuclideanSpace ℝ (Fin J.rank) := hH.eigenvectorBasis a
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one a
  have heig : (Matrix.diagonal (svsCompactDiagEntry J lam k)).toEuclideanLin u =
      hH.eigenvalues a • u := by
    ext i
    simpa [u, Matrix.toEuclideanLin] using congrFun (hH.mulVec_eigenvectorBasis a) i
  have hquad : ⟪u, (Matrix.diagonal (svsCompactDiagEntry J lam k)).toEuclideanLin u⟫_ℝ =
      hH.minEigenvalue := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, ha]
  have hsum_u : ∑ i : Fin J.rank, u.ofLp i ^ 2 = 1 := by
    have hns := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow] at hns
    simpa [Real.norm_eq_abs, sq_abs] using hns.symm
  rw [← hquad, inner_diagonal_self]
  calc 1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace
      = (1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace) *
          ∑ i : Fin J.rank, u.ofLp i ^ 2 := by rw [hsum_u, mul_one]
    _ = ∑ i : Fin J.rank,
          (1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace) * u.ofLp i ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin J.rank, svsCompactDiagEntry J lam k i * u.ofLp i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (svsCompactDiagEntry_ge_inv_trace hk1 hlam hpart i)
            (sq_nonneg _)

/-- Maximum-eigenvalue upper bound `λ_max(diagonal d) ≤ 1 / lam` for the compact diagonal matrix
`D = diagonal (svsCompactDiagEntry J lam k)` when `0 < J.rank` and `0 < lam`. -/
theorem maxEigenvalue_diagonal_svsCompactDiagEntry_le_inv_lam {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hrank : 0 < J.rank) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) :
    have : Nonempty (Fin J.rank) := Fin.pos_iff_nonempty.mp hrank
    (Matrix.isHermitian_diagonal (svsCompactDiagEntry J lam k)).maxEigenvalue ≤ 1 / lam := by
  intro _
  let hH := Matrix.isHermitian_diagonal (svsCompactDiagEntry J lam k)
  obtain ⟨a, ha⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : EuclideanSpace ℝ (Fin J.rank) := hH.eigenvectorBasis a
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one a
  have heig : (Matrix.diagonal (svsCompactDiagEntry J lam k)).toEuclideanLin u =
      hH.eigenvalues a • u := by
    ext i
    simpa [u, Matrix.toEuclideanLin] using congrFun (hH.mulVec_eigenvectorBasis a) i
  have hquad : ⟪u, (Matrix.diagonal (svsCompactDiagEntry J lam k)).toEuclideanLin u⟫_ℝ =
      hH.maxEigenvalue := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, ha]
  have hsum_u : ∑ i : Fin J.rank, u.ofLp i ^ 2 = 1 := by
    have hns := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow] at hns
    simpa [Real.norm_eq_abs, sq_abs] using hns.symm
  rw [← hquad, inner_diagonal_self]
  calc ∑ i : Fin J.rank, svsCompactDiagEntry J lam k i * u.ofLp i ^ 2
      ≤ ∑ i : Fin J.rank, (1 / lam) * u.ofLp i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (svsCompactDiagEntry_le_inv_lam J hk1 hlam i) (sq_nonneg _)
    _ = (1 / lam) * ∑ i : Fin J.rank, u.ofLp i ^ 2 := by rw [Finset.mul_sum]
    _ = 1 / lam := by rw [hsum_u, mul_one]

/-- Rayleigh lower bound `(1 / Tr(J * Jᵀ + lam • 1)) * ‖x‖² ≤ ⟪x, sngPrecond x⟫` for any
`x ∈ range(Jᵀ)` under `svsPMF`. -/
theorem inv_trace_mul_norm_sq_le_inner_sngPrecond_svsPMF {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    (1 / (J * Jᵀ + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).trace) * ‖x‖ ^ 2 ≤
      ⟪x, (sngPrecond (svsPMF J k lam hlam hpart) J lam).toEuclideanLin x⟫_ℝ := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hnorm : ‖D.Vᵀ.toEuclideanLin x‖ = ‖x‖ :=
    (hD.mul_transpose_V_toEuclideanLin_of_mem_range hx).2
  rw [sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart, Matrix.toLpLin_mul_same,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    ← inner_toEuclideanLin_transpose_left D.V, inner_diagonal_self, ← hnorm,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (svsCompactDiagEntry_ge_inv_trace hk1 hlam hpart i)
    (sq_nonneg _)

/-- Operator-norm bound `‖(sngPrecond ...).toEuclideanLin x‖ ≤ (1 / lam) * ‖x‖` under `svsPMF`
when `1 ≤ k` and `0 < lam`. -/
theorem norm_sngPrecond_svsPMF_toEuclideanLin_le_inv_lam {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (hpart : 0 < svsPartition J k lam) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(sngPrecond (svsPMF J k lam hlam.le hpart) J lam).toEuclideanLin x‖ ≤ (1 / lam) * ‖x‖ := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  let y : EuclideanSpace ℝ (Fin J.rank) :=
    (Matrix.diagonal (svsCompactDiagEntry J lam k)).toEuclideanLin (D.Vᵀ.toEuclideanLin x)
  have hnorm_Vy : ‖D.V.toEuclideanLin y‖ = ‖y‖ := by
    have hsq : ‖D.V.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        hV, Matrix.toLpLin_one, LinearMap.id_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hVTx_le : ‖D.Vᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hpsd : (1 - D.V * D.Vᵀ).PosSemidef := by
      have hidem : (1 - D.V * D.Vᵀ) * (1 - D.V * D.Vᵀ)ᴴ = 1 - D.V * D.Vᵀ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
          Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc (1 - D.V * D.Vᵀ) * (1 - D.V * D.Vᵀ)
            = 1 - D.V * D.Vᵀ - D.V * D.Vᵀ + (D.V * D.Vᵀ) * (D.V * D.Vᵀ) := by noncomm_ring
          _ = 1 - D.V * D.Vᵀ - D.V * D.Vᵀ + D.V * (D.Vᵀ * D.V) * D.Vᵀ := by
              simp only [Matrix.mul_assoc]
          _ = 1 - D.V * D.Vᵀ := by
              rw [hV, Matrix.mul_one]
              abel
      rw [← hidem]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hq := matSeminormSq_nonneg hpsd x
    rw [matSeminormSq_def, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_sub_right, real_inner_self_eq_norm_sq, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      ← inner_toEuclideanLin_transpose_left, real_inner_self_eq_norm_sq] at hq
    linarith
  have hy_le : ‖y‖ ^ 2 ≤ ((1 / lam) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin J.rank, ‖y.ofLp i‖ ^ 2
        = ∑ i : Fin J.rank,
            (svsCompactDiagEntry J lam k i) ^ 2 * ‖(D.Vᵀ.toEuclideanLin x).ofLp i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ‖(Matrix.diagonal (svsCompactDiagEntry J lam k) *ᵥ
              (D.Vᵀ.toEuclideanLin x).ofLp) i‖ ^ 2 = _
            rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin J.rank, (1 / lam) ^ 2 * ‖(D.Vᵀ.toEuclideanLin x).ofLp i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (svsCompactDiagEntry_pos hk1 hlam.le hpart i).le
              (svsCompactDiagEntry_le_inv_lam J hk1 hlam i) 2
      _ = (1 / lam) ^ 2 * ‖D.Vᵀ.toEuclideanLin x‖ ^ 2 := by
            rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
      _ ≤ (1 / lam) ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hVTx_le (sq_nonneg _)
      _ = ((1 / lam) * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
  rw [sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam.le hpart, Matrix.toLpLin_mul_same,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply]
  change ‖D.V.toEuclideanLin y‖ ≤ (1 / lam) * ‖x‖
  rw [hnorm_Vy]
  exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (one_div_nonneg.mpr hlam.le) (norm_nonneg x))).mp
    hy_le

/-- Moore–Penrose pseudoinverse `(sngPrecond ...).pinv = D.V * diagonal (d⁻¹) * D.Vᵀ` under
`svsPMF` for any `0 ≤ lam`. -/
theorem pinv_sngPrecond_svsPMF_eq_compactSVD {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv =
      D.V * Matrix.diagonal (fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹) * D.Vᵀ := by
  rw [sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart]
  exact pinv_orthCols_diagonal hD.V_transpose_mul_V
    fun i ↦ (svsCompactDiagEntry_pos hk1 hlam hpart i).ne'

/-- Projector identity `(sngPrecond ...).pinv * sngPrecond ... = D.V * D.Vᵀ` under `svsPMF`. -/
theorem pinv_sngPrecond_mul_sngPrecond_eq_compactSVD {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n J.rank} (hD : IsRankCompactSVD D J) (hk1 : 1 ≤ k) {lam : ℝ}
    (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv *
        sngPrecond (svsPMF J k lam hlam hpart) J lam =
      D.V * D.Vᵀ := by
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  rw [pinv_sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart,
    sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart]
  calc (D.V * Matrix.diagonal (fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹) * D.Vᵀ) *
        (D.V * Matrix.diagonal (svsCompactDiagEntry J lam k) * D.Vᵀ)
      = D.V * Matrix.diagonal (fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹) * (D.Vᵀ * D.V) *
          Matrix.diagonal (svsCompactDiagEntry J lam k) * D.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal (fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹) *
          Matrix.diagonal (svsCompactDiagEntry J lam k)) * D.Vᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ (svsCompactDiagEntry J lam k i)⁻¹ * svsCompactDiagEntry J lam k i) =
              fun _ ↦ (1 : ℝ) :=
            funext fun i ↦ inv_mul_cancel₀ (svsCompactDiagEntry_pos hk1 hlam hpart i).ne'
          rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- Cancellation `(sngPrecond ...).pinv * sngPrecond ... * Jᵀ = Jᵀ` on `range(Jᵀ)` under
`svsPMF`. -/
theorem pinv_sngPrecond_mul_sngPrecond_mul_transpose {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv *
        sngPrecond (svsPMF J k lam hlam hpart) J lam * Jᵀ = Jᵀ := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hJT : Jᵀ = D.V * (Matrix.diagonal D.s * D.Uᵀ) := by
    conv_lhs => rw [hD.eq_eval]
    rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
  rw [pinv_sngPrecond_mul_sngPrecond_eq_compactSVD hD hk1 hlam hpart, hJT]
  calc D.V * D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))
      = D.V * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * D.Uᵀ) := by
          rw [hV, Matrix.mul_one, Matrix.mul_assoc]

/-- Strict positivity of the seminorm `matSeminormSq (sngPrecond ...).pinv x` for nonzero vectors
`x ∈ range(Jᵀ)`. -/
theorem matSeminormSq_pinv_sngPrecond_pos_of_mem_range {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Jᵀ.toEuclideanLin) (hx0 : x ≠ 0) :
    0 < matSeminormSq (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv x := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hnorm : ‖D.Vᵀ.toEuclideanLin x‖ = ‖x‖ :=
    (hD.mul_transpose_V_toEuclideanLin_of_mem_range hx).2
  have hVTx_ne : D.Vᵀ.toEuclideanLin x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact hx0 (norm_eq_zero.mp hnorm.symm)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin J.rank, (D.Vᵀ.toEuclideanLin x).ofLp i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hVTx_ne (WithLp.ofLp_injective 2 (funext hall))
  rw [matSeminormSq_def, pinv_sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart,
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    ← inner_toEuclideanLin_transpose_left D.V, inner_diagonal_self]
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (inv_nonneg.mpr (svsCompactDiagEntry_pos hk1 hlam hpart i).le)
      (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀,
      mul_pos (inv_pos.mpr (svsCompactDiagEntry_pos hk1 hlam hpart i₀)) (sq_pos_of_ne_zero hi₀)⟩

/-- Commutation-like factorization `Jᵀ * expectedWeight = sngPrecond * Jᵀ` under `svsPMF` for any
`0 ≤ lam`. -/
theorem transpose_mul_expectedWeight_svsPMF_eq_sngPrecond_mul_transpose {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) :
    Jᵀ * expectedWeight (svsPMF J k lam hlam hpart) J lam =
      sngPrecond (svsPMF J k lam hlam hpart) J lam * Jᵀ := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hJT : Jᵀ = D.V * (Matrix.diagonal D.s * D.Uᵀ) := by
    conv_lhs => rw [hD.eq_eval]
    rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
  rw [transpose_mul_expectedWeight_svsPMF_eq_compactSVD hD hk1 hlam hpart,
    sngPrecond_svsPMF_eq_compactSVD hD hk1 hlam hpart, hJT]
  symm
  calc (D.V * Matrix.diagonal (svsCompactDiagEntry J lam k) * D.Vᵀ) *
        (D.V * (Matrix.diagonal D.s * D.Uᵀ))
      = D.V * Matrix.diagonal (svsCompactDiagEntry J lam k) * (D.Vᵀ * D.V) *
          Matrix.diagonal D.s * D.Uᵀ := by simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal (svsCompactDiagEntry J lam k) * Matrix.diagonal D.s) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i * svsCompactDiagEntry J lam k i) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hfn : (fun i ↦ svsCompactDiagEntry J lam k i * D.s i) =
              fun i ↦ D.s i * svsCompactDiagEntry J lam k i := funext fun i ↦ mul_comm _ _
          rw [hfn]

/-- Under squared volume sampling (`1 ≤ k`, `0 ≤ lam`), the expected SNG search direction equals
the preconditioned exact gradient `(sngPrecond ... * Jᵀ) r` without mini-batch decoupling. -/
theorem integral_svsPMF_regPinv_subVec_eq {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam)
    (r : EuclideanSpace ℝ (Fin m)) :
    ∫ S, (regPinv (subMat S J) lam).toEuclideanLin (subVec S r)
        ∂(svsPMF J k lam hlam hpart).toMeasure =
      (sngPrecond (svsPMF J k lam hlam hpart) J lam * Jᵀ).toEuclideanLin r := by
  rw [integral_regPinv_subVec_eq,
    transpose_mul_expectedWeight_svsPMF_eq_sngPrecond_mul_transpose hk1 hlam hpart]

/-- Matrix form `E_S[J_S^{+(λ)} I_S] = sngPrecond ... * Jᵀ` of the expected SNG operator under
`svsPMF`. -/
theorem integral_svsPMF_regPinv_mul_batchSelect_eq {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    ∫ S, regPinv (subMat S J) lam * batchSelect S ∂(svsPMF J k lam hlam hpart).toMeasure =
      sngPrecond (svsPMF J k lam hlam hpart) J lam * Jᵀ := by
  rw [← transpose_mul_expectedWeight_svsPMF_eq_sngPrecond_mul_transpose hk1 hlam hpart,
    integral_rowBatch_eq_sum, expectedWeight_eq_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.mul_smul]
  congr 1
  simp only [regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]

end Papers.arxiv_2508_21022
end
