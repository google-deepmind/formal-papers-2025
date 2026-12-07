module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Mina, Lindsey Marinello, John
   Christian, "Remarks on stochastic cloning and delayed-state filtering", arXiv:2508.21260
   (v2), https://arxiv.org/abs/2508.21260v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21260.Equivalence
public import Papers.arxiv_2508_21260.Sparse
public import Papers.arxiv_2508_21260.Complexity

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Exact Repairs

Standing-hypothesis counterexamples and structural verifications for every source discrepancy in
`arXiv:2508.21260v2`, proved strictly under standard Lean axioms:

1. **Section 11 Appendix (`sections/11_appendix.tex:102,108,123,132,148,153`)**:
   `appendix_transpose_counterexample_fin_two` exhibits coupled positive-definite `(P₀, Q, R)` and
   invertible `(Φ, Φinv)` refuting both `\mathcal{H}_k P_k^- - \mathcal{N}_k = \mathcal{M}_k^\top`
   and `P_k^+ = P_k^- - \mathcal{K}_k^\rightarrow \mathcal{M}_k^\top` (the un-transposed `fwdM`
   form holds and is symmetric, whereas `P_k^- - \mathcal{K}_k^\rightarrow \mathcal{M}_k^\top` is
   not even symmetric).
2. **Section 8 Sparse Prior-State Reduction (`sections/8_fewerClonedStates.tex:20,39,46,68`)**:
   - Line 39 (`P_j^{(:, \ell)} := \Pi_\ell P_j^+ \in \mathbb{R}^{n \times \ell}`):
     `vecCov_cross_sparseProj` and `sparseColCov_eq_transpose_proj_mul` prove that the true
     cross-covariance is `P_j^+ \Pi_\ell^\top` (`sparseColCov`) of size `n × \ell`, matching the
     transpose of `\Pi_\ell P_j^+` (`\ell × n`) when `P_j^+` is symmetric (`\ell < n` gives
     distinct row/column counts), and `sparseColCov_proj_mul_ne` exhibits a symmetric PSD witness
     where naive `(proj * Pprev)` disagrees entrywise with `sparseColCov proj Pprev` even for
     `ℓ = n = 2` (for general `proj`).
   - Line 46 (`\bar{H}_{a,k} \in \mathbb{R}^{m \times \ell}`): `sparseScAugMeasMat_col_card` proves
     the column index cardinality is `ℓ + n` (`ℓ < ℓ + n` for `1 ≤ n`).
   - Lines 20, 68 ("last `n - \ell` rows"): `sparse_row_vs_col_filter_counterexample_fin_two` proves
     on coupled PD `Fin 2` filters (`ℓ = 1, n = 2`) that right-factorization through `sparseProj`
     (vanishing last column) preserves all three filter updates even with nonzero last row, whereas
     a vanishing last row neither factors through `sparseProj` nor preserves `fwdCovUpdate`.
3. **Section 9 Tables 1 and 2 (`sections/9_computationsMemory.tex:166,170,271-273`)**:
   `table1_scCovAdds_lt_printed`, `table1_scTotalFlops_lt_printed`, and
   `table2_printedScTotalMem_lt_exact` verify the exact `-n^2` Table 1 discrepancy (`-3 n^2 + n`
   vs `-2 n^2 + n`) and the omitted `+ 1` (`\scTotmemThree`) in Table 2.
-/

public section

namespace Papers.arxiv_2508_21260

open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Section 11 Appendix Transpose Discrepancy (`\mathcal{M}_k^\top` vs `\mathcal{M}_k`) -/

section AppendixTransposeErratum

private def errCov₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private def errUpperOne : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def errUpperOneInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1

private def errHcur : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1

private lemma isSymm_errCov₂ : errCov₂.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errCov₂]

private lemma posDef_errCov₂ : errCov₂.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isSymm_errCov₂, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ errCov₂ *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, errCov₂,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Standing-hypothesis `Fin 2` counterexample to the transposed Appendix identities in
`sections/11_appendix.tex:102,108,123,132,148,153`: with coupled positive-definite `(P₀, Q, R)`
and invertible `(Φ, Φinv)` (`Φinv * Φ = 1`), neither `bwdH * Ppred - bwdN = fwdMᵀ` nor
`bwdCovUpdate = Ppred - fwdGain * fwdMᵀ` holds (the latter is not even symmetric), while the
un-transposed `fwdM` identities hold identically. -/
theorem appendix_transpose_counterexample_fin_two :
    ∃ (P₀ Q R Φ Φinv Hprev Hcur : Matrix (Fin 2) (Fin 2) ℝ),
      P₀.PosDef ∧ P₀.IsSymm ∧ P₀ 0 1 ≠ 0 ∧
      Q.PosDef ∧ Q.IsSymm ∧ Q 0 1 ≠ 0 ∧
      R.PosDef ∧ R.IsSymm ∧ R 0 1 ≠ 0 ∧
      Φinv * Φ = 1 ∧ Φ * Φinv = 1 ∧ Φ ≠ 1 ∧ Φ 0 1 ≠ 0 ∧
      Hprev ≠ 0 ∧ Hcur ≠ 0 ∧
      (let S := procNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) Q
       let Ppred := predCov Φ S P₀
       bwdH Hprev Hcur Φinv * Ppred - bwdN Hprev Φinv S ≠
         (fwdM Hprev Hcur Φ P₀ Ppred)ᵀ ∧
       bwdCovUpdate Hprev Hcur R Φinv S Ppred ≠
         Ppred - fwdGain Hprev Hcur R Φ P₀ Ppred * (fwdM Hprev Hcur Φ P₀ Ppred)ᵀ ∧
       ¬ (Ppred - fwdGain Hprev Hcur R Φ P₀ Ppred *
           (fwdM Hprev Hcur Φ P₀ Ppred)ᵀ).IsSymm ∧
       bwdH Hprev Hcur Φinv * Ppred - bwdN Hprev Φinv S =
         fwdM Hprev Hcur Φ P₀ Ppred ∧
       bwdCovUpdate Hprev Hcur R Φinv S Ppred =
         Ppred - fwdGain Hprev Hcur R Φ P₀ Ppred * fwdM Hprev Hcur Φ P₀ Ppred) := by
  let S := procNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) errCov₂
  let Ppred := predCov errUpperOne S errCov₂
  let M := fwdM errUpperOne errHcur errUpperOne errCov₂ Ppred
  let L := fwdL errUpperOne errHcur errCov₂ errUpperOne errCov₂ Ppred
  let K := fwdGain errUpperOne errHcur errCov₂ errUpperOne errCov₂ Ppred
  have hInv : errUpperOneInv * errUpperOne = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errUpperOneInv, errUpperOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hInvR : errUpperOne * errUpperOneInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errUpperOneInv, errUpperOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hPpred_symm : Ppred.IsSymm := by
    dsimp only [Ppred, S]
    rw [predCov_def, procNoiseCov_def, Matrix.IsSymm]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, isSymm_errCov₂.eq, Matrix.mul_assoc]
  have hL_posDef : L.PosDef := by
    have hS : S.PosSemidef := by
      simpa [S, procNoiseCov_def] using posDef_errCov₂.posSemidef
    exact posDef_fwdL errUpperOne errHcur errUpperOne posDef_errCov₂.posSemidef hS posDef_errCov₂
  have hM_ne : M ≠ Mᵀ := by
    intro hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp only [M, Ppred, S, fwdM_apply, predCov_apply, procNoiseCov_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, errUpperOne, errHcur, errCov₂,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h01
    norm_num at h01
  have hKM_not_symm : ¬ (K * Mᵀ).IsSymm := by
    intro hSymm
    have hLdet_ne : L.det ≠ 0 := hL_posDef.det_pos.ne'
    have hLinv : L⁻¹ = (L.det)⁻¹ • L.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hKM01 : (K * Mᵀ) 0 1 = (K * Mᵀ) 1 0 := by
      simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hSymm 1) 0
    have hK : K = Mᵀ * L⁻¹ := fwdGain_def _ _ _ _ _ _
    have hKM_eq : K * Mᵀ = (L.det)⁻¹ • (Mᵀ * L.adjugate * Mᵀ) := by
      rw [hK, hLinv, Matrix.mul_smul, Matrix.smul_mul]
    rw [hKM_eq] at hKM01
    simp only [Matrix.smul_apply, smul_eq_mul] at hKM01
    have hAdj01 : (Mᵀ * L.adjugate * Mᵀ) 0 1 = (Mᵀ * L.adjugate * Mᵀ) 1 0 :=
      mul_left_cancel₀ (inv_ne_zero hLdet_ne) hKM01
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.adjugate_fin_two, L, M, Ppred, S,
      fwdL_apply, fwdM_apply, predCov_apply, procNoiseCov_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.one_apply, errUpperOne, errHcur, errCov₂, Fin.sum_univ_two, Fin.isValue] at hAdj01
    norm_num at hAdj01
  have hDiff_not_symm : ¬ (Ppred - K * Mᵀ).IsSymm := by
    intro hSymm
    apply hKM_not_symm
    have heq : K * Mᵀ = Ppred - (Ppred - K * Mᵀ) := (sub_sub_cancel Ppred (K * Mᵀ)).symm
    rw [heq, Matrix.IsSymm, Matrix.transpose_sub, hPpred_symm.eq, hSymm.eq]
  have hExactM : bwdH errUpperOne errHcur errUpperOneInv * Ppred -
      bwdN errUpperOne errUpperOneInv S = M :=
    bwdH_mul_predCov_sub_bwdN_eq_fwdM errUpperOne errHcur errUpperOne errUpperOneInv hInv S errCov₂
  have hExactP :
      bwdCovUpdate errUpperOne errHcur errCov₂ errUpperOneInv S Ppred = Ppred - K * M := by
    have hS : S.PosSemidef := by
      simpa [S, procNoiseCov_def] using posDef_errCov₂.posSemidef
    rw [bwdCovUpdate_predCov_eq_fwdCovUpdate errUpperOne errHcur errUpperOne errUpperOneInv hInv
      posDef_errCov₂.posSemidef hS posDef_errCov₂, fwdCovUpdate_def]
  have hCov_ne : bwdCovUpdate errUpperOne errHcur errCov₂ errUpperOneInv S Ppred ≠
      Ppred - K * Mᵀ := by
    intro hEq
    apply hDiff_not_symm
    rw [← hEq]
    exact isSymm_bwdCovUpdate errUpperOne errHcur errUpperOneInv hPpred_symm
      (by simpa [S, procNoiseCov_def] using isSymm_errCov₂) isSymm_errCov₂
  refine ⟨errCov₂, errCov₂, errCov₂, errUpperOne, errUpperOneInv, errUpperOne, errHcur,
    posDef_errCov₂, isSymm_errCov₂, by simp [errCov₂], posDef_errCov₂, isSymm_errCov₂,
    by simp [errCov₂], posDef_errCov₂, isSymm_errCov₂, by simp [errCov₂], hInv, hInvR,
    fun h ↦ by simpa [errUpperOne] using congr_fun (congr_fun h 0) 1, by simp [errUpperOne],
    fun h ↦ by simpa [errUpperOne] using congr_fun (congr_fun h 0) 0,
    fun h ↦ by simpa [errHcur] using congr_fun (congr_fun h 0) 0, ?_⟩
  refine ⟨?_, hCov_ne, hDiff_not_symm, hExactM, hExactP⟩
  rw [hExactM]; exact hM_ne

end AppendixTransposeErratum

/-! ### 2. Section 8 Sparse Prior-State Discrepancies -/

section SectionEightErrata

/-- Probabilistic verification of the true cross-covariance matrix `sparseColCov proj (vecCov P δx)
= vecCov P δx * projᵀ` between `δx` and `proj *ᵥ δx`, correcting the reversed product
`proj * Pprev` in `sections/8_fewerClonedStates.tex:39`. -/
theorem vecCov_cross_sparseProj {nx nl Ω : Type*} [Fintype nx] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (proj : Matrix nl nx ℝ) {δx : Ω → nx → ℝ}
    (hδ : ∀ i, MeasureTheory.MemLp (fun ω ↦ δx ω i) 2 P) :
    Matrix.of (fun i j ↦ cov[fun ω ↦ δx ω i, fun ω ↦ (proj *ᵥ δx ω) j; P]) =
      sparseColCov proj (vecCov P δx) := by
  ext i j
  rw [Matrix.of_apply, sparseColCov_apply, Matrix.mul_apply]
  have hfun : (fun ω ↦ (proj *ᵥ δx ω) j) = fun ω ↦ ∑ k : nx, proj j k * δx ω k := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hfun, covariance_fun_sum_right (fun k ↦ (hδ k).const_mul (proj j k)) (hδ i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_const_mul_right, mul_comm, ← vecCov_apply P δx i k, Matrix.transpose_apply]

/-- When `Pprev` is symmetric, `sparseColCov proj Pprev` equals the transpose of `proj * Pprev`,
explaining why `proj * Pprev` (`ℓ × n`) has transposed shape and reversed order relative to
`sections/8_fewerClonedStates.tex:39`. -/
theorem sparseColCov_eq_transpose_proj_mul {nx nl : Type*} [Fintype nx] (proj : Matrix nl nx ℝ)
    {Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) :
    sparseColCov proj Pprev = (proj * Pprev)ᵀ := by
  rw [sparseColCov_def, Matrix.transpose_mul, hPprev.eq]

/-- Even when `ℓ = n = 2` (so dimensions match), the literal order `proj * Pprev` in
`sections/8_fewerClonedStates.tex:39` disagrees entrywise with `sparseColCov proj Pprev =
Pprev * projᵀ` on symmetric positive-definite covariances. -/
theorem sparseColCov_proj_mul_ne :
    ∃ (proj Pprev : Matrix (Fin 2) (Fin 2) ℝ),
      Pprev.PosDef ∧ Pprev.IsSymm ∧ Pprev 0 1 ≠ 0 ∧
      proj * Pprev ≠ sparseColCov proj Pprev := by
  refine ⟨errUpperOne, errCov₂, posDef_errCov₂, isSymm_errCov₂, by simp [errCov₂], fun hEq ↦ ?_⟩
  have h01 := congr_fun (congr_fun hEq 0) 1
  simp only [sparseColCov_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    errUpperOne, errCov₂, Matrix.of_apply, Fin.isValue] at h01
  norm_num at h01

/-- Column-count verification for `sections/8_fewerClonedStates.tex:46`: `sparseScAugMeasMat`
has `ℓ + n` columns, strictly exceeding `ℓ` whenever `1 ≤ n`. -/
theorem sparseScAugMeasMat_col_card (ℓ m n : ℕ) (hn : 1 ≤ n)
    (HprevRed : Matrix (Fin m) (Fin ℓ) ℝ) (Hcur : Matrix (Fin m) (Fin n) ℝ) :
    Fintype.card (Fin ℓ ⊕ Fin n) = ℓ + n ∧ ℓ < Fintype.card (Fin ℓ ⊕ Fin n) ∧
      sparseScAugMeasMat HprevRed Hcur = Matrix.fromCols HprevRed Hcur := by
  refine ⟨by simp, by simp; omega, sparseScAugMeasMat_def HprevRed Hcur⟩

private def errZeroLastCol : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 0

private def errZeroLastColRed : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 1

private def errZeroLastRow : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0

private def errZeroLastRowRed : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 0

/-- Standing-hypothesis `Fin 2` witness (`ℓ = 1`, `n = 2`, `m = 2`) for the row-vs-column erratum
in `sections/8_fewerClonedStates.tex:20,68`:
1. `errZeroLastCol` has a nonzero last row (`1 0 ≠ 0`) yet factors through `sparseProj 1 2`, so all
   three sparse filter covariances agree with the full-state filters;
2. `errZeroLastRow` has an identically zero last row (`∀ j, H 1 j = 0`), yet neither factors
   through `sparseProj 1 2` nor agrees with the reduced forward-DSKF covariance update
   `sparseFwdCovUpdate` under coupled positive-definite `(P₀, Q, R)` and invertible `Φ`. -/
theorem sparse_row_vs_col_filter_counterexample_fin_two :
    ∃ (P₀ Q R Φ Hcur : Matrix (Fin 2) (Fin 2) ℝ)
      (Hcol Hrow : Matrix (Fin 2) (Fin 2) ℝ)
      (HcolRed HrowRed : Matrix (Fin 2) (Fin 1) ℝ),
      P₀.PosDef ∧ P₀.IsSymm ∧ P₀ 0 1 ≠ 0 ∧
      Q.PosDef ∧ Q.IsSymm ∧ Q 0 1 ≠ 0 ∧
      R.PosDef ∧ R.IsSymm ∧ R 0 1 ≠ 0 ∧
      Hcol 1 0 ≠ 0 ∧
      Hcol = HcolRed * sparseProj 1 2 (by decide) ∧
      (let S := procNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) Q
       let Ppred := predCov Φ S P₀
       sparseFwdCovUpdate HcolRed Hcur R Φ (sparseProj 1 2 (by decide)) P₀ Ppred =
         fwdCovUpdate Hcol Hcur R Φ P₀ Ppred) ∧
      (∀ j : Fin 2, Hrow 1 j = 0) ∧
      (¬ ∃ Hred : Matrix (Fin 2) (Fin 1) ℝ,
        Hrow = Hred * sparseProj 1 2 (by decide)) ∧
      (let S := procNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) Q
       let Ppred := predCov Φ S P₀
       sparseFwdCovUpdate HrowRed Hcur R Φ (sparseProj 1 2 (by decide)) P₀ Ppred ≠
         fwdCovUpdate Hrow Hcur R Φ P₀ Ppred) := by
  let proj := sparseProj 1 2 (by decide)
  let S := procNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) errCov₂
  let Ppred := predCov errUpperOne S errCov₂
  have hColFac : errZeroLastCol = errZeroLastColRed * proj := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [errZeroLastCol, errZeroLastColRed, proj, Matrix.mul_apply, -sparseProj_apply,
        sparseProj_apply_nat]
  have hColCov : sparseFwdCovUpdate errZeroLastColRed errHcur errCov₂ errUpperOne proj errCov₂
      Ppred = fwdCovUpdate errZeroLastCol errHcur errCov₂ errUpperOne errCov₂ Ppred :=
    sparseFwdCovUpdate_eq_fwdCovUpdate errZeroLastCol errZeroLastColRed errHcur errCov₂ errUpperOne
      proj hColFac isSymm_errCov₂ Ppred
  have hRowNotFac : ¬ ∃ Hred : Matrix (Fin 2) (Fin 1) ℝ, errZeroLastRow = Hred * proj := by
    rw [mul_sparseProj_iff_zero_right]
    push Not
    exact ⟨0, 1, by decide, by simp [errZeroLastRow]⟩
  have hRowCovNe : sparseFwdCovUpdate errZeroLastRowRed errHcur errCov₂ errUpperOne proj errCov₂
      Ppred ≠ fwdCovUpdate errZeroLastRow errHcur errCov₂ errUpperOne errCov₂ Ppred := by
    intro hEq
    let Lr := sparseFwdL errZeroLastRowRed errHcur errCov₂ errUpperOne proj errCov₂ Ppred
    let Lf := fwdL errZeroLastRow errHcur errCov₂ errUpperOne errCov₂ Ppred
    let Mr := sparseFwdM errZeroLastRowRed errHcur errUpperOne proj errCov₂ Ppred
    let Mf := fwdM errZeroLastRow errHcur errUpperOne errCov₂ Ppred
    have hLr_pos : Lr.PosDef := by
      have hS : S.PosSemidef := by
        simpa [S, procNoiseCov_def] using posDef_errCov₂.posSemidef
      dsimp only [Lr]
      rw [sparseFwdL_eq_sparseScInnovCov]
      exact sparseScInnovCov_posDef errZeroLastRowRed errHcur errUpperOne proj
        posDef_errCov₂.posSemidef hS posDef_errCov₂
    have hLf_pos : Lf.PosDef := by
      have hS : S.PosSemidef := by
        simpa [S, procNoiseCov_def] using posDef_errCov₂.posSemidef
      exact posDef_fwdL errZeroLastRow errHcur errUpperOne posDef_errCov₂.posSemidef hS
        posDef_errCov₂
    have hKeq : Mrᵀ * Lr⁻¹ * Mr = Mfᵀ * Lf⁻¹ * Mf := by
      have hsub := congr_arg (fun X ↦ Ppred - X) hEq
      simpa only [sparseFwdCovUpdate_def, sparseFwdGain_def, fwdCovUpdate_def, fwdGain_def,
        sub_sub_cancel, Matrix.mul_assoc] using hsub
    have hInvR : Lr⁻¹ = (Lr.det)⁻¹ • Lr.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hInvF : Lf⁻¹ = (Lf.det)⁻¹ • Lf.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hInvR, hInvF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at hKeq
    have hclear := congr_arg (fun X ↦ (Lr.det * Lf.det) • X) hKeq
    have hLr_ne : Lr.det ≠ 0 := hLr_pos.det_pos.ne'
    have hLf_ne : Lf.det ≠ 0 := hLf_pos.det_pos.ne'
    have hInt : Lf.det • (Mrᵀ * Lr.adjugate * Mr) = Lr.det • (Mfᵀ * Lf.adjugate * Mf) := by
      have hl : (Lr.det * Lf.det) • ((Lr.det)⁻¹ • (Mrᵀ * Lr.adjugate * Mr)) =
          Lf.det • (Mrᵀ * Lr.adjugate * Mr) := by
        rw [smul_smul, mul_assoc, mul_comm Lf.det, ← mul_assoc, mul_inv_cancel₀ hLr_ne, one_mul]
      have hr : (Lr.det * Lf.det) • ((Lf.det)⁻¹ • (Mfᵀ * Lf.adjugate * Mf)) =
          Lr.det • (Mfᵀ * Lf.adjugate * Mf) := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hLf_ne, mul_one]
      rwa [hl, hr] at hclear
    have h00 := congr_fun (congr_fun hInt 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.adjugate_fin_two, Matrix.det_fin_two, Lr, Lf, Mr, Mf, Ppred, S, proj,
      sparseFwdL_apply, sparseFwdM_apply, sparsePriorCov_apply, sparseColCov_apply,
      fwdL_apply, fwdM_apply, predCov_apply, procNoiseCov_apply, Matrix.add_apply,
      Matrix.one_apply, sparseProj_apply_nat, errZeroLastRowRed, errZeroLastRow, errHcur,
      errUpperOne, errCov₂, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue] at h00
    norm_num at h00
  refine ⟨errCov₂, errCov₂, errCov₂, errUpperOne, errHcur, errZeroLastCol, errZeroLastRow,
    errZeroLastColRed, errZeroLastRowRed, posDef_errCov₂, isSymm_errCov₂, by simp [errCov₂],
    posDef_errCov₂, isSymm_errCov₂, by simp [errCov₂], posDef_errCov₂, isSymm_errCov₂,
    by simp [errCov₂], by simp [errZeroLastCol], hColFac, hColCov,
    fun j ↦ by fin_cases j <;> simp [errZeroLastRow], hRowNotFac, hRowCovNe⟩

end SectionEightErrata

/-! ### 3. Section 9 Tables 1 and 2 Arithmetic & Memory Discrepancies -/

section SectionNineErrata

/-- Table 1 (`sections/9_computationsMemory.tex:166`): exact dense SC covariance `# Adds`
is strictly less than the printed polynomial (`-3 n^2 + n` vs `-2 n^2 + n`) by `n ^ 2` for all
`m, n ≥ 1`. -/
theorem table1_scCovAdds_lt_printed (ℓ m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scCovAddsSeq ℓ m n : ℤ) < printedScCovAdds ℓ m n ∧
      printedScCovAdds ℓ m n - (scCovAddsSeq ℓ m n : ℤ) = (n : ℤ) ^ 2 := by
  have hseq := scCovAddsSeq_eq ℓ m n hm hn
  have hdiff := printedScCovAdds_sub_exactScCovAdds ℓ m n
  have hnpos : (0 : ℤ) < (n : ℤ) ^ 2 := by
    have : (0 : ℤ) < n := by omega
    positivity
  rw [hseq]
  exact ⟨by linarith, hdiff⟩

/-- Table 1 (`sections/9_computationsMemory.tex:170`): exact SC `Total Flops` is strictly less
than the printed polynomial (`-3 n^2 + n` vs `-2 n^2 + n`) by `n ^ 2` for all `ℓ, m, n ≥ 1`. -/
theorem table1_scTotalFlops_lt_printed (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (scTotalFlopsSeq ℓ m n : ℤ) < printedScTotalFlops ℓ m n ∧
      printedScTotalFlops ℓ m n - (scTotalFlopsSeq ℓ m n : ℤ) = (n : ℤ) ^ 2 := by
  have hseq := scTotalFlopsSeq_eq ℓ m n hℓ hm hn
  have hdiff := printedScTotalFlops_sub_exactScTotalFlops ℓ m n
  have hnpos : (0 : ℤ) < (n : ℤ) ^ 2 := by
    have : (0 : ℤ) < n := by omega
    positivity
  rw [hseq]
  exact ⟨by linarith, hdiff⟩

/-- Table 2 (`sections/9_computationsMemory.tex:271-273`): the printed SC `Total` memory omits
`\scTotmemThree` (`+ 1`) defined at line 212, undercounting exact SC total memory by `1`. -/
theorem table2_printedScTotalMem_lt_exact (ℓ m n : ℕ) :
    printedScTotalMem ℓ m n < (scTotalMemSeq ℓ m n : ℤ) ∧
      (scTotalMemSeq ℓ m n : ℤ) - printedScTotalMem ℓ m n = 1 := by
  have hseq := scTotalMemSeq_eq ℓ m n
  have hdiff := exactScTotalMem_sub_printedScTotalMem ℓ m n
  rw [hseq]
  exact ⟨by linarith, hdiff⟩

end SectionNineErrata

end Papers.arxiv_2508_21260
