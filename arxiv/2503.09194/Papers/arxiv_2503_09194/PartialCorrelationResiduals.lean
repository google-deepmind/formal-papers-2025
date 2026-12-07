module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09194.ImplicitExplicitSEM
public import Papers.arxiv_2503_09194.SpectralBounds

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Partial Correlation Residuals, Kanto Duality, and Precision Identities

This module formalizes Definition 9, Lemma 4, and Lemma 5 in Section 3.3 (with Appendix E) of
Xudong Sun, Alex Markham, Pratik Misra, and Carsten Marr, *"Addressing pitfalls in implicit
unobserved confounding synthesis using explicit block hierarchical ancestral sampling"*
(`arXiv:2503.09194v2`), under standard Lean axioms.

## Main declarations

- **Partial correlations, regression residuals, and variational least-squares optimality**:
  `Papers.arxiv_2503_09194.partialCorr`,
  `Papers.arxiv_2503_09194.partialCorrMatrix`,
  `Papers.arxiv_2503_09194.fullRegResidual`,
  `Papers.arxiv_2503_09194.precisionPairDet`,
  `Papers.arxiv_2503_09194.pairRegResidual`,
  `Papers.arxiv_2503_09194.precisionPairDet_pos_of_posDef`,
  `Papers.arxiv_2503_09194.fullRegResidual_quadForm_add`,
  `Papers.arxiv_2503_09194.isLeast_fullRegResidual_quadForm`,
  `Papers.arxiv_2503_09194.eq_fullRegResidual_of_quadForm_eq`,
  `Papers.arxiv_2503_09194.pairRegResidual_quadForm_add`,
  `Papers.arxiv_2503_09194.isLeast_pairRegResidual_quadForm`,
  `Papers.arxiv_2503_09194.eq_pairRegResidual_of_quadForm_eq`.
- **Kanto's step-down duality, SEM precision identities, and scale invariance**:
  `Papers.arxiv_2503_09194.partialCorr_eq_neg_normed_fullRegResidual_cov`,
  `Papers.arxiv_2503_09194.fullRegResidual_step_down_eq`,
  `Papers.arxiv_2503_09194.partialCorr_eq_normed_pairRegResidual_cov`,
  `Papers.arxiv_2503_09194.sem_precision_eq`,
  `Papers.arxiv_2503_09194.sem_precision_typo_counterexample`,
  `Papers.arxiv_2503_09194.sem_partialCorr_typo_counterexample`,
  `Papers.arxiv_2503_09194.corrMatrix_inv_eq`,
  `Papers.arxiv_2503_09194.partialCorr_corrMatrix_eq`,
  `Papers.arxiv_2503_09194.partialCorrMatrix_corrMatrix_eq`.

## Source correspondence

- `previous_dgp_sem.tex`, `proof_par_corr_exclude_one_var.tex`, and
  `proof_lemma_partial_corr.tex`: Definition 9, Lemma 4, and Lemma 5.
-/

public section

namespace Papers.arxiv_2503_09194

open Matrix

/-! ### Partial correlations, Kanto step-down residuals, and scale invariance -/

section PartialCorrelations

variable {n : Type*}

/-- The precision-matrix partial correlation
$\rho_{i,j\mid \cdot} = -(\Sigma^{-1})_{i,j} / \sqrt{(\Sigma^{-1})_{i,i} (\Sigma^{-1})_{j,j}}$. -/
noncomputable def partialCorr [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j : n) : ℝ :=
  -(S⁻¹ i j) / Real.sqrt (S⁻¹ i i * S⁻¹ j j)

/-- Definitional expansion of `partialCorr`. -/
theorem partialCorr_def [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j : n) :
    partialCorr S i j = -(S⁻¹ i j) / Real.sqrt (S⁻¹ i i * S⁻¹ j j) := by rfl

/-- The partial correlation matrix
$\tilde{R}(\Sigma) = -\mathrm{diag}((\Sigma^{-1})_{i,i}^{-1/2})\, \Sigma^{-1}\,
\mathrm{diag}((\Sigma^{-1})_{i,i}^{-1/2})$. -/
noncomputable def partialCorrMatrix [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) :
    Matrix n n ℝ :=
  -(corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹)

/-- Definitional expansion of `partialCorrMatrix`. -/
theorem partialCorrMatrix_def [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) :
    partialCorrMatrix S = -(corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹) := by rfl

/-- `partialCorrMatrix S` equals `-corrMatrix S⁻¹`. -/
theorem partialCorrMatrix_eq_neg_corrMatrix_inv [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) :
    partialCorrMatrix S = -corrMatrix S⁻¹ := by rw [partialCorrMatrix_def, corrMatrix_def]

/-- Entrywise evaluation of `partialCorrMatrix` when $(\Sigma^{-1})_{i,i} \ge 0$. -/
theorem partialCorrMatrix_apply [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {i j : n}
    (hi : 0 ≤ S⁻¹ i i) : partialCorrMatrix S i j = partialCorr S i j := by
  rw [partialCorrMatrix_eq_neg_corrMatrix_inv, Matrix.neg_apply, corrMatrix_apply, partialCorr_def,
    Real.sqrt_mul hi, neg_div]

/-- The full-regression residual coefficient vector $r^{(i)}_k =
(\Sigma^{-1})_{i,i}^{-1} (\Sigma^{-1})_{i,k}$ for regressing $Y_i$ on $V \setminus \{i\}$. -/
noncomputable def fullRegResidual [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i : n) :
    n → ℝ :=
  fun k ↦ (S⁻¹ i i)⁻¹ * S⁻¹ i k

/-- Definitional expansion of `fullRegResidual`. -/
theorem fullRegResidual_def [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i k : n) :
    fullRegResidual S i k = (S⁻¹ i i)⁻¹ * S⁻¹ i k := by rfl

/-- When $(\Sigma^{-1})_{i,i} \neq 0$, the $i$-th coordinate of `fullRegResidual S i` is `1`. -/
@[simp, grind =] theorem fullRegResidual_self [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    {i : n} (hii : S⁻¹ i i ≠ 0) : fullRegResidual S i i = 1 :=
  inv_mul_cancel₀ hii

/-- Action of a symmetric invertible matrix $\Sigma$ on the $i$-th row of $\Sigma^{-1}$. -/
theorem mulVec_row_inv_apply [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) (i k : n) :
    (S *ᵥ fun m ↦ S⁻¹ i m) k = (1 : Matrix n n ℝ) k i := by
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hUnit
  have hinvSymm : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hrow : (fun m ↦ S⁻¹ i m) = fun m ↦ S⁻¹ m i :=
    funext fun m ↦ (congr_fun (congr_fun hinvSymm i) m).symm
  rw [hrow]; change (S * S⁻¹) k i = (1 : Matrix n n ℝ) k i; rw [Matrix.mul_nonsing_inv S hdet]

/-- Normal equations for `fullRegResidual`:
$(\Sigma r^{(i)})_k = (\Sigma^{-1})_{i,i}^{-1} \delta_{k,i}$ for symmetric invertible $\Sigma$. -/
theorem mulVec_fullRegResidual_apply [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) (i k : n) :
    (S *ᵥ fullRegResidual S i) k = if k = i then (S⁻¹ i i)⁻¹ else 0 := by
  have hsmul : fullRegResidual S i = (S⁻¹ i i)⁻¹ • fun m ↦ S⁻¹ i m := rfl
  rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, mulVec_row_inv_apply hSymm hUnit i k,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Cross-covariance of full-regression residuals:
$r^{(i)} \cdot (\Sigma r^{(j)}) =
(\Sigma^{-1})_{i,j} / ((\Sigma^{-1})_{i,i} (\Sigma^{-1})_{j,j})$. -/
theorem fullRegResidual_dotProduct_mulVec [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) (i j : n) :
    fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S j) = S⁻¹ i j / (S⁻¹ i i * S⁻¹ j j) := by
  simp only [dotProduct, mulVec_fullRegResidual_apply hSymm hUnit j, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fullRegResidual_def]
  ring

/-- Variance of full-regression residuals:
$r^{(i)} \cdot (\Sigma r^{(i)}) = ((\Sigma^{-1})_{i,i})^{-1}$ when
$(\Sigma^{-1})_{i,i} \neq 0$. -/
theorem fullRegResidual_dotProduct_self [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) {i : n} (hii : S⁻¹ i i ≠ 0) :
    fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S i) = (S⁻¹ i i)⁻¹ := by
  rw [fullRegResidual_dotProduct_mulVec hSymm hUnit i i]; field_simp [hii]

/-- Duality between full-regression residuals and precision partial correlation: the negative
normalized $\Sigma$-covariance between `fullRegResidual S i` and `fullRegResidual S j` equals
`partialCorr S i j`. -/
theorem partialCorr_eq_neg_normed_fullRegResidual_cov [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hSymm : S.IsSymm) (hUnit : IsUnit S) {i j : n}
    (hii : 0 < S⁻¹ i i) (hjj : 0 < S⁻¹ j j) :
    -(fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S j)) /
        Real.sqrt ((fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S i)) *
          (fullRegResidual S j ⬝ᵥ (S *ᵥ fullRegResidual S j))) = partialCorr S i j := by
  rw [fullRegResidual_dotProduct_mulVec hSymm hUnit i j,
    fullRegResidual_dotProduct_self hSymm hUnit hii.ne',
    fullRegResidual_dotProduct_self hSymm hUnit hjj.ne',
    ← mul_inv, Real.sqrt_inv, div_inv_eq_mul, partialCorr_def]
  have hpos : 0 < S⁻¹ i i * S⁻¹ j j := mul_pos hii hjj
  have hsqrt : Real.sqrt (S⁻¹ i i * S⁻¹ j j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (S⁻¹ i i * S⁻¹ j j) * Real.sqrt (S⁻¹ i i * S⁻¹ j j) =
      S⁻¹ i i * S⁻¹ j j := Real.mul_self_sqrt hpos.le
  rw [eq_div_iff hsqrt, mul_assoc, hsq]
  linarith [div_mul_cancel₀ (S⁻¹ i j) hpos.ne']

/-- The $2 \times 2$ principal minor determinant $\Delta_{i,j}(\Sigma^{-1}) =
(\Sigma^{-1})_{i,i} (\Sigma^{-1})_{j,j} - (\Sigma^{-1})_{i,j} (\Sigma^{-1})_{j,i}$. -/
noncomputable def precisionPairDet [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j : n) : ℝ :=
  S⁻¹ i i * S⁻¹ j j - S⁻¹ i j * S⁻¹ j i

/-- Definitional expansion of `precisionPairDet`. -/
theorem precisionPairDet_def [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j : n) :
    precisionPairDet S i j = S⁻¹ i i * S⁻¹ j j - S⁻¹ i j * S⁻¹ j i := by rfl

/-- `precisionPairDet S i j` is symmetric in `i` and `j`. -/
theorem precisionPairDet_comm [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j : n) :
    precisionPairDet S i j = precisionPairDet S j i := by
  rw [precisionPairDet_def, precisionPairDet_def]; ring

/-- The $(V \setminus \{i, j\})$-regression residual coefficient vector $e^{(i\mid i,j)}_k =
\Delta_{i,j}(\Sigma^{-1})^{-1} ((\Sigma^{-1})_{j,j} (\Sigma^{-1})_{i,k} -
(\Sigma^{-1})_{i,j} (\Sigma^{-1})_{j,k})$. -/
noncomputable def pairRegResidual [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j : n) :
    n → ℝ :=
  fun k ↦ (precisionPairDet S i j)⁻¹ * (S⁻¹ j j * S⁻¹ i k - S⁻¹ i j * S⁻¹ j k)

/-- Definitional expansion of `pairRegResidual`. -/
theorem pairRegResidual_def [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (i j k : n) :
    pairRegResidual S i j k =
      (precisionPairDet S i j)⁻¹ * (S⁻¹ j j * S⁻¹ i k - S⁻¹ i j * S⁻¹ j k) := by rfl

/-- When $\Delta_{i,j}(\Sigma^{-1}) \neq 0$, `pairRegResidual S i j` has coefficient `1` at `i` and
`0` at `j`. -/
theorem pairRegResidual_self_and_other [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {i j : n}
    (hdet : precisionPairDet S i j ≠ 0) :
    pairRegResidual S i j i = 1 ∧ pairRegResidual S i j j = 0 := by
  refine ⟨?_, by rw [pairRegResidual_def]; ring⟩
  rw [pairRegResidual_def]
  have hnum : S⁻¹ j j * S⁻¹ i i - S⁻¹ i j * S⁻¹ j i = precisionPairDet S i j := by
    rw [precisionPairDet_def]; ring
  rw [hnum, inv_mul_cancel₀ hdet]

/-- Normal equations for `pairRegResidual`: $(\Sigma e^{(i\mid i,j)})_k = 0$ for every
$k \notin \{i, j\}$. -/
theorem mulVec_pairRegResidual_apply [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) (i j k : n) :
    (S *ᵥ pairRegResidual S i j) k =
      (precisionPairDet S i j)⁻¹ *
        (S⁻¹ j j * (if k = i then 1 else 0) - S⁻¹ i j * (if k = j then 1 else 0)) := by
  have hlin : pairRegResidual S i j =
      ((precisionPairDet S i j)⁻¹ * S⁻¹ j j) • (fun m ↦ S⁻¹ i m) -
        ((precisionPairDet S i j)⁻¹ * S⁻¹ i j) • (fun m ↦ S⁻¹ j m) := by
    ext m; simp [pairRegResidual_def, mul_sub, mul_assoc]
  rw [hlin, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, mulVec_row_inv_apply hSymm hUnit i k,
    mulVec_row_inv_apply hSymm hUnit j k, Matrix.one_apply, Matrix.one_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Variance of $(V \setminus \{i, j\})$-regression residuals:
$e^{(i\mid i,j)} \cdot (\Sigma e^{(i\mid i,j)}) =
(\Sigma^{-1})_{j,j} / \Delta_{i,j}(\Sigma^{-1})$. -/
theorem pairRegResidual_dotProduct_self [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) {i j : n} (hdet : precisionPairDet S i j ≠ 0) :
    pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S i j) =
      S⁻¹ j j / precisionPairDet S i j := by
  obtain ⟨hi, hj⟩ := pairRegResidual_self_and_other hdet
  simp only [dotProduct, mulVec_pairRegResidual_apply hSymm hUnit i j, mul_sub, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hi, hj]; ring

/-- Cross-covariance of $(V \setminus \{i, j\})$-regression residuals:
$e^{(i\mid i,j)} \cdot (\Sigma e^{(j\mid i,j)}) =
-(\Sigma^{-1})_{i,j} / \Delta_{i,j}(\Sigma^{-1})$. -/
theorem pairRegResidual_dotProduct_swap [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) {i j : n} (hdet : precisionPairDet S i j ≠ 0) :
    pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S j i) =
      -(S⁻¹ i j) / precisionPairDet S i j := by
  obtain ⟨hi, hj⟩ := pairRegResidual_self_and_other hdet
  have hinvSymm : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hji : S⁻¹ j i = S⁻¹ i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinvSymm i) j
  simp only [dotProduct, mulVec_pairRegResidual_apply hSymm hUnit j i,
    ← precisionPairDet_comm S i j, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hi, hj, hji]; ring

/-- Kanto's two-step residual projection identity: regressing `pairRegResidual S i j` onto
`pairRegResidual S j i` yields `fullRegResidual S i`. -/
theorem fullRegResidual_step_down_eq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) {i j : n} (hii : S⁻¹ i i ≠ 0) (hdet : precisionPairDet S i j ≠ 0)
    (k : n) :
    fullRegResidual S i k =
      pairRegResidual S i j k - (-(S⁻¹ i j) / S⁻¹ i i) * pairRegResidual S j i k := by
  have hinvSymm : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hji : S⁻¹ j i = S⁻¹ i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinvSymm i) j
  rw [fullRegResidual_def, pairRegResidual_def, pairRegResidual_def, ← precisionPairDet_comm S i j]
  have hfactor : (S⁻¹ j j * S⁻¹ i k - S⁻¹ i j * S⁻¹ j k) -
      (-(S⁻¹ i j) / S⁻¹ i i) * (S⁻¹ i i * S⁻¹ j k - S⁻¹ j i * S⁻¹ i k) =
        precisionPairDet S i j * ((S⁻¹ i i)⁻¹ * S⁻¹ i k) := by
    rw [precisionPairDet_def, hji]; field_simp [hii]; ring
  calc
    (S⁻¹ i i)⁻¹ * S⁻¹ i k =
        (precisionPairDet S i j)⁻¹ * (precisionPairDet S i j * ((S⁻¹ i i)⁻¹ * S⁻¹ i k)) := by
      rw [inv_mul_cancel_left₀ hdet]
    _ = (precisionPairDet S i j)⁻¹ * (S⁻¹ j j * S⁻¹ i k - S⁻¹ i j * S⁻¹ j k) -
          (-(S⁻¹ i j) / S⁻¹ i i) *
            ((precisionPairDet S i j)⁻¹ * (S⁻¹ i i * S⁻¹ j k - S⁻¹ j i * S⁻¹ i k)) := by
      rw [← hfactor]; ring

/-- Equivalence of $(V \setminus \{i, j\})$-residual and precision partial correlations: the
normalized $\Sigma$-covariance of `pairRegResidual S i j` and `pairRegResidual S j i` equals
`partialCorr S i j`. -/
theorem partialCorr_eq_normed_pairRegResidual_cov [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (hUnit : IsUnit S) {i j : n}
    (hii : 0 < S⁻¹ i i) (hjj : 0 < S⁻¹ j j) (hdet : 0 < precisionPairDet S i j) :
    (pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S j i)) /
        Real.sqrt ((pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S i j)) *
          (pairRegResidual S j i ⬝ᵥ (S *ᵥ pairRegResidual S j i))) = partialCorr S i j := by
  have hdet_ji : precisionPairDet S j i ≠ 0 := by rw [← precisionPairDet_comm]; exact hdet.ne'
  rw [pairRegResidual_dotProduct_swap hSymm hUnit hdet.ne',
    pairRegResidual_dotProduct_self hSymm hUnit hdet.ne',
    pairRegResidual_dotProduct_self hSymm hUnit hdet_ji,
    ← precisionPairDet_comm S i j, partialCorr_def]
  have hprod : (S⁻¹ j j / precisionPairDet S i j) * (S⁻¹ i i / precisionPairDet S i j) =
      (S⁻¹ i i * S⁻¹ j j) * ((precisionPairDet S i j)⁻¹) ^ 2 := by ring
  rw [hprod, Real.sqrt_mul (mul_pos hii hjj).le, Real.sqrt_sq (inv_nonneg.mpr hdet.le)]
  have hsqrt : Real.sqrt (S⁻¹ i i * S⁻¹ j j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hii hjj)).ne'
  field_simp [hdet.ne', hsqrt]

/-! #### Variational least-squares optimality and $2 \times 2$ principal-minor positivity -/

private lemma isSymm_of_posDef {S : Matrix n n ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian

private lemma dotProduct_mulVec_comm_of_isSymm [Fintype n] {S : Matrix n n ℝ}
    (hSymm : S.IsSymm) (x y : n → ℝ) : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm]
  conv_lhs => rw [← hSymm.eq, Matrix.vecMul_transpose]

/-- For positive definite $\Sigma$ and distinct $i \neq j$, the $2 \times 2$ principal minor
determinant $\Delta_{i,j}(\Sigma^{-1})$ is strictly positive. -/
theorem precisionPairDet_pos_of_posDef [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {i j : n} (hij : i ≠ j) : 0 < precisionPairDet S i j := by
  have hSinv : S⁻¹.PosDef := hS.inv
  have hinvSymm : S⁻¹.IsSymm := isSymm_of_posDef hSinv
  have hji : S⁻¹ j i = S⁻¹ i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinvSymm i) j
  let v : n → ℝ := S⁻¹ j j • Pi.single i 1 - S⁻¹ i j • Pi.single j 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have hi : S⁻¹ j j = 0 := by simpa [v, hij] using congr_fun h0 i
    exact (hSinv.diag_pos (i := j)).ne' hi
  have hq : 0 < v ⬝ᵥ (S⁻¹ *ᵥ v) := by
    simpa [star_trivial] using hSinv.dotProduct_mulVec_pos hv_ne
  have heval : v ⬝ᵥ (S⁻¹ *ᵥ v) = S⁻¹ j j * precisionPairDet S i j := by
    have hii' : Pi.single i (1 : ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single i 1) = S⁻¹ i i := by simp
    have hij' : Pi.single i (1 : ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single j 1) = S⁻¹ i j := by simp
    have hji' : Pi.single j (1 : ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single i 1) = S⁻¹ j i := by simp
    have hjj' : Pi.single j (1 : ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single j 1) = S⁻¹ j j := by simp
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hii', hij', hji', hjj',
      precisionPairDet_def, hji]
    ring
  rw [heval] at hq
  exact pos_of_mul_pos_right hq (hSinv.diag_pos (i := j)).le

/-- Pythagorean identity for full-regression residuals: for positive definite $\Sigma$ and any
$v : n \to \mathbb{R}$ with $v_i = 1$,
$v^T \Sigma v = (r^{(i)})^T \Sigma r^{(i)} + (v - r^{(i)})^T \Sigma (v - r^{(i)})$. -/
theorem fullRegResidual_quadForm_add [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {i : n} {v : n → ℝ} (hvi : v i = 1) :
    v ⬝ᵥ (S *ᵥ v) =
      fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S i) +
        (v - fullRegResidual S i) ⬝ᵥ (S *ᵥ (v - fullRegResidual S i)) := by
  have hSymm : S.IsSymm := isSymm_of_posDef hS
  have hUnit : IsUnit S := hS.isUnit
  have hii : S⁻¹ i i ≠ 0 := (hS.inv.diag_pos (i := i)).ne'
  set r : n → ℝ := fullRegResidual S i
  have hcross : (v - r) ⬝ᵥ (S *ᵥ r) = 0 := by
    simp only [dotProduct, Pi.sub_apply, mulVec_fullRegResidual_apply hSymm hUnit i, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, r, hvi, fullRegResidual_self hii,
      sub_self, zero_mul]
  have hcross' : r ⬝ᵥ (S *ᵥ (v - r)) = 0 := by
    rw [dotProduct_mulVec_comm_of_isSymm hSymm, hcross]
  have hsplit : v = r + (v - r) := (add_sub_cancel r v).symm
  conv_lhs => rw [hsplit]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcross, hcross', add_zero, zero_add]

/-- Variational optimality of `fullRegResidual`: for positive definite $\Sigma$,
`fullRegResidual S i` attains the minimum of $v \mapsto v^T \Sigma v$ over $\{v \mid v_i = 1\}$. -/
theorem isLeast_fullRegResidual_quadForm [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) (i : n) :
    IsLeast ((fun v : n → ℝ ↦ v ⬝ᵥ (S *ᵥ v)) '' {v : n → ℝ | v i = 1})
      (fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S i)) := by
  have hii : S⁻¹ i i ≠ 0 := (hS.inv.diag_pos (i := i)).ne'
  refine ⟨⟨fullRegResidual S i, fullRegResidual_self hii, rfl⟩, ?_⟩
  rintro _ ⟨v, hvi, rfl⟩
  dsimp only
  rw [fullRegResidual_quadForm_add hS hvi]
  have hnonneg : 0 ≤ (v - fullRegResidual S i) ⬝ᵥ (S *ᵥ (v - fullRegResidual S i)) := by
    simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (v - fullRegResidual S i)
  linarith

/-- Uniqueness of the full-regression least-squares minimizer: if $v_i = 1$ and
$v^T \Sigma v = (r^{(i)})^T \Sigma r^{(i)}$ for $\Sigma \succ 0$, then $v = r^{(i)}$. -/
theorem eq_fullRegResidual_of_quadForm_eq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {i : n} {v : n → ℝ} (hvi : v i = 1)
    (heq : v ⬝ᵥ (S *ᵥ v) = fullRegResidual S i ⬝ᵥ (S *ᵥ fullRegResidual S i)) :
    v = fullRegResidual S i := by
  have hpyth := fullRegResidual_quadForm_add hS hvi
  have hzero : (v - fullRegResidual S i) ⬝ᵥ (S *ᵥ (v - fullRegResidual S i)) = 0 := by linarith
  by_contra hne
  have hpos : 0 < (v - fullRegResidual S i) ⬝ᵥ (S *ᵥ (v - fullRegResidual S i)) := by
    simpa [star_trivial] using hS.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Pythagorean identity for pair-regression residuals: for positive definite $\Sigma$, $i \neq j$,
and any $v : n \to \mathbb{R}$ with $v_i = 1$ and $v_j = 0$,
$v^T \Sigma v = (e^{(i\mid i,j)})^T \Sigma e^{(i\mid i,j)} +
(v - e^{(i\mid i,j)})^T \Sigma (v - e^{(i\mid i,j)})$. -/
theorem pairRegResidual_quadForm_add [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {i j : n} (hij : i ≠ j) {v : n → ℝ} (hvi : v i = 1) (hvj : v j = 0) :
    v ⬝ᵥ (S *ᵥ v) =
      pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S i j) +
        (v - pairRegResidual S i j) ⬝ᵥ (S *ᵥ (v - pairRegResidual S i j)) := by
  have hSymm : S.IsSymm := isSymm_of_posDef hS
  have hUnit : IsUnit S := hS.isUnit
  have hdet : precisionPairDet S i j ≠ 0 := (precisionPairDet_pos_of_posDef hS hij).ne'
  obtain ⟨hei, hej⟩ := pairRegResidual_self_and_other hdet
  set e : n → ℝ := pairRegResidual S i j
  have hcross : (v - e) ⬝ᵥ (S *ᵥ e) = 0 := by
    simp only [dotProduct, Pi.sub_apply, mulVec_pairRegResidual_apply hSymm hUnit i j, mul_sub,
      mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, e, hvi, hvj, hei, hej, sub_self, mul_zero]
    ring
  have hcross' : e ⬝ᵥ (S *ᵥ (v - e)) = 0 := by
    rw [dotProduct_mulVec_comm_of_isSymm hSymm, hcross]
  have hsplit : v = e + (v - e) := (add_sub_cancel e v).symm
  conv_lhs => rw [hsplit]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcross, hcross', add_zero, zero_add]

/-- Variational optimality of `pairRegResidual`: for positive definite $\Sigma$ and $i \neq j$,
`pairRegResidual S i j` attains the minimum of $v \mapsto v^T \Sigma v$ over
$\{v \mid v_i = 1 \land v_j = 0\}$. -/
theorem isLeast_pairRegResidual_quadForm [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {i j : n} (hij : i ≠ j) :
    IsLeast ((fun v : n → ℝ ↦ v ⬝ᵥ (S *ᵥ v)) '' {v : n → ℝ | v i = 1 ∧ v j = 0})
      (pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S i j)) := by
  have hdet : precisionPairDet S i j ≠ 0 := (precisionPairDet_pos_of_posDef hS hij).ne'
  refine ⟨⟨pairRegResidual S i j, pairRegResidual_self_and_other hdet, rfl⟩, ?_⟩
  rintro _ ⟨v, ⟨hvi, hvj⟩, rfl⟩
  dsimp only
  rw [pairRegResidual_quadForm_add hS hij hvi hvj]
  have hnonneg :
      0 ≤ (v - pairRegResidual S i j) ⬝ᵥ (S *ᵥ (v - pairRegResidual S i j)) := by
    simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (v - pairRegResidual S i j)
  linarith

/-- Uniqueness of the pair-regression least-squares minimizer: if $v_i = 1$, $v_j = 0$, and
$v^T \Sigma v = (e^{(i\mid i,j)})^T \Sigma e^{(i\mid i,j)}$ for $\Sigma \succ 0$ and $i \neq j$,
then $v = e^{(i\mid i,j)}$. -/
theorem eq_pairRegResidual_of_quadForm_eq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {i j : n} (hij : i ≠ j) {v : n → ℝ} (hvi : v i = 1) (hvj : v j = 0)
    (heq : v ⬝ᵥ (S *ᵥ v) = pairRegResidual S i j ⬝ᵥ (S *ᵥ pairRegResidual S i j)) :
    v = pairRegResidual S i j := by
  have hpyth := pairRegResidual_quadForm_add hS hij hvi hvj
  have hzero : (v - pairRegResidual S i j) ⬝ᵥ (S *ᵥ (v - pairRegResidual S i j)) = 0 := by
    linarith
  by_contra hne
  have hpos : 0 < (v - pairRegResidual S i j) ⬝ᵥ (S *ᵥ (v - pairRegResidual S i j)) := by
    simpa [star_trivial] using hS.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Precision matrix of the structural equation model: for $\Sigma = (I - W)^{-1} \Omega
((I - W)^{-1})^T$ with invertible $I - W$ and $\Omega$,
$\Sigma^{-1} = (I - W)^T \Omega^{-1} (I - W)$. -/
theorem sem_precision_eq [Fintype n] [DecidableEq n] {W Ω : Matrix n n ℝ}
    (hW : IsUnit (1 - W)) (hΩ : IsUnit Ω) :
    ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹ = (1 - W)ᵀ * Ω⁻¹ * (1 - W) := by
  have hdetW : IsUnit (1 - W).det := (1 - W).isUnit_iff_isUnit_det.mp hW
  have hdetΩ : IsUnit Ω.det := Ω.isUnit_iff_isUnit_det.mp hΩ
  apply Matrix.inv_eq_right_inv
  calc
    (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ * ((1 - W)ᵀ * Ω⁻¹ * (1 - W)) =
        (1 - W)⁻¹ * Ω * (((1 - W) * (1 - W)⁻¹)ᵀ) * Ω⁻¹ * (1 - W) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (1 - W)⁻¹ * (Ω * Ω⁻¹) * (1 - W) := by
      rw [Matrix.mul_nonsing_inv (1 - W) hdetW, Matrix.transpose_one, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv Ω hdetΩ, Matrix.mul_one, Matrix.nonsing_inv_mul (1 - W) hdetW]

/-- Counterexample to the uninverted-transpose precision formula: on $n = \mathrm{Fin}\ 2$, with
$W = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ and $\Omega = I$,
$\Sigma^{-1} = (I - W)^T \Omega^{-1} (I - W)$ differs from
$(I - W)^{-1} \Omega^{-1} ((I - W)^{-1})^T$. -/
theorem sem_precision_typo_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ
    ((1 - W)ᵀ * Ω⁻¹ * (1 - W) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 ∧
      ((1 - W)⁻¹ * Ω⁻¹ * ((1 - W)⁻¹)ᵀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 ∧
      S⁻¹ ≠ (1 - W)⁻¹ * Ω⁻¹ * ((1 - W)⁻¹)ᵀ := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  have hinv : (1 - W)⁻¹ = 1 + W := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ((1 - W)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - W) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 := by
    rw [inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := by
    rw [hinv, inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_unit : IsUnit (1 - W) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 + W, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_inv : ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 - W)⁻¹)ᵀ)⁻¹ =
      (1 - W)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - W) := sem_precision_eq hW_unit isUnit_one
  refine ⟨h1, h2, ?_⟩
  rw [hS_inv]; intro heq; have h01 := congr_fun (congr_fun heq 0) 1; linarith

/-- Counterexample to the uninverted-transpose partial correlation ratio in Lemma 5: on
$n = \mathrm{Fin}\ 2$, with $W = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ and $\Omega = I$,
`partialCorr ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ) 0 1 = 1 / √2`, whereas the uninverted-transpose ratio
equals `-(1 / √2)`. -/
theorem sem_partialCorr_typo_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 - W)⁻¹ * Ω⁻¹ * ((1 - W)⁻¹)ᵀ
    IsDAGWeightMatrix W ∧ Ω.PosDef ∧
      partialCorr S 0 1 = 1 / Real.sqrt 2 ∧
      -(M 0 1) / Real.sqrt (M 0 0 * M 1 1) = -(1 / Real.sqrt 2) ∧
      partialCorr S 0 1 ≠ -(M 0 1) / Real.sqrt (M 0 0 * M 1 1) := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  have hW_dag : IsDAGWeightMatrix W := by
    refine IsStrictlyLowerTriangular.isDAGWeightMatrix ?_
    rw [isStrictlyLowerTriangular_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [W]
  have hΩ_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hinv : (1 - W)⁻¹ = 1 + W := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hSinv : ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 - W)⁻¹)ᵀ)⁻¹ =
      (1 - W)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - W) :=
    sem_precision_eq hW_dag.isUnit_one_sub isUnit_one
  have hP00 : ((1 - W)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - W) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 2 := by
    rw [inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hP11 : ((1 - W)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - W) :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
    rw [inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hP01 : ((1 - W)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (1 - W) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 := by
    rw [inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hpc : partialCorr ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 - W)⁻¹)ᵀ) 0 1 =
      1 / Real.sqrt 2 := by
    rw [partialCorr_def, hSinv, hP00, hP11, hP01]
    norm_num
  have hM00 : ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
    rw [hinv, inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hM11 : ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 2 := by
    rw [hinv, inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM01 : ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := by
    rw [hinv, inv_one, Matrix.mul_one]; simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hMratio :
      -(((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
          Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
        Real.sqrt
          (((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
              Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
            ((1 - W)⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((1 - W)⁻¹)ᵀ :
              Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
        -(1 / Real.sqrt 2) := by
    rw [hM00, hM11, hM01]
    norm_num [neg_div]
  refine ⟨hW_dag, hΩ_pd, hpc, hMratio, ?_⟩
  rw [hpc, hMratio]
  have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
  linarith

/-- For invertible $\Sigma$ with positive diagonal entries,
$(R_\Sigma)^{-1} = \mathrm{diag}(\sqrt{\Sigma_{i,i}})\, \Sigma^{-1}\,
\mathrm{diag}(\sqrt{\Sigma_{i,i}})$. -/
theorem corrMatrix_inv_eq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hUnit : IsUnit S)
    (hdiag : ∀ i : n, 0 < S i i) :
    (corrMatrix S)⁻¹ =
      Matrix.diagonal (fun i ↦ Real.sqrt (S i i)) * S⁻¹ *
        Matrix.diagonal (fun i ↦ Real.sqrt (S i i)) := by
  let D : Matrix n n ℝ := Matrix.diagonal fun i ↦ Real.sqrt (S i i)
  have hCD : corrScaleDiag S * D = 1 := by
    rw [corrScaleDiag_def]; dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : n ↦ (Real.sqrt (S i i))⁻¹ * Real.sqrt (S i i)) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdiag i)).ne'
    rw [h1, Matrix.diagonal_one]
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hUnit
  apply Matrix.inv_eq_right_inv
  calc
    corrMatrix S * (D * S⁻¹ * D) =
        corrScaleDiag S * S * (corrScaleDiag S * D) * S⁻¹ * D := by
      simp [corrMatrix_def, Matrix.mul_assoc]
    _ = corrScaleDiag S * (S * S⁻¹) * D := by rw [hCD, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one, hCD]

/-- Scale invariance of partial correlation under correlation rescaling: for invertible $\Sigma$
with $\Sigma_{i,i} > 0$, `partialCorr (corrMatrix S) i j = partialCorr S i j`. -/
theorem partialCorr_corrMatrix_eq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hUnit : IsUnit S) (hdiag : ∀ i : n, 0 < S i i) (i j : n) :
    partialCorr (corrMatrix S) i j = partialCorr S i j := by
  rw [partialCorr_def, partialCorr_def, corrMatrix_inv_eq hUnit hdiag]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hsi : 0 < Real.sqrt (S i i) := Real.sqrt_pos.mpr (hdiag i)
  have hsj : 0 < Real.sqrt (S j j) := Real.sqrt_pos.mpr (hdiag j)
  have hprod : (Real.sqrt (S i i) * S⁻¹ i i * Real.sqrt (S i i)) *
      (Real.sqrt (S j j) * S⁻¹ j j * Real.sqrt (S j j)) =
      (Real.sqrt (S i i) * Real.sqrt (S j j)) ^ 2 * (S⁻¹ i i * S⁻¹ j j) := by ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hsi hsj).le]
  have hden : Real.sqrt (S i i) * Real.sqrt (S j j) ≠ 0 := (mul_pos hsi hsj).ne'
  calc
    -(Real.sqrt (S i i) * S⁻¹ i j * Real.sqrt (S j j)) /
        (Real.sqrt (S i i) * Real.sqrt (S j j) * Real.sqrt (S⁻¹ i i * S⁻¹ j j)) =
      (Real.sqrt (S i i) * Real.sqrt (S j j)) * (-(S⁻¹ i j)) /
        ((Real.sqrt (S i i) * Real.sqrt (S j j)) * Real.sqrt (S⁻¹ i i * S⁻¹ j j)) := by ring_nf
    _ = -(S⁻¹ i j) / Real.sqrt (S⁻¹ i i * S⁻¹ j j) :=
      mul_div_mul_left (-(S⁻¹ i j)) (Real.sqrt (S⁻¹ i i * S⁻¹ j j)) hden

/-- Scale invariance of `partialCorrMatrix`: for invertible $\Sigma$ with $\Sigma_{i,i} > 0$
and $(\Sigma^{-1})_{i,i} \ge 0$, `partialCorrMatrix (corrMatrix S) = partialCorrMatrix S`. -/
theorem partialCorrMatrix_corrMatrix_eq [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hUnit : IsUnit S) (hdiag : ∀ i : n, 0 < S i i) (hinv : ∀ i : n, 0 ≤ S⁻¹ i i) :
    partialCorrMatrix (corrMatrix S) = partialCorrMatrix S := by
  ext i j
  have hcorr_inv : 0 ≤ (corrMatrix S)⁻¹ i i := by
    rw [corrMatrix_inv_eq hUnit hdiag]; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hsi : 0 ≤ Real.sqrt (S i i) := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hsi (hinv i)) hsi
  rw [partialCorrMatrix_apply hcorr_inv, partialCorrMatrix_apply (hinv i),
    partialCorr_corrMatrix_eq hUnit hdiag i j]

end PartialCorrelations

end Papers.arxiv_2503_09194
