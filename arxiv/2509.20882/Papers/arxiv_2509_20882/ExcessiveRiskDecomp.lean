module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaze Tang, Tianren Peng, Shao-lun Huang,
   "On Theoretical Interpretations of Concept-Based In-Context Learning", arXiv:2509.20882 (v2),
   https://arxiv.org/abs/2509.20882v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20882.Spectrum

/-!
# Exact Excessive Risk Decompositions for CB-ICL

This module formalizes the exact moment identities and excessive-risk decompositions of
Section 4 and Appendices A.2–A.4 of *On Theoretical
Interpretations of Concept-Based In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang,
Tianren Peng, and Shao-lun Huang.

## Main declarations

* `Papers.arxiv_2509_20882.condExpectVec_empMeanF`,
  `Papers.arxiv_2509_20882.condExpectVec_empMeanF_of_hasConceptDecomposition`,
  `Papers.arxiv_2509_20882.secondMomentF_eq_demoEmbMat_tildeBlockA`,
  `Papers.arxiv_2509_20882.sum_demoEmbMat_paddedProbVec_eq`,
  `Papers.arxiv_2509_20882.condExpectVec_hatAlpha`,
  `Papers.arxiv_2509_20882.condExpectVec_hatAlpha_complete`,
  `Papers.arxiv_2509_20882.condExpectVec_hatAlpha_complete_sufficient`.
* `Papers.arxiv_2509_20882.trace_pinv_sum_paddedProbVec`,
  `Papers.arxiv_2509_20882.trace_pinv_sum_paddedProbVec_complete`,
  `Papers.arxiv_2509_20882.trace_inv_sum_paddedProbVec_complete_sufficient`.
* `Papers.arxiv_2509_20882.excessiveRisk_eq_trace_secondMomentF_add`,
  `Papers.arxiv_2509_20882.excessiveRisk_eq_trace_blockCovA_add_norm`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_eq_trace_secondMomentF_sub_add`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_eq_trace_blockCovA_add_norm`,
  `Papers.arxiv_2509_20882.nullBiasVec_dotProduct_self_eq_zero_of_gramF_eq_empGramF`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_sufficient_eq_trace_secondMomentF_sub`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_sufficient_eq_trace_blockCovA`.

## Source correspondence

* Appendix A.2 (`\label{append:theorem1_proof}`, `main.tex`,
  lines 565–700): Lemma A.4 (`condExpectVec_hatAlpha_complete_sufficient`), Corollary A.5
  (`excessiveRisk_complete_sufficient_eq_trace_secondMomentF_sub`), second-moment factorization
  (`secondMomentF_eq_demoEmbMat_tildeBlockA`), Lemma A.6
  (`trace_inv_sum_paddedProbVec_complete_sufficient`), Corollary A.7
  (`excessiveRisk_complete_sufficient_eq_trace_blockCovA`).
* Section 4.2 and Appendix A.3 (`\label{append:theorem2_proof}`, lines 247, 738–860): Lemma A.9
  (`condExpectVec_hatAlpha_complete`), Corollary A.10
  (`excessiveRisk_complete_eq_trace_secondMomentF_sub_add`), Lemma A.11
  (`trace_pinv_sum_paddedProbVec_complete`), Corollary A.12
  (`excessiveRisk_complete_eq_trace_blockCovA_add_norm`), and line 247
  (`nullBiasVec_dotProduct_self_eq_zero_of_gramF_eq_empGramF`).
* Appendix A.4 (`\label{append:theorem3_proof}`, lines 902–1020): Lemma A.14
  (`condExpectVec_hatAlpha`), Corollary A.15 (`excessiveRisk_eq_trace_secondMomentF_add`),
  Lemma A.16 (`trace_pinv_sum_paddedProbVec`), Corollary A.17
  (`excessiveRisk_eq_trace_blockCovA_add_norm`).

## Formalization Notes

* In Appendix A.4 (`arXiv:2509.20882v2`), line 940 of the proof of Corollary A.15 expands
  `\hat{P}_{Y|X}(y \mid x_Q) - P_{Y|X}(y \mid x_Q)` with `+ R(x_Q, y)` instead of `- R(x_Q, y)`.
  Consequently, the two cross-terms linear in `\mathsf{R}(x_Q)` have flipped signs in
  Corollary A.15 (lines 930–931) and inside the squared norm in Corollary A.17 (line 995). Both
  corollaries are formalized here with the repaired signs.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory
open scoped MatrixOrder

/-! ### 1. Matrix, quadratic form, and conditional expectation helpers -/

section Helpers

variable {X : Type*} {M K n : ℕ}

private theorem isHermitian_transpose_eq {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    Hᵀ = H := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hH.eq

private theorem isHermitian_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, isHermitian_transpose_eq hH, dotProduct_comm]

private theorem dotProduct_mulVec_eq_trace_mul_vecMulVec {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (m : ι → ℝ) :
    m ⬝ᵥ (B *ᵥ m) = (B * Matrix.vecMulVec m m).trace := by
  simp only [dotProduct, mulVec, trace, diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem vecMulVec_mulVec {ι₁ ι₂ : Type*} [Fintype ι₂] (u : ι₁ → ℝ) (v w : ι₂ → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp [mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem mul_vecMulVec_mul_transpose {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₃ ι₂ ℝ) (u v : ι₂ → ℝ) :
    A * Matrix.vecMulVec u v * Bᵀ = Matrix.vecMulVec (A *ᵥ u) (B *ᵥ v) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private theorem sum_vecMulVec_sum {ι α : Type*} (s : Finset α) (u v : α → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, Matrix.vecMulVec (u i) (v j)) =
      Matrix.vecMulVec (∑ i ∈ s, u i) (∑ j ∈ s, v j) := by
  ext k₁ k₂
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

private theorem transpose_embMat_mulVec_apply (f : X → Fin M → Fin K → ℝ) (x : X)
    (u : Fin K → ℝ) (y : Fin M) : ((embMat f x)ᵀ *ᵥ u) y = u ⬝ᵥ f x y := by
  simp [mulVec, dotProduct, mul_comm]

private theorem dotProduct_transpose_embMat_mulVec (f : X → Fin M → Fin K → ℝ) (x : X)
    (u v : Fin K → ℝ) :
    ((embMat f x)ᵀ *ᵥ u) ⬝ᵥ ((embMat f x)ᵀ *ᵥ v) = u ⬝ᵥ (gramF f x *ᵥ v) := by
  calc ((embMat f x)ᵀ *ᵥ u) ⬝ᵥ ((embMat f x)ᵀ *ᵥ v)
      = (u ᵥ* embMat f x) ⬝ᵥ ((embMat f x)ᵀ *ᵥ v) := by rw [mulVec_transpose]
    _ = u ⬝ᵥ (gramF f x *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec, ← gramF_def]

private theorem demoResVec_dotProduct_pinv_mulVec
    (f : X → Fin M → Fin K → ℝ) (R : X → Fin M → ℝ) (xSeq : Fin n → X) (w : Fin K → ℝ) :
    demoResVec R xSeq ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ ((empGramF f xSeq).pinv *ᵥ w)) =
      ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)) ⬝ᵥ w := by
  have hP_sym : ((empGramF f xSeq).pinv)ᵀ = (empGramF f xSeq).pinv :=
    isHermitian_transpose_eq (isHermitian_pinv_empGramF f xSeq)
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, ← mulVec_transpose, hP_sym]

private theorem condExpectScalar_add (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g₁ g₂ : (Fin n → Fin M) → ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ g₁ ySeq + g₂ ySeq) =
      condExpectScalar P_Y xSeq g₁ + condExpectScalar P_Y xSeq g₂ := by
  simp only [condExpectScalar_def, mul_add, Finset.sum_add_distrib]

private theorem condExpectScalar_sub (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g₁ g₂ : (Fin n → Fin M) → ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ g₁ ySeq - g₂ ySeq) =
      condExpectScalar P_Y xSeq g₁ - condExpectScalar P_Y xSeq g₂ := by
  simp only [condExpectScalar_def, mul_sub, Finset.sum_sub_distrib]

private theorem condExpectScalar_const_mul (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (c : ℝ) (g : (Fin n → Fin M) → ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ c * g ySeq) = c * condExpectScalar P_Y xSeq g := by
  simp only [condExpectScalar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ySeq _ ↦ by ring

private theorem IsCondProbDist.condExpectScalar_const {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) (c : ℝ) :
    condExpectScalar P_Y xSeq (fun _ ↦ c) = c := by
  simp only [condExpectScalar_def, ← Finset.sum_mul, hPY.sum_demoLabelProb_eq_one, one_mul]

private theorem condExpectScalar_dotProduct_const (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (g : (Fin n → Fin M) → Fin K → ℝ) (w : Fin K → ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ g ySeq ⬝ᵥ w) = condExpectVec P_Y xSeq g ⬝ᵥ w := by
  simp only [dotProduct, condExpectVec_apply, condExpectScalar_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ySeq _ ↦ by ring

private theorem condExpectScalar_trace_mul (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (B : Matrix (Fin K) (Fin K) ℝ) (G : (Fin n → Fin M) → Matrix (Fin K) (Fin K) ℝ) :
    condExpectScalar P_Y xSeq (fun ySeq ↦ (B * G ySeq).trace) =
      (B * condExpectMat P_Y xSeq G).trace := by
  simp only [condExpectScalar_def, condExpectMat_def, Matrix.mul_sum, trace_sum, trace_smul,
    mul_smul_comm, smul_eq_mul]

private theorem empGramF_mulVec_eq (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (alpha : Fin K → ℝ) :
    empGramF f xSeq *ᵥ alpha =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ y : Fin M, (alpha ⬝ᵥ f (xSeq i) y) • f (xSeq i) y := by
  rw [empGramF_eq_sum_gramF, smul_mulVec, sum_mulVec]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gramF_eq_sum_vecMulVec, sum_mulVec]
  refine Finset.sum_congr rfl fun y _ ↦ by rw [vecMulVec_mulVec, dotProduct_comm]

private theorem demoEmbMat_mulVec_demoResVec (f : X → Fin M → Fin K → ℝ)
    (R : X → Fin M → ℝ) (xSeq : Fin n → X) :
    demoEmbMat f xSeq *ᵥ demoResVec R xSeq =
      ∑ i : Fin n, ∑ y : Fin M, R (xSeq i) y • f (xSeq i) y := by
  ext k; simp [mulVec, dotProduct, demoResVec_def, Fintype.sum_prod_type, mul_comm]

end Helpers

/-! ### 2. Conditional moments of empirical embeddings and concept estimator -/

section EstimatorMoments

variable {X : Type*} {M K n : ℕ}

/-- Conditional expectation of the empirical mean embedding `\bar{f}_n(x^n, Y^n)` under
`demoLabelProb`. -/
theorem condExpectVec_empMeanF {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    condExpectVec P_Y xSeq (empMeanF f xSeq) =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ y : Fin M, P_Y (xSeq i) y • f (xSeq i) y := by
  ext k; rw [condExpectVec_apply]
  simp only [empMeanF_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [condExpectScalar_const_mul]; congr 1
  have hsum : ∀ (s : Finset (Fin n)),
      condExpectScalar P_Y xSeq (fun ySeq ↦ ∑ i ∈ s, f (xSeq i) (ySeq i) k) =
        ∑ i ∈ s, condExpectScalar P_Y xSeq (fun ySeq ↦ f (xSeq i) (ySeq i) k) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [condExpectScalar_def]
    | cons i s hi ih => simp_rw [Finset.sum_cons, condExpectScalar_add, ih]
  rw [hsum Finset.univ]
  exact Finset.sum_congr rfl fun i _ ↦ hPY.condExpectScalar_coord xSeq i (fun y ↦ f (xSeq i) y k)

/-- Decomposition of the normalized sum `\frac{1}{n} \sum_{i=1}^n f(x^n) v_i` under
`HasConceptDecomposition P_Y f alpha R`. -/
theorem sum_demoEmbMat_paddedProbVec_eq
    {P_Y : X → Fin M → ℝ} {f : X → Fin M → Fin K → ℝ}
    {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) :
    ((n : ℝ)⁻¹) • ∑ i : Fin n, (demoEmbMat f xSeq *ᵥ paddedProbVec P_Y xSeq i) =
      empGramF f xSeq *ᵥ alpha + ((n : ℝ)⁻¹) • (demoEmbMat f xSeq *ᵥ demoResVec R xSeq) := by
  simp_rw [demoEmbMat_mulVec_paddedProbVec]
  rw [empGramF_mulVec_eq, demoEmbMat_mulVec_demoResVec, ← smul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by rw [hDecomp (xSeq i) y, add_smul]

/-- Under `HasConceptDecomposition P_Y f alpha R`, the conditional expectation of
`\bar{f}_n(x^n, Y^n)` equals
`\mathbf{F}_n(x^n) \underline{\alpha} + \frac{1}{n} f(x^n) \mathsf{R}(x^n)`. -/
theorem condExpectVec_empMeanF_of_hasConceptDecomposition
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) :
    condExpectVec P_Y xSeq (empMeanF f xSeq) =
      empGramF f xSeq *ᵥ alpha + ((n : ℝ)⁻¹) • (demoEmbMat f xSeq *ᵥ demoResVec R xSeq) := by
  rw [condExpectVec_empMeanF hPY, ← sum_demoEmbMat_paddedProbVec_eq hDecomp xSeq]
  simp_rw [demoEmbMat_mulVec_paddedProbVec]

/-- Factorization of the empirical mean second-moment matrix:
`\mathsf{F}(x^n) = \frac{1}{n^2} f(x^n) \tilde{\mathbf{A}}(x^n) f^\top(x^n)`. -/
theorem secondMomentF_eq_demoEmbMat_tildeBlockA {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    secondMomentF P_Y f xSeq =
      (((n : ℝ) ^ 2)⁻¹) • (demoEmbMat f xSeq * tildeBlockA P_Y xSeq * (demoEmbMat f xSeq)ᵀ) := by
  ext k₁ k₂
  have hLHS : secondMomentF P_Y f xSeq k₁ k₂ =
      (((n : ℝ) ^ 2)⁻¹) * ∑ i : Fin n, ∑ j : Fin n,
        condExpectScalar P_Y xSeq (fun ySeq ↦ f (xSeq i) (ySeq i) k₁ * f (xSeq j) (ySeq j) k₂) := by
    simp only [secondMomentF_def, condExpectMat_def, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, empMeanF_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      condExpectScalar_def]
    have h_inner : ∀ ySeq : Fin n → Fin M,
        demoLabelProb P_Y xSeq ySeq * (((n : ℝ)⁻¹ * ∑ i : Fin n, f (xSeq i) (ySeq i) k₁) *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, f (xSeq j) (ySeq j) k₂)) =
        ∑ i : Fin n, ∑ j : Fin n, (((n : ℝ) ^ 2)⁻¹) *
          (demoLabelProb P_Y xSeq ySeq * (f (xSeq i) (ySeq i) k₁ * f (xSeq j) (ySeq j) k₂)) := by
      intro ySeq
      calc demoLabelProb P_Y xSeq ySeq * (((n : ℝ)⁻¹ * ∑ i : Fin n, f (xSeq i) (ySeq i) k₁) *
            ((n : ℝ)⁻¹ * ∑ j : Fin n, f (xSeq j) (ySeq j) k₂))
          = (∑ i : Fin n, f (xSeq i) (ySeq i) k₁) *
              (demoLabelProb P_Y xSeq ySeq * (((n : ℝ) ^ 2)⁻¹) *
                ∑ j : Fin n, f (xSeq j) (ySeq j) k₂) := by ring
        _ = ∑ i : Fin n, f (xSeq i) (ySeq i) k₁ *
              (demoLabelProb P_Y xSeq ySeq * (((n : ℝ) ^ 2)⁻¹) *
                ∑ j : Fin n, f (xSeq j) (ySeq j) k₂) := Finset.sum_mul _ _ _
        _ = ∑ i : Fin n, ∑ j : Fin n, (((n : ℝ) ^ 2)⁻¹) *
              (demoLabelProb P_Y xSeq ySeq *
                (f (xSeq i) (ySeq i) k₁ * f (xSeq j) (ySeq j) k₂)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h_inner]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hTerm : ∀ i j : Fin n,
      condExpectScalar P_Y xSeq (fun ySeq ↦ f (xSeq i) (ySeq i) k₁ * f (xSeq j) (ySeq j) k₂) =
      (if i = j then ∑ y : Fin M, P_Y (xSeq i) y * (f (xSeq i) y k₁ * f (xSeq i) y k₂) else 0) +
      (∑ y : Fin M, P_Y (xSeq i) y * f (xSeq i) y k₁) *
        (∑ y : Fin M, P_Y (xSeq j) y * f (xSeq j) y k₂) -
      (if i = j then (∑ y : Fin M, P_Y (xSeq i) y * f (xSeq i) y k₁) *
        (∑ y : Fin M, P_Y (xSeq i) y * f (xSeq i) y k₂) else 0) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, add_sub_cancel_right]
      exact hPY.condExpectScalar_coord xSeq i (fun y ↦ f (xSeq i) y k₁ * f (xSeq i) y k₂)
    · simp only [hij, ↓reduceIte, zero_add, sub_zero]
      exact hPY.condExpectScalar_pair_ne xSeq hij
        (fun y ↦ f (xSeq i) y k₁) (fun y ↦ f (xSeq j) y k₂)
  have hDiag :
      (demoEmbMat f xSeq * Matrix.diagonal (fun p : Fin n × Fin M ↦ P_Y (xSeq p.1) p.2) *
        (demoEmbMat f xSeq)ᵀ) k₁ k₂ =
      ∑ i : Fin n, ∑ y : Fin M, P_Y (xSeq i) y * (f (xSeq i) y k₁ * f (xSeq i) y k₂) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, demoEmbMat_apply, transpose_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single y]
      · simp [mul_left_comm, mul_comm]
      · intro y' _ hy'; simp [hy']
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      have hne : (i', y') ≠ (i, y) := fun h ↦ hi' (congrArg Prod.fst h)
      simp [hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hOuter : ∀ i j : Fin n,
      (demoEmbMat f xSeq * Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j) *
        (demoEmbMat f xSeq)ᵀ) k₁ k₂ =
      (∑ y : Fin M, P_Y (xSeq i) y * f (xSeq i) y k₁) *
        (∑ y : Fin M, P_Y (xSeq j) y * f (xSeq j) y k₂) := fun i j ↦ by
    rw [mul_vecMulVec_mul_transpose, Matrix.vecMulVec_apply,
      demoEmbMat_mulVec_paddedProbVec, demoEmbMat_mulVec_paddedProbVec]
    simp [Finset.sum_apply, smul_eq_mul]
  have hRHS_expand :
      demoEmbMat f xSeq * tildeBlockA P_Y xSeq * (demoEmbMat f xSeq)ᵀ =
        demoEmbMat f xSeq * Matrix.diagonal (fun p : Fin n × Fin M ↦ P_Y (xSeq p.1) p.2) *
          (demoEmbMat f xSeq)ᵀ +
        (∑ i : Fin n, ∑ j : Fin n, demoEmbMat f xSeq *
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j) *
          (demoEmbMat f xSeq)ᵀ) -
        ∑ i : Fin n, demoEmbMat f xSeq *
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq i) *
          (demoEmbMat f xSeq)ᵀ := by
    rw [tildeBlockA_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [hLHS]; simp_rw [hTerm]; simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1; rw [hRHS_expand]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, hDiag, hOuter,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Conditional expectation of the concept estimator `\underline{\hat{\alpha}}(x^n, Y^n)` in the
general incomplete and insufficient model. -/
theorem condExpectVec_hatAlpha {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) :
    condExpectVec P_Y xSeq (hatAlpha f xSeq) =
      ((empGramF f xSeq).pinv * empGramF f xSeq) *ᵥ alpha +
        ((n : ℝ)⁻¹) • ((empGramF f xSeq).pinv *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)) := by
  change condExpectVec P_Y xSeq (fun ySeq ↦ (empGramF f xSeq).pinv *ᵥ empMeanF f xSeq ySeq) = _
  rw [← mulVec_condExpectVec, condExpectVec_empMeanF_of_hasConceptDecomposition hPY hDecomp,
    mulVec_add, mulVec_smul, mulVec_mulVec]

/-- Conditional expectation of the concept estimator `\underline{\hat{\alpha}}(x^n, Y^n)` in a
complete model (`R = 0`). -/
theorem condExpectVec_hatAlpha_complete {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) (xSeq : Fin n → X) :
    condExpectVec P_Y xSeq (hatAlpha f xSeq) =
      ((empGramF f xSeq).pinv * empGramF f xSeq) *ᵥ alpha := by
  have h := condExpectVec_hatAlpha hPY hComp.hasConceptDecomposition_zero xSeq
  have hres : demoResVec (fun (_ : X) (_ : Fin M) ↦ (0 : ℝ)) xSeq = 0 := rfl
  simpa [hres] using h

/-- Conditional expectation of the concept estimator `\underline{\hat{\alpha}}(x^n, Y^n)` in a
complete model with sufficient prompt demonstrations (`\mathbf{F}_n(x^n)` invertible). -/
theorem condExpectVec_hatAlpha_complete_sufficient {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) :
    condExpectVec P_Y xSeq (hatAlpha f xSeq) = alpha := by
  have hUnit : IsUnit (empGramF f xSeq).det := (isUnit_iff_isUnit_det (empGramF f xSeq)).mp hSuf
  rw [condExpectVec_hatAlpha_complete hPY hComp xSeq, hSuf.pinv_empGramF_eq_inv,
    Matrix.nonsing_inv_mul _ hUnit, one_mulVec]

end EstimatorMoments

/-! ### 3. Mean outer-product trace identities (Lemmas A.16, A.11, A.6) -/

section TraceIdentities

variable {X : Type*} {M K n : ℕ}

/-- Factored quadratic-form identity for the trace of the outer-product sum
`\sum_{i, j} v_i v_j^\top` against
`\mathbf{F}_n^\dagger(x^n) \mathbf{G} \mathbf{F}_n^\dagger(x^n)` for any matrix `\mathbf{G}`. -/
theorem trace_pinv_sum_paddedProbVec_factored
    {P_Y : X → Fin M → ℝ} {f : X → Fin M → Fin K → ℝ}
    {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R)
    (xSeq : Fin n → X) (G : Matrix (Fin K) (Fin K) ℝ) :
    let P := (empGramF f xSeq).pinv
    let u := (P * empGramF f xSeq) *ᵥ alpha +
      ((n : ℝ)⁻¹) • (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq))
    (((n : ℝ) ^ 2)⁻¹) * (P * G * P * demoEmbMat f xSeq *
      (∑ i : Fin n, ∑ j : Fin n,
        Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
      (demoEmbMat f xSeq)ᵀ).trace = u ⬝ᵥ (G *ᵥ u) := by
  intro P u
  let s : Fin K → ℝ := ∑ i : Fin n, demoEmbMat f xSeq *ᵥ paddedProbVec P_Y xSeq i
  have hMat : demoEmbMat f xSeq * (∑ i : Fin n, ∑ j : Fin n,
      Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
      (demoEmbMat f xSeq)ᵀ = Matrix.vecMulVec s s := by
    rw [sum_vecMulVec_sum, mul_vecMulVec_mul_transpose, mulVec_sum]
  have h_ns := sum_demoEmbMat_paddedProbVec_eq hDecomp xSeq
  have hP_ns : P *ᵥ (((n : ℝ)⁻¹) • s) = u := by
    dsimp [u, s]; rw [h_ns, mulVec_add, mulVec_smul, mulVec_mulVec]
  have h_scale : (((n : ℝ) ^ 2)⁻¹) • Matrix.vecMulVec s s =
      Matrix.vecMulVec (((n : ℝ)⁻¹) • s) (((n : ℝ)⁻¹) • s) := by
    ext k₁ k₂
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hP_sym : Pᵀ = P := isHermitian_transpose_eq (isHermitian_pinv_empGramF f xSeq)
  calc (((n : ℝ) ^ 2)⁻¹) * (P * G * P * demoEmbMat f xSeq *
        (∑ i : Fin n, ∑ j : Fin n,
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
        (demoEmbMat f xSeq)ᵀ).trace
      = ((P * G * P) * ((((n : ℝ) ^ 2)⁻¹) • (demoEmbMat f xSeq *
          (∑ i : Fin n, ∑ j : Fin n,
            Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
          (demoEmbMat f xSeq)ᵀ))).trace := by simp [Matrix.mul_assoc, trace_smul, smul_eq_mul]
    _ = ((P * G * P) * Matrix.vecMulVec (((n : ℝ)⁻¹) • s) (((n : ℝ)⁻¹) • s)).trace := by
        rw [hMat, h_scale]
    _ = (((n : ℝ)⁻¹) • s) ⬝ᵥ ((P * G * P) *ᵥ (((n : ℝ)⁻¹) • s)) :=
        (dotProduct_mulVec_eq_trace_mul_vecMulVec (P * G * P) (((n : ℝ)⁻¹) • s)).symm
    _ = (P *ᵥ (((n : ℝ)⁻¹) • s)) ⬝ᵥ (G *ᵥ (P *ᵥ (((n : ℝ)⁻¹) • s))) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP_sym]
    _ = u ⬝ᵥ (G *ᵥ u) := by rw [hP_ns]

/-- Trace identity for the outer-product sum `\sum_{i, j} v_i v_j^\top` against
`\mathbf{F}_n^\dagger(x^n)\mathbf{F}(x_Q)\mathbf{F}_n^\dagger(x^n)` in the general incomplete
and insufficient model. -/
theorem trace_pinv_sum_paddedProbVec
    {P_Y : X → Fin M → ℝ} {f : X → Fin M → Fin K → ℝ}
    {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    let a₁ := (P * empGramF f xSeq) *ᵥ alpha
    (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P * demoEmbMat f xSeq *
      (∑ i : Fin n, ∑ j : Fin n,
        Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
      (demoEmbMat f xSeq)ᵀ).trace =
      a₁ ⬝ᵥ (gramF f x_Q *ᵥ a₁) +
        2 * ((n : ℝ)⁻¹) *
          (demoResVec R xSeq ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (gramF f x_Q *ᵥ a₁)))) +
        (((n : ℝ) ^ 2)⁻¹) *
          (demoResVec R xSeq ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ
            (P *ᵥ (gramF f x_Q *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))))) := by
  intro P a₁
  rw [trace_pinv_sum_paddedProbVec_factored hDecomp xSeq (gramF f x_Q)]
  let a₂ : Fin K → ℝ := P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)
  have hcomm : a₁ ⬝ᵥ (gramF f x_Q *ᵥ a₂) = a₂ ⬝ᵥ (gramF f x_Q *ᵥ a₁) :=
    isHermitian_dotProduct_mulVec_comm (isHermitian_gramF f x_Q) a₁ a₂
  rw [demoResVec_dotProduct_pinv_mulVec f R xSeq (gramF f x_Q *ᵥ a₁),
    demoResVec_dotProduct_pinv_mulVec f R xSeq (gramF f x_Q *ᵥ a₂)]
  change (a₁ + ((n : ℝ)⁻¹) • a₂) ⬝ᵥ (gramF f x_Q *ᵥ (a₁ + ((n : ℝ)⁻¹) • a₂)) =
    a₁ ⬝ᵥ (gramF f x_Q *ᵥ a₁) + 2 * ((n : ℝ)⁻¹) * (a₂ ⬝ᵥ (gramF f x_Q *ᵥ a₁)) +
      (((n : ℝ) ^ 2)⁻¹) * (a₂ ⬝ᵥ (gramF f x_Q *ᵥ a₂))
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm]; ring

/-- Trace identity for the outer-product sum `\sum_{i, j} v_i v_j^\top` against
`\mathbf{F}_n^\dagger(x^n)\mathbf{F}(x_Q)\mathbf{F}_n^\dagger(x^n)` in a complete model
(`R = 0`). -/
theorem trace_pinv_sum_paddedProbVec_complete
    {P_Y : X → Fin M → ℝ} {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    let a₁ := (P * empGramF f xSeq) *ᵥ alpha
    (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P * demoEmbMat f xSeq *
      (∑ i : Fin n, ∑ j : Fin n,
        Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
      (demoEmbMat f xSeq)ᵀ).trace = a₁ ⬝ᵥ (gramF f x_Q *ᵥ a₁) := by
  intro P a₁
  have h := trace_pinv_sum_paddedProbVec hComp.hasConceptDecomposition_zero xSeq x_Q
  dsimp only at h
  have hres : demoResVec (fun (_ : X) (_ : Fin M) ↦ (0 : ℝ)) xSeq = 0 := rfl
  simp only [hres, zero_dotProduct, mul_zero, add_zero] at h
  exact h

/-- Trace identity for the outer-product sum `\sum_{i, j} v_i v_j^\top` against
`\mathbf{F}_n^{-1}(x^n)\mathbf{F}(x_Q)\mathbf{F}_n^{-1}(x^n)` in a complete model with
sufficient prompt demonstrations (`\mathbf{F}_n(x^n)` invertible). -/
theorem trace_inv_sum_paddedProbVec_complete_sufficient
    {P_Y : X → Fin M → ℝ} {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) (x_Q : X) :
    (((n : ℝ) ^ 2)⁻¹) * ((empGramF f xSeq)⁻¹ * gramF f x_Q * (empGramF f xSeq)⁻¹ *
      demoEmbMat f xSeq * (∑ i : Fin n, ∑ j : Fin n,
        Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
      (demoEmbMat f xSeq)ᵀ).trace = alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha) := by
  have hUnit : IsUnit (empGramF f xSeq).det := (isUnit_iff_isUnit_det (empGramF f xSeq)).mp hSuf
  have h := trace_pinv_sum_paddedProbVec_complete hComp xSeq x_Q
  dsimp only at h
  rw [hSuf.pinv_empGramF_eq_inv, Matrix.nonsing_inv_mul _ hUnit, one_mulVec] at h
  exact h

end TraceIdentities

/-! ### 4. Exact excessive risk decompositions (Corollaries A.15, A.17, A.10, A.12, A.5, A.7) -/

section ExcessiveRiskDecompositions

variable {X : Type*} {M K n : ℕ}

private theorem mseRisk_eq_of_hasConceptDecomposition
    {P_Y : X → Fin M → ℝ} {f : X → Fin M → Fin K → ℝ}
    {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R)
    (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    mseRisk P_Y f xSeq ySeq x_Q =
      ((P * gramF f x_Q * P) *
        Matrix.vecMulVec (empMeanF f xSeq ySeq) (empMeanF f xSeq ySeq)).trace -
      2 * (hatAlpha f xSeq ySeq ⬝ᵥ (gramF f x_Q *ᵥ alpha)) +
      (alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha)) -
      2 * (hatAlpha f xSeq ySeq ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q)) +
      2 * (alpha ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q)) + ∑ y : Fin M, (R x_Q y) ^ 2 := by
  intro P
  have hP_sym : Pᵀ = P := isHermitian_transpose_eq (isHermitian_pinv_empGramF f xSeq)
  let a_hat := hatAlpha f xSeq ySeq
  have h_quad_hat : a_hat ⬝ᵥ (gramF f x_Q *ᵥ a_hat) =
      ((P * gramF f x_Q * P) *
        Matrix.vecMulVec (empMeanF f xSeq ySeq) (empMeanF f xSeq ySeq)).trace := by
    calc a_hat ⬝ᵥ (gramF f x_Q *ᵥ a_hat)
        = (gramF f x_Q *ᵥ (P *ᵥ empMeanF f xSeq ySeq)) ⬝ᵥ (P *ᵥ empMeanF f xSeq ySeq) :=
          dotProduct_comm _ _
      _ = empMeanF f xSeq ySeq ⬝ᵥ ((P * gramF f x_Q * P) *ᵥ empMeanF f xSeq ySeq) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hP_sym, dotProduct_comm,
            mulVec_mulVec, mulVec_mulVec]
      _ = ((P * gramF f x_Q * P) *
            Matrix.vecMulVec (empMeanF f xSeq ySeq) (empMeanF f xSeq ySeq)).trace :=
          dotProduct_mulVec_eq_trace_mul_vecMulVec _ _
  have h_term : ∀ y : Fin M, (hatPY f xSeq ySeq x_Q y - P_Y x_Q y) ^ 2 =
      (((embMat f x_Q)ᵀ *ᵥ a_hat) y) ^ 2 -
        2 * (((embMat f x_Q)ᵀ *ᵥ a_hat) y * ((embMat f x_Q)ᵀ *ᵥ alpha) y) +
        (((embMat f x_Q)ᵀ *ᵥ alpha) y) ^ 2 -
        2 * (((embMat f x_Q)ᵀ *ᵥ a_hat) y * resVec R x_Q y) +
        2 * (((embMat f x_Q)ᵀ *ᵥ alpha) y * resVec R x_Q y) + (R x_Q y) ^ 2 := fun y ↦ by
    rw [hatPY_def, hDecomp x_Q y, ← transpose_embMat_mulVec_apply f x_Q a_hat y,
      ← transpose_embMat_mulVec_apply f x_Q alpha y, resVec_def]; ring
  have h1 : (∑ y : Fin M, (((embMat f x_Q)ᵀ *ᵥ a_hat) y) ^ 2) =
      a_hat ⬝ᵥ (gramF f x_Q *ᵥ a_hat) := by
    rw [← dotProduct_transpose_embMat_mulVec]; simp only [dotProduct, sq]
  have h2 : (∑ y : Fin M, ((embMat f x_Q)ᵀ *ᵥ a_hat) y * ((embMat f x_Q)ᵀ *ᵥ alpha) y) =
      a_hat ⬝ᵥ (gramF f x_Q *ᵥ alpha) := dotProduct_transpose_embMat_mulVec f x_Q a_hat alpha
  have h3 : (∑ y : Fin M, (((embMat f x_Q)ᵀ *ᵥ alpha) y) ^ 2) =
      alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha) := by
    rw [← dotProduct_transpose_embMat_mulVec]; simp only [dotProduct, sq]
  have h4 : (∑ y : Fin M, ((embMat f x_Q)ᵀ *ᵥ a_hat) y * resVec R x_Q y) =
      a_hat ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q) := by
    change ((embMat f x_Q)ᵀ *ᵥ a_hat) ⬝ᵥ resVec R x_Q = _
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h5 : (∑ y : Fin M, ((embMat f x_Q)ᵀ *ᵥ alpha) y * resVec R x_Q y) =
      alpha ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q) := by
    change ((embMat f x_Q)ᵀ *ᵥ alpha) ⬝ᵥ resVec R x_Q = _
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [mseRisk_def]
  simp only [h_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h4, h5, h_quad_hat]

/-- Decomposition of the conditional excessive risk `excessiveRisk P_Y f xSeq x_Q` in terms of
the second-moment matrix `secondMomentF P_Y f xSeq` in the general incomplete and insufficient
model. -/
theorem excessiveRisk_eq_trace_secondMomentF_add
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    excessiveRisk P_Y f xSeq x_Q =
      (P * gramF f x_Q * P * secondMomentF P_Y f xSeq).trace -
        2 * (alpha ⬝ᵥ (gramF f x_Q *ᵥ ((P * empGramF f xSeq) *ᵥ alpha))) +
        (alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha)) -
        2 * ((n : ℝ)⁻¹) *
          (demoResVec R xSeq ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (gramF f x_Q *ᵥ alpha)))) +
        2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha))) -
        2 * ((n : ℝ)⁻¹) *
          (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))) +
        ∑ y : Fin M, (R x_Q y) ^ 2 := by
  intro P; rw [excessiveRisk_def]
  simp_rw [mseRisk_eq_of_hasConceptDecomposition hDecomp xSeq _ x_Q]
  rw [condExpectScalar_add, condExpectScalar_add, condExpectScalar_sub,
    condExpectScalar_add, condExpectScalar_sub, condExpectScalar_trace_mul, ← secondMomentF_def,
    condExpectScalar_const_mul, condExpectScalar_dotProduct_const, hPY.condExpectScalar_const,
    condExpectScalar_const_mul, condExpectScalar_dotProduct_const,
    hPY.condExpectScalar_const, hPY.condExpectScalar_const,
    condExpectVec_hatAlpha hPY hDecomp xSeq]
  let a₁ : Fin K → ℝ := (P * empGramF f xSeq) *ᵥ alpha
  let a₂ : Fin K → ℝ := P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)
  have h_term1 : (a₁ + ((n : ℝ)⁻¹) • a₂) ⬝ᵥ (gramF f x_Q *ᵥ alpha) =
      alpha ⬝ᵥ (gramF f x_Q *ᵥ a₁) + ((n : ℝ)⁻¹) *
        (demoResVec R xSeq ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (gramF f x_Q *ᵥ alpha)))) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul,
      isHermitian_dotProduct_mulVec_comm (isHermitian_gramF f x_Q) a₁ alpha,
      demoResVec_dotProduct_pinv_mulVec f R xSeq (gramF f x_Q *ᵥ alpha)]
  have h_term2 :
      -2 * ((a₁ + ((n : ℝ)⁻¹) • a₂) ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q)) +
        2 * (alpha ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q)) =
      2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha))) -
        2 * ((n : ℝ)⁻¹) * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ a₂)) := by
    have h_null : alpha - a₁ = nullProjF f xSeq *ᵥ alpha := by
      dsimp [a₁, P]; rw [nullProjF_def, sub_mulVec, one_mulVec]
    have h_emb : ∀ u : Fin K → ℝ, u ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q) =
        resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ u) := fun u ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul,
      h_emb a₁, h_emb a₂, h_emb alpha, ← h_null, mulVec_sub, dotProduct_sub]; ring
  change (P * gramF f x_Q * P * secondMomentF P_Y f xSeq).trace -
      2 * ((a₁ + ((n : ℝ)⁻¹) • a₂) ⬝ᵥ (gramF f x_Q *ᵥ alpha)) +
      (alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha)) -
      2 * ((a₁ + ((n : ℝ)⁻¹) • a₂) ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q)) +
      2 * (alpha ⬝ᵥ (embMat f x_Q *ᵥ resVec R x_Q)) + ∑ y : Fin M, (R x_Q y) ^ 2 = _
  rw [h_term1]; linarith [h_term2]

/-- Simplified decomposition of the conditional excessive risk `excessiveRisk P_Y f xSeq x_Q`
in terms of the block covariance matrix `blockCovA P_Y xSeq` and the squared Euclidean norm of
the bias-plus-residual vector in the general incomplete and insufficient model. -/
theorem excessiveRisk_eq_trace_blockCovA_add_norm
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    let biasVec : Fin M → ℝ :=
      (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) + resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))
    excessiveRisk P_Y f xSeq x_Q =
      (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P *
        demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace +
      (biasVec ⬝ᵥ biasVec) := by
  intro P biasVec
  rw [excessiveRisk_eq_trace_secondMomentF_add hPY hDecomp xSeq x_Q,
    secondMomentF_eq_demoEmbMat_tildeBlockA hPY f xSeq, tildeBlockA_eq_blockCovA_add_sum]
  have h_trace_split :
      (P * gramF f x_Q * P * ((((n : ℝ) ^ 2)⁻¹) • (demoEmbMat f xSeq *
        (blockCovA P_Y xSeq + ∑ i : Fin n, ∑ j : Fin n,
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
        (demoEmbMat f xSeq)ᵀ))).trace =
      (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P *
        demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace +
      (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P * demoEmbMat f xSeq *
        (∑ i : Fin n, ∑ j : Fin n,
          Matrix.vecMulVec (paddedProbVec P_Y xSeq i) (paddedProbVec P_Y xSeq j)) *
        (demoEmbMat f xSeq)ᵀ).trace := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, trace_add, mul_add]
    simp only [Matrix.mul_assoc]
  rw [h_trace_split, trace_pinv_sum_paddedProbVec hDecomp xSeq x_Q]
  let a₁ : Fin K → ℝ := (P * empGramF f xSeq) *ᵥ alpha
  let a₂ : Fin K → ℝ := P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)
  let u : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ alpha
  let v₁ : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ a₁
  let v₂ : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ a₂
  let r : Fin M → ℝ := resVec R x_Q
  have h_u_sub_v₁ : u - v₁ = (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) := by
    dsimp [u, v₁, a₁, P]; rw [← mulVec_sub, nullProjF_def, sub_mulVec, one_mulVec]
  have h_a₁_a₁ := (dotProduct_transpose_embMat_mulVec f x_Q a₁ a₁).symm
  have h_a_a₁ := (dotProduct_transpose_embMat_mulVec f x_Q alpha a₁).symm
  have h_a_a := (dotProduct_transpose_embMat_mulVec f x_Q alpha alpha).symm
  have h_a₂_dot : ∀ w : Fin K → ℝ,
      demoResVec R xSeq ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (gramF f x_Q *ᵥ w))) =
        v₂ ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ w) := fun w ↦ by
    rw [demoResVec_dotProduct_pinv_mulVec f R xSeq (gramF f x_Q *ᵥ w),
      ← dotProduct_transpose_embMat_mulVec f x_Q a₂ w]
  have h_r_r : (∑ y : Fin M, (R x_Q y) ^ 2) = r ⬝ᵥ r := by simp only [r, resVec_def, dotProduct, sq]
  have h_quad_id :
      (v₁ ⬝ᵥ v₁ + 2 * ((n : ℝ)⁻¹) * (v₂ ⬝ᵥ v₁) + (((n : ℝ) ^ 2)⁻¹) * (v₂ ⬝ᵥ v₂)) -
        2 * (u ⬝ᵥ v₁) + (u ⬝ᵥ u) - 2 * ((n : ℝ)⁻¹) * (v₂ ⬝ᵥ u) +
        2 * (r ⬝ᵥ (u - v₁)) - 2 * ((n : ℝ)⁻¹) * (r ⬝ᵥ v₂) + (r ⬝ᵥ r) = biasVec ⬝ᵥ biasVec := by
    have h_bias_eq : biasVec = (u - v₁) + r - ((n : ℝ)⁻¹) • v₂ := by
      dsimp [biasVec, v₂, a₂, r]; rw [h_u_sub_v₁]
    rw [h_bias_eq]
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h_a₁_a₁, h_a_a₁, h_a_a, h_a₂_dot a₁, h_a₂_dot a₂, h_a₂_dot alpha, ← h_u_sub_v₁, h_r_r]
  change (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P * demoEmbMat f xSeq * blockCovA P_Y xSeq *
      (demoEmbMat f xSeq)ᵀ).trace +
    (v₁ ⬝ᵥ v₁ + 2 * ((n : ℝ)⁻¹) * (v₂ ⬝ᵥ v₁) + (((n : ℝ) ^ 2)⁻¹) * (v₂ ⬝ᵥ v₂)) -
    2 * (u ⬝ᵥ v₁) + (u ⬝ᵥ u) - 2 * ((n : ℝ)⁻¹) * (v₂ ⬝ᵥ u) +
    2 * (r ⬝ᵥ (u - v₁)) - 2 * ((n : ℝ)⁻¹) * (r ⬝ᵥ v₂) + (r ⬝ᵥ r) = _
  linarith [h_quad_id]

/-- Decomposition of the conditional excessive risk `excessiveRisk P_Y f xSeq x_Q` in terms of
`secondMomentF P_Y f xSeq` in a complete model (`R = 0`). -/
theorem excessiveRisk_complete_eq_trace_secondMomentF_sub_add
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    excessiveRisk P_Y f xSeq x_Q =
      (P * gramF f x_Q * P * secondMomentF P_Y f xSeq).trace -
        2 * (alpha ⬝ᵥ (gramF f x_Q *ᵥ ((P * empGramF f xSeq) *ᵥ alpha))) +
        (alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha)) := by
  intro P
  have h := excessiveRisk_eq_trace_secondMomentF_add hPY
    hComp.hasConceptDecomposition_zero xSeq x_Q
  dsimp only at h
  have hres1 : demoResVec (fun (_ : X) (_ : Fin M) ↦ (0 : ℝ)) xSeq = 0 := rfl
  have hres2 : resVec (fun (_ : X) (_ : Fin M) ↦ (0 : ℝ)) x_Q = 0 := rfl
  rw [hres1, hres2] at h; simpa using h

/-- Simplified decomposition of the conditional excessive risk `excessiveRisk P_Y f xSeq x_Q`
in a complete model (`R = 0`) into the block-covariance trace term and the null-space penalty
`\|f^\top(x_Q)\mathbf{F}_n^\perp(x^n)\underline{\alpha}\|^2`. -/
theorem excessiveRisk_complete_eq_trace_blockCovA_add_norm
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    let nullBiasVec : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha)
    excessiveRisk P_Y f xSeq x_Q =
      (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P *
        demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace +
      (nullBiasVec ⬝ᵥ nullBiasVec) := by
  intro P nullBiasVec
  have h := excessiveRisk_eq_trace_blockCovA_add_norm hPY
    hComp.hasConceptDecomposition_zero xSeq x_Q
  dsimp only at h
  have hres1 : demoResVec (fun (_ : X) (_ : Fin M) ↦ (0 : ℝ)) xSeq = 0 := rfl
  have hres2 : resVec (fun (_ : X) (_ : Fin M) ↦ (0 : ℝ)) x_Q = 0 := rfl
  rw [hres1, hres2, mulVec_zero, mulVec_zero, mulVec_zero, smul_zero, add_zero, sub_zero] at h
  exact h

/-- The null-space projector `nullProjF f xSeq` annihilates `empGramF f xSeq` from the right:
`empGramF f xSeq * nullProjF f xSeq = 0`. -/
theorem empGramF_mul_nullProjF (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    empGramF f xSeq * nullProjF f xSeq = 0 :=
  PaperLib.Matrix.mul_pinvNullProj (empGramF f xSeq)

/-- When the query Gram matrix equals the empirical demonstration Gram matrix
(`\mathbf{F}(x_Q) = \mathbf{F}_n(x^n)`), the insufficiency penalty term
`\|f^\top(x_Q)\mathbf{F}_n^\perp(x^n)\underline{\alpha}\|^2` vanishes. -/
theorem nullBiasVec_dotProduct_self_eq_zero_of_gramF_eq_empGramF
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X) (alpha : Fin K → ℝ)
    (hEq : gramF f x_Q = empGramF f xSeq) :
    let nullBiasVec : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha)
    nullBiasVec ⬝ᵥ nullBiasVec = 0 := by
  intro nullBiasVec; dsimp [nullBiasVec]
  rw [dotProduct_transpose_embMat_mulVec, hEq, mulVec_mulVec,
    empGramF_mul_nullProjF, zero_mulVec, dotProduct_zero]

/-- Decomposition of the conditional excessive risk `excessiveRisk P_Y f xSeq x_Q` in terms of
`secondMomentF P_Y f xSeq` in a complete model with sufficient demonstrations
(`\mathbf{F}_n(x^n)` invertible). -/
theorem excessiveRisk_complete_sufficient_eq_trace_secondMomentF_sub
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) (x_Q : X) :
    excessiveRisk P_Y f xSeq x_Q =
      ((empGramF f xSeq)⁻¹ * gramF f x_Q * (empGramF f xSeq)⁻¹ *
        secondMomentF P_Y f xSeq).trace - (alpha ⬝ᵥ (gramF f x_Q *ᵥ alpha)) := by
  have hUnit : IsUnit (empGramF f xSeq).det := (isUnit_iff_isUnit_det (empGramF f xSeq)).mp hSuf
  have h := excessiveRisk_complete_eq_trace_secondMomentF_sub_add hPY hComp xSeq x_Q
  dsimp only at h
  rw [hSuf.pinv_empGramF_eq_inv, Matrix.nonsing_inv_mul _ hUnit, one_mulVec] at h
  linarith

/-- Simplified decomposition of the conditional excessive risk `excessiveRisk P_Y f xSeq x_Q`
in a complete model with sufficient demonstrations (`\mathbf{F}_n(x^n)` invertible) as the
block-covariance trace term. -/
theorem excessiveRisk_complete_sufficient_eq_trace_blockCovA
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) (x_Q : X) :
    excessiveRisk P_Y f xSeq x_Q =
      (((n : ℝ) ^ 2)⁻¹) * ((empGramF f xSeq)⁻¹ * gramF f x_Q * (empGramF f xSeq)⁻¹ *
        demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace := by
  have hUnit : IsUnit (empGramF f xSeq).det := (isUnit_iff_isUnit_det (empGramF f xSeq)).mp hSuf
  have h := excessiveRisk_complete_eq_trace_blockCovA_add_norm hPY hComp xSeq x_Q
  dsimp only at h
  have hnull : nullProjF f xSeq = 0 := by
    rw [nullProjF_def, hSuf.pinv_empGramF_eq_inv, Matrix.nonsing_inv_mul _ hUnit, sub_self]
  rw [hSuf.pinv_empGramF_eq_inv, hnull, zero_mulVec, mulVec_zero, dotProduct_zero, add_zero] at h
  exact h

end ExcessiveRiskDecompositions

end Papers.arxiv_2509_20882
