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

public import Papers.arxiv_2509_20882.ExcessiveRiskDecomp

/-!
# Spectral Trace Inequalities and Excessive Risk Upper Bounds for CB-ICL

This module formalizes the spectral trace upper bounds and main excessive risk inequalities of
Section 4 and Appendices A.2–A.4 of *On Theoretical
Interpretations of Concept-Based In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang,
Tianren Peng, and Shao-lun Huang.

## Main declarations

* `Papers.arxiv_2509_20882.trace_mul_le_maxEigenvalue_mul_trace`,
  `Papers.arxiv_2509_20882.trace_pinv_mul_blockCovA_le`,
  `Papers.arxiv_2509_20882.demoResVec_quad_pinv_le`.
* `Papers.arxiv_2509_20882.excessiveRisk_complete_sufficient_le_topEigenvalueSum`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_sufficient_le`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_le_topEigenvalueSum_add_norm`,
  `Papers.arxiv_2509_20882.excessiveRisk_complete_le`,
  `Papers.arxiv_2509_20882.excessiveRisk_le_topEigenvalueSum_add_norm`,
  `Papers.arxiv_2509_20882.excessiveRisk_le`,
  `Papers.arxiv_2509_20882.sum_embMat_mulVec_resVec_eq_zero`,
  `Papers.arxiv_2509_20882.expectedExcessiveRisk_eq`,
  `Papers.arxiv_2509_20882.expectedExcessiveRisk_le`.

## Source correspondence

* Section 4.1 (`\label{sec:complete_sufficient}`, `main.tex`,
  lines 207–218) and Appendix A.2 (`\label{append:theorem1_proof}`, lines 700–736):
  Lemma A.8 (`excessiveRisk_complete_sufficient_le_topEigenvalueSum`),
  Theorem 4.2 (`excessiveRisk_complete_sufficient_le`).
* Section 4.2 (lines 228–248) and Appendix A.3 (`\label{append:theorem2_proof}`, lines 860–900):
  Lemma A.13 (`excessiveRisk_complete_le_topEigenvalueSum_add_norm`),
  Theorem 4.3 (`excessiveRisk_complete_le`).
* Section 4.3 (lines 249–276) and Appendix A.4 (`\label{append:theorem3_proof}`,
  lines 1020–1044): intermediate spectral bounds at lines 1024–1032
  (`excessiveRisk_le_topEigenvalueSum_add_norm`, `excessiveRisk_le`), query-averaged expansion
  (`expectedExcessiveRisk_eq`), and Theorem 4.4 (`expectedExcessiveRisk_le`).

## Formalization Notes

* In Appendix A.4 (`arXiv:2509.20882v2`), line 940 of the proof of Corollary A.15 flips the
  sign of `R(x_Q, y)` in `\hat{P}_{Y|X}(y \mid x_Q) - P_{Y|X}(y \mid x_Q)`, giving
  `- \mathsf{R}(x_Q)` inside the bias norm in the two intermediate upper bounds at lines 1028
  and 1031. These cross-terms vanish under `IsOrthogonalResidual P_X f R` when averaging over
  `x_Q \sim P_X`, so Theorem 4.4 holds as stated. The
  pointwise intermediate bounds (`excessiveRisk_le_topEigenvalueSum_add_norm`, `excessiveRisk_le`)
  are formalized with the repaired `+ resVec R x_Q` sign.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory
open scoped MatrixOrder

/-! ### 1. Matrix and trace helpers -/

section Helpers

variable {X : Type*} {M K n : ℕ}

private theorem isHermitian_transpose_eq {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    Hᵀ = H := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hH.eq

private theorem isHermitian_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, isHermitian_transpose_eq hH, dotProduct_comm]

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

end Helpers

/-! ### 2. Spectral trace inequalities and main excessive risk upper bounds -/

section SpectralTraceBounds

variable {X : Type*} {M K n : ℕ}

private theorem eigenvectorBasis_dotProduct_self' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    (⇑(hH.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ (⇑(hH.eigenvectorBasis i) : ι → ℝ) = 1 := by
  change ⇑(hH.eigenvectorBasis i) ⬝ᵥ star ⇑(hH.eigenvectorBasis i) = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hH.eigenvectorBasis.orthonormal.1 i]; simp

private theorem unitary_conj_diag_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (B : Matrix ι ι ℝ) (i : ι) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    let u : ι → ℝ := ⇑(hH.eigenvectorBasis i)
    (Uᵀ * B * U) i i = u ⬝ᵥ (B *ᵥ u) := by
  intro U u
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, u, U,
    IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- For a real Hermitian matrix `M₁` and a positive semidefinite matrix `M₂`,
`(M₁ * M₂).trace ≤ maxEigenvalue M₁ * M₂.trace`. -/
theorem trace_mul_le_maxEigenvalue_mul_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.PosSemidef) :
    (M₁ * M₂).trace ≤ maxEigenvalue M₁ * M₂.trace := by
  let hH₂ := hM₂.isHermitian
  let U : Matrix ι ι ℝ := hH₂.eigenvectorUnitary
  have hU_star : star U = Uᵀ := rfl
  have hM₂_diag : M₂ = U * diagonal hH₂.eigenvalues * Uᵀ := by
    simpa [U, hU_star, Unitary.conjStarAlgAut_apply] using hH₂.spectral_theorem
  have h_trace : (M₁ * M₂).trace = ∑ i : ι, (Uᵀ * M₁ * U) i i * hH₂.eigenvalues i := by
    calc (M₁ * M₂).trace
        = ((M₁ * U * diagonal hH₂.eigenvalues) * Uᵀ).trace := by
          (conv_lhs => rw [hM₂_diag]); simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (M₁ * U * diagonal hH₂.eigenvalues)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * M₁ * U) * diagonal hH₂.eigenvalues).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (Uᵀ * M₁ * U) i i * hH₂.eigenvalues i := by
          simp [trace, Matrix.mul_apply, Matrix.diagonal_apply]
  have h_tr_M₂ : M₂.trace = ∑ i : ι, hH₂.eigenvalues i := by
    simpa using hH₂.trace_eq_sum_eigenvalues
  rw [h_trace, h_tr_M₂, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [unitary_conj_diag_eq_dotProduct_mulVec hH₂ M₁ i]
  let u : ι → ℝ := ⇑(hH₂.eigenvectorBasis i)
  have hu_le := dotProduct_mulVec_le_maxEigenvalue hM₁ u
  rw [eigenvectorBasis_dotProduct_self' hH₂ i, mul_one] at hu_le
  exact mul_le_mul_of_nonneg_right hu_le (hM₂.eigenvalues_nonneg i)

private theorem weighted_sum_antitone_le_top_sum {N : ℕ} (K : ℕ)
    (lam c : Fin N → ℝ) (hAnti : Antitone lam) (hLam : ∀ r, 0 ≤ lam r)
    (hc0 : ∀ r, 0 ≤ c r) (hc1 : ∀ r, c r ≤ 1) (hsum : ∑ r : Fin N, c r ≤ (K : ℝ)) :
    ∑ r : Fin N, c r * lam r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ (r : ℕ) < K), lam r := by
  let S := Finset.univ.filter (fun r : Fin N ↦ (r : ℕ) < K)
  change ∑ r : Fin N, c r * lam r ≤ ∑ r ∈ S, lam r
  by_cases hKN : N ≤ K
  · have hS_univ : S = Finset.univ := by ext r; simp [S, r.isLt.trans_le hKN]
    rw [hS_univ]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    calc c r * lam r ≤ 1 * lam r := mul_le_mul_of_nonneg_right (hc1 r) (hLam r)
      _ = lam r := one_mul (lam r)
  · push Not at hKN
    let r_K : Fin N := ⟨K, hKN⟩
    let τ : ℝ := lam r_K
    have hS_img : S.image Fin.val = Finset.range K := by
      ext m
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, hr, hEq⟩ ↦ hEq ▸ hr, fun hm ↦ ⟨⟨m, hm.trans hKN⟩, hm, rfl⟩⟩
    have hS_card : S.card = K := by
      calc S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
        _ = (Finset.range K).card := by rw [hS_img]
        _ = K := Finset.card_range K
    let ind : Fin N → ℝ := fun r ↦ if r ∈ S then 1 else 0
    have hind_sum : ∑ r : Fin N, ind r = (K : ℝ) := by simp [ind, hS_card]
    have hind_lam : ∑ r : Fin N, ind r * lam r = ∑ r ∈ S, lam r := by
      simp [ind, Finset.sum_ite_mem]
    have h_pointwise : ∀ r : Fin N, c r * (lam r - τ) ≤ ind r * (lam r - τ) := fun r ↦ by
      by_cases hr : r ∈ S
      · have hr_le : r ≤ r_K := Fin.le_def.mpr (Finset.mem_filter.mp hr).2.le
        simp only [ind, hr, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hc1 r) (sub_nonneg.mpr (hAnti hr_le))
      · have hr_ge : K ≤ (r : ℕ) := by simpa [S] using hr
        have hr_le : r_K ≤ r := Fin.le_def.mpr hr_ge
        simp only [ind, hr, ↓reduceIte, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hc0 r) (sub_nonpos.mpr (hAnti hr_le))
    have h_sum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ h_pointwise r
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hind_lam, hind_sum] at h_sum_le
    have h_tau_le : (∑ r : Fin N, c r) * τ ≤ (K : ℝ) * τ :=
      mul_le_mul_of_nonneg_right hsum (hLam r_K)
    linarith

private theorem eq_zero_of_mul_transpose_self_eq_zero {ι₁ ι₂ : Type*} [Fintype ι₂]
    {Z : Matrix ι₁ ι₂ ℝ} (hZ : Z * Zᵀ = 0) : Z = 0 := by
  ext i j
  have hdiag : (Z * Zᵀ) i i = 0 := by rw [hZ]; rfl
  simp only [Matrix.mul_apply, transpose_apply, ← sq] at hdiag
  have h0 : (Z i j) ^ 2 = 0 :=
    le_antisymm
      (by
        rw [← hdiag]
        exact Finset.single_le_sum (fun j' _ ↦ sq_nonneg (Z i j')) (Finset.mem_univ j))
      (sq_nonneg (Z i j))
  exact sq_eq_zero_iff.mp h0

private theorem mul_transpose_mul_self_of_mul_transpose_idem
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {W : Matrix ι₁ ι₂ ℝ} (hIdem : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ) : W * Wᵀ * W = W := by
  classical
  let Q := W * Wᵀ
  have hQ_sym : Qᵀ = Q := by dsimp [Q]; rw [transpose_mul, transpose_transpose]
  let Z := (1 - Q) * W
  have hZZ : Z * Zᵀ = 0 := by
    dsimp [Z]
    calc (1 - Q) * W * ((1 - Q) * W)ᵀ
        = (1 - Q) * (W * Wᵀ) * (1 - Q)ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (1 - Q) * Q * (1 - Q) := by rw [transpose_sub, transpose_one, hQ_sym]
      _ = (Q - Q * Q) * (1 - Q) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = 0 := by rw [hIdem, sub_self, Matrix.zero_mul]
  have hZ0 : (1 - Q) * W = 0 := eq_zero_of_mul_transpose_self_eq_zero hZZ
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hZ0
  exact hZ0.symm

private theorem dotProduct_mulVec_le_of_mul_transpose_idem
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {W : Matrix ι₁ ι₂ ℝ} (hIdem : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ) (v : ι₂ → ℝ) :
    (W *ᵥ v) ⬝ᵥ (W *ᵥ v) ≤ v ⬝ᵥ v := by
  classical
  let P_W : Matrix ι₂ ι₂ ℝ := Wᵀ * W
  have hPW_sym : P_Wᵀ = P_W := by dsimp [P_W]; rw [transpose_mul, transpose_transpose]
  have hPW_idem : P_W * P_W = P_W := by
    dsimp [P_W]
    calc Wᵀ * W * (Wᵀ * W) = Wᵀ * (W * Wᵀ * W) := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [mul_transpose_mul_self_of_mul_transpose_idem hIdem]
  have h1_sym : (1 - P_W)ᵀ = 1 - P_W := by rw [transpose_sub, transpose_one, hPW_sym]
  have h1_idem : (1 - P_W) * (1 - P_W) = 1 - P_W := by
    calc (1 - P_W) * (1 - P_W) = 1 - P_W - (P_W - P_W * P_W) := by noncomm_ring
      _ = 1 - P_W := by rw [hPW_idem, sub_self, sub_zero]
  have hPW_v : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (P_W *ᵥ v) := by
    dsimp [P_W]; rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have h_diff : v ⬝ᵥ v - (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = ((1 - P_W) *ᵥ v) ⬝ᵥ ((1 - P_W) *ᵥ v) := by
    calc v ⬝ᵥ v - (W *ᵥ v) ⬝ᵥ (W *ᵥ v)
        = v ⬝ᵥ ((1 - P_W) *ᵥ v) := by rw [hPW_v, sub_mulVec, one_mulVec, dotProduct_sub]
      _ = v ⬝ᵥ (((1 - P_W) * (1 - P_W)) *ᵥ v) := by rw [h1_idem]
      _ = ((1 - P_W) *ᵥ v) ⬝ᵥ ((1 - P_W) *ᵥ v) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h1_sym]
  have h_nn : 0 ≤ ((1 - P_W) *ᵥ v) ⬝ᵥ ((1 - P_W) *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (((1 - P_W) *ᵥ v) i)
  linarith

private theorem trace_le_card_of_symm_idem {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hSym : Qᵀ = Q) (hIdem : Q * Q = Q) :
    Q.trace ≤ (Fintype.card ι : ℝ) := by
  classical
  have hQ_idem' : (Q * Qᵀ) * (Q * Qᵀ) = Q * Qᵀ := by rw [hSym, hIdem, hIdem]
  have h_diag : ∀ i : ι, Q i i ≤ 1 := fun i ↦ by
    let e : ι → ℝ := Pi.single i 1
    have h_qe : Q i i = (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) := by
      calc Q i i = e ⬝ᵥ (Q *ᵥ e) := by simp [e]
        _ = e ⬝ᵥ ((Q * Q) *ᵥ e) := by rw [hIdem]
        _ = (Q *ᵥ e) ⬝ᵥ (Q *ᵥ e) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hSym]
    have h_le := dotProduct_mulVec_le_of_mul_transpose_idem hQ_idem' e
    have he_norm : e ⬝ᵥ e = 1 := by simp [e]
    linarith
  calc Q.trace = ∑ i : ι, Q i i := rfl
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ h_diag i
    _ = (Fintype.card ι : ℝ) := by simp

private theorem trace_conj_le_topEigenvalueSum_of_mul_transpose_idem
    {N : Type*} [Fintype N] [DecidableEq N]
    {W : Matrix (Fin K) N ℝ} (hIdem : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ)
    {A : Matrix N N ℝ} (hA : A.PosSemidef) :
    (W * A * Wᵀ).trace ≤ topEigenvalueSum K A hA.isHermitian := by
  let hH := hA.isHermitian
  let U : Matrix N N ℝ := hH.eigenvectorUnitary
  have hU_star : star U = Uᵀ := rfl
  have hUU : U * Uᵀ = 1 := by
    simpa [U, hU_star] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hA_diag : A = U * diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, hU_star, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
  let c : Fin (Fintype.card N) → ℝ := fun r ↦
    (W *ᵥ ⇑(hH.eigenvectorBasis (e r))) ⬝ᵥ (W *ᵥ ⇑(hH.eigenvectorBasis (e r)))
  have h_diag_entry : ∀ i : N, (Uᵀ * (Wᵀ * W) * U) i i =
      (W *ᵥ ⇑(hH.eigenvectorBasis i)) ⬝ᵥ (W *ᵥ ⇑(hH.eigenvectorBasis i)) := fun i ↦ by
    rw [unitary_conj_diag_eq_dotProduct_mulVec hH (Wᵀ * W) i,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h_trace_eq :
      (W * A * Wᵀ).trace = ∑ r : Fin (Fintype.card N), c r * hH.eigenvalues₀ r := by
    calc (W * A * Wᵀ).trace
        = ((W * U * diagonal hH.eigenvalues * Uᵀ) * Wᵀ).trace := by
          (conv_lhs => rw [hA_diag]); simp only [Matrix.mul_assoc]
      _ = ((Uᵀ * (Wᵀ * W) * U) * diagonal hH.eigenvalues).trace := by
          rw [Matrix.trace_mul_comm]
          have h1 : Wᵀ * (W * U * diagonal hH.eigenvalues * Uᵀ) =
              ((Wᵀ * W * U) * diagonal hH.eigenvalues) * Uᵀ := by simp only [Matrix.mul_assoc]
          rw [h1, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : N, (Uᵀ * (Wᵀ * W) * U) i i * hH.eigenvalues i := by
          simp [trace, Matrix.mul_apply, Matrix.diagonal_apply]
      _ = ∑ r : Fin (Fintype.card N),
            (Uᵀ * (Wᵀ * W) * U) (e r) (e r) * hH.eigenvalues (e r) :=
          (Equiv.sum_comp e (fun i : N ↦ (Uᵀ * (Wᵀ * W) * U) i i * hH.eigenvalues i)).symm
      _ = ∑ r : Fin (Fintype.card N), c r * hH.eigenvalues₀ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [h_diag_entry (e r)]; simp [c, Matrix.IsHermitian.eigenvalues, e]
  have hc0 : ∀ r, 0 ≤ c r := fun r ↦
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((W *ᵥ ⇑(hH.eigenvectorBasis (e r))) k)
  have hc1 : ∀ r, c r ≤ 1 := fun r ↦ by
    have hle := dotProduct_mulVec_le_of_mul_transpose_idem hIdem ⇑(hH.eigenvectorBasis (e r))
    rwa [eigenvectorBasis_dotProduct_self' hH (e r)] at hle
  have hsum : ∑ r : Fin (Fintype.card N), c r ≤ (K : ℝ) := by
    have h_sum_eq : ∑ r : Fin (Fintype.card N), c r = (W * Wᵀ).trace := by
      calc ∑ r : Fin (Fintype.card N), c r
          = ∑ r : Fin (Fintype.card N), (Uᵀ * (Wᵀ * W) * U) (e r) (e r) :=
            Finset.sum_congr rfl fun r _ ↦ (h_diag_entry (e r)).symm
        _ = ∑ i : N, (Uᵀ * (Wᵀ * W) * U) i i :=
            Equiv.sum_comp e (fun i : N ↦ (Uᵀ * (Wᵀ * W) * U) i i)
        _ = ((Uᵀ * (Wᵀ * W)) * U).trace := rfl
        _ = (U * (Uᵀ * (Wᵀ * W))).trace := Matrix.trace_mul_comm _ _
        _ = ((U * Uᵀ) * (Wᵀ * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (Wᵀ * W).trace := by rw [hUU, Matrix.one_mul]
        _ = (W * Wᵀ).trace := Matrix.trace_mul_comm _ _
    have hQ_sym : (W * Wᵀ)ᵀ = W * Wᵀ := by rw [transpose_mul, transpose_transpose]
    have h_card : (Fintype.card (Fin K) : ℝ) = (K : ℝ) := by simp
    rw [h_sum_eq, ← h_card]
    exact trace_le_card_of_symm_idem hQ_sym hIdem
  have hLam : ∀ r, 0 ≤ hH.eigenvalues₀ r := fun r ↦ by
    have h0 : hH.eigenvalues (e r) = hH.eigenvalues₀ r := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [← h0]; exact hA.eigenvalues_nonneg (e r)
  rw [h_trace_eq, topEigenvalueSum_def]
  exact weighted_sum_antitone_le_top_sum K hH.eigenvalues₀ c
    hH.eigenvalues₀_antitone hLam hc0 hc1 hsum

private theorem empGramF_norm_mat_mul_transpose_idem [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) :
    let P := (empGramF f xSeq).pinv
    let S := CFC.sqrt P
    let W := (Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)
    (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ := by
  intro P S W
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hP_psd : P.PosSemidef := posSemidef_pinv_empGramF f xSeq
  have hP_nn : 0 ≤ P := hP_psd.nonneg
  have hS_sym : Sᵀ = S := isHermitian_transpose_eq (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hS_sq : S * S = P := by rw [← sq]; exact CFC.sq_sqrt P
  have h_inv_sq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  have hWW : W * Wᵀ = S * empGramF f xSeq * S := by
    change ((Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)) *
      ((Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq))ᵀ = _
    rw [transpose_smul, transpose_mul, hS_sym]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_inv_sq, empGramF_def,
      Matrix.mul_assoc]
  rw [hWW]
  calc (S * empGramF f xSeq * S) * (S * empGramF f xSeq * S)
      = S * (empGramF f xSeq * (S * S) * empGramF f xSeq) * S := by simp only [Matrix.mul_assoc]
    _ = S * (empGramF f xSeq * P * empGramF f xSeq) * S := by rw [hS_sq]
    _ = S * empGramF f xSeq * S := by rw [(isMoorePenroseInverse_pinv (empGramF f xSeq)).1]

/-- Spectral upper bound on the covariance trace term for any positive semidefinite matrix `G`. -/
theorem trace_pinv_mul_blockCovA_le [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosSemidef) :
    (((n : ℝ) ^ 2)⁻¹) * ((empGramF f xSeq).pinv * G * (empGramF f xSeq).pinv *
      demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace ≤
    ((n : ℝ)⁻¹) * maxEigenvalue (G * (empGramF f xSeq).pinv) *
      topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) := by
  let P := (empGramF f xSeq).pinv
  let S := CFC.sqrt P
  let W := (Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)
  let M₁ := S * G * S
  let M₂ := W * blockCovA P_Y xSeq * Wᵀ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hP_psd : P.PosSemidef := posSemidef_pinv_empGramF f xSeq
  have hP_nn : 0 ≤ P := hP_psd.nonneg
  have hS_herm : S.IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hS_sym : Sᵀ = S := isHermitian_transpose_eq hS_herm
  have hS_sq : S * S = P := by rw [← sq]; exact CFC.sq_sqrt P
  have hM₁_psd : M₁.PosSemidef := posSemidef_mul_mul_self_of_isHermitian hG hS_herm
  have hA_psd : (blockCovA P_Y xSeq).PosSemidef := posSemidef_blockCovA hPY xSeq
  have hM₂_psd : M₂.PosSemidef := by
    dsimp [M₂]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA_psd.mul_mul_conjTranspose_same W
  have h_trace_eq :
      (((n : ℝ) ^ 2)⁻¹) *
        (P * G * P * demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace =
      ((n : ℝ)⁻¹) * (M₁ * M₂).trace := by
    have h_inv_sq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    have hM₁M₂ : (M₁ * M₂).trace = ((n : ℝ)⁻¹) *
        (P * G * P * demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace := by
      change (M₁ * (((Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)) * blockCovA P_Y xSeq *
        ((Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq))ᵀ)).trace = _
      rw [transpose_smul, transpose_mul, hS_sym]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_inv_sq, trace_smul, smul_eq_mul]
      congr 1; dsimp [M₁]
      calc (S * G * S * (S * demoEmbMat f xSeq * blockCovA P_Y xSeq *
            ((demoEmbMat f xSeq)ᵀ * S))).trace
          = ((S * G * (S * S) * demoEmbMat f xSeq * blockCovA P_Y xSeq *
              (demoEmbMat f xSeq)ᵀ) * S).trace := by simp only [Matrix.mul_assoc]
        _ = (S * (S * G * (S * S) * demoEmbMat f xSeq * blockCovA P_Y xSeq *
              (demoEmbMat f xSeq)ᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = ((S * S) * G * (S * S) * demoEmbMat f xSeq * blockCovA P_Y xSeq *
              (demoEmbMat f xSeq)ᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (P * G * P * demoEmbMat f xSeq * blockCovA P_Y xSeq *
              (demoEmbMat f xSeq)ᵀ).trace := by rw [hS_sq]
    rw [hM₁M₂]; ring
  have h_step1 := trace_mul_le_maxEigenvalue_mul_trace hM₁_psd.isHermitian hM₂_psd
  have h_step2 := trace_conj_le_topEigenvalueSum_of_mul_transpose_idem
    (empGramF_norm_mat_mul_transpose_idem f xSeq) hA_psd
  have h_max_eq := (maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt G hP_psd).symm
  have h_max_nn : 0 ≤ maxEigenvalue M₁ := maxEigenvalue_nonneg_of_posSemidef hM₁_psd
  have h_combined : (M₁ * M₂).trace ≤ maxEigenvalue (G * P) *
      topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) := by
    rw [← h_max_eq]; exact h_step1.trans (mul_le_mul_of_nonneg_left h_step2 h_max_nn)
  calc (((n : ℝ) ^ 2)⁻¹) *
        (P * G * P * demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace
      = ((n : ℝ)⁻¹) * (M₁ * M₂).trace := h_trace_eq
    _ ≤ ((n : ℝ)⁻¹) * (maxEigenvalue (G * P) *
          topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq)) :=
        mul_le_mul_of_nonneg_left h_combined (inv_nonneg.mpr hn_pos.le)
    _ = ((n : ℝ)⁻¹) * maxEigenvalue (G * P) *
          topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) := by ring

private theorem trace_pinv_mul_blockCovA_le_card_mul [NeZero M] [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosSemidef) :
    (((n : ℝ) ^ 2)⁻¹) * ((empGramF f xSeq).pinv * G * (empGramF f xSeq).pinv *
      demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace ≤
    ((K : ℝ) / (n : ℝ)) * maxEigenvalue (G * (empGramF f xSeq).pinv) *
      maxEigenvalue (blockCovA P_Y xSeq) := by
  let P := (empGramF f xSeq).pinv
  have h_tr := trace_pinv_mul_blockCovA_le hPY f xSeq hG
  have h_top := topEigenvalueSum_le_card_mul_maxEigenvalue K (posSemidef_blockCovA hPY xSeq)
  have hn_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have h_max_nn : 0 ≤ maxEigenvalue (G * P) := by
    rw [maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt G (posSemidef_pinv_empGramF f xSeq)]
    exact maxEigenvalue_nonneg_of_posSemidef
      (posSemidef_mul_mul_self_of_isHermitian hG (CFC.sqrt_nonneg P).posSemidef.isHermitian)
  calc (((n : ℝ) ^ 2)⁻¹) *
        (P * G * P * demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace
      ≤ ((n : ℝ)⁻¹) * maxEigenvalue (G * P) *
          topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) := h_tr
    _ ≤ ((n : ℝ)⁻¹) * maxEigenvalue (G * P) * ((K : ℝ) * maxEigenvalue (blockCovA P_Y xSeq)) :=
        mul_le_mul_of_nonneg_left h_top (mul_nonneg hn_nn h_max_nn)
    _ = ((K : ℝ) / (n : ℝ)) * maxEigenvalue (G * P) * maxEigenvalue (blockCovA P_Y xSeq) := by ring

/-- Spectral upper bound on the demonstration-residual quadratic form for any positive semidefinite
matrix `G`. -/
theorem demoResVec_quad_pinv_le [NeZero K] [NeZero n]
    (f : X → Fin M → Fin K → ℝ) (R : X → Fin M → ℝ) (xSeq : Fin n → X)
    {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosSemidef) :
    let P := (empGramF f xSeq).pinv
    let r_n := demoResVec R xSeq
    (((n : ℝ) ^ 2)⁻¹) *
      (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (G *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ r_n)))))) ≤
    ((n : ℝ)⁻¹) * maxEigenvalue (G * P) * (r_n ⬝ᵥ r_n) := by
  intro P r_n
  let S := CFC.sqrt P
  let W := (Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)
  let M₁ := S * G * S
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hP_psd : P.PosSemidef := posSemidef_pinv_empGramF f xSeq
  have hP_nn : 0 ≤ P := hP_psd.nonneg
  have hS_herm : S.IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hS_sym : Sᵀ = S := isHermitian_transpose_eq hS_herm
  have hS_sq : S * S = P := by rw [← sq]; exact CFC.sq_sqrt P
  have hM₁_psd : M₁.PosSemidef := posSemidef_mul_mul_self_of_isHermitian hG hS_herm
  have h_quad_eq :
      (((n : ℝ) ^ 2)⁻¹) *
        (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (G *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ r_n)))))) =
      ((n : ℝ)⁻¹) * ((W *ᵥ r_n) ⬝ᵥ (M₁ *ᵥ (W *ᵥ r_n))) := by
    have h_inv_sq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    have h_inner : (W *ᵥ r_n) ⬝ᵥ (M₁ *ᵥ (W *ᵥ r_n)) = ((n : ℝ)⁻¹) *
        (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (G *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ r_n)))))) := by
      change (((Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)) *ᵥ r_n) ⬝ᵥ
        ((S * G * S) *ᵥ (((Real.sqrt (n : ℝ))⁻¹ • (S * demoEmbMat f xSeq)) *ᵥ r_n)) = _
      rw [smul_mulVec, smul_dotProduct, mulVec_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, h_inv_sq]
      congr 1
      calc ((S * demoEmbMat f xSeq) *ᵥ r_n) ⬝ᵥ ((S * G * S) *ᵥ ((S * demoEmbMat f xSeq) *ᵥ r_n))
          = ((S * G * S) *ᵥ ((S * demoEmbMat f xSeq) *ᵥ r_n)) ⬝ᵥ
              ((S * demoEmbMat f xSeq) *ᵥ r_n) := dotProduct_comm _ _
        _ = r_n ⬝ᵥ (((S * demoEmbMat f xSeq)ᵀ * (S * G * S) *
              (S * demoEmbMat f xSeq)) *ᵥ r_n) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
              mulVec_mulVec, mulVec_mulVec]
        _ = r_n ⬝ᵥ (((demoEmbMat f xSeq)ᵀ * (S * S) * G * (S * S) *
              demoEmbMat f xSeq) *ᵥ r_n) := by
            rw [transpose_mul, hS_sym]; simp only [Matrix.mul_assoc]
        _ = r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ
              (P *ᵥ (G *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ r_n))))) := by
            rw [hS_sq]; simp only [Matrix.mul_assoc, mulVec_mulVec]
    rw [h_inner]; ring
  have h_step1 := dotProduct_mulVec_le_maxEigenvalue hM₁_psd.isHermitian (W *ᵥ r_n)
  have h_step2 := dotProduct_mulVec_le_of_mul_transpose_idem
    (empGramF_norm_mat_mul_transpose_idem f xSeq) r_n
  have h_max_eq := (maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt G hP_psd).symm
  have h_max_nn : 0 ≤ maxEigenvalue M₁ := maxEigenvalue_nonneg_of_posSemidef hM₁_psd
  have h_combined : (W *ᵥ r_n) ⬝ᵥ (M₁ *ᵥ (W *ᵥ r_n)) ≤ maxEigenvalue (G * P) * (r_n ⬝ᵥ r_n) := by
    rw [← h_max_eq]; exact h_step1.trans (mul_le_mul_of_nonneg_left h_step2 h_max_nn)
  calc (((n : ℝ) ^ 2)⁻¹) *
        (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (G *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ r_n))))))
      = ((n : ℝ)⁻¹) * ((W *ᵥ r_n) ⬝ᵥ (M₁ *ᵥ (W *ᵥ r_n))) := h_quad_eq
    _ ≤ ((n : ℝ)⁻¹) * (maxEigenvalue (G * P) * (r_n ⬝ᵥ r_n)) :=
        mul_le_mul_of_nonneg_left h_combined (inv_nonneg.mpr hn_pos.le)
    _ = ((n : ℝ)⁻¹) * maxEigenvalue (G * P) * (r_n ⬝ᵥ r_n) := by ring

/-- Refined excessive risk upper bound in terms of `topEigenvalueSum K` in a complete model
(`R = 0`). -/
theorem excessiveRisk_complete_le_topEigenvalueSum_add_norm [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) (xSeq : Fin n → X) (x_Q : X) :
    let nullBiasVec : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha)
    excessiveRisk P_Y f xSeq x_Q ≤
      ((n : ℝ)⁻¹) * maxEigenvalue (gramF f x_Q * (empGramF f xSeq).pinv) *
        topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) +
      (nullBiasVec ⬝ᵥ nullBiasVec) := by
  intro nullBiasVec
  rw [excessiveRisk_complete_eq_trace_blockCovA_add_norm hPY hComp xSeq x_Q]
  have h_tr := trace_pinv_mul_blockCovA_le hPY f xSeq (posSemidef_gramF f x_Q)
  linarith

/-- Main excessive risk upper bound for a complete model with possibly insufficient prompt
demonstrations. -/
theorem excessiveRisk_complete_le [NeZero M] [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) (xSeq : Fin n → X) (x_Q : X) :
    let nullBiasVec : Fin M → ℝ := (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha)
    excessiveRisk P_Y f xSeq x_Q ≤
      ((K : ℝ) / (n : ℝ)) * maxEigenvalue (gramF f x_Q * (empGramF f xSeq).pinv) *
        maxEigenvalue (blockCovA P_Y xSeq) + (nullBiasVec ⬝ᵥ nullBiasVec) := by
  intro nullBiasVec
  rw [excessiveRisk_complete_eq_trace_blockCovA_add_norm hPY hComp xSeq x_Q]
  have h_tr := trace_pinv_mul_blockCovA_le_card_mul hPY f xSeq (posSemidef_gramF f x_Q)
  linarith

/-- Refined excessive risk upper bound in terms of `topEigenvalueSum K` in a complete model with
sufficient prompt demonstrations (`\mathbf{F}_n(x^n)` invertible). -/
theorem excessiveRisk_complete_sufficient_le_topEigenvalueSum [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) (x_Q : X) :
    excessiveRisk P_Y f xSeq x_Q ≤
      ((n : ℝ)⁻¹) * maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) *
        topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) := by
  have hUnit : IsUnit (empGramF f xSeq).det := (isUnit_iff_isUnit_det (empGramF f xSeq)).mp hSuf
  have h := excessiveRisk_complete_le_topEigenvalueSum_add_norm hPY hComp xSeq x_Q
  dsimp only at h
  have hnull : nullProjF f xSeq = 0 := by
    rw [nullProjF_def, hSuf.pinv_empGramF_eq_inv, Matrix.nonsing_inv_mul _ hUnit, sub_self]
  rw [hSuf.pinv_empGramF_eq_inv, hnull, zero_mulVec, mulVec_zero, dotProduct_zero, add_zero] at h
  exact h

/-- Main excessive risk upper bound for a complete model with sufficient prompt demonstrations
(`\mathbf{F}_n(x^n)` invertible). -/
theorem excessiveRisk_complete_sufficient_le [NeZero M] [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ}
    (hComp : IsCompleteModel P_Y f alpha) {xSeq : Fin n → X}
    (hSuf : IsSufficientDemos f xSeq) (x_Q : X) :
    excessiveRisk P_Y f xSeq x_Q ≤
      ((K : ℝ) / (n : ℝ)) * maxEigenvalue (gramF f x_Q * (empGramF f xSeq)⁻¹) *
        maxEigenvalue (blockCovA P_Y xSeq) := by
  have hUnit : IsUnit (empGramF f xSeq).det := (isUnit_iff_isUnit_det (empGramF f xSeq)).mp hSuf
  have h := excessiveRisk_complete_le hPY hComp xSeq x_Q
  dsimp only at h
  have hnull : nullProjF f xSeq = 0 := by
    rw [nullProjF_def, hSuf.pinv_empGramF_eq_inv, Matrix.nonsing_inv_mul _ hUnit, sub_self]
  rw [hSuf.pinv_empGramF_eq_inv, hnull, zero_mulVec, mulVec_zero, dotProduct_zero, add_zero] at h
  exact h

/-- Refined pointwise excessive risk upper bound in terms of `topEigenvalueSum K` in the
general incomplete and insufficient model, with the repaired `+ resVec R x_Q` query-residual
sign. -/
theorem excessiveRisk_le_topEigenvalueSum_add_norm [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    let biasVec : Fin M → ℝ :=
      (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) + resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))
    excessiveRisk P_Y f xSeq x_Q ≤
      ((n : ℝ)⁻¹) * maxEigenvalue (gramF f x_Q * P) *
        topEigenvalueSum K (blockCovA P_Y xSeq) (isHermitian_blockCovA P_Y xSeq) +
      (biasVec ⬝ᵥ biasVec) := by
  intro P biasVec
  rw [excessiveRisk_eq_trace_blockCovA_add_norm hPY hDecomp xSeq x_Q]
  have h_tr := trace_pinv_mul_blockCovA_le hPY f xSeq (posSemidef_gramF f x_Q)
  linarith

/-- Pointwise excessive risk upper bound for the general incomplete and insufficient model, with
the repaired `+ resVec R x_Q` query-residual sign. -/
theorem excessiveRisk_le [NeZero M] [NeZero K] [NeZero n]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R) (xSeq : Fin n → X) (x_Q : X) :
    let P := (empGramF f xSeq).pinv
    let biasVec : Fin M → ℝ :=
      (embMat f x_Q)ᵀ *ᵥ (nullProjF f xSeq *ᵥ alpha) + resVec R x_Q -
        ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ demoResVec R xSeq)))
    excessiveRisk P_Y f xSeq x_Q ≤
      ((K : ℝ) / (n : ℝ)) * maxEigenvalue (gramF f x_Q * P) *
        maxEigenvalue (blockCovA P_Y xSeq) + (biasVec ⬝ᵥ biasVec) := by
  intro P biasVec
  rw [excessiveRisk_eq_trace_blockCovA_add_norm hPY hDecomp xSeq x_Q]
  have h_tr := trace_pinv_mul_blockCovA_le_card_mul hPY f xSeq (posSemidef_gramF f x_Q)
  linarith

/-- Under `IsOrthogonalResidual P_X f R`, the query-averaged embedding-residual vector vanishes:
`\sum_{x_Q} P_X(x_Q) f(x_Q) \mathsf{R}(x_Q) = 0`. -/
theorem sum_embMat_mulVec_resVec_eq_zero [Fintype X]
    {P_X : X → ℝ} {f : X → Fin M → Fin K → ℝ} {R : X → Fin M → ℝ}
    (hOrth : IsOrthogonalResidual P_X f R) :
    ∑ x_Q : X, P_X x_Q • (embMat f x_Q *ᵥ resVec R x_Q) = 0 := by
  ext k
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    resVec_def, Finset.mul_sum, mul_assoc] using hOrth k

/-- Exact decomposition of the query-averaged excessive risk `expectedExcessiveRisk P_X P_Y f xSeq`
in the general incomplete and insufficient model under `IsOrthogonalResidual P_X f R`. -/
theorem expectedExcessiveRisk_eq [Fintype X]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R)
    (hOrth : IsOrthogonalResidual P_X f R) (xSeq : Fin n → X) :
    let P := (empGramF f xSeq).pinv
    let F_Q := expectedGramF P_X f
    let r_n := demoResVec R xSeq
    let v_null := nullProjF f xSeq *ᵥ alpha
    expectedExcessiveRisk P_X P_Y f xSeq =
      (((n : ℝ) ^ 2)⁻¹) *
        (P * F_Q * P * demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace +
      (((n : ℝ) ^ 2)⁻¹) *
        (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (F_Q *ᵥ (P *ᵥ (demoEmbMat f xSeq *ᵥ r_n)))))) +
      (∑ x_Q : X, ∑ y : Fin M, P_X x_Q * (R x_Q y) ^ 2) + (v_null ⬝ᵥ (F_Q *ᵥ v_null)) -
      2 * ((n : ℝ)⁻¹) * (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (F_Q *ᵥ v_null)))) := by
  intro P F_Q r_n v_null
  let a₂ : Fin K → ℝ := P *ᵥ (demoEmbMat f xSeq *ᵥ r_n)
  let b : Fin K → ℝ := v_null - ((n : ℝ)⁻¹) • a₂
  have h_orth_dot : ∀ w : Fin K → ℝ,
      ∑ x_Q : X, P_X x_Q * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ w)) = 0 := fun w ↦ by
    have h0 : w ⬝ᵥ (∑ x_Q : X, P_X x_Q • (embMat f x_Q *ᵥ resVec R x_Q)) = 0 := by
      rw [sum_embMat_mulVec_resVec_eq_zero hOrth, dotProduct_zero]
    rw [← h0, dotProduct_sum]
    refine Finset.sum_congr rfl fun x_Q _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]; congr 1
    rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose]
  have h_quad_avg : ∀ u v : Fin K → ℝ,
      ∑ x_Q : X, P_X x_Q * (u ⬝ᵥ (gramF f x_Q *ᵥ v)) = u ⬝ᵥ (F_Q *ᵥ v) := fun u v ↦ by
    dsimp [F_Q]; rw [expectedGramF_def, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun x_Q _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h_tr_avg :
      ∑ x_Q : X, P_X x_Q * (P * gramF f x_Q * P * demoEmbMat f xSeq *
        blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace =
      (P * F_Q * P * demoEmbMat f xSeq * blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace := by
    dsimp [F_Q]
    rw [expectedGramF_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul,
      Matrix.sum_mul, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun x_Q _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
  have h_pointwise : ∀ x_Q : X,
      excessiveRisk P_Y f xSeq x_Q =
        (((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P * demoEmbMat f xSeq *
          blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace +
        (b ⬝ᵥ (gramF f x_Q *ᵥ b)) + 2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ b)) +
        (∑ y : Fin M, (R x_Q y) ^ 2) := fun x_Q ↦ by
    rw [excessiveRisk_eq_trace_blockCovA_add_norm hPY hDecomp xSeq x_Q]
    have h_bias :
        (embMat f x_Q)ᵀ *ᵥ v_null + resVec R x_Q - ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ a₂) =
          (embMat f x_Q)ᵀ *ᵥ b + resVec R x_Q := by
      dsimp [b]; rw [mulVec_sub, mulVec_smul, sub_add_eq_add_sub]
    have h_bb := dotProduct_transpose_embMat_mulVec f x_Q b b
    have h_rr : resVec R x_Q ⬝ᵥ resVec R x_Q = ∑ y : Fin M, (R x_Q y) ^ 2 := by
      simp [resVec_def, dotProduct, sq]
    have h_norm :
        ((embMat f x_Q)ᵀ *ᵥ v_null + resVec R x_Q - ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ a₂)) ⬝ᵥ
        ((embMat f x_Q)ᵀ *ᵥ v_null + resVec R x_Q - ((n : ℝ)⁻¹) • ((embMat f x_Q)ᵀ *ᵥ a₂)) =
        (b ⬝ᵥ (gramF f x_Q *ᵥ b)) + 2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ b)) +
          (∑ y : Fin M, (R x_Q y) ^ 2) := by
      rw [h_bias, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm ((embMat f x_Q)ᵀ *ᵥ b) (resVec R x_Q), h_bb, h_rr]; ring
    linarith [h_norm]
  have h_b_expand :
      b ⬝ᵥ (F_Q *ᵥ b) = (v_null ⬝ᵥ (F_Q *ᵥ v_null)) -
        2 * ((n : ℝ)⁻¹) * (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (F_Q *ᵥ v_null)))) +
        (((n : ℝ) ^ 2)⁻¹) * (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (F_Q *ᵥ a₂)))) := by
    have hcomm : v_null ⬝ᵥ (F_Q *ᵥ a₂) = a₂ ⬝ᵥ (F_Q *ᵥ v_null) :=
      isHermitian_dotProduct_mulVec_comm (isHermitian_expectedGramF hPX f) v_null a₂
    rw [demoResVec_dotProduct_pinv_mulVec f R xSeq (F_Q *ᵥ v_null),
      demoResVec_dotProduct_pinv_mulVec f R xSeq (F_Q *ᵥ a₂)]
    dsimp [b]
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm]; ring
  rw [expectedExcessiveRisk_def]
  simp_rw [h_pointwise, mul_add, Finset.sum_add_distrib]
  have h_tr_term :
      (∑ x_Q : X, P_X x_Q * ((((n : ℝ) ^ 2)⁻¹) * (P * gramF f x_Q * P * demoEmbMat f xSeq *
        blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace)) =
      (((n : ℝ) ^ 2)⁻¹) * (P * F_Q * P * demoEmbMat f xSeq *
        blockCovA P_Y xSeq * (demoEmbMat f xSeq)ᵀ).trace := by
    rw [← h_tr_avg, Finset.mul_sum]; refine Finset.sum_congr rfl fun x_Q _ ↦ by ring
  have h_orth_b :
      (∑ x_Q : X, P_X x_Q * (2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ b)))) = 0 := by
    calc (∑ x_Q : X, P_X x_Q * (2 * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ b))))
        = 2 * ∑ x_Q : X, P_X x_Q * (resVec R x_Q ⬝ᵥ ((embMat f x_Q)ᵀ *ᵥ b)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x_Q _ ↦ by ring
      _ = 0 := by rw [h_orth_dot b, mul_zero]
  have h_R_term :
      (∑ x_Q : X, P_X x_Q * ∑ y : Fin M, (R x_Q y) ^ 2) =
      ∑ x_Q : X, ∑ y : Fin M, P_X x_Q * (R x_Q y) ^ 2 :=
    Finset.sum_congr rfl fun x_Q _ ↦ Finset.mul_sum _ _ _
  rw [h_tr_term, h_quad_avg b b, h_b_expand, h_orth_b, h_R_term]; ring

/-- Main query-averaged excessive risk upper bound for an incomplete and insufficient model. -/
theorem expectedExcessiveRisk_le [Fintype X] [NeZero M] [NeZero K] [NeZero n]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    {f : X → Fin M → Fin K → ℝ} {alpha : Fin K → ℝ} {R : X → Fin M → ℝ}
    (hDecomp : HasConceptDecomposition P_Y f alpha R)
    (hOrth : IsOrthogonalResidual P_X f R) (xSeq : Fin n → X) :
    let P := (empGramF f xSeq).pinv
    let F_Q := expectedGramF P_X f
    let r_n := demoResVec R xSeq
    let v_null := nullProjF f xSeq *ᵥ alpha
    expectedExcessiveRisk P_X P_Y f xSeq ≤
      ((K : ℝ) / (n : ℝ)) * maxEigenvalue (F_Q * P) * maxEigenvalue (blockCovA P_Y xSeq) +
      ((n : ℝ)⁻¹) * maxEigenvalue (F_Q * P) * (r_n ⬝ᵥ r_n) +
      (∑ x_Q : X, ∑ y : Fin M, P_X x_Q * (R x_Q y) ^ 2) + (v_null ⬝ᵥ (F_Q *ᵥ v_null)) -
      2 * ((n : ℝ)⁻¹) * (r_n ⬝ᵥ ((demoEmbMat f xSeq)ᵀ *ᵥ (P *ᵥ (F_Q *ᵥ v_null)))) := by
  intro P F_Q r_n v_null
  rw [expectedExcessiveRisk_eq hPX hPY hDecomp hOrth xSeq]
  have hFQ_psd : F_Q.PosSemidef := posSemidef_expectedGramF hPX f
  have h_tr_le := trace_pinv_mul_blockCovA_le_card_mul hPY f xSeq hFQ_psd
  have h_res_le := demoResVec_quad_pinv_le f R xSeq hFQ_psd
  linarith

end SpectralTraceBounds

end Papers.arxiv_2509_20882
