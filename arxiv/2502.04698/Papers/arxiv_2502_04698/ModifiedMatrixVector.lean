module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04698.DoubleCone
public import Papers.arxiv_2502_04698.QXFactorization

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Modified Matrix-Vector Perturbation Bounds for the QX Decomposition

This module proves the strong rigorous normwise perturbation bounds for the `QX` decomposition of
centrosymmetric matrices via the modified matrix-vector operator equation, Lyapunov majorant
functions, and the Banach contraction mapping theorem.

## Main declarations

- **Weaver compatibility of `upx` and spectral-norm lower bounds on `qxHX`**:
  - `weaverBlock1_upx`, `weaverBlock2_upx`,
    `IsCentrosymmetric.weaverBlock1_upx`, `IsCentrosymmetric.weaverBlock2_upx`:
    Weaver block diagonalization intertwines double-cone `upx` with standard triangular `upPart`.
  - `inv_two_mul_weaverBlock1_diag_le_spectralNorm_qxHX`,
    `inv_two_mul_weaverBlock2_diag_le_spectralNorm_qxHX`: lower bounds on
    `spectralNorm (qxHX X)` in terms of the inverse Weaver diagonal entries, guaranteeing positive
    cone diagonals on the Lyapunov ball.
- **Lyapunov majorant root and general `IsXMatrix` contraction engine**:
  - `lyapunovRoot`: smaller root `2 * b / (1 + √(1 - 4 * c * b))` of `b + c * ρ ^ 2 = ρ`.
  - `existsUnique_qxPsi_fixedPoint_of_majorant`: general Banach contraction theorem on
    `{Z | IsXMatrix Z ∧ frobNorm Z ≤ lyapunovRoot b c}` producing the globally unique perturbed
    strict `QX` factorization of `A + ΔA`.
- **Strong normwise perturbation bounds and comparison remarks**:
  - `existsUnique_qx_perturbation_modified` and
    `existsUnique_qx_perturbation_modified_of_thm21`: existence, global uniqueness, and the
    three chained Frobenius bounds for `ΔX` under `‖H_X‖_2 (‖G_X‖_2 δ + ‖H_X‖_2 δ^2) < 1 / 4`.
  - `modified_cond_of_simplified_cond`: simplified sufficient perturbation condition
    `‖H_X‖_2 (1 + 2 ‖G_X‖_2) δ < 1 / 2`.
  - `spectralNorm_qxGX_le`, `spectralNorm_qxGX_le_ciInf`,
    `one_add_two_mul_spectralNorm_qxGX_lt_refined_coeff`: bound on `‖G_X‖_2` by the
    diagonally scaled condition number infimum and strict sharpness over the refined matrix-equation
    coefficient `(√6 + √3)`.
  - `modifiedPerturbation_benchmark_witness`: explicit non-degenerate `4 × 4` witness with
    `ΔA ≠ 0` satisfying both the simplified and quadratic contraction hypotheses.

## Source correspondence

- `arXiv:2502.04698v1`, Section 2.2 (Modified Matrix-Vector Equation Approach):
  - Theorem 2.4 (Equations `(2.19)`–`(2.22)` and `(2.32)`, pp. 8–10):
    `lyapunovRoot`, `existsUnique_qxPsi_fixedPoint_of_majorant`,
    `existsUnique_qx_perturbation_modified`,
    `existsUnique_qx_perturbation_modified_of_thm21`.
  - Remark 2.6 (Equation `(2.36)`, p. 11): `modified_cond_of_simplified_cond`.
  - Remark 2.7 (Equations `(e1)`–`(e2)`, pp. 11–12): `spectralNorm_qxGX_le`,
    `spectralNorm_qxGX_le_ciInf`,
    `one_add_two_mul_spectralNorm_qxGX_lt_refined_coeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix

open scoped Kronecker

/-! ### 1. Weaver compatibility of `upx` and spectral-norm lower bounds on `qxHX` -/

section WeaverUpxAndHXLB

private lemma weaverSym_apply_ne_zero_coneDepth {n : ℕ} {i : Fin n} {p : Fin (halfUp n)}
    (h : weaverSym n i p ≠ 0) : coneDepth i = (p : ℕ) := by
  by_contra hne
  exact h (by simp [weaverSym_apply, hne])

private lemma weaverSkew_apply_ne_zero_coneDepth {n : ℕ} {i : Fin n} {p : Fin (halfDown n)}
    (h : weaverSkew n i p ≠ 0) : coneDepth i = (p : ℕ) := by
  by_contra hne
  exact h (by simp [weaverSkew_apply, hne])

/-- Weaver block 1 intertwines `upx` with `upPart`:
`weaverBlock1 (Papers.arxiv_2502_04698.upx C) = upPart (weaverBlock1 C)`. -/
theorem weaverBlock1_upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    weaverBlock1 (Papers.arxiv_2502_04698.upx C) = upPart (weaverBlock1 C) := by
  ext p q
  rw [upPart_apply, weaverBlock1_def, weaverBlock1_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply]
  have hsum : ∀ i k : Fin n,
      (weaverSym n k p * upx C k i) * weaverSym n i q =
        (if (p : ℕ) < (q : ℕ) then 1 else if p = q then (2 : ℝ)⁻¹ else 0) *
          ((weaverSym n k p * C k i) * weaverSym n i q) := by
    intro i k
    by_cases hkp : weaverSym n k p = 0
    · rw [hkp]; ring
    by_cases hiq : weaverSym n i q = 0
    · rw [hiq]; ring
    have hdk : coneDepth k = (p : ℕ) := weaverSym_apply_ne_zero_coneDepth hkp
    have hdi : coneDepth i = (q : ℕ) := weaverSym_apply_ne_zero_coneDepth hiq
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hpq_val : (p : ℕ) < (q : ℕ) := hpq
      have hkd : coneDepth k < coneDepth i := by rw [hdk, hdi]; exact hpq_val
      simp [hpq_val, upx_apply, hkd]
    · have hkd : coneDepth k = coneDepth i := by rw [hdk, hdi]
      simp only [lt_irrefl, ↓reduceIte, upx_apply, hkd]
      ring
    · have hpq_not_lt : ¬ ((p : ℕ) < (q : ℕ)) := Nat.not_lt_of_gt hqp
      have hki : coneDepth i < coneDepth k := by rw [hdk, hdi]; exact hqp
      simp [hpq_not_lt, hqp.ne', upx_apply, not_lt.mpr hki.le, hki.ne']
  have hsum_inner : ∀ i : Fin n,
      (∑ k : Fin n, weaverSym n k p * upx C k i) * weaverSym n i q =
        (if (p : ℕ) < (q : ℕ) then 1 else if p = q then (2 : ℝ)⁻¹ else 0) *
          ((∑ k : Fin n, weaverSym n k p * C k i) * weaverSym n i q) := fun i ↦ by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hsum i k
  simp_rw [hsum_inner, ← Finset.mul_sum]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp [hpq, Fin.lt_def.mp hpq]
  · simp
  · have hlt_not : ¬ ((p : ℕ) < (q : ℕ)) := Nat.not_lt_of_gt hqp
    have hpq_not : ¬ (p < q) := not_lt_of_gt hqp
    simp [hlt_not, hpq_not, hqp.ne']

/-- Weaver block 2 intertwines `upx` with `upPart`:
`weaverBlock2 (Papers.arxiv_2502_04698.upx C) = upPart (weaverBlock2 C)`. -/
theorem weaverBlock2_upx {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    weaverBlock2 (Papers.arxiv_2502_04698.upx C) = upPart (weaverBlock2 C) := by
  ext p q
  rw [upPart_apply, weaverBlock2_def, weaverBlock2_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply]
  have hsum : ∀ i k : Fin n,
      (weaverSkew n k p * upx C k i) * weaverSkew n i q =
        (if (p : ℕ) < (q : ℕ) then 1 else if p = q then (2 : ℝ)⁻¹ else 0) *
          ((weaverSkew n k p * C k i) * weaverSkew n i q) := by
    intro i k
    by_cases hkp : weaverSkew n k p = 0
    · rw [hkp]; ring
    by_cases hiq : weaverSkew n i q = 0
    · rw [hiq]; ring
    have hdk : coneDepth k = (p : ℕ) := weaverSkew_apply_ne_zero_coneDepth hkp
    have hdi : coneDepth i = (q : ℕ) := weaverSkew_apply_ne_zero_coneDepth hiq
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hpq_val : (p : ℕ) < (q : ℕ) := hpq
      have hkd : coneDepth k < coneDepth i := by rw [hdk, hdi]; exact hpq_val
      simp [hpq_val, upx_apply, hkd]
    · have hkd : coneDepth k = coneDepth i := by rw [hdk, hdi]
      simp only [lt_irrefl, ↓reduceIte, upx_apply, hkd]
      ring
    · have hpq_not_lt : ¬ ((p : ℕ) < (q : ℕ)) := Nat.not_lt_of_gt hqp
      have hki : coneDepth i < coneDepth k := by rw [hdk, hdi]; exact hqp
      simp [hpq_not_lt, hqp.ne', upx_apply, not_lt.mpr hki.le, hki.ne']
  have hsum_inner : ∀ i : Fin n,
      (∑ k : Fin n, weaverSkew n k p * upx C k i) * weaverSkew n i q =
        (if (p : ℕ) < (q : ℕ) then 1 else if p = q then (2 : ℝ)⁻¹ else 0) *
          ((∑ k : Fin n, weaverSkew n k p * C k i) * weaverSkew n i q) := fun i ↦ by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hsum i k
  simp_rw [hsum_inner, ← Finset.mul_sum]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp [hpq, Fin.lt_def.mp hpq]
  · simp
  · have hlt_not : ¬ ((p : ℕ) < (q : ℕ)) := Nat.not_lt_of_gt hqp
    have hpq_not : ¬ (p < q) := not_lt_of_gt hqp
    simp [hlt_not, hpq_not, hqp.ne']

/-- Centrosymmetric dot-notation alias of `weaverBlock1_upx`. -/
theorem IsCentrosymmetric.weaverBlock1_upx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (_hC : IsCentrosymmetric C) :
    weaverBlock1 (Papers.arxiv_2502_04698.upx C) = upPart (weaverBlock1 C) :=
  Papers.arxiv_2502_04698.weaverBlock1_upx C

/-- Centrosymmetric dot-notation alias of `weaverBlock2_upx`. -/
theorem IsCentrosymmetric.weaverBlock2_upx {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (_hC : IsCentrosymmetric C) :
    weaverBlock2 (Papers.arxiv_2502_04698.upx C) = upPart (weaverBlock2 C) :=
  Papers.arxiv_2502_04698.weaverBlock2_upx C

private lemma upperTriangular_inv_diag_entry {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR_tri : R.IsUpperTriangular) (hR_pos : ∀ i : Fin k, 0 < R i i) (i : Fin k) :
    R⁻¹ i i = (R i i)⁻¹ := by
  have hdet : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  let _ : Invertible R := invertibleOfIsUnitDet R hdet
  exact eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hR_tri i)

private lemma upperTriangular_inv_mul_single_mul_inv {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR_tri : R.IsUpperTriangular) (hR_pos : ∀ i : Fin k, 0 < R i i) (i : Fin k) :
    (upPart ((R⁻¹)ᵀ * Matrix.single i i (1 : ℝ) * R⁻¹) * R) i i = 1 / (2 * R i i) := by
  have hM_entry : ∀ a b : Fin k,
      ((R⁻¹)ᵀ * Matrix.single i i (1 : ℝ) * R⁻¹) a b = R⁻¹ i a * R⁻¹ i b := fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [transpose_apply]
      · intro r _ hri; rw [single_apply_of_row_ne hri.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro c _ hci
      have h0 : ((R⁻¹)ᵀ * Matrix.single i i (1 : ℝ)) a c = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [single_apply_of_col_ne _ _ hci.symm, mul_zero]
      rw [h0, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hup_zero : ∀ j : Fin k, j < i →
      upPart ((R⁻¹)ᵀ * Matrix.single i i (1 : ℝ) * R⁻¹) i j = 0 := fun j hji ↦ by
    simp [upPart_apply, not_lt.mpr hji.le, hji.ne']
  have hR_zero : ∀ j : Fin k, i < j → R j i = 0 := fun j hij ↦ hR_tri hij
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [upPart_apply]
    simp only [lt_irrefl, ↓reduceIte, hM_entry i i,
      upperTriangular_inv_diag_entry hR_tri hR_pos i]
    have hne : R i i ≠ 0 := (hR_pos i).ne'
    field_simp
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [hup_zero j hlt, zero_mul]
    · rw [hR_zero j hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma single_fromWeaverBlocks_frobNorm {n : ℕ}
    {B₁ : Matrix (Fin (halfUp n)) (Fin (halfUp n)) ℝ}
    {B₂ : Matrix (Fin (halfDown n)) (Fin (halfDown n)) ℝ}
    (hnorm : frobNorm B₁ ^ 2 + frobNorm B₂ ^ 2 = 1) :
    ‖WithLp.toLp 2 (fromWeaverBlocks B₁ B₂).vec‖ = 1 := by
  rw [frobNorm_vec_eq]
  refine (sq_eq_sq₀ (frobNorm_nonneg (fromWeaverBlocks B₁ B₂)) zero_le_one).mp ?_
  rw [(isCentrosymmetric_fromWeaverBlocks B₁ B₂).frobNorm_sq_eq_weaverBlocks,
    weaverBlock1_fromWeaverBlocks, weaverBlock2_fromWeaverBlocks, hnorm, one_pow]

/-- Lower bound `1 / (2 * weaverBlock1 X i i) ≤ (spectralNorm (qxHX X))` for any `X`-type matrix
with positive cone diagonal. -/
theorem inv_two_mul_weaverBlock1_diag_le_spectralNorm_qxHX {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hpos : HasPosConeDiag X) (i : Fin (halfUp n)) :
    1 / (2 * weaverBlock1 X i i) ≤ spectralNorm (qxHX X) := by
  let B₁ : Matrix (Fin (halfUp n)) (Fin (halfUp n)) ℝ := Matrix.single i i 1
  let S : Matrix (Fin n) (Fin n) ℝ := fromWeaverBlocks B₁ 0
  have hB₁_sq : frobNorm B₁ ^ 2 = 1 := by
    rw [frobNorm_sq_eq_sum, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [B₁]
      · intro c _ hci; simp [B₁, hci.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hri
      exact Finset.sum_eq_zero fun c _ ↦ by simp [B₁, hri.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSvec : ‖WithLp.toLp 2 S.vec‖ = 1 :=
    single_fromWeaverBlocks_frobNorm (by rw [hB₁_sq, frobNorm_zero, zero_pow two_ne_zero, add_zero])
  have hSX : IsCentrosymmetric S := isCentrosymmetric_fromWeaverBlocks B₁ 0
  have hXU : IsUnit X := hX.isUnit_of_hasPosConeDiag hpos
  have hDC : IsDoubleCone (upx (X⁻¹ᵀ * S * X⁻¹) * X) :=
    (isDoubleCone_upx _).mul hX.isDoubleCone
  have hHX : ‖WithLp.toLp 2 (qxHX X *ᵥ S.vec)‖ ≤ spectralNorm (qxHX X) := by
    simpa only [hSvec, mul_one] using spectralNorm_mulVec_le (qxHX X) S.vec
  rw [qxHX_mulVec_vec, norm_toLp_xvec_eq_frobNorm_of_isDoubleCone hDC] at hHX
  obtain ⟨hXC, hR₁_tri, _⟩ := isXMatrix_iff_weaverBlocks.mp hX
  obtain ⟨hR₁_pos, _⟩ := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hpos
  obtain ⟨hinv1, _⟩ := hXC.weaverBlocks_inv hXU
  have hProdC : IsCentrosymmetric (X⁻¹ᵀ * S * X⁻¹) :=
    (hXC.inv.transpose.mul hSX).mul hXC.inv
  have hB_prod : weaverBlock1 (upx (X⁻¹ᵀ * S * X⁻¹) * X) =
      upPart (((weaverBlock1 X)⁻¹)ᵀ * B₁ * (weaverBlock1 X)⁻¹) * weaverBlock1 X := by
    rw [hProdC.upx.weaverBlock1_mul hXC, weaverBlock1_upx,
      (hXC.inv.transpose.mul hSX).weaverBlock1_mul hXC.inv,
      hXC.inv.transpose.weaverBlock1_mul hSX, weaverBlock1_transpose, hinv1,
      weaverBlock1_fromWeaverBlocks]
  have hdiag : (weaverBlock1 (upx (X⁻¹ᵀ * S * X⁻¹) * X)) i i = 1 / (2 * weaverBlock1 X i i) := by
    rw [hB_prod]
    exact upperTriangular_inv_mul_single_mul_inv hR₁_tri hR₁_pos i
  have hle_block : |1 / (2 * weaverBlock1 X i i)| ≤
      frobNorm (weaverBlock1 (upx (X⁻¹ᵀ * S * X⁻¹) * X)) := by
    rw [← hdiag]
    exact abs_apply_le_frobNorm _ i i
  have hpos_diag : 0 ≤ 1 / (2 * weaverBlock1 X i i) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (hR₁_pos i).le)
  have hblock_le : frobNorm (weaverBlock1 (upx (X⁻¹ᵀ * S * X⁻¹) * X)) ≤
      frobNorm (upx (X⁻¹ᵀ * S * X⁻¹) * X) := by
    refine (sq_le_sq₀ (frobNorm_nonneg (weaverBlock1 _)) (frobNorm_nonneg (upx _ * X))).mp ?_
    rw [(hProdC.upx.mul hXC).frobNorm_sq_eq_weaverBlocks]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (abs_of_nonneg hpos_diag ▸ hle_block).trans (hblock_le.trans hHX)

/-- Lower bound `1 / (2 * weaverBlock2 X i i) ≤ (spectralNorm (qxHX X))` for any `X`-type matrix
with positive cone diagonal. -/
theorem inv_two_mul_weaverBlock2_diag_le_spectralNorm_qxHX {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hpos : HasPosConeDiag X) (i : Fin (halfDown n)) :
    1 / (2 * weaverBlock2 X i i) ≤ spectralNorm (qxHX X) := by
  let B₂ : Matrix (Fin (halfDown n)) (Fin (halfDown n)) ℝ := Matrix.single i i 1
  let S : Matrix (Fin n) (Fin n) ℝ := fromWeaverBlocks 0 B₂
  have hB₂_sq : frobNorm B₂ ^ 2 = 1 := by
    rw [frobNorm_sq_eq_sum, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [B₂]
      · intro c _ hci; simp [B₂, hci.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hri
      exact Finset.sum_eq_zero fun c _ ↦ by simp [B₂, hri.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSvec : ‖WithLp.toLp 2 S.vec‖ = 1 :=
    single_fromWeaverBlocks_frobNorm (by rw [hB₂_sq, frobNorm_zero, zero_pow two_ne_zero, zero_add])
  have hSX : IsCentrosymmetric S := isCentrosymmetric_fromWeaverBlocks 0 B₂
  have hXU : IsUnit X := hX.isUnit_of_hasPosConeDiag hpos
  have hDC : IsDoubleCone (upx (X⁻¹ᵀ * S * X⁻¹) * X) :=
    (isDoubleCone_upx _).mul hX.isDoubleCone
  have hHX : ‖WithLp.toLp 2 (qxHX X *ᵥ S.vec)‖ ≤ spectralNorm (qxHX X) := by
    simpa only [hSvec, mul_one] using spectralNorm_mulVec_le (qxHX X) S.vec
  rw [qxHX_mulVec_vec, norm_toLp_xvec_eq_frobNorm_of_isDoubleCone hDC] at hHX
  obtain ⟨hXC, _, hR₂_tri⟩ := isXMatrix_iff_weaverBlocks.mp hX
  obtain ⟨_, hR₂_pos⟩ := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hpos
  obtain ⟨_, hinv2⟩ := hXC.weaverBlocks_inv hXU
  have hProdC : IsCentrosymmetric (X⁻¹ᵀ * S * X⁻¹) :=
    (hXC.inv.transpose.mul hSX).mul hXC.inv
  have hB_prod : weaverBlock2 (upx (X⁻¹ᵀ * S * X⁻¹) * X) =
      upPart (((weaverBlock2 X)⁻¹)ᵀ * B₂ * (weaverBlock2 X)⁻¹) * weaverBlock2 X := by
    rw [hProdC.upx.weaverBlock2_mul hXC, weaverBlock2_upx,
      (hXC.inv.transpose.mul hSX).weaverBlock2_mul hXC.inv,
      hXC.inv.transpose.weaverBlock2_mul hSX, weaverBlock2_transpose, hinv2,
      weaverBlock2_fromWeaverBlocks]
  have hdiag : (weaverBlock2 (upx (X⁻¹ᵀ * S * X⁻¹) * X)) i i = 1 / (2 * weaverBlock2 X i i) := by
    rw [hB_prod]
    exact upperTriangular_inv_mul_single_mul_inv hR₂_tri hR₂_pos i
  have hle_block : |1 / (2 * weaverBlock2 X i i)| ≤
      frobNorm (weaverBlock2 (upx (X⁻¹ᵀ * S * X⁻¹) * X)) := by
    rw [← hdiag]
    exact abs_apply_le_frobNorm _ i i
  have hpos_diag : 0 ≤ 1 / (2 * weaverBlock2 X i i) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (hR₂_pos i).le)
  have hblock_le : frobNorm (weaverBlock2 (upx (X⁻¹ᵀ * S * X⁻¹) * X)) ≤
      frobNorm (upx (X⁻¹ᵀ * S * X⁻¹) * X) := by
    refine (sq_le_sq₀ (frobNorm_nonneg (weaverBlock2 _)) (frobNorm_nonneg (upx _ * X))).mp ?_
    rw [(hProdC.upx.mul hXC).frobNorm_sq_eq_weaverBlocks]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (abs_of_nonneg hpos_diag ▸ hle_block).trans (hblock_le.trans hHX)

end WeaverUpxAndHXLB

/-! ### 2. Lyapunov majorant function and general Banach contraction engine -/

section LyapunovMajorant

/-- Smaller root `2 * b / (1 + √(1 - 4 * c * b))` of the quadratic Lyapunov majorant equation
`b + c * ρ ^ 2 = ρ`. -/
noncomputable def lyapunovRoot (b c : ℝ) : ℝ :=
  2 * b / (1 + Real.sqrt (1 - 4 * c * b))

/-- Definitional expansion of `lyapunovRoot`. -/
theorem lyapunovRoot_def (b c : ℝ) :
    lyapunovRoot b c = 2 * b / (1 + Real.sqrt (1 - 4 * c * b)) := by rfl

/-- Nonnegativity of `lyapunovRoot b c` for `0 ≤ b`. -/
theorem lyapunovRoot_nonneg {b : ℝ} (hb : 0 ≤ b) (c : ℝ) : 0 ≤ lyapunovRoot b c := by
  rw [lyapunovRoot_def]
  exact div_nonneg (mul_nonneg zero_le_two hb) (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- Upper bound `lyapunovRoot b c ≤ 2 * b` for `0 ≤ b`. -/
theorem lyapunovRoot_le_two_mul {b : ℝ} (hb : 0 ≤ b) (c : ℝ) : lyapunovRoot b c ≤ 2 * b := by
  rw [lyapunovRoot_def]
  exact div_le_self (mul_nonneg zero_le_two hb) (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- Contraction factor identity `2 * c * lyapunovRoot b c = 1 - √(1 - 4 * c * b)` when
`4 * c * b ≤ 1`. -/
theorem two_mul_mul_lyapunovRoot {b c : ℝ} (hcb : 4 * c * b ≤ 1) :
    2 * c * lyapunovRoot b c = 1 - Real.sqrt (1 - 4 * c * b) := by
  have hdisc : 0 ≤ 1 - 4 * c * b := sub_nonneg.mpr hcb
  have hden_pos : 0 < 1 + Real.sqrt (1 - 4 * c * b) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have hprod : (1 + Real.sqrt (1 - 4 * c * b)) * (1 - Real.sqrt (1 - 4 * c * b)) = 4 * c * b := by
    calc (1 + Real.sqrt (1 - 4 * c * b)) * (1 - Real.sqrt (1 - 4 * c * b))
        = 1 - (Real.sqrt (1 - 4 * c * b)) ^ 2 := by ring
      _ = 1 - (1 - 4 * c * b) := by rw [Real.sq_sqrt hdisc]
      _ = 4 * c * b := by ring
  rw [lyapunovRoot_def]
  calc 2 * c * (2 * b / (1 + Real.sqrt (1 - 4 * c * b)))
      = 4 * c * b / (1 + Real.sqrt (1 - 4 * c * b)) := by ring
    _ = ((1 + Real.sqrt (1 - 4 * c * b)) * (1 - Real.sqrt (1 - 4 * c * b))) /
          (1 + Real.sqrt (1 - 4 * c * b)) := by rw [hprod]
    _ = 1 - Real.sqrt (1 - 4 * c * b) := mul_div_cancel_left₀ _ hden_pos.ne'

/-- Quadratic fixed-point equation `b + c * (lyapunovRoot b c) ^ 2 = lyapunovRoot b c` when
`4 * c * b ≤ 1`. -/
theorem add_mul_lyapunovRoot_sq_eq {b c : ℝ} (hcb : 4 * c * b ≤ 1) :
    b + c * (lyapunovRoot b c) ^ 2 = lyapunovRoot b c := by
  have hdisc : 0 ≤ 1 - 4 * c * b := sub_nonneg.mpr hcb
  have hden_pos : 0 < 1 + Real.sqrt (1 - 4 * c * b) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have hden_ne : 1 + Real.sqrt (1 - 4 * c * b) ≠ 0 := hden_pos.ne'
  have hnum_eq : b * (1 + Real.sqrt (1 - 4 * c * b)) ^ 2 + c * (2 * b) ^ 2 =
      2 * b * (1 + Real.sqrt (1 - 4 * c * b)) := by
    have hsq : Real.sqrt (1 - 4 * c * b) ^ 2 = 1 - 4 * c * b := Real.sq_sqrt hdisc
    calc b * (1 + Real.sqrt (1 - 4 * c * b)) ^ 2 + c * (2 * b) ^ 2
        = b * (1 + 2 * Real.sqrt (1 - 4 * c * b) + Real.sqrt (1 - 4 * c * b) ^ 2) +
            4 * c * b * b := by ring
      _ = b * (1 + 2 * Real.sqrt (1 - 4 * c * b) + (1 - 4 * c * b)) + 4 * c * b * b := by
            rw [hsq]
      _ = 2 * b * (1 + Real.sqrt (1 - 4 * c * b)) := by ring
  rw [lyapunovRoot_def]
  calc b + c * (2 * b / (1 + Real.sqrt (1 - 4 * c * b))) ^ 2
      = (b * (1 + Real.sqrt (1 - 4 * c * b)) ^ 2 + c * (2 * b) ^ 2) /
          (1 + Real.sqrt (1 - 4 * c * b)) ^ 2 := by field_simp [hden_ne]
    _ = (2 * b * (1 + Real.sqrt (1 - 4 * c * b))) / (1 + Real.sqrt (1 - 4 * c * b)) ^ 2 := by
          rw [hnum_eq]
    _ = 2 * b / (1 + Real.sqrt (1 - 4 * c * b)) := by
          rw [sq, mul_div_mul_right _ _ hden_ne]

/-- Strict contraction bound `2 * c * lyapunovRoot b c < 1` when `c * b < 1 / 4`. -/
theorem two_mul_mul_lyapunovRoot_lt_one {b c : ℝ} (hcb : c * b < 1 / 4) :
    2 * c * lyapunovRoot b c < 1 := by
  have h4 : 4 * c * b < 1 := by linarith
  rw [two_mul_mul_lyapunovRoot h4.le]
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr h4)]

/-- Strict invertibility-margin bound `lyapunovRoot b c < 1 / (2 * c)` when `0 < c` and
`c * b < 1 / 4`. -/
theorem lyapunovRoot_lt_inv_two_mul {b c : ℝ} (hc : 0 < c) (hcb : c * b < 1 / 4) :
    lyapunovRoot b c < 1 / (2 * c) := by
  rw [lt_div_iff₀ (mul_pos zero_lt_two hc), mul_comm (lyapunovRoot b c)]
  exact two_mul_mul_lyapunovRoot_lt_one hcb

/-- Frobenius bound `‖Z₁ᵀ * Z₁ - Z₂ᵀ * Z₂‖_F ≤ (Z₁.frobNorm + Z₂.frobNorm) * (frobNorm (Z₁ - Z₂))`.
-/
theorem frobNorm_transpose_mul_self_sub_le {m n : ℕ} (Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (Z₁ᵀ * Z₁ - Z₂ᵀ * Z₂) ≤ (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
  have hid : Z₁ᵀ * Z₁ - Z₂ᵀ * Z₂ = (Z₁ - Z₂)ᵀ * Z₁ + Z₂ᵀ * (Z₁ - Z₂) := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hid]
  calc (frobNorm ((Z₁ - Z₂)ᵀ * Z₁ + Z₂ᵀ * (Z₁ - Z₂)))
      ≤ frobNorm ((Z₁ - Z₂)ᵀ * Z₁) + frobNorm (Z₂ᵀ * (Z₁ - Z₂)) := frobNorm_add_le _ _
    _ ≤ frobNorm (Z₁ - Z₂)ᵀ * frobNorm Z₁ + frobNorm Z₂ᵀ * frobNorm (Z₁ - Z₂) :=
        add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
    _ = (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
        rw [frobNorm_transpose, frobNorm_transpose]; ring

private lemma isClosed_isXMatrix (n : ℕ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
    IsClosed { Z : Matrix (Fin n) (Fin n) ℝ | IsXMatrix Z } := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  have h1 : IsClosed { Z : Matrix (Fin n) (Fin n) ℝ | IsCentrosymmetric Z } := by
    have heq : { Z : Matrix (Fin n) (Fin n) ℝ | IsCentrosymmetric Z } =
        ⋂ i : Fin n, ⋂ j : Fin n, { Z : Matrix (Fin n) (Fin n) ℝ | Z i.rev j.rev = Z i j } := by
      ext Z; simp [isCentrosymmetric_iff_apply]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply j.rev).comp (continuous_apply i.rev))
        ((continuous_apply j).comp (continuous_apply i))
  have h2 : IsClosed { Z : Matrix (Fin n) (Fin n) ℝ | IsDoubleCone Z } := by
    have heq : { Z : Matrix (Fin n) (Fin n) ℝ | IsDoubleCone Z } =
        ⋂ i : Fin n, ⋂ j : Fin n,
          ⋂ (_ : coneDepth j < coneDepth i), { Z : Matrix (Fin n) (Fin n) ℝ | Z i j = 0 } := by
      ext Z; simp [isDoubleCone_def]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have hinter : { Z : Matrix (Fin n) (Fin n) ℝ | IsXMatrix Z } =
      { Z : Matrix (Fin n) (Fin n) ℝ | IsCentrosymmetric Z } ∩
        { Z : Matrix (Fin n) (Fin n) ℝ | IsDoubleCone Z } := by
    ext Z; simp [isXMatrix_def]
  rw [hinter]
  exact h1.inter h2

private lemma hasPosConeDiag_of_frobNorm_lt_inv_two_mul_hx {n : ℕ}
    {X Z : Matrix (Fin n) (Fin n) ℝ} (hX : IsXMatrix X) (hpos : HasPosConeDiag X)
    (hZ : IsXMatrix Z) (hZnorm : frobNorm Z < 1 / (2 * spectralNorm (qxHX X))) :
    HasPosConeDiag (X + Z) := by
  have hXC := hX.isCentrosymmetric
  have hZC := hZ.isCentrosymmetric
  have hXZC : IsCentrosymmetric (X + Z) := hXC.add hZC
  rw [hXZC.hasPosConeDiag_iff_weaverBlocks]
  constructor
  · intro i
    have hlow := inv_two_mul_weaverBlock1_diag_le_spectralNorm_qxHX hX hpos i
    have hHX_pos : 0 < spectralNorm (qxHX X) := by
      obtain ⟨hpos1, _⟩ := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hpos
      exact lt_of_lt_of_le (div_pos zero_lt_one (mul_pos zero_lt_two (hpos1 i))) hlow
    have hZ_block : |weaverBlock1 Z i i| ≤ frobNorm Z := by
      calc |weaverBlock1 Z i i| ≤ frobNorm (weaverBlock1 Z) := abs_apply_le_frobNorm _ i i
        _ ≤ frobNorm Z := by
            refine (sq_le_sq₀ (frobNorm_nonneg (weaverBlock1 Z)) (frobNorm_nonneg Z)).mp ?_
            rw [hZC.frobNorm_sq_eq_weaverBlocks]
            exact le_add_of_nonneg_right (sq_nonneg _)
    have hlt_diag : frobNorm Z < weaverBlock1 X i i := by
      obtain ⟨hpos1, _⟩ := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hpos
      have h1 : 1 / (2 * spectralNorm (qxHX X)) ≤ weaverBlock1 X i i := by
        rw [div_le_iff₀ (mul_pos zero_lt_two hHX_pos)]
        have h2 := (div_le_iff₀ (mul_pos zero_lt_two (hpos1 i))).mp hlow
        linarith
      exact hZnorm.trans_le h1
    rw [weaverBlock1_add, Matrix.add_apply]
    linarith [neg_abs_le (weaverBlock1 Z i i)]
  · intro i
    have hlow := inv_two_mul_weaverBlock2_diag_le_spectralNorm_qxHX hX hpos i
    have hHX_pos : 0 < spectralNorm (qxHX X) := by
      obtain ⟨_, hpos2⟩ := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hpos
      exact lt_of_lt_of_le (div_pos zero_lt_one (mul_pos zero_lt_two (hpos2 i))) hlow
    have hZ_block : |weaverBlock2 Z i i| ≤ frobNorm Z := by
      calc |weaverBlock2 Z i i| ≤ frobNorm (weaverBlock2 Z) := abs_apply_le_frobNorm _ i i
        _ ≤ frobNorm Z := by
            refine (sq_le_sq₀ (frobNorm_nonneg (weaverBlock2 Z)) (frobNorm_nonneg Z)).mp ?_
            rw [hZC.frobNorm_sq_eq_weaverBlocks]
            exact le_add_of_nonneg_left (sq_nonneg _)
    have hlt_diag : frobNorm Z < weaverBlock2 X i i := by
      obtain ⟨_, hpos2⟩ := (hXC.hasPosConeDiag_iff_weaverBlocks).mp hpos
      have h1 : 1 / (2 * spectralNorm (qxHX X)) ≤ weaverBlock2 X i i := by
        rw [div_le_iff₀ (mul_pos zero_lt_two hHX_pos)]
        have h2 := (div_le_iff₀ (mul_pos zero_lt_two (hpos2 i))).mp hlow
        linarith
      exact hZnorm.trans_le h1
    rw [weaverBlock2_add, Matrix.add_apply]
    linarith [neg_abs_le (weaverBlock2 Z i i)]

/-- **General Lyapunov majorant Banach contraction theorem for `qxPsi`**: given any
nonnegative majorant constants `(b, c)` satisfying `c * b < 1 / 4`, `spectralNorm (qxHX X) ≤ c`,
and quadratic majorization / Lipschitz bounds for `qxPsi Q X ΔA` on `IsXMatrix`, the perturbed
matrix `A + ΔA` admits a unique strict `QX` factorization `(Q + ΔQ, X + ΔX)` and the factor
perturbation satisfies `ΔX.frobNorm ≤ lyapunovRoot b c ≤ 2 * b`. -/
theorem existsUnique_qxPsi_fixedPoint_of_majorant {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) (hΔA : IsCentrosymmetric ΔA) {b c : ℝ}
    (hb : 0 ≤ b) (hc : spectralNorm (qxHX X) ≤ c) (hcb : c * b < 1 / 4)
    (hmaj : ∀ Z : Matrix (Fin n) (Fin n) ℝ, IsXMatrix Z →
      frobNorm (qxPsi Q X ΔA Z) ≤ b + c * frobNorm Z ^ 2)
    (hlip : ∀ Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ, IsXMatrix Z₁ → IsXMatrix Z₂ →
      frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂) ≤
        c * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂)) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤ lyapunovRoot b c ∧ lyapunovRoot b c ≤ 2 * b := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.frobeniusNormedSpace
  obtain ⟨hQP, hXX, hXpos, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  have hXU : IsUnit X := hQX.isUnit_right
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hXU
  have hc_nn : 0 ≤ c := (spectralNorm_nonneg (qxHX X)).trans hc
  let ρ : ℝ := lyapunovRoot b c
  have hρ_nn : 0 ≤ ρ := lyapunovRoot_nonneg hb c
  have h4cb : 4 * c * b < 1 := by linarith
  have hρ_eq : b + c * ρ ^ 2 = ρ := add_mul_lyapunovRoot_sq_eq h4cb.le
  let B : Set (Matrix (Fin n) (Fin n) ℝ) := { Z | IsXMatrix Z ∧ frobNorm Z ≤ ρ }
  have hB_norm : { Z : Matrix (Fin n) (Fin n) ℝ | frobNorm Z ≤ ρ } =
      { Z : Matrix (Fin n) (Fin n) ℝ | ‖Z‖ ≤ ρ } := by
    ext Z; simp only [Set.mem_ofPred_eq, frobNorm_eq_frobenius_norm]
  have hB_eq : B = { Z : Matrix (Fin n) (Fin n) ℝ | IsXMatrix Z } ∩
      { Z : Matrix (Fin n) (Fin n) ℝ | ‖Z‖ ≤ ρ } := by
    rw [← hB_norm]; rfl
  have hB_closed : IsClosed B := by
    rw [hB_eq]
    exact (isClosed_isXMatrix n).inter (isClosed_le continuous_norm continuous_const)
  have hB_complete : IsComplete B := hB_closed.isComplete
  have h0_mem : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ B :=
    ⟨isXMatrix_zero, by simpa only [frobNorm_zero] using hρ_nn⟩
  have hB_maps : Set.MapsTo (qxPsi Q X ΔA) B B := by
    intro Z hZ
    refine ⟨isXMatrix_qxPsi hQP.isCentrosymmetric hXX hΔA hZ.1.isCentrosymmetric, ?_⟩
    have hZ_nn : 0 ≤ frobNorm Z := frobNorm_nonneg Z
    calc (frobNorm (qxPsi Q X ΔA Z))
        ≤ b + c * frobNorm Z ^ 2 := hmaj Z hZ.1
      _ ≤ b + c * ρ ^ 2 := by gcongr; exact hZ.2
      _ = ρ := hρ_eq
  let K : NNReal := ⟨2 * c * ρ, mul_nonneg (mul_nonneg zero_le_two hc_nn) hρ_nn⟩
  have hK_lt : K < 1 := two_mul_mul_lyapunovRoot_lt_one hcb
  let f : B → B := hB_maps.restrict (qxPsi Q X ΔA) B B
  have hf_lip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩ ↦ ?_
    have hdist_l : dist (f ⟨Z₁, hZ₁⟩) (f ⟨Z₂, hZ₂⟩) =
        frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂) := by
      change ‖qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂‖ = _
      exact (frobNorm_eq_frobenius_norm _).symm
    have hdist_r : dist (⟨Z₁, hZ₁⟩ : B) ⟨Z₂, hZ₂⟩ = frobNorm (Z₁ - Z₂) := by
      change ‖Z₁ - Z₂‖ = _
      exact (frobNorm_eq_frobenius_norm _).symm
    rw [hdist_l, hdist_r]
    change (frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂)) ≤ (2 * c * ρ) * frobNorm (Z₁ - Z₂)
    have hZ_diff_nn : 0 ≤ frobNorm (Z₁ - Z₂) := frobNorm_nonneg (Z₁ - Z₂)
    calc (frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂))
        ≤ c * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := hlip Z₁ Z₂ hZ₁.1 hZ₂.1
      _ ≤ c * (ρ + ρ) * frobNorm (Z₁ - Z₂) := by
          gcongr
          · exact hZ₁.2
          · exact hZ₂.2
      _ = (2 * c * ρ) * frobNorm (Z₁ - Z₂) := by ring
  have hf_con : ContractingWith K f := ⟨hK_lt, hf_lip⟩
  have h0_edist : edist (0 : Matrix (Fin n) (Fin n) ℝ) (qxPsi Q X ΔA 0) ≠ ⊤ := edist_ne_top _ _
  let Zstar : Matrix (Fin n) (Fin n) ℝ :=
    ContractingWith.efixedPoint' (qxPsi Q X ΔA) hB_complete hB_maps hf_con 0 h0_mem h0_edist
  have hZstar_mem : Zstar ∈ B :=
    ContractingWith.efixedPoint_mem' hB_complete hB_maps hf_con h0_mem h0_edist
  have hZstar_fp : qxPsi Q X ΔA Zstar = Zstar :=
    ContractingWith.efixedPoint_isFixedPt' hB_complete hB_maps hf_con h0_mem h0_edist
  have hZstar_eq :
      Zstar = upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q +
        X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹) * X := by
    conv_lhs => rw [← hZstar_fp, qxPsi_eq_upx_mul hXX.isDoubleCone]
  have hZstar_pos : HasPosConeDiag (X + Zstar) := by
    by_cases hn0 : n = 0
    · subst hn0
      exact (hasPosConeDiag_def _).mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · have hHX_pos : 0 < spectralNorm (qxHX X) := by
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hup_pos : 0 < halfUp n := by rw [halfUp_def]; omega
        let i₀ : Fin (halfUp n) := ⟨0, hup_pos⟩
        obtain ⟨hpos1, _⟩ := (hXX.isCentrosymmetric.hasPosConeDiag_iff_weaverBlocks).mp hXpos
        exact lt_of_lt_of_le (div_pos zero_lt_one (mul_pos zero_lt_two (hpos1 i₀)))
          (inv_two_mul_weaverBlock1_diag_le_spectralNorm_qxHX hXX hXpos i₀)
      have hc_pos : 0 < c := hHX_pos.trans_le hc
      have hlt_inv : frobNorm Zstar < 1 / (2 * spectralNorm (qxHX X)) := by
        have hle_inv : 1 / (2 * c) ≤ 1 / (2 * spectralNorm (qxHX X)) :=
          one_div_le_one_div_of_le (mul_pos zero_lt_two hHX_pos)
            (mul_le_mul_of_nonneg_left hc zero_le_two)
        exact hZstar_mem.2.trans_lt ((lyapunovRoot_lt_inv_two_mul hc_pos hcb).trans_le hle_inv)
      exact hasPosConeDiag_of_frobNorm_lt_inv_two_mul_hx hXX hXpos hZstar_mem.1 hlt_inv
  have hZstar_X : IsXMatrix (X + Zstar) := hXX.add hZstar_mem.1
  have hXplus_unit : IsUnit (X + Zstar) := hZstar_X.isUnit_of_hasPosConeDiag hZstar_pos
  have hdetXplus : IsUnit (X + Zstar).det := (X + Zstar).isUnit_iff_isUnit_det.mp hXplus_unit
  have hsymm_eq : Zstar * X⁻¹ + (Zstar * X⁻¹)ᵀ =
      Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹ := by
    have hmul : Zstar * X⁻¹ =
        upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹) := by
      conv_lhs => rw [hZstar_eq, Matrix.mul_assoc, X.mul_nonsing_inv hdetX, Matrix.mul_one]
    have hS_symm :
        (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹).IsSymm := by
      rw [IsSymm]
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      abel
    rw [hmul, IsSymm.upx_add_transpose hS_symm]
  have hgram : (A + ΔA)ᵀ * (A + ΔA) = (X + Zstar)ᵀ * (X + Zstar) := by
    have h1 : Zstarᵀ * X + Xᵀ * Zstar =
        Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - Zstarᵀ * Zstar := by
      have hmul := congrArg (fun M ↦ Xᵀ * M * X) hsymm_eq
      have hL : Xᵀ * (Zstar * X⁻¹ + (Zstar * X⁻¹)ᵀ) * X = Xᵀ * Zstar + Zstarᵀ * X := by
        rw [Matrix.mul_add, Matrix.add_mul, transpose_mul]
        calc Xᵀ * (Zstar * X⁻¹) * X + Xᵀ * (X⁻¹ᵀ * Zstarᵀ) * X
            = Xᵀ * Zstar * (X⁻¹ * X) + (X⁻¹ * X)ᵀ * Zstarᵀ * X := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Xᵀ * Zstar + Zstarᵀ * X := by
              rw [X.nonsing_inv_mul hdetX, Matrix.mul_one, transpose_one, Matrix.one_mul]
      have hR : Xᵀ * (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q +
          X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹) * X =
          Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - Zstarᵀ * Zstar := by
        simp only [Matrix.mul_add, Matrix.add_mul]
        have ht1 : Xᵀ * (Qᵀ * ΔA * X⁻¹) * X = Xᵀ * Qᵀ * ΔA := by
          calc Xᵀ * (Qᵀ * ΔA * X⁻¹) * X = Xᵀ * Qᵀ * ΔA * (X⁻¹ * X) := by
                simp only [Matrix.mul_assoc]
            _ = Xᵀ * Qᵀ * ΔA := by rw [X.nonsing_inv_mul hdetX, Matrix.mul_one]
        have ht2 : Xᵀ * (X⁻¹ᵀ * ΔAᵀ * Q) * X = ΔAᵀ * Q * X := by
          calc Xᵀ * (X⁻¹ᵀ * ΔAᵀ * Q) * X = (Xᵀ * X⁻¹ᵀ) * ΔAᵀ * Q * X := by
                simp only [Matrix.mul_assoc]
            _ = (X⁻¹ * X)ᵀ * ΔAᵀ * Q * X := by rw [transpose_mul]
            _ = ΔAᵀ * Q * X := by rw [X.nonsing_inv_mul hdetX, transpose_one, Matrix.one_mul]
        have ht3 : Xᵀ * (X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹) * X =
            ΔAᵀ * ΔA - Zstarᵀ * Zstar := by
          calc Xᵀ * (X⁻¹ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * X⁻¹) * X
              = (X⁻¹ * X)ᵀ * (ΔAᵀ * ΔA - Zstarᵀ * Zstar) * (X⁻¹ * X) := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
            _ = ΔAᵀ * ΔA - Zstarᵀ * Zstar := by
                rw [X.nonsing_inv_mul hdetX, transpose_one, Matrix.one_mul, Matrix.mul_one]
        rw [ht1, ht2, ht3, add_sub_assoc]
      rw [hL, hR] at hmul
      rw [add_comm (Zstarᵀ * X) (Xᵀ * Zstar)]
      exact hmul
    have hAgram : Aᵀ * A = Xᵀ * X := by
      rw [hAX, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q X, hQP.transpose_mul_self,
        Matrix.one_mul]
    calc (A + ΔA)ᵀ * (A + ΔA)
        = Aᵀ * A + Aᵀ * ΔA + ΔAᵀ * A + ΔAᵀ * ΔA := by
            rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
      _ = Xᵀ * X + Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA := by
            rw [hAgram, hAX, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Xᵀ * X + (Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - Zstarᵀ * Zstar) +
            Zstarᵀ * Zstar := by abel
      _ = Xᵀ * X + (Zstarᵀ * X + Xᵀ * Zstar) + Zstarᵀ * Zstar := by rw [← h1]
      _ = (X + Zstar)ᵀ * (X + Zstar) := by
            rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  let Qnew : Matrix (Fin m) (Fin n) ℝ := (A + ΔA) * (X + Zstar)⁻¹
  let ΔQ : Matrix (Fin m) (Fin n) ℝ := Qnew - Q
  have hQeq : Q + ΔQ = Qnew := add_sub_cancel Q Qnew
  have hQnew_orth : Qnewᵀ * Qnew = 1 := by
    dsimp [Qnew]
    calc ((A + ΔA) * (X + Zstar)⁻¹)ᵀ * ((A + ΔA) * (X + Zstar)⁻¹)
        = (X + Zstar)⁻¹ᵀ * ((A + ΔA)ᵀ * (A + ΔA)) * (X + Zstar)⁻¹ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (X + Zstar)⁻¹ᵀ * ((X + Zstar)ᵀ * (X + Zstar)) * (X + Zstar)⁻¹ := by rw [hgram]
      _ = ((X + Zstar) * (X + Zstar)⁻¹)ᵀ * ((X + Zstar) * (X + Zstar)⁻¹) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(X + Zstar).mul_nonsing_inv hdetXplus, transpose_one, Matrix.one_mul]
  have hQnew_C : IsCentrosymmetric Qnew :=
    (hQX.isCentrosymmetric.add hΔA).mul hZstar_X.isCentrosymmetric.inv
  have hQnew_P : IsPerplecticCols (Q + ΔQ) :=
    hQeq.symm ▸ isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQnew_C, hQnew_orth⟩
  have hfac : A + ΔA = (Q + ΔQ) * (X + Zstar) := by
    rw [hQeq]
    dsimp [Qnew]
    rw [Matrix.mul_assoc, (X + Zstar).nonsing_inv_mul hdetXplus, Matrix.mul_one]
  have hQX_new : IsQXFactorization (A + ΔA) (Q + ΔQ) (X + Zstar) :=
    (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + Zstar)).mpr
      ⟨hQnew_P, hZstar_X, hZstar_pos, hfac⟩
  refine ⟨(ΔQ, Zstar), ⟨hQX_new, hZstar_mem.2, lyapunovRoot_le_two_mul hb c⟩,
    fun ⟨dQ, dX⟩ ⟨hdQX, _, _⟩ ↦ ?_⟩
  obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX hQX_new
  exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

end LyapunovMajorant

/-! ### 3. Theorem 2.4: Modified matrix-vector perturbation bounds and remarks -/

section Theorem22AndRemarks

private lemma frobNorm_qxPsi_le {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q X ΔA Z) ≤
      spectralNorm (qxGX Q X) * frobNorm ΔA + spectralNorm (qxHX X) * frobNorm ΔA ^ 2 +
        spectralNorm (qxHX X) * frobNorm Z ^ 2 := by
  rw [qxPsi_def, frobNorm_xvecRightInv]
  have htri : ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec)‖ ≤
      ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec)‖ +
        ‖WithLp.toLp 2 (qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec)‖ := by
    simpa only [WithLp.toLp_add] using
      norm_add_le (WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec))
        (WithLp.toLp 2 (qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec))
  have h1 : ‖WithLp.toLp 2 (qxGX Q X *ᵥ ΔA.vec)‖ ≤
      spectralNorm (qxGX Q X) * frobNorm ΔA := by
    simpa only [frobNorm_vec_eq] using spectralNorm_mulVec_le (qxGX Q X) ΔA.vec
  have h2 : ‖WithLp.toLp 2 (qxHX X *ᵥ (ΔAᵀ * ΔA - Zᵀ * Z).vec)‖ ≤
      spectralNorm (qxHX X) * (frobNorm ΔA ^ 2 + frobNorm Z ^ 2) := by
    have hsq : frobNorm (ΔAᵀ * ΔA - Zᵀ * Z) ≤ frobNorm ΔA ^ 2 + frobNorm Z ^ 2 := by
      calc (frobNorm (ΔAᵀ * ΔA - Zᵀ * Z))
          ≤ frobNorm (ΔAᵀ * ΔA) + frobNorm (Zᵀ * Z) := frobNorm_sub_le _ _
        _ ≤ frobNorm ΔAᵀ * frobNorm ΔA + frobNorm Zᵀ * frobNorm Z :=
            add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
        _ = frobNorm ΔA ^ 2 + frobNorm Z ^ 2 := by
            rw [frobNorm_transpose, frobNorm_transpose, sq, sq]
    have hsp := (spectralNorm_mulVec_le (qxHX X) (ΔAᵀ * ΔA - Zᵀ * Z).vec).trans_eq
      (by rw [frobNorm_vec_eq])
    exact hsp.trans (mul_le_mul_of_nonneg_left hsq (spectralNorm_nonneg (qxHX X)))
  linarith

private lemma frobNorm_qxPsi_sub_le {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (qxPsi Q X ΔA Z₁ - qxPsi Q X ΔA Z₂) ≤
      spectralNorm (qxHX X) * (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
  rw [qxPsi_def, qxPsi_def, ← xvecRightInv_sub, frobNorm_xvecRightInv]
  have hvec_eq :
      (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Z₁ᵀ * Z₁).vec) -
        (qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - Z₂ᵀ * Z₂).vec) =
        qxHX X *ᵥ (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec := by
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, ← vec_sub]
    congr 2; abel
  rw [hvec_eq]
  have hsp : ‖WithLp.toLp 2 (qxHX X *ᵥ (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec)‖ ≤
      spectralNorm (qxHX X) * frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) := by
    simpa only [frobNorm_vec_eq] using spectralNorm_mulVec_le (qxHX X) (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁).vec
  have hdiff : frobNorm (Z₂ᵀ * Z₂ - Z₁ᵀ * Z₁) ≤
      (frobNorm Z₁ + frobNorm Z₂) * frobNorm (Z₁ - Z₂) := by
    rw [add_comm (frobNorm Z₁) (frobNorm Z₂), frobNorm_sub_comm Z₁ Z₂]
    exact frobNorm_transpose_mul_self_sub_le Z₂ Z₁
  exact hsp.trans ((mul_le_mul_of_nonneg_left hdiff (spectralNorm_nonneg (qxHX X))).trans_eq
    (by ring))

/-- Key quadratic implication from `(2.19)` used to prove `(2.32)`: if
`h * (g * δ + h * δ ^ 2) < 1 / 4` with `0 ≤ g, h, δ`, then
`2 * h * δ ≤ √(1 + g ^ 2) - g ≤ 1` and `2 * h * δ < 1`. -/
theorem two_mul_spectralNorm_hx_mul_delta_le {g h delta : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hd : 0 ≤ delta) (hcond : h * (g * delta + h * delta ^ 2) < 1 / 4) :
    2 * h * delta ≤ Real.sqrt (1 + g ^ 2) - g ∧ Real.sqrt (1 + g ^ 2) - g ≤ 1 ∧
      2 * h * delta < 1 := by
  have hsq_lt : (2 * h * delta + g) ^ 2 < 1 + g ^ 2 := by
    have h4 : 4 * h * (g * delta + h * delta ^ 2) < 1 := by linarith
    nlinarith
  have hle_sqrt : 2 * h * delta + g ≤ Real.sqrt (1 + g ^ 2) := by
    refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    exact hsq_lt.le
  have hle_one : Real.sqrt (1 + g ^ 2) ≤ 1 + g := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hlt_one : 2 * h * delta < 1 := by
    rcases eq_or_lt_of_le hg with rfl | hg_pos
    · have hlt_sq : (2 * h * delta) ^ 2 < 1 ^ 2 := by nlinarith
      exact (sq_lt_sq₀ (by positivity) zero_le_one).mp hlt_sq
    · have hlt_sqrt : Real.sqrt (1 + g ^ 2) < 1 + g := by
        refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      linarith
  exact ⟨by linarith, by linarith, hlt_one⟩

/-- **Theorem 2.4** (standalone minimal-hypothesis form): if
`(IsQXFactorization A) Q X`, `IsCentrosymmetric ΔA`, and
`‖H_X‖_2 * (‖G_X‖_2 * δ + ‖H_X‖_2 * δ^2) < 1 / 4` where `δ = ‖ΔA‖_F`, then `A + ΔA` admits a
unique strict `QX` perturbation `(ΔQ, ΔX)` satisfying all three chained bounds `(2.20)`, `(2.21)`,
and `(2.22)`. -/
theorem existsUnique_qx_perturbation_modified {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) (hΔA : IsCentrosymmetric ΔA)
    (hcond : spectralNorm (qxHX X) *
      (spectralNorm (qxGX Q X) * frobNorm ΔA + spectralNorm (qxHX X) * frobNorm ΔA ^ 2) < 1 / 4) :
    let δ : ℝ := frobNorm ΔA
    let g : ℝ := spectralNorm (qxGX Q X)
    let h : ℝ := spectralNorm (qxHX X)
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤ lyapunovRoot (g * δ + h * δ ^ 2) h ∧
        lyapunovRoot (g * δ + h * δ ^ 2) h ≤ 2 * (g * δ + h * δ ^ 2) ∧
        2 * (g * δ + h * δ ^ 2) ≤ (1 + 2 * g) * δ := by
  intro δ g h
  have hb : 0 ≤ g * δ + h * δ ^ 2 :=
    add_nonneg (mul_nonneg (spectralNorm_nonneg (qxGX Q X)) (frobNorm_nonneg ΔA))
      (mul_nonneg (spectralNorm_nonneg (qxHX X)) (sq_nonneg _))
  obtain ⟨dQX, ⟨hdQX, h20, h21⟩, huniq⟩ := existsUnique_qxPsi_fixedPoint_of_majorant hQX hΔA hb
    le_rfl hcond
    (fun Z _ ↦ by simpa only [add_assoc] using frobNorm_qxPsi_le Q X ΔA Z)
    (fun Z₁ Z₂ _ _ ↦ frobNorm_qxPsi_sub_le Q X ΔA Z₁ Z₂)
  obtain ⟨_, _, hlt1⟩ := two_mul_spectralNorm_hx_mul_delta_le
    (spectralNorm_nonneg (qxGX Q X)) (spectralNorm_nonneg (qxHX X)) (frobNorm_nonneg ΔA) hcond
  have h22 : 2 * (g * δ + h * δ ^ 2) ≤ (1 + 2 * g) * δ := by
    calc 2 * (g * δ + h * δ ^ 2)
        = (2 * h * δ + 2 * g) * δ := by ring
      _ ≤ (1 + 2 * g) * δ := mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg ΔA)
  refine ⟨dQX, ⟨hdQX, h20, h21, h22⟩, fun dQX' ⟨hdQX', _, _, _⟩ ↦ ?_⟩
  exact huniq dQX' ⟨hdQX', by
    obtain ⟨_, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
    have hdXeq : dQX'.2 = dQX.2 := add_left_cancel hXeq
    rw [hdXeq]; exact h20, h21⟩

/-- **Theorem 2.4** (paper-hypothesis wrapper including `(ΔA * A†)_2 < 1`). -/
theorem existsUnique_qx_perturbation_modified_of_thm21 {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) (hΔA : IsCentrosymmetric ΔA)
    (hpert : spectralNorm (ΔA * A.pinv) < 1)
    (hcond : spectralNorm (qxHX X) *
      (spectralNorm (qxGX Q X) * frobNorm ΔA + spectralNorm (qxHX X) * frobNorm ΔA ^ 2) < 1 / 4) :
    let δ : ℝ := frobNorm ΔA
    let g : ℝ := spectralNorm (qxGX Q X)
    let h : ℝ := spectralNorm (qxHX X)
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) ∧
        frobNorm dQX.2 ≤ lyapunovRoot (g * δ + h * δ ^ 2) h ∧
        lyapunovRoot (g * δ + h * δ ^ 2) h ≤ 2 * (g * δ + h * δ ^ 2) ∧
        2 * (g * δ + h * δ ^ 2) ≤ (1 + 2 * g) * δ := by
  have _ : (A + ΔA).rank = n := rank_add_eq_of_spectralNorm_mul_pinv_lt_one hQX hpert
  exact existsUnique_qx_perturbation_modified hQX hΔA hcond

/-- **Remark 2.6 (`(2.36)`)**: the simplified condition `‖H_X‖_2 * (1 + 2 ‖G_X‖_2) * δ < 1 / 2`
implies the quadratic contraction condition `‖H_X‖_2 * (‖G_X‖_2 * δ + ‖H_X‖_2 * δ^2) < 1 / 4`. -/
theorem modified_cond_of_simplified_cond {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (hsimp : spectralNorm (qxHX X) * (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA < 1 / 2) :
    spectralNorm (qxHX X) *
      (spectralNorm (qxGX Q X) * frobNorm ΔA + spectralNorm (qxHX X) * frobNorm ΔA ^ 2) <
        1 / 4 := by
  let g : ℝ := spectralNorm (qxGX Q X)
  let h : ℝ := spectralNorm (qxHX X)
  let δ : ℝ := frobNorm ΔA
  have hg : 0 ≤ g := spectralNorm_nonneg (qxGX Q X)
  have hh : 0 ≤ h := spectralNorm_nonneg (qxHX X)
  have hδ : 0 ≤ δ := frobNorm_nonneg ΔA
  rcases eq_or_lt_of_le hh with hh0 | hh_pos
  · change h * (g * δ + h * δ ^ 2) < 1 / 4
    rw [← hh0, zero_mul]; norm_num
  · let u : ℝ := 2 * h * δ
    have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg zero_le_two hh) hδ
    have hu_prod : u * (1 + 2 * g) < 1 := by
      have : u * (1 + 2 * g) = 2 * (h * (1 + 2 * g) * δ) := by dsimp [u]; ring
      rw [this]; linarith
    have hu_lt : u < 1 / (1 + 2 * g) := (lt_div_iff₀ (by linarith)).mpr hu_prod
    have hden_pos : 0 < 1 + 2 * g := by linarith
    have h4eq : 4 * (h * (g * δ + h * δ ^ 2)) = 2 * g * u + u ^ 2 := by dsimp [u]; ring
    have hquad_lt : 2 * g * u + u ^ 2 < 2 * g * (1 / (1 + 2 * g)) + (1 / (1 + 2 * g)) ^ 2 := by
      have h1 : 2 * g * u ≤ 2 * g * (1 / (1 + 2 * g)) :=
        mul_le_mul_of_nonneg_left hu_lt.le (by linarith)
      have h2 : u ^ 2 < (1 / (1 + 2 * g)) ^ 2 := pow_lt_pow_left₀ hu_lt hu_nn two_ne_zero
      linarith
    have hfrac_le : 2 * g * (1 / (1 + 2 * g)) + (1 / (1 + 2 * g)) ^ 2 ≤ 1 := by
      have hdiff : 1 - (2 * g * (1 / (1 + 2 * g)) + (1 / (1 + 2 * g)) ^ 2) =
          (2 * g) / (1 + 2 * g) ^ 2 := by
        field_simp [hden_pos.ne']
        ring
      have hnonneg : 0 ≤ (2 * g) / (1 + 2 * g) ^ 2 := by positivity
      linarith
    have h4lt : 4 * (h * (g * δ + h * δ ^ 2)) < 1 := by linarith
    linarith

/-- **Remark 2.7 (`(e2)`)**: for any strict `QX` factorization `(IsQXFactorization A) Q X` and any
`D : CentroPosDiag n`,
`spectralNorm (qxGX Q X) ≤
Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber`. -/
theorem spectralNorm_qxGX_le {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) (D : CentroPosDiag n) :
    spectralNorm (qxGX Q X) ≤
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hXU : IsUnit X := hQX.isUnit_right
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hXU
  have hDX_inv : (D.toMatrix⁻¹ * X)⁻¹ = X⁻¹ * D.toMatrix := by
    refine Matrix.inv_eq_right_inv ?_
    calc (D.toMatrix⁻¹ * X) * (X⁻¹ * D.toMatrix)
        = D.toMatrix⁻¹ * (X * X⁻¹) * D.toMatrix := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [X.mul_nonsing_inv hdetX, Matrix.mul_one, D.inv_mul_toMatrix]
  let K : Matrix (Fin n × Fin n) (Fin n × Fin m) ℝ :=
    upxMatrix n *
      (((D.toMatrix * X⁻¹ᵀ) ⊗ₖ Qᵀ) + ((D.toMatrix * Qᵀ) ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n))
  have hfac : qxGX Q X =
      xvecMatrix n * ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * K := by
    have hD_kr : ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (D.toMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [kronecker_mul_kronecker, transpose_mul, D.transpose_inv_toMatrix, Matrix.mul_assoc,
        D.inv_mul_toMatrix, Matrix.mul_one, Matrix.one_mul]
    have hD_comm : (D.toMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n =
        upxMatrix n * (D.toMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      ext c₁ c₂
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single c₂, Finset.sum_eq_single c₁]
      · by_cases hc : c₁ = c₂
        · subst hc
          simp only [upxMatrix_apply, ↓reduceIte]
          ring
        · have hkr : (D.toMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) c₁ c₂ = 0 := by
            rw [kronecker_apply, D.toMatrix_apply, Matrix.one_apply]
            split_ifs with h1 h2
            · exact absurd (Prod.ext h1 h2) hc
            · simp
            · simp
            · simp
          rw [hkr, zero_mul, mul_zero]
      · intro k _ hkc₁
        have hup : upxMatrix n c₁ k = 0 := by simp [upxMatrix_apply, hkc₁.symm]
        rw [hup, zero_mul]
      · intro hc₁; exact absurd (Finset.mem_univ c₁) hc₁
      · intro k _ hkc₂
        have hup : upxMatrix n k c₂ = 0 := by simp [upxMatrix_apply, hkc₂]
        rw [hup, mul_zero]
      · intro hc₂; exact absurd (Finset.mem_univ c₂) hc₂
    have hD_rhs : (D.toMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) =
        ((D.toMatrix * X⁻¹ᵀ) ⊗ₖ Qᵀ) +
          ((D.toMatrix * Qᵀ) ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, kronecker_mul_kronecker, kronecker_mul_kronecker,
        Matrix.one_mul, Matrix.one_mul]
    calc qxGX Q X
        = xvecMatrix n * (Xᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n *
            ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) :=
          qxGX_def Q X
      _ = xvecMatrix n * ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
            ((D.toMatrix ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * upxMatrix n) *
            ((X⁻¹ᵀ ⊗ₖ Qᵀ) + (Qᵀ ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) := by
          rw [← hD_kr]; simp only [Matrix.mul_assoc]
      _ = xvecMatrix n * ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * K := by
          rw [hD_comm]; dsimp only [K]; rw [← hD_rhs]; simp only [Matrix.mul_assoc]
  have hK_bound : spectralNorm K ≤
      Real.sqrt (1 + D.centroDiagSpread ^ 2) * spectralNorm (X⁻¹ * D.toMatrix) := by
    rw [spectralNorm_le_iff
      (mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg (X⁻¹ * D.toMatrix)))]
    intro v
    let V : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ v (j, i)
    have hV : V.vec = v := rfl
    rw [← hV, frobNorm_vec_eq]
    let W : Matrix (Fin n) (Fin n) ℝ := Qᵀ * V * (X⁻¹ * D.toMatrix)
    have hKv : K *ᵥ V.vec = (upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix).vec := by
      have h1 : ((D.toMatrix * X⁻¹ᵀ) ⊗ₖ Qᵀ) *ᵥ V.vec = W.vec := by
        have htr : (X⁻¹ * D.toMatrix)ᵀ = D.toMatrix * X⁻¹ᵀ := by
          rw [transpose_mul, D.transpose_toMatrix]
        simpa only [W, htr] using (vec_mul_mul_eq_kronecker Qᵀ V (X⁻¹ * D.toMatrix)).symm
      have h2 : (((D.toMatrix * Qᵀ) ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) *ᵥ V.vec =
          (D.toMatrix⁻¹ * Wᵀ * D.toMatrix).vec := by
        have htr_left : (Q * D.toMatrix)ᵀ = D.toMatrix * Qᵀ := by
          rw [transpose_mul, D.transpose_toMatrix]
        have hmid : X⁻¹ᵀ * Vᵀ * (Q * D.toMatrix) = D.toMatrix⁻¹ * Wᵀ * D.toMatrix := by
          have hWt : Wᵀ = D.toMatrix * X⁻¹ᵀ * Vᵀ * Q := by
            simp only [W, transpose_mul, transpose_transpose, D.transpose_toMatrix,
              Matrix.mul_assoc]
          calc X⁻¹ᵀ * Vᵀ * (Q * D.toMatrix)
              = D.toMatrix⁻¹ * (D.toMatrix * X⁻¹ᵀ * Vᵀ * Q) * D.toMatrix := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc D.toMatrix⁻¹ D.toMatrix, D.inv_mul_toMatrix,
                    Matrix.one_mul]
            _ = D.toMatrix⁻¹ * Wᵀ * D.toMatrix := by rw [← hWt]
        rw [← mulVec_mulVec, kroneckerComm_mulVec_vec, ← htr_left,
          ← vec_mul_mul_eq_kronecker X⁻¹ᵀ Vᵀ (Q * D.toMatrix), hmid]
      have hK_split : K *ᵥ V.vec = upxMatrix n *ᵥ ((((D.toMatrix * X⁻¹ᵀ) ⊗ₖ Qᵀ) *ᵥ V.vec) +
          ((((D.toMatrix * Qᵀ) ⊗ₖ X⁻¹ᵀ) * kroneckerComm ℝ (Fin m) (Fin n)) *ᵥ V.vec)) := by
        dsimp only [K]
        rw [← mulVec_mulVec, add_mulVec]
      rw [hK_split, h1, h2, ← vec_add, upxMatrix_mulVec_vec, upx_add, upx_mul_centroPosDiag,
        upx_inv_centroPosDiag_mul, Matrix.mul_assoc]
    rw [hKv, frobNorm_vec_eq]
    have hlem1 := frobNorm_upx_add_inv_mul_upx_transpose_mul_le D W
    have hW_frob : frobNorm W ≤ spectralNorm (X⁻¹ * D.toMatrix) * frobNorm V := by
      calc (frobNorm W)
          = frobNorm (Qᵀ * (V * (X⁻¹ * D.toMatrix))) := by simp only [W, Matrix.mul_assoc]
        _ ≤ spectralNorm Qᵀ * frobNorm (V * (X⁻¹ * D.toMatrix)) :=
            frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
        _ ≤ 1 * (frobNorm V * spectralNorm (X⁻¹ * D.toMatrix)) := by
            refine mul_le_mul (by rw [spectralNorm_transpose]; exact hQP.spectralNorm_le_one)
              (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) (frobNorm_nonneg _) zero_le_one
        _ = spectralNorm (X⁻¹ * D.toMatrix) * frobNorm V := by ring
    calc (frobNorm (upx W + D.toMatrix⁻¹ * upx Wᵀ * D.toMatrix))
        ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) * frobNorm W := hlem1
      _ ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            (spectralNorm (X⁻¹ * D.toMatrix) * frobNorm V) :=
          mul_le_mul_of_nonneg_left hW_frob (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + D.centroDiagSpread ^ 2) *
            spectralNorm (X⁻¹ * D.toMatrix) * frobNorm V := by
          ring
  have hmid_spec : spectralNorm ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) ≤
      spectralNorm (D.toMatrix⁻¹ * X) := by
    rw [spectralNorm_kronecker, spectralNorm_transpose]
    exact mul_le_of_le_one_right (spectralNorm_nonneg (D.toMatrix⁻¹ * X)) spectralNorm_one_le
  have hl2 : (D.toMatrix⁻¹ * X).l2CondNumber =
      spectralNorm (D.toMatrix⁻¹ * X) * spectralNorm (X⁻¹ * D.toMatrix) := by
    rw [l2CondNumber_def, hDX_inv, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
  calc spectralNorm (qxGX Q X)
      = spectralNorm (xvecMatrix n *
            ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * K) := by
          rw [hfac]
    _ ≤ spectralNorm (xvecMatrix n) *
          spectralNorm ((D.toMatrix⁻¹ * X)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
          spectralNorm K := spectralNorm_mul_three_le _ _ _
    _ ≤ 1 * spectralNorm (D.toMatrix⁻¹ * X) *
          (Real.sqrt (1 + D.centroDiagSpread ^ 2) * spectralNorm (X⁻¹ * D.toMatrix)) := by
          refine mul_le_mul (mul_le_mul (spectralNorm_xvecMatrix_le_one n) hmid_spec
            (spectralNorm_nonneg _) zero_le_one) hK_bound (spectralNorm_nonneg _)
            (mul_nonneg zero_le_one (spectralNorm_nonneg (D.toMatrix⁻¹ * X)))
    _ = Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber := by
          rw [hl2]; ring

/-- Infimum form of **Remark 2.7 (`(e2)`)**:
`spectralNorm (qxGX Q X) ≤
⨅ D : CentroPosDiag n, Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber`.
-/
theorem spectralNorm_qxGX_le_ciInf {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    spectralNorm (qxGX Q X) ≤
      ⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber :=
  le_ciInf fun D ↦ spectralNorm_qxGX_le hQX D

/-- **Sharpness over Theorem 2.1**: when `0 < n`,
`1 + 2 * spectralNorm (qxGX Q X) <
(Real.sqrt 6 + Real.sqrt 3) *
(⨅ D : CentroPosDiag n, Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
spectralNorm Q`. -/
theorem one_add_two_mul_spectralNorm_qxGX_lt_refined_coeff {m n : ℕ} (hn : 0 < n)
    {A Q : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) :
    1 + 2 * spectralNorm (qxGX Q X) <
      (Real.sqrt 6 + Real.sqrt 3) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hQ_eq : spectralNorm Q = 1 := hQP.spectralNorm_eq_one hn
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hinf_ge_one :
      1 ≤ ⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber := by
    refine le_ciInf fun D ↦ ?_
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + D.centroDiagSpread ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg D.centroDiagSpread])
    have hl2_ge : 1 ≤ (D.toMatrix⁻¹ * X).l2CondNumber := by
      have hunit : IsUnit (D.toMatrix⁻¹ * X) :=
        isUnit_iff_exists_inv.mpr ⟨X⁻¹ * D.toMatrix, by
          calc (D.toMatrix⁻¹ * X) * (X⁻¹ * D.toMatrix)
              = D.toMatrix⁻¹ * (X * X⁻¹) * D.toMatrix := by simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [X.mul_nonsing_inv (X.isUnit_iff_isUnit_det.mp hQX.isUnit_right),
                  Matrix.mul_one, D.inv_mul_toMatrix]⟩
      exact one_le_l2CondNumber hunit
    exact one_le_mul_of_one_le_of_one_le hsqrt_ge hl2_ge
  have hsqrt_sum : 3 < Real.sqrt 6 + Real.sqrt 3 := by
    have h6 : (2 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h3 : (1.5 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hg_le : spectralNorm (qxGX Q X) ≤
      ⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber :=
    spectralNorm_qxGX_le_ciInf hQX
  have hinf_pos : 0 <
      ⨅ D : CentroPosDiag n,
        Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber :=
    lt_of_lt_of_le zero_lt_one hinf_ge_one
  rw [hQ_eq, mul_one]
  calc 1 + 2 * spectralNorm (qxGX Q X)
      ≤ 3 * (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) := by
          linarith
    _ < (Real.sqrt 6 + Real.sqrt 3) *
          (⨅ D : CentroPosDiag n,
            Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) :=
        mul_lt_mul_of_pos_right hsqrt_sum hinf_pos

/-- **Sharpness of Equation `(2.22)` over Equation `(2.2)` for nonzero perturbations**: when
`0 < n` and `ΔA ≠ 0`, `(1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA` is strictly smaller than
`(Real.sqrt 6 + Real.sqrt 3) * (⨅ D : CentroPosDiag n, ...) * spectralNorm Q * frobNorm ΔA`. -/
theorem modified_bound_lt_refined_bound_of_ne_zero {m n : ℕ} (hn : 0 < n)
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) (hΔA : ΔA ≠ 0) :
    (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA <
      (Real.sqrt 6 + Real.sqrt 3) *
        (⨅ D : CentroPosDiag n,
          Real.sqrt (1 + D.centroDiagSpread ^ 2) * (D.toMatrix⁻¹ * X).l2CondNumber) *
        spectralNorm Q * frobNorm ΔA := by
  have hpos : 0 < frobNorm ΔA :=
    lt_of_le_of_ne (frobNorm_nonneg ΔA) (Ne.symm (frobNorm_eq_zero_iff.not.mpr hΔA))
  exact mul_lt_mul_of_pos_right
    (one_add_two_mul_spectralNorm_qxGX_lt_refined_coeff hn hQX) hpos

/-- **Non-vacuity witness on `Fin 4` for Theorem 2.4 and Remark 2.6**: using
the non-diagonal perplectic orthogonal matrix `Q`, non-diagonal `X`-type matrix `X`, and nonzero
centrosymmetric perturbation `ΔA = (1 / 131072 : ℝ) • revIdent 4`, both the simplified condition
`(2.36)` and the quadratic condition `(2.19)` hold and yield a unique perturbed `QX` factorization
of `Q * X + ΔA`. -/
theorem modifiedPerturbation_benchmark_witness :
    let Q : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(3 / 5 : ℝ), 4 / 5, 0, 0], ![-4 / 5, 3 / 5, 0, 0],
        ![0, 0, 3 / 5, -4 / 5], ![0, 0, 4 / 5, 3 / 5]]
    let X : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(4 : ℝ), 1, 2, 1], ![0, 3, 1, 0], ![0, 1, 3, 0], ![1, 2, 1, 4]]
    let A := Q * X
    let ΔA : Matrix (Fin 4) (Fin 4) ℝ := (1 / 131072 : ℝ) • revIdent 4
    (IsQXFactorization A) Q X ∧
      IsCentrosymmetric ΔA ∧
      ΔA ≠ 0 ∧
      ¬ IsDoubleCone Q ∧
      spectralNorm (qxHX X) * (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA < 1 / 2 ∧
      spectralNorm (qxHX X) *
        (spectralNorm (qxGX Q X) * frobNorm ΔA + spectralNorm (qxHX X) * frobNorm ΔA ^ 2) < 1 / 4 ∧
      ∃! dQX : Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 4) ℝ,
        IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) := by
  intro Q X A ΔA
  have hQC : IsCentrosymmetric Q := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Fin.rev]
  have hQO : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hQP : IsPerplecticCols Q :=
    isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩
  have hXC : IsCentrosymmetric X := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Fin.rev]
  have hXD : IsDoubleCone X :=
    (isDoubleCone_def X).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [coneDepth_def, Fin.rev] at hij <;> simp [X]
  have hXpos : HasPosConeDiag X :=
    (hasPosConeDiag_def X).mpr
      ⟨fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi <;> norm_num [X, Fin.rev],
       fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩
  have hXX : IsXMatrix X := (isXMatrix_def X).mpr ⟨hXC, hXD⟩
  have hQX : (IsQXFactorization A) Q X :=
    (isQXFactorization_def A Q X).mpr ⟨hQP, hXX, hXpos, rfl⟩
  have hnotQD : ¬ IsDoubleCone Q := fun hD ↦ by
    have h10 : Q 1 0 = 0 := (isDoubleCone_def Q).mp hD 1 0 (by simp [coneDepth_def, Fin.rev])
    norm_num [Q] at h10
  have hΔAC : IsCentrosymmetric ΔA := (isCentrosymmetric_revIdent 4).smul _
  have hΔA_ne : ΔA ≠ 0 := by
    intro h0
    have h03 : ΔA 0 3 = 0 := by rw [h0]; rfl
    simp [ΔA, revIdent_apply, Fin.rev] at h03
  have hX_frob : frobNorm X ≤ 9 := by
    refine (sq_le_sq₀ (frobNorm_nonneg X) (by norm_num)).mp ?_
    rw [frobNorm_sq_eq_sum]
    simp only [Fin.sum_univ_four]
    norm_num [X]
  have hX_spec : spectralNorm X ≤ 9 := (spectralNorm_le_frobNorm X).trans hX_frob
  have hXinv_frob : frobNorm X⁻¹ ≤ 4 := by
    let Xinv : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(4 / 15 : ℝ), 1 / 120, -(19 / 120), -(1 / 15)],
        ![0, 3 / 8, -(1 / 8), 0],
        ![0, -(1 / 8), 3 / 8, 0],
        ![-(1 / 15), -(19 / 120), 1 / 120, 4 / 15]]
    have hmul : X * Xinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [X, Xinv, Matrix.mul_apply, Fin.sum_univ_four]
    have hXinv_eq : X⁻¹ = Xinv := Matrix.inv_eq_right_inv hmul
    rw [hXinv_eq]
    refine (sq_le_sq₀ (frobNorm_nonneg Xinv) (by norm_num)).mp ?_
    rw [frobNorm_sq_eq_sum]
    simp only [Fin.sum_univ_four]
    norm_num [Xinv]
  have hXinv_spec : spectralNorm X⁻¹ ≤ 4 := (spectralNorm_le_frobNorm X⁻¹).trans hXinv_frob
  have hGX_le_raw : spectralNorm (qxGX Q X) ≤
      Real.sqrt (1 + (CentroPosDiag.one 4).centroDiagSpread ^ 2) *
        ((CentroPosDiag.one 4).toMatrix⁻¹ * X).l2CondNumber :=
    spectralNorm_qxGX_le hQX (CentroPosDiag.one 4)
  have hGX_le : spectralNorm (qxGX Q X) ≤ 72 := by
    have hspr : (CentroPosDiag.one 4).centroDiagSpread = 1 :=
      CentroPosDiag.centroDiagSpread_one_eq_one (by omega)
    have hl2 : ((CentroPosDiag.one 4).toMatrix⁻¹ * X).l2CondNumber =
        spectralNorm X * spectralNorm X⁻¹ := by
      rw [CentroPosDiag.toMatrix_one, inv_one, Matrix.one_mul, l2CondNumber_def,
        spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
    have hsqrt2 : Real.sqrt (1 + (1 : ℝ) ^ 2) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    rw [hspr, hl2] at hGX_le_raw
    have hprod : Real.sqrt (1 + (1 : ℝ) ^ 2) * (spectralNorm X * spectralNorm X⁻¹) ≤ 2 * (9 * 4) :=
      mul_le_mul hsqrt2 (mul_le_mul hX_spec hXinv_spec (spectralNorm_nonneg X⁻¹) (by norm_num))
        (mul_nonneg (spectralNorm_nonneg X) (spectralNorm_nonneg X⁻¹)) zero_le_two
    linarith
  have hHX_le : spectralNorm (qxHX X) ≤ 144 := by
    have h1 : spectralNorm (Xᵀ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) ≤ 9 := by
      rw [spectralNorm_kronecker, spectralNorm_transpose]
      exact (mul_le_of_le_one_right (spectralNorm_nonneg X) spectralNorm_one_le).trans hX_spec
    have h2 : spectralNorm (X⁻¹ᵀ ⊗ₖ X⁻¹ᵀ) ≤ 16 := by
      rw [spectralNorm_kronecker, spectralNorm_transpose]
      calc (spectralNorm X⁻¹) * spectralNorm X⁻¹ ≤ 4 * 4 :=
            mul_le_mul hXinv_spec hXinv_spec (spectralNorm_nonneg X⁻¹) (by norm_num)
        _ = 16 := by norm_num
    calc spectralNorm (qxHX X)
        = spectralNorm (xvecMatrix 4 * (Xᵀ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) * upxMatrix 4 *
            (X⁻¹ᵀ ⊗ₖ X⁻¹ᵀ)) := by rw [qxHX_def]
      _ ≤ spectralNorm (xvecMatrix 4 * (Xᵀ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) * upxMatrix 4) *
            spectralNorm (X⁻¹ᵀ ⊗ₖ X⁻¹ᵀ) := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm (xvecMatrix 4) *
            spectralNorm (Xᵀ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)) * spectralNorm (upxMatrix 4)) *
            spectralNorm (X⁻¹ᵀ ⊗ₖ X⁻¹ᵀ) :=
          mul_le_mul_of_nonneg_right (spectralNorm_mul_three_le _ _ _) (spectralNorm_nonneg _)
      _ ≤ (1 * 9 * 1) * 16 := by
          refine mul_le_mul ?_ h2 (spectralNorm_nonneg _) (by norm_num)
          exact mul_le_mul (mul_le_mul (spectralNorm_xvecMatrix_le_one 4) h1
            (spectralNorm_nonneg _) zero_le_one) (spectralNorm_upxMatrix_le_one 4)
            (spectralNorm_nonneg _) (by norm_num)
      _ = 144 := by norm_num
  have hΔA_frob : frobNorm ΔA ≤ 1 / 65536 := by
    have hr : frobNorm (revIdent 4) = 2 := by
      refine (sq_eq_sq₀ (frobNorm_nonneg (revIdent 4)) zero_le_two).mp ?_
      rw [frobNorm_sq_eq_sum]
      simp [revIdent_apply, Fin.rev]; norm_num
    rw [show ΔA = (1 / 131072 : ℝ) • revIdent 4 from rfl, frobNorm_smul, hr]
    norm_num
  have hsimp :
      spectralNorm (qxHX X) * (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA < 1 / 2 := by
    have h1 : spectralNorm (qxHX X) * (1 + 2 * spectralNorm (qxGX Q X)) ≤ 144 * (1 + 2 * 72) :=
      mul_le_mul hHX_le (by linarith) (by linarith [spectralNorm_nonneg (qxGX Q X)]) (by norm_num)
    have h2 : spectralNorm (qxHX X) * (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA ≤
        144 * (1 + 2 * 72) * (1 / 65536) :=
      mul_le_mul h1 hΔA_frob (frobNorm_nonneg ΔA) (by norm_num)
    linarith
  have hquad := modified_cond_of_simplified_cond Q X ΔA hsimp
  obtain ⟨dQX, ⟨hdQX, _⟩, huniq⟩ := existsUnique_qx_perturbation_modified hQX hΔAC hquad
  refine ⟨hQX, hΔAC, hΔA_ne, hnotQD, hsimp, hquad, dQX, hdQX, fun dQX' hdQX' ↦ ?_⟩
  obtain ⟨hQeq, hXeq⟩ := isQXFactorization_unique hdQX' hdQX
  exact Prod.ext (add_left_cancel hQeq) (add_left_cancel hXeq)

end Theorem22AndRemarks

end Papers.arxiv_2502_04698
