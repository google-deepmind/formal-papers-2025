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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2508_21022.SVSBounds

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Linear Least-Quadratics Convergence of SVS-SNG, Deterministic NGD, and Second-Moment Bounds

This module formalizes the small-sample convergence theory for linear least-quadratics (LLQ) from
Section 5 and Appendix E of `arXiv:2508.21022v3` under standard Lean axioms, together with all
four preliminary characterizations of the second-moment constant `γ = secondMomentGamma` and a
concrete non-scalar `Fin 2` non-vacuity witness.

## Main declarations

1. **Theorem 5.1**: `secondMomentGamma_pos_of_ne_zero`,
   `norm_toEuclideanLin_sq_le_l2_opNorm_mul_inner_of_posSemidef`, `svs_sng_llq_convergence`,
   `svs_sng_llq_convergence_of_le_div`.
2. **Corollary 5.2**: `ngdLinearIter`, `ngdLinearIter_def`,
   `ngdLinearIter_zero`, `ngdLinearIter_succ`,
   `sngLinearIterPMF_pure_fullRowBatch_eq_pure_ngdLinearIter`, `ngd_llq_convergence`,
   `sngLinearIterPMF_fullBatch_zero_llq_convergence`.
3. **Proposition 5.3**:
   - Part 1: `svsPMF_eq_unifBatchPMF_and_secondMomentGamma_of_mul_transpose_eq_one`,
   - Part 2: `secondMomentGamma_svsPMF_one_le_one`, `secondMomentGamma_svsPMF_one_zero_eq_one`,
   - Part 3: `secondMomentGamma_fullBatch_le_one`,
   - Part 4: `secondMomentGamma_unifBatchPMF_le`.
4. **Non-vacuity witness**: `llq_convergence_fin_two_witness`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 5, Theorem 5.1 and Appendix E: `svs_sng_llq_convergence`,
  `svs_sng_llq_convergence_of_le_div`.
- `arXiv:2508.21022v3`, Section 5, Corollary 5.2 and Appendix E:
  `ngdLinearIter`, `ngd_llq_convergence`, `sngLinearIterPMF_fullBatch_zero_llq_convergence`.
- `arXiv:2508.21022v3`, Section 5, Proposition 5.3 and Appendix E:
  `svsPMF_eq_unifBatchPMF_and_secondMomentGamma_of_mul_transpose_eq_one`,
  `secondMomentGamma_svsPMF_one_le_one`, `secondMomentGamma_svsPMF_one_zero_eq_one`,
  `secondMomentGamma_fullBatch_le_one`, `secondMomentGamma_unifBatchPMF_le`.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Matrix Operator Norm, Quadratic Form, and Finite-Support PMF Helpers -/

private lemma inner_toEuclideanLin_left_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_transpose_left, real_inner_comm]

private lemma toEuclideanLin_mul_apply_aux {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_eigenvectorBasis_aux {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (i : Fin m) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 (hM.mulVec_eigenvectorBasis i)

private lemma exists_entry_ne_zero_aux {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    ∃ i : Fin m, ∃ j : Fin n, A i j ≠ 0 := by
  by_contra hall; push Not at hall; exact hA (Matrix.ext fun i j ↦ hall i j)

private lemma posSemidef_mul_transpose_aux {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    (A * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.posSemidef_conjTranspose_mul_self Aᵀ

private lemma inner_mul_transpose_add_smul_aux {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    ⟪z, (A * Aᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin z⟫_ℝ =
      ‖Aᵀ.toEuclideanLin z‖ ^ 2 + lam * ‖z‖ ^ 2 := by
  rw [map_add, LinearMap.add_apply, inner_add_right, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_transpose_left,
    real_inner_self_eq_norm_sq]

private lemma inner_diagonal_self_aux {n : ℕ} (d : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (Matrix.diagonal d).toEuclideanLin z⟫_ℝ = ∑ i : Fin n, d i * z.ofLp i ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.diagonal d *ᵥ z.ofLp) i * z.ofLp i = d i * z.ofLp i ^ 2
  rw [Matrix.mulVec_diagonal]; ring

private lemma diagonal_const_eq_smul_one_aux {r : ℕ} (c : ℝ) :
    Matrix.diagonal (fun _ : Fin r ↦ c) = c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext a b; by_cases h : a = b <;> simp [h]

private lemma mul_diag_orth_mul_diag_aux {p q r s : ℕ}
    {A : Matrix (Fin p) (Fin r) ℝ} {Q : Matrix (Fin q) (Fin r) ℝ}
    {B : Matrix (Fin s) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (d₁ d₂ : Fin r → ℝ) :
    (A * Matrix.diagonal d₁ * Qᵀ) * (Q * Matrix.diagonal d₂ * Bᵀ) =
      A * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Bᵀ := by
  calc (A * Matrix.diagonal d₁ * Qᵀ) * (Q * Matrix.diagonal d₂ * Bᵀ)
      = A * (Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂) * Bᵀ := by
          simp only [Matrix.mul_assoc]
    _ = A * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Bᵀ := by
          rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma inner_secondMomentMat_eq_sum_aux {m n k : ℕ} (μ : PMF (RowBatch m k))
    (J : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, (secondMomentMat μ J lam).toEuclideanLin x⟫_ℝ =
      ∑ S : RowBatch m k, (μ S).toReal *
        matSeminormSq (sngPrecond μ J lam).pinv
          ((regPinv (subMat S J) lam * batchSelect S).toEuclideanLin x) := by
  rw [secondMomentMat_eq_sum, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, matSeminormSq_def]
  congr 1
  let B := regPinv (subMat S J) lam * batchSelect S
  have hmat : (batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ * (sngPrecond μ J lam).pinv *
      regPinv (subMat S J) lam * batchSelect S = Bᵀ * ((sngPrecond μ J lam).pinv * B) := by
    simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmat, ← toEuclideanLin_mul_apply_aux Bᵀ, ← inner_toEuclideanLin_left_aux,
    ← toEuclideanLin_mul_apply_aux (sngPrecond μ J lam).pinv B]

private lemma l2_opNorm_pos_of_posDef_aux {m : ℕ} [Nonempty (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) : 0 < ‖A‖ := by
  rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact lt_of_lt_of_le hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue

private lemma sum_toReal_pmf_univ_aux {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  rw [tsum_eq_sum (s := Finset.univ) fun a ha ↦ (ha (Finset.mem_univ a)).elim] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_sum fun a _ ↦ μ.apply_ne_top a, ENNReal.toReal_one] at hreal

private lemma integral_mono_of_support_finite_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) {f g : α → ℝ}
    (hle : ∀ x ∈ p.support, f x ≤ g x) :
    ∫ x, f x ∂p.toMeasure ≤ ∫ x, g x ∂p.toMeasure := by
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp f,
    p.integral_toMeasure_eq_sum_of_support_finite hp g]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  simp only [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hle x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg

private lemma integral_const_mul_of_support_finite_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) (c : ℝ) (f : α → ℝ) :
    ∫ x, c * f x ∂p.toMeasure = c * ∫ x, f x ∂p.toMeasure := by
  rw [p.integral_toMeasure_eq_sum_of_support_finite hp,
    p.integral_toMeasure_eq_sum_of_support_finite hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp only [smul_eq_mul]; ring

private lemma inner_le_l2_opNorm_mul_norm_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖M‖ * ‖x‖ ^ 2 := by
  have h2 : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
    have hle := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M).le_opNorm x
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at hle
  calc ⟪x, M.toEuclideanLin x⟫_ℝ
      ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

private lemma l2_opNorm_le_of_inner_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x : EuclideanSpace ℝ (Fin m), ⟪x, M.toEuclideanLin x⟫_ℝ ≤ c * ‖x‖ ^ 2) :
    ‖M‖ ≤ c := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hM.isHermitian,
    pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hM.eigenvalues_nonneg i)]
  have hbound := hle (hM.isHermitian.eigenvectorBasis i)
  have hv_norm : ‖hM.isHermitian.eigenvectorBasis i‖ = 1 :=
    hM.isHermitian.eigenvectorBasis.orthonormal.1 i
  rwa [toEuclideanLin_eigenvectorBasis_aux hM.isHermitian i, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one] at hbound

private lemma minEigenvalue_ge_of_inner_ge {m : ℕ} [Nonempty (Fin m)]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hge : ∀ x : EuclideanSpace ℝ (Fin m), c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ) :
    c ≤ hM.minEigenvalue := by
  rw [hM.minEigenvalue_eq_sInf_range]
  refine le_csInf (Set.range_nonempty hM.eigenvalues) ?_
  rintro _ ⟨i, rfl⟩
  have hbound := hge (hM.eigenvectorBasis i)
  have hv_norm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  rwa [toEuclideanLin_eigenvectorBasis_aux hM i, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one] at hbound

private lemma pinv_eq_inv_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M.pinv = M⁻¹ :=
  (Matrix.IsUnit.isMoorePenroseInverse_inv
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne'))).eq_pinv.symm

private lemma pinv_orthCols_mul_of_isUnit {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B) :
    (Q * B * Qᵀ).pinv = Q * B⁻¹ * Qᵀ := by
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hBiB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hprod1 : (Q * B * Qᵀ) * (Q * B⁻¹ * Qᵀ) = Q * Qᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul,
      ← Matrix.mul_assoc B B⁻¹, hBB]
  have hprod2 : (Q * B⁻¹ * Qᵀ) * (Q * B * Qᵀ) = Q * Qᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul,
      ← Matrix.mul_assoc B⁻¹ B, hBiB]
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · rw [hprod1]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  · rw [hprod2]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  · rw [hprod1, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hprod2, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma norm_transpose_orthCols_le {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Qᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let y := (Q * Qᵀ).toEuclideanLin x
  have hxy : ⟪x, y⟫_ℝ = ‖Qᵀ.toEuclideanLin x‖ ^ 2 := by
    dsimp only [y]
    rw [← real_inner_self_eq_norm_sq, ← toEuclideanLin_mul_apply_aux,
      ← inner_toEuclideanLin_transpose_left]
  have hy_norm : ‖y‖ ^ 2 = ‖Qᵀ.toEuclideanLin x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hxy]; dsimp only [y]
    rw [inner_toEuclideanLin_left_aux, Matrix.transpose_mul, Matrix.transpose_transpose,
      toEuclideanLin_mul_apply_aux, ← Matrix.mul_assoc, Matrix.mul_assoc Q Qᵀ Q, hQ,
      Matrix.mul_one]
  have horth : ⟪x - y, y⟫_ℝ = 0 := by
    rw [inner_sub_left, hxy, real_inner_self_eq_norm_sq, hy_norm, sub_self]
  have hpyth : ‖x‖ ^ 2 = ‖x - y‖ ^ 2 + ‖y‖ ^ 2 := by
    conv_lhs => rw [(sub_add_cancel x y).symm]
    rw [norm_add_sq_real, horth]; ring
  rw [← hy_norm]; linarith [sq_nonneg ‖x - y‖]

private lemma pmf_rowBatch_self_eq_pure_aux {m : ℕ} (μ : PMF (RowBatch m m)) :
    μ = PMF.pure (fullRowBatch m) := by
  ext S; rw [Subsingleton.elim S (fullRowBatch m), PMF.pure_apply_self]
  have htsum : ∑' x : RowBatch m m, μ x = 1 := μ.tsum_coe
  rwa [tsum_eq_single (fullRowBatch m)
    (fun x hx ↦ absurd (Subsingleton.elim x (fullRowBatch m)) hx)] at htsum

private lemma isRankCompactSVD_eq_aux {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    J = D.U * Matrix.diagonal D.s * D.Vᵀ := by
  rw [hD.eq_eval, Matrix.CompactSVD.eval_def]

private lemma isRankCompactSVD_transpose_eq {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
  simpa [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] using
    congrArg Matrix.transpose (isRankCompactSVD_eq_aux hD)

/-- Operator-norm quadratic inequality `‖H v‖² ≤ ‖H‖₂ · ⟪v, H v⟫` for any real positive
semidefinite matrix `H`. -/
theorem norm_toEuclideanLin_sq_le_l2_opNorm_mul_inner_of_posSemidef {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosSemidef) (v : EuclideanSpace ℝ (Fin m)) :
    ‖H.toEuclideanLin v‖ ^ 2 ≤ ‖H‖ * ⟪v, H.toEuclideanLin v⟫_ℝ := by
  let b := hH.isHermitian.eigenvectorBasis
  have hHT : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH.isHermitian
  have hcoeff : ∀ i : Fin m,
      ⟪b i, H.toEuclideanLin v⟫_ℝ = hH.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ := fun i ↦ by
    rw [← inner_toEuclideanLin_transpose_left, hHT,
      toEuclideanLin_eigenvectorBasis_aux hH.isHermitian i, real_inner_smul_left]
  have hnorm_Hv : ‖H.toEuclideanLin v‖ ^ 2 =
      ∑ i : Fin m, (hH.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (H.toEuclideanLin v)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪v, H.toEuclideanLin v⟫_ℝ =
      ∑ i : Fin m, hH.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2 := by
    conv_lhs => lhs; rw [(b.sum_repr' v).symm]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, hcoeff i]; ring
  rw [hnorm_Hv, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlam_le : hH.isHermitian.eigenvalues i ≤ ‖H‖ := by
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hH.isHermitian]
    exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i)
  calc (hH.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ) ^ 2
      = hH.isHermitian.eigenvalues i * (hH.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2) := by ring
    _ ≤ ‖H‖ * (hH.isHermitian.eigenvalues i * ⟪b i, v⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_right hlam_le (mul_nonneg (hH.eigenvalues_nonneg i) (sq_nonneg _))

/-! ### 2. Positivity of `γ` and Theorem 5.1 -/

/-- Under squared volume sampling (`1 ≤ k`, `0 ≤ lam`, `0 < svsPartition`), the second-moment
constant `secondMomentGamma` is strictly positive whenever `J ≠ 0`. -/
theorem secondMomentGamma_pos_of_ne_zero {m n k : ℕ} {J : Matrix (Fin m) (Fin n) ℝ} (hJ : J ≠ 0)
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J k lam) :
    0 < secondMomentGamma (svsPMF J k lam hlam hpart) J lam := by
  let ν := svsPMF J k lam hlam hpart
  have hkm : k ≤ m := le_of_svsPartition_pos hpart
  have hS_ex : ∃ S : RowBatch m k, 0 < svsWeight J lam S ∧ subMat S J ≠ 0 := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hex : ∃ S ∈ (Finset.univ : Finset (RowBatch m k)), 0 < svsWeight J 0 S := by
        by_contra hall; push Not at hall
        linarith [show svsPartition J k 0 ≤ 0 by
          rw [svsPartition_def]; exact Finset.sum_nonpos fun S hS ↦ hall S hS]
      rcases hex with ⟨S, _, hSpos⟩
      refine ⟨S, hSpos, fun hsub0 ↦ ?_⟩
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk1
      have hdet0 : svsWeight J 0 S = 0 := by rw [svsWeight_def, hsub0]; simp [Matrix.det_zero]
      linarith
    · rcases exists_entry_ne_zero_aux hJ with ⟨i₀, j₀, hJij⟩
      have hcard_erase : k - 1 ≤ (Finset.univ.erase i₀ : Finset (Fin m)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
      obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hcard_erase
      have hi₀_not : i₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT'sub h)).1 rfl
      let S : RowBatch m k :=
        ⟨insert i₀ T', by rw [Finset.card_insert_of_notMem hi₀_not, hT'card]; omega⟩
      refine ⟨S, svsWeight_pos_of_lam_pos J hlam_pos S, fun hsub0 ↦ ?_⟩
      have hi₀_mem : i₀ ∈ S.rows := Finset.mem_insert_self i₀ T'
      let r : Fin k := (S.rows.orderIsoOfFin S.card_eq).symm ⟨i₀, hi₀_mem⟩
      have hremb : batchEmb S r = i₀ := by
        rw [batchEmb_apply]
        exact congrArg Subtype.val
          (OrderIso.apply_symm_apply (S.rows.orderIsoOfFin S.card_eq) ⟨i₀, hi₀_mem⟩)
      have h0 : subMat S J r j₀ = 0 := by rw [hsub0]; rfl
      rw [subMat_apply, hremb] at h0; exact hJij h0
  rcases hS_ex with ⟨S, hSpos, hsub_ne⟩
  let A : Matrix (Fin k) (Fin n) ℝ := subMat S J
  let M : Matrix (Fin k) (Fin k) ℝ := A * Aᵀ + lam • 1
  have hdet_pos : 0 < M.det := by simpa only [M, A, svsWeight_def] using hSpos
  have hM_unit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hM_pinv : M.pinv = M⁻¹ := (Matrix.IsUnit.isMoorePenroseInverse_inv hM_unit).eq_pinv.symm
  have hreg_ne : regPinv A lam ≠ 0 := fun h0 ↦ hsub_ne <| Matrix.ext fun a b ↦ by
    have hAT : Aᵀ = 0 := by
      have h1 : regPinv A lam * M = 0 := by rw [h0, Matrix.zero_mul]
      rwa [regPinv_def, hM_pinv, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit),
        Matrix.mul_one] at h1
    simpa only [A, Matrix.transpose_apply, Matrix.zero_apply] using
      congrArg (fun X : Matrix (Fin n) (Fin k) ℝ ↦ X b a) hAT
  rcases exists_entry_ne_zero_aux hreg_ne with ⟨a, b, hab_ne⟩
  let y : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single b (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin n) := (regPinv A lam).toEuclideanLin y
  have hy_ne : w ≠ 0 := fun h0 ↦ hab_ne <| by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp a) h0
    change (regPinv A lam *ᵥ y.ofLp) a = 0 at hc
    rw [Matrix.mulVec] at hc
    simpa only [y, dotProduct, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hc
  have hw_mem : w ∈ LinearMap.range Jᵀ.toEuclideanLin :=
    ⟨((batchSelect S)ᵀ * M.pinv).toEuclideanLin y, by
      dsimp only [w]; rw [toEuclideanLin_mul_apply_aux]; congr 1
      simp only [A, M, regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]⟩
  have hw_pos := matSeminormSq_pinv_sngPrecond_pos_of_mem_range hk1 hlam hpart hw_mem hy_ne
  let z : EuclideanSpace ℝ (Fin m) := (batchSelect S)ᵀ.toEuclideanLin y
  have hquad_pos : 0 < ⟪z, (secondMomentMat ν J lam).toEuclideanLin z⟫_ℝ := by
    rw [inner_secondMomentMat_eq_sum_aux]
    refine Finset.sum_pos' (fun T _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (matSeminormSq_nonneg (posSemidef_pinv (posSemidef_sngPrecond ν J hlam)) _))
      ⟨S, Finset.mem_univ S, ?_⟩
    have hmass_pos : 0 < (ν S).toReal := by
      dsimp only [ν]; rw [toReal_svsPMF_apply]; exact div_pos hSpos hpart
    have hBz : (regPinv (subMat S J) lam * batchSelect S).toEuclideanLin z = w := by
      dsimp only [z, w, A]
      rw [toEuclideanLin_mul_apply_aux, Matrix.mul_assoc, batchSelect_mul_transpose_self S,
        Matrix.mul_one]
    rw [hBz]; exact mul_pos hmass_pos hw_pos
  have hle : ⟪z, (secondMomentMat ν J lam).toEuclideanLin z⟫_ℝ ≤
      secondMomentGamma ν J lam * ‖z‖ ^ 2 := by
    rw [secondMomentGamma_def]; exact inner_le_l2_opNorm_mul_norm_sq _ z
  by_contra hnotpos
  have hzero : secondMomentGamma ν J lam = 0 :=
    le_antisymm (not_lt.mp hnotpos) (secondMomentGamma_nonneg ν J lam)
  rw [hzero, zero_mul] at hle; linarith

private lemma one_step_svs_sng_llq {m n k : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {J : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ H J b) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_mul : η * (secondMomentGamma (svsPMF J k lam hlam hpart) J lam * ‖H‖) ≤ 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    have : Nonempty (Fin m) :=
      Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
    ∫ S, matSeminormSq (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv
        (sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - llqOptParam H J b)
        ∂(svsPMF J k lam hlam hpart).toMeasure ≤
      (1 - η * hH.isHermitian.minEigenvalue * sketchRate (svsPMF J k lam hlam hpart) J lam) *
        matSeminormSq (sngPrecond (svsPMF J k lam hlam hpart) J lam).pinv
          (θ - llqOptParam H J b) := by
  have : Nonempty (Fin m) :=
    Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
  let ν := svsPMF J k lam hlam hpart
  let α := sketchRate ν J lam
  let γ := secondMomentGamma ν J lam
  let θ_star := llqOptParam H J b
  let Wp := (sngPrecond ν J lam).pinv
  let δ := θ - θ_star
  let u := H.toEuclideanLin (J.toEuclideanLin δ)
  have hδ_mem : δ ∈ LinearMap.range Jᵀ.toEuclideanLin :=
    Submodule.sub_mem _ hθ (llqOptParam_mem_range hH.isHermitian J b)
  have hWpT : Wpᵀ = Wp := by
    simpa [Matrix.IsHermitian] using
      (posSemidef_pinv (posSemidef_sngPrecond ν J hlam)).isHermitian
  have hgrad : gradient (llqLoss H b) (J.toEuclideanLin θ) = u := by
    rw [gradient_llqLoss hH.isHermitian, ← mulVec_llqOptParam_eq_of_isConsistentLLQ hH hcons]
    dsimp only [u, δ, θ_star]; rw [map_sub, map_sub]
  have hstep_sub : ∀ S : RowBatch m k,
      sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star =
        δ - η • (regPinv (subMat S J) lam).toEuclideanLin (subVec S u) := fun S ↦ by
    rw [hgrad, sngStep_def]; dsimp only [δ]; abel
  have hexpand : ∀ S : RowBatch m k,
      matSeminormSq Wp (δ - η • (regPinv (subMat S J) lam).toEuclideanLin (subVec S u)) =
        matSeminormSq Wp δ -
          2 * η * ⟪δ, Wp.toEuclideanLin
            ((regPinv (subMat S J) lam).toEuclideanLin (subVec S u))⟫_ℝ +
          η ^ 2 * matSeminormSq Wp
            ((regPinv (subMat S J) lam * batchSelect S).toEuclideanLin u) := by
    intro S
    let dS := (regPinv (subMat S J) lam).toEuclideanLin (subVec S u)
    have hsymm : ⟪dS, Wp.toEuclideanLin δ⟫_ℝ = ⟪δ, Wp.toEuclideanLin dS⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_left_aux, hWpT]
    have hdS_eq : dS = (regPinv (subMat S J) lam * batchSelect S).toEuclideanLin u := by
      dsimp only [dS]; rw [subVec_def, toEuclideanLin_mul_apply_aux]
    rw [matSeminormSq_def, matSeminormSq_def, matSeminormSq_def, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hsymm, ← hdS_eq]
    ring
  have hint_eq :
      ∫ S, matSeminormSq Wp
          (sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star)
          ∂ν.toMeasure =
        matSeminormSq Wp δ -
          2 * η * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ +
          η ^ 2 * ⟪u, (secondMomentMat ν J lam).toEuclideanLin u⟫_ℝ := by
    simp_rw [hstep_sub, hexpand]; rw [integral_rowBatch_eq_sum]
    simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ S : RowBatch m k, (ν S).toReal * matSeminormSq Wp δ = matSeminormSq Wp δ := by
      rw [← Finset.sum_mul, sum_toReal_pmf_univ_aux ν, one_mul]
    have h2 : ∑ S : RowBatch m k, (ν S).toReal *
        (2 * η * ⟪δ, Wp.toEuclideanLin ((regPinv (subMat S J) lam).toEuclideanLin
          (subVec S u))⟫_ℝ) =
        2 * η * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by
      have hpull : ∑ S : RowBatch m k, (ν S).toReal *
          (2 * η * ⟪δ, Wp.toEuclideanLin ((regPinv (subMat S J) lam).toEuclideanLin
            (subVec S u))⟫_ℝ) =
          2 * η * ⟪δ, Wp.toEuclideanLin (∫ S, (regPinv (subMat S J) lam).toEuclideanLin
            (subVec S u) ∂ν.toMeasure)⟫_ℝ := by
        rw [integral_rowBatch_eq_sum, map_sum, inner_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, real_inner_smul_right]; ring
      let D := canonicalRankCompactSVD J
      have hD := isRankCompactSVD_canonicalRankCompactSVD J
      have hVV_T : (D.V * D.Vᵀ)ᵀ = D.V * D.Vᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hpull, integral_svsPMF_regPinv_subVec_eq hk1 hlam hpart u, toEuclideanLin_mul_apply_aux,
        ← Matrix.mul_assoc, pinv_sngPrecond_mul_sngPrecond_eq_compactSVD hD hk1 hlam hpart,
        ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_transpose_left, hVV_T,
        (hD.mul_transpose_V_toEuclideanLin_of_mem_range hδ_mem).1,
        ← inner_toEuclideanLin_left_aux]
    have h3 : ∑ S : RowBatch m k, (ν S).toReal *
        (η ^ 2 * matSeminormSq Wp
          ((regPinv (subMat S J) lam * batchSelect S).toEuclideanLin u)) =
        η ^ 2 * ⟪u, (secondMomentMat ν J lam).toEuclideanLin u⟫_ℝ := by
      rw [inner_secondMomentMat_eq_sum_aux, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [h1, h2, h3]
  have hinner_nonneg : 0 ≤ ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by
    rw [← matSeminormSq_def]; exact matSeminormSq_nonneg hH.posSemidef _
  have hsec_bound : η ^ 2 * ⟪u, (secondMomentMat ν J lam).toEuclideanLin u⟫_ℝ ≤
      η * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by
    have h1 : ⟪u, (secondMomentMat ν J lam).toEuclideanLin u⟫_ℝ ≤ γ * ‖u‖ ^ 2 := by
      dsimp only [γ]; rw [secondMomentGamma_def]; exact inner_le_l2_opNorm_mul_norm_sq _ u
    have h2 := norm_toEuclideanLin_sq_le_l2_opNorm_mul_inner_of_posSemidef hH.posSemidef
      (J.toEuclideanLin δ)
    calc η ^ 2 * ⟪u, (secondMomentMat ν J lam).toEuclideanLin u⟫_ℝ
        ≤ η ^ 2 * (γ * (‖H‖ * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left
            (le_trans h1 (mul_le_mul_of_nonneg_left h2 (secondMomentGamma_nonneg ν J lam)))
            (sq_nonneg η)
      _ = η * (η * (γ * ‖H‖)) *
            ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by ring
      _ ≤ η * 1 * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_mul hη0) hinner_nonneg
      _ = η * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by ring
  have hmin_bound : hH.isHermitian.minEigenvalue * matSeminormSq (Jᵀ * J) δ ≤
      ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by
    have hJTJ : matSeminormSq (Jᵀ * J) δ = ‖J.toEuclideanLin δ‖ ^ 2 := by
      rw [matSeminormSq_def, ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_left_aux,
        real_inner_self_eq_norm_sq]
    simpa only [RCLike.re_to_real, hJTJ] using
      hH.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (J.toEuclideanLin δ)
  have hrate_bound : η * hH.isHermitian.minEigenvalue * α * matSeminormSq Wp δ ≤
      η * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ := by
    calc η * hH.isHermitian.minEigenvalue * α * matSeminormSq Wp δ
        = η * (hH.isHermitian.minEigenvalue * (α * matSeminormSq Wp δ)) := by ring
      _ ≤ η * (hH.isHermitian.minEigenvalue * matSeminormSq (Jᵀ * J) δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sketchRate_mul_matSeminormSq_pinv_sngPrecond_le hk1 hlam hpart δ)
            hH.minEigenvalue_pos.le) hη0
      _ ≤ η * ⟪J.toEuclideanLin δ, H.toEuclideanLin (J.toEuclideanLin δ)⟫_ℝ :=
          mul_le_mul_of_nonneg_left hmin_bound hη0
  change ∫ S, matSeminormSq Wp
      (sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S θ - θ_star)
      ∂ν.toMeasure ≤
    (1 - η * hH.isHermitian.minEigenvalue * α) * matSeminormSq Wp δ
  rw [hint_eq]; linarith

/-- **Theorem 5.1 (`\label{thm:llq}`, Convergence of SVS-SNG for LLQ)**:
For a consistent LLQ instance (`H ≻ 0`, `∃ θ, H J θ = b`) and initial parameter
`θ₀ ∈ range(Jᵀ)`, squared-volume-sampled SNG with `1 ≤ k`, `0 ≤ λ`, `0 < svsPartition J k λ`,
and step size `0 ≤ η` satisfying `η · (γ · ‖H‖₂) ≤ 1` contracts the expected `W̃⁺`-seminorm error
at linear rate `(1 - η · λ_min(H) · α)^t`. -/
theorem svs_sng_llq_convergence {m n k : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {J : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ H J b) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_mul : η * (secondMomentGamma (svsPMF J k lam hlam hpart) J lam * ‖H‖) ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (t : ℕ) :
    let ν := svsPMF J k lam hlam hpart
    let α := sketchRate ν J lam
    let θ_star := llqOptParam H J b
    have : Nonempty (Fin m) :=
      Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
    ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
        ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).toMeasure ≤
      (1 - η * hH.isHermitian.minEigenvalue * α) ^ t *
        matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star) := by
  have : Nonempty (Fin m) :=
    Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
  let ν := svsPMF J k lam hlam hpart
  let α := sketchRate ν J lam
  let θ_star := llqOptParam H J b
  let q : ℝ := 1 - η * hH.isHermitian.minEigenvalue * α
  have hq_nonneg : 0 ≤ q := by
    by_cases hJ0 : J = 0
    · have hP0 : expectedProj ν J lam = 0 := by
        rw [expectedProj_eq_transpose_mul_expectedWeight_mul, hJ0, Matrix.transpose_zero,
          Matrix.zero_mul, Matrix.zero_mul]
      have hα0 : α = 0 := by
        dsimp only [α]; rw [sketchRate_def, hP0, Matrix.minPosSingularValue_zero]
      dsimp only [q]; rw [hα0, mul_zero, sub_zero]; norm_num
    · rcases exists_entry_ne_zero_aux hJ0 with ⟨i₀, j₀, hJij⟩
      let y : EuclideanSpace ℝ (Fin n) := Jᵀ.toEuclideanLin (EuclideanSpace.single i₀ (1 : ℝ))
      have hy_mem : y ∈ LinearMap.range Jᵀ.toEuclideanLin := ⟨_, rfl⟩
      have hy_ne : y ≠ 0 := fun h0 ↦ hJij <| by
        have hc := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j₀) h0
        change (Jᵀ *ᵥ (EuclideanSpace.single i₀ (1 : ℝ)).ofLp) j₀ = 0 at hc
        rw [Matrix.mulVec] at hc
        simpa only [dotProduct, Matrix.transpose_apply, PiLp.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hc
      have hθy_mem := Submodule.add_mem _ (llqOptParam_mem_range hH.isHermitian J b) hy_mem
      have h1 := one_step_svs_sng_llq hH hcons hk1 hlam hpart hη0 hη_mul hθy_mem
      dsimp only at h1
      rw [show θ_star + y - llqOptParam H J b = y from add_sub_cancel_left θ_star y] at h1
      have hlhs_nonneg : 0 ≤ ∫ S, matSeminormSq (sngPrecond ν J lam).pinv
          (sngStep J (gradient (llqLoss H b) (J.toEuclideanLin (θ_star + y))) lam η S
            (θ_star + y) - llqOptParam H J b) ∂ν.toMeasure := by
        rw [integral_rowBatch_eq_sum]
        exact Finset.sum_nonneg fun S _ ↦ smul_nonneg ENNReal.toReal_nonneg
          (matSeminormSq_nonneg (posSemidef_pinv (posSemidef_sngPrecond ν J hlam)) _)
      exact nonneg_of_mul_nonneg_left (le_trans hlhs_nonneg h1)
        (matSeminormSq_pinv_sngPrecond_pos_of_mem_range hk1 hlam hpart hy_mem hy_ne)
  induction t with
  | zero =>
    change ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
        ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ 0).toMeasure ≤
      q ^ 0 * matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star)
    rw [sngLinearIterPMF_def, markovIterPMF_zero, integral_pure_toMeasure, pow_zero, one_mul]
  | succ t ih =>
    change ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
        ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ (t + 1)).toMeasure ≤
      q ^ (t + 1) * matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star)
    rw [sngLinearIterPMF_def, integral_markovIterPMF_succ θ₀ _
      (fun _ _ ↦ support_finite_map_of_support_finite ν (Set.toFinite _) _) t,
      ← sngLinearIterPMF_def]
    have hfin_t := support_finite_sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t
    have hstep_le : ∀ θ ∈ (sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).support,
        (∫ θ', matSeminormSq (sngPrecond ν J lam).pinv (θ' - θ_star)
            ∂(ν.map (fun S ↦ sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S
              θ)).toMeasure) ≤
          q * matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star) := fun θ hθ_supp ↦ by
      rw [integral_map_toMeasure_of_support_finite ν (Set.toFinite _)]
      exact one_step_svs_sng_llq hH hcons hk1 hlam hpart hη0 hη_mul
        (mem_range_transpose_of_mem_support_sngLinearIterPMF (llqLoss H b) J lam η ν hθ₀ t
          hθ_supp)
    calc ∫ θ, (∫ θ', matSeminormSq (sngPrecond ν J lam).pinv (θ' - θ_star)
            ∂(ν.map (fun S ↦ sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) lam η S
              θ)).toMeasure)
            ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).toMeasure
        ≤ ∫ θ, q * matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
            ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).toMeasure :=
          integral_mono_of_support_finite_aux _ hfin_t hstep_le
      _ = q * ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
            ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).toMeasure :=
          integral_const_mul_of_support_finite_aux _ hfin_t q _
      _ ≤ q * (q ^ t * matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star)) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = q ^ (t + 1) * matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star) := by
          rw [pow_succ']; ring

/-- Division step-size form of Theorem 5.1: when `J ≠ 0` and
`0 ≤ η ≤ 1 / (γ · ‖H‖₂)`, SVS-SNG contracts the expected `W̃⁺`-seminorm error at linear rate
`(1 - η · λ_min(H) · α)^t`. -/
theorem svs_sng_llq_convergence_of_le_div {m n k : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ} (hJ : J ≠ 0) {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ H J b) (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hpart : 0 < svsPartition J k lam) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / (secondMomentGamma (svsPMF J k lam hlam hpart) J lam * ‖H‖))
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (t : ℕ) :
    let ν := svsPMF J k lam hlam hpart
    let α := sketchRate ν J lam
    let θ_star := llqOptParam H J b
    have : Nonempty (Fin m) :=
      Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
    ∫ θ, matSeminormSq (sngPrecond ν J lam).pinv (θ - θ_star)
        ∂(sngLinearIterPMF (llqLoss H b) J lam η ν θ₀ t).toMeasure ≤
      (1 - η * hH.isHermitian.minEigenvalue * α) ^ t *
        matSeminormSq (sngPrecond ν J lam).pinv (θ₀ - θ_star) := by
  have : Nonempty (Fin m) :=
    Fin.pos_iff_nonempty.mp (lt_of_lt_of_le hk1 (le_of_svsPartition_pos hpart))
  have hη_mul : η * (secondMomentGamma (svsPMF J k lam hlam hpart) J lam * ‖H‖) ≤ 1 :=
    (le_div_iff₀ (mul_pos (secondMomentGamma_pos_of_ne_zero hJ hk1 hlam hpart)
      (l2_opNorm_pos_of_posDef_aux hH))).mp hη_le
  exact svs_sng_llq_convergence hH hcons hk1 hlam hpart hη0 hη_mul hθ₀ t

/-! ### 3. Corollary 5.2: Convergence of Deterministic NGD for LLQ -/

/-- Deterministic natural gradient descent iterates `θ_{t+1} = ngdStep J (∇L(J θ_t)) λ η θ_t` on a
linear ansatz `v(θ) = J θ`. -/
noncomputable def ngdLinearIter {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => θ₀
  | t + 1 => ngdStep J (gradient L (J.toEuclideanLin (ngdLinearIter L J lam η θ₀ t))) lam η
      (ngdLinearIter L J lam η θ₀ t)

/-- Definitional expansion of `ngdLinearIter`. -/
theorem ngdLinearIter_def {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ngdLinearIter L J lam η θ₀ = fun t ↦
      match t with
      | 0 => θ₀
      | t + 1 => ngdStep J (gradient L (J.toEuclideanLin (ngdLinearIter L J lam η θ₀ t))) lam η
          (ngdLinearIter L J lam η θ₀ t) := by
  funext t; cases t <;> rfl

@[simp]
theorem ngdLinearIter_zero {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ngdLinearIter L J lam η θ₀ 0 = θ₀ := by rfl

@[simp]
theorem ngdLinearIter_succ {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ngdLinearIter L J lam η θ₀ (t + 1) =
      ngdStep J (gradient L (J.toEuclideanLin (ngdLinearIter L J lam η θ₀ t))) lam η
        (ngdLinearIter L J lam η θ₀ t) := by rfl

/-- Full-batch deterministic SNG (`μ = PMF.pure (fullRowBatch m)`) with `0 ≤ lam` coincides with
the Dirac law on `ngdLinearIter`. -/
theorem sngLinearIterPMF_pure_fullRowBatch_eq_pure_ngdLinearIter {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ t : ℕ,
      sngLinearIterPMF L J lam η (PMF.pure (fullRowBatch m)) θ₀ t =
        PMF.pure (ngdLinearIter L J lam η θ₀ t)
  | 0 => by rw [sngLinearIterPMF_def, markovIterPMF_zero, ngdLinearIter_zero]
  | t + 1 => by
    rw [sngLinearIterPMF_def, markovIterPMF_succ, ← sngLinearIterPMF_def,
      sngLinearIterPMF_pure_fullRowBatch_eq_pure_ngdLinearIter L J hlam η θ₀ t, PMF.pure_bind,
      PMF.pure_map, sngStep_eq_ngdStep J _ hlam η (fullRowBatch m), subMat_fullRowBatch,
      subVec_fullRowBatch, ngdLinearIter_succ]

private lemma ngdLinearIter_mem_range {m n : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    ∀ t : ℕ, ngdLinearIter L J lam η θ₀ t ∈ LinearMap.range Jᵀ.toEuclideanLin
  | 0 => hθ₀
  | t + 1 => by
    have heq : sngStep J (gradient L (J.toEuclideanLin (ngdLinearIter L J lam η θ₀ t))) lam η
        (fullRowBatch m) (ngdLinearIter L J lam η θ₀ t) =
        ngdStep J (gradient L (J.toEuclideanLin (ngdLinearIter L J lam η θ₀ t))) lam η
          (ngdLinearIter L J lam η θ₀ t) := by
      rw [sngStep_eq_ngdStep J _ hlam η (fullRowBatch m), subMat_fullRowBatch,
        subVec_fullRowBatch]
    rw [ngdLinearIter_succ, ← heq]
    exact sngStep_mem_range_transpose J _ lam η (fullRowBatch m)
      (ngdLinearIter_mem_range L J hlam η hθ₀ t)

/-- **Corollary 5.2 (`\label{cor:ngd}`, Convergence of NGD for LLQ)**:
For a consistent LLQ instance (`H ≻ 0`, `∃ θ, H J θ = b`), any initial parameter
`θ₀ ∈ range(Jᵀ)`, zero regularization `λ = 0`, and step size `0 ≤ η ≤ 1 / ‖H‖₂`, deterministic
natural gradient descent satisfies
`‖θ_t - θ*‖_{Jᵀ J}² ≤ (1 - η · λ_min(H))^t · ‖θ₀ - θ*‖_{Jᵀ J}²` for all `J` (regardless of
whether `J` has full row rank). -/
theorem ngd_llq_convergence {m n : ℕ} [NeZero m] {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    {J : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ H J b) {η : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / ‖H‖)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) (t : ℕ) :
    matSeminormSq (Jᵀ * J) (ngdLinearIter (llqLoss H b) J 0 η θ₀ t - llqOptParam H J b) ≤
      (1 - η * hH.isHermitian.minEigenvalue) ^ t *
        matSeminormSq (Jᵀ * J) (θ₀ - llqOptParam H J b) := by
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hJT_eq : Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := isRankCompactSVD_transpose_eq hD
  have hproj_J : J * ((Jᵀ * J).pinv * Jᵀ) = D.U * D.Uᵀ := by
    rw [congrArg (· * _) (isRankCompactSVD_eq_aux hD), hD.pinv_transpose_mul_self, hJT_eq,
      mul_diag_orth_mul_diag_aux hD.V_transpose_mul_V,
      mul_diag_orth_mul_diag_aux hD.V_transpose_mul_V]
    have h1 : (fun i ↦ D.s i * ((D.s i ^ 2)⁻¹ * D.s i)) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦ by have hs : D.s i ≠ 0 := (hD.s_pos i).ne'; field_simp [hs]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  have hJT_UUT : Jᵀ * (D.U * D.Uᵀ) = (D.V * D.Vᵀ) * Jᵀ := by
    rw [hJT_eq]
    calc D.V * Matrix.diagonal D.s * D.Uᵀ * (D.U * D.Uᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by
          rw [hU, hV, Matrix.mul_one, Matrix.mul_one]
      _ = D.V * D.Vᵀ * (D.V * Matrix.diagonal D.s * D.Uᵀ) := by simp only [Matrix.mul_assoc]
  have hηH : η * ‖H‖ ≤ 1 := (le_div_iff₀ (l2_opNorm_pos_of_posDef_aux hH)).mp hη_le
  have hq_nonneg : 0 ≤ 1 - η * hH.isHermitian.minEigenvalue := by
    have hle : hH.isHermitian.minEigenvalue ≤ ‖H‖ := by
      rw [hH.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hH.isHermitian.minEigenvalue_le_maxEigenvalue
    linarith [mul_le_mul_of_nonneg_left hle hη0]
  have hJTJ_norm : ∀ x : EuclideanSpace ℝ (Fin n),
      matSeminormSq (Jᵀ * J) x = ‖J.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    rw [matSeminormSq_def, ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_left_aux,
      real_inner_self_eq_norm_sq]
  induction t with
  | zero => rw [ngdLinearIter_zero, pow_zero, one_mul]
  | succ t ih =>
    let θ_t := ngdLinearIter (llqLoss H b) J 0 η θ₀ t
    let θ_star := llqOptParam H J b
    let δ := θ_t - θ_star
    let v := J.toEuclideanLin δ
    let u := H.toEuclideanLin v
    have hδ_mem : δ ∈ LinearMap.range Jᵀ.toEuclideanLin :=
      Submodule.sub_mem _ (ngdLinearIter_mem_range (llqLoss H b) J le_rfl η hθ₀ t)
        (llqOptParam_mem_range hH.isHermitian J b)
    have hgrad : gradient (llqLoss H b) (J.toEuclideanLin θ_t) = u := by
      rw [gradient_llqLoss hH.isHermitian, ← mulVec_llqOptParam_eq_of_isConsistentLLQ hH hcons]
      dsimp only [u, v, δ, θ_star]; rw [map_sub, map_sub]
    have hnext : J.toEuclideanLin (ngdLinearIter (llqLoss H b) J 0 η θ₀ (t + 1) - θ_star) =
        v - η • (D.U * D.Uᵀ).toEuclideanLin u := by
      rw [ngdLinearIter_succ, ngdStep_def, hgrad, zero_smul, add_zero]
      have hsub : θ_t - η • ((Jᵀ * J).pinv * Jᵀ).toEuclideanLin u - θ_star =
          δ - η • ((Jᵀ * J).pinv * Jᵀ).toEuclideanLin u := by dsimp only [δ]; abel
      rw [hsub, map_sub, map_smul, toEuclideanLin_mul_apply_aux, hproj_J]
    have hcross : ⟪v, (D.U * D.Uᵀ).toEuclideanLin u⟫_ℝ = ⟪v, u⟫_ℝ := by
      have hVV_T : (D.V * D.Vᵀ)ᵀ = D.V * D.Vᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      dsimp only [v]
      rw [inner_toEuclideanLin_left_aux, toEuclideanLin_mul_apply_aux, hJT_UUT,
        ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_transpose_left, hVV_T,
        (hD.mul_transpose_V_toEuclideanLin_of_mem_range hδ_mem).1,
        ← inner_toEuclideanLin_left_aux]
    have hcross' : ⟪(D.U * D.Uᵀ).toEuclideanLin u, v⟫_ℝ = ⟪v, u⟫_ℝ := by
      rw [real_inner_comm, hcross]
    have hquad : ‖(D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have heq : ‖(D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2 = ‖D.Uᵀ.toEuclideanLin u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_toEuclideanLin_left_aux, Matrix.transpose_mul, Matrix.transpose_transpose,
          toEuclideanLin_mul_apply_aux, ← Matrix.mul_assoc, Matrix.mul_assoc D.U D.Uᵀ D.U, hU,
          Matrix.mul_one, ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_transpose_left]
      rw [heq]; exact norm_transpose_orthCols_le hU u
    have hstep : ‖v - η • (D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2 ≤
        (1 - η * hH.isHermitian.minEigenvalue) * ‖v‖ ^ 2 := by
      have hexp : ‖v - η • (D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2 =
          ‖v‖ ^ 2 - 2 * η * ⟪v, u⟫_ℝ + η ^ 2 * ‖(D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, hcross, hcross', real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq]; ring
      have hinner_nonneg : 0 ≤ ⟪v, u⟫_ℝ := by
        dsimp only [u]; rw [← matSeminormSq_def]; exact matSeminormSq_nonneg hH.posSemidef v
      have hsec : η ^ 2 * ‖(D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2 ≤ η * ⟪v, u⟫_ℝ := by
        calc η ^ 2 * ‖(D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2
            ≤ η ^ 2 * (‖H‖ * ⟪v, u⟫_ℝ) := mul_le_mul_of_nonneg_left
              (le_trans hquad
                (norm_toEuclideanLin_sq_le_l2_opNorm_mul_inner_of_posSemidef hH.posSemidef v))
              (sq_nonneg η)
          _ = η * (η * ‖H‖) * ⟪v, u⟫_ℝ := by ring
          _ ≤ η * 1 * ⟪v, u⟫_ℝ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηH hη0) hinner_nonneg
          _ = η * ⟪v, u⟫_ℝ := by ring
      have hmin : hH.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, u⟫_ℝ := by
        simpa only [RCLike.re_to_real] using
          hH.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
      have hmin_η : η * hH.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤ η * ⟪v, u⟫_ℝ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmin hη0
      rw [hexp]; linarith
    rw [hJTJ_norm, hnext]
    calc ‖v - η • (D.U * D.Uᵀ).toEuclideanLin u‖ ^ 2
        ≤ (1 - η * hH.isHermitian.minEigenvalue) * matSeminormSq (Jᵀ * J) δ := by
          rw [hJTJ_norm]; exact hstep
      _ ≤ (1 - η * hH.isHermitian.minEigenvalue) *
            ((1 - η * hH.isHermitian.minEigenvalue) ^ t *
              matSeminormSq (Jᵀ * J) (θ₀ - θ_star)) := mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = (1 - η * hH.isHermitian.minEigenvalue) ^ (t + 1) *
            matSeminormSq (Jᵀ * J) (θ₀ - θ_star) := by rw [pow_succ']; ring

/-- Full-batch `sngLinearIterPMF` specialization of Corollary 5.2. -/
theorem sngLinearIterPMF_fullBatch_zero_llq_convergence {m n : ℕ} [NeZero m]
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) {J : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistentLLQ H J b) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / ‖H‖) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) (t : ℕ) :
    ∫ θ, matSeminormSq (Jᵀ * J) (θ - llqOptParam H J b)
        ∂(sngLinearIterPMF (llqLoss H b) J 0 η (PMF.pure (fullRowBatch m)) θ₀ t).toMeasure ≤
      (1 - η * hH.isHermitian.minEigenvalue) ^ t *
        matSeminormSq (Jᵀ * J) (θ₀ - llqOptParam H J b) := by
  rw [sngLinearIterPMF_pure_fullRowBatch_eq_pure_ngdLinearIter (llqLoss H b) J le_rfl η θ₀ t,
    integral_pure_toMeasure]
  exact ngd_llq_convergence hH hcons hη0 hη_le hθ₀ t

/-! ### 4. Proposition 5.3: Characterizations of `γ` -/

/-- **Proposition 5.3(1)**: When `J Jᵀ = I` (`1 ≤ k ≤ m`, `0 ≤ λ`),
squared volume sampling coincides with uniform mini-batch sampling and `γ = 1 / (1 + λ)`. -/
theorem svsPMF_eq_unifBatchPMF_and_secondMomentGamma_of_mul_transpose_eq_one {m n k : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 ≤ lam)
    (hJJT : J * Jᵀ = 1) :
    ∃ hpart : 0 < svsPartition J k lam,
      svsPMF J k lam hlam hpart = unifBatchPMF m k hkm ∧
        secondMomentGamma (svsPMF J k lam hlam hpart) J lam = 1 / (1 + lam) := by
  have hm1 : 1 ≤ m := le_trans hk1 hkm
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
  have h1lam : 0 < 1 + lam := by linarith
  have hmat_S : ∀ S : RowBatch m k,
      subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ) =
        (1 + lam) • (1 : Matrix (Fin k) (Fin k) ℝ) := fun S ↦ by
    have hsub : subMat S J * (subMat S J)ᵀ = 1 := by
      rw [subMat_def, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (batchSelect S) J, hJJT, Matrix.mul_one,
        batchSelect_mul_transpose_self S]
    rw [hsub, add_smul, one_smul]
  have hw_eq : ∀ S : RowBatch m k, svsWeight J lam S = (1 + lam) ^ k := fun S ↦ by
    rw [svsWeight_def, hmat_S S, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hchoose_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hpart_eq : svsPartition J k lam = (m.choose k : ℝ) * (1 + lam) ^ k := by
    rw [svsPartition_def]; simp_rw [hw_eq]
    rw [Finset.sum_const, Finset.card_univ, card_rowBatch, nsmul_eq_mul]
  have hpart : 0 < svsPartition J k lam := by
    rw [hpart_eq]; exact mul_pos hchoose_pos (pow_pos h1lam k)
  have hpmf : svsPMF J k lam hlam hpart = unifBatchPMF m k hkm := by
    ext S; rw [svsPMF_apply, unifBatchPMF_apply, hw_eq S, hpart_eq]
    have hdiv : (1 + lam) ^ k / ((m.choose k : ℝ) * (1 + lam) ^ k) = ((m.choose k : ℝ))⁻¹ := by
      have hpow_ne := (pow_pos h1lam k).ne'; field_simp [hpow_ne, hchoose_pos.ne']
    rw [hdiv, ENNReal.ofReal_inv_of_pos hchoose_pos, ENNReal.ofReal_natCast]
  refine ⟨hpart, hpmf, ?_⟩
  rw [hpmf]
  have hreg_S : ∀ S : RowBatch m k, regPinv (subMat S J) lam = (1 + lam)⁻¹ • (subMat S J)ᵀ :=
    fun S ↦ by
      rw [regPinv_def, hmat_S S,
        show ((1 + lam) • (1 : Matrix (Fin k) (Fin k) ℝ)).pinv =
            (1 + lam)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) by
          rw [← diagonal_const_eq_smul_one_aux (1 + lam),
            show Matrix.diagonal (fun _ : Fin k ↦ 1 + lam) =
              (1 : Matrix (Fin k) (Fin k) ℝ) * Matrix.diagonal (fun _ : Fin k ↦ 1 + lam) *
                (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ by simp,
            pinv_orthCols_diagonal (by simp) (fun _ ↦ h1lam.ne'), Matrix.one_mul,
            Matrix.transpose_one, Matrix.mul_one, diagonal_const_eq_smul_one_aux],
        Matrix.mul_smul, Matrix.mul_one]
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hs_one : ∀ i : Fin J.rank, D.s i = 1 := fun i ↦ by
    have hdiag : D.Uᵀ * (J * Jᵀ) * D.U = Matrix.diagonal (fun r ↦ D.s r ^ 2) := by
      rw [hD.mul_transpose_self]
      have ha : D.Uᵀ * (D.U * Matrix.diagonal (fun r ↦ D.s r ^ 2) * D.Uᵀ) * D.U =
          (D.Uᵀ * D.U) * Matrix.diagonal (fun r ↦ D.s r ^ 2) * (D.Uᵀ * D.U) := by
        simp only [Matrix.mul_assoc]
      rw [ha, hD.U_transpose_mul_U, Matrix.one_mul, Matrix.mul_one]
    rw [hJJT, Matrix.mul_one, hD.U_transpose_mul_U] at hdiag
    have hsq : D.s i ^ 2 = 1 := by
      simpa using congrArg (fun X : Matrix (Fin J.rank) (Fin J.rank) ℝ ↦ X i i) hdiag.symm
    nlinarith [hD.s_pos i]
  have hJTJ : Jᵀ * J = D.V * D.Vᵀ := by
    rw [hD.transpose_mul_self, show (fun i : Fin J.rank ↦ D.s i ^ 2) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ by rw [hs_one i, one_pow], Matrix.diagonal_one, Matrix.mul_one]
  have hR : Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv = D.V * D.Vᵀ := by
    rw [hD.posSemidefRpow_half_pinv_transpose_mul_self,
      show (fun i : Fin J.rank ↦ (D.s i)⁻¹) = fun _ ↦ (1 : ℝ) from
        funext fun i ↦ by rw [hs_one i, inv_one], Matrix.diagonal_one, Matrix.mul_one]
  let c : ℝ := (1 + lam)⁻¹ * ((k : ℝ) / (m : ℝ))
  have hc_pos : 0 < c :=
    mul_pos (inv_pos.mpr h1lam) (div_pos (by exact_mod_cast hk1) (by exact_mod_cast hm1))
  have hexp_P : expectedProj (unifBatchPMF m k hkm) J lam = c • (D.V * D.Vᵀ) := by
    rw [expectedProj_def]
    have hregP : ∀ S : RowBatch m k,
        regProj J lam S = (1 + lam)⁻¹ • (Jᵀ * ((batchSelect S)ᵀ * batchSelect S) * J) :=
      fun S ↦ by
        rw [regProj_def, hreg_S S, Matrix.smul_mul]
        congr 1; simp only [subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]
    simp_rw [hregP]; rw [integral_rowBatch_eq_sum]
    have hpull : (∑ S : RowBatch m k, (unifBatchPMF m k hkm S).toReal •
          ((1 + lam)⁻¹ • (Jᵀ * ((batchSelect S)ᵀ * batchSelect S) * J))) =
        (1 + lam)⁻¹ • (Jᵀ * (∫ S, (batchSelect S)ᵀ * batchSelect S
          ∂(unifBatchPMF m k hkm).toMeasure) * J) := by
      rw [integral_rowBatch_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
    rw [hpull, integral_unifBatchPMF_transpose_batchSelect_mul_self hm1 hkm, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, smul_smul, hJTJ]
  have hWpinv : (sngPrecond (unifBatchPMF m k hkm) J lam).pinv = c⁻¹ • (Jᵀ * J) := by
    have hW : sngPrecond (unifBatchPMF m k hkm) J lam =
        D.V * Matrix.diagonal (fun _ : Fin J.rank ↦ c) * D.Vᵀ := by
      have hVV : (D.V * D.Vᵀ) * (D.V * D.Vᵀ) * (D.V * D.Vᵀ) = D.V * D.Vᵀ := by
        rw [show (D.V * D.Vᵀ) * (D.V * D.Vᵀ) * (D.V * D.Vᵀ) =
            D.V * (D.Vᵀ * D.V) * (D.Vᵀ * D.V) * D.Vᵀ by simp only [Matrix.mul_assoc],
          hD.V_transpose_mul_V, Matrix.mul_one, Matrix.mul_one]
      rw [sngPrecond_def, hR, hexp_P, Matrix.mul_smul, Matrix.smul_mul, hVV,
        diagonal_const_eq_smul_one_aux, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hW, pinv_orthCols_diagonal hD.V_transpose_mul_V (fun _ ↦ hc_pos.ne'), hJTJ,
      diagonal_const_eq_smul_one_aux, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hsec : secondMomentMat (unifBatchPMF m k hkm) J lam =
      (1 / (1 + lam)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [secondMomentMat_def]
    have hterm : ∀ S : RowBatch m k,
        (batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ *
            (sngPrecond (unifBatchPMF m k hkm) J lam).pinv *
            regPinv (subMat S J) lam * batchSelect S =
          ((1 + lam)⁻¹ * c⁻¹ * (1 + lam)⁻¹) • ((batchSelect S)ᵀ * batchSelect S) := fun S ↦ by
      rw [hreg_S S, hWpinv, Matrix.transpose_smul, Matrix.transpose_transpose]
      have hmid : subMat S J * (Jᵀ * J) * (subMat S J)ᵀ = 1 := by
        rw [subMat_def, Matrix.transpose_mul]
        calc batchSelect S * J * (Jᵀ * J) * (Jᵀ * (batchSelect S)ᵀ)
            = batchSelect S * (J * Jᵀ) * (J * Jᵀ) * (batchSelect S)ᵀ := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hJJT, Matrix.mul_one, Matrix.mul_one, batchSelect_mul_transpose_self S]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1
      · ring
      · rw [show (batchSelect S)ᵀ * subMat S J * (Jᵀ * J) * (subMat S J)ᵀ * batchSelect S =
            (batchSelect S)ᵀ * (subMat S J * (Jᵀ * J) * (subMat S J)ᵀ) * batchSelect S by
              simp only [Matrix.mul_assoc], hmid, Matrix.mul_one]
    simp_rw [hterm]; rw [integral_rowBatch_eq_sum]
    have hpull : (∑ S : RowBatch m k, (unifBatchPMF m k hkm S).toReal •
          (((1 + lam)⁻¹ * c⁻¹ * (1 + lam)⁻¹) • ((batchSelect S)ᵀ * batchSelect S))) =
        ((1 + lam)⁻¹ * c⁻¹ * (1 + lam)⁻¹) •
          (∫ S, (batchSelect S)ᵀ * batchSelect S ∂(unifBatchPMF m k hkm).toMeasure) := by
      rw [integral_rowBatch_eq_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    rw [hpull, integral_unifBatchPMF_transpose_batchSelect_mul_self hm1 hkm, smul_smul]; congr 1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk1)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm1)
    dsimp only [c]; field_simp [h1lam.ne', hk_ne, hm_ne]
  rw [secondMomentGamma_def, hsec, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr h1lam), Matrix.PosSemidef.one.l2_opNorm_eq_maxEigenvalue,
    Matrix.IsHermitian.maxEigenvalue_one, mul_one]

private lemma pinv_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.pinv = (M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  by_cases h0 : M 0 0 = 0
  · have hM0 : M = 0 := by ext a b; rw [Fin.eq_zero a, Fin.eq_zero b, h0]; rfl
    rw [hM0, Matrix.pinv_zero, Matrix.zero_apply, inv_zero, zero_smul]
  · have hM : M = (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
      ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp
    rw [hM, pinv_orthCols_diagonal (by simp) (fun _ ↦ h0)]
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp

private lemma secondMomentMat_svsPMF_one_eq_diagonal {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J 1 lam) :
    secondMomentMat (svsPMF J 1 lam hlam hpart) J lam =
      Matrix.diagonal (fun i : Fin m ↦
        let a := ∑ j : Fin n, J i j ^ 2
        if a + lam = 0 then 0 else a / (a + lam)) := by
  let ν := svsPMF J 1 lam hlam hpart
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hd_eq : ∀ i : Fin J.rank,
      svsCompactDiagEntry J lam 1 i = (svsPartition J 1 lam)⁻¹ := fun i ↦ by
    rw [svsCompactDiagEntry_apply, svsDiagEntry_apply, Nat.sub_self, Multiset.esymm_zero,
      ← svsPartition_eq_esymm J 1 lam, one_div]
  have hWpinv : (sngPrecond ν J lam).pinv = (svsPartition J 1 lam) • (D.V * D.Vᵀ) := by
    rw [pinv_sngPrecond_svsPMF_eq_compactSVD hD le_rfl hlam hpart]
    have hfn : (fun i : Fin J.rank ↦ (svsCompactDiagEntry J lam 1 i)⁻¹) =
        fun _ ↦ svsPartition J 1 lam := funext fun i ↦ by rw [hd_eq i, inv_inv]
    rw [hfn, diagonal_const_eq_smul_one_aux, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hJ_VVT : J * (D.V * D.Vᵀ) = J := by
    calc J * (D.V * D.Vᵀ)
        = (D.U * Matrix.diagonal D.s * D.Vᵀ) * (D.V * D.Vᵀ) :=
          congrArg (· * _) (isRankCompactSVD_eq_aux hD)
      _ = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hD.V_transpose_mul_V, Matrix.mul_one, ← isRankCompactSVD_eq_aux hD]
  rw [secondMomentMat_eq_sum]
  have hterm : ∀ S : RowBatch m 1,
      (ν S).toReal • ((batchSelect S)ᵀ * (regPinv (subMat S J) lam)ᵀ * (sngPrecond ν J lam).pinv *
          regPinv (subMat S J) lam * batchSelect S) =
        (let a := ∑ j : Fin n, J (batchEmb S 0) j ^ 2
         if a + lam = 0 then 0 else a / (a + lam)) • ((batchSelect S)ᵀ * batchSelect S) := by
    intro S
    let a := ∑ j : Fin n, J (batchEmb S 0) j ^ 2
    have hsub_sq : (subMat S J * (subMat S J)ᵀ) 0 0 = a := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, subMat_apply, sq, a]
    have hM_entry : (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
        a + lam := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
        mul_one, hsub_sq]
    have hwS : svsWeight J lam S = a + lam := by rw [svsWeight_def, Matrix.det_fin_one, hM_entry]
    have hreg : regPinv (subMat S J) lam = (a + lam)⁻¹ • (subMat S J)ᵀ := by
      rw [regPinv_def, pinv_fin_one, hM_entry, Matrix.mul_smul, Matrix.mul_one]
    have hsub_mat : subMat S J * (subMat S J)ᵀ = a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext r c; rw [Fin.eq_zero r, Fin.eq_zero c]; simp [hsub_sq]
    have hsub_VVT : subMat S J * (D.V * D.Vᵀ) = subMat S J := by
      rw [subMat_def, Matrix.mul_assoc, hJ_VVT]
    rw [toReal_svsPMF_apply, hwS, hreg, hWpinv, Matrix.transpose_smul, Matrix.transpose_transpose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hmid : (batchSelect S)ᵀ * subMat S J * (D.V * D.Vᵀ) * (subMat S J)ᵀ * batchSelect S =
        a • ((batchSelect S)ᵀ * batchSelect S) := by
      calc (batchSelect S)ᵀ * subMat S J * (D.V * D.Vᵀ) * (subMat S J)ᵀ * batchSelect S
          = (batchSelect S)ᵀ * (subMat S J * (D.V * D.Vᵀ)) * (subMat S J)ᵀ * batchSelect S := by
              simp only [Matrix.mul_assoc]
        _ = (batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ) * batchSelect S := by
              rw [hsub_VVT]; simp only [Matrix.mul_assoc]
        _ = a • ((batchSelect S)ᵀ * batchSelect S) := by
              rw [hsub_mat, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hmid, smul_smul]
    congr 1
    change (a + lam) / svsPartition J 1 lam *
        ((a + lam)⁻¹ * (svsPartition J 1 lam * (a + lam)⁻¹)) * a =
      if a + lam = 0 then 0 else a / (a + lam)
    split_ifs with h0
    · rw [h0, zero_div, zero_mul, zero_mul]
    · field_simp [h0, hpart.ne']
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
  ext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, transpose_batchSelect_mul_self_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    let S_p : RowBatch m 1 := ⟨{p}, Finset.card_singleton p⟩
    have hS_p_emb : batchEmb S_p 0 = p := Finset.mem_singleton.mp (batchEmb_mem_rows S_p 0)
    rw [Finset.sum_eq_single S_p]
    · simp only [Finset.mem_singleton, ↓reduceIte, hS_p_emb, S_p]
    · intro S _ hne
      have hp_not : p ∉ S.rows := fun hp_in ↦ hne (by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp S.card_eq
        have hyp : p = y := by simpa [hy] using hp_in
        subst hyp; ext x; simp [hy, S_p])
      simp [hp_not]
    · intro h; exact absurd (Finset.mem_univ S_p) h
  · simp [hpq]

/-- **Proposition 5.3(2)**: For batch size `k = 1` under squared volume
sampling (`0 ≤ λ`, `0 < svsPartition J 1 λ`), `γ ≤ 1`. -/
theorem secondMomentGamma_svsPMF_one_le_one {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J 1 lam) :
    secondMomentGamma (svsPMF J 1 lam hlam hpart) J lam ≤ 1 := by
  let ν := svsPMF J 1 lam hlam hpart
  let d : Fin m → ℝ := fun i ↦
    let a := ∑ j : Fin n, J i j ^ 2
    if a + lam = 0 then 0 else a / (a + lam)
  have hd_le : ∀ i : Fin m, d i ≤ 1 := fun i ↦ by
    dsimp only [d]
    have ha : 0 ≤ ∑ j : Fin n, J i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    split_ifs with h0
    · norm_num
    · exact (div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))).mpr (by linarith)
  rw [secondMomentGamma_def]
  refine l2_opNorm_le_of_inner_le (posSemidef_secondMomentMat ν J hlam) zero_le_one fun x ↦ ?_
  rw [secondMomentMat_svsPMF_one_eq_diagonal hlam hpart, inner_diagonal_self_aux, one_mul,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  calc d i * x.ofLp i ^ 2 ≤ 1 * x.ofLp i ^ 2 := mul_le_mul_of_nonneg_right (hd_le i) (sq_nonneg _)
    _ = x.ofLp i ^ 2 := one_mul _

/-- Sharpness of Proposition 5.3(2) at `λ = 0`: when `k = 1`, `λ = 0`, and `J ≠ 0`, `γ = 1`. -/
theorem secondMomentGamma_svsPMF_one_zero_eq_one {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : J ≠ 0) (hpart : 0 < svsPartition J 1 0) :
    secondMomentGamma (svsPMF J 1 0 le_rfl hpart) J 0 = 1 := by
  refine le_antisymm (secondMomentGamma_svsPMF_one_le_one le_rfl hpart) ?_
  rcases exists_entry_ne_zero_aux hJ with ⟨i₀, j₀, hJij⟩
  have ha_pos : 0 < ∑ j : Fin n, J i₀ j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hJij⟩
  let e := EuclideanSpace.single i₀ (1 : ℝ)
  have hle := inner_le_l2_opNorm_mul_norm_sq (secondMomentMat (svsPMF J 1 0 le_rfl hpart) J 0) e
  have he_norm : ‖e‖ = 1 := by simp [e]
  rw [he_norm, one_pow, mul_one, ← secondMomentGamma_def,
    secondMomentMat_svsPMF_one_eq_diagonal le_rfl hpart, inner_diagonal_self_aux] at hle
  have hval : (∑ i : Fin m,
      (let a := ∑ j : Fin n, J i j ^ 2; if a + 0 = 0 then 0 else a / (a + 0)) * e.ofLp i ^ 2) =
      1 := by
    rw [Finset.sum_eq_single i₀]
    · simp only [e, PiLp.single_apply, ↓reduceIte, one_pow, mul_one, add_zero, ha_pos.ne']
      exact div_self ha_pos.ne'
    · intro i _ hne; simp [e, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  linarith

/-- **Proposition 5.3(3)**: For full batch size `k = m`, any law `μ` on
`RowBatch m m`, and any `0 ≤ λ`, `γ ≤ 1`. -/
theorem secondMomentGamma_fullBatch_le_one {m n : ℕ} (μ : PMF (RowBatch m m))
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    secondMomentGamma μ J lam ≤ 1 := by
  rw [pmf_rowBatch_self_eq_pure_aux μ]
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hJT_eq : Jᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := isRankCompactSVD_transpose_eq hD
  let f : Fin J.rank → ℝ := fun i ↦ D.s i / (D.s i ^ 2 + lam)
  have hden_pos : ∀ i : Fin J.rank, 0 < D.s i ^ 2 + lam := fun i ↦ by
    linarith [pow_pos (hD.s_pos i) 2]
  have hreg_eq : regPinv J lam = D.V * Matrix.diagonal f * D.Uᵀ := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [regPinv_def, zero_smul, add_zero, hD.pinv_mul_transpose_self, hJT_eq,
        mul_diag_orth_mul_diag_aux hU]
      congr 2; congr 1; funext i; dsimp only [f]; rw [add_zero, div_eq_mul_inv]
    · let M : Matrix (Fin m) (Fin m) ℝ := J * Jᵀ + lam • 1
      have hM_pd : M.PosDef := (Matrix.PosDef.one.smul hlam_pos).posSemidef_add
        (posSemidef_mul_transpose_aux J)
      have hM_inv : M * M⁻¹ = 1 :=
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne')
      have hmul_M : (D.V * Matrix.diagonal f * D.Uᵀ) * M = Jᵀ := by
        dsimp only [M]
        rw [Matrix.mul_add, hD.mul_transpose_self, Matrix.mul_smul, Matrix.mul_one, hJT_eq,
          mul_diag_orth_mul_diag_aux hU]
        have h2 : lam • (D.V * Matrix.diagonal f * D.Uᵀ) =
            D.V * Matrix.diagonal (fun i ↦ f i * lam) * D.Uᵀ := by
          ext a b; simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            split_ifs <;> ring
        rw [h2, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext a b; simp only [Matrix.add_apply, Matrix.diagonal_apply]
        split_ifs with hab
        · subst hab; dsimp only [f, D]; have hd := (hden_pos a).ne'; dsimp only [D] at hd
          field_simp [hd]
        · simp
      rw [regPinv_def, pinv_eq_inv_of_posDef hM_pd, ← hmul_M, Matrix.mul_assoc, hM_inv,
        Matrix.mul_one]
  have hexp_P : expectedProj (PMF.pure (fullRowBatch m)) J lam =
      D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 / (D.s i ^ 2 + lam)) * D.Vᵀ := by
    rw [expectedProj_def, integral_pure_toMeasure, regProj_def, subMat_fullRowBatch, hreg_eq,
      congrArg (_ * ·) (isRankCompactSVD_eq_aux hD), mul_diag_orth_mul_diag_aux hU]
    congr 2; congr 1; funext i; dsimp only [f]; ring
  have hW : sngPrecond (PMF.pure (fullRowBatch m)) J lam =
      D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2 + lam)⁻¹) * D.Vᵀ := by
    rw [sngPrecond_def, hD.posSemidefRpow_half_pinv_transpose_mul_self, hexp_P,
      mul_diag_orth_mul_diag_aux hV, mul_diag_orth_mul_diag_aux hV]
    congr 2; congr 1; funext i
    have hs := (hD.s_pos i).ne'
    have hd : (canonicalRankCompactSVD J).s i ^ 2 + lam ≠ 0 := (hden_pos i).ne'
    dsimp only [D]; field_simp [hs, hd]
  have hWpinv : (sngPrecond (PMF.pure (fullRowBatch m)) J lam).pinv =
      D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 + lam) * D.Vᵀ := by
    rw [hW, pinv_orthCols_diagonal hV fun i ↦ inv_ne_zero (hden_pos i).ne']
    congr 2; congr 1; funext i; exact inv_inv _
  have hsec : secondMomentMat (PMF.pure (fullRowBatch m)) J lam =
      D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2 / (D.s i ^ 2 + lam)) * D.Uᵀ := by
    rw [secondMomentMat_def, integral_pure_toMeasure, batchSelect_fullRowBatch,
      subMat_fullRowBatch, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hreg_eq, hWpinv,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc D.U, mul_diag_orth_mul_diag_aux hV,
      mul_diag_orth_mul_diag_aux hV]
    congr 2; congr 1; funext i; dsimp only [f]
    have hd : D.s i ^ 2 + lam ≠ 0 := (hden_pos i).ne'; field_simp [hd]
  rw [secondMomentGamma_def]
  refine l2_opNorm_le_of_inner_le
    (posSemidef_secondMomentMat (PMF.pure (fullRowBatch m)) J hlam) zero_le_one fun x ↦ ?_
  rw [hsec, one_mul, ← toEuclideanLin_mul_apply_aux, ← toEuclideanLin_mul_apply_aux,
    ← inner_toEuclideanLin_transpose_left D.U, inner_diagonal_self_aux]
  calc ∑ i : Fin J.rank, (D.s i ^ 2 / (D.s i ^ 2 + lam)) * (D.Uᵀ.toEuclideanLin x).ofLp i ^ 2
      ≤ ∑ i : Fin J.rank, 1 * (D.Uᵀ.toEuclideanLin x).ofLp i ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((div_le_one (hden_pos i)).mpr (by linarith)) (sq_nonneg _)
    _ = ‖D.Uᵀ.toEuclideanLin x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_mul, Real.norm_eq_abs, sq_abs]
    _ ≤ ‖x‖ ^ 2 := norm_transpose_orthCols_le hU x

/-- **Proposition 5.3(4)**: For uniform mini-batch sampling (`k ≤ m`) and
strictly positive regularization `0 < λ`, `γ ≤ 1 + (k / λ) · max_i ‖J_i‖²`. -/
theorem secondMomentGamma_unifBatchPMF_le {m n k : ℕ} (hkm : k ≤ m)
    (J : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    secondMomentGamma (unifBatchPMF m k hkm) J lam ≤
      1 + (k : ℝ) / lam * (⨆ i : Fin m, ∑ j : Fin n, J i j ^ 2) := by
  let M_row : ℝ := ⨆ i : Fin m, ∑ j : Fin n, J i j ^ 2
  have hM_nonneg : 0 ≤ M_row := Real.iSup_nonneg fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_ge_one : 1 ≤ 1 + (k : ℝ) / lam * M_row := by
    linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg k) hlam.le) hM_nonneg]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hsec0 : secondMomentMat (unifBatchPMF m 0 hkm) J lam = 0 := by
      rw [secondMomentMat_eq_sum]
      exact Finset.sum_eq_zero fun S _ ↦ by
        rw [show batchSelect S = 0 by ext r _; exact Fin.elim0 r]; simp
    rw [secondMomentGamma_def, hsec0, norm_zero]; linarith
  by_cases hJ0 : J = 0
  · have hsec0 : secondMomentMat (unifBatchPMF m k hkm) J lam = 0 := by
      rw [secondMomentMat_eq_sum]
      exact Finset.sum_eq_zero fun S _ ↦ by simp [subMat_def, hJ0, regPinv_def]
    rw [secondMomentGamma_def, hsec0, norm_zero]; linarith
  have hm1 : 1 ≤ m := le_trans hkpos hkm
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm1
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hkpos
  have hrow_le : ∀ i : Fin m, ∑ j : Fin n, J i j ^ 2 ≤ M_row := fun i ↦
    le_ciSup (f := fun r : Fin m ↦ ∑ j : Fin n, J r j ^ 2) (Set.finite_range _).bddAbove i
  let μ := unifBatchPMF m k hkm
  let C : ℝ := lam + (k : ℝ) * M_row
  have hC_pos : 0 < C := by linarith [mul_nonneg (Nat.cast_nonneg k) hM_nonneg]
  have hAS_pd : ∀ S : RowBatch m k,
      (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := fun S ↦
    (Matrix.PosDef.one.smul hlam).posSemidef_add (posSemidef_mul_transpose_aux (subMat S J))
  have hAS_inv_bounds : ∀ (S : RowBatch m k) (y : EuclideanSpace ℝ (Fin k)),
      C⁻¹ * ‖y‖ ^ 2 ≤
          ⟪y, (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin
            y⟫_ℝ ∧
        ⟪y, (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin
            y⟫_ℝ ≤ lam⁻¹ * ‖y‖ ^ 2 := fun S y ↦ by
    let AS := subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)
    have hpd : AS.PosDef := hAS_pd S
    have hmin_ge : lam ≤ hpd.isHermitian.minEigenvalue :=
      minEigenvalue_ge_of_inner_ge hpd.isHermitian fun z ↦ by
        rw [inner_mul_transpose_add_smul_aux]
        linarith [sq_nonneg ‖(subMat S J)ᵀ.toEuclideanLin z‖]
    have hnorm_le : ‖AS‖ ≤ C := by
      refine l2_opNorm_le_of_inner_le hpd.posSemidef hC_pos.le fun z ↦ ?_
      rw [inner_mul_transpose_add_smul_aux]
      have h2 : ‖(subMat S J)ᵀ.toEuclideanLin z‖ ^ 2 ≤ ((k : ℝ) * M_row) * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcs : ∀ j : Fin n, ‖((subMat S J)ᵀ.toEuclideanLin z).ofLp j‖ ^ 2 ≤
            (∑ r : Fin k, subMat S J r j ^ 2) * ‖z‖ ^ 2 := fun j ↦ by
          change ‖((subMat S J)ᵀ *ᵥ z.ofLp) j‖ ^ 2 ≤ _
          rw [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, EuclideanSpace.norm_sq_eq]
          simp_rw [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ subMat S J r j)
            (fun r ↦ z.ofLp r)
        calc ∑ j : Fin n, ‖((subMat S J)ᵀ.toEuclideanLin z).ofLp j‖ ^ 2
            ≤ ∑ j : Fin n, (∑ r : Fin k, subMat S J r j ^ 2) * ‖z‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hcs j
          _ = (∑ r : Fin k, ∑ j : Fin n, subMat S J r j ^ 2) * ‖z‖ ^ 2 := by
              rw [← Finset.sum_mul, Finset.sum_comm]
          _ ≤ (∑ _r : Fin k, M_row) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum fun r _ ↦ by simp_rw [subMat_apply]; exact hrow_le _)
              (sq_nonneg _)
          _ = ((k : ℝ) * M_row) * ‖z‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [C]; linarith
    have hqb := hpd.inv_quadratic_bounds y; simp only [RCLike.re_to_real] at hqb
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hC_pos (l2_opNorm_pos_of_posDef_aux hpd)).mpr hnorm_le) (sq_nonneg _))
        hqb.1,
      le_trans hqb.2 (mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hpd.minEigenvalue_pos hlam).mpr hmin_ge) (sq_nonneg _))⟩
  let Wbar := expectedWeight μ J lam
  let c_low : ℝ := C⁻¹ * ((k : ℝ) / (m : ℝ))
  let c_high : ℝ := lam⁻¹ * ((k : ℝ) / (m : ℝ))
  have hc_low_pos : 0 < c_low :=
    mul_pos (inv_pos.mpr hC_pos) (div_pos (by exact_mod_cast hkpos) (by exact_mod_cast hm1))
  have hWbar_sum : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, Wbar.toEuclideanLin x⟫_ℝ = ∑ S : RowBatch m k, (μ S).toReal *
        ⟪(batchSelect S).toEuclideanLin x,
          (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin
            ((batchSelect S).toEuclideanLin x)⟫_ℝ := fun x ↦ by
    dsimp only [Wbar]; rw [expectedWeight_eq_sum, map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, pinv_eq_inv_of_posDef (hAS_pd S),
      ← toEuclideanLin_mul_apply_aux, ← toEuclideanLin_mul_apply_aux,
      ← inner_toEuclideanLin_left_aux]
  have hWbar_bounds : ∀ x : EuclideanSpace ℝ (Fin m),
      c_low * ‖x‖ ^ 2 ≤ ⟪x, Wbar.toEuclideanLin x⟫_ℝ ∧
        ⟪x, Wbar.toEuclideanLin x⟫_ℝ ≤ c_high * ‖x‖ ^ 2 := fun x ↦ by
    have hsum_sel : ∑ S : RowBatch m k, (μ S).toReal * ‖(batchSelect S).toEuclideanLin x‖ ^ 2 =
        ((k : ℝ) / (m : ℝ)) * ‖x‖ ^ 2 := by
      have hq := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ ⟪x, M.toEuclideanLin x⟫_ℝ)
        (integral_unifBatchPMF_transpose_batchSelect_mul_self hm1 hkm)
      rw [integral_rowBatch_eq_sum, map_sum, LinearMap.sum_apply, inner_sum, map_smul,
        LinearMap.smul_apply, real_inner_smul_right, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq] at hq
      rw [← hq]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, ← toEuclideanLin_mul_apply_aux,
        ← inner_toEuclideanLin_left_aux, real_inner_self_eq_norm_sq]
    rw [hWbar_sum x]
    refine ⟨?_, ?_⟩
    · calc c_low * ‖x‖ ^ 2
          = ∑ S : RowBatch m k,
              (μ S).toReal * (C⁻¹ * ‖(batchSelect S).toEuclideanLin x‖ ^ 2) := by
            dsimp only [c_low]; rw [mul_assoc, ← hsum_sel, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ _ := Finset.sum_le_sum fun S _ ↦
            mul_le_mul_of_nonneg_left (hAS_inv_bounds S _).1 ENNReal.toReal_nonneg
    · calc _ ≤ ∑ S : RowBatch m k,
              (μ S).toReal * (lam⁻¹ * ‖(batchSelect S).toEuclideanLin x‖ ^ 2) :=
            Finset.sum_le_sum fun S _ ↦
              mul_le_mul_of_nonneg_left (hAS_inv_bounds S _).2 ENNReal.toReal_nonneg
        _ = c_high * ‖x‖ ^ 2 := by
            dsimp only [c_high]; rw [mul_assoc, ← hsum_sel, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let D := canonicalRankCompactSVD J
  have hD := isRankCompactSVD_canonicalRankCompactSVD J
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hrank_pos : 0 < J.rank := by
    by_contra hr0; have hz : J.rank = 0 := Nat.eq_zero_of_not_pos hr0
    apply hJ0; conv_lhs => rw [hD.eq_eval]
    ext a b; rw [Matrix.CompactSVD.eval_apply]
    exact Finset.sum_eq_zero fun r _ ↦ Fin.elim0 (hz ▸ r)
  have : Nonempty (Fin J.rank) := Fin.pos_iff_nonempty.mp hrank_pos
  let B : Matrix (Fin J.rank) (Fin J.rank) ℝ := D.Uᵀ * Wbar * D.U
  have hW_eq : sngPrecond μ J lam = D.V * B * D.Vᵀ := by
    rw [sngPrecond_def, expectedProj_eq_transpose_mul_expectedWeight_mul,
      hD.posSemidefRpow_half_pinv_transpose_mul_self]
    have hRJT : D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ * Jᵀ = D.V * D.Uᵀ := by
      rw [isRankCompactSVD_transpose_eq hD, mul_diag_orth_mul_diag_aux hV,
        show (fun i ↦ (D.s i)⁻¹ * D.s i) = fun _ ↦ (1 : ℝ) from
          funext fun i ↦ inv_mul_cancel₀ (hD.s_pos i).ne', Matrix.diagonal_one, Matrix.mul_one]
    have hJR : J * (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ) = D.U * D.Vᵀ := by
      simpa [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] using
        congrArg Matrix.transpose hRJT
    calc (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ) * (Jᵀ * Wbar * J) *
          (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ)
        = (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ * Jᵀ) * Wbar *
            (J * (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ)) := by
            simp only [Matrix.mul_assoc]
      _ = D.V * B * D.Vᵀ := by rw [hRJT, hJR]; simp only [B, Matrix.mul_assoc]
  have hB_ge : ∀ z : EuclideanSpace ℝ (Fin J.rank),
      c_low * ‖z‖ ^ 2 ≤ ⟪z, B.toEuclideanLin z⟫_ℝ := fun z ↦ by
    have hnorm_Uz : ‖D.U.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← inner_toEuclideanLin_transpose_left, toEuclideanLin_mul_apply_aux, hU,
        Matrix.toLpLin_one, LinearMap.id_apply]
    dsimp only [B]
    rw [← toEuclideanLin_mul_apply_aux, ← toEuclideanLin_mul_apply_aux,
      ← inner_toEuclideanLin_left_aux, ← hnorm_Uz]
    exact (hWbar_bounds (D.U.toEuclideanLin z)).1
  have hBH : B.IsHermitian := by
    have hWH : Wbarᵀ = Wbar := by
      simpa [Matrix.IsHermitian] using (posSemidef_expectedWeight μ J hlam.le).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hWH]
  have hB_min_ge := minEigenvalue_ge_of_inner_ge hBH hB_ge
  have hB_pd : B.PosDef :=
    hBH.posDef_iff_minEigenvalue_pos.mpr (lt_of_lt_of_le hc_low_pos hB_min_ge)
  have hWpinv_eq : (sngPrecond μ J lam).pinv = D.V * B⁻¹ * D.Vᵀ := by
    rw [hW_eq]
    exact pinv_orthCols_mul_of_isUnit hV
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'))
  have hWpinv_le : ∀ w : EuclideanSpace ℝ (Fin n),
      matSeminormSq (sngPrecond μ J lam).pinv w ≤ c_low⁻¹ * ‖w‖ ^ 2 := fun w ↦ by
    rw [matSeminormSq_def, hWpinv_eq, ← toEuclideanLin_mul_apply_aux,
      ← toEuclideanLin_mul_apply_aux, ← inner_toEuclideanLin_transpose_left D.V]
    have hqb := (hB_pd.inv_quadratic_bounds (D.Vᵀ.toEuclideanLin w)).2
    simp only [RCLike.re_to_real] at hqb
    calc ⟪D.Vᵀ.toEuclideanLin w, B⁻¹.toEuclideanLin (D.Vᵀ.toEuclideanLin w)⟫_ℝ
        ≤ hB_pd.isHermitian.minEigenvalue⁻¹ * ‖D.Vᵀ.toEuclideanLin w‖ ^ 2 := hqb
      _ ≤ c_low⁻¹ * ‖D.Vᵀ.toEuclideanLin w‖ ^ 2 := mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ hB_pd.minEigenvalue_pos hc_low_pos).mpr hB_min_ge) (sq_nonneg _)
      _ ≤ c_low⁻¹ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left
          (norm_transpose_orthCols_le hV w) (inv_nonneg.mpr hc_low_pos.le)
  rw [secondMomentGamma_def]
  refine l2_opNorm_le_of_inner_le (posSemidef_secondMomentMat μ J hlam.le)
    (by linarith) fun x ↦ ?_
  rw [inner_secondMomentMat_eq_sum_aux]
  have hterm_le : ∀ S : RowBatch m k,
      (μ S).toReal * matSeminormSq (sngPrecond μ J lam).pinv
          ((regPinv (subMat S J) lam * batchSelect S).toEuclideanLin x) ≤
        c_low⁻¹ * ((μ S).toReal *
          ⟪(batchSelect S).toEuclideanLin x,
            (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin
              ((batchSelect S).toEuclideanLin x)⟫_ℝ) := fun S ↦ by
    let wS := (regPinv (subMat S J) lam * batchSelect S).toEuclideanLin x
    let yS := (batchSelect S).toEuclideanLin x
    let AS := subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)
    have hAS_pd_S : AS.PosDef := hAS_pd S
    have hwS_sq : ‖wS‖ ^ 2 ≤ ⟪yS, AS⁻¹.toEuclideanLin yS⟫_ℝ := by
      let qS := AS⁻¹.toEuclideanLin yS
      have hwS_eq : wS = (subMat S J)ᵀ.toEuclideanLin qS := by
        dsimp only [wS, qS, yS, AS]
        rw [regPinv_def, pinv_eq_inv_of_posDef hAS_pd_S, toEuclideanLin_mul_apply_aux,
          toEuclideanLin_mul_apply_aux, Matrix.mul_assoc]
      have hAS_qS : AS.toEuclideanLin qS = yS := by
        dsimp only [qS]; rw [toEuclideanLin_mul_apply_aux,
          Matrix.mul_nonsing_inv AS (isUnit_iff_ne_zero.mpr hAS_pd_S.det_pos.ne'),
          Matrix.toLpLin_one, LinearMap.id_apply]
      rw [hwS_eq, ← show ⟪qS, AS.toEuclideanLin qS⟫_ℝ = ⟪yS, AS⁻¹.toEuclideanLin yS⟫_ℝ by
        rw [hAS_qS, real_inner_comm], inner_mul_transpose_add_smul_aux]
      linarith [mul_nonneg hlam.le (sq_nonneg ‖qS‖)]
    calc (μ S).toReal * matSeminormSq (sngPrecond μ J lam).pinv wS
        ≤ (μ S).toReal * (c_low⁻¹ * ⟪yS, AS⁻¹.toEuclideanLin yS⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans (hWpinv_le wS)
            (mul_le_mul_of_nonneg_left hwS_sq (inv_nonneg.mpr hc_low_pos.le)))
            ENNReal.toReal_nonneg
      _ = c_low⁻¹ * ((μ S).toReal * ⟪yS, AS⁻¹.toEuclideanLin yS⟫_ℝ) := by ring
  calc ∑ S : RowBatch m k, (μ S).toReal * matSeminormSq (sngPrecond μ J lam).pinv
          ((regPinv (subMat S J) lam * batchSelect S).toEuclideanLin x)
      ≤ ∑ S : RowBatch m k, c_low⁻¹ * ((μ S).toReal *
          ⟪(batchSelect S).toEuclideanLin x,
            (subMat S J * (subMat S J)ᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin
              ((batchSelect S).toEuclideanLin x)⟫_ℝ) := Finset.sum_le_sum fun S _ ↦ hterm_le S
    _ = c_low⁻¹ * ⟪x, Wbar.toEuclideanLin x⟫_ℝ := by rw [← Finset.mul_sum, hWbar_sum x]
    _ ≤ c_low⁻¹ * (c_high * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hWbar_bounds x).2 (inv_nonneg.mpr hc_low_pos.le)
    _ = (1 + (k : ℝ) / lam * M_row) * ‖x‖ ^ 2 := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm1)
        dsimp only [c_low, c_high, C]; field_simp [hlam.ne', hC_pos.ne', hk_ne, hm_ne]

/-! ### 5. Concrete Non-Scalar `Fin 2` Non-Vacuity Witness -/

/-- Concrete two-dimensional non-scalar (`H = diagonal ![1, 2]`, `J = 1`, `k = 1`, `λ = 1`,
`η = 1 / 2`) non-vacuity witness simultaneously instantiating Theorem 5.1, Corollary 5.2, and all
four parts of Proposition 5.3. -/
theorem llq_convergence_fin_two_witness (b θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hpart : 0 < svsPartition J 1 1 :=
      svsPartition_pos_of_lam_pos J (by decide : 1 ≤ 2) zero_lt_one
    let ν := svsPMF J 1 1 zero_le_one hpart
    ν = unifBatchPMF 2 1 (by decide) ∧
      secondMomentGamma ν J 1 = 1 / 2 ∧
      secondMomentGamma ν J 1 ≤ 1 ∧
      secondMomentGamma (PMF.pure (fullRowBatch 2)) J 1 ≤ 1 ∧
      secondMomentGamma (unifBatchPMF 2 1 (by decide)) J 1 ≤
        1 + (1 : ℝ) / 1 * (⨆ i : Fin 2, ∑ j : Fin 2, J i j ^ 2) ∧
      (∫ θ, matSeminormSq (sngPrecond ν J 1).pinv (θ - llqOptParam H J b)
          ∂(sngLinearIterPMF (llqLoss H b) J 1 (1 / 2) ν θ₀ t).toMeasure ≤
        (1 - (1 / 2 : ℝ) * 1 * sketchRate ν J 1) ^ t *
          matSeminormSq (sngPrecond ν J 1).pinv (θ₀ - llqOptParam H J b)) ∧
      (matSeminormSq (Jᵀ * J) (ngdLinearIter (llqLoss H b) J 0 (1 / 2) θ₀ t - llqOptParam H J b) ≤
        (1 / 2 : ℝ) ^ t * matSeminormSq (Jᵀ * J) (θ₀ - llqOptParam H J b)) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hpart : 0 < svsPartition J 1 1 :=
    svsPartition_pos_of_lam_pos J (by decide : 1 ≤ 2) zero_lt_one
  let ν := svsPMF J 1 1 zero_le_one hpart
  have hH_pd : H.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hH_min : hH_pd.isHermitian.minEigenvalue = 1 := by
    refine le_antisymm ?_ (minEigenvalue_ge_of_inner_ge hH_pd.isHermitian fun x ↦ by
      rw [inner_diagonal_self_aux, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 1)])
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have h0 := hH_pd.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner e0
    simp only [RCLike.re_to_real] at h0
    rw [inner_diagonal_self_aux, Fin.sum_univ_two, show ‖e0‖ = 1 by simp [e0], one_pow,
      mul_one] at h0
    simpa [e0] using h0
  have hH_norm : ‖H‖ = 2 := by
    refine le_antisymm (l2_opNorm_le_of_inner_le hH_pd.posSemidef (by norm_num) fun x ↦ by
      rw [inner_diagonal_self_aux, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0)]) ?_
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have h1 := inner_le_l2_opNorm_mul_norm_sq H e1
    rw [inner_diagonal_self_aux, Fin.sum_univ_two, show ‖e1‖ = 1 by simp [e1], one_pow,
      mul_one] at h1
    simpa [e1] using h1
  have hcons : IsConsistentLLQ H J b := by
    rw [isConsistentLLQ_iff]; refine ⟨H⁻¹.toEuclideanLin b, ?_⟩
    rw [Matrix.toLpLin_one, LinearMap.id_apply, toEuclideanLin_mul_apply_aux,
      Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'),
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hθ₀_mem : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin := ⟨θ₀, by simp [J]⟩
  have hJ_ne : J ≠ 0 := fun h0 ↦ by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h0; norm_num [J] at this
  obtain ⟨_, hpmf', hgamma'⟩ :=
    svsPMF_eq_unifBatchPMF_and_secondMomentGamma_of_mul_transpose_eq_one
      (m := 2) (n := 2) (k := 1) (J := J) le_rfl (by decide) zero_le_one (by simp [J])
  have hgamma : secondMomentGamma ν J 1 = 1 / 2 := by
    simpa [ν] using (by norm_num at hgamma'; exact hgamma' : secondMomentGamma _ J 1 = 1 / 2)
  have hthm := svs_sng_llq_convergence_of_le_div hH_pd hJ_ne hcons le_rfl zero_le_one hpart
    (η := 1 / 2) (by norm_num) (by rw [hgamma, hH_norm]; norm_num) hθ₀_mem t
  dsimp only at hthm; rw [hH_min] at hthm
  have hcor := ngd_llq_convergence hH_pd hcons (η := 1 / 2) (by norm_num)
    (by rw [hH_norm] : (1 / 2 : ℝ) ≤ 1 / ‖H‖) hθ₀_mem t
  rw [hH_min, show (1 - (1 / 2 : ℝ) * 1) = 1 / 2 by norm_num] at hcor
  exact ⟨hpmf', hgamma, secondMomentGamma_svsPMF_one_le_one zero_le_one hpart,
    secondMomentGamma_fullBatch_le_one _ J zero_le_one,
    (by simpa only [Nat.cast_one] using
      secondMomentGamma_unifBatchPMF_le (k := 1) (by decide : 1 ≤ 2) J zero_lt_one), hthm, hcor⟩

end Papers.arxiv_2508_21022
end
