module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Geometric Data
   Valuation via Leverage Scores", arXiv:2511.02100 (v1), https://arxiv.org/abs/2511.02100.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02100.MatrixConcentration

/-!
# Sketched Ridge Regression Definitions and Deterministic Perturbation Bounds

This module formalizes the sketched ridge regression definitions and deterministic perturbation
bounds (`(A)` and `(Q)`) from Section 1 and Appendix B of Rodrigo Mendoza-Smith,
*Geometric Data Valuation via Leverage Scores* (`arXiv:2511.02100v1`):

- **Sketched ridge regression objects**: for `X : Matrix n d ℝ`, `y : n → ℝ`, `lam > 0`, `X ≠ 0`,
  and sampled row indices `idx : Fin m → n`, defines the rescaled sketch `W * S`, sketched design
  `sketchedDesignMatrix = (W * S) * X`, sketched target `sketchedTargetVector = (W * S) *ᵥ y`,
  sketched ridge Gram matrix `sketchedRidgeGram = X_tildeᵀ X_tilde + lam • I_d`, sketched
  right-hand side `sketchedRidgeRhs = X_tildeᵀ y_tilde`, sketched estimator
  `sketchedRidgeEstimator = A_S⁻¹ b_S`, and dual ellipsoid seminorm `dualEllipsoidNorm A v =
  ellipsoidNorm A⁻¹ v`.
- **Deterministic perturbation bounds (`(A)` and `(Q)`)**: whenever `(1 - eps) • A ≤ A_S ≤
  (1 + eps) • A` with `eps ∈ (0, 1 / 2)` and `y = X *ᵥ thetaLin`, proves:
  1. `‖b_S - b‖_{A⁻¹} ≤ eps * ‖thetaLin‖_A`
     (`dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner`),
  2. `‖thetaHat - thetaStar‖_A ≤ 4 * eps * ‖thetaLin‖_A`
     (`ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner`), and
  3. `R(thetaHat) - R(thetaStar) ≤ 8 * eps^2 * ‖thetaLin‖_A^2`
     (`ridgeObj_sketchedRidgeEstimator_sub_le_of_loewner`).

## Main declarations
- `Papers.arxiv_2511_02100.sketchedDesignMatrix`, `sketchedDesignMatrix_def`,
  `sketchedDesignMatrix_eq_rowSubsampleSketch`
- `Papers.arxiv_2511_02100.sketchedTargetVector`, `sketchedTargetVector_def`
- `Papers.arxiv_2511_02100.sketchedRidgeGram`, `sketchedRidgeGram_def`
- `Papers.arxiv_2511_02100.sketchedRidgeRhs`, `sketchedRidgeRhs_def`
- `Papers.arxiv_2511_02100.sketchedRidgeEstimator`, `sketchedRidgeEstimator_def`
- `Papers.arxiv_2511_02100.dualEllipsoidNorm`, `dualEllipsoidNorm_def`
- `Papers.arxiv_2511_02100.sketchedRidgeRhs_sub_eq_of_realizable`,
  `dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner`,
  `ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner`,
  `ridgeObj_sketchedRidgeEstimator_sub_le_of_loewner`

## Source correspondence
`main.tex` (`arXiv:2511.02100v1`):
- Section 1 (Theorem 3, `main.tex:315-342`) and Appendix B proof
  (lines 685–775): `sketchedDesignMatrix`, `sketchedTargetVector`, `sketchedRidgeGram`,
  `sketchedRidgeRhs`, `sketchedRidgeEstimator`, `dualEllipsoidNorm`,
  `sketchedRidgeRhs_sub_eq_of_realizable`,
  `dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner`,
  `ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner`,
  `ridgeObj_sketchedRidgeEstimator_sub_le_of_loewner`

## Formalization notes
None in this module; see `Papers/arxiv_2511_02100/README.md` (`## Formalization Notes`) for global
source notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02100

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Sketched Ridge Regression Definitions -/

section SketchDefinitions

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-- The rescaled subsampled design matrix `X_tilde = W * S * X : Matrix (Fin m) d ℝ` using
ridge leverage sampling probabilities `p_i = (ridgeLeveragePMF X lam hX hlam i).toReal`. -/
def sketchedDesignMatrix (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) : Matrix (Fin m) d ℝ :=
  let p : n → ℝ := fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal
  Matrix.sketchWeightMatrix p idx * Matrix.samplingMatrix idx * X

/-- Definitional unfolding of `sketchedDesignMatrix`. -/
lemma sketchedDesignMatrix_def (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) :
    sketchedDesignMatrix X lam hX hlam idx =
      Matrix.sketchWeightMatrix (fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal) idx *
        Matrix.samplingMatrix idx * X := by
  rfl

/-- `sketchedDesignMatrix` agrees with `rowSubsampleSketch p idx * X`. -/
theorem sketchedDesignMatrix_eq_rowSubsampleSketch (X : Matrix n d ℝ) (lam : ℝ)
    (hX : X ≠ 0) (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) :
    sketchedDesignMatrix X lam hX hlam idx =
      Matrix.rowSubsampleSketch (𝕜 := ℝ)
        (fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal) idx * X := by
  rw [sketchedDesignMatrix_def, Matrix.sketchWeightMatrix_mul_samplingMatrix]

/-- The rescaled subsampled response vector `y_tilde = (W * S) *ᵥ y : Fin m → ℝ`. -/
def sketchedTargetVector (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) : Fin m → ℝ :=
  let p : n → ℝ := fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal
  (Matrix.sketchWeightMatrix p idx * Matrix.samplingMatrix idx) *ᵥ y

/-- Definitional unfolding of `sketchedTargetVector`. -/
lemma sketchedTargetVector_def (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ)
    (hX : X ≠ 0) (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) :
    sketchedTargetVector X y lam hX hlam idx =
      (Matrix.sketchWeightMatrix (fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal) idx *
        Matrix.samplingMatrix idx) *ᵥ y := by
  rfl

/-- The sketched ridge-regularized Gram matrix `A_S = X_tildeᵀ X_tilde + lam • I_d`. -/
def sketchedRidgeGram (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) : Matrix d d ℝ :=
  Matrix.ridgeGram (sketchedDesignMatrix X lam hX hlam idx) lam

/-- Definitional unfolding of `sketchedRidgeGram`. -/
lemma sketchedRidgeGram_def (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) :
    sketchedRidgeGram X lam hX hlam idx =
      Matrix.ridgeGram (sketchedDesignMatrix X lam hX hlam idx) lam := by
  rfl

/-- The sketched ridge normal-equations right-hand side `b_S = X_tildeᵀ y_tilde`. -/
def sketchedRidgeRhs (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) : d → ℝ :=
  (sketchedDesignMatrix X lam hX hlam idx)ᵀ *ᵥ (sketchedTargetVector X y lam hX hlam idx)

/-- Definitional unfolding of `sketchedRidgeRhs`. -/
lemma sketchedRidgeRhs_def (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) :
    sketchedRidgeRhs X y lam hX hlam idx =
      (sketchedDesignMatrix X lam hX hlam idx)ᵀ *ᵥ (sketchedTargetVector X y lam hX hlam idx) := by
  rfl

/-- The sketched ridge regression solution `thetaHat = A_S⁻¹ b_S`. -/
def sketchedRidgeEstimator (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ) (hX : X ≠ 0) (hlam : 0 < lam)
    {m : ℕ} (idx : Fin m → n) : d → ℝ :=
  (sketchedRidgeGram X lam hX hlam idx)⁻¹ *ᵥ (sketchedRidgeRhs X y lam hX hlam idx)

/-- Definitional unfolding of `sketchedRidgeEstimator`. -/
lemma sketchedRidgeEstimator_def (X : Matrix n d ℝ) (y : n → ℝ) (lam : ℝ)
    (hX : X ≠ 0) (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) :
    sketchedRidgeEstimator X y lam hX hlam idx =
      (sketchedRidgeGram X lam hX hlam idx)⁻¹ *ᵥ (sketchedRidgeRhs X y lam hX hlam idx) := by
  rfl

/-- The dual matrix ellipsoid seminorm `‖v‖_{A⁻¹} = ellipsoidNorm A⁻¹ v = √(v ⬝ᵥ (A⁻¹ *ᵥ v))`. -/
def dualEllipsoidNorm (A : Matrix d d ℝ) (v : d → ℝ) : ℝ :=
  Matrix.ellipsoidNorm A⁻¹ v

/-- Definitional unfolding of `dualEllipsoidNorm`. -/
lemma dualEllipsoidNorm_def (A : Matrix d d ℝ) (v : d → ℝ) :
    dualEllipsoidNorm A v = Matrix.ellipsoidNorm A⁻¹ v := by
  rfl

end SketchDefinitions

/-! ### 2. Deterministic Perturbation Bounds for Ridge Sketching -/

section PerturbationBounds

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) (w : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm]

private lemma cfc_sqrt_inv_facts {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosDef) :
    let H := CFC.sqrt A⁻¹
    Hᵀ = H ∧ H * H = A⁻¹ ∧ H * H⁻¹ = 1 ∧ H⁻¹ * H = 1 ∧
      (H⁻¹)ᵀ = H⁻¹ ∧ H⁻¹ * H⁻¹ = A ∧ H * A * H = 1 := by
  intro H
  have hHpsd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have hHsymm : Hᵀ = H := isHermitian_iff_isSymm.mp hHpsd.isHermitian
  have hHH : H * H = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hHdet : H.det ≠ 0 := fun h0 ↦ by
    have hpos := hA.inv.det_pos
    rw [← hHH, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hH_inv : H * H⁻¹ = 1 := mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHdet)
  have hinv_H : H⁻¹ * H = 1 := nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hHdet)
  have hinv_symm : (H⁻¹)ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, hHsymm]
  have hinv_sq : H⁻¹ * H⁻¹ = A := calc
    H⁻¹ * H⁻¹ = (H⁻¹ * H⁻¹) * (A⁻¹ * A) := by
          rw [nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.mul_one]
      _ = (H⁻¹ * (H⁻¹ * H)) * H * A := by rw [← hHH]; simp only [Matrix.mul_assoc]
      _ = 1 * A := by rw [hinv_H, Matrix.mul_one, hinv_H]
      _ = A := Matrix.one_mul A
  have hHAH : H * A * H = 1 := calc
    H * A * H = H * (H⁻¹ * H⁻¹) * H := by rw [hinv_sq]
      _ = (H * H⁻¹) * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hH_inv, hinv_H, Matrix.mul_one]
  exact ⟨hHsymm, hHH, hH_inv, hinv_H, hinv_symm, hinv_sq, hHAH⟩

private lemma dotProduct_self_sqrt_eq_ellipsoidNorm {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosDef) (v : d → ℝ) :
    let H := CFC.sqrt A⁻¹
    Real.sqrt ((H⁻¹ *ᵥ v) ⬝ᵥ (H⁻¹ *ᵥ v)) = Matrix.ellipsoidNorm A v := by
  intro H
  obtain ⟨_, _, _, _, hinv_symm, hinv_sq, _⟩ := cfc_sqrt_inv_facts hA
  rw [Matrix.ellipsoidNorm_def]
  congr 1
  rw [dotProduct_mulVec_left, hinv_symm, mulVec_mulVec, hinv_sq]

private lemma dotProduct_self_sqrt_eq_dualEllipsoidNorm {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosDef) (v : d → ℝ) :
    let H := CFC.sqrt A⁻¹
    Real.sqrt ((H *ᵥ v) ⬝ᵥ (H *ᵥ v)) = dualEllipsoidNorm A v := by
  intro H
  obtain ⟨hHsymm, hHH, _, _, _, _, _⟩ := cfc_sqrt_inv_facts hA
  rw [dualEllipsoidNorm_def, Matrix.ellipsoidNorm_def]
  congr 1
  rw [dotProduct_mulVec_left, hHsymm, mulVec_mulVec, hHH]

private lemma conjugate_loewner_sandwich {d : Type*} [Fintype d] [DecidableEq d]
    {A A_S H : Matrix d d ℝ} (hAsymm : A.IsSymm) (hASsymm : A_S.IsSymm)
    (hHsymm : Hᵀ = H) (hHAH : H * A * H = 1) {eps : ℝ}
    (hlo : (1 - eps) • A ≤ A_S) (hhi : A_S ≤ (1 + eps) • A) :
    -(eps • (1 : Matrix d d ℝ)) ≤ H * (A_S - A) * H ∧
      H * (A_S - A) * H ≤ eps • (1 : Matrix d d ℝ) := by
  set Delta := A_S - A
  set M := H * Delta * H
  have hDsymm : Delta.IsSymm := IsSymm.sub hASsymm hAsymm
  have hMsymm : M.IsSymm := by
    change (H * Delta * H)ᵀ = H * Delta * H
    rw [transpose_mul, transpose_mul, hHsymm, hDsymm.eq, Matrix.mul_assoc]
  have hDelta_lo : (Delta - -(eps • A)).PosSemidef := by
    have heq : Delta - -(eps • A) = A_S - (1 - eps) • A := by
      dsimp only [Delta]; rw [sub_smul, one_smul]; abel
    rw [heq]; exact Matrix.le_iff.mp hlo
  have hDelta_hi : (eps • A - Delta).PosSemidef := by
    have heq : eps • A - Delta = (1 + eps) • A - A_S := by
      dsimp only [Delta]; rw [add_smul, one_smul]; abel
    rw [heq]; exact Matrix.le_iff.mp hhi
  have hHAHv (v : d → ℝ) : H *ᵥ (A *ᵥ (H *ᵥ v)) = v := by
    rw [mulVec_mulVec, mulVec_mulVec, hHAH, one_mulVec]
  have hquad (v : d → ℝ) : (H *ᵥ v) ⬝ᵥ (Delta *ᵥ (H *ᵥ v)) = v ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec_left, hHsymm, mulVec_mulVec, mulVec_mulVec]
  have hquadA (v : d → ℝ) : (H *ᵥ v) ⬝ᵥ (A *ᵥ (H *ᵥ v)) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec_left, hHsymm, hHAHv]
  refine ⟨Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (IsSymm.sub hMsymm (IsSymm.neg (isSymm_one.smul eps))))
    fun v ↦ ?_),
    Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (IsSymm.sub (isSymm_one.smul eps) hMsymm)) fun v ↦ ?_)⟩
  · have hq := hDelta_lo.re_dotProduct_nonneg (H *ᵥ v)
    simp only [sub_neg_eq_add, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, star_trivial, RCLike.re_to_real, hquad, hquadA] at hq ⊢
    exact hq
  · have hq := hDelta_hi.re_dotProduct_nonneg (H *ᵥ v)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, RCLike.re_to_real, hquad, hquadA] at hq ⊢
    exact hq

private lemma dotProduct_mulVec_sq_le_of_loewner_sandwich {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {eps : ℝ} (heps : 0 ≤ eps)
    (hlo : -(eps • (1 : Matrix d d ℝ)) ≤ M) (hhi : M ≤ eps • (1 : Matrix d d ℝ))
    (w : d → ℝ) :
    (M *ᵥ w) ⬝ᵥ (M *ᵥ w) ≤ eps ^ 2 * (w ⬝ᵥ w) := by
  have h1 : (eps • (1 : Matrix d d ℝ) - M).IsHermitian := (Matrix.le_iff.mp hhi).1
  have h2 : (eps • (1 : Matrix d d ℝ)).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_one.smul eps)
  have hM : M.IsHermitian := by simpa using h2.sub h1
  have heig_le (i : d) : |hM.eigenvalues i| ≤ eps := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hM.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, hM.eigenvectorBasis.norm_eq_one i,
      dotProduct_comm] at hi
    simp only [star_trivial, one_pow, RCLike.ofReal_one] at hi
    have h1v : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := hi
    have hupper : hM.eigenvalues i ≤ eps := by
      have hq := (Matrix.le_iff.mp hhi).re_dotProduct_nonneg (hM.eigenvectorBasis i).ofLp
      simp only [sub_mulVec, smul_mulVec, one_mulVec, hM.mulVec_eigenvectorBasis i,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, star_trivial, h1v, mul_one,
        RCLike.re_to_real, sub_nonneg] at hq
      exact hq
    have hlower : -eps ≤ hM.eigenvalues i := by
      have hq := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg (hM.eigenvectorBasis i).ofLp
      simp only [sub_neg_eq_add, add_mulVec, smul_mulVec, one_mulVec,
        hM.mulVec_eigenvectorBasis i, dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial,
        h1v, mul_one, RCLike.re_to_real] at hq
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hnormM : ‖M‖ ≤ eps := by
    rw [hM.l2_opNorm_eq_norm_eigenvalues]
    exact (pi_norm_le_iff_of_nonneg heps).mpr heig_le
  let v : EuclideanSpace ℝ d := WithLp.toLp 2 w
  have hv_norm : ‖v‖ ^ 2 = w ⬝ᵥ w := by
    have h1v := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1v
    simpa [v] using h1v.symm
  have hMv_norm : ‖M.toEuclideanLin v‖ ^ 2 = (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := by
    have h1v := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (M.toEuclideanLin v)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1v
    simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h1v.symm
  have hop : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [hMv_norm] at hsq
  calc (M *ᵥ w) ⬝ᵥ (M *ᵥ w) ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
        linarith [show (‖M‖ * ‖v‖) ^ 2 = ‖M‖ ^ 2 * ‖v‖ ^ 2 by ring]
    _ ≤ eps ^ 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnormM 2) (sq_nonneg _)
    _ = eps ^ 2 * (w ⬝ᵥ w) := by rw [hv_norm]

private lemma inv_sandwich_dotProduct_sq_le {d : Type*} [Fintype d] [DecidableEq d]
    {A A_S : Matrix d d ℝ} (hA : A.PosDef) (hASsymm : A_S.IsSymm)
    {eps : ℝ} (heps1 : eps < 1) (hlo : (1 - eps) • A ≤ A_S) (u : d → ℝ) :
    let H := CFC.sqrt A⁻¹
    ((H⁻¹ * A_S⁻¹ * H⁻¹) *ᵥ u) ⬝ᵥ ((H⁻¹ * A_S⁻¹ * H⁻¹) *ᵥ u) ≤
      (1 - eps)⁻¹ ^ 2 * (u ⬝ᵥ u) := by
  intro H
  obtain ⟨_, _, _, _, hinv_symm, hinv_sq, _⟩ := cfc_sqrt_inv_facts hA
  have h1e : 0 < 1 - eps := sub_pos.mpr heps1
  have hAS_pd : A_S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hASsymm) fun x hx ↦ ?_
    have hq := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg x
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, RCLike.re_to_real, sub_nonneg] at hq
    have hxA : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.re_dotProduct_pos hx
    have hpos : 0 < (1 - eps) * (x ⬝ᵥ (A *ᵥ x)) := mul_pos h1e hxA
    rw [RCLike.pos_iff]
    simp only [star_trivial, RCLike.re_to_real]
    exact ⟨by linarith, rfl⟩
  set w : d → ℝ := A_S⁻¹ *ᵥ (H⁻¹ *ᵥ u)
  set z : d → ℝ := (H⁻¹ * A_S⁻¹ * H⁻¹) *ᵥ u
  have hz_eq : z = H⁻¹ *ᵥ w := by
    simp only [z, w, mulVec_mulVec, Matrix.mul_assoc]
  have hw_eq : A_S *ᵥ w = H⁻¹ *ᵥ u := by
    dsimp only [w]
    rw [mulVec_mulVec, mul_nonsing_inv A_S ((Matrix.isUnit_iff_isUnit_det A_S).mp hAS_pd.isUnit),
      one_mulVec]
  have hzz : z ⬝ᵥ z = w ⬝ᵥ (A *ᵥ w) := by
    rw [hz_eq, dotProduct_mulVec_left, hinv_symm, mulVec_mulVec, hinv_sq]
  have hzu : z ⬝ᵥ u = w ⬝ᵥ (A_S *ᵥ w) := by
    rw [hz_eq, dotProduct_mulVec_left, hinv_symm, hw_eq]
  have hquad : (1 - eps) * (z ⬝ᵥ z) ≤ z ⬝ᵥ u := by
    rw [hzz, hzu]
    have hq := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg w
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, RCLike.re_to_real, sub_nonneg] at hq
    exact hq
  have hcs : (z ⬝ᵥ u) ^ 2 ≤ (z ⬝ᵥ z) * (u ⬝ᵥ u) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z u
  have hzz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (z j)
  by_cases hzz0 : z ⬝ᵥ z = 0
  · rw [hzz0]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u j))
  · have hzz_pos : 0 < z ⬝ᵥ z := lt_of_le_of_ne hzz_nn (Ne.symm hzz0)
    have hsq1 : ((1 - eps) * (z ⬝ᵥ z)) ^ 2 ≤ (z ⬝ᵥ u) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1e.le hzz_nn) hquad 2
    have hsq2 : (1 - eps) ^ 2 * (z ⬝ᵥ z) ≤ u ⬝ᵥ u := by
      have hmul : ((1 - eps) ^ 2 * (z ⬝ᵥ z)) * (z ⬝ᵥ z) ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
        linarith [show ((1 - eps) * (z ⬝ᵥ z)) ^ 2 =
          ((1 - eps) ^ 2 * (z ⬝ᵥ z)) * (z ⬝ᵥ z) by ring,
          show (z ⬝ᵥ z) * (u ⬝ᵥ u) = (u ⬝ᵥ u) * (z ⬝ᵥ z) by ring]
      exact le_of_mul_le_mul_right hmul hzz_pos
    calc z ⬝ᵥ z = (1 - eps)⁻¹ ^ 2 * ((1 - eps) ^ 2 * (z ⬝ᵥ z)) := by
          field_simp [h1e.ne']
      _ ≤ (1 - eps)⁻¹ ^ 2 * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-- **Algebraic right-hand side residual identity (`main.tex:693-695`)**: when `y = X *ᵥ thetaLin`,
`b_S - b = (A_S - A) *ᵥ thetaLin`. -/
theorem sketchedRidgeRhs_sub_eq_of_realizable (X : Matrix n d ℝ) (lam : ℝ) (hX : X ≠ 0)
    (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) (thetaLin : d → ℝ) :
    sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin) =
      (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ thetaLin := by
  set W_S :=
    Matrix.sketchWeightMatrix (fun i ↦ (Matrix.ridgeLeveragePMF X lam hX hlam i).toReal) idx *
      Matrix.samplingMatrix idx
  have hbS : sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx =
      ((W_S * X)ᵀ * (W_S * X)) *ᵥ thetaLin := by
    rw [sketchedRidgeRhs_def, sketchedDesignMatrix_def, sketchedTargetVector_def]
    change (W_S * X)ᵀ *ᵥ (W_S *ᵥ (X *ᵥ thetaLin)) = ((W_S * X)ᵀ * (W_S * X)) *ᵥ thetaLin
    rw [mulVec_mulVec thetaLin W_S X, mulVec_mulVec thetaLin (W_S * X)ᵀ (W_S * X)]
  have hb : Xᵀ *ᵥ (X *ᵥ thetaLin) = (Xᵀ * X) *ᵥ thetaLin := mulVec_mulVec thetaLin Xᵀ X
  have hA : sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam =
      (W_S * X)ᵀ * (W_S * X) - Xᵀ * X := by
    rw [sketchedRidgeGram_def, sketchedDesignMatrix_def, Matrix.ridgeGram_def,
      Matrix.ridgeGram_def]
    change (W_S * X)ᵀ * (W_S * X) + lam • (1 : Matrix d d ℝ) -
      (Xᵀ * X + lam • (1 : Matrix d d ℝ)) = (W_S * X)ᵀ * (W_S * X) - Xᵀ * X
    abel
  rw [hbS, hb, hA, sub_mulVec]

/-- **Deterministic dual-norm bound for `b_S - b` (`main.tex:700-720`)**: if
`(1 - eps) • A ≤ A_S ≤ (1 + eps) • A` with `0 < eps` and `y = X *ᵥ thetaLin`, then
`‖b_S - b‖_{A⁻¹} ≤ eps * ‖thetaLin‖_A`. -/
theorem dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner (X : Matrix n d ℝ) {lam : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) (thetaLin : d → ℝ)
    {eps : ℝ} (heps0 : 0 < eps)
    (hlo : (1 - eps) • Matrix.ridgeGram X lam ≤ sketchedRidgeGram X lam hX hlam idx)
    (hhi : sketchedRidgeGram X lam hX hlam idx ≤ (1 + eps) • Matrix.ridgeGram X lam) :
    dualEllipsoidNorm (Matrix.ridgeGram X lam)
        (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)) ≤
      eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin := by
  have hA : (Matrix.ridgeGram X lam).PosDef := Matrix.posDef_ridgeGram X hlam
  obtain ⟨hHsymm, _, hH_inv, _, _, _, hHAH⟩ := cfc_sqrt_inv_facts hA
  obtain ⟨hM_lo, hM_hi⟩ := conjugate_loewner_sandwich (Matrix.isSymm_ridgeGram X lam)
    (Matrix.isSymm_ridgeGram _ lam) hHsymm hHAH hlo hhi
  rw [sketchedRidgeRhs_sub_eq_of_realizable, ← dotProduct_self_sqrt_eq_dualEllipsoidNorm hA,
    ← dotProduct_self_sqrt_eq_ellipsoidNorm hA]
  set H := CFC.sqrt (Matrix.ridgeGram X lam)⁻¹
  set M := H * (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) * H
  have hvec : H *ᵥ ((sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ thetaLin) =
      M *ᵥ (H⁻¹ *ᵥ thetaLin) := by
    calc H *ᵥ ((sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ thetaLin)
        = (H * (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam)) *ᵥ
            ((H * H⁻¹) *ᵥ thetaLin) := by rw [hH_inv, one_mulVec, mulVec_mulVec]
      _ = M *ᵥ (H⁻¹ *ᵥ thetaLin) := by simp only [M, mulVec_mulVec, Matrix.mul_assoc]
  rw [hvec]
  have hbound := dotProduct_mulVec_sq_le_of_loewner_sandwich heps0.le hM_lo hM_hi (H⁻¹ *ᵥ thetaLin)
  calc Real.sqrt ((M *ᵥ (H⁻¹ *ᵥ thetaLin)) ⬝ᵥ (M *ᵥ (H⁻¹ *ᵥ thetaLin)))
      ≤ Real.sqrt (eps ^ 2 * ((H⁻¹ *ᵥ thetaLin) ⬝ᵥ (H⁻¹ *ᵥ thetaLin))) :=
          Real.sqrt_le_sqrt hbound
    _ = eps * Real.sqrt ((H⁻¹ *ᵥ thetaLin) ⬝ᵥ (H⁻¹ *ᵥ thetaLin)) := by
          rw [Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps0.le]

/-- **Deterministic parameter-error bound (`(Q)` first inequality, `main.tex:725-756`)**: if
`(1 - eps) • A ≤ A_S ≤ (1 + eps) • A` with `eps ∈ (0, 1 / 2)` and `y = X *ᵥ thetaLin`, then
`‖thetaHat - thetaStar‖_A ≤ 4 * eps * ‖thetaLin‖_A`. -/
theorem ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner (X : Matrix n d ℝ) {lam : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) (thetaLin : d → ℝ)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (hlo : (1 - eps) • Matrix.ridgeGram X lam ≤ sketchedRidgeGram X lam hX hlam idx)
    (hhi : sketchedRidgeGram X lam hX hlam idx ≤ (1 + eps) • Matrix.ridgeGram X lam) :
    Matrix.ellipsoidNorm (Matrix.ridgeGram X lam)
        (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
          ridgeSolution X (X *ᵥ thetaLin) lam) ≤
      4 * eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin := by
  have hA : (Matrix.ridgeGram X lam).PosDef := Matrix.posDef_ridgeGram X hlam
  have h1e : 0 < 1 - eps := by linarith
  have hAS_pd : (sketchedRidgeGram X lam hX hlam idx).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (Matrix.isSymm_ridgeGram _ lam)) fun x hx ↦ ?_
    have hq := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg x
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, RCLike.re_to_real, sub_nonneg] at hq
    have hxA : 0 < x ⬝ᵥ (Matrix.ridgeGram X lam *ᵥ x) := by simpa using hA.re_dotProduct_pos hx
    have hpos : 0 < (1 - eps) * (x ⬝ᵥ (Matrix.ridgeGram X lam *ᵥ x)) := mul_pos h1e hxA
    rw [RCLike.pos_iff]
    simp only [star_trivial, RCLike.re_to_real]
    exact ⟨by linarith, rfl⟩
  have hAstr : Matrix.ridgeGram X lam *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam =
      Xᵀ *ᵥ (X *ᵥ thetaLin) := by
    rw [ridgeSolution_def, mulVec_mulVec,
      mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hAShat : sketchedRidgeGram X lam hX hlam idx *ᵥ
      sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx =
      sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx := by
    rw [sketchedRidgeEstimator_def, mulVec_mulVec,
      mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAS_pd.isUnit), one_mulVec]
  have hdiff : sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
      ridgeSolution X (X *ᵥ thetaLin) lam =
      (sketchedRidgeGram X lam hX hlam idx)⁻¹ *ᵥ
        ((sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)) -
          (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ
            ridgeSolution X (X *ᵥ thetaLin) lam) := by
    have hinner : sketchedRidgeGram X lam hX hlam idx *ᵥ
        (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
          ridgeSolution X (X *ᵥ thetaLin) lam) =
        (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)) -
          (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ
            ridgeSolution X (X *ᵥ thetaLin) lam := by
      rw [mulVec_sub, hAShat, sub_mulVec, hAstr]
      abel
    calc sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
          ridgeSolution X (X *ᵥ thetaLin) lam
        = ((sketchedRidgeGram X lam hX hlam idx)⁻¹ * sketchedRidgeGram X lam hX hlam idx) *ᵥ
            (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
              ridgeSolution X (X *ᵥ thetaLin) lam) := by
            rw [nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAS_pd.isUnit), one_mulVec]
      _ = (sketchedRidgeGram X lam hX hlam idx)⁻¹ *ᵥ
            (sketchedRidgeGram X lam hX hlam idx *ᵥ
              (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
                ridgeSolution X (X *ᵥ thetaLin) lam)) := (mulVec_mulVec _ _ _).symm
      _ = _ := by rw [hinner]
  obtain ⟨hHsymm, _, hH_inv, hinv_H, _, _, hHAH⟩ := cfc_sqrt_inv_facts hA
  obtain ⟨hM_lo, hM_hi⟩ := conjugate_loewner_sandwich (Matrix.isSymm_ridgeGram X lam)
    (Matrix.isSymm_ridgeGram _ lam) hHsymm hHAH hlo hhi
  set H := CFC.sqrt (Matrix.ridgeGram X lam)⁻¹
  set M := H * (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) * H
  set u : d → ℝ :=
    H *ᵥ (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)) -
      M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)
  have hH_diff : H⁻¹ *ᵥ (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
      ridgeSolution X (X *ᵥ thetaLin) lam) =
      (H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u := by
    have hu_eq : H⁻¹ *ᵥ u =
        (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)) -
          (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ
            ridgeSolution X (X *ᵥ thetaLin) lam := by
      dsimp only [u]
      rw [mulVec_sub, mulVec_mulVec, hinv_H, one_mulVec]
      congr 1
      calc H⁻¹ *ᵥ (M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam))
          = ((H⁻¹ * H) * (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *
              (H * H⁻¹)) *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam := by
              simp only [M, mulVec_mulVec, Matrix.mul_assoc]
        _ = (sketchedRidgeGram X lam hX hlam idx - Matrix.ridgeGram X lam) *ᵥ
              ridgeSolution X (X *ᵥ thetaLin) lam := by
              rw [hinv_H, hH_inv, Matrix.one_mul, Matrix.mul_one]
    calc H⁻¹ *ᵥ (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
          ridgeSolution X (X *ᵥ thetaLin) lam)
        = H⁻¹ *ᵥ ((sketchedRidgeGram X lam hX hlam idx)⁻¹ *ᵥ (H⁻¹ *ᵥ u)) := by
            rw [hdiff, hu_eq]
      _ = (H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [← dotProduct_self_sqrt_eq_ellipsoidNorm hA, hH_diff]
  have hinv_b := inv_sandwich_dotProduct_sq_le hA (Matrix.isSymm_ridgeGram _ lam)
    (by linarith : eps < 1) hlo u
  have hstep1 :
      Real.sqrt (((H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u) ⬝ᵥ
        ((H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u)) ≤
      (1 - eps)⁻¹ * Real.sqrt (u ⬝ᵥ u) := by
    calc Real.sqrt (((H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u) ⬝ᵥ
          ((H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u))
        ≤ Real.sqrt ((1 - eps)⁻¹ ^ 2 * (u ⬝ᵥ u)) := Real.sqrt_le_sqrt hinv_b
      _ = (1 - eps)⁻¹ * Real.sqrt (u ⬝ᵥ u) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr h1e.le)]
  have htri : Real.sqrt (u ⬝ᵥ u) ≤
      Real.sqrt
        ((H *ᵥ (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin))) ⬝ᵥ
          (H *ᵥ (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)))) +
        Real.sqrt
          ((M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)) ⬝ᵥ
            (M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam))) := by
    let v1 : EuclideanSpace ℝ d := WithLp.toLp 2
      (H *ᵥ (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)))
    let v2 : EuclideanSpace ℝ d :=
      WithLp.toLp 2 (M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam))
    have hn (w : d → ℝ) : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ d)‖ = Real.sqrt (w ⬝ᵥ w) := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (WithLp.toLp 2 w : EuclideanSpace ℝ d)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      simp only [star_trivial] at h1
      have hsq_eq : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ d)‖ ^ 2 = w ⬝ᵥ w := h1.symm
      rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    have hsub_lp : (WithLp.toLp 2 u : EuclideanSpace ℝ d) = v1 - v2 := rfl
    rw [← hn u, ← hn _, ← hn _, hsub_lp]
    exact norm_sub_le v1 v2
  have hb_term :
      Real.sqrt
        ((H *ᵥ (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin))) ⬝ᵥ
          (H *ᵥ (sketchedRidgeRhs X (X *ᵥ thetaLin) lam hX hlam idx - Xᵀ *ᵥ (X *ᵥ thetaLin)))) ≤
      eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin := by
    rw [dotProduct_self_sqrt_eq_dualEllipsoidNorm hA]
    exact dualEllipsoidNorm_sketchedRidgeRhs_sub_le_of_loewner X hX hlam idx thetaLin heps0
      hlo hhi
  have hM_term :
      Real.sqrt
        ((M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)) ⬝ᵥ
          (M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam))) ≤
      eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin := by
    have hM_sq := dotProduct_mulVec_sq_le_of_loewner_sandwich heps0.le hM_lo hM_hi
      (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)
    have h1 :
        Real.sqrt
          ((M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)) ⬝ᵥ
            (M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam))) ≤
        eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam)
          (ridgeSolution X (X *ᵥ thetaLin) lam) := by
      rw [← dotProduct_self_sqrt_eq_ellipsoidNorm hA]
      calc Real.sqrt
            ((M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)) ⬝ᵥ
              (M *ᵥ (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)))
          ≤ Real.sqrt (eps ^ 2 *
              ((H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam) ⬝ᵥ
                (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam))) := Real.sqrt_le_sqrt hM_sq
        _ = eps * Real.sqrt
              ((H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam) ⬝ᵥ
                (H⁻¹ *ᵥ ridgeSolution X (X *ᵥ thetaLin) lam)) := by
              rw [Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps0.le]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (ellipsoidNorm_ridgeSolution_le X hlam thetaLin) heps0.le)
  have hinv_le_two : (1 - eps)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1e (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum_nn : 0 ≤ eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin :=
    mul_nonneg heps0.le (Real.sqrt_nonneg _)
  calc Real.sqrt (((H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u) ⬝ᵥ
        ((H⁻¹ * (sketchedRidgeGram X lam hX hlam idx)⁻¹ * H⁻¹) *ᵥ u))
      ≤ (1 - eps)⁻¹ * Real.sqrt (u ⬝ᵥ u) := hstep1
    _ ≤ (1 - eps)⁻¹ * (2 * (eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1e.le)
    _ ≤ 2 * (2 * (eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin)) :=
        mul_le_mul_of_nonneg_right hinv_le_two (by positivity)
    _ = 4 * eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin := by ring

/-- **Deterministic excess-risk bound (`(Q)` second inequality, `main.tex:761-775`)**: if
`(1 - eps) • A ≤ A_S ≤ (1 + eps) • A` with `eps ∈ (0, 1 / 2)` and `y = X *ᵥ thetaLin`, then
`R(thetaHat) - R(thetaStar) ≤ 8 * eps^2 * ‖thetaLin‖_A^2`. -/
theorem ridgeObj_sketchedRidgeEstimator_sub_le_of_loewner (X : Matrix n d ℝ) {lam : ℝ}
    (hX : X ≠ 0) (hlam : 0 < lam) {m : ℕ} (idx : Fin m → n) (thetaLin : d → ℝ)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (hlo : (1 - eps) • Matrix.ridgeGram X lam ≤ sketchedRidgeGram X lam hX hlam idx)
    (hhi : sketchedRidgeGram X lam hX hlam idx ≤ (1 + eps) • Matrix.ridgeGram X lam) :
    Matrix.ridgeObj X (X *ᵥ thetaLin) lam
        (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx) -
      Matrix.ridgeObj X (X *ᵥ thetaLin) lam (ridgeSolution X (X *ᵥ thetaLin) lam) ≤
      8 * eps ^ 2 * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin ^ 2 := by
  have hexcess := Matrix.ridgeObj_sub_eq_half_ellipsoidNorm_sq X (X *ᵥ thetaLin) hlam
    (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx)
  dsimp only at hexcess
  rw [← ridgeSolution_def] at hexcess
  have hparam := ellipsoidNorm_sketchedRidgeEstimator_sub_le_of_loewner X hX hlam idx thetaLin
    heps0 heps1 hlo hhi
  have hsq : Matrix.ellipsoidNorm (Matrix.ridgeGram X lam)
      (sketchedRidgeEstimator X (X *ᵥ thetaLin) lam hX hlam idx -
        ridgeSolution X (X *ᵥ thetaLin) lam) ^ 2 ≤
      (4 * eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hparam 2
  rw [hexcess]
  linarith [show (4 * eps * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin) ^ 2 =
    16 * eps ^ 2 * Matrix.ellipsoidNorm (Matrix.ridgeGram X lam) thetaLin ^ 2 by ring]

end PerturbationBounds

end Papers.arxiv_2511_02100
