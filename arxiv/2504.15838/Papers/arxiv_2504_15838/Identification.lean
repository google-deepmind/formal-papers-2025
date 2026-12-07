module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Ivan Markovsky, Alberto
   Padoan, Florian Dörfler, "Gaussian behaviors: representations and data-driven control",
   arXiv:2504.15838 (v2), https://arxiv.org/abs/2504.15838, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2504_15838.Defs
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Identification of Linear Gaussian Behaviors

This module formalizes Section III.C ("Identifying linear Gaussian behaviors") of András Sasfi,
Ivan Markovsky, Alberto Padoan, and Florian Dörfler, *"Gaussian behaviors: representations and
data-driven control"* (`arXiv:2504.15838v2`).

## Main declarations

- `Papers.arxiv_2504_15838.empCov`: Empirical sample covariance `Ŝ_w = (1 / D) W Wᵀ` of a
  data matrix `W : Matrix ι (Fin D) ℝ`, together with positive semidefiniteness
  (`empCov_posSemidef`) and positive definiteness under full row rank
  (`empCov_posDef_of_vecMul_injective`).
- `Papers.arxiv_2504_15838.gaussianLikelihood` and
  `Papers.arxiv_2504_15838.gaussianLikelihood_eq_of_posDef`: Joint Gaussian likelihood
  `∏_{k=1}^D p_w(w^k)` under `𝒩(0, S)` and its exact trace-determinant representation.
- `Papers.arxiv_2504_15838.log_det_le_trace_sub_card` and
  `Papers.arxiv_2504_15838.lemma_mle_gaussian_cov`: Maximum likelihood estimation of the
  covariance matrix, establishing that `Ŝ_w = (1 / D) W Wᵀ` uniquely
  maximizes the Gaussian likelihood over `𝕊_{> 0}` whenever `W` has full row rank and `0 < D`.
- `Papers.arxiv_2504_15838.mul_transpose_mul_pinv_self_mul_transpose`,
  `Papers.arxiv_2504_15838.subspacePredictor_eq`,
  `Papers.arxiv_2504_15838.lemma_pred_estim_mean`,
  `Papers.arxiv_2504_15838.lemma_pred_estim_cov`, and
  `Papers.arxiv_2504_15838.lemma_pred_estim`: Estimated predictive Gaussian distribution
  `𝒩(μ̂_pred, Σ̂_pred)` from partitioned data `W = [W_free; W_dep]`, together with positive
  semidefiniteness and positive definiteness of `Σ̂_pred` (`hatSigmaPred_posSemidef`,
  `hatSigmaPred_posDef_of_vecMul_injective`).

## Source correspondence

- Section III.C (`main.tex:363`): `empCov`, `empCov_eq`, `empCov_posSemidef`,
  `empCov_posDef_of_vecMul_injective`.
- Lemma 1 (`\label{lemma:MLE}`, `main.tex:369–379`): `gaussianLikelihood`,
  `gaussianLikelihood_eq_of_posDef`, `log_det_le_trace_sub_card`, `lemma_mle_gaussian_cov`.
- Subspace predictor identity (`main.tex:389`): `mul_transpose_mul_pinv_self_mul_transpose`,
  `transpose_mul_pinv_self_mul_transpose_mul`, `subspacePredictor_eq`.
- Lemma 2 (`\label{lemma:pred_estim}`,
  `main.tex:392–403`): `lemma_pred_estim_mean`, `lemma_pred_estim_cov`, `lemma_pred_estim`,
  `hatSigmaPred_posSemidef`, `hatSigmaPred_posDef_of_vecMul_injective`.

## Formalization Notes

- In `main.tex:397`, the orthogonal projector in the estimated predictive covariance is printed as
  `I - W^{free}(W^{free})^\dagger` (which has dimension `dim(w^{free}) × dim(w^{free})` rather
  than `D × D` and cannot multiply `W^{dep}` on the right); `lemma_pred_estim_cov` uses the
  dimensionally consistent sample-space orthogonal projector `1 - W_free.pinv * W_free`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder ENNReal

namespace Papers.arxiv_2504_15838

/-! ### Empirical Sample Covariance -/

section SampleCovariance

/-- Empirical sample covariance matrix `Ŝ_w = (1 / D) W Wᵀ` of a data matrix
`W : Matrix ι (Fin D) ℝ` whose `D` columns are trajectory realizations (`main.tex:363`). -/
@[expose] noncomputable def empCov {ι : Type*} {D : ℕ}
    (W : Matrix ι (Fin D) ℝ) : Matrix ι ι ℝ :=
  Matrix.sampleCovariance W

/-- Definitional unfolding of `empCov`. -/
theorem empCov_def {ι : Type*} {D : ℕ} (W : Matrix ι (Fin D) ℝ) :
    empCov W = Matrix.sampleCovariance W := rfl

/-- Closed-form matrix product expression `empCov W = ((1 : ℝ) / (D : ℝ)) • (W * Wᵀ)`. -/
@[simp]
theorem empCov_eq {ι : Type*} {D : ℕ} (W : Matrix ι (Fin D) ℝ) :
    empCov W = ((1 : ℝ) / (D : ℝ)) • (W * Wᵀ) := by
  simp [empCov_def, Matrix.sampleCovariance_def]

/-- The empirical sample covariance matrix `empCov W` is Hermitian (symmetric over `ℝ`). -/
theorem empCov_isHermitian {ι : Type*} {D : ℕ} (W : Matrix ι (Fin D) ℝ) :
    (empCov W).IsHermitian :=
  Matrix.isHermitian_sampleCovariance W

/-- The empirical sample covariance matrix `empCov W` is positive semidefinite. -/
theorem empCov_posSemidef {ι : Type*} [Finite ι] {D : ℕ} (W : Matrix ι (Fin D) ℝ) :
    (empCov W).PosSemidef :=
  Matrix.posSemidef_sampleCovariance W

/-- When the sample size `D` is positive and the data matrix `W` has full row rank
(`Function.Injective W.vecMul`), its empirical sample covariance `empCov W` is positive
definite. -/
theorem empCov_posDef_of_vecMul_injective {ι : Type*} [Fintype ι] {D : ℕ}
    (hD : 0 < D) {W : Matrix ι (Fin D) ℝ} (hW : Function.Injective W.vecMul) :
    (empCov W).PosDef := by
  classical
  refine (empCov_posSemidef W).posDef_iff_isUnit.mpr ?_
  rw [empCov_eq]
  have hu : IsUnit (W * Wᵀ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective W).mpr hW
  have hdet : IsUnit (((1 : ℝ) / (D : ℝ)) • (W * Wᵀ)).det := by
    rw [Matrix.det_smul]
    exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (by positivity)))
      ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet

end SampleCovariance

/-! ### Lemma 1: Maximum Likelihood Estimation of Gaussian Covariance -/

section MaximumLikelihood

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint Gaussian likelihood `∏_{k=1}^D p_w(w^k)` of `D` i.i.d. trajectory columns of
`W : Matrix ι (Fin D) ℝ` under `𝒩(0, S)`. -/
@[expose] noncomputable def gaussianLikelihood {D : ℕ}
    (W : Matrix ι (Fin D) ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  ∏ k : Fin D,
    TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 (fun i ↦ W i k))

/-- Definitional unfolding of `gaussianLikelihood`. -/
theorem gaussianLikelihood_def {D : ℕ} (W : Matrix ι (Fin D) ℝ) (S : Matrix ι ι ℝ) :
    gaussianLikelihood W S =
      ∏ k : Fin D,
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 (fun i ↦ W i k)) :=
  rfl

/-- The joint Gaussian likelihood is strictly positive whenever `0 < S.det` (in particular, for
every positive-definite covariance matrix `S`). -/
theorem gaussianLikelihood_pos {D : ℕ} (W : Matrix ι (Fin D) ℝ) {S : Matrix ι ι ℝ}
    (hdet : 0 < S.det) : 0 < gaussianLikelihood W S :=
  Finset.prod_pos fun _k _ ↦ multivariateGaussianPDFReal_pos hdet 0 _

private lemma sum_inner_inv_col_eq_trace_inv_mul_self_mul_transpose {D : ℕ}
    (W : Matrix ι (Fin D) ℝ) (S : Matrix ι ι ℝ) :
    (∑ k : Fin D,
      ⟪WithLp.toLp 2 (fun i ↦ W i k),
        S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i ↦ W i k))⟫) =
      (S⁻¹ * (W * Wᵀ)).trace := by
  have hcol : ∀ k : Fin D,
      ⟪WithLp.toLp 2 (fun i ↦ W i k),
        S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i ↦ W i k))⟫ =
      ∑ i : ι, ∑ j : ι, S⁻¹ i j * (W j k * W i k) := by
    intro k
    rw [← weightedNormSq_def, weightedNormSq_eq_dotProduct]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hcol]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- Exact trace-determinant closed form for the joint Gaussian likelihood at any
positive-definite covariance matrix `S`. -/
theorem gaussianLikelihood_eq_of_posDef {D : ℕ} (W : Matrix ι (Fin D) ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianLikelihood W S =
      (2 * Real.pi) ^ (-((Fintype.card ι * D : ℝ) / 2)) *
        S.det ^ (-((D : ℝ) / 2)) *
        Real.exp (-((D : ℝ) / 2) * (S⁻¹ * empCov W).trace) := by
  rw [gaussianLikelihood_def]
  simp_rw [multivariateGaussianPDFReal_def, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← Real.rpow_mul hS.det_pos.le, ← Real.exp_sum]
  have h1 : -(Fintype.card ι : ℝ) / 2 * (D : ℝ) = -((Fintype.card ι * D : ℝ) / 2) := by ring
  have h2 : -(1 : ℝ) / 2 * (D : ℝ) = -((D : ℝ) / 2) := by ring
  have hexp :
      (∑ k : Fin D,
        -⟪WithLp.toLp 2 (fun i ↦ W i k),
          S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i ↦ W i k))⟫ / 2) =
        -((D : ℝ) / 2) * (S⁻¹ * empCov W).trace := by
    have hsum :
        (∑ k : Fin D,
          -⟪WithLp.toLp 2 (fun i ↦ W i k),
            S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i ↦ W i k))⟫ / 2) =
          -(1 / 2 : ℝ) *
            ∑ k : Fin D,
              ⟪WithLp.toLp 2 (fun i ↦ W i k),
                S⁻¹.toEuclideanLin (WithLp.toLp 2 (fun i ↦ W i k))⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _k _ ↦ by ring
    rw [hsum, sum_inner_inv_col_eq_trace_inv_mul_self_mul_transpose, empCov_eq, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    by_cases hD0 : D = 0
    · subst hD0
      simp
    · have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
      field_simp [hDne]
  rw [h1, h2, hexp]

/-- Fundamental positive-definite log-determinant inequality: for every positive-definite real
matrix `A : Matrix ι ι ℝ`, `log det(A) ≤ tr(A) - |ι|`, with equality if and only if `A = 1`. -/
theorem log_det_le_trace_sub_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - (Fintype.card ι : ℝ) ∧
      (Real.log A.det = A.trace - (Fintype.card ι : ℝ) ↔ A = 1) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ ι) A
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  have hkl : (InformationTheory.klDiv P Q).toReal =
      2⁻¹ * (A.trace - (Fintype.card ι : ℝ) - Real.log A.det) := by
    rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_mean (0 : EuclideanSpace ℝ ι)
      hA Matrix.PosDef.one, Matrix.det_one, inv_one, Matrix.one_mul, one_div, Real.log_inv]
    ring
  have hnonneg : 0 ≤ A.trace - (Fintype.card ι : ℝ) - Real.log A.det := by
    have h0 : 0 ≤ (InformationTheory.klDiv P Q).toReal := ENNReal.toReal_nonneg
    rw [hkl] at h0
    linarith
  refine ⟨by linarith, ?_⟩
  have hne : InformationTheory.klDiv P Q ≠ ⊤ :=
    InformationTheory.klDiv_multivariateGaussian_ne_top hA Matrix.PosDef.one
  constructor
  · intro heq
    have htoReal : (InformationTheory.klDiv P Q).toReal = 0 := by
      rw [hkl, heq]
      ring
    have hkl0 : InformationTheory.klDiv P Q = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp htoReal with h | h
      · exact h
      · exact absurd h hne
    have hPQ : P = Q := InformationTheory.klDiv_eq_zero_iff.mp hkl0
    have hcov := congrArg TauCeti.covMatrix hPQ
    simpa only [P, Q, TauCeti.Probability.covMatrix_multivariateGaussian 0 hA.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef] using
      hcov
  · rintro rfl
    simp

/-- **Lemma 1**: Assume `0 < D` and `W : Matrix ι (Fin D) ℝ` has full row
rank (`Function.Injective W.vecMul`). Then `Ŝ_w = empCov W` is positive definite and uniquely
maximizes the i.i.d. zero-mean Gaussian likelihood `gaussianLikelihood W S` over all
positive-definite covariance matrices `S : Matrix ι ι ℝ`. -/
theorem lemma_mle_gaussian_cov {D : ℕ} (hD : 0 < D) {W : Matrix ι (Fin D) ℝ}
    (hW : Function.Injective W.vecMul) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianLikelihood W S ≤ gaussianLikelihood W (empCov W) ∧
      (gaussianLikelihood W S = gaussianLikelihood W (empCov W) ↔ S = empCov W) := by
  let S_hat := empCov W
  have hS_hat : S_hat.PosDef := empCov_posDef_of_vecMul_injective hD hW
  let C : Matrix ι ι ℝ := CFC.sqrt S_hat
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S_hat)).isHermitian
  have hC_symm : Cᵀ = C := Matrix.isHermitian_iff_isSymm.mp hC_herm
  have hCC : C * C = S_hat :=
    CFC.sqrt_mul_sqrt_self S_hat (Matrix.nonneg_iff_posSemidef.mpr hS_hat.posSemidef)
  have hC_unit : IsUnit C := by
    have hdet_mul : C.det * C.det = S_hat.det := by
      rw [← Matrix.det_mul, hCC]
    have hdet_ne : C.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdet_mul
      exact hS_hat.det_pos.ne' hdet_mul.symm
    exact (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  let A : Matrix ι ι ℝ := C * S⁻¹ * C
  have hA : A.PosDef := by
    have hA_eq : A = C * S⁻¹ * Cᴴ := by
      simp [A, hC_symm]
    rw [hA_eq]
    exact hS.inv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hC_unit)
  have hA_det : A.det = S_hat.det / S.det := by
    calc A.det = (C * S⁻¹ * C).det := rfl
      _ = C.det * S⁻¹.det * C.det := by simp [Matrix.det_mul]
      _ = (C * C).det * S⁻¹.det := by rw [Matrix.det_mul]; ring
      _ = S_hat.det * (S.det)⁻¹ := by rw [hCC, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      _ = S_hat.det / S.det := div_eq_mul_inv S_hat.det S.det
  have hA_trace : A.trace = (S⁻¹ * S_hat).trace :=
    hS_hat.posSemidef.trace_sqrt_mul_mul_sqrt S⁻¹
  have hL_S_pos : 0 < gaussianLikelihood W S := gaussianLikelihood_pos W hS.det_pos
  have hL_hat_pos : 0 < gaussianLikelihood W S_hat := gaussianLikelihood_pos W hS_hat.det_pos
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hlog_S :
      Real.log (gaussianLikelihood W S) =
        -((Fintype.card ι * D : ℝ) / 2) * Real.log (2 * Real.pi) -
          ((D : ℝ) / 2) * Real.log S.det -
          ((D : ℝ) / 2) * (S⁻¹ * S_hat).trace := by
    rw [gaussianLikelihood_eq_of_posDef W hS,
      Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi_pos _)
        (Real.rpow_pos_of_pos hS.det_pos _)).ne' (Real.exp_ne_zero _),
      Real.log_mul (Real.rpow_pos_of_pos h2pi_pos _).ne'
        (Real.rpow_pos_of_pos hS.det_pos _).ne',
      Real.log_rpow h2pi_pos, Real.log_rpow hS.det_pos, Real.log_exp]
    ring
  have hlog_hat :
      Real.log (gaussianLikelihood W S_hat) =
        -((Fintype.card ι * D : ℝ) / 2) * Real.log (2 * Real.pi) -
          ((D : ℝ) / 2) * Real.log S_hat.det -
          ((D : ℝ) / 2) * (Fintype.card ι : ℝ) := by
    have hinv_hat : S_hat⁻¹ * S_hat = 1 :=
      Matrix.nonsing_inv_mul S_hat (isUnit_iff_ne_zero.mpr hS_hat.det_pos.ne')
    rw [gaussianLikelihood_eq_of_posDef W hS_hat, hinv_hat, Matrix.trace_one,
      Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi_pos _)
        (Real.rpow_pos_of_pos hS_hat.det_pos _)).ne' (Real.exp_ne_zero _),
      Real.log_mul (Real.rpow_pos_of_pos h2pi_pos _).ne'
        (Real.rpow_pos_of_pos hS_hat.det_pos _).ne',
      Real.log_rpow h2pi_pos, Real.log_rpow hS_hat.det_pos, Real.log_exp]
    ring
  have hdiff :
      Real.log (gaussianLikelihood W S_hat) - Real.log (gaussianLikelihood W S) =
        ((D : ℝ) / 2) * (A.trace - (Fintype.card ι : ℝ) - Real.log A.det) := by
    rw [hlog_hat, hlog_S, hA_trace, hA_det,
      Real.log_div hS_hat.det_pos.ne' hS.det_pos.ne']
    ring
  obtain ⟨hineq, heq_iff⟩ := log_det_le_trace_sub_card hA
  have hD_half_pos : 0 < (D : ℝ) / 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff hL_S_pos hL_hat_pos]
    have hnonneg : 0 ≤ ((D : ℝ) / 2) * (A.trace - (Fintype.card ι : ℝ) - Real.log A.det) :=
      mul_nonneg hD_half_pos.le (by linarith)
    linarith
  · rw [← Real.log_injOn_pos.eq_iff hL_S_pos hL_hat_pos]
    constructor
    · intro hlog_eq
      have hzero : ((D : ℝ) / 2) * (A.trace - (Fintype.card ι : ℝ) - Real.log A.det) = 0 := by
        linarith
      have hfactor : A.trace - (Fintype.card ι : ℝ) - Real.log A.det = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hD_half_pos.ne'
      have hA1 : A = 1 := heq_iff.mp (by linarith)
      have hS_hat_conj : S_hat * S⁻¹ * S_hat = S_hat := by
        calc S_hat * S⁻¹ * S_hat
            = (C * C) * S⁻¹ * (C * C) := by rw [hCC]
          _ = C * (C * S⁻¹ * C) * C := by simp only [Matrix.mul_assoc]
          _ = C * A * C := rfl
          _ = C * 1 * C := by rw [hA1]
          _ = S_hat := by rw [Matrix.mul_one, hCC]
      have hS_hat_inv : S_hat⁻¹ * S_hat = 1 :=
        Matrix.nonsing_inv_mul S_hat (isUnit_iff_ne_zero.mpr hS_hat.det_pos.ne')
      have hS_inv_mul : S⁻¹ * S_hat = 1 := by
        calc S⁻¹ * S_hat
            = (S_hat⁻¹ * S_hat) * S⁻¹ * S_hat := by rw [hS_hat_inv, Matrix.one_mul]
          _ = S_hat⁻¹ * (S_hat * S⁻¹ * S_hat) := by simp only [Matrix.mul_assoc]
          _ = S_hat⁻¹ * S_hat := by rw [hS_hat_conj]
          _ = 1 := hS_hat_inv
      have hS_mul_inv : S * S⁻¹ = 1 :=
        Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
      calc S = S * 1 := (Matrix.mul_one S).symm
        _ = S * (S⁻¹ * S_hat) := by rw [hS_inv_mul]
        _ = (S * S⁻¹) * S_hat := by rw [Matrix.mul_assoc]
        _ = S_hat := by rw [hS_mul_inv, Matrix.one_mul]
    · intro hS_eq
      rw [hS_eq]

end MaximumLikelihood

/-! ### Lemma 2: Estimated Predictive Distribution -/

section PredictiveEstimation

private lemma mul_self_transpose_mul_pinv_mul_self
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ) * (A * Aᵀ).pinv * A = A := by
  classical
  let P : Matrix m m ℝ := A * Aᵀ
  let D : Matrix m n ℝ := (1 - P * P.pinv) * A
  have hP_proj : (1 - P * P.pinv) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self P, sub_self]
  have hP_symm : (1 - P * P.pinv)ᵀ = 1 - P * P.pinv := by
    have hH : (P * P.pinv).IsHermitian := Matrix.isHermitian_mul_pinv P
    have hS : (P * P.pinv)ᵀ = P * P.pinv := Matrix.isHermitian_iff_isSymm.mp hH
    rw [Matrix.transpose_sub, Matrix.transpose_one, hS]
  have hDDt : D * Dᵀ = 0 := by
    calc D * Dᵀ
        = ((1 - P * P.pinv) * A) * (Aᵀ * (1 - P * P.pinv)ᵀ) := by
            rw [Matrix.transpose_mul]
      _ = ((1 - P * P.pinv) * (A * Aᵀ)) * (1 - P * P.pinv)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 * (1 - P * P.pinv)ᵀ := by rw [hP_proj]
      _ = 0 := Matrix.zero_mul _
  have hDtD : Dᵀᴴ * Dᵀ = 0 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hDDt
  have hDt0 : Dᵀ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hDtD
  have hD0 : D = 0 := by
    simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hDt0
  have hsub : A - P * P.pinv * A = 0 := by
    simpa only [D, Matrix.sub_mul, Matrix.one_mul] using hD0
  exact (sub_eq_zero.mp hsub).symm

/-- Moore–Penrose normal identity `Aᵀ * (A * Aᵀ)† = A†` for any real matrix
`A : Matrix m n ℝ`. -/
theorem mul_transpose_mul_pinv_self_mul_transpose
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Aᵀ * (A * Aᵀ).pinv = A.pinv := by
  classical
  refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  let P : Matrix m m ℝ := A * Aᵀ
  have hP_pinv_symm : P.pinvᵀ = P.pinv := by
    have hP_H : P.IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self A
    have hpinv_H : P.pinv.IsHermitian := by
      have h1 : P.pinvᴴ = Pᴴ.pinv := (Matrix.pinv_conjTranspose P).symm
      rw [hP_H.eq] at h1
      exact h1
    exact Matrix.isHermitian_iff_isSymm.mp hpinv_H
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * (Aᵀ * P.pinv) * A
        = P * P.pinv * A := by simp only [P, Matrix.mul_assoc]
      _ = A := mul_self_transpose_mul_pinv_mul_self A
  · calc (Aᵀ * P.pinv) * A * (Aᵀ * P.pinv)
        = Aᵀ * (P.pinv * P * P.pinv) := by simp only [P, Matrix.mul_assoc]
      _ = Aᵀ * P.pinv := by rw [Matrix.pinv_mul_self_mul_pinv P]
  · have hAG : A * (Aᵀ * P.pinv) = P * P.pinv := by simp only [P, Matrix.mul_assoc]
    rw [hAG]
    exact Matrix.isHermitian_mul_pinv P
  · refine Matrix.isHermitian_iff_isSymm.mpr ?_
    calc (Aᵀ * P.pinv * A)ᵀ
        = Aᵀ * P.pinvᵀ * Aᵀᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * P.pinv * A := by rw [hP_pinv_symm, Matrix.transpose_transpose]

/-- Orthogonal row-space projector identity `Aᵀ * (A * Aᵀ)† * A = A† * A` for any real matrix
`A : Matrix m n ℝ`. -/
theorem transpose_mul_pinv_self_mul_transpose_mul
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Aᵀ * (A * Aᵀ).pinv * A = A.pinv * A := by
  rw [mul_transpose_mul_pinv_self_mul_transpose A]

private lemma smul_pinv_of_ne_zero
    {m n : Type*} [Fintype m] [Fintype n] {c : ℝ} (hc : c ≠ 0) (M : Matrix m n ℝ) :
    (c • M).pinv = c⁻¹ • M.pinv := by
  classical
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (c • M) * (c⁻¹ • M.pinv) * (c • M)
        = (c * c⁻¹ * c) • (M * M.pinv * M) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 1; ring
      _ = c • M := by rw [mul_inv_cancel₀ hc, one_mul, Matrix.mul_pinv_mul_self M]
  · calc (c⁻¹ • M.pinv) * (c • M) * (c⁻¹ • M.pinv)
        = (c⁻¹ * c * c⁻¹) • (M.pinv * M * M.pinv) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 1; ring
      _ = c⁻¹ • M.pinv := by rw [inv_mul_cancel₀ hc, one_mul, Matrix.pinv_mul_self_mul_pinv M]
  · calc ((c • M) * (c⁻¹ • M.pinv))ᴴ
        = ((c * c⁻¹) • (M * M.pinv))ᴴ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 2; ring
      _ = (M * M.pinv)ᴴ := by rw [mul_inv_cancel₀ hc, one_smul]
      _ = M * M.pinv := (Matrix.isHermitian_mul_pinv M).eq
      _ = (c * c⁻¹) • (M * M.pinv) := by rw [mul_inv_cancel₀ hc, one_smul]
      _ = (c • M) * (c⁻¹ • M.pinv) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 1; ring
  · calc ((c⁻¹ • M.pinv) * (c • M))ᴴ
        = ((c⁻¹ * c) • (M.pinv * M))ᴴ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 2; ring
      _ = (M.pinv * M)ᴴ := by rw [inv_mul_cancel₀ hc, one_smul]
      _ = M.pinv * M := (Matrix.isHermitian_pinv_mul M).eq
      _ = (c⁻¹ * c) • (M.pinv * M) := by rw [inv_mul_cancel₀ hc, one_smul]
      _ = (c⁻¹ • M.pinv) * (c • M) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 1; ring

/-- Block decomposition of the empirical sample covariance matrix of a row-partitioned data
matrix `W = [W_free; W_dep]`. -/
theorem empCov_fromRows_eq_fromBlocks
    {ι_free ι_dep : Type*} {D : ℕ}
    (W_free : Matrix ι_free (Fin D) ℝ) (W_dep : Matrix ι_dep (Fin D) ℝ) :
    empCov (Matrix.fromRows W_free W_dep) =
      Matrix.fromBlocks (empCov W_free) (((1 : ℝ) / (D : ℝ)) • (W_free * W_depᵀ))
        (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) (empCov W_dep) := by
  rw [empCov_eq, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [empCov_eq]

/-- Subspace predictor equivalence (`main.tex:389`): for `0 < D`,
`Ŝ_df (Ŝ_ff)† = W_dep (W_free)†`. -/
theorem subspacePredictor_eq
    {ι_free ι_dep : Type*} [Fintype ι_free] {D : ℕ} (hD : 0 < D)
    (W_free : Matrix ι_free (Fin D) ℝ) (W_dep : Matrix ι_dep (Fin D) ℝ) :
    (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) * (empCov W_free).pinv =
      W_dep * W_free.pinv := by
  have hc : (1 : ℝ) / (D : ℝ) ≠ 0 := by positivity
  rw [empCov_eq, smul_pinv_of_ne_zero hc (W_free * W_freeᵀ), Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_assoc,
    mul_transpose_mul_pinv_self_mul_transpose W_free]

/-- **Lemma 2 (Estimated predictive mean)**: for `0 < D` and empirical
covariance blocks `S_ff = empCov W_free`, `S_df = (1 / D) W_dep W_freeᵀ`, the zero-mean
conditional predictive mean at `w_free` equals `(W_dep (W_free)†) w_free`. -/
theorem lemma_pred_estim_mean
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free] {D : ℕ} (hD : 0 < D)
    (W_free : Matrix ι_free (Fin D) ℝ) (W_dep : Matrix ι_dep (Fin D) ℝ)
    (w_free : EuclideanSpace ℝ ι_free) :
    predictiveMean 0 0 (empCov W_free) (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) w_free =
      (W_dep * W_free.pinv).toEuclideanLin w_free := by
  rw [predictiveMean_def, sub_zero, zero_add, subspacePredictor_eq hD W_free W_dep]

/-- **Lemma 2 (Estimated predictive covariance)**: for `0 < D` and
empirical covariance blocks `S_ff = empCov W_free`, `S_df = (1 / D) W_dep W_freeᵀ`,
`S_dd = empCov W_dep`, the conditional predictive covariance equals
`(1 / D) W_dep (I_D - (W_free)† W_free) W_depᵀ`. -/
theorem lemma_pred_estim_cov
    {ι_free ι_dep : Type*} [Fintype ι_free] {D : ℕ} (hD : 0 < D)
    (W_free : Matrix ι_free (Fin D) ℝ) (W_dep : Matrix ι_dep (Fin D) ℝ) :
    predictiveCov (empCov W_free) (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) (empCov W_dep) =
      ((1 : ℝ) / (D : ℝ)) • (W_dep * (1 - W_free.pinv * W_free) * W_depᵀ) := by
  rw [predictiveCov_def, subspacePredictor_eq hD W_free W_dep, empCov_eq,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, ← smul_sub]
  congr 1
  calc W_dep * W_depᵀ - W_dep * W_free.pinv * (W_free * W_depᵀ)
      = W_dep * W_depᵀ - W_dep * (W_free.pinv * W_free) * W_depᵀ := by
          simp only [Matrix.mul_assoc]
    _ = W_dep * (1 - W_free.pinv * W_free) * W_depᵀ := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]

/-- **Lemma 2**:
joint characterization of the estimated predictive mean and covariance from partitioned data
`W = [W_free; W_dep]` with `0 < D`. -/
theorem lemma_pred_estim
    {ι_free ι_dep : Type*} [Fintype ι_free] [DecidableEq ι_free]
    {D : ℕ} (hD : 0 < D)
    (W_free : Matrix ι_free (Fin D) ℝ) (W_dep : Matrix ι_dep (Fin D) ℝ) :
    (∀ w_free : EuclideanSpace ℝ ι_free,
      predictiveMean 0 0 (empCov W_free) (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) w_free =
        (W_dep * W_free.pinv).toEuclideanLin w_free) ∧
    predictiveCov (empCov W_free) (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) (empCov W_dep) =
      ((1 : ℝ) / (D : ℝ)) • (W_dep * (1 - W_free.pinv * W_free) * W_depᵀ) :=
  ⟨lemma_pred_estim_mean hD W_free W_dep, lemma_pred_estim_cov hD W_free W_dep⟩

/-- The estimated predictive covariance matrix is always positive semidefinite. -/
theorem hatSigmaPred_posSemidef
    {ι_free ι_dep : Type*} [Fintype ι_free] [Finite ι_dep] {D : ℕ}
    (W_free : Matrix ι_free (Fin D) ℝ) (W_dep : Matrix ι_dep (Fin D) ℝ) :
    (predictiveCov (empCov W_free)
      (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) (empCov W_dep)).PosSemidef := by
  refine predictiveCov_posSemidef_of_fromBlocks ?_
  have h12 : (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ))ᵀ =
      ((1 : ℝ) / (D : ℝ)) • (W_free * W_depᵀ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [h12, ← empCov_fromRows_eq_fromBlocks]
  exact empCov_posSemidef (Matrix.fromRows W_free W_dep)

/-- When `0 < D` and the stacked data matrix `W = [W_free; W_dep]` has full row rank
(`Function.Injective (Matrix.fromRows W_free W_dep).vecMul`), the estimated predictive covariance
matrix is strictly positive definite. -/
theorem hatSigmaPred_posDef_of_vecMul_injective
    {ι_free ι_dep : Type*} [Fintype ι_free] [Fintype ι_dep] {D : ℕ} (hD : 0 < D)
    {W_free : Matrix ι_free (Fin D) ℝ} {W_dep : Matrix ι_dep (Fin D) ℝ}
    (hW : Function.Injective (Matrix.fromRows W_free W_dep).vecMul) :
    (predictiveCov (empCov W_free)
      (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ)) (empCov W_dep)).PosDef := by
  classical
  have hjoint : (empCov (Matrix.fromRows W_free W_dep)).PosDef :=
    empCov_posDef_of_vecMul_injective hD hW
  have h12 : (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ))ᴴ =
      ((1 : ℝ) / (D : ℝ)) • (W_free * W_depᵀ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [empCov_fromRows_eq_fromBlocks, ← h12] at hjoint
  have hschur := (Matrix.PosDef.fromBlocks_iff_pinv₁₁ (empCov W_free)
    (((1 : ℝ) / (D : ℝ)) • (W_dep * W_freeᵀ))ᴴ (empCov W_dep)).mp hjoint
  simpa only [predictiveCov_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hschur.2

end PredictiveEstimation

end Papers.arxiv_2504_15838
