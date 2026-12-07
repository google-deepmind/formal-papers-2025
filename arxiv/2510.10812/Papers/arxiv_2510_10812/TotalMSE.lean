module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Acero, Isabel Molina, J. Miguel
   Marín, "Small Area Estimation of General Indicators in Off-Census Years", arXiv:2510.10812
   (v2), https://arxiv.org/abs/2510.10812. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2510_10812.Model

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Predictor Bias, Model MSE, and Total MSE Decompositions

Formalization of the model-based and joint model-and-design bias and mean squared error results of
William Acero, Isabel Molina, and J. Miguel Marín,
*"Small Area Estimation of General Indicators in Off-Census Years"* (`arXiv:2510.10812v2`),
under standard Lean axioms.

## Main declarations

* Random-target predictor bias and mean squared error (`modelPredBias`, `modelPredMSE`,
  `modelPredMSE_eq_variance_add_bias_sq`, `totalPredBias`, `totalPredMSE`,
  `totalPredBias_eq_integral_modelPredBias`, `totalPredMSE_eq_integral_modelPredMSE`).
* Sample and area error-mean moments under Nested Error Regression
  (`IsAreaNERModel.sampleMean_e_integral`, `IsAreaNERModel.areaMean_e_integral`,
  `IsAreaNERModel.sampleMean_e_variance`, `IsAreaNERModel.areaMean_e_variance`,
  `IsAreaNERModel.cov_sampleMean_areaMean_e`, `IsAreaNERModel.cov_u_sampleMean_e`,
  `IsAreaNERModel.cov_u_areaMean_e`).
* Model bias and model MSE of Census Best and outdated-census Census Best area-mean predictors
  (`cbMeanPredictor_sub_areaMean_eq`, `cboMeanPredictor_sub_areaMean_eq`,
  `cbMeanPredictor_bias_eq_zero`, `cbMeanPredictor_mse_eq`, `cboMeanPredictor_bias_eq`,
  `cboMeanPredictor_mse_eq`, `cboMeanPredictor_bias_and_mse`,
  `cbMeanPredictor_mse_le_cboMeanPredictor`).
* Auxiliary-survey Hájek covariate design bias and MSE matrix together with the total bias and
  total MSE of the Survey Best area-mean predictor (`designCovariateBias`,
  `designCovariateMSEMatrix`, `dotProduct_designCovariateMSEMatrix_mulVec`,
  `sbMeanPredictor_totalBias_eq`, `sbMeanPredictor_totalMSE_eq`,
  `sbMeanPredictor_totalBias_and_totalMSE`, `cbMeanPredictor_mse_le_sbMeanPredictor_totalMSE`,
  `designCovariateBias_eq_zero_of_selfWeighted`,
  `sbMeanPredictor_totalBias_eq_zero_of_selfWeighted`,
  `sbMeanPredictor_totalMSE_eq_cbMeanPredictor_mse_of_ae_eq`).
* Auxiliary-survey expansion indicator and total MSE decomposition of the Survey Empirical Best
  predictor for general additive indicators (`surveyExpansionIndicator`,
  `integral_surveyExpansionIndicator_eq`, `surveyEB_totalMSE_decomp`,
  `surveyExpansionIndicator_sq_error_eq`, `surveyEB_cross_term_eq`, `surveyEB_totalMSE_eq`,
  `condExp_snd_prod_ae_eq`).
* Uniform without-replacement self-weighting property and concrete joint intended-domain
  non-vacuity witness (`ae_surveyWeightsTotal_uniformSubsetMeasure`,
  `exists_joint_ner_srs_mse_witness`).

## Source correspondence

Source file: `Survey_Methodology.tex` (`arXiv:2510.10812v2`).

* Section 3, Proposition 1, and
  Appendix A: `cbMeanPredictor_sub_areaMean_eq`,
  `cboMeanPredictor_sub_areaMean_eq`, `cbMeanPredictor_bias_eq_zero`, `cbMeanPredictor_mse_eq`,
  `cboMeanPredictor_bias_eq`, `cboMeanPredictor_mse_eq`, `cboMeanPredictor_bias_and_mse`,
  `cbMeanPredictor_mse_le_cboMeanPredictor`.
* Section 5, Proposition 2, and Appendix A: `designCovariateBias`, `designCovariateMSEMatrix`,
  `dotProduct_designCovariateMSEMatrix_mulVec`, `sbMeanPredictor_sub_areaMean_eq`,
  `sbMeanPredictor_modelBias_given_sample`, `sbMeanPredictor_totalBias_eq`,
  `sbMeanPredictor_modelMSE_given_sample`, `sbMeanPredictor_totalMSE_eq`,
  `sbMeanPredictor_totalBias_and_totalMSE`, `cbMeanPredictor_mse_le_sbMeanPredictor_totalMSE`,
  `designCovariateBias_eq_zero_of_selfWeighted`,
  `sbMeanPredictor_totalBias_eq_zero_of_selfWeighted`,
  `sbMeanPredictor_totalMSE_eq_cbMeanPredictor_mse_of_ae_eq`.
* Section 5, Proposition 3, and
  Appendix A: `surveyExpansionIndicator`,
  `integral_surveyExpansionIndicator_eq`, `surveyEB_totalMSE_decomp`,
  `surveyExpansionIndicator_sq_error_eq`, `surveyEB_cross_term_eq`, `surveyEB_totalMSE_eq`,
  `condExp_snd_prod_ae_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10812

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal ProbabilityTheory Matrix

/-! ### 1. Model predictor bias, model MSE, total predictor bias, and total MSE -/

section PredictorRisk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Model-based prediction bias `E[pred - target]` for a random target under `P`. -/
noncomputable def modelPredBias (P : Measure Ω) (pred target : Ω → ℝ) : ℝ :=
  ∫ ω, (pred ω - target ω) ∂P

/-- Definitional unfolding of `modelPredBias`. -/
theorem modelPredBias_def (P : Measure Ω) (pred target : Ω → ℝ) :
    modelPredBias P pred target = ∫ ω, (pred ω - target ω) ∂P := by rfl

/-- Predicting `target` by itself has zero `modelPredBias`. -/
@[simp, grind =]
theorem modelPredBias_self (P : Measure Ω) (target : Ω → ℝ) :
    modelPredBias P target target = 0 := by simp [modelPredBias_def]

/-- Linearity of `modelPredBias` into difference of expectations for integrable arguments. -/
theorem modelPredBias_eq_sub {P : Measure Ω} {pred target : Ω → ℝ}
    (hpred : Integrable pred P) (htarget : Integrable target P) :
    modelPredBias P pred target = (∫ ω, pred ω ∂P) - ∫ ω, target ω ∂P := by
  rw [modelPredBias_def, integral_sub hpred htarget]

/-- Shifting a predictor by a constant `c` shifts `modelPredBias` by `c` under a probability
measure. -/
theorem modelPredBias_add_const {P : Measure Ω} [IsProbabilityMeasure P] {pred target : Ω → ℝ}
    (herr : Integrable (fun ω ↦ pred ω - target ω) P) (c : ℝ) :
    modelPredBias P (fun ω ↦ pred ω + c) target = modelPredBias P pred target + c := by
  have heq : (fun ω ↦ pred ω + c - target ω) = fun ω ↦ (pred ω - target ω) + c := by ext ω; ring
  rw [modelPredBias_def, modelPredBias_def, heq, integral_add herr (integrable_const c),
    integral_const, probReal_univ, one_smul]

/-- Model-based prediction mean squared error `E[(pred - target)^2]` under `P`. -/
noncomputable def modelPredMSE (P : Measure Ω) (pred target : Ω → ℝ) : ℝ :=
  ∫ ω, (pred ω - target ω) ^ 2 ∂P

/-- Definitional unfolding of `modelPredMSE`. -/
theorem modelPredMSE_def (P : Measure Ω) (pred target : Ω → ℝ) :
    modelPredMSE P pred target = ∫ ω, (pred ω - target ω) ^ 2 ∂P := by rfl

/-- Predicting `target` by itself has zero `modelPredMSE`. -/
@[simp, grind =]
theorem modelPredMSE_self (P : Measure Ω) (target : Ω → ℝ) :
    modelPredMSE P target target = 0 := by simp [modelPredMSE_def]

/-- `modelPredMSE` is nonnegative. -/
theorem modelPredMSE_nonneg (P : Measure Ω) (pred target : Ω → ℝ) :
    0 ≤ modelPredMSE P pred target :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetry of `modelPredMSE` in `pred` and `target`. -/
theorem modelPredMSE_comm (P : Measure Ω) (pred target : Ω → ℝ) :
    modelPredMSE P pred target = modelPredMSE P target pred :=
  integral_congr_ae (.of_forall fun _ ↦ sub_sq_comm _ _)

/-- Bias-variance decomposition of `modelPredMSE`: for any `L²(P)` prediction error on a
probability space, `modelPredMSE = Var[pred - target; P] + (modelPredBias)^2`. -/
theorem modelPredMSE_eq_variance_add_bias_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {pred target : Ω → ℝ} (herr : MemLp (fun ω ↦ pred ω - target ω) 2 P) :
    modelPredMSE P pred target =
      Var[fun ω ↦ pred ω - target ω; P] + (modelPredBias P pred target) ^ 2 := by
  rw [modelPredMSE_def, modelPredBias_def, variance_eq_sub herr]
  simp only [Pi.pow_apply]; ring

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- Total prediction bias `E_{(y, s')}[pred - target]` on the product space `P_y.prod P_s'`. -/
noncomputable def totalPredBias (P_y : Measure Ω) (P_s' : Measure Ω')
    (pred : Ω → Ω' → ℝ) (target : Ω → ℝ) : ℝ :=
  ∫ p : Ω × Ω', (pred p.1 p.2 - target p.1) ∂(P_y.prod P_s')

/-- Definitional unfolding of `totalPredBias`. -/
theorem totalPredBias_def (P_y : Measure Ω) (P_s' : Measure Ω')
    (pred : Ω → Ω' → ℝ) (target : Ω → ℝ) :
    totalPredBias P_y P_s' pred target =
      ∫ p : Ω × Ω', (pred p.1 p.2 - target p.1) ∂(P_y.prod P_s') := by rfl

/-- Predicting `target` identically across auxiliary samples has zero `totalPredBias`. -/
@[simp, grind =]
theorem totalPredBias_self (P_y : Measure Ω) (P_s' : Measure Ω') (target : Ω → ℝ) :
    totalPredBias P_y P_s' (fun ω _ ↦ target ω) target = 0 := by simp [totalPredBias_def]

/-- Law of iterated expectations for `totalPredBias`, integrating model bias over `P_s'`. -/
theorem totalPredBias_eq_integral_modelPredBias {P_y : Measure Ω} {P_s' : Measure Ω'}
    [SFinite P_y] [SFinite P_s'] {pred : Ω → Ω' → ℝ} {target : Ω → ℝ}
    (hint : Integrable (fun p : Ω × Ω' ↦ pred p.1 p.2 - target p.1) (P_y.prod P_s')) :
    totalPredBias P_y P_s' pred target =
      ∫ ω', modelPredBias P_y (fun ω ↦ pred ω ω') target ∂P_s' := by
  rw [totalPredBias_def, integral_prod_symm _ hint]; rfl

/-- Total prediction mean squared error `E_{(y, s')}[(pred - target)^2]` under `P_y.prod P_s'`. -/
noncomputable def totalPredMSE (P_y : Measure Ω) (P_s' : Measure Ω')
    (pred : Ω → Ω' → ℝ) (target : Ω → ℝ) : ℝ :=
  ∫ p : Ω × Ω', (pred p.1 p.2 - target p.1) ^ 2 ∂(P_y.prod P_s')

/-- Definitional unfolding of `totalPredMSE`. -/
theorem totalPredMSE_def (P_y : Measure Ω) (P_s' : Measure Ω')
    (pred : Ω → Ω' → ℝ) (target : Ω → ℝ) :
    totalPredMSE P_y P_s' pred target =
      ∫ p : Ω × Ω', (pred p.1 p.2 - target p.1) ^ 2 ∂(P_y.prod P_s') := by rfl

/-- Predicting `target` identically across auxiliary samples has zero `totalPredMSE`. -/
@[simp, grind =]
theorem totalPredMSE_self (P_y : Measure Ω) (P_s' : Measure Ω') (target : Ω → ℝ) :
    totalPredMSE P_y P_s' (fun ω _ ↦ target ω) target = 0 := by simp [totalPredMSE_def]

/-- `totalPredMSE` is nonnegative. -/
theorem totalPredMSE_nonneg (P_y : Measure Ω) (P_s' : Measure Ω')
    (pred : Ω → Ω' → ℝ) (target : Ω → ℝ) : 0 ≤ totalPredMSE P_y P_s' pred target :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Law of iterated expectations for `totalPredMSE`, integrating conditional model MSE over
`P_s'`. -/
theorem totalPredMSE_eq_integral_modelPredMSE {P_y : Measure Ω} {P_s' : Measure Ω'}
    [SFinite P_y] [SFinite P_s'] {pred : Ω → Ω' → ℝ} {target : Ω → ℝ}
    (hint : Integrable (fun p : Ω × Ω' ↦ (pred p.1 p.2 - target p.1) ^ 2) (P_y.prod P_s')) :
    totalPredMSE P_y P_s' pred target =
      ∫ ω', modelPredMSE P_y (fun ω ↦ pred ω ω') target ∂P_s' := by
  rw [totalPredMSE_def, integral_prod_symm _ hint]; rfl

end PredictorRisk

/-! ### 2. Error-mean moments and outdated-census CB bias and MSE under NER -/

namespace IsAreaNERModel

section ErrorMoments

variable {Ω U : Type*} [MeasurableSpace Ω] {p : ℕ} {P : Measure Ω}
  {x : U → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ} {u : Ω → ℝ} {e y : U → Ω → ℝ}

/-- The sample error mean `ω ↦ sampleMean s (fun i ↦ e i ω)` belongs to `L²(P)`. -/
theorem sampleMean_e_memLp (h : IsAreaNERModel P x β σuSq σeSq u e y) (s : Finset U) :
    MemLp (fun ω ↦ sampleMean s (fun i ↦ e i ω)) 2 P := by
  have hfun : (fun ω ↦ sampleMean s (fun i ↦ e i ω)) = (s.card : ℝ)⁻¹ • ∑ i ∈ s, e i := by
    ext ω; simp [sampleMean_def]
  rw [hfun]; exact (memLp_finsetSum' s fun i _ ↦ h.e_memLp i).const_smul _

/-- The area error mean `ω ↦ areaMean (fun i ↦ e i ω)` belongs to `L²(P)`. -/
theorem areaMean_e_memLp [Fintype U] (h : IsAreaNERModel P x β σuSq σeSq u e y) :
    MemLp (fun ω ↦ areaMean (fun i ↦ e i ω)) 2 P := by
  simp_rw [← sampleMean_univ]; exact h.sampleMean_e_memLp Finset.univ

/-- Integrability of the sample error mean under `P`. -/
theorem sampleMean_e_integrable (h : IsAreaNERModel P x β σuSq σeSq u e y) (s : Finset U) :
    Integrable (fun ω ↦ sampleMean s (fun i ↦ e i ω)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (h.sampleMean_e_memLp s).integrable one_le_two

/-- Integrability of the area error mean under `P`. -/
theorem areaMean_e_integrable [Fintype U] (h : IsAreaNERModel P x β σuSq σeSq u e y) :
    Integrable (fun ω ↦ areaMean (fun i ↦ e i ω)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact h.areaMean_e_memLp.integrable one_le_two

/-- Expectation of the sample error mean vanishes under `IsAreaNERModel`. -/
theorem sampleMean_e_integral (h : IsAreaNERModel P x β σuSq σeSq u e y) (s : Finset U) :
    ∫ ω, sampleMean s (fun i ↦ e i ω) ∂P = 0 := by
  simp_rw [sampleMean_def]
  rw [integral_const_mul, integral_finsetSum s fun i _ ↦ h.e_integrable i]
  simp [h.e_integral_eq_zero]

/-- Expectation of the area error mean vanishes under `IsAreaNERModel`. -/
theorem areaMean_e_integral [Fintype U] (h : IsAreaNERModel P x β σuSq σeSq u e y) :
    ∫ ω, areaMean (fun i ↦ e i ω) ∂P = 0 := by
  simp_rw [← sampleMean_univ]; exact h.sampleMean_e_integral Finset.univ

/-- Variance of the sample error mean over a nonempty sample `s` is `σeSq / s.card`. -/
theorem sampleMean_e_variance (h : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : s.Nonempty) :
    Var[fun ω ↦ sampleMean s (fun i ↦ e i ω); P] = σeSq / (s.card : ℝ) := by
  classical
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  simp_rw [sampleMean_def]
  rw [variance_const_mul, variance_fun_sum' fun i _ ↦ h.e_memLp i]
  have hdiag : ∀ i ∈ s, ∑ j ∈ s, cov[e i, e j; P] = σeSq := fun i hi ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ h.cov_e_e_eq_zero hji.symm)
      (fun hni ↦ absurd hi hni), covariance_self (h.e_memLp i).aemeasurable, h.e_variance_eq i]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]; field_simp [hne]

/-- Variance of the area error mean on a nonempty finite area `U` is `σeSq / Fintype.card U`. -/
theorem areaMean_e_variance [Fintype U] [Nonempty U]
    (h : IsAreaNERModel P x β σuSq σeSq u e y) :
    Var[fun ω ↦ areaMean (fun i ↦ e i ω); P] = σeSq / (Fintype.card U : ℝ) := by
  simp_rw [← sampleMean_univ]
  rw [h.sampleMean_e_variance Finset.univ_nonempty, Finset.card_univ]

/-- Covariance between the sample error mean over a nonempty sample `s` and the area error mean
is `σeSq / Fintype.card U`. -/
theorem cov_sampleMean_areaMean_e [Fintype U] (h : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : s.Nonempty) :
    cov[fun ω ↦ sampleMean s (fun i ↦ e i ω), fun ω ↦ areaMean (fun i ↦ e i ω); P] =
      σeSq / (Fintype.card U : ℝ) := by
  classical
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  simp_rw [sampleMean_def, areaMean_eq_inv_mul_sum]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum' (fun i _ ↦ h.e_memLp i) (fun j _ ↦ h.e_memLp j)]
  have hrow : ∀ i ∈ s, ∑ j ∈ (Finset.univ : Finset U), cov[e i, e j; P] = σeSq := fun i _ ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ h.cov_e_e_eq_zero hji.symm)
      (fun hni ↦ absurd (Finset.mem_univ i) hni),
      covariance_self (h.e_memLp i).aemeasurable, h.e_variance_eq i]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; field_simp [hne]

/-- The area random effect `u` is uncorrelated with the sample error mean. -/
theorem cov_u_sampleMean_e (h : IsAreaNERModel P x β σuSq σeSq u e y) (s : Finset U) :
    cov[u, fun ω ↦ sampleMean s (fun i ↦ e i ω); P] = 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  simp_rw [sampleMean_def]
  rw [covariance_const_mul_right, covariance_fun_sum_right' (fun i _ ↦ h.e_memLp i) h.u_memLp]
  simp [h.cov_u_e_eq_zero]

/-- The area random effect `u` is uncorrelated with the area error mean. -/
theorem cov_u_areaMean_e [Fintype U] (h : IsAreaNERModel P x β σuSq σeSq u e y) :
    cov[u, fun ω ↦ areaMean (fun i ↦ e i ω); P] = 0 := by
  simp_rw [← sampleMean_univ]; exact h.cov_u_sampleMean_e Finset.univ

end ErrorMoments

end IsAreaNERModel

section OutdatedCensusBiasAndMSE

/-- Prediction-error shift between `cboMeanPredictor` and `cbMeanPredictor`:
`Y_CBo - Y_bar = (Y_CB - Y_bar) - b_bar_d ⬝ᵥ β`. -/
theorem cboMeanPredictor_sub_areaMean_eq {Ω U : Type*} [Fintype U] {p : ℕ}
    (x x_old : U → Fin p → ℝ) (s : Finset U) (y : U → Ω → ℝ) (β : Fin p → ℝ) (γ : ℝ) (ω : Ω) :
    cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω) =
      (cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) -
        areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β := by
  linarith [cboMeanPredictor_sub_cbMeanPredictor x x_old
    (sampleCovariateMean s x) (sampleMean s (fun i ↦ y i ω)) β γ]

variable {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p : ℕ}
  {P : Measure Ω} {x : U → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ}
  {u : Ω → ℝ} {e y : U → Ω → ℝ}

/-- Prediction-error decomposition for the Census Best area-mean predictor under NER:
`Y_CB - Y_bar = (γ - 1) * u + γ * e_bar_s - E_bar_d`. -/
theorem cbMeanPredictor_sub_areaMean_eq (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : s.Nonempty) (γ : ℝ) (ω : Ω) :
    cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω) =
      (γ - 1) * u ω + γ * sampleMean s (fun i ↦ e i ω) - areaMean (fun i ↦ e i ω) := by
  have : Nonempty U := ⟨hs.choose⟩
  rw [cbMeanPredictor_def, hNER.sampleMean_sub_dotProduct hs ω]
  linarith [hNER.areaMean_sub_dotProduct ω]

private lemma cbMeanPredictor_error_memLp (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : s.Nonempty) (γ : ℝ) :
    MemLp (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
      (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) 2 P := by
  have heq : (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
      (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) =
      (((γ - 1) • u + γ • fun ω ↦ sampleMean s (fun i ↦ e i ω)) -
        fun ω ↦ areaMean (fun i ↦ e i ω)) := by
    ext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact cbMeanPredictor_sub_areaMean_eq hNER hs γ ω
  rw [heq]
  exact ((hNER.u_memLp.const_smul (γ - 1)).add
    ((hNER.sampleMean_e_memLp s).const_smul γ)).sub hNER.areaMean_e_memLp

/-- Model unbiasedness of the Census Best area-mean predictor `cbMeanPredictor` under NER. -/
theorem cbMeanPredictor_bias_eq_zero (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : IsAreaSample s) :
    modelPredBias P
      (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) = 0 := by
  let γ := nerShrinkage σuSq σeSq s.card
  have hpt := funext (cbMeanPredictor_sub_areaMean_eq hNER hs.sample_nonempty γ)
  have h1 : Integrable (fun ω ↦ (γ - 1) * u ω + γ * sampleMean s (fun i ↦ e i ω)) P :=
    (hNER.u_integrable.const_mul (γ - 1)).add ((hNER.sampleMean_e_integrable s).const_mul γ)
  rw [modelPredBias_def, hpt, integral_sub h1 hNER.areaMean_e_integrable,
    integral_add (hNER.u_integrable.const_mul (γ - 1))
      ((hNER.sampleMean_e_integrable s).const_mul γ),
    integral_const_mul, integral_const_mul, hNER.u_integral_eq_zero,
    hNER.sampleMean_e_integral s, hNER.areaMean_e_integral]
  ring

private lemma cbMeanPredictor_error_variance_general
    (hNER : IsAreaNERModel P x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s) (γ : ℝ) :
    Var[fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
      (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω); P] =
      (γ - 1) ^ 2 * σuSq + γ ^ 2 * (σeSq / (s.card : ℝ)) +
        σeSq / (Fintype.card U : ℝ) - 2 * γ * (σeSq / (Fintype.card U : ℝ)) := by
  have : IsProbabilityMeasure P := hNER.isProbabilityMeasure
  have : Nonempty U := hs.area_nonempty
  let A : Ω → ℝ := fun ω ↦ (γ - 1) * u ω
  let Bs : Ω → ℝ := fun ω ↦ γ * sampleMean s (fun i ↦ e i ω)
  let Ba : Ω → ℝ := fun ω ↦ areaMean (fun i ↦ e i ω)
  have hA : MemLp A 2 P := hNER.u_memLp.const_smul (γ - 1)
  have hBs : MemLp Bs 2 P := (hNER.sampleMean_e_memLp s).const_smul γ
  have hBa : MemLp Ba 2 P := hNER.areaMean_e_memLp
  have heq : (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
      (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) = A + (Bs - Ba) := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, A, Bs, Ba]
    linarith [cbMeanPredictor_sub_areaMean_eq hNER hs.sample_nonempty γ ω]
  have hcovAB : cov[A, Bs - Ba; P] = 0 := by
    rw [show A = fun ω ↦ (γ - 1) * u ω from rfl, covariance_const_mul_left,
      covariance_sub_right hNER.u_memLp hBs hBa,
      show Bs = fun ω ↦ γ * sampleMean s (fun i ↦ e i ω) from rfl,
      covariance_const_mul_right, hNER.cov_u_sampleMean_e s,
      show Ba = fun ω ↦ areaMean (fun i ↦ e i ω) from rfl, hNER.cov_u_areaMean_e]
    ring
  have hvarA : Var[A; P] = (γ - 1) ^ 2 * σuSq := by
    dsimp only [A]; rw [variance_const_mul, hNER.u_variance_eq]
  have hvarB : Var[Bs - Ba; P] = γ ^ 2 * (σeSq / (s.card : ℝ)) -
      2 * γ * (σeSq / (Fintype.card U : ℝ)) + σeSq / (Fintype.card U : ℝ) := by
    rw [variance_sub hBs hBa]; dsimp only [Bs, Ba]
    rw [variance_const_mul, hNER.sampleMean_e_variance hs.sample_nonempty,
      covariance_const_mul_left, hNER.cov_sampleMean_areaMean_e hs.sample_nonempty,
      hNER.areaMean_e_variance]; ring
  rw [heq, variance_add hA (hBs.sub hBa), hvarA, hcovAB, hvarB]; ring

/-- Closed-form model MSE of the Census Best area-mean predictor `cbMeanPredictor` under NER:
`γ_d * (σeSq / n_d) + (1 - 2 * γ_d) * (σeSq / N_d)`. -/
theorem cbMeanPredictor_mse_eq (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    {s : Finset U} (hs : IsAreaSample s) :
    modelPredMSE P
      (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      nerShrinkage σuSq σeSq s.card * (σeSq / (s.card : ℝ)) +
        (1 - 2 * nerShrinkage σuSq σeSq s.card) * (σeSq / (Fintype.card U : ℝ)) := by
  have : IsProbabilityMeasure P := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  have herr := cbMeanPredictor_error_memLp hNER hs.sample_nonempty γ
  have hkey := nerShrinkage_key_id hNER.σu_pos hNER.σe_pos.le s.card
  rw [modelPredMSE_eq_variance_add_bias_sq herr, cbMeanPredictor_bias_eq_zero hNER hs,
    cbMeanPredictor_error_variance_general hNER hs γ]
  have hquad : (γ - 1) ^ 2 * σuSq + γ ^ 2 * (σeSq / (s.card : ℝ)) =
      γ * (σeSq / (s.card : ℝ)) := by
    calc (γ - 1) ^ 2 * σuSq + γ ^ 2 * (σeSq / (s.card : ℝ))
        = (1 - γ) * (σuSq * (1 - γ)) + γ ^ 2 * (σeSq / (s.card : ℝ)) := by ring
      _ = (1 - γ) * (γ * (σeSq / (s.card : ℝ))) + γ ^ 2 * (σeSq / (s.card : ℝ)) := by rw [hkey]
      _ = γ * (σeSq / (s.card : ℝ)) := by ring
  linarith

/-- Model bias of the outdated-census area-mean predictor `cboMeanPredictor` under NER equals
`-(areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β)`. -/
theorem cboMeanPredictor_bias_eq (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    (x_old : U → Fin p → ℝ) {s : Finset U} (hs : IsAreaSample s) :
    modelPredBias P
      (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      -(areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β) := by
  have : IsProbabilityMeasure P := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  have herr := (cbMeanPredictor_error_memLp hNER hs.sample_nonempty γ).integrable one_le_two
  have hpt := funext (cboMeanPredictor_sub_areaMean_eq x x_old s y β γ)
  rw [modelPredBias_def, hpt, integral_sub herr (integrable_const _), integral_const,
    probReal_univ, one_smul, ← modelPredBias_def, cbMeanPredictor_bias_eq_zero hNER hs, zero_sub]

/-- Model MSE decomposition of the outdated-census area-mean predictor `cboMeanPredictor` under
NER: `modelPredMSE Y_CBo = modelPredMSE Y_CB + (b_bar_d ⬝ᵥ β)^2`. -/
theorem cboMeanPredictor_mse_eq (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    (x_old : U → Fin p → ℝ) {s : Finset U} (hs : IsAreaSample s) :
    modelPredMSE P
      (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      modelPredMSE P
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) +
        (areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β) ^ 2 := by
  have : IsProbabilityMeasure P := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  let c := areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β
  have herr_cb := cbMeanPredictor_error_memLp hNER hs.sample_nonempty γ
  have hpt : (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
      (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) =
      fun ω ↦ (cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) - c :=
    funext (cboMeanPredictor_sub_areaMean_eq x x_old s y β γ)
  have herr_cbo : MemLp (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old)
      (sampleCovariateMean s x) (sampleMean s (fun i ↦ y i ω)) β γ -
        areaMean (fun i ↦ y i ω)) 2 P := by rw [hpt]; exact herr_cb.sub (memLp_const c)
  rw [modelPredMSE_eq_variance_add_bias_sq herr_cbo,
    modelPredMSE_eq_variance_add_bias_sq herr_cb,
    cboMeanPredictor_bias_eq hNER x_old hs, cbMeanPredictor_bias_eq_zero hNER hs,
    hpt, variance_sub_const herr_cb.aestronglyMeasurable c]; ring

/-- Combined bias and MSE formulas for `cboMeanPredictor` and `cbMeanPredictor` under NER. -/
theorem cboMeanPredictor_bias_and_mse (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    (x_old : U → Fin p → ℝ) {s : Finset U} (hs : IsAreaSample s) :
    modelPredBias P
      (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
        -(areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β) ∧
      modelPredMSE P
        (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) =
        modelPredMSE P
          (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
            (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
          (fun ω ↦ areaMean (fun i ↦ y i ω)) +
          (areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β) ^ 2 ∧
      modelPredMSE P
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) =
        nerShrinkage σuSq σeSq s.card * (σeSq / (s.card : ℝ)) +
          (1 - 2 * nerShrinkage σuSq σeSq s.card) * (σeSq / (Fintype.card U : ℝ)) :=
  ⟨cboMeanPredictor_bias_eq hNER x_old hs, cboMeanPredictor_mse_eq hNER x_old hs,
    cbMeanPredictor_mse_eq hNER hs⟩

/-- Model MSE dominance of `cbMeanPredictor` over `cboMeanPredictor` under NER. -/
theorem cbMeanPredictor_mse_le_cboMeanPredictor (hNER : IsAreaNERModel P x β σuSq σeSq u e y)
    (x_old : U → Fin p → ℝ) {s : Finset U} (hs : IsAreaSample s) :
    modelPredMSE P
      (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) ≤
      modelPredMSE P
        (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) := by
  rw [cboMeanPredictor_mse_eq hNER x_old hs]
  linarith [sq_nonneg (areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β)]

end OutdatedCensusBiasAndMSE

/-! ### 3. Auxiliary-survey Hájek covariate moments and total bias/MSE of Survey Best -/

section SurveyUnitHelpers

private noncomputable def surveyUnitCoeff {Ω' U : Type*} (w : U → ℝ) (S' : Ω' → Finset U)
    (i : U) (ω' : Ω') : ℝ :=
  {ω'' | i ∈ S' ω''}.indicator (fun ω'' ↦ (surveyWeightsTotal w (S' ω''))⁻¹ * w i) ω'

private lemma surveyBestPredictor_eq_sum_surveyUnitCoeff {Ω' U : Type*} [Fintype U]
    (w : U → ℝ) (S' : Ω' → Finset U) (f : U → ℝ) (ω' : Ω') :
    surveyBestPredictor w (S' ω') f = ∑ i : U, surveyUnitCoeff w S' i ω' * f i := by
  classical
  rw [surveyBestPredictor_def, Finset.mul_sum]
  have hsub : S' ω' = Finset.univ.filter (fun i : U ↦ i ∈ S' ω') := by ext i; simp
  conv_lhs => rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S' ω' <;> simp [surveyUnitCoeff, hi, mul_assoc]

private lemma measurable_surveyWeightsTotal {Ω' U : Type*} [MeasurableSpace Ω'] [Finite U]
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) :
    Measurable (fun ω' ↦ surveyWeightsTotal w (S' ω')) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have heq : (fun ω' ↦ surveyWeightsTotal w (S' ω')) =
      fun ω' ↦ ∑ i : U, {ω'' | i ∈ S' ω''}.indicator (fun _ ↦ w i) ω' := by
    ext ω'; rw [surveyWeightsTotal_def]
    have hsub : S' ω' = Finset.univ.filter (fun i : U ↦ i ∈ S' ω') := by ext i; simp
    conv_lhs => rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ S' ω' <;> simp [hi]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hS' i)

private lemma measurable_surveyUnitCoeff {Ω' U : Type*} [MeasurableSpace Ω'] [Finite U]
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (i : U) :
    Measurable (surveyUnitCoeff w S' i) :=
  ((measurable_surveyWeightsTotal w hS').inv.mul measurable_const).indicator (hS' i)

private lemma memLp_surveyUnitCoeff {Ω' U : Type*} [MeasurableSpace Ω'] [Finite U]
    {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (i : U) :
    MemLp (surveyUnitCoeff w S' i) 2 P_s' := by
  let _ : Fintype U := Fintype.ofFinite U
  exact MemLp.of_bound (measurable_surveyUnitCoeff w hS' i).aestronglyMeasurable
    (∑ T : Finset U, ‖(surveyWeightsTotal w T)⁻¹ * w i‖)
    (.of_forall fun ω' ↦ (norm_indicator_le_norm_self _ ω').trans
      (Finset.single_le_sum (fun T _ ↦ norm_nonneg ((surveyWeightsTotal w T)⁻¹ * w i))
        (Finset.mem_univ (S' ω'))))

private lemma memLp_surveyBestPredictor {Ω' U : Type*} [MeasurableSpace Ω'] [Finite U]
    {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (f : U → ℝ) :
    MemLp (fun ω' ↦ surveyBestPredictor w (S' ω') f) 2 P_s' := by
  let _ : Fintype U := Fintype.ofFinite U
  have heq : (fun ω' ↦ surveyBestPredictor w (S' ω') f) =
      ∑ i : U, f i • surveyUnitCoeff w S' i := by
    ext ω'; rw [surveyBestPredictor_eq_sum_surveyUnitCoeff]; simp [Finset.sum_apply, mul_comm]
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun i _ ↦ (memLp_surveyUnitCoeff w hS' i).const_smul (f i)

private lemma memLp_prod_surveyBestPredictor {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite U]
    {P_y : Measure Ω} {P_s' : Measure Ω'} [IsFiniteMeasure P_s']
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    {F : Ω → U → ℝ} (hF : ∀ i : U, MemLp (fun ω ↦ F ω i) 2 P_y) :
    MemLp (fun p : Ω × Ω' ↦ surveyBestPredictor w (S' p.2) (F p.1)) 2 (P_y.prod P_s') := by
  let _ : Fintype U := Fintype.ofFinite U
  have heq : (fun p : Ω × Ω' ↦ surveyBestPredictor w (S' p.2) (F p.1)) =
      ∑ i : U, fun p : Ω × Ω' ↦ F p.1 i * surveyUnitCoeff w S' i p.2 := by
    ext p; rw [surveyBestPredictor_eq_sum_surveyUnitCoeff, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun i _ ↦ (hF i).mul_prod (memLp_surveyUnitCoeff w hS' i)

end SurveyUnitHelpers

section SurveyBestTotalBiasAndMSE

/-- Design bias vector `E_{s'}[X_tilde_{ds'}] - X_bar_d` of the Hájek covariate mean estimator
under the auxiliary sampling design `P_s'`. -/
noncomputable def designCovariateBias {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U] {p : ℕ}
    (P_s' : Measure Ω') (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ (∫ ω', hajekCovariateMean w (S' ω') x j ∂P_s') - areaCovariateMean x j

/-- Definitional unfolding of `designCovariateBias`. -/
theorem designCovariateBias_def {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U] {p : ℕ}
    (P_s' : Measure Ω') (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) :
    designCovariateBias P_s' w S' x =
      fun j ↦ (∫ ω', hajekCovariateMean w (S' ω') x j ∂P_s') - areaCovariateMean x j := by rfl

/-- Coordinatewise evaluation of `designCovariateBias`. -/
@[simp, grind =]
theorem designCovariateBias_apply {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U] {p : ℕ}
    (P_s' : Measure Ω') (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) (j : Fin p) :
    designCovariateBias P_s' w S' x j =
      (∫ ω', hajekCovariateMean w (S' ω') x j ∂P_s') - areaCovariateMean x j := by rfl

/-- Design MSE matrix `E_{s'}[(X_tilde_{ds'} - X_bar_d)(X_tilde_{ds'} - X_bar_d)^t]` of the Hájek
covariate mean estimator under `P_s'`. -/
noncomputable def designCovariateMSEMatrix {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {p : ℕ} (P_s' : Measure Ω') (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦
    ∫ ω', (hajekCovariateMean w (S' ω') x j - areaCovariateMean x j) *
      (hajekCovariateMean w (S' ω') x k - areaCovariateMean x k) ∂P_s'

/-- Definitional unfolding of `designCovariateMSEMatrix`. -/
theorem designCovariateMSEMatrix_def {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U] {p : ℕ}
    (P_s' : Measure Ω') (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) :
    designCovariateMSEMatrix P_s' w S' x =
      Matrix.of fun j k ↦
        ∫ ω', (hajekCovariateMean w (S' ω') x j - areaCovariateMean x j) *
          (hajekCovariateMean w (S' ω') x k - areaCovariateMean x k) ∂P_s' := by rfl

/-- Entrywise evaluation of `designCovariateMSEMatrix`. -/
@[simp, grind =]
theorem designCovariateMSEMatrix_apply {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U] {p : ℕ}
    (P_s' : Measure Ω') (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) (j k : Fin p) :
    designCovariateMSEMatrix P_s' w S' x j k =
      ∫ ω', (hajekCovariateMean w (S' ω') x j - areaCovariateMean x j) *
        (hajekCovariateMean w (S' ω') x k - areaCovariateMean x k) ∂P_s' := by rfl

private lemma memLp_hajekCovariateMean_sub {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {p : ℕ} {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (x : U → Fin p → ℝ) (j : Fin p) :
    MemLp (fun ω' ↦ hajekCovariateMean w (S' ω') x j - areaCovariateMean x j) 2 P_s' := by
  simp_rw [hajekCovariateMean_apply]
  exact (memLp_surveyBestPredictor w hS' (fun i ↦ x i j)).sub (memLp_const _)

private lemma memLp_hajekCovariateMean_dotProduct {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {p : ℕ} {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (x : U → Fin p → ℝ) (β : Fin p → ℝ) :
    MemLp (fun ω' ↦ (hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) 2 P_s' := by
  have heq : (fun ω' ↦ (hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) =
      ∑ j : Fin p, β j • fun ω' ↦ hajekCovariateMean w (S' ω') x j - areaCovariateMean x j := by
    ext ω'; simp [dotProduct, Finset.sum_apply, mul_comm]
  rw [heq]
  exact memLp_finsetSum' Finset.univ fun j _ ↦
    (memLp_hajekCovariateMean_sub w hS' x j).const_smul (β j)

/-- Quadratic form identity for `designCovariateMSEMatrix`:
`β ⬝ᵥ (M *ᵥ β) = E_{s'}[((X_tilde_{ds'} - X_bar_d) ⬝ᵥ β)^2]`. -/
theorem dotProduct_designCovariateMSEMatrix_mulVec {Ω' U : Type*} [MeasurableSpace Ω']
    [Fintype U] {p : ℕ} {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] (w : U → ℝ)
    {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (x : U → Fin p → ℝ) (β : Fin p → ℝ) :
    β ⬝ᵥ (designCovariateMSEMatrix P_s' w S' x *ᵥ β) =
      ∫ ω', ((hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) ^ 2 ∂P_s' := by
  let Δ : Ω' → Fin p → ℝ := fun ω' j ↦ hajekCovariateMean w (S' ω') x j - areaCovariateMean x j
  have hΔ : ∀ j : Fin p, MemLp (fun ω' ↦ Δ ω' j) 2 P_s' :=
    memLp_hajekCovariateMean_sub w hS' x
  have hmul : ∀ j k : Fin p, Integrable (fun ω' ↦ (Δ ω' j * β j) * (Δ ω' k * β k)) P_s' :=
    fun j k ↦ ((((hΔ j).integrable_mul (hΔ k)).const_mul (β j)).mul_const (β k)).congr
      (.of_forall fun ω' ↦ by dsimp [Pi.mul_apply]; ring)
  calc β ⬝ᵥ (designCovariateMSEMatrix P_s' w S' x *ᵥ β)
      = ∑ j : Fin p, ∑ k : Fin p,
          β j * (designCovariateMSEMatrix P_s' w S' x j k * β k) := by
          simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    _ = ∑ j : Fin p, ∑ k : Fin p, ∫ ω', (Δ ω' j * β j) * (Δ ω' k * β k) ∂P_s' := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [designCovariateMSEMatrix_apply, ← integral_mul_const, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [Δ]; ring)
    _ = ∫ ω', ∑ j : Fin p, ∑ k : Fin p, (Δ ω' j * β j) * (Δ ω' k * β k) ∂P_s' := by
          have hrow : ∀ j : Fin p,
              (∑ k : Fin p, ∫ ω', (Δ ω' j * β j) * (Δ ω' k * β k) ∂P_s') =
                ∫ ω', ∑ k : Fin p, (Δ ω' j * β j) * (Δ ω' k * β k) ∂P_s' :=
            fun j ↦ (integral_finsetSum Finset.univ fun k _ ↦ hmul j k).symm
          simp_rw [hrow]
          exact (integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦ hmul j k).symm
    _ = ∫ ω', ((hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) ^ 2 ∂P_s' := by
          refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
          dsimp only [Δ]
          simp only [pow_two, dotProduct, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive semidefiniteness of `designCovariateMSEMatrix` as a quadratic form on `Fin p → ℝ`. -/
theorem dotProduct_designCovariateMSEMatrix_mulVec_nonneg {Ω' U : Type*} [MeasurableSpace Ω']
    [Fintype U] {p : ℕ} {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] (w : U → ℝ)
    {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (x : U → Fin p → ℝ) (β : Fin p → ℝ) :
    0 ≤ β ⬝ᵥ (designCovariateMSEMatrix P_s' w S' x *ᵥ β) := by
  rw [dotProduct_designCovariateMSEMatrix_mulVec w hS' x β]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Prediction-error decomposition for the Survey Best area-mean predictor `sbMeanPredictor`:
`Y_SB - Y_bar = (Y_CB - Y_bar) + (X_tilde_{ds'} - X_bar_d) ⬝ᵥ β`. -/
theorem sbMeanPredictor_sub_areaMean_eq {Ω Ω' U : Type*} [Fintype U] {p : ℕ}
    (w : U → ℝ) (S' : Ω' → Finset U) (x : U → Fin p → ℝ) (s : Finset U)
    (y : U → Ω → ℝ) (β : Fin p → ℝ) (γ : ℝ) (ω : Ω) (ω' : Ω') :
    sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω) =
      (cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) +
        (hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β := by
  linarith [sbMeanPredictor_sub_cbMeanPredictor (hajekCovariateMean w (S' ω') x)
    (areaCovariateMean x) (sampleCovariateMean s x) (sampleMean s (fun i ↦ y i ω)) β γ]

/-- Under self-weighted inverse-inclusion-probability sampling (`w_{d·}' = N_d` `P_s'`-a.e.),
`designCovariateBias` is identically `0`. -/
theorem designCovariateBias_eq_zero_of_selfWeighted {Ω' U : Type*} [MeasurableSpace Ω']
    [Fintype U] {p : ℕ} {P_s' : Measure Ω'} [IsProbabilityMeasure P_s']
    {S' : Ω' → Finset U} (x : U → Fin p → ℝ) (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (hπ : ∀ i j, x i j ≠ 0 → 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') =
        (Fintype.card U : ℝ)) :
    designCovariateBias P_s' (fun i ↦ (inclusionProb P_s' S' i)⁻¹) S' x = 0 := by
  ext j; rw [Pi.zero_apply, designCovariateBias_apply]
  simp_rw [hajekCovariateMean_apply, ← surveyEB_def]
  rw [integral_surveyEB_eq_censusEB (fun i ↦ x i j) hS' (fun i hi ↦ hπ i j hi) hself,
    censusEB_def, censusBestPredictor_eq_areaMean, areaCovariateMean_apply, sub_self]

section WithNER

variable {Ω Ω' U : Type*} [MeasurableSpace Ω] [Fintype U] {p : ℕ}
  {P_y : Measure Ω} {x : U → Fin p → ℝ} {β : Fin p → ℝ}
  {σuSq σeSq : ℝ} {u : Ω → ℝ} {e y : U → Ω → ℝ}

/-- Conditional model bias of `sbMeanPredictor` given a fixed auxiliary sample realization `ω'`
under NER equals `(hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β`. -/
theorem sbMeanPredictor_modelBias_given_sample
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) (S' : Ω' → Finset U) (ω' : Ω') :
    modelPredBias P_y
      (fun ω ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      (hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β := by
  have : IsProbabilityMeasure P_y := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  have herr := (cbMeanPredictor_error_memLp hNER hs.sample_nonempty γ).integrable one_le_two
  have hpt := funext fun ω ↦ sbMeanPredictor_sub_areaMean_eq w S' x s y β γ ω ω'
  rw [modelPredBias_def, hpt, integral_add herr (integrable_const _), integral_const,
    probReal_univ, one_smul, ← modelPredBias_def, cbMeanPredictor_bias_eq_zero hNER hs, zero_add]

/-- Conditional model MSE of `sbMeanPredictor` given a fixed auxiliary sample realization `ω'`
under NER equals `modelPredMSE Y_CB + ((X_tilde_{ds'} - X_bar_d) ⬝ᵥ β)^2`. -/
theorem sbMeanPredictor_modelMSE_given_sample
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) (S' : Ω' → Finset U) (ω' : Ω') :
    modelPredMSE P_y
      (fun ω ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      modelPredMSE P_y
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) +
        ((hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) ^ 2 := by
  have : IsProbabilityMeasure P_y := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  let c := (hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β
  have herr_cb := cbMeanPredictor_error_memLp hNER hs.sample_nonempty γ
  have hpt : (fun ω ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
      (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) =
      fun ω ↦ (cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ - areaMean (fun i ↦ y i ω)) + c :=
    funext fun ω ↦ sbMeanPredictor_sub_areaMean_eq w S' x s y β γ ω ω'
  have herr_sb : MemLp (fun ω ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x)
      (sampleCovariateMean s x) (sampleMean s (fun i ↦ y i ω)) β γ -
        areaMean (fun i ↦ y i ω)) 2 P_y := by rw [hpt]; exact herr_cb.add (memLp_const c)
  rw [modelPredMSE_eq_variance_add_bias_sq herr_sb,
    modelPredMSE_eq_variance_add_bias_sq herr_cb,
    sbMeanPredictor_modelBias_given_sample hNER hs w S' ω',
    cbMeanPredictor_bias_eq_zero hNER hs, hpt,
    variance_add_const herr_cb.aestronglyMeasurable c]; ring

variable [MeasurableSpace Ω'] {P_s' : Measure Ω'} [IsProbabilityMeasure P_s']

private lemma sbMeanPredictor_error_prod_memLp
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (γ : ℝ) :
    MemLp (fun q : Ω × Ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' q.2) x)
      (sampleCovariateMean s x) (sampleMean s (fun i ↦ y i q.1)) β γ -
        areaMean (fun i ↦ y i q.1)) 2 (P_y.prod P_s') := by
  have : IsProbabilityMeasure P_y := hNER.isProbabilityMeasure
  have heq := funext fun q : Ω × Ω' ↦ sbMeanPredictor_sub_areaMean_eq w S' x s y β γ q.1 q.2
  rw [heq]
  exact ((cbMeanPredictor_error_memLp hNER hs.sample_nonempty γ).comp_fst P_s').add
    ((memLp_hajekCovariateMean_dotProduct w hS' x β).comp_snd P_y)

/-- Total bias of the Survey Best area-mean predictor `sbMeanPredictor` under NER and auxiliary
sampling design `P_s'` equals `β ⬝ᵥ designCovariateBias P_s' w S' x`. -/
theorem sbMeanPredictor_totalBias_eq
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) :
    totalPredBias P_y P_s'
      (fun ω ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      β ⬝ᵥ designCovariateBias P_s' w S' x := by
  have : IsProbabilityMeasure P_y := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  have hint := (sbMeanPredictor_error_prod_memLp (P_s' := P_s') hNER hs w hS' γ).integrable
    one_le_two
  rw [totalPredBias_eq_integral_modelPredBias hint]
  simp_rw [sbMeanPredictor_modelBias_given_sample hNER hs w S']
  have hsum : (fun ω' ↦ (hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) =
      fun ω' ↦ ∑ j : Fin p, β j * (hajekCovariateMean w (S' ω') x j - areaCovariateMean x j) := by
    ext ω'; simp [dotProduct, mul_comm]
  rw [hsum, integral_finsetSum Finset.univ fun j _ ↦
    ((memLp_hajekCovariateMean_sub w hS' x j).integrable one_le_two).const_mul (β j)]
  simp only [dotProduct, designCovariateBias_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : Integrable (fun ω' ↦ hajekCovariateMean w (S' ω') x j) P_s' := by
    simpa only [hajekCovariateMean_apply] using
      (memLp_surveyBestPredictor w hS' (fun i ↦ x i j)).integrable one_le_two
  rw [integral_const_mul, integral_sub hj (integrable_const _), integral_const, probReal_univ,
    one_smul]

/-- Total MSE of the Survey Best area-mean predictor `sbMeanPredictor` under NER and auxiliary
sampling design `P_s'`:
`totalPredMSE Y_SB = modelPredMSE Y_CB + β ⬝ᵥ (designCovariateMSEMatrix *ᵥ β)`. -/
theorem sbMeanPredictor_totalMSE_eq
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) :
    totalPredMSE P_y P_s'
      (fun ω ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      modelPredMSE P_y
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) +
        β ⬝ᵥ (designCovariateMSEMatrix P_s' w S' x *ᵥ β) := by
  have : IsProbabilityMeasure P_y := hNER.isProbabilityMeasure
  let γ := nerShrinkage σuSq σeSq s.card
  have hint_sq := (sbMeanPredictor_error_prod_memLp (P_s' := P_s') hNER hs w hS' γ).integrable_sq
  have hdot_mem := memLp_hajekCovariateMean_dotProduct (P_s' := P_s') w hS' x β
  rw [totalPredMSE_eq_integral_modelPredMSE hint_sq]
  simp_rw [sbMeanPredictor_modelMSE_given_sample hNER hs w S']
  rw [integral_add (integrable_const _) hdot_mem.integrable_sq, integral_const, probReal_univ,
    one_smul, dotProduct_designCovariateMSEMatrix_mulVec w hS' x β]

/-- Combined total bias and total MSE decomposition for `sbMeanPredictor` under NER. -/
theorem sbMeanPredictor_totalBias_and_totalMSE
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) :
    totalPredBias P_y P_s'
      (fun ω ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
        β ⬝ᵥ designCovariateBias P_s' w S' x ∧
      totalPredMSE P_y P_s'
        (fun ω ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) =
        modelPredMSE P_y
          (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
            (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
          (fun ω ↦ areaMean (fun i ↦ y i ω)) +
          β ⬝ᵥ (designCovariateMSEMatrix P_s' w S' x *ᵥ β) :=
  ⟨sbMeanPredictor_totalBias_eq hNER hs w hS', sbMeanPredictor_totalMSE_eq hNER hs w hS'⟩

/-- Additive inflation of MSE: `modelPredMSE Y_CB ≤ totalPredMSE Y_SB`. -/
theorem cbMeanPredictor_mse_le_sbMeanPredictor_totalMSE
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) :
    modelPredMSE P_y
      (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) ≤
      totalPredMSE P_y P_s'
        (fun ω ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) := by
  rw [sbMeanPredictor_totalMSE_eq hNER hs w hS']
  linarith [dotProduct_designCovariateMSEMatrix_mulVec_nonneg (P_s' := P_s') w hS' x β]

/-- Under self-weighted inverse-inclusion-probability sampling (`w_{d·}' = N_d` `P_s'`-a.e.),
`sbMeanPredictor` has zero total bias. -/
theorem sbMeanPredictor_totalBias_eq_zero_of_selfWeighted
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (hπ : ∀ i j, x i j ≠ 0 → 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') =
        (Fintype.card U : ℝ)) :
    totalPredBias P_y P_s'
      (fun ω ω' ↦ sbMeanPredictor
        (hajekCovariateMean (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') x)
        (sampleCovariateMean s x) (sampleMean s (fun i ↦ y i ω)) β
        (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) = 0 := by
  rw [sbMeanPredictor_totalBias_eq hNER hs _ hS',
    designCovariateBias_eq_zero_of_selfWeighted x hS' hπ hself, dotProduct_zero]

/-- When `hajekCovariateMean w (S' ω') x = areaCovariateMean x` `P_s'`-almost everywhere,
`totalPredMSE` of `sbMeanPredictor` reduces to `modelPredMSE` of `cbMeanPredictor`. -/
theorem sbMeanPredictor_totalMSE_eq_cbMeanPredictor_mse_of_ae_eq
    (hNER : IsAreaNERModel P_y x β σuSq σeSq u e y) {s : Finset U} (hs : IsAreaSample s)
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (hperf : ∀ᵐ ω' ∂P_s', hajekCovariateMean w (S' ω') x = areaCovariateMean x) :
    totalPredMSE P_y P_s'
      (fun ω ω' ↦ sbMeanPredictor (hajekCovariateMean w (S' ω') x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) =
      modelPredMSE P_y
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage σuSq σeSq s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) := by
  rw [sbMeanPredictor_totalMSE_eq hNER hs w hS',
    dotProduct_designCovariateMSEMatrix_mulVec w hS' x β]
  have hzero : ∫ ω', ((hajekCovariateMean w (S' ω') x - areaCovariateMean x) ⬝ᵥ β) ^ 2 ∂P_s' =
      0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hperf] with ω' hω'; simp [hω']
  rw [hzero, add_zero]

end WithNER

end SurveyBestTotalBiasAndMSE

/-! ### 4. Total MSE decomposition of the SEB predictor for general additive indicators -/

section SurveyEBTotalMSE

/-- Auxiliary-survey weighted expansion estimator `(w_{d·}')⁻¹ ∑_{i ∈ s'} w_i * h(y_i)` of an
additive area indicator. -/
noncomputable def surveyExpansionIndicator {U : Type*} (w : U → ℝ) (s' : Finset U)
    (h : ℝ → ℝ) (y : U → ℝ) : ℝ :=
  surveyBestPredictor w s' (fun i ↦ h (y i))

/-- Definitional unfolding of `surveyExpansionIndicator`. -/
theorem surveyExpansionIndicator_def {U : Type*} (w : U → ℝ) (s' : Finset U)
    (h : ℝ → ℝ) (y : U → ℝ) :
    surveyExpansionIndicator w s' h y = surveyBestPredictor w s' (fun i ↦ h (y i)) := by rfl

/-- Explicit weighted-sum formula for `surveyExpansionIndicator`. -/
theorem surveyExpansionIndicator_eq_inv_mul_sum {U : Type*} (w : U → ℝ) (s' : Finset U)
    (h : ℝ → ℝ) (y : U → ℝ) :
    surveyExpansionIndicator w s' h y =
      (surveyWeightsTotal w s')⁻¹ * ∑ i ∈ s', w i * h (y i) :=
  surveyBestPredictor_def w s' (fun i ↦ h (y i))

/-- `surveyExpansionIndicator` vanishes on the empty sample `∅`. -/
@[simp, grind =]
theorem surveyExpansionIndicator_empty {U : Type*} (w : U → ℝ) (h : ℝ → ℝ) (y : U → ℝ) :
    surveyExpansionIndicator w (∅ : Finset U) h y = 0 := by simp [surveyExpansionIndicator_def]

/-- Over the full census `Finset.univ` with unit weights, `surveyExpansionIndicator` coincides
with `areaAdditiveIndicator`. -/
theorem surveyExpansionIndicator_univ_ones {U : Type*} [Fintype U] (h : ℝ → ℝ) (y : U → ℝ) :
    surveyExpansionIndicator (fun _ ↦ 1) Finset.univ h y = areaAdditiveIndicator h y := by
  rw [surveyExpansionIndicator_def, surveyBestPredictor_univ_ones,
    censusBestPredictor_eq_areaMean, areaAdditiveIndicator_def]

/-- Design unbiasedness of `surveyExpansionIndicator` for `areaAdditiveIndicator` under
self-weighted inverse-inclusion-probability sampling (`w_{d·}' = N_d` `P_s'`-a.e.). -/
theorem integral_surveyExpansionIndicator_eq {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {S' : Ω' → Finset U}
    (h : ℝ → ℝ) (y : U → ℝ) (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (hπ : ∀ i : U, h (y i) ≠ 0 → 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') =
        (Fintype.card U : ℝ)) :
    ∫ ω', surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') h y ∂P_s' =
      areaAdditiveIndicator h y := by
  simp_rw [surveyExpansionIndicator_def, ← surveyEB_def]
  rw [integral_surveyEB_eq_censusEB (fun i ↦ h (y i)) hS' hπ hself, censusEB_def,
    censusBestPredictor_eq_areaMean, areaAdditiveIndicator_def]

private lemma slice_exp_sq_eq_var {Ω Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i : U, 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    (h : ℝ → ℝ) (y : U → Ω → ℝ) (ω : Ω) :
    (∫ ω', (surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω')
        h (fun i ↦ y i ω) - areaAdditiveIndicator h (fun i ↦ y i ω)) ^ 2 ∂P_s') =
      Var[fun ω' ↦ surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹)
        (S' ω') h (fun i ↦ y i ω); P_s'] := by
  have hmem : MemLp (fun ω' ↦ surveyExpansionIndicator
      (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') h (fun i ↦ y i ω)) 2 P_s' := by
    simpa only [surveyExpansionIndicator_def] using
      memLp_surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) hS' (fun i ↦ h (y i ω))
  rw [variance_eq_integral hmem.aemeasurable,
    integral_surveyExpansionIndicator_eq h (fun i ↦ y i ω) hS' (fun i _ ↦ hπ i) hself]

private lemma slice_cross_eq_cov_sub_var {Ω Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i : U, 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    (h : ℝ → ℝ) (y : U → Ω → ℝ) (unitEB : Ω → U → ℝ) (ω : Ω) :
    (∫ ω', (surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω) -
        surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω')
          h (fun i ↦ y i ω)) *
      (surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω')
          h (fun i ↦ y i ω) - areaAdditiveIndicator h (fun i ↦ y i ω)) ∂P_s') =
      cov[fun ω' ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω),
        fun ω' ↦ surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹)
          (S' ω') h (fun i ↦ y i ω); P_s'] -
      Var[fun ω' ↦ surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹)
        (S' ω') h (fun i ↦ y i ω); P_s'] := by
  let w : U → ℝ := fun i ↦ (inclusionProb P_s' S' i)⁻¹
  let X : Ω' → ℝ := fun ω' ↦ surveyEB w (S' ω') (unitEB ω)
  let Y : Ω' → ℝ := fun ω' ↦ surveyExpansionIndicator w (S' ω') h (fun i ↦ y i ω)
  let m : ℝ := areaAdditiveIndicator h (fun i ↦ y i ω)
  have hX : MemLp X 2 P_s' := by
    simpa only [X, surveyEB_def] using memLp_surveyBestPredictor w hS' (unitEB ω)
  have hY : MemLp Y 2 P_s' := by
    simpa only [Y, surveyExpansionIndicator_def] using
      memLp_surveyBestPredictor w hS' (fun i ↦ h (y i ω))
  have hm : ∫ ω', Y ω' ∂P_s' = m :=
    integral_surveyExpansionIndicator_eq h (fun i ↦ y i ω) hS' (fun i _ ↦ hπ i) hself
  have hXY : Integrable (fun ω' ↦ X ω' * Y ω') P_s' := hX.integrable_mul hY
  have hYY : Integrable (fun ω' ↦ Y ω' ^ 2) P_s' := hY.integrable_sq
  have hX1 : Integrable X P_s' := hX.integrable one_le_two
  have hY1 : Integrable Y P_s' := hY.integrable one_le_two
  have hmX : Integrable (fun ω' ↦ m * X ω') P_s' := hX1.const_mul m
  have hmY : Integrable (fun ω' ↦ m * Y ω') P_s' := hY1.const_mul m
  have h12 : Integrable (fun ω' ↦ X ω' * Y ω' - m * X ω') P_s' := hXY.sub hmX
  have h123 : Integrable (fun ω' ↦ (X ω' * Y ω' - m * X ω') - Y ω' ^ 2) P_s' := h12.sub hYY
  have hexp : ∀ ω', (X ω' - Y ω') * (Y ω' - m) =
      ((X ω' * Y ω' - m * X ω') - Y ω' ^ 2) + m * Y ω' := fun _ ↦ by ring
  change ∫ ω', (X ω' - Y ω') * (Y ω' - m) ∂P_s' = cov[X, Y; P_s'] - Var[Y; P_s']
  simp_rw [hexp]
  rw [integral_add h123 hmY, integral_sub h12 hYY, integral_sub hXY hmX,
    integral_const_mul, integral_const_mul, covariance_eq_sub hX hY, variance_eq_sub hY, hm]
  simp only [Pi.mul_apply, Pi.pow_apply]; ring

section Decomposition

private lemma memLp_prod_areaAdditiveIndicator {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype U]
    {P_y : Measure Ω} (P_s' : Measure Ω') [IsFiniteMeasure P_s']
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y) :
    MemLp (fun p : Ω × Ω' ↦ areaAdditiveIndicator h (fun i ↦ y i p.1)) 2 (P_y.prod P_s') := by
  have h1 : MemLp (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) 2 P_y := by
    have hfun : (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) =
        (Fintype.card U : ℝ)⁻¹ • ∑ i : U, fun ω ↦ h (y i ω) := by
      ext ω; simp [areaAdditiveIndicator_eq_inv_mul_sum]
    rw [hfun]; exact (memLp_finsetSum' Finset.univ fun i _ ↦ hy i).const_smul _
  exact h1.comp_fst P_s'

private lemma seb_diff_sq_integrable {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite U]
    {P_y : Measure Ω} {P_s' : Measure Ω'} [IsFiniteMeasure P_s']
    (w : U → ℝ) {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y)
    {unitEB : Ω → U → ℝ} (hEB : ∀ i : U, MemLp (fun ω ↦ unitEB ω i) 2 P_y) :
    Integrable (fun p : Ω × Ω' ↦
      (surveyEB w (S' p.2) (unitEB p.1) -
        surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) ^ 2) (P_y.prod P_s') := by
  have h1 : MemLp (fun p : Ω × Ω' ↦ surveyEB w (S' p.2) (unitEB p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyEB_def] using memLp_prod_surveyBestPredictor w hS' hEB
  have h2 : MemLp (fun p : Ω × Ω' ↦
      surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyExpansionIndicator_def] using memLp_prod_surveyBestPredictor w hS' hy
  exact (h1.sub h2).integrable_sq

variable {Ω Ω' U : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype U]
  {P_y : Measure Ω} {P_s' : Measure Ω'} [IsProbabilityMeasure P_s']

private lemma exp_diff_sq_integrable (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) {h : ℝ → ℝ} {y : U → Ω → ℝ}
    (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y) :
    Integrable (fun p : Ω × Ω' ↦
      (surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1) -
        areaAdditiveIndicator h (fun i ↦ y i p.1)) ^ 2) (P_y.prod P_s') := by
  have h2 : MemLp (fun p : Ω × Ω' ↦
      surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyExpansionIndicator_def] using memLp_prod_surveyBestPredictor w hS' hy
  exact (h2.sub (memLp_prod_areaAdditiveIndicator P_s' hy)).integrable_sq

private lemma seb_exp_cross_integrable (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) {h : ℝ → ℝ} {y : U → Ω → ℝ}
    (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y) {unitEB : Ω → U → ℝ}
    (hEB : ∀ i : U, MemLp (fun ω ↦ unitEB ω i) 2 P_y) :
    Integrable (fun p : Ω × Ω' ↦
      (surveyEB w (S' p.2) (unitEB p.1) -
        surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) *
      (surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1) -
        areaAdditiveIndicator h (fun i ↦ y i p.1))) (P_y.prod P_s') := by
  have h1 : MemLp (fun p : Ω × Ω' ↦ surveyEB w (S' p.2) (unitEB p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyEB_def] using memLp_prod_surveyBestPredictor w hS' hEB
  have h2 : MemLp (fun p : Ω × Ω' ↦
      surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyExpansionIndicator_def] using memLp_prod_surveyBestPredictor w hS' hy
  exact (h1.sub h2).integrable_mul (h2.sub (memLp_prod_areaAdditiveIndicator P_s' hy))

/-- Three-term square expansion of `totalPredMSE` for `surveyEB` around
`surveyExpansionIndicator`. -/
theorem surveyEB_totalMSE_decomp (w : U → ℝ) {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y)
    {unitEB : Ω → U → ℝ} (hEB : ∀ i : U, MemLp (fun ω ↦ unitEB ω i) 2 P_y) :
    totalPredMSE P_y P_s'
      (fun ω ω' ↦ surveyEB w (S' ω') (unitEB ω))
      (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) =
      (∫ p : Ω × Ω',
        (surveyEB w (S' p.2) (unitEB p.1) -
          surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) ^ 2 ∂(P_y.prod P_s')) +
      (∫ p : Ω × Ω',
        (surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1) -
          areaAdditiveIndicator h (fun i ↦ y i p.1)) ^ 2 ∂(P_y.prod P_s')) +
      2 * ∫ p : Ω × Ω',
        (surveyEB w (S' p.2) (unitEB p.1) -
          surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) *
        (surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1) -
          areaAdditiveIndicator h (fun i ↦ y i p.1)) ∂(P_y.prod P_s') := by
  have hi1 := seb_diff_sq_integrable (P_s' := P_s') w hS' hy hEB
  have hi2 := exp_diff_sq_integrable (P_s' := P_s') w hS' hy
  have hi3 := seb_exp_cross_integrable (P_s' := P_s') w hS' hy hEB
  let f1 : Ω × Ω' → ℝ := fun p ↦
    (surveyEB w (S' p.2) (unitEB p.1) -
      surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) ^ 2
  let f2 : Ω × Ω' → ℝ := fun p ↦
    (surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1) -
      areaAdditiveIndicator h (fun i ↦ y i p.1)) ^ 2
  let f3 : Ω × Ω' → ℝ := fun p ↦
    (surveyEB w (S' p.2) (unitEB p.1) -
      surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) *
    (surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1) -
      areaAdditiveIndicator h (fun i ↦ y i p.1))
  have h12 : Integrable (fun p ↦ f1 p + f2 p) (P_y.prod P_s') := hi1.add hi2
  have h2f3 : Integrable (fun p ↦ 2 * f3 p) (P_y.prod P_s') := hi3.const_mul 2
  have hpt : ∀ p : Ω × Ω',
      (surveyEB w (S' p.2) (unitEB p.1) - areaAdditiveIndicator h (fun i ↦ y i p.1)) ^ 2 =
      (f1 p + f2 p) + 2 * f3 p := fun p ↦ by dsimp only [f1, f2, f3]; ring
  rw [totalPredMSE_def]
  simp_rw [hpt]
  rw [integral_add h12 h2f3, integral_add hi1 hi2, integral_const_mul]

variable [IsProbabilityMeasure P_y]

/-- Under self-weighted inverse-inclusion-probability sampling (`w_{d·}' = N_d` `P_s'`-a.e.),
the expected squared expansion error `E_{(y, s')}[(δ_d' - δ_d)^2]` equals the model expectation
of the conditional design variance `E_y[Var_{s'}[δ_d' | y]]`. -/
theorem surveyExpansionIndicator_sq_error_eq {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i : U, 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y) :
    ∫ p : Ω × Ω',
      (surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' p.2)
          h (fun i ↦ y i p.1) - areaAdditiveIndicator h (fun i ↦ y i p.1)) ^ 2
        ∂(P_y.prod P_s') =
      ∫ ω, Var[fun ω' ↦ surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹)
        (S' ω') h (fun i ↦ y i ω); P_s'] ∂P_y := by
  have hint := exp_diff_sq_integrable (P_s' := P_s')
    (fun i ↦ (inclusionProb P_s' S' i)⁻¹) hS' hy
  rw [integral_prod _ hint]
  exact integral_congr_ae (.of_forall (slice_exp_sq_eq_var hS' hπ hself h y))

/-- Under self-weighted inverse-inclusion-probability sampling (`w_{d·}' = N_d` `P_s'`-a.e.),
the cross-product expectation `E_{(y, s')}[(δ_hat_d^{SEB} - δ_d') * (δ_d' - δ_d)]` equals
`E_y[cov_{s'}[δ_hat_d^{SEB}, δ_d' | y] - Var_{s'}[δ_d' | y]]`. -/
theorem surveyEB_cross_term_eq {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i : U, 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y)
    {unitEB : Ω → U → ℝ} (hEB : ∀ i : U, MemLp (fun ω ↦ unitEB ω i) 2 P_y) :
    ∫ p : Ω × Ω',
      (surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' p.2) (unitEB p.1) -
        surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' p.2)
          h (fun i ↦ y i p.1)) *
      (surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' p.2)
          h (fun i ↦ y i p.1) - areaAdditiveIndicator h (fun i ↦ y i p.1)) ∂(P_y.prod P_s') =
      ∫ ω,
        (cov[fun ω' ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω),
          fun ω' ↦ surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹)
            (S' ω') h (fun i ↦ y i ω); P_s'] -
        Var[fun ω' ↦ surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹)
          (S' ω') h (fun i ↦ y i ω); P_s']) ∂P_y := by
  have hint := seb_exp_cross_integrable (P_s' := P_s')
    (fun i ↦ (inclusionProb P_s' S' i)⁻¹) hS' hy hEB
  rw [integral_prod _ hint]
  exact integral_congr_ae (.of_forall (slice_cross_eq_cov_sub_var hS' hπ hself h y unitEB))

/-- Total MSE decomposition of the Survey Empirical Best predictor `surveyEB` under
self-weighted inverse-inclusion-probability sampling (`w_{d·}' = N_d` `P_s'`-a.e.):
`totalPredMSE = E_{s'}[E_y[(δ_hat_d^{SEB} - δ_d')^2 | s']] + E_y[2 cov_{s'} - Var_{s'}]`. -/
theorem surveyEB_totalMSE_eq {S' : Ω' → Finset U}
    (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i : U, 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y)
    {unitEB : Ω → U → ℝ} (hEB : ∀ i : U, MemLp (fun ω ↦ unitEB ω i) 2 P_y) :
    totalPredMSE P_y P_s'
      (fun ω ω' ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω))
      (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) =
      (∫ ω',
        (∫ ω,
          (surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω) -
            surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω')
              h (fun i ↦ y i ω)) ^ 2 ∂P_y) ∂P_s') +
      ∫ ω,
        (2 * cov[fun ω' ↦
            surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω),
          fun ω' ↦
            surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω')
              h (fun i ↦ y i ω); P_s'] -
          Var[fun ω' ↦
            surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω')
              h (fun i ↦ y i ω); P_s']) ∂P_y := by
  let w : U → ℝ := fun i ↦ (inclusionProb P_s' S' i)⁻¹
  have hi1 := seb_diff_sq_integrable (P_s' := P_s') w hS' hy hEB
  have hi2 := exp_diff_sq_integrable (P_s' := P_s') w hS' hy
  have hi3 := seb_exp_cross_integrable (P_s' := P_s') w hS' hy hEB
  have hV_int : Integrable (fun ω ↦
      Var[fun ω' ↦ surveyExpansionIndicator w (S' ω') h (fun i ↦ y i ω); P_s']) P_y :=
    hi2.integral_prod_left.congr (.of_forall (slice_exp_sq_eq_var hS' hπ hself h y))
  have hCV_int : Integrable (fun ω ↦
      cov[fun ω' ↦ surveyEB w (S' ω') (unitEB ω),
        fun ω' ↦ surveyExpansionIndicator w (S' ω') h (fun i ↦ y i ω); P_s'] -
      Var[fun ω' ↦ surveyExpansionIndicator w (S' ω') h (fun i ↦ y i ω); P_s']) P_y :=
    hi3.integral_prod_left.congr (.of_forall (slice_cross_eq_cov_sub_var hS' hπ hself h y unitEB))
  rw [surveyEB_totalMSE_decomp w hS' hy hEB, integral_prod_symm _ hi1,
    surveyExpansionIndicator_sq_error_eq hS' hπ hself hy,
    surveyEB_cross_term_eq hS' hπ hself hy hEB, add_assoc]
  congr 1
  rw [← integral_const_mul, ← integral_add hV_int (hCV_int.const_mul 2)]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

end Decomposition

/-- Conditional expectation on `P_y.prod P_s'` with respect to the σ-algebra generated by the
second coordinate `Prod.snd` agrees almost everywhere with integrating out the first coordinate
against `P_y`. -/
theorem condExp_snd_prod_ae_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P_y : Measure[mΩ] Ω} [IsProbabilityMeasure P_y]
    {P_s' : Measure[mΩ'] Ω'} [IsProbabilityMeasure P_s']
    {F : Ω × Ω' → ℝ} (hF : Integrable F (P_y.prod P_s')) :
    (P_y.prod P_s')[F | MeasurableSpace.comap Prod.snd mΩ'] =ᵐ[P_y.prod P_s']
      fun p ↦ ∫ ω, F (ω, p.2) ∂P_y := by
  have hm₂ : MeasurableSpace.comap (@Prod.snd Ω Ω') mΩ' ≤ Prod.instMeasurableSpace :=
    measurable_snd.comap_le
  have htrim : IsFiniteMeasure ((P_y.prod P_s').trim hm₂) := isFiniteMeasure_trim hm₂
  have hg_int : Integrable (fun ω' ↦ ∫ ω, F (ω, ω') ∂P_y) P_s' := hF.integral_prod_right
  have hg_prod : Integrable (fun p : Ω × Ω' ↦ ∫ ω, F (ω, p.2) ∂P_y) (P_y.prod P_s') :=
    hg_int.comp_snd P_y
  have hg_sm : AEStronglyMeasurable[MeasurableSpace.comap (@Prod.snd Ω Ω') mΩ']
      (fun p : Ω × Ω' ↦ ∫ ω, F (ω, p.2) ∂P_y) (P_y.prod P_s') := by
    let g₀ : Ω' → ℝ := hg_int.aestronglyMeasurable.mk _
    refine ⟨fun p ↦ g₀ p.2, hg_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (Measurable.of_comap_le le_rfl),
      (measurePreserving_snd (μ := P_y) (ν := P_s')).quasiMeasurePreserving.ae_eq_comp
        hg_int.aestronglyMeasurable.ae_eq_mk⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₂ hF
    (fun s _ _ ↦ hg_prod.integrableOn) (fun s hs _ ↦ ?_) hg_sm
  rcases hs with ⟨B, _hB, rfl⟩
  have hpre : (Prod.snd ⁻¹' B : Set (Ω × Ω')) = (Set.univ : Set Ω) ×ˢ B := by ext p; simp
  have hmeas : (P_y.prod P_s').restrict ((Set.univ : Set Ω) ×ˢ B) = P_y.prod (P_s'.restrict B) :=
    by rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hg_on : Integrable (fun p : Ω × Ω' ↦ ∫ ω, F (ω, p.2) ∂P_y)
      (P_y.prod (P_s'.restrict B)) := by rw [← hmeas]; exact hg_prod.integrableOn
  have hF_on : Integrable F (P_y.prod (P_s'.restrict B)) := by
    rw [← hmeas]; exact hF.integrableOn
  rw [hpre, hmeas, integral_prod_symm _ hg_on, integral_prod_symm _ hF_on]
  refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
  dsimp only
  rw [integral_const, probReal_univ, one_smul]

end SurveyEBTotalMSE

/-! ### 5. Uniform subset self-weighting and concrete joint non-vacuity witness -/

section JointNonVacuityWitness

/-- Under uniform without-replacement `q`-subset sampling (`1 ≤ q ≤ Fintype.card U`), the total
inverse-inclusion-probability weight equals `Fintype.card U` almost everywhere. -/
theorem ae_surveyWeightsTotal_uniformSubsetMeasure {U : Type*} [Fintype U] {q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ Fintype.card U) :
    ∀ᵐ S ∂(uniformSubsetMeasure U q),
      surveyWeightsTotal (fun i ↦ (inclusionProb (uniformSubsetMeasure U q) id i)⁻¹) S =
        (Fintype.card U : ℝ) := by
  classical
  have hmem : ∀ᵐ S ∂(uniformSubsetMeasure U q),
      S ∈ (Finset.univ : Finset U).powersetCard q := by
    rw [ae_iff, uniformSubsetMeasure_def]
    have hset : {S : Finset U | S ∉ (Finset.univ : Finset U).powersetCard q} =
        (((Finset.univ : Finset U).powersetCard q)ᶜ : Finset (Finset U)) := by ext S; simp
    rw [hset, uniformOn_apply_finset]; simp
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [hmem] with S hS
  rw [surveyWeightsTotal_def]
  have hterm : ∀ i ∈ S, (inclusionProb (uniformSubsetMeasure U q) id i)⁻¹ =
      (Fintype.card U : ℝ) / (q : ℝ) := fun i _ ↦ by
    rw [inclusionProb_uniformSubsetMeasure hq1 hqN i, inv_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, (Finset.mem_powersetCard.mp hS).2,
    nsmul_eq_mul, mul_div_cancel₀ _ hq_ne]

/-- Concrete intended-domain joint non-vacuity witness on `nerProductMeasure 3 1 2` and
`uniformSubsetMeasure (Fin 3) 2` (`N_d = 3`, `n_d = 1`, `n_d' = 2`, `σ_u^2 = 1`, `σ_e^2 = 2`),
instantiating the bias and MSE decompositions for Census Best, outdated-census Census Best,
Survey Best, and Survey Empirical Best simultaneously with strictly non-degenerate values
`8 / 9 < 19 / 18 < 17 / 9`. -/
theorem exists_joint_ner_srs_mse_witness :
    let P_y := nerProductMeasure 3 1 2
    let P_s' := uniformSubsetMeasure (Fin 3) 2
    let w : Fin 3 → ℝ := fun i ↦ (inclusionProb P_s' id i)⁻¹
    ∃ (x x_old : Fin 3 → Fin 1 → ℝ) (β : Fin 1 → ℝ) (s : Finset (Fin 3))
      (u : ℝ × (Fin 3 → ℝ) → ℝ) (e y : Fin 3 → ℝ × (Fin 3 → ℝ) → ℝ)
      (unitEB : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsAreaNERModel P_y x β 1 2 u e y ∧ IsAreaSample s ∧ IsProbabilityMeasure P_s' ∧
      (∀ i : Fin 3, 0 < inclusionProb P_s' id i) ∧
      (∀ᵐ S ∂P_s', surveyWeightsTotal w S = 3) ∧
      modelPredMSE P_y
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) = 8 / 9 ∧
      modelPredBias P_y
        (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) = -1 ∧
      modelPredMSE P_y
        (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) = 17 / 9 ∧
      totalPredBias P_y P_s'
        (fun ω S ↦ sbMeanPredictor (hajekCovariateMean w S x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) = 0 ∧
      totalPredMSE P_y P_s'
        (fun ω S ↦ sbMeanPredictor (hajekCovariateMean w S x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) = 19 / 18 ∧
      totalPredMSE P_y P_s' (fun ω S ↦ surveyEB w S (unitEB ω))
        (fun ω ↦ areaAdditiveIndicator id (fun i ↦ y i ω)) =
        (∫ S, (∫ ω, (surveyEB w S (unitEB ω) -
            surveyExpansionIndicator w S id (fun i ↦ y i ω)) ^ 2 ∂P_y) ∂P_s') +
        ∫ ω, (2 * cov[fun S ↦ surveyEB w S (unitEB ω),
            fun S ↦ surveyExpansionIndicator w S id (fun i ↦ y i ω); P_s'] -
          Var[fun S ↦ surveyExpansionIndicator w S id (fun i ↦ y i ω); P_s']) ∂P_y := by
  let P_y := nerProductMeasure 3 1 2
  let P_s' := uniformSubsetMeasure (Fin 3) 2
  let w : Fin 3 → ℝ := fun i ↦ (inclusionProb P_s' id i)⁻¹
  let x : Fin 3 → Fin 1 → ℝ := fun i _ ↦ (i : ℝ) + 1
  let x_old : Fin 3 → Fin 1 → ℝ := fun i _ ↦ (i : ℝ)
  let β : Fin 1 → ℝ := fun _ ↦ 1
  let s : Finset (Fin 3) := {0}
  let u : ℝ × (Fin 3 → ℝ) → ℝ := fun ω ↦ ω.1
  let e : Fin 3 → ℝ × (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω.2 i
  let y : Fin 3 → ℝ × (Fin 3 → ℝ) → ℝ := fun i ω ↦ x i ⬝ᵥ β + ω.1 + ω.2 i
  let γ := nerShrinkage 1 2 s.card
  let unitEB : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun ω i ↦
    nerUnitMeanPred (x i) (sampleCovariateMean s x) (sampleMean s (fun k ↦ y k ω)) β γ
  have hNER : IsAreaNERModel P_y x β 1 2 u e y :=
    isAreaNERModel_nerProductMeasure x β (by norm_num) (by norm_num)
  have : IsProbabilityMeasure P_y := hNER.isProbabilityMeasure
  have hs : IsAreaSample s := by rw [isAreaSample_iff]; simp [s]
  have hprob_s' : IsProbabilityMeasure P_s' :=
    isProbabilityMeasure_uniformSubsetMeasure (U := Fin 3) (q := 2) (by simp)
  have hS' : ∀ i : Fin 3, MeasurableSet {S : Finset (Fin 3) | i ∈ id S} :=
    fun _ ↦ (Set.toFinite _).measurableSet
  have hπ : ∀ i : Fin 3, 0 < inclusionProb P_s' id i := fun i ↦ by
    have hv : inclusionProb P_s' id i = 2 / 3 := by
      simpa [P_s'] using inclusionProb_uniformSubsetMeasure (U := Fin 3) (q := 2)
        (by norm_num) (by simp) i
    rw [hv]; norm_num
  have hself : ∀ᵐ S ∂P_s', surveyWeightsTotal w S = (Fintype.card (Fin 3) : ℝ) :=
    ae_surveyWeightsTotal_uniformSubsetMeasure (U := Fin 3) (q := 2) (by norm_num) (by simp)
  have hdrift : areaCovariateMean (censusDriftVec x x_old) ⬝ᵥ β = 1 := by
    simp [dotProduct, areaCovariateMean_apply, areaMean_eq_inv_mul_sum, x, x_old, β]
  have hcb_mse : modelPredMSE P_y
      (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ) (fun ω ↦ areaMean (fun i ↦ y i ω)) = 8 / 9 := by
    rw [cbMeanPredictor_mse_eq hNER hs]
    simp only [nerShrinkage_def, s, Finset.card_singleton, Fintype.card_fin]; norm_num
  have hcbo_bias : modelPredBias P_y
      (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ) (fun ω ↦ areaMean (fun i ↦ y i ω)) = -1 := by
    rw [cboMeanPredictor_bias_eq hNER x_old hs, hdrift]
  have hcbo_mse : modelPredMSE P_y
      (fun ω ↦ cboMeanPredictor (areaCovariateMean x_old) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β γ) (fun ω ↦ areaMean (fun i ↦ y i ω)) = 17 / 9 := by
    rw [cboMeanPredictor_mse_eq hNER x_old hs, hcb_mse, hdrift]; norm_num
  have hquad_val : β ⬝ᵥ (designCovariateMSEMatrix P_s' w id x *ᵥ β) = 1 / 6 := by
    rw [dotProduct_designCovariateMSEMatrix_mulVec w hS' x β]
    dsimp only [id]
    have hx_bar : areaCovariateMean x 0 = 2 := by
      rw [areaCovariateMean_apply, areaMean_eq_inv_mul_sum, Fin.sum_univ_three]
      simp [x]; norm_num
    have heq_var : ∫ S, ((hajekCovariateMean w S x - areaCovariateMean x) ⬝ᵥ β) ^ 2 ∂P_s' =
        (9 : ℝ)⁻¹ * Var[horvitzThompsonEst P_s' id (fun i ↦ x i 0); P_s'] := by
      have hint_var := variance_eq_integral (μ := P_s')
        ((measurable_horvitzThompsonEst (μ := P_s') hS' (fun i ↦ x i 0)).aemeasurable (μ := P_s'))
      have hht_mean : ∫ S, horvitzThompsonEst P_s' id (fun i : Fin 3 ↦ x i 0) S ∂P_s' = 6 := by
        rw [integral_horvitzThompsonEst hS' (fun i _ ↦ hπ i), Fin.sum_univ_three]
        simp [x]; norm_num
      rw [hint_var, hht_mean, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hself] with S hS
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hS
      have h1 := surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div
        P_s' id (fun i ↦ x i 0) S (by simpa using hS)
      simp only [Fintype.card_fin, Nat.cast_ofNat, id_eq] at h1
      simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, hajekCovariateMean_apply, β,
        mul_one, hx_bar]
      change (surveyBestPredictor (fun i ↦ (inclusionProb P_s' id i)⁻¹) S
        (fun i ↦ x i 0) - 2) ^ 2 = _
      rw [h1]; ring
    rw [heq_var, variance_horvitzThompsonEst_uniformSubsetMeasure (U := Fin 3) (q := 2)
      (by simp) (by norm_num) (by simp) (fun i ↦ x i 0)]
    simp [Fin.sum_univ_three, x]; norm_num
  have hsb_mse : totalPredMSE P_y P_s'
      (fun ω S ↦ sbMeanPredictor (hajekCovariateMean w S x) (sampleCovariateMean s x)
        (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
      (fun ω ↦ areaMean (fun i ↦ y i ω)) = 19 / 18 := by
    have h := sbMeanPredictor_totalMSE_eq (P_s' := P_s') (S' := id) hNER hs w hS'
    dsimp only [id] at h
    have hcb' : modelPredMSE P_y
        (fun ω ↦ cbMeanPredictor (areaCovariateMean x) (sampleCovariateMean s x)
          (sampleMean s (fun i ↦ y i ω)) β (nerShrinkage 1 2 s.card))
        (fun ω ↦ areaMean (fun i ↦ y i ω)) = 8 / 9 := hcb_mse
    rw [h, hcb', hquad_val]; norm_num
  have hEB_mem : ∀ i : Fin 3, MemLp (fun ω ↦ unitEB ω i) 2 P_y := fun i ↦ by
    have hsm : MemLp (fun ω ↦ sampleMean s (fun k ↦ y k ω)) 2 P_y := by
      have hf : (fun ω ↦ sampleMean s (fun k ↦ y k ω)) = (s.card : ℝ)⁻¹ • ∑ k ∈ s, y k := by
        ext ω; simp [sampleMean_def]
      rw [hf]; exact (memLp_finsetSum' s fun k _ ↦ hNER.y_memLp k).const_smul _
    have heq : (fun ω ↦ unitEB ω i) =
        fun ω ↦ x i ⬝ᵥ β + γ * (sampleMean s (fun k ↦ y k ω) - sampleCovariateMean s x ⬝ᵥ β) :=
      funext fun _ ↦ nerUnitMeanPred_def _ _ _ _ _
    rw [heq]; exact (memLp_const _).add ((hsm.sub (memLp_const _)).const_smul γ)
  exact ⟨x, x_old, β, s, u, e, y, unitEB, hNER, hs, hprob_s', hπ, by simpa using hself,
    hcb_mse, hcbo_bias, hcbo_mse,
    sbMeanPredictor_totalBias_eq_zero_of_selfWeighted hNER hs hS' (fun i _ _ ↦ hπ i) hself,
    hsb_mse, surveyEB_totalMSE_eq (P_y := P_y) (P_s' := P_s') (S' := id)
      hS' hπ hself (h := id) hNER.y_memLp hEB_mem⟩

end JointNonVacuityWitness

end Papers.arxiv_2510_10812
