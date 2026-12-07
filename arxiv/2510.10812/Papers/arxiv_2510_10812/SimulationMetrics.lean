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

public import Papers.arxiv_2510_10812.Model

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Direct Estimators, Simulation Metrics, and Multi-Area Model Witnesses

Formalization of the direct survey estimator, outdated-census multiplicative perturbation, and
Monte Carlo simulation performance metrics (Section 6), together with concrete multi-area
probability-space witnesses inhabiting `IsNERModel`, `IsTwoLevelModel`, and `IsLogisticGLMM`
(Section 2) of William Acero, Isabel Molina, and J. Miguel Marín,
*"Small Area Estimation of General Indicators in Off-Census Years"* (`arXiv:2510.10812v2`),
under standard Lean axioms.

## Main declarations

* Direct survey expansion estimator (`directEstimator`, `integral_directEstimator_eq_indicator`).
* Outdated-census multiplicative scaling (`outdatedCovariateVal`, `outdatedCovariateVec`,
  `sub_outdatedCovariateVal_true`, `sub_outdatedCovariateVal_false`,
  `cboMeanPredictor_outdatedCovariateVec_zero`,
  `cboMeanPredictor_sub_cbMeanPredictor_outdated_true`,
  `cboMeanPredictor_sub_cbMeanPredictor_outdated_false`).
* Monte Carlo relative bias and relative RMSE metrics (`mcRelativeBias`, `mcRelativeRMSE`,
  `areaMeanARB`, `areaMeanRRMSE`, `abs_mcRelativeBias_le_mcRelativeRMSE`,
  `areaMeanARB_le_areaMeanRRMSE`).
* Multi-area two-level, NER, and logistic GLMM probability-space constructions and non-vacuity
  witnesses (`multiAreaNERMeasure`, `isNERModel_multiAreaNERMeasure`,
  `isTwoLevelModel_multiAreaNERMeasure`, `multiAreaLogisticMeasure`,
  `isLogisticGLMM_multiAreaLogisticMeasure`).

## Source correspondence

Source file: `Survey_Methodology.tex` (`arXiv:2510.10812v2`).

* Section 2 (`\label{sec:model}`,
  lines 197–214): `multiAreaNERMeasure`, `isNERModel_multiAreaNERMeasure`,
  `isTwoLevelModel_multiAreaNERMeasure`, `multiAreaLogisticMeasure`,
  `isLogisticGLMM_multiAreaLogisticMeasure`.
* Section 6 (`\label{sec:simStudiesPoverty}`, lines 560–589): `directEstimator`,
  `integral_directEstimator_eq_indicator`, `outdatedCovariateVal`, `outdatedCovariateVec`,
  `sub_outdatedCovariateVal_true`, `sub_outdatedCovariateVal_false`,
  `cboMeanPredictor_outdatedCovariateVec_zero`,
  `cboMeanPredictor_sub_cbMeanPredictor_outdated_true`,
  `cboMeanPredictor_sub_cbMeanPredictor_outdated_false`, `mcRelativeBias`, `mcRelativeRMSE`,
  `areaMeanARB`, `areaMeanRRMSE`, `abs_mcRelativeBias_le_mcRelativeRMSE`,
  `areaMeanARB_le_areaMeanRRMSE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10812

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-! ### 1. Direct estimator, outdated-census scaling, and simulation metrics -/

section SimulationMetrics

/-- Direct design-based Hájek estimator `(w_{d·})⁻¹ ∑_{i ∈ s_d} w_{di} h(y_{di})` of an additive
area indicator from primary survey sample `s`. -/
noncomputable def directEstimator {U : Type*} (w : U → ℝ) (s : Finset U)
    (h : ℝ → ℝ) (y : U → ℝ) : ℝ :=
  surveyBestPredictor w s (fun i ↦ h (y i))

/-- Definitional unfolding of `directEstimator`. -/
theorem directEstimator_def {U : Type*} (w : U → ℝ) (s : Finset U)
    (h : ℝ → ℝ) (y : U → ℝ) :
    directEstimator w s h y = surveyBestPredictor w s (fun i ↦ h (y i)) := by rfl

/-- Design unbiasedness of `directEstimator` for `areaAdditiveIndicator h y` under self-weighted
inverse-inclusion primary sampling (`w_{d·} = N_d` `P_s`-a.e.). -/
theorem integral_directEstimator_eq_indicator {Ω_s U : Type*} [MeasurableSpace Ω_s] [Fintype U]
    {P_s : Measure Ω_s} [IsProbabilityMeasure P_s] {S : Ω_s → Finset U}
    (h : ℝ → ℝ) (y : U → ℝ) (hS : ∀ i : U, MeasurableSet {ω | i ∈ S ω})
    (hπ : ∀ i : U, h (y i) ≠ 0 → 0 < inclusionProb P_s S i)
    (hself : ∀ᵐ ω ∂P_s,
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s S i)⁻¹) (S ω) = (Fintype.card U : ℝ)) :
    ∫ ω, directEstimator (fun i ↦ (inclusionProb P_s S i)⁻¹) (S ω) h y ∂P_s =
      areaAdditiveIndicator h y := by
  simp_rw [directEstimator_def, ← surveyEB_def]
  rw [integral_surveyEB_eq_censusEB (fun i ↦ h (y i)) hS hπ hself, censusEB_def,
    censusBestPredictor_eq_areaMean, areaAdditiveIndicator_def]

/-- Outdated-census multiplicative covariate perturbation: scales `xVal` by `1 - lam` when
`decrease = true` and by `1 + lam` when `decrease = false`. -/
def outdatedCovariateVal (lam : ℝ) (decrease : Bool) (xVal : ℝ) : ℝ :=
  if decrease then xVal * (1 - lam) else xVal * (1 + lam)

/-- Definitional unfolding of `outdatedCovariateVal`. -/
theorem outdatedCovariateVal_def (lam : ℝ) (decrease : Bool) (xVal : ℝ) :
    outdatedCovariateVal lam decrease xVal =
      if decrease then xVal * (1 - lam) else xVal * (1 + lam) := by rfl

/-- Decreasing branch of `outdatedCovariateVal`. -/
@[simp, grind =]
theorem outdatedCovariateVal_true (lam xVal : ℝ) :
    outdatedCovariateVal lam true xVal = xVal * (1 - lam) := by rfl

/-- Increasing branch of `outdatedCovariateVal`. -/
@[simp, grind =]
theorem outdatedCovariateVal_false (lam xVal : ℝ) :
    outdatedCovariateVal lam false xVal = xVal * (1 + lam) := by rfl

/-- At `lam = 0`, `outdatedCovariateVal` leaves `xVal` unchanged. -/
@[simp, grind =]
theorem outdatedCovariateVal_zero_lam (decrease : Bool) (xVal : ℝ) :
    outdatedCovariateVal 0 decrease xVal = xVal := by
  cases decrease <;> simp [outdatedCovariateVal_def]

/-- Exact covariate drift on the decreasing branch: `xVal - xVal * (1 - lam) = lam * xVal`. -/
theorem sub_outdatedCovariateVal_true (lam xVal : ℝ) :
    xVal - outdatedCovariateVal lam true xVal = lam * xVal := by
  rw [outdatedCovariateVal_true]; ring

/-- Exact covariate drift on the increasing branch: `xVal - xVal * (1 + lam) = -lam * xVal`. -/
theorem sub_outdatedCovariateVal_false (lam xVal : ℝ) :
    xVal - outdatedCovariateVal lam false xVal = -lam * xVal := by
  rw [outdatedCovariateVal_false]; ring

/-- Absolute drift magnitude `|xVal - outdatedCovariateVal lam decrease xVal| = |lam| * |xVal|`. -/
theorem abs_sub_outdatedCovariateVal (lam : ℝ) (decrease : Bool) (xVal : ℝ) :
    |xVal - outdatedCovariateVal lam decrease xVal| = |lam| * |xVal| := by
  cases decrease
  · rw [sub_outdatedCovariateVal_false, neg_mul, abs_neg, abs_mul]
  · rw [sub_outdatedCovariateVal_true, abs_mul]

/-- Coordinatewise outdated-census covariate table obtained from `outdatedCovariateVal`. -/
def outdatedCovariateVec {U : Type*} {p : ℕ} (lam : ℝ) (decrease : Bool)
    (x : U → Fin p → ℝ) (i : U) (q : Fin p) : ℝ :=
  outdatedCovariateVal lam decrease (x i q)

/-- Definitional unfolding of `outdatedCovariateVec`. -/
theorem outdatedCovariateVec_def {U : Type*} {p : ℕ} (lam : ℝ) (decrease : Bool)
    (x : U → Fin p → ℝ) (i : U) (q : Fin p) :
    outdatedCovariateVec lam decrease x i q = outdatedCovariateVal lam decrease (x i q) := by rfl

/-- At `lam = 0`, `outdatedCovariateVec` reproduces `x`. -/
@[simp, grind =]
theorem outdatedCovariateVec_zero_lam {U : Type*} {p : ℕ} (decrease : Bool) (x : U → Fin p → ℝ) :
    outdatedCovariateVec 0 decrease x = x := by ext i q; simp [outdatedCovariateVec_def]

/-- At `lam = 0`, `censusDriftVec x (outdatedCovariateVec 0 decrease x)` vanishes. -/
theorem censusDriftVec_outdatedCovariateVec_zero {U : Type*} {p : ℕ} (decrease : Bool)
    (x : U → Fin p → ℝ) : censusDriftVec x (outdatedCovariateVec 0 decrease x) = 0 := by
  ext i q; simp

/-- At `lam = 0`, `cboMeanPredictor` evaluated on `outdatedCovariateVec` coincides with
`cbMeanPredictor`. -/
theorem cboMeanPredictor_outdatedCovariateVec_zero {U : Type*} [Fintype U] {p : ℕ}
    (decrease : Bool) (x : U → Fin p → ℝ) (xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    cboMeanPredictor (areaCovariateMean (outdatedCovariateVec 0 decrease x)) xBarS yBarS β γ =
      cbMeanPredictor (areaCovariateMean x) xBarS yBarS β γ := by
  rw [outdatedCovariateVec_zero_lam, cboMeanPredictor_def, cbMeanPredictor_def]

/-- Exact linear predictor shift induced by `outdatedCovariateVec lam true x`:
`cboMeanPredictor - cbMeanPredictor = -lam * (areaCovariateMean x ⬝ᵥ β)`. -/
theorem cboMeanPredictor_sub_cbMeanPredictor_outdated_true {U : Type*} [Fintype U] {p : ℕ}
    (lam : ℝ) (x : U → Fin p → ℝ) (xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    cboMeanPredictor (areaCovariateMean (outdatedCovariateVec lam true x)) xBarS yBarS β γ -
        cbMeanPredictor (areaCovariateMean x) xBarS yBarS β γ =
      -lam * (areaCovariateMean x ⬝ᵥ β) := by
  rw [cboMeanPredictor_sub_cbMeanPredictor x (outdatedCovariateVec lam true x)]
  have hdrift : censusDriftVec x (outdatedCovariateVec lam true x) = fun i ↦ lam • x i := by
    ext i q
    rw [censusDriftVec_apply, outdatedCovariateVec_def, sub_outdatedCovariateVal_true,
      Pi.smul_apply, smul_eq_mul]
  have hmean : areaCovariateMean (fun i ↦ lam • x i) = lam • areaCovariateMean x := by
    ext q; simp only [areaCovariateMean_apply, Pi.smul_apply, smul_eq_mul]
    exact areaMean_smul lam (fun i ↦ x i q)
  rw [hdrift, hmean, smul_dotProduct, smul_eq_mul, neg_mul]

/-- Exact linear predictor shift induced by `outdatedCovariateVec lam false x`:
`cboMeanPredictor - cbMeanPredictor = lam * (areaCovariateMean x ⬝ᵥ β)`. -/
theorem cboMeanPredictor_sub_cbMeanPredictor_outdated_false {U : Type*} [Fintype U] {p : ℕ}
    (lam : ℝ) (x : U → Fin p → ℝ) (xBarS : Fin p → ℝ) (yBarS : ℝ)
    (β : Fin p → ℝ) (γ : ℝ) :
    cboMeanPredictor (areaCovariateMean (outdatedCovariateVec lam false x)) xBarS yBarS β γ -
        cbMeanPredictor (areaCovariateMean x) xBarS yBarS β γ =
      lam * (areaCovariateMean x ⬝ᵥ β) := by
  rw [cboMeanPredictor_sub_cbMeanPredictor x (outdatedCovariateVec lam false x)]
  have hdrift : censusDriftVec x (outdatedCovariateVec lam false x) = fun i ↦ (-lam) • x i := by
    ext i q
    rw [censusDriftVec_apply, outdatedCovariateVec_def, sub_outdatedCovariateVal_false,
      Pi.smul_apply, smul_eq_mul]
  have hmean : areaCovariateMean (fun i ↦ (-lam) • x i) = (-lam) • areaCovariateMean x := by
    ext q; simp only [areaCovariateMean_apply, Pi.smul_apply, smul_eq_mul]
    exact areaMean_smul (-lam) (fun i ↦ x i q)
  rw [hdrift, hmean, smul_dotProduct, smul_eq_mul, neg_mul, neg_neg]

/-- Monte Carlo relative bias `(L⁻¹ ∑ (est ℓ - trueVal ℓ)) / (L⁻¹ ∑ trueVal ℓ)`. -/
noncomputable def mcRelativeBias (L : ℕ) (est trueVal : Fin L → ℝ) : ℝ :=
  ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, (est ℓ - trueVal ℓ)) / ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal ℓ)

/-- Definitional unfolding of `mcRelativeBias`. -/
theorem mcRelativeBias_def (L : ℕ) (est trueVal : Fin L → ℝ) :
    mcRelativeBias L est trueVal =
      ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, (est ℓ - trueVal ℓ)) /
        ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal ℓ) := by rfl

/-- `mcRelativeBias` vanishes when `est = trueVal`. -/
@[simp, grind =]
theorem mcRelativeBias_self (L : ℕ) (trueVal : Fin L → ℝ) :
    mcRelativeBias L trueVal trueVal = 0 := by simp [mcRelativeBias_def]

/-- Monte Carlo relative root mean squared error
`√(L⁻¹ ∑ (est ℓ - trueVal ℓ)^2) / (L⁻¹ ∑ trueVal ℓ)`. -/
noncomputable def mcRelativeRMSE (L : ℕ) (est trueVal : Fin L → ℝ) : ℝ :=
  Real.sqrt ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, (est ℓ - trueVal ℓ) ^ 2) /
    ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal ℓ)

/-- Definitional unfolding of `mcRelativeRMSE`. -/
theorem mcRelativeRMSE_def (L : ℕ) (est trueVal : Fin L → ℝ) :
    mcRelativeRMSE L est trueVal =
      Real.sqrt ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, (est ℓ - trueVal ℓ) ^ 2) /
        ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal ℓ) := by rfl

/-- `mcRelativeRMSE` vanishes when `est = trueVal`. -/
@[simp, grind =]
theorem mcRelativeRMSE_self (L : ℕ) (trueVal : Fin L → ℝ) :
    mcRelativeRMSE L trueVal trueVal = 0 := by simp [mcRelativeRMSE_def]

/-- `mcRelativeRMSE` is nonnegative whenever the Monte Carlo mean true indicator is nonnegative. -/
theorem mcRelativeRMSE_nonneg {L : ℕ} (est : Fin L → ℝ) {trueVal : Fin L → ℝ}
    (hmean : 0 ≤ (L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal ℓ) :
    0 ≤ mcRelativeRMSE L est trueVal := by
  rw [mcRelativeRMSE_def]; exact div_nonneg (Real.sqrt_nonneg _) hmean

/-- Area-averaged absolute relative bias `D⁻¹ ∑ d, |mcRelativeBias L (est d) (trueVal d)|`. -/
noncomputable def areaMeanARB (D L : ℕ) (est trueVal : Fin D → Fin L → ℝ) : ℝ :=
  (D : ℝ)⁻¹ * ∑ d : Fin D, |mcRelativeBias L (est d) (trueVal d)|

/-- Definitional unfolding of `areaMeanARB`. -/
theorem areaMeanARB_def (D L : ℕ) (est trueVal : Fin D → Fin L → ℝ) :
    areaMeanARB D L est trueVal =
      (D : ℝ)⁻¹ * ∑ d : Fin D, |mcRelativeBias L (est d) (trueVal d)| := by rfl

/-- `areaMeanARB` vanishes when `est = trueVal`. -/
@[simp, grind =]
theorem areaMeanARB_self (D L : ℕ) (trueVal : Fin D → Fin L → ℝ) :
    areaMeanARB D L trueVal trueVal = 0 := by simp [areaMeanARB_def]

/-- `areaMeanARB` is always nonnegative. -/
theorem areaMeanARB_nonneg (D L : ℕ) (est trueVal : Fin D → Fin L → ℝ) :
    0 ≤ areaMeanARB D L est trueVal := by
  rw [areaMeanARB_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Area-averaged relative root mean squared error
`D⁻¹ ∑ d, mcRelativeRMSE L (est d) (trueVal d)`. -/
noncomputable def areaMeanRRMSE (D L : ℕ) (est trueVal : Fin D → Fin L → ℝ) : ℝ :=
  (D : ℝ)⁻¹ * ∑ d : Fin D, mcRelativeRMSE L (est d) (trueVal d)

/-- Definitional unfolding of `areaMeanRRMSE`. -/
theorem areaMeanRRMSE_def (D L : ℕ) (est trueVal : Fin D → Fin L → ℝ) :
    areaMeanRRMSE D L est trueVal =
      (D : ℝ)⁻¹ * ∑ d : Fin D, mcRelativeRMSE L (est d) (trueVal d) := by rfl

/-- `areaMeanRRMSE` vanishes when `est = trueVal`. -/
@[simp, grind =]
theorem areaMeanRRMSE_self (D L : ℕ) (trueVal : Fin D → Fin L → ℝ) :
    areaMeanRRMSE D L trueVal trueVal = 0 := by simp [areaMeanRRMSE_def]

/-- `areaMeanRRMSE` is nonnegative when every area has nonnegative mean true indicator. -/
theorem areaMeanRRMSE_nonneg {D L : ℕ} (est : Fin D → Fin L → ℝ) {trueVal : Fin D → Fin L → ℝ}
    (hmean : ∀ d : Fin D, 0 ≤ (L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal d ℓ) :
    0 ≤ areaMeanRRMSE D L est trueVal := by
  rw [areaMeanRRMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D))
    (Finset.sum_nonneg fun d _ ↦ mcRelativeRMSE_nonneg (est d) (hmean d))

/-- Cauchy–Schwarz dominance `|mcRelativeBias L est trueVal| ≤ mcRelativeRMSE L est trueVal`
whenever the Monte Carlo mean true indicator is strictly positive. -/
theorem abs_mcRelativeBias_le_mcRelativeRMSE {L : ℕ} (est : Fin L → ℝ) {trueVal : Fin L → ℝ}
    (hmean : 0 < (L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal ℓ) :
    |mcRelativeBias L est trueVal| ≤ mcRelativeRMSE L est trueVal := by
  have hL_ne : (L : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, inv_zero, zero_mul] at hmean; exact lt_irrefl 0 hmean
  rw [mcRelativeBias_def, mcRelativeRMSE_def, abs_div, abs_of_pos hmean]
  refine div_le_div_of_nonneg_right ?_ hmean.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ℓ : Fin L ↦ est ℓ - trueVal ℓ) (fun _ : Fin L ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  refine Real.abs_le_sqrt ?_
  rw [mul_pow]
  calc ((L : ℝ)⁻¹) ^ 2 * (∑ ℓ : Fin L, (est ℓ - trueVal ℓ)) ^ 2
      ≤ ((L : ℝ)⁻¹) ^ 2 * ((∑ ℓ : Fin L, (est ℓ - trueVal ℓ) ^ 2) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (L : ℝ)⁻¹ * ∑ ℓ : Fin L, (est ℓ - trueVal ℓ) ^ 2 := by field_simp [hL_ne]

/-- Area-averaged dominance `areaMeanARB D L est trueVal ≤ areaMeanRRMSE D L est trueVal`
whenever every area has strictly positive Monte Carlo mean true indicator. -/
theorem areaMeanARB_le_areaMeanRRMSE {D L : ℕ} (est : Fin D → Fin L → ℝ)
    {trueVal : Fin D → Fin L → ℝ}
    (hmean : ∀ d : Fin D, 0 < (L : ℝ)⁻¹ * ∑ ℓ : Fin L, trueVal d ℓ) :
    areaMeanARB D L est trueVal ≤ areaMeanRRMSE D L est trueVal := by
  rw [areaMeanARB_def, areaMeanRRMSE_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun d _ ↦ abs_mcRelativeBias_le_mcRelativeRMSE (est d) (hmean d))
    (inv_nonneg.mpr (Nat.cast_nonneg D))

end SimulationMetrics

/-! ### 2. Multi-area hierarchical, NER, and logistic GLMM probability-space witnesses -/

section MultiAreaWitnesses

private noncomputable def latentTwoLevelMeasure {D : ℕ} (N : Fin D → ℕ)
    (μu ν : Measure ℝ) : Measure ((d : Fin D) → ℝ × (Fin (N d) → ℝ)) :=
  Measure.pi fun d ↦ μu.prod (Measure.pi fun _ : Fin (N d) ↦ ν)

private instance instIsProbLatentTwoLevelMeasure {D : ℕ} (N : Fin D → ℕ)
    (μu ν : Measure ℝ) [IsProbabilityMeasure μu] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (latentTwoLevelMeasure N μu ν) := by
  unfold latentTwoLevelMeasure; infer_instance

private lemma condExp_area_given_u {D : ℕ} {N : Fin D → ℕ}
    {μu ν : Measure ℝ} [IsProbabilityMeasure μu] [IsProbabilityMeasure ν]
    (d : Fin D) {H : ℝ × (Fin (N d) → ℝ) → ℝ} (hHm : Measurable H)
    (hHb : ∀ q, ‖H q‖ ≤ 1) :
    let P := latentTwoLevelMeasure N μu ν
    let u_d : ((d' : Fin D) → ℝ × (Fin (N d') → ℝ)) → ℝ := fun ω ↦ (ω d).1
    P[fun ω ↦ H (ω d) | MeasurableSpace.comap u_d inferInstance] =ᵐ[P]
      fun ω ↦ ∫ v, H (u_d ω, v) ∂(Measure.pi fun _ : Fin (N d) ↦ ν) := by
  intro P u_d
  let ν_pi : Measure (Fin (N d) → ℝ) := Measure.pi fun _ : Fin (N d) ↦ ν
  have hu_meas : Measurable u_d := measurable_fst.comp (measurable_pi_apply d)
  have hm_le : MeasurableSpace.comap u_d inferInstance ≤ MeasurableSpace.pi := hu_meas.comap_le
  have htrim : IsFiniteMeasure (P.trim hm_le) := isFiniteMeasure_trim hm_le
  have mp_d : MeasurePreserving (fun ω : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦ ω d)
      P (μu.prod ν_pi) :=
    measurePreserving_eval (fun d' ↦ μu.prod (Measure.pi fun _ : Fin (N d') ↦ ν)) d
  have mp_u : MeasurePreserving u_d P μu :=
    (measurePreserving_fst (μ := μu) (ν := ν_pi)).comp mp_d
  have hH_prod : Integrable H (μu.prod ν_pi) :=
    Integrable.of_bound hHm.aestronglyMeasurable 1 (.of_forall hHb)
  have hH_P : Integrable (fun ω ↦ H (ω d)) P :=
    mp_d.integrable_comp_of_integrable hH_prod
  let g : ℝ → ℝ := fun u₀ ↦ ∫ v, H (u₀, v) ∂ν_pi
  have hg_int : Integrable g μu := hH_prod.integral_prod_left
  have hg_P : Integrable (fun ω ↦ g (u_d ω)) P := mp_u.integrable_comp_of_integrable hg_int
  have hg_sm : AEStronglyMeasurable[MeasurableSpace.comap u_d inferInstance]
      (fun ω ↦ g (u_d ω)) P := by
    let g₀ : ℝ → ℝ := hg_int.aestronglyMeasurable.mk g
    refine ⟨fun ω ↦ g₀ (u_d ω),
      hg_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (Measurable.of_comap_le le_rfl),
      mp_u.quasiMeasurePreserving.ae_eq_comp hg_int.aestronglyMeasurable.ae_eq_mk⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hH_P
    (fun _ _ _ ↦ hg_P.integrableOn) (fun s hs _ ↦ ?_) hg_sm
  rcases hs with ⟨B, hB, rfl⟩
  classical
  have hlhs : ∫ ω in u_d ⁻¹' B, g (u_d ω) ∂P = ∫ u₀ in B, g u₀ ∂μu := by
    rw [← integral_indicator (hu_meas hB), ← integral_indicator hB]
    have hind : (u_d ⁻¹' B).indicator (fun ω ↦ g (u_d ω)) = (B.indicator g) ∘ u_d := by
      ext ω; by_cases hω : u_d ω ∈ B <;> simp [hω]
    rw [hind]
    exact mp_u.hasLaw.integral_comp (hg_int.indicator hB).aestronglyMeasurable
  have hrhs : ∫ ω in u_d ⁻¹' B, H (ω d) ∂P = ∫ u₀ in B, g u₀ ∂μu := by
    rw [← integral_indicator (hu_meas hB), ← integral_indicator hB]
    have hind : (u_d ⁻¹' B).indicator (fun ω ↦ H (ω d)) =
        ((B ×ˢ (Set.univ : Set (Fin (N d) → ℝ))).indicator H) ∘ (fun ω ↦ ω d) := by
      ext ω; change (if (ω d).1 ∈ B then H (ω d) else 0) = _
      by_cases hω : (ω d).1 ∈ B <;> simp [hω]
    have hmeas_BU : MeasurableSet (B ×ˢ (Set.univ : Set (Fin (N d) → ℝ))) :=
      hB.prod MeasurableSet.univ
    have hint_BU : Integrable ((B ×ˢ (Set.univ : Set (Fin (N d) → ℝ))).indicator H)
        (μu.prod ν_pi) := hH_prod.indicator hmeas_BU
    rw [hind, mp_d.hasLaw.integral_comp hint_BU.aestronglyMeasurable, integral_prod _ hint_BU]
    refine integral_congr_ae (.of_forall fun u₀ ↦ ?_)
    by_cases hu₀ : u₀ ∈ B
    · simp [hu₀, g]
    · simp [hu₀]
  exact hlhs.trans hrhs.symm

private lemma isTwoLevelModel_of_latentProduct {Θ₁ Θ₂ : Type*} {D p : ℕ}
    {N : Fin D → ℕ} {f₁ : Θ₁ → (Fin p → ℝ) → Kernel ℝ ℝ} {f₂ : Θ₂ → Measure ℝ}
    {θ₁ : Θ₁} {θ₂ : Θ₂} (x : (d : Fin D) → Fin (N d) → Fin p → ℝ)
    [IsProbabilityMeasure (f₂ θ₂)] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmarkov : ∀ d i, IsMarkovKernel (f₁ θ₁ (x d i)))
    {g : (d : Fin D) → Fin (N d) → ℝ → ℝ → ℝ}
    (hg_meas : ∀ d i, Measurable (Function.uncurry (g d i)))
    (hg_law : ∀ d i u₀, ν.map (g d i u₀) = f₁ θ₁ (x d i) u₀) :
    IsTwoLevelModel (latentTwoLevelMeasure N (f₂ θ₂) ν) f₁ f₂ θ₁ θ₂ x
      (fun d ω ↦ (ω d).1) (fun d i ω ↦ g d i (ω d).1 ((ω d).2 i)) := by
  let P := latentTwoLevelMeasure N (f₂ θ₂) ν
  let μu := f₂ θ₂
  let u : Fin D → ((d : Fin D) → ℝ × (Fin (N d) → ℝ)) → ℝ := fun d ω ↦ (ω d).1
  let y : (d : Fin D) → Fin (N d) → ((d' : Fin D) → ℝ × (Fin (N d') → ℝ)) → ℝ :=
    fun d i ω ↦ g d i (ω d).1 ((ω d).2 i)
  have hu_meas : ∀ d, Measurable (u d) := fun d ↦ measurable_fst.comp (measurable_pi_apply d)
  have hy_meas : ∀ d i, Measurable (y d i) := fun d i ↦
    (hg_meas d i).comp ((hu_meas d).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply d))))
  have hg_u : ∀ d i u₀, Measurable (g d i u₀) := fun d i u₀ ↦ by
    change Measurable (fun v₀ : ℝ ↦ Function.uncurry (g d i) (u₀, v₀))
    exact (hg_meas d i).comp (measurable_const.prodMk measurable_id)
  have mp_d : ∀ d, MeasurePreserving (fun ω : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦ ω d)
      P (μu.prod (Measure.pi fun _ : Fin (N d) ↦ ν)) :=
    fun d ↦ measurePreserving_eval (fun d' ↦ μu.prod (Measure.pi fun _ : Fin (N d') ↦ ν)) d
  refine
    { f₁_markov := hmarkov
      u_meas := hu_meas
      y_meas := hy_meas
      u_law := fun d ↦ ((measurePreserving_fst (μ := μu)
        (ν := Measure.pi fun _ : Fin (N d) ↦ ν)).comp (mp_d d)).hasLaw
      u_indep := iIndepFun_pi (X := fun _ (q : ℝ × _) ↦ q.1) fun _ ↦ measurable_fst.aemeasurable
      y_condIndep := ?_
      y_condLaw := ?_
      area_indep := iIndepFun_pi
        (X := fun d (q : ℝ × (Fin (N d) → ℝ)) ↦ (q.1, fun i ↦ g d i q.1 (q.2 i)))
        fun d ↦ (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
          (hg_meas d i).comp (measurable_fst.prodMk
            ((measurable_pi_apply i).comp measurable_snd)))).aemeasurable }
  · intro d
    classical
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance) (fun i ↦ y d i)
      (hy_meas d)]
    intro S sets hsets
    let H_S : ℝ × (Fin (N d) → ℝ) → ℝ := fun q ↦
      (⋂ i ∈ S, {r : ℝ × (Fin (N d) → ℝ) | g d i r.1 (r.2 i) ∈ sets i}).indicator
        (fun _ ↦ (1 : ℝ)) q
    have hHS_meas : Measurable H_S :=
      measurable_const.indicator (MeasurableSet.biInter S.countable_toSet fun i hi ↦
        ((hg_meas d i).comp (measurable_fst.prodMk
          ((measurable_pi_apply i).comp measurable_snd))) (hsets i hi))
    have hHS_b : ∀ q, ‖H_S q‖ ≤ 1 := fun q ↦ by
      simpa [H_S] using norm_indicator_le_norm_self (fun _ : ℝ × (Fin (N d) → ℝ) ↦ (1 : ℝ)) q
    have hce_S := condExp_area_given_u (μu := μu) (ν := ν) d hHS_meas hHS_b
    have hlhs_eq : (⋂ i ∈ S, y d i ⁻¹' sets i).indicator
        (fun _ : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦ (1 : ℝ)) = fun ω ↦ H_S (ω d) := by
      ext ω
      have hm1 : (ω ∈ ⋂ i ∈ S, y d i ⁻¹' sets i) ↔
          ∀ i ∈ S, g d i (ω d).1 ((ω d).2 i) ∈ sets i := by simp [y]
      have hm2 : (ω d ∈ ⋂ i ∈ S, {r : ℝ × (Fin (N d) → ℝ) | g d i r.1 (r.2 i) ∈ sets i}) ↔
          ∀ i ∈ S, g d i (ω d).1 ((ω d).2 i) ∈ sets i := by simp
      by_cases hω : ∀ i ∈ S, g d i (ω d).1 ((ω d).2 i) ∈ sets i
      · rw [Set.indicator_of_mem (hm1.mpr hω)]; dsimp only [H_S]
        rw [Set.indicator_of_mem (hm2.mpr hω)]
      · rw [Set.indicator_of_notMem (mt hm1.mp hω)]; dsimp only [H_S]
        rw [Set.indicator_of_notMem (mt hm2.mp hω)]
    have hce_single : ∀ i ∈ S,
        P⟦y d i ⁻¹' sets i | MeasurableSpace.comap (u d) inferInstance⟧ =ᵐ[P]
          fun ω ↦ ν.real (g d i (u d ω) ⁻¹' sets i) := by
      intro i hi
      let H_i : ℝ × (Fin (N d) → ℝ) → ℝ :=
        fun q ↦ {r : ℝ × (Fin (N d) → ℝ) | g d i r.1 (r.2 i) ∈ sets i}.indicator
          (fun _ ↦ (1 : ℝ)) q
      have hHi_m : Measurable H_i := measurable_const.indicator
        (((hg_meas d i).comp (measurable_fst.prodMk
          ((measurable_pi_apply i).comp measurable_snd))) (hsets i hi))
      have hHi_b : ∀ q, ‖H_i q‖ ≤ 1 := fun q ↦ by
        simpa [H_i] using norm_indicator_le_norm_self (fun _ : ℝ × (Fin (N d) → ℝ) ↦ (1 : ℝ)) q
      have hce_i := condExp_area_given_u (μu := μu) (ν := ν) d hHi_m hHi_b
      have heq_i : (y d i ⁻¹' sets i).indicator
          (fun _ : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦ (1 : ℝ)) = fun ω ↦ H_i (ω d) := by
        ext ω
        by_cases hω : g d i (ω d).1 ((ω d).2 i) ∈ sets i <;> simp [H_i, y, hω]
      change P[(y d i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (u d) inferInstance] =ᵐ[P] _
      rw [heq_i]
      refine hce_i.trans (.of_forall fun ω ↦ ?_)
      dsimp only
      have hslice : (fun v : Fin (N d) → ℝ ↦ H_i (u d ω, v)) =
          ((fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)).indicator
            (fun _ ↦ (1 : ℝ)) := by
        ext v
        by_cases hv : g d i (u d ω) (v i) ∈ sets i <;> simp [H_i, hv]
      have hm_ev : MeasurableSet ((fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)) :=
        (measurable_pi_apply i) (hg_u d i (u d ω) (hsets i hi))
      rw [hslice, integral_indicator hm_ev, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real,
        (measurePreserving_eval (fun _ : Fin (N d) ↦ ν) i).measure_preimage
          (hg_u d i (u d ω) (hsets i hi)).nullMeasurableSet,
        ← Measure.real]
    have hprod_ae : (∏ i ∈ S, P⟦y d i ⁻¹' sets i | MeasurableSpace.comap (u d) inferInstance⟧)
        =ᵐ[P] fun ω ↦ ∏ i ∈ S, ν.real (g d i (u d ω) ⁻¹' sets i) := by
      filter_upwards [(ae_ball_iff S.countable_toSet).mpr hce_single] with ω hω
      simp only [Finset.prod_apply]
      exact Finset.prod_congr rfl fun i hi ↦ hω i hi
    change P[(⋂ i ∈ S, y d i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (u d) inferInstance] =ᵐ[P] _
    rw [hlhs_eq]
    refine (hce_S.trans (.of_forall fun ω ↦ ?_)).trans hprod_ae.symm
    dsimp only
    have hslice_S : (fun v : Fin (N d) → ℝ ↦ H_S (u d ω, v)) =
        (⋂ i ∈ S, (fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext v
      have hm1 : ((u d ω, v) ∈ ⋂ i ∈ S, {r : ℝ × (Fin (N d) → ℝ) | g d i r.1 (r.2 i) ∈ sets i}) ↔
          ∀ i ∈ S, g d i (u d ω) (v i) ∈ sets i := by simp
      have hm2 : (v ∈ ⋂ i ∈ S, (fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)) ↔
          ∀ i ∈ S, g d i (u d ω) (v i) ∈ sets i := by simp
      by_cases hv : ∀ i ∈ S, g d i (u d ω) (v i) ∈ sets i
      · dsimp only [H_S]
        rw [Set.indicator_of_mem (hm1.mpr hv), Set.indicator_of_mem (hm2.mpr hv)]
      · dsimp only [H_S]
        rw [Set.indicator_of_notMem (mt hm1.mp hv), Set.indicator_of_notMem (mt hm2.mp hv)]
    have hm_S : MeasurableSet
        (⋂ i ∈ S, (fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦
        (measurable_pi_apply i) (hg_u d i (u d ω) (hsets i hi))
    have hind_pi := iIndepFun_pi (μ := fun _ : Fin (N d) ↦ ν)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hmeas_sets : ∀ i ∈ S, MeasurableSet (g d i (u d ω) ⁻¹' sets i) :=
      fun i hi ↦ hg_u d i (u d ω) (hsets i hi)
    have hpi_mul :
        (Measure.pi fun _ : Fin (N d) ↦ ν)
          (⋂ i ∈ S, (fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)) =
        ∏ i ∈ S, (Measure.pi fun _ : Fin (N d) ↦ ν)
          ((fun v : Fin (N d) → ℝ ↦ v i) ⁻¹' (g d i (u d ω) ⁻¹' sets i)) :=
      hind_pi.measure_inter_preimage_eq_mul S hmeas_sets
    rw [hslice_S, integral_indicator hm_S, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hpi_mul, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(measurePreserving_eval (fun _ : Fin (N d) ↦ ν) i).measure_preimage
      (hmeas_sets i hi).nullMeasurableSet, ← Measure.real]
  · intro d i
    have : IsMarkovKernel (f₁ θ₁ (x d i)) := hmarkov d i
    have mp_di : MeasurePreserving (fun ω : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦
        ((ω d).1, (ω d).2 i)) P (μu.prod ν) :=
      ((MeasurePreserving.id μu).prod
        (measurePreserving_eval (fun _ : Fin (N d) ↦ ν) i)).comp (mp_d d)
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, g d i p.1 p.2)
    have hψ : Measurable ψ := measurable_fst.prodMk (hg_meas d i)
    have hfactor : (fun ω ↦ (u d ω, y d i ω)) =
        ψ ∘ (fun ω : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦ ((ω d).1, (ω d).2 i)) := rfl
    have hmap_u : P.map (u d) = f₂ θ₂ :=
      ((measurePreserving_fst (μ := μu) (ν := ν)).comp mp_di).map_eq
    have hcomp : P.map (fun ω ↦ (u d ω, y d i ω)) = P.map (u d) ⊗ₘ f₁ θ₁ (x d i) := by
      rw [hfactor, ← Measure.map_map hψ mp_di.measurable, mp_di.map_eq, hmap_u]
      ext s hs
      rw [Measure.map_apply hψ hs, Measure.prod_apply (hs.preimage hψ), Measure.compProd_apply hs]
      congr with u₀
      rw [← hg_law d i u₀, Measure.map_apply (hg_u d i u₀) (measurable_prodMk_left hs)]
      rfl
    have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hu_meas d) (hy_meas d i)
      hcomp
    rw [hmap_u] at hcd
    exact hcd

/-- Canonical multi-area Gaussian product measure on `(d : Fin D) → ℝ × (Fin (N d) → ℝ)`. -/
noncomputable def multiAreaNERMeasure {D : ℕ} (N : Fin D → ℕ) (σuSq σeSq : ℝ) :
    Measure ((d : Fin D) → ℝ × (Fin (N d) → ℝ)) :=
  Measure.pi fun d ↦ nerProductMeasure (N d) σuSq σeSq

/-- Definitional unfolding of `multiAreaNERMeasure`. -/
theorem multiAreaNERMeasure_def {D : ℕ} (N : Fin D → ℕ) (σuSq σeSq : ℝ) :
    multiAreaNERMeasure N σuSq σeSq =
      Measure.pi fun d ↦ nerProductMeasure (N d) σuSq σeSq := by rfl

/-- `multiAreaNERMeasure N σuSq σeSq` is a probability measure. -/
instance isProbabilityMeasure_multiAreaNERMeasure {D : ℕ} (N : Fin D → ℕ) (σuSq σeSq : ℝ) :
    IsProbabilityMeasure (multiAreaNERMeasure N σuSq σeSq) := by
  have : ∀ d, IsProbabilityMeasure (nerProductMeasure (N d) σuSq σeSq) :=
    fun d ↦ isProbabilityMeasure_nerProductMeasure (N d) σuSq σeSq
  rw [multiAreaNERMeasure_def]; infer_instance

/-- **Multi-area NER witness**: for any number of areas `D`, area sizes `N`, covariates `x`,
coefficients `β`, and positive variances `0 < σuSq`, `0 < σeSq`, `multiAreaNERMeasure N σuSq σeSq`
satisfies `IsNERModel`. -/
theorem isNERModel_multiAreaNERMeasure {D p : ℕ} (N : Fin D → ℕ)
    (x : (d : Fin D) → Fin (N d) → Fin p → ℝ) (β : Fin p → ℝ)
    {σuSq σeSq : ℝ} (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    IsNERModel (multiAreaNERMeasure N σuSq σeSq) x β σuSq σeSq
      (fun d ω ↦ (ω d).1) (fun d i ω ↦ (ω d).2 i)
      (fun d i ω ↦ x d i ⬝ᵥ β + (ω d).1 + (ω d).2 i) := by
  have : ∀ d, IsProbabilityMeasure (nerProductMeasure (N d) σuSq σeSq) :=
    fun d ↦ isProbabilityMeasure_nerProductMeasure (N d) σuSq σeSq
  have harea : ∀ d, IsAreaNERModel (nerProductMeasure (N d) σuSq σeSq) (x d) β σuSq σeSq
      (fun q ↦ q.1) (fun i q ↦ q.2 i) (fun i q ↦ x d i ⬝ᵥ β + q.1 + q.2 i) :=
    fun d ↦ isAreaNERModel_nerProductMeasure (x d) β hσu hσe
  have mp_d : ∀ d, MeasurePreserving (fun ω : (d' : Fin D) → ℝ × (Fin (N d') → ℝ) ↦ ω d)
      (multiAreaNERMeasure N σuSq σeSq) (nerProductMeasure (N d) σuSq σeSq) :=
    fun d ↦ measurePreserving_eval (fun d' ↦ nerProductMeasure (N d') σuSq σeSq) d
  refine
    { σu_pos := hσu
      σe_pos := hσe
      model_eq := fun _ _ _ ↦ rfl
      u_law := fun d ↦ (harea d).u_law.comp (mp_d d).hasLaw
      e_law := fun d i ↦ ((harea d).e_law i).comp (mp_d d).hasLaw
      indep_all := ?_ }
  classical
  let F : (idx : (d : Fin D) × Option (Fin (N d))) →
      ((d' : Fin D) → ℝ × (Fin (N d') → ℝ)) → ℝ :=
    fun idx ↦ Option.elim idx.2 (fun ω ↦ (ω idx.1).1) (fun i ω ↦ (ω idx.1).2 i)
  change iIndepFun F (multiAreaNERMeasure N σuSq σeSq)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S_d : (d : Fin D) → Finset (Option (Fin (N d))) := fun d ↦
    Finset.univ.filter fun o ↦ (⟨d, o⟩ : (d' : Fin D) × Option (Fin (N d'))) ∈ S
  let G_d : (d : Fin D) → Set (ℝ × (Fin (N d) → ℝ)) := fun d ↦
    ⋂ o ∈ S_d d, (Option.elim o (fun q : ℝ × (Fin (N d) → ℝ) ↦ q.1) (fun i q ↦ q.2 i)) ⁻¹'
      sets ⟨d, o⟩
  have hGd_meas : ∀ d, MeasurableSet (G_d d) := fun d ↦
    MeasurableSet.biInter (S_d d).countable_toSet fun o ho ↦ by
      have hoS : (⟨d, o⟩ : (d' : Fin D) × Option (Fin (N d'))) ∈ S := (Finset.mem_filter.mp ho).2
      cases o with
      | none => exact measurable_fst (hsets ⟨d, none⟩ hoS)
      | some i => exact ((measurable_pi_apply i).comp measurable_snd) (hsets ⟨d, some i⟩ hoS)
  have hpre_split : (⋂ idx ∈ S, F idx ⁻¹' sets idx) =
      ⋂ d ∈ (Finset.univ : Finset (Fin D)), (fun ω ↦ ω d) ⁻¹' G_d d := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_univ, forall_true_left, G_d, S_d,
      Finset.mem_filter, true_and]
    refine ⟨fun h d o ho ↦ ?_, fun h ⟨d, o⟩ ho ↦ ?_⟩
    · have hdo := h ⟨d, o⟩ ho; cases o <;> exact hdo
    · have hdo := h d o ho; cases o <;> exact hdo
  have hind_areas := iIndepFun_pi (μ := fun d ↦ nerProductMeasure (N d) σuSq σeSq)
    (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hpi_split :
      (multiAreaNERMeasure N σuSq σeSq)
        (⋂ d ∈ (Finset.univ : Finset (Fin D)), (fun ω ↦ ω d) ⁻¹' G_d d) =
      ∏ d ∈ Finset.univ, (multiAreaNERMeasure N σuSq σeSq) ((fun ω ↦ ω d) ⁻¹' G_d d) := by
    simp only [multiAreaNERMeasure_def]
    exact hind_areas.measure_inter_preimage_eq_mul Finset.univ fun d _ ↦ hGd_meas d
  rw [hpre_split, hpi_split]
  have hfactor : ∀ d : Fin D,
      (multiAreaNERMeasure N σuSq σeSq) ((fun ω ↦ ω d) ⁻¹' G_d d) =
        ∏ o ∈ S_d d, (multiAreaNERMeasure N σuSq σeSq) (F ⟨d, o⟩ ⁻¹' sets ⟨d, o⟩) := by
    intro d
    rw [(mp_d d).measure_preimage (hGd_meas d).nullMeasurableSet,
      (harea d).indep_ue.measure_inter_preimage_eq_mul (S_d d)
        (fun o ho ↦ hsets ⟨d, o⟩ (Finset.mem_filter.mp ho).2)]
    refine Finset.prod_congr rfl fun o ho ↦ ?_
    have hoS := (Finset.mem_filter.mp ho).2
    symm
    cases o with
    | none =>
        exact (mp_d d).measure_preimage (measurable_fst (hsets ⟨d, none⟩ hoS)).nullMeasurableSet
    | some i =>
        exact (mp_d d).measure_preimage
          (((measurable_pi_apply i).comp measurable_snd)
            (hsets ⟨d, some i⟩ hoS)).nullMeasurableSet
  simp_rw [hfactor]
  have hS_sigma : S = Finset.univ.sigma S_d := by
    ext ⟨d, o⟩; simp [S_d]
  conv_rhs => rw [hS_sigma, Finset.prod_sigma]

/-- **Multi-area NER specialization of `IsTwoLevelModel`**: `multiAreaNERMeasure N σuSq σeSq`
satisfies `IsTwoLevelModel` with Gaussian Markov kernel `nerKernel` and Gaussian random-effect
prior `gaussianReal 0 σuSq.toNNReal`. -/
theorem isTwoLevelModel_multiAreaNERMeasure {D p : ℕ} (N : Fin D → ℕ)
    (x : (d : Fin D) → Fin (N d) → Fin p → ℝ) (β : Fin p → ℝ)
    (σuSq σeSq : ℝ) :
    IsTwoLevelModel (multiAreaNERMeasure N σuSq σeSq)
      (fun (θ₁ : (Fin p → ℝ) × ℝ≥0) xᵢ ↦ nerKernel θ₁.1 θ₁.2 xᵢ)
      (fun v : ℝ≥0 ↦ gaussianReal 0 v)
      (β, σeSq.toNNReal) σuSq.toNNReal x
      (fun d ω ↦ (ω d).1) (fun d i ω ↦ x d i ⬝ᵥ β + (ω d).1 + (ω d).2 i) := by
  have heq : multiAreaNERMeasure N σuSq σeSq =
      latentTwoLevelMeasure N (gaussianReal 0 σuSq.toNNReal) (gaussianReal 0 σeSq.toNNReal) := by
    simp only [multiAreaNERMeasure_def, nerProductMeasure_def, latentTwoLevelMeasure]
  simpa only [heq] using isTwoLevelModel_of_latentProduct
    (ν := gaussianReal 0 σeSq.toNNReal)
    (f₁ := fun (θ₁ : (Fin p → ℝ) × ℝ≥0) xᵢ ↦ nerKernel θ₁.1 θ₁.2 xᵢ)
    (f₂ := fun v : ℝ≥0 ↦ gaussianReal 0 v)
    (θ₁ := (β, σeSq.toNNReal)) (θ₂ := σuSq.toNNReal)
    (g := fun d i u₀ e₀ ↦ x d i ⬝ᵥ β + u₀ + e₀) x
    (fun d i ↦ isMarkovKernel_nerKernel β σeSq.toNNReal (x d i))
    (fun d i ↦ by
      change Measurable fun p : ℝ × ℝ ↦ x d i ⬝ᵥ β + p.1 + p.2
      fun_prop)
    (fun d i u₀ ↦ by
      change (gaussianReal 0 σeSq.toNNReal).map (fun e₀ ↦ (x d i ⬝ᵥ β + u₀) + e₀) =
        nerKernel β σeSq.toNNReal (x d i) u₀
      rw [nerKernel_apply, gaussianReal_map_const_add, zero_add])

/-- Canonical multi-area latent-uniform probability measure on `(d : Fin D) → ℝ × (Fin (N d) → ℝ)`
for the logistic linear mixed model. -/
noncomputable def multiAreaLogisticMeasure {D : ℕ} (N : Fin D → ℕ) (σuSq : ℝ) :
    Measure ((d : Fin D) → ℝ × (Fin (N d) → ℝ)) :=
  Measure.pi fun d ↦
    (gaussianReal 0 σuSq.toNNReal).prod
      (Measure.pi fun _ : Fin (N d) ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))

private instance instIsProbRestrictIocZeroOne :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) where
  measure_univ := by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp

/-- `multiAreaLogisticMeasure N σuSq` is a probability measure. -/
instance isProbabilityMeasure_multiAreaLogisticMeasure {D : ℕ} (N : Fin D → ℕ) (σuSq : ℝ) :
    IsProbabilityMeasure (multiAreaLogisticMeasure N σuSq) := by
  unfold multiAreaLogisticMeasure; infer_instance

/-- **Multi-area logistic GLMM witness**: for any number of areas `D`, area sizes `N`, covariates
`x`, coefficients `β`, and `0 < σuSq`, `multiAreaLogisticMeasure N σuSq` with latent-threshold
binary responses `if v_{di} ≤ logisticProb (x d i) β u_d then 1 else 0` satisfies
`IsLogisticGLMM`. -/
theorem isLogisticGLMM_multiAreaLogisticMeasure {D p : ℕ} (N : Fin D → ℕ)
    (x : (d : Fin D) → Fin (N d) → Fin p → ℝ) (β : Fin p → ℝ)
    {σuSq : ℝ} (hσu : 0 < σuSq) :
    IsLogisticGLMM (multiAreaLogisticMeasure N σuSq) β σuSq x
      (fun d ω ↦ (ω d).1)
      (fun d i ω ↦ if (ω d).2 i ≤ logisticProb (x d i) β (ω d).1 then 1 else 0) := by
  refine
    { σu_pos := hσu
      y_binary := fun d i ω ↦ by
        by_cases h : (ω d).2 i ≤ logisticProb (x d i) β (ω d).1 <;> simp [h]
      twoLevel := isTwoLevelModel_of_latentProduct
        (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f₁ := fun b xᵢ ↦ logisticKernel b xᵢ)
        (f₂ := fun v ↦ gaussianReal 0 v)
        (θ₁ := β) (θ₂ := σuSq.toNNReal)
        (g := fun d i u₀ v₀ ↦ if v₀ ≤ logisticProb (x d i) β u₀ then (1 : ℝ) else 0) x
        (fun d i ↦ isMarkovKernel_logisticKernel β (x d i))
        (fun d i ↦ by
          change Measurable fun p : ℝ × ℝ ↦
            if p.2 ≤ logisticProb (x d i) β p.1 then (1 : ℝ) else 0
          exact Measurable.ite
            (measurableSet_le measurable_snd
              ((measurable_logisticProb (x d i) β).comp measurable_fst))
            measurable_const measurable_const)
        (fun d i u₀ ↦ ?_) }
  let q := logisticProb (x d i) β u₀
  have hq0 : 0 < q := logisticProb_pos (x d i) β u₀
  have hq1 : q < 1 := logisticProb_lt_one (x d i) β u₀
  have hmeas_ite : Measurable (fun v₀ : ℝ ↦ if v₀ ≤ q then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  ext A hA
  rw [Measure.map_apply hmeas_ite hA, logisticKernel_eq_dirac_sum,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' 1 hA, Measure.dirac_apply' 0 hA,
    Measure.restrict_apply (hA.preimage hmeas_ite)]
  by_cases h1 : (1 : ℝ) ∈ A <;> by_cases h0 : (0 : ℝ) ∈ A
  · have hpre : ((fun v₀ : ℝ ↦ if v₀ ≤ q then (1 : ℝ) else 0) ⁻¹' A) ∩ Set.Ioc 0 1 =
        Set.Ioc 0 1 := by
      ext v₀; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
      intro _; split_ifs <;> assumption
    rw [hpre, Real.volume_Ioc, sub_zero, Set.indicator_of_mem h1, Set.indicator_of_mem h0,
      Pi.one_apply, Pi.one_apply, mul_one, mul_one,
      ← ENNReal.ofReal_add hq0.le (sub_nonneg.mpr hq1.le), add_sub_cancel]
  · have hpre : ((fun v₀ : ℝ ↦ if v₀ ≤ q then (1 : ℝ) else 0) ⁻¹' A) ∩ Set.Ioc 0 1 =
        Set.Ioc 0 q := by
      ext v₀; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨hvA, hv0, _⟩
        by_cases hvq : v₀ ≤ q
        · exact ⟨hv0, hvq⟩
        · simp [hvq, h0] at hvA
      · rintro ⟨hv0, hvq⟩
        exact ⟨by simp [hvq, h1], hv0, hvq.trans hq1.le⟩
    rw [hpre, Real.volume_Ioc, sub_zero, Set.indicator_of_mem h1, Set.indicator_of_notMem h0,
      Pi.one_apply, mul_one, mul_zero, add_zero]
  · have hpre : ((fun v₀ : ℝ ↦ if v₀ ≤ q then (1 : ℝ) else 0) ⁻¹' A) ∩ Set.Ioc 0 1 =
        Set.Ioc q 1 := by
      ext v₀; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor
      · rintro ⟨hvA, _, hv1⟩
        by_cases hvq : v₀ ≤ q
        · simp [hvq, h1] at hvA
        · exact ⟨lt_of_not_ge hvq, hv1⟩
      · rintro ⟨hvq, hv1⟩
        have hnot : ¬ v₀ ≤ q := not_le_of_gt hvq
        exact ⟨by simp [hnot, h0], hq0.trans hvq, hv1⟩
    rw [hpre, Real.volume_Ioc, Set.indicator_of_notMem h1, Set.indicator_of_mem h0,
      Pi.one_apply, mul_zero, mul_one, zero_add]
  · have hpre : ((fun v₀ : ℝ ↦ if v₀ ≤ q then (1 : ℝ) else 0) ⁻¹' A) ∩ Set.Ioc 0 1 = ∅ := by
      ext v₀; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hvA _; split_ifs at hvA <;> contradiction
    rw [hpre, measure_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem h0,
      mul_zero, mul_zero, add_zero]

end MultiAreaWitnesses

end Papers.arxiv_2510_10812

