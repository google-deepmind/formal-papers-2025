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

public import Papers.arxiv_2510_10812.DesignVariance

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Auxiliary Survey Sample-Size Adequacy Criteria

Formalization of the auxiliary survey sample-size adequacy determination (Section 4) and the
empirical adequacy cutoff verification (Section 7, Table 2) of William Acero, Isabel Molina, and
J. Miguel Marín, *"Small Area Estimation of General Indicators in Off-Census Years"*
(`arXiv:2510.10812v2`), under standard Lean axioms.

## Main declarations

* Finite-population and sample coefficients of variation and SRS sample-mean variance estimator
  (`popUnitVariance`, `popUnitCV`, `sampleUnitVariance`, `sampleUnitCV`, `srsSampleMeanVarEst`).
* Relative-precision factor, required sample sizes, and estimator-level Kish design effect
  (`precisionFactor`, `paperRequiredSampleSize`, `srsRequiredSampleSize`,
  `paperEstimatedRequiredSampleSize`, `srsEstimatedRequiredSampleSize`, `sebDesignEffect`,
  `adjustedRequiredSampleSize`, `effectiveAuxSample`).
* Exact without-replacement SRS variance, unbiasedness, design-effect benchmark identities, and
  relative-error equivalences (`sebDesignVarEst_uniformSubsetMeasure_eq_srsSampleMeanVarEst`,
  `integral_srsSampleMeanVarEst_uniformSubsetMeasure`,
  `sebDesignEffect_uniformSubsetMeasure_eq_one`,
  `adjustedRequiredSampleSize_uniformSubsetMeasure_eq`, `variance_surveyEB_uniformSubsetMeasure`,
  `relVariance_surveyEB_uniformSubsetMeasure`, `srs_rel_margin_le_iff_srsRequiredSampleSize_le`,
  `srs_sqrt_rel_margin_le_iff_srsRequiredSampleSize_le`,
  `gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le`,
  `srsRequiredSampleSize_benchmark_cutoff`,
  `srs_rel_margin_counterexample_paperRequiredSampleSize`).

## Source correspondence

Source file: `Survey_Methodology.tex` (`arXiv:2510.10812v2`).

* Section 4 (`\label{sec:SEB}`, lines 356–387): `popUnitVariance`,
  `popUnitCV`, `sampleUnitVariance`, `sampleUnitCV`, `srsSampleMeanVarEst`, `precisionFactor`,
  `paperRequiredSampleSize`, `srsRequiredSampleSize`, `paperEstimatedRequiredSampleSize`,
  `srsEstimatedRequiredSampleSize`, `sebDesignEffect`, `adjustedRequiredSampleSize`,
  `effectiveAuxSample`, `sebDesignVarEst_uniformSubsetMeasure_eq_srsSampleMeanVarEst`,
  `integral_srsSampleMeanVarEst_uniformSubsetMeasure`,
  `sebDesignEffect_uniformSubsetMeasure_eq_one`,
  `adjustedRequiredSampleSize_uniformSubsetMeasure_eq`, `variance_surveyEB_uniformSubsetMeasure`,
  `relVariance_surveyEB_uniformSubsetMeasure`, `srs_rel_margin_le_iff_srsRequiredSampleSize_le`,
  `srs_sqrt_rel_margin_le_iff_srsRequiredSampleSize_le`,
  `gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le`,
  `srs_rel_margin_counterexample_paperRequiredSampleSize`.
* Section 7 (`\label{sec:application}`, lines 650–664):
  `srsRequiredSampleSize_benchmark_cutoff`, `effectiveAuxSample`.

## Formalization Notes

* **Finite-population correction denominator in Equation (4.5) (`\label{required_nd}`, Section 4,
  line 359)**:
  Equation `(4.5)` (`\eqref{required_nd}`) writes $n_d^* = \frac{k_d N_d}{1 + k_d}$ with
  $k_d = z_{\alpha/2}^2 \frac{cv_d^2}{\epsilon_0^2}$. Under without-replacement simple random
  sampling (`ProbabilityTheory.uniformSubsetMeasure U n'`), the relative design variance of the
  SEB predictor is $(\frac{1}{n'} - \frac{1}{N_d}) cv_d^2$, so solving
  $z_{\alpha/2}^2 (\frac{1}{n'} - \frac{1}{N_d}) cv_d^2 \le \epsilon_0^2$ yields
  $n' \ge \frac{k_d N_d}{N_d + k_d} = \frac{(k_d / N_d) N_d}{1 + k_d / N_d}$
  (`srsRequiredSampleSize`, `srs_rel_margin_le_iff_srsRequiredSampleSize_le`,
  `gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le`), matching the numerical threshold
  between $42$ and $43$ in Section 7 Table 2 (`\label{tab:desired_nd}`,
  `srsRequiredSampleSize_benchmark_cutoff`). Theorem
  `srs_rel_margin_counterexample_paperRequiredSampleSize` exhibits a nonconstant population on
  `uniformSubsetMeasure (Fin 100) 50` where both the SRS relative margin bound and the Gaussian
  confidence-level bound hold at $n' = 50$ while $50 < \frac{k_d N_d}{1 + k_d}$.
-/

public section

namespace Papers.arxiv_2510_10812

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

section SampleSizeCriteria

/-- Finite-population Bessel-corrected unit variance
`(N - 1)⁻¹ ∑ i, (unitEB i - censusEB unitEB)^2` of unit Empirical Best predictions. -/
noncomputable def popUnitVariance {U : Type*} [Fintype U] (unitEB : U → ℝ) : ℝ :=
  ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (unitEB i - censusEB unitEB) ^ 2

/-- Definitional unfolding of `popUnitVariance`. -/
theorem popUnitVariance_def {U : Type*} [Fintype U] (unitEB : U → ℝ) :
    popUnitVariance unitEB =
      ((Fintype.card U : ℝ) - 1)⁻¹ * ∑ i : U, (unitEB i - censusEB unitEB) ^ 2 := by rfl

/-- `popUnitVariance` vanishes on the zero predictor. -/
@[simp, grind =]
theorem popUnitVariance_zero {U : Type*} [Fintype U] : popUnitVariance (0 : U → ℝ) = 0 := by
  rw [popUnitVariance_def, censusEB_def, censusBestPredictor_eq_areaMean, areaMean_zero]; simp

/-- `popUnitVariance` vanishes on any constant unit predictor. -/
theorem popUnitVariance_const {U : Type*} [Fintype U] (c : ℝ) :
    popUnitVariance (fun _ : U ↦ c) = 0 := by
  rw [popUnitVariance_def]
  by_cases hne : Nonempty U
  · rw [censusEB_def, censusBestPredictor_eq_areaMean, areaMean_const]; simp
  · have : IsEmpty U := not_nonempty_iff.mp hne; simp

/-- `popUnitVariance` is nonnegative on every finite universe. -/
theorem popUnitVariance_nonneg {U : Type*} [Fintype U] (unitEB : U → ℝ) :
    0 ≤ popUnitVariance unitEB := by
  rw [popUnitVariance_def]
  rcases Nat.lt_or_ge (Fintype.card U) 2 with hlt | hge
  · interval_cases hcard : Fintype.card U
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard; simp
    · norm_num
  · have h2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hge
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Algebraic identity relating `popUnitVariance` to `N * ∑ u_i^2 - (∑ u_i)^2` when `2 ≤ N`. -/
theorem mul_popUnitVariance_eq {U : Type*} [Fintype U] (hU : 2 ≤ Fintype.card U)
    (unitEB : U → ℝ) :
    (Fintype.card U : ℝ) * (((Fintype.card U : ℝ) - 1) * popUnitVariance unitEB) =
      (Fintype.card U : ℝ) * (∑ i : U, unitEB i ^ 2) - (∑ i : U, unitEB i) ^ 2 := by
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  rw [popUnitVariance_def, ← mul_assoc ((Fintype.card U : ℝ) - 1), mul_inv_cancel₀ hN1_ne,
    one_mul, censusEB_def, censusBestPredictor_eq_areaMean, areaMean_eq_inv_mul_sum]
  set S : ℝ := ∑ i : U, unitEB i
  have hpt : ∀ i : U, (unitEB i - (Fintype.card U : ℝ)⁻¹ * S) ^ 2 =
      unitEB i ^ 2 - 2 * ((Fintype.card U : ℝ)⁻¹ * S) * unitEB i +
        ((Fintype.card U : ℝ)⁻¹ * S) ^ 2 := fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN_ne]; ring

/-- Population coefficient of variation `√(popUnitVariance unitEB) / |censusEB unitEB|`. -/
noncomputable def popUnitCV {U : Type*} [Fintype U] (unitEB : U → ℝ) : ℝ :=
  Real.sqrt (popUnitVariance unitEB) / |censusEB unitEB|

/-- Definitional unfolding of `popUnitCV`. -/
theorem popUnitCV_def {U : Type*} [Fintype U] (unitEB : U → ℝ) :
    popUnitCV unitEB = Real.sqrt (popUnitVariance unitEB) / |censusEB unitEB| := by rfl

/-- `popUnitCV` is nonnegative. -/
theorem popUnitCV_nonneg {U : Type*} [Fintype U] (unitEB : U → ℝ) : 0 ≤ popUnitCV unitEB := by
  rw [popUnitCV_def]; exact div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- Squared population coefficient of variation equals `popUnitVariance / (censusEB)^2`. -/
theorem popUnitCV_sq {U : Type*} [Fintype U] (unitEB : U → ℝ) :
    popUnitCV unitEB ^ 2 = popUnitVariance unitEB / censusEB unitEB ^ 2 := by
  rw [popUnitCV_def, div_pow, Real.sq_sqrt (popUnitVariance_nonneg unitEB), sq_abs]

/-- Sample Bessel-corrected unit variance
`(|s'| - 1)⁻¹ ∑_{i ∈ s'} (unitEB i - sampleMean s' unitEB)^2`. -/
noncomputable def sampleUnitVariance {U : Type*} (s' : Finset U) (unitEB : U → ℝ) : ℝ :=
  ((s'.card : ℝ) - 1)⁻¹ * ∑ i ∈ s', (unitEB i - sampleMean s' unitEB) ^ 2

/-- Definitional unfolding of `sampleUnitVariance`. -/
theorem sampleUnitVariance_def {U : Type*} (s' : Finset U) (unitEB : U → ℝ) :
    sampleUnitVariance s' unitEB =
      ((s'.card : ℝ) - 1)⁻¹ * ∑ i ∈ s', (unitEB i - sampleMean s' unitEB) ^ 2 := by rfl

/-- `sampleUnitVariance` over `∅` vanishes. -/
@[simp, grind =]
theorem sampleUnitVariance_empty {U : Type*} (unitEB : U → ℝ) :
    sampleUnitVariance (∅ : Finset U) unitEB = 0 := by simp [sampleUnitVariance_def]

/-- `sampleUnitVariance` is nonnegative on every finite sample `s'`. -/
theorem sampleUnitVariance_nonneg {U : Type*} (s' : Finset U) (unitEB : U → ℝ) :
    0 ≤ sampleUnitVariance s' unitEB := by
  rw [sampleUnitVariance_def]
  rcases Nat.lt_or_ge s'.card 2 with hlt | hge
  · interval_cases hcard : s'.card
    · rw [Finset.card_eq_zero.mp hcard]; simp
    · norm_num
  · have h2 : (2 : ℝ) ≤ (s'.card : ℝ) := by exact_mod_cast hge
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sample-based coefficient of variation estimator
`√(sampleUnitVariance s' unitEB) / |surveyEB w s' unitEB|`. -/
noncomputable def sampleUnitCV {U : Type*} (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) : ℝ :=
  Real.sqrt (sampleUnitVariance s' unitEB) / |surveyEB w s' unitEB|

/-- Definitional unfolding of `sampleUnitCV`. -/
theorem sampleUnitCV_def {U : Type*} (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) :
    sampleUnitCV w s' unitEB =
      Real.sqrt (sampleUnitVariance s' unitEB) / |surveyEB w s' unitEB| := by rfl

/-- `sampleUnitCV` is nonnegative. -/
theorem sampleUnitCV_nonneg {U : Type*} (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) :
    0 ≤ sampleUnitCV w s' unitEB := by
  rw [sampleUnitCV_def]; exact div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- Dimensionless relative-precision factor `k_d = zCrit^2 * (cv^2 / ε₀^2)`. -/
noncomputable def precisionFactor (zCrit cv ε₀ : ℝ) : ℝ := zCrit ^ 2 * (cv ^ 2 / ε₀ ^ 2)

/-- Definitional unfolding of `precisionFactor`. -/
theorem precisionFactor_def (zCrit cv ε₀ : ℝ) :
    precisionFactor zCrit cv ε₀ = zCrit ^ 2 * (cv ^ 2 / ε₀ ^ 2) := by rfl

/-- `precisionFactor` vanishes when `cv = 0`. -/
@[simp, grind =]
theorem precisionFactor_zero_cv (zCrit ε₀ : ℝ) : precisionFactor zCrit 0 ε₀ = 0 := by
  simp [precisionFactor_def]

/-- `precisionFactor` is nonnegative. -/
theorem precisionFactor_nonneg (zCrit cv ε₀ : ℝ) : 0 ≤ precisionFactor zCrit cv ε₀ := by
  rw [precisionFactor_def]; positivity

/-- `precisionFactor` is strictly positive when `zCrit ≠ 0`, `cv ≠ 0`, and `ε₀ ≠ 0`. -/
theorem precisionFactor_pos {zCrit cv ε₀ : ℝ} (hz : zCrit ≠ 0) (hcv : cv ≠ 0) (hε : ε₀ ≠ 0) :
    0 < precisionFactor zCrit cv ε₀ := by
  rw [precisionFactor_def]
  exact mul_pos (sq_pos_of_ne_zero hz) (div_pos (sq_pos_of_ne_zero hcv) (sq_pos_of_ne_zero hε))

/-- Literal printed sample-size formula `k_d * N / (1 + k_d)` with unscaled `k_d` in the
denominator. -/
noncomputable def paperRequiredSampleSize (N : ℕ) (zCrit cv ε₀ : ℝ) : ℝ :=
  precisionFactor zCrit cv ε₀ * (N : ℝ) / (1 + precisionFactor zCrit cv ε₀)

/-- Definitional unfolding of `paperRequiredSampleSize`. -/
theorem paperRequiredSampleSize_def (N : ℕ) (zCrit cv ε₀ : ℝ) :
    paperRequiredSampleSize N zCrit cv ε₀ =
      precisionFactor zCrit cv ε₀ * (N : ℝ) / (1 + precisionFactor zCrit cv ε₀) := by rfl

/-- Exact without-replacement SRS required sample size `k_d * N / (N + k_d)` achieving relative
margin of error `ε₀` at critical value `zCrit` and coefficient of variation `cv`. -/
noncomputable def srsRequiredSampleSize (N : ℕ) (zCrit cv ε₀ : ℝ) : ℝ :=
  precisionFactor zCrit cv ε₀ * (N : ℝ) / ((N : ℝ) + precisionFactor zCrit cv ε₀)

/-- Definitional unfolding of `srsRequiredSampleSize`. -/
theorem srsRequiredSampleSize_def (N : ℕ) (zCrit cv ε₀ : ℝ) :
    srsRequiredSampleSize N zCrit cv ε₀ =
      precisionFactor zCrit cv ε₀ * (N : ℝ) / ((N : ℝ) + precisionFactor zCrit cv ε₀) := by rfl

/-- Rescaled-`k_d` identity `k_d * N / (N + k_d) = (k_d / N) * N / (1 + k_d / N)` for `0 < N`. -/
theorem srsRequiredSampleSize_eq_rescaled {N : ℕ} (hN : 0 < N) (zCrit cv ε₀ : ℝ) :
    srsRequiredSampleSize N zCrit cv ε₀ =
      (precisionFactor zCrit cv ε₀ / (N : ℝ)) * (N : ℝ) /
        (1 + precisionFactor zCrit cv ε₀ / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hden : (N : ℝ) + precisionFactor zCrit cv ε₀ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN) (precisionFactor_nonneg zCrit cv ε₀)).ne'
  have hden2 : 1 + precisionFactor zCrit cv ε₀ / (N : ℝ) ≠ 0 := by
    have hq := div_nonneg (precisionFactor_nonneg zCrit cv ε₀) (Nat.cast_nonneg N)
    linarith
  rw [srsRequiredSampleSize_def]; field_simp [hN_ne, hden, hden2]

/-- `srsRequiredSampleSize` is nonnegative. -/
theorem srsRequiredSampleSize_nonneg (N : ℕ) (zCrit cv ε₀ : ℝ) :
    0 ≤ srsRequiredSampleSize N zCrit cv ε₀ := by
  rw [srsRequiredSampleSize_def]
  have hk := precisionFactor_nonneg zCrit cv ε₀
  positivity

/-- `srsRequiredSampleSize N zCrit cv ε₀ ≤ N` for every population size `N`. -/
theorem srsRequiredSampleSize_le_card (N : ℕ) (zCrit cv ε₀ : ℝ) :
    srsRequiredSampleSize N zCrit cv ε₀ ≤ (N : ℝ) := by
  rw [srsRequiredSampleSize_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hk := precisionFactor_nonneg zCrit cv ε₀
    rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hNR hk)]; nlinarith

/-- For every population size `N ≥ 2` and nonzero `(zCrit, cv, ε₀)`, `srsRequiredSampleSize` is
strictly smaller than `paperRequiredSampleSize`. -/
theorem srsRequiredSampleSize_lt_paperRequiredSampleSize {N : ℕ} (hN : 2 ≤ N)
    {zCrit cv ε₀ : ℝ} (hz : zCrit ≠ 0) (hcv : cv ≠ 0) (hε : ε₀ ≠ 0) :
    srsRequiredSampleSize N zCrit cv ε₀ < paperRequiredSampleSize N zCrit cv ε₀ := by
  rw [srsRequiredSampleSize_def, paperRequiredSampleSize_def]
  have hk : 0 < precisionFactor zCrit cv ε₀ := precisionFactor_pos hz hcv hε
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- At `zCrit = 196 / 100`, `cv = 1 / 10`, and `ε₀ = 3 / 100`, every population size `N ≥ 2620`
satisfies `42 < srsRequiredSampleSize N (196 / 100) (1 / 10) (3 / 100) < 43`, whereas
`(97 / 100) * N < paperRequiredSampleSize N (196 / 100) (1 / 10) (3 / 100)`. -/
theorem srsRequiredSampleSize_benchmark_cutoff {N : ℕ} (hN : 2620 ≤ N) :
    42 < srsRequiredSampleSize N (196 / 100) (1 / 10) (3 / 100) ∧
      srsRequiredSampleSize N (196 / 100) (1 / 10) (3 / 100) < 43 ∧
      (97 / 100 : ℝ) * (N : ℝ) < paperRequiredSampleSize N (196 / 100) (1 / 10) (3 / 100) := by
  have hk : precisionFactor (196 / 100) (1 / 10) (3 / 100) = 9604 / 225 := by
    rw [precisionFactor_def]; norm_num
  have hNR : (2620 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [srsRequiredSampleSize_def, paperRequiredSampleSize_def, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith

/-- Plug-in sample estimator of `paperRequiredSampleSize` using `sampleUnitCV`. -/
noncomputable def paperEstimatedRequiredSampleSize {U : Type*} (N : ℕ) (zCrit ε₀ : ℝ)
    (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) : ℝ :=
  paperRequiredSampleSize N zCrit (sampleUnitCV w s' unitEB) ε₀

/-- Definitional unfolding of `paperEstimatedRequiredSampleSize`. -/
theorem paperEstimatedRequiredSampleSize_def {U : Type*} (N : ℕ) (zCrit ε₀ : ℝ)
    (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) :
    paperEstimatedRequiredSampleSize N zCrit ε₀ w s' unitEB =
      paperRequiredSampleSize N zCrit (sampleUnitCV w s' unitEB) ε₀ := by rfl

/-- Plug-in sample estimator of `srsRequiredSampleSize` using `sampleUnitCV`. -/
noncomputable def srsEstimatedRequiredSampleSize {U : Type*} (N : ℕ) (zCrit ε₀ : ℝ)
    (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) : ℝ :=
  srsRequiredSampleSize N zCrit (sampleUnitCV w s' unitEB) ε₀

/-- Definitional unfolding of `srsEstimatedRequiredSampleSize`. -/
theorem srsEstimatedRequiredSampleSize_def {U : Type*} (N : ℕ) (zCrit ε₀ : ℝ)
    (w : U → ℝ) (s' : Finset U) (unitEB : U → ℝ) :
    srsEstimatedRequiredSampleSize N zCrit ε₀ w s' unitEB =
      srsRequiredSampleSize N zCrit (sampleUnitCV w s' unitEB) ε₀ := by rfl

/-- Without-replacement SRS sample-mean variance estimator
`((|s'|)⁻¹ - N⁻¹) * sampleUnitVariance s' unitEB`. -/
noncomputable def srsSampleMeanVarEst {U : Type*} [Fintype U]
    (s' : Finset U) (unitEB : U → ℝ) : ℝ :=
  ((s'.card : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹) * sampleUnitVariance s' unitEB

/-- Definitional unfolding of `srsSampleMeanVarEst`. -/
theorem srsSampleMeanVarEst_def {U : Type*} [Fintype U] (s' : Finset U) (unitEB : U → ℝ) :
    srsSampleMeanVarEst s' unitEB =
      ((s'.card : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹) * sampleUnitVariance s' unitEB := by rfl

/-- `srsSampleMeanVarEst` vanishes on the empty sample `∅`. -/
@[simp, grind =]
theorem srsSampleMeanVarEst_empty {U : Type*} [Fintype U] (unitEB : U → ℝ) :
    srsSampleMeanVarEst (∅ : Finset U) unitEB = 0 := by
  simp [srsSampleMeanVarEst_def]

/-- `srsSampleMeanVarEst` is nonnegative on every finite subset `s' : Finset U`. -/
theorem srsSampleMeanVarEst_nonneg {U : Type*} [Fintype U] (s' : Finset U) (unitEB : U → ℝ) :
    0 ≤ srsSampleMeanVarEst s' unitEB := by
  rcases s'.eq_empty_or_nonempty with rfl | hs'
  · simp
  · rw [srsSampleMeanVarEst_def]
    have hpos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs')
    have hle : (s'.card : ℝ) ≤ (Fintype.card U : ℝ) := Nat.cast_le.mpr s'.card_le_univ
    exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ hpos hle)) (sampleUnitVariance_nonneg s' unitEB)

/-- Estimator-level Kish design effect
`sebDesignVarEst P_s' S' unitEB ω' / srsSampleMeanVarEst (S' ω') unitEB` comparing the
complex-design Horvitz–Thompson variance estimator of `surveyEB` to `srsSampleMeanVarEst`. -/
noncomputable def sebDesignEffect {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitEB : U → ℝ) (ω' : Ω') : ℝ :=
  sebDesignVarEst P_s' S' unitEB ω' / srsSampleMeanVarEst (S' ω') unitEB

/-- Definitional unfolding of `sebDesignEffect`. -/
theorem sebDesignEffect_def {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitEB : U → ℝ) (ω' : Ω') :
    sebDesignEffect P_s' S' unitEB ω' =
      sebDesignVarEst P_s' S' unitEB ω' / srsSampleMeanVarEst (S' ω') unitEB := by rfl

/-- `sebDesignEffect` is nonnegative whenever `sebDesignVarEst` is nonnegative. -/
theorem sebDesignEffect_nonneg {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} {S' : Ω' → Finset U} {unitEB : U → ℝ} {ω' : Ω'}
    (hvar : 0 ≤ sebDesignVarEst P_s' S' unitEB ω') :
    0 ≤ sebDesignEffect P_s' S' unitEB ω' := by
  rw [sebDesignEffect_def]
  exact div_nonneg hvar (srsSampleMeanVarEst_nonneg (S' ω') unitEB)

/-- Design-effect-adjusted required auxiliary sample size multiplying
`srsEstimatedRequiredSampleSize` by the Kish design effect `sebDesignEffect`. -/
noncomputable def adjustedRequiredSampleSize {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (zCrit ε₀ : ℝ) (w : U → ℝ)
    (unitEB : U → ℝ) (ω' : Ω') : ℝ :=
  srsEstimatedRequiredSampleSize (Fintype.card U) zCrit ε₀ w (S' ω') unitEB *
    sebDesignEffect P_s' S' unitEB ω'

/-- Definitional unfolding of `adjustedRequiredSampleSize`. -/
theorem adjustedRequiredSampleSize_def {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (zCrit ε₀ : ℝ) (w : U → ℝ)
    (unitEB : U → ℝ) (ω' : Ω') :
    adjustedRequiredSampleSize P_s' S' zCrit ε₀ w unitEB ω' =
      srsEstimatedRequiredSampleSize (Fintype.card U) zCrit ε₀ w (S' ω') unitEB *
        sebDesignEffect P_s' S' unitEB ω' := by rfl

/-- Auxiliary sample fallback rule selecting `s` when `s'.card < s.card` and `s'` otherwise. -/
def effectiveAuxSample {U : Type*} (s s' : Finset U) : Finset U :=
  if s'.card < s.card then s else s'

/-- Definitional unfolding of `effectiveAuxSample`. -/
theorem effectiveAuxSample_def {U : Type*} (s s' : Finset U) :
    effectiveAuxSample s s' = if s'.card < s.card then s else s' := by rfl

/-- `effectiveAuxSample s s` equals `s`. -/
@[simp, grind =]
theorem effectiveAuxSample_self {U : Type*} (s : Finset U) : effectiveAuxSample s s = s := by
  simp [effectiveAuxSample_def]

/-- When `s'.card < s.card`, `effectiveAuxSample s s'` falls back to `s`. -/
theorem effectiveAuxSample_of_lt {U : Type*} {s s' : Finset U} (h : s'.card < s.card) :
    effectiveAuxSample s s' = s :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- When `s.card ≤ s'.card`, `effectiveAuxSample s s'` retains `s'`. -/
theorem effectiveAuxSample_of_le {U : Type*} {s s' : Finset U} (h : s.card ≤ s'.card) :
    effectiveAuxSample s s' = s' :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt h.not_gt

/-- The fallback auxiliary sample always has cardinality at least `s.card`. -/
theorem card_le_card_effectiveAuxSample {U : Type*} (s s' : Finset U) :
    s.card ≤ (effectiveAuxSample s s').card := by
  rw [effectiveAuxSample_def]; split_ifs with h
  · exact le_rfl
  · exact Nat.le_of_not_lt h

private lemma mul_sampleUnitVariance_eq {U : Type*} {s' : Finset U} (hs' : 2 ≤ s'.card)
    (unitEB : U → ℝ) :
    ((s'.card : ℝ) - 1) * sampleUnitVariance s' unitEB =
      (∑ i ∈ s', unitEB i ^ 2) - (s'.card : ℝ)⁻¹ * (∑ i ∈ s', unitEB i) ^ 2 := by
  have hs_ne : (s'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : ℝ) ≤ (s'.card : ℝ) := by exact_mod_cast hs'
  have hs1_ne : (s'.card : ℝ) - 1 ≠ 0 := by linarith
  rw [sampleUnitVariance_def, ← mul_assoc ((s'.card : ℝ) - 1), mul_inv_cancel₀ hs1_ne,
    one_mul, sampleMean_def]
  set S : ℝ := ∑ i ∈ s', unitEB i
  have hpt : ∀ i ∈ s', (unitEB i - (s'.card : ℝ)⁻¹ * S) ^ 2 =
      unitEB i ^ 2 - 2 * ((s'.card : ℝ)⁻¹ * S) * unitEB i +
        ((s'.card : ℝ)⁻¹ * S) ^ 2 := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp [hs_ne]; ring

private lemma ae_mem_powersetCard_uniformSubsetMeasure {U : Type*} [Fintype U] (q : ℕ) :
    ∀ᵐ S ∂(uniformSubsetMeasure U q), S ∈ (Finset.univ : Finset U).powersetCard q := by
  classical
  rw [ae_iff, uniformSubsetMeasure_def]
  have hset : {S : Finset U | S ∉ (Finset.univ : Finset U).powersetCard q} =
      ((Finset.univ \ (Finset.univ : Finset U).powersetCard q : Finset (Finset U)) :
        Set (Finset U)) := by ext S; simp
  have hinter : ((Finset.univ : Finset U).powersetCard q) ∩
      (Finset.univ \ (Finset.univ : Finset U).powersetCard q) = ∅ := by ext S; simp
  rw [hset, uniformOn_apply_finset, hinter]; simp

/-- Under without-replacement simple random sampling `uniformSubsetMeasure U n'` (`2 ≤ n' ≤ N`),
the Horvitz–Thompson variance estimator `sebDesignVarEst` coincides with `srsSampleMeanVarEst` on
every `n'`-element sample `S'`. -/
theorem sebDesignVarEst_uniformSubsetMeasure_eq_srsSampleMeanVarEst {U : Type*} [Fintype U]
    {n' : ℕ} (hn2 : 2 ≤ n') (hnN : n' ≤ Fintype.card U) (unitEB : U → ℝ)
    {S' : Finset U} (hS' : S'.card = n') :
    sebDesignVarEst (uniformSubsetMeasure U n') id unitEB S' =
      srsSampleMeanVarEst S' unitEB := by
  classical
  let μ := uniformSubsetMeasure U n'
  have hN2 : 2 ≤ Fintype.card U := hn2.trans hnN
  have hq2 : (2 : ℝ) ≤ (n' : ℝ) := by norm_cast
  have hNR2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by norm_cast
  have hq_ne : (n' : ℝ) ≠ 0 := by linarith
  have hq1_ne : (n' : ℝ) - 1 ≠ 0 := by linarith
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  let cOff : ℝ := -((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - (n' : ℝ)) /
    ((n' : ℝ) ^ 2 * ((n' : ℝ) - 1)))
  let cDiag : ℝ := (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - (n' : ℝ)) / (n' : ℝ) ^ 2
  have hterm : ∀ i ∈ S', ∀ j ∈ S',
      ((secondOrderInclusionProb μ id i j - inclusionProb μ id i * inclusionProb μ id j) /
          secondOrderInclusionProb μ id i j) *
        ((unitEB i / inclusionProb μ id i) * (unitEB j / inclusionProb μ id j)) =
      cOff * (unitEB i * unitEB j) +
        (if i = j then (cDiag - cOff) * unitEB i ^ 2 else 0) := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [secondOrderInclusionProb_uniformSubsetMeasure_eq (by omega) hnN i,
        inclusionProb_uniformSubsetMeasure (by omega) hnN i]
      dsimp only [cOff, cDiag]
      field_simp [hq_ne, hq1_ne, hN_ne]; ring
    · simp only [hij, ↓reduceIte, add_zero]
      rw [secondOrderInclusionProb_uniformSubsetMeasure_ne hn2 hnN hij,
        inclusionProb_uniformSubsetMeasure (by omega) hnN i,
        inclusionProb_uniformSubsetMeasure (by omega) hnN j]
      dsimp only [cOff]
      field_simp [hq_ne, hq1_ne, hN_ne, hN1_ne]; ring
  rw [sebDesignVarEst_eq_sum]
  dsimp only [id]
  have hsum2 : (∑ i ∈ S', ∑ j ∈ S',
      ((secondOrderInclusionProb μ id i j - inclusionProb μ id i * inclusionProb μ id j) /
          secondOrderInclusionProb μ id i j) *
        ((unitEB i / inclusionProb μ id i) * (unitEB j / inclusionProb μ id j))) =
      cOff * (∑ i ∈ S', unitEB i) ^ 2 + (cDiag - cOff) * ∑ i ∈ S', unitEB i ^ 2 := by
    have h1 : ∀ i ∈ S',
        (∑ j ∈ S',
          ((secondOrderInclusionProb μ id i j - inclusionProb μ id i * inclusionProb μ id j) /
              secondOrderInclusionProb μ id i j) *
            ((unitEB i / inclusionProb μ id i) * (unitEB j / inclusionProb μ id j))) =
        (∑ j ∈ S', cOff * (unitEB i * unitEB j)) + (cDiag - cOff) * unitEB i ^ 2 := fun i hi ↦ by
      rw [Finset.sum_congr rfl (hterm i hi), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [hi, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hvar_id := mul_sampleUnitVariance_eq (hS' ▸ hn2) unitEB
  rw [hS'] at hvar_id
  have hsq_sum : (∑ i ∈ S', unitEB i ^ 2) =
      ((n' : ℝ) - 1) * sampleUnitVariance S' unitEB + (n' : ℝ)⁻¹ * (∑ i ∈ S', unitEB i) ^ 2 := by
    linarith
  rw [hsum2, hsq_sum, srsSampleMeanVarEst_def, hS']
  dsimp only [cOff, cDiag]
  field_simp [hq_ne, hq1_ne, hN_ne]; ring

/-- Design unbiasedness of `srsSampleMeanVarEst` for `Var[surveyEB; uniformSubsetMeasure U n']`
under without-replacement SRS (`2 ≤ n' ≤ Fintype.card U`). -/
theorem integral_srsSampleMeanVarEst_uniformSubsetMeasure {U : Type*} [Fintype U] {n' : ℕ}
    (hn2 : 2 ≤ n') (hnN : n' ≤ Fintype.card U) (unitEB : U → ℝ) :
    ∫ S', srsSampleMeanVarEst S' unitEB ∂(uniformSubsetMeasure U n') =
      Var[fun S' ↦
          surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
          uniformSubsetMeasure U n'] := by
  let μ := uniformSubsetMeasure U n'
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hnN
  have hae : (fun S' ↦ srsSampleMeanVarEst S' unitEB) =ᵐ[μ] sebDesignVarEst μ id unitEB := by
    filter_upwards [ae_mem_powersetCard_uniformSubsetMeasure n'] with S' hS'
    exact (sebDesignVarEst_uniformSubsetMeasure_eq_srsSampleMeanVarEst hn2 hnN unitEB
      (Finset.mem_powersetCard.mp hS').2).symm
  have hS : ∀ i : U, MeasurableSet {S' : Finset U | i ∈ id S'} := fun _ ↦
    (Set.toFinite _).measurableSet
  have hπ : ∀ i : U, 0 < inclusionProb μ id i := fun i ↦ by
    rw [inclusionProb_uniformSubsetMeasure (by omega) hnN i]
    have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hn_pos hN_pos
  rw [integral_congr_ae hae,
    integral_sebDesignVarEst_eq hS hπ
      (secondOrderInclusionProb_uniformSubsetMeasure_pos hn2 hnN)
      (ae_surveyWeightsTotal_uniformSubsetMeasure (by omega) hnN) unitEB]
  simp_rw [← surveyEB_def]; rfl

/-- Under without-replacement SRS (`2 ≤ n' ≤ Fintype.card U`), the Kish design effect
`sebDesignEffect` equals `1` on every `n'`-element sample with nonzero `srsSampleMeanVarEst`. -/
theorem sebDesignEffect_uniformSubsetMeasure_eq_one {U : Type*} [Fintype U] {n' : ℕ}
    (hn2 : 2 ≤ n') (hnN : n' ≤ Fintype.card U) {unitEB : U → ℝ} {S' : Finset U}
    (hS' : S'.card = n') (hvar : srsSampleMeanVarEst S' unitEB ≠ 0) :
    sebDesignEffect (uniformSubsetMeasure U n') id unitEB S' = 1 := by
  rw [sebDesignEffect_def,
    sebDesignVarEst_uniformSubsetMeasure_eq_srsSampleMeanVarEst hn2 hnN unitEB hS']
  exact div_self hvar

/-- Under without-replacement SRS (`2 ≤ n' ≤ Fintype.card U`), `adjustedRequiredSampleSize`
reduces to `srsEstimatedRequiredSampleSize` on every `n'`-element sample with nonzero
`srsSampleMeanVarEst`. -/
theorem adjustedRequiredSampleSize_uniformSubsetMeasure_eq {U : Type*} [Fintype U] {n' : ℕ}
    (hn2 : 2 ≤ n') (hnN : n' ≤ Fintype.card U) (zCrit ε₀ : ℝ) (w : U → ℝ)
    {unitEB : U → ℝ} {S' : Finset U} (hS' : S'.card = n')
    (hvar : srsSampleMeanVarEst S' unitEB ≠ 0) :
    adjustedRequiredSampleSize (uniformSubsetMeasure U n') id zCrit ε₀ w unitEB S' =
      srsEstimatedRequiredSampleSize (Fintype.card U) zCrit ε₀ w S' unitEB := by
  rw [adjustedRequiredSampleSize_def,
    sebDesignEffect_uniformSubsetMeasure_eq_one hn2 hnN hS' hvar, mul_one]
  rfl

/-- Exact without-replacement SRS variance of `surveyEB` under
`ProbabilityTheory.uniformSubsetMeasure U n'`:
`Var[surveyEB; uniformSubsetMeasure U n'] = ((n')⁻¹ - N⁻¹) * popUnitVariance unitEB`. -/
theorem variance_surveyEB_uniformSubsetMeasure {U : Type*} [Fintype U] {n' : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n') (hnN : n' ≤ Fintype.card U) (unitEB : U → ℝ) :
    Var[fun S' ↦
        surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
        uniformSubsetMeasure U n'] =
      ((n' : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹) * popUnitVariance unitEB := by
  let μ := uniformSubsetMeasure U n'
  have hae : (fun S' ↦ surveyEB (fun i ↦ (inclusionProb μ id i)⁻¹) S' unitEB) =ᵐ[μ]
      fun S' ↦ (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst μ id unitEB S' := by
    filter_upwards [ae_mem_powersetCard_uniformSubsetMeasure n'] with S' hS'
    rw [surveyEB_def]
    change surveyBestPredictor (fun i ↦ (inclusionProb μ id i)⁻¹) (id S') unitEB = _
    rw [surveyBestPredictor_eq_hajekMeanEst (fun _ i ↦ (inclusionProb μ id i)⁻¹) id unitEB S']
    exact hajekMeanEst_uniformSubsetMeasure_eq hn1 hnN unitEB hS'
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hn_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [variance_congr hae, variance_const_mul,
    variance_horvitzThompsonEst_uniformSubsetMeasure hU hn1 hnN unitEB,
    ← mul_popUnitVariance_eq hU unitEB]
  field_simp [hN_ne, hN1_ne, hn_ne]

/-- Exact without-replacement SRS relative variance of `surveyEB` divided by `(censusEB unitEB)^2`:
`Var[surveyEB] / (censusEB unitEB)^2 = ((n')⁻¹ - N⁻¹) * (popUnitCV unitEB)^2`. -/
theorem relVariance_surveyEB_uniformSubsetMeasure {U : Type*} [Fintype U] {n' : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n') (hnN : n' ≤ Fintype.card U) (unitEB : U → ℝ) :
    Var[fun S' ↦
        surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
        uniformSubsetMeasure U n'] / censusEB unitEB ^ 2 =
      ((n' : ℝ)⁻¹ - (Fintype.card U : ℝ)⁻¹) * popUnitCV unitEB ^ 2 := by
  rw [variance_surveyEB_uniformSubsetMeasure hU hn1 hnN unitEB, popUnitCV_sq, mul_div_assoc]

/-- Exact equivalence between the squared relative margin-of-error bound for `surveyEB` under
`ProbabilityTheory.uniformSubsetMeasure U n'` and the finite-population-corrected sample-size
criterion `srsRequiredSampleSize (Fintype.card U) zCrit (popUnitCV unitEB) ε₀ ≤ n'`. -/
theorem srs_rel_margin_le_iff_srsRequiredSampleSize_le {U : Type*} [Fintype U] {n' : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n') (hnN : n' ≤ Fintype.card U)
    {unitEB : U → ℝ} (hceb : censusEB unitEB ≠ 0) {ε₀ zCrit : ℝ}
    (hε : 0 < ε₀) (hz : 0 < zCrit) :
    zCrit ^ 2 *
        (Var[fun S' ↦
            surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
            uniformSubsetMeasure U n'] / censusEB unitEB ^ 2) ≤ ε₀ ^ 2 ↔
      srsRequiredSampleSize (Fintype.card U) zCrit (popUnitCV unitEB) ε₀ ≤ (n' : ℝ) := by
  have hceb_sq : 0 < censusEB unitEB ^ 2 := sq_pos_of_ne_zero hceb
  have hz_sq : 0 < zCrit ^ 2 := sq_pos_of_pos hz
  rw [relVariance_surveyEB_uniformSubsetMeasure hU hn1 hnN unitEB, srsRequiredSampleSize_def]
  set N : ℝ := (Fintype.card U : ℝ)
  set k : ℝ := precisionFactor zCrit (popUnitCV unitEB) ε₀
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < N + k :=
    add_pos_of_pos_of_nonneg hN_pos (precisionFactor_nonneg zCrit (popUnitCV unitEB) ε₀)
  have hε2_pos : 0 < ε₀ ^ 2 := sq_pos_of_pos hε
  have hlhs : zCrit ^ 2 * (((n' : ℝ)⁻¹ - N⁻¹) * popUnitCV unitEB ^ 2) =
      ε₀ ^ 2 * (k * ((N - (n' : ℝ)) / ((n' : ℝ) * N))) := by
    dsimp [k]; rw [precisionFactor_def, popUnitCV_sq]
    field_simp [hceb_sq.ne', hz_sq.ne', hε.ne', hn_pos.ne', hN_pos.ne']
  rw [hlhs, div_le_iff₀ hden_pos]
  constructor <;> intro hle
  · have h1 : k * ((N - (n' : ℝ)) / ((n' : ℝ) * N)) ≤ 1 := by nlinarith
    have h2 : k * (N - (n' : ℝ)) ≤ (n' : ℝ) * N := by
      rwa [← mul_div_assoc, div_le_one (mul_pos hn_pos hN_pos)] at h1
    linarith
  · have h1 : k * ((N - (n' : ℝ)) / ((n' : ℝ) * N)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (mul_pos hn_pos hN_pos)]; linarith
    nlinarith

/-- Square-root-scale equivalence between `zCrit * √(Var[surveyEB] / (censusEB)^2) ≤ ε₀` under
`ProbabilityTheory.uniformSubsetMeasure U n'` and `srsRequiredSampleSize ≤ n'`. -/
theorem srs_sqrt_rel_margin_le_iff_srsRequiredSampleSize_le {U : Type*} [Fintype U] {n' : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n') (hnN : n' ≤ Fintype.card U)
    {unitEB : U → ℝ} (hceb : censusEB unitEB ≠ 0) {ε₀ zCrit : ℝ}
    (hε : 0 < ε₀) (hz : 0 < zCrit) :
    zCrit *
        Real.sqrt
          (Var[fun S' ↦
              surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
              uniformSubsetMeasure U n'] / censusEB unitEB ^ 2) ≤ ε₀ ↔
      srsRequiredSampleSize (Fintype.card U) zCrit (popUnitCV unitEB) ε₀ ≤ (n' : ℝ) := by
  rw [← srs_rel_margin_le_iff_srsRequiredSampleSize_le hU hn1 hnN hceb hε hz]
  have hvar_nn : 0 ≤ Var[fun S' ↦
      surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
      uniformSubsetMeasure U n'] / censusEB unitEB ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  rw [← sq_le_sq₀ (mul_nonneg hz.le (Real.sqrt_nonneg _)) hε.le, mul_pow, Real.sq_sqrt hvar_nn]

/-- Under the Gaussian approximation `gaussianReal (censusEB unitEB) v` where `v` is the
without-replacement SRS design variance of `surveyEB`, whenever `zCrit > 0` satisfies
`(gaussianReal 0 1).real {z | |z| ≤ zCrit} = 1 - α` and
`srsRequiredSampleSize (Fintype.card U) zCrit (popUnitCV unitEB) ε₀ ≤ n'`, the probability that
the relative error `|x - censusEB unitEB| / |censusEB unitEB|` is at most `ε₀` is at least
`1 - α`. -/
theorem gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le {U : Type*} [Fintype U] {n' : ℕ}
    (hU : 2 ≤ Fintype.card U) (hn1 : 1 ≤ n') (hnN : n' ≤ Fintype.card U)
    {unitEB : U → ℝ} (hceb : censusEB unitEB ≠ 0) {ε₀ zCrit α : ℝ}
    (hε : 0 < ε₀) (hz : 0 < zCrit)
    (hcrit : (gaussianReal 0 1).real {z : ℝ | |z| ≤ zCrit} = 1 - α)
    (hn_req : srsRequiredSampleSize (Fintype.card U) zCrit (popUnitCV unitEB) ε₀ ≤ (n' : ℝ)) :
    1 - α ≤
      (gaussianReal (censusEB unitEB)
          (Var[fun S' ↦
              surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
              uniformSubsetMeasure U n']).toNNReal).real
        {x : ℝ | |x - censusEB unitEB| / |censusEB unitEB| ≤ ε₀} := by
  let μ₀ : ℝ := censusEB unitEB
  let vR : ℝ := Var[fun S' ↦
      surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure U n') id i)⁻¹) S' unitEB;
      uniformSubsetMeasure U n']
  have hv_nn : 0 ≤ vR := variance_nonneg _ _
  have hmargin : zCrit * Real.sqrt (vR / μ₀ ^ 2) ≤ ε₀ :=
    (srs_sqrt_rel_margin_le_iff_srsRequiredSampleSize_le hU hn1 hnN hceb hε hz).mpr hn_req
  have hsqrt_div : Real.sqrt (vR / μ₀ ^ 2) = Real.sqrt vR / |μ₀| := by
    rw [Real.sqrt_div hv_nn, Real.sqrt_sq_eq_abs]
  rw [hsqrt_div] at hmargin
  have hσ_le : zCrit * Real.sqrt vR ≤ ε₀ * |μ₀| := by
    have habs_pos : 0 < |μ₀| := abs_pos.mpr hceb
    rwa [← mul_div_assoc, div_le_iff₀ habs_pos] at hmargin
  let φ : ℝ → ℝ := fun z ↦ μ₀ + Real.sqrt vR * z
  have hφ_meas : Measurable φ := by fun_prop
  have hmap : (gaussianReal 0 1).map φ = gaussianReal μ₀ vR.toNNReal := by
    have hcomp : φ = (μ₀ + ·) ∘ (Real.sqrt vR * ·) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1; ext; simp [Real.sq_sqrt hv_nn, Real.coe_toNNReal _ hv_nn]
  have hev_meas : MeasurableSet {x : ℝ | |x - μ₀| / |μ₀| ≤ ε₀} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← hcrit, ← hmap, map_measureReal_apply hφ_meas hev_meas]
  refine measureReal_mono fun z hz_le ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg vR)]
  rw [div_le_iff₀ (abs_pos.mpr hceb)]
  calc Real.sqrt vR * |z| ≤ Real.sqrt vR * zCrit :=
        mul_le_mul_of_nonneg_left hz_le (Real.sqrt_nonneg vR)
    _ = zCrit * Real.sqrt vR := mul_comm _ _
    _ ≤ ε₀ * |μ₀| := hσ_le

/-- Concrete counterexample on `ProbabilityTheory.uniformSubsetMeasure (Fin 100) 50` with a
nonconstant unit predictor `unitEB`, `censusEB unitEB ≠ 0`, `0 < zCrit`, and `0 < ε₀`, showing
that both the SRS relative margin condition and the Gaussian `1 - α` relative-error coverage bound
hold at `n' = 50` while `50 < paperRequiredSampleSize 100 zCrit (popUnitCV unitEB) ε₀`. -/
theorem srs_rel_margin_counterexample_paperRequiredSampleSize :
    ∃ (unitEB : Fin 100 → ℝ) (zCrit ε₀ : ℝ),
      (∃ i j : Fin 100, unitEB i ≠ unitEB j) ∧
      censusEB unitEB ≠ 0 ∧ 0 < zCrit ∧ 0 < ε₀ ∧
      IsProbabilityMeasure (uniformSubsetMeasure (Fin 100) 50) ∧
      zCrit ^ 2 *
          (Var[fun S' ↦
              surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure (Fin 100) 50) id i)⁻¹)
                S' unitEB;
              uniformSubsetMeasure (Fin 100) 50] / censusEB unitEB ^ 2) < ε₀ ^ 2 ∧
      (∀ α : ℝ, (gaussianReal 0 1).real {z : ℝ | |z| ≤ zCrit} = 1 - α →
        1 - α ≤
          (gaussianReal (censusEB unitEB)
              (Var[fun S' ↦
                  surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure (Fin 100) 50) id i)⁻¹)
                    S' unitEB;
                  uniformSubsetMeasure (Fin 100) 50]).toNNReal).real
            {x : ℝ | |x - censusEB unitEB| / |censusEB unitEB| ≤ ε₀}) ∧
      srsRequiredSampleSize 100 zCrit (popUnitCV unitEB) ε₀ < 50 ∧
      50 < paperRequiredSampleSize 100 zCrit (popUnitCV unitEB) ε₀ := by
  let unitEB : Fin 100 → ℝ := fun i ↦ if i.val < 50 then 11 else 9
  let zCrit : ℝ := 196 / 100
  let ε₀ : ℝ := 3 / 100
  have hcast : ∀ i : Fin 50, unitEB (Fin.castAdd 50 i) = 11 :=
    fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hnat : ∀ i : Fin 50, unitEB (Fin.natAdd 50 i) = 9 :=
    fun i ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)
  have hceb_eq : censusEB unitEB = 10 := by
    have hsum : ∑ i : Fin 100, unitEB i = 1000 := by
      change ∑ i : Fin (50 + 50), unitEB i = 1000
      rw [Fin.sum_univ_add, Finset.sum_congr rfl fun i _ ↦ hcast i,
        Finset.sum_congr rfl fun i _ ↦ hnat i]
      norm_num
    rw [censusEB_def, censusBestPredictor_eq_areaMean, areaMean_eq_inv_mul_sum, Fintype.card_fin,
      hsum]
    norm_num
  have hsum_dev : ∑ i : Fin 100, (unitEB i - censusEB unitEB) ^ 2 = 100 := by
    rw [hceb_eq]
    change ∑ i : Fin (50 + 50), (unitEB i - 10) ^ 2 = 100
    have hcast_sq : ∀ i : Fin 50, (unitEB (Fin.castAdd 50 i) - 10) ^ 2 = 1 := fun i ↦ by
      rw [hcast i]; norm_num
    have hnat_sq : ∀ i : Fin 50, (unitEB (Fin.natAdd 50 i) - 10) ^ 2 = 1 := fun i ↦ by
      rw [hnat i]; norm_num
    rw [Fin.sum_univ_add, Finset.sum_congr rfl fun i _ ↦ hcast_sq i,
      Finset.sum_congr rfl fun i _ ↦ hnat_sq i]
    norm_num
  have hcv_sq : popUnitCV unitEB ^ 2 = 1 / 99 := by
    rw [popUnitCV_sq, popUnitVariance_def, Fintype.card_fin, hsum_dev, hceb_eq]; norm_num
  have hk_eq : precisionFactor zCrit (popUnitCV unitEB) ε₀ = 38416 / 891 := by
    rw [precisionFactor_def, hcv_sq]; norm_num [zCrit, ε₀]
  have hrel_var :
      Var[fun S' ↦
          surveyEB (fun i ↦ (inclusionProb (uniformSubsetMeasure (Fin 100) 50) id i)⁻¹) S' unitEB;
          uniformSubsetMeasure (Fin 100) 50] / censusEB unitEB ^ 2 = 1 / 9900 := by
    rw [relVariance_surveyEB_uniformSubsetMeasure (U := Fin 100) (n' := 50) (by simp)
      (by norm_num) (by simp) unitEB, Fintype.card_fin, hcv_sq]
    norm_num
  have hsrs_lt : srsRequiredSampleSize 100 zCrit (popUnitCV unitEB) ε₀ < 50 := by
    rw [srsRequiredSampleSize_def, hk_eq]; norm_num
  have hceb_ne : censusEB unitEB ≠ 0 := by rw [hceb_eq]; norm_num
  refine ⟨unitEB, zCrit, ε₀, ⟨⟨0, by norm_num⟩, ⟨50, by norm_num⟩, by norm_num [unitEB]⟩,
    hceb_ne, by norm_num [zCrit], by norm_num [ε₀],
    isProbabilityMeasure_uniformSubsetMeasure (U := Fin 100) (q := 50) (by simp),
    by rw [hrel_var]; norm_num [zCrit, ε₀],
    fun α hα ↦ gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le (U := Fin 100) (n' := 50)
      (by simp) (by norm_num) (by simp) hceb_ne (by norm_num [ε₀]) (by norm_num [zCrit]) hα
      (by simpa [Fintype.card_fin] using hsrs_lt.le),
    hsrs_lt, by rw [paperRequiredSampleSize_def, hk_eq]; norm_num⟩

end SampleSizeCriteria

end Papers.arxiv_2510_10812
