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

public import Papers.arxiv_2510_10812.TotalMSE

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Design-Based Covariance/Variance Estimators and Analytical NER Second Moments

Formalization of the measure-theoretic conditional-expectation form of the general total MSE
decomposition, the Horvitz–Thompson design-based conditional covariance and variance estimators,
and the analytical Nested Error Regression area-mean moment identities (Section 5) of
William Acero, Isabel Molina, and J. Miguel Marín,
*"Small Area Estimation of General Indicators in Off-Census Years"* (`arXiv:2510.10812v2`),
under standard Lean axioms.

## Main declarations

* Measure-theoretic conditional-expectation bridge for total MSE
  (`surveyEB_totalMSE_eq_integral_condExp`).
* Plug-in total MSE functional and design-based conditional covariance and variance estimators
  (`totalMSEEstimator`, `sebDesignCovEst`, `sebDesignVarEst`, `integral_sebDesignCovEst_eq`,
  `integral_sebDesignVarEst_eq`, `integral_oracle_totalMSEEstimator_eq`).
* Analytical area-mean model expectations and NER second-moment identities
  (`sebMean_condMSE_given_sample`, `modelExp_sebDesignCovEst_eq`, `modelExp_sebDesignVarEst_eq`,
  `ner_second_moment_diag`, `ner_second_moment_off_diag`, `ner_second_moment_eq`,
  `ner_second_moment_off_diag_ne_paper_formula`,
  `exists_nerProductMeasure_off_diag_counterexample`).

## Source correspondence

Source file: `Survey_Methodology.tex` (`arXiv:2510.10812v2`).

* Section 5, Proposition 3:
  `surveyEB_totalMSE_eq_integral_condExp`.
* Section 5 (`\label{MSEest}`, lines 453–478): `totalMSEEstimator`, `sebDesignCovEst`,
  `sebDesignVarEst`, `integral_sebDesignCovEst_eq`, `integral_sebDesignVarEst_eq`,
  `integral_oracle_totalMSEEstimator_eq`, `sebMean_condMSE_given_sample`,
  `modelExp_sebDesignCovEst_eq`, `modelExp_sebDesignVarEst_eq`, `ner_second_moment_diag`,
  `ner_second_moment_off_diag`, `ner_second_moment_eq`,
  `ner_second_moment_off_diag_ne_paper_formula`, `exists_nerProductMeasure_off_diag_counterexample`.
-/

public section

namespace Papers.arxiv_2510_10812

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

private lemma memLp_surveyBestPredictor_prod {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite U]
    {P_y : Measure Ω} {P_s' : Measure Ω'} [IsFiniteMeasure P_s']
    {S' : Ω' → Finset U} (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'}) (w : U → ℝ)
    {f : Ω → U → ℝ} (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 P_y) :
    MemLp (fun p : Ω × Ω' ↦ surveyBestPredictor w (S' p.2) (f p.1)) 2 (P_y.prod P_s') := by
  classical
  let _ := Fintype.ofFinite U
  have hrew : (fun p : Ω × Ω' ↦ surveyBestPredictor w (S' p.2) (f p.1)) =
      ∑ i : U, fun p : Ω × Ω' ↦
        ((surveyWeightsTotal w (S' p.2))⁻¹ * {ω' | i ∈ S' ω'}.indicator (fun _ ↦ w i) p.2) *
          f p.1 i := by
    ext p; rw [surveyBestPredictor_def, Finset.sum_apply]
    have hflt : S' p.2 = Finset.univ.filter (fun i : U ↦ i ∈ S' p.2) := by ext i; simp
    conv_lhs => rw [hflt, Finset.sum_filter]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S' p.2 <;> simp [hi, mul_assoc]
  rw [hrew]
  refine memLp_finsetSum' Finset.univ fun i _ ↦ ?_
  have hmeasW : Measurable (fun ω' : Ω' ↦
      (surveyWeightsTotal w (S' ω'))⁻¹ * {ω'' | i ∈ S' ω''}.indicator (fun _ ↦ w i) ω') := by
    have htot_meas : Measurable (fun ω' : Ω' ↦ surveyWeightsTotal w (S' ω')) := by
      have htot_eq : (fun ω' : Ω' ↦ surveyWeightsTotal w (S' ω')) =
          fun ω' ↦ ∑ j : U, {ω'' | j ∈ S' ω''}.indicator (fun _ ↦ w j) ω' := by
        ext ω'; rw [surveyWeightsTotal_def]
        have hflt : S' ω' = Finset.univ.filter (fun j : U ↦ j ∈ S' ω') := by ext j; simp
        conv_lhs => rw [hflt, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S' ω' <;> simp [hj]
      rw [htot_eq]
      exact Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_const.indicator (hS' j)
    exact htot_meas.inv.mul (measurable_const.indicator (hS' i))
  let B : ℝ := ∑ S₀ : Finset U, |(surveyWeightsTotal w S₀)⁻¹ * w i|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine MemLp.of_le_mul (c := 1) (((hf i).comp_fst P_s').const_mul B)
    (((hmeasW.comp measurable_snd).aestronglyMeasurable).mul
      ((hf i).aestronglyMeasurable.comp_fst)) (ae_of_all _ fun p ↦ ?_)
  simp only [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB_nn]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hi : i ∈ S' p.2
  · have hi_mem : p.2 ∈ {ω'' | i ∈ S' ω''} := hi
    rw [Set.indicator_of_mem hi_mem, ← abs_mul]
    exact Finset.single_le_sum (f := fun S₀ : Finset U ↦ |(surveyWeightsTotal w S₀)⁻¹ * w i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (S' p.2))
  · have hi_nmem : p.2 ∉ {ω'' | i ∈ S' ω''} := hi
    rw [Set.indicator_of_notMem hi_nmem, abs_zero, mul_zero]; exact hB_nn

section CondExpTotalMSEBridge

/-- Measure-theoretic conditional-expectation form of the total MSE decomposition for `surveyEB`
under self-weighted inverse-inclusion sampling (`w_{d·}' = N` `P_s'`-a.e.), expressing the first
term directly as the joint integral of the conditional expectation given `Prod.snd`. -/
theorem surveyEB_totalMSE_eq_integral_condExp {Ω Ω' U : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [Fintype U]
    {P_y : Measure[mΩ] Ω} [IsProbabilityMeasure P_y]
    {P_s' : Measure[mΩ'] Ω'} [IsProbabilityMeasure P_s']
    {S' : Ω' → Finset U} (hS' : ∀ i : U, MeasurableSet {ω' | i ∈ S' ω'})
    (hπ : ∀ i : U, 0 < inclusionProb P_s' S' i)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    {h : ℝ → ℝ} {y : U → Ω → ℝ} (hy : ∀ i : U, MemLp (fun ω ↦ h (y i ω)) 2 P_y)
    {unitEB : Ω → U → ℝ} (hEB : ∀ i : U, MemLp (fun ω ↦ unitEB ω i) 2 P_y) :
    totalPredMSE P_y P_s'
      (fun ω ω' ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω))
      (fun ω ↦ areaAdditiveIndicator h (fun i ↦ y i ω)) =
      (∫ p,
        (P_y.prod P_s')[fun q : Ω × Ω' ↦
          (surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' q.2) (unitEB q.1) -
            surveyExpansionIndicator (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' q.2)
              h (fun i ↦ y i q.1)) ^ 2 | MeasurableSpace.comap Prod.snd mΩ'] p
        ∂(P_y.prod P_s')) +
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
  have htrim : IsFiniteMeasure ((P_y.prod P_s').trim (measurable_snd.comap_le)) :=
    isFiniteMeasure_trim (measurable_snd.comap_le)
  have h1 : MemLp (fun p : Ω × Ω' ↦ surveyEB w (S' p.2) (unitEB p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyEB_def] using memLp_surveyBestPredictor_prod hS' w hEB
  have h2 : MemLp (fun p : Ω × Ω' ↦
      surveyExpansionIndicator w (S' p.2) h (fun i ↦ y i p.1)) 2 (P_y.prod P_s') := by
    simpa only [surveyExpansionIndicator_def] using memLp_surveyBestPredictor_prod hS' w hy
  have hsq_int : Integrable (fun q : Ω × Ω' ↦
      (surveyEB w (S' q.2) (unitEB q.1) -
        surveyExpansionIndicator w (S' q.2) h (fun i ↦ y i q.1)) ^ 2) (P_y.prod P_s') :=
    (h1.sub h2).integrable_sq
  have hint_ce :
      (∫ ω', (∫ ω, (surveyEB w (S' ω') (unitEB ω) -
        surveyExpansionIndicator w (S' ω') h (fun i ↦ y i ω)) ^ 2 ∂P_y) ∂P_s') =
      ∫ p, (P_y.prod P_s')[fun q : Ω × Ω' ↦
        (surveyEB w (S' q.2) (unitEB q.1) -
          surveyExpansionIndicator w (S' q.2) h (fun i ↦ y i q.1)) ^ 2 |
        MeasurableSpace.comap Prod.snd mΩ'] p ∂(P_y.prod P_s') := by
    rw [integral_condExp (measurable_snd.comap_le), integral_prod_symm _ hsq_int]
  rw [surveyEB_totalMSE_eq hS' hπ hself hy hEB, hint_ce]

end CondExpTotalMSEBridge

section DesignEstimatorsAndMoments

/-- Plug-in total MSE estimator functional combining estimated conditional squared error with
estimated conditional covariance/variance adjustment. -/
noncomputable def totalMSEEstimator {Ω : Type*} (hatEy : (Ω → ℝ) → ℝ)
    (sebForSample deltaPrimeForSample covEstForSample varEstForSample : Ω → ℝ) : ℝ :=
  hatEy (fun ω ↦ (sebForSample ω - deltaPrimeForSample ω) ^ 2) +
    hatEy (fun ω ↦ 2 * covEstForSample ω - varEstForSample ω)

/-- Definitional unfolding of `totalMSEEstimator`. -/
theorem totalMSEEstimator_def {Ω : Type*} (hatEy : (Ω → ℝ) → ℝ)
    (sebForSample deltaPrimeForSample covEstForSample varEstForSample : Ω → ℝ) :
    totalMSEEstimator hatEy sebForSample deltaPrimeForSample covEstForSample varEstForSample =
      hatEy (fun ω ↦ (sebForSample ω - deltaPrimeForSample ω) ^ 2) +
        hatEy (fun ω ↦ 2 * covEstForSample ω - varEstForSample ω) := by rfl

/-- Area-mean-scaled Horvitz–Thompson conditional design covariance estimator
`(N^2)⁻¹ * horvitzThompsonCovEst P_s' S' unitEB δ ω'`. -/
noncomputable def sebDesignCovEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitEB δ : U → ℝ) (ω' : Ω') : ℝ :=
  ((Fintype.card U : ℝ) ^ 2)⁻¹ * horvitzThompsonCovEst P_s' S' unitEB δ ω'

/-- Definitional unfolding of `sebDesignCovEst`. -/
theorem sebDesignCovEst_def {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitEB δ : U → ℝ) (ω' : Ω') :
    sebDesignCovEst P_s' S' unitEB δ ω' =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ * horvitzThompsonCovEst P_s' S' unitEB δ ω' := by rfl

/-- Explicit pairwise-inclusion double-sum representation of `sebDesignCovEst`. -/
theorem sebDesignCovEst_eq_sum {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitEB δ : U → ℝ) (ω' : Ω') :
    sebDesignCovEst P_s' S' unitEB δ ω' =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ S' ω', ∑ j ∈ S' ω',
          ((secondOrderInclusionProb P_s' S' i j -
              inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
            secondOrderInclusionProb P_s' S' i j) *
            ((unitEB i / inclusionProb P_s' S' i) * (δ j / inclusionProb P_s' S' j)) := by
  rw [sebDesignCovEst_def, horvitzThompsonCovEst_apply]

/-- `sebDesignCovEst` vanishes when its first unit function is `0`. -/
@[simp, grind =]
theorem sebDesignCovEst_zero_left {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (δ : U → ℝ) (ω' : Ω') :
    sebDesignCovEst P_s' S' 0 δ ω' = 0 := by
  rw [sebDesignCovEst_def, horvitzThompsonCovEst_zero_left, mul_zero]

/-- `sebDesignCovEst` vanishes when its second unit function is `0`. -/
@[simp, grind =]
theorem sebDesignCovEst_zero_right {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (unitEB : U → ℝ) (ω' : Ω') :
    sebDesignCovEst P_s' S' unitEB 0 ω' = 0 := by
  rw [sebDesignCovEst_def, horvitzThompsonCovEst_zero_right, mul_zero]

/-- Measurability of `sebDesignCovEst` when unit inclusion events are measurable. -/
theorem measurable_sebDesignCovEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} {S' : Ω' → Finset U} (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'})
    (unitEB δ : U → ℝ) : Measurable (sebDesignCovEst P_s' S' unitEB δ) :=
  measurable_const.mul (measurable_horvitzThompsonCovEst hS' unitEB δ)

/-- Integrability of `sebDesignCovEst` on any finite measure space. -/
theorem integrable_sebDesignCovEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'}) (unitEB δ : U → ℝ) :
    Integrable (sebDesignCovEst P_s' S' unitEB δ) P_s' :=
  (integrable_horvitzThompsonCovEst hS' unitEB δ).const_mul _

/-- Area-mean-scaled Horvitz–Thompson conditional design variance estimator
`(N^2)⁻¹ * horvitzThompsonVarEst P_s' S' δ ω'`. -/
noncomputable def sebDesignVarEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (δ : U → ℝ) (ω' : Ω') : ℝ :=
  ((Fintype.card U : ℝ) ^ 2)⁻¹ * horvitzThompsonVarEst P_s' S' δ ω'

/-- Definitional unfolding of `sebDesignVarEst`. -/
theorem sebDesignVarEst_def {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (δ : U → ℝ) (ω' : Ω') :
    sebDesignVarEst P_s' S' δ ω' =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ * horvitzThompsonVarEst P_s' S' δ ω' := by rfl

/-- `sebDesignVarEst` agrees with the diagonal `sebDesignCovEst P_s' S' δ δ`. -/
theorem sebDesignVarEst_eq_sebDesignCovEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (δ : U → ℝ) (ω' : Ω') :
    sebDesignVarEst P_s' S' δ ω' = sebDesignCovEst P_s' S' δ δ ω' := by
  rw [sebDesignVarEst_def, sebDesignCovEst_def, horvitzThompsonVarEst_apply]

/-- Explicit pairwise-inclusion double-sum representation of `sebDesignVarEst`. -/
theorem sebDesignVarEst_eq_sum {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (δ : U → ℝ) (ω' : Ω') :
    sebDesignVarEst P_s' S' δ ω' =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ S' ω', ∑ j ∈ S' ω',
          ((secondOrderInclusionProb P_s' S' i j -
              inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
            secondOrderInclusionProb P_s' S' i j) *
            ((δ i / inclusionProb P_s' S' i) * (δ j / inclusionProb P_s' S' j)) := by
  rw [sebDesignVarEst_eq_sebDesignCovEst, sebDesignCovEst_eq_sum]

/-- `sebDesignVarEst` vanishes on the zero function. -/
@[simp, grind =]
theorem sebDesignVarEst_zero {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    (P_s' : Measure Ω') (S' : Ω' → Finset U) (ω' : Ω') : sebDesignVarEst P_s' S' 0 ω' = 0 := by
  rw [sebDesignVarEst_def, horvitzThompsonVarEst_zero, mul_zero]

/-- Measurability of `sebDesignVarEst` when unit inclusion events are measurable. -/
theorem measurable_sebDesignVarEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} {S' : Ω' → Finset U} (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'})
    (δ : U → ℝ) : Measurable (sebDesignVarEst P_s' S' δ) :=
  measurable_const.mul (measurable_horvitzThompsonVarEst hS' δ)

/-- Integrability of `sebDesignVarEst` on any finite measure space. -/
theorem integrable_sebDesignVarEst {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'}) (δ : U → ℝ) :
    Integrable (sebDesignVarEst P_s' S' δ) P_s' :=
  (integrable_horvitzThompsonVarEst hS' δ).const_mul _

private lemma memLp_horvitzThompsonEst_two {Ω' U : Type*} [MeasurableSpace Ω'] [Finite U]
    {P_s' : Measure Ω'} [IsFiniteMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'}) (f : U → ℝ) :
    MemLp (horvitzThompsonEst P_s' S' f) 2 P_s' := by
  let _ := Fintype.ofFinite U
  refine MemLp.of_bound (measurable_horvitzThompsonEst hS' f).aestronglyMeasurable
    (∑ i : U, |(inclusionProb P_s' S' i)⁻¹ * f i|) (ae_of_all _ fun ω' ↦ ?_)
  rw [Real.norm_eq_abs, horvitzThompsonEst_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)

private lemma covariance_congr_ae_of_memLp {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {X₁ X₂ Y₁ Y₂ : Ω' → ℝ}
    (hX : X₁ =ᵐ[μ] X₂) (hY : Y₁ =ᵐ[μ] Y₂) (hX₂ : MemLp X₂ 2 μ) (hY₂ : MemLp Y₂ 2 μ) :
    cov[X₁, Y₁; μ] = cov[X₂, Y₂; μ] := by
  rw [covariance_eq_sub (hX₂.ae_eq hX.symm) (hY₂.ae_eq hY.symm), covariance_eq_sub hX₂ hY₂,
    integral_congr_ae (hX.mul hY), integral_congr_ae hX, integral_congr_ae hY]

/-- Design unbiasedness of `sebDesignCovEst` for `cov[surveyEB, surveyBestPredictor; P_s']`
under self-weighted inverse-inclusion sampling (`w_{d·}' = N` `P_s'`-a.e.) and strictly positive
first- and second-order inclusion probabilities. -/
theorem integral_sebDesignCovEst_eq {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i, 0 < inclusionProb P_s' S' i)
    (hπ₂ : ∀ i j, 0 < secondOrderInclusionProb P_s' S' i j)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    (unitEB δ : U → ℝ) :
    ∫ ω', sebDesignCovEst P_s' S' unitEB δ ω' ∂P_s' =
      cov[fun ω' ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') unitEB,
        fun ω' ↦ surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') δ; P_s'] := by
  have hae_eb : (fun ω' ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') unitEB) =ᵐ[P_s']
      fun ω' ↦ (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' unitEB ω' := by
    filter_upwards [hself] with ω' hω'; rw [surveyEB_def]
    exact surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div P_s' S' unitEB ω' hω'
  have hae_δ : (fun ω' ↦ surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') δ)
      =ᵐ[P_s'] fun ω' ↦ (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' δ ω' := by
    filter_upwards [hself] with ω' hω'
    exact surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div P_s' S' δ ω' hω'
  have hcov_ae := covariance_congr_ae_of_memLp hae_eb hae_δ
    ((memLp_horvitzThompsonEst_two hS' unitEB).const_mul _)
    ((memLp_horvitzThompsonEst_two hS' δ).const_mul _)
  simp_rw [sebDesignCovEst_def]
  rw [integral_const_mul, integral_horvitzThompsonCovEst hS' hπ hπ₂ unitEB δ, hcov_ae,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Design unbiasedness of `sebDesignVarEst` for `Var[surveyBestPredictor; P_s']` under
self-weighted inverse-inclusion sampling (`w_{d·}' = N` `P_s'`-a.e.) and strictly positive
first- and second-order inclusion probabilities. -/
theorem integral_sebDesignVarEst_eq {Ω' U : Type*} [MeasurableSpace Ω'] [Fintype U]
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {S' : Ω' → Finset U}
    (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'}) (hπ : ∀ i, 0 < inclusionProb P_s' S' i)
    (hπ₂ : ∀ i j, 0 < secondOrderInclusionProb P_s' S' i j)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    (δ : U → ℝ) :
    ∫ ω', sebDesignVarEst P_s' S' δ ω' ∂P_s' =
      Var[fun ω' ↦ surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') δ; P_s'] := by
  have hae_δ : (fun ω' ↦ surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') δ)
      =ᵐ[P_s'] fun ω' ↦ (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' δ ω' := by
    filter_upwards [hself] with ω' hω'
    exact surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div P_s' S' δ ω' hω'
  simp_rw [sebDesignVarEst_def]
  rw [integral_const_mul, integral_horvitzThompsonVarEst hS' hπ hπ₂ δ, variance_congr hae_δ,
    variance_const_mul, inv_pow]

private lemma design_mse_decomp_pointwise {Ω' : Type*} [MeasurableSpace Ω']
    {P_s' : Measure Ω'} [IsProbabilityMeasure P_s'] {seb deltaPrime : Ω' → ℝ} {deltaTrue : ℝ}
    (hseb : MemLp seb 2 P_s') (hdp : MemLp deltaPrime 2 P_s')
    (hunb : ∫ ω', deltaPrime ω' ∂P_s' = deltaTrue) :
    ∫ ω', (seb ω' - deltaTrue) ^ 2 ∂P_s' =
      (∫ ω', (seb ω' - deltaPrime ω') ^ 2 ∂P_s') +
        (2 * cov[seb, deltaPrime; P_s'] - Var[deltaPrime; P_s']) := by
  have hd1 : MemLp (fun ω' ↦ seb ω' - deltaPrime ω') 2 P_s' := hseb.sub hdp
  have hd2 : MemLp (fun ω' ↦ deltaPrime ω' - deltaTrue) 2 P_s' := hdp.sub (memLp_const deltaTrue)
  have hvar : ∫ ω', (deltaPrime ω' - deltaTrue) ^ 2 ∂P_s' = Var[deltaPrime; P_s'] := by
    rw [variance_eq_integral hdp.aemeasurable, hunb]
  have hcross : ∫ ω', (seb ω' - deltaPrime ω') * (deltaPrime ω' - deltaTrue) ∂P_s' =
      cov[seb, deltaPrime; P_s'] - Var[deltaPrime; P_s'] := by
    have hmul1 : Integrable (fun ω' ↦ seb ω' * deltaPrime ω') P_s' := hseb.integrable_mul hdp
    have hmul2 : Integrable (fun ω' ↦ seb ω' * deltaTrue) P_s' :=
      (hseb.integrable one_le_two).mul_const deltaTrue
    have hmul3 : Integrable (fun ω' ↦ deltaPrime ω' * deltaTrue) P_s' :=
      (hdp.integrable one_le_two).mul_const deltaTrue
    have hdp_sq : Integrable (fun ω' ↦ deltaPrime ω' ^ 2) P_s' := hdp.integrable_sq
    have h12 : Integrable (fun ω' ↦ seb ω' * deltaPrime ω' - seb ω' * deltaTrue) P_s' :=
      hmul1.sub hmul2
    have h34 : Integrable (fun ω' ↦ deltaPrime ω' ^ 2 - deltaPrime ω' * deltaTrue) P_s' :=
      hdp_sq.sub hmul3
    have hsplit : ∀ ω', (seb ω' - deltaPrime ω') * (deltaPrime ω' - deltaTrue) =
        (seb ω' * deltaPrime ω' - seb ω' * deltaTrue) -
          (deltaPrime ω' ^ 2 - deltaPrime ω' * deltaTrue) := fun _ ↦ by ring
    simp_rw [hsplit]
    rw [integral_sub h12 h34, integral_sub hmul1 hmul2, integral_sub hdp_sq hmul3,
      integral_mul_const, integral_mul_const, covariance_eq_sub hseb hdp, variance_eq_sub hdp, hunb]
    change (∫ ω', seb ω' * deltaPrime ω' ∂P_s') - (∫ ω', seb ω' ∂P_s') * deltaTrue -
        ((∫ ω', deltaPrime ω' ^ 2 ∂P_s') - deltaTrue * deltaTrue) =
      (∫ ω', seb ω' * deltaPrime ω' ∂P_s') - (∫ ω', seb ω' ∂P_s') * deltaTrue -
        ((∫ ω', deltaPrime ω' ^ 2 ∂P_s') - deltaTrue ^ 2)
    ring
  have hd1_sq : Integrable (fun ω' ↦ (seb ω' - deltaPrime ω') ^ 2) P_s' := hd1.integrable_sq
  have hd2_sq : Integrable (fun ω' ↦ (deltaPrime ω' - deltaTrue) ^ 2) P_s' := hd2.integrable_sq
  have h2cross : Integrable
      (fun ω' ↦ 2 * ((seb ω' - deltaPrime ω') * (deltaPrime ω' - deltaTrue))) P_s' :=
    (hd1.integrable_mul hd2).const_mul 2
  have hrest : Integrable
      (fun ω' ↦ 2 * ((seb ω' - deltaPrime ω') * (deltaPrime ω' - deltaTrue)) +
        (deltaPrime ω' - deltaTrue) ^ 2) P_s' := h2cross.add hd2_sq
  have hexp : ∀ ω', (seb ω' - deltaTrue) ^ 2 = (seb ω' - deltaPrime ω') ^ 2 +
      (2 * ((seb ω' - deltaPrime ω') * (deltaPrime ω' - deltaTrue)) +
        (deltaPrime ω' - deltaTrue) ^ 2) := fun _ ↦ by ring
  simp_rw [hexp]
  rw [integral_add hd1_sq hrest, integral_add h2cross hd2_sq, integral_const_mul, hcross, hvar]
  ring

private lemma integrable_sebDesignCovEst_prod {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype U]
    {P_y : Measure Ω} {P_s' : Measure Ω'} [IsFiniteMeasure P_s']
    {S' : Ω' → Finset U} (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'})
    {f g : Ω → U → ℝ} (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 P_y)
    (hg : ∀ i, MemLp (fun ω ↦ g ω i) 2 P_y) :
    Integrable (fun p : Ω × Ω' ↦ sebDesignCovEst P_s' S' (f p.1) (g p.1) p.2)
      (P_y.prod P_s') := by
  classical
  let c : U → U → ℝ := fun i j ↦
    ((secondOrderInclusionProb P_s' S' i j -
        inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
      secondOrderInclusionProb P_s' S' i j) /
      (inclusionProb P_s' S' i * inclusionProb P_s' S' j)
  have heq : (fun p : Ω × Ω' ↦ sebDesignCovEst P_s' S' (f p.1) (g p.1) p.2) =
      fun p : Ω × Ω' ↦ ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ i : U, ∑ j : U,
        (f p.1 i * g p.1 j) * ({ω' | i ∈ S' ω' ∧ j ∈ S' ω'}.indicator (fun _ ↦ c i j) p.2) := by
    ext p; rw [sebDesignCovEst_eq_sum]; congr 1
    have hflt : S' p.2 = Finset.univ.filter (fun i : U ↦ i ∈ S' p.2) := by ext i; simp
    conv_lhs => rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S' p.2
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
      conv_lhs => rw [hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ S' p.2
      · have hij_mem : p.2 ∈ {ω' | i ∈ S' ω' ∧ j ∈ S' ω'} := ⟨hi, hj⟩
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          hnot, Set.indicator_of_mem hij_mem]
        dsimp [c]; ring
      · simp [hi, hj]
    · simp [hi]
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
  exact ((hf i).integrable_mul (hg j)).mul_prod
    ((integrable_const (c i j)).indicator ((hS' i).inter (hS' j)))

/-- Unbiasedness of the oracle-model-expectation plug-in `totalMSEEstimator` under the sampling
design `P_s'`: when `hatEy` is exact expectation under `P_y`, the design expectation of
`totalMSEEstimator` equals the exact joint total MSE on `P_y.prod P_s'`. -/
theorem integral_oracle_totalMSEEstimator_eq {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype U]
    {P_y : Measure Ω} [IsProbabilityMeasure P_y] {P_s' : Measure Ω'} [IsProbabilityMeasure P_s']
    {S' : Ω' → Finset U} (hS' : ∀ i, MeasurableSet {ω' | i ∈ S' ω'})
    (hπ : ∀ i, 0 < inclusionProb P_s' S' i)
    (hπ₂ : ∀ i j, 0 < secondOrderInclusionProb P_s' S' i j)
    (hself : ∀ᵐ ω' ∂P_s',
      surveyWeightsTotal (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') = (Fintype.card U : ℝ))
    {unitEB δ : Ω → U → ℝ} (hu_mem : ∀ i, MemLp (fun ω ↦ unitEB ω i) 2 P_y)
    (hδ_mem : ∀ i, MemLp (fun ω ↦ δ ω i) 2 P_y) :
    ∫ ω',
        totalMSEEstimator (fun g ↦ ∫ ω, g ω ∂P_y)
          (fun ω ↦ surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (unitEB ω))
          (fun ω ↦ surveyBestPredictor (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' ω') (δ ω))
          (fun ω ↦ sebDesignCovEst P_s' S' (unitEB ω) (δ ω) ω')
          (fun ω ↦ sebDesignVarEst P_s' S' (δ ω) ω') ∂P_s' =
      ∫ p, (surveyEB (fun i ↦ (inclusionProb P_s' S' i)⁻¹) (S' p.2) (unitEB p.1) -
          areaMean (δ p.1)) ^ 2 ∂(P_y.prod P_s') := by
  let w : U → ℝ := fun i ↦ (inclusionProb P_s' S' i)⁻¹
  let seb : Ω × Ω' → ℝ := fun p ↦ surveyEB w (S' p.2) (unitEB p.1)
  let dp : Ω × Ω' → ℝ := fun p ↦ surveyBestPredictor w (S' p.2) (δ p.1)
  let dtrue : Ω × Ω' → ℝ := fun p ↦ areaMean (δ p.1)
  have hseb_prod : MemLp seb 2 (P_y.prod P_s') := by
    have heq : seb = fun p ↦ surveyBestPredictor w (S' p.2) (unitEB p.1) :=
      funext fun p ↦ surveyEB_def w (S' p.2) (unitEB p.1)
    rw [heq]; exact memLp_surveyBestPredictor_prod hS' w hu_mem
  have hdp_prod : MemLp dp 2 (P_y.prod P_s') := memLp_surveyBestPredictor_prod hS' w hδ_mem
  have hdtrue_prod : MemLp dtrue 2 (P_y.prod P_s') := by
    have heq : dtrue = (Fintype.card U : ℝ)⁻¹ • ∑ i : U, fun p : Ω × Ω' ↦ δ p.1 i := by
      ext p; simp only [dtrue, areaMean_eq_inv_mul_sum, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
    rw [heq]
    exact (memLp_finsetSum' Finset.univ fun i _ ↦ (hδ_mem i).comp_fst P_s').const_smul _
  have hcov_prod_int : Integrable (fun p : Ω × Ω' ↦
      2 * sebDesignCovEst P_s' S' (unitEB p.1) (δ p.1) p.2 -
        sebDesignVarEst P_s' S' (δ p.1) p.2) (P_y.prod P_s') := by
    have hvar : Integrable (fun p : Ω × Ω' ↦ sebDesignVarEst P_s' S' (δ p.1) p.2)
        (P_y.prod P_s') := by
      have heq := funext fun p : Ω × Ω' ↦ sebDesignVarEst_eq_sebDesignCovEst P_s' S' (δ p.1) p.2
      rw [heq]; exact integrable_sebDesignCovEst_prod hS' hδ_mem hδ_mem
    exact ((integrable_sebDesignCovEst_prod hS' hu_mem hδ_mem).const_mul 2).sub hvar
  have hna_prod_int : Integrable (fun p : Ω × Ω' ↦ (seb p - dp p) ^ 2) (P_y.prod P_s') :=
    (hseb_prod.sub hdp_prod).integrable_sq
  have htot_prod_int : Integrable (fun p : Ω × Ω' ↦ (seb p - dtrue p) ^ 2) (P_y.prod P_s') :=
    (hseb_prod.sub hdtrue_prod).integrable_sq
  have hswap1 := (integral_integral_swap
    (f := fun ω ω' ↦ (seb (ω, ω') - dp (ω, ω')) ^ 2) hna_prod_int).symm
  have hswap2 := (integral_integral_swap
    (f := fun ω ω' ↦ 2 * sebDesignCovEst P_s' S' (unitEB ω) (δ ω) ω' -
      sebDesignVarEst P_s' S' (δ ω) ω') hcov_prod_int).symm
  simp_rw [totalMSEEstimator_def]
  rw [integral_add hna_prod_int.integral_prod_right hcov_prod_int.integral_prod_right]
  change (∫ ω', ∫ ω, (seb (ω, ω') - dp (ω, ω')) ^ 2 ∂P_y ∂P_s') +
      (∫ ω', ∫ ω, (2 * sebDesignCovEst P_s' S' (unitEB ω) (δ ω) ω' -
        sebDesignVarEst P_s' S' (δ ω) ω') ∂P_y ∂P_s') =
    ∫ p, (seb p - dtrue p) ^ 2 ∂(P_y.prod P_s')
  rw [hswap1, hswap2, integral_prod _ htot_prod_int, ← integral_add
    hna_prod_int.integral_prod_left hcov_prod_int.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have h1 : ∫ ω', (2 * sebDesignCovEst P_s' S' (unitEB ω) (δ ω) ω' -
      sebDesignVarEst P_s' S' (δ ω) ω') ∂P_s' =
      2 * cov[fun ω' ↦ seb (ω, ω'), fun ω' ↦ dp (ω, ω'); P_s'] -
        Var[fun ω' ↦ dp (ω, ω'); P_s'] := by
    rw [integral_sub ((integrable_sebDesignCovEst hS' (unitEB ω) (δ ω)).const_mul 2)
      (integrable_sebDesignVarEst hS' (δ ω)), integral_const_mul,
      integral_sebDesignCovEst_eq hS' hπ hπ₂ hself (unitEB ω) (δ ω),
      integral_sebDesignVarEst_eq hS' hπ hπ₂ hself (δ ω)]
  have hseb_slice : MemLp (fun ω' ↦ seb (ω, ω')) 2 P_s' := by
    have hae : (fun ω' ↦ seb (ω, ω')) =ᵐ[P_s']
        fun ω' ↦ (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' (unitEB ω) ω' := by
      filter_upwards [hself] with ω' hω'
      rw [show seb (ω, ω') = surveyEB w (S' ω') (unitEB ω) from rfl, surveyEB_def]
      exact surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div P_s' S' (unitEB ω)
        ω' hω'
    exact ((memLp_horvitzThompsonEst_two hS' (unitEB ω)).const_mul _).ae_eq hae.symm
  have hdp_slice : MemLp (fun ω' ↦ dp (ω, ω')) 2 P_s' := by
    have hae : (fun ω' ↦ dp (ω, ω')) =ᵐ[P_s']
        fun ω' ↦ (Fintype.card U : ℝ)⁻¹ * horvitzThompsonEst P_s' S' (δ ω) ω' := by
      filter_upwards [hself] with ω' hω'
      exact surveyBestPredictor_inv_inclusionProb_eq_horvitzThompsonEst_div P_s' S' (δ ω) ω' hω'
    exact ((memLp_horvitzThompsonEst_two hS' (δ ω)).const_mul _).ae_eq hae.symm
  have hunb_slice : ∫ ω', dp (ω, ω') ∂P_s' = areaMean (δ ω) := by
    have heq : (fun ω' ↦ dp (ω, ω')) = fun ω' ↦ surveyEB w (S' ω') (δ ω) :=
      funext fun ω' ↦ (surveyEB_def w (S' ω') (δ ω)).symm
    rw [heq, integral_surveyEB_eq_censusEB (δ ω) hS' (fun i _ ↦ hπ i) hself,
      censusEB_def, censusBestPredictor_eq_areaMean]
  rw [h1, ← design_mse_decomp_pointwise hseb_slice hdp_slice hunb_slice]

/-- Analytical conditional squared-error decomposition of the area-mean SEB predictor given a fixed
auxiliary sample `s'` under self-weighted sampling (`w_{d·}' = N`):
`E_y[(Ŷ_d^{SEB} - Ȳ_d')^2 | s'] =
  N⁻² ∑_{i ∈ s'} ∑_{j ∈ s'} w_i w_j E_y[(ŷ_i - y_i)(ŷ_j - y_j)]`. -/
theorem sebMean_condMSE_given_sample {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {P_y : Measure Ω} {w : U → ℝ} {s' : Finset U}
    (hself : surveyWeightsTotal w s' = (Fintype.card U : ℝ)) {yHatEB y : U → Ω → ℝ}
    (hmem : ∀ i ∈ s', MemLp (fun ω ↦ yHatEB i ω - y i ω) 2 P_y) :
    ∫ ω, (surveyEB w s' (fun i ↦ yHatEB i ω) -
        surveyBestPredictor w s' (fun i ↦ y i ω)) ^ 2 ∂P_y =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ s', ∑ j ∈ s',
          w i * w j * ∫ ω, (yHatEB i ω - y i ω) * (yHatEB j ω - y j ω) ∂P_y := by
  have hprod_int : ∀ i ∈ s', ∀ j ∈ s',
      Integrable (fun ω ↦ w i * w j * ((yHatEB i ω - y i ω) * (yHatEB j ω - y j ω))) P_y :=
    fun i hi j hj ↦ ((hmem i hi).integrable_mul (hmem j hj)).const_mul (w i * w j)
  have hexp : ∀ ω, (surveyEB w s' (fun i ↦ yHatEB i ω) -
      surveyBestPredictor w s' (fun i ↦ y i ω)) ^ 2 =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ s', ∑ j ∈ s', w i * w j * ((yHatEB i ω - y i ω) * (yHatEB j ω - y j ω)) := by
    intro ω
    rw [surveyEB_def, surveyBestPredictor_def, surveyBestPredictor_def, hself, ← mul_sub,
      ← Finset.sum_sub_distrib, mul_pow, inv_pow]
    congr 1; simp_rw [← mul_sub]; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ hexp), integral_const_mul,
    integral_finsetSum s' fun i hi ↦ integrable_finsetSum s' fun j hj ↦ hprod_int i hi j hj]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s' fun j hj ↦ hprod_int i hi j hj]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (w i * w j) _

/-- Model expectation of `sebDesignCovEst`, pulling the integral over `P_y` inside the finite
double sum over `S' ω'`. -/
theorem modelExp_sebDesignCovEst_eq {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype U]
    {P_y : Measure Ω} (P_s' : Measure Ω') (S' : Ω' → Finset U) (ω' : Ω') {yHatEB y : U → Ω → ℝ}
    (hint : ∀ i ∈ S' ω', ∀ j ∈ S' ω', Integrable (fun ω ↦ yHatEB i ω * y j ω) P_y) :
    ∫ ω, sebDesignCovEst P_s' S' (fun i ↦ yHatEB i ω) (fun i ↦ y i ω) ω' ∂P_y =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ S' ω', ∑ j ∈ S' ω',
          ((secondOrderInclusionProb P_s' S' i j -
              inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
            secondOrderInclusionProb P_s' S' i j) *
            ((∫ ω, yHatEB i ω * y j ω ∂P_y) /
              (inclusionProb P_s' S' i * inclusionProb P_s' S' j)) := by
  let c : U → U → ℝ := fun i j ↦
    ((secondOrderInclusionProb P_s' S' i j -
        inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
      secondOrderInclusionProb P_s' S' i j) /
      (inclusionProb P_s' S' i * inclusionProb P_s' S' j)
  have hpt : ∀ ω, sebDesignCovEst P_s' S' (fun i ↦ yHatEB i ω) (fun i ↦ y i ω) ω' =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ S' ω', ∑ j ∈ S' ω', c i j * (yHatEB i ω * y j ω) := fun ω ↦ by
    rw [sebDesignCovEst_eq_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    integral_finsetSum (S' ω') fun i hi ↦
      integrable_finsetSum (S' ω') fun j hj ↦ (hint i hi j hj).const_mul (c i j)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum (S' ω') fun j hj ↦ (hint i hi j hj).const_mul (c i j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; dsimp [c]; ring

/-- Model expectation of `sebDesignVarEst`, pulling the integral over `P_y` inside the finite
double sum over `S' ω'`. -/
theorem modelExp_sebDesignVarEst_eq {Ω Ω' U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype U]
    {P_y : Measure Ω} (P_s' : Measure Ω') (S' : Ω' → Finset U) (ω' : Ω') {y : U → Ω → ℝ}
    (hint : ∀ i ∈ S' ω', ∀ j ∈ S' ω', Integrable (fun ω ↦ y i ω * y j ω) P_y) :
    ∫ ω, sebDesignVarEst P_s' S' (fun i ↦ y i ω) ω' ∂P_y =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ *
        ∑ i ∈ S' ω', ∑ j ∈ S' ω',
          ((secondOrderInclusionProb P_s' S' i j -
              inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
            secondOrderInclusionProb P_s' S' i j) *
            ((∫ ω, y i ω * y j ω ∂P_y) /
              (inclusionProb P_s' S' i * inclusionProb P_s' S' j)) := by
  simp_rw [sebDesignVarEst_eq_sebDesignCovEst]
  exact modelExp_sebDesignCovEst_eq P_s' S' ω' hint

/-- Exact diagonal second moment `E_y[y_i^2] = σ_u^2 + σ_e^2 + (x_i^t β)^2` under an area
Nested Error Regression model. -/
theorem ner_second_moment_diag {Ω U : Type*} [MeasurableSpace Ω] {p : ℕ}
    {P : Measure Ω} {x : U → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ}
    {u : Ω → ℝ} {e y : U → Ω → ℝ} (h : IsAreaNERModel P x β σuSq σeSq u e y) (i : U) :
    ∫ ω, y i ω * y i ω ∂P = σuSq + σeSq + (x i ⬝ᵥ β) * (x i ⬝ᵥ β) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcov := covariance_eq_sub (h.y_memLp i) (h.y_memLp i)
  rw [covariance_self (h.y_memLp i).aemeasurable, h.y_variance_eq i, h.y_integral_eq i] at hcov
  change σuSq + σeSq = (∫ ω, y i ω * y i ω ∂P) - (x i ⬝ᵥ β) * (x i ⬝ᵥ β) at hcov
  linarith

/-- Exact off-diagonal second moment `E_y[y_i y_j] = σ_u^2 + (x_i^t β)(x_j^t β)` for distinct
units `i ≠ j` under an area Nested Error Regression model. -/
theorem ner_second_moment_off_diag {Ω U : Type*} [MeasurableSpace Ω] {p : ℕ}
    {P : Measure Ω} {x : U → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ}
    {u : Ω → ℝ} {e y : U → Ω → ℝ}
    (h : IsAreaNERModel P x β σuSq σeSq u e y) {i j : U} (hij : i ≠ j) :
    ∫ ω, y i ω * y j ω ∂P = σuSq + (x i ⬝ᵥ β) * (x j ⬝ᵥ β) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcov := covariance_eq_sub (h.y_memLp i) (h.y_memLp j)
  rw [h.y_covariance_eq hij, h.y_integral_eq i, h.y_integral_eq j] at hcov
  change σuSq = (∫ ω, y i ω * y j ω ∂P) - (x i ⬝ᵥ β) * (x j ⬝ᵥ β) at hcov
  linarith

/-- Unified Kronecker-delta second-moment identity under an area Nested Error Regression model:
`E_y[y_i y_j] = σ_u^2 + (if i = j then σ_e^2 else 0) + (x_i^t β)(x_j^t β)`. -/
theorem ner_second_moment_eq {Ω U : Type*} [MeasurableSpace Ω] [DecidableEq U] {p : ℕ}
    {P : Measure Ω} {x : U → Fin p → ℝ} {β : Fin p → ℝ} {σuSq σeSq : ℝ}
    {u : Ω → ℝ} {e y : U → Ω → ℝ} (h : IsAreaNERModel P x β σuSq σeSq u e y) (i j : U) :
    ∫ ω, y i ω * y j ω ∂P =
      σuSq + (if i = j then σeSq else 0) + (x i ⬝ᵥ β) * (x j ⬝ᵥ β) := by
  by_cases hij : i = j
  · subst hij; simpa using ner_second_moment_diag h i
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hij, add_zero]
    exact ner_second_moment_off_diag h hij

/-- Counterexample on the Gaussian product carrier `nerProductMeasure N σuSq σeSq`: for any
distinct units `i ≠ j` in `Fin N` and positive variance components `0 < σuSq`, `0 < σeSq`,
the off-diagonal second moment `E_y[y_i y_j]` differs from
`σuSq + σeSq + (x i ⬝ᵥ β) * (x j ⬝ᵥ β)`. -/
theorem ner_second_moment_off_diag_ne_paper_formula {N p : ℕ}
    (x : Fin N → Fin p → ℝ) (β : Fin p → ℝ) {σuSq σeSq : ℝ}
    (hσu : 0 < σuSq) (hσe : 0 < σeSq) {i j : Fin N} (hij : i ≠ j) :
    ∫ ω, (x i ⬝ᵥ β + ω.1 + ω.2 i) * (x j ⬝ᵥ β + ω.1 + ω.2 j)
        ∂(nerProductMeasure N σuSq σeSq) ≠
      σuSq + σeSq + (x i ⬝ᵥ β) * (x j ⬝ᵥ β) := by
  rw [ner_second_moment_off_diag (isAreaNERModel_nerProductMeasure x β hσu hσe) hij]; linarith

/-- Existential witness on `nerProductMeasure N σuSq σeSq` for every area size `N ≥ 2` and positive
variance components `0 < σuSq`, `0 < σeSq`, simultaneously inhabiting `IsAreaNERModel`,
`IsAreaSample`, and distinct units `i ≠ j` in `s'` refuting the off-diagonal `+ σeSq` term. -/
theorem exists_nerProductMeasure_off_diag_counterexample {N p : ℕ} (hN : 2 ≤ N)
    (x : Fin N → Fin p → ℝ) (β : Fin p → ℝ) {σuSq σeSq : ℝ}
    (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    ∃ (s s' : Finset (Fin N)) (i j : Fin N),
      IsAreaNERModel (nerProductMeasure N σuSq σeSq) x β σuSq σeSq
        (fun ω ↦ ω.1) (fun k ω ↦ ω.2 k) (fun k ω ↦ x k ⬝ᵥ β + ω.1 + ω.2 k) ∧
      IsAreaSample s ∧ i ∈ s' ∧ j ∈ s' ∧ i ≠ j ∧
      ∫ ω, (x i ⬝ᵥ β + ω.1 + ω.2 i) * (x j ⬝ᵥ β + ω.1 + ω.2 j)
          ∂(nerProductMeasure N σuSq σeSq) ≠
        σuSq + σeSq + (x i ⬝ᵥ β) * (x j ⬝ᵥ β) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := fun h ↦ absurd (congrArg Fin.val h) (by norm_num [i₀, j₀])
  refine ⟨{i₀}, Finset.univ, i₀, j₀, isAreaNERModel_nerProductMeasure x β hσu hσe, ?_,
    Finset.mem_univ _, Finset.mem_univ _, hij,
    ner_second_moment_off_diag_ne_paper_formula x β hσu hσe hij⟩
  rw [isAreaSample_iff, Finset.card_singleton, Fintype.card_fin]; omega

end DesignEstimatorsAndMoments

end Papers.arxiv_2510_10812
