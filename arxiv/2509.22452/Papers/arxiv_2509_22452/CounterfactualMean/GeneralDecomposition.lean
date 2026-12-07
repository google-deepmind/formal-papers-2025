module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.CounterfactualMean.GeneralMixedBias

import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# General-Covariate Mixed Bias Decomposition and Continuous-Covariate Witness

This module characterizes the canonical gradient and influence function of `counterfactualMeanParam`
on general measurable covariate spaces `(ℒ : Type*) [MeasurableSpace ℒ]` (`0 ≤ δ`), establishes
the linear-map mixed-bias decomposition (`IsMixedBiasDecomposition`) and mixed bias property
(`HasMixedBiasProperty`) on `cfOverlapModel ℒ C δ` and `cfDominatedOverlapModel ν C δ`, and
constructs an explicit continuous-covariate non-vacuity witness on `ℝ × Bool × ℝ`.

## Main declarations

- `Papers.arxiv_2509_22452.isCanonicalGradientAt_counterfactualMeanParam_of_subset`,
  `Papers.arxiv_2509_22452.influenceFunction_counterfactualMeanParam_of_subset`: canonical
  gradient, pathwise differentiability, and influence function characterization on subsets
  `M ⊆ cfOverlapModel ℒ C δ` with maximal tangent space `zeroMeanL2 P`.
- `Papers.arxiv_2509_22452.isMixedBiasDecomposition_cfOverlapModel`,
  `Papers.arxiv_2509_22452.isMixedBiasDecomposition_cfDominatedOverlapModel`,
  `Papers.arxiv_2509_22452.hasMixedBiasProperty_cfDominatedOverlapModel_condReg`,
  `Papers.arxiv_2509_22452.hasMixedBiasProperty_cfDominatedOverlapModel`,
  `Papers.arxiv_2509_22452.isMixedBiasParameter_cfDominatedOverlapModel`: linear-map mixed-bias
  decomposition and mixed bias property on general measurable covariate spaces.
- `Papers.arxiv_2509_22452.exists_continuous_cfDominatedOverlapModel_isMixedBiasDecomposition`:
  explicit continuous-covariate non-vacuity witness on `ℝ × Bool × ℝ`.
-/

public section

namespace Papers.arxiv_2509_22452

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

/-! ### 1. Canonical gradient and influence function on overlap subsets -/

section CanonicalGradientAndInfluence

/-- On any statistical model `M ⊆ cfOverlapModel ℒ C δ` (`0 ≤ δ`) whose tangent space at `P ∈ M`
is `zeroMeanL2 P`, the $L^2(P)$ equivalence class of `MeasureTheory.aipwScore` is a canonical
gradient of `scalarToEuclidean1 counterfactualMeanParam` at `P`. -/
theorem isCanonicalGradientAt_counterfactualMeanParam_of_subset
    {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {M : Set (Measure (ℒ × Bool × ℝ))} (hM_sub : M ⊆ cfOverlapModel ℒ C δ)
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ M) [IsProbabilityMeasure P]
    (hM_tan : MeasureTheory.semiparametricTangentSpace M P = MeasureTheory.zeroMeanL2 P)
    (hφ_memLp : MemLp (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
      (counterfactualMeanParam P)) 2 P := memLp_aipwScore_cfOverlapModel hδ (hM_sub hP)) :
    MeasureTheory.IsCanonicalGradientAt M (scalarToEuclidean1 counterfactualMeanParam) P
      (fun _ : Fin 1 ↦ hφ_memLp.toLp
        (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
          (counterfactualMeanParam P))) := by
  obtain ⟨_, hY_bd, δ', hδ_lt, hδ'_ae⟩ := hM_sub hP
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ_lt
  have hY2 : MemLp (fun z : ℒ × Bool × ℝ ↦ z.2.2) 2 P :=
    MemLp.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable C
      (hY_bd.mono fun _ ho ↦ by rwa [Real.norm_eq_abs])
  have hμ2 : MemLp (fun z : ℒ × Bool × ℝ ↦ cfOutcomeReg P z.1) 2 P :=
    MemLp.of_bound ((measurable_cfOutcomeReg P).comp measurable_fst).aestronglyMeasurable C
      ((abs_cfOutcomeReg_ae_le hδ ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩).mono
        fun _ ho ↦ by rwa [Real.norm_eq_abs])
  have hφ_tan : hφ_memLp.toLp (MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
      (counterfactualMeanParam P)) ∈ MeasureTheory.semiparametricTangentSpace M P := by
    rw [hM_tan]
    simpa only [counterfactualMeanParam_def] using
      MeasureTheory.aipwScore_true_toLp_mem_zeroMeanL2
        (measurable_cfPropensity P) (measurable_cfOutcomeReg P)
        (ae_of_all _ fun o ↦ (cfPropensity_comp_fst P o).symm)
        (hδ'_ae.mono fun o ho ↦
          (cfPropensity_mul_cfOutcomeReg_comp_fst (hδ'_pos.trans_le ho).ne').symm)
        hY2 hμ2 hδ'_pos hδ'_ae
  rw [MeasureTheory.isCanonicalGradientAt_iff]
  refine ⟨fun _ ↦ hφ_tan, fun P_path g hpath ↦ ?_⟩
  have hderiv := tendsto_counterfactualMeanParam_of_hasDQMScoreAt hδ
    ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩
    (hpath.1.mono fun _ ht ↦ hM_sub ht) hpath.2 hφ_memLp
  have hpi : Tendsto (fun t : ℝ ↦ fun _ : Fin 1 ↦
        t⁻¹ * (counterfactualMeanParam (P_path t) - counterfactualMeanParam P)) (𝓝[≠] 0)
      (𝓝 (fun _ : Fin 1 ↦ ⟪hφ_memLp.toLp (MeasureTheory.aipwScore (cfPropensity P)
        (cfOutcomeReg P) (counterfactualMeanParam P)), g⟫_ℝ)) :=
    tendsto_pi_nhds.mpr fun _ ↦ hderiv
  refine (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp hpi).congr'
    (Eventually.of_forall fun t ↦ by ext; simp [scalarToEuclidean1_apply])

/-- Pathwise differentiability and $P$-a.e. influence function characterization of
`counterfactualMeanParam` on subsets `M ⊆ cfOverlapModel ℒ C δ` (`0 ≤ δ`) with tangent space
`zeroMeanL2 P`. -/
theorem influenceFunction_counterfactualMeanParam_of_subset
    {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {M : Set (Measure (ℒ × Bool × ℝ))} (hM_sub : M ⊆ cfOverlapModel ℒ C δ)
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ M) [IsProbabilityMeasure P]
    (hM_tan : MeasureTheory.semiparametricTangentSpace M P = MeasureTheory.zeroMeanL2 P) :
    MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 counterfactualMeanParam) P ∧
      (influenceFunction M counterfactualMeanParam P : ℒ × Bool × ℝ → ℝ) =ᵐ[P]
        MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P)
          (counterfactualMeanParam P) := by
  have hφ_memLp := memLp_aipwScore_cfOverlapModel hδ (hM_sub hP)
  have hcan := isCanonicalGradientAt_counterfactualMeanParam_of_subset hδ hM_sub hP hM_tan hφ_memLp
  refine ⟨hcan.2.isPathwiseDifferentiableAt, ?_⟩
  have h_if_eq : influenceFunction M counterfactualMeanParam P =
      MeasureTheory.canonicalGradient M (scalarToEuclidean1 counterfactualMeanParam) P 0 := rfl
  rw [h_if_eq, ← congrFun hcan.eq_canonicalGradient 0]
  exact hφ_memLp.coeFn_toLp

end CanonicalGradientAndInfluence

/-! ### 2. Mixed bias decomposition and mixed bias property on general covariate spaces -/

section GeneralMixedBiasDecompositions

private lemma memLp_map_of_ae_bound {ℒ : Type*} [MeasurableSpace ℒ]
    {P : Measure (ℒ × Bool × ℝ)} [IsProbabilityMeasure P]
    {f : ℒ × Bool → ℝ} (hf_meas : Measurable f) {B : ℝ}
    (hf_ae : ∀ᵐ o ∂P, |f (cfSubvector o)| ≤ B) :
    MemLp f 2 (P.map cfSubvector) := by
  have hZ_meas : Measurable (cfSubvector (ℒ := ℒ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have : IsFiniteMeasure (P.map (cfSubvector (ℒ := ℒ))) :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ]; exact measure_lt_top P _⟩
  have hS : MeasurableSet {z : ℒ × Bool | |f z| ≤ B} :=
    measurableSet_le (continuous_abs.measurable.comp hf_meas) measurable_const
  exact MemLp.of_bound hf_meas.aestronglyMeasurable B
    (((ae_map_iff hZ_meas.aemeasurable hS).mpr hf_ae).mono fun _ ho ↦ by rwa [Real.norm_eq_abs])

private lemma memLp_subvector_nuisances_of_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    {C δ : ℝ} (hδ : 0 ≤ δ) {P P' : Measure (ℒ × Bool × ℝ)}
    (hP : P ∈ cfOverlapModel ℒ C δ) (hP' : P' ∈ cfOverlapModel ℒ C δ) (hPP' : P ≪ P') :
    MemLp (cfCondOutcomeReg P') 2 (P.map cfSubvector) ∧
      MemLp (cfNuisanceB P') 2 (P.map cfSubvector) := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure P' := hP'.1
  have ha_ae : ∀ᵐ o ∂P, |cfCondOutcomeReg P' (cfSubvector o)| ≤ C :=
    hPP'.ae_le (abs_cfCondOutcomeReg_ae_le hP')
  obtain ⟨_, _, δ', hδ_lt, hδ'_ae⟩ := hP'
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ_lt
  have hb_meas : Measurable (cfNuisanceB P') :=
    (Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const
      measurable_const).div ((measurable_cfPropensity P').comp measurable_fst)
  have hb_ae : ∀ᵐ o ∂P, |cfNuisanceB P' (cfSubvector o)| ≤ δ'⁻¹ := by
    filter_upwards [hPP'.ae_le hδ'_ae] with o ho
    have hπ_pos : 0 < cfPropensity P' o.1 := hδ'_pos.trans_le ho
    rw [cfNuisanceB_apply, cfSubvector_apply, abs_div, abs_of_pos hπ_pos, ← one_div]
    cases o.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero, zero_div]; positivity
    · simp only [↓reduceIte, abs_one]; exact div_le_div₀ zero_le_one le_rfl hδ'_pos ho
  exact ⟨memLp_map_of_ae_bound (measurable_cfCondOutcomeReg P') ha_ae,
    memLp_map_of_ae_bound hb_meas hb_ae⟩

private lemma memLp_cfNuisanceA_of_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    {C δ : ℝ} (hδ : 0 ≤ δ) {P P' : Measure (ℒ × Bool × ℝ)}
    (hP : P ∈ cfOverlapModel ℒ C δ) (hP' : P' ∈ cfOverlapModel ℒ C δ) (hPP' : P ≪ P') :
    MemLp (cfNuisanceA P') 2 (P.map cfSubvector) := by
  have : IsProbabilityMeasure P := hP.1
  exact memLp_map_of_ae_bound ((measurable_cfOutcomeReg P').comp measurable_fst)
    (hPP'.ae_le ((abs_cfOutcomeReg_ae_le hδ hP').mono fun o ho ↦ by
      simpa only [cfNuisanceA_apply, cfSubvector_apply] using ho))

private lemma map_fst_true_le_map_cfSubvector {ℒ : Type*} [MeasurableSpace ℒ]
    {P : Measure (ℒ × Bool × ℝ)} [IsProbabilityMeasure P] {δ' : ℝ} (hδ'_pos : 0 < δ')
    (hδ'_ae : ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1) :
    P.map (fun o : ℒ × Bool × ℝ ↦ (o.1, true)) ≤ (ENNReal.ofReal δ')⁻¹ • P.map cfSubvector := by
  let φ₁ : ℒ × Bool × ℝ → ℒ × Bool := fun o ↦ (o.1, true)
  have hφ₁_meas : Measurable φ₁ := measurable_fst.prodMk measurable_const
  have hZ_meas : Measurable (cfSubvector (ℒ := ℒ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [Measure.le_iff]; intro s hs
  rw [smul_apply, smul_eq_mul, Measure.map_apply hφ₁_meas hs, Measure.map_apply hZ_meas hs]
  let E : Set ℒ := (fun l : ℒ ↦ (l, true)) ⁻¹' s
  have hE : MeasurableSet E := (measurable_id.prodMk measurable_const) hs
  have hE_cov : MeasurableSet[MeasureTheory.covarSigma ℒ] (Prod.fst ⁻¹' E) := ⟨E, hE, rfl⟩
  have hE_amb : MeasurableSet (Prod.fst ⁻¹' E) := covarSigma_le_ambient_gmb ℒ _ hE_cov
  have hπ_int : Integrable (fun o : ℒ × Bool × ℝ ↦ cfPropensity P o.1) P :=
    integrable_condExp.congr (ae_of_all _ fun o ↦ (cfPropensity_comp_fst P o).symm)
  have hZ_pre : MeasurableSet (cfSubvector ⁻¹' s : Set (ℒ × Bool × ℝ)) := hZ_meas hs
  have hle : δ' * P.real (φ₁ ⁻¹' s) ≤ P.real (cfSubvector ⁻¹' s) := calc
    δ' * P.real (φ₁ ⁻¹' s) = ∫ _ in Prod.fst ⁻¹' E, δ' ∂P := by
        rw [show φ₁ ⁻¹' s = Prod.fst ⁻¹' E from rfl, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ o in Prod.fst ⁻¹' E, cfPropensity P o.1 ∂P :=
        setIntegral_mono_ae integrableOn_const hπ_int.integrableOn hδ'_ae
    _ = ∫ o in Prod.fst ⁻¹' E, MeasureTheory.trtInd o ∂P := by
        rw [setIntegral_congr_ae hE_amb (ae_of_all _ fun o _ ↦ cfPropensity_comp_fst P o),
          setIntegral_condExp (covarSigma_le_ambient_gmb ℒ) (integrable_trtInd_gmb P) hE_cov]
    _ ≤ P.real (cfSubvector ⁻¹' s) := by
        rw [← integral_indicator hE_amb, show P.real (cfSubvector ⁻¹' s) =
          ∫ o, (cfSubvector ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) o ∂P by
          rw [integral_indicator hZ_pre, setIntegral_const, smul_eq_mul, mul_one]]
        refine integral_mono ((integrable_trtInd_gmb P).indicator hE_amb)
          ((integrable_const (1 : ℝ)).indicator hZ_pre) fun o ↦ ?_
        by_cases hoE : o ∈ Prod.fst ⁻¹' E
        · rw [Set.indicator_of_mem hoE]
          cases hoa : o.2.1
          · simp only [MeasureTheory.trtInd_def, hoa, Bool.false_eq_true, ↓reduceIte]
            exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) o
          · have hoZ : o ∈ cfSubvector ⁻¹' s := by
              change (o.1, o.2.1) ∈ s; rw [hoa]; exact hoE
            rw [Set.indicator_of_mem hoZ, MeasureTheory.trtInd_def, hoa]; simp
        · rw [Set.indicator_of_notMem hoE]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) o
  have hreal_le : P.real (φ₁ ⁻¹' s) ≤ δ'⁻¹ * P.real (cfSubvector ⁻¹' s) := by
    calc P.real (φ₁ ⁻¹' s) = δ'⁻¹ * (δ' * P.real (φ₁ ⁻¹' s)) := by field_simp [hδ'_pos.ne']
      _ ≤ δ'⁻¹ * P.real (cfSubvector ⁻¹' s) := mul_le_mul_of_nonneg_left hle (by positivity)
  have hofReal := ENNReal.ofReal_le_ofReal hreal_le
  simp only [measureReal_def] at hofReal
  rwa [ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_mul (inv_nonneg.mpr hδ'_pos.le),
    ENNReal.ofReal_inv_of_pos hδ'_pos, ENNReal.ofReal_toReal (measure_ne_top P _)] at hofReal

private lemma riesz_m₁_of_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ} (hδ : 0 ≤ δ)
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) {h : ℒ × Bool → ℝ}
    (hh : MemLp h 2 (P.map cfSubvector)) :
    Integrable (cfM₁ ℒ h) P ∧
      ∫ o, cfM₁ ℒ h o ∂P =
        -∫ o, cfSab o * h (cfSubvector o) * cfNuisanceB P (cfSubvector o) ∂P := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨_, _, δ', hδ_lt, hδ'_ae⟩ := hP
  have hδ'_pos : 0 < δ' := hδ.trans_lt hδ_lt
  let φ₁ : ℒ × Bool × ℝ → ℒ × Bool := fun o ↦ (o.1, true)
  have hφ₁_meas : Measurable φ₁ := measurable_fst.prodMk measurable_const
  have hZ_meas : Measurable (cfSubvector (ℒ := ℒ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h_map_le := map_fst_true_le_map_cfSubvector hδ'_pos hδ'_ae
  have hm₁_int : Integrable (cfM₁ ℒ h) P :=
    (((hh.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hδ'_pos).ne')).mono_measure
      h_map_le).comp_of_map hφ₁_meas.aemeasurable).integrable one_le_two
  refine ⟨hm₁_int, ?_⟩
  let h_m : ℒ × Bool → ℝ := hh.aestronglyMeasurable.mk h
  have hh_ae_Z_P : (fun o ↦ h (cfSubvector o)) =ᵐ[P] fun o ↦ h_m (cfSubvector o) :=
    ae_of_ae_map hZ_meas.aemeasurable hh.aestronglyMeasurable.ae_eq_mk
  have hh_ae_φ₁_P : (fun o ↦ h (φ₁ o)) =ᵐ[P] fun o ↦ h_m (φ₁ o) :=
    ae_of_ae_map hφ₁_meas.aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul h_map_le).ae_le hh.aestronglyMeasurable.ae_eq_mk)
  let u : ℒ × Bool × ℝ → ℝ := fun o ↦ h_m (o.1, true) / cfPropensity P o.1
  have hu_sm : StronglyMeasurable[MeasureTheory.covarSigma ℒ] u := by
    rw [MeasureTheory.covarSigma_def]
    exact (((hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      (measurable_id.prodMk measurable_const)).div (measurable_cfPropensity P)).comp
      (comap_measurable Prod.fst)).stronglyMeasurable
  have hu_trt_int : Integrable (u * MeasureTheory.trtInd) P := by
    refine ((hm₁_int.congr hh_ae_φ₁_P).norm.const_mul δ'⁻¹).mono'
      ((hu_sm.mono (covarSigma_le_ambient_gmb ℒ)).aestronglyMeasurable.mul
        (measurable_trtInd_gmb ℒ).aestronglyMeasurable) ?_
    filter_upwards [hδ'_ae] with o ho
    have hπ_pos : 0 < cfPropensity P o.1 := hδ'_pos.trans_le ho
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hπ_pos,
      abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
    calc |h_m (o.1, true)| / cfPropensity P o.1 * MeasureTheory.trtInd o
        ≤ |h_m (o.1, true)| / δ' * 1 :=
          mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hδ'_pos ho)
            (MeasureTheory.trtInd_le_one o) (MeasureTheory.trtInd_nonneg o) (by positivity)
      _ = δ'⁻¹ * ‖h_m (o.1, true)‖ := by rw [Real.norm_eq_abs, mul_one, div_eq_mul_inv]; ring
  have hce' : P[u * MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] =ᵐ[P]
      fun o ↦ h_m (o.1, true) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hu_sm hu_trt_int
      (integrable_trtInd_gmb P), hδ'_ae] with o ho hπ
    dsimp only [Pi.mul_apply] at ho ⊢
    rw [ho, ← cfPropensity_comp_fst]
    exact div_mul_cancel₀ _ (hδ'_pos.trans_le hπ).ne'
  rw [show (cfM₁ ℒ h : ℒ × Bool × ℝ → ℝ) = fun o ↦ h (φ₁ o) from rfl,
    integral_congr_ae hh_ae_φ₁_P, ← integral_congr_ae hce',
    integral_condExp (covarSigma_le_ambient_gmb ℒ), ← integral_neg]
  refine integral_congr_ae (hh_ae_Z_P.mono fun o ho ↦ ?_)
  dsimp only at ho; dsimp only [Pi.mul_apply, u]
  cases hoa : o.2.1
  · simp [MeasureTheory.trtInd_def, cfNuisanceB_apply, hoa]
  · simp only [MeasureTheory.trtInd_def, hoa, ↓reduceIte, mul_one, cfSab_apply,
      cfSubvector_apply, cfNuisanceB_apply]
    rw [cfSubvector_apply, hoa] at ho; rw [← ho]; ring

private lemma riesz_m₂_of_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ}
    {P : Measure (ℒ × Bool × ℝ)} (hP : P ∈ cfOverlapModel ℒ C δ) {g : ℒ × Bool → ℝ}
    (hg : MemLp g 2 (P.map cfSubvector)) :
    Integrable (cfM₂ ℒ g) P ∧
      ∫ o, cfM₂ ℒ g o ∂P =
        -∫ o, cfSab o * cfCondOutcomeReg P (cfSubvector o) * g (cfSubvector o) ∂P := by
  have : IsProbabilityMeasure P := hP.1
  have hZ_meas : Measurable (cfSubvector (ℒ := ℒ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm₂_int : Integrable (cfM₂ ℒ g) P :=
    (((hg.comp_of_map hZ_meas.aemeasurable).integrable one_le_two).bdd_mul
      (measurable_snd.comp measurable_snd).aestronglyMeasurable
      (hP.2.1.mono fun _ ho ↦ by rwa [Real.norm_eq_abs])).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  refine ⟨hm₂_int, ?_⟩
  let g_m : ℒ × Bool → ℝ := hg.aestronglyMeasurable.mk g
  have hg_ae_P : (fun o ↦ g (cfSubvector o)) =ᵐ[P] fun o ↦ g_m (cfSubvector o) :=
    ae_of_ae_map hZ_meas.aemeasurable hg.aestronglyMeasurable.ae_eq_mk
  let v : ℒ × Bool × ℝ → ℝ := fun o ↦ g_m (cfSubvector o)
  have hv_sm : StronglyMeasurable[MeasureTheory.covarTrtSigma ℒ] v := by
    rw [MeasureTheory.covarTrtSigma_def]
    exact (hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      (comap_measurable cfSubvector)).stronglyMeasurable
  have hv_ae : (v * fun o : ℒ × Bool × ℝ ↦ o.2.2) =ᵐ[P] cfM₂ ℒ g :=
    hg_ae_P.mono fun o ho ↦ by
      dsimp only at ho; dsimp only [Pi.mul_apply, v]
      rw [cfM₂_apply, ← cfSubvector_apply, ← ho]
  have hce' : P[v * fun o : ℒ × Bool × ℝ ↦ o.2.2 | MeasureTheory.covarTrtSigma ℒ] =ᵐ[P]
      fun o ↦ cfCondOutcomeReg P (cfSubvector o) * g (cfSubvector o) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hv_sm (hm₂_int.congr hv_ae.symm)
      (integrable_outcome_of_cfOverlapModel hP), hg_ae_P] with o ho hgo
    dsimp only [Pi.mul_apply] at ho hgo ⊢
    rw [ho, ← cfCondOutcomeReg_comp_subvector, show v o = g_m (cfSubvector o) from rfl,
      ← hgo, mul_comm]
  rw [← integral_congr_ae hv_ae, ← integral_condExp MeasureTheory.covarTrtSigma_le,
    integral_congr_ae hce', ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun o ↦ by simp [cfSab_apply])

private lemma isMixedBiasDecomposition_of_subset_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    {C δ : ℝ} (hδ : 0 ≤ δ) {M : Set (Measure (ℒ × Bool × ℝ))}
    (hM_sub : M ⊆ cfOverlapModel ℒ C δ) (hM_tan : IsNonparametricModel M) :
    IsMixedBiasDecomposition M cfSubvector counterfactualMeanParam cfSab
      (cfCondOutcomeReg (ℒ := ℒ)) (cfNuisanceB (ℒ := ℒ)) (cfM₁ ℒ) (cfM₂ ℒ) 0 := by
  have hZ_meas : Measurable (cfSubvector (ℒ := ℒ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨⟨fun _ hP ↦ (hM_sub hP).1,
      fun P hP _ ↦ (influenceFunction_counterfactualMeanParam_of_subset hδ hM_sub hP
        (hM_tan P hP)).1, ?_⟩,
    fun P hP ↦ memLp_subvector_nuisances_of_cfOverlapModel hδ (hM_sub hP) (hM_sub hP)
      Measure.AbsolutelyContinuous.rfl,
    fun _ _ ↦ integrable_zero _ _ _,
    fun P hP h g hh hg ↦ ?_,
    fun P hP h hh ↦ riesz_m₁_of_cfOverlapModel hδ (hM_sub hP) hh,
    fun P hP g hg ↦ riesz_m₂_of_cfOverlapModel (hM_sub hP) hg⟩
  · intro P hP _
    rcases hM_sub hP with ⟨_, hY_bd, δ', hδ_lt, hδ'_ae⟩
    have h_ae_reg :=
      cfCondOutcomeReg_true_ae_eq_cfOutcomeReg P (integrable_outcome_of_cfOverlapModel
      ⟨inferInstance, hY_bd, δ', hδ_lt, hδ'_ae⟩) (hδ.trans_lt hδ_lt) hδ'_ae
    filter_upwards [(influenceFunction_counterfactualMeanParam_of_subset hδ hM_sub hP
      (hM_tan P hP)).2, h_ae_reg] with o ho hreg
    rw [ho, ← cfMixedBiasScore_true_eq_aipwScore P o, cfM₁_apply, cfM₁_apply, cfNuisanceA_apply,
      hreg]
    cases hoa : o.2.1
    · simp [cfSubvector_apply, cfNuisanceB_apply, hoa]
    · simp only [Pi.zero_apply, cfSubvector_apply, cfNuisanceA_apply, hoa, hreg]
  · have : IsProbabilityMeasure P := (hM_sub hP).1
    have hprod := (hh.comp_of_map hZ_meas.aemeasurable).integrable_mul
      (hg.comp_of_map hZ_meas.aemeasurable)
    exact hprod.neg.congr (ae_of_all _ fun o ↦ by simp [cfSab_apply])

/-- Full linear-map mixed-bias decomposition for `counterfactualMeanParam` on the general
bounded-outcome strict-overlap model `cfOverlapModel ℒ C δ` (`0 ≤ δ`). -/
theorem isMixedBiasDecomposition_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    {C δ : ℝ} (hδ : 0 ≤ δ) :
    IsMixedBiasDecomposition (cfOverlapModel ℒ C δ) cfSubvector counterfactualMeanParam cfSab
      (cfCondOutcomeReg (ℒ := ℒ)) (cfNuisanceB (ℒ := ℒ)) (cfM₁ ℒ) (cfM₂ ℒ) 0 :=
  isMixedBiasDecomposition_of_subset_cfOverlapModel hδ Set.Subset.rfl
    (isNonparametricModel_cfOverlapModel hδ)

/-- Full linear-map mixed-bias decomposition for `counterfactualMeanParam` on the dominated
general-covariate strict-overlap model `cfDominatedOverlapModel ν C δ` (`0 ≤ δ`). -/
theorem isMixedBiasDecomposition_cfDominatedOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) {C δ : ℝ} (hδ : 0 ≤ δ) :
    IsMixedBiasDecomposition (cfDominatedOverlapModel ν C δ) cfSubvector counterfactualMeanParam
      cfSab (cfCondOutcomeReg (ℒ := ℒ)) (cfNuisanceB (ℒ := ℒ)) (cfM₁ ℒ) (cfM₂ ℒ) 0 :=
  isMixedBiasDecomposition_of_subset_cfOverlapModel hδ (fun _ hP ↦ hP.1)
    (isNonparametricModel_cfDominatedOverlapModel ν hδ)

/-- Mixed bias property for `counterfactualMeanParam` on `cfDominatedOverlapModel ν C δ`
(`0 ≤ δ`) with full conditional outcome regression `cfCondOutcomeReg` and `cfNuisanceB`. -/
theorem hasMixedBiasProperty_cfDominatedOverlapModel_condReg {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) {C δ : ℝ} (hδ : 0 ≤ δ) :
    HasMixedBiasProperty (cfDominatedOverlapModel ν C δ) cfSubvector counterfactualMeanParam
      cfSab (cfCondOutcomeReg (ℒ := ℒ)) (cfNuisanceB (ℒ := ℒ)) :=
  (isMixedBiasDecomposition_cfDominatedOverlapModel ν hδ).hasMixedBiasProperty
    (fun _ hP _ hP' ↦ hP.2.1.trans hP'.2.2)
    (fun _ hP _ hP' ↦ memLp_subvector_nuisances_of_cfOverlapModel hδ hP.1 hP'.1
      (hP.2.1.trans hP'.2.2))

/-- Mixed bias property for `counterfactualMeanParam` on `cfDominatedOverlapModel ν C δ`
(`0 ≤ δ`) with treated-arm outcome regression `cfNuisanceA` and inverse propensity
`cfNuisanceB`. -/
theorem hasMixedBiasProperty_cfDominatedOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) {C δ : ℝ} (hδ : 0 ≤ δ) :
    HasMixedBiasProperty (cfDominatedOverlapModel ν C δ) cfSubvector counterfactualMeanParam
      cfSab (cfNuisanceA (ℒ := ℒ)) (cfNuisanceB (ℒ := ℒ)) := by
  have hmb_full := hasMixedBiasProperty_cfDominatedOverlapModel_condReg ν (C := C) hδ
  have hZ_meas : Measurable (cfSubvector (ℒ := ℒ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hab_Z : ∀ P ∈ cfDominatedOverlapModel ν C δ, ∀ P' ∈ cfDominatedOverlapModel ν C δ,
      MemLp (cfNuisanceA P') 2 (P.map (cfSubvector (ℒ := ℒ))) ∧
        MemLp (cfNuisanceB P') 2 (P.map (cfSubvector (ℒ := ℒ))) := fun P hP P' hP' ↦
    ⟨memLp_cfNuisanceA_of_cfOverlapModel hδ hP.1 hP'.1 (hP.2.1.trans hP'.2.2),
      (hmb_full.2.2.1 P hP P' hP').2⟩
  refine ⟨hmb_full.1, hmb_full.2.1, hab_Z, ?_, ?_⟩
  · intro P hP P' hP' _
    have : IsProbabilityMeasure P := hP.1.1
    have hda := ((hab_Z P hP P' hP').1.sub (hab_Z P hP P hP).1).comp_of_map hZ_meas.aemeasurable
    have hdb := ((hab_Z P hP P' hP').2.sub (hab_Z P hP P hP).2).comp_of_map hZ_meas.aemeasurable
    exact ⟨(hmb_full.2.2.2.1 P hP P' hP').1,
      (hda.integrable_mul hdb).neg.congr (ae_of_all _ fun o ↦ by simp [cfSab_apply]; ring)⟩
  · intro P hP P' hP' _
    have : IsProbabilityMeasure P := hP.1.1; have : IsProbabilityMeasure P' := hP'.1.1
    rw [hmb_full.2.2.2.2 P hP P' hP']
    obtain ⟨_, _, δ₁, hδ₁, hδ₁_ae⟩ := hP.1; obtain ⟨_, _, δ₂, hδ₂, hδ₂_ae⟩ := hP'.1
    have h_ae_P := cfCondOutcomeReg_true_ae_eq_cfOutcomeReg P
      (integrable_outcome_of_cfOverlapModel hP.1) (hδ.trans_lt hδ₁) hδ₁_ae
    have h_ae_P' := (hP.2.1.trans hP'.2.2).ae_le (cfCondOutcomeReg_true_ae_eq_cfOutcomeReg P'
      (integrable_outcome_of_cfOverlapModel hP'.1) (hδ.trans_lt hδ₂) hδ₂_ae)
    refine integral_congr_ae ?_
    filter_upwards [h_ae_P, h_ae_P'] with o ho ho'
    cases hoa : o.2.1
    · simp [cfSubvector_apply, cfNuisanceB_apply, hoa]
    · simp only [cfSubvector_apply, hoa, cfNuisanceA_apply]
      rw [show cfCondOutcomeReg P (o.1, true) = cfOutcomeReg P o.1 from ho,
        show cfCondOutcomeReg P' (o.1, true) = cfOutcomeReg P' o.1 from ho']

/-- Membership of `counterfactualMeanParam` in the mixed bias parameter class over
`cfDominatedOverlapModel ν C δ` (`0 ≤ δ`). -/
theorem isMixedBiasParameter_cfDominatedOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) {C δ : ℝ} (hδ : 0 ≤ δ) :
    IsMixedBiasParameter (cfDominatedOverlapModel ν C δ) cfSubvector counterfactualMeanParam :=
  ⟨cfSab, cfNuisanceA, cfNuisanceB, hasMixedBiasProperty_cfDominatedOverlapModel ν hδ⟩

end GeneralMixedBiasDecompositions

/-! ### 3. Continuous-covariate non-vacuity witness on `ℝ × Bool × ℝ` -/

section ContinuousCovariateWitness

/-- Explicit continuous-covariate non-vacuity witness on `ℝ × Bool × ℝ`: with Lebesgue-uniform
covariates on `(0, 1)` (`NullSingletonClass`), fair binary treatment, and covariate-dependent
outcome, `cfDominatedOverlapModel P₀ 1 0` is nonparametric, satisfies `IsMixedBiasDecomposition`
and `HasMixedBiasProperty`, and has non-constant `cfOutcomeReg` and nonzero `influenceFunction`.
-/
theorem exists_continuous_cfDominatedOverlapModel_isMixedBiasDecomposition :
    ∃ (ν P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀),
      MeasureTheory.NullSingletonClass (P₀.map Prod.fst) ∧
      IsNonparametricModel (cfDominatedOverlapModel ν 1 0) ∧
      P₀ ∈ cfDominatedOverlapModel ν 1 0 ∧
      IsMixedBiasDecomposition (cfDominatedOverlapModel ν 1 0) cfSubvector counterfactualMeanParam
        cfSab (cfCondOutcomeReg (ℒ := ℝ)) (cfNuisanceB (ℒ := ℝ)) (cfM₁ ℝ) (cfM₂ ℝ) 0 ∧
      HasMixedBiasProperty (cfDominatedOverlapModel ν 1 0) cfSubvector counterfactualMeanParam
        cfSab (cfNuisanceA (ℒ := ℝ)) (cfNuisanceB (ℒ := ℝ)) ∧
      (∀ᵐ o ∂P₀, cfPropensity P₀ o.1 = 1 / 2) ∧
      (∃ l₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ l₂ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        cfOutcomeReg P₀ l₁ ≠ cfOutcomeReg P₀ l₂) ∧
      (¬ ∃ c : ℝ, (fun o ↦ cfOutcomeReg P₀ o.1) =ᵐ[P₀] fun _ ↦ c) ∧
      influenceFunction (cfDominatedOverlapModel ν 1 0) counterfactualMeanParam P₀ ≠ 0 := by
  let μL : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μA : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμL_prob : IsProbabilityMeasure μL :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hμA_prob : IsProbabilityMeasure μA := ⟨by
    simp [μA, Measure.dirac_apply', ENNReal.inv_two_add_inv_two]⟩
  let f : ℝ → ℝ := fun l ↦ if l < 1 / 2 then 1 else 0
  let Φ : ℝ × Bool → ℝ × Bool × ℝ := fun p ↦ (p.1, p.2, f p.1)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have hΦ_meas : Measurable Φ :=
    measurable_fst.prodMk (measurable_snd.prodMk (hf_meas.comp measurable_fst))
  let P₀ : Measure (ℝ × Bool × ℝ) := (μL.prod μA).map Φ
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h_fst_map : P₀.map Prod.fst = μL := by
    rw [Measure.map_map measurable_fst hΦ_meas, show Prod.fst ∘ Φ = Prod.fst from rfl,
      Measure.map_fst_prod, @measure_univ _ _ μA hμA_prob, one_smul]
  have h_no_atoms : MeasureTheory.NullSingletonClass (P₀.map Prod.fst) := ⟨fun l ↦ by
    rw [h_fst_map, Measure.restrict_apply (measurableSet_singleton l)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton l)⟩
  have h_out_eq : ∀ᵐ o ∂P₀, o.2.2 = f o.1 :=
    (ae_map_iff hΦ_meas.aemeasurable
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (hf_meas.comp measurable_fst))).mpr (ae_of_all _ fun _ ↦ rfl)
  have h_out_bd : ∀ᵐ o ∂P₀, |o.2.2| ≤ 1 := h_out_eq.mono fun o ho ↦ by
    rw [ho]; dsimp [f]; split_ifs <;> norm_num
  have h_prop_ae : ∀ᵐ o ∂P₀, cfPropensity P₀ o.1 = 1 / 2 := by
    have hce : (fun _ : ℝ × Bool × ℝ ↦ (1 / 2 : ℝ)) =ᵐ[P₀]
        P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma ℝ] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (covarSigma_le_ambient_gmb ℝ)
        (integrable_trtInd_gmb P₀) (fun _ _ _ ↦ (integrable_const _).integrableOn)
        (fun t ht _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable
      obtain ⟨E, hE, rfl⟩ := ht
      have h_lhs : ∫ _ in Prod.fst ⁻¹' E, (1 / 2 : ℝ) ∂P₀ = (1 / 2 : ℝ) * μL.real E := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, show P₀.real (Prod.fst ⁻¹' E) = μL.real E from
          by simp [measureReal_def, ← h_fst_map, Measure.map_apply measurable_fst hE]]
      have h_rhs : ∫ o in Prod.fst ⁻¹' E, MeasureTheory.trtInd o ∂P₀ =
          (1 / 2 : ℝ) * μL.real E := by
        rw [setIntegral_map (measurable_fst hE) (measurable_trtInd_gmb ℝ).aestronglyMeasurable
          hΦ_meas.aemeasurable, show Φ ⁻¹' (Prod.fst ⁻¹' E) = Prod.fst ⁻¹' E from rfl,
          ← integral_indicator (measurable_fst hE)]
        have h_int : Integrable ((Prod.fst ⁻¹' E).indicator fun p : ℝ × Bool ↦
            MeasureTheory.trtInd (Φ p)) (μL.prod μA) :=
          integrable_of_bound_gmb (B := 1) (((measurable_trtInd_gmb ℝ).comp hΦ_meas).indicator
            (measurable_fst hE)) fun p ↦ by
            by_cases hp : p ∈ Prod.fst ⁻¹' E
            · simpa [hp] using norm_trtInd_le_one_gmb (Φ p)
            · simp [hp]
        rw [integral_prod _ h_int]
        have h2ne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
        have h_in : ∀ l : ℝ, ∫ a : Bool, (Prod.fst ⁻¹' E).indicator
            (fun p : ℝ × Bool ↦ MeasureTheory.trtInd (Φ p)) (l, a) ∂μA =
            E.indicator (fun _ ↦ (1 / 2 : ℝ)) l := fun l ↦ by
          by_cases hl : l ∈ E
          · have hs1 : (fun a : Bool ↦ (Prod.fst ⁻¹' E).indicator (fun p : ℝ × Bool ↦
                MeasureTheory.trtInd (Φ p)) (l, a)) = fun a ↦ if a then (1 : ℝ) else 0 := by
              ext a; simp [hl, Φ, MeasureTheory.trtInd_def]
            rw [hs1, Set.indicator_of_mem hl, integral_add_measure
                ((integrable_dirac (by simp)).smul_measure h2ne)
                ((integrable_dirac (by simp)).smul_measure h2ne),
              integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
            simp [smul_eq_mul]
          · simp [hl]
        simp_rw [h_in, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
      rw [h_lhs, h_rhs]
    exact hce.symm.mono fun o ho ↦ by simpa only [cfPropensity_comp_fst] using ho
  have h_reg_ae : ∀ᵐ o ∂P₀, cfOutcomeReg P₀ o.1 = f o.1 := by
    have hf_sm : StronglyMeasurable[MeasureTheory.covarSigma ℝ] (fun o : ℝ × Bool × ℝ ↦ f o.1) :=
      (hf_meas.comp (comap_measurable Prod.fst)).stronglyMeasurable
    have hprod_int : Integrable (MeasureTheory.trtInd * fun o : ℝ × Bool × ℝ ↦ f o.1) P₀ :=
      ((integrable_of_bound_gmb (B := 1) (hf_meas.comp measurable_fst) fun _ ↦ by
        dsimp [f]; split_ifs <;> norm_num).bdd_mul (c := 1)
        (measurable_trtInd_gmb ℝ).aestronglyMeasurable
        (ae_of_all _ norm_trtInd_le_one_gmb)).congr (ae_of_all _ fun _ ↦ rfl)
    have hce_pull :=
      condExp_mul_of_stronglyMeasurable_right hf_sm hprod_int (integrable_trtInd_gmb P₀)
    have hce_eq : P₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℝ] =ᵐ[P₀]
        P₀[MeasureTheory.trtInd * fun o ↦ f o.1 | MeasureTheory.covarSigma ℝ] :=
      condExp_congr_ae (h_out_eq.mono fun o ho ↦ by dsimp only [Pi.mul_apply]; rw [ho])
    filter_upwards [h_prop_ae, hce_eq, hce_pull] with o hoπ h1 h2
    have hmul := cfPropensity_mul_cfOutcomeReg_comp_fst
      (by rw [hoπ]; norm_num : cfPropensity P₀ o.1 ≠ 0)
    dsimp only [Pi.mul_apply] at h2
    rw [hoπ, h1, h2, ← cfPropensity_comp_fst, hoπ] at hmul; linarith
  have hP₀_mem : P₀ ∈ cfDominatedOverlapModel P₀ 1 0 :=
    ⟨⟨hP₀_prob, h_out_bd, 1 / 4, by norm_num, h_prop_ae.mono fun o ho ↦ by linarith⟩,
      Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  have h_set_pos : ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
      0 < P₀ {o : ℝ × Bool × ℝ | o.1 ∈ Set.Ioo a b ∧ o.2.1 = false} := fun a b ha hab hb ↦ by
    have hS : MeasurableSet {o : ℝ × Bool × ℝ | o.1 ∈ Set.Ioo a b ∧ o.2.1 = false} :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton false))
    rw [Measure.map_apply hΦ_meas hS, show Φ ⁻¹' {o | o.1 ∈ Set.Ioo a b ∧ o.2.1 = false} =
        Set.Ioo a b ×ˢ {false} from by ext ⟨_, _⟩; simp [Φ], Measure.prod_prod]
    refine ENNReal.mul_pos (by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne') (by simp [μA, Measure.dirac_apply'])
  let S₁ : Set (ℝ × Bool × ℝ) := {o | o.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ o.2.1 = false}
  let S₂ : Set (ℝ × Bool × ℝ) := {o | o.1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ o.2.1 = false}
  have hS₁_pos := h_set_pos 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hS₂_pos := h_set_pos (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  have h_ex : ∀ {S : Set (ℝ × Bool × ℝ)} (q : (ℝ × Bool × ℝ) → Prop),
      0 < P₀ S → (∀ᵐ o ∂P₀, o ∈ S → q o) → ∃ o ∈ S, q o := fun {S} q hpos hae ↦ by
    by_contra! hno
    exact hpos.ne' (measure_mono_null
      (fun o ho ↦ show ¬(o ∈ S → q o) from fun hmem ↦ hno o ho (hmem ho)) (ae_iff.mp hae))
  have h1_ae : ∀ᵐ o ∂P₀, o ∈ S₁ → cfOutcomeReg P₀ o.1 = 1 := h_reg_ae.mono fun o ho hoS ↦ by
    rw [ho]; dsimp [f]; split_ifs with h; exacts [rfl, absurd hoS.1.2 h]
  have h2_ae : ∀ᵐ o ∂P₀, o ∈ S₂ → cfOutcomeReg P₀ o.1 = 0 := h_reg_ae.mono fun o ho hoS ↦ by
    rw [ho]; dsimp [f]; split_ifs with h; exacts [absurd hoS.1.1 (not_lt.mpr h.le), rfl]
  have h_reg_witness : ∃ l₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ l₂ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      cfOutcomeReg P₀ l₁ ≠ cfOutcomeReg P₀ l₂ := by
    obtain ⟨o₁, ho₁, hreg₁⟩ := h_ex (fun o ↦ cfOutcomeReg P₀ o.1 = 1) hS₁_pos h1_ae
    obtain ⟨o₂, ho₂, hreg₂⟩ := h_ex (fun o ↦ cfOutcomeReg P₀ o.1 = 0) hS₂_pos h2_ae
    exact ⟨o₁.1, ho₁.1, o₂.1, ho₂.1, by rw [hreg₁, hreg₂]; norm_num⟩
  have h_not_const : ¬ ∃ c : ℝ, (fun o ↦ cfOutcomeReg P₀ o.1) =ᵐ[P₀] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    obtain ⟨_, _, _, _⟩ := h_ex (fun o ↦ cfOutcomeReg P₀ o.1 = 1 ∧ cfOutcomeReg P₀ o.1 = c)
      hS₁_pos (h1_ae.and hc |>.mono fun o h hoS ↦ ⟨h.1 hoS, h.2⟩)
    obtain ⟨_, _, _, _⟩ := h_ex (fun o ↦ cfOutcomeReg P₀ o.1 = 0 ∧ cfOutcomeReg P₀ o.1 = c)
      hS₂_pos (h2_ae.and hc |>.mono fun o h hoS ↦ ⟨h.1 hoS, h.2⟩)
    linarith
  have h_if_ne :
      influenceFunction (cfDominatedOverlapModel P₀ 1 0) counterfactualMeanParam P₀ ≠ 0 := by
    intro h0
    have h_if0 : (⇑(influenceFunction (cfDominatedOverlapModel P₀ 1 0)
        counterfactualMeanParam P₀) : (ℝ × Bool × ℝ) → ℝ) =ᵐ[P₀] 0 :=
      h0 ▸ Lp.coeFn_zero ℝ 2 P₀
    have h_aipw0 := (influenceFunction_counterfactualMeanParam_of_subset
      (M := cfDominatedOverlapModel P₀ 1 0) (le_refl (0 : ℝ)) (fun _ hP ↦ hP.1) hP₀_mem
      (isNonparametricModel_cfDominatedOverlapModel P₀ (le_refl 0) P₀ hP₀_mem)).2.symm.trans h_if0
    have hS_θ : ∀ {S : Set (ℝ × Bool × ℝ)} {c : ℝ}, 0 < P₀ S → (∀ o ∈ S, o.2.1 = false) →
        (∀ᵐ o ∂P₀, o ∈ S → cfOutcomeReg P₀ o.1 = c) → c - counterfactualMeanParam P₀ = 0 :=
      fun hpos hfalse hc ↦ (h_ex (fun _ ↦ _ - counterfactualMeanParam P₀ = 0) hpos (by
        filter_upwards [h_aipw0, hc] with o haipw hr hoS
        simpa only [MeasureTheory.aipwScore_apply, MeasureTheory.trtInd_def, hfalse o hoS,
          Bool.false_eq_true, ↓reduceIte, zero_div, zero_mul, zero_add,
          hr hoS, Pi.zero_apply] using haipw)).choose_spec.2
    linarith [hS_θ hS₁_pos (fun _ h ↦ h.2) h1_ae, hS_θ hS₂_pos (fun _ h ↦ h.2) h2_ae]
  exact ⟨P₀, P₀, hP₀_prob, h_no_atoms,
    isNonparametricModel_cfDominatedOverlapModel P₀ (le_refl 0), hP₀_mem,
    isMixedBiasDecomposition_cfDominatedOverlapModel P₀ (le_refl 0),
    hasMixedBiasProperty_cfDominatedOverlapModel P₀ (le_refl 0),
    h_prop_ae, h_reg_witness, h_not_const, h_if_ne⟩

end ContinuousCovariateWitness

end Papers.arxiv_2509_22452
