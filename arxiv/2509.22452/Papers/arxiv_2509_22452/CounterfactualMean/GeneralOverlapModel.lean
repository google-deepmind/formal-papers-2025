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

public import Papers.arxiv_2509_22452.CounterfactualMean

import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# General-Covariate Overlap Models and Nonparametric Tangent Space

This module defines bounded-outcome strict-overlap statistical models on general measurable
covariate spaces `(ℒ : Type*) [MeasurableSpace ℒ]` (`cfOverlapModel` and
`cfDominatedOverlapModel`) and proves that both models have maximal tangent space `zeroMeanL2 P`
via truncation and linear tilting.

See `Papers.arxiv_2509_22452.CounterfactualMean.GeneralMixedBias` for the general DQM
pathwise derivative of `counterfactualMeanParam`, the linear-map mixed-bias decomposition and
mixed bias property on `cfOverlapModel` and `cfDominatedOverlapModel`, and the continuous-covariate
non-vacuity witness on `ℝ × Bool × ℝ`.

## Main declarations

- `Papers.arxiv_2509_22452.cfOverlapModel`,
  `Papers.arxiv_2509_22452.cfDominatedOverlapModel`: bounded-outcome strict-overlap probability
  models on `ℒ × Bool × ℝ`.
- `Papers.arxiv_2509_22452.isNonparametricModel_cfOverlapModel`,
  `Papers.arxiv_2509_22452.isNonparametricModel_cfDominatedOverlapModel`: maximal tangent space
  (`zeroMeanL2 P`) via truncation and linear tilting.
-/

public section

namespace Papers.arxiv_2509_22452

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

/-! ### 1. General-covariate overlap models -/

section OverlapModels

/-- The bounded-outcome strict-overlap probability model on `ℒ × Bool × ℝ`: probability measures
$P$ with $|Y| \le C$ $P$-a.e. and propensity $\pi_P(L) \ge \delta' > \delta$ $P$-a.e. for some
$\delta' > \delta$. -/
@[expose] def cfOverlapModel (ℒ : Type*) [MeasurableSpace ℒ] (C δ : ℝ) :
    Set (Measure (ℒ × Bool × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ (∀ᵐ o ∂P, |o.2.2| ≤ C) ∧
    ∃ δ' : ℝ, δ < δ' ∧ ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1}

/-- Definitional equality for `cfOverlapModel`. -/
lemma cfOverlapModel_def (ℒ : Type*) [MeasurableSpace ℒ] (C δ : ℝ) :
    cfOverlapModel ℒ C δ = {P | IsProbabilityMeasure P ∧ (∀ᵐ o ∂P, |o.2.2| ≤ C) ∧
      ∃ δ' : ℝ, δ < δ' ∧ ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1} := rfl

/-- Membership equivalence for `cfOverlapModel`. -/
@[simp, grind =]
theorem mem_cfOverlapModel_iff {ℒ : Type*} [MeasurableSpace ℒ] {C δ : ℝ}
    {P : Measure (ℒ × Bool × ℝ)} :
    P ∈ cfOverlapModel ℒ C δ ↔ IsProbabilityMeasure P ∧ (∀ᵐ o ∂P, |o.2.2| ≤ C) ∧
      ∃ δ' : ℝ, δ < δ' ∧ ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1 := Iff.rfl

/-- The dominated bounded-outcome strict-overlap model on `ℒ × Bool × ℝ` consisting of laws in
`cfOverlapModel ℒ C δ` mutually absolutely continuous with a reference measure `ν`. -/
@[expose] def cfDominatedOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) (C δ : ℝ) : Set (Measure (ℒ × Bool × ℝ)) :=
  {P | P ∈ cfOverlapModel ℒ C δ ∧ P ≪ ν ∧ ν ≪ P}

/-- Definitional equality for `cfDominatedOverlapModel`. -/
lemma cfDominatedOverlapModel_def {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) (C δ : ℝ) :
    cfDominatedOverlapModel ν C δ = {P | P ∈ cfOverlapModel ℒ C δ ∧ P ≪ ν ∧ ν ≪ P} := rfl

/-- Membership equivalence for `cfDominatedOverlapModel`. -/
@[simp, grind =]
theorem mem_cfDominatedOverlapModel_iff {ℒ : Type*} [MeasurableSpace ℒ]
    {ν : Measure (ℒ × Bool × ℝ)} {C δ : ℝ} {P : Measure (ℒ × Bool × ℝ)} :
    P ∈ cfDominatedOverlapModel ν C δ ↔ P ∈ cfOverlapModel ℒ C δ ∧ P ≪ ν ∧ ν ≪ P := Iff.rfl

end OverlapModels

/-! ### 2. Nonparametric tangent spaces via truncation and linear tilting -/

section NonparametricTangentSpace

private lemma measurable_trtInd_gen (ℒ : Type*) [MeasurableSpace ℒ] :
    Measurable (MeasureTheory.trtInd (𝒲 := ℒ)) := by
  change Measurable fun o : ℒ × Bool × ℝ ↦ if o.2.1 then (1 : ℝ) else 0
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    measurable_const measurable_const

private lemma norm_trtInd_le_one_gen {ℒ : Type*} (o : ℒ × Bool × ℝ) :
    ‖MeasureTheory.trtInd o‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (MeasureTheory.trtInd_nonneg o)]
  exact MeasureTheory.trtInd_le_one o

private lemma covarSigma_le_ambient {ℒ : Type*} [MeasurableSpace ℒ] :
    MeasureTheory.covarSigma ℒ ≤ (inferInstance : MeasurableSpace (ℒ × Bool × ℝ)) :=
  MeasureTheory.covarSigma_le_covarTrtSigma.trans MeasureTheory.covarTrtSigma_le

private lemma cfPropensity_withDensity_ge {ℒ : Type*} [MeasurableSpace ℒ]
    {P : Measure (ℒ × Bool × ℝ)} [IsProbabilityMeasure P]
    {ρ : ℒ × Bool × ℝ → ℝ} (hρ_meas : Measurable ρ)
    {a b : ℝ} (ha : 0 < a) (hρ_lo : ∀ o, a ≤ ρ o) (hρ_hi : ∀ o, ρ o ≤ b)
    (hprob : IsProbabilityMeasure (P.withDensity fun o ↦ ENNReal.ofReal (ρ o)))
    {δ' : ℝ} (hδ' : ∀ᵐ o ∂P, δ' ≤ cfPropensity P o.1) :
    ∀ᵐ o ∂(P.withDensity fun o ↦ ENNReal.ofReal (ρ o)),
      (a / b) * δ' ≤ cfPropensity (P.withDensity fun o ↦ ENNReal.ofReal (ρ o)) o.1 := by
  let Q := P.withDensity fun o ↦ ENNReal.ofReal (ρ o)
  have hQ_ac_P : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hP_ac_Q : P ≪ Q := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [withDensity_apply _ hs] at h0
    have hae := (lintegral_eq_zero_iff hρ_meas.ennreal_ofReal).mp h0
    have hempty : ∀ᵐ o ∂(P.restrict s), False := by
      filter_upwards [hae] with o ho
      exact (ENNReal.ofReal_pos.mpr (ha.trans_le (hρ_lo o))).ne' ho
    rw [ae_iff] at hempty
    simpa [Measure.restrict_apply_univ] using hempty
  have hne : Nonempty (ℒ × Bool × ℝ) := nonempty_of_isProbabilityMeasure P
  have hb_pos : 0 < b :=
    ha.trans_le ((hρ_lo (Classical.arbitrary _)).trans (hρ_hi (Classical.arbitrary _)))
  have hρ_lt_top : ∀ᵐ o ∂P, ENNReal.ofReal (ρ o) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hπQ_nonneg_Q : ∀ᵐ o ∂Q, 0 ≤ cfPropensity Q o.1 := by
    have hce := condExp_nonneg (m := MeasureTheory.covarSigma ℒ) (μ := Q)
      (ae_of_all _ fun o ↦ MeasureTheory.trtInd_nonneg o)
    filter_upwards [hce] with o ho
    rwa [cfPropensity_comp_fst]
  have hπQ_nonneg_P : ∀ᵐ o ∂P, 0 ≤ cfPropensity Q o.1 := hP_ac_Q.ae_le hπQ_nonneg_Q
  let S : Set ℒ := {l | cfPropensity Q l < (a / b) * δ'}
  have hS : MeasurableSet S := measurableSet_lt (measurable_cfPropensity Q) measurable_const
  let E : Set (ℒ × Bool × ℝ) := Prod.fst ⁻¹' S
  have hE_cov : MeasurableSet[MeasureTheory.covarSigma ℒ] E := ⟨S, hS, rfl⟩
  have hE : MeasurableSet E := covarSigma_le_ambient _ hE_cov
  have htrt_int_Q : Integrable (MeasureTheory.trtInd (𝒲 := ℒ)) Q :=
    (integrable_const (1 : ℝ)).mono' (measurable_trtInd_gen ℒ).aestronglyMeasurable
      (ae_of_all _ norm_trtInd_le_one_gen)
  have htrt_int_P : Integrable (MeasureTheory.trtInd (𝒲 := ℒ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_trtInd_gen ℒ).aestronglyMeasurable
      (ae_of_all _ norm_trtInd_le_one_gen)
  have hπQ_int_Q : Integrable (fun o ↦ cfPropensity Q o.1) Q :=
    integrable_condExp.congr (ae_of_all _ fun o ↦ (cfPropensity_comp_fst Q o).symm)
  have hπQ_int_P : Integrable (fun o ↦ cfPropensity Q o.1) P := by
    refine Integrable.mono' (g := fun o ↦ a⁻¹ * (ρ o * cfPropensity Q o.1)) ?_
      ((measurable_cfPropensity Q).comp measurable_fst).aestronglyMeasurable ?_
    · have hρπ_int : Integrable (fun o ↦ ρ o * cfPropensity Q o.1) P := by
        have hwd := (integrable_withDensity_iff_integrable_smul₀'
          hρ_meas.ennreal_ofReal.aemeasurable hρ_lt_top).mp hπQ_int_Q
        refine hwd.congr (ae_of_all _ fun o ↦ ?_)
        simp [ENNReal.toReal_ofReal (ha.trans_le (hρ_lo o)).le, smul_eq_mul]
      exact hρπ_int.const_mul a⁻¹
    · filter_upwards [hπQ_nonneg_P] with o ho
      rw [Real.norm_of_nonneg ho]
      have hle : a * cfPropensity Q o.1 ≤ ρ o * cfPropensity Q o.1 :=
        mul_le_mul_of_nonneg_right (hρ_lo o) ho
      calc cfPropensity Q o.1 = a⁻¹ * (a * cfPropensity Q o.1) := by field_simp [ha.ne']
        _ ≤ a⁻¹ * (ρ o * cfPropensity Q o.1) := mul_le_mul_of_nonneg_left hle (by positivity)
  have h_eq1 : ∫ o in E, cfPropensity Q o.1 ∂Q = ∫ o in E, MeasureTheory.trtInd o ∂Q := by
    have hce : ∫ o in E, cfPropensity Q o.1 ∂Q =
        ∫ o in E, Q[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] o ∂Q :=
      setIntegral_congr_ae hE (ae_of_all _ fun o _ ↦ cfPropensity_comp_fst Q o)
    rw [hce, setIntegral_condExp covarSigma_le_ambient htrt_int_Q hE_cov]
  have h_wd_eq : ∀ f : ℒ × Bool × ℝ → ℝ,
      ∫ o in E, f o ∂Q = ∫ o in E, ρ o * f o ∂P := fun f ↦ by
    rw [← integral_indicator hE, ← integral_indicator hE,
      integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal hρ_lt_top]
    refine integral_congr_ae (ae_of_all _ fun o ↦ ?_)
    by_cases ho : o ∈ E <;>
      simp [ho, ENNReal.toReal_ofReal (ha.trans_le (hρ_lo o)).le, smul_eq_mul]
  have h_lhs_le : ∫ o in E, cfPropensity Q o.1 ∂Q ≤ b * ∫ o in E, cfPropensity Q o.1 ∂P := by
    rw [h_wd_eq, ← integral_const_mul]
    have hρπ_int : Integrable (fun o ↦ ρ o * cfPropensity Q o.1) P := by
      refine (hπQ_int_P.const_mul b).mono'
        (hρ_meas.mul ((measurable_cfPropensity Q).comp measurable_fst)).aestronglyMeasurable ?_
      filter_upwards [hπQ_nonneg_P] with o ho
      rw [Real.norm_of_nonneg (mul_nonneg (ha.trans_le (hρ_lo o)).le ho)]
      exact mul_le_mul_of_nonneg_right (hρ_hi o) ho
    refine setIntegral_mono_ae hρπ_int.integrableOn (hπQ_int_P.const_mul b).integrableOn ?_
    filter_upwards [hπQ_nonneg_P] with o ho
    exact mul_le_mul_of_nonneg_right (hρ_hi o) ho
  have h_rhs_ge : a * (δ' * P.real E) ≤ ∫ o in E, MeasureTheory.trtInd o ∂Q := by
    rw [h_wd_eq]
    have hρtrt_int : Integrable (fun o ↦ ρ o * MeasureTheory.trtInd o) P :=
      htrt_int_P.bdd_mul hρ_meas.aestronglyMeasurable (ae_of_all _ fun o ↦ by
        rw [Real.norm_of_nonneg (ha.trans_le (hρ_lo o)).le]; exact hρ_hi o)
    have h1 : a * ∫ o in E, MeasureTheory.trtInd o ∂P ≤
        ∫ o in E, ρ o * MeasureTheory.trtInd o ∂P := by
      rw [← integral_const_mul]
      refine setIntegral_mono (htrt_int_P.const_mul a).integrableOn hρtrt_int.integrableOn
        fun o ↦ mul_le_mul_of_nonneg_right (hρ_lo o) (MeasureTheory.trtInd_nonneg o)
    have h2 : δ' * P.real E ≤ ∫ o in E, MeasureTheory.trtInd o ∂P := by
      rw [← setIntegral_condExp covarSigma_le_ambient htrt_int_P hE_cov]
      have h3 : ∫ o in E, δ' ∂P ≤ ∫ o in E, cfPropensity P o.1 ∂P :=
        setIntegral_mono_ae integrableOn_const
          (integrable_condExp.congr (ae_of_all _ fun o ↦
            (cfPropensity_comp_fst P o).symm)).integrableOn hδ'
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h3
      refine h3.trans_eq (setIntegral_congr_ae hE (ae_of_all _ fun o _ ↦ cfPropensity_comp_fst P o))
    linarith [mul_le_mul_of_nonneg_left h2 ha.le]
  have h_int_ge : ∫ o in E, ((a / b) * δ' - cfPropensity Q o.1) ∂P ≤ 0 := by
    have h4 : (a / b) * δ' * P.real E ≤ ∫ o in E, cfPropensity Q o.1 ∂P := by
      have hmul : a * (δ' * P.real E) ≤ b * ∫ o in E, cfPropensity Q o.1 ∂P := by linarith
      calc (a / b) * δ' * P.real E = (a * (δ' * P.real E)) / b := by ring
        _ ≤ (b * ∫ o in E, cfPropensity Q o.1 ∂P) / b :=
          div_le_div_of_nonneg_right hmul hb_pos.le
        _ = ∫ o in E, cfPropensity Q o.1 ∂P := by field_simp [hb_pos.ne']
    rw [integral_sub integrableOn_const hπQ_int_P.integrableOn, setIntegral_const, smul_eq_mul,
      mul_comm (P.real E)]
    linarith
  have h_pos_on_E : ∀ o ∈ E, 0 < (a / b) * δ' - cfPropensity Q o.1 := fun o ho ↦
    sub_pos.mpr ho
  have hP_E_zero : P E = 0 := by
    have h_nn : ∀ᵐ o ∂(P.restrict E), 0 ≤ (a / b) * δ' - cfPropensity Q o.1 :=
      (ae_restrict_iff' hE).mpr (Eventually.of_forall fun o ho ↦ (h_pos_on_E o ho).le)
    have h_diff_int : Integrable (fun o ↦ (a / b) * δ' - cfPropensity Q o.1) (P.restrict E) :=
      (integrableOn_const (C := (a / b) * δ')).sub hπQ_int_P.integrableOn
    have h_int_0 : ∫ o in E, ((a / b) * δ' - cfPropensity Q o.1) ∂P = 0 :=
      le_antisymm h_int_ge (integral_nonneg_of_ae h_nn)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae h_nn h_diff_int).mp h_int_0
    have hempty : ∀ᵐ o ∂(P.restrict E), False := by
      have hae0' : ∀ᵐ o ∂P, o ∈ E → (a / b) * δ' - cfPropensity Q o.1 = 0 :=
        (ae_restrict_iff' hE).mp hae0
      rw [ae_restrict_iff' hE]
      filter_upwards [hae0'] with o ho0 hoE
      linarith [ho0 hoE, h_pos_on_E o hoE]
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hempty
  have hQ_E_zero : Q E = 0 := hQ_ac_P hP_E_zero
  filter_upwards [compl_mem_ae_iff.mpr hQ_E_zero] with o ho
  exact not_lt.mp (show ¬(o ∈ E) from ho)

private lemma hasModelDQMScoreAt_cfOverlapModel_of_bdd {ℒ : Type*} [MeasurableSpace ℒ]
    {P : Measure (ℒ × Bool × ℝ)} [IsProbabilityMeasure P]
    {C δ : ℝ} (hδ : 0 ≤ δ) (hP : P ∈ cfOverlapModel ℒ C δ)
    {h : ℒ × Bool × ℝ → ℝ} (hh_meas : Measurable h) {B : ℝ} (_hB : 0 ≤ B)
    (hh_bd : ∀ o, |h o| ≤ B) (hh_int0 : ∫ o, h o ∂P = 0)
    (hh_memLp : MemLp h 2 P := MemLp.of_bound hh_meas.aestronglyMeasurable B
      (ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs]; exact hh_bd o)) :
    hh_memLp.toLp h ∈ MeasureTheory.tangentSet (cfOverlapModel ℒ C δ) P ∧
      ∀ (ν : Measure (ℒ × Bool × ℝ)), P ≪ ν → ν ≪ P →
        hh_memLp.toLp h ∈ MeasureTheory.tangentSet (cfDominatedOverlapModel ν C δ) P := by
  obtain ⟨_, hY_bd, δ', hδ_lt, hδ'_prop⟩ := hP
  obtain ⟨r, hr_lt1, hr_lt2⟩ : ∃ r : ℝ, 0 < r ∧ δ < ((1 - r) / (1 + r)) * δ' := by
    have hcont : ContinuousAt (fun u : ℝ ↦ ((1 - u) / (1 + u)) * δ') 0 := by
      fun_prop (disch := norm_num)
    have hlim : Tendsto (fun u : ℝ ↦ ((1 - u) / (1 + u)) * δ') (𝓝 0) (𝓝 δ') := by
      simpa using hcont.tendsto
    have hε_ev : ∀ᶠ u in 𝓝 (0 : ℝ), δ < ((1 - u) / (1 + u)) * δ' :=
      hlim.eventually (lt_mem_nhds hδ_lt)
    obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp hε_ev
    refine ⟨min (ε / 2) (1 / 2), by positivity, ?_⟩
    exact hmem (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  have hr_le_half : ∃ r' : ℝ, 0 < r' ∧ r' ≤ 1 / 2 ∧ δ < ((1 - r') / (1 + r')) * δ' := by
    refine ⟨min r (1 / 2), lt_min hr_lt1 (by norm_num), min_le_right _ _, ?_⟩
    have hδ'_pos : 0 < δ' := hδ.trans_lt hδ_lt
    have hr1 : min r (1 / 2) ≤ r := min_le_left _ _
    have hr_pos : 0 ≤ min r (1 / 2) := (lt_min hr_lt1 (by norm_num)).le
    have h1 : (1 - r) / (1 + r) ≤ (1 - min r (1 / 2)) / (1 + min r (1 / 2)) := by
      have hden1 : 0 < 1 + min r (1 / 2) := by positivity
      have hden2 : 0 < 1 + r := by positivity
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith
    exact hr_lt2.trans_le (mul_le_mul_of_nonneg_right h1 hδ'_pos.le)
  rcases hr_le_half with ⟨r₀, hr₀_pos, hr₀_half, hδ_r₀⟩
  let B₁ : ℝ := max B 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let t₀ : ℝ := r₀ / B₁
  have ht₀_pos : 0 < t₀ := div_pos hr₀_pos hB₁_pos
  let ρ : ℝ → ℒ × Bool × ℝ → ℝ := fun t o ↦
    if |t| < t₀ then 1 + t * h o else 1
  let P_path : ℝ → Measure (ℒ × Bool × ℝ) :=
    fun t ↦ P.withDensity fun o ↦ ENNReal.ofReal (ρ t o)
  have hρ_meas : ∀ t, Measurable (ρ t) := fun t ↦ by
    dsimp [ρ]; split_ifs
    · exact measurable_const.add (measurable_const.mul hh_meas)
    · exact measurable_const
  have hρ_bounds : ∀ t o, 1 - r₀ ≤ ρ t o ∧ ρ t o ≤ 1 + r₀ := fun t o ↦ by
    dsimp [ρ]; split_ifs with ht
    · have hmul : |t * h o| ≤ r₀ := by
        calc |t * h o| = |t| * |h o| := abs_mul t (h o)
          _ ≤ t₀ * B := mul_le_mul ht.le (hh_bd o) (abs_nonneg _) ht₀_pos.le
          _ ≤ t₀ * B₁ := mul_le_mul_of_nonneg_left (le_max_left B 1) ht₀_pos.le
          _ = r₀ := by dsimp [t₀]; field_simp [hB₁_pos.ne']
      obtain ⟨h1, h2⟩ := abs_le.mp hmul
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have ha_pos : 0 < 1 - r₀ := by linarith
  have hb_pos : 0 < 1 + r₀ := by linarith
  have hpath_prob : ∀ t : ℝ, IsProbabilityMeasure (P_path t) := fun t ↦ by
    refine ⟨?_⟩
    have hρ_int : Integrable (ρ t) P := by
      dsimp [ρ]; split_ifs
      · exact (integrable_const 1).add ((hh_memLp.integrable one_le_two).const_mul t)
      · exact integrable_const 1
    have h_int1 : ∫ o, ρ t o ∂P = 1 := by
      dsimp [ρ]; split_ifs
      · rw [integral_add (integrable_const 1) ((hh_memLp.integrable one_le_two).const_mul t),
          integral_const, probReal_univ, one_smul, integral_const_mul, hh_int0, mul_zero, add_zero]
      · simp [probReal_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int
        (ae_of_all _ fun o ↦ (ha_pos.trans_le (hρ_bounds t o).1).le),
      h_int1, ENNReal.ofReal_one]
  have hpath_overlap : ∀ t : ℝ, P_path t ∈ cfOverlapModel ℒ C δ := fun t ↦ by
    have : IsProbabilityMeasure (P_path t) := hpath_prob t
    refine ⟨inferInstance, (withDensity_absolutelyContinuous _ _).ae_le hY_bd,
      ((1 - r₀) / (1 + r₀)) * δ', hδ_r₀, ?_⟩
    exact cfPropensity_withDensity_ge (hρ_meas t) ha_pos (fun o ↦ (hρ_bounds t o).1)
      (fun o ↦ (hρ_bounds t o).2) (hpath_prob t) hδ'_prop
  have hpath0 : P_path 0 = P := by
    have h1 : (fun o ↦ ENNReal.ofReal (ρ 0 o)) = 1 := by
      ext o; simp [ρ, ht₀_pos]
    dsimp only [P_path]; rw [h1, withDensity_one]
  have h_dqm : HasDQMScoreAt P_path P (hh_memLp.toLp h) := by
    refine ⟨hpath0, Eventually.of_forall hpath_prob, ?_⟩
    let Φ : ℝ → ℒ × Bool × ℝ → ℝ := fun t o ↦ t⁻¹ * (√(ρ t o) - 1 - (t / 2) * h o)
    have h_rem_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P (P_path t) t (hh_memLp.toLp h) =
          ∫ o, Φ t o ^ 2 ∂P := by
      filter_upwards [self_mem_nhdsWithin] with t _
      have : IsProbabilityMeasure (P_path t) := hpath_prob t
      rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl
        (withDensity_absolutelyContinuous _ _) t (hh_memLp.toLp h), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_self P,
        Measure.rnDeriv_withDensity P (hρ_meas t).ennreal_ofReal,
        hh_memLp.coeFn_toLp] with o hxP hxQ hcoe
      change P.rnDeriv P o = 1 at hxP
      rw [hxP, hxQ, ENNReal.toReal_one, Real.sqrt_one, mul_one,
        ENNReal.toReal_ofReal (ha_pos.trans_le (hρ_bounds t o).1).le, hcoe]
      dsimp [Φ]; ring
    refine (tendsto_congr' h_rem_eq).mpr ?_
    have h_sqrt_sub_id : ∀ u : ℝ, -1 / 2 ≤ u → √(1 + u) - 1 - u / 2 =
        -(u ^ 2) / (2 * (√(1 + u) + 1) ^ 2) := fun u hu ↦ by
      have hpos : 0 ≤ 1 + u := by linarith
      have hden : √(1 + u) + 1 ≠ 0 := by positivity
      have hsq : (√(1 + u) - 1) * (√(1 + u) + 1) = u := by
        calc (√(1 + u) - 1) * (√(1 + u) + 1) = √(1 + u) ^ 2 - 1 := by ring
          _ = u := by rw [Real.sq_sqrt hpos]; ring
      have h1 : √(1 + u) - 1 = u / (√(1 + u) + 1) := eq_div_of_mul_eq hden hsq
      have h2 : √(1 + u) - 1 - u / 2 = u * (1 - √(1 + u)) / (2 * (√(1 + u) + 1)) := by
        rw [h1]; field_simp [hden]; ring
      rw [h2]
      have h3 : 1 - √(1 + u) = -(√(1 + u) - 1) := by ring
      rw [h3, h1]; field_simp [hden]
    have h_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ o ∂P, ‖Φ t o ^ 2‖ ≤ (B ^ 2) ^ 2 * t₀ ^ 2 + B ^ 4 := by
      filter_upwards
        [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min ht₀_pos zero_lt_one)),
          self_mem_nhdsWithin] with t ht_ball ht_ne
      have hdist : |t| < min t₀ 1 := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp ht_ball
      have ht_lt : |t| < t₀ := hdist.trans_le (min_le_left _ _)
      have ht_le1 : |t| ≤ 1 := (hdist.trans_le (min_le_right _ _)).le
      refine ae_of_all _ fun o ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hρ_eq : ρ t o = 1 + t * h o := by simp [ρ, ht_lt]
      have hu_lo : -1 / 2 ≤ t * h o := by
        have := (hρ_bounds t o).1
        rw [hρ_eq] at this
        linarith
      have hden_ge1 : 1 ≤ 2 * (√(1 + t * h o) + 1) ^ 2 := by
        have := Real.sqrt_nonneg (1 + t * h o)
        nlinarith
      have hΦ_abs : |Φ t o| ≤ |t| * B ^ 2 := by
        have hrew : √(1 + t * h o) - 1 - t / 2 * h o = √(1 + t * h o) - 1 - (t * h o) / 2 := by
          ring
        dsimp [Φ]; rw [hρ_eq, hrew, h_sqrt_sub_id (t * h o) hu_lo]
        have h_eq : t⁻¹ * (-(t * h o) ^ 2 / (2 * (√(1 + t * h o) + 1) ^ 2)) =
            -(t * h o ^ 2) / (2 * (√(1 + t * h o) + 1) ^ 2) := by
          field_simp [ht_ne]
        rw [h_eq, abs_div, abs_neg, abs_mul, abs_pow,
          abs_of_pos (by positivity : 0 < 2 * (√(1 + t * h o) + 1) ^ 2)]
        calc |t| * |h o| ^ 2 / (2 * (√(1 + t * h o) + 1) ^ 2)
            ≤ |t| * |h o| ^ 2 := div_le_self (by positivity) hden_ge1
          _ ≤ |t| * B ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hh_bd o) 2) (abs_nonneg _)
      have ht2_le1 : t ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := mul_le_mul ht_le1 ht_le1 (abs_nonneg t) zero_le_one
        linarith
      calc Φ t o ^ 2 = |Φ t o| ^ 2 := (sq_abs _).symm
        _ ≤ (|t| * B ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΦ_abs 2
        _ = t ^ 2 * B ^ 4 := by rw [mul_pow, sq_abs]; ring
        _ ≤ 1 * B ^ 4 := mul_le_mul_of_nonneg_right ht2_le1 (by positivity)
        _ ≤ (B ^ 2) ^ 2 * t₀ ^ 2 + B ^ 4 := by linarith [sq_nonneg (B ^ 2 * t₀)]
    have hF_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun o ↦ Φ t o ^ 2) P :=
      Eventually.of_forall fun t ↦
        ((measurable_const.mul (((Real.continuous_sqrt.measurable.comp (hρ_meas t)).sub
          measurable_const).sub (measurable_const.mul hh_meas))).pow_const 2).aestronglyMeasurable
    have h_pt_lim : ∀ᵐ o ∂P, Tendsto (fun t ↦ Φ t o ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      refine ae_of_all _ fun o ↦ ?_
      have hlim_abs : Tendsto (fun t : ℝ ↦ |t| * B ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using h1.mul_const (B ^ 2)
      have hΦ_lim : Tendsto (fun t ↦ Φ t o) (𝓝[≠] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| * B ^ 2) ?_ hlim_abs
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) ht₀_pos),
          self_mem_nhdsWithin] with t ht_ball ht_ne
        have ht_lt : |t| < t₀ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht_ball
        have hρ_eq : ρ t o = 1 + t * h o := by simp [ρ, ht_lt]
        have hu_lo : -1 / 2 ≤ t * h o := by
          have := (hρ_bounds t o).1; rw [hρ_eq] at this; linarith
        have hden_ge1 : 1 ≤ 2 * (√(1 + t * h o) + 1) ^ 2 := by
          have := Real.sqrt_nonneg (1 + t * h o); nlinarith
        have hrew : √(1 + t * h o) - 1 - t / 2 * h o = √(1 + t * h o) - 1 - (t * h o) / 2 := by
          ring
        rw [Real.norm_eq_abs]; dsimp [Φ]; rw [hρ_eq, hrew, h_sqrt_sub_id (t * h o) hu_lo]
        have h_eq : t⁻¹ * (-(t * h o) ^ 2 / (2 * (√(1 + t * h o) + 1) ^ 2)) =
            -(t * h o ^ 2) / (2 * (√(1 + t * h o) + 1) ^ 2) := by
          field_simp [ht_ne]
        rw [h_eq, abs_div, abs_neg, abs_mul, abs_pow,
          abs_of_pos (by positivity : 0 < 2 * (√(1 + t * h o) + 1) ^ 2)]
        calc |t| * |h o| ^ 2 / (2 * (√(1 + t * h o) + 1) ^ 2)
            ≤ |t| * |h o| ^ 2 := div_le_self (by positivity) hden_ge1
          _ ≤ |t| * B ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hh_bd o) 2) (abs_nonneg _)
      simpa using hΦ_lim.pow 2
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (B ^ 2) ^ 2 * t₀ ^ 2 + B ^ 4) hF_meas h_bound (integrable_const _) h_pt_lim
  refine ⟨⟨P_path, Eventually.of_forall hpath_overlap, h_dqm⟩, fun ν hPν hνP ↦ ?_⟩
  refine ⟨P_path, Eventually.of_forall fun t ↦ ?_, h_dqm⟩
  have hQ_ac_P : P_path t ≪ P := withDensity_absolutelyContinuous _ _
  have hP_ac_Q : P ≪ P_path t := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [withDensity_apply _ hs] at h0
    have hae := (lintegral_eq_zero_iff (hρ_meas t).ennreal_ofReal).mp h0
    have hempty : ∀ᵐ o ∂(P.restrict s), False := by
      filter_upwards [hae] with o ho
      exact (ENNReal.ofReal_pos.mpr (ha_pos.trans_le (hρ_bounds t o).1)).ne' ho
    rw [ae_iff] at hempty
    simpa [Measure.restrict_apply_univ] using hempty
  exact ⟨hpath_overlap t, hQ_ac_P.trans hPν, hνP.trans hP_ac_Q⟩

private lemma zeroMeanL2_closure_bounded {ℒ : Type*} [MeasurableSpace ℒ]
    {P : Measure (ℒ × Bool × ℝ)} [IsProbabilityMeasure P]
    {M : Set (Measure (ℒ × Bool × ℝ))}
    (h_bdd_mem : ∀ (h : ℒ × Bool × ℝ → ℝ) (_hh_meas : Measurable h) (B : ℝ) (_hB : 0 ≤ B)
      (_hh_bd : ∀ o, |h o| ≤ B) (_hh_int0 : ∫ o, h o ∂P = 0)
      (hh_memLp : MemLp h 2 P),
      hh_memLp.toLp h ∈ MeasureTheory.tangentSet M P) :
    MeasureTheory.semiparametricTangentSpace M P = MeasureTheory.zeroMeanL2 P := by
  refine le_antisymm (MeasureTheory.semiparametricTangentSpace_le_zeroMeanL2 M P) ?_
  intro g hg
  rw [MeasureTheory.semiparametricTangentSpace_def]
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hg_meas : Measurable (g : ℒ × Bool × ℝ → ℝ) := g.1.measurable
  have hg_int0 : ∫ o, g o ∂P = 0 := MeasureTheory.mem_zeroMeanL2_iff.mp hg
  have hg2_int : Integrable (fun o ↦ g o ^ 2) P := (Lp.memLp g).integrable_sq
  let trunc : ℕ → ℒ × Bool × ℝ → ℝ := fun k o ↦ max (-(k : ℝ)) (min (k : ℝ) (g o))
  have htrunc_meas : ∀ k, Measurable (trunc k) := fun k ↦
    measurable_const.max (measurable_const.min hg_meas)
  have htrunc_bd : ∀ k o, |trunc k o| ≤ (k : ℝ) := fun k o ↦ by
    dsimp [trunc]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htrunc_le_abs : ∀ k o, |trunc k o| ≤ |g o| := fun k o ↦ by
    dsimp [trunc]
    rcases le_total (g o) (-(k : ℝ)) with hlo | hlo
    · have h1 : min (k : ℝ) (g o) = g o := min_eq_right (hlo.trans (by linarith))
      rw [h1, max_eq_left hlo, abs_neg, Nat.abs_cast]
      calc (k : ℝ) ≤ -g o := by linarith
        _ ≤ |g o| := neg_le_abs _
    · rw [max_eq_right (le_min (by linarith) hlo)]
      rcases le_total (k : ℝ) (g o) with hhi | hhi
      · rw [min_eq_left hhi, Nat.abs_cast]
        exact hhi.trans (le_abs_self _)
      · rw [min_eq_right hhi]
  let c : ℕ → ℝ := fun k ↦ ∫ o, trunc k o ∂P
  let h : ℕ → ℒ × Bool × ℝ → ℝ := fun k o ↦ trunc k o - c k
  have hc_abs : ∀ k, |c k| ≤ k := fun k ↦ by
    dsimp [c]
    calc |∫ o, trunc k o ∂P| ≤ ∫ o, |trunc k o| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℒ × Bool × ℝ, (k : ℝ) ∂P :=
          integral_mono (Integrable.of_bound (continuous_abs.measurable.comp
            (htrunc_meas k)).aestronglyMeasurable (k : ℝ)
            (ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs, abs_abs]; exact htrunc_bd k o))
            (integrable_const _) (htrunc_bd k)
      _ = k := by simp [probReal_univ]
  have hh_meas : ∀ k, Measurable (h k) := fun k ↦ (htrunc_meas k).sub measurable_const
  have hh_bd : ∀ k o, |h k o| ≤ 2 * (k : ℝ) := fun k o ↦ by
    dsimp [h]
    calc |trunc k o - c k| ≤ |trunc k o| + |c k| := abs_sub _ _
      _ ≤ k + k := add_le_add (htrunc_bd k o) (hc_abs k)
      _ = 2 * (k : ℝ) := by ring
  have hh_int0 : ∀ k, ∫ o, h k o ∂P = 0 := fun k ↦ by
    dsimp [h, c]
    have htr_int : Integrable (trunc k) P :=
      Integrable.of_bound (htrunc_meas k).aestronglyMeasurable k
        (ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs]; exact htrunc_bd k o)
    rw [integral_sub htr_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hh_memLp : ∀ k, MemLp (h k) 2 P := fun k ↦
    MemLp.of_bound (hh_meas k).aestronglyMeasurable (2 * (k : ℝ))
      (ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs]; exact hh_bd k o)
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    rw [← hg_int0]
    refine tendsto_integral_of_dominated_convergence (fun o ↦ |g o|)
      (fun k ↦ (htrunc_meas k).aestronglyMeasurable)
      ((Lp.memLp g).integrable one_le_two).abs
      (fun k ↦ ae_of_all _ fun o ↦ by rw [Real.norm_eq_abs]; exact htrunc_le_abs k o) ?_
    refine ae_of_all _ fun o ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_ge |g o|
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hk_ge : |g o| ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
    obtain ⟨h1, h2⟩ := abs_le.mp hk_ge
    dsimp [trunc]
    rw [min_eq_right h2, max_eq_right h1]
  have hdiff_lim : Tendsto (fun k ↦ ∫ o, (trunc k o - g o) ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun o ↦ 4 * g o ^ 2)
      (fun k ↦ ((htrunc_meas k).sub hg_meas).pow_const 2 |>.aestronglyMeasurable)
      (hg2_int.const_mul 4)
      (fun k ↦ ae_of_all _ fun o ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |trunc k o - g o| ≤ 2 * |g o| := by
          calc |trunc k o - g o| ≤ |trunc k o| + |g o| := abs_sub _ _
            _ ≤ |g o| + |g o| := add_le_add (htrunc_le_abs k o) le_rfl
            _ = 2 * |g o| := by ring
        calc (trunc k o - g o) ^ 2 = |trunc k o - g o| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |g o|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * g o ^ 2 := by rw [mul_pow, sq_abs]; ring)
      (ae_of_all _ fun o ↦ by
        obtain ⟨K, hK⟩ := exists_nat_ge |g o|
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
        have hk_ge : |g o| ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
        obtain ⟨h1, h2⟩ := abs_le.mp hk_ge
        dsimp [trunc]
        rw [min_eq_right h2, max_eq_right h1, sub_self, zero_pow (by decide)])
    simpa only [integral_zero] using hlim.congr (fun k ↦ by rfl)
  have h_norm_lim : Tendsto (fun k ↦ ‖(hh_memLp k).toLp (h k) - g‖ ^ 2) atTop (𝓝 0) := by
    have h_le : ∀ k, 0 ≤ ‖(hh_memLp k).toLp (h k) - g‖ ^ 2 ∧
        ‖(hh_memLp k).toLp (h k) - g‖ ^ 2 ≤
          2 * ∫ o, (trunc k o - g o) ^ 2 ∂P + 2 * c k ^ 2 := fun k ↦ by
      refine ⟨sq_nonneg _, ?_⟩
      have hnorm_eq : ‖(hh_memLp k).toLp (h k) - g‖ ^ 2 =
          ∫ o, (h k o - g o) ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hh_memLp k).toLp (h k)) g,
          (hh_memLp k).coeFn_toLp] with o ho1 ho2
        rw [RCLike.inner_apply, RCLike.conj_to_real, ho1, Pi.sub_apply, ho2]; ring
      rw [hnorm_eq]
      have h_tr_g_int : Integrable (fun o ↦ (trunc k o - g o) ^ 2) P := by
        refine (hg2_int.const_mul 4).mono'
          (((htrunc_meas k).sub hg_meas).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun o ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |trunc k o - g o| ≤ 2 * |g o| := by
          calc |trunc k o - g o| ≤ |trunc k o| + |g o| := abs_sub _ _
            _ ≤ |g o| + |g o| := add_le_add (htrunc_le_abs k o) le_rfl
            _ = 2 * |g o| := by ring
        calc (trunc k o - g o) ^ 2 = |trunc k o - g o| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * |g o|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * g o ^ 2 := by rw [mul_pow, sq_abs]; ring
      have h_pt_sq : ∀ o, (h k o - g o) ^ 2 ≤ 2 * (trunc k o - g o) ^ 2 + 2 * c k ^ 2 := fun o ↦ by
        dsimp [h]; nlinarith [sq_nonneg (trunc k o - g o + c k)]
      have h_int_diff : Integrable (fun o ↦ (h k o - g o) ^ 2) P := by
        have hmem_sub : MemLp (fun o ↦ h k o - g o) 2 P := (hh_memLp k).sub (Lp.memLp g)
        exact hmem_sub.integrable_sq
      calc ∫ o, (h k o - g o) ^ 2 ∂P
          ≤ ∫ o, (2 * (trunc k o - g o) ^ 2 + 2 * c k ^ 2) ∂P :=
            integral_mono h_int_diff
              ((h_tr_g_int.const_mul 2).add (integrable_const (2 * c k ^ 2))) h_pt_sq
        _ = 2 * ∫ o, (trunc k o - g o) ^ 2 ∂P + 2 * c k ^ 2 := by
            rw [integral_add (h_tr_g_int.const_mul 2) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_rhs_lim : Tendsto (fun k ↦ 2 * ∫ o, (trunc k o - g o) ^ 2 ∂P + 2 * c k ^ 2)
        atTop (𝓝 0) := by
      simpa using (hdiff_lim.const_mul 2).add ((hc_lim.pow 2).const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_lim
      (fun k ↦ (h_le k).1) (fun k ↦ (h_le k).2)
  obtain ⟨K, hK⟩ := (h_norm_lim.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  refine ⟨(hh_memLp K).toLp (h K), Submodule.subset_span (h_bdd_mem (h K) (hh_meas K)
    (2 * (K : ℝ)) (by positivity) (hh_bd K) (hh_int0 K) (hh_memLp K)), ?_⟩
  rw [dist_comm, dist_eq_norm]
  by_contra hge
  push Not at hge
  have hsq : ε ^ 2 ≤ ‖(hh_memLp K).toLp (h K) - g‖ ^ 2 :=
    pow_le_pow_left₀ hε.le hge 2
  linarith

/-- The bounded-outcome strict-overlap model `cfOverlapModel ℒ C δ` on any measurable covariate
space `ℒ` is a nonparametric statistical model (`IsNonparametricModel`). -/
theorem isNonparametricModel_cfOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    {C δ : ℝ} (hδ : 0 ≤ δ) :
    IsNonparametricModel (cfOverlapModel ℒ C δ) := by
  intro P hP _
  exact zeroMeanL2_closure_bounded fun h hh_meas B hB hh_bd hh_int0 hh_memLp ↦
    (hasModelDQMScoreAt_cfOverlapModel_of_bdd hδ hP hh_meas hB hh_bd hh_int0 hh_memLp).1

/-- The dominated bounded-outcome strict-overlap model `cfDominatedOverlapModel ν C δ` on any
measurable covariate space `ℒ` is a nonparametric statistical model (`IsNonparametricModel`). -/
theorem isNonparametricModel_cfDominatedOverlapModel {ℒ : Type*} [MeasurableSpace ℒ]
    (ν : Measure (ℒ × Bool × ℝ)) {C δ : ℝ} (hδ : 0 ≤ δ) :
    IsNonparametricModel (cfDominatedOverlapModel ν C δ) := by
  intro P hP _
  exact zeroMeanL2_closure_bounded fun h hh_meas B hB hh_bd hh_int0 hh_memLp ↦
    (hasModelDQMScoreAt_cfOverlapModel_of_bdd hδ hP.1 hh_meas hB hh_bd hh_int0 hh_memLp).2
      ν hP.2.1 hP.2.2

end NonparametricTangentSpace

end Papers.arxiv_2509_22452
