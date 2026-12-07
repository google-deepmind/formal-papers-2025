module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghui Chen, Edward Furman, X. Sheldon
   Lin, "Static marginal expected shortfall: Systemic risk measurement under dependence
   uncertainty", arXiv:2504.19953 (v2), https://arxiv.org/abs/2504.19953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2504_19953.FactorModels
public import Papers.arxiv_2504_19953.LinearConditionalExpectation
public import Papers.arxiv_2504_19953.SharpnessAndErrata

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Lomax MBRM Example 3.2 and Standard Gaussian Unconstrained Bounds (Example 3.1)

Formalization of Example 3.2 (`\label{pareto example}`, Lomax multiplicative background risk
model) and Example 3.1 (`\label{two normal example}`, unconstrained standard normal bounds and
general-coupling lower-bound counterexample) from `MES_under_dependence_uncertainty_v4.tex`
(`arXiv:2504.19953v2`), strictly under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Lomax Distribution and Multiplicative Background Risk Model (Example 3.2) -/

/-- Lomax (Pareto Type II) distribution with shape `α` and scale `σ`. -/
def lomaxMeasure (α σ : ℝ) : Measure ℝ := (paretoMeasure σ α).map (fun x ↦ x - σ)

lemma lomaxMeasure_def (α σ : ℝ) :
    lomaxMeasure α σ = (paretoMeasure σ α).map (fun x ↦ x - σ) := rfl

/-- `lomaxMeasure α σ` is a probability measure whenever `0 < α` and `0 < σ`. -/
theorem isProbabilityMeasure_lomaxMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    IsProbabilityMeasure (lomaxMeasure α σ) := by
  let _ : IsProbabilityMeasure (paretoMeasure σ α) := isProbabilityMeasure_paretoMeasure hσ hα
  rw [lomaxMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun x : ℝ ↦ x - σ).aemeasurable).mpr inferInstance

/-- Closed-form cumulative distribution function of `lomaxMeasure α σ` for `0 < α` and `0 < σ`. -/
theorem cdf_lomaxMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (x : ℝ) :
    cdf (lomaxMeasure α σ) x = if x < 0 then 0 else 1 - (1 + x / σ) ^ (-α) := by
  let _ : IsProbabilityMeasure (paretoMeasure σ α) := isProbabilityMeasure_paretoMeasure hσ hα
  let _ : IsProbabilityMeasure (lomaxMeasure α σ) := isProbabilityMeasure_lomaxMeasure hα hσ
  rw [lomaxMeasure_def, cdf_eq_real,
    map_measureReal_apply (by fun_prop : Measurable fun y : ℝ ↦ y - σ) measurableSet_Iic,
    show (fun y : ℝ ↦ y - σ) ⁻¹' Set.Iic x = Set.Iic (x + σ) by ext y; simp,
    ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq hσ hα (x + σ)]
  by_cases hx : x < 0
  · simp [hx, show x + σ < σ by linarith]
  · have hpos : 0 < x + σ := by linarith [not_lt.mp hx]
    have hrpow : (1 + x / σ) ^ (-α) = (σ / (x + σ)) ^ α := by
      rw [show 1 + x / σ = (x + σ) / σ by field_simp [hσ.ne']; ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    simp [hx, show ¬ x + σ < σ by linarith, hrpow]

/-- Continuity of the cumulative distribution function of `lomaxMeasure α σ`. -/
theorem continuous_cdf_lomaxMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Continuous (cdf (lomaxMeasure α σ)) := by
  have heq : (cdf (lomaxMeasure α σ) : ℝ → ℝ) = fun x ↦ 1 - (1 + max x 0 / σ) ^ (-α) := by
    ext x; rw [cdf_lomaxMeasure hα hσ x]
    by_cases hx : x < 0 <;> [simp [hx, max_eq_right hx.le]; simp [hx, max_eq_left (not_lt.mp hx)]]
  rw [heq]
  refine continuous_const.sub (Continuous.rpow_const
    (continuous_const.add ((continuous_id.max continuous_const).div_const σ)) fun x ↦ Or.inl ?_)
  linarith [div_nonneg (le_max_right x 0) hσ.le]

/-- **Example 3.2 (Lomax MBRM marginal law)**: for independent `Y ~ Gamma(α, 1)` and `Z ~ Exp(1)`
with `0 < α` and `0 < σ`, `σ * Z / Y` has law `lomaxMeasure α σ`. -/
theorem mbrm_lomaxMeasure_law {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ((gammaMeasure α 1).prod (expMeasure 1)).map (fun yz : ℝ × ℝ ↦ σ * yz.2 / yz.1) =
      lomaxMeasure α σ := by
  let Q := (gammaMeasure α 1).prod (expMeasure 1)
  let φ : ℝ × ℝ → ℝ := fun yz ↦ σ * yz.2 / yz.1
  let _ : IsProbabilityMeasure (gammaMeasure α 1) :=
    isProbabilityMeasure_gammaMeasure hα zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hφ : Measurable φ := by fun_prop
  let _ : IsProbabilityMeasure (Q.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (lomaxMeasure α σ) := isProbabilityMeasure_lomaxMeasure hα hσ
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_lomaxMeasure hα hσ x, cdf_eq_real, map_measureReal_apply hφ measurableSet_Iic]
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte]
    have hae_pos : ∀ᵐ yz ∂Q, 0 < yz.1 ∧ 0 < yz.2 := by
      simpa only [Q, expMeasure, Set.mem_prod, Set.mem_Ioi] using
        TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure (a := α) (r := 1) (b := 1) (s := 1)
    have hnull : Q (φ ⁻¹' Set.Iic x) = 0 :=
      measure_mono_null (t := {yz : ℝ × ℝ | ¬ (0 < yz.1 ∧ 0 < yz.2)})
        (fun yz (hyz : φ yz ≤ x) hpos ↦ by linarith [div_pos (mul_pos hσ hpos.2) hpos.1])
        (ae_iff.mp hae_pos)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  · simp only [hx, ↓reduceIte]
    have hx0 : 0 ≤ x := not_lt.mp hx
    have hA_meas : MeasurableSet (φ ⁻¹' Set.Iic x) := measurableSet_Iic.preimage hφ
    rw [← integral_indicator_one hA_meas, integral_prod ((φ ⁻¹' Set.Iic x).indicator 1)
      (by simpa only [Pi.one_def] using (integrable_const (1 : ℝ)).indicator hA_meas)]
    have hinner : ∀ᵐ y ∂gammaMeasure α 1,
        (∫ z, (φ ⁻¹' Set.Iic x).indicator (1 : ℝ × ℝ → ℝ) (y, z) ∂expMeasure 1) =
          1 - Real.exp (-(x / σ) * y) := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α 1] with y hy
      have hsec : (fun z : ℝ ↦ (φ ⁻¹' Set.Iic x).indicator (1 : ℝ × ℝ → ℝ) (y, z)) =
          (Set.Iic (x / σ * y)).indicator (1 : ℝ → ℝ) := by
        ext z; have hiff : σ * z / y ≤ x ↔ z ≤ x / σ * y := by
          rw [div_le_iff₀ hy, ← le_div_iff₀' hσ]; ring_nf
        by_cases hz : z ≤ x / σ * y <;> simp [φ, hz, hiff]
      rw [hsec, integral_indicator_one measurableSet_Iic, ← cdf_eq_real,
        cdf_expMeasure_eq zero_lt_one]
      simp only [mul_nonneg (div_nonneg hx0 hσ.le) hy.le, ↓reduceIte]; ring_nf
    have ht : -(x / σ) < 1 := by linarith [div_nonneg hx0 hσ.le]
    rw [integral_congr_ae hinner, integral_sub (integrable_const 1)
      (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα zero_lt_one ht),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    change 1 - mgf id (gammaMeasure α 1) (-(x / σ)) = 1 - (1 + x / σ) ^ (-α)
    rw [TauCeti.Probability.mgf_id_gammaMeasure hα zero_lt_one ht]; congr 2; ring

private lemma strictMonoOn_cdf_lomaxMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    StrictMonoOn (cdf (lomaxMeasure α σ)) (Set.Ici 0) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
  rw [cdf_lomaxMeasure hα hσ x₁, cdf_lomaxMeasure hα hσ x₂]
  simp only [not_lt.mpr hx₁, not_lt.mpr hx₂, ↓reduceIte]
  linarith [Real.rpow_lt_rpow_of_neg (by linarith [div_nonneg hx₁ hσ.le] : 0 < 1 + x₁ / σ)
    (by linarith [div_lt_div_of_pos_right hlt hσ] : 1 + x₁ / σ < 1 + x₂ / σ)
    (neg_lt_zero.mpr hα)]

/-- Closed-form quantile function of `lomaxMeasure α σ` on `Set.Ioo 0 1` for `0 < α`, `0 < σ`. -/
theorem quantile_lomaxMeasure {α σ u : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (lomaxMeasure α σ).quantile u = σ * ((1 - u) ^ (-1 / α) - 1) := by
  let _ : IsProbabilityMeasure (lomaxMeasure α σ) := isProbabilityMeasure_lomaxMeasure hα hσ
  set q := σ * ((1 - u) ^ (-1 / α) - 1)
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hrpow_gt : 1 < (1 - u) ^ (-1 / α) := by
    simpa using Real.rpow_lt_rpow_of_neg h1u_pos (sub_lt_self 1 hu.1)
      (div_neg_of_neg_of_pos (by norm_num) hα)
  have hq_nonneg : (0 : ℝ) ≤ q := mul_nonneg hσ.le (sub_nonneg.mpr hrpow_gt.le)
  have hq_cdf : cdf (lomaxMeasure α σ) q = u := by
    rw [cdf_lomaxMeasure hα hσ q]; simp only [not_lt.mpr hq_nonneg, ↓reduceIte]
    rw [show 1 + q / σ = (1 - u) ^ (-1 / α) by dsimp only [q]; field_simp [hσ.ne']; ring,
      ← Real.rpow_mul h1u_pos.le, show (-1 / α) * (-α) = 1 by field_simp [hα.ne'], Real.rpow_one]
    ring
  have hr_cdf := Measure.cdf_quantile (lomaxMeasure α σ) (continuous_cdf_lomaxMeasure hα hσ)
    hu.1 hu.2
  have hr_nonneg : (0 : ℝ) ≤ (lomaxMeasure α σ).quantile u := by
    by_contra! hr_neg; rw [cdf_lomaxMeasure hα hσ] at hr_cdf
    simp only [hr_neg, ↓reduceIte] at hr_cdf; linarith [hu.1]
  exact (strictMonoOn_cdf_lomaxMeasure hα hσ).injOn hr_nonneg hq_nonneg (hr_cdf.trans hq_cdf.symm)

/-- `lomaxMeasure α σ` has finite first moment (`Integrable id`) whenever `1 < α` and `0 < σ`. -/
theorem integrable_id_lomaxMeasure {α σ : ℝ} (hα : 1 < α) (hσ : 0 < σ) :
    Integrable id (lomaxMeasure α σ) := by
  let _ : IsProbabilityMeasure (paretoMeasure σ α) :=
    isProbabilityMeasure_paretoMeasure hσ (by linarith)
  rw [lomaxMeasure_def, integrable_map_measure aestronglyMeasurable_id
    (by fun_prop : Measurable fun x : ℝ ↦ x - σ).aemeasurable]
  exact ((TauCeti.Probability.integrable_id_paretoMeasure_iff hσ (by linarith)).mpr hα).sub
    (integrable_const σ)

/-- **Exact Expected Shortfall of `lomaxMeasure α σ`** (Example 3.2). -/
theorem esRisk_lomaxMeasure {α σ p : ℝ} (hα : 1 < α) (hσ : 0 < σ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    esRisk (lomaxMeasure α σ) p id = σ * α * (1 - p) ^ (-1 / α) / (α - 1) - σ := by
  have hα0 : 0 < α := by linarith
  have hr_gt : -1 < -1 / α := by rw [neg_div, neg_lt_neg_iff, div_lt_one hα0]; exact hα
  rw [esRisk_apply, Measure.map_id, setIntegral_congr_fun measurableSet_Ioo
    (fun u hu ↦ quantile_lomaxMeasure hα0 hσ ⟨hp.1.trans hu.1, hu.2⟩),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2.le,
    intervalIntegral.integral_comp_sub_left (a := p) (b := 1)
      (fun v : ℝ ↦ σ * (v ^ (-1 / α) - 1)) 1, sub_self, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hr_gt)
      intervalIntegrable_const, integral_rpow (Or.inl hr_gt), Real.zero_rpow (by linarith),
    sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    Real.rpow_add (sub_pos.mpr hp.2), Real.rpow_one,
    show -1 / α + 1 = (α - 1) / α by field_simp [hα0.ne']; ring]
  field_simp [(sub_pos.mpr hp.2).ne', hα0.ne', (show α - 1 ≠ 0 by linarith)]

/-- **Example 3.2 (unconstrained continuous upper bound for Lomax marginals)**. -/
theorem unconstrainedContUpperBound_lomaxMeasure {d : ℕ} {α : ℝ} {σ : Fin d → ℝ}
    (hα : 1 < α) (hσ : ∀ i, 0 < σ i) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    unconstrainedContUpperBound (fun i ↦ lomaxMeasure α (σ i)) j p =
      σ j * α * (1 - p) ^ (-1 / α) / (α - 1) - σ j := by
  have hα0 : 0 < α := by linarith
  let _ : ∀ i, IsProbabilityMeasure (lomaxMeasure α (σ i)) :=
    fun i ↦ isProbabilityMeasure_lomaxMeasure hα0 (hσ i)
  rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf (fun i ↦ lomaxMeasure α (σ i)) j hp
    (integrable_id_lomaxMeasure hα (hσ j)) (fun i ↦ continuous_cdf_lomaxMeasure hα0 (hσ i)),
    ← Measure.map_id (μ := lomaxMeasure α (σ j)), ← esRisk_apply, esRisk_lomaxMeasure hα (hσ j) hp]

/-- **Exact Left Expected Shortfall of `lomaxMeasure α σ` at level `1 - p`** (Example 3.2). -/
theorem lesRisk_lomaxMeasure {α σ p : ℝ} (hα : 1 < α) (hσ : 0 < σ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    lesRisk (lomaxMeasure α σ) (1 - p) id =
      σ * (α * p ^ (1 - 1 / α) + (1 - α) * p - 1) / ((1 - α) * (1 - p)) := by
  have hα0 : 0 < α := by linarith
  let _ : IsProbabilityMeasure (lomaxMeasure α σ) := isProbabilityMeasure_lomaxMeasure hα0 hσ
  have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hcdf : cdf ((lomaxMeasure α σ).map id) (rvValueAtRisk (lomaxMeasure α σ) (1 - p) id) =
      1 - p := cdf_rvValueAtRisk_eq_of_continuous_cdf
    (by rw [Measure.map_id]; exact continuous_cdf_lomaxMeasure hα0 hσ) hp'
  have hr_gt : -1 < -1 / α := by rw [neg_div, neg_lt_neg_iff, div_lt_one hα0]; exact hα
  rw [lesRisk_def, leftExpectedShortfall_eq_quantile_integral
    (integrable_id_lomaxMeasure hα hσ) hp' hcdf, Measure.map_id,
    setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ quantile_lomaxMeasure hα0 hσ ⟨hu.1, hu.2.trans hp'.2⟩),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp'.1.le,
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - p)
      (fun v : ℝ ↦ σ * (v ^ (-1 / α) - 1)) 1,
    show (1 : ℝ) - (1 - p) = p by ring, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hr_gt)
      intervalIntegrable_const, integral_rpow (Or.inl hr_gt), Real.one_rpow,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, show -1 / α + 1 = 1 - 1 / α by ring]
  nth_rw 2 [show 1 - 1 / α = (α - 1) / α by field_simp [hα0.ne']]
  field_simp [hp'.1.ne', hα0.ne', (show 1 - α ≠ 0 by linarith), (show α - 1 ≠ 0 by linarith)]; ring

/-- **Lower bound on `unconstrainedContLowerBound` for Lomax marginals** (Example 3.2). -/
theorem lesRisk_le_unconstrainedContLowerBound_lomaxMeasure {d : ℕ} {α : ℝ} {σ : Fin d → ℝ}
    (hα : 1 < α) (hσ : ∀ i, 0 < σ i) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    σ j * (α * p ^ (1 - 1 / α) + (1 - α) * p - 1) / ((1 - α) * (1 - p)) ≤
      unconstrainedContLowerBound (fun i ↦ lomaxMeasure α (σ i)) j p := by
  have hα0 : 0 < α := by linarith
  let F : Fin d → Measure ℝ := fun i ↦ lomaxMeasure α (σ i)
  let _ : ∀ i, IsProbabilityMeasure (F i) := fun i ↦ isProbabilityMeasure_lomaxMeasure hα0 (hσ i)
  have hcont : ∀ i, Continuous (cdf (F i)) := fun i ↦ continuous_cdf_lomaxMeasure hα0 (hσ i)
  have hSc_cdf : cdf (unitUniformMeasure.map (aggRisk fun i u ↦ (F i).quantile u))
      (varRisk unitUniformMeasure p (aggRisk fun i u ↦ (F i).quantile u)) = p :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_comonotoneSum F j hcont) hp
  have hne : (unconstrainedContMesSet F j p).Nonempty := by
    refine ⟨mesRisk unitUniformMeasure p (F j).quantile (aggRisk fun i u ↦ (F i).quantile u), ?_⟩
    have h := mem_unconstrainedContMesSet_of_law (fun i ↦ Measure.measurable_quantile (F i)) j
      hSc_cdf
    rwa [show (fun i ↦ unitUniformMeasure.map (F i).quantile) = F from
      funext fun i ↦ map_unitUniform_quantile (F i)] at h
  rw [← lesRisk_lomaxMeasure hα (hσ j) hp]
  exact lesRisk_one_sub_le_unconstrainedContLowerBound_of_continuous_cdf F j hp
    (integrable_id_lomaxMeasure hα (hσ j)) (hcont j) hne

private lemma map_lomax_mbrm_quantile {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    ((gammaMeasure α 1).prod unitUniformMeasure).map
        (fun ω : ℝ × ℝ ↦ s * (expMeasure 1).quantile ω.2 / ω.1) = lomaxMeasure α s := by
  let _ : IsProbabilityMeasure (gammaMeasure α 1) :=
    isProbabilityMeasure_gammaMeasure hα zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hprod : ((gammaMeasure α 1).prod unitUniformMeasure).map
      (Prod.map id (expMeasure 1).quantile) = (gammaMeasure α 1).prod (expMeasure 1) := by
    rw [← Measure.map_prod_map (gammaMeasure α 1) unitUniformMeasure measurable_id
      (Measure.measurable_quantile (expMeasure 1)), Measure.map_id,
      map_unitUniform_quantile (expMeasure 1)]
  rw [show (fun ω : ℝ × ℝ ↦ s * (expMeasure 1).quantile ω.2 / ω.1) =
      (fun yz : ℝ × ℝ ↦ s * yz.2 / yz.1) ∘ Prod.map id (expMeasure 1).quantile from rfl,
    ← Measure.map_map (by fun_prop : Measurable fun yz : ℝ × ℝ ↦ s * yz.2 / yz.1)
      (measurable_id.prodMap (Measure.measurable_quantile (expMeasure 1))),
    hprod, mbrm_lomaxMeasure_law hα hs]

/-- **Example 3.2 (comonotonic Lomax $\mathrm{MBRM}$ upper bound attainment)**
($M_j^{f,\mathrm{cont}}(p) = M_j^{\mathrm{cont}}(p)$). -/
theorem lomax_mbrm_comonotone_mesRisk {d : ℕ} {α : ℝ} {σ : Fin d → ℝ}
    (hα : 1 < α) (hσ : ∀ i, 0 < σ i) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := (gammaMeasure α 1).prod unitUniformMeasure
    let X : Fin d → ℝ × ℝ → ℝ := fun i ω ↦ σ i * (expMeasure 1).quantile ω.2 / ω.1
    (∀ i, P.map (X i) = lomaxMeasure α (σ i)) ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p ∧
    mesRisk P p (X j) (aggRisk X) = σ j * α * (1 - p) ^ (-1 / α) / (α - 1) - σ j ∧
    factorContUpperBound (fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))) j p =
      σ j * α * (1 - p) ^ (-1 / α) / (α - 1) - σ j := by
  intro P X; have hα0 : 0 < α := by linarith
  let _ : IsProbabilityMeasure (gammaMeasure α 1) :=
    isProbabilityMeasure_gammaMeasure hα0 zero_lt_one
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (measurable_const.mul ((Measure.measurable_quantile (expMeasure 1)).comp measurable_snd)).div
      measurable_fst
  have hmap : ∀ i, P.map (X i) = lomaxMeasure α (σ i) := fun i ↦ map_lomax_mbrm_quantile hα0 (hσ i)
  set σSum : ℝ := ∑ i : Fin d, σ i
  have hσSum_pos : 0 < σSum := Finset.sum_pos (fun i _ ↦ hσ i) ⟨j, Finset.mem_univ j⟩
  have hS_eq : aggRisk X = fun ω : ℝ × ℝ ↦ σSum * (expMeasure 1).quantile ω.2 / ω.1 := by
    ext ω; simp [aggRisk_apply, X, σSum, Finset.sum_div, Finset.sum_mul]
  have hS_map : P.map (aggRisk X) = lomaxMeasure α σSum :=
    hS_eq ▸ map_lomax_mbrm_quantile hα0 hσSum_pos
  have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf
      (hS_map ▸ continuous_cdf_lomaxMeasure hα0 hσSum_pos) hp
  have hXj_scale : X j = fun ω ↦ (σ j / σSum) * aggRisk X ω := by
    ext ω; rw [hS_eq]; dsimp only [X]; field_simp [hσSum_pos.ne']
  have hmes : mesRisk P p (X j) (aggRisk X) = σ j * α * (1 - p) ^ (-1 / α) / (α - 1) - σ j := by
    rw [mesRisk_def, hXj_scale, marginalExpectedShortfall_const_mul,
      marginalExpectedShortfall_self_eq_rvExpectedShortfall
        (integrable_of_map_eq_id (measurable_aggRisk hX_meas) hS_map
          (integrable_id_lomaxMeasure hα hσSum_pos))
        hp (by simpa [varRisk_def] using hcdf),
      rvExpectedShortfall_apply, hS_map, ← Measure.map_id (μ := lomaxMeasure α σSum),
      ← rvExpectedShortfall_apply, ← esRisk_def, esRisk_lomaxMeasure hα hσSum_pos hp]
    field_simp [hσSum_pos.ne', (show α - 1 ≠ 0 by linarith)]
  let H : Fin d → Measure (ℝ × ℝ) := fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))
  have hHj_int : Integrable id (H j).fst := by
    rw [fst_map_prodMk P (hX_meas j) measurable_fst, hmap j]
    exact integrable_id_lomaxMeasure hα (hσ j)
  have hmem_f : mesRisk P p (X j) (aggRisk X) ∈ factorContMesSet H j p :=
    mem_factorContMesSet_iff.mpr ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Prod.fst,
      hX_meas, measurable_fst, fun _ ↦ rfl, by simpa [varRisk_def] using hcdf, by rw [mesRisk_def]⟩
  have hle1 := mesRisk_le_factorContUpperBound X Prod.fst hX_meas measurable_fst j hp
    (integrable_of_map_eq_id (hX_meas j) (hmap j) (integrable_id_lomaxMeasure hα (hσ j))) hcdf
  have hle2 := (factorContUpperBound_le_unconstrainedContUpperBound H j hp hHj_int
    ⟨_, hmem_f⟩).trans_eq (by rw [show (fun i ↦ (H i).fst) = fun i ↦ lomaxMeasure α (σ i) from
      funext fun i ↦ (fst_map_prodMk P (hX_meas i) measurable_fst).trans (hmap i),
      unconstrainedContUpperBound_lomaxMeasure hα hσ j hp])
  exact ⟨hmap, hcdf, hmes, le_antisymm hle2 (hmes ▸ hle1)⟩

private lemma not_isCountermonotone_unitUniform_of_Ioo {X Y : ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (x₀ y₀ a₁ b₁ a₂ b₂ : ℝ)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1)
    (h1 : ∀ u ∈ Set.Ioo a₁ b₁, X u < x₀ ∧ Y u < y₀)
    (h2 : ∀ u ∈ Set.Ioo a₂ b₂, x₀ < X u ∧ y₀ < Y u) :
    ¬ IsCountermonotone unitUniformMeasure X Y := by
  rw [isCountermonotone_iff]; rintro ⟨η, _, f, g, hf, hg, heq⟩
  have hfg : Measurable (fun z : ℝ ↦ (f z, g z)) := hf.measurable.prodMk hg.measurable
  have hXY : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hne (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
      (hb : b ≤ 1) (hsub : Set.Ioo a b ⊆ (fun ω ↦ (X ω, Y ω)) ⁻¹' s) :
      η ((fun z ↦ (f z, g z)) ⁻¹' s) ≠ 0 := by
    rw [← Measure.map_apply hfg hs, ← heq, Measure.map_apply hXY hs]
    intro h0; have hr := unitUniform_real_Ioo ha hab.le hb
    rw [measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero] at hr; linarith
  obtain ⟨z₁, hz₁⟩ := nonempty_of_measure_ne_zero
    (hne (Set.Iio x₀ ×ˢ Set.Iio y₀) (measurableSet_Iio.prod measurableSet_Iio)
      a₁ b₁ ha₁ hab₁ hb₁ h1)
  obtain ⟨z₂, hz₂⟩ := nonempty_of_measure_ne_zero
    (hne (Set.Ioi x₀ ×ˢ Set.Ioi y₀) (measurableSet_Ioi.prod measurableSet_Ioi)
      a₂ b₂ ha₂ hab₂ hb₂ h2)
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iio, Set.mem_Ioi] at hz₁ hz₂
  rcases le_total z₁ z₂ with h12 | h21 <;> [linarith [hg h12]; linarith [hf h21]]

/-- **Counterexample to conditional antimonotonicity in Example 3.2** (`α = 2`, `p = 1 / 2`,
`σ = ![1, 2]`). -/
theorem not_isCountermonotone_lomax_mbrm_antimonotone {y : ℝ} (hy : 0 < y) :
    let σ : Fin 2 → ℝ := ![1, 2]
    ¬ IsCountermonotone unitUniformMeasure
      (fun u ↦ σ 0 * (expMeasure 1).quantile u / y)
      (fun u ↦ σ 0 * (expMeasure 1).quantile u / y +
        σ 1 * (expMeasure 1).quantile (1 - u) / y) := by
  intro σ
  let X : ℝ → ℝ := fun u ↦ σ 0 * (expMeasure 1).quantile u / y
  let S : ℝ → ℝ := fun u ↦
    σ 0 * (expMeasure 1).quantile u / y + σ 1 * (expMeasure 1).quantile (1 - u) / y
  have hq_m := Measure.measurable_quantile (expMeasure 1)
  have hX_m : Measurable X := (measurable_const.mul hq_m).div measurable_const
  have hS_m : Measurable S := hX_m.add
    ((measurable_const.mul (hq_m.comp (measurable_const.sub measurable_id))).div measurable_const)
  have heval : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      X u = -Real.log (1 - u) / y ∧ S u = -Real.log ((1 - u) * u ^ 2) / y := fun u hu ↦ by
    have hu1 : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
    have hq1 := TauCeti.Probability.quantile_expMeasure zero_lt_one hu
    have hq2 := TauCeti.Probability.quantile_expMeasure zero_lt_one hu1
    have hlog := Real.log_mul hu1.1.ne' (pow_ne_zero 2 hu.1.ne')
    rw [Real.log_pow] at hlog; push_cast at hlog
    refine ⟨by dsimp only [X, σ]; rw [Matrix.cons_val_zero, one_mul, hq1, div_one], ?_⟩
    dsimp only [S, σ]
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, hq1, hq2,
      sub_sub_cancel, div_one, div_one, ← add_div, hlog]; ring
  refine not_isCountermonotone_unitUniform_of_Ioo hX_m hS_m
    (-Real.log (1 / 20) / y) (-Real.log (1 / 20) / y) (1 / 2) (3 / 4) (19 / 20) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨hXu, hSu⟩ := heval u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlog1 := Real.log_lt_log (by norm_num) (show (1 / 20 : ℝ) < 1 - u by linarith [hu.2])
    have hlog2 := Real.log_lt_log (by norm_num)
      (show (1 / 20 : ℝ) < (1 - u) * u ^ 2 by nlinarith [hu.1, hu.2])
    change X u < _ ∧ S u < _
    exact ⟨by rw [hXu, div_lt_div_iff_of_pos_right hy]; linarith,
      by rw [hSu, div_lt_div_iff_of_pos_right hy]; linarith⟩
  · have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    obtain ⟨hXu, hSu⟩ := heval u hu01
    have hlog1 := Real.log_lt_log (sub_pos.mpr hu.2) (show 1 - u < (1 / 20 : ℝ) by linarith [hu.1])
    have hlog2 := Real.log_lt_log (mul_pos (sub_pos.mpr hu.2) (sq_pos_of_pos hu01.1))
      (show (1 - u) * u ^ 2 < (1 / 20 : ℝ) by nlinarith [hu.1, hu.2, sq_nonneg u])
    change _ < X u ∧ _ < S u
    exact ⟨by rw [hXu, div_lt_div_iff_of_pos_right hy]; linarith,
      by rw [hSu, div_lt_div_iff_of_pos_right hy]; linarith⟩

/-- **Counterexample to unconditional antimonotonicity for Lomax quantile coupling** (`α = 2`,
`p = 1 / 2`, `σ = ![1, 2]`). -/
theorem not_isCountermonotone_lomax_unconstrained_antimonotone :
    ¬ IsCountermonotone unitUniformMeasure
      (fun u ↦ (lomaxMeasure 2 1).quantile (1 - u))
      (fun u ↦ (lomaxMeasure 2 1).quantile (1 - u) + (lomaxMeasure 2 2).quantile u) := by
  let X : ℝ → ℝ := fun u ↦ (lomaxMeasure 2 1).quantile (1 - u)
  let S : ℝ → ℝ := fun u ↦ (lomaxMeasure 2 1).quantile (1 - u) + (lomaxMeasure 2 2).quantile u
  have hX_m : Measurable X :=
    (Measure.measurable_quantile (lomaxMeasure 2 1)).comp (measurable_const.sub measurable_id)
  have hS_m : Measurable S := hX_m.add (Measure.measurable_quantile (lomaxMeasure 2 2))
  have heval : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      X u = u ^ (-1 / 2 : ℝ) - 1 ∧
      S u = u ^ (-1 / 2 : ℝ) + 2 * (1 - u) ^ (-1 / 2 : ℝ) - 3 := fun u hu ↦ by
    have hu1 : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
    have hq1 := quantile_lomaxMeasure (α := 2) (σ := 1) (by norm_num) zero_lt_one hu1
    have hq2 := quantile_lomaxMeasure (α := 2) (σ := 2) (by norm_num) zero_lt_two hu
    rw [sub_sub_cancel, one_mul] at hq1; exact ⟨hq1, by dsimp only [S]; rw [hq1, hq2]; ring⟩
  refine not_isCountermonotone_unitUniform_of_Ioo hX_m hS_m 2 3 (1 / 4) (3 / 4) 0 (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨hXu, hSu⟩ := heval u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hrpow4 : (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt_u : u ^ (-1 / 2 : ℝ) < 2 :=
      (Real.rpow_lt_rpow_of_neg (by norm_num) hu.1 (by norm_num)).trans_eq hrpow4
    have hlt_1u : (1 - u) ^ (-1 / 2 : ℝ) < 2 :=
      (Real.rpow_lt_rpow_of_neg (by norm_num) (by linarith [hu.2]) (by norm_num)).trans_eq hrpow4
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hXu, hSu⟩ := heval u ⟨hu.1, by linarith [hu.2]⟩
    have hrpow16 : (1 / 16 : ℝ) ^ (-1 / 2 : ℝ) = 4 := by
      rw [show (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hgt_u : 4 < u ^ (-1 / 2 : ℝ) :=
      hrpow16.symm.trans_lt (Real.rpow_lt_rpow_of_neg hu.1 hu.2 (by norm_num))
    have hgt_1u : 1 < (1 - u) ^ (-1 / 2 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_neg (by linarith [hu.2] : 0 < 1 - u)
        (by linarith [hu.1] : 1 - u < 1) (by norm_num : (-1 / 2 : ℝ) < 0)
    exact ⟨by linarith, by linarith⟩

/-- **Example 3.2 parameter conditions hold at `d = 2, α = 2, σ = ![1, 2], j = 0, p = 3 / 5`**:
both the unconstrained threshold `σ j * (1 / p - 1) ^ (1 / α + 1) ≤ ∑ i ≠ j, σ i` and the MBRM
threshold `σ j * (1 / p - 1) ≤ ∑ i ≠ j, σ i` are satisfied even though both antimonotone
lower-bound formulas fail. -/
theorem example32_counterexample_params_satisfy_conditions :
    let α : ℝ := 2
    let σ : Fin 2 → ℝ := ![1, 2]
    let j : Fin 2 := 0
    let p : ℝ := 3 / 5
    σ j * (1 / p - 1) ^ (1 / α + 1) ≤ ∑ i ∈ Finset.univ.erase j, σ i ∧
    σ j * (1 / p - 1) ≤ ∑ i ∈ Finset.univ.erase j, σ i := by
  intro α σ j p
  have hsum : ∑ i ∈ Finset.univ.erase j, σ i = 2 := by
    simp [j, σ, Fin.sum_univ_two]
  have h1 : σ j * (1 / p - 1) ^ (1 / α + 1) ≤ 2 := by
    have hpow : (2 / 3 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    simp only [σ, j, α, p, Matrix.cons_val_zero, one_mul]
    norm_num at hpow ⊢
    linarith
  have h2 : σ j * (1 / p - 1) ≤ 2 := by
    simp only [σ, j, p, Matrix.cons_val_zero]; norm_num
  exact ⟨h1.trans_eq hsum.symm, h2.trans_eq hsum.symm⟩

/-- **Refutation of `m_j(p) = LES_{1-p}(X_j)` and `m_j^f(p) = LES_{1-p}(X_j)` in Example 3.2**:
at `d = 2`, `α = 2`, `σ = ![1, 2]`, `j = 0`, and `p = 3 / 5` (where both parameter conditions hold),
`LES_{2/5}(F₀) = 4 - √15 < 75 / 289`, while Markov's inequality on `S ≥ 0` (`E[S] = 3`) forces
`VaR_{3/5}(S) ≤ 15 / 2` and hence `75 / 289 ≤ m₀^{cont}(3 / 5) ≤ m₀^{f,cont}(3 / 5)`. -/
theorem lesRisk_lt_unconstrainedContLowerBound_lomax_counterexample :
    let σ : Fin 2 → ℝ := ![1, 2]
    let F : Fin 2 → Measure ℝ := fun i ↦ lomaxMeasure 2 (σ i)
    let H : Fin 2 → Measure (ℝ × ℝ) := fun i ↦
      ((gammaMeasure 2 1).prod (expMeasure 1)).map (fun yz : ℝ × ℝ ↦ (σ i * yz.2 / yz.1, yz.1))
    let p : ℝ := 3 / 5
    lesRisk (F 0) (1 - p) id = 4 - √15 ∧
    (4 - √15 : ℝ) < 75 / 289 ∧
    75 / 289 ≤ unconstrainedContLowerBound F 0 p ∧
    lesRisk (F 0) (1 - p) id < unconstrainedContLowerBound F 0 p ∧
    lesRisk (F 0) (1 - p) id < factorContLowerBound H 0 p := by
  intro σ F H p
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p], by norm_num [p]⟩
  have hles : lesRisk (F 0) (1 - p) id = 4 - √15 := by
    have h0 := lesRisk_lomaxMeasure (α := 2) (σ := σ 0) (p := p)
      (by norm_num) (hσ 0) hp
    have hsqrt : 5 * (3 / 5 : ℝ) ^ (1 - 1 / (2 : ℝ)) = √15 := by
      rw [show (1 - 1 / (2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
        show (5 : ℝ) * √(3 / 5) = √(5 ^ 2) * √(3 / 5) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      norm_num
    change lesRisk (lomaxMeasure 2 (σ 0)) (1 - p) id = _
    rw [h0]
    simp only [σ, p, Matrix.cons_val_zero]
    rw [show 1 * (2 * (3 / 5 : ℝ) ^ (1 - 1 / (2 : ℝ)) + (1 - 2) * (3 / 5) - 1) /
        ((1 - 2) * (1 - 3 / 5)) = 4 - 5 * (3 / 5 : ℝ) ^ (1 - 1 / (2 : ℝ)) by ring, hsqrt]
  have hnum : (4 - √15 : ℝ) < 75 / 289 := by
    have hsq15 : (√15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ √(15 : ℝ) := Real.sqrt_nonneg 15
    nlinarith
  have hF_prob : ∀ i : Fin 2, IsProbabilityMeasure (F i) :=
    fun i ↦ isProbabilityMeasure_lomaxMeasure (by norm_num) (hσ i)
  have hF_cont : ∀ i : Fin 2, Continuous (cdf (F i)) :=
    fun i ↦ continuous_cdf_lomaxMeasure (by norm_num) (hσ i)
  have hF0_int : Integrable id (F 0) := integrable_id_lomaxMeasure (by norm_num) (hσ 0)
  have hne_u : (unconstrainedContMesSet F 0 p).Nonempty := by
    refine ⟨mesRisk unitUniformMeasure p (F 0).quantile
      (aggRisk fun i u ↦ (F i).quantile u), ?_⟩
    have hcdf_c : cdf (unitUniformMeasure.map (aggRisk fun i u ↦ (F i).quantile u))
        (varRisk unitUniformMeasure p (aggRisk fun i u ↦ (F i).quantile u)) = p :=
      cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_comonotoneSum F 0 hF_cont) hp
    have h := mem_unconstrainedContMesSet_of_law (fun i ↦ Measure.measurable_quantile (F i)) 0
      hcdf_c
    rwa [show (fun i ↦ unitUniformMeasure.map (F i).quantile) = F from
      funext fun i ↦ map_unitUniform_quantile (F i)] at h
  have hmean_lomax : ∀ s : ℝ, 0 < s → ∫ x : ℝ, id x ∂(lomaxMeasure 2 s) = s := fun s hs ↦ by
    let _ : IsProbabilityMeasure (paretoMeasure s 2) :=
      isProbabilityMeasure_paretoMeasure hs (by norm_num)
    have hint_p : Integrable (fun x : ℝ ↦ x) (paretoMeasure s 2) :=
      (TauCeti.Probability.integrable_id_paretoMeasure_iff hs (by norm_num)).mpr (by norm_num)
    rw [lomaxMeasure_def, integral_map (by fun_prop : Measurable fun x : ℝ ↦ x - s).aemeasurable
      aestronglyMeasurable_id]
    change ∫ x : ℝ, (x - s) ∂(paretoMeasure s 2) = s
    rw [integral_sub hint_p (integrable_const s),
      show (∫ x : ℝ, x ∂paretoMeasure s 2) = 2 * s / (2 - 1) from
        TauCeti.Probability.integral_id_paretoMeasure hs (by norm_num),
      integral_const, probReal_univ, smul_eq_mul]
    ring
  have hlb_u : 75 / 289 ≤ unconstrainedContLowerBound F 0 p := by
    rw [unconstrainedContLowerBound_def]
    refine le_csInf hne_u ?_
    rintro r ⟨Ω, _, P, hP, X, hX, hmap, hcdf, rfl⟩
    have hX_int : ∀ i : Fin 2, Integrable (X i) P :=
      fun i ↦ integrable_of_map_eq_id (hX i) (hmap i) (integrable_id_lomaxMeasure (by norm_num)
        (hσ i))
    have hae_nn : ∀ i : Fin 2, ∀ᵐ ω ∂P, 0 ≤ X i ω := fun i ↦ by
      refine ae_of_ae_map (hX i).aemeasurable ?_
      rw [hmap i]
      change ∀ᵐ y ∂(lomaxMeasure 2 (σ i)), 0 ≤ y
      rw [lomaxMeasure_def, ae_map_iff
        (by fun_prop : Measurable fun x : ℝ ↦ x - σ i).aemeasurable measurableSet_Ici]
      exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici (σ i) 2).mono fun x hx ↦
        sub_nonneg.mpr hx
    have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX
    have hS_eq : aggRisk X = fun ω ↦ X 0 ω + X 1 ω := by
      ext ω; simp [aggRisk_apply, Fin.sum_univ_two]
    have hS_int : Integrable (aggRisk X) P := by
      rw [hS_eq]; exact (hX_int 0).add (hX_int 1)
    have hS_nn : ∀ᵐ ω ∂P, 0 ≤ aggRisk X ω := by
      filter_upwards [hae_nn 0, hae_nn 1] with ω h0 h1
      rw [hS_eq]; exact add_nonneg h0 h1
    have hX_mean : ∀ i : Fin 2, ∫ ω, X i ω ∂P = σ i := fun i ↦ by
      rw [show ∫ ω, X i ω ∂P = ∫ x : ℝ, id x ∂(P.map (X i)) from
          (integral_map (hX i).aemeasurable aestronglyMeasurable_id).symm,
        hmap i]
      exact hmean_lomax (σ i) (hσ i)
    have hS_mean : ∫ ω, aggRisk X ω ∂P = 3 := by
      rw [hS_eq, integral_add (hX_int 0) (hX_int 1), hX_mean 0, hX_mean 1]
      simp [σ]; norm_num
    set v : ℝ := rvValueAtRisk P p (aggRisk X)
    let E : Set Ω := aggRisk X ⁻¹' Set.Ioi v
    have hE_m : MeasurableSet E := hS_m measurableSet_Ioi
    have hE_real : P.real E = 2 / 5 := by
      rw [← map_measureReal_apply hS_m measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]
      norm_num [p]
    have hv_le : v ≤ 15 / 2 := by
      have hv_mul : (2 / 5 : ℝ) * v ≤ ∫ ω in E, aggRisk X ω ∂P := by
        have hconst : ∫ _ω in E, v ∂P = (2 / 5 : ℝ) * v := by
          rw [setIntegral_const, hE_real, smul_eq_mul]
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (C := v) (measure_ne_top P E))
          hS_int.integrableOn hE_m fun ω hω ↦ (Set.mem_Ioi.mp (Set.mem_preimage.mp hω)).le
      have hset_le : ∫ ω in E, aggRisk X ω ∂P ≤ ∫ ω, aggRisk X ω ∂P :=
        setIntegral_le_integral hS_int hS_nn
      linarith
    let A0 : Set Ω := X 0 ⁻¹' Set.Ioi (15 / 2)
    have hA0_m : MeasurableSet A0 := (hX 0) measurableSet_Ioi
    have hA0_real : P.real A0 = 4 / 289 := by
      rw [← map_measureReal_apply (hX 0) measurableSet_Ioi, hmap 0,
        Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_lomaxMeasure (by norm_num) (hσ 0)]
      have hnot : ¬ (15 / 2 : ℝ) < 0 := by norm_num
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
        show (1 + (15 / 2 : ℝ) / σ 0) ^ (-(2 : ℝ)) = 4 / 289 from by
          rw [show σ 0 = 1 by simp [σ], show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num,
            Real.rpow_intCast]
          norm_num]
      ring
    have hint_A0 : ∫ ω in E, X 0 ω ∂P ≥ 30 / 289 := by
      have hle := integral_mono_ae ((integrable_const (15 / 2 : ℝ)).indicator hA0_m)
        ((hX_int 0).indicator hE_m) (by
          filter_upwards [hae_nn 0, hae_nn 1] with ω h0 h1
          by_cases hA : ω ∈ A0
          · have hgt : 15 / 2 < X 0 ω := hA
            have hE : ω ∈ E := by
              simp only [E, Set.mem_preimage, Set.mem_Ioi, hS_eq]
              linarith
            simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hE]
            exact hgt.le
          · simp only [Set.indicator_of_notMem hA]
            exact Set.indicator_nonneg (fun _ _ ↦ h0) _)
      rw [integral_indicator hA0_m, setIntegral_const, hA0_real, smul_eq_mul,
        integral_indicator hE_m] at hle
      linarith
    rw [marginalExpectedShortfall_apply, integral_cond_eq_inv_mul_setIntegral, hE_real]
    linarith
  have hH_fst : (fun i : Fin 2 ↦ (H i).fst) = F := funext fun i ↦ by
    let _ : IsProbabilityMeasure (gammaMeasure (2 : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
    have hm1 : Measurable (fun yz : ℝ × ℝ ↦ σ i * yz.2 / yz.1) := by fun_prop
    rw [show H i = ((gammaMeasure 2 1).prod (expMeasure 1)).map
        (fun yz : ℝ × ℝ ↦ (σ i * yz.2 / yz.1, yz.1)) from rfl,
      fst_map_prodMk _ hm1 measurable_fst, mbrm_lomaxMeasure_law (by norm_num) (hσ i)]
  have hne_f : (factorContMesSet H 0 p).Nonempty := by
    let P_mbrm := (gammaMeasure (2 : ℝ) 1).prod unitUniformMeasure
    let X_mbrm : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ σ i * (expMeasure 1).quantile ω.2 / ω.1
    let _ : IsProbabilityMeasure (gammaMeasure (2 : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
    have hX_mbrm : ∀ i : Fin 2, Measurable (X_mbrm i) := fun i ↦
      (measurable_const.mul ((Measure.measurable_quantile (expMeasure 1)).comp measurable_snd)).div
        measurable_fst
    obtain ⟨_, hcdf_mbrm, _, _⟩ := lomax_mbrm_comonotone_mesRisk (d := 2) (α := 2) (σ := σ)
      (by norm_num) hσ 0 hp
    have hH_mbrm : ∀ i : Fin 2, P_mbrm.map (fun ω ↦ (X_mbrm i ω, ω.1)) = H i := fun i ↦ by
      have hprod : P_mbrm.map (Prod.map id (expMeasure 1).quantile) =
          (gammaMeasure 2 1).prod (expMeasure 1) := by
        rw [← Measure.map_prod_map (gammaMeasure 2 1) unitUniformMeasure measurable_id
          (Measure.measurable_quantile (expMeasure 1)), Measure.map_id,
          map_unitUniform_quantile (expMeasure 1)]
      rw [show (fun ω : ℝ × ℝ ↦ (X_mbrm i ω, ω.1)) =
          (fun yz : ℝ × ℝ ↦ (σ i * yz.2 / yz.1, yz.1)) ∘ Prod.map id (expMeasure 1).quantile
          from rfl,
        ← Measure.map_map (by fun_prop : Measurable fun yz : ℝ × ℝ ↦ (σ i * yz.2 / yz.1, yz.1))
          (measurable_id.prodMap (Measure.measurable_quantile (expMeasure 1))),
        hprod]
    refine ⟨mesRisk P_mbrm p (X_mbrm 0) (aggRisk X_mbrm), mem_factorContMesSet_iff.mpr ?_⟩
    exact ⟨ℝ × ℝ, inferInstance, P_mbrm, inferInstance, X_mbrm, Prod.fst, hX_mbrm, measurable_fst,
      hH_mbrm, by simpa [varRisk_def] using hcdf_mbrm, by rw [mesRisk_def]⟩
  have hle_uf : unconstrainedContLowerBound F 0 p ≤ factorContLowerBound H 0 p := by
    have h := unconstrainedContLowerBound_le_factorContLowerBound H 0 hp
      (by rw [show (H 0).fst = F 0 from congrFun hH_fst 0]; exact hF0_int) hne_f
    rwa [hH_fst] at h
  exact ⟨hles, hnum, hlb_u, by linarith, by linarith⟩

/-! ### 2. Standard Gaussian Unconstrained Bounds and Lower-Bound Counterexample (Example 3.1) -/

private lemma integrable_id_gaussianReal_std : Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma continuous_cdf_gaussianReal_std : Continuous (cdf (gaussianReal 0 1)) := by
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  exact continuous_cdf_of_nullSingletonClass (gaussianReal 0 1)

/-- **Example 3.1 (unconstrained continuous upper bound for standard normal marginals)**. -/
theorem unconstrainedContUpperBound_gaussianReal_std {d : ℕ} (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    unconstrainedContUpperBound (fun _ : Fin d ↦ gaussianReal 0 1) j p =
      gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
  rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf (fun _ ↦ gaussianReal 0 1) j hp
    integrable_id_gaussianReal_std (fun _ ↦ continuous_cdf_gaussianReal_std),
    ← expectedShortfall_apply, rvExpectedShortfall_gaussianReal 0 1 hp]; simp

private lemma mesRisk_map_measurable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) {φ : Ω → Ω'} (hφ : Measurable φ) {X S : Ω' → ℝ}
    (hX : Measurable X) (hS : Measurable S) (p : ℝ) :
    mesRisk (P.map φ) p X S = mesRisk P p (X ∘ φ) (S ∘ φ) := by
  have hvar : rvValueAtRisk (P.map φ) p S = rvValueAtRisk P p (S ∘ φ) := by
    rw [rvValueAtRisk_apply, rvValueAtRisk_apply, Measure.map_map hS hφ]
  have hB : MeasurableSet (S ⁻¹' Set.Ioi (rvValueAtRisk (P.map φ) p S)) :=
    measurableSet_Ioi.preimage hS
  rw [mesRisk_apply, mesRisk_apply, hvar, integral_cond_eq_inv_mul_setIntegral,
    integral_cond_eq_inv_mul_setIntegral, ← hvar, map_measureReal_apply hφ hB,
    setIntegral_map hB hX.aestronglyMeasurable hφ.aemeasurable]; rfl

/-- **Example 3.1 (bivariate normal family $\mathrm{MES}$ formula)** for standard normal marginals
and correlation `ρ ∈ Set.Ioo (-1) 1`. -/
theorem bivariateNormal_std_mesRisk_eq {ρ p : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 1 ρ)
    let X₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 0
    let X₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ω ↦ ω 1
    P.map X₀ = gaussianReal 0 1 ∧
    P.map X₁ = gaussianReal 0 1 ∧
    P.map (fun ω ↦ WithLp.toLp 2 ![X₀ ω, X₀ ω + X₁ ω]) =
      multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 (√(2 * (1 + ρ))) (√((1 + ρ) / 2))) ∧
    mesRisk P p X₀ (fun ω ↦ X₀ ω + X₁ ω) =
      √((1 + ρ) / 2) * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) ∧
    0 < mesRisk P p X₀ (fun ω ↦ X₀ ω + X₁ ω) := by
  intro P X₀ X₁
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨hρ.1.le, hρ.2.le⟩
  have hCov : (bivariateNormalCov 1 1 ρ).PosSemidef := posSemidef_bivariateNormalCov 1 1 hρ_abs
  have h1ρ_pos : 0 < 1 + ρ := by linarith [hρ.1]
  set σS := √(2 * (1 + ρ)); set ρS := √((1 + ρ) / 2)
  have hσS_pos : 0 < σS := Real.sqrt_pos.mpr (by positivity)
  have hρS_pos : 0 < ρS := Real.sqrt_pos.mpr (by positivity)
  have hρS_abs : |ρS| ≤ 1 := by
    rw [abs_of_pos hρS_pos]
    exact (Real.sqrt_le_sqrt (show (1 + ρ) / 2 ≤ 1 by linarith [hρ.2])).trans_eq Real.sqrt_one
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ WithLp.toLp 2 ![X₀ ω, X₀ ω + X₁ ω]
  have hφ_eq : φ = fun x ↦ (Matrix.toEuclideanLin L) x + 0 := by
    ext ω i; fin_cases i <;> simp [φ, L, X₀, X₁, Matrix.mulVec] <;> rfl
  have hm_eq : (Matrix.toEuclideanLin L) (bivariateNormalMean 0 0) + 0 =
      bivariateNormalMean 0 0 := by ext i; fin_cases i <;> simp [L, bivariateNormalMean_def]
  have hprod_sqrt : ρS * σS = 1 + ρ := by
    dsimp only [ρS, σS]
    rw [← Real.sqrt_mul (by positivity), show (1 + ρ) / 2 * (2 * (1 + ρ)) = (1 + ρ) ^ 2 by ring,
      Real.sqrt_sq h1ρ_pos.le]
  have hcov_eq : L * bivariateNormalCov 1 1 ρ * L.transpose = bivariateNormalCov 1 σS ρS := by
    have hσS_sq : σS ^ 2 = 2 * (1 + ρ) := Real.sq_sqrt (by positivity)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, L, bivariateNormalCov_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, hprod_sqrt, hσS_sq] <;> ring
  have hmap_pair : P.map φ =
      multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 σS ρS) := by
    rw [hφ_eq, TauCeti.Probability.map_affine_multivariateGaussian (bivariateNormalMean 0 0)
      hCov L 0, hm_eq, hcov_eq]
  have hφ_meas : Measurable φ := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> dsimp [X₀, X₁] <;> fun_prop)
  have hmes_eq : mesRisk P p X₀ (fun ω ↦ X₀ ω + X₁ ω) =
      ρS * (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)) := by
    change mesRisk P p ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘ φ)
      ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ φ) = _
    rw [← mesRisk_map_measurable P hφ_meas
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) p, hmap_pair]
    simpa [mul_div_assoc] using bivariateNormal_mesRisk_explicit 0 0 1 hσS_pos hρS_abs hp
  have hm0 := (measurePreserving_eval_multivariateGaussian
    (μ := bivariateNormalMean 0 0) hCov (i := (0 : Fin 2))).map_eq
  have hm1 := (measurePreserving_eval_multivariateGaussian
    (μ := bivariateNormalMean 0 0) hCov (i := (1 : Fin 2))).map_eq
  rw [bivariateNormalMean_apply, bivariateNormalCov_apply] at hm0 hm1
  exact ⟨by simpa [P, X₀] using hm0, by simpa [P, X₁] using hm1, hmap_pair, hmes_eq,
    hmes_eq ▸ mul_pos hρS_pos (div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sub_pos.mpr hp.2))⟩

/-- Within the bivariate Gaussian family with `N(0, 1)` marginals and correlation
`ρ ∈ Set.Ioo (-1) 1`, the infimum of `MES_p(X₀, X₀ + X₁)` equals `0`. -/
theorem bivariateNormal_std_mesRisk_sInf_eq_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    sInf ((fun ρ : ℝ ↦
      mesRisk (multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 1 ρ)) p
        (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1)) '' Set.Ioo (-1 : ℝ) 1) = 0 := by
  set c := gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)
  have hc_pos : 0 < c := div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sub_pos.mpr hp.2)
  let S := (fun ρ : ℝ ↦
    mesRisk (multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 1 ρ)) p
      (fun ω ↦ ω 0) (fun ω ↦ ω 0 + ω 1)) '' Set.Ioo (-1 : ℝ) 1
  have hlb : ∀ b ∈ S, 0 ≤ b := fun _ ⟨_, hρ, hr⟩ ↦
    hr ▸ (bivariateNormal_std_mesRisk_eq hρ hp).2.2.2.2.le
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ hlb)
  rw [zero_add]; set δ := min (1 : ℝ) (2 * (ε / c) ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hρ_mem : -1 + δ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith [min_le_left 1 (2 * (ε / c) ^ 2)]⟩
  refine (csInf_le ⟨0, hlb⟩ ⟨-1 + δ, hρ_mem, rfl⟩).trans ?_
  dsimp only; rw [(bivariateNormal_std_mesRisk_eq hρ_mem hp).2.2.2.1]
  have hsqrt : √((1 + (-1 + δ)) / 2) ≤ ε / c :=
    (Real.sqrt_le_sqrt (by linarith [min_le_right (1 : ℝ) (2 * (ε / c) ^ 2)])).trans_eq
      (Real.sqrt_sq (by positivity))
  exact (mul_le_mul_of_nonneg_right hsqrt hc_pos.le).trans_eq (div_mul_cancel₀ ε hc_pos.ne')

private def gaussianLowerPerm (u : ℝ) : ℝ :=
  if u < 1 / 2 then 1 - u else if u ≤ 3 / 4 then 3 / 4 - u else u - 1 / 2

private lemma measurable_gaussianLowerPerm : Measurable gaussianLowerPerm :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.sub measurable_id)
    (Measurable.ite measurableSet_Iic (measurable_const.sub measurable_id)
      (measurable_id.sub_const _))

private lemma map_unitUniform_gaussianLowerPerm :
    unitUniformMeasure.map gaussianLowerPerm = unitUniformMeasure := by
  let _ : IsProbabilityMeasure (unitUniformMeasure.map gaussianLowerPerm) :=
    (Measure.isProbabilityMeasure_map_iff measurable_gaussianLowerPerm.aemeasurable).mpr
      inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, map_measureReal_apply measurable_gaussianLowerPerm measurableSet_Iic,
    cdf_unitUniformMeasure, measureReal_def, unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply' measurableSet_Ioo]
  let Sx : Set ℝ := gaussianLowerPerm ⁻¹' Set.Iic x ∩ Set.Ioo 0 1
  change (volume Sx).toReal = max 0 (min x 1)
  rcases lt_or_ge x 0 with hx0 | hx0
  · have h : Sx = ∅ := by
      ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false, not_and, gaussianLowerPerm]
      intro hle _; split_ifs at hle <;> linarith
    rw [h, measure_empty, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le hx0.le)]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have h : Sx = Set.Ioo 0 1 := by
        ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          and_iff_right_iff_imp, gaussianLowerPerm]; intro _; split_ifs <;> linarith
      rw [h, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, min_eq_right hx1,
        max_eq_right zero_le_one]
    · rcases le_or_gt x (1 / 4) with hx14 | hx14
      · have h : Sx = Set.Icc (3 / 4 - x) (3 / 4) := by
          ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
            Set.mem_Icc, gaussianLowerPerm]; split_ifs <;> grind
        rw [h, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), min_eq_left hx1.le,
          max_eq_right hx0]; ring
      · rcases lt_or_ge x (1 / 2) with hx12 | hx12
        · have h : Sx = Set.Icc (1 / 2) (x + 1 / 2) := by
            ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
              Set.mem_Icc, gaussianLowerPerm]; split_ifs <;> grind
          rw [h, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), min_eq_left hx1.le,
            max_eq_right hx0]; ring
        · have h : Sx = Set.Ico (1 - x) 1 := by
            ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
              Set.mem_Ico, gaussianLowerPerm]; split_ifs <;> grind
          rw [h, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), min_eq_left hx1.le,
            max_eq_right hx0]; ring

private lemma quantile_gaussianReal_std_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hu1 : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu1,
    TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, Real.erfInv_neg, mul_neg]

private lemma strictMonoOn_quantile_gaussianReal_std :
    StrictMonoOn (gaussianReal 0 1).quantile (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    TauCeti.Probability.quantile_gaussianReal_zero_one hv]
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)) (Real.sqrt_pos.mpr zero_lt_two)

private lemma quantile_gaussianReal_std_half : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]
  norm_num [Real.erfInv_zero]

/-- **Counterexample to `m_j(p) = 0` in Example 3.1**: over general couplings in
`unconstrainedContMesSet`, `m_0^{cont}(3 / 4) < 0` for standard normal marginals. -/
theorem unconstrainedContLowerBound_gaussianReal_std_neg :
    unconstrainedContLowerBound (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 (3 / 4) < 0 := by
  let P := unitUniformMeasure; let Φinv := (gaussianReal 0 1).quantile
  let X : Fin 2 → ℝ → ℝ := ![fun u ↦ Φinv (gaussianLowerPerm u), Φinv]
  have hq_m : Measurable Φinv := Measure.measurable_quantile (gaussianReal 0 1)
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, X, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> [exact hq_m.comp measurable_gaussianLowerPerm; exact hq_m]
  have hmap0 : P.map (X 0) = gaussianReal 0 1 := by
    change unitUniformMeasure.map (Φinv ∘ gaussianLowerPerm) = gaussianReal 0 1
    rw [← Measure.map_map hq_m measurable_gaussianLowerPerm, map_unitUniform_gaussianLowerPerm,
      map_unitUniform_quantile]
  have hmap : ∀ i : Fin 2, P.map (X i) = gaussianReal 0 1 := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [exact hmap0; exact map_unitUniform_quantile _]
  let S := aggRisk X; have hS_m : Measurable S := measurable_aggRisk hX_m
  let _ : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hperm_mid : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), gaussianLowerPerm u = 3 / 4 - u :=
    fun u hu ↦ by rw [gaussianLowerPerm]; split_ifs <;> linarith [hu.1, hu.2]
  have hperm_hi : ∀ u ∈ Set.Ioo (3 / 4 : ℝ) 1, gaussianLowerPerm u = u - 1 / 2 :=
    fun u hu ↦ by rw [gaussianLowerPerm]; split_ifs <;> linarith [hu.1]
  have hS_zero : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), S u = 0 := fun u hu ↦ by
    simp only [S, aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      show gaussianLowerPerm u = 1 - u by rw [gaussianLowerPerm]; split_ifs <;> linarith [hu.2]]
    exact (congrArg (· + Φinv u)
      (quantile_gaussianReal_std_one_sub ⟨hu.1, by linarith [hu.2]⟩)).trans (neg_add_cancel _)
  have hS_neg : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), S u < 0 := fun u hu ↦ by
    have hlt := strictMonoOn_quantile_gaussianReal_std ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (show u < u + 1 / 4 by linarith)
    have hsym := quantile_gaussianReal_std_one_sub (u := 3 / 4 - u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [show 1 - (3 / 4 - u) = u + 1 / 4 by ring] at hsym
    simp only [S, aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hperm_mid u hu]; dsimp only [Φinv] at hsym hlt ⊢; linarith
  have hS_pos : ∀ u ∈ Set.Ioo (3 / 4 : ℝ) 1, 0 < S u := fun u hu ↦ by
    have hlt := strictMonoOn_quantile_gaussianReal_std (a := 3 / 2 - u) (b := u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1])
    have hsym := quantile_gaussianReal_std_one_sub (u := u - 1 / 2)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [show 1 - (u - 1 / 2) = 3 / 2 - u by ring] at hsym
    simp only [S, aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hperm_hi u hu]; dsimp only [Φinv] at hsym hlt ⊢; linarith
  have hae_sign : ∀ᵐ u ∂P, (u ∈ Set.Ioo 0 (1 / 2) ∧ S u = 0) ∨
      (u ∈ Set.Ioo (1 / 2) (3 / 4) ∧ S u < 0) ∨ (u ∈ Set.Ioo (3 / 4) 1 ∧ 0 < S u) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure, P.ae_ne (1 / 2), P.ae_ne (3 / 4)] with
      u hu hne12 hne34
    rcases lt_or_gt_of_ne hne12 with h1 | h1
    · exact Or.inl ⟨⟨hu.1, h1⟩, hS_zero u ⟨hu.1, h1⟩⟩
    · rcases lt_or_gt_of_ne hne34 with h2 | h2
      · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, hS_neg u ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨h2, hu.2⟩, hS_pos u ⟨h2, hu.2⟩⟩)
  have hIic0_ae : (S ⁻¹' Set.Iic 0 : Set ℝ) =ᵐ[P] Set.Ioo 0 (3 / 4) := by
    filter_upwards [hae_sign] with u h
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo]
    rcases h with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> grind
  have hcdf0 : cdf (P.map S) 0 = 3 / 4 := by
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, measureReal_congr hIic0_ae,
      unitUniform_real_Ioo le_rfl (by norm_num) (by norm_num), sub_zero]
  have hcdf_neg : ∀ q < (0 : ℝ), cdf (P.map S) q ≤ 1 / 4 := fun q hq ↦ by
    have hsub_ae : ∀ᵐ u ∂P, u ∈ S ⁻¹' Set.Iic q → u ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) := by
      filter_upwards [hae_sign] with u h hle; simp only [Set.mem_preimage, Set.mem_Iic] at hle
      rcases h with ⟨_, h0⟩ | ⟨hu, _⟩ | ⟨_, hp⟩ <;> [linarith; exact hu; linarith]
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic]
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans_eq
      ((unitUniform_real_Ioo (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  have hvar0 : varRisk P (3 / 4) S = 0 := by
    rw [varRisk_apply, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ (by norm_num)) (by rw [Set.mem_ofPred_eq, hcdf0]))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ (by norm_num)) fun q hq ↦ ?_)
    by_contra! hlt; linarith [hcdf_neg q hlt, Set.mem_ofPred_eq ▸ hq]
  have htail_ae : (S ⁻¹' Set.Ioi (rvValueAtRisk P (3 / 4) S) : Set ℝ) =ᵐ[P] Set.Ioo (3 / 4) 1 := by
    rw [show rvValueAtRisk P (3 / 4) S = 0 by rw [← varRisk_def, hvar0]]
    filter_upwards [hae_sign] with u h
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo]
    rcases h with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> grind
  have hq38_neg : Φinv (3 / 8) < 0 := quantile_gaussianReal_std_half ▸
    strictMonoOn_quantile_gaussianReal_std ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hle_on : ∀ u ∈ Set.Ioo (3 / 4 : ℝ) 1,
      X 0 u ≤ (Set.Ioo (3 / 4 : ℝ) (7 / 8)).indicator (fun _ ↦ Φinv (3 / 8)) u := fun u hu ↦ by
    have hu12 : u - 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [X, Matrix.cons_val_zero, hperm_hi u hu, Set.indicator_apply, Set.mem_Ioo]
    split_ifs with hsub
    · exact strictMonoOn_quantile_gaussianReal_std.monotoneOn hu12
        ⟨by norm_num, by norm_num⟩ (by linarith [hsub.2])
    · exact (strictMonoOn_quantile_gaussianReal_std.monotoneOn hu12
        ⟨by norm_num, by norm_num⟩ (by linarith [hu.2])).trans_eq quantile_gaussianReal_std_half
  have hint_le : (∫ u in Set.Ioo (3 / 4 : ℝ) 1, X 0 u ∂P) ≤ Φinv (3 / 8) / 8 :=
    (setIntegral_mono_on
      (integrable_of_map_eq_id (hX_m 0) hmap0 integrable_id_gaussianReal_std).integrableOn
      ((integrable_const _).indicator measurableSet_Ioo).integrableOn
      measurableSet_Ioo hle_on).trans_eq (by
        rw [setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl (by norm_num)),
          setIntegral_const, unitUniform_real_Ioo (by norm_num) (by norm_num) (by norm_num),
          smul_eq_mul]; ring)
  have hmes_neg : mesRisk P (3 / 4) (X 0) S < 0 := by
    rw [mesRisk_apply, cond_congr_ae htail_ae, integral_cond_eq_inv_mul_setIntegral,
      unitUniform_real_Ioo (by norm_num) (by norm_num) le_rfl]; nlinarith
  have hmem : mesRisk P (3 / 4) (X 0) S ∈
      unconstrainedContMesSet (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 (3 / 4) := by
    have h := mem_unconstrainedContMesSet_of_law hX_m 0 (p := 3 / 4) (by rw [hvar0, hcdf0])
    rwa [show (fun i ↦ P.map (X i)) = (fun _ : Fin 2 ↦ gaussianReal 0 1) from funext hmap] at h
  rw [unconstrainedContLowerBound_def]
  exact (csInf_le (unconstrainedContMesSet_bddBelow (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    (p := 3 / 4) ⟨by norm_num, by norm_num⟩ integrable_id_gaussianReal_std) hmem).trans_lt hmes_neg

end Papers.arxiv_2504_19953
