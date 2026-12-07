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

public import Papers.arxiv_2504_19953.Examples
public import Papers.arxiv_2504_19953.FactorModels
public import Papers.arxiv_2504_19953.LinearConditionalExpectation
public import Papers.arxiv_2504_19953.SharpnessAndErrata
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Zero-Prudence Limit Collapse, Lognormal Factor Model, and Elliptical Extension

Formalization of the $p \to 0^+$ limit identity in Section 2.2 (Figure 1, `\label{risk bounds
figure}`, line 231) and its lognormal factor-model instantiation, the elliptical / affine
conditional-expectation extension in Section 4 (Remark 4.2, line 494), and joint non-vacuity
witnesses for Propositions 2.1–2.3 in `MES_under_dependence_uncertainty_v4.tex`
(`arXiv:2504.19953v2`), strictly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19953».tendsto_esRisk_nhdsGT_zero`,
  `Papers.«arxiv-2504.19953».tendsto_lesRisk_one_sub_nhdsGT_zero`,
  `Papers.«arxiv-2504.19953».tendsto_mes_bounds_nhdsGT_zero`: general $p \to 0^+$ convergence of
  $\mathrm{LES}_{1-p}(X_j)$, $m_j^{\mathrm{cont}}(p)$, $m_j^{f,\mathrm{cont}}(p)$,
  $\mathrm{MES}_p(X_j, S)$, $M_j^{f,\mathrm{cont}}(p)$, $M_j^{\mathrm{cont}}(p)$, and
  $\mathrm{ES}_p(X_j)$ to $\mu_j = \mathbb{E}[X_j]$.
* `Papers.«arxiv-2504.19953».lognormal_factor_model_zero_limit`: instantiation for the bivariate
  lognormal factor model $X_i = \exp(b_i Y + \sqrt{1 - b_i^2} Z_i) \sim \mathrm{Lognorm}(0, 1)$
  ($b_1 = 0.1, b_2 = 0.9$, Figure 1) with limit $\mu_j = \exp(1 / 2)$.
* `Papers.«arxiv-2504.19953».affine_condExp_mesRisk_bounds`: Remark 4.2 extension of Proposition 4.1
  to general random pairs $(X, S)$ with affine conditional expectation
  $\mathbb{E}[X \mid S] = \mu_X + \rho (\sigma_X / \sigma_S)(S - \mu_S)$.
* `Papers.«arxiv-2504.19953».twoNormalAbrm_coeffs_order_and_spread`,
  `Papers.«arxiv-2504.19953».twoNormalAbrm_spread_monotone_and_min`: Example 3.1 / Figure 2
  analytical coefficient inequalities and strict monotonicity / global minimum of the bivariate
  normal ABRM spread at $b_2 = -b_1$.
* `Papers.«arxiv-2504.19953».exists_prop21_continuous_bounds_witness`,
  `Papers.«arxiv-2504.19953».exists_prop22_prop23_sharpness_witness`: standing-hypothesis
  non-vacuity witnesses for Propositions 2.1, 2.2, and 2.3.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Zero-Prudence Limit Collapse ($p \to 0^+$) -/

section ZeroLimitCollapse

private lemma integral_quantile_Ioo_zero_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hInt : Integrable id ν) :
    ∫ u in Set.Ioo (0 : ℝ) 1, ν.quantile u = ∫ x, x ∂ν := by
  have hmap : unitUniformMeasure.map ν.quantile = ν := map_unitUniform_quantile ν
  have hint_q : Integrable ν.quantile unitUniformMeasure :=
    integrable_of_map_eq_id (Measure.measurable_quantile ν) hmap hInt
  calc
    ∫ u in Set.Ioo (0 : ℝ) 1, ν.quantile u = ∫ u, ν.quantile u ∂unitUniformMeasure := by
      rw [unitUniformMeasure_eq_Ioo]
    _ = ∫ x, id x ∂(unitUniformMeasure.map ν.quantile) :=
      (integral_map (Measure.measurable_quantile ν).aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂ν := by rw [hmap]; rfl

private lemma tendsto_setIntegral_quantile_Ioo_right (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hInt : Integrable id ν) :
    Tendsto (fun p : ℝ ↦ ∫ u in Set.Ioo p 1, ν.quantile u)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ x, x ∂ν)) := by
  have hint_Ioo : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) volume :=
    (Measure.integrableOn_quantile_iff ν).mpr hInt
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hF_eq : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ u in Set.Ioo p 1, ν.quantile u) = ∫ u, (Set.Ioo p 1).indicator ν.quantile u ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hp.1.le le_rfl)]
  rw [tendsto_congr' hF_eq, ← integral_quantile_Ioo_zero_one hInt]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖ν.quantile u‖)
    (Eventually.of_forall fun p ↦ (Measure.measurable_quantile ν).indicator measurableSet_Ioo
      |>.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ Eventually.of_forall fun u ↦ norm_indicator_le_norm_self _ _)
    hint_Ioo.norm ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with u hu
  have hev : (fun p : ℝ ↦ (Set.Ioo p 1).indicator ν.quantile u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun _ ↦ ν.quantile u := by
    filter_upwards [Ioo_mem_nhdsGT hu.1] with p (hp : p ∈ Set.Ioo 0 u)
    exact Set.indicator_of_mem (show u ∈ Set.Ioo p 1 from ⟨hp.2, hu.2⟩) _
  exact tendsto_const_nhds.congr' hev.symm

private lemma tendsto_setIntegral_quantile_Ioo_left (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hInt : Integrable id ν) :
    Tendsto (fun p : ℝ ↦ ∫ u in Set.Ioo 0 (1 - p), ν.quantile u)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ x, x ∂ν)) := by
  have hint_Ioo : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) volume :=
    (Measure.integrableOn_quantile_iff ν).mpr hInt
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hF_eq : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ u in Set.Ioo 0 (1 - p), ν.quantile u) =
        ∫ u, (Set.Ioo 0 (1 - p)).indicator ν.quantile u ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (sub_le_self 1 hp.1.le))]
  rw [tendsto_congr' hF_eq, ← integral_quantile_Ioo_zero_one hInt]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖ν.quantile u‖)
    (Eventually.of_forall fun p ↦ (Measure.measurable_quantile ν).indicator measurableSet_Ioo
      |>.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ Eventually.of_forall fun u ↦ norm_indicator_le_norm_self _ _)
    hint_Ioo.norm ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with u hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hev : (fun p : ℝ ↦ (Set.Ioo 0 (1 - p)).indicator ν.quantile u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun _ ↦ ν.quantile u := by
    filter_upwards [Ioo_mem_nhdsGT h1u] with p (hp : p ∈ Set.Ioo 0 (1 - u))
    exact Set.indicator_of_mem (show u ∈ Set.Ioo 0 (1 - p) from ⟨hu.1, by linarith [hp.2]⟩) _
  exact tendsto_const_nhds.congr' hev.symm

private lemma tendsto_inv_one_sub_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ (1 - p)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hcont : ContinuousWithinAt (fun p : ℝ ↦ (1 - p)⁻¹) (Set.Ioi 0) 0 :=
    ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).continuousWithinAt
  simpa only [ContinuousWithinAt, sub_zero, inv_one] using hcont

/-- **Zero-prudence limit of Expected Shortfall**: for any integrable random variable `X` on a
probability space `(Ω, P)`, `ES_p(X) → E[X]` as `p → 0⁺`. -/
theorem tendsto_esRisk_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hInt : Integrable X P) :
    Tendsto (fun p : ℝ ↦ esRisk P p X) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ ω, X ω ∂P)) := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr inferInstance
  have hInt_map : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr hInt
  have hmean : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hXm.aemeasurable aestronglyMeasurable_id
  have hmul := tendsto_inv_one_sub_nhdsGT_zero.mul
    (tendsto_setIntegral_quantile_Ioo_right (P.map X) hInt_map)
  rw [one_mul, hmean] at hmul
  refine hmul.congr fun p ↦ ?_
  rw [esRisk_apply]

/-- **Zero-prudence limit of Left Expected Shortfall**: for any integrable random variable `X`
with continuous CDF `cdf (P.map X)`, `LES_{1 - p}(X) → E[X]` as `p → 0⁺`. -/
theorem tendsto_lesRisk_one_sub_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hInt : Integrable X P)
    (hcont : Continuous (cdf (P.map X))) :
    Tendsto (fun p : ℝ ↦ lesRisk P (1 - p) X) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ ω, X ω ∂P)) := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr inferInstance
  have hInt_map : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr hInt
  have hmean : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hXm.aemeasurable aestronglyMeasurable_id
  have hmul := tendsto_inv_one_sub_nhdsGT_zero.mul
    (tendsto_setIntegral_quantile_Ioo_left (P.map X) hInt_map)
  rw [one_mul, hmean] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
  have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hcdf : cdf (P.map X) (rvValueAtRisk P (1 - p) X) = 1 - p :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf hcont hp'
  rw [lesRisk_def, leftExpectedShortfall_eq_quantile_integral hInt hp' hcdf]

private lemma mem_factorContMesSet_of_law_poly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) (j : Fin d) {p : ℝ}
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    mesRisk P p (X j) (aggRisk X) ∈
      factorContMesSet (fun i ↦ P.map (fun ω ↦ (X i ω, Y ω))) j p := by
  let Φ : Ω → (Fin d → ℝ) × ℝ := fun ω ↦ (fun i ↦ X i ω, Y ω)
  have hΦ : Measurable Φ := (measurable_pi_iff.mpr hX).prodMk hY
  have hP₀ : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  let X' : Fin d → (Fin d → ℝ) × ℝ → ℝ := fun i z ↦ z.1 i
  let Y' : (Fin d → ℝ) × ℝ → ℝ := Prod.snd
  have hX' : ∀ i, Measurable (X' i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hS'_m : Measurable (aggRisk X') := measurable_aggRisk hX'
  have hH : ∀ i, (P.map Φ).map (fun z ↦ (X' i z, Y' z)) = P.map (fun ω ↦ (X i ω, Y ω)) :=
    fun i ↦ Measure.map_map ((hX' i).prodMk measurable_snd) hΦ
  have hS_map : (P.map Φ).map (aggRisk X') = P.map (aggRisk X) :=
    Measure.map_map hS'_m hΦ
  have hvar : rvValueAtRisk (P.map Φ) p (aggRisk X') = varRisk P p (aggRisk X) := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, hS_map, varRisk_apply]
  have hcdf' : cdf ((P.map Φ).map (aggRisk X')) (rvValueAtRisk (P.map Φ) p (aggRisk X')) = p := by
    rw [hS_map, hvar]; exact hcdf
  have hmes : mesRisk P p (X j) (aggRisk X) =
      marginalExpectedShortfall (P.map Φ) p (X' j) (aggRisk X') := by
    set s := varRisk P p (aggRisk X)
    have hcond : (P.map Φ)[| aggRisk X' ⁻¹' Set.Ioi s] =
        (P[| aggRisk X ⁻¹' Set.Ioi s]).map Φ := by
      have hpre : Φ ⁻¹' (aggRisk X' ⁻¹' Set.Ioi s) = aggRisk X ⁻¹' Set.Ioi s := rfl
      rw [← hpre]
      exact ((HasLaw.cond ⟨hΦ.aemeasurable, rfl⟩
        (s := aggRisk X' ⁻¹' Set.Ioi s) (measurableSet_Ioi.preimage hS'_m)).map_eq).symm
    rw [mesRisk_apply, marginalExpectedShortfall_apply, ← varRisk_def, hvar, hcond,
      integral_map hΦ.aemeasurable (hX' j).aestronglyMeasurable]
  exact mem_factorContMesSet_iff.mpr
    ⟨(Fin d → ℝ) × ℝ, inferInstance, P.map Φ, hP₀, X', Y', hX', measurable_snd, hH, hcdf', hmes⟩

/-- **Zero-prudence collapse of unconstrained and factor-constrained MES bounds** (Section 2.2,
Figure 1 `\label{risk bounds figure}`, line 231, and Section 5, line 564):
for any factor-model risk vector `(X, Y)` on `(Ω, P)` with continuous marginal CDFs and
continuous aggregate CDF `cdf (P.map (aggRisk X))`, all seven functionals
`LES_{1-p}(X_j)`, `m_j^{cont}(p)`, `m_j^{f,cont}(p)`, `MES_p(X_j, S)`, `M_j^{f,cont}(p)`,
`M_j^{cont}(p)`, and `ES_p(X_j)` converge to `μ_j = E[X_j]` as `p → 0⁺`. -/
theorem tendsto_mes_bounds_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (hcont : ∀ i, Continuous (cdf (P.map (X i))))
    (hS_cont : Continuous (cdf (P.map (aggRisk X))))
    (j : Fin d) (hInt : Integrable (X j) P) :
    let F : Fin d → Measure ℝ := fun i ↦ P.map (X i)
    let H : Fin d → Measure (ℝ × ℝ) := fun i ↦ P.map (fun ω ↦ (X i ω, Y ω))
    let μj : ℝ := ∫ ω, X j ω ∂P
    Tendsto (fun p : ℝ ↦ lesRisk P (1 - p) (X j)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ unconstrainedContLowerBound F j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ factorContLowerBound H j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ mesRisk P p (X j) (aggRisk X)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ factorContUpperBound H j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ unconstrainedContUpperBound F j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ esRisk P p (X j)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) := by
  intro F H μj
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX
  have hprob_F : ∀ i, IsProbabilityMeasure (F i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have hprob_S : IsProbabilityMeasure (P.map (aggRisk X)) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hInt_Fj : Integrable id (F j) :=
    (integrable_map_measure aestronglyMeasurable_id (hX j).aemeasurable).mpr hInt
  have hHj_fst : (H j).fst = F j := fst_map_prodMk P (hX j) hY
  have hInt_Hj : Integrable id (H j).fst := hHj_fst ▸ hInt_Fj
  have hles := tendsto_lesRisk_one_sub_nhdsGT_zero (hX j) hInt (hcont j)
  have hes := tendsto_esRisk_nhdsGT_zero (hX j) hInt
  have hsand : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0),
      lesRisk P (1 - p) (X j) ≤ unconstrainedContLowerBound F j p ∧
      unconstrainedContLowerBound F j p ≤ factorContLowerBound H j p ∧
      factorContLowerBound H j p ≤ mesRisk P p (X j) (aggRisk X) ∧
      mesRisk P p (X j) (aggRisk X) ≤ factorContUpperBound H j p ∧
      factorContUpperBound H j p ≤ unconstrainedContUpperBound F j p ∧
      unconstrainedContUpperBound F j p ≤ esRisk P p (X j) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p :=
      cdf_rvValueAtRisk_eq_of_continuous_cdf hS_cont hp
    have hmem_f : mesRisk P p (X j) (aggRisk X) ∈ factorContMesSet H j p :=
      mem_factorContMesSet_of_law_poly hX hY j hcdf
    have hmem_u : mesRisk P p (X j) (aggRisk X) ∈ unconstrainedContMesSet F j p :=
      mem_unconstrainedContMesSet_of_law hX j hcdf
    have h1 : lesRisk P (1 - p) (X j) ≤ unconstrainedContLowerBound F j p := by
      have h := lesRisk_one_sub_le_unconstrainedContLowerBound_of_continuous_cdf F j hp hInt_Fj
        (hcont j) ⟨_, hmem_u⟩
      have hvar_eq : rvValueAtRisk P (1 - p) (X j) = rvValueAtRisk (F j) (1 - p) id := by
        rw [rvValueAtRisk_apply, rvValueAtRisk_apply, Measure.map_id]
      have hcond_eq : (F j)[| id ⁻¹' Set.Iic (rvValueAtRisk (F j) (1 - p) id)] =
          (P[| X j ⁻¹' Set.Iic (rvValueAtRisk (F j) (1 - p) id)]).map (X j) :=
        ((HasLaw.cond ⟨(hX j).aemeasurable, rfl⟩
          (s := Set.Iic (rvValueAtRisk (F j) (1 - p) id)) measurableSet_Iic).map_eq).symm
      rw [lesRisk_def, leftExpectedShortfall_apply, hcond_eq,
        integral_map (hX j).aemeasurable aestronglyMeasurable_id] at h
      simpa only [lesRisk_def, leftExpectedShortfall_apply, hvar_eq, id_eq] using h
    have h2 : unconstrainedContLowerBound F j p ≤ factorContLowerBound H j p := by
      have h := unconstrainedContLowerBound_le_factorContLowerBound H j hp hInt_Hj ⟨_, hmem_f⟩
      rwa [show (fun i ↦ (H i).fst) = F from
        funext fun i ↦ fst_map_prodMk P (hX i) hY] at h
    have h3 : factorContLowerBound H j p ≤ mesRisk P p (X j) (aggRisk X) :=
      factorContLowerBound_le_mesRisk X Y hX hY j hp hInt hcdf
    have h4 : mesRisk P p (X j) (aggRisk X) ≤ factorContUpperBound H j p :=
      mesRisk_le_factorContUpperBound X Y hX hY j hp hInt hcdf
    have h5 : factorContUpperBound H j p ≤ unconstrainedContUpperBound F j p := by
      have h := factorContUpperBound_le_unconstrainedContUpperBound H j hp hInt_Hj ⟨_, hmem_f⟩
      rwa [show (fun i ↦ (H i).fst) = F from
        funext fun i ↦ fst_map_prodMk P (hX i) hY] at h
    have h6 : unconstrainedContUpperBound F j p ≤ esRisk P p (X j) := by
      rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf F j hp hInt_Fj hcont,
        esRisk_apply]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨hles, ?_, ?_, ?_, ?_, ?_, hes⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hles hes
      (hsand.mono fun _ h ↦ h.1)
      (hsand.mono fun _ h ↦ h.2.1.trans (h.2.2.1.trans (h.2.2.2.1.trans (h.2.2.2.2.1.trans
        h.2.2.2.2.2))))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hles hes
      (hsand.mono fun _ h ↦ h.1.trans h.2.1)
      (hsand.mono fun _ h ↦ h.2.2.1.trans (h.2.2.2.1.trans (h.2.2.2.2.1.trans h.2.2.2.2.2)))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hles hes
      (hsand.mono fun _ h ↦ h.1.trans (h.2.1.trans h.2.2.1))
      (hsand.mono fun _ h ↦ h.2.2.2.1.trans (h.2.2.2.2.1.trans h.2.2.2.2.2))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hles hes
      (hsand.mono fun _ h ↦ h.1.trans (h.2.1.trans (h.2.2.1.trans h.2.2.2.1)))
      (hsand.mono fun _ h ↦ h.2.2.2.2.1.trans h.2.2.2.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hles hes
      (hsand.mono fun _ h ↦ h.1.trans (h.2.1.trans (h.2.2.1.trans (h.2.2.2.1.trans h.2.2.2.2.1))))
      (hsand.mono fun _ h ↦ h.2.2.2.2.2)

end ZeroLimitCollapse

/-! ### 2. Lognormal Factor Model Instantiation (Figure 1, `\label{risk bounds figure}`) -/

section LognormalFigure1

private lemma lognormal_linear_comb_law {b : ℝ} (hb : |b| < 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun yz : ℝ × ℝ ↦ Real.exp (b * yz.1 + √(1 - b ^ 2) * yz.2)) =
      TauCeti.Probability.logNormalMeasure 0 1 := by
  have hb0 : 0 < 1 - b ^ 2 := by nlinarith [abs_lt.mp hb]
  have hsq : b ^ 2 + (√(1 - b ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hb0.le]; ring
  have hlin : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun yz : ℝ × ℝ ↦ b * yz.1 + √(1 - b ^ 2) * yz.2) = gaussianReal 0 1 := by
    simpa [hsq] using TauCeti.Probability.gaussianReal_map_linear_combination b (√(1 - b ^ 2))
      (by rw [hsq])
  have hm_lin : Measurable (fun yz : ℝ × ℝ ↦ b * yz.1 + √(1 - b ^ 2) * yz.2) := by fun_prop
  calc
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun yz : ℝ × ℝ ↦ Real.exp (b * yz.1 + √(1 - b ^ 2) * yz.2))
      = (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun yz : ℝ × ℝ ↦ b * yz.1 + √(1 - b ^ 2) * yz.2)).map Real.exp :=
        (Measure.map_map Real.measurable_exp hm_lin).symm
    _ = (gaussianReal 0 1).map Real.exp := by rw [hlin]
    _ = TauCeti.Probability.logNormalMeasure 0 1 :=
        (TauCeti.Probability.logNormalMeasure_map_exp 0 1).symm

/-- **Figure 1 (`\label{risk bounds figure}`) lognormal factor model**:
for $X_i = \exp(b_i Y + \sqrt{1 - b_i^2} Z_i) \sim \mathrm{Lognorm}(0, 1)$ ($i = 1, 2$) with
$b_1 = 1 / 10$, $b_2 = 9 / 10$, and independent $Y, Z_1, Z_2 \sim N(0, 1)$, each $X_i$ has
mean $\mu_i = \exp(1 / 2)$, and all seven functionals
$\mathrm{LES}_{1-p}(X_j)$, $m_j^{\mathrm{cont}}(p)$, $m_j^{f,\mathrm{cont}}(p)$,
$\mathrm{MES}_p(X_j, S)$, $M_j^{f,\mathrm{cont}}(p)$, $M_j^{\mathrm{cont}}(p)$, and
$\mathrm{ES}_p(X_j)$ converge to $\exp(1 / 2)$ as $p \to 0^+$. -/
theorem lognormal_factor_model_zero_limit (j : Fin 2) :
    let P := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
    let b : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    let X : Fin 2 → ℝ × (ℝ × ℝ) → ℝ := fun i ω ↦
      Real.exp (b i * ω.1 + √(1 - b i ^ 2) * (if i = 0 then ω.2.1 else ω.2.2))
    let F : Fin 2 → Measure ℝ := fun i ↦ P.map (X i)
    let H : Fin 2 → Measure (ℝ × ℝ) := fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))
    let μj : ℝ := Real.exp (1 / 2)
    (∀ i, F i = TauCeti.Probability.logNormalMeasure 0 1) ∧
    (∫ ω, X j ω ∂P = μj) ∧
    Tendsto (fun p : ℝ ↦ lesRisk P (1 - p) (X j)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ unconstrainedContLowerBound F j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ factorContLowerBound H j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ mesRisk P p (X j) (aggRisk X)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ factorContUpperBound H j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ unconstrainedContUpperBound F j p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) ∧
    Tendsto (fun p : ℝ ↦ esRisk P p (X j)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μj) := by
  intro P b X F H μj
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hb : ∀ i : Fin 2, |b i| < 1 := fun i ↦ by fin_cases i <;> norm_num [b]
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases i <;> dsimp [X] <;> fun_prop
  have hF_eq : ∀ i : Fin 2, F i = TauCeti.Probability.logNormalMeasure 0 1 := fun i ↦ by
    fin_cases i
    · let π₀ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ω ↦ (ω.1, ω.2.1)
      have hπ₀_m : Measurable π₀ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have hπ₀_law : P.map π₀ = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        rw [show π₀ = Prod.map id Prod.fst from rfl,
          ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
          Measure.map_fst_prod, measure_univ, one_smul]
      have hcomp : X 0 = (fun yz : ℝ × ℝ ↦ Real.exp (b 0 * yz.1 + √(1 - b 0 ^ 2) * yz.2)) ∘ π₀ :=
        rfl
      change P.map (X 0) = TauCeti.Probability.logNormalMeasure 0 1
      rw [hcomp, ← Measure.map_map (by fun_prop) hπ₀_m, hπ₀_law]
      exact lognormal_linear_comb_law (hb 0)
    · let π₁ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ω ↦ (ω.1, ω.2.2)
      have hπ₁_m : Measurable π₁ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have hπ₁_law : P.map π₁ = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        rw [show π₁ = Prod.map id Prod.snd from rfl,
          ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
          Measure.map_snd_prod, measure_univ, one_smul]
      have hcomp : X 1 = (fun yz : ℝ × ℝ ↦ Real.exp (b 1 * yz.1 + √(1 - b 1 ^ 2) * yz.2)) ∘ π₁ :=
        rfl
      change P.map (X 1) = TauCeti.Probability.logNormalMeasure 0 1
      rw [hcomp, ← Measure.map_map (by fun_prop) hπ₁_m, hπ₁_law]
      exact lognormal_linear_comb_law (hb 1)
  have hInt_ln : Integrable id (TauCeti.Probability.logNormalMeasure 0 1) :=
    (TauCeti.Probability.integrable_rpow_logNormalMeasure 0 1 1).congr
      (ae_of_all _ fun x ↦ Real.rpow_one x)
  have hInt_Xj : Integrable (X j) P := integrable_of_map_eq_id (hX_m j) (hF_eq j) hInt_ln
  have hmean_Xj : ∫ ω, X j ω ∂P = μj := by
    change ∫ ω, id (X j ω) ∂P = μj
    rw [← integral_map (hX_m j).aemeasurable aestronglyMeasurable_id]
    change ∫ x, x ∂F j = μj
    rw [hF_eq j, TauCeti.Probability.integral_id_logNormalMeasure]
    simp [μj]
  have hcont_F : ∀ i : Fin 2, Continuous (cdf (F i)) := fun i ↦ by
    rw [hF_eq i]
    have _ : NullSingletonClass (TauCeti.Probability.logNormalMeasure 0 1) :=
      ⟨fun x ↦ by
        rw [TauCeti.Probability.logNormalMeasure_map_exp,
          Measure.map_apply Real.measurable_exp (measurableSet_singleton x)]
        have hsub : (Real.exp ⁻¹' {x}).Subsingleton :=
          fun a ha b hb ↦ Real.exp_injective (ha.trans hb.symm)
        exact hsub.measure_zero (gaussianReal 0 1)⟩
    exact continuous_cdf_of_nullSingletonClass _
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  have _ : IsProbabilityMeasure (P.map (aggRisk X)) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hS_null : NullSingletonClass (P.map (aggRisk X)) := ⟨fun s ↦ by
    rw [Measure.map_apply hS_m (measurableSet_singleton s)]
    let φ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun ω ↦ ((ω.1, ω.2.2), ω.2.1)
    have hφ_m : Measurable φ :=
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd)
    have hφ_law : P.map φ =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 1) := by
      refine Measure.ext_prod ?_
      intro B C hB hC
      rw [Measure.map_apply hφ_m (hB.prod hC),
        Measure.prod_apply ((hB.prod hC).preimage hφ_m), Measure.prod_prod]
      have hinner : ∀ y : ℝ,
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) (Prod.mk y ⁻¹' (φ ⁻¹' (B ×ˢ C))) =
            (gaussianReal 0 1) (Prod.mk y ⁻¹' B) * (gaussianReal 0 1) C := fun y ↦ by
        have heq : Prod.mk y ⁻¹' (φ ⁻¹' (B ×ˢ C)) = C ×ˢ (Prod.mk y ⁻¹' B) := by
          ext z; simp [φ, and_comm]
        rw [heq, Measure.prod_prod, mul_comm]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (measurable_measure_prodMk_left hB), Measure.prod_apply hB]
    let g' : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      Real.exp (b 0 * q.1.1 + √(1 - b 0 ^ 2) * q.2) +
        Real.exp (b 1 * q.1.1 + √(1 - b 1 ^ 2) * q.1.2)
    have hg'_m : Measurable g' := by dsimp [g']; fun_prop
    have hcomp_S : aggRisk X = g' ∘ φ := by
      ext ω; simp [aggRisk_apply, Fin.sum_univ_two, X, g', φ]
    rw [hcomp_S, Set.preimage_comp, ← Measure.map_apply hφ_m (hg'_m (measurableSet_singleton s)),
      hφ_law, Measure.prod_apply (hg'_m (measurableSet_singleton s))]
    have hs₀_pos : 0 < √(1 - b 0 ^ 2) := Real.sqrt_pos.mpr (by norm_num [b])
    have hzero : ∀ q : ℝ × ℝ, (gaussianReal 0 1) (Prod.mk q ⁻¹' (g' ⁻¹' {s})) = 0 := fun q ↦ by
      have hsub : (Prod.mk q ⁻¹' (g' ⁻¹' {s})).Subsingleton := by
        intro z₁ hz₁ z₂ hz₂
        simp only [Set.mem_preimage, Set.mem_singleton_iff, g'] at hz₁ hz₂
        have hexp_eq : Real.exp (b 0 * q.1 + √(1 - b 0 ^ 2) * z₁) =
            Real.exp (b 0 * q.1 + √(1 - b 0 ^ 2) * z₂) := by linarith
        have hlin_eq := Real.exp_injective hexp_eq
        exact mul_left_cancel₀ hs₀_pos.ne' (by linarith)
      exact hsub.measure_zero (gaussianReal 0 1)
    simp_rw [hzero]; simp⟩
  have hS_cont : Continuous (cdf (P.map (aggRisk X))) :=
    continuous_cdf_of_nullSingletonClass _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    tendsto_mes_bounds_nhdsGT_zero X Prod.fst hX_m measurable_fst hcont_F hS_cont j hInt_Xj
  rw [hmean_Xj] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨hF_eq, hmean_Xj, h1, h2, h3, h4, h5, h6, h7⟩

end LognormalFigure1

/-! ### 3. Elliptical / Affine Conditional Expectation Extension (Remark 4.2) -/

section EllipticalExtension

/-- **Remark 4.2 (bivariate elliptical / general affine conditional expectation bounds)**:
for any pair `(X, S)` on a probability space `(Ω, P)` satisfying
`E[X | S] = μ_X + ρ (σ_X / σ_S)(S - μ_S)` a.s. with `0 ≤ σ_X`, `0 < σ_S`, `|ρ| ≤ 1`,
`p ∈ (0, 1)`, and `F_S(VaR_p(S)) = p`, we have
`μ_X - (σ_X / σ_S)(ES_p(S) - μ_S) ≤ MES_p(X, S) ≤ μ_X + (σ_X / σ_S)(ES_p(S) - μ_S)`. -/
theorem affine_condExp_mesRisk_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X S : Ω → ℝ} (hX_int : Integrable X P)
    (hS_meas : Measurable S) (hS_int : Integrable S P)
    {μX μS σX σS ρ p : ℝ} (hσX : 0 ≤ σX) (hσS : 0 < σS) (hρ : |ρ| ≤ 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcdf : cdf (P.map S) (varRisk P p S) = p)
    (hX_mean : ∫ ω, X ω ∂P = μX) (hS_mean : ∫ ω, S ω ∂P = μS)
    (hcond : P[X | MeasurableSpace.comap S inferInstance] =ᵐ[P]
      fun ω ↦ (μX - (ρ * σX / σS) * μS) + (ρ * σX / σS) * S ω) :
    μX - (σX / σS) * (esRisk P p S - μS) ≤ mesRisk P p X S ∧
      mesRisk P p X S ≤ μX + (σX / σS) * (esRisk P p S - μS) := by
  have heq := wipm_mesRisk_eq_esRisk (d := 1) (X := fun _ ↦ X) 0 hX_int hS_meas hS_int hp hcdf hcond
  rw [hX_mean, hS_mean] at heq
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  have hS_map_int : Integrable id (P.map S) :=
    (integrable_map_measure aestronglyMeasurable_id hS_meas.aemeasurable).mpr hS_int
  have hmean_le : ∫ x, x ∂(P.map S) ≤ expectedShortfall (P.map S) p :=
    integral_le_expectedShortfall hS_map_int ⟨hp.1.le, hp.2⟩
  have hS_map_mean : ∫ x, x ∂(P.map S) = μS :=
    (integral_map hS_meas.aemeasurable aestronglyMeasurable_id).trans hS_mean
  have hes_diff_nonneg : 0 ≤ esRisk P p S - μS := by
    rw [esRisk_apply, ← expectedShortfall_apply, ← hS_map_mean]
    exact sub_nonneg.mpr hmean_le
  have hc_nonneg : 0 ≤ (σX / σS) * (esRisk P p S - μS) :=
    mul_nonneg (div_nonneg hσX hσS.le) hes_diff_nonneg
  obtain ⟨hρ_lo, hρ_hi⟩ := abs_le.mp hρ
  have hrew : (ρ * σX / σS) * (esRisk P p S - μS) = ρ * ((σX / σS) * (esRisk P p S - μS)) := by
    ring
  rw [heq, hrew]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hρ_lo hc_nonneg
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hρ_hi hc_nonneg
    linarith

end EllipticalExtension

/-! ### 4. Joint Non-Vacuity Witnesses for Propositions 2.1–2.3 -/

section PropositionWitnesses

/-- **Non-vacuity witness for Proposition 2.1 (`SharpnessAndErrata.lean`)**:
for `d = 2` standard normal marginals `F i = gaussianReal 0 1` at `p = 1 / 2`, both marginal
CDFs are continuous, `unconstrainedContMesSet F 0 (1 / 2)` is nonempty, `M_0^{cont}(1 / 2) =
ES_{1/2}(N(0, 1))`, and the comonotonic vector is `(1 / 2)`-concentrated attaining `ES_{1/2}`. -/
theorem exists_prop21_continuous_bounds_witness :
    let F : Fin 2 → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let Xc : Fin 2 → ℝ → ℝ := fun i u ↦ (F i).quantile u
    (∀ i, Continuous (cdf (F i))) ∧
    (unconstrainedContMesSet F 0 (1 / 2)).Nonempty ∧
    IsPConcentrated unitUniformMeasure (1 / 2) Xc ∧
    mesRisk unitUniformMeasure (1 / 2) (Xc 0) (aggRisk Xc) =
      esRisk unitUniformMeasure (1 / 2) (Xc 0) ∧
    unconstrainedContUpperBound F 0 (1 / 2) =
      (1 - 1 / 2 : ℝ)⁻¹ * ∫ u in Set.Ioo (1 / 2) 1, (F 0).quantile u := by
  intro F Xc
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcont : ∀ i : Fin 2, Continuous (cdf (F i)) := fun _ ↦ by
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (μ :=
      0) one_ne_zero
    exact continuous_cdf_of_nullSingletonClass _
  have hInt : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hup := unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf F 0 hp hInt hcont
  have hconc := isPConcentrated_comonotone F hp
  have hXc_m : ∀ i : Fin 2, Measurable (Xc i) := fun _ ↦ Measure.measurable_quantile _
  have hXc_law : ∀ i : Fin 2, unitUniformMeasure.map (Xc i) = F i :=
    fun _ ↦ map_unitUniform_quantile _
  have hXc0_int : Integrable (Xc 0) unitUniformMeasure :=
    integrable_of_map_eq_id (hXc_m 0) (hXc_law 0) hInt
  have hcont_Xc0 : Continuous (cdf (unitUniformMeasure.map (Xc 0))) := by
    rw [hXc_law 0]; exact hcont 0
  have hatt := mesRisk_aggRisk_eq_esRisk_of_isPConcentrated hXc_m 0 hp hcont_Xc0 hXc0_int hconc
  have hSc_cdf : cdf (unitUniformMeasure.map (aggRisk Xc))
      (varRisk unitUniformMeasure (1 / 2) (aggRisk Xc)) = 1 / 2 :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_comonotoneSum F 0 hcont) hp
  have hmem : mesRisk unitUniformMeasure (1 / 2) (Xc 0) (aggRisk Xc) ∈
      unconstrainedContMesSet F 0 (1 / 2) := by
    have h := mem_unconstrainedContMesSet_of_law hXc_m 0 hSc_cdf
    rwa [show (fun i ↦ unitUniformMeasure.map (Xc i)) = F from funext hXc_law] at h
  exact ⟨hcont, ⟨_, hmem⟩, hconc, hatt, hup⟩

/-- **Joint non-vacuity witness for Propositions 2.2 and 2.3 (`SharpnessAndErrata.lean`)**:
for `d = 3` standard uniform marginals `F i = unitUniformMeasure` at `p = 1 / 2`, both
symmetric-marginal lower-bound attainment (Proposition 2.2) and pairwise jointly mixable
lower-bound attainment (Proposition 2.3) apply simultaneously and yield `m_0^{cont}(1 / 2) =
  1 / 4`. -/
theorem exists_prop22_prop23_sharpness_witness :
    let F : Fin 3 → Measure ℝ := fun _ ↦ unitUniformMeasure
    IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F 1 else F 0) 1 ∧
    unconstrainedContLowerBound F 0 (1 / 2) = leftExpectedShortfall (F 0) (1 - 1 / 2) id ∧
    unconstrainedContLowerBound F 0 (1 / 2) = 1 / 4 := by
  intro F
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInt : Integrable id unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact continuous_id.continuousOn.integrableOn_Icc
  have hcont : Continuous (cdf unitUniformMeasure) :=
    continuous_cdf_of_nullSingletonClass unitUniformMeasure
  have hjm : IsJointlyMixableTupleWith (fun b : Fin 2 ↦ if b = 0 then F 1 else F 0) 1 := by
    rw [isJointlyMixableTupleWith_def]
    refine ⟨ℝ, inferInstance, unitUniformMeasure, inferInstance,
      fun b u ↦ if b = 0 then u else 1 - u, fun b ↦ ?_, fun b ↦ ?_, ?_⟩
    · fin_cases b <;> fun_prop
    · fin_cases b; · simp [F]
      · simpa [F] using map_unitUniform_one_sub
    · refine ae_of_all unitUniformMeasure fun u ↦ ?_; rw [Fin.sum_univ_two]; simp
  have hprop23 := unconstrainedContLowerBound_jointlyMixable_eq_lesRisk F 0 hInt hcont 1
    (by decide) 1 hjm ⟨2, by decide, by decide, hcont⟩ hp
  have hles : leftExpectedShortfall (F 0) (1 - 1 / 2) id = 1 / 4 := by
    rw [← lesRisk_def, lesRisk_unitUniformMeasure hp]; norm_num
  exact ⟨hjm, hprop23, hprop23.trans hles⟩

end PropositionWitnesses

/-! ### 5. Example 3.1 / Figure 2 Analytical Bounds and Spread Monotonicity -/

section TwoNormalSpreadMonotonicity

private lemma twoNormalAbrm_radicand_bounds {b₁ b₂ : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1) :
    0 ≤ 1 - b₁ ^ 2 ∧ 0 ≤ 1 - b₂ ^ 2 ∧
    0 < 1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) ∧
    0 ≤ 1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) ∧
    1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) ≤ 2 := by
  obtain ⟨h₁l, h₁u⟩ := abs_lt.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_lt.mp h₂
  have hb₁ : 0 < 1 - b₁ ^ 2 := by nlinarith
  have hb₂ : 0 < 1 - b₂ ^ 2 := by nlinarith
  have hprod : 0 < (1 - b₁ ^ 2) * (1 - b₂ ^ 2) := mul_pos hb₁ hb₂
  have hs_pos : 0 < √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) := Real.sqrt_pos.mpr hprod
  have hsum_pos : 0 < 1 + b₁ * b₂ := by nlinarith
  have hdiff_pos : 0 < 1 - b₁ * b₂ := by nlinarith
  have hle_sum : √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) ≤ 1 + b₁ * b₂ := by
    rw [Real.sqrt_le_left hsum_pos.le]
    nlinarith [sq_nonneg (b₁ + b₂)]
  have hle_diff : √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) ≤ 1 - b₁ * b₂ := by
    rw [Real.sqrt_le_left hdiff_pos.le]
    nlinarith [sq_nonneg (b₁ - b₂)]
  exact ⟨hb₁.le, hb₂.le, by linarith, by linarith, by linarith⟩

/-- **Example 3.1 analytical coefficient ordering and closed-form spread** (`\label{two normal
example}`, lines 344–346): for all `b₁, b₂ ∈ (-1, 1)`, the bivariate-normal benchmark
coefficients satisfy `0 ≤ twoNormalAbrmLowerCoeff b₁ b₂ ≤ twoNormalAbrmUpperCoeff b₁ b₂ ≤ 1`,
and the resulting `p`-invariant spread simplifies to
`1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂ =
  1 - √(1 + b₁ * b₂ - |b₁ + b₂|)`. -/
theorem twoNormalAbrm_coeffs_order_and_spread {b₁ b₂ : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1) :
    0 ≤ twoNormalAbrmLowerCoeff b₁ b₂ ∧
    twoNormalAbrmLowerCoeff b₁ b₂ ≤ twoNormalAbrmUpperCoeff b₁ b₂ ∧
    twoNormalAbrmUpperCoeff b₁ b₂ ≤ 1 ∧
    1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂ =
      1 - √(1 + b₁ * b₂ - |b₁ + b₂|) := by
  obtain ⟨hb₁, hb₂, hAp, hBn, hAle2⟩ := twoNormalAbrm_radicand_bounds h₁ h₂
  set R : ℝ := √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))
  set A : ℝ := (1 + b₁ * b₂ + R) / 2
  set B : ℝ := (1 + b₁ * b₂ - R) / 2
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_nonneg : 0 ≤ B := by dsimp [B]; linarith
  have hBA : B ≤ A := by dsimp [A, B]; linarith
  have hA_le1 : A ≤ 1 := by dsimp [A]; linarith
  have hmul_R : √(1 - b₁ ^ 2) * √(1 - b₂ ^ 2) = R := (Real.sqrt_mul hb₁ (1 - b₂ ^ 2)).symm
  have hU_eq : twoNormalAbrmUpperCoeff b₁ b₂ = √A := by
    have hnum : b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2)) = 2 * A := by
      rw [mul_add √(1 - b₁ ^ 2), Real.mul_self_sqrt hb₁, hmul_R]; dsimp [A]; ring
    have hden : 2 * (1 + b₁ * b₂ + R) = (2 * √A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le]; dsimp [A]; ring
    change (b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) + √(1 - b₂ ^ 2))) /
      √(2 * (1 + b₁ * b₂ + R)) = √A
    rw [hnum, hden, Real.sqrt_sq (by positivity : 0 ≤ 2 * √A)]
    have hsA : √A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    calc
      2 * A / (2 * √A) = A / √A := by field_simp [hsA]
      _ = (√A) ^ 2 / √A := by rw [Real.sq_sqrt hA_pos.le]
      _ = √A := by field_simp [hsA]
  have hL_eq : twoNormalAbrmLowerCoeff b₁ b₂ = √B := by
    have hnum : b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2)) = 2 * B := by
      rw [mul_sub √(1 - b₁ ^ 2), Real.mul_self_sqrt hb₁, hmul_R]; dsimp [B]; ring
    have hden : 2 * (1 + b₁ * b₂ - R) = (2 * √B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB_nonneg]; dsimp [B]; ring
    change (b₁ * (b₁ + b₂) + √(1 - b₁ ^ 2) * (√(1 - b₁ ^ 2) - √(1 - b₂ ^ 2))) /
      √(2 * (1 + b₁ * b₂ - R)) = √B
    rw [hnum, hden, Real.sqrt_sq (by positivity : 0 ≤ 2 * √B)]
    rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
    · rw [← hB0, Real.sqrt_zero]; norm_num
    · have hsB : √B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      calc
        2 * B / (2 * √B) = B / √B := by field_simp [hsB]
        _ = (√B) ^ 2 / √B := by rw [Real.sq_sqrt hB_pos.le]
        _ = √B := by field_simp [hsB]
  have hAB : A * B = ((b₁ + b₂) / 2) ^ 2 := by
    dsimp [A, B]
    have hR2 : R ^ 2 = (1 - b₁ ^ 2) * (1 - b₂ ^ 2) := Real.sq_sqrt (mul_nonneg hb₁ hb₂)
    nlinarith [hR2]
  have hsqrtAB : √A * √B = |b₁ + b₂| / 2 := by
    rw [← Real.sqrt_mul hA_pos.le, hAB, Real.sqrt_sq_eq_abs, abs_div,
      show |(2 : ℝ)| = 2 by norm_num]
  have hdiff_eq : √A - √B = √(1 + b₁ * b₂ - |b₁ + b₂|) := by
    have hdiff_nonneg : 0 ≤ √A - √B := sub_nonneg.mpr (Real.sqrt_le_sqrt hBA)
    rw [← Real.sqrt_sq hdiff_nonneg]
    congr 1
    rw [sub_sq, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_nonneg]
    have hAB2 : 2 * √A * √B = |b₁ + b₂| := by linarith [hsqrtAB]
    dsimp [A, B]
    linarith
  refine ⟨by rw [hL_eq]; exact Real.sqrt_nonneg B,
    by rw [hL_eq, hU_eq]; exact Real.sqrt_le_sqrt hBA,
    by rw [hU_eq, Real.sqrt_le_one]; exact hA_le1, ?_⟩
  rw [hU_eq, hL_eq]
  linarith [hdiff_eq]

/-- **Example 3.1 / Figure 2 spread monotonicity and unique minimum at `b₂ = -b₁`**
(`\label{two normal example}`, line 346, Figure `\label{normal distributed risks for b}`):
for any fixed `b₁ ∈ (-1, 1)`, the bivariate-normal ABRM spread improvement
`δ(b₂) = 1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂` is strictly decreasing
on `(-1, -b₁]`, strictly increasing on `[-b₁, 1)`, equals `1 - √(1 - b₁ ^ 2)` at `b₂ = -b₁`, and
achieves its strict global minimum over `(-1, 1)` uniquely at `b₂ = -b₁` (in particular, at
`b₂ = -3 / 10` when `b₁ = 3 / 10`). -/
theorem twoNormalAbrm_spread_monotone_and_min {b₁ : ℝ} (h₁ : |b₁| < 1) :
    let δ : ℝ → ℝ := fun b₂ ↦ 1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂
    StrictAntiOn δ (Set.Ioc (-1 : ℝ) (-b₁)) ∧
    StrictMonoOn δ (Set.Ico (-b₁) (1 : ℝ)) ∧
    δ (-b₁) = 1 - √(1 - b₁ ^ 2) ∧
    ∀ b₂ ∈ Set.Ioo (-1 : ℝ) 1, b₂ ≠ -b₁ → δ (-b₁) < δ b₂ := by
  intro δ
  obtain ⟨h₁l, h₁u⟩ := abs_lt.mp h₁
  have h1p : 0 < 1 + b₁ := by linarith
  have h1m : 0 < 1 - b₁ := by linarith
  have hneg_mem : |(-b₁)| < 1 := by rwa [abs_neg]
  have hleft_eq : ∀ b₂ ∈ Set.Ioc (-1 : ℝ) (-b₁), δ b₂ = 1 - √((1 + b₁) * (1 + b₂)) := by
    intro b₂ hb₂
    have h₂ : |b₂| < 1 := abs_lt.mpr ⟨hb₂.1, by linarith [hb₂.2]⟩
    have hsp := (twoNormalAbrm_coeffs_order_and_spread h₁ h₂).2.2.2
    have habs : |b₁ + b₂| = -(b₁ + b₂) := abs_of_nonpos (by linarith [hb₂.2])
    rw [show δ b₂ = 1 - √(1 + b₁ * b₂ - |b₁ + b₂|) from hsp, habs]
    congr 2; ring
  have hright_eq : ∀ b₂ ∈ Set.Ico (-b₁) (1 : ℝ), δ b₂ = 1 - √((1 - b₁) * (1 - b₂)) := by
    intro b₂ hb₂
    have h₂ : |b₂| < 1 := abs_lt.mpr ⟨by linarith [hb₂.1], hb₂.2⟩
    have hsp := (twoNormalAbrm_coeffs_order_and_spread h₁ h₂).2.2.2
    have habs : |b₁ + b₂| = b₁ + b₂ := abs_of_nonneg (by linarith [hb₂.1])
    rw [show δ b₂ = 1 - √(1 + b₁ * b₂ - |b₁ + b₂|) from hsp, habs]
    congr 2; ring
  have hanti : StrictAntiOn δ (Set.Ioc (-1 : ℝ) (-b₁)) := by
    intro x hx y hy hxy
    rw [hleft_eq x hx, hleft_eq y hy]
    have hlt : (1 + b₁) * (1 + x) < (1 + b₁) * (1 + y) :=
      mul_lt_mul_of_pos_left (by linarith) h1p
    have hsq := Real.sqrt_lt_sqrt (mul_nonneg h1p.le (by linarith [hx.1])) hlt
    linarith
  have hmono : StrictMonoOn δ (Set.Ico (-b₁) (1 : ℝ)) := by
    intro x hx y hy hxy
    rw [hright_eq x hx, hright_eq y hy]
    have hlt : (1 - b₁) * (1 - y) < (1 - b₁) * (1 - x) :=
      mul_lt_mul_of_pos_left (by linarith) h1m
    have hsq := Real.sqrt_lt_sqrt (mul_nonneg h1m.le (by linarith [hy.2])) hlt
    linarith
  have hval : δ (-b₁) = 1 - √(1 - b₁ ^ 2) := by
    have hsp := (twoNormalAbrm_coeffs_order_and_spread h₁ hneg_mem).2.2.2
    rw [show δ (-b₁) = 1 - √(1 + b₁ * -b₁ - |b₁ + -b₁|) from hsp]
    congr 2; simp; ring
  refine ⟨hanti, hmono, hval, fun b₂ hb₂ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hb₂.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hmono ⟨le_rfl, by linarith⟩ ⟨hgt.le, hb₂.2⟩ hgt

end TwoNormalSpreadMonotonicity

end Papers.arxiv_2504_19953
