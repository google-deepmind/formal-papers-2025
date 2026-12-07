module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Mohammed Es-Salih Benjrada,
   "A new class of tests for convex-ordered families based on expected order statistics",
   arXiv:2501.14075 (v2), https://arxiv.org/abs/2501.14075,
   DOI: https://doi.org/10.1214/25-EJS2398.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14075.Defs
public import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.FrechetMDA
public import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.HeavyTailSLLN
public import PaperLib.Statistics.Survival.Orderings

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.LogLogistic.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Order-Statistic Probability Bounds and L-Estimator Laws

Formalization of Sections 2.2 and 3 of
*A new class of tests for convex-ordered families based on expected order statistics*
(`arXiv:2501.14075v2`), inside `namespace Papers.«arxiv-2501.14075»` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Section 2.2 family characterizations**: `mem_concaveFamily_iff_concaveOn`,
  `nullHypothesis_iff_mem_inter`, `nullHypothesis_iff_exists_affine`,
  `convexFamily_uniformMeasure_iff`, `concaveFamily_uniformMeasure_iff`,
  `expectedOrderStatProb_uniformMeasure_eq`, `convexFamily_expMeasure_iff_isIFR`,
  `concaveFamily_expMeasure_iff_concaveOn_cumHazardFun`, `concaveFamily_expMeasure_iff_isDFR`,
  `expectedOrderStatProb_expMeasure_eq`, `quantile_map_neg_expMeasure`,
  `convexFamily_negExpMeasure_iff`, `concaveFamily_negExpMeasure_iff`,
  `expectedOrderStatProb_negExpMeasure_eq`, `quantile_logLogisticMeasure_one_one`,
  `convexFamily_logLogisticMeasure_iff`, `concaveFamily_logLogisticMeasure_iff`,
  `expectedOrderStatProb_logLogisticMeasure_eq`.
- **Proposition 1**: `expectedOrderStatProb_le_of_convexFamily`,
  `expectedOrderStatProb_lt_of_altPlusHypothesis`, `expectedOrderStatProb_le_of_concaveFamily`,
  `expectedOrderStatProb_lt_of_altMinusHypothesis`,
  `integrable_posPart_quantile_beta_of_convexFamily`,
  `expectedOrderStatProb_le_of_convexFamily_of_oneSided`, plus extended infinite-mean cases.
- **Corollary 1**: `cdf_integral_le_of_convexFamily`, `cdf_integral_lt_of_altPlusHypothesis`,
  `cdf_integral_le_of_concaveFamily`, `cdf_integral_lt_of_altMinusHypothesis`,
  `cdf_integral_le_half_of_convexFamily_uniform`,
  `cdf_integral_le_one_sub_exp_neg_one_of_convexFamily_exp`,
  `not_integrable_id_logLogisticMeasure_one_one`.
- **Proposition 2**: `avg_expectedOrderStatEst_eq_sampleMean`,
  `expectedOrderStatEst_succ_left`, `expectedOrderStatEst_succ_right`, and their stochastic
  counterparts `map_avg_expectedOrderStatEst_eq_map_sampleMean`,
  `stochOrderLe_expectedOrderStatEst_succ_left`, `stochOrderLe_expectedOrderStatEst_succ_right`.
- **Proposition 3 & Theorem 1**:
  `proposition3_slln_of_integrable`, `theorem1_heavyTail_slln_case1`,
  `theorem1_heavyTail_slln_case2`, `theorem1_heavyTail_slln_case3`, `theorem1_heavyTail_slln`,
  `tendsto_expectedOrderStatEst_ae_logLogisticMeasure`,
  `tendsto_expectedOrderStatEst_ae_cauchyMeasure`.

## Source correspondence

From `manuscript.tex`:

- Section 2.2 (`manuscript.tex:236-261`): convex/concave families and reference distributions.
- Proposition 1 (`manuscript.tex:243`, `252`) and Corollary 1 (`manuscript.tex:266-274`).
- Proposition 2 (`manuscript.tex:285`, `292`).
- Proposition 3 (`manuscript.tex:302`) and Theorem 1 (`manuscript.tex:313`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_14075

/-! ### Private Auxiliary Helpers -/

section Helpers

private lemma nullSingletonClass_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hμ.continuousAt⟩

private lemma continuous_cdf_uniformMeasure_zero_one : Continuous (cdf (uniformMeasure 0 1)) := by
  let _ : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_expMeasure_one : Continuous (cdf (expMeasure 1)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_neg_expMeasure_one :
    Continuous (cdf ((expMeasure 1).map Neg.neg)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass ((expMeasure 1).map Neg.neg) := ⟨fun x ↦ by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton x),
      show (Neg.neg ⁻¹' {x} : Set ℝ) = {-x} by ext y; simp]
    exact measure_singleton (μ := expMeasure 1) (-x)⟩
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_logLogisticMeasure_one_one :
    Continuous (cdf (logLogisticMeasure 1 1)) := by
  let _ : IsProbabilityMeasure (logLogisticMeasure 1 1) :=
    isProbabilityMeasure_logLogisticMeasure one_pos one_pos
  have _ : NullSingletonClass (logLogisticMeasure 1 1) := by
    rw [logLogisticMeasure_eq_withDensity]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms _

private lemma beta_left_pos {j : ℕ} (hj : 1 ≤ j) : (0 : ℝ) < (j : ℝ) := by
  exact_mod_cast (by omega : 0 < j)

private lemma beta_right_pos {j m : ℕ} (hjm : j ≤ m) : (0 : ℝ) < (m : ℝ) - (j : ℝ) + 1 := by
  have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
  linarith

private lemma map_quantile_beta_ae_mem_openSupportIoo {F : Measure ℝ}
    (hF : Continuous (cdf F)) (j m : ℕ) :
    ∀ᵐ x ∂((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile),
      x ∈ openSupportIoo F :=
  (ae_map_iff (p := fun x ↦ x ∈ openSupportIoo F)
    F.measurable_quantile.aemeasurable (isOpen_openSupportIoo hF).measurableSet).mpr
    ((ae_mem_Ioo_betaMeasure _ _).mono fun _ hu ↦ quantile_mem_openSupportIoo hF hu)

private lemma map_quantile_beta_comp_cdf {F G : Measure ℝ} (hF : Continuous (cdf F))
    (j m : ℕ) :
    ((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile).map
        (fun x ↦ G.quantile (cdf F x)) =
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map G.quantile := by
  have hm1 : Measurable (fun x : ℝ ↦ G.quantile (cdf F x)) :=
    G.measurable_quantile.comp (monotone_cdf F).measurable
  rw [Measure.map_map hm1 F.measurable_quantile]
  refine Measure.map_congr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)] with u hu
  simp only [Function.comp_apply, Measure.cdf_quantile F hF hu.1 hu.2]

private lemma integrable_id_map_quantile_beta {F : Measure ℝ} {j m : ℕ}
    (hFint : Integrable F.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Integrable id ((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) :=
  (integrable_map_measure aestronglyMeasurable_id F.measurable_quantile.aemeasurable).mpr hFint

private lemma integral_id_map_quantile_beta (F : Measure ℝ) (j m : ℕ) :
    ∫ x, x ∂((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) =
      expectedOrderStat F j m := by
  change ∫ x, id x ∂((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) =
    expectedOrderStat F j m
  rw [integral_map F.measurable_quantile.aemeasurable aestronglyMeasurable_id,
    expectedOrderStat_def]
  rfl

private lemma map_quantile_beta_Ioo_pos {F : Measure ℝ} (hF : Continuous (cdf F))
    (hmonoF : StrictMonoOn (cdf F) (openSupportIoo F)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ openSupportIoo F) :
    0 < ((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) (Set.Ioo a b) := by
  set β := betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)
  set a' : ℝ := (2 * a + b) / 3 with ha'_def
  set b' : ℝ := (a + 2 * b) / 3 with hb'_def
  have ha' : a' ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hb' : b' ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hab' : a' < b' := by linarith
  have ha'_supp : a' ∈ openSupportIoo F := hsub ha'
  have hb'_supp : b' ∈ openSupportIoo F := hsub hb'
  have ha'_Ioo : cdf F a' ∈ Set.Ioo (0 : ℝ) 1 := mem_openSupportIoo_iff.mp ha'_supp
  have hb'_Ioo : cdf F b' ∈ Set.Ioo (0 : ℝ) 1 := mem_openSupportIoo_iff.mp hb'_supp
  have hmonoF' : StrictMonoOn (cdf F) (cdf F ⁻¹' Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦
    hmonoF (mem_openSupportIoo_iff.mpr hx) (mem_openSupportIoo_iff.mpr hy) hxy
  have hu₁₂ : cdf F a' < cdf F b' := hmonoF ha'_supp hb'_supp hab'
  have hpre : Set.Ioo (cdf F a') (cdf F b') ⊆ F.quantile ⁻¹' Set.Ioo a b := by
    intro u hu
    have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha'_Ioo.1.trans hu.1, hu.2.trans hb'_Ioo.2⟩
    have hq₁ : F.quantile (cdf F a') < F.quantile u :=
      Measure.strictMonoOn_quantile F hF ha'_Ioo hu01 hu.1
    have hq₂ : F.quantile u < F.quantile (cdf F b') :=
      Measure.strictMonoOn_quantile F hF hu01 hb'_Ioo hu.2
    rw [Measure.quantile_cdf F hmonoF' ha'_Ioo] at hq₁
    rw [Measure.quantile_cdf F hmonoF' hb'_Ioo] at hq₂
    exact ⟨ha'.1.trans hq₁, hq₂.trans hb'.2⟩
  rw [Measure.map_apply F.measurable_quantile measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (measure_mono hpre)
  have hmid : (cdf F a' + cdf F b') / 2 ∈ Set.Ioo (cdf F a') (cdf F b') :=
    ⟨by linarith, by linarith⟩
  have hsupp : (cdf F a' + cdf F b') / 2 ∈ β.support := by
    rw [support_betaMeasure (beta_left_pos hj) (beta_right_pos hjm)]
    exact ⟨by linarith [ha'_Ioo.1, hu₁₂], by linarith [hb'_Ioo.2, hu₁₂]⟩
  exact (Measure.mem_support_iff_forall _).mp hsupp _ (isOpen_Ioo.mem_nhds hmid)

private lemma quantile_third_twoThirds {F : Measure ℝ} (hF : Continuous (cdf F)) :
    F.quantile (1 / 3) ∈ openSupportIoo F ∧ F.quantile (2 / 3) ∈ openSupportIoo F ∧
      cdf F (F.quantile (1 / 3)) = 1 / 3 ∧ cdf F (F.quantile (2 / 3)) = 2 / 3 ∧
      F.quantile (1 / 3) < F.quantile (2 / 3) := by
  have hu0 : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu1 : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨quantile_mem_openSupportIoo hF hu0, quantile_mem_openSupportIoo hF hu1,
    Measure.cdf_quantile F hF hu0.1 hu0.2, Measure.cdf_quantile F hF hu1.1 hu1.2,
    Measure.strictMonoOn_quantile F hF hu0 hu1 (by norm_num)⟩

private lemma supporting_secant_thirds {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) :
    let x₀ := F.quantile (1 / 3)
    let x₁ := F.quantile (2 / 3)
    let s := (G.quantile (cdf F x₁) - G.quantile (cdf F x₀)) / (x₁ - x₀)
    x₀ ∈ openSupportIoo F ∧ x₁ ∈ openSupportIoo F ∧ x₀ < x₁ ∧
      G.quantile (cdf F x₀) = G.quantile (1 / 3) ∧ 0 < s := by
  obtain ⟨hx₀, hx₁, hcdf₀, hcdf₁, hx₀₁⟩ := quantile_third_twoThirds hF
  have hq0 : G.quantile (cdf F (F.quantile (1 / 3))) = G.quantile (1 / 3) := by rw [hcdf₀]
  have hq1 : G.quantile (cdf F (F.quantile (2 / 3))) = G.quantile (2 / 3) := by rw [hcdf₁]
  have hG01 : G.quantile (1 / 3) < G.quantile (2 / 3) := (quantile_third_twoThirds hG).2.2.2.2
  refine ⟨hx₀, hx₁, hx₀₁, hq0, ?_⟩
  rw [hq0, hq1]
  exact div_pos (sub_pos.mpr hG01) (sub_pos.mpr hx₀₁)

end Helpers

/-! ### 1. Section 2.2 Family Characterizations -/

section FamilyCharacterizations

/-- Inverse concavity characterization of `concaveFamily`: for continuous CDFs `F` and `G`,
`F ∈ concaveFamily G` if and only if `G.quantile ∘ cdf F` is concave on `openSupportIoo F`. -/
theorem mem_concaveFamily_iff_concaveOn {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) :
    F ∈ concaveFamily G ↔ ConcaveOn ℝ (openSupportIoo F) (fun x ↦ G.quantile (cdf F x)) := by
  rw [mem_concaveFamily_iff, convexTransformLe_iff_concaveOn_quantile_comp_cdf hG hF]

/-- Mutual convex-transform membership equivalence: for continuous probability measures `F`
and `G` with `StrictMonoOn (cdf G) (openSupportIoo G)`, `nullHypothesis F G` holds if and only if
`F ∈ convexFamily G ∩ concaveFamily G`. -/
theorem nullHypothesis_iff_mem_inter {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hmono : StrictMonoOn (cdf G) (openSupportIoo G)) :
    nullHypothesis F G ↔ F ∈ convexFamily G ∩ concaveFamily G := by
  rw [nullHypothesis_iff, Set.mem_inter_iff, mem_convexFamily_iff, mem_concaveFamily_iff,
    and_comm, convexTransformLe_and_convexTransformLe_iff_samePosAffineType hG hF hmono]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Variant of `nullHypothesis_iff_mem_inter` assuming strict monotonicity of `cdf F` on
`openSupportIoo F`. -/
theorem nullHypothesis_iff_mem_inter_of_strictMonoOn_left {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hmono : StrictMonoOn (cdf F) (openSupportIoo F)) :
    nullHypothesis F G ↔ F ∈ convexFamily G ∩ concaveFamily G := by
  rw [nullHypothesis_iff, Set.mem_inter_iff, mem_convexFamily_iff, mem_concaveFamily_iff,
    convexTransformLe_and_convexTransformLe_iff_samePosAffineType hF hG hmono]

/-- Affine characterization of `nullHypothesis`: for continuous probability measures `F` and `G`
with `StrictMonoOn (cdf G) (openSupportIoo G)`, `nullHypothesis F G` holds if and only if
`G.quantile ∘ cdf F` is affine on `openSupportIoo F`. -/
theorem nullHypothesis_iff_exists_affine {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hmono : StrictMonoOn (cdf G) (openSupportIoo G)) :
    nullHypothesis F G ↔
      ∃ a b : ℝ, ∀ x ∈ openSupportIoo F, G.quantile (cdf F x) = a * x + b := by
  rw [nullHypothesis_iff]
  refine ⟨fun h ↦ ?_, samePosAffineType_of_exists_affine_quantile_comp_cdf hF hG⟩
  have hconv : ConvexTransformLe F G := convexTransformLe_of_samePosAffineType h hmono
  exact (hconv.samePosAffineType_iff_exists_affine hF hG).mp h

/-- Uniform convex family characterization: `F ∈ convexFamily (uniformMeasure 0 1)` if and only if
`cdf F` is convex on `openSupportIoo F`. -/
theorem convexFamily_uniformMeasure_iff {F : Measure ℝ} :
    F ∈ convexFamily (uniformMeasure 0 1) ↔ ConvexOn ℝ (openSupportIoo F) (cdf F) := by
  rw [mem_convexFamily_iff, convexTransformLe_iff]
  exact ⟨fun h ↦ h.congr fun x hx ↦ by
      dsimp only
      rw [quantile_uniformMeasure zero_lt_one (mem_openSupportIoo_iff.mp hx)]; ring,
    fun h ↦ h.congr fun x hx ↦ by
      rw [quantile_uniformMeasure zero_lt_one (mem_openSupportIoo_iff.mp hx)]; ring⟩

/-- Uniform concave family characterization: for `Continuous (cdf F)`,
`F ∈ concaveFamily (uniformMeasure 0 1)` if and only if `cdf F` is concave on
`openSupportIoo F`. -/
theorem concaveFamily_uniformMeasure_iff {F : Measure ℝ} (hF : Continuous (cdf F)) :
    F ∈ concaveFamily (uniformMeasure 0 1) ↔ ConcaveOn ℝ (openSupportIoo F) (cdf F) := by
  rw [mem_concaveFamily_iff_concaveOn hF continuous_cdf_uniformMeasure_zero_one]
  exact ⟨fun h ↦ h.congr fun x hx ↦ by
      dsimp only
      rw [quantile_uniformMeasure zero_lt_one (mem_openSupportIoo_iff.mp hx)]; ring,
    fun h ↦ h.congr fun x hx ↦ by
      rw [quantile_uniformMeasure zero_lt_one (mem_openSupportIoo_iff.mp hx)]; ring⟩

/-- Closed-form reference evaluation for `uniformMeasure 0 1`:
`expectedOrderStatProb (uniformMeasure 0 1) j m = j / (m + 1)`. -/
theorem expectedOrderStatProb_uniformMeasure_eq {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStatProb (uniformMeasure 0 1) j m = (j : ℝ) / ((m : ℝ) + 1) :=
  expectedOrderStatProb_uniformMeasure hj hjm

/-- Exponential convex family characterization: a continuous probability law `F` supported on
`[0, ∞)` lies in `convexFamily (expMeasure 1)` if and only if `IsIFR F`. -/
theorem convexFamily_expMeasure_iff_isIFR {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) (h0 : F (Set.Iio 0) = 0) :
    F ∈ convexFamily (expMeasure 1) ↔ IsIFR F := by
  rw [mem_convexFamily_iff, convexTransformLe_expMeasure_iff_isIFR hF h0]

/-- Exponential concave family characterization in terms of the cumulative hazard function:
for continuous `cdf F`, `F ∈ concaveFamily (expMeasure 1)` if and only if `cumHazardFun F` is
concave on `openSupportIoo F`. -/
theorem concaveFamily_expMeasure_iff_concaveOn_cumHazardFun {F : Measure ℝ}
    (hF : Continuous (cdf F)) :
    F ∈ concaveFamily (expMeasure 1) ↔ ConcaveOn ℝ (openSupportIoo F) (cumHazardFun F) := by
  rw [mem_concaveFamily_iff_concaveOn hF continuous_cdf_expMeasure_one]
  have hcongr : ∀ x ∈ openSupportIoo F, (expMeasure 1).quantile (cdf F x) = cumHazardFun F x :=
    fun x hx ↦ by
      rw [quantile_expMeasure one_pos (mem_openSupportIoo_iff.mp hx), div_one, cumHazardFun_def,
        survivalFun_def]
  exact ⟨fun h ↦ h.congr hcongr, fun h ↦ h.congr fun x hx ↦ (hcongr x hx).symm⟩

/-- Any continuous probability law in `concaveFamily (expMeasure 1)` has strictly positive
survival function everywhere on `ℝ`. -/
theorem survivalFun_pos_of_mem_concaveFamily_expMeasure {F : Measure ℝ}
    (hF : Continuous (cdf F)) (hmem : F ∈ concaveFamily (expMeasure 1)) (t : ℝ) :
    0 < survivalFun F t := by
  by_contra hle
  push Not at hle
  have hcdf_eq1 : cdf F t = 1 :=
    le_antisymm (cdf_le_one F t) (by rw [survivalFun_def] at hle; linarith)
  have hconc : ConcaveOn ℝ (openSupportIoo F) (cumHazardFun F) :=
    (concaveFamily_expMeasure_iff_concaveOn_cumHazardFun hF).mp hmem
  set W : Set ℝ := {x : ℝ | cdf F x = 1}
  have hW_ne : W.Nonempty := ⟨t, hcdf_eq1⟩
  have hW_bdd : BddBelow W := by
    obtain ⟨L, hL⟩ := ((tendsto_cdf_atBot F).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨L, fun x hx ↦ le_of_not_gt fun hxL ↦ by
      have : cdf F x ≤ cdf F L := monotone_cdf F hxL.le
      linarith [show cdf F x = 1 from hx, hL]⟩
  set b : ℝ := sInf W
  have hb_mem : cdf F b = 1 := (isClosed_singleton.preimage hF).csInf_mem hW_ne hW_bdd
  set x₀ : ℝ := F.quantile (1 / 3)
  set x₁ : ℝ := F.quantile (2 / 3)
  obtain ⟨hx₀, hx₁, _, hcdf₁, hx₀₁⟩ := quantile_third_twoThirds hF
  have hx₁b : x₁ < b := lt_of_not_ge fun hbx ↦ by
    have : cdf F b ≤ cdf F x₁ := monotone_cdf F hbx
    linarith
  have hIoo_sub : Set.Ioo x₁ b ⊆ openSupportIoo F := fun y hy ↦ by
    refine mem_openSupportIoo_iff.mpr
      ⟨lt_of_lt_of_le (mem_openSupportIoo_iff.mp hx₀).1
        (monotone_cdf F (hx₀₁.trans hy.1).le), ?_⟩
    refine lt_of_le_of_ne (cdf_le_one F y) fun heq ↦ ?_
    exact hy.2.not_ge (csInf_le hW_bdd heq)
  set slope₀ : ℝ := (cumHazardFun F x₁ - cumHazardFun F x₀) / (x₁ - x₀)
  set B : ℝ := cumHazardFun F x₁ + max slope₀ 0 * (b - x₁)
  have htend : Tendsto (fun y : ℝ ↦ 1 - cdf F y) (𝓝[<] b) (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ 1 - cdf F y) (𝓝[<] b) (𝓝 (1 - cdf F b)) :=
      (tendsto_const_nhds.sub hF.continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio b))
    rwa [hb_mem, sub_self] at hlim
  have hev : ∀ᶠ y in 𝓝[<] b, y ∈ Set.Ioo x₁ b ∧ 1 - cdf F y < Real.exp (-B) :=
    Filter.inter_mem (Ioo_mem_nhdsLT hx₁b) (htend.eventually (Iio_mem_nhds (Real.exp_pos (-B))))
  obtain ⟨y, hy_mem, hy_small⟩ := hev.exists
  have hy_supp : y ∈ openSupportIoo F := hIoo_sub hy_mem
  have hS_pos : 0 < survivalFun F y :=
    survivalFun_pos_iff_cdf_lt_one.mpr (mem_openSupportIoo_iff.mp hy_supp).2
  have hB_lt : B < cumHazardFun F y := by
    rw [cumHazardFun_def, lt_neg]
    exact (Real.log_lt_iff_lt_exp hS_pos).mpr (by rw [survivalFun_def]; exact hy_small)
  have hslope := hconc.neg.slope_mono_adjacent hx₀ hy_supp hx₀₁ hy_mem.1
  simp only [Pi.neg_apply] at hslope
  have hslope' : (cumHazardFun F y - cumHazardFun F x₁) / (y - x₁) ≤ slope₀ := by
    dsimp only [slope₀]
    linarith [show (-cumHazardFun F x₁ - -cumHazardFun F x₀) / (x₁ - x₀) = -slope₀ by
        dsimp only [slope₀]; ring,
      show (-cumHazardFun F y - -cumHazardFun F x₁) / (y - x₁) =
        -((cumHazardFun F y - cumHazardFun F x₁) / (y - x₁)) by ring]
  have hyx₁ : 0 < y - x₁ := sub_pos.mpr hy_mem.1
  have hmul : cumHazardFun F y - cumHazardFun F x₁ ≤ slope₀ * (y - x₁) :=
    (div_le_iff₀ hyx₁).mp hslope'
  have hbd : slope₀ * (y - x₁) ≤ max slope₀ 0 * (b - x₁) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hyx₁.le).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hy_mem.2.le x₁) (le_max_right _ _))
  linarith

/-- Exponential concave family characterization: for a continuous probability law `F` with
`F (Set.Iio 0) = 0` and essential left support endpoint at `0` (`∀ t > 0, 0 < cdf F t`),
`F ∈ concaveFamily (expMeasure 1)` if and only if `IsDFR F`. -/
theorem concaveFamily_expMeasure_iff_isDFR {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) (h0 : F (Set.Iio 0) = 0) (hpos : ∀ t > 0, 0 < cdf F t) :
    F ∈ concaveFamily (expMeasure 1) ↔ IsDFR F := by
  have _ : NullSingletonClass F := nullSingletonClass_of_continuous_cdf hF
  have hS0 : 0 < survivalFun F 0 := by
    rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]; exact zero_lt_one
  have hcdf0 : cdf F 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero F h0
  rw [concaveFamily_expMeasure_iff_concaveOn_cumHazardFun hF,
    isDFR_iff_concaveOn_cumHazardFun hS0]
  constructor
  · intro hconc
    have hmem : F ∈ concaveFamily (expMeasure 1) :=
      (concaveFamily_expMeasure_iff_concaveOn_cumHazardFun hF).mpr hconc
    have hSpos : ∀ t ≥ 0, 0 < survivalFun F t :=
      fun t _ ↦ survivalFun_pos_of_mem_concaveFamily_expMeasure hF hmem t
    refine ⟨hSpos, ?_⟩
    have hIoi : openSupportIoo F = Set.Ioi 0 := by
      ext t
      rw [mem_openSupportIoo_iff, Set.mem_Ioi]
      refine ⟨fun ht ↦ lt_of_not_ge fun hle ↦ ?_,
        fun ht ↦ ⟨hpos t ht, survivalFun_pos_iff_cdf_lt_one.mp (hSpos t ht.le)⟩⟩
      have : cdf F t ≤ cdf F 0 := monotone_cdf F hle
      linarith [ht.1]
    rw [hIoi] at hconc
    rw [← neg_convexOn_iff]
    have hcont0 : ContinuousAt (fun t : ℝ ↦ -cumHazardFun F t) 0 := by
      rw [show (fun t : ℝ ↦ -cumHazardFun F t) = fun t ↦ Real.log (survivalFun F t) by
        ext t; rw [cumHazardFun_def, neg_neg]]
      exact (continuous_survivalFun_of_noAtoms F).continuousAt.log hS0.ne'
    refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} hx _ hxy hyz ↦ ?_
    rcases hx.eq_or_lt with rfl | hxpos
    · have htend : Tendsto (fun t : ℝ ↦ (-cumHazardFun F y - -cumHazardFun F t) / (y - t))
          (𝓝[>] 0) (𝓝 ((-cumHazardFun F y - -cumHazardFun F 0) / (y - 0))) :=
        (tendsto_const_nhds.sub (hcont0.tendsto.mono_left nhdsWithin_le_nhds)).div
          (tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))
          (sub_pos.mpr hxy).ne'
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hxy] with t ht
      exact hconc.neg.slope_mono_adjacent ht.1 (hx.trans_lt (hxy.trans hyz)) ht.2 hyz
    · exact hconc.neg.slope_mono_adjacent hxpos (hxpos.trans (hxy.trans hyz)) hxy hyz
  · rintro ⟨_, hconc⟩
    have hsub : openSupportIoo F ⊆ Set.Ici 0 := fun t ht ↦ le_of_not_gt fun hlt ↦ by
      have : cdf F t ≤ cdf F 0 := monotone_cdf F hlt.le
      linarith [(mem_openSupportIoo_iff.mp ht).1]
    exact hconc.subset hsub (convex_openSupportIoo F)

/-- Exact characterization of `IsDFR` for continuous probability laws supported on `[0, ∞)`:
`IsDFR F` holds if and only if `F ∈ concaveFamily (expMeasure 1)` and `0 < cdf F t` for all
`t > 0` (no dead zone `[0, a]` with `a > 0`). -/
theorem isDFR_iff_mem_concaveFamily_expMeasure_and_cdf_pos {F : Measure ℝ}
    [IsProbabilityMeasure F] (hF : Continuous (cdf F)) (h0 : F (Set.Iio 0) = 0) :
    IsDFR F ↔ F ∈ concaveFamily (expMeasure 1) ∧ ∀ t > 0, 0 < cdf F t := by
  have _ : NullSingletonClass F := nullSingletonClass_of_continuous_cdf hF
  have hS0 : 0 < survivalFun F 0 := by
    rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]; exact zero_lt_one
  constructor
  · intro hdfr
    have hpos : ∀ t > 0, 0 < cdf F t := fun t ht ↦ by
      by_contra hle
      push Not at hle
      have hct : cdf F t = 0 := le_antisymm hle (cdf_nonneg F t)
      obtain ⟨hSpos, hconc⟩ := (isDFR_iff_concaveOn_cumHazardFun hS0).mp hdfr
      have hcum0 : cumHazardFun F 0 = 0 :=
        cumHazardFun_zero_eq_zero_of_measure_Iio_eq_zero h0
      have hcumt : cumHazardFun F t = 0 :=
        cumHazardFun_of_survivalFun_eq_one (by rw [survivalFun_def, hct, sub_zero])
      have hcdf_zero : ∀ x > t, cdf F x = 0 := fun x hx ↦ by
        have hx0 : 0 < x := ht.trans hx
        have ha0 : 0 ≤ 1 - t / x := sub_nonneg.mpr ((div_le_one hx0).mpr hx.le)
        have hb0 : 0 ≤ t / x := div_nonneg ht.le hx0.le
        have hab : (1 - t / x) + t / x = 1 := by ring
        have hcv := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0.le ha0 hb0 hab
        have harg : (1 - t / x) • (0 : ℝ) + (t / x) • x = t := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact div_mul_cancel₀ t hx0.ne'
        rw [harg, hcum0, hcumt] at hcv
        simp only [smul_eq_mul, mul_zero, zero_add] at hcv
        have hnonneg : 0 ≤ (t / x) * cumHazardFun F x :=
          mul_nonneg hb0 (cumHazardFun_nonneg F x)
        have hmul0 : (t / x) * cumHazardFun F x = 0 := le_antisymm hcv hnonneg
        have hcumx0 : cumHazardFun F x = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left (div_pos ht hx0).ne'
        have hSx : survivalFun F x = 1 := by
          rw [survivalFun_eq_exp_neg_cumHazardFun (hSpos x hx0.le), hcumx0, neg_zero,
            Real.exp_zero]
        rw [survivalFun_def] at hSx; linarith
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_cdf_atTop F).eventually
        (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      have hbig : cdf F (max t M + 1) = 0 :=
        hcdf_zero _ (lt_of_le_of_lt (le_max_left t M) (lt_add_one _))
      have hbig2 : 1 / 2 < cdf F (max t M + 1) :=
        hM (max t M + 1) ((le_max_right t M).trans (lt_add_one _).le)
      linarith
    exact ⟨(concaveFamily_expMeasure_iff_isDFR hF h0 hpos).mpr hdfr, hpos⟩
  · rintro ⟨hmem, hpos⟩
    exact (concaveFamily_expMeasure_iff_isDFR hF h0 hpos).mp hmem

/-- Closed-form reference evaluation for `expMeasure 1`:
`expectedOrderStatProb (expMeasure 1) j m = 1 - exp (- ∑ k ∈ Icc (m - j + 1) m, k⁻¹)`. -/
theorem expectedOrderStatProb_expMeasure_eq {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStatProb (expMeasure 1) j m =
      1 - Real.exp (-∑ k ∈ Finset.Icc (m - j + 1) m, (k : ℝ)⁻¹) :=
  expectedOrderStatProb_expMeasure hj hjm

/-- Interior quantile of the reflected unit exponential law `(expMeasure 1).map Neg.neg`:
`((expMeasure 1).map Neg.neg).quantile u = Real.log u` for `u ∈ Set.Ioo 0 1`. -/
theorem quantile_map_neg_expMeasure {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ((expMeasure 1).map Neg.neg).quantile u = Real.log u := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hcont : ContinuousWithinAt (expMeasure 1).quantile (Set.Ioi (1 - u)) (1 - u) := by
    have hcontOn : ContinuousOn (fun v : ℝ ↦ -Real.log (1 - v)) (Set.Ioo (0 : ℝ) 1) :=
      (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).log
        fun v (hv : v ∈ Set.Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hv.2).ne').neg
    have heq : Set.EqOn (expMeasure 1).quantile (fun v ↦ -Real.log (1 - v)) (Set.Ioo 0 1) :=
      fun _ hv ↦ by rw [quantile_expMeasure one_pos hv, div_one]
    have hca : ContinuousAt (expMeasure 1).quantile (1 - u) :=
      (hcontOn.congr heq).continuousAt (isOpen_Ioo.mem_nhds hu')
    exact hca.continuousWithinAt
  rw [Measure.quantile_map_of_antitone (fun _ _ h ↦ neg_le_neg h) continuous_neg hu.1 hu.2,
    Measure.upperQuantile_eq_quantile_of_continuousWithinAt (expMeasure 1) hcont,
    quantile_expMeasure one_pos hu', div_one, sub_sub_cancel, neg_neg]

/-- Negative exponential convex family characterization (IRHR):
`F ∈ convexFamily ((expMeasure 1).map Neg.neg) ↔ ConvexOn ℝ (openSupportIoo F) (log ∘ cdf F)`. -/
theorem convexFamily_negExpMeasure_iff {F : Measure ℝ} :
    F ∈ convexFamily ((expMeasure 1).map Neg.neg) ↔
      ConvexOn ℝ (openSupportIoo F) (fun x ↦ Real.log (cdf F x)) := by
  rw [mem_convexFamily_iff, convexTransformLe_iff]
  exact ⟨fun h ↦ h.congr fun x hx ↦ quantile_map_neg_expMeasure (mem_openSupportIoo_iff.mp hx),
    fun h ↦ h.congr fun x hx ↦ (quantile_map_neg_expMeasure (mem_openSupportIoo_iff.mp hx)).symm⟩

/-- Negative exponential concave family characterization (DRHR): for `Continuous (cdf F)`,
`F ∈ concaveFamily ((expMeasure 1).map Neg.neg) ↔ ConcaveOn ℝ (openSupportIoo F) (log ∘ cdf F)`.
-/
theorem concaveFamily_negExpMeasure_iff {F : Measure ℝ} (hF : Continuous (cdf F)) :
    F ∈ concaveFamily ((expMeasure 1).map Neg.neg) ↔
      ConcaveOn ℝ (openSupportIoo F) (fun x ↦ Real.log (cdf F x)) := by
  rw [mem_concaveFamily_iff_concaveOn hF continuous_cdf_neg_expMeasure_one]
  exact ⟨fun h ↦ h.congr fun x hx ↦ quantile_map_neg_expMeasure (mem_openSupportIoo_iff.mp hx),
    fun h ↦ h.congr fun x hx ↦ (quantile_map_neg_expMeasure (mem_openSupportIoo_iff.mp hx)).symm⟩

/-- Closed-form reference evaluation for `(expMeasure 1).map Neg.neg`:
`expectedOrderStatProb ((expMeasure 1).map Neg.neg) j m = exp (- ∑ k ∈ Icc j m, k⁻¹)`. -/
theorem expectedOrderStatProb_negExpMeasure_eq {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStatProb ((expMeasure 1).map Neg.neg) j m =
      Real.exp (-∑ k ∈ Finset.Icc j m, (k : ℝ)⁻¹) :=
  expectedOrderStatProb_map_neg_expMeasure hj hjm

/-- Interior quantile of the unit log-logistic law `logLogisticMeasure 1 1`:
`(logLogisticMeasure 1 1).quantile u = u / (1 - u)` for `u ∈ Set.Ioo 0 1`. -/
theorem quantile_logLogisticMeasure_one_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (logLogisticMeasure 1 1).quantile u = u / (1 - u) := by
  rw [quantile_logLogisticMeasure one_pos one_pos hu, inv_one, Real.rpow_one, one_mul]

/-- Log-logistic convex family characterization (IOR):
`F ∈ convexFamily (logLogisticMeasure 1 1)` if and only if the odds function
`x ↦ cdf F x / (1 - cdf F x)` is convex on `openSupportIoo F`. -/
theorem convexFamily_logLogisticMeasure_iff {F : Measure ℝ} :
    F ∈ convexFamily (logLogisticMeasure 1 1) ↔
      ConvexOn ℝ (openSupportIoo F) (fun x ↦ cdf F x / (1 - cdf F x)) := by
  rw [mem_convexFamily_iff, convexTransformLe_iff]
  exact ⟨fun h ↦ h.congr fun x hx ↦
      quantile_logLogisticMeasure_one_one (mem_openSupportIoo_iff.mp hx),
    fun h ↦ h.congr fun x hx ↦
      (quantile_logLogisticMeasure_one_one (mem_openSupportIoo_iff.mp hx)).symm⟩

/-- Log-logistic concave family characterization (DOR): for `Continuous (cdf F)`,
`F ∈ concaveFamily (logLogisticMeasure 1 1)` if and only if the odds function
`x ↦ cdf F x / (1 - cdf F x)` is concave on `openSupportIoo F`. -/
theorem concaveFamily_logLogisticMeasure_iff {F : Measure ℝ} (hF : Continuous (cdf F)) :
    F ∈ concaveFamily (logLogisticMeasure 1 1) ↔
      ConcaveOn ℝ (openSupportIoo F) (fun x ↦ cdf F x / (1 - cdf F x)) := by
  rw [mem_concaveFamily_iff_concaveOn hF continuous_cdf_logLogisticMeasure_one_one]
  exact ⟨fun h ↦ h.congr fun x hx ↦
      quantile_logLogisticMeasure_one_one (mem_openSupportIoo_iff.mp hx),
    fun h ↦ h.congr fun x hx ↦
      (quantile_logLogisticMeasure_one_one (mem_openSupportIoo_iff.mp hx)).symm⟩

/-- Closed-form reference evaluation for `logLogisticMeasure 1 1`:
`expectedOrderStatProb (logLogisticMeasure 1 1) j m = j / m` for `1 ≤ j < m`. -/
theorem expectedOrderStatProb_logLogisticMeasure_eq {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    expectedOrderStatProb (logLogisticMeasure 1 1) j m = (j : ℝ) / (m : ℝ) :=
  expectedOrderStatProb_logLogisticMeasure hj hjm

end FamilyCharacterizations

/-! ### 2. Proposition 1: Order-Statistic Probability Bounds and Extended Integrability -/

section Proposition1

private lemma isProbabilityMeasure_map_quantile_beta (F : Measure ℝ) {j m : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) :
    IsProbabilityMeasure ((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) :=
  let _ := isProbabilityMeasureBeta (beta_left_pos hj) (beta_right_pos hjm)
  (Measure.isProbabilityMeasure_map_iff F.measurable_quantile.aemeasurable).mpr inferInstance

private lemma integrable_and_integral_quantile_comp_cdf_beta {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (j m : ℕ)
    (hGint : Integrable G.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Integrable (fun x ↦ G.quantile (cdf F x))
        ((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) ∧
      ∫ x, G.quantile (cdf F x)
        ∂((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) =
      expectedOrderStat G j m := by
  have hmφ : Measurable (fun x : ℝ ↦ G.quantile (cdf F x)) :=
    G.measurable_quantile.comp (monotone_cdf F).measurable
  have hint : Integrable (fun x ↦ G.quantile (cdf F x))
      ((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile) := by
    have hmap_int : Integrable id
        (((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile).map
          fun x ↦ G.quantile (cdf F x)) := by
      rw [map_quantile_beta_comp_cdf hF j m]
      exact integrable_id_map_quantile_beta hGint
    exact (integrable_map_measure aestronglyMeasurable_id hmφ.aemeasurable).mp hmap_int
  refine ⟨hint, ?_⟩
  calc ∫ x, G.quantile (cdf F x)
        ∂((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile)
      = ∫ y, y ∂(((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map F.quantile).map
          fun x ↦ G.quantile (cdf F x)) :=
        (integral_map hmφ.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ y, y ∂((betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)).map G.quantile) := by
        rw [map_quantile_beta_comp_cdf hF j m]
    _ = expectedOrderStat G j m := integral_id_map_quantile_beta G j m

private lemma expectedOrderStat_mem_openSupportIoo {F : Measure ℝ}
    (hF : Continuous (cdf F)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    expectedOrderStat F j m ∈ openSupportIoo F := by
  let _ := isProbabilityMeasure_map_quantile_beta F hj hjm
  have hmem := ((convexOn_id (convex_openSupportIoo F)).map_integral_le_of_open
    (isOpen_openSupportIoo hF) (map_quantile_beta_ae_mem_openSupportIoo hF j m)
    (integrable_id_map_quantile_beta hFint) (integrable_id_map_quantile_beta hFint)).1
  rwa [integral_id_map_quantile_beta F j m] at hmem

/-- **Proposition 1 (convex-family upper bound, finite expectations)**: if `F ∈ convexFamily G`
for continuous probability laws `F` and `G` whose `j`-th order statistics out of `m` have finite
expectations, then `expectedOrderStatProb F j m ≤ expectedOrderStatProb G j m`. -/
theorem expectedOrderStatProb_le_of_convexFamily {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hGint : Integrable G.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFG : F ∈ convexFamily G) :
    expectedOrderStatProb F j m ≤ expectedOrderStatProb G j m := by
  let _ := isProbabilityMeasure_map_quantile_beta F hj hjm
  obtain ⟨hφ_int, h_eq2⟩ := integrable_and_integral_quantile_comp_cdf_beta hF j m hGint
  have hconv : ConvexOn ℝ (openSupportIoo F) (fun x ↦ G.quantile (cdf F x)) :=
    convexTransformLe_iff.mp (mem_convexFamily_iff.mp hFG)
  have hjensen := hconv.map_integral_le_of_open (isOpen_openSupportIoo hF)
    (map_quantile_beta_ae_mem_openSupportIoo hF j m)
    (integrable_id_map_quantile_beta hFint) hφ_int
  rw [integral_id_map_quantile_beta F j m, h_eq2] at hjensen
  have hmF := mem_openSupportIoo_iff.mp hjensen.1
  rw [expectedOrderStatProb_def, expectedOrderStatProb_def,
    ← Measure.cdf_quantile G hG hmF.1 hmF.2]
  exact monotone_cdf G hjensen.2

/-- **Proposition 1 (strict upper alternative bound, finite expectations)**: if
`altPlusHypothesis F G` holds for continuous probability laws `F` and `G` whose `j`-th order
statistics out of `m` have finite expectations, then strictly
`expectedOrderStatProb F j m < expectedOrderStatProb G j m`. -/
theorem expectedOrderStatProb_lt_of_altPlusHypothesis {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hGint : Integrable G.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFG : altPlusHypothesis F G) :
    expectedOrderStatProb F j m < expectedOrderStatProb G j m := by
  obtain ⟨hconv, hne⟩ := altPlusHypothesis_iff.mp hFG
  let _ := isProbabilityMeasure_map_quantile_beta F hj hjm
  obtain ⟨hφ_int, h_eq2⟩ := integrable_and_integral_quantile_comp_cdf_beta hF j m hGint
  have hmonoF : StrictMonoOn (cdf F) (openSupportIoo F) :=
    strictMonoOn_cdf_of_convexTransformLe hF hG hconv
  have hmonoG : StrictMonoOn (cdf G) (openSupportIoo G) :=
    strictMonoOn_cdf_right_of_convexTransformLe hF hG hconv
  have hnot_aff : ¬ ∃ s c : ℝ, ∀ x ∈ openSupportIoo F, G.quantile (cdf F x) = s * x + c :=
    fun haff ↦ hne (samePosAffineType_of_exists_affine_quantile_comp_cdf hF hG haff)
  have hjensen_lt := (convexTransformLe_iff.mp hconv).map_integral_lt_of_open
    (isOpen_openSupportIoo hF) (map_quantile_beta_ae_mem_openSupportIoo hF j m)
    (integrable_id_map_quantile_beta hFint) hφ_int
    (fun _ _ hab hsub ↦ map_quantile_beta_Ioo_pos hF hmonoF hj hjm hab hsub) hnot_aff
  rw [integral_id_map_quantile_beta F j m, h_eq2] at hjensen_lt
  have hmF : expectedOrderStat F j m ∈ openSupportIoo F :=
    expectedOrderStat_mem_openSupportIoo hF hj hjm hFint
  have hmF' := mem_openSupportIoo_iff.mp hmF
  have hmG : expectedOrderStat G j m ∈ openSupportIoo G :=
    expectedOrderStat_mem_openSupportIoo hG hj hjm hGint
  rw [expectedOrderStatProb_def, expectedOrderStatProb_def,
    ← Measure.cdf_quantile G hG hmF'.1 hmF'.2]
  exact hmonoG (quantile_mem_openSupportIoo hG hmF') hmG hjensen_lt

/-- **Proposition 1 (concave-family lower bound, finite expectations)**: if `F ∈ concaveFamily G`
for continuous probability laws `F` and `G` whose `j`-th order statistics out of `m` have finite
expectations, then `expectedOrderStatProb G j m ≤ expectedOrderStatProb F j m`. -/
theorem expectedOrderStatProb_le_of_concaveFamily {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hGint : Integrable G.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFG : F ∈ concaveFamily G) :
    expectedOrderStatProb G j m ≤ expectedOrderStatProb F j m :=
  expectedOrderStatProb_le_of_convexFamily hG hF hj hjm hGint hFint
    (mem_convexFamily_iff.mpr (mem_concaveFamily_iff.mp hFG))

/-- **Proposition 1 (strict lower alternative bound, finite expectations)**: if
`altMinusHypothesis F G` holds for continuous probability laws `F` and `G` whose `j`-th order
statistics out of `m` have finite expectations, then strictly
`expectedOrderStatProb G j m < expectedOrderStatProb F j m`. -/
theorem expectedOrderStatProb_lt_of_altMinusHypothesis {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hGint : Integrable G.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFG : altMinusHypothesis F G) :
    expectedOrderStatProb G j m < expectedOrderStatProb F j m := by
  obtain ⟨hconv, hne⟩ := altMinusHypothesis_iff.mp hFG
  exact expectedOrderStatProb_lt_of_altPlusHypothesis hG hF hj hjm hGint hFint
    (altPlusHypothesis_iff.mpr ⟨hconv, fun h ↦ hne h.symm⟩)

/-- Supporting-slope positive-part integrability transfer under `convexFamily`: if
`F ∈ convexFamily G` for continuous CDFs `F` and `G`, `1 ≤ j ≤ m`, and `(G_{j:m})_+` is
integrable, then `(F_{j:m})_+` is integrable. -/
theorem integrable_posPart_quantile_beta_of_convexFamily {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFG : F ∈ convexFamily G)
    (hGpos : Integrable (fun u : ℝ ↦ max (G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Integrable (fun u : ℝ ↦ max (F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) := by
  let _ := isProbabilityMeasureBeta (beta_left_pos hj) (beta_right_pos hjm)
  set β := betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)
  have hconv : ConvexOn ℝ (openSupportIoo F) (fun x ↦ G.quantile (cdf F x)) :=
    convexTransformLe_iff.mp (mem_convexFamily_iff.mp hFG)
  set x₀ : ℝ := F.quantile (1 / 3)
  set x₁ : ℝ := F.quantile (2 / 3)
  set s : ℝ := (G.quantile (cdf F x₁) - G.quantile (cdf F x₀)) / (x₁ - x₀)
  obtain ⟨hx₀, hx₁, hx₀₁, _, hs_pos⟩ := supporting_secant_thirds hF hG
  set C : ℝ := max x₁ 0 + s⁻¹ * |s * x₁ - G.quantile (cdf F x₁)|
  have hdom : Integrable (fun u : ℝ ↦ C + s⁻¹ * max (G.quantile u) 0) β :=
    (integrable_const C).add (hGpos.const_mul s⁻¹)
  refine hdom.mono' (F.measurable_quantile.max measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hxu : F.quantile u ∈ openSupportIoo F := quantile_mem_openSupportIoo hF hu
  have hφu : G.quantile (cdf F (F.quantile u)) = G.quantile u := by
    rw [Measure.cdf_quantile F hF hu.1 hu.2]
  rcases le_or_gt (F.quantile u) x₁ with hle | hgt
  · have hpos_bound : 0 ≤ s⁻¹ * |s * x₁ - G.quantile (cdf F x₁)| +
        s⁻¹ * max (G.quantile u) 0 := by positivity
    have h1 : max (F.quantile u) 0 ≤ max x₁ 0 := max_le_max hle le_rfl
    dsimp only [C]; linarith
  · have hslope : s ≤ (G.quantile (cdf F (F.quantile u)) - G.quantile (cdf F x₁)) /
        (F.quantile u - x₁) :=
      hconv.slope_mono_adjacent hx₀ hxu hx₀₁ hgt
    rw [hφu] at hslope
    have hmul : s * (F.quantile u - x₁) ≤ G.quantile u - G.quantile (cdf F x₁) :=
      (le_div_iff₀ (sub_pos.mpr hgt)).mp hslope
    have hle_x : F.quantile u ≤ s⁻¹ * (G.quantile u + (s * x₁ - G.quantile (cdf F x₁))) := by
      have hsx : s * F.quantile u ≤ G.quantile u + (s * x₁ - G.quantile (cdf F x₁)) := by
        linarith
      calc F.quantile u = s⁻¹ * (s * F.quantile u) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
        _ ≤ s⁻¹ * (G.quantile u + (s * x₁ - G.quantile (cdf F x₁))) :=
            mul_le_mul_of_nonneg_left hsx (inv_nonneg.mpr hs_pos.le)
    have hle_rhs : F.quantile u ≤
        s⁻¹ * |s * x₁ - G.quantile (cdf F x₁)| + s⁻¹ * max (G.quantile u) 0 := by
      have h1 : G.quantile u ≤ max (G.quantile u) 0 := le_max_left _ _
      have h2 : s * x₁ - G.quantile (cdf F x₁) ≤ |s * x₁ - G.quantile (cdf F x₁)| := le_abs_self _
      nlinarith [inv_nonneg.mpr hs_pos.le]
    have hle_max : max (F.quantile u) 0 ≤
        s⁻¹ * |s * x₁ - G.quantile (cdf F x₁)| + s⁻¹ * max (G.quantile u) 0 :=
      max_le hle_rhs (by positivity)
    dsimp only [C]; linarith [le_max_right x₁ 0]

/-- Supporting-slope negative-part integrability transfer under `convexFamily`: if
`F ∈ convexFamily G` for continuous CDFs `F` and `G`, `1 ≤ j ≤ m`, and `(F_{j:m})_-` is
integrable, then `(G_{j:m})_-` is integrable. -/
theorem integrable_negPart_quantile_beta_of_convexFamily {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFG : F ∈ convexFamily G)
    (hFneg : Integrable (fun u : ℝ ↦ max (-F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Integrable (fun u : ℝ ↦ max (-G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) := by
  let _ := isProbabilityMeasureBeta (beta_left_pos hj) (beta_right_pos hjm)
  set β := betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)
  have hconv : ConvexOn ℝ (openSupportIoo F) (fun x ↦ G.quantile (cdf F x)) :=
    convexTransformLe_iff.mp (mem_convexFamily_iff.mp hFG)
  set x₀ : ℝ := F.quantile (1 / 3)
  set x₁ : ℝ := F.quantile (2 / 3)
  set s : ℝ := (G.quantile (cdf F x₁) - G.quantile (cdf F x₀)) / (x₁ - x₀)
  obtain ⟨_, hx₁, hx₀₁, hq0, hs_pos⟩ := supporting_secant_thirds hF hG
  set C : ℝ := max (-G.quantile (1 / 3)) 0 + |s * x₀ - G.quantile (1 / 3)|
  have hdom : Integrable (fun u : ℝ ↦ C + s * max (-F.quantile u) 0) β :=
    (integrable_const C).add (hFneg.const_mul s)
  refine hdom.mono' (G.measurable_quantile.neg.max measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have hxu : F.quantile u ∈ openSupportIoo F := quantile_mem_openSupportIoo hF hu
  have hφu : G.quantile (cdf F (F.quantile u)) = G.quantile u := by
    rw [Measure.cdf_quantile F hF hu.1 hu.2]
  rcases le_or_gt x₀ (F.quantile u) with hge | hlt
  · have hG_le : G.quantile (1 / 3) ≤ G.quantile u := by
      have hu0 : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hle_u : (1 / 3 : ℝ) ≤ u := by
        by_contra hlt_u
        push Not at hlt_u
        exact (Measure.strictMonoOn_quantile F hF hu hu0 hlt_u).not_ge hge
      exact Measure.monotoneOn_quantile G hu0 hu hle_u
    have h1 : max (-G.quantile u) 0 ≤ max (-G.quantile (1 / 3)) 0 :=
      max_le_max (neg_le_neg hG_le) le_rfl
    have h2 : 0 ≤ |s * x₀ - G.quantile (1 / 3)| + s * max (-F.quantile u) 0 := by positivity
    dsimp only [C]; linarith
  · have hslope : (G.quantile (cdf F x₀) - G.quantile (cdf F (F.quantile u))) /
        (x₀ - F.quantile u) ≤ s :=
      hconv.slope_mono_adjacent hxu hx₁ hlt hx₀₁
    rw [hφu, hq0] at hslope
    have hmul : G.quantile (1 / 3) - G.quantile u ≤ s * (x₀ - F.quantile u) :=
      (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope
    have hle_neg : -G.quantile u ≤
        s * (-F.quantile u) + (s * x₀ - G.quantile (1 / 3)) := by linarith
    have hle_rhs : -G.quantile u ≤
        |s * x₀ - G.quantile (1 / 3)| + s * max (-F.quantile u) 0 := by
      have h1 : -F.quantile u ≤ max (-F.quantile u) 0 := le_max_left _ _
      have h2 : s * x₀ - G.quantile (1 / 3) ≤ |s * x₀ - G.quantile (1 / 3)| := le_abs_self _
      nlinarith [hs_pos.le]
    have hle_max : max (-G.quantile u) 0 ≤
        |s * x₀ - G.quantile (1 / 3)| + s * max (-F.quantile u) 0 :=
      max_le hle_rhs (by positivity)
    dsimp only [C]; linarith [le_max_right (-G.quantile (1 / 3)) 0]

/-- Positive-part integrability transfer under `concaveFamily`: if `F ∈ concaveFamily G` and
`(F_{j:m})_+` is integrable, then `(G_{j:m})_+` is integrable. -/
theorem integrable_posPart_quantile_beta_of_concaveFamily {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFG : F ∈ concaveFamily G)
    (hFpos : Integrable (fun u : ℝ ↦ max (F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Integrable (fun u : ℝ ↦ max (G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) :=
  integrable_posPart_quantile_beta_of_convexFamily hG hF hj hjm
    (mem_convexFamily_iff.mpr (mem_concaveFamily_iff.mp hFG)) hFpos

/-- Negative-part integrability transfer under `concaveFamily`: if `F ∈ concaveFamily G` and
`(G_{j:m})_-` is integrable, then `(F_{j:m})_-` is integrable. -/
theorem integrable_negPart_quantile_beta_of_concaveFamily {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFG : F ∈ concaveFamily G)
    (hGneg : Integrable (fun u : ℝ ↦ max (-G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Integrable (fun u : ℝ ↦ max (-F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) :=
  integrable_negPart_quantile_beta_of_convexFamily hG hF hj hjm
    (mem_convexFamily_iff.mpr (mem_concaveFamily_iff.mp hFG)) hGneg

private lemma integrable_of_posPart_and_negPart {β : Measure ℝ} {f : ℝ → ℝ}
    (hpos : Integrable (fun u ↦ max (f u) 0) β)
    (hneg : Integrable (fun u ↦ max (-f u) 0) β) :
    Integrable f β :=
  (hpos.sub hneg).congr (ae_of_all _ fun u ↦ max_zero_sub_max_neg_zero_eq_self (f u))

/-- **Proposition 1 (one-sided integrability for `convexFamily`)**: if `F ∈ convexFamily G`,
`(G_{j:m})_+` is integrable, and `(F_{j:m})_-` is integrable, then both full quantiles are
integrable and `expectedOrderStatProb F j m ≤ expectedOrderStatProb G j m`. -/
theorem expectedOrderStatProb_le_of_convexFamily_of_oneSided {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hGpos : Integrable (fun u : ℝ ↦ max (G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFneg : Integrable (fun u : ℝ ↦ max (-F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFG : F ∈ convexFamily G) :
    expectedOrderStatProb F j m ≤ expectedOrderStatProb G j m :=
  expectedOrderStatProb_le_of_convexFamily hF hG hj hjm
    (integrable_of_posPart_and_negPart
      (integrable_posPart_quantile_beta_of_convexFamily hF hG hj hjm hFG hGpos) hFneg)
    (integrable_of_posPart_and_negPart hGpos
      (integrable_negPart_quantile_beta_of_convexFamily hF hG hj hjm hFG hFneg))
    hFG

/-- **Proposition 1 (one-sided integrability for `concaveFamily`)**: if `F ∈ concaveFamily G`,
`(F_{j:m})_+` is integrable, and `(G_{j:m})_-` is integrable, then
`expectedOrderStatProb G j m ≤ expectedOrderStatProb F j m`. -/
theorem expectedOrderStatProb_le_of_concaveFamily_of_oneSided {F G : Measure ℝ}
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFpos : Integrable (fun u : ℝ ↦ max (F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hGneg : Integrable (fun u : ℝ ↦ max (-G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFG : F ∈ concaveFamily G) :
    expectedOrderStatProb G j m ≤ expectedOrderStatProb F j m :=
  expectedOrderStatProb_le_of_convexFamily_of_oneSided hG hF hj hjm hFpos hGneg
    (mem_convexFamily_iff.mpr (mem_concaveFamily_iff.mp hFG))

/-- Nonnegativity of `expectedOrderStatProb`: `0 ≤ expectedOrderStatProb G j m`. -/
theorem expectedOrderStatProb_nonneg (G : Measure ℝ) (j m : ℕ) :
    0 ≤ expectedOrderStatProb G j m := by
  rw [expectedOrderStatProb_def]
  exact cdf_nonneg G _

/-- Upper unit bound of `expectedOrderStatProb`: `expectedOrderStatProb F j m ≤ 1`. -/
theorem expectedOrderStatProb_le_one (F : Measure ℝ) (j m : ℕ) :
    expectedOrderStatProb F j m ≤ 1 := by
  rw [expectedOrderStatProb_def]
  exact cdf_le_one F _

private lemma tendsto_lintegral_min_of_not_integrable {β : Measure ℝ} [IsFiniteMeasure β]
    {g : ℝ → ℝ} (hg_nn : ∀ u, 0 ≤ g u) (hg_meas : Measurable g) (hnot : ¬ Integrable g β) :
    Tendsto (fun M : ℕ ↦ ∫ u, min (g u) (M : ℝ) ∂β) atTop atTop := by
  have hlint : ∫⁻ u, ENNReal.ofReal (g u) ∂β = ⊤ := by
    by_contra hlt
    refine hnot ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun u ↦ ‖g u‖ₑ) = fun u ↦ ENNReal.ofReal (g u) from
      funext fun u ↦ Real.eNorm_eq_ofReal (hg_nn u)]
    exact lt_top_iff_ne_top.mpr hlt
  have hmono : Monotone (fun M : ℕ ↦ fun u : ℝ ↦ ENNReal.ofReal (min (g u) (M : ℝ))) :=
    fun M N hMN u ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hMN))
  have hpt : ∀ u : ℝ, Tendsto (fun M : ℕ ↦ ENNReal.ofReal (min (g u) (M : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (g u))) := fun u ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (g u)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun M hMN ↦ ?_)
    dsimp only
    rw [min_eq_left (hN.le.trans (Nat.cast_le.mpr hMN))]
  have hsup : Tendsto (fun M : ℕ ↦ ∫⁻ u, ENNReal.ofReal (min (g u) (M : ℝ)) ∂β)
      atTop (𝓝 ⊤) := by
    rw [← hlint]
    exact lintegral_tendsto_of_tendsto_of_monotone
      (fun M ↦ (hg_meas.min measurable_const).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun u _ _ hMN ↦ hmono hMN u)
      (ae_of_all _ hpt)
  refine tendsto_atTop.mpr fun C ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsup.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := C))))
  refine eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩
  have hM := hN M hMN
  have hint_M : Integrable (fun u : ℝ ↦ min (g u) (M : ℝ)) β := by
    refine Integrable.of_bound (hg_meas.min measurable_const).aestronglyMeasurable (M : ℝ) ?_
    exact ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn u) (Nat.cast_nonneg M))]
      exact min_le_right _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_M
    (ae_of_all _ fun u ↦ le_min (hg_nn u) (Nat.cast_nonneg M))] at hM
  exact le_of_not_gt fun hlt ↦ hM.not_ge (ENNReal.ofReal_le_ofReal hlt.le)

/-- **Proposition 1 (extended `-∞` mean case)**: when `(F_{j:m})_+` is integrable but
`(F_{j:m})_-` fails integrability (`𝔼[F_{j:m}] = -∞`), the truncated order-statistic
probabilities converge to `0` and satisfy `0 ≤ expectedOrderStatProb G j m`. -/
theorem tendsto_cdf_integral_max_neg_atTop_zero_le_expectedOrderStatProb
    (F G : Measure ℝ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hFpos : Integrable (fun u : ℝ ↦ max (F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hFneg : ¬ Integrable (fun u : ℝ ↦ max (-F.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    Tendsto (fun M : ℕ ↦ cdf F (∫ u, max (F.quantile u) (-(M : ℝ))
        ∂betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) atTop (𝓝 0) ∧
      0 ≤ expectedOrderStatProb G j m := by
  let _ := isProbabilityMeasureBeta (beta_left_pos hj) (beta_right_pos hjm)
  set β := betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)
  have hmin_atTop : Tendsto (fun M : ℕ ↦ ∫ u, min (max (-F.quantile u) 0) (M : ℝ) ∂β)
      atTop atTop :=
    tendsto_lintegral_min_of_not_integrable (fun _ ↦ le_max_right _ _)
      (F.measurable_quantile.neg.max measurable_const) hFneg
  have hid (M : ℕ) : (fun u : ℝ ↦ max (F.quantile u) (-(M : ℝ))) =
      fun u ↦ max (F.quantile u) 0 - min (max (-F.quantile u) 0) (M : ℝ) := funext fun u ↦ by
    rcases le_or_gt 0 (F.quantile u) with hu0 | hu0
    · rw [max_eq_left (le_trans (neg_nonpos.mpr (Nat.cast_nonneg M)) hu0), max_eq_left hu0,
        max_eq_right (neg_nonpos.mpr hu0), min_eq_left (Nat.cast_nonneg M), sub_zero]
    · rw [max_eq_right hu0.le, zero_sub, max_eq_left (neg_pos.mpr hu0).le]
      rcases le_or_gt (F.quantile u) (-(M : ℝ)) with hM | hM
      · rw [max_eq_right hM, min_eq_right (by linarith)]
      · rw [max_eq_left hM.le, min_eq_left (by linarith), neg_neg]
  have hint_M (M : ℕ) : Integrable (fun u : ℝ ↦ min (max (-F.quantile u) 0) (M : ℝ)) β :=
    Integrable.of_bound
      ((F.measurable_quantile.neg.max measurable_const).min measurable_const).aestronglyMeasurable
      (M : ℝ) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M))]
        exact min_le_right _ _)
  have hmean_atBot : Tendsto (fun M : ℕ ↦ ∫ u, max (F.quantile u) (-(M : ℝ)) ∂β) atTop atBot := by
    refine tendsto_atBot.mpr fun C ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_atTop.mp hmin_atTop ((∫ u, max (F.quantile u) 0 ∂β) - C))
    refine eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩
    rw [hid M, integral_sub hFpos (hint_M M)]
    linarith [hN M hMN]
  exact ⟨(tendsto_cdf_atBot F).comp hmean_atBot, expectedOrderStatProb_nonneg G j m⟩

/-- **Proposition 1 (extended `+∞` mean case)**: when `(G_{j:m})_-` is integrable but
`(G_{j:m})_+` fails integrability (`𝔼[G_{j:m}] = +∞`), the truncated order-statistic
probabilities of `G` converge to `1` and satisfy `expectedOrderStatProb F j m ≤ 1`. -/
theorem expectedOrderStatProb_le_tendsto_cdf_integral_min_pos_atTop_one
    (F G : Measure ℝ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hGneg : Integrable (fun u : ℝ ↦ max (-G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)))
    (hGpos : ¬ Integrable (fun u : ℝ ↦ max (G.quantile u) 0)
      (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) :
    expectedOrderStatProb F j m ≤ 1 ∧
      Tendsto (fun M : ℕ ↦ cdf G (∫ u, min (G.quantile u) (M : ℝ)
        ∂betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1))) atTop (𝓝 1) := by
  let _ := isProbabilityMeasureBeta (beta_left_pos hj) (beta_right_pos hjm)
  set β := betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)
  have hmin_atTop : Tendsto (fun M : ℕ ↦ ∫ u, min (max (G.quantile u) 0) (M : ℝ) ∂β)
      atTop atTop :=
    tendsto_lintegral_min_of_not_integrable (fun _ ↦ le_max_right _ _)
      (G.measurable_quantile.max measurable_const) hGpos
  have hid (M : ℕ) : (fun u : ℝ ↦ min (G.quantile u) (M : ℝ)) =
      fun u ↦ min (max (G.quantile u) 0) (M : ℝ) - max (-G.quantile u) 0 := funext fun u ↦ by
    rcases le_or_gt 0 (G.quantile u) with hu0 | hu0
    · rw [max_eq_left hu0, max_eq_right (neg_nonpos.mpr hu0), sub_zero]
    · rw [min_eq_left (hu0.le.trans (Nat.cast_nonneg M)), max_eq_right hu0.le,
        min_eq_left (Nat.cast_nonneg M), zero_sub, max_eq_left (neg_pos.mpr hu0).le, neg_neg]
  have hint_M (M : ℕ) : Integrable (fun u : ℝ ↦ min (max (G.quantile u) 0) (M : ℝ)) β :=
    Integrable.of_bound
      ((G.measurable_quantile.max measurable_const).min measurable_const).aestronglyMeasurable
      (M : ℝ) (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg M))]
        exact min_le_right _ _)
  have hmean_atTop : Tendsto (fun M : ℕ ↦ ∫ u, min (G.quantile u) (M : ℝ) ∂β) atTop atTop := by
    refine tendsto_atTop.mpr fun C ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_atTop.mp hmin_atTop (C + ∫ u, max (-G.quantile u) 0 ∂β))
    refine eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩
    rw [hid M, integral_sub (hint_M M) hGneg]
    linarith [hN M hMN]
  exact ⟨expectedOrderStatProb_le_one F j m, (tendsto_cdf_atTop G).comp hmean_atTop⟩

end Proposition1

/-! ### 3. Corollary 1: Mean-Level CDF Bounds and Concrete Examples -/

section Corollary1

/-- **Corollary 1 (convex family)**: for integrable continuous probability laws `F` and `G` with
`F ∈ convexFamily G`, `cdf F (∫ x, x ∂F) ≤ cdf G (∫ x, x ∂G)`. -/
theorem cdf_integral_le_of_convexFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hFint : Integrable id F) (hGint : Integrable id G) (hFG : F ∈ convexFamily G) :
    cdf F (∫ x, x ∂F) ≤ cdf G (∫ x, x ∂G) :=
  cdf_integral_le_cdf_integral_of_convexTransformLe hF hG
    (mem_convexFamily_iff.mp hFG) hFint hGint

/-- **Corollary 1 (strict upper alternative)**: for integrable continuous probability laws `F` and
`G` with `altPlusHypothesis F G`, strictly `cdf F (∫ x, x ∂F) < cdf G (∫ x, x ∂G)`. -/
theorem cdf_integral_lt_of_altPlusHypothesis {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hFint : Integrable id F) (hGint : Integrable id G) (hFG : altPlusHypothesis F G) :
    cdf F (∫ x, x ∂F) < cdf G (∫ x, x ∂G) := by
  obtain ⟨hconv, hne⟩ := altPlusHypothesis_iff.mp hFG
  exact cdf_integral_lt_cdf_integral_of_convexTransformLe hF hG hconv hFint hGint hne

/-- **Corollary 1 (concave family)**: for integrable continuous probability laws `F` and `G` with
`F ∈ concaveFamily G`, `cdf G (∫ x, x ∂G) ≤ cdf F (∫ x, x ∂F)`. -/
theorem cdf_integral_le_of_concaveFamily {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hFint : Integrable id F) (hGint : Integrable id G) (hFG : F ∈ concaveFamily G) :
    cdf G (∫ x, x ∂G) ≤ cdf F (∫ x, x ∂F) :=
  cdf_integral_le_of_convexFamily hG hF hGint hFint
    (mem_convexFamily_iff.mpr (mem_concaveFamily_iff.mp hFG))

/-- **Corollary 1 (strict lower alternative)**: for integrable continuous probability laws `F` and
`G` with `altMinusHypothesis F G`, strictly `cdf G (∫ x, x ∂G) < cdf F (∫ x, x ∂F)`. -/
theorem cdf_integral_lt_of_altMinusHypothesis {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G))
    (hFint : Integrable id F) (hGint : Integrable id G) (hFG : altMinusHypothesis F G) :
    cdf G (∫ x, x ∂G) < cdf F (∫ x, x ∂F) := by
  obtain ⟨hconv, hne⟩ := altMinusHypothesis_iff.mp hFG
  exact cdf_integral_lt_cdf_integral_of_convexTransformLe hG hF hconv hGint hFint
    fun h ↦ hne h.symm

/-- Concrete Corollary 1 for `uniformMeasure 0 1`: if `F` is integrable with continuous CDF and
`F ∈ convexFamily (uniformMeasure 0 1)`, then `cdf F (∫ x, x ∂F) ≤ 1 / 2`. -/
theorem cdf_integral_le_half_of_convexFamily_uniform {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) (hFint : Integrable id F)
    (hFG : F ∈ convexFamily (uniformMeasure 0 1)) :
    cdf F (∫ x, x ∂F) ≤ 1 / 2 := by
  let _ : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  have hU_int : Integrable id (uniformMeasure 0 1) :=
    integrable_uniformMeasure continuous_id.integrableOn_Ioc
  have hle := cdf_integral_le_of_convexFamily hF continuous_cdf_uniformMeasure_zero_one
    hFint hU_int hFG
  rwa [← expectedOrderStat_one_one (uniformMeasure 0 1), ← expectedOrderStatProb_def,
    expectedOrderStatProb_uniformMeasure le_rfl le_rfl, Nat.cast_one,
    show (1 : ℝ) + 1 = 2 by norm_num] at hle

/-- Concrete Corollary 1 for `expMeasure 1`: if `F` is integrable with continuous CDF and
`F ∈ convexFamily (expMeasure 1)`, then `cdf F (∫ x, x ∂F) ≤ 1 - Real.exp (-1)`. -/
theorem cdf_integral_le_one_sub_exp_neg_one_of_convexFamily_exp {F : Measure ℝ}
    [IsProbabilityMeasure F] (hF : Continuous (cdf F)) (hFint : Integrable id F)
    (hFG : F ∈ convexFamily (expMeasure 1)) :
    cdf F (∫ x, x ∂F) ≤ 1 - Real.exp (-1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hE_int : Integrable id (expMeasure 1) :=
    (integrable_pow_expMeasure one_pos 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hle := cdf_integral_le_of_convexFamily hF continuous_cdf_expMeasure_one
    hFint hE_int hFG
  rw [integral_id_expMeasure one_pos, inv_one, cdf_expMeasure_eq one_pos] at hle
  split_ifs at hle with hle0
  · rwa [one_mul] at hle
  · exact absurd zero_le_one hle0

/-- The unit log-logistic distribution `logLogisticMeasure 1 1` does not have a finite mean. -/
theorem not_integrable_id_logLogisticMeasure_one_one :
    ¬ Integrable (id : ℝ → ℝ) (logLogisticMeasure 1 1) := by
  let _ : IsProbabilityMeasure (logLogisticMeasure 1 1) :=
    isProbabilityMeasure_logLogisticMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (betaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasureBeta one_pos one_pos
  intro h
  have hIoo : IntegrableOn (logLogisticMeasure 1 1).quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff _).mpr h
  have hβ : Integrable (logLogisticMeasure 1 1).quantile (betaMeasure (1 : ℝ) 1) := by
    rw [betaMeasure_one_one, uniformMeasure_eq_smul]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIoo
  have hrpow : Integrable (fun u : ℝ ↦ u ^ (1 : ℝ) * (1 - u) ^ (-1 : ℝ))
      (betaMeasure (1 : ℝ) 1) := by
    refine hβ.congr ?_
    filter_upwards [ae_mem_Ioo_betaMeasure (1 : ℝ) 1] with u hu
    rw [quantile_logLogisticMeasure_one_one hu, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  have hiff := (integrable_rpow_mul_one_sub_rpow_betaMeasure_iff one_pos one_pos).mp hrpow
  linarith [hiff.2]

end Corollary1

/-! ### 4. Proposition 2: Finite-Sample and Stochastic Properties of `expectedOrderStatEst` -/

section Proposition2

/-- **Proposition 2 (deterministic averaging)**: for `[NeZero n]` and `1 ≤ m`, averaging
`expectedOrderStatEst j m x` over `j ∈ {1, …, m}` recovers the sample mean
`(n : ℝ)⁻¹ * ∑ i : Fin n, x i` (`= expectedOrderStatEst 1 1 x`). -/
theorem avg_expectedOrderStatEst_eq_sampleMean {m n : ℕ} [NeZero n] (hm : 1 ≤ m)
    (x : Fin n → ℝ) :
    (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, expectedOrderStatEst j m x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, x i :=
  avg_expectedOrderStatEst_eq_mean hm x

/-- **Proposition 2 (deterministic order-index monotonicity)**: for `[NeZero n]` and `1 ≤ j < m`,
`expectedOrderStatEst j m x ≤ expectedOrderStatEst (j + 1) m x`. -/
theorem expectedOrderStatEst_succ_left {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j < m)
    (x : Fin n → ℝ) :
    expectedOrderStatEst j m x ≤ expectedOrderStatEst (j + 1) m x :=
  expectedOrderStatEst_le_succ_left hj hjm x

/-- **Proposition 2 (deterministic sample-size monotonicity)**: for `[NeZero n]` and `1 ≤ j ≤ m`,
`expectedOrderStatEst j (m + 1) x ≤ expectedOrderStatEst j m x`. -/
theorem expectedOrderStatEst_succ_right {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m)
    (x : Fin n → ℝ) :
    expectedOrderStatEst j (m + 1) x ≤ expectedOrderStatEst j m x :=
  expectedOrderStatEst_succ_right_le hj hjm x

private lemma stochOrderLe_map_of_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hle : ∀ x, f x ≤ g x) :
    StochOrderLe (ν.map f) (ν.map g) := by
  rw [stochOrderLe_iff_cdf_le]
  intro t
  rw [Measure.cdf_map ν g hg.aemeasurable t, Measure.cdf_map ν f hf.aemeasurable t]
  exact measureReal_mono fun x hx ↦ (hle x).trans hx

/-- **Proposition 2 (stochastic averaging on product law)**: the average of
`expectedOrderStatEst j m` over `j ∈ {1, …, m}` has the same law as the sample mean under the
i.i.d. product law `Measure.pi fun _ : Fin n ↦ F`. -/
theorem map_avg_expectedOrderStatEst_eq_map_sampleMean_pi (F : Measure ℝ) {m n : ℕ} [NeZero n]
    (hm : 1 ≤ m) :
    (Measure.pi fun _ : Fin n ↦ F).map
        (fun x : Fin n → ℝ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, expectedOrderStatEst j m x) =
      (Measure.pi fun _ : Fin n ↦ F).map (fun x : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x i) := by
  congr 1; funext x; exact avg_expectedOrderStatEst_eq_sampleMean hm x

/-- **Proposition 2 (stochastic order-index monotonicity on product law)**: under `Measure.pi`,
`expectedOrderStatEst j m` is dominated in `StochOrderLe` by `expectedOrderStatEst (j + 1) m`. -/
theorem stochOrderLe_expectedOrderStatEst_succ_left_pi (F : Measure ℝ) [IsProbabilityMeasure F]
    {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j < m) :
    StochOrderLe ((Measure.pi fun _ : Fin n ↦ F).map (expectedOrderStatEst j m))
      ((Measure.pi fun _ : Fin n ↦ F).map (expectedOrderStatEst (j + 1) m)) :=
  stochOrderLe_map_of_le _ (measurable_expectedOrderStatEst j m n)
    (measurable_expectedOrderStatEst (j + 1) m n) (expectedOrderStatEst_succ_left hj hjm)

/-- **Proposition 2 (stochastic sample-size monotonicity on product law)**: under `Measure.pi`,
`expectedOrderStatEst j (m + 1)` is dominated in `StochOrderLe` by `expectedOrderStatEst j m`. -/
theorem stochOrderLe_expectedOrderStatEst_succ_right_pi (F : Measure ℝ) [IsProbabilityMeasure F]
    {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m) :
    StochOrderLe ((Measure.pi fun _ : Fin n ↦ F).map (expectedOrderStatEst j (m + 1)))
      ((Measure.pi fun _ : Fin n ↦ F).map (expectedOrderStatEst j m)) :=
  stochOrderLe_map_of_le _ (measurable_expectedOrderStatEst j (m + 1) n)
    (measurable_expectedOrderStatEst j m n) (expectedOrderStatEst_succ_right hj hjm)

private lemma map_eval_comp_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) :
    P.map (fun ω ↦ f (fun i ↦ X i ω)) = (Measure.pi fun _ : Fin n ↦ F).map f := by
  have hpi := hind.hasLaw_pi hlaw
  rw [← hpi.map_eq, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hpi.aemeasurable]
  rfl

/-- **Proposition 2 (stochastic averaging for possibly distinct i.i.d. samples)**: for two i.i.d.
samples `X` and `Y` of size `n` from `F`, the averaged order-statistic estimator on `X` equals in
distribution the sample mean on `Y`. -/
theorem map_avg_expectedOrderStatEst_eq_map_sampleMean {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {F : Measure ℝ} {m n : ℕ} [NeZero n] (hm : 1 ≤ m)
    {X : Fin n → Ω → ℝ} (hX_ind : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) F P)
    {Y : Fin n → Ω' → ℝ} (hY_ind : iIndepFun Y P') (hY_law : ∀ i, HasLaw (Y i) F P') :
    P.map (fun ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
        expectedOrderStatEst j m (fun i ↦ X i ω)) =
      P'.map (fun ω' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω') := by
  have hmeas_avg : Measurable (fun x : Fin n → ℝ ↦
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, expectedOrderStatEst j m x) :=
    (Finset.measurable_sum _ fun j _ ↦ measurable_expectedOrderStatEst j m n).const_mul _
  have hmeas_mean : Measurable (fun x : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x i) :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul _
  rw [map_eval_comp_pi hX_ind hX_law hmeas_avg, map_eval_comp_pi hY_ind hY_law hmeas_mean,
    map_avg_expectedOrderStatEst_eq_map_sampleMean_pi F hm]

/-- **Proposition 2 (stochastic order-index monotonicity for possibly distinct i.i.d. samples)**:
`expectedOrderStatEst j m` on sample `X` is stochastically dominated by
`expectedOrderStatEst (j + 1) m` on sample `Y`. -/
theorem stochOrderLe_expectedOrderStatEst_succ_left {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {F : Measure ℝ} [IsProbabilityMeasure F] {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j < m)
    {X : Fin n → Ω → ℝ} (hX_ind : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) F P)
    {Y : Fin n → Ω' → ℝ} (hY_ind : iIndepFun Y P') (hY_law : ∀ i, HasLaw (Y i) F P') :
    StochOrderLe (P.map (fun ω ↦ expectedOrderStatEst j m (fun i ↦ X i ω)))
      (P'.map (fun ω' ↦ expectedOrderStatEst (j + 1) m (fun i ↦ Y i ω'))) := by
  rw [map_eval_comp_pi hX_ind hX_law (measurable_expectedOrderStatEst j m n),
    map_eval_comp_pi hY_ind hY_law (measurable_expectedOrderStatEst (j + 1) m n)]
  exact stochOrderLe_expectedOrderStatEst_succ_left_pi F hj hjm

/-- **Proposition 2 (stochastic sample-size monotonicity for possibly distinct i.i.d. samples)**:
`expectedOrderStatEst j (m + 1)` on sample `X` is stochastically dominated by
`expectedOrderStatEst j m` on sample `Y`. -/
theorem stochOrderLe_expectedOrderStatEst_succ_right {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {F : Measure ℝ} [IsProbabilityMeasure F] {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m)
    {X : Fin n → Ω → ℝ} (hX_ind : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) F P)
    {Y : Fin n → Ω' → ℝ} (hY_ind : iIndepFun Y P') (hY_law : ∀ i, HasLaw (Y i) F P') :
    StochOrderLe (P.map (fun ω ↦ expectedOrderStatEst j (m + 1) (fun i ↦ X i ω)))
      (P'.map (fun ω' ↦ expectedOrderStatEst j m (fun i ↦ Y i ω'))) := by
  rw [map_eval_comp_pi hX_ind hX_law (measurable_expectedOrderStatEst j (m + 1) n),
    map_eval_comp_pi hY_ind hY_law (measurable_expectedOrderStatEst j m n)]
  exact stochOrderLe_expectedOrderStatEst_succ_right_pi F hj hjm

end Proposition2

/-! ### 5. Proposition 3 & Theorem 1: Strong Laws for `expectedOrderStatEst` -/

section SLLN

/-- **Proposition 3 (finite-mean strong law)**: if `Integrable id μ`, then for every `1 ≤ j ≤ m`,
`expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω) → expectedOrderStat μ j m` almost surely.
-/
theorem proposition3_slln_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    (hint : Integrable id μ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) :=
  tendsto_expectedOrderStatEst_ae_of_integrable hindep hlaw hint hj hjm

private lemma nat_le_of_lt_add_one_sub_inv {j m : ℕ} {α : ℝ} (hα : 0 < α)
    (hjm_α : (j : ℝ) < (m : ℝ) + 1 - 1 / α) : j ≤ m := by
  have hinv : 0 < 1 / α := one_div_pos.mpr hα
  have hlt : (j : ℝ) < (m : ℝ) + 1 := by linarith
  have hnat : j < m + 1 := by exact_mod_cast hlt
  omega

private lemma right_tail_fractional_of_max_mda {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j m : ℕ} {α : ℝ} (hα : 0 < α) (hdoa : InMaxDomainOfAttraction μ (frechetMeasure α))
    (hjm : j ≤ m) (hjm_α : (j : ℝ) < (m : ℝ) + 1 - 1 / α) :
    ∃ γ > 0, (1 : ℝ) < ((m - j + 1 : ℕ) : ℝ) * γ ∧
      Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ := by
  have hcast : ((m - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hjm, Nat.cast_one]
  have hb_pos : 0 < (m : ℝ) - (j : ℝ) + 1 := beta_right_pos hjm
  have hinv_lt : 1 / ((m : ℝ) - (j : ℝ) + 1) < α := by
    rw [div_lt_iff₀ hb_pos]
    have h1 : 1 / α < (m : ℝ) - (j : ℝ) + 1 := by linarith
    calc (1 : ℝ) = α * (1 / α) := by field_simp [hα.ne']
      _ < α * ((m : ℝ) - (j : ℝ) + 1) := mul_lt_mul_of_pos_left h1 hα
  refine ⟨(1 / ((m : ℝ) - (j : ℝ) + 1) + α) / 2, by positivity, ?_, ?_⟩
  · rw [hcast]
    have hlo : 1 / ((m : ℝ) - (j : ℝ) + 1) < (1 / ((m : ℝ) - (j : ℝ) + 1) + α) / 2 := by
      linarith
    calc (1 : ℝ) = ((m : ℝ) - (j : ℝ) + 1) * (1 / ((m : ℝ) - (j : ℝ) + 1)) := by
          field_simp [hb_pos.ne']
      _ < ((m : ℝ) - (j : ℝ) + 1) * ((1 / ((m : ℝ) - (j : ℝ) + 1) + α) / 2) :=
          mul_lt_mul_of_pos_left hlo hb_pos
  · exact integrable_posPart_rpow_of_inMaxDomainOfAttraction_frechetMeasure hα hdoa
      (by positivity) (by linarith)

private lemma left_tail_fractional_of_min_mda {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j : ℕ} {β : ℝ} (hβ : 0 < β) (hdoa : InMinDomainOfAttraction μ (frechetMeasure β))
    (hj : 1 ≤ j) (hj_β : 1 / β < (j : ℝ)) :
    ∃ δ > 0, (1 : ℝ) < (j : ℝ) * δ ∧ Integrable (fun x : ℝ ↦ (max (-x) 0) ^ δ) μ := by
  have hj_pos : 0 < (j : ℝ) := beta_left_pos hj
  have hinv_lt : 1 / (j : ℝ) < β := by
    rw [div_lt_iff₀ hj_pos]
    calc (1 : ℝ) = β * (1 / β) := by field_simp [hβ.ne']
      _ < β * (j : ℝ) := mul_lt_mul_of_pos_left hj_β hβ
  refine ⟨(1 / (j : ℝ) + β) / 2, by positivity, ?_, ?_⟩
  · have hlo : 1 / (j : ℝ) < (1 / (j : ℝ) + β) / 2 := by linarith
    calc (1 : ℝ) = (j : ℝ) * (1 / (j : ℝ)) := by field_simp [hj_pos.ne']
      _ < (j : ℝ) * ((1 / (j : ℝ) + β) / 2) := mul_lt_mul_of_pos_left hlo hj_pos
  · exact integrable_negPart_rpow_of_inMinDomainOfAttraction_frechetMeasure hβ hdoa
      (by positivity) (by linarith)

/-- **Theorem 1 (Case 1, right Fréchet MDA + finite negative-part mean)**:
if `μ` lies in `InMaxDomainOfAttraction μ (frechetMeasure α)` (`0 < α`),
`Integrable (fun x ↦ max (-x) 0) μ`, `1 ≤ j`, and `(j : ℝ) < (m : ℝ) + 1 - 1 / α`, then
`expectedOrderStatEst j m` converges a.s. to `expectedOrderStat μ j m`. -/
theorem theorem1_heavyTail_slln_case1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {α : ℝ} (hα : 0 < α) (hdoa : InMaxDomainOfAttraction μ (frechetMeasure α))
    (hleft : Integrable (fun x : ℝ ↦ max (-x) 0) μ)
    {j m : ℕ} (hj : 1 ≤ j) (hjm_α : (j : ℝ) < (m : ℝ) + 1 - 1 / α) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) := by
  have hjm : j ≤ m := nat_le_of_lt_add_one_sub_inv hα hjm_α
  exact tendsto_expectedOrderStatEst_ae_of_fractional_moments hindep hlaw hj hjm
    (Or.inr (right_tail_fractional_of_max_mda hα hdoa hjm hjm_α)) (Or.inl hleft)

/-- **Theorem 1 (Case 2, left Fréchet MDA + finite positive-part mean)**:
if `μ` lies in `InMinDomainOfAttraction μ (frechetMeasure β)` (`0 < β`),
`Integrable (fun x ↦ max x 0) μ`, `1 ≤ j ≤ m`, and `1 / β < (j : ℝ)`, then
`expectedOrderStatEst j m` converges a.s. to `expectedOrderStat μ j m`. -/
theorem theorem1_heavyTail_slln_case2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {β : ℝ} (hβ : 0 < β) (hdoa : InMinDomainOfAttraction μ (frechetMeasure β))
    (hright : Integrable (fun x : ℝ ↦ max x 0) μ)
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hj_β : 1 / β < (j : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) :=
  tendsto_expectedOrderStatEst_ae_of_fractional_moments hindep hlaw hj hjm
    (Or.inl hright) (Or.inr (left_tail_fractional_of_min_mda hβ hdoa hj hj_β))

/-- **Theorem 1 (Case 3, two-sided Fréchet MDA)**:
if `μ` lies in both `InMaxDomainOfAttraction μ (frechetMeasure α)` (`0 < α`) and
`InMinDomainOfAttraction μ (frechetMeasure β)` (`0 < β`), `1 ≤ j`, and
`1 / β < (j : ℝ) < (m : ℝ) + 1 - 1 / α`, then `expectedOrderStatEst j m` converges a.s. to
`expectedOrderStat μ j m`. -/
theorem theorem1_heavyTail_slln_case3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hdoaMax : InMaxDomainOfAttraction μ (frechetMeasure α))
    (hdoaMin : InMinDomainOfAttraction μ (frechetMeasure β))
    {j m : ℕ} (hj : 1 ≤ j) (hj_β : 1 / β < (j : ℝ)) (hjm_α : (j : ℝ) < (m : ℝ) + 1 - 1 / α) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) := by
  have hjm : j ≤ m := nat_le_of_lt_add_one_sub_inv hα hjm_α
  exact tendsto_expectedOrderStatEst_ae_of_fractional_moments hindep hlaw hj hjm
    (Or.inr (right_tail_fractional_of_max_mda hα hdoaMax hjm hjm_α))
    (Or.inr (left_tail_fractional_of_min_mda hβ hdoaMin hj hj_β))

/-- **Theorem 1 (unified heavy-tail SLLN)**: combining Cases 1, 2, and 3 for heavy-tailed
distributions in Fréchet domains of attraction. -/
theorem theorem1_heavyTail_slln {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {j m : ℕ} (hj : 1 ≤ j)
    (hcase :
      (∃ α > 0, InMaxDomainOfAttraction μ (frechetMeasure α) ∧
        Integrable (fun x : ℝ ↦ max (-x) 0) μ ∧ (j : ℝ) < (m : ℝ) + 1 - 1 / α) ∨
      (∃ β > 0, InMinDomainOfAttraction μ (frechetMeasure β) ∧
        Integrable (fun x : ℝ ↦ max x 0) μ ∧ j ≤ m ∧ 1 / β < (j : ℝ)) ∨
      (∃ α > 0, ∃ β > 0, InMaxDomainOfAttraction μ (frechetMeasure α) ∧
        InMinDomainOfAttraction μ (frechetMeasure β) ∧
        1 / β < (j : ℝ) ∧ (j : ℝ) < (m : ℝ) + 1 - 1 / α)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) := by
  rcases hcase with ⟨α, hα, hdoa, hleft, hjm_α⟩ | ⟨β, hβ, hdoa, hright, hjm, hj_β⟩ |
      ⟨α, hα, β, hβ, hdoaMax, hdoaMin, hj_β, hjm_α⟩
  · exact theorem1_heavyTail_slln_case1 hindep hlaw hα hdoa hleft hj hjm_α
  · exact theorem1_heavyTail_slln_case2 hindep hlaw hβ hdoa hright hj hjm hj_β
  · exact theorem1_heavyTail_slln_case3 hindep hlaw hα hβ hdoaMax hdoaMin hj hj_β hjm_α

/-- Instantiation of Theorem 1 (Case 1) for `logLogisticMeasure s 1` (`0 < s`): for every
`1 ≤ j < m`, `expectedOrderStatEst j m` converges a.s. to `expectedOrderStat`. -/
theorem tendsto_expectedOrderStatEst_ae_logLogisticMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℝ} (hs : 0 < s)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (logLogisticMeasure s 1) P)
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat (logLogisticMeasure s 1) j m)) := by
  let _ : IsProbabilityMeasure (logLogisticMeasure s 1) :=
    isProbabilityMeasure_logLogisticMeasure hs one_pos
  have hdoa : InMaxDomainOfAttraction (logLogisticMeasure s 1) (frechetMeasure 1) :=
    inMaxDomainOfAttraction_logLogisticMeasure_frechetMeasure hs one_pos
  have hleft : Integrable (fun x : ℝ ↦ max (-x) 0) (logLogisticMeasure s 1) := by
    refine (integrable_zero ℝ ℝ (logLogisticMeasure s 1)).congr ?_
    filter_upwards [ae_mem_Ioi_logLogisticMeasure s 1] with x hx
    exact (max_eq_right (neg_nonpos.mpr (le_of_lt hx))).symm
  have hjm_1 : (j : ℝ) < (m : ℝ) + 1 - 1 / (1 : ℝ) := by
    have : (j : ℝ) < (m : ℝ) := by exact_mod_cast hjm
    linarith
  exact theorem1_heavyTail_slln_case1 hindep hlaw one_pos hdoa hleft hj hjm_1

/-- Instantiation of Theorem 1 (Case 3) for `cauchyMeasure m₀ γ` (`0 < γ`): for every `1 < j`
and `j < m`, `expectedOrderStatEst j m` converges a.s. to `expectedOrderStat`. -/
theorem tendsto_expectedOrderStatEst_ae_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (cauchyMeasure m₀ γ) P)
    {j m : ℕ} (hj : 1 < j) (hjm : j < m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat (cauchyMeasure m₀ γ) j m)) := by
  have hj1 : 1 ≤ j := Nat.le_of_lt hj
  have hj_1 : 1 / (1 : ℝ) < (j : ℝ) := by
    have : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    linarith
  have hjm_1 : (j : ℝ) < (m : ℝ) + 1 - 1 / (1 : ℝ) := by
    have : (j : ℝ) < (m : ℝ) := by exact_mod_cast hjm
    linarith
  exact theorem1_heavyTail_slln_case3 hindep hlaw one_pos one_pos
    (inMaxDomainOfAttraction_cauchyMeasure_frechetMeasure m₀ hγ)
    (inMinDomainOfAttraction_cauchyMeasure_frechetMeasure m₀ hγ)
    hj1 hj_1 hjm_1

/-- Cauchy median-of-3 example from Section 3 (`j = 2, m = 3`):
`expectedOrderStatEst 2 3` converges a.s. to `expectedOrderStat (cauchyMeasure m₀ γ) 2 3`. -/
theorem tendsto_expectedOrderStatEst_ae_cauchyMeasure_two_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (cauchyMeasure m₀ γ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst 2 3 (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat (cauchyMeasure m₀ γ) 2 3)) :=
  tendsto_expectedOrderStatEst_ae_cauchyMeasure m₀ hγ hindep hlaw (by omega) (by omega)

end SLLN

end Papers.arxiv_2501_14075
