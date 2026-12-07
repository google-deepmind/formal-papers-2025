module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.GeneralInference
public import Papers.arxiv_2501_17722.SrsComputations

import PaperLib.Statistics.TimeSeries.SMixingTightness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.StrongLaw

/-!
# Simple Random Sample Tightness, Consistency, and Sen Order-Statistic Integrability

Consistency in probability and finite-sample order-statistic integrability for simple random
sampling (independent and identically distributed observations): distribution-free $\sqrt{n}$
Kolmogorov–Smirnov tightness, Glivenko–Cantelli uniform convergence in probability, sample mean and
layer-integral consistency, binomial order-statistic tail bounds, and Sen power-law integrability
of empirical quantiles.

## Main declarations

* `Papers.«arxiv-2501.17722».isTight_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_genInvCdf_srsEmpiricalCdf`: $\sqrt{n}$-tightness,
  Glivenko–Cantelli convergence in probability, and quantile consistency for `srsEmpiricalCdf`.
* `Papers.«arxiv-2501.17722».tendstoInMeasure_cdfMean_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_upperLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_lowerLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_middleLayerInt_srsEmpiricalCdf`: consistency in
  probability of the empirical mean and upper-, lower-, and middle-layer quantile integrals.
* `Papers.«arxiv-2501.17722».measureReal_sampleOrderStat_le_neg`,
  `Papers.«arxiv-2501.17722».measureReal_lt_sampleOrderStat_le`,
  `Papers.«arxiv-2501.17722».integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail`,
  `Papers.«arxiv-2501.17722».integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail`,
  `Papers.«arxiv-2501.17722».integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf`: binomial
  order-statistic tail bounds and Sen power-law integrability of empirical quantiles.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{example-upper1}`, `\eqref{consistency-upper}`:
  `isTight_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf`,
  `tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf`,
  `tendstoInMeasure_upperLayerInt_srsEmpiricalCdf`.
* `\label{example-lower1}`, `\eqref{consistency-lower}`, `\eqref{mean-1}`:
  `tendstoInMeasure_cdfMean_srsEmpiricalCdf`,
  `tendstoInMeasure_lowerLayerInt_srsEmpiricalCdf`.
* `\label{example-middle1}`, `\eqref{consistency-middle}`:
  `tendstoInMeasure_middleLayerInt_srsEmpiricalCdf`.
* `\label{example-upper2}`, `\label{note+epsilon}`, `\label{example-lower2}`,
  `\label{note-epsilon}`, `\label{example-middle2}` (Sen order-statistic integrability thresholds):
  `measureReal_sampleOrderStat_le_neg`, `measureReal_lt_sampleOrderStat_le`,
  `integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail`,
  `eventually_integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail`,
  `integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail`,
  `eventually_integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail`,
  `integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf`,
  `eventually_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf`.

## Formalization notes

None (see `Papers/arxiv-2501.17722/SrsInference.lean` for the small-sample $n = 1$ counterexample
to universal integrability when $\varepsilon \in (0, 1)$).
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private SRS marginal and law-of-large-numbers helpers -/

section SrsConsistencyHelpers

private lemma tendsto_sqrt_natCast_atTop_cb : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma srs_map_eq_cb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : IsCdf F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) (i : ℕ) :
    P.map (X i) = hF.toStieltjesFunction.measure :=
  map_eq_stieltjesMeasure_of_cdf_eq hF (hX i).aemeasurable (hFX i)

private lemma srs_identDistrib_cb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) (i : ℕ) :
    IdentDistrib (X i) (X 0) P P :=
  ⟨(hX i).aemeasurable, (hX 0).aemeasurable,
    by rw [srs_map_eq_cb hF hX hFX i, srs_map_eq_cb hF hX hFX 0]⟩

private lemma tendstoInMeasure_sampleMean_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_int : Integrable (Y 0) P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) atTop
      (fun _ ↦ ∫ ω, Y 0 ω ∂P) := by
  have hslln := strong_law_ae_real Y hY_int (fun i j hij ↦ hY_indep.indepFun hij) hY_ident
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ hY_meas i)).aestronglyMeasurable)
    (hslln.mono fun ω hω ↦ hω.congr fun n ↦ ?_)
  rw [div_eq_inv_mul]

end SrsConsistencyHelpers

/-! ### SRS empirical CDF tightness and Glivenko–Cantelli convergence in probability -/

section TightnessAndConsistency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Distribution-free $\sqrt{n}$-tightness of `kolmogorovCdfDist (srsEmpiricalCdf X n ω) F` for
all `n ≥ 1` under independent and identically distributed sampling. -/
theorem isTight_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsCdf F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ (n : ℕ), n ≥ 1 →
      P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (srsEmpiricalCdf X n ω) F} < η := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  obtain ⟨K, hK, htight⟩ := isTight_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype hX hindep
    (srs_map_eq_cb hF hX hFX) η hη
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcdf : (cdf hF.toStieltjesFunction.measure : ℝ → ℝ) = F := hF.cdf_measure
  have hemp (ω : Ω) : srsEmpiricalCdf X n ω = empiricalCdfOfFintype (fun i : Fin n ↦ X i.1 ω) :=
    funext (srsEmpiricalCdf_eq_empiricalCdfOfFintype X n ω)
  simpa only [hemp, hcdf] using htight n hn

/-- Filter (`∀ᶠ n in atTop`) form of $\sqrt{n}$-tightness for `srsEmpiricalCdf`. -/
theorem isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsCdf F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (srsEmpiricalCdf X n ω) F} < η := by
  obtain ⟨K, hK, htight⟩ := isTight_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hη
  exact ⟨K, hK, (eventually_ge_atTop 1).mono htight⟩

/-- Glivenko–Cantelli uniform convergence in probability of `srsEmpiricalCdf X n` to `F`. -/
theorem tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsCdf F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε < kolmogorovCdfDist (srsEmpiricalCdf X n ω) F}) atTop (𝓝 0) :=
  tendsto_measureReal_kolmogorovCdfDist_of_tight tendsto_sqrt_natCast_atTop_cb
    (fun _ hη ↦ isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hη)
    hε

/-- Consistency in probability of the empirical quantile `genInvCdf (srsEmpiricalCdf X n ω) p` when
`genInvCdf F` is continuous at `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_genInvCdf_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsCdf F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInMeasure P (fun n ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ genInvCdf F p) :=
  tendstoInMeasure_genInvCdf_of_continuousAt hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
    hp hcont
    (fun _ hδ ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hδ)

/-- Consistency in probability of the SRS empirical mean `cdfMean (srsEmpiricalCdf X n ω)` to
`cdfMean F` when `IsMomentCdf 1 F`. -/
theorem tendstoInMeasure_cdfMean_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) :
    TendstoInMeasure P (fun n ω ↦ cdfMean (srsEmpiricalCdf X n ω)) atTop (fun _ ↦ cdfMean F) := by
  have hmap0 := srs_map_eq_cb hF.isCdf hX hFX 0
  have hint0 : Integrable (X 0) P := by
    have hi := (isMomentCdf_one_iff_integrable_id hF.isCdf).mp hF
    rw [← hmap0] at hi
    exact (integrable_map_measure aestronglyMeasurable_id (hX 0).aemeasurable).mp hi
  have hmean0 : ∫ ω, X 0 ω ∂P = cdfMean F := by
    rw [cdfMean_eq_integral_stieltjes hF.isCdf, ← hmap0]
    exact (integral_map (hX 0).aemeasurable aestronglyMeasurable_id).symm
  have hwlln := tendstoInMeasure_sampleMean_of_iid hX hint0 hindep
    (srs_identDistrib_cb hF.isCdf hX hFX)
  rw [hmean0] at hwlln
  exact hwlln.congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦
      Eventually.of_forall fun ω ↦ (cdfMean_srsEmpiricalCdf X hn ω).symm)
    EventuallyEq.rfl

/-- Consistency in probability of the empirical upper-layer quantile integral
`upperLayerInt (srsEmpiricalCdf X n ω) p` when `IsUpperMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_upperLayerInt_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    TendstoInMeasure P (fun n ω ↦ upperLayerInt (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ upperLayerInt F p) := by
  rw [tendstoInMeasure_upperLayerInt_iff hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    hp (fun _ hδ ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hδ)]
  let Y : ℕ → Ω → ℝ := fun i ω ↦ upperExcessRV F p (X i ω)
  have hmeas_u := measurable_upperExcessRV F p
  have hwlln := tendstoInMeasure_sampleMean_of_iid
    (Y := Y) (fun i ↦ hmeas_u.comp (hX i))
    (hF.integrable_upperExcessRV (hX 0).aemeasurable (hFX 0) hp)
    (hindep.comp (fun _ ↦ upperExcessRV F p) (fun _ ↦ hmeas_u))
    (fun i ↦ (srs_identDistrib_cb hF.isCdf hX hFX i).comp hmeas_u)
  rw [show ∫ ω, Y 0 ω ∂P = ∫ x in Set.Ioi (genInvCdf F p), (1 - F x) from
    hF.integral_upperExcessRV_eq_setIntegral_one_sub (hX 0).aemeasurable (hFX 0) hp] at hwlln
  exact hwlln.congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦
      Eventually.of_forall fun ω ↦ (setIntegral_one_sub_srsEmpiricalCdf_Ioi X F p hn ω).symm)
    EventuallyEq.rfl

/-- Consistency in probability of the empirical lower-layer quantile integral
`lowerLayerInt (srsEmpiricalCdf X n ω) p` when `IsLowerMomentCdf 1 F` and `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInMeasure_lowerLayerInt_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    TendstoInMeasure P (fun n ω ↦ lowerLayerInt (srsEmpiricalCdf X n ω) p) atTop
      (fun _ ↦ lowerLayerInt F p) := by
  rw [tendstoInMeasure_lowerLayerInt_iff hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    hp (fun _ hδ ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hδ)]
  let Y : ℕ → Ω → ℝ := fun i ω ↦ lowerExcessRV F p (X i ω)
  have hmeas_l := measurable_lowerExcessRV F p
  have hwlln := tendstoInMeasure_sampleMean_of_iid
    (Y := Y) (fun i ↦ hmeas_l.comp (hX i))
    (hF.integrable_lowerExcessRV (hX 0).aemeasurable (hFX 0) hp)
    (hindep.comp (fun _ ↦ lowerExcessRV F p) (fun _ ↦ hmeas_l))
    (fun i ↦ (srs_identDistrib_cb hF.isCdf hX hFX i).comp hmeas_l)
  rw [show ∫ ω, Y 0 ω ∂P = ∫ x in Set.Iic (genInvCdf F p), F x from
    hF.integral_lowerExcessRV_eq_setIntegral (hX 0).aemeasurable (hFX 0) hp] at hwlln
  exact hwlln.congr_left fun n ↦
    Eventually.of_forall fun ω ↦ (setIntegral_srsEmpiricalCdf_Iic X F p n ω).symm

/-- Consistency in probability of the empirical middle-layer quantile integral
`middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂` for any cumulative distribution function `F` and
`0 < p₁ < p₂ < 1`. -/
theorem tendstoInMeasure_middleLayerInt_srsEmpiricalCdf {F : ℝ → ℝ} (hF : IsCdf F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    TendstoInMeasure P (fun n ω ↦ middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂) atTop
      (fun _ ↦ middleLayerInt F p₁ p₂) := by
  rw [tendstoInMeasure_middleLayerInt_iff hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
    hp₁ hp₁₂ hp₂
    (fun _ hδ ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hδ)]
  let Y : ℕ → Ω → ℝ := fun i ω ↦ middleExcessRV F p₁ p₂ (X i ω)
  have hmeas_m := measurable_middleExcessRV F p₁ p₂
  have hwlln := tendstoInMeasure_sampleMean_of_iid
    (Y := Y) (fun i ↦ hmeas_m.comp (hX i))
    ((memLp_middleExcessRV hF (hX 0).aemeasurable hp₁ hp₁₂ hp₂ 1).integrable le_rfl)
    (hindep.comp (fun _ ↦ middleExcessRV F p₁ p₂) (fun _ ↦ hmeas_m))
    (fun i ↦ (srs_identDistrib_cb hF hX hFX i).comp hmeas_m)
  rw [show ∫ ω, Y 0 ω ∂P = ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x from
    integral_middleExcessRV_eq_intervalIntegral hF (hX 0).aemeasurable (hFX 0) hp₁ hp₁₂ hp₂]
    at hwlln
  exact hwlln.congr_left fun n ↦
    Eventually.of_forall fun ω ↦ (intervalIntegral_srsEmpiricalCdf X hF hp₁ hp₁₂ hp₂ n ω).symm

end TightnessAndConsistency

/-! ### Sen order-statistic tail bounds and empirical quantile integrability -/

section SenOrderStatIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_card_filter_ge_le {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    {n m : ℕ} {B : Set ℝ} [DecidablePred (· ∈ B)] (hB : MeasurableSet B) {q : ℝ}
    (hq : ∀ i : Fin n, P.real (X i.1 ⁻¹' B) = q) :
    P.real {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ B).card} ≤
      (n.choose m : ℝ) * q ^ m := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard m
  have hsub : {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ B).card} ⊆
      ⋃ T ∈ S, ⋂ i ∈ T, X i.1 ⁻¹' B := by
    intro ω hω
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hω
    refine Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩, ?_⟩
    exact Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp (hT_sub hi)).2
  have hind_fin : iIndepFun (fun i : Fin n ↦ X i.1) P := hindep.precomp Fin.val_injective
  have hinter (T : Finset (Fin n)) (hT : T ∈ S) :
      P.real (⋂ i ∈ T, X i.1 ⁻¹' B) = q ^ m := by
    have hm := (Finset.mem_powersetCard.mp hT).2
    rw [Measure.real_def, hind_fin.meas_biInter (fun i _ ↦ ⟨B, hB, rfl⟩), ENNReal.toReal_prod]
    simp_rw [← Measure.real_def, hq]
    rw [Finset.prod_const, hm]
  have hunion :
      P.real (⋃ T ∈ S, ⋂ i ∈ T, X i.1 ⁻¹' B) ≤ ∑ T ∈ S, P.real (⋂ i ∈ T, X i.1 ⁻¹' B) := by
    simp only [Measure.real_def, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le S _)
  calc P.real {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ B).card}
      ≤ P.real (⋃ T ∈ S, ⋂ i ∈ T, X i.1 ⁻¹' B) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ T ∈ S, P.real (⋂ i ∈ T, X i.1 ⁻¹' B) := hunion
    _ = ∑ _T ∈ S, q ^ m := Finset.sum_congr rfl hinter
    _ = (n.choose m : ℝ) * q ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Binomial union bound on the lower tail of the `k`-th sample order statistic. -/
theorem measureReal_sampleOrderStat_le_neg {F : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    (n : ℕ) (k : Fin n) (x : ℝ) :
    P.real {ω | sampleOrderStat X n ω k ≤ -x} ≤
      (n.choose (k.1 + 1) : ℝ) * (F (-x)) ^ (k.1 + 1) := by
  classical
  have hset : {ω | sampleOrderStat X n ω k ≤ -x} =
      {ω | k.1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ Set.Iic (-x)).card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleOrderStat_apply, TauCeti.orderStatistic_le_iff,
      Set.mem_Iic, Nat.succ_le_iff]
  rw [hset]
  exact measureReal_card_filter_ge_le hindep measurableSet_Iic fun i ↦ hFX i.1 (-x)

/-- Binomial union bound on the upper tail of the `k`-th sample order statistic. -/
theorem measureReal_lt_sampleOrderStat_le {F : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) (n : ℕ) (k : Fin n) (x : ℝ) :
    P.real {ω | x < sampleOrderStat X n ω k} ≤
      (n.choose (n - k.1) : ℝ) * (1 - F x) ^ (n - k.1) := by
  classical
  have hset : {ω | x < sampleOrderStat X n ω k} =
      {ω | n - k.1 ≤ (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ Set.Ioi x).card} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← not_le, sampleOrderStat_apply,
      TauCeti.orderStatistic_le_iff]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ≤ x).card +
        (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ Set.Ioi x).card = n := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ ha hb ↦ not_lt_of_ge ha (Set.mem_Ioi.mp hb))]
      have hu : (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ≤ x) ∪
          (Finset.univ.filter fun i : Fin n ↦ X i.1 ω ∈ Set.Ioi x) = Finset.univ := by
        ext i; simp [le_or_gt]
      rw [hu, Finset.card_univ, Fintype.card_fin]
    have hk := k.2
    omega
  rw [hset]
  refine measureReal_card_filter_ge_le hindep measurableSet_Ioi fun i ↦ ?_
  have hcompl : X i.1 ⁻¹' Set.Ioi x = (X i.1 ⁻¹' Set.Iic x)ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub₀ ((hX i.1).aemeasurable.nullMeasurable measurableSet_Iic)]
  exact congrArg (1 - ·) (hFX i.1 x)

private lemma integrable_nonneg_of_tail_rpow {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) {r M C : ℝ} (hr : 1 < r) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (htail : ∀ t > M, P.real {ω | t < Z ω} ≤ C * t ^ (-r)) :
    Integrable Z P := by
  refine ⟨hZ_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hZ_nn)).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hZ_nn) hZ_meas.aemeasurable]
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 M ∪ Set.Ioi M := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht ↦ (le_or_gt t M).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left hM0.trans⟩
  rw [hsplit]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · calc ∫⁻ t in Set.Ioc 0 M, P {ω | t < Z ω}
        ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) M, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun t _ ↦ prob_le_one
      _ = ENNReal.ofReal M := by simp [Real.volume_Ioc]
      _ < ⊤ := ENNReal.ofReal_lt_top
  · have hrpow_int : IntegrableOn (fun t : ℝ ↦ C * t ^ (-r)) (Set.Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hM0).const_mul C
    calc ∫⁻ t in Set.Ioi M, P {ω | t < Z ω}
        ≤ ∫⁻ t in Set.Ioi M, ENNReal.ofReal (C * t ^ (-r)) := by
          refine setLIntegral_mono
            (measurable_const.mul (measurable_id.pow_const (-r))).ennreal_ofReal fun t ht ↦ ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (htail t ht)
      _ = ENNReal.ofReal (∫ t in Set.Ioi M, C * t ^ (-r)) :=
          (ofReal_integral_eq_lintegral_ofReal hrpow_int
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
              mul_nonneg hC (Real.rpow_nonneg (hM0.trans ht).le _)))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

private lemma measurable_sampleOrderStat {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (n : ℕ) (k : Fin n) : Measurable (fun ω ↦ sampleOrderStat X n ω k) := by
  simp_rw [sampleOrderStat_apply]
  exact (TauCeti.measurable_orderStatistic k).comp (measurable_pi_iff.mpr fun i : Fin n ↦ hX i.1)

private lemma integrable_pos_sampleOrderStat_of_upperMoment {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    (n : ℕ) (k : Fin n) :
    Integrable (fun ω ↦ max (sampleOrderStat X n ω k) 0) P := by
  have hint_pos (i : Fin n) : Integrable (fun ω ↦ max (X i.1 ω) 0) P := by
    have hi := (isUpperMomentCdf_one_iff_integrable hF.isCdf).mp hF
    rw [← srs_map_eq_cb hF.isCdf hX hFX i.1] at hi
    exact (integrable_map_measure (measurable_id.max measurable_const).aestronglyMeasurable
      (hX i.1).aemeasurable).mp hi
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hint_pos i).mono'
    ((measurable_sampleOrderStat hX n k).max measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), sampleOrderStat_apply,
    TauCeti.orderStatistic_def]
  exact Finset.single_le_sum (f := fun i : Fin n ↦ max (X i.1 ω) 0)
    (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ _)

private lemma integrable_neg_sampleOrderStat_of_lowerMoment {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    (n : ℕ) (k : Fin n) :
    Integrable (fun ω ↦ max (-sampleOrderStat X n ω k) 0) P := by
  have hint_neg (i : Fin n) : Integrable (fun ω ↦ max (-X i.1 ω) 0) P := by
    have hi := (isLowerMomentCdf_one_iff_integrable hF.isCdf).mp hF
    rw [← srs_map_eq_cb hF.isCdf hX hFX i.1] at hi
    exact (integrable_map_measure (measurable_id.neg.max measurable_const).aestronglyMeasurable
      (hX i.1).aemeasurable).mp hi
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hint_neg i).mono'
    ((measurable_sampleOrderStat hX n k).neg.max measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), sampleOrderStat_apply,
    TauCeti.orderStatistic_def]
  exact Finset.single_le_sum (f := fun i : Fin n ↦ max (-X i.1 ω) 0)
    (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ _)

private lemma integrable_neg_sampleOrderStat_of_lowerTail {ε : ℝ} {F : ℝ → ℝ}
    (hLow : IsLowerTailCdf ε F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    (n : ℕ) (k : Fin n) (hpow : 1 < ε * ((k.1 + 1 : ℕ) : ℝ)) :
    Integrable (fun ω ↦ max (-sampleOrderStat X n ω k) 0) P := by
  have hlim := (isLowerTailCdf_iff_tendsto_atTop.mp hLow).2.2
  obtain ⟨M₀, hM₀⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine integrable_nonneg_of_tail_rpow (C := (n.choose (k.1 + 1) : ℝ))
    ((measurable_sampleOrderStat hX n k).neg.max measurable_const) (fun _ ↦ le_max_right _ _)
    hpow (le_max_left 1 M₀) (Nat.cast_nonneg _) fun t ht ↦ ?_
  have ht_pos : 0 < t := (zero_lt_one.trans_le (le_max_left 1 M₀)).trans ht
  have hFt : F (-t) ≤ t ^ (-ε) := by
    have hlt := hM₀ t ((le_max_right 1 M₀).trans ht.le)
    have hpos : 0 < t ^ ε := Real.rpow_pos_of_pos ht_pos ε
    rw [Real.rpow_neg ht_pos.le, ← one_div]
    exact (le_div_iff₀' hpos).mpr hlt.le
  have hsub : {ω | t < max (-sampleOrderStat X n ω k) 0} ⊆
      {ω | sampleOrderStat X n ω k ≤ -t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, lt_max_iff] at hω ⊢
    rcases hω with h1 | h2 <;> linarith
  calc P.real {ω | t < max (-sampleOrderStat X n ω k) 0}
      ≤ P.real {ω | sampleOrderStat X n ω k ≤ -t} := measureReal_mono hsub
    _ ≤ (n.choose (k.1 + 1) : ℝ) * (F (-t)) ^ (k.1 + 1) :=
        measureReal_sampleOrderStat_le_neg hindep hFX n k t
    _ ≤ (n.choose (k.1 + 1) : ℝ) * (t ^ (-ε)) ^ (k.1 + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hLow.isCdf.nonneg (-t)) hFt _)
          (Nat.cast_nonneg _)
    _ = (n.choose (k.1 + 1) : ℝ) * t ^ (-(ε * ((k.1 + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (t ^ (-ε)), ← Real.rpow_mul ht_pos.le, neg_mul]

private lemma integrable_pos_sampleOrderStat_of_upperTail {ε : ℝ} {F : ℝ → ℝ}
    (hUp : IsUpperTailCdf ε F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    (n : ℕ) (k : Fin n) (hpow : 1 < ε * ((n - k.1 : ℕ) : ℝ)) :
    Integrable (fun ω ↦ max (sampleOrderStat X n ω k) 0) P := by
  obtain ⟨M₀, hM₀⟩ := (hUp.tendsto.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine integrable_nonneg_of_tail_rpow (C := (n.choose (n - k.1) : ℝ))
    ((measurable_sampleOrderStat hX n k).max measurable_const) (fun _ ↦ le_max_right _ _)
    hpow (le_max_left 1 M₀) (Nat.cast_nonneg _) fun t ht ↦ ?_
  have ht_pos : 0 < t := (zero_lt_one.trans_le (le_max_left 1 M₀)).trans ht
  have hFt : 1 - F t ≤ t ^ (-ε) := by
    have hlt := hM₀ t ((le_max_right 1 M₀).trans ht.le)
    have hpos : 0 < t ^ ε := Real.rpow_pos_of_pos ht_pos ε
    rw [Real.rpow_neg ht_pos.le, ← one_div]
    exact (le_div_iff₀' hpos).mpr hlt.le
  have hsub : {ω | t < max (sampleOrderStat X n ω k) 0} ⊆
      {ω | t < sampleOrderStat X n ω k} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, lt_max_iff] at hω ⊢
    exact hω.resolve_right (not_lt.mpr ht_pos.le)
  calc P.real {ω | t < max (sampleOrderStat X n ω k) 0}
      ≤ P.real {ω | t < sampleOrderStat X n ω k} := measureReal_mono hsub
    _ ≤ (n.choose (n - k.1) : ℝ) * (1 - F t) ^ (n - k.1) :=
        measureReal_lt_sampleOrderStat_le hX hindep hFX n k t
    _ ≤ (n.choose (n - k.1) : ℝ) * (t ^ (-ε)) ^ (n - k.1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr (hUp.isCdf.le_one t)) hFt _) (Nat.cast_nonneg _)
    _ = (n.choose (n - k.1) : ℝ) * t ^ (-(ε * ((n - k.1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (t ^ (-ε)), ← Real.rpow_mul ht_pos.le, neg_mul]

omit [IsProbabilityMeasure P] in
private lemma integrable_of_pos_and_neg_part {Z : Ω → ℝ}
    (hpos : Integrable (fun ω ↦ max (Z ω) 0) P) (hneg : Integrable (fun ω ↦ max (-Z ω) 0) P) :
    Integrable Z P := by
  refine (hpos.sub hneg).congr (Eventually.of_forall fun ω ↦ ?_)
  rcases le_total 0 (Z ω) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private noncomputable def quantileOrderIdx {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Fin n :=
  ⟨Nat.ceil ((n : ℝ) * p) - 1, by
    have hm_pos : 1 ≤ Nat.ceil ((n : ℝ) * p) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hp.1)).ne'
    have hm_le : Nat.ceil ((n : ℝ) * p) ≤ n :=
      Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
    omega⟩

private lemma quantileOrderIdx_add_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (quantileOrderIdx hn hp).1 + 1 = Nat.ceil ((n : ℝ) * p) :=
  Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hp.1)).ne')

private lemma sub_quantileOrderIdx {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    n - (quantileOrderIdx hn hp).1 = n - Nat.ceil ((n : ℝ) * p) + 1 := by
  have hm_pos := quantileOrderIdx_add_one hn hp
  have hm_le : Nat.ceil ((n : ℝ) * p) ≤ n :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
  omega

omit [IsProbabilityMeasure P] in
private lemma integrable_genInvCdf_srsEmpiricalCdf_of_parts {X : ℕ → Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hpos : Integrable (fun ω ↦ max (sampleOrderStat X n ω (quantileOrderIdx hn hp)) 0) P)
    (hneg : Integrable (fun ω ↦ max (-sampleOrderStat X n ω (quantileOrderIdx hn hp)) 0) P) :
    Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P :=
  (integrable_of_pos_and_neg_part hpos hneg).congr (Eventually.of_forall fun ω ↦
    (genInvCdf_srsEmpiricalCdf X hn ω ⟨hp.1, hp.2.le⟩).symm)

/-- Sen integrability of `genInvCdf (srsEmpiricalCdf X n ω) p` under `IsUpperMomentCdf 1 F`,
`IsLowerTailCdf ε F`, and the lower-tail threshold `1 < ε * ⌈n * p⌉`. -/
theorem integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hLow : IsLowerTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ)) :
    Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P :=
  integrable_genInvCdf_srsEmpiricalCdf_of_parts hn hp
    (integrable_pos_sampleOrderStat_of_upperMoment hF hX hFX n (quantileOrderIdx hn hp))
    (integrable_neg_sampleOrderStat_of_lowerTail hLow hX hindep hFX n (quantileOrderIdx hn hp)
      ((quantileOrderIdx_add_one hn hp).symm ▸ hpow))

/-- Eventually-in-`n` integrability of `genInvCdf (srsEmpiricalCdf X n ω) p` under
`IsUpperMomentCdf 1 F` and `IsLowerTailCdf ε F` (or `IsSenTailCdf ε F`). -/
theorem eventually_integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail {ε : ℝ}
    {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F) (hLow : IsLowerTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop, Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P := by
  have hεp : 0 < ε * p := mul_pos hLow.pos hp.1
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((ε * p)⁻¹))]
    with n hn hgt
  refine integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail hF hLow hX hindep hFX hp hn
    ?_
  have h1 : 1 < ε * p * (n : ℝ) := (inv_lt_iff_one_lt_mul₀' hεp).mp hgt
  have hceil : (n : ℝ) * p ≤ (Nat.ceil ((n : ℝ) * p) : ℝ) := Nat.le_ceil _
  nlinarith [hLow.pos]

/-- Sen integrability of `genInvCdf (srsEmpiricalCdf X n ω) p` under `IsLowerMomentCdf 1 F`,
`IsUpperTailCdf ε F`, and the upper-tail threshold `1 < ε * (n - ⌈n * p⌉ + 1)`. -/
theorem integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hUp : IsUpperTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ)) :
    Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P :=
  integrable_genInvCdf_srsEmpiricalCdf_of_parts hn hp
    (integrable_pos_sampleOrderStat_of_upperTail hUp hX hindep hFX n (quantileOrderIdx hn hp)
      ((sub_quantileOrderIdx hn hp).symm ▸ hpow))
    (integrable_neg_sampleOrderStat_of_lowerMoment hF hX hFX n (quantileOrderIdx hn hp))

/-- Eventually-in-`n` integrability of `genInvCdf (srsEmpiricalCdf X n ω) p` under
`IsLowerMomentCdf 1 F` and `IsUpperTailCdf ε F` (or `IsSenTailCdf ε F`). -/
theorem eventually_integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail {ε : ℝ}
    {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F) (hUp : IsUpperTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop, Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P := by
  have hq : 0 < ε * (1 - p) := mul_pos hUp.pos (sub_pos.mpr hp.2)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((ε * (1 - p))⁻¹))]
    with n hn hgt
  refine integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail hF hUp hX hindep hFX hp hn ?_
  have h1 : 1 < ε * (1 - p) * (n : ℝ) := (inv_lt_iff_one_lt_mul₀' hq).mp hgt
  have hm_le : Nat.ceil ((n : ℝ) * p) ≤ n :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
  have hceil_lt : (Nat.ceil ((n : ℝ) * p) : ℝ) < (n : ℝ) * p + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hp.1.le)
  have hcast : ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ) =
      (n : ℝ) - (Nat.ceil ((n : ℝ) * p) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hm_le, Nat.cast_one]
  rw [hcast]
  nlinarith [hUp.pos]

/-- Two-sided Sen integrability of `genInvCdf (srsEmpiricalCdf X n ω) p` under `IsSenTailCdf ε F`
when both order-statistic tail thresholds hold. -/
theorem integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf {ε : ℝ} {F : ℝ → ℝ}
    (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hpow_low : 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ))
    (hpow_up : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ)) :
    Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P := by
  obtain ⟨hUp, hLow⟩ := isSenTailCdf_iff_upper_and_lower.mp hSen
  exact integrable_genInvCdf_srsEmpiricalCdf_of_parts hn hp
    (integrable_pos_sampleOrderStat_of_upperTail hUp hX hindep hFX n (quantileOrderIdx hn hp)
      ((sub_quantileOrderIdx hn hp).symm ▸ hpow_up))
    (integrable_neg_sampleOrderStat_of_lowerTail hLow hX hindep hFX n (quantileOrderIdx hn hp)
      ((quantileOrderIdx_add_one hn hp).symm ▸ hpow_low))

/-- Eventually-in-`n` integrability of `genInvCdf (srsEmpiricalCdf X n ω) p` under
`IsSenTailCdf ε F` for `p ∈ Set.Ioo 0 1`. -/
theorem eventually_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf {ε : ℝ} {F : ℝ → ℝ}
    (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop, Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X n ω) p) P := by
  have hlow : ∀ᶠ n : ℕ in atTop, 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ) := by
    have hεp : 0 < ε * p := mul_pos hSen.pos hp.1
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop ((ε * p)⁻¹))] with n hgt
    have h1 : 1 < ε * p * (n : ℝ) := (inv_lt_iff_one_lt_mul₀' hεp).mp hgt
    have hceil : (n : ℝ) * p ≤ (Nat.ceil ((n : ℝ) * p) : ℝ) := Nat.le_ceil _
    nlinarith [hSen.pos]
  have hup : ∀ᶠ n : ℕ in atTop, 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ) := by
    have hq : 0 < ε * (1 - p) := mul_pos hSen.pos (sub_pos.mpr hp.2)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((ε * (1 - p))⁻¹))]
      with n _ hgt
    have h1 : 1 < ε * (1 - p) * (n : ℝ) := (inv_lt_iff_one_lt_mul₀' hq).mp hgt
    have hm_le : Nat.ceil ((n : ℝ) * p) ≤ n :=
      Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hp.2.le)
    have hceil_lt : (Nat.ceil ((n : ℝ) * p) : ℝ) < (n : ℝ) * p + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hp.1.le)
    have hcast : ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ) =
        (n : ℝ) - (Nat.ceil ((n : ℝ) * p) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hm_le, Nat.cast_one]
    rw [hcast]; nlinarith [hSen.pos]
  filter_upwards [eventually_ge_atTop 1, hlow, hup] with n hn hl hu
  exact integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf hSen hX hindep hFX hp hn hl hu

end SenOrderStatIntegrability

end Papers.arxiv_2501_17722
