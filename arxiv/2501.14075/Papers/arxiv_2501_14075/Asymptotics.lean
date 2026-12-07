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

public import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.FrechetMDA
public import Papers.arxiv_2501_14075.Defs
public import Papers.arxiv_2501_14075.FiniteSample
public import Papers.arxiv_2501_14075.OrderStatBounds

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import PaperLib.Statistics.Nonparametric.InterpEmpiricalCdf
import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.HeavyTailSLLN
import PaperLib.Statistics.Survival.ConvexTransformOrder
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.LogLogistic.Basic
import TauCeti.Probability.Distributions.Weibull.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile

/-!
# Asymptotic Null Convergence and Consistency of Convex-Order L-Estimator Tests

Formalization of Section 4.2 (Propositions 5 and 6) and the parametric consistency examples of
Sections 5 and 6 of
*A new class of tests for convex-ordered families based on expected order statistics*
(`arXiv:2501.14075v2`), strictly inside `namespace Papers.«arxiv-2501.14075»` under standard Lean
axioms.

## Main declarations

- **Empirical + L-estimator convergence**:
  `Papers.«arxiv-2501.14075».Theorem1Condition`,
  `Papers.«arxiv-2501.14075».OrderStatSLLNCond`,
  `Papers.«arxiv-2501.14075».tendsto_interpEmpiricalCdf_expectedOrderStatEst_ae`,
  `Papers.«arxiv-2501.14075».tendsto_testStatConstrainedPlus_ae`,
  `Papers.«arxiv-2501.14075».tendsto_testStatConstrainedMinus_ae`.
- **Null critical-value convergence**:
  `Papers.«arxiv-2501.14075».tendsto_critValPlus_zero`,
  `Papers.«arxiv-2501.14075».tendsto_critValMinus_zero`,
  `Papers.«arxiv-2501.14075».tendsto_critValPlus_unconstrained_zero`,
  `Papers.«arxiv-2501.14075».tendsto_critValMinus_unconstrained_zero`.
- **Positive population separation**:
  `Papers.«arxiv-2501.14075».popStatConstrainedPlus_pos_of_altPlus`,
  `Papers.«arxiv-2501.14075».popStatConstrainedMinus_pos_of_altMinus`.
- **Proposition 5 (finite expectations)**:
  `Papers.«arxiv-2501.14075».proposition5_consistency_constrainedPlus`,
  `Papers.«arxiv-2501.14075».proposition5_consistency_constrainedMinus`,
  `Papers.«arxiv-2501.14075».proposition5_consistency_plus`,
  `Papers.«arxiv-2501.14075».proposition5_consistency_minus`,
  `Papers.«arxiv-2501.14075».proposition5_consistency_plus_seq`,
  `Papers.«arxiv-2501.14075».proposition5_consistency_minus_seq`.
- **Proposition 6 (heavy-tailed / Theorem 1 conditions)**:
  `Papers.«arxiv-2501.14075».proposition6_consistency_plus`,
  `Papers.«arxiv-2501.14075».proposition6_consistency_minus`,
  `Papers.«arxiv-2501.14075».proposition6_consistency_plus_of_sllnCond`,
  `Papers.«arxiv-2501.14075».proposition6_consistency_minus_of_sllnCond`,
  `Papers.«arxiv-2501.14075».proposition6_consistency_plus_seq`,
  `Papers.«arxiv-2501.14075».proposition6_consistency_minus_seq`.
- **Section 5–6 parametric consistency corollaries**:
  `Papers.«arxiv-2501.14075».consistency_weibull_ihr_plus`,
  `Papers.«arxiv-2501.14075».consistency_weibull_dhr_minus`,
  `Papers.«arxiv-2501.14075».consistency_negWeibull_drhr_minus`,
  `Papers.«arxiv-2501.14075».consistency_negWeibull_irhr_plus`,
  `Papers.«arxiv-2501.14075».consistency_logLogistic_ior_plus`,
  `Papers.«arxiv-2501.14075».consistency_logLogistic_ior_plus_sub_two`,
  `Papers.«arxiv-2501.14075».consistency_logLogistic_dor_minus`,
  `Papers.«arxiv-2501.14075».consistency_logLogistic_dor_minus_section5`,
  `Papers.«arxiv-2501.14075».tendsto_testStatConstrainedPlus_ae_cauchyMeasure`,
  `Papers.«arxiv-2501.14075».tendsto_testStatConstrainedMinus_ae_cauchyMeasure`.

## Source correspondence

From `manuscript.tex`:

- Section 4.2 (`manuscript.tex:372-396`) and Appendix A (`manuscript.tex:664-679`): uniform
  Glivenko-Cantelli convergence of $\widetilde{\mathbb{F}}_n(\hat{\mu}_{j:m})$, convergence
  $c_{\alpha,n}^\pm \to 0$, Proposition 5, and Proposition 6.
- Sections 5–6 (`manuscript.tex:405-470`): consistency for Weibull IHR/DHR, negative Weibull
  DRHR/IRHR, constrained log-logistic IOR/DOR tests, and Cauchy test-statistic convergence.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_14075

/-! ### 1. SLLN Condition Bundles and Empirical Glivenko-Cantelli Convergence -/

section SLLNConditions

/-- Combined three-case heavy-tail domain-of-attraction condition from Theorem 1
(`manuscript.tex:313-318`) for convergence of `expectedOrderStatEst j m` under `μ`. -/
def Theorem1Condition (μ : Measure ℝ) (j m : ℕ) : Prop :=
  (∃ α > 0, InMaxDomainOfAttraction μ (frechetMeasure α) ∧
    Integrable (fun x : ℝ ↦ max (-x) 0) μ ∧ 1 ≤ j ∧ (j : ℝ) < (m : ℝ) + 1 - 1 / α) ∨
  (∃ β > 0, InMinDomainOfAttraction μ (frechetMeasure β) ∧
    Integrable (fun x : ℝ ↦ max x 0) μ ∧ 1 ≤ j ∧ j ≤ m ∧ 1 / β < (j : ℝ)) ∨
  (∃ α > 0, ∃ β > 0, InMaxDomainOfAttraction μ (frechetMeasure α) ∧
    InMinDomainOfAttraction μ (frechetMeasure β) ∧
    1 ≤ j ∧ 1 / β < (j : ℝ) ∧ (j : ℝ) < (m : ℝ) + 1 - 1 / α)

/-- Definitional expansion of `Theorem1Condition`. -/
theorem theorem1Condition_def (μ : Measure ℝ) (j m : ℕ) :
    Theorem1Condition μ j m =
      ((∃ α > 0, InMaxDomainOfAttraction μ (frechetMeasure α) ∧
        Integrable (fun x : ℝ ↦ max (-x) 0) μ ∧ 1 ≤ j ∧ (j : ℝ) < (m : ℝ) + 1 - 1 / α) ∨
      (∃ β > 0, InMinDomainOfAttraction μ (frechetMeasure β) ∧
        Integrable (fun x : ℝ ↦ max x 0) μ ∧ 1 ≤ j ∧ j ≤ m ∧ 1 / β < (j : ℝ)) ∨
      (∃ α > 0, ∃ β > 0, InMaxDomainOfAttraction μ (frechetMeasure α) ∧
        InMinDomainOfAttraction μ (frechetMeasure β) ∧
        1 ≤ j ∧ 1 / β < (j : ℝ) ∧ (j : ℝ) < (m : ℝ) + 1 - 1 / α)) := by
  rfl

/-- Unified sufficient condition covering both Proposition 3 (finite mean) and Theorem 1
(Fréchet domains of attraction) for `expectedOrderStatEst j m` convergence. -/
def OrderStatSLLNCond (μ : Measure ℝ) (j m : ℕ) : Prop :=
  (1 ≤ j ∧ j ≤ m ∧ Integrable id μ) ∨ Theorem1Condition μ j m

/-- Definitional expansion of `OrderStatSLLNCond`. -/
theorem orderStatSLLNCond_def (μ : Measure ℝ) (j m : ℕ) :
    OrderStatSLLNCond μ j m = ((1 ≤ j ∧ j ≤ m ∧ Integrable id μ) ∨ Theorem1Condition μ j m) := by
  rfl

private lemma nat_le_of_lt_add_one_sub_inv' {j m : ℕ} {α : ℝ} (hα : 0 < α)
    (hjm_α : (j : ℝ) < (m : ℝ) + 1 - 1 / α) : j ≤ m := by
  have hinv : 0 < 1 / α := one_div_pos.mpr hα
  have hlt : (j : ℝ) < (m : ℝ) + 1 := by linarith
  have hnat : j < m + 1 := by exact_mod_cast hlt
  omega

private lemma right_tail_fractional_of_max_mda' {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j m : ℕ} {α : ℝ} (hα : 0 < α) (hdoa : InMaxDomainOfAttraction μ (frechetMeasure α))
    (hjm : j ≤ m) (hjm_α : (j : ℝ) < (m : ℝ) + 1 - 1 / α) :
    ∃ γ > 0, (1 : ℝ) < ((m - j + 1 : ℕ) : ℝ) * γ ∧
      Integrable (fun x : ℝ ↦ (max x 0) ^ γ) μ := by
  have hcast : ((m - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hjm, Nat.cast_one]
  have hb_pos : 0 < (m : ℝ) - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    linarith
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

private lemma left_tail_fractional_of_min_mda' {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j : ℕ} {β : ℝ} (hβ : 0 < β) (hdoa : InMinDomainOfAttraction μ (frechetMeasure β))
    (hj : 1 ≤ j) (hj_β : 1 / β < (j : ℝ)) :
    ∃ δ > 0, (1 : ℝ) < (j : ℝ) * δ ∧ Integrable (fun x : ℝ ↦ (max (-x) 0) ^ δ) μ := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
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

/-- `Theorem1Condition μ j m` implies index bounds `1 ≤ j ∧ j ≤ m`. -/
theorem theorem1Condition_bounds {μ : Measure ℝ} {j m : ℕ}
    (h : Theorem1Condition μ j m) : 1 ≤ j ∧ j ≤ m := by
  rw [theorem1Condition_def] at h
  rcases h with ⟨α, hα, _, _, hj, hjm_α⟩ | ⟨β, _, _, _, hj, hjm, _⟩ |
      ⟨α, hα, _, _, _, _, hj, _, hjm_α⟩
  · exact ⟨hj, nat_le_of_lt_add_one_sub_inv' hα hjm_α⟩
  · exact ⟨hj, hjm⟩
  · exact ⟨hj, nat_le_of_lt_add_one_sub_inv' hα hjm_α⟩

/-- `OrderStatSLLNCond μ j m` implies index bounds `1 ≤ j ∧ j ≤ m`. -/
theorem orderStatSLLNCond_bounds {μ : Measure ℝ} {j m : ℕ}
    (h : OrderStatSLLNCond μ j m) : 1 ≤ j ∧ j ≤ m := by
  rw [orderStatSLLNCond_def] at h
  rcases h with ⟨hj, hjm, _⟩ | h1
  · exact ⟨hj, hjm⟩
  · exact theorem1Condition_bounds h1

/-- `Theorem1Condition μ j m` implies beta-quantile integrability of `μ.quantile`. -/
theorem theorem1Condition_integrable_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j m : ℕ} (h : Theorem1Condition μ j m) :
    Integrable μ.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) := by
  obtain ⟨hj, hjm⟩ := theorem1Condition_bounds h
  rw [theorem1Condition_def] at h
  rcases h with ⟨α, hα, hdoa, hleft, _, hjm_α⟩ | ⟨β, hβ, hdoa, hright, _, _, hj_β⟩ |
      ⟨α, hα, β, hβ, hdoaMax, hdoaMin, _, hj_β, hjm_α⟩
  · exact integrable_quantile_betaMeasure_of_fractional_moments hj hjm
      (Or.inr (right_tail_fractional_of_max_mda' hα hdoa hjm hjm_α)) (Or.inl hleft)
  · exact integrable_quantile_betaMeasure_of_fractional_moments hj hjm
      (Or.inl hright) (Or.inr (left_tail_fractional_of_min_mda' hβ hdoa hj hj_β))
  · exact integrable_quantile_betaMeasure_of_fractional_moments hj hjm
      (Or.inr (right_tail_fractional_of_max_mda' hα hdoaMax hjm hjm_α))
      (Or.inr (left_tail_fractional_of_min_mda' hβ hdoaMin hj hj_β))

/-- `OrderStatSLLNCond μ j m` implies beta-quantile integrability of `μ.quantile`. -/
theorem orderStatSLLNCond_integrable_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j m : ℕ} (h : OrderStatSLLNCond μ j m) :
    Integrable μ.quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) := by
  rw [orderStatSLLNCond_def] at h
  rcases h with ⟨hj, hjm, hint⟩ | h1
  · exact integrable_quantile_betaMeasure_of_fractional_moments hj hjm
      (Or.inl hint.pos_part) (Or.inl hint.neg_part)
  · exact theorem1Condition_integrable_quantile h1

/-- `Theorem1Condition μ j m` yields almost-sure convergence of `expectedOrderStatEst j m`. -/
theorem theorem1Condition_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {j m : ℕ} (h : Theorem1Condition μ j m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) := by
  obtain ⟨hj, _⟩ := theorem1Condition_bounds h
  rw [theorem1Condition_def] at h
  rcases h with ⟨α, hα, hdoa, hleft, _, hjm_α⟩ | ⟨β, hβ, hdoa, hright, _, hjm, hj_β⟩ |
      ⟨α, hα, β, hβ, hdoaMax, hdoaMin, _, hj_β, hjm_α⟩
  · exact theorem1_heavyTail_slln_case1 hindep hlaw hα hdoa hleft hj hjm_α
  · exact theorem1_heavyTail_slln_case2 hindep hlaw hβ hdoa hright hj hjm hj_β
  · exact theorem1_heavyTail_slln_case3 hindep hlaw hα hβ hdoaMax hdoaMin hj hj_β hjm_α

/-- `OrderStatSLLNCond μ j m` yields almost-sure convergence of `expectedOrderStatEst j m`. -/
theorem orderStatSLLNCond_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    {j m : ℕ} (h : OrderStatSLLNCond μ j m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (expectedOrderStat μ j m)) := by
  rw [orderStatSLLNCond_def] at h
  rcases h with ⟨hj, hjm, hint⟩ | h1
  · exact proposition3_slln_of_integrable hindep hlaw hint hj hjm
  · exact theorem1Condition_slln hindep hlaw h1

private lemma ae_tendsto_kolmogorovSmirnovDist_empiricalMeasureOfFintype {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) μ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) : Measure ℝ)
        μ)
      atTop (𝓝 0) := by
  let X' : ℕ → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (X k)
  have hX'_ae : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hgc := tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae
    (fun k ↦ (hlaw k).aemeasurable.measurable_mk)
    (fun k ↦ (Measure.map_congr (hX'_ae k).symm).trans (hlaw k).map_eq)
    (fun i j hij ↦ (hindep.indepFun hij).congr (hX'_ae i) (hX'_ae j))
  filter_upwards [hgc, ae_all_iff.mpr hX'_ae] with ω hω heq
  refine hω.congr fun n ↦ ?_
  congr 1
  rw [show (fun k ↦ X' k ω) = (fun k ↦ X k ω) from (funext heq).symm,
    TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range
    (fun k ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X k ω))) _).symm

/-- Almost-sure convergence of the interpolated empirical CDF evaluated at `expectedOrderStatEst`:
if `cdf μ` is continuous and `expectedOrderStatEst j m → expectedOrderStat μ j m` a.s., then
`interpEmpiricalCdf x_{n+1} (expectedOrderStatEst j m x_{n+1}) → expectedOrderStatProb μ j m` a.s.
(`manuscript.tex:685-692`). -/
theorem tendsto_interpEmpiricalCdf_expectedOrderStatEst_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) μ P) {j m : ℕ}
    (hslln : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω))
        atTop (𝓝 (expectedOrderStat μ j m))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        interpEmpiricalCdf (fun i : Fin (n + 1) ↦ X i ω)
          (expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω)))
      atTop (𝓝 (expectedOrderStatProb μ j m)) := by
  filter_upwards [hslln, ae_tendsto_kolmogorovSmirnovDist_empiricalMeasureOfFintype hindep hlaw]
    with ω hω_est hω_ks
  have hcdf_est : Tendsto (fun n : ℕ ↦
      cdf μ (expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω)))
      atTop (𝓝 (expectedOrderStatProb μ j m)) := by
    rw [expectedOrderStatProb_def]
    exact hμ.continuousAt.tendsto.comp hω_est
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      |interpEmpiricalCdf (fun i : Fin (n + 1) ↦ X i ω)
          (expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω)) -
        expectedOrderStatProb μ j m|) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ +
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) :
            Measure ℝ)
          μ +
        |cdf μ (expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω)) -
          expectedOrderStatProb μ j m|)
      (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) ?_
    · set x : Fin (n + 1) → ℝ := fun i ↦ X i ω
      set t : ℝ := expectedOrderStatEst j m x
      have h1 : |interpEmpiricalCdf x t - empiricalCdfOfFintype x t| ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        abs_interpEmpiricalCdf_sub_empiricalCdfOfFintype_le x t
      have h2 : |empiricalCdfOfFintype x t - cdf μ t| ≤
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) μ := by
        rw [empiricalCdfOfFintype_def]
        exact abs_cdf_sub_le_kolmogorovSmirnovDist _ μ t
      have h3 : |interpEmpiricalCdf x t - expectedOrderStatProb μ j m| ≤
          |interpEmpiricalCdf x t - empiricalCdfOfFintype x t| +
            |empiricalCdfOfFintype x t - cdf μ t| +
            |cdf μ t - expectedOrderStatProb μ j m| := by
        have ha := abs_sub_le (interpEmpiricalCdf x t) (empiricalCdfOfFintype x t) (cdf μ t)
        have hb := abs_sub_le (interpEmpiricalCdf x t) (cdf μ t) (expectedOrderStatProb μ j m)
        linarith
      exact h3.trans (add_le_add_three h1 h2 le_rfl)
    · have hcdf_diff : Tendsto (fun n : ℕ ↦
          |cdf μ (expectedOrderStatEst j m (fun i : Fin (n + 1) ↦ X i ω)) -
            expectedOrderStatProb μ j m|) atTop (𝓝 0) := by
        simpa using (hcdf_est.sub_const (expectedOrderStatProb μ j m)).abs
      simpa using (hinv.add hω_ks).add hcdf_diff
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff_zero)

end SLLNConditions

/-! ### 2. Convergence of Test Statistics and Null Critical Values -/

section TestStatAndCritValConvergence

/-- Almost-sure convergence of `testStatConstrainedPlus` to `popStatConstrainedPlus`. -/
theorem tendsto_testStatConstrainedPlus_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) (G : Measure ℝ) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) F P) (hcond : ∀ k : Fin ℓ, OrderStatSLLNCond F (idx k) m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        testStatConstrainedPlus G m idx p (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (popStatConstrainedPlus G F m idx p)) := by
  have hcomp : ∀ k : Fin ℓ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      interpEmpiricalCdf (fun i : Fin (n + 1) ↦ X i ω)
        (expectedOrderStatEst (idx k) m (fun i : Fin (n + 1) ↦ X i ω)))
      atTop (𝓝 (expectedOrderStatProb F (idx k) m)) := fun k ↦
    tendsto_interpEmpiricalCdf_expectedOrderStatEst_ae hF hindep hlaw
      (orderStatSLLNCond_slln hindep hlaw (hcond k))
  filter_upwards [ae_all_iff.mpr hcomp] with ω hω
  rw [popStatConstrainedPlus_def]
  simp_rw [testStatConstrainedPlus_def]
  refine (continuous_vecLpNorm p hp ℓ).continuousAt.tendsto.comp ?_
  refine tendsto_pi_nhds.mpr fun k ↦ ?_
  exact continuous_posPart.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hω k))

/-- Almost-sure convergence of `testStatConstrainedMinus` to `popStatConstrainedMinus`. -/
theorem tendsto_testStatConstrainedMinus_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) (G : Measure ℝ) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) F P) (hcond : ∀ k : Fin ℓ, OrderStatSLLNCond F (idx k) m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        testStatConstrainedMinus G m idx p (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (popStatConstrainedMinus G F m idx p)) := by
  have hcomp : ∀ k : Fin ℓ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      interpEmpiricalCdf (fun i : Fin (n + 1) ↦ X i ω)
        (expectedOrderStatEst (idx k) m (fun i : Fin (n + 1) ↦ X i ω)))
      atTop (𝓝 (expectedOrderStatProb F (idx k) m)) := fun k ↦
    tendsto_interpEmpiricalCdf_expectedOrderStatEst_ae hF hindep hlaw
      (orderStatSLLNCond_slln hindep hlaw (hcond k))
  filter_upwards [ae_all_iff.mpr hcomp] with ω hω
  rw [popStatConstrainedMinus_def]
  simp_rw [testStatConstrainedMinus_def]
  refine (continuous_vecLpNorm p hp ℓ).continuousAt.tendsto.comp ?_
  refine tendsto_pi_nhds.mpr fun k ↦ ?_
  exact continuous_negPart.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hω k))

private lemma hasLaw_prefix_infinitePi (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    HasLaw (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω (i : ℕ)) (Measure.pi fun _ : Fin n ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω k) μ (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    fun k ↦ HasLaw.mk (measurable_pi_apply k).aemeasurable (Measure.infinitePi_map_eval _ k)
  exact (hind.precomp Fin.val_injective).hasLaw_pi fun i ↦ hlaw i

private lemma map_infinitePi_eq_sampleTestLawPlus (F G : Measure ℝ) [IsProbabilityMeasure F]
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ F).map
        (fun ω : ℕ → ℝ ↦ testStatConstrainedPlus G m idx p (fun i : Fin n ↦ ω i)) =
      sampleTestLawPlus F G m idx p n := by
  have hpi := hasLaw_prefix_infinitePi F n
  have hstat := measurable_testStatConstrainedPlus G m idx hp n
  rw [sampleTestLawPlus_def, ← hpi.map_eq,
    AEMeasurable.map_map_of_aemeasurable hstat.aemeasurable hpi.aemeasurable]
  rfl

private lemma map_infinitePi_eq_sampleTestLawMinus (F G : Measure ℝ) [IsProbabilityMeasure F]
    (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ F).map
        (fun ω : ℕ → ℝ ↦ testStatConstrainedMinus G m idx p (fun i : Fin n ↦ ω i)) =
      sampleTestLawMinus F G m idx p n := by
  have hpi := hasLaw_prefix_infinitePi F n
  have hstat := measurable_testStatConstrainedMinus G m idx hp n
  rw [sampleTestLawMinus_def, ← hpi.map_eq,
    AEMeasurable.map_map_of_aemeasurable hstat.aemeasurable hpi.aemeasurable]
  rfl

/-- Under `G`, the critical values `critValPlus G m idx p n α` converge to `0` as `n → ∞`
(`manuscript.tex:694-696`). -/
theorem tendsto_critValPlus_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : Continuous (cdf G)) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hcond : ∀ k : Fin ℓ, OrderStatSLLNCond G (idx k) m) :
    Tendsto (fun n : ℕ ↦ critValPlus G m idx p n α) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let P := Measure.infinitePi fun _ : ℕ ↦ G
  let T : ℕ → (ℕ → ℝ) → ℝ :=
    fun n ω ↦ testStatConstrainedPlus G m idx p (fun i : Fin (n + 1) ↦ ω i)
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    (measurable_testStatConstrainedPlus G m idx hp (n + 1)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ))
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ G)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω k) G P :=
    fun k ↦ HasLaw.mk (measurable_pi_apply k).aemeasurable (Measure.infinitePi_map_eval _ k)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop (𝓝 0) := by
    have h := tendsto_testStatConstrainedPlus_ae hG G m idx hp hind hlaw hcond
    rwa [popStatConstrainedPlus_self G m idx hp] at h
  have hmeas_conv := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hT_meas n).aestronglyMeasurable) hae
  have hprob := (tendstoInMeasure_iff_measureReal_norm.mp hmeas_conv) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hprob.eventually (Iio_mem_nhds hα0))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  have hset : P.real {ω | ε / 2 ≤ ‖T n ω - 0‖} =
      (sampleTestLawPlus G G m idx p (n + 1)).real (Set.Ici (ε / 2)) := by
    have heq : {ω | ε / 2 ≤ ‖T n ω - 0‖} = T n ⁻¹' Set.Ici (ε / 2) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sub_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (testStatConstrainedPlus_nonneg _ _ _ _ _)]
    rw [heq, ← map_infinitePi_eq_sampleTestLawPlus G G m idx hp (n + 1),
      map_measureReal_apply (hT_meas n) measurableSet_Ici]
  rw [hset] at hlt
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hioi : (sampleTestLawPlus G G m idx p (n + 1)).real (Set.Ioi (ε / 2)) ≤
      (sampleTestLawPlus G G m idx p (n + 1)).real (Set.Ici (ε / 2)) :=
    measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)
  have hcdf : 1 - α ≤ cdf (sampleTestLawPlus G G m idx p (n + 1)) (ε / 2) := by
    rw [← sub_sub_cancel 1 (cdf (sampleTestLawPlus G G m idx p (n + 1)) (ε / 2)),
      ← Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  have hle : critValPlus G m idx p (n + 1) α ≤ ε / 2 := by
    rw [critValPlus_def, Measure.quantile_le_iff _ (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
    exact hcdf
  have hnn : 0 ≤ critValPlus G m idx p (n + 1) α := critValPlus_nonneg G m idx hp (n + 1) hα1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Under `G`, the critical values `critValMinus G m idx p n α` converge to `0` as `n → ∞`. -/
theorem tendsto_critValMinus_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : Continuous (cdf G)) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hcond : ∀ k : Fin ℓ, OrderStatSLLNCond G (idx k) m) :
    Tendsto (fun n : ℕ ↦ critValMinus G m idx p n α) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let P := Measure.infinitePi fun _ : ℕ ↦ G
  let T : ℕ → (ℕ → ℝ) → ℝ :=
    fun n ω ↦ testStatConstrainedMinus G m idx p (fun i : Fin (n + 1) ↦ ω i)
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    (measurable_testStatConstrainedMinus G m idx hp (n + 1)).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ))
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ G)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω k) G P :=
    fun k ↦ HasLaw.mk (measurable_pi_apply k).aemeasurable (Measure.infinitePi_map_eval _ k)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop (𝓝 0) := by
    have h := tendsto_testStatConstrainedMinus_ae hG G m idx hp hind hlaw hcond
    rwa [popStatConstrainedMinus_self G m idx hp] at h
  have hmeas_conv := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hT_meas n).aestronglyMeasurable) hae
  have hprob := (tendstoInMeasure_iff_measureReal_norm.mp hmeas_conv) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hprob.eventually (Iio_mem_nhds hα0))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  have hset : P.real {ω | ε / 2 ≤ ‖T n ω - 0‖} =
      (sampleTestLawMinus G G m idx p (n + 1)).real (Set.Ici (ε / 2)) := by
    have heq : {ω | ε / 2 ≤ ‖T n ω - 0‖} = T n ⁻¹' Set.Ici (ε / 2) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sub_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (testStatConstrainedMinus_nonneg _ _ _ _ _)]
    rw [heq, ← map_infinitePi_eq_sampleTestLawMinus G G m idx hp (n + 1),
      map_measureReal_apply (hT_meas n) measurableSet_Ici]
  rw [hset] at hlt
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hioi : (sampleTestLawMinus G G m idx p (n + 1)).real (Set.Ioi (ε / 2)) ≤
      (sampleTestLawMinus G G m idx p (n + 1)).real (Set.Ici (ε / 2)) :=
    measureReal_mono Set.Ioi_subset_Ici_self (measure_ne_top _ _)
  have hcdf : 1 - α ≤ cdf (sampleTestLawMinus G G m idx p (n + 1)) (ε / 2) := by
    rw [← sub_sub_cancel 1 (cdf (sampleTestLawMinus G G m idx p (n + 1)) (ε / 2)),
      ← Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  have hle : critValMinus G m idx p (n + 1) α ≤ ε / 2 := by
    rw [critValMinus_def, Measure.quantile_le_iff _ (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
    exact hcdf
  have hnn : 0 ≤ critValMinus G m idx p (n + 1) α := critValMinus_nonneg G m idx hp (n + 1) hα1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Unconstrained critical values `critValPlus` converge to `0` under finite-mean `G`. -/
theorem tendsto_critValPlus_unconstrained_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : Continuous (cdf G)) (hGint : Integrable id G) (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α) atTop (𝓝 0) :=
  tendsto_critValPlus_zero hG m _ hp hα0 hα1 fun k ↦ by
    rw [orderStatSLLNCond_def]
    exact Or.inl ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt, hGint⟩

/-- Unconstrained critical values `critValMinus` converge to `0` under finite-mean `G`. -/
theorem tendsto_critValMinus_unconstrained_zero {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : Continuous (cdf G)) (hGint : Integrable id G) (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α) atTop (𝓝 0) :=
  tendsto_critValMinus_zero hG m _ hp hα0 hα1 fun k ↦ by
    rw [orderStatSLLNCond_def]
    exact Or.inl ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt, hGint⟩

end TestStatAndCritValConvergence

/-! ### 3. Population Separation and Consistency (Propositions 5 and 6) -/

section Consistency

/-- Under `altPlusHypothesis F G`, any nonempty constrained index selection with finite expected
order statistics at some coordinate gives strictly positive `popStatConstrainedPlus`. -/
theorem popStatConstrainedPlus_pos_of_altPlus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altPlusHypothesis F G) (m : ℕ) {ℓ : ℕ}
    (idx : Fin ℓ → ℕ) (k₀ : Fin ℓ) (hk₀ : 1 ≤ idx k₀ ∧ idx k₀ ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (idx k₀ : ℝ) ((m : ℝ) - (idx k₀ : ℝ) + 1)))
    (hGint : Integrable G.quantile (betaMeasure (idx k₀ : ℝ) ((m : ℝ) - (idx k₀ : ℝ) + 1)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 < popStatConstrainedPlus G F m idx p := by
  have hlt := expectedOrderStatProb_lt_of_altPlusHypothesis hF hG hk₀.1 hk₀.2 hFint hGint halt
  rw [popStatConstrainedPlus_def]
  exact vecLpNorm_pos_of_pos hp (k := k₀) (posPart_pos_iff.mpr (sub_pos.mpr hlt))

/-- Under `altMinusHypothesis F G`, any nonempty constrained index selection with finite expected
order statistics at some coordinate gives strictly positive `popStatConstrainedMinus`. -/
theorem popStatConstrainedMinus_pos_of_altMinus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altMinusHypothesis F G) (m : ℕ) {ℓ : ℕ}
    (idx : Fin ℓ → ℕ) (k₀ : Fin ℓ) (hk₀ : 1 ≤ idx k₀ ∧ idx k₀ ≤ m)
    (hFint : Integrable F.quantile (betaMeasure (idx k₀ : ℝ) ((m : ℝ) - (idx k₀ : ℝ) + 1)))
    (hGint : Integrable G.quantile (betaMeasure (idx k₀ : ℝ) ((m : ℝ) - (idx k₀ : ℝ) + 1)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 < popStatConstrainedMinus G F m idx p := by
  have hlt := expectedOrderStatProb_lt_of_altMinusHypothesis hF hG hk₀.1 hk₀.2 hFint hGint halt
  rw [popStatConstrainedMinus_def]
  exact vecLpNorm_pos_of_pos hp (k := k₀) (negPart_pos_iff.mpr (sub_neg.mpr hlt))

private lemma tendsto_prob_ge_critVal_one_of_tendsto_ae {F : Measure ℝ} [IsProbabilityMeasure F]
    {T : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hT_meas : ∀ n, Measurable (T n))
    {c : ℕ → ℝ} (hc_zero : Tendsto c atTop (𝓝 0)) {d : ℝ} (hd : 0 < d)
    (hT_ae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ F),
      Tendsto (fun n : ℕ ↦ T (n + 1) (fun i : Fin (n + 1) ↦ ω i)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin n ↦ F).map (T n)).real (Set.Ici (c n)))
      atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let P := Measure.infinitePi fun _ : ℕ ↦ F
  let S : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ T (n + 1) (fun i : Fin (n + 1) ↦ ω i)
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    (hT_meas (n + 1)).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ))
  have hmeas_conv := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hS_meas n).aestronglyMeasurable) hT_ae
  have hprob := (tendstoInMeasure_iff_measureReal_norm.mp hmeas_conv) (d / 2) (half_pos hd)
  have hc_ev : ∀ᶠ n in atTop, c (n + 1) ≤ d / 2 :=
    ((hc_zero.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds (half_pos hd))).mono
      fun _ h ↦ h.le
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      1 - ((Measure.pi fun _ : Fin (n + 1) ↦ F).map (T (n + 1))).real (Set.Ici (c (n + 1))))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hprob
    · have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin (n + 1) ↦ F).map (T (n + 1))) :=
        (Measure.isProbabilityMeasure_map_iff (hT_meas (n + 1)).aemeasurable).mpr inferInstance
      exact sub_nonneg.mpr measureReal_le_one
    · filter_upwards [hc_ev] with n hcn
      have hmap : P.map (S n) = (Measure.pi fun _ : Fin (n + 1) ↦ F).map (T (n + 1)) := by
        have hpi := hasLaw_prefix_infinitePi F (n + 1)
        rw [← hpi.map_eq,
          AEMeasurable.map_map_of_aemeasurable (hT_meas (n + 1)).aemeasurable hpi.aemeasurable]
        rfl
      rw [← hmap, map_measureReal_apply (hS_meas n) measurableSet_Ici,
        ← probReal_compl_eq_one_sub ((hS_meas n) measurableSet_Ici)]
      refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le] at hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
      have hlt : S n ω < d / 2 := hω.trans_le hcn
      linarith [le_abs_self (d - S n ω), abs_sub_comm (S n ω) d]
  have hsum : Tendsto (fun n : ℕ ↦
      1 - (1 - ((Measure.pi fun _ : Fin (n + 1) ↦ F).map (T (n + 1))).real (Set.Ici (c (n + 1)))))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdiff_zero
  simpa using hsum

private lemma prob_iid_seq_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) F P)
    {n : ℕ} {T : (Fin n → ℝ) → ℝ} (hT : Measurable T) (c : ℝ) :
    P.real {ω | c ≤ T (fun i : Fin n ↦ X i ω)} =
      ((Measure.pi fun _ : Fin n ↦ F).map T).real (Set.Ici c) := by
  have hpi := (hindep.precomp Fin.val_injective).hasLaw_pi (fun i : Fin n ↦ hlaw i)
  have hcomp_ae : AEMeasurable (fun ω : Ω ↦ T (fun i : Fin n ↦ X i ω)) P :=
    hT.comp_aemeasurable hpi.aemeasurable
  have hmap : P.map (fun ω : Ω ↦ T (fun i : Fin n ↦ X i ω)) =
      (Measure.pi fun _ : Fin n ↦ F).map T := by
    rw [← hpi.map_eq, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hpi.aemeasurable]
    rfl
  rw [← hmap, map_measureReal_apply_of_aemeasurable hcomp_ae measurableSet_Ici]
  rfl

/-- General constrained `Plus` consistency under `OrderStatSLLNCond` on both `F` and `G`
(allows mixing finite mean on `F` with heavy tails on `G`, and vice versa). -/
theorem proposition6_consistency_plus_of_sllnCond {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altPlusHypothesis F G) (m : ℕ) {ℓ : ℕ} [NeZero ℓ]
    (idx : Fin ℓ → ℕ) (hFcond : ∀ k : Fin ℓ, OrderStatSLLNCond F (idx k) m)
    (hGcond : ∀ k : Fin ℓ, OrderStatSLLNCond G (idx k) m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)))
      atTop (𝓝 1) := by
  have hd : 0 < popStatConstrainedPlus G F m idx p :=
    popStatConstrainedPlus_pos_of_altPlus hF hG halt m idx 0
      (orderStatSLLNCond_bounds (hFcond 0))
      (orderStatSLLNCond_integrable_quantile (hFcond 0))
      (orderStatSLLNCond_integrable_quantile (hGcond 0)) hp
  let P := Measure.infinitePi fun _ : ℕ ↦ F
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ F)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω k) F P :=
    fun k ↦ HasLaw.mk (measurable_pi_apply k).aemeasurable (Measure.infinitePi_map_eval _ k)
  have hT_ae := tendsto_testStatConstrainedPlus_ae hF G m idx hp hind hlaw hFcond
  have hc_zero := tendsto_critValPlus_zero hG m idx hp hα0 hα1 hGcond
  simpa only [sampleTestLawPlus_def] using tendsto_prob_ge_critVal_one_of_tendsto_ae
    (measurable_testStatConstrainedPlus G m idx hp) hc_zero hd hT_ae

/-- General constrained `Minus` consistency under `OrderStatSLLNCond` on both `F` and `G`. -/
theorem proposition6_consistency_minus_of_sllnCond {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altMinusHypothesis F G) (m : ℕ) {ℓ : ℕ} [NeZero ℓ]
    (idx : Fin ℓ → ℕ) (hFcond : ∀ k : Fin ℓ, OrderStatSLLNCond F (idx k) m)
    (hGcond : ∀ k : Fin ℓ, OrderStatSLLNCond G (idx k) m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)))
      atTop (𝓝 1) := by
  have hd : 0 < popStatConstrainedMinus G F m idx p :=
    popStatConstrainedMinus_pos_of_altMinus hF hG halt m idx 0
      (orderStatSLLNCond_bounds (hFcond 0))
      (orderStatSLLNCond_integrable_quantile (hFcond 0))
      (orderStatSLLNCond_integrable_quantile (hGcond 0)) hp
  let P := Measure.infinitePi fun _ : ℕ ↦ F
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ F)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω k) F P :=
    fun k ↦ HasLaw.mk (measurable_pi_apply k).aemeasurable (Measure.infinitePi_map_eval _ k)
  have hT_ae := tendsto_testStatConstrainedMinus_ae hF G m idx hp hind hlaw hFcond
  have hc_zero := tendsto_critValMinus_zero hG m idx hp hα0 hα1 hGcond
  simpa only [sampleTestLawMinus_def] using tendsto_prob_ge_critVal_one_of_tendsto_ae
    (measurable_testStatConstrainedMinus G m idx hp) hc_zero hd hT_ae

/-- **Proposition 5 (constrained `Plus`)**: under finite means for `F` and `G` and
`altPlusHypothesis F G`, the rejection probability of $T_{m,\ell,p}^{G+}$ converges to `1`. -/
theorem proposition5_consistency_constrainedPlus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFint : Integrable id F) (hGint : Integrable id G)
    (halt : altPlusHypothesis F G) (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)))
      atTop (𝓝 1) :=
  proposition6_consistency_plus_of_sllnCond hF hG halt m idx
    (fun k ↦ Or.inl ⟨(hj k).1, (hj k).2, hFint⟩)
    (fun k ↦ Or.inl ⟨(hj k).1, (hj k).2, hGint⟩) hp hα0 hα1

/-- **Proposition 5 (constrained `Minus`)**: under finite means for `F` and `G` and
`altMinusHypothesis F G`, the rejection probability of $T_{m,\ell,p}^{G-}$ converges to `1`. -/
theorem proposition5_consistency_constrainedMinus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFint : Integrable id F) (hGint : Integrable id G)
    (halt : altMinusHypothesis F G) (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)))
      atTop (𝓝 1) :=
  proposition6_consistency_minus_of_sllnCond hF hG halt m idx
    (fun k ↦ Or.inl ⟨(hj k).1, (hj k).2, hFint⟩)
    (fun k ↦ Or.inl ⟨(hj k).1, (hj k).2, hGint⟩) hp hα0 hα1

/-- **Proposition 5 (Part 1, unconstrained)**: under finite means for `F` and `G` and
`altPlusHypothesis F G`, for `1 ≤ m`, `1 ≤ p`, `0 < α < 1`,
`P_F(T_{m,p}^{G+} ≥ c_{α,n}^+) → 1`. -/
theorem proposition5_consistency_plus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFint : Integrable id F) (hGint : Integrable id G)
    (halt : altPlusHypothesis F G) {m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin n ↦ F).map (testStatPlus G m p)).real
          (Set.Ici (critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  let _ : NeZero m := ⟨by omega⟩
  simp_rw [map_testStatPlus_eq_sampleTestLawPlus]
  exact proposition5_consistency_constrainedPlus hF hG hFint hGint halt m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp hα0 hα1

/-- **Proposition 5 (Part 2, unconstrained)**: under finite means for `F` and `G` and
`altMinusHypothesis F G`, for `1 ≤ m`, `1 ≤ p`, `0 < α < 1`,
`P_F(T_{m,p}^{G-} ≥ c_{α,n}^-) → 1`. -/
theorem proposition5_consistency_minus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (hFint : Integrable id F) (hGint : Integrable id G)
    (halt : altMinusHypothesis F G) {m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin n ↦ F).map (testStatMinus G m p)).real
          (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  let _ : NeZero m := ⟨by omega⟩
  simp_rw [map_testStatMinus_eq_sampleTestLawMinus]
  exact proposition5_consistency_constrainedMinus hF hG hFint hGint halt m _
    (fun k ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩) hp hα0 hα1

/-- Sequence-level Proposition 5 (`Plus`, unconstrained) for any i.i.d. sequence `X : ℕ → Ω → ℝ`.
-/
theorem proposition5_consistency_plus_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) (hFint : Integrable id F)
    (hGint : Integrable id G) (halt : altPlusHypothesis F G) {m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) F P) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
        critValPlus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α ≤
          testStatPlus G m p (fun i : Fin n ↦ X i ω)})
      atTop (𝓝 1) := by
  refine (proposition5_consistency_plus hF hG hFint hGint halt hm hp hα0 hα1).congr fun n ↦ ?_
  exact (prob_iid_seq_eq_pi hindep hlaw (measurable_testStatPlus G m hp n) _).symm

/-- Sequence-level Proposition 5 (`Minus`, unconstrained) for any i.i.d. sequence `X : ℕ → Ω → ℝ`.
-/
theorem proposition5_consistency_minus_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) (hFint : Integrable id F)
    (hGint : Integrable id G) (halt : altMinusHypothesis F G) {m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) F P) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
        critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α ≤
          testStatMinus G m p (fun i : Fin n ↦ X i ω)})
      atTop (𝓝 1) := by
  refine (proposition5_consistency_minus hF hG hFint hGint halt hm hp hα0 hα1).congr fun n ↦ ?_
  exact (prob_iid_seq_eq_pi hindep hlaw (measurable_testStatMinus G m hp n) _).symm

/-- **Proposition 6 (Part 1)**: if `F` and `G` satisfy the Theorem 1
heavy-tail domain-of-attraction assumptions at `idx k` (`k : Fin ℓ`), `[NeZero ℓ]`, and
`altPlusHypothesis F G`, then `P_F(T_{m,ℓ,p}^{G+} ≥ c_{α,n}^+) → 1`. -/
theorem proposition6_consistency_plus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altPlusHypothesis F G) (m : ℕ) {ℓ : ℕ} [NeZero ℓ]
    (idx : Fin ℓ → ℕ) (hFcond : ∀ k : Fin ℓ, Theorem1Condition F (idx k) m)
    (hGcond : ∀ k : Fin ℓ, Theorem1Condition G (idx k) m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawPlus F G m idx p n).real (Set.Ici (critValPlus G m idx p n α)))
      atTop (𝓝 1) :=
  proposition6_consistency_plus_of_sllnCond hF hG halt m idx
    (fun k ↦ Or.inr (hFcond k)) (fun k ↦ Or.inr (hGcond k)) hp hα0 hα1

/-- **Proposition 6 (Part 2)**: if `F` and `G` satisfy the Theorem 1
heavy-tail domain-of-attraction assumptions at `idx k` (`k : Fin ℓ`), `[NeZero ℓ]`, and
`altMinusHypothesis F G`, then `P_F(T_{m,ℓ,p}^{G-} ≥ c_{α,n}^-) → 1`. -/
theorem proposition6_consistency_minus {F G : Measure ℝ}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Continuous (cdf F))
    (hG : Continuous (cdf G)) (halt : altMinusHypothesis F G) (m : ℕ) {ℓ : ℕ} [NeZero ℓ]
    (idx : Fin ℓ → ℕ) (hFcond : ∀ k : Fin ℓ, Theorem1Condition F (idx k) m)
    (hGcond : ∀ k : Fin ℓ, Theorem1Condition G (idx k) m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawMinus F G m idx p n).real (Set.Ici (critValMinus G m idx p n α)))
      atTop (𝓝 1) :=
  proposition6_consistency_minus_of_sllnCond hF hG halt m idx
    (fun k ↦ Or.inr (hFcond k)) (fun k ↦ Or.inr (hGcond k)) hp hα0 hα1

/-- Sequence-level Proposition 6 (`Plus`) for an arbitrary i.i.d. sequence `X : ℕ → Ω → ℝ`. -/
theorem proposition6_consistency_plus_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) (halt : altPlusHypothesis F G)
    (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hFcond : ∀ k : Fin ℓ, OrderStatSLLNCond F (idx k) m)
    (hGcond : ∀ k : Fin ℓ, OrderStatSLLNCond G (idx k) m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) F P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | critValPlus G m idx p n α ≤
        testStatConstrainedPlus G m idx p (fun i : Fin n ↦ X i ω)})
      atTop (𝓝 1) := by
  refine (proposition6_consistency_plus_of_sllnCond hF hG halt m idx hFcond hGcond hp hα0 hα1).congr
    fun n ↦ ?_
  rw [sampleTestLawPlus_def]
  exact (prob_iid_seq_eq_pi hindep hlaw (measurable_testStatConstrainedPlus G m idx hp n) _).symm

/-- Sequence-level Proposition 6 (`Minus`) for an arbitrary i.i.d. sequence `X : ℕ → Ω → ℝ`. -/
theorem proposition6_consistency_minus_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Continuous (cdf F)) (hG : Continuous (cdf G)) (halt : altMinusHypothesis F G)
    (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hFcond : ∀ k : Fin ℓ, OrderStatSLLNCond F (idx k) m)
    (hGcond : ∀ k : Fin ℓ, OrderStatSLLNCond G (idx k) m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) F P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | critValMinus G m idx p n α ≤
        testStatConstrainedMinus G m idx p (fun i : Fin n ↦ X i ω)})
      atTop (𝓝 1) := by
  refine (proposition6_consistency_minus_of_sllnCond hF hG halt m idx hFcond hGcond
    hp hα0 hα1).congr fun n ↦ ?_
  rw [sampleTestLawMinus_def]
  exact (prob_iid_seq_eq_pi hindep hlaw (measurable_testStatConstrainedMinus G m idx hp n) _).symm

end Consistency

/-! ### 4. Sections 5 and 6 Concrete Parametric Consistency Instantiations -/

section ParametricExamples

private lemma continuous_cdf_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (cdf (weibullMeasure a b)) := by
  let _ := isProbabilityMeasure_weibullMeasure ha hb
  have _ : NullSingletonClass (weibullMeasure a b) := by
    rw [weibullMeasure_def]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_expMeasure_one' : Continuous (cdf (expMeasure 1)) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_neg_expMeasure_one' :
    Continuous (cdf ((expMeasure 1).map Neg.neg)) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass ((expMeasure 1).map Neg.neg) := ⟨fun x ↦ by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton x),
      show (Neg.neg ⁻¹' {x} : Set ℝ) = {-x} by ext y; simp]
    exact measure_singleton (μ := expMeasure 1) (-x)⟩
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_neg_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (cdf ((weibullMeasure a b).map Neg.neg)) := by
  let _ := isProbabilityMeasure_weibullMeasure ha hb
  have _ : NullSingletonClass (weibullMeasure a b) := by
    rw [weibullMeasure_def]; infer_instance
  have _ : NullSingletonClass ((weibullMeasure a b).map Neg.neg) := ⟨fun x ↦ by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton x),
      show (Neg.neg ⁻¹' {x} : Set ℝ) = {-x} by ext y; simp]
    exact measure_singleton (μ := weibullMeasure a b) (-x)⟩
  exact Measure.continuous_cdf_of_noAtoms _

private lemma continuous_cdf_logLogisticMeasure {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    Continuous (cdf (logLogisticMeasure b a)) := by
  let _ := isProbabilityMeasure_logLogisticMeasure hb ha
  have _ : NullSingletonClass (logLogisticMeasure b a) := by
    rw [logLogisticMeasure_eq_withDensity]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms _

private lemma integrable_id_weibullMeasure' (a b : ℝ) :
    Integrable id (weibullMeasure a b) :=
  (integrable_pow_weibullMeasure a b 1).congr (ae_of_all _ fun x ↦ pow_one x)

private lemma integrable_id_expMeasure_one' : Integrable id (expMeasure 1) :=
  (integrable_pow_expMeasure one_pos 1).congr (ae_of_all _ fun x ↦ pow_one x)

private lemma cdf_neg_expMeasure_eq (t : ℝ) :
    cdf ((expMeasure 1).map Neg.neg) t = if t < 0 then Real.exp t else 1 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  change cdf (expMeasure 1).neg t = _
  rw [Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-t)),
    cdf_expMeasure_eq one_pos (-t)]
  by_cases ht : t < 0
  · rw [ite_eq_left (by linarith : 0 ≤ -t), ite_eq_left ht]; ring_nf
  · have ht0 : 0 ≤ t := not_lt.mp ht
    rcases ht0.eq_or_lt with rfl | hpos
    · simp
    · rw [ite_eq_right (by linarith : ¬ (0 ≤ -t)), ite_eq_right ht]; ring

private lemma cdf_neg_weibullMeasure_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    cdf ((weibullMeasure a b).map Neg.neg) t =
      if t < 0 then Real.exp (-((-t / b) ^ a)) else 1 := by
  let _ := isProbabilityMeasure_weibullMeasure ha hb
  have _ : NullSingletonClass (weibullMeasure a b) := by
    rw [weibullMeasure_def]; infer_instance
  change cdf (weibullMeasure a b).neg t = _
  rw [Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-t)),
    cdf_weibullMeasure_eq ha hb (-t)]
  by_cases ht : t < 0
  · rw [ite_eq_right (by linarith : ¬ (-t ≤ 0)), ite_eq_left ht]; ring
  · rw [ite_eq_left (by linarith : -t ≤ 0), ite_eq_right ht, sub_zero]

private lemma openSupportIoo_neg_expMeasure_eq :
    openSupportIoo ((expMeasure 1).map Neg.neg) = Set.Iio (0 : ℝ) := by
  ext t
  rw [mem_openSupportIoo_iff, Set.mem_Iio, cdf_neg_expMeasure_eq]
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    exact ⟨fun _ ↦ ht, fun _ ↦ ⟨Real.exp_pos t, Real.exp_lt_one_iff.mpr ht⟩⟩
  · simp [ht]

private lemma openSupportIoo_neg_weibullMeasure_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    openSupportIoo ((weibullMeasure a b).map Neg.neg) = Set.Iio (0 : ℝ) := by
  ext t
  rw [mem_openSupportIoo_iff, Set.mem_Iio, cdf_neg_weibullMeasure_eq ha hb]
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    have hneg : -((-t / b) ^ a) < 0 :=
      neg_lt_zero.mpr (Real.rpow_pos_of_pos (div_pos (neg_pos.mpr ht) hb) a)
    exact ⟨fun _ ↦ ht, fun _ ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg⟩⟩
  · simp [ht]

private lemma strictMonoOn_cdf_neg_expMeasure' :
    StrictMonoOn (cdf ((expMeasure 1).map Neg.neg))
      (openSupportIoo ((expMeasure 1).map Neg.neg)) := by
  rw [openSupportIoo_neg_expMeasure_eq]
  intro x hx y hy hxy
  rw [cdf_neg_expMeasure_eq, cdf_neg_expMeasure_eq,
    ite_eq_left (Set.mem_Iio.mp hx), ite_eq_left (Set.mem_Iio.mp hy)]
  exact Real.exp_lt_exp.mpr hxy

private lemma quantile_neg_exp_cdf_neg_weibull {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x < 0) :
    ((expMeasure 1).map Neg.neg).quantile (cdf ((weibullMeasure a b).map Neg.neg) x) =
      -((b⁻¹) ^ a * (-x) ^ a) := by
  have hx_supp : x ∈ openSupportIoo ((weibullMeasure a b).map Neg.neg) := by
    rw [openSupportIoo_neg_weibullMeasure_eq ha hb]; exact hx
  have hcdf_eq : cdf ((expMeasure 1).map Neg.neg) (-((b⁻¹) ^ a * (-x) ^ a)) =
      cdf ((weibullMeasure a b).map Neg.neg) x := by
    have hpow_pos : 0 < (b⁻¹) ^ a * (-x) ^ a :=
      mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hb) a) (Real.rpow_pos_of_pos (neg_pos.mpr hx) a)
    rw [cdf_neg_expMeasure_eq, cdf_neg_weibullMeasure_eq ha hb,
      ite_eq_left (neg_lt_zero.mpr hpow_pos), ite_eq_left hx, div_eq_mul_inv,
      Real.mul_rpow (neg_pos.mpr hx).le (inv_pos.mpr hb).le]
    ring_nf
  have hmono : StrictMonoOn (cdf ((expMeasure 1).map Neg.neg))
      (cdf ((expMeasure 1).map Neg.neg) ⁻¹' Set.Ioo 0 1) := by
    rw [← openSupportIoo_eq_preimage_Ioo]
    exact strictMonoOn_cdf_neg_expMeasure'
  rw [mem_openSupportIoo_iff] at hx_supp
  exact Measure.quantile_eq_of_cdf_eq _ hmono hcdf_eq hx_supp

private lemma altMinusHypothesis_negWeibull {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    altMinusHypothesis ((weibullMeasure a b).map Neg.neg) ((expMeasure 1).map Neg.neg) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let W_neg := (weibullMeasure a b).map Neg.neg
  let E_neg := (expMeasure 1).map Neg.neg
  let _ : IsProbabilityMeasure (weibullMeasure a b) := isProbabilityMeasure_weibullMeasure ha0 hb
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure W_neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure E_neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hWcont := continuous_cdf_neg_weibullMeasure ha0 hb
  have hEcont := continuous_cdf_neg_expMeasure_one'
  have hconc : ConcaveOn ℝ (openSupportIoo W_neg) (fun x ↦ E_neg.quantile (cdf W_neg x)) := by
    rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb]
    have hneg_conv : ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun x ↦ (b⁻¹) ^ a * (-x) ^ a) := by
      refine ⟨convex_Iio 0, fun x hx y hy c d hc hd hcd ↦ ?_⟩
      have hx0 : 0 ≤ -x := (neg_pos.mpr hx).le
      have hy0 : 0 ≤ -y := (neg_pos.mpr hy).le
      have hc0 := (convexOn_rpow ha.le).2 hx0 hy0 hc hd hcd
      have harg : c • -x + d • -y = -(c • x + d • y) := by
        simp only [smul_eq_mul]; ring
      rw [harg] at hc0
      simp only [smul_eq_mul] at hc0 ⊢
      have hbpow : 0 ≤ (b⁻¹) ^ a := Real.rpow_nonneg (inv_pos.mpr hb).le a
      nlinarith
    have hconc_base : ConcaveOn ℝ (Set.Iio (0 : ℝ)) (fun x ↦ -((b⁻¹) ^ a * (-x) ^ a)) :=
      hneg_conv.neg
    exact hconc_base.congr fun x hx ↦ (quantile_neg_exp_cdf_neg_weibull ha0 hb hx).symm
  have hle : ConvexTransformLe E_neg W_neg :=
    (convexTransformLe_iff_concaveOn_quantile_comp_cdf hEcont hWcont).mpr hconc
  have hnot_aff : ¬ SamePosAffineType W_neg E_neg := by
    intro haff
    have haff' :=
      (nullHypothesis_iff_exists_affine hWcont hEcont strictMonoOn_cdf_neg_expMeasure').mp
        (nullHypothesis_iff.mpr haff)
    obtain ⟨s, c, hsc⟩ := haff'
    have h1 := hsc (-b) (by
      rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb, Set.mem_Iio]
      exact neg_lt_zero.mpr hb)
    have h2 := hsc (-2 * b) (by
      rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb, Set.mem_Iio]
      nlinarith)
    have h3 := hsc (-(3 / 2 : ℝ) * b) (by
      rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb, Set.mem_Iio]
      nlinarith)
    rw [quantile_neg_exp_cdf_neg_weibull ha0 hb (neg_lt_zero.mpr hb)] at h1
    rw [quantile_neg_exp_cdf_neg_weibull ha0 hb (by nlinarith)] at h2
    rw [quantile_neg_exp_cdf_neg_weibull ha0 hb (by nlinarith)] at h3
    have hpow1 : (b⁻¹) ^ a * (- -b) ^ a = 1 := by
      rw [neg_neg, ← Real.mul_rpow (inv_pos.mpr hb).le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow]
    have hpow2 : (b⁻¹) ^ a * (-(-2 * b)) ^ a = (2 : ℝ) ^ a := by
      rw [show -(-2 * b) = 2 * b by ring, Real.mul_rpow (by norm_num) hb.le,
        ← mul_assoc, mul_comm ((b⁻¹) ^ a), mul_assoc,
        ← Real.mul_rpow (inv_pos.mpr hb).le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow, mul_one]
    have hpow3 : (b⁻¹) ^ a * (-(-(3 / 2 : ℝ) * b)) ^ a = (3 / 2 : ℝ) ^ a := by
      rw [show -(-(3 / 2 : ℝ) * b) = (3 / 2) * b by ring, Real.mul_rpow (by norm_num) hb.le,
        ← mul_assoc, mul_comm ((b⁻¹) ^ a), mul_assoc,
        ← Real.mul_rpow (inv_pos.mpr hb).le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow, mul_one]
    rw [hpow1] at h1
    rw [hpow2] at h2
    rw [hpow3] at h3
    have hstrict := (strictConvexOn_rpow ha).2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at hstrict
    have hmid : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 2 = 3 / 2 := by norm_num
    rw [hmid] at hstrict
    linarith
  exact altMinusHypothesis_iff.mpr ⟨hle, hnot_aff⟩

private lemma altPlusHypothesis_negWeibull {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    altPlusHypothesis ((weibullMeasure a b).map Neg.neg) ((expMeasure 1).map Neg.neg) := by
  let W_neg := (weibullMeasure a b).map Neg.neg
  let E_neg := (expMeasure 1).map Neg.neg
  let _ : IsProbabilityMeasure (weibullMeasure a b) := isProbabilityMeasure_weibullMeasure ha0 hb
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure W_neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure E_neg :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hWcont := continuous_cdf_neg_weibullMeasure ha0 hb
  have hEcont := continuous_cdf_neg_expMeasure_one'
  have hconv : ConvexOn ℝ (openSupportIoo W_neg) (fun x ↦ E_neg.quantile (cdf W_neg x)) := by
    rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb]
    have hneg_conc : ConcaveOn ℝ (Set.Iio (0 : ℝ)) (fun x ↦ (b⁻¹) ^ a * (-x) ^ a) := by
      refine ⟨convex_Iio 0, fun x hx y hy c d hc hd hcd ↦ ?_⟩
      have hx0 : 0 ≤ -x := (neg_pos.mpr hx).le
      have hy0 : 0 ≤ -y := (neg_pos.mpr hy).le
      have hc0 := (Real.concaveOn_rpow ha0.le ha1.le).2 hx0 hy0 hc hd hcd
      have harg : c • -x + d • -y = -(c • x + d • y) := by
        simp only [smul_eq_mul]; ring
      rw [harg] at hc0
      simp only [smul_eq_mul] at hc0 ⊢
      have hbpow : 0 ≤ (b⁻¹) ^ a := Real.rpow_nonneg (inv_pos.mpr hb).le a
      nlinarith
    have hconv_base : ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun x ↦ -((b⁻¹) ^ a * (-x) ^ a)) :=
      hneg_conc.neg
    exact hconv_base.congr fun x hx ↦ (quantile_neg_exp_cdf_neg_weibull ha0 hb hx).symm
  have hle : ConvexTransformLe W_neg E_neg := convexTransformLe_iff.mpr hconv
  have hnot_aff : ¬ SamePosAffineType W_neg E_neg := by
    intro haff
    have haff' :=
      (nullHypothesis_iff_exists_affine hWcont hEcont strictMonoOn_cdf_neg_expMeasure').mp
        (nullHypothesis_iff.mpr haff)
    obtain ⟨s, c, hsc⟩ := haff'
    have h1 := hsc (-b) (by
      rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb, Set.mem_Iio]
      exact neg_lt_zero.mpr hb)
    have h2 := hsc (-2 * b) (by
      rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb, Set.mem_Iio]
      nlinarith)
    have h3 := hsc (-(3 / 2 : ℝ) * b) (by
      rw [openSupportIoo_neg_weibullMeasure_eq ha0 hb, Set.mem_Iio]
      nlinarith)
    rw [quantile_neg_exp_cdf_neg_weibull ha0 hb (neg_lt_zero.mpr hb)] at h1
    rw [quantile_neg_exp_cdf_neg_weibull ha0 hb (by nlinarith)] at h2
    rw [quantile_neg_exp_cdf_neg_weibull ha0 hb (by nlinarith)] at h3
    have hpow1 : (b⁻¹) ^ a * (- -b) ^ a = 1 := by
      rw [neg_neg, ← Real.mul_rpow (inv_pos.mpr hb).le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow]
    have hpow2 : (b⁻¹) ^ a * (-(-2 * b)) ^ a = (2 : ℝ) ^ a := by
      rw [show -(-2 * b) = 2 * b by ring, Real.mul_rpow (by norm_num) hb.le,
        ← mul_assoc, mul_comm ((b⁻¹) ^ a), mul_assoc,
        ← Real.mul_rpow (inv_pos.mpr hb).le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow, mul_one]
    have hpow3 : (b⁻¹) ^ a * (-(-(3 / 2 : ℝ) * b)) ^ a = (3 / 2 : ℝ) ^ a := by
      rw [show -(-(3 / 2 : ℝ) * b) = (3 / 2) * b by ring, Real.mul_rpow (by norm_num) hb.le,
        ← mul_assoc, mul_comm ((b⁻¹) ^ a), mul_assoc,
        ← Real.mul_rpow (inv_pos.mpr hb).le hb.le, inv_mul_cancel₀ hb.ne', Real.one_rpow, mul_one]
    rw [hpow1] at h1
    rw [hpow2] at h2
    rw [hpow3] at h3
    have hstrict := (Real.strictConcaveOn_rpow ha0 ha1).2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at hstrict
    have hmid : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 2 = 3 / 2 := by norm_num
    rw [hmid] at hstrict
    linarith
  exact altPlusHypothesis_iff.mpr ⟨hle, hnot_aff⟩

/-- **Section 5 (IHR Weibull consistency)**: for `weibullMeasure a b` with `1 < a`, `0 < b`
against `expMeasure 1`, the unconstrained upper test $T_{m,p}^{\mathcal{E}+}$ is consistent. -/
theorem consistency_weibull_ihr_plus {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin n ↦ weibullMeasure a b).map
            (testStatPlus (expMeasure 1) m p)).real
          (Set.Ici (critValPlus (expMeasure 1) m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let _ := isProbabilityMeasure_weibullMeasure ha0 hb
  let _ := isProbabilityMeasure_expMeasure one_pos
  have halt : altPlusHypothesis (weibullMeasure a b) (expMeasure 1) := by
    have hexp : expMeasure (1 : ℝ) = weibullMeasure 1 1 := by
      rw [weibullMeasure_one_eq_expMeasure, inv_one]
    rw [altPlusHypothesis_iff, hexp]
    exact ⟨convexTransformLe_weibullMeasure one_pos ha.le hb one_pos,
      not_samePosAffineType_weibullMeasure_of_lt one_pos ha hb one_pos⟩
  exact proposition5_consistency_plus (continuous_cdf_weibullMeasure ha0 hb)
    continuous_cdf_expMeasure_one' (integrable_id_weibullMeasure' a b)
    integrable_id_expMeasure_one' halt hm hp hα0 hα1

/-- **Section 5 (DHR Weibull consistency)**: for `weibullMeasure a b` with `0 < a < 1`, `0 < b`
against `expMeasure 1`, the unconstrained lower test $T_{m,p}^{\mathcal{E}-}$ is consistent. -/
theorem consistency_weibull_dhr_minus {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    {m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin n ↦ weibullMeasure a b).map
            (testStatMinus (expMeasure 1) m p)).real
          (Set.Ici (critValMinus (expMeasure 1) m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  let _ := isProbabilityMeasure_weibullMeasure ha0 hb
  let _ := isProbabilityMeasure_expMeasure one_pos
  have halt : altMinusHypothesis (weibullMeasure a b) (expMeasure 1) := by
    have hexp : expMeasure (1 : ℝ) = weibullMeasure 1 1 := by
      rw [weibullMeasure_one_eq_expMeasure, inv_one]
    rw [altMinusHypothesis_iff, hexp]
    exact ⟨convexTransformLe_weibullMeasure ha0 ha1.le one_pos hb,
      fun h ↦ not_samePosAffineType_weibullMeasure_of_lt ha0 ha1 one_pos hb h.symm⟩
  exact proposition5_consistency_minus (continuous_cdf_weibullMeasure ha0 hb)
    continuous_cdf_expMeasure_one' (integrable_id_weibullMeasure' a b)
    integrable_id_expMeasure_one' halt hm hp hα0 hα1

/-- **Section 5 (DRHR negative-Weibull consistency)**: for `(weibullMeasure a b).map Neg.neg` with
`1 < a`, `0 < b` against `(expMeasure 1).map Neg.neg`, the unconstrained lower test
$T_{m,p}^{\mathcal{E}_--}$ is consistent. -/
theorem consistency_negWeibull_drhr_minus {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {m : ℕ}
    (hm : 1 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin n ↦ (weibullMeasure a b).map Neg.neg).map
            (testStatMinus ((expMeasure 1).map Neg.neg) m p)).real
          (Set.Ici (critValMinus ((expMeasure 1).map Neg.neg) m
            (fun k : Fin m ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let _ := isProbabilityMeasure_weibullMeasure ha0 hb
  let _ := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ((weibullMeasure a b).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((expMeasure 1).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hWint : Integrable id ((weibullMeasure a b).map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      (integrable_id_weibullMeasure' a b).neg
  have hEint : Integrable id ((expMeasure 1).map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      integrable_id_expMeasure_one'.neg
  exact proposition5_consistency_minus (continuous_cdf_neg_weibullMeasure ha0 hb)
    continuous_cdf_neg_expMeasure_one' hWint hEint (altMinusHypothesis_negWeibull ha hb)
    hm hp hα0 hα1

/-- **Section 5 (IRHR negative-Weibull consistency)**: for `(weibullMeasure a b).map Neg.neg` with
`0 < a < 1`, `0 < b` against `(expMeasure 1).map Neg.neg`, the unconstrained upper test
$T_{m,p}^{\mathcal{E}_-+}$ is consistent. -/
theorem consistency_negWeibull_irhr_plus {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    {m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        ((Measure.pi fun _ : Fin n ↦ (weibullMeasure a b).map Neg.neg).map
            (testStatPlus ((expMeasure 1).map Neg.neg) m p)).real
          (Set.Ici (critValPlus ((expMeasure 1).map Neg.neg) m
            (fun k : Fin m ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  let _ := isProbabilityMeasure_weibullMeasure ha0 hb
  let _ := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure ((weibullMeasure a b).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((expMeasure 1).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hWint : Integrable id ((weibullMeasure a b).map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      (integrable_id_weibullMeasure' a b).neg
  have hEint : Integrable id ((expMeasure 1).map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      integrable_id_expMeasure_one'.neg
  exact proposition5_consistency_plus (continuous_cdf_neg_weibullMeasure ha0 hb)
    continuous_cdf_neg_expMeasure_one' hWint hEint (altPlusHypothesis_negWeibull ha0 ha1 hb)
    hm hp hα0 hα1

private lemma theorem1Condition_logLogisticMeasure {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    {j m : ℕ} (hj : 1 ≤ j) (hjm_a : (j : ℝ) < (m : ℝ) + 1 - 1 / a) :
    Theorem1Condition (logLogisticMeasure b a) j m := by
  let _ := isProbabilityMeasure_logLogisticMeasure hb ha
  have hleft : Integrable (fun x : ℝ ↦ max (-x) 0) (logLogisticMeasure b a) := by
    refine (integrable_zero ℝ ℝ (logLogisticMeasure b a)).congr ?_
    filter_upwards [ae_mem_Ioi_logLogisticMeasure b a] with x hx
    exact (max_eq_right (neg_nonpos.mpr hx.le)).symm
  rw [theorem1Condition_def]
  exact Or.inl ⟨a, ha, inMaxDomainOfAttraction_logLogisticMeasure_frechetMeasure hb ha,
    hleft, hj, hjm_a⟩

/-- **Section 5 (IOR log-logistic consistency)**: for `logLogisticMeasure b a` (scale `b > 0`,
shape `a > 1`) against `logLogisticMeasure 1 1`, any nonempty constrained index choice with
`1 ≤ idx k < m` yields consistency of $T_{m,\ell,p}^{\mathcal{L}+}$ via Proposition 6. -/
theorem consistency_logLogistic_ior_plus {b a : ℝ} (hb : 0 < b) (ha : 1 < a)
    (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k < m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawPlus (logLogisticMeasure b a) (logLogisticMeasure 1 1) m idx p n).real
          (Set.Ici (critValPlus (logLogisticMeasure 1 1) m idx p n α)))
      atTop (𝓝 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let _ := isProbabilityMeasure_logLogisticMeasure hb ha0
  let _ := isProbabilityMeasure_logLogisticMeasure one_pos one_pos
  have halt : altPlusHypothesis (logLogisticMeasure b a) (logLogisticMeasure 1 1) := by
    rw [altPlusHypothesis_iff]
    exact ⟨convexTransformLe_logLogisticMeasure one_pos ha.le hb one_pos,
      not_samePosAffineType_logLogisticMeasure_of_lt one_pos ha hb one_pos⟩
  have hFcond : ∀ k : Fin ℓ, Theorem1Condition (logLogisticMeasure b a) (idx k) m := fun k ↦ by
    have hlt : (idx k : ℝ) < (m : ℝ) := by exact_mod_cast (hj k).2
    have hinv : 1 / a < 1 := (div_lt_one ha0).mpr ha
    exact theorem1Condition_logLogisticMeasure hb ha0 (hj k).1 (by linarith)
  have hGcond : ∀ k : Fin ℓ, Theorem1Condition (logLogisticMeasure 1 1) (idx k) m := fun k ↦ by
    have hlt : (idx k : ℝ) < (m : ℝ) := by exact_mod_cast (hj k).2
    exact theorem1Condition_logLogisticMeasure one_pos one_pos (hj k).1 (by linarith)
  exact proposition6_consistency_plus (continuous_cdf_logLogisticMeasure hb ha0)
    (continuous_cdf_logLogisticMeasure one_pos one_pos) halt m idx hFcond hGcond hp hα0 hα1

/-- **Section 5 (IOR log-logistic consistency with `ℓ = m - 2`)**: concrete instantiation of the
paper's `ℓ = m - 2` (`m ≥ 3`) IOR test. -/
theorem consistency_logLogistic_ior_plus_sub_two {b a : ℝ} (hb : 0 < b) (ha : 1 < a)
    {m : ℕ} (hm : 3 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : NeZero (m - 2) := ⟨by omega⟩
    Tendsto (fun n : ℕ ↦
        (sampleTestLawPlus (logLogisticMeasure b a) (logLogisticMeasure 1 1) m
            (fun k : Fin (m - 2) ↦ (k : ℕ) + 1) p n).real
          (Set.Ici (critValPlus (logLogisticMeasure 1 1) m
            (fun k : Fin (m - 2) ↦ (k : ℕ) + 1) p n α)))
      atTop (𝓝 1) := by
  let _ : NeZero (m - 2) := ⟨by omega⟩
  exact consistency_logLogistic_ior_plus hb ha m (fun k : Fin (m - 2) ↦ (k : ℕ) + 1)
    (fun k ↦ ⟨Nat.succ_pos _, by omega⟩) hp hα0 hα1

/-- **Section 5 (DOR log-logistic consistency)**: for `logLogisticMeasure b a` (scale `b > 0`,
shape `0 < a < 1`) against `logLogisticMeasure 1 1`, any nonempty constrained index choice with
`1 ≤ idx k` and `(idx k : ℝ) < (m : ℝ) + 1 - 1 / a` yields consistency of
$T_{m,\ell,p}^{\mathcal{L}-}$ via Proposition 6. -/
theorem consistency_logLogistic_dor_minus {b a : ℝ} (hb : 0 < b) (ha0 : 0 < a) (ha1 : a < 1)
    (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ (idx k : ℝ) < (m : ℝ) + 1 - 1 / a)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawMinus (logLogisticMeasure b a) (logLogisticMeasure 1 1) m idx p n).real
          (Set.Ici (critValMinus (logLogisticMeasure 1 1) m idx p n α)))
      atTop (𝓝 1) := by
  let _ := isProbabilityMeasure_logLogisticMeasure hb ha0
  let _ := isProbabilityMeasure_logLogisticMeasure one_pos one_pos
  have halt : altMinusHypothesis (logLogisticMeasure b a) (logLogisticMeasure 1 1) := by
    rw [altMinusHypothesis_iff]
    exact ⟨convexTransformLe_logLogisticMeasure ha0 ha1.le one_pos hb,
      fun h ↦ not_samePosAffineType_logLogisticMeasure_of_lt ha0 ha1 one_pos hb h.symm⟩
  have hFcond : ∀ k : Fin ℓ, Theorem1Condition (logLogisticMeasure b a) (idx k) m := fun k ↦
    theorem1Condition_logLogisticMeasure hb ha0 (hj k).1 (hj k).2
  have hGcond : ∀ k : Fin ℓ, Theorem1Condition (logLogisticMeasure 1 1) (idx k) m := fun k ↦ by
    have hinv : 1 < 1 / a := (one_lt_div ha0).mpr ha1
    exact theorem1Condition_logLogisticMeasure one_pos one_pos (hj k).1 (by linarith [(hj k).2])
  exact proposition6_consistency_minus (continuous_cdf_logLogisticMeasure hb ha0)
    (continuous_cdf_logLogisticMeasure one_pos one_pos) halt m idx hFcond hGcond hp hα0 hα1

/-- **Section 5 (DOR simulation regime `a ∈ [0.1, 1)`)**: when `1 / 10 ≤ a < 1` and `11 ≤ m`,
taking indices `1 ≤ idx k ≤ m - 10` ensures consistency of $T_{m,\ell,p}^{\mathcal{L}-}$. -/
theorem consistency_logLogistic_dor_minus_section5 {b a : ℝ} (hb : 0 < b) (ha_lo : 1 / 10 ≤ a)
    (ha_hi : a < 1) (m : ℕ) {ℓ : ℕ} [NeZero ℓ] (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k + 10 ≤ m) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
        (sampleTestLawMinus (logLogisticMeasure b a) (logLogisticMeasure 1 1) m idx p n).real
          (Set.Ici (critValMinus (logLogisticMeasure 1 1) m idx p n α)))
      atTop (𝓝 1) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha_lo
  refine consistency_logLogistic_dor_minus hb ha0 ha_hi m idx (fun k ↦ ⟨(hj k).1, ?_⟩) hp hα0 hα1
  have hinv : 1 / a ≤ 10 := by
    rw [div_le_iff₀ ha0]
    linarith
  have hk_cast : (idx k : ℝ) + 10 ≤ (m : ℝ) := by exact_mod_cast (hj k).2
  linarith

/-- **Section 3 / Section 5 (Cauchy sample test-statistic convergence)**: under `cauchyMeasure m₀ γ`
with `1 < idx k < m`, `testStatConstrainedPlus` converges almost surely to `popStatConstrainedPlus`.
-/
theorem tendsto_testStatConstrainedPlus_ae_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (G : Measure ℝ) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 < idx k ∧ idx k < m) {p : ℝ≥0∞} (hp : 1 ≤ p) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (cauchyMeasure m₀ γ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        testStatConstrainedPlus G m idx p (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (popStatConstrainedPlus G (cauchyMeasure m₀ γ) m idx p)) := by
  have _ : NullSingletonClass (cauchyMeasure m₀ γ) := by
    rw [cauchyMeasure_of_scale_ne_zero m₀ hγ.ne']
    infer_instance
  refine tendsto_testStatConstrainedPlus_ae (Measure.continuous_cdf_of_noAtoms _)
    G m idx hp hindep hlaw fun k ↦ Or.inr ?_
  rw [theorem1Condition_def]
  right; right
  refine ⟨1, one_pos, 1, one_pos, inMaxDomainOfAttraction_cauchyMeasure_frechetMeasure m₀ hγ,
    inMinDomainOfAttraction_cauchyMeasure_frechetMeasure m₀ hγ, Nat.le_of_lt (hj k).1, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (idx k : ℝ) := by exact_mod_cast (hj k).1
    linarith
  · have h2 : (idx k : ℝ) < (m : ℝ) := by exact_mod_cast (hj k).2
    linarith

/-- **Section 3 / Section 5 (Cauchy sample test-statistic convergence, lower)**: under
`cauchyMeasure m₀ γ` with `1 < idx k < m`, `testStatConstrainedMinus` converges almost surely to
`popStatConstrainedMinus`. -/
theorem tendsto_testStatConstrainedMinus_ae_cauchyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ)
    (G : Measure ℝ) (m : ℕ) {ℓ : ℕ} (idx : Fin ℓ → ℕ)
    (hj : ∀ k : Fin ℓ, 1 < idx k ∧ idx k < m) {p : ℝ≥0∞} (hp : 1 ≤ p) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (cauchyMeasure m₀ γ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        testStatConstrainedMinus G m idx p (fun i : Fin (n + 1) ↦ X i ω))
      atTop (𝓝 (popStatConstrainedMinus G (cauchyMeasure m₀ γ) m idx p)) := by
  have _ : NullSingletonClass (cauchyMeasure m₀ γ) := by
    rw [cauchyMeasure_of_scale_ne_zero m₀ hγ.ne']
    infer_instance
  refine tendsto_testStatConstrainedMinus_ae (Measure.continuous_cdf_of_noAtoms _)
    G m idx hp hindep hlaw fun k ↦ Or.inr ?_
  rw [theorem1Condition_def]
  right; right
  refine ⟨1, one_pos, 1, one_pos, inMaxDomainOfAttraction_cauchyMeasure_frechetMeasure m₀ hγ,
    inMinDomainOfAttraction_cauchyMeasure_frechetMeasure m₀ hγ, Nat.le_of_lt (hj k).1, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (idx k : ℝ) := by exact_mod_cast (hj k).1
    linarith
  · have h2 : (idx k : ℝ) < (m : ℝ) := by exact_mod_cast (hj k).2
    linarith

end ParametricExamples

end Papers.arxiv_2501_14075
