module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12218.WeightedRuinRenewal
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.Renewal.PollaczekKhinchine.Ruin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuity Estimates for Ruin Probabilities in Weighted Integral Metrics

This module formalizes Section 3.1 Theorem 1 (eq. 7),
Remark 1 (lines 252–258), a compiling counterexample to the unedited display in eq. (7) and
Remark 1, and Example 1 (Table 1, lines 262–268) of Lazaros Kanellopoulos,
*"Some continuity estimates for ruin probability and other ruin-related quantities"*
(`arXiv:2511.12218v1`), under standard Lean axioms:

1. **Weighted continuity estimate (`weightedDist_strictRuinProb_le`)**:
   Under finite `(γ + 2)`-th claim moments, contraction `lam₁ * weightedTailMoment γ μ₁ < c`,
   and net-profit `claimLoadRatio lam₂ μ₂ c < 1`, `weightedDist γ ψ₁ ψ₂` is bounded by
   `(c / (c - lam₁ * weightedTailMoment γ μ₁)) * ((lam₁ / c) *`
   `(weightedDist (γ + 1) ... / (γ + 1) + weightedDist γ ... * ruinWeightedMoment γ P₂ c N₂ X₂) +`
   `(|lam₁ - lam₂| / c) * weightedTailMoment (γ + 1) μ₂ * (1 + ruinWeightedMoment γ P₂ c N₂ X₂))`,
   preserving the `(lam₁ / c)` factor from line 214 of the paper's proof (dropped on line 234).
   When `lam₁ / c ≤ 1`, `weightedDist_strictRuinProb_le_of_div_le_one` recovers the unscaled bound.
2. **Kantorovich specialization at `γ = 0` (`kantorovichDist_strictRuinProb_le`)**:
   Specializes Theorem 1 at `γ = 0` via `weightedDist_zero_cdf_eq_kantorovichDist`,
   `weightedTailMoment_zero`, and `ruinWeightedMoment_zero_eq_div_relativeSecurityLoading`.
3. **Counterexample to the unedited bound (`exists_counterexample_unedited_weighted_ruin_bound`)**:
   Constructs canonical product Cramér–Lundberg processes with `c = 1`, `lam₁ = lam₂ = 10`,
   `γ = 0`, `μ₂ = expMeasure 200`, and
   `μ₁ = (ENNReal.ofReal (19 / 20) • expMeasure 200) + (ENNReal.ofReal (1 / 20) • expMeasure 1)`
   where the unedited bound (`< 1`) fails against `weightedDist 0 ψ₁ ψ₂ > 1`.
4. **Hyperexponential versus exponential example (`hyperexpExample1Law`, Table 1)**:
   Computes moments, `weightedTailMoment` (`γ = 0, 1, 2`), unique survival-tail crossing, and
   specializes Theorem 1 to all twelve parameter triples in Table 1.

## Main declarations

* `Papers.«arxiv-2511.12218».weightedDist_strictRuinProb_le`,
  `Papers.«arxiv-2511.12218».weightedDist_strictRuinProb_le_of_div_le_one`.
* `Papers.«arxiv-2511.12218».kantorovichDist_strictRuinProb_le`,
  `Papers.«arxiv-2511.12218».kantorovichDist_strictRuinProb_le_of_div_le_one`.
* `Papers.«arxiv-2511.12218».exists_counterexample_unedited_weighted_ruin_bound`.
* `Papers.«arxiv-2511.12218».hyperexpExample1Law`,
  `Papers.«arxiv-2511.12218».isProbabilityMeasure_hyperexpExample1Law`,
  `Papers.«arxiv-2511.12218».moments_hyperexpExample1Law`,
  `Papers.«arxiv-2511.12218».weightedTailMoment_hyperexpExample1Law`,
  `Papers.«arxiv-2511.12218».weightedTailMoment_expMeasure_one`,
  `Papers.«arxiv-2511.12218».exists_crossing_hyperexpExample1_expMeasure_one`,
  `Papers.«arxiv-2511.12218».hyperexpExample1_table1_bound`.

## Source correspondence

* Section 3.1, Theorem 1 (eq. 7, lines 124–250):
  `weightedDist_strictRuinProb_le`, `weightedDist_strictRuinProb_le_of_div_le_one`.
* Section 3.1, Remark 1 (lines 252–258):
  `kantorovichDist_strictRuinProb_le`, `kantorovichDist_strictRuinProb_le_of_div_le_one`,
  `exists_counterexample_unedited_weighted_ruin_bound`.
* Section 3.1, Example 1 (Table 1, lines 262–338):
  `hyperexpExample1Law`, `isProbabilityMeasure_hyperexpExample1Law`,
  `moments_hyperexpExample1Law`, `weightedTailMoment_hyperexpExample1Law`,
  `weightedTailMoment_expMeasure_one`,
  `exists_crossing_hyperexpExample1_expMeasure_one`, `hyperexpExample1_table1_bound`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Private analytic helpers -/

section Helpers

private lemma measurable_measureReal_Ioi (μ : Measure ℝ) :
    Measurable fun t : ℝ ↦ μ.real (Set.Ioi t) :=
  (Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h)).ennreal_toReal

private lemma integrable_abs_rpow_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : Integrable (fun x : ℝ ↦ |x| ^ q) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
  refine (hq.add (integrable_const 1)).mono'
    (measurable_id.norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖|x| ^ p‖ ≤ |x| ^ q + 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have h1 : |x| ^ p ≤ 1 := by
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp
      · exact (Real.rpow_le_rpow (abs_nonneg x) hx1 hp_pos.le).trans_eq (Real.one_rpow p)
    linarith [Real.rpow_nonneg (abs_nonneg x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hpq]

private lemma integrable_abs_of_abs_rpow {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ} (hq1 : 1 ≤ q)
    (hq : Integrable (fun x : ℝ ↦ |x| ^ q) μ) : Integrable (fun x : ℝ ↦ |x|) μ := by
  simpa only [Real.rpow_one] using integrable_abs_rpow_of_le zero_le_one hq1 hq

private lemma one_add_add_rpow_le {γ z t : ℝ} (hγ : 0 ≤ γ) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    (1 + (z + t)) ^ γ ≤ (1 + z) ^ γ * (1 + t) ^ γ :=
  (Real.rpow_le_rpow (by positivity) (by nlinarith) hγ).trans_eq
    (Real.mul_rpow (by positivity) (by positivity))

private lemma setIntegral_Ioo_one_add_rpow {γ x : ℝ} (hγ : -1 < γ) (hx : 0 ≤ x) :
    (∫ t in Set.Ioo (0 : ℝ) x, (1 + t) ^ γ) = ((x + 1) ^ (γ + 1) - 1) / (γ + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ γ) 1, add_zero, add_comm 1 x,
    integral_rpow (Or.inl hγ), Real.one_rpow]

private lemma ae_pos_prod_pos :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))),
      0 < p.1 ∧ 0 < p.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ ⟨hu, ht⟩

private lemma integrableOn_weighted_abs_sub {γ : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun u ↦ (1 + u) ^ γ * f u) (Set.Ioi 0))
    (hg : IntegrableOn (fun u ↦ (1 + u) ^ γ * g u) (Set.Ioi 0)) :
    IntegrableOn (fun u ↦ (1 + u) ^ γ * |f u - g u|) (Set.Ioi 0) :=
  (hf.sub hg).norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
    change ‖(1 + u) ^ γ * f u - (1 + u) ^ γ * g u‖ = (1 + u) ^ γ * |f u - g u|
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) γ),
      Real.norm_eq_abs])

private lemma integrableOn_weighted_survival_diff {γ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (hγ : 0 ≤ γ)
    (h_mom₁ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μ₁)
    (h_mom₂ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μ₂) :
    IntegrableOn (fun t ↦ (1 + t) ^ γ * |μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t)|)
      (Set.Ioi 0) volume :=
  integrableOn_weighted_abs_sub (integrableOn_weightedTail hγ h_mom₁)
    (integrableOn_weightedTail hγ h_mom₂)

private lemma weighted_tail_integral_le {γ : ℝ} {g : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hg_meas : Measurable g) (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ (1 + t) ^ (γ + 1) * g t) (Set.Ioi 0)) :
    (∀ u ≥ 0, IntegrableOn g (Set.Ioi u)) ∧
    IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioi u, g t) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, g t) ≤
      (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (γ + 1) * g t) / (γ + 1) := by
  have hg_int0 : IntegrableOn g (Set.Ioi 0) :=
    hg_int.mono' hg_meas.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (hg_nn t ht)]
        exact le_mul_of_one_le_left (hg_nn t ht) (by
          simpa only [Real.one_rpow] using
            Real.rpow_le_rpow zero_le_one (by linarith) (by linarith)))
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun u t ↦ if u < t then (1 + u) ^ γ * g t else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_const.add measurable_fst).pow_const γ).mul (hg_meas.comp measurable_snd))
      measurable_const
  have h_inner_t : ∀ t > 0, (∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos) =
      ENNReal.ofReal ((((t + 1) ^ (γ + 1) - 1) / (γ + 1)) * g t) := fun t ht ↦ by
    have h_ioo_int : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ γ * g t) (Set.Ioo 0 t) :=
      ((((Real.continuous_rpow_const hγ).comp (continuous_const.add continuous_id)).mul
        continuous_const).intervalIntegrable 0 t).1.mono_set Set.Ioo_subset_Ioc_self
    have h_ioo_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 t)] fun s : ℝ ↦ (1 + s) ^ γ * g t :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) γ) (hg_nn t ht)
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 t).indicator
          fun s ↦ ENNReal.ofReal ((1 + s) ^ γ * g t)) (fun u (hu : 0 < u) ↦ by
          by_cases hut : u < t
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hu, hut⟩]; simp [K, hut]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) fun h ↦ hut h.2]; simp [K, hut]),
      setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
      ← ofReal_integral_eq_lintegral_ofReal h_ioo_int h_ioo_nn, integral_mul_const,
      setIntegral_Ioo_one_add_rpow (by linarith) ht.le]
  have h_rhs_int : IntegrableOn (fun t ↦ (((t + 1) ^ (γ + 1) - 1) / (γ + 1)) * g t)
      (Set.Ioi 0) := by
    refine (hg_int.div_const (γ + 1)).mono'
      ((((((measurable_id.add_const 1).pow_const (γ + 1)).sub measurable_const).div_const
        (γ + 1)).mul hg_meas).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
    have hge1 : 1 ≤ (t + 1) ^ (γ + 1) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (by linarith) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hge1) (by linarith))
      (hg_nn t ht)), add_comm t 1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hg_nn t ht)) (by linarith)
  have hK_int : Integrable (Function.uncurry K) (ν_pos.prod ν_pos) := by
    refine ⟨hK_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_pos_prod_pos.mono
      fun p hp ↦ by dsimp only [Function.uncurry, K]; split_ifs
                    · exact mul_nonneg (Real.rpow_nonneg (by linarith [hp.1]) γ) (hg_nn p.2 hp.2)
                    · exact le_rfl)).mpr ?_⟩
    rw [lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
    change (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos) < ⊤
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ h_inner_t t ht,
      ← ofReal_integral_eq_lintegral_ofReal h_rhs_int]
    · exact ENNReal.ofReal_lt_top
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg (div_nonneg (sub_nonneg.mpr <| by
          simpa only [Real.one_rpow] using
            Real.rpow_le_rpow zero_le_one (by linarith) (by linarith)) (by linarith)) (hg_nn t ht)
  have h_u_eq : ∀ u > 0, (∫ t, K u t ∂ν_pos) = (1 + u) ^ γ * ∫ t in Set.Ioi u, g t :=
    fun u (hu : 0 < u) ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioi u).indicator fun t ↦
            (1 + u) ^ γ * g t) (fun t _ ↦ by
            by_cases hut : u < t
            · rw [Set.indicator_of_mem (s := Set.Ioi u) hut]; simp [K, hut]
            · rw [Set.indicator_of_notMem (s := Set.Ioi u) hut]; simp [K, hut]),
        setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu.le), integral_const_mul]
  have h_t_eq : ∀ t > 0, (∫ u, K u t ∂ν_pos) = (((t + 1) ^ (γ + 1) - 1) / (γ + 1)) * g t :=
    fun t (ht : 0 < t) ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 t).indicator fun u ↦
            (1 + u) ^ γ * g t) (fun u (hu : 0 < u) ↦ by
            by_cases hut : u < t
            · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hu, hut⟩]; simp [K, hut]
            · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) fun h ↦ hut h.2]; simp [K, hut]),
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, integral_mul_const,
        setIntegral_Ioo_one_add_rpow (by linarith) ht.le]
  have h_eq_val : (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, g t) =
      ∫ t in Set.Ioi (0 : ℝ), (((t + 1) ^ (γ + 1) - 1) / (γ + 1)) * g t :=
    (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (h_u_eq u hu).symm).trans
      ((integral_integral_swap hK_int).trans
        (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_t_eq t ht))
  refine ⟨fun u hu ↦ hg_int0.mono_set (Set.Ioi_subset_Ioi hu),
    hK_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_u_eq), ?_⟩
  rw [h_eq_val, ← integral_div]
  refine setIntegral_mono_on h_rhs_int (hg_int.div_const (γ + 1)) measurableSet_Ioi
    fun t (ht : 0 < t) ↦ ?_
  rw [add_comm t 1, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hg_nn t ht)) (by linarith)

private lemma weighted_volterra_nonneg_le {γ B : ℝ} {f g : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hf_meas : Measurable f) (hf_nn : ∀ z > 0, 0 ≤ f z) (hf_bdd : ∀ z > 0, f z ≤ B)
    (hf_int : IntegrableOn (fun z ↦ (1 + z) ^ γ * f z) (Set.Ioi 0))
    (hg_meas : Measurable g) (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ (1 + t) ^ γ * g t) (Set.Ioi 0)) :
    (∀ u, IntegrableOn (fun t ↦ f (u - t) * g t) (Set.Ioc 0 u)) ∧
    IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t) ≤
      (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
        (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * f z) := by
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hg_int0 : IntegrableOn g (Set.Ioi 0) :=
    hg_int.mono' hg_meas.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (hg_nn t ht)]
        exact le_mul_of_one_le_left (hg_nn t ht) (by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (by linarith) hγ))
  have h_ioc : ∀ u : ℝ, IntegrableOn (fun t ↦ f (u - t) * g t) (Set.Ioc 0 u) := fun u ↦ by
    rcases le_or_gt u 0 with hu | hu
    · rw [Set.Ioc_eq_empty (not_lt.mpr hu)]; exact integrableOn_empty
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      refine ((hg_int0.mono_set Set.Ioo_subset_Ioi_self).const_mul (max B 0)).mono'
        (((hf_meas.comp (measurable_const.sub measurable_id)).mul
          hg_meas).aestronglyMeasurable.restrict)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      have hsub : 0 < u - t := sub_pos.mpr ht.2
      change ‖f (u - t) * g t‖ ≤ max B 0 * g t
      rw [norm_mul, Real.norm_of_nonneg (hf_nn _ hsub), Real.norm_of_nonneg (hg_nn t ht.1)]
      exact mul_le_mul_of_nonneg_right ((hf_bdd _ hsub).trans (le_max_left B 0)) (hg_nn t ht.1)
  let K : ℝ → ℝ → ℝ := fun u t ↦ if t < u then (1 + u) ^ γ * f (u - t) * g t else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((measurable_const.add measurable_fst).pow_const γ).mul
        (hf_meas.comp (measurable_fst.sub measurable_snd))).mul (hg_meas.comp measurable_snd))
      measurable_const
  have h_inner_u : ∀ t > 0, (∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos) ≤
      ENNReal.ofReal ((1 + t) ^ γ * g t) *
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + z) ^ γ * f z) := fun t ht ↦ by
    have h_shift : (∫⁻ u in Set.Ioi t, ENNReal.ofReal ((1 + u) ^ γ * f (u - t) * g t)) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + (z + t)) ^ γ * f z * g t) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_right_eq_self
          (fun w ↦ (Set.Ioi t).indicator
            (fun x ↦ ENNReal.ofReal ((1 + x) ^ γ * f (x - t) * g t)) w) t]
      congr 1; ext z; simp [Set.indicator]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioi t).indicator
          fun w ↦ ENNReal.ofReal ((1 + w) ^ γ * f (w - t) * g t)) (fun u _ ↦ by
          by_cases htu : t < u
          · rw [Set.indicator_of_mem (s := Set.Ioi t) htu]; simp [K, htu]
          · rw [Set.indicator_of_notMem (s := Set.Ioi t) htu]; simp [K, htu]),
      setLIntegral_indicator measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.le),
      h_shift, ← lintegral_const_mul' (ENNReal.ofReal ((1 + t) ^ γ * g t))
        (f := fun z ↦ ENNReal.ofReal ((1 + z) ^ γ * f z)) ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hg_nn t ht))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + (z + t)) ^ γ * f z * g t
        ≤ ((1 + z) ^ γ * (1 + t) ^ γ) * f z * g t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (one_add_add_rpow_le hγ hz.le ht.le) (hf_nn z hz))
            (hg_nn t ht)
      _ = (1 + t) ^ γ * g t * ((1 + z) ^ γ * f z) := by ring
  have hg_nn_ae : 0 ≤ᵐ[ν_pos] fun t : ℝ ↦ (1 + t) ^ γ * g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hg_nn t ht)
  have hf_nn_ae : 0 ≤ᵐ[ν_pos] fun z : ℝ ↦ (1 + z) ^ γ * f z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : 0 < z) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hf_nn z hz)
  have hK_lint_le : (∫⁻ p, ENNReal.ofReal (Function.uncurry K p) ∂(ν_pos.prod ν_pos)) ≤
      ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
        (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * f z)) := by
    rw [lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
    calc (∫⁻ t, ∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos ∂ν_pos)
        ≤ ∫⁻ t, ENNReal.ofReal ((1 + t) ^ γ * g t) *
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + z) ^ γ * f z)) ∂ν_pos :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦ h_inner_u t ht
      _ = (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ γ * g t)) *
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + z) ^ γ * f z)) :=
          lintegral_mul_const _
            ((((measurable_const.add measurable_id).pow_const γ).mul hg_meas).ennreal_ofReal)
      _ = ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
            (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * f z)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn_ae,
            ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn_ae,
            ENNReal.ofReal_mul (integral_nonneg_of_ae hg_nn_ae)]
  have hK_nn : 0 ≤ᵐ[ν_pos.prod ν_pos] Function.uncurry K :=
    ae_pos_prod_pos.mono fun p hp ↦ by
      dsimp only [Function.uncurry, K]; split_ifs
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hp.1]) γ)
          (hf_nn _ (sub_pos.mpr ‹_›))) (hg_nn p.2 hp.2)
      · exact le_rfl
  have hK_int : Integrable (Function.uncurry K) (ν_pos.prod ν_pos) :=
    ⟨hK_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hK_nn).mpr (hK_lint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have h_u_K : ∀ u > 0, (∫ t, K u t ∂ν_pos) =
      (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t := fun u _ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 u).indicator fun t ↦
          (1 + u) ^ γ * (f (u - t) * g t)) (fun t (ht : 0 < t) ↦ by
          by_cases htu : t < u
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 u) ⟨ht, htu⟩]; simp [K, htu, mul_assoc]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 u) fun h ↦ htu h.2]; simp [K, htu]),
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, integral_const_mul]
  refine ⟨h_ioc, hK_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_u_K),
    ?_⟩
  rw [show (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t) =
        ∫ p, Function.uncurry K p ∂(ν_pos.prod ν_pos) by
      rw [integral_prod _ hK_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (h_u_K u hu).symm,
    ← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (integral_nonneg_of_ae hg_nn_ae) (integral_nonneg_of_ae hf_nn_ae)),
    ofReal_integral_eq_lintegral_ofReal hK_int hK_nn]
  exact hK_lint_le

private lemma weightedDist_ruinRenewalOp_param_le {lam₁ lam₂ c γ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {ψ : ℝ → ℝ}
    (hlam₁ : 0 ≤ lam₁) (hc : 0 < c) (hγ : 0 ≤ γ)
    (h_mom₁ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μ₁)
    (h_mom₂ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μ₂)
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ z, 0 ≤ ψ z) (hψ_le : ∀ z, ψ z ≤ 1)
    (hψ_wint : IntegrableOn (fun z ↦ (1 + z) ^ γ * ψ z) (Set.Ioi 0)) :
    weightedDist γ (ruinRenewalOp lam₁ c μ₁ ψ) (ruinRenewalOp lam₂ c μ₂ ψ) ≤
      (lam₁ / c) *
        (weightedDist (γ + 1) (fun t ↦ μ₁.real (Set.Ioi t))
            (fun t ↦ μ₂.real (Set.Ioi t)) / (γ + 1) +
          weightedDist γ (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) *
            ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z) +
      (|lam₁ - lam₂| / c) * weightedTailMoment (γ + 1) μ₂ *
        (1 + ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z) := by
  let g₁ : ℝ → ℝ := fun t ↦ μ₁.real (Set.Ioi t)
  let g₂ : ℝ → ℝ := fun t ↦ μ₂.real (Set.Ioi t)
  let d : ℝ → ℝ := fun t ↦ |g₁ t - g₂ t|
  have hm₁_1 : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μ₁ :=
    integrable_abs_rpow_of_le (by linarith) (by linarith) h_mom₁
  have hm₂_1 : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μ₂ :=
    integrable_abs_rpow_of_le (by linarith) (by linarith) h_mom₂
  have hm₁_2 : Integrable (fun z : ℝ ↦ |z| ^ ((γ + 1) + 1)) μ₁ := by
    simpa only [add_assoc, one_add_one_eq_two] using h_mom₁
  have hm₂_2 : Integrable (fun z : ℝ ↦ |z| ^ ((γ + 1) + 1)) μ₂ := by
    simpa only [add_assoc, one_add_one_eq_two] using h_mom₂
  have hd_meas : Measurable d :=
    ((measurable_measureReal_Ioi μ₁).sub (measurable_measureReal_Ioi μ₂)).norm
  obtain ⟨hg₁_ioc, _, _⟩ := weighted_tail_integral_le hγ (measurable_measureReal_Ioi μ₁)
    (fun _ _ ↦ measureReal_nonneg) (integrableOn_weightedTail (by linarith) hm₁_2)
  obtain ⟨hg₂_ioc, h_t2_tail_int, h_t2_tail_le⟩ := weighted_tail_integral_le hγ
    (measurable_measureReal_Ioi μ₂) (fun _ _ ↦ measureReal_nonneg)
    (integrableOn_weightedTail (by linarith) hm₂_2)
  obtain ⟨_, h_t1_tail_int, h_t1_tail_le⟩ := weighted_tail_integral_le hγ hd_meas
    (fun _ _ ↦ abs_nonneg _) (integrableOn_weighted_survival_diff (by linarith) hm₁_2 hm₂_2)
  obtain ⟨hψ_g₁_ioc, _, _⟩ := weighted_volterra_nonneg_le (B := 1) hγ hψ_meas
    (fun z _ ↦ hψ_nn z) (fun z _ ↦ hψ_le z) hψ_wint (measurable_measureReal_Ioi μ₁)
    (fun _ _ ↦ measureReal_nonneg) (integrableOn_weightedTail hγ hm₁_1)
  obtain ⟨hψ_g₂_ioc, h_t2_conv_int, h_t2_conv_le⟩ := weighted_volterra_nonneg_le (B := 1) hγ
    hψ_meas (fun z _ ↦ hψ_nn z) (fun z _ ↦ hψ_le z) hψ_wint (measurable_measureReal_Ioi μ₂)
    (fun _ _ ↦ measureReal_nonneg) (integrableOn_weightedTail hγ hm₂_1)
  obtain ⟨_, h_t1_conv_int, h_t1_conv_le⟩ := weighted_volterra_nonneg_le (B := 1) hγ
    hψ_meas (fun z _ ↦ hψ_nn z) (fun z _ ↦ hψ_le z) hψ_wint hd_meas (fun _ _ ↦ abs_nonneg _)
    (integrableOn_weighted_survival_diff hγ hm₁_1 hm₂_1)
  let Φ₁ : ℝ → ℝ := fun u ↦ (1 + u) ^ γ *
    ((∫ t in Set.Ioi u, d t) + ∫ t in Set.Ioc 0 u, ψ (u - t) * d t)
  let Φ₂ : ℝ → ℝ := fun u ↦ (1 + u) ^ γ *
    ((∫ t in Set.Ioi u, g₂ t) + ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t)
  have hΦ₁_int : IntegrableOn Φ₁ (Set.Ioi 0) :=
    (h_t1_tail_int.add h_t1_conv_int).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ (mul_add _ _ _).symm)
  have hΦ₂_int : IntegrableOn Φ₂ (Set.Ioi 0) :=
    (h_t2_tail_int.add h_t2_conv_int).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ (mul_add _ _ _).symm)
  have h_wdiff_int := integrableOn_weighted_abs_sub
    (integrableOn_weighted_ruinRenewalOp (lam := lam₁) (c := c) hγ h_mom₁ hψ_wint)
    (integrableOn_weighted_ruinRenewalOp (lam := lam₂) (c := c) hγ h_mom₂ hψ_wint)
  have h_int_le : weightedDist γ (ruinRenewalOp lam₁ c μ₁ ψ) (ruinRenewalOp lam₂ c μ₂ ψ) ≤
      (lam₁ / c) * (∫ u in Set.Ioi (0 : ℝ), Φ₁ u) +
        (|lam₁ - lam₂| / c) * (∫ u in Set.Ioi (0 : ℝ), Φ₂ u) := by
    rw [weightedDist_apply, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hΦ₁_int.const_mul (lam₁ / c)) (hΦ₂_int.const_mul (|lam₁ - lam₂| / c))]
    refine setIntegral_mono_on h_wdiff_int
      ((hΦ₁_int.const_mul (lam₁ / c)).add (hΦ₂_int.const_mul (|lam₁ - lam₂| / c)))
      measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h_split : ruinRenewalOp lam₁ c μ₁ ψ u - ruinRenewalOp lam₂ c μ₂ ψ u =
        (lam₁ / c) * ((∫ t in Set.Ioi u, (g₁ t - g₂ t)) +
          ∫ t in Set.Ioc 0 u, ψ (u - t) * (g₁ t - g₂ t)) +
        ((lam₁ - lam₂) / c) * ((∫ t in Set.Ioi u, g₂ t) +
          ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t) := by
      have hi1 : (∫ t in Set.Ioi u, (g₁ t - g₂ t)) =
          (∫ t in Set.Ioi u, g₁ t) - ∫ t in Set.Ioi u, g₂ t :=
        integral_sub (hg₁_ioc u hu.le) (hg₂_ioc u hu.le)
      have hi2 : (∫ t in Set.Ioc 0 u, ψ (u - t) * (g₁ t - g₂ t)) =
          (∫ t in Set.Ioc 0 u, ψ (u - t) * g₁ t) - ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t := by
        have h_rw : (fun t ↦ ψ (u - t) * (g₁ t - g₂ t)) =
            fun t ↦ ψ (u - t) * g₁ t - ψ (u - t) * g₂ t := by ext t; ring
        rw [h_rw, integral_sub (hψ_g₁_ioc u) (hψ_g₂_ioc u)]
      rw [ruinRenewalOp_apply, ruinRenewalOp_apply, hi1, hi2]
      dsimp only [g₁, g₂]; ring
    have h_conv_abs : |∫ t in Set.Ioc 0 u, ψ (u - t) * (g₁ t - g₂ t)| ≤
        ∫ t in Set.Ioc 0 u, ψ (u - t) * d t :=
      abs_integral_le_integral_abs.trans_eq
        (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (hψ_nn _)])
    have h_g₂_nn : 0 ≤ (∫ t in Set.Ioi u, g₂ t) + ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t :=
      add_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg)
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg (hψ_nn _) measureReal_nonneg)
    have h_abs_le : |ruinRenewalOp lam₁ c μ₁ ψ u - ruinRenewalOp lam₂ c μ₂ ψ u| ≤
        (lam₁ / c) * ((∫ t in Set.Ioi u, d t) + ∫ t in Set.Ioc 0 u, ψ (u - t) * d t) +
        (|lam₁ - lam₂| / c) * ((∫ t in Set.Ioi u, g₂ t) +
          ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t) := by
      rw [h_split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (div_nonneg hlam₁ hc.le)]
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add abs_integral_le_integral_abs h_conv_abs))
          (div_nonneg hlam₁ hc.le)
      · rw [abs_mul, abs_div, abs_of_pos hc, abs_of_nonneg h_g₂_nn]
    calc (1 + u) ^ γ * |ruinRenewalOp lam₁ c μ₁ ψ u - ruinRenewalOp lam₂ c μ₂ ψ u|
        ≤ (1 + u) ^ γ * ((lam₁ / c) * ((∫ t in Set.Ioi u, d t) +
              ∫ t in Set.Ioc 0 u, ψ (u - t) * d t) +
            (|lam₁ - lam₂| / c) * ((∫ t in Set.Ioi u, g₂ t) +
              ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t)) :=
          mul_le_mul_of_nonneg_left h_abs_le (Real.rpow_nonneg (by linarith) γ)
      _ = (lam₁ / c) * Φ₁ u + (|lam₁ - lam₂| / c) * Φ₂ u := by dsimp only [Φ₁, Φ₂]; ring
  have hΦ₁_val : (∫ u in Set.Ioi (0 : ℝ), Φ₁ u) ≤
      weightedDist (γ + 1) g₁ g₂ / (γ + 1) +
        weightedDist γ g₁ g₂ * ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z := by
    rw [show (∫ u in Set.Ioi (0 : ℝ), Φ₁ u) =
          (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, d t) +
            ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, ψ (u - t) * d t by
        rw [← integral_add h_t1_tail_int h_t1_conv_int]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_add _ _ _]
    exact add_le_add (h_t1_tail_le.trans_eq (by rw [weightedDist_apply]))
      (h_t1_conv_le.trans_eq (by rw [weightedDist_apply]))
  have hΦ₂_val : (∫ u in Set.Ioi (0 : ℝ), Φ₂ u) ≤
      weightedTailMoment (γ + 1) μ₂ * (1 + ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z) := by
    rw [show (∫ u in Set.Ioi (0 : ℝ), Φ₂ u) =
          (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, g₂ t) +
            ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t by
        rw [← integral_add h_t2_tail_int h_t2_conv_int]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_add _ _ _]
    have h_m_nn : 0 ≤ ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z :=
      setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦
        mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hψ_nn z)
    calc (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, g₂ t) +
          ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, ψ (u - t) * g₂ t
        ≤ weightedTailMoment (γ + 1) μ₂ / (γ + 1) +
            weightedTailMoment γ μ₂ * ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z :=
          add_le_add (h_t2_tail_le.trans_eq (by rw [weightedTailMoment_apply]))
            (h_t2_conv_le.trans_eq (by rw [weightedTailMoment_apply]))
      _ ≤ weightedTailMoment (γ + 1) μ₂ +
            weightedTailMoment (γ + 1) μ₂ * ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z :=
          add_le_add (div_le_self (weightedTailMoment_nonneg _ _) (by linarith))
            (mul_le_mul_of_nonneg_right (weightedTailMoment_mono hγ (by linarith) hm₂_2) h_m_nn)
      _ = weightedTailMoment (γ + 1) μ₂ * (1 + ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * ψ z) := by
          ring
  have h_mul1 := mul_le_mul_of_nonneg_left hΦ₁_val (div_nonneg hlam₁ hc.le)
  have h_mul2 := mul_le_mul_of_nonneg_left hΦ₂_val (div_nonneg (abs_nonneg (lam₁ - lam₂)) hc.le)
  rw [← mul_assoc] at h_mul2
  exact h_int_le.trans (add_le_add h_mul1 h_mul2)

private lemma strictRuinProb_meas_and_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ} {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P) (hc : 0 ≤ c) :
    Measurable (fun v ↦ strictRuinProb P v c N X) ∧
      ∀ v, 0 ≤ strictRuinProb P v c N X ∧ strictRuinProb P v c N X ≤ 1 := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_pt : ∀ v, strictRuinProb P v c N X = 1 - ruinStepSurv lam μX c v := fun v ↦ by
    linarith [one_sub_strictRuinProb_eq_ruinStepSurv v hlam hT_meas h0 hΔ_indep hΔ_law hN
      hX_meas hX_indep hX_law h_indep hc]
  have h_meas : Measurable (fun v ↦ strictRuinProb P v c N X) := by
    rw [funext h_pt]
    exact measurable_const.sub (monotone_ruinStepSurv lam μX hlam c).measurable
  refine ⟨h_meas, fun v ↦ ?_⟩
  rw [h_pt v]; have hb := ruinStepSurv_bounds hlam μX c v
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

private lemma expMeasure_Iio_zero (r : ℝ) : (expMeasure r) (Set.Iio 0) = 0 :=
  measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le)
    (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

private lemma mix2_measureReal_Ioi {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {t : ℝ} (ht : 0 ≤ t) :
    ((a • expMeasure r₁) + (b • expMeasure r₂)).real (Set.Ioi t) =
      a.toReal * Real.exp (-(r₁ * t)) + b.toReal * Real.exp (-(r₂ * t)) := by
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha (measure_ne_top _ _))
      (ENNReal.mul_ne_top hb (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr₁ t,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr₂ t]
  simp only [ht, ↓reduceIte]

private lemma mix2_integral_pow {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (n : ℕ) :
    (∫ x, x ^ n ∂((a • expMeasure r₁) + (b • expMeasure r₂))) =
      a.toReal * ((Nat.factorial n : ℝ) / r₁ ^ n) +
        b.toReal * ((Nat.factorial n : ℝ) / r₂ ^ n) := by
  rw [integral_add_measure
      ((TauCeti.Probability.integrable_pow_expMeasure hr₁ n).smul_measure ha)
      ((TauCeti.Probability.integrable_pow_expMeasure hr₂ n).smul_measure hb),
    integral_smul_measure, integral_smul_measure,
    TauCeti.Probability.integral_pow_expMeasure hr₁ n,
    TauCeti.Probability.integral_pow_expMeasure hr₂ n]
  simp only [smul_eq_mul]

end Helpers

/-! ### Section 3.1: Theorem 1 and Remark 1 continuity estimates -/

section RuinContinuity

/-- **Theorem 1** (Section 3.1, eq. 7): weighted `L¹((0, ∞), (1 + u)^γ du)`
continuity estimate between two Cramér–Lundberg ultimate ruin probabilities `ψ₁` and `ψ₂`,
preserving the `(lam₁ / c)` factor multiplying the claim-tail perturbation integral. -/
theorem weightedDist_strictRuinProb_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ X₁ : ℕ → Ω₁ → ℝ} {N₂ : ℝ → Ω₂ → ℕ} {T₂ X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c γ : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂) (hc : 0 < c) (hγ : 0 ≤ γ)
    (h_mom₁ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μ₁)
    (h_mom₂ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μ₂)
    (h_contr₁ : lam₁ * weightedTailMoment γ μ₁ < c)
    (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) :
    weightedDist γ (fun u ↦ strictRuinProb P₁ u c N₁ X₁)
        (fun u ↦ strictRuinProb P₂ u c N₂ X₂) ≤
      (c / (c - lam₁ * weightedTailMoment γ μ₁)) *
        ((lam₁ / c) *
            (weightedDist (γ + 1) (fun t ↦ μ₁.real (Set.Ioi t))
                (fun t ↦ μ₂.real (Set.Ioi t)) / (γ + 1) +
              weightedDist γ (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) *
                ruinWeightedMoment γ P₂ c N₂ X₂) +
          (|lam₁ - lam₂| / c) * weightedTailMoment (γ + 1) μ₂ *
            (1 + ruinWeightedMoment γ P₂ c N₂ X₂)) := by
  let _ : IsProbabilityMeasure μ₁ := (hX₁_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure μ₂ := (hX₂_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hm₁_1 : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μ₁ :=
    integrable_abs_rpow_of_le (by linarith) (by linarith) h_mom₁
  have h_int₁ := integrable_abs_of_abs_rpow (by linarith) h_mom₁
  have h_int₂ := integrable_abs_of_abs_rpow (by linarith) h_mom₂
  have h_net₁ : claimLoadRatio lam₁ μ₁ c < 1 := by
    rw [claimLoadRatio_apply, div_lt_one hc]
    exact (mul_le_mul_of_nonneg_left (integral_le_weightedTailMoment h_supp₁ hγ hm₁_1)
      hlam₁.le).trans_lt h_contr₁
  let ψ₁ : ℝ → ℝ := fun u ↦ strictRuinProb P₁ u c N₁ X₁
  let ψ₂ : ℝ → ℝ := fun u ↦ strictRuinProb P₂ u c N₂ X₂
  have hψ₁_wint := integrableOn_ruinWeightedMoment hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
    hX₁_meas hX₁_indep hX₁_law h_indep₁ h_supp₁ h_pos₁ hc hγ h_mom₁ h_net₁
  have hψ₂_wint := integrableOn_ruinWeightedMoment hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
    hX₂_meas hX₂_indep hX₂_law h_indep₂ h_supp₂ h_pos₂ hc hγ h_mom₂ h_net₂
  obtain ⟨hψ₂_meas, hψ₂_b⟩ := strictRuinProb_meas_and_bounds hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law
    hN₂ hX₂_meas hX₂_indep hX₂_law h_indep₂ hc.le
  have h_fp : weightedDist γ ψ₁ ψ₂ =
      weightedDist γ (ruinRenewalOp lam₁ c μ₁ ψ₁) (ruinRenewalOp lam₂ c μ₂ ψ₂) := by
    rw [weightedDist_apply, weightedDist_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [ψ₁, ψ₂]
    rw [ruinRenewalOp_strictRuinProb hlam₁ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
        hX₁_meas hX₁_indep hX₁_law h_indep₁ h_supp₁ h_int₁ h_pos₁ hc h_net₁ hu.le,
      ruinRenewalOp_strictRuinProb hlam₂ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
        hX₂_meas hX₂_indep hX₂_law h_indep₂ h_supp₂ h_int₂ h_pos₂ hc h_net₂ hu.le]
  have h_tri : weightedDist γ ψ₁ ψ₂ ≤
      weightedDist γ (ruinRenewalOp lam₁ c μ₁ ψ₁) (ruinRenewalOp lam₁ c μ₁ ψ₂) +
        weightedDist γ (ruinRenewalOp lam₁ c μ₁ ψ₂) (ruinRenewalOp lam₂ c μ₂ ψ₂) := by
    rw [h_fp]
    exact weightedDist_triangle
      (integrableOn_weighted_abs_sub
        (integrableOn_weighted_ruinRenewalOp (lam := lam₁) (c := c) hγ h_mom₁ hψ₁_wint)
        (integrableOn_weighted_ruinRenewalOp (lam := lam₂) (c := c) hγ h_mom₂ hψ₂_wint)).1
      (integrableOn_weighted_abs_sub
        (integrableOn_weighted_ruinRenewalOp (lam := lam₁) (c := c) hγ h_mom₁ hψ₁_wint)
        (integrableOn_weighted_ruinRenewalOp (lam := lam₁) (c := c) hγ h_mom₁ hψ₂_wint))
      (integrableOn_weighted_abs_sub
        (integrableOn_weighted_ruinRenewalOp (lam := lam₁) (c := c) hγ h_mom₁ hψ₂_wint)
        (integrableOn_weighted_ruinRenewalOp (lam := lam₂) (c := c) hγ h_mom₂ hψ₂_wint))
  have h_contr_step := weightedDist_ruinRenewalOp_le hlam₁.le hc hγ hm₁_1 hψ₁_wint hψ₂_wint
  have h_pert_step := weightedDist_ruinRenewalOp_param_le (lam₂ := lam₂) hlam₁.le hc hγ
    h_mom₁ h_mom₂ hψ₂_meas (fun z ↦ (hψ₂_b z).1) (fun z ↦ (hψ₂_b z).2) hψ₂_wint
  rw [← ruinWeightedMoment_apply] at h_pert_step
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr h_contr₁)]
  have h_scale : c * ((1 - (lam₁ / c) * weightedTailMoment γ μ₁) * weightedDist γ ψ₁ ψ₂) =
      (c - lam₁ * weightedTailMoment γ μ₁) * weightedDist γ ψ₁ ψ₂ := by field_simp [hc.ne']
  rw [← h_scale]
  exact mul_le_mul_of_nonneg_left (by linarith [h_tri, h_contr_step, h_pert_step]) hc.le

/-- Whenever `lam₁ / c ≤ 1`, the paper's unscaled eq. (7) without the `(lam₁ / c)` multiplier
follows immediately from `weightedDist_strictRuinProb_le`. -/
theorem weightedDist_strictRuinProb_le_of_div_le_one {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ X₁ : ℕ → Ω₁ → ℝ} {N₂ : ℝ → Ω₂ → ℕ} {T₂ X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c γ : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂) (hc : 0 < c) (hγ : 0 ≤ γ)
    (h_mom₁ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μ₁)
    (h_mom₂ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μ₂)
    (h_contr₁ : lam₁ * weightedTailMoment γ μ₁ < c)
    (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1)
    (h_div : lam₁ / c ≤ 1) :
    weightedDist γ (fun u ↦ strictRuinProb P₁ u c N₁ X₁)
        (fun u ↦ strictRuinProb P₂ u c N₂ X₂) ≤
      (c / (c - lam₁ * weightedTailMoment γ μ₁)) *
        (weightedDist (γ + 1) (fun t ↦ μ₁.real (Set.Ioi t))
            (fun t ↦ μ₂.real (Set.Ioi t)) / (γ + 1) +
          weightedDist γ (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) *
            ruinWeightedMoment γ P₂ c N₂ X₂ +
          (|lam₁ - lam₂| / c) * weightedTailMoment (γ + 1) μ₂ *
            (1 + ruinWeightedMoment γ P₂ c N₂ X₂)) := by
  refine (weightedDist_strictRuinProb_le hlam₁ hlam₂ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
    hX₁_meas hX₁_indep hX₁_law h_indep₁ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
    hX₂_meas hX₂_indep hX₂_law h_indep₂ h_supp₁ h_supp₂ h_pos₁ h_pos₂ hc hγ
    h_mom₁ h_mom₂ h_contr₁ h_net₂).trans ?_
  have h_br : 0 ≤ weightedDist (γ + 1) (fun t ↦ μ₁.real (Set.Ioi t))
      (fun t ↦ μ₂.real (Set.Ioi t)) / (γ + 1) +
    weightedDist γ (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) *
      ruinWeightedMoment γ P₂ c N₂ X₂ :=
    add_nonneg (div_nonneg (weightedDist_nonneg _ _ _) (by linarith))
      (mul_nonneg (weightedDist_nonneg _ _ _) (ruinWeightedMoment_nonneg _ _ _ _ _))
  have h_mul := mul_le_of_le_one_left h_br h_div
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc.le (sub_pos.mpr h_contr₁).le)

/-- **Remark 1** (lines 252–258): specialization of `weightedDist_strictRuinProb_le` at `γ = 0`,
expressing the Kantorovich distance `∫_{u > 0} |ψ₁(u) - ψ₂(u)| du` in terms of `weightedDist 1`,
`kantorovichDist μ₁ μ₂`, `∫ x, x ^ 2 ∂μ₂`, `relativeSecurityLoading lam₂ μ₂ c`, `∫ x, x ∂μ₁`, and
`∫ x, x ∂μ₂`. -/
theorem kantorovichDist_strictRuinProb_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ X₁ : ℕ → Ω₁ → ℝ} {N₂ : ℝ → Ω₂ → ℕ} {T₂ X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂) (hc : 0 < c)
    (h_mom₁ : Integrable (fun x : ℝ ↦ x ^ 2) μ₁)
    (h_mom₂ : Integrable (fun x : ℝ ↦ x ^ 2) μ₂)
    (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1) (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) :
    weightedDist 0 (fun u ↦ strictRuinProb P₁ u c N₁ X₁)
        (fun u ↦ strictRuinProb P₂ u c N₂ X₂) ≤
      (c / (c - lam₁ * ∫ x, x ∂μ₁)) *
        ((lam₁ / c) *
            (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
              kantorovichDist μ₁ μ₂ *
                ((∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂))) +
          (|lam₁ - lam₂| / c) * ((∫ x, x ∂μ₂) + (∫ x, x ^ 2 ∂μ₂) / 2) *
            (1 + (∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂))) := by
  let _ : IsProbabilityMeasure μ₁ := (hX₁_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure μ₂ := (hX₂_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hm₁_rpow : Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μ₁ :=
    h_mom₁.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
  have hm₂_rpow : Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μ₂ :=
    h_mom₂.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
  have h_int₁ := integrable_abs_of_abs_rpow (by norm_num) hm₁_rpow
  have h_contr₁ : lam₁ * weightedTailMoment 0 μ₁ < c := by
    rw [weightedTailMoment_zero h_supp₁ h_int₁]
    exact (div_lt_one hc).mp (by rwa [claimLoadRatio_apply] at h_net₁)
  have h_thm := weightedDist_strictRuinProb_le hlam₁ hlam₂ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
    hX₁_meas hX₁_indep hX₁_law h_indep₁ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
    hX₂_meas hX₂_indep hX₂_law h_indep₂ h_supp₁ h_supp₂ h_pos₁ h_pos₂ hc le_rfl
    hm₁_rpow hm₂_rpow h_contr₁ h_net₂
  rwa [weightedTailMoment_zero h_supp₁ h_int₁, zero_add, div_one,
    ← weightedDist_cdf_eq_survival 0 μ₁ μ₂, weightedDist_zero_cdf_eq_kantorovichDist,
    ruinWeightedMoment_zero_eq_div_relativeSecurityLoading hlam₂ hT₂_meas h0₂ hΔ₂_indep
      hΔ₂_law hN₂ hX₂_meas hX₂_indep hX₂_law h_indep₂ h_supp₂ h_pos₂ hc h_mom₂ h_net₂,
    weightedTailMoment_one h_supp₂ h_mom₂] at h_thm

/-- Whenever `lam₁ / c ≤ 1`, Remark 1 holds without the `(lam₁ / c)` multiplier. -/
theorem kantorovichDist_strictRuinProb_le_of_div_le_one {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ X₁ : ℕ → Ω₁ → ℝ} {N₂ : ℝ → Ω₂ → ℕ} {T₂ X₂ : ℕ → Ω₂ → ℝ}
    {lam₁ lam₂ c : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam₁) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam₂) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂) (hc : 0 < c)
    (h_mom₁ : Integrable (fun x : ℝ ↦ x ^ 2) μ₁)
    (h_mom₂ : Integrable (fun x : ℝ ↦ x ^ 2) μ₂)
    (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1) (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1)
    (h_div : lam₁ / c ≤ 1) :
    weightedDist 0 (fun u ↦ strictRuinProb P₁ u c N₁ X₁)
        (fun u ↦ strictRuinProb P₂ u c N₂ X₂) ≤
      (c / (c - lam₁ * ∫ x, x ∂μ₁)) *
        (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
          kantorovichDist μ₁ μ₂ *
            ((∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂)) +
          (|lam₁ - lam₂| / c) * ((∫ x, x ∂μ₂) + (∫ x, x ^ 2 ∂μ₂) / 2) *
            (1 + (∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂))) := by
  refine (kantorovichDist_strictRuinProb_le hlam₁ hlam₂ hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁
    hX₁_meas hX₁_indep hX₁_law h_indep₁ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
    hX₂_meas hX₂_indep hX₂_law h_indep₂ h_supp₁ h_supp₂ h_pos₁ h_pos₂ hc
    h_mom₁ h_mom₂ h_net₁ h_net₂).trans ?_
  have h_sub : 0 < c - lam₁ * ∫ x, x ∂μ₁ :=
    sub_pos.mpr ((div_lt_one hc).mp (by rwa [claimLoadRatio_apply] at h_net₁))
  have h_θ₂ : 0 < relativeSecurityLoading lam₂ μ₂ c :=
    (relativeSecurityLoading_pos_iff hlam₂ h_pos₂ hc).mpr h_net₂
  have hk : 0 ≤ kantorovichDist μ₁ μ₂ := by
    rw [kantorovichDist_apply]; exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  have h_br : 0 ≤ weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
      kantorovichDist μ₁ μ₂ *
        ((∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂)) :=
    add_nonneg (weightedDist_nonneg _ _ _)
      (mul_nonneg hk (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)))
  have h_mul : (lam₁ / c) *
      (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
        kantorovichDist μ₁ μ₂ *
          ((∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂))) ≤
      weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
        kantorovichDist μ₁ μ₂ *
          ((∫ x, x ^ 2 ∂μ₂) / (2 * relativeSecurityLoading lam₂ μ₂ c * ∫ x, x ∂μ₂)) :=
    mul_le_of_le_one_left h_br h_div
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc.le h_sub.le)

end RuinContinuity

/-! ### Counterexample to the unedited display in eq. (7) and Remark 1 when `lam / c > 1` -/

section UneditedBoundCounterexample

private lemma canonical_cl_props {lam : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlam : 0 < lam) :
    let P := Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam).prod μ
    let T_arr : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1
    let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
    (∀ k, Measurable (T_arr k)) ∧
    (∀ ω, T_arr 0 ω = 0) ∧
    iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P ∧
    (∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P) ∧
    (∀ i, Measurable (X i)) ∧
    iIndepFun X P ∧
    (∀ i, HasLaw (X i) μ P) ∧
    IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have h_step : ∀ k (ω : ℕ → ℝ × ℝ),
      (∑ i ∈ Finset.range (k + 1), (ω i).1) - ∑ i ∈ Finset.range k, (ω i).1 = (ω k).1 :=
    fun k ω ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨fun k ↦ Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).fst,
    fun _ ↦ Finset.sum_range_zero _,
    ?_, fun k ↦ by
      simp_rw [h_step]
      exact (measurePreserving_fst.comp (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (expMeasure lam).prod μ) k)).hasLaw,
    fun i ↦ (measurable_pi_apply i).snd,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (expMeasure lam).prod μ)
      (X := fun _ p ↦ p.2) fun _ ↦ measurable_snd,
    fun i ↦ (measurePreserving_snd.comp (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (expMeasure lam).prod μ) i)).hasLaw,
    ?_⟩
  · simp_rw [h_step]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ (expMeasure lam).prod μ)
      (X := fun _ p ↦ p.1) fun _ ↦ measurable_fst
  · simp_rw [h_step]
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).fst).aemeasurable
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).snd).aemeasurable,
      Measure.infinitePi_map_pi _ (f := fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
      Measure.infinitePi_map_pi _ (f := fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)]
    simp only [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
    exact infinitePi_prod_map_arrowProdEquivProdArrow _ _

/-- **Counterexample to the unedited eq. (7) and Remark 1**: when `lam₁ / c > 1`
(`lam₁ = lam₂ = 10`, `c = 1`, `γ = 0`), omitting the `(lam₁ / c)` multiplier from `I₁` yields a
strict violation against both `ruinWeightedMoment 0 P₁ c N₁ X₁` and
`ruinWeightedMoment 0 P₂ c N₂ X₂`. -/
theorem exists_counterexample_unedited_weighted_ruin_bound :
    ∃ (μ₁ μ₂ : Measure ℝ) (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂)
      (lam₁ lam₂ c : ℝ),
      0 < lam₁ ∧ 0 < lam₂ ∧ 0 < c ∧
      μ₁ (Set.Iio 0) = 0 ∧ μ₂ (Set.Iio 0) = 0 ∧
      0 < ∫ x, x ∂μ₁ ∧ 0 < ∫ x, x ∂μ₂ ∧
      Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μ₁ ∧
      Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μ₂ ∧
      lam₁ * weightedTailMoment 0 μ₁ < c ∧
      lam₂ * weightedTailMoment 0 μ₂ < c ∧
      let P₁ := Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam₁).prod μ₁
      let P₂ := Measure.infinitePi fun _ : ℕ ↦ (expMeasure lam₂).prod μ₂
      let T_arr : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1
      let N := arrivalEpochCount T_arr
      let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
      (c / (c - lam₁ * weightedTailMoment 0 μ₁)) *
          (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
            kantorovichDist μ₁ μ₂ * ruinWeightedMoment 0 P₁ c N X +
            (|lam₁ - lam₂| / c) * weightedTailMoment 1 μ₂ *
              (1 + ruinWeightedMoment 0 P₁ c N X)) <
        weightedDist 0 (fun u ↦ strictRuinProb P₁ u c N X)
          (fun u ↦ strictRuinProb P₂ u c N X) ∧
      (c / (c - lam₁ * weightedTailMoment 0 μ₁)) *
          (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
            kantorovichDist μ₁ μ₂ * ruinWeightedMoment 0 P₂ c N X +
            (|lam₁ - lam₂| / c) * weightedTailMoment 1 μ₂ *
              (1 + ruinWeightedMoment 0 P₂ c N X)) <
        weightedDist 0 (fun u ↦ strictRuinProb P₁ u c N X)
          (fun u ↦ strictRuinProb P₂ u c N X) := by
  let _ : IsProbabilityMeasure (expMeasure 200) := isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ : Measure ℝ :=
    (ENNReal.ofReal (19 / 20) • expMeasure 200) + (ENNReal.ofReal (1 / 20) • expMeasure 1)
  let μ₂ : Measure ℝ := expMeasure 200
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    norm_num⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ := inferInstance
  have h_supp₁ : μ₁ (Set.Iio 0) = 0 := by
    simp [μ₁, expMeasure_Iio_zero 200, expMeasure_Iio_zero 1]
  have h_supp₂ : μ₂ (Set.Iio 0) = 0 := expMeasure_Iio_zero 200
  have h_mean₁ : (∫ x, x ∂μ₁) = 219 / 4000 := by
    have h := mix2_integral_pow (a := ENNReal.ofReal (19 / 20)) (b := ENNReal.ofReal (1 / 20))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by norm_num : (0 : ℝ) < 200) zero_lt_one 1
    simp only [pow_one, Nat.factorial, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 19 / 20),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 20)] at h
    linarith
  have h_mean₂ : (∫ x, x ∂μ₂) = 1 / 200 := by
    dsimp only [μ₂]; rw [TauCeti.Probability.integral_id_expMeasure (by norm_num)]; norm_num
  have h_sq₁_val : (∫ x, x ^ 2 ∂μ₁) = 40019 / 400000 := by
    have h := mix2_integral_pow (a := ENNReal.ofReal (19 / 20)) (b := ENNReal.ofReal (1 / 20))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by norm_num : (0 : ℝ) < 200) zero_lt_one 2
    simp only [Nat.factorial, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 19 / 20),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 20)] at h
    linarith
  have h_sq₂_val : (∫ x, x ^ 2 ∂μ₂) = 1 / 20000 := by
    dsimp only [μ₂]; rw [TauCeti.Probability.integral_sq_expMeasure (by norm_num)]; norm_num
  have h_sq_200 := TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 200) 2
  have h_sq₁_int : Integrable (fun x : ℝ ↦ x ^ 2) μ₁ :=
    (h_sq_200.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2).smul_measure
        ENNReal.ofReal_ne_top)
  have h_mom₁ : Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μ₁ :=
    h_sq₁_int.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
  have h_mom₂ : Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μ₂ :=
    h_sq_200.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
  have h_int₁ := integrable_abs_of_abs_rpow (by norm_num) h_mom₁
  have h_int₂ := integrable_abs_of_abs_rpow (by norm_num) h_mom₂
  have h_wtm₁ : weightedTailMoment 0 μ₁ = 219 / 4000 := by
    rw [weightedTailMoment_zero h_supp₁ h_int₁, h_mean₁]
  have h_wtm₂ : weightedTailMoment 0 μ₂ = 1 / 200 := by
    rw [weightedTailMoment_zero h_supp₂ h_int₂, h_mean₂]
  refine ⟨μ₁, μ₂, hμ₁_prob, hμ₂_prob, 10, 10, 1, by norm_num, by norm_num, zero_lt_one,
    h_supp₁, h_supp₂, by linarith, by linarith, h_mom₁, h_mom₂,
    by rw [h_wtm₁]; norm_num, by rw [h_wtm₂]; norm_num, ?_⟩
  dsimp only
  let _ : IsProbabilityMeasure (expMeasure 10) := isProbabilityMeasure_expMeasure (by norm_num)
  let _ : ∀ _ : ℕ, IsProbabilityMeasure ((expMeasure 10).prod μ₁) := fun _ ↦ inferInstance
  let _ : ∀ _ : ℕ, IsProbabilityMeasure ((expMeasure 10).prod μ₂) := fun _ ↦ inferInstance
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ (expMeasure 10).prod μ₁
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ (expMeasure 10).prod μ₂
  let T_arr : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, (ω i).1
  let N := arrivalEpochCount T_arr
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  obtain ⟨hT_meas, h0, hΔ₁_indep, hΔ₁_law, hX_meas, hX₁_indep, hX₁_law, h_indep₁⟩ :=
    canonical_cl_props (μ := μ₁) (by norm_num : (0 : ℝ) < 10)
  obtain ⟨_, _, hΔ₂_indep, hΔ₂_law, _, hX₂_indep, hX₂_law, h_indep₂⟩ :=
    canonical_cl_props (μ := μ₂) (by norm_num : (0 : ℝ) < 10)
  have hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t} :=
    fun t ω ↦ arrivalEpochCount_apply T_arr t ω
  have h_net₁ : claimLoadRatio 10 μ₁ 1 < 1 := by rw [claimLoadRatio_apply, h_mean₁]; norm_num
  have h_net₂ : claimLoadRatio 10 μ₂ 1 < 1 := by rw [claimLoadRatio_apply, h_mean₂]; norm_num
  have h_rwm₁ : ruinWeightedMoment 0 P₁ 1 N X = 40019 / 36200 := by
    rw [ruinWeightedMoment_zero (by norm_num) hT_meas h0 hΔ₁_indep hΔ₁_law hN
      hX_meas hX₁_indep hX₁_law h_indep₁ h_supp₁ (by linarith) zero_lt_one h_sq₁_int h_net₁,
      h_sq₁_val, h_mean₁]; norm_num
  have h_rwm₂ : ruinWeightedMoment 0 P₂ 1 N X = 1 / 3800 := by
    rw [ruinWeightedMoment_zero (by norm_num) hT_meas h0 hΔ₂_indep hΔ₂_law hN
      hX_meas hX₂_indep hX₂_law h_indep₂ h_supp₂ (by linarith) zero_lt_one h_sq_200 h_net₂,
      h_sq₂_val, h_mean₂]; norm_num
  have hψ₁_int : IntegrableOn (fun u ↦ strictRuinProb P₁ u 1 N X) (Set.Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_ruinWeightedMoment (by norm_num) hT_meas h0 hΔ₁_indep hΔ₁_law hN
        hX_meas hX₁_indep hX₁_law h_indep₁ h_supp₁ (by linarith) zero_lt_one le_rfl h_mom₁ h_net₁
  have hψ₂_int : IntegrableOn (fun u ↦ strictRuinProb P₂ u 1 N X) (Set.Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_ruinWeightedMoment (by norm_num) hT_meas h0 hΔ₂_indep hΔ₂_law hN
        hX_meas hX₂_indep hX₂_law h_indep₂ h_supp₂ (by linarith) zero_lt_one le_rfl h_mom₂ h_net₂
  have h_lhs_gt : (1 : ℝ) < weightedDist 0 (fun u ↦ strictRuinProb P₁ u 1 N X)
      (fun u ↦ strictRuinProb P₂ u 1 N X) := by
    have h_diff_eq : (∫ u in Set.Ioi (0 : ℝ),
        (strictRuinProb P₁ u 1 N X - strictRuinProb P₂ u 1 N X)) = 40019 / 36200 - 1 / 3800 := by
      rw [integral_sub hψ₁_int hψ₂_int]
      simpa only [ruinWeightedMoment_apply, Real.rpow_zero, one_mul] using
        congrArg₂ (· - ·) h_rwm₁ h_rwm₂
    have h_le_abs : (∫ u in Set.Ioi (0 : ℝ),
        (strictRuinProb P₁ u 1 N X - strictRuinProb P₂ u 1 N X)) ≤
        weightedDist 0 (fun u ↦ strictRuinProb P₁ u 1 N X)
          (fun u ↦ strictRuinProb P₂ u 1 N X) := by
      rw [weightedDist_apply]
      exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq
        (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Real.rpow_zero]))
    linarith
  have h_surv_diff : ∀ t ≥ 0,
      μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t) =
        (1 / 20 : ℝ) * (Real.exp (-(1 * t)) - Real.exp (-(200 * t))) ∧
      0 ≤ μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t) := fun t ht ↦ by
    have h1 := mix2_measureReal_Ioi (a := ENNReal.ofReal (19 / 20)) (b := ENNReal.ofReal (1 / 20))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by norm_num : (0 : ℝ) < 200) zero_lt_one ht
    have h2 : μ₂.real (Set.Ioi t) = Real.exp (-(200 * t)) := by
      dsimp only [μ₂]; rw [TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) t]
      simp only [ht, ↓reduceIte]
    have h_eq : μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t) =
        (1 / 20 : ℝ) * (Real.exp (-(1 * t)) - Real.exp (-(200 * t))) := by
      dsimp only [μ₁]; rw [h1, h2, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]; ring
    exact ⟨h_eq, by
      rw [h_eq]; have := Real.exp_le_exp.mpr (by linarith : -(200 * t) ≤ -(1 * t)); linarith⟩
  have h_kdist_le : kantorovichDist μ₁ μ₂ ≤ 1 / 20 := by
    rw [kantorovichDist_eq_survival,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun t ↦ μ₁.real (Set.Ioi t) - μ₂.real (Set.Ioi t))
        (fun t (ht : 0 < t) ↦ abs_of_nonneg (h_surv_diff t ht.le).2),
      integral_sub (integrableOn_Ioi_measureReal_Ioi h_int₁ 0)
        (integrableOn_Ioi_measureReal_Ioi h_int₂ 0),
      setIntegral_Ioi_zero_measureReal_Ioi h_supp₁ h_int₁,
      setIntegral_Ioi_zero_measureReal_Ioi h_supp₂ h_int₂, h_mean₁, h_mean₂]
    norm_num
  have h_wdist1_le : weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) ≤
      1 / 10 := by
    have hm1_2 : Integrable (fun z : ℝ ↦ |z| ^ ((1 : ℝ) + 1)) μ₁ :=
      h_sq₁_int.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
    have hm2_2 : Integrable (fun z : ℝ ↦ |z| ^ ((1 : ℝ) + 1)) μ₂ :=
      h_sq_200.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
    rw [weightedDist_apply,
      setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
          (1 + t) ^ (1 : ℝ) * μ₁.real (Set.Ioi t) - (1 + t) ^ (1 : ℝ) * μ₂.real (Set.Ioi t))
        (fun t (ht : 0 < t) ↦ by
          dsimp only; rw [abs_of_nonneg (h_surv_diff t ht.le).2, mul_sub]),
      integral_sub (integrableOn_weightedTail zero_le_one hm1_2)
        (integrableOn_weightedTail zero_le_one hm2_2),
      ← weightedTailMoment_apply, ← weightedTailMoment_apply,
      weightedTailMoment_one h_supp₁ h_sq₁_int, weightedTailMoment_one h_supp₂ h_sq_200,
      h_mean₁, h_mean₂, h_sq₁_val, h_sq₂_val]
    norm_num
  have h_rhs₁_lt : (1 / (1 - 10 * weightedTailMoment 0 μ₁)) *
      (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
        kantorovichDist μ₁ μ₂ * ruinWeightedMoment 0 P₁ 1 N X +
        (|(10 : ℝ) - 10| / 1) * weightedTailMoment 1 μ₂ *
          (1 + ruinWeightedMoment 0 P₁ 1 N X)) < 1 := by
    rw [h_wtm₁, h_rwm₁, sub_self, abs_zero, zero_div, zero_mul, zero_mul, add_zero]
    nlinarith [h_wdist1_le, h_kdist_le]
  have h_rhs₂_lt : (1 / (1 - 10 * weightedTailMoment 0 μ₁)) *
      (weightedDist 1 (fun t ↦ μ₁.real (Set.Ioi t)) (fun t ↦ μ₂.real (Set.Ioi t)) +
        kantorovichDist μ₁ μ₂ * ruinWeightedMoment 0 P₂ 1 N X +
        (|(10 : ℝ) - 10| / 1) * weightedTailMoment 1 μ₂ *
          (1 + ruinWeightedMoment 0 P₂ 1 N X)) < 1 := by
    rw [h_wtm₁, h_rwm₂, sub_self, abs_zero, zero_div, zero_mul, zero_mul, add_zero]
    nlinarith [h_wdist1_le, h_kdist_le]
  exact ⟨h_rhs₁_lt.trans h_lhs_gt, h_rhs₂_lt.trans h_lhs_gt⟩

end UneditedBoundCounterexample

/-! ### Section 3.1, Example 1 (Table 1, lines 262–338) -/

section HyperexponentialExample1

/-- Hyperexponential mixture claim-size law `(1/2) Exp(5/4) + (1/2) Exp(5/6)` from Example 1
(line 265 of `arXiv:2511.12218v1`), with survival tail `(1/2) e^{-5t/4} + (1/2) e^{-5t/6}` and
mean `1`. -/
def hyperexpExample1Law : Measure ℝ :=
  (ENNReal.ofReal (1 / 2) • expMeasure (5 / 4)) + (ENNReal.ofReal (1 / 2) • expMeasure (5 / 6))

/-- `hyperexpExample1Law` is a probability measure. -/
theorem isProbabilityMeasure_hyperexpExample1Law : IsProbabilityMeasure hyperexpExample1Law := by
  let _ : IsProbabilityMeasure (expMeasure (5 / 4)) := isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (5 / 6)) := isProbabilityMeasure_expMeasure (by norm_num)
  exact ⟨by
    simp only [hyperexpExample1Law, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩

/-- `hyperexpExample1Law` is supported on `[0, ∞)`. -/
theorem hyperexpExample1Law_Iio_zero : hyperexpExample1Law (Set.Iio 0) = 0 := by
  simp [hyperexpExample1Law, expMeasure_Iio_zero (5 / 4), expMeasure_Iio_zero (5 / 6)]

private lemma integrable_pow_hyperexpExample1Law (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) hyperexpExample1Law :=
  ((TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 5 / 4) n).smul_measure
    ENNReal.ofReal_ne_top).add_measure
    ((TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 5 / 6) n).smul_measure
      ENNReal.ofReal_ne_top)

/-- Moments of `hyperexpExample1Law`: `E X = 1`, `E X^2 = 52 / 25`, `E X^3 = 168 / 25`. -/
theorem moments_hyperexpExample1Law :
    (∫ x, x ∂hyperexpExample1Law) = 1 ∧
      (∫ x, x ^ 2 ∂hyperexpExample1Law) = 52 / 25 ∧
      (∫ x, x ^ 3 ∂hyperexpExample1Law) = 168 / 25 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := mix2_integral_pow (a := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal (1 / 2))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 6) 1
    dsimp only [hyperexpExample1Law]
    norm_num [pow_one, Nat.factorial,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  · have h := mix2_integral_pow (a := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal (1 / 2))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 6) 2
    dsimp only [hyperexpExample1Law]
    norm_num [Nat.factorial,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  · have h := mix2_integral_pow (a := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal (1 / 2))
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 6) 3
    dsimp only [hyperexpExample1Law]
    norm_num [Nat.factorial,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith

private lemma integral_add_one_cube_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ ↦ x) μ) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (h3 : Integrable (fun x : ℝ ↦ x ^ 3) μ) :
    (∫ x, (x + 1) ^ ((2 : ℝ) + 1) ∂μ) =
      (∫ x, x ^ 3 ∂μ) + 3 * (∫ x, x ^ 2 ∂μ) + 3 * (∫ x, x ∂μ) + 1 := by
  have h_eq : (fun x : ℝ ↦ (x + 1) ^ ((2 : ℝ) + 1)) =
      fun x : ℝ ↦ x ^ 3 + (3 * x ^ 2 + (3 * x + 1)) := by
    ext x; rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
  rw [h_eq,
    integral_add (f := fun x ↦ x ^ 3) (g := fun x ↦ 3 * x ^ 2 + (3 * x + 1))
      h3 ((h2.const_mul 3).add ((h1.const_mul 3).add (integrable_const 1))),
    integral_add (f := fun x ↦ 3 * x ^ 2) (g := fun x ↦ 3 * x + 1)
      (h2.const_mul 3) ((h1.const_mul 3).add (integrable_const 1)),
    integral_add (f := fun x ↦ 3 * x) (g := fun _ ↦ (1 : ℝ))
      (h1.const_mul 3) (integrable_const 1),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- Weighted tail moments of `hyperexpExample1Law` at `γ = 0, 1, 2`. -/
theorem weightedTailMoment_hyperexpExample1Law :
    weightedTailMoment 0 hyperexpExample1Law = 1 ∧
      weightedTailMoment 1 hyperexpExample1Law = 51 / 25 ∧
      weightedTailMoment 2 hyperexpExample1Law = 133 / 25 := by
  let _ : IsProbabilityMeasure hyperexpExample1Law := isProbabilityMeasure_hyperexpExample1Law
  have h1 : Integrable (fun x : ℝ ↦ x) hyperexpExample1Law := by
    simpa only [pow_one] using integrable_pow_hyperexpExample1Law 1
  have h2 := integrable_pow_hyperexpExample1Law 2
  have h3 := integrable_pow_hyperexpExample1Law 3
  have hm3 : Integrable (fun x : ℝ ↦ |x| ^ ((2 : ℝ) + 1)) hyperexpExample1Law :=
    h3.norm.congr (ae_of_all _ fun x ↦ by
      dsimp only
      rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, abs_pow])
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedTailMoment_zero hyperexpExample1Law_Iio_zero
      (by simpa [Real.norm_eq_abs] using h1.norm), moments_hyperexpExample1Law.1]
  · rw [weightedTailMoment_one hyperexpExample1Law_Iio_zero h2,
      moments_hyperexpExample1Law.1, moments_hyperexpExample1Law.2.1]; norm_num
  · rw [weightedTailMoment_eq_moment hyperexpExample1Law_Iio_zero (by norm_num) hm3,
      integral_add_one_cube_eq h1 h2 h3, moments_hyperexpExample1Law.2.2,
      moments_hyperexpExample1Law.2.1, moments_hyperexpExample1Law.1]
    norm_num

/-- Weighted tail moments of `expMeasure 1` at `γ = 0, 1, 2`. -/
theorem weightedTailMoment_expMeasure_one :
    weightedTailMoment 0 (expMeasure 1) = 1 ∧
      weightedTailMoment 1 (expMeasure 1) = 2 ∧
      weightedTailMoment 2 (expMeasure 1) = 5 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have h2 := TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2
  have h3 := TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 3
  have h_supp := expMeasure_Iio_zero 1
  have hm3 : Integrable (fun x : ℝ ↦ |x| ^ ((2 : ℝ) + 1)) (expMeasure 1) :=
    h3.norm.congr (ae_of_all _ fun x ↦ by
      dsimp only
      rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, abs_pow])
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedTailMoment_zero h_supp (by simpa [Real.norm_eq_abs] using h1.norm),
      TauCeti.Probability.integral_id_expMeasure zero_lt_one]; norm_num
  · rw [weightedTailMoment_one h_supp h2,
      TauCeti.Probability.integral_id_expMeasure zero_lt_one,
      TauCeti.Probability.integral_sq_expMeasure zero_lt_one]; norm_num
  · rw [weightedTailMoment_eq_moment h_supp (by norm_num) hm3,
      integral_add_one_cube_eq h1 h2 h3,
      TauCeti.Probability.integral_pow_expMeasure zero_lt_one 3,
      TauCeti.Probability.integral_sq_expMeasure zero_lt_one,
      TauCeti.Probability.integral_id_expMeasure zero_lt_one]
    simp only [Nat.factorial]; norm_num

private lemma integrable_abs_rpow_of_nat_dom {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ}
    (hp : 0 ≤ p) (hk : Integrable (fun x : ℝ ↦ x ^ ⌈p⌉₊) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ := by
  refine (hk.norm.add (integrable_const 1)).mono'
    (measurable_id.norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖|x| ^ p‖ ≤ ‖x ^ ⌈p⌉₊‖ + 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · exact ((Real.rpow_le_rpow (abs_nonneg x) hx1 hp).trans_eq (Real.one_rpow _)).trans
      (by linarith [pow_nonneg (abs_nonneg x) ⌈p⌉₊])
  · rw [← Real.rpow_natCast]
    linarith [Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil p)]

/-- Unique survival-tail crossing point `t₀ > 0` (`y₀ = Real.exp (-t₀ / 12) ∈ [5/6, 7/8]`) and
exact closed-form Kantorovich and `γ = 1` weighted distances between `hyperexpExample1Law` and
`expMeasure 1` in Example 1. -/
theorem exists_crossing_hyperexpExample1_expMeasure_one :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      let Δ : ℝ → ℝ := fun t ↦
        hyperexpExample1Law.real (Set.Ioi t) - (expMeasure 1).real (Set.Ioi t)
      let y₀ : ℝ := Real.exp (-t₀ / 12)
      y₀ ∈ Set.Icc (5 / 6 : ℝ) (7 / 8) ∧
      y₀ ^ 4 + y₀ ^ 3 + y₀ ^ 2 - y₀ - 1 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) t₀, Δ t < 0) ∧
      Δ t₀ = 0 ∧
      (∀ t ∈ Set.Ioi t₀, 0 < Δ t) ∧
      kantorovichDist hyperexpExample1Law (expMeasure 1) =
        (4 / 5 : ℝ) * Real.exp (-(5 / 4) * t₀) +
          (6 / 5 : ℝ) * Real.exp (-(5 / 6) * t₀) - 2 * Real.exp (-t₀) ∧
      weightedDist 1 (fun t ↦ hyperexpExample1Law.real (Set.Ioi t))
          (fun t ↦ (expMeasure 1).real (Set.Ioi t)) =
        1 / 25 - 2 * ∫ t in Set.Ioo (0 : ℝ) t₀, (1 + t) * Δ t := by
  let _ : IsProbabilityMeasure hyperexpExample1Law := isProbabilityMeasure_hyperexpExample1Law
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P : ℝ → ℝ := fun y ↦ y ^ 4 + y ^ 3 + y ^ 2 - y - 1
  have hP_lo : P (5 / 6) ≤ 0 := by dsimp only [P]; norm_num
  have hP_hi : 0 ≤ P (7 / 8) := by dsimp only [P]; norm_num
  obtain ⟨y₀, hy₀_mem, hy₀_root⟩ := intermediate_value_Icc (by norm_num : (5 / 6 : ℝ) ≤ 7 / 8)
    (by dsimp only [P]; fun_prop : ContinuousOn P (Set.Icc (5 / 6) (7 / 8))) ⟨hP_lo, hP_hi⟩
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (by norm_num) hy₀_mem.1
  have hy₀_lt_one : y₀ < 1 := lt_of_le_of_lt hy₀_mem.2 (by norm_num)
  have hP_mono : StrictMonoOn P (Set.Ici (1 / 2 : ℝ)) := by
    intro a ha b hb hab
    have h_fac : P b - P a = (b - a) *
        ((b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) + (b ^ 2 + b * a + a ^ 2) + (b + a) - 1) := by
      dsimp only [P]; ring
    have ha0 : 0 ≤ a := le_trans (by norm_num) ha
    have hb0 : 0 ≤ b := le_trans (by norm_num) hb
    have h_pos_fac : 0 <
        (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) + (b ^ 2 + b * a + a ^ 2) + (b + a) - 1 := by
      nlinarith [show 1 / 2 ≤ a from ha, show 1 / 2 ≤ b from hb, sq_nonneg a, sq_nonneg b,
        mul_nonneg ha0 hb0, mul_nonneg (sq_nonneg a) ha0, mul_nonneg (sq_nonneg b) hb0]
    linarith [mul_pos (sub_pos.mpr hab) h_pos_fac]
  let t₀ : ℝ := -12 * Real.log y₀
  have ht₀_pos : 0 < t₀ := by
    have := Real.log_neg hy₀_pos hy₀_lt_one; dsimp only [t₀]; linarith
  have hy₀_eq : Real.exp (-t₀ / 12) = y₀ := by
    rw [show -t₀ / 12 = Real.log y₀ by dsimp only [t₀]; ring, Real.exp_log hy₀_pos]
  let Δ : ℝ → ℝ := fun t ↦
    hyperexpExample1Law.real (Set.Ioi t) - (expMeasure 1).real (Set.Ioi t)
  have hΔ_fac : ∀ t ≥ 0,
      Δ t = (1 / 2 : ℝ) * (Real.exp (-t / 12)) ^ 10 *
        (Real.exp (-t / 12) - 1) * P (Real.exp (-t / 12)) := fun t ht ↦ by
    dsimp only [Δ, P, hyperexpExample1Law]
    rw [mix2_measureReal_Ioi (a := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal (1 / 2))
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 6) ht,
      TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one t]
    simp only [ht, ↓reduceIte, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have he15 : Real.exp (-(5 / 4 * t)) = (Real.exp (-t / 12)) ^ 15 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he10 : Real.exp (-(5 / 6 * t)) = (Real.exp (-t / 12)) ^ 10 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he12 : Real.exp (-(1 * t)) = (Real.exp (-t / 12)) ^ 12 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [he15, he10, he12]; ring
  have hΔ_neg : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, Δ t < 0 := fun t ⟨ht0, htt₀⟩ ↦ by
    rw [hΔ_fac t ht0.le]
    set y := Real.exp (-t / 12)
    have hy_pos : 0 < y := Real.exp_pos _
    have hy_lt1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hy₀_lt_y : y₀ < y := by rw [← hy₀_eq]; exact Real.exp_lt_exp.mpr (by linarith)
    have hPy_pos : 0 < P y := by
      rw [← hy₀_root]
      exact hP_mono (le_trans (by norm_num) hy₀_mem.1)
        (le_trans (by norm_num) (hy₀_mem.1.trans hy₀_lt_y.le)) hy₀_lt_y
    nlinarith [mul_pos (by positivity : 0 < (1 / 2 : ℝ) * y ^ 10) hPy_pos]
  have hΔ_zero : Δ t₀ = 0 := by rw [hΔ_fac t₀ ht₀_pos.le, hy₀_eq, hy₀_root, mul_zero]
  have hΔ_pos : ∀ t ∈ Set.Ioi t₀, 0 < Δ t := fun t (htt₀ : t₀ < t) ↦ by
    rw [hΔ_fac t (ht₀_pos.trans htt₀).le]
    set y := Real.exp (-t / 12)
    have hy_pos : 0 < y := Real.exp_pos _
    have hy_lt1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hy_lt_y₀ : y < y₀ := by rw [← hy₀_eq]; exact Real.exp_lt_exp.mpr (by linarith)
    have hPy_neg : P y < 0 := by
      by_cases hy_half : 1 / 2 ≤ y
      · rw [← hy₀_root]; exact hP_mono hy_half (le_trans (by norm_num) hy₀_mem.1) hy_lt_y₀
      · rw [not_le] at hy_half; dsimp only [P]
        nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) hy_pos.le]
    nlinarith [mul_pos (by positivity : 0 < (1 / 2 : ℝ) * y ^ 10) (neg_pos.mpr hPy_neg)]
  have h_split_γ : ∀ γ : ℝ, 0 ≤ γ →
      weightedDist γ (fun t ↦ hyperexpExample1Law.real (Set.Ioi t))
          (fun t ↦ (expMeasure 1).real (Set.Ioi t)) =
        (weightedTailMoment γ hyperexpExample1Law - weightedTailMoment γ (expMeasure 1)) -
          2 * ∫ t in Set.Ioo (0 : ℝ) t₀, (1 + t) ^ γ * Δ t := fun γ hγ ↦ by
    have hm1 := integrable_abs_rpow_of_nat_dom (by linarith)
      (integrable_pow_hyperexpExample1Law ⌈γ + 1⌉₊)
    have hm2 := integrable_abs_rpow_of_nat_dom (by linarith)
      (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one ⌈γ + 1⌉₊)
    have ht1 := integrableOn_weightedTail hγ hm1
    have ht2 := integrableOn_weightedTail hγ hm2
    have h_sub_int : IntegrableOn (fun t ↦ (1 + t) ^ γ * Δ t) (Set.Ioi 0) :=
      (ht1.sub ht2).congr ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        simp only [Pi.sub_apply, Δ]; ring)
    have h_abs_int := integrableOn_weighted_survival_diff hγ hm1 hm2
    have h_ioc_sub := h_sub_int.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) t₀ ⊆ Set.Ioi 0)
    have h_ioi_sub := h_sub_int.mono_set (Set.Ioi_subset_Ioi ht₀_pos.le)
    have h_ioc_abs := h_abs_int.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) t₀ ⊆ Set.Ioi 0)
    have h_ioi_abs := h_abs_int.mono_set (Set.Ioi_subset_Ioi ht₀_pos.le)
    have h_ioo_abs : (∫ t in Set.Ioo (0 : ℝ) t₀, (1 + t) ^ γ * |Δ t|) =
        -∫ t in Set.Ioo (0 : ℝ) t₀, (1 + t) ^ γ * Δ t := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [abs_of_neg (hΔ_neg t ht)]; ring
    have h_ioi_eq : (∫ t in Set.Ioi t₀, (1 + t) ^ γ * |Δ t|) =
        ∫ t in Set.Ioi t₀, (1 + t) ^ γ * Δ t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos (hΔ_pos t ht)]
    have h_mom_sub :
        weightedTailMoment γ hyperexpExample1Law - weightedTailMoment γ (expMeasure 1) =
          ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * Δ t := by
      rw [weightedTailMoment_apply, weightedTailMoment_apply, ← integral_sub ht1 ht2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [Δ]; ring
    rw [weightedDist_apply, h_mom_sub, ← Set.Ioc_union_Ioi_eq_Ioi ht₀_pos.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h_ioc_abs h_ioi_abs,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h_ioc_sub h_ioi_sub]
    simp_rw [integral_Ioc_eq_integral_Ioo]
    dsimp only [Δ] at h_ioo_abs h_ioi_eq ⊢
    rw [h_ioo_abs, h_ioi_eq]; ring
  refine ⟨t₀, ht₀_pos, ?_⟩
  dsimp only; rw [hy₀_eq]
  refine ⟨hy₀_mem, hy₀_root, hΔ_neg, hΔ_zero, hΔ_pos, ?_, ?_⟩
  · rw [← weightedDist_zero_cdf_eq_kantorovichDist, weightedDist_cdf_eq_survival,
      h_split_γ 0 le_rfl, weightedTailMoment_hyperexpExample1Law.1,
      weightedTailMoment_expMeasure_one.1, sub_self, zero_sub]
    have h_int_Δ : (∫ t in Set.Ioo (0 : ℝ) t₀, (1 + t) ^ (0 : ℝ) * Δ t) =
        -(2 / 5 : ℝ) * Real.exp (-(5 / 4) * t₀) -
          (3 / 5 : ℝ) * Real.exp (-(5 / 6) * t₀) + Real.exp (-t₀) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀_pos.le,
        intervalIntegral.integral_congr (g := fun t ↦
          (1 / 2 : ℝ) * Real.exp (-(5 / 4) * t) +
            ((1 / 2 : ℝ) * Real.exp (-(5 / 6) * t) - Real.exp (-(1 : ℝ) * t)))
          (fun t ht ↦ by
            rw [Set.uIcc_of_le ht₀_pos.le] at ht
            simp only [Real.rpow_zero, one_mul, Δ, hyperexpExample1Law]
            rw [mix2_measureReal_Ioi (a := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal (1 / 2))
                ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
                (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 6) ht.1,
              TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one t]
            simp only [ht.1, ↓reduceIte, neg_mul,
              ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            ring),
        intervalIntegral.integral_add
          ((Continuous.intervalIntegrable (by fun_prop) 0 t₀).const_mul _)
          (((Continuous.intervalIntegrable (by fun_prop) 0 t₀).const_mul _).sub
            (Continuous.intervalIntegrable (by fun_prop) 0 t₀)),
        intervalIntegral.integral_sub
          ((Continuous.intervalIntegrable (by fun_prop) 0 t₀).const_mul _)
          (Continuous.intervalIntegrable (by fun_prop) 0 t₀),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        TauCeti.integral_exp_mul (by norm_num : (-(5 / 4 : ℝ)) ≠ 0),
        TauCeti.integral_exp_mul (by norm_num : (-(5 / 6 : ℝ)) ≠ 0),
        TauCeti.integral_exp_mul (by norm_num : (-(1 : ℝ)) ≠ 0)]
      simp only [mul_zero, Real.exp_zero, neg_one_mul]; ring
    rw [h_int_Δ]; ring
  · rw [h_split_γ 1 zero_le_one, weightedTailMoment_hyperexpExample1Law.2.1,
      weightedTailMoment_expMeasure_one.2.1]
    simp only [Real.rpow_one, Δ]; ring

/-- **Table 1 specialization** (Section 3.1, Example 1, lines 262–338): Theorem 1 instantiated
to `μ₁ = hyperexpExample1Law`, `μ₂ = expMeasure 1`, and equal arrival intensities
`lam₁ = lam₂ = lam` across all twelve parameter triples `(γ, lam, c)` with `γ ∈ {0, 1}`,
`lam ∈ {5/6, 10/11}`, and `c ∈ {3, 5, 7}`. -/
theorem hyperexpExample1_table1_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ X₁ : ℕ → Ω₁ → ℝ} {N₂ : ℝ → Ω₂ → ℕ} {T₂ X₂ : ℕ → Ω₂ → ℝ}
    {γ lam c : ℝ}
    (hγ_case : γ = 0 ∨ γ = 1) (hlam_case : lam = 5 / 6 ∨ lam = 10 / 11)
    (hc_case : c = 3 ∨ c = 5 ∨ c = 7)
    (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) hyperexpExample1Law P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) (expMeasure 1) P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂) :
    weightedDist γ (fun u ↦ strictRuinProb P₁ u c N₁ X₁)
        (fun u ↦ strictRuinProb P₂ u c N₂ X₂) ≤
      (c / (c - lam * weightedTailMoment γ hyperexpExample1Law)) *
        ((lam / c) *
          (weightedDist (γ + 1) (fun t ↦ hyperexpExample1Law.real (Set.Ioi t))
              (fun t ↦ (expMeasure 1).real (Set.Ioi t)) / (γ + 1) +
            weightedDist γ (fun t ↦ hyperexpExample1Law.real (Set.Ioi t))
                (fun t ↦ (expMeasure 1).real (Set.Ioi t)) *
              ruinWeightedMoment γ P₂ c N₂ X₂)) := by
  let _ : IsProbabilityMeasure hyperexpExample1Law := isProbabilityMeasure_hyperexpExample1Law
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlam_pos : 0 < lam := by rcases hlam_case with rfl | rfl <;> norm_num
  have hc_pos : 0 < c := by rcases hc_case with rfl | rfl | rfl <;> norm_num
  have hγ_nn : 0 ≤ γ := by rcases hγ_case with rfl | rfl <;> norm_num
  have hm₁ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) hyperexpExample1Law := by
    rcases hγ_case with rfl | rfl
    · exact (integrable_pow_hyperexpExample1Law 2).congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
    · exact (integrable_pow_hyperexpExample1Law 3).norm.congr (ae_of_all _ fun z ↦ by
        dsimp only
        rw [show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, abs_pow])
  have hm₂ : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) (expMeasure 1) := by
    rcases hγ_case with rfl | rfl
    · exact (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2).congr
        (ae_of_all _ fun z ↦ by norm_num [sq_abs])
    · exact (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 3).norm.congr
        (ae_of_all _ fun z ↦ by
          dsimp only
          rw [show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, abs_pow])
  have h_contr₁ : lam * weightedTailMoment γ hyperexpExample1Law < c := by
    rcases hγ_case with rfl | rfl
    · rw [weightedTailMoment_hyperexpExample1Law.1]
      rcases hlam_case with rfl | rfl <;> rcases hc_case with rfl | rfl | rfl <;> norm_num
    · rw [weightedTailMoment_hyperexpExample1Law.2.1]
      rcases hlam_case with rfl | rfl <;> rcases hc_case with rfl | rfl | rfl <;> norm_num
  have h_net₂ : claimLoadRatio lam (expMeasure 1) c < 1 := by
    rw [claimLoadRatio_apply, TauCeti.Probability.integral_id_expMeasure zero_lt_one]
    rcases hlam_case with rfl | rfl <;> rcases hc_case with rfl | rfl | rfl <;> norm_num
  have h_res := weightedDist_strictRuinProb_le hlam_pos hlam_pos hT₁_meas h0₁ hΔ₁_indep hΔ₁_law
    hN₁ hX₁_meas hX₁_indep hX₁_law h_indep₁ hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂
    hX₂_meas hX₂_indep hX₂_law h_indep₂ hyperexpExample1Law_Iio_zero
    (expMeasure_Iio_zero 1)
    (by rw [moments_hyperexpExample1Law.1]; exact zero_lt_one)
    (by rw [TauCeti.Probability.integral_id_expMeasure zero_lt_one]; norm_num)
    hc_pos hγ_nn hm₁ hm₂ h_contr₁ h_net₂
  simpa only [sub_self, abs_zero, zero_div, zero_mul, add_zero] using h_res

end HyperexponentialExample1

end Papers.arxiv_2511_12218

end
