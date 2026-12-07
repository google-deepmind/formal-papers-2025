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

public import Papers.arxiv_2511_12218.WeightedRuinMetrics

import PaperLib.Probability.Renewal.PollaczekKhinchine.Ruin
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Classical Ruin Renewal Equation, Operator Contraction, and Weighted Ruin Moments

This module formalizes the defective renewal equation for the classical ruin probability, the
contractive renewal operator `ruinRenewalOp` on weighted `L¹` spaces, and the moment bounds for
maximal aggregate loss in Section 3.1 (eqs. 8–10)
of Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other ruin-related
quantities"* (`arXiv:2511.12218v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».strictRuinProb_eq_renewal`,
  `Papers.«arxiv-2511.12218».ruinRenewalOp`,
  `Papers.«arxiv-2511.12218».ruinRenewalOp_strictRuinProb`,
  `Papers.«arxiv-2511.12218».integrableOn_weighted_ruinRenewalOp`,
  `Papers.«arxiv-2511.12218».weightedDist_ruinRenewalOp_le`,
  `Papers.«arxiv-2511.12218».integrableOn_ruinWeightedMoment`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment_le`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment_zero`,
  `Papers.«arxiv-2511.12218».ruinWeightedMoment_zero_eq_div_relativeSecurityLoading`.

## Source correspondence

* Section 3.1, eqs. (8)–(10) (lines 140–171, 255):
  `strictRuinProb_eq_renewal`, `ruinRenewalOp`, `ruinRenewalOp_strictRuinProb`,
  `integrableOn_weighted_ruinRenewalOp`, `weightedDist_ruinRenewalOp_le`,
  `integrableOn_ruinWeightedMoment`, `ruinWeightedMoment_le`, `ruinWeightedMoment_zero`,
  `ruinWeightedMoment_zero_eq_div_relativeSecurityLoading`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Renewal equation, contractive operator, and weighted ruin moment bounds -/

section RenewalOperatorAndMoments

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

private lemma setIntegral_Ioo_one_add_rpow {γ x : ℝ} (hγ : -1 < γ) (hx : 0 ≤ x) :
    (∫ t in Set.Ioo (0 : ℝ) x, (1 + t) ^ γ) = ((x + 1) ^ (γ + 1) - 1) / (γ + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ γ) 1, add_zero, add_comm 1 x,
    integral_rpow (Or.inl hγ), Real.one_rpow]

private lemma max_add_one_rpow_le {x p : ℝ} (hp : 0 ≤ p) :
    (max x 0 + 1) ^ p ≤ 2 ^ p * (|x| ^ p + 1) := by
  have h1 : max x 0 + 1 ≤ 2 * max |x| 1 := by
    have : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
    linarith [le_max_left |x| 1, le_max_right |x| 1]
  have h2 := (Real.rpow_le_rpow (by positivity) h1 hp).trans_eq
    (Real.mul_rpow zero_le_two (zero_le_one.trans (le_max_right _ _)))
  have h3 : (max |x| 1) ^ p ≤ |x| ^ p + 1 := by
    rcases le_total |x| 1 with hx | hx
    · rw [max_eq_right hx, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg x) p]
    · rw [max_eq_left hx]; linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two p))

private lemma integrable_max_add_one_rpow_sub_div {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    (hγ : 0 ≤ γ) (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μ) :
    Integrable (fun x : ℝ ↦ ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) μ := by
  refine (((hint.add (integrable_const 1)).const_mul (2 ^ (γ + 1))).div_const (γ + 1)).mono'
    ((((((measurable_id.max measurable_const).add_const 1).pow_const (γ + 1)).sub
      measurable_const).div_const (γ + 1)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hge1 : 1 ≤ (max x 0 + 1) ^ (γ + 1) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow zero_le_one (by linarith [le_max_right x 0]) (by linarith)
  rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hge1) (by linarith))]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (max_add_one_rpow_le (by linarith))) (by linarith)

private lemma lintegral_Ioi_weighted_tail_eq {γ : ℝ} (hγ : 0 ≤ γ) (μX : Measure ℝ)
    [IsFiniteMeasure μX] :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ γ * μX.real (Set.Ioi t))) =
      ∫⁻ x, ENNReal.ofReal (((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) ∂μX := by
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ if t < x then ENNReal.ofReal ((1 + t) ^ γ) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_const.add measurable_fst).pow_const γ).ennreal_ofReal) measurable_const
  have hswap := lintegral_lintegral_swap hF_meas.aemeasurable (μ := ν_pos) (ν := μX)
  have hlhs : (∫⁻ t, ∫⁻ x, F t x ∂μX ∂ν_pos) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ γ * μX.real (Set.Ioi t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [show (fun x ↦ F t x) = (Set.Ioi t).indicator fun _ ↦ ENNReal.ofReal ((1 + t) ^ γ) by
        ext x; simp [F, Set.indicator],
      lintegral_indicator measurableSet_Ioi, setLIntegral_const,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) γ), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μX _)]
  have hrhs : (∫⁻ x, ∫⁻ t, F t x ∂ν_pos ∂μX) =
      ∫⁻ x, ENNReal.ofReal (((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1)) ∂μX := by
    refine lintegral_congr fun x ↦ ?_
    rcases le_or_gt x 0 with hx | hx
    · have h0 : ∀ t ∈ Set.Ioi (0 : ℝ), F t x = 0 := fun t (ht : 0 < t) ↦
        ite_eq_right (not_lt.mpr (hx.trans ht.le))
      rw [(setLIntegral_congr_fun measurableSet_Ioi h0).trans lintegral_zero,
        max_eq_right hx, zero_add, Real.one_rpow, sub_self, zero_div, ENNReal.ofReal_zero]
    · have h_int_on : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ γ) (Set.Ioo 0 x) :=
        (((Real.continuous_rpow_const hγ).comp
          (continuous_const.add continuous_id)).intervalIntegrable 0 x).1.mono_set
          Set.Ioo_subset_Ioc_self
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 x).indicator
            fun s ↦ ENNReal.ofReal ((1 + s) ^ γ)) (fun t (ht : 0 < t) ↦ by
            by_cases htx : t < x
            · rw [Set.indicator_of_mem (s := Set.Ioo 0 x) ⟨ht, htx⟩]; simp [F, htx]
            · rw [Set.indicator_of_notMem (s := Set.Ioo 0 x) fun h ↦ htx h.2]; simp [F, htx]),
        setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
        ← ofReal_integral_eq_lintegral_ofReal h_int_on
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
            Real.rpow_nonneg (by linarith [hs.1]) γ),
        setIntegral_Ioo_one_add_rpow (by linarith) hx.le, max_eq_left hx.le]
  exact hlhs.symm.trans (hswap.trans hrhs)

private lemma weightedTailMoment_eq_integral_max {γ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    (hγ : 0 ≤ γ) (hint : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) μX) :
    weightedTailMoment γ μX = ∫ x, ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1) ∂μX := by
  have h_nn_t : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ ↦ (1 + t) ^ γ * μX.real (Set.Ioi t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) measureReal_nonneg
  have h_nn_x : 0 ≤ᵐ[μX] fun x : ℝ ↦ ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1) :=
    ae_of_all _ fun x ↦ div_nonneg (sub_nonneg.mpr <| by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one (by linarith [le_max_right x 0]) (by linarith)) (by linarith)
  have h_ofReal := (ofReal_integral_eq_lintegral_ofReal (integrableOn_weightedTail hγ hint)
    h_nn_t).trans ((lintegral_Ioi_weighted_tail_eq hγ μX).trans
      (ofReal_integral_eq_lintegral_ofReal (integrable_max_add_one_rpow_sub_div hγ hint)
        h_nn_x).symm)
  rw [← ENNReal.toReal_ofReal (weightedTailMoment_nonneg γ μX), weightedTailMoment_apply,
    h_ofReal, ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nn_x)]

private lemma one_add_add_rpow_le {γ z t : ℝ} (hγ : 0 ≤ γ) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    (1 + (z + t)) ^ γ ≤ (1 + z) ^ γ * (1 + t) ^ γ :=
  (Real.rpow_le_rpow (by positivity) (by nlinarith) hγ).trans_eq
    (Real.mul_rpow (by positivity) (by positivity))

private lemma ae_pos_prod_pos :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))),
      0 < p.1 ∧ 0 < p.2 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ ⟨hu, ht⟩

private lemma weighted_tail_integral_props {γ : ℝ} {g : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hg_meas : Measurable g) (hg_nn : ∀ t > 0, 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ (1 + t) ^ (γ + 1) * g t) (Set.Ioi 0)) :
    (∀ u ≥ 0, IntegrableOn g (Set.Ioi u)) ∧
    IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioi u, g t) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, g t) =
      (∫ t in Set.Ioi (0 : ℝ), (((t + 1) ^ (γ + 1) - 1) / (γ + 1)) * g t) ∧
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
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · rw [lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
      change (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos) < ⊤
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ h_inner_t t ht,
        ← ofReal_integral_eq_lintegral_ofReal h_rhs_int]
      · exact ENNReal.ofReal_lt_top
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
          (mul_nonneg (div_nonneg (sub_nonneg.mpr <| by
            simpa only [Real.one_rpow] using
              Real.rpow_le_rpow zero_le_one (by linarith) (by linarith)) (by linarith))
            (hg_nn t ht) : (0 : ℝ) ≤ ((t + 1) ^ (γ + 1) - 1) / (γ + 1) * g t)
    · exact ae_pos_prod_pos.mono fun p hp ↦ by
        dsimp only [Function.uncurry, K]; split_ifs
        · exact mul_nonneg (Real.rpow_nonneg (by linarith [hp.1]) γ) (hg_nn p.2 hp.2)
        · exact le_rfl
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
    hK_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_u_eq),
    h_eq_val, ?_⟩
  rw [h_eq_val, ← integral_div]
  refine setIntegral_mono_on h_rhs_int (hg_int.div_const (γ + 1)) measurableSet_Ioi
    fun t (ht : 0 < t) ↦ ?_
  rw [add_comm t 1, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (hg_nn t ht)) (by linarith)

private lemma weighted_volterra_conv_props {γ B : ℝ} {f g : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hf_int : IntegrableOn (fun z ↦ (1 + z) ^ γ * f z) (Set.Ioi 0))
    (hg_meas : Measurable g) (hg_nn : ∀ t > 0, 0 ≤ g t) (hg_bdd : ∀ t > 0, g t ≤ B)
    (hg_int : IntegrableOn (fun t ↦ (1 + t) ^ γ * g t) (Set.Ioi 0)) :
    (∀ u, IntegrableOn (fun t ↦ f (u - t) * g t) (Set.Ioc 0 u)) ∧
    IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t) (Set.Ioi 0) ∧
    IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * |∫ t in Set.Ioc 0 u, f (u - t) * g t|) ≤
      (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t) ≤
      (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
        (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f z|) := by
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hf_aesm : AEStronglyMeasurable f ν_pos := by
    refine (((ContinuousOn.rpow_const (p := -γ)
      ((continuous_const (y := (1 : ℝ))).add continuous_id).continuousOn
      fun z (hz : 0 < z) ↦ Or.inl (by dsimp; linarith)).aestronglyMeasurable measurableSet_Ioi).mul
      hf_int.1).congr ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : 0 < z) ↦ ?_)
    change (1 + z) ^ (-γ) * ((1 + z) ^ γ * f z) = f z
    rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 + z), neg_add_cancel, Real.rpow_zero,
      one_mul]
  let f₀ : ℝ → ℝ := fun z ↦ if 0 < z then hf_aesm.mk f z else 0
  have hf₀_meas : Measurable f₀ :=
    Measurable.ite measurableSet_Ioi hf_aesm.stronglyMeasurable_mk.measurable measurable_const
  have hf_ae_pos : ∀ᵐ z ∂volume, z ∈ Set.Ioi (0 : ℝ) → f z = f₀ z := by
    rw [← ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hf_aesm.ae_eq_mk, ae_restrict_mem measurableSet_Ioi] with z heq (hz : 0 < z)
    simp [f₀, hz, heq]
  have hf₀_wint : IntegrableOn (fun z ↦ (1 + z) ^ γ * f₀ z) (Set.Ioi 0) :=
    hf_int.congr (((ae_restrict_iff' measurableSet_Ioi).mpr hf_ae_pos).mono fun z hz ↦
      congrArg ((1 + z) ^ γ * ·) hz)
  have hf₀_abs_wint : IntegrableOn (fun z ↦ (1 + z) ^ γ * |f₀ z|) (Set.Ioi 0) :=
    hf₀_wint.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : 0 < z) ↦ by
      change ‖(1 + z) ^ γ * f₀ z‖ = (1 + z) ^ γ * |f₀ z|
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) γ), Real.norm_eq_abs])
  have hf_abs_eq : (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f₀ z|) =
      ∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f z| :=
    setIntegral_congr_ae measurableSet_Ioi (hf_ae_pos.mono fun z hz hpos ↦ by rw [hz hpos])
  have h_sub_ae : ∀ u : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioc 0 u), f (u - t) = f₀ (u - t) :=
    fun u ↦ by
      have h_ne : ∀ᵐ t ∂volume, t ≠ u := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae
        ((Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving.ae hf_ae_pos),
        ae_restrict_of_ae h_ne, ae_restrict_mem measurableSet_Ioc] with t h_eq hne ht
      exact h_eq (sub_pos.mpr (lt_of_le_of_ne ht.2 hne))
  have h_ioc_f₀ : ∀ u : ℝ, IntegrableOn (fun t ↦ f₀ (u - t) * g t) (Set.Ioc 0 u) := fun u ↦ by
    rcases le_or_gt u 0 with hu | hu
    · rw [Set.Ioc_eq_empty (not_lt.mpr hu)]; exact integrableOn_empty
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hf₀_ioo : IntegrableOn (fun z ↦ |f₀ z|) (Set.Ioo 0 u) :=
        (hf₀_abs_wint.mono_set Set.Ioo_subset_Ioi_self).mono'
          hf₀_meas.norm.aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact le_mul_of_one_le_left (abs_nonneg _) (by
              simpa only [Real.one_rpow] using
                Real.rpow_le_rpow zero_le_one (by linarith [hz.1]) hγ))
      have hf₀_sub : IntegrableOn (fun t ↦ |f₀ (u - t)|) (Set.Ioo 0 u) := by
        have h1 := ((Measure.measurePreserving_sub_left volume u).integrableOn_comp_preimage
          (MeasurableEquiv.subLeft u).measurableEmbedding
          (f := fun z ↦ |f₀ z|) (s := Set.Ioo 0 u)).mpr hf₀_ioo
        rwa [show (fun t : ℝ ↦ u - t) ⁻¹' Set.Ioo 0 u = Set.Ioo 0 u by
          ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;>
            exact ⟨by linarith, by linarith⟩] at h1
      refine (hf₀_sub.mul_const (max B 0)).mono'
        (((hf₀_meas.comp (measurable_const.sub measurable_id)).mul
          hg_meas).aestronglyMeasurable.restrict)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      change ‖f₀ (u - t) * g t‖ ≤ |f₀ (u - t)| * max B 0
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hg_nn t ht.1)]
      exact mul_le_mul_of_nonneg_left ((hg_bdd t ht.1).trans (le_max_left B 0)) (abs_nonneg _)
  have h_ioc_f : ∀ u : ℝ, IntegrableOn (fun t ↦ f (u - t) * g t) (Set.Ioc 0 u) := fun u ↦
    (h_ioc_f₀ u).congr ((h_sub_ae u).mono fun t ht ↦ congrArg (· * g t) ht.symm)
  let K : ℝ → ℝ → ℝ := fun u t ↦ if t < u then (1 + u) ^ γ * f₀ (u - t) * g t else 0
  let K_abs : ℝ → ℝ → ℝ := fun u t ↦ if t < u then (1 + u) ^ γ * |f₀ (u - t)| * g t else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((measurable_const.add measurable_fst).pow_const γ).mul
        (hf₀_meas.comp (measurable_fst.sub measurable_snd))).mul (hg_meas.comp measurable_snd))
      measurable_const
  have hKa_meas : Measurable (Function.uncurry K_abs) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((measurable_const.add measurable_fst).pow_const γ).mul
        ((hf₀_meas.comp (measurable_fst.sub measurable_snd)).norm)).mul
        (hg_meas.comp measurable_snd)) measurable_const
  have h_inner_u : ∀ t > 0, (∫⁻ u, ENNReal.ofReal (K_abs u t) ∂ν_pos) ≤
      ENNReal.ofReal ((1 + t) ^ γ * g t) *
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + z) ^ γ * |f₀ z|) := fun t ht ↦ by
    have h_shift : (∫⁻ u in Set.Ioi t, ENNReal.ofReal ((1 + u) ^ γ * |f₀ (u - t)| * g t)) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + (z + t)) ^ γ * |f₀ z| * g t) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_right_eq_self
          (fun w ↦ (Set.Ioi t).indicator
            (fun x ↦ ENNReal.ofReal ((1 + x) ^ γ * |f₀ (x - t)| * g t)) w) t]
      congr 1; ext z; simp [Set.indicator]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioi t).indicator
          fun w ↦ ENNReal.ofReal ((1 + w) ^ γ * |f₀ (w - t)| * g t)) (fun u _ ↦ by
          by_cases htu : t < u
          · rw [Set.indicator_of_mem (s := Set.Ioi t) htu]; simp [K_abs, htu]
          · rw [Set.indicator_of_notMem (s := Set.Ioi t) htu]; simp [K_abs, htu]),
      setLIntegral_indicator measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.le),
      h_shift, ← lintegral_const_mul' (ENNReal.ofReal ((1 + t) ^ γ * g t))
        (f := fun z ↦ ENNReal.ofReal ((1 + z) ^ γ * |f₀ z|)) ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hg_nn t ht))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + (z + t)) ^ γ * |f₀ z| * g t
        ≤ ((1 + z) ^ γ * (1 + t) ^ γ) * |f₀ z| * g t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (one_add_add_rpow_le hγ hz.le ht.le) (abs_nonneg _))
            (hg_nn t ht)
      _ = (1 + t) ^ γ * g t * ((1 + z) ^ γ * |f₀ z|) := by ring
  have hg_nn_ae : 0 ≤ᵐ[ν_pos] fun t : ℝ ↦ (1 + t) ^ γ * g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hg_nn t ht)
  have hf₀_nn_ae : 0 ≤ᵐ[ν_pos] fun z : ℝ ↦ (1 + z) ^ γ * |f₀ z| :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : 0 < z) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) (abs_nonneg _)
  have hKa_lint_le : (∫⁻ p, ENNReal.ofReal (Function.uncurry K_abs p) ∂(ν_pos.prod ν_pos)) ≤
      ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
        (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f z|)) := by
    rw [lintegral_prod_symm _ hKa_meas.ennreal_ofReal.aemeasurable]
    calc (∫⁻ t, ∫⁻ u, ENNReal.ofReal (K_abs u t) ∂ν_pos ∂ν_pos)
        ≤ ∫⁻ t, ENNReal.ofReal ((1 + t) ^ γ * g t) *
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + z) ^ γ * |f₀ z|)) ∂ν_pos :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦ h_inner_u t ht
      _ = (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ γ * g t)) *
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + z) ^ γ * |f₀ z|)) :=
          lintegral_mul_const _
            ((((measurable_const.add measurable_id).pow_const γ).mul hg_meas).ennreal_ofReal)
      _ = ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
            (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f z|)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn_ae,
            ← ofReal_integral_eq_lintegral_ofReal hf₀_abs_wint hf₀_nn_ae, hf_abs_eq,
            ENNReal.ofReal_mul (integral_nonneg_of_ae hg_nn_ae)]
  have hKa_nn : 0 ≤ᵐ[ν_pos.prod ν_pos] Function.uncurry K_abs :=
    ae_pos_prod_pos.mono fun p hp ↦ by
      dsimp only [Function.uncurry, K_abs]; split_ifs
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hp.1]) γ) (abs_nonneg _))
          (hg_nn p.2 hp.2)
      · exact le_rfl
  have hKa_int : Integrable (Function.uncurry K_abs) (ν_pos.prod ν_pos) :=
    ⟨hKa_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hKa_nn).mpr (hKa_lint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hK_int : Integrable (Function.uncurry K) (ν_pos.prod ν_pos) :=
    hKa_int.mono' hK_meas.aestronglyMeasurable (ae_pos_prod_pos.mono fun p hp ↦ by
      dsimp only [Function.uncurry, K, K_abs]; split_ifs
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hp.1]) γ),
          Real.norm_eq_abs, Real.norm_of_nonneg (hg_nn p.2 hp.2)]
      · simp)
  have h_u_K : ∀ u > 0, (∫ t, K u t ∂ν_pos) =
      (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t := fun u _ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 u).indicator fun t ↦
          (1 + u) ^ γ * (f₀ (u - t) * g t)) (fun t (ht : 0 < t) ↦ by
          by_cases htu : t < u
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 u) ⟨ht, htu⟩]; simp [K, htu, mul_assoc]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 u) fun h ↦ htu h.2]; simp [K, htu]),
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, integral_const_mul]
    exact congrArg ((1 + u) ^ γ * ·)
      (integral_congr_ae ((h_sub_ae u).mono fun t ht ↦ congrArg (· * g t) ht.symm))
  have h_u_Ka : ∀ u > 0, (∫ t, K_abs u t ∂ν_pos) =
      (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t := fun u _ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 u).indicator fun t ↦
          (1 + u) ^ γ * (|f₀ (u - t)| * g t)) (fun t (ht : 0 < t) ↦ by
          by_cases htu : t < u
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 u) ⟨ht, htu⟩]; simp [K_abs, htu, mul_assoc]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 u) fun h ↦ htu h.2]; simp [K_abs, htu]),
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, integral_const_mul]
    exact congrArg ((1 + u) ^ γ * ·)
      (integral_congr_ae ((h_sub_ae u).mono fun t ht ↦ congrArg (fun x ↦ |x| * g t) ht.symm))
  have h_wconv_int :
      IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t) (Set.Ioi 0) :=
    hK_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_u_K)
  have h_wconv_abs_int :
      IntegrableOn (fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t) (Set.Ioi 0) :=
    hKa_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_u_Ka)
  have h_abs_conv_int :
      IntegrableOn (fun u ↦ (1 + u) ^ γ * |∫ t in Set.Ioc 0 u, f (u - t) * g t|) (Set.Ioi 0) :=
    h_wconv_int.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
      change ‖(1 + u) ^ γ * ∫ t in Set.Ioc 0 u, f (u - t) * g t‖ =
        (1 + u) ^ γ * |∫ t in Set.Ioc 0 u, f (u - t) * g t|
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) γ), Real.norm_eq_abs])
  have h_le1 : (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * |∫ t in Set.Ioc 0 u, f (u - t) * g t|) ≤
      ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t :=
    setIntegral_mono_on h_abs_conv_int h_wconv_abs_int measurableSet_Ioi fun u (hu : 0 < u) ↦
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq <|
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (hg_nn t ht.1)]) (Real.rpow_nonneg (by linarith) γ)
  have h_le2 : (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t) ≤
      (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
        (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f z|) := by
    have h_rhs_nn : 0 ≤ (∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ γ * g t) *
        (∫ z in Set.Ioi (0 : ℝ), (1 + z) ^ γ * |f z|) :=
      mul_nonneg (integral_nonneg_of_ae hg_nn_ae)
        (setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦
          mul_nonneg (Real.rpow_nonneg (by linarith) γ) (abs_nonneg _))
    rw [show (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, |f (u - t)| * g t) =
          ∫ p, Function.uncurry K_abs p ∂(ν_pos.prod ν_pos) by
        rw [integral_prod _ hKa_int]
        exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (h_u_Ka u hu).symm,
      ← ENNReal.ofReal_le_ofReal_iff h_rhs_nn,
      ofReal_integral_eq_lintegral_ofReal hKa_int hKa_nn]
    exact hKa_lint_le
  exact ⟨h_ioc_f, h_wconv_int, h_wconv_abs_int, h_le1, h_le2⟩

private lemma volterra_conv_integral_zero_eq {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ z > 0, 0 ≤ f z) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hg_meas : Measurable g) (hg_nn : ∀ t > 0, 0 ≤ g t) (hg_int : IntegrableOn g (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc 0 u, f (u - t) * g t) =
      (∫ t in Set.Ioi (0 : ℝ), g t) * (∫ z in Set.Ioi (0 : ℝ), f z) := by
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun u t ↦ if t < u then f (u - t) * g t else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hf_meas.comp (measurable_fst.sub measurable_snd)).mul (hg_meas.comp measurable_snd))
      measurable_const
  have hK_nn : 0 ≤ᵐ[ν_pos.prod ν_pos] Function.uncurry K := by
    filter_upwards [ae_pos_prod_pos] with p hp
    dsimp only [Function.uncurry, K]; split_ifs with htu
    · exact mul_nonneg (hf_nn _ (sub_pos.mpr htu)) (hg_nn p.2 hp.2)
    · exact le_rfl
  have hf_nn_ae : 0 ≤ᵐ[ν_pos] f := (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ hf_nn z hz
  have hg_nn_ae : 0 ≤ᵐ[ν_pos] g := (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hg_nn t ht
  have h_inner_u : ∀ t > 0, (∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos) =
      ENNReal.ofReal (g t) * ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (f z) := fun t ht ↦ by
    have h_ind : ∀ u ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (K u t) =
        (Set.Ioi t).indicator (fun w ↦ ENNReal.ofReal (f (w - t) * g t)) u :=
      fun u _ ↦ by
        by_cases htu : t < u
        · rw [Set.indicator_of_mem (s := Set.Ioi t) htu]; simp [K, htu]
        · rw [Set.indicator_of_notMem (s := Set.Ioi t) htu]; simp [K, htu]
    have h_shift : (∫⁻ u in Set.Ioi t, ENNReal.ofReal (f (u - t) * g t)) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) * ENNReal.ofReal (f z) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_right_eq_self
          (fun w ↦ (Set.Ioi t).indicator (fun x ↦ ENNReal.ofReal (f (x - t) * g t)) w) t]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : 0 < z
      · rw [Set.indicator_of_mem (s := Set.Ioi t) (by simp [hz]),
          Set.indicator_of_mem (s := Set.Ioi 0) hz, add_sub_cancel_right,
          mul_comm (f z) (g t), ENNReal.ofReal_mul (hg_nn t ht)]
      · rw [Set.indicator_of_notMem (s := Set.Ioi t) (by simp [hz]),
          Set.indicator_of_notMem (s := Set.Ioi 0) hz]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_ind, setLIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi ht.le), h_shift,
      lintegral_const_mul _ hf_meas.ennreal_ofReal]
  have hK_lint_eq : (∫⁻ p, ENNReal.ofReal (Function.uncurry K p) ∂(ν_pos.prod ν_pos)) =
      ENNReal.ofReal ((∫ t in Set.Ioi (0 : ℝ), g t) * (∫ z in Set.Ioi (0 : ℝ), f z)) := by
    rw [lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
    change (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u, ENNReal.ofReal (K u t) ∂ν_pos) = _
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_inner_u t ht,
      lintegral_mul_const _ hg_meas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn_ae,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn_ae,
      ENNReal.ofReal_mul (integral_nonneg_of_ae hg_nn_ae)]
  have hK_int : Integrable (Function.uncurry K) (ν_pos.prod ν_pos) :=
    ⟨hK_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hK_nn).mpr (hK_lint_eq.trans_lt ENNReal.ofReal_lt_top)⟩
  have h_u_K : ∀ u > 0, (∫ t, K u t ∂ν_pos) = ∫ t in Set.Ioc 0 u, f (u - t) * g t := fun u _ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioo 0 u).indicator fun t ↦
          f (u - t) * g t) (fun t (ht : 0 < t) ↦ by
        by_cases htu : t < u
        · rw [Set.indicator_of_mem (s := Set.Ioo 0 u) ⟨ht, htu⟩]; simp [K, htu]
        · rw [Set.indicator_of_notMem (s := Set.Ioo 0 u) fun h ↦ htu h.2]; simp [K, htu]),
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo]
  have h_eq_prod : (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc 0 u, f (u - t) * g t) =
      ∫ p, Function.uncurry K p ∂(ν_pos.prod ν_pos) := by
    rw [integral_prod _ hK_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (h_u_K u hu).symm
  rw [h_eq_prod, ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hK_nn),
    ofReal_integral_eq_lintegral_ofReal hK_int hK_nn, hK_lint_eq,
    ENNReal.toReal_ofReal (mul_nonneg (integral_nonneg_of_ae hg_nn_ae)
      (integral_nonneg_of_ae hf_nn_ae))]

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
  refine ⟨by
      rw [funext h_pt]; exact measurable_const.sub (monotone_ruinStepSurv lam μX hlam c).measurable,
    fun v ↦ ?_⟩
  rw [h_pt v]; have hb := ruinStepSurv_bounds hlam μX c v
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Classical survival-tail renewal equation for ultimate strict ruin (`0 ≤ u`). -/
theorem strictRuinProb_eq_renewal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ} {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (h_net : claimLoadRatio lam μX c < 1)
    {u : ℝ} (hu : 0 ≤ u) :
    strictRuinProb P u c N X = (lam / c) * ((∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
      ∫ t in Set.Ioc 0 u, strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_vol := one_sub_strictRuinProb_eq_volterra hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep h_supp h_int h_pos hc hu
  have h_zero := strictRuinProb_zero_eq_claimLoadRatio hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep h_supp h_int h_pos hc h_net
  obtain ⟨hψ_meas, hψ_b⟩ := strictRuinProb_meas_and_bounds hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep hc.le
  have h_tail_int : IntegrableOn (fun t ↦ μX.real (Set.Ioi t)) (Set.Ioi 0) :=
    integrableOn_Ioi_measureReal_Ioi h_int 0
  have h_tail_ioc : IntegrableOn (fun t ↦ μX.real (Set.Ioi t)) (Set.Ioc 0 u) :=
    h_tail_int.mono_set Set.Ioc_subset_Ioi_self
  have h_prod_ioc : IntegrableOn
      (fun t ↦ strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) (Set.Ioc 0 u) :=
    h_tail_ioc.mono' (((hψ_meas.comp (measurable_const.sub measurable_id)).mul
      (measurable_measureReal_Ioi μX)).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hψ_b _).1 measureReal_nonneg)]
        exact mul_le_of_le_one_left measureReal_nonneg (hψ_b _).2)
  have h_split : (∫ t in Set.Ioc 0 u, μX.real (Set.Ioi t)) +
      (∫ t in Set.Ioi u, μX.real (Set.Ioi t)) = ∫ x, x ∂μX := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h_tail_ioc
      (h_tail_int.mono_set (Set.Ioi_subset_Ioi hu)), Set.Ioc_union_Ioi_eq_Ioi hu,
      setIntegral_Ioi_zero_measureReal_Ioi h_supp h_int]
  have h_conv_eq : claimLoadRatio lam μX c *
      (∫ s in Set.Ioc 0 u,
        (1 - strictRuinProb P (u - s) c N X) * integratedTailDensity μX s) =
      (lam / c) * ((∫ t in Set.Ioc 0 u, μX.real (Set.Ioi t)) -
        ∫ t in Set.Ioc 0 u, strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) := by
    rw [← integral_sub h_tail_ioc h_prod_ioc, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [claimLoadRatio_apply, integratedTailDensity_of_pos hs.1 (measure_lt_top μX _) h_pos]
    field_simp [hc.ne', h_pos.ne']
  rw [h_zero, h_conv_eq, claimLoadRatio_apply] at h_vol
  have h_mean_scale : (lam * ∫ x, x ∂μX) / c =
      (lam / c) * ((∫ t in Set.Ioc 0 u, μX.real (Set.Ioi t)) +
        ∫ t in Set.Ioi u, μX.real (Set.Ioi t)) := by rw [h_split, mul_div_right_comm]
  linarith [h_vol, h_mean_scale]

/-- Integral operator `(T x)(u)` associated with the Cramér–Lundberg ruin equation. -/
def ruinRenewalOp (lam c : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) (u : ℝ) : ℝ :=
  (lam / c) * ((∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
    ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t))

/-- Function-level unfolding of `ruinRenewalOp`. -/
theorem ruinRenewalOp_def (lam c : ℝ) (μX : Measure ℝ) :
    ruinRenewalOp lam c μX = fun x u ↦ (lam / c) * ((∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
      ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t)) := (rfl)

/-- Pointwise evaluation of `ruinRenewalOp`. -/
@[simp, grind =]
theorem ruinRenewalOp_apply (lam c : ℝ) (μX : Measure ℝ) (x : ℝ → ℝ) (u : ℝ) :
    ruinRenewalOp lam c μX x u = (lam / c) * ((∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
      ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t)) := (rfl)

/-- Fixed-point identity `(T ψ)(u) = ψ(u)` for `0 ≤ u` under net profit. -/
theorem ruinRenewalOp_strictRuinProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ} {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (h_net : claimLoadRatio lam μX c < 1)
    {u : ℝ} (hu : 0 ≤ u) :
    ruinRenewalOp lam c μX (fun v ↦ strictRuinProb P v c N X) u = strictRuinProb P u c N X :=
  (strictRuinProb_eq_renewal hlam hT_meas h0 hΔ_indep hΔ_law hN hX_meas hX_indep hX_law h_indep
    h_supp h_int h_pos hc h_net hu).symm

/-- Weighted `L¹((0, ∞), (1 + u)^γ du)` invariance of `ruinRenewalOp` under finite `(γ + 2)`-th
claim moment. -/
theorem integrableOn_weighted_ruinRenewalOp {lam c γ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x : ℝ → ℝ} (hγ : 0 ≤ γ) (h_mom : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μX)
    (hx : IntegrableOn (fun z ↦ (1 + z) ^ γ * x z) (Set.Ioi 0)) :
    IntegrableOn (fun u ↦ (1 + u) ^ γ * ruinRenewalOp lam c μX x u) (Set.Ioi 0) := by
  have h1 := (weighted_tail_integral_props hγ (measurable_measureReal_Ioi μX)
    (fun _ _ ↦ measureReal_nonneg) (integrableOn_weightedTail (by linarith : 0 ≤ γ + 1)
      (by simpa only [add_assoc, one_add_one_eq_two] using h_mom))).2.1
  have h2 := (weighted_volterra_conv_props (B := μX.real Set.univ) hγ hx
    (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_mono (Set.subset_univ _))
    (integrableOn_weightedTail hγ
      (integrable_abs_rpow_of_le (by linarith) (by linarith) h_mom))).2.1
  refine ((h1.add h2).const_mul (lam / c)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ ?_)
  change (lam / c) * ((1 + u) ^ γ * (∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
    (1 + u) ^ γ * ∫ t in Set.Ioc 0 u, x (u - t) * μX.real (Set.Ioi t)) =
      (1 + u) ^ γ * ruinRenewalOp lam c μX x u
  rw [ruinRenewalOp_apply]; ring

/-- Contraction estimate for `ruinRenewalOp` in the weighted integral distance. -/
theorem weightedDist_ruinRenewalOp_le {lam c γ : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x y : ℝ → ℝ} (hlam : 0 ≤ lam) (hc : 0 < c) (hγ : 0 ≤ γ)
    (h_mom : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μX)
    (hx : IntegrableOn (fun z ↦ (1 + z) ^ γ * x z) (Set.Ioi 0))
    (hy : IntegrableOn (fun z ↦ (1 + z) ^ γ * y z) (Set.Ioi 0)) :
    weightedDist γ (ruinRenewalOp lam c μX x) (ruinRenewalOp lam c μX y) ≤
      (lam / c) * weightedTailMoment γ μX * weightedDist γ x y := by
  have h_tail_γ : IntegrableOn (fun t ↦ (1 + t) ^ γ * μX.real (Set.Ioi t)) (Set.Ioi 0) :=
    integrableOn_weightedTail hγ h_mom
  have h_sub_wint : IntegrableOn (fun z ↦ (1 + z) ^ γ * (x z - y z)) (Set.Ioi 0) :=
    (hx.sub hy).congr (ae_of_all _ fun z ↦ (mul_sub ((1 + z) ^ γ) (x z) (y z)).symm)
  have hx_ioc := (weighted_volterra_conv_props (B := μX.real Set.univ) hγ hx
    (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_mono (Set.subset_univ _)) h_tail_γ).1
  have hy_ioc := (weighted_volterra_conv_props (B := μX.real Set.univ) hγ hy
    (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_mono (Set.subset_univ _)) h_tail_γ).1
  obtain ⟨_, _, _, h_le1, h_le2⟩ := weighted_volterra_conv_props (B := μX.real Set.univ) hγ
    h_sub_wint (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_mono (Set.subset_univ _)) h_tail_γ
  rw [weightedDist_apply, setIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ (lam / c) *
        ((1 + u) ^ γ * |∫ t in Set.Ioc 0 u, (x (u - t) - y (u - t)) * μX.real (Set.Ioi t)|))
      (fun u _ ↦ by
        have h_int_sub := integral_sub (hx_ioc u) (hy_ioc u)
        simp_rw [← sub_mul] at h_int_sub
        dsimp only
        rw [ruinRenewalOp_apply, ruinRenewalOp_apply, ← mul_sub, add_sub_add_left_eq_sub, h_int_sub,
          abs_mul, abs_of_nonneg (div_nonneg hlam hc.le), mul_left_comm]),
    integral_const_mul, mul_assoc]
  rw [weightedTailMoment_apply, weightedDist_apply]
  exact mul_le_mul_of_nonneg_left (h_le1.trans h_le2) (div_nonneg hlam hc.le)

private lemma integrable_abs_rpow_integratedTailMeasure {γ : ℝ} {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (h_pos : 0 < ∫ x, x ∂μX) (hγ : 0 ≤ γ)
    (h_mom : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μX) :
    Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) (integratedTailMeasure μX) := by
  rw [integrable_integratedTailMeasure_iff]
  have h_tail : IntegrableOn (fun x ↦ (1 + x) ^ (γ + 1) * μX.real (Set.Ioi x)) (Set.Ioi 0) :=
    integrableOn_weightedTail (by linarith : 0 ≤ γ + 1)
      (by simpa only [add_assoc, one_add_one_eq_two] using h_mom)
  refine (IntegrableOn.integrable_indicator (h_tail.div_const (∫ y, y ∂μX)) measurableSet_Ioi).mono'
    ((measurable_integratedTailDensity μX).mul
      (measurable_id.norm.pow_const (γ + 1))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem hx,
      integratedTailDensity_of_pos hx (measure_lt_top μX _) h_pos,
      abs_of_pos hx, Real.norm_of_nonneg (mul_nonneg (div_nonneg measureReal_nonneg h_pos.le)
        (Real.rpow_nonneg hx.le _)), div_mul_eq_mul_div, mul_comm (μX.real _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx.le (by linarith) (by linarith)) measureReal_nonneg) h_pos.le
  · rw [Set.indicator_of_notMem hx, integratedTailDensity_of_nonpos μX (not_lt.mp hx),
      zero_mul, norm_zero]

private lemma integrable_and_bound_convolutionPower {γ : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hγ : 0 ≤ γ) (hν : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) ν)
    (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) (ν.convolutionPower (n + 1)) ∧
      weightedTailMoment γ (ν.convolutionPower (n + 1)) ≤
        (2 ^ (γ + 1) / (γ + 1)) * ((n + 1 : ℝ) ^ (γ + 2) * (∫ x, |x| ^ (γ + 1) ∂ν) + 1) := by
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i z ↦ z i
  have hY_indep : iIndepFun Y Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hY_law : ∀ i : ℕ, HasLaw (Y i) ν Q := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
  let S : (ℕ → ℝ) → ℝ := fun z ↦ ∑ i ∈ Finset.range (n + 1), z i
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hS_law : HasLaw S (ν.convolutionPower (n + 1)) Q := by
    simpa only [S, Y, Finset.sum_fn, Finset.card_range] using
      hY_indep.hasLaw_finset_sum_convolutionPower hY_law (Finset.range (n + 1))
  have h_ptwise : ∀ z : ℕ → ℝ, |S z| ^ (γ + 1) ≤
      (n + 1 : ℝ) ^ (γ + 1) * ∑ i ∈ Finset.range (n + 1), |z i| ^ (γ + 1) := fun z ↦ by
    have hm_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h_jensen := (convexOn_rpow (p := γ + 1) (by linarith : 1 ≤ γ + 1)).map_sum_le
      (t := Finset.range (n + 1)) (w := fun _ ↦ (n + 1 : ℝ)⁻¹) (p := fun i ↦ |z i|)
      (fun _ _ ↦ by positivity) (by simp [mul_inv_cancel₀ hm_pos.ne']) (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h_jensen
    rw [Real.mul_rpow (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.inv_rpow hm_pos.le] at h_jensen
    have h_mul := mul_le_mul_of_nonneg_left h_jensen (Real.rpow_nonneg hm_pos.le (γ + 1))
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm_pos (γ + 1)).ne', one_mul] at h_mul
    exact (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by linarith)).trans
      (h_mul.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
        (Real.rpow_nonneg hm_pos.le _)))
  have h_coord_int : ∀ i : ℕ, Integrable (fun z : ℕ → ℝ ↦ |z i| ^ (γ + 1)) Q := fun i ↦
    (hY_law i).integrable_fun_comp hν
  have h_rhs_Q_int : Integrable
      (fun z : ℕ → ℝ ↦ (n + 1 : ℝ) ^ (γ + 1) * ∑ i ∈ Finset.range (n + 1), |z i| ^ (γ + 1)) Q :=
    (integrable_finsetSum (Finset.range (n + 1)) fun i _ ↦ h_coord_int i).const_mul _
  have h_S_Q_int : Integrable (fun z : ℕ → ℝ ↦ |S z| ^ (γ + 1)) Q :=
    h_rhs_Q_int.mono' (hS_meas.norm.pow_const (γ + 1)).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact h_ptwise z)
  have h_conv_int : Integrable (fun x : ℝ ↦ |x| ^ (γ + 1)) (ν.convolutionPower (n + 1)) := by
    rw [← hS_law.map_eq]
    exact (integrable_map_measure (g := fun x : ℝ ↦ |x| ^ (γ + 1))
      (measurable_id.norm.pow_const (γ + 1)).aestronglyMeasurable
      hS_meas.aemeasurable).mpr h_S_Q_int
  refine ⟨h_conv_int, ?_⟩
  have h_conv_le : (∫ x, |x| ^ (γ + 1) ∂(ν.convolutionPower (n + 1))) ≤
      (n + 1 : ℝ) ^ (γ + 2) * ∫ x, |x| ^ (γ + 1) ∂ν := by
    rw [← hS_law.map_eq, integral_map (f := fun x : ℝ ↦ |x| ^ (γ + 1)) hS_meas.aemeasurable
      (measurable_id.norm.pow_const (γ + 1)).aestronglyMeasurable]
    calc (∫ z, |S z| ^ (γ + 1) ∂Q)
        ≤ ∫ z, (n + 1 : ℝ) ^ (γ + 1) * ∑ i ∈ Finset.range (n + 1), |z i| ^ (γ + 1) ∂Q :=
          integral_mono h_S_Q_int h_rhs_Q_int h_ptwise
      _ = (n + 1 : ℝ) ^ (γ + 1) * ∑ i ∈ Finset.range (n + 1), ∫ z, |z i| ^ (γ + 1) ∂Q := by
          rw [integral_const_mul, integral_finsetSum (Finset.range (n + 1)) fun i _ ↦ h_coord_int i]
      _ = (n + 1 : ℝ) ^ (γ + 1) * ((n + 1 : ℝ) * ∫ x, |x| ^ (γ + 1) ∂ν) := by
          have h_sum_eq : (∑ i ∈ Finset.range (n + 1), ∫ z : ℕ → ℝ, |z i| ^ (γ + 1) ∂Q) =
              ∑ _ ∈ Finset.range (n + 1), ∫ x, |x| ^ (γ + 1) ∂ν :=
            Finset.sum_congr rfl fun i _ ↦
              (hY_law i).integral_comp (f := fun x : ℝ ↦ |x| ^ (γ + 1)) hν.1
          rw [h_sum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one]
      _ = (n + 1 : ℝ) ^ (γ + 2) * ∫ x, |x| ^ (γ + 1) ∂ν := by
          rw [← mul_assoc, ← Real.rpow_add_one (by positivity : (n + 1 : ℝ) ≠ 0), add_assoc,
            one_add_one_eq_two]
  rw [weightedTailMoment_eq_integral_max hγ h_conv_int]
  calc (∫ x, ((max x 0 + 1) ^ (γ + 1) - 1) / (γ + 1) ∂(ν.convolutionPower (n + 1)))
      ≤ ∫ x, (2 ^ (γ + 1) / (γ + 1)) * (|x| ^ (γ + 1) + 1) ∂(ν.convolutionPower (n + 1)) :=
        integral_mono (integrable_max_add_one_rpow_sub_div hγ h_conv_int)
          ((h_conv_int.add (integrable_const 1)).const_mul _) fun x ↦ by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              ((sub_le_self _ zero_le_one).trans (max_add_one_rpow_le (by linarith))) (by linarith)
    _ = (2 ^ (γ + 1) / (γ + 1)) * ((∫ x, |x| ^ (γ + 1) ∂(ν.convolutionPower (n + 1))) + 1) := by
        rw [integral_const_mul, integral_add h_conv_int (integrable_const 1), integral_const,
          probReal_univ, smul_eq_mul, mul_one]
    _ ≤ (2 ^ (γ + 1) / (γ + 1)) * ((n + 1 : ℝ) ^ (γ + 2) * (∫ x, |x| ^ (γ + 1) ∂ν) + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h_conv_le 1)
          (div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith))

private lemma summable_poly_geom_majorant {γ ρ M : ℝ} (hγ : 0 ≤ γ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hM : 0 ≤ M) :
    Summable fun n : ℕ ↦
      (1 - ρ) * ρ ^ (n + 1) * ((2 ^ (γ + 1) / (γ + 1)) * ((n + 1 : ℝ) ^ (γ + 2) * M + 1)) := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁.le
  have hc_nn : 0 ≤ 2 ^ (γ + 1) / (γ + 1) :=
    div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith)
  let k : ℕ := ⌈γ + 2⌉₊
  have h_poly_geom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ρ ^ (n + 1) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k
      (r := ρ) (by rwa [Real.norm_of_nonneg hρ₀])).comp_injective Nat.succ_injective).congr
      fun n ↦ by simp
  have h_geom : Summable fun n : ℕ ↦ ρ ^ (n + 1) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hρ₀ hρ₁).mul_left ρ
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _)) (mul_nonneg hc_nn
      (add_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg (Nat.cast_nonneg n) zero_le_one) _)
        hM) zero_le_one))) (fun n ↦ ?_)
    (((h_poly_geom.mul_left M).add h_geom).mul_left ((1 - ρ) * (2 ^ (γ + 1) / (γ + 1))))
  have hrpow_le : ((n : ℝ) + 1) ^ (γ + 2) ≤ ((n : ℝ) + 1) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_ceil (γ + 2))
  have h_inner : ((n : ℝ) + 1) ^ (γ + 2) * M * ρ ^ (n + 1) ≤
      M * (((n : ℝ) + 1) ^ k * ρ ^ (n + 1)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow_le hM)
      (pow_nonneg hρ₀ _)).trans_eq (by ring)
  calc (1 - ρ) * ρ ^ (n + 1) * ((2 ^ (γ + 1) / (γ + 1)) * (((n : ℝ) + 1) ^ (γ + 2) * M + 1))
      = (1 - ρ) * (2 ^ (γ + 1) / (γ + 1)) *
          (((n : ℝ) + 1) ^ (γ + 2) * M * ρ ^ (n + 1) + ρ ^ (n + 1)) := by ring
    _ ≤ (1 - ρ) * (2 ^ (γ + 1) / (γ + 1)) *
          (M * (((n : ℝ) + 1) ^ k * ρ ^ (n + 1)) + ρ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left h_inner _) (mul_nonneg h1ρ hc_nn)

/-- Finiteness of `ruinWeightedMoment` under finite `(γ + 2)`-th claim moment and net profit. -/
theorem integrableOn_ruinWeightedMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ} {lam c γ : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hγ : 0 ≤ γ)
    (h_mom : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μX) (h_net : claimLoadRatio lam μX c < 1) :
    IntegrableOn (fun t ↦ (1 + t) ^ γ * strictRuinProb P t c N X) (Set.Ioi 0) volume := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_int : Integrable (fun x : ℝ ↦ |x|) μX := integrable_abs_of_abs_rpow (by linarith) h_mom
  let ν := integratedTailMeasure μX
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_integratedTailMeasure h_supp h_int h_pos
  have h_conv := integrable_and_bound_convolutionPower hγ
    (integrable_abs_rpow_integratedTailMeasure h_pos hγ h_mom)
  obtain ⟨hψ_meas, hψ_b⟩ := strictRuinProb_meas_and_bounds hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep hc.le
  set ρ := claimLoadRatio lam μX c
  have hρ₀ : 0 ≤ ρ := claimLoadRatio_nonneg hlam.le hc.le h_supp
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr h_net.le
  have h_geom : Summable fun n : ℕ ↦ ρ ^ (n + 1) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hρ₀ h_net).mul_left ρ
  have h_term_sum : Summable fun n : ℕ ↦
      (1 - ρ) * ρ ^ (n + 1) * weightedTailMoment γ (ν.convolutionPower (n + 1)) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _)) (weightedTailMoment_nonneg _ _))
      (fun n ↦ mul_le_mul_of_nonneg_left (h_conv n).2 (mul_nonneg h1ρ (pow_nonneg hρ₀ _)))
      (summable_poly_geom_majorant hγ hρ₀ h_net
        (integral_nonneg (μ := ν) fun x ↦ Real.rpow_nonneg (abs_nonneg x) (γ + 1)))
  refine ⟨(((measurable_const.add measurable_id).pow_const γ).mul
    hψ_meas).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have h_pt_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 + t) ^ γ * strictRuinProb P t c N X) =
          ∑' n : ℕ, ENNReal.ofReal ((1 - ρ) * ρ ^ (n + 1) *
            ((1 + t) ^ γ * (ν.convolutionPower (n + 1)).real (Set.Ioi t))) :=
      fun t (ht : 0 < t) ↦ by
        have h_pk := strictRuinProb_eq_tsum_convolutionPower_Ioi hlam hT_meas h0 hΔ_indep hΔ_law hN
          hX_meas hX_indep hX_law h_indep h_supp h_int h_pos hc h_net ht.le
        have h_sum_t :
            Summable fun n : ℕ ↦ ρ ^ (n + 1) * (ν.convolutionPower (n + 1)).real (Set.Ioi t) :=
          Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hρ₀ _) measureReal_nonneg)
            (fun _ ↦ mul_le_of_le_one_right (pow_nonneg hρ₀ _) measureReal_le_one) h_geom
        have h_sum_wt : Summable fun n : ℕ ↦
            (1 - ρ) * ρ ^ (n + 1) *
              ((1 + t) ^ γ * (ν.convolutionPower (n + 1)).real (Set.Ioi t)) :=
          (h_sum_t.mul_left ((1 + t) ^ γ * (1 - ρ))).congr fun _ ↦ by ring
        rw [h_pk, ← mul_assoc, mul_comm ((1 + t) ^ γ) (1 - ρ), mul_assoc, ← tsum_mul_left,
          ← tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _))
              (mul_nonneg (Real.rpow_nonneg (by linarith) γ) measureReal_nonneg)) h_sum_wt]
        exact congrArg ENNReal.ofReal (tsum_congr fun _ ↦ by ring)
    rw [setLIntegral_congr_fun measurableSet_Ioi h_pt_eq,
      lintegral_tsum (f := fun n (x : ℝ) ↦ ENNReal.ofReal ((1 - ρ) * ρ ^ (n + 1) *
        ((1 + x) ^ γ * (ν.convolutionPower (n + 1)).real (Set.Ioi x)))) fun n ↦
        ((((measurable_const.add measurable_id).pow_const γ).mul
          (measurable_measureReal_Ioi _)).const_mul _).ennreal_ofReal.aemeasurable]
    have h_each_lint : ∀ n : ℕ,
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - ρ) * ρ ^ (n + 1) *
          ((1 + t) ^ γ * (ν.convolutionPower (n + 1)).real (Set.Ioi t)))) =
          ENNReal.ofReal ((1 - ρ) * ρ ^ (n + 1) *
            weightedTailMoment γ (ν.convolutionPower (n + 1))) := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_weightedTail hγ (h_conv n).1).const_mul ((1 - ρ) * ρ ^ (n + 1))),
        integral_const_mul, weightedTailMoment_apply]
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _))
          (mul_nonneg (Real.rpow_nonneg (by linarith) γ) measureReal_nonneg)
    simp_rw [h_each_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (mul_nonneg h1ρ (pow_nonneg hρ₀ _)) (weightedTailMoment_nonneg _ _))
      h_term_sum]
    exact ENNReal.ofReal_lt_top
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) γ) (hψ_b t).1

/-- Explicit contraction upper bound on `ruinWeightedMoment γ P c N X` whenever
`lam * weightedTailMoment γ μX < c`. -/
theorem ruinWeightedMoment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ} {lam c γ : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c) (hγ : 0 ≤ γ)
    (h_mom : Integrable (fun z : ℝ ↦ |z| ^ (γ + 2)) μX)
    (h_contr : lam * weightedTailMoment γ μX < c) :
    ruinWeightedMoment γ P c N X ≤
      (lam / (c - lam * weightedTailMoment γ μX)) * (weightedTailMoment (γ + 1) μX / (γ + 1)) := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_mom1 : Integrable (fun z : ℝ ↦ |z| ^ (γ + 1)) μX :=
    integrable_abs_rpow_of_le (by linarith) (by linarith) h_mom
  have h_int : Integrable (fun x : ℝ ↦ |x|) μX := integrable_abs_of_abs_rpow (by linarith) h_mom
  have h_net : claimLoadRatio lam μX c < 1 := by
    rw [claimLoadRatio_apply, div_lt_one hc]
    exact (mul_le_mul_of_nonneg_left (integral_le_weightedTailMoment h_supp hγ h_mom1)
      hlam.le).trans_lt h_contr
  have h_ruin_int := integrableOn_ruinWeightedMoment hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep h_supp h_pos hc hγ h_mom h_net
  obtain ⟨_, hψ_b⟩ := strictRuinProb_meas_and_bounds hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep hc.le
  obtain ⟨_, h_t1_int, _, h_t1_le⟩ := weighted_tail_integral_props hγ
    (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
    (integrableOn_weightedTail (by linarith : 0 ≤ γ + 1)
      (by simpa only [add_assoc, one_add_one_eq_two] using h_mom))
  obtain ⟨_, h_t2_int, _, _, h_t2_le⟩ := weighted_volterra_conv_props (B := 1) hγ h_ruin_int
    (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_le_one) (integrableOn_weightedTail hγ h_mom1)
  have h_fp_int : ruinWeightedMoment γ P c N X =
      (lam / c) * ((∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ γ * ∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
        ∫ u in Set.Ioi (0 : ℝ),
          (1 + u) ^ γ * ∫ t in Set.Ioc 0 u,
            strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) := by
    rw [ruinWeightedMoment_apply,
      setIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ (lam / c) *
        (((1 + u) ^ γ * ∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
          (1 + u) ^ γ * ∫ t in Set.Ioc 0 u,
            strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)))
        (fun u (hu : 0 < u) ↦ by
          dsimp only
          rw [← ruinRenewalOp_strictRuinProb hlam hT_meas h0 hΔ_indep hΔ_law hN
            hX_meas hX_indep hX_law h_indep h_supp h_int h_pos hc h_net hu.le,
            ruinRenewalOp_apply]; ring),
      integral_const_mul, integral_add h_t1_int h_t2_int]
  have h_abs_ψ : (∫ u in Set.Ioi (0 : ℝ),
        (1 + u) ^ γ * ∫ t in Set.Ioc 0 u,
          strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) ≤
      weightedTailMoment γ μX * ruinWeightedMoment γ P c N X := by
    rw [ruinWeightedMoment_apply, weightedTailMoment_apply,
      setIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ (1 + u) ^ γ * ∫ t in Set.Ioc 0 u,
          |strictRuinProb P (u - t) c N X| * μX.real (Set.Ioi t))
        (fun u _ ↦ congrArg ((1 + u) ^ γ * ·)
          (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [abs_of_nonneg (hψ_b _).1])),
      ← setIntegral_congr_fun measurableSet_Ioi
        (fun z _ ↦ congrArg ((1 + z) ^ γ * ·) (abs_of_nonneg (hψ_b z).1))]
    exact h_t2_le
  have h_mul := congrArg (c * ·) h_fp_int
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h_mul
  have h_sum_le := mul_le_mul_of_nonneg_left (add_le_add h_t1_le h_abs_ψ) hlam.le
  rw [← weightedTailMoment_apply] at h_sum_le
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr h_contr)]
  linarith [h_mul, h_sum_le]

/-- Exact Pollaczek–Khinchine mean maximal aggregate loss identity at `γ = 0`. -/
theorem ruinWeightedMoment_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ} {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c)
    (h_mom2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (h_net : claimLoadRatio lam μX c < 1) :
    ruinWeightedMoment 0 P c N X =
      (lam * ∫ x, x ^ 2 ∂μX) / (2 * (c - lam * ∫ x, x ∂μX)) := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_mom_rpow : Integrable (fun z : ℝ ↦ |z| ^ ((0 : ℝ) + 2)) μX :=
    h_mom2.congr (ae_of_all _ fun z ↦ by norm_num [sq_abs])
  have h_int : Integrable (fun x : ℝ ↦ |x|) μX :=
    integrable_abs_of_abs_rpow (by norm_num) h_mom_rpow
  have h_ruin_int0 := integrableOn_ruinWeightedMoment hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep h_supp h_pos hc le_rfl h_mom_rpow h_net
  have hψ_int : IntegrableOn (fun u ↦ strictRuinProb P u c N X) (Set.Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using h_ruin_int0
  obtain ⟨hψ_meas, hψ_b⟩ := strictRuinProb_meas_and_bounds hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep hc.le
  have h_tail_γ1 : IntegrableOn (fun t ↦ (1 + t) ^ ((0 : ℝ) + 1) * μX.real (Set.Ioi t))
      (Set.Ioi 0) :=
    integrableOn_weightedTail (by norm_num)
      (by simpa only [zero_add, one_add_one_eq_two] using h_mom_rpow)
  have h_tail_0 : IntegrableOn (fun t ↦ μX.real (Set.Ioi t)) (Set.Ioi 0) :=
    integrableOn_Ioi_measureReal_Ioi h_int 0
  obtain ⟨_, h_t1_int0, h_t1_eq0, _⟩ := weighted_tail_integral_props (γ := 0) le_rfl
    (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg) h_tail_γ1
  have h_t1_int : IntegrableOn (fun u ↦ ∫ t in Set.Ioi u, μX.real (Set.Ioi t)) (Set.Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using h_t1_int0
  have h_t1_val : (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi u, μX.real (Set.Ioi t)) =
      (∫ x, x ^ 2 ∂μX) / 2 := by
    have h1 : IntegrableOn (fun t ↦ (1 + t) * μX.real (Set.Ioi t)) (Set.Ioi 0) := by
      simpa only [zero_add, Real.rpow_one] using h_tail_γ1
    calc (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi u, μX.real (Set.Ioi t))
        = ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ (0 : ℝ) * ∫ t in Set.Ioi u, μX.real (Set.Ioi t) := by
          simp [Real.rpow_zero]
      _ = ∫ t in Set.Ioi (0 : ℝ), (((t + 1) ^ ((0 : ℝ) + 1) - 1) / ((0 : ℝ) + 1)) *
            μX.real (Set.Ioi t) := h_t1_eq0
      _ = weightedTailMoment 1 μX - weightedTailMoment 0 μX := by
          rw [weightedTailMoment_apply, weightedTailMoment_apply]
          simp_rw [Real.rpow_one, Real.rpow_zero, one_mul]
          rw [← integral_sub h1 h_tail_0]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [zero_add, Real.rpow_one]; ring
      _ = (∫ x, x ^ 2 ∂μX) / 2 := by
          rw [weightedTailMoment_one h_supp h_mom2, weightedTailMoment_zero h_supp h_int]; ring
  have h_t2_int : IntegrableOn
      (fun u ↦ ∫ t in Set.Ioc 0 u, strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t))
      (Set.Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      (weighted_volterra_conv_props (γ := 0) (B := 1) le_rfl h_ruin_int0
        (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg)
        (fun _ _ ↦ measureReal_le_one) (by simpa only [Real.rpow_zero, one_mul] using h_tail_0)).2.1
  have h_t2_val :
      (∫ u in Set.Ioi (0 : ℝ),
        ∫ t in Set.Ioc 0 u, strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) =
      (∫ x, x ∂μX) * ruinWeightedMoment 0 P c N X := by
    rw [volterra_conv_integral_zero_eq hψ_meas (fun z _ ↦ (hψ_b z).1) hψ_int
        (measurable_measureReal_Ioi μX) (fun _ _ ↦ measureReal_nonneg) h_tail_0,
      setIntegral_Ioi_zero_measureReal_Ioi h_supp h_int, ruinWeightedMoment_apply]
    simp [Real.rpow_zero]
  have h_fp : ruinWeightedMoment 0 P c N X =
      (lam / c) * ((∫ x, x ^ 2 ∂μX) / 2 + (∫ x, x ∂μX) * ruinWeightedMoment 0 P c N X) := by
    calc ruinWeightedMoment 0 P c N X
        = ∫ u in Set.Ioi (0 : ℝ), strictRuinProb P u c N X := by simp [ruinWeightedMoment_apply]
      _ = ∫ u in Set.Ioi (0 : ℝ), (lam / c) *
            ((∫ t in Set.Ioi u, μX.real (Set.Ioi t)) +
              ∫ t in Set.Ioc 0 u, strictRuinProb P (u - t) c N X * μX.real (Set.Ioi t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦
            strictRuinProb_eq_renewal hlam hT_meas h0 hΔ_indep hΔ_law hN
              hX_meas hX_indep hX_law h_indep h_supp h_int h_pos hc h_net hu.le
      _ = (lam / c) * ((∫ x, x ^ 2 ∂μX) / 2 + (∫ x, x ∂μX) * ruinWeightedMoment 0 P c N X) := by
          rw [integral_const_mul, integral_add h_t1_int h_t2_int, h_t1_val, h_t2_val]
  have h_denom : 0 < c - lam * ∫ x, x ∂μX :=
    sub_pos.mpr ((div_lt_one hc).mp (by rwa [claimLoadRatio_apply] at h_net))
  have h_mul := congrArg (c * ·) h_fp
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h_mul
  rw [eq_div_iff (mul_ne_zero two_ne_zero h_denom.ne')]
  linarith [h_mul]

/-- Pollaczek–Khinchine mean maximal aggregate loss in terms of `relativeSecurityLoading`. -/
theorem ruinWeightedMoment_zero_eq_div_relativeSecurityLoading {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr X : ℕ → Ω → ℝ}
    {lam c : ℝ} {μX : Measure ℝ}
    (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Set.Iio 0) = 0) (h_pos : 0 < ∫ x, x ∂μX) (hc : 0 < c)
    (h_mom2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (h_net : claimLoadRatio lam μX c < 1) :
    ruinWeightedMoment 0 P c N X =
      (∫ x, x ^ 2 ∂μX) / (2 * relativeSecurityLoading lam μX c * ∫ x, x ∂μX) := by
  rw [ruinWeightedMoment_zero hlam hT_meas h0 hΔ_indep hΔ_law hN hX_meas hX_indep hX_law
    h_indep h_supp h_pos hc h_mom2 h_net, relativeSecurityLoading_apply]
  have h_sub : c - lam * ∫ x, x ∂μX ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hc).mp (by rwa [claimLoadRatio_apply] at h_net))).ne'
  have hprod : lam * ∫ x, x ∂μX ≠ 0 := mul_ne_zero hlam.ne' h_pos.ne'
  field_simp [h_sub, hprod, hlam.ne', h_pos.ne']

end RenewalOperatorAndMoments

end Papers.arxiv_2511_12218

end
