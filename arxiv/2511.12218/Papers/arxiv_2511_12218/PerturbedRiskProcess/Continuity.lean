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

public import Papers.arxiv_2511_12218.Deficit.Continuity
public import Papers.arxiv_2511_12218.PerturbedRiskProcess.AuxiliaryTail
public import Papers.arxiv_2511_12218.WeightedRuinMetrics

import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Uniform Continuity Estimates for the Perturbed Risk Process Auxiliary Tail and Total Ruin

This module formalizes the contraction property of the defective renewal operator `T_d`
(eq. 27), the `L¹` density perturbation bound (eq. 29),
Theorem 3, the induced uniform continuity bound for the total ruin
convolution tail `\overline{K * H_1}`, and Example 3 (Table 3) of Lazaros
Kanellopoulos, *"Some continuity estimates for ruin probability and other ruin-related
quantities"* (`arXiv:2511.12218v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».supDist_perturbedRenewalOp_le`:
  contraction estimate (eq. 27) for `T_d` in the uniform distance on `[0, ∞)`.
* `Papers.«arxiv-2511.12218».integral_abs_sub_oscillationClaimDensity_le`:
  `L¹` bound (eq. 29) on `|a(t) - \tilde{a}(t)|`.
* `Papers.«arxiv-2511.12218».supDist_perturbedAuxTail_le`:
  Theorem 3 uniform continuity estimate for `\overline{K}(u)`.
* `Papers.«arxiv-2511.12218».supDist_perturbedConvolutionTail_le`:
  uniform continuity estimate for the total ruin convolution tail `\overline{K * H_1}(u)`.
* `Papers.«arxiv-2511.12218».hyperexpExample3Law`,
  `Papers.«arxiv-2511.12218».integral_id_hyperexpExample3Law`,
  `Papers.«arxiv-2511.12218».perturbedAuxTail_exp_vs_hyperexp_bound`:
  Example 3 hyperexponential vs. exponential comparison (Table 3).

## Source correspondence

* Section 4.1, eqs. (27)–(29), Theorem 3, and total ruin bound (lines 674–722):
  `supDist_perturbedRenewalOp_le`, `integral_abs_sub_oscillationClaimDensity_le`,
  `supDist_perturbedAuxTail_le`, `supDist_perturbedConvolutionTail_le`.
* Section 4.1, Example 3 (Table 3, lines 724–747):
  `hyperexpExample3Law`, `integral_id_hyperexpExample3Law`,
  `perturbedAuxTail_exp_vs_hyperexp_bound`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 1: Contraction of `T_d` and Density `L¹` Bound (eqs. 27, 29) -/

section OperatorAndDensityBound

/-- Contraction estimate (eq. 27):
`supDist (perturbedRenewalOp lam c D μX x) (perturbedRenewalOp lam c D μX y) ≤
  claimLoadRatio lam μX c * supDist x y`. -/
theorem supDist_perturbedRenewalOp_le {lam c D : ℝ} {μX : Measure ℝ} [IsFiniteMeasure μX]
    {x y : ℝ → ℝ} (h_supp : μX (Set.Iio 0) = 0) (h_int : Integrable (fun s : ℝ ↦ |s|) μX)
    (h_pos : 0 < ∫ s, s ∂μX) (hlam : 0 ≤ lam) (hc : 0 < c) (hD : 0 < D)
    (hx_meas : Measurable x) (hy_meas : Measurable y)
    (hx : ∀ s ≥ 0, 0 ≤ x s ∧ x s ≤ 1) (hy : ∀ s ≥ 0, 0 ≤ y s ∧ y s ≤ 1) :
    supDist (perturbedRenewalOp lam c D μX x) (perturbedRenewalOp lam c D μX y) ≤
      claimLoadRatio lam μX c * supDist x y := by
  let a := oscillationClaimDensity c D μX
  have ha_nn : ∀ t, 0 ≤ a t := oscillationClaimDensity_nonneg hc hD h_pos.le
  have ha_int0 : IntegrableOn a (Set.Ioi 0) :=
    (integrable_oscillationClaimDensity h_supp h_int h_pos hc hD).integrableOn
  have hxy_bdd := bddAbove_abs_sub_of_unitInterval hx hy
  have hρ₀ : 0 ≤ claimLoadRatio lam μX c := claimLoadRatio_nonneg hlam hc.le h_supp
  refine supDist_le_of_forall fun u hu ↦ ?_
  have h_int_f : ∀ {f : ℝ → ℝ}, Measurable f → (∀ s ≥ 0, 0 ≤ f s ∧ f s ≤ 1) →
      IntegrableOn (fun t ↦ f (u - t) * a t) (Set.Ioc 0 u) := fun {f} hfm hf ↦
    (ha_int0.mono_set Set.Ioc_subset_Ioi_self).mono'
      (((hfm.comp (measurable_const.sub measurable_id)).mul
        (measurable_oscillationClaimDensity c D μX)).aestronglyMeasurable.restrict)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf _ (sub_nonneg.mpr ht.2)).1 (ha_nn t))]
        exact mul_le_of_le_one_left (ha_nn t) (hf _ (sub_nonneg.mpr ht.2)).2)
  have hix := h_int_f hx_meas hx
  have hiy := h_int_f hy_meas hy
  have hsub_int : IntegrableOn (fun t ↦ (x (u - t) - y (u - t)) * a t) (Set.Ioc 0 u) :=
    (hix.sub hiy).congr_fun (fun t _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
  rw [perturbedRenewalOp_apply, perturbedRenewalOp_apply, ← mul_sub, add_sub_add_left_eq_sub,
    ← integral_sub hix hiy]
  simp_rw [← sub_mul]
  rw [abs_mul, abs_of_nonneg hρ₀]
  calc claimLoadRatio lam μX c * |∫ t in Set.Ioc 0 u, (x (u - t) - y (u - t)) * a t|
      ≤ claimLoadRatio lam μX c * ∫ t in Set.Ioc 0 u, |x (u - t) - y (u - t)| * a t :=
        mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (ha_nn t)])) hρ₀
    _ ≤ claimLoadRatio lam μX c * ∫ t in Set.Ioc 0 u, supDist x y * a t :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (IntegrableOn.congr_fun hsub_int.norm (fun t _ ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (ha_nn t)]) measurableSet_Ioc)
          ((ha_int0.mono_set Set.Ioc_subset_Ioi_self).const_mul (supDist x y))
          measurableSet_Ioc fun t ht ↦
            mul_le_mul_of_nonneg_right (abs_sub_le_supDist (sub_nonneg.mpr ht.2) hxy_bdd)
              (ha_nn t)) hρ₀
    _ ≤ claimLoadRatio lam μX c * ∫ t in Set.Ioi (0 : ℝ), supDist x y * a t :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set (ha_int0.const_mul (supDist x y))
          (ae_of_all _ fun t ↦ mul_nonneg (supDist_nonneg x y) (ha_nn t))
          (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht)) hρ₀
    _ = claimLoadRatio lam μX c * supDist x y := by
        rw [integral_const_mul, integral_oscillationClaimDensity_eq_one h_supp h_int h_pos hc hD,
          mul_one]

private lemma integral_Ioi_abs_sub_integratedTailDensity_le {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h_supp₂ : ν₂ (Set.Iio 0) = 0)
    (h_int₁ : Integrable (fun x : ℝ ↦ |x|) ν₁) (h_int₂ : Integrable (fun x : ℝ ↦ |x|) ν₂)
    (h_pos₁ : 0 < ∫ x, x ∂ν₁) (h_pos₂ : 0 < ∫ x, x ∂ν₂) :
    (∫ t in Set.Ioi (0 : ℝ), |integratedTailDensity ν₁ t - integratedTailDensity ν₂ t|) ≤
      kantorovichDist ν₁ ν₂ / (∫ x, x ∂ν₁) +
        |(∫ x, x ∂ν₂) - (∫ x, x ∂ν₁)| / (∫ x, x ∂ν₁) := by
  set m₁ := ∫ x, x ∂ν₁
  set m₂ := ∫ x, x ∂ν₂
  have hi_tail₁ := integrableOn_Ioi_measureReal_Ioi h_int₁ 0
  have hi_tail₂ := integrableOn_Ioi_measureReal_Ioi h_int₂ 0
  have hi_diff : IntegrableOn
      (fun t ↦ |integratedTailDensity ν₁ t - integratedTailDensity ν₂ t|) (Set.Ioi 0) :=
    ((integrable_integratedTailDensity h_int₁).sub
      (integrable_integratedTailDensity h_int₂)).norm.integrableOn
  have hi_1 : IntegrableOn (fun t ↦ |ν₁.real (Set.Ioi t) - ν₂.real (Set.Ioi t)| / m₁) (Set.Ioi 0) :=
    (hi_tail₁.sub hi_tail₂).norm.div_const m₁
  have hi_2 : IntegrableOn (fun t ↦ (|m₂ - m₁| / (m₁ * m₂)) * ν₂.real (Set.Ioi t)) (Set.Ioi 0) :=
    hi_tail₂.const_mul _
  calc (∫ t in Set.Ioi (0 : ℝ), |integratedTailDensity ν₁ t - integratedTailDensity ν₂ t|)
      ≤ ∫ t in Set.Ioi (0 : ℝ), (|ν₁.real (Set.Ioi t) - ν₂.real (Set.Ioi t)| / m₁ +
          (|m₂ - m₁| / (m₁ * m₂)) * ν₂.real (Set.Ioi t)) := by
        refine setIntegral_mono_on hi_diff (hi_1.add hi_2) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [integratedTailDensity_of_pos ht (measure_lt_top ν₁ _) h_pos₁,
          integratedTailDensity_of_pos ht (measure_lt_top ν₂ _) h_pos₂]
        have hsplit : ν₁.real (Set.Ioi t) / m₁ - ν₂.real (Set.Ioi t) / m₂ =
            (ν₁.real (Set.Ioi t) - ν₂.real (Set.Ioi t)) / m₁ +
              ((m₂ - m₁) / (m₁ * m₂)) * ν₂.real (Set.Ioi t) := by
          field_simp [h_pos₁.ne', h_pos₂.ne']; ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos h_pos₁]
        · rw [abs_mul, abs_div, abs_of_pos (mul_pos h_pos₁ h_pos₂),
            abs_of_nonneg measureReal_nonneg]
    _ = (∫ t in Set.Ioi (0 : ℝ), |ν₁.real (Set.Ioi t) - ν₂.real (Set.Ioi t)|) / m₁ +
          (|m₂ - m₁| / (m₁ * m₂)) * ∫ t in Set.Ioi (0 : ℝ), ν₂.real (Set.Ioi t) := by
        rw [integral_add hi_1 hi_2, integral_div, integral_const_mul]
    _ = kantorovichDist ν₁ ν₂ / m₁ + |m₂ - m₁| / m₁ := by
        rw [kantorovichDist_eq_survival ν₁ ν₂,
          setIntegral_Ioi_zero_measureReal_Ioi h_supp₂ h_int₂]
        have h_cancel : (|m₂ - m₁| / (m₁ * m₂)) * m₂ = |m₂ - m₁| / m₁ := by
          field_simp [h_pos₁.ne', h_pos₂.ne']
        rw [h_cancel]

private lemma integral_Ioi_abs_sub_oscillationDensity_le {c D₁ D₂ : ℝ}
    (hc : 0 < c) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    (∫ s in Set.Ioi (0 : ℝ), |oscillationDensity c D₁ s - oscillationDensity c D₂ s|) ≤
      (c / D₁) * kantorovichDist (oscillationLaw c D₁) (oscillationLaw c D₂) +
        |D₂ - D₁| / D₁ := by
  let H₁ := oscillationLaw c D₁
  let H₂ := oscillationLaw c D₂
  let _ : IsProbabilityMeasure H₁ := isProbabilityMeasure_oscillationLaw hc hD₁
  let _ : IsProbabilityMeasure H₂ := isProbabilityMeasure_oscillationLaw hc hD₂
  have hH_supp : ∀ D : ℝ, (oscillationLaw c D) (Set.Iio 0) = 0 := fun _ ↦ by
    rw [oscillationLaw_apply, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Iio]
    exact (setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) ↦
      exponentialPDF_of_neg hx).trans lintegral_zero
  have hH_int : ∀ D : ℝ, 0 < D → Integrable (fun x : ℝ ↦ |x|) (oscillationLaw c D) :=
    fun D hD ↦ by
      simpa [pow_one] using (TauCeti.Probability.integrable_pow_expMeasure (div_pos hc hD) 1).norm
  have hH₁_mean : ∫ x, x ∂H₁ = D₁ / c := by
    dsimp only [H₁]
    rw [oscillationLaw_apply, TauCeti.Probability.integral_id_expMeasure (div_pos hc hD₁), inv_div]
  have hH₂_mean : ∫ x, x ∂H₂ = D₂ / c := by
    dsimp only [H₂]
    rw [oscillationLaw_apply, TauCeti.Probability.integral_id_expMeasure (div_pos hc hD₂), inv_div]
  have h_eq : (∫ s in Set.Ioi (0 : ℝ),
        |oscillationDensity c D₁ s - oscillationDensity c D₂ s|) =
      ∫ s in Set.Ioi (0 : ℝ), |integratedTailDensity H₁ s - integratedTailDensity H₂ s| := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [H₁, H₂]
    rw [oscillationDensity_apply, ite_eq_left hs, oscillationDensity_apply, ite_eq_left hs,
      oscillationLaw_apply, oscillationLaw_apply,
      integratedTailDensity_expMeasure_of_pos (div_pos hc hD₁) hs,
      integratedTailDensity_expMeasure_of_pos (div_pos hc hD₂) hs]
  have h_b := integral_Ioi_abs_sub_integratedTailDensity_le (hH_supp D₂)
    (hH_int D₁ hD₁) (hH_int D₂ hD₂) (hH₁_mean ▸ div_pos hD₁ hc) (hH₂_mean ▸ div_pos hD₂ hc)
  rw [← h_eq, hH₁_mean, hH₂_mean] at h_b
  refine h_b.trans_eq ?_
  have hsub : D₂ / c - D₁ / c = (D₂ - D₁) / c := by ring
  rw [hsub, abs_div, abs_of_pos hc]; field_simp [hc.ne', hD₁.ne']

/-- Density `L¹` bound (Section 4.1, eq. 29). -/
theorem integral_abs_sub_oscillationClaimDensity_le {c D₁ D₂ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_int₁ : Integrable (fun x : ℝ ↦ |x|) μ₁) (h_int₂ : Integrable (fun x : ℝ ↦ |x|) μ₂)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂)
    (hc : 0 < c) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    (∫ t in Set.Ioi (0 : ℝ),
        |oscillationClaimDensity c D₁ μ₁ t - oscillationClaimDensity c D₂ μ₂ t|) ≤
      (c / D₁) * kantorovichDist (oscillationLaw c D₁) (oscillationLaw c D₂) +
        |D₂ - D₁| / D₁ +
        kantorovichDist μ₁ μ₂ / (∫ x, x ∂μ₁) +
        |(∫ x, x ∂μ₂) - (∫ x, x ∂μ₁)| / (∫ x, x ∂μ₁) := by
  let h₁ := oscillationDensity c D₁
  let h₂ := oscillationDensity c D₂
  let f₁ := integratedTailDensity μ₁
  let f₂ := integratedTailDensity μ₂
  have hh₁_nn := oscillationDensity_nonneg hc hD₁
  have hh₂_nn := oscillationDensity_nonneg hc hD₂
  have hf₁_nn := integratedTailDensity_nonneg μ₁
  have hf₂_nn := integratedTailDensity_nonneg μ₂
  have hh₁_int := integrable_oscillationDensity hc hD₁
  have hh₂_int := integrable_oscillationDensity hc hD₂
  have hf₁_int := integrable_integratedTailDensity h_int₁
  have hf₂_int := integrable_integratedTailDensity h_int₂
  let ν_pos : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K₁ : ℝ → ℝ → ℝ≥0∞ := fun t z ↦
    if z < t then ENNReal.ofReal (|h₁ (t - z) - h₂ (t - z)| * f₁ z) else 0
  let K₂ : ℝ → ℝ → ℝ≥0∞ := fun t z ↦
    if z < t then ENNReal.ofReal (h₂ (t - z) * |f₁ z - f₂ z|) else 0
  have hK₁_m : Measurable (Function.uncurry K₁) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((measurable_oscillationDensity c D₁).comp (measurable_fst.sub measurable_snd)).sub
          ((measurable_oscillationDensity c D₂).comp
            (measurable_fst.sub measurable_snd))).norm.mul
        ((measurable_integratedTailDensity μ₁).comp measurable_snd)).ennreal_ofReal
      measurable_const
  have hK₂_m : Measurable (Function.uncurry K₂) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((measurable_oscillationDensity c D₂).comp (measurable_fst.sub measurable_snd)).mul
        (((measurable_integratedTailDensity μ₁).comp measurable_snd).sub
          ((measurable_integratedTailDensity μ₂).comp
            measurable_snd)).norm).ennreal_ofReal
      measurable_const
  have h_ptwise : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (|oscillationClaimDensity c D₁ μ₁ t - oscillationClaimDensity c D₂ μ₂ t|) ≤
        (∫⁻ z, K₁ t z ∂ν_pos) + ∫⁻ z, K₂ t z ∂ν_pos := fun t (ht : 0 < t) ↦ by
    have hh_le : ∀ (D : ℝ) (hD : 0 < D) (s : ℝ), oscillationDensity c D s ≤ c / D :=
      fun D hD s ↦ by
        rw [oscillationDensity_apply]; split_ifs with hs
        · exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs.le))
        · positivity
    have hi_prod : ∀ (D : ℝ) (hD : 0 < D) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        Integrable (fun x : ℝ ↦ |x|) μ → (0 < ∫ x, x ∂μ) →
        IntegrableOn (fun z ↦ oscillationDensity c D (t - z) * integratedTailDensity μ z)
          (Set.Ioo 0 t) := fun D hD μ _ hint _ ↦
      ((integrable_integratedTailDensity hint).integrableOn.const_mul (c / D)).mono'
        (((measurable_oscillationDensity c D).comp (measurable_const.sub measurable_id) |>.mul
          (measurable_integratedTailDensity μ)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (oscillationDensity_nonneg hc hD _)
            (integratedTailDensity_nonneg μ z))]
          exact mul_le_mul_of_nonneg_right (hh_le D hD _)
            (integratedTailDensity_nonneg μ z))
    have ha_eq : ∀ (D : ℝ) (μ : Measure ℝ), oscillationClaimDensity c D μ t =
        ∫ z in Set.Ioo 0 t, oscillationDensity c D (t - z) * integratedTailDensity μ z :=
      fun D μ ↦ by
        rw [oscillationClaimDensity_apply, ite_eq_left ht, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
          rw [oscillationDensity_apply, ite_eq_left (sub_pos.mpr hz.2)]
    have h_dom_int : IntegrableOn
        (fun z ↦ |h₁ (t - z) - h₂ (t - z)| * f₁ z + h₂ (t - z) * |f₁ z - f₂ z|)
        (Set.Ioo 0 t) := by
      have hd1 : IntegrableOn (fun z ↦ (c / D₁ + c / D₂) * f₁ z) (Set.Ioo 0 t) :=
        hf₁_int.integrableOn.const_mul (c / D₁ + c / D₂)
      have hd2 : IntegrableOn (fun z ↦ (c / D₂) * |f₁ z - f₂ z|) (Set.Ioo 0 t) :=
        (hf₁_int.sub hf₂_int).norm.integrableOn.const_mul (c / D₂)
      have h_dom_meas : Measurable
          (fun z ↦ |h₁ (t - z) - h₂ (t - z)| * f₁ z + h₂ (t - z) * |f₁ z - f₂ z|) :=
        ((((measurable_oscillationDensity c D₁).comp (measurable_const.sub measurable_id)).sub
            ((measurable_oscillationDensity c D₂).comp
              (measurable_const.sub measurable_id))).norm.mul
          (measurable_integratedTailDensity μ₁)).add
          (((measurable_oscillationDensity c D₂).comp (measurable_const.sub measurable_id)).mul
            ((measurable_integratedTailDensity μ₁).sub
              (measurable_integratedTailDensity μ₂)).norm)
      refine (hd1.add hd2).mono' h_dom_meas.aestronglyMeasurable.restrict (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (hf₁_nn z))
        (mul_nonneg (hh₂_nn _) (abs_nonneg _)))]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hh_le D₂ hD₂ _) (abs_nonneg _))
      have h12 : |h₁ (t - z) - h₂ (t - z)| ≤ c / D₁ + c / D₂ :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (hh₁_nn _), abs_of_nonneg (hh₂_nn _)]
          exact add_le_add (hh_le D₁ hD₁ _) (hh_le D₂ hD₂ _))
      exact mul_le_mul_of_nonneg_right h12 (hf₁_nn z)
    have habs_le : |oscillationClaimDensity c D₁ μ₁ t - oscillationClaimDensity c D₂ μ₂ t| ≤
        ∫ z in Set.Ioo 0 t,
          (|h₁ (t - z) - h₂ (t - z)| * f₁ z + h₂ (t - z) * |f₁ z - f₂ z|) := by
      have hi1 := hi_prod D₁ hD₁ μ₁ h_int₁ h_pos₁
      have hi2 := hi_prod D₂ hD₂ μ₂ h_int₂ h_pos₂
      rw [ha_eq D₁ μ₁, ha_eq D₂ μ₂, ← integral_sub hi1 hi2]
      refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
        (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ Real.norm_eq_abs _)).trans
        (setIntegral_mono_on (hi1.sub hi2).norm h_dom_int measurableSet_Ioo fun z _ ↦ ?_)
      have hsplit : h₁ (t - z) * f₁ z - h₂ (t - z) * f₂ z =
          (h₁ (t - z) - h₂ (t - z)) * f₁ z + h₂ (t - z) * (f₁ z - f₂ z) := by ring
      rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (hf₁_nn z)]
      · rw [abs_mul, abs_of_nonneg (hh₂_nn _)]
    have hK_eq : (∫⁻ z, K₁ t z ∂ν_pos) + (∫⁻ z, K₂ t z ∂ν_pos) =
        ∫⁻ z in Set.Ioo 0 t,
          ENNReal.ofReal (|h₁ (t - z) - h₂ (t - z)| * f₁ z + h₂ (t - z) * |f₁ z - f₂ z|) := by
      have h1 : (∫⁻ z, K₁ t z ∂ν_pos) =
          ∫⁻ z in Set.Ioo 0 t, ENNReal.ofReal (|h₁ (t - z) - h₂ (t - z)| * f₁ z) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi
              (g := (Set.Ioo 0 t).indicator fun z ↦
                ENNReal.ofReal (|h₁ (t - z) - h₂ (t - z)| * f₁ z))
              (fun z (hz : 0 < z) ↦ by by_cases hzt : z < t <;> simp [K₁, hz, hzt]),
            setLIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
      have h2 : (∫⁻ z, K₂ t z ∂ν_pos) =
          ∫⁻ z in Set.Ioo 0 t, ENNReal.ofReal (h₂ (t - z) * |f₁ z - f₂ z|) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi
              (g := (Set.Ioo 0 t).indicator fun z ↦
                ENNReal.ofReal (h₂ (t - z) * |f₁ z - f₂ z|))
              (fun z (hz : 0 < z) ↦ by by_cases hzt : z < t <;> simp [K₂, hz, hzt]),
            setLIntegral_indicator measurableSet_Ioo,
            Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
      have hm_k1 : Measurable fun z ↦ ENNReal.ofReal (|h₁ (t - z) - h₂ (t - z)| * f₁ z) :=
        ((((measurable_oscillationDensity c D₁).comp (measurable_const.sub measurable_id)).sub
            ((measurable_oscillationDensity c D₂).comp
              (measurable_const.sub measurable_id))).norm.mul
          (measurable_integratedTailDensity μ₁)).ennreal_ofReal
      rw [h1, h2, ← lintegral_add_left hm_k1]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hf₁_nn z))
        (mul_nonneg (hh₂_nn _) (abs_nonneg _))]
    rw [hK_eq]
    exact (ENNReal.ofReal_le_ofReal habs_le).trans_eq
      (ofReal_integral_eq_lintegral_ofReal h_dom_int
        (ae_of_all _ fun z ↦ add_nonneg (mul_nonneg (abs_nonneg _) (hf₁_nn z))
          (mul_nonneg (hh₂_nn _) (abs_nonneg _))))
  have h_swap1 : (∫⁻ t, ∫⁻ z, K₁ t z ∂ν_pos ∂ν_pos) =
      ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), |h₁ s - h₂ s|) := by
    rw [lintegral_lintegral_swap hK₁_m.aemeasurable]
    have h_inner : ∀ z ∈ Set.Ioi (0 : ℝ), (∫⁻ t, K₁ t z ∂ν_pos) =
        ENNReal.ofReal (f₁ z * ∫ s in Set.Ioi (0 : ℝ), |h₁ s - h₂ s|) :=
      fun z (hz : 0 < z) ↦ by
        have h_lint : (∫⁻ a in Set.Ioi z, ENNReal.ofReal (|h₁ (a - z) - h₂ (a - z)| * f₁ z)) =
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (|h₁ s - h₂ s| * f₁ z) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          have h_eq := MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
            (fun s ↦ (Set.Ioi (0 : ℝ)).indicator
              (fun s ↦ ENNReal.ofReal (|h₁ s - h₂ s| * f₁ z)) s) z
          rw [← h_eq]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : z < t
          · have htz : 0 < t - z := sub_pos.mpr ht
            simp [ht, htz]
          · have htz : ¬ 0 < t - z := not_lt.mpr (sub_nonpos.mpr (not_lt.mp ht))
            simp [ht, htz]
        have hi_mul : IntegrableOn (fun s ↦ |h₁ s - h₂ s| * f₁ z) (Set.Ioi 0) :=
          (hh₁_int.sub hh₂_int).norm.integrableOn.mul_const (f₁ z)
        rw [setLIntegral_congr_fun measurableSet_Ioi
              (g := (Set.Ioi z).indicator fun t ↦
                ENNReal.ofReal (|h₁ (t - z) - h₂ (t - z)| * f₁ z))
              (fun t _ ↦ by by_cases hzt : z < t <;> simp [K₁, hzt]),
            setLIntegral_indicator measurableSet_Ioi,
            Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hz.le),
            h_lint,
            ← ofReal_integral_eq_lintegral_ofReal hi_mul
              (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (hf₁_nn z)),
            integral_mul_const, mul_comm]
    have hf₁_ioi : (∫ a in Set.Ioi (0 : ℝ), integratedTailDensity μ₁ a) = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x (hx : x ∉ Set.Ioi 0) ↦
        integratedTailDensity_of_nonpos μ₁ (not_lt.mp hx))]
      exact integral_integratedTailDensity h_supp₁ h_int₁ h_pos₁
    rw [setLIntegral_congr_fun measurableSet_Ioi h_inner,
      ← ofReal_integral_eq_lintegral_ofReal (hf₁_int.integrableOn.mul_const _)
        (ae_of_all _ fun z ↦ mul_nonneg (hf₁_nn z) (integral_nonneg fun _ ↦ abs_nonneg _)),
      integral_mul_const, hf₁_ioi, one_mul]
  have h_swap2 : (∫⁻ t, ∫⁻ z, K₂ t z ∂ν_pos ∂ν_pos) =
      ENNReal.ofReal (∫ z in Set.Ioi (0 : ℝ), |f₁ z - f₂ z|) := by
    rw [lintegral_lintegral_swap hK₂_m.aemeasurable]
    have h_inner : ∀ z ∈ Set.Ioi (0 : ℝ), (∫⁻ t, K₂ t z ∂ν_pos) =
        ENNReal.ofReal (|f₁ z - f₂ z|) := fun z (hz : 0 < z) ↦ by
      have h_lint : (∫⁻ a in Set.Ioi z, ENNReal.ofReal (h₂ (a - z) * |f₁ z - f₂ z|)) =
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (h₂ s * |f₁ z - f₂ z|) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        have h_eq := MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
          (fun s ↦ (Set.Ioi (0 : ℝ)).indicator
            (fun s ↦ ENNReal.ofReal (h₂ s * |f₁ z - f₂ z|)) s) z
        rw [← h_eq]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : z < t
        · have htz : 0 < t - z := sub_pos.mpr ht
          simp [ht, htz]
        · have htz : ¬ 0 < t - z := not_lt.mpr (sub_nonpos.mpr (not_lt.mp ht))
          simp [ht, htz]
      let _ : IsProbabilityMeasure (oscillationLaw c D₂) :=
        isProbabilityMeasure_oscillationLaw hc hD₂
      have hh₂_ioi : (∫ s in Set.Ioi (0 : ℝ), h₂ s) = 1 := by
        have h := prob_withDensity_Ioc_add_Ioi hh₂_nn
          (fun t ht ↦ by rw [oscillationDensity_apply, ite_eq_right (not_lt.mpr ht)])
          hh₂_int (oscillationLaw_eq_withDensity c D₂) le_rfl
        simp only [Set.Ioc_self, setIntegral_empty, zero_add] at h
        exact h
      rw [setLIntegral_congr_fun measurableSet_Ioi
            (g := (Set.Ioi z).indicator fun t ↦ ENNReal.ofReal (h₂ (t - z) * |f₁ z - f₂ z|))
            (fun t _ ↦ by by_cases hzt : z < t <;> simp [K₂, hzt]),
          setLIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hz.le),
          h_lint,
          ← ofReal_integral_eq_lintegral_ofReal ((hh₂_int.mul_const _).integrableOn)
            (ae_of_all _ fun _ ↦ mul_nonneg (hh₂_nn _) (abs_nonneg _)),
          integral_mul_const, hh₂_ioi, one_mul]
    have h_fdiff_eq : (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal |f₁ z - f₂ z|) =
        ENNReal.ofReal (∫ z in Set.Ioi (0 : ℝ), |f₁ z - f₂ z|) := by
      have hi : IntegrableOn (fun z ↦ |f₁ z - f₂ z|) (Set.Ioi 0) :=
        (hf₁_int.sub hf₂_int).norm.integrableOn
      exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi h_inner, h_fdiff_eq]
  have ha_diff_int : IntegrableOn
      (fun t ↦ |oscillationClaimDensity c D₁ μ₁ t - oscillationClaimDensity c D₂ μ₂ t|)
      (Set.Ioi 0) :=
    (((integrable_oscillationClaimDensity h_supp₁ h_int₁ h_pos₁ hc hD₁).sub
      (integrable_oscillationClaimDensity h_supp₂ h_int₂ h_pos₂ hc hD₂)).norm).integrableOn
  have hm_int1 : Measurable fun t : ℝ ↦ ∫⁻ z, K₁ t z ∂ν_pos :=
    hK₁_m.lintegral_prod_right'
  have h_tot : (∫ t in Set.Ioi (0 : ℝ),
        |oscillationClaimDensity c D₁ μ₁ t - oscillationClaimDensity c D₂ μ₂ t|) ≤
      (∫ s in Set.Ioi (0 : ℝ), |h₁ s - h₂ s|) + ∫ z in Set.Ioi (0 : ℝ), |f₁ z - f₂ z| :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _))).mp <| by
      rw [ofReal_integral_eq_lintegral_ofReal ha_diff_int (ae_of_all _ fun _ ↦ abs_nonneg _),
        ENNReal.ofReal_add (integral_nonneg fun _ ↦ abs_nonneg _)
          (integral_nonneg fun _ ↦ abs_nonneg _), ← h_swap1, ← h_swap2,
        ← lintegral_add_left hm_int1]
      exact setLIntegral_mono' measurableSet_Ioi h_ptwise
  linarith [h_tot, integral_Ioi_abs_sub_oscillationDensity_le hc hD₁ hD₂,
    integral_Ioi_abs_sub_integratedTailDensity_le h_supp₂ h_int₁ h_int₂ h_pos₁ h_pos₂]

end OperatorAndDensityBound

/-! ### Section 2: Uniform Continuity Bounds (Theorem 3) and Example 3 -/

section Theorem3AndExample3

private lemma integral_Ioi_sub_add_Ioc_abs_le {g₁ g₂ k : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hk_int : IntegrableOn (fun t ↦ k (u - t) * (g₁ t - g₂ t)) (Set.Ioc 0 u))
    (hk_b : ∀ s ≥ 0, 0 ≤ k s ∧ k s ≤ 1) :
    |(∫ s in Set.Ioi u, (g₁ s - g₂ s)) + ∫ t in Set.Ioc 0 u, k (u - t) * (g₁ t - g₂ t)| ≤
      ∫ s in Set.Ioi (0 : ℝ), |g₁ s - g₂ s| := by
  have hd_int : IntegrableOn (fun s ↦ |g₁ s - g₂ s|) (Set.Ioi 0) :=
    (hg₁.sub hg₂).norm.integrableOn
  have h1 : |∫ s in Set.Ioi u, (g₁ s - g₂ s)| ≤ ∫ s in Set.Ioi u, |g₁ s - g₂ s| :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Real.norm_eq_abs _)
  have h2 : |∫ t in Set.Ioc 0 u, k (u - t) * (g₁ t - g₂ t)| ≤
      ∫ t in Set.Ioc 0 u, |g₁ t - g₂ t| :=
    ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.norm_eq_abs _)).trans
      (setIntegral_mono_on hk_int.norm (hd_int.mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (hk_b _ (sub_nonneg.mpr ht.2)).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hk_b _ (sub_nonneg.mpr ht.2)).2)
  calc |(∫ s in Set.Ioi u, (g₁ s - g₂ s)) + ∫ t in Set.Ioc 0 u, k (u - t) * (g₁ t - g₂ t)|
      ≤ |∫ s in Set.Ioi u, (g₁ s - g₂ s)| +
          |∫ t in Set.Ioc 0 u, k (u - t) * (g₁ t - g₂ t)| := abs_add_le _ _
    _ ≤ (∫ s in Set.Ioi u, |g₁ s - g₂ s|) + ∫ t in Set.Ioc 0 u, |g₁ t - g₂ t| :=
        add_le_add h1 h2
    _ = ∫ s in Set.Ioi (0 : ℝ), |g₁ s - g₂ s| := by
        rw [add_comm, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hd_int.mono_set Set.Ioc_subset_Ioi_self) (hd_int.mono_set (Set.Ioi_subset_Ioi hu)),
          Set.Ioc_union_Ioi_eq_Ioi hu]

/-- **Theorem 3** (Section 4.1): uniform continuity estimate for `\overline{K}(u)`. -/
theorem supDist_perturbedAuxTail_le {lam₁ lam₂ c D₁ D₂ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_int₁ : Integrable (fun x : ℝ ↦ |x|) μ₁) (h_int₂ : Integrable (fun x : ℝ ↦ |x|) μ₂)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hc : 0 < c) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1) (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) :
    supDist (perturbedAuxTail lam₁ c D₁ μ₁) (perturbedAuxTail lam₂ c D₂ μ₂) ≤
      (1 / (c - lam₁ * ∫ x, x ∂μ₁)) *
        (lam₁ * (∫ x, x ∂μ₁) *
          ((c / D₁) * kantorovichDist (oscillationLaw c D₁) (oscillationLaw c D₂) +
            |D₂ - D₁| / D₁ +
            kantorovichDist μ₁ μ₂ / (∫ x, x ∂μ₁) +
            |(∫ x, x ∂μ₂) - (∫ x, x ∂μ₁)| / (∫ x, x ∂μ₁)) +
          |lam₁ * (∫ x, x ∂μ₁) - lam₂ * (∫ x, x ∂μ₂)|) := by
  set K₁ := perturbedAuxTail lam₁ c D₁ μ₁
  set K₂ := perturbedAuxTail lam₂ c D₂ μ₂
  set T₁ := perturbedRenewalOp lam₁ c D₁ μ₁
  set T₂ := perturbedRenewalOp lam₂ c D₂ μ₂
  set ρ₁ := claimLoadRatio lam₁ μ₁ c
  set ρ₂ := claimLoadRatio lam₂ μ₂ c
  have hρ₁₀ : 0 ≤ ρ₁ := claimLoadRatio_nonneg hlam₁.le hc.le h_supp₁
  have hb₁ := perturbedAuxTail_bounds h_supp₁ h_int₁ h_pos₁ hlam₁ hc hD₁ h_net₁
  have hb₂ := perturbedAuxTail_bounds h_supp₂ h_int₂ h_pos₂ hlam₂ hc hD₂ h_net₂
  have hm₁ := measurable_perturbedAuxTail h_supp₁ h_int₁ h_pos₁ hlam₁ hc hD₁ h_net₁
  have hm₂ := measurable_perturbedAuxTail h_supp₂ h_int₂ h_pos₂ hlam₂ hc hD₂ h_net₂
  have hfp₁ : ∀ u ≥ 0, K₁ u = T₁ K₁ u := fun _ hu ↦ by
    dsimp only [K₁, T₁]; rw [perturbedRenewalOp_apply]
    exact perturbedAuxTail_eq_renewal h_supp₁ h_int₁ h_pos₁ hlam₁ hc hD₁ h_net₁ hu
  have hfp₂ : ∀ u ≥ 0, K₂ u = T₂ K₂ u := fun _ hu ↦ by
    dsimp only [K₂, T₂]; rw [perturbedRenewalOp_apply]
    exact perturbedAuxTail_eq_renewal h_supp₂ h_int₂ h_pos₂ hlam₂ hc hD₂ h_net₂ hu
  have hT₁K₂_b : ∀ u ≥ 0, 0 ≤ T₁ K₂ u ∧ T₁ K₂ u ≤ 1 := fun _ hu ↦
    perturbedRenewalOp_mem_unitInterval h_supp₁ h_int₁ h_pos₁ hlam₁.le hc hD₁ h_net₁.le hm₂
      (fun s _ ↦ hb₂ s) hu
  have h_eq_op : supDist K₁ K₂ = supDist (T₁ K₁) (T₂ K₂) := by
    rw [supDist_apply, supDist_apply]
    congr 1; ext z; simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [← hfp₁ u hu, ← hfp₂ u hu, h]⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [hfp₁ u hu, hfp₂ u hu, h]⟩⟩
  have h_tri : supDist K₁ K₂ ≤ supDist (T₁ K₁) (T₁ K₂) + supDist (T₁ K₂) (T₂ K₂) := by
    rw [h_eq_op]
    exact supDist_triangle
      (bddAbove_abs_sub_of_unitInterval (fun u hu ↦ hfp₁ u hu ▸ hb₁ u) hT₁K₂_b)
      (bddAbove_abs_sub_of_unitInterval hT₁K₂_b (fun u hu ↦ hfp₂ u hu ▸ hb₂ u))
  have h_contr : supDist (T₁ K₁) (T₁ K₂) ≤ ρ₁ * supDist K₁ K₂ :=
    supDist_perturbedRenewalOp_le h_supp₁ h_int₁ h_pos₁ hlam₁.le hc hD₁ hm₁ hm₂
      (fun s _ ↦ hb₁ s) (fun s _ ↦ hb₂ s)
  let a₁ := oscillationClaimDensity c D₁ μ₁
  let a₂ := oscillationClaimDensity c D₂ μ₂
  have ha₁_int := integrable_oscillationClaimDensity h_supp₁ h_int₁ h_pos₁ hc hD₁
  have ha₂_int := integrable_oscillationClaimDensity h_supp₂ h_int₂ h_pos₂ hc hD₂
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D₁ μ₁) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp₁ h_int₁ h_pos₁ hc hD₁
  let _ : IsProbabilityMeasure (oscillationClaimLaw c D₂ μ₂) :=
    isProbabilityMeasure_oscillationClaimLaw h_supp₂ h_int₂ h_pos₂ hc hD₂
  have h_op_diff : supDist (T₁ K₂) (T₂ K₂) ≤
      ρ₁ * (∫ t in Set.Ioi (0 : ℝ), |a₁ t - a₂ t|) + |ρ₁ - ρ₂| := by
    refine supDist_le_of_forall fun u hu ↦ ?_
    have hi1 : IntegrableOn (fun t ↦ K₂ (u - t) * a₁ t) (Set.Ioc 0 u) :=
      ha₁_int.integrableOn.mono' (((hm₂.comp (measurable_const.sub measurable_id)).mul
        (measurable_oscillationClaimDensity c D₁ μ₁)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hb₂ _).1
            (oscillationClaimDensity_nonneg hc hD₁ h_pos₁.le t))]
          exact mul_le_of_le_one_left (oscillationClaimDensity_nonneg hc hD₁ h_pos₁.le t)
            (hb₂ _).2)
    have hi2 : IntegrableOn (fun t ↦ K₂ (u - t) * a₂ t) (Set.Ioc 0 u) :=
      ha₂_int.integrableOn.mono' (((hm₂.comp (measurable_const.sub measurable_id)).mul
        (measurable_oscillationClaimDensity c D₂ μ₂)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hb₂ _).1
            (oscillationClaimDensity_nonneg hc hD₂ h_pos₂.le t))]
          exact mul_le_of_le_one_left (oscillationClaimDensity_nonneg hc hD₂ h_pos₂.le t)
            (hb₂ _).2)
    set J₁ := oscillationClaimTail c D₁ μ₁ u + ∫ t in Set.Ioc 0 u, K₂ (u - t) * a₁ t
    set J₂ := oscillationClaimTail c D₂ μ₂ u + ∫ t in Set.Ioc 0 u, K₂ (u - t) * a₂ t
    have hsplit : T₁ K₂ u - T₂ K₂ u = ρ₁ * (J₁ - J₂) + (ρ₁ - ρ₂) * J₂ := by
      dsimp only [T₁, T₂, J₁, J₂]; rw [perturbedRenewalOp_apply, perturbedRenewalOp_apply]; ring
    have hA_diff : oscillationClaimTail c D₁ μ₁ u - oscillationClaimTail c D₂ μ₂ u =
        ∫ t in Set.Ioi u, (a₁ t - a₂ t) := by
      have h1 := prob_withDensity_Ioc_add_Ioi (oscillationClaimDensity_nonneg hc hD₁ h_pos₁.le)
        (fun t ht ↦ by rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht)])
        ha₁_int (oscillationClaimLaw_eq_withDensity_of_nonneg hc hD₁ h_pos₁.le) hu
      have h2 := prob_withDensity_Ioc_add_Ioi (oscillationClaimDensity_nonneg hc hD₂ h_pos₂.le)
        (fun t ht ↦ by rw [oscillationClaimDensity_apply, ite_eq_right (not_lt.mpr ht)])
        ha₂_int (oscillationClaimLaw_eq_withDensity_of_nonneg hc hD₂ h_pos₂.le) hu
      rw [oscillationClaimTail_eq_one_sub_integral h_supp₁ h_int₁ h_pos₁ hc hD₁ hu,
        oscillationClaimTail_eq_one_sub_integral h_supp₂ h_int₂ h_pos₂ hc hD₂ hu,
        integral_sub ha₁_int.integrableOn ha₂_int.integrableOn]
      linarith
    have hJ12 : |J₁ - J₂| ≤ ∫ t in Set.Ioi (0 : ℝ), |a₁ t - a₂ t| := by
      have h_eq : J₁ - J₂ = (∫ t in Set.Ioi u, (a₁ t - a₂ t)) +
          ∫ t in Set.Ioc 0 u, K₂ (u - t) * (a₁ t - a₂ t) := by
        dsimp only [J₁, J₂]
        have h_sub := integral_sub hi1 hi2
        simp_rw [← mul_sub] at h_sub
        linarith [hA_diff, h_sub]
      rw [h_eq]
      exact integral_Ioi_sub_add_Ioc_abs_le hu ha₁_int ha₂_int
        ((hi1.sub hi2).congr_fun (fun t _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc)
        (fun s _ ↦ hb₂ s)
    have hJ2_b : 0 ≤ J₂ ∧ J₂ ≤ 1 := by
      refine ⟨add_nonneg
        (by rw [oscillationClaimTail_apply]; exact measureReal_nonneg)
        (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
          mul_nonneg (hb₂ _).1 (oscillationClaimDensity_nonneg hc hD₂ h_pos₂.le t)), ?_⟩
      have hle : (∫ t in Set.Ioc 0 u, K₂ (u - t) * a₂ t) ≤ ∫ t in Set.Ioc 0 u, a₂ t :=
        setIntegral_mono_on hi2 ha₂_int.integrableOn measurableSet_Ioc fun t _ ↦
          mul_le_of_le_one_left (oscillationClaimDensity_nonneg hc hD₂ h_pos₂.le t) (hb₂ _).2
      have h_tail2 := oscillationClaimTail_eq_one_sub_integral h_supp₂ h_int₂ h_pos₂ hc hD₂ hu
      dsimp only [J₂, a₂]; linarith
    rw [hsplit]
    calc |ρ₁ * (J₁ - J₂) + (ρ₁ - ρ₂) * J₂|
        ≤ |ρ₁ * (J₁ - J₂)| + |(ρ₁ - ρ₂) * J₂| := abs_add_le _ _
      _ = ρ₁ * |J₁ - J₂| + |ρ₁ - ρ₂| * J₂ := by
          rw [abs_mul, abs_of_nonneg hρ₁₀, abs_mul, abs_of_nonneg hJ2_b.1]
      _ ≤ ρ₁ * (∫ t in Set.Ioi (0 : ℝ), |a₁ t - a₂ t|) + |ρ₁ - ρ₂| :=
          add_le_add (mul_le_mul_of_nonneg_left hJ12 hρ₁₀)
            (mul_le_of_le_one_right (abs_nonneg _) hJ2_b.2)
  have h_denom_pos : 0 < c - lam₁ * ∫ x, x ∂μ₁ := by
    have h_lt : (lam₁ * ∫ x, x ∂μ₁) / c < 1 := by rwa [← claimLoadRatio_apply]
    linarith [(div_lt_one hc).mp h_lt]
  have h_one_sub : (1 - ρ₁) * supDist K₁ K₂ ≤
      ρ₁ * (∫ t in Set.Ioi (0 : ℝ), |a₁ t - a₂ t|) + |ρ₁ - ρ₂| := by linarith
  have h_mul_c := mul_le_mul_of_nonneg_left h_one_sub hc.le
  have h_lhs_c : c * ((1 - ρ₁) * supDist K₁ K₂) = (c - lam₁ * ∫ x, x ∂μ₁) * supDist K₁ K₂ := by
    dsimp only [ρ₁]; rw [claimLoadRatio_apply]; field_simp [hc.ne']
  have h_rhs_c : c * (ρ₁ * (∫ t in Set.Ioi (0 : ℝ), |a₁ t - a₂ t|) + |ρ₁ - ρ₂|) =
      lam₁ * (∫ x, x ∂μ₁) * (∫ t in Set.Ioi (0 : ℝ), |a₁ t - a₂ t|) +
        |lam₁ * (∫ x, x ∂μ₁) - lam₂ * (∫ x, x ∂μ₂)| := by
    dsimp only [ρ₁, ρ₂]; rw [claimLoadRatio_apply, claimLoadRatio_apply, ← sub_div, abs_div,
      abs_of_pos hc]; field_simp [hc.ne']
  have h_dens := mul_le_mul_of_nonneg_left
    (integral_abs_sub_oscillationClaimDensity_le h_supp₁ h_supp₂ h_int₁ h_int₂ h_pos₁ h_pos₂
      hc hD₁ hD₂)
    (mul_nonneg hlam₁.le h_pos₁.le)
  rw [h_lhs_c, h_rhs_c] at h_mul_c
  rw [one_div_mul_eq_div, le_div_iff₀' h_denom_pos]
  linarith

/-- Uniform continuity estimate for the total ruin convolution tail `\overline{K * H_1}`. -/
theorem supDist_perturbedConvolutionTail_le {lam₁ lam₂ c D₁ D₂ : ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h_supp₁ : μ₁ (Set.Iio 0) = 0) (h_supp₂ : μ₂ (Set.Iio 0) = 0)
    (h_int₁ : Integrable (fun x : ℝ ↦ |x|) μ₁) (h_int₂ : Integrable (fun x : ℝ ↦ |x|) μ₂)
    (h_pos₁ : 0 < ∫ x, x ∂μ₁) (h_pos₂ : 0 < ∫ x, x ∂μ₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hc : 0 < c) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (h_net₁ : claimLoadRatio lam₁ μ₁ c < 1) (h_net₂ : claimLoadRatio lam₂ μ₂ c < 1) :
    supDist (perturbedConvolutionTail lam₁ c D₁ μ₁) (perturbedConvolutionTail lam₂ c D₂ μ₂) ≤
      (1 / (c - lam₁ * ∫ x, x ∂μ₁)) *
        (lam₁ * (∫ x, x ∂μ₁) *
          ((c / D₁) * kantorovichDist (oscillationLaw c D₁) (oscillationLaw c D₂) +
            |D₂ - D₁| / D₁ +
            kantorovichDist μ₁ μ₂ / (∫ x, x ∂μ₁) +
            |(∫ x, x ∂μ₂) - (∫ x, x ∂μ₁)| / (∫ x, x ∂μ₁)) +
          |lam₁ * (∫ x, x ∂μ₁) - lam₂ * (∫ x, x ∂μ₂)|) +
      (c / D₁) * kantorovichDist (oscillationLaw c D₁) (oscillationLaw c D₂) +
      |D₂ - D₁| / D₁ := by
  set K₁ := perturbedAuxTail lam₁ c D₁ μ₁
  set K₂ := perturbedAuxTail lam₂ c D₂ μ₂
  let h₁ := oscillationDensity c D₁
  let h₂ := oscillationDensity c D₂
  have hb₁ := perturbedAuxTail_bounds h_supp₁ h_int₁ h_pos₁ hlam₁ hc hD₁ h_net₁
  have hb₂ := perturbedAuxTail_bounds h_supp₂ h_int₂ h_pos₂ hlam₂ hc hD₂ h_net₂
  have hm₁ := measurable_perturbedAuxTail h_supp₁ h_int₁ h_pos₁ hlam₁ hc hD₁ h_net₁
  have hm₂ := measurable_perturbedAuxTail h_supp₂ h_int₂ h_pos₂ hlam₂ hc hD₂ h_net₂
  have hh₁_int := integrable_oscillationDensity hc hD₁
  have hh₂_int := integrable_oscillationDensity hc hD₂
  have hK12_bdd := bddAbove_abs_sub_of_unitInterval (fun s _ ↦ hb₁ s) (fun s _ ↦ hb₂ s)
  let _ : IsProbabilityMeasure (oscillationLaw c D₁) := isProbabilityMeasure_oscillationLaw hc hD₁
  let _ : IsProbabilityMeasure (oscillationLaw c D₂) := isProbabilityMeasure_oscillationLaw hc hD₂
  have h_step : supDist (perturbedConvolutionTail lam₁ c D₁ μ₁)
      (perturbedConvolutionTail lam₂ c D₂ μ₂) ≤
      supDist K₁ K₂ + ∫ s in Set.Ioi (0 : ℝ), |h₁ s - h₂ s| := by
    refine supDist_le_of_forall fun u hu ↦ ?_
    rw [perturbedConvolutionTail_apply, ite_eq_left hu,
      perturbedConvolutionTail_apply, ite_eq_left hu]
    have hi11 : IntegrableOn (fun t ↦ K₁ (u - t) * h₁ t) (Set.Ioc 0 u) :=
      hh₁_int.integrableOn.mono' (((hm₁.comp (measurable_const.sub measurable_id)).mul
        (measurable_oscillationDensity c D₁)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hb₁ _).1 (oscillationDensity_nonneg hc hD₁ t))]
          exact mul_le_of_le_one_left (oscillationDensity_nonneg hc hD₁ t) (hb₁ _).2)
    have hi21 : IntegrableOn (fun t ↦ K₂ (u - t) * h₁ t) (Set.Ioc 0 u) :=
      hh₁_int.integrableOn.mono' (((hm₂.comp (measurable_const.sub measurable_id)).mul
        (measurable_oscillationDensity c D₁)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hb₂ _).1 (oscillationDensity_nonneg hc hD₁ t))]
          exact mul_le_of_le_one_left (oscillationDensity_nonneg hc hD₁ t) (hb₂ _).2)
    have hi22 : IntegrableOn (fun t ↦ K₂ (u - t) * h₂ t) (Set.Ioc 0 u) :=
      hh₂_int.integrableOn.mono' (((hm₂.comp (measurable_const.sub measurable_id)).mul
        (measurable_oscillationDensity c D₂)).aestronglyMeasurable.restrict)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hb₂ _).1 (oscillationDensity_nonneg hc hD₂ t))]
          exact mul_le_of_le_one_left (oscillationDensity_nonneg hc hD₂ t) (hb₂ _).2)
    have h_tail_eq : ∀ D : ℝ, 0 < D → oscillationTail c D u =
        1 - ∫ s in Set.Ioc 0 u, oscillationDensity c D s := fun D hD ↦ by
      let _ : IsProbabilityMeasure (oscillationLaw c D) :=
        isProbabilityMeasure_oscillationLaw hc hD
      rw [← oscillationLaw_real_Ioi hc hD u]
      exact prob_withDensity_Ioi_eq_one_sub (oscillationDensity_nonneg hc hD)
        (fun t ht ↦ by rw [oscillationDensity_apply, ite_eq_right (not_lt.mpr ht)])
        (integrable_oscillationDensity hc hD) (oscillationLaw_eq_withDensity c D) hu
    have hH_diff : oscillationTail c D₁ u - oscillationTail c D₂ u =
        ∫ s in Set.Ioi u, (h₁ s - h₂ s) := by
      have h1 := prob_withDensity_Ioc_add_Ioi (oscillationDensity_nonneg hc hD₁)
        (fun t ht ↦ by rw [oscillationDensity_apply, ite_eq_right (not_lt.mpr ht)])
        hh₁_int (oscillationLaw_eq_withDensity c D₁) hu
      have h2 := prob_withDensity_Ioc_add_Ioi (oscillationDensity_nonneg hc hD₂)
        (fun t ht ↦ by rw [oscillationDensity_apply, ite_eq_right (not_lt.mpr ht)])
        hh₂_int (oscillationLaw_eq_withDensity c D₂) hu
      rw [h_tail_eq D₁ hD₁, h_tail_eq D₂ hD₂,
        integral_sub hh₁_int.integrableOn hh₂_int.integrableOn]
      linarith
    have hsplit : (oscillationTail c D₁ u + ∫ t in Set.Ioc 0 u, K₁ (u - t) * h₁ t) -
        (oscillationTail c D₂ u + ∫ t in Set.Ioc 0 u, K₂ (u - t) * h₂ t) =
        ((∫ s in Set.Ioi u, (h₁ s - h₂ s)) + ∫ t in Set.Ioc 0 u, K₂ (u - t) * (h₁ t - h₂ t)) +
          ∫ t in Set.Ioc 0 u, (K₁ (u - t) - K₂ (u - t)) * h₁ t := by
      have h_a := integral_sub hi11 hi21
      have h_b := integral_sub hi21 hi22
      simp_rw [← sub_mul, ← mul_sub] at h_a h_b
      linarith [hH_diff, h_a, h_b]
    have h_p1 := integral_Ioi_sub_add_Ioc_abs_le hu hh₁_int hh₂_int
      ((hi21.sub hi22).congr_fun (fun t _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc)
      (fun s _ ↦ hb₂ s)
    have h_p2 : |∫ t in Set.Ioc 0 u, (K₁ (u - t) - K₂ (u - t)) * h₁ t| ≤ supDist K₁ K₂ := by
      have h_sub_ioc : IntegrableOn (fun t ↦ (K₁ (u - t) - K₂ (u - t)) * h₁ t) (Set.Ioc 0 u) :=
        (hi11.sub hi21).congr_fun (fun t _ ↦ (sub_mul _ _ _).symm) measurableSet_Ioc
      have hh₁_univ : ∫ t, h₁ t = 1 := by
        rw [← setIntegral_univ,
          ← TauCeti.Probability.measureReal_withDensity_ofReal
            (ae_of_all _ (oscillationDensity_nonneg hc hD₁)) MeasurableSet.univ
            hh₁_int.aemeasurable.restrict,
          ← oscillationLaw_eq_withDensity c D₁, probReal_univ]
      calc |∫ t in Set.Ioc 0 u, (K₁ (u - t) - K₂ (u - t)) * h₁ t|
          ≤ ∫ t in Set.Ioc 0 u, |K₁ (u - t) - K₂ (u - t)| * h₁ t :=
            (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
              (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
                rw [norm_mul, Real.norm_eq_abs,
                  Real.norm_of_nonneg (oscillationDensity_nonneg hc hD₁ t)])
        _ ≤ ∫ t in Set.Ioc 0 u, supDist K₁ K₂ * h₁ t :=
            setIntegral_mono_on (IntegrableOn.congr_fun h_sub_ioc.norm (fun t _ ↦ by
              rw [norm_mul, Real.norm_eq_abs,
                Real.norm_of_nonneg (oscillationDensity_nonneg hc hD₁ t)]) measurableSet_Ioc)
              (hh₁_int.integrableOn.const_mul (supDist K₁ K₂)) measurableSet_Ioc fun t ht ↦
                mul_le_mul_of_nonneg_right (abs_sub_le_supDist (sub_nonneg.mpr ht.2) hK12_bdd)
                  (oscillationDensity_nonneg hc hD₁ t)
        _ ≤ ∫ t, supDist K₁ K₂ * h₁ t :=
            setIntegral_le_integral (hh₁_int.const_mul (supDist K₁ K₂))
              (ae_of_all _ fun t ↦ mul_nonneg (supDist_nonneg K₁ K₂)
                (oscillationDensity_nonneg hc hD₁ t))
        _ = supDist K₁ K₂ := by rw [integral_const_mul, hh₁_univ, mul_one]
    rw [hsplit, add_comm (supDist K₁ K₂)]
    exact (abs_add_le _ _).trans (add_le_add h_p1 h_p2)
  linarith [h_step,
    supDist_perturbedAuxTail_le h_supp₁ h_supp₂ h_int₁ h_int₂ h_pos₁ h_pos₂
      hlam₁ hlam₂ hc hD₁ hD₂ h_net₁ h_net₂,
    integral_Ioi_abs_sub_oscillationDensity_le hc hD₁ hD₂]

/-- Hyperexponential mixture claim law `\overline{F}_{\widetilde{X}}(t) =
\frac{1}{2} e^{-2t} + \frac{1}{2} e^{-6t}` in Example 3 (Section 4.1, Table 3). -/
def hyperexpExample3Law : Measure ℝ :=
  (ENNReal.ofReal (1 / 2) • expMeasure 2) + (ENNReal.ofReal (1 / 2) • expMeasure 6)

/-- Structural unfolding of `hyperexpExample3Law`. -/
theorem hyperexpExample3Law_def :
    hyperexpExample3Law =
      (ENNReal.ofReal (1 / 2) • expMeasure 2) + (ENNReal.ofReal (1 / 2) • expMeasure 6) := (rfl)

/-- Pointwise evaluation of `hyperexpExample3Law`. -/
@[simp, grind =]
theorem hyperexpExample3Law_apply :
    hyperexpExample3Law =
      (ENNReal.ofReal (1 / 2) • expMeasure 2) + (ENNReal.ofReal (1 / 2) • expMeasure 6) := (rfl)

private lemma isProbabilityMeasure_hyperexpExample3Law :
    IsProbabilityMeasure hyperexpExample3Law := by
  let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure 6) := isProbabilityMeasure_expMeasure (by norm_num)
  refine ⟨?_⟩
  rw [hyperexpExample3Law_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma expMeasure_Iio_zero {r : ℝ} : (expMeasure r) (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact (setLIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) ↦
    exponentialPDF_of_neg hx).trans lintegral_zero

/-- First-moment equality `\int x\,d\widetilde{F} = 1/3 = \int x\,dF` in Example 3. -/
theorem integral_id_hyperexpExample3Law :
    (∫ x, x ∂hyperexpExample3Law) = 1 / 3 ∧ (∫ x, x ∂expMeasure 3) = 1 / 3 := by
  have hi2 : Integrable (fun x : ℝ ↦ x) (expMeasure 2) := by
    simpa [pow_one] using
      TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 2) 1
  have hi6 : Integrable (fun x : ℝ ↦ x) (expMeasure 6) := by
    simpa [pow_one] using
      TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 6) 1
  refine ⟨?_, ?_⟩
  · rw [hyperexpExample3Law_def, integral_add_measure (hi2.smul_measure ENNReal.ofReal_ne_top)
        (hi6.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 2),
      TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 6),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · rw [TauCeti.Probability.integral_id_expMeasure (by norm_num : (0 : ℝ) < 3)]
    norm_num

/-- Explicit Theorem 3 bound in Example 3 (Section 4.1, Table 3) for `0 < D₂ ≤ D₁`, `c = 1`,
`\lambda_1 = \lambda_2 = 3/2` (`\theta = 1`), `F = Exp(3)`, and
`\widetilde{F} = \frac{1}{2} Exp(2) + \frac{1}{2} Exp(6)`. -/
theorem perturbedAuxTail_exp_vs_hyperexp_bound {D₁ D₂ : ℝ} (hD₂ : 0 < D₂) (hD₁₂ : D₂ ≤ D₁) :
    supDist (perturbedAuxTail (3 / 2) 1 D₁ (expMeasure 3))
        (perturbedAuxTail (3 / 2) 1 D₂ hyperexpExample3Law) ≤
      2 * (D₁ - D₂) / D₁ + 3 * kantorovichDist (expMeasure 3) hyperexpExample3Law := by
  have hD₁ : 0 < D₁ := hD₂.trans_le hD₁₂
  let _ : IsProbabilityMeasure (expMeasure 3) := isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure hyperexpExample3Law := isProbabilityMeasure_hyperexpExample3Law
  have h_supp₂ : hyperexpExample3Law (Set.Iio 0) = 0 := by
    rw [hyperexpExample3Law_def, add_apply, smul_apply, smul_apply,
      expMeasure_Iio_zero, expMeasure_Iio_zero]
    simp
  have h_int_exp : ∀ r : ℝ, 0 < r → Integrable (fun x : ℝ ↦ |x|) (expMeasure r) := fun r hr ↦ by
    simpa [pow_one] using (TauCeti.Probability.integrable_pow_expMeasure hr 1).norm
  have h_int₂ : Integrable (fun x : ℝ ↦ |x|) hyperexpExample3Law := by
    rw [hyperexpExample3Law_def]
    exact ((h_int_exp 2 (by norm_num)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((h_int_exp 6 (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
  obtain ⟨hm₂, hm₁⟩ := integral_id_hyperexpExample3Law
  have h_net₁ : claimLoadRatio (3 / 2) (expMeasure 3) 1 < 1 := by
    rw [claimLoadRatio_apply, hm₁]; norm_num
  have h_net₂ : claimLoadRatio (3 / 2) hyperexpExample3Law 1 < 1 := by
    rw [claimLoadRatio_apply, hm₂]; norm_num
  let _ : IsProbabilityMeasure (oscillationLaw 1 D₁) :=
    isProbabilityMeasure_oscillationLaw zero_lt_one hD₁
  let _ : IsProbabilityMeasure (oscillationLaw 1 D₂) :=
    isProbabilityMeasure_oscillationLaw zero_lt_one hD₂
  have h_kanto_H : kantorovichDist (oscillationLaw 1 D₁) (oscillationLaw 1 D₂) = D₁ - D₂ := by
    rw [kantorovichDist_eq_survival]
    have h_eq : (∫ t in Set.Ioi (0 : ℝ),
          |(oscillationLaw 1 D₁).real (Set.Ioi t) - (oscillationLaw 1 D₂).real (Set.Ioi t)|) =
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(1 / D₁) * t) - Real.exp (-(1 / D₂) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [oscillationLaw_real_Ioi zero_lt_one hD₁ t, oscillationLaw_real_Ioi zero_lt_one hD₂ t,
        oscillationTail_apply, ite_eq_left ht.le, oscillationTail_apply, ite_eq_left ht.le,
        abs_of_nonneg]
      have h_le : -(1 / D₂) * t ≤ -(1 / D₁) * t :=
        mul_le_mul_of_nonneg_right (neg_le_neg (one_div_le_one_div_of_le hD₂ hD₁₂)) ht.le
      linarith [Real.exp_le_exp.mpr h_le]
    have hi1 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hD₁)) 0
    have hi2 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hD₂)) 0
    rw [h_eq, integral_sub hi1 hi2, integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hD₁)) 0,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hD₂)) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hD₁.ne', hD₂.ne']
  have h_thm3 := supDist_perturbedAuxTail_le expMeasure_Iio_zero h_supp₂
    (h_int_exp 3 (by norm_num)) h_int₂ (hm₁ ▸ by norm_num) (hm₂ ▸ by norm_num)
    (by norm_num) (by norm_num) zero_lt_one hD₁ hD₂ h_net₁ h_net₂
  rw [hm₁, hm₂, h_kanto_H, abs_of_nonpos (sub_nonpos.mpr hD₁₂)] at h_thm3
  refine h_thm3.trans_eq ?_; field_simp [hD₁.ne']; ring

end Theorem3AndExample3

end Papers.arxiv_2511_12218

end
