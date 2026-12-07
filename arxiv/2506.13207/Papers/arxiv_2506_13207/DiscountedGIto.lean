module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2506_13207.ControlledGSDE

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discounted $G$-Itô Calculus, Grönwall Moment Bounds, and Infinite-Horizon $L^2$ Integrability

This module formalizes the discounted quadratic and $C^2$ $G$-Itô calculus on canonical Wiener
space together with exponential second-moment Grönwall estimates, asymptotic transversality, and
infinite-horizon discounted square-integrability for controlled one-dimensional $G$-SDEs, proved
under standard Lean axioms:

1. **Discounted quadratic and $C^2$ $G$-Itô formulas**:
   Fubini expectation identities for $e^{-\rho T} v(X_T)$ in time-outer
   (`IsStrongGSDESolution.integral_exp_neg_mul_quad_eq`) and expectation-outer
   (`IsStrongGSDESolution.integral_exp_neg_mul_quad_eq_omega_time`) forms, plus the simultaneous
   pathwise discounted $C^2$ Itô formula (`IsStrongGSDESolution.ae_exp_neg_mul_contDiff_eq`).
2. **Second-moment Grönwall bounds and asymptotic transversality**:
   scenario and credal upper-expectation Grönwall bounds for general `α : ℝ` and closed forms for
   `α ≠ 0`, yielding $\lim_{T \to \infty} e^{-\rho T} \hat{\mathbb{E}}[X_T^2] = 0$ for all
   `α < ρ` and `0 < ρ` (`tendsto_exp_neg_mul_gUpperExp_sq_zero`).
3. **Discounted infinite-horizon $L^2$ integrability and $\varepsilon$-Young affine generators**:
   finite- and infinite-horizon discounted square-integrability and `gUpperExp` bounds
   (`IsStrongGSDESolution.integrable_and_integral_exp_neg_mul_sq_le`,
   `isScenarioIntegrable_and_gUpperExp_integral_exp_neg_mul_sq_le`), fixed-weight and
   $\varepsilon$-Young affine generator bounds (`affine_exploratory_generator_le`,
   `affine_exploratory_generator_le_eps`), and combined transversality and infinite-horizon
   integrability (`affine_exploratory_asymptotic_and_integrable`).

## Source correspondence

Formalizes the discounted $G$-Itô calculus (`Section III`, `Section IV`, proofs of Theorem 1 and
Proposition 1) and closed-loop Grönwall moment, infinite-horizon square-integrability, and
transversality bounds (`Appendix A`, `\label{eq:A.1}`–`\label{eq:A.4}`) of
`document.tex` (`arXiv:2506.13207v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_13207

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section DiscountedGIto

private lemma ae_continuous_gluedWiener :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
  Filter.Eventually.of_forall continuous_gluedWienerProcess

private lemma ae_continuous_unit_gluedWiener :
    ∀ _ : Unit, ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
  fun _ ↦ ae_continuous_gluedWiener

private lemma ae_continuous_drift_integral {H : ℝ≥0 → SingleWienerSpace → ℝ}
    (hH : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi H) :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ∧
      ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := by
  have hnat (k : ℕ) : ∀ᵐ ω ∂stdWienerInfinitePi,
      IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair]
      using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  have hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := fun T ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge T
    exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)
  exact ⟨continuous_integral_Ioc_of_forall_integrable hint, hint⟩

private lemma sigmaFinite_nnvolume : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]
    exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

private lemma continuous_exp_neg_mul_nnreal (ρ : ℝ) :
    Continuous (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ))) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp NNReal.continuous_coe

private lemma integrable_continuous_mul_timeMeasure {c : ℝ≥0 → ℝ} (hc : Continuous c)
    {T : ℝ≥0} {g : ℝ≥0 → ℝ} (hg : Integrable g (timeMeasure T)) :
    Integrable (fun s : ℝ≥0 ↦ c s * g s) (timeMeasure T) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  refine (hg.norm.const_mul (max 0 B)).mono'
    (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable) (hs_ae.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hle : |c s| ≤ B := by simpa [Real.norm_eq_abs] using hB s ⟨zero_le, hs⟩
  exact mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (abs_nonneg _)

private lemma integrable_exp_neg_mul_timeMeasure (ρ : ℝ) {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : Integrable g (timeMeasure T)) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * g s) (timeMeasure T) :=
  integrable_continuous_mul_timeMeasure (continuous_exp_neg_mul_nnreal ρ) hg

private lemma integrable_exp_neg_mul_prod (ρ : ℝ) {T : ℝ≥0}
    {g : ℝ≥0 × SingleWienerSpace → ℝ}
    (hg : Integrable g ((timeMeasure T).prod stdWienerInfinitePi)) :
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * g p)
      ((timeMeasure T).prod stdWienerInfinitePi) := by
  have hE_cont := continuous_exp_neg_mul_nnreal ρ
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hE_cont.continuousOn
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  refine (hg.norm.const_mul (max 0 B)).mono'
    ((hE_cont.comp continuous_fst).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae |>.mono fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hle := hB p.1 ⟨zero_le, hp⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  exact mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (abs_nonneg _)

private lemma brownianIntegrable_exp_neg_mul (ρ : ℝ)
    {H : ℝ≥0 → SingleWienerSpace → ℝ}
    (hH : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi H) :
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
      (fun t ω ↦ Real.exp (-ρ * (t : ℝ)) * H t ω) := by
  have hE_cont := continuous_exp_neg_mul_nnreal ρ
  have hE_pred : IsStronglyPredictable singleWienerFiltration
      (fun (t : ℝ≥0) (_ : SingleWienerSpace) ↦ Real.exp (-ρ * (t : ℝ))) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hE_cont)
  refine ⟨hE_pred.mul hH.isStronglyPredictable, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hE_cont.continuousOn
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  refine ((hH.memLp_timeMeasure T).const_mul M).mono
    ((hE_pred.mul hH.isStronglyPredictable).mono
      singleWienerFiltration.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae] with p hp
  change |Real.exp (-ρ * (p.1 : ℝ)) * H p.1 p.2| ≤ ‖M * H p.1 p.2‖
  rw [abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, abs_of_nonneg (Real.exp_pos _).le]
  have hle := hB p.1 ⟨zero_le, hp⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  exact mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (abs_nonneg _)

private lemma setIntegral_Ioc_neg_mul_exp_nnvolume (ρ : ℝ) {u t : ℝ≥0} (hut : u ≤ t) :
    ∫ s in Set.Ioc u t, -ρ * Real.exp (-ρ * (s : ℝ)) ∂nnvolume =
      Real.exp (-ρ * (t : ℝ)) - Real.exp (-ρ * (u : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (u : ℝ) (t : ℝ) = Set.Ioc u t := by
    ext s; simp [Set.mem_Ioc]
  have hcoe_int : ∫ s in Set.Ioc u t, -ρ * Real.exp (-ρ * (s : ℝ)) ∂nnvolume =
      ∫ r in (u : ℝ)..(t : ℝ), -ρ * Real.exp (-ρ * r) := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hut), ← hpre,
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
        (fun r : ℝ ↦ -ρ * Real.exp (-ρ * r)) (Set.Ioc (u : ℝ) (t : ℝ)),
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (u : ℝ) (t : ℝ)) ↦
        u.coe_nonneg.trans hr.1.le]
  rw [hcoe_int]
  have hd : ∀ r ∈ Set.uIcc (u : ℝ) (t : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.exp (-ρ * x)) (-ρ * Real.exp (-ρ * r)) r := fun r _ ↦ by
    simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-ρ)).exp
  have hint : IntervalIntegrable (fun r : ℝ ↦ -ρ * Real.exp (-ρ * r)) volume (u : ℝ) (t : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma integral_neg_mul_exp_itoIntegral_ae_eq (ρ : ℝ) (t : ℝ≥0)
    {H : ℝ≥0 → SingleWienerSpace → ℝ}
    (hH : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi H) :
    (fun ω ↦ ∫ s in Set.Ioc 0 t, (-ρ * Real.exp (-ρ * (s : ℝ))) *
      isFilteredPreBrownianReal_singleGluedWiener.itoIntegral H s ω ∂nnvolume) =ᵐ[
        stdWienerInfinitePi]
      fun ω ↦ Real.exp (-ρ * (t : ℝ)) *
        isFilteredPreBrownianReal_singleGluedWiener.itoIntegral H t ω -
        isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
          (fun (s : ℝ≥0) ω' ↦ Real.exp (-ρ * (s : ℝ)) * H s ω') t ω := by
  let P := stdWienerInfinitePi
  let ℱ := singleWienerFiltration
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  have hE_cont := continuous_exp_neg_mul_nnreal ρ
  let w (s : ℝ≥0) : ℝ := -ρ * Real.exp (-ρ * (s : ℝ))
  have hw_cont : Continuous w := continuous_const.mul hE_cont
  have hw_meas : AEStronglyMeasurable w (nnvolume.restrict (Set.Ioc 0 t)) :=
    hw_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc
  have hw_bdd : ∃ C, ∀ s ∈ Set.Ioc 0 t, |w s| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hw_cont.continuousOn
    exact ⟨C, fun s hs ↦ by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩⟩
  have hfub := hW.weighted_stochastic_fubini_Ioc_ae_eq ae_continuous_gluedWiener hH zero_le
    hw_meas hw_bdd
  have hEH_bi := brownianIntegrable_exp_neg_mul ρ hH
  let tailFun (u : ℝ≥0) : ℝ := if u ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u t, w s ∂nnvolume else 0
  have htail_eq_ite (u : ℝ≥0) : tailFun u =
      if u ∈ Set.Ioc 0 t then Real.exp (-ρ * (t : ℝ)) - Real.exp (-ρ * (u : ℝ)) else 0 := by
    dsimp only [tailFun, w]
    split_ifs with hu
    · exact setIntegral_Ioc_neg_mul_exp_nnvolume ρ hu.2
    · rfl
  have htail_pred : IsStronglyPredictable ℱ (fun u ω' ↦ tailFun u * H u ω') := by
    have h1 : (fun u ω' ↦ tailFun u * H u ω') = fun u ω' ↦
        if u ∈ Set.Ioc 0 t then
          (Real.exp (-ρ * (t : ℝ)) - Real.exp (-ρ * (u : ℝ))) * H u ω'
        else 0 := by
      ext u ω'; simp only [htail_eq_ite]; split_ifs <;> simp
    rw [h1]
    exact Measurable.isStronglyPredictable_ite_zero
      ((measurable_const.sub (hE_cont.measurable.comp ℱ.measurable_fst_predictable)).mul
        hH.isStronglyPredictable.measurable) measurableSet_Ioc
  let diffSub (u : ℝ≥0) (ω' : SingleWienerSpace) : ℝ :=
    (Real.exp (-ρ * (t : ℝ)) - Real.exp (-ρ * (u : ℝ))) * H u ω'
  have hrew : diffSub = (fun u ω' ↦ Real.exp (-ρ * (t : ℝ)) * H u ω') -
      (fun (u : ℝ≥0) ω' ↦ Real.exp (-ρ * (u : ℝ)) * H u ω') := by
    ext u ω'; simp only [diffSub, Pi.sub_apply]; ring
  have hdiff_sub_bi : BrownianIntegrable ℱ P diffSub := by
    rw [hrew]; exact (hH.const_mul (Real.exp (-ρ * (t : ℝ)))).sub hEH_bi
  have htail_congr : hW.itoIntegral (fun u ω' ↦ tailFun u * H u ω') ≡ᵐ[P]
      hW.itoIntegral (fun u ω' ↦ if u ≤ t then diffSub u ω' else 0) :=
    (hW.itoIntegral_congr_indist ae_continuous_gluedWiener (hdiff_sub_bi.ite_le_const t)
      htail_pred fun T ↦ by
        have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
          rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae]
          with ⟨u, ω⟩ hu
        change (if u ≤ t then diffSub u ω else 0) = tailFun u * H u ω
        rw [htail_eq_ite]
        by_cases hut : u ≤ t
        · simp only [hut, ↓reduceIte, Set.mem_Ioc, hu.1, and_self, diffSub]
        · simp only [hut, ↓reduceIte, Set.mem_Ioc, and_false, zero_mul]).symm
  have hM_0 := hW.itoIntegral_zero_ae_eq ae_continuous_gluedWiener hH
  have hcut := (hW.itoIntegral_indicator_Iic_indist ae_continuous_gluedWiener
    hdiff_sub_bi t).ae_eq_eval t
  have hsub := (hW.itoIntegral_sub_indist ae_continuous_gluedWiener
    (hH.const_mul (Real.exp (-ρ * (t : ℝ)))) hEH_bi).ae_eq_eval t
  have hcmul := (hW.itoIntegral_const_mul_indist ae_continuous_gluedWiener hH
    (Real.exp (-ρ * (t : ℝ)))).ae_eq_eval t
  filter_upwards [hfub, hM_0, htail_congr.ae_eq_eval t, hcut, hsub, hcmul]
    with ω hfω hm0 htc hct hsb hcm
  have hfω' : ∫ s in Set.Ioc 0 t, w s * hW.itoIntegral H s ω ∂nnvolume =
      hW.itoIntegral (fun u ω' ↦ tailFun u * H u ω') t ω := by
    have hm0' : hW.itoIntegral H 0 ω = 0 := hm0
    simpa only [hm0', sub_zero, tailFun] using hfω
  rw [hfω', htc, hct, min_self, hrew]
  have hsb' : hW.itoIntegral ((fun u ω' ↦ Real.exp (-ρ * (t : ℝ)) * H u ω') -
      (fun (u : ℝ≥0) ω' ↦ Real.exp (-ρ * (u : ℝ)) * H u ω')) t ω =
      hW.itoIntegral (fun u ω' ↦ Real.exp (-ρ * (t : ℝ)) * H u ω') t ω -
      hW.itoIntegral (fun (u : ℝ≥0) ω' ↦ Real.exp (-ρ * (u : ℝ)) * H u ω') t ω := hsb
  have hcm' : hW.itoIntegral (fun u ω' ↦ Real.exp (-ρ * (t : ℝ)) * H u ω') t ω =
      Real.exp (-ρ * (t : ℝ)) * hW.itoIntegral H t ω := hcm
  linarith

private lemma deterministic_exp_ibp (ρ : ℝ) (t : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 t) nnvolume) :
    let G : ℝ≥0 → ℝ := fun s ↦ ∫ u in Set.Ioc 0 s, g u ∂nnvolume
    IntegrableOn (fun s : ℝ≥0 ↦ (-ρ * Real.exp (-ρ * (s : ℝ))) * G s) (Set.Ioc 0 t) nnvolume ∧
      Real.exp (-ρ * (t : ℝ)) * G t =
        ∫ s in Set.Ioc 0 t,
          ((-ρ * Real.exp (-ρ * (s : ℝ))) * G s + Real.exp (-ρ * (s : ℝ)) * g s) ∂nnvolume := by
  intro G
  let w (s : ℝ≥0) : ℝ := -ρ * Real.exp (-ρ * (s : ℝ))
  have hw_cont : Continuous w := continuous_const.mul (continuous_exp_neg_mul_nnreal ρ)
  have hw_int : Integrable w (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_int : Integrable g (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact hg
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * g p.2)
      ((timeMeasure t).prod (timeMeasure t)) := hw_int.mul_prod hg_int
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
  have hS₂ : MeasurableSet S₂ := measurableSet_le measurable_fst measurable_snd
  have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨s, u⟩; simp [S₁, S₂, lt_or_ge]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨s, u⟩ h1 h2 ↦ not_lt.mpr h2 h1
  have hae_mem : ∀ᵐ s ∂(timeMeasure t), s ∈ Set.Ioc 0 t := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have hsplit : ∫ p, w p.1 * g p.2 ∂((timeMeasure t).prod (timeMeasure t)) =
      (∫ p in S₁, w p.1 * g p.2 ∂((timeMeasure t).prod (timeMeasure t))) +
        ∫ p in S₂, w p.1 * g p.2 ∂((timeMeasure t).prod (timeMeasure t)) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
  have hsec1 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * g p.2) (s, u) ∂(timeMeasure t) =
        w s * G s := fun s hs ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * g p.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ w s * g u) := by
      ext u; by_cases hus : u < s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iio, integral_const_mul]
    congr 1
    have hIio : Set.Iio s ∩ Set.Ioc 0 t = Set.Ioo 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iio, hIio]
    have hdiff : Set.Ioc (0 : ℝ≥0) s \ Set.Ioo 0 s ⊆ {s} := fun u ⟨⟨hu0, hus⟩, hnot⟩ ↦
      le_antisymm hus (le_of_not_gt fun hlt ↦ hnot ⟨hu0, hlt⟩)
    have hsing : nnvolume {s} = 0 := by
      rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, Real.volume_singleton]
    have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Ioc 0 s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hu, hnot⟩ ↦ hnot (Set.Ioo_subset_Ioc_self hu)
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hempty, measure_empty], measure_mono_null hdiff hsing⟩)
  have hsec2 : ∀ u ∈ Set.Ioc 0 t,
      ∫ s, S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * g p.2) (s, u) ∂(timeMeasure t) =
        (Real.exp (-ρ * (u : ℝ)) - 1) * g u := fun u hu ↦ by
    have hind : (fun s ↦ S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ w p.1 * g p.2) (s, u)) =
        (Set.Iic u).indicator (fun s ↦ w s * g u) := by
      ext s; by_cases hsu : s ≤ u <;> simp [S₂, hsu]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    have hIic : Set.Iic u ∩ Set.Ioc 0 t = Set.Ioc 0 u := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
    simpa [w] using setIntegral_Ioc_neg_mul_exp_nnvolume ρ (u := 0) (t := u) zero_le
  have h1 : ∫ p in S₁, w p.1 * g p.2 ∂((timeMeasure t).prod (timeMeasure t)) =
      ∫ s, w s * G s ∂(timeMeasure t) := by
    rw [← integral_indicator hS₁, integral_prod _ (hprod.indicator hS₁)]
    exact integral_congr_ae (hae_mem.mono hsec1)
  have h2 : ∫ p in S₂, w p.1 * g p.2 ∂((timeMeasure t).prod (timeMeasure t)) =
      ∫ (u : ℝ≥0), (Real.exp (-ρ * (u : ℝ)) - 1) * g u ∂(timeMeasure t) := by
    rw [← integral_indicator hS₂, integral_prod_symm _ (hprod.indicator hS₂)]
    exact integral_congr_ae (hae_mem.mono hsec2)
  have hint1 : Integrable (fun s ↦ w s * G s) (timeMeasure t) :=
    (hprod.indicator hS₁).integral_prod_left.congr (hae_mem.mono hsec1)
  have hint2 : Integrable (fun u : ℝ≥0 ↦ (Real.exp (-ρ * (u : ℝ)) - 1) * g u) (timeMeasure t) :=
    (hprod.indicator hS₂).integral_prod_right.congr (hae_mem.mono hsec2)
  have hprod_eq : ∫ p, w p.1 * g p.2 ∂((timeMeasure t).prod (timeMeasure t)) =
      (Real.exp (-ρ * (t : ℝ)) - 1) * G t := by
    rw [integral_prod _ hprod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, timeMeasure_eq_nnvolume_restrict]
    have hw0 := setIntegral_Ioc_neg_mul_exp_nnvolume ρ (u := 0) (t := t) zero_le
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero] at hw0
    dsimp only [w, G]
    rw [hw0]
  refine ⟨by simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, w] using hint1, ?_⟩
  have hcomb : (Real.exp (-ρ * (t : ℝ)) - 1) * G t =
      ∫ (s : ℝ≥0), (w s * G s + (Real.exp (-ρ * (s : ℝ)) - 1) * g s) ∂(timeMeasure t) := by
    rw [← hprod_eq, hsplit, h1, h2, ← integral_add hint1 hint2]
  have hGt : G t = ∫ s, g s ∂(timeMeasure t) := by simp [G, timeMeasure_eq_nnvolume_restrict]
  have hadd2 := integral_add (hint1.add hint2) hg_int
  dsimp only [Pi.add_apply] at hadd2
  rw [show Real.exp (-ρ * (t : ℝ)) * G t = (Real.exp (-ρ * (t : ℝ)) - 1) * G t + G t by ring,
    hcomb, hGt, ← hadd2, timeMeasure_eq_nnvolume_restrict]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp only [w]; ring

private lemma isMultiItoProcess_exp_neg_mul {ρ : ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} {X₀ : SingleWienerSpace → ℝ}
    {a : ℝ≥0 → SingleWienerSpace → ℝ} {b : Unit → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener) X X₀ a b) :
    IsMultiItoProcess singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener)
      (fun t ω ↦ Real.exp (-ρ * (t : ℝ)) * X t ω) X₀
      (fun t ω ↦ Real.exp (-ρ * (t : ℝ)) * (-ρ * X t ω + a t ω))
      (fun k t ω ↦ Real.exp (-ρ * (t : ℝ)) * b k t ω) := by
  let P := stdWienerInfinitePi
  let ℱ := singleWienerFiltration
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  have hE_cont := continuous_exp_neg_mul_nnreal ρ
  have hE_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (_ : SingleWienerSpace) ↦ Real.exp (-ρ * (t : ℝ))) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hE_cont)
  have hdrift_bi := brownianIntegrable_exp_neg_mul ρ
    (((hX.brownianIntegrable ae_continuous_unit_gluedWiener).const_mul (-ρ)).add
      hX.brownianIntegrable_drift)
  have hdiff_bi (k : Unit) := brownianIntegrable_exp_neg_mul ρ (hX.brownianIntegrable_diff k)
  refine isMultiItoProcess_iff.mpr ⟨hX.stronglyMeasurable_init, hX.memLp_init,
    hE_pred.mul hX.isStronglyPredictable_X,
    hX.ae_continuous_X.mono fun _ hc ↦ hE_cont.mul hc,
    fun t ↦ (hX.memLp_X t).const_mul (Real.exp (-ρ * (t : ℝ))),
    hdrift_bi, fun _ ↦ hdiff_bi (), fun t ↦ ?_⟩
  let M : ℝ≥0 → SingleWienerSpace → ℝ := hW.itoIntegral (b ())
  let A : ℝ≥0 → SingleWienerSpace → ℝ := fun s ω ↦ ∫ u in Set.Ioc 0 s, a u ω ∂nnvolume
  let w (s : ℝ≥0) : ℝ := -ρ * Real.exp (-ρ * (s : ℝ))
  have hw_cont : Continuous w := continuous_const.mul hE_cont
  have hfub_eval := integral_neg_mul_exp_itoIntegral_ae_eq ρ t (hX.brownianIntegrable_diff ())
  have ha_ae := ae_continuous_drift_integral hX.brownianIntegrable_drift
  have hae_path_prod :
      (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2) =ᵐ[(timeMeasure t).prod P]
        fun p ↦ X₀ p.2 + A p.1 p.2 + M p.1 p.2 := by
    have hae_A_meas : IsStronglyPredictable ℱ A :=
      isStronglyPredictable_integral_Ioc hX.brownianIntegrable_drift.isStronglyPredictable
    have hae_M_meas : IsStronglyPredictable ℱ M :=
      hW.isStronglyPredictable_itoIntegral ae_continuous_gluedWiener
        (hX.brownianIntegrable_diff ())
    refine (Measure.ae_prod_iff_ae_ae <| measurableSet_eq_fun
      (hX.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
      ((((hX.stronglyMeasurable_init.mono (ℱ.le 0)).measurable.comp measurable_snd).add
        (hae_A_meas.mono ℱ.predictable_le_prod).measurable).add
        (hae_M_meas.mono ℱ.predictable_le_prod).measurable)).mpr (.of_forall fun s ↦ ?_)
    filter_upwards [hX.ae_eq s] with ω hω
    dsimp only [Function.uncurry, Pi.add_apply, Function.comp_apply, A, M, hW]
    simpa only [Fintype.sum_unique] using hω
  have hae_X_omega : ∀ᵐ ω ∂P, (fun s : ℝ≥0 ↦ X s ω) =ᵐ[timeMeasure t]
      fun s ↦ X₀ ω + A s ω + M s ω :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P)
        (ν := timeMeasure t)).quasiMeasurePreserving.ae_eq_comp hae_path_prod)
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ M s ω) :=
    hW.ae_continuous_itoIntegral ae_continuous_gluedWiener (hX.brownianIntegrable_diff ())
  have hEa_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * a s ω)
      (Set.Ioc 0 t) nnvolume := by
    have hEa_bi := brownianIntegrable_exp_neg_mul ρ hX.brownianIntegrable_drift
    filter_upwards [((hEa_bi.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair]
      using hω
  filter_upwards [hX.ae_eq t, hfub_eval, hae_X_omega, ha_ae, hM_cont, hEa_ae]
    with ω hXt hfM hXω haω hMω hEaω
  obtain ⟨hwA_io, hdet⟩ := deterministic_exp_ibp ρ t (haω.2 t)
  have hw_Ioc_int : Integrable (fun s : ℝ≥0 ↦ w s) (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hwX0_int : Integrable (fun s : ℝ≥0 ↦ w s * X₀ ω) (timeMeasure t) :=
    hw_Ioc_int.mul_const (X₀ ω)
  have hwA_int : Integrable (fun s : ℝ≥0 ↦ w s * A s ω) (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact hwA_io
  have hwM_int : Integrable (fun s : ℝ≥0 ↦ w s * M s ω) (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact (hw_cont.mul hMω).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hEa_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * a s ω) (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact hEaω
  have hcongr_rhs :
      ∫ s in Set.Ioc 0 t, (Real.exp (-ρ * (s : ℝ)) * (-ρ * X s ω + a s ω)) ∂nnvolume =
        ∫ s in Set.Ioc 0 t,
          (w s * (X₀ ω + A s ω + M s ω) + Real.exp (-ρ * (s : ℝ)) * a s ω) ∂nnvolume := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    refine integral_congr_ae (hXω.mono fun s hs ↦ ?_)
    dsimp only [w] at hs ⊢
    rw [hs]; ring
  have hsplit_rhs :
      ∫ s in Set.Ioc 0 t,
        (w s * (X₀ ω + A s ω + M s ω) + Real.exp (-ρ * (s : ℝ)) * a s ω) ∂nnvolume =
        (∫ s in Set.Ioc 0 t, w s * X₀ ω ∂nnvolume) +
        (∫ s in Set.Ioc 0 t, (w s * A s ω + Real.exp (-ρ * (s : ℝ)) * a s ω) ∂nnvolume) +
        (∫ s in Set.Ioc 0 t, w s * M s ω ∂nnvolume) := by
    have hadd1 := integral_add (hwX0_int.add (hwA_int.add hEa_int)) hwM_int
    have hadd2 := integral_add hwX0_int (hwA_int.add hEa_int)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [← timeMeasure_eq_nnvolume_restrict, ← hadd2, ← hadd1]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hX0_eval : ∫ s in Set.Ioc 0 t, w s * X₀ ω ∂nnvolume =
      (Real.exp (-ρ * (t : ℝ)) - 1) * X₀ ω := by
    rw [integral_mul_const]
    simpa [w] using
      congrArg (· * X₀ ω) (setIntegral_Ioc_neg_mul_exp_nnvolume ρ (u := 0) (t := t) zero_le)
  have hXt' : X t ω = X₀ ω + A t ω + M t ω := by
    simpa only [Fintype.sum_unique] using hXt
  have hfM' : ∫ s in Set.Ioc 0 t, w s * M s ω ∂nnvolume =
      Real.exp (-ρ * (t : ℝ)) * M t ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ Real.exp (-ρ * (s : ℝ)) * b () s ω') t ω := hfM
  simp only [Fintype.sum_unique]
  change Real.exp (-ρ * (t : ℝ)) * X t ω =
    X₀ ω + (∫ s in Set.Ioc 0 t, Real.exp (-ρ * (s : ℝ)) * (-ρ * X s ω + a s ω) ∂nnvolume) +
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ Real.exp (-ρ * (s : ℝ)) * b () s ω') t ω
  rw [hXt', hcongr_rhs, hsplit_rhs, hX0_eval, ← hdet, hfM']
  ring

private lemma integral_exp_neg_mul_quad_prod_eq
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) (ρ k₂ k₁ k₀ : ℝ) (T : ℝ≥0) :
    let v := fun y : ℝ ↦ (1 / 2 : ℝ) * k₂ * y ^ 2 + k₁ * y + k₀
    let G : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
      (-ρ * v (X p.1 p.2) + (k₂ * X p.1 p.2 + k₁) * bCtrl p.1 (X p.1 p.2) p.2 +
        (1 / 2 : ℝ) * k₂ * (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2)
    Integrable G ((timeMeasure T).prod stdWienerInfinitePi) ∧
      ∫ ω, Real.exp (-ρ * (T : ℝ)) * v (X T ω) ∂stdWienerInfinitePi =
        v x + ∫ p, G p ∂((timeMeasure T).prod stdWienerInfinitePi) := by
  intro v G
  let hm := isStrongGSDESolution_iff.mp hX
  have hY := isMultiItoProcess_exp_neg_mul (ρ := ρ / 2) hm
  have hEρ := isMultiItoProcess_exp_neg_mul (ρ := ρ) hm
  have horth : IsCrossOrthogonalBrownian singleWienerFiltration (fun _ : Unit ↦ gluedWienerProcess)
      stdWienerInfinitePi (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener) :=
    isCrossOrthogonalBrownian_of_subsingleton
  have hibp_sq := hY.integral_mul_sub_eq_time_omega ae_continuous_unit_gluedWiener horth hY T
  have hibp_lin := hEρ.integral_eq ae_continuous_unit_gluedWiener T
  have hX_tm := (hm.brownianIntegrable ae_continuous_unit_gluedWiener).memLp_timeMeasure T
  have ha_tm := hm.brownianIntegrable_drift.memLp_timeMeasure T
  have hb_tm := (hm.brownianIntegrable_diff ()).memLp_timeMeasure T
  let μ := (timeMeasure T).prod stdWienerInfinitePi
  have hsq : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (X p.1 p.2) ^ 2) μ :=
    hX_tm.integrable_sq
  have hXa : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2 * bCtrl p.1 (X p.1 p.2) p.2) μ :=
    hX_tm.integrable_mul ha_tm
  have hbb : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2) μ :=
    hb_tm.integrable_sq
  have hX1 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2) μ :=
    hX_tm.integrable one_le_two
  have ha1 : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ bCtrl p.1 (X p.1 p.2) p.2) μ :=
    ha_tm.integrable one_le_two
  let G₂ (p : ℝ≥0 × SingleWienerSpace) : ℝ := Real.exp (-ρ * (p.1 : ℝ)) *
    (-ρ * (X p.1 p.2) ^ 2 + 2 * (X p.1 p.2 * bCtrl p.1 (X p.1 p.2) p.2) +
      (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2)
  let G₁ (p : ℝ≥0 × SingleWienerSpace) : ℝ :=
    Real.exp (-ρ * (p.1 : ℝ)) * (-ρ * X p.1 p.2 + bCtrl p.1 (X p.1 p.2) p.2)
  let G₀ (p : ℝ≥0 × SingleWienerSpace) : ℝ := Real.exp (-ρ * (p.1 : ℝ)) * (-ρ * k₀)
  have hG₂ : Integrable G₂ μ :=
    integrable_exp_neg_mul_prod ρ (((hsq.const_mul (-ρ)).add (hXa.const_mul 2)).add hbb)
  have hG₁ : Integrable G₁ μ :=
    integrable_exp_neg_mul_prod ρ ((hX1.const_mul (-ρ)).add ha1)
  have hG₀ : Integrable G₀ μ := integrable_exp_neg_mul_prod ρ (integrable_const (-ρ * k₀))
  have hG_eq : G = fun p ↦ ((1 / 2 : ℝ) * k₂) * G₂ p + k₁ * G₁ p + G₀ p := by
    ext p; dsimp only [G, G₂, G₁, G₀, v]; ring
  have hG_int : Integrable G μ := by
    rw [hG_eq]
    exact ((hG₂.const_mul _).add (hG₁.const_mul _)).add hG₀
  refine ⟨hG_int, ?_⟩
  have hG₂_eval : ∫ p, G₂ p ∂μ =
      (∫ ω, Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2 ∂stdWienerInfinitePi) - x ^ 2 := by
    rw [integral_prod _ hG₂, timeMeasure_eq_nnvolume_restrict]
    have hlhs : ∫ ω, (Real.exp (-(ρ / 2) * (T : ℝ)) * X T ω) *
        (Real.exp (-(ρ / 2) * (T : ℝ)) * X T ω) ∂stdWienerInfinitePi =
        ∫ ω, Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2 ∂stdWienerInfinitePi := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      calc (Real.exp (-(ρ / 2) * (T : ℝ)) * X T ω) * (Real.exp (-(ρ / 2) * (T : ℝ)) * X T ω)
          = (Real.exp (-(ρ / 2) * (T : ℝ)) * Real.exp (-(ρ / 2) * (T : ℝ))) * (X T ω) ^ 2 := by ring
        _ = Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2 := by
            rw [← Real.exp_add]; congr 2; ring
    have hinit : ∫ _ω, x * x ∂stdWienerInfinitePi = x ^ 2 := by
      simp only [integral_const, measure_univ, ENNReal.toReal_one, Measure.real, one_smul]; ring
    rw [hlhs, hinit] at hibp_sq
    have hrhs : ∫ s in Set.Ioc 0 T, (∫ ω, G₂ (s, ω) ∂stdWienerInfinitePi) ∂nnvolume =
        ∫ s in Set.Ioc 0 T,
          (∫ ω, ((Real.exp (-(ρ / 2) * (s : ℝ)) * X s ω) *
              (Real.exp (-(ρ / 2) * (s : ℝ)) * (-(ρ / 2) * X s ω + bCtrl s (X s ω) ω)) +
            (Real.exp (-(ρ / 2) * (s : ℝ)) * X s ω) *
              (Real.exp (-(ρ / 2) * (s : ℝ)) * (-(ρ / 2) * X s ω + bCtrl s (X s ω) ω)) +
            ∑ _k : Unit, (Real.exp (-(ρ / 2) * (s : ℝ)) * (σCtrl s (X s ω) ω * ϑ s ω)) *
              (Real.exp (-(ρ / 2) * (s : ℝ)) * (σCtrl s (X s ω) ω * ϑ s ω)))
            ∂stdWienerInfinitePi) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [G₂, Fintype.sum_unique]
      have he : Real.exp (-(ρ / 2) * (s : ℝ)) * Real.exp (-(ρ / 2) * (s : ℝ)) =
          Real.exp (-ρ * (s : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    linarith [hibp_sq, hrhs]
  have hG₁_eval : ∫ p, G₁ p ∂μ =
      (∫ ω, Real.exp (-ρ * (T : ℝ)) * X T ω ∂stdWienerInfinitePi) - x := by
    rw [integral_prod _ hG₁, timeMeasure_eq_nnvolume_restrict]
    have h1 : ∫ ω, Real.exp (-ρ * (T : ℝ)) * X T ω ∂stdWienerInfinitePi =
        x + ∫ s in Set.Ioc 0 T, (∫ ω, G₁ (s, ω) ∂stdWienerInfinitePi) ∂nnvolume := by
      simpa only [integral_const, measure_univ, ENNReal.toReal_one, Measure.real, one_smul, G₁]
        using hibp_lin
    linarith
  have hG₀_eval : ∫ p, G₀ p ∂μ = Real.exp (-ρ * (T : ℝ)) * k₀ - k₀ := by
    rw [integral_prod _ hG₀, timeMeasure_eq_nnvolume_restrict]
    simp only [G₀, integral_const, measure_univ, ENNReal.toReal_one, Measure.real, smul_eq_mul,
      one_mul]
    have hrew : (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * (-ρ * k₀)) =
        fun s : ℝ≥0 ↦ (-ρ * Real.exp (-ρ * (s : ℝ))) * k₀ := by ext s; ring
    rw [hrew, integral_mul_const,
      setIntegral_Ioc_neg_mul_exp_nnvolume ρ (u := 0) (t := T) zero_le]
    simp; ring
  have hG_split : ∫ p, G p ∂μ =
      ((1 / 2 : ℝ) * k₂) * (∫ p, G₂ p ∂μ) + k₁ * (∫ p, G₁ p ∂μ) + ∫ p, G₀ p ∂μ := by
    have ha1 := integral_add ((hG₂.const_mul ((1 / 2 : ℝ) * k₂)).add (hG₁.const_mul k₁)) hG₀
    have ha2 := integral_add (hG₂.const_mul ((1 / 2 : ℝ) * k₂)) (hG₁.const_mul k₁)
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [hG_eq, ha1, ha2, integral_const_mul, integral_const_mul]
  have hlhs_split : ∫ ω, Real.exp (-ρ * (T : ℝ)) * v (X T ω) ∂stdWienerInfinitePi =
      ((1 / 2 : ℝ) * k₂) * (∫ ω, Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2 ∂stdWienerInfinitePi) +
      k₁ * (∫ ω, Real.exp (-ρ * (T : ℝ)) * X T ω ∂stdWienerInfinitePi) +
      Real.exp (-ρ * (T : ℝ)) * k₀ := by
    have h1 : Integrable (fun ω ↦ ((1 / 2 : ℝ) * k₂) * (Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2))
        stdWienerInfinitePi := ((hm.memLp_X T).integrable_sq.const_mul _).const_mul _
    have h2 : Integrable (fun ω ↦ k₁ * (Real.exp (-ρ * (T : ℝ)) * X T ω)) stdWienerInfinitePi :=
      (((hm.memLp_X T).integrable one_le_two).const_mul _).const_mul _
    have h3 : Integrable (fun _ : SingleWienerSpace ↦ Real.exp (-ρ * (T : ℝ)) * k₀)
        stdWienerInfinitePi := integrable_const _
    have ha1 := integral_add (h1.add h2) h3
    have ha2 := integral_add h1 h2
    dsimp only [Pi.add_apply] at ha1 ha2
    have hrew : (fun ω ↦ Real.exp (-ρ * (T : ℝ)) * v (X T ω)) =
        fun ω ↦ ((1 / 2 : ℝ) * k₂) * (Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2) +
          k₁ * (Real.exp (-ρ * (T : ℝ)) * X T ω) + (Real.exp (-ρ * (T : ℝ)) * k₀) := by
      ext ω; dsimp only [v]; ring
    rw [hrew, ha1, ha2, integral_const_mul ((1 / 2 : ℝ) * k₂), integral_const_mul k₁]
    simp only [integral_const, measure_univ, ENNReal.toReal_one, Measure.real, smul_eq_mul,
      one_mul]
  rw [hlhs_split, hG_split, hG₂_eval, hG₁_eval, hG₀_eval]
  dsimp only [v]
  ring

/-- Unstopped discounted quadratic Itô expectation identity (time-outer Fubini form) for any
strong $G$-SDE solution `X` and quadratic function $v(y) = \frac{1}{2} k_2 y^2 + k_1 y + k_0$:
$$\mathbb{E}\bigl[e^{-\rho T} v(X_T)\bigr] = v(x) + \int_0^T e^{-\rho s}\,\mathbb{E}\bigl[
  -\rho v(X_s) + (k_2 X_s + k_1) b(s, X_s) + \tfrac{1}{2} k_2 (\sigma(s, X_s) \vartheta_s)^2
  \bigr]\,ds.$$ -/
theorem IsStrongGSDESolution.integral_exp_neg_mul_quad_eq
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) (ρ k₂ k₁ k₀ : ℝ) (T : ℝ≥0) :
    let v := fun y : ℝ ↦ (1 / 2 : ℝ) * k₂ * y ^ 2 + k₁ * y + k₀
    ∫ ω, Real.exp (-ρ * (T : ℝ)) * v (X T ω) ∂stdWienerInfinitePi =
      v x + ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) *
        (∫ ω, (-ρ * v (X s ω) + (k₂ * X s ω + k₁) * bCtrl s (X s ω) ω +
          (1 / 2 : ℝ) * k₂ * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi) ∂nnvolume := by
  intro v
  obtain ⟨hG_int, heq⟩ := integral_exp_neg_mul_quad_prod_eq hX ρ k₂ k₁ k₀ T
  rw [heq, integral_prod _ hG_int, timeMeasure_eq_nnvolume_restrict]
  simp_rw [integral_const_mul]
  rfl

/-- Unstopped discounted quadratic Itô expectation identity (expectation-outer Fubini form) for
any strong $G$-SDE solution `X` and quadratic $v(y) = \frac{1}{2} k_2 y^2 + k_1 y + k_0$. -/
theorem IsStrongGSDESolution.integral_exp_neg_mul_quad_eq_omega_time
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) (ρ k₂ k₁ k₀ : ℝ) (T : ℝ≥0) :
    let v := fun y : ℝ ↦ (1 / 2 : ℝ) * k₂ * y ^ 2 + k₁ * y + k₀
    ∫ ω, Real.exp (-ρ * (T : ℝ)) * v (X T ω) ∂stdWienerInfinitePi =
      v x + ∫ ω, (∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) *
        (-ρ * v (X s ω) + (k₂ * X s ω + k₁) * bCtrl s (X s ω) ω +
          (1 / 2 : ℝ) * k₂ * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂nnvolume)
        ∂stdWienerInfinitePi := by
  intro v
  obtain ⟨hG_int, heq⟩ := integral_exp_neg_mul_quad_prod_eq hX ρ k₂ k₁ k₀ T
  rw [heq, integral_prod_symm _ hG_int, timeMeasure_eq_nnvolume_restrict]

/-- Discounted $C^2$ Itô decomposition for any strong $G$-SDE solution `X` and `f : ℝ → ℝ`
with `ContDiff ℝ 2 f`, simultaneous `stdWienerInfinitePi`-almost surely across all `t : ℝ≥0`:
$$e^{-\rho t} f(X_t) - f(x) = \int_0^t e^{-\rho s} f'(X_s)\sigma(s, X_s)\vartheta_s\,dW_s
  + \int_0^t e^{-\rho s}\bigl(-\rho f(X_s) + f'(X_s) b(s, X_s) + \tfrac{1}{2} f''(X_s)
    (\sigma(s, X_s)\vartheta_s)^2\bigr)\,ds.$$ -/
theorem IsStrongGSDESolution.ae_exp_neg_mul_contDiff_eq
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) (ρ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0,
      Real.exp (-ρ * (t : ℝ)) * f (X t ω) - f x =
        isFilteredPreBrownianReal_singleGluedWiener.localItoIntegral
          (fun s ω' ↦ Real.exp (-ρ * (s : ℝ)) * deriv f (X s ω') *
            (σCtrl s (X s ω') ω' * ϑ s ω')) t ω +
        ∫ s in Set.Ioc 0 t, Real.exp (-ρ * (s : ℝ)) *
          (-ρ * f (X s ω) + deriv f (X s ω) * bCtrl s (X s ω) ω +
            (1 / 2 : ℝ) * deriv (deriv f) (X s ω) *
              (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂nnvolume := by
  let P := stdWienerInfinitePi
  let ℱ := singleWienerFiltration
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  let hm := isStrongGSDESolution_iff.mp hX
  let σX (s : ℝ≥0) (ω : SingleWienerSpace) : ℝ := σCtrl s (X s ω) ω * ϑ s ω
  let bX (s : ℝ≥0) (ω : SingleWienerSpace) : ℝ := bCtrl s (X s ω) ω
  have hσ_loc : LocallyBrownianIntegrable ℱ P σX :=
    (hm.brownianIntegrable_diff ()).locallyBrownianIntegrable
  have hIic_sub_Ioc (t : ℝ≥0) :
      nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
    refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
    · have hdiff : Set.Iic t \ Set.Ioc 0 t ⊆ {0} := fun s ⟨hst, hnot⟩ ↦
        le_antisymm (le_of_not_gt fun hpos ↦ hnot ⟨hpos, hst⟩) zero_le
      have hsing : nnvolume {(0 : ℝ≥0)} = 0 := by
        rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
          Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
      exact measure_mono_null hdiff hsing
    · have hempty : Set.Ioc (0 : ℝ≥0) t \ Set.Iic t = ∅ :=
        Set.eq_empty_of_forall_notMem fun s ⟨hs, hnot⟩ ↦ hnot hs.2
      rw [hempty, measure_empty]
  have hIoc_eq_Iic (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
      ∫ s in Set.Iic t, g s ∂nnvolume = ∫ s in Set.Ioc 0 t, g s ∂nnvolume := by
    rw [hIic_sub_Ioc]
  have hb_int (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Set.Iic T) nnvolume := by
    filter_upwards [ae_continuous_drift_integral hm.brownianIntegrable_drift] with ω hω
    rw [IntegrableOn, hIic_sub_Ioc]; exact hω.2 T
  have hX_semimart : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + hW.localItoIntegral σX t ω + ∫ s in Set.Iic t, bX s ω ∂nnvolume := by
    have hloc_eq := hW.localItoIntegral_eq_itoIntegral_indist ae_continuous_gluedWiener
      (hm.brownianIntegrable_diff ())
    filter_upwards [hX.ae_forall_eq, hm.zero_ae_eq ae_continuous_unit_gluedWiener, hloc_eq]
      with ω hω h0 hloc t
    rw [h0, hloc t, hIoc_eq_Iic]
    exact (hω t).trans (by ring)
  have hito_f := hW.ito_formula_contDiff_all_time ae_continuous_gluedWiener hf
    (fun t ↦ (hm.isStronglyPredictable_X.stronglyAdapted t).measurable) hm.ae_continuous_X
    hσ_loc hb_int hX_semimart
  let G (s : ℝ≥0) (ω : SingleWienerSpace) : ℝ := deriv f (X s ω) * σX s ω
  let D (s : ℝ≥0) (ω : SingleWienerSpace) : ℝ :=
    deriv f (X s ω) * bX s ω + (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * (σX s ω) ^ 2
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc : LocallyBrownianIntegrable ℱ P G := by
    have h1 := locallyBrownianIntegrable_deriv_comp_mul hf
      (fun t ↦ (hm.isStronglyPredictable_X.stronglyAdapted t).measurable) hm.ae_continuous_X hσ_loc
    have hG_pred : IsStronglyPredictable ℱ G :=
      (hdf_cont.comp_stronglyMeasurable hm.isStronglyPredictable_X).mul
        (hm.brownianIntegrable_diff ()).isStronglyPredictable
    exact h1.congr hG_pred (hm.ae_continuous_X.mono fun ω hc _ ↦ .of_forall fun s ↦ by
      simp only [G, predictableLeftSample_eq_of_continuous hc s])
  have hG_congr : hW.localItoIntegral (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σX s ω')
      ≡ᵐ[P] hW.localItoIntegral G :=
    hW.localItoIntegral_congr_indist ae_continuous_gluedWiener
      (locallyBrownianIntegrable_deriv_comp_mul hf
        (fun t ↦ (hm.isStronglyPredictable_X.stronglyAdapted t).measurable)
        hm.ae_continuous_X hσ_loc)
      hG_loc.isStronglyPredictable fun _ ↦ hm.ae_continuous_X.mono fun _ hc ↦ .of_forall fun s ↦ by
        simp only [G, predictableLeftSample_eq_of_continuous hc s]
  let E (s : ℝ≥0) : ℝ := Real.exp (-ρ * (s : ℝ))
  have hE_cont : Continuous E := continuous_exp_neg_mul_nnreal ρ
  have hE_pred : IsStronglyPredictable ℱ (fun s (_ : SingleWienerSpace) ↦ E s) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hE_cont)
  have hEG_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ E s * G s ω) :=
    hG_loc.mul_continuous_predictable hE_pred (.of_forall fun _ ↦ hE_cont)
  let w (s : ℝ≥0) : ℝ := -ρ * E s
  have hw_cont : Continuous w := continuous_const.mul hE_cont
  have hd_int_Ioc (U : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ D s ω) (Set.Ioc 0 U) nnvolume := by
    filter_upwards [hm.ae_continuous_X, ae_continuous_drift_integral hm.brownianIntegrable_drift,
      hσ_loc.ae_integrableOn_sq] with ω hcX hd hσsq
    have hb_tm : Integrable (fun s ↦ bX s ω) (timeMeasure U) := by
      rw [timeMeasure_eq_nnvolume_restrict]; exact hd.2 U
    have hσ_tm : Integrable (fun s ↦ (σX s ω) ^ 2) (timeMeasure U) := by
      rw [timeMeasure_eq_nnvolume_restrict]; exact hσsq U
    have hc1 : Continuous (fun s : ℝ≥0 ↦ deriv f (X s ω)) := hdf_cont.comp hcX
    have hc2 : Continuous (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * deriv (deriv f) (X s ω)) :=
      continuous_const.mul (hddf_cont.comp hcX)
    have hsum := (integrable_continuous_mul_timeMeasure hc1 hb_tm).add
      (integrable_continuous_mul_timeMeasure hc2 hσ_tm)
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, D, Pi.add_def] using hsum
  have hpoint (t : ℝ≥0) : ∀ᵐ ω ∂P,
      E t * f (X t ω) - f x =
        hW.localItoIntegral (fun s ω' ↦ E s * G s ω') t ω +
        ∫ s in Set.Ioc 0 t, E s * (-ρ * f (X s ω) + D s ω) ∂nnvolume := by
    obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hG_loc.exists_isLocalizingSequence_brownianIntegrable
    let Gn (n : ℕ) (s : ℝ≥0) (ω : SingleWienerSpace) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ τ n ω then G s ω else 0
    have hon_n (n : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ n ω →
        E t * f (X t ω) - f x =
          hW.localItoIntegral (fun s ω' ↦ E s * G s ω') t ω +
          ∫ s in Set.Ioc 0 t, E s * (-ρ * f (X s ω) + D s ω) ∂nnvolume := by
      have hfub_n := integral_neg_mul_exp_itoIntegral_ae_eq ρ t (hτ_bi n)
      have hstop_G := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        ae_continuous_gluedWiener hG_loc (hτ_loc.isStoppingTime n) (hτ_bi n)
      have hEGn_eq : (fun (s : ℝ≥0) ω ↦ Real.exp (-ρ * (s : ℝ)) * Gn n s ω) =
          fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then E s * G s ω else 0 := by
        ext s ω; dsimp only [Gn, E]; split_ifs <;> simp
      have hEG_bi : BrownianIntegrable ℱ P
          (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then E s * G s ω else 0) := by
        rw [← hEGn_eq]
        exact brownianIntegrable_exp_neg_mul ρ (hτ_bi n)
      have hstop_EG := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        ae_continuous_gluedWiener hEG_loc (hτ_loc.isStoppingTime n) hEG_bi
      have hLG_cont := hW.ae_continuous_localItoIntegral ae_continuous_gluedWiener hG_loc
      filter_upwards [hito_f, hG_congr, hm.zero_ae_eq ae_continuous_unit_gluedWiener,
        hLG_cont, hd_int_Ioc t, hstop_G, hstop_EG, hfub_n]
        with ω hito hGc hX0 hLGc hdω hstG hstEG hfubω htτ
      let LG (s : ℝ≥0) : ℝ := hW.localItoIntegral G s ω
      let AD (s : ℝ≥0) : ℝ := ∫ u in Set.Ioc 0 s, D u ω ∂nnvolume
      have hfX_eq (s : ℝ≥0) (_ : s ≤ t) : f (X s ω) = f x + LG s + AD s := by
        have h1 := hito s
        have hG1 := hGc s
        rw [hX0] at h1
        dsimp only [LG, AD, G, D]
        rw [← hIoc_eq_Iic, ← hG1]
        linarith
      have hLG_eq (s : ℝ≥0) (hs : s ≤ t) : LG s = hW.itoIntegral (Gn n) s ω := by
        have h1 := hstG s
        rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htτ.le)] at h1
      have hEG_t : hW.localItoIntegral (fun s ω' ↦ E s * G s ω') t ω =
          hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ Real.exp (-ρ * (s : ℝ)) * Gn n s ω') t ω := by
        have h1 := hstEG t
        rw [stoppedProcess_eq_of_le htτ.le, ← hEGn_eq] at h1
        exact h1
      have hfub_LG : ∫ s in Set.Ioc 0 t, w s * LG s ∂nnvolume =
          E t * LG t - hW.localItoIntegral (fun s ω' ↦ E s * G s ω') t ω := by
        have heq_LG : ∫ s in Set.Ioc 0 t, w s * LG s ∂nnvolume =
            ∫ s in Set.Ioc 0 t, (-ρ * Real.exp (-ρ * (s : ℝ))) *
              hW.itoIntegral (Gn n) s ω ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hLG_eq s hs.2]
        have hfubω' : ∫ s in Set.Ioc 0 t, (-ρ * Real.exp (-ρ * (s : ℝ))) *
            hW.itoIntegral (Gn n) s ω ∂nnvolume =
            Real.exp (-ρ * (t : ℝ)) * hW.itoIntegral (Gn n) t ω -
              hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ Real.exp (-ρ * (s : ℝ)) * Gn n s ω') t ω := hfubω
        rw [heq_LG, hfubω', ← hLG_eq t le_rfl, ← hEG_t]
      obtain ⟨hwAD_io, hdet_AD⟩ := deterministic_exp_ibp ρ t hdω
      have hw_int : Integrable w (timeMeasure t) := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hD_int : Integrable (fun s ↦ D s ω) (timeMeasure t) := by
        rw [timeMeasure_eq_nnvolume_restrict]; exact hdω
      have hint1 : Integrable (fun s ↦ w s * AD s) (timeMeasure t) := by
        rw [timeMeasure_eq_nnvolume_restrict]; exact hwAD_io
      have hfx_eval : ∫ s in Set.Ioc 0 t, w s * f x ∂nnvolume = (E t - 1) * f x := by
        rw [integral_mul_const]
        simpa [E, w] using
          congrArg (· * f x) (setIntegral_Ioc_neg_mul_exp_nnvolume ρ (u := 0) (t := t) zero_le)
      have hwfx_int : Integrable (fun s ↦ w s * f x) (timeMeasure t) := hw_int.mul_const (f x)
      have hwLG_int : Integrable (fun s ↦ w s * LG s) (timeMeasure t) := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact (hw_cont.mul hLGc).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hED_int : Integrable (fun s ↦ E s * D s ω) (timeMeasure t) :=
        integrable_exp_neg_mul_timeMeasure ρ hD_int
      have hsum_rhs : ∫ s in Set.Ioc 0 t, E s * (-ρ * f (X s ω) + D s ω) ∂nnvolume =
          (∫ s in Set.Ioc 0 t, w s * f x ∂nnvolume) +
          (∫ s in Set.Ioc 0 t, w s * LG s ∂nnvolume) +
          (∫ s in Set.Ioc 0 t, (w s * AD s + E s * D s ω) ∂nnvolume) := by
        have hae_mem : ∀ᵐ s ∂(timeMeasure t), s ∈ Set.Ioc 0 t := by
          rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
        have ha1 := integral_add (hwfx_int.add hwLG_int) (hint1.add hED_int)
        have ha2 := integral_add hwfx_int hwLG_int
        dsimp only [Pi.add_apply] at ha1 ha2
        rw [← timeMeasure_eq_nnvolume_restrict, ← ha2, ← ha1]
        refine integral_congr_ae (hae_mem.mono fun s hs ↦ ?_)
        dsimp only
        rw [hfX_eq s hs.2]
        dsimp only [w]
        ring
      have hdet_AD' : E t * AD t =
          ∫ s in Set.Ioc 0 t, (w s * AD s + E s * D s ω) ∂nnvolume := hdet_AD
      rw [hsum_rhs, hfx_eval, hfub_LG, ← hdet_AD', hfX_eq t le_rfl]
      ring
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_n] with ω htop hn
    obtain ⟨n, hn'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    exact hn n hn'
  have hLHS_cont (T : ℝ≥0) : ∀ᵐ ω ∂P,
      ContinuousOn (fun t : ℝ≥0 ↦ Real.exp (-ρ * (t : ℝ)) * f (X t ω) - f x) (Set.Icc 0 T) :=
    hm.ae_continuous_X.mono fun _ hc ↦
      ((hE_cont.mul (hf.continuous.comp hc)).sub continuous_const).continuousOn
  have hRHS_cont (T : ℝ≥0) : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦
      hW.localItoIntegral (fun s ω' ↦ E s * G s ω') t ω +
        ∫ s in Set.Ioc 0 t, Real.exp (-ρ * (s : ℝ)) * (-ρ * f (X s ω) + D s ω) ∂nnvolume)
      (Set.Icc 0 T) := by
    have hd_all : ∀ᵐ ω ∂P, ∀ U : ℝ≥0,
        IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * (-ρ * f (X s ω) + D s ω))
          (Set.Ioc 0 U) nnvolume := by
      have hnat (k : ℕ) : ∀ᵐ ω ∂P,
          IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * (-ρ * f (X s ω) + D s ω))
            (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
        filter_upwards [hm.ae_continuous_X, hd_int_Ioc (k : ℝ≥0)] with ω hcX hD_int
        have hE_f : IntegrableOn (fun s ↦ -ρ * f (X s ω)) (Set.Ioc 0 (k : ℝ≥0)) nnvolume :=
          (continuous_const.mul (hf.continuous.comp hcX)).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hsum_tm : Integrable (fun s : ℝ≥0 ↦ -ρ * f (X s ω) + D s ω)
            (timeMeasure (k : ℝ≥0)) := by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact hE_f.add hD_int
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict] using
          integrable_exp_neg_mul_timeMeasure ρ hsum_tm
      filter_upwards [ae_all_iff.mpr hnat] with ω hω U
      obtain ⟨k, hk⟩ := exists_nat_ge U
      exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)
    filter_upwards [hW.ae_continuous_localItoIntegral ae_continuous_gluedWiener hEG_loc,
      hd_all] with ω hcI hdω
    exact hcI.continuousOn.add (continuous_integral_Ioc_of_forall_integrable hdω).continuousOn
  have hmul_fun : (fun (s : ℝ≥0) ω' ↦ E s * G s ω') =
      fun (s : ℝ≥0) ω' ↦ Real.exp (-ρ * (s : ℝ)) * deriv f (X s ω') *
        (σCtrl s (X s ω') ω' * ϑ s ω') := by
    ext s ω'; simp only [E, G, σX, mul_assoc]
  have hT (T : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (T : ℝ≥0),
      Real.exp (-ρ * (t : ℝ)) * f (X t ω) - f x =
        hW.localItoIntegral (fun s ω' ↦ Real.exp (-ρ * (s : ℝ)) * deriv f (X s ω') *
          (σCtrl s (X s ω') ω' * ϑ s ω')) t ω +
        ∫ s in Set.Ioc 0 t, Real.exp (-ρ * (s : ℝ)) *
          (-ρ * f (X s ω) + deriv f (X s ω) * bCtrl s (X s ω) ω +
            (1 / 2 : ℝ) * deriv (deriv f) (X s ω) *
              (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂nnvolume := by
    have hbd := ae_forall_Iic_of_rat_and_T (hLHS_cont (T : ℝ≥0)) (hRHS_cont (T : ℝ≥0))
      (hpoint (T : ℝ≥0)) (hpoint 0) fun q hq ↦ hpoint ⟨q, hq.1⟩
    filter_upwards [hbd] with ω hω t ht
    simpa only [hmul_fun, D, bX, σX, add_assoc] using hω t ht
  filter_upwards [ae_all_iff.mpr hT] with ω hω t
  obtain ⟨T, hle⟩ := exists_nat_ge (t : ℝ)
  exact hω T t (NNReal.coe_le_coe.mp hle)

private lemma integral_exp_neg_mul_sq_generator_step {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) (γ : ℝ) {α β : ℝ}
    (hgen : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
      2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-γ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2)
      ((timeMeasure T).prod stdWienerInfinitePi) ∧
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
      stdWienerInfinitePi ∧
    ∫ ω, Real.exp (-γ * (T : ℝ)) * (X T ω) ^ 2 ∂stdWienerInfinitePi ≤
      x ^ 2 +
        (α - γ) * (∫ ω, (∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
          ∂stdWienerInfinitePi) +
        ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * β ∂nnvolume := by
  let hm := isStrongGSDESolution_iff.mp hX
  have hX_tm := (hm.brownianIntegrable ae_continuous_unit_gluedWiener).memLp_timeMeasure T
  have ha_tm := hm.brownianIntegrable_drift.memLp_timeMeasure T
  have hb_tm := (hm.brownianIntegrable_diff ()).memLp_timeMeasure T
  let μ := (timeMeasure T).prod stdWienerInfinitePi
  have hsq : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (X p.1 p.2) ^ 2) μ :=
    hX_tm.integrable_sq
  have hXa : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2 * bCtrl p.1 (X p.1 p.2) p.2) μ :=
    hX_tm.integrable_mul ha_tm
  have hbb : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2) μ :=
    hb_tm.integrable_sq
  have hF_prod : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-γ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2) μ :=
    integrable_exp_neg_mul_prod γ hsq
  have hF_omega : Integrable
      (fun ω ↦ ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
      stdWienerInfinitePi := by
    simpa only [← timeMeasure_eq_nnvolume_restrict] using hF_prod.integral_prod_right
  refine ⟨hF_prod, hF_omega, ?_⟩
  have hid := hX.integral_exp_neg_mul_quad_eq γ 2 0 0 T
  simp only [one_div, mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul,
    zero_mul, add_zero] at hid
  have hL1 : Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) *
      (∫ ω, (-γ * (X s ω) ^ 2 + 2 * (X s ω * bCtrl s (X s ω) ω) +
        (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi)) (timeMeasure T) := by
    have hbase : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        -γ * (X p.1 p.2) ^ 2 + 2 * (X p.1 p.2 * bCtrl p.1 (X p.1 p.2) p.2) +
          (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2) μ :=
      ((hsq.const_mul (-γ)).add (hXa.const_mul 2)).add hbb
    simpa only [integral_const_mul] using (integrable_exp_neg_mul_prod γ hbase).integral_prod_left
  have hF_left : Integrable (fun s : ℝ≥0 ↦
      Real.exp (-γ * (s : ℝ)) * ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi) (timeMeasure T) := by
    simpa only [integral_const_mul] using hF_prod.integral_prod_left
  have hR1 := hF_left.const_mul (α - γ)
  have hR2 : Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * β) (timeMeasure T) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ((continuous_exp_neg_mul_nnreal γ).mul
      continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hle_int : ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) *
      (∫ ω, (-γ * (X s ω) ^ 2 + 2 * (X s ω * bCtrl s (X s ω) ω) +
        (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi) ∂nnvolume ≤
      (α - γ) * (∫ ω, (∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi) +
        ∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * β ∂nnvolume := by
    have hmono : ∫ s, Real.exp (-γ * (s : ℝ)) *
        (∫ ω, (-γ * (X s ω) ^ 2 + 2 * (X s ω * bCtrl s (X s ω) ω) +
          (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi) ∂(timeMeasure T) ≤
        ∫ s, ((α - γ) * (Real.exp (-γ * (s : ℝ)) *
          ∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi) +
          Real.exp (-γ * (s : ℝ)) * β) ∂(timeMeasure T) := by
      refine integral_mono_ae hL1 (hR1.add hR2) ?_
      filter_upwards [hsq.prod_right_ae, hXa.prod_right_ae, hbb.prod_right_ae]
        with s hs1 hs2 hs3
      have hcombL := ((hs1.const_mul (-γ)).add (hs2.const_mul 2)).add hs3
      have hcombR := (hs1.const_mul (α - γ)).add (integrable_const β)
      have hstep : ∫ ω, (-γ * (X s ω) ^ 2 + 2 * (X s ω * bCtrl s (X s ω) ω) +
          (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi ≤
          (α - γ) * (∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi) + β := by
        calc ∫ ω, (-γ * (X s ω) ^ 2 + 2 * (X s ω * bCtrl s (X s ω) ω) +
              (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi
            ≤ ∫ ω, ((α - γ) * (X s ω) ^ 2 + β) ∂stdWienerInfinitePi := by
              refine integral_mono hcombL hcombR fun ω ↦ ?_
              have hϑ2 : (ϑ s ω) ^ 2 ≤ σHigh ^ 2 := (hϑ.sq_mem_Icc h₀ s ω).2
              have hmul : (σCtrl s (X s ω) ω * ϑ s ω) ^ 2 ≤
                  (σCtrl s (X s ω) ω) ^ 2 * σHigh ^ 2 := by
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left hϑ2 (sq_nonneg _)
              linarith [hgen s (X s ω) ω]
          _ = (α - γ) * (∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi) + β := by
              rw [integral_add (hs1.const_mul (α - γ)) (integrable_const β), integral_const_mul]
              simp
      have hm := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-γ * (s : ℝ))).le
      linarith
    rw [integral_add hR1 hR2, integral_const_mul] at hmono
    have hfub : ∫ s, Real.exp (-γ * (s : ℝ)) * (∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi)
        ∂(timeMeasure T) =
        ∫ ω, (∫ s in Set.Ioc 0 T, Real.exp (-γ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
          ∂stdWienerInfinitePi := by
      have h1 : ∫ s, Real.exp (-γ * (s : ℝ)) * (∫ ω, (X s ω) ^ 2 ∂stdWienerInfinitePi)
          ∂(timeMeasure T) = ∫ p, Real.exp (-γ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2 ∂μ := by
        rw [integral_prod _ hF_prod]
        simp_rw [integral_const_mul]
      rw [h1, integral_prod_symm _ hF_prod, timeMeasure_eq_nnvolume_restrict]
    rw [hfub] at hmono
    simpa only [timeMeasure_eq_nnvolume_restrict] using hmono
  linarith [hid, hle_int]

/-- Second-moment Grönwall inequality for any strong solution `X` of a 1D $G$-SDE under an
admissible volatility scenario `ϑ` in `[σLow, σHigh]` (`0 ≤ σLow`) with general growth rate
`α : ℝ`: if `2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β` for all
`s, y, ω`, then for every `T : ℝ≥0`,
$$\mathbb{E}[X_T^2] \le e^{\alpha T} x^2 + \beta \int_0^T e^{\alpha(T - s)}\,ds.$$ -/
theorem IsStrongGSDESolution.integral_sq_le_exp_gronwall {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) {α β : ℝ}
    (hgen : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
      2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) (T : ℝ≥0) :
    ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi ≤
      Real.exp (α * (T : ℝ)) * x ^ 2 +
        β * ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (α * ((T : ℝ) - s)) := by
  have hstep := (integral_exp_neg_mul_sq_generator_step h₀ hϑ hX α hgen T).2.2
  simp only [sub_self, zero_mul, add_zero] at hstep
  rw [integral_const_mul] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (α * (T : ℝ))).le
  have hexp_inv : Real.exp (α * (T : ℝ)) *
      (Real.exp (-α * (T : ℝ)) * ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi) =
      ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi := by
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : α * (T : ℝ) + -α * (T : ℝ) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have hcoe : ∫ s in Set.Ioc 0 T, Real.exp (-α * (s : ℝ)) * β ∂nnvolume =
      β * ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) := by
    rw [integral_mul_const, mul_comm, intervalIntegral.integral_of_le T.coe_nonneg, ← hpre,
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
        (fun s : ℝ ↦ Real.exp (-α * s)) (Set.Ioc (0 : ℝ) (T : ℝ)),
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun s (hs : s ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hs.1.le]
  have hshift : Real.exp (α * (T : ℝ)) * (β * ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s)) =
      β * ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (α * ((T : ℝ) - s)) := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 2 with s
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp_inv, mul_add, hcoe, hshift] at hmul
  exact hmul

/-- Closed-form second-moment Grönwall bound for any strong $G$-SDE solution when `α ≠ 0`
(valid for both `α > 0` and `α < 0`). -/
theorem IsStrongGSDESolution.integral_sq_le_exp_div_gronwall {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) {α β : ℝ} (hα : α ≠ 0)
    (hgen : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
      2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) (T : ℝ≥0) :
    ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi ≤
      Real.exp (α * (T : ℝ)) * x ^ 2 + (β / α) * (Real.exp (α * (T : ℝ)) - 1) := by
  have h := hX.integral_sq_le_exp_gronwall h₀ hϑ hgen T
  have heval : ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (α * ((T : ℝ) - s)) =
      (Real.exp (α * (T : ℝ)) - 1) / α := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (T : ℝ),
        HasDerivAt (fun u : ℝ ↦ -(Real.exp (α * ((T : ℝ) - u)) / α))
          (Real.exp (α * ((T : ℝ) - s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ α * ((T : ℝ) - u)) (-α) s := by
        simpa using ((hasDerivAt_const s (T : ℝ)).sub (hasDerivAt_id s)).const_mul α
      have h2 := ((h1.exp).div_const α).neg
      convert h2 using 1
      field_simp [hα]
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (α * ((T : ℝ) - s))) volume 0 (T : ℝ) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    ring
  rw [heval] at h
  linarith [show β * ((Real.exp (α * (T : ℝ)) - 1) / α) =
    (β / α) * (Real.exp (α * (T : ℝ)) - 1) by ring]

/-- Credal upper-expectation second-moment Grönwall inequality for general growth rate `α : ℝ`. -/
theorem gUpperExp_sq_le_exp_gronwall {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) {x : ℝ}
    {bCtrl σCtrl : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    {α β : ℝ}
    (hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β)
    (T : ℝ≥0) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2) ≤
      Real.exp (α * (T : ℝ)) * x ^ 2 +
        β * ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (α * ((T : ℝ) - s)) :=
  gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
    (hX ϑ hϑ).integral_sq_le_exp_gronwall h₀ hϑ (hgen ϑ hϑ) T

/-- Credal upper-expectation closed-form second-moment Grönwall bound for all `α ≠ 0`
(including `α < 0`). -/
theorem gUpperExp_sq_le_exp_div_gronwall {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh)
    {x : ℝ} {bCtrl σCtrl : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    {α β : ℝ} (hα : α ≠ 0)
    (hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β)
    (T : ℝ≥0) :
    gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2) ≤
      Real.exp (α * (T : ℝ)) * x ^ 2 + (β / α) * (Real.exp (α * (T : ℝ)) - 1) :=
  gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
    (hX ϑ hϑ).integral_sq_le_exp_div_gronwall h₀ hϑ hα (hgen ϑ hϑ) T

private lemma tendsto_exp_neg_mul_zero_of_exp_div_le {M : ℝ≥0 → ℝ} {ρ α' β x : ℝ}
    (hρα' : α' < ρ) (hρ : 0 < ρ)
    (hlo : ∀ T : ℝ≥0, 0 ≤ M T)
    (hhi : ∀ T : ℝ≥0, M T ≤ Real.exp (α' * (T : ℝ)) * x ^ 2 +
      (β / α') * (Real.exp (α' * (T : ℝ)) - 1)) :
    Tendsto (fun T : ℝ≥0 ↦ Real.exp (-ρ * (T : ℝ)) * M T) atTop (𝓝 0) := by
  have hlo' (T : ℝ≥0) : 0 ≤ Real.exp (-ρ * (T : ℝ)) * M T :=
    mul_nonneg (Real.exp_pos _).le (hlo T)
  have hhi' (T : ℝ≥0) : Real.exp (-ρ * (T : ℝ)) * M T ≤
      Real.exp (-(ρ - α') * (T : ℝ)) * (x ^ 2 + β / α') -
        (β / α') * Real.exp (-ρ * (T : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left (hhi T) (Real.exp_pos (-ρ * (T : ℝ))).le
    have he1 : Real.exp (-ρ * (T : ℝ)) * Real.exp (α' * (T : ℝ)) =
        Real.exp (-(ρ - α') * (T : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hid : Real.exp (-ρ * (T : ℝ)) *
        (Real.exp (α' * (T : ℝ)) * x ^ 2 + (β / α') * (Real.exp (α' * (T : ℝ)) - 1)) =
        Real.exp (-(ρ - α') * (T : ℝ)) * (x ^ 2 + β / α') -
          (β / α') * Real.exp (-ρ * (T : ℝ)) := by
      calc Real.exp (-ρ * (T : ℝ)) *
            (Real.exp (α' * (T : ℝ)) * x ^ 2 + (β / α') * (Real.exp (α' * (T : ℝ)) - 1))
          = (Real.exp (-ρ * (T : ℝ)) * Real.exp (α' * (T : ℝ))) * (x ^ 2 + β / α') -
              (β / α') * Real.exp (-ρ * (T : ℝ)) := by ring
        _ = _ := by rw [he1]
    linarith
  have hcoe_top : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlim1 : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-(ρ - α') * (T : ℝ)) * (x ^ 2 + β / α'))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ≥0 ↦ -(ρ - α') * (T : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hcoe_top
    simpa using (Real.tendsto_exp_atBot.comp ht).mul_const (x ^ 2 + β / α')
  have hlim2 : Tendsto (fun T : ℝ≥0 ↦ (β / α') * Real.exp (-ρ * (T : ℝ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ≥0 ↦ -ρ * (T : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hcoe_top
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (β / α')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim1.sub hlim2) hlo' hhi'

private lemma exists_ne_zero_between {α ρ : ℝ} (hρα : α < ρ) (hρ : 0 < ρ) :
    ∃ α' : ℝ, α' ≠ 0 ∧ α ≤ α' ∧ α' < ρ :=
  ⟨if α = 0 then ρ / 2 else α,
    by split_ifs with h0; exacts [by positivity, h0],
    by split_ifs; exacts [by linarith, le_rfl],
    by split_ifs; exacts [by linarith, hρα]⟩

/-- Asymptotic transversality $\lim_{T \to \infty} e^{-\rho T} \mathbb{E}[X_T^2] = 0$ for any
single admissible scenario strong solution whenever `α < ρ` and `0 < ρ` (for all `α : ℝ`). -/
theorem IsStrongGSDESolution.tendsto_exp_neg_mul_integral_sq_zero {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) {ρ α β : ℝ} (hρα : α < ρ) (hρ : 0 < ρ)
    (hgen : ∀ s y ω, 2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) :
    Tendsto (fun T : ℝ≥0 ↦ Real.exp (-ρ * (T : ℝ)) * ∫ ω, (X T ω) ^ 2 ∂stdWienerInfinitePi)
      atTop (𝓝 0) := by
  obtain ⟨α', hα'_ne, hα_le, hα'_lt⟩ := exists_ne_zero_between hρα hρ
  refine tendsto_exp_neg_mul_zero_of_exp_div_le (β := β) hα'_lt hρ
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun T ↦ hX.integral_sq_le_exp_div_gronwall h₀ hϑ hα'_ne (fun s y ω ↦ ?_) T)
  linarith [hgen s y ω, mul_le_mul_of_nonneg_right hα_le (sq_nonneg y)]

/-- Exponential decay $\lim_{T \to \infty} e^{-\rho T} \hat{\mathbb{E}}[X_T^2] = 0$ of the credal
upper second moment whenever `α < ρ` and `0 < ρ` (valid for all `α : ℝ`, including `α = 0`). -/
theorem tendsto_exp_neg_mul_gUpperExp_sq_zero {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh)
    {x : ℝ} {bCtrl σCtrl : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    {ρ α β : ℝ} (hρα : α < ρ) (hρ : 0 < ρ)
    (hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) :
    Tendsto (fun T : ℝ≥0 ↦ Real.exp (-ρ * (T : ℝ)) *
      gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨α', hα'_ne, hα_le, hα'_lt⟩ := exists_ne_zero_between hρα hρ
  have hgen' (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ) (ω) :
      2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α' * y ^ 2 + β := by
    linarith [hgen ϑ hϑ s y ω, mul_le_mul_of_nonneg_right hα_le (sq_nonneg y)]
  refine tendsto_exp_neg_mul_zero_of_exp_div_le hα'_lt hρ (fun T ↦ ?_)
    (fun T ↦ gUpperExp_sq_le_exp_div_gronwall h₀ hσ hX hα'_ne hgen' T)
  obtain ⟨ϑ₀, hϑ₀⟩ := nonempty_admissibleVolatility hσ
  have hbdd : BddAbove ((fun ϑ ↦ ∫ ω, (X ϑ T ω) ^ 2 ∂stdWienerInfinitePi) ''
      {ϑ | IsAdmissibleVolatility σLow σHigh ϑ}) :=
    ⟨Real.exp (α' * (T : ℝ)) * x ^ 2 + (β / α') * (Real.exp (α' * (T : ℝ)) - 1), by
      rintro _ ⟨ϑ, hϑ, rfl⟩
      exact (hX ϑ hϑ).integral_sq_le_exp_div_gronwall h₀ hϑ hα'_ne (hgen' ϑ hϑ) T⟩
  exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (le_gUpperExp_of_isAdmissibleVolatility hϑ₀ hbdd)

/-- Finite-horizon discounted square-integrability and uniform time-integral Grönwall bound on
`Set.Ioc 0 T` for any strong $G$-SDE solution whenever `α < ρ` and `0 < ρ` (valid for all
`α : ℝ`, including `α = 0`). -/
theorem IsStrongGSDESolution.integral_exp_neg_mul_sq_Ioc_le
    {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    {ρ α β : ℝ} (hρα : α < ρ) (hρ : 0 < ρ)
    (hgen : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
      2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2)
      ((timeMeasure T).prod stdWienerInfinitePi) ∧
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
      stdWienerInfinitePi ∧
    ∫ ω, (∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
      ∂stdWienerInfinitePi ≤ x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)) := by
  have hgen_max : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
      2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + max 0 β :=
    fun s y ω ↦ by linarith [hgen s y ω, le_max_right 0 β]
  obtain ⟨hF_prod, hF_omega, hstep⟩ :=
    integral_exp_neg_mul_sq_generator_step h₀ hϑ hX ρ hgen_max T
  refine ⟨hF_prod, hF_omega, ?_⟩
  have hexp_int : ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * max 0 β ∂nnvolume =
      max 0 β * ((1 - Real.exp (-ρ * (T : ℝ))) / ρ) := by
    rw [integral_mul_const]
    have hrew : (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ))) =
        fun s : ℝ≥0 ↦ (-1 / ρ) * (-ρ * Real.exp (-ρ * (s : ℝ))) := by
      ext s; field_simp [hρ.ne']
    rw [hrew, integral_const_mul,
      setIntegral_Ioc_neg_mul_exp_nnvolume ρ (u := 0) (t := T) zero_le]
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero]
    field_simp [hρ.ne']
    ring
  have hT_nonneg : 0 ≤ ∫ ω, Real.exp (-ρ * (T : ℝ)) * (X T ω) ^ 2 ∂stdWienerInfinitePi :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hmax_le : max 0 β * ((1 - Real.exp (-ρ * (T : ℝ))) / ρ) ≤ max 0 β / ρ := by
    have h1 : (1 - Real.exp (-ρ * (T : ℝ))) / ρ ≤ 1 / ρ :=
      div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hρ.le
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h1 (le_max_left 0 β)
  have hineq :
      (∫ ω, (∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi) * (ρ - α) ≤ x ^ 2 + max 0 β / ρ := by
    linarith [hstep, hexp_int, hT_nonneg, hmax_le]
  have hdiv := (le_div_iff₀ (sub_pos.mpr hρα)).mpr hineq
  exact hdiv.trans_eq (by rw [add_div, div_div])

/-- Infinite-horizon discounted square-integrability and Grönwall expectation bound on `ℝ≥0` for
any strong $G$-SDE solution whenever `α < ρ` and `0 < ρ` (valid for all `α : ℝ`, including
`α = 0`). -/
theorem IsStrongGSDESolution.integrable_and_integral_exp_neg_mul_sq_le
    {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow)
    {ϑ : ℝ≥0 → SingleWienerSpace → ℝ} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    {ρ α β : ℝ} (hρα : α < ρ) (hρ : 0 < ρ)
    (hgen : ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
      2 * y * bCtrl s y ω + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) :
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2)
      (nnvolume.prod stdWienerInfinitePi) ∧
    (∀ᵐ ω ∂stdWienerInfinitePi,
      Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) * (X s ω) ^ 2) nnvolume) ∧
    Integrable (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
      stdWienerInfinitePi ∧
    ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X s ω) ^ 2 ∂nnvolume)
      ∂stdWienerInfinitePi ≤ x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)) := by
  have := sigmaFinite_nnvolume
  let P := stdWienerInfinitePi
  let hm := isStrongGSDESolution_iff.mp hX
  let F (p : ℝ≥0 × SingleWienerSpace) : ℝ := Real.exp (-ρ * (p.1 : ℝ)) * (X p.1 p.2) ^ 2
  have hF_nn (p : ℝ≥0 × SingleWienerSpace) : 0 ≤ F p :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hF_meas : Measurable F :=
    ((continuous_exp_neg_mul_nnreal ρ).measurable.comp measurable_fst).mul
      (((hm.isStronglyPredictable_X.mono
        singleWienerFiltration.predictable_le_prod).measurable).pow_const 2)
  let C : ℝ := x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α))
  have hpos : 0 < ρ - α := sub_pos.mpr hρα
  have hC_nn : 0 ≤ C := by positivity
  let g (n : ℕ) (p : ℝ≥0 × SingleWienerSpace) : ℝ≥0∞ :=
    (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ Set.univ).indicator (fun q ↦ ENNReal.ofReal (F q)) p
  have hg_meas (n : ℕ) : Measurable (g n) :=
    hF_meas.ennreal_ofReal.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hg_mono : Monotone g := fun m n hmn p ↦
    Set.indicator_le_indicator_of_subset
      (Set.prod_mono_left (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)))
      (fun _ ↦ zero_le) p
  have hg_lint (n : ℕ) : ∫⁻ p, g n p ∂(nnvolume.prod P) ≤ ENNReal.ofReal C := by
    obtain ⟨hFn_prod, -, hFn_le⟩ :=
      hX.integral_exp_neg_mul_sq_Ioc_le h₀ hϑ hρα hρ hgen (n : ℝ≥0)
    have hprod_eq : (nnvolume.prod P).restrict (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ Set.univ) =
        (timeMeasure (n : ℝ≥0)).prod P := by
      rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_eq_nnvolume_restrict]
    rw [lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), hprod_eq,
      ← ofReal_integral_eq_lintegral_ofReal hFn_prod (Filter.Eventually.of_forall hF_nn)]
    have h1 : ∫ p, F p ∂((timeMeasure (n : ℝ≥0)).prod P) =
        ∫ ω, (∫ s in Set.Ioc 0 (n : ℝ≥0), F (s, ω) ∂nnvolume) ∂P := by
      rw [integral_prod_symm _ hFn_prod, timeMeasure_eq_nnvolume_restrict]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal hFn_le
  have hae_pos : ∀ᵐ p ∂(nnvolume.prod P), 0 < p.1 := by
    have hs : ∀ᵐ s ∂nnvolume, (0 : ℝ≥0) < s := by
      rw [ae_iff]
      have hsub : {s : ℝ≥0 | ¬ (0 : ℝ≥0) < s} = {0} := by ext s; simp
      rw [hsub, nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs
  have hae_iSup : (fun p ↦ ⨆ n, g n p) =ᵐ[nnvolume.prod P] fun p ↦ ENNReal.ofReal (F p) := by
    filter_upwards [hae_pos] with p hp
    refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ p) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge p.1
    have hmem : p ∈ Set.Ioc (0 : ℝ≥0) ((max k 1 : ℕ) : ℝ≥0) ×ˢ Set.univ := by
      refine ⟨⟨hp, hk.trans ?_⟩, trivial⟩
      exact_mod_cast le_max_left k 1
    calc ENNReal.ofReal (F p)
        = g (max k 1) p := (Set.indicator_of_mem hmem (fun q ↦ ENNReal.ofReal (F q))).symm
      _ ≤ ⨆ n, g n p := le_iSup (fun n ↦ g n p) (max k 1)
  have hlint_le : ∫⁻ p, ENNReal.ofReal (F p) ∂(nnvolume.prod P) ≤ ENNReal.ofReal C := by
    rw [← lintegral_congr_ae hae_iSup, lintegral_iSup hg_meas hg_mono]
    exact iSup_le hg_lint
  have hF_int : Integrable F (nnvolume.prod P) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF_nn)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hF_int_le : ∫ p, F p ∂(nnvolume.prod P) ≤ C := by
    have hof := ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall hF_nn)
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp (hof.trans_le hlint_le)
  refine ⟨hF_int, hF_int.prod_left_ae, hF_int.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hF_int]
  exact hF_int_le

/-- Credal scenario-integrability and uniform upper-expectation bound on `Set.Ioc 0 T` for
discounted quadratic state integrals whenever `α < ρ` and `0 < ρ`. -/
theorem gUpperExp_integral_exp_neg_mul_sq_Ioc_le
    {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) {x : ℝ}
    {bCtrl σCtrl : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    {ρ α β : ℝ} (hρα : α < ρ) (hρ : 0 < ρ)
    (hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β)
    (T : ℝ≥0) :
    IsScenarioIntegrable σLow σHigh
      (fun ϑ ω ↦ ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ∧
    gUpperExp σLow σHigh
      (fun ϑ ω ↦ ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ≤
      x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)) := by
  refine ⟨isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦
    ((hX ϑ hϑ).integral_exp_neg_mul_sq_Ioc_le h₀ hϑ hρα hρ (hgen ϑ hϑ) T).2.1,
    ⟨0, ?_⟩, ⟨x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)), ?_⟩⟩,
    gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
      ((hX ϑ hϑ).integral_exp_neg_mul_sq_Ioc_le h₀ hϑ hρα hρ (hgen ϑ hϑ) T).2.2⟩
  · rintro _ ⟨ϑ, -, rfl⟩
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · rintro _ ⟨ϑ, hϑ, rfl⟩
    exact ((hX ϑ hϑ).integral_exp_neg_mul_sq_Ioc_le h₀ hϑ hρα hρ (hgen ϑ hϑ) T).2.2

/-- Infinite-horizon credal scenario-integrability and upper-expectation bound for
$\int_0^\infty e^{-\rho s} X_s^2\,ds$ whenever `α < ρ` and `0 < ρ` (valid for all `α : ℝ`,
including `α = 0`). -/
theorem isScenarioIntegrable_and_gUpperExp_integral_exp_neg_mul_sq_le
    {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) {x : ℝ}
    {bCtrl σCtrl : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    {ρ α β : ℝ} (hρα : α < ρ) (hρ : 0 < ρ)
    (hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β) :
    IsScenarioIntegrable σLow σHigh
      (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ∧
    gUpperExp σLow σHigh
      (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ≤
      x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)) := by
  refine ⟨isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦
    ((hX ϑ hϑ).integrable_and_integral_exp_neg_mul_sq_le h₀ hϑ hρα hρ (hgen ϑ hϑ)).2.2.1,
    ⟨0, ?_⟩, ⟨x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)), ?_⟩⟩,
    gUpperExp_le_of_forall_le hσ fun ϑ hϑ ↦
      ((hX ϑ hϑ).integrable_and_integral_exp_neg_mul_sq_le h₀ hϑ hρα hρ (hgen ϑ hϑ)).2.2.2⟩
  · rintro _ ⟨ϑ, -, rfl⟩
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · rintro _ ⟨ϑ, hϑ, rfl⟩
    exact ((hX ϑ hϑ).integrable_and_integral_exp_neg_mul_sq_le h₀ hϑ hρα hρ (hgen ϑ hϑ)).2.2.2

/-- Fixed-weight algebraic quadratic generator bound for affine-variance diffusions
$b(y) = A_1 y + A_2$, $\sigma(y)^2 = (B_1 y + B_2)^2 + C_1$. -/
theorem affine_exploratory_generator_le (A₁ A₂ B₁ B₂ C₁ σHigh y : ℝ) :
    2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2 ≤
      (2 * A₁ + σHigh ^ 2 * B₁ ^ 2 + |2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂| / 2) * y ^ 2 +
        (|2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂| / 2 + σHigh ^ 2 * (B₂ ^ 2 + C₁)) := by
  have h1 : (2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂) * y ≤
      |2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂| / 2 * (y ^ 2 + 1) := by
    have habs : (2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂) * y ≤
        |2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂| * |y| :=
      (le_abs_self _).trans (by rw [abs_mul])
    have hy : |y| ≤ (y ^ 2 + 1) / 2 := by
      have h0 : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
      have hexp : (|y| - 1) ^ 2 = y ^ 2 - 2 * |y| + 1 := by
        calc (|y| - 1) ^ 2 = |y| ^ 2 - 2 * |y| + 1 := by ring
          _ = y ^ 2 - 2 * |y| + 1 := by rw [sq_abs]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hy (abs_nonneg (2 * A₂ + 2 * σHigh ^ 2 * B₁ * B₂))
    nlinarith
  nlinarith

/-- Refined $\varepsilon$-Young quadratic generator bound for affine-variance diffusions: for
every `ε > 0`, the leading quadratic coefficient is perturbed by at most `+ ε`. -/
theorem affine_exploratory_generator_le_eps {ε : ℝ} (hε : 0 < ε) (A₁ A₂ B₁ B₂ C₁ σHigh y : ℝ) :
    2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2 ≤
      (2 * A₁ + σHigh ^ 2 * B₁ ^ 2 + ε) * y ^ 2 +
        ((A₂ + σHigh ^ 2 * B₁ * B₂) ^ 2 / ε + σHigh ^ 2 * (B₂ ^ 2 + C₁)) := by
  have h0 : 0 ≤ (ε * y - (A₂ + σHigh ^ 2 * B₁ * B₂)) ^ 2 / ε :=
    div_nonneg (sq_nonneg _) hε.le
  have hid : (ε * y - (A₂ + σHigh ^ 2 * B₁ * B₂)) ^ 2 / ε =
      ε * y ^ 2 - 2 * (A₂ + σHigh ^ 2 * B₁ * B₂) * y +
        (A₂ + σHigh ^ 2 * B₁ * B₂) ^ 2 / ε := by
    field_simp [hε.ne']; ring
  have hexp : 2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2 =
      (2 * A₁ + σHigh ^ 2 * B₁ ^ 2) * y ^ 2 + 2 * (A₂ + σHigh ^ 2 * B₁ * B₂) * y +
        σHigh ^ 2 * (B₂ ^ 2 + C₁) := by
    ring
  linarith

/-- Combined asymptotic transversality and infinite-horizon discounted $L^2$ integrability for
closed-loop affine-variance $G$-SDEs under the strict discount dominance condition
`2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ` and `0 < ρ`, valid for every initial state `x : ℝ`. -/
theorem affine_exploratory_asymptotic_and_integrable
    {σLow σHigh : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (x : ℝ)
    {bCtrl σCtrl : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : (ℝ≥0 → SingleWienerSpace → ℝ) → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    {ρ A₁ A₂ B₁ B₂ C₁ : ℝ} (hρ : 0 < ρ) (hdom : 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ)
    (hcoeff : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤
          2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2) :
    Tendsto (fun T : ℝ≥0 ↦ Real.exp (-ρ * (T : ℝ)) *
      gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) atTop (𝓝 0) ∧
    IsScenarioIntegrable σLow σHigh
      (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ∧
    ∃ C ≥ 0,
      (∀ T : ℝ≥0, gUpperExp σLow σHigh
        (fun ϑ ω ↦ ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ≤ C) ∧
      gUpperExp σLow σHigh
        (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ≤ C := by
  let ε : ℝ := (ρ - (2 * A₁ + σHigh ^ 2 * B₁ ^ 2)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let α : ℝ := 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 + ε
  let β : ℝ := (A₂ + σHigh ^ 2 * B₁ * B₂) ^ 2 / ε + σHigh ^ 2 * (B₂ ^ 2 + C₁)
  have hρα : α < ρ := by dsimp only [α, ε]; linarith
  have hpos : 0 < ρ - α := sub_pos.mpr hρα
  have hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β :=
    fun ϑ hϑ s y ω ↦
      (hcoeff ϑ hϑ s y ω).trans (affine_exploratory_generator_le_eps hε A₁ A₂ B₁ B₂ C₁ σHigh y)
  have hlim := tendsto_exp_neg_mul_gUpperExp_sq_zero h₀ hσ hX hρα hρ hgen
  obtain ⟨hsi, hinf_le⟩ :=
    isScenarioIntegrable_and_gUpperExp_integral_exp_neg_mul_sq_le h₀ hσ hX hρα hρ hgen
  let C : ℝ := x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α))
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨hlim, hsi, C, hC_nn, fun T ↦ ?_, hinf_le⟩
  exact (gUpperExp_integral_exp_neg_mul_sq_Ioc_le h₀ hσ hX hρα hρ hgen T).2

end DiscountedGIto

end Papers.arxiv_2506_13207

end
end
