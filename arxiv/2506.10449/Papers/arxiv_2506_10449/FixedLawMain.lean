module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449v1, https://arxiv.org/abs/2506.10449v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import Papers.arxiv_2506_10449.StochasticOrder

import Papers.arxiv_2506_10449.FixedLawAsymptotics
import Papers.arxiv_2506_10449.SampleSplitting
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.PitmanEfficiency
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# End-to-End Fixed-Law Sample-Splitting Theorem 1, Corollary 1, and Joint Witness

This module wires the sample-splitting weak law (`sampleSplit_psi_moments_tendstoInProb` from
`SampleSplitting.lean`) directly into the fixed-law asymptotic results of `FixedLawAsymptotics.lean`
so that **Theorem 1** (lines 212–221) and **Corollary 1** (lines 230–237) of Ezequiel Smucler,
Ludovico Lanni, and David Masip, *"A note on the properties of the confidence set for the local
average treatment effect obtained by inverting the score test"* (`arXiv:2506.10449`) are stated
solely in terms of the paper's fixed-law sample-splitting and Hájek–Le Cam assumptions, without
external empirical-moment or integrability side hypotheses:

* `theorem1_scoreConfSet_asymptotic_wald_equiv`: end-to-end **Theorem 1** under Equations (2)–(6)
  with almost-sure overlap bounds.
* `corollary1_diam_scoreConfSet_lt_wald`: end-to-end **Corollary 1** combining Theorem 1
  assumptions with a coupled LAN parametric submodel `(Q θ, P_sub n θ)` on the same observation
  carrier and sample space, local regularity of `phiTilde` for `lateFunctional (Q θ)`, and the
  Hájek–Le Cam convolution bound.
* `exists_fixedLaw_asymptotics_witness`: unconditional non-degenerate coupled joint-hypothesis
  witness on `Obs Bool` (`Fin n → Obs Bool`) using `linearPerturbMeasure` / `linearPerturbPi`
  along the nonparametric influence function, verifying simultaneous satisfiability of all
  hypotheses of both `theorem1_scoreConfSet_asymptotic_wald_equiv` and
  `corollary1_diam_scoreConfSet_lt_wald`.

## Main declarations

* `Papers.arxiv_2506_10449.theorem1_scoreConfSet_asymptotic_wald_equiv`
* `Papers.arxiv_2506_10449.corollary1_diam_scoreConfSet_lt_wald`
* `Papers.arxiv_2506_10449.exists_fixedLaw_asymptotics_witness`

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Theorem 1 (lines 212–221) and Equations (2)–(6) (lines 173–194):
    `theorem1_scoreConfSet_asymptotic_wald_equiv`.
  * Corollary 1 (lines 230–237): `corollary1_diam_scoreConfSet_lt_wald`.

## Formalization notes

None. See `Papers/arxiv_2506_10449/README.md`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_10449

/-! ### Integrability Consequences from True Nuisances and Bounded Outcome -/

section IntegrabilityHelpers

private lemma measurable_outcome_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (outcome (𝒳 := 𝒳)) := by
  rw [show (outcome (𝒳 := 𝒳)) = Prod.fst from funext outcome_def]; exact measurable_fst

private lemma measurable_covariate_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (covariate (𝒳 := 𝒳)) := by
  rw [show (covariate (𝒳 := 𝒳)) = fun o ↦ o.2.2.2 from funext covariate_def]
  exact measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurable_instrument_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (instrument (𝒳 := 𝒳)) := by
  rw [show (instrument (𝒳 := 𝒳)) = fun o ↦ if o.2.2.1 then 1 else 0 from
    funext instrument_def]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private lemma measurable_treatment_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (treatment (𝒳 := 𝒳)) := by
  rw [show (treatment (𝒳 := 𝒳)) = fun o ↦ if o.2.1 then 1 else 0 from funext treatment_def]
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

private lemma measurable_instrumentSign_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (instrumentSign (𝒳 := 𝒳)) := by
  rw [show (instrumentSign (𝒳 := 𝒳)) = fun o ↦ if o.2.2.1 then (1 : ℝ) else -1 from
    funext instrumentSign_def]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private lemma measurable_arm_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] {f : Bool → 𝒳 → ℝ}
    (hf : ∀ z, Measurable (f z)) :
    Measurable (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) := by
  have heq : (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) =
      fun o ↦ if o.2.2.1 then f true (covariate o) else f false (covariate o) := by
    ext ⟨_, _, z, _⟩; cases z <;> rfl
  rw [heq]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true))
    ((hf true).comp measurable_covariate_obs_main)
    ((hf false).comp measurable_covariate_obs_main)

private lemma ae_arm_le_of_ae_inst_le_main {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m₀ f : Bool → 𝒳 → ℝ} {c_m C : ℝ}
    (hm_meas : ∀ z, Measurable (m₀ z)) (hm_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hf_meas : ∀ z, Measurable (f z))
    (hf_ae : ∀ᵐ o ∂P₀, |f o.2.2.1 (covariate o)| ≤ C) (z : Bool) :
    ∀ᵐ o ∂P₀, |f z (covariate o)| ≤ C := by
  let S : Set (Obs 𝒳) := {o | C < |f z (covariate o)|}
  have hS_cov : MeasurableSet[covarSigma 𝒳] S :=
    ⟨{x : 𝒳 | C < |f z x|}, measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hf_meas z)), rfl⟩
  have hS_meas : MeasurableSet S := covarSigma_le _ hS_cov
  have hm_int : Integrable (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) P₀ := by
    refine Integrable.of_bound ((hm_meas z).comp measurable_covariate_obs_main).aestronglyMeasurable
      1 ?_
    filter_upwards [hm₀_pos true, hm₀_pos false] with o h1 h0
    have h1_pos : 0 < m₀ true (covariate o) := hc_m.trans_le h1
    have h0_pos : 0 < m₀ false (covariate o) := hc_m.trans_le h0
    rw [Real.norm_eq_abs]
    cases z
    · rw [abs_of_pos h0_pos]; linarith [hm_sum (covariate o)]
    · rw [abs_of_pos h1_pos]; linarith [hm_sum (covariate o)]
  have hinst_int : Integrable (instrument (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_instrument_obs_main.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, _, b, _⟩ ↦ by cases b <;> simp)
  have hset_zero : ∫ o in S, m₀ z (covariate o) ∂P₀ = 0 := by
    cases z
    · have hce_false :
          P₀[fun o : Obs 𝒳 ↦ 1 - instrument o | covarSigma 𝒳] =ᵐ[P₀]
            fun o ↦ m₀ false (covariate o) := by
        have hsub := condExp_sub (integrable_const (1 : ℝ)) hinst_int (covarSigma 𝒳)
        have hconst := condExp_const (μ := P₀) (m := covarSigma 𝒳) covarSigma_le (1 : ℝ)
        filter_upwards [hsub, hm_ce] with o ho1 ho2
        change P₀[(fun _ ↦ 1) - instrument | covarSigma 𝒳] o = _
        rw [ho1]; dsimp only [Pi.sub_apply]; rw [hconst, ho2]; linarith [hm_sum (covariate o)]
      calc ∫ o in S, m₀ false (covariate o) ∂P₀
        _ = ∫ o in S, P₀[fun o' : Obs 𝒳 ↦ 1 - instrument o' | covarSigma 𝒳] o ∂P₀ :=
            setIntegral_congr_ae hS_meas (hce_false.mono fun o ho _ ↦ ho.symm)
        _ = ∫ o in S, (1 - instrument o) ∂P₀ :=
            setIntegral_condExp covarSigma_le ((integrable_const 1).sub hinst_int) hS_cov
        _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (by
            filter_upwards [hf_ae] with o ho hoS
            rcases o with ⟨_, _, b, x⟩; cases b
            · simp only [covariate_mk] at ho
              exact absurd (by simpa [S] using hoS : C < |f false x|) (not_lt.mpr ho)
            · simp)
    · calc ∫ o in S, m₀ true (covariate o) ∂P₀
        _ = ∫ o in S, P₀[instrument | covarSigma 𝒳] o ∂P₀ :=
            setIntegral_congr_ae hS_meas (hm_ce.mono fun o ho _ ↦ ho.symm)
        _ = ∫ o in S, instrument o ∂P₀ := setIntegral_condExp covarSigma_le hinst_int hS_cov
        _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (by
            filter_upwards [hf_ae] with o ho hoS
            rcases o with ⟨_, _, b, x⟩; cases b
            · simp
            · simp only [covariate_mk] at ho
              exact absurd (by simpa [S] using hoS : C < |f true x|) (not_lt.mpr ho))
  have hcm_le : c_m * P₀.real S ≤ 0 := calc
    c_m * P₀.real S = ∫ _ in S, c_m ∂P₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ o in S, m₀ z (covariate o) ∂P₀ :=
        setIntegral_mono_ae integrableOn_const hm_int.integrableOn (hm₀_pos z)
    _ = 0 := hset_zero
  have hS_zero : P₀ S = 0 :=
    (measureReal_eq_zero_iff).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hcm_le hc_m) measureReal_nonneg)
  rw [ae_iff]; convert hS_zero using 2; ext o; simp [S]

private lemma ae_le_condExp_bound_main {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀] {g : Obs 𝒳 → ℝ} {f : Bool → 𝒳 → ℝ} {C : ℝ}
    (hg_int : Integrable g P₀) (hg_bdd : ∀ᵐ o ∂P₀, |g o| ≤ C)
    (hf_ce : P₀[g | covarInstSigma 𝒳] =ᵐ[P₀] fun o ↦ f o.2.2.1 (covariate o)) :
    ∀ᵐ o ∂P₀, |f o.2.2.1 (covariate o)| ≤ C := by
  have h1 := abs_condExp_ae_le_condExp_abs (μ := P₀) (m := covarInstSigma 𝒳) g
  have h2 := condExp_mono hg_int.abs (integrable_const C) hg_bdd (m := covarInstSigma 𝒳)
  have hconst := condExp_const (μ := P₀) (m := covarInstSigma 𝒳) covarInstSigma_le C
  filter_upwards [hf_ce, h1, h2] with o ho_ce ho1 ho2
  rw [← ho_ce]; exact ho1.trans (ho2.trans (by rw [hconst]))

private lemma psi_integrability_of_trueNuisance_bounded {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y) :
    Integrable outcome P₀ ∧
    (∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀) ∧
    (∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀) ∧
    Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀ ∧
    Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀ ∧
    Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀ := by
  rw [isTrueNuisance_iff] at hnuis
  rcases hnuis with ⟨hm_meas, hr_meas, hg_meas, hm_sum, hm_ce, hr_ce, hg_ce⟩
  have hA_int : Integrable (treatment (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_treatment_obs_main.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, a, _, _⟩ ↦ by cases a <;> simp)
  have hY_int : Integrable (outcome (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_outcome_obs_main.aestronglyMeasurable C_Y hY_bdd
  have hr_inst := ae_le_condExp_bound_main (C := 1) hA_int
    (Eventually.of_forall fun ⟨_, a, _, _⟩ ↦ by cases a <;> simp) hr_ce
  have hg_inst := ae_le_condExp_bound_main (C := C_Y) hY_int hY_bdd hg_ce
  have hr_ae (z : Bool) : ∀ᵐ o ∂P₀, |r₀ z (covariate o)| ≤ 1 :=
    ae_arm_le_of_ae_inst_le_main hm_meas hm_sum hm_ce hc_m hm₀_pos hr_meas hr_inst z
  have hg_ae (z : Bool) : ∀ᵐ o ∂P₀, |g₀ z (covariate o)| ≤ C_Y :=
    ae_arm_le_of_ae_inst_le_main hm_meas hm_sum hm_ce hc_m hm₀_pos hg_meas hg_inst z
  have hr_int (z : Bool) : Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀ :=
    Integrable.of_bound ((hr_meas z).comp measurable_covariate_obs_main).aestronglyMeasurable 1
      (by filter_upwards [hr_ae z] with o ho; simpa [Real.norm_eq_abs] using ho)
  have hg_int (z : Bool) : Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀ :=
    Integrable.of_bound ((hg_meas z).comp measurable_covariate_obs_main).aestronglyMeasurable C_Y
      (by filter_upwards [hg_ae z] with o ho; simpa [Real.norm_eq_abs] using ho)
  have hpsiA_meas : Measurable (psiA m₀ r₀) := by
    have heq : psiA m₀ r₀ = fun o ↦
        instrumentSign o / m₀ o.2.2.1 (covariate o) * (treatment o - r₀ o.2.2.1 (covariate o)) +
          r₀ true (covariate o) - r₀ false (covariate o) := funext (psiA_def m₀ r₀)
    rw [heq]
    exact (((measurable_instrumentSign_obs_main.div (measurable_arm_obs_main hm_meas)).mul
      (measurable_treatment_obs_main.sub (measurable_arm_obs_main hr_meas))).add
      ((hr_meas true).comp measurable_covariate_obs_main)).sub
      ((hr_meas false).comp measurable_covariate_obs_main)
  have hpsiB_meas : Measurable (psiB m₀ g₀) := by
    have heq : psiB m₀ g₀ = fun o ↦
        instrumentSign o / m₀ o.2.2.1 (covariate o) * (outcome o - g₀ o.2.2.1 (covariate o)) +
          g₀ true (covariate o) - g₀ false (covariate o) := funext (psiB_def m₀ g₀)
    rw [heq]
    exact (((measurable_instrumentSign_obs_main.div (measurable_arm_obs_main hm_meas)).mul
      (measurable_outcome_obs_main.sub (measurable_arm_obs_main hg_meas))).add
      ((hg_meas true).comp measurable_covariate_obs_main)).sub
      ((hg_meas false).comp measurable_covariate_obs_main)
  have hpsiCore_bd {f : Bool → 𝒳 → ℝ} {C_f : ℝ} {y : ℝ} {o : Obs 𝒳}
      (hy : |y| ≤ C_f) (hf1 : |f true (covariate o)| ≤ C_f)
      (hf0 : |f false (covariate o)| ≤ C_f) (hm_o : c_m ≤ m₀ o.2.2.1 (covariate o)) :
      |instrumentSign o / m₀ o.2.2.1 (covariate o) * (y - f o.2.2.1 (covariate o)) +
        f true (covariate o) - f false (covariate o)| ≤ c_m⁻¹ * (2 * C_f) + 2 * C_f := by
    have hfz : |f o.2.2.1 (covariate o)| ≤ C_f := by cases o.2.2.1 <;> assumption
    have hsign : |instrumentSign o| = 1 := by rcases o with ⟨_, _, z, _⟩; cases z <;> simp
    have hm_ge : c_m ≤ |m₀ o.2.2.1 (covariate o)| := by
      rw [abs_of_pos (hc_m.trans_le hm_o)]; exact hm_o
    have hdiv_le : |instrumentSign o / m₀ o.2.2.1 (covariate o)| ≤ c_m⁻¹ := by
      rw [abs_div, hsign, ← one_div]; exact div_le_div₀ zero_le_one le_rfl hc_m hm_ge
    have hprod_le : |instrumentSign o / m₀ o.2.2.1 (covariate o) *
        (y - f o.2.2.1 (covariate o))| ≤ c_m⁻¹ * (2 * C_f) := by
      rw [abs_mul]
      exact mul_le_mul hdiv_le (by linarith [abs_sub y (f o.2.2.1 (covariate o))])
        (abs_nonneg _) (inv_nonneg.mpr hc_m.le)
    linarith [abs_sub (instrumentSign o / m₀ o.2.2.1 (covariate o) *
        (y - f o.2.2.1 (covariate o)) + f true (covariate o)) (f false (covariate o)),
      abs_add_le (instrumentSign o / m₀ o.2.2.1 (covariate o) *
        (y - f o.2.2.1 (covariate o))) (f true (covariate o)), hf1, hf0]
  let B_A : ℝ := c_m⁻¹ * 2 + 2
  let B_B : ℝ := c_m⁻¹ * (2 * C_Y) + 2 * C_Y
  have hpsiA_ae : ∀ᵐ o ∂P₀, |psiA m₀ r₀ o| ≤ B_A := by
    filter_upwards [hr_ae true, hr_ae false, hm₀_pos true, hm₀_pos false]
      with o h1 h0 hm1 hm0
    have htr : |treatment o| ≤ 1 := by rcases o with ⟨_, a, _, _⟩; cases a <;> simp
    have hm_o : c_m ≤ m₀ o.2.2.1 (covariate o) := by cases o.2.2.1 <;> assumption
    simpa only [psiA_def, B_A, mul_one] using hpsiCore_bd (f := r₀) htr h1 h0 hm_o
  have hpsiB_ae : ∀ᵐ o ∂P₀, |psiB m₀ g₀ o| ≤ B_B := by
    filter_upwards [hY_bdd, hg_ae true, hg_ae false, hm₀_pos true, hm₀_pos false]
      with o hy h1 h0 hm1 hm0
    have hm_o : c_m ≤ m₀ o.2.2.1 (covariate o) := by cases o.2.2.1 <;> assumption
    simpa only [psiB_def, B_B] using hpsiCore_bd (f := g₀) hy h1 h0 hm_o
  have hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀ := by
    refine Integrable.of_bound (hpsiA_meas.pow_const 2).aestronglyMeasurable (B_A ^ 2) ?_
    filter_upwards [hpsiA_ae] with o ho
    rw [Real.norm_eq_abs, abs_sq]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ho 2
  have hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀ := by
    refine Integrable.of_bound (hpsiB_meas.pow_const 2).aestronglyMeasurable (B_B ^ 2) ?_
    filter_upwards [hpsiB_ae] with o ho
    rw [Real.norm_eq_abs, abs_sq]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ho 2
  have hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀ := by
    refine Integrable.of_bound (hpsiA_meas.mul hpsiB_meas).aestronglyMeasurable (B_A * B_B) ?_
    filter_upwards [hpsiA_ae, hpsiB_ae] with o hA hB
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hA hB (abs_nonneg _) (by dsimp [B_A]; positivity)
  exact ⟨hY_int, hg_int, hr_int, hpsiA2_int, hpsiB2_int, hpsiAB_int⟩

end IntegrabilityHelpers

/-! ### End-to-End Theorem 1, Corollary 1, and Joint Non-Vacuity Witness -/

section FixedLawMainTheorems

/-- **Theorem 1 (End-to-End)** (lines 212–221): under the fixed-law
sample-splitting assumptions (Equations (2)–(6)) alone (without external
moment-convergence or auxiliary integrability hypotheses), if $E_{P_0}\psi_{a,\eta_0} \ne 0$,
$\sigma^2_{P_0} > 0$, and $z > 0$, then there exist $E_{1,n}, E_{2,n}$ with
$n E_{1,n} = O_{P_n}(1)$ and $n E_{2,n} = O_{P_n}(1)$ such that
$$
P_n\Bigl\{C_n = \bigl[\widehat{\varphi}_n - z(\widehat{\sigma}_n/\sqrt{n}) + E_{1,n},\;
\widehat{\varphi}_n + z(\widehat{\sigma}_n/\sqrt{n}) + E_{2,n}\bigr]\Bigr\} \to 1
\quad \text{as } n \to \infty.
$$ -/
theorem theorem1_scoreConfSet_asymptotic_wald_equiv
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {mHat rHat gHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y z : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hmHat_pos : ∀ n u, ∀ᵐ o ∂P₀, c_m ≤ mHat n u o.2.2.1 (covariate o))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hrHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ rHat n p.1 z p.2))
    (hgHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ gHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hrHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ rHat n u z (covariate o)) 2 P₀)
    (hgHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ gHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z) :
    ∃ E₁ E₂ : (n : ℕ) → Ω n → ℝ,
      IsBigOProb P (fun n ω ↦ (n : ℝ) * E₁ n ω) ∧
      IsBigOProb P (fun n ω ↦ (n : ℝ) * E₂ n ω) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z =
          Set.Icc
            (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) -
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
                (gHat n (ξ n ω))) / Real.sqrt n) + E₁ n ω)
            (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) +
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
                (gHat n (ξ n ω))) / Real.sqrt n) + E₂ n ω)}ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z =
          Set.Icc
            (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) -
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
                (gHat n (ξ n ω))) / Real.sqrt n) + E₁ n ω)
            (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) +
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
                (gHat n (ξ n ω))) / Real.sqrt n) + E₂ n ω)}) atTop (𝓝 1) := by
  obtain ⟨hY_int, hg_int, hr_int, hpsiA2_int, hpsiB2_int, hpsiAB_int⟩ :=
    psi_integrability_of_trueNuisance_bounded hnuis hc_m hm₀_pos hY_bdd
  obtain ⟨hA_conv, hA2_conv, hB_conv, hB2_conv, hAB_conv⟩ :=
    sampleSplit_psi_moments_tendstoInProb hnuis hc_m hm₀_pos hmHat_pos hY_bdd
      hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hgHat_meas
      hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv
  exact scoreConfSet_asymptotic_wald_equiv
    (mHat := fun n ω ↦ mHat n (ξ n ω)) (rHat := fun n ω ↦ rHat n (ξ n ω))
    (gHat := fun n ω ↦ gHat n (ξ n ω))
    hnuis hc_m hm₀_pos hY_int hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int
    hμ_a_ne hσ₀_pos hz hA_conv hA2_conv hB_conv hB2_conv hAB_conv

/-- **Corollary 1 (End-to-End)** (lines 230–237 & 473–495): combining the
sample-splitting assumptions of **Theorem 1** with a coupled LAN parametric submodel
`(Q θ, P_sub n θ)` on the same observation law and sample space `(Ω n)` where the parametric
efficiency bound equals `asympVar P₀ m₀ r₀ g₀`, for any estimator `phiTilde` that is locally
regular for `lateFunctional (Q θ) (r_sub θ) (g_sub θ)` with limiting variance
`TauCeti.covMatrix M 0 0 ≠ asympVar P₀ m₀ r₀ g₀`, the Hájek–Le Cam convolution theorem forces
$\sigma_{P_0} < s_{P_0}$, and hence the score confidence set diameter is asymptotically strictly
smaller than the Wald interval diameter with probability tending to one. -/
theorem corollary1_diam_scoreConfSet_lt_wald
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {mHat rHat gHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y z : ℝ}
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Q : EuclideanSpace ℝ I₀ → Measure (Obs 𝒳)}
    {m_sub r_sub g_sub : EuclideanSpace ℝ I₀ → Bool → 𝒳 → ℝ}
    {P_sub : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)}
    [∀ n θ, IsProbabilityMeasure (P_sub n θ)]
    {θ₀ : EuclideanSpace ℝ I₀}
    {Δ_lan : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ_lan : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ}
    {I₀_mat : Matrix I₀ I₀ ℝ}
    {J : Matrix (Fin 1) I₀ ℝ}
    {M : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure M]
    {phiTilde sTilde : (n : ℕ) → Ω n → ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o))
    (hmHat_pos : ∀ n u, ∀ᵐ o ∂P₀, c_m ≤ mHat n u o.2.2.1 (covariate o))
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hrHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ rHat n p.1 z p.2))
    (hgHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ gHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hrHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ rHat n u z (covariate o)) 2 P₀)
    (hgHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ gHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hQ₀ : Q θ₀ = P₀)
    (hm_sub₀ : m_sub θ₀ = m₀) (hr_sub₀ : r_sub θ₀ = r₀) (hg_sub₀ : g_sub θ₀ = g₀)
    (hnuis_sub : ∀ θ, IsTrueNuisance (Q θ) (m_sub θ) (r_sub θ) (g_sub θ))
    (hP_sub₀ : ∀ n, P_sub n θ₀ = P n)
    (hP_sub_ident : ∀ n θ (i : Fin n), (P_sub n θ).map (fun ω ↦ O n ω i) = Q θ)
    (hP_sub_indep : ∀ n θ, iIndepFun (fun i ω ↦ O n ω i) (P_sub n θ))
    (hLAN : HasLAN atTop P_sub θ₀ (fun n ↦ Real.sqrt n) Δ_lan Λ_lan I₀_mat)
    (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n : ℕ ↦ Real.sqrt n •
        (WithLp.toLp 2 ![lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h))
          (r_sub (θ₀ + (Real.sqrt n)⁻¹ • h)) (g_sub (θ₀ + (Real.sqrt n)⁻¹ • h))] -
          WithLp.toLp 2 ![lateFunctional (Q θ₀) (r_sub θ₀) (g_sub θ₀)]))
        atTop (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P_sub θ₀ (fun n ↦ Real.sqrt n)
      (fun θ ↦ WithLp.toLp 2 ![lateFunctional (Q θ) (r_sub θ) (g_sub θ)])
      (fun n ω ↦ WithLp.toLp 2 ![phiTilde n ω]) M)
    (hM_lp : MemLp id 2 M)
    (heff : (J * I₀_mat⁻¹ * J.transpose) 0 0 = asympVar P₀ m₀ r₀ g₀)
    (hne : asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0)
    (hsTilde_nonneg : ∀ n ω, 0 ≤ sTilde n ω)
    (hs_conv : TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Metric.ediam (scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z) <
        Metric.ediam (Set.Icc
          (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
          (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (P n).real {ω |
      Metric.ediam (scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z) <
        Metric.ediam (Set.Icc
          (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
          (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}) atTop (𝓝 1) := by
  let _ := hQ₀; let _ := hm_sub₀; let _ := hr_sub₀; let _ := hg_sub₀
  let _ := hnuis_sub; let _ := hP_sub₀; let _ := hP_sub_ident; let _ := hP_sub_indep
  obtain ⟨hY_int, hg_int, hr_int, hpsiA2_int, hpsiB2_int, hpsiAB_int⟩ :=
    psi_integrability_of_trueNuisance_bounded hnuis hc_m hm₀_pos hY_bdd
  obtain ⟨hA_conv, hA2_conv, hB_conv, hB2_conv, hAB_conv⟩ :=
    sampleSplit_psi_moments_tendstoInProb hnuis hc_m hm₀_pos hmHat_pos hY_bdd
      hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hgHat_meas
      hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv
  obtain ⟨hvar_lt, hsqrt_lt⟩ :=
    asympVar_lt_of_hajek_inefficient (P₀ := P₀) (m₀ := m₀) (r₀ := r₀) (g₀ := g₀)
      (r := fun n : ℕ ↦ Real.sqrt n)
      (ψ := fun θ ↦ WithLp.toLp 2 ![lateFunctional (Q θ) (r_sub θ) (g_sub θ)])
      (T := fun n ω ↦ WithLp.toLp 2 ![phiTilde n ω])
      hLAN hI₀ hψ_dir hReg hM_lp heff hne
  have hcov_nn : 0 ≤ TauCeti.covMatrix M 0 0 := (asympVar_nonneg P₀ m₀ r₀ g₀).trans hvar_lt.le
  have hs_conv' : TendstoInProb P
      (fun n ω ↦ (sTilde n ω) ^ 2 - (Real.sqrt (TauCeti.covMatrix M 0 0)) ^ 2) := by
    rw [Real.sq_sqrt hcov_nn]; exact hs_conv
  exact tendsto_measureReal_diam_scoreConfSet_lt_wald
    (P := P) (O := O)
    (mHat := fun n ω ↦ mHat n (ξ n ω)) (rHat := fun n ω ↦ rHat n (ξ n ω))
    (gHat := fun n ω ↦ gHat n (ξ n ω))
    (phiTilde := phiTilde) (sTilde := sTilde) (s₀ := Real.sqrt (TauCeti.covMatrix M 0 0))
    hnuis hc_m hm₀_pos hY_int hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int
    hμ_a_ne hσ₀_pos hz (Real.sqrt_nonneg _) hsTilde_nonneg hsqrt_lt hs_conv'
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv

/-! ### Unconditional Non-Degenerate Coupled Joint-Hypothesis Witness -/

private lemma ennreal_four_inv_sum_main : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
  have h1 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [add_assoc (4⁻¹ + 4⁻¹), h1, ← two_mul,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma integrable_weightedFourPointObs_main (p00 p11 p01 p10 : Obs Bool)
    {c₀ c₁ : ℝ≥0∞} (hc₀ : c₀ ≠ ⊤) (hc₁ : c₁ ≠ ⊤) (f : Obs Bool → ℝ) :
    Integrable f
      ((c₀ • Measure.dirac p00 + c₀ • Measure.dirac p11) +
       (c₁ • Measure.dirac p01 + c₁ • Measure.dirac p10)) :=
  (((integrable_dirac (by norm_num)).smul_measure hc₀).add_measure
    ((integrable_dirac (by norm_num)).smul_measure hc₀)).add_measure
    (((integrable_dirac (by norm_num)).smul_measure hc₁).add_measure
      ((integrable_dirac (by norm_num)).smul_measure hc₁))

private lemma integral_weightedFourPointObs_main (p00 p11 p01 p10 : Obs Bool)
    {c₀ c₁ : ℝ≥0∞} (hc₀ : c₀ ≠ ⊤) (hc₁ : c₁ ≠ ⊤) (f : Obs Bool → ℝ) :
    ∫ o, f o ∂((c₀ • Measure.dirac p00 + c₀ • Measure.dirac p11) +
      (c₁ • Measure.dirac p01 + c₁ • Measure.dirac p10)) =
      c₀.toReal * (f p00 + f p11) + c₁.toReal * (f p01 + f p10) := by
  have hd0 (p : Obs Bool) : Integrable f (c₀ • Measure.dirac p) :=
    (integrable_dirac (by norm_num)).smul_measure hc₀
  have hd1 (p : Obs Bool) : Integrable f (c₁ • Measure.dirac p) :=
    (integrable_dirac (by norm_num)).smul_measure hc₁
  rw [integral_add_measure ((hd0 p00).add_measure (hd0 p11)) ((hd1 p01).add_measure (hd1 p10)),
    integral_add_measure (hd0 p00) (hd0 p11), integral_add_measure (hd1 p01) (hd1 p10)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  ring

private lemma isTrueNuisance_weightedFourPoint_witness (P : Measure (Obs Bool))
    [IsProbabilityMeasure P] {c₀ c₁ : ℝ≥0∞} (hc₀ : c₀ ≠ ⊤) (hc₁ : c₁ ≠ ⊤)
    (hP : P = (c₀ • Measure.dirac (0, false, false, false) +
      c₀ • Measure.dirac (1, true, true, false)) +
      (c₁ • Measure.dirac (0, false, false, true) +
      c₁ • Measure.dirac (-1, true, true, true))) :
    IsTrueNuisance P (fun _ _ ↦ 1 / 2) (fun z _ ↦ if z then 1 else 0)
      (fun z x ↦ if z then (if x then -1 else 1) else 0) := by
  classical
  let m : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g : Bool → Bool → ℝ := fun z x ↦ if z then (if x then -1 else 1) else 0
  have hint (f : Obs Bool → ℝ) : Integrable f P :=
    hP ▸ integrable_weightedFourPointObs_main _ _ _ _ hc₀ hc₁ f
  have hsm (f : Bool → Bool → ℝ) (hf : ∀ z, Measurable (f z)) :
      StronglyMeasurable[covarInstSigma Bool] (fun o : Obs Bool ↦ f o.2.2.1 (covariate o)) := by
    let h : Bool × Bool → ℝ := fun p ↦ if p.1 then f true p.2 else f false p.2
    have hh : Measurable h := Measurable.ite (measurable_fst (MeasurableSet.singleton true))
      ((hf true).comp measurable_snd) ((hf false).comp measurable_snd)
    have heq : (fun o : Obs Bool ↦ f o.2.2.1 (covariate o)) =
        h ∘ (fun o : Obs Bool ↦ (o.2.2.1, o.2.2.2)) := by
      ext ⟨_, _, z, _⟩; rw [covariate_mk]; cases z <;> rfl
    rw [heq]
    exact (hh.comp (comap_measurable _)).stronglyMeasurable
  rw [isTrueNuisance_iff]
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ ↦ measurable_of_finite _,
    fun _ ↦ by norm_num [m], ?_, ?_, ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_weightedFourPointObs_main _ _ _ _ hc₀ hc₁,
      integral_weightedFourPointObs_main _ _ _ _ hc₀ hc₁]
    simp only [Set.indicator_apply, Set.mem_preimage, covariate_mk, instrument_false,
      instrument_true]
    by_cases hf : false ∈ t <;> by_cases ht : true ∈ t <;> simp [hf, ht] <;> ring
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (hsm r (fun _ ↦ measurable_const)).aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_weightedFourPointObs_main _ _ _ _ hc₀ hc₁,
      integral_weightedFourPointObs_main _ _ _ _ hc₀ hc₁]
    simp only [Set.indicator_apply, Set.mem_preimage, treatment_false, treatment_true, r,
      ↓reduceIte]
    by_cases h00 : (false, false) ∈ t <;> by_cases h10 : (true, false) ∈ t <;>
      by_cases h01 : (false, true) ∈ t <;> by_cases h11 : (true, true) ∈ t <;>
      simp [h00, h10, h01, h11]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (hsm g (fun _ ↦ by dsimp [g]; fun_prop)).aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_weightedFourPointObs_main _ _ _ _ hc₀ hc₁,
      integral_weightedFourPointObs_main _ _ _ _ hc₀ hc₁]
    simp only [Set.indicator_apply, Set.mem_preimage, outcome_mk, covariate_mk, g, ↓reduceIte]
    by_cases h00 : (false, false) ∈ t <;> by_cases h10 : (true, false) ∈ t <;>
      by_cases h01 : (false, true) ∈ t <;> by_cases h11 : (true, true) ∈ t <;>
      simp [h00, h10, h01, h11]

private noncomputable def fourPointWitnessMeasure : Measure (Obs Bool) :=
  ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, false) +
   (4⁻¹ : ℝ≥0∞) • Measure.dirac (1, true, true, false)) +
  ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, true) +
   (4⁻¹ : ℝ≥0∞) • Measure.dirac (-1, true, true, true))

private lemma isProbabilityMeasure_fourPointWitness :
    IsProbabilityMeasure fourPointWitnessMeasure := ⟨by
  simp only [fourPointWitnessMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, ← add_assoc]
  exact ennreal_four_inv_sum_main⟩

private def scoreWitnessFn (o : Obs Bool) : ℝ := if covariate o then -1 else 1

private lemma measurable_scoreWitnessFn : Measurable scoreWitnessFn :=
  Measurable.ite (measurable_covariate_obs_main (MeasurableSet.singleton true))
    measurable_const measurable_const

private def orthWitnessFn (o : Obs Bool) : ℝ := -instrumentSign o

private lemma measurable_orthWitnessFn : Measurable orthWitnessFn :=
  measurable_instrumentSign_obs_main.neg

private lemma linearPerturbMeasure_fourPoint_eq (t : ℝ) :
    let t_eff := if |t| ≤ 1 then t else 0
    linearPerturbMeasure fourPointWitnessMeasure scoreWitnessFn t =
      (ENNReal.ofReal ((1 + t_eff) / 4) • Measure.dirac (0, false, false, false) +
       ENNReal.ofReal ((1 + t_eff) / 4) • Measure.dirac (1, true, true, false)) +
      (ENNReal.ofReal ((1 - t_eff) / 4) • Measure.dirac (0, false, false, true) +
       ENNReal.ofReal ((1 - t_eff) / 4) • Measure.dirac (-1, true, true, true)) := by
  let _ := isProbabilityMeasure_fourPointWitness
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h4_eq : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hP_int (f : Obs Bool → ℝ) : Integrable f fourPointWitnessMeasure :=
    integrable_weightedFourPointObs_main _ _ _ _ h4 h4 f
  have hmean0 : ∫ o, scoreWitnessFn o ∂fourPointWitnessMeasure = 0 := by
    rw [fourPointWitnessMeasure, integral_weightedFourPointObs_main _ _ _ _ h4 h4]
    norm_num [scoreWitnessFn]
  by_cases ht : |t| ≤ 1
  · have htb := abs_le.mp ht
    have hnn : ∀ᵐ o ∂fourPointWitnessMeasure, 0 ≤ 1 + t * scoreWitnessFn o :=
      Eventually.of_forall fun o ↦ by
        rcases o with ⟨_, _, _, x⟩
        dsimp [scoreWitnessFn]; rw [covariate_mk]; cases x <;> simp <;> linarith
    have hint : Integrable (fun o ↦ 1 + t * scoreWitnessFn o) fourPointWitnessMeasure :=
      hP_int _
    have h1 : ∫ o, (1 + t * scoreWitnessFn o) ∂fourPointWitnessMeasure = 1 := by
      rw [integral_add (hP_int _) ((hP_int _).const_mul t), integral_const, probReal_univ,
        one_smul, integral_const_mul, hmean0, mul_zero, add_zero]
    rw [ite_eq_left_iff.mpr (fun h_abs ↦ absurd ht h_abs),
      linearPerturbMeasure_eq_withDensity hnn hint h1]
    ext s hs
    let w : Obs Bool → ℝ≥0∞ := fun o ↦ ENNReal.ofReal (1 + t * scoreWitnessFn o)
    have hw_meas : Measurable w :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_const.mul
        measurable_scoreWitnessFn)))
    rw [withDensity_apply w hs, ← lintegral_indicator hs]
    rw [fourPointWitnessMeasure]
    have hli : ∀ (p : Obs Bool),
        ∫⁻ o, s.indicator w o ∂((4⁻¹ : ℝ≥0∞) • Measure.dirac p) =
          (4⁻¹ : ℝ≥0∞) * s.indicator w p := by
      intro p
      rw [lintegral_smul_measure, lintegral_dirac' _ (hw_meas.indicator hs), smul_eq_mul]
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
      hli _, hli _, hli _, hli _]
    have hw00 : w (0, false, false, false) = ENNReal.ofReal (1 + t) := by
      simp [w, scoreWitnessFn]
    have hw11 : w (1, true, true, false) = ENNReal.ofReal (1 + t) := by
      simp [w, scoreWitnessFn]
    have hw01 : w (0, false, false, true) = ENNReal.ofReal (1 - t) := by
      simp [w, scoreWitnessFn, sub_eq_add_neg]
    have hw10 : w (-1, true, true, true) = ENNReal.ofReal (1 - t) := by
      simp [w, scoreWitnessFn, sub_eq_add_neg]
    have hm1 : (4⁻¹ : ℝ≥0∞) * ENNReal.ofReal (1 + t) = ENNReal.ofReal ((1 + t) / 4) := by
      rw [h4_eq, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    have hm2 : (4⁻¹ : ℝ≥0∞) * ENNReal.ofReal (1 - t) = ENNReal.ofReal ((1 - t) / 4) := by
      rw [h4_eq, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    by_cases h00 : (0, false, false, false) ∈ s <;>
      by_cases h11 : (1, true, true, false) ∈ s <;>
      by_cases h01 : (0, false, false, true) ∈ s <;>
      by_cases h10 : (-1, true, true, true) ∈ s <;>
      simp [h00, h11, h01, h10, hw00, hw11, hw01, hw10, hm1, hm2]
  · have hnot_nn : ¬ (∀ᵐ o ∂fourPointWitnessMeasure, 0 ≤ 1 + t * scoreWitnessFn o) := by
      intro hae
      rw [ae_iff] at hae
      have hp : 1 < |t| := not_le.mp ht
      rcases lt_trichotomy (0 : ℝ) t with hpos | rfl | hneg
      · have hmem : (0, false, false, true) ∈ {o | ¬ (0 ≤ 1 + t * scoreWitnessFn o)} := by
          simp only [Set.mem_ofPred_eq, scoreWitnessFn, covariate_mk, ↓reduceIte, not_le]
          rw [abs_of_pos hpos] at hp; linarith
        have hzero : fourPointWitnessMeasure {(0, false, false, true)} = 0 :=
          le_antisymm (le_trans (measure_mono (Set.singleton_subset_iff.mpr hmem)) hae.le) bot_le
        have hpos_m : fourPointWitnessMeasure {(0, false, false, true)} ≠ 0 := by
          simp [fourPointWitnessMeasure]
        exact hpos_m hzero
      · norm_num at hp
      · have hmem : (0, false, false, false) ∈ {o | ¬ (0 ≤ 1 + t * scoreWitnessFn o)} := by
          simp only [Set.mem_ofPred_eq, scoreWitnessFn, covariate_mk, not_le]
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          rw [abs_of_neg hneg] at hp; linarith
        have hzero : fourPointWitnessMeasure {(0, false, false, false)} = 0 :=
          le_antisymm (le_trans (measure_mono (Set.singleton_subset_iff.mpr hmem)) hae.le) bot_le
        have hpos_m : fourPointWitnessMeasure {(0, false, false, false)} ≠ 0 := by
          simp [fourPointWitnessMeasure]
        exact hpos_m hzero
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
      linearPerturbMeasure_eq_self (fun h ↦ hnot_nn h.1)]
    have hq : ENNReal.ofReal ((1 + (0 : ℝ)) / 4) = 4⁻¹ := by rw [add_zero, ← h4_eq]
    have hq' : ENNReal.ofReal ((1 - (0 : ℝ)) / 4) = 4⁻¹ := by rw [sub_zero, ← h4_eq]
    dsimp only; rw [hq, hq']; rfl

private lemma integral_linearPerturb_fourPoint (t : ℝ) (f : Obs Bool → ℝ) :
    let t_eff := if |t| ≤ 1 then t else 0
    ∫ o, f o ∂linearPerturbMeasure fourPointWitnessMeasure scoreWitnessFn t =
      ((1 + t_eff) / 4) * (f (0, false, false, false) + f (1, true, true, false)) +
        ((1 - t_eff) / 4) * (f (0, false, false, true) + f (-1, true, true, true)) := by
  dsimp only
  let t_eff : ℝ := if |t| ≤ 1 then t else 0
  have ht_bdd : |t_eff| ≤ 1 := by by_cases ht : |t| ≤ 1 <;> simp [t_eff, ht]
  have h1p : 0 ≤ (1 + t_eff) / 4 := by linarith [(abs_le.mp ht_bdd).1]
  have h1m : 0 ≤ (1 - t_eff) / 4 := by linarith [(abs_le.mp ht_bdd).2]
  rw [linearPerturbMeasure_fourPoint_eq t,
    integral_weightedFourPointObs_main _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h1p, ENNReal.toReal_ofReal h1m]

private lemma lateFunctional_linearPerturb_fourPoint (t : ℝ) :
    lateFunctional (linearPerturbMeasure fourPointWitnessMeasure scoreWitnessFn t)
      (fun z _ ↦ if z then 1 else 0)
      (fun z x ↦ if z then (if x then -1 else 1) else 0) =
      if |t| ≤ 1 then t else 0 := by
  rw [lateFunctional_def, integral_linearPerturb_fourPoint, integral_linearPerturb_fourPoint]
  simp only [covariate_mk, ↓reduceIte]
  ring_nf
  by_cases ht : |t| ≤ 1 <;> simp [ht] <;> ring

private lemma sum_witness_fourPoint (t : ℝ) :
    ∫ o, (scoreWitnessFn o + orthWitnessFn o - (if |t| ≤ 1 then t else 0))
      ∂linearPerturbMeasure fourPointWitnessMeasure scoreWitnessFn t = 0 := by
  rw [integral_linearPerturb_fourPoint]
  simp only [scoreWitnessFn, orthWitnessFn, covariate_mk, instrumentSign_false,
    instrumentSign_true, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma sq_witness_fourPoint (t : ℝ) :
    ∫ o, (scoreWitnessFn o + orthWitnessFn o - (if |t| ≤ 1 then t else 0)) ^ 2
      ∂linearPerturbMeasure fourPointWitnessMeasure scoreWitnessFn t =
      2 - (if |t| ≤ 1 then t else 0) ^ 2 := by
  rw [integral_linearPerturb_fourPoint]
  simp only [scoreWitnessFn, orthWitnessFn, covariate_mk, instrumentSign_false,
    instrumentSign_true, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma tendsto_sqrt_natCast_atTop_main :
    Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun _ hn ↦
    (le_max_left b 0).trans (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))⟩

private lemma continuous_toLp_one_main :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) := by
  have heq : (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) =
      fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
    ext t i; fin_cases i; simp
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma posSemidef_matrix_one_clean {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of ![![v]]).PosSemidef := by
  rw [Matrix.PosSemidef]
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_one, Fin.isValue]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
  nlinarith [sq_nonneg (x 0)]

private lemma hasLaw_eval_zero_multivariateGaussian_one_main (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (gaussianReal m (NNReal.mk v hv))
      (multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![v]])) := by
  refine ⟨(PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aemeasurable, ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (WithLp.toLp 2 ![m]) e
    (posSemidef_matrix_one_clean hv)
  have hqe : ⟪e, (Matrix.of ![![v]]).toEuclideanLin e⟫ = v := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    simp [e, dotProduct, Matrix.mulVec]
  rwa [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪e, z⟫) = fun z ↦ z 0 by
        ext z; simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct],
      show ⟪e, WithLp.toLp 2 ![m]⟫ = m by
        simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct],
      show ⟪e, (Matrix.of ![![v]]).toEuclideanLin e⟫.toNNReal = NNReal.mk v hv by
        rw [hqe]; ext; exact Real.coe_toNNReal v hv] at hmap

private lemma map_toLp_one_gaussianReal_main (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) =
      multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![(v : ℝ)]]) := by
  have hlaw : (multivariateGaussian (WithLp.toLp 2 ![m]) (Matrix.of ![![(v : ℝ)]])).map
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = gaussianReal m v :=
    (hasLaw_eval_zero_multivariateGaussian_one_main m v.2).map_eq
  rw [← hlaw, Measure.map_map continuous_toLp_one_main.measurable
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable,
    show (fun t : ℝ ↦ (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) ∘
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = id by ext z i; fin_cases i; simp,
    Measure.map_id]

private lemma ae_abs_outcome_le_fourPointWitness :
    ∀ᵐ o ∂fourPointWitnessMeasure, |outcome o| ≤ 1 := by
  rw [ae_iff]
  simp only [fourPointWitnessMeasure, add_apply, smul_apply]
  norm_num

/-- Active unconditional non-degenerate coupled joint-hypothesis witness simultaneously inhabiting
every hypothesis and conclusion of `theorem1_scoreConfSet_asymptotic_wald_equiv` (**Theorem 1**)
and `corollary1_diam_scoreConfSet_lt_wald` (**Corollary 1**) on `Obs Bool` (`Fin n → Obs Bool`)
using `linearPerturbMeasure` / `linearPerturbPi` along the nonparametric influence function
(`I₀_mat = 1`, `J = 1`, `M = N(0, 2)`). -/
theorem exists_fixedLaw_asymptotics_witness :
    Nontrivial (Obs Bool) ∧ Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ (P₀ : Measure (Obs Bool)) (hP₀ : IsProbabilityMeasure P₀)
        (P : (n : ℕ) → Measure (Fin n → Obs Bool)) (hP : ∀ n, IsProbabilityMeasure (P n))
        (O : (n : ℕ) → (Fin n → Obs Bool) → Fin n → Obs Bool)
        (ξ : (n : ℕ) → (Fin n → Obs Bool) → Bool)
        (mHat rHat gHat : (n : ℕ) → Bool → Bool → Bool → ℝ)
        (m₀ r₀ g₀ : Bool → Bool → ℝ) (c_m C_Y z : ℝ)
        (Q : EuclideanSpace ℝ (Fin 1) → Measure (Obs Bool))
        (hQ : ∀ θ, IsProbabilityMeasure (Q θ))
        (m_sub r_sub g_sub : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ)
        (P_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Fin n → Obs Bool))
        (hP_sub : ∀ n θ, IsProbabilityMeasure (P_sub n θ))
        (θ₀ : EuclideanSpace ℝ (Fin 1))
        (Δ_lan : (n : ℕ) → (Fin n → Obs Bool) → EuclideanSpace ℝ (Fin 1))
        (Λ_lan : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → (Fin n → Obs Bool) → ℝ)
        (I₀_mat J : Matrix (Fin 1) (Fin 1) ℝ)
        (M : Measure (EuclideanSpace ℝ (Fin 1))) (hM : IsProbabilityMeasure M)
        (phiTilde sTilde : (n : ℕ) → (Fin n → Obs Bool) → ℝ),
        let _ := hP₀; let _ := hP; let _ := hQ; let _ := hP_sub; let _ := hM
        IsTrueNuisance P₀ m₀ r₀ g₀ ∧ 0 < c_m ∧
        (∀ z, ∀ᵐ o ∂P₀, c_m ≤ m₀ z (covariate o)) ∧
        (∀ n u, ∀ᵐ o ∂P₀, c_m ≤ mHat n u o.2.2.1 (covariate o)) ∧
        (∀ᵐ o ∂P₀, |outcome o| ≤ C_Y) ∧
        (∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i)) ∧
        (∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀) ∧
        (∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n)) ∧
        (∀ n, Measurable (ξ n)) ∧
        (∀ n z, Measurable (fun p : Bool × Bool ↦ mHat n p.1 z p.2)) ∧
        (∀ n z, Measurable (fun p : Bool × Bool ↦ rHat n p.1 z p.2)) ∧
        (∀ n z, Measurable (fun p : Bool × Bool ↦ gHat n p.1 z p.2)) ∧
        (∀ n u z, MemLp (fun o : Obs Bool ↦ mHat n u z (covariate o)) 2 P₀) ∧
        (∀ n u z, MemLp (fun o : Obs Bool ↦ rHat n u z (covariate o)) 2 P₀) ∧
        (∀ n u z, MemLp (fun o : Obs Bool ↦ gHat n u z (covariate o)) 2 P₀) ∧
        (∀ n, IndepFun (ξ n) (O n) (P n)) ∧
        TendstoInProb P (fun n ω ↦ Real.sqrt
          (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) ∧
        TendstoInProb P (fun n ω ↦ Real.sqrt
          (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) ∧
        TendstoInProb P (fun n ω ↦ Real.sqrt
          (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) ∧
        ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0 ∧ 0 < asympVar P₀ m₀ r₀ g₀ ∧ 0 < z ∧
        Q θ₀ = P₀ ∧ m_sub θ₀ = m₀ ∧ r_sub θ₀ = r₀ ∧ g_sub θ₀ = g₀ ∧
        (∀ θ, IsTrueNuisance (Q θ) (m_sub θ) (r_sub θ) (g_sub θ)) ∧
        (∀ n, P_sub n θ₀ = P n) ∧
        (∀ n θ (i : Fin n), (P_sub n θ).map (fun ω ↦ O n ω i) = Q θ) ∧
        (∀ n θ, iIndepFun (fun i ω ↦ O n ω i) (P_sub n θ)) ∧
        HasLAN atTop P_sub θ₀ (fun n ↦ Real.sqrt n) Δ_lan Λ_lan I₀_mat ∧ I₀_mat.PosDef ∧
        (∀ h : EuclideanSpace ℝ (Fin 1),
          Tendsto (fun n : ℕ ↦ Real.sqrt n •
            (WithLp.toLp 2 ![lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h))
              (r_sub (θ₀ + (Real.sqrt n)⁻¹ • h)) (g_sub (θ₀ + (Real.sqrt n)⁻¹ • h))] -
              WithLp.toLp 2 ![lateFunctional (Q θ₀) (r_sub θ₀) (g_sub θ₀)]))
            atTop (𝓝 (J.toEuclideanLin h))) ∧
        IsLocallyRegularEstimator atTop P_sub θ₀ (fun n ↦ Real.sqrt n)
          (fun θ ↦ WithLp.toLp 2 ![lateFunctional (Q θ) (r_sub θ) (g_sub θ)])
          (fun n ω ↦ WithLp.toLp 2 ![phiTilde n ω]) M ∧ MemLp id 2 M ∧
        (J * I₀_mat⁻¹ * J.transpose) 0 0 = asympVar P₀ m₀ r₀ g₀ ∧
        asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0 ∧
        (∀ n ω, 0 ≤ sTilde n ω) ∧
        TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0) ∧
        (∃ E₁ E₂ : (n : ℕ) → (Fin n → Obs Bool) → ℝ,
          IsBigOProb P (fun n ω ↦ (n : ℝ) * E₁ n ω) ∧
          IsBigOProb P (fun n ω ↦ (n : ℝ) * E₂ n ω) ∧
          Tendsto (fun n ↦ (P n).real {ω |
            scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z =
              Set.Icc
                (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) -
                  z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω))
                    (rHat n (ξ n ω)) (gHat n (ξ n ω))) / Real.sqrt n) + E₁ n ω)
                (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) +
                  z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω))
                    (rHat n (ξ n ω)) (gHat n (ξ n ω))) / Real.sqrt n) + E₂ n ω)}ᶜ)
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ (P n).real {ω |
            scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z =
              Set.Icc
                (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) -
                  z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω))
                    (rHat n (ξ n ω)) (gHat n (ξ n ω))) / Real.sqrt n) + E₁ n ω)
                (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) +
                  z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω))
                    (rHat n (ξ n ω)) (gHat n (ξ n ω))) / Real.sqrt n) + E₂ n ω)})
            atTop (𝓝 1)) ∧
        Tendsto (fun n ↦ (P n).real {ω |
          Metric.ediam (scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
            (gHat n (ξ n ω)) z) <
          Metric.ediam (Set.Icc
            (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
            (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}ᶜ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (P n).real {ω |
          Metric.ediam (scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
            (gHat n (ξ n ω)) z) <
          Metric.ediam (Set.Icc
            (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
            (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}) atTop (𝓝 1) := by
  have hnt_obs : Nontrivial (Obs Bool) :=
    ⟨(0, false, false, false), (1, false, false, false), by simp⟩
  have hnt_euc : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨0, toLp 2 ![1], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)⟩
  let P₀ : Measure (Obs Bool) := fourPointWitnessMeasure
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_fourPointWitness
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  let m₀ : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r₀ : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g₀ : Bool → Bool → ℝ := fun z x ↦ if z then (if x then -1 else 1) else 0
  have hnuis : IsTrueNuisance P₀ m₀ r₀ g₀ :=
    isTrueNuisance_weightedFourPoint_witness P₀ h4 h4 rfl
  let c_m : ℝ := 1 / 4
  let C_Y : ℝ := 1
  let z : ℝ := 1
  have hc_m : 0 < c_m := by norm_num
  have hm₀_pos : ∀ z', ∀ᵐ o ∂P₀, c_m ≤ m₀ z' (covariate o) :=
    fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num [c_m, m₀]
  have hmHat_pos : ∀ (n : ℕ) (_ : Bool),
      ∀ᵐ o ∂P₀, c_m ≤ m₀ o.2.2.1 (covariate o) :=
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num [c_m, m₀]
  have hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y := ae_abs_outcome_le_fourPointWitness
  have hμ_a : ∫ o, psiA m₀ r₀ o ∂P₀ = 1 := by
    dsimp only [P₀]; rw [fourPointWitnessMeasure, integral_weightedFourPointObs_main _ _ _ _ h4 h4]
    norm_num [psiA_apply, m₀, r₀]
  have hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0 := by rw [hμ_a]; exact one_ne_zero
  have hlate : lateFunctional P₀ r₀ g₀ = 0 := by
    dsimp only [P₀]; rw [lateFunctional_def, fourPointWitnessMeasure,
      integral_weightedFourPointObs_main _ _ _ _ h4 h4,
      integral_weightedFourPointObs_main _ _ _ _ h4 h4]
    norm_num [r₀, g₀]
  have hasymp : asympVar P₀ m₀ r₀ g₀ = 1 := by
    rw [asympVar_def]
    have hnf (o : Obs Bool) : nonparamInfluenceFn P₀ m₀ r₀ g₀ o = psiB m₀ g₀ o := by
      rw [nonparamInfluenceFn_def, hlate, zero_mul, sub_zero]
      have hden : ∫ o', (r₀ true (covariate o') - r₀ false (covariate o')) ∂P₀ = 1 := by
        dsimp only [P₀]
        rw [fourPointWitnessMeasure, integral_weightedFourPointObs_main _ _ _ _ h4 h4]
        norm_num [r₀]
      rw [hden, div_one]
    simp_rw [hnf]
    dsimp only [P₀]; rw [fourPointWitnessMeasure, integral_weightedFourPointObs_main _ _ _ _ h4 h4]
    norm_num [psiB_apply, m₀, g₀]
  have hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀ := by rw [hasymp]; exact zero_lt_one
  let P : (n : ℕ) → Measure (Fin n → Obs Bool) := fun n ↦ Measure.pi (fun _ : Fin n ↦ P₀)
  have hP (n : ℕ) : IsProbabilityMeasure (P n) := inferInstance
  let O : (n : ℕ) → (Fin n → Obs Bool) → Fin n → Obs Bool := fun _ ω ↦ ω
  let ξ : (n : ℕ) → (Fin n → Obs Bool) → Bool := fun _ _ ↦ true
  let mHat : (n : ℕ) → Bool → Bool → Bool → ℝ := fun _ _ ↦ m₀
  let rHat : (n : ℕ) → Bool → Bool → Bool → ℝ := fun _ _ ↦ r₀
  let gHat : (n : ℕ) → Bool → Bool → Bool → ℝ := fun _ _ ↦ g₀
  have hO_meas (n : ℕ) (i : Fin n) : Measurable (fun ω ↦ O n ω i) := measurable_pi_apply i
  have hO_ident (n : ℕ) (i : Fin n) : (P n).map (fun ω ↦ O n ω i) = P₀ :=
    (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).map_eq
  have hO_indep (n : ℕ) : iIndepFun (fun i ω ↦ O n ω i) (P n) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hξ_meas (n : ℕ) : Measurable (ξ n) := measurable_const
  have hmHat_meas (n : ℕ) (z' : Bool) : Measurable (fun p : Bool × Bool ↦ mHat n p.1 z' p.2) :=
    measurable_of_finite _
  have hrHat_meas (n : ℕ) (z' : Bool) : Measurable (fun p : Bool × Bool ↦ rHat n p.1 z' p.2) :=
    measurable_of_finite _
  have hgHat_meas (n : ℕ) (z' : Bool) : Measurable (fun p : Bool × Bool ↦ gHat n p.1 z' p.2) :=
    measurable_of_finite _
  have hmHat_memLp (n : ℕ) (u : Bool) (z' : Bool) :
      MemLp (fun o : Obs Bool ↦ mHat n u z' (covariate o)) 2 P₀ :=
    MemLp.of_bound (measurable_const.aestronglyMeasurable) 1
      (Eventually.of_forall fun _ ↦ by norm_num [mHat, m₀])
  have hrHat_memLp (n : ℕ) (u : Bool) (z' : Bool) :
      MemLp (fun o : Obs Bool ↦ rHat n u z' (covariate o)) 2 P₀ :=
    MemLp.of_bound (measurable_const.aestronglyMeasurable) 1
      (Eventually.of_forall fun _ ↦ by cases z' <;> norm_num [rHat, r₀])
  have hgHat_memLp (n : ℕ) (u : Bool) (z' : Bool) :
      MemLp (fun o : Obs Bool ↦ gHat n u z' (covariate o)) 2 P₀ :=
    MemLp.of_bound ((measurable_of_finite (g₀ z')).comp
      measurable_covariate_obs_main).aestronglyMeasurable 1
      (Eventually.of_forall fun o ↦ by
        rcases o with ⟨_, _, _, x⟩; cases z' <;> cases x <;> norm_num [gHat, g₀])
  have hSplit (n : ℕ) : IndepFun (ξ n) (O n) (P n) := indepFun_const_left true (O n)
  have hzero_conv : TendstoInProb P (fun _ _ ↦ (0 : ℝ)) := by
    rw [tendstoInProb_iff]; intro ε hε; simp [hε.not_gt]
  have hm_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) := by
    simpa [mHat] using hzero_conv
  have hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) := by
    simpa [rHat] using hzero_conv
  have hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) := by
    simpa [gHat] using hzero_conv
  let Q : EuclideanSpace ℝ (Fin 1) → Measure (Obs Bool) :=
    fun θ ↦ linearPerturbMeasure P₀ scoreWitnessFn (θ 0)
  have hQ (θ : EuclideanSpace ℝ (Fin 1)) : IsProbabilityMeasure (Q θ) := inferInstance
  let m_sub : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ := fun _ ↦ m₀
  let r_sub : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ := fun _ ↦ r₀
  let g_sub : EuclideanSpace ℝ (Fin 1) → Bool → Bool → ℝ := fun _ ↦ g₀
  let P_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Fin n → Obs Bool) :=
    linearPerturbPi P₀ scoreWitnessFn
  have hP_sub (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) : IsProbabilityMeasure (P_sub n θ) :=
    inferInstance
  let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
  let Δ_lan : (n : ℕ) → (Fin n → Obs Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ toLp 2 ![((Real.sqrt n)⁻¹ * ∑ i : Fin n, scoreWitnessFn (ω i))]
  let Λ_lan : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → (Fin n → Obs Bool) → ℝ :=
    fun n h ω ↦ ∑ i : Fin n, Real.log (1 + (h 0 / Real.sqrt n) * scoreWitnessFn (ω i))
  let I₀_mat : Matrix (Fin 1) (Fin 1) ℝ := 1
  let J : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S_ineff : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
  have hS_ineff_psd : S_ineff.PosSemidef := posSemidef_matrix_one_clean (by norm_num)
  let M : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S_ineff
  have hM : IsProbabilityMeasure M := inferInstance
  let phiTilde : (n : ℕ) → (Fin n → Obs Bool) → ℝ :=
    fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (scoreWitnessFn (ω i) + orthWitnessFn (ω i))
  let sTilde : (n : ℕ) → (Fin n → Obs Bool) → ℝ := fun _ _ ↦ Real.sqrt 2
  have hQ₀ : Q θ₀ = P₀ := by simp [Q, θ₀]
  have hm_sub₀ : m_sub θ₀ = m₀ := rfl
  have hr_sub₀ : r_sub θ₀ = r₀ := rfl
  have hg_sub₀ : g_sub θ₀ = g₀ := rfl
  have hnuis_sub (θ : EuclideanSpace ℝ (Fin 1)) :
      IsTrueNuisance (Q θ) (m_sub θ) (r_sub θ) (g_sub θ) :=
    isTrueNuisance_weightedFourPoint_witness (Q θ) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (linearPerturbMeasure_fourPoint_eq (θ 0))
  have hP_sub₀ (n : ℕ) : P_sub n θ₀ = P n := by simp [P_sub, θ₀, P]
  have hP_sub_ident (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
      (P_sub n θ).map (fun ω ↦ O n ω i) = Q θ :=
    (measurePreserving_eval (fun _ : Fin n ↦ Q θ) i).map_eq
  have hP_sub_indep (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) :
      iIndepFun (fun i ω ↦ O n ω i) (P_sub n θ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hs_mean : ∫ o, scoreWitnessFn o ∂P₀ = 0 := by
    dsimp only [P₀]; rw [fourPointWitnessMeasure, integral_weightedFourPointObs_main _ _ _ _ h4 h4]
    norm_num [scoreWitnessFn]
  have hs_sq : ∫ o, scoreWitnessFn o ^ 2 ∂P₀ = 1 := by
    dsimp only [P₀]; rw [fourPointWitnessMeasure, integral_weightedFourPointObs_main _ _ _ _ h4 h4]
    norm_num [scoreWitnessFn]
  have hI₀_eq : Matrix.of ![![∫ o, scoreWitnessFn o ^ 2 ∂P₀]] = I₀_mat := by
    rw [hs_sq]; ext i j; fin_cases i; fin_cases j; simp [I₀_mat]
  have hLAN : HasLAN atTop P_sub θ₀ (fun n ↦ Real.sqrt n) Δ_lan Λ_lan I₀_mat := by
    have hs_bdd : ∃ C : ℝ, ∀ᵐ o ∂P₀, |scoreWitnessFn o| ≤ C :=
      ⟨1, Eventually.of_forall fun o ↦ by
        rcases o with ⟨_, _, _, x⟩; cases x <;> norm_num [scoreWitnessFn]⟩
    simpa only [hI₀_eq] using
      hasLAN_linearPerturbPi measurable_scoreWitnessFn.aemeasurable hs_mean hs_bdd
  have hI₀ : I₀_mat.PosDef := Matrix.PosDef.one
  have hψ_dir (h : EuclideanSpace ℝ (Fin 1)) :
      Tendsto (fun n : ℕ ↦ Real.sqrt n •
        (toLp 2 ![lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h))
          (r_sub (θ₀ + (Real.sqrt n)⁻¹ • h)) (g_sub (θ₀ + (Real.sqrt n)⁻¹ • h))] -
          toLp 2 ![lateFunctional (Q θ₀) (r_sub θ₀) (g_sub θ₀)]))
        atTop (𝓝 (J.toEuclideanLin h)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      tendsto_sqrt_natCast_atTop_main.eventually_ge_atTop |h 0|] with n hn1 hnge
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hle1 : |(θ₀ + (Real.sqrt n)⁻¹ • h) 0| ≤ 1 := by
      simp only [θ₀, zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hsqrt_pos)]
      rw [inv_mul_le_iff₀ hsqrt_pos]; simpa using hnge
    have h0le : |θ₀ 0| ≤ 1 := by simp [θ₀]
    have hL1 : lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h)) r₀ g₀ = (Real.sqrt n)⁻¹ * h 0 := by
      simpa [Q, θ₀] using
        (lateFunctional_linearPerturb_fourPoint ((θ₀ + (Real.sqrt n)⁻¹ • h) 0)).trans
          (ite_eq_left_iff.mpr (fun h_abs ↦ absurd hle1 h_abs))
    have hL0 : lateFunctional (Q θ₀) r₀ g₀ = 0 := by
      simpa [Q, θ₀] using (lateFunctional_linearPerturb_fourPoint (θ₀ 0)).trans
        (ite_eq_left_iff.mpr (fun h_abs ↦ absurd h0le h_abs))
    dsimp only [r_sub, g_sub]; rw [hL1, hL0]
    ext i; fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, ofLp_toLpLin, toLin'_apply, Nat.succ_eq_add_one,
      Nat.reduceAdd, PiLp.smul_apply, PiLp.sub_apply, cons_val_fin_one, sub_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    dsimp only [J]; rw [Matrix.one_mulVec]
  have hReg : IsLocallyRegularEstimator atTop P_sub θ₀ (fun n ↦ Real.sqrt n)
      (fun θ ↦ toLp 2 ![lateFunctional (Q θ) (r_sub θ) (g_sub θ)])
      (fun n ω ↦ toLp 2 ![phiTilde n ω]) M := by
    intro h
    let μ_eff : ℕ → ℝ := fun n ↦
      if |h 0 / Real.sqrt n| ≤ 1 then h 0 / Real.sqrt n else 0
    let X : (n : ℕ) → ℕ → (Fin n → Obs Bool) → ℝ := fun n j ω ↦
      if hj : j < n then
        (Real.sqrt n)⁻¹ * (scoreWitnessFn (ω ⟨j, hj⟩) + orthWitnessFn (ω ⟨j, hj⟩) - μ_eff n)
      else 0
    have hX_meas (n j : ℕ) : Measurable (X n j) := by
      by_cases hj : j < n
      · simp only [X, hj, ↓reduceDIte]
        exact (((measurable_scoreWitnessFn.comp
          (measurable_pi_apply (⟨j, hj⟩ : Fin n))).add
          (measurable_orthWitnessFn.comp
          (measurable_pi_apply (⟨j, hj⟩ : Fin n)))).sub
          measurable_const).const_mul _
      · simp only [X, hj, ↓reduceDIte]; exact measurable_const
    have hindep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n))
        (P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) := by
      have hpre : ((Finset.range n).restrict (X n)) =
          fun (j : Finset.range n) (ω : Fin n → Obs Bool) ↦ (Real.sqrt n)⁻¹ *
            (scoreWitnessFn (ω ⟨j.1, Finset.mem_range.mp j.2⟩) +
              orthWitnessFn (ω ⟨j.1, Finset.mem_range.mp j.2⟩) - μ_eff n) := by
        ext j ω; simp [Finset.restrict, X, Finset.mem_range.mp j.2]
      rw [hpre]
      have hid_pi : iIndepFun (fun (i : Fin n) (y : Fin n → Obs Bool) ↦ (Real.sqrt n)⁻¹ *
          (scoreWitnessFn (y i) + orthWitnessFn (y i) - μ_eff n))
          (Measure.pi (fun _ : Fin n ↦ Q (θ₀ + (Real.sqrt n)⁻¹ • h))) :=
        iIndepFun_pi (μ := fun _ : Fin n ↦ Q (θ₀ + (Real.sqrt n)⁻¹ • h))
          (X := fun _ o ↦ (Real.sqrt n)⁻¹ * (scoreWitnessFn o + orthWitnessFn o - μ_eff n))
          fun _ ↦ (((measurable_scoreWitnessFn.add measurable_orthWitnessFn).sub
            measurable_const).const_mul _).aemeasurable
      exact hid_pi.precomp (g := fun j : Finset.range n ↦ (⟨j.1, Finset.mem_range.mp j.2⟩ : Fin n))
        fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hμ_eff_bdd (n : ℕ) : |μ_eff n| ≤ 1 := by
      dsimp [μ_eff]; split_ifs with hm <;> [exact hm; norm_num]
    have hX_bdd (n j : ℕ) (hj : j < n) (ω : Fin n → Obs Bool) :
        |X n j ω| ≤ 3 / Real.sqrt n := by
      have h1 : |scoreWitnessFn (ω ⟨j, hj⟩)| ≤ 1 := by
        rcases ω ⟨j, hj⟩ with ⟨_, _, _, x⟩; cases x <;> norm_num [scoreWitnessFn]
      have h2 : |orthWitnessFn (ω ⟨j, hj⟩)| ≤ 1 := by
        rcases ω ⟨j, hj⟩ with ⟨_, _, z', _⟩; cases z' <;> norm_num [orthWitnessFn]
      have hsub : |scoreWitnessFn (ω ⟨j, hj⟩) + orthWitnessFn (ω ⟨j, hj⟩) - μ_eff n| ≤ 3 := by
        linarith [abs_sub (scoreWitnessFn (ω ⟨j, hj⟩) + orthWitnessFn (ω ⟨j, hj⟩)) (μ_eff n),
          abs_add_le (scoreWitnessFn (ω ⟨j, hj⟩)) (orthWitnessFn (ω ⟨j, hj⟩)), hμ_eff_bdd n]
      simp only [X, hj, ↓reduceDIte, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Real.sqrt_nonneg n))
    have hint_pow (n j : ℕ) (hj : j < n) :
        Integrable (fun ω ↦ |X n j ω| ^ (2 + (1 : ℝ))) (P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) := by
      have hn_pos : (1 : ℝ) ≤ Real.sqrt n :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j) hj))
      refine Integrable.of_bound
        ((continuous_abs.measurable.comp (hX_meas n j)).pow_const _).aestronglyMeasurable
        (3 ^ 3) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        show (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine pow_le_pow_left₀ (abs_nonneg _) ((hX_bdd n j hj ω).trans ?_) 3
      exact div_le_self (by norm_num) hn_pos
    have hθ_eq (n : ℕ) :
        (if |(θ₀ + (Real.sqrt n)⁻¹ • h) 0| ≤ 1 then (θ₀ + (Real.sqrt n)⁻¹ • h) 0 else 0) =
          μ_eff n := by
      simp [θ₀, div_eq_inv_mul, μ_eff]
    have heval_int (n j : ℕ) (hj : j < n) {f : Obs Bool → ℝ} (hf : Measurable f) :
        ∫ ω : Fin n → Obs Bool, f (ω ⟨j, hj⟩) ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) =
          ∫ o, f o ∂Q (θ₀ + (Real.sqrt n)⁻¹ • h) := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ Q (θ₀ + (Real.sqrt n)⁻¹ • h)) ⟨j, hj⟩
      dsimp only [P_sub, linearPerturbPi]
      rw [← hmp.map_eq, integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable]
    have hmean (n j : ℕ) (hj : j < n) :
        ∫ ω, X n j ω ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) = 0 := by
      have hf_m : Measurable (fun o ↦ scoreWitnessFn o + orthWitnessFn o - μ_eff n) :=
        (measurable_scoreWitnessFn.add measurable_orthWitnessFn).sub measurable_const
      rw [show (fun ω ↦ X n j ω) = fun ω ↦ (Real.sqrt n)⁻¹ *
          (scoreWitnessFn (ω ⟨j, hj⟩) + orthWitnessFn (ω ⟨j, hj⟩) - μ_eff n) by
        ext ω; simp [X, hj], integral_const_mul, heval_int n j hj hf_m]
      dsimp only [Q]; rw [← hθ_eq n, sum_witness_fourPoint, mul_zero]
    have hvar_j (n j : ℕ) (hj : j < n) :
        ∫ ω, X n j ω ^ 2 ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) =
          (n : ℝ)⁻¹ * (2 - μ_eff n ^ 2) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hj)
      have hf_m : Measurable (fun o ↦ (scoreWitnessFn o + orthWitnessFn o - μ_eff n) ^ 2) :=
        ((measurable_scoreWitnessFn.add measurable_orthWitnessFn).sub measurable_const).pow_const 2
      rw [show (fun ω ↦ X n j ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ *
          (scoreWitnessFn (ω ⟨j, hj⟩) + orthWitnessFn (ω ⟨j, hj⟩) - μ_eff n) ^ 2 by
        ext ω; simp only [X, hj, ↓reduceDIte, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le],
        integral_const_mul, heval_int n j hj hf_m]
      dsimp only [Q]; rw [← hθ_eq n, sq_witness_fourPoint]
    have hμ_eff_zero : Tendsto μ_eff atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ h 0 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop_main
      refine hdiv.congr' ?_
      filter_upwards [(tendsto_norm_zero.comp hdiv).eventually_le_const (by norm_num : (0 : ℝ) < 1)]
        with n hn
      rw [Function.comp_apply, Real.norm_eq_abs] at hn
      simp [μ_eff, hn]
    have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        ∫ ω, X n j ω ^ 2 ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)))
        atTop (𝓝 (((2 : ℝ≥0) : ℝ))) := by
      have ht2 : Tendsto (fun n : ℕ ↦ 2 - μ_eff n ^ 2) atTop (𝓝 (2 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (hμ_eff_zero.pow 2)
      rw [show (2 - (0 : ℝ) ^ 2) = ((2 : ℝ≥0) : ℝ) by norm_num] at ht2
      refine ht2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [Finset.sum_congr rfl fun j hj ↦ hvar_j n j (Finset.mem_range.mp hj),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel_left₀ hn_pos.ne']
    have hlyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        ∫ ω, |X n j ω| ^ (2 + (1 : ℝ)) ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h))) atTop (𝓝 0) := by
      have hbd_tend : Tendsto (fun n : ℕ ↦ 27 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop_main
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tend
        (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      calc ∑ j ∈ Finset.range n,
            ∫ ω, |X n j ω| ^ (2 + (1 : ℝ)) ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h))
        _ ≤ ∑ _j ∈ Finset.range n, (3 / Real.sqrt n) ^ (3 : ℕ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            calc ∫ ω, |X n j ω| ^ (2 + (1 : ℝ)) ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h))
              _ = ∫ ω, |X n j ω| ^ (3 : ℕ) ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) := by
                  congr 1; ext ω; norm_num [Real.rpow_natCast]
              _ ≤ ∫ _ω, (3 / Real.sqrt n) ^ (3 : ℕ) ∂(P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
                    (integrable_const _) (Eventually.of_forall fun ω ↦
                      pow_le_pow_left₀ (abs_nonneg _) (hX_bdd n j hj' ω) 3)
              _ = (3 / Real.sqrt n) ^ (3 : ℕ) := by simp
        _ = 27 / Real.sqrt n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow,
              show Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n by
                rw [pow_succ, Real.sq_sqrt hn_pos.le]]
            field_simp [hn_pos.ne', hsqrt_pos.ne']; norm_num
    have h1d := tendstoInDistribution_sum_of_lyapunov (δ := 1) zero_lt_one
      (fun n j _ ↦ (hX_meas n j).aestronglyMeasurable) hint_pow hlyap hindep hmean hvar
      (HasLaw.id (μ := gaussianReal 0 (2 : ℝ≥0)))
    have h2d := h1d.continuous_comp continuous_toLp_one_main
    have hzero_lp : (toLp 2 ![0] : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i; fin_cases i; simp
    have hmap2 : (gaussianReal 0 (2 : ℝ≥0)).map
        (fun t : ℝ ↦ (toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) = M.map id := by
      have hm := map_toLp_one_gaussianReal_main 0 (2 : ℝ≥0)
      simpa [M, S_ineff, hzero_lp] using hm
    have hpm : (⟨(gaussianReal 0 (2 : ℝ≥0)).map
        ((fun t : ℝ ↦ (toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))) ∘ id), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) = ⟨M.map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simpa [Function.comp_id] using hmap2)
    have hmeas_lhs (n : ℕ) : AEMeasurable (fun ω : Fin n → Obs Bool ↦ Real.sqrt n •
        (toLp 2 ![phiTilde n ω] - toLp 2 ![lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h))
          (r_sub (θ₀ + (Real.sqrt n)⁻¹ • h)) (g_sub (θ₀ + (Real.sqrt n)⁻¹ • h))]))
        (P_sub n (θ₀ + (Real.sqrt n)⁻¹ • h)) := by
      have hphi_meas : Measurable (phiTilde n) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_scoreWitnessFn.add measurable_orthWitnessFn).comp
            (measurable_pi_apply i)).const_mul _
      exact ((continuous_toLp_one_main.measurable.comp hphi_meas).sub measurable_const).const_smul
        (Real.sqrt n) |>.aemeasurable
    have hev_eq : ∀ᶠ n in atTop,
        (fun ω : Fin n → Obs Bool ↦ Real.sqrt n •
          (toLp 2 ![phiTilde n ω] - toLp 2 ![lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h))
            (r_sub (θ₀ + (Real.sqrt n)⁻¹ • h)) (g_sub (θ₀ + (Real.sqrt n)⁻¹ • h))])) =
          fun ω ↦ toLp 2 ![∑ j ∈ Finset.range n, X n j ω] := by
      filter_upwards [eventually_ge_atTop 1,
        tendsto_sqrt_natCast_atTop_main.eventually_ge_atTop |h 0|] with n hn1 hnge
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hle1 : |(θ₀ + (Real.sqrt n)⁻¹ • h) 0| ≤ 1 := by
        simp only [θ₀, zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hsqrt_pos)]
        rw [inv_mul_le_iff₀ hsqrt_pos]; simpa using hnge
      have hμ_eq : μ_eff n = (θ₀ + (Real.sqrt n)⁻¹ • h) 0 := by
        rw [← hθ_eq n]; exact ite_eq_left_iff.mpr (fun h_abs ↦ absurd hle1 h_abs)
      have hL_eq : lateFunctional (Q (θ₀ + (Real.sqrt n)⁻¹ • h)) r₀ g₀ = μ_eff n := by
        rw [hμ_eq]
        simpa [Q] using (lateFunctional_linearPerturb_fourPoint
          ((θ₀ + (Real.sqrt n)⁻¹ • h) 0)).trans
            (ite_eq_left_iff.mpr (fun h_abs ↦ absurd hle1 h_abs))
      ext ω i; fin_cases i
      dsimp only [r_sub, g_sub]; rw [hL_eq]
      change Real.sqrt n * (phiTilde n ω - μ_eff n) = ∑ j ∈ Finset.range n, X n j ω
      have hsum : ∑ j ∈ Finset.range n, X n j ω =
          (Real.sqrt n)⁻¹ * ∑ i : Fin n,
            (scoreWitnessFn (ω i) + orthWitnessFn (ω i) - μ_eff n) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j ↦ X n j ω)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [X, k.isLt]
      dsimp only [phiTilde]
      rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, mul_sub, ← mul_assoc,
        show Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ from
          calc Real.sqrt n * (n : ℝ)⁻¹
            _ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
                congr 2; exact (Real.mul_self_sqrt hn_pos.le).symm
            _ = (Real.sqrt n)⁻¹ := by
                rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul],
        show Real.sqrt n * μ_eff n = (Real.sqrt n)⁻¹ * ((n : ℝ) * μ_eff n) from
          calc Real.sqrt n * μ_eff n
            _ = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n * μ_eff n) := by
                rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
            _ = (Real.sqrt n)⁻¹ * ((n : ℝ) * μ_eff n) := by
                rw [Real.mul_self_sqrt hn_pos.le]]
    refine ⟨hmeas_lhs, aemeasurable_id, ?_⟩
    have ht_rhs := hpm ▸ h2d.tendsto
    refine ht_rhs.congr' ?_
    filter_upwards [hev_eq] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    rw [hn]; rfl
  have hM_lp : MemLp id 2 M := IsGaussian.memLp_two_id
  have heff : (J * I₀_mat⁻¹ * J.transpose) 0 0 = asympVar P₀ m₀ r₀ g₀ := by
    rw [hasymp]; simp [J, I₀_mat]
  have hcovM : TauCeti.covMatrix M 0 0 = 2 := by
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_ineff_psd]
    simp [S_ineff]
  have hne : asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0 := by
    rw [hasymp, hcovM]; norm_num
  have hsTilde_nonneg (n : ℕ) (ω : Fin n → Obs Bool) : 0 ≤ sTilde n ω := Real.sqrt_nonneg 2
  have hs_conv : TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0) := by
    have heq : (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0) = fun _ _ ↦ (0 : ℝ) := by
      ext n ω; dsimp [sTilde]; rw [hcovM, Real.sq_sqrt (by norm_num), sub_self]
    rw [heq]; exact hzero_conv
  have hthm1 := theorem1_scoreConfSet_asymptotic_wald_equiv hnuis hc_m hm₀_pos hmHat_pos
    hY_bdd hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hgHat_meas
    hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv hμ_a_ne hσ₀_pos
    (by norm_num : (0 : ℝ) < z)
  have hcor1 := corollary1_diam_scoreConfSet_lt_wald (phiTilde := phiTilde) hnuis hc_m hm₀_pos
    hmHat_pos hY_bdd hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas
    hgHat_meas hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv hμ_a_ne
    hσ₀_pos (by norm_num : (0 : ℝ) < z) hQ₀ hm_sub₀ hr_sub₀ hg_sub₀ hnuis_sub hP_sub₀
    hP_sub_ident hP_sub_indep hLAN hI₀ hψ_dir hReg hM_lp heff hne hsTilde_nonneg hs_conv
  exact ⟨hnt_obs, hnt_euc, P₀, hP₀, P, hP, O, ξ, mHat, rHat, gHat, m₀, r₀, g₀, c_m, C_Y, z,
    Q, hQ, m_sub, r_sub, g_sub, P_sub, hP_sub, θ₀, Δ_lan, Λ_lan, I₀_mat, J, M, hM,
    phiTilde, sTilde,
    hnuis, hc_m, hm₀_pos, hmHat_pos, hY_bdd, hO_meas, hO_ident, hO_indep, hξ_meas,
    hmHat_meas, hrHat_meas, hgHat_meas, hmHat_memLp, hrHat_memLp, hgHat_memLp, hSplit,
    hm_conv, hr_conv, hg_conv, hμ_a_ne, hσ₀_pos, by norm_num, hQ₀, hm_sub₀, hr_sub₀, hg_sub₀,
    hnuis_sub, hP_sub₀, hP_sub_ident, hP_sub_indep, hLAN, hI₀, hψ_dir, hReg, hM_lp, heff, hne,
    hsTilde_nonneg, hs_conv, hthm1, hcor1⟩

end FixedLawMainTheorems

end Papers.arxiv_2506_10449

end
