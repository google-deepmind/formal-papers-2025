module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v1),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2510_05930.FlowMatching
public import Papers.arxiv_2510_05930.FokkerPlanckDirichlet
public import Papers.arxiv_2510_05930.MarginalFokkerPlanckKernel

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Marginal Fokker–Planck Positivity, Bayes Marginalization, and Mixture Integrability

This module establishes pointwise strict positivity of `marginalDensity`, exact cancellation
identities for `marginalDrift` and `marginalDiffusion`, identification of `marginalPath` and
Bayes conditional expectations `\mathbb{E}_\nu[X_1 \mid X_t]` and
`\mathbb{E}_\nu[\dot{\Sigma}_t(X_1) \mid X_t]` (`\ref{eq:diffusion}`, Section 3.1 L266 and
Appendix D L875–884 of `arXiv:2510.05930v1`), and integrability lemmas for domination bounds and
empirical Dirac mixtures, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_05930.marginalDensity_pos`, `marginalDrift_mul_marginalDensity`,
  `marginalDiffusion_mul_marginalDensity`: positivity of `p_t(x)` on `[0, 1)` and exact
  cancellation with `p_t(x)`.
- `Papers.arxiv_2510_05930.isProbabilityMeasure_bayesJointMeasure_cdcCondKernel`,
  `marginalPath_cdcCondPath_eq_map_snd`, `bayes_marginalDrift_marginalDiffusion_eq`: links
  `marginalPath` of `cdcCondPath`, `bayesJointMeasure`, `marginalDensity`, and `condDistrib`.
- `Papers.arxiv_2510_05930.integrable_cdcCondKernel`, `integrable_id_of_mul_nonneg`,
  `integrable_one_add_of_mul_nonneg`, `integral_empiricalMeasure`: kernel integrability,
  polynomial-growth extraction, and empirical-measure integration.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

section PositivityAndBayes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `t ∈ [0, 1)` and measurable `Γ`, the conditional kernel `cdcCondKernel Γ t · y` is
integrable against any finite measure `ν`. -/
theorem integrable_cdcCondKernel {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (y : ι → ℝ) :
    Integrable (fun x₁ ↦ cdcCondKernel Γ t x₁ y) ν := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (1 - t) ^ (-(Fintype.card ι : ℝ))
  refine Integrable.of_bound (measurable_cdcCondKernel_left hΓm t y).aestronglyMeasurable C
    (ae_of_all ν fun x₁ ↦ ?_)
  have hbd := cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ y
    (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
  rw [Real.norm_eq_abs, abs_of_pos hbd.1]
  exact hbd.2

/-- For every `t ∈ [0, 1)`, measurable `Γ`, and probability measure `ν`, the marginal density
`marginalDensity ν Γ t y` is strictly positive everywhere on `ι → ℝ`. -/
theorem marginalDensity_pos {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (y : ι → ℝ) :
    0 < marginalDensity ν Γ t y := by
  rw [marginalDensity_apply]
  have hint := integrable_cdcCondKernel (ν := ν) hΓm ht0 ht1 y
  have hnn : ∀ x₁, 0 ≤ cdcCondKernel Γ t x₁ y := fun x₁ ↦
    (cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ y
      (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).1.le
  refine (integral_pos_iff_support_of_nonneg hnn hint).2 ?_
  have hsupp : Function.support (fun x₁ ↦ cdcCondKernel Γ t x₁ y) = Set.univ := by
    ext x₁
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ y
      (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).1.ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma integrable_cdcCondKernel_smul_id {ν : Measure (ι → ℝ)}
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hint_id : Integrable id ν) (y : ι → ℝ) :
    Integrable (fun x₁ ↦ cdcCondKernel Γ t x₁ y • x₁) ν := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (1 - t) ^ (-(Fintype.card ι : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  refine (hint_id.norm.const_mul C).mono
    ((measurable_cdcCondKernel_left hΓm t y).smul measurable_id).aestronglyMeasurable
    (ae_of_all ν fun x₁ ↦ ?_)
  have hbd := cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ y
    (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC_nn (norm_nonneg (id x₁))), norm_smul,
    Real.norm_eq_abs, abs_of_pos hbd.1]
  exact mul_le_mul_of_nonneg_right hbd.2 (norm_nonneg x₁)

private lemma integrable_cdcCondKernel_mul_deriv_fun {ν : Measure (ι → ℝ)}
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hint_frob : Integrable (fun x₁ ↦ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) ν)
    (y : ι → ℝ) :
    Integrable (fun x₁ q r ↦ cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t q r) ν := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (1 - t) ^ (-(Fintype.card ι : ℝ))
  let D : ℝ := 12 * (Fintype.card ι : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hD_nn : 0 ≤ D := by positivity
  have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : Measurable (fun x₁ q r ↦ cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t q r) := by
    refine Measurable.of_eval fun q ↦ Measurable.of_eval fun r ↦ ?_
    exact (measurable_cdcCondKernel_left hΓm t y).mul
      ((Matrix.measurable_apply (i := q) (j := r)).comp (measurable_cdcCondCovDeriv hΓm t))
  refine (hint_frob.const_mul (C * D)).mono hm.aestronglyMeasurable (ae_of_all ν fun x₁ ↦ ?_)
  have hbd := cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ y
    (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
  have hpi : ‖fun q r ↦ cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t q r‖ ≤
      C * (D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hbd.1]
    exact mul_le_mul hbd.2 (norm_cdcCondCovDeriv_le ht_abs q r) (abs_nonneg _) (by positivity)
  have hrhs : ‖C * D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)‖ =
      C * (D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  rw [hrhs]
  exact hpi

private lemma integrable_cdcCondCovDeriv_fun {ν : Measure (ι → ℝ)}
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hint_frob : Integrable (fun x₁ ↦ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) ν) :
    Integrable (fun x₁ q r ↦ cdcCondCovDeriv (Γ x₁) t q r) ν := by
  let D : ℝ := 12 * (Fintype.card ι : ℝ)
  have hD_nn : 0 ≤ D := by positivity
  have ht_abs : |t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : Measurable (fun x₁ q r ↦ cdcCondCovDeriv (Γ x₁) t q r) := by
    refine Measurable.of_eval fun q ↦ Measurable.of_eval fun r ↦ ?_
    exact (Matrix.measurable_apply (i := q) (j := r)).comp (measurable_cdcCondCovDeriv hΓm t)
  refine (hint_frob.const_mul D).mono hm.aestronglyMeasurable (ae_of_all ν fun x₁ ↦ ?_)
  have hpi : ‖fun q r ↦ cdcCondCovDeriv (Γ x₁) t q r‖ ≤
      D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    rw [Real.norm_eq_abs]
    exact norm_cdcCondCovDeriv_le ht_abs q r
  have hrhs : ‖D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)‖ =
      D * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) :=
    abs_of_nonneg (by positivity)
  rwa [hrhs]

/-- Exact cancellation `u_t(y)_\alpha p_t(y) = \int x_{1,\alpha} p_t(y \mid x_1)\,\nu(dx_1)`
everywhere on `ι → ℝ`. -/
theorem marginalDrift_mul_marginalDensity {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hint_id : Integrable id ν) (y : ι → ℝ) (α : ι) :
    marginalDrift ν Γ t y α * marginalDensity ν Γ t y =
      ∫ x₁, x₁ α * cdcCondKernel Γ t x₁ y ∂ν := by
  have hp_pos : 0 < marginalDensity ν Γ t y := marginalDensity_pos hΓm ht0 ht1 y
  have hint := integrable_cdcCondKernel_smul_id hΓm ht0 ht1 hint_id y
  have hproj : (∫ x₁, cdcCondKernel Γ t x₁ y • x₁ ∂ν) α =
      ∫ x₁, (cdcCondKernel Γ t x₁ y • x₁) α ∂ν :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) α).integral_comp_comm hint).symm
  rw [marginalDrift_apply, Pi.smul_apply, smul_eq_mul, hproj]
  calc ((marginalDensity ν Γ t y)⁻¹ * ∫ x₁, (cdcCondKernel Γ t x₁ y • x₁) α ∂ν) *
        marginalDensity ν Γ t y
      = ((marginalDensity ν Γ t y)⁻¹ * marginalDensity ν Γ t y) *
          ∫ x₁, (cdcCondKernel Γ t x₁ y • x₁) α ∂ν := by ring
    _ = ∫ x₁, cdcCondKernel Γ t x₁ y * x₁ α ∂ν := by
        rw [inv_mul_cancel₀ hp_pos.ne', one_mul]; rfl
    _ = ∫ x₁, x₁ α * cdcCondKernel Γ t x₁ y ∂ν := by
        refine integral_congr_ae (ae_of_all ν fun x₁ ↦ mul_comm _ _)

/-- Exact cancellation `A_t(y)_{\alpha\beta} p_t(y) = \int (\dot{\Sigma}_t)_{\alpha\beta}
p_t(y \mid x_1)\,\nu(dx_1)` everywhere on `ι → ℝ`. -/
theorem marginalDiffusion_mul_marginalDensity {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (y : ι → ℝ) (α β : ι) :
    marginalDiffusion ν Γ t y α β * marginalDensity ν Γ t y =
      ∫ x₁, cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ y ∂ν := by
  have hp_pos : 0 < marginalDensity ν Γ t y := marginalDensity_pos hΓm ht0 ht1 y
  rw [marginalDiffusion_apply]
  calc ((marginalDensity ν Γ t y)⁻¹ *
          ∫ x₁, cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t α β ∂ν) *
        marginalDensity ν Γ t y
      = ((marginalDensity ν Γ t y)⁻¹ * marginalDensity ν Γ t y) *
          ∫ x₁, cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t α β ∂ν := by ring
    _ = ∫ x₁, cdcCondKernel Γ t x₁ y * cdcCondCovDeriv (Γ x₁) t α β ∂ν := by
        rw [inv_mul_cancel₀ hp_pos.ne', one_mul]
    _ = ∫ x₁, cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ y ∂ν := by
        refine integral_congr_ae (ae_of_all ν fun x₁ ↦ mul_comm _ _)

/-- The Bayes joint measure `bayesJointMeasure ν volume (cdcCondKernel Γ t)` is a probability
measure for every probability measure `ν`, measurable `Γ`, and `t ∈ [0, 1)`. -/
theorem isProbabilityMeasure_bayesJointMeasure_cdcCondKernel {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsProbabilityMeasure (bayesJointMeasure ν volume (cdcCondKernel Γ t)) :=
  isProbabilityMeasure_bayesJointMeasure (measurable_uncurry_cdcCondKernel hΓm t) fun x₁ ↦ by
    simp_rw [cdcCondKernel_apply]
    exact lintegral_gaussDensityCoord_eq_one (fun i ↦ t * x₁ i)
      (posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1)

/-- Connects `marginalPath` (`FlowMatching.lean`) of `cdcCondPath` pushed forward to coordinate
space `ι → ℝ` with `bayesJointMeasure` and `marginalDensity`. -/
theorem marginalPath_cdcCondPath_eq_map_snd {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    marginalPath ν (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
      (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd ∧
      (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
        volume.withDensity (fun x ↦ ENNReal.ofReal (marginalDensity ν Γ t x)) := by
  have hk_meas := measurable_uncurry_cdcCondKernel hΓm t
  have hk_nn : ∀ x₁ x, 0 ≤ cdcCondKernel Γ t x₁ x := fun x₁ x ↦
    (cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ x
      (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).1.le
  have hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (cdcCondKernel Γ t x₁ x) ∂volume = 1 := fun x₁ ↦ by
    simp_rw [cdcCondKernel_apply]
    exact lintegral_gaussDensityCoord_eq_one (fun i ↦ t * x₁ i)
      (posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1)
  have hmap_snd : (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd =
      volume.withDensity (fun x ↦ ENNReal.ofReal (marginalDensity ν Γ t x)) := by
    rw [marginalDensity_def]
    exact map_snd_bayesJointMeasure hk_meas hk_nn hk_int1
  have hcond_eq : ∀ x₁ : ι → ℝ,
      (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp =
        volume.withDensity (fun x ↦ ENNReal.ofReal (cdcCondKernel Γ t x₁ x)) := fun x₁ ↦ by
    have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) volume volume :=
      PiLp.volume_preserving_toLp ι
    have hpd : (cdcCondCov (Γ x₁) t).PosDef := posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1
    have hmean : t • WithLp.toLp 2 x₁ = WithLp.toLp 2 (fun i ↦ t * x₁ i) := rfl
    rw [cdcCondPath_def, hmean, TauCeti.Probability.multivariateGaussian_eq_withDensity hpd]
    ext s hs
    have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
      (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable
    have hm_pdf : Measurable (TauCeti.Probability.multivariateGaussianPDF
        (WithLp.toLp 2 (fun i ↦ t * x₁ i)) (cdcCondCov (Γ x₁) t)) :=
      TauCeti.Probability.measurable_multivariateGaussianPDF _ _
    rw [Measure.map_apply hof hs, withDensity_apply _ (hs.preimage hof),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hof), ← lintegral_indicator hs]
    have hcomp_eq : (fun x : ι → ℝ ↦
          (WithLp.ofLp ⁻¹' s).indicator (TauCeti.Probability.multivariateGaussianPDF
            (WithLp.toLp 2 (fun i ↦ t * x₁ i)) (cdcCondCov (Γ x₁) t)) (WithLp.toLp 2 x)) =
        fun x ↦ s.indicator (fun y ↦ ENNReal.ofReal (cdcCondKernel Γ t x₁ y)) x := by
      funext x
      by_cases hx : x ∈ s
      · have hx' : WithLp.toLp 2 x ∈ WithLp.ofLp ⁻¹' s := hx
        simp [hx, hx', TauCeti.Probability.multivariateGaussianPDF_def, cdcCondKernel_apply,
          gaussDensityCoord_apply]
      · have hx' : WithLp.toLp 2 x ∉ WithLp.ofLp ⁻¹' s := hx
        simp [hx, hx']
    rw [← hcomp_eq]
    exact (hmp.lintegral_comp (hm_pdf.indicator (hs.preimage hof))).symm
  have hbind : marginalPath ν
        (fun x₁ ↦ (cdcCondPath (Γ x₁) t (WithLp.toLp 2 x₁)).map WithLp.ofLp) =
      (bayesJointMeasure ν volume (cdcCondKernel Γ t)).map Prod.snd := by
    rw [marginalPath_def]
    simp_rw [hcond_eq]
    have hmeas_k : Measurable
        (fun x₁ ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (cdcCondKernel Γ t x₁ x))) := by
      rw [Measure.measurable_measure]
      intro s hs
      simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      exact Measurable.lintegral_prod_right'
        ((ENNReal.measurable_ofReal.comp hk_meas).indicator (hs.preimage measurable_snd))
    ext s hs
    rw [Measure.bind_apply hs hmeas_k.aemeasurable, Measure.map_apply measurable_snd hs,
      bayesJointMeasure_def, withDensity_apply _ (hs.preimage measurable_snd)]
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set (ι → ℝ)) ×ˢ s := by ext z; simp
    have hprod_eq := setLIntegral_prod
      (f := fun z : (ι → ℝ) × (ι → ℝ) ↦ ENNReal.ofReal (cdcCondKernel Γ t z.1 z.2))
      (s := (Set.univ : Set (ι → ℝ))) (t := s) (μ := ν) (ν := volume)
      ((ENNReal.measurable_ofReal.comp hk_meas).aemeasurable.mono_measure Measure.restrict_le_self)
    rw [hpre, hprod_eq, Measure.restrict_univ]
    refine lintegral_congr fun x₁ ↦ ?_
    rw [withDensity_apply _ hs]
  exact ⟨hbind, hmap_snd⟩

private lemma integral_smul_cdcCondCovDeriv_apply {ν : Measure (ι → ℝ)}
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hint_frob : Integrable (fun x₁ ↦ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) ν)
    (x : ι → ℝ) (q r : ι) :
    (∫ x₁, cdcCondKernel Γ t x₁ x • fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b ∂ν) q r =
      ∫ x₁, cdcCondKernel Γ t x₁ x * cdcCondCovDeriv (Γ x₁) t q r ∂ν := by
  have hint_qr : Integrable
      (fun x₁ ↦ cdcCondKernel Γ t x₁ x • fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b) ν := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      integrable_cdcCondKernel_mul_deriv_fun hΓm ht0 ht1 hint_frob x
  have h1 : (∫ x₁, cdcCondKernel Γ t x₁ x • fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b ∂ν) q =
      ∫ x₁, (cdcCondKernel Γ t x₁ x • fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b) q ∂ν :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → ℝ) q).integral_comp_comm
      hint_qr).symm
  have hint_q : Integrable (fun x₁ ↦
      (cdcCondKernel Γ t x₁ x • fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b) q) ν :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → ℝ) q).integrable_comp hint_qr
  have h2 : (∫ x₁, (cdcCondKernel Γ t x₁ x • fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b) q ∂ν) r =
      ∫ x₁, cdcCondKernel Γ t x₁ x * cdcCondCovDeriv (Γ x₁) t q r ∂ν :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) r).integral_comp_comm hint_q).symm
  exact (congrFun h1 r).trans h2

/-- Identifies `marginalDrift` and `marginalDiffusion` (`\ref{eq:diffusion}`, L875–884) as the
Bayes conditional expectations `\mathbb{E}_\nu[X_1 \mid X_t]` and
`\mathbb{E}_\nu[\dot{\Sigma}_t(X_1) \mid X_t]` via `bayes_condExp_cdcCondCov_eq`. -/
theorem bayes_marginalDrift_marginalDiffusion_eq {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hint_id : Integrable id ν)
    (hint_frob : Integrable (fun x₁ ↦ 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2) ν)
    {P : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure P]
    (hP : P = bayesJointMeasure ν volume (cdcCondKernel Γ t)) :
    (P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
        fun z ↦ marginalDrift ν Γ t z.2) ∧
      (P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
          MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
        fun z q r ↦ marginalDiffusion ν Γ t z.2 q r) ∧
      (∀ᵐ x ∂volume, marginalDrift ν Γ t x =
        ∫ x₁, x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P x)) ∧
      (∀ᵐ x ∂volume, (fun q r ↦ marginalDiffusion ν Γ t x q r) =
        ∫ x₁, (fun q r ↦ cdcCondCovDeriv (Γ x₁) t q r) ∂
          (ProbabilityTheory.condDistrib Prod.fst Prod.snd P x)) := by
  have hk_meas := measurable_uncurry_cdcCondKernel hΓm t
  have hk_nn : ∀ x₁ x, 0 ≤ cdcCondKernel Γ t x₁ x := fun x₁ x ↦
    (cdcCondKernel_le_of_lower Γ (sub_pos.mpr ht1) x₁ x
      (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).1.le
  have hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (cdcCondKernel Γ t x₁ x) ∂volume = 1 := fun x₁ ↦ by
    simp_rw [cdcCondKernel_apply]
    exact lintegral_gaussDensityCoord_eq_one (fun i ↦ t * x₁ i)
      (posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1)
  have hmap_ac : P.map Prod.snd ≪ volume := by
    rw [hP, map_snd_bayesJointMeasure hk_meas hk_nn hk_int1]
    exact withDensity_absolutelyContinuous _ _
  have hb1 := @bayes_condExp_cdcCondCov_eq ι (ι → ℝ) _ _ _ _ _ ν _ Γ hΓm t ht0 ht1 id
    stronglyMeasurable_id hint_id
  rcases hb1 with ⟨_, condMean1, _, hcond1, hae1⟩
  have hF2_meas : Measurable (fun x₁ q r ↦ cdcCondCovDeriv (Γ x₁) t q r) := by
    refine Measurable.of_eval fun q ↦ Measurable.of_eval fun r ↦ ?_
    exact (Matrix.measurable_apply (i := q) (j := r)).comp (measurable_cdcCondCovDeriv hΓm t)
  have hF2_int : Integrable (fun x₁ q r ↦ cdcCondCovDeriv (Γ x₁) t q r) ν :=
    integrable_cdcCondCovDeriv_fun hΓm ht0 ht1 hint_frob
  have hb2 := @bayes_condExp_cdcCondCov_eq ι (ι → ι → ℝ) _ _ _ _ _ ν _ Γ hΓm t ht0 ht1
    (fun x₁ q r ↦ cdcCondCovDeriv (Γ x₁) t q r) hF2_meas.stronglyMeasurable hF2_int
  rcases hb2 with ⟨_, condMean2, _, hcond2, hae2⟩
  have hcd1 := @bayes_condExp_density_smul_eq (ι → ℝ) (ι → ℝ) (ι → ℝ) _ _ _ _ _ _ _ ν _
    volume _ (cdcCondKernel Γ t) hk_meas hk_nn hk_int1 P _ hP id stronglyMeasurable_id
    hint_id
  have hcd2 := @bayes_condExp_density_smul_eq (ι → ℝ) (ι → ℝ) (ι → ι → ℝ) _ _ _ _ _ _ _ ν _
    volume _ (cdcCondKernel Γ t) hk_meas hk_nn hk_int1 P _ hP
    (fun x₁ q r ↦ cdcCondCovDeriv (Γ x₁) t q r) hF2_meas.stronglyMeasurable hF2_int
  have hdrift_ae : condMean1 =ᵐ[volume] marginalDrift ν Γ t := by
    filter_upwards [hae1] with x hx
    rw [hx.2, marginalDrift_apply, marginalDensity_apply]
    simp_rw [cdcCondKernel_apply, id_eq]
  have hdiff_ae : condMean2 =ᵐ[volume] fun x q r ↦ marginalDiffusion ν Γ t x q r := by
    filter_upwards [hae2] with x hx
    rw [hx.2]
    ext q r
    change ((∫ x₁, gaussDensityCoord (fun i ↦ t * x₁ i) (cdcCondCov (Γ x₁) t) x ∂ν)⁻¹ •
        ∫ x₁, gaussDensityCoord (fun i ↦ t * x₁ i) (cdcCondCov (Γ x₁) t) x •
          fun a b ↦ cdcCondCovDeriv (Γ x₁) t a b ∂ν) q r =
      marginalDiffusion ν Γ t x q r
    simp_rw [← cdcCondKernel_apply]
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      integral_smul_cdcCondCovDeriv_apply hΓm ht0 ht1 hint_frob x q r,
      marginalDiffusion_apply, marginalDensity_apply]
  have hp_cond1 : P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
      fun z ↦ marginalDrift ν Γ t z.2 := by
    have hcm_eq : (fun z : (ι → ℝ) × (ι → ℝ) ↦ condMean1 z.2) =ᵐ[P]
        fun z ↦ marginalDrift ν Γ t z.2 :=
      ae_of_ae_map measurable_snd.aemeasurable (hmap_ac hdrift_ae)
    have hcond1' : P[fun z ↦ z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
        fun z ↦ condMean1 z.2 := by
      simpa only [← cdcCondKernel_apply, ← hP, id_eq] using hcond1
    exact hcond1'.trans hcm_eq
  have hp_cond2 : P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
      fun z q r ↦ marginalDiffusion ν Γ t z.2 q r := by
    have hcm_eq : (fun z : (ι → ℝ) × (ι → ℝ) ↦ condMean2 z.2) =ᵐ[P]
        fun z q r ↦ marginalDiffusion ν Γ t z.2 q r :=
      ae_of_ae_map measurable_snd.aemeasurable (hmap_ac hdiff_ae)
    have hcond2' : P[fun z q r ↦ cdcCondCovDeriv (Γ z.1) t q r |
          MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
        fun z ↦ condMean2 z.2 := by
      simpa only [← cdcCondKernel_apply, ← hP] using hcond2
    exact hcond2'.trans hcm_eq
  have hvol_cd1 : ∀ᵐ x ∂volume, marginalDrift ν Γ t x =
      ∫ x₁, x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P x) := by
    filter_upwards [hcd1.2] with x hx
    have hp_ne : (∫ x₁, cdcCondKernel Γ t x₁ x ∂ν) ≠ 0 := by
      simpa only [← marginalDensity_apply] using (marginalDensity_pos hΓm ht0 ht1 x).ne'
    simp only [id_eq] at hx
    rw [marginalDrift_apply, marginalDensity_apply, ← hx, inv_smul_smul₀ hp_ne]
  have hvol_cd2 : ∀ᵐ x ∂volume, (fun q r ↦ marginalDiffusion ν Γ t x q r) =
      ∫ x₁, (fun q r ↦ cdcCondCovDeriv (Γ x₁) t q r) ∂
        (ProbabilityTheory.condDistrib Prod.fst Prod.snd P x) := by
    filter_upwards [hcd2.2] with x hx
    have hp_ne : (∫ x₁, cdcCondKernel Γ t x₁ x ∂ν) ≠ 0 := by
      simpa only [← marginalDensity_apply] using (marginalDensity_pos hΓm ht0 ht1 x).ne'
    have hsm : (fun q r ↦ marginalDiffusion ν Γ t x q r) =
        (∫ x₁, cdcCondKernel Γ t x₁ x ∂ν)⁻¹ •
          ∫ x₁, cdcCondKernel Γ t x₁ x • fun q r ↦ cdcCondCovDeriv (Γ x₁) t q r ∂ν := by
      ext q r
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        integral_smul_cdcCondCovDeriv_apply hΓm ht0 ht1 hint_frob x q r,
        marginalDiffusion_apply, marginalDensity_apply]
    rw [hsm, ← hx, inv_smul_smul₀ hp_ne]
  exact ⟨hp_cond1, hp_cond2, hvol_cd1, hvol_cd2⟩

end PositivityAndBayes

section GrowthAndEmpirical

/-- Extracts `Integrable id ν` from `(1 + ‖x₁‖^2) * (1 + g x₁) ∈ L¹(ν)` when `g ≥ 0`. -/
theorem integrable_id_of_mul_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} {g : E → ℝ} (hg : ∀ x₁, 0 ≤ g x₁)
    (hdom : Integrable (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + g x₁)) ν) :
    Integrable id ν := by
  refine hdom.mono measurable_id.aestronglyMeasurable (ae_of_all ν fun x₁ ↦ ?_)
  have h1 : ‖id x₁‖ ≤ 1 + ‖x₁‖ ^ 2 := by
    change ‖x₁‖ ≤ 1 + ‖x₁‖ ^ 2
    nlinarith [sq_nonneg (‖x₁‖ - 1 / 2)]
  have h2 : (1 : ℝ) ≤ 1 + g x₁ := le_add_of_nonneg_right (hg x₁)
  have hpos : 0 ≤ (1 + ‖x₁‖ ^ 2) * (1 + g x₁) := by
    exact mul_nonneg (by positivity) (by linarith [hg x₁])
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  exact h1.trans (le_mul_of_one_le_right (by positivity) h2)

/-- Extracts `Integrable (fun x₁ ↦ 1 + g x₁) ν` from `(1 + ‖x₁‖^2) * (1 + g x₁) ∈ L¹(ν)`
when `g` is measurable and nonnegative. -/
theorem integrable_one_add_of_mul_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {ν : Measure E} {g : E → ℝ} (hg_meas : Measurable g) (hg : ∀ x₁, 0 ≤ g x₁)
    (hdom : Integrable (fun x₁ ↦ (1 + ‖x₁‖ ^ 2) * (1 + g x₁)) ν) :
    Integrable (fun x₁ ↦ 1 + g x₁) ν := by
  refine hdom.mono (measurable_const.add hg_meas).aestronglyMeasurable (ae_of_all ν fun x₁ ↦ ?_)
  have h1 : (1 : ℝ) ≤ 1 + ‖x₁‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hnn : 0 ≤ 1 + g x₁ := by linarith [hg x₁]
  have hpos : 0 ≤ (1 + ‖x₁‖ ^ 2) * (1 + g x₁) := mul_nonneg (by positivity) hnn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg hpos]
  exact le_mul_of_one_le_left hnn h1

/-- Bochner integral against a uniform finite empirical measure `N⁻¹ ∑ i, δ_{pts i}`. -/
theorem integral_empiricalMeasure {E V : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {N : ℕ} [NeZero N] (pts : Fin N → E) (f : E → V) :
    ∫ x₁, f x₁ ∂(∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (pts i)) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, f (pts i) := by
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable f (((N : ℝ≥0∞)⁻¹) • Measure.dirac (pts i)) := fun i _ ↦
    (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  rw [integral_finsetSum_measure hint_i]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.smul_sum]

end GrowthAndEmpirical

end Papers.arxiv_2510_05930

end
