module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.LossesAndOptimality

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Bias--Variance Counterexamples, Noise-Prediction Ansatz, and Three-Step Reconstruction

Formalization in Lean 4 under standard Lean axioms of Section 4.4 (Eq. (4.29),
Eq. (4.31)--Eq. (4.34), lines 1057--1065) and Section 4.5
(line 1068) of `reverse_diff.tex`:

1. **Bias--variance counterexamples (`reverse_diff.tex`, lines 1024 and 1032)**: explicit witnesses
   (`erratum1_interval_loss_counterexample`, `erratum1_pointwise_stdGaussian_counterexample`)
   showing that the unconditional variance
   $\mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)]$ can strictly exceed $\ell_{\mathrm{total}}$
   when $\mu_0 = \delta_{(1)}$ and differs strictly from the conditional-variance defect for
   $\mu_0 = \mathcal{N}(0, 1)$.
2. **Noise-prediction ansatz and discrete loss**: `forwardExplicitSample`
   (`hasLaw_forwardExplicitSample`, `map_prod_forwardExplicitSample_eq_ouJointLaw`),
   `originFromNoiseAnsatz`, Eq. (4.30) = Eq. (4.33)
   (`pointwiseTotalLoss_originFromNoiseAnsatz_eq`), `discreteNoiseLoss`, optimal noise predictor
   `ouExpectedNoise`, and optimality/uniqueness (`discreteNoiseLoss_ouExpectedNoise_le`,
   `discreteNoiseLoss_eq_ouExpectedNoise_iff`).
3. **Three-step score reconstruction**: `reconstructedScore_eq` and
   `threeStepScoreReconstruction_eq`.

## Main declarations

* `Papers.arxiv_2501_17054.ouExpectedOrigin_stdGaussian`,
  `Papers.arxiv_2501_17054.erratum1_interval_loss_counterexample`,
  `Papers.arxiv_2501_17054.erratum1_pointwise_stdGaussian_counterexample`.
* `Papers.arxiv_2501_17054.forwardExplicitSample`,
  `Papers.arxiv_2501_17054.hasLaw_forwardExplicitSample`,
  `Papers.arxiv_2501_17054.map_prod_forwardExplicitSample_eq_ouJointLaw`,
  `Papers.arxiv_2501_17054.originFromExplicitSample`,
  `Papers.arxiv_2501_17054.originFromNoiseAnsatz`,
  `Papers.arxiv_2501_17054.pointwise_noise_loss_eq`,
  `Papers.arxiv_2501_17054.integral_prod_originFromNoiseAnsatz_eq`,
  `Papers.arxiv_2501_17054.pointwiseTotalLoss_originFromNoiseAnsatz_eq`.
* `Papers.arxiv_2501_17054.discreteNoiseLoss`,
  `Papers.arxiv_2501_17054.ouExpectedNoise`,
  `Papers.arxiv_2501_17054.ouExpectedNoise_eq`,
  `Papers.arxiv_2501_17054.originFromNoiseAnsatz_ouExpectedNoise`,
  `Papers.arxiv_2501_17054.discreteNoiseLoss_ouExpectedNoise_le`,
  `Papers.arxiv_2501_17054.discreteNoiseLoss_eq_ouExpectedNoise_iff`,
  `Papers.arxiv_2501_17054.reconstructedScore`,
  `Papers.arxiv_2501_17054.reconstructedScore_eq`,
  `Papers.arxiv_2501_17054.threeStepScoreReconstruction_eq`.

## Source correspondence

`reverse_diff.tex`:
* Section 4.4--4.5:
  * Eq. (4.29) (`reverse_diff.tex`, lines 1024 and 1032): `erratum1_interval_loss_counterexample`,
    `erratum1_pointwise_stdGaussian_counterexample`.
  * Eq. (4.31)--Eq. (4.34), lines 1057--1068:
    `forwardExplicitSample`, `originFromNoiseAnsatz`, `pointwiseTotalLoss_originFromNoiseAnsatz_eq`,
    `discreteNoiseLoss`, `ouExpectedNoise`, `discreteNoiseLoss_ouExpectedNoise_le`,
    `discreteNoiseLoss_eq_ouExpectedNoise_iff`, `threeStepScoreReconstruction_eq`.

## Formalization Notes

* In `arXiv:2501.17054` (`reverse_diff.tex`, lines 1024 and 1032, Eq. (4.29)), the
  bias--variance rewriting subtracts the unconditional variance
  $\mathrm{Var}_{t \sim U([0, T_*]),\, X_0 \sim \rho_0}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)]$
  rather than the expected conditional variance
  $\mathbb{E}[c^2(t)\,\|X_0 - \overline{\mathbf{x}}_0(X_t, t)\|^2]$, and line 1032 asserts that
  $\ell_{\mathrm{total}}$ is lower bounded by that unconditional variance. Both claims are refuted
  by `erratum1_interval_loss_counterexample` ($\mu_0 = \delta_{(1)}$ on $[1, 2]$) and
  `erratum1_pointwise_stdGaussian_counterexample` ($\mu_0 = \mathcal{N}(0, 1)$ at $t = 1$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 3. Eq. (4.29) Counterexamples (`reverse_diff.tex`, lines 1024 and 1032) -/

section Erratum1Counterexamples

/-- Exact expected origin for $\mu_0 = \mathcal{N}(0, \mathrm{Id})$:
$\overline{\mathbf{x}}_0(x, t) = \mathrm{e}^{-t} x$ for all `t > 0` and `x : Euc(d)`. -/
theorem ouExpectedOrigin_stdGaussian {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouExpectedOrigin (stdGaussian (Euc(d))) t x = Real.exp (-t) • x := by
  have heq : (fun z ↦ Real.log (ouForwardDensity (stdGaussian (Euc(d))) t z)) =
      fun z ↦ Real.log (multivariateGaussianPDFReal (0 : Euc(d)) 1 z) := by
    ext z; rw [ouForwardDensity_stdGaussian ht z]
  have hgrad := eucGrad_log_ouForwardDensity_eq (stdGaussian (Euc(d))) ht x
  rw [heq, eucGrad_log_multivariateGaussianPDFReal_zero_one d x] at hgrad
  have hsm := congrArg (ouVariance t • ·) hgrad
  rw [smul_neg, smul_smul, mul_inv_cancel₀ (ouVariance_pos ht).ne', one_smul] at hsm
  have h2 : Real.exp (-t) • ouExpectedOrigin (stdGaussian (Euc(d))) t x =
      Real.exp (-2 * t) • x := by
    calc Real.exp (-t) • ouExpectedOrigin (stdGaussian (Euc(d))) t x
        = (Real.exp (-t) • ouExpectedOrigin (stdGaussian (Euc(d))) t x - x) + x := by abel
      _ = -(ouVariance t • x) + x := by rw [← hsm]
      _ = Real.exp (-2 * t) • x := by rw [ouVariance_apply]; module
  have h3 := congrArg (Real.exp t • ·) h2
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    smul_smul, ← Real.exp_add] at h3
  simpa only [show t + -2 * t = -t by ring] using h3

private lemma variance_scoreWeightC_uniformTimeMeasure_pos :
    0 < Var[scoreWeightC; uniformTimeMeasure 1 2] := by
  let μ := uniformTimeMeasure (1 : ℝ) 2
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformTimeMeasure (by norm_num)
  have hc_eq : scoreWeightC = fun t ↦ Real.exp (-t) / (1 - Real.exp (-2 * t)) := by
    ext t; simp [scoreWeightC_apply, ouVariance_apply]
  have hmemLp : MemLp scoreWeightC 2 μ := by
    have hm : Measurable scoreWeightC := by rw [hc_eq]; fun_prop
    refine MemLp.of_bound hm.aestronglyMeasurable (scoreWeightC 1) ?_
    have hempty : {x : ℝ | ¬‖scoreWeightC x‖ ≤ scoreWeightC 1} ∩ Ioc 1 2 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ⟨hnot, ht1, _⟩; apply hnot
      rw [Real.norm_of_nonneg (scoreWeightC_pos (lt_trans zero_lt_one ht1)).le]
      exact (strictAntiOn_scoreWeightC zero_lt_one (lt_trans zero_lt_one ht1) ht1).le
    rw [ae_iff,
      show μ = (ENNReal.ofReal (2 - 1 : ℝ)⁻¹) • volume.restrict (Ioc 1 2) from
        uniformTimeMeasure_def 1 2,
      smul_apply, Measure.restrict_apply' measurableSet_Ioc, hempty, measure_empty, smul_zero]
  refine lt_of_le_of_ne (variance_nonneg _ _) (fun hzero ↦ ?_)
  have hae := ae_eq_integral_of_variance_eq_zero hmemLp hzero.symm
  have h_ex (a b : ℝ) (hab : a < b) (ha1 : 1 ≤ a) (hb2 : b ≤ 2) :
      ∃ t ∈ Ioo a b, scoreWeightC t = μ[scoreWeightC] := by
    by_contra hnone; push Not at hnone
    have hpos : 0 < μ (Ioo a b) := by
      have hsub : Ioo a b ⊆ Ioc 1 2 := fun x hx ↦ ⟨lt_of_le_of_lt ha1 hx.1, hx.2.le.trans hb2⟩
      rw [show μ = uniformTimeMeasure 1 2 from rfl, uniformTimeMeasure_def, smul_apply,
        Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
        Real.volume_Ioo, smul_eq_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by norm_num)), ENNReal.ofReal_pos]
      exact mul_pos (inv_pos.mpr (by norm_num)) (sub_pos.mpr hab)
    exact hpos.ne' (measure_mono_null (fun t ht ↦ hnone t ht) (ae_iff.mp hae))
  obtain ⟨t₁, ht₁, h1⟩ := h_ex 1 (3 / 2) (by norm_num) le_rfl (by norm_num)
  obtain ⟨t₂, ht₂, h2⟩ := h_ex (3 / 2) 2 (by norm_num) (by norm_num) le_rfl
  linarith [strictAntiOn_scoreWeightC (lt_trans zero_lt_one ht₁.1)
    (lt_trans (by norm_num) ht₂.1) (ht₁.2.trans ht₂.1)]

/-- Interval Dirac counterexample refuting the naive unconditional variance term in the
bias--variance decomposition on `[1, 2]`: for $\mu_0 = \delta_{e_0}$ and
$\overline{\mathbf{x}}_\theta = \overline{\mathbf{x}}_0 \equiv e_0$, $\ell = 0$ and
$\ell_{\mathrm{total}} = 0$ whereas $\mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)] > 0$. -/
theorem erratum1_interval_loss_counterexample :
    let x₀ : Euc(1) := EuclideanSpace.single 0 (1 : ℝ)
    let μ₀ : Measure (Euc(1)) := Measure.dirac x₀
    let xbar_θ : Euc(1) → ℝ → Euc(1) := fun x t ↦ ouExpectedOrigin μ₀ t x
    let varTerm : ℝ := Var[fun t ↦ scoreWeightC t * (ouExpectedOrigin μ₀ t x₀) 0;
      uniformTimeMeasure 1 2]
    (∀ t > 0, ∀ x : Euc(1), ouExpectedOrigin μ₀ t x = x₀) ∧
    intervalOriginLoss μ₀ 1 2 xbar_θ = 0 ∧
    intervalTotalLoss μ₀ 1 2 xbar_θ = 0 ∧
    0 < varTerm ∧
    intervalOriginLoss μ₀ 1 2 xbar_θ ≠ intervalTotalLoss μ₀ 1 2 xbar_θ - varTerm ∧
    intervalTotalLoss μ₀ 1 2 xbar_θ < varTerm := by
  intro x₀ μ₀ xbar_θ varTerm
  have heo : ∀ t > 0, ∀ x : Euc(1), ouExpectedOrigin μ₀ t x = x₀ :=
    fun t ht x ↦ ouExpectedOrigin_dirac x₀ ht x
  have h_orig : intervalOriginLoss μ₀ 1 2 xbar_θ = 0 := by
    simp [intervalOriginLoss_def, pointwiseOriginLoss_def, xbar_θ]
  have h_tot : intervalTotalLoss μ₀ 1 2 xbar_θ = 0 := by
    have hpt : ∀ t ∈ Ioc (1 : ℝ) 2, pointwiseTotalLoss μ₀ xbar_θ t = 0 := by
      intro t ht_mem
      have ht : 0 < t := lt_trans zero_lt_one ht_mem.1
      have h_fst_null : (ouJointLaw μ₀ t) {p : Euc(1) × Euc(1) | ¬ p.1 = x₀} = 0 := by
        have hpre : {p : Euc(1) × Euc(1) | ¬ p.1 = x₀} = Prod.fst ⁻¹' ({x₀}ᶜ) := rfl
        rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton x₀).compl,
          ← Measure.fst, ouJointLaw_fst]
        simp [μ₀]
      have h_ae : (fun p : Euc(1) × Euc(1) ↦ ‖xbar_θ p.2 t - p.1‖ ^ 2) =ᵐ[ouJointLaw μ₀ t] 0 := by
        filter_upwards [(ae_iff (p := fun p ↦ p.1 = x₀)).mpr h_fst_null] with p hp
        dsimp only [Pi.zero_apply, xbar_θ]; rw [hp, heo t ht p.2, sub_self, norm_zero, sq, mul_zero]
      rw [pointwiseTotalLoss_def, integral_congr_ae h_ae]; simp
    rw [intervalTotalLoss_def, setIntegral_eq_zero_of_forall_eq_zero hpt, mul_zero]
  have h_var_eq : varTerm = Var[scoreWeightC; uniformTimeMeasure 1 2] := by
    refine variance_congr ?_
    have hempty : {x : ℝ | ¬scoreWeightC x * (ouExpectedOrigin μ₀ x x₀) 0 = scoreWeightC x} ∩
        Ioc 1 2 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ⟨hne, ht1, _⟩; apply hne
      rw [heo t (lt_trans zero_lt_one ht1) x₀]; simp [x₀]
    rw [EventuallyEq, ae_iff, uniformTimeMeasure_def, smul_apply,
      Measure.restrict_apply' measurableSet_Ioc, hempty, measure_empty, smul_zero]
  have h_var_pos : 0 < varTerm := h_var_eq ▸ variance_scoreWeightC_uniformTimeMeasure_pos
  exact ⟨heo, h_orig, h_tot, h_var_pos, by linarith, by linarith⟩

/-- Fixed-time Gaussian counterexample refuting the naive unconditional variance term in the
bias--variance decomposition: for $\mu_0 = \mathcal{N}(0, 1)$ at $t = 1$ and the Bayes-optimal
predictor $\overline{\mathbf{x}}_\theta = \overline{\mathbf{x}}_0$, $\ell = 0$ whereas
$\ell_{\mathrm{total}} - \mathrm{Var}[c(1)\,\overline{\mathbf{x}}_0(X_1)] =
c(1)^2(1 - 2\mathrm{e}^{-2}) > 0$. -/
theorem erratum1_pointwise_stdGaussian_counterexample :
    let μ₀ : Measure (Euc(1)) := stdGaussian (Euc(1))
    let xbar_θ : Euc(1) → ℝ → Euc(1) := fun x t ↦ ouExpectedOrigin μ₀ t x
    let varTerm : ℝ := Var[fun x : Euc(1) ↦ scoreWeightC 1 * (ouExpectedOrigin μ₀ 1 x) 0;
      ouForwardMeasure μ₀ 1]
    pointwiseOriginLoss μ₀ xbar_θ 1 = 0 ∧
    pointwiseTotalLoss μ₀ xbar_θ 1 = scoreWeightC 1 ^ 2 * (1 - Real.exp (-2)) ∧
    varTerm = scoreWeightC 1 ^ 2 * Real.exp (-2) ∧
    pointwiseTotalLoss μ₀ xbar_θ 1 - varTerm =
      scoreWeightC 1 ^ 2 * (1 - 2 * Real.exp (-2)) ∧
    0 < pointwiseTotalLoss μ₀ xbar_θ 1 - varTerm ∧
    pointwiseOriginLoss μ₀ xbar_θ 1 ≠ pointwiseTotalLoss μ₀ xbar_θ 1 - varTerm := by
  intro μ₀ xbar_θ varTerm
  let e₀ : Euc(1) := EuclideanSpace.single 0 (1 : ℝ)
  have h_coord (x : Euc(1)) : x 0 = ⟪e₀, x⟫ := by simp [e₀, EuclideanSpace.inner_single_left]
  have h_norm_e0 : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have hnorm (y : Euc(1)) : ‖y‖ ^ 2 = ⟪e₀, y⟫ ^ 2 := by
    rw [← h_coord y, EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]; rfl
  have h_int_sq : ∫ y : Euc(1), ‖y‖ ^ 2 ∂μ₀ = 1 := by
    change ∫ y : Euc(1), ‖y‖ ^ 2 ∂(stdGaussian (Euc(1))) = 1
    simp_rw [hnorm]; rw [integral_sq_inner_stdGaussian e₀, h_norm_e0]
  have hmem : MemLp (fun y : Euc(1) ↦ ⟪e₀, y⟫) 2 (stdGaussian (Euc(1))) :=
    memLp_inner_stdGaussian e₀ 2 (by simp)
  have h_sq_int : Integrable (fun y : Euc(1) ↦ ‖y‖ ^ 2) μ₀ := by
    have hnorm' (y : Euc(1)) : ‖y‖ ^ 2 = ‖⟪e₀, y⟫‖ ^ 2 := by rw [hnorm y, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm']; exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have h_orig : pointwiseOriginLoss μ₀ xbar_θ 1 = 0 := by simp [pointwiseOriginLoss_def, xbar_θ]
  have h_fwd1 : ouForwardMeasure μ₀ 1 = μ₀ := ouForwardMeasure_stdGaussian zero_le_one
  have h_tot : pointwiseTotalLoss μ₀ xbar_θ 1 = scoreWeightC 1 ^ 2 * (1 - Real.exp (-2)) := by
    have h_dec := pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ h_sq_int xbar_θ one_pos
      (memLp_two_ouExpectedOrigin μ₀ h_sq_int one_pos)
    rw [h_orig, integral_sub_ouExpectedOrigin_sq_eq μ₀ h_sq_int one_pos, h_int_sq, h_fwd1] at h_dec
    have h_eo_int : ∫ x : Euc(1), ‖ouExpectedOrigin μ₀ 1 x‖ ^ 2 ∂μ₀ = Real.exp (-2) := by
      have hpt (x : Euc(1)) : ‖ouExpectedOrigin μ₀ 1 x‖ ^ 2 = Real.exp (-2) * ‖x‖ ^ 2 := by
        rw [ouExpectedOrigin_stdGaussian one_pos x, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      simp_rw [hpt, integral_const_mul, h_int_sq, mul_one]
    rw [h_eo_int] at h_dec; linarith
  have h_var : varTerm = scoreWeightC 1 ^ 2 * Real.exp (-2) := by
    have heq : (fun x : Euc(1) ↦ scoreWeightC 1 * (ouExpectedOrigin μ₀ 1 x) 0) =
        fun x : Euc(1) ↦ (scoreWeightC 1 * Real.exp (-1)) * ⟪e₀, x⟫ := by
      ext x; change scoreWeightC 1 * (ouExpectedOrigin (stdGaussian (Euc(1))) 1 x) 0 = _
      rw [ouExpectedOrigin_stdGaussian one_pos x, PiLp.smul_apply, smul_eq_mul, h_coord x]; ring
    dsimp only [varTerm]
    rw [heq, h_fwd1]; dsimp only [μ₀]; rw [variance_const_mul]
    have hmean : ∫ x : Euc(1), ⟪e₀, x⟫ ∂(stdGaussian (Euc(1))) = 0 := by
      have hid : ∫ x : Euc(1), (innerSL ℝ e₀) (id x) ∂(stdGaussian (Euc(1))) = 0 := by
        rw [(innerSL ℝ e₀).integral_comp_comm IsGaussian.integrable_id]
        change ((innerSL ℝ) e₀) (∫ (x : Euc(1)), x ∂stdGaussian Euc(1)) = 0
        rw [integral_id_stdGaussian, map_zero]
      exact hid
    have hvar1 : Var[fun x : Euc(1) ↦ ⟪e₀, x⟫; stdGaussian (Euc(1))] = 1 := by
      rw [variance_eq_sub hmem]
      change (∫ x : Euc(1), ⟪e₀, x⟫ ^ 2 ∂(stdGaussian (Euc(1)))) -
          (∫ x : Euc(1), ⟪e₀, x⟫ ∂(stdGaussian (Euc(1)))) ^ 2 = 1
      rw [integral_sq_inner_stdGaussian e₀, h_norm_e0, hmean, sq, mul_zero, sub_zero]
    rw [hvar1, mul_one, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h_diff : pointwiseTotalLoss μ₀ xbar_θ 1 - varTerm =
      scoreWeightC 1 ^ 2 * (1 - 2 * Real.exp (-2)) := by rw [h_tot, h_var]; ring
  have h_exp2 : 2 * Real.exp (-2 : ℝ) < 1 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg 2]; nlinarith [inv_mul_cancel₀ (Real.exp_pos (2 : ℝ)).ne']
  have h_pos : 0 < pointwiseTotalLoss μ₀ xbar_θ 1 - varTerm := by
    rw [h_diff]; exact mul_pos (pow_pos (scoreWeightC_pos one_pos) 2) (by linarith)
  exact ⟨h_orig, h_tot, h_var, h_diff, h_pos, by linarith⟩

end Erratum1Counterexamples

/-! ### 4. Noise Prediction Ansatz, Discrete Loss, and 3-Step Reconstruction -/

section NoisePrediction

/-- Explicit Ornstein--Uhlenbeck sampling map (Eq. (4.31)):
$X_t = \mathrm{e}^{-t} x_0 + \sqrt{1 - \mathrm{e}^{-2t}}\,\varepsilon$. -/
def forwardExplicitSample {d : ℕ} (t : ℝ) (x₀ ε : Euc(d)) : Euc(d) :=
  Real.exp (-t) • x₀ + Real.sqrt (ouVariance t) • ε

/-- Definitional unfolding of `forwardExplicitSample`. -/
theorem forwardExplicitSample_def {d : ℕ} (t : ℝ) (x₀ ε : Euc(d)) :
    forwardExplicitSample t x₀ ε = Real.exp (-t) • x₀ + Real.sqrt (ouVariance t) • ε := by
  unfold forwardExplicitSample; rfl

/-- Evaluation of `forwardExplicitSample`. -/
@[simp, grind =]
theorem forwardExplicitSample_apply {d : ℕ} (t : ℝ) (x₀ ε : Euc(d)) :
    forwardExplicitSample t x₀ ε = Real.exp (-t) • x₀ + Real.sqrt (ouVariance t) • ε := by
  unfold forwardExplicitSample; rfl

/-- When $\varepsilon \sim \mathcal{N}(0, \mathrm{Id})$ and $t \ge 0$, `forwardExplicitSample t x₀`
has law `ouTransitionKernel t x₀`. -/
theorem hasLaw_forwardExplicitSample {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (x₀ : Euc(d)) :
    HasLaw (forwardExplicitSample t x₀) (ouTransitionKernel t x₀) (stdGaussian (Euc(d))) := by
  have h1 : (stdGaussian (Euc(d))) = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [multivariateGaussian]
  have hmap := map_add_smul_multivariateGaussian (0 : Euc(d)) Matrix.PosSemidef.one
    (Real.exp (-t) • x₀) (Real.sqrt (ouVariance t))
  simp only [smul_zero, add_zero, Real.sq_sqrt (ouVariance_nonneg ht)] at hmap
  refine ⟨(by unfold forwardExplicitSample; fun_prop : Continuous _).measurable.aemeasurable, ?_⟩
  change (stdGaussian (Euc(d))).map
    (fun ε ↦ Real.exp (-t) • x₀ + Real.sqrt (ouVariance t) • ε) = _
  rw [h1, hmap, ouTransitionKernel_of_nonneg ht,
    ouEuclideanKernelMeasure_eq_multivariateGaussian ht]

/-- Under $(X_0, \varepsilon) \sim \mu_0 \otimes \mathcal{N}(0, \mathrm{Id})$,
$(X_0, \mathrm{forwardExplicitSample}\;t\;X_0\;\varepsilon)$ has law `ouJointLaw μ₀ t` ($t \ge 0$).
-/
theorem map_prod_forwardExplicitSample_eq_ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 ≤ t) :
    (μ₀.prod (stdGaussian (Euc(d)))).map
        (fun q : Euc(d) × Euc(d) ↦ (q.1, forwardExplicitSample t q.1 q.2)) =
      ouJointLaw μ₀ t := by
  have hm : Measurable (fun q : Euc(d) × Euc(d) ↦ (q.1, forwardExplicitSample t q.1 q.2)) := by
    unfold forwardExplicitSample; fun_prop
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hA.preimage hm), ouJointLaw_def,
    Measure.compProd_apply hA]
  refine lintegral_congr fun x₀ ↦ ?_
  have hpre : Prod.mk x₀ ⁻¹'
      ((fun q : Euc(d) × Euc(d) ↦ (q.1, forwardExplicitSample t q.1 q.2)) ⁻¹' A) =
      forwardExplicitSample t x₀ ⁻¹' (Prod.mk x₀ ⁻¹' A) := rfl
  have hmeas_sec : MeasurableSet (Prod.mk x₀ ⁻¹' A) :=
    hA.preimage (measurable_const.prodMk measurable_id)
  rw [hpre, ← Measure.map_apply (by unfold forwardExplicitSample; fun_prop) hmeas_sec,
    (hasLaw_forwardExplicitSample ht x₀).map_eq]

/-- Exact inversion of `forwardExplicitSample` (Eq. (4.31)). -/
theorem originFromExplicitSample {d : ℕ} (t : ℝ) (x₀ ε : Euc(d)) :
    Real.exp t • forwardExplicitSample t x₀ ε -
        (Real.exp t * Real.sqrt (ouVariance t)) • ε = x₀ := by
  rw [forwardExplicitSample_apply, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul, smul_smul, add_sub_cancel_right]

/-- Noise-based origin prediction ansatz (Eq. (4.32)). -/
def originFromNoiseAnsatz {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d)) (t : ℝ) :
    Euc(d) :=
  Real.exp t • x - (Real.exp t * Real.sqrt (ouVariance t)) • eps_θ x t

/-- Definitional unfolding of `originFromNoiseAnsatz`. -/
theorem originFromNoiseAnsatz_def {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d))
    (t : ℝ) :
    originFromNoiseAnsatz eps_θ x t =
      Real.exp t • x - (Real.exp t * Real.sqrt (ouVariance t)) • eps_θ x t := by
  unfold originFromNoiseAnsatz; rfl

/-- Evaluation of `originFromNoiseAnsatz`. -/
@[simp, grind =]
theorem originFromNoiseAnsatz_apply {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d))
    (t : ℝ) :
    originFromNoiseAnsatz eps_θ x t =
      Real.exp t • x - (Real.exp t * Real.sqrt (ouVariance t)) • eps_θ x t := by
  unfold originFromNoiseAnsatz; rfl

/-- Pointwise integrand equivalence (Eq. (4.33)) for $t > 0$. -/
theorem pointwise_noise_loss_eq {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (x₀ ε : Euc(d)) :
    scoreWeightC t ^ 2 *
        ‖originFromNoiseAnsatz eps_θ (forwardExplicitSample t x₀ ε) t - x₀‖ ^ 2 =
      (ouVariance t)⁻¹ * ‖eps_θ (forwardExplicitSample t x₀ ε) t - ε‖ ^ 2 := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have h_sub :
      originFromNoiseAnsatz eps_θ (forwardExplicitSample t x₀ ε) t - x₀ =
        -(Real.exp t * Real.sqrt (ouVariance t)) •
          (eps_θ (forwardExplicitSample t x₀ ε) t - ε) := by
    calc originFromNoiseAnsatz eps_θ (forwardExplicitSample t x₀ ε) t - x₀
        = (Real.exp t • forwardExplicitSample t x₀ ε -
            (Real.exp t * Real.sqrt (ouVariance t)) •
              eps_θ (forwardExplicitSample t x₀ ε) t) -
          (Real.exp t • forwardExplicitSample t x₀ ε -
            (Real.exp t * Real.sqrt (ouVariance t)) • ε) := by
          rw [originFromNoiseAnsatz_apply, originFromExplicitSample]
      _ = -(Real.exp t * Real.sqrt (ouVariance t)) •
            (eps_θ (forwardExplicitSample t x₀ ε) t - ε) := by module
  rw [h_sub, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (Real.exp_pos t).le (Real.sqrt_nonneg _)), mul_pow, mul_pow,
    Real.sq_sqrt hv.le, scoreWeightC_apply, div_pow, ← mul_assoc]
  congr 1; field_simp [hv.ne']
  rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]

/-- Product-space expectation equivalence for Eq. (4.33) for $t > 0$. -/
theorem integral_prod_originFromNoiseAnsatz_eq {d : ℕ} (μ₀ : Measure (Euc(d)))
    (eps_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t) :
    scoreWeightC t ^ 2 * ∫ q : Euc(d) × Euc(d),
        ‖originFromNoiseAnsatz eps_θ (forwardExplicitSample t q.1 q.2) t - q.1‖ ^ 2
        ∂(μ₀.prod (stdGaussian (Euc(d)))) =
      (ouVariance t)⁻¹ * ∫ q : Euc(d) × Euc(d),
        ‖eps_θ (forwardExplicitSample t q.1 q.2) t - q.2‖ ^ 2
        ∂(μ₀.prod (stdGaussian (Euc(d)))) := by
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q ↦ pointwise_noise_loss_eq eps_θ ht q.1 q.2)

/-- **Total loss equivalence (Eq. (4.30) = Eq. (4.33))**. -/
theorem pointwiseTotalLoss_originFromNoiseAnsatz_eq {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (eps_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (heps_m : AEStronglyMeasurable (fun x ↦ eps_θ x t) (ouForwardMeasure μ₀ t)) :
    pointwiseTotalLoss μ₀ (originFromNoiseAnsatz eps_θ) t =
      (ouVariance t)⁻¹ * ∫ q : Euc(d) × Euc(d),
        ‖eps_θ (forwardExplicitSample t q.1 q.2) t - q.2‖ ^ 2
        ∂(μ₀.prod (stdGaussian (Euc(d)))) := by
  have hm_map : Measurable (fun q : Euc(d) × Euc(d) ↦ (q.1, forwardExplicitSample t q.1 q.2)) := by
    unfold forwardExplicitSample; fun_prop
  have hmap_snd : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
  have heps_m' : AEStronglyMeasurable (fun x ↦ eps_θ x t) ((ouJointLaw μ₀ t).map Prod.snd) := by
    rwa [hmap_snd]
  have heps_joint : AEStronglyMeasurable (fun p : Euc(d) × Euc(d) ↦ eps_θ p.2 t)
      (ouJointLaw μ₀ t) := heps_m'.comp_aemeasurable measurable_snd.aemeasurable
  have h_snd_sm : AEStronglyMeasurable (fun p : Euc(d) × Euc(d) ↦ Real.exp t • p.2)
      (ouJointLaw μ₀ t) :=
    (continuous_snd.const_smul (Real.exp t)).aestronglyMeasurable
  have h_base : AEStronglyMeasurable
      (fun p : Euc(d) × Euc(d) ↦
        (Real.exp t • p.2 - (Real.exp t * Real.sqrt (ouVariance t)) • eps_θ p.2 t) - p.1)
      (ouJointLaw μ₀ t) :=
    (h_snd_sm.sub (heps_joint.const_smul (Real.exp t * Real.sqrt (ouVariance t)))).sub
      continuous_fst.aestronglyMeasurable
  have h_ae_m : AEStronglyMeasurable
      (fun p : Euc(d) × Euc(d) ↦ ‖originFromNoiseAnsatz eps_θ p.2 t - p.1‖ ^ 2)
      (ouJointLaw μ₀ t) := by
    have h_fn : (fun p : Euc(d) × Euc(d) ↦
        ‖originFromNoiseAnsatz eps_θ p.2 t - p.1‖ ^ 2) =
        fun p : Euc(d) × Euc(d) ↦
          ‖(Real.exp t • p.2 - (Real.exp t * Real.sqrt (ouVariance t)) • eps_θ p.2 t) -
            p.1‖ ^ 2 := by
      ext p; rfl
    rw [h_fn]
    exact h_base.norm.pow 2
  have h_map := map_prod_forwardExplicitSample_eq_ouJointLaw μ₀ ht.le
  have h_ae_m' : AEStronglyMeasurable
      (fun p : Euc(d) × Euc(d) ↦ ‖originFromNoiseAnsatz eps_θ p.2 t - p.1‖ ^ 2)
      ((μ₀.prod (stdGaussian (Euc(d)))).map (fun q ↦ (q.1, forwardExplicitSample t q.1 q.2))) := by
    rw [h_map]; exact h_ae_m
  have h_int : ∫ p : Euc(d) × Euc(d), ‖originFromNoiseAnsatz eps_θ p.2 t - p.1‖ ^ 2
      ∂(ouJointLaw μ₀ t) =
      ∫ q : Euc(d) × Euc(d),
        ‖originFromNoiseAnsatz eps_θ (forwardExplicitSample t q.1 q.2) t - q.1‖ ^ 2
        ∂(μ₀.prod (stdGaussian (Euc(d)))) := by
    calc ∫ p, ‖originFromNoiseAnsatz eps_θ p.2 t - p.1‖ ^ 2 ∂(ouJointLaw μ₀ t)
        = ∫ p, ‖originFromNoiseAnsatz eps_θ p.2 t - p.1‖ ^ 2
            ∂((μ₀.prod (stdGaussian (Euc(d)))).map
              (fun q ↦ (q.1, forwardExplicitSample t q.1 q.2))) := by rw [h_map]
      _ = _ := integral_map hm_map.aemeasurable h_ae_m'
  rw [pointwiseTotalLoss_def, h_int, integral_prod_originFromNoiseAnsatz_eq μ₀ eps_θ ht]

/-- Time-averaged total loss identity on `(t_min, T_star]` (`0 < t_min < T_star`) under the
noise-prediction parameterization:
$\ell_{\mathrm{total}} = \frac{1}{T_* - t_{\min}} \int_{t_{\min}}^{T_*}
\frac{1}{1 - \mathrm{e}^{-2t}}
\mathbb{E}[\|\overline{\boldsymbol{\varepsilon}}_\theta(X_t, t) - \boldsymbol{\varepsilon}_0\|^2]
\,\mathrm{d}t$. -/
theorem intervalTotalLoss_originFromNoiseAnsatz_eq {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (eps_θ : Euc(d) → ℝ → Euc(d)) {t_min T_star : ℝ}
    (ht_min : 0 < t_min) (ht_lt : t_min < T_star)
    (heps_m : ∀ t ∈ Ioc t_min T_star,
      AEStronglyMeasurable (fun x ↦ eps_θ x t) (ouForwardMeasure μ₀ t)) :
    intervalTotalLoss μ₀ t_min T_star (originFromNoiseAnsatz eps_θ) =
      (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star,
        (ouVariance t)⁻¹ * ∫ q : Euc(d) × Euc(d),
          ‖eps_θ (forwardExplicitSample t q.1 q.2) t - q.2‖ ^ 2
          ∂(μ₀.prod (stdGaussian (Euc(d)))) ∂volume := by
  rw [intervalTotalLoss_def, ← integral_uniformTimeMeasure ht_lt,
    ← integral_uniformTimeMeasure ht_lt, uniformTimeMeasure_def]
  refine integral_congr_ae (Measure.ae_smul_measure ?_ _)
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact .of_forall fun t hmem ↦
    pointwiseTotalLoss_originFromNoiseAnsatz_eq μ₀ eps_θ (lt_trans ht_min hmem.1) (heps_m t hmem)

/-- Discrete non-uniform grid noise-prediction loss. -/
def discreteNoiseLoss {d m : ℕ} (μ₀ : Measure (Euc(d))) (t : Fin m → ℝ)
    (eps_θ : Euc(d) → ℝ → Euc(d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m,
    ∫ x₀ : Euc(d), ∫ ε : Euc(d),
      ‖eps_θ (forwardExplicitSample (t k) x₀ ε) (t k) - ε‖ ^ 2
        ∂(stdGaussian (Euc(d))) ∂μ₀

/-- Definitional unfolding of `discreteNoiseLoss`. -/
theorem discreteNoiseLoss_def {d m : ℕ} (μ₀ : Measure (Euc(d))) (t : Fin m → ℝ)
    (eps_θ : Euc(d) → ℝ → Euc(d)) :
    discreteNoiseLoss μ₀ t eps_θ =
      (m : ℝ)⁻¹ * ∑ k : Fin m,
        ∫ x₀ : Euc(d), ∫ ε : Euc(d),
          ‖eps_θ (forwardExplicitSample (t k) x₀ ε) (t k) - ε‖ ^ 2
            ∂(stdGaussian (Euc(d))) ∂μ₀ := by
  unfold discreteNoiseLoss; rfl

/-- Nonnegativity of `discreteNoiseLoss`. -/
theorem discreteNoiseLoss_nonneg {d m : ℕ} (μ₀ : Measure (Euc(d))) (t : Fin m → ℝ)
    (eps_θ : Euc(d) → ℝ → Euc(d)) : 0 ≤ discreteNoiseLoss μ₀ t eps_θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Optimal noise predictor $\overline{\boldsymbol{\varepsilon}}_0(x, t) =
-\sqrt{1 - \mathrm{e}^{-2t}}\,\nabla_x \log \rho(x, t)$. -/
def ouExpectedNoise {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (x : Euc(d)) : Euc(d) :=
  -(Real.sqrt (ouVariance t)) • eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x

/-- Relation between `ouExpectedNoise` and `ouExpectedOrigin` for $t > 0$. -/
theorem ouExpectedNoise_eq {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouExpectedNoise μ₀ t x =
      (Real.sqrt (ouVariance t))⁻¹ • (x - Real.exp (-t) • ouExpectedOrigin μ₀ t x) := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hs : 0 < Real.sqrt (ouVariance t) := Real.sqrt_pos.mpr hv
  rw [ouExpectedNoise, eucGrad_log_ouForwardDensity_eq μ₀ ht x, neg_smul, smul_smul, ← smul_neg,
    neg_sub]
  congr 1; field_simp [hs.ne']; exact Real.sq_sqrt hv.le

/-- Substituting `ouExpectedNoise` into `originFromNoiseAnsatz` recovers `ouExpectedOrigin`. -/
theorem originFromNoiseAnsatz_ouExpectedNoise {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    originFromNoiseAnsatz (fun z s ↦ ouExpectedNoise μ₀ s z) x t =
      ouExpectedOrigin μ₀ t x := by
  have hs : Real.sqrt (ouVariance t) ≠ 0 := (Real.sqrt_pos.mpr (ouVariance_pos ht)).ne'
  rw [originFromNoiseAnsatz_apply, ouExpectedNoise_eq μ₀ ht x, smul_smul, mul_assoc,
    mul_inv_cancel₀ hs, mul_one, smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul, sub_sub_cancel]

private lemma map_forwardExplicitSample_eq_ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 ≤ t) :
    (μ₀.prod (stdGaussian (Euc(d)))).map
        (fun q : Euc(d) × Euc(d) ↦ forwardExplicitSample t q.1 q.2) =
      ouForwardMeasure μ₀ t := by
  have h1 := congrArg (Measure.map Prod.snd) (map_prod_forwardExplicitSample_eq_ouJointLaw μ₀ ht)
  rw [Measure.map_map measurable_snd (by unfold forwardExplicitSample; fun_prop)] at h1
  exact h1.trans (ouJointLaw_snd μ₀ t)

private lemma memLp_two_id_ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (id : Euc(d) → Euc(d)) 2 (ouForwardMeasure μ₀ t) := by
  have h1 : MemLp (fun q : Euc(d) × Euc(d) ↦ q.1) 2 (μ₀.prod (stdGaussian (Euc(d)))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by simpa [Measure.map_fst_prod, measure_univ] using memLp_id_of_integrable_sq μ₀ hμ₀_sq)
  have h2 : MemLp (fun q : Euc(d) × Euc(d) ↦ q.2) 2 (μ₀.prod (stdGaussian (Euc(d)))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by simpa [Measure.map_snd_prod, measure_univ] using
        (IsGaussian.memLp_two_id (μ := stdGaussian (Euc(d)))))
  have hf := (h1.const_smul (Real.exp (-t))).add (h2.const_smul (Real.sqrt (ouVariance t)))
  rw [← map_forwardExplicitSample_eq_ouForwardMeasure μ₀ ht]
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (by unfold forwardExplicitSample; fun_prop)).mpr hf

private lemma memLp_two_ouExpectedNoise {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t : ℝ} (ht : 0 < t) : MemLp (ouExpectedNoise μ₀ t) 2 (ouForwardMeasure μ₀ t) := by
  have heq : ouExpectedNoise μ₀ t = fun x ↦
      (Real.sqrt (ouVariance t))⁻¹ • (x - Real.exp (-t) • ouExpectedOrigin μ₀ t x) :=
    funext (ouExpectedNoise_eq μ₀ ht)
  rw [heq]
  exact ((memLp_two_id_ouForwardMeasure μ₀ hμ₀_sq ht.le).sub
    ((memLp_two_ouExpectedOrigin μ₀ hμ₀_sq ht).const_smul (Real.exp (-t)))).const_smul
      (Real.sqrt (ouVariance t))⁻¹

private lemma memLp_two_originFromNoiseAnsatz {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (eps_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (heps : MemLp (fun x ↦ eps_θ x t) 2 (ouForwardMeasure μ₀ t)) :
    MemLp (fun x ↦ originFromNoiseAnsatz eps_θ x t) 2 (ouForwardMeasure μ₀ t) :=
  ((memLp_two_id_ouForwardMeasure μ₀ hμ₀_sq ht.le).const_smul (Real.exp t)).sub
    (heps.const_smul (Real.exp t * Real.sqrt (ouVariance t)))

private lemma integral_noise_loss_eq_ouVariance_mul {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {s : ℝ} (hs : 0 < s) (f : Euc(d) → ℝ → Euc(d))
    (hf : MemLp (fun x ↦ f x s) 2 (ouForwardMeasure μ₀ s)) :
    (∫ x₀ : Euc(d), ∫ ε : Euc(d),
        ‖f (forwardExplicitSample s x₀ ε) s - ε‖ ^ 2 ∂(stdGaussian (Euc(d))) ∂μ₀) =
      ouVariance s * pointwiseTotalLoss μ₀ (originFromNoiseAnsatz f) s := by
  have hmap_fwd := map_forwardExplicitSample_eq_ouForwardMeasure μ₀ hs.le
  have hfm : AEStronglyMeasurable (fun x ↦ f x s)
      ((μ₀.prod (stdGaussian (Euc(d)))).map (fun q ↦ forwardExplicitSample s q.1 q.2)) := by
    rw [hmap_fwd]; exact hf.aestronglyMeasurable
  have hf_prod : MemLp (fun q : Euc(d) × Euc(d) ↦
      f (forwardExplicitSample s q.1 q.2) s) 2 (μ₀.prod (stdGaussian (Euc(d)))) :=
    (memLp_map_measure_iff hfm (by unfold forwardExplicitSample; fun_prop)).mp
      (by rwa [hmap_fwd])
  have he_prod : MemLp (fun q : Euc(d) × Euc(d) ↦ q.2) 2 (μ₀.prod (stdGaussian (Euc(d)))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by simpa [Measure.map_snd_prod, measure_univ] using
        (IsGaussian.memLp_two_id (μ := stdGaussian (Euc(d)))))
  have hint_prod : Integrable (fun q : Euc(d) × Euc(d) ↦
      ‖f (forwardExplicitSample s q.1 q.2) s - q.2‖ ^ 2) (μ₀.prod (stdGaussian (Euc(d)))) :=
    integrable_norm_sq_of_memLp_two (hf_prod.sub he_prod)
  rw [← integral_prod _ hint_prod,
    pointwiseTotalLoss_originFromNoiseAnsatz_eq μ₀ f hs hf.aestronglyMeasurable,
    ← mul_assoc, mul_inv_cancel₀ (ouVariance_pos hs).ne', one_mul]

private lemma discreteNoiseLoss_term_le {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {s : ℝ} (hs : 0 < s) (eps_θ : Euc(d) → ℝ → Euc(d))
    (heps : MemLp (fun x ↦ eps_θ x s) 2 (ouForwardMeasure μ₀ s)) :
    (∫ x₀ : Euc(d), ∫ ε : Euc(d),
        ‖ouExpectedNoise μ₀ s (forwardExplicitSample s x₀ ε) - ε‖ ^ 2
        ∂(stdGaussian (Euc(d))) ∂μ₀) ≤
      ∫ x₀ : Euc(d), ∫ ε : Euc(d),
        ‖eps_θ (forwardExplicitSample s x₀ ε) s - ε‖ ^ 2
        ∂(stdGaussian (Euc(d))) ∂μ₀ := by
  rw [integral_noise_loss_eq_ouVariance_mul μ₀ hs eps_θ heps,
    integral_noise_loss_eq_ouVariance_mul μ₀ hs (fun x r ↦ ouExpectedNoise μ₀ r x)
      (memLp_two_ouExpectedNoise μ₀ hμ₀_sq hs)]
  refine mul_le_mul_of_nonneg_left ?_ (ouVariance_pos hs).le
  have h_pt : pointwiseTotalLoss μ₀ (originFromNoiseAnsatz (fun z r ↦ ouExpectedNoise μ₀ r z)) s =
      pointwiseTotalLoss μ₀ (fun x r ↦ ouExpectedOrigin μ₀ r x) s := by
    simp only [pointwiseTotalLoss_def]; simp_rw [originFromNoiseAnsatz_ouExpectedNoise μ₀ hs]
  rw [h_pt]
  exact pointwiseTotalLoss_ouExpectedOrigin_le μ₀ hμ₀_sq (originFromNoiseAnsatz eps_θ) hs
    (memLp_two_originFromNoiseAnsatz μ₀ hμ₀_sq eps_θ hs heps)

/-- **MSE optimality of `ouExpectedNoise` for `discreteNoiseLoss` (`line 1068`)**. -/
theorem discreteNoiseLoss_ouExpectedNoise_le {d m : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (t : Fin m → ℝ) (ht : ∀ k, 0 < t k) (eps_θ : Euc(d) → ℝ → Euc(d))
    (heps : ∀ k, MemLp (fun x ↦ eps_θ x (t k)) 2 (ouForwardMeasure μ₀ (t k))) :
    discreteNoiseLoss μ₀ t (fun x s ↦ ouExpectedNoise μ₀ s x) ≤
      discreteNoiseLoss μ₀ t eps_θ := by
  rw [discreteNoiseLoss_def, discreteNoiseLoss_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ discreteNoiseLoss_term_le μ₀ hμ₀_sq (ht k) eps_θ (heps k))
    (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- **Uniqueness of the `discreteNoiseLoss` minimizer (`line 1068`)**. -/
theorem discreteNoiseLoss_eq_ouExpectedNoise_iff {d m : ℕ} [NeZero m] (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (t : Fin m → ℝ) (ht : ∀ k, 0 < t k) (eps_θ : Euc(d) → ℝ → Euc(d))
    (heps : ∀ k, MemLp (fun x ↦ eps_θ x (t k)) 2 (ouForwardMeasure μ₀ (t k))) :
    discreteNoiseLoss μ₀ t (fun x s ↦ ouExpectedNoise μ₀ s x) = discreteNoiseLoss μ₀ t eps_θ ↔
      ∀ k : Fin m,
        (fun x ↦ eps_θ x (t k)) =ᵐ[ouForwardMeasure μ₀ (t k)] ouExpectedNoise μ₀ (t k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [discreteNoiseLoss_def, discreteNoiseLoss_def, mul_right_inj' (inv_ne_zero hm_pos.ne'),
    Finset.sum_eq_sum_iff_of_le
      (fun k _ ↦ discreteNoiseLoss_term_le μ₀ hμ₀_sq (ht k) eps_θ (heps k))]
  refine forall_congr' fun k ↦ ?_
  have h_pt : pointwiseTotalLoss μ₀
      (originFromNoiseAnsatz (fun z r ↦ ouExpectedNoise μ₀ r z)) (t k) =
      pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) (t k) := by
    simp only [pointwiseTotalLoss_def]; simp_rw [originFromNoiseAnsatz_ouExpectedNoise μ₀ (ht k)]
  have h_iff_orig :
      (k ∈ Finset.univ → (∫ x₀ : Euc(d), ∫ ε : Euc(d),
          ‖ouExpectedNoise μ₀ (t k) (forwardExplicitSample (t k) x₀ ε) - ε‖ ^ 2
          ∂(stdGaussian (Euc(d))) ∂μ₀) =
        ∫ x₀ : Euc(d), ∫ ε : Euc(d),
          ‖eps_θ (forwardExplicitSample (t k) x₀ ε) (t k) - ε‖ ^ 2
          ∂(stdGaussian (Euc(d))) ∂μ₀) ↔
        (fun x ↦ originFromNoiseAnsatz eps_θ x (t k)) =ᵐ[ouForwardMeasure μ₀ (t k)]
          ouExpectedOrigin μ₀ (t k) := by
    simp only [Finset.mem_univ, forall_const]
    rw [integral_noise_loss_eq_ouVariance_mul μ₀ (ht k) eps_θ (heps k),
      integral_noise_loss_eq_ouVariance_mul μ₀ (ht k) (fun x s ↦ ouExpectedNoise μ₀ s x)
        (memLp_two_ouExpectedNoise μ₀ hμ₀_sq (ht k)),
      h_pt, mul_right_inj' (ouVariance_pos (ht k)).ne',
      pointwiseTotalLoss_eq_ouExpectedOrigin_iff μ₀ hμ₀_sq (originFromNoiseAnsatz eps_θ) (ht k)
        (memLp_two_originFromNoiseAnsatz μ₀ hμ₀_sq eps_θ (ht k) (heps k))]
  rw [h_iff_orig]
  have hc : Real.exp (t k) * Real.sqrt (ouVariance (t k)) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (ouVariance_pos (ht k))).ne'
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · dsimp only at hx ⊢
    rw [originFromNoiseAnsatz_apply, ← originFromNoiseAnsatz_ouExpectedNoise μ₀ (ht k) x,
      originFromNoiseAnsatz_apply, sub_right_inj, smul_right_inj hc] at hx
    exact hx
  · dsimp only at hx ⊢
    rw [originFromNoiseAnsatz_apply, hx, ← originFromNoiseAnsatz_ouExpectedNoise μ₀ (ht k) x]; rfl

/-- Three-step score reconstruction (`lines 1057--1062`). -/
def reconstructedScore {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d)) (t : ℝ) : Euc(d) :=
  scoreAnsatz (originFromNoiseAnsatz eps_θ) x t

/-- **Direct score reconstruction identity (`lines 1057--1062`)**. -/
theorem reconstructedScore_eq {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d)) {t : ℝ}
    (ht : 0 < t) :
    reconstructedScore eps_θ x t = -(Real.sqrt (ouVariance t))⁻¹ • eps_θ x t := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hs : 0 < Real.sqrt (ouVariance t) := Real.sqrt_pos.mpr hv
  have h1 : Real.exp (-t) • (Real.exp t • x - (Real.exp t * Real.sqrt (ouVariance t)) • eps_θ x t) -
      x = (-Real.sqrt (ouVariance t)) • eps_θ x t := by
    rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_smul,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; module
  rw [reconstructedScore, scoreAnsatz_apply, originFromNoiseAnsatz_apply, h1, smul_smul]
  congr 1; field_simp [hs.ne']; rw [Real.sq_sqrt hv.le]

/-- **Explicit three-step score reconstruction lemma (`lines 1059--1061`)**. -/
theorem threeStepScoreReconstruction_eq {d : ℕ} (eps_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d))
    {t : ℝ} (ht : 0 < t) :
    let eps_tilde := eps_θ x t
    let x0_tilde := originFromNoiseAnsatz eps_θ x t
    let s_tilde := scoreAnsatz (fun _ _ ↦ x0_tilde) x t
    s_tilde = -(Real.sqrt (ouVariance t))⁻¹ • eps_tilde ∧
    ∀ (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀],
      eps_θ = (fun z s ↦ ouExpectedNoise μ₀ s z) →
      x0_tilde = ouExpectedOrigin μ₀ t x ∧
      s_tilde = eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x := by
  intro eps_tilde x0_tilde s_tilde
  refine ⟨?_, fun μ₀ _ h_eq ↦ ?_⟩
  · have hrec := reconstructedScore_eq eps_θ x ht
    rw [reconstructedScore, scoreAnsatz_apply] at hrec
    simpa only [s_tilde, x0_tilde, eps_tilde, scoreAnsatz_apply] using hrec
  subst h_eq
  have hx0 : x0_tilde = ouExpectedOrigin μ₀ t x := originFromNoiseAnsatz_ouExpectedNoise μ₀ ht x
  refine ⟨hx0, ?_⟩
  change scoreAnsatz (fun _ _ ↦ x0_tilde) x t = _
  rw [hx0, scoreAnsatz_apply, ← scoreAnsatz_apply (fun z s ↦ ouExpectedOrigin μ₀ s z) x t,
    scoreAnsatz_ouExpectedOrigin_eq μ₀ ht x]

end NoisePrediction

end Papers.arxiv_2501_17054

end
