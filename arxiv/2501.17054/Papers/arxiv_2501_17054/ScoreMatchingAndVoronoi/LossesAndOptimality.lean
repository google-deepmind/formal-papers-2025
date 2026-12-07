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

public import Papers.arxiv_2501_17054.ExplicitAndDiscrete

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalProbability

/-!
# Score-Matching Losses, Bias--Variance Decomposition, and MSE Optimality

Formalization in Lean 4 under standard Lean axioms of Sections 4.4--4.5 ("Approximative flow
and loss function" and MSE optimality) of `reverse_diff.tex`:

1. **Score-matching losses and ansatz equivalence**: `scoreAnsatz`, `scoreWeightC`,
   `uniformTimeMeasure`, pointwise and $(t_{\min}, T_*]$-averaged losses (`pointwiseScoreLoss`,
   `pointwiseOriginLoss`, `pointwiseTotalLoss`, `intervalScoreLoss`, `intervalOriginLoss`,
   `intervalTotalLoss`), and Eq. (4.26) = Eq. (4.28)
   (`pointwiseScoreLoss_scoreAnsatz`, `intervalScoreLoss_scoreAnsatz`).
2. **Conditional bias--variance decomposition and MSE optimality**: orthogonal cross-term
   vanishing (`integral_inner_sub_ouExpectedOrigin_eq_zero`), repaired Eq. (4.29)
   (`pointwiseOriginLoss_eq_pointwiseTotalLoss_sub`,
   `intervalOriginLoss_eq_intervalTotalLoss_sub`), and uniqueness of $\overline{\mathbf{x}}_0$
   (`pointwiseTotalLoss_ouExpectedOrigin_le`, `pointwiseTotalLoss_eq_ouExpectedOrigin_iff`,
   `intervalTotalLoss_ouExpectedOrigin_le`, `intervalTotalLoss_eq_ouExpectedOrigin_iff`).

## Main declarations

* `Papers.arxiv_2501_17054.scoreAnsatz`, `Papers.arxiv_2501_17054.scoreWeightC`,
  `Papers.arxiv_2501_17054.uniformTimeMeasure`,
  `Papers.arxiv_2501_17054.pointwiseScoreLoss`,
  `Papers.arxiv_2501_17054.pointwiseOriginLoss`,
  `Papers.arxiv_2501_17054.pointwiseTotalLoss`,
  `Papers.arxiv_2501_17054.intervalScoreLoss`,
  `Papers.arxiv_2501_17054.intervalOriginLoss`,
  `Papers.arxiv_2501_17054.intervalTotalLoss`.
* `Papers.arxiv_2501_17054.pointwiseScoreLoss_scoreAnsatz`,
  `Papers.arxiv_2501_17054.intervalScoreLoss_scoreAnsatz`.
* `Papers.arxiv_2501_17054.integral_inner_sub_ouExpectedOrigin_eq_zero`,
  `Papers.arxiv_2501_17054.integral_sub_ouExpectedOrigin_sq_eq`,
  `Papers.arxiv_2501_17054.pointwiseOriginLoss_eq_pointwiseTotalLoss_sub`,
  `Papers.arxiv_2501_17054.pointwiseTotalLoss_ouExpectedOrigin_le`,
  `Papers.arxiv_2501_17054.pointwiseTotalLoss_eq_ouExpectedOrigin_iff`,
  `Papers.arxiv_2501_17054.intervalOriginLoss_eq_intervalTotalLoss_sub`,
  `Papers.arxiv_2501_17054.intervalTotalLoss_ouExpectedOrigin_le`,
  `Papers.arxiv_2501_17054.intervalTotalLoss_eq_ouExpectedOrigin_iff`.

## Source correspondence

`reverse_diff.tex`:
* Section 4.4--4.5:
  * Eq. (4.26)--Eq. (4.28), Eq. (4.27): Section 4.4.
  * Eq. (4.29), Eq. (4.30) (Section 4.4) and MSE optimality (line 1068,
    Section 4.5).

## Formalization Notes

* The bias--variance identity Eq. (4.29) (`reverse_diff.tex`, line 1024) subtracts the
  unconditional variance $\mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)]$ rather than the
  expected conditional variance $\mathbb{E}[c^2(t)\,\|X_0 - \overline{\mathbf{x}}_0(X_t, t)\|^2]$;
  `pointwiseOriginLoss_eq_pointwiseTotalLoss_sub` and
  `intervalOriginLoss_eq_intervalTotalLoss_sub` formalize the repaired conditional-variance form.
* Because $c(t)^2 \sim (4t^2)^{-1}$ is non-integrable at $t = 0$, the time-averaged losses
  `intervalScoreLoss`, `intervalOriginLoss`, and `intervalTotalLoss` integrate over
  $(t_{\min}, T_*]$ for arbitrary $0 < t_{\min} < T_*$, while the pointwise identities and
  optimality theorems hold for every $t > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Score-Matching Losses and Ansatz Equivalence -/

section ScoreMatchingLosses

/-- Score-prediction ansatz (Eq. (4.27)):
$\mathbf{s}_\theta(x, t) = \frac{\mathrm{e}^{-t}\,\overline{\mathbf{x}}_\theta(x, t) - x}
{1 - \mathrm{e}^{-2t}}$. -/
def scoreAnsatz {d : ℕ} (xbar_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d)) (t : ℝ) : Euc(d) :=
  (ouVariance t)⁻¹ • (Real.exp (-t) • xbar_θ x t - x)

/-- Definitional unfolding of `scoreAnsatz`. -/
theorem scoreAnsatz_def {d : ℕ} (xbar_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d)) (t : ℝ) :
    scoreAnsatz xbar_θ x t = (ouVariance t)⁻¹ • (Real.exp (-t) • xbar_θ x t - x) := by
  unfold scoreAnsatz; rfl

/-- Evaluation of `scoreAnsatz`. -/
@[simp, grind =]
theorem scoreAnsatz_apply {d : ℕ} (xbar_θ : Euc(d) → ℝ → Euc(d)) (x : Euc(d)) (t : ℝ) :
    scoreAnsatz xbar_θ x t = (ouVariance t)⁻¹ • (Real.exp (-t) • xbar_θ x t - x) := by
  unfold scoreAnsatz; rfl

/-- Time weight $c(t) = \frac{\mathrm{e}^{-t}}{1 - \mathrm{e}^{-2t}}$ in Eq. (4.28). -/
def scoreWeightC (t : ℝ) : ℝ := Real.exp (-t) / ouVariance t

/-- Definitional unfolding of `scoreWeightC`. -/
theorem scoreWeightC_def (t : ℝ) : scoreWeightC t = Real.exp (-t) / ouVariance t := by
  unfold scoreWeightC; rfl

/-- Evaluation of `scoreWeightC`. -/
@[simp, grind =]
theorem scoreWeightC_apply (t : ℝ) : scoreWeightC t = Real.exp (-t) / ouVariance t := by
  unfold scoreWeightC; rfl

/-- Strict positivity of `scoreWeightC t` for `t > 0`. -/
theorem scoreWeightC_pos {t : ℝ} (ht : 0 < t) : 0 < scoreWeightC t :=
  div_pos (Real.exp_pos (-t)) (ouVariance_pos ht)

/-- `scoreWeightC` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_scoreWeightC : StrictAntiOn scoreWeightC (Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  have he_lt : Real.exp (-t) < Real.exp (-s) := Real.exp_lt_exp.mpr (by linarith)
  have he2_lt : Real.exp (-2 * t) < Real.exp (-2 * s) := Real.exp_lt_exp.mpr (by linarith)
  have hv_lt : ouVariance s < ouVariance t := by simp only [ouVariance_apply]; linarith
  exact (div_lt_div_of_pos_right he_lt (ouVariance_pos ht)).trans
    (div_lt_div_of_pos_left (Real.exp_pos (-s)) (ouVariance_pos hs) hv_lt)

/-- Uniform probability measure on `(a, b]` normalized by `(b - a)⁻¹`. -/
def uniformTimeMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a)⁻¹) • volume.restrict (Ioc a b)

/-- Definitional unfolding of `uniformTimeMeasure`. -/
theorem uniformTimeMeasure_def (a b : ℝ) :
    uniformTimeMeasure a b = (ENNReal.ofReal (b - a)⁻¹) • volume.restrict (Ioc a b) := by
  unfold uniformTimeMeasure; rfl

/-- Identification of `uniformTimeMeasure a b` with the conditional Lebesgue probability measure on
`Ioc a b`. -/
theorem uniformTimeMeasure_eq_cond {a b : ℝ} (hab : a < b) :
    uniformTimeMeasure a b = volume[|Ioc a b] := by
  rw [uniformTimeMeasure_def, ProbabilityTheory.cond, Real.volume_Ioc,
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab)]

/-- `uniformTimeMeasure a b` is a probability measure whenever `a < b`. -/
theorem isProbabilityMeasure_uniformTimeMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformTimeMeasure a b) := by
  refine ⟨?_⟩
  rw [uniformTimeMeasure_def, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hab).le),
    inv_mul_cancel₀ (sub_pos.mpr hab).ne', ENNReal.ofReal_one]

/-- Integration against `uniformTimeMeasure a b` for `a < b`. -/
theorem integral_uniformTimeMeasure {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ t, f t ∂(uniformTimeMeasure a b) = (b - a)⁻¹ * ∫ t in Ioc a b, f t ∂volume := by
  rw [uniformTimeMeasure_def, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hab).le)]

/-- Pointwise-in-`t` score-matching loss (Eq. (4.26) integrand). -/
def pointwiseScoreLoss {d : ℕ} (μ₀ : Measure (Euc(d))) (s_θ : Euc(d) → ℝ → Euc(d))
    (t : ℝ) : ℝ :=
  ∫ x : Euc(d), ‖s_θ x t - eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x‖ ^ 2
    ∂(ouForwardMeasure μ₀ t)

/-- Definitional unfolding of `pointwiseScoreLoss`. -/
theorem pointwiseScoreLoss_def {d : ℕ} (μ₀ : Measure (Euc(d))) (s_θ : Euc(d) → ℝ → Euc(d))
    (t : ℝ) :
    pointwiseScoreLoss μ₀ s_θ t =
      ∫ x : Euc(d), ‖s_θ x t - eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x‖ ^ 2
        ∂(ouForwardMeasure μ₀ t) := by
  unfold pointwiseScoreLoss; rfl

/-- Pointwise-in-`t` conditional-origin loss (Eq. (4.28) integrand). -/
def pointwiseOriginLoss {d : ℕ} (μ₀ : Measure (Euc(d))) (xbar_θ : Euc(d) → ℝ → Euc(d))
    (t : ℝ) : ℝ :=
  scoreWeightC t ^ 2 *
    ∫ x : Euc(d), ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2 ∂(ouForwardMeasure μ₀ t)

/-- Definitional unfolding of `pointwiseOriginLoss`. -/
theorem pointwiseOriginLoss_def {d : ℕ} (μ₀ : Measure (Euc(d)))
    (xbar_θ : Euc(d) → ℝ → Euc(d)) (t : ℝ) :
    pointwiseOriginLoss μ₀ xbar_θ t =
      scoreWeightC t ^ 2 *
        ∫ x : Euc(d), ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2
          ∂(ouForwardMeasure μ₀ t) := by
  unfold pointwiseOriginLoss; rfl

/-- Pointwise-in-`t` total loss (Eq. (4.30) integrand). -/
def pointwiseTotalLoss {d : ℕ} (μ₀ : Measure (Euc(d))) (xbar_θ : Euc(d) → ℝ → Euc(d))
    (t : ℝ) : ℝ :=
  scoreWeightC t ^ 2 * ∫ p : Euc(d) × Euc(d), ‖xbar_θ p.2 t - p.1‖ ^ 2 ∂(ouJointLaw μ₀ t)

/-- Definitional unfolding of `pointwiseTotalLoss`. -/
theorem pointwiseTotalLoss_def {d : ℕ} (μ₀ : Measure (Euc(d)))
    (xbar_θ : Euc(d) → ℝ → Euc(d)) (t : ℝ) :
    pointwiseTotalLoss μ₀ xbar_θ t =
      scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖xbar_θ p.2 t - p.1‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
  unfold pointwiseTotalLoss; rfl

/-- Time-averaged score-matching loss Eq. (4.26) on `(t_min, T_star]`. -/
def intervalScoreLoss {d : ℕ} (μ₀ : Measure (Euc(d))) (t_min T_star : ℝ)
    (s_θ : Euc(d) → ℝ → Euc(d)) : ℝ :=
  (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, pointwiseScoreLoss μ₀ s_θ t ∂volume

/-- Definitional unfolding of `intervalScoreLoss`. -/
theorem intervalScoreLoss_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t_min T_star : ℝ)
    (s_θ : Euc(d) → ℝ → Euc(d)) :
    intervalScoreLoss μ₀ t_min T_star s_θ =
      (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, pointwiseScoreLoss μ₀ s_θ t ∂volume := by
  unfold intervalScoreLoss; rfl

/-- Time-averaged conditional-origin loss Eq. (4.28) on `(t_min, T_star]`. -/
def intervalOriginLoss {d : ℕ} (μ₀ : Measure (Euc(d))) (t_min T_star : ℝ)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) : ℝ :=
  (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, pointwiseOriginLoss μ₀ xbar_θ t ∂volume

/-- Definitional unfolding of `intervalOriginLoss`. -/
theorem intervalOriginLoss_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t_min T_star : ℝ)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) :
    intervalOriginLoss μ₀ t_min T_star xbar_θ =
      (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, pointwiseOriginLoss μ₀ xbar_θ t ∂volume := by
  unfold intervalOriginLoss; rfl

/-- Time-averaged total loss Eq. (4.30) on `(t_min, T_star]`. -/
def intervalTotalLoss {d : ℕ} (μ₀ : Measure (Euc(d))) (t_min T_star : ℝ)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) : ℝ :=
  (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, pointwiseTotalLoss μ₀ xbar_θ t ∂volume

/-- Definitional unfolding of `intervalTotalLoss`. -/
theorem intervalTotalLoss_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t_min T_star : ℝ)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) :
    intervalTotalLoss μ₀ t_min T_star xbar_θ =
      (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, pointwiseTotalLoss μ₀ xbar_θ t ∂volume := by
  unfold intervalTotalLoss; rfl

/-- At `xbar_θ = ouExpectedOrigin`, `scoreAnsatz` recovers $\nabla_x \log \rho(x, t)$. -/
theorem scoreAnsatz_ouExpectedOrigin_eq {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    scoreAnsatz (fun z s ↦ ouExpectedOrigin μ₀ s z) x t =
      eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x :=
  (eucGrad_log_ouForwardDensity_eq μ₀ ht x).symm

/-- **Loss equivalence Eq. (4.26) = Eq. (4.28) (pointwise in $t > 0$)**. -/
theorem pointwiseScoreLoss_scoreAnsatz {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (xbar_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t) :
    pointwiseScoreLoss μ₀ (scoreAnsatz xbar_θ) t = pointwiseOriginLoss μ₀ xbar_θ t := by
  rw [pointwiseScoreLoss_def, pointwiseOriginLoss_def]
  have hpt (x : Euc(d)) :
      ‖scoreAnsatz xbar_θ x t - eucGrad (fun z ↦ Real.log (ouForwardDensity μ₀ t z)) x‖ ^ 2 =
        scoreWeightC t ^ 2 * ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2 := by
    rw [scoreAnsatz_apply, eucGrad_log_ouForwardDensity_eq μ₀ ht x]
    have hdiff :
        (ouVariance t)⁻¹ • (Real.exp (-t) • xbar_θ x t - x) -
          (ouVariance t)⁻¹ • (Real.exp (-t) • ouExpectedOrigin μ₀ t x - x) =
          scoreWeightC t • (xbar_θ x t - ouExpectedOrigin μ₀ t x) := by
      rw [← smul_sub, sub_sub_sub_cancel_right, ← smul_sub, smul_smul, scoreWeightC_apply,
        div_eq_inv_mul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (scoreWeightC_pos ht).le, mul_pow]
  simp_rw [hpt, integral_const_mul]

/-- Time-averaged score-matching and origin-prediction loss identity on `(t_min, T_star]`
for `0 < t_min < T_star`. -/
theorem intervalScoreLoss_scoreAnsatz {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (xbar_θ : Euc(d) → ℝ → Euc(d)) {t_min T_star : ℝ}
    (ht_min : 0 < t_min) (ht_lt : t_min < T_star) :
    intervalScoreLoss μ₀ t_min T_star (scoreAnsatz xbar_θ) =
      intervalOriginLoss μ₀ t_min T_star xbar_θ := by
  rw [intervalScoreLoss_def, intervalOriginLoss_def,
    ← integral_uniformTimeMeasure ht_lt, ← integral_uniformTimeMeasure ht_lt]
  refine integral_congr_ae (Measure.ae_smul_measure ?_ _)
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact .of_forall fun t hmem ↦ pointwiseScoreLoss_scoreAnsatz μ₀ xbar_θ (lt_trans ht_min hmem.1)

end ScoreMatchingLosses

/-! ### 2. Conditional Bias--Variance Decomposition and MSE Optimality -/

section BiasVarianceAndOptimality

/-- Squared norm integrability from `MemLp f 2 μ`. -/
lemma integrable_norm_sq_of_memLp_two {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : α → F} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_inner_of_memLp_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫) μ := by
  refine ((integrable_norm_sq_of_memLp_two hf).add (integrable_norm_sq_of_memLp_two hg)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have h1 : ‖⟪f x, g x⟫‖ ≤ ‖f x‖ * ‖g x‖ := norm_inner_le_norm (f x) (g x)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg (g x),
    mul_nonneg (norm_nonneg (f x)) (norm_nonneg (g x))]

/-- `id : Euc(d) → Euc(d)` belongs to `L²(μ₀)` when `‖y‖²` is `μ₀`-integrable. -/
lemma memLp_id_of_integrable_sq {d : ℕ} (μ₀ : Measure (Euc(d)))
    (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀) :
    MemLp (id : Euc(d) → Euc(d)) 2 μ₀ :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hμ₀_sq

private lemma integrable_id_of_integrable_sq {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀) :
    Integrable (id : Euc(d) → Euc(d)) μ₀ :=
  (memLp_id_of_integrable_sq μ₀ hμ₀_sq).integrable one_le_two

private lemma memLp_fst_ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀) (t : ℝ) :
    MemLp (Prod.fst : Euc(d) × Euc(d) → Euc(d)) 2 (ouJointLaw μ₀ t) := by
  have hmap : (ouJointLaw μ₀ t).map Prod.fst = μ₀ := ouJointLaw_fst μ₀ t
  exact (memLp_map_measure_iff (aestronglyMeasurable_id : AEStronglyMeasurable
    (id : Euc(d) → Euc(d)) _) measurable_fst.aemeasurable).mp
    (hmap.symm ▸ memLp_id_of_integrable_sq μ₀ hμ₀_sq)

private lemma integral_fst_ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    (t : ℝ) {f : Euc(d) → ℝ} (hf : AEStronglyMeasurable f μ₀) :
    ∫ p : Euc(d) × Euc(d), f p.1 ∂(ouJointLaw μ₀ t) = ∫ y : Euc(d), f y ∂μ₀ := by
  have hmap : (ouJointLaw μ₀ t).map Prod.fst = μ₀ := ouJointLaw_fst μ₀ t
  have hfm : AEStronglyMeasurable f ((ouJointLaw μ₀ t).map Prod.fst) := by rwa [hmap]
  calc ∫ p : Euc(d) × Euc(d), f p.1 ∂(ouJointLaw μ₀ t)
      = ∫ y : Euc(d), f y ∂((ouJointLaw μ₀ t).map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hfm).symm
    _ = ∫ y : Euc(d), f y ∂μ₀ := by rw [hmap]

private lemma integral_snd_ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    (t : ℝ) {f : Euc(d) → ℝ} (hf : AEStronglyMeasurable f (ouForwardMeasure μ₀ t)) :
    ∫ p : Euc(d) × Euc(d), f p.2 ∂(ouJointLaw μ₀ t) =
      ∫ x : Euc(d), f x ∂(ouForwardMeasure μ₀ t) := by
  have hmap : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
  have hfm : AEStronglyMeasurable f ((ouJointLaw μ₀ t).map Prod.snd) := by rwa [hmap]
  calc ∫ p : Euc(d) × Euc(d), f p.2 ∂(ouJointLaw μ₀ t)
      = ∫ x : Euc(d), f x ∂((ouJointLaw μ₀ t).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hfm).symm
    _ = ∫ x : Euc(d), f x ∂(ouForwardMeasure μ₀ t) := by rw [hmap]

/-- When $\mu_0$ has finite second moment and $t > 0$, $\overline{\mathbf{x}}_0(\cdot, t)
\in L^2(\mu_t)$. -/
theorem memLp_two_ouExpectedOrigin {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀) {t : ℝ} (ht : 0 < t) :
    MemLp (ouExpectedOrigin μ₀ t) 2 (ouForwardMeasure μ₀ t) := by
  have hfin : IsFiniteMeasure (ouJointLaw μ₀ t) := by rw [ouJointLaw_def]; infer_instance
  have h_ce : MemLp ((ouJointLaw μ₀ t)[Prod.fst |
      MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace (Euc(d)))])
      2 (ouJointLaw μ₀ t) := (memLp_fst_ouJointLaw μ₀ hμ₀_sq t).condExp (by norm_num)
  have h_joint := h_ce.ae_eq
    (condExp_fst_ouJointLaw μ₀ (integrable_id_of_integrable_sq μ₀ hμ₀_sq) ht)
  rw [← ouJointLaw_snd μ₀ t]
  exact (memLp_map_measure_iff (measurable_ouExpectedOrigin μ₀ ht).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr h_joint

private lemma memLp_snd_comp {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀] (t : ℝ)
    {g : Euc(d) → Euc(d)} (hg : MemLp g 2 (ouForwardMeasure μ₀ t)) :
    MemLp (fun p : Euc(d) × Euc(d) ↦ g p.2) 2 (ouJointLaw μ₀ t) := by
  have hmap : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
  have hgm : AEStronglyMeasurable g ((ouJointLaw μ₀ t).map Prod.snd) := by
    rw [hmap]; exact hg.aestronglyMeasurable
  exact (memLp_map_measure_iff hgm measurable_snd.aemeasurable).mp (by rwa [hmap])

private lemma aestronglyMeasurable_comap_snd {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (t : ℝ) {g : Euc(d) → Euc(d)}
    (hg : AEStronglyMeasurable g (ouForwardMeasure μ₀ t)) :
    AEStronglyMeasurable[MeasurableSpace.comap Prod.snd
      (inferInstance : MeasurableSpace (Euc(d)))]
      (fun p : Euc(d) × Euc(d) ↦ g p.2) (ouJointLaw μ₀ t) := by
  have hmap : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
  have hae : g =ᵐ[(ouJointLaw μ₀ t).map Prod.snd] hg.mk g := by rw [hmap]; exact hg.ae_eq_mk
  exact ⟨fun p ↦ hg.mk g p.2, hg.stronglyMeasurable_mk.comp_measurable (comap_measurable Prod.snd),
    ae_eq_comp measurable_snd.aemeasurable hae⟩

/-- **Conditional expectation orthogonality**: for any $g \in L^2(\mu_t)$,
$\mathbb{E}_{(X_0, X_t)}[\langle g(X_t), \overline{\mathbf{x}}_0(X_t, t) - X_0 \rangle] = 0$. -/
theorem integral_inner_sub_ouExpectedOrigin_eq_zero {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t : ℝ} (ht : 0 < t) {g : Euc(d) → Euc(d)}
    (hg : MemLp g 2 (ouForwardMeasure μ₀ t)) :
    ∫ p : Euc(d) × Euc(d), ⟪g p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫ ∂(ouJointLaw μ₀ t) = 0 := by
  have hm : MeasurableSpace.comap (Prod.snd : Euc(d) × Euc(d) → Euc(d)) inferInstance ≤
      (inferInstance : MeasurableSpace (Euc(d) × Euc(d))) := measurable_snd.comap_le
  have hfin : IsFiniteMeasure (ouJointLaw μ₀ t) := by rw [ouJointLaw_def]; infer_instance
  have h_fst := memLp_fst_ouJointLaw μ₀ hμ₀_sq t
  have h_eo := memLp_snd_comp μ₀ t (memLp_two_ouExpectedOrigin μ₀ hμ₀_sq ht)
  have h_res : MemLp (fun p : Euc(d) × Euc(d) ↦ ouExpectedOrigin μ₀ t p.2 - p.1) 2
      (ouJointLaw μ₀ t) := h_eo.sub h_fst
  have h_pull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ)
    (aestronglyMeasurable_comap_snd μ₀ t hg.aestronglyMeasurable)
    (integrable_inner_of_memLp_two (memLp_snd_comp μ₀ t hg) h_res)
    (h_res.integrable one_le_two)
  have h_eo_ce :
      (ouJointLaw μ₀ t)[fun p : Euc(d) × Euc(d) ↦ ouExpectedOrigin μ₀ t p.2 |
          MeasurableSpace.comap Prod.snd inferInstance] =
        fun p : Euc(d) × Euc(d) ↦ ouExpectedOrigin μ₀ t p.2 :=
    condExp_of_stronglyMeasurable hm
      ((measurable_ouExpectedOrigin μ₀ ht).comp (comap_measurable Prod.snd)).stronglyMeasurable
      (h_eo.integrable one_le_two)
  have h_ce_res :
      (ouJointLaw μ₀ t)[fun p : Euc(d) × Euc(d) ↦ ouExpectedOrigin μ₀ t p.2 - p.1 |
          MeasurableSpace.comap Prod.snd inferInstance]
        =ᵐ[ouJointLaw μ₀ t] 0 := by
    filter_upwards [condExp_sub (h_eo.integrable one_le_two) (h_fst.integrable one_le_two)
        (MeasurableSpace.comap Prod.snd inferInstance),
      condExp_fst_ouJointLaw μ₀ (integrable_id_of_integrable_sq μ₀ hμ₀_sq) ht] with p hsp hfp
    change ((ouJointLaw μ₀ t)[(fun q ↦ ouExpectedOrigin μ₀ t q.2) - Prod.fst |
      MeasurableSpace.comap Prod.snd inferInstance]) p = 0
    rw [hsp, Pi.sub_apply, h_eo_ce]; dsimp only; rw [← hfp, sub_self]
  have h_ce_zero :
      (ouJointLaw μ₀ t)[fun p : Euc(d) × Euc(d) ↦ ⟪g p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫ |
          MeasurableSpace.comap Prod.snd inferInstance]
        =ᵐ[ouJointLaw μ₀ t] 0 := by
    filter_upwards [h_pull, h_ce_res] with p hp1 hp2
    change ((ouJointLaw μ₀ t)[fun ω ↦ ((innerSL ℝ) (g ω.2)) (ouExpectedOrigin μ₀ t ω.2 - ω.1) |
      MeasurableSpace.comap Prod.snd inferInstance]) p = 0
    rw [hp1]; simp only [Pi.zero_apply] at hp2 ⊢; rw [hp2, map_zero]
  rw [← integral_condExp hm, integral_congr_ae h_ce_zero]
  simp only [Pi.zero_apply, integral_zero]

/-- **Pythagorean conditional-variance identity**:
$\mathbb{E}[\|X_0 - \overline{\mathbf{x}}_0(X_t, t)\|^2] =
\mathbb{E}[\|X_0\|^2] - \mathbb{E}[\|\overline{\mathbf{x}}_0(X_t, t)\|^2]$. -/
theorem integral_sub_ouExpectedOrigin_sq_eq {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t : ℝ} (ht : 0 < t) :
    ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) =
      ∫ y : Euc(d), ‖y‖ ^ 2 ∂μ₀ -
        ∫ x : Euc(d), ‖ouExpectedOrigin μ₀ t x‖ ^ 2 ∂(ouForwardMeasure μ₀ t) := by
  have h_fst := memLp_fst_ouJointLaw μ₀ hμ₀_sq t
  have h_eo_fwd := memLp_two_ouExpectedOrigin μ₀ hμ₀_sq ht
  have h_eo := memLp_snd_comp μ₀ t h_eo_fwd
  have h_fst_sq : Integrable (fun p : Euc(d) × Euc(d) ↦ ‖p.1‖ ^ 2) (ouJointLaw μ₀ t) :=
    integrable_norm_sq_of_memLp_two h_fst
  have h_eo_sq : Integrable (fun p : Euc(d) × Euc(d) ↦ ‖ouExpectedOrigin μ₀ t p.2‖ ^ 2)
      (ouJointLaw μ₀ t) := integrable_norm_sq_of_memLp_two h_eo
  have h_in_int : Integrable (fun p : Euc(d) × Euc(d) ↦
      2 * ⟪ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫) (ouJointLaw μ₀ t) :=
    (integrable_inner_of_memLp_two h_eo (h_eo.sub h_fst)).const_mul 2
  have h_exp (p : Euc(d) × Euc(d)) :
      ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 =
        (‖p.1‖ ^ 2 - ‖ouExpectedOrigin μ₀ t p.2‖ ^ 2) +
          2 * ⟪ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm p.1]; ring
  have h_m_fst : AEStronglyMeasurable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀ :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have h_m_snd : AEStronglyMeasurable (fun x : Euc(d) ↦ ‖ouExpectedOrigin μ₀ t x‖ ^ 2)
      (ouForwardMeasure μ₀ t) :=
    ((measurable_ouExpectedOrigin μ₀ ht).norm.pow_const 2).aestronglyMeasurable
  calc ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t)
      = ∫ p : Euc(d) × Euc(d), (‖p.1‖ ^ 2 - ‖ouExpectedOrigin μ₀ t p.2‖ ^ 2) +
          2 * ⟪ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫
          ∂(ouJointLaw μ₀ t) := integral_congr_ae (.of_forall h_exp)
    _ = (∫ p : Euc(d) × Euc(d), ‖p.1‖ ^ 2 - ‖ouExpectedOrigin μ₀ t p.2‖ ^ 2
          ∂(ouJointLaw μ₀ t)) +
        ∫ p : Euc(d) × Euc(d),
          2 * ⟪ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫
          ∂(ouJointLaw μ₀ t) := integral_add (h_fst_sq.sub h_eo_sq) h_in_int
    _ = ((∫ p : Euc(d) × Euc(d), ‖p.1‖ ^ 2 ∂(ouJointLaw μ₀ t)) -
          ∫ p : Euc(d) × Euc(d), ‖ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t)) +
        2 * ∫ p : Euc(d) × Euc(d),
          ⟪ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫
          ∂(ouJointLaw μ₀ t) := by
          rw [integral_sub h_fst_sq h_eo_sq, integral_const_mul]
    _ = ∫ y : Euc(d), ‖y‖ ^ 2 ∂μ₀ -
          ∫ x : Euc(d), ‖ouExpectedOrigin μ₀ t x‖ ^ 2 ∂(ouForwardMeasure μ₀ t) := by
          rw [integral_inner_sub_ouExpectedOrigin_eq_zero μ₀ hμ₀_sq ht h_eo_fwd, mul_zero,
            add_zero, integral_fst_ouJointLaw μ₀ t h_m_fst, integral_snd_ouJointLaw μ₀ t h_m_snd]

/-- **Repaired bias--variance decomposition (Eq. (4.29)) at fixed `t > 0`**. -/
theorem pointwiseOriginLoss_eq_pointwiseTotalLoss_sub {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (hxbar : MemLp (fun x ↦ xbar_θ x t) 2 (ouForwardMeasure μ₀ t)) :
    pointwiseOriginLoss μ₀ xbar_θ t =
      pointwiseTotalLoss μ₀ xbar_θ t -
        scoreWeightC t ^ 2 *
          ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
  have h_fst := memLp_fst_ouJointLaw μ₀ hμ₀_sq t
  have h_eo_fwd := memLp_two_ouExpectedOrigin μ₀ hμ₀_sq ht
  have h_eo := memLp_snd_comp μ₀ t h_eo_fwd
  have hxbar_diff : MemLp (fun x : Euc(d) ↦ xbar_θ x t - ouExpectedOrigin μ₀ t x) 2
      (ouForwardMeasure μ₀ t) := hxbar.sub h_eo_fwd
  have h_diff : MemLp (fun p : Euc(d) × Euc(d) ↦ xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2) 2
      (ouJointLaw μ₀ t) := (memLp_snd_comp μ₀ t hxbar).sub h_eo
  have h_in_int : Integrable (fun p : Euc(d) × Euc(d) ↦
      2 * ⟪xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫)
      (ouJointLaw μ₀ t) :=
    (integrable_inner_of_memLp_two h_diff (h_eo.sub h_fst)).const_mul 2
  have h_diff_sq : Integrable (fun p : Euc(d) × Euc(d) ↦
      ‖xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2‖ ^ 2) (ouJointLaw μ₀ t) :=
    integrable_norm_sq_of_memLp_two h_diff
  have h_res_sq : Integrable (fun p : Euc(d) × Euc(d) ↦
      ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2) (ouJointLaw μ₀ t) :=
    integrable_norm_sq_of_memLp_two (h_fst.sub h_eo)
  have h_exp (p : Euc(d) × Euc(d)) :
      ‖xbar_θ p.2 t - p.1‖ ^ 2 =
        (‖xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2‖ ^ 2 +
          2 * ⟪xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫) +
          ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 := by
    have hsplit : xbar_θ p.2 t - p.1 =
        (xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2) + (ouExpectedOrigin μ₀ t p.2 - p.1) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev (ouExpectedOrigin μ₀ t p.2) p.1]
  have h_int_tot : ∫ p : Euc(d) × Euc(d), ‖xbar_θ p.2 t - p.1‖ ^ 2 ∂(ouJointLaw μ₀ t) =
      (∫ x : Euc(d), ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2 ∂(ouForwardMeasure μ₀ t)) +
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
    calc ∫ p : Euc(d) × Euc(d), ‖xbar_θ p.2 t - p.1‖ ^ 2 ∂(ouJointLaw μ₀ t)
        = ∫ p : Euc(d) × Euc(d),
            (‖xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2‖ ^ 2 +
              2 * ⟪xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫) +
            ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) :=
          integral_congr_ae (.of_forall h_exp)
      _ = (∫ p : Euc(d) × Euc(d),
            ‖xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2‖ ^ 2 +
              2 * ⟪xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫
            ∂(ouJointLaw μ₀ t)) +
          ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) :=
          integral_add (h_diff_sq.add h_in_int) h_res_sq
      _ = ((∫ p : Euc(d) × Euc(d), ‖xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2‖ ^ 2
            ∂(ouJointLaw μ₀ t)) +
          ∫ p : Euc(d) × Euc(d),
            2 * ⟪xbar_θ p.2 t - ouExpectedOrigin μ₀ t p.2, ouExpectedOrigin μ₀ t p.2 - p.1⟫
            ∂(ouJointLaw μ₀ t)) +
          ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
          rw [integral_add h_diff_sq h_in_int]
      _ = (∫ x : Euc(d), ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2 ∂(ouForwardMeasure μ₀ t)) +
          ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
          rw [integral_const_mul,
            integral_inner_sub_ouExpectedOrigin_eq_zero μ₀ hμ₀_sq ht hxbar_diff,
            mul_zero, add_zero,
            integral_snd_ouJointLaw μ₀ t
              (integrable_norm_sq_of_memLp_two hxbar_diff).aestronglyMeasurable]
  rw [pointwiseOriginLoss_def, pointwiseTotalLoss_def, h_int_tot, mul_add]; ring

/-- Variant of `pointwiseOriginLoss_eq_pointwiseTotalLoss_sub` from joint-law square
integrability of `xbar_θ(X_t, t) - X₀`. -/
theorem pointwiseOriginLoss_eq_pointwiseTotalLoss_sub_of_integrable {d : ℕ}
    (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (hxbar_m : AEStronglyMeasurable (fun x ↦ xbar_θ x t) (ouForwardMeasure μ₀ t))
    (hxbar_tot : Integrable (fun p : Euc(d) × Euc(d) ↦ ‖xbar_θ p.2 t - p.1‖ ^ 2)
      (ouJointLaw μ₀ t)) :
    pointwiseOriginLoss μ₀ xbar_θ t =
      pointwiseTotalLoss μ₀ xbar_θ t -
        scoreWeightC t ^ 2 *
          ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
  have h_fst := memLp_fst_ouJointLaw μ₀ hμ₀_sq t
  have hmap : (ouJointLaw μ₀ t).map Prod.snd = ouForwardMeasure μ₀ t := ouJointLaw_snd μ₀ t
  have hxbar_m' : AEStronglyMeasurable (fun x ↦ xbar_θ x t) ((ouJointLaw μ₀ t).map Prod.snd) := by
    rwa [hmap]
  have hxbar_joint_m : AEStronglyMeasurable (fun p : Euc(d) × Euc(d) ↦ xbar_θ p.2 t)
      (ouJointLaw μ₀ t) := hxbar_m'.comp_aemeasurable measurable_snd.aemeasurable
  have h_joint_sq : Integrable (fun p : Euc(d) × Euc(d) ↦ ‖xbar_θ p.2 t‖ ^ 2)
      (ouJointLaw μ₀ t) := by
    refine ((hxbar_tot.const_mul 2).add
      ((integrable_norm_sq_of_memLp_two h_fst).const_mul 2)).mono'
      (hxbar_joint_m.norm.pow 2) (.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖xbar_θ p.2 t‖ ≤ ‖xbar_θ p.2 t - p.1‖ + ‖p.1‖ := by
      simpa using norm_add_le (xbar_θ p.2 t - p.1) p.1
    nlinarith [norm_nonneg (xbar_θ p.2 t), norm_nonneg (xbar_θ p.2 t - p.1), norm_nonneg p.1,
      mul_nonneg (norm_nonneg (xbar_θ p.2 t - p.1)) (norm_nonneg p.1),
      sq_nonneg (‖xbar_θ p.2 t - p.1‖ - ‖p.1‖)]
  have h_fwd_sq : Integrable (fun x : Euc(d) ↦ ‖xbar_θ x t‖ ^ 2) (ouForwardMeasure μ₀ t) := by
    have hm2 : AEStronglyMeasurable (fun x : Euc(d) ↦ ‖xbar_θ x t‖ ^ 2)
        ((ouJointLaw μ₀ t).map Prod.snd) := hxbar_m'.norm.pow 2
    rw [← hmap, integrable_map_measure hm2 measurable_snd.aemeasurable]; exact h_joint_sq
  exact pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq xbar_θ ht
    ((memLp_two_iff_integrable_sq_norm hxbar_m).mpr h_fwd_sq)

private lemma pointwiseTotalLoss_ouExpectedOrigin_eq_res {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t : ℝ} (ht : 0 < t) :
    pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t =
      scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
  have h := pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq
    (fun x s ↦ ouExpectedOrigin μ₀ s x) ht (memLp_two_ouExpectedOrigin μ₀ hμ₀_sq ht)
  have h0 : pointwiseOriginLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t = 0 := by
    simp [pointwiseOriginLoss_def]
  linarith

/-- **Pointwise MSE optimality (`line 1068`)**: for `xbar_θ(·, t) ∈ L²(μ_t)` and `t > 0`,
`pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t ≤ pointwiseTotalLoss μ₀ xbar_θ t`. -/
theorem pointwiseTotalLoss_ouExpectedOrigin_le {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (hxbar : MemLp (fun x ↦ xbar_θ x t) 2 (ouForwardMeasure μ₀ t)) :
    pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t ≤
      pointwiseTotalLoss μ₀ xbar_θ t := by
  have h1 := pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq xbar_θ ht hxbar
  have h2 := pointwiseTotalLoss_ouExpectedOrigin_eq_res μ₀ hμ₀_sq ht
  have h_nn : 0 ≤ pointwiseOriginLoss μ₀ xbar_θ t :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- **Pointwise uniqueness of the MSE minimizer (`line 1068`)**. -/
theorem pointwiseTotalLoss_eq_ouExpectedOrigin_iff {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    (xbar_θ : Euc(d) → ℝ → Euc(d)) {t : ℝ} (ht : 0 < t)
    (hxbar : MemLp (fun x ↦ xbar_θ x t) 2 (ouForwardMeasure μ₀ t)) :
    pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t =
        pointwiseTotalLoss μ₀ xbar_θ t ↔
      (fun x ↦ xbar_θ x t) =ᵐ[ouForwardMeasure μ₀ t] ouExpectedOrigin μ₀ t := by
  have h_eo_fwd := memLp_two_ouExpectedOrigin μ₀ hμ₀_sq ht
  have h1 := pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq xbar_θ ht hxbar
  have h2 := pointwiseTotalLoss_ouExpectedOrigin_eq_res μ₀ hμ₀_sq ht
  have h_eq : pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t =
      pointwiseTotalLoss μ₀ xbar_θ t ↔ pointwiseOriginLoss μ₀ xbar_θ t = 0 := by
    constructor <;> intro h <;> linarith
  have h_int : Integrable (fun x : Euc(d) ↦ ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2)
      (ouForwardMeasure μ₀ t) := integrable_norm_sq_of_memLp_two (hxbar.sub h_eo_fwd)
  rw [h_eq, pointwiseOriginLoss_def, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (scoreWeightC_pos ht).ne'),
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_int]
  refine ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx)),
    fun h ↦ h.mono fun x hx ↦ by
      simp only [Pi.zero_apply] at hx ⊢; rw [hx, sub_self, norm_zero, sq, mul_zero]⟩

/-- Pointwise residual $c(t)^2\,\mathbb{E}[\|X_0 - \overline{\mathbf{x}}_0(X_t, t)\|^2]$ is
automatically `IntegrableOn` `(t_min, T_star]` for `0 < t_min`. -/
theorem integrableOn_pointwiseConditionalVariance {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t_min T_star : ℝ} (ht_min : 0 < t_min) :
    IntegrableOn (fun t ↦ scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t))
      (Ioc t_min T_star) volume := by
  let g : ℝ → ℝ := fun t ↦ scoreWeightC t ^ 2 *
    (∫ y : Euc(d), ‖y‖ ^ 2 ∂μ₀ -
      ∫ x : Euc(d), (ouForwardDensity μ₀ t x)⁻¹ *
        ‖∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀‖ ^ 2 ∂volume)
  have h_sub_eq : EqOn (fun t ↦ scoreWeightC t ^ 2 *
      ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t))
      g (Ioc t_min T_star) := by
    intro t ht_mem
    have ht : 0 < t := lt_trans ht_min ht_mem.1
    dsimp only [g]; rw [integral_sub_ouExpectedOrigin_sq_eq μ₀ hμ₀_sq ht]
    congr 2
    rw [ouForwardMeasure_eq_withDensity μ₀ ht, integral_withDensity_eq_integral_toReal_smul
      (continuous_ouForwardDensity μ₀ ht).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hpos := ouForwardDensity_pos μ₀ ht x
    dsimp only; rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, ouExpectedOrigin_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]; field_simp [hpos.ne']
  have hm_dens : Measurable (fun q : (ℝ × Euc(d)) × Euc(d) ↦
      ouTransitionDensity q.1.1 q.2 q.1.2) :=
    measurable_ouTransitionDensity.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have h_num_sm := StronglyMeasurable.integral_prod_right' (ν := μ₀)
    (hm_dens.smul measurable_snd).stronglyMeasurable
  have h_den_sm := StronglyMeasurable.integral_prod_right' (ν := μ₀) hm_dens.stronglyMeasurable
  have h_int_sm : StronglyMeasurable (fun t : ℝ ↦
      ∫ x : Euc(d), (ouForwardDensity μ₀ t x)⁻¹ *
        ‖∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀‖ ^ 2 ∂volume) := by
    simp_rw [ouForwardDensity_apply]
    exact StronglyMeasurable.integral_prod_right (ν := (volume : Measure (Euc(d))))
      (h_den_sm.measurable.inv.mul (h_num_sm.measurable.norm.pow_const 2)).stronglyMeasurable
  have h_c_meas : Measurable (fun t : ℝ ↦ scoreWeightC t ^ 2) := by
    have : (fun t ↦ scoreWeightC t ^ 2) =
        fun t ↦ (Real.exp (-t) / (1 - Real.exp (-2 * t))) ^ 2 := by
      ext t; simp [scoreWeightC_apply, ouVariance_apply]
    rw [this]; fun_prop
  have h_tot_sm : AEStronglyMeasurable g (volume.restrict (Ioc t_min T_star)) :=
    h_c_meas.aestronglyMeasurable.mul (aestronglyMeasurable_const.sub h_int_sm.aestronglyMeasurable)
  have h_int_rhs : IntegrableOn g (Ioc t_min T_star) volume := by
    refine ((integrableOn_const (C := scoreWeightC t_min ^ 2 * ∫ y : Euc(d), ‖y‖ ^ 2 ∂μ₀)
      measure_Ioc_lt_top.ne).mono' h_tot_sm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_mem
    have ht : 0 < t := lt_trans ht_min ht_mem.1
    have h_eq_res : ∫ y : Euc(d), ‖y‖ ^ 2 ∂μ₀ -
        ∫ x : Euc(d), (ouForwardDensity μ₀ t x)⁻¹ *
          ‖∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀‖ ^ 2 ∂volume =
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
      have hc2 : scoreWeightC t ^ 2 ≠ 0 := pow_ne_zero 2 (scoreWeightC_pos ht).ne'
      have hdiv := h_sub_eq ht_mem
      dsimp only [g] at hdiv
      exact ((mul_right_inj' hc2).mp hdiv).symm
    have h_nn_in : 0 ≤ ∫ y : Euc(d), ‖y‖ ^ 2 ∂μ₀ -
        ∫ x : Euc(d), (ouForwardDensity μ₀ t x)⁻¹ *
          ‖∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀‖ ^ 2 ∂volume := by
      rw [h_eq_res]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have h_int_nn : 0 ≤ ∫ x : Euc(d), (ouForwardDensity μ₀ t x)⁻¹ *
        ‖∫ y : Euc(d), ouTransitionDensity t y x • y ∂μ₀‖ ^ 2 ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr (ouForwardDensity_nonneg μ₀ t x))
        (sq_nonneg _)
    have hCt : scoreWeightC t ^ 2 ≤ scoreWeightC t_min ^ 2 := by
      have hle := (strictAntiOn_scoreWeightC ht_min ht ht_mem.1).le
      exact pow_le_pow_left₀ (scoreWeightC_pos ht).le hle 2
    dsimp only [g]; rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h_nn_in)]
    exact mul_le_mul hCt (sub_le_self _ h_int_nn) h_nn_in (sq_nonneg _)
  exact h_int_rhs.congr_fun h_sub_eq.symm measurableSet_Ioc

/-- Repaired time-averaged bias--variance decomposition on `(t_min, T_star]`
for `0 < t_min < T_star`. -/
theorem intervalOriginLoss_eq_intervalTotalLoss_sub {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t_min T_star : ℝ} (ht_min : 0 < t_min) (ht_lt : t_min < T_star)
    (xbar_θ : Euc(d) → ℝ → Euc(d))
    (hxbar : ∀ t ∈ Ioc t_min T_star, MemLp (fun x ↦ xbar_θ x t) 2 (ouForwardMeasure μ₀ t))
    (h_tot_int : IntegrableOn (fun t ↦ pointwiseTotalLoss μ₀ xbar_θ t) (Ioc t_min T_star)
      volume) :
    intervalOriginLoss μ₀ t_min T_star xbar_θ =
      intervalTotalLoss μ₀ t_min T_star xbar_θ -
        (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, scoreWeightC t ^ 2 *
          ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t)
            ∂volume := by
  have h_res_int := integrableOn_pointwiseConditionalVariance μ₀ hμ₀_sq ht_min (T_star := T_star)
  have h_eq : EqOn (fun t ↦ pointwiseOriginLoss μ₀ xbar_θ t)
      (fun t ↦ pointwiseTotalLoss μ₀ xbar_θ t - scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t))
      (Ioc t_min T_star) := fun t ht_mem ↦
    pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq xbar_θ (lt_trans ht_min ht_mem.1)
      (hxbar t ht_mem)
  have h_tot_u : Integrable (fun t ↦ pointwiseTotalLoss μ₀ xbar_θ t)
      (uniformTimeMeasure t_min T_star) := by
    rw [uniformTimeMeasure_def]
    exact h_tot_int.integrable.smul_measure ENNReal.ofReal_ne_top
  have h_res_u : Integrable (fun t ↦ scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t))
      (uniformTimeMeasure t_min T_star) := by
    rw [uniformTimeMeasure_def]
    exact h_res_int.integrable.smul_measure ENNReal.ofReal_ne_top
  have h_ae : (fun t ↦ pointwiseOriginLoss μ₀ xbar_θ t) =ᵐ[uniformTimeMeasure t_min T_star]
      fun t ↦ pointwiseTotalLoss μ₀ xbar_θ t - scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t) := by
    rw [uniformTimeMeasure_def]
    exact Measure.ae_smul_measure ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall h_eq)) _
  rw [intervalOriginLoss_def, intervalTotalLoss_def,
    ← integral_uniformTimeMeasure ht_lt, ← integral_uniformTimeMeasure ht_lt,
    ← integral_uniformTimeMeasure ht_lt, integral_congr_ae h_ae, integral_sub h_tot_u h_res_u]

/-- Time-averaged MSE optimality of `ouExpectedOrigin` on `(t_min, T_star]`
(`0 < t_min < T_star`). -/
theorem intervalTotalLoss_ouExpectedOrigin_le {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t_min T_star : ℝ} (ht_min : 0 < t_min) (ht_lt : t_min < T_star)
    (xbar_θ : Euc(d) → ℝ → Euc(d))
    (hxbar : ∀ t ∈ Ioc t_min T_star, MemLp (fun x ↦ xbar_θ x t) 2 (ouForwardMeasure μ₀ t))
    (h_tot_int : IntegrableOn (fun t ↦ pointwiseTotalLoss μ₀ xbar_θ t) (Ioc t_min T_star)
      volume) :
    intervalTotalLoss μ₀ t_min T_star (fun x t ↦ ouExpectedOrigin μ₀ t x) ≤
      intervalTotalLoss μ₀ t_min T_star xbar_θ := by
  have h_eo_int : IntegrableOn (fun t ↦
      pointwiseTotalLoss μ₀ (fun x s ↦ ouExpectedOrigin μ₀ s x) t) (Ioc t_min T_star) volume :=
    (integrableOn_pointwiseConditionalVariance μ₀ hμ₀_sq ht_min).congr_fun
      (fun t ht_mem ↦ (pointwiseTotalLoss_ouExpectedOrigin_eq_res μ₀ hμ₀_sq
        (lt_trans ht_min ht_mem.1)).symm) measurableSet_Ioc
  rw [intervalTotalLoss_def, intervalTotalLoss_def]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on h_eo_int h_tot_int measurableSet_Ioc
    fun t ht_mem ↦ pointwiseTotalLoss_ouExpectedOrigin_le μ₀ hμ₀_sq xbar_θ
      (lt_trans ht_min ht_mem.1) (hxbar t ht_mem)) (inv_nonneg.mpr (sub_pos.mpr ht_lt).le)

/-- Time-averaged uniqueness of the MSE minimizer `ouExpectedOrigin` on `(t_min, T_star]`
up to Lebesgue- and forward-measure-almost-everywhere equality. -/
theorem intervalTotalLoss_eq_ouExpectedOrigin_iff {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (hμ₀_sq : Integrable (fun y : Euc(d) ↦ ‖y‖ ^ 2) μ₀)
    {t_min T_star : ℝ} (ht_min : 0 < t_min) (ht_lt : t_min < T_star)
    (xbar_θ : Euc(d) → ℝ → Euc(d))
    (hxbar : ∀ t ∈ Ioc t_min T_star, MemLp (fun x ↦ xbar_θ x t) 2 (ouForwardMeasure μ₀ t))
    (h_tot_int : IntegrableOn (fun t ↦ pointwiseTotalLoss μ₀ xbar_θ t) (Ioc t_min T_star)
      volume) :
    intervalTotalLoss μ₀ t_min T_star (fun x t ↦ ouExpectedOrigin μ₀ t x) =
        intervalTotalLoss μ₀ t_min T_star xbar_θ ↔
      ∀ᵐ t ∂(volume.restrict (Ioc t_min T_star)),
        (fun x ↦ xbar_θ x t) =ᵐ[ouForwardMeasure μ₀ t] ouExpectedOrigin μ₀ t := by
  have h_res_int := integrableOn_pointwiseConditionalVariance μ₀ hμ₀_sq ht_min (T_star := T_star)
  have h_eo_eq : intervalTotalLoss μ₀ t_min T_star (fun x t ↦ ouExpectedOrigin μ₀ t x) =
      (T_star - t_min)⁻¹ * ∫ t in Ioc t_min T_star, scoreWeightC t ^ 2 *
        ∫ p : Euc(d) × Euc(d), ‖p.1 - ouExpectedOrigin μ₀ t p.2‖ ^ 2 ∂(ouJointLaw μ₀ t)
          ∂volume := by
    rw [intervalTotalLoss_def]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht_mem ↦
      pointwiseTotalLoss_ouExpectedOrigin_eq_res μ₀ hμ₀_sq (lt_trans ht_min ht_mem.1)
  have h_dec := intervalOriginLoss_eq_intervalTotalLoss_sub μ₀ hμ₀_sq ht_min ht_lt xbar_θ hxbar
    h_tot_int
  have h_orig_int : IntegrableOn (fun t ↦ pointwiseOriginLoss μ₀ xbar_θ t) (Ioc t_min T_star)
      volume :=
    (h_tot_int.sub h_res_int).congr_fun (fun t ht_mem ↦
      (pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq xbar_θ
        (lt_trans ht_min ht_mem.1) (hxbar t ht_mem)).symm) measurableSet_Ioc
  have h_eq_orig :
      intervalTotalLoss μ₀ t_min T_star (fun x t ↦ ouExpectedOrigin μ₀ t x) =
          intervalTotalLoss μ₀ t_min T_star xbar_θ ↔
        intervalOriginLoss μ₀ t_min T_star xbar_θ = 0 := by
    constructor <;> intro h <;> linarith
  have h_nn : ∀ᵐ t ∂(volume.restrict (Ioc t_min T_star)),
      0 ≤ pointwiseOriginLoss μ₀ xbar_θ t :=
    .of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [h_eq_orig, intervalOriginLoss_def, mul_eq_zero,
    or_iff_right (inv_ne_zero (sub_pos.mpr ht_lt).ne'),
    integral_eq_zero_iff_of_nonneg_ae h_nn h_orig_int]
  constructor
  · intro h_ae
    filter_upwards [h_ae, ae_restrict_mem measurableSet_Ioc] with t ht0 ht_mem
    have ht : 0 < t := lt_trans ht_min ht_mem.1
    refine (pointwiseTotalLoss_eq_ouExpectedOrigin_iff μ₀ hμ₀_sq xbar_θ ht (hxbar t ht_mem)).mp ?_
    have h1 := pointwiseOriginLoss_eq_pointwiseTotalLoss_sub μ₀ hμ₀_sq xbar_θ ht (hxbar t ht_mem)
    have h2 := pointwiseTotalLoss_ouExpectedOrigin_eq_res μ₀ hμ₀_sq ht
    simp only [Pi.zero_apply] at ht0; linarith
  · intro h_ae
    filter_upwards [h_ae, ae_restrict_mem measurableSet_Ioc] with t ht_ae _
    change pointwiseOriginLoss μ₀ xbar_θ t = 0
    rw [pointwiseOriginLoss_def, mul_eq_zero]; right
    have h_zero : (fun x : Euc(d) ↦ ‖xbar_θ x t - ouExpectedOrigin μ₀ t x‖ ^ 2)
        =ᵐ[ouForwardMeasure μ₀ t] fun _ ↦ (0 : ℝ) :=
      ht_ae.mono fun x hx ↦ by dsimp only at hx; simp [hx]
    rw [integral_congr_ae h_zero, integral_zero]

end BiasVarianceAndOptimality

end Papers.arxiv_2501_17054

end
