module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.SymmetricUnimodal
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Optimal Proposal Design for Random-Walk Metropolis–Hastings

This module formalizes the first part of Section 4 (`\section{Optimal Proposal Design}`,
lines 364–484) of `arXiv:2511.10967v2`:

1. **Weight function and tail decay (Equation (11))**:
   the proposal weight function $w(y) = y^2\,[1 - \Pi_\mu(y)]$ (`proposalWeight`), Markov tail
   inequalities `proposalWeight_le_setIntegral_Ioi` and
   `two_mul_proposalWeight_le_setIntegral_abs_sub_gt`, and the Dominated Convergence Theorem limit
   $\lim_{y \to \infty} w(y) = 0$ (`tendsto_proposalWeight_atTop`, Equation (11)).
2. **Continuity, Extreme Value Theorem existence of $w_{\max}$, and maximizer set $\mathcal{M}$**:
   continuity of `targetCDF`, `centeredTargetCDF`, and `proposalWeight`; boundedness of $w$ on
   $[0, \infty)$; supremum `proposalWeightMax` ($w_{\max} = \sup_{y \ge 0} w(y)$); maximizer set
   `proposalMaximizerSet` ($\mathcal{M} = \{y \ge 0 : w(y) = w_{\max}\}$); and Extreme Value
   Theorem nonemptiness `nonempty_proposalMaximizerSet`.
3. **First-order optimality condition (Equation (12)) and log-concave hazard rate (Remark 4.1)**:
   differentiability `hasDerivAt_proposalWeight`, interior local-maximum condition
   $2\,[1 - \Pi_\mu(y^*)] = y^*\,\pi(y^* + \mu)$ (`first_order_condition_of_isLocalMax`,
   Equation (12)), hazard rate $g(y) = \pi(y) / (1 - \Pi(y))$ (`targetHazardRate`) and scaled
   hazard rate $h(y) = y\,g(y)$ (`scaledHazardRate`), monotonicity of the hazard rate for
   log-concave densities (`monotoneOn_targetHazardRate_of_logConcave`), strict monotonicity
   `strictMonoOn_scaledHazardRate`, divergence `tendsto_scaledHazardRate_atTop`, and existence and
   uniqueness of the positive solution to $h(y) = 2$ (`existsUnique_scaledHazardRate_eq_two` and
   `existsUnique_first_order_condition_of_logConcave`).
4. **Proposition 4.2**:
   density objective `proposalObjective` ($\mathcal{J}(\phi) = 4\int_0^\infty w(s)\,\phi(2s)\,
   \mathrm{d}s$), measure objective `proposalMeasureObjective`, exact attainment characterization
   over probability measures (`proposalMeasureObjective_eq_proposalWeightMax_iff`) and attainment
   by the two-point Dirac mixture `twoPointProposalMeasure`, strict non-attainment
   $\mathcal{J}(\phi) < w_{\max}$ over symmetric probability densities when $\mathcal{M}$ has
   Lebesgue measure zero (in particular when $\mathcal{M}$ consists only of isolated points), and
   arbitrary approximation by concentrated bimodal Gaussian densities `bimodalGaussianDensity`
   yielding $\sup_\phi \mathcal{J}(\phi) = w_{\max}$.

## Main declarations

* `Papers.arxiv_2511_10967.proposalWeight`,
  `Papers.arxiv_2511_10967.proposalWeight_le_setIntegral_Ioi`,
  `Papers.arxiv_2511_10967.two_mul_proposalWeight_le_setIntegral_abs_sub_gt`,
  `Papers.arxiv_2511_10967.tendsto_proposalWeight_atTop`
* `Papers.arxiv_2511_10967.proposalWeightMax`,
  `Papers.arxiv_2511_10967.proposalMaximizerSet`,
  `Papers.arxiv_2511_10967.nonempty_proposalMaximizerSet`
* `Papers.arxiv_2511_10967.hasDerivAt_proposalWeight`,
  `Papers.arxiv_2511_10967.first_order_condition_of_isLocalMax`,
  `Papers.arxiv_2511_10967.targetHazardRate`,
  `Papers.arxiv_2511_10967.scaledHazardRate`,
  `Papers.arxiv_2511_10967.strictMonoOn_scaledHazardRate`,
  `Papers.arxiv_2511_10967.existsUnique_scaledHazardRate_eq_two`,
  `Papers.arxiv_2511_10967.monotoneOn_targetHazardRate_of_logConcave`,
  `Papers.arxiv_2511_10967.existsUnique_first_order_condition_of_logConcave`
* `Papers.arxiv_2511_10967.proposalObjective`,
  `Papers.arxiv_2511_10967.proposalMeasureObjective`,
  `Papers.arxiv_2511_10967.proposalMeasureObjective_eq_proposalWeightMax_iff`,
  `Papers.arxiv_2511_10967.twoPointProposalMeasure`,
  `Papers.arxiv_2511_10967.proposalMeasureObjective_twoPointProposalMeasure_eq_max`,
  `Papers.arxiv_2511_10967.proposalObjective_lt_proposalWeightMax_of_measure_zero`,
  `Papers.arxiv_2511_10967.proposalObjective_lt_proposalWeightMax_of_isolated`,
  `Papers.arxiv_2511_10967.bimodalGaussianDensity`,
  `Papers.arxiv_2511_10967.tendsto_proposalObjective_bimodalGaussianDensity`,
  `Papers.arxiv_2511_10967.sSup_proposalObjective_eq_proposalWeightMax`
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_10967

/-! ### Proposal weight function and tail decay (Equation (11)) -/

/-- Proposal design weighting function $w(y) := y^2\,[1 - \Pi_\mu(y)]$ from Section 4
(Equations (11) and Proposition 4.2). -/
def proposalWeight (π : ℝ → ℝ) (μ y : ℝ) : ℝ :=
  y ^ 2 * (1 - centeredTargetCDF π μ y)

/-- Definitional formula for `proposalWeight`. -/
theorem proposalWeight_def (π : ℝ → ℝ) (μ : ℝ) :
    proposalWeight π μ = fun y : ℝ ↦ y ^ 2 * (1 - centeredTargetCDF π μ y) := by rfl

/-- Pointwise evaluation of `proposalWeight`. -/
@[simp, grind =]
theorem proposalWeight_apply (π : ℝ → ℝ) (μ y : ℝ) :
    proposalWeight π μ y = y ^ 2 * (1 - centeredTargetCDF π μ y) := by rfl

/-- At $y = 0$, the proposal weight vanishes: $w(0) = 0$. -/
theorem proposalWeight_zero (π : ℝ → ℝ) (μ : ℝ) :
    proposalWeight π μ 0 = 0 := by
  simp [proposalWeight]

/-- For a probability density $\pi$, the proposal weight $w(y)$ is everywhere nonnegative. -/
theorem proposalWeight_nonneg {π : ℝ → ℝ} (hπ : IsProbDensity π) (μ y : ℝ) :
    0 ≤ proposalWeight π μ y := by
  rw [proposalWeight_apply, centeredTargetCDF_apply]
  exact mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (targetCDF_le_one hπ (y + μ)))

/-- Integral representation $w(y) = y^2 \int_{(y + \mu, \infty)} \pi(x)\,\mathrm{d}x$. -/
theorem proposalWeight_eq_mul_integral_Ioi {π : ℝ → ℝ} (hπ : IsProbDensity π) (μ y : ℝ) :
    proposalWeight π μ y = y ^ 2 * ∫ x in Ioi (y + μ), π x := by
  rw [proposalWeight_apply, centeredTargetCDF_apply, one_sub_targetCDF_eq_integral_Ioi hπ]

/-- One-sided Markov tail inequality for `proposalWeight`: for $y \ge 0$,
$y^2\,(1 - \Pi_\mu(y)) \le \int_{(y + \mu, \infty)} (x - \mu)^2\,\pi(x)\,\mathrm{d}x$. -/
theorem proposalWeight_le_setIntegral_Ioi {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    proposalWeight π μ y ≤ ∫ x in Ioi (y + μ), (x - μ) ^ 2 * π x := by
  rw [proposalWeight_eq_mul_integral_Ioi hπ.toIsProbDensity, ← integral_const_mul]
  refine setIntegral_mono_on (hπ.integrable.const_mul (y ^ 2)).integrableOn
    (hπ.integrable_sub_sq_mul μ).integrableOn measurableSet_Ioi fun x hx ↦ ?_
  have hxy : y ≤ x - μ := by linarith [mem_Ioi.mp hx]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy 2) (hπ.nonneg x)

private lemma setIntegral_Iio_sub_eq_Ioi_add_of_symm {π : ℝ → ℝ} {μ : ℝ}
    (hsym : IsSymmetricAbout π μ) (y : ℝ) :
    ∫ x in Iio (μ - y), π x = ∫ x in Ioi (y + μ), π x := by
  have h1 : ∫ x in Iio (μ - y), π x = ∫ x, (Iio (μ - y)).indicator π x :=
    (integral_indicator measurableSet_Iio).symm
  have h2 : ∫ x in Ioi (y + μ), π x = ∫ x, (Ioi (y + μ)).indicator π x :=
    (integral_indicator measurableSet_Ioi).symm
  rw [h1, h2, ← integral_sub_left_eq_self (fun x ↦ (Iio (μ - y)).indicator π x) volume (2 * μ)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hmem : 2 * μ - x ∈ Iio (μ - y) ↔ x ∈ Ioi (y + μ) := by
    simp only [mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
  by_cases hx : x ∈ Ioi (y + μ)
  · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
    have hπeq := isSymmetricAbout_iff.mp hsym (x - μ)
    rw [show μ - (x - μ) = 2 * μ - x by ring, show μ + (x - μ) = x by ring] at hπeq
    exact hπeq
  · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]

/-- Two-sided Markov tail inequality from the proof of Equation (11) (`root.tex:397-400`):
for a target density $\pi$ symmetric about $\mu$ and $y \ge 0$,
$2\,y^2\,(1 - \Pi_\mu(y)) \le \int_{\{x : y < |x - \mu|\}} (x - \mu)^2\,\pi(x)\,\mathrm{d}x$. -/
theorem two_mul_proposalWeight_le_setIntegral_abs_sub_gt {π : ℝ → ℝ} (hπ : IsTargetDensity π)
    {μ : ℝ} (hsym : IsSymmetricAbout π μ) {y : ℝ} (hy : 0 ≤ y) :
    2 * proposalWeight π μ y ≤ ∫ x in {x : ℝ | y < |x - μ|}, (x - μ) ^ 2 * π x := by
  have hset : {x : ℝ | y < |x - μ|} = Iio (μ - y) ∪ Ioi (y + μ) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hdisj : Disjoint (Iio (μ - y)) (Ioi (y + μ)) :=
    disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  have hmeas : MeasurableSet {x : ℝ | y < |x - μ|} := by
    rw [hset]; exact measurableSet_Iio.union measurableSet_Ioi
  have hprob : 2 * (1 - centeredTargetCDF π μ y) = ∫ x in {x : ℝ | y < |x - μ|}, π x := by
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hπ.integrable.integrableOn
      hπ.integrable.integrableOn, setIntegral_Iio_sub_eq_Ioi_add_of_symm hsym,
      centeredTargetCDF_apply, one_sub_targetCDF_eq_integral_Ioi hπ.toIsProbDensity]
    ring
  have hrew : 2 * proposalWeight π μ y = ∫ x in {x : ℝ | y < |x - μ|}, y ^ 2 * π x := by
    rw [proposalWeight_apply,
      show 2 * (y ^ 2 * (1 - centeredTargetCDF π μ y)) =
        y ^ 2 * (2 * (1 - centeredTargetCDF π μ y)) by ring,
      hprob, ← integral_const_mul]
  rw [hrew]
  refine setIntegral_mono_on (hπ.integrable.const_mul (y ^ 2)).integrableOn
    (hπ.integrable_sub_sq_mul μ).integrableOn hmeas fun x hx ↦ ?_
  have hxy : y ^ 2 ≤ (x - μ) ^ 2 := by
    rw [← sq_abs (x - μ)]
    exact pow_le_pow_left₀ hy (le_of_lt hx) 2
  exact mul_le_mul_of_nonneg_right hxy (hπ.nonneg x)

/-- By the Dominated Convergence Theorem, the truncated second central moment
$\int_{(y + \mu, \infty)} (x - \mu)^2\,\pi(x)\,\mathrm{d}x$ converges to $0$ as $y \to \infty$. -/
theorem tendsto_setIntegral_sub_sq_mul_Ioi_atTop {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) :
    Tendsto (fun y : ℝ ↦ ∫ x in Ioi (y + μ), (x - μ) ^ 2 * π x) atTop (𝓝 0) := by
  have hcongr : (fun y : ℝ ↦ ∫ x in Ioi (y + μ), (x - μ) ^ 2 * π x) =
      fun y : ℝ ↦ ∫ x, (Ioi (y + μ)).indicator (fun x ↦ (x - μ) ^ 2 * π x) x := by
    ext y; exact (integral_indicator measurableSet_Ioi).symm
  rw [hcongr, ← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (x - μ) ^ 2 * π x) ?_ ?_
    (hπ.integrable_sub_sq_mul μ) ?_
  · exact Eventually.of_forall fun y ↦
      ((hπ.integrable_sub_sq_mul μ).aestronglyMeasurable).indicator measurableSet_Ioi
  · refine Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Ioi (y + μ)
    · rw [indicator_of_mem hx, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hπ.nonneg x))]
    · rw [indicator_of_notMem hx, abs_zero]
      exact mul_nonneg (sq_nonneg _) (hπ.nonneg x)
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (x - μ)] with y hy
    have hnot : x ∉ Ioi (y + μ) := by simp only [mem_Ioi, not_lt]; linarith
    exact (indicator_of_notMem hnot _).symm

/-- **Equation (11)** of `arXiv:2511.10967v2`:
for any target density $\pi$ with finite second moment,
$\lim_{y \to \infty} w(y) = \lim_{y \to \infty} y^2\,[1 - \Pi_\mu(y)] = 0$. -/
theorem tendsto_proposalWeight_atTop {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) :
    Tendsto (proposalWeight π μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setIntegral_sub_sq_mul_Ioi_atTop hπ μ)
    (Eventually.of_forall fun y ↦ proposalWeight_nonneg hπ.toIsProbDensity μ y) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact proposalWeight_le_setIntegral_Ioi hπ μ hy

/-! ### Continuity, Extreme Value Theorem existence of $w_{\max}$, and maximizer set -/

/-- For a probability density $\pi$, the cumulative distribution function `targetCDF π` is
continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_targetCDF {π : ℝ → ℝ} (hπ : IsProbDensity π) :
    Continuous (targetCDF π) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcongr : targetCDF π = fun x : ℝ ↦ ∫ t, (Iic x).indicator π t := by
    ext x; rw [targetCDF_apply, integral_indicator measurableSet_Iic]
  rw [ContinuousAt, hcongr]
  refine tendsto_integral_filter_of_dominated_convergence π ?_ ?_ hπ.integrable ?_
  · exact Eventually.of_forall fun x ↦
      hπ.integrable.aestronglyMeasurable.indicator measurableSet_Iic
  · refine Eventually.of_forall fun x ↦ ae_of_all _ fun t ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Iic x
    · rw [indicator_of_mem ht, abs_of_nonneg (hπ.nonneg t)]
    · rw [indicator_of_notMem ht, abs_zero]; exact hπ.nonneg t
  · have hae : ∀ᵐ t : ℝ ∂volume, t ≠ x₀ := by
      rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · filter_upwards [eventually_gt_nhds hlt] with x hx
      rw [indicator_of_mem hlt.le, indicator_of_mem hx.le]
    · filter_upwards [eventually_lt_nhds hgt] with x hx
      rw [indicator_of_notMem (not_le.mpr hgt), indicator_of_notMem (not_le.mpr hx)]

/-- For a probability density $\pi$, `centeredTargetCDF π μ` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_centeredTargetCDF {π : ℝ → ℝ} (hπ : IsProbDensity π) (μ : ℝ) :
    Continuous (centeredTargetCDF π μ) := by
  rw [centeredTargetCDF_def]
  exact (continuous_targetCDF hπ).comp (continuous_id.add continuous_const)

/-- For a probability density $\pi$, `proposalWeight π μ` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_proposalWeight {π : ℝ → ℝ} (hπ : IsProbDensity π) (μ : ℝ) :
    Continuous (proposalWeight π μ) := by
  rw [proposalWeight_def]
  exact (continuous_id.pow 2).mul (continuous_const.sub (continuous_centeredTargetCDF hπ μ))

/-- Supremum $w_{\max} := \sup_{y \ge 0} w(y)$ of the proposal weight function on $[0, \infty)$
(Section 4, Proposition 4.2). -/
def proposalWeightMax (π : ℝ → ℝ) (μ : ℝ) : ℝ :=
  sSup (proposalWeight π μ '' Ici 0)

/-- Definitional formula for `proposalWeightMax`. -/
theorem proposalWeightMax_def (π : ℝ → ℝ) (μ : ℝ) :
    proposalWeightMax π μ = sSup (proposalWeight π μ '' Ici 0) := by rfl

/-- Maximizer set $\mathcal{M} := \{y \ge 0 : w(y) = w_{\max}\}$ of the proposal weight function
on $[0, \infty)$ (Proposition 4.2). -/
def proposalMaximizerSet (π : ℝ → ℝ) (μ : ℝ) : Set ℝ :=
  {y : ℝ | 0 ≤ y ∧ proposalWeight π μ y = proposalWeightMax π μ}

/-- Definitional formula for `proposalMaximizerSet`. -/
theorem proposalMaximizerSet_def (π : ℝ → ℝ) (μ : ℝ) :
    proposalMaximizerSet π μ =
      {y : ℝ | 0 ≤ y ∧ proposalWeight π μ y = proposalWeightMax π μ} := by rfl

/-- Membership characterization for `proposalMaximizerSet`. -/
@[simp, grind =]
theorem mem_proposalMaximizerSet_iff {π : ℝ → ℝ} {μ y : ℝ} :
    y ∈ proposalMaximizerSet π μ ↔ 0 ≤ y ∧ proposalWeight π μ y = proposalWeightMax π μ := by
  rfl

/-- Extreme Value Theorem on $[0, \infty)$: because $w(0) = 0$, $w$ is continuous, and
$\lim_{y \to \infty} w(y) = 0$, the proposal weight attains a global maximum on $[0, \infty)$. -/
theorem exists_isMaxOn_proposalWeight_Ici {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) :
    ∃ yStar ∈ Ici (0 : ℝ), IsMaxOn (proposalWeight π μ) (Ici 0) yStar := by
  by_cases hpos : ∃ y₀ : ℝ, 0 ≤ y₀ ∧ 0 < proposalWeight π μ y₀
  · obtain ⟨y₀, hy₀, hwy₀⟩ := hpos
    have hlim := (tendsto_order.mp (tendsto_proposalWeight_atTop hπ μ)).2 _ hwy₀
    rw [eventually_atTop] at hlim
    obtain ⟨R₀, hR₀⟩ := hlim
    let R := max R₀ y₀
    have h0R : 0 ≤ R := hy₀.trans (le_max_right R₀ y₀)
    obtain ⟨yStar, hyStar_mem, hyStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h0R)
        (continuous_proposalWeight hπ.toIsProbDensity μ).continuousOn
    refine ⟨yStar, hyStar_mem.1, fun y hy ↦ ?_⟩
    rcases le_or_gt y R with hyR | hyR
    · exact hyStar_max ⟨hy, hyR⟩
    · have hyR₀ : R₀ ≤ y := (le_max_left R₀ y₀).trans hyR.le
      have hy₀_mem : y₀ ∈ Icc 0 R := ⟨hy₀, le_max_right R₀ y₀⟩
      exact (hR₀ y hyR₀).le.trans (hyStar_max hy₀_mem)
  · push Not at hpos
    refine ⟨0, le_rfl, fun y hy ↦ ?_⟩
    rw [proposalWeight_zero]
    exact hpos y hy

/-- For a target density $\pi$, the image `proposalWeight π μ '' Ici 0` is bounded above. -/
theorem bddAbove_image_proposalWeight_Ici {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) :
    BddAbove (proposalWeight π μ '' Ici 0) := by
  obtain ⟨yStar, _, hmax⟩ := exists_isMaxOn_proposalWeight_Ici hπ μ
  refine ⟨proposalWeight π μ yStar, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-- For $y \ge 0$, `proposalWeight π μ y ≤ proposalWeightMax π μ`. -/
theorem le_proposalWeightMax {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    proposalWeight π μ y ≤ proposalWeightMax π μ :=
  le_csSup (bddAbove_image_proposalWeight_Ici hπ μ) ⟨y, hy, rfl⟩

/-- The maximum proposal weight $w_{\max}$ is nonnegative. -/
theorem proposalWeightMax_nonneg {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) :
    0 ≤ proposalWeightMax π μ := by
  simpa [proposalWeight_zero] using le_proposalWeightMax hπ μ le_rfl

/-- If $y \ge 0$ does not lie in $\mathcal{M}$, then $w(y) < w_{\max}$ strictly. -/
theorem proposalWeight_lt_proposalWeightMax_of_notMem {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ)
    {y : ℝ} (hy : 0 ≤ y) (hnot : y ∉ proposalMaximizerSet π μ) :
    proposalWeight π μ y < proposalWeightMax π μ := by
  refine (le_proposalWeightMax hπ μ hy).lt_of_ne fun heq ↦ hnot ⟨hy, heq⟩

/-- For any target density $\pi$, the maximizer set $\mathcal{M} = \mathrm{proposalMaximizerSet}$
is nonempty (`root.tex:413, 443`). -/
theorem nonempty_proposalMaximizerSet {π : ℝ → ℝ} (hπ : IsTargetDensity π) (μ : ℝ) :
    (proposalMaximizerSet π μ).Nonempty := by
  obtain ⟨yStar, hyStar, hmax⟩ := exists_isMaxOn_proposalWeight_Ici hπ μ
  refine ⟨yStar, hyStar, le_antisymm (le_proposalWeightMax hπ μ hyStar) ?_⟩
  rw [proposalWeightMax_def]
  refine csSup_le ⟨proposalWeight π μ 0, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-! ### Differentiability and first-order optimality condition (Equation (12)) -/

/-- Fundamental Theorem of Calculus for `targetCDF`: if $\pi$ is a probability density continuous
at $x$, then $\Pi'(x) = \pi(x)$. -/
theorem hasDerivAt_targetCDF {π : ℝ → ℝ} (hπ : IsProbDensity π) {x : ℝ}
    (hcont : ContinuousAt π x) :
    HasDerivAt (targetCDF π) (π x) x := by
  have hIoi : HasDerivAt (fun u : ℝ ↦ ∫ s in Ioi u, π s) (-π x) x :=
    hπ.integrable.integrableOn.hasDerivAt_integral_Ioi (a := x - 1) hcont (by linarith)
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - ∫ s in Ioi u, π s) (π x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hIoi
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  linarith [one_sub_targetCDF_eq_integral_Ioi hπ u]

/-- Derivative of `centeredTargetCDF`: if $\pi$ is continuous at $y + \mu$, then
$\Pi_\mu'(y) = \pi(y + \mu)$. -/
theorem hasDerivAt_centeredTargetCDF {π : ℝ → ℝ} (hπ : IsProbDensity π) (μ : ℝ) {y : ℝ}
    (hcont : ContinuousAt π (y + μ)) :
    HasDerivAt (centeredTargetCDF π μ) (π (y + μ)) y := by
  have hcomp := (hasDerivAt_targetCDF hπ hcont).comp y ((hasDerivAt_id y).add_const μ)
  rw [mul_one] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ centeredTargetCDF_apply π μ x)

/-- Derivative of `proposalWeight`: if $\pi$ is continuous at $y + \mu$, then
$w'(y) = 2\,y\,[1 - \Pi_\mu(y)] - y^2\,\pi(y + \mu)$. -/
theorem hasDerivAt_proposalWeight {π : ℝ → ℝ} (hπ : IsProbDensity π) (μ : ℝ) {y : ℝ}
    (hcont : ContinuousAt π (y + μ)) :
    HasDerivAt (proposalWeight π μ)
      (2 * y * (1 - centeredTargetCDF π μ y) - y ^ 2 * π (y + μ)) y := by
  rw [proposalWeight_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - centeredTargetCDF π μ t) (-π (y + μ)) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_centeredTargetCDF hπ μ hcont)
  exact (h1.fun_mul h2).congr_deriv (by ring)

/-- **Equation (12)** of `arXiv:2511.10967v2`:
at any positive local maximizer $y^* > 0$ of `proposalWeight π μ` where $\pi$ is continuous at
$y^* + \mu$, the first-order optimality condition
$2\,[1 - \Pi_\mu(y^*)] = y^*\,\pi(y^* + \mu)$ holds. -/
theorem first_order_condition_of_isLocalMax {π : ℝ → ℝ} (hπ : IsProbDensity π) {μ yStar : ℝ}
    (hyStar : 0 < yStar) (hmax : IsLocalMax (proposalWeight π μ) yStar)
    (hcont : ContinuousAt π (yStar + μ)) :
    2 * (1 - centeredTargetCDF π μ yStar) = yStar * π (yStar + μ) := by
  have hd := (hasDerivAt_proposalWeight hπ μ hcont).deriv
  rw [hmax.deriv_eq_zero] at hd
  have hmul : yStar * (2 * (1 - centeredTargetCDF π μ yStar) - yStar * π (yStar + μ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hyStar.ne'
  · linarith

/-- Specialization of Equation (12) to any positive global maximizer
$y^* \in \mathcal{M} = \mathrm{proposalMaximizerSet}(\pi, \mu)$. -/
theorem first_order_condition_of_mem_proposalMaximizerSet {π : ℝ → ℝ} (hπ : IsTargetDensity π)
    {μ yStar : ℝ} (hmem : yStar ∈ proposalMaximizerSet π μ) (hyStar : 0 < yStar)
    (hcont : ContinuousAt π (yStar + μ)) :
    2 * (1 - centeredTargetCDF π μ yStar) = yStar * π (yStar + μ) := by
  refine first_order_condition_of_isLocalMax hπ.toIsProbDensity hyStar ?_ hcont
  filter_upwards [eventually_gt_nhds hyStar] with y hy
  rw [hmem.2]
  exact le_proposalWeightMax hπ μ hy.le

/-! ### Log-concave hazard rate analysis (Remark 4.1) -/

/-- Hazard rate $g(y) := \pi(y) / (1 - \Pi(y))$ from Remark 4.1 (`root.tex:423`). -/
def targetHazardRate (π : ℝ → ℝ) (y : ℝ) : ℝ :=
  π y / (1 - targetCDF π y)

/-- Definitional formula for `targetHazardRate`. -/
theorem targetHazardRate_def (π : ℝ → ℝ) :
    targetHazardRate π = fun y : ℝ ↦ π y / (1 - targetCDF π y) := by rfl

/-- Pointwise evaluation of `targetHazardRate`. -/
@[simp, grind =]
theorem targetHazardRate_apply (π : ℝ → ℝ) (y : ℝ) :
    targetHazardRate π y = π y / (1 - targetCDF π y) := by rfl

/-- Scaled hazard rate $h(y) := y\,g(y) = y\,\pi(y) / (1 - \Pi(y))$ from Remark 4.1
(`root.tex:423`). -/
def scaledHazardRate (π : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * targetHazardRate π y

/-- Definitional formula for `scaledHazardRate`. -/
theorem scaledHazardRate_def (π : ℝ → ℝ) :
    scaledHazardRate π = fun y : ℝ ↦ y * targetHazardRate π y := by rfl

/-- Pointwise evaluation of `scaledHazardRate`. -/
@[simp, grind =]
theorem scaledHazardRate_apply (π : ℝ → ℝ) (y : ℝ) :
    scaledHazardRate π y = y * targetHazardRate π y := by rfl

/-- At $y = 0$, the scaled hazard rate vanishes: $h(0) = 0$. -/
theorem scaledHazardRate_zero (π : ℝ → ℝ) :
    scaledHazardRate π 0 = 0 := by
  simp [scaledHazardRate]

/-- Lower bound $h(y) \ge y\,g(0)$ for $y \ge 0$ when $g$ is monotone nondecreasing on
$[0, \infty)$ (Remark 4.1, `root.tex:424-425`). -/
theorem mul_targetHazardRate_zero_le_scaledHazardRate {π : ℝ → ℝ}
    (hg_mono : MonotoneOn (targetHazardRate π) (Ici 0)) {y : ℝ} (hy : 0 ≤ y) :
    y * targetHazardRate π 0 ≤ scaledHazardRate π y :=
  mul_le_mul_of_nonneg_left (hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy) hy

/-- Strict monotonicity of $h(y) = y\,g(y)$ on $[0, \infty)$ when $g$ is monotone nondecreasing
on $[0, \infty)$ with $g(0) > 0$ (Remark 4.1, `root.tex:423`). -/
theorem strictMonoOn_scaledHazardRate {π : ℝ → ℝ}
    (hg_mono : MonotoneOn (targetHazardRate π) (Ici 0))
    (hg0 : 0 < targetHazardRate π 0) :
    StrictMonoOn (scaledHazardRate π) (Ici 0) := by
  intro x hx y hy hxy
  rw [scaledHazardRate_apply, scaledHazardRate_apply]
  have hgx_pos : 0 < targetHazardRate π x :=
    hg0.trans_le (hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx)
  have hgx_le_gy : targetHazardRate π x ≤ targetHazardRate π y := hg_mono hx hy hxy.le
  calc x * targetHazardRate π x
      < y * targetHazardRate π x := mul_lt_mul_of_pos_right hxy hgx_pos
    _ ≤ y * targetHazardRate π y := mul_le_mul_of_nonneg_left hgx_le_gy hy

/-- Divergence $\lim_{y \to +\infty} h(y) = +\infty$ when $g$ is monotone nondecreasing on
$[0, \infty)$ with $g(0) > 0$ (Remark 4.1, `root.tex:423-426`). -/
theorem tendsto_scaledHazardRate_atTop {π : ℝ → ℝ}
    (hg_mono : MonotoneOn (targetHazardRate π) (Ici 0))
    (hg0 : 0 < targetHazardRate π 0) :
    Tendsto (scaledHazardRate π) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const hg0)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact mul_targetHazardRate_zero_le_scaledHazardRate hg_mono hy

/-- Equivalence between $h(y) = 2$ and the centered $\mu = 0$ first-order condition
$2\,[1 - \Pi(y)] = y\,\pi(y)$ whenever $\Pi(y) < 1$. -/
theorem scaledHazardRate_eq_two_iff {π : ℝ → ℝ} {y : ℝ} (hCDF : targetCDF π y < 1) :
    scaledHazardRate π y = 2 ↔ 2 * (1 - targetCDF π y) = y * π y := by
  have hne : 1 - targetCDF π y ≠ 0 := sub_ne_zero.mpr hCDF.ne'
  rw [scaledHazardRate_apply, targetHazardRate_apply, ← mul_div_assoc, div_eq_iff hne, eq_comm]

/-- **Remark 4.1** of `arXiv:2511.10967v2` (`root.tex:421-428`):
if the hazard rate $g(y) = \pi(y) / (1 - \Pi(y))$ is continuous and monotone nondecreasing on
$[0, \infty)$ with $g(0) > 0$, then the equation $h(y) = 2$ admits a unique positive solution
$y^* > 0$. -/
theorem existsUnique_scaledHazardRate_eq_two {π : ℝ → ℝ}
    (hg_cont : ContinuousOn (targetHazardRate π) (Ici 0))
    (hg_mono : MonotoneOn (targetHazardRate π) (Ici 0))
    (hg0 : 0 < targetHazardRate π 0) :
    ∃! y : ℝ, 0 < y ∧ scaledHazardRate π y = 2 := by
  have hh_cont : ContinuousOn (scaledHazardRate π) (Ici 0) :=
    continuousOn_id.mul hg_cont
  have hh_top := tendsto_scaledHazardRate_atTop hg_mono hg0
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hh_top 2).exists_forall_of_atTop
  let R := max M 1
  have h0R : (0 : ℝ) ≤ R := by positivity
  obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ :=
    intermediate_value_Icc h0R (hh_cont.mono Icc_subset_Ici_self)
      ⟨by rw [scaledHazardRate_zero]; norm_num, hM R (le_max_left M 1)⟩
  have hyStar_pos : 0 < yStar := hyStar_mem.1.lt_of_ne' fun h0 ↦ by
    rw [h0, scaledHazardRate_zero] at hyStar_eq
    norm_num at hyStar_eq
  refine ⟨yStar, ⟨hyStar_pos, hyStar_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦
    (strictMonoOn_scaledHazardRate hg_mono hg0).injOn hy_pos.le hyStar_pos.le
      (hy_eq.trans hyStar_eq.symm)⟩

/-- First-order equation form of Remark 4.1: under the assumptions of
`existsUnique_scaledHazardRate_eq_two` and $\Pi(y) < 1$ for all $y > 0$, there is a unique
$y^* > 0$ satisfying $2\,[1 - \Pi(y^*)] = y^*\,\pi(y^*)$. -/
theorem existsUnique_first_order_condition_of_monotoneOn_hazardRate {π : ℝ → ℝ}
    (hg_cont : ContinuousOn (targetHazardRate π) (Ici 0))
    (hg_mono : MonotoneOn (targetHazardRate π) (Ici 0))
    (hg0 : 0 < targetHazardRate π 0)
    (hCDF : ∀ y > 0, targetCDF π y < 1) :
    ∃! y : ℝ, 0 < y ∧ 2 * (1 - targetCDF π y) = y * π y := by
  have hex := existsUnique_scaledHazardRate_eq_two hg_cont hg_mono hg0
  refine existsUnique_congr (fun y ↦ and_congr_right fun hy ↦ ?_) |>.mp hex
  exact scaledHazardRate_eq_two_iff (hCDF y hy)

/-- Helper: if a probability density $\pi$ is strictly positive everywhere on $\mathbb{R}$, then
its survival function $1 - \Pi(z) = \int_{(z, \infty)} \pi(x)\,\mathrm{d}x$ is strictly positive
for every $z \in \mathbb{R}$. -/
private lemma one_sub_targetCDF_pos_of_pos {π : ℝ → ℝ}
    (hπ : IsProbDensity π) (hπ_pos : ∀ x : ℝ, 0 < π x) (z : ℝ) :
    0 < 1 - targetCDF π z := by
  rw [one_sub_targetCDF_eq_integral_Ioi hπ z]
  have hnn : 0 ≤ ∫ x in Ioi z, π x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (hπ_pos x).le
  refine hnn.lt_of_ne' fun hzero ↦ ?_
  have hae0 : π =ᵐ[volume.restrict (Ioi z)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ (hπ_pos x).le)
      hπ.integrable.integrableOn).mp hzero
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae0
  have hnull : volume (Ioi z) = 0 := by
    rw [← compl_compl (Ioi z), ← mem_ae_iff]
    filter_upwards [hae0] with x hx hmem
    exact (hπ_pos x).ne' (hx hmem)
  rw [Real.volume_Ioi] at hnull
  exact ENNReal.top_ne_zero hnull

/-- **Remark 4.1 (Log-concavity implies monotone increasing hazard rate)** (`root.tex:421-428`):
if $\pi$ is a strictly positive log-concave probability density on $\mathbb{R}$, then its hazard
rate $g(y) = \pi(y) / (1 - \Pi(y))$ is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_targetHazardRate_of_logConcave {π : ℝ → ℝ}
    (hπ : IsProbDensity π) (hπ_pos : ∀ x : ℝ, 0 < π x)
    (hlog : ConcaveOn ℝ univ (fun x : ℝ ↦ Real.log (π x))) :
    MonotoneOn (targetHazardRate π) (Ici 0) := by
  intro x _ y _ hxy
  rw [targetHazardRate_apply, targetHazardRate_apply]
  have htx : 0 < 1 - targetCDF π x := one_sub_targetCDF_pos_of_pos hπ hπ_pos x
  have hty : 0 < 1 - targetCDF π y := one_sub_targetCDF_pos_of_pos hπ hπ_pos y
  rw [div_le_div_iff₀ htx hty]
  have htail : ∀ z : ℝ, 1 - targetCDF π z = ∫ u in Ioi (0 : ℝ), π (z + u) := by
    intro z
    rw [one_sub_targetCDF_eq_integral_Ioi hπ z, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (fun t : ℝ ↦ (Ioi z).indicator π t) z]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · have hzu : z < z + u := by linarith
      simp [hu, hzu]
    · have hzu : ¬(z < z + u) := by linarith
      simp [hu, hzu]
  rw [htail x, htail y, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on
    ((hπ.integrable.comp_add_left y).integrableOn.const_mul (π x))
    ((hπ.integrable.comp_add_left x).integrableOn.const_mul (π y))
    measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := mem_Ioi.mp hu
  set d : ℝ := y + u - x
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  set θ : ℝ := (y - x) / d
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxy) hd_pos.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one hd_pos).mpr (by dsimp only [d]; linarith)
    linarith
  have hθd : θ * d = y - x := div_mul_cancel₀ (y - x) hd_pos.ne'
  have hcomb1 : (1 - θ) • x + θ • (y + u) = y := by
    simp only [smul_eq_mul]
    have : (1 - θ) * x + θ * (y + u) = x + θ * d := by dsimp only [d]; ring
    linarith
  have hcomb2 : θ • x + (1 - θ) • (y + u) = x + u := by
    simp only [smul_eq_mul]
    have : θ * x + (1 - θ) * (y + u) = y + u - θ * d := by dsimp only [d]; ring
    linarith
  have h1 := hlog.2 (mem_univ x) (mem_univ (y + u)) hθ1 hθ0 (by ring)
  have h2 := hlog.2 (mem_univ x) (mem_univ (y + u)) hθ0 hθ1 (by ring)
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  simp only [smul_eq_mul] at h1 h2
  have hlog_le : Real.log (π x * π (y + u)) ≤ Real.log (π y * π (x + u)) := by
    rw [Real.log_mul (hπ_pos x).ne' (hπ_pos (y + u)).ne',
      Real.log_mul (hπ_pos y).ne' (hπ_pos (x + u)).ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (mul_pos (hπ_pos x) (hπ_pos (y + u))),
    Real.exp_log (mul_pos (hπ_pos y) (hπ_pos (x + u)))] at hexp

/-- **Remark 4.1 (Uniqueness of first-order solution for log-concave targets)**
(`root.tex:421-428`):
if $\pi$ is a continuous, strictly positive, log-concave probability density on $\mathbb{R}$, then
the centered first-order optimality equation $2\,[1 - \Pi(y)] = y\,\pi(y)$ admits a unique
positive solution $y^* > 0$. -/
theorem existsUnique_first_order_condition_of_logConcave {π : ℝ → ℝ}
    (hπ : IsProbDensity π) (hπ_pos : ∀ x : ℝ, 0 < π x) (hπ_cont : Continuous π)
    (hlog : ConcaveOn ℝ univ (fun x : ℝ ↦ Real.log (π x))) :
    ∃! y : ℝ, 0 < y ∧ 2 * (1 - targetCDF π y) = y * π y := by
  have hg_cont : ContinuousOn (targetHazardRate π) (Ici 0) := by
    rw [targetHazardRate_def]
    exact hπ_cont.continuousOn.div
      (continuous_const.sub (continuous_targetCDF hπ)).continuousOn
      fun y _ ↦ (one_sub_targetCDF_pos_of_pos hπ hπ_pos y).ne'
  have hg0 : 0 < targetHazardRate π 0 :=
    div_pos (hπ_pos 0) (one_sub_targetCDF_pos_of_pos hπ hπ_pos 0)
  have hCDF : ∀ y > 0, targetCDF π y < 1 := fun y _ ↦
    sub_pos.mp (one_sub_targetCDF_pos_of_pos hπ hπ_pos y)
  exact existsUnique_first_order_condition_of_monotoneOn_hazardRate
    hg_cont (monotoneOn_targetHazardRate_of_logConcave hπ hπ_pos hlog) hg0 hCDF

/-! ### Proposition 4.2: Attainment over measures, non-attainment over densities, approximation -/

/-- Proposal design objective functional
$\mathcal{J}(\phi) := 4 \int_0^\infty w(s)\,\phi(2s)\,\mathrm{d}s$ from Proposition 4.2
(`root.tex:439`). -/
def proposalObjective (π : ℝ → ℝ) (μ : ℝ) (ϕ : ℝ → ℝ) : ℝ :=
  4 * ∫ s in Ioi 0, proposalWeight π μ s * ϕ (2 * s)

/-- Definitional formula for `proposalObjective`. -/
theorem proposalObjective_def (π : ℝ → ℝ) (μ : ℝ) (ϕ : ℝ → ℝ) :
    proposalObjective π μ ϕ = 4 * ∫ s in Ioi 0, proposalWeight π μ s * ϕ (2 * s) := by rfl

/-- Pointwise evaluation of `proposalObjective`. -/
@[simp, grind =]
theorem proposalObjective_apply (π : ℝ → ℝ) (μ : ℝ) (ϕ : ℝ → ℝ) :
    proposalObjective π μ ϕ = 4 * ∫ s in Ioi 0, proposalWeight π μ s * ϕ (2 * s) := by rfl

/-- **Equation (9) (`\label{recall prop}`, `root.tex:368-373`)**:
For a symmetric random-walk proposal $\phi$ (`IsProbDensity ϕ`, `IsSymmetric0 ϕ`) and a target
density $\pi$ (`IsTargetDensity π`) symmetric and unimodal about $\mu$
(`IsSymmetricUnimodalAbout π μ`), the unit-lag covariance decomposes into a target-only term and a
term linear in $\phi$:
$$\mathrm{Cov}(X_t, X_{t+1}) =
  4 \int_{(0, \infty)} x\,\bigl(1 - \Pi_\mu(x)\bigr)\,\mathrm{d}x -
  16 \int_{(0, \infty)} x^2\,\phi(2x)\,\bigl(1 - \Pi_\mu(x)\bigr)\,\mathrm{d}x =
  4 \int_{(0, \infty)} x\,\bigl(1 - \Pi_\mu(x)\bigr)\,\mathrm{d}x - 4\,\mathcal{J}(\phi).$$ -/
theorem mhUnitLagCov_eq_four_mul_integral_sub_four_mul_proposalObjective {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      4 * (∫ x in Ioi 0, x * (1 - centeredTargetCDF π μ x)) - 4 * proposalObjective π μ ϕ := by
  rw [mhUnitLagCov_eq_sub_sixteen_mul_integral_Ioi hπ hπ_uni hϕ hϕ_sym,
    targetVar_eq_four_mul_integral_Ioi hπ hπ_uni.symm, proposalObjective_apply]
  have hcongr :
      (∫ x in Ioi 0, x ^ 2 * ϕ (2 * x) * (1 - centeredTargetCDF π μ x)) =
        ∫ s in Ioi 0, proposalWeight π μ s * ϕ (2 * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [proposalWeight_apply]
    ring
  rw [hcongr]
  ring

/-- **Variance-minus-objective decomposition (`root.tex:368-376, 437-440`)**:
Under the hypotheses of Theorem 3.4,
$\mathrm{Cov}(X_t, X_{t+1}) = \sigma_\pi^2 - 4\,\mathcal{J}(\phi)$. -/
theorem mhUnitLagCov_eq_targetVar_sub_four_mul_proposalObjective {π ϕ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) = targetVar π - 4 * proposalObjective π μ ϕ := by
  rw [mhUnitLagCov_eq_four_mul_integral_sub_four_mul_proposalObjective hπ hπ_uni hϕ hϕ_sym,
    targetVar_eq_four_mul_integral_Ioi hπ hπ_uni.symm]

/-- **Equivalence between minimizing unit-lag covariance and maximizing $\mathcal{J}(\phi)$**
(`root.tex:375-376`):
for two symmetric random-walk proposals $\phi_1, \phi_2$,
$\mathrm{Cov}(X_t, X_{t+1}; \phi_1) \le \mathrm{Cov}(X_t, X_{t+1}; \phi_2)$ if and only if
$\mathcal{J}(\phi_2) \le \mathcal{J}(\phi_1)$. -/
theorem mhUnitLagCov_le_iff_proposalObjective_le {π ϕ₁ ϕ₂ : ℝ → ℝ} {μ : ℝ}
    (hπ : IsTargetDensity π) (hπ_uni : IsSymmetricUnimodalAbout π μ)
    (hϕ₁ : IsProbDensity ϕ₁) (hϕ₁_sym : IsSymmetric0 ϕ₁)
    (hϕ₂ : IsProbDensity ϕ₂) (hϕ₂_sym : IsSymmetric0 ϕ₂) :
    mhUnitLagCov π (rwProposal ϕ₁) ≤ mhUnitLagCov π (rwProposal ϕ₂) ↔
      proposalObjective π μ ϕ₂ ≤ proposalObjective π μ ϕ₁ := by
  rw [mhUnitLagCov_eq_targetVar_sub_four_mul_proposalObjective hπ hπ_uni hϕ₁ hϕ₁_sym,
    mhUnitLagCov_eq_targetVar_sub_four_mul_proposalObjective hπ hπ_uni hϕ₂ hϕ₂_sym]
  constructor <;> intro h <;> linarith

/-- Measure-theoretic proposal design objective functional
$\mathcal{J}_{\mathrm{meas}}(\nu) := \int_{\mathbb{R}} w(|x| / 2)\,\mathrm{d}\nu(x)$ extending
$\mathcal{J}$ to arbitrary probability measures $\nu$ on $\mathbb{R}$ (Proposition 4.2,
`root.tex:444-445`). -/
def proposalMeasureObjective (π : ℝ → ℝ) (μ : ℝ) (ν : Measure ℝ) : ℝ :=
  ∫ x : ℝ, proposalWeight π μ (|x| / 2) ∂ν

/-- Definitional formula for `proposalMeasureObjective`. -/
theorem proposalMeasureObjective_def (π : ℝ → ℝ) (μ : ℝ) (ν : Measure ℝ) :
    proposalMeasureObjective π μ ν = ∫ x : ℝ, proposalWeight π μ (|x| / 2) ∂ν := by rfl

/-- Pointwise evaluation of `proposalMeasureObjective`. -/
@[simp, grind =]
theorem proposalMeasureObjective_apply (π : ℝ → ℝ) (μ : ℝ) (ν : Measure ℝ) :
    proposalMeasureObjective π μ ν = ∫ x : ℝ, proposalWeight π μ (|x| / 2) ∂ν := by rfl

private lemma setIntegral_even_Ioi {f : ℝ → ℝ} (hf : Integrable f volume)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x in Ioi (0 : ℝ), f x = (1 / 2) * ∫ x : ℝ, f x := by
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hf
  rw [compl_Iic] at hsplit
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hmem : -x ∈ Iio (0 : ℝ) ↔ x ∈ Ioi (0 : ℝ) := by
      simp only [mem_Iio, mem_Ioi, neg_lt_zero]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, heven x]
    · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
  linarith

private lemma setIntegral_comp_two_mul_Ioi (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g (2 * s) = (1 / 2) * ∫ x in Ioi (0 : ℝ), g x := by
  simpa [smul_eq_mul] using integral_comp_mul_left_Ioi g 0 zero_lt_two

/-- For a symmetric probability density $\phi$, the rescaled half-line density $h(s) = 2\,\phi(2s)$
satisfies $\int_0^\infty 2\,\phi(2s)\,\mathrm{d}s = 1 / 2$ (Proof of Proposition 4.2,
`root.tex:452`). -/
theorem setIntegral_two_mul_comp_two_mul_Ioi {ϕ : ℝ → ℝ} (hϕ : IsProbDensity ϕ)
    (hsym : IsSymmetric0 ϕ) :
    ∫ s in Ioi (0 : ℝ), 2 * ϕ (2 * s) = 1 / 2 := by
  rw [integral_const_mul, setIntegral_comp_two_mul_Ioi,
    setIntegral_even_Ioi hϕ.integrable (isSymmetric0_iff.mp hsym), hϕ.integral_eq_one]
  ring

/-- For a symmetric function $\phi$ and any target density $\pi$,
$\mathcal{J}(\phi) = \int_{\mathbb{R}} w(|x| / 2)\,\phi(x)\,\mathrm{d}x$. -/
theorem proposalObjective_eq_integral_univ {π ϕ : ℝ → ℝ} (hπ : IsTargetDensity π)
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetric0 ϕ) (μ : ℝ) :
    proposalObjective π μ ϕ = ∫ x : ℝ, proposalWeight π μ (|x| / 2) * ϕ x := by
  have hint : Integrable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2) * ϕ x) volume := by
    refine (hϕ.integrable.const_mul (proposalWeightMax π μ)).mono'
      (((continuous_proposalWeight hπ.toIsProbDensity μ).comp
        (continuous_abs.div_const 2)).measurable.mul hϕ.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ |x| / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (proposalWeight_nonneg hπ.toIsProbDensity μ _) (hϕ.nonneg x))]
    exact mul_le_mul_of_nonneg_right (le_proposalWeightMax hπ μ h0) (hϕ.nonneg x)
  have heven : ∀ x : ℝ,
      proposalWeight π μ (|-x| / 2) * ϕ (-x) = proposalWeight π μ (|x| / 2) * ϕ x := by
    intro x; rw [abs_neg, isSymmetric0_iff.mp hsym x]
  have hIoi := setIntegral_even_Ioi hint heven
  have hscale := setIntegral_comp_two_mul_Ioi (fun x : ℝ ↦ proposalWeight π μ (|x| / 2) * ϕ x)
  have hcongr : ∫ s in Ioi (0 : ℝ), proposalWeight π μ (|2 * s| / 2) * ϕ (2 * s) =
      ∫ s in Ioi (0 : ℝ), proposalWeight π μ s * ϕ (2 * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := mem_Ioi.mp hs
    rw [abs_of_pos (by linarith : 0 < 2 * s), mul_div_cancel_left₀ s two_ne_zero]
  rw [hcongr] at hscale
  rw [proposalObjective_apply, hscale]
  linarith

/-- Bridge between `proposalObjective` and `proposalMeasureObjective`: for any symmetric
probability density $\phi$, $\mathcal{J}(\phi)$ coincides with
$\mathcal{J}_{\mathrm{meas}}(\mathrm{volume}.\mathrm{withDensity}(\phi))$. -/
theorem proposalObjective_eq_proposalMeasureObjective {π ϕ : ℝ → ℝ} (hπ : IsTargetDensity π)
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetric0 ϕ) (μ : ℝ) :
    proposalObjective π μ ϕ =
      proposalMeasureObjective π μ (volume.withDensity (fun x ↦ ENNReal.ofReal (ϕ x))) := by
  rw [proposalMeasureObjective_apply,
    integral_withDensity_eq_integral_toReal_smul hϕ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    proposalObjective_eq_integral_univ hπ hϕ hsym μ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hϕ.nonneg x), mul_comm]

/-- For any probability measure $\nu$ on $\mathbb{R}$,
$\mathcal{J}_{\mathrm{meas}}(\nu) \le w_{\max}$. -/
theorem proposalMeasureObjective_le_proposalWeightMax {π : ℝ → ℝ} (hπ : IsTargetDensity π)
    (μ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    proposalMeasureObjective π μ ν ≤ proposalWeightMax π μ := by
  rw [proposalMeasureObjective_apply]
  have hint : Integrable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2)) ν := by
    refine (integrable_const (proposalWeightMax π μ)).mono'
      (((continuous_proposalWeight hπ.toIsProbDensity μ).comp
        (continuous_abs.div_const 2)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ |x| / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (proposalWeight_nonneg hπ.toIsProbDensity μ _)]
    exact le_proposalWeightMax hπ μ h0
  calc ∫ x : ℝ, proposalWeight π μ (|x| / 2) ∂ν
      ≤ ∫ _ : ℝ, proposalWeightMax π μ ∂ν :=
        integral_mono_ae hint (integrable_const _)
          (ae_of_all _ fun x ↦ le_proposalWeightMax hπ μ (by positivity))
    _ = proposalWeightMax π μ := by simp

/-- **Proposition 4.2 (Measure-attainment characterization)** (`root.tex:457-458`):
for any probability measure $\nu$ on $\mathbb{R}$, $\mathcal{J}_{\mathrm{meas}}(\nu) = w_{\max}$
if and only if $|x| / 2 \in \mathcal{M} = \mathrm{proposalMaximizerSet}(\pi, \mu)$ for $\nu$-a.e.
$x \in \mathbb{R}$. -/
theorem proposalMeasureObjective_eq_proposalWeightMax_iff {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) (μ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    proposalMeasureObjective π μ ν = proposalWeightMax π μ ↔
      ∀ᵐ x : ℝ ∂ν, |x| / 2 ∈ proposalMaximizerSet π μ := by
  have hint : Integrable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2)) ν := by
    refine (integrable_const (proposalWeightMax π μ)).mono'
      (((continuous_proposalWeight hπ.toIsProbDensity μ).comp
        (continuous_abs.div_const 2)).measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have h0 : 0 ≤ |x| / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (proposalWeight_nonneg hπ.toIsProbDensity μ _)]
    exact le_proposalWeightMax hπ μ h0
  let g : ℝ → ℝ := fun x ↦ proposalWeightMax π μ - proposalWeight π μ (|x| / 2)
  have hg_int : Integrable g ν := (integrable_const (proposalWeightMax π μ)).sub hint
  have hg_nn : 0 ≤ᵐ[ν] g :=
    ae_of_all _ fun x ↦ sub_nonneg.mpr (le_proposalWeightMax hπ μ (by positivity))
  have hdiff : ∫ x : ℝ, g x ∂ν = proposalWeightMax π μ - proposalMeasureObjective π μ ν := by
    rw [proposalMeasureObjective_apply, integral_sub (integrable_const _) hint]
    simp
  have hiff1 : proposalMeasureObjective π μ ν = proposalWeightMax π μ ↔ ∫ x : ℝ, g x ∂ν = 0 := by
    rw [hdiff, sub_eq_zero, eq_comm]
  rw [hiff1, integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int]
  refine Filter.eventually_congr (ae_of_all _ fun x ↦ ?_)
  simp only [g, Pi.zero_apply, mem_proposalMaximizerSet_iff, sub_eq_zero]
  exact ⟨fun h ↦ ⟨by positivity, h.symm⟩, fun h ↦ h.2.symm⟩

/-- Symmetric two-point proposal probability measure
$\phi^* = \frac{1}{2}\,\delta_{x^*} + \frac{1}{2}\,\delta_{-x^*}$ from Section 4
(`root.tex:380, 445`). -/
def twoPointProposalMeasure (xStar : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac xStar + (1 / 2 : ℝ≥0∞) • Measure.dirac (-xStar)

/-- Definitional formula for `twoPointProposalMeasure`. -/
theorem twoPointProposalMeasure_def (xStar : ℝ) :
    twoPointProposalMeasure xStar =
      (1 / 2 : ℝ≥0∞) • Measure.dirac xStar + (1 / 2 : ℝ≥0∞) • Measure.dirac (-xStar) := by rfl

/-- `twoPointProposalMeasure xStar` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureTwoPointProposalMeasure (xStar : ℝ) :
    IsProbabilityMeasure (twoPointProposalMeasure xStar) where
  measure_univ := by
    simp [twoPointProposalMeasure_def, ENNReal.inv_two_add_inv_two]

/-- `twoPointProposalMeasure xStar` is symmetric under negation $x \mapsto -x$. -/
theorem map_neg_twoPointProposalMeasure (xStar : ℝ) :
    (twoPointProposalMeasure xStar).map Neg.neg = twoPointProposalMeasure xStar := by
  ext s hs
  simp only [twoPointProposalMeasure_def, Measure.map_apply measurable_neg hs, add_apply,
    smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_neg hs),
    smul_eq_mul]
  have h1 : (Neg.neg ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) xStar = s.indicator 1 (-xStar) := rfl
  have h2 : (Neg.neg ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) (-xStar) = s.indicator 1 xStar := by
    change s.indicator (1 : ℝ → ℝ≥0∞) (- -xStar) = s.indicator 1 xStar
    rw [neg_neg]
  rw [h1, h2, add_comm]

/-- Evaluation of `proposalMeasureObjective` on `twoPointProposalMeasure xStar`. -/
theorem proposalMeasureObjective_twoPointProposalMeasure {π : ℝ → ℝ} (hπ : IsProbDensity π)
    (μ xStar : ℝ) :
    proposalMeasureObjective π μ (twoPointProposalMeasure xStar) =
      proposalWeight π μ (|xStar| / 2) := by
  have hm : Measurable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2)) :=
    ((continuous_proposalWeight hπ μ).comp (continuous_abs.div_const 2)).measurable
  have hint1 : Integrable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac xStar) :=
    (integrable_dirac (a := xStar) eNorm_lt_top).smul_measure (by norm_num)
  have hint2 : Integrable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-xStar)) :=
    (integrable_dirac (a := -xStar) eNorm_lt_top).smul_measure (by norm_num)
  rw [proposalMeasureObjective_apply, twoPointProposalMeasure_def,
    integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ xStar hm.stronglyMeasurable,
    integral_dirac' _ (-xStar) hm.stronglyMeasurable]
  simp only [abs_neg, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Proposition 4.2 (Measure attainment)** (`root.tex:444-445, 458`):
for any maximizer $y^* \in \mathcal{M} = \mathrm{proposalMaximizerSet}(\pi, \mu)$, the symmetric
two-point probability measure supported at $\pm 2 y^*$ attains $w_{\max}$. -/
theorem proposalMeasureObjective_twoPointProposalMeasure_eq_max {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) {μ yStar : ℝ} (hyStar : yStar ∈ proposalMaximizerSet π μ) :
    proposalMeasureObjective π μ (twoPointProposalMeasure (2 * yStar)) =
      proposalWeightMax π μ := by
  rw [proposalMeasureObjective_twoPointProposalMeasure hπ.toIsProbDensity,
    abs_of_nonneg (by linarith [hyStar.1] : 0 ≤ 2 * yStar),
    mul_div_cancel_left₀ yStar two_ne_zero, hyStar.2]

/-- **Proposition 4.2 (Density upper bound)** (`root.tex:454-456`):
for any symmetric proposal density $\phi$, $\mathcal{J}(\phi) \le w_{\max}$. -/
theorem proposalObjective_le_proposalWeightMax {π ϕ : ℝ → ℝ} (hπ : IsTargetDensity π)
    (hϕ : IsProbDensity ϕ) (hsym : IsSymmetric0 ϕ) (μ : ℝ) :
    proposalObjective π μ ϕ ≤ proposalWeightMax π μ := by
  have h1 := setIntegral_two_mul_comp_two_mul_Ioi hϕ hsym
  have hint_ϕ : IntegrableOn (fun s : ℝ ↦ 2 * ϕ (2 * s)) (Ioi 0) volume :=
    ((hϕ.integrable.comp_mul_left' (two_ne_zero' ℝ)).const_mul 2).integrableOn
  have hm_wϕ : AEStronglyMeasurable
      (fun s : ℝ ↦ proposalWeight π μ s * (2 * ϕ (2 * s))) (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable
      ((continuous_proposalWeight hπ.toIsProbDensity μ).measurable.mul
        (measurable_const.mul (hϕ.measurable.comp (measurable_id.const_mul 2))))
  have hint_wϕ : IntegrableOn (fun s : ℝ ↦ proposalWeight π μ s * (2 * ϕ (2 * s)))
      (Ioi 0) volume := by
    refine (hint_ϕ.const_mul (proposalWeightMax π μ)).mono' hm_wϕ
      (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (proposalWeight_nonneg hπ.toIsProbDensity μ s)
      (mul_nonneg zero_le_two (hϕ.nonneg (2 * s))))]
    exact mul_le_mul_of_nonneg_right (le_proposalWeightMax hπ μ hs0)
      (mul_nonneg zero_le_two (hϕ.nonneg (2 * s)))
  have hrew : proposalObjective π μ ϕ =
      2 * ∫ s in Ioi 0, proposalWeight π μ s * (2 * ϕ (2 * s)) := by
    rw [proposalObjective_apply, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  rw [hrew]
  have hle : ∫ s in Ioi 0, proposalWeight π μ s * (2 * ϕ (2 * s)) ≤
      ∫ s in Ioi 0, proposalWeightMax π μ * (2 * ϕ (2 * s)) := by
    refine setIntegral_mono_on hint_wϕ (hint_ϕ.const_mul _) measurableSet_Ioi fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right (le_proposalWeightMax hπ μ (mem_Ioi.mp hs).le)
      (mul_nonneg zero_le_two (hϕ.nonneg (2 * s)))
  rw [integral_const_mul, h1] at hle
  linarith

/-- Any subset $S \subseteq \mathbb{R}$ consisting only of isolated points is countable. -/
theorem countable_of_isolated {S : Set ℝ}
    (hiso : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ∩ S ⊆ {x}) :
    S.Countable := by
  have hopen : ∀ z : S, IsOpen ({z} : Set S) := by
    rintro ⟨x, hx⟩
    obtain ⟨U, hU, hUS⟩ := hiso x hx
    rw [mem_nhds_iff] at hU
    obtain ⟨V, hVU, hVopen, hxV⟩ := hU
    have hVeq : (Subtype.val ⁻¹' V : Set S) = {⟨x, hx⟩} := by
      ext ⟨y, hy⟩
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun hyV ↦ hUS ⟨hVU hyV, hy⟩, fun hxy ↦ hxy ▸ hxV⟩
    rw [← hVeq]
    exact hVopen.preimage continuous_subtype_val
  have : Countable S :=
    Pairwise.countable_of_isOpen_disjoint (s := fun z : S ↦ ({z} : Set S))
      (fun _ _ hne ↦ disjoint_singleton.mpr hne) hopen (fun z ↦ singleton_nonempty z)
  exact to_countable S

/-- Any subset $S \subseteq \mathbb{R}$ consisting only of isolated points has Lebesgue measure
zero (`root.tex:461`). -/
theorem volume_eq_zero_of_isolated {S : Set ℝ}
    (hiso : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ∩ S ⊆ {x}) :
    volume S = 0 :=
  (countable_of_isolated hiso).measure_zero volume

/-- **Proposition 4.2 (Strict non-attainment over densities when $\mathcal{M}$ has measure zero)**
(`root.tex:446, 460-468`):
if the maximizer set $\mathcal{M} = \mathrm{proposalMaximizerSet}(\pi, \mu)$ has Lebesgue measure
zero, then for every symmetric probability density $\phi$,
$\mathcal{J}(\phi) < w_{\max}$. -/
theorem proposalObjective_lt_proposalWeightMax_of_measure_zero {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) (hsym : IsSymmetric0 ϕ) {μ : ℝ}
    (hM0 : volume (proposalMaximizerSet π μ) = 0) :
    proposalObjective π μ ϕ < proposalWeightMax π μ := by
  have h1 := setIntegral_two_mul_comp_two_mul_Ioi hϕ hsym
  have hint_ϕ : IntegrableOn (fun s : ℝ ↦ 2 * ϕ (2 * s)) (Ioi 0) volume :=
    ((hϕ.integrable.comp_mul_left' (two_ne_zero' ℝ)).const_mul 2).integrableOn
  have hm_wϕ : AEStronglyMeasurable
      (fun s : ℝ ↦ proposalWeight π μ s * (2 * ϕ (2 * s))) (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable
      ((continuous_proposalWeight hπ.toIsProbDensity μ).measurable.mul
        (measurable_const.mul (hϕ.measurable.comp (measurable_id.const_mul 2))))
  have hint_wϕ : IntegrableOn (fun s : ℝ ↦ proposalWeight π μ s * (2 * ϕ (2 * s)))
      (Ioi 0) volume := by
    refine (hint_ϕ.const_mul (proposalWeightMax π μ)).mono' hm_wϕ
      (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (proposalWeight_nonneg hπ.toIsProbDensity μ s)
      (mul_nonneg zero_le_two (hϕ.nonneg (2 * s))))]
    exact mul_le_mul_of_nonneg_right (le_proposalWeightMax hπ μ hs0)
      (mul_nonneg zero_le_two (hϕ.nonneg (2 * s)))
  have hdiff : proposalWeightMax π μ - proposalObjective π μ ϕ =
      2 * ∫ s in Ioi 0, (proposalWeightMax π μ - proposalWeight π μ s) * (2 * ϕ (2 * s)) := by
    have hsub := integral_sub (hint_ϕ.const_mul (proposalWeightMax π μ)) hint_wϕ
    have hcongr : ∫ s in Ioi 0,
        (proposalWeightMax π μ * (2 * ϕ (2 * s)) -
          proposalWeight π μ s * (2 * ϕ (2 * s))) =
        ∫ s in Ioi 0, (proposalWeightMax π μ - proposalWeight π μ s) * (2 * ϕ (2 * s)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    have hrew : proposalObjective π μ ϕ =
        2 * ∫ s in Ioi 0, proposalWeight π μ s * (2 * ϕ (2 * s)) := by
      rw [proposalObjective_apply, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
    rw [← hcongr, hsub, integral_const_mul, h1, hrew]
    ring
  have hnn : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      0 ≤ (proposalWeightMax π μ - proposalWeight π μ s) * (2 * ϕ (2 * s)) := by
    refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun s hs ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (le_proposalWeightMax hπ μ (mem_Ioi.mp hs).le))
      (mul_nonneg zero_le_two (hϕ.nonneg (2 * s)))
  have hint_diff : IntegrableOn
      (fun s : ℝ ↦ (proposalWeightMax π μ - proposalWeight π μ s) * (2 * ϕ (2 * s)))
      (Ioi 0) volume := by
    refine ((hint_ϕ.const_mul (proposalWeightMax π μ)).sub hint_wϕ).congr
      (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring)
  have hle := integral_nonneg_of_ae hnn
  have hne : ∫ s in Ioi 0,
      (proposalWeightMax π μ - proposalWeight π μ s) * (2 * ϕ (2 * s)) ≠ 0 := by
    intro hzero
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_diff).mp hzero
    have hnotM : ∀ᵐ s ∂(volume.restrict (Ioi 0)), s ∉ proposalMaximizerSet π μ :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using hM0))
    have hae_ϕ0 : (fun s : ℝ ↦ 2 * ϕ (2 * s)) =ᵐ[volume.restrict (Ioi 0)] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hae0, hnotM, self_mem_ae_restrict measurableSet_Ioi] with s hs0 hsM hsIoi
      dsimp only [Pi.zero_apply] at hs0 ⊢
      have hw_lt := proposalWeight_lt_proposalWeightMax_of_notMem hπ μ (mem_Ioi.mp hsIoi).le hsM
      have hw_ne : proposalWeightMax π μ - proposalWeight π μ s ≠ 0 := sub_ne_zero.mpr hw_lt.ne'
      exact (mul_eq_zero.mp hs0).resolve_left hw_ne
    have hint0 : ∫ s in Ioi 0, 2 * ϕ (2 * s) = 0 := by
      rw [integral_congr_ae hae_ϕ0, integral_zero]
    linarith
  have hpos : 0 < ∫ s in Ioi 0,
      (proposalWeightMax π μ - proposalWeight π μ s) * (2 * ϕ (2 * s)) :=
    hle.lt_of_ne' hne
  linarith

/-- **Proposition 4.2 (Strict non-attainment when $\mathcal{M}$ consists of isolated points)**
(`root.tex:446, 461-468`):
if every point of $\mathcal{M} = \mathrm{proposalMaximizerSet}(\pi, \mu)$ is isolated in
$\mathcal{M}$, then $\mathcal{J}(\phi) < w_{\max}$ for every symmetric probability density $\phi$.
-/
theorem proposalObjective_lt_proposalWeightMax_of_isolated {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) (hsym : IsSymmetric0 ϕ) {μ : ℝ}
    (hiso : ∀ y ∈ proposalMaximizerSet π μ, ∃ U ∈ 𝓝 y, U ∩ proposalMaximizerSet π μ ⊆ {y}) :
    proposalObjective π μ ϕ < proposalWeightMax π μ :=
  proposalObjective_lt_proposalWeightMax_of_measure_zero hπ hϕ hsym
    (volume_eq_zero_of_isolated hiso)

/-- Bimodal Gaussian proposal density
$\phi_{x^*, \sigma}(x) := \frac{1}{2}\,\mathcal{N}(x^*, \sigma^2)(x) +
\frac{1}{2}\,\mathcal{N}(-x^*, \sigma^2)(x)$ from Section 4 (`root.tex:481`). -/
def bimodalGaussianDensity (xStar σ x : ℝ) : ℝ :=
  (gaussianPDFReal xStar (Real.toNNReal (σ ^ 2)) x +
    gaussianPDFReal (-xStar) (Real.toNNReal (σ ^ 2)) x) / 2

/-- Definitional formula for `bimodalGaussianDensity`. -/
theorem bimodalGaussianDensity_def (xStar σ : ℝ) :
    bimodalGaussianDensity xStar σ = fun x : ℝ ↦
      (gaussianPDFReal xStar (Real.toNNReal (σ ^ 2)) x +
        gaussianPDFReal (-xStar) (Real.toNNReal (σ ^ 2)) x) / 2 := by rfl

/-- Pointwise evaluation of `bimodalGaussianDensity`. -/
@[simp, grind =]
theorem bimodalGaussianDensity_apply (xStar σ x : ℝ) :
    bimodalGaussianDensity xStar σ x =
      (gaussianPDFReal xStar (Real.toNNReal (σ ^ 2)) x +
        gaussianPDFReal (-xStar) (Real.toNNReal (σ ^ 2)) x) / 2 := by rfl

private lemma continuous_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal m v) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal m v x).differentiableAt

/-- For every $x^*, \sigma \in \mathbb{R}$, `bimodalGaussianDensity xStar σ` is continuous. -/
@[fun_prop]
theorem continuous_bimodalGaussianDensity (xStar σ : ℝ) :
    Continuous (bimodalGaussianDensity xStar σ) := by
  rw [bimodalGaussianDensity_def]
  exact ((continuous_gaussianPDFReal xStar _).add
    (continuous_gaussianPDFReal (-xStar) _)).div_const 2

/-- `bimodalGaussianDensity xStar σ` is symmetric about $0$. -/
theorem isSymmetric0_bimodalGaussianDensity (xStar σ : ℝ) :
    IsSymmetric0 (bimodalGaussianDensity xStar σ) := by
  rw [isSymmetric0_iff]
  intro x
  rw [bimodalGaussianDensity_apply, bimodalGaussianDensity_apply,
    TauCeti.Probability.gaussianPDFReal_neg, TauCeti.Probability.gaussianPDFReal_neg,
    neg_neg, add_comm]

/-- For $\sigma \neq 0$, `bimodalGaussianDensity xStar σ` is a probability density on
$\mathbb{R}$. -/
theorem isProbDensity_bimodalGaussianDensity (xStar : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbDensity (bimodalGaussianDensity xStar σ) := by
  let v := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hσ)).ne'
  refine ⟨(continuous_bimodalGaussianDensity xStar σ).measurable,
    fun x ↦ div_nonneg (add_nonneg (gaussianPDFReal_nonneg _ _ x)
      (gaussianPDFReal_nonneg _ _ x)) zero_le_two,
    ((integrable_gaussianPDFReal xStar v).add
      (integrable_gaussianPDFReal (-xStar) v)).div_const 2, ?_⟩
  have hint1 := integrable_gaussianPDFReal xStar v
  have hint2 := integrable_gaussianPDFReal (-xStar) v
  have hrew : bimodalGaussianDensity xStar σ =
      fun x : ℝ ↦ (gaussianPDFReal xStar v x + gaussianPDFReal (-xStar) v x) / 2 := by rfl
  rw [hrew, integral_div, integral_add hint1 hint2,
    integral_gaussianPDFReal_eq_one xStar hv, integral_gaussianPDFReal_eq_one (-xStar) hv]
  ring

private lemma integral_mul_gaussianPDFReal_eq_zero_one (f : ℝ → ℝ) (m : ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    ∫ x : ℝ, f x * gaussianPDFReal m (Real.toNNReal (σ ^ 2)) x =
      ∫ z : ℝ, f (m + σ * z) * gaussianPDFReal 0 1 z := by
  have hsqrt : √((Real.toNNReal (σ ^ 2) : ℝ)) = σ := by
    rw [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hrew : (fun x : ℝ ↦ f x * gaussianPDFReal m (Real.toNNReal (σ ^ 2)) x) =
      fun x : ℝ ↦ σ⁻¹ * (f (m + σ * (σ⁻¹ * (x - m))) *
        gaussianPDFReal 0 1 (σ⁻¹ * (x - m))) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hsqrt,
      mul_inv_cancel_left₀ hσ.ne' (x - m), add_sub_cancel,
      div_eq_inv_mul (x - m) σ, div_eq_inv_mul _ σ]
    ring
  rw [hrew, integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ f (m + σ * (σ⁻¹ * u)) * gaussianPDFReal 0 1 (σ⁻¹ * u)) m
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left
    (fun z : ℝ ↦ f (m + σ * z) * gaussianPDFReal 0 1 z) σ⁻¹
  simp only [inv_inv, abs_of_pos hσ, smul_eq_mul] at hscale
  rw [hscale, inv_mul_cancel_left₀ hσ.ne']

private lemma proposalObjective_bimodalGaussianDensity_eq {π : ℝ → ℝ} (hπ : IsTargetDensity π)
    (μ xStar : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    proposalObjective π μ (bimodalGaussianDensity xStar σ) =
      ∫ z : ℝ, proposalWeight π μ (|xStar + σ * z| / 2) * gaussianPDFReal 0 1 z := by
  let v := Real.toNNReal (σ ^ 2)
  rw [proposalObjective_eq_integral_univ hπ
    (isProbDensity_bimodalGaussianDensity xStar hσ.ne')
    (isSymmetric0_bimodalGaussianDensity xStar σ) μ]
  have hint : ∀ m : ℝ, Integrable (fun x : ℝ ↦
      proposalWeight π μ (|x| / 2) * gaussianPDFReal m v x) volume := fun m ↦ by
    have hm : Measurable (fun x : ℝ ↦ proposalWeight π μ (|x| / 2) * gaussianPDFReal m v x) :=
      (((continuous_proposalWeight hπ.toIsProbDensity μ).comp
        (continuous_abs.div_const 2)).measurable).mul (continuous_gaussianPDFReal m v).measurable
    refine ((integrable_gaussianPDFReal m v).const_mul (proposalWeightMax π μ)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (proposalWeight_nonneg hπ.toIsProbDensity μ _) (gaussianPDFReal_nonneg m v x))]
    exact mul_le_mul_of_nonneg_right (le_proposalWeightMax hπ μ (by positivity))
      (gaussianPDFReal_nonneg m v x)
  have hneg : ∫ x : ℝ, proposalWeight π μ (|x| / 2) * gaussianPDFReal (-xStar) v x =
      ∫ x : ℝ, proposalWeight π μ (|x| / 2) * gaussianPDFReal xStar v x := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [abs_neg, TauCeti.Probability.gaussianPDFReal_neg, neg_neg]
  have hrew : (fun x : ℝ ↦ proposalWeight π μ (|x| / 2) * bimodalGaussianDensity xStar σ x) =
      fun x : ℝ ↦ (proposalWeight π μ (|x| / 2) * gaussianPDFReal xStar v x +
        proposalWeight π μ (|x| / 2) * gaussianPDFReal (-xStar) v x) / 2 := by
    ext x; rw [bimodalGaussianDensity_apply]; ring
  rw [hrew, integral_div, integral_add (hint xStar) (hint (-xStar)), hneg,
    ← integral_mul_gaussianPDFReal_eq_zero_one
      (fun x ↦ proposalWeight π μ (|x| / 2)) xStar hσ]
  ring

/-- **Proposition 4.2 (Concentration limit as $\sigma \to 0^+$)** (`root.tex:447, 470-483`):
for any maximizer $y^* \in \mathcal{M} = \mathrm{proposalMaximizerSet}(\pi, \mu)$, as the
standard deviation $\sigma \to 0^+$, the objective of the bimodal Gaussian proposal density
$\phi_{2y^*, \sigma}$ converges to $w_{\max}$. -/
theorem tendsto_proposalObjective_bimodalGaussianDensity {π : ℝ → ℝ} (hπ : IsTargetDensity π)
    {μ yStar : ℝ} (hyStar : yStar ∈ proposalMaximizerSet π μ) :
    Tendsto (fun σ : ℝ ↦ proposalObjective π μ (bimodalGaussianDensity (2 * yStar) σ))
      (𝓝[>] 0) (𝓝 (proposalWeightMax π μ)) := by
  have hlim : Tendsto
      (fun σ : ℝ ↦ ∫ z : ℝ, proposalWeight π μ (|2 * yStar + σ * z| / 2) * gaussianPDFReal 0 1 z)
      (𝓝[>] 0)
      (𝓝 (∫ z : ℝ, proposalWeightMax π μ * gaussianPDFReal 0 1 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ proposalWeightMax π μ * gaussianPDFReal 0 1 z) ?_ ?_
      ((integrable_gaussianPDFReal 0 1).const_mul (proposalWeightMax π μ)) ?_
    · refine Eventually.of_forall fun σ ↦ ?_
      have hc : Continuous (fun z : ℝ ↦
          proposalWeight π μ (|2 * yStar + σ * z| / 2) * gaussianPDFReal 0 1 z) :=
        ((continuous_proposalWeight hπ.toIsProbDensity μ).comp
          (((continuous_const.add (continuous_const.mul continuous_id)).abs).div_const 2)).mul
          (continuous_gaussianPDFReal 0 1)
      exact hc.measurable.aestronglyMeasurable
    · refine Eventually.of_forall fun σ ↦ ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (proposalWeight_nonneg hπ.toIsProbDensity μ _) (gaussianPDFReal_nonneg 0 1 z))]
      exact mul_le_mul_of_nonneg_right (le_proposalWeightMax hπ μ (by positivity))
        (gaussianPDFReal_nonneg 0 1 z)
    · refine ae_of_all _ fun z ↦ ?_
      have hc : Continuous fun σ : ℝ ↦
          proposalWeight π μ (|2 * yStar + σ * z| / 2) * gaussianPDFReal 0 1 z :=
        ((continuous_proposalWeight hπ.toIsProbDensity μ).comp
          (((continuous_const.add (continuous_id.mul continuous_const)).abs).div_const 2)).mul
          continuous_const
      have h0 : proposalWeight π μ (|2 * yStar + (0 : ℝ) * z| / 2) * gaussianPDFReal 0 1 z =
          proposalWeightMax π μ * gaussianPDFReal 0 1 z := by
        rw [zero_mul, add_zero, abs_of_nonneg (by linarith [hyStar.1] : 0 ≤ 2 * yStar),
          mul_div_cancel_left₀ yStar two_ne_zero, hyStar.2]
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (proposalObjective_bimodalGaussianDensity_eq hπ μ (2 * yStar) hσ).symm

/-- **Proposition 4.2 (Arbitrary approximation by continuous symmetric probability densities)**
(`root.tex:447, 470-473`):
for every $\varepsilon > 0$, there exists a continuous symmetric probability density $\phi$ on
$\mathbb{R}$ such that $w_{\max} - \varepsilon < \mathcal{J}(\phi) \le w_{\max}$. -/
theorem exists_continuous_isProbDensity_proposalObjective_gt {π : ℝ → ℝ}
    (hπ : IsTargetDensity π) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϕ : ℝ → ℝ, Continuous ϕ ∧ IsProbDensity ϕ ∧ IsSymmetric0 ϕ ∧
      proposalWeightMax π μ - ε < proposalObjective π μ ϕ ∧
      proposalObjective π μ ϕ ≤ proposalWeightMax π μ := by
  obtain ⟨yStar, hyStar⟩ := nonempty_proposalMaximizerSet hπ μ
  have hlim := (tendsto_order.mp
    (tendsto_proposalObjective_bimodalGaussianDensity hπ hyStar)).1
    (proposalWeightMax π μ - ε) (by linarith)
  obtain ⟨σ, hσ_gt, hσ_pos⟩ := (hlim.and self_mem_nhdsWithin).exists
  have hσ_ne : σ ≠ 0 := (mem_Ioi.mp hσ_pos).ne'
  refine ⟨bimodalGaussianDensity (2 * yStar) σ,
    continuous_bimodalGaussianDensity (2 * yStar) σ,
    isProbDensity_bimodalGaussianDensity (2 * yStar) hσ_ne,
    isSymmetric0_bimodalGaussianDensity (2 * yStar) σ,
    hσ_gt,
    proposalObjective_le_proposalWeightMax hπ
      (isProbDensity_bimodalGaussianDensity (2 * yStar) hσ_ne)
      (isSymmetric0_bimodalGaussianDensity (2 * yStar) σ) μ⟩

/-- **Proposition 4.2 (Supremum over continuous symmetric proposal densities)**
(`root.tex:447, 472`):
the supremum of $\mathcal{J}(\phi)$ over all continuous symmetric probability densities $\phi$ on
$\mathbb{R}$ equals $w_{\max} = \mathrm{proposalWeightMax}(\pi, \mu)$. -/
theorem sSup_proposalObjective_eq_proposalWeightMax {π : ℝ → ℝ} (hπ : IsTargetDensity π)
    (μ : ℝ) :
    sSup {z : ℝ | ∃ ϕ : ℝ → ℝ, Continuous ϕ ∧ IsProbDensity ϕ ∧ IsSymmetric0 ϕ ∧
      z = proposalObjective π μ ϕ} = proposalWeightMax π μ := by
  let S := {z : ℝ | ∃ ϕ : ℝ → ℝ, Continuous ϕ ∧ IsProbDensity ϕ ∧ IsSymmetric0 ϕ ∧
    z = proposalObjective π μ ϕ}
  have hne : S.Nonempty := by
    obtain ⟨ϕ, h1, h2, h3, _, _⟩ :=
      exists_continuous_isProbDensity_proposalObjective_gt hπ μ zero_lt_one
    exact ⟨proposalObjective π μ ϕ, ϕ, h1, h2, h3, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨proposalWeightMax π μ, ?_⟩
    rintro _ ⟨ϕ, _, hϕ, hsym, rfl⟩
    exact proposalObjective_le_proposalWeightMax hπ hϕ hsym μ
  refine le_antisymm (csSup_le hne ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rintro _ ⟨ϕ, _, hϕ, hsym, rfl⟩
    exact proposalObjective_le_proposalWeightMax hπ hϕ hsym μ
  · obtain ⟨ϕ, h1, h2, h3, hgt, _⟩ :=
      exists_continuous_isProbDensity_proposalObjective_gt hπ μ (sub_pos.mpr hc)
    have hlt : c < proposalObjective π μ ϕ := by linarith
    exact hlt.trans_le (le_csSup hbdd ⟨ϕ, h1, h2, h3, rfl⟩)

end Papers.arxiv_2511_10967

end
