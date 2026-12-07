module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deming Sheng, Ricardo Henao, "Learning
   Survival Distributions with the Asymmetric Laplace Distribution", arXiv:2505.03712 (v2),
   https://arxiv.org/abs/2505.03712. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03712.Defs
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Quantile
import Mathlib.Probability.HasLaw

/-!
# Distribution Summaries and Quantiles of the Asymmetric Laplace Survival Model

This module formalizes the closed-form summary statistics and quantile function of the
Kotz–Kozubowski–Podgórski Asymmetric Laplace Distribution $\mathcal{AL}(\theta, \sigma, \kappa)$
from Deming Sheng and Ricardo Henao, *Learning Survival Distributions with the Asymmetric Laplace
Distribution* (`arXiv:2505.03712v2`), on canonical `Mathlib` and `TauCeti` probability carriers
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_03712.integrable_id_aldMeasure`,
  `Papers.arxiv_2505_03712.integral_id_aldMeasure`,
  `Papers.arxiv_2505_03712.integrable_ald_of_hasLaw`,
  `Papers.arxiv_2505_03712.integral_ald_of_hasLaw`:
  integrability and closed-form mean $\mathbb{E}[Y] = \theta + \frac{\sigma}{\sqrt{2}}
  \left(\frac{1}{\kappa} - \kappa\right)$, with asymmetry comparisons against $\theta$.
* `Papers.arxiv_2505_03712.aldPdf_lt_self_of_ne`, `Papers.arxiv_2505_03712.aldPdf_le_self`,
  `Papers.arxiv_2505_03712.isMaxOn_aldPdf_self`, `Papers.arxiv_2505_03712.isMaxOn_aldPdf_iff`,
  `Papers.arxiv_2505_03712.setOf_isMaxOn_aldPdf`:
  strict global maximization of $f_{\mathrm{ALD}}(\,\cdot\,; \theta, \sigma, \kappa)$ at the
  unique mode $\mathrm{Mode}[Y] = \theta$, and strict unimodality on $(-\infty, \theta]$ and
  $[\theta, \infty)$.
* `Papers.arxiv_2505_03712.memLp_id_aldMeasure`,
  `Papers.arxiv_2505_03712.variance_id_aldMeasure`,
  `Papers.arxiv_2505_03712.memLp_ald_of_hasLaw`,
  `Papers.arxiv_2505_03712.variance_ald_of_hasLaw`:
  square-integrability, closed-form variance $\mathrm{Var}[Y] = \frac{\sigma^2}{2}
  \left(\frac{1}{\kappa^2} + \kappa^2\right)$, and minimum variance $\sigma^2$ at $\kappa = 1$.
* `Papers.arxiv_2505_03712.quantile_aldMeasure_eq`,
  `Papers.arxiv_2505_03712.quantile_aldMeasure_of_le`,
  `Papers.arxiv_2505_03712.quantile_aldMeasure_of_gt`,
  `Papers.arxiv_2505_03712.quantile_aldMeasure_eq_iff`,
  `Papers.arxiv_2505_03712.quantile_aldMeasure_half`:
  closed-form interior quantiles $\theta^{\mathrm{ALD}}_q$, exact CDF inversion, closed-form
  median ($q = 1/2$), and strict mode–median–mean ordering under skewness.

## Source correspondence

* Appendix A.1, Proposition 2 (`example_paper.tex:698-708`, Equations (10)–(12)): closed-form
  mean, mode, and variance of $Y \sim \mathcal{AL}(\theta, \sigma, \kappa)$.
* Appendix A.1, Proposition 3 (`example_paper.tex:710-719`, Equation (13)): closed-form $q$-th
  quantile $\theta^{\mathrm{ALD}}_q$ for $q \in (0, 1)$.
* Section 5, Section 6, and Appendix C (`example_paper.tex:623-624, 636-638, 1364`): mean,
  median, and mode point summaries of predicted survival distributions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_03712

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

/-! ### Mean of $\mathcal{AL}(\theta, \sigma, \kappa)$ -/

/-- The identity map is integrable with respect to `aldMeasure θ σ κ` for all real parameters. -/
theorem integrable_id_aldMeasure (θ σ κ : ℝ) : Integrable id (aldMeasure θ σ κ) := by
  rw [aldMeasure_def]
  exact integrable_id_asymmetricLaplaceMeasure θ (aldLeftRate σ κ) (aldRightRate σ κ)

/-- Closed-form mean $\int_{\mathbb{R}} y\,d\mathcal{AL}(\theta, \sigma, \kappa)(y) =
\theta + \frac{\sigma}{\sqrt{2}}\left(\frac{1}{\kappa} - \kappa\right)$ for $\sigma > 0$ and
$\kappa > 0$. -/
theorem integral_id_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∫ y, y ∂aldMeasure θ σ κ = θ + σ / √2 * (1 / κ - κ) := by
  rw [aldMeasure_def,
    integral_id_asymmetricLaplaceMeasure (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ) θ,
    aldLeftRate_apply, aldRightRate_apply]
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  field_simp; ring

/-- Any real random variable $Y$ with law `aldMeasure θ σ κ` is integrable. -/
theorem integrable_ald_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {θ σ κ : ℝ} (hY : HasLaw Y (aldMeasure θ σ κ) P) : Integrable Y P :=
  hY.integrable (integrable_id_aldMeasure θ σ κ)

/-- Closed-form expectation $\mathbb{E}[Y] = \theta + \frac{\sigma}{\sqrt{2}}
\left(\frac{1}{\kappa} - \kappa\right)$ of a random variable $Y \sim
\mathcal{AL}(\theta, \sigma, \kappa)$ with $\sigma > 0$ and $\kappa > 0$. -/
theorem integral_ald_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {θ σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hY : HasLaw Y (aldMeasure θ σ κ) P) :
    ∫ ω, Y ω ∂P = θ + σ / √2 * (1 / κ - κ) := by
  rw [hY.integral_eq, integral_id_aldMeasure θ hσ hκ]

/-- In the symmetric case $\kappa = 1$, the mean of $\mathcal{AL}(\theta, \sigma, 1)$ equals the
location parameter $\theta$. -/
@[simp]
theorem integral_id_aldMeasure_one (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y, y ∂aldMeasure θ σ 1 = θ := by
  rw [integral_id_aldMeasure θ hσ zero_lt_one]; simp

private lemma aldMean_offset_factor {σ κ : ℝ} (hκ : 0 < κ) :
    σ / √2 * (1 / κ - κ) = (1 - κ) * (σ / √2 * ((1 + κ) / κ)) := by
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  have hκ0 : κ ≠ 0 := hκ.ne'
  field_simp; ring

/-- For $\sigma > 0$ and $\kappa > 0$, the mean strictly exceeds the location parameter $\theta$
if and only if $\kappa < 1$ (right-skewed regime). -/
theorem lt_integral_id_aldMeasure_iff (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    θ < ∫ y, y ∂aldMeasure θ σ κ ↔ κ < 1 := by
  rw [integral_id_aldMeasure θ hσ hκ, lt_add_iff_pos_right, aldMean_offset_factor hκ,
    mul_pos_iff_of_pos_right (by positivity), sub_pos]

/-- For $\sigma > 0$ and $\kappa > 0$, the mean equals the location parameter $\theta$ if and
only if $\kappa = 1$. -/
theorem integral_id_aldMeasure_eq_self_iff (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∫ y, y ∂aldMeasure θ σ κ = θ ↔ κ = 1 := by
  rw [integral_id_aldMeasure θ hσ hκ, add_eq_left, aldMean_offset_factor hκ,
    mul_eq_zero_iff_right (by positivity : σ / √2 * ((1 + κ) / κ) ≠ 0), sub_eq_zero, eq_comm]

/-- For $\sigma > 0$ and $\kappa > 0$, the mean lies strictly below the location parameter
$\theta$ if and only if $1 < \kappa$ (left-skewed regime). -/
theorem integral_id_aldMeasure_lt_self_iff (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∫ y, y ∂aldMeasure θ σ κ < θ ↔ 1 < κ := by
  rw [integral_id_aldMeasure θ hσ hκ, add_lt_iff_neg_left, aldMean_offset_factor hκ,
    ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right (by positivity), neg_sub, sub_pos]

/-! ### Mode and Unimodality of $\mathcal{AL}(\theta, \sigma, \kappa)$ -/

/-- Away from $y = \theta$, the Asymmetric Laplace density is strictly smaller than its peak value
at $\theta$. -/
theorem aldPdf_lt_self_of_ne (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) {y : ℝ} (hy : y ≠ θ) :
    aldPdf θ σ κ y < aldPdf θ σ κ θ := by
  have hp : 0 < √2 / σ * (κ / (1 + κ ^ 2)) := by positivity
  rcases hy.lt_or_gt with hlt | hgt
  · rw [aldPdf_of_lt hσ hκ hlt, aldPdf_self θ hσ hκ]
    exact mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)))
  · rw [aldPdf_of_ge hσ hκ hgt.le, aldPdf_self θ hσ hκ]
    exact mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt)))

/-- Global upper bound $f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) \le
f_{\mathrm{ALD}}(\theta; \theta, \sigma, \kappa)$ for all $y \in \mathbb{R}$. -/
theorem aldPdf_le_self (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    aldPdf θ σ κ y ≤ aldPdf θ σ κ θ := by
  rcases eq_or_ne y θ with rfl | hy
  · exact le_rfl
  · exact (aldPdf_lt_self_of_ne θ hσ hκ hy).le

/-- The location parameter $\theta$ is a global maximizer of `aldPdf θ σ κ` on $\mathbb{R}$. -/
theorem isMaxOn_aldPdf_self (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    IsMaxOn (aldPdf θ σ κ) univ θ :=
  fun y _ ↦ aldPdf_le_self θ hσ hκ y

/-- A real point $m$ is a global maximizer (mode) of `aldPdf θ σ κ` on $\mathbb{R}$ if and only if
$m = \theta$. -/
theorem isMaxOn_aldPdf_iff (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (m : ℝ) :
    IsMaxOn (aldPdf θ σ κ) univ m ↔ m = θ := by
  refine ⟨fun hm ↦ ?_, ?_⟩
  · by_contra hne
    exact (aldPdf_lt_self_of_ne θ hσ hκ hne).not_ge (hm (mem_univ θ))
  · rintro rfl
    exact isMaxOn_aldPdf_self m hσ hκ

/-- The set of global modes of `aldPdf θ σ κ` on $\mathbb{R}$ is the singleton $\{\theta\}$. -/
theorem setOf_isMaxOn_aldPdf (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    {m : ℝ | IsMaxOn (aldPdf θ σ κ) univ m} = {θ} := by
  ext m
  simp [isMaxOn_aldPdf_iff θ hσ hκ]

/-- Left-branch unimodality: `aldPdf θ σ κ` is strictly increasing on $(-\infty, \theta]$. -/
theorem strictMonoOn_aldPdf_Iic (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    StrictMonoOn (aldPdf θ σ κ) (Iic θ) := by
  intro x _ y hy hxy
  have hxlt : x < θ := hxy.trans_le hy
  rcases eq_or_lt_of_le hy with rfl | hylt
  · exact aldPdf_lt_self_of_ne y hσ hκ hxlt.ne
  · rw [aldPdf_of_lt hσ hκ hxlt, aldPdf_of_lt hσ hκ hylt]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy θ) (by positivity))) (by positivity)

/-- Right-branch unimodality: `aldPdf θ σ κ` is strictly decreasing on $[\theta, \infty)$. -/
theorem strictAntiOn_aldPdf_Ici (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    StrictAntiOn (aldPdf θ σ κ) (Ici θ) := by
  intro x hx y hy hxy
  rw [aldPdf_of_ge hσ hκ hx, aldPdf_of_ge hσ hκ hy]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hxy θ) (by positivity))) (by positivity)

/-! ### Variance of $\mathcal{AL}(\theta, \sigma, \kappa)$ -/

/-- The identity map belongs to $L^2(\mathcal{AL}(\theta, \sigma, \kappa))$ for all real
parameters. -/
theorem memLp_id_aldMeasure (θ σ κ : ℝ) : MemLp id 2 (aldMeasure θ σ κ) := by
  rw [aldMeasure_def]
  exact memLp_id_asymmetricLaplaceMeasure θ (aldLeftRate σ κ) (aldRightRate σ κ)

/-- Closed-form variance $\mathrm{Var}_{Y \sim \mathcal{AL}(\theta, \sigma, \kappa)}[Y] =
\frac{\sigma^2}{2}\left(\frac{1}{\kappa^2} + \kappa^2\right)$ for $\sigma > 0$ and
$\kappa > 0$. -/
theorem variance_id_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Var[id; aldMeasure θ σ κ] = σ ^ 2 / 2 * (1 / κ ^ 2 + κ ^ 2) := by
  rw [aldMeasure_def,
    variance_id_asymmetricLaplaceMeasure (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ) θ,
    aldLeftRate_apply, aldRightRate_apply]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  rw [div_pow, mul_pow, div_pow, mul_pow, hsq]
  field_simp

/-- Any real random variable $Y$ with law `aldMeasure θ σ κ` is square-integrable (`MemLp Y 2`). -/
theorem memLp_ald_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {θ σ κ : ℝ} (hY : HasLaw Y (aldMeasure θ σ κ) P) : MemLp Y 2 P :=
  hY.memLp (memLp_id_aldMeasure θ σ κ)

/-- Closed-form variance $\mathrm{Var}[Y] = \frac{\sigma^2}{2}\left(\frac{1}{\kappa^2} +
\kappa^2\right)$ of a random variable $Y \sim \mathcal{AL}(\theta, \sigma, \kappa)$ with
$\sigma > 0$ and $\kappa > 0$. -/
theorem variance_ald_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {θ σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hY : HasLaw Y (aldMeasure θ σ κ) P) :
    Var[Y; P] = σ ^ 2 / 2 * (1 / κ ^ 2 + κ ^ 2) := by
  rw [hY.variance_eq, variance_id_aldMeasure θ hσ hκ]

/-- In the symmetric Laplace case $\kappa = 1$, the variance of $\mathcal{AL}(\theta, \sigma, 1)$
equals $\sigma^2$. -/
@[simp]
theorem variance_id_aldMeasure_one (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Var[id; aldMeasure θ σ 1] = σ ^ 2 := by
  rw [variance_id_aldMeasure θ hσ zero_lt_one]; ring

private lemma variance_sub_sq_eq {σ κ : ℝ} (hκ : 0 < κ) :
    σ ^ 2 / 2 * (1 / κ ^ 2 + κ ^ 2) - σ ^ 2 =
      σ ^ 2 / (2 * κ ^ 2) * ((κ - 1) ^ 2 * (κ + 1) ^ 2) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  field_simp; ring

/-- For fixed scale $\sigma > 0$, the variance of $\mathcal{AL}(\theta, \sigma, \kappa)$ is
bounded below by $\sigma^2$ across all $\kappa > 0$. -/
theorem sq_le_variance_id_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    σ ^ 2 ≤ Var[id; aldMeasure θ σ κ] := by
  rw [variance_id_aldMeasure θ hσ hκ, ← sub_nonneg, variance_sub_sq_eq hκ]; positivity

/-- For $\sigma > 0$ and $\kappa > 0$, the variance of $\mathcal{AL}(\theta, \sigma, \kappa)$
attains its lower bound $\sigma^2$ if and only if $\kappa = 1$. -/
theorem variance_id_aldMeasure_eq_sq_iff (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Var[id; aldMeasure θ σ κ] = σ ^ 2 ↔ κ = 1 := by
  rw [variance_id_aldMeasure θ hσ hκ, ← sub_eq_zero, variance_sub_sq_eq hκ,
    mul_eq_zero_iff_left (by positivity : σ ^ 2 / (2 * κ ^ 2) ≠ 0),
    mul_eq_zero_iff_right (by positivity : (κ + 1) ^ 2 ≠ 0), sq_eq_zero_iff, sub_eq_zero]

/-! ### Interior Quantiles $\theta^{\mathrm{ALD}}_q$ of $\mathcal{AL}(\theta, \sigma, \kappa)$ -/

private lemma aldRight_div_sum_rates {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    aldRightRate σ κ / (aldLeftRate σ κ + aldRightRate σ κ) = κ ^ 2 / (1 + κ ^ 2) := by
  rw [aldLeftRate_apply, aldRightRate_apply]; field_simp

/-- Closed-form $q$-th quantile $\theta^{\mathrm{ALD}}_q$ of $\mathcal{AL}(\theta, \sigma, \kappa)$
for $q \in (0, 1)$, $\sigma > 0$, and $\kappa > 0$. -/
theorem quantile_aldMeasure_eq (θ : ℝ) {σ κ q : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hq : q ∈ Ioo 0 1) :
    (aldMeasure θ σ κ).quantile q =
      if q ≤ κ ^ 2 / (1 + κ ^ 2) then
        θ + σ * κ / √2 * Real.log ((1 + κ ^ 2) / κ ^ 2 * q)
      else
        θ - σ / (√2 * κ) * Real.log ((1 + κ ^ 2) * (1 - q)) := by
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have h1κ : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
  rw [aldMeasure_def,
    quantile_asymmetricLaplaceMeasure (aldLeftRate_pos hσ hκ) (aldRightRate_pos hσ hκ) hq,
    aldRight_div_sum_rates hσ hκ]
  split_ifs with hle
  · rw [aldLeftRate_apply, show q / (κ ^ 2 / (1 + κ ^ 2)) = (1 + κ ^ 2) / κ ^ 2 * q by field_simp]
    field_simp
  · have hlog : (1 - q) / (1 - κ ^ 2 / (1 + κ ^ 2)) = (1 + κ ^ 2) * (1 - q) := by field_simp; ring
    rw [aldRightRate_apply, hlog]; field_simp

/-- Lower-branch quantile formula for $q \in \left(0, \frac{\kappa^2}{1 + \kappa^2}\right]$. -/
theorem quantile_aldMeasure_of_le (θ : ℝ) {σ κ q : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hq0 : 0 < q) (hq : q ≤ κ ^ 2 / (1 + κ ^ 2)) :
    (aldMeasure θ σ κ).quantile q = θ + σ * κ / √2 * Real.log ((1 + κ ^ 2) / κ ^ 2 * q) := by
  have hq1 : q < 1 := hq.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  rw [quantile_aldMeasure_eq θ hσ hκ ⟨hq0, hq1⟩, ite_eq_left hq]

/-- Upper-branch quantile formula for $q \in \left(\frac{\kappa^2}{1 + \kappa^2}, 1\right)$. -/
theorem quantile_aldMeasure_of_gt (θ : ℝ) {σ κ q : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hq : κ ^ 2 / (1 + κ ^ 2) < q) (hq1 : q < 1) :
    (aldMeasure θ σ κ).quantile q = θ - σ / (√2 * κ) * Real.log ((1 + κ ^ 2) * (1 - q)) := by
  have hq0 : 0 < q := (by positivity : 0 < κ ^ 2 / (1 + κ ^ 2)).trans hq
  rw [quantile_aldMeasure_eq θ hσ hκ ⟨hq0, hq1⟩, ite_eq_right (not_le.mpr hq)]

/-- Exact right-inverse identity $F_{\mathrm{ALD}}(\theta^{\mathrm{ALD}}_q) = q$ for
$q \in (0, 1)$. -/
@[simp]
theorem cdf_aldMeasure_quantile (θ : ℝ) {σ κ q : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hq : q ∈ Ioo 0 1) :
    cdf (aldMeasure θ σ κ) ((aldMeasure θ σ κ).quantile q) = q :=
  (aldMeasure θ σ κ).cdf_quantile (continuous_cdf_aldMeasure θ hσ hκ) hq.1 hq.2

/-- Exact left-inverse identity $\theta^{\mathrm{ALD}}_{F_{\mathrm{ALD}}(y)} = y$ for all
$y \in \mathbb{R}$. -/
@[simp]
theorem quantile_aldMeasure_cdf (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (y : ℝ) :
    (aldMeasure θ σ κ).quantile (cdf (aldMeasure θ σ κ) y) = y :=
  (aldMeasure θ σ κ).quantile_cdf ((strictMono_cdf_aldMeasure θ hσ hκ).strictMonoOn _)
    ⟨cdf_aldMeasure_pos θ hσ hκ y, cdf_aldMeasure_lt_one θ hσ hκ y⟩

/-- Characterization of interior quantiles of $\mathcal{AL}(\theta, \sigma, \kappa)$ as unique
roots of $F_{\mathrm{ALD}}(y; \theta, \sigma, \kappa) = q$. -/
theorem quantile_aldMeasure_eq_iff (θ : ℝ) {σ κ q y : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hq : q ∈ Ioo 0 1) :
    (aldMeasure θ σ κ).quantile q = y ↔ cdf (aldMeasure θ σ κ) y = q :=
  ⟨fun h ↦ h ▸ cdf_aldMeasure_quantile θ hσ hκ hq, fun h ↦ h ▸ quantile_aldMeasure_cdf θ hσ hκ y⟩

/-- For $Y \sim \mathcal{AL}(\theta, \sigma, \kappa)$ and $q \in (0, 1)$, the probability event
$\{Y \le \theta^{\mathrm{ALD}}_q\}$ has exact probability $q$. -/
theorem measureReal_le_quantile_ald_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ σ κ q : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hY : HasLaw Y (aldMeasure θ σ κ) P) (hq : q ∈ Ioo 0 1) :
    P.real {ω | Y ω ≤ (aldMeasure θ σ κ).quantile q} = q := by
  have : IsProbabilityMeasure (aldMeasure θ σ κ) := isProbabilityMeasure_aldMeasure θ hσ hκ
  rw [hY.measureReal_eq measurableSet_Iic]
  change (aldMeasure θ σ κ).real (Iic ((aldMeasure θ σ κ).quantile q)) = q
  rw [← cdf_eq_real, cdf_aldMeasure_quantile θ hσ hκ hq]

/-- The quantile at probability level $q = \frac{\kappa^2}{1 + \kappa^2}$ equals the location
parameter $\theta$. -/
@[simp]
theorem quantile_aldMeasure_location (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    (aldMeasure θ σ κ).quantile (κ ^ 2 / (1 + κ ^ 2)) = θ := by
  rw [← cdf_aldMeasure_self θ hσ hκ, quantile_aldMeasure_cdf θ hσ hκ θ]

/-- Strict monotonicity of the interior quantile map $q \mapsto \theta^{\mathrm{ALD}}_q$ on
$(0, 1)$. -/
theorem strictMonoOn_quantile_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    StrictMonoOn (aldMeasure θ σ κ).quantile (Ioo 0 1) :=
  (aldMeasure θ σ κ).strictMonoOn_quantile (continuous_cdf_aldMeasure θ hσ hκ)

/-- Continuity of the interior quantile map $q \mapsto \theta^{\mathrm{ALD}}_q$ on $(0, 1)$. -/
theorem continuousOn_quantile_aldMeasure (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ContinuousOn (aldMeasure θ σ κ).quantile (Ioo 0 1) :=
  (aldMeasure θ σ κ).continuousOn_quantile ((strictMono_cdf_aldMeasure θ hσ hκ).strictMonoOn _)

/-- Lower boundary limit $\lim_{q \to 0^+} \theta^{\mathrm{ALD}}_q = -\infty$ in
$\overline{\mathbb{R}}$. -/
theorem tendsto_quantile_aldMeasure_nhdsGT_zero (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Tendsto (fun q ↦ ((aldMeasure θ σ κ).quantile q : EReal)) (𝓝[>] 0) (𝓝 ⊥) := by
  rw [aldMeasure_def]
  exact tendsto_quantile_asymmetricLaplaceMeasure_nhdsGT_zero (aldLeftRate_pos hσ hκ)
    (aldRightRate_pos hσ hκ)

/-- Upper boundary limit $\lim_{q \to 1^-} \theta^{\mathrm{ALD}}_q = +\infty$ in
$\overline{\mathbb{R}}$. -/
theorem tendsto_quantile_aldMeasure_nhdsLT_one (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Tendsto (fun q ↦ ((aldMeasure θ σ κ).quantile q : EReal)) (𝓝[<] 1) (𝓝 ⊤) := by
  rw [aldMeasure_def]
  exact tendsto_quantile_asymmetricLaplaceMeasure_nhdsLT_one (aldLeftRate_pos hσ hκ)
    (aldRightRate_pos hσ hκ)

/-! ### Closed-Form Median ($q = 1 / 2$) and Mode–Median–Mean Ordering -/

private lemma half_le_aldLocationProb_iff {κ : ℝ} (hκ : 0 < κ) :
    (1 / 2 : ℝ) ≤ κ ^ 2 / (1 + κ ^ 2) ↔ 1 ≤ κ := by
  rw [div_le_div_iff₀ zero_lt_two (by positivity)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Closed-form median ($q = 1/2$) of $\mathcal{AL}(\theta, \sigma, \kappa)$ for $\sigma > 0$ and
$\kappa > 0$. -/
theorem quantile_aldMeasure_half (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    (aldMeasure θ σ κ).quantile (1 / 2) =
      if 1 ≤ κ then θ + σ * κ / √2 * Real.log ((1 + κ ^ 2) / (2 * κ ^ 2))
      else θ - σ / (√2 * κ) * Real.log ((1 + κ ^ 2) / 2) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  rw [quantile_aldMeasure_eq θ hσ hκ hhalf]
  by_cases hκ1 : 1 ≤ κ
  · rw [ite_eq_left ((half_le_aldLocationProb_iff hκ).mpr hκ1), ite_eq_left hκ1]; congr 3; ring
  · rw [ite_eq_right (mt (half_le_aldLocationProb_iff hκ).mp hκ1), ite_eq_right hκ1]; congr 3; ring

/-- Left-skewed/symmetric branch ($1 \le \kappa$) for the median of
$\mathcal{AL}(\theta, \sigma, \kappa)$. -/
theorem quantile_aldMeasure_half_of_one_le (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 1 ≤ κ) :
    (aldMeasure θ σ κ).quantile (1 / 2) =
      θ + σ * κ / √2 * Real.log ((1 + κ ^ 2) / (2 * κ ^ 2)) := by
  rw [quantile_aldMeasure_half θ hσ (zero_lt_one.trans_le hκ), ite_eq_left hκ]

/-- Right-skewed branch ($\kappa < 1$) for the median of $\mathcal{AL}(\theta, \sigma, \kappa)$. -/
theorem quantile_aldMeasure_half_of_lt_one (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ0 : 0 < κ)
    (hκ1 : κ < 1) :
    (aldMeasure θ σ κ).quantile (1 / 2) = θ - σ / (√2 * κ) * Real.log ((1 + κ ^ 2) / 2) := by
  rw [quantile_aldMeasure_half θ hσ hκ0, ite_eq_right (not_le.mpr hκ1)]

/-- In the symmetric Laplace case $\kappa = 1$, the median equals the location parameter
$\theta$. -/
theorem quantile_aldMeasure_half_one (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (aldMeasure θ σ 1).quantile (1 / 2) = θ := by
  rw [quantile_aldMeasure_half_of_one_le θ hσ le_rfl]; norm_num

/-- At $\kappa = 1$, the mode, median, and mean of $\mathcal{AL}(\theta, \sigma, 1)$ all coincide
with $\theta$. -/
theorem mode_median_mean_aldMeasure_one (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    {m : ℝ | IsMaxOn (aldPdf θ σ 1) univ m} = {θ} ∧
      (aldMeasure θ σ 1).quantile (1 / 2) = θ ∧ ∫ y, y ∂aldMeasure θ σ 1 = θ :=
  ⟨setOf_isMaxOn_aldPdf θ hσ zero_lt_one, quantile_aldMeasure_half_one θ hσ,
    integral_id_aldMeasure_one θ hσ⟩

/-- In the right-skewed regime $0 < \kappa < 1$, the summary statistics satisfy the strict
mode–median–mean inequality $\theta < \theta^{\mathrm{ALD}}_{1/2} < \mathbb{E}[Y]$. -/
theorem mode_lt_median_lt_mean_aldMeasure_of_lt_one (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    θ < (aldMeasure θ σ κ).quantile (1 / 2) ∧
      (aldMeasure θ σ κ).quantile (1 / 2) < ∫ y, y ∂aldMeasure θ σ κ := by
  rw [quantile_aldMeasure_half_of_lt_one θ hσ hκ0 hκ1, integral_id_aldMeasure θ hσ hκ0]
  have hlog_neg : Real.log ((1 + κ ^ 2) / 2) < 0 := Real.log_neg (by positivity) (by nlinarith)
  refine ⟨by linarith [mul_pos (by positivity : 0 < σ / (√2 * κ)) (neg_pos.mpr hlog_neg)], ?_⟩
  have hinv : -Real.log ((1 + κ ^ 2) / 2) = Real.log (2 / (1 + κ ^ 2)) := by
    rw [← Real.log_inv, inv_div]
  have hstrict : Real.log (2 / (1 + κ ^ 2)) < 1 - κ ^ 2 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_lt ?_
    have hdiff : 1 - κ ^ 2 - (2 / (1 + κ ^ 2) - 1) = κ ^ 2 * (1 - κ ^ 2) / (1 + κ ^ 2) := by
      have h1κ : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
      field_simp; ring
    linarith [div_pos (mul_pos (sq_pos_of_pos hκ0) (by nlinarith : 0 < 1 - κ ^ 2))
      (by positivity : 0 < 1 + κ ^ 2)]
  have hmean_eq : σ / √2 * (1 / κ - κ) = σ / (√2 * κ) * (1 - κ ^ 2) := by
    have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
    have hκne : κ ≠ 0 := hκ0.ne'
    field_simp
  have hmed_eq : θ - σ / (√2 * κ) * Real.log ((1 + κ ^ 2) / 2) =
      θ + σ / (√2 * κ) * Real.log (2 / (1 + κ ^ 2)) := by rw [← hinv]; ring
  rw [hmean_eq, hmed_eq]
  linarith [mul_lt_mul_of_pos_left hstrict (by positivity : 0 < σ / (√2 * κ))]

/-- In the left-skewed regime $1 < \kappa$, the summary statistics satisfy the strict
mean–median–mode inequality $\mathbb{E}[Y] < \theta^{\mathrm{ALD}}_{1/2} < \theta$. -/
theorem mean_lt_median_lt_mode_aldMeasure_of_one_lt (θ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ1 : 1 < κ) :
    ∫ y, y ∂aldMeasure θ σ κ < (aldMeasure θ σ κ).quantile (1 / 2) ∧
      (aldMeasure θ σ κ).quantile (1 / 2) < θ := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  rw [quantile_aldMeasure_half_of_one_le θ hσ hκ1.le, integral_id_aldMeasure θ hσ hκ0]
  have hlog_neg : Real.log ((1 + κ ^ 2) / (2 * κ ^ 2)) < 0 :=
    Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr (by nlinarith))
  refine ⟨?_, by linarith [mul_neg_of_pos_of_neg (by positivity : 0 < σ * κ / √2) hlog_neg]⟩
  have hinv : -Real.log ((1 + κ ^ 2) / (2 * κ ^ 2)) = Real.log (2 * κ ^ 2 / (1 + κ ^ 2)) := by
    rw [← Real.log_inv, inv_div]
  have hlog_le : Real.log (2 * κ ^ 2 / (1 + κ ^ 2)) ≤ (κ ^ 2 - 1) / (1 + κ ^ 2) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    have h1κ : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hmed_bound : σ * κ / √2 * (-Real.log ((1 + κ ^ 2) / (2 * κ ^ 2))) ≤
      σ / √2 * (κ * (κ ^ 2 - 1) / (1 + κ ^ 2)) := by
    rw [hinv]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)
  have hrate_lt : κ * (κ ^ 2 - 1) / (1 + κ ^ 2) < κ - 1 / κ := by
    have hdiff : κ - 1 / κ - κ * (κ ^ 2 - 1) / (1 + κ ^ 2) = (κ ^ 2 - 1) / (κ * (1 + κ ^ 2)) := by
      have hκne : κ ≠ 0 := hκ0.ne'
      have h1κ : (1 : ℝ) + κ ^ 2 ≠ 0 := by positivity
      field_simp; ring
    linarith [div_pos (by nlinarith : 0 < κ ^ 2 - 1) (by positivity : 0 < κ * (1 + κ ^ 2))]
  linarith [mul_lt_mul_of_pos_left hrate_lt (by positivity : 0 < σ / √2)]

end Papers.arxiv_2505_03712
