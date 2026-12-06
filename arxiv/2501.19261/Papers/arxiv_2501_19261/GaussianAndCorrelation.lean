module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_19261.StabilizerStates
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uncorrelated Dependent Gaussians, 2D Gaussian Approximation, and Constant Correlation

This module formalizes the probabilistic constructions and Gaussian approximations accompanying
the entanglement–magic correlation analysis under standard Lean axioms:

1. The standard Gaussian pair $(X, X^2)$ on $(\mathbb{R}, \mathcal{N}(0, 1))$, establishing
   square-integrability of $X$ and $X^2$, vanishing third moment by reflection symmetry of
   $\mathcal{N}(0, 1)$, zero covariance $\mathrm{Cov}(X, X^2) = 0$, and statistical dependence
   $\neg\,\mathrm{IndepFun}(X, X^2)$.
2. The factorized two-dimensional Gaussian approximation density $P_{E, M}(e, m)$ on
   $\mathbb{R} \times \mathbb{R}$, its factorization into a product of one-dimensional Gaussian
   densities, normalization, exact second-order moment matching ($0 \le p + q \le 2$) against any
   uncorrelated $L^2$ pair, vanishing covariance under the product Gaussian law, unique global
   peak at $(\mu_E, \mu_M)$, and axis-aligned elliptical level curves.
3. The sequence of bivariate Gaussian pairs $(X_n, Y_n)$ with shrinking standard deviation
   $\sigma_n = 1 / n$, proving marginal $\mathcal{N}(0, (1/n)^2)$ laws, concentration in
   probability around $0$ as $n \to \infty$, vanishing covariance $\rho / n^2 \to 0$, and
   $n$-independent Pearson correlation $\mathrm{Corr}(X_n, Y_n) = \rho$.

## Main declarations

- `Papers.arxiv_2501_19261.memLp_id_two_stdGaussian`,
  `Papers.arxiv_2501_19261.memLp_sq_two_stdGaussian`,
  `Papers.arxiv_2501_19261.integral_pow_three_stdGaussian`,
  `Papers.arxiv_2501_19261.covariance_id_sq_stdGaussian`,
  `Papers.arxiv_2501_19261.not_indepFun_id_sq_stdGaussian`:
  uncorrelated yet statistically dependent standard Gaussian pair $(X, X^2)$.
- `Papers.arxiv_2501_19261.jointGaussianApproxPDF`,
  `Papers.arxiv_2501_19261.jointGaussianApproxPDF_pos`,
  `Papers.arxiv_2501_19261.jointGaussianApproxPDF_eq_mul_gaussianPDFReal`,
  `Papers.arxiv_2501_19261.integral_jointGaussianApproxPDF`,
  `Papers.arxiv_2501_19261.integral_pow_mul_jointGaussianApproxPDF_eq_moment`,
  `Papers.arxiv_2501_19261.jointGaussianApproxPDF_eq_iff_ellipse`:
  factorized 2D Gaussian approximation PDF, normalization, second-order moment matching, and
  axis-aligned elliptical level curves.
- `Papers.arxiv_2501_19261.indepShrinkingGaussian`,
  `Papers.arxiv_2501_19261.corrX`, `Papers.arxiv_2501_19261.corrY`,
  `Papers.arxiv_2501_19261.pearsonCorrelation`,
  `Papers.arxiv_2501_19261.map_corrY_indepShrinkingGaussian`,
  `Papers.arxiv_2501_19261.variance_corrX`, `Papers.arxiv_2501_19261.variance_corrY`,
  `Papers.arxiv_2501_19261.covariance_corrX_corrY`,
  `Papers.arxiv_2501_19261.pearsonCorrelation_corrX_corrY`,
  `Papers.arxiv_2501_19261.gaussianPDFReal_shrinking_eq`:
  concentrating Gaussian sequence with constant non-zero Pearson correlation $\rho$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 3, Footnote 1 (line 385): `memLp_id_two_stdGaussian`, `memLp_sq_two_stdGaussian`,
    `integral_pow_three_stdGaussian`, `covariance_id_sq_eq_third_moment`,
    `covariance_id_sq_stdGaussian`, `not_indepFun_id_sq_stdGaussian`.
  - Section 3, Eq. (16) (lines 387–393): `jointGaussianApproxPDF`,
    `jointGaussianApproxPDF_eq_mul_gaussianPDFReal`, `integral_jointGaussianApproxPDF`,
    `integral_fst_mul_jointGaussianApproxPDF`, `integral_snd_mul_jointGaussianApproxPDF`,
    `integral_fst_sq_mul_jointGaussianApproxPDF`, `integral_snd_sq_mul_jointGaussianApproxPDF`,
    `integral_fst_mul_snd_mul_jointGaussianApproxPDF`,
    `integral_pow_mul_jointGaussianApproxPDF_eq_moment`, `jointGaussianApproxPDF_eq_iff_ellipse`.
  - Section 3 (line 386) and Appendix F (lines 1763–1789):
    `indepShrinkingGaussian`, `corrX`, `corrY`, `pearsonCorrelation`,
    `indepFun_fst_snd_indepShrinkingGaussian`, `map_corrY_indepShrinkingGaussian`,
    `variance_corrX`, `variance_corrY`, `tendsto_measureReal_abs_corrX_ge`,
    `tendsto_measureReal_abs_corrY_ge`, `covariance_corrX_corrY`,
    `pearsonCorrelation_corrX_corrY`, `gaussianPDFReal_shrinking_eq`.

## Formalization Notes

- Appendix F, line 1771 prints the centered Gaussian density denominator as $\sqrt{2\pi \sigma_n}$
  rather than $\sqrt{2\pi}\,\sigma_n$ for standard deviation $\sigma_n = 1/n$;
  `gaussianPDFReal_shrinking_eq` establishes the exact normalized density
  $\exp(-x^2 / (2 \sigma_n^2)) / (\sqrt{2\pi}\,\sigma_n)$.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Uncorrelated Yet Dependent Standard Gaussian Pair $(X, X^2)$ -/

/-- Under the standard normal distribution $\mathcal{N}(0, 1)$, the identity random variable
$X(x) = x$ belongs to $L^2$. -/
theorem memLp_id_two_stdGaussian :
    MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
  simpa using memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)

/-- Under any real Gaussian distribution $\mathcal{N}(\mu, v)$, the squared coordinate
$Y(x) = x^2$ belongs to $L^2$. -/
theorem memLp_sq_two_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal μ v) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) :=
    (continuous_pow 2).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint : Integrable (fun x : ℝ ↦ ‖x‖ ^ 4) (gaussianReal μ v) := by
    have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal μ v) := by
      simpa using memLp_id_gaussianReal (μ := μ) (v := v) (4 : ℝ≥0)
    have h := h4.integrable_norm_rpow (by positivity : (4 : ℝ≥0∞) ≠ 0) (by simp)
    simpa using h
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]

/-- Under the standard normal distribution $\mathcal{N}(0, 1)$, the squared random variable
$Y(x) = x^2$ belongs to $L^2$. -/
theorem memLp_sq_two_stdGaussian :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) :=
  memLp_sq_two_gaussianReal 0 1

/-- Under any real Gaussian distribution $\mathcal{N}(\mu, v)$, the cubic monomial $x \mapsto x^3$
is integrable. -/
theorem integrable_pow_three_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 3) (gaussianReal μ v) := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ v) := by
    simpa using memLp_id_gaussianReal (μ := μ) (v := v) (2 : ℝ≥0)
  have h2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal μ v) :=
    memLp_sq_two_gaussianReal μ v
  have hmul := h1.integrable_mul h2
  refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.mul_apply, id_eq]
  ring

/-- The third moment of any centered real Gaussian distribution $\mathcal{N}(0, v)$ vanishes by
reflection symmetry $x \mapsto -x$. -/
theorem integral_pow_three_gaussianReal_zero (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) = 0 := by
  have hsymm : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  have hneg :
      (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) := by
    calc
      (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v)
          = ∫ x : ℝ, x ^ 3 ∂((gaussianReal 0 v).map (fun y : ℝ ↦ -y)) := by rw [hsymm]
      _ = ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 v := by
            rw [integral_map measurable_neg.aemeasurable
              ((continuous_pow 3).aestronglyMeasurable)]
      _ = ∫ x : ℝ, -(x ^ 3) ∂gaussianReal 0 v := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            ring
      _ = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) := integral_neg _
  linarith

/-- The third moment of the standard normal distribution $\mathcal{N}(0, 1)$ is zero:
$\int_{\mathbb{R}} x^3\,d\mathcal{N}(0, 1)(x) = 0$. -/
theorem integral_pow_three_stdGaussian :
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) = 0 :=
  integral_pow_three_gaussianReal_zero 1

/-- Under $\mathcal{N}(0, 1)$, the covariance between $X(x) = x$ and $Y(x) = x^2$ equals the third
moment $\int_{\mathbb{R}} x^3\,d\mathcal{N}(0, 1)(x)$. -/
theorem covariance_id_sq_eq_third_moment :
    covariance (id : ℝ → ℝ) (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) =
      ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 := by
  rw [covariance_eq_sub memLp_id_two_stdGaussian memLp_sq_two_stdGaussian]
  have hmean : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hprod :
      (∫ x : ℝ, ((id : ℝ → ℝ) * fun y : ℝ ↦ y ^ 2) x ∂gaussianReal 0 1) =
        ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, id_eq]
    ring
  change (∫ x : ℝ, ((id : ℝ → ℝ) * fun y : ℝ ↦ y ^ 2) x ∂gaussianReal 0 1) -
    (∫ x : ℝ, x ∂gaussianReal 0 1) * (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) =
      ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1
  rw [hprod, hmean, zero_mul, sub_zero]

/-- Under $\mathcal{N}(0, 1)$, $X(x) = x$ and $Y(x) = x^2$ have zero covariance:
$\mathrm{Cov}(X, X^2) = 0$. -/
theorem covariance_id_sq_stdGaussian :
    covariance (id : ℝ → ℝ) (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 0 := by
  rw [covariance_id_sq_eq_third_moment, integral_pow_three_stdGaussian]

/-- Under $\mathcal{N}(0, 1)$, the random variables $X(x) = x$ and $Y(x) = x^2$ are not
statistically independent, despite having zero covariance. -/
theorem not_indepFun_id_sq_stdGaussian :
    ¬ IndepFun (id : ℝ → ℝ) (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  intro hindep
  set μ : Measure ℝ := gaussianReal 0 1
  set s : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hpre_sq : (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iio (1 : ℝ) = s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, s, Set.mem_Ioo, ← abs_lt, sq_lt_one_iff_abs_lt_one]
  have hinter :
      μ ((id : ℝ → ℝ) ⁻¹' s ∩ (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iio (1 : ℝ)) =
        μ ((id : ℝ → ℝ) ⁻¹' s) * μ ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iio (1 : ℝ)) :=
    hindep.measure_inter_preimage_eq_mul s (Set.Iio (1 : ℝ)) measurableSet_Ioo measurableSet_Iio
  rw [Set.preimage_id, hpre_sq, Set.inter_self] at hinter
  have hac : volume ≪ μ := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hs_ne : μ s ≠ 0 := by
    intro h0
    have hv : volume s = 0 := hac h0
    rw [Real.volume_Ioo] at hv
    norm_num at hv
  have hu_ne : μ (Set.Ioo (1 : ℝ) 2) ≠ 0 := by
    intro h0
    have hv : volume (Set.Ioo (1 : ℝ) 2) = 0 := hac h0
    rw [Real.volume_Ioo] at hv
    norm_num at hv
  have hdisj : Disjoint s (Set.Ioo (1 : ℝ) 2) := by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    linarith [hx1.2, hx2.1]
  have hsum_le : μ s + μ (Set.Ioo (1 : ℝ) 2) ≤ 1 := by
    rw [← measure_union hdisj measurableSet_Ioo, ← measure_univ (μ := μ)]
    exact measure_mono (Set.subset_univ _)
  have hp_pos : 0 < (μ s).toReal :=
    ENNReal.toReal_pos hs_ne (measure_ne_top μ s)
  have hq_pos : 0 < (μ (Set.Ioo (1 : ℝ) 2)).toReal :=
    ENNReal.toReal_pos hu_ne (measure_ne_top μ _)
  have hpq_le : (μ s).toReal + (μ (Set.Ioo (1 : ℝ) 2)).toReal ≤ 1 := by
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
    rwa [ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ _), ENNReal.toReal_one] at hle
  have hp_eq : (μ s).toReal = (μ s).toReal * (μ s).toReal := by
    have htr := congrArg ENNReal.toReal hinter
    rwa [ENNReal.toReal_mul] at htr
  nlinarith

/-! ### Part 2: Factorized 2D Gaussian Approximation & Second-Order Moment Matching -/

/-- Factorized two-dimensional Gaussian probability density on $\mathbb{R} \times \mathbb{R}$ with
marginal means $(\mu_E, \mu_M)$ and marginal variances $(\sigma_E^2, \sigma_M^2)$:
$$P(e, m) = \frac{1}{2\pi \sqrt{\sigma_E^2}\sqrt{\sigma_M^2}}
  \exp\!\left(-\frac{(e - \mu_E)^2}{2\sigma_E^2} - \frac{(m - \mu_M)^2}{2\sigma_M^2}\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def jointGaussianApproxPDF (μE σEsq μM σMsq : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq)) *
    Real.exp (-(p.1 - μE) ^ 2 / (2 * σEsq) - (p.2 - μM) ^ 2 / (2 * σMsq))

/-- Unapplied definitional equality for `jointGaussianApproxPDF`. -/
theorem jointGaussianApproxPDF_def (μE σEsq μM σMsq : ℝ) :
    jointGaussianApproxPDF μE σEsq μM σMsq = fun p ↦
      (1 / (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq)) *
        Real.exp (-(p.1 - μE) ^ 2 / (2 * σEsq) - (p.2 - μM) ^ 2 / (2 * σMsq)) := by
  rfl

/-- Pointwise evaluation of `jointGaussianApproxPDF`. -/
@[simp, grind =]
lemma jointGaussianApproxPDF_apply (μE σEsq μM σMsq : ℝ) (p : ℝ × ℝ) :
    jointGaussianApproxPDF μE σEsq μM σMsq p =
      (1 / (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq)) *
        Real.exp (-(p.1 - μE) ^ 2 / (2 * σEsq) - (p.2 - μM) ^ 2 / (2 * σMsq)) := by
  rfl

/-- For strictly positive variances $\sigma_E^2 > 0$ and $\sigma_M^2 > 0$, the two-dimensional
Gaussian approximation density is strictly positive everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem jointGaussianApproxPDF_pos (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) (p : ℝ × ℝ) :
    0 < jointGaussianApproxPDF μE σEsq μM σMsq p := by
  rw [jointGaussianApproxPDF_apply]
  have h1 : 0 < Real.sqrt σEsq := Real.sqrt_pos.mpr hσE
  have h2 : 0 < Real.sqrt σMsq := Real.sqrt_pos.mpr hσM
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- The two-dimensional Gaussian approximation density attains its global maximum at the mean pair
$(\mu_E, \mu_M)$ for $\sigma_E^2 > 0$ and $\sigma_M^2 > 0$. -/
theorem jointGaussianApproxPDF_le_center (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) (p : ℝ × ℝ) :
    jointGaussianApproxPDF μE σEsq μM σMsq p ≤
      jointGaussianApproxPDF μE σEsq μM σMsq (μE, μM) := by
  simp only [jointGaussianApproxPDF_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hpref : 0 ≤ 1 / (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hexp_nonpos : -(p.1 - μE) ^ 2 / (2 * σEsq) - (p.2 - μM) ^ 2 / (2 * σMsq) ≤ 0 := by
    have h1 : 0 ≤ (p.1 - μE) ^ 2 / (2 * σEsq) := div_nonneg (sq_nonneg _) (by positivity)
    have h2 : 0 ≤ (p.2 - μM) ^ 2 / (2 * σMsq) := div_nonneg (sq_nonneg _) (by positivity)
    rw [neg_div]
    linarith
  exact mul_le_of_le_one_right hpref (Real.exp_le_one_iff.mpr hexp_nonpos)

/-- For $\sigma_E^2 > 0$ and $\sigma_M^2 > 0$, `jointGaussianApproxPDF` factors as the product of
two one-dimensional `gaussianPDFReal` densities. -/
theorem jointGaussianApproxPDF_eq_mul_gaussianPDFReal (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) (e m : ℝ) :
    jointGaussianApproxPDF μE σEsq μM σMsq (e, m) =
      gaussianPDFReal μE (NNReal.mk σEsq hσE.le) e *
        gaussianPDFReal μM (NNReal.mk σMsq hσM.le) m := by
  rw [jointGaussianApproxPDF_apply, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  have hsqrt1 : Real.sqrt (2 * Real.pi * σEsq) = Real.sqrt (2 * Real.pi) * Real.sqrt σEsq :=
    Real.sqrt_mul h2pi_nonneg σEsq
  have hsqrt2 : Real.sqrt (2 * Real.pi * σMsq) = Real.sqrt (2 * Real.pi) * Real.sqrt σMsq :=
    Real.sqrt_mul h2pi_nonneg σMsq
  have hprod :
      Real.sqrt (2 * Real.pi * σEsq) * Real.sqrt (2 * Real.pi * σMsq) =
        2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq := by
    rw [hsqrt1, hsqrt2]
    calc
      Real.sqrt (2 * Real.pi) * Real.sqrt σEsq * (Real.sqrt (2 * Real.pi) * Real.sqrt σMsq)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              Real.sqrt σEsq * Real.sqrt σMsq := by ring
      _ = 2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq := by
            rw [Real.mul_self_sqrt h2pi_nonneg]
  have hexp :
      Real.exp (-(e - μE) ^ 2 / (2 * σEsq) - (m - μM) ^ 2 / (2 * σMsq)) =
        Real.exp (-(e - μE) ^ 2 / (2 * σEsq)) * Real.exp (-(m - μM) ^ 2 / (2 * σMsq)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  calc
    1 / (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq) *
        (Real.exp (-(e - μE) ^ 2 / (2 * σEsq)) * Real.exp (-(m - μM) ^ 2 / (2 * σMsq)))
        = (Real.sqrt (2 * Real.pi * σEsq) * Real.sqrt (2 * Real.pi * σMsq))⁻¹ *
            (Real.exp (-(e - μE) ^ 2 / (2 * σEsq)) * Real.exp (-(m - μM) ^ 2 / (2 * σMsq))) := by
          rw [hprod, one_div]
    _ = (Real.sqrt (2 * Real.pi * σEsq))⁻¹ * Real.exp (-(e - μE) ^ 2 / (2 * σEsq)) *
          ((Real.sqrt (2 * Real.pi * σMsq))⁻¹ * Real.exp (-(m - μM) ^ 2 / (2 * σMsq))) := by
          rw [mul_inv]
          ring

/-- Private helper: positive real number gives nonzero `NNReal`. -/
private theorem nnreal_mk_ne_zero {x : ℝ} (hx : 0 < x) :
    NNReal.mk x hx.le ≠ 0 := by
  exact ne_of_gt (by exact_mod_cast hx)

/-- Private helper: first moment of a 1D `gaussianPDFReal` with positive variance. -/
private theorem integral_mul_gaussianPDFReal (μ : ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    (∫ x : ℝ, x * gaussianPDFReal μ (NNReal.mk σsq hσ.le) x) = μ := by
  set v : ℝ≥0 := NNReal.mk σsq hσ.le
  have hv : v ≠ 0 := nnreal_mk_ne_zero hσ
  have h := integral_gaussianReal_eq_integral_smul (μ := μ) (v := v)
    (f := fun x : ℝ ↦ x) hv
  rw [integral_id_gaussianReal] at h
  simpa [smul_eq_mul, mul_comm] using h.symm

/-- Private helper: second moment of a 1D `gaussianPDFReal` with positive variance. -/
private theorem integral_sq_mul_gaussianPDFReal (μ : ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    (∫ x : ℝ, x ^ 2 * gaussianPDFReal μ (NNReal.mk σsq hσ.le) x) = μ ^ 2 + σsq := by
  set v : ℝ≥0 := NNReal.mk σsq hσ.le
  have hv : v ≠ 0 := nnreal_mk_ne_zero hσ
  have h := integral_gaussianReal_eq_integral_smul (μ := μ) (v := v)
    (f := fun x : ℝ ↦ x ^ 2) hv
  have hvar : variance (id : ℝ → ℝ) (gaussianReal μ v) =
      (∫ x : ℝ, x ^ 2 ∂gaussianReal μ v) - (∫ x : ℝ, x ∂gaussianReal μ v) ^ 2 := by
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ v) := by
      simpa using memLp_id_gaussianReal (μ := μ) (v := v) (2 : ℝ≥0)
    simpa [Pi.pow_apply] using variance_eq_sub hmem
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal μ v) = μ ^ 2 + σsq := by
    change σsq = (∫ x : ℝ, x ^ 2 ∂gaussianReal μ v) - μ ^ 2 at hvar
    linarith
  rw [hsq] at h
  simpa [smul_eq_mul, mul_comm] using h.symm

/-- Normalization of `jointGaussianApproxPDF`: for $\sigma_E^2 > 0$ and $\sigma_M^2 > 0$,
$\int_{\mathbb{R} \times \mathbb{R}} P(x)\,dx = 1$. -/
theorem integral_jointGaussianApproxPDF (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) :
    (∫ p : ℝ × ℝ, jointGaussianApproxPDF μE σEsq μM σMsq p) = 1 := by
  have hvE : NNReal.mk σEsq hσE.le ≠ 0 := nnreal_mk_ne_zero hσE
  have hvM : NNReal.mk σMsq hσM.le ≠ 0 := nnreal_mk_ne_zero hσM
  have hcongr :
      (∫ p : ℝ × ℝ, jointGaussianApproxPDF μE σEsq μM σMsq p) =
        ∫ p : ℝ × ℝ, gaussianPDFReal μE (NNReal.mk σEsq hσE.le) p.1 *
          gaussianPDFReal μM (NNReal.mk σMsq hσM.le) p.2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact jointGaussianApproxPDF_eq_mul_gaussianPDFReal μE hσE μM hσM p.1 p.2
  rw [hcongr, Measure.volume_eq_prod, integral_prod_mul,
    integral_gaussianPDFReal_eq_one μE hvE, integral_gaussianPDFReal_eq_one μM hvM, mul_one]

/-- First marginal moment $(1, 0)$ of `jointGaussianApproxPDF`:
$\int_{\mathbb{R} \times \mathbb{R}} e\,P(e, m)\,de\,dm = \mu_E$. -/
theorem integral_fst_mul_jointGaussianApproxPDF (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) :
    (∫ x : ℝ × ℝ, x.1 * jointGaussianApproxPDF μE σEsq μM σMsq x) = μE := by
  have hvM : NNReal.mk σMsq hσM.le ≠ 0 := nnreal_mk_ne_zero hσM
  have hcongr :
      (∫ x : ℝ × ℝ, x.1 * jointGaussianApproxPDF μE σEsq μM σMsq x) =
        ∫ x : ℝ × ℝ, (x.1 * gaussianPDFReal μE (NNReal.mk σEsq hσE.le) x.1) *
          gaussianPDFReal μM (NNReal.mk σMsq hσM.le) x.2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Prod.eta x, jointGaussianApproxPDF_eq_mul_gaussianPDFReal μE hσE μM hσM x.1 x.2,
      mul_assoc]
  rw [hcongr, Measure.volume_eq_prod,
    integral_prod_mul (fun e : ℝ ↦ e * gaussianPDFReal μE (NNReal.mk σEsq hσE.le) e)
      (gaussianPDFReal μM (NNReal.mk σMsq hσM.le)),
    integral_mul_gaussianPDFReal μE hσE, integral_gaussianPDFReal_eq_one μM hvM, mul_one]

/-- First marginal moment $(0, 1)$ of `jointGaussianApproxPDF`:
$\int_{\mathbb{R} \times \mathbb{R}} m\,P(e, m)\,de\,dm = \mu_M$. -/
theorem integral_snd_mul_jointGaussianApproxPDF (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) :
    (∫ x : ℝ × ℝ, x.2 * jointGaussianApproxPDF μE σEsq μM σMsq x) = μM := by
  have hvE : NNReal.mk σEsq hσE.le ≠ 0 := nnreal_mk_ne_zero hσE
  have hcongr :
      (∫ x : ℝ × ℝ, x.2 * jointGaussianApproxPDF μE σEsq μM σMsq x) =
        ∫ x : ℝ × ℝ, gaussianPDFReal μE (NNReal.mk σEsq hσE.le) x.1 *
          (x.2 * gaussianPDFReal μM (NNReal.mk σMsq hσM.le) x.2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Prod.eta x, jointGaussianApproxPDF_eq_mul_gaussianPDFReal μE hσE μM hσM x.1 x.2]
    ring
  rw [hcongr, Measure.volume_eq_prod,
    integral_prod_mul (gaussianPDFReal μE (NNReal.mk σEsq hσE.le))
      (fun m : ℝ ↦ m * gaussianPDFReal μM (NNReal.mk σMsq hσM.le) m),
    integral_gaussianPDFReal_eq_one μE hvE, integral_mul_gaussianPDFReal μM hσM, one_mul]

/-- Second marginal moment $(2, 0)$ of `jointGaussianApproxPDF`:
$\int_{\mathbb{R} \times \mathbb{R}} e^2\,P(e, m)\,de\,dm = \mu_E^2 + \sigma_E^2$. -/
theorem integral_fst_sq_mul_jointGaussianApproxPDF (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) :
    (∫ x : ℝ × ℝ, x.1 ^ 2 * jointGaussianApproxPDF μE σEsq μM σMsq x) = μE ^ 2 + σEsq := by
  have hvM : NNReal.mk σMsq hσM.le ≠ 0 := nnreal_mk_ne_zero hσM
  have hcongr :
      (∫ x : ℝ × ℝ, x.1 ^ 2 * jointGaussianApproxPDF μE σEsq μM σMsq x) =
        ∫ x : ℝ × ℝ, (x.1 ^ 2 * gaussianPDFReal μE (NNReal.mk σEsq hσE.le) x.1) *
          gaussianPDFReal μM (NNReal.mk σMsq hσM.le) x.2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Prod.eta x, jointGaussianApproxPDF_eq_mul_gaussianPDFReal μE hσE μM hσM x.1 x.2,
      mul_assoc]
  rw [hcongr, Measure.volume_eq_prod,
    integral_prod_mul (fun e : ℝ ↦ e ^ 2 * gaussianPDFReal μE (NNReal.mk σEsq hσE.le) e)
      (gaussianPDFReal μM (NNReal.mk σMsq hσM.le)),
    integral_sq_mul_gaussianPDFReal μE hσE, integral_gaussianPDFReal_eq_one μM hvM, mul_one]

/-- Second marginal moment $(0, 2)$ of `jointGaussianApproxPDF`:
$\int_{\mathbb{R} \times \mathbb{R}} m^2\,P(e, m)\,de\,dm = \mu_M^2 + \sigma_M^2$. -/
theorem integral_snd_sq_mul_jointGaussianApproxPDF (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) :
    (∫ x : ℝ × ℝ, x.2 ^ 2 * jointGaussianApproxPDF μE σEsq μM σMsq x) = μM ^ 2 + σMsq := by
  have hvE : NNReal.mk σEsq hσE.le ≠ 0 := nnreal_mk_ne_zero hσE
  have hcongr :
      (∫ x : ℝ × ℝ, x.2 ^ 2 * jointGaussianApproxPDF μE σEsq μM σMsq x) =
        ∫ x : ℝ × ℝ, gaussianPDFReal μE (NNReal.mk σEsq hσE.le) x.1 *
          (x.2 ^ 2 * gaussianPDFReal μM (NNReal.mk σMsq hσM.le) x.2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Prod.eta x, jointGaussianApproxPDF_eq_mul_gaussianPDFReal μE hσE μM hσM x.1 x.2]
    ring
  rw [hcongr, Measure.volume_eq_prod,
    integral_prod_mul (gaussianPDFReal μE (NNReal.mk σEsq hσE.le))
      (fun m : ℝ ↦ m ^ 2 * gaussianPDFReal μM (NNReal.mk σMsq hσM.le) m),
    integral_gaussianPDFReal_eq_one μE hvE, integral_sq_mul_gaussianPDFReal μM hσM, one_mul]

/-- Mixed second moment $(1, 1)$ of `jointGaussianApproxPDF`:
$\int_{\mathbb{R} \times \mathbb{R}} (e \cdot m)\,P(e, m)\,de\,dm = \mu_E \mu_M$. -/
theorem integral_fst_mul_snd_mul_jointGaussianApproxPDF (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) :
    (∫ x : ℝ × ℝ, (x.1 * x.2) * jointGaussianApproxPDF μE σEsq μM σMsq x) = μE * μM := by
  have hcongr :
      (∫ x : ℝ × ℝ, (x.1 * x.2) * jointGaussianApproxPDF μE σEsq μM σMsq x) =
        ∫ x : ℝ × ℝ, (x.1 * gaussianPDFReal μE (NNReal.mk σEsq hσE.le) x.1) *
          (x.2 * gaussianPDFReal μM (NNReal.mk σMsq hσM.le) x.2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Prod.eta x, jointGaussianApproxPDF_eq_mul_gaussianPDFReal μE hσE μM hσM x.1 x.2]
    ring
  rw [hcongr, Measure.volume_eq_prod,
    integral_prod_mul (fun e : ℝ ↦ e * gaussianPDFReal μE (NNReal.mk σEsq hσE.le) e)
      (fun m : ℝ ↦ m * gaussianPDFReal μM (NNReal.mk σMsq hσM.le) m),
    integral_mul_gaussianPDFReal μE hσE, integral_mul_gaussianPDFReal μM hσM]

/-- Zero covariance of the coordinate projections under the two-dimensional factorized Gaussian
measure $\mathcal{N}(\mu_E, \sigma_E^2) \otimes \mathcal{N}(\mu_M, \sigma_M^2)$. -/
theorem covariance_fst_snd_prod_gaussianReal (μE : ℝ) (σEsq : ℝ≥0) (μM : ℝ) (σMsq : ℝ≥0) :
    covariance Prod.fst Prod.snd ((gaussianReal μE σEsq).prod (gaussianReal μM σMsq)) = 0 := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal μE σEsq) := by
    simpa using memLp_id_gaussianReal (μ := μE) (v := σEsq) (2 : ℝ≥0)
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal μM σMsq) := by
    simpa using memLp_id_gaussianReal (μ := μM) (v := σMsq) (2 : ℝ≥0)
  exact covariance_fst_snd_prod h1 h2

/-- Complete second-order moment matching: for any probability space $(\Omega, \nu)$ and any
uncorrelated pair of $L^2$ random variables $(E, M)$ with positive variances
$\sigma_E^2 = \mathrm{Var}(E) > 0$ and $\sigma_M^2 = \mathrm{Var}(M) > 0$, the Gaussian
approximation density reproduces every joint moment $\mathbb{E}[E^p M^q]$ of total degree
$p + q \le 2$. -/
theorem integral_pow_mul_jointGaussianApproxPDF_eq_moment {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {E M : Ω → ℝ}
    (hE : MemLp E 2 ν) (hM : MemLp M 2 ν)
    (hvarE : 0 < variance E ν) (hvarM : 0 < variance M ν)
    (hcov : covariance E M ν = 0) {p q : ℕ} (hpq : p + q ≤ 2) :
    (∫ x : ℝ × ℝ,
        (x.1 ^ p * x.2 ^ q) *
          jointGaussianApproxPDF (∫ ω, E ω ∂ν) (variance E ν) (∫ ω, M ω ∂ν) (variance M ν) x) =
      ∫ ω, E ω ^ p * M ω ^ q ∂ν := by
  set μE := ∫ ω, E ω ∂ν
  set σEsq := variance E ν
  set μM := ∫ ω, M ω ∂ν
  set σMsq := variance M ν
  match p, q with
  | 0, 0 =>
      simpa only [pow_zero, mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul]
        using integral_jointGaussianApproxPDF μE hvarE μM hvarM
  | 1, 0 =>
      simpa only [pow_one, pow_zero, mul_one]
        using integral_fst_mul_jointGaussianApproxPDF μE hvarE μM hvarM
  | 0, 1 =>
      simpa only [pow_zero, pow_one, one_mul]
        using integral_snd_mul_jointGaussianApproxPDF μE hvarE μM hvarM
  | 2, 0 =>
      have hsub := variance_eq_sub hE
      have hE2 : (∫ ω, E ω ^ 2 ∂ν) = μE ^ 2 + σEsq := by
        change σEsq = (∫ ω, E ω ^ 2 ∂ν) - μE ^ 2 at hsub
        linarith
      simpa only [pow_zero, mul_one, hE2]
        using integral_fst_sq_mul_jointGaussianApproxPDF μE hvarE μM hvarM
  | 0, 2 =>
      have hsub := variance_eq_sub hM
      have hM2 : (∫ ω, M ω ^ 2 ∂ν) = μM ^ 2 + σMsq := by
        change σMsq = (∫ ω, M ω ^ 2 ∂ν) - μM ^ 2 at hsub
        linarith
      simpa only [pow_zero, one_mul, hM2]
        using integral_snd_sq_mul_jointGaussianApproxPDF μE hvarE μM hvarM
  | 1, 1 =>
      have hsub := covariance_eq_sub hE hM
      rw [hcov] at hsub
      have hEM : (∫ ω, E ω * M ω ∂ν) = μE * μM := by
        change (0 : ℝ) = (∫ ω, E ω * M ω ∂ν) - μE * μM at hsub
        linarith
      simpa only [pow_one, hEM]
        using integral_fst_mul_snd_mul_jointGaussianApproxPDF μE hvarE μM hvarM
  | p + 3, _ => omega
  | _ + 2, _ + 1 => omega
  | _ + 1, _ + 2 => omega
  | _, _ + 3 => omega

/-- Second-order moment matching specialized to bipartite linear entanglement entropy
$E_{\mathrm{lin}}$ and linear stabilizer entropy $M_{\mathrm{lin}}$ for any ensemble $\nu$ of
$n$-qubit states partitioned as $(m_A, m_B)$ on which $E_{\mathrm{lin}}$ and $M_{\mathrm{lin}}$
are square-integrable, non-degenerate, and uncorrelated. -/
theorem integral_pow_mul_jointGaussianApproxPDF_entanglement_magic {n : ℕ}
    {mA mB : Type*} [Fintype mA] [Fintype mB]
    (equiv : mA × mB ≃ QubitIdx n)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (ρ : Ω → Matrix (QubitIdx n) (QubitIdx n) ℂ)
    (hE : MemLp (fun ω ↦ linearEntanglementEntropy ((ρ ω).submatrix equiv equiv)) 2 ν)
    (hM : MemLp (fun ω ↦ linearStabilizerEntropy (ρ ω)) 2 ν)
    (hvarE : 0 < variance (fun ω ↦ linearEntanglementEntropy ((ρ ω).submatrix equiv equiv)) ν)
    (hvarM : 0 < variance (fun ω ↦ linearStabilizerEntropy (ρ ω)) ν)
    (hcov :
      covariance (fun ω ↦ linearEntanglementEntropy ((ρ ω).submatrix equiv equiv))
        (fun ω ↦ linearStabilizerEntropy (ρ ω)) ν = 0)
    {p q : ℕ} (hpq : p + q ≤ 2) :
    (∫ x : ℝ × ℝ,
        (x.1 ^ p * x.2 ^ q) *
          jointGaussianApproxPDF
            (∫ ω, linearEntanglementEntropy ((ρ ω).submatrix equiv equiv) ∂ν)
            (variance (fun ω ↦ linearEntanglementEntropy ((ρ ω).submatrix equiv equiv)) ν)
            (∫ ω, linearStabilizerEntropy (ρ ω) ∂ν)
            (variance (fun ω ↦ linearStabilizerEntropy (ρ ω)) ν) x) =
      ∫ ω,
        linearEntanglementEntropy ((ρ ω).submatrix equiv equiv) ^ p *
          linearStabilizerEntropy (ρ ω) ^ q ∂ν :=
  integral_pow_mul_jointGaussianApproxPDF_eq_moment hE hM hvarE hvarM hcov hpq

/-- Level-set characterization of `jointGaussianApproxPDF` at height $0 < c$:
$P(e, m) = c$ iff $(e - \mu_E)^2 / (2\sigma_E^2) + (m - \mu_M)^2 / (2\sigma_M^2) =
-\log(2\pi\sqrt{\sigma_E^2}\sqrt{\sigma_M^2}\,c)$. -/
theorem jointGaussianApproxPDF_eq_iff (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) {c : ℝ} (hc_pos : 0 < c) (e m : ℝ) :
    jointGaussianApproxPDF μE σEsq μM σMsq (e, m) = c ↔
      (e - μE) ^ 2 / (2 * σEsq) + (m - μM) ^ 2 / (2 * σMsq) =
        -Real.log (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq * c) := by
  set A : ℝ := 2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.sqrt σEsq := Real.sqrt_pos.mpr hσE
    have h2 : 0 < Real.sqrt σMsq := Real.sqrt_pos.mpr hσM
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hAc_pos : 0 < A * c := mul_pos hA_pos hc_pos
  rw [jointGaussianApproxPDF_apply]
  change (1 / A) * Real.exp (-(e - μE) ^ 2 / (2 * σEsq) - (m - μM) ^ 2 / (2 * σMsq)) = c ↔ _
  set Q : ℝ := (e - μE) ^ 2 / (2 * σEsq) + (m - μM) ^ 2 / (2 * σMsq)
  have hQ : -(e - μE) ^ 2 / (2 * σEsq) - (m - μM) ^ 2 / (2 * σMsq) = -Q := by
    simp only [Q]; ring
  rw [hQ]
  constructor
  · intro h
    have hexp : Real.exp (-Q) = A * c := by
      have hmul := congrArg (A * ·) h
      field_simp [hA_pos.ne'] at hmul
      linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    linarith
  · intro h
    have hneg : -Q = Real.log (A * c) := by linarith
    rw [hneg, Real.exp_log hAc_pos]
    field_simp [hA_pos.ne']

/-- Axis-aligned elliptical level curves of `jointGaussianApproxPDF`: for $\sigma_E^2 > 0$,
$\sigma_M^2 > 0$, and level $0 < c < 1 / (2\pi\sqrt{\sigma_E^2}\sqrt{\sigma_M^2})$, the equation
$P(e, m) = c$ is equivalent to the positive-radius axis-aligned ellipse
$$\frac{(e - \mu_E)^2}{2\sigma_E^2} + \frac{(m - \mu_M)^2}{2\sigma_M^2}
  = -\log\!\bigl(2\pi\sqrt{\sigma_E^2}\sqrt{\sigma_M^2}\,c\bigr) > 0.$$ -/
theorem jointGaussianApproxPDF_eq_iff_ellipse (μE : ℝ) {σEsq : ℝ} (hσE : 0 < σEsq)
    (μM : ℝ) {σMsq : ℝ} (hσM : 0 < σMsq) {c : ℝ} (hc_pos : 0 < c)
    (hc_lt : c < 1 / (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq)) (e m : ℝ) :
    (jointGaussianApproxPDF μE σEsq μM σMsq (e, m) = c ↔
      (e - μE) ^ 2 / (2 * σEsq) + (m - μM) ^ 2 / (2 * σMsq) =
        -Real.log (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq * c)) ∧
      0 < -Real.log (2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq * c) := by
  refine ⟨jointGaussianApproxPDF_eq_iff μE hσE μM hσM hc_pos e m, ?_⟩
  set A : ℝ := 2 * Real.pi * Real.sqrt σEsq * Real.sqrt σMsq
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.sqrt σEsq := Real.sqrt_pos.mpr hσE
    have h2 : 0 < Real.sqrt σMsq := Real.sqrt_pos.mpr hσM
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hAc_pos : 0 < A * c := mul_pos hA_pos hc_pos
  have hAc_lt_one : A * c < 1 := by
    have h := mul_lt_mul_of_pos_left hc_lt hA_pos
    rwa [mul_one_div_cancel hA_pos.ne'] at h
  have hlog_neg : Real.log (A * c) < 0 := Real.log_neg hAc_pos hAc_lt_one
  linarith

/-! ### Part 3: Concentrating Gaussian Sequence with Constant Non-Zero Correlation -/

/-- Product probability measure $\mathcal{N}(0, (1/n)^2) \otimes \mathcal{N}(0, (1/n)^2)$ on
$\mathbb{R} \times \mathbb{R}$ modeling two independent shrinking Gaussian random variables
$Z_1, Z_2 \sim \mathcal{N}(0, \sigma_n^2)$ with $\sigma_n = 1 / n$. -/
@[nolint defsWithUnderscore]
noncomputable def indepShrinkingGaussian (n : ℕ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _))).prod
    (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)))

/-- Definitional unfolding of `indepShrinkingGaussian`. -/
theorem indepShrinkingGaussian_def (n : ℕ) :
    indepShrinkingGaussian n =
      (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _))).prod
        (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _))) := by
  rfl

/-- For every $n \in \mathbb{N}$, `indepShrinkingGaussian n` is a probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureIndepShrinkingGaussian (n : ℕ) :
    IsProbabilityMeasure (indepShrinkingGaussian n) := by
  rw [indepShrinkingGaussian_def]
  infer_instance

/-- First coordinate random variable $X(z_1, z_2) = z_1$ on $\mathbb{R} \times \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def corrX : ℝ × ℝ → ℝ :=
  Prod.fst

/-- Unapplied definitional equality for `corrX`. -/
theorem corrX_def : corrX = Prod.fst := by
  rfl

/-- Pointwise evaluation of `corrX`. -/
@[simp, grind =]
lemma corrX_apply (z : ℝ × ℝ) : corrX z = z.1 := by
  rfl

/-- Correlated linear combination $Y_\rho(z_1, z_2) = \rho z_1 + \sqrt{1 - \rho^2}\,z_2$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def corrY (ρ : ℝ) : ℝ × ℝ → ℝ :=
  fun z ↦ ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2

/-- Unapplied definitional equality for `corrY`. -/
theorem corrY_def (ρ : ℝ) :
    corrY ρ = fun z ↦ ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2 := by
  rfl

/-- Pointwise evaluation of `corrY`. -/
@[simp, grind =]
lemma corrY_apply (ρ : ℝ) (z : ℝ × ℝ) :
    corrY ρ z = ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2 := by
  rfl

/-- Pearson correlation coefficient
$\mathrm{Corr}(X, Y) = \mathrm{Cov}(X, Y) / \sqrt{\mathrm{Var}(X)\,\mathrm{Var}(Y)}$ of two
real-valued random variables $X, Y$ under a measure $\mu$. -/
@[nolint defsWithUnderscore]
noncomputable def pearsonCorrelation {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  covariance X Y μ / Real.sqrt (variance X μ * variance Y μ)

/-- Unapplied definitional equality for `pearsonCorrelation`. -/
theorem pearsonCorrelation_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) :
    pearsonCorrelation X Y =
      fun μ : Measure Ω ↦ covariance X Y μ / Real.sqrt (variance X μ * variance Y μ) := by
  rfl

/-- Evaluation of `pearsonCorrelation`. -/
@[simp, grind =]
lemma pearsonCorrelation_apply {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorrelation X Y μ =
      covariance X Y μ / Real.sqrt (variance X μ * variance Y μ) := by
  rfl

/-- Symmetry of Pearson correlation: $\mathrm{Corr}(X, Y) = \mathrm{Corr}(Y, X)$. -/
theorem pearsonCorrelation_comm {Ω : Type*} [MeasurableSpace Ω]
    (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorrelation X Y μ = pearsonCorrelation Y X μ := by
  rw [pearsonCorrelation_apply, pearsonCorrelation_apply, covariance_comm, mul_comm (variance X μ)]

/-- Independent $L^2$ random variables have zero Pearson correlation. -/
theorem pearsonCorrelation_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    pearsonCorrelation X Y μ = 0 := by
  rw [pearsonCorrelation_apply, hXY.covariance_eq_zero hX hY, zero_div]

/-- Under $\mathcal{N}(0, 1)$, $X(x) = x$ and $Y(x) = x^2$ have zero Pearson correlation. -/
theorem pearsonCorrelation_id_sq_stdGaussian :
    pearsonCorrelation (id : ℝ → ℝ) (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 0 := by
  rw [pearsonCorrelation_apply, covariance_id_sq_stdGaussian, zero_div]

/-- Normalized one-dimensional Gaussian density for standard deviation $\sigma_n = 1 / n$
($n \ge 1$):
$$\mathrm{gaussianPDFReal}\bigl(0, (1/n)^2, x\bigr)
  = \frac{\exp(-x^2 / (2 (1/n)^2))}{\sqrt{2\pi}\,(1/n)}.$$ -/
theorem gaussianPDFReal_shrinking_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    gaussianPDFReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)) x =
      Real.exp (-x ^ 2 / (2 * (1 / (n : ℝ)) ^ 2)) /
        (Real.sqrt (2 * Real.pi) * (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk, sub_zero]
  have hsqrt :
      Real.sqrt (2 * Real.pi * (1 / (n : ℝ)) ^ 2) =
        Real.sqrt (2 * Real.pi) * (1 / (n : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ_pos.le]
  rw [hsqrt, inv_mul_eq_div]

/-- Under `indepShrinkingGaussian n`, the coordinate projections `Prod.fst` and `Prod.snd` are
statistically independent. -/
theorem indepFun_fst_snd_indepShrinkingGaussian (n : ℕ) :
    IndepFun Prod.fst Prod.snd (indepShrinkingGaussian n) := by
  rw [indepShrinkingGaussian_def]
  exact indepFun_prod measurable_id measurable_id

/-- Under `indepShrinkingGaussian n`, the first coordinate $Z_1 = \mathrm{Prod.fst}$ has Gaussian
law $\mathcal{N}(0, (1/n)^2)$. -/
theorem hasLaw_fst_indepShrinkingGaussian (n : ℕ) :
    HasLaw Prod.fst (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)))
      (indepShrinkingGaussian n) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    rw [indepShrinkingGaussian_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under `indepShrinkingGaussian n`, the second coordinate $Z_2 = \mathrm{Prod.snd}$ has Gaussian
law $\mathcal{N}(0, (1/n)^2)$. -/
theorem hasLaw_snd_indepShrinkingGaussian (n : ℕ) :
    HasLaw Prod.snd (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)))
      (indepShrinkingGaussian n) where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by
    rw [indepShrinkingGaussian_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Pushforward law of `corrX` under `indepShrinkingGaussian n` equals
$\mathcal{N}(0, (1/n)^2)$. -/
theorem map_corrX_indepShrinkingGaussian (n : ℕ) :
    (indepShrinkingGaussian n).map corrX =
      gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)) := by
  rw [corrX_def]
  exact (hasLaw_fst_indepShrinkingGaussian n).map_eq

/-- For $\rho \in (-1, 1)$, the pushforward law of
$Y_\rho = \rho Z_1 + \sqrt{1 - \rho^2}\,Z_2$ under `indepShrinkingGaussian n` is the same centered
Gaussian distribution $\mathcal{N}(0, (1/n)^2)$. -/
theorem map_corrY_indepShrinkingGaussian (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (indepShrinkingGaussian n).map (corrY ρ) =
      gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)) := by
  set v : ℝ≥0 := NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)
  set s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have h1m_nonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m_nonneg
  have hLaw1 :
      HasLaw (fun z : ℝ × ℝ ↦ ρ * z.1)
        (gaussianReal (ρ * 0) (NNReal.mk (ρ ^ 2) (sq_nonneg _) * v))
        (indepShrinkingGaussian n) :=
    gaussianReal_const_mul (hasLaw_fst_indepShrinkingGaussian n) ρ
  have hLaw2 :
      HasLaw (fun z : ℝ × ℝ ↦ s * z.2)
        (gaussianReal (s * 0) (NNReal.mk (s ^ 2) (sq_nonneg _) * v))
        (indepShrinkingGaussian n) :=
    gaussianReal_const_mul (hasLaw_snd_indepShrinkingGaussian n) s
  have hIndep :
      IndepFun (fun z : ℝ × ℝ ↦ ρ * z.1) (fun z : ℝ × ℝ ↦ s * z.2)
        (indepShrinkingGaussian n) :=
    (indepFun_fst_snd_indepShrinkingGaussian n).comp
      (measurable_const_mul ρ) (measurable_const_mul s)
  have hfun : corrY ρ = (fun z : ℝ × ℝ ↦ ρ * z.1) + (fun z : ℝ × ℝ ↦ s * z.2) := by
    ext z
    simp [corrY_apply, s]
  rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hIndep hLaw1 hLaw2]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, hs_sq]
    ring

/-- For $\rho \in (-1, 1)$, `corrY ρ` has Gaussian law $\mathcal{N}(0, (1/n)^2)$ under
`indepShrinkingGaussian n`. -/
theorem hasLaw_corrY_indepShrinkingGaussian (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasLaw (corrY ρ) (gaussianReal 0 (NNReal.mk ((1 / (n : ℝ)) ^ 2) (sq_nonneg _)))
      (indepShrinkingGaussian n) where
  aemeasurable := by
    rw [corrY_def]
    fun_prop
  map_eq := map_corrY_indepShrinkingGaussian n hρ

/-- Mean of `corrX` under `indepShrinkingGaussian n` is zero. -/
theorem integral_corrX_indepShrinkingGaussian (n : ℕ) :
    (∫ z : ℝ × ℝ, corrX z ∂indepShrinkingGaussian n) = 0 := by
  rw [corrX_def, (hasLaw_fst_indepShrinkingGaussian n).integral_eq, integral_id_gaussianReal]

/-- Mean of `corrY ρ` ($\rho \in (-1, 1)$) under `indepShrinkingGaussian n` is zero. -/
theorem integral_corrY_indepShrinkingGaussian (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫ z : ℝ × ℝ, corrY ρ z ∂indepShrinkingGaussian n) = 0 := by
  rw [(hasLaw_corrY_indepShrinkingGaussian n hρ).integral_eq, integral_id_gaussianReal]

/-- Variance of `corrX` under `indepShrinkingGaussian n` ($n \ge 1$):
$\mathrm{Var}(X_n) = 1 / n^2$. -/
theorem variance_corrX {n : ℕ} (hn : 1 ≤ n) :
    variance corrX (indepShrinkingGaussian n) = 1 / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [corrX_def, (hasLaw_fst_indepShrinkingGaussian n).variance_eq, variance_id_gaussianReal]
  simp only [NNReal.coe_mk]
  field_simp [hn0]

/-- Variance of `corrY ρ` ($\rho \in (-1, 1)$, $n \ge 1$) under `indepShrinkingGaussian n`:
$\mathrm{Var}(Y_n) = 1 / n^2$. -/
theorem variance_corrY {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    variance (corrY ρ) (indepShrinkingGaussian n) = 1 / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(hasLaw_corrY_indepShrinkingGaussian n hρ).variance_eq, variance_id_gaussianReal]
  simp only [NNReal.coe_mk]
  field_simp [hn0]

/-- Strict positivity of $\mathrm{Var}(X_n)$ for $n \ge 1$. -/
theorem variance_corrX_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < variance corrX (indepShrinkingGaussian n) := by
  rw [variance_corrX hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

/-- Strict positivity of $\mathrm{Var}(Y_n)$ for $n \ge 1$ and $\rho \in (-1, 1)$. -/
theorem variance_corrY_pos {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < variance (corrY ρ) (indepShrinkingGaussian n) := by
  rw [variance_corrY hn hρ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

/-- Private helper: $1 / n^2 \to 0$ as $n \to \infty$ in $\mathbb{R}$. -/
private theorem tendsto_one_div_nat_sq_atTop :
    Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ((n : ℝ)⁻¹)) Filter.atTop (nhds (0 * 0)) :=
    hinv.mul hinv
  rw [mul_zero] at hsq
  refine hsq.congr fun n ↦ ?_
  ring

/-- The variance of `corrX` under `indepShrinkingGaussian n` converges to $0$ as
$n \to \infty$. -/
theorem tendsto_variance_corrX :
    Filter.Tendsto (fun n : ℕ ↦ variance corrX (indepShrinkingGaussian n))
      Filter.atTop (nhds 0) := by
  refine tendsto_one_div_nat_sq_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (variance_corrX hn).symm

/-- For $\rho \in (-1, 1)$, the variance of `corrY ρ` under `indepShrinkingGaussian n` converges
to $0$ as $n \to \infty$. -/
theorem tendsto_variance_corrY {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ variance (corrY ρ) (indepShrinkingGaussian n))
      Filter.atTop (nhds 0) := by
  refine tendsto_one_div_nat_sq_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (variance_corrY hn hρ).symm

/-- Concentration in probability of `corrX` around $0$: for every $\varepsilon > 0$,
$\mathbb{P}_n(|X| \ge \varepsilon) \to 0$ as $n \to \infty$. -/
theorem tendsto_measureReal_abs_corrX_ge {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (indepShrinkingGaussian n).real {z : ℝ × ℝ | ε ≤ |corrX z|})
      Filter.atTop (nhds 0) := by
  have hub :
      Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) / ε ^ 2) Filter.atTop (nhds 0) := by
    simpa [zero_div] using tendsto_one_div_nat_sq_atTop.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hmem : MemLp corrX 2 (indepShrinkingGaussian n) := by
    rw [corrX_def]
    exact (hasLaw_fst_indepShrinkingGaussian n).memLp
      (by simpa using memLp_id_gaussianReal (2 : ℝ≥0))
  have hcheb := meas_ge_le_variance_div_sq hmem hε
  rw [integral_corrX_indepShrinkingGaussian n] at hcheb
  simp only [sub_zero] at hcheb
  rw [measureReal_def, ← variance_corrX hn]
  have hnonneg : 0 ≤ variance corrX (indepShrinkingGaussian n) / ε ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal hnonneg] at hle

/-- Concentration in probability of `corrY ρ` ($\rho \in (-1, 1)$) around $0$: for every
$\varepsilon > 0$, $\mathbb{P}_n(|Y_\rho| \ge \varepsilon) \to 0$ as $n \to \infty$. -/
theorem tendsto_measureReal_abs_corrY_ge {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (indepShrinkingGaussian n).real {z : ℝ × ℝ | ε ≤ |corrY ρ z|})
      Filter.atTop (nhds 0) := by
  have hub :
      Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) / ε ^ 2) Filter.atTop (nhds 0) := by
    simpa [zero_div] using tendsto_one_div_nat_sq_atTop.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Filter.Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hmem : MemLp (corrY ρ) 2 (indepShrinkingGaussian n) :=
    (hasLaw_corrY_indepShrinkingGaussian n hρ).memLp
      (by simpa using memLp_id_gaussianReal (2 : ℝ≥0))
  have hcheb := meas_ge_le_variance_div_sq hmem hε
  rw [integral_corrY_indepShrinkingGaussian n hρ] at hcheb
  simp only [sub_zero] at hcheb
  rw [measureReal_def, ← variance_corrY hn hρ]
  have hnonneg : 0 ≤ variance (corrY ρ) (indepShrinkingGaussian n) / ε ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal hnonneg] at hle

/-- Covariance between `corrX` and `corrY ρ` under `indepShrinkingGaussian n` ($n \ge 1$):
$\mathrm{Cov}(X_n, Y_n) = \rho / n^2$. -/
theorem covariance_corrX_corrY {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) :
    covariance corrX (corrY ρ) (indepShrinkingGaussian n) = ρ / (n : ℝ) ^ 2 := by
  have hZ1 : MemLp Prod.fst 2 (indepShrinkingGaussian n) :=
    (hasLaw_fst_indepShrinkingGaussian n).memLp
      (by simpa using memLp_id_gaussianReal (2 : ℝ≥0))
  have hZ2 : MemLp Prod.snd 2 (indepShrinkingGaussian n) :=
    (hasLaw_snd_indepShrinkingGaussian n).memLp
      (by simpa using memLp_id_gaussianReal (2 : ℝ≥0))
  have hY1 : MemLp (fun z : ℝ × ℝ ↦ ρ * z.1) 2 (indepShrinkingGaussian n) :=
    hZ1.const_mul ρ
  have hY2 : MemLp (fun z : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * z.2) 2 (indepShrinkingGaussian n) :=
    hZ2.const_mul (Real.sqrt (1 - ρ ^ 2))
  have hfun :
      corrY ρ =
        (fun z : ℝ × ℝ ↦ ρ * z.1) + (fun z : ℝ × ℝ ↦ Real.sqrt (1 - ρ ^ 2) * z.2) := by
    ext z
    simp [corrY_apply]
  rw [hfun, corrX_def, covariance_add_right hZ1 hY1 hY2,
    covariance_const_mul_right, covariance_const_mul_right,
    covariance_self measurable_fst.aemeasurable,
    (indepFun_fst_snd_indepShrinkingGaussian n).covariance_eq_zero hZ1 hZ2,
    mul_zero, add_zero, ← corrX_def, variance_corrX hn]
  ring

/-- The covariance between `corrX` and `corrY ρ` under `indepShrinkingGaussian n` converges to $0$
as $n \to \infty$. -/
theorem tendsto_covariance_corrX_corrY (ρ : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ covariance corrX (corrY ρ) (indepShrinkingGaussian n))
      Filter.atTop (nhds 0) := by
  have hmul :
      Filter.Tendsto (fun n : ℕ ↦ ρ * (1 / (n : ℝ) ^ 2)) Filter.atTop (nhds (ρ * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_nat_sq_atTop
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [covariance_corrX_corrY hn ρ]
  ring

/-- Constant non-zero Pearson correlation along the concentrating sequence: for all $n \ge 1$ and
$\rho \in (-1, 1)$, $\mathrm{Corr}(X_n, Y_n) = \rho$, independent of $n$. -/
theorem pearsonCorrelation_corrX_corrY {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    pearsonCorrelation corrX (corrY ρ) (indepShrinkingGaussian n) = ρ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  rw [pearsonCorrelation_apply, covariance_corrX_corrY hn ρ,
    variance_corrX hn, variance_corrY hn hρ, Real.sqrt_mul_self hpos]
  field_simp [hn0]

/-- Limit of the Pearson correlation along the concentrating sequence: for $\rho \in (-1, 1)$,
$\mathrm{Corr}(X_n, Y_n) \to \rho$ as $n \to \infty$. -/
theorem tendsto_pearsonCorrelation_corrX_corrY {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ pearsonCorrelation corrX (corrY ρ) (indepShrinkingGaussian n))
      Filter.atTop (nhds ρ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (pearsonCorrelation_corrX_corrY hn hρ).symm

end Papers.arxiv_2501_19261
