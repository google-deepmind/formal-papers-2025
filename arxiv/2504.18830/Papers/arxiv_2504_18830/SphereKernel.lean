module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2504_18830.Defs
public import TauCeti.Probability.Distributions.Beta.Uniform
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Stationary Kernels on Spheres and Periodic Sobolev Kernels

Closed-form kernel mean embeddings $K_P(x)$ and double kernel integrals $K_{PP}$ for stationary
Sobolev kernels on the two-dimensional unit sphere $\mathbb{S}^2$ under the uniform spherical
measure `TauCeti.Probability.uniformSphereMeasure`, and for periodic Sobolev kernels of order $2r$
($r \ge 1$) on $[0, 1]$ and $\mathbb{S}^1$ together with their cosine-series and Bernoulli-shift
generalizations.

## Main declarations

* `Papers.arxiv_2504_18830.sobolev32SphereKernel`,
  `Papers.arxiv_2504_18830.sobolev32SphereKernel_mean`,
  `Papers.arxiv_2504_18830.sobolev32SphereKernel_double`: Sobolev-$3/2$ kernel
  $K(x, y) = 2 - \|x - y\|_2$ on $\mathbb{S}^2$ with $K_P(x) = K_{PP} = 2 / 3$.
* `Papers.arxiv_2504_18830.sobolevInftySphereKernel`,
  `Papers.arxiv_2504_18830.sobolevInftySphereKernel_mean`,
  `Papers.arxiv_2504_18830.sobolevInftySphereKernel_double`,
  `Papers.arxiv_2504_18830.sobolevInftySphereKernel_paper_counterexample`: smooth geodesic kernel
  $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on $\mathbb{S}^2$ with exact value
  $K_P(x) = K_{PP} = (1 - 25 e^{-24}) / 6 \ne 1 - e^{-48}$.
* `Papers.arxiv_2504_18830.sobolevInftySphereSqKernel`,
  `Papers.arxiv_2504_18830.sobolevInftySphereSqKernel_mean`,
  `Papers.arxiv_2504_18830.sobolevInftySphereSqKernel_double`: squared-chordal variant
  $48 \exp(-12 \|x - y\|_2^2)$ on $\mathbb{S}^2$ attaining $K_P(x) = K_{PP} = 1 - e^{-48}$.
* `Papers.arxiv_2504_18830.periodicSobolevKernel`,
  `Papers.arxiv_2504_18830.periodicSobolevKernel_eq_tsum`,
  `Papers.arxiv_2504_18830.periodicSobolevKernel_mean_uniform`,
  `Papers.arxiv_2504_18830.periodicSobolevKernel_double_uniform`: periodic Sobolev kernel of
  order $2r$ on $[0, 1]$, its cosine expansion, and unit embeddings $K_P^{2r}(x) = K_{PP}^{2r} = 1$.
* `Papers.arxiv_2504_18830.circleUnitCoord`,
  `Papers.arxiv_2504_18830.periodicSobolevCircleKernel`,
  `Papers.arxiv_2504_18830.periodicSobolevCircleKernel_mean`,
  `Papers.arxiv_2504_18830.periodicSobolevCircleKernel_double`: circle $\mathbb{S}^1$
  counterparts under `TauCeti.Probability.uniformSphereMeasure ℂ`.
* `Papers.arxiv_2504_18830.generalCosineKernel`,
  `Papers.arxiv_2504_18830.generalCosineKernel_mean_uniform`,
  `Papers.arxiv_2504_18830.generalCosineKernel_double_uniform`,
  `Papers.arxiv_2504_18830.zeroMeanPerturbedKernel_mean_uniform`,
  `Papers.arxiv_2504_18830.bernoulliShiftPeriodicSobolevKernel`,
  `Papers.arxiv_2504_18830.bernoulliShiftPeriodicSobolevKernel_mean_uniform`,
  `Papers.arxiv_2504_18830.bernoulliShiftPeriodicSobolevKernel_double_uniform`: general cosine
  series, zero-mean perturbation invariance, and Bernoulli-shifted periodic Sobolev kernels.

## Source correspondence

* Equations `(45)`–`(46)` (`kp_kpp_sobolev32_sphere`, `main.tex:522-528`):
  `sobolev32SphereKernel`, `sobolev32SphereKernel_mean`, `sobolev32SphereKernel_double`.
* Equations `(47)`–`(48)` (`kp_kpp_sobolevinfty_sphere`, `main.tex:530-536`):
  `sobolevInftySphereKernel`, `sobolevInftySphereKernel_mean`, `sobolevInftySphereKernel_double`,
  `sobolevInftySphereKernel_paper_counterexample`, `sobolevInftySphereSqKernel`,
  `sobolevInftySphereSqKernel_mean`, `sobolevInftySphereSqKernel_double`.
* Equations `(49)`–`(50)` (`eq:periodic_sobolev_kernel`, `eq:korobov-expansion`,
  `main.tex:541-545`): `periodicSobolevKernel`, `periodicSobolevKernel_eq_tsum`.
* Equation `(51)` (`eq:korobov-embeddings`, `main.tex:547-553`):
  `periodicSobolevKernel_mean_uniform`, `periodicSobolevKernel_double_uniform`,
  `circleUnitCoord`, `periodicSobolevCircleKernel`, `periodicSobolevCircleKernel_mean`,
  `periodicSobolevCircleKernel_double`.
* Generalizations (`main.tex:556-558`): `generalCosineKernel`,
  `generalCosineKernel_mean_uniform`, `generalCosineKernel_double_uniform`,
  `zeroMeanPerturbedKernel_mean_uniform`, `bernoulliShiftPeriodicSobolevKernel`,
  `bernoulliShiftPeriodicSobolevKernel_mean_uniform`,
  `bernoulliShiftPeriodicSobolevKernel_double_uniform`.

## Formalization Notes

* Section 3.6, Equation `(48)` (`kp_kpp_sobolevinfty_sphere`, `main.tex:531-536`): For
  $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on $\mathbb{S}^2$, the exact spherical mean embedding and
  double integral equal $(1 - 25 e^{-24}) / 6$ rather than $1 - e^{-48}$ (proved distinct in
  `sobolevInftySphereKernel_paper_counterexample`). The formula $1 - e^{-48}$ holds when the
  chordal distance in the exponent is squared: $K_{\mathrm{sq}}(x, y) = 48 \exp(-12 \|x - y\|_2^2)$
  (`sobolevInftySphereSqKernel_mean`, `sobolevInftySphereSqKernel_double`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal Real InnerProductSpace BigOperators

namespace Papers.arxiv_2504_18830

public section

section SphericalKernels

private lemma sphere_norm_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) :
    ‖(x : E) - y‖ = √(2 * (1 - ⟪(x : E), (y : E)⟫_ℝ)) := by
  have hx : ‖(x : E)‖ = 1 := by simp
  have hy : ‖(y : E)‖ = 1 := by simp
  have hsq : ‖(x : E) - y‖ ^ 2 = 2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sphere_norm_sub_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Metric.sphere (0 : E) 1) :
    ‖(x : E) - y‖ ^ 2 = 2 * (1 - ⟪(x : E), (y : E)⟫_ℝ) := by
  rw [sphere_norm_sub_eq, Real.sq_sqrt]
  have hle : ⟪(x : E), (y : E)⟫_ℝ ≤ 1 := by
    calc
      ⟪(x : E), (y : E)⟫_ℝ ≤ ‖(x : E)‖ * ‖(y : E)‖ := real_inner_le_norm _ _
      _ = 1 * 1 := by simp
      _ = 1 := mul_one 1
  linarith

private lemma map_inner_uniformSphereMeasure_euclid3
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
      (TauCeti.Probability.uniformMeasure 0 1).map (fun t : ℝ ↦ 2 * t - 1) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hfin : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2 = 1 := by
    simp only [finrank_euclideanSpace_fin]
    norm_num
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd (x : EuclideanSpace ℝ (Fin 3)), hfin,
    TauCeti.Probability.betaMeasure_one_one, hx]
  congr 1
  funext t
  ring

private lemma integral_comp_inner_uniformSphereMeasure_euclid3
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ∫ t in (0 : ℝ)..1, g (2 * t - 1) := by
  have hinner_meas :
      Measurable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hlin_meas : Measurable (fun t : ℝ ↦ 2 * t - 1) := by fun_prop
  rw [← integral_map hinner_meas.aemeasurable hg.aestronglyMeasurable,
    map_inner_uniformSphereMeasure_euclid3 x,
    integral_map hlin_meas.aemeasurable hg.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp

private lemma integral_const_uniformSphereMeasure_euclid3 (c : ℝ) :
    ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, c
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = c := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  simp

/-- The Sobolev-$3/2$ kernel $K(x, y) = 2 - \|x - y\|_2$ on the two-dimensional unit sphere
$\mathbb{S}^2$. -/
noncomputable def sobolev32SphereKernel
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  2 - ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖

theorem sobolev32SphereKernel_def
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sobolev32SphereKernel x y = 2 - ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖ := by rfl

/-- Closed-form spherical kernel mean embedding $K_P(x) = 2 / 3$ of the Sobolev-$3/2$ kernel on
$\mathbb{S}^2$ under the uniform spherical measure. -/
theorem sobolev32SphereKernel_mean
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    kernelMeanEmbedding sobolev32SphereKernel
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) x = 2 / 3 := by
  rw [kernelMeanEmbedding_def]
  simp_rw [sobolev32SphereKernel_def, sphere_norm_sub_eq]
  have hg : Continuous (fun z : ℝ ↦ 2 - √(2 * (1 - z))) := by fun_prop
  rw [integral_comp_inner_uniformSphereMeasure_euclid3 x hg]
  have hcongr : EqOn (fun t : ℝ ↦ 2 - √(2 * (1 - (2 * t - 1))))
      (fun t : ℝ ↦ 2 - 2 * √(1 - t)) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    have h4 : 2 * (1 - (2 * t - 1)) = 2 ^ 2 * (1 - t) := by ring
    dsimp only
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [intervalIntegral.integral_congr hcongr]
  have hsub : ∫ t in (0 : ℝ)..1, (2 - 2 * √(1 - t)) =
      (∫ _ in (0 : ℝ)..1, (2 : ℝ)) - 2 * ∫ t in (0 : ℝ)..1, √(1 - t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul 2),
      intervalIntegral.integral_const_mul]
  rw [hsub, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ √s) (1 : ℝ)]
  simp only [sub_zero, sub_self, one_mul, Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Closed-form double spherical kernel integral $K_{PP} = 2 / 3$ of the Sobolev-$3/2$ kernel on
$\mathbb{S}^2$ under the uniform spherical measure. -/
theorem sobolev32SphereKernel_double :
    kernelDoubleIntegral sobolev32SphereKernel
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 2 / 3 := by
  rw [kernelDoubleIntegral_def]
  simp_rw [sobolev32SphereKernel_mean]
  exact integral_const_uniformSphereMeasure_euclid3 (2 / 3)

/-- The smooth stationary kernel $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on the two-dimensional unit
sphere $\mathbb{S}^2$. -/
noncomputable def sobolevInftySphereKernel
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  48 * Real.exp (-12 * ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖)

theorem sobolevInftySphereKernel_def
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sobolevInftySphereKernel x y =
      48 * Real.exp (-12 * ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖) := by rfl

private lemma integral_exp_neg_twentyFour_sqrt :
    ∫ s in (0 : ℝ)..1, 48 * Real.exp (-24 * √s) = (1 - 25 * Real.exp (-24)) / 6 := by
  let F : ℝ → ℝ := fun s ↦ -((24 * √s + 1) * Real.exp (-24 * √s)) / 6
  have hcont : Continuous F := by
    dsimp only [F]
    fun_prop
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (48 * Real.exp (-24 * √s)) s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √t) (1 / (2 * √s)) s := Real.hasDerivAt_sqrt hs_pos.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 24 * √t + 1) (24 * (1 / (2 * √s))) s :=
      (hsqrt.const_mul 24).add_const 1
    have hneg : HasDerivAt (fun t : ℝ ↦ -24 * √t) (-24 * (1 / (2 * √s))) s :=
      hsqrt.const_mul (-24)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-24 * √t))
        (Real.exp (-24 * √s) * (-24 * (1 / (2 * √s)))) s :=
      hneg.exp
    have hprod := (hlin.mul hexp).neg.div_const 6
    convert hprod using 1
    have hsq : √s * √s = s := Real.mul_self_sqrt hs_pos.le
    have hne : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    field_simp [hne]
    nlinarith [hsq]
  have hint : IntervalIntegrable (fun s : ℝ ↦ 48 * Real.exp (-24 * √s)) volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ ↦ 48 * Real.exp (-24 * √s))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
    hcont.continuousWithinAt.tendsto hcont.continuousWithinAt.tendsto]
  dsimp only [F]
  simp only [Real.sqrt_one, Real.sqrt_zero]
  norm_num
  ring

/-- Exact closed-form spherical kernel mean embedding
$K_P(x) = (1 - 25 e^{-24}) / 6$ of $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on $\mathbb{S}^2$ under
the uniform spherical measure. -/
theorem sobolevInftySphereKernel_mean
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    kernelMeanEmbedding sobolevInftySphereKernel
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) x =
      (1 - 25 * Real.exp (-24)) / 6 := by
  rw [kernelMeanEmbedding_def]
  simp_rw [sobolevInftySphereKernel_def, sphere_norm_sub_eq]
  have hg : Continuous (fun z : ℝ ↦ 48 * Real.exp (-12 * √(2 * (1 - z)))) := by fun_prop
  rw [integral_comp_inner_uniformSphereMeasure_euclid3 x hg]
  have hcongr : EqOn (fun t : ℝ ↦ 48 * Real.exp (-12 * √(2 * (1 - (2 * t - 1)))))
      (fun t : ℝ ↦ 48 * Real.exp (-24 * √(1 - t))) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    have h4 : 2 * (1 - (2 * t - 1)) = 2 ^ 2 * (1 - t) := by ring
    dsimp only
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring_nf
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ 48 * Real.exp (-24 * √s)) (1 : ℝ)]
  simpa only [sub_zero, sub_self] using integral_exp_neg_twentyFour_sqrt

/-- Exact closed-form double spherical kernel integral
$K_{PP} = (1 - 25 e^{-24}) / 6$ of $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on $\mathbb{S}^2$ under
the uniform spherical measure. -/
theorem sobolevInftySphereKernel_double :
    kernelDoubleIntegral sobolevInftySphereKernel
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      (1 - 25 * Real.exp (-24)) / 6 := by
  rw [kernelDoubleIntegral_def]
  simp_rw [sobolevInftySphereKernel_mean]
  exact integral_const_uniformSphereMeasure_euclid3 ((1 - 25 * Real.exp (-24)) / 6)

/-- Counterexample refuting the printed identity $K_P(x) = K_{PP} = 1 - e^{-48}$ for the
unsquared spherical kernel $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on $\mathbb{S}^2$. -/
theorem sobolevInftySphereKernel_paper_counterexample :
    (1 - 25 * Real.exp (-24)) / 6 ≠ 1 - Real.exp (-48) := by
  intro heq
  have hexp48 : Real.exp (-48) = Real.exp (-24) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlin : 1 - 25 * Real.exp (-24) = 6 * (1 - Real.exp (-48)) := by linarith
  have hpos : 0 < Real.exp (-24) := Real.exp_pos (-24)
  have hle1 : Real.exp (-24) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  nlinarith

/-- Squared-chordal smooth spherical kernel $K_{\mathrm{sq}}(x, y) = 48 \exp(-12 \|x - y\|_2^2)$
on the two-dimensional unit sphere $\mathbb{S}^2$. -/
noncomputable def sobolevInftySphereSqKernel
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  48 * Real.exp (-12 * ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 2)

theorem sobolevInftySphereSqKernel_def
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sobolevInftySphereSqKernel x y =
      48 * Real.exp (-12 * ‖(x : EuclideanSpace ℝ (Fin 3)) - y‖ ^ 2) := by rfl

/-- Closed-form spherical kernel mean embedding $K_P(x) = 1 - e^{-48}$ for the squared-chordal
kernel $48 \exp(-12 \|x - y\|_2^2)$ on $\mathbb{S}^2$ under the uniform spherical measure. -/
theorem sobolevInftySphereSqKernel_mean
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    kernelMeanEmbedding sobolevInftySphereSqKernel
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) x =
      1 - Real.exp (-48) := by
  rw [kernelMeanEmbedding_def]
  simp_rw [sobolevInftySphereSqKernel_def, sphere_norm_sub_sq_eq]
  have hg : Continuous (fun z : ℝ ↦ 48 * Real.exp (-12 * (2 * (1 - z)))) := by fun_prop
  rw [integral_comp_inner_uniformSphereMeasure_euclid3 x hg]
  have hcongr : EqOn (fun t : ℝ ↦ 48 * Real.exp (-12 * (2 * (1 - (2 * t - 1)))))
      (fun t : ℝ ↦ 48 * Real.exp (48 * t - 48)) (uIcc 0 1) := by
    intro t _
    dsimp only
    ring_nf
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.exp (48 * u - 48)) (48 * Real.exp (48 * t - 48)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ 48 * u - 48) 48 t := by
      simpa using ((hasDerivAt_id t).const_mul 48).sub_const 48
    simpa [mul_comm] using hlin.exp
  have hint : IntervalIntegrable (fun t : ℝ ↦ 48 * Real.exp (48 * t - 48)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ ↦ 48 * Real.exp (48 * t - 48))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Closed-form double spherical kernel integral $K_{PP} = 1 - e^{-48}$ for the squared-chordal
kernel $48 \exp(-12 \|x - y\|_2^2)$ on $\mathbb{S}^2$ under the uniform spherical measure. -/
theorem sobolevInftySphereSqKernel_double :
    kernelDoubleIntegral sobolevInftySphereSqKernel
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      1 - Real.exp (-48) := by
  rw [kernelDoubleIntegral_def]
  simp_rw [sobolevInftySphereSqKernel_mean]
  exact integral_const_uniformSphereMeasure_euclid3 (1 - Real.exp (-48))

end SphericalKernels

section PeriodicSobolevKernels

/-- Periodic Sobolev kernel $K^{2r}(x, y) = 1 + (-1)^{r + 1} (2\pi)^{2r}
\mathrm{B}_{2r}(|x - y|) / (2r)!$ of smoothness order $2r$ on $[0, 1]$. -/
noncomputable def periodicSobolevKernel (r : ℕ) (x y : ℝ) : ℝ :=
  1 + (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
    (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ))

theorem periodicSobolevKernel_def (r : ℕ) (x y : ℝ) :
    periodicSobolevKernel r x y =
      1 + (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
        (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ)) := by rfl

/-- Fourier cosine series expansion of the periodic Sobolev kernel $K^{2r}(x, y)$ for $r \ge 1$
and $x, y \in [0, 1]$. -/
theorem periodicSobolevKernel_eq_tsum {r : ℕ} (hr : 1 ≤ r) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then 1 else 2 * ((k : ℝ) ^ (2 * r))⁻¹ * Real.cos (2 * Real.pi * k * (x - y)))
      (periodicSobolevKernel r x y) := by
  have hr_ne : r ≠ 0 := by omega
  have habs : |x - y| ∈ Icc (0 : ℝ) 1 := by
    refine ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hcos : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * r) * Real.cos (2 * Real.pi * n * |x - y|))
      ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / 2 / ((2 * r).factorial : ℝ) *
        bernoulliFun (2 * r) |x - y|) :=
    hasSum_one_div_nat_pow_mul_cos hr_ne habs
  have hcos2 :
      HasSum (fun n : ℕ ↦ 2 * ((n : ℝ) ^ (2 * r))⁻¹ * Real.cos (2 * Real.pi * n * (x - y)))
        ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
          (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ))) := by
    convert hcos.mul_left 2 using 1
    · funext n
      have hnn : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
      have harg : 2 * Real.pi * (n : ℝ) * |x - y| = |2 * Real.pi * (n : ℝ) * (x - y)| := by
        rw [abs_mul, abs_of_nonneg hnn]
      rw [harg, Real.cos_abs, one_div]
      ring
    · ring
  have hzero : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  rw [periodicSobolevKernel_def]
  convert hzero.add hcos2 using 1
  funext n
  by_cases hn : n = 0
  · subst hn
    have h2r : 2 * r ≠ 0 := by omega
    simp [zero_pow h2r]
  · simp [hn]

private lemma continuous_bernoulliFun (k : ℕ) : Continuous (bernoulliFun k) :=
  (contDiff_bernoulliFun (k := k)).continuous

private lemma integral_bernoulliFun_abs_sub {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, bernoulliFun (2 * r) |x - y| = 0 := by
  have hcont : Continuous (bernoulliFun (2 * r)) := continuous_bernoulliFun (2 * r)
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ bernoulliFun (2 * r) |x - y|) volume 0 x :=
    (hcont.comp (continuous_const.sub continuous_id).abs).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ bernoulliFun (2 * r) |x - y|) volume x 1 :=
    (hcont.comp (continuous_const.sub continuous_id).abs).intervalIntegrable x 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ y in (0 : ℝ)..x, bernoulliFun (2 * r) |x - y| =
      ∫ u in (0 : ℝ)..x, bernoulliFun (2 * r) u := by
    have hc : EqOn (fun y : ℝ ↦ bernoulliFun (2 * r) |x - y|)
        (fun y : ℝ ↦ bernoulliFun (2 * r) (x - y)) (uIcc 0 x) := by
      intro y hy
      rw [uIcc_of_le hx.1, mem_Icc] at hy
      dsimp only
      rw [abs_of_nonneg (by linarith)]
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_comp_sub_left (bernoulliFun (2 * r)) x]
    simp
  have hright : ∫ y in x..1, bernoulliFun (2 * r) |x - y| =
      ∫ u in x..1, bernoulliFun (2 * r) u := by
    have hc : EqOn (fun y : ℝ ↦ bernoulliFun (2 * r) |x - y|)
        (fun y : ℝ ↦ bernoulliFun (2 * r) (y - x)) (uIcc x 1) := by
      intro y hy
      rw [uIcc_of_le hx.2, mem_Icc] at hy
      dsimp only
      rw [abs_of_nonpos (by linarith), neg_sub]
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_comp_sub_right (bernoulliFun (2 * r)) x, sub_self]
    have hsub1 : ∫ u in (0 : ℝ)..(1 - x), bernoulliFun (2 * r) u =
        ∫ v in x..1, bernoulliFun (2 * r) (1 - v) := by
      have hcomp :=
        intervalIntegral.integral_comp_sub_left (bernoulliFun (2 * r)) (1 : ℝ) (a := x) (b := 1)
      simpa only [sub_self] using hcomp.symm
    rw [hsub1]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [bernoulliFun_eval_one_sub]
    have heven : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
  rw [hleft, hright, intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  exact integral_bernoulliFun_eq_zero (by omega)

/-- Closed-form kernel mean embedding $K_P^{2r}(x) = 1$ of the periodic Sobolev kernel under the
uniform probability measure on $[0, 1]$ for $r \ge 1$ and $x \in [0, 1]$. -/
theorem periodicSobolevKernel_mean_uniform {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelMeanEmbedding (periodicSobolevKernel r)
      (TauCeti.Probability.uniformMeasure 0 1) x = 1 := by
  rw [kernelMeanEmbedding_def, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul, periodicSobolevKernel_def]
  have hcont : Continuous (fun y : ℝ ↦
      (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
        (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ))) :=
    continuous_const.mul (((continuous_bernoulliFun (2 * r)).comp
      (continuous_const.sub continuous_id).abs).div_const _)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hpull :
      (∫ y in (0 : ℝ)..1, (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
        (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ))) =
        ((-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
          ∫ y in (0 : ℝ)..1, bernoulliFun (2 * r) |x - y| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [hpull, integral_bernoulliFun_abs_sub hr hx, mul_zero, add_zero]

/-- Closed-form double kernel integral $K_{PP}^{2r} = 1$ of the periodic Sobolev kernel under the
uniform probability measure on $[0, 1]$ for $r \ge 1$. -/
theorem periodicSobolevKernel_double_uniform {r : ℕ} (hr : 1 ≤ r) :
    kernelDoubleIntegral (periodicSobolevKernel r)
      (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) = 1 := by
  rw [kernelDoubleIntegral_def, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  have hc : EqOn
      (kernelMeanEmbedding (periodicSobolevKernel r) (TauCeti.Probability.uniformMeasure 0 1))
      (fun _ : ℝ ↦ (1 : ℝ)) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact periodicSobolevKernel_mean_uniform hr hx
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const]
  norm_num

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Normalized angle coordinate in $[0, 1)$ on the complex unit circle $\mathbb{S}^1$. -/
noncomputable def circleUnitCoord (z : Metric.sphere (0 : ℂ) 1) : ℝ :=
  ((AddCircle.equivIco (2 * Real.pi) 0 ((AddCircle.homeomorphCircle').symm z) : ℝ)) /
    (2 * Real.pi)

theorem circleUnitCoord_def (z : Metric.sphere (0 : ℂ) 1) :
    circleUnitCoord z =
      ((AddCircle.equivIco (2 * Real.pi) 0 ((AddCircle.homeomorphCircle').symm z) : ℝ)) /
        (2 * Real.pi) := by rfl

private lemma circleUnitCoord_mem_Icc (z : Metric.sphere (0 : ℂ) 1) :
    circleUnitCoord z ∈ Icc (0 : ℝ) 1 := by
  have hmem := (AddCircle.equivIco (2 * Real.pi) 0 ((AddCircle.homeomorphCircle').symm z)).2
  rw [mem_Ico] at hmem
  have hlt : ((AddCircle.equivIco (2 * Real.pi) 0 ((AddCircle.homeomorphCircle').symm z) : ℝ)) <
      2 * Real.pi := by
    simpa only [zero_add] using hmem.2
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [circleUnitCoord_def, mem_Icc]
  exact ⟨div_nonneg hmem.1 hpi.le, (div_le_one hpi).mpr hlt.le⟩

private lemma measurable_circleUnitCoord : Measurable circleUnitCoord := by
  have hfun : circleUnitCoord = fun z : Metric.sphere (0 : ℂ) 1 ↦
      ((AddCircle.measurableEquivIco (2 * Real.pi) 0
        ((AddCircle.homeomorphCircle').symm z) : ℝ)) / (2 * Real.pi) := by
    funext z
    rfl
  rw [hfun]
  exact ((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp
    (AddCircle.homeomorphCircle').symm.measurable).div_const (2 * Real.pi)

private lemma map_circleUnitCoord_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure ℂ).map circleUnitCoord =
      TauCeti.Probability.uniformMeasure 0 1 := by
  let h := AddCircle.homeomorphCircle'
  let g : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)
  have hg : Measurable g :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hmap :
      Measure.map ((fun t : ℝ ↦ t / (2 * Real.pi)) ∘ g ∘ h.symm)
        (Measure.map (⇑AddCircle.homeomorphCircle') AddCircle.haarAddCircle) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    have hid : (⇑h.symm ∘ ⇑AddCircle.homeomorphCircle') = id :=
      funext fun x ↦ h.symm_apply_apply x
    rw [← Measure.map_map (by fun_prop) (hg.comp h.symm.measurable),
      ← Measure.map_map hg h.symm.measurable,
      Measure.map_map h.symm.measurable h.measurable, hid, Measure.map_id,
      TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := 2 * Real.pi) 0, zero_add]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, TauCeti.Probability.uniformMeasure_apply,
      TauCeti.Probability.uniformMeasure_apply, sub_zero, sub_zero]
    have hpre : ((fun t : ℝ ↦ t / (2 * Real.pi)) ⁻¹' s) ∩ Ioc 0 (2 * Real.pi) =
        ((fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t) ⁻¹' (s ∩ Ioc 0 1)) := by
      ext t
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, div_eq_inv_mul]
      constructor
      · rintro ⟨ht1, ht2, ht3⟩
        refine ⟨ht1, mul_pos (inv_pos.mpr hpi) ht2, ?_⟩
        rwa [inv_mul_le_iff₀ hpi, mul_one]
      · rintro ⟨ht1, ht2, ht3⟩
        refine ⟨ht1, (mul_pos_iff_of_pos_left (inv_pos.mpr hpi)).mp ht2, ?_⟩
        rwa [inv_mul_le_iff₀ hpi, mul_one] at ht3
    rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne'),
      inv_inv, abs_of_pos Real.two_pi_pos, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_one, inv_one, one_mul]
  rw [← TauCeti.Probability.map_homeomorphCircle'_haarAddCircle]
  exact hmap

/-- Periodic Sobolev kernel $K^{2r}$ of order $2r$ pulled back to the unit circle
$\mathbb{S}^1 \subset \mathbb{C}$. -/
noncomputable def periodicSobolevCircleKernel (r : ℕ) (z w : Metric.sphere (0 : ℂ) 1) : ℝ :=
  periodicSobolevKernel r (circleUnitCoord z) (circleUnitCoord w)

theorem periodicSobolevCircleKernel_def (r : ℕ) (z w : Metric.sphere (0 : ℂ) 1) :
    periodicSobolevCircleKernel r z w =
      periodicSobolevKernel r (circleUnitCoord z) (circleUnitCoord w) := by rfl

/-- Closed-form kernel mean embedding $K_P^{2r}(z) = 1$ of the periodic Sobolev kernel on the
unit circle $\mathbb{S}^1$ under the uniform spherical measure. -/
theorem periodicSobolevCircleKernel_mean {r : ℕ} (hr : 1 ≤ r) (z : Metric.sphere (0 : ℂ) 1) :
    kernelMeanEmbedding (periodicSobolevCircleKernel r)
      (TauCeti.Probability.uniformSphereMeasure ℂ) z = 1 := by
  rw [kernelMeanEmbedding_def]
  simp_rw [periodicSobolevCircleKernel_def]
  have hcont : Continuous (periodicSobolevKernel r (circleUnitCoord z)) := by
    have hfun : periodicSobolevKernel r (circleUnitCoord z) = fun y : ℝ ↦
        1 + (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
          (bernoulliFun (2 * r) |circleUnitCoord z - y| / ((2 * r).factorial : ℝ)) := by
      funext y
      exact periodicSobolevKernel_def r (circleUnitCoord z) y
    rw [hfun]
    exact continuous_const.add (continuous_const.mul
      (((continuous_bernoulliFun (2 * r)).comp
        (continuous_const.sub continuous_id).abs).div_const _))
  rw [← integral_map measurable_circleUnitCoord.aemeasurable hcont.aestronglyMeasurable,
    map_circleUnitCoord_uniformSphereMeasure]
  exact periodicSobolevKernel_mean_uniform hr (circleUnitCoord_mem_Icc z)

/-- Closed-form double kernel integral $K_{PP}^{2r} = 1$ of the periodic Sobolev kernel on the
unit circle $\mathbb{S}^1$ under the uniform spherical measure. -/
theorem periodicSobolevCircleKernel_double {r : ℕ} (hr : 1 ≤ r) :
    kernelDoubleIntegral (periodicSobolevCircleKernel r)
      (TauCeti.Probability.uniformSphereMeasure ℂ)
      (TauCeti.Probability.uniformSphereMeasure ℂ) = 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure ℂ) :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  rw [kernelDoubleIntegral_def]
  simp_rw [periodicSobolevCircleKernel_mean hr]
  simp

end PeriodicSobolevKernels

section PeriodicGeneralizations

/-- General stationary cosine-series kernel
$K(x, y) = 1 + 2 \sum_{k=1}^\infty a_k \cos(2\pi k (x - y))$ on $\mathbb{R}$. -/
noncomputable def generalCosineKernel (a : ℕ → ℝ) (x y : ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x - y))

theorem generalCosineKernel_def (a : ℕ → ℝ) (x y : ℝ) :
    generalCosineKernel a x y =
      1 + 2 * ∑' k : ℕ, a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x - y)) := by
  rfl

private lemma integral_cos_two_pi_nat_mul_sub (k : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x - y)) = 0 := by
  let c : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    positivity
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.sin (c * (x - t)) / c) (Real.cos (c * (x - y))) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (x - t)) (-c) y := by
      simpa using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul c
    have hsin := (hlin.sin).neg.div_const c
    convert hsin using 1
    field_simp [hc]
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.cos (c * (x - y))) volume 0 1 :=
    (by fun_prop : Continuous (fun y : ℝ ↦ Real.cos (c * (x - y)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hperiod : Real.sin (c * (x - 1)) = Real.sin (c * (x - 0)) := by
    have heq : c * (x - 1) = c * (x - 0) - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [c]
      ring
    rw [heq]
    exact Real.sin_periodic.sub_nat_mul_eq (k + 1)
  rw [hperiod, sub_self]

/-- Closed-form kernel mean embedding $K_P(x) = 1$ of `generalCosineKernel` under the uniform
probability measure on $[0, 1]$ for any summable coefficient sequence `a : ℕ → ℝ`. -/
theorem generalCosineKernel_mean_uniform {a : ℕ → ℝ} (ha : Summable a) (x : ℝ) :
    kernelMeanEmbedding (generalCosineKernel a)
      (TauCeti.Probability.uniformMeasure 0 1) x = 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [kernelMeanEmbedding_def]
  simp_rw [generalCosineKernel_def]
  let f : ℕ → ℝ → ℝ :=
    fun k y ↦ a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x - y))
  have ha_shift : Summable (fun k : ℕ ↦ |a (k + 1)|) :=
    (summable_abs_iff.mpr ha).comp_injective (add_left_injective 1)
  have hbound : ∀ k y, ‖f k y‖ ≤ |a (k + 1)| := by
    intro k y
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hint_f : ∀ k, Integrable (f k) (TauCeti.Probability.uniformMeasure 0 1) := by
    intro k
    refine Integrable.of_bound ?_ |a (k + 1)| (Filter.Eventually.of_forall (hbound k))
    exact (by fun_prop : Continuous (f k)).aestronglyMeasurable
  have hint_norm_sum :
      Summable (fun k : ℕ ↦ ∫ y, ‖f k y‖ ∂TauCeti.Probability.uniformMeasure 0 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ha_shift
    calc
      ∫ y, ‖f k y‖ ∂TauCeti.Probability.uniformMeasure 0 1 ≤
          ∫ _, |a (k + 1)| ∂TauCeti.Probability.uniformMeasure 0 1 :=
        integral_mono (hint_f k).norm (integrable_const _) (hbound k)
      _ = |a (k + 1)| := by simp
  have hcont_sum : Continuous (fun y ↦ ∑' k : ℕ, f k y) :=
    continuous_tsum (fun k ↦ by dsimp only [f]; fun_prop) ha_shift hbound
  have hint_sum :
      Integrable (fun y ↦ ∑' k : ℕ, f k y) (TauCeti.Probability.uniformMeasure 0 1) := by
    refine Integrable.of_bound hcont_sum.aestronglyMeasurable (∑' k : ℕ, |a (k + 1)|)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hf_sum : Summable (fun k : ℕ ↦ f k y) :=
      Summable.of_norm_bounded ha_shift (fun k ↦ hbound k y)
    exact (norm_tsum_le_tsum_norm hf_sum.norm).trans
      (Summable.tsum_le_tsum (fun k ↦ hbound k y) hf_sum.norm ha_shift)
  rw [integral_add (integrable_const 1) (hint_sum.const_mul 2), integral_const,
    integral_const_mul, ← integral_tsum_of_summable_integral_norm hint_f hint_norm_sum]
  have hzero_term : ∀ k : ℕ, ∫ y, f k y ∂TauCeti.Probability.uniformMeasure 0 1 = 0 := by
    intro k
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_nat_mul_sub]
    simp
  simp [hzero_term]

/-- Closed-form double kernel integral $K_{PP} = 1$ of `generalCosineKernel` under the uniform
probability measure on $[0, 1]$ for any summable coefficient sequence `a : ℕ → ℝ`. -/
theorem generalCosineKernel_double_uniform {a : ℕ → ℝ} (ha : Summable a) :
    kernelDoubleIntegral (generalCosineKernel a)
      (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) = 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [kernelDoubleIntegral_def]
  simp_rw [generalCosineKernel_mean_uniform ha]
  simp

/-- Adding any zero-mean perturbation $R(x, \cdot)$ with $\int_0^1 R(x, y) \, \mathrm{d}y = 0$
preserves the unit kernel mean embedding $K_P(x) = 1$ on $[0, 1]$. -/
theorem zeroMeanPerturbedKernel_mean_uniform {K R : ℝ → ℝ → ℝ} {x : ℝ}
    (hK_int : IntervalIntegrable (K x) volume 0 1)
    (hR_int : IntervalIntegrable (R x) volume 0 1)
    (hK : kernelMeanEmbedding K (TauCeti.Probability.uniformMeasure 0 1) x = 1)
    (hR : ∫ y in (0 : ℝ)..1, R x y = 0) :
    kernelMeanEmbedding (fun u v ↦ K u v + R u v)
      (TauCeti.Probability.uniformMeasure 0 1) x = 1 := by
  rw [kernelMeanEmbedding_def, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  rw [intervalIntegral.integral_add hK_int hR_int, hR, add_zero]
  have hK' : ∫ y in (0 : ℝ)..1, K x y = 1 := by
    have h0 := hK
    rw [kernelMeanEmbedding_def, TauCeti.Probability.integral_uniformMeasure zero_le_one] at h0
    simpa only [sub_zero, inv_one, one_smul] using h0
  exact hK'

/-- Bernoulli-shifted periodic Sobolev kernel of order $2r$ ($r \in \mathbb{N}$), obtained by
replacing the constant $1$ in `periodicSobolevKernel` with
$\sum_{\tau = 0}^r \mathrm{B}_\tau(x) \mathrm{B}_\tau(y) / (\tau!)^2$. -/
noncomputable def bernoulliShiftPeriodicSobolevKernel (r : ℕ) (x y : ℝ) : ℝ :=
  (∑ τ ∈ Finset.range (r + 1),
    bernoulliFun τ x * bernoulliFun τ y / ((τ.factorial : ℝ) ^ 2)) +
    (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
      (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ))

theorem bernoulliShiftPeriodicSobolevKernel_def (r : ℕ) (x y : ℝ) :
    bernoulliShiftPeriodicSobolevKernel r x y =
      (∑ τ ∈ Finset.range (r + 1),
        bernoulliFun τ x * bernoulliFun τ y / ((τ.factorial : ℝ) ^ 2)) +
        (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
          (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ)) := by rfl

private lemma bernoulliShiftPeriodicSobolevKernel_eq_add (r : ℕ) (x y : ℝ) :
    bernoulliShiftPeriodicSobolevKernel r x y =
      periodicSobolevKernel r x y +
        ∑ τ ∈ Finset.range r,
          bernoulliFun (τ + 1) x * bernoulliFun (τ + 1) y / (((τ + 1).factorial : ℝ) ^ 2) := by
  rw [bernoulliShiftPeriodicSobolevKernel_def, periodicSobolevKernel_def, Finset.sum_range_succ']
  simp only [bernoulliFun_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_pow, div_one]
  ring

private lemma intervalIntegral_finset_sum_bernoulli (r : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1,
      (∑ τ ∈ Finset.range r,
        bernoulliFun (τ + 1) x * bernoulliFun (τ + 1) y / (((τ + 1).factorial : ℝ) ^ 2)) = 0 := by
  induction r with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    have hcont1 : Continuous (fun y : ℝ ↦
        ∑ τ ∈ Finset.range m,
          bernoulliFun (τ + 1) x * bernoulliFun (τ + 1) y / (((τ + 1).factorial : ℝ) ^ 2)) := by
      clear ih
      induction m with
      | zero => simpa using continuous_const
      | succ k ihk =>
        simp_rw [Finset.sum_range_succ]
        exact ihk.add
          ((continuous_const.mul (continuous_bernoulliFun (k + 1))).div_const _)
    have hcont2 : Continuous (fun y : ℝ ↦
        bernoulliFun (m + 1) x * bernoulliFun (m + 1) y / (((m + 1).factorial : ℝ) ^ 2)) :=
      (continuous_const.mul (continuous_bernoulliFun (m + 1))).div_const _
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1), ih, zero_add]
    have hpull :
        (∫ y in (0 : ℝ)..1,
          bernoulliFun (m + 1) x * bernoulliFun (m + 1) y / (((m + 1).factorial : ℝ) ^ 2)) =
          (bernoulliFun (m + 1) x / (((m + 1).factorial : ℝ) ^ 2)) *
            ∫ y in (0 : ℝ)..1, bernoulliFun (m + 1) y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [hpull, integral_bernoulliFun_eq_zero (Nat.succ_ne_zero m), mul_zero]

/-- Closed-form kernel mean embedding $K_P(x) = 1$ of `bernoulliShiftPeriodicSobolevKernel` under
the uniform probability measure on $[0, 1]$ for $r \ge 1$ and $x \in [0, 1]$. -/
theorem bernoulliShiftPeriodicSobolevKernel_mean_uniform {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    kernelMeanEmbedding (bernoulliShiftPeriodicSobolevKernel r)
      (TauCeti.Probability.uniformMeasure 0 1) x = 1 := by
  have heq : bernoulliShiftPeriodicSobolevKernel r =
      fun u v ↦ periodicSobolevKernel r u v +
        ∑ τ ∈ Finset.range r,
          bernoulliFun (τ + 1) u * bernoulliFun (τ + 1) v / (((τ + 1).factorial : ℝ) ^ 2) := by
    funext u v
    exact bernoulliShiftPeriodicSobolevKernel_eq_add r u v
  rw [heq]
  have hK_cont : Continuous (periodicSobolevKernel r x) := by
    have hfun : periodicSobolevKernel r x = fun y : ℝ ↦
        1 + (-1 : ℝ) ^ (r + 1) * (2 * Real.pi) ^ (2 * r) *
          (bernoulliFun (2 * r) |x - y| / ((2 * r).factorial : ℝ)) := by
      funext y
      exact periodicSobolevKernel_def r x y
    rw [hfun]
    exact continuous_const.add (continuous_const.mul
      (((continuous_bernoulliFun (2 * r)).comp
        (continuous_const.sub continuous_id).abs).div_const _))
  have hR_cont : Continuous (fun y : ℝ ↦
      ∑ τ ∈ Finset.range r,
        bernoulliFun (τ + 1) x * bernoulliFun (τ + 1) y / (((τ + 1).factorial : ℝ) ^ 2)) := by
    clear hr heq hK_cont
    induction r with
    | zero => simpa using continuous_const
    | succ k ihk =>
      simp_rw [Finset.sum_range_succ]
      exact ihk.add ((continuous_const.mul (continuous_bernoulliFun (k + 1))).div_const _)
  exact zeroMeanPerturbedKernel_mean_uniform (hK_cont.intervalIntegrable 0 1)
    (hR_cont.intervalIntegrable 0 1) (periodicSobolevKernel_mean_uniform hr hx)
    (intervalIntegral_finset_sum_bernoulli r x)

/-- Closed-form double kernel integral $K_{PP} = 1$ of `bernoulliShiftPeriodicSobolevKernel`
under the uniform probability measure on $[0, 1]$ for $r \ge 1$. -/
theorem bernoulliShiftPeriodicSobolevKernel_double_uniform {r : ℕ} (hr : 1 ≤ r) :
    kernelDoubleIntegral (bernoulliShiftPeriodicSobolevKernel r)
      (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) = 1 := by
  rw [kernelDoubleIntegral_def, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  have hc : EqOn
      (kernelMeanEmbedding (bernoulliShiftPeriodicSobolevKernel r)
        (TauCeti.Probability.uniformMeasure 0 1))
      (fun _ : ℝ ↦ (1 : ℝ)) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact bernoulliShiftPeriodicSobolevKernel_mean_uniform hr hx
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const]
  norm_num

end PeriodicGeneralizations

end

end Papers.arxiv_2504_18830
