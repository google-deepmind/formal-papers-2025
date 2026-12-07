module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v2),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16864.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Posterior Regularity, Implicit Differentiation, and Monotonicity of the Conditional Median

This module formalizes Section 2.1 (Lemma 1 and Eqs. (2)–(5)) of Barnes and Dytso,
*Functional uniqueness and stability of Gaussian priors in optimal $L^1$ estimation*
(`arXiv:2511.16864v2`), under standard Lean axioms.

## Main declarations

1. **Kernel & Gaussian Priors**: `gaussianChannelKernel_{symm,pos,nonneg,le_one}`, regularity,
   and `isPriorDensity_{gaussianPDFReal,centeredGaussian}`.
2. **Posterior Measure & Quantile Bridge**: `posteriorMeasure`, `cdf_posteriorMeasure_eq_condCdf`,
   `condQuantile_eq_quantile_posteriorMeasure`, `condCdf_condQuantile` (Eq. (2)),
   `condCdf_condMedian`, Galois `≤`/`<` equivalences, and `strictMono_condCdf{_of_ae_pos}`.
3. **Moments & Implicit Differentiation (Eqs. (3)–(5))**: `integrable_mul_posteriorDensity`,
   `continuous_posteriorNorm`, `hasDerivAt_condCdf` (Eq. (4)), `posteriorCovIndicatorIic_nonpos`,
   `continuousAt_condQuantile*`, `hasDerivAt_condQuantile`, `deriv_condQuantile_eq`,
   `implicit_deriv_condQuantile_{eq,nonneg}`.
4. **Monotonicity & Galois Inversion (Lemma 1)**: `antitone_condCdf`, `monotone_cond*`,
   `deriv_condQuantile_nonneg`, `strictAnti_condCdf_of_mem_Ioo`, `strictMono_cond*`,
   `continuous_condCdf_left`, `continuousWithinAt_Iic_cond*`, `tendsto_condMedian*`,
   `condMedianInv_condMedian`, `condMedian_condMedianInv*`, `condMedian_le_iff_le_condMedianInv*`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_16864

/-! ### 1. Basic Kernel & Gaussian Prior Lemmas -/

/-- The Gaussian channel kernel is symmetric in `x` and `y`. -/
theorem gaussianChannelKernel_symm (x y : ℝ) :
    gaussianChannelKernel x y = gaussianChannelKernel y x := by
  simp only [gaussianChannelKernel_apply, neg_div]; congr 2; ring

/-- The Gaussian channel kernel is strictly positive everywhere. -/
theorem gaussianChannelKernel_pos (x y : ℝ) :
    0 < gaussianChannelKernel x y := by rw [gaussianChannelKernel_apply]; exact Real.exp_pos _

/-- The Gaussian channel kernel is nonnegative everywhere. -/
theorem gaussianChannelKernel_nonneg (x y : ℝ) : 0 ≤ gaussianChannelKernel x y :=
  (gaussianChannelKernel_pos x y).le

/-- The Gaussian channel kernel is bounded above by `1`. -/
theorem gaussianChannelKernel_le_one (x y : ℝ) : gaussianChannelKernel x y ≤ 1 := by
  rw [gaussianChannelKernel_apply, Real.exp_le_one_iff]; linarith [sq_nonneg (x - y)]

/-- Continuity of `x ↦ gaussianChannelKernel x y`. -/
@[fun_prop] theorem continuous_gaussianChannelKernel_left (y : ℝ) :
    Continuous (fun x ↦ gaussianChannelKernel x y) := by
  simp only [gaussianChannelKernel_def]; fun_prop

/-- Continuity of `y ↦ gaussianChannelKernel x y`. -/
@[fun_prop] theorem continuous_gaussianChannelKernel_right (x : ℝ) :
    Continuous (fun y ↦ gaussianChannelKernel x y) := by
  simp only [gaussianChannelKernel_def]; fun_prop

/-- Measurability of `x ↦ gaussianChannelKernel x y`. -/
@[fun_prop] theorem measurable_gaussianChannelKernel_left (y : ℝ) :
    Measurable (fun x ↦ gaussianChannelKernel x y) :=
  (continuous_gaussianChannelKernel_left y).measurable

/-- Every Gaussian PDF `ProbabilityTheory.gaussianPDFReal μ v` with `v ≠ 0` is a prior density. -/
theorem isPriorDensity_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsPriorDensity (ProbabilityTheory.gaussianPDFReal μ v) where
  measurable := ProbabilityTheory.measurable_gaussianPDFReal μ v
  nonneg := ProbabilityTheory.gaussianPDFReal_nonneg μ v
  integrable := ProbabilityTheory.integrable_gaussianPDFReal μ v
  integral_eq_one := ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv

/-- Every centered Gaussian density with `σ ≠ 0` satisfies `IsPriorDensity`. -/
theorem isPriorDensity_centeredGaussian {σ : ℝ} (hσ : σ ≠ 0) :
    IsPriorDensity (fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [show (fun x : ℝ ↦
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2 / (2 * σ ^ 2)))) =
      ProbabilityTheory.gaussianPDFReal 0 v from funext fun x ↦ by
    simp [ProbabilityTheory.gaussianPDFReal, v, neg_div]; rfl]
  exact isPriorDensity_gaussianPDFReal 0 fun h ↦ hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))

/-! ### 2. Posterior Regularity, Measure Bridge, and Conditional CDF Properties -/

section PosteriorProperties

variable {f : ℝ → ℝ}

/-- For any integrable function `f`, `u ↦ f u * gaussianChannelKernel u y` is integrable. -/
theorem integrable_mul_gaussianChannelKernel_of_integrable (hf : Integrable f volume) (y : ℝ) :
    Integrable (fun u ↦ f u * gaussianChannelKernel u y) volume :=
  hf.mono (hf.aestronglyMeasurable.mul
    (measurable_gaussianChannelKernel_left y).aestronglyMeasurable) (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianChannelKernel_pos u y)]
      exact mul_le_of_le_one_right (abs_nonneg (f u)) (gaussianChannelKernel_le_one u y))

/-- For any prior density `f`, `u ↦ f u * gaussianChannelKernel u y` is Lebesgue-integrable. -/
theorem integrable_mul_gaussianChannelKernel [IsPriorDensity f] (y : ℝ) :
    Integrable (fun u ↦ f u * gaussianChannelKernel u y) volume :=
  integrable_mul_gaussianChannelKernel_of_integrable IsPriorDensity.integrable y

/-- For any prior density `f` and observation `y`, `0 < posteriorNorm f y`. -/
theorem posteriorNorm_pos [IsPriorDensity f] (y : ℝ) : 0 < posteriorNorm f y := by
  rw [posteriorNorm_apply]
  have hnn : ∀ x, 0 ≤ f x * gaussianChannelKernel x y :=
    fun x ↦ mul_nonneg (IsPriorDensity.nonneg x) (gaussianChannelKernel_nonneg x y)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun hzero ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_
  have hfae := ((integral_eq_zero_iff_of_nonneg hnn (integrable_mul_gaussianChannelKernel y)).mp
    hzero.symm).mono fun x hx ↦
    (mul_eq_zero.mp hx).resolve_right (gaussianChannelKernel_pos x y).ne'
  rw [← IsPriorDensity.integral_eq_one (f := f), integral_congr_ae hfae]; simp

/-- The posterior density is pointwise nonnegative. -/
theorem posteriorDensity_nonneg [IsPriorDensity f] (y x : ℝ) : 0 ≤ posteriorDensity f y x := by
  rw [posteriorDensity_apply]
  exact div_nonneg (mul_nonneg (IsPriorDensity.nonneg x) (gaussianChannelKernel_nonneg x y))
    (posteriorNorm_pos (f := f) y).le

/-- The posterior density is Borel-measurable. -/
@[fun_prop] theorem measurable_posteriorDensity [IsPriorDensity f] (y : ℝ) :
    Measurable (posteriorDensity f y) := by
  simp only [posteriorDensity_def]
  exact (IsPriorDensity.measurable.mul (measurable_gaussianChannelKernel_left y)).div_const _

/-- The posterior density is Lebesgue-integrable. -/
theorem integrable_posteriorDensity [IsPriorDensity f] (y : ℝ) :
    Integrable (posteriorDensity f y) volume := by
  simp only [posteriorDensity_def]
  exact (integrable_mul_gaussianChannelKernel (f := f) y).div_const _

/-- The posterior density integrates to `1` over `ℝ`. -/
@[grind =] theorem integral_posteriorDensity_eq_one [IsPriorDensity f] (y : ℝ) :
    ∫ x : ℝ, posteriorDensity f y x = 1 := by
  simp only [posteriorDensity_apply]
  rw [integral_div, ← posteriorNorm_apply, div_self (posteriorNorm_pos (f := f) y).ne']

/-- Posterior probability measure `μ_{X | Y = y}` with Lebesgue density `posteriorDensity f y`. -/
noncomputable def posteriorMeasure (f : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (posteriorDensity f y x))

/-- Function-level unfolding of `posteriorMeasure`. -/
theorem posteriorMeasure_def (f : ℝ → ℝ) : posteriorMeasure f =
    fun y ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (posteriorDensity f y x)) := by rfl

/-- Pointwise evaluation of `posteriorMeasure`. -/
@[simp, grind =] theorem posteriorMeasure_apply (f : ℝ → ℝ) (y : ℝ) : posteriorMeasure f y =
    volume.withDensity (fun x ↦ ENNReal.ofReal (posteriorDensity f y x)) := by rfl

/-- `posteriorMeasure f y` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_posteriorMeasure [IsPriorDensity f] (y : ℝ) :
    IsProbabilityMeasure (posteriorMeasure f y) := by
  rw [isProbabilityMeasure_iff, posteriorMeasure_apply, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_posteriorDensity y)
      (Eventually.of_forall (posteriorDensity_nonneg y)),
    integral_posteriorDensity_eq_one, ENNReal.ofReal_one]

/-- `posteriorMeasure f y` has no atoms, as it is absolutely continuous wrt Lebesgue measure. -/
instance nullSingletonClass_posteriorMeasure (f : ℝ → ℝ) (y : ℝ) :
    NullSingletonClass (posteriorMeasure f y) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- The Mathlib `cdf` of `posteriorMeasure f y` agrees pointwise with `condCdf f y`. -/
theorem cdf_posteriorMeasure_eq_condCdf [IsPriorDensity f] (y x : ℝ) :
    cdf (posteriorMeasure f y) x = condCdf f y x := by
  rw [cdf_eq_real, posteriorMeasure_apply, withDensity_real_apply_eq_integral
    (measurable_posteriorDensity y).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top)
    measurableSet_Iic.nullMeasurableSet, condCdf_apply]
  exact setIntegral_congr_fun measurableSet_Iic fun u _ ↦
    ENNReal.toReal_ofReal (posteriorDensity_nonneg y u)

private lemma condCdf_eq_cdf_posteriorMeasure [IsPriorDensity f] (y : ℝ) :
    condCdf f y = cdf (posteriorMeasure f y) :=
  funext fun x ↦ (cdf_posteriorMeasure_eq_condCdf y x).symm

/-- Rewriting `condCdf f y x` as the integral of the indicator of `(-∞, x]`. -/
theorem condCdf_eq_integral_indicator (f : ℝ → ℝ) (y x : ℝ) :
    condCdf f y x = ∫ u : ℝ, (Set.Iic x).indicator (posteriorDensity f y) u := by
  rw [condCdf_apply, ← integral_indicator measurableSet_Iic]

/-- The conditional CDF is nonnegative everywhere. -/
theorem condCdf_nonneg [IsPriorDensity f] (y x : ℝ) : 0 ≤ condCdf f y x := by
  rw [← cdf_posteriorMeasure_eq_condCdf]; exact cdf_nonneg _ x

/-- The conditional CDF is bounded above by `1` everywhere. -/
theorem condCdf_le_one [IsPriorDensity f] (y x : ℝ) : condCdf f y x ≤ 1 := by
  rw [← cdf_posteriorMeasure_eq_condCdf]; exact cdf_le_one _ x

/-- The conditional CDF `x ↦ condCdf f y x` is monotone non-decreasing. -/
theorem monotone_condCdf [IsPriorDensity f] (y : ℝ) : Monotone (condCdf f y) := by
  rw [condCdf_eq_cdf_posteriorMeasure]; exact monotone_cdf _

/-- The conditional CDF `x ↦ condCdf f y x` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_condCdf [IsPriorDensity f] (y : ℝ) : Continuous (condCdf f y) := by
  rw [condCdf_eq_cdf_posteriorMeasure]
  exact Measure.continuous_cdf_of_noAtoms (posteriorMeasure f y)

/-- As `x → -∞`, `condCdf f y x → 0`. -/
theorem tendsto_condCdf_atBot [IsPriorDensity f] (y : ℝ) :
    Filter.Tendsto (condCdf f y) Filter.atBot (nhds 0) := by
  rw [condCdf_eq_cdf_posteriorMeasure]; exact tendsto_cdf_atBot _

/-- As `x → +∞`, `condCdf f y x → 1`. -/
theorem tendsto_condCdf_atTop [IsPriorDensity f] (y : ℝ) :
    Filter.Tendsto (condCdf f y) Filter.atTop (nhds 1) := by
  rw [condCdf_eq_cdf_posteriorMeasure]; exact tendsto_cdf_atTop _

/-- `condQuantile f p y` coincides with `(posteriorMeasure f y).quantile p`. -/
theorem condQuantile_eq_quantile_posteriorMeasure [IsPriorDensity f] (p y : ℝ) :
    condQuantile f p y = (posteriorMeasure f y).quantile p := by
  rw [condQuantile_apply, Measure.quantile_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, cdf_posteriorMeasure_eq_condCdf (f := f)]

/-- Right-inverse quantile identity (Eq. (2)): `condCdf f y (condQuantile f p y) = p`. -/
@[grind =] theorem condCdf_condQuantile [IsPriorDensity f] (y : ℝ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : condCdf f y (condQuantile f p y) = p := by
  rw [condQuantile_eq_quantile_posteriorMeasure, ← cdf_posteriorMeasure_eq_condCdf]
  exact Measure.cdf_quantile_of_noAtoms (posteriorMeasure f y) hp.1 hp.2

/-- Conditional CDF evaluated at the conditional median equals `1 / 2`. -/
@[grind =] theorem condCdf_condMedian [IsPriorDensity f] (y : ℝ) :
    condCdf f y (condMedian f y) = 1 / 2 := by
  rw [condMedian_apply]; exact condCdf_condQuantile y ⟨by norm_num, by norm_num⟩

/-- Galois characterization of `condQuantile`: `condQuantile f p y ≤ x ↔ p ≤ condCdf f y x`. -/
theorem condQuantile_le_iff [IsPriorDensity f] (y x : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    condQuantile f p y ≤ x ↔ p ≤ condCdf f y x := by
  rw [condQuantile_eq_quantile_posteriorMeasure, ← cdf_posteriorMeasure_eq_condCdf]
  exact Measure.quantile_le_iff (posteriorMeasure f y) hp.1 hp.2

/-- Strict Galois characterization: `x < condQuantile f p y ↔ condCdf f y x < p`. -/
theorem lt_condQuantile_iff [IsPriorDensity f] (y x : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    x < condQuantile f p y ↔ condCdf f y x < p := by
  rw [condQuantile_eq_quantile_posteriorMeasure, ← cdf_posteriorMeasure_eq_condCdf]
  exact Measure.lt_quantile_iff (posteriorMeasure f y) hp.1 hp.2

/-- Galois characterization of `condMedian`: `condMedian f y ≤ x ↔ 1 / 2 ≤ condCdf f y x`. -/
theorem condMedian_le_iff [IsPriorDensity f] (y x : ℝ) :
    condMedian f y ≤ x ↔ 1 / 2 ≤ condCdf f y x := by
  rw [condMedian_apply]; exact condQuantile_le_iff y x ⟨by norm_num, by norm_num⟩

/-- Strict Galois characterization of `condMedian`: `x < condMedian f y ↔ condCdf f y x < 1 / 2`. -/
theorem lt_condMedian_iff [IsPriorDensity f] (y x : ℝ) :
    x < condMedian f y ↔ condCdf f y x < 1 / 2 := by
  rw [condMedian_apply]; exact lt_condQuantile_iff y x ⟨by norm_num, by norm_num⟩

/-- When `f` is strictly positive everywhere, `posteriorDensity f y` is strictly positive. -/
theorem posteriorDensity_pos [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x) (y x : ℝ) :
    0 < posteriorDensity f y x := by
  rw [posteriorDensity_apply]
  exact div_pos (mul_pos (hf_pos x) (gaussianChannelKernel_pos x y)) (posteriorNorm_pos (f := f) y)

private lemma setIntegral_pos_of_ae_pos {s : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet s)
    (hvol : volume s ≠ 0) (hg_int : IntegrableOn g s) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_pos : ∀ᵐ u ∂volume.restrict s, 0 < g u) : 0 < ∫ u in s, g u := by
  refine lt_of_le_of_ne (setIntegral_nonneg hs fun u _ ↦ hg_nn u) fun hzero ↦ hvol ?_
  have hae := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hzero.symm
  simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
    ae_iff.mp ((hae.and hg_pos).mono fun _ h ↦ h.2.ne' h.1)

private lemma condCdf_lt_condCdf_of_ae_pos_Ioc [IsPriorDensity f] {y a b : ℝ} (hab : a < b)
    (hpos : ∀ᵐ u ∂volume.restrict (Set.Ioc a b), 0 < f u) : condCdf f y a < condCdf f y b := by
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
  rw [condCdf_apply, condCdf_apply, ← Iic_union_Ioc_eq_Iic hab.le, setIntegral_union hdisj
    measurableSet_Ioc (integrable_posteriorDensity y).integrableOn
    (integrable_posteriorDensity y).integrableOn]
  have hgt : 0 < ∫ u in Set.Ioc a b, posteriorDensity f y u :=
    setIntegral_pos_of_ae_pos measurableSet_Ioc
      (by rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]; linarith)
      (integrable_posteriorDensity y).integrableOn (posteriorDensity_nonneg y)
      (hpos.mono fun u hfu ↦ by
        rw [posteriorDensity_apply]
        exact div_pos (mul_pos hfu (gaussianChannelKernel_pos u y)) (posteriorNorm_pos (f := f) y))
  linarith

/-- When `f` is a.e. strictly positive, `x ↦ condCdf f y x` is strictly increasing. -/
theorem strictMono_condCdf_of_ae_pos [IsPriorDensity f] (hf_pos : ∀ᵐ x ∂volume, 0 < f x)
    (y : ℝ) : StrictMono (condCdf f y) :=
  fun _ _ hlt ↦ condCdf_lt_condCdf_of_ae_pos_Ioc hlt (ae_restrict_of_ae hf_pos)

/-- When `f` is strictly positive everywhere, `x ↦ condCdf f y x` is strictly increasing. -/
theorem strictMono_condCdf [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x) (y : ℝ) :
    StrictMono (condCdf f y) := strictMono_condCdf_of_ae_pos (Eventually.of_forall hf_pos) y

/-- Equivalence `condCdf f y m = p ↔ condQuantile f p y = m` for a.e. `0 < f`, `p ∈ (0, 1)`. -/
theorem condCdf_eq_iff_condQuantile_eq_of_ae_pos [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (y m : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    condCdf f y m = p ↔ condQuantile f p y = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h]; exact condCdf_condQuantile y hp⟩
  rw [condQuantile_eq_quantile_posteriorMeasure, ← h, ← cdf_posteriorMeasure_eq_condCdf]
  exact Measure.quantile_cdf (posteriorMeasure f y) (fun _ _ _ _ hx ↦ by
    rw [cdf_posteriorMeasure_eq_condCdf, cdf_posteriorMeasure_eq_condCdf]
    exact strictMono_condCdf_of_ae_pos hf_pos y hx)
    (by simpa only [cdf_posteriorMeasure_eq_condCdf, h] using hp)

/-- Equivalence `condCdf f y m = p ↔ condQuantile f p y = m` for `0 < f` and `p ∈ (0, 1)`. -/
theorem condCdf_eq_iff_condQuantile_eq [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x)
    (y m : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    condCdf f y m = p ↔ condQuantile f p y = m :=
  condCdf_eq_iff_condQuantile_eq_of_ae_pos (Eventually.of_forall hf_pos) y m hp

/-- Under an a.e. strictly positive prior density, `condCdf f y m = 1 / 2 ↔ condMedian f y = m`. -/
theorem condCdf_eq_half_iff_condMedian_eq_of_ae_pos [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (y m : ℝ) : condCdf f y m = 1 / 2 ↔ condMedian f y = m := by
  rw [condMedian_apply]
  exact condCdf_eq_iff_condQuantile_eq_of_ae_pos hf_pos y m ⟨by norm_num, by norm_num⟩

/-- Under a strictly positive prior density, `condCdf f y m = 1 / 2 ↔ condMedian f y = m`. -/
theorem condCdf_eq_half_iff_condMedian_eq [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x)
    (y m : ℝ) : condCdf f y m = 1 / 2 ↔ condMedian f y = m :=
  condCdf_eq_half_iff_condMedian_eq_of_ae_pos (Eventually.of_forall hf_pos) y m

end PosteriorProperties

/-! ### 3. Genuine Posterior Moments & Implicit Differentiation (Eqs. (3)–(5)) -/

section Differentiation

variable {f : ℝ → ℝ}

private lemma norm_sub_mul_kernel_le [IsPriorDensity f] (y u : ℝ) :
    ‖(u - y) * f u * gaussianChannelKernel u y‖ ≤ f u := by
  have hle : |u - y| ≤ Real.exp ((u - y) ^ 2 / 2) := by
    have : |u - y| ≤ (u - y) ^ 2 / 2 + 1 := by nlinarith [sq_abs (u - y), sq_nonneg (|u - y| - 1)]
    linarith [Real.add_one_le_exp ((u - y) ^ 2 / 2)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (IsPriorDensity.nonneg u),
    abs_of_pos (gaussianChannelKernel_pos u y), gaussianChannelKernel_apply,
    show |u - y| * f u * Real.exp (-(u - y) ^ 2 / 2) =
      f u * (|u - y| * Real.exp (-(u - y) ^ 2 / 2)) by ring]
  exact mul_le_of_le_one_right (IsPriorDensity.nonneg u)
    ((mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq (by
      rw [← Real.exp_add, ← add_div, add_neg_cancel, zero_div, Real.exp_zero]))

private lemma integrable_sub_mul_kernel [IsPriorDensity f] (y : ℝ) :
    Integrable (fun u ↦ (u - y) * f u * gaussianChannelKernel u y) volume :=
  (IsPriorDensity.integrable (f := f)).mono
    (((measurable_id.sub measurable_const).mul IsPriorDensity.measurable).mul
      (measurable_gaussianChannelKernel_left y) |>.aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (IsPriorDensity.nonneg u)]; exact norm_sub_mul_kernel_le (f := f) y u)

/-- Integrability of `u ↦ u * posteriorDensity f y u` for any prior density `f`. -/
theorem integrable_mul_posteriorDensity [IsPriorDensity f] (y : ℝ) :
    Integrable (fun u ↦ u * posteriorDensity f y u) volume :=
  (((integrable_sub_mul_kernel (f := f) y).add
    ((integrable_mul_gaussianChannelKernel (f := f) y).const_mul y)).div_const
      (posteriorNorm f y)).congr (Eventually.of_forall fun u ↦ by
        simp only [posteriorDensity_apply, Pi.add_apply]; ring)

private lemma integrable_mul_kernel [IsPriorDensity f] (y : ℝ) :
    Integrable (fun u ↦ u * f u * gaussianChannelKernel u y) volume :=
  ((integrable_mul_posteriorDensity (f := f) y).const_mul (posteriorNorm f y)).congr
    (Eventually.of_forall fun u ↦ by
      have hne : posteriorNorm f y ≠ 0 := (posteriorNorm_pos (f := f) y).ne'
      simp only [posteriorDensity_apply]; field_simp [hne])

private lemma hasDerivAt_integral_mul_kernel [IsPriorDensity f] {μ : Measure ℝ}
    (hfμ : Integrable f μ) (y : ℝ) :
    HasDerivAt (fun y' ↦ ∫ u, f u * gaussianChannelKernel u y' ∂μ)
      (∫ u, (u - y) * f u * gaussianChannelKernel u y ∂μ) y := by
  let F : ℝ → ℝ → ℝ := fun y' u ↦ f u * gaussianChannelKernel u y'
  let F' : ℝ → ℝ → ℝ := fun y' u ↦ (u - y') * f u * gaussianChannelKernel u y'
  have hmeas : ∀ y', AEStronglyMeasurable (F y') μ := fun y' ↦
    (IsPriorDensity.measurable.mul (measurable_gaussianChannelKernel_left y')).aestronglyMeasurable
  have hint0 : Integrable (F y) μ := hfμ.mono (hmeas y) (Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianChannelKernel_pos u y)]
    exact mul_le_of_le_one_right (abs_nonneg (f u)) (gaussianChannelKernel_le_one u y))
  have hmeas' : AEStronglyMeasurable (F' y) μ :=
    ((measurable_id.sub measurable_const).mul IsPriorDensity.measurable).mul
      (measurable_gaussianChannelKernel_left y) |>.aestronglyMeasurable
  have hdiff : ∀ u, ∀ y' ∈ Set.univ, HasDerivAt (F · u) (F' y' u) y' := fun u y' _ ↦ by
    have hsub : HasDerivAt (fun z : ℝ ↦ u - z) (-1) y' := by
      simpa using (hasDerivAt_id y').const_sub u
    have hq : HasDerivAt (fun z : ℝ ↦ -(u - z) ^ 2 / 2) (u - y') y' := by
      convert (hsub.pow 2).neg.div_const 2 using 1; ring
    have hk : HasDerivAt (fun z ↦ gaussianChannelKernel u z)
        ((u - y') * gaussianChannelKernel u y') y' := by
      simp only [gaussianChannelKernel_def]; convert hq.exp using 1; ring
    convert hk.const_mul (f u) using 1; dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    univ_mem (Eventually.of_forall hmeas) hint0 hmeas'
    (Eventually.of_forall fun u y' _ ↦ norm_sub_mul_kernel_le y' u) hfμ
    (Eventually.of_forall hdiff)).2

/-- Continuity of the posterior normalization integral `y ↦ posteriorNorm f y`. -/
@[fun_prop] theorem continuous_posteriorNorm [IsPriorDensity f] : Continuous (posteriorNorm f) :=
  continuous_iff_continuousAt.mpr fun y ↦ by
    simpa only [posteriorNorm_def] using
      (hasDerivAt_integral_mul_kernel (f := f) IsPriorDensity.integrable y).continuousAt

/-- Meta-derivative identity for the conditional CDF (Eq. (4)). -/
theorem hasDerivAt_condCdf [IsPriorDensity f] (y x : ℝ) :
    HasDerivAt (fun y' ↦ condCdf f y' x) (posteriorCovIndicatorIic f y x) y := by
  let N : ℝ → ℝ := fun y' ↦ posteriorNorm f y'
  let A : ℝ → ℝ := fun y' ↦ ∫ u in Set.Iic x, f u * gaussianChannelKernel u y'
  have hint_u := integrable_mul_kernel (f := f) y
  have hint_0 := integrable_mul_gaussianChannelKernel (f := f) y
  have hsub : (fun u : ℝ ↦ (u - y) * f u * gaussianChannelKernel u y) =
      fun u ↦ u * f u * gaussianChannelKernel u y - y * (f u * gaussianChannelKernel u y) := by
    ext u; ring
  have hN_deriv : HasDerivAt N ((∫ u : ℝ, u * f u * gaussianChannelKernel u y) - y * N y) y := by
    have h1 := hasDerivAt_integral_mul_kernel (f := f) IsPriorDensity.integrable y
    rw [hsub, integral_sub hint_u (hint_0.const_mul y), integral_const_mul] at h1
    simpa [N, posteriorNorm_apply] using h1
  have hA_deriv : HasDerivAt A
      ((∫ u in Set.Iic x, u * f u * gaussianChannelKernel u y) - y * A y) y := by
    have h1 := hasDerivAt_integral_mul_kernel (f := f)
      (IsPriorDensity.integrable.integrableOn (s := Set.Iic x)) y
    rwa [hsub, integral_sub hint_u.integrableOn (hint_0.integrableOn.const_mul y),
      integral_const_mul] at h1
  have hN_ne : posteriorNorm f y ≠ 0 := (posteriorNorm_pos (f := f) y).ne'
  rw [show (fun y' ↦ condCdf f y' x) = fun y' ↦ A y' / N y' from
    funext fun y' ↦ by simp only [condCdf_apply, posteriorDensity_apply, integral_div, A, N]]
  refine (hA_deriv.div hN_deriv hN_ne).congr_deriv ?_
  have hA_eq : A y = posteriorNorm f y * condCdf f y x := by
    simp only [condCdf_apply, posteriorDensity_apply, integral_div, A]
    exact (mul_div_cancel₀ _ hN_ne).symm
  have hrew : (fun u : ℝ ↦ u * f u * gaussianChannelKernel u y) =
      fun u ↦ posteriorNorm f y * (u * posteriorDensity f y u) := by
    ext u; simp only [posteriorDensity_apply]; field_simp [hN_ne]
  dsimp only [N]
  rw [posteriorCovIndicatorIic_apply, hA_eq, hrew, integral_const_mul, integral_const_mul,
    ← posteriorMean_apply]
  field_simp [hN_ne]; ring

/-- Derivative form of the meta-derivative identity (Eq. (4)). -/
theorem deriv_condCdf_eq_posteriorCovIndicatorIic [IsPriorDensity f] (y x : ℝ) :
    deriv (fun y' ↦ condCdf f y' x) y = posteriorCovIndicatorIic f y x :=
  (hasDerivAt_condCdf y x).deriv

/-- Order/FKG inequality for the posterior covariance: `Cov(1_{X ≤ x}, X | Y = y) ≤ 0`. -/
theorem posteriorCovIndicatorIic_nonpos [IsPriorDensity f] (y x : ℝ) :
    posteriorCovIndicatorIic f y x ≤ 0 := by
  have hint := integrable_mul_posteriorDensity (f := f) y
  have hpost := integrable_posteriorDensity (f := f) y
  have hA_le : (∫ u in Set.Iic x, u * posteriorDensity f y u) ≤ x * condCdf f y x := by
    have h1 := setIntegral_mono_on hint.integrableOn (hpost.const_mul x).integrableOn
      measurableSet_Iic fun u hu ↦
      mul_le_mul_of_nonneg_right (Set.mem_Iic.mp hu) (posteriorDensity_nonneg y u)
    rwa [integral_const_mul, ← condCdf_apply] at h1
  have hcompl : ∫ u in (Set.Iic x)ᶜ, posteriorDensity f y u = 1 - condCdf f y x := by
    have hadd := integral_add_compl (s := Set.Iic x) measurableSet_Iic hpost
    rw [← condCdf_apply, integral_posteriorDensity_eq_one] at hadd; linarith
  have hB_ge : x * (1 - condCdf f y x) ≤ ∫ u in (Set.Iic x)ᶜ, u * posteriorDensity f y u := by
    have h2 := setIntegral_mono_on (hpost.const_mul x).integrableOn hint.integrableOn
      measurableSet_Iic.compl fun u hu ↦
      mul_le_mul_of_nonneg_right (Set.notMem_Iic.mp hu).le (posteriorDensity_nonneg y u)
    rwa [integral_const_mul, hcompl] at h2
  rw [posteriorCovIndicatorIic_apply, posteriorMean_apply,
    ← integral_add_compl (s := Set.Iic x) measurableSet_Iic hint]
  linarith [mul_le_mul_of_nonneg_right hA_le (sub_nonneg.mpr (condCdf_le_one (f := f) y x)),
    mul_le_mul_of_nonneg_left hB_ge (condCdf_nonneg (f := f) y x)]

private lemma continuousAt_condQuantile_of_strictRight [IsPriorDensity f]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {y : ℝ}
    (hright : ∀ b : ℝ, condQuantile f p y < b → ∃ x₁ < b, p < condCdf f y x₁) :
    ContinuousAt (condQuantile f p) y := by
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 (hasDerivAt_condCdf y a).continuousAt).2 p
      ((lt_condQuantile_iff y a hp).mp ha)] with y' hy'
    exact (lt_condQuantile_iff y' a hp).mpr hy'
  · obtain ⟨x₁, hx₁_lt, hx₁_cdf⟩ := hright b hb
    filter_upwards [(tendsto_order.1 (hasDerivAt_condCdf y x₁).continuousAt).1 p hx₁_cdf]
      with y' hy'
    exact ((condQuantile_le_iff y' x₁ hp).mpr hy'.le).trans_lt hx₁_lt

/-- Continuity of `y' ↦ condQuantile f p y'` at `y` when `f` is continuous and strictly positive
at `condQuantile f p y`. -/
theorem continuousAt_condQuantile_of_posAt [IsPriorDensity f] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {y : ℝ} (hfc : ContinuousAt f (condQuantile f p y))
    (hfpos : 0 < f (condQuantile f p y)) : ContinuousAt (condQuantile f p) y := by
  refine continuousAt_condQuantile_of_strictRight hp fun b hb ↦ ?_
  set q₀ := condQuantile f p y
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hfc (f q₀ / 2) (half_pos hfpos)
  set x₁ := q₀ + min (δ / 2) ((b - q₀) / 2)
  have hcdf_lt := condCdf_lt_condCdf_of_ae_pos_Ioc (y := y)
    (lt_add_of_pos_right q₀ (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hb))))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
      have hfu := hδ (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
        linarith [hu.2, min_le_left (δ / 2) ((b - q₀) / 2), hδ_pos])
      rw [Real.dist_eq, abs_lt] at hfu; linarith)
  rw [condCdf_condQuantile y hp] at hcdf_lt
  exact ⟨x₁, by linarith [min_le_right (δ / 2) ((b - q₀) / 2)], hcdf_lt⟩

/-- Continuity of `y' ↦ condQuantile f p y'` under an a.e. strictly positive prior density. -/
theorem continuousAt_condQuantile_of_ae_pos [IsPriorDensity f] (hf_pos : ∀ᵐ x ∂volume, 0 < f x)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) : ContinuousAt (condQuantile f p) y := by
  refine continuousAt_condQuantile_of_strictRight hp fun b hb ↦ ?_
  obtain ⟨x₁, hx₁_gt, hx₁_lt⟩ := exists_between hb
  exact ⟨x₁, hx₁_lt, (condCdf_condQuantile y hp).symm.trans_lt
    (strictMono_condCdf_of_ae_pos hf_pos y hx₁_gt)⟩

/-- Continuity of `y' ↦ condQuantile f p y'` under an everywhere strictly positive prior density. -/
theorem continuousAt_condQuantile [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) : ContinuousAt (condQuantile f p) y :=
  continuousAt_condQuantile_of_ae_pos (Eventually.of_forall hf_pos) hp y

private lemma intervalIntegral_posteriorDensity_eq_condCdf_sub [IsPriorDensity f] (y a b : ℝ) :
    (∫ u in a..b, posteriorDensity f y u) = condCdf f y b - condCdf f y a := by
  have hstep : ∀ u v : ℝ, u ≤ v →
      (∫ t in u..v, posteriorDensity f y t) = condCdf f y v - condCdf f y u := fun u v huv ↦ by
    have hdisj : Disjoint (Set.Iic u) (Set.Ioc u v) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    rw [intervalIntegral.integral_of_le huv, condCdf_apply, condCdf_apply,
      ← Iic_union_Ioc_eq_Iic huv, setIntegral_union hdisj measurableSet_Ioc
        (integrable_posteriorDensity y).integrableOn (integrable_posteriorDensity y).integrableOn,
      add_sub_cancel_left]
  rcases le_total a b with h | h
  · exact hstep a b h
  · rw [intervalIntegral.integral_symm, hstep b a h, neg_sub]

private lemma abs_sub_le_abs_sub_of_mem_uIoc {a b u : ℝ} (hu : u ∈ Set.uIoc a b) :
    |u - a| ≤ |b - a| := by
  rw [Set.uIoc] at hu
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, Set.mem_Ioc] at hu
    rw [abs_of_pos (sub_pos.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hab)]; linarith [hu.2]
  · rw [min_eq_right hba, max_eq_left hba, Set.mem_Ioc] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hba)]; linarith [hu.1]

/-- Implicit differentiation of `condQuantile f p` (Eq. (3)). -/
theorem hasDerivAt_condQuantile [IsPriorDensity f] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {y : ℝ} (hfc : ContinuousAt f (condQuantile f p y)) (hfpos : 0 < f (condQuantile f p y)) :
    HasDerivAt (condQuantile f p)
      (-posteriorCovIndicatorIic f y (condQuantile f p y) /
        posteriorDensity f y (condQuantile f p y)) y := by
  let q : ℝ → ℝ := condQuantile f p; let q₀ : ℝ := q y
  let D : ℝ := posteriorDensity f y q₀; let C : ℝ := posteriorCovIndicatorIic f y q₀
  have hD_pos : 0 < D := by
    dsimp [D]; rw [posteriorDensity_apply]
    exact div_pos (mul_pos hfpos (gaussianChannelKernel_pos q₀ y)) (posteriorNorm_pos (f := f) y)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hG_cont : ContinuousAt (fun z : ℝ × ℝ ↦ posteriorDensity f z.1 z.2) (y, q₀) := by
    have hfc' : ContinuousAt f q₀ := hfc
    have h1 : ContinuousAt (fun z : ℝ × ℝ ↦ f z.2) (y, q₀) :=
      ContinuousAt.comp (g := f) hfc' (continuousAt_snd : ContinuousAt Prod.snd (y, q₀))
    have h2 : Continuous (fun z : ℝ × ℝ ↦ gaussianChannelKernel z.2 z.1) := by
      simp only [gaussianChannelKernel_def]; fun_prop
    simp_rw [posteriorDensity_apply]
    exact (h1.mul h2.continuousAt).div (continuous_posteriorNorm.continuousAt.comp continuousAt_fst)
      (posteriorNorm_pos (f := f) y).ne'
  let I : ℝ → ℝ := fun y' ↦ condCdf f y' (q y') - condCdf f y' q₀
  let A : ℝ → ℝ := fun y' ↦ condCdf f y' q₀ - condCdf f y q₀
  have hIA : ∀ y' : ℝ, I y' = -A y' := fun y' ↦ by
    dsimp [I, A]; rw [condCdf_condQuantile y' hp, condCdf_condQuantile y hp]; ring
  have hI_o : (fun y' ↦ I y' - D * (q y' - q₀)) =o[𝓝 y] (fun y' ↦ q y' - q₀) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hG_cont c hc
    filter_upwards [Metric.ball_mem_nhds y hδ_pos,
      Metric.tendsto_nhds.mp (continuousAt_condQuantile_of_posAt hp hfc hfpos) δ hδ_pos]
      with y' hy' hqy'
    dsimp only [I]
    rw [Real.norm_eq_abs, ← intervalIntegral_posteriorDensity_eq_condCdf_sub y' q₀ (q y'),
      ← show (∫ _ in q₀..(q y'), D) = D * (q y' - q₀) by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
      ← intervalIntegral.integral_sub (integrable_posteriorDensity y').intervalIntegrable
        intervalIntegrable_const]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := q₀) (b := q y') (C := c) (f := fun u ↦ posteriorDensity f y' u - D) fun u hu ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hlt : dist (y', u) (y, q₀) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨Metric.mem_ball.mp hy', by
            rw [Real.dist_eq]
            exact (abs_sub_le_abs_sub_of_mem_uIoc hu).trans_lt (Real.dist_eq (q y') q₀ ▸ hqy')⟩
        exact (hδ hlt).le
  have hA_o : (fun y' ↦ A y' - C * (y' - y)) =o[𝓝 y] (fun y' ↦ y' - y) := by
    simpa [A, C, smul_eq_mul, mul_comm] using
      hasDerivAt_iff_isLittleO.mp (hasDerivAt_condCdf (f := f) y q₀)
  have hq_O : (fun y' ↦ q y' - q₀) =O[𝓝 y] (fun y' ↦ y' - y) := by
    have hA_O : A =O[𝓝 y] (fun y' ↦ y' - y) := by
      simpa [sub_add_cancel] using hA_o.isBigO.add
        ((Asymptotics.isBigO_refl (fun y' ↦ y' - y) (𝓝 y)).const_mul_left C)
    obtain ⟨cA, hcA⟩ := Asymptotics.isBigO_iff.mp hA_O
    rw [Asymptotics.isBigO_iff]; refine ⟨2 * cA / D, ?_⟩
    filter_upwards [hcA, (Asymptotics.isLittleO_iff.mp hI_o) (half_pos hD_pos)] with y' hAy' hIy'
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hAy' hIy' ⊢
    have h1 := abs_sub_abs_le_abs_sub (D * (q y' - q₀)) (I y')
    rw [abs_sub_comm (D * (q y' - q₀)), abs_mul, abs_of_pos hD_pos] at h1
    have hI_le : |I y'| ≤ cA * |y' - y| := by rwa [hIA, abs_neg]
    have h2 : D / 2 * |q y' - q₀| ≤ cA * |y' - y| := by linarith
    calc |q y' - q₀| = (2 / D) * (D / 2 * |q y' - q₀|) := by field_simp [hD_ne]
      _ ≤ 2 * cA / D * |y' - y| :=
        (mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two hD_pos.le)).trans_eq (by ring)
  have hID_o : (fun y' ↦ D * (q y' - q₀) - I y') =o[𝓝 y] (fun y' ↦ y' - y) :=
    (hI_o.neg_left.congr_left fun y' ↦ by ring).trans_isBigO hq_O
  have hfin_o : (fun y' ↦ (q y' - q₀) - (y' - y) * (-C / D)) =o[𝓝 y] (fun y' ↦ y' - y) :=
    ((hID_o.sub hA_o).const_mul_left D⁻¹).congr_left fun y' ↦ by rw [hIA]; field_simp [hD_ne]; ring
  rw [hasDerivAt_iff_isLittleO]; simpa only [smul_eq_mul] using hfin_o

/-- Derivative formula (Eq. (5)) for `condQuantile f p`. -/
theorem deriv_condQuantile_eq [IsPriorDensity f] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {y : ℝ} (hfc : ContinuousAt f (condQuantile f p y)) (hfpos : 0 < f (condQuantile f p y)) :
    deriv (condQuantile f p) y =
      -posteriorCovIndicatorIic f y (condQuantile f p y) /
        posteriorDensity f y (condQuantile f p y) :=
  (hasDerivAt_condQuantile hp hfc hfpos).deriv

/-- Implicit differentiation identity (Eq. (3)). -/
theorem implicit_deriv_condQuantile_eq [IsPriorDensity f] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {y : ℝ} (hfc : ContinuousAt f (condQuantile f p y))
    (hfpos : 0 < f (condQuantile f p y)) :
    posteriorDensity f y (condQuantile f p y) * deriv (condQuantile f p) y +
      posteriorCovIndicatorIic f y (condQuantile f p y) = 0 := by
  rw [deriv_condQuantile_eq hp hfc hfpos, mul_div_cancel₀ _ (by
    rw [posteriorDensity_apply]
    exact (div_pos (mul_pos hfpos (gaussianChannelKernel_pos _ y))
      (posteriorNorm_pos (f := f) y)).ne'), neg_add_cancel]

/-- Nonnegativity of `-Cov(1_{X ≤ x}, X | Y = y) / f_{X|Y}(x | y)` when `0 < f x`. -/
theorem implicit_deriv_condQuantile_nonneg [IsPriorDensity f] {y x : ℝ} (hfpos : 0 < f x) :
    0 ≤ -posteriorCovIndicatorIic f y x / posteriorDensity f y x :=
  div_nonneg (neg_nonneg.mpr (posteriorCovIndicatorIic_nonpos y x)) (by
    rw [posteriorDensity_apply]
    exact (div_pos (mul_pos hfpos (gaussianChannelKernel_pos x y))
      (posteriorNorm_pos (f := f) y)).le)

end Differentiation

/-! ### 4. Monotonicity, Strict Monotonicity, Left-Continuity, and Galois Inversion (Lemma 1) -/

section MonotonicityAndInversion

variable {f : ℝ → ℝ}

/-- Stochastic dominance: for every threshold `x`, `y ↦ condCdf f y x` is antitone. -/
theorem antitone_condCdf [IsPriorDensity f] (x : ℝ) : Antitone (fun y ↦ condCdf f y x) :=
  antitone_of_hasDerivAt_nonpos (fun y ↦ hasDerivAt_condCdf y x)
    (fun y ↦ posteriorCovIndicatorIic_nonpos y x)

/-- For every `p ∈ (0, 1)`, `y ↦ condQuantile f p y` is monotone non-decreasing. -/
theorem monotone_condQuantile [IsPriorDensity f] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (condQuantile f p) := fun y₁ y₂ hy ↦ by
  rw [condQuantile_le_iff y₁ (condQuantile f p y₂) hp]
  exact (condCdf_condQuantile y₂ hp).symm.trans_le (antitone_condCdf _ hy)

/-- Nonnegativity of `deriv (condQuantile f p) y` everywhere (Eq. (5)). -/
theorem deriv_condQuantile_nonneg [IsPriorDensity f] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℝ) : 0 ≤ deriv (condQuantile f p) y :=
  (monotone_condQuantile hp).deriv_nonneg

/-- **Lemma 1**: For any prior density `f`, `y ↦ condMedian f y` is monotone non-decreasing. -/
theorem monotone_condMedian [IsPriorDensity f] : Monotone (condMedian f) := by
  simpa only [condMedian_def] using monotone_condQuantile (f := f) ⟨by norm_num, by norm_num⟩

/-- Strict stochastic dominance when `condCdf f y₁ x ∈ (0, 1)`. -/
theorem strictAnti_condCdf_of_mem_Ioo [IsPriorDensity f] {x y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (hmem : condCdf f y₁ x ∈ Set.Ioo (0 : ℝ) 1) : condCdf f y₂ x < condCdf f y₁ x := by
  let A₁ := ∫ u in Set.Iic x, f u * gaussianChannelKernel u y₁
  let A₂ := ∫ u in Set.Iic x, f u * gaussianChannelKernel u y₂
  let B₁ := ∫ u in (Set.Iic x)ᶜ, f u * gaussianChannelKernel u y₁
  let B₂ := ∫ u in (Set.Iic x)ᶜ, f u * gaussianChannelKernel u y₂
  let N₁ := posteriorNorm f y₁; let N₂ := posteriorNorm f y₂
  have hN₁ : 0 < N₁ := posteriorNorm_pos (f := f) y₁
  have hN₂ : 0 < N₂ := posteriorNorm_pos (f := f) y₂
  have hsum : ∀ y, posteriorNorm f y = (∫ u in Set.Iic x, f u * gaussianChannelKernel u y) +
      ∫ u in (Set.Iic x)ᶜ, f u * gaussianChannelKernel u y := fun y ↦ by
    rw [posteriorNorm_apply, ← integral_add_compl (s := Set.Iic x) measurableSet_Iic
      (integrable_mul_gaussianChannelKernel y)]
  have hsum₁ : N₁ = A₁ + B₁ := hsum y₁; have hsum₂ : N₂ = A₂ + B₂ := hsum y₂
  have hF₁ : condCdf f y₁ x = A₁ / N₁ := by
    simp only [condCdf_apply, posteriorDensity_apply, integral_div, A₁, N₁]
  have hF₂ : condCdf f y₂ x = A₂ / N₂ := by
    simp only [condCdf_apply, posteriorDensity_apply, integral_div, A₂, N₂]
  have hA₁ : 0 < A₁ := by have h0 := hmem.1; rw [hF₁, lt_div_iff₀ hN₁, zero_mul] at h0; exact h0
  have hB₁ : 0 < B₁ := by have h1 := hmem.2; rw [hF₁, div_lt_one hN₁, hsum₁] at h1; linarith
  let δ := y₂ - y₁; let c := Real.exp ((y₁ ^ 2 - y₂ ^ 2) / 2); let M := c * Real.exp (δ * x)
  have hδ : 0 < δ := sub_pos.mpr hy; have hc : 0 < c := Real.exp_pos _
  have hker : ∀ u, gaussianChannelKernel u y₂ = c * Real.exp (δ * u) * gaussianChannelKernel u y₁ :=
    fun u ↦ by simp only [gaussianChannelKernel_apply, c, δ]
               rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hker_mono : ∀ {a b : ℝ}, a ≤ b → c * Real.exp (δ * a) ≤ c * Real.exp (δ * b) := fun hab ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hδ.le)) hc.le
  have hA₂_lt : A₂ < M * A₁ := by
    have hA₁_io : A₁ = ∫ u in Set.Iio x, f u * gaussianChannelKernel u y₁ :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    have hA₂_io : A₂ = ∫ u in Set.Iio x, f u * gaussianChannelKernel u y₂ :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    have hle_on : ∀ u ∈ Set.Iio x,
        f u * gaussianChannelKernel u y₂ ≤ M * (f u * gaussianChannelKernel u y₁) := fun u hu ↦ by
      rw [hker u, mul_left_comm (f u)]
      exact mul_le_mul_of_nonneg_right (hker_mono (Set.mem_Iio.mp hu).le)
        (mul_nonneg (IsPriorDensity.nonneg u) (gaussianChannelKernel_nonneg u y₁))
    refine lt_of_le_of_ne (by
      rw [hA₂_io, hA₁_io, ← integral_const_mul]
      exact setIntegral_mono_on (integrable_mul_gaussianChannelKernel y₂).integrableOn
        ((integrable_mul_gaussianChannelKernel y₁).const_mul M).integrableOn
        measurableSet_Iio hle_on) fun heq ↦ hA₁.ne' (by
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Iio fun u hu ↦ sub_nonneg.mpr (hle_on u hu))
        (((integrable_mul_gaussianChannelKernel y₁).const_mul M).sub
          (integrable_mul_gaussianChannelKernel y₂)).integrableOn).mp (by
        rw [integral_sub ((integrable_mul_gaussianChannelKernel y₁).const_mul M).integrableOn
          (integrable_mul_gaussianChannelKernel y₂).integrableOn, integral_const_mul,
          ← hA₁_io, ← hA₂_io]; linarith)
      have hae_A₁ :
          (fun u ↦ f u * gaussianChannelKernel u y₁) =ᵐ[volume.restrict (Set.Iio x)] 0 := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Iio] with u hu hmem_u
        rw [show M * (f u * gaussianChannelKernel u y₁) - f u * gaussianChannelKernel u y₂ =
            (M - c * Real.exp (δ * u)) * (f u * gaussianChannelKernel u y₁) by
          rw [hker u]; ring] at hu
        exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr (mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hmem_u hδ)) hc).ne')
      rw [hA₁_io, integral_congr_ae hae_A₁]; simp)
  have hB₂_ge : M * B₁ ≤ B₂ := by
    rw [show M * B₁ = ∫ u in (Set.Iic x)ᶜ, M * (f u * gaussianChannelKernel u y₁) from
      (integral_const_mul _ _).symm]
    refine setIntegral_mono_on ((integrable_mul_gaussianChannelKernel y₁).const_mul M).integrableOn
      (integrable_mul_gaussianChannelKernel y₂).integrableOn measurableSet_Iic.compl fun u hu ↦ ?_
    rw [hker u, mul_left_comm (f u)]
    exact mul_le_mul_of_nonneg_right (hker_mono (Set.notMem_Iic.mp hu).le)
      (mul_nonneg (IsPriorDensity.nonneg u) (gaussianChannelKernel_nonneg u y₁))
  rw [hF₂, hF₁, div_lt_div_iff₀ hN₂ hN₁, hsum₁, hsum₂]
  nlinarith [mul_lt_mul_of_pos_right hA₂_lt hB₁, mul_le_mul_of_nonneg_left hB₂_ge hA₁.le]

/-- For every `p ∈ (0, 1)`, `y ↦ condQuantile f p y` is strictly increasing. -/
theorem strictMono_condQuantile [IsPriorDensity f] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (condQuantile f p) := fun y₁ y₂ hy ↦ by
  rw [lt_condQuantile_iff y₂ (condQuantile f p y₁) hp]
  exact (strictAnti_condCdf_of_mem_Ioo hy
    (by simpa only [condCdf_condQuantile y₁ hp] using hp)).trans_eq (condCdf_condQuantile y₁ hp)

/-- For every prior density `f`, `y ↦ condMedian f y` is strictly increasing. -/
theorem strictMono_condMedian [IsPriorDensity f] : StrictMono (condMedian f) := by
  simpa only [condMedian_def] using strictMono_condQuantile (f := f) ⟨by norm_num, by norm_num⟩

/-- Continuity of `y ↦ condCdf f y x` for every fixed `x : ℝ`. -/
@[fun_prop] theorem continuous_condCdf_left [IsPriorDensity f] (x : ℝ) :
    Continuous (fun y ↦ condCdf f y x) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_condCdf y x).continuousAt

/-- Left-continuity of `y ↦ condQuantile f p y` for every `p ∈ (0, 1)`. -/
theorem continuousWithinAt_Iic_condQuantile [IsPriorDensity f] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) : ContinuousWithinAt (condQuantile f p) (Set.Iic y) y := by
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ nhdsWithin_le_nhds ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 (continuous_condCdf_left a).continuousAt).2 p
      ((lt_condQuantile_iff y a hp).mp ha)] with y' hy'
    exact (lt_condQuantile_iff y' a hp).mpr hy'
  · filter_upwards [self_mem_nhdsWithin] with y' hy'
    exact (monotone_condQuantile hp hy').trans_lt hb

/-- Left-continuity of `y ↦ condMedian f y` at every `y : ℝ`. -/
theorem continuousWithinAt_Iic_condMedian [IsPriorDensity f] (y : ℝ) :
    ContinuousWithinAt (condMedian f) (Set.Iic y) y := by
  simpa only [condMedian_def] using
    continuousWithinAt_Iic_condQuantile (f := f) ⟨by norm_num, by norm_num⟩ y

/-- Galois inversion when `{y | condMedian f y ≤ x}` is nonempty and bounded above. -/
theorem condMedian_le_iff_le_condMedianInv_of_nonempty_bddAbove [IsPriorDensity f] {x : ℝ}
    (hne : {y : ℝ | condMedian f y ≤ x}.Nonempty)
    (hbdd : BddAbove {y : ℝ | condMedian f y ≤ x}) (y : ℝ) :
    condMedian f y ≤ x ↔ y ≤ condMedianInv f x := by
  refine ⟨fun hy ↦ by rw [condMedianInv_apply]; exact le_csSup hbdd hy, fun hy ↦ ?_⟩
  rw [condMedian_le_iff]
  refine ge_of_tendsto
    (((continuous_condCdf_left x).tendsto y).mono_left (nhdsWithin_le_nhds (s := Set.Iio y)))
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hz_lt : z < sSup {w : ℝ | condMedian f w ≤ x} := by
    rw [← condMedianInv_apply]; exact (Set.mem_Iio.mp hz).trans_le hy
  obtain ⟨w, hw, hzw⟩ := exists_lt_of_lt_csSup hne hz_lt
  exact (condMedian_le_iff z x).mp ((monotone_condMedian hzw.le).trans hw)

/-- Galois inversion equivalence `condMedian f y ≤ x ↔ y ≤ condMedianInv f x` deduced from a
summable unit-step deviation bound around `x / a` (Section 3.2). -/
theorem condMedian_le_iff_le_condMedianInv_of_stepBound [IsPriorDensity f] {a : ℝ} (ha : 0 < a)
    {b : ℤ → ℝ} (hb_sum : Summable b)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ b ⌊x⌋) (x y : ℝ) :
    condMedian f y ≤ x ↔ y ≤ condMedianInv f x := by
  have hex : ∀ s : ℤ, s ≠ 0 → ∃ n : ℕ, b (s * n) < 1 ∧ max |x| (2 * a) ≤ n := fun s hs ↦ by
    have h1 : ∀ᶠ n : ℕ in atTop, b (s * (n : ℤ)) < 1 := by
      rw [← Nat.cofinite_eq_atTop]
      exact (hb_sum.tendsto_cofinite_zero.comp ((mul_right_injective₀ hs).comp
        Nat.cast_injective).tendsto_cofinite).eventually (Iio_mem_nhds zero_lt_one)
    exact (h1.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max |x| (2 * a)))).exists
  have hcontra : ∀ (s : ℤ), s = 1 ∨ s = -1 → ∀ (n : ℕ), b (s * n) < 1 → max |x| (2 * a) ≤ n →
      condMedianInv f ((s : ℝ) * n) = 0 → False := fun s hs n hbn hnx hinv0 ↦ by
    have hbd := hbound ((s : ℝ) * n)
    have hn_pos : (0 : ℝ) < n := by linarith [le_max_right |x| (2 * a)]
    have h1 : 1 < (n : ℝ) / a := (one_lt_div ha).mpr (by linarith [le_max_right |x| (2 * a)])
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hbn hbd hinv0
      rw [hinv0, zero_sub, abs_neg, abs_of_pos (div_pos hn_pos ha), Int.floor_natCast] at hbd
      linarith
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hbn hbd hinv0
      rw [hinv0, zero_sub, neg_div, neg_neg, abs_of_pos (div_pos hn_pos ha),
        show -(n : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) by simp, Int.floor_intCast] at hbd
      linarith
  have hne : {w : ℝ | condMedian f w ≤ x}.Nonempty := by
    by_contra hnot; rw [Set.not_nonempty_iff_eq_empty] at hnot
    obtain ⟨n, hbn, hnx⟩ := hex (-1) (by omega)
    have hempty : {w : ℝ | condMedian f w ≤ -(n : ℝ)} = ∅ := Set.eq_empty_of_subset_empty
      (hnot ▸ fun _ hw ↦ le_trans (Set.mem_ofPred_eq.mp hw)
        (by linarith [neg_le_abs x, le_max_left |x| (2 * a)]))
    refine hcontra (-1) (Or.inr rfl) n hbn hnx ?_
    rw [Int.cast_neg, Int.cast_one, neg_mul, one_mul, condMedianInv_apply, hempty, Real.sSup_empty]
  have hbdd : BddAbove {w : ℝ | condMedian f w ≤ x} := by
    by_contra hnot
    obtain ⟨n, hbn, hnx⟩ := hex 1 one_ne_zero
    refine hcontra 1 (Or.inl rfl) n hbn hnx ?_
    rw [Int.cast_one, one_mul, condMedianInv_apply, Real.sSup_of_not_bddAbove fun h ↦
      hnot (h.mono fun _ hw ↦ le_trans hw ((le_abs_self x).trans (le_trans (le_max_left _ _) hnx)))]
  exact condMedian_le_iff_le_condMedianInv_of_nonempty_bddAbove hne hbdd y

private lemma tendsto_condCdf_atTop_of_ae_pos [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (M : ℝ) : Tendsto (fun y ↦ condCdf f y M) atTop (𝓝 0) := by
  let c := ∫ v in Set.Icc (M + 1) (M + 2), f v
  have hc_pos : 0 < c := setIntegral_pos_of_ae_pos measurableSet_Icc
    (by rw [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero]; linarith)
    IsPriorDensity.integrable.integrableOn IsPriorDensity.nonneg (ae_restrict_of_ae hf_pos)
  have hupper : Tendsto (fun y : ℝ ↦ c⁻¹ * Real.exp (M + 1 / 2 - y)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_eq_add_neg, add_comm, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_add
        (tendsto_const_nhds (x := M + 1 / 2)))).const_mul c⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun y ↦ condCdf_nonneg y M) ?_
  filter_upwards [eventually_ge_atTop (M + 2)] with y hy
  let A := ∫ u in Set.Iic M, f u * gaussianChannelKernel u y
  let B := ∫ u in (Set.Iic M)ᶜ, f u * gaussianChannelKernel u y
  have hker_le : ∀ u v : ℝ, u ≤ v → v ≤ y →
      gaussianChannelKernel u y ≤ gaussianChannelKernel v y := fun u v huv hvy ↦ by
    rw [gaussianChannelKernel_apply, gaussianChannelKernel_apply, Real.exp_le_exp]; nlinarith
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Iic fun u _ ↦
    mul_nonneg (IsPriorDensity.nonneg u) (gaussianChannelKernel_nonneg u y)
  have hA_le : A ≤ gaussianChannelKernel M y := by
    have h1 : A ≤ ∫ u in Set.Iic M, f u * gaussianChannelKernel M y :=
      setIntegral_mono_on (integrable_mul_gaussianChannelKernel y).integrableOn
        (IsPriorDensity.integrable.mul_const _).integrableOn measurableSet_Iic fun u hu ↦
        mul_le_mul_of_nonneg_left (hker_le u M hu (by linarith)) (IsPriorDensity.nonneg u)
    have hle1 : ∫ u in Set.Iic M, f u ≤ 1 :=
      (setIntegral_le_integral IsPriorDensity.integrable
        (Eventually.of_forall IsPriorDensity.nonneg)).trans_eq IsPriorDensity.integral_eq_one
    refine h1.trans (by
      rw [integral_mul_const]; exact mul_le_of_le_one_left (gaussianChannelKernel_nonneg M y) hle1)
  have hB_ge : c * gaussianChannelKernel (M + 1) y ≤ B := by
    refine le_trans ?_ (setIntegral_mono_set (integrable_mul_gaussianChannelKernel y).integrableOn
      (Eventually.of_forall fun v ↦
        mul_nonneg (IsPriorDensity.nonneg v) (gaussianChannelKernel_nonneg v y))
      (Eventually.of_forall fun v (hv : v ∈ Set.Icc (M + 1) (M + 2)) ↦
        Set.notMem_Iic.mpr (by linarith [hv.1])))
    rw [show c * gaussianChannelKernel (M + 1) y =
        ∫ v in Set.Icc (M + 1) (M + 2), f v * gaussianChannelKernel (M + 1) y from
      (integral_mul_const _ _).symm]
    exact setIntegral_mono_on (IsPriorDensity.integrable.mul_const _).integrableOn
      (integrable_mul_gaussianChannelKernel y).integrableOn measurableSet_Icc fun v hv ↦
      mul_le_mul_of_nonneg_left (hker_le (M + 1) v hv.1 (by linarith [hv.2]))
        (IsPriorDensity.nonneg v)
  have hN : posteriorNorm f y = A + B := by
    rw [posteriorNorm_apply, ← integral_add_compl (s := Set.Iic M) measurableSet_Iic
      (integrable_mul_gaussianChannelKernel y)]
  have hcdf : condCdf f y M = A / (A + B) := by
    simp only [condCdf_apply, posteriorDensity_apply, integral_div, ← hN, A]
  have hexp_eq : gaussianChannelKernel M y / (c * gaussianChannelKernel (M + 1) y) =
      c⁻¹ * Real.exp (M + 1 / 2 - y) := by
    rw [gaussianChannelKernel_apply, gaussianChannelKernel_apply, div_eq_mul_inv, mul_inv,
      ← Real.exp_neg, mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hcdf, ← hexp_eq]
  exact (div_le_div_of_nonneg_left hA_nn
    (lt_of_lt_of_le (mul_pos hc_pos (gaussianChannelKernel_pos (M + 1) y)) hB_ge)
    (le_add_of_nonneg_left hA_nn)).trans (div_le_div₀ (gaussianChannelKernel_nonneg M y) hA_le
      (mul_pos hc_pos (gaussianChannelKernel_pos (M + 1) y)) hB_ge)

private lemma tendsto_condCdf_atBot_of_ae_pos [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (M : ℝ) : Tendsto (fun y ↦ condCdf f y M) atBot (𝓝 1) := by
  let g : ℝ → ℝ := fun x ↦ f (-x)
  have hg : IsPriorDensity g :=
    { measurable := IsPriorDensity.measurable.comp measurable_neg
      nonneg := fun x ↦ IsPriorDensity.nonneg (-x)
      integrable := (IsPriorDensity.integrable (f := f)).comp_neg
      integral_eq_one := by
        simpa [g] using (integral_neg_eq_self f volume).trans IsPriorDensity.integral_eq_one }
  have hrel : ∀ y : ℝ, condCdf g (-y) (-M) = 1 - condCdf f y M := fun y ↦ by
    have hnorm : posteriorNorm g (-y) = posteriorNorm f y := by
      rw [posteriorNorm_apply, posteriorNorm_apply,
        ← integral_neg_eq_self (fun u ↦ f u * gaussianChannelKernel u y) volume]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by
        simp only [g, gaussianChannelKernel_apply]; congr 2; ring)
    have hnum : (∫ u in Set.Iic (-M), g u * gaussianChannelKernel u (-y)) =
        ∫ v in (Set.Iic M)ᶜ, f v * gaussianChannelKernel v y := by
      have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v ↦ f v * gaussianChannelKernel v y)
        (Set.Ici M)
      rw [show Neg.neg ⁻¹' Set.Ici M = Set.Iic (-M) by ext u; simp] at h1
      have h2 : (∫ u in Set.Iic (-M), f (-u) * gaussianChannelKernel (-u) y) =
          ∫ u in Set.Iic (-M), g u * gaussianChannelKernel u (-y) :=
        setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
          simp only [g, gaussianChannelKernel_apply]; congr 2; ring
      rw [← h2, h1, Set.compl_Iic]
      exact (setIntegral_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := M))).symm
    have hadd := integral_add_compl (s := Set.Iic M) measurableSet_Iic
      (integrable_posteriorDensity (f := f) y)
    rw [← condCdf_apply, integral_posteriorDensity_eq_one] at hadd
    calc condCdf g (-y) (-M) = (∫ u in Set.Iic (-M), g u * gaussianChannelKernel u (-y)) /
          posteriorNorm g (-y) := by simp only [condCdf_apply, posteriorDensity_apply, integral_div]
      _ = ∫ v in (Set.Iic M)ᶜ, posteriorDensity f y v := by
        rw [hnum, hnorm]; simp only [posteriorDensity_apply, integral_div]
      _ = 1 - condCdf f y M := by linarith
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_condCdf_atTop_of_ae_pos (f := g) ((Measure.measurePreserving_neg
      volume).quasiMeasurePreserving.ae hf_pos) (-M)).comp
      tendsto_neg_atBot_atTop).congr fun y ↦ hrel y)

/-- Under an a.e. strictly positive prior density, `condMedian f y → +∞` as `y → +∞`. -/
theorem tendsto_condMedian_atTop_of_ae_pos [IsPriorDensity f] (hf_pos : ∀ᵐ x ∂volume, 0 < f x) :
    Tendsto (condMedian f) atTop atTop := tendsto_atTop.mpr fun M ↦ by
  filter_upwards [(tendsto_condCdf_atTop_of_ae_pos hf_pos M).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
  exact ((lt_condMedian_iff y M).mpr hy).le

/-- Under an everywhere strictly positive prior density, `condMedian f y → +∞` as `y → +∞`. -/
theorem tendsto_condMedian_atTop [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x) :
    Tendsto (condMedian f) atTop atTop :=
  tendsto_condMedian_atTop_of_ae_pos (Eventually.of_forall hf_pos)

/-- Under an a.e. strictly positive prior density, `condMedian f y → -∞` as `y → -∞`. -/
theorem tendsto_condMedian_atBot_of_ae_pos [IsPriorDensity f] (hf_pos : ∀ᵐ x ∂volume, 0 < f x) :
    Tendsto (condMedian f) atBot atBot := tendsto_atBot.mpr fun M ↦ by
  filter_upwards [(tendsto_condCdf_atBot_of_ae_pos hf_pos M).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with y hy
  exact (condMedian_le_iff y M).mpr hy.le

/-- Under an everywhere strictly positive prior density, `condMedian f y → -∞` as `y → -∞`. -/
theorem tendsto_condMedian_atBot [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x) :
    Tendsto (condMedian f) atBot atBot :=
  tendsto_condMedian_atBot_of_ae_pos (Eventually.of_forall hf_pos)

/-- Galois inversion `condMedian f y ≤ x ↔ y ≤ condMedianInv f x` for a.e. `0 < f`. -/
theorem condMedian_le_iff_le_condMedianInv_of_ae_pos [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (x y : ℝ) : condMedian f y ≤ x ↔ y ≤ condMedianInv f x := by
  refine condMedian_le_iff_le_condMedianInv_of_nonempty_bddAbove
    ((tendsto_condMedian_atBot_of_ae_pos hf_pos).eventually_le_atBot x).exists ?_ y
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((tendsto_condMedian_atTop_of_ae_pos hf_pos).eventually_ge_atTop (x + 1))
  exact ⟨Y, fun w hw ↦ le_of_not_gt fun hgt ↦ by
    linarith [hY w hgt.le, Set.mem_ofPred_eq.mp hw]⟩

/-- Galois inversion `condMedian f y ≤ x ↔ y ≤ condMedianInv f x` for `0 < f`. -/
theorem condMedian_le_iff_le_condMedianInv_of_pos [IsPriorDensity f]
    (hf_pos : ∀ x : ℝ, 0 < f x) (x y : ℝ) : condMedian f y ≤ x ↔ y ≤ condMedianInv f x :=
  condMedian_le_iff_le_condMedianInv_of_ae_pos (Eventually.of_forall hf_pos) x y

/-- Left-inversion of `condMedian`: `condMedianInv f (condMedian f y) = y`. -/
theorem condMedianInv_condMedian [IsPriorDensity f] (y : ℝ) :
    condMedianInv f (condMedian f y) = y := by
  rw [condMedianInv_apply, show {w : ℝ | condMedian f w ≤ condMedian f y} = Set.Iic y from
    Set.ext fun w ↦ strictMono_condMedian.le_iff_le, csSup_Iic]

/-- Right-inversion `condMedian f (condMedianInv f x) = x` for a.e. `0 < f`. -/
theorem condMedian_condMedianInv_of_ae_pos [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (x : ℝ) : condMedian f (condMedianInv f x) = x := by
  set y := condMedianInv f x
  refine le_antisymm ((condMedian_le_iff_le_condMedianInv_of_ae_pos hf_pos x y).mpr le_rfl)
    (le_of_not_gt fun hlt ↦ ?_)
  have hhalf : 1 / 2 < condCdf f y x := by
    rw [← condCdf_condMedian (f := f) y]; exact strictMono_condCdf_of_ae_pos hf_pos y hlt
  obtain ⟨y', hy'_gt, hy'_cdf⟩ := ((eventually_nhdsWithin_of_forall fun z (hz : z ∈ Set.Ioi y) ↦
    Set.mem_Ioi.mp hz).and (nhdsWithin_le_nhds ((tendsto_order.1
      ((continuous_condCdf_left x).continuousAt)).1 (1 / 2) hhalf))).exists
  exact (not_le_of_gt hy'_gt) ((condMedian_le_iff_le_condMedianInv_of_ae_pos hf_pos x y').mp
    ((condMedian_le_iff y' x).mpr hy'_cdf.le))

/-- Right-inversion `condMedian f (condMedianInv f x) = x` for `0 < f`. -/
theorem condMedian_condMedianInv [IsPriorDensity f] (hf_pos : ∀ x : ℝ, 0 < f x) (x : ℝ) :
    condMedian f (condMedianInv f x) = x :=
  condMedian_condMedianInv_of_ae_pos (Eventually.of_forall hf_pos) x

end MonotonicityAndInversion

end Papers.arxiv_2511_16864
