module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Quantile

/-!
# Derangetropy Functionals and Probability Density Infrastructure

This file defines cumulative-distribution and Type-I, Type-II, and Type-III derangetropy
functionals from Sections 2–4 of Masoud Ataei and Xiaogang Wang, *Generalized Derangetropy
Functionals for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy* 27(6), 2025,
608), built on `InformationTheory.IsProbabilityDensity`
(`PaperLib.InformationTheory.Entropy.Euclidean`), Mathlib's `Real.binEntropy`,
`ProbabilityTheory.cdf`, `MeasureTheory.HasPDF`, and TauCeti's `TauCeti.Probability.uniformMeasure`
and `TauCeti.Probability.uniformPDFReal`.

## Main declarations

- `Papers.«arxiv-2504.14605».pdfMeasure`, `Papers.«arxiv-2504.14605».realCdf`,
  `Papers.«arxiv-2504.14605».hasDerivAt_realCdf`,
  `Papers.«arxiv-2504.14605».integral_comp_realCdf_smul_eq`,
  `Papers.«arxiv-2504.14605».integral_comp_realCdf_mul_eq`,
  `Papers.«arxiv-2504.14605».integral_Iic_comp_realCdf_mul_eq`: induced probability measure,
  cumulative distribution function $F(x) = \int_{-\infty}^x f(t)\,dt$, derivative identity
  $F'(x) = f(x)$, and probability integral transform identities on $\mathbb{R}$ for densities
  satisfying `InformationTheory.IsProbabilityDensity f`.
- `Papers.«arxiv-2504.14605».exp_neg_binEntropy`, `Papers.«arxiv-2504.14605».exp_binEntropy`,
  `Papers.«arxiv-2504.14605».half_le_rpow_self_mul_one_sub`,
  `Papers.«arxiv-2504.14605».rpow_self_mul_one_sub_le_one`,
  `Papers.«arxiv-2504.14605».rpow_self_mul_one_sub_pos`: exponential and uniform-bound API
  relating Mathlib's binary Shannon entropy `Real.binEntropy` to $p^p (1 - p)^{1 - p}$.
- `Papers.«arxiv-2504.14605».typeIDerangetropy`,
  `Papers.«arxiv-2504.14605».typeIIDerangetropy`,
  `Papers.«arxiv-2504.14605».typeIIIDerangetropy`: Type-I ($\rho_f$), Type-II ($\tau_f$), and
  Type-III ($\nu_f$) derangetropy functionals on densities and on $\mathcal{L}^2(\mathbb{R})$
  (`typeIDerangetropyToLp`, `typeIIDerangetropyToLp`, `typeIIIDerangetropyLp`).
- `Papers.«arxiv-2504.14605».typeIDerangetropyIter`,
  `Papers.«arxiv-2504.14605».typeIIDerangetropyIter`,
  `Papers.«arxiv-2504.14605».typeIIIDerangetropyIter`: recursive self-referential iterates
  $\rho_f^{(n)}$, $\tau_f^{(n)}$, and $\nu_f^{(n)}$.
- Uniform $(0, 1)$ density and CDF bridge lemmas for `TauCeti.Probability.uniformPDFReal 0 1`
  and `TauCeti.Probability.uniformMeasure 0 1`.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 2.1, setup and Definition 1 (`\label{Def:TypeI}`, lines 158–179):
    `InformationTheory.IsProbabilityDensity`, `realCdf`, `Real.binEntropy`, `typeIDerangetropy`,
    `typeIDerangetropy_eq_exp_entropy`.
  - Section 2.2, recursive Type-I (lines 212–223) and uniform setup (line 230):
    `typeIDerangetropyIter`, `isProbabilityDensity_uniformPDFReal_zero_one`,
    `realCdf_uniformPDFReal_eq`.
  - Section 3.1, Definition 2 (`\label{Def:TypeII}`, lines 281–292) and Section 3.3, recursive
    Type-II (lines 363–373): `typeIIDerangetropy`, `typeIIDerangetropy_eq_exp_entropy`,
    `typeIIDerangetropyIter`.
  - Section 4.1, Definition 3 (`\label{Def:TypeIII}`, lines 434–441) and Section 4.2, recursive
    Type-III (lines 473–483): `typeIIIDerangetropy`, `typeIIIDerangetropyIter`,
    `typeIIIDerangetropyLp`.

## Formalization notes

- In Section 4.2 (`main.tex`, line 474), the recursive formula for Type-III derangetropy prints
  $\tau_f^{(n-1)}(x)$ in place of $\nu_f^{(n-1)}(x)$; `typeIIIDerangetropyIter` uses the
  intended Type-III iterate $\nu_f^{(n-1)}(x)$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2504_14605

/-! ### Real Probability Density Functions and Cumulative Distribution Functions -/

/-- The measure on `ℝ` induced by a real density `f` with respect to Lebesgue measure. -/
abbrev pdfMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem pdfMeasure_def (f : ℝ → ℝ) :
    pdfMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rfl

/-- The measure induced by a valid probability density is a probability measure. -/
theorem isProbabilityMeasure_pdfMeasure {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    IsProbabilityMeasure (pdfMeasure f) :=
  hf.isProbabilityMeasure_withDensity

/-- The measure induced by any real density with respect to Lebesgue measure has null singletons. -/
theorem nullSingletonClass_pdfMeasure (f : ℝ → ℝ) : NullSingletonClass (pdfMeasure f) where
  measure_singleton x := by
    rw [pdfMeasure_def, withDensity_apply _ (measurableSet_singleton x),
      lintegral_singleton, Real.volume_singleton, mul_zero]

/-- A random variable with law `pdfMeasure f` admits `ENNReal.ofReal ∘ f` as its Lebesgue PDF. -/
theorem hasPDF_pdfMeasure {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    HasPDF id (pdfMeasure f) volume := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    hf.integrable.aemeasurable.ennreal_ofReal ⟨aemeasurable_id, Measure.map_id⟩

/-- The Lebesgue PDF of `pdfMeasure f` agrees almost everywhere with `ENNReal.ofReal ∘ f`. -/
theorem pdf_pdfMeasure_eq {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    pdf id (pdfMeasure f) volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    hf.integrable.aemeasurable.ennreal_ofReal ⟨aemeasurable_id, Measure.map_id⟩

/-- The cumulative distribution function $F(x) = \int_{-\infty}^x f(t)\,dt$ of a real density. -/
def realCdf (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, f t

theorem realCdf_def (f : ℝ → ℝ) (x : ℝ) :
    realCdf f x = ∫ t in Set.Iic x, f t := by
  rfl

/-- `realCdf` depends only on the almost-everywhere equivalence class of `f`. -/
theorem realCdf_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    realCdf f x = realCdf g x := by
  rw [realCdf_def, realCdf_def]
  exact setIntegral_congr_ae measurableSet_Iic (hfg.mono fun t ht _ ↦ ht)

/-- For any valid PDF `f`, `realCdf f` agrees everywhere with Mathlib's `cdf (pdfMeasure f)`. -/
theorem cdf_pdfMeasure_eq_realCdf {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    cdf (pdfMeasure f) x = realCdf f x := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, pdfMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      hf.integrable.aemeasurable (ae_of_all _ hf.nonneg),
    realCdf_def, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Set.Iic x <;> simp [ht]

/-- For any random variable `X : Ω → ℝ` distributed according to `pdfMeasure f`, its CDF agrees
with `realCdf f`. -/
theorem cdf_map_eq_realCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (hX : Measure.map X P = pdfMeasure f) (x : ℝ) :
    cdf (Measure.map X P) x = realCdf f x := by
  rw [hX, cdf_pdfMeasure_eq_realCdf hf x]

/-- The cumulative distribution function of a PDF is everywhere nonnegative. -/
theorem realCdf_nonneg {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) : 0 ≤ realCdf f x := by
  rw [← cdf_pdfMeasure_eq_realCdf hf x]
  exact cdf_nonneg (pdfMeasure f) x

/-- The cumulative distribution function of a PDF is bounded above by `1`. -/
theorem realCdf_le_one {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) : realCdf f x ≤ 1 := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  rw [← cdf_pdfMeasure_eq_realCdf hf x]
  exact cdf_le_one (pdfMeasure f) x

/-- The cumulative distribution function of a PDF takes values in `[0, 1]`. -/
theorem realCdf_mem_Icc {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    realCdf f x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨realCdf_nonneg hf x, realCdf_le_one hf x⟩

/-- The cumulative distribution function of a PDF is monotone nondecreasing. -/
theorem monotone_realCdf {f : ℝ → ℝ} (hf : IsProbabilityDensity f) : Monotone (realCdf f) := by
  intro x y hxy
  simp_rw [← cdf_pdfMeasure_eq_realCdf hf]
  exact (cdf (pdfMeasure f)).mono hxy

/-- The cumulative distribution function of an absolutely continuous law is continuous on `ℝ`. -/
theorem continuous_realCdf {f : ℝ → ℝ} (hf : IsProbabilityDensity f) : Continuous (realCdf f) := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  have hnull : NullSingletonClass (pdfMeasure f) := nullSingletonClass_pdfMeasure f
  exact (Measure.continuous_cdf_of_noAtoms (pdfMeasure f)).congr (cdf_pdfMeasure_eq_realCdf hf)

/-- The cumulative distribution function of a PDF is Borel measurable. -/
@[fun_prop]
theorem measurable_realCdf {f : ℝ → ℝ} (hf : IsProbabilityDensity f) : Measurable (realCdf f) :=
  (continuous_realCdf hf).measurable

/-- Continuity of `realCdf f` whenever `f` is integrable on every initial ray `(-∞, x]`. -/
theorem continuous_realCdf_of_forall_integrableOn {f : ℝ → ℝ}
    (hall : ∀ x : ℝ, IntegrableOn f (Set.Iic x) volume) : Continuous (realCdf f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hint : IntegrableOn f (Set.Iic (x + 1)) volume := hall (x + 1)
  have hbd : ∀ᶠ y in 𝓝 x, ∀ᵐ t ∂(volume.restrict (Set.Iic (x + 1))),
      ‖Set.indicator (Set.Iic y) f t‖ ≤ ‖f t‖ :=
    Eventually.of_forall fun y ↦ ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ Set.Iic y <;> simp [ht]
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun t ↦ Set.indicator (Set.Iic y) f t) (volume.restrict (Set.Iic (x + 1))) :=
    Eventually.of_forall fun y ↦ hint.aestronglyMeasurable.indicator measurableSet_Iic
  have hae_lim : ∀ᵐ t ∂(volume.restrict (Set.Iic (x + 1))),
      Tendsto (fun y ↦ Set.indicator (Set.Iic y) f t) (𝓝 x)
        (𝓝 (Set.indicator (Set.Iic x) f t)) := by
    filter_upwards [(Set.countable_singleton x).ae_notMem (volume.restrict (Set.Iic (x + 1)))]
      with t htx
    rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp htx) with hlt | hgt
    · have hev : (fun y ↦ Set.indicator (Set.Iic y) f t) =ᶠ[𝓝 x] fun _ ↦ f t := by
        filter_upwards [Ioi_mem_nhds hlt] with y hy
        exact Set.indicator_of_mem (Set.mem_Iic.mpr hy.le) f
      simpa [Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le) f] using
        (tendsto_const_nhds (x := f t)).congr' hev.symm
    · have hev : (fun y ↦ Set.indicator (Set.Iic y) f t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hgt] with y hy
        exact Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hy)) f
      simpa [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgt)) f] using
        (tendsto_const_nhds (x := (0 : ℝ))).congr' hev.symm
  have htend := tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    hmeas hbd hint.norm hae_lim
  rw [setIntegral_indicator measurableSet_Iic,
    Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.mpr (lt_add_one x).le),
    ← realCdf_def] at htend
  refine htend.congr' ?_
  filter_upwards [Iio_mem_nhds (lt_add_one x)] with y hy
  rw [setIntegral_indicator measurableSet_Iic,
    Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.mpr hy.le), ← realCdf_def]

/-- **Fundamental theorem of calculus for `realCdf`:** if `f` is integrable on `ℝ` and
continuous at `x`, then `realCdf f` is differentiable at `x` with derivative `f x`. -/
theorem hasDerivAt_realCdf {f : ℝ → ℝ} (hf_int : Integrable f volume) {x : ℝ}
    (hcont : ContinuousAt f x) : HasDerivAt (realCdf f) (f x) x := by
  have heq : realCdf f = fun y ↦ realCdf f x + ∫ t in x..y, f t := by
    ext y
    rw [realCdf_def, realCdf_def]
    rcases le_total x y with hxy | hyx
    · have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hxy
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn,
        intervalIntegral.integral_of_le hxy]
    · have hunion : Set.Iic y ∪ Set.Ioc y x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hyx
      have hdisj : Disjoint (Set.Iic y) (Set.Ioc y x) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
      have hsplit : ∫ t in Set.Iic x, f t =
          (∫ t in Set.Iic y, f t) + ∫ t in Set.Ioc y x, f t := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx]
      linarith
  rw [heq]
  have hinter : IntervalIntegrable f volume x x := hf_int.intervalIntegrable
  have hd : HasDerivAt (fun y ↦ ∫ t in x..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hinter
      hf_int.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  simpa using hd.const_add (realCdf f x)

/-- The cumulative distribution function of any `L²(ℝ)` function is continuous on `ℝ`. -/
theorem continuous_realCdf_of_memLp {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    Continuous (realCdf f) := by
  by_cases hall : ∀ x : ℝ, IntegrableOn f (Set.Iic x) volume
  · exact continuous_realCdf_of_forall_integrableOn hall
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have hzero : realCdf f = fun _ ↦ 0 := by
      ext y
      have hnot : ¬ IntegrableOn f (Set.Iic y) volume := by
        intro hy
        rcases le_or_gt x₀ y with hxy | hyx
        · exact hx₀ (hy.mono_set (Set.Iic_subset_Iic.mpr hxy))
        · have : IsFiniteMeasure (volume.restrict (Set.Ioc y x₀)) := ⟨by simp⟩
          have hioc : IntegrableOn f (Set.Ioc y x₀) volume :=
            memLp_one_iff_integrable.mp ((hf2.restrict (Set.Ioc y x₀)).mono_exponent (by norm_num))
          have hunion : Set.Iic x₀ = Set.Iic y ∪ Set.Ioc y x₀ :=
            (Set.Iic_union_Ioc_eq_Iic hyx.le).symm
          exact hx₀ (hunion ▸ hy.union hioc)
      rw [realCdf_def, integral_undef hnot]
    rw [hzero]
    exact continuous_const

/-- The cumulative distribution function of any `L²(ℝ)` function is Borel measurable. -/
@[fun_prop]
theorem measurable_realCdf_of_memLp {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    Measurable (realCdf f) :=
  (continuous_realCdf_of_memLp hf2).measurable

/-- **Probability integral transform for expectations.** For any valid PDF `f` and any function
`g : ℝ → E` measurable on `[0, 1]`, substituting `z = realCdf f x` transforms the weighted
integral `∫ x, f x • g (realCdf f x)` into `∫ z in 0..1, g z`. -/
theorem integral_comp_realCdf_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} (hf : IsProbabilityDensity f) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∫ x, f x • g (realCdf f x) = ∫ z in (0 : ℝ)..1, g z := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  have hnull : NullSingletonClass (pdfMeasure f) := nullSingletonClass_pdfMeasure f
  have hmap : Measure.map (realCdf f) (pdfMeasure f) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    have hcongr : realCdf f = cdf (pdfMeasure f) :=
      funext fun x ↦ (cdf_pdfMeasure_eq_realCdf hf x).symm
    rw [hcongr]
    exact MeasureTheory.Measure.cdf_map_eq_volume_restrict (pdfMeasure f)
  have hg' : AEStronglyMeasurable g (Measure.map (realCdf f) (pdfMeasure f)) := by
    rw [hmap]
    exact hg
  calc
    ∫ x, f x • g (realCdf f x)
        = ∫ x, g (realCdf f x) ∂(pdfMeasure f) := by
          rw [pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
            hf.integrable.aemeasurable (ae_of_all _ hf.nonneg)]
    _ = ∫ z, g z ∂(Measure.map (realCdf f) (pdfMeasure f)) :=
          (integral_map (measurable_realCdf hf).aemeasurable hg').symm
    _ = ∫ z in Set.Icc (0 : ℝ) 1, g z := by rw [hmap]
    _ = ∫ z in (0 : ℝ)..1, g z := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- Scalar `ℝ`-valued probability integral transform for expectations. -/
theorem integral_comp_realCdf_mul_eq {f : ℝ → ℝ} (hf : IsProbabilityDensity f) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∫ x, g (realCdf f x) * f x = ∫ z in (0 : ℝ)..1, g z := by
  have h := integral_comp_realCdf_smul_eq hf hg
  simpa only [smul_eq_mul, mul_comm (f _)] using h

/-- **Probability integral transform on initial rays.** For any valid PDF `f`, any `x : ℝ`, and
any function `g : ℝ → ℝ` measurable on `[0, 1]`, integrating `g (realCdf f t) * f t` over
`(-∞, x]` equals `∫ z in 0..(realCdf f x), g z`. -/
theorem integral_Iic_comp_realCdf_mul_eq {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∫ t in Set.Iic x, g (realCdf f t) * f t = ∫ z in (0 : ℝ)..(realCdf f x), g z := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  let p : ℝ := realCdf f x
  let h : ℝ → ℝ := fun z ↦ Set.indicator (Set.Iic p) g z
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hg.indicator measurableSet_Iic
  have hae_plat : ∀ᵐ t ∂(pdfMeasure f), ¬ (x < t ∧ realCdf f x = realCdf f t) := by
    have h0 := MeasureTheory.Measure.ae_not_of_lt_of_cdf_eq (pdfMeasure f) x
    filter_upwards [h0] with t ht
    simpa only [cdf_pdfMeasure_eq_realCdf hf] using ht
  have hae_eq :
      (fun t ↦ Set.indicator (Set.Iic x) (fun s ↦ g (realCdf f s)) t) =ᵐ[pdfMeasure f]
        (fun t ↦ h (realCdf f t)) := by
    filter_upwards [hae_plat] with t ht
    simp only [h, p, Set.indicator_apply, Set.mem_Iic]
    by_cases htx : t ≤ x
    · have hle : realCdf f t ≤ realCdf f x := monotone_realCdf hf htx
      simp [htx, hle]
    · have hxt : x < t := lt_of_not_ge htx
      have hle : realCdf f x ≤ realCdf f t := monotone_realCdf hf hxt.le
      have hnotle : ¬ realCdf f t ≤ realCdf f x := fun hft ↦
        ht ⟨hxt, le_antisymm hle hft⟩
      simp [htx, hnotle]
  have hL :
      ∫ t in Set.Iic x, g (realCdf f t) * f t =
        ∫ t, h (realCdf f t) * f t := by
    rw [← integral_indicator measurableSet_Iic]
    have h1 :
        ∫ t, Set.indicator (Set.Iic x) (fun s ↦ g (realCdf f s) * f s) t =
          ∫ t, Set.indicator (Set.Iic x) (fun s ↦ g (realCdf f s)) t ∂(pdfMeasure f) := by
      rw [pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hf.integrable.aemeasurable (ae_of_all _ hf.nonneg)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Iic x <;> simp [ht, smul_eq_mul, mul_comm]
    have h2 :
        ∫ t, h (realCdf f t) ∂(pdfMeasure f) = ∫ t, h (realCdf f t) * f t := by
      rw [pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hf.integrable.aemeasurable (ae_of_all _ hf.nonneg)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [smul_eq_mul, mul_comm]
    exact h1.trans ((integral_congr_ae hae_eq).trans h2)
  rw [hL, integral_comp_realCdf_mul_eq hf hh_meas]
  have hp0 : 0 ≤ p := realCdf_nonneg hf x
  have hp1 : p ≤ 1 := realCdf_le_one hf x
  change ∫ z in (0 : ℝ)..1, h z = ∫ z in (0 : ℝ)..p, g z
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hp0]
  have hinter : Set.Iic p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 p := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hzp, hz0, _⟩ ↦ ⟨hz0, hzp⟩,
      fun ⟨hz0, hzp⟩ ↦ ⟨hzp, hz0, hzp.trans hp1⟩⟩
  simp only [h]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext z
  rw [Set.indicator_indicator, Set.inter_comm, hinter]

/-! ### Binary Shannon Entropy (`Real.binEntropy`) and Exponential Power Identities -/

private lemma exp_mul_log_add_mul_log {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (p * Real.log p + (1 - p) * Real.log (1 - p)) = p ^ p * (1 - p) ^ (1 - p) := by
  have h1 : Real.exp (p * Real.log p) = p ^ p := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · rw [Real.rpow_def_of_pos hp_pos, mul_comm]
  have h2 : Real.exp ((1 - p) * Real.log (1 - p)) = (1 - p) ^ (1 - p) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with hq0 | hq_pos
    · have hp_eq : p = 1 := by linarith
      subst hp_eq
      simp
    · rw [Real.rpow_def_of_pos hq_pos, mul_comm]
  rw [Real.exp_add, h1, h2]

/-- On `[0, 1]`, `exp (-Real.binEntropy p) = p ^ p * (1 - p) ^ (1 - p)` (including at the
endpoints `0` and `1` via `0 ^ 0 = 1` and `0 * log 0 = 0`). -/
theorem exp_neg_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-Real.binEntropy p) = p ^ p * (1 - p) ^ (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have hneg : -(-p * Real.log p + -(1 - p) * Real.log (1 - p)) =
      p * Real.log p + (1 - p) * Real.log (1 - p) := by
    ring
  rw [hneg, exp_mul_log_add_mul_log hp0 hp1]

/-- On `[0, 1]`, `exp (Real.binEntropy p) = (p ^ p * (1 - p) ^ (1 - p))⁻¹`. -/
theorem exp_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (Real.binEntropy p) = (p ^ p * (1 - p) ^ (1 - p))⁻¹ := by
  rw [← exp_neg_binEntropy hp0 hp1, ← Real.exp_neg, neg_neg]

/-- On `[0, 1]`, `1 / 2 ≤ p ^ p * (1 - p) ^ (1 - p)` by convexity of `t ↦ t * log t`. -/
theorem half_le_rpow_self_mul_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2 : ℝ) ≤ p ^ p * (1 - p) ^ (1 - p) := by
  have hconv := Real.convexOn_mul_log
  have hp_mem : p ∈ Set.Ici (0 : ℝ) := hp0
  have hq_mem : 1 - p ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hp1
  have hineq := @hconv.2 p hp_mem (1 - p) hq_mem (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (1 - p) = 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  rw [hmid] at hineq
  have hlog : -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by
    have hhalf : (1 / 2 : ℝ) * Real.log (1 / 2) = -(1 / 2 : ℝ) * Real.log 2 := by
      rw [one_div, Real.log_inv]
      ring
    simp only [smul_eq_mul] at hineq
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    exp_mul_log_add_mul_log hp0 hp1] at hexp
  linarith

/-- On `[0, 1]`, `p ^ p * (1 - p) ^ (1 - p) ≤ 1`. -/
theorem rpow_self_mul_one_sub_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ p * (1 - p) ^ (1 - p) ≤ 1 := by
  rw [← exp_neg_binEntropy hp0 hp1, Real.exp_le_one_iff, neg_nonpos]
  exact Real.binEntropy_nonneg hp0 hp1

/-- On `[0, 1]`, `0 < p ^ p * (1 - p) ^ (1 - p)`. -/
theorem rpow_self_mul_one_sub_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < p ^ p * (1 - p) ^ (1 - p) :=
  lt_of_lt_of_le (by norm_num) (half_le_rpow_self_mul_one_sub hp0 hp1)

private lemma measurable_rpow_self_mul_one_sub :
    Measurable fun p : ℝ ↦ p ^ p * (1 - p) ^ (1 - p) := by
  fun_prop

private lemma integrable_bounded_mul {m f : ℝ → ℝ} {C : ℝ} (hm : Measurable m)
    (hbd : ∀ x, ‖m x‖ ≤ C) (hf : Integrable f volume) :
    Integrable (fun x ↦ m x * f x) volume := by
  have hC : 0 ≤ C := (norm_nonneg (m 0)).trans (hbd 0)
  refine (hf.const_mul C).mono
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg (f x))

private lemma memLp_bounded_mul {m f : ℝ → ℝ} {C : ℝ} {p : ℝ≥0∞} (hm : Measurable m)
    (hbd : ∀ x, ‖m x‖ ≤ C) (hf : MemLp f p volume) :
    MemLp (fun x ↦ m x * f x) p volume := by
  refine (hf.norm.const_mul C).mono'
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg (f x))

/-! ### Type-I Derangetropy Functional -/

/-- **Type-I derangetropy functional**:
$$\rho[f](x) = \left(\frac{24}{\pi e}\right) \sin(\pi F(x))
F(x)^{F(x)} (1 - F(x))^{1 - F(x)} f(x),$$
where $F(x) = \int_{-\infty}^x f(t)\,dt$ is the cumulative distribution function of $f$. -/
def typeIDerangetropy (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
    (realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x) * f x

theorem typeIDerangetropy_def (f : ℝ → ℝ) (x : ℝ) :
    typeIDerangetropy f x =
      (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        (realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x) * f x := by
  rfl

/-- Entropy-exponential form of Type-I derangetropy:
$$\rho_f(x) = \left(\frac{24}{\pi e}\right) \sin(\pi F(x)) e^{-H_B(F(x))} f(x).$$ -/
theorem typeIDerangetropy_eq_exp_entropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    typeIDerangetropy f x =
      (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        Real.exp (-Real.binEntropy (realCdf f x)) * f x := by
  rw [typeIDerangetropy_def,
    exp_neg_binEntropy (realCdf_nonneg hf x) (realCdf_le_one hf x)]
  ring

/-- Type-I derangetropy of a valid PDF is everywhere nonnegative. -/
theorem typeIDerangetropy_nonneg {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    0 ≤ typeIDerangetropy f x := by
  rw [typeIDerangetropy_def]
  have hF0 : 0 ≤ realCdf f x := realCdf_nonneg hf x
  have hF1 : realCdf f x ≤ 1 := realCdf_le_one hf x
  have hsin : 0 ≤ Real.sin (Real.pi * realCdf f x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hF0)
      (mul_le_of_le_one_right Real.pi_pos.le hF1)
  have hrpow1 : 0 ≤ (realCdf f x) ^ (realCdf f x) := Real.rpow_nonneg hF0 _
  have hrpow2 : 0 ≤ (1 - realCdf f x) ^ (1 - realCdf f x) :=
    Real.rpow_nonneg (sub_nonneg.mpr hF1) _
  have hconst : 0 ≤ 24 / (Real.pi * Real.exp 1) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hconst hsin) hrpow1) hrpow2) (hf.nonneg x)

private lemma norm_typeIDerangetropy_kernel_le {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    ‖(24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))‖ ≤
      24 / (Real.pi * Real.exp 1) := by
  have hF0 : 0 ≤ realCdf f x := realCdf_nonneg hf x
  have hF1 : realCdf f x ≤ 1 := realCdf_le_one hf x
  have hsin_nn : 0 ≤ Real.sin (Real.pi * realCdf f x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hF0)
      (mul_le_of_le_one_right Real.pi_pos.le hF1)
  have hsin : Real.sin (Real.pi * realCdf f x) ≤ 1 := Real.sin_le_one _
  have hrpow : (realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x) ≤ 1 :=
    rpow_self_mul_one_sub_le_one hF0 hF1
  have hrpow_nn : 0 ≤ (realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x) :=
    mul_nonneg (Real.rpow_nonneg hF0 _) (Real.rpow_nonneg (sub_nonneg.mpr hF1) _)
  have hconst : 0 ≤ 24 / (Real.pi * Real.exp 1) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hconst hsin_nn) hrpow_nn)]
  calc
    (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))
        ≤ (24 / (Real.pi * Real.exp 1)) * 1 * 1 := by gcongr
    _ = 24 / (Real.pi * Real.exp 1) := by ring

/-- Pointwise bound $|\rho_f(x)| \le \frac{24}{\pi e} |f(x)|$ for any valid PDF `f`. -/
theorem norm_typeIDerangetropy_le {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    ‖typeIDerangetropy f x‖ ≤ (24 / (Real.pi * Real.exp 1)) * ‖f x‖ := by
  have hfun : typeIDerangetropy f x =
      ((24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) * f x := by
    rw [typeIDerangetropy_def]
    ring
  rw [hfun, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_typeIDerangetropy_kernel_le hf x) (norm_nonneg (f x))

/-- Type-I derangetropy of a valid PDF is Lebesgue integrable on `ℝ`. -/
theorem integrable_typeIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    Integrable (typeIDerangetropy f) volume := by
  have hfun : typeIDerangetropy f = fun x ↦
      ((24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) * f x := by
    ext x
    rw [typeIDerangetropy_def]
    ring
  rw [hfun]
  have hm : Measurable fun x ↦ (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
      ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x)) := by
    have hF : Measurable (realCdf f) := measurable_realCdf hf
    exact ((measurable_const.mul (Real.measurable_sin.comp (measurable_const.mul hF))).mul
      (measurable_rpow_self_mul_one_sub.comp hF))
  exact integrable_bounded_mul hm (norm_typeIDerangetropy_kernel_le hf) hf.integrable

/-- Type-I derangetropy preserves `L²(ℝ)` membership on probability densities. -/
theorem memLp_typeIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (hf2 : MemLp f 2 volume) :
    MemLp (typeIDerangetropy f) 2 volume := by
  have hfun : typeIDerangetropy f = fun x ↦
      ((24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) * f x := by
    ext x
    rw [typeIDerangetropy_def]
    ring
  rw [hfun]
  have hm : Measurable fun x ↦ (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
      ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x)) := by
    have hF : Measurable (realCdf f) := measurable_realCdf hf
    exact ((measurable_const.mul (Real.measurable_sin.comp (measurable_const.mul hF))).mul
      (measurable_rpow_self_mul_one_sub.comp hF))
  exact memLp_bounded_mul hm (norm_typeIDerangetropy_kernel_le hf) hf2

/-- The `L²(ℝ)` element induced by Type-I derangetropy on a square-integrable PDF. -/
def typeIDerangetropyToLp {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_typeIDerangetropy hf hf2).toLp (typeIDerangetropy f)

theorem typeIDerangetropyToLp_coe {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 (volume : Measure ℝ)) :
    (typeIDerangetropyToLp hf hf2 : ℝ → ℝ) =ᵐ[volume] typeIDerangetropy f :=
  MemLp.coeFn_toLp (memLp_typeIDerangetropy hf hf2)

/-! ### Type-II Derangetropy Functional -/

/-- **Type-II derangetropy functional**:
$$\tau[f](x) = \left(\frac{e}{\pi}\right)
\frac{\sin(\pi F(x))}{F(x)^{F(x)} (1 - F(x))^{1 - F(x)}} f(x),$$
where $F(x) = \int_{-\infty}^x f(t)\,dt$ is the cumulative distribution function of $f$. -/
def typeIIDerangetropy (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp 1 / Real.pi) *
    (Real.sin (Real.pi * realCdf f x) /
      ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) * f x

theorem typeIIDerangetropy_def (f : ℝ → ℝ) (x : ℝ) :
    typeIIDerangetropy f x =
      (Real.exp 1 / Real.pi) *
        (Real.sin (Real.pi * realCdf f x) /
          ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) * f x := by
  rfl

/-- Entropy-exponential form of Type-II derangetropy:
$$\tau_f(x) = \left(\frac{e}{\pi}\right) \sin(\pi F(x)) e^{H_B(F(x))} f(x).$$ -/
theorem typeIIDerangetropy_eq_exp_entropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    typeIIDerangetropy f x =
      (Real.exp 1 / Real.pi) * Real.sin (Real.pi * realCdf f x) *
        Real.exp (Real.binEntropy (realCdf f x)) * f x := by
  rw [typeIIDerangetropy_def,
    exp_binEntropy (realCdf_nonneg hf x) (realCdf_le_one hf x), div_eq_mul_inv]
  ring

/-- Type-II derangetropy of a valid PDF is everywhere nonnegative. -/
theorem typeIIDerangetropy_nonneg {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    0 ≤ typeIIDerangetropy f x := by
  rw [typeIIDerangetropy_def]
  have hF0 : 0 ≤ realCdf f x := realCdf_nonneg hf x
  have hF1 : realCdf f x ≤ 1 := realCdf_le_one hf x
  have hsin : 0 ≤ Real.sin (Real.pi * realCdf f x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hF0)
      (mul_le_of_le_one_right Real.pi_pos.le hF1)
  have hrpow_pos :
      0 < (realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x) :=
    rpow_self_mul_one_sub_pos hF0 hF1
  have hconst : 0 ≤ Real.exp 1 / Real.pi := by positivity
  exact mul_nonneg (mul_nonneg hconst (div_nonneg hsin hrpow_pos.le)) (hf.nonneg x)

private lemma norm_typeIIDerangetropy_kernel_le {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    ‖(Real.exp 1 / Real.pi) * (Real.sin (Real.pi * realCdf f x) /
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x)))‖ ≤
      2 * Real.exp 1 / Real.pi := by
  have hF0 : 0 ≤ realCdf f x := realCdf_nonneg hf x
  have hF1 : realCdf f x ≤ 1 := realCdf_le_one hf x
  have hsin_nn : 0 ≤ Real.sin (Real.pi * realCdf f x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hF0)
      (mul_le_of_le_one_right Real.pi_pos.le hF1)
  have hsin : Real.sin (Real.pi * realCdf f x) ≤ 1 := Real.sin_le_one _
  have hrpow_half :
      (1 / 2 : ℝ) ≤ (realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x) :=
    half_le_rpow_self_mul_one_sub hF0 hF1
  have hconst : 0 ≤ Real.exp 1 / Real.pi := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hconst (div_nonneg hsin_nn (by linarith)))]
  calc
    (Real.exp 1 / Real.pi) * (Real.sin (Real.pi * realCdf f x) /
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x)))
        ≤ (Real.exp 1 / Real.pi) * (1 / (1 / 2 : ℝ)) := by gcongr
    _ = 2 * Real.exp 1 / Real.pi := by ring

/-- Pointwise bound $|\tau_f(x)| \le \frac{2e}{\pi} |f(x)|$ for any valid PDF `f`. -/
theorem norm_typeIIDerangetropy_le {f : ℝ → ℝ} (hf : IsProbabilityDensity f) (x : ℝ) :
    ‖typeIIDerangetropy f x‖ ≤ (2 * Real.exp 1 / Real.pi) * ‖f x‖ := by
  rw [typeIIDerangetropy_def, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_typeIIDerangetropy_kernel_le hf x) (norm_nonneg (f x))

/-- Type-II derangetropy of a valid PDF is Lebesgue integrable on `ℝ`. -/
theorem integrable_typeIIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    Integrable (typeIIDerangetropy f) volume := by
  have hm : Measurable fun x ↦ (Real.exp 1 / Real.pi) *
      (Real.sin (Real.pi * realCdf f x) /
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) := by
    have hF : Measurable (realCdf f) := measurable_realCdf hf
    exact measurable_const.mul ((Real.measurable_sin.comp (measurable_const.mul hF)).div
      (measurable_rpow_self_mul_one_sub.comp hF))
  exact integrable_bounded_mul hm (norm_typeIIDerangetropy_kernel_le hf) hf.integrable

/-- Type-II derangetropy preserves `L²(ℝ)` membership on probability densities. -/
theorem memLp_typeIIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 volume) :
    MemLp (typeIIDerangetropy f) 2 volume := by
  have hm : Measurable fun x ↦ (Real.exp 1 / Real.pi) *
      (Real.sin (Real.pi * realCdf f x) /
        ((realCdf f x) ^ (realCdf f x) * (1 - realCdf f x) ^ (1 - realCdf f x))) := by
    have hF : Measurable (realCdf f) := measurable_realCdf hf
    exact measurable_const.mul ((Real.measurable_sin.comp (measurable_const.mul hF)).div
      (measurable_rpow_self_mul_one_sub.comp hF))
  exact memLp_bounded_mul hm (norm_typeIIDerangetropy_kernel_le hf) hf2

/-- The `L²(ℝ)` element induced by Type-II derangetropy on a square-integrable PDF. -/
def typeIIDerangetropyToLp {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_typeIIDerangetropy hf hf2).toLp (typeIIDerangetropy f)

theorem typeIIDerangetropyToLp_coe {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 (volume : Measure ℝ)) :
    (typeIIDerangetropyToLp hf hf2 : ℝ → ℝ) =ᵐ[volume] typeIIDerangetropy f :=
  MemLp.coeFn_toLp (memLp_typeIIDerangetropy hf hf2)

/-! ### Type-III Derangetropy Functional -/

/-- **Type-III derangetropy functional**:
$$\nu[f](x) = 2 \sin^2(\pi F(x)) f(x),$$
where $F(x) = \int_{-\infty}^x f(t)\,dt$. -/
def typeIIIDerangetropy (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * Real.sin (Real.pi * realCdf f x) ^ 2 * f x

theorem typeIIIDerangetropy_def (f : ℝ → ℝ) (x : ℝ) :
    typeIIIDerangetropy f x = 2 * Real.sin (Real.pi * realCdf f x) ^ 2 * f x := by
  rfl

/-- Type-III derangetropy of a nonnegative function is everywhere nonnegative. -/
theorem typeIIIDerangetropy_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ typeIIIDerangetropy f x := by
  rw [typeIIIDerangetropy_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hf x)

private lemma norm_typeIIIDerangetropy_kernel_le (f : ℝ → ℝ) (x : ℝ) :
    ‖2 * Real.sin (Real.pi * realCdf f x) ^ 2‖ ≤ 2 := by
  have hnn : 0 ≤ 2 * Real.sin (Real.pi * realCdf f x) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hsq : Real.sin (Real.pi * realCdf f x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  linarith

/-- Pointwise bound $|\nu_f(x)| \le 2 |f(x)|$ for any function `f : ℝ → ℝ`. -/
theorem norm_typeIIIDerangetropy_le (f : ℝ → ℝ) (x : ℝ) :
    ‖typeIIIDerangetropy f x‖ ≤ 2 * ‖f x‖ := by
  rw [typeIIIDerangetropy_def, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_typeIIIDerangetropy_kernel_le f x) (norm_nonneg (f x))

/-- Type-III derangetropy of any Lebesgue integrable function is Lebesgue integrable on `ℝ`. -/
theorem integrable_typeIIIDerangetropy {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (typeIIIDerangetropy f) volume := by
  have hcontF : Continuous (realCdf f) :=
    continuous_realCdf_of_forall_integrableOn fun _ ↦ hf.integrableOn
  have hm : Measurable fun x ↦ 2 * Real.sin (Real.pi * realCdf f x) ^ 2 :=
    measurable_const.mul
      ((Real.measurable_sin.comp (measurable_const.mul hcontF.measurable)).pow_const 2)
  exact integrable_bounded_mul hm (norm_typeIIIDerangetropy_kernel_le f) hf

/-- Type-III derangetropy maps any `L²(ℝ)` function to an `L²(ℝ)` function. -/
theorem memLp_typeIIIDerangetropy {f : ℝ → ℝ} (hf2 : MemLp f 2 volume) :
    MemLp (typeIIIDerangetropy f) 2 volume := by
  have hm : Measurable fun x ↦ 2 * Real.sin (Real.pi * realCdf f x) ^ 2 :=
    measurable_const.mul
      ((Real.measurable_sin.comp (measurable_const.mul (measurable_realCdf_of_memLp hf2))).pow_const
        2)
  exact memLp_bounded_mul hm (norm_typeIIIDerangetropy_kernel_le f) hf2

/-- The Type-III derangetropy functional as a self-map
$\nu : L^2(\mathbb{R}, \lambda) \to L^2(\mathbb{R}, \lambda)$. -/
def typeIIIDerangetropyLp (g : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_typeIIIDerangetropy (Lp.memLp g)).toLp (typeIIIDerangetropy (g : ℝ → ℝ))

theorem typeIIIDerangetropyLp_coe (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (typeIIIDerangetropyLp g : ℝ → ℝ) =ᵐ[volume] typeIIIDerangetropy (g : ℝ → ℝ) :=
  MemLp.coeFn_toLp (memLp_typeIIIDerangetropy (Lp.memLp g))

/-! ### Recursive Self-Referential Iterates -/

/-- Recursive `n`-th iterate $\rho_f^{(n)}$ of the Type-I derangetropy functional. -/
def typeIDerangetropyIter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => typeIDerangetropy (typeIDerangetropyIter f n)

@[simp]
theorem typeIDerangetropyIter_zero (f : ℝ → ℝ) :
    typeIDerangetropyIter f 0 = f := by
  rfl

@[simp]
theorem typeIDerangetropyIter_succ (f : ℝ → ℝ) (n : ℕ) :
    typeIDerangetropyIter f (n + 1) = typeIDerangetropy (typeIDerangetropyIter f n) := by
  rfl

/-- Recursive `n`-th iterate $\tau_f^{(n)}$ of the Type-II derangetropy functional. -/
def typeIIDerangetropyIter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => typeIIDerangetropy (typeIIDerangetropyIter f n)

@[simp]
theorem typeIIDerangetropyIter_zero (f : ℝ → ℝ) :
    typeIIDerangetropyIter f 0 = f := by
  rfl

@[simp]
theorem typeIIDerangetropyIter_succ (f : ℝ → ℝ) (n : ℕ) :
    typeIIDerangetropyIter f (n + 1) = typeIIDerangetropy (typeIIDerangetropyIter f n) := by
  rfl

/-- Recursive `n`-th iterate $\nu_f^{(n)}$ of the Type-III derangetropy functional. -/
def typeIIIDerangetropyIter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => typeIIIDerangetropy (typeIIIDerangetropyIter f n)

@[simp]
theorem typeIIIDerangetropyIter_zero (f : ℝ → ℝ) :
    typeIIIDerangetropyIter f 0 = f := by
  rfl

@[simp]
theorem typeIIIDerangetropyIter_succ (f : ℝ → ℝ) (n : ℕ) :
    typeIIIDerangetropyIter f (n + 1) = typeIIIDerangetropy (typeIIIDerangetropyIter f n) := by
  rfl

/-! ### Bridge Lemmas for Canonical `TauCeti.Probability.uniformPDFReal 0 1` -/

/-- Nonnegativity of `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem uniformPDFReal_zero_one_nonneg (x : ℝ) :
    0 ≤ uniformPDFReal 0 1 x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [uniformPDFReal_of_mem hx]
    norm_num
  · rw [uniformPDFReal_of_notMem hx]

/-- On `(0, 1)`, `TauCeti.Probability.uniformPDFReal 0 1 x = 1`. -/
theorem uniformPDFReal_zero_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    uniformPDFReal 0 1 x = 1 := by
  rw [uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
  norm_num

/-- On `(0, 1]`, `TauCeti.Probability.uniformPDFReal 0 1 x = 1`. -/
theorem uniformPDFReal_zero_one_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    uniformPDFReal 0 1 x = 1 := by
  rw [uniformPDFReal_of_mem hx]
  norm_num

/-- Outside `(0, 1]`, `TauCeti.Probability.uniformPDFReal 0 1 x = 0`. -/
theorem uniformPDFReal_zero_one_of_notMem_Ioc {x : ℝ} (hx : x ∉ Set.Ioc (0 : ℝ) 1) :
    uniformPDFReal 0 1 x = 0 :=
  uniformPDFReal_of_notMem hx

/-- The measure induced by `uniformPDFReal 0 1` equals `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem pdfMeasure_uniformPDFReal_zero_one :
    pdfMeasure (uniformPDFReal 0 1) = uniformMeasure 0 1 := by
  rw [pdfMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1
  ext x
  exact (TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x).symm

/-- Integrability of `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem integrable_uniformPDFReal_zero_one :
    Integrable (uniformPDFReal 0 1) volume := by
  refine TauCeti.Probability.integrable_of_eq_withDensity
    (pdfMeasure_uniformPDFReal_zero_one.symm)
    (TauCeti.Probability.measurable_uniformPDFReal.aemeasurable)
    (ae_of_all _ uniformPDFReal_zero_one_nonneg)

/-- Total integral `∫ x, uniformPDFReal 0 1 x = 1`. -/
theorem integral_uniformPDFReal_zero_one :
    ∫ x, uniformPDFReal 0 1 x = 1 := by
  have h1 : ∫ x, (1 : ℝ) ∂(uniformMeasure 0 1) = 1 := by simp
  rw [← pdfMeasure_uniformPDFReal_zero_one, pdfMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      TauCeti.Probability.measurable_uniformPDFReal.aemeasurable
      (ae_of_all _ uniformPDFReal_zero_one_nonneg)] at h1
  simpa only [smul_eq_mul, mul_one] using h1

/-- `TauCeti.Probability.uniformPDFReal 0 1` is a valid real PDF. -/
theorem isProbabilityDensity_uniformPDFReal_zero_one :
    IsProbabilityDensity (uniformPDFReal 0 1) :=
  ⟨uniformPDFReal_zero_one_nonneg, integrable_uniformPDFReal_zero_one,
    integral_uniformPDFReal_zero_one⟩

/-- `TauCeti.Probability.uniformPDFReal 0 1` lies in $L^2(\mathbb{R})$. -/
theorem memLp_uniformPDFReal_zero_one :
    MemLp (uniformPDFReal 0 1) 2 volume := by
  have hfun : uniformPDFReal 0 1 = Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℝ) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [uniformPDFReal_zero_one_of_mem_Ioc hx, Set.indicator_of_mem hx, Pi.one_apply]
    · rw [uniformPDFReal_zero_one_of_notMem_Ioc hx, Set.indicator_of_notMem hx]
  rw [hfun, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  exact memLp_const (1 : ℝ)

/-- Closed-form expression `realCdf (uniformPDFReal 0 1) x = max 0 (min x 1)` for
$x \in \mathbb{R}$. -/
theorem realCdf_uniformPDFReal_eq (x : ℝ) :
    realCdf (uniformPDFReal 0 1) x = max 0 (min x 1) := by
  rw [← cdf_pdfMeasure_eq_realCdf isProbabilityDensity_uniformPDFReal_zero_one x,
    pdfMeasure_uniformPDFReal_zero_one, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
  split_ifs with hx0 hx1
  · rw [min_eq_left (hx0.trans zero_le_one), max_eq_left hx0]
  · rw [min_eq_right hx1, max_eq_right zero_le_one]
  · push Not at hx0 hx1
    rw [min_eq_left hx1.le, max_eq_right hx0.le]
    simp only [sub_zero, div_one]

/-- For $x \le 0$, the $\mathrm{Uniform}(0, 1)$ CDF equals `0`. -/
theorem realCdf_uniformPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    realCdf (uniformPDFReal 0 1) x = 0 := by
  rw [realCdf_uniformPDFReal_eq, min_eq_left (hx.trans zero_le_one), max_eq_left hx]

/-- For $x \in [0, 1]$, the $\mathrm{Uniform}(0, 1)$ CDF equals `x`. -/
theorem realCdf_uniformPDFReal_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    realCdf (uniformPDFReal 0 1) x = x := by
  rw [realCdf_uniformPDFReal_eq, min_eq_left hx1, max_eq_right hx0]

/-- For $1 \le x$, the $\mathrm{Uniform}(0, 1)$ CDF equals `1`. -/
theorem realCdf_uniformPDFReal_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    realCdf (uniformPDFReal 0 1) x = 1 := by
  rw [realCdf_uniformPDFReal_eq, min_eq_right hx, max_eq_right zero_le_one]

/-- Any random variable `X` with law `TauCeti.Probability.uniformMeasure 0 1` has CDF equal to
`realCdf (uniformPDFReal 0 1)`. -/
theorem cdf_hasLaw_uniformMeasure_eq_realCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) (x : ℝ) :
    cdf (Measure.map X P) x = realCdf (uniformPDFReal 0 1) x :=
  cdf_map_eq_realCdf isProbabilityDensity_uniformPDFReal_zero_one
    (hX.map_eq.trans pdfMeasure_uniformPDFReal_zero_one.symm) x

end Papers.arxiv_2504_14605
