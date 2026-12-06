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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_14605.Defs
public import Papers.arxiv_2504_14605.SpectralCharFun

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Hypothesis Necessity Counterexamples for Mass-Normalized Spectral Convergence

This file formalizes explicit $L^2(\mathbb{R})$ probability density counterexamples demonstrating
the necessity of each hypothesis added in the repaired Theorem 8
(`Papers.«arxiv-2504.14605».SpectralConvergence`) of Masoud Ataei and Xiaogang Wang, *Generalized
Derangetropy Functionals for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy*
27(6), 2025, 608):

1. **Support in $[0, 1]$** (`uniformPDFReal 0 2`): smooth and positive at $1 / 2$ with median $1$,
   yet $\sin^2(\pi x)$ has two equal global maxima at $1 / 2$ and $3 / 2$, keeping
   $\mathrm{Var}(X_n) \ge 1 / 4$ and preventing Gaussian convergence for every centering $m$.
2. **Centering at $1 / 2$ vs. asymmetric median $m \ne 1 / 2$** (`linearUnitPDF`,
   $f_0(x) = 2x \mathbf{1}_{[0, 1]}(x)$): supported on $[0, 1]$, smooth and positive at $1 / 2$,
   with median $m = 1 / \sqrt{2} \ne 1 / 2$, where $X_n$ concentrates around $1 / 2$ rather than
   $m$.
3. **Strict positivity $0 < f_0(1 / 2)$** (`quadZeroHalfPDF`,
   $f_0(x) = 12(x - 1/2)^2 \mathbf{1}_{[0, 1]}(x)$): supported on $[0, 1]$, smooth at $1 / 2$,
   symmetric with median $1 / 2$, and vanishing at $1 / 2$, yielding a non-Gaussian bimodal limit.
4. **Continuity of $f_0$ at $1 / 2$** (`stepJumpHalfPDF`,
   $f_0(x) = 2\mathbf{1}_{[1/4, 1/2]}(x) + \mathbf{1}_{(1/2, 1]}(x)$): supported on $[0, 1]$,
   positive at $1 / 2$, with median $1 / 2$ and a jump discontinuity at $1 / 2$, yielding an
   asymmetric two-piece Gaussian limit with negative-half-line mass $2 / 3 \ne 1 / 2$.

Every result is proved under standard Lean axioms.

## Main declarations

- **Support outside `[0, 1]`**: `memLp_uniformPDFReal_zero_two`,
  `realCdf_uniformPDFReal_zero_two_one`,
  `quarter_le_variance_normalizedSpectralPDF_uniform_zero_two`, and
  `not_tendsto_spectral_uniform_zero_two`.
- **Asymmetric median `m ≠ 1 / 2`**: `linearUnitPDF`, `isProbabilityDensity_linearUnitPDF`,
  `memLp_linearUnitPDF`, `realCdf_linearUnitPDF_inv_sqrt_two`, and
  `not_tendsto_charFun_rescaled_linearUnitPDF_at_median`.
- **Vanishing density `f₀(1 / 2) = 0`**: `quadZeroHalfPDF`, `isProbabilityDensity_quadZeroHalfPDF`,
  `memLp_quadZeroHalfPDF`, `realCdf_quadZeroHalfPDF_half`, and
  `not_tendsto_charFun_rescaled_quadZeroHalfPDF`.
- **Discontinuity at `1 / 2`**: `stepJumpHalfPDF`, `isProbabilityDensity_stepJumpHalfPDF`,
  `memLp_stepJumpHalfPDF`, `realCdf_stepJumpHalfPDF_half`, and
  `not_tendsto_charFun_rescaled_stepJumpHalfPDF`.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 4.3, Theorem 8 (lines 592–607): `not_tendsto_spectral_uniform_zero_two`,
    `not_tendsto_charFun_rescaled_linearUnitPDF_at_median`,
    `not_tendsto_charFun_rescaled_quadZeroHalfPDF`,
    `not_tendsto_charFun_rescaled_stepJumpHalfPDF`.

## Formalization notes

- Section 4.3, Theorem 8 (`main.tex`, lines 592–607) omits the support condition
  $\mathrm{supp}(f_0) \subseteq [0, 1]$, centers $\widetilde{X}_n$ at the median $m$ rather than
  $1 / 2$ when $m \ne 1 / 2$, and omits continuity and positivity of $f_0$ at $1 / 2$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2504_14605

private lemma memLp_two_of_isProbabilityDensity_le {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    {M : ℝ} (hle : ∀ x, f x ≤ M) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.integrable.aestronglyMeasurable).mpr ?_
  refine (hf.integrable.const_mul M).mono' (hf.integrable.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hle x) (hf.nonneg x)

private lemma one_sub_sq_div_two_le_sin_pi (x : ℝ) :
    1 - (Real.pi * (x - 1 / 2)) ^ 2 / 2 ≤ Real.sin (Real.pi * x) := by
  have hsin_eq : Real.sin (Real.pi * x) = Real.cos (Real.pi * (x - 1 / 2)) := by
    rw [show Real.pi * x = Real.pi * (x - 1 / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have h2 := Real.cos_two_mul' (Real.pi * (x - 1 / 2) / 2)
  rw [show 2 * (Real.pi * (x - 1 / 2) / 2) = Real.pi * (x - 1 / 2) by ring] at h2
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * (x - 1 / 2) / 2)
  have habs : |Real.sin (Real.pi * (x - 1 / 2) / 2)| ≤ |Real.pi * (x - 1 / 2) / 2| :=
    Real.abs_sin_le_abs
  linarith [sq_abs (Real.sin (Real.pi * (x - 1 / 2) / 2)),
    sq_abs (Real.pi * (x - 1 / 2) / 2), mul_self_le_mul_self (abs_nonneg _) habs]

/-! ### Hypothesis Necessity Counterexamples for Mass-Normalized Spectral Convergence -/

private lemma sin_pi_add_one_pow_two_mul (x : ℝ) (n : ℕ) :
    Real.sin (Real.pi * (x + 1)) ^ (2 * n) = Real.sin (Real.pi * x) ^ (2 * n) := by
  rw [show Real.pi * (x + 1) = Real.pi * x + Real.pi by ring, Real.sin_add_pi,
    pow_mul, neg_sq, ← pow_mul]

private lemma pdfMeasure_normalizedSpectralPDF_measureReal {f₀ : ℝ → ℝ}
    (hf₀ : IsProbabilityDensity f₀) {n : ℕ} (hpos : 0 < spectralMass f₀ n) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (pdfMeasure (normalizedSpectralPDF f₀ n)).real A =
      (∫ x in A, Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) / spectralMass f₀ n := by
  have hfn := isProbabilityDensity_normalizedSpectralPDF hf₀ hpos
  have hprob := isProbabilityMeasure_pdfMeasure hfn
  rw [← integral_indicator_one hA, pdfMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      hfn.integrable.aemeasurable (ae_of_all _ hfn.nonneg)]
  have hcongr : (fun x : ℝ ↦ normalizedSpectralPDF f₀ n x • Set.indicator A 1 x) =
      Set.indicator A (fun x ↦ (Real.sin (Real.pi * x) ^ (2 * n) * f₀ x) /
        spectralMass f₀ n) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx, normalizedSpectralPDF_def]
  rw [hcongr, integral_indicator hA, integral_div]

private lemma tendsto_measureReal_of_tendsto_charFun_gaussian {ν : ℕ → Measure ℝ}
    (hprob : ∀ n, IsProbabilityMeasure (ν n))
    (hcf : ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ charFun (ν n) t) atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))))
    {E : Set ℝ} (hbdry : (frontier E).Finite) :
    Tendsto (fun n : ℕ ↦ (ν n).real E) atTop (𝓝 ((gaussianReal 0 1).real E)) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n ↦ @Measure.toProbabilityMeasure ℝ _ (ν n) (hprob n)
  let G : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  have hP : Tendsto P atTop (𝓝 G) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    have hg : charFun (G : Measure ℝ) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
      rw [Measure.coe_toProbabilityMeasure, charFun_gaussianReal]; simp [neg_div]
    simpa only [P, Measure.coe_toProbabilityMeasure, hg] using hcf t
  have hnull : G (frontier E) = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [ProbabilityMeasure.null_iff_toMeasure_null, Measure.coe_toProbabilityMeasure]
    exact hbdry.measure_zero (gaussianReal 0 1)
  have hE := (NNReal.continuous_coe.tendsto (G E)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hP hnull)
  simpa only [Function.comp_def, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, P, G,
    Measure.coe_toProbabilityMeasure] using hE

private lemma gaussianReal_zero_one_measureReal_Iic_Ici :
    (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 ∧
      (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h0 : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by simp [Measure.real_def]
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hsym : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have hm := congr_arg (fun μ : Measure ℝ ↦ μ.real (Set.Iic 0)) hmap
    rw [map_measureReal_apply measurable_neg measurableSet_Iic,
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 by ext x; simp] at hm
    exact hm.symm
  have hcompl := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := Set.Iic (0 : ℝ)) measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ] at hcompl
  have hunion : (gaussianReal 0 1).real (Set.Ici 0) =
      (gaussianReal 0 1).real ({0} : Set ℝ) + (gaussianReal 0 1).real (Set.Ioi 0) := by
    rw [← measureReal_union (by simp) measurableSet_Ioi]
    congr 1; ext x; simp [le_iff_eq_or_lt]
  constructor <;> linarith

private lemma isProbabilityMeasure_rescaled_map {f₀ : ℝ → ℝ} (hf₀ : IsProbabilityDensity f₀)
    {n : ℕ} (hpos : 0 < spectralMass f₀ n) (m : ℝ) :
    IsProbabilityMeasure ((pdfMeasure (normalizedSpectralPDF f₀ n)).map
      (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m))) := by
  have := isProbabilityMeasure_pdfMeasure (isProbabilityDensity_normalizedSpectralPDF hf₀ hpos)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun x : ℝ ↦
    Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m)).aemeasurable).mpr inferInstance

private lemma isProbabilityDensity_of_Icc_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) (hint1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    IsProbabilityDensity (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0) := by
  let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0
  have heq : f = Set.indicator (Set.Icc (0 : ℝ) 1) g := by ext x; simp [f, Set.indicator]
  have hint : Integrable f volume := by
    rw [heq]; exact hg.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine isProbabilityDensity_iff.mpr ⟨fun x ↦ by split_ifs with h; exacts [hnn x h, le_rfl],
    hint, ?_⟩
  change ∫ x : ℝ, f x = 1
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, hint1]

private lemma spectralMass_uniformPDFReal_zero_one_eq (n : ℕ) :
    spectralMass (uniformPDFReal 0 1) n = ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ (2 * n) := by
  rw [spectralMass_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_indicator measurableSet_Ioc]
  congr 1; ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, uniformPDFReal_zero_one_of_mem_Ioc hx, mul_one]
  · rw [Set.indicator_of_notMem hx, uniformPDFReal_zero_one_of_notMem_Ioc hx, mul_zero]

private lemma isProbabilityDensity_uniformPDFReal_zero_two :
    IsProbabilityDensity (uniformPDFReal 0 2) := by
  have heq : uniformPDFReal 0 2 = Set.indicator (Set.Ioc (0 : ℝ) 2) (fun _ ↦ (1 / 2 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hx, uniformPDFReal_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx, uniformPDFReal_of_notMem hx]
  refine isProbabilityDensity_iff.mpr ⟨fun x ↦ ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
    · rw [uniformPDFReal_of_mem hx]; norm_num
    · rw [uniformPDFReal_of_notMem hx]
  · rw [heq]
    exact (integrableOn_const (C := (1 / 2 : ℝ)) (hs := by simp)).integrable_indicator
      measurableSet_Ioc
  · rw [heq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioc]
    norm_num

/-- The uniform density `uniformPDFReal 0 2` on `(0, 2]` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_uniformPDFReal_zero_two :
    MemLp (uniformPDFReal 0 2) 2 volume := by
  refine memLp_two_of_isProbabilityDensity_le isProbabilityDensity_uniformPDFReal_zero_two
    (M := 1 / 2) fun x ↦ ?_
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
  · rw [uniformPDFReal_of_mem hx]; norm_num
  · rw [uniformPDFReal_of_notMem hx]; norm_num

/-- For `uniformPDFReal 0 2`, the cumulative distribution function at `1` equals `1 / 2`. -/
theorem realCdf_uniformPDFReal_zero_two_one :
    realCdf (uniformPDFReal 0 2) 1 = 1 / 2 := by
  have hmeas : pdfMeasure (uniformPDFReal 0 2) = uniformMeasure 0 2 := by
    rw [pdfMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; ext x; exact (TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x).symm
  rw [← cdf_pdfMeasure_eq_realCdf isProbabilityDensity_uniformPDFReal_zero_two, hmeas,
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma spectralMass_uniformPDFReal_zero_two (n : ℕ) :
    spectralMass (uniformPDFReal 0 2) n = spectralMass (uniformPDFReal 0 1) n := by
  have h2 : spectralMass (uniformPDFReal 0 2) n =
      ∫ x in (0 : ℝ)..2, (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ (2 * n) := by
    rw [spectralMass_def, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hx, uniformPDFReal_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, uniformPDFReal_of_notMem hx]; ring
  have hcont : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ (2 * n)) := by
    fun_prop
  rw [h2, spectralMass_uniformPDFReal_zero_one_eq,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ (2 * n)) 1 (a := (0 : ℝ)) (b := 1)
  have heq : (∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.sin (Real.pi * (x + 1)) ^ (2 * n)) =
      ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.sin (Real.pi * x) ^ (2 * n) := by
    congr 1; ext x; rw [sin_pi_add_one_pow_two_mul]
  rw [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hshift
  rw [← hshift, heq, intervalIntegral.integral_const_mul]; linarith

/-- For every `n : ℕ`, the mass-normalized `n`-th spectral density of `uniformPDFReal 0 2` has
variance bounded below by `1 / 4`. -/
theorem quarter_le_variance_normalizedSpectralPDF_uniform_zero_two (n : ℕ) :
    1 / 4 ≤ variance id (pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 2) n)) := by
  let f₀ := uniformPDFReal 0 2
  let Z := spectralMass f₀ n
  have hZ_eq : Z = spectralMass (uniformPDFReal 0 1) n := spectralMass_uniformPDFReal_zero_two n
  have hpos : 0 < Z := by rw [hZ_eq]; exact spectralMass_uniformPDFReal_pos n
  have hfn := isProbabilityDensity_normalizedSpectralPDF
    isProbabilityDensity_uniformPDFReal_zero_two hpos
  rw [variance_eq_integral aemeasurable_id]; dsimp only [id_eq]
  set c : ℝ := ∫ x : ℝ, x ∂(pdfMeasure (normalizedSpectralPDF f₀ n))
  rw [pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    hfn.integrable.aemeasurable (ae_of_all _ hfn.nonneg)]
  have hnum : (∫ x : ℝ, normalizedSpectralPDF f₀ n x • (x - c) ^ 2) =
      (∫ x in (0 : ℝ)..2, (1 / 2 : ℝ) * (x - c) ^ 2 * Real.sin (Real.pi * x) ^ (2 * n)) / Z := by
    have hcongr : (fun x : ℝ ↦ normalizedSpectralPDF f₀ n x • (x - c) ^ 2) =
        fun x ↦ Set.indicator (Set.Ioc (0 : ℝ) 2)
          (fun x ↦ (1 / 2 : ℝ) * (x - c) ^ 2 * Real.sin (Real.pi * x) ^ (2 * n)) x / Z := by
      ext x; rw [normalizedSpectralPDF_def, smul_eq_mul]
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hx]; dsimp only [f₀]; rw [uniformPDFReal_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx]; dsimp only [f₀]; rw [uniformPDFReal_of_notMem hx]; ring
    rw [hcongr, integral_div, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnum, le_div_iff₀ hpos]
  have hcont : Continuous
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2 * Real.sin (Real.pi * x) ^ (2 * n)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2 * Real.sin (Real.pi * x) ^ (2 * n)) 1
    (a := (0 : ℝ)) (b := 1)
  rw [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hshift
  rw [← hshift, ← intervalIntegral.integral_add (hcont.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 / 2 : ℝ) * (x + 1 - c) ^ 2 * Real.sin (Real.pi * (x + 1)) ^ (2 * n)).intervalIntegrable
      0 1)]
  rw [show (1 / 4 : ℝ) * Z = ∫ x in (0 : ℝ)..1, (1 / 4 : ℝ) * Real.sin (Real.pi * x) ^ (2 * n) by
    rw [hZ_eq, spectralMass_uniformPDFReal_zero_one_eq, intervalIntegral.integral_const_mul]]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 / 4 : ℝ) * Real.sin (Real.pi * x) ^ (2 * n)).intervalIntegrable 0 1)
    ((hcont.add (by fun_prop)).intervalIntegrable 0 1) fun x _ ↦ ?_
  rw [sin_pi_add_one_pow_two_mul]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) ^ (2 * n) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hquad : (1 / 2 : ℝ) ≤ (x - c) ^ 2 + (x + 1 - c) ^ 2 := by
    nlinarith [sq_nonneg (x - c + 1 / 2)]
  nlinarith

/-- On `uniformPDFReal 0 2` (smooth and positive at `1 / 2`, supported outside `[0, 1]`),
variance collapse fails and rescaled characteristic functions fail to converge to a standard
Gaussian for every centering constant `m : ℝ`. -/
theorem not_tendsto_spectral_uniform_zero_two :
    ContinuousAt (uniformPDFReal 0 2) (1 / 2) ∧
      0 < uniformPDFReal 0 2 (1 / 2) ∧
      ¬ (∀ x ∉ Set.Icc (0 : ℝ) 1, uniformPDFReal 0 2 x = 0) ∧
      ¬ Tendsto
        (fun n : ℕ ↦ variance id (pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 2) n)))
        atTop (𝓝 0) ∧
      ∀ m : ℝ, ¬ ∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ charFun ((pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 2) n)).map
          (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m))) t)
        atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  have hev : uniformPDFReal 0 2 =ᶠ[𝓝 (1 / 2)] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2)] with x hx
    rw [uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]; norm_num
  refine ⟨continuousAt_const.congr hev.symm,
    by rw [uniformPDFReal_of_mem ⟨by norm_num, by norm_num⟩]; norm_num,
    fun h ↦ by have h3 := h (3 / 2) (by simp; norm_num); rw [uniformPDFReal_of_mem
      ⟨by norm_num, by norm_num⟩] at h3; norm_num at h3,
    fun hvar ↦ by
      linarith [ge_of_tendsto hvar
        (Eventually.of_forall quarter_le_variance_normalizedSpectralPDF_uniform_zero_two)],
    fun m hcf ↦ ?_⟩
  let t : ℝ := (Real.sqrt 2)⁻¹
  let k : ℕ → ℕ := fun j ↦ (2 * j + 1) ^ 2
  have hk : Tendsto k atTop atTop :=
    StrictMono.tendsto_atTop fun a b hab ↦ by dsimp [k]; nlinarith
  have hsub := (hcf t).comp hk
  have hzero : ∀ j : ℕ,
      charFun ((pdfMeasure (normalizedSpectralPDF (uniformPDFReal 0 2) (k j))).map
        (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (k j : ℝ)) * (x - m))) t = 0 := by
    intro j
    let n := k j
    let Z := spectralMass (uniformPDFReal 0 2) n
    have hpos : 0 < Z := by
      dsimp only [Z]; rw [spectralMass_uniformPDFReal_zero_two]
      exact spectralMass_uniformPDFReal_pos n
    have hfn := isProbabilityDensity_normalizedSpectralPDF
      isProbabilityDensity_uniformPDFReal_zero_two hpos
    rw [charFun_apply_real, integral_map (by fun_prop : Measurable fun x : ℝ ↦
        Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m)).aemeasurable (by fun_prop),
      pdfMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
        hfn.integrable.aemeasurable (ae_of_all _ hfn.nonneg)]
    have hs : t * Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) = (2 * (j : ℝ) + 1) * Real.pi := by
      dsimp only [t, n, k]
      have hnn : 0 ≤ Real.pi * (2 * (j : ℝ) + 1) := by positivity
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show 2 * Real.pi ^ 2 * (2 * (j : ℝ) + 1) ^ 2 =
          2 * (Real.pi * (2 * (j : ℝ) + 1)) ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hnn]
      field_simp [(by positivity : Real.sqrt 2 ≠ 0)]
    let h : ℝ → ℂ := fun x ↦ ((1 / 2 : ℝ) : ℂ) * (Real.sin (Real.pi * x) ^ (2 * n) : ℂ) *
      Complex.exp ((((2 * (j : ℝ) + 1) * Real.pi * (x - m) : ℝ) : ℂ) * Complex.I)
    have hcongr : (fun x : ℝ ↦ normalizedSpectralPDF (uniformPDFReal 0 2) n x •
        Complex.exp ((t : ℂ) * ((Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m) : ℝ) : ℂ) *
          Complex.I)) = fun x ↦ Set.indicator (Set.Ioc (0 : ℝ) 2) h x / (Z : ℂ) := by
      ext x; rw [normalizedSpectralPDF_def, Complex.real_smul, Complex.ofReal_div]
      have harg : (t : ℂ) * ((Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - m) : ℝ) : ℂ) =
          (((2 * (j : ℝ) + 1) * Real.pi * (x - m) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_assoc, hs]
      rw [harg]
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hx, uniformPDFReal_of_mem hx]; dsimp only [h]; push_cast; ring
      · rw [Set.indicator_of_notMem hx, uniformPDFReal_of_notMem hx]; simp
    rw [hcongr, integral_div, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hcont : Continuous h := by dsimp only [h]; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)]
    have hshift := intervalIntegral.integral_comp_add_right h 1 (a := (0 : ℝ)) (b := 1)
    rw [show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hshift
    have hneg : ∀ x : ℝ, h (x + 1) = -h x := fun x ↦ by
      dsimp only [h]
      have hs1 := sin_pi_add_one_pow_two_mul x n
      have hs_c : (Real.sin (Real.pi * (x + 1)) : ℂ) ^ (2 * n) =
          (Real.sin (Real.pi * x) : ℂ) ^ (2 * n) := by exact_mod_cast hs1
      have hexp : Complex.exp ((((2 * (j : ℝ) + 1) * Real.pi * (x + 1 - m) : ℝ) : ℂ) *
          Complex.I) = -Complex.exp ((((2 * (j : ℝ) + 1) * Real.pi * (x - m) : ℝ) : ℂ) *
          Complex.I) := by
        rw [show (((2 * (j : ℝ) + 1) * Real.pi * (x + 1 - m) : ℝ) : ℂ) * Complex.I =
            (((2 * (j : ℝ) + 1) * Real.pi * (x - m) : ℝ) : ℂ) * Complex.I +
              ((j : ℕ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
          Complex.exp_pi_mul_I, one_pow, one_mul, mul_neg_one]
      rw [hs_c, hexp]; ring
    rw [← hshift]; simp_rw [hneg, intervalIntegral.integral_neg, add_neg_cancel, zero_div]
  simp_rw [Function.comp_def, hzero] at hsub
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique hsub tendsto_const_nhds)

/-- Asymmetric linear density $f_0(x) = 2x \mathbf{1}_{[0, 1]}(x)$ on $[0, 1]$. -/
def linearUnitPDF (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 2 * x else 0

/-- `linearUnitPDF` is a valid probability density function. -/
theorem isProbabilityDensity_linearUnitPDF : IsProbabilityDensity linearUnitPDF :=
  isProbabilityDensity_of_Icc_continuous (by fun_prop) (fun x hx ↦ by linarith [hx.1]) (by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2)
      (fun x _ ↦ by convert (hasDerivAt_id' x).pow 2 using 1; ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable 0 1)]; norm_num)

/-- `linearUnitPDF` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_linearUnitPDF : MemLp linearUnitPDF 2 volume :=
  memLp_two_of_isProbabilityDensity_le isProbabilityDensity_linearUnitPDF (M := 2) fun x ↦ by
    dsimp [linearUnitPDF]; split_ifs with h; exacts [by linarith [h.2], by norm_num]

/-- The median of `linearUnitPDF` is `1 / Real.sqrt 2`
(`realCdf linearUnitPDF (1 / √2) = 1 / 2`). -/
theorem realCdf_linearUnitPDF_inv_sqrt_two :
    realCdf linearUnitPDF (1 / Real.sqrt 2) = 1 / 2 := by
  have h1 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have h2 : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀
    (Real.one_le_sqrt.mpr (by norm_num)) (by positivity)
  have heq : Set.indicator (Set.Iic (1 / Real.sqrt 2)) linearUnitPDF =
      Set.indicator (Set.Icc (0 : ℝ) (1 / Real.sqrt 2)) (fun x ↦ 2 * x) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / Real.sqrt 2)
    · rw [Set.indicator_of_mem hx.2, Set.indicator_of_mem hx, linearUnitPDF,
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx.1, hx.2.trans h2⟩).elim)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hle : x ≤ 1 / Real.sqrt 2
      · rw [Set.indicator_of_mem hle, linearUnitPDF,
          ite_eq_right_iff.mpr (fun hm ↦ (hx ⟨hm.1, hle⟩).elim)]
      · rw [Set.indicator_of_notMem hle]
  rw [realCdf_def, ← integral_indicator measurableSet_Iic, heq,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2)
      (fun x _ ↦ by convert (hasDerivAt_id' x).pow 2 using 1; ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable 0 (1 / Real.sqrt 2)),
    div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- On `linearUnitPDF` (supported on `[0, 1]`, continuous and positive at `1 / 2`, with asymmetric
median `1 / Real.sqrt 2 ≠ 1 / 2`), centering at the median fails both $L^2$ collapse to the median
and Gaussian characteristic-function convergence. -/
theorem not_tendsto_charFun_rescaled_linearUnitPDF_at_median :
    (∀ x ∉ Set.Icc (0 : ℝ) 1, linearUnitPDF x = 0) ∧
      ContinuousAt linearUnitPDF (1 / 2) ∧
      0 < linearUnitPDF (1 / 2) ∧
      1 / Real.sqrt 2 ≠ 1 / 2 ∧
      ¬ Tendsto
        (fun n : ℕ ↦ ∫ x : ℝ, (x - 1 / Real.sqrt 2) ^ 2
          ∂(pdfMeasure (normalizedSpectralPDF linearUnitPDF n)))
        atTop (𝓝 0) ∧
      ¬ ∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ charFun ((pdfMeasure (normalizedSpectralPDF linearUnitPDF n)).map
          (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / Real.sqrt 2))) t)
        atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  have hev : linearUnitPDF =ᶠ[𝓝 (1 / 2)] fun x ↦ 2 * x := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1.le, hx.2.le⟩).elim
  have hcont : ContinuousAt linearUnitPDF (1 / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 * x).continuousAt.congr hev.symm
  have hpos_half : 0 < linearUnitPDF (1 / 2) := by
    rw [linearUnitPDF, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by norm_num, by norm_num⟩).elim)]
    norm_num
  have hsqrt_gt : (11 / 16 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by positivity), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 16),
      ← Real.sqrt_mul (by norm_num)]
    have h12 : ((11 / 16 : ℝ) ^ 2 * 2) < 1 ^ 2 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) h12
  let r₁ := Real.sin (Real.pi * (7 / 16))
  let r₂ := Real.sin (Real.pi * (3 / 8))
  have hr₂_pos : 0 < r₂ := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by nlinarith [Real.pi_pos])
  have hr_lt : r₂ < r₁ := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans hr_lt
  have htail : Tendsto (fun n : ℕ ↦
      (pdfMeasure (normalizedSpectralPDF linearUnitPDF n)).real (Set.Ici (5 / 8)))
      atTop (𝓝 0) := by
    have hbd : ∀ n : ℕ,
        (pdfMeasure (normalizedSpectralPDF linearUnitPDF n)).real (Set.Ici (5 / 8)) ≤
          (128 / 7 : ℝ) * (r₂ ^ 2 / r₁ ^ 2) ^ n := fun n ↦ by
      have hZ_pos :=
        spectralMass_pos_of_continuousAt_half isProbabilityDensity_linearUnitPDF hcont hpos_half n
      rw [pdfMeasure_normalizedSpectralPDF_measureReal isProbabilityDensity_linearUnitPDF hZ_pos
        measurableSet_Ici]
      have hg_int := integrable_sin_pow_two_mul_mul isProbabilityDensity_linearUnitPDF.integrable n
      have hZ_lb : (7 / 128 : ℝ) * (r₁ ^ 2) ^ n ≤ spectralMass linearUnitPDF n := by
        let S := Set.Icc (7 / 16 : ℝ) (1 / 2)
        have hS : ∀ x ∈ S, (7 / 8 : ℝ) * (r₁ ^ 2) ^ n ≤
            Real.sin (Real.pi * x) ^ (2 * n) * linearUnitPDF x := fun x hx ↦ by
          have hsin : r₁ ≤ Real.sin (Real.pi * x) := Real.strictMonoOn_sin.monotoneOn
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
            (by nlinarith [Real.pi_pos, hx.1])
          rw [linearUnitPDF, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by linarith [hx.1],
            by linarith [hx.2]⟩).elim), pow_mul, mul_comm (7 / 8 : ℝ)]
          exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _)
            (pow_le_pow_left₀ hr₁_pos.le hsin 2) n) (by linarith [hx.1])
            (by positivity) (pow_nonneg (sq_nonneg _) n)
        have hm1 := setIntegral_mono_on
          (integrableOn_const (C := (7 / 8 : ℝ) * (r₁ ^ 2) ^ n)
            (hs := isCompact_Icc.measure_lt_top.ne))
          hg_int.integrableOn measurableSet_Icc hS
        have hm2 := setIntegral_le_integral (s := S) hg_int (ae_of_all _ fun x ↦
          mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n)
            (isProbabilityDensity_linearUnitPDF.nonneg x))
        rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          show volume S = ENNReal.ofReal (1 / 16) by dsimp [S]; rw [Real.volume_Icc]; norm_num,
          ENNReal.toReal_ofReal (by norm_num)] at hm1
        rw [spectralMass_def]; dsimp only [S] at hm1 hm2; linarith
      have hnum_ub : (∫ x in Set.Ici (5 / 8 : ℝ),
          Real.sin (Real.pi * x) ^ (2 * n) * linearUnitPDF x) ≤ (r₂ ^ 2) ^ n := by
        have hle : ∀ x ∈ Set.Ici (5 / 8 : ℝ),
            Real.sin (Real.pi * x) ^ (2 * n) * linearUnitPDF x ≤
              (r₂ ^ 2) ^ n * linearUnitPDF x := fun x hx ↦ by
          have hx_ge : (5 / 8 : ℝ) ≤ x := hx
          by_cases hI : x ∈ Set.Icc (0 : ℝ) 1
          · have hsin : Real.sin (Real.pi * x) ≤ r₂ := by
              rw [show Real.pi * x = Real.pi - Real.pi * (1 - x) by ring, Real.sin_pi_sub]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by nlinarith [Real.pi_pos, hI.2], by nlinarith [Real.pi_pos, hx_ge]⟩
                ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
                (by nlinarith [Real.pi_pos, hx_ge])
            have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hI.1])
                (by nlinarith [Real.pi_pos, hI.2])
            rw [pow_mul]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hsin0 hsin 2) n)
              (isProbabilityDensity_linearUnitPDF.nonneg x)
          · simp [linearUnitPDF, hI]
        calc (∫ x in Set.Ici (5 / 8 : ℝ), Real.sin (Real.pi * x) ^ (2 * n) * linearUnitPDF x)
            ≤ ∫ x in Set.Ici (5 / 8 : ℝ), (r₂ ^ 2) ^ n * linearUnitPDF x :=
              setIntegral_mono_on hg_int.integrableOn
                (isProbabilityDensity_linearUnitPDF.integrable.const_mul _).integrableOn
                measurableSet_Ici hle
          _ ≤ ∫ x, (r₂ ^ 2) ^ n * linearUnitPDF x :=
              setIntegral_le_integral (isProbabilityDensity_linearUnitPDF.integrable.const_mul _)
                (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
                  (isProbabilityDensity_linearUnitPDF.nonneg x))
          _ = (r₂ ^ 2) ^ n := by
              rw [integral_const_mul, isProbabilityDensity_linearUnitPDF.integral_eq_one, mul_one]
      rw [div_pow, div_le_iff₀ hZ_pos]
      have hpos_r1 : 0 < (r₁ ^ 2) ^ n := by positivity
      calc (∫ x in Set.Ici (5 / 8 : ℝ), Real.sin (Real.pi * x) ^ (2 * n) * linearUnitPDF x)
          ≤ (r₂ ^ 2) ^ n := hnum_ub
        _ = (128 / 7 : ℝ) * ((r₂ ^ 2) ^ n / (r₁ ^ 2) ^ n) * ((7 / 128 : ℝ) * (r₁ ^ 2) ^ n) := by
            field_simp [hpos_r1.ne']
        _ ≤ (128 / 7 : ℝ) * ((r₂ ^ 2) ^ n / (r₁ ^ 2) ^ n) * spectralMass linearUnitPDF n :=
            mul_le_mul_of_nonneg_left hZ_lb (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall hbd) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hr_lt hr₂_pos.le (by omega)))).const_mul
      (128 / 7 : ℝ)
  refine ⟨fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim, hcont, hpos_half, by linarith,
    fun hL2 ↦ ?_, fun hcf ↦ ?_⟩
  · have hev : ∀ᶠ n : ℕ in atTop,
        (pdfMeasure (normalizedSpectralPDF linearUnitPDF n)).real (Set.Ici (5 / 8)) < 1 / 2 :=
      (tendsto_order.mp htail).2 (1 / 2) (by norm_num)
    have hlb : ∀ᶠ n : ℕ in atTop, (1 / 512 : ℝ) ≤
        ∫ x : ℝ, (x - 1 / Real.sqrt 2) ^ 2
          ∂(pdfMeasure (normalizedSpectralPDF linearUnitPDF n)) := by
      filter_upwards [hev] with n hn
      let μ := pdfMeasure (normalizedSpectralPDF linearUnitPDF n)
      have hZ_pos :=
        spectralMass_pos_of_continuousAt_half isProbabilityDensity_linearUnitPDF hcont hpos_half n
      have hfn :=
        isProbabilityDensity_normalizedSpectralPDF isProbabilityDensity_linearUnitPDF hZ_pos
      have : IsProbabilityMeasure μ := isProbabilityMeasure_pdfMeasure hfn
      have hint : Integrable (fun x : ℝ ↦ (x - 1 / Real.sqrt 2) ^ 2) μ := by
        dsimp only [μ]
        rw [pdfMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
          hfn.integrable.aemeasurable (ae_of_all _ hfn.nonneg)]
        refine (hfn.integrable.const_mul 2).mono'
          (hfn.integrable.aestronglyMeasurable.smul
            (by fun_prop : Continuous fun x : ℝ ↦
              (x - 1 / Real.sqrt 2) ^ 2).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfn.nonneg x) (sq_nonneg _))]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · have hsqrt_le : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀
            (Real.one_le_sqrt.mpr (by norm_num)) (by positivity)
          have hsq : (x - 1 / Real.sqrt 2) ^ 2 ≤ 2 := by
            nlinarith [hx.1, hx.2, hsqrt_gt, hsqrt_le]
          nlinarith [hfn.nonneg x]
        · simp [normalizedSpectralPDF_def, linearUnitPDF, hx]
      have hcompl := measureReal_add_measureReal_compl (μ := μ)
        (s := Set.Ici (5 / 8 : ℝ)) measurableSet_Ici
      rw [Set.compl_Ici, probReal_univ] at hcompl
      have hm1 := setIntegral_mono_on
        (integrableOn_const (C := (1 / 256 : ℝ)) (hs := measure_ne_top μ _))
        hint.integrableOn measurableSet_Iio
        (fun x (hx : x < 5 / 8) ↦ by nlinarith [hsqrt_gt])
      have hm2 := setIntegral_le_integral (s := Set.Iio (5 / 8 : ℝ)) hint
        (ae_of_all _ fun x ↦ sq_nonneg _)
      rw [setIntegral_const, smul_eq_mul] at hm1
      linarith
    linarith [ge_of_tendsto hL2 hlb]
  · let ν : ℕ → Measure ℝ := fun n ↦
      (pdfMeasure (normalizedSpectralPDF linearUnitPDF n)).map
        (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / Real.sqrt 2))
    have hprob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
      isProbabilityMeasure_rescaled_map isProbabilityDensity_linearUnitPDF
        (spectralMass_pos_of_continuousAt_half isProbabilityDensity_linearUnitPDF
          hcont hpos_half n) _
    have hlim := tendsto_measureReal_of_tendsto_charFun_gaussian hprob hcf
      (E := Set.Ici 0) (by rw [frontier_Ici]; exact Set.finite_singleton 0)
    have hle : ∀ᶠ n : ℕ in atTop,
        (ν n).real (Set.Ici 0) ≤
          (pdfMeasure (normalizedSpectralPDF linearUnitPDF n)).real (Set.Ici (5 / 8)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hZ_pos :=
        spectralMass_pos_of_continuousAt_half isProbabilityDensity_linearUnitPDF hcont hpos_half n
      have : IsProbabilityMeasure (pdfMeasure (normalizedSpectralPDF linearUnitPDF n)) :=
        isProbabilityMeasure_pdfMeasure
          (isProbabilityDensity_normalizedSpectralPDF isProbabilityDensity_linearUnitPDF hZ_pos)
      dsimp only [ν]; rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
      have hs : 0 < Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr hn))
      have hsub : 0 ≤ x - 1 / Real.sqrt 2 := nonneg_of_mul_nonneg_right hx hs
      change (5 / 8 : ℝ) ≤ x; linarith
    have h0 : Tendsto (fun n : ℕ ↦ (ν n).real (Set.Ici 0)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle htail
    linarith [tendsto_nhds_unique hlim h0, gaussianReal_zero_one_measureReal_Iic_Ici.2]

/-- Symmetric quadratic density $f_0(x) = 12(x - 1/2)^2 \mathbf{1}_{[0, 1]}(x)$ vanishing at
$1 / 2$. -/
def quadZeroHalfPDF (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then 12 * (x - 1 / 2) ^ 2 else 0

/-- `quadZeroHalfPDF` is a valid probability density function. -/
theorem isProbabilityDensity_quadZeroHalfPDF : IsProbabilityDensity quadZeroHalfPDF :=
  isProbabilityDensity_of_Icc_continuous (by fun_prop) (fun _ _ ↦ by positivity) (by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 3)
      (fun x _ ↦ by
        convert (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 3).const_mul 4 using 1; ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ 12 * (x - 1 / 2) ^ 2).intervalIntegrable 0 1)]
    norm_num)

/-- `quadZeroHalfPDF` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_quadZeroHalfPDF : MemLp quadZeroHalfPDF 2 volume :=
  memLp_two_of_isProbabilityDensity_le isProbabilityDensity_quadZeroHalfPDF (M := 3) fun x ↦ by
    dsimp [quadZeroHalfPDF]; split_ifs with h; exacts [by nlinarith [h.1, h.2], by norm_num]

/-- The median of `quadZeroHalfPDF` is `1 / 2` (`realCdf quadZeroHalfPDF (1 / 2) = 1 / 2`). -/
theorem realCdf_quadZeroHalfPDF_half :
    realCdf quadZeroHalfPDF (1 / 2) = 1 / 2 := by
  have heq : Set.indicator (Set.Iic (1 / 2 : ℝ)) quadZeroHalfPDF =
      Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun x ↦ 12 * (x - 1 / 2) ^ 2) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx.2, Set.indicator_of_mem hx, quadZeroHalfPDF,
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx.1, by linarith [hx.2]⟩).elim)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hle : x ≤ 1 / 2
      · rw [Set.indicator_of_mem hle, quadZeroHalfPDF,
          ite_eq_right_iff.mpr (fun hm ↦ (hx ⟨hm.1, hle⟩).elim)]
      · rw [Set.indicator_of_notMem hle]
  rw [realCdf_def, ← integral_indicator measurableSet_Iic, heq,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 3)
      (fun x _ ↦ by
        convert (((hasDerivAt_id' x).sub_const (1 / 2 : ℝ)).pow 3).const_mul 4 using 1; ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ 12 * (x - 1 / 2) ^ 2).intervalIntegrable 0 (1 / 2))]
  norm_num

/-- On `quadZeroHalfPDF` (supported on `[0, 1]`, continuous at `1 / 2`, median `1 / 2`, positive
spectral mass for all `n`, and `quadZeroHalfPDF (1 / 2) = 0`), rescaled characteristic functions
fail to converge to a standard Gaussian. -/
theorem not_tendsto_charFun_rescaled_quadZeroHalfPDF :
    (∀ x ∉ Set.Icc (0 : ℝ) 1, quadZeroHalfPDF x = 0) ∧
      ContinuousAt quadZeroHalfPDF (1 / 2) ∧
      quadZeroHalfPDF (1 / 2) = 0 ∧
      (∀ n : ℕ, 0 < spectralMass quadZeroHalfPDF n) ∧
      ¬ ∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ charFun ((pdfMeasure (normalizedSpectralPDF quadZeroHalfPDF n)).map
          (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2))) t)
        atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  have hev : quadZeroHalfPDF =ᶠ[𝓝 (1 / 2)] fun x ↦ 12 * (x - 1 / 2) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1.le, hx.2.le⟩).elim
  have hZ_lb : ∀ n : ℕ,
      6 * (1 / (16 * Real.sqrt ((n : ℝ) + 1))) ^ 3 ≤ spectralMass quadZeroHalfPDF n := fun n ↦ by
    let η : ℝ := 1 / (16 * Real.sqrt ((n : ℝ) + 1))
    have hsqrt_ge : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_le : η ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    let S := Set.Icc (1 / 2 + η) (1 / 2 + 2 * η)
    have hg_int := integrable_sin_pow_two_mul_mul isProbabilityDensity_quadZeroHalfPDF.integrable n
    have hS : ∀ x ∈ S, 6 * η ^ 2 ≤ Real.sin (Real.pi * x) ^ (2 * n) * quadZeroHalfPDF x := by
      intro x hx
      have hfq : 12 * η ^ 2 ≤ quadZeroHalfPDF x := by
        rw [quadZeroHalfPDF, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by linarith [hx.1],
          by linarith [hx.2]⟩).elim)]
        nlinarith [hx.1]
      have hdx : Real.pi * (x - 1 / 2) ≤ 1 / (2 * Real.sqrt ((n : ℝ) + 1)) := by
        calc Real.pi * (x - 1 / 2) ≤ 4 * (2 * η) := by
              nlinarith [Real.pi_lt_four, Real.pi_pos, hx.1, hx.2]
          _ = 1 / (2 * Real.sqrt ((n : ℝ) + 1)) := by dsimp [η]; ring
      have hsq : (Real.pi * (x - 1 / 2)) ^ 2 / 2 ≤ 1 / (8 * ((n : ℝ) + 1)) := by
        have h1 : (Real.pi * (x - 1 / 2)) ^ 2 ≤ (1 / (2 * Real.sqrt ((n : ℝ) + 1))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (by linarith [hx.1])) hdx 2
        have h2 : (1 / (2 * Real.sqrt ((n : ℝ) + 1))) ^ 2 = 1 / (4 * ((n : ℝ) + 1)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        calc (Real.pi * (x - 1 / 2)) ^ 2 / 2
            ≤ (1 / (4 * ((n : ℝ) + 1))) / 2 :=
              div_le_div_of_nonneg_right (h1.trans_eq h2) (by norm_num)
          _ = 1 / (8 * ((n : ℝ) + 1)) := by field_simp; ring
      have hsin_lb := one_sub_sq_div_two_le_sin_pi x
      let δ := 1 / (8 * ((n : ℝ) + 1))
      have hδ_le : δ ≤ 1 / 8 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpow : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * x) ^ (2 * n) := by
        have hp1 : (1 + (-δ)) ^ (2 * n) ≤ Real.sin (Real.pi * x) ^ (2 * n) :=
          pow_le_pow_left₀ (by linarith) (by dsimp [δ]; linarith) (2 * n)
        have hbern : 1 + ((2 * n : ℕ) : ℝ) * (-δ) ≤ (1 + (-δ)) ^ (2 * n) :=
          one_add_mul_le_pow (by linarith) (2 * n)
        have hhalf : (1 / 2 : ℝ) ≤ 1 + ((2 * n : ℕ) : ℝ) * (-δ) := by
          push_cast; dsimp [δ]
          have hpos8 : 0 < 8 * ((n : ℝ) + 1) := by positivity
          have hd : 2 * (n : ℝ) * (1 / (8 * ((n : ℝ) + 1))) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ hpos8]; linarith
          linarith
        linarith
      nlinarith [sq_nonneg η]
    have hm1 := setIntegral_mono_on
      (integrableOn_const (C := 6 * η ^ 2) (hs := isCompact_Icc.measure_lt_top.ne))
      hg_int.integrableOn measurableSet_Icc hS
    have hm2 := setIntegral_le_integral (s := S) hg_int (ae_of_all _ fun x ↦
      mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n)
        (isProbabilityDensity_quadZeroHalfPDF.nonneg x))
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      show volume S = ENNReal.ofReal η by dsimp [S]; rw [Real.volume_Icc]; congr 1; ring,
      ENNReal.toReal_ofReal hη_pos.le] at hm1
    rw [spectralMass_def]; dsimp only [η, S] at hm1 hm2 ⊢
    nlinarith [show (1 / (16 * Real.sqrt ((n : ℝ) + 1))) *
      (6 * (1 / (16 * Real.sqrt ((n : ℝ) + 1))) ^ 2) =
      6 * (1 / (16 * Real.sqrt ((n : ℝ) + 1))) ^ 3 by ring]
  have hZ_pos : ∀ n : ℕ, 0 < spectralMass quadZeroHalfPDF n := fun n ↦
    lt_of_lt_of_le (by positivity) (hZ_lb n)
  refine ⟨fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
    (by fun_prop : Continuous fun x : ℝ ↦ 12 * (x - 1 / 2) ^ 2).continuousAt.congr hev.symm,
    by rw [quadZeroHalfPDF, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by norm_num, by norm_num⟩).elim)]
       norm_num,
    hZ_pos, fun hcf ↦ ?_⟩
  let ε : ℝ := 1 / 1000
  let E : Set ℝ := Set.Icc (-ε) ε
  let ν : ℕ → Measure ℝ := fun n ↦
    (pdfMeasure (normalizedSpectralPDF quadZeroHalfPDF n)).map
      (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2))
  have hprob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
    isProbabilityMeasure_rescaled_map isProbabilityDensity_quadZeroHalfPDF (hZ_pos n) (1 / 2)
  have hlim := tendsto_measureReal_of_tendsto_charFun_gaussian hprob hcf (E := E)
    (by rw [frontier_Icc (by dsimp [ε]; norm_num)]; exact (Set.finite_singleton _).insert _)
  have hub : ∀ᶠ n : ℕ in atTop, (ν n).real E ≤ 16384 * ε ^ 3 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let η : ℝ := 1 / (16 * Real.sqrt ((n : ℝ) + 1))
    have hη_pos : 0 < η := by dsimp [η]; positivity
    let T := Set.Icc (1 / 2 - 16 * ε * η) (1 / 2 + 16 * ε * η)
    dsimp only [ν]; rw [map_measureReal_apply (by fun_prop) measurableSet_Icc]
    have hsub : (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2)) ⁻¹' E ⊆ T := by
      intro x hx
      have hs_ge : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
      have h16 : 16 * η * Real.sqrt ((n : ℝ) + 1) = 1 := by
        dsimp [η]; field_simp [(by positivity : Real.sqrt ((n : ℝ) + 1) ≠ 0)]
      have habs : |x - 1 / 2| * Real.sqrt ((n : ℝ) + 1) ≤ ε := by
        calc |x - 1 / 2| * Real.sqrt ((n : ℝ) + 1)
            ≤ |x - 1 / 2| * Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hs_ge (abs_nonneg _)
          _ = |Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2)| := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
          _ ≤ ε := abs_le.mpr hx
      have hdx : |x - 1 / 2| ≤ 16 * ε * η := by nlinarith [abs_nonneg (x - 1 / 2)]
      exact ⟨by linarith [(abs_le.mp hdx).1], by linarith [(abs_le.mp hdx).2]⟩
    have : IsProbabilityMeasure (pdfMeasure (normalizedSpectralPDF quadZeroHalfPDF n)) :=
      isProbabilityMeasure_pdfMeasure
        (isProbabilityDensity_normalizedSpectralPDF isProbabilityDensity_quadZeroHalfPDF
          (hZ_pos n))
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [pdfMeasure_normalizedSpectralPDF_measureReal isProbabilityDensity_quadZeroHalfPDF
      (hZ_pos n) measurableSet_Icc, div_le_iff₀ (hZ_pos n)]
    have hg_int := integrable_sin_pow_two_mul_mul isProbabilityDensity_quadZeroHalfPDF.integrable n
    have hT : ∀ x ∈ T, Real.sin (Real.pi * x) ^ (2 * n) * quadZeroHalfPDF x ≤
        3072 * ε ^ 2 * η ^ 2 := fun x hx ↦ by
      have hsin : Real.sin (Real.pi * x) ^ (2 * n) ≤ 1 := by
        rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one _)
      have hfq : quadZeroHalfPDF x ≤ 3072 * ε ^ 2 * η ^ 2 := by
        dsimp [quadZeroHalfPDF]; split_ifs
        · have hdx : (x - 1 / 2) ^ 2 ≤ (16 * ε * η) ^ 2 := by nlinarith [hx.1, hx.2]
          nlinarith
        · positivity
      nlinarith [isProbabilityDensity_quadZeroHalfPDF.nonneg x]
    have hm1 := setIntegral_mono_on hg_int.integrableOn
      (integrableOn_const (C := 3072 * ε ^ 2 * η ^ 2) (hs := isCompact_Icc.measure_lt_top.ne))
      measurableSet_Icc hT
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      show volume T = ENNReal.ofReal (32 * ε * η) by dsimp [T]; rw [Real.volume_Icc]; congr 1; ring,
      ENNReal.toReal_ofReal (by dsimp [ε]; positivity)] at hm1
    have hZ : 6 * η ^ 3 ≤ spectralMass quadZeroHalfPDF n := hZ_lb n
    have hε_pos : 0 < ε ^ 3 := by dsimp [ε]; norm_num
    nlinarith
  have hG_lb : 2 * ε / 9 ≤ (gaussianReal 0 1).real E := by
    rw [Measure.real_def,
      gaussianReal_apply_eq_integral (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0) E,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
    have hpdf : ∀ x ∈ E, (1 / 9 : ℝ) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
      rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
      have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
      have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) hsqrt_lt.le
      have hexp : (1 / 3 : ℝ) ≤ Real.exp (-x ^ 2 / 2) := by
        have h1 : Real.exp (-1) ≤ Real.exp (-x ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by dsimp [E, ε] at hx; nlinarith [hx.1, hx.2])
        have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
        exact h2.trans h1
      nlinarith
    have hm := setIntegral_mono_on
      (integrableOn_const (C := (1 / 9 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpdf
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      show volume E = ENNReal.ofReal (2 * ε) by dsimp [E]; rw [Real.volume_Icc]; congr 1; ring,
      ENNReal.toReal_ofReal (by dsimp [ε]; norm_num)] at hm
    linarith
  have hle_lim := le_of_tendsto hlim hub
  dsimp only [ε] at hG_lb hle_lim
  linarith

/-- Step density $f_0(x) = 2 \mathbf{1}_{[1/4, 1/2]}(x) + \mathbf{1}_{(1/2, 1]}(x)$ jumping at
its median $1 / 2$. -/
def stepJumpHalfPDF (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) then 2
  else if x ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0

private lemma stepJumpHalfPDF_eq_add_indicator :
    stepJumpHalfPDF =
      Set.indicator (Set.Icc (1 / 4 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ)) +
        Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
  ext x; simp only [Pi.add_apply, stepJumpHalfPDF]
  by_cases h1 : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), Set.indicator_of_mem h1,
      Set.indicator_of_notMem (fun h2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1 ↦ not_lt_of_ge h1.2 h2.1),
      add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), Set.indicator_of_notMem h1, zero_add]
    by_cases h2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim), Set.indicator_of_mem h2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), Set.indicator_of_notMem h2]

/-- `stepJumpHalfPDF` is a valid probability density function. -/
theorem isProbabilityDensity_stepJumpHalfPDF : IsProbabilityDensity stepJumpHalfPDF := by
  have hint1 : Integrable (Set.indicator (Set.Icc (1 / 4 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ))) :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  have hint2 : Integrable (Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioc
  refine isProbabilityDensity_iff.mpr ⟨fun x ↦ by dsimp [stepJumpHalfPDF]; split_ifs <;> norm_num,
    stepJumpHalfPDF_eq_add_indicator ▸ hint1.add hint2, ?_⟩
  rw [stepJumpHalfPDF_eq_add_indicator]
  change (∫ x : ℝ, Set.indicator (Set.Icc (1 / 4 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ)) x +
      Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x) = 1
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul, Measure.real_def, Measure.real_def, Real.volume_Icc, Real.volume_Ioc]
  norm_num

/-- `stepJumpHalfPDF` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_stepJumpHalfPDF : MemLp stepJumpHalfPDF 2 volume :=
  memLp_two_of_isProbabilityDensity_le isProbabilityDensity_stepJumpHalfPDF (M := 2) fun x ↦ by
    dsimp [stepJumpHalfPDF]; split_ifs <;> norm_num

/-- The median of `stepJumpHalfPDF` is `1 / 2` (`realCdf stepJumpHalfPDF (1 / 2) = 1 / 2`). -/
theorem realCdf_stepJumpHalfPDF_half :
    realCdf stepJumpHalfPDF (1 / 2) = 1 / 2 := by
  have heq : Set.indicator (Set.Iic (1 / 2 : ℝ)) stepJumpHalfPDF =
      Set.indicator (Set.Icc (1 / 4 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx.2, Set.indicator_of_mem hx, stepJumpHalfPDF,
        ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hle : x ≤ 1 / 2
      · rw [Set.indicator_of_mem hle, stepJumpHalfPDF,
          ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
          ite_eq_right_iff.mpr (fun h2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1 ↦
            (not_lt_of_ge hle h2.1).elim)]
      · rw [Set.indicator_of_notMem hle]
  rw [realCdf_def, ← integral_indicator measurableSet_Iic, heq,
    integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Icc]
  norm_num

/-- On `stepJumpHalfPDF` (supported on `[0, 1]`, median `1 / 2`, `0 < stepJumpHalfPDF (1 / 2)`,
positive spectral mass for all `n`, and discontinuous at `1 / 2`), rescaled characteristic
functions fail to converge to a standard Gaussian. -/
theorem not_tendsto_charFun_rescaled_stepJumpHalfPDF :
    (∀ x ∉ Set.Icc (0 : ℝ) 1, stepJumpHalfPDF x = 0) ∧
      0 < stepJumpHalfPDF (1 / 2) ∧
      ¬ ContinuousAt stepJumpHalfPDF (1 / 2) ∧
      (∀ n : ℕ, 0 < spectralMass stepJumpHalfPDF n) ∧
      ¬ ∀ t : ℝ, Tendsto
        (fun n : ℕ ↦ charFun ((pdfMeasure (normalizedSpectralPDF stepJumpHalfPDF n)).map
          (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2))) t)
        atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  let I : ℕ → ℝ := fun n ↦ ∫ x in (1 / 2 : ℝ)..(3 / 4), Real.sin (Real.pi * x) ^ (2 * n)
  let T : ℕ → ℝ := fun n ↦ ∫ x in (3 / 4 : ℝ)..1, Real.sin (Real.pi * x) ^ (2 * n)
  have hI_lb : ∀ n : ℕ, (1 / 8 : ℝ) * (3 / 4) ^ n ≤ I n := fun n ↦ by
    have hcont : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n)) := by fun_prop
    have hm1 : (∫ _ in (1 / 2 : ℝ)..(5 / 8), (3 / 4 : ℝ) ^ n) ≤
        ∫ x in (1 / 2 : ℝ)..(5 / 8), Real.sin (Real.pi * x) ^ (2 * n) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const (hcont.intervalIntegrable _ _) fun x hx ↦ ?_
      have hlb := one_sub_sq_div_two_le_sin_pi x
      have hsq : (Real.pi * (x - 1 / 2)) ^ 2 / 2 ≤ 1 / 8 := by
        have hd : Real.pi * (x - 1 / 2) ≤ 1 / 2 := by
          nlinarith [Real.pi_lt_four, Real.pi_pos, hx.1, hx.2]
        nlinarith [mul_self_le_mul_self (mul_nonneg Real.pi_pos.le (by linarith [hx.1])) hd]
      have hsin78 : (7 / 8 : ℝ) ≤ Real.sin (Real.pi * x) := by linarith
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) n
    have hm2 : (∫ x in (1 / 2 : ℝ)..(5 / 8), Real.sin (Real.pi * x) ^ (2 * n)) ≤ I n := by
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (1 / 2) (5 / 8)) (hcont.intervalIntegrable (5 / 8) (3 / 4))]
      have hnn : 0 ≤ ∫ x in (5 / 8 : ℝ)..(3 / 4), Real.sin (Real.pi * x) ^ (2 * n) :=
        intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm1; linarith
  have hleft_eq : ∀ n : ℕ,
      (∫ x in Set.Iic (1 / 2 : ℝ), Real.sin (Real.pi * x) ^ (2 * n) * stepJumpHalfPDF x) =
        2 * I n := fun n ↦ by
    have heq : Set.indicator (Set.Iic (1 / 2 : ℝ))
        (fun x ↦ Real.sin (Real.pi * x) ^ (2 * n) * stepJumpHalfPDF x) =
        Set.indicator (Set.Icc (1 / 4 : ℝ) (1 / 2))
          (fun x ↦ 2 * Real.sin (Real.pi * x) ^ (2 * n)) := by
      ext x; by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hx.2, Set.indicator_of_mem hx, stepJumpHalfPDF,
          ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]; ring
      · rw [Set.indicator_of_notMem hx]
        by_cases hle : x ≤ 1 / 2
        · rw [Set.indicator_of_mem hle, stepJumpHalfPDF,
            ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
            ite_eq_right_iff.mpr (fun h2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1 ↦
              (not_lt_of_ge hle h2.1).elim),
            mul_zero]
        · rw [Set.indicator_of_notMem hle]
    rw [← integral_indicator measurableSet_Iic, heq, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n)) (1 : ℝ) (a := (1 / 4 : ℝ)) (b := 1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hcomp
    refine Eq.trans ?_ hcomp
    congr 1; ext x; rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
  have hZ_eq : ∀ n : ℕ, spectralMass stepJumpHalfPDF n = 3 * I n + T n := fun n ↦ by
    have hg := integrable_sin_pow_two_mul_mul isProbabilityDensity_stepJumpHalfPDF.integrable n
    rw [spectralMass_def, ← integral_add_compl measurableSet_Iic hg, hleft_eq n, Set.compl_Iic]
    have hright : (∫ x in Set.Ioi (1 / 2 : ℝ),
        Real.sin (Real.pi * x) ^ (2 * n) * stepJumpHalfPDF x) = I n + T n := by
      have heq : Set.indicator (Set.Ioi (1 / 2 : ℝ))
           (fun x ↦ Real.sin (Real.pi * x) ^ (2 * n) * stepJumpHalfPDF x) =
          Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (fun x ↦ Real.sin (Real.pi * x) ^ (2 * n)) := by
        ext x; by_cases hx : x ∈ Set.Ioc (1 / 2 : ℝ) 1
        · rw [Set.indicator_of_mem hx.1, Set.indicator_of_mem hx, stepJumpHalfPDF,
            ite_eq_right_iff.mpr (fun h1 : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ↦
              (not_lt_of_ge h1.2 hx.1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), mul_one]
        · rw [Set.indicator_of_notMem hx]
          by_cases hgt : 1 / 2 < x
          · rw [Set.indicator_of_mem hgt, stepJumpHalfPDF,
              ite_eq_right_iff.mpr (fun h1 : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) ↦
                (not_lt_of_ge h1.2 hgt).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), mul_zero]
          · rw [Set.indicator_of_notMem hgt]
      have hcont : Continuous (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ (2 * n)) := by fun_prop
      rw [← integral_indicator measurableSet_Ioi, heq, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (1 / 2) (3 / 4)) (hcont.intervalIntegrable (3 / 4) 1)]
    rw [hright]; ring
  have hZ_pos : ∀ n : ℕ, 0 < spectralMass stepJumpHalfPDF n := fun n ↦ by
    rw [hZ_eq n]
    have hT_nn : 0 ≤ T n := intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    have hI_pos : 0 < I n := lt_of_lt_of_le (by positivity) (hI_lb n)
    linarith
  refine ⟨fun x hx ↦ by
      dsimp [stepJumpHalfPDF]
      rw [ite_eq_right_iff.mpr (fun h1 ↦ (hx ⟨by linarith [h1.1], by linarith [h1.2]⟩).elim),
        ite_eq_right_iff.mpr (fun h2 ↦ (hx ⟨by linarith [h2.1], h2.2⟩).elim)],
    by rw [stepJumpHalfPDF, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by norm_num, by norm_num⟩).elim)]
       norm_num,
    fun hcont ↦ ?_, hZ_pos, fun hcf ↦ ?_⟩
  · have hseq : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hval : ∀ k : ℕ, stepJumpHalfPDF ((1 / 2 : ℝ) + ((k : ℝ) + 2)⁻¹) = 1 := fun k ↦ by
      have hpos_k : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
      have hle_k : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [stepJumpHalfPDF, ite_eq_right_iff.mpr (fun h1 ↦ by linarith [h1.2]),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨by linarith, by linarith⟩).elim)]
    have hlim := hcont.tendsto.comp hseq
    simp_rw [Function.comp_def, hval] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [stepJumpHalfPDF, ite_eq_left_iff.mpr (fun h ↦ (h ⟨by norm_num, by norm_num⟩).elim)] at heq
    norm_num at heq
  · let ν : ℕ → Measure ℝ := fun n ↦
      (pdfMeasure (normalizedSpectralPDF stepJumpHalfPDF n)).map
        (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2))
    have hprob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
      isProbabilityMeasure_rescaled_map isProbabilityDensity_stepJumpHalfPDF (hZ_pos n) (1 / 2)
    have hlim := tendsto_measureReal_of_tendsto_charFun_gaussian hprob hcf (E := Set.Iic 0)
      ((Set.finite_singleton 0).subset (frontier_Iic_subset 0))
    have hlb : ∀ᶠ n : ℕ in atTop, (4 / 7 : ℝ) ≤ (ν n).real (Set.Iic 0) := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      dsimp only [ν]; rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
      have hs : 0 < Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr (by omega)))
      have hpre : (fun x : ℝ ↦ Real.sqrt (2 * Real.pi ^ 2 * (n : ℝ)) * (x - 1 / 2)) ⁻¹'
          Set.Iic 0 = Set.Iic (1 / 2) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic]
        exact ⟨fun h ↦ by linarith [nonpos_of_mul_nonpos_right h hs],
          fun h ↦ mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)⟩
      rw [hpre, pdfMeasure_normalizedSpectralPDF_measureReal isProbabilityDensity_stepJumpHalfPDF
        (hZ_pos n) measurableSet_Iic, hleft_eq n, hZ_eq n, le_div_iff₀ (hZ_eq n ▸ hZ_pos n)]
      have hT_ub : T n ≤ (1 / 4 : ℝ) * (1 / 2) ^ n := by
        have hm := intervalIntegral.integral_mono_on (by norm_num : (3 / 4 : ℝ) ≤ 1)
          ((by fun_prop : Continuous fun x : ℝ ↦
            Real.sin (Real.pi * x) ^ (2 * n)).intervalIntegrable _ _)
          (intervalIntegrable_const (μ := volume)) fun x hx ↦ by
            have hx1 : (3 / 4 : ℝ) ≤ x := hx.1
            have hx2 : x ≤ 1 := hx.2
            have hsin : Real.sin (Real.pi * x) ≤ Real.sin (Real.pi / 4) := by
              rw [show Real.pi * x = Real.pi - Real.pi * (1 - x) by ring, Real.sin_pi_sub]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
                ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
                (by nlinarith [Real.pi_pos])
            have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
                (by nlinarith [Real.pi_pos])
            have hsq : Real.sin (Real.pi * x) ^ 2 ≤ 1 / 2 := by
              have h1 := mul_self_le_mul_self hsin0 hsin
              rw [Real.sin_pi_div_four] at h1
              calc Real.sin (Real.pi * x) ^ 2
                  = Real.sin (Real.pi * x) * Real.sin (Real.pi * x) := sq _
                _ ≤ (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := h1
                _ = 1 / 2 := by rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq n
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm; dsimp only [T]; linarith
      have hpow4 : (4 : ℝ) * (1 / 2) ^ n ≤ (3 / 4) ^ n := by
        have h32 : (81 / 16 : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
          calc (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4 := by norm_num
            _ ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
        have hmul := mul_le_mul_of_nonneg_right h32 (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)
        rw [← mul_pow, show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num] at hmul
        linarith [show (0 : ℝ) ≤ (1 / 2) ^ n by positivity, hmul]
      have hT_le_I : T n ≤ (1 / 2 : ℝ) * I n := by linarith [hI_lb n]
      linarith
    linarith [ge_of_tendsto hlim hlb, gaussianReal_zero_one_measureReal_Iic_Ici.1]


end Papers.arxiv_2504_14605
