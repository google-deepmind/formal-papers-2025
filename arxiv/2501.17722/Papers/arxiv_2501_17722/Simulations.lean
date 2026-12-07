module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.GappedDistribution
public import Papers.arxiv_2501_17722.GeneralInference
public import Papers.arxiv_2501_17722.SrsComputations
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import PaperLib.Statistics.TimeSeries.SMixingTightness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Probability.Independence.InfinitePi

/-!
# Simulated Experiments: Uniform Asymptotic Normality and Gapped Non-Normality

Analytical theory underlying the three simulated simple random sample (SRS) experiments in Section 4
and Appendices A.6.2–A.6.3 (re-exporting the deterministic gapped distribution and variance API from
`Papers.«arxiv-2501.17722».GappedDistribution`):
1. Uniform $[0, 2]$ cumulative distribution function `uniformZeroTwoCdf`, quantile continuity,
   population upper-layer integral $1 - p^2$, empirical individual bias formula at $p = 3/4$, and
   non-positivity of the theoretical SRS upper-layer bias.
2. Even-sample ($n = 2k$) trimmed-mean representation at $p = 1/2$, upper-excess variance $5/48$,
   and standardized $\mathcal{N}(0, 1)$ asymptotic normality for $V_i \stackrel{\text{i.i.d.}}{\sim}
   \mathrm{Uniform}[0, 2]$.
3. Exact finite-sample binomial parity formulas for the median order statistic $Z_{\lceil n/2
   \rceil : n}$ under the gapped law at $a = 1/2$, central binomial decay, asymptotic half-mass
   limits above $3/2$ and below $1/2$, median quantile non-consistency, failure of standardized
   $\mathcal{N}(0, 1)$ asymptotic normality for the empirical upper-layer integral, and a concrete
   product-space inhabitation witness.

## Main declarations

* `Papers.«arxiv-2501.17722».uniformZeroTwoCdf`,
  `Papers.«arxiv-2501.17722».uniformZeroTwoCdf_eq`,
  `Papers.«arxiv-2501.17722».genInvCdf_uniformZeroTwoCdf_of_mem_Ioc`,
  `Papers.«arxiv-2501.17722».isMomentCdf_uniformZeroTwoCdf`,
  `Papers.«arxiv-2501.17722».continuousAt_genInvCdf_uniformZeroTwoCdf`.
* `Papers.«arxiv-2501.17722».upperLayerInt_uniformZeroTwoCdf`,
  `Papers.«arxiv-2501.17722».upperLayerInt_srsEmpiricalCdf_sub_uniformZeroTwoCdf_three_quarters`,
  `Papers.«arxiv-2501.17722».upperLayerBias_uniformZeroTwoCdf_srs_three_quarters_nonpos`:
  Simulation 4.1 population integral, individual bias formula, and non-positive theoretical bias.
* `Papers.«arxiv-2501.17722».upperLayerInt_srsEmpiricalCdf_two_mul_half`,
  `Papers.«arxiv-2501.17722».variance_upperExcessRV_uniformZeroTwoCdf_half`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_uniformZeroTwo_upperLayerInt`:
  Simulation 4.2 even-sample estimator, $5/48$ variance, and standardized central limit theorem.
* `Papers.«arxiv-2501.17722».measureReal_gapped_orderStat_gt_three_halves`,
  `Papers.«arxiv-2501.17722».measureReal_gapped_orderStat_lt_half`,
  `Papers.«arxiv-2501.17722».tendsto_choose_half_div_two_pow_succ`,
  `Papers.«arxiv-2501.17722».tendsto_measureReal_gapped_genInvCdf_gt_three_halves`,
  `Papers.«arxiv-2501.17722».tendsto_measureReal_gapped_genInvCdf_lt_half`,
  `Papers.«arxiv-2501.17722».not_tendstoInMeasure_genInvCdf_gapped_srs`,
  `Papers.«arxiv-2501.17722».not_tendstoInDistribution_gapped_upperLayerInt`,
  `Papers.«arxiv-2501.17722».exists_gapped_srs_counterexample_witness`:
  Simulation 4.3 and Appendix A.6.2 parity laws, non-consistency, failure of asymptotic normality,
  and non-vacuous `Measure.infinitePi` counterexample witness.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{sect-upper-sim}`, `\label{simul-b}`: `uniformZeroTwoCdf`, `uniformZeroTwoCdf_eq`,
  `genInvCdf_uniformZeroTwoCdf_of_mem_Ioc`, `genInvCdf_uniformZeroTwoCdf_zero`,
  `isMomentCdf_uniformZeroTwoCdf`, `continuousAt_genInvCdf_uniformZeroTwoCdf`,
  `upperLayerInt_uniformZeroTwoCdf`, `upperLayerInt_uniformZeroTwoCdf_three_quarters`,
  `upperLayerInt_srsEmpiricalCdf_sub_uniformZeroTwoCdf_three_quarters`,
  `upperLayerBias_uniformZeroTwoCdf_srs_three_quarters_nonpos`.
* `\label{simul-c}`, `\eqref{h-true-2}`, `\eqref{eq-variance-0}`:
  `upperLayerInt_srsEmpiricalCdf_two_mul_half`, `upperLayerInt_uniformZeroTwoCdf_half`,
  `variance_upperExcessRV_uniformZeroTwoCdf_half`,
  `tendstoInDistribution_uniformZeroTwo_upperLayerInt`.
* `\label{simul-a}`, `\label{app-z-conv}`, `\eqref{h-fail-1}`, `\eqref{h-fail-2}`,
  `\eqref{z-conv-32}`, `\eqref{z-conv-12}`, `\eqref{abc-10}`, `\eqref{equlaity-1}`,
  `\eqref{equlaity-2}`: `genInvCdf_srsEmpiricalCdf_two_mul_half`,
  `measureReal_gapped_orderStat_gt_three_halves_eq_sum`,
  `measureReal_gapped_orderStat_lt_half_eq_sum`,
  `measureReal_gapped_orderStat_gt_three_halves`, `measureReal_gapped_orderStat_lt_half`,
  `tendsto_choose_half_div_two_pow_succ`,
  `tendsto_measureReal_gapped_genInvCdf_gt_three_halves`,
  `tendsto_measureReal_gapped_genInvCdf_lt_half`,
  `not_tendstoInMeasure_genInvCdf_gapped_srs`,
  `not_tendstoInDistribution_gapped_upperLayerInt`,
  `exists_gapped_srs_counterexample_witness`.

## Formalization notes

* See `Papers.«arxiv-2501.17722».GappedDistribution` for the statement discrepancy in Appendix A.6.3
  (`\eqref{eq-variance-spec1}`). No additional discrepancies occur in Section 4 or Appendix A.6.2.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Uniform `[0, 2]` distribution and Simulations 4.1–4.2 -/

section UniformSimulations

/-- Cumulative distribution function of the uniform probability measure on `[0, 2]`. -/
noncomputable def uniformZeroTwoCdf : ℝ → ℝ :=
  cdf (TauCeti.Probability.uniformMeasure 0 2)

theorem uniformZeroTwoCdf_def :
    uniformZeroTwoCdf = ↑(cdf (TauCeti.Probability.uniformMeasure 0 2)) := (rfl)

@[simp, grind =]
theorem uniformZeroTwoCdf_apply (x : ℝ) :
    uniformZeroTwoCdf x = cdf (TauCeti.Probability.uniformMeasure 0 2) x := (rfl)

/-- `uniformZeroTwoCdf` is a cumulative distribution function. -/
theorem isCdf_uniformZeroTwoCdf : IsCdf uniformZeroTwoCdf := isCdf_cdf _

/-- At gap radius `a = 0`, `gappedCdf 0` coincides with `uniformZeroTwoCdf`. -/
theorem gappedCdf_zero : gappedCdf 0 = uniformZeroTwoCdf := by
  ext x
  rw [gappedCdf_apply, uniformZeroTwoCdf_apply,
    show gappedTransform 0 = id from funext gappedTransform_zero, Measure.map_id]

/-- Explicit piecewise formula for `uniformZeroTwoCdf`: `0` on `(-∞, 0]`, `x / 2` on `(0, 2]`, and
`1` on `(2, ∞)`. -/
theorem uniformZeroTwoCdf_eq (x : ℝ) :
    uniformZeroTwoCdf x = if x ≤ 0 then 0 else if x ≤ 2 then x / 2 else 1 := by
  rw [uniformZeroTwoCdf_apply, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2)]
  split_ifs with hx0 hx2 hx2' <;> linarith

/-- Quantile formula `genInvCdf uniformZeroTwoCdf u = 2 * u` for `u ∈ Set.Ioc 0 1`. -/
theorem genInvCdf_uniformZeroTwoCdf_of_mem_Ioc {u : ℝ} (hu : u ∈ Set.Ioc 0 1) :
    genInvCdf uniformZeroTwoCdf u = 2 * u := by
  rw [← gappedCdf_zero, genInvCdf_gappedCdf_of_mem_Icc ⟨le_rfl, zero_le_one⟩ ⟨hu.1.le, hu.2⟩]
  split_ifs <;> ring

/-- At `u = 0`, `genInvCdf uniformZeroTwoCdf 0 = 0`. -/
theorem genInvCdf_uniformZeroTwoCdf_zero : genInvCdf uniformZeroTwoCdf 0 = 0 :=
  isCdf_uniformZeroTwoCdf.genInvCdf_of_nonpos le_rfl

/-- Quantile formula `genInvCdf uniformZeroTwoCdf u = 2 * u` across all `u ∈ Set.Icc 0 1`. -/
theorem genInvCdf_uniformZeroTwoCdf_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    genInvCdf uniformZeroTwoCdf u = 2 * u := by
  rw [← gappedCdf_zero, genInvCdf_gappedCdf_of_mem_Icc ⟨le_rfl, zero_le_one⟩ hu]
  split_ifs <;> ring

/-- `uniformZeroTwoCdf` belongs to `IsUpperMomentCdf r` for every `r > 0`. -/
theorem isUpperMomentCdf_uniformZeroTwoCdf {r : ℝ} (hr : 0 < r) :
    IsUpperMomentCdf r uniformZeroTwoCdf := by
  rw [← gappedCdf_zero]; exact isUpperMomentCdf_gappedCdf ⟨le_rfl, zero_le_one⟩ hr

/-- `uniformZeroTwoCdf` belongs to `IsLowerMomentCdf r` for every `r > 0`. -/
theorem isLowerMomentCdf_uniformZeroTwoCdf {r : ℝ} (hr : 0 < r) :
    IsLowerMomentCdf r uniformZeroTwoCdf := by
  rw [← gappedCdf_zero]; exact isLowerMomentCdf_gappedCdf ⟨le_rfl, zero_le_one⟩ hr

/-- `uniformZeroTwoCdf` belongs to `IsMomentCdf r` for every `r > 0`. -/
theorem isMomentCdf_uniformZeroTwoCdf {r : ℝ} (hr : 0 < r) :
    IsMomentCdf r uniformZeroTwoCdf := by
  rw [← gappedCdf_zero]; exact isMomentCdf_gappedCdf ⟨le_rfl, zero_le_one⟩ hr

/-- Continuity of `genInvCdf uniformZeroTwoCdf` at every interior probability level
`p ∈ Set.Ioo 0 1`. -/
theorem continuousAt_genInvCdf_uniformZeroTwoCdf {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt (genInvCdf uniformZeroTwoCdf) p := by
  have hc : ContinuousAt (fun u : ℝ ↦ 2 * u) p := by fun_prop
  refine hc.congr ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with u hu
  exact (genInvCdf_uniformZeroTwoCdf_of_mem_Icc ⟨hu.1.le, hu.2.le⟩).symm

/-- Population upper-layer quantile integral `upperLayerInt uniformZeroTwoCdf p = 1 - p ^ 2` for
`p ∈ Set.Icc 0 1`. -/
theorem upperLayerInt_uniformZeroTwoCdf {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    upperLayerInt uniformZeroTwoCdf p = 1 - p ^ 2 := by
  rw [upperLayerInt_apply,
    setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ genInvCdf_uniformZeroTwoCdf_of_mem_Icc ⟨(hp.1.trans_lt hu.1).le, hu.2.le⟩),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.2,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- At `p = 3 / 4`, `upperLayerInt uniformZeroTwoCdf (3 / 4) = 7 / 16`. -/
theorem upperLayerInt_uniformZeroTwoCdf_three_quarters :
    upperLayerInt uniformZeroTwoCdf (3 / 4) = 7 / 16 := by
  rw [upperLayerInt_uniformZeroTwoCdf ⟨by norm_num, by norm_num⟩]; norm_num

/-- Simulation 4.1 individual bias identity at `p = 3 / 4` (`1 ≤ n`), expressing the empirical
minus population upper-layer quantile integral via sample order statistics. -/
theorem upperLayerInt_srsEmpiricalCdf_sub_uniformZeroTwoCdf_three_quarters {Ω : Type*}
    (V : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    upperLayerInt (srsEmpiricalCdf V n ω) (3 / 4) -
        upperLayerInt uniformZeroTwoCdf (3 / 4) =
      (n : ℝ)⁻¹ * (∑ j : Fin n with Nat.ceil ((n : ℝ) * (3 / 4)) ≤ j.1,
          sampleOrderStat V n ω j) +
        ((Nat.ceil ((n : ℝ) * (3 / 4)) : ℝ) / n - 3 / 4) *
          sampleOrderStat V n ω ⟨Nat.ceil ((n : ℝ) * (3 / 4)) - 1, by
            have := Nat.ceil_le.mpr
              (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (3 / 4 : ℝ) ≤ 1))
            omega⟩ - 7 / 16 := by
  rw [upperLayerInt_srsEmpiricalCdf V hn ω ⟨by norm_num, by norm_num⟩,
    upperLayerInt_uniformZeroTwoCdf_three_quarters]

/-- Non-positivity of the theoretical SRS upper-layer bias for observations with common marginal
`uniformMeasure 0 2` at any `p ∈ Set.Ioo 0 1` (`1 ≤ n`). -/
theorem upperLayerBias_uniformZeroTwoCdf_srs_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hV : ∀ i < n, Measurable (V i))
    (hmap : ∀ i < n, P.map (V i) = TauCeti.Probability.uniformMeasure 0 2)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    upperLayerBias P uniformZeroTwoCdf (srsEmpiricalCdf V n) p ≤ 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hunb : ∀ x : ℝ, ∫ ω, srsEmpiricalCdf V n ω x ∂P = uniformZeroTwoCdf x :=
    unbiased_srsEmpiricalCdf hn hV hmap
  have hq_int : Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf V n ω) p) P :=
    integrable_genInvCdf_of_isMomentCdf_one (isMomentCdf_uniformZeroTwoCdf zero_lt_one)
      (Eventually.of_forall fun ω ↦ isMomentCdf_srsEmpiricalCdf V zero_lt_one hn ω)
      (measurable_srsEmpiricalCdf hV) hunb hp
  exact upperLayerBias_nonpos (isUpperMomentCdf_uniformZeroTwoCdf zero_lt_one)
    (Eventually.of_forall fun ω ↦ isUpperMomentCdf_srsEmpiricalCdf V zero_lt_one hn ω)
    (measurable_srsEmpiricalCdf hV) hunb hp hq_int

/-- Simulation 4.1 non-positivity of the theoretical SRS upper-layer bias at `p = 3 / 4`
(`1 ≤ n`). -/
theorem upperLayerBias_uniformZeroTwoCdf_srs_three_quarters_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hV : ∀ i < n, Measurable (V i))
    (hmap : ∀ i < n, P.map (V i) = TauCeti.Probability.uniformMeasure 0 2) :
    upperLayerBias P uniformZeroTwoCdf (srsEmpiricalCdf V n) (3 / 4) ≤ 0 :=
  upperLayerBias_uniformZeroTwoCdf_srs_nonpos hn hV hmap ⟨by norm_num, by norm_num⟩

private lemma nat_ceil_two_mul_half (k : ℕ) :
    Nat.ceil (((2 * k : ℕ) : ℝ) * (1 / 2)) = k := by
  have h : ((2 * k : ℕ) : ℝ) * (1 / 2) = (k : ℝ) := by push_cast; ring
  rw [h, Nat.ceil_natCast]

/-- For an even sample size `n = 2 * k` (`1 ≤ k`), the empirical median quantile
`genInvCdf (srsEmpiricalCdf X (2 * k) ω) (1 / 2)` equals `sampleOrderStat X (2 * k) ω (k - 1)`. -/
theorem genInvCdf_srsEmpiricalCdf_two_mul_half {Ω : Type*} (X : ℕ → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : Ω) :
    genInvCdf (srsEmpiricalCdf X (2 * k) ω) (1 / 2) =
      sampleOrderStat X (2 * k) ω ⟨k - 1, by omega⟩ := by
  rw [genInvCdf_srsEmpiricalCdf X (by omega : 1 ≤ 2 * k) ω ⟨by norm_num, by norm_num⟩]
  congr 1; ext; dsimp only; rw [nat_ceil_two_mul_half k]

/-- For an even sample size `n = 2 * k` (`1 ≤ k`), the empirical upper-layer quantile integral at
`p = 1 / 2` simplifies to `((2 * k) : ℝ)⁻¹ * ∑_{j ≥ k} X_{(j+1):2k}`. -/
theorem upperLayerInt_srsEmpiricalCdf_two_mul_half {Ω : Type*} (X : ℕ → Ω → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (ω : Ω) :
    upperLayerInt (srsEmpiricalCdf X (2 * k) ω) (1 / 2) =
      ((2 * k : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (2 * k) with k ≤ j.1, sampleOrderStat X (2 * k) ω j := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [upperLayerInt_srsEmpiricalCdf X (by omega : 1 ≤ 2 * k) ω ⟨by norm_num, by norm_num⟩]
  simp only [nat_ceil_two_mul_half k]
  have hzero : (k : ℝ) / ((2 * k : ℕ) : ℝ) - 1 / 2 = 0 := by push_cast; field_simp [hk_ne]; ring
  rw [hzero, zero_mul, add_zero]

/-- At `p = 1 / 2`, `upperLayerInt uniformZeroTwoCdf (1 / 2) = 3 / 4`. -/
theorem upperLayerInt_uniformZeroTwoCdf_half :
    upperLayerInt uniformZeroTwoCdf (1 / 2) = 3 / 4 := by
  rw [upperLayerInt_uniformZeroTwoCdf ⟨by norm_num, by norm_num⟩]; norm_num

private lemma measureReal_Iic_eq_cdf_of_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : Ω → ℝ}
    (hX : Measurable X) (hmap : P.map X = Q) (x : ℝ) :
    P.real {ω | X ω ≤ x} = cdf Q x := by
  rw [cdf_eq_real, ← hmap, Measure.real_def, Measure.real_def,
    Measure.map_apply hX measurableSet_Iic]
  rfl

/-- Simulation 4.2 upper-excess variance identity `\eqref{eq-variance-0}`: for any random variable
`V` with law `uniformMeasure 0 2`, `Var[upperExcessRV uniformZeroTwoCdf (1 / 2) ∘ V; P] = 5 / 48`.
-/
theorem variance_upperExcessRV_uniformZeroTwoCdf_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : Measurable V)
    (hmap : P.map V = TauCeti.Probability.uniformMeasure 0 2) :
    Var[fun ω ↦ upperExcessRV uniformZeroTwoCdf (1 / 2) (V ω); P] = 5 / 48 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hcdf (z : ℝ) : P.real {ω | V ω ≤ z} = gappedCdf 0 z := by
    rw [gappedCdf_zero]; exact measureReal_Iic_eq_cdf_of_map hV hmap z
  rw [← gappedCdf_zero,
    variance_upperExcessRV_gappedCdf_half ⟨le_rfl, zero_le_one⟩ hV.aemeasurable hcdf]
  norm_num

/-- Simulation 4.2 standardized central limit theorem `\eqref{h-true-2}`: for i.i.d. observations
`V` with marginal law `uniformMeasure 0 2` and `HasLaw Z (gaussianReal 0 1) P'`,
`(√n / √(5 / 48)) * (upperLayerInt (srsEmpiricalCdf V n ω) (1 / 2) -
upperLayerInt uniformZeroTwoCdf (1 / 2))` converges in distribution to `Z`. -/
theorem tendstoInDistribution_uniformZeroTwo_upperLayerInt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i)) (hindep : iIndepFun V P)
    (hmap : ∀ i, P.map (V i) = TauCeti.Probability.uniformMeasure 0 2)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ) / √(5 / 48 : ℝ)) *
        (upperLayerInt (srsEmpiricalCdf V n ω) (1 / 2) -
          upperLayerInt uniformZeroTwoCdf (1 / 2)))
      atTop Z (fun _ ↦ P) P' := by
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  have : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hF1 : IsUpperMomentCdf 1 uniformZeroTwoCdf :=
    isUpperMomentCdf_uniformZeroTwoCdf zero_lt_one
  have hF2 : IsUpperMomentCdf 2 uniformZeroTwoCdf :=
    isUpperMomentCdf_uniformZeroTwoCdf zero_lt_two
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcdf0 : ∀ z, P.real {ω | V 0 ω ≤ z} = uniformZeroTwoCdf z :=
    measureReal_Iic_eq_cdf_of_map (hV 0) (hmap 0)
  let U : ℕ → Ω → ℝ := fun i ω ↦ upperExcessRV uniformZeroTwoCdf (1 / 2) (V i ω)
  have hU_var : Var[U 0; P] = 5 / 48 :=
    variance_upperExcessRV_uniformZeroTwoCdf_half (hV 0) (hmap 0)
  have hU_lp : MemLp (U 0) 2 P := hF2.memLp_two_upperExcessRV (hV 0).aemeasurable hcdf0
  have hindepU : iIndepFun U P :=
    hindep.comp (fun _ ↦ upperExcessRV uniformZeroTwoCdf (1 / 2))
      (fun _ ↦ measurable_upperExcessRV _ _)
  have hidentU (i : ℕ) : IdentDistrib (U i) (U 0) P P :=
    (IdentDistrib.mk (hV i).aemeasurable (hV 0).aemeasurable
      (by rw [hmap i, hmap 0])).comp (measurable_upperExcessRV _ _)
  let σ : ℝ := √(5 / 48 : ℝ)
  have hσ_pos : 0 < σ := by positivity
  have hσ_sq : σ ^ 2 = 5 / 48 := Real.sq_sqrt (by norm_num)
  let Y : Ω' → ℝ := fun ω' ↦ σ * Z ω'
  have hY_law : HasLaw Y (gaussianReal 0 Var[U 0; P].toNNReal) P' := by
    convert gaussianReal_const_mul hZ σ using 2
    · exact (mul_zero σ).symm
    · ext; simp [hU_var, hσ_sq, Real.toNNReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 48)]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    hY_law hU_lp hindepU hidentU
  have hlin_eq :
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((∫ x in Set.Ioi (genInvCdf uniformZeroTwoCdf (1 / 2)), (1 - srsEmpiricalCdf V n ω x)) -
          ∫ x in Set.Ioi (genInvCdf uniformZeroTwoCdf (1 / 2)), (1 - uniformZeroTwoCdf x))) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ((∑ k ∈ Finset.range n, U k ω) - n * ∫ ω', U 0 ω' ∂P) := by
    ext n ω
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      rw [setIntegral_one_sub_srsEmpiricalCdf_Ioi V uniformZeroTwoCdf (1 / 2) hn1 ω,
        ← hF1.integral_upperExcessRV_eq_setIntegral_one_sub (hV 0).aemeasurable hcdf0 hp]
      dsimp only [U]
      field_simp [hn_pos.ne', hsqrt_ne]
      rw [Real.sq_sqrt hn_pos.le]
  have hA : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h_tight : ∀ η > 0, ∃ K > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (srsEmpiricalCdf V n ω) uniformZeroTwoCdf} <
        η := by
    intro η hη
    obtain ⟨M, hM, hM_bound⟩ :=
      isTight_sqrt_mul_kolmogorovCdfDist_empiricalCdfOfFintype hV hindep hmap η hη
    refine ⟨M, hM, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hfun (ω : Ω) : srsEmpiricalCdf V n ω =
        ↑(empiricalCdfOfFintype (fun i : Fin n ↦ V i.1 ω)) :=
      funext (srsEmpiricalCdf_eq_empiricalCdfOfFintype V n ω)
    simpa only [hfun, uniformZeroTwoCdf_def] using hM_bound n hn
  have hX_meas (n : ℕ) : AEMeasurable (fun ω ↦
      √(n : ℝ) * (upperLayerInt (srsEmpiricalCdf V n ω) (1 / 2) -
        upperLayerInt uniformZeroTwoCdf (1 / 2))) P := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      exact ((aemeasurable_upperLayerInt_of_ae
        (Eventually.of_forall fun ω ↦ isCdf_srsEmpiricalCdf V hn1 ω)
        (measurable_srsEmpiricalCdf fun i _ ↦ hV i) hp).sub_const _).const_mul _
  have hY_meas (n : ℕ) : AEMeasurable (fun ω ↦
      √(n : ℝ) *
        ((∫ x in Set.Ioi (genInvCdf uniformZeroTwoCdf (1 / 2)), (1 - srsEmpiricalCdf V n ω x)) -
          ∫ x in Set.Ioi (genInvCdf uniformZeroTwoCdf (1 / 2)), (1 - uniformZeroTwoCdf x))) P := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      exact ((aemeasurable_setIntegral_one_sub_cdf_of_ae
        (Eventually.of_forall fun ω ↦ isCdf_srsEmpiricalCdf V hn1 ω)
        (measurable_srsEmpiricalCdf fun i _ ↦ hV i) _).sub_const _).const_mul _
  have h_unnorm : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (srsEmpiricalCdf V n ω) (1 / 2) -
        upperLayerInt uniformZeroTwoCdf (1 / 2)))
      atTop Y (fun _ ↦ P) P' := by
    rw [tendstoInDistribution_mul_upperLayerInt_iff_of_continuousAt hF1
      ((eventually_ge_atTop 1).mono fun n hn ↦
        Eventually.of_forall fun ω ↦ isUpperMomentCdf_srsEmpiricalCdf V zero_lt_one hn ω)
      hp (continuousAt_genInvCdf_uniformZeroTwoCdf hp) hA h_tight hX_meas hY_meas Y, hlin_eq]
    exact hclt
  have hscaled := h_unnorm.continuous_comp (g := fun x : ℝ ↦ σ⁻¹ * x) (by fun_prop)
  have hZ_eq : (fun x : ℝ ↦ σ⁻¹ * x) ∘ Y = Z := by
    ext ω'; dsimp only [Function.comp_apply, Y]; field_simp [hσ_pos.ne']
  have hX_eq : (fun (n : ℕ) ↦ (fun x : ℝ ↦ σ⁻¹ * x) ∘ fun ω ↦
      √(n : ℝ) * (upperLayerInt (srsEmpiricalCdf V n ω) (1 / 2) -
        upperLayerInt uniformZeroTwoCdf (1 / 2))) =
      fun (n : ℕ) ω ↦ (√(n : ℝ) / σ) *
        (upperLayerInt (srsEmpiricalCdf V n ω) (1 / 2) -
          upperLayerInt uniformZeroTwoCdf (1 / 2)) := by
    ext n ω; dsimp only [Function.comp_apply]; ring
  rwa [hZ_eq, hX_eq] at hscaled

end UniformSimulations

/-! ### Appendix A.6.2 order-statistic parity laws, non-consistency, and non-normality -/

section GappedSrsCounterexample

private lemma measureReal_card_filter_ge_half_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {n m : ℕ}
    (hprob : ∀ i < n, P.real (Z i ⁻¹' S) = 1 / 2) :
    P.real {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ S).card} =
      (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) := by
  let filt (ω : Ω) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ S
  let atom (s : Finset (Fin n)) : Set Ω := ⋂ i : Fin n, Z i.1 ⁻¹' (if i ∈ s then S else Sᶜ)
  have hatom_meas (s : Finset (Fin n)) : MeasurableSet (atom s) :=
    MeasurableSet.iInter fun i ↦ hZ i.1 (by by_cases hi : i ∈ s <;> simp [hi, hS, hS.compl])
  have hatom_mem (s : Finset (Fin n)) (ω : Ω) : ω ∈ atom s ↔ filt ω = s := by
    simp only [atom, filt, Set.mem_iInter, Set.mem_preimage, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h i
      specialize h i
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi] at h; exact ⟨fun _ ↦ hi, fun _ ↦ h⟩
      · rw [ite_eq_right hi] at h; exact ⟨fun hmem ↦ absurd hmem h, fun his ↦ absurd his hi⟩
    · intro h i
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]; exact (h i).mpr hi
      · rw [ite_eq_right hi]; exact fun hmem ↦ hi ((h i).mp hmem)
  have hatom_prob (s : Finset (Fin n)) : P.real (atom s) = (1 / 2 : ℝ) ^ n := by
    have hprod := (hindep.precomp Fin.val_injective).meas_iInter
      (s := fun i : Fin n ↦ Z i.1 ⁻¹' (if i ∈ s then S else Sᶜ))
      (fun i ↦ ⟨if i ∈ s then S else Sᶜ, by by_cases hi : i ∈ s <;> simp [hi, hS, hS.compl], rfl⟩)
    have hterm (i : Fin n) :
        P (Z i.1 ⁻¹' (if i ∈ s then S else Sᶜ)) = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_measureReal (μ := P)]
      congr 1
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]; exact hprob i.1 i.2
      · rw [ite_eq_right hi]
        have hc : Z i.1 ⁻¹' Sᶜ = (Z i.1 ⁻¹' S)ᶜ := rfl
        rw [hc, probReal_compl_eq_one_sub (hZ i.1 hS), hprob i.1 i.2]
        norm_num
    change (P (atom s)).toReal = (1 / 2 : ℝ) ^ n
    rw [hprod, Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  let good : Finset (Finset (Fin n)) := Finset.univ.filter fun s : Finset (Fin n) ↦ m ≤ s.card
  have hevent : {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ S).card} =
      ⋃ s ∈ good, atom s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ,
      true_and, hatom_mem]
    exact ⟨fun h ↦ ⟨filt ω, h, rfl⟩, fun ⟨s, hs, heq⟩ ↦ by dsimp only [filt] at heq; rwa [heq]⟩
  have hdisj : Set.PairwiseDisjoint (↑good : Set (Finset (Fin n))) atom := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (((hatom_mem s₁ ω).mp h1).symm.trans ((hatom_mem s₂ ω).mp h2))
  have hcard : good.card = ∑ j ∈ Finset.Icc m n, n.choose j := by
    have hbi : good =
        (Finset.Icc m n).biUnion fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
      ext s
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun hm ↦ ⟨s.card, ⟨hm, (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)⟩, rfl⟩,
        fun ⟨j, ⟨hmj, _⟩, hcard_eq⟩ ↦ hcard_eq ▸ hmj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s hs1 hs2
      exact hne ((Finset.mem_powersetCard.mp hs1).2.symm.trans (Finset.mem_powersetCard.mp hs2).2)
  rw [hevent, measureReal_biUnion_finset hdisj fun s _ ↦ hatom_meas s,
    Finset.sum_congr rfl fun s _ ↦ hatom_prob s, Finset.sum_const, nsmul_eq_mul, hcard,
    Nat.cast_sum, mul_comm]

private lemma gapped_half_measureReal_Iic_three_halves {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X)
    (hmap : P.map X = (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) :
    P.real (X ⁻¹' Set.Iic (3 / 2)) = 1 / 2 := by
  have : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) :=
    isProbabilityMeasure_map_gappedTransform (1 / 2)
  have hcdf := measureReal_Iic_eq_cdf_of_map hX hmap (3 / 2)
  have hgap : gappedCdf (1 / 2) (3 / 2) = 1 / 2 :=
    gappedCdf_of_mem_gap ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact hcdf.trans ((gappedCdf_apply (1 / 2) (3 / 2)).symm.trans hgap)

private lemma gapped_half_measureReal_Iio_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X)
    (hmap : P.map X = (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) :
    P.real (X ⁻¹' Set.Iio (1 / 2)) = 1 / 2 := by
  rw [Measure.real_def, ← Measure.map_apply hX measurableSet_Iio, hmap,
    Measure.map_apply (measurable_gappedTransform (1 / 2)) measurableSet_Iio,
    TauCeti.Probability.uniformMeasure_apply, show (2 : ℝ) - 0 = 2 by ring]
  have hinter : gappedTransform (1 / 2) ⁻¹' Set.Iio (1 / 2) ∩ Set.Ioc 0 2 = Set.Ioo 0 1 := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo,
      gappedTransform_apply]
    constructor
    · rintro ⟨hg, hv0, _⟩
      refine ⟨hv0, ?_⟩
      split_ifs at hg with hv1 <;> linarith
    · rintro ⟨hv0, hv1⟩
      exact ⟨by rw [ite_eq_left hv1.le]; linarith, hv0, hv1.le.trans (by norm_num)⟩
  rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Exact binomial sum formula `\eqref{equlaity-1}` for `P(Z_{⌈n/2⌉ : n} > 3 / 2)` under the
gapped distribution at `a = 1 / 2` (`1 ≤ n`). -/
theorem measureReal_gapped_orderStat_gt_three_halves_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | 3 / 2 < sampleOrderStat Z n ω ⟨Nat.ceil ((n : ℝ) * (1 / 2)) - 1, by
        have := Nat.ceil_le.mpr
          (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) ≤ 1))
        omega⟩} =
      1 - (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.Icc (Nat.ceil ((n : ℝ) * (1 / 2))) n,
        (n.choose j : ℝ) := by
  classical
  let m := Nat.ceil ((n : ℝ) * (1 / 2))
  have hm1 : 1 ≤ m :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (by norm_num))).ne'
  have hmn : m ≤ n :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  let k : Fin n := ⟨m - 1, by omega⟩
  have hk_meas : Measurable fun ω ↦ sampleOrderStat Z n ω k := by
    simp_rw [sampleOrderStat_apply]
    exact (TauCeti.measurable_orderStatistic k).comp
      (measurable_pi_iff.mpr fun i : Fin n ↦ hZ i.1)
  have hcompl : {ω | 3 / 2 < sampleOrderStat Z n ω k} =
      ({ω | sampleOrderStat Z n ω k ≤ 3 / 2})ᶜ := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hset_meas : MeasurableSet {ω | sampleOrderStat Z n ω k ≤ 3 / 2} :=
    hk_meas (measurableSet_Iic (a := (3 / 2 : ℝ)))
  rw [hcompl, probReal_compl_eq_one_sub hset_meas]
  congr 1
  have heq : {ω | sampleOrderStat Z n ω k ≤ 3 / 2} =
      {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ Set.Iic (3 / 2)).card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleOrderStat_apply, TauCeti.orderStatistic_le_iff]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ≤ 3 / 2) =
        Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ Set.Iic (3 / 2) := by
      ext i; simp
    rw [hcard]
    change m - 1 < _ ↔ m ≤ _
    omega
  rw [heq]
  exact measureReal_card_filter_ge_half_binomial hZ hindep measurableSet_Iic fun i _ ↦
    gapped_half_measureReal_Iic_three_halves (hZ i) (hmap i)

/-- Exact binomial sum formula `\eqref{equlaity-2}` for `P(Z_{⌈n/2⌉ : n} < 1 / 2)` under the
gapped distribution at `a = 1 / 2` (`1 ≤ n`). -/
theorem measureReal_gapped_orderStat_lt_half_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | sampleOrderStat Z n ω ⟨Nat.ceil ((n : ℝ) * (1 / 2)) - 1, by
        have := Nat.ceil_le.mpr
          (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) ≤ 1))
        omega⟩ < 1 / 2} =
      (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.Icc (Nat.ceil ((n : ℝ) * (1 / 2))) n,
        (n.choose j : ℝ) := by
  classical
  let m := Nat.ceil ((n : ℝ) * (1 / 2))
  have hm1 : 1 ≤ m :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (by norm_num))).ne'
  have hmn : m ≤ n :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  let k : Fin n := ⟨m - 1, by omega⟩
  have heq : {ω | sampleOrderStat Z n ω k < 1 / 2} =
      {ω | m ≤ (Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ Set.Iio (1 / 2)).card} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleOrderStat_apply, TauCeti.orderStatistic_lt_iff]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ Z i.1 ω < 1 / 2) =
        Finset.univ.filter fun i : Fin n ↦ Z i.1 ω ∈ Set.Iio (1 / 2) := by
      ext i; simp
    rw [hcard]
    change m - 1 < _ ↔ m ≤ _
    omega
  rw [heq]
  exact measureReal_card_filter_ge_half_binomial hZ hindep measurableSet_Iio fun i _ ↦
    gapped_half_measureReal_Iio_half (hZ i) (hmap i)

private lemma two_mul_sum_Icc_choose_even (k : ℕ) :
    2 * ∑ j ∈ Finset.Icc k (2 * k), (2 * k).choose j = 2 ^ (2 * k) + (2 * k).choose k := by
  have htot := Nat.sum_range_choose (2 * k)
  have hpart : Finset.range (2 * k + 1) =
      Finset.range k ∪ (insert k (Finset.Icc (k + 1) (2 * k))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]; omega
  have hdisj1 : Disjoint (Finset.range k) (insert k (Finset.Icc (k + 1) (2 * k))) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hk_not : k ∉ Finset.Icc (k + 1) (2 * k) := by simp
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_insert hk_not] at htot
  have hsymm : ∑ j ∈ Finset.range k, (2 * k).choose j =
      ∑ j ∈ Finset.Icc (k + 1) (2 * k), (2 * k).choose j := by
    refine Finset.sum_bij (fun j _ ↦ 2 * k - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨2 * k - j, by rw [Finset.mem_range]; omega, by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega)).symm
  have hicc : Finset.Icc k (2 * k) = insert k (Finset.Icc (k + 1) (2 * k)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hicc, Finset.sum_insert hk_not]
  omega

private lemma two_mul_sum_Icc_choose_odd (k : ℕ) :
    2 * ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j = 2 ^ (2 * k + 1) := by
  have htot := Nat.sum_range_choose (2 * k + 1)
  have hpart : Finset.range (2 * k + 2) =
      Finset.range (k + 1) ∪ Finset.Icc (k + 1) (2 * k + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hpart, Finset.sum_union hdisj] at htot
  have hsymm : ∑ j ∈ Finset.range (k + 1), (2 * k + 1).choose j =
      ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j := by
    refine Finset.sum_bij (fun j _ ↦ 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨2 * k + 1 - j, by rw [Finset.mem_range]; omega, by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega)).symm
  omega

private lemma half_pow_mul_sum_choose_ceil (n : ℕ) :
    (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.Icc (Nat.ceil ((n : ℝ) * (1 / 2))) n, (n.choose j : ℝ) =
      if Even n then 1 / 2 + (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ) else 1 / 2 := by
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    rcases hev with ⟨k, rfl⟩
    have hn_eq : k + k = 2 * k := by ring
    rw [hn_eq, nat_ceil_two_mul_half k, Nat.mul_div_right k two_pos]
    have hid := congrArg (Nat.cast : ℕ → ℝ) (two_mul_sum_Icc_choose_even k)
    push_cast at hid
    have hpow : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    rw [one_div, inv_pow, pow_succ]
    field_simp [hpow]
    linarith [hid]
  · rw [ite_eq_right hev]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
    have hceil : Nat.ceil (((2 * k + 1 : ℕ) : ℝ) * (1 / 2)) = k + 1 := by
      refine (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hceil]
    have hid := congrArg (Nat.cast : ℕ → ℝ) (two_mul_sum_Icc_choose_odd k)
    push_cast at hid
    have hpow : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    rw [one_div, inv_pow]
    field_simp [hpow]
    linarith [hid]

/-- Exact finite-sample parity formula for `P(Z_{⌈n/2⌉ : n} > 3 / 2)` (`1 ≤ n`), equaling
`1 / 2 - (1 / 2 ^ (n + 1)) * n.choose (n / 2)` for even `n` and `1 / 2` for odd `n`. -/
theorem measureReal_gapped_orderStat_gt_three_halves {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | 3 / 2 < sampleOrderStat Z n ω ⟨Nat.ceil ((n : ℝ) * (1 / 2)) - 1, by
        have := Nat.ceil_le.mpr
          (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) ≤ 1))
        omega⟩} =
      if Even n then 1 / 2 - (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ) else 1 / 2 := by
  rw [measureReal_gapped_orderStat_gt_three_halves_eq_sum hZ hindep hmap hn,
    half_pow_mul_sum_choose_ceil n]
  split_ifs <;> ring

/-- Exact finite-sample parity formula for `P(Z_{⌈n/2⌉ : n} < 1 / 2)` (`1 ≤ n`), equaling
`1 / 2 + (1 / 2 ^ (n + 1)) * n.choose (n / 2)` for even `n` and `1 / 2` for odd `n`. -/
theorem measureReal_gapped_orderStat_lt_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | sampleOrderStat Z n ω ⟨Nat.ceil ((n : ℝ) * (1 / 2)) - 1, by
        have := Nat.ceil_le.mpr
          (mul_le_of_le_one_right (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) ≤ 1))
        omega⟩ < 1 / 2} =
      if Even n then 1 / 2 + (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ) else 1 / 2 := by
  rw [measureReal_gapped_orderStat_lt_half_eq_sum hZ hindep hmap hn,
    half_pow_mul_sum_choose_ceil n]

private lemma central_choose_sq_le_four_pow :
    ∀ m : ℕ, (2 * m + 1) * ((2 * m).choose m) ^ 2 ≤ 4 ^ (2 * m)
  | 0 => by decide
  | m + 1 => by
      have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
      have h2 := Nat.add_one_mul_choose_eq (2 * m) m
      have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        convert Nat.choose_symm (by omega : m ≤ 2 * m + 1) using 2; omega
      rw [hsymm] at h2
      have hrec : (m + 1) * (2 * (m + 1)).choose (m + 1) =
          2 * (2 * m + 1) * (2 * m).choose m := by
        have hm_pos : 0 < m + 1 := Nat.succ_pos m
        apply Nat.eq_of_mul_eq_mul_right hm_pos
        calc (m + 1) * (2 * (m + 1)).choose (m + 1) * (m + 1)
            = (2 * m + 1 + 1).choose (m + 1) * (m + 1) * (m + 1) := by
                rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]; ring
          _ = (2 * m + 1 + 1) * (2 * m + 1).choose m * (m + 1) := by rw [← h1]
          _ = 2 * (m + 1) * ((2 * m + 1).choose m * (m + 1)) := by ring
          _ = 2 * (m + 1) * ((2 * m + 1) * (2 * m).choose m) := by rw [← h2]
          _ = 2 * (2 * m + 1) * (2 * m).choose m * (m + 1) := by ring
      have ih := central_choose_sq_le_four_pow m
      refine Nat.le_of_mul_le_mul_left (c := (m + 1) ^ 2) ?_ (by positivity)
      calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2)
          = (2 * m + 3) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
        _ = 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * ((2 * m).choose m) ^ 2) := by
              rw [hrec]; ring
        _ ≤ 4 * (2 * m + 3) * (2 * m + 1) * 4 ^ (2 * m) :=
              Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := by
              refine Nat.mul_le_mul_right _ ?_; nlinarith
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring

/-- Asymptotic vanishing `(n.choose (n / 2) : ℝ) / 2 ^ (n + 1) → 0` as `n → ∞`. -/
theorem tendsto_choose_half_div_two_pow_succ :
    Tendsto (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / 2 ^ (n + 1)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hupper
  have hsq_le : ((n.choose (n / 2) : ℝ) / 2 ^ (n + 1)) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [Nat.mul_div_right m two_pos]
      have hle : ((2 * m : ℕ) + 1 : ℝ) * ((2 * m).choose m : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 * m) := by
        exact_mod_cast central_choose_sq_le_four_pow m
      have h4 : ((2 : ℝ) ^ (2 * m + 1)) ^ 2 = 4 * (4 : ℝ) ^ (2 * m) := by
        rw [← pow_mul, show (2 * m + 1) * 2 = 2 + 2 * (2 * m) by ring, pow_add, pow_mul]
        norm_num
      rw [div_pow, h4, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      nlinarith [hle]
    · have hd : (2 * m + 1) / 2 = m := by omega
      rw [hd]
      have hstep : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
        have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
          convert Nat.choose_symm (by omega : m ≤ 2 * m + 1) using 2; omega
        calc 2 * (2 * m + 1).choose m
            = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by rw [hsymm]; ring
          _ = (2 * m + 1 + 1).choose (m + 1) := (Nat.choose_succ_succ' (2 * m + 1) m).symm
          _ = (2 * (m + 1)).choose (m + 1) := by rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
      have hle : ((2 * (m + 1) : ℕ) + 1 : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 ≤
          (4 : ℝ) ^ (2 * (m + 1)) := by
        exact_mod_cast central_choose_sq_le_four_pow (m + 1)
      have hstep_r : 2 * ((2 * m + 1).choose m : ℝ) = ((2 * (m + 1)).choose (m + 1) : ℝ) := by
        exact_mod_cast hstep
      have h4 : 4 * ((2 : ℝ) ^ (2 * m + 1 + 1)) ^ 2 = 4 * (4 : ℝ) ^ (2 * (m + 1)) := by
        congr 1
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ← pow_mul,
          show 2 * (m + 1) * 2 = 2 * (2 * (m + 1)) by ring, pow_mul]
        norm_num
      rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hsq_step : 4 * ((2 * m + 1).choose m : ℝ) ^ 2 =
          ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 := by nlinarith [hstep_r]
      have hmul : (((2 * m + 1 : ℕ) : ℝ) + 1) * (4 * ((2 * m + 1).choose m : ℝ) ^ 2) ≤
          4 * (4 : ℝ) ^ (2 * (m + 1)) := by
        rw [hsq_step]
        have hpos_sq : 0 ≤ ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 := by positivity
        have hcoef : ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ 4 * ((2 * (m + 1) : ℕ) + 1 : ℝ) := by
          push_cast; linarith
        nlinarith [hle, hpos_sq, hcoef]
      linarith [hmul, h4]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_inv] at hsqrt

/-- Asymptotic half-mass limit `\eqref{z-conv-32}`:
`P(genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2) > 3 / 2) → 1 / 2` under the gapped law at `a = 1 / 2`.
-/
theorem tendsto_measureReal_gapped_genInvCdf_gt_three_halves {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | 3 / 2 < genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)})
      atTop (𝓝 (1 / 2)) := by
  have heven_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_choose_half_div_two_pow_succ
    simpa only [sub_zero, one_div_mul_eq_div] using h0
  have hite : Tendsto
      (fun n : ℕ ↦ if Even n then (1 / 2 : ℝ) - (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ)
        else 1 / 2) atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_nhds] at heven_lim ⊢
    intro ε hε
    filter_upwards [heven_lim ε hε] with n hn
    split_ifs
    · exact hn
    · simpa using hε
  refine hite.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hq (ω : Ω) := genInvCdf_srsEmpiricalCdf Z hn ω ⟨by norm_num, by norm_num⟩ (u := 1 / 2)
  simp_rw [hq]
  exact (measureReal_gapped_orderStat_gt_three_halves hZ hindep hmap hn).symm

/-- Asymptotic half-mass limit `\eqref{z-conv-12}`:
`P(genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2) < 1 / 2) → 1 / 2` under the gapped law at `a = 1 / 2`.
-/
theorem tendsto_measureReal_gapped_genInvCdf_lt_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) :
    Tendsto (fun n : ℕ ↦ P.real {ω | genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2) < 1 / 2})
      atTop (𝓝 (1 / 2)) := by
  have heven_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_choose_half_div_two_pow_succ
    simpa only [add_zero, one_div_mul_eq_div] using h0
  have hite : Tendsto
      (fun n : ℕ ↦ if Even n then (1 / 2 : ℝ) + (1 / 2 ^ (n + 1)) * (n.choose (n / 2) : ℝ)
        else 1 / 2) atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_nhds] at heven_lim ⊢
    intro ε hε
    filter_upwards [heven_lim ε hε] with n hn
    split_ifs
    · exact hn
    · simpa using hε
  refine hite.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hq (ω : Ω) := genInvCdf_srsEmpiricalCdf Z hn ω ⟨by norm_num, by norm_num⟩ (u := 1 / 2)
  simp_rw [hq]
  exact (measureReal_gapped_orderStat_lt_half hZ hindep hmap hn).symm

/-- Median quantile non-consistency `\eqref{h-fail-1}`: for i.i.d. observations `Z` with the gapped
marginal law at `a = 1 / 2`, `genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)` does not converge in
probability to `genInvCdf (gappedCdf (1 / 2)) (1 / 2)`. -/
theorem not_tendstoInMeasure_genInvCdf_gapped_srs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) :
    ¬ TendstoInMeasure P (fun n ω ↦ genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)) atTop
        (fun _ ↦ genInvCdf (gappedCdf (1 / 2)) (1 / 2)) := by
  intro hconv
  have hmed : genInvCdf (gappedCdf (1 / 2)) (1 / 2) = 1 / 2 := by
    rw [genInvCdf_gappedCdf_half ⟨by norm_num, by norm_num⟩]; norm_num
  have htail := (tendstoInMeasure_iff_tendsto_measureReal_lt.mp hconv) (1 / 2) (by norm_num)
  have hsub (n : ℕ) :
      {ω | 3 / 2 < genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)} ⊆
        {ω | (1 / 2 : ℝ) < |genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2) -
          genInvCdf (gappedCdf (1 / 2)) (1 / 2)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hmed] at hω ⊢
    exact (by linarith : (1 / 2 : ℝ) < genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2) - 1 / 2).trans_le
      (le_abs_self _)
  have hzero : Tendsto (fun n : ℕ ↦ P.real {ω | 3 / 2 < genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n)) htail
  have hhalf := tendsto_measureReal_gapped_genInvCdf_gt_three_halves hZ hindep hmap
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hhalf hzero
  norm_num at heq

private lemma ae_mem_Icc_and_notMem_gap_gapped_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i))
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ i < n, Z i ω ∈ Set.Icc (0 : ℝ) 2 ∧ Z i ω ∉ Set.Ioc (1 / 2 : ℝ) (3 / 2) := by
  have hsingle (i : ℕ) :
      ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (0 : ℝ) 2 ∧ Z i ω ∉ Set.Ioc (1 / 2 : ℝ) (3 / 2) := by
    let T : Set ℝ := Set.Icc 0 2 \ Set.Ioc (1 / 2) (3 / 2)
    have hT_meas : MeasurableSet T := measurableSet_Icc.diff measurableSet_Ioc
    have hae_u : ∀ᵐ v ∂(TauCeti.Probability.uniformMeasure 0 2),
        gappedTransform (1 / 2) v ∈ T := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 2)] with v hv
      refine ⟨gappedTransform_mem_Icc ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2⟩, ?_⟩
      have hnot := gappedTransform_notMem_Ioc (a := 1 / 2) ⟨by norm_num, by norm_num⟩ v
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hnot
    have hae_map : ∀ᵐ z ∂(P.map (Z i)), z ∈ T := by
      rw [hmap i]
      exact (ae_map_iff (measurable_gappedTransform (1 / 2)).aemeasurable hT_meas).mpr hae_u
    exact (ae_map_iff (hZ i).aemeasurable hT_meas).mp hae_map
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n,
      Z i ω ∈ Set.Icc (0 : ℝ) 2 ∧ Z i ω ∉ Set.Ioc (1 / 2 : ℝ) (3 / 2) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ ↦ hsingle i
  exact hall.mono fun ω hω i hi ↦ hω i (Finset.mem_range.mpr hi)

private lemma quantileRem_gapped_srs_ge_max {Ω : Type*} (Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hgap : ∀ i < n, Z i ω ∉ Set.Ioc (1 / 2 : ℝ) (3 / 2)) :
    max (1 / 2 - srsEmpiricalCdf Z n ω (1 / 2)) 0 ≤
      quantileRem (1 / 2) (gappedCdf (1 / 2)) (srsEmpiricalCdf Z n ω) := by
  let G : ℝ → ℝ := srsEmpiricalCdf Z n ω
  have hG : IsCdf G := isCdf_srsEmpiricalCdf Z hn ω
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  by_cases hlt : G (1 / 2) < 1 / 2
  · have hconst : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), G x = G (1 / 2) := by
      intro x hx
      dsimp only [G]
      rw [srsEmpiricalCdf_apply, srsEmpiricalCdf_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot := hgap i (Finset.mem_range.mp hi)
      by_cases hle : Z i ω ≤ 1 / 2
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hle.trans hx.1)),
          Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
      · push Not at hle
        have hgt : 3 / 2 < Z i ω := by
          by_contra! hle32; exact hnot ⟨hle, hle32⟩
        rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr (hx.2.trans_lt hgt))),
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hle))]
    have hG32 : G (3 / 2) < 1 / 2 := (hconst (3 / 2) ⟨by norm_num, le_rfl⟩).trans_lt hlt
    have hq_ge : 3 / 2 ≤ genInvCdf G (1 / 2) := hG.le_genInvCdf_of_lt hp.2 hG32
    have hF_med : genInvCdf (gappedCdf (1 / 2)) (1 / 2) = 1 / 2 := by
      rw [genInvCdf_gappedCdf_half ⟨by norm_num, by norm_num⟩]; norm_num
    have hhalf_le : 1 / 2 ≤ genInvCdf G (1 / 2) := (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2).trans hq_ge
    rw [max_eq_left (by linarith), quantileRem_apply, hF_med, intervalIntegral.integral_symm,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hhalf_le,
      integral_Ioc_eq_integral_Ioo]
    have hint_neg : IntegrableOn (fun x ↦ -(G x - 1 / 2)) (Set.Ioo (1 / 2) (genInvCdf G (1 / 2))) :=
      (integrableOn_const (C := (1 : ℝ))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
        (hG.monotone.measurable.sub measurable_const).neg.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hG.nonneg x, hG.le_one x], by linarith [hG.nonneg x, hG.le_one x]⟩))
    have hmono := setIntegral_mono_set hint_neg
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
        neg_nonneg.mpr (sub_nonpos.mpr ((hG.lt_genInvCdf_iff hp.1 hp.2).mp hx.2).le)))
      (Eventually.of_forall fun x (hx : x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ↦
        ⟨hx.1, hx.2.trans_le hq_ge⟩)
    have heval : ∫ x in Set.Ioo (1 / 2 : ℝ) (3 / 2), -(G x - 1 / 2) = 1 / 2 - G (1 / 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
          show -(G x - 1 / 2) = 1 / 2 - G (1 / 2) by rw [hconst x ⟨hx.1.le, hx.2.le⟩]; ring,
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]
      ring
    linarith
  · push Not at hlt
    rw [max_eq_right (by linarith)]
    exact quantileRem_nonneg hG hp

private lemma abs_upperLayerInt_gapped_sub_le {Ω : Type*} (Z : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hbdd : ∀ i < n, Z i ω ∈ Set.Icc (0 : ℝ) 2) :
    |upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2) -
        upperLayerInt (gappedCdf (1 / 2)) (1 / 2)| ≤
      (7 / 2 : ℝ) * kolmogorovCdfDist (srsEmpiricalCdf Z n ω) (gappedCdf (1 / 2)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F : ℝ → ℝ := gappedCdf (1 / 2)
  let G : ℝ → ℝ := srsEmpiricalCdf Z n ω
  have hF1 : IsUpperMomentCdf 1 F :=
    isUpperMomentCdf_gappedCdf ⟨by norm_num, by norm_num⟩ zero_lt_one
  have hG1 : IsUpperMomentCdf 1 G := isUpperMomentCdf_srsEmpiricalCdf Z zero_lt_one hn ω
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hF_med : genInvCdf F (1 / 2) = 1 / 2 := by
    dsimp only [F]; rw [genInvCdf_gappedCdf_half ⟨by norm_num, by norm_num⟩]; norm_num
  have hG_med_icc : genInvCdf G (1 / 2) ∈ Set.Icc (0 : ℝ) 2 := by
    dsimp only [G]
    rw [genInvCdf_srsEmpiricalCdf Z hn ω ⟨by norm_num, by norm_num⟩, sampleOrderStat_apply,
      TauCeti.orderStatistic_def]
    exact hbdd _ (Tuple.sort (fun i : Fin n ↦ Z i.1 ω) _).2
  have hq_diff : |genInvCdf G (1 / 2) - genInvCdf F (1 / 2)| ≤ 2 := by
    rw [hF_med, abs_le]; exact ⟨by linarith [hG_med_icc.1], by linarith [hG_med_icc.2]⟩
  have hkol_nn : 0 ≤ kolmogorovCdfDist G F :=
    (abs_nonneg _).trans (abs_sub_le_kolmogorovCdfDist
      (bddAbove_range_abs_sub_of_Icc hG1.isCdf.mem_Icc hF1.isCdf.mem_Icc) 0)
  have hrem_le : |quantileRem (1 / 2) F G| ≤ 2 * kolmogorovCdfDist G F :=
    (abs_quantileRem_le_mul_kolmogorovCdfDist hF1.isCdf hG1.isCdf hp).trans
      (mul_le_mul_of_nonneg_right hq_diff hkol_nn)
  have hG_two {x : ℝ} (hx : 2 ≤ x) : G x = 1 := by
    dsimp only [G]; rw [srsEmpiricalCdf_apply]
    have hsum : ∑ i ∈ Finset.range n, (Set.Iic x).indicator (1 : ℝ → ℝ) (Z i ω) = n := by
      have hind (i : ℕ) (hi : i ∈ Finset.range n) :
          (Set.Iic x).indicator (1 : ℝ → ℝ) (Z i ω) = (1 : ℝ) := by
        have hmem : Z i ω ∈ Set.Iic x := (hbdd i (Finset.mem_range.mp hi)).2.trans hx
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
      rw [Finset.sum_congr rfl hind, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  have htail_eq : ∫ x in Set.Ioi (genInvCdf F (1 / 2)), (F x - G x) =
      ∫ x in Set.Ioc (1 / 2 : ℝ) 2, (F x - G x) := by
    rw [hF_med]
    have hsplit : Set.Ioi (1 / 2 : ℝ) = Set.Ioc (1 / 2) 2 ∪ Set.Ioi 2 := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt x 2).imp (fun h2 ↦ ⟨h, h2⟩) id,
        fun h ↦ h.elim And.left ((by norm_num : (1 / 2 : ℝ) < 2).trans)⟩
    have hdisj : Disjoint (Set.Ioc (1 / 2 : ℝ) 2) (Set.Ioi 2) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
    have hint_all := hF1.integrableOn_sub_Ioi hG1 hp
    rw [hF_med] at hint_all
    have hzero_ioi : ∫ x in Set.Ioi (2 : ℝ), (F x - G x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp only [F]
        rw [gappedCdf_of_two_le ⟨by norm_num, by norm_num⟩ (Set.mem_Ioi.mp hx).le,
          hG_two (Set.mem_Ioi.mp hx).le, sub_self]
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set Set.Ioc_subset_Ioi_self)
        (hint_all.mono_set (Set.Ioi_subset_Ioi (by norm_num))),
      hzero_ioi, add_zero]
  have htail_le : |∫ x in Set.Ioi (genInvCdf F (1 / 2)), (F x - G x)| ≤
      (3 / 2 : ℝ) * kolmogorovCdfDist G F := by
    rw [htail_eq]
    have hb := bddAbove_range_abs_sub_of_Icc hG1.isCdf.mem_Icc hF1.isCdf.mem_Icc
    have hnorm := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc (1 / 2 : ℝ) 2)
      (C := kolmogorovCdfDist G F) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact abs_sub_le_kolmogorovCdfDist hb x
    rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num)] at hnorm
    linarith
  rw [hF1.upperLayerInt_sub_eq hG1 hp]
  calc |(∫ x in Set.Ioi (genInvCdf F (1 / 2)), (F x - G x)) - quantileRem (1 / 2) F G|
      ≤ |∫ x in Set.Ioi (genInvCdf F (1 / 2)), (F x - G x)| + |quantileRem (1 / 2) F G| :=
        abs_sub _ _
    _ ≤ (3 / 2 : ℝ) * kolmogorovCdfDist G F + 2 * kolmogorovCdfDist G F :=
        add_le_add htail_le hrem_le
    _ = (7 / 2 : ℝ) * kolmogorovCdfDist G F := by ring

private lemma sq_le_mul_abs_add_pow_four_div {t M : ℝ} (hM : 0 < M) :
    t ^ 2 ≤ M * |t| + t ^ 4 / M ^ 2 := by
  rcases le_total |t| M with h | h
  · have h1 : t ^ 2 ≤ M * |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    linarith [(by positivity : 0 ≤ t ^ 4 / M ^ 2)]
  · have h1 : t ^ 2 ≤ t ^ 4 / M ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : M ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hM.le h 2
      rw [sq_abs] at h2
      nlinarith [sq_nonneg t]
    linarith [mul_nonneg hM.le (abs_nonneg t)]

private lemma clamp_neg {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    max (-B) (min (-x) B) = -max (-B) (min x B) := by
  rcases lt_or_ge x (-B) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith), max_eq_left h1.le, neg_neg]
  · rcases le_or_gt x B with h2 | h2
    · rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left h2, max_eq_right h1]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith),
        min_eq_right h2.le, max_eq_right (by linarith)]

private lemma abs_sub_clamp_le_sq_div {B : ℝ} (hB : 0 < B) (x : ℝ) :
    |x - max (-B) (min x B)| ≤ x ^ 2 / B := by
  rcases lt_trichotomy x (-B) with hlt | rfl | hgt
  · have hmin : min x B = x := min_eq_left (hlt.trans (by linarith)).le
    rw [hmin, max_eq_left hlt.le, abs_of_nonpos (by linarith), neg_sub, le_div_iff₀ hB]
    nlinarith
  · rw [min_eq_left (by linarith), max_eq_left le_rfl, sub_self, abs_zero]; positivity
  · rcases le_or_gt x B with hle | hgtB
    · rw [min_eq_left hle, max_eq_right hgt.le, sub_self, abs_zero]; positivity
    · rw [min_eq_right hgtB.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        le_div_iff₀ hB]
      nlinarith

/-- Failure of standardized asymptotic normality `\eqref{h-fail-2}` under the gapped distribution
at `a = 1 / 2`: for i.i.d. observations `Z` with marginal law
`(uniformMeasure 0 2).map (gappedTransform (1 / 2))` and any standard Gaussian `W` (`HasLaw W
(gaussianReal 0 1) P'`), `(√n / √(77 / 192)) * (upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2) -
upperLayerInt (gappedCdf (1 / 2)) (1 / 2))` does not converge in distribution to `W`. -/
theorem not_tendstoInDistribution_gapped_upperLayerInt {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, P.map (Z i) =
      (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2)))
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√(n : ℝ) / √(77 / 192 : ℝ)) *
          (upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2) -
            upperLayerInt (gappedCdf (1 / 2)) (1 / 2)))
        atTop W (fun _ ↦ P) P' := by
  intro hconv
  let Q : Measure ℝ := (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))
  have : IsProbabilityMeasure Q := isProbabilityMeasure_map_gappedTransform (1 / 2)
  let F : ℝ → ℝ := gappedCdf (1 / 2)
  have hQ_cdf : ∀ x : ℝ, cdf Q x = F x := fun x ↦ (gappedCdf_apply (1 / 2) x).symm
  have hQ_cdf_fn : (cdf Q : ℝ → ℝ) = F := funext hQ_cdf
  have hF_mom : IsMomentCdf 1 F := isMomentCdf_gappedCdf ⟨by norm_num, by norm_num⟩ zero_lt_one
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let σ : ℝ := √(77 / 192 : ℝ)
  have hσ_pos : 0 < σ := by positivity
  let Δ : ℕ → Ω → ℝ := fun n ω ↦
    (√(n : ℝ) / σ) * (upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2) - upperLayerInt F (1 / 2))
  obtain ⟨K_ks, hK_nn, hK_bound⟩ := exists_fourth_moment_kolmogorovSmirnovDist_iid
  let M : ℝ := √(8 * K_ks + 1)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hM_sq : M ^ 2 = 8 * K_ks + 1 := Real.sq_sqrt (by linarith)
  -- Step 1: Uniform negative expectation bound `∫ ω, Δ n ω ∂P ≤ -c₀` for all `n ≥ 1`.
  let c₀ : ℝ := σ⁻¹ / (16 * M)
  have hc₀_pos : 0 < c₀ := by positivity
  have hmean_le : ∀ n : ℕ, 1 ≤ n → ∫ ω, Δ n ω ∂P ≤ -c₀ := by
    intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hunb : ∀ x : ℝ, ∫ ω, srsEmpiricalCdf Z n ω x ∂P = F x := fun x ↦
      (unbiased_srsEmpiricalCdf hn (fun i _ ↦ hZ i) (fun i _ ↦ hmap i) x).trans (hQ_cdf x)
    have hq_int : Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)) P :=
      integrable_genInvCdf_of_isMomentCdf_one hF_mom
        (Eventually.of_forall fun ω ↦ isMomentCdf_srsEmpiricalCdf Z zero_lt_one hn ω)
        (measurable_srsEmpiricalCdf fun i _ ↦ hZ i) hunb hp
    have hlay_int : Integrable (fun ω ↦ upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2)) P :=
      integrable_upperLayerInt hF_mom.upper
        (Eventually.of_forall fun ω ↦ isUpperMomentCdf_srsEmpiricalCdf Z zero_lt_one hn ω)
        (measurable_srsEmpiricalCdf fun i _ ↦ hZ i) hunb hp hq_int
    have hrem_int : Integrable (fun ω ↦ quantileRem (1 / 2) F (srsEmpiricalCdf Z n ω)) P :=
      integrable_quantileRem_of_integrable_genInvCdf hF_mom.isCdf
        (Eventually.of_forall fun ω ↦ isCdf_srsEmpiricalCdf Z hn ω)
        (measurable_srsEmpiricalCdf fun i _ ↦ hZ i) hp hq_int
    have hbias := upperLayerBias_eq_neg_integral_quantileRem hF_mom.upper
      (Eventually.of_forall fun ω ↦ isUpperMomentCdf_srsEmpiricalCdf Z zero_lt_one hn ω)
      (measurable_srsEmpiricalCdf fun i _ ↦ hZ i) hunb hp hq_int
    have hΔ_exp : ∫ ω, Δ n ω ∂P =
        -(σ⁻¹ * ∫ ω, √(n : ℝ) * quantileRem (1 / 2) F (srsEmpiricalCdf Z n ω) ∂P) := by
      dsimp only [Δ]
      rw [integral_const_mul, integral_sub hlay_int (integrable_const _), integral_const,
        probReal_univ, one_smul, ← upperLayerBias_apply, hbias, integral_const_mul]
      ring
    -- Lower-bound `∫ √n * quantileRem` via `T ω = √n * (1 / 2 - srsEmpiricalCdf Z n ω (1 / 2))`.
    let T : Ω → ℝ := fun ω ↦ √(n : ℝ) * (1 / 2 - srsEmpiricalCdf Z n ω (1 / 2))
    have hT_meas : Measurable T :=
      measurable_const.mul (measurable_const.sub
        (measurable_srsEmpiricalCdf (fun i _ ↦ hZ i) (1 / 2)))
    have hT_bdd : ∀ ω, |T ω| ≤ √(n : ℝ) := fun ω ↦ by
      have hG := isCdf_srsEmpiricalCdf Z hn ω
      dsimp only [T]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hG.le_one (1 / 2)], by linarith [hG.nonneg (1 / 2)]⟩)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have hT_int : Integrable T P :=
      Integrable.of_bound hT_meas.aestronglyMeasurable (√(n : ℝ))
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hT_bdd ω)
    have hT_abs_int : Integrable (fun ω ↦ |T ω|) P := by
      simpa only [Real.norm_eq_abs] using hT_int.norm
    have hF_half : F (1 / 2) = 1 / 2 :=
      gappedCdf_of_mem_gap ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hT_mean : ∫ ω, T ω ∂P = 0 := by
      dsimp only [T]
      have hG_int : Integrable (fun ω ↦ srsEmpiricalCdf Z n ω (1 / 2)) P := by
        simpa only [srsEmpiricalCdf_eq_empiricalCdfOfFintype] using
          integrable_empiricalCdfOfFintype (μ := P) (fun i : Fin n ↦ hZ i.1) (1 / 2)
      rw [integral_const_mul, integral_sub (integrable_const _) hG_int, integral_const,
        probReal_univ, one_smul, hunb (1 / 2), hF_half, sub_self, mul_zero]
    have hT_sq : ∫ ω, (T ω) ^ 2 ∂P = 1 / 4 := by
      have hind_pair : Pairwise fun i j : Fin n ↦ IndepFun (Z i.1) (Z j.1) P :=
        fun _ _ hij ↦ hindep.indepFun (Fin.val_injective.ne hij)
      have hsq_emp := integral_sq_empiricalCdfOfFintype_sub_cdf (μ := P) (Q := Q)
        (fun i : Fin n ↦ hZ i.1) (fun i : Fin n ↦ hmap i.1) hind_pair (1 / 2)
      have hcongr (ω : Ω) : (T ω) ^ 2 =
          (n : ℝ) *
            (empiricalCdfOfFintype (fun i : Fin n ↦ Z i.1 ω) (1 / 2) - cdf Q (1 / 2)) ^ 2 := by
        dsimp only [T]
        rw [mul_pow, Real.sq_sqrt hn_pos.le, srsEmpiricalCdf_eq_empiricalCdfOfFintype,
          hQ_cdf (1 / 2), hF_half]
        ring
      simp_rw [hcongr]
      rw [integral_const_mul, hsq_emp, Fintype.card_fin, hQ_cdf (1 / 2), hF_half]
      field_simp [hn_pos.ne']
      ring
    have hT_pow4_int : Integrable (fun ω ↦ (T ω) ^ 4) P :=
      Integrable.of_bound (hT_meas.pow_const 4).aestronglyMeasurable ((√(n : ℝ)) ^ 4)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity),
            ← abs_of_nonneg (by positivity : 0 ≤ (T ω) ^ 4), abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd ω) 4)
    have hT_pow4 : ∫ ω, (T ω) ^ 4 ∂P ≤ K_ks := by
      let Yks (ω : Ω) : ℝ :=
        (√(n : ℝ) * kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ Z i.1 ω) : Measure ℝ)
          Q) ^ 4
      have hYks_meas : Measurable Yks :=
        (measurable_const.mul
          ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
            (measurable_pi_iff.mpr fun i : Fin n ↦ hZ i.1))).pow_const 4
      have hYks_int : Integrable Yks P :=
        Integrable.of_bound hYks_meas.aestronglyMeasurable ((√(n : ℝ)) ^ 4)
          (Eventually.of_forall fun ω ↦ by
            dsimp only [Yks]; rw [Real.norm_of_nonneg (by positivity)]
            exact pow_le_pow_left₀
              (mul_nonneg (Real.sqrt_nonneg _) (kolmogorovSmirnovDist_nonneg _ _))
              ((mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_le_one _ _)
                (Real.sqrt_nonneg _)).trans_eq (mul_one _)) 4)
      have hpt (ω : Ω) : (T ω) ^ 4 ≤ Yks ω := by
        dsimp only [T, Yks]
        have habs : |√(n : ℝ) * (1 / 2 - srsEmpiricalCdf Z n ω (1 / 2))| ≤
            √(n : ℝ) * kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ Z i.1 ω) :
                Measure ℝ) Q := by
          have hQ_half : cdf Q (1 / 2) = 1 / 2 := (hQ_cdf (1 / 2)).trans hF_half
          have hsub_eq : 1 / 2 - srsEmpiricalCdf Z n ω (1 / 2) =
              cdf Q (1 / 2) - cdf (TauCeti.Probability.empiricalMeasureOfFintype
                (fun i : Fin n ↦ Z i.1 ω) : Measure ℝ) (1 / 2) := by
            rw [hQ_half, srsEmpiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_def]
          rw [hsub_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (abs_cdf_sub_le_kolmogorovSmirnovDist _ Q (1 / 2))
            (Real.sqrt_nonneg _)
        rw [← abs_of_nonneg (by positivity : 0 ≤ (√(n : ℝ) * _) ^ 4), abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 4
      exact (integral_mono hT_pow4_int hYks_int hpt).trans
        (hK_bound P Q hn (fun i : Fin n ↦ Z i.1) (fun i ↦ hZ i.1)
          (hindep.precomp Fin.val_injective) (fun i ↦ hmap i.1))
    have hT_sq_int : Integrable (fun ω ↦ (T ω) ^ 2) P :=
      Integrable.of_bound (hT_meas.pow_const 2).aestronglyMeasurable ((√(n : ℝ)) ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd ω) 2)
    have habs_lb : 1 / (8 * M) ≤ ∫ ω, |T ω| ∂P := by
      have hint_rhs : Integrable (fun ω ↦ M * |T ω| + (T ω) ^ 4 / M ^ 2) P :=
        (hT_abs_int.const_mul M).add (hT_pow4_int.div_const (M ^ 2))
      have hstep := integral_mono hT_sq_int hint_rhs fun ω ↦
        sq_le_mul_abs_add_pow_four_div (t := T ω) hM_pos
      rw [hT_sq, integral_add (hT_abs_int.const_mul M) (hT_pow4_int.div_const (M ^ 2)),
        integral_const_mul, integral_div] at hstep
      have hdiv_le : (∫ ω, (T ω) ^ 4 ∂P) / M ^ 2 ≤ 1 / 8 := by
        rw [hM_sq, div_le_iff₀ (by linarith)]
        linarith [hT_pow4, hK_nn]
      have hmul_lb : 1 / 8 ≤ M * ∫ ω, |T ω| ∂P := by linarith
      rw [div_le_iff₀ (by positivity)]
      have hring : (∫ ω, |T ω| ∂P) * (8 * M) = 8 * (M * ∫ ω, |T ω| ∂P) := by ring
      linarith [hmul_lb, hring]
    have hmax_eq : ∫ ω, max (T ω) 0 ∂P = (1 / 2) * ∫ ω, |T ω| ∂P := by
      have hpt_id (ω : Ω) : max (T ω) 0 = (1 / 2) * (|T ω| + T ω) := by
        rcases le_total (T ω) 0 with h | h
        · rw [max_eq_right h, abs_of_nonpos h]; ring
        · rw [max_eq_left h, abs_of_nonneg h]; ring
      simp_rw [hpt_id]
      rw [integral_const_mul, integral_add hT_abs_int hT_int, hT_mean, add_zero]
    have hrem_lb :
        1 / (16 * M) ≤ ∫ ω, √(n : ℝ) * quantileRem (1 / 2) F (srsEmpiricalCdf Z n ω) ∂P := by
      have hae := ae_mem_Icc_and_notMem_gap_gapped_half hZ hmap n
      have hmax_int : Integrable (fun ω ↦ max (T ω) 0) P :=
        hT_abs_int.mono' (hT_meas.max measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            rcases le_total (T ω) 0 with h | h
            · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
            · rw [max_eq_left h, abs_of_nonneg h])
      have hmono := integral_mono_ae hmax_int (hrem_int.const_mul (√(n : ℝ)))
        (hae.mono fun ω hω ↦ by
          have h1 := quantileRem_gapped_srs_ge_max Z hn fun i hi ↦ (hω i hi).2
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
          have hmul_max :
              √(n : ℝ) * max (1 / 2 - srsEmpiricalCdf Z n ω (1 / 2)) 0 = max (T ω) 0 := by
            rcases le_total (1 / 2 - srsEmpiricalCdf Z n ω (1 / 2)) 0 with h | h
            · rw [max_eq_right h, mul_zero,
                max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)]
            · rw [max_eq_left h, max_eq_left (mul_nonneg (Real.sqrt_nonneg _) h)]
          rwa [hmul_max] at h2)
      rw [hmax_eq] at hmono
      have : (1 / 2 : ℝ) * (1 / (8 * M)) = 1 / (16 * M) := by ring
      linarith [mul_le_mul_of_nonneg_left habs_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hΔ_exp]
    dsimp only [c₀]
    have : σ⁻¹ * (1 / (16 * M)) ≤
        σ⁻¹ * ∫ ω, √(n : ℝ) * quantileRem (1 / 2) F (srsEmpiricalCdf Z n ω) ∂P :=
      mul_le_mul_of_nonneg_left hrem_lb (inv_nonneg.mpr hσ_pos.le)
    linarith [show σ⁻¹ * (1 / (16 * M)) = σ⁻¹ / (16 * M) by ring]
  -- Step 2: Uniform `L²` bound `∫ ω, (Δ n ω) ^ 2 ∂P ≤ C₂` for all `n ≥ 1`.
  let C₂ : ℝ := ((7 / 2) / σ) ^ 2 * (1 + K_ks)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hsq_bound : ∀ n : ℕ, 1 ≤ n →
      Integrable (Δ n) P ∧ Integrable (fun ω ↦ (Δ n ω) ^ 2) P ∧
        ∫ ω, (Δ n ω) ^ 2 ∂P ≤ C₂ := by
    intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hae := ae_mem_Icc_and_notMem_gap_gapped_half hZ hmap n
    let Yks (ω : Ω) : ℝ :=
      √(n : ℝ) * kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ Z i.1 ω) : Measure ℝ) Q
    have hYks_meas : Measurable Yks :=
      measurable_const.mul ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
        (measurable_pi_iff.mpr fun i : Fin n ↦ hZ i.1))
    have hYks4_int : Integrable (fun ω ↦ (Yks ω) ^ 4) P :=
      Integrable.of_bound (hYks_meas.pow_const 4).aestronglyMeasurable ((√(n : ℝ)) ^ 4)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [Yks]; rw [Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀
            (mul_nonneg (Real.sqrt_nonneg _) (kolmogorovSmirnovDist_nonneg _ _))
            ((mul_le_mul_of_nonneg_left (kolmogorovSmirnovDist_le_one _ _)
              (Real.sqrt_nonneg _)).trans_eq (mul_one _)) 4)
    have hΔ_ae : AEMeasurable (Δ n) P := hconv.forall_aemeasurable n
    have hae_le : ∀ᵐ ω ∂P, |Δ n ω| ≤ ((7 / 2) / σ) * Yks ω :=
      hae.mono fun ω hω ↦ by
        dsimp only [Δ, Yks]
        rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hσ_pos.le)]
        have h1 := abs_upperLayerInt_gapped_sub_le Z hn fun i hi ↦ (hω i hi).1
        have hfun : srsEmpiricalCdf Z n ω =
            ↑(empiricalCdfOfFintype (fun i : Fin n ↦ Z i.1 ω)) :=
          funext (srsEmpiricalCdf_eq_empiricalCdfOfFintype Z n ω)
        have hkol : kolmogorovCdfDist (srsEmpiricalCdf Z n ω) F =
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ Z i.1 ω) :
                Measure ℝ) Q := by
          rw [hfun, empiricalCdfOfFintype_def, ← hQ_cdf_fn]
          exact kolmogorovCdfDist_cdf _ Q
        rw [hkol] at h1
        calc (√(n : ℝ) / σ) *
              |upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2) - upperLayerInt F (1 / 2)|
            ≤ (√(n : ℝ) / σ) *
                ((7 / 2 : ℝ) * kolmogorovSmirnovDist
                  (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ Z i.1 ω) :
                    Measure ℝ) Q) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.sqrt_nonneg _) hσ_pos.le)
          _ = ((7 / 2) / σ) * (√(n : ℝ) * kolmogorovSmirnovDist _ Q) := by ring
    have hmaj_sq : Integrable (fun ω ↦ ((7 / 2) / σ) ^ 2 * (1 + (Yks ω) ^ 4)) P :=
      ((integrable_const (1 : ℝ)).add hYks4_int).const_mul (((7 / 2) / σ) ^ 2)
    have hΔ_sq_ae : ∀ᵐ ω ∂P, (Δ n ω) ^ 2 ≤ ((7 / 2) / σ) ^ 2 * (1 + (Yks ω) ^ 4) :=
      hae_le.mono fun ω hω ↦ by
        have hsq1 : (Δ n ω) ^ 2 ≤ (((7 / 2) / σ) * Yks ω) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2
        have hsq2 : (Yks ω) ^ 2 ≤ 1 + (Yks ω) ^ 4 := by nlinarith [sq_nonneg ((Yks ω) ^ 2 - 1)]
        calc (Δ n ω) ^ 2 ≤ ((7 / 2) / σ) ^ 2 * (Yks ω) ^ 2 := by
              linarith [hsq1, mul_pow ((7 / 2) / σ) (Yks ω) 2]
          _ ≤ ((7 / 2) / σ) ^ 2 * (1 + (Yks ω) ^ 4) :=
              mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
    have hΔ_sq_int : Integrable (fun ω ↦ (Δ n ω) ^ 2) P :=
      hmaj_sq.mono' (hΔ_ae.pow_const 2).aestronglyMeasurable
        (hΔ_sq_ae.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    have hΔ_int : Integrable (Δ n) P :=
      ((integrable_const (1 : ℝ)).add hΔ_sq_int).mono' hΔ_ae.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Pi.add_apply]
          have hsq := sq_nonneg (|Δ n ω| - 1)
          rw [sub_sq, sq_abs, mul_one, one_pow] at hsq
          linarith [abs_nonneg (Δ n ω)])
    have hbound : ∫ ω, (Δ n ω) ^ 2 ∂P ≤ C₂ := by
      refine (integral_mono_ae hΔ_sq_int hmaj_sq hΔ_sq_ae).trans ?_
      rw [integral_const_mul, integral_add (integrable_const _) hYks4_int, integral_const,
        probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (hK_bound P Q hn (fun i : Fin n ↦ Z i.1) (fun i ↦ hZ i.1)
          (hindep.precomp Fin.val_injective) (fun i ↦ hmap i.1)) 1)
        (sq_nonneg _)
    exact ⟨hΔ_int, hΔ_sq_int, hbound⟩
  -- Step 3: Odd bounded continuous truncation `g_B` has mean `0` under `gaussianReal 0 1`,
  -- contradicting `∫ Δ n ≤ -c₀` and `∫ (Δ n)^2 ≤ C₂`.
  let B : ℝ := 2 * C₂ / c₀ + 1
  have hB_pos : 0 < B := by positivity
  let gB : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max (-B) (min x B))
    (continuous_const.max (continuous_id.min continuous_const)) B
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left (-B) (min x B), max_le (by linarith) (min_le_right x B)⟩
  have hgB_gauss : ∫ x, gB x ∂(gaussianReal 0 1) = 0 := by
    have hsymm : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have heq : ∫ x, gB x ∂(gaussianReal 0 1) = -∫ x, gB x ∂(gaussianReal 0 1) := by
      calc ∫ x, gB x ∂(gaussianReal 0 1)
          = ∫ x, gB x ∂((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rw [hsymm]
        _ = ∫ x, gB (-x) ∂(gaussianReal 0 1) :=
            integral_map measurable_neg.aemeasurable gB.continuous.aestronglyMeasurable
        _ = ∫ x, -(gB x) ∂(gaussianReal 0 1) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [gB, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
            exact clamp_neg hB_pos.le x
        _ = -∫ x, gB x ∂(gaussianReal 0 1) := integral_neg _
    linarith
  have hgB_W : ∫ ω', gB (W ω') ∂P' = 0 := by
    rw [← integral_map hW.aemeasurable gB.continuous.aestronglyMeasurable, hW.map_eq, hgB_gauss]
  have hgB_lim : Tendsto (fun (n : ℕ) ↦ ∫ ω, gB (Δ n ω) ∂P) atTop (𝓝 0) := by
    simpa only [hgB_W] using
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv gB
  have hsmall := (Metric.tendsto_nhds.mp hgB_lim) (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨n, hn1, hn_small⟩ := ((eventually_ge_atTop 1).and hsmall).exists
  rw [Real.dist_eq, sub_zero] at hn_small
  obtain ⟨hΔ_int, hΔ_sq_int, hΔ_sq_le⟩ := hsq_bound n hn1
  have hgB_int : Integrable (fun ω ↦ gB (Δ n ω)) P :=
    Integrable.of_bound (gB.continuous.measurable.comp_aemeasurable
      (hconv.forall_aemeasurable n)).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ gB.norm_coe_le_norm (Δ n ω) |>.trans
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hB_pos.le _))
  have hsub_int : Integrable (fun ω ↦ Δ n ω - gB (Δ n ω)) P := hΔ_int.sub hgB_int
  have htail_err : |∫ ω, (Δ n ω - gB (Δ n ω)) ∂P| ≤ C₂ / B := by
    have h1 : |∫ ω, (Δ n ω - gB (Δ n ω)) ∂P| ≤ ∫ ω, |Δ n ω - gB (Δ n ω)| ∂P :=
      abs_integral_le_integral_abs
    have hdiff_abs_int : Integrable (fun ω ↦ |Δ n ω - gB (Δ n ω)|) P := by
      simpa only [Real.norm_eq_abs] using hsub_int.norm
    have h2 : ∫ ω, |Δ n ω - gB (Δ n ω)| ∂P ≤ ∫ ω, (Δ n ω) ^ 2 / B ∂P :=
      integral_mono hdiff_abs_int (hΔ_sq_int.div_const B) fun ω ↦ by
        simp only [gB, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        exact abs_sub_clamp_le_sq_div hB_pos (Δ n ω)
    rw [integral_div] at h2
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right hΔ_sq_le hB_pos.le))
  have hCB : C₂ / B ≤ c₀ / 2 := by
    rw [div_le_iff₀ hB_pos]
    have : 2 * C₂ < c₀ * B := by
      dsimp only [B]; rw [mul_add, mul_one, mul_div_cancel₀ _ hc₀_pos.ne']; linarith
    linarith
  have habs_mean : |∫ ω, Δ n ω ∂P| < c₀ := by
    have hdecomp : ∫ ω, Δ n ω ∂P =
        (∫ ω, (Δ n ω - gB (Δ n ω)) ∂P) + ∫ ω, gB (Δ n ω) ∂P := by
      rw [← integral_add hsub_int hgB_int]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    rw [hdecomp]
    calc |(∫ ω, (Δ n ω - gB (Δ n ω)) ∂P) + ∫ ω, gB (Δ n ω) ∂P|
        ≤ |∫ ω, (Δ n ω - gB (Δ n ω)) ∂P| + |∫ ω, gB (Δ n ω) ∂P| := abs_add_le _ _
      _ ≤ C₂ / B + |∫ ω, gB (Δ n ω) ∂P| := add_le_add_left htail_err _
      _ < c₀ / 2 + c₀ / 2 := by linarith
      _ = c₀ := by ring
  have hneg := hmean_le n hn1
  linarith [neg_le_abs (∫ ω, Δ n ω ∂P)]

/-- Non-vacuous product-space inhabitation witness constructing an explicit probability space
`(ℕ → ℝ, Measure.infinitePi ...)` and i.i.d. coordinate process `Z` with marginal law
`(uniformMeasure 0 2).map (gappedTransform (1 / 2))` on which both median quantile consistency and
standardized asymptotic normality of the empirical upper-layer integral fail. -/
theorem exists_gapped_srs_counterexample_witness :
    let Q : Measure ℝ := (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))
    have : IsProbabilityMeasure Q := isProbabilityMeasure_map_gappedTransform (1 / 2)
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ Q)
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    Nontrivial (ℕ → ℝ) ∧
      (∀ i, Measurable (Z i)) ∧
      iIndepFun Z P ∧
      (∀ i, P.map (Z i) = Q) ∧
      ¬ TendstoInMeasure P (fun n ω ↦ genInvCdf (srsEmpiricalCdf Z n ω) (1 / 2)) atTop
          (fun _ ↦ genInvCdf (gappedCdf (1 / 2)) (1 / 2)) ∧
      ¬ TendstoInDistribution
          (fun (n : ℕ) ω ↦ (√(n : ℝ) / √(77 / 192 : ℝ)) *
            (upperLayerInt (srsEmpiricalCdf Z n ω) (1 / 2) -
              upperLayerInt (gappedCdf (1 / 2)) (1 / 2)))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let Q : Measure ℝ := (TauCeti.Probability.uniformMeasure 0 2).map (gappedTransform (1 / 2))
  have : IsProbabilityMeasure Q := isProbabilityMeasure_map_gappedTransform (1 / 2)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun Z P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)
  have hmap : ∀ i, P.map (Z i) = Q :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq
  have hW : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨inferInstance, hZ, hindep, hmap,
    not_tendstoInMeasure_genInvCdf_gapped_srs hZ hindep hmap,
    not_tendstoInDistribution_gapped_upperLayerInt hZ hindep hmap hW⟩

end GappedSrsCounterexample

end Papers.arxiv_2501_17722
