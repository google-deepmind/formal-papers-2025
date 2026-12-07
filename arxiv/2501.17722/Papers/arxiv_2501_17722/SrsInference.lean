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

public import Papers.arxiv_2501_17722.SrsConsistencyBias
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Simple Random Sample Finite-Sample Bias, Small-Sample Counterexample, and Asymptotic Normality

Finite-sample bias formulas and sign bounds, small-sample ($n = 1$) integrability counterexample,
scaled $\sqrt{n}$ expansions, and central limit theorems for upper-, lower-, and middle-layer
integrated quantiles under simple random sampling (re-exporting
`Papers.«arxiv-2501.17722».SrsConsistencyBias`).

## Main declarations

* `Papers.«arxiv-2501.17722».integrable_upperLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».upperLayerBias_srsEmpiricalCdf_eq`,
  `Papers.«arxiv-2501.17722».upperLayerBias_srsEmpiricalCdf_nonpos`,
  `Papers.«arxiv-2501.17722».eventually_upperLayerBias_srsEmpiricalCdf_nonpos`,
  `Papers.«arxiv-2501.17722».upperLayerBias_srsEmpiricalCdf_nonpos_of_isMomentCdf_one`:
  finite-sample and asymptotic upper-layer SRS bias formulas and non-positivity.
* `Papers.«arxiv-2501.17722».integrable_lowerLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_srsEmpiricalCdf_eq`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_srsEmpiricalCdf_nonneg`,
  `Papers.«arxiv-2501.17722».eventually_lowerLayerBias_srsEmpiricalCdf_nonneg`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_srsEmpiricalCdf_nonneg_of_isMomentCdf_one`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_srsEmpiricalCdf_eq_neg_upperLayerBias`,
  `Papers.«arxiv-2501.17722».middleLayerBias_srsEmpiricalCdf_eq`,
  `Papers.«arxiv-2501.17722».eventually_middleLayerBias_srsEmpiricalCdf_eq`:
  lower- and middle-layer SRS bias formulas, non-negativity, and anti-symmetry.
* `Papers.«arxiv-2501.17722».not_forall_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf`:
  genuine i.i.d. probability-space counterexample at $n = 1$ with $F \in \mathcal{F}^+_1 \cap
  \mathcal{T}_{1/4}$ where empirical quantiles and upper-layer integrals fail to be integrable.
* `Papers.«arxiv-2501.17722».sqrt_mul_upperLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».sqrt_mul_lowerLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».sqrt_mul_middleLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_upperLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_lowerLayerInt_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».tendstoInDistribution_middleLayerInt_srsEmpiricalCdf`: linearized
  $\sqrt{n}$ expansions and asymptotic normality of SRS layer quantile integrals.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{example-upper2}`, `\eqref{bias-upper-srs}`, `\label{note+epsilon}`:
  `integrable_upperLayerInt_srsEmpiricalCdf`, `upperLayerBias_srsEmpiricalCdf_eq`,
  `upperLayerBias_srsEmpiricalCdf_nonpos`, `eventually_upperLayerBias_srsEmpiricalCdf_nonpos`,
  `upperLayerBias_srsEmpiricalCdf_nonpos_of_isMomentCdf_one`,
  `not_forall_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf`.
* `\label{example-upper3}`, `\eqref{normality-upper}`, `\eqref{normality-upper-var2}`:
  `sqrt_mul_upperLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `tendstoInDistribution_upperLayerInt_srsEmpiricalCdf`.
* `\label{example-lower2}`, `\eqref{bias-lower-srs}`, `\label{note-epsilon}`,
  `\label{example-lower2a}`:
  `integrable_lowerLayerInt_srsEmpiricalCdf`, `lowerLayerBias_srsEmpiricalCdf_eq`,
  `lowerLayerBias_srsEmpiricalCdf_nonneg`, `eventually_lowerLayerBias_srsEmpiricalCdf_nonneg`,
  `lowerLayerBias_srsEmpiricalCdf_nonneg_of_isMomentCdf_one`,
  `lowerLayerBias_srsEmpiricalCdf_eq_neg_upperLayerBias`.
* `\label{example-lower3}`, `\eqref{normality-lower}`, `\eqref{normality-lower-var2}`:
  `sqrt_mul_lowerLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `tendstoInDistribution_lowerLayerInt_srsEmpiricalCdf`.
* `\label{example-middle2}`:
  `middleLayerBias_srsEmpiricalCdf_eq`, `eventually_middleLayerBias_srsEmpiricalCdf_eq`.
* `\label{example-middle3}`, `\eqref{normality-middle}`, `\eqref{normality-middle-var2}`:
  `sqrt_mul_middleLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure`,
  `tendstoInDistribution_middleLayerInt_srsEmpiricalCdf`.

## Formalization notes

* In `\label{example-upper2}`, `\label{example-lower2}`, and `\label{example-middle2}`, the text
  applies `\label{corollary-2upper}`, `\label{corollary-2lower}`, and `\label{corollary-2middle}`
  (which require $\mathbb{E}(F_n^{-1}(p)) \in \mathbb{R}$ for every $n \in \mathbb{N}$) to
  $F_{n,\mathrm{srs}}$ under $F \in \mathcal{T}_\varepsilon$ for an arbitrary $\varepsilon > 0$,
  citing Sen (1974, Proposition 2, p. 679). However, Sen's proposition requires sample size large
  enough that $\varepsilon \lceil n p \rceil > 1$ (for the lower tail) and
  $\varepsilon (n - \lceil n p \rceil + 1) > 1$ (for the upper tail). When $\varepsilon \in (0, 1)$
  and $n = 1$, an independent sequence with $F \in \mathcal{F}^+_1 \cap \mathcal{T}_{1/4}$ can have
  $\mathbb{E}|F_{1,\mathrm{srs}}^{-1}(p)| = \infty$ for every $p \in (0, 1)$, as shown in
  `not_forall_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf`. The bias formulas and sign
  bounds are formalized under the exact Sen thresholds (hence eventually as $n \to \infty$), as
  well as for all $n \ge 1$ when $F \in \mathcal{F}_1$.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private SRS unbiasedness and central-limit-theorem helpers -/

section SrsInferenceHelpers

private lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma srs_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : IsCdf F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) (i : ℕ) :
    P.map (X i) = hF.toStieltjesFunction.measure :=
  map_eq_stieltjesMeasure_of_cdf_eq hF (hX i).aemeasurable (hFX i)

private lemma srs_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) (i : ℕ) :
    IdentDistrib (X i) (X 0) P P :=
  ⟨(hX i).aemeasurable, (hX 0).aemeasurable,
    by rw [srs_map_eq hF hX hFX i, srs_map_eq hF hX hFX 0]⟩

private lemma srs_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∫ ω, srsEmpiricalCdf X n ω x ∂P = F x := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  rw [unbiased_srsEmpiricalCdf hn (fun i _ ↦ hX i) (fun i _ ↦ srs_map_eq hF hX hFX i) x,
    hF.cdf_measure]

private lemma tendstoInDistribution_sqrt_mul_sampleMean_sub {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 Var[Y 0; P].toNNReal) P')
    (hY_meas : ∀ i, Measurable (Y i)) (hY_lp : MemLp (Y 0) 2 P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P))
      atTop Z (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ hY_lp hY_indep hY_ident
  refine (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (X := fun (n : ℕ) ω ↦
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P))
    (Y := fun (n : ℕ) ω ↦
      (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - (n : ℝ) * ∫ ω', Y 0 ω' ∂P))
    (fun n ↦ ((((Finset.measurable_sum _ fun i _ ↦ hY_meas i).const_mul _).sub_const _).const_mul
      _).aemeasurable)
    (fun n ↦ (((Finset.measurable_sum _ fun i _ ↦ hY_meas i).sub_const _).const_mul
      _).aemeasurable) ?_).mpr hclt
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hzero (ω : Ω) :
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P) -
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - (n : ℝ) * ∫ ω', Y 0 ω' ∂P) = 0 := by
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_pos.ne', hsqrt_ne]
    rw [hsq]; ring
  have hempty : {ω | ε < |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P) -
      (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, Y i ω - (n : ℝ) * ∫ ω', Y 0 ω' ∂P) - 0|} = ∅ := by
    ext ω; simp [hzero ω, not_lt.mpr hε.le]
  rw [hempty, measureReal_empty]

end SrsInferenceHelpers

/-! ### Finite-sample SRS layer bias formulas, sign bounds, and $n = 1$ counterexample -/

section SrsBiasAndCounterexample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrability of `upperLayerInt (srsEmpiricalCdf X n ω) p` under `IsUpperMomentCdf 1 F`,
`IsSenTailCdf ε F`, and `1 < ε * ⌈n * p⌉`. -/
theorem integrable_upperLayerInt_srsEmpiricalCdf {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ)) :
    Integrable (fun ω ↦ upperLayerInt (srsEmpiricalCdf X n ω) p) P :=
  integrable_upperLayerInt hF
    (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
    (integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).2 hX hindep hFX hp hn hpow)

/-- Exact finite-sample SRS upper-layer bias formula under `IsUpperMomentCdf 1 F`,
`IsSenTailCdf ε F`, and `1 < ε * ⌈n * p⌉`. -/
theorem upperLayerBias_srsEmpiricalCdf_eq {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ)) :
    upperLayerBias P F (srsEmpiricalCdf X n) p =
      -∫ ω, quantileRem p F (srsEmpiricalCdf X n ω) ∂P :=
  upperLayerBias_eq_neg_integral_quantileRem hF
    (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
    (integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).2 hX hindep hFX hp hn hpow)

/-- Non-positive SRS upper-layer bias under `IsUpperMomentCdf 1 F`, `IsSenTailCdf ε F`, and
`1 < ε * ⌈n * p⌉`. -/
theorem upperLayerBias_srsEmpiricalCdf_nonpos {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * (Nat.ceil ((n : ℝ) * p) : ℝ)) :
    upperLayerBias P F (srsEmpiricalCdf X n) p ≤ 0 :=
  upperLayerBias_nonpos hF
    (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
    (integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).2 hX hindep hFX hp hn hpow)

/-- Eventually-in-`n` non-positive SRS upper-layer bias under `IsUpperMomentCdf 1 F` and
`IsSenTailCdf ε F`. -/
theorem eventually_upperLayerBias_srsEmpiricalCdf_nonpos {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop,
      upperLayerBias P F (srsEmpiricalCdf X n) p =
          -∫ ω, quantileRem p F (srsEmpiricalCdf X n ω) ∂P ∧
        upperLayerBias P F (srsEmpiricalCdf X n) p ≤ 0 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_integrable_genInvCdf_srsEmpiricalCdf_of_upperMoment_lowerTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).2 hX hindep hFX hp] with n hn hq
  exact ⟨upperLayerBias_eq_neg_integral_quantileRem hF
      (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq,
    upperLayerBias_nonpos hF
      (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq⟩

/-- Under the two-sided first-moment condition `IsMomentCdf 1 F`, `upperLayerInt` is integrable and
`upperLayerBias P F (srsEmpiricalCdf X n) p ≤ 0` holds for every `n ≥ 1`. -/
theorem upperLayerBias_srsEmpiricalCdf_nonpos_of_isMomentCdf_one {F : ℝ → ℝ}
    (hF : IsMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ upperLayerInt (srsEmpiricalCdf X n ω) p) P ∧
      upperLayerBias P F (srsEmpiricalCdf X n) p =
        -∫ ω, quantileRem p F (srsEmpiricalCdf X n ω) ∂P ∧
      upperLayerBias P F (srsEmpiricalCdf X n) p ≤ 0 := by
  have hq := integrable_genInvCdf_of_isMomentCdf_one hF
    (Eventually.of_forall (isMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
  exact ⟨integrable_upperLayerInt hF.upper
      (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq,
    upperLayerBias_eq_neg_integral_quantileRem hF.upper
      (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq,
    upperLayerBias_nonpos hF.upper
      (Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq⟩

/-- Integrability of `lowerLayerInt (srsEmpiricalCdf X n ω) p` under `IsLowerMomentCdf 1 F`,
`IsSenTailCdf ε F`, and `1 < ε * (n - ⌈n * p⌉ + 1)`. -/
theorem integrable_lowerLayerInt_srsEmpiricalCdf {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ)) :
    Integrable (fun ω ↦ lowerLayerInt (srsEmpiricalCdf X n ω) p) P :=
  integrable_lowerLayerInt hF
    (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
    (integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).1 hX hindep hFX hp hn hpow)

/-- Exact finite-sample SRS lower-layer bias formula under `IsLowerMomentCdf 1 F`,
`IsSenTailCdf ε F`, and `1 < ε * (n - ⌈n * p⌉ + 1)`. -/
theorem lowerLayerBias_srsEmpiricalCdf_eq {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ)) :
    lowerLayerBias P F (srsEmpiricalCdf X n) p =
      ∫ ω, quantileRem p F (srsEmpiricalCdf X n ω) ∂P :=
  lowerLayerBias_eq_integral_quantileRem hF
    (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
    (integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).1 hX hindep hFX hp hn hpow)

/-- Non-negative SRS lower-layer bias under `IsLowerMomentCdf 1 F`, `IsSenTailCdf ε F`, and
`1 < ε * (n - ⌈n * p⌉ + 1)`. -/
theorem lowerLayerBias_srsEmpiricalCdf_nonneg {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) (hpow : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p) + 1 : ℕ) : ℝ)) :
    0 ≤ lowerLayerBias P F (srsEmpiricalCdf X n) p :=
  lowerLayerBias_nonneg hF
    (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
    (integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).1 hX hindep hFX hp hn hpow)

/-- Eventually-in-`n` non-negative SRS lower-layer bias under `IsLowerMomentCdf 1 F` and
`IsSenTailCdf ε F`. -/
theorem eventually_lowerLayerBias_srsEmpiricalCdf_nonneg {ε : ℝ} {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᶠ n in atTop,
      lowerLayerBias P F (srsEmpiricalCdf X n) p =
          ∫ ω, quantileRem p F (srsEmpiricalCdf X n ω) ∂P ∧
        0 ≤ lowerLayerBias P F (srsEmpiricalCdf X n) p := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_integrable_genInvCdf_srsEmpiricalCdf_of_lowerMoment_upperTail hF
      (isSenTailCdf_iff_upper_and_lower.mp hSen).1 hX hindep hFX hp] with n hn hq
  exact ⟨lowerLayerBias_eq_integral_quantileRem hF
      (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq,
    lowerLayerBias_nonneg hF
      (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq⟩

/-- Under the two-sided first-moment condition `IsMomentCdf 1 F`, `lowerLayerInt` is integrable and
`0 ≤ lowerLayerBias P F (srsEmpiricalCdf X n) p` holds for every `n ≥ 1`. -/
theorem lowerLayerBias_srsEmpiricalCdf_nonneg_of_isMomentCdf_one {F : ℝ → ℝ}
    (hF : IsMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ lowerLayerInt (srsEmpiricalCdf X n ω) p) P ∧
      lowerLayerBias P F (srsEmpiricalCdf X n) p =
        ∫ ω, quantileRem p F (srsEmpiricalCdf X n ω) ∂P ∧
      0 ≤ lowerLayerBias P F (srsEmpiricalCdf X n) p := by
  have hq := integrable_genInvCdf_of_isMomentCdf_one hF
    (Eventually.of_forall (isMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp
  exact ⟨integrable_lowerLayerInt hF.lower
      (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq,
    lowerLayerBias_eq_integral_quantileRem hF.lower
      (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq,
    lowerLayerBias_nonneg hF.lower
      (Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
      (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp hq⟩

/-- Anti-symmetry `lowerLayerBias = -upperLayerBias` for `srsEmpiricalCdf X n` for all `n ≥ 1`
when `IsMomentCdf 1 F`. -/
theorem lowerLayerBias_srsEmpiricalCdf_eq_neg_upperLayerBias {F : ℝ → ℝ}
    (hF : IsMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    lowerLayerBias P F (srsEmpiricalCdf X n) p = -upperLayerBias P F (srsEmpiricalCdf X n) p :=
  lowerLayerBias_eq_neg_upperLayerBias hF
    (Eventually.of_forall (isMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hF.isCdf hX hFX hn) hp

/-- Exact finite-sample SRS middle-layer bias formula under `IsSenTailCdf ε F` when the lower
threshold at `p₁` and upper threshold at `p₂` hold. -/
theorem middleLayerBias_srsEmpiricalCdf_eq {ε : ℝ} {F : ℝ → ℝ}
    (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hpow₁ : 1 < ε * (Nat.ceil ((n : ℝ) * p₁) : ℝ))
    (hpow₂ : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p₂) + 1 : ℕ) : ℝ)) :
    middleLayerBias P F (srsEmpiricalCdf X n) p₁ p₂ =
      (∫ ω, quantileRem p₂ F (srsEmpiricalCdf X n ω) ∂P) -
        ∫ ω, quantileRem p₁ F (srsEmpiricalCdf X n ω) ∂P := by
  have hm12 : Nat.ceil ((n : ℝ) * p₁) ≤ Nat.ceil ((n : ℝ) * p₂) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hp₁₂.le (Nat.cast_nonneg n))
  have hpow₁_up : 1 < ε * ((n - Nat.ceil ((n : ℝ) * p₁) + 1 : ℕ) : ℝ) :=
    hpow₂.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega :
      n - Nat.ceil ((n : ℝ) * p₂) + 1 ≤ n - Nat.ceil ((n : ℝ) * p₁) + 1)) hSen.pos.le)
  have hpow₂_low : 1 < ε * (Nat.ceil ((n : ℝ) * p₂) : ℝ) :=
    hpow₁.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hm12) hSen.pos.le)
  exact middleLayerBias_eq_sub_integral_quantileRem hSen.isCdf
    (Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hSen.isCdf hX hFX hn) hp₁ hp₁₂ hp₂
    (integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf hSen hX hindep hFX
      ⟨hp₁, hp₁₂.trans hp₂⟩ hn hpow₁ hpow₁_up)
    (integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf hSen hX hindep hFX
      ⟨hp₁.trans hp₁₂, hp₂⟩ hn hpow₂_low hpow₂)

/-- Eventually-in-`n` SRS middle-layer bias formula under `IsSenTailCdf ε F` for
`0 < p₁ < p₂ < 1`. -/
theorem eventually_middleLayerBias_srsEmpiricalCdf_eq {ε : ℝ} {F : ℝ → ℝ}
    (hSen : IsSenTailCdf ε F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    ∀ᶠ n in atTop,
      middleLayerBias P F (srsEmpiricalCdf X n) p₁ p₂ =
        (∫ ω, quantileRem p₂ F (srsEmpiricalCdf X n ω) ∂P) -
          ∫ ω, quantileRem p₁ F (srsEmpiricalCdf X n ω) ∂P := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf hSen hX hindep hFX
      ⟨hp₁, hp₁₂.trans hp₂⟩,
    eventually_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf hSen hX hindep hFX
      ⟨hp₁.trans hp₁₂, hp₂⟩] with n hn hq1 hq2
  exact middleLayerBias_eq_sub_integral_quantileRem hSen.isCdf
    (Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
    (measurable_srsEmpiricalCdf fun i _ ↦ hX i) (srs_unbiased hSen.isCdf hX hFX hn) hp₁ hp₁₂ hp₂
    hq1 hq2

/-- Small-sample ($n = 1$) counterexample to universal order-statistic integrability under
`IsUpperMomentCdf 1 F` and `IsSenTailCdf (1 / 4) F`: negated $\mathrm{Pareto}(1, 1/2)$ random
variables satisfy both conditions yet have non-integrable empirical quantile and upper-layer
integral at $n = 1$ for every $p \in (0, 1)$. -/
theorem not_forall_integrable_genInvCdf_srsEmpiricalCdf_of_isSenTailCdf :
    let ν : Measure ℝ := paretoMeasure 1 (1 / 2)
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ -ω i
    let F : ℝ → ℝ := cdf (ν.map Neg.neg)
    have : IsProbabilityMeasure ν := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
    IsProbabilityMeasure P₀ ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P₀ ∧
      (∀ i x, P₀.real {ω | X i ω ≤ x} = F x) ∧
      IsUpperMomentCdf 1 F ∧
      IsSenTailCdf (1 / 4) F ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ¬ Integrable (fun ω ↦ genInvCdf (srsEmpiricalCdf X 1 ω) p) P₀ ∧
          ¬ Integrable (fun ω ↦ upperLayerInt (srsEmpiricalCdf X 1 ω) p) P₀ := by
  intro ν P₀ X F hprob_ν
  let Q : Measure ℝ := ν.map Neg.neg
  have hprob_Q : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).neg
  have hX_indep : iIndepFun X P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hX_map (i : ℕ) : P₀.map (X i) = Q := by
    have heval : P₀.map (fun ω : ℕ → ℝ ↦ ω i) = ν :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).map_eq
    exact (Measure.map_map measurable_neg (measurable_pi_apply i)).symm.trans
      (congrArg (Measure.map Neg.neg) heval)
  have hFX (i : ℕ) (x : ℝ) : P₀.real {ω | X i ω ≤ x} = F x := by
    change P₀.real (X i ⁻¹' Set.Iic x) = cdf Q x
    rw [cdf_eq_real, ← hX_map i, Measure.real_def, Measure.real_def,
      Measure.map_apply (hX_meas i) measurableSet_Iic]
  have hν_sing (a : ℝ) : ν {a} = 0 := by
    rw [show ν = volume.withDensity fun x ↦ ENNReal.ofReal (paretoPDFReal 1 (1 / 2) x) from
      TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal 1 (1 / 2),
      withDensity_apply _ (measurableSet_singleton a),
      Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := a)), lintegral_zero_measure]
  have hF_eq (x : ℝ) : F x = 1 - cdf ν (-x) := by
    change cdf Q x = 1 - cdf ν (-x)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic x = Set.Ici (-x) := by ext y; simp
    have hsingleton : ν (Set.Ici (-x)) = ν (Set.Ioi (-x)) := by
      rw [← Set.Ioi_union_left, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton _), hν_sing (-x), add_zero]
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic, hpre,
      hsingleton, ← Measure.real_def, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hFc : IsCdf F := isCdf_cdf Q
  have hF_one_of_gt_neg_one {x : ℝ} (hx : -1 < x) : F x = 1 := by
    rw [hF_eq x, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) (-x),
      ite_eq_left (by linarith), sub_zero]
  have hF_upper : IsUpperMomentCdf 1 F := by
    refine isUpperMomentCdf_iff.mpr
      ⟨hFc, (integrableOn_zero (s := Set.Ioo (0 : ℝ) 1)).congr_fun (fun u hu ↦ ?_)
        measurableSet_Ioo⟩
    have hq_nonpos : genInvCdf F u ≤ 0 :=
      hFc.genInvCdf_le_of_le hu.1 (hu.2.le.trans_eq (hF_one_of_gt_neg_one (by norm_num)).symm)
    simp [max_eq_right hq_nonpos]
  have hF_sen : IsSenTailCdf (1 / 4) F := by
    refine isSenTailCdf_iff.mpr ⟨by norm_num, hFc, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    rw [hF_one_of_gt_neg_one (by linarith), sub_self, zero_add, hF_eq (-x), neg_neg,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) x,
      ite_eq_right (not_lt.mpr hx)]
    ring_nf
    rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
    norm_num
  have hnot_X0 : ¬ Integrable (X 0) P₀ := by
    intro hint
    have hint_eval : Integrable (Function.eval 0) P₀ :=
      hint.neg.congr (Eventually.of_forall fun ω ↦ neg_neg (ω 0))
    have hint_id : Integrable id ν := by
      have heval := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).map_eq
      rw [← heval]
      exact (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable
        ).mpr hint_eval
    exact TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one (by norm_num)
      (by norm_num) hint_id
  refine ⟨inferInstance, hX_meas, hX_indep, hFX, hF_upper, hF_sen, fun p hp ↦ ?_⟩
  have hceil_p : Nat.ceil p = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simpa using hp.1, by simpa using hp.2.le⟩
  have hceil1 : Nat.ceil (((1 : ℕ) : ℝ) * p) = 1 := by simpa using hceil_p
  have hord0 (ω : ℕ → ℝ) : sampleOrderStat X 1 ω ⟨0, zero_lt_one⟩ = X 0 ω := by
    have : Nonempty (Fin 1) := ⟨0⟩
    rw [sampleOrderStat_zero X le_rfl ω]
    refine le_antisymm
      (Finset.inf'_le (fun i : Fin 1 ↦ X i.1 ω) (Finset.mem_univ (0 : Fin 1)))
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    have hi : i.1 = 0 := by omega
    rw [hi]
  have hq_eq (ω : ℕ → ℝ) : genInvCdf (srsEmpiricalCdf X 1 ω) p = X 0 ω := by
    rw [genInvCdf_srsEmpiricalCdf X le_rfl ω ⟨hp.1, hp.2.le⟩]
    have hidx : (⟨Nat.ceil (((1 : ℕ) : ℝ) * p) - 1, by
        have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg 1) hp.2.le); omega⟩ :
        Fin 1) = ⟨0, zero_lt_one⟩ := by ext; simp [hceil_p]
    rw [hidx, hord0 ω]
  have hup_eq (ω : ℕ → ℝ) : upperLayerInt (srsEmpiricalCdf X 1 ω) p = (1 - p) * X 0 ω := by
    rw [upperLayerInt_srsEmpiricalCdf X le_rfl ω hp]
    have hempty : (Finset.univ.filter fun j : Fin 1 ↦ Nat.ceil (((1 : ℕ) : ℝ) * p) ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, hceil1]; omega
    have hidx : (⟨Nat.ceil (((1 : ℕ) : ℝ) * p) - 1, by
        have := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg 1) hp.2.le); omega⟩ :
        Fin 1) = ⟨0, zero_lt_one⟩ := by ext; simp [hceil_p]
    rw [hempty, Finset.sum_empty, mul_zero, zero_add, hidx, hord0 ω, hceil1, Nat.cast_one, div_one]
  refine ⟨fun h ↦ hnot_X0 (h.congr (Eventually.of_forall hq_eq)), fun h ↦ hnot_X0 ?_⟩
  have hpos : (1 - p) ≠ 0 := (sub_pos.mpr hp.2).ne'
  exact ((h.const_mul (1 - p)⁻¹).congr (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [hup_eq ω, inv_mul_cancel_left₀ hpos]))

end SrsBiasAndCounterexample

/-! ### Linearized $\sqrt{n}$ expansions and asymptotic normality of SRS layer integrals -/

section AsymptoticNormality

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Scaled $\sqrt{n}$ asymptotic expansion in probability for
`upperLayerInt (srsEmpiricalCdf X n ω) p` when `IsUpperMomentCdf 1 F` and `genInvCdf F` is
continuous at `p ∈ Set.Ioo 0 1`. -/
theorem sqrt_mul_upperLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (srsEmpiricalCdf X n ω) p - upperLayerInt F p) -
        √(n : ℝ) * ∫ x in Set.Ioi (genInvCdf F p), (F x - srsEmpiricalCdf X n ω x))
      atTop (fun _ ↦ 0) :=
  mul_upperLayerInt_sub_tendstoInMeasure hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    hp (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF.isCdf
      ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
      hp hcont
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hη)
      hδ)
    (fun _ hη ↦
      isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hη)

/-- Scaled $\sqrt{n}$ asymptotic expansion in probability for
`lowerLayerInt (srsEmpiricalCdf X n ω) p` when `IsLowerMomentCdf 1 F` and `genInvCdf F` is
continuous at `p ∈ Set.Ioo 0 1`. -/
theorem sqrt_mul_lowerLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lowerLayerInt (srsEmpiricalCdf X n ω) p - lowerLayerInt F p) -
        √(n : ℝ) * ∫ x in Set.Iic (genInvCdf F p), (F x - srsEmpiricalCdf X n ω x))
      atTop (fun _ ↦ 0) :=
  mul_lowerLayerInt_sub_tendstoInMeasure hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    hp (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF.isCdf
      ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
      hp hcont
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hη)
      hδ)
    (fun _ hη ↦
      isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hη)

/-- Scaled $\sqrt{n}$ asymptotic expansion in probability for
`middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂` when `genInvCdf F` is continuous at `p₁` and `p₂`. -/
theorem sqrt_mul_middleLayerInt_srsEmpiricalCdf_sub_tendstoInMeasure {F : ℝ → ℝ}
    (hF : IsCdf F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
          √(n : ℝ) * ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - srsEmpiricalCdf X n ω x))
      atTop (fun _ ↦ 0) :=
  mul_middleLayerInt_sub_tendstoInMeasure hF
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
    hp₁ hp₁₂ hp₂ (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF
      ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
      ⟨hp₁, hp₁₂.trans hp₂⟩ hcont₁
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hη) hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF
      ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
      ⟨hp₁.trans hp₁₂, hp₂⟩ hcont₂
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hη) hδ)
    (fun _ hη ↦ isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hη)

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_sqrt_natCast_mul {g : ℕ → Ω → ℝ}
    (hg : ∀ n ≥ 1, Measurable (g n)) (n : ℕ) :
    AEMeasurable (fun ω ↦ √(n : ℝ) * g n ω) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun ω : Ω ↦ √((0 : ℕ) : ℝ) * g 0 ω) = fun _ ↦ 0 := by
      ext ω; rw [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    rw [h0]; exact aemeasurable_const
  · exact ((hg n hn).const_mul _).aemeasurable

/-- Asymptotic normality of the SRS empirical upper-layer quantile integral when
`IsUpperMomentCdf 2 F` and `genInvCdf F` is continuous at `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInDistribution_upperLayerInt_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω ↦ upperExcessRV F p (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (srsEmpiricalCdf X n ω) p - upperLayerInt F p))
      atTop Z (fun _ ↦ P) P' := by
  have hF1 := hF.to_one
  have hmeas_int (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) *
      ((∫ x in Set.Ioi (genInvCdf F p), (1 - srsEmpiricalCdf X n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x))) P :=
    aemeasurable_sqrt_natCast_mul (fun m hm ↦
      (measurable_setIntegral_one_sub_cdf_eval (isCdf_srsEmpiricalCdf X hm)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) _).sub_const _) n
  refine (tendstoInDistribution_mul_upperLayerInt_iff_of_continuousAt hF1
    (F_n := srsEmpiricalCdf X)
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      Eventually.of_forall (isUpperMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    hp hcont tendsto_sqrt_natCast_atTop
    (fun _ hη ↦
      isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hη)
    (aemeasurable_sqrt_natCast_mul fun m hm ↦
      (measurable_upperLayerInt_eval (isCdf_srsEmpiricalCdf X hm)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) hp).sub_const _)
    hmeas_int Z).mpr ?_
  let Y : ℕ → Ω → ℝ := fun i ω ↦ upperExcessRV F p (X i ω)
  have hmeas_u := measurable_upperExcessRV F p
  have hclt := tendstoInDistribution_sqrt_mul_sampleMean_sub (Y := Y) hZ
    (fun i ↦ hmeas_u.comp (hX i))
    (hF.memLp_two_upperExcessRV (hX 0).aemeasurable (hFX 0))
    (hindep.comp (fun _ ↦ upperExcessRV F p) (fun _ ↦ hmeas_u))
    (fun i ↦ (srs_identDistrib hF.isCdf hX hFX i).comp hmeas_u)
  refine (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (X := fun (n : ℕ) ω ↦ √(n : ℝ) *
      ((∫ x in Set.Ioi (genInvCdf F p), (1 - srsEmpiricalCdf X n ω x)) -
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)))
    (Y := fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P))
    hmeas_int
    (fun n ↦ ((((Finset.measurable_sum _ fun i _ ↦ hmeas_u.comp (hX i)).const_mul _).sub_const
      _).const_mul _).aemeasurable) ?_).mpr hclt
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hexp := hF1.integral_upperExcessRV_eq_setIntegral_one_sub (hX 0).aemeasurable (hFX 0) hp
  have hempty : {ω | ε < |√(n : ℝ) *
        ((∫ x in Set.Ioi (genInvCdf F p), (1 - srsEmpiricalCdf X n ω x)) -
          ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)) -
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P) - 0|} = ∅ := by
    ext ω
    rw [Set.mem_ofPred_eq, setIntegral_one_sub_srsEmpiricalCdf_Ioi X F p hn ω, hexp]
    dsimp only [Y]
    rw [sub_self, sub_zero, abs_zero, Set.mem_empty_iff_false]
    exact iff_false_intro (not_lt.mpr hε.le)
  rw [hempty, measureReal_empty]

/-- Asymptotic normality of the SRS empirical lower-layer quantile integral when
`IsLowerMomentCdf 2 F` and `genInvCdf F` is continuous at `p ∈ Set.Ioo 0 1`. -/
theorem tendstoInDistribution_lowerLayerInt_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 2 F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω ↦ lowerExcessRV F p (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lowerLayerInt (srsEmpiricalCdf X n ω) p - lowerLayerInt F p))
      atTop Z (fun _ ↦ P) P' := by
  have hF1 := hF.to_one
  have hmeas_int (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) *
      ((∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x) -
        ∫ x in Set.Iic (genInvCdf F p), F x)) P :=
    aemeasurable_sqrt_natCast_mul (fun m hm ↦
      (measurable_setIntegral_cdf_eval (isCdf_srsEmpiricalCdf X hm)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) _).sub_const _) n
  refine (tendstoInDistribution_mul_lowerLayerInt_iff_of_continuousAt hF1
    (F_n := srsEmpiricalCdf X)
    ((eventually_ge_atTop 1).mono fun _ hn ↦
      Eventually.of_forall (isLowerMomentCdf_srsEmpiricalCdf X zero_lt_one hn))
    hp hcont tendsto_sqrt_natCast_atTop
    (fun _ hη ↦
      isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF.isCdf hX hindep hFX hη)
    (aemeasurable_sqrt_natCast_mul fun m hm ↦
      (measurable_lowerLayerInt_eval (isCdf_srsEmpiricalCdf X hm)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) hp).sub_const _)
    hmeas_int Z).mpr ?_
  have hnegZ : HasLaw (fun ω' ↦ -Z ω')
      (gaussianReal 0 (Var[fun ω ↦ lowerExcessRV F p (X 0 ω); P]).toNNReal) P' := by
    have h := gaussianReal_neg hZ
    rw [neg_zero] at h
    exact h
  let Y : ℕ → Ω → ℝ := fun i ω ↦ lowerExcessRV F p (X i ω)
  have hmeas_l := measurable_lowerExcessRV F p
  have hclt := tendstoInDistribution_sqrt_mul_sampleMean_sub (Y := Y) hnegZ
    (fun i ↦ hmeas_l.comp (hX i))
    (hF.memLp_two_lowerExcessRV (hX 0).aemeasurable (hFX 0))
    (hindep.comp (fun _ ↦ lowerExcessRV F p) (fun _ ↦ hmeas_l))
    (fun i ↦ (srs_identDistrib hF.isCdf hX hFX i).comp hmeas_l)
  refine (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (X := fun (n : ℕ) ω ↦ √(n : ℝ) *
      ((∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x) -
        ∫ x in Set.Iic (genInvCdf F p), F x))
    (Y := fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P))
    hmeas_int
    (fun n ↦ ((((Finset.measurable_sum _ fun i _ ↦ hmeas_l.comp (hX i)).const_mul _).sub_const
      _).const_mul _).aemeasurable) ?_).mpr hclt
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hexp := hF1.integral_lowerExcessRV_eq_setIntegral (hX 0).aemeasurable (hFX 0) hp
  have hempty : {ω | ε < |√(n : ℝ) *
        ((∫ x in Set.Iic (genInvCdf F p), srsEmpiricalCdf X n ω x) -
          ∫ x in Set.Iic (genInvCdf F p), F x) -
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P) - 0|} = ∅ := by
    ext ω
    rw [Set.mem_ofPred_eq, setIntegral_srsEmpiricalCdf_Iic X F p n ω, hexp]
    dsimp only [Y]
    rw [sub_self, sub_zero, abs_zero, Set.mem_empty_iff_false]
    exact iff_false_intro (not_lt.mpr hε.le)
  rw [hempty, measureReal_empty]

/-- Asymptotic normality of the SRS empirical middle-layer quantile integral for any cumulative
distribution function `F` when `genInvCdf F` is continuous at `p₁` and `p₂` (`0 < p₁ < p₂ < 1`). -/
theorem tendstoInDistribution_middleLayerInt_srsEmpiricalCdf {F : ℝ → ℝ}
    (hF : IsCdf F) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hFX : ∀ i x, P.real {ω | X i ω ≤ x} = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Var[fun ω ↦ middleExcessRV F p₁ p₂ (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (middleLayerInt (srsEmpiricalCdf X n ω) p₁ p₂ - middleLayerInt F p₁ p₂))
      atTop Z (fun _ ↦ P) P' := by
  have hmeas_int (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) *
      ((∫ x in genInvCdf F p₁..genInvCdf F p₂, srsEmpiricalCdf X n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x)) P :=
    aemeasurable_sqrt_natCast_mul (fun m hm ↦
      (measurable_intervalIntegral_cdf_eval (isCdf_srsEmpiricalCdf X hm)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) _ _).sub_const _) n
  refine (tendstoInDistribution_mul_middleLayerInt_iff_of_continuousAt hF
    (F_n := srsEmpiricalCdf X)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Eventually.of_forall (isCdf_srsEmpiricalCdf X hn))
    hp₁ hp₁₂ hp₂ hcont₁ hcont₂ tendsto_sqrt_natCast_atTop
    (fun _ hη ↦ isTight_eventually_sqrt_mul_kolmogorovCdfDist_srsEmpiricalCdf hF hX hindep hFX hη)
    (aemeasurable_sqrt_natCast_mul fun m hm ↦
      (measurable_middleLayerInt_eval (isCdf_srsEmpiricalCdf X hm)
        (measurable_srsEmpiricalCdf fun i _ ↦ hX i) hp₁ hp₂).sub_const _)
    hmeas_int Z).mpr ?_
  have hnegZ : HasLaw (fun ω' ↦ -Z ω')
      (gaussianReal 0 (Var[fun ω ↦ middleExcessRV F p₁ p₂ (X 0 ω); P]).toNNReal) P' := by
    have h := gaussianReal_neg hZ
    rw [neg_zero] at h
    exact h
  let Y : ℕ → Ω → ℝ := fun i ω ↦ middleExcessRV F p₁ p₂ (X i ω)
  have hmeas_m := measurable_middleExcessRV F p₁ p₂
  have hclt := tendstoInDistribution_sqrt_mul_sampleMean_sub (Y := Y) hnegZ
    (fun i ↦ hmeas_m.comp (hX i))
    (memLp_middleExcessRV hF (hX 0).aemeasurable hp₁ hp₁₂ hp₂ 2)
    (hindep.comp (fun _ ↦ middleExcessRV F p₁ p₂) (fun _ ↦ hmeas_m))
    (fun i ↦ (srs_identDistrib hF hX hFX i).comp hmeas_m)
  refine (tendstoInDistribution_iff_of_tendstoInMeasure_sub
    (X := fun (n : ℕ) ω ↦ √(n : ℝ) *
      ((∫ x in genInvCdf F p₁..genInvCdf F p₂, srsEmpiricalCdf X n ω x) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x))
    (Y := fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P))
    hmeas_int
    (fun n ↦ ((((Finset.measurable_sum _ fun i _ ↦ hmeas_m.comp (hX i)).const_mul _).sub_const
      _).const_mul _).aemeasurable) ?_).mpr hclt
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hexp := integral_middleExcessRV_eq_intervalIntegral hF (hX 0).aemeasurable (hFX 0)
    hp₁ hp₁₂ hp₂
  have hempty : {ω | ε < |√(n : ℝ) *
        ((∫ x in genInvCdf F p₁..genInvCdf F p₂, srsEmpiricalCdf X n ω x) -
          ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x) -
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω - ∫ ω', Y 0 ω' ∂P) - 0|} = ∅ := by
    ext ω
    rw [Set.mem_ofPred_eq, intervalIntegral_srsEmpiricalCdf X hF hp₁ hp₁₂ hp₂ n ω, hexp]
    dsimp only [Y]
    rw [sub_self, sub_zero, abs_zero, Set.mem_empty_iff_false]
    exact iff_false_intro (not_lt.mpr hε.le)
  rw [hempty, measureReal_empty]

end AsymptoticNormality

end Papers.arxiv_2501_17722
