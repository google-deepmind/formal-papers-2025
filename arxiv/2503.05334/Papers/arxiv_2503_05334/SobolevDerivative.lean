module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_05334.SobolevSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Explicit Mixed-Derivative Sobolev Norm and IBP ANOVA Reproducing Formula

This module defines the explicit subset-indexed mixed-partial-derivative unanchored Sobolev norm
over `ℝ^s` with respect to `densityMeasure φ` (defined in
`Papers/arxiv-2503.05334/SobolevSpace.lean`), proves boundary tail-decay estimates and the
one-dimensional integration-by-parts reproducing identity, and establishes the `s`-dimensional
integration-by-parts ANOVA reproducing formula `anova_reproducing`.

## Main declarations

- `Papers.«arxiv-2503.05334».mixedSubsetIndicator`,
  `Papers.«arxiv-2503.05334».mergeSubsetCoords`,
  `Papers.«arxiv-2503.05334».sobolevMixedMean`,
  `Papers.«arxiv-2503.05334».sobolevDerivNormSq`,
  `Papers.«arxiv-2503.05334».sobolevDerivNormSq_empty_term`: subset indicator multi-index `1_u`,
  subset-complement coordinate merging, `φ`-averaged mixed partial derivatives, explicit squared
  unanchored Sobolev norm `‖f‖_F^2`, nonnegativity, and `u = ∅` mean-square term.
- `Papers.«arxiv-2503.05334».tendsto_cdf_mul_atBot_zero`,
  `Papers.«arxiv-2503.05334».tendsto_one_sub_cdf_mul_atTop_zero`,
  `Papers.«arxiv-2503.05334».integral_kernelFeature_mul_deriv_eq`,
  `Papers.«arxiv-2503.05334».integral_kernelFeature_mul_deriv_eq_of_integrable`: tail decay of
  `Φ(a) g(a)` and `(1 - Φ(b)) g(b)` and univariate integration-by-parts reproducing identities.
- `Papers.«arxiv-2503.05334».IsMixedSmoothReal`,
  `Papers.«arxiv-2503.05334».IsAnovaIntegrable`,
  `Papers.«arxiv-2503.05334».anova_reproducing`: recursive mixed `C^1` smoothness, ANOVA
  integrability/domination hypotheses, and the `s`-dimensional ANOVA reproducing formula.

## References

- Z. Ye, J. Dick, X. Wang, *A median QMC method for unbounded integrands over `ℝ^s` in weighted
  unanchored Sobolev spaces*, arXiv:2503.05334.
- J. A. Nichols, F. Y. Kuo, *Fast CBC construction of randomly shifted lattice rules achieving
  `O(N^{-1 + δ})` convergence for unbounded integrands over `ℝ^s` in weighted spaces with POD
  weights*, J. Complexity 30 (2014).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Interval
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Explicit Mixed-Partial-Derivative Sobolev Norm Definitions -/

/-- Coordinate indicator multi-index `1_u : Fin s → ℕ` taking value `1` on `u` and `0` outside. -/
@[nolint defsWithUnderscore]
def mixedSubsetIndicator {s : ℕ} (u : Finset (Fin s)) : Fin s → ℕ :=
  fun j ↦ if j ∈ u then 1 else 0

lemma mixedSubsetIndicator_def {s : ℕ} (u : Finset (Fin s)) :
    mixedSubsetIndicator u = fun j ↦ if j ∈ u then 1 else 0 := by rfl

@[simp, grind =]
lemma mixedSubsetIndicator_apply {s : ℕ} (u : Finset (Fin s)) (j : Fin s) :
    mixedSubsetIndicator u j = if j ∈ u then 1 else 0 := by rfl

@[simp, grind =]
lemma mixedSubsetIndicator_empty (s : ℕ) :
    mixedSubsetIndicator (∅ : Finset (Fin s)) = 0 := by
  ext j
  simp

/-- Merge `yu : u → ℝ` and `yc : {j : Fin s // j ∉ u} → ℝ` into a point of `Fin s → ℝ`. -/
@[nolint defsWithUnderscore]
def mergeSubsetCoords {s : ℕ} (u : Finset (Fin s))
    (yu : u → ℝ) (yc : {j : Fin s // j ∉ u} → ℝ) : Fin s → ℝ :=
  fun j ↦ if hj : j ∈ u then yu ⟨j, hj⟩ else yc ⟨j, hj⟩

lemma mergeSubsetCoords_def {s : ℕ} (u : Finset (Fin s))
    (yu : u → ℝ) (yc : {j : Fin s // j ∉ u} → ℝ) :
    mergeSubsetCoords u yu yc = fun j ↦ if hj : j ∈ u then yu ⟨j, hj⟩ else yc ⟨j, hj⟩ := by rfl

@[simp, grind =]
lemma mergeSubsetCoords_mem {s : ℕ} {u : Finset (Fin s)}
    (yu : u → ℝ) (yc : {j : Fin s // j ∉ u} → ℝ) {j : Fin s} (hj : j ∈ u) :
    mergeSubsetCoords u yu yc j = yu ⟨j, hj⟩ := by
  simp [mergeSubsetCoords, hj]

@[simp, grind =]
lemma mergeSubsetCoords_notMem {s : ℕ} {u : Finset (Fin s)}
    (yu : u → ℝ) (yc : {j : Fin s // j ∉ u} → ℝ) {j : Fin s} (hj : j ∉ u) :
    mergeSubsetCoords u yu yc j = yc ⟨j, hj⟩ := by
  simp [mergeSubsetCoords, hj]

private lemma mergeSubsetCoords_eq_symm {s : ℕ} (u : Finset (Fin s))
    (yu : u → ℝ) (yc : {j : Fin s // j ∉ u} → ℝ) :
    mergeSubsetCoords u yu yc =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin s ↦ ℝ) (fun j ↦ j ∈ u)).symm
        (yu, yc) := by rfl

/-- The `φ`-averaged mixed partial derivative
`∫_{ℝ^{s - |u|}} (∂^{|u|} f / ∂ y_u)(y_u, y_{-u}) ∏_{j ∉ u} φ(y_j) dy_{-u}`. -/
@[nolint defsWithUnderscore]
def sobolevMixedMean {s : ℕ} (φ : ℝ → ℝ) (u : Finset (Fin s))
    (f : (Fin s → ℝ) → ℝ) (yu : u → ℝ) : ℝ :=
  ∫ yc : {j : Fin s // j ∉ u} → ℝ,
    QMC.mixedPartialDeriv (mixedSubsetIndicator u) f (mergeSubsetCoords u yu yc)
    ∂(Measure.pi fun _ ↦ densityMeasure φ)

lemma sobolevMixedMean_def {s : ℕ} (φ : ℝ → ℝ) (u : Finset (Fin s))
    (f : (Fin s → ℝ) → ℝ) (yu : u → ℝ) :
    sobolevMixedMean φ u f yu =
      ∫ yc : {j : Fin s // j ∉ u} → ℝ,
        QMC.mixedPartialDeriv (mixedSubsetIndicator u) f (mergeSubsetCoords u yu yc)
        ∂(Measure.pi fun _ ↦ densityMeasure φ) := by rfl

/-- The explicit mixed-partial-derivative squared unanchored Sobolev norm `‖f‖_F^2` over `ℝ^s`. -/
@[nolint defsWithUnderscore]
def sobolevDerivNormSq {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  ∑ u : Finset (Fin s), (γ u)⁻¹ *
    ∫ yu : u → ℝ, (sobolevMixedMean φ u f yu) ^ 2 * ∏ j : u, (ψ j.1 (yu j)) ^ 2

lemma sobolevDerivNormSq_def {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (f : (Fin s → ℝ) → ℝ) :
    sobolevDerivNormSq φ ψ γ f =
      ∑ u : Finset (Fin s), (γ u)⁻¹ *
        ∫ yu : u → ℝ, (sobolevMixedMean φ u f yu) ^ 2 * ∏ j : u, (ψ j.1 (yu j)) ^ 2 := by rfl

lemma sobolevDerivNormSq_nonneg {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsPositiveWeights γ] (f : (Fin s → ℝ) → ℝ) :
    0 ≤ sobolevDerivNormSq φ ψ γ f := by
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ (integral_nonneg fun yu ↦ ?_)
  · exact inv_nonneg.mpr (IsPositiveWeights.pos (γ := γ) u).le
  · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ sq_nonneg _)

private lemma sigmaFinite_densityMeasure (φ : ℝ → ℝ) : SigmaFinite (densityMeasure φ) := by
  rw [densityMeasure_def]
  infer_instance

lemma sobolevDerivNormSq_empty_term {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) (f : (Fin s → ℝ) → ℝ) :
    (γ ∅)⁻¹ * ∫ yu : (∅ : Finset (Fin s)) → ℝ,
        (sobolevMixedMean φ ∅ f yu) ^ 2 * ∏ j : (∅ : Finset (Fin s)), (ψ j.1 (yu j)) ^ 2 =
      (γ ∅)⁻¹ * (∫ y, f y ∂(prodDensityMeasure s φ)) ^ 2 := by
  let _ : SigmaFinite (densityMeasure φ) := sigmaFinite_densityMeasure φ
  let e : {j : Fin s // j ∉ (∅ : Finset (Fin s))} ≃ Fin s :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, Finset.notMem_empty j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin s ↦ ℝ) e)
      (Measure.pi fun _ ↦ densityMeasure φ) (prodDensityMeasure s φ) := by
    rw [prodDensityMeasure_def]
    exact measurePreserving_piCongrLeft (fun _ : Fin s ↦ densityMeasure φ) e
  have hmean : ∀ yu : (∅ : Finset (Fin s)) → ℝ,
      sobolevMixedMean φ ∅ f yu = ∫ y, f y ∂(prodDensityMeasure s φ) := by
    intro yu
    rw [sobolevMixedMean_def]
    have hfun : (fun yc : {j : Fin s // j ∉ (∅ : Finset (Fin s))} → ℝ ↦
        QMC.mixedPartialDeriv (mixedSubsetIndicator (∅ : Finset (Fin s))) f
          (mergeSubsetCoords ∅ yu yc)) =
        fun yc ↦ f (MeasurableEquiv.piCongrLeft (fun _ : Fin s ↦ ℝ) e yc) := by
      ext yc
      rw [mixedSubsetIndicator_empty, QMC.mixedPartialDeriv_zero_order]
      congr 1
    rw [hfun]
    exact hmp.integral_comp' f
  have hconst : (fun yu : (∅ : Finset (Fin s)) → ℝ ↦
      (sobolevMixedMean φ ∅ f yu) ^ 2 * ∏ j : (∅ : Finset (Fin s)), (ψ j.1 (yu j)) ^ 2) =
      fun _ ↦ (∫ y, f y ∂(prodDensityMeasure s φ)) ^ 2 := by
    ext yu
    rw [hmean yu, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [hconst, integral_const]
  have hvol : (volume : Measure ((∅ : Finset (Fin s)) → ℝ)).real Set.univ = 1 := by
    change (Measure.pi fun _ : (∅ : Finset (Fin s)) ↦ (volume : Measure ℝ)).real Set.univ = 1
    rw [Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one]
  rw [hvol, one_smul]

/-! ### Part 2: 1D and `s`-D Integration-by-Parts Reproducing Identities -/

private lemma absolutelyContinuousOnInterval_of_hasDerivAt_continuous
    {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b := by
  have h_int : IntervalIntegrable g' volume a b := hg'.intervalIntegrable a b
  have heq : g = fun x ↦ g a + ∫ t in a..x, g' t := by
    ext x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hg t) (hg'.intervalIntegrable a x)
    linarith
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ g a) a b :=
    (LipschitzWith.const (g a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have h2 : AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, g' t) a b :=
    h_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [heq]
  exact h1.add h2

private lemma integrable_densityMeasure_mul_iff {φ : ℝ → ℝ} [IsProbDensity φ] (g : ℝ → ℝ) :
    Integrable g (densityMeasure φ) ↔ Integrable (fun t ↦ φ t * g t) := by
  rw [densityMeasure_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (IsProbDensity.measurable (φ := φ)).aemeasurable
    (ae_of_all _ (IsProbDensity.nonneg (φ := φ)))

private lemma integral_densityMeasure_eq {φ : ℝ → ℝ} [IsProbDensity φ] (g : ℝ → ℝ) :
    ∫ t, g t ∂(densityMeasure φ) = ∫ t, φ t * g t := by
  rw [densityMeasure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (IsProbDensity.measurable (φ := φ)).aemeasurable
    (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) g

private lemma cdf_sub_cdf_eq_integral {φ : ℝ → ℝ} [IsProbDensity φ] (a b : ℝ) :
    cdf (densityMeasure φ) b - cdf (densityMeasure φ) a = ∫ t in a..b, φ t :=
  TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
    (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
    (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) a b

private lemma abs_integral_density_ge_of_lower_bound {φ : ℝ → ℝ} [IsProbDensity φ]
    {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hbd : ∀ t ∈ Ioc a b, c ≤ |g t|)
    (hint : Integrable (fun t ↦ |φ t * g t|)) :
    c * ∫ t in a..b, φ t ≤ ∫ t in Ioc a b, |φ t * g t| := by
  have hphi_int : IntervalIntegrable φ volume a b :=
    (integrable_of_probDensity φ).intervalIntegrable
  have h1 : c * ∫ t in a..b, φ t = ∫ t in Ioc a b, c * φ t := by
    rw [intervalIntegral.integral_of_le hab, integral_const_mul]
  rw [h1]
  refine setIntegral_mono_on (hphi_int.1.const_mul c) hint.integrableOn measurableSet_Ioc
    fun t ht ↦ ?_
  have hphi_nn : 0 ≤ φ t := IsProbDensity.nonneg (φ := φ) t
  rw [abs_mul, abs_of_nonneg hphi_nn]
  calc
    c * φ t ≤ |g t| * φ t := mul_le_mul_of_nonneg_right (hbd t ht) hphi_nn
    _ = φ t * |g t| := mul_comm _ _

/-- Left-tail boundary decay `cdf (densityMeasure φ) a * g a → 0` as `a → -∞` derived from
`g ∈ L^1(densityMeasure φ)` and `(Φ * g') ∈ L^1((-∞, 0])`. -/
lemma tendsto_cdf_mul_atBot_zero {φ g g' : ℝ → ℝ} [IsProbDensity φ]
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hg_int : Integrable g (densityMeasure φ))
    (hg'_int : IntegrableOn (fun t ↦ cdf (densityMeasure φ) t * g' t) (Iic 0) volume) :
    Tendsto (fun a ↦ cdf (densityMeasure φ) a * g a) atBot (𝓝 0) := by
  set Φ := cdf (densityMeasure φ)
  have hφ_int : Integrable (fun t ↦ φ t * g t) :=
    (integrable_densityMeasure_mul_iff g).mp hg_int
  have hderiv_Φ : ∀ᵐ t, HasDerivAt Φ (φ t) t :=
    TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity
      (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
      (ae_of_all _ (IsProbDensity.nonneg (φ := φ)))
  have hsum_int : IntegrableOn (fun t ↦ φ t * g t + Φ t * g' t) (Iic 0) volume :=
    hφ_int.integrableOn.add hg'_int
  have h_eq : ∀ a : ℝ,
      Φ a * g a = Φ 0 * g 0 - ∫ t in a..0, (φ t * g t + Φ t * g' t) := by
    intro a
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ a 0 :=
      TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
        (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) a 0
    have hg_ac : AbsolutelyContinuousOnInterval g a 0 :=
      absolutelyContinuousOnInterval_of_hasDerivAt_continuous hg hg' a 0
    have hprod_ac := hΦ_ac.fun_mul hg_ac
    have hftc := hprod_ac.integral_deriv_eq_sub
    have hcongr : ∫ t in a..0, deriv (fun x ↦ Φ x * g x) t =
        ∫ t in a..0, (φ t * g t + Φ t * g' t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv_Φ] with t ht _
      exact (ht.mul (hg t)).deriv
    rw [hcongr] at hftc
    linarith
  have htend_int : Tendsto (fun a ↦ ∫ t in a..0, (φ t * g t + Φ t * g' t)) atBot
      (𝓝 (∫ t in Iic 0, (φ t * g t + Φ t * g' t))) :=
    intervalIntegral_tendsto_integral_Iic 0 hsum_int tendsto_id
  set L : ℝ := Φ 0 * g 0 - ∫ t in Iic 0, (φ t * g t + Φ t * g' t)
  have htend_L : Tendsto (fun a ↦ Φ a * g a) atBot (𝓝 L) := by
    have hfn : (fun a ↦ Φ a * g a) = fun a ↦ Φ 0 * g 0 - ∫ t in a..0, (φ t * g t + Φ t * g' t) :=
      funext h_eq
    rw [hfn]
    exact tendsto_const_nhds.sub htend_int
  by_cases hL : L = 0
  · rwa [hL] at htend_L
  · exfalso
    have hL_pos : 0 < |L| / 2 := half_pos (abs_pos.mpr hL)
    have hmem : ∀ᶠ t in atBot, |Φ t * g t - L| < |L| / 2 :=
      (Metric.tendsto_nhds.mp htend_L) (|L| / 2) hL_pos
    obtain ⟨A₀, hA₀⟩ := Filter.eventually_atBot.mp hmem
    have hlower : ∀ t ≤ A₀, |L| / 2 ≤ |Φ t * g t| := fun t ht ↦ by
      have hdist : |Φ t * g t - L| < |L| / 2 := hA₀ t ht
      have htri : |L| - |Φ t * g t| ≤ |Φ t * g t - L| :=
        (abs_sub_abs_le_abs_sub L (Φ t * g t)).trans_eq (abs_sub_comm _ _)
      linarith
    have hΦ_pos : ∀ t ≤ A₀, 0 < Φ t := fun t ht ↦ by
      have h0 : 0 ≤ Φ t := cdf_densityMeasure_nonneg φ t
      refine lt_of_le_of_ne h0 fun heq ↦ ?_
      have := hlower t ht
      rw [← heq, zero_mul, abs_zero] at this
      linarith
    have hΦ_bot : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot (densityMeasure φ)
    have hstep : ∀ x : ℝ, x ≤ A₀ → ∃ y : ℝ, y < x ∧ Φ y ≤ Φ x / 2 := fun x hx ↦ by
      have hpos : 0 < Φ x / 2 := half_pos (hΦ_pos x hx)
      have hev : ∀ᶠ t in atBot, Φ t < Φ x / 2 := hΦ_bot (Iio_mem_nhds hpos)
      obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp hev
      refine ⟨min (x - 1) M, lt_of_le_of_lt (min_le_left _ _) (by linarith),
        (hM _ (min_le_right _ _)).le⟩
    let step : {x : ℝ // x ≤ A₀} → {x : ℝ // x ≤ A₀} := fun x ↦
      let y := Classical.choose (hstep x.1 x.2)
      let hy := Classical.choose_spec (hstep x.1 x.2)
      ⟨y, le_trans hy.1.le x.2⟩
    let seq : ℕ → {x : ℝ // x ≤ A₀} := fun n ↦ Nat.rec ⟨A₀, le_rfl⟩ (fun _ cur ↦ step cur) n
    have hseq_lt : ∀ n, (seq (n + 1)).1 < (seq n).1 := fun n ↦
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
    have hseq_half : ∀ n, Φ (seq (n + 1)).1 ≤ Φ (seq n).1 / 2 := fun n ↦
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2
    have hblock : ∀ n, |L| / 4 ≤ ∫ t in Ioc (seq (n + 1)).1 (seq n).1, |φ t * g t| := by
      intro n
      have hlt : (seq (n + 1)).1 < (seq n).1 := hseq_lt n
      have hpos_n : 0 < Φ (seq n).1 := hΦ_pos _ (seq n).2
      have hge : ∀ t ∈ Ioc (seq (n + 1)).1 (seq n).1, (|L| / 2) / Φ (seq n).1 ≤ |g t| := by
        intro t ht
        have htA : t ≤ A₀ := le_trans ht.2 (seq n).2
        have ht_pos : 0 < Φ t := hΦ_pos t htA
        have ht_le : Φ t ≤ Φ (seq n).1 := (monotone_cdf (densityMeasure φ)) ht.2
        have hmul : |L| / 2 ≤ Φ t * |g t| := by
          have := hlower t htA
          rwa [abs_mul, abs_of_pos ht_pos] at this
        have hmul2 : |L| / 2 ≤ Φ (seq n).1 * |g t| :=
          hmul.trans (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _))
        exact (div_le_iff₀ hpos_n).mpr (by linarith)
      have hint_ab := abs_integral_density_ge_of_lower_bound hlt.le hge hφ_int.abs
      have hcdf_eq : ∫ t in (seq (n + 1)).1..(seq n).1, φ t = Φ (seq n).1 - Φ (seq (n + 1)).1 := by
        rw [← cdf_sub_cdf_eq_integral]
      rw [hcdf_eq] at hint_ab
      have hhalf : Φ (seq n).1 / 2 ≤ Φ (seq n).1 - Φ (seq (n + 1)).1 := by
        linarith [hseq_half n]
      have hlb : |L| / 4 ≤ ((|L| / 2) / Φ (seq n).1) * (Φ (seq n).1 - Φ (seq (n + 1)).1) := by
        calc
          |L| / 4 = ((|L| / 2) / Φ (seq n).1) * (Φ (seq n).1 / 2) := by
            field_simp [hpos_n.ne']
            ring
          _ ≤ ((|L| / 2) / Φ (seq n).1) * (Φ (seq n).1 - Φ (seq (n + 1)).1) :=
            mul_le_mul_of_nonneg_left hhalf (div_nonneg hL_pos.le hpos_n.le)
      exact hlb.trans hint_ab
    have hsum_lb : ∀ n : ℕ, (n : ℝ) * (|L| / 4) ≤ ∫ t in Ioc (seq n).1 A₀, |φ t * g t| := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        have hle1 : (seq (n + 1)).1 ≤ (seq n).1 := (hseq_lt n).le
        have hle2 : (seq n).1 ≤ A₀ := (seq n).2
        have hunion : Ioc (seq (n + 1)).1 (seq n).1 ∪ Ioc (seq n).1 A₀ =
            Ioc (seq (n + 1)).1 A₀ := Ioc_union_Ioc_eq_Ioc hle1 hle2
        have hadd : ∫ t in Ioc (seq (n + 1)).1 A₀, |φ t * g t| =
            (∫ t in Ioc (seq (n + 1)).1 (seq n).1, |φ t * g t|) +
              ∫ t in Ioc (seq n).1 A₀, |φ t * g t| := by
          rw [← hunion]
          exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            hφ_int.abs.integrableOn hφ_int.abs.integrableOn
        rw [hadd, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hblock n, ih]
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ t, |φ t * g t|) / (|L| / 4))
    have hlt_n : ∫ t, |φ t * g t| < (n : ℝ) * (|L| / 4) := by
      exact (div_lt_iff₀ (by positivity)).mp hn
    have hset_le : ∫ t in Ioc (seq n).1 A₀, |φ t * g t| ≤ ∫ t, |φ t * g t| :=
      setIntegral_le_integral hφ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    linarith [hsum_lb n, hset_le]

/-- Right-tail boundary decay `(1 - cdf (densityMeasure φ) b) * g b → 0` as `b → +∞` derived
from `g ∈ L^1(densityMeasure φ)` and `((1 - Φ) * g') ∈ L^1([0, ∞))`. -/
lemma tendsto_one_sub_cdf_mul_atTop_zero {φ g g' : ℝ → ℝ} [IsProbDensity φ]
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hg_int : Integrable g (densityMeasure φ))
    (hg'_int : IntegrableOn (fun t ↦ (1 - cdf (densityMeasure φ) t) * g' t) (Ici 0) volume) :
    Tendsto (fun b ↦ (1 - cdf (densityMeasure φ) b) * g b) atTop (𝓝 0) := by
  set Ψ : ℝ → ℝ := fun t ↦ 1 - cdf (densityMeasure φ) t
  have hφ_int : Integrable (fun t ↦ φ t * g t) :=
    (integrable_densityMeasure_mul_iff g).mp hg_int
  have hderiv_Φ : ∀ᵐ t, HasDerivAt (cdf (densityMeasure φ)) (φ t) t :=
    TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity
      (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
      (ae_of_all _ (IsProbDensity.nonneg (φ := φ)))
  have hderiv_Ψ : ∀ᵐ t, HasDerivAt Ψ (-φ t) t := by
    filter_upwards [hderiv_Φ] with t ht
    exact ht.const_sub 1
  have hsum_int : IntegrableOn (fun t ↦ -φ t * g t + Ψ t * g' t) (Ioi 0) volume := by
    refine ((hφ_int.integrableOn (s := Ioi 0)).neg.congr_fun
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi).add ?_
    exact hg'_int.mono_set Ioi_subset_Ici_self
  have h_eq : ∀ b : ℝ,
      Ψ b * g b = Ψ 0 * g 0 + ∫ t in (0 : ℝ)..b, (-φ t * g t + Ψ t * g' t) := by
    intro b
    have hΦ_ac : AbsolutelyContinuousOnInterval (cdf (densityMeasure φ)) 0 b :=
      TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
        (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) 0 b
    have h1_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 b :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 b := h1_ac.sub hΦ_ac
    have hg_ac : AbsolutelyContinuousOnInterval g 0 b :=
      absolutelyContinuousOnInterval_of_hasDerivAt_continuous hg hg' 0 b
    have hprod_ac := hΨ_ac.fun_mul hg_ac
    have hftc := hprod_ac.integral_deriv_eq_sub
    have hcongr : ∫ t in (0 : ℝ)..b, deriv (fun x ↦ Ψ x * g x) t =
        ∫ t in (0 : ℝ)..b, (-φ t * g t + Ψ t * g' t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv_Ψ] with t ht _
      exact (ht.mul (hg t)).deriv
    rw [hcongr] at hftc
    linarith
  have htend_int : Tendsto (fun b ↦ ∫ t in (0 : ℝ)..b, (-φ t * g t + Ψ t * g' t)) atTop
      (𝓝 (∫ t in Ioi 0, (-φ t * g t + Ψ t * g' t))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hsum_int tendsto_id
  set M : ℝ := Ψ 0 * g 0 + ∫ t in Ioi 0, (-φ t * g t + Ψ t * g' t)
  have htend_M : Tendsto (fun b ↦ Ψ b * g b) atTop (𝓝 M) := by
    have hfn : (fun b ↦ Ψ b * g b) =
        fun b ↦ Ψ 0 * g 0 + ∫ t in (0 : ℝ)..b, (-φ t * g t + Ψ t * g' t) := funext h_eq
    rw [hfn]
    exact tendsto_const_nhds.add htend_int
  by_cases hM : M = 0
  · rwa [hM] at htend_M
  · exfalso
    have hM_pos : 0 < |M| / 2 := half_pos (abs_pos.mpr hM)
    have hmem : ∀ᶠ t in atTop, |Ψ t * g t - M| < |M| / 2 :=
      (Metric.tendsto_nhds.mp htend_M) (|M| / 2) hM_pos
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp hmem
    have hlower : ∀ t, B₀ ≤ t → |M| / 2 ≤ |Ψ t * g t| := fun t ht ↦ by
      have hdist : |Ψ t * g t - M| < |M| / 2 := hB₀ t ht
      have htri : |M| - |Ψ t * g t| ≤ |Ψ t * g t - M| :=
        (abs_sub_abs_le_abs_sub M (Ψ t * g t)).trans_eq (abs_sub_comm _ _)
      linarith
    have hΨ_pos : ∀ t, B₀ ≤ t → 0 < Ψ t := fun t ht ↦ by
      have h0 : 0 ≤ Ψ t := sub_nonneg.mpr (cdf_densityMeasure_le_one φ t)
      refine lt_of_le_of_ne h0 fun heq ↦ ?_
      have := hlower t ht
      rw [← heq, zero_mul, abs_zero] at this
      linarith
    have hΨ_top : Tendsto Ψ atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - cdf (densityMeasure φ) t) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (tendsto_cdf_atTop (densityMeasure φ))
      simpa [Ψ, sub_self] using h1
    have hstep : ∀ x : ℝ, B₀ ≤ x → ∃ y : ℝ, x < y ∧ Ψ y ≤ Ψ x / 2 := fun x hx ↦ by
      have hpos : 0 < Ψ x / 2 := half_pos (hΨ_pos x hx)
      have hev : ∀ᶠ t in atTop, Ψ t < Ψ x / 2 := hΨ_top (Iio_mem_nhds hpos)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨max (x + 1) N, lt_of_lt_of_le (by linarith) (le_max_left _ _),
        (hN _ (le_max_right _ _)).le⟩
    let step : {x : ℝ // B₀ ≤ x} → {x : ℝ // B₀ ≤ x} := fun x ↦
      let y := Classical.choose (hstep x.1 x.2)
      let hy := Classical.choose_spec (hstep x.1 x.2)
      ⟨y, le_trans x.2 hy.1.le⟩
    let seq : ℕ → {x : ℝ // B₀ ≤ x} := fun n ↦ Nat.rec ⟨B₀, le_rfl⟩ (fun _ cur ↦ step cur) n
    have hseq_lt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n ↦
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
    have hseq_half : ∀ n, Ψ (seq (n + 1)).1 ≤ Ψ (seq n).1 / 2 := fun n ↦
      (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2
    have hblock : ∀ n, |M| / 4 ≤ ∫ t in Ioc (seq n).1 (seq (n + 1)).1, |φ t * g t| := by
      intro n
      have hlt : (seq n).1 < (seq (n + 1)).1 := hseq_lt n
      have hpos_n : 0 < Ψ (seq n).1 := hΨ_pos _ (seq n).2
      have hge : ∀ t ∈ Ioc (seq n).1 (seq (n + 1)).1, (|M| / 2) / Ψ (seq n).1 ≤ |g t| := by
        intro t ht
        have htB : B₀ ≤ t := le_trans (seq n).2 ht.1.le
        have ht_pos : 0 < Ψ t := hΨ_pos t htB
        have ht_le : Ψ t ≤ Ψ (seq n).1 := by
          change 1 - cdf (densityMeasure φ) t ≤ 1 - cdf (densityMeasure φ) (seq n).1
          linarith [(monotone_cdf (densityMeasure φ)) ht.1.le]
        have hmul : |M| / 2 ≤ Ψ t * |g t| := by
          have := hlower t htB
          rwa [abs_mul, abs_of_pos ht_pos] at this
        have hmul2 : |M| / 2 ≤ Ψ (seq n).1 * |g t| :=
          hmul.trans (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _))
        exact (div_le_iff₀ hpos_n).mpr (by linarith)
      have hint_ab := abs_integral_density_ge_of_lower_bound hlt.le hge hφ_int.abs
      have hcdf_eq : ∫ t in (seq n).1..(seq (n + 1)).1, φ t = Ψ (seq n).1 - Ψ (seq (n + 1)).1 := by
        rw [← cdf_sub_cdf_eq_integral]
        simp only [Ψ]
        ring
      rw [hcdf_eq] at hint_ab
      have hhalf : Ψ (seq n).1 / 2 ≤ Ψ (seq n).1 - Ψ (seq (n + 1)).1 := by
        linarith [hseq_half n]
      have hlb : |M| / 4 ≤ ((|M| / 2) / Ψ (seq n).1) * (Ψ (seq n).1 - Ψ (seq (n + 1)).1) := by
        calc
          |M| / 4 = ((|M| / 2) / Ψ (seq n).1) * (Ψ (seq n).1 / 2) := by
            field_simp [hpos_n.ne']
            ring
          _ ≤ ((|M| / 2) / Ψ (seq n).1) * (Ψ (seq n).1 - Ψ (seq (n + 1)).1) :=
            mul_le_mul_of_nonneg_left hhalf (div_nonneg hM_pos.le hpos_n.le)
      exact hlb.trans hint_ab
    have hsum_lb : ∀ n : ℕ, (n : ℝ) * (|M| / 4) ≤ ∫ t in Ioc B₀ (seq n).1, |φ t * g t| := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        have hle1 : B₀ ≤ (seq n).1 := (seq n).2
        have hle2 : (seq n).1 ≤ (seq (n + 1)).1 := (hseq_lt n).le
        have hunion : Ioc B₀ (seq n).1 ∪ Ioc (seq n).1 (seq (n + 1)).1 =
            Ioc B₀ (seq (n + 1)).1 := Ioc_union_Ioc_eq_Ioc hle1 hle2
        have hadd : ∫ t in Ioc B₀ (seq (n + 1)).1, |φ t * g t| =
            (∫ t in Ioc B₀ (seq n).1, |φ t * g t|) +
              ∫ t in Ioc (seq n).1 (seq (n + 1)).1, |φ t * g t| := by
          rw [← hunion]
          exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            hφ_int.abs.integrableOn hφ_int.abs.integrableOn
        rw [hadd, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hblock n, ih]
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ t, |φ t * g t|) / (|M| / 4))
    have hlt_n : ∫ t, |φ t * g t| < (n : ℝ) * (|M| / 4) :=
      (div_lt_iff₀ (by positivity)).mp hn
    have hset_le : ∫ t in Ioc B₀ (seq n).1, |φ t * g t| ≤ ∫ t, |φ t * g t| :=
      setIntegral_le_integral hφ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    linarith [hsum_lb n, hset_le]

/-- Univariate integration-by-parts reproducing identity with respect to `densityMeasure φ`:
`g(y) = ∫ g d(densityMeasure φ) + ∫ (Φ(t) - 1_{y ≤ t}) g'(t) dt`. -/
theorem integral_kernelFeature_mul_deriv_eq {φ g g' : ℝ → ℝ} [IsProbDensity φ] (y : ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hg_int : Integrable g (densityMeasure φ))
    (hg'_int : Integrable (fun t ↦ (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) * g' t))
    (h_bot : Tendsto (fun a ↦ cdf (densityMeasure φ) a * g a) atBot (𝓝 0))
    (h_top : Tendsto (fun b ↦ (1 - cdf (densityMeasure φ) b) * g b) atTop (𝓝 0)) :
    g y = ∫ t, g t ∂(densityMeasure φ) +
      ∫ t, (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) * g' t := by
  set Φ := cdf (densityMeasure φ)
  have hφ_int : Integrable (fun t ↦ φ t * g t) :=
    (integrable_densityMeasure_mul_iff g).mp hg_int
  have hderiv_Φ : ∀ᵐ t, HasDerivAt Φ (φ t) t :=
    TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity
      (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
      (ae_of_all _ (IsProbDensity.nonneg (φ := φ)))
  have h_interval : ∀ a b : ℝ, a ≤ y → y ≤ b →
      ∫ t in a..b, (Φ t - if y ≤ t then 1 else 0) * g' t =
        g y - Φ a * g a - (1 - Φ b) * g b - ∫ t in a..b, φ t * g t := by
    intro a b hay hyb
    have hΦ_ac_ay : AbsolutelyContinuousOnInterval Φ a y :=
      TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
        (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) a y
    have hg_ac_ay : AbsolutelyContinuousOnInterval g a y :=
      absolutelyContinuousOnInterval_of_hasDerivAt_continuous hg hg' a y
    have hΦ_ac_yb : AbsolutelyContinuousOnInterval Φ y b :=
      TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        (densityMeasure_def φ) (IsProbDensity.measurable (φ := φ)).aemeasurable
        (ae_of_all _ (IsProbDensity.nonneg (φ := φ))) y b
    have h1_ac_yb : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) y b :=
      (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hΨ_ac_yb : AbsolutelyContinuousOnInterval (fun t ↦ Φ t - 1) y b := hΦ_ac_yb.sub h1_ac_yb
    have hg_ac_yb : AbsolutelyContinuousOnInterval g y b :=
      absolutelyContinuousOnInterval_of_hasDerivAt_continuous hg hg' y b
    have hibp1 := hΦ_ac_ay.integral_mul_deriv_eq_deriv_mul hg_ac_ay
    have hibp2 := hΨ_ac_yb.integral_mul_deriv_eq_deriv_mul hg_ac_yb
    have hcongr1_L : ∫ t in a..y, (Φ t - if y ≤ t then 1 else 0) * g' t =
        ∫ t in a..y, Φ t * deriv g t := by
      rw [intervalIntegral.integral_of_le hay, intervalIntegral.integral_of_le hay]
      have hne_ae : ∀ᵐ t ∂volume, t ≠ y := by
        rw [ae_iff]
        simp
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hne_ae] with t hne ht
      have hlt : ¬ y ≤ t := not_le.mpr (lt_of_le_of_ne ht.2 hne)
      simp [(hg t).deriv, hlt]
    have hcongr2_L : ∫ t in y..b, (Φ t - if y ≤ t then 1 else 0) * g' t =
        ∫ t in y..b, (Φ t - 1) * deriv g t := by
      rw [intervalIntegral.integral_of_le hyb, intervalIntegral.integral_of_le hyb]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hle : y ≤ t := ht.1.le
      simp [(hg t).deriv, hle]
    have hcongr1_R : ∫ t in a..y, deriv Φ t * g t = ∫ t in a..y, φ t * g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv_Φ] with t ht _
      rw [ht.deriv]
    have hcongr2_R : ∫ t in y..b, deriv (fun x ↦ Φ x - 1) t * g t = ∫ t in y..b, φ t * g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hderiv_Φ] with t ht _
      rw [(ht.sub_const 1).deriv]
    rw [hcongr1_R] at hibp1
    rw [hcongr2_R] at hibp2
    have hadd_L : ∫ t in a..b, (Φ t - if y ≤ t then 1 else 0) * g' t =
        (∫ t in a..y, (Φ t - if y ≤ t then 1 else 0) * g' t) +
          ∫ t in y..b, (Φ t - if y ≤ t then 1 else 0) * g' t :=
      (intervalIntegral.integral_add_adjacent_intervals
        hg'_int.intervalIntegrable hg'_int.intervalIntegrable).symm
    have hadd_R : ∫ t in a..b, φ t * g t =
        (∫ t in a..y, φ t * g t) + ∫ t in y..b, φ t * g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        hφ_int.intervalIntegrable hφ_int.intervalIntegrable).symm
    rw [hadd_L, hcongr1_L, hcongr2_L, hibp1, hibp2, hadd_R]
    ring
  have htend_L : Tendsto (fun p : ℝ × ℝ ↦
      ∫ t in p.1..p.2, (Φ t - if y ≤ t then 1 else 0) * g' t) (atBot ×ˢ atTop)
      (𝓝 (∫ t, (Φ t - if y ≤ t then 1 else 0) * g' t)) :=
    intervalIntegral_tendsto_integral hg'_int tendsto_fst tendsto_snd
  have htend_int_phi : Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, φ t * g t) (atBot ×ˢ atTop)
      (𝓝 (∫ t, φ t * g t)) :=
    intervalIntegral_tendsto_integral hφ_int tendsto_fst tendsto_snd
  have htend_R : Tendsto (fun p : ℝ × ℝ ↦
      g y - Φ p.1 * g p.1 - (1 - Φ p.2) * g p.2 - ∫ t in p.1..p.2, φ t * g t)
      (atBot ×ˢ atTop) (𝓝 (g y - 0 - 0 - ∫ t, φ t * g t)) :=
    (((tendsto_const_nhds.sub (h_bot.comp tendsto_fst)).sub
      (h_top.comp tendsto_snd)).sub htend_int_phi)
  have hev : ∀ᶠ p : ℝ × ℝ in atBot ×ˢ atTop,
      ∫ t in p.1..p.2, (Φ t - if y ≤ t then 1 else 0) * g' t =
        g y - Φ p.1 * g p.1 - (1 - Φ p.2) * g p.2 - ∫ t in p.1..p.2, φ t * g t := by
    refine Filter.Eventually.mono (Filter.prod_mem_prod (Iic_mem_atBot y) (Ici_mem_atTop y)) ?_
    rintro ⟨a, b⟩ ⟨hay, hyb⟩
    exact h_interval a b hay hyb
  have heq_lim := tendsto_nhds_unique (htend_L.congr' hev) htend_R
  rw [integral_densityMeasure_eq g]
  linarith

/-- Univariate reproducing integration-by-parts identity deriving the boundary decay limits
automatically from integrability of `g` and `(Φ - 1_{y ≤ ·}) * g'`. -/
theorem integral_kernelFeature_mul_deriv_eq_of_integrable {φ g g' : ℝ → ℝ} [IsProbDensity φ]
    (y : ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hg_int : Integrable g (densityMeasure φ))
    (hg'_int : Integrable (fun t ↦ (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) * g' t)) :
    g y = ∫ t, g t ∂(densityMeasure φ) +
      ∫ t, (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) * g' t := by
  set Φ := cdf (densityMeasure φ)
  have hcont_left : Continuous (fun t ↦ Φ t * g' t) :=
    (continuous_cdf_densityMeasure φ).mul hg'
  have hcont_right : Continuous (fun t ↦ (1 - Φ t) * g' t) :=
    (continuous_const.sub (continuous_cdf_densityMeasure φ)).mul hg'
  have hleft_Iio : IntegrableOn (fun t ↦ Φ t * g' t) (Iio y) volume := by
    refine (hg'_int.integrableOn (s := Iio y)).congr_fun (fun t ht ↦ ?_) measurableSet_Iio
    have hlt : ¬ y ≤ t := not_le.mpr (mem_Iio.mp ht)
    simp [Φ, hlt]
  have hleft_Iic0 : IntegrableOn (fun t ↦ Φ t * g' t) (Iic 0) volume := by
    have hsub : Iic (0 : ℝ) ⊆ Iio y ∪ uIcc y 0 := fun t ht ↦ by
      rcases lt_or_ge t y with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (mem_uIcc.mpr (Or.inl ⟨hge, mem_Iic.mp ht⟩))
    exact (hleft_Iio.union (hcont_left.continuousOn.integrableOn_Icc)).mono_set hsub
  have hright_Ici : IntegrableOn (fun t ↦ (1 - Φ t) * g' t) (Ici y) volume := by
    refine (hg'_int.neg.integrableOn (s := Ici y)).congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    have hle : y ≤ t := mem_Ici.mp ht
    simp only [Φ, hle, ↓reduceIte, Pi.neg_apply]
    ring
  have hright_Ici0 : IntegrableOn (fun t ↦ (1 - Φ t) * g' t) (Ici 0) volume := by
    have hsub : Ici (0 : ℝ) ⊆ Ici y ∪ uIcc 0 y := fun t ht ↦ by
      rcases le_or_gt y t with hle | hlt
      · exact Or.inl hle
      · exact Or.inr (mem_uIcc.mpr (Or.inl ⟨mem_Ici.mp ht, hlt.le⟩))
    exact (hright_Ici.union (hcont_right.continuousOn.integrableOn_Icc)).mono_set hsub
  exact integral_kernelFeature_mul_deriv_eq y hg hg' hg_int hg'_int
    (tendsto_cdf_mul_atBot_zero hg hg' hg_int hleft_Iic0)
    (tendsto_one_sub_cdf_mul_atTop_zero hg hg' hg_int hright_Ici0)

/-- Recursive mixed `C^1` smoothness on `ℝ^s`: every subset mixed partial derivative
`QMC.mixedPartialDeriv (mixedSubsetIndicator u) f` is continuous, coordinate-`0` differentiation
commutes with inner mixed partials, and every coordinate-`0` slice is recursively smooth. -/
@[expose, nolint defsWithUnderscore]
def IsMixedSmoothReal : ∀ {s : ℕ}, ((Fin s → ℝ) → ℝ) → Prop
  | 0, _ => True
  | s + 1, f =>
    (∀ u : Finset (Fin (s + 1)), Continuous (QMC.mixedPartialDeriv (mixedSubsetIndicator u) f)) ∧
    (∀ (u' : Finset (Fin s)) (y : Fin s → ℝ) (t : ℝ),
      HasDerivAt
        (fun r ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z ↦ f (Fin.cons r z)) y)
        (QMC.mixedPartialDeriv
          (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) f (Fin.cons t y)) t) ∧
    (∀ r : ℝ, IsMixedSmoothReal (fun z ↦ f (Fin.cons r z)))

/-- Integrability and local derivative-domination hypotheses for the `s`-dimensional ANOVA
reproducing formula with respect to `densityMeasure φ`. -/
@[expose, nolint defsWithUnderscore]
def IsAnovaIntegrable (φ : ℝ → ℝ) : ∀ {s : ℕ}, ((Fin s → ℝ) → ℝ) → Prop
  | 0, _ => True
  | s + 1, f =>
    (∀ (u : Finset (Fin (s + 1))) (y : Fin (s + 1) → ℝ),
      Integrable (fun w : Fin (s + 1) → ℝ ↦
        QMC.mixedPartialDeriv (mixedSubsetIndicator u) f w *
          ∏ j ∈ u, (cdf (densityMeasure φ) (w j) - if y j ≤ w j then 1 else 0))
        (Measure.pi fun j ↦ if j ∈ u then volume else densityMeasure φ)) ∧
    (∀ (u' : Finset (Fin s)) (tu' : u' → ℝ),
      (∀ r : ℝ, Integrable (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦
        QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z ↦ f (Fin.cons r z))
          (mergeSubsetCoords u' tu' zc)) (Measure.pi fun _ ↦ densityMeasure φ)) ∧
      (∀ r₀ : ℝ, ∃ B : ({j : Fin s // j ∉ u'} → ℝ) → ℝ,
        Integrable B (Measure.pi fun _ ↦ densityMeasure φ) ∧
        ∀ r ∈ Ioo (r₀ - 1) (r₀ + 1), ∀ zc,
          |QMC.mixedPartialDeriv (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) f
            (Fin.cons r (mergeSubsetCoords u' tu' zc))| ≤ B zc)) ∧
    (∀ r : ℝ, IsAnovaIntegrable φ (fun z ↦ f (Fin.cons r z)))

private lemma mixedPartialDeriv_map_succ {s : ℕ} (u' : Finset (Fin s))
    (f : (Fin (s + 1) → ℝ) → ℝ) (r : ℝ) (z : Fin s → ℝ) :
    QMC.mixedPartialDeriv (mixedSubsetIndicator (u'.map (Fin.succEmb s))) f (Fin.cons r z) =
      QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z' ↦ f (Fin.cons r z')) z := by
  have h0 : mixedSubsetIndicator (u'.map (Fin.succEmb s)) 0 = 0 := by simp
  have ht : Fin.tail (mixedSubsetIndicator (u'.map (Fin.succEmb s))) = mixedSubsetIndicator u' := by
    ext j; simp [Fin.tail]
  rw [QMC.mixedPartialDeriv_succ, h0, ht]
  simp

private def equivMapSucc {s : ℕ} (u' : Finset (Fin s)) :
    u' ≃ ↥(u'.map (Fin.succEmb s)) where
  toFun j := ⟨j.1.succ, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  invFun k :=
    ⟨k.1.pred fun h ↦ by have hk := k.2; rw [h] at hk; simp at hk, by
      have hk := k.2
      rcases Finset.mem_map.mp hk with ⟨j, hj, hjk⟩
      have hne : k.1 ≠ 0 := fun h ↦ by rw [h] at hk; simp at hk
      have hpred : k.1.pred hne = j :=
        Fin.succ_injective _ (by rw [Fin.succ_pred k.1 hne]; exact hjk.symm)
      rwa [hpred]⟩
  left_inv j := Subtype.ext (Fin.pred_succ j.1 (h := Fin.succ_ne_zero _))
  right_inv k := Subtype.ext (Fin.succ_pred k.1 fun h ↦ by
    have hk := k.2; rw [h] at hk; simp at hk)

private lemma equivMapSucc_symm_succ {s : ℕ} (u' : Finset (Fin s))
    (j : ↥(u'.map (Fin.succEmb s))) :
    ((equivMapSucc u').symm j).1.succ = j.1 :=
  congrArg Subtype.val ((equivMapSucc u').apply_symm_apply j)

private def equivNotMemInsertZero {s : ℕ} (u' : Finset (Fin s)) :
    {j : Fin (s + 1) // j ∉ insert 0 (u'.map (Fin.succEmb s))} ≃ {j : Fin s // j ∉ u'} where
  toFun k :=
    ⟨k.1.pred fun h ↦ k.2 (by simp [h]), fun hj ↦ k.2 (by
      have hk : k.1 ≠ 0 := fun h ↦ k.2 (by simp [h])
      have : k.1 = (k.1.pred hk).succ := (Fin.succ_pred k.1 hk).symm
      rw [this]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, hj, rfl⟩))⟩
  invFun j :=
    ⟨j.1.succ, fun h ↦ by
      rcases Finset.mem_insert.mp h with h0 | hm
      · exact Fin.succ_ne_zero _ h0
      · rcases Finset.mem_map.mp hm with ⟨i, hi, his⟩
        exact j.2 (Fin.succ_injective _ his ▸ hi)⟩
  left_inv k := Subtype.ext (Fin.succ_pred k.1 fun h ↦ k.2 (by simp [h]))
  right_inv j := Subtype.ext (Fin.pred_succ j.1 (h := Fin.succ_ne_zero _))

private def equivNotMemMapSuccNeZero {s : ℕ} (u' : Finset (Fin s)) :
    {k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} // ¬ k.1 = 0} ≃
      {j : Fin s // j ∉ u'} where
  toFun k :=
    ⟨k.1.1.pred k.2, fun hj ↦ k.1.2 (by
      have : k.1.1 = (k.1.1.pred k.2).succ := (Fin.succ_pred k.1.1 k.2).symm
      rw [this]
      exact Finset.mem_map.mpr ⟨_, hj, rfl⟩)⟩
  invFun j :=
    ⟨⟨j.1.succ, fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨i, hi, his⟩
      exact j.2 (Fin.succ_injective _ his ▸ hi)⟩, Fin.succ_ne_zero j.1⟩
  left_inv k := Subtype.ext (Subtype.ext (Fin.succ_pred k.1.1 k.2))
  right_inv j := Subtype.ext (Fin.pred_succ j.1 (h := Fin.succ_ne_zero _))

private def equivMemInsertZeroNeZero {s : ℕ} (u' : Finset (Fin s)) :
    {k : ↥(insert 0 (u'.map (Fin.succEmb s))) // ¬ k.1 = 0} ≃ u' where
  toFun k :=
    ⟨k.1.1.pred k.2, by
      rcases Finset.mem_insert.mp k.1.2 with h0 | hm
      · exact absurd h0 k.2
      · rcases Finset.mem_map.mp hm with ⟨i, hi, his⟩
        have heq : k.1.1.pred k.2 = i :=
          Fin.succ_injective _ (by rw [Fin.succ_pred k.1.1 k.2]; exact his.symm)
        rwa [heq]⟩
  invFun j :=
    ⟨⟨j.1.succ, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩,
      Fin.succ_ne_zero j.1⟩
  left_inv k := Subtype.ext (Subtype.ext (Fin.succ_pred k.1.1 k.2))
  right_inv j := Subtype.ext (Fin.pred_succ j.1 (h := Fin.succ_ne_zero _))

private def notMemMapSuccMeasEquiv {s : ℕ} (u' : Finset (Fin s)) :
    ({j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} → ℝ) ≃ᵐ
      ℝ × ({j : Fin s // j ∉ u'} → ℝ) :=
  let _ : Unique {k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} // k.1 = 0} :=
    { default := ⟨⟨0, by simp⟩, rfl⟩, uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun k ↦ k.1 = 0)).trans
    ((MeasurableEquiv.funUnique _ ℝ).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemMapSuccNeZero u')))

private lemma measurePreserving_notMemMapSucc {s : ℕ} (φ : ℝ → ℝ) (u' : Finset (Fin s)) :
    MeasurePreserving (notMemMapSuccMeasEquiv u')
      (Measure.pi fun _ ↦ densityMeasure φ)
      ((densityMeasure φ).prod (Measure.pi fun _ ↦ densityMeasure φ)) := by
  let _ : SigmaFinite (densityMeasure φ) := sigmaFinite_densityMeasure φ
  let _ : Unique {k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} // k.1 = 0} :=
    { default := ⟨⟨0, by simp⟩, rfl⟩, uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  have hmp2 := (measurePreserving_funUnique (densityMeasure φ)
    {k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} // k.1 = 0}).prod
    (measurePreserving_piCongrLeft (fun _ ↦ densityMeasure φ) (equivNotMemMapSuccNeZero u'))
  refine hmp2.comp ?_
  convert measurePreserving_piEquivPiSubtypeProd (fun _ ↦ densityMeasure φ)
    (fun k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} ↦ k.1 = 0) using 2
  congr 1
  exact Subsingleton.elim _ _

private def memInsertZeroMeasEquiv {s : ℕ} (u' : Finset (Fin s)) :
    (↥(insert 0 (u'.map (Fin.succEmb s))) → ℝ) ≃ᵐ ℝ × (u' → ℝ) :=
  let _ : Unique {k : ↥(insert 0 (u'.map (Fin.succEmb s))) // k.1 = 0} :=
    { default := ⟨⟨0, Finset.mem_insert_self 0 _⟩, rfl⟩
      uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun k ↦ k.1 = 0)).trans
    ((MeasurableEquiv.funUnique _ ℝ).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMemInsertZeroNeZero u')))

private lemma measurePreserving_memInsertZero {s : ℕ} (u' : Finset (Fin s)) :
    MeasurePreserving (memInsertZeroMeasEquiv u')
      (Measure.pi fun _ ↦ volume) (volume.prod (Measure.pi fun _ ↦ volume)) := by
  let _ : Unique {k : ↥(insert 0 (u'.map (Fin.succEmb s))) // k.1 = 0} :=
    { default := ⟨⟨0, Finset.mem_insert_self 0 _⟩, rfl⟩
      uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  have hmp2 := (measurePreserving_funUnique (volume : Measure ℝ)
    {k : ↥(insert 0 (u'.map (Fin.succEmb s))) // k.1 = 0}).prod
    (measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) (equivMemInsertZeroNeZero u'))
  refine hmp2.comp ?_
  convert measurePreserving_piEquivPiSubtypeProd (fun _ ↦ (volume : Measure ℝ))
    (fun k : ↥(insert 0 (u'.map (Fin.succEmb s))) ↦ k.1 = 0) using 2
  congr 1
  exact Subsingleton.elim _ _

private lemma notMemMapSuccMeasEquiv_symm_zero {s : ℕ} (u' : Finset (Fin s))
    (r : ℝ) (zc : {j : Fin s // j ∉ u'} → ℝ)
    (h0 : (0 : Fin (s + 1)) ∉ u'.map (Fin.succEmb s)) :
    (notMemMapSuccMeasEquiv u').symm (r, zc) ⟨0, h0⟩ = r := by
  let _ : Unique {k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} // k.1 = 0} :=
    { default := ⟨⟨0, by simp⟩, rfl⟩, uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  have h1 : (notMemMapSuccMeasEquiv u').symm (r, zc) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
        (fun k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} ↦ k.1 = 0)).symm
        ((MeasurableEquiv.funUnique _ ℝ).symm r,
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemMapSuccNeZero u')).symm zc) :=
    rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma notMemMapSuccMeasEquiv_symm_succ {s : ℕ} (u' : Finset (Fin s))
    (r : ℝ) (zc : {j : Fin s // j ∉ u'} → ℝ) (j : Fin s)
    (hj : j ∉ u') (hjv : j.succ ∉ u'.map (Fin.succEmb s)) :
    (notMemMapSuccMeasEquiv u').symm (r, zc) ⟨j.succ, hjv⟩ = zc ⟨j, hj⟩ := by
  let _ : Unique {k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} // k.1 = 0} :=
    { default := ⟨⟨0, by simp⟩, rfl⟩, uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  have h1 : (notMemMapSuccMeasEquiv u').symm (r, zc) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
        (fun k : {j : Fin (s + 1) // j ∉ u'.map (Fin.succEmb s)} ↦ k.1 = 0)).symm
        ((MeasurableEquiv.funUnique _ ℝ).symm r,
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemMapSuccNeZero u')).symm zc) :=
    rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  split_ifs with h
  · exact absurd h (Fin.succ_ne_zero j)
  · change (Equiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemMapSuccNeZero u')).symm zc _ = _
    rw [Equiv.piCongrLeft_symm_apply]
    exact congrArg zc (Subtype.ext (Fin.pred_succ j (h := Fin.succ_ne_zero _)))

private lemma memInsertZeroMeasEquiv_symm_zero {s : ℕ} (u' : Finset (Fin s))
    (r : ℝ) (tu' : u' → ℝ) :
    (memInsertZeroMeasEquiv u').symm (r, tu') ⟨0, Finset.mem_insert_self 0 _⟩ = r := by
  let _ : Unique {k : ↥(insert 0 (u'.map (Fin.succEmb s))) // k.1 = 0} :=
    { default := ⟨⟨0, Finset.mem_insert_self 0 _⟩, rfl⟩
      uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  have h1 : (memInsertZeroMeasEquiv u').symm (r, tu') =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
        (fun k : ↥(insert 0 (u'.map (Fin.succEmb s))) ↦ k.1 = 0)).symm
        ((MeasurableEquiv.funUnique _ ℝ).symm r,
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMemInsertZeroNeZero u')).symm tu') :=
    rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma memInsertZeroMeasEquiv_symm_succ {s : ℕ} (u' : Finset (Fin s))
    (r : ℝ) (tu' : u' → ℝ) (j : Fin s) (hj : j ∈ u') :
    (memInsertZeroMeasEquiv u').symm (r, tu')
      ⟨j.succ, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)⟩ = tu' ⟨j, hj⟩ := by
  let _ : Unique {k : ↥(insert 0 (u'.map (Fin.succEmb s))) // k.1 = 0} :=
    { default := ⟨⟨0, Finset.mem_insert_self 0 _⟩, rfl⟩
      uniq := fun k ↦ Subtype.ext (Subtype.ext k.2) }
  have h1 : (memInsertZeroMeasEquiv u').symm (r, tu') =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
        (fun k : ↥(insert 0 (u'.map (Fin.succEmb s))) ↦ k.1 = 0)).symm
        ((MeasurableEquiv.funUnique _ ℝ).symm r,
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMemInsertZeroNeZero u')).symm tu') :=
    rfl
  rw [h1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  dsimp only
  split_ifs with h
  · exact absurd h (Fin.succ_ne_zero j)
  · change (Equiv.piCongrLeft (fun _ ↦ ℝ) (equivMemInsertZeroNeZero u')).symm tu' _ = _
    rw [Equiv.piCongrLeft_symm_apply]
    exact congrArg tu' (Subtype.ext (Fin.pred_succ j (h := Fin.succ_ne_zero _)))

private lemma mergeSubsetCoords_map_succ {s : ℕ} (u' : Finset (Fin s))
    (tu' : u' → ℝ) (r : ℝ) (zc : {j : Fin s // j ∉ u'} → ℝ) :
    mergeSubsetCoords (u'.map (Fin.succEmb s))
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u')) tu')
      ((notMemMapSuccMeasEquiv u').symm (r, zc)) =
      Fin.cons r (mergeSubsetCoords u' tu' zc) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h0 : (0 : Fin (s + 1)) ∉ u'.map (Fin.succEmb s) := by simp
    rw [mergeSubsetCoords_notMem _ _ h0, Fin.cons_zero]
    exact notMemMapSuccMeasEquiv_symm_zero u' r zc h0
  · by_cases hj : j ∈ u'
    · have hjv : j.succ ∈ u'.map (Fin.succEmb s) := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      rw [mergeSubsetCoords_mem _ _ hjv, Fin.cons_succ, mergeSubsetCoords_mem _ _ hj]
      exact MeasurableEquiv.piCongrLeft_apply_apply (equivMapSucc u') (β := fun _ ↦ ℝ) tu' ⟨j, hj⟩
    · have hjv : j.succ ∉ u'.map (Fin.succEmb s) := by
        intro hm; rcases Finset.mem_map.mp hm with ⟨k, hk, hks⟩
        exact hj (Fin.succ_injective _ hks ▸ hk)
      rw [mergeSubsetCoords_notMem _ _ hjv, Fin.cons_succ, mergeSubsetCoords_notMem _ _ hj]
      exact notMemMapSuccMeasEquiv_symm_succ u' r zc j hj hjv

private lemma mergeSubsetCoords_insert_zero_map_succ {s : ℕ} (u' : Finset (Fin s))
    (tu' : u' → ℝ) (r : ℝ) (zc : {j : Fin s // j ∉ u'} → ℝ) :
    mergeSubsetCoords (insert 0 (u'.map (Fin.succEmb s)))
      ((memInsertZeroMeasEquiv u').symm (r, tu'))
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemInsertZero u')).symm zc) =
      Fin.cons r (mergeSubsetCoords u' tu' zc) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have h0 : (0 : Fin (s + 1)) ∈ insert 0 (u'.map (Fin.succEmb s)) := Finset.mem_insert_self 0 _
    rw [mergeSubsetCoords_mem _ _ h0, Fin.cons_zero]
    exact memInsertZeroMeasEquiv_symm_zero u' r tu'
  · by_cases hj : j ∈ u'
    · have hjv : j.succ ∈ insert 0 (u'.map (Fin.succEmb s)) :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      rw [mergeSubsetCoords_mem _ _ hjv, Fin.cons_succ, mergeSubsetCoords_mem _ _ hj]
      exact memInsertZeroMeasEquiv_symm_succ u' r tu' j hj
    · have hjv : j.succ ∉ insert 0 (u'.map (Fin.succEmb s)) := by
        intro hm
        rcases Finset.mem_insert.mp hm with h0 | hm'
        · exact Fin.succ_ne_zero j h0
        · rcases Finset.mem_map.mp hm' with ⟨k, hk, hks⟩
          exact hj (Fin.succ_injective _ hks ▸ hk)
      rw [mergeSubsetCoords_notMem _ _ hjv, Fin.cons_succ, mergeSubsetCoords_notMem _ _ hj]
      change (Equiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemInsertZero u')).symm zc ⟨j.succ, hjv⟩ =
        zc ⟨j, hj⟩
      rw [Equiv.piCongrLeft_symm_apply]
      exact congrArg zc (Subtype.ext (Fin.pred_succ j (h := Fin.succ_ne_zero _)))

private def fullMapSuccMeasEquiv {s : ℕ} (u' : Finset (Fin s)) :
    (Fin (s + 1) → ℝ) ≃ᵐ (u' → ℝ) × (ℝ × ({j : Fin s // j ∉ u'} → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
    (fun j ↦ j ∈ u'.map (Fin.succEmb s))).trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u').symm).prodCongr
      (notMemMapSuccMeasEquiv u'))

private lemma fullMapSuccMeasEquiv_symm {s : ℕ} (u' : Finset (Fin s))
    (tu' : u' → ℝ) (r : ℝ) (zc : {j : Fin s // j ∉ u'} → ℝ) :
    (fullMapSuccMeasEquiv u').symm (tu', (r, zc)) =
      Fin.cons r (mergeSubsetCoords u' tu' zc) := by
  rw [← mergeSubsetCoords_map_succ u' tu' r zc, mergeSubsetCoords_eq_symm]
  have h1 : (fullMapSuccMeasEquiv u').symm (tu', (r, zc)) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
        (fun j ↦ j ∈ u'.map (Fin.succEmb s))).symm
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u').symm).symm tu',
          (notMemMapSuccMeasEquiv u').symm (r, zc)) := rfl
  rw [h1]
  congr 1
  refine Prod.ext ?_ rfl
  ext k
  change (Equiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u').symm).symm tu' k =
    (Equiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u')) tu' k
  rw [Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_apply, eq_rec_constant]

private lemma measurePreserving_fullMapSucc {s : ℕ} (φ : ℝ → ℝ) (u' : Finset (Fin s)) :
    MeasurePreserving (fullMapSuccMeasEquiv u')
      (Measure.pi fun j : Fin (s + 1) ↦
        if j ∈ u'.map (Fin.succEmb s) then volume else densityMeasure φ)
      (volume.prod ((densityMeasure φ).prod (Measure.pi fun _ ↦ densityMeasure φ))) := by
  let _ : SigmaFinite (densityMeasure φ) := sigmaFinite_densityMeasure φ
  set v₀ : Finset (Fin (s + 1)) := u'.map (Fin.succEmb s)
  let μv₀ : Fin (s + 1) → Measure ℝ := fun j ↦ if j ∈ v₀ then volume else densityMeasure φ
  let _ : ∀ j, SigmaFinite (μv₀ j) := fun j ↦ by
    dsimp [μv₀]; split_ifs <;> infer_instance
  have hmp1 := measurePreserving_piEquivPiSubtypeProd μv₀ (fun j ↦ j ∈ v₀)
  have hmp1' : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun j ↦ j ∈ v₀))
      (Measure.pi μv₀)
      ((Measure.pi fun _ : v₀ ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {j : Fin (s + 1) // j ∉ v₀} ↦ densityMeasure φ)) := by
    convert hmp1 using 2
    · have heq : (fun _ : v₀ ↦ (volume : Measure ℝ)) = fun i : v₀ ↦ μv₀ i.1 := by
        ext i; simp [μv₀, i.2]
      rw [heq]; congr 1; exact Subsingleton.elim _ _
    · have heq : (fun _ : {j : Fin (s + 1) // j ∉ v₀} ↦ densityMeasure φ) =
          fun i : {j : Fin (s + 1) // j ∉ v₀} ↦ μv₀ i.1 := by
        ext i; simp [μv₀, i.2]
      rw [heq]
  exact ((measurePreserving_piCongrLeft (fun _ : u' ↦ (volume : Measure ℝ))
    (equivMapSucc u').symm).prod (measurePreserving_notMemMapSucc φ u')).comp hmp1'

private def fullInsertZeroMeasEquiv {s : ℕ} (u' : Finset (Fin s)) :
    (Fin (s + 1) → ℝ) ≃ᵐ (ℝ × (u' → ℝ)) × ({j : Fin s // j ∉ u'} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ)
    (fun j ↦ j ∈ insert 0 (u'.map (Fin.succEmb s)))).trans
    ((memInsertZeroMeasEquiv u').prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivNotMemInsertZero u')))

private lemma fullInsertZeroMeasEquiv_symm {s : ℕ} (u' : Finset (Fin s))
    (r : ℝ) (tu' : u' → ℝ) (zc : {j : Fin s // j ∉ u'} → ℝ) :
    (fullInsertZeroMeasEquiv u').symm ((r, tu'), zc) =
      Fin.cons r (mergeSubsetCoords u' tu' zc) := by
  rw [← mergeSubsetCoords_insert_zero_map_succ u' tu' r zc, mergeSubsetCoords_eq_symm]
  rfl

private lemma measurePreserving_fullInsertZero {s : ℕ} (φ : ℝ → ℝ) (u' : Finset (Fin s)) :
    MeasurePreserving (fullInsertZeroMeasEquiv u')
      (Measure.pi fun j : Fin (s + 1) ↦
        if j ∈ insert 0 (u'.map (Fin.succEmb s)) then volume else densityMeasure φ)
      ((volume.prod volume).prod (Measure.pi fun _ ↦ densityMeasure φ)) := by
  let _ : SigmaFinite (densityMeasure φ) := sigmaFinite_densityMeasure φ
  set v₁ : Finset (Fin (s + 1)) := insert 0 (u'.map (Fin.succEmb s))
  let μv₁ : Fin (s + 1) → Measure ℝ := fun j ↦ if j ∈ v₁ then volume else densityMeasure φ
  let _ : ∀ j, SigmaFinite (μv₁ j) := fun j ↦ by
    dsimp [μv₁]; split_ifs <;> infer_instance
  have hmp1 := measurePreserving_piEquivPiSubtypeProd μv₁ (fun j ↦ j ∈ v₁)
  have hmp1' : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (fun j ↦ j ∈ v₁))
      (Measure.pi μv₁)
      ((Measure.pi fun _ : v₁ ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {j : Fin (s + 1) // j ∉ v₁} ↦ densityMeasure φ)) := by
    convert hmp1 using 2
    · have heq : (fun _ : v₁ ↦ (volume : Measure ℝ)) = fun i : v₁ ↦ μv₁ i.1 := by
        ext i; simp [μv₁, i.2]
      rw [heq]; congr 1; exact Subsingleton.elim _ _
    · have heq : (fun _ : {j : Fin (s + 1) // j ∉ v₁} ↦ densityMeasure φ) =
          fun i : {j : Fin (s + 1) // j ∉ v₁} ↦ μv₁ i.1 := by
        ext i; simp [μv₁, i.2]
      rw [heq]
  exact ((measurePreserving_memInsertZero u').prod
    (measurePreserving_piCongrLeft (fun _ ↦ densityMeasure φ)
      (equivNotMemInsertZero u'))).comp hmp1'

private lemma prod_insert_zero_map_succ {s : ℕ} (u' : Finset (Fin s)) (y : Fin (s + 1) → ℝ)
    (Φ : ℝ → ℝ) (r : ℝ) (tu' : u' → ℝ) :
    (∏ j : ↥(insert 0 (u'.map (Fin.succEmb s))),
      (Φ ((memInsertZeroMeasEquiv u').symm (r, tu') j) -
        if y j.1 ≤ (memInsertZeroMeasEquiv u').symm (r, tu') j then 1 else 0)) =
      (Φ r - if y 0 ≤ r then 1 else 0) *
        ∏ j : u', (Φ (tu' j) - if y j.1.succ ≤ tu' j then 1 else 0) := by
  set v₁ : Finset (Fin (s + 1)) := insert 0 (u'.map (Fin.succEmb s))
  let j0 : v₁ := ⟨0, Finset.mem_insert_self 0 _⟩
  rw [← Finset.mul_prod_erase (Finset.univ : Finset v₁) _ (Finset.mem_univ j0)]
  have h0 : (Φ ((memInsertZeroMeasEquiv u').symm (r, tu') j0) -
        if y j0.1 ≤ (memInsertZeroMeasEquiv u').symm (r, tu') j0 then 1 else 0) =
      (Φ r - if y 0 ≤ r then 1 else 0) := by
    dsimp only [j0]
    rw [memInsertZeroMeasEquiv_symm_zero]
  rw [h0]
  congr 1
  refine Finset.prod_bij
      (fun k hk ↦ ⟨k.1.pred fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h), by
        have hkne : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h)
        rcases Finset.mem_insert.mp k.2 with h0 | hm
        · exact absurd h0 hkne
        · rcases Finset.mem_map.mp hm with ⟨i, hi, his⟩
          have hpred : k.1.pred hkne = i :=
            Fin.succ_injective _ (by rw [Fin.succ_pred k.1 hkne]; exact his.symm)
          rwa [hpred]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ heq ↦ Subtype.ext (by
        have := congrArg Fin.succ (congrArg Subtype.val heq)
        simpa [Fin.succ_pred] using this))
      (fun i _ ↦ ⟨⟨i.1.succ, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero i.1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, Subtype.ext (Fin.pred_succ i.1 (h := Fin.succ_ne_zero _))⟩)
      fun k hk ↦ ?_
  have hkne : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h0)
  have hsucc : (k.1.pred hkne).succ = k.1 := Fin.succ_pred k.1 hkne
  have hkpred : k.1.pred hkne ∈ u' := by
    rcases Finset.mem_insert.mp k.2 with h0 | hm
    · exact absurd h0 hkne
    · rcases Finset.mem_map.mp hm with ⟨i, hi, his⟩
      have hpred : k.1.pred hkne = i :=
        Fin.succ_injective _ (by rw [Fin.succ_pred k.1 hkne]; exact his.symm)
      rwa [hpred]
  have hval : (memInsertZeroMeasEquiv u').symm (r, tu') k = tu' ⟨k.1.pred hkne, hkpred⟩ := by
    have hk_eq : k = ⟨(k.1.pred hkne).succ,
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, hkpred, rfl⟩)⟩ :=
      Subtype.ext hsucc.symm
    conv_lhs => rw [hk_eq]
    exact memInsertZeroMeasEquiv_symm_succ u' r tu' (k.1.pred hkne) hkpred
  rw [hval, hsucc]

private lemma hasDerivAt_and_continuous_sobolevMixedMean {s : ℕ} (φ : ℝ → ℝ)
    {f : (Fin (s + 1) → ℝ) → ℝ} (hf_smooth : IsMixedSmoothReal f)
    (hf_int : IsAnovaIntegrable φ f) (u' : Finset (Fin s)) (tu' : u' → ℝ) :
    let g : ℝ → ℝ := fun r ↦ sobolevMixedMean φ u' (fun z ↦ f (Fin.cons r z)) tu'
    let g' : ℝ → ℝ := fun r ↦ ∫ zc : {j : Fin s // j ∉ u'} → ℝ,
      QMC.mixedPartialDeriv (mixedSubsetIndicator (insert 0 (u'.map (Fin.succEmb s)))) f
        (Fin.cons r (mergeSubsetCoords u' tu' zc)) ∂(Measure.pi fun _ ↦ densityMeasure φ)
    (∀ r, HasDerivAt g (g' r) r) ∧ Continuous g' := by
  intro g g'
  set μc : Measure ({j : Fin s // j ∉ u'} → ℝ) := Measure.pi fun _ ↦ densityMeasure φ
  set v₀ : Finset (Fin (s + 1)) := u'.map (Fin.succEmb s)
  set v₁ : Finset (Fin (s + 1)) := insert 0 v₀
  have hcont_v₀ : Continuous (QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f) := hf_smooth.1 v₀
  have hcont_v₁ : Continuous (QMC.mixedPartialDeriv (mixedSubsetIndicator v₁) f) := hf_smooth.1 v₁
  have hcont_merge :
      Continuous (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦ mergeSubsetCoords u' tu' zc) :=
    continuous_pi fun j ↦ by
      by_cases hj : j ∈ u'
      · simp only [mergeSubsetCoords_mem _ _ hj]; exact continuous_const
      · simp only [mergeSubsetCoords_notMem _ _ hj]
        exact continuous_apply (⟨j, hj⟩ : {j : Fin s // j ∉ u'})
  have hcont_F : ∀ r : ℝ, Continuous (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator u') (fun z ↦ f (Fin.cons r z))
        (mergeSubsetCoords u' tu' zc)) := fun r ↦ by
    have heq : (fun zc ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator u')
        (fun z ↦ f (Fin.cons r z)) (mergeSubsetCoords u' tu' zc)) =
        fun zc ↦ QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
          (Fin.cons r (mergeSubsetCoords u' tu' zc)) := by
      ext zc; exact (mixedPartialDeriv_map_succ u' f r _).symm
    rw [heq]
    exact hcont_v₀.comp (QMC.continuous_finCons continuous_const hcont_merge)
  have hcont_F' : ∀ r : ℝ, Continuous (fun zc : {j : Fin s // j ∉ u'} → ℝ ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator v₁) f
        (Fin.cons r (mergeSubsetCoords u' tu' zc))) := fun r ↦
    hcont_v₁.comp (QMC.continuous_finCons continuous_const hcont_merge)
  have hcont_F'_r : ∀ zc : {j : Fin s // j ∉ u'} → ℝ, Continuous (fun r : ℝ ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator v₁) f
        (Fin.cons r (mergeSubsetCoords u' tu' zc))) := fun zc ↦
    hcont_v₁.comp (QMC.continuous_finCons continuous_id continuous_const)
  have hderiv : ∀ r₀ : ℝ, HasDerivAt g (g' r₀) r₀ := fun r₀ ↦ by
    obtain ⟨B, hB_int, hB_bd⟩ := (hf_int.2.1 u' tu').2 r₀
    have hs_mem : Ioo (r₀ - 1) (r₀ + 1) ∈ 𝓝 r₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
      (Eventually.of_forall fun r ↦ (hcont_F r).aestronglyMeasurable)
      ((hf_int.2.1 u' tu').1 r₀) (hcont_F' r₀).aestronglyMeasurable
      (ae_of_all _ fun zc r hr ↦ by simpa [Real.norm_eq_abs] using hB_bd r hr zc)
      hB_int (ae_of_all _ fun zc r _ ↦ hf_smooth.2.1 u' (mergeSubsetCoords u' tu' zc) r)).2
  have hcont_g' : Continuous g' := by
    rw [continuous_iff_continuousAt]
    intro r₀
    obtain ⟨B, hB_int, hB_bd⟩ := (hf_int.2.1 u' tu').2 r₀
    have hs_mem : Ioo (r₀ - 1) (r₀ + 1) ∈ 𝓝 r₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    refine continuousAt_of_dominated
      (Eventually.of_forall fun r ↦ (hcont_F' r).aestronglyMeasurable) ?_ hB_int
      (ae_of_all _ fun zc ↦ (hcont_F'_r zc).continuousAt)
    filter_upwards [hs_mem] with r hr
    exact ae_of_all _ fun zc ↦ by simpa [Real.norm_eq_abs] using hB_bd r hr zc
  exact ⟨hderiv, hcont_g'⟩

private lemma anova_reproducing_succ_term {s : ℕ} (φ : ℝ → ℝ) [IsProbDensity φ]
    {f : (Fin (s + 1) → ℝ) → ℝ} (hf_smooth : IsMixedSmoothReal f) (hf_int : IsAnovaIntegrable φ f)
    (y : Fin (s + 1) → ℝ) (u' : Finset (Fin s)) :
    (∫ tu' : u' → ℝ, sobolevMixedMean φ u' (fun z ↦ f (Fin.cons (y 0) z)) tu' *
      ∏ j : u', (cdf (densityMeasure φ) (tu' j) - if Fin.tail y j.1 ≤ tu' j then 1 else 0)) =
    (∫ tu : ↥(u'.map (Fin.succEmb s)) → ℝ,
      sobolevMixedMean φ (u'.map (Fin.succEmb s)) f tu *
        ∏ j : ↥(u'.map (Fin.succEmb s)),
          (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0)) +
    (∫ tu : ↥(insert 0 (u'.map (Fin.succEmb s))) → ℝ,
      sobolevMixedMean φ (insert 0 (u'.map (Fin.succEmb s))) f tu *
        ∏ j : ↥(insert 0 (u'.map (Fin.succEmb s))),
          (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0)) := by
  set Φ := cdf (densityMeasure φ)
  set y₀ : ℝ := y 0
  set y' : Fin s → ℝ := Fin.tail y
  set v₀ : Finset (Fin (s + 1)) := u'.map (Fin.succEmb s)
  set v₁ : Finset (Fin (s + 1)) := insert 0 v₀
  let Ku' : (u' → ℝ) → ℝ := fun tu' ↦
    ∏ j : u', (Φ (tu' j) - if y' j.1 ≤ tu' j then 1 else 0)
  let μc : Measure ({j : Fin s // j ∉ u'} → ℝ) := Measure.pi fun _ ↦ densityMeasure φ
  let _ : SigmaFinite (densityMeasure φ) := sigmaFinite_densityMeasure φ
  let _ : SigmaFinite μc := inferInstance
  let g_fn : (u' → ℝ) → ℝ → ℝ :=
    fun tu' r ↦ sobolevMixedMean φ u' (fun z ↦ f (Fin.cons r z)) tu'
  let g'_fn : (u' → ℝ) → ℝ → ℝ := fun tu' r ↦ ∫ zc : {j : Fin s // j ∉ u'} → ℝ,
    QMC.mixedPartialDeriv (mixedSubsetIndicator v₁) f
      (Fin.cons r (mergeSubsetCoords u' tu' zc)) ∂μc
  have hK_v₀ : ∀ tu' : u' → ℝ,
      (∏ j : v₀, (Φ ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u')) tu' j) -
        if y j.1 ≤ (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u')) tu' j
        then 1 else 0)) = Ku' tu' := fun tu' ↦ by
    refine (Finset.prod_equiv (equivMapSucc u') (by simp) fun i _ ↦ ?_).symm
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have h_full_v₀ : Integrable (fun p : (u' → ℝ) × (ℝ × ({j : Fin s // j ∉ u'} → ℝ)) ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
        (Fin.cons p.2.1 (mergeSubsetCoords u' p.1 p.2.2)) * Ku' p.1)
      (volume.prod ((densityMeasure φ).prod μc)) := by
    have hmp := (measurePreserving_fullMapSucc φ u').symm
    have hcomp := (hmp.integrable_comp_emb (fullMapSuccMeasEquiv u').symm.measurableEmbedding).2
      (hf_int.1 v₀ y)
    refine hcomp.congr (ae_of_all _ fun ⟨tu', r, zc⟩ ↦ ?_)
    have hsymm : (fullMapSuccMeasEquiv u').symm (tu', (r, zc)) =
        Fin.cons r (mergeSubsetCoords u' tu' zc) :=
      fullMapSuccMeasEquiv_symm u' tu' r zc
    simp only [Function.comp_def, hsymm]
    congr 1
    rw [← Finset.prod_coe_sort v₀]
    have h_eq : ∀ j : v₀,
        (Fin.cons r (mergeSubsetCoords u' tu' zc) : Fin (s + 1) → ℝ) j.1 =
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u')) tu' j := fun j ↦ by
      have hsucc : ((equivMapSucc u').symm j).1.succ = j.1 := equivMapSucc_symm_succ u' j
      rw [← hsucc, Fin.cons_succ, mergeSubsetCoords_mem tu' zc ((equivMapSucc u').symm j).2,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
    simp_rw [h_eq]
    exact hK_v₀ tu'
  have h_v₀_ae := h_full_v₀.prod_right_ae
  have h_v₀_int_tu' : Integrable (fun tu' : u' → ℝ ↦
      (∫ q : ℝ × ({j : Fin s // j ∉ u'} → ℝ),
        QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
          (Fin.cons q.1 (mergeSubsetCoords u' tu' q.2)) ∂((densityMeasure φ).prod μc)) *
        Ku' tu') volume := by
    simpa [integral_mul_const] using h_full_v₀.integral_prod_left
  have h_v₀_eq : ∫ tu : ↥v₀ → ℝ, sobolevMixedMean φ v₀ f tu *
        ∏ j : v₀, (Φ (tu j) - if y j.1 ≤ tu j then 1 else 0) =
      ∫ tu' : u' → ℝ,
        (∫ q : ℝ × ({j : Fin s // j ∉ u'} → ℝ),
          QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
            (Fin.cons q.1 (mergeSubsetCoords u' tu' q.2)) ∂((densityMeasure φ).prod μc)) *
          Ku' tu' := by
    have hmp_u :=
      measurePreserving_piCongrLeft (fun _ : v₀ ↦ (volume : Measure ℝ)) (equivMapSucc u')
    change (∫ tu : v₀ → ℝ, sobolevMixedMean φ v₀ f tu *
        ∏ j : v₀, (Φ (tu j) - if y j.1 ≤ tu j then 1 else 0)
        ∂(Measure.pi fun _ : v₀ ↦ (volume : Measure ℝ))) = _
    rw [← hmp_u.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun tu' ↦ ?_)
    have hmp_c := (measurePreserving_notMemMapSucc φ u').symm
    have hmean_eq : sobolevMixedMean φ v₀ f
          ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (equivMapSucc u')) tu') =
        ∫ q : ℝ × ({j : Fin s // j ∉ u'} → ℝ),
          QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
            (Fin.cons q.1 (mergeSubsetCoords u' tu' q.2)) ∂((densityMeasure φ).prod μc) := by
      rw [sobolevMixedMean_def, ← hmp_c.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun ⟨r, zc⟩ ↦ ?_)
      dsimp only [v₀]
      rw [mergeSubsetCoords_map_succ]
    dsimp only
    rw [hmean_eq, hK_v₀ tu']
  have h_full_v₁ : Integrable (fun p : (ℝ × (u' → ℝ)) × ({j : Fin s // j ∉ u'} → ℝ) ↦
      QMC.mixedPartialDeriv (mixedSubsetIndicator v₁) f
        (Fin.cons p.1.1 (mergeSubsetCoords u' p.1.2 p.2)) *
        ((Φ p.1.1 - if y₀ ≤ p.1.1 then 1 else 0) * Ku' p.1.2))
      ((volume.prod volume).prod μc) := by
    have hmp := (measurePreserving_fullInsertZero φ u').symm
    have hcomp := (hmp.integrable_comp_emb (fullInsertZeroMeasEquiv u').symm.measurableEmbedding).2
      (hf_int.1 v₁ y)
    refine hcomp.congr (ae_of_all _ fun ⟨⟨r, tu'⟩, zc⟩ ↦ ?_)
    have hsymm : (fullInsertZeroMeasEquiv u').symm ((r, tu'), zc) =
        Fin.cons r (mergeSubsetCoords u' tu' zc) :=
      fullInsertZeroMeasEquiv_symm u' r tu' zc
    simp only [Function.comp_def, hsymm]
    congr 1
    rw [← Finset.prod_coe_sort v₁]
    have h_eq : ∀ j : v₁,
        (Fin.cons r (mergeSubsetCoords u' tu' zc) : Fin (s + 1) → ℝ) j.1 =
          (memInsertZeroMeasEquiv u').symm (r, tu') j :=
      fun j ↦ by
        rcases eq_or_ne j.1 0 with h0 | hne
        · have hj0 : j = ⟨0, Finset.mem_insert_self 0 _⟩ := Subtype.ext h0
          rw [hj0, Fin.cons_zero, memInsertZeroMeasEquiv_symm_zero]
        · have hsucc : (j.1.pred hne).succ = j.1 := Fin.succ_pred j.1 hne
          have hjpred : j.1.pred hne ∈ u' := by
            rcases Finset.mem_insert.mp j.2 with h0 | hm
            · exact absurd h0 hne
            · rcases Finset.mem_map.mp hm with ⟨i, hi, his⟩
              have hpred : j.1.pred hne = i :=
                Fin.succ_injective _ (by rw [Fin.succ_pred j.1 hne]; exact his.symm)
              rwa [hpred]
          have hj_eq : j = ⟨(j.1.pred hne).succ,
              Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, hjpred, rfl⟩)⟩ :=
            Subtype.ext hsucc.symm
          conv_lhs => rw [← hsucc, Fin.cons_succ, mergeSubsetCoords_mem tu' zc hjpred]
          conv_rhs => rw [hj_eq, memInsertZeroMeasEquiv_symm_succ u' r tu' (j.1.pred hne) hjpred]
    simp_rw [h_eq]
    exact prod_insert_zero_map_succ u' y Φ r tu'
  have h_v₁_prod_int : Integrable (fun q : ℝ × (u' → ℝ) ↦
      g'_fn q.2 q.1 * ((Φ q.1 - if y₀ ≤ q.1 then 1 else 0) * Ku' q.2))
      (volume.prod volume) := by
    refine (h_full_v₁.integral_prod_left).congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [g'_fn]
    exact integral_mul_const ((Φ q.1 - if y₀ ≤ q.1 then 1 else 0) * Ku' q.2) _
  have h_v₁_ae : ∀ᵐ tu' ∂volume, Integrable (fun r : ℝ ↦
      ((Φ r - if y₀ ≤ r then 1 else 0) * g'_fn tu' r) * Ku' tu') volume := by
    filter_upwards [h_v₁_prod_int.prod_left_ae] with tu' htu'
    exact htu'.congr (ae_of_all _ fun r ↦ by ring)
  have h_v₁_int_tu' : Integrable (fun tu' : u' → ℝ ↦
      (∫ r : ℝ, (Φ r - if y₀ ≤ r then 1 else 0) * g'_fn tu' r) * Ku' tu') volume := by
    refine h_v₁_prod_int.swap.integral_prod_left.congr (ae_of_all _ fun tu' ↦ ?_)
    simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)
  have h_v₁_eq : ∫ tu : ↥v₁ → ℝ, sobolevMixedMean φ v₁ f tu *
        ∏ j : v₁, (Φ (tu j) - if y j.1 ≤ tu j then 1 else 0) =
      ∫ tu' : u' → ℝ,
        (∫ r : ℝ, (Φ r - if y₀ ≤ r then 1 else 0) * g'_fn tu' r) * Ku' tu' := by
    change (∫ tu : v₁ → ℝ, sobolevMixedMean φ v₁ f tu *
        ∏ j : v₁, (Φ (tu j) - if y j.1 ≤ tu j then 1 else 0)
        ∂(Measure.pi fun _ : v₁ ↦ (volume : Measure ℝ))) = _
    rw [← (measurePreserving_memInsertZero u').symm.integral_comp']
    have h_integrand : ∀ q : ℝ × (u' → ℝ),
        sobolevMixedMean φ v₁ f ((memInsertZeroMeasEquiv u').symm q) *
          ∏ j : v₁, (Φ ((memInsertZeroMeasEquiv u').symm q j) -
            if y j.1 ≤ (memInsertZeroMeasEquiv u').symm q j then 1 else 0) =
        g'_fn q.2 q.1 * ((Φ q.1 - if y₀ ≤ q.1 then 1 else 0) * Ku' q.2) := by
      rintro ⟨r, tu'⟩
      have hmp_c := (measurePreserving_piCongrLeft
        (fun _ : {j : Fin s // j ∉ u'} ↦ densityMeasure φ) (equivNotMemInsertZero u')).symm
      have hmean_eq : sobolevMixedMean φ v₁ f ((memInsertZeroMeasEquiv u').symm (r, tu')) =
          g'_fn tu' r := by
        rw [sobolevMixedMean_def, ← hmp_c.integral_comp']
        refine integral_congr_ae (ae_of_all _ fun zc ↦ ?_)
        dsimp only [v₁, v₀]
        rw [mergeSubsetCoords_insert_zero_map_succ]
      rw [hmean_eq, prod_insert_zero_map_succ]
      rfl
    simp_rw [h_integrand]
    change (∫ q : ℝ × (u' → ℝ),
        g'_fn q.2 q.1 * ((Φ q.1 - if y₀ ≤ q.1 then 1 else 0) * Ku' q.2)
        ∂(volume.prod volume)) = _
    rw [integral_prod_symm _ h_v₁_prod_int]
    refine integral_congr_ae (ae_of_all _ fun tu' ↦ ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)
  rw [h_v₀_eq, h_v₁_eq, ← integral_add h_v₀_int_tu' h_v₁_int_tu']
  refine integral_congr_ae ?_
  filter_upwards [h_v₀_ae, h_v₁_ae] with tu' htu'₀ htu'₁
  by_cases hK : Ku' tu' = 0
  · change g_fn tu' y₀ * Ku' tu' = _ * Ku' tu' + _ * Ku' tu'
    simp only [hK, mul_zero, add_zero]
  · have hderiv_cont := hasDerivAt_and_continuous_sobolevMixedMean φ hf_smooth hf_int u' tu'
    have h_prod_int : Integrable (fun q : ℝ × ({j : Fin s // j ∉ u'} → ℝ) ↦
        QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
          (Fin.cons q.1 (mergeSubsetCoords u' tu' q.2))) ((densityMeasure φ).prod μc) :=
      (htu'₀.div_const (Ku' tu')).congr (ae_of_all _ fun q ↦ by simp [mul_div_cancel_right₀ _ hK])
    have hg_int : Integrable (g_fn tu') (densityMeasure φ) := by
      refine h_prod_int.integral_prod_left.congr (ae_of_all _ fun r ↦ ?_)
      dsimp only [g_fn, sobolevMixedMean, v₀]
      refine integral_congr_ae (ae_of_all _ fun zc ↦ ?_)
      dsimp only
      exact mixedPartialDeriv_map_succ u' f r (mergeSubsetCoords u' tu' zc)
    have hg_int_eq : ∫ r : ℝ, g_fn tu' r ∂(densityMeasure φ) =
        ∫ q : ℝ × ({j : Fin s // j ∉ u'} → ℝ),
          QMC.mixedPartialDeriv (mixedSubsetIndicator v₀) f
            (Fin.cons q.1 (mergeSubsetCoords u' tu' q.2)) ∂((densityMeasure φ).prod μc) := by
      rw [integral_prod _ h_prod_int]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      dsimp only [g_fn, sobolevMixedMean, v₀]
      refine integral_congr_ae (ae_of_all _ fun zc ↦ ?_)
      dsimp only
      exact (mixedPartialDeriv_map_succ u' f r (mergeSubsetCoords u' tu' zc)).symm
    have hg'_int : Integrable (fun r : ℝ ↦ (Φ r - if y₀ ≤ r then 1 else 0) * g'_fn tu' r) volume :=
      (htu'₁.div_const (Ku' tu')).congr (ae_of_all _ fun r ↦ by simp [mul_div_cancel_right₀ _ hK])
    have hibp := integral_kernelFeature_mul_deriv_eq_of_integrable y₀
      hderiv_cont.1 hderiv_cont.2 hg_int hg'_int
    change g_fn tu' y₀ * Ku' tu' = _
    dsimp only [g_fn]
    dsimp only [g_fn] at hg_int_eq
    rw [hibp, hg_int_eq, add_mul]

/-- The `s`-dimensional ANOVA reproducing formula over `ℝ^s` with respect to `densityMeasure φ`:
`f(y) = ∑_{u ⊆ Fin s} ∫ sobolevMixedMean φ u f(t_u) ∏_{j ∈ u} (Φ(t_j) - 1_{y_j ≤ t_j}) dt_u`. -/
theorem anova_reproducing {s : ℕ} (φ : ℝ → ℝ) [IsProbDensity φ]
    {f : (Fin s → ℝ) → ℝ} (hf_smooth : IsMixedSmoothReal f) (hf_int : IsAnovaIntegrable φ f)
    (y : Fin s → ℝ) :
    f y = ∑ u : Finset (Fin s), ∫ tu : u → ℝ,
      sobolevMixedMean φ u f tu *
        ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) := by
  induction s with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext u
      rw [Finset.mem_singleton]
      exact iff_of_true (Finset.mem_univ u) (Finset.eq_empty_of_isEmpty u)
    rw [huniv, Finset.sum_singleton]
    have hconst : (fun tu : (∅ : Finset (Fin 0)) → ℝ ↦
        sobolevMixedMean φ ∅ f tu *
          ∏ j : (∅ : Finset (Fin 0)), (cdf (densityMeasure φ) (tu j) -
            if y j.1 ≤ tu j then 1 else 0)) = fun _ ↦ f y := by
      ext tu
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, sobolevMixedMean_def]
      have hconst_c : (fun yc : {j : Fin 0 // j ∉ (∅ : Finset (Fin 0))} → ℝ ↦
          QMC.mixedPartialDeriv (mixedSubsetIndicator (∅ : Finset (Fin 0))) f
            (mergeSubsetCoords ∅ tu yc)) = fun _ ↦ f y := by
        ext yc
        rw [mixedSubsetIndicator_empty, QMC.mixedPartialDeriv_zero_order]
        congr 1; exact Subsingleton.elim _ _
      rw [hconst_c, integral_const]
      have hprob : (Measure.pi fun _ : {j : Fin 0 // j ∉ (∅ : Finset (Fin 0))} ↦
          densityMeasure φ).real Set.univ = 1 := by
        rw [Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one]
      rw [hprob, one_smul]
    rw [hconst, integral_const]
    have hvol : (volume : Measure ((∅ : Finset (Fin 0)) → ℝ)).real Set.univ = 1 := by
      change (Measure.pi fun _ : (∅ : Finset (Fin 0)) ↦ (volume : Measure ℝ)).real Set.univ = 1
      rw [Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one]
    rw [hvol, one_smul]
  | succ s ih =>
    have h_ih := ih (hf_smooth.2.2 (y 0)) (hf_int.2.2 (y 0)) (Fin.tail y)
    have h_fy : f y = f (Fin.cons (y 0) (Fin.tail y)) :=
      congrArg f (Fin.cons_self_tail y).symm
    rw [h_fy, h_ih]
    simp_rw [anova_reproducing_succ_term φ hf_smooth hf_int y, Finset.sum_add_distrib]
    have hsplit_sum : ∑ u : Finset (Fin (s + 1)), ∫ tu : u → ℝ,
          sobolevMixedMean φ u f tu *
            ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) =
        (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ (0 : Fin (s + 1)) ∉ u),
          ∫ tu : u → ℝ, sobolevMixedMean φ u f tu *
            ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0)) +
        (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (s + 1)) ↦ (0 : Fin (s + 1)) ∈ u),
          ∫ tu : u → ℝ, sobolevMixedMean φ u f tu *
            ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : Finset (Fin (s + 1)) ↦ (0 : Fin (s + 1)) ∈ u) _).symm.trans (add_comm _ _)
    rw [hsplit_sum]
    congr 1
    · refine Finset.sum_bij (fun u' _ ↦ u'.map (Fin.succEmb s)) ?_ ?_ ?_ ?_
      · intro u' _; simp
      · intro u₁ _ u₂ _ heq; exact Finset.map_injective (Fin.succEmb s) heq
      · intro v hv
        have hv0 : (0 : Fin (s + 1)) ∉ v := (Finset.mem_filter.mp hv).2
        refine ⟨v.preimage Fin.succ (Fin.succ_injective s).injOn, Finset.mem_univ _, ?_⟩
        ext i; refine Fin.cases (by simp [hv0]) (fun j ↦ by simp) i
      · intro u' _; rfl
    · refine Finset.sum_bij (fun u' _ ↦ insert 0 (u'.map (Fin.succEmb s))) ?_ ?_ ?_ ?_
      · intro u' _; simp
      · intro u₁ _ u₂ _ heq
        have h0₁ : (0 : Fin (s + 1)) ∉ u₁.map (Fin.succEmb s) := by simp
        have h0₂ : (0 : Fin (s + 1)) ∉ u₂.map (Fin.succEmb s) := by simp
        have heq_erase : (insert 0 (u₁.map (Fin.succEmb s))).erase 0 =
            (insert 0 (u₂.map (Fin.succEmb s))).erase 0 := congrArg (fun t ↦ t.erase 0) heq
        rw [Finset.erase_insert h0₁, Finset.erase_insert h0₂] at heq_erase
        exact Finset.map_injective (Fin.succEmb s) heq_erase
      · intro v hv
        have hv0 : (0 : Fin (s + 1)) ∈ v := (Finset.mem_filter.mp hv).2
        refine ⟨v.preimage Fin.succ (Fin.succ_injective s).injOn, Finset.mem_univ _, ?_⟩
        ext i; refine Fin.cases (by simp [hv0]) (fun j ↦ by simp) i
      · intro u' _; rfl

end Papers.arxiv_2503_05334
