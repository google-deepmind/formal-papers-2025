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
public import Papers.arxiv_2511_16864.PosteriorMonotonicity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Bayesian Orthogonality Conditions, Additive Gaussian Bridge, and Operator Characterizations

This module formalizes Section 2.2 (Propositions 1 and 3, Eqs. (6)–(7) and (12)–(13)), the
Bayes disintegration bridge for the additive standard Gaussian observation model $Y = X + Z$
($X \sim f\,dx$, $Z \sim \mathcal{N}(0, 1)$ independent), and Section 2.4 (Proposition 4, Eq. (18))
of Barnes and Dytso, *Functional uniqueness and stability of Gaussian priors in optimal $L^1$
estimation* (`arXiv:2511.16864v2`), under standard Lean axioms.

## Main declarations

1. **Proposition 1 ($L^2$ and $L^1$ Orthogonality, Eqs. (6)–(7))**:
   `integral_sub_condExp_mul_comp_eq_zero`, `integrable_mul_sign_exp`,
   `integral_mul_sign_exp_eq_posteriorNorm_sub_two_setIntegral`,
   `integral_mul_sign_exp_eq_posteriorNorm_mul_one_sub_two_condCdf`,
   `opT_eq_posteriorNorm_mul_one_sub_two_condCdf`,
   `integral_mul_sign_sub_condMedian_exp_eq_zero`,
   `integral_sign_sub_condMedian_posteriorDensity_eq_zero`,
   `integral_condMedian_orthogonality_l1`.
2. **Additive Standard Gaussian Bayes Disintegration Bridge ($Y = X + Z$)**:
   `measurable_condMedian`, `measurable_posteriorMean`,
   `integrable_prod_mul_gaussianChannelKernel`, `integral_comp_add_gaussian_eq`,
   `map_add_gaussian_eq_withDensity`, `condExpGiven_add_gaussian_eq_posteriorMean_ae`,
   `condExpGiven_indicator_add_gaussian_eq_condCdf_ae`,
   `integral_sign_sub_condMedian_mul_comp_eq_zero`.
3. **Proposition 3 (Vanishing of $T_a[f]$ vs. Linear Conditional Median, Eqs. (12)–(13))**:
   `opT_eq_zero_iff_condCdf_eq_half`, `opT_eq_zero_iff_condMedian_eq_of_ae_pos`,
   `opT_eq_zero_iff_condMedian_eq`, `forall_opT_eq_zero_iff_forall_condMedian_eq`,
   `forall_opT_eq_zero_iff_forall_condMedian_eq_of_ae_pos`,
   `ae_opT_eq_zero_iff_ae_condMedian_eq`, `ae_opT_eq_zero_iff_ae_condMedian_eq_of_ae_pos`.
4. **Proposition 4 (Adjoint Operator Duality, Eq. (18))**: `opTStar_eq_neg_opT_inv`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_16864

/-! ### 1. Section 2.2, Proposition 1: $L^2$ and $L^1$ Orthogonality (Eqs. (6)–(7)) -/

/-- **Proposition 1 ($L^2$ Case, Eq. (6))**: conditional-mean orthogonality
`∫ ω, (X ω - P[X | Y] ω) * g (Y ω) ∂P = 0` for `X ∈ L²(P)` and `g ∘ Y ∈ L²(P)`. -/
theorem integral_sub_condExp_mul_comp_eq_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {g : ℝ → ℝ}
    (hX : MemLp X 2 P) (hY : Measurable Y) (hg : Measurable g) (hgY : MemLp (g ∘ Y) 2 P) :
    ∫ ω, (X ω - P[X | MeasurableSpace.comap Y inferInstance] ω) * g (Y ω) ∂P = 0 := by
  have h0 := integral_comp_mul_sub_condExpGiven_eq_zero (μ := P) hY hX hg hgY
  simpa only [mul_comm, condExpGiven_def] using h0

/-- For any `f` such that `u ↦ f u * gaussianChannelKernel u y` is integrable, multiplying by
`Real.sign (u - m)` preserves integrability. -/
theorem integrable_mul_sign_exp {f : ℝ → ℝ} {y : ℝ}
    (hint : Integrable (fun u ↦ f u * gaussianChannelKernel u y) volume) (m : ℝ) :
    Integrable (fun u ↦ f u * Real.sign (u - m) * Real.exp (-(u - y) ^ 2 / 2)) volume := by
  have hm : Measurable (fun u : ℝ ↦ Real.sign (u - m)) :=
    TauCeti.measurable_real_sign.comp (measurable_id.sub measurable_const)
  refine hint.mono ((hint.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr
    (Eventually.of_forall fun u ↦ by
      simp only [Pi.mul_apply, gaussianChannelKernel_apply]; ring))
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← gaussianChannelKernel_apply,
    show f u * Real.sign (u - m) * gaussianChannelKernel u y =
      (f u * gaussianChannelKernel u y) * Real.sign (u - m) by ring, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases Real.sign_apply_eq (u - m) with h | h | h <;> simp [h]

/-- Decomposition of `∫ u, f u * sign(u - m) * exp(-(u - y)^2 / 2)` as
`posteriorNorm f y - 2 * ∫ u in Iic m, f u * gaussianChannelKernel u y`. -/
theorem integral_mul_sign_exp_eq_posteriorNorm_sub_two_setIntegral {f : ℝ → ℝ} {y : ℝ}
    (hint : Integrable (fun u ↦ f u * gaussianChannelKernel u y) volume) (m : ℝ) :
    (∫ u : ℝ, f u * Real.sign (u - m) * Real.exp (-(u - y) ^ 2 / 2)) =
      posteriorNorm f y - 2 * ∫ u in Set.Iic m, f u * gaussianChannelKernel u y := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ m := by rw [ae_iff]; simp
  have hae : (fun u : ℝ ↦ f u * Real.sign (u - m) * Real.exp (-(u - y) ^ 2 / 2)) =ᵐ[volume]
      fun u : ℝ ↦ f u * gaussianChannelKernel u y -
        2 * (Set.Iic m).indicator (fun v ↦ f v * gaussianChannelKernel v y) u := by
    filter_upwards [hne] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [Real.sign_of_neg (sub_lt_zero.mpr hlt), Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le),
        gaussianChannelKernel_apply]
      ring
    · rw [Real.sign_of_pos (sub_pos.mpr hgt), Set.indicator_of_notMem (Set.notMem_Iic.mpr hgt),
        gaussianChannelKernel_apply]
      ring
  have hind : Integrable
      (fun u : ℝ ↦ 2 * (Set.Iic m).indicator (fun v ↦ f v * gaussianChannelKernel v y) u)
      volume :=
    ((integrable_indicator_iff measurableSet_Iic).mpr hint.integrableOn).const_mul 2
  rw [integral_congr_ae hae, integral_sub hint hind, integral_const_mul,
    integral_indicator measurableSet_Iic, posteriorNorm_apply]

/-- Expressing the signed kernel integral in terms of `posteriorNorm` and `condCdf`. -/
theorem integral_mul_sign_exp_eq_posteriorNorm_mul_one_sub_two_condCdf
    {f : ℝ → ℝ} [IsPriorDensity f] (y m : ℝ) :
    (∫ u : ℝ, f u * Real.sign (u - m) * Real.exp (-(u - y) ^ 2 / 2)) =
      posteriorNorm f y * (1 - 2 * condCdf f y m) := by
  rw [integral_mul_sign_exp_eq_posteriorNorm_sub_two_setIntegral
    (integrable_mul_gaussianChannelKernel y) m]
  have hcdf : condCdf f y m =
      (∫ u in Set.Iic m, f u * gaussianChannelKernel u y) / posteriorNorm f y := by
    simp only [condCdf_apply, posteriorDensity_apply, integral_div]
  have hne : posteriorNorm f y ≠ 0 := (posteriorNorm_pos (f := f) y).ne'
  rw [hcdf]; field_simp [hne]

/-- Expressing `opT a f y` via `posteriorNorm f y` and `condCdf f y (a * y)`. -/
theorem opT_eq_posteriorNorm_mul_one_sub_two_condCdf {f : ℝ → ℝ} [IsPriorDensity f] (a y : ℝ) :
    opT a f y = posteriorNorm f y * (1 - 2 * condCdf f y (a * y)) := by
  rw [opT_apply]
  exact integral_mul_sign_exp_eq_posteriorNorm_mul_one_sub_two_condCdf y (a * y)

/-- Pointwise kernel orthogonality at the conditional median:
`∫ x, f x * sign(x - condMedian f y) * exp(-(x - y)^2 / 2) = 0`. -/
theorem integral_mul_sign_sub_condMedian_exp_eq_zero {f : ℝ → ℝ} [IsPriorDensity f] (y : ℝ) :
    (∫ x : ℝ, f x * Real.sign (x - condMedian f y) * Real.exp (-(x - y) ^ 2 / 2)) = 0 := by
  rw [integral_mul_sign_exp_eq_posteriorNorm_mul_one_sub_two_condCdf, condCdf_condMedian]
  ring

/-- Posterior-density $L^1$ orthogonality at each `y : ℝ`:
`∫ x, sign(x - condMedian f y) * posteriorDensity f y x = 0`. -/
theorem integral_sign_sub_condMedian_posteriorDensity_eq_zero {f : ℝ → ℝ} [IsPriorDensity f]
    (y : ℝ) : (∫ x : ℝ, Real.sign (x - condMedian f y) * posteriorDensity f y x) = 0 := by
  have hrew : (fun x : ℝ ↦ Real.sign (x - condMedian f y) * posteriorDensity f y x) =
      fun x : ℝ ↦ (posteriorNorm f y)⁻¹ *
        (f x * Real.sign (x - condMedian f y) * Real.exp (-(x - y) ^ 2 / 2)) := by
    ext x; simp only [posteriorDensity_apply, gaussianChannelKernel_apply]; ring
  rw [hrew, integral_const_mul, integral_mul_sign_sub_condMedian_exp_eq_zero, mul_zero]

/-- **Proposition 1 ($L^1$ Case, disintegrated form, Eq. (7))**:
for any measure `μ_Y` on `ℝ` and any test function `g : ℝ → ℝ`,
`∫ y, (∫ x, sign(x - condMedian f y) * posteriorDensity f y x) * g y ∂μ_Y = 0`. -/
theorem integral_condMedian_orthogonality_l1 {f : ℝ → ℝ} [IsPriorDensity f]
    (μ_Y : Measure ℝ) (g : ℝ → ℝ) :
    (∫ y : ℝ, (∫ x : ℝ, Real.sign (x - condMedian f y) * posteriorDensity f y x) * g y ∂μ_Y) =
      0 := by
  simp_rw [integral_sign_sub_condMedian_posteriorDensity_eq_zero, zero_mul, integral_zero]

/-! ### 2. Additive Standard Gaussian Bayes Disintegration Bridge ($Y = X + Z$) -/

/-- Measurability of `condMedian f` (by monotonicity). -/
@[fun_prop] theorem measurable_condMedian {f : ℝ → ℝ} [IsPriorDensity f] :
    Measurable (condMedian f) :=
  monotone_condMedian.measurable

private lemma posteriorMean_mul_posteriorNorm {f : ℝ → ℝ} [IsPriorDensity f] (y : ℝ) :
    posteriorMean f y * posteriorNorm f y =
      ∫ u : ℝ, u * (f u * gaussianChannelKernel u y) := by
  have hne : posteriorNorm f y ≠ 0 := (posteriorNorm_pos (f := f) y).ne'
  rw [posteriorMean_apply, ← eq_div_iff hne, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [posteriorDensity_apply]; ring

/-- Measurability of `posteriorMean f`. -/
@[fun_prop] theorem measurable_posteriorMean {f : ℝ → ℝ} [IsPriorDensity f] :
    Measurable (posteriorMean f) := by
  have hnum : StronglyMeasurable fun y : ℝ ↦
      ∫ u : ℝ, u * (f u * gaussianChannelKernel u y) := by
    refine StronglyMeasurable.integral_prod_left (f := fun u y : ℝ ↦
      u * (f u * gaussianChannelKernel u y)) ?_
    refine (measurable_fst.mul ((IsPriorDensity.measurable.comp measurable_fst).mul ?_)
      ).stronglyMeasurable
    simp only [gaussianChannelKernel_def]
    exact Real.continuous_exp.measurable.comp
      ((((measurable_fst.sub measurable_snd).pow_const 2).neg).div_const 2)
  have hrew : posteriorMean f = fun y : ℝ ↦
      (∫ u : ℝ, u * (f u * gaussianChannelKernel u y)) / posteriorNorm f y := by
    ext y
    rw [← posteriorMean_mul_posteriorNorm y,
      mul_div_cancel_right₀ _ (posteriorNorm_pos (f := f) y).ne']
  rw [hrew]
  exact hnum.measurable.div continuous_posteriorNorm.measurable

private lemma gaussianPDF_zero_one_eq_ofReal (z : ℝ) :
    gaussianPDF 0 1 z =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) := by
  rw [gaussianPDF_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]

private lemma measurable_gaussianChannelKernel_prod :
    Measurable (fun p : ℝ × ℝ ↦ gaussianChannelKernel p.1 p.2) := by
  simp only [gaussianChannelKernel_def]
  exact Real.continuous_exp.measurable.comp
    ((((measurable_fst.sub measurable_snd).pow_const 2).neg).div_const 2)

private lemma measurable_jointDensity (f : ℝ → ℝ) [IsPriorDensity f] :
    Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (f p.1 * gaussianChannelKernel p.1 p.2))) :=
  (measurable_const.mul ((IsPriorDensity.measurable.comp measurable_fst).mul
    measurable_gaussianChannelKernel_prod)).ennreal_ofReal

private lemma map_mk_add_gaussian_eq_withDensity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1) :
    Measure.map (fun ω ↦ (X ω, X ω + Z ω)) P =
      (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (f p.1 * gaussianChannelKernel p.1 p.2)))
          := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let ρ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c * (f p.1 * gaussianChannelKernel p.1 p.2))
  have hρ_m : Measurable ρ := measurable_jointDensity f
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hZm.aemeasurable).mp hXZ
  refine Measure.ext fun s hs ↦ ?_
  have hs_ind : Measurable (s.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  have hs_comp : Measurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, p.1 + p.2)) :=
    hs_ind.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hXYm : Measurable (fun ω ↦ (X ω, X ω + Z ω)) := hXm.prodMk (hXm.add hZm)
  have hXZ_eq : ∫⁻ a : ℝ × ℝ, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) a ∂Measure.map
      (fun ω ↦ (X ω, X ω + Z ω)) P =
      ∫⁻ p : ℝ × ℝ, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, p.1 + p.2) ∂Measure.map
        (fun ω ↦ (X ω, Z ω)) P := by
    rw [lintegral_map hs_ind hXYm, lintegral_map hs_comp (hXm.prodMk hZm)]
  rw [← lintegral_indicator_one hs, hXZ_eq, hprod, hX_law, hZ_law,
    lintegral_prod _ hs_comp.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ IsPriorDensity.measurable.ennreal_ofReal
      (hs_comp.lintegral_prod_right),
    withDensity_apply ρ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hρ_m.indicator hs).aemeasurable]
  congr 1; ext x
  dsimp only [Pi.mul_apply]
  have hinner_m : Measurable fun z : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, x + z) :=
    hs_ind.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hinner_m]
  have hshift : (∫⁻ z : ℝ, gaussianPDF 0 1 z * s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, x + z)) =
      ∫⁻ y : ℝ, ENNReal.ofReal (c * gaussianChannelKernel x y) * s.indicator 1 (x, y) := by
    rw [← lintegral_add_left_eq_self
      (fun y : ℝ ↦ ENNReal.ofReal (c * gaussianChannelKernel x y) * s.indicator 1 (x, y)) x]
    refine lintegral_congr fun z ↦ ?_
    rw [gaussianPDF_zero_one_eq_ofReal, gaussianChannelKernel_apply]
    dsimp only [c]; congr 2; ring
  have hmul_m : Measurable fun y : ℝ ↦
      ENNReal.ofReal (c * gaussianChannelKernel x y) * s.indicator 1 (x, y) :=
    ((measurable_const.mul
      (continuous_gaussianChannelKernel_right x).measurable).ennreal_ofReal).mul
      (hs_ind.comp (measurable_const.prodMk measurable_id))
  simp_rw [Pi.mul_apply]
  rw [hshift, ← lintegral_const_mul _ hmul_m]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (IsPriorDensity.nonneg x)]
  by_cases hy : (x, y) ∈ s
  · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one, ρ]
    congr 1; ring
  · simp only [Set.indicator_of_notMem hy, mul_zero]

/-- Product-space integrability on `ℝ × ℝ` induced from `Integrable (fun ω ↦ H (X ω) (X ω + Z ω)) P`
in the additive standard Gaussian observation model `Y = X + Z`. -/
theorem integrable_prod_mul_gaussianChannelKernel {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1)
    {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H))
    (hH_int : Integrable (fun ω ↦ H (X ω) (X ω + Z ω)) P) :
    Integrable (fun p : ℝ × ℝ ↦ H p.1 p.2 * (f p.1 * gaussianChannelKernel p.1 p.2))
      (volume.prod volume) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hΦ : AEMeasurable (fun ω ↦ (X ω, X ω + Z ω)) P := (hXm.prodMk (hXm.add hZm)).aemeasurable
  have hint_map : Integrable (Function.uncurry H) (Measure.map (fun ω ↦ (X ω, X ω + Z ω)) P) :=
    (integrable_map_measure hH.aestronglyMeasurable hΦ).mpr hH_int
  rw [map_mk_add_gaussian_eq_withDensity hXm hZm hXZ hX_law hZ_law,
    integrable_withDensity_iff (measurable_jointDensity f)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_map
  refine (hint_map.const_mul c⁻¹).congr (Eventually.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (f p.1 * gaussianChannelKernel p.1 p.2) :=
    mul_nonneg hc_pos.le (mul_nonneg (IsPriorDensity.nonneg p.1) (gaussianChannelKernel_nonneg _ _))
  dsimp only [Function.uncurry]
  rw [ENNReal.toReal_ofReal hnn]
  dsimp only [c]; field_simp [hc_pos.ne']

/-- **Bayes disintegration bridge**: in the additive standard Gaussian observation model
`Y = X + Z` with `X ~ f dx`, `Z ~ N(0, 1)`, and `X ⟂ Z`, any measurable integrable function
`H (X ω) (X ω + Z ω)` satisfies
`∫ ω, H (X ω) (X ω + Z ω) ∂P = (√(2π))⁻¹ * ∫ y, ∫ x, H x y * (f x * gaussianChannelKernel x y)`. -/
theorem integral_comp_add_gaussian_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1)
    {H : ℝ → ℝ → ℝ} (hH : Measurable (Function.uncurry H))
    (hH_int : Integrable (fun ω ↦ H (X ω) (X ω + Z ω)) P) :
    ∫ ω, H (X ω) (X ω + Z ω) ∂P =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ y : ℝ, ∫ x : ℝ, H x y * (f x * gaussianChannelKernel x y) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let ρ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (c * (f p.1 * gaussianChannelKernel p.1 p.2))
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hint_prod := integrable_prod_mul_gaussianChannelKernel hXm hZm hXZ hX_law hZ_law hH hH_int
  have hmap : ∫ ω, H (X ω) (X ω + Z ω) ∂P =
      ∫ p : ℝ × ℝ, Function.uncurry H p ∂Measure.map (fun ω ↦ (X ω, X ω + Z ω)) P :=
    (integral_map (hXm.prodMk (hXm.add hZm)).aemeasurable hH.aestronglyMeasurable).symm
  rw [hmap, map_mk_add_gaussian_eq_withDensity hXm hZm hXZ hX_law hZ_law,
    integral_withDensity_eq_integral_toReal_smul (measurable_jointDensity f)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun p : ℝ × ℝ ↦ (ρ p).toReal • Function.uncurry H p) =
      fun p : ℝ × ℝ ↦ c * (H p.1 p.2 * (f p.1 * gaussianChannelKernel p.1 p.2)) := by
    ext p
    have hnn : 0 ≤ c * (f p.1 * gaussianChannelKernel p.1 p.2) :=
      mul_nonneg hc_nn (mul_nonneg (IsPriorDensity.nonneg p.1) (gaussianChannelKernel_nonneg _ _))
    dsimp only [ρ, Function.uncurry]
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
    ring
  rw [show (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (c * (f p.1 * gaussianChannelKernel p.1 p.2))).toReal •
      Function.uncurry H p) = fun p : ℝ × ℝ ↦ (ρ p).toReal • Function.uncurry H p from rfl,
    hcongr, integral_const_mul, integral_prod_symm _ hint_prod]

/-- Marginal Lebesgue density of `Y = X + Z` under `X ~ f dx` and `Z ~ N(0, 1)` independent:
`Measure.map (fun ω ↦ X ω + Z ω) P =
  volume.withDensity (fun y ↦ ENNReal.ofReal ((√(2π))⁻¹ * posteriorNorm f y))`. -/
theorem map_add_gaussian_eq_withDensity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1) :
    Measure.map (fun ω ↦ X ω + Z ω) P =
      volume.withDensity (fun y ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * posteriorNorm f y)) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let ν : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (c * posteriorNorm f y)
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hν_m : Measurable ν :=
    (measurable_const.mul continuous_posteriorNorm.measurable).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  have hs_ind : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  have hs_snd : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) p.2 :=
    hs_ind.comp measurable_snd
  have hYm : Measurable (fun ω ↦ X ω + Z ω) := hXm.add hZm
  have hXYm : Measurable (fun ω ↦ (X ω, X ω + Z ω)) := hXm.prodMk hYm
  have hmap_eq : ∫⁻ y : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) y ∂Measure.map (fun ω ↦ X ω + Z ω) P =
      ∫⁻ p : ℝ × ℝ, s.indicator (1 : ℝ → ℝ≥0∞) p.2 ∂Measure.map
        (fun ω ↦ (X ω, X ω + Z ω)) P := by
    rw [lintegral_map hs_ind hYm, lintegral_map hs_snd hXYm]
  rw [← lintegral_indicator_one hs, hmap_eq,
    map_mk_add_gaussian_eq_withDensity hXm hZm hXZ hX_law hZ_law,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_jointDensity f) hs_snd,
    lintegral_prod_symm _ ((measurable_jointDensity f).mul hs_snd).aemeasurable,
    withDensity_apply ν hs, ← lintegral_indicator hs]
  congr 1; ext y
  by_cases hy : y ∈ s
  · simp only [Pi.mul_apply, Set.indicator_of_mem hy, Pi.one_apply, mul_one, ν]
    have hker_m : Measurable fun x : ℝ ↦ ENNReal.ofReal (f x * gaussianChannelKernel x y) :=
      (IsPriorDensity.measurable.mul (measurable_gaussianChannelKernel_left y)).ennreal_ofReal
    have hmul : (fun x : ℝ ↦ ENNReal.ofReal (c * (f x * gaussianChannelKernel x y))) =
        fun x : ℝ ↦ ENNReal.ofReal c * ENNReal.ofReal (f x * gaussianChannelKernel x y) := by
      ext x; exact ENNReal.ofReal_mul hc_nn
    rw [hmul, lintegral_const_mul _ hker_m,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_mul_gaussianChannelKernel y)
        (Eventually.of_forall fun x ↦
          mul_nonneg (IsPriorDensity.nonneg x) (gaussianChannelKernel_nonneg x y)),
      ← ENNReal.ofReal_mul hc_nn, posteriorNorm_apply]
  · simp only [Pi.mul_apply, Set.indicator_of_notMem hy, mul_zero, lintegral_zero]

/-- Conditional expectation of `X` given `Y = X + Z` equals `posteriorMean f (X + Z)` a.e. -/
theorem condExpGiven_add_gaussian_eq_posteriorMean_ae {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXint : Integrable X P) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1) :
    condExpGiven (fun ω ↦ X ω + Z ω) X P =ᵐ[P] fun ω ↦ posteriorMean f (X ω + Z ω) := by
  let Y : Ω → ℝ := fun ω ↦ X ω + Z ω
  have hY : Measurable Y := hXm.add hZm
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * (f p.1 * gaussianChannelKernel p.1 p.2))
      (volume.prod volume) :=
    integrable_prod_mul_gaussianChannelKernel hXm hZm hXZ hX_law hZ_law
      (H := fun x _ ↦ x) measurable_fst hXint
  have hint_y : Integrable (fun y : ℝ ↦ ∫ x : ℝ, x * (f x * gaussianChannelKernel x y)) volume :=
    hint_prod.integral_prod_right
  have hint_post_vol : Integrable
      (fun y : ℝ ↦ posteriorMean f y * (c * posteriorNorm f y)) volume := by
    refine (hint_y.const_mul c).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← posteriorMean_mul_posteriorNorm y]; ring
  have hint_post_map : Integrable (posteriorMean f) (Measure.map Y P) := by
    rw [map_add_gaussian_eq_withDensity hXm hZm hXZ hX_law hZ_law,
      integrable_withDensity_iff
        (show Measurable fun y : ℝ ↦
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * posteriorNorm f y) from
            (measurable_const.mul continuous_posteriorNorm.measurable).ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_post_vol.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg hc_nn (posteriorNorm_pos (f := f) y).le)]
  have hint_post : Integrable (fun ω ↦ posteriorMean f (Y ω)) P :=
    (integrable_map_measure measurable_posteriorMean.aestronglyMeasurable hY.aemeasurable).mp
      hint_post_map
  rw [condExpGiven_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hXint
    (fun s _ _ ↦ hint_post.integrableOn) (fun s hs _ ↦ ?_)
    (measurable_posteriorMean.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
    ).symm
  obtain ⟨B, hBm, rfl⟩ := hs
  have hH1_m : Measurable
      (Function.uncurry fun (_ : ℝ) (y : ℝ) ↦ B.indicator (posteriorMean f) y) :=
    (measurable_posteriorMean.indicator hBm).comp measurable_snd
  have hH1_int : Integrable (fun ω ↦ B.indicator (posteriorMean f) (Y ω)) P :=
    (hint_post.indicator (hY hBm)).congr (Eventually.of_forall fun ω ↦ by
      by_cases hω : Y ω ∈ B <;> simp [hω])
  have hH2_m : Measurable (Function.uncurry fun (x y : ℝ) ↦ B.indicator (fun _ ↦ x) y) := by
    change Measurable (Set.indicator (Prod.snd ⁻¹' B) fun p : ℝ × ℝ ↦ p.1)
    exact measurable_fst.indicator (measurable_snd hBm)
  have hH2_int : Integrable (fun ω ↦ B.indicator (fun _ ↦ X ω) (Y ω)) P :=
    (hXint.indicator (hY hBm)).congr (Eventually.of_forall fun ω ↦ by
      by_cases hω : Y ω ∈ B <;> simp [hω])
  have hLHS : ∫ ω in Y ⁻¹' B, posteriorMean f (Y ω) ∂P =
      c * ∫ y : ℝ, ∫ x : ℝ,
        B.indicator (posteriorMean f) y * (f x * gaussianChannelKernel x y) := by
    rw [← integral_indicator (hY hBm),
      show (Y ⁻¹' B).indicator (fun ω ↦ posteriorMean f (Y ω)) =
        fun ω ↦ B.indicator (posteriorMean f) (Y ω) from
          funext fun ω ↦ by by_cases hω : Y ω ∈ B <;> simp [hω]]
    exact integral_comp_add_gaussian_eq hXm hZm hXZ hX_law hZ_law hH1_m hH1_int
  have hRHS : ∫ ω in Y ⁻¹' B, X ω ∂P =
      c * ∫ y : ℝ, ∫ x : ℝ, B.indicator (fun _ ↦ x) y * (f x * gaussianChannelKernel x y) := by
    rw [← integral_indicator (hY hBm),
      show (Y ⁻¹' B).indicator X = fun ω ↦ B.indicator (fun _ ↦ X ω) (Y ω) from
        funext fun ω ↦ by by_cases hω : Y ω ∈ B <;> simp [hω]]
    exact integral_comp_add_gaussian_eq hXm hZm hXZ hX_law hZ_law hH2_m hH2_int
  rw [hLHS, hRHS]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ B
  · simp only [Set.indicator_of_mem hy, integral_const_mul]
    rw [← posteriorNorm_apply, posteriorMean_mul_posteriorNorm y]
  · simp only [Set.indicator_of_notMem hy, zero_mul, integral_zero]

/-- **Eq. (4) Probability-Space Identity**: `E[1_{X ≤ x} | Y] = condCdf f Y x` a.e. in the
additive standard Gaussian observation model `Y = X + Z`. -/
theorem condExpGiven_indicator_add_gaussian_eq_condCdf_ae {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1) (x : ℝ) :
    condExpGiven (fun ω ↦ X ω + Z ω) (fun ω ↦ if X ω ≤ x then (1 : ℝ) else 0) P =ᵐ[P]
      fun ω ↦ condCdf f (X ω + Z ω) x := by
  let Y : Ω → ℝ := fun ω ↦ X ω + Z ω
  have hY : Measurable Y := hXm.add hZm
  let ind : ℝ → ℝ := fun u ↦ if u ≤ x then (1 : ℝ) else 0
  have hind_m : Measurable ind := measurable_const.indicator measurableSet_Iic
  have hind_int : Integrable (fun ω ↦ ind (X ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hind_m.comp hXm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp [ind]; split_ifs <;> simp)
  have hcdf_m : Measurable (fun y : ℝ ↦ condCdf f y x) := (continuous_condCdf_left x).measurable
  have hcdf_int : Integrable (fun ω ↦ condCdf f (Y ω) x) P :=
    (integrable_const (1 : ℝ)).mono' (hcdf_m.comp hY).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (condCdf_nonneg (Y ω) x)]
        exact condCdf_le_one (Y ω) x)
  rw [condExpGiven_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hind_int
    (fun s _ _ ↦ hcdf_int.integrableOn) (fun s hs _ ↦ ?_)
    (hcdf_m.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨B, hBm, rfl⟩ := hs
  have hH1_m : Measurable (Function.uncurry fun (_ : ℝ) (y : ℝ) ↦
      B.indicator (fun y' ↦ condCdf f y' x) y) :=
    (hcdf_m.indicator hBm).comp measurable_snd
  have hH1_int : Integrable (fun ω ↦ B.indicator (fun y' ↦ condCdf f y' x) (Y ω)) P :=
    (hcdf_int.indicator (hY hBm)).congr (Eventually.of_forall fun ω ↦ by
      by_cases hω : Y ω ∈ B <;> simp [hω])
  have hH2_m : Measurable (Function.uncurry fun (u y : ℝ) ↦ B.indicator (fun _ ↦ ind u) y) := by
    change Measurable (Set.indicator (Prod.snd ⁻¹' B) fun p : ℝ × ℝ ↦ ind p.1)
    exact (hind_m.comp measurable_fst).indicator (measurable_snd hBm)
  have hH2_int : Integrable (fun ω ↦ B.indicator (fun _ ↦ ind (X ω)) (Y ω)) P :=
    (hind_int.indicator (hY hBm)).congr (Eventually.of_forall fun ω ↦ by
      by_cases hω : Y ω ∈ B <;> simp [hω])
  have hLHS : ∫ ω in Y ⁻¹' B, condCdf f (Y ω) x ∂P =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y : ℝ, ∫ u : ℝ,
        B.indicator (fun y' ↦ condCdf f y' x) y * (f u * gaussianChannelKernel u y) := by
    rw [← integral_indicator (hY hBm),
      show (Y ⁻¹' B).indicator (fun ω ↦ condCdf f (Y ω) x) =
        fun ω ↦ B.indicator (fun y' ↦ condCdf f y' x) (Y ω) from
          funext fun ω ↦ by by_cases hω : Y ω ∈ B <;> simp [hω]]
    exact integral_comp_add_gaussian_eq hXm hZm hXZ hX_law hZ_law hH1_m hH1_int
  have hRHS : ∫ ω in Y ⁻¹' B, ind (X ω) ∂P =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y : ℝ, ∫ u : ℝ,
        B.indicator (fun _ ↦ ind u) y * (f u * gaussianChannelKernel u y) := by
    rw [← integral_indicator (hY hBm),
      show (Y ⁻¹' B).indicator (fun ω ↦ ind (X ω)) =
        fun ω ↦ B.indicator (fun _ ↦ ind (X ω)) (Y ω) from
          funext fun ω ↦ by by_cases hω : Y ω ∈ B <;> simp [hω]]
    exact integral_comp_add_gaussian_eq hXm hZm hXZ hX_law hZ_law hH2_m hH2_int
  rw [hLHS, hRHS]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ B
  · simp only [Set.indicator_of_mem hy, integral_const_mul, ← posteriorNorm_apply]
    have hne : posteriorNorm f y ≠ 0 := (posteriorNorm_pos (f := f) y).ne'
    have hind_eq : (fun u : ℝ ↦ ind u * (f u * gaussianChannelKernel u y)) =
        (Set.Iic x).indicator (fun u ↦ f u * gaussianChannelKernel u y) := by
      ext u; dsimp [ind]; by_cases hu : u ≤ x <;> simp [hu]
    rw [hind_eq, integral_indicator measurableSet_Iic, condCdf_apply]
    simp only [posteriorDensity_apply, integral_div]
    rw [div_mul_cancel₀ _ hne]
  · simp only [Set.indicator_of_notMem hy, zero_mul, integral_zero]

/-- **Proposition 1 ($L^1$ Case, Probability-Space Form, Eq. (7))**:
in the additive standard Gaussian observation model `Y = X + Z` (`X ~ f dx`, `Z ~ N(0, 1)`,
`X ⟂ Z`), for every measurable `g : ℝ → ℝ` with `g (X + Z) ∈ L¹(P)`,
`∫ ω, sign(X ω - condMedian f (X ω + Z ω)) * g (X ω + Z ω) ∂P = 0`. -/
theorem integral_sign_sub_condMedian_mul_comp_eq_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} [IsPriorDensity f] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hXZ : IndepFun X Z P)
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hZ_law : Measure.map Z P = gaussianReal 0 1)
    {g : ℝ → ℝ} (hg : Measurable g) (hgY : Integrable (fun ω ↦ g (X ω + Z ω)) P) :
    ∫ ω, Real.sign (X ω - condMedian f (X ω + Z ω)) * g (X ω + Z ω) ∂P = 0 := by
  let H : ℝ → ℝ → ℝ := fun x y ↦ Real.sign (x - condMedian f y) * g y
  have hHm : Measurable (Function.uncurry H) :=
    (TauCeti.measurable_real_sign.comp
      (measurable_fst.sub (measurable_condMedian.comp measurable_snd))).mul
      (hg.comp measurable_snd)
  have hHint : Integrable (fun ω ↦ H (X ω) (X ω + Z ω)) P := by
    refine hgY.mono
      ((TauCeti.measurable_real_sign.comp
        (hXm.sub (measurable_condMedian.comp (hXm.add hZm)))).mul
        (hg.comp (hXm.add hZm))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [H]; simp only [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rcases Real.sign_apply_eq (X ω - condMedian f (X ω + Z ω)) with h | h | h <;>
      rw [h] <;> norm_num
  rw [show (fun ω ↦ Real.sign (X ω - condMedian f (X ω + Z ω)) * g (X ω + Z ω)) =
      fun ω ↦ H (X ω) (X ω + Z ω) from rfl,
    integral_comp_add_gaussian_eq hXm hZm hXZ hX_law hZ_law hHm hHint]
  have hzero : ∀ y : ℝ, ∫ x : ℝ, H x y * (f x * gaussianChannelKernel x y) = 0 := fun y ↦ by
    have hrew : (fun x : ℝ ↦ H x y * (f x * gaussianChannelKernel x y)) =
        fun x : ℝ ↦ g y * (f x * Real.sign (x - condMedian f y) * Real.exp (-(x - y) ^ 2 / 2)) := by
      ext x; dsimp [H]; simp only [gaussianChannelKernel_apply]; ring
    rw [hrew, integral_const_mul, integral_mul_sign_sub_condMedian_exp_eq_zero, mul_zero]
  simp_rw [hzero, integral_zero, mul_zero]

/-! ### 3. Section 2.2, Proposition 3: Vanishing of $T_a[f]$ vs. Linear Median (Eqs. (12)–(13)) -/

/-- Pointwise vanishing `opT a f y = 0` holds iff `condCdf f y (a * y) = 1 / 2`. -/
theorem opT_eq_zero_iff_condCdf_eq_half {f : ℝ → ℝ} [IsPriorDensity f] (a y : ℝ) :
    opT a f y = 0 ↔ condCdf f y (a * y) = 1 / 2 := by
  rw [opT_eq_posteriorNorm_mul_one_sub_two_condCdf, mul_eq_zero,
    or_iff_right (posteriorNorm_pos (f := f) y).ne']
  constructor <;> intro h <;> linarith

/-- **Proposition 3 (Pointwise, a.e. positive prior)**:
`opT a f y = 0 ↔ condMedian f y = a * y`. -/
theorem opT_eq_zero_iff_condMedian_eq_of_ae_pos {f : ℝ → ℝ} [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (a y : ℝ) : opT a f y = 0 ↔ condMedian f y = a * y := by
  rw [opT_eq_zero_iff_condCdf_eq_half, condCdf_eq_half_iff_condMedian_eq_of_ae_pos hf_pos]

/-- **Proposition 3 (Pointwise, strictly positive prior)**:
`opT a f y = 0 ↔ condMedian f y = a * y`. -/
theorem opT_eq_zero_iff_condMedian_eq {f : ℝ → ℝ} [IsPriorDensity f]
    (hf_pos : ∀ x : ℝ, 0 < f x) (a y : ℝ) : opT a f y = 0 ↔ condMedian f y = a * y :=
  opT_eq_zero_iff_condMedian_eq_of_ae_pos (Eventually.of_forall hf_pos) a y

private lemma condMedian_eq_of_condCdf_eq_half_dense {f : ℝ → ℝ} [IsPriorDensity f] {a : ℝ}
    (S : Set ℝ) (hS_mem : ∀ y ∈ S, condCdf f y (a * y) = 1 / 2)
    (hS_dense : ∀ u v : ℝ, u < v → ∃ y ∈ S, u < y ∧ y < v)
    {y₀ : ℝ} (hy₀ : y₀ ∈ S) : condMedian f y₀ = a * y₀ := by
  have hcdf₀ : condCdf f y₀ (a * y₀) = 1 / 2 := hS_mem y₀ hy₀
  have hle : condMedian f y₀ ≤ a * y₀ := (condMedian_le_iff y₀ (a * y₀)).mpr hcdf₀.symm.le
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  rcases le_or_gt a 0 with ha | ha
  · obtain ⟨y₂, hy₂, hy₀_lt, _⟩ := hS_dense y₀ (y₀ + 1) (lt_add_one y₀)
    have ha_le : a * y₂ ≤ a * y₀ := mul_le_mul_of_nonpos_left hy₀_lt.le ha
    have h1 : (1 / 2 : ℝ) ≤ condCdf f y₂ (a * y₀) :=
      (hS_mem y₂ hy₂).symm.trans_le (monotone_condCdf y₂ ha_le)
    have h2 : condCdf f y₂ (a * y₀) < condCdf f y₀ (a * y₀) :=
      strictAnti_condCdf_of_mem_Ioo hy₀_lt (by rw [hcdf₀]; exact ⟨by norm_num, by norm_num⟩)
    linarith
  · obtain ⟨y₁, hy₁, hmlt, hy₁_lt⟩ :=
      hS_dense (condMedian f y₀ / a) y₀ ((div_lt_iff₀ ha).mpr (mul_comm a y₀ ▸ hlt))
    have h1 : condMedian f y₀ < a * y₁ := mul_comm y₁ a ▸ (div_lt_iff₀ ha).mp hmlt
    have h2 : a * y₁ < a * y₀ := mul_lt_mul_of_pos_left hy₁_lt ha
    have hcdf_eq : condCdf f y₀ (a * y₁) = 1 / 2 := le_antisymm
      ((monotone_condCdf y₀ h2.le).trans_eq hcdf₀)
      ((condCdf_condMedian y₀).symm.trans_le (monotone_condCdf y₀ h1.le))
    have hlt_y : condCdf f y₀ (a * y₁) < condCdf f y₁ (a * y₁) :=
      strictAnti_condCdf_of_mem_Ioo hy₁_lt
        (by rw [hS_mem y₁ hy₁]; exact ⟨by norm_num, by norm_num⟩)
    linarith [hS_mem y₁ hy₁]

/-- **Proposition 3 (Everywhere form, Eqs. (12)–(13))**:
for every prior density `f` and `a : ℝ`, `(∀ y, opT a f y = 0) ↔ (∀ y, condMedian f y = a * y)`. -/
theorem forall_opT_eq_zero_iff_forall_condMedian_eq {f : ℝ → ℝ} [IsPriorDensity f] (a : ℝ) :
    (∀ y : ℝ, opT a f y = 0) ↔ (∀ y : ℝ, condMedian f y = a * y) := by
  refine ⟨fun hop y ↦ ?_, fun hmed y ↦ ?_⟩
  · refine condMedian_eq_of_condCdf_eq_half_dense Set.univ
      (fun w _ ↦ (opT_eq_zero_iff_condCdf_eq_half a w).mp (hop w))
      (fun u v huv ↦ ⟨(u + v) / 2, Set.mem_univ _, by linarith, by linarith⟩) (Set.mem_univ y)
  · rw [opT_eq_zero_iff_condCdf_eq_half, ← hmed y, condCdf_condMedian]

/-- **Proposition 3 (Everywhere form, a.e.-positive variant)**:
`(∀ y, opT a f y = 0) ↔ (∀ y, condMedian f y = a * y)`. -/
theorem forall_opT_eq_zero_iff_forall_condMedian_eq_of_ae_pos {f : ℝ → ℝ} [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (a : ℝ) :
    (∀ y : ℝ, opT a f y = 0) ↔ (∀ y : ℝ, condMedian f y = a * y) :=
  forall_congr' fun y ↦ opT_eq_zero_iff_condMedian_eq_of_ae_pos hf_pos a y

/-- **Proposition 3 (A.e. form, Eqs. (12)–(13))**:
for every prior density `f` and `a : ℝ`,
`(∀ᵐ y ∂volume, opT a f y = 0) ↔ (∀ᵐ y ∂volume, condMedian f y = a * y)`. -/
theorem ae_opT_eq_zero_iff_ae_condMedian_eq {f : ℝ → ℝ} [IsPriorDensity f] (a : ℝ) :
    (∀ᵐ y ∂volume, opT a f y = 0) ↔ (∀ᵐ y ∂volume, condMedian f y = a * y) := by
  refine ⟨fun hop ↦ ?_, fun hmed ↦ hmed.mono fun y hy ↦ by
    rw [opT_eq_zero_iff_condCdf_eq_half, ← hy, condCdf_condMedian]⟩
  let S : Set ℝ := {y : ℝ | condCdf f y (a * y) = 1 / 2}
  have hS_ae : ∀ᵐ y ∂volume, y ∈ S :=
    hop.mono fun y hy ↦ (opT_eq_zero_iff_condCdf_eq_half a y).mp hy
  have hS_dense : ∀ u v : ℝ, u < v → ∃ y ∈ S, u < y ∧ y < v := fun u v huv ↦ by
    have hvol : volume (Set.Ioo u v) ≠ 0 := by
      rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hcompl : volume (Sᶜ) = 0 := ae_iff.mp hS_ae
    by_contra hnone
    push Not at hnone
    have hsub : Set.Ioo u v ⊆ Sᶜ := fun y hy hyS ↦
      absurd (hnone y hyS hy.1) (not_le_of_gt hy.2)
    exact hvol (measure_mono_null hsub hcompl)
  exact hS_ae.mono fun y hy ↦
    condMedian_eq_of_condCdf_eq_half_dense S (fun _ hw ↦ hw) hS_dense hy

/-- **Proposition 3 (A.e. form, a.e.-positive variant)**:
`(∀ᵐ y ∂volume, opT a f y = 0) ↔ (∀ᵐ y ∂volume, condMedian f y = a * y)`. -/
theorem ae_opT_eq_zero_iff_ae_condMedian_eq_of_ae_pos {f : ℝ → ℝ} [IsPriorDensity f]
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (a : ℝ) :
    (∀ᵐ y ∂volume, opT a f y = 0) ↔ (∀ᵐ y ∂volume, condMedian f y = a * y) := by
  simp_rw [opT_eq_zero_iff_condMedian_eq_of_ae_pos hf_pos]

/-! ### 4. Section 2.4, Proposition 4: Adjoint Operator Duality (Eq. (18)) -/

/-- **Proposition 4 (Eq. (18))**: for `a > 0`, `opTStar a f x = -opT (1 / a) f x`. -/
theorem opTStar_eq_neg_opT_inv {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (x : ℝ) :
    opTStar a f x = -opT (1 / a) f x := by
  rw [opTStar_apply, opT_apply, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have harg : x - a * y = -(a * (y - (1 / a) * x)) := by field_simp [ha.ne']; ring
  have hsign : Real.sign (x - a * y) = -Real.sign (y - (1 / a) * x) := by
    rw [harg, Real.sign_neg]
    rcases lt_trichotomy (y - (1 / a) * x) 0 with h | h | h
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha h), Real.sign_of_neg h]
    · rw [h, mul_zero, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos ha h), Real.sign_of_pos h]
  have hexp : -(y - x) ^ 2 / 2 = -(y - x) ^ 2 / 2 := rfl
  dsimp only; rw [hsign, hexp]; ring

end Papers.arxiv_2511_16864
