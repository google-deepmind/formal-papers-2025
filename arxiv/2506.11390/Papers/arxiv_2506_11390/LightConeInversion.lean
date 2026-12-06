module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11390.LightConeOperator

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier–Bessel Convolution Inversion to the Light-Cone Operator

This module formalizes the plane-wave eigenfunction identities and the full Fourier-convolution
to backwards-light-cone inversion theorem from Section 3.2 and Section 4.4 of Fadil Santosa and
Tong Shi, *Analysis and Simulation of Plasmons in Graphene with Time- and Space-dependent Drude
Weight*, `arXiv:2506.11390v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_11390.causalConv_besselKernelK1_eq_integral_besselJRadial_mul_primitive`:
  causal integration by parts relating `k₁ *_t H` to `k₁' * ∫ H`.
* `Papers.arxiv_2506_11390.neg_inv_pi_mul_lightConeOp_planeWave`,
  `Papers.arxiv_2506_11390.neg_inv_pi_mul_lightConeOpReal_travelingCos`: exact plane-wave and
  real traveling-cosine eigenfunction identities.
* `Papers.arxiv_2506_11390.invSpaceFourier_causalConv_besselKernelK1_eq`: full space-time
  Fourier inversion theorem `invSpaceFourier (k₁ *_t spaceFourier j) = -(1 / π) * Φ[v]`.

## Source correspondence

* `paper2.tex`, Section 3.2 (`\label{Finv layer 1}`, Remark 3.2, lines 512–617):
  `causalConv_besselKernelK1_eq_integral_besselJRadial_mul_primitive`,
  `neg_inv_pi_mul_lightConeOp_planeWave`, `invSpaceFourier_causalConv_besselKernelK1_eq`.
* `paper2.tex`, Section 4.4 (lines 760–774):
  `neg_inv_pi_mul_lightConeOpReal_travelingCos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff FourierTransform Interval RealInnerProductSpace

namespace Papers.arxiv_2506_11390

/-- Second spatial derivative of a plane-wave mode `x' ↦ exp (i ξ x') * A`. -/
private lemma spatial_deriv2_cexp_mul (ξ : ℝ) (A : ℂ) (y : ℝ) :
    deriv (fun u : ℝ ↦ deriv (fun z : ℝ ↦ Complex.exp (Complex.I * ξ * z) * A) u) y =
      -((ξ : ℂ) ^ 2) * Complex.exp (Complex.I * ξ * y) * A := by
  have hd1 : ∀ u : ℝ, deriv (fun z : ℝ ↦ Complex.exp (Complex.I * ξ * z) * A) u =
      (Complex.I * ξ) * Complex.exp (Complex.I * ξ * u) * A := fun u ↦ by
    have hinner : HasDerivAt (fun z : ℝ ↦ Complex.I * (ξ : ℂ) * z) (Complex.I * ξ) u := by
      simpa using (hasDerivAt_id' u).ofReal_comp.const_mul (Complex.I * ξ)
    exact ((hinner.cexp.mul_const A).congr_deriv (by ring)).deriv
  simp_rw [hd1]
  have hd2 : HasDerivAt
      (fun u : ℝ ↦ (Complex.I * ξ) * Complex.exp (Complex.I * ξ * u) * A)
      (-((ξ : ℂ) ^ 2) * Complex.exp (Complex.I * ξ * y) * A) y := by
    have hinner : HasDerivAt (fun z : ℝ ↦ Complex.I * (ξ : ℂ) * z) (Complex.I * ξ) y := by
      simpa using (hasDerivAt_id' y).ofReal_comp.const_mul (Complex.I * ξ)
    refine ((hinner.cexp.const_mul (Complex.I * ξ)).mul_const A).congr_deriv ?_
    linear_combination ((ξ : ℂ) ^ 2 * Complex.exp (Complex.I * ξ * y) * A) * Complex.I_sq
  exact hd2.deriv

/-- Causal integration-by-parts identity between `besselKernelK1` convolution and temporal
primitive weighting: for continuous `H : ℝ → ℂ`,
`causalConv (k₁(c, ξ, ·)) H t = ∫ t' in 0..t, k₁'(c, ξ, t') * (∫ τ' in 0..(t - t'), H τ')`. -/
theorem causalConv_besselKernelK1_eq_integral_besselJRadial_mul_primitive
    (c ξ t : ℝ) {H : ℝ → ℂ} (hH : Continuous H) :
    causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) H t =
      ∫ t' in (0 : ℝ)..t,
        (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
          ∫ τ' in (0 : ℝ)..(t - t'), H τ' := by
  let u : ℝ → ℂ := fun τ ↦ (besselKernelK1 c ξ τ : ℂ)
  let u' : ℝ → ℂ := fun τ ↦ (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * τ) : ℝ) : ℂ)
  let v : ℝ → ℂ := fun τ ↦ -∫ τ' in (0 : ℝ)..(t - τ), H τ'
  let v' : ℝ → ℂ := fun τ ↦ H (t - τ)
  have hu : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt u (u' τ) τ := fun τ _ ↦
    (hasDerivAt_besselKernelK1 c ξ τ).ofReal_comp
  have hv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt v (v' τ) τ := fun τ _ ↦ by
    have hd_prim : HasDerivAt (fun s : ℝ ↦ ∫ τ' in (0 : ℝ)..s, H τ') (H (t - τ)) (t - τ) :=
      intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 (t - τ))
        (hH.stronglyMeasurableAtFilter volume (𝓝 (t - τ))) hH.continuousAt
    have hd_sub : HasDerivAt (fun u_τ : ℝ ↦ t - u_τ) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t
    have hd_comp : HasDerivAt (fun u_τ : ℝ ↦ ∫ τ' in (0 : ℝ)..(t - u_τ), H τ') (-H (t - τ)) τ :=
      (hd_prim.scomp τ hd_sub).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv (by simp)
    exact hd_comp.neg.congr_deriv (neg_neg _)
  have hu'_int : IntervalIntegrable u' volume 0 t :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul ((Real.contDiff_besselJRadial 1).continuous.comp
        (by fun_prop)))).intervalIntegrable 0 t
  have hv'_int : IntervalIntegrable v' volume 0 t :=
    (hH.comp (by fun_prop)).intervalIntegrable 0 t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hu0 : u 0 = 0 := by simp [u]
  have hvt : v t = 0 := by simp [v]
  rw [hvt, hu0, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  rw [causalConv_def]
  change ∫ τ in (0 : ℝ)..t, u τ * v' τ = _
  rw [hibp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t' _ ↦ ?_
  dsimp [u', v]; ring

/-- **Exact plane-wave eigenfunction identity** (Section 3.2 Remark 3.2 & Section 4.4):
for continuous `h : ℝ → ℂ`, `0 < c`, `ξ x : ℝ`, and `0 ≤ t`, letting
`j_mode x' t' := exp (i ξ x') * h t'`,
`-(1 / π) * lightConeOp c (timePrimitive j_mode) x t = causalConv (k₁(c, ξ, ·)) (j_mode x) t`. -/
theorem neg_inv_pi_mul_lightConeOp_planeWave {c : ℝ} (hc : 0 < c) {h : ℝ → ℂ}
    (hh : Continuous h) (ξ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -(1 / (Real.pi : ℂ)) * lightConeOp c
        (timePrimitive (fun x' t' ↦ Complex.exp (Complex.I * ξ * x') * h t')) x t =
      causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ))
        (fun τ ↦ Complex.exp (Complex.I * ξ * x) * h τ) t := by
  let j_mode : ℝ → ℝ → ℂ := fun x' t' ↦ Complex.exp (Complex.I * ξ * x') * h t'
  have hprim : ∀ y s, timePrimitive j_mode y s =
      Complex.exp (Complex.I * ξ * y) * ∫ τ' in (0 : ℝ)..s, h τ' := fun y s ↦ by
    simp [timePrimitive_def, j_mode, intervalIntegral.integral_const_mul]
  have hsec : ∀ y s, spatialSecondDeriv (timePrimitive j_mode) y s =
      -((ξ : ℂ) ^ 2) * Complex.exp (Complex.I * ξ * y) * ∫ τ' in (0 : ℝ)..s, h τ' := by
    intro y s
    simp_rw [spatialSecondDeriv_def, hprim]
    exact spatial_deriv2_cexp_mul ξ (∫ τ' in (0 : ℝ)..s, h τ') y
  rw [lightConeOp_def]
  have h_inner_ae : ∀ᵐ t' ∂volume, t' ∈ Ι (0 : ℝ) t →
      (1 / (t' : ℂ) ^ 2) *
        (∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv (timePrimitive j_mode) (x - x') (t - t')) =
      -(((Real.pi : ℂ) * (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ξ * x) * ∫ τ' in (0 : ℝ)..(t - t'), h τ')) := by
    filter_upwards with t' ht'_mem
    rw [uIoc_of_le ht] at ht'_mem
    have ht' : 0 < t' := ht'_mem.1
    have ht'_ne : (t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
    have hx_congr : ∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv (timePrimitive j_mode) (x - x') (t - t') =
        (-((ξ : ℂ) ^ 2) * Complex.exp (Complex.I * ξ * x) *
          (∫ τ' in (0 : ℝ)..(t - t'), h τ')) *
          ∫ x' in (-c * t')..(c * t'),
            (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * Complex.exp (-Complex.I * ξ * x') := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      rw [hsec (x - x') (t - t')]
      have hexp : Complex.exp (Complex.I * (ξ : ℂ) * ((x - x' : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ξ * x) * Complex.exp (-Complex.I * ξ * x') := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hx_congr, integral_sqrt_mul_cexp_eq_pi_mul_besselJRadial_one hc ht' ξ]
    push_cast; field_simp [ht'_ne]
  rw [intervalIntegral.integral_congr_ae h_inner_ae, intervalIntegral.integral_neg,
    causalConv_besselKernelK1_eq_integral_besselJRadial_mul_primitive c ξ t
      (hh.const_mul (Complex.exp (Complex.I * ξ * x)))]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpull : -(1 / (Real.pi : ℂ)) *
        -(∫ t' in (0 : ℝ)..t,
          ((Real.pi : ℂ) * (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ξ * x) * ∫ τ' in (0 : ℝ)..(t - t'), h τ')) =
      ∫ t' in (0 : ℝ)..t,
        (((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ξ * x) * ∫ τ' in (0 : ℝ)..(t - t'), h τ') := by
    rw [neg_mul_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t' _ ↦ ?_
    field_simp [hpi_ne]
  rw [hpull]
  refine intervalIntegral.integral_congr fun t' _ ↦ ?_
  simp [intervalIntegral.integral_const_mul]

/-- **Real traveling-cosine eigenfunction identity** (Section 4.4 convergence benchmark):
for `j_real x' t' := 2 * cos (ξ₀ * x' - ω₀ * t')`, `0 < c`, and `0 ≤ t`,
`-(1 / π) * lightConeOpReal c (timePrimitiveReal j_real) x t =
causalConvReal (besselKernelK1 c ξ₀) (j_real x) t`. -/
theorem neg_inv_pi_mul_lightConeOpReal_travelingCos {c : ℝ} (hc : 0 < c)
    (ξ₀ ω₀ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -(1 / Real.pi) * lightConeOpReal c
        (timePrimitiveReal (fun x' t' ↦ 2 * Real.cos (ξ₀ * x' - ω₀ * t'))) x t =
      causalConvReal (besselKernelK1 c ξ₀) (fun τ ↦ 2 * Real.cos (ξ₀ * x - ω₀ * τ)) t := by
  let j_real : ℝ → ℝ → ℝ := fun x' t' ↦ 2 * Real.cos (ξ₀ * x' - ω₀ * t')
  let h_mode : ℝ → ℂ := fun t' ↦ (2 : ℂ) * Complex.exp (-Complex.I * ω₀ * t')
  let j_mode : ℝ → ℝ → ℂ := fun x' t' ↦ Complex.exp (Complex.I * ξ₀ * x') * h_mode t'
  have hj_re : ∀ x' t', (j_mode x' t').re = j_real x' t' := fun x' t' ↦ by
    dsimp only [j_mode, h_mode, j_real]
    have hexp : Complex.exp (Complex.I * (ξ₀ : ℂ) * x') *
        ((2 : ℂ) * Complex.exp (-Complex.I * (ω₀ : ℂ) * t')) =
        (2 : ℂ) * Complex.exp (((ξ₀ * x' - ω₀ * t' : ℝ) : ℂ) * Complex.I) := by
      rw [mul_left_comm _ (2 : ℂ), ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hexp, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hmode := congrArg Complex.re
    (neg_inv_pi_mul_lightConeOp_planeWave hc (h := h_mode) (by fun_prop) ξ₀ x ht)
  have hre_prim : ∀ y s, (timePrimitive j_mode y s).re = timePrimitiveReal j_real y s := by
    intro y s
    rw [timePrimitive_def, timePrimitiveReal_def, ← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re
        ((by fun_prop : Continuous fun τ' : ℝ ↦ j_mode y τ').intervalIntegrable 0 s)]
    exact intervalIntegral.integral_congr fun τ' _ ↦ hj_re y τ'
  have hcont_jmode_prim : ∀ s, ContDiff ℝ 2 (fun z ↦ timePrimitive j_mode z s) := fun s ↦ by
    have heq : (fun z : ℝ ↦ timePrimitive j_mode z s) =
        fun z : ℝ ↦ Complex.exp (Complex.I * ξ₀ * (z : ℂ)) *
          ∫ τ' in (0 : ℝ)..s, h_mode τ' := by
      ext z; simp [timePrimitive_def, j_mode, intervalIntegral.integral_const_mul]
    rw [heq]
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul contDiff_const
  have hre_sec : ∀ y s,
      (spatialSecondDeriv (timePrimitive j_mode) y s).re =
        spatialSecondDerivReal (timePrimitiveReal j_real) y s := by
    intro y s
    have hc2 := hcont_jmode_prim s
    have hd1 : ∀ u : ℝ, deriv (fun z ↦ (timePrimitive j_mode z s).re) u =
        (deriv (fun z ↦ timePrimitive j_mode z s) u).re := fun u ↦ by
      have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
        ((hc2.differentiable (by norm_num) u).hasDerivAt)
      exact hd.deriv
    have hc1_deriv : Differentiable ℝ (fun u ↦ deriv (fun z ↦ timePrimitive j_mode z s) u) := by
      simpa using (hc2.iterate_deriv' 1 1).differentiable one_ne_zero
    have hd2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hc1_deriv y).hasDerivAt).deriv
    simp only [spatialSecondDerivReal_def, spatialSecondDeriv_def, ← hre_prim]
    simp_rw [hd1]
    exact hd2.symm
  have hlhs_re : (-(1 / (Real.pi : ℂ)) * lightConeOp c (timePrimitive j_mode) x t).re =
      -(1 / Real.pi) * lightConeOpReal c (timePrimitiveReal j_real) x t := by
    have hpre : -(1 / (Real.pi : ℂ)) = ((-(1 / Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hpre, Complex.re_ofReal_mul]
    congr 1
    rw [lightConeOp_def, lightConeOpReal_def]
    have hprim_eq : ∀ y s, spatialSecondDeriv (timePrimitive j_mode) y s =
        -((ξ₀ : ℂ) ^ 2) * Complex.exp (Complex.I * ξ₀ * y) * ∫ τ' in (0 : ℝ)..s, h_mode τ' := by
      intro y s
      have hp : ∀ z, timePrimitive j_mode z s =
          Complex.exp (Complex.I * ξ₀ * z) * ∫ τ' in (0 : ℝ)..s, h_mode τ' := fun z ↦ by
        simp [timePrimitive_def, j_mode, intervalIntegral.integral_const_mul]
      simp_rw [spatialSecondDeriv_def, hp]
      exact spatial_deriv2_cexp_mul ξ₀ (∫ τ' in (0 : ℝ)..s, h_mode τ') y
    have houter_int : IntervalIntegrable
        (fun t' : ℝ ↦ (1 / (t' : ℂ) ^ 2) *
          ∫ x' in (-c * t')..(c * t'),
            (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv (timePrimitive j_mode) (x - x') (t - t')) volume 0 t := by
      have hsmooth : IntervalIntegrable
          (fun t' : ℝ ↦ -(((Real.pi : ℂ) *
            (((c * ξ₀) ^ 2 * Real.besselJRadial 1 (c * ξ₀ * t') : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ξ₀ * x) * ∫ τ' in (0 : ℝ)..(t - t'), h_mode τ')))
          volume 0 t := by
        have hc_prim : Continuous (fun s : ℝ ↦ ∫ τ' in (0 : ℝ)..s, h_mode τ') :=
          intervalIntegral.continuous_primitive
            (fun a b ↦ (by fun_prop : Continuous h_mode).intervalIntegrable a b) 0
        exact (((continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_const.mul ((Real.contDiff_besselJRadial 1).continuous.comp
              (by fun_prop))))).mul
          (continuous_const.mul (hc_prim.comp (by fun_prop)))).neg).intervalIntegrable 0 t
      refine hsmooth.congr ?_
      intro t' ht'_mem
      dsimp only
      rw [uIoc_of_le ht] at ht'_mem
      have ht' : 0 < t' := ht'_mem.1
      have ht'_ne : (t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
      have hx_congr : ∫ x' in (-c * t')..(c * t'),
            (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv (timePrimitive j_mode) (x - x') (t - t') =
          (-((ξ₀ : ℂ) ^ 2) * Complex.exp (Complex.I * ξ₀ * x) *
            (∫ τ' in (0 : ℝ)..(t - t'), h_mode τ')) *
            ∫ x' in (-c * t')..(c * t'),
              (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * Complex.exp (-Complex.I * ξ₀ * x') := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x' _ ↦ ?_
        rw [hprim_eq (x - x') (t - t')]
        have hexp : Complex.exp (Complex.I * (ξ₀ : ℂ) * ((x - x' : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ξ₀ * x) * Complex.exp (-Complex.I * ξ₀ * x') := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hx_congr, integral_sqrt_mul_cexp_eq_pi_mul_besselJRadial_one hc ht' ξ₀]
      push_cast; field_simp [ht'_ne]
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re houter_int]
    refine intervalIntegral.integral_congr fun t' _ ↦ ?_
    dsimp only [RCLike.re_to_complex]
    have ht'_cast : (1 / (t' : ℂ) ^ 2) = (((1 / t' ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
    rw [ht'_cast, Complex.re_ofReal_mul]
    congr 1
    have hinner_int : IntervalIntegrable
        (fun x' : ℝ ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
          spatialSecondDeriv (timePrimitive j_mode) (x - x') (t - t'))
        volume (-c * t') (c * t') := by
      have hsec_cont : Continuous (fun x' : ℝ ↦
          spatialSecondDeriv (timePrimitive j_mode) (x - x') (t - t')) := by
        simp_rw [hprim_eq]; fun_prop
      exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        hsec_cont).intervalIntegrable _ _
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hinner_int]
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    dsimp only [RCLike.re_to_complex]
    rw [Complex.re_ofReal_mul, hre_sec]
  have hrhs_re : (causalConv (fun τ ↦ (besselKernelK1 c ξ₀ τ : ℂ))
      (fun τ ↦ j_mode x τ) t).re =
      causalConvReal (besselKernelK1 c ξ₀) (fun τ ↦ j_real x τ) t := by
    rw [causalConv_def, causalConvReal_def]
    have hint : IntervalIntegrable
        (fun τ : ℝ ↦ (besselKernelK1 c ξ₀ τ : ℂ) * j_mode x (t - τ)) volume 0 t :=
      ((Complex.continuous_ofReal.comp (continuous_besselKernelK1 c ξ₀)).mul
        (by fun_prop)).intervalIntegrable 0 t
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re hint]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [RCLike.re_to_complex]
    rw [Complex.re_ofReal_mul, hj_re]
  rwa [hlhs_re, hrhs_re] at hmode

private lemma spaceFourier_spatial_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hf_int : Integrable f) (hdf_int : Integrable (deriv f)) (ξ : ℝ) :
    (∫ x : ℝ, deriv f x * Complex.exp (-Complex.I * ξ * x)) =
      (Complex.I * ξ) * ∫ x : ℝ, f x * Complex.exp (-Complex.I * ξ * x) := by
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ξ * x)
  let u' : ℝ → ℂ := fun x ↦ (-Complex.I * ξ) * Complex.exp (-Complex.I * ξ * x)
  have hu : ∀ x ∈ tsupport f, HasDerivAt u (u' x) x := fun x _ ↦ by
    have hinner : HasDerivAt (fun z : ℝ ↦ -Complex.I * (ξ : ℂ) * z) (-Complex.I * ξ) x := by
      simpa using (hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I * ξ)
    exact (hinner.cexp).congr_deriv (by ring)
  have hv : ∀ x ∈ tsupport u, HasDerivAt f (deriv f x) x := fun x _ ↦
    (hf.differentiable one_ne_zero x).hasDerivAt
  have hexp_norm : ∀ x : ℝ, ‖u x‖ = 1 := fun x ↦ by
    dsimp [u]
    have harg : -Complex.I * (ξ : ℂ) * x = ((-ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have huv_int : Integrable (u * f) := by
    refine hf_int.norm.mono'
      (((by fun_prop : Continuous u).mul hf.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.mul_apply, hexp_norm]
  have huv'_int : Integrable (u * deriv f) := by
    refine hdf_int.norm.mono'
      (((by fun_prop : Continuous u).mul (hf.continuous_deriv le_rfl)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.mul_apply, hexp_norm]
  have hu'v_int : Integrable (u' * f) := by
    refine (hf_int.norm.const_mul |ξ|).mono'
      (((by fun_prop : Continuous u').mul hf.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp [Pi.mul_apply, u']
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show Complex.exp (-Complex.I * (ξ : ℂ) * x) = u x from rfl,
      hexp_norm, mul_one]
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    hu hv huv'_int hu'v_int huv_int
  have hlhs : ∫ x : ℝ, deriv f x * u x = ∫ x : ℝ, (u * deriv f) x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hrhs : -∫ x : ℝ, (u' * f) x = (Complex.I * ξ) * ∫ x : ℝ, f x * u x := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [u', u]; ring
  exact hlhs.trans (hibp.trans hrhs)

private lemma spaceFourier_spatialSecondDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hf_int : Integrable f) (hdf_int : Integrable (deriv f))
    (hddf_int : Integrable (deriv (deriv f))) (ξ : ℝ) :
    (∫ x : ℝ, deriv (deriv f) x * Complex.exp (-Complex.I * ξ * x)) =
      -((ξ : ℂ) ^ 2) * ∫ x : ℝ, f x * Complex.exp (-Complex.I * ξ * x) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := by simpa using hf.iterate_deriv' 1 1
  have h1 := spaceFourier_spatial_deriv hf1 hdf_int hddf_int ξ
  have h2 := spaceFourier_spatial_deriv (hf.of_le (by norm_num)) hf_int hdf_int ξ
  rw [h1, h2]
  linear_combination ((ξ : ℂ) ^ 2 * ∫ x : ℝ, f x * Complex.exp (-Complex.I * ξ * x)) * Complex.I_sq

/-- **Full Fourier-convolution-to-light-cone operator identity** (`\label{Finv layer 1}`–
`\label{Phi defi}`, Section 3.2, lines 512–576):
for `0 < c`, `0 ≤ t`, and a regular sheet current density `j : ℝ → ℝ → ℂ` (`C²` in space and
jointly continuous with `∂_x j` and `∂_{xx} j` on `ℝ × [0, t]`, with uniform spatial `L¹` dominants
and a uniform `(1 + ξ^2)`-weighted spectral `L¹` dominant on `[0, t]`),
`invSpaceFourier (fun ξ t₁ ↦ causalConv (k₁(c, ξ, ·)) (spaceFourier j ξ) t₁) x t =
-(1 / π) * lightConeOp c (timePrimitive j) x t`. -/
theorem invSpaceFourier_causalConv_besselKernelK1_eq {c : ℝ} (hc : 0 < c)
    {j : ℝ → ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hj_cont : ContinuousOn (Function.uncurry j) (univ ×ˢ Icc 0 t))
    (hdj_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ j z p.2) p.1) (univ ×ˢ Icc 0 t))
    (hddj_cont : ContinuousOn (fun p : ℝ × ℝ ↦ spatialSecondDeriv j p.1 p.2) (univ ×ˢ Icc 0 t))
    (hj_c2 : ∀ τ ∈ Icc 0 t, ContDiff ℝ 2 (fun y ↦ j y τ))
    {B₀ B₁ B₂ M_spec : ℝ → ℝ}
    (hB₀_int : Integrable B₀) (hB₁_int : Integrable B₁) (hB₂_int : Integrable B₂)
    (hB₀ : ∀ y, ∀ τ ∈ Icc 0 t, ‖j y τ‖ ≤ B₀ y)
    (hB₁ : ∀ y, ∀ τ ∈ Icc 0 t, ‖deriv (fun z ↦ j z τ) y‖ ≤ B₁ y)
    (hB₂ : ∀ y, ∀ τ ∈ Icc 0 t, ‖spatialSecondDeriv j y τ‖ ≤ B₂ y)
    (hM_int : Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) * M_spec ξ))
    (hM_nonneg : ∀ ξ, 0 ≤ M_spec ξ)
    (hM_bound : ∀ ξ, ∀ τ ∈ Icc 0 t, ‖spaceFourier j ξ τ‖ ≤ M_spec ξ)
    (x : ℝ) :
    invSpaceFourier
      (fun ξ t₁ ↦ causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) (fun τ ↦ spaceFourier j ξ τ) t₁)
      x t =
      -(1 / (Real.pi : ℂ)) * lightConeOp c (timePrimitive j) x t := by
  let v : ℝ → ℝ → ℂ := timePrimitive j
  have hj_slice_cont : ∀ y, ContinuousOn (fun τ ↦ j y τ) (Icc 0 t) := fun y ↦
    hj_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨trivial, hτ⟩
  have hdj_slice_cont : ∀ y, ContinuousOn (fun τ ↦ deriv (fun w ↦ j w τ) y) (Icc 0 t) := fun y ↦
    hdj_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨trivial, hτ⟩
  have hddj_slice_cont : ∀ y, ContinuousOn (fun τ ↦ spatialSecondDeriv j y τ) (Icc 0 t) := fun y ↦
    hddj_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨trivial, hτ⟩
  have hv_deriv1 : ∀ s ∈ Icc 0 t, ∀ y,
      HasDerivAt (fun z ↦ v z s) (∫ τ' in (0 : ℝ)..s, deriv (fun z ↦ j z τ') y) y := by
    intro s hs y
    have hsub_s : uIcc 0 s ⊆ Icc 0 t := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall y 1 |>.prod (isCompact_Icc (a := 0) (b := s)))
      |>.exists_bound_of_continuousOn
      (hdj_cont.mono fun p hp ↦ ⟨trivial, hp.2.1, hp.2.2.trans hs.2⟩)
    have hball : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y zero_lt_one
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z τ' ↦ j z τ') (F' := fun z τ' ↦ deriv (fun w ↦ j w τ') z)
      (bound := fun _ ↦ max C₁ 0) hball
      (Eventually.of_forall fun z ↦
        ((hj_slice_cont z).mono hsub_s).aestronglyMeasurable measurableSet_uIcc
          |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
      (((hj_slice_cont y).mono hsub_s).intervalIntegrable)
      (((hdj_slice_cont y).mono hsub_s).aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
      (Eventually.of_forall fun τ' hτ' z hz ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun τ' hτ' z _ ↦ ?_)).2
    · rw [uIoc_of_le hs.1] at hτ'
      have hmem : (z, τ') ∈ Metric.closedBall y 1 ×ˢ Icc 0 s :=
        ⟨Metric.ball_subset_closedBall hz, hτ'.1.le, hτ'.2⟩
      exact (hC₁ (z, τ') hmem).trans (le_max_left C₁ 0)
    · rw [uIoc_of_le hs.1] at hτ'
      exact ((hj_c2 τ' ⟨hτ'.1.le, hτ'.2.trans hs.2⟩).differentiable (by norm_num) z).hasDerivAt
  have hv_deriv2_has : ∀ s ∈ Icc 0 t, ∀ y,
      HasDerivAt (deriv (fun w ↦ v w s)) (∫ τ' in (0 : ℝ)..s, spatialSecondDeriv j y τ') y := by
    intro s hs y
    have hsub_s : uIcc 0 s ⊆ Icc 0 t := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall y 1 |>.prod (isCompact_Icc (a := 0) (b := s)))
      |>.exists_bound_of_continuousOn
      (hddj_cont.mono fun p hp ↦ ⟨trivial, hp.2.1, hp.2.2.trans hs.2⟩)
    have hball : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y zero_lt_one
    have hd1_eq : deriv (fun w ↦ v w s) =
        fun z ↦ ∫ τ' in (0 : ℝ)..s, deriv (fun w ↦ j w τ') z :=
      funext fun z ↦ (hv_deriv1 s hs z).deriv
    rw [hd1_eq]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z τ' ↦ deriv (fun w ↦ j w τ') z)
      (F' := fun z τ' ↦ spatialSecondDeriv j z τ')
      (bound := fun _ ↦ max C₂ 0) hball
      (Eventually.of_forall fun z ↦
        ((hdj_slice_cont z).mono hsub_s).aestronglyMeasurable measurableSet_uIcc
          |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
      (((hdj_slice_cont y).mono hsub_s).intervalIntegrable)
      (((hddj_slice_cont y).mono hsub_s).aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
      (Eventually.of_forall fun τ' hτ' z hz ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun τ' hτ' z _ ↦ ?_)).2
    · rw [uIoc_of_le hs.1] at hτ'
      have hmem : (z, τ') ∈ Metric.closedBall y 1 ×ˢ Icc 0 s :=
        ⟨Metric.ball_subset_closedBall hz, hτ'.1.le, hτ'.2⟩
      exact (hC₂ (z, τ') hmem).trans (le_max_left C₂ 0)
    · rw [uIoc_of_le hs.1] at hτ'
      have hc1 : ContDiff ℝ 1 (deriv (fun w ↦ j w τ')) := by
        simpa using (hj_c2 τ' ⟨hτ'.1.le, hτ'.2.trans hs.2⟩).iterate_deriv' 1 1
      exact (hc1.differentiable one_ne_zero z).hasDerivAt
  have hv_deriv2 : ∀ s ∈ Icc 0 t, ∀ y,
      spatialSecondDeriv v y s = ∫ τ' in (0 : ℝ)..s, spatialSecondDeriv j y τ' := fun s hs y ↦
    (hv_deriv2_has s hs y).deriv
  have hv_xx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ spatialSecondDeriv v p.1 p.2)
      (univ ×ˢ Icc 0 t) := by
    intro ⟨y₀, s₀⟩ ⟨_, hs₀⟩
    rw [ContinuousWithinAt]
    refine Filter.Tendsto.congr'
      (f₁ := fun p : ℝ × ℝ ↦ ∫ τ' in (0 : ℝ)..p.2, spatialSecondDeriv j p.1 τ')
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p ⟨_, hp⟩
      exact (hv_deriv2 p.2 hp p.1).symm
    · rw [hv_deriv2 s₀ hs₀ y₀]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let K_box : Set (ℝ × ℝ) := Metric.closedBall y₀ 1 ×ˢ Icc 0 t
      have hK_comp : IsCompact K_box := (isCompact_closedBall y₀ 1).prod isCompact_Icc
      have hK_uc : UniformContinuousOn (fun q : ℝ × ℝ ↦ spatialSecondDeriv j q.1 q.2) K_box :=
        hK_comp.uniformContinuousOn_of_continuous (hddj_cont.mono fun q hq ↦ ⟨trivial, hq.2⟩)
      obtain ⟨C_box, hC_box⟩ := hK_comp.exists_bound_of_continuousOn
        (hddj_cont.mono fun q hq ↦ ⟨trivial, hq.2⟩)
      have hε2 : 0 < ε / (2 * (t + 1)) := div_pos hε (by positivity)
      rw [Metric.uniformContinuousOn_iff] at hK_uc
      obtain ⟨δ₁, hδ₁, huc⟩ := hK_uc (ε / (2 * (t + 1))) hε2
      let δ₂ : ℝ := ε / (2 * (max C_box 0 + 1))
      have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
      refine ⟨min 1 (min δ₁ δ₂), by positivity, fun p ⟨_, hp_t⟩ hp_dist ↦ ?_⟩
      have hp_y : dist p.1 y₀ < min 1 (min δ₁ δ₂) :=
        (le_max_left (dist p.1 y₀) (dist p.2 s₀)).trans_lt hp_dist
      have hp_s : dist p.2 s₀ < min 1 (min δ₁ δ₂) :=
        (le_max_right (dist p.1 y₀) (dist p.2 s₀)).trans_lt hp_dist
      have hy_ball : p.1 ∈ Metric.closedBall y₀ 1 :=
        Metric.mem_closedBall.mpr (hp_y.le.trans (min_le_left _ _))
      have hsplit_p : (∫ τ' in (0 : ℝ)..p.2, spatialSecondDeriv j p.1 τ') -
            (∫ τ' in (0 : ℝ)..s₀, spatialSecondDeriv j y₀ τ') =
          (∫ τ' in s₀..p.2, spatialSecondDeriv j p.1 τ') +
            ∫ τ' in (0 : ℝ)..s₀, (spatialSecondDeriv j p.1 τ' - spatialSecondDeriv j y₀ τ') := by
        have hi1 : IntervalIntegrable (fun τ' ↦ spatialSecondDeriv j p.1 τ') volume 0 s₀ :=
          ((hddj_slice_cont p.1).mono
            (by rw [uIcc_of_le hs₀.1]; exact Icc_subset_Icc_right hs₀.2)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun τ' ↦ spatialSecondDeriv j p.1 τ') volume s₀ p.2 :=
          ((hddj_slice_cont p.1).mono
            (Icc_subset_Icc (le_min hs₀.1 hp_t.1) (max_le hs₀.2 hp_t.2))).intervalIntegrable
        have hi3 : IntervalIntegrable (fun τ' ↦ spatialSecondDeriv j y₀ τ') volume 0 s₀ :=
          ((hddj_slice_cont y₀).mono
            (by rw [uIcc_of_le hs₀.1]; exact Icc_subset_Icc_right hs₀.2)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_sub hi1 hi3]
        abel
      rw [Complex.dist_eq, hsplit_p]
      have hb1 : ‖∫ τ' in s₀..p.2, spatialSecondDeriv j p.1 τ'‖ ≤
          max C_box 0 * |p.2 - s₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ ?_
        have hτ'_t : τ' ∈ Icc 0 t :=
          Icc_subset_Icc (le_min hs₀.1 hp_t.1) (max_le hs₀.2 hp_t.2) (uIoc_subset_uIcc hτ')
        exact (hC_box (p.1, τ') ⟨hy_ball, hτ'_t⟩).trans (le_max_left _ _)
      have hb2 : ‖∫ τ' in (0 : ℝ)..s₀,
            (spatialSecondDeriv j p.1 τ' - spatialSecondDeriv j y₀ τ')‖ ≤
          (ε / (2 * (t + 1))) * |s₀ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ ?_
        rw [uIoc_of_le hs₀.1] at hτ'
        have hτ'_t : τ' ∈ Icc 0 t := ⟨hτ'.1.le, hτ'.2.trans hs₀.2⟩
        have hq1 : (p.1, τ') ∈ K_box := ⟨hy_ball, hτ'_t⟩
        have hq2 : (y₀, τ') ∈ K_box := ⟨Metric.mem_closedBall_self zero_le_one, hτ'_t⟩
        have hd_q : dist (p.1, τ') (y₀, τ') < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hp_y.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        rw [← Complex.dist_eq]
        exact (huc (p.1, τ') hq1 (y₀, τ') hq2 hd_q).le
      have hs_lt : |p.2 - s₀| < δ₂ := by
        rw [← Real.dist_eq]
        exact hp_s.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hterm1 : max C_box 0 * |p.2 - s₀| < ε / 2 := by
        have hc_pos : 0 < max C_box 0 + 1 := by positivity
        calc max C_box 0 * |p.2 - s₀|
            ≤ (max C_box 0 + 1) * |p.2 - s₀| := by gcongr; linarith
          _ < (max C_box 0 + 1) * δ₂ := by gcongr
          _ = ε / 2 := by dsimp [δ₂]; field_simp [hc_pos.ne']
      have hterm2 : (ε / (2 * (t + 1))) * |s₀ - 0| < ε / 2 := by
        rw [sub_zero, abs_of_nonneg hs₀.1]
        have ht1_pos : 0 < t + 1 := by positivity
        calc (ε / (2 * (t + 1))) * s₀
            < (ε / (2 * (t + 1))) * (t + 1) := by gcongr; linarith [hs₀.2]
          _ = ε / 2 := by field_simp [ht1_pos.ne']
      exact (norm_add_le _ _).trans_lt (add_lt_add (hb1.trans_lt hterm1) (hb2.trans_lt hterm2)
        |>.trans_eq (add_halves ε))
  have hSF_joint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ spaceFourier j p.1 p.2)
      (univ ×ˢ Icc 0 t) := by
    intro ⟨ξ₀, τ₀⟩ ⟨_, hτ₀⟩
    rw [ContinuousWithinAt]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun (p : ℝ × ℝ) y ↦ j y p.2 * Complex.exp (-Complex.I * p.1 * y)) B₀ ?_ ?_ hB₀_int
      (Eventually.of_forall fun y ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with p ⟨_, hp⟩
      exact ((hj_c2 p.2 hp).continuous.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with p ⟨_, hp⟩
      refine Eventually.of_forall fun y ↦ ?_
      have hexp : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * y)‖ = 1 := by
        have harg : -Complex.I * (p.1 : ℂ) * y = ((-p.1 * y : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one]
      exact hB₀ y p.2 hp
    · have hjy : ContinuousWithinAt (fun p : ℝ × ℝ ↦ j y p.2) (univ ×ˢ Icc 0 t) (ξ₀, τ₀) :=
        (hj_cont.comp (continuous_const.prodMk continuous_snd).continuousOn
          fun p (hp : p ∈ univ ×ˢ Icc 0 t) ↦ ⟨trivial, hp.2⟩) (ξ₀, τ₀) ⟨trivial, hτ₀⟩
      have hexp_c : ContinuousWithinAt (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * p.1 * y))
          (univ ×ˢ Icc 0 t) (ξ₀, τ₀) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * p.1 * y)).continuousWithinAt
      exact hjy.tendsto.mul hexp_c.tendsto
  have hSF_prim : ∀ ξ, ∀ s ∈ Icc 0 t,
      spaceFourier v ξ s = ∫ τ' in (0 : ℝ)..s, spaceFourier j ξ τ' := by
    intro ξ s hs
    let ν_s : Measure ℝ := volume.restrict (Ioc 0 s)
    let F_pv : ℝ → ℝ → ℂ := fun y τ' ↦ j y τ' * Complex.exp (-Complex.I * ξ * y)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F_pv) (volume.prod ν_s) := by
      have hc_on : ContinuousOn (Function.uncurry F_pv) (univ ×ˢ Icc 0 t) :=
        hj_cont.mul
          (by fun_prop : Continuous fun q : ℝ × ℝ ↦
            Complex.exp (-Complex.I * ξ * q.1)).continuousOn
      have hmono : volume.prod ν_s ≤
          (volume.restrict (univ : Set ℝ)).prod (volume.restrict (Icc 0 t)) := by
        rw [Measure.restrict_univ]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl)
      have hres : (volume.restrict (univ : Set ℝ)).prod (volume.restrict (Icc 0 t)) =
          (volume.prod volume).restrict (univ ×ˢ Icc 0 t) :=
        Measure.prod_restrict univ (Icc 0 t)
      exact (hc_on.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)).mono_measure
        (hmono.trans_eq hres)
    have hF_int : Integrable (Function.uncurry F_pv) (volume.prod ν_s) := by
      refine (hB₀_int.mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).mono' hF_meas ?_
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬‖Function.uncurry F_pv p‖ ≤ B₀ p.1 * 1} ⊆
          (univ ×ˢ (Ioc (0 : ℝ) s)ᶜ) := by
        rintro ⟨y, τ'⟩ hnot
        refine ⟨trivial, fun hτ' ↦ hnot ?_⟩
        dsimp only [Function.uncurry, F_pv]
        have hexp : ‖Complex.exp (-Complex.I * (ξ : ℂ) * y)‖ = 1 := by
          have harg : -Complex.I * (ξ : ℂ) * y = ((-ξ * y : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one, mul_one]
        exact hB₀ y τ' ⟨hτ'.1.le, hτ'.2.trans hs.2⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod]
      have hnull : ν_s (Ioc (0 : ℝ) s)ᶜ = 0 := by
        simp [ν_s, Measure.restrict_apply measurableSet_Ioc.compl]
      rw [hnull, mul_zero]
    rw [spaceFourier_def, intervalIntegral.integral_of_le hs.1]
    have hlhs : (∫ y : ℝ, v y s * Complex.exp (-Complex.I * ξ * y)) =
        ∫ y : ℝ, ∫ τ', F_pv y τ' ∂ν_s := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [v, F_pv, ν_s]
      rw [timePrimitive_def, ← intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le hs.1]
    rw [hlhs, integral_integral_swap hF_int]
    rfl
  have hv_xx_fourier : ∀ ξ, ∀ s ∈ Icc 0 t,
      spaceFourier (spatialSecondDeriv v) ξ s =
        -((ξ : ℂ) ^ 2) * ∫ τ' in (0 : ℝ)..s, spaceFourier j ξ τ' := by
    intro ξ s hs
    have hv_c2 : ContDiff ℝ 2 (fun y ↦ v y s) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨fun y ↦ (hv_deriv1 s hs y).differentiableAt, by simp, ?_⟩
      rw [contDiff_one_iff_deriv]
      refine ⟨fun y ↦ (hv_deriv2_has s hs y).differentiableAt, ?_⟩
      have hd2_eq : deriv (deriv (fun y ↦ v y s)) = fun y ↦ spatialSecondDeriv v y s := rfl
      rw [hd2_eq]
      exact hv_xx_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun y ↦ ⟨trivial, hs⟩
    have hv_int : Integrable (fun y ↦ v y s) := by
      refine (hB₀_int.mul_const |s - 0|).mono' hv_c2.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [v]
      rw [timePrimitive_def]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ by
        rw [uIoc_of_le hs.1] at hτ'
        exact hB₀ y τ' ⟨hτ'.1.le, hτ'.2.trans hs.2⟩
    have hdv_int : Integrable (deriv (fun y ↦ v y s)) := by
      have hv1 : ContDiff ℝ 1 (deriv (fun y ↦ v y s)) := by simpa using hv_c2.iterate_deriv' 1 1
      refine (hB₁_int.mul_const |s - 0|).mono' hv1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [(hv_deriv1 s hs y).deriv]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ by
        rw [uIoc_of_le hs.1] at hτ'
        exact hB₁ y τ' ⟨hτ'.1.le, hτ'.2.trans hs.2⟩
    have hddv_int : Integrable (deriv (deriv (fun y ↦ v y s))) := by
      have hv1 : ContDiff ℝ 1 (deriv (fun y ↦ v y s)) := by simpa using hv_c2.iterate_deriv' 1 1
      refine (hB₂_int.mul_const |s - 0|).mono'
        (hv1.continuous_deriv le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      change ‖spatialSecondDeriv v y s‖ ≤ _
      rw [hv_deriv2 s hs y]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ by
        rw [uIoc_of_le hs.1] at hτ'
        exact hB₂ y τ' ⟨hτ'.1.le, hτ'.2.trans hs.2⟩
    rw [spaceFourier_def]
    change ∫ y : ℝ, deriv (deriv (fun z ↦ v z s)) y * Complex.exp (-Complex.I * ξ * y) = _
    rw [spaceFourier_spatialSecondDeriv hv_c2 hv_int hdv_int hddv_int ξ,
      ← spaceFourier_def, hSF_prim ξ s hs]
  -- Step 2: Pointwise Fourier inversion at every `t' ∈ (0, t]`
  have hslice_eq : ∀ t' ∈ Ioc 0 t,
      (1 / (2 * Real.pi : ℂ)) *
        (∫ ξ : ℝ,
          ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
            ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') *
            Complex.exp (Complex.I * ξ * x)) =
      -(1 / (Real.pi : ℂ)) * ((1 / (t' : ℂ) ^ 2) *
        ∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * spatialSecondDeriv v (x - x') (t - t')) := by
    intro t' ht'
    have ht'_pos : 0 < t' := ht'.1
    have hs_mem : t - t' ∈ Icc 0 t := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    set R : ℝ := c * t'
    have hR_pos : 0 < R := mul_pos hc ht'_pos
    let ψ : ℝ → ℂ := Set.indicator (Icc (-R) R)
      (fun x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ))
    let w : ℝ → ℂ := fun y ↦ spatialSecondDeriv v y (t - t')
    let u_conv : ℝ → ℝ → ℂ := fun z _ ↦ ∫ x' : ℝ, ψ x' * w (z - x')
    have hψ_int : Integrable ψ := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun x' : ℝ ↦ Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))
        ).continuousOn.integrableOn_Icc
    have hw_cont : Continuous w :=
      hv_xx_cont.comp_continuous (continuous_id.prodMk continuous_const) fun y ↦ ⟨trivial, hs_mem⟩
    have hw_int : Integrable w := by
      refine (hB₂_int.mul_const |t - t' - 0|).mono' hw_cont.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [w]
      rw [hv_deriv2 (t - t') hs_mem y]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ by
        rw [uIoc_of_le hs_mem.1] at hτ'
        exact hB₂ y τ' ⟨hτ'.1.le, hτ'.2.trans hs_mem.2⟩
    obtain ⟨M_w, hM_w⟩ := (isCompact_Icc (a := x - R - 1) (b := x + R + 1))
      |>.exists_bound_of_continuousOn hw_cont.continuousOn
    have hu_cont : ContinuousAt (fun z ↦ u_conv z 0) x := by
      have heq_Icc : ∀ z : ℝ, u_conv z 0 =
          ∫ x' in (-R)..R, (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * w (z - x') := fun z ↦ by
        dsimp only [u_conv, ψ]
        have hmul_ind : (fun x' : ℝ ↦ (Icc (-R) R).indicator
              (fun x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ)) x' * w (z - x')) =
            (Icc (-R) R).indicator
              (fun x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * w (z - x')) := by
          ext x'
          by_cases hx' : x' ∈ Icc (-R) R <;> simp [hx']
        rw [hmul_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      simp_rw [heq_Icc]
      refine intervalIntegral.continuousAt_of_dominated_interval
        (F := fun z x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * w (z - x'))
        (bound := fun _ ↦ R * max M_w 0) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun z ↦ Continuous.aestronglyMeasurable ?_
        exact (Complex.continuous_ofReal.comp
          (by fun_prop : Continuous fun x' : ℝ ↦ Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2))).mul
          (hw_cont.comp (continuous_const.sub continuous_id))
      · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with z hz
        refine Eventually.of_forall fun x' hx' ↦ ?_
        rw [uIoc_of_le (by linarith : -R ≤ R)] at hx'
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
        have hmem_box : z - x' ∈ Icc (x - R - 1) (x + R + 1) :=
          ⟨by linarith [hx'.1, hx'.2, hz.1], by linarith [hx'.1, hx'.2, hz.2]⟩
        have hrt_le : Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) ≤ R := by
          rw [← Real.sqrt_sq hR_pos.le]
          refine Real.sqrt_le_sqrt ?_
          rw [show R = c * t' from rfl]
          nlinarith [sq_nonneg x']
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul hrt_le ((hM_w (z - x') hmem_box).trans (le_max_left _ _))
          (norm_nonneg _) hR_pos.le
      · refine Eventually.of_forall fun x' _ ↦ ?_
        exact continuous_const.continuousAt.mul
          (hw_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    have hu_int : Integrable (fun z ↦ u_conv z 0) :=
      hψ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hw_int
    have hFu_eq : ∀ ξ, spaceFourier u_conv ξ 0 =
        -((Real.pi * t' ^ 2 : ℝ) : ℂ) *
          ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
            ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') := by
      intro ξ
      rw [spaceFourier_def]
      let G_fub : ℝ → ℝ → ℂ := fun z x' ↦
        ψ x' * w (z - x') * Complex.exp (-Complex.I * ξ * z)
      have hG_meas : AEStronglyMeasurable (Function.uncurry G_fub) (volume.prod volume) := by
        have hψ_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ψ q.2) (volume.prod volume) :=
          hψ_int.aestronglyMeasurable.comp_snd
        exact (hψ_meas.mul
          ((hw_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
          ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
            Complex.exp (-Complex.I * ξ * q.1)).aestronglyMeasurable)
      have hG_int : Integrable (Function.uncurry G_fub) (volume.prod volume) := by
        have hconv_prod :=
          hψ_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hw_int
        refine hconv_prod.norm.mono' hG_meas (Eventually.of_forall fun ⟨z, x'⟩ ↦ ?_)
        dsimp only [Function.uncurry, G_fub, ContinuousLinearMap.mul_apply']
        have hexp : ‖Complex.exp (-Complex.I * (ξ : ℂ) * z)‖ = 1 := by
          have harg : -Complex.I * (ξ : ℂ) * z = ((-ξ * z : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one]
      have hlhs : (∫ z : ℝ, u_conv z 0 * Complex.exp (-Complex.I * ξ * z)) =
          ∫ z : ℝ, ∫ x' : ℝ, G_fub z x' := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [u_conv, G_fub]
        rw [← integral_mul_const]
      rw [hlhs, integral_integral_swap hG_int]
      have hinner_z : ∀ x' : ℝ, (∫ z : ℝ, G_fub z x') =
          (ψ x' * Complex.exp (-Complex.I * ξ * x')) *
            spaceFourier (spatialSecondDeriv v) ξ (t - t') := by
        intro x'
        have htrans := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun u : ℝ ↦ (ψ x' * Complex.exp (-Complex.I * ξ * x')) *
            (w u * Complex.exp (-Complex.I * ξ * u))) (-x')
        have hcongr_z : (∫ z : ℝ, G_fub z x') =
            ∫ z : ℝ, (ψ x' * Complex.exp (-Complex.I * ξ * x')) *
              (w (z + -x') * Complex.exp (-Complex.I * ξ * ((z + -x' : ℝ) : ℂ))) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only [G_fub]
          have hzx : z - x' = z + -x' := sub_eq_add_neg z x'
          have hexp : Complex.exp (-Complex.I * (ξ : ℂ) * z) =
              Complex.exp (-Complex.I * ξ * x') *
                Complex.exp (-Complex.I * ξ * ((z + -x' : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hzx, hexp]; push_cast; ring
        rw [hcongr_z, htrans, integral_const_mul, spaceFourier_def]
      simp_rw [hinner_z]
      rw [integral_mul_const]
      have hψ_fourier : (∫ x' : ℝ, ψ x' * Complex.exp (-Complex.I * ξ * x')) =
          (Real.pi * c ^ 2 * t' ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℂ) := by
        have hind : (fun x' : ℝ ↦ ψ x' * Complex.exp (-Complex.I * ξ * x')) =
            Set.indicator (Icc (-R) R) (fun x' ↦
              (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * Complex.exp (-Complex.I * ξ * x')) := by
          ext x'; by_cases hx' : x' ∈ Icc (-R) R <;> simp [ψ, hx']
        rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        have ha : -R = -c * t' := by dsimp [R]; ring
        rw [ha]
        exact integral_sqrt_mul_cexp_eq_pi_mul_besselJRadial_one hc ht'_pos ξ
      rw [hψ_fourier, hv_xx_fourier ξ (t - t') hs_mem]
      push_cast; ring
    have hprim_cont_xi : Continuous (fun ξ : ℝ ↦
        ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') := by
      rw [continuous_iff_continuousAt]
      intro ξ₀
      rw [ContinuousAt]
      obtain ⟨C_sf, hC_sf⟩ := (isCompact_closedBall ξ₀ 1 |>.prod (isCompact_Icc (a := 0) (b := t)))
        |>.exists_bound_of_continuousOn
        (hSF_joint_cont.mono fun p hp ↦ ⟨trivial, hp.2⟩)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun ξ τ' ↦ spaceFourier j ξ τ') (fun _ ↦ max C_sf 0) ?_ ?_
        intervalIntegrable_const (Eventually.of_forall fun τ' hτ' ↦ ?_)
      · exact Eventually.of_forall fun ξ ↦
          ((hSF_joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun τ' hτ' ↦ ⟨trivial, hτ'⟩).mono
            (by rw [uIcc_of_le hs_mem.1]; exact Icc_subset_Icc_right hs_mem.2)
          ).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
            (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
      · filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
        refine Eventually.of_forall fun τ' hτ' ↦ ?_
        rw [uIoc_of_le hs_mem.1] at hτ'
        exact (hC_sf (ξ, τ') ⟨Metric.ball_subset_closedBall hξ, hτ'.1.le, hτ'.2.trans hs_mem.2⟩
          ).trans (le_max_left _ _)
      · rw [uIoc_of_le hs_mem.1] at hτ'
        have hτ'_t : τ' ∈ Icc 0 t := ⟨hτ'.1.le, hτ'.2.trans hs_mem.2⟩
        exact (hSF_joint_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun ξ ↦ ⟨trivial, hτ'_t⟩).continuousAt.tendsto
    have hFu_int : Integrable (fun ξ ↦ spaceFourier u_conv ξ 0) := by
      have hFu_cont : Continuous (fun ξ ↦ spaceFourier u_conv ξ 0) := by
        simp_rw [hFu_eq]
        exact continuous_const.mul
          ((Complex.continuous_ofReal.comp
            ((by fun_prop : Continuous fun ξ : ℝ ↦ (c * ξ) ^ 2).mul
              ((Real.contDiff_besselJRadial 1).continuous.comp
                (by fun_prop : Continuous fun ξ : ℝ ↦ c * ξ * t')))).mul hprim_cont_xi)
      refine (hM_int.const_mul (Real.pi * t' ^ 2 * (c ^ 2 / 2) * t)).mono'
        hFu_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
      rw [hFu_eq ξ, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hrad := abs_besselJRadial_one_le_half (c * ξ * t')
      have hprim_le : ‖∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ'‖ ≤
          M_spec ξ * t := by
        have h1 : ‖∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ'‖ ≤
            M_spec ξ * |t - t' - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ by
            rw [uIoc_of_le hs_mem.1] at hτ'
            exact hM_bound ξ τ' ⟨hτ'.1.le, hτ'.2.trans hs_mem.2⟩
        rw [sub_zero, abs_of_nonneg hs_mem.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ht'_pos]) (hM_nonneg ξ))
      have hxi_le : ξ ^ 2 ≤ 1 + ξ ^ 2 := by linarith
      calc (Real.pi * t' ^ 2) *
            ((c ^ 2 * ξ ^ 2 * |Real.besselJRadial 1 (c * ξ * t')|) *
              ‖∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ'‖)
          ≤ (Real.pi * t' ^ 2) * ((c ^ 2 * (1 + ξ ^ 2) * (1 / 2)) * (M_spec ξ * t)) := by
            gcongr
        _ = (Real.pi * t' ^ 2 * (c ^ 2 / 2) * t) * ((1 + ξ ^ 2) * M_spec ξ) := by ring
    have hinv := invSpaceFourier_spaceFourier_eq_of_continuousAt hu_int hFu_int hu_cont
    have hu_val : u_conv x 0 =
        ∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) * spatialSecondDeriv v (x - x') (t - t') := by
      dsimp only [u_conv, ψ, w]
      have hmul_ind : (fun x' : ℝ ↦ (Icc (-R) R).indicator
            (fun x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ)) x' *
            spatialSecondDeriv v (x - x') (t - t')) =
          (Icc (-R) R).indicator
            (fun x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
              spatialSecondDeriv v (x - x') (t - t')) := by
        ext x'
        exact Set.indicator_mul_left (Icc (-R) R)
          (fun x' ↦ (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ))
          (fun x' ↦ spatialSecondDeriv v (x - x') (t - t')) |>.symm
      rw [hmul_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have ha : -R = -c * t' := by dsimp [R]; ring
      rw [ha]
    rw [invSpaceFourier_def, hu_val] at hinv
    have hinv_pull : (1 / (2 * Real.pi : ℂ)) *
          (∫ ξ : ℝ, spaceFourier u_conv ξ 0 * Complex.exp (Complex.I * ξ * x)) =
        (-((Real.pi * t' ^ 2 : ℝ) : ℂ)) *
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ ξ : ℝ,
              ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
                ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') *
                Complex.exp (Complex.I * ξ * x)) := by
      simp_rw [hFu_eq]
      have hpull : (∫ ξ : ℝ,
            (-((Real.pi * t' ^ 2 : ℝ) : ℂ) *
              ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
                ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ')) *
              Complex.exp (Complex.I * ξ * x)) =
          (-((Real.pi * t' ^ 2 : ℝ) : ℂ)) *
            ∫ ξ : ℝ,
              ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
                ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') *
                Complex.exp (Complex.I * ξ * x) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
      rw [hpull]; ring
    rw [hinv_pull] at hinv
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht'_ne : (t' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'_pos.ne'
    have hcoef_ne : -((Real.pi * t' ^ 2 : ℝ) : ℂ) ≠ 0 := by
      push_cast; exact neg_ne_zero.mpr (mul_ne_zero hpi_ne (pow_ne_zero 2 ht'_ne))
    calc (1 / (2 * Real.pi : ℂ)) *
          (∫ ξ : ℝ,
            ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
              ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') *
              Complex.exp (Complex.I * ξ * x))
        = (-((Real.pi * t' ^ 2 : ℝ) : ℂ))⁻¹ *
            ((-((Real.pi * t' ^ 2 : ℝ) : ℂ)) *
              ((1 / (2 * Real.pi : ℂ)) *
                ∫ ξ : ℝ,
                  ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
                    ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') *
                    Complex.exp (Complex.I * ξ * x))) := by
          rw [inv_mul_cancel_left₀ hcoef_ne]
      _ = (-((Real.pi * t' ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ x' in (-c * t')..(c * t'),
              (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
                spatialSecondDeriv v (x - x') (t - t') := by rw [hinv]
      _ = -(1 / (Real.pi : ℂ)) * ((1 / (t' : ℂ) ^ 2) *
            ∫ x' in (-c * t')..(c * t'),
              (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
                spatialSecondDeriv v (x - x') (t - t')) := by
          push_cast; field_simp [hpi_ne, ht'_ne]
  -- Step 3: Outer Fubini swap between `ξ ∈ ℝ` and `t' ∈ (0, t]`
  let ν_t : Measure ℝ := volume.restrict (Ioc 0 t)
  let K_outer : ℝ → ℝ → ℂ := fun ξ t' ↦
    ((((c * ξ) ^ 2 * Real.besselJRadial 1 (c * ξ * t') : ℝ) : ℂ) *
      ∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ') *
      Complex.exp (Complex.I * ξ * x)
  have hSF_slice_cont : ∀ ξ, ContinuousOn (spaceFourier j ξ) (Icc 0 t) := fun ξ ↦
    hSF_joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun τ hτ ↦ ⟨trivial, hτ⟩
  have hprim_joint_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ τ' in (0 : ℝ)..(t - q.2), spaceFourier j q.1 τ')
      (univ ×ˢ Icc 0 t) := by
    intro ⟨ξ₀, t₀⟩ ⟨_, ht₀⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let K_box : Set (ℝ × ℝ) := Metric.closedBall ξ₀ 1 ×ˢ Icc 0 t
    have hK_comp : IsCompact K_box := (isCompact_closedBall ξ₀ 1).prod isCompact_Icc
    have hK_uc : UniformContinuousOn (fun r : ℝ × ℝ ↦ spaceFourier j r.1 r.2) K_box :=
      hK_comp.uniformContinuousOn_of_continuous (hSF_joint_cont.mono fun r hr ↦ ⟨trivial, hr.2⟩)
    obtain ⟨C_box, hC_box⟩ := hK_comp.exists_bound_of_continuousOn
      (hSF_joint_cont.mono fun r hr ↦ ⟨trivial, hr.2⟩)
    have hε2 : 0 < ε / (2 * (t + 1)) := div_pos hε (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hK_uc
    obtain ⟨δ₁, hδ₁, huc⟩ := hK_uc (ε / (2 * (t + 1))) hε2
    let δ₂ : ℝ := ε / (2 * (max C_box 0 + 1))
    have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
    refine ⟨min 1 (min δ₁ δ₂), by positivity, fun q ⟨_, hq_t⟩ hq_dist ↦ ?_⟩
    have hq_ξ : dist q.1 ξ₀ < min 1 (min δ₁ δ₂) :=
      (le_max_left (dist q.1 ξ₀) (dist q.2 t₀)).trans_lt hq_dist
    have hq_t' : dist q.2 t₀ < min 1 (min δ₁ δ₂) :=
      (le_max_right (dist q.1 ξ₀) (dist q.2 t₀)).trans_lt hq_dist
    have hξ_ball : q.1 ∈ Metric.closedBall ξ₀ 1 :=
      Metric.mem_closedBall.mpr (hq_ξ.le.trans (min_le_left _ _))
    have hs₀_t : t - t₀ ∈ Icc 0 t := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    have hsq_t : t - q.2 ∈ Icc 0 t := ⟨by linarith [hq_t.2], by linarith [hq_t.1]⟩
    have hsplit_q : (∫ τ' in (0 : ℝ)..(t - q.2), spaceFourier j q.1 τ') -
          (∫ τ' in (0 : ℝ)..(t - t₀), spaceFourier j ξ₀ τ') =
        (∫ τ' in (t - t₀)..(t - q.2), spaceFourier j q.1 τ') +
          ∫ τ' in (0 : ℝ)..(t - t₀), (spaceFourier j q.1 τ' - spaceFourier j ξ₀ τ') := by
      have hi1 : IntervalIntegrable (spaceFourier j q.1) volume 0 (t - t₀) :=
        ((hSF_slice_cont q.1).mono
          (by rw [uIcc_of_le hs₀_t.1]; exact Icc_subset_Icc_right hs₀_t.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (spaceFourier j q.1) volume (t - t₀) (t - q.2) :=
        ((hSF_slice_cont q.1).mono
          (Icc_subset_Icc (le_min hs₀_t.1 hsq_t.1) (max_le hs₀_t.2 hsq_t.2))).intervalIntegrable
      have hi3 : IntervalIntegrable (spaceFourier j ξ₀) volume 0 (t - t₀) :=
        ((hSF_slice_cont ξ₀).mono
          (by rw [uIcc_of_le hs₀_t.1]; exact Icc_subset_Icc_right hs₀_t.2)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_sub hi1 hi3]
      abel
    rw [Complex.dist_eq, hsplit_q]
    have hb1 : ‖∫ τ' in (t - t₀)..(t - q.2), spaceFourier j q.1 τ'‖ ≤
        max C_box 0 * |(t - q.2) - (t - t₀)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ ?_
      have hτ'_t : τ' ∈ Icc 0 t :=
        Icc_subset_Icc (le_min hs₀_t.1 hsq_t.1) (max_le hs₀_t.2 hsq_t.2) (uIoc_subset_uIcc hτ')
      exact (hC_box (q.1, τ') ⟨hξ_ball, hτ'_t⟩).trans (le_max_left _ _)
    have hb2 : ‖∫ τ' in (0 : ℝ)..(t - t₀),
          (spaceFourier j q.1 τ' - spaceFourier j ξ₀ τ')‖ ≤
        (ε / (2 * (t + 1))) * |t - t₀ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ ?_
      rw [uIoc_of_le hs₀_t.1] at hτ'
      have hτ'_t : τ' ∈ Icc 0 t := ⟨hτ'.1.le, hτ'.2.trans hs₀_t.2⟩
      have hd_r : dist (q.1, τ') (ξ₀, τ') < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hq_ξ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rw [← Complex.dist_eq]
      exact (huc (q.1, τ') ⟨hξ_ball, hτ'_t⟩ (ξ₀, τ')
        ⟨Metric.mem_closedBall_self zero_le_one, hτ'_t⟩ hd_r).le
    have hs_lt : |(t - q.2) - (t - t₀)| < δ₂ := by
      rw [show (t - q.2) - (t - t₀) = -(q.2 - t₀) by ring, abs_neg, ← Real.dist_eq]
      exact hq_t'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hterm1 : max C_box 0 * |(t - q.2) - (t - t₀)| < ε / 2 := by
      have hc_pos : 0 < max C_box 0 + 1 := by positivity
      calc max C_box 0 * |(t - q.2) - (t - t₀)|
          ≤ (max C_box 0 + 1) * |(t - q.2) - (t - t₀)| := by gcongr; linarith
        _ < (max C_box 0 + 1) * δ₂ := by gcongr
        _ = ε / 2 := by dsimp [δ₂]; field_simp [hc_pos.ne']
    have hterm2 : (ε / (2 * (t + 1))) * |t - t₀ - 0| < ε / 2 := by
      rw [sub_zero, abs_of_nonneg hs₀_t.1]
      have ht1_pos : 0 < t + 1 := by positivity
      calc (ε / (2 * (t + 1))) * (t - t₀)
          < (ε / (2 * (t + 1))) * (t + 1) := by gcongr; linarith [hs₀_t.2]
        _ = ε / 2 := by field_simp [ht1_pos.ne']
    exact (norm_add_le _ _).trans_lt ((add_lt_add (hb1.trans_lt hterm1) (hb2.trans_lt hterm2)
      ).trans_eq (add_halves ε))
  have hK_meas : AEStronglyMeasurable (Function.uncurry K_outer) (volume.prod ν_t) := by
    have hc_on : ContinuousOn (Function.uncurry K_outer) (univ ×ˢ Icc 0 t) :=
      (((Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ (c * q.1) ^ 2).mul
          ((Real.contDiff_besselJRadial 1).continuous.comp
            (by fun_prop : Continuous fun q : ℝ × ℝ ↦ c * q.1 * q.2)))).continuousOn).mul
        hprim_joint_cont).mul
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦
          Complex.exp (Complex.I * q.1 * x)).continuousOn
    have hmono : volume.prod ν_t ≤
        (volume.restrict (univ : Set ℝ)).prod (volume.restrict (Icc 0 t)) := by
      rw [Measure.restrict_univ]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hres : (volume.restrict (univ : Set ℝ)).prod (volume.restrict (Icc 0 t)) =
        (volume.prod volume).restrict (univ ×ˢ Icc 0 t) :=
      Measure.prod_restrict univ (Icc 0 t)
    exact (hc_on.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)).mono_measure
      (hmono.trans_eq hres)
  have hK_int : Integrable (Function.uncurry K_outer) (volume.prod ν_t) := by
    refine ((hM_int.const_mul (c ^ 2 / 2 * t)).mul_prod
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).mono' hK_meas ?_
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬‖Function.uncurry K_outer p‖ ≤
          (c ^ 2 / 2 * t) * ((1 + p.1 ^ 2) * M_spec p.1) * 1} ⊆
        (univ ×ˢ (Ioc (0 : ℝ) t)ᶜ) := by
      rintro ⟨ξ, t'⟩ hnot
      refine ⟨trivial, fun ht' ↦ hnot ?_⟩
      dsimp only [Function.uncurry, K_outer]
      have hexp : ‖Complex.exp (Complex.I * (ξ : ℂ) * x)‖ = 1 := by
        have harg : Complex.I * (ξ : ℂ) * x = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one, mul_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hrad := abs_besselJRadial_one_le_half (c * ξ * t')
      have hs_mem : t - t' ∈ Icc 0 t := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      have hprim_le : ‖∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ'‖ ≤ M_spec ξ * t := by
        have h1 : ‖∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ'‖ ≤ M_spec ξ * |t - t' - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ' hτ' ↦ by
            rw [uIoc_of_le hs_mem.1] at hτ'
            exact hM_bound ξ τ' ⟨hτ'.1.le, hτ'.2.trans hs_mem.2⟩
        rw [sub_zero, abs_of_nonneg hs_mem.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hs_mem.2 (hM_nonneg ξ))
      have hxi_le : ξ ^ 2 ≤ 1 + ξ ^ 2 := by linarith
      calc (c ^ 2 * ξ ^ 2 * |Real.besselJRadial 1 (c * ξ * t')|) *
            ‖∫ τ' in (0 : ℝ)..(t - t'), spaceFourier j ξ τ'‖
          ≤ (c ^ 2 * (1 + ξ ^ 2) * (1 / 2)) * (M_spec ξ * t) := by gcongr
        _ = (c ^ 2 / 2 * t) * ((1 + ξ ^ 2) * M_spec ξ) := by ring
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod]
    have hnull : ν_t (Ioc (0 : ℝ) t)ᶜ = 0 := by
      simp [ν_t, Measure.restrict_apply measurableSet_Ioc.compl]
    rw [hnull, mul_zero]
  rw [invSpaceFourier_def]
  have hlhs_expand : (∫ ξ : ℝ,
        causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) (fun τ ↦ spaceFourier j ξ τ) t *
          Complex.exp (Complex.I * ξ * x)) =
      ∫ ξ : ℝ, ∫ t', K_outer ξ t' ∂ν_t := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    -- Clamp `spaceFourier j ξ` to `[0, t]` to apply temporal integration by parts
    let H_clamped : ℝ → ℂ := fun τ ↦ spaceFourier j ξ (max 0 (min t τ))
    have hH_clamped_cont : Continuous H_clamped :=
      (hSF_slice_cont ξ).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun τ ↦ ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
    have hconv_eq : causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ))
        (fun τ ↦ spaceFourier j ξ τ) t =
        causalConv (fun τ ↦ (besselKernelK1 c ξ τ : ℂ)) H_clamped t := by
      rw [causalConv_def, causalConv_def]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      have hclamp : max 0 (min t (t - τ)) = t - τ := by
        rw [min_eq_right (by linarith [hτ.1]), max_eq_right (by linarith [hτ.2])]
      dsimp [H_clamped]; rw [hclamp]
    rw [hconv_eq,
      causalConv_besselKernelK1_eq_integral_besselJRadial_mul_primitive c ξ t hH_clamped_cont,
      ← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ ?_
    dsimp only [K_outer, H_clamped]
    congr 2
    refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
    rw [uIcc_of_le (by linarith [ht'.2] : 0 ≤ t - t')] at hτ'
    rw [min_eq_right (by linarith [hτ'.2, ht'.1]), max_eq_right hτ'.1]
  rw [hlhs_expand, integral_integral_swap hK_int, ← integral_const_mul]
  have hcongr_t' : (∫ t', (1 / (2 * Real.pi : ℂ)) * (∫ ξ : ℝ, K_outer ξ t') ∂ν_t) =
      ∫ t', -(1 / (Real.pi : ℂ)) * ((1 / (t' : ℂ) ^ 2) *
        ∫ x' in (-c * t')..(c * t'),
          (Real.sqrt (c ^ 2 * t' ^ 2 - x' ^ 2) : ℂ) *
            spatialSecondDeriv v (x - x') (t - t')) ∂ν_t :=
    setIntegral_congr_fun measurableSet_Ioc fun t' ht' ↦ hslice_eq t' ht'
  rw [hcongr_t', integral_const_mul, ← intervalIntegral.integral_of_le ht, lightConeOp_def]

end Papers.arxiv_2506_11390

