module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit
   Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization
   of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications",
   arXiv:2505.08246, https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit Giloni,
Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization of Diffusion
Models through p-Laplace Analysis: Estimators, Bounds and Applications", arXiv:2505.08246 (v2),
https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2025-2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, Disclaimer
of Warranties and Limitation of Liability, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2505_08246.DiffusionScore

import PaperLib.Analysis.PseudodifferentialHyperbolic.AntiWickTaylor
import PaperLib.Probability.Kernel.DensityFilter
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Gaussian Convolution Regularity and Section 3.4 Density Normalization

This module formalizes the Gaussian-convolution regularity paragraph in Section 3.4 of
`arXiv:2505.08246v2` (lines 391–399):

* `inducedNoisyDensity`: the true probability density induced by Eq. (4)
  `x_t = √(1 - α) x_0 + √α ε` from an integrable nonnegative density `p₀`,
  `p_α(x) = ∫ p₀(y) 𝒩(x; √(1 - α) y, α I_d) dy = (1 - α)^{-d/2} (p₀(· / √(1 - α)) ⋆ G_α)(x)`.
  We prove it is `C^∞` smooth, strictly positive everywhere on `ℝ^d`, and integrates to `1`
  whenever `∫ p₀ = 1`.
* `paperWrittenConvolvedDensity`: the literal formula printed on lines 394–396,
  `√(1 - α) (p₀ ⋆ G_α)(x)`. We prove it is `C^∞` smooth and strictly positive, and establish
  `erratum_gaussianConvolvedDensity_not_unit_mass`, showing on the standard Gaussian density
  `p₀ = 𝒩(0, I_d)` at `α = 1 / 2` that its total integral is `√(1 / 2) ≠ 1` (so it does not
  define a probability density, whereas `inducedNoisyDensity` does).

## Main declarations

All declarations live in `namespace Papers.arxiv_2505_08246`:

* `inducedNoisyDensity`, `inducedNoisyDensity_eq_integral`, `inducedNoisyDensity_eq_convolution`,
  `contDiff_inducedNoisyDensity`, `inducedNoisyDensity_pos`, `integral_inducedNoisyDensity_eq_one`
* `paperWrittenConvolvedDensity`, `contDiff_paperWrittenConvolvedDensity`,
  `paperWrittenConvolvedDensity_pos`, `integral_paperWrittenConvolvedDensity_eq_sqrt_sub`,
  `erratum_gaussianConvolvedDensity_not_unit_mass`

## Source correspondence

* `jmiv_submission.tex`, Section 3.4 lines 391–399.
-/

public section

noncomputable section

open MeasureTheory Module ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Convolution ENNReal Topology

namespace Papers.arxiv_2505_08246

section GaussianConvolutionRegularity

variable {d : ℕ}

private lemma isFiniteMeasure_withDensity_ofReal {p₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ volume) :
    IsFiniteMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hp₀_int.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (p₀ y))

/-- The true marginal density induced by Eq. (4) `x_t = √(1 - α) x_0 + √α ε` from an integrable
nonnegative density `p₀` on `ℝ^d`:
`p_α(x) = ∫ p₀(y) 𝒩(x; √(1 - α) y, α I_d) dy`. -/
def inducedNoisyDensity (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  marginalNoisyPDF α (volume.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) x

/-- Definitional unfolding of `inducedNoisyDensity`. -/
theorem inducedNoisyDensity_def (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    inducedNoisyDensity α p₀ x =
      marginalNoisyPDF α (volume.withDensity fun y ↦ ENNReal.ofReal (p₀ y)) x := by rfl

/-- Integral formula `inducedNoisyDensity α p₀ x = ∫ y, p₀ y * forwardTransitionPDF α y x`
for any integrable almost-everywhere nonnegative density `p₀`. -/
theorem inducedNoisyDensity_eq_integral (α : ℝ) {p₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ volume) (hp₀_nonneg : 0 ≤ᵐ[volume] p₀)
    (x : EuclideanSpace ℝ (Fin d)) :
    inducedNoisyDensity α p₀ x = ∫ y, p₀ y * forwardTransitionPDF α y x := by
  rw [inducedNoisyDensity_def, marginalNoisyPDF_def,
    integral_withDensity_eq_integral_toReal_smul₀ hp₀_int.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp₀_nonneg] with y hy
  rw [ENNReal.toReal_ofReal hy, smul_eq_mul]

/-- The induced noisy density equals the canonical `MeasureTheory.convolution` of the rescaled
pushforward density `(1 - α)^{-d/2} p₀(· / √(1 - α))` with the isotropic Gaussian kernel
`G_α = 𝒩(0, α I_d)` for `0 < α < 1`. -/
theorem inducedNoisyDensity_eq_convolution {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume)
    (hp₀_nonneg : 0 ≤ᵐ[volume] p₀) (x : EuclideanSpace ℝ (Fin d)) :
    inducedNoisyDensity α p₀ x =
      ((fun z ↦ (1 - α) ^ (-(d : ℝ) / 2) * p₀ ((√(1 - α))⁻¹ • z))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)))) x := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc : 0 < √(1 - α) := Real.sqrt_pos.mpr h1α
  rw [inducedNoisyDensity_eq_integral α hp₀_int hp₀_nonneg x, convolution_def]
  have hchg := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦
      p₀ y * multivariateGaussianPDFReal (√(1 - α) • y)
        (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x)
    (R := (√(1 - α))⁻¹) (hR := (inv_pos.mpr hc).le)
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv] at hchg
  have hinv_eq : ((√(1 - α)) ^ d)⁻¹ = (1 - α) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul h1α.le, ← Real.rpow_neg h1α.le]
    congr 1; ring
  have hchg' : ∫ y, p₀ y * forwardTransitionPDF α y x =
      ((√(1 - α)) ^ d)⁻¹ *
        ∫ z, p₀ ((√(1 - α))⁻¹ • z) *
          multivariateGaussianPDFReal (√(1 - α) • ((√(1 - α))⁻¹ • z))
            (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
    have hmul := congrArg (fun r ↦ ((√(1 - α)) ^ d)⁻¹ * r) hchg
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hc d).ne', one_mul] at hmul
    simp_rw [forwardTransitionPDF_def]
    exact hmul.symm
  rw [hchg', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hsmul : √(1 - α) • ((√(1 - α))⁻¹ • z) = z := by
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hshift : multivariateGaussianPDFReal z (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - z) := by
    rw [multivariateGaussianPDFReal_smul_one_eq_heatKernel z hα x,
      multivariateGaussianPDFReal_smul_one_eq_heatKernel 0 hα (x - z), sub_zero]
  simp only [ContinuousLinearMap.mul_apply', hsmul, hshift, hinv_eq]
  ring

/-- The true induced noisy density `inducedNoisyDensity α p₀` is `C^∞` smooth on `ℝ^d` for any
`α > 0` and integrable density `p₀` (repaired Section 3.4 regularity claim). -/
theorem contDiff_inducedNoisyDensity {α : ℝ} (hα : 0 < α)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume) :
    ContDiff ℝ ∞ (inducedNoisyDensity α p₀) := by
  have := isFiniteMeasure_withDensity_ofReal hp₀_int
  exact contDiff_marginalNoisyPDF hα _

/-- The true induced noisy density `inducedNoisyDensity α p₀` is strictly positive everywhere on
`ℝ^d` for any `α > 0` and integrable nonnegative density `p₀` with `∫ p₀ > 0`. -/
theorem inducedNoisyDensity_pos {α : ℝ} (hα : 0 < α)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume)
    (hp₀_nonneg : 0 ≤ᵐ[volume] p₀) (hp₀_pos : 0 < ∫ y, p₀ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < inducedNoisyDensity α p₀ x := by
  let μ₀ := volume.withDensity fun y ↦ ENNReal.ofReal (p₀ y)
  have := isFiniteMeasure_withDensity_ofReal hp₀_int
  have hμ₀_ne : μ₀ ≠ 0 := by
    intro h0
    have h1 : μ₀ Set.univ = 0 := by rw [h0]; rfl
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp₀_int hp₀_nonneg, ENNReal.ofReal_eq_zero] at h1
    linarith
  exact marginalNoisyPDF_pos hα μ₀ hμ₀_ne x

/-- The true induced noisy density `inducedNoisyDensity α p₀` integrates to `1` whenever `p₀` is a
probability density (`∫ p₀ = 1`) and `0 < α < 1`. -/
theorem integral_inducedNoisyDensity_eq_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume)
    (hp₀_nonneg : 0 ≤ᵐ[volume] p₀) (hp₀_one : ∫ y, p₀ y = 1) :
    ∫ x, inducedNoisyDensity α p₀ x = 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc : 0 < √(1 - α) := Real.sqrt_pos.mpr h1α
  have hconv_eq : inducedNoisyDensity α p₀ =
      (fun z ↦ (1 - α) ^ (-(d : ℝ) / 2) * p₀ ((√(1 - α))⁻¹ • z))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    funext fun x ↦ inducedNoisyDensity_eq_convolution hα hα1 hp₀_int hp₀_nonneg x
  have hrescaled_int :
      Integrable (fun z ↦ (1 - α) ^ (-(d : ℝ) / 2) * p₀ ((√(1 - α))⁻¹ • z)) volume :=
    (hp₀_int.comp_smul (inv_pos.mpr hc).ne').const_mul _
  have hker_int :
      Integrable (multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ))) volume :=
    PaperLib.ProbabilityTheory.integrable_multivariateGaussianPDFReal 0
      (Matrix.PosDef.one.smul hα)
  rw [hconv_eq, MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hrescaled_int
    hker_int, ContinuousLinearMap.mul_apply',
    PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_eq_one 0
      (Matrix.PosDef.one.smul hα),
    mul_one, integral_const_mul,
    MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) p₀ (√(1 - α))⁻¹
      (hR := (inv_pos.mpr hc).le),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, hp₀_one, mul_one]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul h1α.le, ← Real.rpow_add h1α]
  have h0 : -(d : ℝ) / 2 + 1 / 2 * (d : ℝ) = 0 := by ring
  rw [h0, Real.rpow_zero]

/-- The literal convolution formula printed in Section 3.4 lines 393–397:
`√(1 - α) ∫ p₀(y) G_α(x - y) dy = √(1 - α) (p₀ ⋆ G_α)(x)`. -/
def paperWrittenConvolvedDensity (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(1 - α) *
    (p₀ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)))) x

/-- Definitional unfolding of `paperWrittenConvolvedDensity`. -/
theorem paperWrittenConvolvedDensity_def (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    paperWrittenConvolvedDensity α p₀ x =
      √(1 - α) *
        (p₀ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)))) x := by rfl

/-- The literal formula `paperWrittenConvolvedDensity α p₀` is `C^∞` smooth on `ℝ^d` for any
`α > 0` and integrable `p₀`. -/
theorem contDiff_paperWrittenConvolvedDensity {α : ℝ} (hα : 0 < α)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume) :
    ContDiff ℝ ∞ (paperWrittenConvolvedDensity α p₀) := by
  have heq : paperWrittenConvolvedDensity α p₀ = fun x ↦
      √(1 - α) * ∫ y, p₀ y *
        multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y) := by
    ext x; rw [paperWrittenConvolvedDensity_def, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
  rw [heq]
  have h1 : ContDiff ℝ ∞ fun x ↦
      ∫ y, p₀ y * multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y) := by
    rw [contDiff_infty]
    intro N
    have hker_cd : ∀ y : EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ∞ fun z ↦ TauCeti.heatKernel (α / 2) (z - y) :=
      fun y ↦ (TauCeti.contDiff_heatKernel (α / 2)).comp (contDiff_id.sub contDiff_const)
    have hderiv_eq : ∀ k : ℕ, ∀ y x : EuclideanSpace ℝ (Fin d),
        iteratedFDeriv ℝ k (fun z ↦ p₀ y * multivariateGaussianPDFReal 0
            (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (z - y)) x =
          p₀ y • iteratedFDeriv ℝ k (TauCeti.heatKernel (α / 2)) (x - y) := by
      intro k y x
      have hfun : (fun z ↦ p₀ y * multivariateGaussianPDFReal 0
            (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (z - y)) =
          fun z ↦ p₀ y • TauCeti.heatKernel (α / 2) (z - y) := by
        ext z
        rw [multivariateGaussianPDFReal_smul_one_eq_heatKernel 0 hα (z - y), sub_zero, smul_eq_mul]
      rw [hfun, iteratedFDeriv_const_smul_apply' ((hker_cd y).of_le (by simp)).contDiffAt,
        iteratedFDeriv_comp_sub]
    have hbound : ∀ k : ℕ, ∃ B : ℝ, ∀ y x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ k (fun z ↦
          p₀ y * multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (z - y)) x‖ ≤
          B * ‖p₀ y‖ := by
      intro k
      obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
        (E := EuclideanSpace ℝ (Fin d)) k
      refine ⟨|C| * (α / 2) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin d)) + k : ℝ) / 2), fun y x ↦ ?_⟩
      rw [hderiv_eq k y x, norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hC (α / 2) (half_pos hα) (x - y)
      have hexp : Real.exp (-‖x - y‖ ^ 2 / (8 * (α / 2))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have hrpow : 0 ≤ (α / 2) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin d)) + k : ℝ) / 2) :=
        Real.rpow_nonneg (half_pos hα).le _
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) hrpow) (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg C) hrpow)).trans_eq (mul_one _)))
    choose B hB using hbound
    refine TauCeti.Symbol.contDiff_integral (bound := fun k y ↦ B k * ‖p₀ y‖)
      (ae_of_all _ fun y ↦ (contDiff_const.mul
        ((contDiff_multivariateGaussianPDFReal_smul_one 0 hα).comp
          (contDiff_id.sub contDiff_const))).of_le (by simp))
      (fun k _ x ↦ ?_) (fun k _ ↦ hp₀_int.norm.const_mul (B k))
      (fun k _ ↦ ae_of_all _ fun y ↦ hB k y)
    have hfun : (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ p₀ y * multivariateGaussianPDFReal 0
          (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (z - y)) x) =
        fun y ↦ p₀ y • iteratedFDeriv ℝ k (TauCeti.heatKernel (α / 2)) (x - y) :=
      funext fun y ↦ hderiv_eq k y x
    rw [hfun]
    exact hp₀_int.aestronglyMeasurable.smul
      (((TauCeti.contDiff_heatKernel (α / 2) (k := ⊤)).continuous_iteratedFDeriv le_top).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact contDiff_const.mul h1

/-- For `0 < α < 1` and any integrable nonnegative `p₀` with `∫ p₀ > 0`,
`paperWrittenConvolvedDensity α p₀ x > 0` everywhere. -/
theorem paperWrittenConvolvedDensity_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume)
    (hp₀_nonneg : 0 ≤ᵐ[volume] p₀) (hp₀_pos : 0 < ∫ y, p₀ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < paperWrittenConvolvedDensity α p₀ x := by
  rw [paperWrittenConvolvedDensity_def, convolution_def]
  refine mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hα1)) ?_
  have hsupp_p₀ : 0 < volume (Function.support p₀) :=
    (integral_pos_iff_support_of_nonneg_ae hp₀_nonneg hp₀_int).mp hp₀_pos
  have hnonneg : 0 ≤ᵐ[volume] fun y ↦
      p₀ y * multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y) :=
    hp₀_nonneg.mono fun y hy ↦
      mul_nonneg hy (multivariateGaussianPDFReal_smul_one_pos 0 hα (x - y)).le
  have hint : Integrable (fun y ↦ p₀ y *
      multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y)) volume := by
    let C : ℝ := (2 * Real.pi * α) ^ (-(d : ℝ) / 2)
    have hker_cont : Continuous fun y ↦
        multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y) :=
      (contDiff_multivariateGaussianPDFReal_smul_one 0 hα).continuous.comp
        (continuous_const.sub continuous_id)
    refine (hp₀_int.mul_const C).mono'
      (hp₀_int.aestronglyMeasurable.mul hker_cont.aestronglyMeasurable) ?_
    filter_upwards [hp₀_nonneg] with y hy
    rw [Real.norm_of_nonneg
      (mul_nonneg hy (multivariateGaussianPDFReal_smul_one_pos 0 hα (x - y)).le)]
    exact mul_le_mul_of_nonneg_left (multivariateGaussianPDFReal_smul_one_le 0 hα (x - y)) hy
  simp only [ContinuousLinearMap.mul_apply']
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp_eq : Function.support (fun y ↦
      p₀ y * multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y)) =
      Function.support p₀ := by
    ext y; simp [(multivariateGaussianPDFReal_smul_one_pos 0 hα (x - y)).ne']
  rwa [hsupp_eq]

/-- Total integral of the literal Section 3.4 display formula `paperWrittenConvolvedDensity α p₀`:
`∫ x, √(1 - α) (p₀ ⋆ G_α)(x) dx = √(1 - α) ∫ p₀`. -/
theorem integral_paperWrittenConvolvedDensity_eq_sqrt_sub {α : ℝ} (hα : 0 < α)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ volume) :
    ∫ x, paperWrittenConvolvedDensity α p₀ x = √(1 - α) * ∫ y, p₀ y := by
  have hker_int :
      Integrable (multivariateGaussianPDFReal 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ))) volume :=
    PaperLib.ProbabilityTheory.integrable_multivariateGaussianPDFReal 0
      (Matrix.PosDef.one.smul hα)
  simp_rw [paperWrittenConvolvedDensity_def]
  rw [integral_const_mul, MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
    hp₀_int hker_int, ContinuousLinearMap.mul_apply',
    PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_eq_one 0
      (Matrix.PosDef.one.smul hα),
    mul_one]

/-- **Counterexample to the literal Section 3.4 density formula
(`\label{eq:gaussian_convolution_alpha}`, lines 394–396)**:
for the standard isotropic Gaussian probability density `p₀ = 𝒩(0, I_d)` (which is `C^∞`, strictly
positive, and satisfies `∫ p₀ = 1`) and `α = 1 / 2`, the printed formula
`√(1 - α) ∫ p₀(y) G_α(x - y) dy` integrates to `√(1 / 2) ≠ 1` (so it is not a probability density),
whereas the repaired `inducedNoisyDensity (1 / 2) p₀` integrates to `1`. -/
theorem erratum_gaussianConvolvedDensity_not_unit_mass (d : ℕ) :
    let p₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    (∫ y, p₀ y = 1) ∧
      (∫ x, paperWrittenConvolvedDensity (1 / 2) p₀ x = √(1 / 2)) ∧
      (∫ x, paperWrittenConvolvedDensity (1 / 2) p₀ x ≠ 1) ∧
      (∫ x, inducedNoisyDensity (1 / 2) p₀ x = 1) := by
  intro p₀
  have hp₀_int : Integrable p₀ volume :=
    PaperLib.ProbabilityTheory.integrable_multivariateGaussianPDFReal 0 Matrix.PosDef.one
  have hp₀_nonneg : 0 ≤ᵐ[volume] p₀ :=
    ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 1)
  have hp₀_one : ∫ y, p₀ y = 1 :=
    PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_eq_one 0 Matrix.PosDef.one
  have hwr : ∫ x, paperWrittenConvolvedDensity (1 / 2) p₀ x = √(1 / 2) := by
    rw [integral_paperWrittenConvolvedDensity_eq_sqrt_sub (by norm_num) hp₀_int, hp₀_one, mul_one]
    norm_num
  have hne : √(1 / 2 : ℝ) ≠ 1 := by
    intro h
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hp₀_one, hwr, hwr.symm ▸ hne,
    integral_inducedNoisyDensity_eq_one (by norm_num) (by norm_num) hp₀_int hp₀_nonneg hp₀_one⟩

end GaussianConvolutionRegularity

end Papers.arxiv_2505_08246

end
