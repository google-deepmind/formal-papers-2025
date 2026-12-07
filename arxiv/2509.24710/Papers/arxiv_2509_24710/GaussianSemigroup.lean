module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2509_24710.GaussianConvCalculus
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian Convolution Semigroup and Stochastic Process Laws

This module formalizes the Gaussian convolution semigroup, the identification of `g_γ` with the
canonical multivariate Gaussian law `N(0, γ I)`, and the distributional identity for the forward
noising process `X_σ = X_0 + N(0, σ² I)` on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Gaussian Convolution Semigroup**:
   - `Papers.«arxiv-2509.24710».gaussianDensity_conv_gaussianDensity`:
     `g_{γ₁} * g_{γ₂} = g_{γ₁ + γ₂}`.
   - `Papers.«arxiv-2509.24710».integrable_measureGaussianConv`: Bochner integrability of `p * g_γ`.
   - `Papers.«arxiv-2509.24710».measureGaussianConv_semigroup`:
     `(p * g_{γ₁}) * g_{γ₂} = p * g_{γ₁ + γ₂}`.
   - `Papers.«arxiv-2509.24710».score_measureGaussianConv_sqrt_add`:
     `S(p_σ * g_γ) = S(p_{√(σ² + γ)})`.
2. **Canonical Multivariate Gaussian Identification and Forward Process Law (`eq:psigma`)**:
   - `Papers.«arxiv-2509.24710».gaussianDensity_eq_multivariateGaussianPDFReal` and
     `Papers.«arxiv-2509.24710».densityMeasure_gaussianDensity_eq_multivariateGaussian`:
     `densityMeasure (gaussianDensity d γ) = multivariateGaussian 0 (γ • 1)`.
   - `map_add_prod_multivariateGaussian_eq_densityMeasure_measureGaussianConv`,
     `map_add_sigma_multivariateGaussian_eq_densityMeasure_measureGaussianConv`, and
     `Papers.«arxiv-2509.24710».law_add_gaussian_eq_densityMeasure_measureGaussianConv`:
     if `X₀ ~ p₀`, `Z ~ N(0, σ² I)`, and `X₀ ⟂ Z`, then `X₀ + Z` has density `p₀ * g_{σ²}`.

## Source correspondence

- `sec:background`, `eq:psigma` (lines 107–113):
  `gaussianDensity_eq_multivariateGaussianPDFReal`,
  `densityMeasure_gaussianDensity_eq_multivariateGaussian`,
  `map_add_prod_multivariateGaussian_eq_densityMeasure_measureGaussianConv`,
  `map_add_sigma_multivariateGaussian_eq_densityMeasure_measureGaussianConv`,
  `law_add_gaussian_eq_densityMeasure_measureGaussianConv`.
- `sec:implementation` (`eq:VE_trick`): `measureGaussianConv_semigroup`,
  `score_measureGaussianConv_sqrt_add`.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace

public section

noncomputable section

/-! ### 1. Gaussian convolution semigroup -/

private lemma gaussianConv_oneDim {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (a : ℝ) :
    ∫ t : ℝ,
        ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(a - t) ^ 2 / (2 * γ₁))) *
          ((2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / (2 * γ₂))) =
      (2 * Real.pi * (γ₁ + γ₂)) ^ (-(1 : ℝ) / 2) * Real.exp (-a ^ 2 / (2 * (γ₁ + γ₂))) := by
  have hγ₁₂ : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
  let b : ℝ := (γ₁ + γ₂) / (2 * γ₁ * γ₂)
  let c : ℝ := γ₂ / (γ₁ + γ₂) * a
  have hb : 0 < b := div_pos hγ₁₂ (mul_pos (mul_pos two_pos hγ₁) hγ₂)
  have hrew : (fun t : ℝ ↦
      ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(a - t) ^ 2 / (2 * γ₁))) *
        ((2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / (2 * γ₂)))) =
      fun t : ℝ ↦
        ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) *
          Real.exp (-a ^ 2 / (2 * (γ₁ + γ₂)))) * Real.exp (-b * (t - c) ^ 2) := by
    ext t
    have hexp : -(a - t) ^ 2 / (2 * γ₁) + (-t ^ 2 / (2 * γ₂)) =
        -a ^ 2 / (2 * (γ₁ + γ₂)) + -b * (t - c) ^ 2 := by
      dsimp only [b, c]
      have h1 : γ₁ ≠ 0 := hγ₁.ne'
      have h2 : γ₂ ≠ 0 := hγ₂.ne'
      have h12 : γ₁ + γ₂ ≠ 0 := hγ₁₂.ne'
      field_simp
      ring
    calc
      ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(a - t) ^ 2 / (2 * γ₁))) *
          ((2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / (2 * γ₂)))
        = (2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) *
            (Real.exp (-(a - t) ^ 2 / (2 * γ₁)) * Real.exp (-t ^ 2 / (2 * γ₂))) := by ring
      _ = (2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(a - t) ^ 2 / (2 * γ₁) + (-t ^ 2 / (2 * γ₂))) := by
          rw [← Real.exp_add]
      _ = ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) *
            Real.exp (-a ^ 2 / (2 * (γ₁ + γ₂)))) * Real.exp (-b * (t - c) ^ 2) := by
          rw [hexp, Real.exp_add]
          ring
  rw [hrew, integral_const_mul]
  have hshift : ∫ t : ℝ, Real.exp (-b * (t - c) ^ 2) = ∫ t : ℝ, Real.exp (-b * t ^ 2) := by
    convert integral_add_right_eq_self (μ := volume) (fun t : ℝ ↦ Real.exp (-b * t ^ 2)) (-c)
      using 2
  rw [hshift, integral_gaussian b]
  have hpi_b : Real.pi / b = 2 * Real.pi * γ₁ * γ₂ / (γ₁ + γ₂) := by
    dsimp only [b]
    have h12 : γ₁ + γ₂ ≠ 0 := hγ₁₂.ne'
    field_simp
  rw [hpi_b, Real.sqrt_eq_rpow]
  have hneg_half : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
  rw [hneg_half, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity)]
  have hcomm :
      ((2 * Real.pi * γ₁ * (2 * Real.pi * γ₂)) ^ (1 / 2 : ℝ))⁻¹ *
          Real.exp (-a ^ 2 / (2 * (γ₁ + γ₂))) *
          (2 * Real.pi * γ₁ * γ₂ / (γ₁ + γ₂)) ^ (1 / 2 : ℝ) =
      (((2 * Real.pi * γ₁ * (2 * Real.pi * γ₂)) ^ (1 / 2 : ℝ))⁻¹ *
          (2 * Real.pi * γ₁ * γ₂ / (γ₁ + γ₂)) ^ (1 / 2 : ℝ)) *
        Real.exp (-a ^ 2 / (2 * (γ₁ + γ₂))) := by
    ring
  rw [hcomm]
  congr 1
  have hpos1 : 0 < 2 * Real.pi * γ₁ * (2 * Real.pi * γ₂) := by positivity
  have hpos2 : 0 < 2 * Real.pi * γ₁ * γ₂ / (γ₁ + γ₂) := by positivity
  have hpos3 : 0 < 2 * Real.pi * (γ₁ + γ₂) := by positivity
  rw [← Real.inv_rpow hpos1.le, ← Real.mul_rpow (inv_nonneg.mpr hpos1.le) hpos2.le,
    ← Real.inv_rpow hpos3.le]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : γ₁ ≠ 0 := hγ₁.ne'
  have h2 : γ₂ ≠ 0 := hγ₂.ne'
  have h12 : γ₁ + γ₂ ≠ 0 := hγ₁₂.ne'
  field_simp

private lemma gaussianDensity_eq_prod {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ z =
      ∏ i : Fin d, ((2 * Real.pi * γ) ^ (-(1 : ℝ) / 2) * Real.exp (-(z i) ^ 2 / (2 * γ))) := by
  have hpiγ : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  rw [gaussianDensity_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast ((2 * Real.pi * γ) ^ (-(1 : ℝ) / 2)) d,
    ← Real.rpow_mul hpiγ.le, ← Real.exp_sum]
  congr 1
  · congr 1
    ring
  · congr 1
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_div,
      Finset.sum_neg_distrib]

/-- Convolution of two isotropic Gaussian densities satisfies `g_{γ₁} * g_{γ₂} = g_{γ₁ + γ₂}`. -/
theorem gaussianDensity_conv_gaussianDensity {d : ℕ} {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, gaussianDensity d γ₁ (x - y) * gaussianDensity d γ₂ y =
      gaussianDensity d (γ₁ + γ₂) x := by
  have hγ₁₂ : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  rw [← hmp.integral_comp']
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  have hprod : (fun y : Fin d → ℝ ↦
      gaussianDensity d γ₁ (x - WithLp.toLp 2 y) * gaussianDensity d γ₂ (WithLp.toLp 2 y)) =
      fun y : Fin d → ℝ ↦
        ∏ i : Fin d,
          ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(x i - y i) ^ 2 / (2 * γ₁))) *
          ((2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(y i) ^ 2 / (2 * γ₂))) := by
    ext y
    rw [gaussianDensity_eq_prod hγ₁, gaussianDensity_eq_prod hγ₂, ← Finset.prod_mul_distrib]
    rfl
  rw [hprod,
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun i (t : ℝ) ↦
        ((2 * Real.pi * γ₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(x i - t) ^ 2 / (2 * γ₁))) *
          ((2 * Real.pi * γ₂) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / (2 * γ₂)))),
    gaussianDensity_eq_prod hγ₁₂]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact gaussianConv_oneDim hγ₁ hγ₂ (x i)

/-- For any finite measure `p` and `γ > 0`, the measure-Gaussian convolution `p * g_γ` is Bochner
integrable with respect to Lebesgue measure on `ℝ^d`. -/
theorem integrable_measureGaussianConv {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) :
    Integrable (measureGaussianConv p γ) volume := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianDensity d γ (q.1 - q.2)) :=
    (continuous_gaussianDensity hγ).comp (continuous_fst.sub continuous_snd)
  have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianDensity d γ (q.1 - q.2)) (volume.prod p) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
    · exact (integrable_gaussianDensity d hγ).comp_sub_right z
    · have heval : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫ y, ‖gaussianDensity d γ (y - z)‖) = fun _ ↦ (1 : ℝ) := by
        ext z
        simp_rw [Real.norm_of_nonneg (gaussianDensity_nonneg hγ _)]
        have hshift : ∫ y, gaussianDensity d γ (y - z) = ∫ y, gaussianDensity d γ y := by
          simpa [sub_eq_add_neg] using
            integral_add_right_eq_self (μ := volume) (fun y ↦ gaussianDensity d γ y) (-z)
        rw [hshift, integral_gaussianDensity d hγ]
      rw [heval]
      exact integrable_const (1 : ℝ)
  exact hprod.integral_prod_left

/-- Semigroup property for measure-Gaussian convolution (`eq:psigma`, line 206):
`(p * g_{γ₁}) * g_{γ₂} = p * g_{γ₁ + γ₂}` for any finite measure `p` and `γ₁, γ₂ > 0`. -/
theorem measureGaussianConv_semigroup {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, measureGaussianConv p γ₁ y * gaussianDensity d γ₂ (x - y) =
      measureGaussianConv p (γ₁ + γ₂) x := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianDensity d γ₁ (q.1 - q.2) * gaussianDensity d γ₂ (x - q.1)) :=
    ((continuous_gaussianDensity hγ₁).comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_gaussianDensity hγ₂).comp (continuous_const.sub continuous_fst))
  have hint : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianDensity d γ₁ (q.1 - q.2) * gaussianDensity d γ₂ (x - q.1)) (volume.prod p) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
    · have hmul : (fun y : EuclideanSpace ℝ (Fin d) ↦
          gaussianDensity d γ₁ (y - z) * gaussianDensity d γ₂ (x - y)) =
          fun y ↦ gaussianDensity d γ₂ (x - y) * gaussianDensity d γ₁ (y - z) := by
        ext y
        exact mul_comm _ _
      rw [hmul]
      refine ((integrable_gaussianDensity d hγ₁).comp_sub_right z).bdd_mul
        (c := (2 * Real.pi * γ₂) ^ (-(d : ℝ) / 2))
        (((continuous_gaussianDensity hγ₂).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (gaussianDensity_nonneg hγ₂ _)]
      exact gaussianDensity_le_peak hγ₂ _
    · have heval : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ∫ y, ‖gaussianDensity d γ₁ (y - z) * gaussianDensity d γ₂ (x - y)‖) =
          fun z ↦ gaussianDensity d (γ₁ + γ₂) (x - z) := by
        ext z
        have hnonneg : ∀ y, 0 ≤ gaussianDensity d γ₁ (y - z) * gaussianDensity d γ₂ (x - y) :=
          fun y ↦ mul_nonneg (gaussianDensity_nonneg hγ₁ _) (gaussianDensity_nonneg hγ₂ _)
        simp_rw [Real.norm_of_nonneg (hnonneg _), mul_comm (gaussianDensity d γ₁ _)]
        have hshift : ∫ y, gaussianDensity d γ₂ (x - y) * gaussianDensity d γ₁ (y - z) =
            ∫ y, gaussianDensity d γ₂ ((x - z) - y) * gaussianDensity d γ₁ y := by
          convert integral_add_right_eq_self (μ := volume)
            (fun y ↦ gaussianDensity d γ₂ ((x - z) - y) * gaussianDensity d γ₁ y) (-z) using 2
          ext y
          congr 1
          abel_nf
        rw [hshift, gaussianDensity_conv_gaussianDensity hγ₂ hγ₁ (x - z), add_comm γ₂ γ₁]
      rw [heval]
      exact integrable_gaussianDensity_sub p (add_pos hγ₁ hγ₂) x
  calc
    ∫ y, measureGaussianConv p γ₁ y * gaussianDensity d γ₂ (x - y)
      = ∫ y, (∫ z, gaussianDensity d γ₁ (y - z) * gaussianDensity d γ₂ (x - y) ∂p) := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [measureGaussianConv_def, ← integral_mul_const]
    _ = ∫ z, (∫ y, gaussianDensity d γ₁ (y - z) * gaussianDensity d γ₂ (x - y)) ∂p :=
        integral_integral_swap hint
    _ = ∫ z, gaussianDensity d (γ₁ + γ₂) (x - z) ∂p := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        simp_rw [mul_comm (gaussianDensity d γ₁ _)]
        have hshift : ∫ y, gaussianDensity d γ₂ (x - y) * gaussianDensity d γ₁ (y - z) =
            ∫ y, gaussianDensity d γ₂ ((x - z) - y) * gaussianDensity d γ₁ y := by
          convert integral_add_right_eq_self (μ := volume)
            (fun y ↦ gaussianDensity d γ₂ ((x - z) - y) * gaussianDensity d γ₁ y) (-z) using 2
          ext y
          congr 1
          abel_nf
        rw [hshift, gaussianDensity_conv_gaussianDensity hγ₂ hγ₁ (x - z), add_comm γ₂ γ₁]
    _ = measureGaussianConv p (γ₁ + γ₂) x := rfl

/-- Score semigroup identity from Section 4 (`sec:implementation`, line 206):
`S(p_σ * g_γ)(x) = S(p_{√(σ² + γ)})(x)` where `p_σ = p * g_{σ²}`. -/
theorem score_measureGaussianConv_sqrt_add {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p] {σ γ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    score (measureGaussianConv (densityMeasure (measureGaussianConv p (σ ^ 2))) γ) x =
      score (measureGaussianConv p (Real.sqrt (σ ^ 2 + γ) ^ 2)) x := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hnonneg : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ measureGaussianConv p (σ ^ 2) y :=
    fun y ↦ integral_nonneg fun z ↦ gaussianDensity_nonneg hσ2 (y - z)
  have hint : Integrable (measureGaussianConv p (σ ^ 2)) volume :=
    integrable_measureGaussianConv p hσ2
  have hfn : measureGaussianConv (densityMeasure (measureGaussianConv p (σ ^ 2))) γ =
      measureGaussianConv p (Real.sqrt (σ ^ 2 + γ) ^ 2) := by
    ext y
    rw [measureGaussianConv_densityMeasure hnonneg hint hγ y, functionGaussianConv_def,
      measureGaussianConv_semigroup p hσ2 hγ y, Real.sq_sqrt (by positivity)]
  rw [hfn]

/-! ### 2. Canonical multivariate Gaussian identification and forward process law (`eq:psigma`) -/

/-- For `γ > 0`, the isotropic Gaussian density `gaussianDensity d γ` equals
`TauCeti.Probability.multivariateGaussianPDFReal 0 (γ • 1)`. -/
theorem gaussianDensity_eq_multivariateGaussianPDFReal {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    gaussianDensity d γ =
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d))
        (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext x
  rw [gaussianDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hdet : (γ • (1 : Matrix (Fin d) (Fin d) ℝ)).det = γ ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hinv : (γ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, mul_inv_cancel₀ hγ.ne', one_smul]
  have hrpow : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (γ • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) := by
    rw [hdet, Fintype.card_fin, ← Real.rpow_natCast γ d, ← Real.rpow_mul hγ.le,
      show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity) hγ.le]
  have hquad : -‖x‖ ^ 2 / (2 * γ) =
      -inner ℝ (x - 0) (Matrix.toEuclideanLin (γ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ (x - 0)) /
        2 := by
    rw [hinv, sub_zero]
    have hlin : Matrix.toEuclideanLin (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) x = γ⁻¹ • x := by
      rw [map_smul, Matrix.toLpLin_one]
      rfl
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hrpow, hquad]

/-- For `γ > 0`, `densityMeasure (gaussianDensity d γ)` coincides with the canonical multivariate
Gaussian law `ProbabilityTheory.multivariateGaussian 0 (γ • 1)`. -/
theorem densityMeasure_gaussianDensity_eq_multivariateGaussian {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    densityMeasure (gaussianDensity d γ) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianDensity_eq_multivariateGaussianPDFReal hγ, densityMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hγ) 0,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- Distributional identity for adding independent isotropic Gaussian noise (`eq:psigma`):
the pushforward of `p₀ ⊗ N(0, γ I)` under `(y, z) ↦ y + z` equals `densityMeasure (p₀ * g_γ)`. -/
theorem map_add_prod_multivariateGaussian_eq_densityMeasure_measureGaussianConv {d : ℕ}
    (p₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p₀] {γ : ℝ} (hγ : 0 < γ) :
    (p₀.prod (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (γ • (1 : Matrix (Fin d) (Fin d) ℝ)))).map (fun q ↦ q.1 + q.2) =
      densityMeasure (measureGaussianConv p₀ γ) := by
  rw [← densityMeasure_gaussianDensity_eq_multivariateGaussian hγ]
  have : IsProbabilityMeasure (densityMeasure (gaussianDensity d γ)) :=
    (isPositiveDensity_gaussianDensity d hγ).isProbabilityMeasure_densityMeasure
  have hadd_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 + q.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hgd_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gaussianDensity d γ x)) :=
    ((continuous_gaussianDensity hγ).measurable).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hadd_meas hs,
    Measure.prod_apply (hadd_meas hs)]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      densityMeasure (gaussianDensity d γ)
          (Prod.mk y ⁻¹' ((fun q ↦ q.1 + q.2) ⁻¹' s)) =
        ∫⁻ x in s, ENNReal.ofReal (gaussianDensity d γ (x - y)) := by
    intro y
    have hpre : MeasurableSet (Prod.mk y ⁻¹' ((fun q ↦ q.1 + q.2) ⁻¹' s)) :=
      measurable_prodMk_left (hadd_meas hs)
    rw [densityMeasure_apply (gaussianDensity d γ) hpre, ← lintegral_indicator hpre]
    have hshift :
        ∫⁻ z, (Prod.mk y ⁻¹' ((fun q ↦ q.1 + q.2) ⁻¹' s)).indicator
            (fun z ↦ ENNReal.ofReal (gaussianDensity d γ z)) z =
          ∫⁻ x, s.indicator (fun x ↦ ENNReal.ofReal (gaussianDensity d γ (x - y))) x := by
      have harg : (fun z : EuclideanSpace ℝ (Fin d) ↦
            (Prod.mk y ⁻¹' ((fun q ↦ q.1 + q.2) ⁻¹' s)).indicator
              (fun z ↦ ENNReal.ofReal (gaussianDensity d γ z)) z) =
          fun z ↦ s.indicator (fun x ↦ ENNReal.ofReal (gaussianDensity d γ (x - y))) (z + y) := by
        ext z
        by_cases hz : y + z ∈ s
        · simp [hz, add_comm z y]
        · simp [hz, add_comm z y]
      rw [harg]
      exact lintegral_add_right_eq_self
        (fun x ↦ s.indicator (fun x ↦ ENNReal.ofReal (gaussianDensity d γ (x - y))) x) y
    rw [hshift, lintegral_indicator hs]
  simp_rw [hinner]
  have hswap :
      ∫⁻ y, (∫⁻ x in s, ENNReal.ofReal (gaussianDensity d γ (x - y))) ∂p₀ =
        ∫⁻ x in s, (∫⁻ y, ENNReal.ofReal (gaussianDensity d γ (x - y)) ∂p₀) := by
    have hmeas_fn : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussianDensity d γ (q.1 - q.2))) :=
      hgd_meas.comp (measurable_fst.sub measurable_snd)
    exact (lintegral_lintegral_swap hmeas_fn.aemeasurable).symm
  rw [hswap]
  have heval : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫⁻ y, ENNReal.ofReal (gaussianDensity d γ (x - y)) ∂p₀) =
        ENNReal.ofReal (measureGaussianConv p₀ γ x) := by
    intro x
    rw [measureGaussianConv_def, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussianDensity_sub p₀ hγ x)
      (Eventually.of_forall fun y ↦ gaussianDensity_nonneg hγ (x - y))]
  simp_rw [heval]
  rw [densityMeasure_apply (measureGaussianConv p₀ γ) hs]

/-- Variance-parameterized form of `eq:psigma` (`σ > 0`):
pushforward of `p₀ ⊗ N(0, σ² I)` under `(y, z) ↦ y + z` equals `densityMeasure (p₀ * g_{σ²})`. -/
theorem map_add_sigma_multivariateGaussian_eq_densityMeasure_measureGaussianConv {d : ℕ}
    (p₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p₀] {σ : ℝ} (hσ : 0 < σ) :
    (p₀.prod (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).map (fun q ↦ q.1 + q.2) =
      densityMeasure (measureGaussianConv p₀ (σ ^ 2)) :=
  map_add_prod_multivariateGaussian_eq_densityMeasure_measureGaussianConv p₀ (sq_pos_of_pos hσ)

/-- Forward noising process law (`sec:background`, `eq:psigma`, lines 107–113):
for independent `X₀ ~ p₀` and `Z ~ N(0, σ² I)` (`σ > 0`), the random variable `X_σ = X₀ + Z`
has law `densityMeasure (p₀ * g_{σ²})`. -/
theorem law_add_gaussian_eq_densityMeasure_measureGaussianConv {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ Z : Ω → EuclideanSpace ℝ (Fin d)}
    {p₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure p₀]
    {σ : ℝ} (hσ : 0 < σ)
    (hX₀ : ProbabilityTheory.HasLaw X₀ p₀ P)
    (hZ : ProbabilityTheory.HasLaw Z
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : ProbabilityTheory.IndepFun X₀ Z P) :
    P.map (fun ω ↦ X₀ ω + Z ω) = densityMeasure (measureGaussianConv p₀ (σ ^ 2)) := by
  have hprod : ProbabilityTheory.HasLaw (fun ω ↦ (X₀ ω, Z ω))
      (p₀.prod (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX₀ hZ).mp hind
  have hadd_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 + q.2) :=
    (continuous_fst.add continuous_snd).measurable
  rw [((ProbabilityTheory.hasLaw_map hadd_meas.aemeasurable).fun_comp hprod).map_eq]
  exact map_add_sigma_multivariateGaussian_eq_densityMeasure_measureGaussianConv p₀ hσ

end

end

end Papers.arxiv_2509_24710
