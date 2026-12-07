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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Extended Score and Diffusion Background

This module formalizes the score-based diffusion background and the definition of the extended
score on `EuclideanSpace ℝ (Fin d)`, together with explicit evaluations for isotropic Gaussian
densities and Dirac delta measures.

## Main declarations

- `Papers.«arxiv-2509.24710».gaussianDensity`: isotropic centered Gaussian density
  `g_γ(x) = (2πγ)^(-d/2) exp(-‖x‖² / (2γ))`.
- `Papers.«arxiv-2509.24710».weightedGaussianDensity`: weighted Gaussian density
  `h_γ(x) = (‖x‖² / γ) g_γ(x)`.
- `Papers.«arxiv-2509.24710».IsPositiveDensity`: predicate for positive `C¹` probability densities
  on `ℝ^d`.
- `Papers.«arxiv-2509.24710».densityMeasure`: measure `volume.withDensity (ENNReal.ofReal ∘ p)`
  associated to a density function `p`.
- `Papers.«arxiv-2509.24710».score`: the score operator `S(p)(x) = ∇_x log p(x)`, with continuity
  `Papers.«arxiv-2509.24710».IsPositiveDensity.continuous_score` on `P(ℝ^d)`.
- `Papers.«arxiv-2509.24710».not_continuousAt_extension_of_tendsto_gaussianDensity`: discontinuity
  at `δ_0` of any score extension for any topology in which `g_γ → δ_0` as `γ → 0⁺`.
- `Papers.«arxiv-2509.24710».denoiser`: the denoiser function `D(x, σ) = σ² S(p)(x) + x`.
- `Papers.«arxiv-2509.24710».measureGaussianConv` and
  `Papers.«arxiv-2509.24710».functionGaussianConv`: convolution `p * g_γ` of a measure or
  density function with the isotropic Gaussian kernel `g_γ`.
- `Papers.«arxiv-2509.24710».regularizedExtendedScore`: the regularized extended score operator
  `H_γ(p)(x) = (1 + γ) S(p * g_γ)(x) + γ (d/dγ) S(p * g_γ)(x)`.
- `Papers.«arxiv-2509.24710».HasExtendedScore` and `Papers.«arxiv-2509.24710».extendedScore`:
  existence predicate `\widetilde{M}(ℝ^d)` and limit operator
  `H_0(p)(x) = lim_{γ → 0⁺} H_γ(p)(x)`.
- `Papers.«arxiv-2509.24710».regularizedExtendedScore_dirac`,
  `Papers.«arxiv-2509.24710».hasExtendedScore_dirac`,
  `Papers.«arxiv-2509.24710».extendedScore_dirac`, and
  `Papers.«arxiv-2509.24710».extendedScore_dirac_zero_eq_score_gaussianDensity_one`: evaluation of
  the regularized and limiting extended score on a Dirac delta measure and the identity
  `H_0 δ = S g_1`.

## Source correspondence

- `sec:background`, `eq:psigma`, `eq_pfODE`: `gaussianDensity`, `IsPositiveDensity`, `score`,
  `IsPositiveDensity.continuous_score`, `denoiser`, `measureGaussianConv`.
- `sec:concept`, `def:exScore`: `regularizedExtendedScore`, `HasExtendedScore`, `extendedScore`,
  `regularizedExtendedScore_dirac`, `regularizedExtendedScore_dirac_zero`,
  `hasExtendedScore_dirac`, `extendedScore_dirac`, `extendedScore_dirac_zero`,
  `extendedScore_dirac_zero_eq_score_gaussianDensity_one`, `score_gaussianDensity`,
  `tendsto_norm_score_gaussianDensity_atTop`,
  `not_continuousAt_extension_of_tendsto_gaussianDensity`.
- `sec:proofs`: `weightedGaussianDensity`, `gradient_gaussianDensity_apply`,
  `hasDerivAt_gaussianDensity_gamma`, `deriv_gaussianDensity_gamma`,
  `regularizedExtendedScore_eq_add_deriv_smul`.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

@[expose] public section

noncomputable section

/-! ### Isotropic Gaussian density `g_γ` and weighted density `h_γ` -/

/-- Isotropic centered Gaussian density `g_γ(x) = (2πγ)^(-d/2) exp(-‖x‖² / (2γ))` on
`EuclideanSpace ℝ (Fin d)` with variance parameter `γ`. -/
def gaussianDensity (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * γ))

theorem gaussianDensity_def (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ x =
      (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * γ)) :=
  rfl

/-- Weighted isotropic Gaussian density `h_γ(x) = (‖x‖² / γ) g_γ(x)` on
`EuclideanSpace ℝ (Fin d)`. -/
def weightedGaussianDensity (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ ^ 2 / γ) * gaussianDensity d γ x

theorem weightedGaussianDensity_def (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedGaussianDensity d γ x = (‖x‖ ^ 2 / γ) * gaussianDensity d γ x :=
  rfl

/-- For `γ > 0`, the isotropic Gaussian density `g_γ(x)` is strictly positive everywhere. -/
theorem gaussianDensity_pos {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianDensity d γ x := by
  rw [gaussianDensity_def]
  have hpi : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  exact mul_pos (Real.rpow_pos_of_pos hpi _) (Real.exp_pos _)

/-- For `γ > 0`, the isotropic Gaussian density `g_γ(x)` is nonnegative everywhere. -/
theorem gaussianDensity_nonneg {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianDensity d γ x :=
  (gaussianDensity_pos hγ x).le

/-- For `γ > 0`, the isotropic Gaussian density `g_γ(x)` is nonzero everywhere. -/
theorem gaussianDensity_ne_zero {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ x ≠ 0 :=
  (gaussianDensity_pos hγ x).ne'

@[simp]
theorem gaussianDensity_neg (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ (-x) = gaussianDensity d γ x := by
  simp [gaussianDensity_def]

/-- The isotropic Gaussian kernel is symmetric in differences: `g_γ(x - y) = g_γ(y - x)`. -/
theorem gaussianDensity_sub_comm (d : ℕ) (γ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ (x - y) = gaussianDensity d γ (y - x) := by
  rw [← gaussianDensity_neg, neg_sub]

/-- For `γ > 0`, the isotropic Gaussian density `g_γ(x)` is bounded above by its peak value
`(2πγ)^(-d/2)` at the origin. -/
theorem gaussianDensity_le_peak {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d γ x ≤ (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) := by
  rw [gaussianDensity_def]
  have hpi : 0 ≤ (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) := by
    have : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
    exact (Real.rpow_pos_of_pos this _).le
  have hexp : Real.exp (-‖x‖ ^ 2 / (2 * γ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (by positivity)
  exact mul_le_of_le_one_right hpi hexp

private lemma hasDerivAt_comp_hasGradientAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ} {c : ℝ}
    (hφ : HasDerivAt φ c (f x)) (hf : HasGradientAt f g x) :
    HasGradientAt (fun y ↦ φ (f y)) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hφ.comp_hasFDerivAt x hf).congr_fderiv ?_
  ext v
  simp

private lemma hasGradientAt_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
  ext v
  simp

/-- The spatial gradient of the isotropic Gaussian density `g_γ` at `x` is `-(γ⁻¹ g_γ(x)) • x`. -/
theorem hasGradientAt_gaussianDensity {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (gaussianDensity d γ) (-(γ⁻¹ * gaussianDensity d γ x) • x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / (2 * γ)) (-1 / (2 * γ)) (‖x‖ ^ 2) := by
    simpa [neg_div] using ((hasDerivAt_id (‖x‖ ^ 2)).neg.div_const (2 * γ))
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / (2 * γ)))
      (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * (-1 / (2 * γ))) (‖x‖ ^ 2) :=
    h1.exp
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-t / (2 * γ)))
      ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
        (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * (-1 / (2 * γ)))) (‖x‖ ^ 2) :=
    h2.const_mul _
  have h4 := hasDerivAt_comp_hasGradientAt h3 (hasGradientAt_norm_sq x)
  have hfun : gaussianDensity d γ =
      fun y ↦ (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * γ)) :=
    funext fun y ↦ gaussianDensity_def d γ y
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  refine h4.hasFDerivAt.congr_fderiv ?_
  rw [smul_smul]
  congr 2
  have hγ0 : γ ≠ 0 := hγ.ne'
  field_simp

/-- For `γ > 0`, the isotropic Gaussian density `g_γ` is differentiable on `ℝ^d`. -/
theorem differentiable_gaussianDensity {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Differentiable ℝ (gaussianDensity d γ) :=
  fun x ↦ (hasGradientAt_gaussianDensity hγ x).differentiableAt

/-- For `γ > 0`, the isotropic Gaussian density `g_γ` is continuous on `ℝ^d`. -/
theorem continuous_gaussianDensity {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Continuous (gaussianDensity d γ) :=
  (differentiable_gaussianDensity hγ).continuous

/-- Explicit formula for the spatial gradient `∇ g_γ(x) = -(γ⁻¹ g_γ(x)) • x`. -/
theorem gradient_gaussianDensity {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gaussianDensity d γ) x = -(γ⁻¹ * gaussianDensity d γ x) • x :=
  (hasGradientAt_gaussianDensity hγ x).gradient

/-- Coordinate formula `(∇ g_γ(x))_i = -(x_i / γ) g_γ(x)` for the partial derivatives of the
isotropic Gaussian density. -/
theorem gradient_gaussianDensity_apply {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient (gaussianDensity d γ) x i = -(x i / γ) * gaussianDensity d γ x := by
  rw [gradient_gaussianDensity hγ x, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Derivative of the isotropic Gaussian density `g_γ(x)` with respect to the variance parameter
`γ > 0`: `(d/dγ) g_γ(x) = (1 / (2γ)) (h_γ(x) - d g_γ(x))`. -/
theorem hasDerivAt_gaussianDensity_gamma {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ gaussianDensity d t x)
      ((1 / (2 * γ)) * (weightedGaussianDensity d γ x - (d : ℝ) * gaussianDensity d γ x)) γ := by
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hpiγ : 0 < 2 * Real.pi * γ := mul_pos hpi hγ
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) γ := by
    simpa using (hasDerivAt_id γ).const_mul (2 * Real.pi)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * t) ^ (-(d : ℝ) / 2))
      ((-(d : ℝ) / 2) * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2 - 1) * (2 * Real.pi)) γ := by
    have := hlin.rpow_const (p := -(d : ℝ) / 2) (Or.inl hpiγ.ne')
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 γ := by
    simpa using (hasDerivAt_id γ).const_mul (2 : ℝ)
  have h2γ_ne : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ.ne'
  have hquot : HasDerivAt (fun t : ℝ ↦ -‖x‖ ^ 2 / (2 * t))
      (-(-‖x‖ ^ 2 * 2) / (2 * γ) ^ 2) γ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_const γ (-‖x‖ ^ 2)).fun_div h2t h2γ_ne
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-‖x‖ ^ 2 / (2 * t)))
      (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * (-(-‖x‖ ^ 2 * 2) / (2 * γ) ^ 2)) γ :=
    hquot.exp
  have hmul := hrpow.fun_mul hexp
  have hrpow_sub : (2 * Real.pi * γ) ^ (-(d : ℝ) / 2 - 1) * (2 * Real.pi) =
      (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * γ⁻¹ := by
    rw [Real.rpow_sub hpiγ, Real.rpow_one, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hpi.ne', mul_one]
  have hfun : (fun t ↦ gaussianDensity d t x) =
      fun t ↦ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t)) :=
    funext fun t ↦ gaussianDensity_def d t x
  rw [hfun]
  refine hmul.congr_deriv ?_
  rw [weightedGaussianDensity_def, gaussianDensity_def]
  have hγ0 : γ ≠ 0 := hγ.ne'
  calc
    (-(d : ℝ) / 2) * (2 * Real.pi * γ) ^ (-(d : ℝ) / 2 - 1) * (2 * Real.pi) *
          Real.exp (-‖x‖ ^ 2 / (2 * γ)) +
        (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * (-(-‖x‖ ^ 2 * 2) / (2 * γ) ^ 2))
      = (-(d : ℝ) / 2) * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2 - 1) * (2 * Real.pi)) *
          Real.exp (-‖x‖ ^ 2 / (2 * γ)) +
        (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * (-(-‖x‖ ^ 2 * 2) / (2 * γ) ^ 2)) := by
      ring
    _ = (-(d : ℝ) / 2) * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * γ⁻¹) *
          Real.exp (-‖x‖ ^ 2 / (2 * γ)) +
        (2 * Real.pi * γ) ^ (-(d : ℝ) / 2) *
          (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * (-(-‖x‖ ^ 2 * 2) / (2 * γ) ^ 2)) := by
      rw [hrpow_sub]
    _ = (1 / (2 * γ)) *
        (‖x‖ ^ 2 / γ * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * γ))) -
          (d : ℝ) * ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * γ)))) := by
      field_simp
      ring

/-- Explicit formula for `deriv (fun t ↦ gaussianDensity d t x) γ` for `γ > 0`. -/
theorem deriv_gaussianDensity_gamma {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun t ↦ gaussianDensity d t x) γ =
      (1 / (2 * γ)) * (weightedGaussianDensity d γ x - (d : ℝ) * gaussianDensity d γ x) :=
  (hasDerivAt_gaussianDensity_gamma hγ x).deriv

/-! ### Positive `C¹` densities `P(ℝ^d)`, score operator `S`, and denoiser `D` -/

/-- The class `P(ℝ^d)` of positive `C¹` probability densities on `EuclideanSpace ℝ (Fin d)`:
continuously differentiable functions integrating to `1` that are strictly positive everywhere. -/
def IsPositiveDensity {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 p ∧ (∫ x, p x = 1) ∧ ∀ x, 0 < p x

theorem isPositiveDensity_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPositiveDensity p ↔ ContDiff ℝ 1 p ∧ (∫ x, p x = 1) ∧ ∀ x, 0 < p x :=
  Iff.rfl

theorem IsPositiveDensity.contDiff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : ContDiff ℝ 1 p :=
  hp.1

theorem IsPositiveDensity.integral_eq_one {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : ∫ x, p x = 1 :=
  hp.2.1

theorem IsPositiveDensity.pos {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) : 0 < p x :=
  hp.2.2 x

theorem IsPositiveDensity.nonneg {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ p x :=
  (hp.pos x).le

theorem IsPositiveDensity.ne_zero {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) : p x ≠ 0 :=
  (hp.pos x).ne'

theorem IsPositiveDensity.differentiable {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : Differentiable ℝ p :=
  hp.contDiff.differentiable_one

theorem IsPositiveDensity.differentiableAt {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ p x :=
  hp.differentiable x

theorem IsPositiveDensity.continuous {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : Continuous p :=
  hp.contDiff.continuous

/-- Every `p ∈ P(ℝ^d)` is Bochner integrable with respect to Lebesgue measure on `ℝ^d`. -/
theorem IsPositiveDensity.integrable {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : Integrable p volume := by
  by_contra hnot
  have hzero : ∫ x, p x = 0 := integral_undef hnot
  linarith [hp.integral_eq_one]

/-- The measure `p(A) = ∫_A p(x) dx` on `EuclideanSpace ℝ (Fin d)` associated with a real-valued
density function `p`. -/
def densityMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (p x))

theorem densityMeasure_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
  rfl

theorem densityMeasure_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    densityMeasure p s = ∫⁻ x in s, ENNReal.ofReal (p x) :=
  withDensity_apply _ hs

/-- If `p ∈ P(ℝ^d)` is a positive `C¹` probability density, then `densityMeasure p` is a
probability measure on `ℝ^d`. -/
theorem IsPositiveDensity.isProbabilityMeasure_densityMeasure {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p) :
    IsProbabilityMeasure (densityMeasure p) := by
  constructor
  rw [densityMeasure_apply p MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (Eventually.of_forall hp.nonneg),
    hp.integral_eq_one, ENNReal.ofReal_one]

/-- The score operator `S(p)(x) = ∇_x log p(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def score {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ Real.log (p y)) x

theorem score_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    score p x = gradient (fun y ↦ Real.log (p y)) x :=
  rfl

/-- Chain rule for the gradient of `log ∘ p` at a point `x` where `p x ≠ 0`. -/
theorem hasGradientAt_log_comp {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hp : HasGradientAt p g x) (hne : p x ≠ 0) :
    HasGradientAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • g) x :=
  hasDerivAt_comp_hasGradientAt (Real.hasDerivAt_log hne) hp

/-- At any point `x` where `p` is differentiable and nonzero, `S(p)(x) = (p x)⁻¹ • ∇ p(x)`. -/
theorem score_eq_inv_smul_gradient {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) (hne : p x ≠ 0) :
    score p x = (p x)⁻¹ • gradient p x :=
  (hasGradientAt_log_comp hp.hasGradientAt hne).gradient

/-- For any positive `C¹` density `p ∈ P(ℝ^d)`, `S(p)(x) = (p x)⁻¹ • ∇ p(x)`. -/
theorem IsPositiveDensity.score_apply {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) :
    score p x = (p x)⁻¹ • gradient p x :=
  score_eq_inv_smul_gradient (hp.differentiableAt x) (hp.ne_zero x)

/-- For any positive `C¹` density `p ∈ P(ℝ^d)`, its score `S(p) = ∇ log p` is continuous on
`ℝ^d`. -/
theorem IsPositiveDensity.continuous_score {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) : Continuous (score p) := by
  have hgrad : Continuous (gradient p) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hp.contDiff.continuous_fderiv one_ne_zero)
  have hEq : score p = fun x ↦ (p x)⁻¹ • gradient p x := funext hp.score_apply
  rw [hEq]
  exact (hp.continuous.inv₀ hp.ne_zero).smul hgrad

/-- The score of the isotropic Gaussian density `g_γ` with variance `γ > 0` is
`S(g_γ)(x) = -γ⁻¹ • x`. -/
theorem score_gaussianDensity {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    score (gaussianDensity d γ) x = -(γ⁻¹ • x) := by
  rw [score_eq_inv_smul_gradient (differentiable_gaussianDensity hγ x)
      (gaussianDensity_ne_zero hγ x),
    gradient_gaussianDensity hγ x, neg_smul, smul_neg, smul_smul,
    mul_comm γ⁻¹ (gaussianDensity d γ x),
    inv_mul_cancel_left₀ (gaussianDensity_ne_zero hγ x)]

/-- For any `x ≠ 0`, the norm `‖S(g_γ)(x)‖` diverges to `+∞` as `γ → 0⁺`. -/
theorem tendsto_norm_score_gaussianDensity_atTop {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    Filter.Tendsto (fun γ : ℝ ↦ ‖score (gaussianDensity d γ) x‖)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hcongr : (fun γ : ℝ ↦ ‖score (gaussianDensity d γ) x‖) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun γ : ℝ ↦ γ⁻¹ * ‖x‖) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [score_gaussianDensity hγ x, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
  rw [tendsto_congr' hcongr]
  exact Filter.Tendsto.atTop_mul_const (norm_pos_iff.mpr hx) tendsto_inv_nhdsGT_zero

/-- Any extension `F` of the score operator to measures containing the Gaussian densities `g_γ`
and the Dirac delta `δ_0` is discontinuous at `δ_0` (at every `x ≠ 0`) with respect to any
topology in which `g_γ → δ_0` as `γ → 0⁺`. -/
theorem not_continuousAt_extension_of_tendsto_gaussianDensity {d : ℕ}
    (τ : TopologicalSpace (Measure (EuclideanSpace ℝ (Fin d))))
    (hlim : Filter.Tendsto (fun γ : ℝ ↦ densityMeasure (gaussianDensity d γ))
      (nhdsWithin 0 (Set.Ioi 0)) (@nhds _ τ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))))
    (F : Measure (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF : ∀ γ : ℝ, 0 < γ →
      F (densityMeasure (gaussianDensity d γ)) = score (gaussianDensity d γ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ¬ @ContinuousAt _ _ τ _ (fun μ ↦ F μ x) (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  let _ := τ
  intro hcont
  have h1 : Filter.Tendsto (fun γ : ℝ ↦ ‖F (densityMeasure (gaussianDensity d γ)) x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖F (Measure.dirac 0) x‖) :=
    (hcont.tendsto.comp hlim).norm
  have hcongr : (fun γ : ℝ ↦ ‖F (densityMeasure (gaussianDensity d γ)) x‖) =ᶠ[nhdsWithin 0
      (Set.Ioi 0)] (fun γ : ℝ ↦ ‖score (gaussianDensity d γ) x‖) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [hF γ hγ]
  have h2 : Filter.Tendsto (fun γ : ℝ ↦ ‖score (gaussianDensity d γ) x‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖F (Measure.dirac 0) x‖) :=
    h1.congr' hcongr
  have htop := tendsto_norm_score_gaussianDensity_atTop hx
  have hev1 : ∀ᶠ γ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖score (gaussianDensity d γ) x‖ < ‖F (Measure.dirac 0) x‖ + 1 :=
    h2.eventually (gt_mem_nhds (lt_add_one _))
  have hev2 : ∀ᶠ γ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖F (Measure.dirac 0) x‖ + 1 ≤ ‖score (gaussianDensity d γ) x‖ :=
    htop.eventually_ge_atTop (‖F (Measure.dirac 0) x‖ + 1)
  obtain ⟨γ, hlt, hge⟩ := (hev1.and hev2).exists
  linarith

/-- The denoiser function `D(x, σ) = σ² S(p)(x) + x` associated with a density `p` at noise scale
`σ`. -/
def denoiser {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  σ ^ 2 • score p x + x

theorem denoiser_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    denoiser p σ x = σ ^ 2 • score p x + x :=
  rfl

/-- Recovering the score `S(p)(x) = (σ²)⁻¹ • (D(x, σ) - x)` from the denoiser `D` for `σ ≠ 0`. -/
theorem score_eq_of_denoiser {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    score p x = (σ ^ 2)⁻¹ • (denoiser p σ x - x) := by
  rw [denoiser_def, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ), one_smul]

/-- For the centered Gaussian density `g_{σ²}` at noise scale `σ > 0`, the denoiser maps every
point identically to the origin `0`. -/
theorem denoiser_gaussianDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    denoiser (gaussianDensity d (σ ^ 2)) σ x = 0 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [denoiser_def, score_gaussianDensity hσ2 x, smul_neg, smul_smul,
    mul_inv_cancel₀ hσ2.ne', one_smul, neg_add_cancel]

/-! ### Measure-Gaussian convolution `p * g_γ` and extended score -/

/-- Convolution `(p * g_γ)(x) = ∫ g_γ(x - y) dp(y)` of a measure `p` on
`EuclideanSpace ℝ (Fin d)` with the isotropic Gaussian density `g_γ`. -/
def measureGaussianConv {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, gaussianDensity d γ (x - y) ∂p

theorem measureGaussianConv_def {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    measureGaussianConv p γ x = ∫ y, gaussianDensity d γ (x - y) ∂p :=
  rfl

/-- Convolution `(f * g_γ)(x) = ∫ f(y) g_γ(x - y) dy` of a function `f : ℝ^d → ℝ` with the
isotropic Gaussian density `g_γ` with respect to Lebesgue measure. -/
def functionGaussianConv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, f y * gaussianDensity d γ (x - y)

theorem functionGaussianConv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    functionGaussianConv f γ x = ∫ y, f y * gaussianDensity d γ (x - y) :=
  rfl

/-- For any finite measure `p` and `γ > 0`, the shifted Gaussian kernel `y ↦ g_γ(x - y)` is
Bochner integrable with respect to `p`. -/
theorem integrable_gaussianDensity_sub {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure p] {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ gaussianDensity d γ (x - y)) p := by
  have hcont : Continuous (fun y ↦ gaussianDensity d γ (x - y)) :=
    (continuous_gaussianDensity hγ).comp (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    ((2 * Real.pi * γ) ^ (-(d : ℝ) / 2)) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianDensity_nonneg hγ (x - y))]
  exact gaussianDensity_le_peak hγ (x - y)

/-- For any probability measure `p` and `γ > 0`, the Gaussian convolution `(p * g_γ)(x)` is
strictly positive everywhere on `ℝ^d`. -/
theorem measureGaussianConv_pos {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure p] {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < measureGaussianConv p γ x := by
  rw [measureGaussianConv_def, integral_pos_iff_support_of_nonneg
    (fun y ↦ gaussianDensity_nonneg hγ (x - y)) (integrable_gaussianDensity_sub p hγ x)]
  have hsupp : Function.support (fun y ↦ gaussianDensity d γ (x - y)) = Set.univ := by
    ext y
    simp [gaussianDensity_ne_zero hγ (x - y)]
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- For a nonnegative Lebesgue-integrable density `p`, the measure-Gaussian convolution of
`densityMeasure p` coincides with the function-Gaussian convolution `p * g_γ`. -/
theorem measureGaussianConv_densityMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hint : Integrable p volume) {γ : ℝ} (_hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    measureGaussianConv (densityMeasure p) γ x = functionGaussianConv p γ x := by
  rw [measureGaussianConv_def, functionGaussianConv_def, densityMeasure_def]
  have hmeas : AEMeasurable (fun y ↦ ENNReal.ofReal (p y)) volume :=
    hint.1.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ y ∂volume, ENNReal.ofReal (p y) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp y), smul_eq_mul]

/-- The regularized extended score operator
`H_γ(p)(x) = (1 + γ) S(p * g_γ)(x) + γ (d/dγ) S(p * g_γ)(x)` for a measure `p` on
`EuclideanSpace ℝ (Fin d)` and regularization parameter `γ`. -/
def regularizedExtendedScore {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 + γ) • score (measureGaussianConv p γ) x +
    γ • deriv (fun t ↦ score (measureGaussianConv p t) x) γ

theorem regularizedExtendedScore_def {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regularizedExtendedScore p γ x =
      (1 + γ) • score (measureGaussianConv p γ) x +
        γ • deriv (fun t ↦ score (measureGaussianConv p t) x) γ :=
  rfl

/-- Product-rule reformulation of the regularized extended score:
`H_γ(p)(x) = γ S(p * g_γ)(x) + (d/dγ)(γ S(p * g_γ)(x))` whenever `t ↦ S(p * g_t)(x)` is
differentiable at `γ`. -/
theorem regularizedExtendedScore_eq_add_deriv_smul {d : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d))} {γ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (fun t ↦ score (measureGaussianConv p t) x) γ) :
    regularizedExtendedScore p γ x =
      γ • score (measureGaussianConv p γ) x +
        deriv (fun t ↦ t • score (measureGaussianConv p t) x) γ := by
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • score (measureGaussianConv p t) x)
      (γ • deriv (fun t ↦ score (measureGaussianConv p t) x) γ +
        (1 : ℝ) • score (measureGaussianConv p γ) x) γ :=
    (hasDerivAt_id γ).fun_smul hd.hasDerivAt
  rw [regularizedExtendedScore_def, hsmul.deriv, one_smul, add_smul, one_smul,
    add_comm (γ • deriv (fun t ↦ score (measureGaussianConv p t) x) γ)
      (score (measureGaussianConv p γ) x),
    add_comm (score (measureGaussianConv p γ) x) (γ • score (measureGaussianConv p γ) x),
    add_assoc]

/-- Membership predicate `\widetilde{M}(ℝ^d)` for probability measures `p` admitting an extended
score: `p` is a probability measure and `lim_{γ → 0⁺} H_γ(p)(x)` exists in `ℝ^d` for every
`x ∈ ℝ^d`. -/
def HasExtendedScore {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure p ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ∃ L : EuclideanSpace ℝ (Fin d),
      Filter.Tendsto (fun γ ↦ regularizedExtendedScore p γ x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)

theorem hasExtendedScore_def {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d))) :
    HasExtendedScore p ↔
      IsProbabilityMeasure p ∧
        ∀ x : EuclideanSpace ℝ (Fin d), ∃ L : EuclideanSpace ℝ (Fin d),
          Filter.Tendsto (fun γ ↦ regularizedExtendedScore p γ x)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
  Iff.rfl

theorem HasExtendedScore.isProbabilityMeasure {d : ℕ} {p : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : HasExtendedScore p) : IsProbabilityMeasure p :=
  hp.1

/-- The extended score `H_0(p)(x) = lim_{γ → 0⁺} H_γ(p)(x)` of a measure `p` on
`EuclideanSpace ℝ (Fin d)`. -/
def extendedScore {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun γ ↦ regularizedExtendedScore p γ x)

theorem extendedScore_def {d : ℕ} (p : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore p x =
      limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun γ ↦ regularizedExtendedScore p γ x) :=
  rfl

/-- If `p ∈ \widetilde{M}(ℝ^d)`, then `H_γ(p)(x)` converges to `H_0(p)(x)` as `γ → 0⁺`. -/
theorem HasExtendedScore.tendsto_regularizedExtendedScore {d : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : HasExtendedScore p)
    (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun γ ↦ regularizedExtendedScore p γ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (extendedScore p x)) :=
  tendsto_nhds_limUnder (hp.2 x)

/-- Uniqueness of the extended score limit: if `H_γ(p)(x) → L` as `γ → 0⁺`, then
`H_0(p)(x) = L`. -/
theorem extendedScore_eq_of_tendsto {d : ℕ} {p : Measure (EuclideanSpace ℝ (Fin d))}
    {x L : EuclideanSpace ℝ (Fin d)}
    (h : Filter.Tendsto (fun γ ↦ regularizedExtendedScore p γ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    extendedScore p x = L :=
  h.limUnder_eq

/-! ### Extended score of a Dirac delta measure -/

@[simp]
theorem measureGaussianConv_dirac (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    measureGaussianConv (Measure.dirac μ) γ x = gaussianDensity d γ (x - μ) := by
  rw [measureGaussianConv_def, integral_dirac]

private lemma hasGradientAt_sub_const {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} (μ x : EuclideanSpace ℝ (Fin d))
    (hf : HasGradientAt f g (x - μ)) :
    HasGradientAt (fun y ↦ f (y - μ)) g x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const μ
  refine (hf.comp x hsub).congr_fderiv ?_
  ext v
  simp

/-- The score of the Gaussian-convolved Dirac delta `δ_μ * g_γ` is
`S(δ_μ * g_γ)(x) = -γ⁻¹ • (x - μ)`. -/
theorem score_measureGaussianConv_dirac {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {γ : ℝ}
    (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    score (measureGaussianConv (Measure.dirac μ) γ) x = -(γ⁻¹ • (x - μ)) := by
  have hgrad : HasGradientAt (measureGaussianConv (Measure.dirac μ) γ)
      (-(γ⁻¹ * gaussianDensity d γ (x - μ)) • (x - μ)) x := by
    have hEq : measureGaussianConv (Measure.dirac μ) γ =
        fun y ↦ gaussianDensity d γ (y - μ) := by
      ext y
      exact measureGaussianConv_dirac d μ γ y
    rw [hEq]
    exact hasGradientAt_sub_const μ x (hasGradientAt_gaussianDensity hγ (x - μ))
  have hne : measureGaussianConv (Measure.dirac μ) γ x ≠ 0 := by
    rw [measureGaussianConv_dirac]
    exact gaussianDensity_ne_zero hγ (x - μ)
  rw [score_eq_inv_smul_gradient hgrad.differentiableAt hne, hgrad.gradient,
    measureGaussianConv_dirac, neg_smul, smul_neg, smul_smul,
    mul_comm γ⁻¹ (gaussianDensity d γ (x - μ)),
    inv_mul_cancel_left₀ (gaussianDensity_ne_zero hγ (x - μ))]

/-- For a Dirac delta measure `δ_μ` and any `γ > 0`, the regularized extended score is independent
of `γ` and equals `H_γ(δ_μ)(x) = -(x - μ)`. -/
theorem regularizedExtendedScore_dirac {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {γ : ℝ}
    (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    regularizedExtendedScore (Measure.dirac μ) γ x = -(x - μ) := by
  have hev : (fun t : ℝ ↦ score (measureGaussianConv (Measure.dirac μ) t) x) =ᶠ[nhds γ]
      (fun t : ℝ ↦ (-t⁻¹) • (x - μ)) := by
    filter_upwards [lt_mem_nhds hγ] with t ht
    rw [score_measureGaussianConv_dirac μ ht x, neg_smul]
  have hderiv : HasDerivAt (fun t : ℝ ↦ score (measureGaussianConv (Measure.dirac μ) t) x)
      ((γ ^ 2)⁻¹ • (x - μ)) γ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-t⁻¹) • (x - μ))
        ((-(-(γ ^ 2)⁻¹)) • (x - μ)) γ :=
      ((hasDerivAt_inv hγ.ne').neg).smul_const (x - μ)
    rw [neg_neg] at h1
    exact h1.congr_of_eventuallyEq hev
  rw [regularizedExtendedScore_def, score_measureGaussianConv_dirac μ hγ x, hderiv.deriv,
    smul_neg, smul_smul, smul_smul, ← neg_smul, ← add_smul]
  have hcoeff : -((1 + γ) * γ⁻¹) + γ * (γ ^ 2)⁻¹ = -1 := by
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
    ring
  rw [hcoeff, neg_one_smul]

/-- For the Dirac delta `δ_0` centered at the origin and any `γ > 0`, `H_γ(δ_0)(x) = -x`. -/
theorem regularizedExtendedScore_dirac_zero {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regularizedExtendedScore (Measure.dirac 0) γ x = -x := by
  simpa using regularizedExtendedScore_dirac 0 hγ x

/-- Every Dirac delta measure `δ_μ` belongs to `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_dirac (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) :
    HasExtendedScore (Measure.dirac μ) := by
  refine ⟨inferInstance, fun x ↦ ⟨-(x - μ), ?_⟩⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (regularizedExtendedScore_dirac μ hγ x).symm

/-- The extended score of a Dirac delta measure `δ_μ` is `H_0(δ_μ)(x) = -(x - μ)`. -/
@[simp]
theorem extendedScore_dirac (d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (Measure.dirac μ) x = -(x - μ) := by
  apply extendedScore_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (regularizedExtendedScore_dirac μ hγ x).symm

/-- The extended score of the Dirac delta `δ_0` at the origin is `H_0(δ_0)(x) = -x`. -/
theorem extendedScore_dirac_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (Measure.dirac 0) x = -x := by
  simp

/-- The extended score `H_0(δ_0)` of the Dirac delta at the origin coincides with the standard
score `S(g_1)` of the unit-variance isotropic Gaussian density. -/
theorem extendedScore_dirac_zero_eq_score_gaussianDensity_one (d : ℕ) :
    extendedScore (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) =
      score (gaussianDensity d 1) := by
  ext x i
  rw [extendedScore_dirac_zero, score_gaussianDensity one_pos x, inv_one, one_smul]

/-- Drift vector field `-σ̇(t) σ(t) S(p_{σ(t)})(x)` of the probability flow ODE (`eq_pfODE`)
associated with initial distribution `p₀` and noise schedule `σ`. -/
def probFlowODEField {d : ℕ} (p₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(deriv σ t * σ t) • score (measureGaussianConv p₀ (σ t ^ 2)) x

theorem probFlowODEField_def {d : ℕ} (p₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    probFlowODEField p₀ σ t x =
      -(deriv σ t * σ t) • score (measureGaussianConv p₀ (σ t ^ 2)) x :=
  rfl

/-- Trajectory `x : ℝ → ℝ^d` solving the probability flow ODE
`dx_t / dt = -σ̇(t) σ(t) S(p_{σ(t)})(x_t)` (`eq_pfODE`) on a time set `s`. -/
def IsProbFlowODESolution {d : ℕ} (p₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (σ : ℝ → ℝ) (s : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ s, HasDerivAt x (probFlowODEField p₀ σ t (x t)) t

theorem isProbFlowODESolution_def {d : ℕ} (p₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (σ : ℝ → ℝ) (s : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsProbFlowODESolution p₀ σ s x ↔
      ∀ t ∈ s, HasDerivAt x (probFlowODEField p₀ σ t (x t)) t :=
  Iff.rfl

end

end

end Papers.arxiv_2509_24710
