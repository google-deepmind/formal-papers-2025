module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00492.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Moments, Gaussian Quadratic-Form MGF, and Euclidean Embedding for Weighted Fourier Sums

This module formalizes the exact first and second moments of `weightedFourierSumPos`, positive
semidefiniteness of the limiting $2 \times 2$ covariance matrix `distCovMatrix`, the multivariate
Gaussian quadratic-form MGF (`\eqref{eq:mvn_qform_mgf}`), and the isometric embedding
`toEuclideanTwo : ℂ → EuclideanSpace ℝ (Fin 2)` with its expectation and cocompact helpers.

## Main declarations

- `Papers.arxiv_2503_00492.distCovMatrix`: exact $2 \times 2$ covariance matrix $\Sigma$ of
  $(\mathrm{Re}\,H_\alpha(\omega), \mathrm{Im}\,H_\alpha(\omega))$.
- `Papers.arxiv_2503_00492.isProbabilityMeasure_samplingPDF`: probability measure instance for
  symmetric sampling densities.
- `Papers.arxiv_2503_00492.lemma_dist_moments`,
  `Papers.arxiv_2503_00492.lemma_dist_covMatrix_posSemidef`: exact first and second moments of
  $H_\alpha(\omega)$ and positive semidefiniteness of $\Sigma$.
- `Papers.arxiv_2503_00492.mgf_norm_sq_multivariateGaussian`,
  `Papers.arxiv_2503_00492.mgf_norm_sq_multivariateGaussian_two_smul`: exact MGF of $\|s\|_2^2$
  for centered multivariate Gaussians (`\eqref{eq:mvn_qform_mgf}`).
- `Papers.arxiv_2503_00492.toEuclideanTwo`: isometric embedding `ℂ → EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Appendix `\label{app:proofs}`: `\label{lemma:dist}`, `\label{eq:mvn_qform_mgf}`.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology NNReal ENNReal Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Complex Filter

/-! ### 1. Exact Moments and Covariance Matrix of `weightedFourierSumPos` -/

/-- Exact $2 \times 2$ covariance matrix $\Sigma$ of
$(\mathrm{Re}\,H_\alpha(\omega), \mathrm{Im}\,H_\alpha(\omega))$ under i.i.d.
symmetric sampling from `p`. -/
noncomputable def distCovMatrix (n : ℕ) (α : Fin n → ℂ) (p : ℝ → ℝ) (ω : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let a2 : ℝ := ∑ j : Fin n, (α j).re ^ 2
  let b2 : ℝ := ∑ j : Fin n, (α j).im ^ 2
  let ab : ℝ := ∑ j : Fin n, (α j).re * (α j).im
  let c1 : ℝ := (1 + samplingCharFun p (2 * ω)) / 2 - samplingCharFun p ω ^ 2
  let s1 : ℝ := (1 - samplingCharFun p (2 * ω)) / 2
  let d1 : ℝ := samplingCharFun p (2 * ω) - samplingCharFun p ω ^ 2
  Matrix.of ![![a2 * c1 + b2 * s1, ab * d1], ![ab * d1, a2 * s1 + b2 * c1]]

/-- Definitional formula for `distCovMatrix`. -/
theorem distCovMatrix_def (n : ℕ) (α : Fin n → ℂ) (p : ℝ → ℝ) (ω : ℝ) :
    distCovMatrix n α p ω =
      let a2 : ℝ := ∑ j : Fin n, (α j).re ^ 2
      let b2 : ℝ := ∑ j : Fin n, (α j).im ^ 2
      let ab : ℝ := ∑ j : Fin n, (α j).re * (α j).im
      let c1 : ℝ := (1 + samplingCharFun p (2 * ω)) / 2 - samplingCharFun p ω ^ 2
      let s1 : ℝ := (1 - samplingCharFun p (2 * ω)) / 2
      let d1 : ℝ := samplingCharFun p (2 * ω) - samplingCharFun p ω ^ 2
      Matrix.of ![![a2 * c1 + b2 * s1, ab * d1], ![ab * d1, a2 * s1 + b2 * c1]] := by rfl

/-- Entry formula for `distCovMatrix`. -/
@[simp]
theorem distCovMatrix_apply (n : ℕ) (α : Fin n → ℂ) (p : ℝ → ℝ) (ω : ℝ) (i j : Fin 2) :
    distCovMatrix n α p ω i j =
      (let a2 : ℝ := ∑ k : Fin n, (α k).re ^ 2
       let b2 : ℝ := ∑ k : Fin n, (α k).im ^ 2
       let ab : ℝ := ∑ k : Fin n, (α k).re * (α k).im
       let c1 : ℝ := (1 + samplingCharFun p (2 * ω)) / 2 - samplingCharFun p ω ^ 2
       let s1 : ℝ := (1 - samplingCharFun p (2 * ω)) / 2
       let d1 : ℝ := samplingCharFun p (2 * ω) - samplingCharFun p ω ^ 2
       ![![a2 * c1 + b2 * s1, ab * d1], ![ab * d1, a2 * s1 + b2 * c1]] i j) := by rfl

/-- A symmetric sampling density `p` defines a probability measure `volume.withDensity (ofReal ∘ p)`
on `ℝ`. -/
theorem isProbabilityMeasure_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  have hp' := (isSymmetricSamplingPDF_iff p a).mp hp
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp'.2.1 (.of_forall hp'.2.2.1),
    hp'.2.2.2.1, ENNReal.ofReal_one]

private lemma integral_withDensity_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = ∫ x, p x * g x := by
  have hp' := (isSymmetricSamplingPDF_iff p a).mp hp
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp'.2.1.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hp'.2.2.1 x)]

private lemma integral_cos_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    ∫ x, Real.cos (2 * Real.pi * ω * x) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      samplingCharFun p ω := by
  rw [integral_withDensity_samplingPDF hp, samplingCharFun_def]
  simp_rw [mul_comm (p _)]

private lemma integral_sin_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    ∫ x, Real.sin (2 * Real.pi * ω * x) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = 0 := by
  have hp' := (isSymmetricSamplingPDF_iff p a).mp hp
  rw [integral_withDensity_samplingPDF hp]
  have hodd : ∀ x : ℝ, p (-x) * Real.sin (2 * Real.pi * ω * (-x)) =
      -(p x * Real.sin (2 * Real.pi * ω * x)) := fun x ↦ by
    rw [hp'.2.2.2.2.1 x, mul_neg, Real.sin_neg, mul_neg]
  have hneg := integral_neg_eq_self (μ := volume) fun x : ℝ ↦ p x * Real.sin (2 * Real.pi * ω * x)
  simp_rw [hodd, integral_neg] at hneg
  linarith

private lemma integral_cos_sq_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    ∫ x, Real.cos (2 * Real.pi * ω * x) ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      (1 + samplingCharFun p (2 * ω)) / 2 := by
  have hp' := (isSymmetricSamplingPDF_iff p a).mp hp
  rw [integral_withDensity_samplingPDF hp]
  have hpt : (fun x : ℝ ↦ p x * Real.cos (2 * Real.pi * ω * x) ^ 2) =
      fun x : ℝ ↦ (p x / 2) + (p x * Real.cos (2 * Real.pi * (2 * ω) * x)) / 2 := by
    ext x
    have h2 := Real.cos_two_mul (2 * Real.pi * ω * x)
    rw [show 2 * (2 * Real.pi * ω * x) = 2 * Real.pi * (2 * ω) * x by ring] at h2
    rw [h2]; ring
  have hint2 : Integrable (fun x : ℝ ↦ p x * Real.cos (2 * Real.pi * (2 * ω) * x) / 2) :=
    (hp'.2.1.norm.mono' (hp'.2.1.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))).div_const 2
  rw [hpt, integral_add (hp'.2.1.div_const 2) hint2, integral_div, integral_div, hp'.2.2.2.1]
  have hch : ∫ x : ℝ, p x * Real.cos (2 * Real.pi * (2 * ω) * x) = samplingCharFun p (2 * ω) := by
    rw [samplingCharFun_def]; simp_rw [mul_comm (p _)]
  rw [hch]; ring

private lemma integral_sin_sq_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    ∫ x, Real.sin (2 * Real.pi * ω * x) ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      (1 - samplingCharFun p (2 * ω)) / 2 := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    isProbabilityMeasure_samplingPDF hp
  have h1 : (fun x : ℝ ↦ Real.sin (2 * Real.pi * ω * x) ^ 2) =
      fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * ω * x) ^ 2 := funext fun x ↦ Real.sin_sq _
  have hint_c : Integrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ω * x) ^ 2)
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  rw [h1, integral_sub (integrable_const 1) hint_c, integral_const, probReal_univ, one_smul,
    integral_cos_sq_samplingPDF hp]
  ring

private lemma integral_cos_mul_sin_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    ∫ x, Real.cos (2 * Real.pi * ω * x) * Real.sin (2 * Real.pi * ω * x)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) = 0 := by
  have hpt : (fun x : ℝ ↦ Real.cos (2 * Real.pi * ω * x) * Real.sin (2 * Real.pi * ω * x)) =
      fun x : ℝ ↦ Real.sin (2 * Real.pi * (2 * ω) * x) / 2 := by
    ext x
    have h := Real.sin_two_mul (2 * Real.pi * ω * x)
    rw [show 2 * (2 * Real.pi * ω * x) = 2 * Real.pi * (2 * ω) * x by ring] at h
    linarith
  rw [hpt, integral_div, integral_sin_samplingPDF hp (2 * ω), zero_div]

private lemma integral_comp_hasLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : Ω₀ → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω₀, f (X ω₀) ∂P = ∫ y, f y ∂μ :=
  hX.integral_comp hf.aestronglyMeasurable

/-- Exact first moments, variances, and cross-covariance of `weightedFourierSumPos` under
independent sampling from a symmetric PDF `p`. -/
theorem lemma_dist_moments {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω₀ → ℝ) (α : Fin n → ℂ)
    (p : ℝ → ℝ) (a ω : ℝ) (hp : IsSymmetricSamplingPDF p a) (hindep : iIndepFun X P)
    (hlaw : ∀ j : Fin n, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) P) :
    (∫ ω₀, (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re ∂P =
        (∑ j : Fin n, (α j).re) * samplingCharFun p ω) ∧
      (∫ ω₀, (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im ∂P =
        (∑ j : Fin n, (α j).im) * samplingCharFun p ω) ∧
      (cov[fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re,
          fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re; P] =
        distCovMatrix n α p ω 0 0) ∧
      (cov[fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re,
          fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im; P] =
        distCovMatrix n α p ω 0 1) ∧
      (cov[fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im,
          fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im; P] =
        distCovMatrix n α p ω 1 1) := by
  let c : Fin n → Ω₀ → ℝ := fun j ω₀ ↦ Real.cos (2 * Real.pi * ω * X j ω₀)
  let s : Fin n → Ω₀ → ℝ := fun j ω₀ ↦ Real.sin (2 * Real.pi * ω * X j ω₀)
  have hc_aem (j : Fin n) : AEMeasurable (c j) P :=
    (by fun_prop : Measurable fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y)).comp_aemeasurable
      (hlaw j).aemeasurable
  have hs_aem (j : Fin n) : AEMeasurable (s j) P :=
    (by fun_prop : Measurable fun y : ℝ ↦ Real.sin (2 * Real.pi * ω * y)).comp_aemeasurable
      (hlaw j).aemeasurable
  have hc_lp (j : Fin n) : MemLp (c j) 2 P :=
    memLp_of_bounded (.of_forall fun ω₀ ↦ Real.cos_mem_Icc _) (hc_aem j).aestronglyMeasurable 2
  have hs_lp (j : Fin n) : MemLp (s j) 2 P :=
    memLp_of_bounded (.of_forall fun ω₀ ↦ Real.sin_mem_Icc _) (hs_aem j).aestronglyMeasurable 2
  have hc_int (j : Fin n) : ∫ ω₀, c j ω₀ ∂P = samplingCharFun p ω :=
    (integral_comp_hasLaw (hlaw j) (by fun_prop)).trans (integral_cos_samplingPDF hp ω)
  have hs_int (j : Fin n) : ∫ ω₀, s j ω₀ ∂P = 0 :=
    (integral_comp_hasLaw (hlaw j) (by fun_prop)).trans (integral_sin_samplingPDF hp ω)
  have hcc (j : Fin n) : cov[c j, c j; P] =
      (1 + samplingCharFun p (2 * ω)) / 2 - samplingCharFun p ω ^ 2 := by
    rw [covariance_eq_sub (hc_lp j) (hc_lp j), hc_int j, ← sq (samplingCharFun p ω)]
    have hsq : ∫ ω₀, (c j * c j) ω₀ ∂P =
        ∫ ω₀, Real.cos (2 * Real.pi * ω * X j ω₀) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω₀ ↦ by dsimp [c]; ring)
    rw [hsq, (integral_comp_hasLaw (hlaw j) (by fun_prop)).trans (integral_cos_sq_samplingPDF hp ω)]
  have hss (j : Fin n) : cov[s j, s j; P] = (1 - samplingCharFun p (2 * ω)) / 2 := by
    rw [covariance_eq_sub (hs_lp j) (hs_lp j), hs_int j, mul_zero, sub_zero]
    have hsq : ∫ ω₀, (s j * s j) ω₀ ∂P =
        ∫ ω₀, Real.sin (2 * Real.pi * ω * X j ω₀) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω₀ ↦ by dsimp [s]; ring)
    rw [hsq, (integral_comp_hasLaw (hlaw j) (by fun_prop)).trans (integral_sin_sq_samplingPDF hp ω)]
  have hcs (j : Fin n) : cov[c j, s j; P] = 0 := by
    rw [covariance_eq_sub (hc_lp j) (hs_lp j), hs_int j, mul_zero, sub_zero]
    exact (integral_comp_hasLaw (hlaw j) (by fun_prop)).trans
      (integral_cos_mul_sin_samplingPDF hp ω)
  let Rj : Fin n → Ω₀ → ℝ := fun j ω₀ ↦ c j ω₀ * (α j).re - s j ω₀ * (α j).im
  let Ij : Fin n → Ω₀ → ℝ := fun j ω₀ ↦ s j ω₀ * (α j).re + c j ω₀ * (α j).im
  have hRj_lp (j : Fin n) : MemLp (Rj j) 2 P := ((hc_lp j).mul_const _).sub ((hs_lp j).mul_const _)
  have hIj_lp (j : Fin n) : MemLp (Ij j) 2 P := ((hs_lp j).mul_const _).add ((hc_lp j).mul_const _)
  have hR_eq : (fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re) =
      fun ω₀ ↦ ∑ j : Fin n, Rj j ω₀ := funext fun ω₀ ↦ weightedFourierSumPos_re n _ α ω
  have hI_eq : (fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im) =
      fun ω₀ ↦ ∑ j : Fin n, Ij j ω₀ := funext fun ω₀ ↦ weightedFourierSumPos_im n _ α ω
  have hR_int : ∫ ω₀, (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re ∂P =
      (∑ j : Fin n, (α j).re) * samplingCharFun p ω := by
    rw [hR_eq, integral_finsetSum _ fun j _ ↦ (hRj_lp j).integrable one_le_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∫ ω₀, (c j ω₀ * (α j).re - s j ω₀ * (α j).im) ∂P = _
    rw [integral_sub ((hc_lp j).integrable one_le_two |>.mul_const _)
        ((hs_lp j).integrable one_le_two |>.mul_const _),
      integral_mul_const, integral_mul_const, hc_int j, hs_int j, zero_mul, sub_zero, mul_comm]
  have hI_int : ∫ ω₀, (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im ∂P =
      (∑ j : Fin n, (α j).im) * samplingCharFun p ω := by
    rw [hI_eq, integral_finsetSum _ fun j _ ↦ (hIj_lp j).integrable one_le_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∫ ω₀, (s j ω₀ * (α j).re + c j ω₀ * (α j).im) ∂P = _
    rw [integral_add ((hs_lp j).integrable one_le_two |>.mul_const _)
        ((hc_lp j).integrable one_le_two |>.mul_const _),
      integral_mul_const, integral_mul_const, hs_int j, hc_int j, zero_mul, zero_add, mul_comm]
  have hcov_lin (a₁ b₁ a₂ b₂ : ℝ) (j : Fin n) :
      cov[fun ω₀ ↦ a₁ * c j ω₀ + b₁ * s j ω₀,
          fun ω₀ ↦ a₂ * c j ω₀ + b₂ * s j ω₀; P] =
        a₁ * a₂ * cov[c j, c j; P] + b₁ * b₂ * cov[s j, s j; P] := by
    have h1 : (fun ω₀ ↦ a₁ * c j ω₀ + b₁ * s j ω₀) =
        (fun ω₀ ↦ a₁ * c j ω₀) + (fun ω₀ ↦ b₁ * s j ω₀) := rfl
    have h2 : (fun ω₀ ↦ a₂ * c j ω₀ + b₂ * s j ω₀) =
        (fun ω₀ ↦ a₂ * c j ω₀) + (fun ω₀ ↦ b₂ * s j ω₀) := rfl
    rw [h1, h2, covariance_add_left ((hc_lp j).const_mul _) ((hs_lp j).const_mul _)
        (((hc_lp j).const_mul _).add ((hs_lp j).const_mul _)),
      covariance_add_right ((hc_lp j).const_mul _) ((hc_lp j).const_mul _)
        ((hs_lp j).const_mul _),
      covariance_add_right ((hs_lp j).const_mul _) ((hc_lp j).const_mul _)
        ((hs_lp j).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      covariance_comm (s j) (c j), hcs j, mul_zero, add_zero, zero_add]
    ring
  have hcov_sum {F G : Fin n → Ω₀ → ℝ} (hF : ∀ j, MemLp (F j) 2 P)
      (hG : ∀ j, MemLp (G j) 2 P) (hind : ∀ {j k}, j ≠ k → F j ⟂ᵢ[P] G k) :
      cov[fun ω₀ ↦ ∑ j, F j ω₀, fun ω₀ ↦ ∑ j, G j ω₀; P] = ∑ j, cov[F j, G j; P] := by
    rw [covariance_fun_sum_fun_sum hF hG]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single j
      (fun k _ hkj ↦ (hind hkj.symm).covariance_eq_zero (hF j) (hG k))
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  have hRj_eq (j : Fin n) : Rj j = fun ω₀ ↦ (α j).re * c j ω₀ + (-(α j).im) * s j ω₀ := by
    ext ω₀; dsimp [Rj]; ring
  have hIj_eq (j : Fin n) : Ij j = fun ω₀ ↦ (α j).im * c j ω₀ + (α j).re * s j ω₀ := by
    ext ω₀; dsimp [Ij]; ring
  let r_fn : Fin n → ℝ → ℝ := fun j y ↦
    Real.cos (2 * Real.pi * ω * y) * (α j).re - Real.sin (2 * Real.pi * ω * y) * (α j).im
  let i_fn : Fin n → ℝ → ℝ := fun j y ↦
    Real.sin (2 * Real.pi * ω * y) * (α j).re + Real.cos (2 * Real.pi * ω * y) * (α j).im
  have hr_m (j : Fin n) : Measurable (r_fn j) := Continuous.measurable (by dsimp [r_fn]; fun_prop)
  have hi_m (j : Fin n) : Measurable (i_fn j) := Continuous.measurable (by dsimp [i_fn]; fun_prop)
  have hRj_fn (j : Fin n) : Rj j = fun ω₀ ↦ r_fn j (X j ω₀) := rfl
  have hIj_fn (j : Fin n) : Ij j = fun ω₀ ↦ i_fn j (X j ω₀) := rfl
  have hRR : cov[fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re,
      fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re; P] =
      distCovMatrix n α p ω 0 0 := by
    rw [hR_eq, hcov_sum hRj_lp hRj_lp fun {j k} hjk ↦ by
      simp_rw [hRj_fn]; exact (hindep.indepFun hjk).comp (hr_m j) (hr_m k)]
    simp_rw [hRj_eq, hcov_lin, hcc, hss, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [distCovMatrix_apply, sq]
  have hRI : cov[fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).re,
      fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im; P] =
      distCovMatrix n α p ω 0 1 := by
    rw [hR_eq, hI_eq, hcov_sum hRj_lp hIj_lp fun {j k} hjk ↦ by
      simp_rw [hRj_fn, hIj_fn]; exact (hindep.indepFun hjk).comp (hr_m j) (hi_m k)]
    have hterm (j : Fin n) : cov[Rj j, Ij j; P] =
        ((α j).re * (α j).im) * (samplingCharFun p (2 * ω) - samplingCharFun p ω ^ 2) := by
      rw [hRj_eq j, hIj_eq j, hcov_lin, hcc, hss]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    simp [distCovMatrix_apply]
  have hII : cov[fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im,
      fun ω₀ ↦ (weightedFourierSumPos n (fun j ↦ X j ω₀) α ω).im; P] =
      distCovMatrix n α p ω 1 1 := by
    rw [hI_eq, hcov_sum hIj_lp hIj_lp fun {j k} hjk ↦ by
      simp_rw [hIj_fn]; exact (hindep.indepFun hjk).comp (hi_m j) (hi_m k)]
    simp_rw [hIj_eq, hcov_lin, hcc, hss, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [distCovMatrix_apply, sq, add_comm]
  exact ⟨hR_int, hI_int, hRR, hRI, hII⟩

/-- Positive semidefiniteness of `distCovMatrix n α p ω` for any symmetric sampling PDF `p`. -/
theorem lemma_dist_covMatrix_posSemidef (n : ℕ) (α : Fin n → ℂ) {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    (distCovMatrix n α p ω).PosSemidef := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ μ
  obtain ⟨_, _, h00, h01, h11⟩ := lemma_dist_moments n (fun j (x : Fin n → ℝ) ↦ x j) α p a ω hp
    (iIndepFun_pi fun _ ↦ aemeasurable_id) fun j ↦
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  let R : (Fin n → ℝ) → ℝ := fun x ↦ (weightedFourierSumPos n x α ω).re
  let I : (Fin n → ℝ) → ℝ := fun x ↦ (weightedFourierSumPos n x α ω).im
  have hbd : ∀ x : Fin n → ℝ, ‖weightedFourierSumPos n x α ω‖ ≤ ∑ j : Fin n, ‖α j‖ := fun x ↦ by
    rw [weightedFourierSumPos_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ) =
        ((2 * Real.pi * ω * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hR_lp : MemLp R 2 P :=
    memLp_of_bounded (.of_forall fun x ↦ abs_le.mp ((Complex.abs_re_le_norm _).trans (hbd x)))
      (Continuous.aestronglyMeasurable (by simp_rw [weightedFourierSumPos_re]; fun_prop))
      2
  have hI_lp : MemLp I 2 P :=
    memLp_of_bounded (.of_forall fun x ↦ abs_le.mp ((Complex.abs_im_le_norm _).trans (hbd x)))
      (Continuous.aestronglyMeasurable (by simp_rw [weightedFourierSumPos_im]; fun_prop))
      2
  have hHerm : (distCovMatrix n α p ω).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, distCovMatrix_apply]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun u ↦ ?_⟩
  have hquad : star u ⬝ᵥ (distCovMatrix n α p ω *ᵥ u) =
      Var[fun x ↦ u 0 * R x + u 1 * I x; P] := by
    rw [variance_fun_add (hR_lp.const_mul (u 0)) (hI_lp.const_mul (u 1)),
      variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, ← covariance_self hR_lp.aemeasurable,
      ← covariance_self hI_lp.aemeasurable]
    rw [h00, h01, h11]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, distCovMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  exact variance_nonneg _ _

/-! ### 2. Exact Multivariate Gaussian Quadratic-Form MGF (`eq:mvn_qform_mgf`) -/

/-- Exact MGF of the squared Euclidean norm $\|s\|_2^2$ for a centered multivariate Gaussian
`multivariateGaussian 0 C` (`C.PosSemidef`): when `1 - (2 * t) • C` is positive definite,
`exp (t * ‖s‖^2)` is integrable and integrates to `det (1 - (2 * t) • C) ^ (-(1/2))`. -/
theorem mgf_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {t : ℝ} (ht : (1 - (2 * t) • C).PosDef) :
    Integrable (fun s : EuclideanSpace ℝ ι ↦ Real.exp (t * ‖s‖ ^ 2))
        (multivariateGaussian 0 C) ∧
      ∫ s : EuclideanSpace ℝ ι, Real.exp (t * ‖s‖ ^ 2) ∂(multivariateGaussian 0 C) =
        ((1 - (2 * t) • C).det) ^ (-(1 / 2 : ℝ)) := by
  let hH : C.IsHermitian := hC.isHermitian
  let ev : ι → ℝ := hH.eigenvalues
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU_unit : U ∈ Matrix.unitaryGroup ι ℝ := hH.eigenvectorUnitary.prop
  have hU_mul_star : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU_unit
  have hstar_mul_U : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_unit
  have hU_isUnit : IsUnit U := ⟨⟨U, star U, hU_mul_star, hstar_mul_U⟩, rfl⟩
  have hspec : C = U * Matrix.diagonal ev * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ √(ev i))
  let L : Matrix ι ι ℝ := U * D
  have hL_cov : L * 1 * L.transpose = C := by
    have hDD : D * D = Matrix.diagonal ev := by
      rw [Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hC.eigenvalues_nonneg i))
    have hDt : D.transpose = D := Matrix.diagonal_transpose _
    calc L * 1 * L.transpose = (U * D) * (D.transpose * U.transpose) := by
            rw [Matrix.mul_one, Matrix.transpose_mul]
      _ = U * (D * D) * U.transpose := by rw [hDt]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ev * star U := by
          rw [hDD, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = C := hspec.symm
  let f : (ι → ℝ) → EuclideanSpace ℝ ι := fun c ↦ L.toEuclideanLin (WithLp.toLp 2 c)
  have hf_meas : Measurable f :=
    (L.toEuclideanLin.continuous_of_finiteDimensional.comp
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))).measurable
  have hmap_eq :
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map f = multivariateGaussian 0 C := by
    have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
    have h2 := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      Matrix.PosSemidef.one L 0
    simp only [map_zero, add_zero, hL_cov] at h2
    rw [← h2, h1, Measure.map_map L.toEuclideanLin.continuous_of_finiteDimensional.measurable
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable]
    rfl
  have hnorm_sq (c : ι → ℝ) : ‖f c‖ ^ 2 = ∑ i : ι, ev i * c i ^ 2 := by
    let y : EuclideanSpace ℝ ι := D.toEuclideanLin (WithLp.toLp 2 c)
    have hLy : f c = U.toEuclideanLin y := by
      ext i; simp [f, L, y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have h1 : ‖U.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hdot : ∑ i : ι, ‖(U.toEuclideanLin y) i‖ ^ 2 = (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ y.ofLp) := by
        simp [Real.norm_eq_abs, Matrix.toLpLin_apply, dotProduct, sq]
      have hdot2 : (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ y.ofLp) = y.ofLp ⬝ᵥ ((star U * U) *ᵥ y.ofLp) := by
        calc (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ y.ofLp)
            = (y.ofLp ᵥ* U.transpose) ⬝ᵥ (U *ᵥ y.ofLp) := by rw [Matrix.vecMul_transpose]
          _ = y.ofLp ⬝ᵥ (U.transpose *ᵥ (U *ᵥ y.ofLp)) := by rw [← Matrix.dotProduct_mulVec]
          _ = y.ofLp ⬝ᵥ ((U.transpose * U) *ᵥ y.ofLp) := by rw [Matrix.mulVec_mulVec]
          _ = y.ofLp ⬝ᵥ ((star U * U) *ᵥ y.ofLp) := by
              rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hdot, hdot2, hstar_mul_U, Matrix.one_mulVec]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hLy, h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hDi : y i = √(ev i) * c i := by
      simp [y, D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [Real.norm_eq_abs, sq_abs, hDi, mul_pow, Real.sq_sqrt (hC.eigenvalues_nonneg i)]
  have hconj_mat : (1 - (2 * t) • C) =
      U * Matrix.diagonal (fun i ↦ 1 - 2 * t * ev i) * star U := by
    have hdiag : (1 : Matrix ι ι ℝ) - (2 * t) • Matrix.diagonal ev =
        Matrix.diagonal (fun i ↦ 1 - 2 * t * ev i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_assoc]
      · simp [hij]
    calc (1 : Matrix ι ι ℝ) - (2 * t) • C
        = U * 1 * star U - (2 * t) • (U * Matrix.diagonal ev * star U) := by
            rw [Matrix.mul_one, hU_mul_star, hspec]
      _ = U * (1 - (2 * t) • Matrix.diagonal ev) * star U := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i ↦ 1 - 2 * t * ev i) * star U := by rw [hdiag]
  have hev_lt : ∀ i : ι, 2 * t * ev i < 1 := by
    have hpos := Matrix.posDef_diagonal_iff.mp
      ((Matrix.IsUnit.posDef_star_right_conjugate_iff hU_isUnit).mp (hconj_mat ▸ ht))
    exact fun i ↦ by linarith [hpos i]
  have hint_mv : Integrable (fun s : EuclideanSpace ℝ ι ↦ Real.exp (t * ‖s‖ ^ 2))
      (multivariateGaussian 0 C) := by
    rw [← hmap_eq, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hf_meas.aemeasurable]
    have hmem := (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff ev t).mpr
      hev_lt
    simpa [Function.comp_def, hnorm_sq, integrableExpSet] using hmem
  have hdet : (1 - (2 * t) • C).det = ∏ i : ι, (1 - 2 * t * ev i) := by
    rw [hconj_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUdet : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
    calc U.det * (∏ i, (1 - 2 * t * ev i)) * (star U).det
        = (U.det * (star U).det) * ∏ i, (1 - 2 * t * ev i) := by ring
      _ = ∏ i, (1 - 2 * t * ev i) := by rw [hUdet, one_mul]
  refine ⟨hint_mv, ?_⟩
  rw [← hmap_eq, integral_map hf_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [hnorm_sq]
  have hmgf := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hev_lt
  rw [mgf] at hmgf
  rw [hmgf, hdet]
  have hrpow : ∀ (s : Finset ι), (∏ i ∈ s, (1 - 2 * t * ev i) ^ (-(1 / 2 : ℝ))) =
      (∏ i ∈ s, (1 - 2 * t * ev i)) ^ (-(1 / 2 : ℝ)) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Real.mul_rpow (by linarith [hev_lt a])
          (Finset.prod_nonneg fun j _ ↦ by linarith [hev_lt j])]
  simpa [neg_div] using hrpow Finset.univ

/-- Exact 2D isotropic specialization of `mgf_norm_sq_multivariateGaussian`: for `0 ≤ v` and
`t * v < 1`, the MGF of `‖s‖^2` under `multivariateGaussian 0 ((v / 2) • 1)` is `(1 - t * v)⁻¹`. -/
theorem mgf_norm_sq_multivariateGaussian_two_smul {v t : ℝ} (hv : 0 ≤ v) (htv : t * v < 1) :
    ∫ s : EuclideanSpace ℝ (Fin 2), Real.exp (t * ‖s‖ ^ 2)
        ∂(multivariateGaussian 0 ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      (1 - t * v)⁻¹ := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * t) • C =
      Matrix.diagonal (fun _ : Fin 2 ↦ 1 - t * v) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [C]; ring
    · simp [C, hij]
  have hpos : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * t) • C).PosDef := by
    rw [hmat, Matrix.posDef_diagonal_iff]; exact fun _ ↦ by linarith
  have hmgf := (mgf_norm_sq_multivariateGaussian (Matrix.PosSemidef.one.smul (by linarith)) hpos).2
  have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * t) • C).det = (1 - t * v) ^ 2 := by
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two, sq]
  rw [hmgf, hdet, ← Real.rpow_natCast (1 - t * v) 2, ← Real.rpow_mul (by linarith)]
  norm_num [Real.rpow_neg_one]

/-! ### 3. Euclidean Embedding and Sampling Expectation Helpers -/

/-- Canonical embedding of `ℂ` into `EuclideanSpace ℝ (Fin 2)` via `(z.re, z.im)`. -/
noncomputable def toEuclideanTwo (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

/-- Definitional formula for `toEuclideanTwo`. -/
theorem toEuclideanTwo_def (z : ℂ) :
    toEuclideanTwo z = WithLp.toLp 2 ![z.re, z.im] := by rfl

/-- Zero-th coordinate of `toEuclideanTwo z` is `z.re`. -/
@[simp]
theorem toEuclideanTwo_apply_zero (z : ℂ) : toEuclideanTwo z 0 = z.re := by rfl

/-- First coordinate of `toEuclideanTwo z` is `z.im`. -/
@[simp]
theorem toEuclideanTwo_apply_one (z : ℂ) : toEuclideanTwo z 1 = z.im := by rfl

/-- Euclidean norm preservation `‖toEuclideanTwo z‖ = ‖z‖`. -/
@[simp]
theorem norm_toEuclideanTwo (z : ℂ) : ‖toEuclideanTwo z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Fin.sum_univ_two, Complex.normSq_apply]
  simp [toEuclideanTwo_def, sq]

/-- `toEuclideanTwo 0 = 0`. -/
@[simp]
theorem toEuclideanTwo_zero : toEuclideanTwo 0 = 0 := by ext i; fin_cases i <;> simp

/-- Additivity of `toEuclideanTwo`. -/
@[simp]
theorem toEuclideanTwo_add (z w : ℂ) :
    toEuclideanTwo (z + w) = toEuclideanTwo z + toEuclideanTwo w := by
  ext i; fin_cases i <;> simp

/-- Subtractivity of `toEuclideanTwo`. -/
@[simp]
theorem toEuclideanTwo_sub (z w : ℂ) :
    toEuclideanTwo (z - w) = toEuclideanTwo z - toEuclideanTwo w := by
  ext i; fin_cases i <;> simp

/-- `toEuclideanTwo` commutes with finite sums. -/
theorem toEuclideanTwo_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    toEuclideanTwo (∑ j ∈ s, f j) = ∑ j ∈ s, toEuclideanTwo (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [toEuclideanTwo_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toEuclideanTwo_add, ih]

/-- Continuity of `toEuclideanTwo`. -/
@[fun_prop]
theorem continuous_toEuclideanTwo : Continuous toEuclideanTwo := by
  rw [show toEuclideanTwo = WithLp.toLp 2 ∘ (fun z : ℂ ↦ ![z.re, z.im]) from rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

/-- A sequence with `|ω n| → ∞` tends to `cocompact ℝ`. -/
theorem tendsto_cocompact_of_abs_atTop {ω : ℕ → ℝ}
    (hω : Tendsto (fun n ↦ |ω n|) atTop atTop) : Tendsto ω atTop (cocompact ℝ) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro s hs; obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [hω.eventually (eventually_gt_atTop R)] with n hn
  refine hKs fun hmem ↦ ?_
  have hb := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb; linarith

/-- Marginal expectation of a continuous function of coordinate `j` under `Measure.pi`. -/
theorem integral_eval_pi {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (j : Fin N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) :
    ∫ x : Fin N → ℝ, g (x j) ∂(Measure.pi fun _ : Fin N ↦ μ) = ∫ y : ℝ, g y ∂μ := by
  calc ∫ x : Fin N → ℝ, g (x j) ∂(Measure.pi fun _ : Fin N ↦ μ)
      = ∫ y : ℝ, g y ∂((Measure.pi fun _ : Fin N ↦ μ).map (Function.eval j)) :=
          (integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y : ℝ, g y ∂μ := by rw [(measurePreserving_eval (fun _ : Fin N ↦ μ) j).map_eq]

/-- Expectation of `toEuclideanTwo (c * exp(2π i ω y))` under symmetric sampling PDF `p`. -/
theorem integral_toEuclideanTwo_mul_exp_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (c : ℂ) (ω : ℝ) :
    ∫ y : ℝ, toEuclideanTwo (c * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (y : ℂ)))
      ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      toEuclideanTwo (c * (samplingCharFun p ω : ℂ)) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦
    toEuclideanTwo (c * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (y : ℂ)))
  have hf_int : Integrable f μ :=
    Integrable.of_bound (continuous_toEuclideanTwo.comp (by fun_prop)).aestronglyMeasurable ‖c‖
      (.of_forall fun y ↦ by
        dsimp [f]; rw [norm_toEuclideanTwo, norm_mul,
          show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
            ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have hcos_int : Integrable (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun y : ℝ ↦ Real.sin (2 * Real.pi * ω * y)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hexp (y : ℝ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ)) =
      (Real.cos (2 * Real.pi * ω * y) : ℂ) +
        (Real.sin (2 * Real.pi * ω * y) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
        ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h0_pt : (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0) (f y)) =
      fun y ↦ c.re * Real.cos (2 * Real.pi * ω * y) - c.im * Real.sin (2 * Real.pi * ω * y) := by
    ext y; change (f y) 0 = _; dsimp [f]; rw [toEuclideanTwo_apply_zero, hexp]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h1_pt : (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) 1) (f y)) =
      fun y ↦ c.re * Real.sin (2 * Real.pi * ω * y) + c.im * Real.cos (2 * Real.pi * ω * y) := by
    ext y; change (f y) 1 = _; dsimp [f]; rw [toEuclideanTwo_apply_one, hexp]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  apply PiLp.ext; intro i
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ y, f y ∂μ) = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf_int]
  fin_cases i
  · change ∫ y, (EuclideanSpace.proj (𝕜 := ℝ) 0) (f y) ∂μ = _
    rw [h0_pt, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_cos_samplingPDF hp,
      integral_sin_samplingPDF hp, mul_zero, sub_zero]
    simp [toEuclideanTwo_apply_zero]
  · change ∫ y, (EuclideanSpace.proj (𝕜 := ℝ) 1) (f y) ∂μ = _
    rw [h1_pt, integral_add (hsin_int.const_mul _) (hcos_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_cos_samplingPDF hp,
      integral_sin_samplingPDF hp, mul_zero, zero_add]
    simp [toEuclideanTwo_apply_one]

/-! ### 4. Asymptotic Sub-Gaussian Cosine Exponential Bound -/

private lemma integral_cexp_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω : ℝ) :
    ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (y : ℂ))
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      (samplingCharFun p ω : ℂ) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  let f : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (y : ℂ))
  have hf_int : Integrable f μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun y ↦ by
      dsimp [f]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
          ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hre : (∫ y, f y ∂μ).re = samplingCharFun p ω := by
    change Complex.reCLM (∫ y, f y ∂μ) = samplingCharFun p ω
    rw [← Complex.reCLM.integral_comp_comm hf_int]
    simp_rw [Complex.reCLM_apply]
    have hpt : (fun y : ℝ ↦ (f y).re) = fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y) := by
      ext y; dsimp [f]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
          ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [hpt, integral_cos_samplingPDF hp ω]
  have him : (∫ y, f y ∂μ).im = 0 := by
    change Complex.imCLM (∫ y, f y ∂μ) = 0
    rw [← Complex.imCLM.integral_comp_comm hf_int]
    simp_rw [Complex.imCLM_apply]
    have hpt : (fun y : ℝ ↦ (f y).im) = fun y : ℝ ↦ Real.sin (2 * Real.pi * ω * y) := by
      ext y; dsimp [f]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
          ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    rw [hpt, integral_sin_samplingPDF hp ω]
  exact Complex.ext (by simpa using hre) (by simpa using him)

private lemma integral_cexp_mul_sub_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (m : ℤ) (ω ψ : ℝ) :
    ∫ y : ℝ, Complex.exp ((m : ℂ) * ((2 * Real.pi * ω * y - ψ : ℝ) : ℂ) * Complex.I)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I)) *
        (samplingCharFun p ((m : ℝ) * ω) : ℂ) := by
  have hpt (y : ℝ) :
      Complex.exp ((m : ℂ) * ((2 * Real.pi * ω * y - ψ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((m : ℂ) * (ψ : ℂ) * Complex.I)) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * ω : ℝ) : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hpt, integral_const_mul, integral_cexp_samplingPDF hp ((m : ℝ) * ω)]

private lemma integral_cos_sub_samplingPDF {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω ψ : ℝ) :
    ∫ y : ℝ, Real.cos (2 * Real.pi * ω * y - ψ)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      Real.cos ψ * samplingCharFun p ω := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  have hc_int : Integrable (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hs_int : Integrable (fun y : ℝ ↦ Real.sin (2 * Real.pi * ω * y)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hpt : (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y - ψ)) =
      fun y : ℝ ↦ Real.cos ψ * Real.cos (2 * Real.pi * ω * y) +
        Real.sin ψ * Real.sin (2 * Real.pi * ω * y) := by
    ext y; rw [Real.cos_sub]; ring
  rw [hpt, integral_add (hc_int.const_mul _) (hs_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_cos_samplingPDF hp ω,
    integral_sin_samplingPDF hp ω, mul_zero, add_zero]

private lemma exp_sub_sum_le (x : ℝ) (N : ℕ) :
    |Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ)| ≤
      |x| ^ N / (N.factorial : ℝ) * Real.exp |x| := by
  have hsum := Real.summable_pow_div_factorial x
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hexp_x : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp_abs : Real.exp |x| = ∑' m : ℕ, |x| ^ m / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hdiff : Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ) =
      ∑' m : ℕ, x ^ (m + N) / ((m + N).factorial : ℝ) := by
    rw [hexp_x, ← hsplit]; ring
  have hs_tail : Summable (fun m : ℕ ↦ ‖x ^ (m + N) / ((m + N).factorial : ℝ)‖) := by
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      (summable_nat_add_iff N).mpr (Real.summable_pow_div_factorial |x|)
  have hterm_le (m : ℕ) :
      ‖x ^ (m + N) / ((m + N).factorial : ℝ)‖ ≤
        (|x| ^ N / (N.factorial : ℝ)) * (|x| ^ m / (m.factorial : ℝ)) := by
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hfac : (m.factorial * N.factorial : ℝ) ≤ ((m + N).factorial : ℝ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + N)
      rw [Nat.add_sub_cancel_left] at hch
      have hpos : 1 ≤ (m + N).choose m := Nat.choose_pos (by omega)
      have hnat : m.factorial * N.factorial ≤ (m + N).factorial := by
        calc m.factorial * N.factorial ≤ (m + N).choose m * (m.factorial * N.factorial) :=
              Nat.le_mul_of_pos_left _ hpos
          _ = (m + N).choose m * m.factorial * N.factorial := by ring
          _ = (m + N).factorial := hch
      exact_mod_cast hnat
    have hpow : |x| ^ (m + N) = |x| ^ N * |x| ^ m := by rw [pow_add, mul_comm]
    calc |x| ^ (m + N) / ((m + N).factorial : ℝ)
        ≤ |x| ^ (m + N) / (m.factorial * N.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (|x| ^ N / (N.factorial : ℝ)) * (|x| ^ m / (m.factorial : ℝ)) := by
            rw [hpow]; ring
  rw [hdiff]
  calc |∑' m : ℕ, x ^ (m + N) / ((m + N).factorial : ℝ)|
      ≤ ∑' m : ℕ, ‖x ^ (m + N) / ((m + N).factorial : ℝ)‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail
    _ ≤ ∑' m : ℕ, (|x| ^ N / (N.factorial : ℝ)) * (|x| ^ m / (m.factorial : ℝ)) :=
          hs_tail.tsum_le_tsum hterm_le ((Real.summable_pow_div_factorial |x|).mul_left _)
    _ = (|x| ^ N / (N.factorial : ℝ)) * ∑' m : ℕ, |x| ^ m / (m.factorial : ℝ) := tsum_mul_left
    _ = |x| ^ N / (N.factorial : ℝ) * Real.exp |x| := by rw [hexp_abs]

private lemma sum_even_range_two_mul_add_one (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * M + 1), (if Even k then f k else 0) =
      ∑ m ∈ Finset.range (M + 1), f (2 * m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun m ↦ f (2 * m)) (M + 1)]
    have hodd : ¬ Even (2 * M + 1) := fun ⟨k, hk⟩ ↦ by omega
    have heven : Even (2 * M + 1 + 1) := ⟨M + 1, by omega⟩
    rw [ite_eq_right hodd, ite_eq_left heven, show 2 * M + 1 + 1 = 2 * (M + 1) by omega, add_zero]

private lemma integral_cos_sub_pow_samplingPDF_le {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (ω ψ η : ℝ) (k : ℕ)
    (hη : ∀ m : ℕ, 1 ≤ m → |samplingCharFun p ((m : ℝ) * ω)| ≤ η) :
    ∫ y : ℝ, Real.cos (2 * Real.pi * ω * y - ψ) ^ k
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤
      (if Even k then (2 : ℝ)⁻¹ ^ k * (k.choose (k / 2) : ℝ) else 0) + η := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans (hη 1 le_rfl)
  let θ : ℝ → ℝ := fun y ↦ 2 * Real.pi * ω * y - ψ
  let g : ℕ → ℝ → ℂ := fun j y ↦ (k.choose j : ℂ) *
    Complex.exp (((2 * (j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ y : ℂ) * Complex.I)
  have hcos_pt (y : ℝ) : ((Real.cos (θ y) ^ k : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ ^ k * ∑ j ∈ Finset.range (k + 1), g j y := by
    have hcos1 : ((Real.cos (θ y) : ℝ) : ℂ) = (2 : ℂ)⁻¹ *
        (Complex.exp ((θ y : ℂ) * Complex.I) + Complex.exp (-(θ y : ℂ) * Complex.I)) := by
      rw [Complex.exp_mul_I,
        show -(θ y : ℂ) * Complex.I = ((-θ y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [Complex.ofReal_pow, hcos1, mul_pow, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    dsimp [g]; rw [mul_comm _ (k.choose j : ℂ)]
    congr 2; zify [hjk]; ring
  have hg_int (j : ℕ) : Integrable (g j) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by dsimp [g]; fun_prop))
      (k.choose j : ℝ) (.of_forall fun y ↦ by
        dsimp [g]
        rw [norm_mul, Complex.norm_natCast,
          show ((2 * (j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ y : ℂ) * Complex.I =
            ((((2 * (j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ y : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have hint_eq : ((∫ y, Real.cos (θ y) ^ k ∂μ : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ ^ k * ∑ j ∈ Finset.range (k + 1), ∫ y, g j y ∂μ := by
    have hco : ∫ y, ((Real.cos (θ y) ^ k : ℝ) : ℂ) ∂μ =
        ((∫ y, Real.cos (θ y) ^ k ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun y ↦ Real.cos (θ y) ^ k)
    rw [← hco]
    simp_rw [hcos_pt]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hg_int j]
  let zeroTerm : ℝ := if Even k then (2 : ℝ)⁻¹ ^ k * (k.choose (k / 2) : ℝ) else 0
  have hzero_sum : (zeroTerm : ℂ) = (2 : ℂ)⁻¹ ^ k *
      ∑ j ∈ Finset.range (k + 1),
        if 2 * (j : ℤ) - (k : ℤ) = 0 then ∫ y, g j y ∂μ else 0 := by
    by_cases hk : Even k
    · obtain ⟨m, hm⟩ := hk
      have hm_eq : k / 2 = m := by omega
      have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single m (fun j _ hjm ↦ ite_eq_right (by omega))
          (fun h ↦ absurd hmem h), ite_eq_left (by omega)]
      have hgm : ∫ y, g m y ∂μ = (k.choose m : ℂ) := by
        have hconst : (fun y : ℝ ↦ g m y) = fun _ ↦ (k.choose m : ℂ) := by
          ext y; dsimp [g]; rw [show 2 * (m : ℤ) - (k : ℤ) = 0 by omega]; simp
        rw [hconst, integral_const, probReal_univ, one_smul]
      rw [hgm]; dsimp [zeroTerm]; rw [ite_eq_left ⟨m, hm⟩, hm_eq]; push_cast; ring
    · have h0 : ∀ j : ℕ, 2 * (j : ℤ) - (k : ℤ) ≠ 0 := fun j h ↦ hk ⟨j, by omega⟩
      simp [zeroTerm, hk, h0]
  have hterm_norm (j : ℕ) :
      ‖if 2 * (j : ℤ) - (k : ℤ) = 0 then (0 : ℂ) else ∫ y, g j y ∂μ‖ ≤
        (k.choose j : ℝ) * η := by
    split_ifs with hz
    · rw [norm_zero]; exact mul_nonneg (Nat.cast_nonneg _) hη_nn
    · let d : ℤ := 2 * (j : ℤ) - (k : ℤ)
      have hd_ne : d ≠ 0 := hz
      have hgi : ∫ y, g j y ∂μ = (k.choose j : ℂ) *
          (Complex.exp (-((d : ℂ) * (ψ : ℂ) * Complex.I)) *
            (samplingCharFun p ((d : ℝ) * ω) : ℂ)) := by
        dsimp [g, θ]
        rw [integral_const_mul, integral_cexp_mul_sub_samplingPDF hp d ω ψ]
      rw [hgi, norm_mul, norm_mul, Complex.norm_natCast,
        show -((d : ℂ) * (ψ : ℂ) * Complex.I) = ((-((d : ℝ) * ψ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hd_nat : 1 ≤ d.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd_ne)
      rcases Int.eq_nat_or_neg d with ⟨m, hm | hm⟩
      · rw [hm]; exact hη m (by simpa [hm] using hd_nat)
      · have hneg : |samplingCharFun p ((d : ℝ) * ω)| = |samplingCharFun p ((m : ℝ) * ω)| := by
          rw [hm]; push_cast; rw [neg_mul, samplingCharFun_neg]
        rw [hneg]
        exact hη m (by simpa [hm, Int.natAbs_neg] using hd_nat)
  have hrem_abs : |∫ y, Real.cos (θ y) ^ k ∂μ - zeroTerm| ≤ η := by
    have hsubC : (((∫ y, Real.cos (θ y) ^ k ∂μ - zeroTerm : ℝ) : ℂ)) =
        (2 : ℂ)⁻¹ ^ k * ∑ j ∈ Finset.range (k + 1),
          (if 2 * (j : ℤ) - (k : ℤ) = 0 then (0 : ℂ) else ∫ y, g j y ∂μ) := by
      rw [Complex.ofReal_sub, hint_eq, hzero_sum, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsubC, norm_mul, norm_pow, norm_inv,
      Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ ^ k * ‖∑ j ∈ Finset.range (k + 1),
            if 2 * (j : ℤ) - (k : ℤ) = 0 then (0 : ℂ) else ∫ y, g j y ∂μ‖
        ≤ (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (k + 1),
            ‖if 2 * (j : ℤ) - (k : ℤ) = 0 then (0 : ℂ) else ∫ y, g j y ∂μ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * η :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_norm j) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ k * ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * η) := by
            rw [Finset.sum_mul]
      _ = (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * η) := by
            have h2k : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [h2k]
      _ = η := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hrem_abs).1).trans_eq (by dsimp [zeroTerm])

/-- Uniform asymptotic sub-Gaussian cosine exponential bound under a symmetric sampling PDF:
for any `0 < δ ≤ 1`, once `|ω|` is sufficiently large, the expected exponential of
`r * cos (2π ω y - ψ)` satisfies `E[exp (r * cos (...))] ≤ exp (r * |φ(ω)| + ((1 + δ) / 4) * r²)`
for all `r ≥ 0` and all phases `ψ : ℝ`. -/
theorem integral_exp_cos_samplingPDF_le {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Ω₀ : ℝ, ∀ ω : ℝ, Ω₀ ≤ |ω| → ∀ r : ℝ, 0 ≤ r → ∀ ψ : ℝ,
      ∫ y : ℝ, Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ))
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ≤
        Real.exp (r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  let ε : ℝ := min 1 (δ / 4)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_leδ : ε ≤ δ / 4 := min_le_right _ _
  have hlim_pow : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial 4).tendsto_atTop_zero
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim_pow.eventually (gt_mem_nhds (by positivity : 0 < (δ * ε ^ 2 / 8) / Real.exp 4)))
  have htail_M :
      (4 : ℝ) ^ (2 * M + 1) / (((2 * M + 1).factorial : ℕ) : ℝ) * Real.exp 4 ≤
        δ * ε ^ 2 / 8 := by
    have hlt := hM (2 * M + 1) (by omega)
    exact ((lt_div_iff₀ (Real.exp_pos 4)).mp hlt).le
  let η : ℝ := min (δ / 3) ((δ * ε ^ 2 / 8) / Real.exp 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_δ : η ≤ δ / 3 := min_le_left _ _
  have hη_le_tail : η ≤ (δ * ε ^ 2 / 8) / Real.exp 4 := min_le_right _ _
  have hmem : {t : ℝ | |samplingCharFun p t| < η} ∈ cocompact ℝ := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
      (tendsto_samplingCharFun_cocompact hp) (Metric.ball_mem_nhds 0 hη_pos)
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 0 + 1, fun ω hω r hr ψ ↦ ?_⟩
  have hge1 : R₀ + 1 ≤ |ω| := le_trans (by linarith [le_max_left R₀ 0]) hω
  have hchar_le : ∀ m : ℕ, 1 ≤ m → |samplingCharFun p ((m : ℝ) * ω)| ≤ η := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmul : |ω| ≤ (m : ℝ) * |ω| := le_mul_of_one_le_left (abs_nonneg ω) hm1
    have habs : R₀ < |(m : ℝ) * ω| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      linarith
    have hnotK : (m : ℝ) * ω ∉ K := fun hmemK ↦ by
      have hb := hR₀ hmemK
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      linarith
    have hball : (m : ℝ) * ω ∈ {t : ℝ | |samplingCharFun p t| < η} := hK_sub hnotK
    exact hball.le
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ))) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp r)
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hr (Real.cos_le_one _)))
  rcases le_or_gt 4 r with hr4 | hr_lt4
  · calc ∫ y : ℝ, Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ)) ∂μ
        ≤ ∫ _ : ℝ, Real.exp (r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2) ∂μ :=
            integral_mono hint_exp (integrable_const _) fun y ↦ Real.exp_le_exp.mpr (by
              have h1 : r * Real.cos (2 * Real.pi * ω * y - ψ) ≤ r :=
                mul_le_of_le_one_right hr (Real.cos_le_one _)
              have h2 : r ≤ ((1 + δ) / 4) * r ^ 2 := by nlinarith
              nlinarith [mul_nonneg hr (abs_nonneg (samplingCharFun p ω))])
      _ = Real.exp (r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2) := by simp
  · rcases le_or_gt r ε with hrε | hεr
    · let c_quad : ℝ := 1 / 2 + 2 / 9 * ε
      have hc_quad_nn : 0 ≤ c_quad := by dsimp [c_quad]; positivity
      have hpt_small (y : ℝ) :
          Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ)) ≤
            1 + r * Real.cos (2 * Real.pi * ω * y - ψ) +
              c_quad * r ^ 2 * Real.cos (2 * Real.pi * ω * y - ψ) ^ 2 := by
        let u : ℝ := r * Real.cos (2 * Real.pi * ω * y - ψ)
        have hu_abs : |u| ≤ ε := by
          dsimp [u]
          rw [abs_mul, abs_of_nonneg hr]
          exact (mul_le_of_le_one_right hr (Real.abs_cos_le_one _)).trans hrε
        have hu1 : |u| ≤ 1 := hu_abs.trans hε_le1
        have hbd := Real.exp_bound hu1 (by norm_num : 0 < 3)
        have hsum3 : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        rw [hsum3] at hbd
        have hrem : |u| ^ 3 * (((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * 3)) ≤
            2 / 9 * ε * u ^ 2 := by
          have hconst : (((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * 3)) = 2 / 9 := by
            norm_num [Nat.factorial]
          rw [hconst, show |u| ^ 3 = |u| * u ^ 2 by rw [pow_succ', sq_abs]]
          nlinarith [sq_nonneg u]
        have hu_sq : u ^ 2 = r ^ 2 * Real.cos (2 * Real.pi * ω * y - ψ) ^ 2 := by
          dsimp [u]; ring
        have hupper := (abs_sub_le_iff.mp hbd).1
        dsimp [c_quad]
        linarith [hupper, hrem, hu_sq]
      have hint_cos1 : Integrable (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y - ψ)) μ :=
        Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hint_cos2 : Integrable (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y - ψ) ^ 2) μ :=
        Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
      have hint_rhs : Integrable (fun y : ℝ ↦ 1 + r * Real.cos (2 * Real.pi * ω * y - ψ) +
          c_quad * r ^ 2 * Real.cos (2 * Real.pi * ω * y - ψ) ^ 2) μ :=
        ((integrable_const 1).add (hint_cos1.const_mul r)).add
          (hint_cos2.const_mul (c_quad * r ^ 2))
      have hint_c1 : ∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ∂μ ≤ |samplingCharFun p ω| := by
        rw [integral_cos_sub_samplingPDF hp ω ψ]
        calc Real.cos ψ * samplingCharFun p ω
            ≤ |Real.cos ψ * samplingCharFun p ω| := le_abs_self _
          _ = |Real.cos ψ| * |samplingCharFun p ω| := abs_mul _ _
          _ ≤ 1 * |samplingCharFun p ω| :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |samplingCharFun p ω| := one_mul _
      have hint_c2 : ∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ^ 2 ∂μ ≤ (1 + δ / 3) / 2 := by
        have hcos2 : (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y - ψ) ^ 2) =
            fun y : ℝ ↦ (1 + Real.cos (2 * Real.pi * (2 * ω) * y - 2 * ψ)) / 2 := by
          ext y
          have h2 := Real.cos_two_mul (2 * Real.pi * ω * y - ψ)
          rw [show 2 * (2 * Real.pi * ω * y - ψ) = 2 * Real.pi * (2 * ω) * y - 2 * ψ by ring]
            at h2
          linarith
        have hc2_int : Integrable (fun y : ℝ ↦ Real.cos (2 * Real.pi * (2 * ω) * y - 2 * ψ)) μ :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
            (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
        rw [hcos2, integral_div, integral_add (integrable_const 1) hc2_int,
          integral_const, probReal_univ, one_smul, integral_cos_sub_samplingPDF hp (2 * ω) (2 * ψ)]
        have hphi2 : |samplingCharFun p (2 * ω)| ≤ δ / 3 := by
          simpa using (hchar_le 2 (by norm_num)).trans hη_le_δ
        have hterm : Real.cos (2 * ψ) * samplingCharFun p (2 * ω) ≤ δ / 3 := by
          calc Real.cos (2 * ψ) * samplingCharFun p (2 * ω)
              ≤ |Real.cos (2 * ψ) * samplingCharFun p (2 * ω)| := le_abs_self _
            _ = |Real.cos (2 * ψ)| * |samplingCharFun p (2 * ω)| := abs_mul _ _
            _ ≤ 1 * (δ / 3) := mul_le_mul (Real.abs_cos_le_one _) hphi2 (abs_nonneg _) zero_le_one
            _ = δ / 3 := one_mul _
        linarith
      have hquad_coeff : c_quad * ((1 + δ / 3) / 2) ≤ (1 + δ) / 4 := by
        have hε_bound : c_quad ≤ 1 / 2 + 2 / 9 * (δ / 4) := by dsimp [c_quad]; linarith
        have h1 : (1 / 2 + 2 / 9 * (δ / 4)) * ((1 + δ / 3) / 2) =
            (1 + 4 / 9 * δ + 1 / 27 * δ ^ 2) / 4 := by ring
        have h2 : c_quad * ((1 + δ / 3) / 2) ≤
            (1 / 2 + 2 / 9 * (δ / 4)) * ((1 + δ / 3) / 2) :=
          mul_le_mul_of_nonneg_right hε_bound (by positivity)
        have hδsq : δ ^ 2 ≤ δ := by nlinarith
        linarith
      calc ∫ y : ℝ, Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ)) ∂μ
          ≤ ∫ y : ℝ, (1 + r * Real.cos (2 * Real.pi * ω * y - ψ) +
              c_quad * r ^ 2 * Real.cos (2 * Real.pi * ω * y - ψ) ^ 2) ∂μ :=
              integral_mono hint_exp hint_rhs hpt_small
        _ = 1 + r * (∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ∂μ) +
              c_quad * r ^ 2 * (∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ^ 2 ∂μ) := by
              rw [integral_add
                  (f := fun y ↦ 1 + r * Real.cos (2 * Real.pi * ω * y - ψ))
                  (g := fun y ↦ c_quad * r ^ 2 * Real.cos (2 * Real.pi * ω * y - ψ) ^ 2)
                  ((integrable_const 1).add (hint_cos1.const_mul r))
                  (hint_cos2.const_mul (c_quad * r ^ 2)),
                integral_add (f := fun _ ↦ (1 : ℝ))
                  (g := fun y ↦ r * Real.cos (2 * Real.pi * ω * y - ψ))
                  (integrable_const 1) (hint_cos1.const_mul r),
                integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
        _ ≤ 1 + r * |samplingCharFun p ω| + c_quad * r ^ 2 * ((1 + δ / 3) / 2) := by
              gcongr
        _ ≤ 1 + r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2 := by
              have hr2 : (c_quad * ((1 + δ / 3) / 2)) * r ^ 2 ≤ ((1 + δ) / 4) * r ^ 2 :=
                mul_le_mul_of_nonneg_right hquad_coeff (sq_nonneg r)
              linarith
        _ ≤ Real.exp (r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2) := by
              linarith [Real.add_one_le_exp (r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2)]
    · let N : ℕ := 2 * M + 1
      let P_N : ℝ → ℝ := fun y ↦
        ∑ k ∈ Finset.range N, (r ^ k / (k.factorial : ℝ)) *
          Real.cos (2 * Real.pi * ω * y - ψ) ^ k
      have hpt_mid (y : ℝ) :
          Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ)) ≤ P_N y + δ * ε ^ 2 / 8 := by
        let u : ℝ := r * Real.cos (2 * Real.pi * ω * y - ψ)
        have hu_abs : |u| ≤ 4 := by
          dsimp [u]; rw [abs_mul, abs_of_nonneg hr]
          exact ((mul_le_of_le_one_right hr (Real.abs_cos_le_one _)).trans hr_lt4.le)
        have hexp_bd := exp_sub_sum_le u N
        have hP_eq : ∑ k ∈ Finset.range N, u ^ k / (k.factorial : ℝ) = P_N y := by
          dsimp [P_N, u]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_pow]; ring
        have hrem_bd : |u| ^ N / (N.factorial : ℝ) * Real.exp |u| ≤ δ * ε ^ 2 / 8 := by
          have h1 : |u| ^ N ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (abs_nonneg _) hu_abs N
          have h2 : Real.exp |u| ≤ Real.exp 4 := Real.exp_le_exp.mpr hu_abs
          have h3 : |u| ^ N / (N.factorial : ℝ) * Real.exp |u| ≤
              (4 : ℝ) ^ N / (N.factorial : ℝ) * Real.exp 4 :=
            mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) h2
              (Real.exp_pos _).le (by positivity)
          exact h3.trans (by simpa [N] using htail_M)
        rw [hP_eq] at hexp_bd
        linarith [(abs_sub_le_iff.mp hexp_bd).1, hrem_bd]
      have hcos_k_int (k : ℕ) : Integrable (fun y : ℝ ↦ Real.cos (2 * Real.pi * ω * y - ψ) ^ k) μ :=
        Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
      have hP_int : Integrable (fun y : ℝ ↦ P_N y + δ * ε ^ 2 / 8) μ :=
        (integrable_finsetSum _ fun k _ ↦ (hcos_k_int k).const_mul _).add (integrable_const _)
      have hint_P : ∫ y, P_N y ∂μ =
          ∑ k ∈ Finset.range N, (r ^ k / (k.factorial : ℝ)) *
            ∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ^ k ∂μ := by
        dsimp [P_N]
        rw [integral_finsetSum _ fun k _ ↦ (hcos_k_int k).const_mul _]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      have hsum_cos_le :
          (∑ k ∈ Finset.range N, (r ^ k / (k.factorial : ℝ)) *
            ∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ^ k ∂μ) ≤
            (∑ k ∈ Finset.range N, if Even k then
              (r ^ k / (k.factorial : ℝ)) * ((2 : ℝ)⁻¹ ^ k * (k.choose (k / 2) : ℝ)) else 0) +
              (∑ k ∈ Finset.range N, r ^ k / (k.factorial : ℝ)) * η := by
        have hterm (k : ℕ) :
            (r ^ k / (k.factorial : ℝ)) * ∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ^ k ∂μ ≤
              (if Even k then
                (r ^ k / (k.factorial : ℝ)) * ((2 : ℝ)⁻¹ ^ k * (k.choose (k / 2) : ℝ)) else 0) +
                (r ^ k / (k.factorial : ℝ)) * η := by
          have h1 := mul_le_mul_of_nonneg_left (a := r ^ k / (k.factorial : ℝ))
            (integral_cos_sub_pow_samplingPDF_le hp ω ψ η k hchar_le) (by positivity)
          by_cases hk : Even k <;> simp [hk, mul_add] at h1 ⊢ <;> linarith
        calc ∑ k ∈ Finset.range N, (r ^ k / (k.factorial : ℝ)) *
                ∫ y, Real.cos (2 * Real.pi * ω * y - ψ) ^ k ∂μ
            ≤ ∑ k ∈ Finset.range N, ((if Even k then
                (r ^ k / (k.factorial : ℝ)) * ((2 : ℝ)⁻¹ ^ k * (k.choose (k / 2) : ℝ)) else 0) +
                (r ^ k / (k.factorial : ℝ)) * η) := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
      have heven_le :
          (∑ k ∈ Finset.range N, if Even k then
            (r ^ k / (k.factorial : ℝ)) * ((2 : ℝ)⁻¹ ^ k * (k.choose (k / 2) : ℝ)) else 0) ≤
            Real.exp (r ^ 2 / 4) := by
        rw [show N = 2 * M + 1 from rfl, sum_even_range_two_mul_add_one]
        have hterm_eq (m : ℕ) :
            (r ^ (2 * m) / ((2 * m).factorial : ℝ)) *
                ((2 : ℝ)⁻¹ ^ (2 * m) * ((2 * m).choose (2 * m / 2) : ℝ)) =
              (r ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2) := by
          rw [show 2 * m / 2 = m by omega]
          have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
          rw [show 2 * m - m = m by omega] at hch
          have hchR : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 =
              ((2 * m).factorial : ℝ) := by exact_mod_cast by linarith [hch, sq m.factorial]
          have hmpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have hch_ne : ((2 * m).choose m : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
          have hdiv : ((2 * m).choose m : ℝ) / ((2 * m).factorial : ℝ) =
              ((m.factorial : ℝ) ^ 2)⁻¹ := by
            rw [div_eq_inv_mul, ← hchR, mul_inv]
            field_simp [hmpos.ne', hch_ne]
          calc (r ^ (2 * m) / ((2 * m).factorial : ℝ)) *
                ((2 : ℝ)⁻¹ ^ (2 * m) * ((2 * m).choose m : ℝ))
              = (r ^ 2) ^ m * (4 : ℝ)⁻¹ ^ m *
                  (((2 * m).choose m : ℝ) / ((2 * m).factorial : ℝ)) := by
                  rw [show r ^ (2 * m) = (r ^ 2) ^ m by rw [pow_mul],
                    show (2 : ℝ)⁻¹ ^ (2 * m) = (4 : ℝ)⁻¹ ^ m by rw [pow_mul]; norm_num]
                  ring
            _ = (r ^ 2) ^ m * (4 : ℝ)⁻¹ ^ m * ((m.factorial : ℝ) ^ 2)⁻¹ := by rw [hdiv]
            _ = (r ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2) := by
                  rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, inv_pow]
        simp_rw [hterm_eq]
        calc ∑ m ∈ Finset.range (M + 1), (r ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2)
            ≤ ∑ m ∈ Finset.range (M + 1), (r ^ 2 / 4) ^ m / (m.factorial : ℝ) := by
                refine Finset.sum_le_sum fun m _ ↦ div_le_div_of_nonneg_left (by positivity)
                  (by exact_mod_cast Nat.factorial_pos m) ?_
                have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by
                  exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
                nlinarith
          _ ≤ Real.exp (r ^ 2 / 4) := Real.sum_le_exp_of_nonneg (by positivity) (M + 1)
      have hosc_le : (∑ k ∈ Finset.range N, r ^ k / (k.factorial : ℝ)) * η ≤ δ * ε ^ 2 / 8 := by
        have hsum_exp : ∑ k ∈ Finset.range N, r ^ k / (k.factorial : ℝ) ≤ Real.exp 4 :=
          (Real.sum_le_exp_of_nonneg hr N).trans (Real.exp_le_exp.mpr hr_lt4.le)
        calc (∑ k ∈ Finset.range N, r ^ k / (k.factorial : ℝ)) * η
            ≤ Real.exp 4 * ((δ * ε ^ 2 / 8) / Real.exp 4) :=
                mul_le_mul hsum_exp hη_le_tail hη_pos.le (Real.exp_pos _).le
          _ = δ * ε ^ 2 / 8 := mul_div_cancel₀ _ (Real.exp_pos _).ne'
      have hεr_sq : ε ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hε_pos.le hεr.le 2
      have h1exp : 1 ≤ Real.exp (r ^ 2 / 4) := Real.one_le_exp (by positivity)
      have hdr2 : 0 ≤ δ * r ^ 2 / 4 := by positivity
      calc ∫ y : ℝ, Real.exp (r * Real.cos (2 * Real.pi * ω * y - ψ)) ∂μ
          ≤ ∫ y : ℝ, (P_N y + δ * ε ^ 2 / 8) ∂μ := integral_mono hint_exp hP_int hpt_mid
        _ = ∫ y, P_N y ∂μ + δ * ε ^ 2 / 8 := by
              rw [integral_add (integrable_finsetSum _ fun k _ ↦ (hcos_k_int k).const_mul _)
                  (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ Real.exp (r ^ 2 / 4) + δ * ε ^ 2 / 4 := by rw [hint_P]; linarith
        _ ≤ Real.exp (r ^ 2 / 4) + δ * r ^ 2 / 4 := by
              have : δ * ε ^ 2 / 4 ≤ δ * r ^ 2 / 4 := by nlinarith
              linarith
        _ ≤ Real.exp (r ^ 2 / 4) * (1 + δ * r ^ 2 / 4) := by nlinarith
        _ ≤ Real.exp (r ^ 2 / 4) * Real.exp (δ * r ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left (add_comm 1 (δ * r ^ 2 / 4) ▸ Real.add_one_le_exp _)
                (Real.exp_pos _).le
        _ = Real.exp (((1 + δ) / 4) * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (r * |samplingCharFun p ω| + ((1 + δ) / 4) * r ^ 2) :=
              Real.exp_le_exp.mpr (le_add_of_nonneg_left (mul_nonneg hr (abs_nonneg _)))

end Papers.arxiv_2503_00492
