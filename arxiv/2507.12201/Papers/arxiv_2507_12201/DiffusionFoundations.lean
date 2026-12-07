module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tian, Pengfei Jin, Mingze Yuan, Na Li,
   Bo Zeng, Quanzheng Li, "RODS: Robust Optimization Inspired Diffusion Sampling for Detecting
   and Reducing Hallucination in Generative Models", arXiv:2507.12201 (v2),
   https://arxiv.org/abs/2507.12201v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Optimization.TrustRegion.QuadraticModel

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Diffusion Foundations and Continuation-Method Equivalence

This module formalizes the mathematical foundations of score-based diffusion sampling and its
equivalence to numerical continuation optimization under standard Lean axioms.

## Main declarations

- **Probability Flow ODE and EDM Parameterizations**:
  `pfOdeVelocity`, `edmPfOdeVelocity`, `edm_integrated_variance`, `pfOdeVelocity_edm_eq`,
  `edm_parameterizations_eq`.
- **Isotropic Gaussian Densities, Mixtures, and Convolution**:
  `isoGaussianDensity`, `isoGaussianDensity_pos`, `isoGaussianDensity_nonneg`,
  `isoGaussianDensity_real_eq_gaussianPDFReal`, `gaussianMixtureDensity`,
  `gaussianMixtureDensity_pos`, `gaussianMixtureDensity_nonneg`,
  `integral_gaussianMixtureDensity_conv`.
- **Posterior Responsibilities, Score, and Tweedie MMSE Denoiser**:
  `posteriorWeight`, `posteriorWeight_nonneg`, `sum_posteriorWeight_eq_one`,
  `tildeWeight`, `tildeWeight_nonneg`, `sum_tildeWeight_eq_one`, `mmseDenoiser`,
  `hasGradientAt_neg_log_gaussianMixtureDensity`, `tweedie_denoiser_eq_smul_gradient`.
- **Continuation Objective, Exact Landscape Bridge, Convexity, and Asymptotics**:
  `continuationReg`, `continuationObj`, `neg_log_gaussianMixtureDensity_eq_continuationObj_add`,
  `continuationObj_le_iff_neg_log_le`, `isMinOn_continuationObj_iff`,
  `setOf_isMinOn_continuationObj_eq`, `isLocalMin_continuationObj_iff`,
  `hasGradientAt_continuationObj`, `gradient_continuationObj_eq`,
  `continuationObj_zero`, `continuous_continuationObj`, `tendsto_continuationObj_zero`,
  `continuationReg_nonpos`, `antitoneOn_continuationReg`, `posteriorCovCLM`,
  `inner_posteriorCovCLM_nonneg`, `inner_posteriorCovCLM_le`,
  `hasFDerivAt_gradient_continuationObj`, `gradHessian_continuationObj_eq`,
  `strictConvexOn_continuationObj_of_large_time`,
  `existsUnique_isMinOn_continuationObj_of_large_time`, `exists_isMinOn_continuationObj`,
  `tendsto_rescaled_continuationObj_sub_atTop`.

## Source correspondence

- Section 2.1 (Diffusion Model): forward SDE, probability flow ODE, EDM schedule, parameterizations
  via score/noise/denoiser, and Gaussian convolution `p_t = p_0 * N(0, t^2 I)`.
- Section 3 (Procedure Equivalence) and Appendix A.1: continuation-method objective `f_t`, exact
  bridge to `-log p_t`, equivalence of global and local minimizers, `t = 0` boundary recovery,
  joint continuity, monotonic smoothing penalty, exact gradient and Hessian, strict convexity and
  unique global minimizer for large `T`, and `T -> infinity` rescaled quadratic limit.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_12201

open Filter MeasureTheory Real
open scoped InnerProductSpace Topology

/-! ## Probability Flow ODE and EDM Parameterizations -/

/-- Drift-diffusion probability flow ODE velocity field
`drift x t - (1 / 2) * diffCoeff t ^ 2 • score x t`. -/
noncomputable def pfOdeVelocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (drift : E → ℝ → E) (diffCoeff : ℝ → ℝ) (score : E → ℝ → E) (x : E) (t : ℝ) : E :=
  drift x t - ((1 / 2 : ℝ) * diffCoeff t ^ 2) • score x t

/-- Definitional formula for `pfOdeVelocity`. -/
lemma pfOdeVelocity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (drift : E → ℝ → E) (diffCoeff : ℝ → ℝ) (score : E → ℝ → E) :
    pfOdeVelocity drift diffCoeff score =
      fun x t ↦ drift x t - ((1 / 2 : ℝ) * diffCoeff t ^ 2) • score x t := rfl

/-- Pointwise evaluation of `pfOdeVelocity`. -/
@[simp, grind =]
lemma pfOdeVelocity_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (drift : E → ℝ → E) (diffCoeff : ℝ → ℝ) (score : E → ℝ → E) (x : E) (t : ℝ) :
    pfOdeVelocity drift diffCoeff score x t =
      drift x t - ((1 / 2 : ℝ) * diffCoeff t ^ 2) • score x t := rfl

/-- EDM probability flow ODE velocity field `(-t) • score x t`. -/
noncomputable def edmPfOdeVelocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (score : E → ℝ → E) (x : E) (t : ℝ) : E :=
  (-t) • score x t

/-- Definitional formula for `edmPfOdeVelocity`. -/
lemma edmPfOdeVelocity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (score : E → ℝ → E) :
    edmPfOdeVelocity score = fun x t ↦ (-t) • score x t := rfl

/-- Pointwise evaluation of `edmPfOdeVelocity`. -/
@[simp, grind =]
lemma edmPfOdeVelocity_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (score : E → ℝ → E) (x : E) (t : ℝ) :
    edmPfOdeVelocity score x t = (-t) • score x t := rfl

/-- The integrated squared diffusion coefficient `∫ s in 0..t, (√(2 * s)) ^ 2` equals `t ^ 2`
for `0 ≤ t`. -/
theorem edm_integrated_variance (t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (√(2 * s)) ^ 2 = t ^ 2 := by
  have hcongr : ∫ s in (0 : ℝ)..t, (√(2 * s)) ^ 2 = ∫ s in (0 : ℝ)..t, 2 * s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact Real.sq_sqrt (by linarith [hs.1])
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s :=
    fun s _ ↦ by simpa using hasDerivAt_pow 2 s
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable 0 t)]
  ring

/-- Specializing the general probability flow ODE velocity to zero drift and diffusion coefficient
`s ↦ √(2 * s)` recovers the EDM velocity field for `0 ≤ t`. -/
theorem pfOdeVelocity_edm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (score : E → ℝ → E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    pfOdeVelocity (fun _ _ ↦ (0 : E)) (fun s ↦ √(2 * s)) score x t =
      edmPfOdeVelocity score x t := by
  rw [pfOdeVelocity_apply, edmPfOdeVelocity_apply, zero_sub, ← neg_smul,
    Real.sq_sqrt (by linarith)]
  congr 1; ring

/-- Equivalence of the score, noise-prediction, and denoising parameterizations of the EDM
probability flow ODE for nonzero noise scale `t ≠ 0`. -/
theorem edm_parameterizations_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (score eps D : E → ℝ → E) (x : E) {t : ℝ} (ht : t ≠ 0)
    (heps : eps x t = t • score x t) (hD : D x t = x + (t ^ 2) • score x t) :
    edmPfOdeVelocity score x t = -eps x t ∧
      edmPfOdeVelocity score x t = (1 / t) • (x - D x t) := by
  refine ⟨by rw [edmPfOdeVelocity_apply, heps, neg_smul], ?_⟩
  rw [edmPfOdeVelocity_apply, hD, sub_add_cancel_left, smul_neg, smul_smul, ← neg_smul]
  congr 1; field_simp

/-! ## Isotropic Gaussian Densities, Mixtures, and Convolution -/

/-- Isotropic Gaussian probability density on a real inner product space `E` with mean `μ` and
scalar variance `v`. -/
noncomputable def isoGaussianDensity (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : E) (v : ℝ) (x : E) : ℝ :=
  (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-‖x - μ‖ ^ 2 / (2 * v))

/-- Definitional formula for `isoGaussianDensity`. -/
lemma isoGaussianDensity_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : E) (v : ℝ) :
    isoGaussianDensity E μ v = fun x ↦
      (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * v)) := rfl

/-- Pointwise evaluation of `isoGaussianDensity`. -/
@[simp, grind =]
lemma isoGaussianDensity_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : E) (v : ℝ) (x : E) :
    isoGaussianDensity E μ v x =
      (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * v)) := rfl

/-- Positivity of `isoGaussianDensity` for positive variance `0 < v`. -/
theorem isoGaussianDensity_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : E) {v : ℝ} (hv : 0 < v) (x : E) :
    0 < isoGaussianDensity E μ v x := by
  rw [isoGaussianDensity_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Nonnegativity of `isoGaussianDensity` for nonnegative variance `0 ≤ v`. -/
theorem isoGaussianDensity_nonneg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : E) {v : ℝ} (hv : 0 ≤ v) (x : E) :
    0 ≤ isoGaussianDensity E μ v x := by
  rw [isoGaussianDensity_apply]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

/-- On `ℝ`, `isoGaussianDensity ℝ μ v x` coincides with Mathlib's
`ProbabilityTheory.gaussianPDFReal μ v.toNNReal x` for all real `v`. -/
theorem isoGaussianDensity_real_eq_gaussianPDFReal (μ v x : ℝ) :
    isoGaussianDensity ℝ μ v x = ProbabilityTheory.gaussianPDFReal μ v.toNNReal x := by
  rw [isoGaussianDensity_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hv0 : v.toNNReal = 0 := Real.toNNReal_of_nonpos hv.le
    have hneg : 2 * Real.pi * v < 0 := by nlinarith [Real.pi_pos]
    rw [hv0, NNReal.coe_zero, mul_zero, Real.sqrt_zero, inv_zero, zero_mul,
      Real.rpow_def_of_neg hneg]
    have hcos : Real.cos (-(1 : ℝ) / 2 * Real.pi) = 0 := by
      have : -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two]
    rw [hcos, mul_zero, zero_mul]
  · simp only [Real.toNNReal_zero, NNReal.coe_zero, mul_zero, Real.sqrt_zero, inv_zero, zero_mul]
    rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.coe_toNNReal v hv.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1; ring_nf

/-- Finite isotropic Gaussian mixture density `∑ i, w i * isoGaussianDensity E (μ i) v x`. -/
noncomputable def gaussianMixtureDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) : ℝ :=
  ∑ i : Fin K, w i * isoGaussianDensity E (μ i) v x

/-- Definitional formula for `gaussianMixtureDensity`. -/
lemma gaussianMixtureDensity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) :
    gaussianMixtureDensity w μ v =
      fun x ↦ ∑ i : Fin K, w i * isoGaussianDensity E (μ i) v x := rfl

/-- Pointwise evaluation of `gaussianMixtureDensity`. -/
@[simp, grind =]
lemma gaussianMixtureDensity_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) :
    gaussianMixtureDensity w μ v x =
      ∑ i : Fin K, w i * isoGaussianDensity E (μ i) v x := rfl

/-- Nonnegativity of `gaussianMixtureDensity` when weights and variance are nonnegative. -/
theorem gaussianMixtureDensity_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hv : 0 ≤ v) :
    0 ≤ gaussianMixtureDensity w μ v x := by
  rw [gaussianMixtureDensity_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_nonneg i) (isoGaussianDensity_nonneg E (μ i) hv x)

/-- Any finite family summing to `1` has at least one strictly positive entry. -/
private lemma exists_pos_of_sum_eq_one {K : ℕ} {w : Fin K → ℝ} (hw_sum : ∑ i, w i = 1) :
    ∃ i₀ : Fin K, 0 < w i₀ := by
  by_contra! hle
  exact lt_irrefl (0 : ℝ) (calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = ∑ i : Fin K, w i := hw_sum.symm
    _ ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i)

/-- Strict positivity of `gaussianMixtureDensity` when weights form a probability simplex and
variance is positive. -/
theorem gaussianMixtureDensity_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hv : 0 < v) :
    0 < gaussianMixtureDensity w μ v x := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one hw_sum
  rw [gaussianMixtureDensity_apply]
  refine lt_of_lt_of_le (mul_pos hi₀ (isoGaussianDensity_pos E (μ i₀) hv x)) ?_
  exact Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (hw_nonneg i) (isoGaussianDensity_nonneg E (μ i) hv.le x))
    (Finset.mem_univ i₀)

/-- One-dimensional Gaussian convolution identity for positive variances `v₁, v₂ > 0`. -/
private lemma integral_oneDim_gaussian_conv {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (m x : ℝ) :
    ∫ r : ℝ,
      ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(r - m) ^ 2 / (2 * v₁))) *
        ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - r) ^ 2 / (2 * v₂))) =
      (2 * Real.pi * (v₁ + v₂)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(x - m) ^ 2 / (2 * (v₁ + v₂))) := by
  set A : ℝ := (v₁ + v₂) / (2 * v₁ * v₂)
  set c : ℝ := (v₂ * m + v₁ * x) / (v₁ + v₂)
  set B : ℝ := (x - m) ^ 2 / (2 * (v₁ + v₂))
  have hA : 0 < A := by positivity
  have hexp : ∀ r : ℝ,
      -(r - m) ^ 2 / (2 * v₁) + -(x - r) ^ 2 / (2 * v₂) = -B + -A * (r - c) ^ 2 := fun r ↦ by
    simp only [A, c, B]; field_simp; ring
  have hrew : (fun r : ℝ ↦
      ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(r - m) ^ 2 / (2 * v₁))) *
        ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - r) ^ 2 / (2 * v₂)))) =
      fun r : ℝ ↦ ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) *
        (2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-B)) *
        Real.exp (-A * (r - c) ^ 2) := funext fun r ↦ by
    rw [mul_mul_mul_comm, ← Real.exp_add, hexp r, Real.exp_add]
    ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-A * u ^ 2)) c,
    integral_gaussian A]
  have hpref : (2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) *
      √(Real.pi / A) = (2 * Real.pi * (v₁ + v₂)) ^ (-(1 : ℝ) / 2) := by
    have hp : ∀ u : ℝ, 0 < u → (2 * Real.pi * u) ^ (-(1 : ℝ) / 2) = (√(2 * Real.pi * u))⁻¹ :=
      fun u hu ↦ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; ring_nf
    rw [hp v₁ hv₁, hp v₂ hv₂, hp (v₁ + v₂) (by positivity)]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, inv_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [A]; field_simp
  rw [mul_assoc, mul_comm (Real.exp (-B)) _, ← mul_assoc, hpref]
  simp only [B, neg_div]

/-- Integrability of the product of two isotropic Gaussian densities on `ℝ` in the convolution
integral. -/
private lemma integrable_oneDim_gaussian_conv {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (m x : ℝ) :
    Integrable (fun r : ℝ ↦
      ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(r - m) ^ 2 / (2 * v₁))) *
        ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - r) ^ 2 / (2 * v₂)))) := by
  set C : ℝ := (2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2)
  have hbase : Integrable (fun r : ℝ ↦ C * Real.exp (-(2 * v₁)⁻¹ * (r - m) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * v₁)⁻¹)).comp_sub_right m).const_mul C
  refine hbase.mono' (by fun_prop) (Filter.Eventually.of_forall fun r ↦ ?_)
  have hexp_le : Real.exp (-(x - r) ^ 2 / (2 * v₂)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  rw [Real.norm_of_nonneg (by positivity)]
  calc ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(r - m) ^ 2 / (2 * v₁))) *
        ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - r) ^ 2 / (2 * v₂)))
      ≤ ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(r - m) ^ 2 / (2 * v₁))) *
          ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * 1) := by gcongr
    _ = C * Real.exp (-(2 * v₁)⁻¹ * (r - m) ^ 2) := by simp only [C]; ring_nf

/-- Factorization of `isoGaussianDensity` on `EuclideanSpace ℝ (Fin d)` into a product of
one-dimensional densities across coordinates. -/
private lemma isoGaussianDensity_euclidean_eq_prod {d : ℕ}
    (μ x : EuclideanSpace ℝ (Fin d)) {v : ℝ} (hv : 0 < v) :
    isoGaussianDensity (EuclideanSpace ℝ (Fin d)) μ v x =
      ∏ j : Fin d, ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(x j - μ j) ^ 2 / (2 * v))) := by
  rw [isoGaussianDensity_apply, finrank_euclideanSpace_fin, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · rw [← Real.rpow_natCast ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2)) d,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1

private lemma integrable_and_integral_finset_sum' {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨(ha_int.add hs_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl),
      by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- Single-component Gaussian convolution on `EuclideanSpace ℝ (Fin d)`. -/
private lemma integral_isoGaussianDensity_conv {d : ℕ}
    (m x : EuclideanSpace ℝ (Fin d)) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v₁ y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y)) ∧
    ∫ y : EuclideanSpace ℝ (Fin d),
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v₁ y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y) =
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m (v₁ + v₂) x := by
  let g : Fin d → ℝ → ℝ := fun j r ↦
    ((2 * Real.pi * v₁) ^ (-(1 : ℝ) / 2) * Real.exp (-(r - m j) ^ 2 / (2 * v₁))) *
      ((2 * Real.pi * v₂) ^ (-(1 : ℝ) / 2) * Real.exp (-(x j - r) ^ 2 / (2 * v₂)))
  have hcomp : ∀ y : Fin d → ℝ, (∏ j : Fin d, g j (y j)) =
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v₁
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) y) *
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂
        (x - (MeasurableEquiv.toLp 2 (Fin d → ℝ)) y) := fun y ↦ by
    simp only [MeasurableEquiv.coe_toLp, isoGaussianDensity_euclidean_eq_prod _ _ hv₁,
      isoGaussianDensity_euclidean_eq_prod _ _ hv₂, PiLp.zero_apply, sub_zero,
      PiLp.sub_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ rfl
  have hp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hint_pi : Integrable (fun y : Fin d → ℝ ↦ ∏ j : Fin d, g j (y j)) :=
    MeasureTheory.Integrable.fintype_prod fun j ↦
      integrable_oneDim_gaussian_conv hv₁ hv₂ (m j) (x j)
  have hint_eucl : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v₁ y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y)) := by
    rw [← hp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    simpa only [Function.comp_def, ← hcomp] using hint_pi
  refine ⟨hint_eucl, ?_⟩
  have hint_map : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v₁ y *
          isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y))
      ((volume : Measure (Fin d → ℝ)).map ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ))) := by
    rw [hp.map_eq]; exact hint_eucl.aestronglyMeasurable
  conv_lhs =>
    rw [← hp.map_eq, integral_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable
      hint_map]
  simp_rw [← hcomp]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod,
    isoGaussianDensity_euclidean_eq_prod m x (by positivity)]
  exact Finset.prod_congr rfl fun j _ ↦ integral_oneDim_gaussian_conv hv₁ hv₂ (m j) (x j)

/-- Exact Gaussian convolution identity `p_t = p_0 * N(0, t^2 I)` on `EuclideanSpace ℝ (Fin d)`
for `0 < σ₀` and `t ≠ 0`. -/
theorem integral_gaussianMixtureDensity_conv {d K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : t ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      gaussianMixtureDensity w μ (σ₀ ^ 2) y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 (t ^ 2) (x - y) =
      gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x := by
  have hv₁ : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hv₂ : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussianMixtureDensity w μ (σ₀ ^ 2) y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 (t ^ 2) (x - y)) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin K,
        w i * (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (μ i) (σ₀ ^ 2) y *
          isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 (t ^ 2) (x - y)) := by
    ext y; rw [gaussianMixtureDensity_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, (integrable_and_integral_finset_sum' Finset.univ fun i _ ↦
      (integral_isoGaussianDensity_conv (μ i) x hv₁ hv₂).1.const_mul (w i)).2,
    gaussianMixtureDensity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, (integral_isoGaussianDensity_conv (μ i) x hv₁ hv₂).2]

/-! ## Posterior Responsibilities, Score, and Tweedie MMSE Denoiser -/

/-- Posterior responsibility weight `w i * N(x | μ i, v) / p_v(x)` of mixture component `i`. -/
noncomputable def posteriorWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) (i : Fin K) : ℝ :=
  w i * isoGaussianDensity E (μ i) v x / gaussianMixtureDensity w μ v x

/-- Definitional formula for `posteriorWeight`. -/
lemma posteriorWeight_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) :
    posteriorWeight w μ v x =
      fun i ↦ w i * isoGaussianDensity E (μ i) v x / gaussianMixtureDensity w μ v x := rfl

/-- Pointwise evaluation of `posteriorWeight`. -/
@[simp, grind =]
lemma posteriorWeight_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) (i : Fin K) :
    posteriorWeight w μ v x i =
      w i * isoGaussianDensity E (μ i) v x / gaussianMixtureDensity w μ v x := rfl

/-- Nonnegativity of `posteriorWeight` when weights and variance are nonnegative. -/
theorem posteriorWeight_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) (i : Fin K)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hv : 0 ≤ v) :
    0 ≤ posteriorWeight w μ v x i := by
  rw [posteriorWeight_apply]
  exact div_nonneg (mul_nonneg (hw_nonneg i) (isoGaussianDensity_nonneg E (μ i) hv x))
    (gaussianMixtureDensity_nonneg w μ v x hw_nonneg hv)

/-- Posterior responsibility weights sum to `1` when `w` lies in the probability simplex and
variance `v` is positive. -/
theorem sum_posteriorWeight_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (hv : 0 < v) :
    ∑ i : Fin K, posteriorWeight w μ v x i = 1 := by
  simp_rw [posteriorWeight_apply, ← Finset.sum_div, ← gaussianMixtureDensity_apply]
  exact div_self (gaussianMixtureDensity_pos w μ v x hw_nonneg hw_sum hv).ne'

/-- Clean-data posterior responsibility weight `w i * N(x | μ i, σ₀^2) / p_0(x)`. -/
noncomputable def tildeWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ : ℝ) (x : E) (i : Fin K) : ℝ :=
  posteriorWeight w μ (σ₀ ^ 2) x i

/-- Definitional formula for `tildeWeight` in terms of `posteriorWeight`. -/
lemma tildeWeight_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ : ℝ) (x : E) :
    tildeWeight w μ σ₀ x = fun i ↦ posteriorWeight w μ (σ₀ ^ 2) x i := rfl

/-- Pointwise evaluation of `tildeWeight`. -/
@[simp, grind =]
lemma tildeWeight_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ : ℝ) (x : E) (i : Fin K) :
    tildeWeight w μ σ₀ x i =
      w i * isoGaussianDensity E (μ i) (σ₀ ^ 2) x / gaussianMixtureDensity w μ (σ₀ ^ 2) x := rfl

/-- Nonnegativity of `tildeWeight` when mixture weights are nonnegative. -/
theorem tildeWeight_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ : ℝ) (x : E) (i : Fin K)
    (hw_nonneg : ∀ j, 0 ≤ w j) :
    0 ≤ tildeWeight w μ σ₀ x i :=
  posteriorWeight_nonneg w μ (σ₀ ^ 2) x i hw_nonneg (sq_nonneg σ₀)

/-- Clean-data posterior weights sum to `1` when `w` lies in the probability simplex and
`0 < σ₀`. -/
theorem sum_tildeWeight_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ : ℝ) (x : E)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) (hσ₀ : 0 < σ₀) :
    ∑ i : Fin K, tildeWeight w μ σ₀ x i = 1 :=
  sum_posteriorWeight_eq_one w μ (σ₀ ^ 2) x hw_nonneg hw_sum (sq_pos_of_pos hσ₀)

/-- Exact Bayes MMSE denoiser `E[x₀ | x_t = x]` for the isotropic Gaussian mixture model. -/
noncomputable def mmseDenoiser {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) (x : E) : E :=
  ∑ i : Fin K, posteriorWeight w μ (σ₀ ^ 2 + t ^ 2) x i •
    ((σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) • x + (t ^ 2 / (σ₀ ^ 2 + t ^ 2)) • μ i)

/-- Definitional formula for `mmseDenoiser`. -/
lemma mmseDenoiser_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) :
    mmseDenoiser w μ σ₀ t = fun x ↦
      ∑ i : Fin K, posteriorWeight w μ (σ₀ ^ 2 + t ^ 2) x i •
        ((σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) • x + (t ^ 2 / (σ₀ ^ 2 + t ^ 2)) • μ i) := rfl

/-- Pointwise evaluation of `mmseDenoiser`. -/
@[simp, grind =]
lemma mmseDenoiser_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) (x : E) :
    mmseDenoiser w μ σ₀ t x =
      ∑ i : Fin K, posteriorWeight w μ (σ₀ ^ 2 + t ^ 2) x i •
        ((σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) • x + (t ^ 2 / (σ₀ ^ 2 + t ^ 2)) • μ i) := rfl

private lemma hasGradientAt_isoGaussianDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : E) {v : ℝ} (hv : 0 < v) (x : E) :
    HasGradientAt (fun y ↦ isoGaussianDensity E μ v y)
      ((-(1 / v) * isoGaussianDensity E μ v x) • (x - μ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : E ↦ -‖y - μ‖ ^ 2 / (2 * v))
      ((-(1 / (2 * v))) • (InnerProductSpace.toDual ℝ E) ((2 : ℝ) • (x - μ))) x :=
    ((TauCeti.hasGradientAt_norm_sq_sub μ x).hasFDerivAt.const_mul
      (-(1 / (2 * v)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)
  have h2 := ((Real.hasDerivAt_exp _).comp_hasFDerivAt x h1).const_mul
    ((2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (isoGaussianDensity_apply E μ v y).symm)).congr_fderiv ?_
  rw [← map_smul, ← map_smul, ← map_smul, isoGaussianDensity_apply, smul_smul, smul_smul,
    smul_smul]
  congr 2
  have hcoeff : -(1 / (2 * v)) * (2 : ℝ) = -(1 / v) := by field_simp
  linear_combination ((2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-‖x - μ‖ ^ 2 / (2 * v))) * hcoeff

/-- Exact gradient of the negative log-mixture density
`y ↦ -Real.log (gaussianMixtureDensity w μ v y)` for positive variance `0 < v`. -/
theorem hasGradientAt_neg_log_gaussianMixtureDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {v : ℝ} (hv : 0 < v) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (x : E) :
    HasGradientAt (fun y ↦ -Real.log (gaussianMixtureDensity w μ v y))
      ((1 / v) • (x - ∑ i : Fin K, posteriorWeight w μ v x i • μ i)) x := by
  have hmix : HasGradientAt (fun y ↦ gaussianMixtureDensity w μ v y)
      (∑ i : Fin K, (-(1 / v) * (w i * isoGaussianDensity E (μ i) v x)) • (x - μ i)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hrew : (fun y ↦ gaussianMixtureDensity w μ v y) =
        ∑ i : Fin K, fun y ↦ w i * isoGaussianDensity E (μ i) v y := by
      ext y; simp [gaussianMixtureDensity_apply]
    rw [hrew, map_sum]
    refine HasFDerivAt.sum fun i _ ↦ ?_
    convert (hasGradientAt_isoGaussianDensity (μ i) hv x).hasFDerivAt.const_mul (w i) using 1
    rw [← map_smul, smul_smul]; congr 2; ring
  have hp_pos : 0 < gaussianMixtureDensity w μ v x :=
    gaussianMixtureDensity_pos w μ v x hw_nonneg hw_sum hv
  have hcomp : HasGradientAt (fun y ↦ -Real.log (gaussianMixtureDensity w μ v y))
      (-(gaussianMixtureDensity w μ v x)⁻¹ •
        ∑ i : Fin K, (-(1 / v) * (w i * isoGaussianDensity E (μ i) v x)) • (x - μ i)) x :=
    (Real.hasDerivAt_log hp_pos.ne').neg.comp_hasGradientAt hmix
  have hsum1 : ∑ i : Fin K, posteriorWeight w μ v x i = 1 :=
    sum_posteriorWeight_eq_one w μ v x hw_nonneg hw_sum hv
  have hsplit : (1 / v) • (x - ∑ i : Fin K, posteriorWeight w μ v x i • μ i) =
      ∑ i : Fin K, (1 / v * posteriorWeight w μ v x i) • (x - μ i) := by
    calc (1 / v) • (x - ∑ i : Fin K, posteriorWeight w μ v x i • μ i)
        = (1 / v) • x - (1 / v) • ∑ i : Fin K, posteriorWeight w μ v x i • μ i := smul_sub _ _ _
      _ = (∑ i : Fin K, (1 / v * posteriorWeight w μ v x i) • x) -
            (∑ i : Fin K, (1 / v * posteriorWeight w μ v x i) • μ i) := by
          congr 1
          · rw [← Finset.sum_smul, ← Finset.mul_sum, hsum1, mul_one]
          · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
      _ = ∑ i : Fin K, ((1 / v * posteriorWeight w μ v x i) • x -
            (1 / v * posteriorWeight w μ v x i) • μ i) := (@Finset.sum_sub_distrib _ _ _ _ _ _).symm
      _ = ∑ i : Fin K, (1 / v * posteriorWeight w μ v x i) • (x - μ i) :=
          Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hgrad_eq : -(gaussianMixtureDensity w μ v x)⁻¹ •
      ∑ i : Fin K, (-(1 / v) * (w i * isoGaussianDensity E (μ i) v x)) • (x - μ i) =
      (1 / v) • (x - ∑ i : Fin K, posteriorWeight w μ v x i • μ i) := by
    rw [hsplit, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, posteriorWeight_apply]
    congr 1
    have hp_ne : gaussianMixtureDensity w μ v x ≠ 0 := hp_pos.ne'
    field_simp
  rwa [hgrad_eq] at hcomp

/-- Gradient formula for `y ↦ -Real.log (gaussianMixtureDensity w μ v y)`. -/
theorem gradient_neg_log_gaussianMixtureDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {v : ℝ} (hv : 0 < v) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (x : E) :
    gradient (fun y ↦ -Real.log (gaussianMixtureDensity w μ v y)) x =
      (1 / v) • (x - ∑ i : Fin K, posteriorWeight w μ v x i • μ i) :=
  (hasGradientAt_neg_log_gaussianMixtureDensity w μ hv hw_nonneg hw_sum x).gradient

/-- Tweedie's denoiser-score identity: for `0 < σ₀` and `t ≠ 0`, the rescaled residual
`(1 / t) • (x - mmseDenoiser w μ σ₀ t x)` equals
`t • gradient (fun y ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) y)) x`. -/
theorem tweedie_denoiser_eq_smul_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : t ≠ 0)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    (1 / t) • (x - mmseDenoiser w μ σ₀ t x) =
      t • gradient (fun y ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) y)) x := by
  have hv : 0 < σ₀ ^ 2 + t ^ 2 := by positivity
  rw [gradient_neg_log_gaussianMixtureDensity w μ hv hw_nonneg hw_sum x, mmseDenoiser_apply]
  set v : ℝ := σ₀ ^ 2 + t ^ 2
  set γ : Fin K → ℝ := fun i ↦ posteriorWeight w μ v x i
  have hsum_γ : ∑ i : Fin K, γ i = 1 :=
    sum_posteriorWeight_eq_one w μ v x hw_nonneg hw_sum hv
  have hmmse : ∑ i : Fin K, γ i • ((σ₀ ^ 2 / v) • x + (t ^ 2 / v) • μ i) =
      (σ₀ ^ 2 / v) • x + (t ^ 2 / v) • ∑ i : Fin K, γ i • μ i := by
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul]
    congr 1
    · rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_γ, one_mul]
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  rw [hmmse]
  have hsub : x - ((σ₀ ^ 2 / v) • x + (t ^ 2 / v) • ∑ i : Fin K, γ i • μ i) =
      (t ^ 2 / v) • (x - ∑ i : Fin K, γ i • μ i) := by
    have hx : x - (σ₀ ^ 2 / v) • x = (t ^ 2 / v) • x := by
      have hc : (1 : ℝ) - σ₀ ^ 2 / v = t ^ 2 / v := by
        have hv_ne : v ≠ 0 := hv.ne'
        simp only [v]; field_simp; ring
      calc x - (σ₀ ^ 2 / v) • x = (1 : ℝ) • x - (σ₀ ^ 2 / v) • x := by rw [one_smul]
        _ = ((1 : ℝ) - σ₀ ^ 2 / v) • x := (sub_smul 1 (σ₀ ^ 2 / v) x).symm
        _ = (t ^ 2 / v) • x := by rw [hc]
    rw [sub_add_eq_sub_sub, hx, ← smul_sub]
  rw [hsub, smul_smul, smul_smul]
  congr 1; field_simp

/-! ## Continuation-Method Equivalence, Regularity, Convexity, and Asymptotics -/

/-- Continuation-method log-sum-exp smoothing penalty term at noise level `t`. -/
noncomputable def continuationReg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) (x : E) : ℝ :=
  -Real.log (∑ i : Fin K, tildeWeight w μ σ₀ x i *
    Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * σ₀ ^ 2 * (σ₀ ^ 2 + t ^ 2))))

/-- Definitional formula for `continuationReg`. -/
lemma continuationReg_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) :
    continuationReg w μ σ₀ t = fun x ↦
      -Real.log (∑ i : Fin K, tildeWeight w μ σ₀ x i *
        Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * σ₀ ^ 2 * (σ₀ ^ 2 + t ^ 2)))) := rfl

/-- Pointwise evaluation of `continuationReg`. -/
@[simp, grind =]
lemma continuationReg_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) (x : E) :
    continuationReg w μ σ₀ t x =
      -Real.log (∑ i : Fin K, tildeWeight w μ σ₀ x i *
        Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * σ₀ ^ 2 * (σ₀ ^ 2 + t ^ 2)))) := rfl

/-- Continuation-method objective function `f_t(x) = -log p_0(x) + continuationReg w μ σ₀ t x`. -/
noncomputable def continuationObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) (x : E) : ℝ :=
  -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x) + continuationReg w μ σ₀ t x

/-- Definitional formula for `continuationObj`. -/
lemma continuationObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) :
    continuationObj w μ σ₀ t = fun x ↦
      -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x) + continuationReg w μ σ₀ t x := rfl

/-- Pointwise evaluation of `continuationObj`. -/
@[simp, grind =]
lemma continuationObj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (σ₀ t : ℝ) (x : E) :
    continuationObj w μ σ₀ t x =
      -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x) + continuationReg w μ σ₀ t x := rfl

/-- Exact bridge relating the convolved negative log-density `-log p_{σ₀^2 + t^2}(x)` to the
continuation objective `continuationObj w μ σ₀ t x` up to an `x`-independent dimension-scaled
log-variance shift. -/
theorem neg_log_gaussianMixtureDensity_eq_continuationObj_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (t : ℝ) (x : E) :
    -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x) =
      continuationObj w μ σ₀ t x -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set v₀ : ℝ := σ₀ ^ 2
  set v : ℝ := σ₀ ^ 2 + t ^ 2
  have hv₀ : 0 < v₀ := sq_pos_of_pos hσ₀
  have hv : 0 < v := by positivity
  have hp₀ : 0 < gaussianMixtureDensity w μ v₀ x :=
    gaussianMixtureDensity_pos w μ v₀ x hw_nonneg hw_sum hv₀
  have hcomp : ∀ i : Fin K, isoGaussianDensity E (μ i) v x =
      (v₀ / v) ^ (d / 2) * isoGaussianDensity E (μ i) v₀ x *
        Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * v₀ * v)) := fun i ↦ by
    rw [isoGaussianDensity_apply, isoGaussianDensity_apply]
    have hpref : (2 * Real.pi * v) ^ (-d / 2) =
        (v₀ / v) ^ (d / 2) * (2 * Real.pi * v₀) ^ (-d / 2) := by
      have hbase : 2 * Real.pi * v = (2 * Real.pi * v₀) * (v₀ / v)⁻¹ := by field_simp
      rw [hbase, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity)]
      ring_nf
    have hexp : Real.exp (-‖x - μ i‖ ^ 2 / (2 * v)) =
        Real.exp (-‖x - μ i‖ ^ 2 / (2 * v₀)) *
          Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * v₀ * v)) := by
      rw [← Real.exp_add]; congr 1; simp only [v, v₀]; field_simp; ring
    rw [hpref, hexp]; ring
  have hmix : gaussianMixtureDensity w μ v x =
      (v₀ / v) ^ (d / 2) * gaussianMixtureDensity w μ v₀ x *
        (∑ i : Fin K, tildeWeight w μ σ₀ x i *
          Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * v₀ * v))) := by
    rw [gaussianMixtureDensity_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcomp i, tildeWeight_apply]
    have hp₀_ne : gaussianMixtureDensity w μ (σ₀ ^ 2) x ≠ 0 := hp₀.ne'
    simp only [v₀]; field_simp
  have hsum_pos : 0 < ∑ i : Fin K, tildeWeight w μ σ₀ x i *
      Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * v₀ * v)) := by
    have h1 : (1 : ℝ) ≤ ∑ i : Fin K, tildeWeight w μ σ₀ x i *
        Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * v₀ * v)) := calc
      (1 : ℝ) = ∑ i : Fin K, tildeWeight w μ σ₀ x i :=
          (sum_tildeWeight_eq_one w μ σ₀ x hw_nonneg hw_sum hσ₀).symm
      _ = ∑ i : Fin K, tildeWeight w μ σ₀ x i * 1 := by simp
      _ ≤ ∑ i : Fin K, tildeWeight w μ σ₀ x i *
            Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * v₀ * v)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Real.one_le_exp (by positivity)) (tildeWeight_nonneg w μ σ₀ x i hw_nonneg)
    exact lt_of_lt_of_le zero_lt_one h1
  have hrpow_pos : 0 < (v₀ / v) ^ (d / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [hmix, Real.log_mul (mul_pos hrpow_pos hp₀).ne' hsum_pos.ne',
    Real.log_mul hrpow_pos.ne' hp₀.ne', Real.log_rpow (by positivity),
    continuationObj_apply, continuationReg_apply]
  ring

/-- Order equivalence between `continuationObj w μ σ₀ t` and the negative log-mixture density
`-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) ·)`. -/
theorem continuationObj_le_iff_neg_log_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (t : ℝ)
    (x y : E) :
    continuationObj w μ σ₀ t x ≤ continuationObj w μ σ₀ t y ↔
      -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x) ≤
        -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) y) := by
  rw [neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum t x,
    neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum t y]
  exact (sub_le_sub_iff_right
    ((Module.finrank ℝ E : ℝ) / 2 * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)))).symm

/-- Equivalence of constrained and global minimizers between `continuationObj w μ σ₀ t` and
`-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) ·)`. -/
theorem isMinOn_continuationObj_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (t : ℝ)
    (S : Set E) (xStar : E) :
    IsMinOn (continuationObj w μ σ₀ t) S xStar ↔
      IsMinOn (fun x ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x)) S xStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  exact forall₂_congr fun y _ ↦
    continuationObj_le_iff_neg_log_le w μ hσ₀ hw_nonneg hw_sum t xStar y

/-- Equality of global minimizer sets between `continuationObj w μ σ₀ t` and
`-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) ·)`. -/
theorem setOf_isMinOn_continuationObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (t : ℝ) :
    {x : E | IsMinOn (continuationObj w μ σ₀ t) Set.univ x} =
      {x : E | IsMinOn (fun y ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) y))
        Set.univ x} := by
  ext x
  exact isMinOn_continuationObj_iff w μ hσ₀ hw_nonneg hw_sum t Set.univ x

/-- Equivalence of local minimizers between `continuationObj w μ σ₀ t` and
`-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) ·)`. -/
theorem isLocalMin_continuationObj_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (t : ℝ)
    (xStar : E) :
    IsLocalMin (continuationObj w μ σ₀ t) xStar ↔
      IsLocalMin (fun x ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x)) xStar := by
  simp only [IsLocalMin, IsMinFilter]
  simp_rw [continuationObj_le_iff_neg_log_le w μ hσ₀ hw_nonneg hw_sum t xStar]

/-- Exact spatial gradient of `continuationObj w μ σ₀ t` at `x`. -/
theorem hasGradientAt_continuationObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (t : ℝ) (x : E) :
    HasGradientAt (continuationObj w μ σ₀ t)
      ((1 / (σ₀ ^ 2 + t ^ 2)) •
        (x - ∑ i : Fin K, posteriorWeight w μ (σ₀ ^ 2 + t ^ 2) x i • μ i)) x := by
  have hv : 0 < σ₀ ^ 2 + t ^ 2 := by positivity
  have hgrad := hasGradientAt_neg_log_gaussianMixtureDensity w μ hv hw_nonneg hw_sum x
  have hfun : continuationObj w μ σ₀ t =
      fun y ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) y) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) := funext fun y ↦ by
    linarith [neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum t y]
  rw [hfun]
  exact hgrad.add_const _

/-- Gradient formula `gradient (continuationObj w μ σ₀ t) x`. -/
theorem gradient_continuationObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (t : ℝ) (x : E) :
    gradient (continuationObj w μ σ₀ t) x =
      (1 / (σ₀ ^ 2 + t ^ 2)) •
        (x - ∑ i : Fin K, posteriorWeight w μ (σ₀ ^ 2 + t ^ 2) x i • μ i) :=
  (hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum t x).gradient

/-- At `t = 0`, `continuationObj w μ σ₀ 0 x` recovers
`-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x)`. -/
theorem continuationObj_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    continuationObj w μ σ₀ 0 x = -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x) := by
  rw [continuationObj_apply, continuationReg_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one, sum_tildeWeight_eq_one w μ σ₀ x hw_nonneg hw_sum hσ₀, Real.log_one,
    neg_zero, add_zero]

private lemma continuousAt_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of `(t, x) ↦ continuationObj w μ σ₀ t x` on `ℝ × E`. -/
theorem continuous_continuationObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    Continuous (fun p : ℝ × E ↦ continuationObj w μ σ₀ p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have hfun : (fun q : ℝ × E ↦ continuationObj w μ σ₀ q.1 q.2) =
      fun q : ℝ × E ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + q.1 ^ 2) q.2) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + q.1 ^ 2)) := by
    ext q
    linarith [neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀
      hw_nonneg hw_sum q.1 q.2]
  rw [hfun]
  have hv_cont : Continuous (fun q : ℝ × E ↦ σ₀ ^ 2 + q.1 ^ 2) := by fun_prop
  have hv_pos : ∀ q : ℝ × E, 0 < σ₀ ^ 2 + q.1 ^ 2 := fun q ↦ by positivity
  have hiso_cont : ∀ i : Fin K,
      ContinuousAt (fun q : ℝ × E ↦ isoGaussianDensity E (μ i) (σ₀ ^ 2 + q.1 ^ 2) q.2) p := by
    intro i
    simp_rw [isoGaussianDensity_apply]
    have hpow : ContinuousAt
        (fun q : ℝ × E ↦ (2 * Real.pi * (σ₀ ^ 2 + q.1 ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2))
        p :=
      ContinuousAt.rpow_const (by fun_prop)
        (Or.inl (by positivity : 2 * Real.pi * (σ₀ ^ 2 + p.1 ^ 2) ≠ 0))
    have hexp : ContinuousAt
        (fun q : ℝ × E ↦ Real.exp (-‖q.2 - μ i‖ ^ 2 / (2 * (σ₀ ^ 2 + q.1 ^ 2)))) p :=
      Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity))
    exact hpow.mul hexp
  have hmix_cont : ContinuousAt
      (fun q : ℝ × E ↦ gaussianMixtureDensity w μ (σ₀ ^ 2 + q.1 ^ 2) q.2) p := by
    simp_rw [gaussianMixtureDensity_apply]
    exact continuousAt_finset_sum' Finset.univ fun i _ ↦ continuousAt_const.mul (hiso_cont i)
  have hlog1 : ContinuousAt
      (fun q : ℝ × E ↦ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + q.1 ^ 2) q.2)) p :=
    (hmix_cont.log (gaussianMixtureDensity_pos w μ _ p.2 hw_nonneg hw_sum (hv_pos p)).ne').neg
  have hlog2 : ContinuousAt
      (fun q : ℝ × E ↦ (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + q.1 ^ 2))) p :=
    continuousAt_const.mul (ContinuousAt.log
      (ContinuousAt.div continuousAt_const hv_cont.continuousAt (hv_pos p).ne') (by positivity))
  exact hlog1.add hlog2

/-- Pointwise convergence
`continuationObj w μ σ₀ t x → -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x)` as `t → 0`. -/
theorem tendsto_continuationObj_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    Tendsto (fun t ↦ continuationObj w μ σ₀ t x) (𝓝 0)
      (𝓝 (-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2) x))) := by
  have hcont : Continuous (fun t : ℝ ↦ continuationObj w μ σ₀ t x) := by
    change Continuous ((fun p : ℝ × E ↦ continuationObj w μ σ₀ p.1 p.2) ∘ fun t : ℝ ↦ (t, x))
    exact (continuous_continuationObj w μ hσ₀ hw_nonneg hw_sum).comp
      (continuous_id.prodMk continuous_const)
  rw [← continuationObj_zero w μ hσ₀ hw_nonneg hw_sum x]
  exact hcont.continuousAt.tendsto

/-- Nonpositivity of the continuation smoothing penalty `continuationReg w μ σ₀ t x ≤ 0`. -/
theorem continuationReg_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (t : ℝ) (x : E) :
    continuationReg w μ σ₀ t x ≤ 0 := by
  rw [continuationReg_apply, neg_nonpos]
  refine Real.log_nonneg ?_
  calc (1 : ℝ) = ∑ i : Fin K, tildeWeight w μ σ₀ x i :=
        (sum_tildeWeight_eq_one w μ σ₀ x hw_nonneg hw_sum hσ₀).symm
    _ = ∑ i : Fin K, tildeWeight w μ σ₀ x i * 1 := by simp
    _ ≤ ∑ i : Fin K, tildeWeight w μ σ₀ x i *
          Real.exp (‖x - μ i‖ ^ 2 * t ^ 2 / (2 * σ₀ ^ 2 * (σ₀ ^ 2 + t ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Real.one_le_exp (by positivity)) (tildeWeight_nonneg w μ σ₀ x i hw_nonneg)

/-- Monotonicity of the continuation smoothing penalty: `t ↦ continuationReg w μ σ₀ t x` is
antitone on `[0, ∞)` (stronger smoothing at larger noise scale `t`). -/
theorem antitoneOn_continuationReg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    AntitoneOn (fun t ↦ continuationReg w μ σ₀ t x) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  dsimp only
  rw [continuationReg_apply, continuationReg_apply, neg_le_neg_iff]
  have hsum₁_pos : 0 < ∑ i : Fin K, tildeWeight w μ σ₀ x i *
      Real.exp (‖x - μ i‖ ^ 2 * t₁ ^ 2 / (2 * σ₀ ^ 2 * (σ₀ ^ 2 + t₁ ^ 2))) := by
    have h1 : (1 : ℝ) ≤ ∑ i : Fin K, tildeWeight w μ σ₀ x i *
        Real.exp (‖x - μ i‖ ^ 2 * t₁ ^ 2 / (2 * σ₀ ^ 2 * (σ₀ ^ 2 + t₁ ^ 2))) := calc
      (1 : ℝ) = ∑ i : Fin K, tildeWeight w μ σ₀ x i :=
          (sum_tildeWeight_eq_one w μ σ₀ x hw_nonneg hw_sum hσ₀).symm
      _ = ∑ i : Fin K, tildeWeight w μ σ₀ x i * 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Real.one_le_exp (by positivity)) (tildeWeight_nonneg w μ σ₀ x i hw_nonneg)
    exact lt_of_lt_of_le zero_lt_one h1
  refine Real.log_le_log hsum₁_pos (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (tildeWeight_nonneg w μ σ₀ x i hw_nonneg)
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := sq_le_sq' (by linarith [Set.mem_Ici.mp ht₁]) ht₁₂
  have hratio : t₁ ^ 2 / (σ₀ ^ 2 + t₁ ^ 2) ≤ t₂ ^ 2 / (σ₀ ^ 2 + t₂ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc t₁ ^ 2 * (σ₀ ^ 2 + t₂ ^ 2) = t₁ ^ 2 * σ₀ ^ 2 + t₁ ^ 2 * t₂ ^ 2 := by ring
      _ ≤ t₂ ^ 2 * σ₀ ^ 2 + t₁ ^ 2 * t₂ ^ 2 := by gcongr
      _ = t₂ ^ 2 * (σ₀ ^ 2 + t₁ ^ 2) := by ring
  have hfac := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ ‖x - μ i‖ ^ 2 / (2 * σ₀ ^ 2))
  simpa only [div_mul_div_comm, mul_comm (2 * σ₀ ^ 2) _] using hfac

/-- Posterior covariance operator `∑ i, γ_i(x) (μ_i - m(x)) ⊗ (μ_i - m(x))` of the Gaussian
mixture model at variance `v` and point `x`, where `m(x) = ∑ j, γ_j(x) μ_j`. -/
noncomputable def posteriorCovCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) : E →L[ℝ] E :=
  let m := ∑ j : Fin K, posteriorWeight w μ v x j • μ j
  ∑ i : Fin K, posteriorWeight w μ v x i •
    ((innerSL ℝ (μ i - m)).smulRight (μ i - m))

/-- Definitional formula for `posteriorCovCLM`. -/
lemma posteriorCovCLM_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x : E) :
    posteriorCovCLM w μ v x =
      ∑ i : Fin K, posteriorWeight w μ v x i •
        ((innerSL ℝ (μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j)).smulRight
          (μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j)) := rfl

/-- Pointwise application of `posteriorCovCLM`. -/
@[simp, grind =]
lemma posteriorCovCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x u : E) :
    posteriorCovCLM w μ v x u =
      ∑ i : Fin K, posteriorWeight w μ v x i •
        (⟪μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j, u⟫_ℝ •
          (μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j)) := by
  rw [posteriorCovCLM_def]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private lemma inner_posteriorCovCLM_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (v : ℝ) (x u : E) :
    ⟪u, posteriorCovCLM w μ v x u⟫_ℝ =
      ∑ i : Fin K, posteriorWeight w μ v x i *
        ⟪μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j, u⟫_ℝ ^ 2 := by
  rw [posteriorCovCLM_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm u _]; ring

private lemma sum_smul_sub_sum_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (γ : Fin K → ℝ) (μ : Fin K → E)
    (hsum_γ : ∑ i : Fin K, γ i = 1) :
    ∑ i : Fin K, γ i • (μ i - ∑ j : Fin K, γ j • μ j) = 0 := by
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_γ, one_smul, sub_self]

private lemma sum_posteriorWeight_mul_inner_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (γ : Fin K → ℝ) (μ : Fin K → E)
    (hsum_γ : ∑ i : Fin K, γ i = 1) (u : E) :
    ∑ i : Fin K, γ i * ⟪μ i - ∑ j : Fin K, γ j • μ j, u⟫_ℝ = 0 := by
  calc ∑ i : Fin K, γ i * ⟪μ i - ∑ j : Fin K, γ j • μ j, u⟫_ℝ
      = ∑ i : Fin K, ⟪γ i • (μ i - ∑ j : Fin K, γ j • μ j), u⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    _ = ⟪∑ i : Fin K, γ i • (μ i - ∑ j : Fin K, γ j • μ j), u⟫_ℝ := (sum_inner _ _ _).symm
    _ = ⟪(0 : E), u⟫_ℝ := by rw [sum_smul_sub_sum_smul_eq_zero γ μ hsum_γ]
    _ = 0 := inner_zero_left u

/-- Positive semidefiniteness of `posteriorCovCLM` for nonnegative weights and variance. -/
theorem inner_posteriorCovCLM_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {v : ℝ}
    (hv : 0 ≤ v) (hw_nonneg : ∀ i, 0 ≤ w i) (x u : E) :
    0 ≤ ⟪u, posteriorCovCLM w μ v x u⟫_ℝ := by
  rw [inner_posteriorCovCLM_eq]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (posteriorWeight_nonneg w μ v x i hw_nonneg hv) (sq_nonneg _)

/-- Operator quadratic-form upper bound `⟪u, posteriorCovCLM w μ v x u⟫_ℝ ≤ R ^ 2 * ‖u‖ ^ 2`
when all component means `μ i` lie in a closed ball of radius `R` around some center `c`. -/
theorem inner_posteriorCovCLM_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {v : ℝ} (hv : 0 < v)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) {c : E} {R : ℝ}
    (hR : ∀ i, ‖μ i - c‖ ≤ R) (x u : E) :
    ⟪u, posteriorCovCLM w μ v x u⟫_ℝ ≤ R ^ 2 * ‖u‖ ^ 2 := by
  set γ : Fin K → ℝ := fun i ↦ posteriorWeight w μ v x i
  set m : E := ∑ j : Fin K, γ j • μ j
  have hsum_γ : ∑ i : Fin K, γ i = 1 :=
    sum_posteriorWeight_eq_one w μ v x hw_nonneg hw_sum hv
  have hmean_zero : ∑ i : Fin K, γ i * ⟪μ i - m, u⟫_ℝ = 0 :=
    sum_posteriorWeight_mul_inner_sub_eq_zero γ μ hsum_γ u
  have hvar : ⟪u, posteriorCovCLM w μ v x u⟫_ℝ ≤ ∑ i : Fin K, γ i * ⟪μ i - c, u⟫_ℝ ^ 2 := by
    rw [inner_posteriorCovCLM_eq]
    have hexp : ∑ i : Fin K, γ i * ⟪μ i - c, u⟫_ℝ ^ 2 =
        (∑ i : Fin K, γ i * ⟪μ i - m, u⟫_ℝ ^ 2) +
          2 * ⟪m - c, u⟫_ℝ * (∑ i : Fin K, γ i * ⟪μ i - m, u⟫_ℝ) +
          (∑ i : Fin K, γ i) * ⟪m - c, u⟫_ℝ ^ 2 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hid : μ i - c = (μ i - m) + (m - c) := by abel
      rw [hid, inner_add_left]; ring
    rw [hexp, hmean_zero, hsum_γ, mul_zero, add_zero, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine hvar.trans ?_
  calc ∑ i : Fin K, γ i * ⟪μ i - c, u⟫_ℝ ^ 2
      ≤ ∑ i : Fin K, γ i * (R ^ 2 * ‖u‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
          (posteriorWeight_nonneg w μ v x i hw_nonneg hv.le)
        have hcs : |⟪μ i - c, u⟫_ℝ| ≤ R * ‖u‖ :=
          (abs_real_inner_le_norm (μ i - c) u).trans
            (mul_le_mul_of_nonneg_right (hR i) (norm_nonneg u))
        calc ⟪μ i - c, u⟫_ℝ ^ 2 = |⟪μ i - c, u⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (R * ‖u‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪μ i - c, u⟫_ℝ]) hcs
          _ = R ^ 2 * ‖u‖ ^ 2 := mul_pow R ‖u‖ 2
    _ = R ^ 2 * ‖u‖ ^ 2 := by rw [← Finset.sum_mul, hsum_γ, one_mul]

private lemma hasFDerivAt_posteriorWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {v : ℝ} (hv : 0 < v) (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_sum : ∑ j, w j = 1) (x : E) (i : Fin K) :
    HasFDerivAt (fun y ↦ posteriorWeight w μ v y i)
      (((1 / v) * posteriorWeight w μ v x i) •
        innerSL ℝ (μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j)) x := by
  have hiso : ∀ j : Fin K, HasFDerivAt (fun y ↦ isoGaussianDensity E (μ j) v y)
      ((-(1 / v) * isoGaussianDensity E (μ j) v x) • innerSL ℝ (x - μ j)) x := fun j ↦ by
    refine (hasGradientAt_isoGaussianDensity (μ j) hv x).hasFDerivAt.congr_fderiv ?_
    ext u; simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_smul_left]
  have hnum : HasFDerivAt (fun y ↦ w i * isoGaussianDensity E (μ i) v y)
      ((-(1 / v) * (w i * isoGaussianDensity E (μ i) v x)) • innerSL ℝ (x - μ i)) x := by
    convert (hiso i).const_mul (w i) using 1; rw [smul_smul]; congr 1; ring
  have hden : HasFDerivAt (fun y ↦ gaussianMixtureDensity w μ v y)
      (∑ j : Fin K, (-(1 / v) * (w j * isoGaussianDensity E (μ j) v x)) •
        innerSL ℝ (x - μ j)) x := by
    have hrew : (fun y ↦ gaussianMixtureDensity w μ v y) =
        ∑ j : Fin K, fun y ↦ w j * isoGaussianDensity E (μ j) v y := by
      ext y; simp [gaussianMixtureDensity_apply]
    rw [hrew]
    refine HasFDerivAt.sum fun j _ ↦ ?_
    convert (hiso j).const_mul (w j) using 1; rw [smul_smul]; congr 1; ring
  have hp_pos : 0 < gaussianMixtureDensity w μ v x :=
    gaussianMixtureDensity_pos w μ v x hw_nonneg hw_sum hv
  have hden_inv : HasFDerivAt (fun y ↦ (gaussianMixtureDensity w μ v y)⁻¹)
      (-(gaussianMixtureDensity w μ v x ^ 2)⁻¹ •
        ∑ j : Fin K, (-(1 / v) * (w j * isoGaussianDensity E (μ j) v x)) •
          innerSL ℝ (x - μ j)) x :=
    (hasDerivAt_inv hp_pos.ne').comp_hasFDerivAt x hden
  have hdiv : HasFDerivAt (fun y ↦ posteriorWeight w μ v y i)
      ((gaussianMixtureDensity w μ v x)⁻¹ •
        ((-(1 / v) * (w i * isoGaussianDensity E (μ i) v x)) • innerSL ℝ (x - μ i)) +
        (w i * isoGaussianDensity E (μ i) v x) •
          (-(gaussianMixtureDensity w μ v x ^ 2)⁻¹ •
            ∑ j : Fin K, (-(1 / v) * (w j * isoGaussianDensity E (μ j) v x)) •
              innerSL ℝ (x - μ j))) x := by
    convert hnum.mul hden_inv using 1
    · ext y; simp [posteriorWeight_apply, div_eq_mul_inv]
    · rw [add_comm]
  refine hdiv.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
  set p : ℝ := gaussianMixtureDensity w μ v x
  set γ : Fin K → ℝ := fun j ↦ posteriorWeight w μ v x j
  have hsum_γ : ∑ j : Fin K, γ j = 1 :=
    sum_posteriorWeight_eq_one w μ v x hw_nonneg hw_sum hv
  have hwi : ∀ j : Fin K, w j * isoGaussianDensity E (μ j) v x = p * γ j := fun j ↦ by
    simp only [γ, posteriorWeight_apply]; exact (mul_div_cancel₀ _ hp_pos.ne').symm
  simp_rw [hwi]
  have hsum_inner : ∑ j : Fin K, -(1 / v) * (p * γ j) * ⟪x - μ j, u⟫_ℝ =
      -(1 / v) * p * (⟪x, u⟫_ℝ - ⟪∑ j : Fin K, γ j • μ j, u⟫_ℝ) := by
    have h1 : ∑ j : Fin K, -(1 / v) * (p * γ j) * ⟪x - μ j, u⟫_ℝ =
        -(1 / v) * p * ∑ j : Fin K, γ j * ⟪x - μ j, u⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]; congr 1
    simp_rw [inner_sub_left, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_γ,
      one_mul, ← real_inner_smul_left, ← sum_inner]
  rw [hsum_inner, inner_sub_left]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  simp only [γ]
  have hcalc : p⁻¹ * (-(1 / v) * (p * posteriorWeight w μ v x i) * (⟪x, u⟫_ℝ - ⟪μ i, u⟫_ℝ)) +
      p * posteriorWeight w μ v x i *
        (-(p ^ 2)⁻¹ * (-(1 / v) * p *
          (⟪x, u⟫_ℝ - ⟪∑ j : Fin K, posteriorWeight w μ v x j • μ j, u⟫_ℝ))) =
      1 / v * posteriorWeight w μ v x i *
        (⟪μ i, u⟫_ℝ - ⟪∑ j : Fin K, posteriorWeight w μ v x j • μ j, u⟫_ℝ) := by
    field_simp; ring
  rw [hcalc, inner_sub_left]

/-- Exact second derivative (Hessian operator) of `continuationObj w μ σ₀ t` at `x`:
`fderiv ℝ (gradient (continuationObj w μ σ₀ t)) x =
  (1 / (σ₀ ^ 2 + t ^ 2)) • ContinuousLinearMap.id ℝ E -
    (1 / (σ₀ ^ 2 + t ^ 2) ^ 2) • posteriorCovCLM w μ (σ₀ ^ 2 + t ^ 2) x`. -/
theorem hasFDerivAt_gradient_continuationObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (t : ℝ) (x : E) :
    HasFDerivAt (gradient (continuationObj w μ σ₀ t))
      ((1 / (σ₀ ^ 2 + t ^ 2)) • ContinuousLinearMap.id ℝ E -
        (1 / (σ₀ ^ 2 + t ^ 2) ^ 2) • posteriorCovCLM w μ (σ₀ ^ 2 + t ^ 2) x) x := by
  set v : ℝ := σ₀ ^ 2 + t ^ 2
  have hv : 0 < v := by positivity
  have hgrad_eq : gradient (continuationObj w μ σ₀ t) =
      fun y ↦ (1 / v) • (y - ∑ i : Fin K, posteriorWeight w μ v y i • μ i) :=
    funext fun y ↦ gradient_continuationObj_eq w μ hσ₀ hw_nonneg hw_sum t y
  rw [hgrad_eq]
  have hsum : HasFDerivAt (fun y : E ↦ ∑ i : Fin K, posteriorWeight w μ v y i • μ i)
      (∑ i : Fin K,
        (((1 / v) * posteriorWeight w μ v x i) •
          innerSL ℝ (μ i - ∑ j : Fin K, posteriorWeight w μ v x j • μ j)).smulRight (μ i)) x := by
    convert HasFDerivAt.sum fun i _ ↦
      (hasFDerivAt_posteriorWeight w μ hv hw_nonneg hw_sum x i).smul_const (μ i) using 1
    ext y; simp
  refine (((hasFDerivAt_id x).sub hsum).const_smul (1 / v)).congr_fderiv ?_
  ext u
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, posteriorCovCLM_apply, smul_eq_mul]
  set γ : Fin K → ℝ := fun i ↦ posteriorWeight w μ v x i
  set m : E := ∑ j : Fin K, γ j • μ j
  have hmean_zero : ∑ i : Fin K, γ i * ⟪μ i - m, u⟫_ℝ = 0 :=
    sum_posteriorWeight_mul_inner_sub_eq_zero γ μ
      (sum_posteriorWeight_eq_one w μ v x hw_nonneg hw_sum hv) u
  have hcov_eq : ∑ i : Fin K, γ i • (⟪μ i - m, u⟫_ℝ • (μ i - m)) =
      ∑ i : Fin K, γ i • (⟪μ i - m, u⟫_ℝ • μ i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    rw [hmean_zero, zero_smul, sub_zero]
  rw [hcov_eq, smul_sub, Finset.smul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul]; congr 1; simp only [γ]; ring_nf

/-- Identification of `Optimization.gradHessian (continuationObj w μ σ₀ t) x` with the exact
second derivative operator. -/
theorem gradHessian_continuationObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (t : ℝ) (x : E) :
    Optimization.gradHessian (continuationObj w μ σ₀ t) x =
      (1 / (σ₀ ^ 2 + t ^ 2)) • ContinuousLinearMap.id ℝ E -
        (1 / (σ₀ ^ 2 + t ^ 2) ^ 2) • posteriorCovCLM w μ (σ₀ ^ 2 + t ^ 2) x :=
  Optimization.gradHessian_eq_of_hasFDerivAt
    (hasFDerivAt_gradient_continuationObj w μ hσ₀ hw_nonneg hw_sum t x)

private theorem strongConvexOn_continuationObj_of_large_time {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
    (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ T R : ℝ} (hσ₀ : 0 < σ₀)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hR : ∀ i, ‖μ i - ∑ j : Fin K, w j • μ j‖ ≤ R) (hT : R ^ 2 < σ₀ ^ 2 + T ^ 2) :
    StrongConvexOn Set.univ ((σ₀ ^ 2 + T ^ 2 - R ^ 2) / (σ₀ ^ 2 + T ^ 2) ^ 2)
      (continuationObj w μ σ₀ T) := by
  set v : ℝ := σ₀ ^ 2 + T ^ 2
  set m : ℝ := (v - R ^ 2) / v ^ 2
  have hv : 0 < v := by positivity
  have hm : 0 < m := by positivity
  rw [strongConvexOn_iff_convex]
  let f : E → ℝ := continuationObj w μ σ₀ T
  let g : E → ℝ := fun x ↦ f x - m / 2 * ‖x‖ ^ 2
  let H : E → E →L[ℝ] E := fun x ↦
    ((1 / v) • ContinuousLinearMap.id ℝ E - (1 / v ^ 2) • posteriorCovCLM w μ v x) -
      m • ContinuousLinearMap.id ℝ E
  have hf_grad : ∀ x : E, HasGradientAt f (gradient f x) x := fun x ↦ by
    have hg0 := hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum T x
    rw [hg0.gradient]; exact hg0
  have hg_grad : ∀ x : E, HasGradientAt g (gradient f x - m • x) x := fun x ↦ by
    have hq : HasGradientAt (fun y : E ↦ m / 2 * ‖y‖ ^ 2) (m • x) x := by
      simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add m 0 x
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hf_grad x).hasFDerivAt.sub hq.hasFDerivAt
  have hg_hess : ∀ x ∈ (Set.univ : Set E), HasFDerivAt (gradient g) (H x) x := fun x _ ↦ by
    have hgrad_eq : gradient g = fun y ↦ gradient f y - m • y :=
      funext fun y ↦ (hg_grad y).gradient
    rw [hgrad_eq]
    exact (hasFDerivAt_gradient_continuationObj w μ hσ₀ hw_nonneg hw_sum T x).sub
      ((hasFDerivAt_id x).const_smul m)
  have hg_pos : ∀ x ∈ (Set.univ : Set E), ∀ u : E, 0 ≤ ⟪H x u, u⟫_ℝ := fun x _ u ↦ by
    rw [real_inner_comm]
    simp only [H, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcov := inner_posteriorCovCLM_le w μ hv hw_nonneg hw_sum hR x u
    have h1 : (1 / v ^ 2) * ⟪u, posteriorCovCLM w μ v x u⟫_ℝ ≤ (1 / v ^ 2) * (R ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcov (by positivity)
    have hid_eq : (1 / v) * ‖u‖ ^ 2 - (1 / v ^ 2) * (R ^ 2 * ‖u‖ ^ 2) - m * ‖u‖ ^ 2 = 0 := by
      simp only [m]; field_simp; ring
    linarith
  exact TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ (hg_grad x).differentiableAt) hg_hess hg_pos

/-- Strict convexity of `continuationObj w μ σ₀ T` on `Set.univ` for large noise time `T`
satisfying `R ^ 2 < σ₀ ^ 2 + T ^ 2`. -/
theorem strictConvexOn_continuationObj_of_large_time {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ T R : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (hR : ∀ i, ‖μ i - ∑ j : Fin K, w j • μ j‖ ≤ R)
    (hT : R ^ 2 < σ₀ ^ 2 + T ^ 2) :
    StrictConvexOn ℝ Set.univ (continuationObj w μ σ₀ T) := by
  have hm : 0 < (σ₀ ^ 2 + T ^ 2 - R ^ 2) / (σ₀ ^ 2 + T ^ 2) ^ 2 := by positivity
  exact (strongConvexOn_continuationObj_of_large_time w μ hσ₀ hw_nonneg hw_sum hR
    hT).strictConvexOn hm

private lemma existsUnique_isMinOn_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hf_strong : StrongConvexOn Set.univ m f) (hf_cont : Continuous f)
    (hf_grad0 : HasGradientAt f (gradient f 0) 0) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  have hf_strict : StrictConvexOn ℝ Set.univ f := hf_strong.strictConvexOn hm
  set R₀ : ℝ := max 0 (2 * (‖gradient f 0‖ + 1) / m)
  have hR₀_nn : 0 ≤ R₀ := le_max_left _ _
  obtain ⟨xStar, _, hxStar_min⟩ := (isCompact_closedBall (0 : E) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR₀_nn⟩ hf_cont.continuousOn
  have hxStar_global : IsMinOn f Set.univ xStar := fun y _ ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : E) R₀
    · exact hxStar_min hy
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR₀_nn hy
      have hmul : 2 * (‖gradient f 0‖ + 1) < m * ‖y‖ :=
        mul_comm ‖y‖ m ▸ (div_lt_iff₀ hm).1 (lt_of_le_of_lt (le_max_right _ _) hy)
      have hquad : ‖gradient f 0‖ * ‖y‖ + ‖y‖ < m / 2 * ‖y‖ ^ 2 := by nlinarith
      have hcs : -‖gradient f 0‖ * ‖y‖ ≤ ⟪gradient f 0, y⟫_ℝ := by
        linarith [neg_abs_le ⟪gradient f 0, y⟫_ℝ, abs_real_inner_le_norm (gradient f 0) y]
      have hsub := hf_strong.add_add_le_of_hasFDerivWithinAt (Set.mem_univ (0 : E))
        (Set.mem_univ y) hf_grad0.hasFDerivAt.hasFDerivWithinAt
      simp only [sub_zero, InnerProductSpace.toDual_apply_apply] at hsub
      exact (hxStar_min (Metric.mem_closedBall_self hR₀_nn)).trans (by linarith : f 0 ≤ f y)
  refine ⟨xStar, hxStar_global, fun yStar hyStar_global ↦ ?_⟩
  by_contra hne_xy
  have hfx_eq : f yStar = f xStar :=
    le_antisymm (hyStar_global (Set.mem_univ xStar)) (hxStar_global (Set.mem_univ yStar))
  have hlt := hf_strict.2 (Set.mem_univ yStar) (Set.mem_univ xStar) hne_xy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hge := hxStar_global (Set.mem_univ ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • xStar))
  change f xStar ≤ f ((1 / 2 : ℝ) • yStar + (1 / 2 : ℝ) • xStar) at hge
  linarith

/-- Existence and uniqueness of the global minimizer of `continuationObj w μ σ₀ T` on `E` for
large noise time `T` satisfying `R ^ 2 < σ₀ ^ 2 + T ^ 2`. -/
theorem existsUnique_isMinOn_continuationObj_of_large_time {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ T R : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (hR : ∀ i, ‖μ i - ∑ j : Fin K, w j • μ j‖ ≤ R)
    (hT : R ^ 2 < σ₀ ^ 2 + T ^ 2) :
    ∃! xStar : E, IsMinOn (continuationObj w μ σ₀ T) Set.univ xStar := by
  have hm : 0 < (σ₀ ^ 2 + T ^ 2 - R ^ 2) / (σ₀ ^ 2 + T ^ 2) ^ 2 := by positivity
  have hf_strong := strongConvexOn_continuationObj_of_large_time w μ hσ₀ hw_nonneg hw_sum hR hT
  have hf_cont : Continuous (continuationObj w μ σ₀ T) := by
    change Continuous ((fun p : ℝ × E ↦ continuationObj w μ σ₀ p.1 p.2) ∘ fun x : E ↦ (T, x))
    exact (continuous_continuationObj w μ hσ₀ hw_nonneg hw_sum).comp
      (continuous_const.prodMk continuous_id)
  have hf_grad0 : HasGradientAt (continuationObj w μ σ₀ T)
      (gradient (continuationObj w μ σ₀ T) 0) 0 := by
    have hg0 := hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum T 0
    rw [hg0.gradient]; exact hg0
  exact existsUnique_isMinOn_of_strongConvexOn hm hf_strong hf_cont hf_grad0

/-- Existence of a global minimizer of `continuationObj w μ σ₀ t` on `E` for all `t : ℝ`. -/
theorem exists_isMinOn_continuationObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (t : ℝ) :
    ∃ xStar : E, IsMinOn (continuationObj w μ σ₀ t) Set.univ xStar := by
  simp_rw [isMinOn_continuationObj_iff w μ hσ₀ hw_nonneg hw_sum t Set.univ]
  set v : ℝ := σ₀ ^ 2 + t ^ 2
  have hv : 0 < v := by positivity
  let g : E → ℝ := fun y ↦ -Real.log (gaussianMixtureDensity w μ v y)
  have hg_cont : Continuous g := by
    have hfun : g = fun y ↦ continuationObj w μ σ₀ t y -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ₀ ^ 2 / v) := funext fun y ↦
      neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum t y
    rw [hfun]
    exact ((continuous_continuationObj w μ hσ₀ hw_nonneg hw_sum).comp
      (continuous_const.prodMk continuous_id)).sub continuous_const
  set M : ℝ := ∑ i : Fin K, ‖μ i‖
  set C : ℝ := (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set p₀ : ℝ := gaussianMixtureDensity w μ v 0
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hp₀_pos : 0 < p₀ := gaussianMixtureDensity_pos w μ v 0 hw_nonneg hw_sum hv
  set R₀ : ℝ := M + max 1 (2 * v * (C / p₀) + 1)
  have hR₀_nn : 0 ≤ R₀ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (by positivity)
  obtain ⟨xStar, _, hxStar⟩ := (isCompact_closedBall (0 : E) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR₀_nn⟩ hg_cont.continuousOn
  refine ⟨xStar, fun y _ ↦ ?_⟩
  change g xStar ≤ g y
  by_cases hy : y ∈ Metric.closedBall (0 : E) R₀
  · exact hxStar hy
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h1_lt : 1 < ‖y‖ - M := by linarith [le_max_left (1 : ℝ) (2 * v * (C / p₀) + 1)]
    have hlin_lt : 2 * v * (C / p₀) < ‖y‖ - M := by
      linarith [le_max_right (1 : ℝ) (2 * v * (C / p₀) + 1)]
    have hsq_gt : 2 * v * (C / p₀) < (‖y‖ - M) ^ 2 := by nlinarith
    set u : ℝ := (‖y‖ - M) ^ 2 / (2 * v)
    have hmix_le : gaussianMixtureDensity w μ v y ≤ C * (u + 1)⁻¹ := by
      have hsum_eq : ∑ i : Fin K, w i * (C * (u + 1)⁻¹) = C * (u + 1)⁻¹ := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [gaussianMixtureDensity_apply, ← hsum_eq]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg i)
      rw [isoGaussianDensity_apply]
      refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
      have hμi : ‖μ i‖ ≤ M :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (μ j)) (Finset.mem_univ i)
      have hsq : (‖y‖ - M) ^ 2 ≤ ‖y - μ i‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [norm_sub_norm_le y (μ i)]) 2
      have hexp : Real.exp (-‖y - μ i‖ ^ 2 / (2 * v)) ≤ Real.exp (-u) := by
        dsimp only [u]
        rw [← neg_div]
        exact Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity : 0 ≤ 2 * v))
      exact (Real.exp_neg u ▸ hexp).trans (inv_anti₀ (by positivity) (Real.add_one_le_exp u))
    have hu_gt : C / p₀ < u + 1 := by
      have hdiv : C / p₀ < (‖y‖ - M) ^ 2 / (2 * v) :=
        (lt_div_iff₀ (by positivity : 0 < 2 * v)).mpr (by linarith)
      linarith
    have hlt_p₀ : gaussianMixtureDensity w μ v y < p₀ := by
      rw [div_lt_iff₀ hp₀_pos] at hu_gt
      have hC_lt : C * (u + 1)⁻¹ < p₀ := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : 0 < u + 1)]
        linarith
      exact hmix_le.trans_lt hC_lt
    have h0_lt : g 0 < g y :=
      neg_lt_neg (Real.log_lt_log (gaussianMixtureDensity_pos w μ v y hw_nonneg hw_sum hv) hlt_p₀)
    exact (hxStar (Metric.mem_closedBall_self hR₀_nn)).trans h0_lt.le

private lemma tendsto_neg_log_mgf_div_zero {E : Type*} [NormedAddCommGroup E]
    {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) (hw_sum : ∑ i, w i = 1) (z : E) :
    Tendsto (fun u : ℝ ↦
      -Real.log (∑ i : Fin K, w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * u)) / u)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖z - μ i‖ ^ 2)) := by
  let g : ℝ → ℝ := fun u ↦ ∑ i : Fin K, w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * u)
  have hg0 : g 0 = 1 := by simp [g, hw_sum]
  have hg_deriv : HasDerivAt g (-(1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖z - μ i‖ ^ 2) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun u : ℝ ↦ w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * u))
          (w i * (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2)) 0 := fun i _ ↦ by
      have harg : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * u)
          (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2) 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2) using 1 <;>
          simp [mul_comm]
      have hexp := (Real.hasDerivAt_exp _).comp 0 harg
      simp only [mul_zero, Real.exp_zero, one_mul] at hexp
      exact hexp.const_mul (w i)
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ i : Fin K,
        w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * u))
        (∑ i : Fin K, w i * (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2)) 0 := by
      convert HasDerivAt.sum hterm using 1
      ext u; simp
    convert hsum using 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (g u))
      ((1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖z - μ i‖ ^ 2) 0 := by
    have h1 := ((Real.hasDerivAt_log (by rw [hg0]; exact one_ne_zero)).comp 0 hg_deriv).neg
    have hval : -((g 0)⁻¹ * (-(1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖z - μ i‖ ^ 2)) =
        (1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖z - μ i‖ ^ 2 := by rw [hg0]; ring
    exact hval ▸ h1
  refine hlog.tendsto_slope_zero.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  simp only [zero_add, hg0, Real.log_one, neg_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  rfl

/-- Asymptotic quadratic limit as `T → ∞`:
`(σ₀ ^ 2 + T ^ 2) * (continuationObj w μ σ₀ T x - continuationObj w μ σ₀ T μBar)`
converges to `(1 / 2 : ℝ) * ‖x - μBar‖ ^ 2`, where `μBar = ∑ i, w i • μ i`. -/
theorem tendsto_rescaled_continuationObj_sub_atTop {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    let μBar := ∑ i : Fin K, w i • μ i
    Tendsto (fun T : ℝ ↦
      (σ₀ ^ 2 + T ^ 2) * (continuationObj w μ σ₀ T x - continuationObj w μ σ₀ T μBar))
      atTop (𝓝 ((1 / 2 : ℝ) * ‖x - μBar‖ ^ 2)) := by
  intro μBar
  let Φ : E → ℝ → ℝ := fun z u ↦
    -Real.log (∑ i : Fin K, w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * u))
  have hdiff_eq : ∀ T : ℝ,
      continuationObj w μ σ₀ T x - continuationObj w μ σ₀ T μBar =
        Φ x (σ₀ ^ 2 + T ^ 2)⁻¹ - Φ μBar (σ₀ ^ 2 + T ^ 2)⁻¹ := fun T ↦ by
    set v : ℝ := σ₀ ^ 2 + T ^ 2
    have hv : 0 < v := by positivity
    have hlog_eq : continuationObj w μ σ₀ T x - continuationObj w μ σ₀ T μBar =
        -Real.log (gaussianMixtureDensity w μ v x) -
          -Real.log (gaussianMixtureDensity w μ v μBar) := by
      linarith [neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum T x,
        neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum T μBar]
    have hsum_pos : ∀ z : E,
        0 < ∑ i : Fin K, w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * v⁻¹) := fun z ↦ by
      obtain ⟨i₀, hi₀⟩ := exists_pos_of_sum_eq_one hw_sum
      refine lt_of_lt_of_le
        (mul_pos hi₀ (Real.exp_pos (-(1 / 2 : ℝ) * ‖z - μ i₀‖ ^ 2 * v⁻¹))) ?_
      exact Finset.single_le_sum
        (f := fun i : Fin K ↦ w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * v⁻¹))
        (fun i _ ↦ mul_nonneg (hw_nonneg i) (Real.exp_nonneg _)) (Finset.mem_univ i₀)
    have hmix_z : ∀ z : E, gaussianMixtureDensity w μ v z =
        (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∑ i : Fin K, w i * Real.exp (-(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * v⁻¹) := fun z ↦ by
      rw [gaussianMixtureDensity_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [isoGaussianDensity_apply]
      have hexp : -‖z - μ i‖ ^ 2 / (2 * v) = -(1 / 2 : ℝ) * ‖z - μ i‖ ^ 2 * v⁻¹ := by field_simp
      rw [hexp]; ring
    rw [hlog_eq, hmix_z x, hmix_z μBar,
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (hsum_pos x).ne',
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (hsum_pos μBar).ne']
    simp only [Φ]; ring
  have hu_tendsto : Tendsto (fun T : ℝ ↦ (σ₀ ^ 2 + T ^ 2)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨Tendsto.inv_tendsto_atTop
        (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))),
        Eventually.of_forall fun T ↦ inv_ne_zero (by positivity)⟩
  have hx_lim := (tendsto_neg_log_mgf_div_zero w μ hw_sum x).comp hu_tendsto
  have hm_lim := (tendsto_neg_log_mgf_div_zero w μ hw_sum μBar).comp hu_tendsto
  have hquad : (1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖x - μ i‖ ^ 2 -
      (1 / 2 : ℝ) * ∑ i : Fin K, w i * ‖μBar - μ i‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x - μBar‖ ^ 2 := by
    have hmean_zero : ∑ i : Fin K, w i * ⟪x - μBar, μ i - μBar⟫_ℝ = 0 := by
      calc ∑ i : Fin K, w i * ⟪x - μBar, μ i - μBar⟫_ℝ
          = ∑ i : Fin K, ⟪x - μBar, w i • (μ i - μBar)⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
        _ = ⟪x - μBar, ∑ i : Fin K, w i • (μ i - μBar)⟫_ℝ := (inner_sum _ _ _).symm
        _ = ⟪x - μBar, (0 : E)⟫_ℝ := by
            dsimp only [μBar]; rw [sum_smul_sub_sum_smul_eq_zero w μ hw_sum]
        _ = 0 := inner_zero_right _
    have hexp : ∑ i : Fin K, w i * ‖x - μ i‖ ^ 2 =
        (∑ i : Fin K, w i) * ‖x - μBar‖ ^ 2 -
          2 * (∑ i : Fin K, w i * ⟪x - μBar, μ i - μBar⟫_ℝ) +
          ∑ i : Fin K, w i * ‖μBar - μ i‖ ^ 2 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hid : x - μ i = (x - μBar) - (μ i - μBar) := by abel
      rw [hid, norm_sub_sq_real, norm_sub_rev (μ i) μBar]; ring
    rw [hexp, hw_sum, one_mul, hmean_zero, mul_zero, sub_zero]; ring
  rw [← hquad]
  refine (hx_lim.sub hm_lim).congr fun T ↦ ?_
  simp only [Function.comp_apply, hdiff_eq T, Φ, div_inv_eq_mul]; ring

end Papers.arxiv_2507_12201
