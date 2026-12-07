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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_08246.PLaplaceOperators
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import PaperLib.Analysis.PseudodifferentialHyperbolic.AntiWickTaylor
import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Diffusion Score Identities, Unconditional Tweedie–Miyasawa, and VP SDE Formulations

This module formalizes the isotropic Gaussian score identities, forward Gaussian corruption,
unconditional `C^∞` smoothness and Tweedie–Miyasawa MMSE conditional noise identity,
Variance-Preserving (VP) SDE schedules and reverse-time drift fields, and latent diffusion
forward corruption and decoding from Sections 3.2–3.3 of `arXiv:2505.08246v2`, stated on the
canonical `TauCeti.Probability.multivariateGaussianPDFReal`,
`TauCeti.Probability.multivariateGaussianMixturePDFReal`, and `TauCeti.heatKernel` carriers.

## Main declarations

All declarations live in `namespace Papers.arxiv_2505_08246`:

* `multivariateGaussianPDFReal_smul_one_eq_heatKernel`,
  `multivariateGaussianPDFReal_smul_one_pos`, `multivariateGaussianPDFReal_smul_one_le`,
  `contDiff_multivariateGaussianPDFReal_smul_one`,
  `hasFDerivAt_multivariateGaussianPDFReal_smul_one`,
  `hasGradientAt_multivariateGaussianPDFReal_smul_one`,
  `gradient_multivariateGaussianPDFReal_smul_one`,
  `gradient_log_multivariateGaussianPDFReal_smul_one`.
* `forwardPerturb`, `noise_of_forwardPerturb`, `forwardTransitionPDF`,
  `forwardTransitionPDF_pos`, `gradient_forwardTransitionPDF_right`.
* `marginalNoisyPDF`, `contDiff_marginalNoisyPDF`, `marginalNoisyPDF_pos`,
  `hasFDerivAt_marginalNoisyPDF`, `gradient_marginalNoisyPDF`,
  `contDiff_log_marginalNoisyPDF`, `contDiff_scoreField_marginalNoisyPDF`,
  `mmseNoisePredictor`, `mmseNoisePredictor_eq_neg_sqrt_smul_gradient_log`,
  `mmseNoisePredictor_eq_neg_sqrt_smul_scoreField`,
  `empiricalMarginalNoisyPDF`, `empiricalMmseNoisePredictor`,
  `empiricalMmseNoisePredictor_eq_neg_sqrt_smul_gradient_log`.
* `vpNoiseSchedule`, `hasDerivAt_vpNoiseSchedule`, `vpNoiseSchedule_nonneg`,
  `vpNoiseSchedule_mono`, `reverseTimePDF`, `vpReverseDrift`, `latentForwardPerturb`,
  `noise_of_latentForwardPerturb`, `latentDecode`, `latentDecode_latentForwardPerturb_zero`.

## Source correspondence

Corresponds to `jmiv_submission.tex` (`arXiv:2505.08246v2`):
* Sections 3.2–3.3, Eq. (4),
  Eq. (5), lines 271–337, Eq. (6),
  Eq. (7).
-/

public section

noncomputable section

open Convexity Filter InnerProductSpace MeasureTheory Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_08246

/-! ### Isotropic Gaussian density on canonical `TauCeti.Probability.multivariateGaussianPDFReal` -/

section IsotropicGaussian

variable {d : ℕ}

/-- Identification of the canonical isotropic multivariate Gaussian density
`multivariateGaussianPDFReal μ (σSq • 1)` with `TauCeti.heatKernel (σSq / 2) (x - μ)`. -/
theorem multivariateGaussianPDFReal_smul_one_eq_heatKernel
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      TauCeti.heatKernel (σSq / 2) (x - μ) := by
  rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hσ x, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, Fintype.card_fin]
  have h1 : 4 * Real.pi * (σSq / 2) = 2 * Real.pi * σSq := by ring
  have h2 : 4 * (σSq / 2) = 2 * σSq := by ring
  rw [h1, h2]

/-- For `σ² > 0`, the isotropic Gaussian density `multivariateGaussianPDFReal μ (σ² • 1)` is
strictly positive everywhere on `ℝ^d`. -/
theorem multivariateGaussianPDFReal_smul_one_pos
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [multivariateGaussianPDFReal_smul_one_eq_heatKernel μ hσ x]
  exact TauCeti.heatKernel_pos (half_pos hσ) (x - μ)

/-- For `σ² > 0`, the isotropic Gaussian density `multivariateGaussianPDFReal μ (σ² • 1)` is
bounded above by its peak value `(2πσ²)^(-d/2)`. -/
theorem multivariateGaussianPDFReal_smul_one_le
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x ≤
      (2 * Real.pi * σSq) ^ (-(d : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_smul_one_eq_heatKernel μ hσ x]
  have hle := TauCeti.heatKernel_le (half_pos hσ) (x - μ)
  rw [finrank_euclideanSpace_fin] at hle
  have h1 : 4 * Real.pi * (σSq / 2) = 2 * Real.pi * σSq := by ring
  rwa [h1] at hle

/-- For `σ² > 0`, the isotropic Gaussian density `x ↦ multivariateGaussianPDFReal μ (σ² • 1) x` is
`C^∞` smooth on `ℝ^d`. -/
theorem contDiff_multivariateGaussianPDFReal_smul_one
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq) :
    ContDiff ℝ ∞ (multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have heq : multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      fun x ↦ TauCeti.heatKernel (σSq / 2) (x - μ) :=
    funext fun x ↦ multivariateGaussianPDFReal_smul_one_eq_heatKernel μ hσ x
  rw [heq]
  exact (TauCeti.contDiff_heatKernel (σSq / 2)).comp (contDiff_id.sub contDiff_const)

/-- Fréchet derivative of the isotropic Gaussian density
`x ↦ multivariateGaussianPDFReal μ (σ² • 1) x` at `x ∈ ℝ^d` for `σ² > 0`. -/
theorem hasFDerivAt_multivariateGaussianPDFReal_smul_one
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (-(σSq⁻¹ * multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
        innerSL ℝ (x - μ)) x := by
  have heq : multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      fun y ↦ (2 * Real.pi * σSq) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σSq)) := by
    ext y
    rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hσ y, Fintype.card_fin]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const μ
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - μ‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - μ)) x := by
    have h0 := hsub.norm_sq
    rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ 2] at h0
    exact h0
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y - μ‖ ^ 2 / (2 * σSq))
      ((-σSq⁻¹) • innerSL ℝ (x - μ)) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y - μ‖ ^ 2 / (2 * σSq))
        ((2 * σSq)⁻¹ • -((2 : ℝ) • innerSL ℝ (x - μ))) x := by
      simpa [div_eq_inv_mul] using hsq.neg.const_mul (2 * σSq)⁻¹
    have h2 : (2 * σSq)⁻¹ • -((2 : ℝ) • innerSL ℝ (x - μ)) =
        (-σSq⁻¹) • innerSL ℝ (x - μ) := by
      rw [← neg_smul, smul_smul]; congr 1
      have hσne : σSq ≠ 0 := hσ.ne'; field_simp
    rwa [h2] at h1
  have hfull := harg.exp.const_mul ((2 * Real.pi * σSq) ^ (-(d : ℝ) / 2))
  have h3 : (2 * Real.pi * σSq) ^ (-(d : ℝ) / 2) •
      (Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq)) • ((-σSq⁻¹) • innerSL ℝ (x - μ))) =
      -(σSq⁻¹ * multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
        innerSL ℝ (x - μ) := by
    rw [smul_smul, smul_smul]; congr 1
    rw [ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hσ x, Fintype.card_fin]; ring
  rw [h3] at hfull
  exact heq.symm ▸ hfull

/-- `HasGradientAt` characterization for the isotropic Gaussian density when `σ² > 0`. -/
theorem hasGradientAt_multivariateGaussianPDFReal_smul_one
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (-(σSq⁻¹ * multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
        (x - μ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hasFDerivAt_multivariateGaussianPDFReal_smul_one μ hσ x

/-- Gradient of the isotropic Gaussian density `multivariateGaussianPDFReal μ (σ² • 1)` at `x`:
`∇_x 𝒩(x; μ, σ² I_d) = -σ⁻² 𝒩(x; μ, σ² I_d) (x - μ)`. -/
theorem gradient_multivariateGaussianPDFReal_smul_one
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))) x =
      -(σSq⁻¹ * multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x) •
        (x - μ) :=
  (hasGradientAt_multivariateGaussianPDFReal_smul_one μ hσ x).gradient

/-- Exact score (gradient of the log-density) of the isotropic Gaussian distribution
`𝒩(·; μ, σ² I_d)` at `x`: `∇_x log 𝒩(x; μ, σ² I_d) = -σ⁻² (x - μ)`. -/
theorem gradient_log_multivariateGaussianPDFReal_smul_one
    (μ : EuclideanSpace ℝ (Fin d)) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ Real.log (multivariateGaussianPDFReal μ
        (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) y)) x =
      -σSq⁻¹ • (x - μ) := by
  have hpos := multivariateGaussianPDFReal_smul_one_pos μ hσ x
  rw [← scoreField_def,
    scoreField_eq_smul_gradient hpos
      (hasFDerivAt_multivariateGaussianPDFReal_smul_one μ hσ x).differentiableAt,
    gradient_multivariateGaussianPDFReal_smul_one μ hσ x, smul_smul]
  congr 1
  have hne : multivariateGaussianPDFReal μ (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) x ≠ 0 :=
    hpos.ne'
  field_simp [hne]

end IsotropicGaussian

/-! ### Forward Gaussian perturbation, transition density, and Tweedie–Miyasawa identity -/

section ForwardAndTweedie

variable {d K : ℕ}

/-- Forward Gaussian corruption `x_t = √(1 - α) x_0 + √α ε`
(Section 3.3, Eq. (4) `\label{eq:alpha_perturb}`). -/
def forwardPerturb (α : ℝ) (x₀ ε : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  √(1 - α) • x₀ + √α • ε

/-- Definitional unfolding of `forwardPerturb`. -/
theorem forwardPerturb_def (α : ℝ) (x₀ ε : EuclideanSpace ℝ (Fin d)) :
    forwardPerturb α x₀ ε = √(1 - α) • x₀ + √α • ε := by rfl

/-- Algebraic inversion of the forward Gaussian perturbation: for `α > 0`,
`α^{-1/2} (x_t - √(1 - α) x_0) = ε`. -/
theorem noise_of_forwardPerturb {α : ℝ} (hα : 0 < α)
    (x₀ ε : EuclideanSpace ℝ (Fin d)) :
    (√α)⁻¹ • (forwardPerturb α x₀ ε - √(1 - α) • x₀) = ε := by
  rw [forwardPerturb_def, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_smul]

/-- Conditional forward transition density
`q(x_t | x_0) = 𝒩(x_t; √(1 - α) x_0, α I_d)` on canonical `multivariateGaussianPDFReal`
(Section 3.3, Eq. (5) `\label{eq:probdens}`). -/
def forwardTransitionPDF (α : ℝ) (x₀ x_t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateGaussianPDFReal (√(1 - α) • x₀) (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x_t

/-- Definitional unfolding of `forwardTransitionPDF`. -/
theorem forwardTransitionPDF_def (α : ℝ) (x₀ x_t : EuclideanSpace ℝ (Fin d)) :
    forwardTransitionPDF α x₀ x_t =
      multivariateGaussianPDFReal (√(1 - α) • x₀)
        (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x_t := by rfl

/-- Strict positivity of the conditional forward transition density `q(x_t | x_0)` for `α > 0`. -/
theorem forwardTransitionPDF_pos {α : ℝ} (hα : 0 < α)
    (x₀ x_t : EuclideanSpace ℝ (Fin d)) :
    0 < forwardTransitionPDF α x₀ x_t :=
  multivariateGaussianPDFReal_smul_one_pos (√(1 - α) • x₀) hα x_t

/-- Gradient of the conditional transition density `x_t ↦ q(x_t | x_0)` expressed in terms of the
standardized noise vector `α^{-1/2} (x_t - √(1 - α) x_0)`. -/
theorem gradient_forwardTransitionPDF_right {α : ℝ} (hα : 0 < α)
    (x₀ x_t : EuclideanSpace ℝ (Fin d)) :
    ∇ (forwardTransitionPDF α x₀) x_t =
      -((√α)⁻¹ * forwardTransitionPDF α x₀ x_t) •
        ((√α)⁻¹ • (x_t - √(1 - α) • x₀)) := by
  change ∇ (multivariateGaussianPDFReal (√(1 - α) • x₀)
      (α • (1 : Matrix (Fin d) (Fin d) ℝ))) x_t = _
  rw [gradient_multivariateGaussianPDFReal_smul_one (√(1 - α) • x₀) hα x_t, smul_smul]
  congr 1
  have hsq : √α * √α = α := Real.mul_self_sqrt hα.le
  calc
    -(α⁻¹ * multivariateGaussianPDFReal (√(1 - α) • x₀)
        (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x_t)
      = -((√α * √α)⁻¹ * forwardTransitionPDF α x₀ x_t) := by
        rw [hsq, forwardTransitionPDF_def]
    _ = -((√α)⁻¹ * forwardTransitionPDF α x₀ x_t) * (√α)⁻¹ := by
        rw [mul_inv]; ring

/-- Uniform norm bound on the Fréchet derivative of `forwardTransitionPDF α x₀` across all
`x₀, y ∈ ℝ^d`. -/
private lemma norm_fderiv_forwardTransitionPDF_le {α : ℝ} (hα : 0 < α)
    (x₀ y : EuclideanSpace ℝ (Fin d)) :
    ‖-(α⁻¹ * forwardTransitionPDF α x₀ y) • innerSL ℝ (y - √(1 - α) • x₀)‖ ≤
      α⁻¹ * (2 * Real.pi * α) ^ (-(d : ℝ) / 2) * √α := by
  set z : EuclideanSpace ℝ (Fin d) := y - √(1 - α) • x₀
  have hinner_norm : ‖innerSL ℝ z‖ ≤ ‖z‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm z w
  have h1 : ‖-(α⁻¹ * forwardTransitionPDF α x₀ y) • innerSL ℝ z‖ ≤
      α⁻¹ * forwardTransitionPDF α x₀ y * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos (inv_pos.mpr hα) (forwardTransitionPDF_pos hα x₀ y))]
    exact mul_le_mul_of_nonneg_left hinner_norm
      (mul_pos (inv_pos.mpr hα) (forwardTransitionPDF_pos hα x₀ y)).le
  have hrexp : ‖z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α)) ≤ √α := by
    have hsq : 0 ≤ (‖z‖ / √α - 1) ^ 2 := sq_nonneg _
    have h2div : ‖z‖ ^ 2 / (2 * α) = (‖z‖ / √α) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hα.le]; ring
    have hlin : ‖z‖ / √α ≤ 1 + ‖z‖ ^ 2 / (2 * α) := by
      rw [h2div]; nlinarith [hsq]
    have hle_exp : ‖z‖ / √α ≤ Real.exp (‖z‖ ^ 2 / (2 * α)) :=
      hlin.trans (by linarith [Real.add_one_le_exp (‖z‖ ^ 2 / (2 * α))])
    rw [show -‖z‖ ^ 2 / (2 * α) = -(‖z‖ ^ 2 / (2 * α)) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h2 := mul_le_mul_of_nonneg_left hle_exp (Real.sqrt_pos.mpr hα).le
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hα).ne'] at h2
    exact h2
  calc
    ‖-(α⁻¹ * forwardTransitionPDF α x₀ y) • innerSL ℝ z‖
      ≤ α⁻¹ * forwardTransitionPDF α x₀ y * ‖z‖ := h1
    _ = α⁻¹ * (2 * Real.pi * α) ^ (-(d : ℝ) / 2) *
          (‖z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) := by
        rw [forwardTransitionPDF_def,
          ProbabilityTheory.multivariateGaussianPDFReal_smul_one _ hα y, Fintype.card_fin]
        ring
    _ ≤ α⁻¹ * (2 * Real.pi * α) ^ (-(d : ℝ) / 2) * √α :=
        mul_le_mul_of_nonneg_left hrexp (by positivity)

private lemma continuous_forwardTransitionPDF_left {α : ℝ} (hα : 0 < α)
    (y : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x₀ ↦ forwardTransitionPDF α x₀ y := by
  have heq : (fun x₀ ↦ forwardTransitionPDF α x₀ y) =
      fun x₀ ↦ TauCeti.heatKernel (α / 2) (y - √(1 - α) • x₀) :=
    funext fun x₀ ↦ multivariateGaussianPDFReal_smul_one_eq_heatKernel (√(1 - α) • x₀) hα y
  rw [heq]
  exact (TauCeti.contDiff_heatKernel (α / 2) (k := 0)).continuous.comp
    (continuous_const.sub (continuous_id.const_smul √(1 - α)))

/-- Marginal noise-perturbed density `p_t(x_t) = ∫ q(x_t | x_0) dμ_0(x_0)` with respect to a
clean data prior measure `μ_0` on `ℝ^d` (Section 3.3). -/
def marginalNoisyPDF (α : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (x_t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x₀, forwardTransitionPDF α x₀ x_t ∂μ₀

/-- Definitional unfolding of `marginalNoisyPDF`. -/
theorem marginalNoisyPDF_def (α : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (x_t : EuclideanSpace ℝ (Fin d)) :
    marginalNoisyPDF α μ₀ x_t = ∫ x₀, forwardTransitionPDF α x₀ x_t ∂μ₀ := by rfl

/-- **`C^∞` smoothness of the Gaussian-perturbed marginal density** (Section 3.4, lines 397–399):
for any `α > 0` and any finite prior measure `μ₀` on `ℝ^d` (in particular any probability measure),
`marginalNoisyPDF α μ₀` is infinitely differentiable on `ℝ^d`. -/
theorem contDiff_marginalNoisyPDF {α : ℝ} (hα : 0 < α)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] :
    ContDiff ℝ ∞ (marginalNoisyPDF α μ₀) := by
  rw [contDiff_infty]
  intro N
  have hbound : ∀ k : ℕ, ∃ B : ℝ, ∀ x₀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (forwardTransitionPDF α x₀) x‖ ≤ B := by
    intro k
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
      (E := EuclideanSpace ℝ (Fin d)) k
    refine ⟨|C| * (α / 2) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin d)) + k : ℝ) / 2), fun x₀ x ↦ ?_⟩
    have heq : forwardTransitionPDF α x₀ =
        fun y ↦ TauCeti.heatKernel (α / 2) (y - √(1 - α) • x₀) :=
      funext fun y ↦ multivariateGaussianPDFReal_smul_one_eq_heatKernel (√(1 - α) • x₀) hα y
    rw [heq, iteratedFDeriv_comp_sub]
    have h1 := hC (α / 2) (half_pos hα) (x - √(1 - α) • x₀)
    have hexp : Real.exp (-‖x - √(1 - α) • x₀‖ ^ 2 / (8 * (α / 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hrpow : 0 ≤ (α / 2) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin d)) + k : ℝ) / 2) :=
      Real.rpow_nonneg (half_pos hα).le _
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) hrpow) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg C) hrpow)).trans_eq (mul_one _)))
  choose B hB using hbound
  refine TauCeti.Symbol.contDiff_integral (u := fun x₀ x ↦ forwardTransitionPDF α x₀ x)
    (bound := fun k _ ↦ B k)
    (ae_of_all μ₀ fun x₀ ↦
      (contDiff_multivariateGaussianPDFReal_smul_one _ hα).of_le (by simp))
    (fun k _ x ↦ ?_) (fun k _ ↦ integrable_const (B k)) (fun k _ ↦ ae_of_all μ₀ fun x₀ ↦ hB k x₀)
  have hfun : (fun x₀ ↦ iteratedFDeriv ℝ k (forwardTransitionPDF α x₀) x) =
      fun x₀ ↦ iteratedFDeriv ℝ k (TauCeti.heatKernel (α / 2)) (x - √(1 - α) • x₀) := by
    ext x₀
    have heq : forwardTransitionPDF α x₀ =
        fun y ↦ TauCeti.heatKernel (α / 2) (y - √(1 - α) • x₀) :=
      funext fun y ↦ multivariateGaussianPDFReal_smul_one_eq_heatKernel (√(1 - α) • x₀) hα y
    rw [heq, iteratedFDeriv_comp_sub]
  rw [hfun]
  exact (((TauCeti.contDiff_heatKernel (α / 2) (k := ⊤)).continuous_iteratedFDeriv le_top).comp
    (continuous_const.sub (continuous_id.const_smul √(1 - α)))).aestronglyMeasurable

/-- Strict positivity of the Gaussian-perturbed marginal density `marginalNoisyPDF α μ₀` everywhere
on `ℝ^d` for any nonzero finite prior measure `μ₀` and `α > 0`. -/
theorem marginalNoisyPDF_pos {α : ℝ} (hα : 0 < α)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0)
    (x_t : EuclideanSpace ℝ (Fin d)) :
    0 < marginalNoisyPDF α μ₀ x_t := by
  rw [marginalNoisyPDF_def]
  have hint : Integrable (fun x₀ ↦ forwardTransitionPDF α x₀ x_t) μ₀ := by
    refine (integrable_const ((2 * Real.pi * α) ^ (-(d : ℝ) / 2))).mono'
      (continuous_forwardTransitionPDF_left hα x_t).aestronglyMeasurable (ae_of_all μ₀ fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (forwardTransitionPDF_pos hα x₀ x_t).le]
    exact multivariateGaussianPDFReal_smul_one_le (√(1 - α) • x₀) hα x_t
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all μ₀ fun x₀ ↦ (forwardTransitionPDF_pos hα x₀ x_t).le) hint]
  have hsupp : Function.support (fun x₀ ↦ forwardTransitionPDF α x₀ x_t) = Set.univ := by
    ext x₀; simp [(forwardTransitionPDF_pos hα x₀ x_t).ne']
  rw [hsupp, pos_iff_ne_zero]
  exact fun h0 ↦ hμ₀ (Measure.measure_univ_eq_zero.mp h0)

/-- Unconditional differentiation under the integral sign for `marginalNoisyPDF α μ₀`:
for any `α > 0` and any finite prior measure `μ₀`,
`HasFDerivAt (marginalNoisyPDF α μ₀) (∫ x₀, fderiv ℝ (forwardTransitionPDF α x₀) x_t ∂μ₀) x_t`. -/
theorem hasFDerivAt_marginalNoisyPDF {α : ℝ} (hα : 0 < α)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    (x_t : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (marginalNoisyPDF α μ₀)
      (∫ x₀, fderiv ℝ (forwardTransitionPDF α x₀) x_t ∂μ₀) x_t := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y x₀ ↦ forwardTransitionPDF α x₀ y
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y x₀ ↦ -(α⁻¹ * forwardTransitionPDF α x₀ y) • innerSL ℝ (y - √(1 - α) • x₀)
  have hF_deriv : ∀ x₀ y, HasFDerivAt (fun z ↦ F z x₀) (F' y x₀) y :=
    fun x₀ y ↦ hasFDerivAt_multivariateGaussianPDFReal_smul_one (√(1 - α) • x₀) hα y
  have hF_int : Integrable (F x_t) μ₀ := by
    refine (integrable_const ((2 * Real.pi * α) ^ (-(d : ℝ) / 2))).mono'
      (continuous_forwardTransitionPDF_left hα x_t).aestronglyMeasurable (ae_of_all μ₀ fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (forwardTransitionPDF_pos hα x₀ x_t).le]
    exact multivariateGaussianPDFReal_smul_one_le (√(1 - α) • x₀) hα x_t
  have hF'_meas : AEStronglyMeasurable (F' x_t) μ₀ := by
    have hc1 : Continuous fun x₀ ↦ -(α⁻¹ * F x_t x₀) :=
      (continuous_const.mul (continuous_forwardTransitionPDF_left hα x_t)).neg
    have hc2 : Continuous fun x₀ : EuclideanSpace ℝ (Fin d) ↦
        innerSL ℝ (x_t - √(1 - α) • x₀) :=
      (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
        (continuous_const.sub (continuous_id.const_smul √(1 - α)))
    exact (hc1.smul hc2).aestronglyMeasurable
  let B : ℝ := α⁻¹ * (2 * Real.pi * α) ^ (-(d : ℝ) / 2) * √α
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ₀)
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦
      (continuous_forwardTransitionPDF_left hα y).aestronglyMeasurable)
    hF_int hF'_meas
    (ae_of_all μ₀ fun x₀ y _ ↦ norm_fderiv_forwardTransitionPDF_le hα x₀ y) (integrable_const B)
    (ae_of_all μ₀ fun x₀ y _ ↦ hF_deriv x₀ y)
  have hfderiv_eq : (fun x₀ ↦ F' x_t x₀) = fun x₀ ↦ fderiv ℝ (forwardTransitionPDF α x₀) x_t :=
    funext fun x₀ ↦ (hF_deriv x₀ x_t).fderiv.symm
  rw [hfderiv_eq] at hres
  exact hres

/-- Unconditional gradient formula for `marginalNoisyPDF α μ₀`:
`∇ (marginalNoisyPDF α μ₀) x_t = ∫ x₀, ∇ (forwardTransitionPDF α x₀) x_t ∂μ₀` for every
finite prior measure `μ₀` and `α > 0`. -/
theorem gradient_marginalNoisyPDF {α : ℝ} (hα : 0 < α)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    (x_t : EuclideanSpace ℝ (Fin d)) :
    ∇ (marginalNoisyPDF α μ₀) x_t =
      ∫ x₀, ∇ (forwardTransitionPDF α x₀) x_t ∂μ₀ := by
  let L := (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have hint : Integrable (fun x₀ ↦ fderiv ℝ (forwardTransitionPDF α x₀) x_t) μ₀ := by
    have hfd : ∀ x₀, fderiv ℝ (forwardTransitionPDF α x₀) x_t =
        -(α⁻¹ * forwardTransitionPDF α x₀ x_t) • innerSL ℝ (x_t - √(1 - α) • x₀) :=
      fun x₀ ↦ (hasFDerivAt_multivariateGaussianPDFReal_smul_one (√(1 - α) • x₀) hα x_t).fderiv
    simp_rw [hfd]
    have hc : Continuous fun x₀ ↦
        -(α⁻¹ * forwardTransitionPDF α x₀ x_t) • innerSL ℝ (x_t - √(1 - α) • x₀) :=
      (continuous_const.mul (continuous_forwardTransitionPDF_left hα x_t)).neg.smul
        ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          (continuous_const.sub (continuous_id.const_smul √(1 - α))))
    exact (integrable_const (α⁻¹ * (2 * Real.pi * α) ^ (-(d : ℝ) / 2) * √α)).mono'
      hc.aestronglyMeasurable
      (ae_of_all μ₀ fun x₀ ↦ norm_fderiv_forwardTransitionPDF_le hα x₀ x_t)
  rw [gradient, (hasFDerivAt_marginalNoisyPDF hα μ₀ x_t).fderiv]
  exact (L.integral_comp_comm hint).symm

/-- The log-density `x ↦ log (marginalNoisyPDF α μ₀ x)` is `C^∞` smooth on `ℝ^d` for any `α > 0`
and nonzero finite prior measure `μ₀` (Section 3.4 lines 397–399). -/
theorem contDiff_log_marginalNoisyPDF {α : ℝ} (hα : 0 < α)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) :
    ContDiff ℝ ∞ (fun x ↦ Real.log (marginalNoisyPDF α μ₀ x)) :=
  (contDiff_marginalNoisyPDF hα μ₀).log fun x ↦ (marginalNoisyPDF_pos hα μ₀ hμ₀ x).ne'

/-- The score field `scoreField (marginalNoisyPDF α μ₀)` is `C^∞` smooth on `ℝ^d` for any `α > 0`
and nonzero finite prior measure `μ₀` (Section 3.4 lines 397–399). -/
theorem contDiff_scoreField_marginalNoisyPDF {α : ℝ} (hα : 0 < α)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) :
    ContDiff ℝ ∞ (scoreField (marginalNoisyPDF α μ₀)) := by
  rw [funext (scoreField_def (marginalNoisyPDF α μ₀))]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    ((contDiff_log_marginalNoisyPDF hα μ₀ hμ₀).fderiv_right (m := ∞) (by simp))

/-- MMSE conditional noise expectation predictor
`𝔼[ε | x_t] = p_t(x_t)⁻¹ ∫ α^{-1/2}(x_t - √(1 - α) x_0) q(x_t | x_0) dμ_0(x_0)`
(Section 3.3, lines 284–288). -/
def mmseNoisePredictor (α : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (x_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (marginalNoisyPDF α μ₀ x_t)⁻¹ •
    ∫ x₀, forwardTransitionPDF α x₀ x_t • ((√α)⁻¹ • (x_t - √(1 - α) • x₀)) ∂μ₀

/-- Definitional unfolding of `mmseNoisePredictor`. -/
theorem mmseNoisePredictor_def (α : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (x_t : EuclideanSpace ℝ (Fin d)) :
    mmseNoisePredictor α μ₀ x_t =
      (marginalNoisyPDF α μ₀ x_t)⁻¹ •
        ∫ x₀, forwardTransitionPDF α x₀ x_t • ((√α)⁻¹ • (x_t - √(1 - α) • x₀)) ∂μ₀ := by rfl

/-- **Unconditional Tweedie–Miyasawa Score Identity (General Finite Prior Measure)**:
for any `α > 0` and any nonzero finite prior measure `μ₀` on `ℝ^d`, the MMSE conditional noise
predictor satisfies `𝔼[ε | x_t] = -√α ∇ log p_t(x_t)` at every `x_t ∈ ℝ^d`
(Section 3.3, lines 284–288). -/
theorem mmseNoisePredictor_eq_neg_sqrt_smul_gradient_log
    {α : ℝ} (hα : 0 < α) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0) (x_t : EuclideanSpace ℝ (Fin d)) :
    mmseNoisePredictor α μ₀ x_t =
      -√α • ∇ (fun y ↦ Real.log (marginalNoisyPDF α μ₀ y)) x_t := by
  have hp_pos := marginalNoisyPDF_pos hα μ₀ hμ₀ x_t
  have hp_diff := (hasFDerivAt_marginalNoisyPDF hα μ₀ x_t).differentiableAt
  rw [← scoreField_def, scoreField_eq_smul_gradient hp_pos hp_diff,
    gradient_marginalNoisyPDF hα μ₀ x_t]
  have hint :
      (∫ x₀, ∇ (forwardTransitionPDF α x₀) x_t ∂μ₀) =
        (-(√α)⁻¹) •
          ∫ x₀, forwardTransitionPDF α x₀ x_t • ((√α)⁻¹ • (x_t - √(1 - α) • x₀)) ∂μ₀ := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all μ₀ fun x₀ ↦ ?_)
    dsimp only
    rw [gradient_forwardTransitionPDF_right hα x₀ x_t, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [hint, mmseNoisePredictor_def, smul_smul, smul_smul]
  congr 1
  rw [mul_right_comm, neg_mul_neg, mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_mul]

/-- **Unconditional Tweedie–Miyasawa Score Identity (Probability Prior Measure)**:
for any probability measure `μ₀` on `ℝ^d` and `α > 0`,
`mmseNoisePredictor α μ₀ x_t = -√α • scoreField (marginalNoisyPDF α μ₀) x_t`
(Section 3.3, lines 284–288). -/
theorem mmseNoisePredictor_eq_neg_sqrt_smul_scoreField
    {α : ℝ} (hα : 0 < α) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] (x_t : EuclideanSpace ℝ (Fin d)) :
    mmseNoisePredictor α μ₀ x_t = -√α • scoreField (marginalNoisyPDF α μ₀) x_t := by
  rw [scoreField_def]
  exact mmseNoisePredictor_eq_neg_sqrt_smul_gradient_log hα μ₀ (IsProbabilityMeasure.ne_zero μ₀) x_t

/-- Empirical / finite-mixture marginal noisy density on canonical
`TauCeti.Probability.multivariateGaussianMixturePDFReal`:
`p_t(x_t) = ∑_k w_k 𝒩(x_t; √(1 - α) x_{0,k}, α I_d)`. -/
def empiricalMarginalNoisyPDF (α : ℝ) (w : StdSimplex ℝ≥0 (Fin K))
    (x₀ : Fin K → EuclideanSpace ℝ (Fin d)) (x_t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateGaussianMixturePDFReal w (fun k ↦ √(1 - α) • x₀ k)
    (fun _ ↦ α • (1 : Matrix (Fin d) (Fin d) ℝ)) x_t

/-- Definitional unfolding of `empiricalMarginalNoisyPDF`. -/
theorem empiricalMarginalNoisyPDF_def (α : ℝ) (w : StdSimplex ℝ≥0 (Fin K))
    (x₀ : Fin K → EuclideanSpace ℝ (Fin d)) (x_t : EuclideanSpace ℝ (Fin d)) :
    empiricalMarginalNoisyPDF α w x₀ x_t =
      multivariateGaussianMixturePDFReal w (fun k ↦ √(1 - α) • x₀ k)
        (fun _ ↦ α • (1 : Matrix (Fin d) (Fin d) ℝ)) x_t := by rfl

/-- Sum representation of `empiricalMarginalNoisyPDF` for `α > 0`. -/
theorem empiricalMarginalNoisyPDF_eq_sum {α : ℝ} (hα : 0 < α)
    (w : StdSimplex ℝ≥0 (Fin K)) (x₀ : Fin K → EuclideanSpace ℝ (Fin d))
    (x_t : EuclideanSpace ℝ (Fin d)) :
    empiricalMarginalNoisyPDF α w x₀ x_t =
      ∑ k : Fin K, (w.weights k : ℝ) * forwardTransitionPDF α (x₀ k) x_t := by
  rw [empiricalMarginalNoisyPDF_def,
    multivariateGaussianMixturePDFReal_eq_sum_of_posDef fun _ _ ↦ Matrix.PosDef.one.smul hα]
  rfl

/-- Empirical / finite-mixture MMSE conditional noise predictor
`𝔼[ε | x_t] = p_t(x_t)⁻¹ ∑_k w_k q(x_t | x_{0,k}) α^{-1/2}(x_t - √(1 - α) x_{0,k})`
(Section 3.3, lines 284–288). -/
def empiricalMmseNoisePredictor (α : ℝ) (w : StdSimplex ℝ≥0 (Fin K))
    (x₀ : Fin K → EuclideanSpace ℝ (Fin d))
    (x_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (empiricalMarginalNoisyPDF α w x₀ x_t)⁻¹ •
    ∑ k : Fin K,
      ((w.weights k : ℝ) * forwardTransitionPDF α (x₀ k) x_t) •
        ((√α)⁻¹ • (x_t - √(1 - α) • x₀ k))

/-- Definitional unfolding of `empiricalMmseNoisePredictor`. -/
theorem empiricalMmseNoisePredictor_def (α : ℝ) (w : StdSimplex ℝ≥0 (Fin K))
    (x₀ : Fin K → EuclideanSpace ℝ (Fin d)) (x_t : EuclideanSpace ℝ (Fin d)) :
    empiricalMmseNoisePredictor α w x₀ x_t =
      (empiricalMarginalNoisyPDF α w x₀ x_t)⁻¹ •
        ∑ k : Fin K,
          ((w.weights k : ℝ) * forwardTransitionPDF α (x₀ k) x_t) •
            ((√α)⁻¹ • (x_t - √(1 - α) • x₀ k)) := by rfl

/-- **Tweedie–Miyasawa Score Identity (Empirical / Simplex Mixture Prior)**:
for any `α > 0` and simplex weights `w : StdSimplex ℝ≥0 (Fin K)`,
`𝔼[ε | x_t] = -√α ∇ log p_t(x_t)` (Section 3.3, lines 284–288). -/
theorem empiricalMmseNoisePredictor_eq_neg_sqrt_smul_gradient_log
    {α : ℝ} (hα : 0 < α) (w : StdSimplex ℝ≥0 (Fin K))
    (x₀ : Fin K → EuclideanSpace ℝ (Fin d)) (x_t : EuclideanSpace ℝ (Fin d)) :
    empiricalMmseNoisePredictor α w x₀ x_t =
      -√α • ∇ (fun y ↦ Real.log (empiricalMarginalNoisyPDF α w x₀ y)) x_t := by
  have heq : empiricalMarginalNoisyPDF α w x₀ =
      fun y ↦ ∑ k : Fin K, (w.weights k : ℝ) * forwardTransitionPDF α (x₀ k) y :=
    funext fun y ↦ empiricalMarginalNoisyPDF_eq_sum hα w x₀ y
  have hw_pos : ∃ k : Fin K, 0 < w.weights k := by
    by_contra hall
    push Not at hall
    have hsum : (∑ k : Fin K, w.weights k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ nonpos_iff_eq_zero.mp (hall k)
    have h1 : (∑ k : Fin K, w.weights k) = 1 := by
      have := w.total
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
    exact zero_ne_one (hsum.symm.trans h1)
  have hp_pos : 0 < empiricalMarginalNoisyPDF α w x₀ x_t := by
    obtain ⟨k₀, hk₀⟩ := hw_pos
    rw [empiricalMarginalNoisyPDF_def]
    exact multivariateGaussianMixturePDFReal_pos ⟨k₀, hk₀, Matrix.PosDef.one.smul hα⟩ x_t
  have hgrad : HasGradientAt (empiricalMarginalNoisyPDF α w x₀)
      (∑ k : Fin K, (w.weights k : ℝ) • ∇ (forwardTransitionPDF α (x₀ k)) x_t) x_t := by
    rw [heq]
    have hfd : HasFDerivAt
        (fun y ↦ ∑ k : Fin K, (w.weights k : ℝ) * forwardTransitionPDF α (x₀ k) y)
        (∑ k : Fin K, (w.weights k : ℝ) •
          toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (forwardTransitionPDF α (x₀ k)) x_t)) x_t := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hk := hasGradientAt_multivariateGaussianPDFReal_smul_one (√(1 - α) • x₀ k) hα x_t
      have hk' := hk.hasFDerivAt.const_mul (w.weights k : ℝ)
      rw [← hk.gradient] at hk'
      exact hk'
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    simpa only [map_smul] using hfd
  rw [← scoreField_def, scoreField_eq_smul_gradient hp_pos hgrad.differentiableAt, hgrad.gradient,
    empiricalMmseNoisePredictor_def, smul_smul, mul_comm (-√α), ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gradient_forwardTransitionPDF_right hα (x₀ k) x_t, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hne : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hne]

end ForwardAndTweedie

/-! ### VP SDE noise schedule, reverse-time density, and latent diffusion -/

section VPSDEAndLatentDiffusion

variable {d m : ℕ}

/-- Variance-Preserving (VP) SDE cumulative noise schedule `α(t) = ∫_0^t β(s) ds`
(Section 3.3, line 297). -/
def vpNoiseSchedule (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, β s

/-- Definitional unfolding of `vpNoiseSchedule`. -/
theorem vpNoiseSchedule_def (β : ℝ → ℝ) (t : ℝ) :
    vpNoiseSchedule β t = ∫ s in (0 : ℝ)..t, β s := by rfl

/-- At `t = 0`, the cumulative noise schedule vanishes: `α(0) = 0`. -/
@[simp] theorem vpNoiseSchedule_zero (β : ℝ → ℝ) : vpNoiseSchedule β 0 = 0 :=
  intervalIntegral.integral_same

/-- Fundamental theorem of calculus for the VP SDE noise schedule: if `β` is continuous, then
`α'(t) = β(t)`. -/
theorem hasDerivAt_vpNoiseSchedule {β : ℝ → ℝ} (hβ : Continuous β) (t : ℝ) :
    HasDerivAt (vpNoiseSchedule β) (β t) t :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hβ.intervalIntegrable 0 t)
    (hβ.stronglyMeasurableAtFilter volume (𝓝 t)) hβ.continuousAt).hasDerivAt

/-- Non-negativity of the cumulative noise schedule `α(t) ≥ 0` for `t ≥ 0` when `β(s) ≥ 0`. -/
theorem vpNoiseSchedule_nonneg {β : ℝ → ℝ} (hβ : ∀ s, 0 ≤ β s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ vpNoiseSchedule β t :=
  intervalIntegral.integral_nonneg_of_forall ht hβ

/-- Monotonicity of the cumulative noise schedule `α(t₁) ≤ α(t₂)` for `t₁ ≤ t₂` when `β` is
continuous and non-negative. -/
theorem vpNoiseSchedule_mono {β : ℝ → ℝ} (hβ_cont : Continuous β) (hβ_nonneg : ∀ s, 0 ≤ β s)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    vpNoiseSchedule β t₁ ≤ vpNoiseSchedule β t₂ := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hβ_cont.intervalIntegrable (μ := volume) 0 t₁)
    (hβ_cont.intervalIntegrable (μ := volume) t₁ t₂)
  have hnonneg : 0 ≤ ∫ s in t₁..t₂, β s :=
    intervalIntegral.integral_nonneg_of_forall ht hβ_nonneg
  rw [vpNoiseSchedule_def, vpNoiseSchedule_def, ← hadj]
  linarith

/-- Time-reversed diffusion density `p̃_t(x) = p_{T - t}(x)` on `[0, T]`
(Section 3.3, line 304). -/
def reverseTimePDF (T : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p (T - t) x

/-- Definitional unfolding of `reverseTimePDF`. -/
theorem reverseTimePDF_def (T : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reverseTimePDF T p t x = p (T - t) x := by rfl

/-- At reverse time `t = 0`, the reverse density starts at the terminal forward density `p_T`. -/
@[simp] theorem reverseTimePDF_zero (T : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reverseTimePDF T p 0 x = p T x := by
  simp [reverseTimePDF_def]

/-- At reverse time `t = T`, the reverse density recovers the clean initial density `p_0`. -/
@[simp] theorem reverseTimePDF_end (T : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reverseTimePDF T p T x = p 0 x := by
  simp [reverseTimePDF_def]

/-- Reverse-time VP SDE drift vector field
`b_rev(t, x) = -(1/2) β(t) x - β(t) ∇ log p_t(x)` (Section 3.3, line 301). -/
def vpReverseDrift (β : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(1 / 2 * β t) • x - β t • scoreField (p t) x

/-- Definitional unfolding of `vpReverseDrift`. -/
theorem vpReverseDrift_def (β : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vpReverseDrift β p t x = -(1 / 2 * β t) • x - β t • scoreField (p t) x := by rfl

/-- Latent forward Gaussian noising `z_t = √(1 - α) E(x_0) + √α ε` for an encoder
`E : ℝ^d → ℝ^m` (Section 3.3, Eq. (6) `\label{eq:latentForward}`). -/
def latentForwardPerturb (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  forwardPerturb α (E x₀) ε

/-- Definitional unfolding of `latentForwardPerturb`. -/
theorem latentForwardPerturb_def (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin m)) :
    latentForwardPerturb E α x₀ ε = forwardPerturb α (E x₀) ε := by rfl

/-- Recovery of the latent Gaussian noise `ε` from `latentForwardPerturb E α x₀ ε` for `α > 0`. -/
theorem noise_of_latentForwardPerturb (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin m)) :
    (√α)⁻¹ • (latentForwardPerturb E α x₀ ε - √(1 - α) • E x₀) = ε :=
  noise_of_forwardPerturb hα (E x₀) ε

/-- Latent VAE decoding `x̂_0 = D(z_0)` from latent space `ℝ^m` to data space `ℝ^d`
(Section 3.3, Eq. (7) `\label{eq:latentDecoding}`). -/
def latentDecode (D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d) :=
  D z₀

/-- Definitional unfolding of `latentDecode`. -/
theorem latentDecode_def (D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    latentDecode D z₀ = D z₀ := by rfl

/-- At zero noise scale `α = 0`, decoding the latent forward perturbation recovers the
autoencoder reconstruction `D(E(x_0))`. -/
@[simp] theorem latentDecode_latentForwardPerturb_zero
    (D : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin m)) :
    latentDecode D (latentForwardPerturb E 0 x₀ ε) = D (E x₀) := by
  simp [latentDecode_def, latentForwardPerturb_def, forwardPerturb_def]

end VPSDEAndLatentDiffusion

end Papers.arxiv_2505_08246

end
