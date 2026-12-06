module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v1),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.Probability.Distributions.Gaussian.Continuity
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.MapInterpolation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Standard and Carré du Champ Flow Matching Foundations

This module formalizes the core constructions and identities of standard Flow Matching (FM) and
Carré du Champ Flow Matching (CDC-FM) from Sections 1–3 and Appendix C of `arXiv:2510.05930v1`:

1. Standard affine conditional flow (`\ref{eq:std_affine_flow}`), conditional probability path
   (`\ref{eq:ot_path}`), and target conditional/Eulerian velocities (Algorithm 1).
2. CDC-FM conditional covariance `\Sigma_t^\Gamma`, conditional flow `\psi_t^\Gamma`
   (`\ref{eq:CDC-FM_flowpath}`), and conditional Gaussian probability path
   (`\ref{eq:cdc_conditional_path}` / `\ref{eq:CDC_prob_path}`), together with the inductive-bias
   velocity covariance `\mathbf{I} - 2\Gamma^{1/2} + \Gamma` and its collapse to
   `\mathbf{I} - P` on orthogonal projections.
3. Characteristic continuity equation, empirical Gaussian mixtures (`\ref{eq:marginal_path}` and
   `\ref{eq:CDCapprox}`), weak convergence to the empirical data distribution as
   `(t, \sigma_{\min}) \to (1, 0)`, and the nearest-neighbor memorization ratio `M(y)`.
4. Quadratic FM regression loss (`\ref{eq:fm_loss}`), `L²` conditional-expectation marginalization
   (Lipman et al., 2023, Theorem 2) with exact Fréchet parameter-gradient equivalence, and
   training objectives for Algorithms 1–2.

## Main declarations

- `Papers.arxiv_2510_05930.stdFlowScale`, `stdAffineFlow`, `stdCondPath`, `stdCondVel`,
  `stdEulerianVel`: standard FM conditional path and velocity API.
- `Papers.arxiv_2510_05930.cdcSqrtFactor`, `cdcCondCov`, `cdcAffineFlow`, `cdcCondPath`,
  `cdcCondVel`, `cdcVelCov`: CDC-FM conditional path, matrix square-root identities, and
  inductive-bias velocity covariance.
- `Papers.arxiv_2510_05930.stdFlowContinuityEquation`, `cdcFlowContinuityEquation`,
  `uniformStdSimplex`, `stdEmpiricalMixture`, `cdcEmpiricalMixture`,
  `tendsto_stdCondMixture_empirical`, `nnRatio`: continuity equation, empirical mixture
  convergence, and memorization ratio.
- `Papers.arxiv_2510_05930.fmLoss`, `fmLoss_marginalization_eq`,
  `hasFDerivAt_fmLoss_eq_marginal`, `fderiv_fmLoss_eq_marginal`, `unitTimeMeasure`,
  `fmLossSample`, `cdcLossSample`, `fmTrainingMeasure`, `fmCondObjective`, `cdcCondObjective`,
  `fmObs`, `fmObsSigma`, `cdcObs`, `cdcObsSigma`, `fmCondObjective_eq_integral_stdCondPath`,
  `fderiv_fmCondObjective_eq_marginal`, `fderiv_cdcCondObjective_eq_marginal`:
  FM loss marginalization and Algorithms 1–2.

## Source correspondence

- `\label{eq:cdc_conditional_path}` (L136–139), `\label{eq:continuity}` (L172–174),
  `\label{eq:compatibility}` (L181–183), `\label{eq:std_affine_flow}` (L190–193),
  `\label{eq:ot_path}` (L197–199), `\label{eq:fm_loss}` (L205–207, Lipman et al. 2023 Thm 2
  L210), `\label{eq:marginal_path}` (L221–225): `stdFlowScale`, `stdAffineFlow`, `stdCondPath`,
  `stdFlowContinuityEquation`, `map_stdAffineFlow_stdGaussian`, `fmLoss`,
  `fmLoss_marginalization_eq`, `fmCondObjective_eq_integral_stdCondPath`,
  `fderiv_fmCondObjective_eq_marginal`, `fderiv_cdcCondObjective_eq_marginal`,
  `stdEmpiricalMixture`, `tendsto_stdCondMixture_empirical`.
- `\label{eq:CDC-FM_flowpath}` (L235–237), `\label{eq:CDC_prob_path}` (L242–244),
  velocity inductive bias (L252–255), `\label{eq:CDCapprox}` (L259–261),
  memorization ratio `M(y)` (L302): `cdcSqrtFactor`, `cdcCondCov`, `cdcAffineFlow`,
  `cdcCondPath`, `cdcFlowContinuityEquation`, `map_cdcAffineFlow_stdGaussian`,
  `map_cdcCondVel_stdGaussian`, `cdcVelCov_of_isProj`, `cdcEmpiricalMixture`, `nnRatio`.
- `\label{alg:flow-matching}` (L746–774), `\label{alg:flow-matching-modified}` (L777–798):
  `fmLossSample`, `cdcLossSample`, `fmTrainingMeasure`, `fmCondObjective`, `cdcCondObjective`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

/-! ### 1. Standard Flow Matching and CDC-FM Conditional Paths -/

section StdSchedule

/-- Linear noise schedule `\sigma_t = (1 - t) + t \sigma_{\min}` of standard affine FM. -/
def stdFlowScale (σmin t : ℝ) : ℝ :=
  (1 - t) + t * σmin

theorem stdFlowScale_def (σmin t : ℝ) :
    stdFlowScale σmin t = (1 - t) + t * σmin := by rw [stdFlowScale]

@[simp]
theorem stdFlowScale_zero (σmin : ℝ) : stdFlowScale σmin 0 = 1 := by
  simp [stdFlowScale_def]

@[simp]
theorem stdFlowScale_one (σmin : ℝ) : stdFlowScale σmin 1 = σmin := by
  simp [stdFlowScale_def]

theorem stdFlowScale_pos {σmin t : ℝ} (hσ : 0 < σmin) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < stdFlowScale σmin t := by
  rw [stdFlowScale_def]
  by_cases ht : t = 0
  · subst ht; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    linarith [mul_pos ht_pos hσ]

theorem stdFlowScale_nonneg {σmin t : ℝ} (hσ : 0 ≤ σmin) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ stdFlowScale σmin t := by
  rw [stdFlowScale_def]
  nlinarith

end StdSchedule

section StdFlowBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Standard FM affine conditional flow `\psi_t(x \mid x_1) = t x_1 + \sigma_t x`. -/
def stdAffineFlow (σmin t : ℝ) (x₁ x : E) : E :=
  t • x₁ + stdFlowScale σmin t • x

theorem stdAffineFlow_def (σmin t : ℝ) (x₁ : E) :
    stdAffineFlow σmin t x₁ = fun x ↦ t • x₁ + stdFlowScale σmin t • x := by
  funext x; rw [stdAffineFlow]

@[simp]
theorem stdAffineFlow_apply (σmin t : ℝ) (x₁ x : E) :
    stdAffineFlow σmin t x₁ x = t • x₁ + stdFlowScale σmin t • x := by
  rw [stdAffineFlow]

theorem stdAffineFlow_zero (σmin : ℝ) (x₁ x : E) :
    stdAffineFlow σmin 0 x₁ x = x := by
  simp [stdAffineFlow_apply]

/-- Conditional target velocity
`\frac{d}{dt}\psi_t(x_0 \mid x_1) = x_1 - (1 - \sigma_{\min}) x_0`. -/
def stdCondVel (σmin : ℝ) (x₁ x₀ : E) : E :=
  x₁ - (1 - σmin) • x₀

theorem stdCondVel_def (σmin : ℝ) (x₁ x₀ : E) :
    stdCondVel σmin x₁ x₀ = x₁ - (1 - σmin) • x₀ := by
  rw [stdCondVel]

/-- Eulerian conditional velocity `u_t(x \mid x_1)` matching `stdCondVel` along
`stdAffineFlow`. -/
def stdEulerianVel (σmin t : ℝ) (x₁ x : E) : E :=
  stdCondVel σmin x₁ ((stdFlowScale σmin t)⁻¹ • (x - t • x₁))

theorem stdEulerianVel_def (σmin t : ℝ) (x₁ x : E) :
    stdEulerianVel σmin t x₁ x =
      stdCondVel σmin x₁ ((stdFlowScale σmin t)⁻¹ • (x - t • x₁)) := by
  rw [stdEulerianVel]

theorem stdEulerianVel_comp_stdAffineFlow {σmin t : ℝ} (hσ : stdFlowScale σmin t ≠ 0)
    (x₁ x₀ : E) :
    stdEulerianVel σmin t x₁ (stdAffineFlow σmin t x₁ x₀) = stdCondVel σmin x₁ x₀ := by
  simp only [stdEulerianVel_def, stdAffineFlow_apply, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hσ, one_smul]

end StdFlowBasic

section StdFlowDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact time derivative of the standard affine conditional flow `\psi_t(x_0 \mid x_1)`. -/
theorem hasDerivAt_stdAffineFlow (σmin t : ℝ) (x₁ x₀ : E) :
    HasDerivAt (fun s ↦ stdAffineFlow σmin s x₁ x₀) (stdCondVel σmin x₁ x₀) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) t :=
    (hasDerivAt_id t).smul_const x₁
  have h2 : HasDerivAt (fun s : ℝ ↦ stdFlowScale σmin s) (-(1 : ℝ) + σmin) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) + s * σmin) ((0 - 1) + 1 * σmin) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_add
        ((hasDerivAt_id t).mul_const σmin)
    have heq : (fun s : ℝ ↦ stdFlowScale σmin s) = fun s ↦ (1 - s) + s * σmin := by
      funext s; exact stdFlowScale_def σmin s
    rw [heq]
    simpa only [zero_sub, one_mul] using hd
  have h3 : HasDerivAt (fun s : ℝ ↦ stdFlowScale σmin s • x₀) ((-(1 : ℝ) + σmin) • x₀) t :=
    h2.smul_const x₀
  have hsum : (fun s ↦ stdAffineFlow σmin s x₁ x₀) =
      fun s ↦ s • x₁ + stdFlowScale σmin s • x₀ := by
    funext s; exact stdAffineFlow_apply σmin s x₁ x₀
  rw [hsum]
  refine (h1.fun_add h3).congr_deriv ?_
  rw [stdCondVel_def, one_smul]
  module

end StdFlowDeriv

section ConditionalPaths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard FM conditional probability path
`p_t(\cdot \mid x_1) = \mathcal{N}(t x_1, \sigma_t^2 \mathbf{I})`. -/
def stdCondPath (σmin t : ℝ) (x₁ : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (t • x₁) ((stdFlowScale σmin t) ^ 2 • (1 : Matrix ι ι ℝ))

theorem stdCondPath_def (σmin t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    stdCondPath σmin t x₁ =
      multivariateGaussian (t • x₁) ((stdFlowScale σmin t) ^ 2 • (1 : Matrix ι ι ℝ)) := by
  rw [stdCondPath]

instance instIsProbabilityMeasureStdCondPath (σmin t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (stdCondPath σmin t x₁) := by
  rw [stdCondPath_def]
  infer_instance

/-- Pushing `\mathcal{N}(0, \mathbf{I})` forward along `stdAffineFlow` yields `stdCondPath`. -/
theorem map_stdAffineFlow_stdGaussian (σmin t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (stdAffineFlow σmin t x₁) = stdCondPath σmin t x₁ := by
  rw [stdCondPath_def, ← multivariateGaussian_zero_one]
  simpa only [stdAffineFlow_def, smul_zero, add_zero] using
    TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (t • x₁) (stdFlowScale σmin t)

/-- Matrix square-root factor `(1 - t)\mathbf{I} + t \widehat{\mathbf{\Gamma}}^{1/2}` of CDC-FM. -/
def cdcSqrtFactor (Γ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (1 - t) • (1 : Matrix ι ι ℝ) + t • CFC.sqrt Γ

theorem cdcSqrtFactor_def (Γ : Matrix ι ι ℝ) (t : ℝ) :
    cdcSqrtFactor Γ t = (1 - t) • (1 : Matrix ι ι ℝ) + t • CFC.sqrt Γ := by
  rw [cdcSqrtFactor]

@[simp]
theorem cdcSqrtFactor_zero (Γ : Matrix ι ι ℝ) : cdcSqrtFactor Γ 0 = 1 := by
  simp [cdcSqrtFactor_def]

@[simp]
theorem cdcSqrtFactor_one (Γ : Matrix ι ι ℝ) : cdcSqrtFactor Γ 1 = CFC.sqrt Γ := by
  simp [cdcSqrtFactor_def]

@[simp]
theorem cdcSqrtFactor_zero_matrix (t : ℝ) :
    cdcSqrtFactor (0 : Matrix ι ι ℝ) t = (1 - t) • (1 : Matrix ι ι ℝ) := by
  simp [cdcSqrtFactor_def]

/-- `cdcSqrtFactor \Gamma t` is Hermitian (symmetric over `\mathbb{R}`). -/
theorem isHermitian_cdcSqrtFactor (Γ : Matrix ι ι ℝ) (t : ℝ) :
    (cdcSqrtFactor Γ t).IsHermitian := by
  have hsqrt : (CFC.sqrt Γ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)).isHermitian
  rw [cdcSqrtFactor_def]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - t))).add
    (hsqrt.smul (IsSelfAdjoint.all t))

/-- For `\Gamma \succeq 0` and `t \in [0, 1]`, `cdcSqrtFactor \Gamma t` is positive semidefinite. -/
theorem posSemidef_cdcSqrtFactor (Γ : Matrix ι ι ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cdcSqrtFactor Γ t).PosSemidef := by
  have hsqrt : (CFC.sqrt Γ).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)
  rw [cdcSqrtFactor_def]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht1)).add (hsqrt.smul ht0)

/-- For `t \in [0, 1)`, `cdcSqrtFactor \Gamma t` is strictly positive definite. -/
theorem posDef_cdcSqrtFactor_of_mem_Ico (Γ : Matrix ι ι ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) : (cdcSqrtFactor Γ t).PosDef := by
  have hsqrt : (CFC.sqrt Γ).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)
  rw [cdcSqrtFactor_def]
  exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.smul (sub_pos.mpr ht1)) (hsqrt.smul ht0)

/-- For `\Gamma \succ 0` and `t \in [0, 1]`, `cdcSqrtFactor \Gamma t` is positive definite. -/
theorem posDef_cdcSqrtFactor_of_posDef {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (cdcSqrtFactor Γ t).PosDef := by
  by_cases ht : t < 1
  · exact posDef_cdcSqrtFactor_of_mem_Ico Γ ht0 ht
  · have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp ht)
    subst ht_eq
    rw [cdcSqrtFactor_one]
    have hsqrt_psd : (CFC.sqrt Γ).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)
    have hunit : IsUnit (CFC.sqrt Γ) := by
      have hsq : CFC.sqrt Γ * CFC.sqrt Γ = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.posSemidef.nonneg
      exact isUnit_of_mul_isUnit_left (hsq ▸ hΓ.isUnit)
    exact hsqrt_psd.posDef_iff_isUnit.mpr hunit

/-- CDC-FM conditional covariance
`\Sigma_t^\Gamma = [(1 - t)\mathbf{I} + t \widehat{\mathbf{\Gamma}}^{1/2}]^2`. -/
def cdcCondCov (Γ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  cdcSqrtFactor Γ t * cdcSqrtFactor Γ t

theorem cdcCondCov_def (Γ : Matrix ι ι ℝ) (t : ℝ) :
    cdcCondCov Γ t = cdcSqrtFactor Γ t * cdcSqrtFactor Γ t := by
  rw [cdcCondCov]

@[simp]
theorem cdcCondCov_zero (Γ : Matrix ι ι ℝ) : cdcCondCov Γ 0 = 1 := by
  simp [cdcCondCov_def]

@[simp]
theorem cdcCondCov_one {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) : cdcCondCov Γ 1 = Γ := by
  simp only [cdcCondCov_def, cdcSqrtFactor_one]
  exact CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg

@[simp]
theorem cdcCondCov_zero_matrix (t : ℝ) :
    cdcCondCov (0 : Matrix ι ι ℝ) t = (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) := by
  simp [cdcCondCov_def, smul_smul, pow_two]

/-- `cdcCondCov \Gamma t` is Hermitian for every `\Gamma` and `t`. -/
theorem isHermitian_cdcCondCov (Γ : Matrix ι ι ℝ) (t : ℝ) :
    (cdcCondCov Γ t).IsHermitian := by
  have hh := isHermitian_cdcSqrtFactor Γ t
  rw [cdcCondCov_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, hh.eq]

/-- `cdcCondCov \Gamma t` is positive semidefinite for all `t \in \mathbb{R}`. -/
theorem posSemidef_cdcCondCov (Γ : Matrix ι ι ℝ) (t : ℝ) :
    (cdcCondCov Γ t).PosSemidef := by
  have hh := isHermitian_cdcSqrtFactor Γ t
  rw [cdcCondCov_def]
  nth_rw 2 [← hh.eq]
  exact Matrix.posSemidef_self_mul_conjTranspose (cdcSqrtFactor Γ t)

/-- `cdcCondCov \Gamma t` is positive definite for `t \in [0, 1)`. -/
theorem posDef_cdcCondCov_of_mem_Ico (Γ : Matrix ι ι ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (cdcCondCov Γ t).PosDef := by
  have hpd := posDef_cdcSqrtFactor_of_mem_Ico Γ ht0 ht1
  have hh := isHermitian_cdcSqrtFactor Γ t
  rw [cdcCondCov_def]
  nth_rw 2 [← hh.eq]
  exact Matrix.PosDef.mul_conjTranspose_self (cdcSqrtFactor Γ t)
    (Matrix.vecMul_injective_iff_isUnit.mpr hpd.isUnit)

/-- `cdcCondCov \Gamma t` is positive definite on `[0, 1]` whenever `\Gamma` is positive
definite. -/
theorem posDef_cdcCondCov_of_posDef {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (cdcCondCov Γ t).PosDef := by
  have hpd := posDef_cdcSqrtFactor_of_posDef hΓ ht0 ht1
  have hh := isHermitian_cdcSqrtFactor Γ t
  rw [cdcCondCov_def]
  nth_rw 2 [← hh.eq]
  exact Matrix.PosDef.mul_conjTranspose_self (cdcSqrtFactor Γ t)
    (Matrix.vecMul_injective_iff_isUnit.mpr hpd.isUnit)

/-- On `t \in [0, 1]`, the CFC square root of `cdcCondCov \Gamma t` is `cdcSqrtFactor \Gamma t`. -/
theorem sqrt_cdcCondCov_eq (Γ : Matrix ι ι ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CFC.sqrt (cdcCondCov Γ t) = cdcSqrtFactor Γ t := by
  have hfac := posSemidef_cdcSqrtFactor Γ ht0 ht1
  have hsq : cdcCondCov Γ t = (cdcSqrtFactor Γ t) ^ 2 := by rw [cdcCondCov_def, sq]
  rw [hsq, CFC.sqrt_sq (cdcSqrtFactor Γ t) hfac.nonneg]

/-- Expansion `\Sigma_t^\Gamma = (1 - t)^2\mathbf{I} + 2t(1 - t)\Gamma^{1/2} + t^2\Gamma`. -/
theorem cdcCondCov_eq_expanded {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (t : ℝ) :
    cdcCondCov Γ t =
      (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) + (2 * t * (1 - t)) • CFC.sqrt Γ + t ^ 2 • Γ := by
  have hsqrt_sq : CFC.sqrt Γ * CFC.sqrt Γ = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg
  rw [cdcCondCov_def, cdcSqrtFactor_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hsqrt_sq, smul_smul]
  have h1 : (1 - t) * (1 - t) = (1 - t) ^ 2 := by ring
  have h2 : t * (1 - t) + (1 - t) * t = 2 * t * (1 - t) := by ring
  have h3 : t * t = t ^ 2 := by ring
  rw [h1, h3]
  calc
    (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) + (t * (1 - t)) • CFC.sqrt Γ +
        (((1 - t) * t) • CFC.sqrt Γ + t ^ 2 • Γ)
      = (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) +
          ((t * (1 - t)) • CFC.sqrt Γ + ((1 - t) * t) • CFC.sqrt Γ) + t ^ 2 • Γ := by
        abel
    _ = (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) + (2 * t * (1 - t)) • CFC.sqrt Γ + t ^ 2 • Γ := by
        rw [← add_smul, h2]

/-- CDC-FM conditional flow `\psi_t^\Gamma(x \mid x_1)`. -/
def cdcAffineFlow (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  t • x₁ + (cdcSqrtFactor Γ t).toEuclideanLin x

theorem cdcAffineFlow_def (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    cdcAffineFlow Γ t x₁ = fun x ↦ t • x₁ + (cdcSqrtFactor Γ t).toEuclideanLin x := by
  funext x; rw [cdcAffineFlow]

@[simp]
theorem cdcAffineFlow_apply (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ x : EuclideanSpace ℝ ι) :
    cdcAffineFlow Γ t x₁ x = t • x₁ + (cdcSqrtFactor Γ t).toEuclideanLin x := by
  rw [cdcAffineFlow]

theorem cdcAffineFlow_zero (Γ : Matrix ι ι ℝ) (x₁ x : EuclideanSpace ℝ ι) :
    cdcAffineFlow Γ 0 x₁ x = x := by
  simp [cdcAffineFlow_apply]

theorem cdcAffineFlow_zero_matrix (t : ℝ) (x₁ x : EuclideanSpace ℝ ι) :
    cdcAffineFlow (0 : Matrix ι ι ℝ) t x₁ x = stdAffineFlow 0 t x₁ x := by
  simp [cdcAffineFlow_apply, stdAffineFlow_apply, stdFlowScale_def]

/-- CDC-FM conditional probability path
`p_t(\cdot \mid x_1) = \mathcal{N}(t x_1, \Sigma_t^\Gamma)`. -/
def cdcCondPath (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (t • x₁) (cdcCondCov Γ t)

theorem cdcCondPath_def (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    cdcCondPath Γ t x₁ = multivariateGaussian (t • x₁) (cdcCondCov Γ t) := by
  rw [cdcCondPath]

instance instIsProbabilityMeasureCdcCondPath (Γ : Matrix ι ι ℝ) (t : ℝ)
    (x₁ : EuclideanSpace ℝ ι) : IsProbabilityMeasure (cdcCondPath Γ t x₁) := by
  rw [cdcCondPath_def]
  infer_instance

@[simp]
theorem cdcCondPath_zero (Γ : Matrix ι ι ℝ) (x₁ : EuclideanSpace ℝ ι) :
    cdcCondPath Γ 0 x₁ = stdGaussian (EuclideanSpace ℝ ι) := by
  simp [cdcCondPath_def, multivariateGaussian_zero_one]

@[simp]
theorem cdcCondPath_one {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (x₁ : EuclideanSpace ℝ ι) :
    cdcCondPath Γ 1 x₁ = multivariateGaussian x₁ Γ := by
  simp [cdcCondPath_def, cdcCondCov_one hΓ]

@[simp]
theorem cdcCondPath_zero_matrix (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    cdcCondPath (0 : Matrix ι ι ℝ) t x₁ = stdCondPath 0 t x₁ := by
  simp [cdcCondPath_def, stdCondPath_def, stdFlowScale_def]

/-- Pushing `\mathcal{N}(0, \mathbf{I})` forward along `cdcAffineFlow` yields `cdcCondPath`. -/
theorem map_cdcAffineFlow_stdGaussian (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (cdcAffineFlow Γ t x₁) = cdcCondPath Γ t x₁ := by
  have h1 : cdcAffineFlow Γ t x₁ =
      fun x ↦ (cdcSqrtFactor Γ t).toEuclideanLin x + t • x₁ := by
    funext x; rw [cdcAffineFlow_apply, add_comm]
  have hh := isHermitian_cdcSqrtFactor Γ t
  have hcov : cdcSqrtFactor Γ t * 1 * (cdcSqrtFactor Γ t)ᵀ = cdcCondCov Γ t := by
    rw [Matrix.mul_one, ← Matrix.conjTranspose_eq_transpose_of_trivial, hh.eq, cdcCondCov_def]
  rw [cdcCondPath_def, h1, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (cdcSqrtFactor Γ t) (t • x₁), hcov]
  simp

private lemma toEuclideanLin_one :
    (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (1 : Matrix ι ι ℝ), map_one]
  rfl

/-- Conditional target velocity of CDC-FM:
`x_1 - (\mathbf{I} - \widehat{\mathbf{\Gamma}}^{1/2}) x_0`. -/
def cdcCondVel (Γ : Matrix ι ι ℝ) (x₁ x₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x₁ - ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ).toEuclideanLin x₀

theorem cdcCondVel_def (Γ : Matrix ι ι ℝ) (x₁ x₀ : EuclideanSpace ℝ ι) :
    cdcCondVel Γ x₁ x₀ = x₁ - ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ).toEuclideanLin x₀ := by
  rw [cdcCondVel]

/-- Exact time derivative of the CDC-FM conditional flow `\psi_t^\Gamma(x_0 \mid x_1)`. -/
theorem hasDerivAt_cdcAffineFlow (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ x₀ : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ cdcAffineFlow Γ s x₁ x₀) (cdcCondVel Γ x₁ x₀) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) t :=
    (hasDerivAt_id t).smul_const x₁
  have hlin : (fun s : ℝ ↦ (cdcSqrtFactor Γ s).toEuclideanLin x₀) =
      fun s ↦ (1 - s) • x₀ + s • (CFC.sqrt Γ).toEuclideanLin x₀ := by
    funext s
    simp only [cdcSqrtFactor_def, map_add, map_smul, toEuclideanLin_one,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀ + s • (CFC.sqrt Γ).toEuclideanLin x₀)
      ((-1 : ℝ) • x₀ + (1 : ℝ) • (CFC.sqrt Γ).toEuclideanLin x₀) t := by
    have hs1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀) ((0 - 1 : ℝ) • x₀) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const x₀
    have hs2 : HasDerivAt (fun s : ℝ ↦ s • (CFC.sqrt Γ).toEuclideanLin x₀)
        ((1 : ℝ) • (CFC.sqrt Γ).toEuclideanLin x₀) t :=
      (hasDerivAt_id t).smul_const _
    simpa only [zero_sub] using hs1.fun_add hs2
  have h2' : HasDerivAt (fun s : ℝ ↦ (cdcSqrtFactor Γ s).toEuclideanLin x₀)
      (-x₀ + (CFC.sqrt Γ).toEuclideanLin x₀) t := by
    rw [hlin]; simpa only [neg_smul, one_smul] using h2
  have hsum : (fun s ↦ cdcAffineFlow Γ s x₁ x₀) =
      fun s ↦ s • x₁ + (cdcSqrtFactor Γ s).toEuclideanLin x₀ := by
    funext s; exact cdcAffineFlow_apply Γ s x₁ x₀
  rw [hsum]
  refine (h1.fun_add h2').congr_deriv ?_
  rw [cdcCondVel_def, map_sub, toEuclideanLin_one, LinearMap.sub_apply,
    LinearMap.id_coe, id_eq, one_smul]
  module

/-- Covariance `(\mathbf{I} - \widehat{\mathbf{\Gamma}}^{1/2})^2` of CDC-FM conditional
velocity. -/
def cdcVelCov (Γ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ) * ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ)

theorem cdcVelCov_def (Γ : Matrix ι ι ℝ) :
    cdcVelCov Γ = ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ) * ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ) := by
  rw [cdcVelCov]

/-- Exact expansion `cdcVelCov \Gamma = \mathbf{I} - 2 \Gamma^{1/2} + \Gamma` (Section 3.1). -/
theorem cdcVelCov_eq {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) :
    cdcVelCov Γ = 1 - (2 : ℝ) • CFC.sqrt Γ + Γ := by
  have hsq : CFC.sqrt Γ * CFC.sqrt Γ = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg
  rw [cdcVelCov_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq, two_smul]
  abel

/-- For an orthogonal projection `P` (`Pᴴ = P` and `P * P = P`), `cdcVelCov P = \mathbf{I} - P`. -/
theorem cdcVelCov_of_isProj {P : Matrix ι ι ℝ} (hPh : P.IsHermitian) (hPid : P * P = P) :
    cdcVelCov P = 1 - P := by
  have hPpsd : P.PosSemidef := by
    rw [← hPid]
    nth_rw 2 [← hPh.eq]
    exact Matrix.posSemidef_self_mul_conjTranspose P
  have hsqrt : CFC.sqrt P = P := by
    have hp : P ^ 2 = P := by rw [sq, hPid]
    simpa only [hp] using CFC.sqrt_sq P hPpsd.nonneg
  rw [cdcVelCov_eq hPpsd, hsqrt, two_smul]
  abel

/-- For `X_0 \sim \mathcal{N}(0, \mathbf{I})`, `cdcCondVel \Gamma x_1 X_0` has law
`\mathcal{N}(x_1, cdcVelCov \Gamma)`. -/
theorem map_cdcCondVel_stdGaussian (Γ : Matrix ι ι ℝ) (x₁ : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (cdcCondVel Γ x₁) =
      multivariateGaussian x₁ (cdcVelCov Γ) := by
  have h1 : cdcCondVel Γ x₁ =
      fun x ↦ (-((1 : Matrix ι ι ℝ) - CFC.sqrt Γ)).toEuclideanLin x + x₁ := by
    funext x
    rw [cdcCondVel_def, map_neg, LinearMap.neg_apply, sub_eq_add_neg, add_comm]
  have hh : ((1 : Matrix ι ι ℝ) - CFC.sqrt Γ).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Γ)).isHermitian
  have hcov : (-(1 - CFC.sqrt Γ)) * 1 * (-(1 - CFC.sqrt Γ))ᵀ = cdcVelCov Γ := by
    rw [Matrix.mul_one, Matrix.transpose_neg, neg_mul_neg,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hh.eq, cdcVelCov_def]
  rw [h1, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (-(1 - CFC.sqrt Γ)) x₁, hcov]
  simp

end ConditionalPaths

/-! ### 2. Continuity Equation, Empirical Mixtures, Weak Limit, and Memorization Ratio -/

section MixturesAndContinuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every `\sigma_{\min}`, the standard FM conditional Gaussian path satisfies a continuity
equation on `[0, 1]` (`\ref{eq:continuity}`, `\ref{eq:ot_path}`). -/
theorem stdFlowContinuityEquation (σmin : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    ∃ v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      TauCeti.IsContinuityEquation (fun t ↦ stdCondPath σmin t x₁) v 0 1 := by
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ x₁ + σmin • x
  have hT_cont : Continuous T := continuous_const.add (continuous_id.const_smul σmin)
  have hT_mem : MemLp (fun x ↦ T x - x) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ T x - x) = fun x ↦ x₁ + (σmin - 1) • x := by
      funext x; dsimp only [T]; module
    rw [heq]
    exact (memLp_const x₁).add
      ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).const_smul (σmin - 1))
  have hint : ∫⁻ x, ‖T x - x‖ₑ ∂(stdGaussian (EuclideanSpace ℝ ι)) < ∞ :=
    (hT_mem.integrable one_le_two).2
  obtain ⟨v, hv, _⟩ := TauCeti.exists_isContinuityEquation_map_smul_add_smul
    (stdGaussian (EuclideanSpace ℝ ι)) hT_cont.measurable hint
  refine ⟨v, ?_⟩
  have hpath : ∀ t, (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ (1 - t) • x + t • T x) =
      stdCondPath σmin t x₁ := fun t ↦ by
    rw [← map_stdAffineFlow_stdGaussian σmin t x₁]
    congr 1
    funext x
    simp only [T, stdAffineFlow_apply, stdFlowScale_def]
    module
  simpa only [hpath] using hv

/-- For every `\Gamma`, the CDC-FM conditional Gaussian path satisfies a continuity equation
on `[0, 1]`. -/
theorem cdcFlowContinuityEquation (Γ : Matrix ι ι ℝ) (x₁ : EuclideanSpace ℝ ι) :
    ∃ v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      TauCeti.IsContinuityEquation (fun t ↦ cdcCondPath Γ t x₁) v 0 1 := by
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ x₁ + (CFC.sqrt Γ).toEuclideanLin x
  have hT_cont : Continuous T :=
    continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ)).continuous
  have hT_mem : MemLp (fun x ↦ T x - x) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hL : MemLp (fun x : EuclideanSpace ℝ ι ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ - 1)) x) 2
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).continuousLinearMap_comp
        (𝕜 := ℝ) (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ - 1))
    have heq : (fun x ↦ T x - x) =
        fun x ↦ x₁ + (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ - 1)) x := by
      funext x
      rw [Matrix.toEuclideanCLM_apply]
      simp only [T, map_sub, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_coe, id_eq]
      module
    rw [heq]
    exact (memLp_const x₁).add hL
  have hint : ∫⁻ x, ‖T x - x‖ₑ ∂(stdGaussian (EuclideanSpace ℝ ι)) < ∞ :=
    (hT_mem.integrable one_le_two).2
  obtain ⟨v, hv, _⟩ := TauCeti.exists_isContinuityEquation_map_smul_add_smul
    (stdGaussian (EuclideanSpace ℝ ι)) hT_cont.measurable hint
  refine ⟨v, ?_⟩
  have hpath : ∀ t, (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ (1 - t) • x + t • T x) =
      cdcCondPath Γ t x₁ := fun t ↦ by
    rw [← map_cdcAffineFlow_stdGaussian Γ t x₁]
    congr 1
    funext x
    simp only [T, cdcAffineFlow_apply, cdcSqrtFactor_def, map_add, map_smul, smul_add,
      toEuclideanLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    module
  simpa only [hpath] using hv

/-- Uniform probability weights on `Fin N` for `0 < N`. -/
def uniformStdSimplex (N : ℕ) [NeZero N] : Convexity.StdSimplex ℝ≥0 (Fin N) where
  weights := Finsupp.onFinset Finset.univ (fun _ ↦ (N : ℝ≥0)⁻¹) (by simp)
  nonneg _ := zero_le
  total := by
    simp [Finsupp.sum_fintype, NeZero.ne N]

@[simp]
theorem uniformStdSimplex_weights {N : ℕ} [NeZero N] (i : Fin N) :
    (uniformStdSimplex N).weights i = (N : ℝ≥0)⁻¹ := by
  rw [uniformStdSimplex]
  simp

/-- Empirical isotropic Gaussian mixture
`\frac{1}{N} \sum_{i=1}^N \mathcal{N}(x^{(i)}, v \mathbf{I})`. -/
def stdEmpiricalMixture {N : ℕ} [NeZero N] (v : ℝ) (x : Fin N → EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure
    (uniformStdSimplex N) x (fun _ ↦ v • (1 : Matrix ι ι ℝ))

theorem stdEmpiricalMixture_def {N : ℕ} [NeZero N] (v : ℝ) (x : Fin N → EuclideanSpace ℝ ι) :
    stdEmpiricalMixture v x = TauCeti.Probability.multivariateGaussianMixtureMeasure
      (uniformStdSimplex N) x (fun _ ↦ v • (1 : Matrix ι ι ℝ)) := by
  rw [stdEmpiricalMixture]

instance instIsProbabilityMeasureStdEmpiricalMixture {N : ℕ} [NeZero N] (v : ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) : IsProbabilityMeasure (stdEmpiricalMixture v x) := by
  rw [stdEmpiricalMixture_def]
  infer_instance

/-- Empirical anisotropic CDC Gaussian mixture
`\frac{1}{N} \sum_{i=1}^N \mathcal{N}(x^{(i)}, \widehat{\mathbf{\Gamma}}_i)`. -/
def cdcEmpiricalMixture {N : ℕ} [NeZero N] (Γ : Fin N → Matrix ι ι ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure (uniformStdSimplex N) x Γ

theorem cdcEmpiricalMixture_def {N : ℕ} [NeZero N] (Γ : Fin N → Matrix ι ι ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    cdcEmpiricalMixture Γ x =
      TauCeti.Probability.multivariateGaussianMixtureMeasure (uniformStdSimplex N) x Γ := by
  rw [cdcEmpiricalMixture]

/-- Empirical marginal of conditional Gaussian path `p_t(\cdot \mid x^{(i)})` at any `t` matches
a uniform Gaussian mixture. -/
theorem avg_stdCondPath_eq_mixture {N : ℕ} [NeZero N] (σmin t : ℝ)
    (x : Fin N → EuclideanSpace ℝ ι) :
    (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • stdCondPath σmin t (x i)) =
      TauCeti.Probability.multivariateGaussianMixtureMeasure (uniformStdSimplex N)
        (fun i ↦ t • x i) (fun _ ↦ (stdFlowScale σmin t) ^ 2 • (1 : Matrix ι ι ℝ)) := by
  rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [stdCondPath_def]

/-- Empirical marginal of conditional Gaussian path `p_t(\cdot \mid x^{(i)})` at `t = 1` matches
`stdEmpiricalMixture`. -/
theorem avg_stdCondPath_one {N : ℕ} [NeZero N] (σmin : ℝ) (x : Fin N → EuclideanSpace ℝ ι) :
    (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • stdCondPath σmin 1 (x i)) =
      stdEmpiricalMixture (σmin ^ 2) x := by
  rw [stdEmpiricalMixture_def, avg_stdCondPath_eq_mixture]
  simp

/-- At zero bandwidth, `stdEmpiricalMixture 0 x` is the uniform empirical Dirac measure. -/
theorem stdEmpiricalMixture_zero {N : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ ι) :
    stdEmpiricalMixture 0 x = ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x i) := by
  rw [stdEmpiricalMixture_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [TauCeti.Probability.multivariateGaussian_zero_right]

/-- Empirical marginal of CDC-FM conditional paths at `t = 1` matches `cdcEmpiricalMixture`. -/
theorem avg_cdcCondPath_one {N : ℕ} [NeZero N] {Γ : Fin N → Matrix ι ι ℝ}
    (hΓ : ∀ i, (Γ i).PosSemidef) (x : Fin N → EuclideanSpace ℝ ι) :
    (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • cdcCondPath (Γ i) 1 (x i)) =
      cdcEmpiricalMixture Γ x := by
  rw [cdcEmpiricalMixture_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cdcCondPath_one (hΓ i)]
  simp

/-- Marginalizing `cdcCondPath` against the empirical measure recovers `cdcEmpiricalMixture`. -/
theorem bind_empirical_cdcCondPath_one {N : ℕ} [NeZero N]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hΓm : Measurable Γ) (hΓ : ∀ x, (Γ x).PosSemidef)
    (x : Fin N → EuclideanSpace ℝ ι) :
    (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) • Measure.dirac (x i)).bind
        (fun y ↦ cdcCondPath (Γ y) 1 y) =
      cdcEmpiricalMixture (fun i ↦ Γ (x i)) x := by
  have hmeas_fn : Measurable (fun y ↦ cdcCondPath (Γ y) 1 y) := by
    have hfun : (fun y ↦ cdcCondPath (Γ y) 1 y) =
        fun y ↦ multivariateGaussian y (cdcCondCov (Γ y) 1) := by
      funext y; simp [cdcCondPath_def]
    rw [hfun]
    have hsqrtm : Measurable (fun y ↦ CFC.sqrt (Γ y)) :=
      Matrix.measurable_cfc_sqrt.comp hΓm
    have hcovm : Measurable (fun y ↦ cdcCondCov (Γ y) 1) := by
      have hsq : (fun y ↦ cdcCondCov (Γ y) 1) =
          fun y ↦ CFC.sqrt (Γ y) * CFC.sqrt (Γ y) := by
        funext y; simp [cdcCondCov_def]
      rw [hsq]
      refine Measurable.of_eval_matrix _ fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact ((Matrix.measurable_apply (i := i) (j := k)).comp hsqrtm).mul
        ((Matrix.measurable_apply (i := k) (j := j)).comp hsqrtm)
    exact measurable_multivariateGaussian.comp (measurable_id.prodMk hcovm)
  rw [← avg_cdcCondPath_one (fun i ↦ hΓ (x i)) x]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs hmeas_fn.aemeasurable, lintegral_finsetSum_measure]
  conv_rhs => rw [← Measure.sum_fintype]
  rw [Measure.sum_apply _ hs, tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm : Measurable (fun a ↦ cdcCondPath (Γ a) 1 a s) :=
    (Measure.measurable_coe hs).comp hmeas_fn
  rw [lintegral_smul_measure, lintegral_dirac' _ hm, smul_eq_mul]

/-- Weak limit of standard FM empirical Gaussian mixture as `(t, \sigma_{\min}) \to (1, 0)`:
the probability measure `\frac{1}{N}\sum_{i=1}^N p_t(\cdot \mid x^{(i)})` converges weakly to
the uniform empirical measure `\frac{1}{N}\sum_{i=1}^N \delta_{x^{(i)}}`. -/
theorem tendsto_stdCondMixture_empirical {N : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ ι) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        Measure.toProbabilityMeasure
          (TauCeti.Probability.multivariateGaussianMixtureMeasure (uniformStdSimplex N)
            (fun i ↦ p.1 • x i)
            (fun _ ↦ (stdFlowScale p.2 p.1) ^ 2 • (1 : Matrix ι ι ℝ))))
      (nhds (1, 0))
      (nhds (stdEmpiricalMixture 0 x).toProbabilityMeasure) := by
  have hcomp : ∀ i : Fin N, Filter.Tendsto
      (fun p : ℝ × ℝ ↦ (stdCondPath p.2 p.1 (x i)).toProbabilityMeasure)
      (nhds (1, 0))
      (nhds (Measure.dirac (x i)).toProbabilityMeasure) := fun i ↦ by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        (multivariateGaussian (p.1 • x i)
          ((stdFlowScale p.2 p.1) ^ 2 • (1 : Matrix ι ι ℝ))).toProbabilityMeasure) := by
      refine Continuous.multivariateGaussian (continuous_fst.smul continuous_const) ?_ fun p ↦ ?_
      · exact ((((continuous_const.sub continuous_fst).add
          (continuous_fst.mul continuous_snd)).pow 2).smul continuous_const)
      · exact Matrix.PosSemidef.one.smul (sq_nonneg _)
    have h0 : multivariateGaussian ((1 : ℝ) • x i)
        ((stdFlowScale 0 1) ^ 2 • (1 : Matrix ι ι ℝ)) = Measure.dirac (x i) := by
      simp [TauCeti.Probability.multivariateGaussian_zero_right]
    simpa [stdCondPath_def, h0] using hcont.continuousAt (x := (1, 0)).tendsto
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlint : ∀ p : ℝ × ℝ,
      (∫ z, f z ∂((TauCeti.Probability.multivariateGaussianMixtureMeasure (uniformStdSimplex N)
          (fun i ↦ p.1 • x i)
          (fun _ ↦ (stdFlowScale p.2 p.1) ^ 2 • (1 : Matrix ι ι ℝ))).toProbabilityMeasure :
          Measure (EuclideanSpace ℝ ι))) =
        ∑ i : Fin N, (N : ℝ)⁻¹ * ∫ z, f z ∂(stdCondPath p.2 p.1 (x i)) := fun p ↦ by
    rw [Measure.coe_toProbabilityMeasure,
      TauCeti.Probability.integral_multivariateGaussianMixtureMeasure (f.integrable _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [stdCondPath_def, smul_eq_mul]
  have hrint :
      (∫ z, f z ∂((stdEmpiricalMixture 0 x).toProbabilityMeasure :
          Measure (EuclideanSpace ℝ ι))) =
        ∑ i : Fin N, (N : ℝ)⁻¹ * ∫ z, f z ∂(Measure.dirac (x i)) := by
    rw [Measure.coe_toProbabilityMeasure, stdEmpiricalMixture_def,
      TauCeti.Probability.integral_multivariateGaussianMixtureMeasure (f.integrable _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [TauCeti.Probability.multivariateGaussian_zero_right, smul_eq_mul]
  simp_rw [hlint, hrint]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hcomp i)) f
  exact tendsto_const_nhds.mul hi

end MixturesAndContinuity

section MarginalAndMemorization

/-- Continuous marginalization of conditional path `K` against target distribution `\nu`. -/
def marginalPath {E : Type*} [MeasurableSpace E] (ν : Measure E) (K : E → Measure E) :
    Measure E :=
  ν.bind K

theorem marginalPath_def {E : Type*} [MeasurableSpace E] (ν : Measure E) (K : E → Measure E) :
    marginalPath ν K = ν.bind K := by
  rw [marginalPath]

/-- Nearest-neighbor ratio `M(y) = \|y - x^{(1)}\| / \|y - x^{(2)}\|` for memorization
(Section 3, L302). -/
def nnRatio {E : Type*} [NormedAddCommGroup E] {N : ℕ} (x : Fin N → E) (i₁ i₂ : Fin N)
    (y : E) : ℝ :=
  ‖y - x i₁‖ / ‖y - x i₂‖

theorem nnRatio_def {E : Type*} [NormedAddCommGroup E] {N : ℕ} (x : Fin N → E) (i₁ i₂ : Fin N)
    (y : E) :
    nnRatio x i₁ i₂ y = ‖y - x i₁‖ / ‖y - x i₂‖ := by
  rw [nnRatio]

theorem nnRatio_nonneg {E : Type*} [NormedAddCommGroup E] {N : ℕ} (x : Fin N → E)
    (i₁ i₂ : Fin N) (y : E) : 0 ≤ nnRatio x i₁ i₂ y := by
  rw [nnRatio_def]; positivity

theorem nnRatio_le_one {E : Type*} [NormedAddCommGroup E] {N : ℕ} {x : Fin N → E}
    {i₁ i₂ : Fin N} {y : E} (hy : y ≠ x i₂) (hle : ‖y - x i₁‖ ≤ ‖y - x i₂‖) :
    nnRatio x i₁ i₂ y ≤ 1 := by
  rw [nnRatio_def]
  exact (div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).mpr hle

end MarginalAndMemorization

/-! ### 3. Flow Matching Loss, Conditional-Expectation Marginalization, and Algorithms 1–2 -/

section LossAndAlgorithms

variable {Ω E : Type*}

/-- Mean-squared flow matching regression loss `\mathcal{L}(u, V) = \mathbb{E}[\|u - V\|^2]`. -/
def fmLoss [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) (u V : Ω → E) : ℝ :=
  ∫ ω, ‖u ω - V ω‖ ^ 2 ∂P

theorem fmLoss_def [MeasurableSpace Ω] [NormedAddCommGroup E] (P : Measure Ω) (u V : Ω → E) :
    fmLoss P u V = ∫ ω, ‖u ω - V ω‖ ^ 2 ∂P := by
  rw [fmLoss]

/-- **Lipman et al. (2023) Theorem 2 (L210, L683)**: Pythagorean decomposition of the FM regression
loss with respect to conditional expectation `u_{\mathrm{marg}} = P[V \mid m]`. -/
theorem fmLoss_marginalization_eq {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u V : Ω → E} (hV : MemLp V 2 P)
    (hum : AEStronglyMeasurable[m] u P) (hu : MemLp u 2 P) :
    fmLoss P u V = fmLoss P u (P[V | m]) + fmLoss P (P[V | m]) V := by
  rw [fmLoss_def, fmLoss_def, fmLoss_def]
  have h1 := ProbabilityTheory.integral_norm_sub_sq_eq_add_norm_condExp_sub_sq hm hV hum hu
  have h2 : ∫ ω, ‖V ω - u ω‖ ^ 2 ∂P = ∫ ω, ‖u ω - V ω‖ ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
  have h3 : ∫ ω, ‖P[V | m] ω - u ω‖ ^ 2 ∂P = ∫ ω, ‖u ω - P[V | m] ω‖ ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
  have h4 : ∫ ω, ‖V ω - P[V | m] ω‖ ^ 2 ∂P = ∫ ω, ‖P[V | m] ω - V ω‖ ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
  linarith

/-- Fréchet parameter-derivative equivalence of conditional and marginal FM losses (L210, L683). -/
theorem hasFDerivAt_fmLoss_eq_marginal {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : Θ → Ω → E} {V : Ω → E} (hV : MemLp V 2 P)
    (hum : ∀ θ, AEStronglyMeasurable[m] (u θ) P) (hu : ∀ θ, MemLp (u θ) 2 P)
    {θ₀ : Θ} {g : Θ →L[ℝ] ℝ} :
    HasFDerivAt (fun θ ↦ fmLoss P (u θ) V) g θ₀ ↔
      HasFDerivAt (fun θ ↦ fmLoss P (u θ) (P[V | m])) g θ₀ := by
  have heq : (fun θ ↦ fmLoss P (u θ) V) =
      fun θ ↦ fmLoss P (u θ) (P[V | m]) + fmLoss P (P[V | m]) V := by
    funext θ; exact fmLoss_marginalization_eq hm hV (hum θ) (hu θ)
  rw [heq]
  exact hasFDerivAt_add_const_iff (fmLoss P (P[V | m]) V)

/-- Exact equality of parameter Fréchet derivatives
`\nabla_\theta \mathcal{L}_{\mathrm{CFM}} = \nabla_\theta \mathcal{L}_{\mathrm{FM}}`. -/
theorem fderiv_fmLoss_eq_marginal {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : Θ → Ω → E} {V : Ω → E} (hV : MemLp V 2 P)
    (hum : ∀ θ, AEStronglyMeasurable[m] (u θ) P) (hu : ∀ θ, MemLp (u θ) 2 P)
    (θ₀ : Θ) :
    fderiv ℝ (fun θ ↦ fmLoss P (u θ) V) θ₀ =
      fderiv ℝ (fun θ ↦ fmLoss P (u θ) (P[V | m])) θ₀ := by
  have heq : (fun θ ↦ fmLoss P (u θ) V) =
      fun θ ↦ fmLoss P (u θ) (P[V | m]) + fmLoss P (P[V | m]) V := by
    funext θ; exact fmLoss_marginalization_eq hm hV (hum θ) (hu θ)
  rw [heq]
  exact fderiv_add_const (fmLoss P (P[V | m]) V)

/-- Uniform probability measure on `[0, 1]` obtained by restricting Lebesgue measure to
`Set.Icc 0 1`. -/
def unitTimeMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitTimeMeasure_def : unitTimeMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitTimeMeasure]

instance instIsProbabilityMeasureUnitTimeMeasure : IsProbabilityMeasure unitTimeMeasure where
  measure_univ := by
    rw [unitTimeMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
    simp

/-- Product training measure
`(t, (x_0, x_1)) \sim \mathcal{U}[0,1] \otimes \mathcal{N}(0,\mathbf{I}) \otimes \nu`
used in Flow Matching (`\ref{eq:fm_loss}`) and Algorithms 1–2. -/
def fmTrainingMeasure {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) :
    Measure (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  unitTimeMeasure.prod ((stdGaussian (EuclideanSpace ℝ ι)).prod ν)

theorem fmTrainingMeasure_def {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) :
    fmTrainingMeasure ν = unitTimeMeasure.prod ((stdGaussian (EuclideanSpace ℝ ι)).prod ν) := by
  rw [fmTrainingMeasure]

instance instIsProbabilityMeasureFmTrainingMeasure {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (fmTrainingMeasure ν) := by
  rw [fmTrainingMeasure_def]
  infer_instance

/-- Single-sample quadratic loss of Algorithm 1 (standard FM, L769). -/
def fmLossSample {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → ℝ → E) (σmin t : ℝ) (x₀ x₁ : E) : ℝ :=
  ‖v (stdAffineFlow σmin t x₁ x₀) t - stdCondVel σmin x₁ x₀‖ ^ 2

theorem fmLossSample_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → ℝ → E) (σmin t : ℝ) (x₀ x₁ : E) :
    fmLossSample v σmin t x₀ x₁ =
      ‖v (stdAffineFlow σmin t x₁ x₀) t - stdCondVel σmin x₁ x₀‖ ^ 2 := by
  rw [fmLossSample]

/-- Single-sample quadratic loss of Algorithm 2 (CDC-FM, L793). -/
def cdcLossSample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) : ℝ :=
  ‖v (cdcAffineFlow (Γ x₁) t x₁ x₀) t - cdcCondVel (Γ x₁) x₁ x₀‖ ^ 2

theorem cdcLossSample_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    cdcLossSample v Γ t x₀ x₁ =
      ‖v (cdcAffineFlow (Γ x₁) t x₁ x₀) t - cdcCondVel (Γ x₁) x₁ x₀‖ ^ 2 := by
  rw [cdcLossSample]

/-- Expected Algorithm 1 FM objective over
`(t, X_0, X_1) \sim \mathcal{U}[0,1] \otimes \mathcal{N}(0,\mathbf{I}) \otimes \nu`. -/
def fmCondObjective {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) (σmin : ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) : ℝ :=
  fmLoss (fmTrainingMeasure ν)
    (fun q ↦ v (stdAffineFlow σmin q.1 q.2.2 q.2.1) q.1)
    (fun q ↦ stdCondVel σmin q.2.2 q.2.1)

theorem fmCondObjective_def {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) (σmin : ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) :
    fmCondObjective ν σmin v =
      ∫ q, fmLossSample v σmin q.1 q.2.1 q.2.2 ∂(fmTrainingMeasure ν) := by
  rw [fmCondObjective, fmLoss_def]
  simp_rw [fmLossSample_def]

/-- Expected Algorithm 2 CDC-FM objective over
`(t, X_0, X_1) \sim \mathcal{U}[0,1] \otimes \mathcal{N}(0,\mathbf{I}) \otimes \nu`. -/
def cdcCondObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (EuclideanSpace ℝ ι)) (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) : ℝ :=
  fmLoss (fmTrainingMeasure ν)
    (fun q ↦ v (cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1) q.1)
    (fun q ↦ cdcCondVel (Γ q.2.2) q.2.2 q.2.1)

theorem cdcCondObjective_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (EuclideanSpace ℝ ι)) (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) :
    cdcCondObjective ν Γ v =
      ∫ q, cdcLossSample v Γ q.1 q.2.1 q.2.2 ∂(fmTrainingMeasure ν) := by
  rw [cdcCondObjective, fmLoss_def]
  simp_rw [cdcLossSample_def]

/-- Algorithm 2 specializes to Algorithm 1 when `\widehat{\mathbf{\Gamma}}(x_1) \equiv 0` and
`\sigma_{\min} = 0`. -/
theorem cdcLossSample_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    cdcLossSample v (fun _ ↦ (0 : Matrix ι ι ℝ)) t x₀ x₁ = fmLossSample v 0 t x₀ x₁ := by
  rw [cdcLossSample_def, fmLossSample_def, cdcAffineFlow_zero_matrix]
  have hv : cdcCondVel (0 : Matrix ι ι ℝ) x₁ x₀ = stdCondVel 0 x₁ x₀ := by
    rw [cdcCondVel_def, stdCondVel_def, CFC.sqrt_zero, sub_zero, sub_zero,
      toEuclideanLin_one, LinearMap.id_coe, id_eq, one_smul]
  rw [hv]

/-- Observation map `(t, x_0, x_1) \mapsto (t, \psi_t(x_0 \mid x_1))` for standard FM. -/
def fmObs {E : Type*} [AddCommGroup E] [Module ℝ E] (σmin : ℝ) (q : ℝ × E × E) : ℝ × E :=
  (q.1, stdAffineFlow σmin q.1 q.2.2 q.2.1)

theorem fmObs_def {E : Type*} [AddCommGroup E] [Module ℝ E] (σmin : ℝ) (q : ℝ × E × E) :
    fmObs σmin q = (q.1, stdAffineFlow σmin q.1 q.2.2 q.2.1) := by
  rw [fmObs]

private lemma continuous_fmObs {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E] (σmin : ℝ) :
    Continuous (fmObs σmin : ℝ × E × E → ℝ × E) := by
  have heq : (fmObs σmin : ℝ × E × E → ℝ × E) =
      fun q ↦ (q.1, q.1 • q.2.2 + ((1 - q.1) + q.1 * σmin) • q.2.1) := by
    funext q; simp only [fmObs_def, stdAffineFlow_apply, stdFlowScale_def]
  rw [heq]
  exact continuous_fst.prodMk
    ((continuous_fst.smul (continuous_snd.comp continuous_snd)).add
      ((((continuous_const.sub continuous_fst).add
        (continuous_fst.mul continuous_const)).smul
        (continuous_fst.comp continuous_snd))))

/-- Sub-`\sigma`-algebra generated by `(t, \psi_t(X_0 \mid X_1))` for standard FM. -/
@[instance_reducible]
def fmObsSigma (σmin : ℝ) (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] :
    MeasurableSpace (ℝ × E × E) :=
  MeasurableSpace.comap (fmObs σmin) inferInstance

theorem fmObsSigma_def (σmin : ℝ) (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] :
    fmObsSigma σmin E = MeasurableSpace.comap (fmObs σmin : ℝ × E × E → ℝ × E) inferInstance := by
  rw [fmObsSigma]

theorem fmObsSigma_le (σmin : ℝ) (E : Type*) [TopologicalSpace E] [AddCommGroup E]
    [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    fmObsSigma σmin E ≤ (inferInstance : MeasurableSpace (ℝ × E × E)) :=
  (continuous_fmObs σmin).measurable.comap_le

/-- Observation map `(t, x_0, x_1) \mapsto (t, \psi_t^\Gamma(x_0 \mid x_1))` for CDC-FM. -/
def cdcObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ × EuclideanSpace ℝ ι :=
  (q.1, cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1)

theorem cdcObs_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    cdcObs Γ q = (q.1, cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1) := by
  rw [cdcObs]

private lemma measurable_cdcObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ) :
    Measurable (cdcObs Γ) := by
  have hx0 : Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hx1 : Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  have hsqrtm : Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      CFC.sqrt (Γ q.2.2)) :=
    Matrix.measurable_cfc_sqrt.comp (hΓm.comp hx1)
  have hlin : Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (CFC.sqrt (Γ q.2.2)).toEuclideanLin q.2.1) := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          (CFC.sqrt (Γ q.2.2)).toEuclideanLin q.2.1) =
        WithLp.toLp 2 ∘ fun q i ↦ ∑ j : ι, CFC.sqrt (Γ q.2.2) i j * q.2.1 j := by
      funext q; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
    refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hsqrtm).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hx0)
  have heq : cdcObs Γ = fun q ↦
      (q.1, q.1 • q.2.2 + ((1 - q.1) • q.2.1 +
        q.1 • (CFC.sqrt (Γ q.2.2)).toEuclideanLin q.2.1)) := by
    funext q
    simp only [cdcObs_def, cdcAffineFlow_apply, cdcSqrtFactor_def, map_add, map_smul,
      toEuclideanLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
  rw [heq]
  exact measurable_fst.prodMk
    ((measurable_fst.smul hx1).add
      (((measurable_const.sub measurable_fst).smul hx0).add (measurable_fst.smul hlin)))

/-- Sub-`\sigma`-algebra generated by `(t, \psi_t^\Gamma(X_0 \mid X_1))` for CDC-FM. -/
@[instance_reducible]
def cdcObsSigma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    MeasurableSpace (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  MeasurableSpace.comap (cdcObs Γ) inferInstance

theorem cdcObsSigma_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    cdcObsSigma Γ = MeasurableSpace.comap (cdcObs Γ) inferInstance := by
  rw [cdcObsSigma]

theorem cdcObsSigma_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ) :
    cdcObsSigma Γ ≤
      (inferInstance : MeasurableSpace (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
  (measurable_cdcObs hΓm).comap_le

/-- **First equality in `(\ref{eq:fm_loss})` (L206)**: when `\sigma_t \neq 0` on `[0, 1]`
(in particular for any `\sigma_{\min} > 0`), `fmCondObjective` over `(t, X_0, X_1)` equals the
conditional regression integral against `stdCondPath \sigma_{\min} t x_1` with Eulerian target
`stdEulerianVel`. -/
theorem fmCondObjective_eq_integral_stdCondPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν] {σmin : ℝ}
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, stdFlowScale σmin t ≠ 0)
    {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (hv_int : Integrable (fun q ↦ fmLossSample v σmin q.1 q.2.1 q.2.2)
      (fmTrainingMeasure ν)) :
    fmCondObjective ν σmin v =
      ∫ t, (∫ x₁, (∫ x, ‖v x t - stdEulerianVel σmin t x₁ x‖ ^ 2
        ∂(stdCondPath σmin t x₁)) ∂ν) ∂unitTimeMeasure := by
  rw [fmCondObjective_def]
  rw [fmTrainingMeasure_def] at hv_int ⊢
  rw [integral_prod _ hv_int]
  have hprod_ae : ∀ᵐ t ∂unitTimeMeasure,
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        fmLossSample v σmin t p.1 p.2)
        ((stdGaussian (EuclideanSpace ℝ ι)).prod ν) :=
    hv_int.prod_right_ae
  have ht_mem : ∀ᵐ t ∂unitTimeMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitTimeMeasure_def]
    exact ae_restrict_mem measurableSet_Icc
  refine integral_congr_ae (hprod_ae.mp (ht_mem.mono fun t ht ht_int ↦ ?_))
  dsimp only
  have ht_swap : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fmLossSample v σmin t p.2 p.1) (ν.prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    ht_int.swap
  rw [integral_prod_symm _ ht_int]
  refine integral_congr_ae (ht_swap.prod_right_ae.mono fun x₁ _ ↦ ?_)
  dsimp only
  have hfn : (fun x₀ : EuclideanSpace ℝ ι ↦ fmLossSample v σmin t x₀ x₁) =
      fun x₀ ↦ (fun x ↦ ‖v x t - stdEulerianVel σmin t x₁ x‖ ^ 2)
        (stdAffineFlow σmin t x₁ x₀) := by
    funext x₀
    rw [fmLossSample_def, ← stdEulerianVel_comp_stdAffineFlow (hσ t ht)]
  rw [hfn, ← map_stdAffineFlow_stdGaussian σmin t x₁]
  have hm_flow : Measurable (stdAffineFlow σmin t x₁) := by
    have heq : stdAffineFlow σmin t x₁ = fun x ↦ t • x₁ + stdFlowScale σmin t • x := by
      funext x; exact stdAffineFlow_apply σmin t x₁ x
    rw [heq]; fun_prop
  have hm_eul : Measurable (fun x : EuclideanSpace ℝ ι ↦ stdEulerianVel σmin t x₁ x) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ stdEulerianVel σmin t x₁ x) =
        fun x ↦ x₁ - ((1 - σmin) * (stdFlowScale σmin t)⁻¹) • (x - t • x₁) := by
      funext x
      rw [stdEulerianVel_def, stdCondVel_def, smul_smul]
    rw [heq]; fun_prop
  have hm_int : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ‖v x t - stdEulerianVel σmin t x₁ x‖ ^ 2) :=
    (((hv_meas.comp (measurable_const.prodMk measurable_id)).sub hm_eul).norm).pow_const 2
  exact (integral_map hm_flow.aemeasurable hm_int.aestronglyMeasurable).symm

/-- The standard FM target velocity `(t, x_0, x_1) \mapsto stdCondVel \sigma_{\min} x_1 x_0` lies
in `L^2(fmTrainingMeasure \nu)` whenever `\nu` has finite second moments. -/
theorem memLp_two_stdCondVel {ι : Type*} [Fintype ι]
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (σmin : ℝ) :
    MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      stdCondVel σmin q.2.2 q.2.1) 2 (fmTrainingMeasure ν) := by
  have hmp1 : MeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.1)
      (fmTrainingMeasure ν) (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [fmTrainingMeasure_def]
    exact measurePreserving_fst.comp measurePreserving_snd
  have hmp2 : MeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2)
      (fmTrainingMeasure ν) ν := by
    rw [fmTrainingMeasure_def]
    exact measurePreserving_snd.comp measurePreserving_snd
  have h1 : MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.1)
      2 (fmTrainingMeasure ν) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).comp_measurePreserving hmp1
  have h2 : MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2)
      2 (fmTrainingMeasure ν) :=
    hν.comp_measurePreserving hmp2
  have heq : (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      stdCondVel σmin q.2.2 q.2.1) = fun q ↦ q.2.2 - (1 - σmin) • q.2.1 := by
    funext q; exact stdCondVel_def σmin q.2.2 q.2.1
  rw [heq]
  exact h2.sub (h1.const_smul (1 - σmin))

private lemma aestronglyMeasurable_fmObs_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {v : E → ℝ → E} (hv : Measurable (fun p : ℝ × E ↦ v p.2 p.1))
    (σmin : ℝ) (P : Measure (ℝ × E × E)) :
    AEStronglyMeasurable[fmObsSigma σmin E]
      (fun q : ℝ × E × E ↦ v (stdAffineFlow σmin q.1 q.2.2 q.2.1) q.1) P := by
  have hobs : Measurable[fmObsSigma σmin E, inferInstance] (fmObs σmin : ℝ × E × E → ℝ × E) := by
    rw [fmObsSigma_def]
    exact measurable_iff_comap_le.mpr le_rfl
  have heq : (fun q : ℝ × E × E ↦ v (stdAffineFlow σmin q.1 q.2.2 q.2.1) q.1) =
      (fun p : ℝ × E ↦ v p.2 p.1) ∘ fmObs σmin := by
    funext q; rfl
  rw [heq]
  exact (hv.stronglyMeasurable.comp_measurable hobs).aestronglyMeasurable

private lemma aestronglyMeasurable_cdcObs_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (P : Measure (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    AEStronglyMeasurable[cdcObsSigma Γ]
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        v (cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1) q.1) P := by
  have hobs : Measurable[cdcObsSigma Γ, inferInstance] (cdcObs Γ) := by
    rw [cdcObsSigma_def]
    exact measurable_iff_comap_le.mpr le_rfl
  have heq : (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        v (cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1) q.1) =
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1) ∘ cdcObs Γ := by
    funext q; rfl
  rw [heq]
  exact (hv.stronglyMeasurable.comp_measurable hobs).aestronglyMeasurable

/-- **Lipman et al. (2023) Theorem 2 for Algorithm 1 (`fmCondObjective`)**: the parameter
Fréchet gradient of `fmCondObjective` equals the Fréchet gradient of the marginalized loss over
`(t, \psi_t(X_0 \mid X_1))`. -/
theorem fderiv_fmCondObjective_eq_marginal {Θ ι : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (σmin : ℝ)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u θ (stdAffineFlow σmin q.1 q.2.2 q.2.1) q.1) 2 (fmTrainingMeasure ν))
    (θ₀ : Θ) :
    fderiv ℝ (fun θ ↦ fmCondObjective ν σmin (u θ)) θ₀ =
      fderiv ℝ (fun θ ↦ fmLoss (fmTrainingMeasure ν)
        (fun q ↦ u θ (stdAffineFlow σmin q.1 q.2.2 q.2.1) q.1)
        ((fmTrainingMeasure ν)[fun q ↦ stdCondVel σmin q.2.2 q.2.1 |
          fmObsSigma σmin (EuclideanSpace ℝ ι)])) θ₀ := by
  simp_rw [fmCondObjective]
  exact fderiv_fmLoss_eq_marginal (fmObsSigma_le σmin (EuclideanSpace ℝ ι))
    (memLp_two_stdCondVel hν σmin)
    (fun θ ↦ aestronglyMeasurable_fmObs_comp (hu_meas θ) σmin (fmTrainingMeasure ν)) hu_mem θ₀

/-- **Lipman et al. (2023) Theorem 2 for Algorithm 2 (`cdcCondObjective`)**: the parameter
Fréchet gradient of `cdcCondObjective` equals the Fréchet gradient of the marginalized loss over
`(t, \psi_t^\Gamma(X_0 \mid X_1))`. -/
theorem fderiv_cdcCondObjective_eq_marginal {Θ ι : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] [DecidableEq ι]
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u θ (cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1) q.1) 2 (fmTrainingMeasure ν))
    (hV_mem : MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cdcCondVel (Γ q.2.2) q.2.2 q.2.1) 2 (fmTrainingMeasure ν))
    (θ₀ : Θ) :
    fderiv ℝ (fun θ ↦ cdcCondObjective ν Γ (u θ)) θ₀ =
      fderiv ℝ (fun θ ↦ fmLoss (fmTrainingMeasure ν)
        (fun q ↦ u θ (cdcAffineFlow (Γ q.2.2) q.1 q.2.2 q.2.1) q.1)
        ((fmTrainingMeasure ν)[fun q ↦ cdcCondVel (Γ q.2.2) q.2.2 q.2.1 |
          cdcObsSigma Γ])) θ₀ := by
  simp_rw [cdcCondObjective]
  exact fderiv_fmLoss_eq_marginal (cdcObsSigma_le hΓm) hV_mem
    (fun θ ↦ aestronglyMeasurable_cdcObs_comp (hu_meas θ) Γ (fmTrainingMeasure ν)) hu_mem θ₀

end LossAndAlgorithms

end Papers.arxiv_2510_05930

end
