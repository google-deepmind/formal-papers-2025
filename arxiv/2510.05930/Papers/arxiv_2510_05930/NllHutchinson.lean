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

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Negative Log-Likelihood Computation and Hutchinson Trace Estimation

This module formalizes Appendix H (`\label{sec:nll_appendix}`, L1337–1358) of
`arXiv:2510.05930v1`, covering exact log-density evaluation along continuous normalizing flows and
stochastic divergence estimation:

1. **Jacobian matrix and divergence**: `vecJacobianMatrix`, `vecDivergence`, and the canonical
   orthonormal-basis equivalence `Matrix.toEuclideanCLM (𝕜 := ℝ) (vecJacobianMatrix v x) =
   fderiv ℝ v x`.
2. **Liouville variational determinant formula**: along any matrix variational ODE
   `d/dt D\psi_t = (\partial u_t / \partial x)(\psi_t(x_0)) D\psi_t` with `D\psi_0 = \mathbf{I}`,
   `\det(D\psi_t) = \exp(\int_0^t \mathrm{tr}(Du_s)\,ds)` and `\log |\det D\psi_t|` equals the
   integrated divergence.
3. **Instantaneous change of variables (Chen et al., 2019, L1344)**: spatial change of variables for
   pushforward densities (`density_pushforward_eq`, `ae_log_density_change_of_variables`,
   `log_density_change_of_variables`) and the flow identity
   `\log p_1(x) = \log p_0(\psi_1^{-1}(x)) - \int_0^1 \nabla \cdot u_t(\psi_t(\psi_1^{-1}(x)))\,dt`
   (`instantaneous_change_of_variables`), accompanied by a concrete non-trivial anisotropic linear
   flow witness on `EuclideanSpace ℝ (Fin 2)` starting from the standard Gaussian.
4. **Hutchinson trace estimator (Hutchinson, 1989, L1353)**: unbiased estimation of `\nabla \cdot v`
   via `stdGaussian` quadratic expectations (`integral_inner_fderiv_stdGaussian_eq_vecDivergence`)
   and via `ProbabilityTheory.hutchinsonEst` (`integral_hutchinsonEst_vecJacobian_eq_vecDivergence`)
   under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_05930.vecJacobianMatrix`, `vecDivergence`,
  `toEuclideanCLM_vecJacobianMatrix_eq_fderiv`, `det_vecJacobianMatrix_eq_det_fderiv`.
- `Papers.arxiv_2510_05930.det_flowJacobian_eq_exp_integral_trace`,
  `det_flowJacobian_pos`, `log_abs_det_flowJacobian_eq_integral_trace`.
- `Papers.arxiv_2510_05930.density_pushforward_eq`,
  `ae_log_density_change_of_variables`, `log_density_change_of_variables`,
  `instantaneous_change_of_variables`,
  `exists_nontrivial_instantaneous_change_of_variables_witness`.
- `Papers.arxiv_2510_05930.integral_inner_vecJacobian_stdGaussian_eq_vecDivergence`,
  `integral_inner_fderiv_stdGaussian_eq_vecDivergence`,
  `hutchinsonEst_vecJacobian_eq_inner_fderiv`,
  `integral_hutchinsonEst_vecJacobian_eq_vecDivergence`.

## Source correspondence

- Appendix H (`\label{sec:nll_appendix}`, L1344): `det_flowJacobian_eq_exp_integral_trace`,
  `log_abs_det_flowJacobian_eq_integral_trace`, `density_pushforward_eq`,
  `log_density_change_of_variables`, `instantaneous_change_of_variables`.
- Appendix H (`\label{sec:nll_appendix}`, L1353):
  `integral_inner_fderiv_stdGaussian_eq_vecDivergence`,
  `hutchinsonEst_vecJacobian_eq_inner_fderiv`,
  `integral_hutchinsonEst_vecJacobian_eq_vecDivergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2510_05930

/-! ### 1. Spatial Jacobian Matrix and Divergence -/

section JacobianAndDivergence

variable {ι : Type*}

/-- Spatial Jacobian matrix `\partial v / \partial x` of a map
`v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` at `x` in the standard orthonormal basis. -/
def vecJacobianMatrix [DecidableEq ι] (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ v x (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `vecJacobianMatrix`. -/
theorem vecJacobianMatrix_def [DecidableEq ι] (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    vecJacobianMatrix v x = Matrix.of fun i j ↦ fderiv ℝ v x (EuclideanSpace.single j 1) i := by
  rw [vecJacobianMatrix]

/-- Entrywise evaluation of `vecJacobianMatrix`. -/
@[simp]
theorem vecJacobianMatrix_apply [DecidableEq ι] (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i j : ι) :
    vecJacobianMatrix v x i j = fderiv ℝ v x (EuclideanSpace.single j 1) i := by
  rw [vecJacobianMatrix_def, Matrix.of_apply]

/-- Spatial divergence `\nabla \cdot v(x) = \mathrm{tr}(\partial v / \partial x)` at `x`. -/
def vecDivergence [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (vecJacobianMatrix v x).trace

/-- Definitional unfolding of `vecDivergence`. -/
theorem vecDivergence_def [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    vecDivergence v x = (vecJacobianMatrix v x).trace := by
  rw [vecDivergence]

/-- Divergence expressed as the coordinate sum of directional partial derivatives. -/
theorem vecDivergence_eq_sum [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    vecDivergence v x = ∑ i, fderiv ℝ v x (EuclideanSpace.single i 1) i := by
  simp [vecDivergence_def, Matrix.trace, Matrix.diag]

/-- Matrix representation of `fderiv ℝ v x` in `EuclideanSpace.basisFun ι ℝ` equals
`vecJacobianMatrix v x`. -/
theorem vecJacobianMatrix_eq_toMatrixOrthonormal [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    vecJacobianMatrix v x =
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℝ)
        (fderiv ℝ v x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
  ext i j
  rw [vecJacobianMatrix_apply, LinearMap.toMatrixOrthonormal_apply_apply,
    ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]

/-- Canonical identification `Matrix.toEuclideanCLM (𝕜 := ℝ) (vecJacobianMatrix v x) =
fderiv ℝ v x`. -/
theorem toEuclideanCLM_vecJacobianMatrix_eq_fderiv [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (vecJacobianMatrix v x) = fderiv ℝ v x := by
  apply ContinuousLinearMap.ext
  intro y
  apply PiLp.ext
  intro i
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hy : y = ∑ j : ι, y j • EuclideanSpace.single j (1 : ℝ) := by
    have hrepr := (EuclideanSpace.basisFun ι ℝ).sum_repr y
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hrepr.symm
  conv_rhs => rw [hy, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, vecJacobianMatrix_apply, mul_comm]

/-- Given `HasFDerivAt v L x`, `Matrix.toEuclideanCLM (𝕜 := ℝ) (vecJacobianMatrix v x) = L`. -/
theorem toEuclideanCLM_vecJacobianMatrix_eq_of_hasFDerivAt [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hv : HasFDerivAt v L x) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (vecJacobianMatrix v x) = L := by
  rw [toEuclideanCLM_vecJacobianMatrix_eq_fderiv, hv.fderiv]

/-- Determinant compatibility `(vecJacobianMatrix v x).det = (fderiv ℝ v x).det`. -/
theorem det_vecJacobianMatrix_eq_det_fderiv [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (vecJacobianMatrix v x).det = (fderiv ℝ v x).det := by
  rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ), toEuclideanCLM_vecJacobianMatrix_eq_fderiv]

/-- Determinant compatibility for an explicit Fréchet derivative `HasFDerivAt v L x`. -/
theorem det_vecJacobianMatrix_eq_of_hasFDerivAt [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hv : HasFDerivAt v L x) :
    (vecJacobianMatrix v x).det = L.det := by
  rw [det_vecJacobianMatrix_eq_det_fderiv, hv.fderiv]

/-- The Jacobian matrix of a linear vector field `x ↦ A.toEuclideanLin x` is `A`. -/
@[simp]
theorem vecJacobianMatrix_toEuclideanLin [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    vecJacobianMatrix (fun y ↦ A.toEuclideanLin y) x = A := by
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
  have hfn : (fun y ↦ A.toEuclideanLin y) =
      fun y ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y := by
    funext y; simp [Matrix.toEuclideanCLM_apply]
  rw [hfn]
  exact toEuclideanCLM_vecJacobianMatrix_eq_of_hasFDerivAt
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).hasFDerivAt

/-- The Jacobian matrix of a linear vector field `x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x` is
`A`. -/
theorem vecJacobianMatrix_toEuclideanCLM [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    vecJacobianMatrix (fun y ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y) x = A := by
  simp

/-- The divergence of a linear vector field `x ↦ A.toEuclideanLin x` is `A.trace`. -/
@[simp]
theorem vecDivergence_toEuclideanLin [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    vecDivergence (fun y ↦ A.toEuclideanLin y) x = A.trace := by
  rw [vecDivergence_def, vecJacobianMatrix_toEuclideanLin]

/-- The divergence of a linear vector field `x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x` is
`A.trace`. -/
theorem vecDivergence_toEuclideanCLM [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    vecDivergence (fun y ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y) x = A.trace := by
  rw [vecDivergence_def, vecJacobianMatrix_toEuclideanCLM]

end JacobianAndDivergence

/-! ### 2. Liouville Log-Determinant Formula Along Variational ODE -/

section LiouvilleVariationalODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Liouville determinant formula along a variational ODE**: if `D\psi 0 = \mathbf{I}` and
`D\psi` solves `d/ds D\psi_s = Du_s D\psi_s` on an order-connected set `J` with `0 ∈ J`, then
`\det(D\psi_t) = \exp(\int_0^t \mathrm{tr}(Du_s)\,ds)`. -/
theorem det_flowJacobian_eq_exp_integral_trace {J : Set ℝ} (hJ : J.OrdConnected)
    {Du Dψ : ℝ → Matrix ι ι ℝ} (hDu : ContinuousOn Du J)
    (hDψ : ∀ s ∈ J, HasDerivWithinAt Dψ (Du s * Dψ s) J s)
    (h0 : (0 : ℝ) ∈ J) (hDψ0 : Dψ 0 = 1) {t : ℝ} (ht : t ∈ J) :
    (Dψ t).det = Real.exp (∫ s in (0 : ℝ)..t, (Du s).trace) := by
  have h := Matrix.det_eq_exp_integral_trace_mul hJ hDu hDψ h0 ht
  simpa only [hDψ0, Matrix.det_one, mul_one] using h

/-- Strict positivity of the flow Jacobian determinant along a variational ODE with
`D\psi 0 = \mathbf{I}`. -/
theorem det_flowJacobian_pos {J : Set ℝ} (hJ : J.OrdConnected)
    {Du Dψ : ℝ → Matrix ι ι ℝ} (hDu : ContinuousOn Du J)
    (hDψ : ∀ s ∈ J, HasDerivWithinAt Dψ (Du s * Dψ s) J s)
    (h0 : (0 : ℝ) ∈ J) (hDψ0 : Dψ 0 = 1) {t : ℝ} (ht : t ∈ J) :
    0 < (Dψ t).det := by
  rw [det_flowJacobian_eq_exp_integral_trace hJ hDu hDψ h0 hDψ0 ht]
  exact Real.exp_pos _

/-- **Liouville log-determinant formula**: along a variational ODE `d/ds D\psi_s = Du_s D\psi_s`
with `D\psi_0 = \mathbf{I}`, `\log |\det(D\psi_t)| = \int_0^t \mathrm{tr}(Du_s)\,ds`. -/
theorem log_abs_det_flowJacobian_eq_integral_trace {J : Set ℝ} (hJ : J.OrdConnected)
    {Du Dψ : ℝ → Matrix ι ι ℝ} (hDu : ContinuousOn Du J)
    (hDψ : ∀ s ∈ J, HasDerivWithinAt Dψ (Du s * Dψ s) J s)
    (h0 : (0 : ℝ) ∈ J) (hDψ0 : Dψ 0 = 1) {t : ℝ} (ht : t ∈ J) :
    Real.log |(Dψ t).det| = ∫ s in (0 : ℝ)..t, (Du s).trace := by
  have hpos := det_flowJacobian_pos hJ hDu hDψ h0 hDψ0 ht
  rw [abs_of_pos hpos, det_flowJacobian_eq_exp_integral_trace hJ hDu hDψ h0 hDψ0 ht, Real.log_exp]

end LiouvilleVariationalODE

/-! ### 3. Spatial and Instantaneous Change of Variables (L1344) -/

section ChangeOfVariables

variable {ι : Type*} [Fintype ι]

/-- **Pushforward density under a differentiable bijection with nonvanishing Jacobian**:
pushing forward `volume.withDensity (ENNReal.ofReal ∘ \rho_0)` by `\Phi` yields
`volume.withDensity` of `y \mapsto \rho_0(\Phi^{-1}(y)) / |\det(\Phi'(\Phi^{-1}(y)))|`. -/
theorem density_pushforward_eq (Φ : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι)
    {Φ' : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hΦ' : ∀ x, HasFDerivAt Φ (Φ' x) x) (hdet : ∀ x, (Φ' x).det ≠ 0)
    (ρ₀ : EuclideanSpace ℝ ι → ℝ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map Φ =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (ρ₀ (Φ.symm y) / |(Φ' (Φ.symm y)).det|)) := by
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ' x).continuousAt
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, withDensity_apply _ (hs.preimage hΦ_meas),
    withDensity_apply _ hs]
  conv_rhs => rw [← Φ.image_preimage s]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.preimage hΦ_meas)
    (fun x _ ↦ (hΦ' x).hasFDerivWithinAt) Φ.injective.injOn]
  refine setLIntegral_congr_fun (hs.preimage hΦ_meas) fun x _ ↦ ?_
  simp only [Equiv.symm_apply_apply, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_div_cancel₀ _ (abs_ne_zero.mpr (hdet x))]

/-- **Almost-everywhere logarithmic change of variables** for pushforward measures with positive
densities under an everywhere differentiable bijection with nonvanishing Jacobian determinant. -/
theorem ae_log_density_change_of_variables (Φ : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι)
    {Φ' : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hΦ' : ∀ x, HasFDerivAt Φ (Φ' x) x) (hdet : ∀ x, (Φ' x).det ≠ 0)
    {ρ₀ ρ₁ : EuclideanSpace ℝ ι → ℝ}
    (hρ₀_meas : AEMeasurable ρ₀ volume) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₁_meas : Measurable ρ₁) (hρ₁_pos : ∀ y, 0 < ρ₁ y)
    (hpush : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map Φ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y))) :
    ∀ᵐ x ∂volume, Real.log (ρ₁ (Φ x)) = Real.log (ρ₀ x) - Real.log |(Φ' x).det| := by
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ' x).continuousAt
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hwd : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (|(Φ' x).det| * ρ₁ (Φ x))) := by
    ext s hs
    have himg_meas : MeasurableSet (Φ '' s) :=
      measurable_image_of_fderivWithin hs (fun x _ ↦ (hΦ' x).hasFDerivWithinAt) Φ.injective.injOn
    have hpre : Φ ⁻¹' (Φ '' s) = s := Φ.injective.preimage_image s
    have h1 := congrArg (fun μ ↦ μ (Φ '' s)) hpush
    rw [Measure.map_apply hΦ_meas himg_meas, hpre, withDensity_apply _ hs,
      withDensity_apply _ himg_meas,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
        (fun x _ ↦ (hΦ' x).hasFDerivWithinAt) Φ.injective.injOn] at h1
    rw [withDensity_apply _ hs, withDensity_apply _ hs, h1]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hm₀ : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ₀ x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hρ₀_meas
  have hm₁ : AEMeasurable (fun x ↦ ENNReal.ofReal (|(Φ' x).det| * ρ₁ (Φ x))) volume := by
    have hdet_m : AEMeasurable (fun x ↦ ENNReal.ofReal |(Φ' x).det|) volume := by
      simpa only [Measure.restrict_univ] using
        aemeasurable_ofReal_abs_det_fderivWithin (μ := volume) MeasurableSet.univ
          fun x _ ↦ (hΦ' x).hasFDerivWithinAt
    have hρ₁_m : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ₁ (Φ x))) volume :=
      (ENNReal.measurable_ofReal.comp (hρ₁_meas.comp hΦ_meas)).aemeasurable
    have heq : (fun x ↦ ENNReal.ofReal (|(Φ' x).det| * ρ₁ (Φ x))) =
        fun x ↦ ENNReal.ofReal |(Φ' x).det| * ENNReal.ofReal (ρ₁ (Φ x)) := by
      funext x; exact ENNReal.ofReal_mul (abs_nonneg _)
    rw [heq]
    exact hdet_m.mul hρ₁_m
  have hae : (fun x ↦ ENNReal.ofReal (ρ₀ x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (|(Φ' x).det| * ρ₁ (Φ x)) :=
    (withDensity_eq_iff_of_sigmaFinite hm₀ hm₁).mp hwd
  filter_upwards [hae] with x hx
  have hmul : |(Φ' x).det| * ρ₁ (Φ x) = ρ₀ x := by
    have h := (ENNReal.ofReal_eq_ofReal_iff (hρ₀_pos x).le
      (mul_nonneg (abs_nonneg _) (hρ₁_pos (Φ x)).le)).mp hx
    exact h.symm
  have hρ₁_eq : ρ₁ (Φ x) = ρ₀ x / |(Φ' x).det| :=
    eq_div_of_mul_eq (abs_ne_zero.mpr (hdet x)) (by linarith)
  rw [hρ₁_eq, Real.log_div (hρ₀_pos x).ne' (abs_ne_zero.mpr (hdet x))]

/-- **Pointwise logarithmic change of variables** under `C¹`-regularity (continuous Jacobian
determinant) and positive continuous densities. -/
theorem log_density_change_of_variables_of_continuous_abs_det
    (Φ : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι)
    {Φ' : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hΦ' : ∀ x, HasFDerivAt Φ (Φ' x) x)
    (hdet_cont : Continuous (fun x ↦ |(Φ' x).det|))
    (hdet : ∀ x, (Φ' x).det ≠ 0)
    {ρ₀ ρ₁ : EuclideanSpace ℝ ι → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₁_cont : Continuous ρ₁) (hρ₁_pos : ∀ y, 0 < ρ₁ y)
    (hpush : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map Φ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)))
    (y : EuclideanSpace ℝ ι) :
    Real.log (ρ₁ y) = Real.log (ρ₀ (Φ.symm y)) - Real.log |(Φ' (Φ.symm y)).det| := by
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ' x).continuousAt
  have hae := ae_log_density_change_of_variables Φ hΦ' hdet hρ₀_cont.measurable.aemeasurable
    hρ₀_pos hρ₁_cont.measurable hρ₁_pos hpush
  have hc_lhs : Continuous (fun x ↦ Real.log (ρ₁ (Φ x))) :=
    (hρ₁_cont.comp hΦ_cont).log fun x ↦ (hρ₁_pos (Φ x)).ne'
  have hc_rhs : Continuous (fun x ↦ Real.log (ρ₀ x) - Real.log |(Φ' x).det|) :=
    (hρ₀_cont.log fun x ↦ (hρ₀_pos x).ne').sub
      (hdet_cont.log fun x ↦ abs_ne_zero.mpr (hdet x))
  have hall : (fun x ↦ Real.log (ρ₁ (Φ x))) =
      fun x ↦ Real.log (ρ₀ x) - Real.log |(Φ' x).det| :=
    (Continuous.ae_eq_iff_eq (μ := volume) hc_lhs hc_rhs).mp hae
  have hx := congrFun hall (Φ.symm y)
  simpa only [Equiv.apply_symm_apply] using hx

/-- **Pointwise logarithmic change of variables** for a `C¹` diffeomorphism
`\Phi : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι` (`Continuous \Phi'` and `(\Phi' x).det ≠ 0`). -/
theorem log_density_change_of_variables (Φ : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι)
    {Φ' : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hΦ' : ∀ x, HasFDerivAt Φ (Φ' x) x) (hΦ'_cont : Continuous Φ')
    (hdet : ∀ x, (Φ' x).det ≠ 0)
    {ρ₀ ρ₁ : EuclideanSpace ℝ ι → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₁_cont : Continuous ρ₁) (hρ₁_pos : ∀ y, 0 < ρ₁ y)
    (hpush : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map Φ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)))
    (y : EuclideanSpace ℝ ι) :
    Real.log (ρ₁ y) = Real.log (ρ₀ (Φ.symm y)) - Real.log |(Φ' (Φ.symm y)).det| :=
  log_density_change_of_variables_of_continuous_abs_det Φ hΦ'
    (continuous_abs.comp (ContinuousLinearMap.continuous_det.comp hΦ'_cont))
    hdet hρ₀_cont hρ₀_pos hρ₁_cont hρ₁_pos hpush y

/-- **Instantaneous change of variables formula (Chen et al., 2019; Appendix H, L1344)**:
along a `C¹` flow `\psi_t` with spatial Jacobian `D\psi` solving the variational ODE
`d/dt D\psi_t(x_0) = (\partial u_t / \partial x)(\psi_t(x_0)) D\psi_t(x_0)`
with `D\psi_0 = \mathbf{I}`, the log-density under `p_1 = (\psi_1)_\# p_0` satisfies
`\log p_1(x) = \log p_0(\psi_1^{-1}(x)) - \int_0^1 \nabla \cdot u_t(\psi_t(\psi_1^{-1}(x)))\,dt`.
-/
theorem instantaneous_change_of_variables [DecidableEq ι]
    (u : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ψ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ψ₁_equiv : EuclideanSpace ℝ ι ≃ EuclideanSpace ℝ ι)
    (hψ₁ : ∀ x, ψ₁_equiv x = ψ 1 x)
    (Dψ : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (hDψ₀ : ∀ x₀, Dψ x₀ 0 = 1)
    (hDψ_ode : ∀ x₀, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Dψ x₀) (vecJacobianMatrix (u s) (ψ s x₀) * Dψ x₀ s) (Set.Icc 0 1) s)
    (hDu_cont : ∀ x₀, ContinuousOn (fun s ↦ vecJacobianMatrix (u s) (ψ s x₀)) (Set.Icc 0 1))
    (hψ₁_fderiv : ∀ x₀,
      HasFDerivAt (ψ 1) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Dψ x₀ 1)) x₀)
    (hDψ₁_cont : Continuous (fun x₀ ↦ Dψ x₀ 1))
    {ρ₀ ρ₁ : EuclideanSpace ℝ ι → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₁_cont : Continuous ρ₁) (hρ₁_pos : ∀ y, 0 < ρ₁ y)
    (hpush : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map (ψ 1) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)))
    (x : EuclideanSpace ℝ ι) :
    Real.log (ρ₁ x) =
      Real.log (ρ₀ (ψ₁_equiv.symm x)) -
        ∫ t in (0 : ℝ)..1, vecDivergence (u t) (ψ t (ψ₁_equiv.symm x)) := by
  let Φ' : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun x₀ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Dψ x₀ 1)
  have hΦ' : ∀ x₀, HasFDerivAt ψ₁_equiv (Φ' x₀) x₀ := fun x₀ ↦
    (hψ₁_fderiv x₀).congr_of_eventuallyEq (.of_forall hψ₁)
  have hΦ'_cont : Continuous Φ' :=
    (Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)).comp hDψ₁_cont
  have hdet_pos : ∀ x₀, 0 < (Dψ x₀ 1).det := fun x₀ ↦
    det_flowJacobian_pos ordConnected_Icc (hDu_cont x₀) (hDψ_ode x₀)
      (Set.left_mem_Icc.mpr zero_le_one) (hDψ₀ x₀) (Set.right_mem_Icc.mpr zero_le_one)
  have hdet_ne : ∀ x₀, (Φ' x₀).det ≠ 0 := fun x₀ ↦ by
    simp only [Φ', Matrix.det_toEuclideanCLM]
    exact (hdet_pos x₀).ne'
  have hpush_eq : (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ₀ z))).map ψ₁_equiv =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)) := by
    simpa only [show (ψ₁_equiv : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ψ 1 from funext hψ₁]
      using hpush
  have hcov := log_density_change_of_variables ψ₁_equiv hΦ' hΦ'_cont hdet_ne
    hρ₀_cont hρ₀_pos hρ₁_cont hρ₁_pos hpush_eq x
  have hlog : Real.log |(Φ' (ψ₁_equiv.symm x)).det| =
      ∫ t in (0 : ℝ)..1, vecDivergence (u t) (ψ t (ψ₁_equiv.symm x)) := by
    have htr := log_abs_det_flowJacobian_eq_integral_trace ordConnected_Icc
      (hDu_cont (ψ₁_equiv.symm x)) (hDψ_ode (ψ₁_equiv.symm x))
      (Set.left_mem_Icc.mpr zero_le_one) (hDψ₀ (ψ₁_equiv.symm x))
      (Set.right_mem_Icc.mpr zero_le_one)
    simpa only [Φ', Matrix.det_toEuclideanCLM, vecDivergence_def] using htr
  rw [hcov, hlog]

/-- **Concrete non-trivial anisotropic linear flow witness on `EuclideanSpace ℝ (Fin 2)`**:
starting from `p_0 = \mathcal{N}(0, \mathbf{I})` under the anisotropic vector field
`u_t(x) = \mathrm{diag}(1, 2) x`, the flow `\psi_t(x) = \mathrm{diag}(e^t, e^{2t}) x` solves
both the particle ODE and the variational Jacobian ODE with `\nabla \cdot u_t = 3`, and
`instantaneous_change_of_variables` gives `\log p_1(x) = \log p_0(\psi_1^{-1}(x)) - 3`. -/
theorem exists_nontrivial_instantaneous_change_of_variables_witness :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ψ₁_equiv : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2))
      (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ t x₀, HasDerivAt (fun s ↦ ψ s x₀) (u t (ψ t x₀)) t) ∧
      (∀ x₀, ψ 0 x₀ = x₀) ∧
      (∀ x, ψ₁_equiv x = ψ 1 x) ∧
      (∀ x, 0 < ρ₀ x) ∧ (∀ y, 0 < ρ₁ y) ∧
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)) =
        stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map (ψ 1) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y))) ∧
      (∀ t x, vecDivergence (u t) x = 3) ∧
      (∀ x, Real.log (ρ₁ x) =
        Real.log (ρ₀ (ψ₁_equiv.symm x)) -
          ∫ t in (0 : ℝ)..1, vecDivergence (u t) (ψ t (ψ₁_equiv.symm x))) ∧
      (∀ x, Real.log (ρ₁ x) = Real.log (ρ₀ (ψ₁_equiv.symm x)) - 3) := by
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := E₀ + (2 : ℝ) • E₁
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp t • E₀ + Real.exp (2 * t) • E₁
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (M t) x
  have hM_det : ∀ t, (M t).det ≠ 0 := fun t ↦ by
    have hdet : (M t).det = Real.exp t * Real.exp (2 * t) := by
      rw [Matrix.det_fin_two]
      simp [M, E₀, E₁]
    rw [hdet]
    positivity
  let ψ₁_equiv : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
    ((M 1).toEuclideanCLE (hM_det 1)).toEquiv
  let ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  let ρ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ρ₀ (ψ₁_equiv.symm y) / |(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (M 1)).det|
  have hψ₁ : ∀ x, ψ₁_equiv x = ψ 1 x := fun x ↦ by
    simp [ψ₁_equiv, ψ, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
  have hρ₀_cont : Continuous ρ₀ := by
    dsimp only [ρ₀]
    fun_prop
  have hρ₀_pos : ∀ x, 0 < ρ₀ x := fun x ↦ by
    dsimp only [ρ₀]
    positivity
  have hρ₁_cont : Continuous ρ₁ := by
    have hsymm : Continuous ψ₁_equiv.symm :=
      ((M 1).toEuclideanCLE (hM_det 1)).symm.continuous
    exact (hρ₀_cont.comp hsymm).div_const _
  have hρ₁_pos : ∀ y, 0 < ρ₁ y := fun y ↦ by
    dsimp only [ρ₁]
    refine div_pos (hρ₀_pos _) (abs_pos.mpr ?_)
    rw [Matrix.det_toEuclideanCLM]
    exact hM_det 1
  have hgauss : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.Probability.stdGaussian_eq_withDensity.symm
  have hpush : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))).map (ψ 1) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ρ₁ y)) := by
    have hψ₁_fun : ψ 1 = (ψ₁_equiv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      funext fun x ↦ (hψ₁ x).symm
    rw [hψ₁_fun]
    exact density_pushforward_eq ψ₁_equiv
      (fun x ↦
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (M 1)).hasFDerivAt.congr_of_eventuallyEq
          (.of_forall hψ₁))
      (fun _ ↦ by rw [Matrix.det_toEuclideanCLM]; exact hM_det 1) ρ₀
  have hDψ₀ : ∀ _x₀ : EuclideanSpace ℝ (Fin 2), M 0 = 1 := fun _ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, E₀, E₁]
  have hE00 : E₀ * E₀ = E₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, Matrix.mul_apply]
  have hE11 : E₁ * E₁ = E₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁, Matrix.mul_apply]
  have hE01 : E₀ * E₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, E₁, Matrix.mul_apply]
  have hE10 : E₁ * E₀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, E₁, Matrix.mul_apply]
  have hAM : ∀ s, A * M s = Real.exp s • E₀ + (2 * Real.exp (2 * s)) • E₁ := fun s ↦ by
    simp only [A, M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hE00, hE11, hE01, hE10, smul_zero, add_zero, zero_add, smul_smul,
      mul_comm (Real.exp (2 * s)) 2]
  let L : (ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun p ↦ p.1 • E₀ + p.2 • E₁
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
          smul_eq_mul]
      cont := (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const) }
  have hM_deriv : ∀ s, HasDerivWithinAt M (A * M s) (Set.Icc 0 1) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t) (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * s)) s := by
      have hd := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
      exact hd.congr_deriv (by ring)
    have hp : HasDerivWithinAt (fun t : ℝ ↦ (Real.exp t, Real.exp (2 * t)))
        (Real.exp s, 2 * Real.exp (2 * s)) (Set.Icc 0 1) s :=
      (h1.prodMk h2).hasDerivWithinAt
    have hcomp : HasFDerivWithinAt (L ∘ fun t ↦ (Real.exp t, Real.exp (2 * t)))
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp s, 2 * Real.exp (2 * s))))
        (Set.Icc 0 1) s :=
      (L.hasFDerivWithinAt (s := Set.univ)).comp s hp.hasFDerivWithinAt (mapsTo_univ _ _)
    change HasFDerivWithinAt M
      (ContinuousLinearMap.toSpanSingleton ℝ (A * M s)) (Set.Icc 0 1) s
    rwa [show ContinuousLinearMap.toSpanSingleton ℝ (A * M s) =
        L.comp (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp s, 2 * Real.exp (2 * s))) by
      apply ContinuousLinearMap.ext
      intro r
      simp [L, hAM s, smul_smul]]
  have hψ_ode : ∀ t x₀, HasDerivAt (fun s ↦ ψ s x₀) (u t (ψ t x₀)) t := fun t x₀ ↦ by
    let v₀ : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) E₀ x₀
    let v₁ : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) E₁ x₀
    have hfun : (fun s ↦ ψ s x₀) = fun s ↦ Real.exp s • v₀ + Real.exp (2 * s) • v₁ := by
      funext s
      simp [ψ, M, v₀, v₁, map_add, map_smul]
    have h1 : HasDerivAt (fun s ↦ Real.exp s • v₀) (Real.exp t • v₀) t :=
      (Real.hasDerivAt_exp t).smul_const v₀
    have h2 : HasDerivAt (fun s ↦ Real.exp (2 * s) • v₁) ((2 * Real.exp (2 * t)) • v₁) t := by
      have hd := (Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
      exact (hd.congr_deriv (by ring)).smul_const v₁
    rw [hfun]
    refine (h1.add h2).congr_deriv ?_
    ext i
    fin_cases i <;>
      simp [u, ψ, v₀, v₁, E₀, E₁, A, M, Matrix.mulVec_diagonal]; ring
  have hψ₀ : ∀ x₀, ψ 0 x₀ = x₀ := fun x₀ ↦ by
    have hM0 : M 0 = 1 := hDψ₀ x₀
    simp [ψ, hM0]
  have hdiv : ∀ t x, vecDivergence (u t) x = 3 := fun t x ↦ by
    simp only [u, vecDivergence_toEuclideanCLM, A, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E₀, E₁,
      Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hinst : ∀ x, Real.log (ρ₁ x) =
      Real.log (ρ₀ (ψ₁_equiv.symm x)) -
        ∫ t in (0 : ℝ)..1, vecDivergence (u t) (ψ t (ψ₁_equiv.symm x)) := by
    refine instantaneous_change_of_variables u ψ ψ₁_equiv hψ₁ (fun _ ↦ M) hDψ₀
      (fun _ s _ ↦ ?_) (fun _ ↦ ?_)
      (fun _ ↦ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (M 1)).hasFDerivAt)
      continuous_const hρ₀_cont hρ₀_pos hρ₁_cont hρ₁_pos hpush
    · simpa only [u, vecJacobianMatrix_toEuclideanCLM] using hM_deriv s
    · simp only [u, vecJacobianMatrix_toEuclideanCLM]
      exact continuousOn_const
  refine ⟨u, ψ, ψ₁_equiv, ρ₀, ρ₁, hψ_ode, hψ₀, hψ₁, hρ₀_pos, hρ₁_pos, hgauss, hpush,
    hdiv, hinst, fun x ↦ ?_⟩
  rw [hinst x]
  simp_rw [hdiv]
  norm_num

end ChangeOfVariables

/-! ### 4. Hutchinson Trace Estimator (L1353) -/

section HutchinsonTraceEstimator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance matrix of the standard Gaussian on `EuclideanSpace ℝ ι` is the identity matrix. -/
theorem covMatrix_stdGaussian_eq_one :
    TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  rw [← multivariateGaussian_zero_one]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one

/-- **Gaussian Hutchinson identity for a matrix** via its Euclidean linear action:
`\mathbb{E}_{\epsilon \sim \mathcal{N}(0,\mathbf{I})}[\langle \epsilon, A\epsilon \rangle]
= \mathrm{tr}(A)`. -/
theorem integral_inner_toEuclideanLin_stdGaussian_eq_trace (A : Matrix ι ι ℝ) :
    ∫ ε : EuclideanSpace ℝ ι, ⟪ε, A.toEuclideanLin ε⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      A.trace := by
  have hmem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))
  have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (stdGaussian (EuclideanSpace ℝ ι)) hmem A
  simp only [integral_id_stdGaussian, sub_zero, covMatrix_stdGaussian_eq_one, Matrix.mul_one] at h
  have hcomm : (fun ε : EuclideanSpace ℝ ι ↦ ⟪ε, A.toEuclideanLin ε⟫) =
      fun ε ↦ ⟪A.toEuclideanLin ε, ε⟫ := by
    funext ε; exact real_inner_comm _ _
  rw [hcomm, h]

/-- **Hutchinson identity for the spatial Jacobian matrix** (L1353):
`\mathbb{E}_{\epsilon \sim \mathcal{N}(0,\mathbf{I})}[\epsilon^\top J_v(x)\epsilon]
= \nabla \cdot v(x)`. -/
theorem integral_inner_vecJacobian_stdGaussian_eq_vecDivergence
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∫ ε : EuclideanSpace ℝ ι,
        ⟪ε, (vecJacobianMatrix v x).toEuclideanLin ε⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      vecDivergence v x := by
  rw [integral_inner_toEuclideanLin_stdGaussian_eq_trace, vecDivergence_def]

/-- **Hutchinson trace estimator for the Fréchet derivative** (Hutchinson, 1989; L1353):
`\nabla \cdot v(x) = \mathbb{E}_{\epsilon \sim \mathcal{N}(0,\mathbf{I})}[\langle \epsilon,
D v(x)\epsilon \rangle]`. -/
theorem integral_inner_fderiv_stdGaussian_eq_vecDivergence
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∫ ε : EuclideanSpace ℝ ι, ⟪ε, fderiv ℝ v x ε⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      vecDivergence v x := by
  have heq : (fun ε : EuclideanSpace ℝ ι ↦ ⟪ε, fderiv ℝ v x ε⟫) =
      fun ε ↦ ⟪ε, (vecJacobianMatrix v x).toEuclideanLin ε⟫ := by
    funext ε
    rw [← toEuclideanCLM_vecJacobianMatrix_eq_fderiv v x, Matrix.toEuclideanCLM_apply]
  rw [heq, integral_inner_vecJacobian_stdGaussian_eq_vecDivergence]

/-- Hutchinson trace estimator for an explicit Fréchet derivative `HasFDerivAt v L x`. -/
theorem integral_inner_hasFDerivAt_stdGaussian_eq_vecDivergence
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hv : HasFDerivAt v L x) :
    ∫ ε : EuclideanSpace ℝ ι, ⟪ε, L ε⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      vecDivergence v x := by
  rw [← hv.fderiv, integral_inner_fderiv_stdGaussian_eq_vecDivergence]

/-- Pointwise quadratic-form equivalence between `ProbabilityTheory.hutchinsonEst` on
`vecJacobianMatrix v x` and `\langle \epsilon, Dv(x)\epsilon \rangle`. -/
theorem hutchinsonEst_vecJacobian_eq_inner_fderiv {Ω : Type*}
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (ε : ι → Ω → ℝ) (ω : Ω) :
    hutchinsonEst (vecJacobianMatrix v x) ε ω =
      ⟪WithLp.toLp 2 (fun i ↦ ε i ω), fderiv ℝ v x (WithLp.toLp 2 (fun i ↦ ε i ω))⟫ := by
  rw [hutchinsonEst_def, quadForm_def, ← toEuclideanCLM_vecJacobianMatrix_eq_fderiv v x,
    Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change vecJacobianMatrix v x i j * ε i ω * ε j ω = ε i ω * (vecJacobianMatrix v x i j * ε j ω)
  ring

/-- **Hutchinson estimator unbiasedness for divergence** (L1353) via
`ProbabilityTheory.hutchinsonEst` and independent standard normal probing coordinates
`\epsilon_i \sim \mathcal{N}(0, 1)`. -/
theorem integral_hutchinsonEst_vecJacobian_eq_vecDivergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    ∫ ω, hutchinsonEst (vecJacobianMatrix v x) ε ω ∂P = vecDivergence v x := by
  rw [integral_hutchinsonEst_eq_trace_gaussian (vecJacobianMatrix v x) hindep hε,
    vecDivergence_def]

end HutchinsonTraceEstimator

end Papers.arxiv_2510_05930

end
