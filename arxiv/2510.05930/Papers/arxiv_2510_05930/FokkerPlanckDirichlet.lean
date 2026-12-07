module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v2),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2510_05930.FlowMatching
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Anisotropic Diffusion, Fokker–Planck PDE, Bayes Marginalization, and Dirichlet Form

This module formalizes Appendix D (`\label{section:aniso_diff}`, L802–896) of
`arXiv:2510.05930v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gaussian log-density time derivative (`\ref{logprobability}`)**: defines the coordinate
   Gaussian density `gaussDensityCoord` via `TauCeti.Probability.multivariateGaussianPDFReal`,
   proves its closed-form exponential formula, smoothness, and exact time derivatives
   `hasDerivAt_log_gaussDensityCoord` and `hasDerivAt_gaussDensityCoord` via matrix inverse
   differentiation and `Matrix.hasFDerivAt_log_det_of_posDef`.
2. **Corrected Proposition 2 (`\label{FPequationflowpath}`, L818–859)**: computes the coordinate
   partials, drift term (`\ref{driftterm}`), and diffusion term (`\ref{diffusionterm}`), proving
   that $p_t(x) = \mathcal{N}(x; m_t, \Sigma_t)$ solves the Fokker–Planck PDE
   $\partial_t p_t = -\nabla \cdot (\dot{m}_t p_t) +
   \frac{1}{2}\sum_{q,r}\partial_q\partial_r(\dot{\Sigma}_{t,qr} p_t)$
   (`fokkerPlanckOperator_gaussDensityCoord`), together with a compiling counterexample
   (`erratum_prop2_drift_sign_counterexample`) to the drift sign typo in L829 and L864.
3. **CDC-FM conditional derivatives (L868–873)**: proves `hasDerivAt_cdcCondCov` with the exact
   factor `2` (`2 • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1))`), the CDC-FM Fokker–Planck
   specialization `cdcCondCov_fokkerPlanck`, and a compiling counterexample
   (`erratum_cdc_cov_deriv_factor_two_counterexample`) to the missing factor `2` in L871.
4. **Bayes marginalization (`\ref{eq:diffusion}`, L875–884)**: constructs the joint law
   `bayesJointMeasure`, establishes the conditional expectation density identity
   $\int F(x_1) k(x_1, x)\,\nu(\mathrm{d}x_1) = p(x)\,\mathbb{E}[F(X_1) \mid X = x]$
   (`bayes_condExp_density_smul_eq`, `bayes_condExp_density_eq`), and specializes it to
   CDC-FM Gaussian conditional densities (`bayes_condExp_cdcCondCov_eq`).
5. **Dirichlet form and carré du champ (`\ref{eq:dirichlet}`, L886–896)**: evaluates
   `ProbabilityTheory.bilinearCarreDuChamp` for general second-order diffusion generators
   (`bilinearCarreDuChamp_secondOrder`), proves `dirichletForm_secondOrder`, proves a compiling
   counterexample (`erratum_dirichlet_factor_half_counterexample`) showing the factor `1/2`
   mismatch in L890 when `L` carries coefficient `1/2` matching `L^*`, and proves the
   deterministic FM limit `dirichletForm_zero_of_diffusion_zero` and
   `dirichletForm_cdc_fm_limit_zero`.

## Main declarations

- `Papers.arxiv_2510_05930.gaussDensityCoord`, `hasDerivAt_log_gaussDensityCoord`,
  `hasDerivAt_gaussDensityCoord`.
- `Papers.arxiv_2510_05930.coordPartial_gaussDensityCoord`, `driftTerm_gaussDensityCoord`,
  `diffusionTerm_gaussDensityCoord`, `fokkerPlanckOperator_gaussDensityCoord`,
  `erratum_prop2_drift_sign_counterexample`.
- `Papers.arxiv_2510_05930.hasDerivAt_cdcSqrtFactor`, `hasDerivAt_cdcCondCov`,
  `cdcCondCov_fokkerPlanck`, `erratum_cdc_cov_deriv_factor_two_counterexample`.
- `Papers.arxiv_2510_05930.bayesJointMeasure`, `bayes_condExp_density_smul_eq`,
  `bayes_condExp_density_eq`, `bayes_condExp_cdcCondCov_eq`.
- `Papers.arxiv_2510_05930.coordGrad`, `secondOrderGenerator`, `dirichletForm`,
  `bilinearCarreDuChamp_secondOrder`, `dirichletForm_secondOrder`,
  `erratum_dirichlet_factor_half_counterexample`, `dirichletForm_zero_of_diffusion_zero`,
  `dirichletForm_cdc_fm_limit_zero`.

## Source correspondence

- `\label{FPequationflowpath}` (L818–859), `\label{logprobability}` (L843),
  `\label{driftterm}` (L849), `\label{diffusionterm}` (L855):
  `gaussDensityCoord`, `hasDerivAt_log_gaussDensityCoord`, `hasDerivAt_gaussDensityCoord`,
  `driftTerm_gaussDensityCoord`, `diffusionTerm_gaussDensityCoord`,
  `fokkerPlanckOperator_gaussDensityCoord`.
- Conditional path & CDC-FM derivatives (`\label{conditionalFM}`, L861–873):
  `hasDerivAt_cdcCondCov`, `cdcCondCov_fokkerPlanck`.
- Marginalization & Bayes rule (`\label{eq:diffusion}`, L875–884):
  `bayesJointMeasure`, `bayes_condExp_density_smul_eq`, `bayes_condExp_density_eq`,
  `bayes_condExp_cdcCondCov_eq`.
- Dirichlet form & carré du champ (`\label{eq:dirichlet}`, L886–896):
  `secondOrderGenerator`, `dirichletForm`, `bilinearCarreDuChamp_secondOrder`,
  `dirichletForm_secondOrder`, `dirichletForm_zero_of_diffusion_zero`,
  `dirichletForm_cdc_fm_limit_zero`.

## Formalization Notes

- **L829 and L864 sign typo**: `CDC-FM_iclr.tex` L829 and L864 write `+\nabla\cdot(\dot{m}_t
  p_t)` instead of
  `-\nabla\cdot(\dot{m}_t p_t)`, contradicting the paper's own proof at L849
  (`-\nabla\cdot(\dot{m}_t p_t) = \dot{m}_t^\top \Sigma_t^{-1}(x - m_t) p_t`). Disproved by
  `erratum_prop2_drift_sign_counterexample`.
- **L871 missing factor `2`**: `CDC-FM_iclr.tex` L871 writes
  `\dot{\Sigma}_t(x_1) = [(1-t)\mathbf{I} + t\widehat{\mathbf{\Gamma}}(x_1)^{1/2}]
  (\widehat{\mathbf{\Gamma}}(x_1)^{1/2} - \mathbf{I})`, omitting the factor `2` from the product
  rule on `cdcCondCov`. Disproved by `erratum_cdc_cov_deriv_factor_two_counterexample`.
- **L884 typo**: `CDC-FM_iclr.tex` L884 writes `p_1(x) dx_1` in the integrand instead of
  `\nu(x_1) dx_1` (or `\nu(dx_1)`). Formalized faithfully over general `ν`.
- **L890 missing factor `1/2`**: `CDC-FM_iclr.tex` L890 writes
  `\frac{1}{2}\int (L(fg) - fLg - gLf) dx = \int \nabla f \cdot A_t(x) \nabla g\,dx`, which omits
  the factor `1/2` when `L` has second-order coefficient `\frac{1}{2} A_t` (adjoint to `L^*` in
  L810). Disproved by `erratum_dirichlet_factor_half_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace ContDiff

namespace Papers.arxiv_2510_05930

/-! ### 1. Coordinate Gaussian Density and Time Differentiation -/

section GaussianDensityCoord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate Gaussian probability density on coordinate space `ι → ℝ` defined via
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
def gaussDensityCoord (m : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 m) S (WithLp.toLp 2 x)

theorem gaussDensityCoord_def (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    gaussDensityCoord m S = fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 m) S (WithLp.toLp 2 x) := by
  funext x
  rw [gaussDensityCoord]

@[simp]
theorem gaussDensityCoord_apply (m : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) :
    gaussDensityCoord m S x =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 m) S (WithLp.toLp 2 x) := by
  rw [gaussDensityCoord]

private lemma inner_toLp_toEuclideanLin (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 v)⟫ = u ⬝ᵥ (A *ᵥ v) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

/-- Explicit coordinate formula for `gaussDensityCoord m S x`. -/
theorem gaussDensityCoord_eq_formula (m : ι → ℝ) (S : Matrix ι ι ℝ) (x : ι → ℝ) :
    gaussDensityCoord m S x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m)))) := by
  rw [gaussDensityCoord_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hsub : WithLp.toLp 2 x - WithLp.toLp 2 m = WithLp.toLp 2 (x - m) := rfl
  rw [hsub, inner_toLp_toEuclideanLin]
  ring_nf

/-- Positivity of `gaussDensityCoord` whenever `0 < S.det`. -/
theorem gaussDensityCoord_pos {S : Matrix ι ι ℝ} (hdet : 0 < S.det) (m x : ι → ℝ) :
    0 < gaussDensityCoord m S x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hdet (WithLp.toLp 2 m) (WithLp.toLp 2 x)

/-- Nonvanishing of `gaussDensityCoord` whenever `0 < S.det`. -/
theorem gaussDensityCoord_ne_zero {S : Matrix ι ι ℝ} (hdet : 0 < S.det) (m x : ι → ℝ) :
    gaussDensityCoord m S x ≠ 0 :=
  (gaussDensityCoord_pos hdet m x).ne'

/-- Explicit log-density expansion (L837) for `gaussDensityCoord`. -/
theorem log_gaussDensityCoord {S : Matrix ι ι ℝ} (hdet : 0 < S.det) (m x : ι → ℝ) :
    Real.log (gaussDensityCoord m S x) =
      (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det - (1 / 2 : ℝ) * ((x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m))) := by
  rw [gaussDensityCoord_eq_formula]
  have hpi : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  have hdet_pow : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hexp : 0 < Real.exp (-(1 / 2 : ℝ) * ((x - m) ⬝ᵥ (S⁻¹ *ᵥ (x - m)))) := Real.exp_pos _
  rw [Real.log_mul (mul_pos hpi hdet_pow).ne' hexp.ne',
    Real.log_mul hpi.ne' hdet_pow.ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
  ring

/-- Spatial `C^∞` regularity of `gaussDensityCoord m S`. -/
theorem contDiff_gaussDensityCoord (m : ι → ℝ) (S : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (gaussDensityCoord m S) := by
  have heq : gaussDensityCoord m S = fun x ↦
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (x i - m i) * S⁻¹ i j * (x j - m j)) := by
    funext x
    rw [gaussDensityCoord_eq_formula]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine contDiff_const.mul (ContDiff.exp (contDiff_const.mul ?_))
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hcoord : ∀ k : ι, ContDiff ℝ ∞ (fun x : ι → ℝ ↦ x k - m k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k).contDiff (n := ∞)).sub
      contDiff_const
  exact ((hcoord i).mul contDiff_const).mul (hcoord j)

end GaussianDensityCoord

section MatrixTimeCalculus

private lemma hasDerivAt_matrix_iff_entrywise_gen {ι : Type*} {A : ℝ → Matrix ι ι ℝ}
    {A' : Matrix ι ι ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) s := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

private lemma hasDerivAt_matrix_mul_gen {ι : Type*} [Fintype ι]
    {A B : ℝ → Matrix ι ι ℝ} {A' B' : Matrix ι ι ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff_entrywise_gen] at hA hB ⊢
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : ι, A s i k * B s k j)
      (∑ k : ι, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  refine hsum.congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_const_matrix {ι : Type*} (t : ℝ) (M : Matrix ι ι ℝ) :
    HasDerivAt (fun _ : ℝ ↦ M) 0 t :=
  hasDerivAt_matrix_iff_entrywise_gen.mpr fun i j ↦ hasDerivAt_const t (M i j)

private lemma hasDerivAt_deriv_tvs {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F] {f : ℝ → F} {f' : F} {t : ℝ}
    (h : HasDerivAt f f' t) : deriv f t = f' := by
  change fderiv ℝ f t 1 = f'
  rw [HasFDerivAt.fderiv h]
  simp

section OperatorNorm

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_log_det_of_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hS : ∀ i j, HasDerivAt (fun s ↦ S s i j) (S' i j) t) (hS_pd : (S t).PosDef) :
    HasDerivAt (fun s ↦ Real.log (S s).det) (((S t)⁻¹ * S').trace) t := by
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    { (Matrix.ofLinearEquiv ℝ).toLinearMap with
      cont := LinearMap.continuous_of_finiteDimensional _ }
  have hpi : HasDerivAt (fun s i j ↦ S s i j) (fun i j ↦ S' i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hS i j
  have hS_op : HasDerivAt S S' t := L.hasFDerivAt.comp_hasDerivAt t hpi
  exact ((Matrix.hasFDerivAt_log_det_of_posDef hS_pd).comp_hasDerivAt t hS_op).congr_deriv rfl

end OperatorNorm

private lemma hasDerivAt_matrix_inv_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hS : HasDerivAt S S' t) (hdet : (S t).det ≠ 0) :
    HasDerivAt (fun s ↦ (S s)⁻¹) (-(S t)⁻¹ * S' * (S t)⁻¹) t := by
  have hunit : IsUnit (S t).det := isUnit_iff_ne_zero.mpr hdet
  have hS_entry : ∀ i j, DifferentiableAt ℝ (fun s ↦ S s i j) t :=
    fun i j ↦ ((hasDerivAt_matrix_iff_entrywise_gen.mp hS) i j).differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (S s).det) t := by
    simp_rw [Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (DifferentiableAt.fun_finsetProd fun i _ ↦ hS_entry (σ i) i).const_mul _
  have hinv_det : DifferentiableAt ℝ (fun s ↦ ((S s).det)⁻¹) t := hdet_diff.inv hdet
  have hadj_entry : ∀ i j, DifferentiableAt ℝ (fun s ↦ (S s).adjugate i j) t :=
    fun i j ↦ Matrix.differentiableAt_adjugate_apply S t hS_entry i j
  let M' : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ deriv (fun s ↦ ((S s).det)⁻¹ * (S s).adjugate i j) t
  have hEntry : ∀ i j, HasDerivAt (fun s ↦ (S s)⁻¹ i j) (M' i j) t := fun i j ↦ by
    have heq_ij : (fun s ↦ (S s)⁻¹ i j) = fun s ↦ ((S s).det)⁻¹ * (S s).adjugate i j := by
      funext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    rw [heq_ij]
    exact (hinv_det.mul (hadj_entry i j)).hasDerivAt
  have hinv_deriv : HasDerivAt (fun s ↦ (S s)⁻¹) M' t :=
    hasDerivAt_matrix_iff_entrywise_gen.mpr hEntry
  have hmul := hasDerivAt_matrix_mul_gen hS hinv_deriv
  have hev : (fun s ↦ S s * (S s)⁻¹) =ᶠ[𝓝 t] fun _ ↦ (1 : Matrix ι ι ℝ) := by
    filter_upwards [hdet_diff.continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv (S s) hs.isUnit
  have hsum : S' * (S t)⁻¹ + S t * M' = 0 := by
    ext i j
    have hmul_ij := (hasDerivAt_matrix_iff_entrywise_gen.mp hmul) i j
    have hev_ij : (fun s ↦ (S s * (S s)⁻¹) i j) =ᶠ[𝓝 t] fun _ ↦ (1 : Matrix ι ι ℝ) i j :=
      hev.mono fun s hs ↦ congrFun (congrFun hs i) j
    exact hmul_ij.unique
      ((hasDerivAt_const t ((1 : Matrix ι ι ℝ) i j)).congr_of_eventuallyEq hev_ij)
  have hsolve : M' = -(S t)⁻¹ * S' * (S t)⁻¹ := by
    have hmul_left : (S t)⁻¹ * (S' * (S t)⁻¹ + S t * M') = 0 := by
      rw [hsum, Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ hunit] at hmul_left
    simpa only [Matrix.neg_mul, Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hmul_left
  exact hsolve ▸ hinv_deriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Log-density time derivative (`\ref{logprobability}`, L843)**:
`\frac{\partial}{\partial t}\log p_t(x) = -\frac{1}{2}\mathrm{tr}(\Sigma_t^{-1}\dot{\Sigma}_t)
+ \dot{m}_t^\top \Sigma_t^{-1}(x - m_t)
+ \frac{1}{2}(x - m_t)^\top \Sigma_t^{-1}\dot{\Sigma}_t\Sigma_t^{-1}(x - m_t)`. -/
theorem hasDerivAt_log_gaussDensityCoord {m : ℝ → ι → ℝ} {m' : ι → ℝ}
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hm : HasDerivAt m m' t) (hS : HasDerivAt S S' t) (hS_pd : (S t).PosDef) (x : ι → ℝ) :
    HasDerivAt (fun s ↦ Real.log (gaussDensityCoord (m s) (S s) x))
      (-(1 / 2 : ℝ) * ((S t)⁻¹ * S').trace + m' ⬝ᵥ ((S t)⁻¹ *ᵥ (x - m t)) +
        (1 / 2 : ℝ) * ((x - m t) ⬝ᵥ (((S t)⁻¹ * S' * (S t)⁻¹) *ᵥ (x - m t)))) t := by
  have hdet_pos : 0 < (S t).det := hS_pd.det_pos
  have hS_cont : ContinuousAt S t :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((hasDerivAt_matrix_iff_entrywise_gen.mp hS) i j).continuousAt
  have hdet_cont : ContinuousAt (fun s ↦ (S s).det) t :=
    continuous_id.matrix_det.continuousAt.comp hS_cont
  have hev_log : (fun s ↦ Real.log (gaussDensityCoord (m s) (S s) x)) =ᶠ[𝓝 t]
      fun s ↦ (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log (S s).det -
        (1 / 2 : ℝ) * ((x - m s) ⬝ᵥ ((S s)⁻¹ *ᵥ (x - m s))) := by
    filter_upwards [hdet_cont.eventually (Ioi_mem_nhds hdet_pos)] with s hs
    exact log_gaussDensityCoord hs (m s) x
  have hlog_det : HasDerivAt (fun s ↦ Real.log (S s).det) (((S t)⁻¹ * S').trace) t :=
    hasDerivAt_log_det_of_entrywise (hasDerivAt_matrix_iff_entrywise_gen.mp hS) hS_pd
  have hinv := hasDerivAt_matrix_inv_gen hS hdet_pos.ne'
  have hinv_e := hasDerivAt_matrix_iff_entrywise_gen.mp hinv
  have hm_e : ∀ i, HasDerivAt (fun s ↦ x i - m s i) (-m' i) t := fun i ↦ by
    have hmi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt t hm
    exact (hasDerivAt_const t (x i)).sub hmi |>.congr_deriv (by simp)
  have hquad_e : ∀ i j, HasDerivAt (fun s ↦ (x i - m s i) * (S s)⁻¹ i j * (x j - m s j))
      ((-m' i * (S t)⁻¹ i j + (x i - m t i) * (-(S t)⁻¹ * S' * (S t)⁻¹) i j) * (x j - m t j) +
        (x i - m t i) * (S t)⁻¹ i j * (-m' j)) t := fun i j ↦
    ((hm_e i).mul (hinv_e i j)).mul (hm_e j)
  have hquad_sum : HasDerivAt
      (fun s ↦ ∑ i : ι, ∑ j : ι, (x i - m s i) * (S s)⁻¹ i j * (x j - m s j))
      (∑ i : ι, ∑ j : ι,
        ((-m' i * (S t)⁻¹ i j + (x i - m t i) * (-(S t)⁻¹ * S' * (S t)⁻¹) i j) *
            (x j - m t j) +
          (x i - m t i) * (S t)⁻¹ i j * (-m' j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hquad_e i j
  have hquad_eq : (fun s ↦ (x - m s) ⬝ᵥ ((S s)⁻¹ *ᵥ (x - m s))) =
      fun s ↦ ∑ i : ι, ∑ j : ι, (x i - m s i) * (S s)⁻¹ i j * (x j - m s j) := by
    funext s
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsymm : ((S t)⁻¹).IsSymm := by
    change (S t)⁻¹ᵀ = (S t)⁻¹
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_pd.isHermitian.inv
  have hderiv_quad_eq :
      (∑ i : ι, ∑ j : ι,
        ((-m' i * (S t)⁻¹ i j + (x i - m t i) * (-(S t)⁻¹ * S' * (S t)⁻¹) i j) *
            (x j - m t j) +
          (x i - m t i) * (S t)⁻¹ i j * (-m' j))) =
        -2 * (m' ⬝ᵥ ((S t)⁻¹ *ᵥ (x - m t))) -
          (x - m t) ⬝ᵥ (((S t)⁻¹ * S' * (S t)⁻¹) *ᵥ (x - m t)) := by
    have h1 : ∑ i : ι, ∑ j : ι, (-m' i * (S t)⁻¹ i j * (x j - m t j)) =
        -(m' ⬝ᵥ ((S t)⁻¹ *ᵥ (x - m t))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : ι, ∑ j : ι, ((x i - m t i) * (-(S t)⁻¹ * S' * (S t)⁻¹) i j * (x j - m t j)) =
        -((x - m t) ⬝ᵥ (((S t)⁻¹ * S' * (S t)⁻¹) *ᵥ (x - m t))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Matrix.neg_mul, Matrix.neg_apply,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : ∑ i : ι, ∑ j : ι, ((x i - m t i) * (S t)⁻¹ i j * (-m' j)) =
        -(m' ⬝ᵥ ((S t)⁻¹ *ᵥ (x - m t))) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : (S t)⁻¹ i j = (S t)⁻¹ j i := (congrFun (congrFun hsymm.eq i) j).symm
      rw [hij]
      ring
    have hsplit : (∑ i : ι, ∑ j : ι,
        ((-m' i * (S t)⁻¹ i j + (x i - m t i) * (-(S t)⁻¹ * S' * (S t)⁻¹) i j) *
            (x j - m t j) +
          (x i - m t i) * (S t)⁻¹ i j * (-m' j))) =
        (∑ i : ι, ∑ j : ι, (-m' i * (S t)⁻¹ i j * (x j - m t j))) +
          (∑ i : ι, ∑ j : ι, ((x i - m t i) * (-(S t)⁻¹ * S' * (S t)⁻¹) i j * (x j - m t j))) +
          (∑ i : ι, ∑ j : ι, ((x i - m t i) * (S t)⁻¹ i j * (-m' j))) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]
    ring
  have hquad : HasDerivAt (fun s ↦ (x - m s) ⬝ᵥ ((S s)⁻¹ *ᵥ (x - m s)))
      (-2 * (m' ⬝ᵥ ((S t)⁻¹ *ᵥ (x - m t))) -
        (x - m t) ⬝ᵥ (((S t)⁻¹ * S' * (S t)⁻¹) *ᵥ (x - m t))) t := by
    rw [hquad_eq, ← hderiv_quad_eq]
    exact hquad_sum
  have hcomb := ((hasDerivAt_const t ((-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi))).sub
    (hlog_det.const_mul (1 / 2 : ℝ))).sub (hquad.const_mul (1 / 2 : ℝ))
  refine (hcomb.congr_of_eventuallyEq hev_log).congr_deriv ?_
  ring

/-- Time derivative of the Gaussian density `s ↦ gaussDensityCoord (m s) (S s) x`. -/
theorem hasDerivAt_gaussDensityCoord {m : ℝ → ι → ℝ} {m' : ι → ℝ}
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hm : HasDerivAt m m' t) (hS : HasDerivAt S S' t) (hS_pd : (S t).PosDef) (x : ι → ℝ) :
    HasDerivAt (fun s ↦ gaussDensityCoord (m s) (S s) x)
      (gaussDensityCoord (m t) (S t) x *
        (-(1 / 2 : ℝ) * ((S t)⁻¹ * S').trace + m' ⬝ᵥ ((S t)⁻¹ *ᵥ (x - m t)) +
          (1 / 2 : ℝ) * ((x - m t) ⬝ᵥ (((S t)⁻¹ * S' * (S t)⁻¹) *ᵥ (x - m t))))) t := by
  have hdet_pos : 0 < (S t).det := hS_pd.det_pos
  have hS_cont : ContinuousAt S t :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((hasDerivAt_matrix_iff_entrywise_gen.mp hS) i j).continuousAt
  have hdet_cont : ContinuousAt (fun s ↦ (S s).det) t :=
    continuous_id.matrix_det.continuousAt.comp hS_cont
  have hev : (fun s ↦ gaussDensityCoord (m s) (S s) x) =ᶠ[𝓝 t]
      fun s ↦ Real.exp (Real.log (gaussDensityCoord (m s) (S s) x)) := by
    filter_upwards [hdet_cont.eventually (Ioi_mem_nhds hdet_pos)] with s hs
    exact (Real.exp_log (gaussDensityCoord_pos hs (m s) x)).symm
  have hexp := (hasDerivAt_log_gaussDensityCoord hm hS hS_pd x).exp
  rw [Real.exp_log (gaussDensityCoord_pos hdet_pos (m t) x)] at hexp
  exact hexp.congr_of_eventuallyEq hev

end MatrixTimeCalculus

/-! ### 2. Drift, Diffusion, Corrected Proposition 2, and Sign Erratum -/

section FokkerPlanckProp2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma differentiableAt_quadForm_update (m : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ)
    (α : ι) :
    DifferentiableAt ℝ (fun t : ℝ ↦
      (1 / 2 : ℝ) * ((Function.update x α t - m) ⬝ᵥ (A *ᵥ (Function.update x α t - m))))
      (x α) := by
  have hcoord : ∀ j : ι, DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x α t j - m j) (x α) :=
    fun j ↦ by
      by_cases hj : j = α
      · subst hj
        have h : (fun t : ℝ ↦ Function.update x j t j - m j) = fun t : ℝ ↦ t - m j :=
          funext fun t ↦ by simp
        rw [h]
        exact differentiableAt_id.sub (differentiableAt_const (m j))
      · have h : (fun t : ℝ ↦ Function.update x α t j - m j) = fun _ : ℝ ↦ x j - m j :=
          funext fun t ↦ by simp [hj]
        rw [h]
        exact differentiableAt_const (x j - m j)
  have heq : (fun t : ℝ ↦
        (1 / 2 : ℝ) * ((Function.update x α t - m) ⬝ᵥ (A *ᵥ (Function.update x α t - m)))) =
      fun t ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (Function.update x α t i - m i) * A i j * (Function.update x α t j - m j) := by
    funext t
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact ((DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    ((hcoord i).mul_const _).mul (hcoord j)).const_mul _)

private lemma coordPartial_half_quadForm (m : ι → ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x : ι → ℝ) (α : ι) :
    coordPartial α (fun y ↦ (1 / 2 : ℝ) * ((y - m) ⬝ᵥ (A *ᵥ (y - m)))) x = (A *ᵥ (x - m)) α := by
  rw [coordPartial_eq_deriv_update]
  have hcoord : ∀ j : ι, HasDerivAt (fun t : ℝ ↦ Function.update x α t j - m j)
      (if j = α then 1 else 0) (x α) := fun j ↦ by
    by_cases hj : j = α
    · subst hj
      have h : (fun t : ℝ ↦ Function.update x j t j - m j) = fun t : ℝ ↦ t - m j :=
        funext fun t ↦ by simp
      rw [h]
      simp only [ite_true]
      exact (hasDerivAt_id (x j)).sub (hasDerivAt_const (x j) (m j)) |>.congr_deriv (by simp)
    · have h : (fun t : ℝ ↦ Function.update x α t j - m j) = fun _ : ℝ ↦ x j - m j :=
        funext fun t ↦ by simp [hj]
      rw [h]
      simp only [hj, ite_false]
      exact hasDerivAt_const (x α) (x j - m j)
  have heq : (fun t : ℝ ↦
        (1 / 2 : ℝ) * ((Function.update x α t - m) ⬝ᵥ (A *ᵥ (Function.update x α t - m)))) =
      fun t ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (Function.update x α t i - m i) * A i j * (Function.update x α t j - m j) := by
    funext t
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (Function.update x α t i - m i) * A i j * (Function.update x α t j - m j))
      ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (((if i = α then (1 : ℝ) else 0) * A i j) * (Function.update x α (x α) j - m j) +
          ((Function.update x α (x α) i - m i) * A i j) * (if j = α then 1 else 0))) (x α) :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hcoord i).mul_const (A i j)).mul (hcoord j)).const_mul (1 / 2 : ℝ)
  rw [heq, hsum.deriv]
  simp only [Function.update_eq_self, Finset.sum_add_distrib]
  have hs1 : ∑ i : ι, ∑ j : ι,
      (if i = α then (1 : ℝ) else 0) * A i j * (x j - m j) = (A *ᵥ (x - m)) α := by
    simp [Matrix.mulVec, dotProduct]
  have hs2 : ∑ i : ι, ∑ j : ι,
      (x i - m i) * A i j * (if j = α then (1 : ℝ) else 0) = (A *ᵥ (x - m)) α := by
    have hinner : ∀ i : ι, ∑ j : ι, (x i - m i) * A i j * (if j = α then (1 : ℝ) else 0) =
        (x i - m i) * A i α := fun i ↦ by
      simp [mul_ite, mul_one, mul_zero]
    simp_rw [hinner]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : A i α = A α i := (congrFun (congrFun hA.eq i) α).symm
    rw [hsym, mul_comm]
  rw [hs1, hs2]
  ring

/-- Spatial coordinate partial derivative of a Gaussian density:
`\partial_\alpha p(x) = -p(x)\,(\Sigma^{-1}(x - m))_\alpha`. -/
theorem coordPartial_gaussDensityCoord {S : Matrix ι ι ℝ} (hS_pd : S.PosDef) (m x : ι → ℝ)
    (α : ι) :
    coordPartial α (gaussDensityCoord m S) x = -gaussDensityCoord m S x * (S⁻¹ *ᵥ (x - m)) α := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let φ : (ι → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * ((y - m) ⬝ᵥ (S⁻¹ *ᵥ (y - m)))
  have heq : gaussDensityCoord m S = fun y ↦ c * Real.exp (-φ y) := by
    funext y
    rw [gaussDensityCoord_eq_formula]
    simp only [c, φ]
    ring_nf
  have hsymm : S⁻¹.IsSymm := by
    change S⁻¹ᵀ = S⁻¹
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_pd.isHermitian.inv
  rw [heq, coordPartial_const_mul_exp_neg_at α c (differentiableAt_quadForm_update m S⁻¹ x α),
    coordPartial_half_quadForm m hsymm x α]

/-- **Gaussian drift term (`\ref{driftterm}`, L849)**:
`-\nabla \cdot (\dot{m} p) = \dot{m}^\top \Sigma^{-1}(x - m) p(x)`. -/
theorem driftTerm_gaussDensityCoord {S : Matrix ι ι ℝ} (hS_pd : S.PosDef) (m m' x : ι → ℝ) :
    -(∑ α : ι, coordPartial α (fun y ↦ m' α * gaussDensityCoord m S y) x) =
      gaussDensityCoord m S x * (m' ⬝ᵥ (S⁻¹ *ᵥ (x - m))) := by
  have hterm : ∀ α : ι, coordPartial α (fun y ↦ m' α * gaussDensityCoord m S y) x =
      -(gaussDensityCoord m S x * (m' α * (S⁻¹ *ᵥ (x - m)) α)) := fun α ↦ by
    rw [coordPartial_const_mul_at α (m' α) (gaussDensityCoord m S) x,
      coordPartial_gaussDensityCoord hS_pd m x α]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]
  rfl

/-- **Gaussian diffusion term (`\ref{diffusionterm}`, L855)**:
`\frac{1}{2}\sum_{q,r}\partial_q\partial_r(\dot{\Sigma}_{qr}\, p) =
\frac{p(x)}{2}\bigl[(x - m)^\top\Sigma^{-1}\dot{\Sigma}\Sigma^{-1}(x - m) -
\mathrm{tr}(\Sigma^{-1}\dot{\Sigma})\bigr]`. -/
theorem diffusionTerm_gaussDensityCoord {S : Matrix ι ι ℝ} (hS_pd : S.PosDef) (m : ι → ℝ)
    (S' : Matrix ι ι ℝ) (x : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι,
        coordPartial α (coordPartial β (fun y ↦ S' α β * gaussDensityCoord m S y)) x =
      (1 / 2 : ℝ) * gaussDensityCoord m S x *
        ((x - m) ⬝ᵥ ((S⁻¹ * S' * S⁻¹) *ᵥ (x - m)) - (S⁻¹ * S').trace) := by
  have hsymm : S⁻¹.IsSymm := by
    change S⁻¹ᵀ = S⁻¹
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_pd.isHermitian.inv
  have hinner_fun : ∀ α β : ι, coordPartial β (fun y ↦ S' α β * gaussDensityCoord m S y) =
      fun y ↦ (-S' α β * gaussDensityCoord m S y) * (S⁻¹ *ᵥ (y - m)) β := fun α β ↦ by
    funext y
    rw [coordPartial_const_mul_at β (S' α β) (gaussDensityCoord m S) y,
      coordPartial_gaussDensityCoord hS_pd m y β]
    ring
  have hp_diff : ∀ α : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ gaussDensityCoord m S (Function.update x α t)) (x α) := fun α ↦
    ((contDiff_gaussDensityCoord m S).differentiable (by simp)
      |>.comp (differentiable_update_coord x α)).differentiableAt
  have hw_diff : ∀ α β : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ (S⁻¹ *ᵥ (Function.update x α t - m)) β) (x α) := fun α β ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    by_cases hj : j = α
    · subst hj
      have h : (fun t : ℝ ↦ S⁻¹ β j * (Function.update x j t j - m j)) =
          fun t : ℝ ↦ S⁻¹ β j * (t - m j) := funext fun t ↦ by simp
      rw [h]
      exact (differentiableAt_id.sub (differentiableAt_const (m j))).const_mul _
    · have h : (fun t : ℝ ↦ S⁻¹ β j * (Function.update x α t j - m j)) =
          fun _ : ℝ ↦ S⁻¹ β j * (x j - m j) := funext fun t ↦ by simp [hj]
      rw [h]
      exact differentiableAt_const _
  have hw_partial : ∀ α β : ι,
      coordPartial α (fun y ↦ (S⁻¹ *ᵥ (y - m)) β) x = S⁻¹ β α := fun α β ↦ by
    rw [coordPartial_eq_deriv_update]
    have hterm : ∀ j : ι, HasDerivAt (fun t : ℝ ↦ S⁻¹ β j * (Function.update x α t j - m j))
        (if j = α then S⁻¹ β α else 0) (x α) := fun j ↦ by
      by_cases hj : j = α
      · subst hj
        have h : (fun t : ℝ ↦ S⁻¹ β j * (Function.update x j t j - m j)) =
            fun t : ℝ ↦ S⁻¹ β j * (t - m j) := funext fun t ↦ by simp
        rw [h]
        simp only [ite_true]
        exact ((hasDerivAt_id (x j)).sub (hasDerivAt_const (x j) (m j))).const_mul (S⁻¹ β j)
          |>.congr_deriv (by simp)
      · have h : (fun t : ℝ ↦ S⁻¹ β j * (Function.update x α t j - m j)) =
            fun _ : ℝ ↦ S⁻¹ β j * (x j - m j) := funext fun t ↦ by simp [hj]
        rw [h]
        simp only [hj, ite_false]
        exact hasDerivAt_const (x α) (S⁻¹ β j * (x j - m j))
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : ι, S⁻¹ β j * (Function.update x α t j - m j))
        (∑ j : ι, if j = α then S⁻¹ β α else 0) (x α) :=
      HasDerivAt.fun_sum fun j _ ↦ hterm j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_ite_eq'] using hsum.deriv
  have hsecond : ∀ α β : ι,
      coordPartial α (coordPartial β (fun y ↦ S' α β * gaussDensityCoord m S y)) x =
        gaussDensityCoord m S x *
          (S' α β * ((S⁻¹ *ᵥ (x - m)) α * (S⁻¹ *ᵥ (x - m)) β - S⁻¹ β α)) := fun α β ↦ by
    rw [hinner_fun α β]
    have hleft_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ -S' α β * gaussDensityCoord m S (Function.update x α t)) (x α) :=
      (hp_diff α).const_mul (-S' α β)
    rw [coordPartial_mul_at α hleft_diff (hw_diff α β),
      coordPartial_const_mul_at α (-S' α β) (gaussDensityCoord m S) x,
      coordPartial_gaussDensityCoord hS_pd m x α, hw_partial α β]
    ring
  simp_rw [hsecond, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have hquad : ∑ α : ι, ∑ β : ι, S' α β * ((S⁻¹ *ᵥ (x - m)) α * (S⁻¹ *ᵥ (x - m)) β) =
      (x - m) ⬝ᵥ ((S⁻¹ * S' * S⁻¹) *ᵥ (x - m)) := by
    let u : ι → ℝ := S⁻¹ *ᵥ (x - m)
    have h1 : ∑ α : ι, ∑ β : ι, S' α β * (u α * u β) = u ⬝ᵥ (S' *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    have hu_eq : u = (x - m) ᵥ* S⁻¹ := by
      calc u = S⁻¹ᵀ *ᵥ (x - m) := by dsimp only [u]; rw [hsymm.eq]
        _ = (x - m) ᵥ* S⁻¹ := Matrix.mulVec_transpose _ _
    have h2 : u ⬝ᵥ (S' *ᵥ u) = (x - m) ⬝ᵥ ((S⁻¹ * S' * S⁻¹) *ᵥ (x - m)) := by
      calc u ⬝ᵥ (S' *ᵥ u)
          = ((x - m) ᵥ* S⁻¹) ⬝ᵥ (S' *ᵥ (S⁻¹ *ᵥ (x - m))) := by nth_rw 1 [hu_eq]
        _ = (x - m) ⬝ᵥ (S⁻¹ *ᵥ (S' *ᵥ (S⁻¹ *ᵥ (x - m)))) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (x - m) ⬝ᵥ ((S⁻¹ * S' * S⁻¹) *ᵥ (x - m)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact h1.trans h2
  have htr : ∑ α : ι, ∑ β : ι, S' α β * S⁻¹ β α = (S⁻¹ * S').trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hquad, htr]
  ring

/-- **Corrected Proposition 2 (`\label{FPequationflowpath}`, L818–859)**:
a differentiable Gaussian probability path `p_t(x) = \mathcal{N}(x; m_t, \Sigma_t)` satisfies
`\partial_t p_t(x) = (\mathcal{L}^*_{\dot{m}_t, \dot{\Sigma}_t} p_t)(x) =
-\nabla\cdot(\dot{m}_t p_t(x)) +
\frac{1}{2}\sum_{q,r}\partial_q\partial_r(\dot{\Sigma}_{t,qr} p_t(x))`. -/
theorem fokkerPlanckOperator_gaussDensityCoord {m : ℝ → ι → ℝ} {m' : ι → ℝ}
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t : ℝ}
    (hm : HasDerivAt m m' t) (hS : HasDerivAt S S' t) (hS_pd : (S t).PosDef) (x : ι → ℝ) :
    deriv (fun s ↦ gaussDensityCoord (m s) (S s) x) t =
      ProbabilityTheory.fokkerPlanckOperator (fun _ ↦ m') (fun _ ↦ S')
        (gaussDensityCoord (m t) (S t)) x := by
  rw [(hasDerivAt_gaussDensityCoord hm hS hS_pd x).deriv,
    ProbabilityTheory.fokkerPlanckOperator_apply,
    driftTerm_gaussDensityCoord hS_pd (m t) m' x,
    diffusionTerm_gaussDensityCoord hS_pd (m t) S' x]
  ring

/-- **Erratum witness (L829 & L864 sign typo)**: `CDC-FM_iclr.tex` L829 and L864 write
`+\nabla\cdot(\dot{m}_t p_t)` instead of `-\nabla\cdot(\dot{m}_t p_t)`. For the 1D CDC-FM
conditional Gaussian path with `Γ = 1`, `m_t = t`, `S_t = cdcCondCov 1 t = 1` at `t = 0`, `x = 1`,
the actual time derivative is `+p_0(1)` whereas the paper's signed RHS gives `-p_0(1) ≠ +p_0(1)`. -/
theorem erratum_prop2_drift_sign_counterexample :
    let m : ℝ → Fin 1 → ℝ := fun s _ ↦ s
    let m' : Fin 1 → ℝ := fun _ ↦ 1
    let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := cdcCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let S' : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x : Fin 1 → ℝ := fun _ ↦ 1
    HasDerivAt m m' 0 ∧ HasDerivAt S S' 0 ∧ (S 0).PosDef ∧
      deriv (fun s ↦ gaussDensityCoord (m s) (S s) x) 0 ≠
        (∑ α : Fin 1, coordPartial α (fun y ↦ m' α * gaussDensityCoord (m 0) (S 0) y) x) +
          (1 / 2 : ℝ) * ∑ α : Fin 1, ∑ β : Fin 1,
            coordPartial α
              (coordPartial β (fun y ↦ S' α β * gaussDensityCoord (m 0) (S 0) y)) x := by
  intro m m' S S' x
  have hm : HasDerivAt m m' 0 :=
    hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id (0 : ℝ)
  have hS_eq : S = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext s
    simp only [S, cdcCondCov_def, cdcSqrtFactor_def, CFC.sqrt_one]
    have hfac : (1 - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + s • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        1 := by
      rw [← add_smul]
      simp
    rw [hfac, Matrix.mul_one]
  have hS : HasDerivAt S S' 0 := by
    rw [hS_eq]
    exact hasDerivAt_const_matrix (0 : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS_pd : (S 0).PosDef := by
    rw [hS_eq]
    exact Matrix.PosDef.one
  refine ⟨hm, hS, hS_pd, ?_⟩
  have hderiv : deriv (fun s ↦ gaussDensityCoord (m s) (S s) x) 0 =
      gaussDensityCoord (m 0) (S 0) x := by
    rw [(hasDerivAt_gaussDensityCoord hm hS hS_pd x).deriv, hS_eq]
    simp [S', m, m', x, dotProduct, Matrix.mulVec]
  have hp_rhs :
      (∑ α : Fin 1, coordPartial α (fun y ↦ m' α * gaussDensityCoord (m 0) (S 0) y) x) +
        (1 / 2 : ℝ) * ∑ α : Fin 1, ∑ β : Fin 1,
          coordPartial α (coordPartial β (fun y ↦ S' α β * gaussDensityCoord (m 0) (S 0) y)) x =
      -gaussDensityCoord (m 0) (S 0) x := by
    have hdrift :
        ∑ α : Fin 1, coordPartial α (fun y ↦ m' α * gaussDensityCoord (m 0) (S 0) y) x =
          -gaussDensityCoord (m 0) (S 0) x := by
      have hd := driftTerm_gaussDensityCoord hS_pd (m 0) m' x
      have hd' : ∑ α : Fin 1, coordPartial α (fun y ↦ m' α * gaussDensityCoord (m 0) (S 0) y) x =
          -(gaussDensityCoord (m 0) (S 0) x * (m' ⬝ᵥ ((S 0)⁻¹ *ᵥ (x - m 0)))) := by
        linarith
      rw [hd', hS_eq]
      simp [m, m', x, dotProduct, Matrix.mulVec]
    have hdiff :
        (1 / 2 : ℝ) * ∑ α : Fin 1, ∑ β : Fin 1,
          coordPartial α (coordPartial β (fun y ↦ S' α β * gaussDensityCoord (m 0) (S 0) y)) x =
          0 := by
      have hS'_zero : S' = 0 := rfl
      have hcp0 : ∀ α : Fin 1, coordPartial α (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
        fun α ↦ funext fun y ↦ coordPartial_const α 0 y
      simp only [hS'_zero, Matrix.zero_apply, zero_mul, hcp0, coordPartial_const,
        Finset.sum_const_zero, mul_zero]
    rw [hdrift, hdiff, add_zero]
  have hpos : 0 < gaussDensityCoord (m 0) (S 0) x := gaussDensityCoord_pos hS_pd.det_pos (m 0) x
  rw [hderiv, hp_rhs]
  linarith

end FokkerPlanckProp2

/-! ### 3. CDC-FM Conditional Derivatives and Missing Factor `2` Erratum -/

section CdcConditionalDerivatives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact time derivative of `cdcSqrtFactor Γ s = (1 - s) • 1 + s • CFC.sqrt Γ`. -/
theorem hasDerivAt_cdcSqrtFactor (Γ : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (cdcSqrtFactor Γ) (CFC.sqrt Γ - 1) t := by
  rw [hasDerivAt_matrix_iff_entrywise_gen]
  intro i j
  have heq : (fun s ↦ cdcSqrtFactor Γ s i j) =
      fun s ↦ (1 - s) * (1 : Matrix ι ι ℝ) i j + s * CFC.sqrt Γ i j := by
    funext s
    rw [cdcSqrtFactor_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (1 : Matrix ι ι ℝ) i j)
      ((-1 : ℝ) * (1 : Matrix ι ι ℝ) i j) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const _).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ s * CFC.sqrt Γ i j) (CFC.sqrt Γ i j) t :=
    ((hasDerivAt_id t).mul_const _).congr_deriv (by simp)
  refine (h1.add h2).congr_deriv ?_
  simp only [Matrix.sub_apply]
  ring

/-- **Corrected CDC-FM covariance time derivative (L871)**:
`\dot{\Sigma}_t^\Gamma = 2 \bigl[(1 - t)\mathbf{I} + t \widehat{\mathbf{\Gamma}}^{1/2}\bigr]
(\widehat{\mathbf{\Gamma}}^{1/2} - \mathbf{I})`. -/
theorem hasDerivAt_cdcCondCov (Γ : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (cdcCondCov Γ) ((2 : ℝ) • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1))) t := by
  have heq : cdcCondCov Γ = fun s ↦ cdcSqrtFactor Γ s * cdcSqrtFactor Γ s := by
    funext s; exact cdcCondCov_def Γ s
  have hmul := hasDerivAt_matrix_mul_gen (hasDerivAt_cdcSqrtFactor Γ t)
    (hasDerivAt_cdcSqrtFactor Γ t)
  have hcomm : (CFC.sqrt Γ - 1) * cdcSqrtFactor Γ t = cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1) := by
    rw [cdcSqrtFactor_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  rw [heq]
  rw [hcomm, ← two_smul ℝ] at hmul
  exact hmul

/-- **CDC-FM conditional Fokker–Planck equation**: for `t ∈ [0, 1)`, the CDC-FM conditional
Gaussian density satisfies the Fokker–Planck PDE with drift `x₁` and diffusion tensor
`2 • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1))`. -/
theorem cdcCondCov_fokkerPlanck (Γ : Matrix ι ι ℝ) (x₁ : ι → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ι → ℝ) :
    deriv (fun s ↦ gaussDensityCoord (fun i ↦ s * x₁ i) (cdcCondCov Γ s) x) t =
      ProbabilityTheory.fokkerPlanckOperator (fun _ ↦ x₁)
        (fun _ ↦ (2 : ℝ) • (cdcSqrtFactor Γ t * (CFC.sqrt Γ - 1)))
        (gaussDensityCoord (fun i ↦ t * x₁ i) (cdcCondCov Γ t)) x := by
  have hm : HasDerivAt (fun s i ↦ s * x₁ i) x₁ t :=
    hasDerivAt_pi.mpr fun i ↦ ((hasDerivAt_id t).mul_const (x₁ i)).congr_deriv (by simp)
  exact fokkerPlanckOperator_gaussDensityCoord hm (hasDerivAt_cdcCondCov Γ t)
    (posDef_cdcCondCov_of_mem_Ico Γ ht0 ht1) x

/-- **Erratum witness (L871 missing factor `2`)**: for `Γ = 4 • 1` on `Fin 1` at `t = 0`,
`Γ.PosDef` holds and `deriv (cdcCondCov Γ) 0 = 2 • 1`, whereas the paper's formula
`cdcSqrtFactor Γ 0 * (CFC.sqrt Γ - 1)` evaluates to `1 ≠ 2 • 1`. -/
theorem erratum_cdc_cov_deriv_factor_two_counterexample :
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Γ.PosDef ∧ deriv (cdcCondCov Γ) 0 ≠ cdcSqrtFactor Γ 0 * (CFC.sqrt Γ - 1) := by
  intro Γ
  have hΓ_pd : Γ.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hsqrt : CFC.sqrt Γ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hsq : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 = Γ := by
      rw [sq, smul_mul_smul_comm, mul_one]
      norm_num [Γ]
    have hnn : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2))
    rw [← hsq, CFC.sqrt_sq _ hnn]
  refine ⟨hΓ_pd, ?_⟩
  rw [hasDerivAt_deriv_tvs (hasDerivAt_cdcCondCov Γ 0), cdcSqrtFactor_zero, Matrix.one_mul, hsqrt]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  norm_num at h00

end CdcConditionalDerivatives

/-! ### 4. Bayes Marginalization and Conditional Expectation (`\ref{eq:diffusion}`, L875–884) -/

section BayesMarginalization

/-- Joint probability measure on `E₁ × E₂` induced by prior `ν` on `E₁` and conditional
densities `k : E₁ → E₂ → ℝ` with respect to reference measure `μ` on `E₂`. -/
def bayesJointMeasure {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (ν : Measure E₁) (μ : Measure E₂) (k : E₁ → E₂ → ℝ) : Measure (E₁ × E₂) :=
  (ν.prod μ).withDensity (fun z ↦ ENNReal.ofReal (k z.1 z.2))

theorem bayesJointMeasure_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (ν : Measure E₁) (μ : Measure E₂) (k : E₁ → E₂ → ℝ) :
    bayesJointMeasure ν μ k = (ν.prod μ).withDensity (fun z ↦ ENNReal.ofReal (k z.1 z.2)) := by
  rw [bayesJointMeasure]

/-- `bayesJointMeasure ν μ k` is a probability measure when `ν` is a probability measure and each
conditional density `k x₁` integrates to `1` against `μ`. -/
theorem isProbabilityMeasure_bayesJointMeasure {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] {ν : Measure E₁} [IsProbabilityMeasure ν]
    {μ : Measure E₂} [SigmaFinite μ] {k : E₁ → E₂ → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (k x₁ x) ∂μ = 1) :
    IsProbabilityMeasure (bayesJointMeasure ν μ k) := by
  refine ⟨?_⟩
  rw [bayesJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hk_meas
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [hk_int1]
  simp

/-- Equivalence between `bayesJointMeasure ν μ k` and the semidirect product `ν ⊗ₘ κ` for any
Markov kernel `κ` with densities `k`. -/
theorem bayesJointMeasure_eq_compProd {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {ν : Measure E₁} [SFinite ν] {μ : Measure E₂} [SigmaFinite μ]
    {k : E₁ → E₂ → ℝ} (hk_meas : Measurable (Function.uncurry k))
    (κ : Kernel E₁ E₂) [IsSFiniteKernel κ]
    (hκ : ∀ x₁, κ x₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (k x₁ x))) :
    ν ⊗ₘ κ = bayesJointMeasure ν μ k := by
  ext s hs
  rw [Measure.compProd_apply hs, bayesJointMeasure_def, withDensity_apply _ hs]
  have hm_k : Measurable (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hk_meas
  have hm_ind : Measurable (s.indicator (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2))) :=
    hm_k.indicator hs
  rw [← lintegral_indicator hs, lintegral_prod _ hm_ind.aemeasurable]
  refine lintegral_congr fun x₁ ↦ ?_
  rw [hκ x₁, withDensity_apply _ (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hz : (x₁, x) ∈ s <;> simp [hz]

/-- Marginal density representation of the second coordinate under `bayesJointMeasure ν μ k`. -/
theorem map_snd_bayesJointMeasure {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {ν : Measure E₁} [IsProbabilityMeasure ν] {μ : Measure E₂} [SigmaFinite μ]
    {k : E₁ → E₂ → ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_nn : ∀ x₁ x, 0 ≤ k x₁ x) (hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (k x₁ x) ∂μ = 1) :
    (bayesJointMeasure ν μ k).map Prod.snd =
      μ.withDensity (fun x ↦ ENNReal.ofReal (∫ x₁, k x₁ x ∂ν)) := by
  let q : E₂ → ℝ≥0∞ := fun x ↦ ∫⁻ x₁, ENNReal.ofReal (k x₁ x) ∂ν
  have hm_k : Measurable (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hk_meas
  have hq_meas : Measurable q := Measurable.lintegral_prod_left hm_k
  have hmap_q : (bayesJointMeasure ν μ k).map Prod.snd = μ.withDensity q := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, bayesJointMeasure_def,
      withDensity_apply _ (hs.preimage measurable_snd), withDensity_apply _ hs]
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set E₁) ×ˢ s := by ext z; simp
    rw [hpre, setLIntegral_prod _ (hm_k.aemeasurable.mono_measure Measure.restrict_le_self),
      Measure.restrict_univ]
    have hlind : (∫⁻ x₁, ∫⁻ x in s, ENNReal.ofReal (k x₁ x) ∂μ ∂ν) =
        ∫⁻ x₁, ∫⁻ x, s.indicator (fun x ↦ ENNReal.ofReal (k x₁ x)) x ∂μ ∂ν :=
      lintegral_congr fun x₁ ↦ (lintegral_indicator (f := fun x ↦ ENNReal.ofReal (k x₁ x)) hs).symm
    have hind_meas : Measurable
        (fun p : E₁ × E₂ ↦ s.indicator (fun x ↦ ENNReal.ofReal (k p.1 x)) p.2) :=
      hm_k.indicator (hs.preimage measurable_snd)
    rw [hlind, ← lintegral_prod _ hind_meas.aemeasurable,
      lintegral_prod_symm' _ hind_meas, ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s
    · simp [hx, q]
    · simp [hx]
  have hq_univ : ∫⁻ x, q x ∂μ = 1 := by
    have hu := congrArg (fun m : Measure E₂ ↦ m Set.univ) hmap_q
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    have hProb : IsProbabilityMeasure (bayesJointMeasure ν μ k) :=
      isProbabilityMeasure_bayesJointMeasure hk_meas hk_int1
    have hp := @IsProbabilityMeasure.measure_univ _ _ (bayesJointMeasure ν μ k) hProb
    rw [← hu, hp]
  have hq_lt : ∀ᵐ x ∂μ, q x < ⊤ := ae_lt_top hq_meas (by rw [hq_univ]; exact ENNReal.one_ne_top)
  have hae : q =ᵐ[μ] fun x ↦ ENNReal.ofReal (∫ x₁, k x₁ x ∂ν) := by
    filter_upwards [hq_lt] with x hx
    have hmx : Measurable (fun x₁ ↦ k x₁ x) := hk_meas.comp measurable_prodMk_right
    have hint : Integrable (fun x₁ ↦ k x₁ x) ν :=
      ⟨hmx.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x₁ ↦ hk_nn x₁ x)]
        exact hx⟩
    dsimp only [q]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x₁ ↦ hk_nn x₁ x)]
  rw [hmap_q, withDensity_congr_ae hae]

/-- **Bayes marginalization (`\ref{eq:diffusion}`, L875–884)** for Banach-space observables:
under the joint probability law `P = bayesJointMeasure ν μ k`,
`P[F ∘ Prod.fst | X_t]` is `P`-a.e. equal to `x ↦ ∫ x₁, F x₁ ∂condDistrib Prod.fst Prod.snd P x`,
and for `μ`-a.e. `x`,
`(∫ x₁, k x₁ x ∂ν) • ∫ x₁, F x₁ ∂condDistrib Prod.fst Prod.snd P x = ∫ x₁, k x₁ x • F x₁ ∂ν`. -/
theorem bayes_condExp_density_smul_eq {E₁ E₂ V : Type*} [MeasurableSpace E₁]
    [StandardBorelSpace E₁] [Nonempty E₁] [MeasurableSpace E₂]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ν : Measure E₁} [IsProbabilityMeasure ν] {μ : Measure E₂} [SigmaFinite μ]
    {k : E₁ → E₂ → ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_nn : ∀ x₁ x, 0 ≤ k x₁ x) (hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (k x₁ x) ∂μ = 1)
    {P : Measure (E₁ × E₂)} [IsProbabilityMeasure P] (hP : P = bayesJointMeasure ν μ k)
    {F : E₁ → V} (hF_meas : StronglyMeasurable F) (hF_int : Integrable F ν) :
    (P[fun z ↦ F z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
        fun z ↦ ∫ x₁, F x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P z.2)) ∧
      ∀ᵐ x ∂μ, (∫ x₁, k x₁ x ∂ν) •
          (∫ x₁, F x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P x)) =
        ∫ x₁, k x₁ x • F x₁ ∂ν := by
  have hm_k : Measurable (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp hk_meas
  have hmap_fst : P.map Prod.fst = ν := by
    ext s hs
    rw [hP, Measure.map_apply measurable_fst hs, bayesJointMeasure_def,
      withDensity_apply _ (hs.preimage measurable_fst)]
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set E₂) := by ext z; simp
    rw [hpre, setLIntegral_prod _ (hm_k.aemeasurable.mono_measure Measure.restrict_le_self),
      Measure.restrict_univ]
    simp_rw [hk_int1]
    simp
  have hF_P_int : Integrable (fun z : E₁ × E₂ ↦ F z.1) P := by
    refine (integrable_map_measure hF_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
    rwa [hmap_fst]
  have hcond : P[fun z ↦ F z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
      fun z ↦ ∫ x₁, F x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P z.2) :=
    ProbabilityTheory.condExp_ae_eq_integral_condDistrib measurable_snd
      measurable_fst.aemeasurable hF_meas hF_P_int
  refine ⟨hcond, ?_⟩
  let p : E₂ → ℝ := fun x ↦ ∫ x₁, k x₁ x ∂ν
  let condMean : E₂ → V := fun x ↦ ∫ x₁, F x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P x)
  have hmap_snd : P.map Prod.snd = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    rw [hP]; exact map_snd_bayesJointMeasure hk_meas hk_nn hk_int1
  have hsm_cond : StronglyMeasurable condMean :=
    (hF_meas.comp_measurable measurable_snd).integral_condDistrib
  have hint_cond_map : Integrable condMean (P.map Prod.snd) := by
    have hswap : Integrable (fun q : E₂ × E₁ ↦ F q.2) (P.map fun z : E₁ × E₂ ↦ (z.2, z.1)) :=
      (integrable_map_measure (hF_meas.comp_measurable measurable_snd).aestronglyMeasurable
        (measurable_snd.prodMk measurable_fst).aemeasurable).mpr hF_P_int
    dsimp only [condMean]
    exact hswap.integral_condDistrib_map measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hp_meas : Measurable p :=
    (hk_meas.stronglyMeasurable.integral_prod_left).measurable
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ integral_nonneg fun x₁ ↦ hk_nn x₁ x
  have hint_lhs : Integrable (fun x ↦ p x • condMean x) μ := by
    refine ⟨(hp_meas.stronglyMeasurable.smul hsm_cond).aestronglyMeasurable, ?_⟩
    have hnorm : (∫⁻ x, ‖p x • condMean x‖ₑ ∂μ) = ∫⁻ x, ‖condMean x‖ₑ ∂(P.map Prod.snd) := by
      rw [hmap_snd, lintegral_withDensity_eq_lintegral_mul _ hp_meas.ennreal_ofReal
        (continuous_eNorm.comp_stronglyMeasurable hsm_cond).measurable]
      refine lintegral_congr fun x ↦ ?_
      rw [Pi.mul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hp_nn x)]
    rw [hasFiniteIntegral_iff_eNorm, hnorm]
    exact hint_cond_map.2
  have hkF_int : Integrable (fun z : E₁ × E₂ ↦ k z.1 z.2 • F z.1) (ν.prod μ) := by
    refine ⟨(hk_meas.stronglyMeasurable.smul
      (hF_meas.comp_measurable measurable_fst)).aestronglyMeasurable, ?_⟩
    have hfin : (∫⁻ z : E₁ × E₂, ‖k z.1 z.2 • F z.1‖ₑ ∂(ν.prod μ)) < (⊤ : ℝ≥0∞) := by
      have heq_enorm : (fun z : E₁ × E₂ ↦ ‖k z.1 z.2 • F z.1‖ₑ) =
          fun z ↦ ENNReal.ofReal (k z.1 z.2) * ‖F z.1‖ₑ := by
        funext z
        rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hk_nn z.1 z.2)]
      have hFn_meas : Measurable (fun x₁ : E₁ ↦ ‖F x₁‖ₑ) :=
        (continuous_eNorm.comp_stronglyMeasurable hF_meas).measurable
      have hm_prod : Measurable (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2) * ‖F z.1‖ₑ) :=
        hm_k.mul (hFn_meas.comp measurable_fst)
      rw [heq_enorm, lintegral_prod (fun z : E₁ × E₂ ↦ ENNReal.ofReal (k z.1 z.2) * ‖F z.1‖ₑ)
        hm_prod.aemeasurable]
      have hinner : (∫⁻ x₁ : E₁, ∫⁻ x₂ : E₂, ENNReal.ofReal (k x₁ x₂) * ‖F x₁‖ₑ ∂μ ∂ν) =
          ∫⁻ x₁ : E₁, ‖F x₁‖ₑ ∂ν := by
        refine lintegral_congr fun x₁ ↦ ?_
        have hk_x₁ : Measurable (fun x₂ ↦ ENNReal.ofReal (k x₁ x₂)) :=
          hm_k.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hk_x₁, hk_int1 x₁, one_mul]
      rw [hinner]
      exact hF_int.2
    exact hfin
  have hint_rhs : Integrable (fun x ↦ ∫ x₁, k x₁ x • F x₁ ∂ν) μ :=
    hkF_int.integral_prod_right
  refine MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq _ _ hint_lhs hint_rhs ?_
  intro s hs _
  have hs_comap : MeasurableSet[MeasurableSpace.comap (Prod.snd : E₁ × E₂ → E₂) inferInstance]
      ((Prod.snd : E₁ × E₂ → E₂) ⁻¹' s) :=
    ⟨s, hs, rfl⟩
  have hce := MeasureTheory.setIntegral_condExp
    (m := MeasurableSpace.comap (Prod.snd : E₁ × E₂ → E₂) inferInstance)
    (MeasurableSpace.comap_le_iff_le_map.mpr (fun _ ht ↦ measurable_snd ht)) hF_P_int hs_comap
  have hlhs : ∫ z in Prod.snd ⁻¹' s,
      (P[fun z ↦ F z.1 | MeasurableSpace.comap Prod.snd inferInstance]) z ∂P =
      ∫ x in s, p x • condMean x ∂μ := by
    rw [setIntegral_congr_ae (hs.preimage measurable_snd) (hcond.mono fun z hz _ ↦ hz),
      ← setIntegral_map hs hsm_cond.aestronglyMeasurable measurable_snd.aemeasurable,
      hmap_snd, setIntegral_withDensity_eq_setIntegral_toReal_smul hp_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) condMean hs]
    refine setIntegral_congr_fun hs fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hp_nn x)]
  dsimp only [p, condMean] at hlhs
  have hrhs : ∫ z in Prod.snd ⁻¹' s, F z.1 ∂P = ∫ x in s, ∫ x₁, k x₁ x • F x₁ ∂ν ∂μ := by
    have hpre : Prod.snd ⁻¹' s = (Set.univ : Set E₁) ×ˢ s := by ext z; simp
    rw [hpre, hP, bayesJointMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul hm_k
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun z ↦ F z.1)
      (MeasurableSet.univ.prod hs)]
    have htoReal : ∀ z : E₁ × E₂, (ENNReal.ofReal (k z.1 z.2)).toReal • F z.1 = k z.1 z.2 • F z.1 :=
      fun z ↦ by rw [ENNReal.toReal_ofReal (hk_nn z.1 z.2)]
    simp_rw [htoReal]
    have hswap : ∫ z in (Set.univ : Set E₁) ×ˢ s, k z.1 z.2 • F z.1 ∂(ν.prod μ) =
        ∫ z in s ×ˢ (Set.univ : Set E₁), k z.2 z.1 • F z.2 ∂(μ.prod ν) :=
      (setIntegral_prod_swap (Set.univ : Set E₁) s (fun z : E₁ × E₂ ↦ k z.1 z.2 • F z.1)).symm
    have hkF_swap : Integrable (fun z : E₂ × E₁ ↦ k z.2 z.1 • F z.2) (μ.prod ν) :=
      hkF_int.swap
    rw [hswap, setIntegral_prod _ hkF_swap.integrableOn]
    simp_rw [Measure.restrict_univ]
  rw [← hlhs, hce, hrhs]

/-- **Bayes marginalization (`\ref{eq:diffusion}`, L884)** for real-valued observables:
`\int F(x_1) k(x_1, x)\,\nu(\mathrm{d}x_1) = p(x)\,\mathbb{E}[F(X_1) \mid X = x]`
for `μ`-a.e. `x`. -/
theorem bayes_condExp_density_eq {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [StandardBorelSpace E₁] [Nonempty E₁] [MeasurableSpace E₂]
    {ν : Measure E₁} [IsProbabilityMeasure ν] {μ : Measure E₂} [SigmaFinite μ]
    {k : E₁ → E₂ → ℝ} (hk_meas : Measurable (Function.uncurry k))
    (hk_nn : ∀ x₁ x, 0 ≤ k x₁ x) (hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (k x₁ x) ∂μ = 1)
    {P : Measure (E₁ × E₂)} [IsProbabilityMeasure P] (hP : P = bayesJointMeasure ν μ k)
    {F : E₁ → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F ν) :
    ∀ᵐ x ∂μ, ∫ x₁, F x₁ * k x₁ x ∂ν =
      (∫ x₁, k x₁ x ∂ν) *
        (∫ x₁, F x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P x)) := by
  have hsm := (bayes_condExp_density_smul_eq hk_meas hk_nn hk_int1 hP hF_meas.stronglyMeasurable
    hF_int).2
  filter_upwards [hsm] with x hx
  simp only [smul_eq_mul] at hx
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ mul_comm _ _), ← hx]

/-- Lebesgue integral of `gaussDensityCoord m S` over `ι → ℝ` equals `1` whenever `S.PosDef`. -/
theorem lintegral_gaussDensityCoord_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫⁻ x : ι → ℝ, ENNReal.ofReal (gaussDensityCoord m S x) ∂volume = 1 := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) volume volume :=
    PiLp.volume_preserving_toLp ι
  have hmeas : Measurable (fun y : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 m) S y) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF _ _
  have h1 : ∫⁻ y : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 m) S y ∂volume = 1 := by
    have hwd := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ μ Set.univ)
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hS (WithLp.toLp 2 m))
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hwd
    exact hwd.symm
  have hcomp : ∀ x : ι → ℝ, ENNReal.ofReal (gaussDensityCoord m S x) =
      TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 m) S (WithLp.toLp 2 x) :=
    fun x ↦ by rw [TauCeti.Probability.multivariateGaussianPDF_def, gaussDensityCoord_apply]
  simp_rw [hcomp]
  exact (hmp.lintegral_comp hmeas).trans h1

/-- **CDC-FM Bayes marginalization specialization (`\ref{eq:diffusion}`, L875–884)**:
for `t ∈ [0, 1)` and measurable `Γ : (ι → ℝ) → Matrix ι ι ℝ`, the conditional expectation
`u_t(x) = \mathbb{E}_\nu[F(X_1) \mid X_t = x]` satisfies
`\mathbb{E}_\nu[F(X_1) \mid X_t = x] = p_t(x)^{-1} \cdot \int F(x_1) p_t(x \mid x_1)\,\nu(dx_1)`
with strictly positive marginal density `p_t(x) > 0` for `volume`-a.e. `x`. -/
theorem bayes_condExp_cdcCondCov_eq {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (Γ : (ι → ℝ) → Matrix ι ι ℝ) (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {F : (ι → ℝ) → V} (hF_meas : StronglyMeasurable F) (hF_int : Integrable F ν) :
    let k : (ι → ℝ) → (ι → ℝ) → ℝ :=
      fun x₁ x ↦ gaussDensityCoord (fun i ↦ t * x₁ i) (cdcCondCov (Γ x₁) t) x
    let P := bayesJointMeasure ν volume k
    let p : (ι → ℝ) → ℝ := fun x ↦ ∫ x₁, k x₁ x ∂ν
    IsProbabilityMeasure P ∧
      ∃ condMean : (ι → ℝ) → V, StronglyMeasurable condMean ∧
        (P[fun z ↦ F z.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun z ↦ condMean z.2) ∧
        ∀ᵐ x ∂volume, 0 < p x ∧ condMean x = (p x)⁻¹ • ∫ x₁, k x₁ x • F x₁ ∂ν := by
  intro k P p
  have hsqrtm : Measurable (fun x₁ ↦ CFC.sqrt (Γ x₁)) := Matrix.measurable_cfc_sqrt.comp hΓm
  have hfacm : Measurable (fun x₁ ↦ cdcSqrtFactor (Γ x₁) t) := by
    have heq : (fun x₁ ↦ cdcSqrtFactor (Γ x₁) t) =
        fun x₁ ↦ (1 - t) • (1 : Matrix ι ι ℝ) + t • CFC.sqrt (Γ x₁) := by
      funext x₁; exact cdcSqrtFactor_def (Γ x₁) t
    rw [heq]
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    have h1 : Measurable (fun _ : ι → ℝ ↦ ((1 - t) • (1 : Matrix ι ι ℝ)) i j) := measurable_const
    have h2 : Measurable (fun x₁ ↦ (t • CFC.sqrt (Γ x₁)) i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp hsqrtm).const_mul t
    exact h1.add h2
  have hcovm : Measurable (fun x₁ ↦ cdcCondCov (Γ x₁) t) := by
    have heq : (fun x₁ ↦ cdcCondCov (Γ x₁) t) =
        fun x₁ ↦ cdcSqrtFactor (Γ x₁) t * cdcSqrtFactor (Γ x₁) t := by
      funext x₁; exact cdcCondCov_def (Γ x₁) t
    rw [heq]
    refine Measurable.of_eval_matrix _ fun i j ↦ Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := l)).comp hfacm).mul
      ((Matrix.measurable_apply (i := l) (j := j)).comp hfacm)
  have hk_meas : Measurable (Function.uncurry k) := by
    have heq : Function.uncurry k = fun q : (ι → ℝ) × (ι → ℝ) ↦
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (cdcCondCov (Γ q.1) t).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            (q.2 i - t * q.1 i) * (cdcCondCov (Γ q.1) t)⁻¹ i j * (q.2 j - t * q.1 j)) := by
      funext q
      dsimp only [k]
      rw [Function.uncurry_apply_pair, gaussDensityCoord_eq_formula]
      congr 2
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    have hdetm : Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) t).det) :=
      continuous_id.matrix_det.measurable.comp hcovm
    have hinvm : Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) t)⁻¹) := by
      have heq_inv : (fun x₁ ↦ (cdcCondCov (Γ x₁) t)⁻¹) =
          fun x₁ ↦ ((cdcCondCov (Γ x₁) t).det)⁻¹ • (cdcCondCov (Γ x₁) t).adjugate := by
        funext x₁
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq_inv]
      have hadjm : Measurable (fun x₁ ↦ (cdcCondCov (Γ x₁) t).adjugate) :=
        (Continuous.matrix_adjugate continuous_id).measurable.comp hcovm
      refine Measurable.of_eval_matrix _ fun i j ↦ ?_
      exact (hdetm.inv).mul ((Matrix.measurable_apply (i := i) (j := j)).comp hadjm)
    refine (measurable_const.mul ((hdetm.comp measurable_fst).pow_const _)).mul
      (Real.measurable_exp.comp (measurable_const.mul ?_))
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hdiff_i : Measurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ q.2 i - t * q.1 i) :=
      ((measurable_pi_apply i).comp measurable_snd).sub
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
    have hdiff_j : Measurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ q.2 j - t * q.1 j) :=
      ((measurable_pi_apply j).comp measurable_snd).sub
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst))
    exact (hdiff_i.mul ((Matrix.measurable_apply (i := i) (j := j)).comp
      (hinvm.comp measurable_fst))).mul hdiff_j
  have hk_pos : ∀ x₁ x, 0 < k x₁ x := fun x₁ x ↦
    gaussDensityCoord_pos (posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1).det_pos _ x
  have hk_nn : ∀ x₁ x, 0 ≤ k x₁ x := fun x₁ x ↦ (hk_pos x₁ x).le
  have hk_int1 : ∀ x₁, ∫⁻ x, ENNReal.ofReal (k x₁ x) ∂volume = 1 := fun x₁ ↦
    lintegral_gaussDensityCoord_eq_one (fun i ↦ t * x₁ i)
      (posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1)
  have hProb : IsProbabilityMeasure P := isProbabilityMeasure_bayesJointMeasure hk_meas hk_int1
  refine ⟨hProb, ?_⟩
  let condMean : (ι → ℝ) → V := fun x ↦
    ∫ x₁, F x₁ ∂(ProbabilityTheory.condDistrib Prod.fst Prod.snd P x)
  have hbayes := @bayes_condExp_density_smul_eq (ι → ℝ) (ι → ℝ) V _ _ _ _ _ _ _ ν _ volume _ k
    hk_meas hk_nn hk_int1 P hProb rfl F hF_meas hF_int
  have hq_meas : Measurable (fun x ↦ ∫⁻ x₁, ENNReal.ofReal (k x₁ x) ∂ν) :=
    Measurable.lintegral_prod_left (ENNReal.measurable_ofReal.comp hk_meas)
  have hq_univ : ∫⁻ x, (∫⁻ x₁, ENNReal.ofReal (k x₁ x) ∂ν) ∂volume = 1 := by
    have hm_k : Measurable (fun z : (ι → ℝ) × (ι → ℝ) ↦ ENNReal.ofReal (k z.1 z.2)) :=
      ENNReal.measurable_ofReal.comp hk_meas
    rw [← lintegral_prod_symm' (fun z : (ι → ℝ) × (ι → ℝ) ↦ ENNReal.ofReal (k z.1 z.2)) hm_k,
      lintegral_prod _ hm_k.aemeasurable]
    simp_rw [hk_int1]
    simp
  have hp_lt : ∀ᵐ x ∂volume, (∫⁻ x₁, ENNReal.ofReal (k x₁ x) ∂ν) < ⊤ :=
    ae_lt_top hq_meas (by rw [hq_univ]; exact ENNReal.one_ne_top)
  refine ⟨condMean, (hF_meas.comp_measurable measurable_snd).integral_condDistrib, hbayes.1, ?_⟩
  filter_upwards [hbayes.2, hp_lt] with x hx hlt
  have hint : Integrable (fun x₁ ↦ k x₁ x) ν :=
    ⟨(hk_meas.comp measurable_prodMk_right).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x₁ ↦ hk_nn x₁ x)]
      exact hlt⟩
  have hp_pos : 0 < p x := by
    refine (integral_pos_iff_support_of_nonneg (fun x₁ ↦ hk_nn x₁ x) hint).2 ?_
    have hsupp : (Function.support fun x₁ ↦ k x₁ x) = Set.univ := by
      ext x₁; simp [(hk_pos x₁ x).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  refine ⟨hp_pos, ?_⟩
  rw [← hx, inv_smul_smul₀ hp_pos.ne']

end BayesMarginalization

/-! ### 5. Dirichlet Form, Carré du Champ, and Missing Factor `1/2` Erratum -/

section DirichletForm

section GradAndForm

/-- Coordinate gradient vector `(coordPartial q f x)_{q ∈ ι}`. -/
def coordGrad {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (q : ι) : ℝ :=
  coordPartial q f x

theorem coordGrad_def {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordGrad f x = fun q ↦ coordPartial q f x := by
  funext q; rw [coordGrad]

@[simp]
theorem coordGrad_apply {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (q : ι) :
    coordGrad f x q = coordPartial q f x := by
  rw [coordGrad]

/-- Dirichlet form `\mathcal{E}(f, g) = \int \Gamma_L(f, g)(x)\,\mu(\mathrm{d}x)` associated
with `ProbabilityTheory.bilinearCarreDuChamp`. -/
def dirichletForm {ι : Type*} (L : ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ) (μ : Measure (ι → ℝ))
    (f g : (ι → ℝ) → ℝ) : ℝ :=
  ∫ x, ProbabilityTheory.bilinearCarreDuChamp L f g x ∂μ

theorem dirichletForm_def {ι : Type*} (L : ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ) (μ : Measure (ι → ℝ))
    (f g : (ι → ℝ) → ℝ) :
    dirichletForm L μ f g = ∫ x, ProbabilityTheory.bilinearCarreDuChamp L f g x ∂μ := by
  rw [dirichletForm]

end GradAndForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second-order linear differential operator
`(L f)(x) = ∑_q b_q(x) ∂_q f(x) + c ∑_{q,r} A_{qr}(x) ∂_q ∂_r f(x)`.
When `c = 1/2`, `L` is the Kolmogorov backward generator adjoint to `L^*` in L810. -/
def secondOrderGenerator (c : ℝ) (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ q : ι, b x q * coordPartial q f x) +
    c * ∑ q : ι, ∑ r : ι, A x q r * coordPartial q (coordPartial r f) x

theorem secondOrderGenerator_def (c : ℝ) (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (f : (ι → ℝ) → ℝ) :
    secondOrderGenerator c b A f = fun x ↦
      (∑ q : ι, b x q * coordPartial q f x) +
        c * ∑ q : ι, ∑ r : ι, A x q r * coordPartial q (coordPartial r f) x := by
  funext x; rw [secondOrderGenerator]

@[simp]
theorem secondOrderGenerator_apply (c : ℝ) (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    secondOrderGenerator c b A f x =
      (∑ q : ι, b x q * coordPartial q f x) +
        c * ∑ q : ι, ∑ r : ι, A x q r * coordPartial q (coordPartial r f) x := by
  rw [secondOrderGenerator]

/-- **Carré du champ of a second-order diffusion generator (`\ref{eq:dirichlet}`)**:
for `f, g ∈ C^2` and symmetric diffusion tensor `A x`,
`\Gamma_L(f, g)(x) = c \cdot \nabla f(x) \cdot (A(x) \nabla g(x))`. -/
theorem bilinearCarreDuChamp_secondOrder (c : ℝ) (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {x : ι → ℝ} (hA : (A x).IsSymm) :
    ProbabilityTheory.bilinearCarreDuChamp (secondOrderGenerator c b A) f g x =
      c * (coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x)) := by
  have hf_diff : Differentiable ℝ f := (hf.of_le (by norm_num)).differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := (hg.of_le (by norm_num)).differentiable one_ne_zero
  have hfp_diff : ∀ r : ι, Differentiable ℝ (coordPartial r f) := fun r ↦ by
    have hcp : coordPartial r f = fun y ↦ fderiv ℝ f y (Pi.single r (1 : ℝ)) := funext fun y ↦ by
      rw [coordPartial_apply]
      exact (hf_diff y).lineDeriv_eq_fderiv
    rw [hcp]
    exact ((hf.fderiv_right (m := (1 : ℕ)) (by norm_cast)).clm_apply contDiff_const).differentiable
      one_ne_zero
  have hgp_diff : ∀ r : ι, Differentiable ℝ (coordPartial r g) := fun r ↦ by
    have hcp : coordPartial r g = fun y ↦ fderiv ℝ g y (Pi.single r (1 : ℝ)) := funext fun y ↦ by
      rw [coordPartial_apply]
      exact (hg_diff y).lineDeriv_eq_fderiv
    rw [hcp]
    exact ((hg.fderiv_right (m := (1 : ℕ)) (by norm_cast)).clm_apply contDiff_const).differentiable
      one_ne_zero
  have hupd_f : ∀ y q, DifferentiableAt ℝ (fun t ↦ f (Function.update y q t)) (y q) := fun y q ↦
    (hf_diff.comp (differentiable_update_coord y q)).differentiableAt
  have hupd_g : ∀ y q, DifferentiableAt ℝ (fun t ↦ g (Function.update y q t)) (y q) := fun y q ↦
    (hg_diff.comp (differentiable_update_coord y q)).differentiableAt
  have hfirst_fun : ∀ r : ι, coordPartial r (f * g) =
      fun y ↦ coordPartial r f y * g y + f y * coordPartial r g y := fun r ↦ by
    funext y
    exact coordPartial_mul_at r (hupd_f y r) (hupd_g y r)
  have hsecond : ∀ q r : ι, coordPartial q (coordPartial r (f * g)) x =
      coordPartial q (coordPartial r f) x * g x + coordPartial r f x * coordPartial q g x +
        (coordPartial q f x * coordPartial r g x + f x * coordPartial q (coordPartial r g) x) :=
    fun q r ↦ by
      rw [hfirst_fun r]
      have hd1 : DifferentiableAt ℝ
          (fun t ↦ coordPartial r f (Function.update x q t) * g (Function.update x q t)) (x q) :=
        (((hfp_diff r).comp (differentiable_update_coord x q)).differentiableAt).mul (hupd_g x q)
      have hd2 : DifferentiableAt ℝ
          (fun t ↦ f (Function.update x q t) * coordPartial r g (Function.update x q t)) (x q) :=
        (hupd_f x q).mul (((hgp_diff r).comp (differentiable_update_coord x q)).differentiableAt)
      rw [coordPartial_add_at q hd1 hd2,
        coordPartial_mul_at q
          (((hfp_diff r).comp (differentiable_update_coord x q)).differentiableAt) (hupd_g x q),
        coordPartial_mul_at q (hupd_f x q)
          (((hgp_diff r).comp (differentiable_update_coord x q)).differentiableAt)]
  have hdrift :
      (∑ q : ι, b x q * coordPartial q (f * g) x) -
        f x * (∑ q : ι, b x q * coordPartial q g x) -
        g x * (∑ q : ι, b x q * coordPartial q f x) = 0 := by
    have hterm : ∀ q : ι, b x q * coordPartial q (f * g) x =
        b x q * (coordPartial q f x * g x) + b x q * (f x * coordPartial q g x) := fun q ↦ by
      rw [hfirst_fun q]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    have hs1 : ∑ q : ι, b x q * (coordPartial q f x * g x) =
        ∑ q : ι, g x * (b x q * coordPartial q f x) :=
      Finset.sum_congr rfl fun q _ ↦ by ring
    have hs2 : ∑ q : ι, b x q * (f x * coordPartial q g x) =
        ∑ q : ι, f x * (b x q * coordPartial q g x) :=
      Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hs1, hs2]
    ring
  have hdiff_part :
      (∑ q : ι, ∑ r : ι, A x q r * coordPartial q (coordPartial r (f * g)) x) -
        f x * (∑ q : ι, ∑ r : ι, A x q r * coordPartial q (coordPartial r g) x) -
        g x * (∑ q : ι, ∑ r : ι, A x q r * coordPartial q (coordPartial r f) x) =
        2 * (coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x)) := by
    simp_rw [hsecond, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hc1 : (∑ q : ι, ∑ r : ι, A x q r * (coordPartial q (coordPartial r f) x * g x)) =
        ∑ q : ι, ∑ r : ι, g x * (A x q r * coordPartial q (coordPartial r f) x) :=
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hc2 : (∑ q : ι, ∑ r : ι, A x q r * (f x * coordPartial q (coordPartial r g) x)) =
        ∑ q : ι, ∑ r : ι, f x * (A x q r * coordPartial q (coordPartial r g) x) :=
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have hswap : (∑ q : ι, ∑ r : ι, A x q r * (coordPartial r f x * coordPartial q g x)) =
        ∑ q : ι, ∑ r : ι, A x q r * (coordPartial q f x * coordPartial r g x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hsym : A x q r = A x r q := (congrFun (congrFun hA.eq q) r).symm
      rw [hsym]
    have hdot : (∑ q : ι, ∑ r : ι, A x q r * (coordPartial q f x * coordPartial r g x)) =
        coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x) := by
      simp only [dotProduct, Matrix.mulVec, coordGrad_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hc1, hc2, hswap, hdot]
    ring
  rw [ProbabilityTheory.bilinearCarreDuChamp_apply, secondOrderGenerator_apply,
    secondOrderGenerator_apply, secondOrderGenerator_apply]
  calc
    (1 / 2 : ℝ) *
        (((∑ q, b x q * coordPartial q (f * g) x) +
            c * ∑ q, ∑ r, A x q r * coordPartial q (coordPartial r (f * g)) x) -
          f x * ((∑ q, b x q * coordPartial q g x) +
            c * ∑ q, ∑ r, A x q r * coordPartial q (coordPartial r g) x) -
          g x * ((∑ q, b x q * coordPartial q f x) +
            c * ∑ q, ∑ r, A x q r * coordPartial q (coordPartial r f) x))
      = (1 / 2 : ℝ) *
          (((∑ q, b x q * coordPartial q (f * g) x) -
              f x * (∑ q, b x q * coordPartial q g x) -
              g x * (∑ q, b x q * coordPartial q f x)) +
            c * ((∑ q, ∑ r, A x q r * coordPartial q (coordPartial r (f * g)) x) -
              f x * (∑ q, ∑ r, A x q r * coordPartial q (coordPartial r g) x) -
              g x * (∑ q, ∑ r, A x q r * coordPartial q (coordPartial r f) x))) := by ring
    _ = (1 / 2 : ℝ) * (0 + c * (2 * (coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x)))) := by
        rw [hdrift, hdiff_part]
    _ = c * (coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x)) := by ring

/-- Euclidean inner-product version of `bilinearCarreDuChamp_secondOrder` for `c = 1/2`
(the backward generator adjoint to `L^*` in L810). -/
theorem bilinearCarreDuChamp_secondOrder_half (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {x : ι → ℝ} (hA : (A x).IsSymm) :
    ProbabilityTheory.bilinearCarreDuChamp (secondOrderGenerator (1 / 2 : ℝ) b A) f g x =
      (1 / 2 : ℝ) *
        ⟪WithLp.toLp 2 (coordGrad f x), (A x).toEuclideanLin (WithLp.toLp 2 (coordGrad g x))⟫ := by
  rw [bilinearCarreDuChamp_secondOrder (1 / 2 : ℝ) b A hf hg hA, inner_toLp_toEuclideanLin]

/-- Integrated Dirichlet form formula for `secondOrderGenerator c b A`. -/
theorem dirichletForm_secondOrder (c : ℝ) (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (μ : Measure (ι → ℝ)) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hA : ∀ x, (A x).IsSymm) :
    dirichletForm (secondOrderGenerator c b A) μ f g =
      c * ∫ x, coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x) ∂μ := by
  rw [dirichletForm_def]
  have hpt : (fun x ↦
        ProbabilityTheory.bilinearCarreDuChamp (secondOrderGenerator c b A) f g x) =
      fun x ↦ c * (coordGrad f x ⬝ᵥ (A x *ᵥ coordGrad g x)) := funext fun x ↦
    bilinearCarreDuChamp_secondOrder c b A hf hg (hA x)
  rw [hpt, integral_const_mul]

/-- **Erratum witness (L890 missing factor `1/2`)**: when `L = secondOrderGenerator (1/2) 0 A`
is the backward generator matching `L^*` in L810, on `Fin 1` with `A ≡ 1` and `f = g = (· 0)`,
`ProbabilityTheory.bilinearCarreDuChamp L f f x = 1/2 ≠ 1 = ⟪∇f, A ∇f⟫`, and the Dirichlet form
over `[0, 1]` equals `1/2 ≠ 1 = ∫ ⟪∇f, A ∇f⟫`. -/
theorem erratum_dirichlet_factor_half_counterexample :
    let L := secondOrderGenerator (ι := Fin 1) (1 / 2 : ℝ) 0 (fun _ ↦ 1)
    let f : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
    let box : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    let μ : Measure (Fin 1 → ℝ) := volume.restrict box
    ContDiff ℝ 2 f ∧
      (∀ x : Fin 1 → ℝ,
        ProbabilityTheory.bilinearCarreDuChamp L f f x ≠
          coordGrad f x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ coordGrad f x)) ∧
      dirichletForm L μ f f ≠
        ∫ x, coordGrad f x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ coordGrad f x) ∂μ := by
  intro L f box μ
  have hf : ContDiff ℝ 2 f :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff (n := 2)
  have hgrad : ∀ x : Fin 1 → ℝ, coordGrad f x = fun _ ↦ 1 := fun x ↦ by
    funext q
    fin_cases q
    simp [coordGrad_apply, f]
  have hdot : ∀ x : Fin 1 → ℝ,
      coordGrad f x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ coordGrad f x) = 1 := fun x ↦ by
    rw [hgrad x]
    simp [dotProduct, Matrix.mulVec]
  have hcdc : ∀ x : Fin 1 → ℝ, ProbabilityTheory.bilinearCarreDuChamp L f f x = 1 / 2 :=
    fun x ↦ by
      rw [bilinearCarreDuChamp_secondOrder (1 / 2 : ℝ) 0 (fun _ ↦ 1) hf hf
        Matrix.isSymm_one, hdot x, mul_one]
  have hvol : (volume box).toReal = 1 := by
    have hbox : volume box = ∏ _ : Fin 1, volume (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.volume_pi_pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
    rw [hbox]
    simp [Real.volume_Icc]
  refine ⟨hf, fun x ↦ by rw [hcdc x, hdot x]; norm_num, ?_⟩
  rw [dirichletForm_secondOrder (1 / 2 : ℝ) 0 (fun _ ↦ 1) μ hf hf (fun _ ↦ Matrix.isSymm_one)]
  simp_rw [hdot]
  dsimp only [μ]
  rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
    hvol, mul_one]
  norm_num

/-- **Deterministic limit of vanishing Dirichlet energy (L894)**: when the diffusion tensor `A`
vanishes identically, both the carré du champ and the Dirichlet form vanish identically. -/
theorem dirichletForm_zero_of_diffusion_zero (c : ℝ) (b : (ι → ℝ) → ι → ℝ)
    (μ : Measure (ι → ℝ)) {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    dirichletForm (secondOrderGenerator c b (fun _ ↦ 0)) μ f g = 0 := by
  rw [dirichletForm_secondOrder c b (fun _ ↦ 0) μ hf hg (fun _ ↦ Matrix.isSymm_zero)]
  simp [Matrix.zero_mulVec]

/-- At the deterministic FM limit `Γ ≡ 0` and `t = 1`, the conditional covariance derivative
`deriv (cdcCondCov 0) 1` vanishes, so the induced Dirichlet form vanishes identically (L894). -/
theorem dirichletForm_cdc_fm_limit_zero (c : ℝ) (b : (ι → ℝ) → ι → ℝ)
    (μ : Measure (ι → ℝ)) {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (cdcCondCov (0 : Matrix ι ι ℝ)) 1 = 0 ∧
      dirichletForm (secondOrderGenerator c b (fun _ ↦ deriv (cdcCondCov (0 : Matrix ι ι ℝ)) 1))
        μ f g = 0 := by
  have hderiv : deriv (cdcCondCov (0 : Matrix ι ι ℝ)) 1 = 0 := by
    rw [hasDerivAt_deriv_tvs (hasDerivAt_cdcCondCov (0 : Matrix ι ι ℝ) 1),
      cdcSqrtFactor_zero_matrix]
    simp
  refine ⟨hderiv, ?_⟩
  simp_rw [hderiv]
  exact dirichletForm_zero_of_diffusion_zero c b μ hf hg

end DirichletForm

end Papers.arxiv_2510_05930

end
